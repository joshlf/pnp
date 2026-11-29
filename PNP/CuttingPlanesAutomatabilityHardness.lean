import PNP.GKMPDagLiftingAndRRefLB
import PNP.ResolutionAutomatabilityHardness

/-!
# GKMP (`STOC 2020`) Cutting Planes Automatability `NP`-Hardness

This module proves that polynomial-time automatability of Cutting Planes (`cpVerifier`) implies
`P = NP` (`SATCertificate.InP SATCertificate.satWord`), formalizing
Göös–Koroth–Mertz–Pitassi (*STOC 2020*, `arXiv:2004.08037`):

1. **Unary Arithmetic & Indexing-Bit Word Primitives:** `unarySubW`, `unaryDivModW`,
   `unaryPow2ClampedW`, `unaryTestBitW`, and right-deduplication `cpListDedupRightW` proved
   `CorePolyTimeFn`.
2. **Word-Level `RREF`-to-Block Re-Indexing & `IND_m` Block Lifting:** `rrefGroupedCNFW` and
   `blockLiftCNFW`, proving exact agreement with `GKMPDagLiftingAndRRefLB.gkmpLiftedRRefCNF`
   and `CorePolyTimeFn` bounds.
3. **GKMP Hard-Instance Reduction (`gkmpReductionW`):** compiles any binary `SATCertificate.satWord`
   instance `xs` in fixed-degree polynomial time (`CorePolyTimeFn`) into the canonical word
   encoding of `gkmpLiftedRRefCNF F s k`, proving fixed-degree polynomial upper bounds on
   YES-instance `cpVerifier` proofs and `> 2 ^ (d * k)` lower bounds on NO-instance `cpVerifier`
   proofs (`automating_cp_implies_satWordBin_inP`, `automating_cp_is_np_hard`).
4. **Unified Proof-Automatability Atlas (`cp_and_resolution_automatability_atlas`):** bundles
   Cutting Planes `NP`-hardness, unconditional exponential-vs-polynomial `CP` separation,
   Atserias–Müller DAG Resolution `NP`-hardness, and Pudlák / Krajíček–Pudlák / Extended Frege
   barriers.
-/

namespace PNP.CuttingPlanesAutomatabilityHardness

open PNP.SATCertificate
open PNP.OptimalProofSystems
open PNP.ProofAutomatabilityCore
open PNP.EFAutomatabilityBarrier
open HeytingRefutationLattice
open PNP.DAGResolutionWidthSize
open PNP.PigeonholeTreeResolution (Lit Clause CNF)
open PNP.HeytingFPBinaryBridge hiding blanks
open PNP.BinarySATCodecBridge
open PNP.DAGResolutionWordCore
open PNP.DAGResolutionVerifier (dagResVerifier)
open PNP.BinarySATToCanonicalCNF
open PNP.BoundedDepthFregeAndInterpolation (CPProof)
open PNP.CuttingPlanesVerifierCore (cpVerifier cpVerifier_accepts_formula_iff checkCPProofWord
  core_checkCPProofWord cpVerifier_of_dagResProof cpVerifier_accepts_cnf_sound)
open PNP.SimplexDAGLiftingCore
open PNP.RRefReflectionCore
open PNP.RRefWidth2Proof
open PNP.GKMPDagLiftingAndRRefLB
open PNP.ResolutionAutomatabilityHardness

/-! ## Section 1: Unary Arithmetic, Bounded Powers of Two, and Right-Deduplication -/

section UnaryDivPow2

private theorem core_orBoolW {a b : BWord → Bool}
    (ha : CorePolyTimeFn (fun x => [a x])) (hb : CorePolyTimeFn (fun x => [b x])) :
    CorePolyTimeFn (fun x => [a x || b x]) :=
  (core_iteBool ha (core_const [true]) hb).of_eq fun x => by cases a x <;> rfl

private theorem core_headD_bool_of {f : BWord → BWord} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => [(f x).headD false]) :=
  (core_eq (core_headBit_bool_of hf) (core_const [true])).of_eq fun x => by
    cases hfx : f x with
    | nil => simp
    | cons b _ => cases b <;> simp

private theorem unaryPredW_unary (n : Nat) : unaryPredW (unary n) = unary (n - 1) := by
  cases n with
  | zero => rfl
  | succ m =>
      dsimp only [unaryPredW]
      simp [unary, List.replicate_succ]

/-- Computable `CorePolyTimeFn` computing unary subtraction `unary (a - b)`. -/
def unarySubW (aW bW : BWord) : BWord :=
  bW.foldl (fun acc bit => if bit then unaryPredW acc else acc) aW

/-- Exact specification of `unarySubW` on `unary` inputs. -/
@[simp] theorem unarySubW_eq (a b : Nat) :
    unarySubW (unary a) (unary b) = unary (a - b) := by
  dsimp only [unarySubW, unary]
  rw [List.foldl_append]
  have hrep : ∀ k x : Nat,
      (List.replicate k true).foldl
        (fun acc bit => if bit = true then unaryPredW acc else acc) (unary x) =
      unary (x - k) := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k' ih =>
        intro x
        rw [List.replicate_succ, List.foldl_cons]
        simp only [↓reduceIte, unaryPredW_unary, ih (x - 1), Nat.sub_sub, Nat.add_comm 1 k']
  have h1 := hrep b a
  simp only [unary] at h1
  rw [h1]
  simp

/-- Polynomial-time closure of `unarySubW`. -/
theorem core_unarySubW_of {fa fb : BWord → BWord}
    (ha : CorePolyTimeFn fa) (hb : CorePolyTimeFn fb) :
    CorePolyTimeFn (fun x => unarySubW (fa x) (fb x)) := by
  obtain ⟨Ca, Da, hCa⟩ := core_out_len_bound ha
  let stepFn : Bool → BWord → BWord → BWord := fun bit acc _ =>
    if bit then unaryPredW acc else acc
  have hstep : CorePolyTimeFn
      (fun p => stepFn ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool (core_headD_bool_of core_fst)
      (core_unaryPred_of (core_fst_of core_snd)) (core_fst_of core_snd)).of_eq fun _ => rfl
  refine (core_loopBits_bounded hb ha hstep
    (fun u acc => acc.length ≤ max (fa u).length 1) (Ca + 1) Da
    (fun _ => le_max_left _ _)
    (fun u bit acc hlen => ?_)).of_eq fun _ => rfl
  have hub : max (fa u).length 1 ≤ (Ca + 1) * (u.length + 1) ^ Da := by
    have h1 : 1 ≤ (u.length + 1) ^ Da := Nat.pow_pos (Nat.succ_pos _)
    have h2 := hCa u
    rw [Nat.add_mul, Nat.one_mul]
    omega
  refine ⟨le_trans hlen hub, ?_⟩
  dsimp only [stepFn]
  cases bit
  · simpa using hlen
  · simp only [↓reduceIte]
    dsimp only [unaryPredW]
    split_ifs
    · exact le_max_right _ _
    · have htail : acc.tail.length ≤ acc.length := by cases acc <;> simp
      exact le_trans htail hlen

private def unaryDivModStep (st bW : BWord) : BWord :=
  let rem := fstWord st
  let qr := sndWord st
  let q := fstWord qr
  let r := sndWord qr
  match rem with
  | [] => st
  | bit :: rest =>
      if bit then
        let r1 := true :: r
        if unaryLeW bW r1 then pairWord rest (pairWord (true :: q) [false])
        else pairWord rest (pairWord q r1)
      else pairWord rest qr

/-- Computable `CorePolyTimeFn` returning `pairWord (unary (a / b)) (unary (a % b))` for `0 < b`. -/
def unaryDivModW (aW bW : BWord) : BWord :=
  sndWord (aW.foldl (fun st _ => unaryDivModStep st bW)
    (pairWord aW (pairWord [false] [false])))

/-- Exact specification of `unaryDivModW` on `unary a`, `unary b` with `0 < b`. -/
theorem unaryDivModW_eq (a b : Nat) (hb : 0 < b) :
    unaryDivModW (unary a) (unary b) = pairWord (unary (a / b)) (unary (a % b)) := by
  dsimp only [unaryDivModW]
  have hgen : ∀ (k : Nat) (suf : BWord) (i : Nat),
      suf.length = k →
      suf.foldl (fun st _ => unaryDivModStep st (unary b))
        (pairWord (List.replicate k true ++ [false])
          (pairWord (unary (i / b)) (unary (i % b)))) =
      pairWord [false] (pairWord (unary ((i + k) / b)) (unary ((i + k) % b))) := by
    intro k
    induction k with
    | zero =>
        intro suf i hsuf
        cases suf with
        | nil => simp
        | cons _ _ => simp at hsuf
    | succ k' ih =>
        intro suf i hsuf
        cases suf with
        | nil => simp at hsuf
        | cons bit rest =>
            simp only [List.length_cons, Nat.add_right_cancel_iff] at hsuf
            have hmod : i % b < b := Nat.mod_lt i hb
            have hdiv : (i / b) * b + i % b = i := by
              rw [Nat.mul_comm]; exact Nat.div_add_mod i b
            by_cases hle : b ≤ i % b + 1
            · have heq : i % b + 1 = b := by omega
              have hdiv1 : (i + 1) / b = i / b + 1 := by
                have h1 : i + 1 = (i / b + 1) * b := by rw [Nat.add_mul, Nat.one_mul]; omega
                rw [h1, Nat.mul_div_left _ hb]
              have hmod1 : (i + 1) % b = 0 := by
                have h1 : i + 1 = (i / b + 1) * b := by rw [Nat.add_mul, Nat.one_mul]; omega
                rw [h1, Nat.mul_mod_left]
              have hstep : unaryDivModStep
                  (pairWord (true :: (List.replicate k' true ++ [false]))
                    (pairWord (unary (i / b)) (unary (i % b)))) (unary b) =
                  pairWord (List.replicate k' true ++ [false])
                    (pairWord (unary ((i + 1) / b)) (unary ((i + 1) % b))) := by
                dsimp only [unaryDivModStep]
                rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord]
                simp only [↓reduceIte, unaryLeW_eq, show true :: unary (i % b) = unary (i % b + 1) by
                  simp [unary, List.replicate_succ], hle, decide_true, hdiv1, hmod1]
                rfl
              rw [List.foldl_cons, List.replicate_succ, List.cons_append, hstep]
              have hidx : i + (k' + 1) = (i + 1) + k' := by omega
              rw [hidx]
              exact ih rest (i + 1) hsuf
            · have hlt : i % b + 1 < b := Nat.lt_of_not_ge hle
              have hdiv1 : (i + 1) / b = i / b := by
                have h1 : i + 1 = b * (i / b) + (i % b + 1) := by
                  rw [Nat.mul_comm b]; omega
                rw [h1, Nat.mul_add_div hb, Nat.div_eq_of_lt hlt, Nat.add_zero]
              have hmod1 : (i + 1) % b = i % b + 1 := by
                have h1 : i + 1 = b * (i / b) + (i % b + 1) := by
                  rw [Nat.mul_comm b]; omega
                rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
              have hstep : unaryDivModStep
                  (pairWord (true :: (List.replicate k' true ++ [false]))
                    (pairWord (unary (i / b)) (unary (i % b)))) (unary b) =
                  pairWord (List.replicate k' true ++ [false])
                    (pairWord (unary ((i + 1) / b)) (unary ((i + 1) % b))) := by
                dsimp only [unaryDivModStep]
                rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord]
                simp only [↓reduceIte, unaryLeW_eq, show true :: unary (i % b) = unary (i % b + 1) by
                  simp [unary, List.replicate_succ], hle, decide_false, Bool.false_eq_true, hdiv1, hmod1]
              rw [List.foldl_cons, List.replicate_succ, List.cons_append, hstep]
              have hidx : i + (k' + 1) = (i + 1) + k' := by omega
              rw [hidx]
              exact ih rest (i + 1) hsuf
  have h1 := hgen a (List.replicate a true) 0 List.length_replicate
  simp only [Nat.zero_div, Nat.zero_mod, show unary 0 = [false] from rfl, Nat.zero_add] at h1
  change sndWord ((List.replicate a true ++ [false]).foldl
    (fun st _ => unaryDivModStep st (unary b))
    (pairWord (List.replicate a true ++ [false]) (pairWord [false] [false]))) =
    pairWord (unary (a / b)) (unary (a % b))
  rw [List.foldl_append, h1, List.foldl_cons, List.foldl_nil]
  simp [unaryDivModStep]

/-- Polynomial-time closure of `unaryDivModW`. -/
theorem core_unaryDivModW_of {fa fb : BWord → BWord}
    (ha : CorePolyTimeFn fa) (hb : CorePolyTimeFn fb) :
    CorePolyTimeFn (fun x => unaryDivModW (fa x) (fb x)) := by
  obtain ⟨Ca, Da, hCa⟩ := core_out_len_bound ha
  let stepFn : Bool → BWord → BWord → BWord := fun _ st u => unaryDivModStep st (fb u)
  have hstep : CorePolyTimeFn
      (fun p => stepFn ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    let p_st := core_fst_of core_snd
    let p_u := core_snd_of core_snd
    let p_rem := core_fst_of p_st
    let p_qr := core_snd_of p_st
    let p_q := core_fst_of p_qr
    let p_r := core_snd_of p_qr
    let p_r1 := core_consBit_of p_r true
    let p_b := core_comp hb p_u
    let p_le := core_unaryLeW_of p_b p_r1
    let p_body := core_iteBool p_le
      (core_pair (core_tailW_of p_rem) (core_pair (core_consBit_of p_q true) (core_const [false])))
      (core_pair (core_tailW_of p_rem) (core_pair p_q p_r1))
    refine (core_ite (core_isNil_of p_rem) p_st
      (core_iteBool (core_headD_bool_of p_rem) p_body
        (core_pair (core_tailW_of p_rem) p_qr))).of_eq fun p => by
      dsimp only [stepFn, unaryDivModStep]
      cases hrem : fstWord (fstWord (sndWord p)) with
      | nil => rfl
      | cons bit rest =>
          cases bit <;> rfl
  have hloop := core_loopBits_bounded ha
    (core_pair ha (core_const (pairWord [false] [false]))) hstep
    (fun u st => ∃ rem q r : BWord,
      st = pairWord rem (pairWord q r) ∧ 1 ≤ r.length ∧
      rem.length + q.length + r.length ≤ (fa u).length + 2)
    (8 * Ca + 32) Da
    (fun u => ⟨fa u, [false], [false], rfl, by decide, by simp⟩)
    (fun u _ st ⟨rem, q, r, hst, hr1, hsum⟩ => by
      subst hst
      have hua := hCa u
      have h1 : 1 ≤ (u.length + 1) ^ Da := Nat.pow_pos (Nat.succ_pos _)
      have hst_len : (pairWord rem (pairWord q r)).length ≤ (8 * Ca + 32) * (u.length + 1) ^ Da := by
        rw [pairWord_length, pairWord_length, Nat.add_mul, Nat.mul_assoc]
        omega
      refine ⟨hst_len, ?_⟩
      dsimp only [stepFn, unaryDivModStep]
      rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord]
      cases rem with
      | nil => exact ⟨[], q, r, rfl, hr1, hsum⟩
      | cons bit rest =>
          cases bit
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact ⟨rest, q, r, rfl, hr1, by simp only [List.length_cons] at hsum ⊢; omega⟩
          · simp only [↓reduceIte]
            split_ifs
            · exact ⟨rest, true :: q, [false], rfl, by decide, by
                simp only [List.length_cons, List.length_nil] at hsum ⊢; omega⟩
            · exact ⟨rest, q, true :: r, rfl, by simp, by
                simp only [List.length_cons] at hsum ⊢; omega⟩)
  exact (core_snd_of hloop).of_eq fun _ => rfl

/-- Computable `CorePolyTimeFn` returning unary quotient `unary (a / b)` (`0 < b`). -/
def unaryDivW (aW bW : BWord) : BWord :=
  fstWord (unaryDivModW aW bW)

/-- Computable `CorePolyTimeFn` returning unary remainder `unary (a % b)` (`0 < b`). -/
def unaryModW (aW bW : BWord) : BWord :=
  sndWord (unaryDivModW aW bW)

/-- Exact specification of `unaryDivW` for `0 < b`. -/
@[simp] theorem unaryDivW_eq (a b : Nat) (hb : 0 < b) :
    unaryDivW (unary a) (unary b) = unary (a / b) := by
  dsimp only [unaryDivW]
  rw [unaryDivModW_eq a b hb, fstWord_pairWord]

/-- Exact specification of `unaryModW` for `0 < b`. -/
@[simp] theorem unaryModW_eq (a b : Nat) (hb : 0 < b) :
    unaryModW (unary a) (unary b) = unary (a % b) := by
  dsimp only [unaryModW]
  rw [unaryDivModW_eq a b hb, sndWord_pairWord]

/-- Polynomial-time closure of `unaryDivW`. -/
theorem core_unaryDivW_of {fa fb : BWord → BWord}
    (ha : CorePolyTimeFn fa) (hb : CorePolyTimeFn fb) :
    CorePolyTimeFn (fun x => unaryDivW (fa x) (fb x)) :=
  core_fst_of (core_unaryDivModW_of ha hb)

/-- Polynomial-time closure of `unaryModW`. -/
theorem core_unaryModW_of {fa fb : BWord → BWord}
    (ha : CorePolyTimeFn fa) (hb : CorePolyTimeFn fb) :
    CorePolyTimeFn (fun x => unaryModW (fa x) (fb x)) :=
  core_snd_of (core_unaryDivModW_of ha hb)

/-- Computable `CorePolyTimeFn` computing `unary (min (2 ^ e) bound)` when `1 ≤ bound`. -/
def unaryPow2ClampedW (boundW eW : BWord) : BWord :=
  eW.tail.foldl (fun acc _ =>
    let dbl := unaryAddW acc acc
    if isUnaryWordBool dbl && isUnaryWordBool boundW && unaryLeW dbl boundW then dbl
    else boundW) (if unaryLeW [true, false] boundW then [true, false] else boundW)

/-- Exact specification of `unaryPow2ClampedW`: equals `unary (min (2 ^ e) B)` when `1 ≤ B`. -/
theorem unaryPow2ClampedW_eq (B e : Nat) (hB : 1 ≤ B) :
    unaryPow2ClampedW (unary B) (unary e) = unary (min (2 ^ e) B) := by
  dsimp only [unaryPow2ClampedW]
  have h1 : unaryLeW [true, false] (unary B) = true := by
    change unaryLeW (unary 1) (unary B) = true; rw [unaryLeW_eq]; exact decide_eq_true hB
  rw [h1]; simp only [↓reduceIte]
  have hgen : ∀ (ys : BWord) (i : Nat),
      ys.foldl (fun acc _ =>
        let dbl := unaryAddW acc acc
        if isUnaryWordBool dbl && isUnaryWordBool (unary B) && unaryLeW dbl (unary B) then dbl
        else unary B) (unary (min (2 ^ i) B)) = unary (min (2 ^ (i + ys.length)) B) := by
    intro ys
    induction ys with
    | nil => intro i; simp
    | cons _ rest ih =>
        intro i
        have hstep :
            (let dbl := unaryAddW (unary (min (2 ^ i) B)) (unary (min (2 ^ i) B))
             if isUnaryWordBool dbl && isUnaryWordBool (unary B) && unaryLeW dbl (unary B) then dbl
             else unary B) = unary (min (2 ^ (i + 1)) B) := by
          dsimp only; rw [unaryAddW_eq]
          have hu1 : isUnaryWordBool (unary (min (2 ^ i) B + min (2 ^ i) B)) = true :=
            (isUnaryWordBool_iff _).mpr ⟨_, rfl⟩
          have hu2 : isUnaryWordBool (unary B) = true := (isUnaryWordBool_iff _).mpr ⟨_, rfl⟩
          rw [hu1, hu2, unaryLeW_eq]
          by_cases hle : min (2 ^ i) B + min (2 ^ i) B ≤ B
          · have h2i : min (2 ^ i) B + min (2 ^ i) B = 2 ^ (i + 1) := by
              rw [Nat.min_eq_left (by omega), Nat.pow_succ]; ring
            simp only [hle, decide_true, Bool.true_and, ↓reduceIte]
            rw [h2i, Nat.min_eq_left (by omega)]
          · have hi1 : B ≤ 2 ^ (i + 1) := by
              have hpow : 2 ^ (i + 1) = 2 ^ i + 2 ^ i := by rw [Nat.pow_succ]; ring
              omega
            simp only [hle, decide_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte, Nat.min_eq_right hi1]
        rw [List.foldl_cons, hstep, List.length_cons,
          show i + (rest.length + 1) = (i + 1) + rest.length by omega]
        exact ih (i + 1)
  have hmin : min (2 ^ 0) B = 1 := by simp [hB]
  have h0 := hgen (unary e).tail 0
  change (unary e).tail.foldl _ (unary 1) = unary (min (2 ^ e) B)
  rw [← hmin, h0, unary_tail_length, Nat.zero_add]

/-- Polynomial-time closure of `unaryPow2ClampedW`. -/
theorem core_unaryPow2ClampedW_of {fb fe : BWord → BWord}
    (hb : CorePolyTimeFn fb) (he : CorePolyTimeFn fe) :
    CorePolyTimeFn (fun x => unaryPow2ClampedW (fb x) (fe x)) := by
  obtain ⟨Cb, Db, hCb⟩ := core_out_len_bound hb
  let stepFn : Bool → BWord → BWord → BWord := fun _ acc u =>
    let dbl := unaryAddW acc acc
    let bw := fb u
    if isUnaryWordBool dbl && isUnaryWordBool bw && unaryLeW dbl bw then dbl else bw
  have hstep : CorePolyTimeFn
      (fun p => stepFn ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    let p_acc : BWord → BWord := fun p => fstWord (sndWord p)
    let p_u : BWord → BWord := fun p => sndWord (sndWord p)
    have h_acc : CorePolyTimeFn p_acc := core_fst_of core_snd
    have h_u : CorePolyTimeFn p_u := core_snd_of core_snd
    have h_dbl : CorePolyTimeFn (fun p => unaryAddW (p_acc p) (p_acc p)) :=
      core_unaryAdd_of h_acc h_acc
    have h_bw : CorePolyTimeFn (fun p => fb (p_u p)) := core_comp hb h_u
    have h_u1 : CorePolyTimeFn (fun p => [isUnaryWordBool (unaryAddW (p_acc p) (p_acc p))]) :=
      core_comp core_isUnaryWordBool h_dbl
    have h_u2 : CorePolyTimeFn (fun p => [isUnaryWordBool (fb (p_u p))]) :=
      core_comp core_isUnaryWordBool h_bw
    have h_le : CorePolyTimeFn (fun p => [unaryLeW (unaryAddW (p_acc p) (p_acc p)) (fb (p_u p))]) :=
      core_unaryLeW_of h_dbl h_bw
    have h_cond := core_andW (core_andW h_u1 h_u2) h_le
    exact (core_iteBool h_cond h_dbl h_bw).of_eq fun _ => rfl
  let initFn : BWord → BWord := fun u =>
    if unaryLeW [true, false] (fb u) then [true, false] else fb u
  have hinit : CorePolyTimeFn initFn :=
    (core_iteBool (core_unaryLeW_of (core_const [true, false]) hb)
      (core_const [true, false]) hb).of_eq fun _ => rfl
  refine (core_loopBits_bounded (core_tailW_of he) hinit hstep
    (fun u acc => acc.length ≤ max (fb u).length 2) (Cb + 2) Db
    (fun u => by dsimp only [initFn]; split_ifs <;> simp)
    (fun u _ acc hlen => ?_)).of_eq fun _ => rfl
  have hub : max (fb u).length 2 ≤ (Cb + 2) * (u.length + 1) ^ Db := by
    have h1 : 1 ≤ (u.length + 1) ^ Db := Nat.pow_pos (Nat.succ_pos _)
    have h2 := hCb u
    rw [Nat.add_mul]
    omega
  refine ⟨le_trans hlen hub, ?_⟩
  dsimp only [stepFn]
  split_ifs with hc
  · simp only [Bool.and_eq_true] at hc
    obtain ⟨k1, hk1⟩ := (isUnaryWordBool_iff _).mp hc.1.1
    obtain ⟨k2, hk2⟩ := (isUnaryWordBool_iff _).mp hc.1.2
    have hle := hc.2
    rw [hk1, hk2, unaryLeW_eq, decide_eq_true_eq] at hle
    rw [hk1, hk2, unary_length, unary_length]
    omega
  · exact le_max_left _ _

/-- Computable `CorePolyTimeFn` returning `[q.testBit b]` on `unary q`, `unary b`. -/
def unaryTestBitW (qW bW : BWord) : BWord :=
  let pow2b := unaryPow2ClampedW (true :: qW) bW
  if unaryLeW (true :: qW) pow2b then [false]
  else if unaryModW (unaryDivW qW pow2b) (unary 2) == unary 1 then [true] else [false]

/-- Exact specification of `unaryTestBitW`: equals `[q.testBit b]`. -/
@[simp] theorem unaryTestBitW_eq (q b : Nat) :
    unaryTestBitW (unary q) (unary b) = [q.testBit b] := by
  dsimp only [unaryTestBitW]
  have hsucc : true :: unary q = unary (q + 1) := by simp [unary, List.replicate_succ]
  rw [hsucc, unaryPow2ClampedW_eq (q + 1) b (Nat.succ_pos _), unaryLeW_eq]
  by_cases hpow : 2 ^ b ≤ q
  · have hnot : ¬ (q + 1 ≤ 2 ^ b) := by omega
    have hmin : min (2 ^ b) (q + 1) = 2 ^ b := by omega
    rw [hmin, decide_eq_false hnot]
    simp only [Bool.false_eq_true, ↓reduceIte,
      unaryDivW_eq q (2 ^ b) (Nat.pow_pos (by decide)),
      unaryModW_eq (q / 2 ^ b) 2 (by decide)]
    rcases Nat.mod_two_eq_zero_or_one (q / 2 ^ b) with h0 | h1
    · have hbit : q.testBit b = false := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod, h0]; decide
      rw [hbit, show (unary ((q / 2 ^ b) % 2) == unary 1) = false by rw [h0]; decide]; rfl
    · have hbit : q.testBit b = true := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod, h1]; decide
      rw [hbit, show (unary ((q / 2 ^ b) % 2) == unary 1) = true by rw [h1]; decide]; rfl
  · have hbit : q.testBit b = false := Nat.testBit_eq_false_of_lt (Nat.lt_of_not_ge hpow)
    simp [hbit, show q + 1 ≤ min (2 ^ b) (q + 1) by omega]

/-- Polynomial-time closure of `unaryTestBitW`. -/
theorem core_unaryTestBitW_of {fq fb : BWord → BWord}
    (hq : CorePolyTimeFn fq) (hb : CorePolyTimeFn fb) :
    CorePolyTimeFn (fun x => unaryTestBitW (fq x) (fb x)) := by
  let p_q1 := core_consBit_of hq true
  let p_pow := core_unaryPow2ClampedW_of p_q1 hb
  let p_cond1 := core_unaryLeW_of p_q1 p_pow
  let p_mod := core_unaryModW_of (core_unaryDivW_of hq p_pow) (core_const (unary 2))
  let p_cond2 := core_eq p_mod (core_const (unary 1))
  exact (core_iteBool p_cond1 (core_const [false])
    (core_ite p_cond2 (core_const [true]) (core_const [false]))).of_eq fun x => by
    dsimp only [unaryTestBitW]
    cases unaryLeW (true :: fq x) (unaryPow2ClampedW (true :: fq x) (fb x)) <;>
      cases ((unaryModW (unaryDivW (fq x) (unaryPow2ClampedW (true :: fq x) (fb x))) (unary 2)) == unary 1) <;>
      rfl

/-- Word-level membership test on pair-encoded word lists: returns `[true]` iff `target` occurs in `xs`. -/
def cpListMemW (target xs : BWord) : BWord :=
  pairListStateFoldl (fun item acc _ =>
    if acc == [true] || item == target then [true] else [false]) xs [false] target

/-- Exact specification of `cpListMemW` on `encodePairList xs`. -/
theorem cpListMemW_eq (target : BWord) (xs : List BWord) :
    cpListMemW target (encodePairList xs) = [decide (target ∈ xs)] := by
  dsimp only [cpListMemW]
  rw [pairListStateFoldl_encode]
  have hgen : ∀ (ys : List BWord) (b : Bool),
      ys.foldl (fun acc item => if acc == [true] || item == target then [true] else [false]) [b] =
        [b || decide (target ∈ ys)] := by
    intro ys
    induction ys with
    | nil => intro b; simp
    | cons y rest ih =>
        intro b
        rw [List.foldl_cons]
        have hstep : (if [b] == [true] || y == target then ([true] : BWord) else [false]) =
            [b || (y == target)] := by
          cases b <;> cases (y == target) <;> rfl
        have hyeq : (y == target) = decide (target = y) := by
          by_cases h : y = target
          · subst h; simp
          · have hneq : target ≠ y := fun h2 => h h2.symm
            simp [beq_false_of_ne h, decide_eq_false hneq]
        rw [hstep, ih, hyeq]
        simp [Bool.or_assoc]
  simpa using hgen xs false

/-- Polynomial-time closure of `cpListMemW`. -/
theorem core_cpListMemW_of {ft fxs : BWord → BWord}
    (ht : CorePolyTimeFn ft) (hxs : CorePolyTimeFn fxs) :
    CorePolyTimeFn (fun x => cpListMemW (ft x) (fxs x)) := by
  let stepFn : BWord → BWord → BWord → BWord := fun item acc p =>
    if acc == [true] || item == fstWord p then [true] else [false]
  have hstep : CorePolyTimeFn
      (fun q => stepFn (fstWord q) (fstWord (sndWord q)) (sndWord (sndWord q))) := by
    let p_item := core_fst
    let p_acc := core_fst_of core_snd
    let p_tgt := core_fst_of (core_snd_of core_snd)
    let p_cond := core_orBoolW (core_eq p_acc (core_const [true])) (core_eq p_item p_tgt)
    exact (core_iteBool p_cond (core_const [true]) (core_const [false])).of_eq fun _ => rfl
  refine (core_comp (core_pairListStateFoldl core_snd (core_const [false]) hstep
    (fun _ st _ => st.length ≤ 1) 1 0
    (fun _ => by simp)
    (fun _ st _ _ hst => by simpa using hst)
    (fun _ _ _ _ _ _ _ _ => by dsimp only [stepFn]; split_ifs <;> simp))
    (core_pair ht hxs)).of_eq fun u => ?_
  dsimp only [cpListMemW]
  rw [sndWord_pairWord]
  exact pairListStateFoldl_congr fun item st => by
    dsimp only [stepFn]
    rw [fstWord_pairWord]

/-- Right-to-left deduplication of a pair-encoded word list, matching `List.dedup`
via `encodePairList xs.dedup`. -/
def cpListDedupRightW (xs : BWord) : BWord :=
  pairListStateFoldl (fun item acc _ =>
    if cpListMemW item acc == [true] then acc else pairWord item acc)
    (pairListReverseW xs) (encodePairList []) []

/-- Helper connecting `List.foldr` duplicate elimination with `List.dedup` on `List BWord`. -/
private theorem foldr_dedup_eq_dedup (xs : List BWord) :
    xs.foldr (fun x acc => if x ∈ acc then acc else x :: acc) [] = xs.dedup := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      simp only [List.foldr_cons, ih, List.dedup_cons, List.mem_dedup]
      split_ifs <;> rfl

/-- Exact specification of `cpListDedupRightW` on `encodePairList xs`. -/
theorem cpListDedupRightW_eq (xs : List BWord) :
    cpListDedupRightW (encodePairList xs) = encodePairList xs.dedup := by
  dsimp only [cpListDedupRightW]
  rw [pairListReverseW_encode, pairListStateFoldl_encode]
  have hgen : ∀ (ys : List BWord),
      ys.reverse.foldl (fun acc item =>
        if cpListMemW item acc == [true] then acc else pairWord item acc)
          (encodePairList []) =
        encodePairList (ys.foldr (fun x acc => if x ∈ acc then acc else x :: acc) []) := by
    intro ys
    induction ys with
    | nil => rfl
    | cons y rest ih =>
        rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
        rw [cpListMemW_eq]
        simp only [List.foldr_cons]
        by_cases hy : y ∈ rest.foldr (fun x acc => if x ∈ acc then acc else x :: acc) []
        · simp [hy]
        · simp [hy]; rfl
  rw [hgen xs, foldr_dedup_eq_dedup]

/-- Polynomial-time closure of `cpListDedupRightW`. -/
theorem core_cpListDedupRightW_of {fxs : BWord → BWord}
    (hxs : CorePolyTimeFn fxs) :
    CorePolyTimeFn (fun x => cpListDedupRightW (fxs x)) := by
  let stepFn : BWord → BWord → BWord → BWord := fun item acc _ =>
    if cpListMemW item acc == [true] then acc else pairWord item acc
  have hstep : CorePolyTimeFn
      (fun p => stepFn (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    let p_item := core_fst
    let p_acc := core_fst_of core_snd
    let p_cond := core_eq (core_cpListMemW_of p_item p_acc) (core_const [true])
    exact (core_ite p_cond p_acc (core_pair p_item p_acc)).of_eq fun p => by
      dsimp only [stepFn]
      cases (cpListMemW (fstWord p) (fstWord (sndWord p)) == [true]) <;> rfl
  obtain ⟨Cr, Dr, hCr⟩ := core_out_len_bound (core_pairListReverseW_of hxs)
  refine (core_pairListStateFoldl (core_pairListReverseW_of hxs) (core_const (encodePairList []))
    hstep (fun u st remLen => st.length + 2 * remLen ≤ 2 * (pairListReverseW (fxs u)).length + 1)
    (2 * Cr + 1) Dr
    (fun u => by simp [encodePairList])
    (fun u st remLen hrem hinv => by
      have h1 : 1 ≤ (u.length + 1) ^ Dr := Nat.pow_pos (Nat.succ_pos _)
      have hr := hCr u
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
      omega)
    (fun u item st remLen remNext hdec hrem hinv => by
      dsimp only [stepFn]
      split_ifs
      · omega
      · rw [pairWord_length]
        omega)).of_eq fun _ => rfl

end UnaryDivPow2

/-! ## Section 2: Word-Level `RREF`-to-Block Re-Indexing & `IND_m` Block Lifting -/

section RRefToBlockAndLiftW

private theorem unaryAddW_length_le (a b : BWord) :
    (unaryAddW a b).length ≤ a.length + b.length := by
  dsimp only [unaryAddW]
  simp only [List.length_append, List.length_replicate, List.length_tail, Nat.mul_one]
  omega

private theorem unaryMulW_length_le (a b : BWord) :
    (unaryMulW a b).length ≤ a.length * b.length + 1 := by
  dsimp only [unaryMulW]
  simp only [List.length_append, List.length_replicate, List.length_tail, List.length_singleton]
  have h1 : a.length - 1 ≤ a.length := Nat.sub_le _ _
  have h2 : b.length - 1 ≤ b.length := Nat.sub_le _ _
  exact Nat.add_le_add_right (Nat.mul_le_mul h1 h2) 1

private theorem unarySubW_length_le (a b : BWord) :
    (unarySubW a b).length ≤ max a.length 1 := by
  dsimp only [unarySubW]
  have hgen : ∀ (bs acc : BWord), acc.length ≤ max a.length 1 →
      (bs.foldl (fun x bit => if bit then unaryPredW x else x) acc).length ≤ max a.length 1 := by
    intro bs
    induction bs with
    | nil => intro acc h; exact h
    | cons bit rest ih =>
        intro acc h; rw [List.foldl_cons]; apply ih
        cases bit
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact h
        · simp only [↓reduceIte]; dsimp only [unaryPredW]; split_ifs
          · exact le_max_right _ _
          · exact le_trans (by cases acc <;> simp : acc.tail.length ≤ acc.length) h
  exact hgen b a (le_max_left _ _)

private theorem unaryDivModW_length_le (a b : BWord) :
    (fstWord (unaryDivModW a b)).length + (sndWord (unaryDivModW a b)).length ≤ a.length + 2 := by
  dsimp only [unaryDivModW]
  have hgen : ∀ (bits st : BWord) (rem q r : BWord),
      st = pairWord rem (pairWord q r) → 1 ≤ r.length → rem.length + q.length + r.length ≤ a.length + 2 →
      ∃ rem' q' r' : BWord, bits.foldl (fun s _ => unaryDivModStep s b) st = pairWord rem' (pairWord q' r') ∧
        1 ≤ r'.length ∧ rem'.length + q'.length + r'.length ≤ a.length + 2 := by
    intro bits
    induction bits with
    | nil => intro st rem q r hst hr1 hsum; exact ⟨rem, q, r, hst, hr1, hsum⟩
    | cons _ bs ih =>
        intro st rem q r hst hr1 hsum; subst hst; rw [List.foldl_cons]; dsimp only [unaryDivModStep]
        rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord]
        cases rem with
        | nil => exact ih _ [] q r rfl hr1 hsum
        | cons bit rest =>
            cases bit
            · simp only [Bool.false_eq_true, ↓reduceIte]
              exact ih _ rest q r rfl hr1 (by simp only [List.length_cons] at hsum ⊢; omega)
            · simp only [↓reduceIte]; split_ifs
              · exact ih _ rest (true :: q) [false] rfl (by decide)
                  (by simp only [List.length_cons, List.length_nil] at hsum ⊢; omega)
              · exact ih _ rest q (true :: r) rfl (by simp)
                  (by simp only [List.length_cons] at hsum ⊢; omega)
  obtain ⟨rem', q', r', heq, _, hsum⟩ :=
    hgen a (pairWord a (pairWord [false] [false])) a [false] [false] rfl (by decide) (by simp)
  rw [heq, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord]; omega

private theorem unaryDivW_length_le (a b : BWord) : (unaryDivW a b).length ≤ a.length + 2 :=
  le_trans (Nat.le_add_right _ _) (unaryDivModW_length_le a b)

private theorem unaryModW_length_le (a b : BWord) : (unaryModW a b).length ≤ a.length + 2 :=
  le_trans (Nat.le_add_left _ _) (unaryDivModW_length_le a b)

private theorem dedup_map_inj {α β : Type} [DecidableEq α] [DecidableEq β]
    {g : α → β} (hg : Function.Injective g) (xs : List α) :
    (xs.map g).dedup = xs.dedup.map g := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      simp only [List.map_cons, List.dedup_cons, ih]
      by_cases hx : x ∈ rest
      · have hgx : g x ∈ rest.map g := List.mem_map.mpr ⟨x, hx, rfl⟩
        simp [hx, hgx]
      · have hngx : g x ∉ rest.map g := fun h => by
          obtain ⟨y, hy, hyx⟩ := List.mem_map.mp h
          exact hx (hg hyx ▸ hy)
        simp [hx, hngx]

private theorem dedup_length_le_two_of_mem_pair {α : Type} [DecidableEq α]
    {l : List α} {a b : α} (h : ∀ x ∈ l, x = a ∨ x = b) : l.dedup.length ≤ 2 := by
  have hnod : l.dedup.Nodup := List.nodup_dedup l
  have hmem : ∀ x ∈ l.dedup, x = a ∨ x = b := fun x hx => h x (List.mem_dedup.mp hx)
  cases hd : l.dedup with
  | nil => simp
  | cons x xs =>
      cases xs with
      | nil => simp
      | cons y ys =>
          cases ys with
          | nil => simp
          | cons z zs =>
              rw [hd] at hnod hmem
              have hx := hmem x (by simp)
              have hy := hmem y (by simp)
              have hz := hmem z (by simp)
              have hxy : x ≠ y := fun h => by subst h; simp at hnod
              have hxz : x ≠ z := fun h => by subst h; simp at hnod
              have hyz : y ≠ z := fun h => by subst h; simp at hnod
              rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
                first | exact absurd rfl hxy | exact absurd rfl hxz | exact absurd rfl hyz

/-- Every clause of `rrefGroupedCNF F s` touches at most two distinct index blocks (`clauseBlockWidth ≤ 2`). -/
theorem rrefGroupedCNF_blockWidth_le_two {n : Nat} (F : CNF n) (s : Nat)
    {c : Clause (s * rrefBlockLen n F.length s)} (hc : c ∈ rrefGroupedCNF F s) :
    clauseBlockWidth (rrefBlockLen_pos n F.length s) c ≤ 2 := by
  dsimp only [clauseBlockWidth, clauseBlocks, rrefGroupedCNF] at *
  obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
  rcases Nat.eq_zero_or_pos s with rfl | hspos
  · simp only [rrefCNF, Nat.lt_irrefl, ↓reduceDIte, List.mem_singleton] at hc0
    subst hc0
    simp
  · have hpair : ∃ u v : Fin s, ∀ lt ∈ c0,
        rrefMentionIndex lt.var = u ∨ rrefMentionIndex lt.var = v := by
      dsimp only [rrefCNF] at hc0
      rw [dite_eq_left_of_eq_true (eq_true hspos)] at hc0
      simp only [List.mem_append] at hc0
      rcases hc0 with ((hbase | ha22) | ha23) | ha24
      · obtain ⟨cr, hcr, rfl⟩ := List.mem_map.mp hbase
        dsimp only [refCNF] at hcr
        rw [dite_eq_left_of_eq_true (eq_true hspos)] at hcr
        obtain ⟨k, _, hck⟩ := List.mem_flatMap.mp hcr
        have hsingle : (∃ u : Fin s, ∀ lt ∈ cr, refMentionIndex lt.var = u) ∨
            (∃ u v : Fin s, ∀ lt ∈ cr, refMentionIndex lt.var = u ∨ refMentionIndex lt.var = v) := by
          rcases k with ⟨kv, hkv⟩
          match kv with
          | 0 => obtain ⟨u, _, rfl⟩ := List.mem_map.mp hck; left; exact ⟨u, fun lt hlt => by
              obtain ⟨i, _, rfl⟩ := List.mem_map.mp hlt; exact refMentionIndex_refVarV u i⟩
          | 1 => obtain ⟨u, _, rfl⟩ := List.mem_map.mp hck; left; exact ⟨u, fun lt hlt => by
              obtain ⟨j, _, rfl⟩ := List.mem_map.mp hlt; exact refMentionIndex_refVarI u j⟩
          | 2 => obtain ⟨u, _, rfl⟩ := List.mem_map.mp hck; left; exact ⟨u, fun lt hlt => by
              obtain ⟨v, _, rfl⟩ := List.mem_map.mp hlt; exact refMentionIndex_refVarL u v⟩
          | 3 => obtain ⟨u, _, rfl⟩ := List.mem_map.mp hck; left; exact ⟨u, fun lt hlt => by
              obtain ⟨v, _, rfl⟩ := List.mem_map.mp hlt; exact refMentionIndex_refVarR u v⟩
          | 4 =>
              obtain ⟨u, _, h1⟩ := List.mem_flatMap.mp hck; obtain ⟨p, _, hp⟩ := List.mem_filterMap.mp h1
              split_ifs at hp; cases hp; left; exact ⟨u, fun lt hlt => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hlt
                rcases hlt with rfl | rfl <;> exact refMentionIndex_refVarV u _⟩
          | 5 =>
              obtain ⟨u, _, h1⟩ := List.mem_flatMap.mp hck; obtain ⟨p, _, hp⟩ := List.mem_filterMap.mp h1
              split_ifs at hp; cases hp; left; exact ⟨u, fun lt hlt => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hlt
                rcases hlt with rfl | rfl <;> exact refMentionIndex_refVarI u _⟩
          | 6 =>
              obtain ⟨u, _, h1⟩ := List.mem_flatMap.mp hck; obtain ⟨p, _, hp⟩ := List.mem_filterMap.mp h1
              split_ifs at hp; cases hp; left; exact ⟨u, fun lt hlt => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hlt
                rcases hlt with rfl | rfl <;> exact refMentionIndex_refVarL u _⟩
          | 7 =>
              obtain ⟨u, _, h1⟩ := List.mem_flatMap.mp hck; obtain ⟨p, _, hp⟩ := List.mem_filterMap.mp h1
              split_ifs at hp; cases hp; left; exact ⟨u, fun lt hlt => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hlt
                rcases hlt with rfl | rfl <;> exact refMentionIndex_refVarR u _⟩
          | 8 => obtain ⟨u, _, rfl⟩ := List.mem_map.mp hck; left; exact ⟨u, fun lt hlt => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hlt
              rcases hlt with rfl | rfl <;> [exact refMentionIndex_refVarI u _; exact refMentionIndex_refVarV u _]⟩
          | 9 => obtain ⟨u, _, rfl⟩ := List.mem_map.mp hck; left; exact ⟨u, fun lt hlt => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hlt
              rcases hlt with rfl | rfl <;> [exact refMentionIndex_refVarI u _; exact refMentionIndex_refVarV u _]⟩
          | 10 => obtain ⟨u, _, rfl⟩ := List.mem_map.mp hck; left; exact ⟨u, fun lt hlt => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hlt
              rcases hlt with rfl | rfl <;> [exact refMentionIndex_refVarI u _; exact refMentionIndex_refVarL u _]⟩
          | 11 => obtain ⟨u, _, rfl⟩ := List.mem_map.mp hck; left; exact ⟨u, fun lt hlt => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hlt
              rcases hlt with rfl | rfl <;> [exact refMentionIndex_refVarI u _; exact refMentionIndex_refVarR u _]⟩
          | 12 =>
              obtain ⟨p, _, hp⟩ := List.mem_filterMap.mp hck; split_ifs at hp; cases hp
              left; exact ⟨p.1, fun lt hlt => by
                simp only [List.mem_singleton] at hlt; subst hlt; exact refMentionIndex_refVarL _ _⟩
          | 13 =>
              obtain ⟨p, _, hp⟩ := List.mem_filterMap.mp hck; split_ifs at hp; cases hp
              left; exact ⟨p.1, fun lt hlt => by
                simp only [List.mem_singleton] at hlt; subst hlt; exact refMentionIndex_refVarR _ _⟩
          | 14 =>
              obtain ⟨uv, _, h1⟩ := List.mem_flatMap.mp hck; obtain ⟨i, _, rfl⟩ := List.mem_map.mp h1
              right; exact ⟨uv.1, uv.2, fun lt hlt => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hlt
                rcases hlt with rfl | rfl | rfl <;>
                  [exact Or.inl (refMentionIndex_refVarL _ _); exact Or.inl (refMentionIndex_refVarV _ _);
                    exact Or.inr (refMentionIndex_refVarD _ _ _)]⟩
          | 15 =>
              obtain ⟨uv, _, h1⟩ := List.mem_flatMap.mp hck; obtain ⟨i, _, rfl⟩ := List.mem_map.mp h1
              right; exact ⟨uv.1, uv.2, fun lt hlt => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hlt
                rcases hlt with rfl | rfl | rfl <;>
                  [exact Or.inl (refMentionIndex_refVarR _ _); exact Or.inl (refMentionIndex_refVarV _ _);
                    exact Or.inr (refMentionIndex_refVarD _ _ _)]⟩
          | 16 =>
              obtain ⟨uv, _, h1⟩ := List.mem_flatMap.mp hck; obtain ⟨ii', _, h2⟩ := List.mem_flatMap.mp h1
              split_ifs at h2
              · obtain ⟨b, _, rfl⟩ := List.mem_map.mp h2
                right; exact ⟨uv.1, uv.2, fun lt hlt => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlt
                  rcases hlt with rfl | rfl | rfl | rfl <;>
                    [exact Or.inl (refMentionIndex_refVarL _ _); exact Or.inl (refMentionIndex_refVarV _ _);
                      exact Or.inr (refMentionIndex_refVarD _ _ _); exact Or.inl (refMentionIndex_refVarD _ _ _)]⟩
              · cases h2
          | 17 =>
              obtain ⟨uv, _, h1⟩ := List.mem_flatMap.mp hck; obtain ⟨ii', _, h2⟩ := List.mem_flatMap.mp h1
              split_ifs at h2
              · obtain ⟨b, _, rfl⟩ := List.mem_map.mp h2
                right; exact ⟨uv.1, uv.2, fun lt hlt => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlt
                  rcases hlt with rfl | rfl | rfl | rfl <;>
                    [exact Or.inl (refMentionIndex_refVarR _ _); exact Or.inl (refMentionIndex_refVarV _ _);
                      exact Or.inr (refMentionIndex_refVarD _ _ _); exact Or.inl (refMentionIndex_refVarD _ _ _)]⟩
              · cases h2
          | 18 =>
              obtain ⟨u, _, h1⟩ := List.mem_flatMap.mp hck; obtain ⟨j, _, h2⟩ := List.mem_flatMap.mp h1
              obtain ⟨lt0, _, rfl⟩ := List.mem_map.mp h2; left; exact ⟨u, fun lt hlt => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hlt
                rcases hlt with rfl | rfl <;> [exact refMentionIndex_refVarI _ _; exact refMentionIndex_refVarD _ _ _]⟩
          | 19 =>
              obtain ⟨u, _, h1⟩ := List.mem_flatMap.mp hck; obtain ⟨i, _, rfl⟩ := List.mem_map.mp h1
              left; exact ⟨u, fun lt hlt => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hlt
                rcases hlt with rfl | rfl <;> exact refMentionIndex_refVarD _ _ _⟩
          | m20 + 20 =>
              have hm0 : m20 + 20 = 20 := by omega
              have hk20 : (⟨m20 + 20, hkv⟩ : Fin 21) = ⟨20, by decide⟩ := Fin.ext hm0
              change cr ∈ refBlock F s hspos ⟨m20 + 20, hkv⟩ at hck; rw [hk20] at hck
              dsimp only [refBlock] at hck
              obtain ⟨i, _, h1⟩ := List.mem_flatMap.mp hck; obtain ⟨b, _, rfl⟩ := List.mem_map.mp h1
              left; exact ⟨⟨s - 1, Nat.sub_lt hspos Nat.zero_lt_one⟩, fun lt hlt => by
                simp only [List.mem_singleton] at hlt; subst hlt; exact refMentionIndex_refVarD _ _ _⟩
        have hrel_mem : ∀ lt ∈ relativizeClause cr,
            ∃ lt' ∈ cr, rrefMentionIndex lt.var = refMentionIndex lt'.var := by
          intro lt hlt
          dsimp only [relativizeClause] at hlt
          rcases List.mem_append.mp hlt with hl | hr
          · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hl
            dsimp only [refClauseIndices] at hu
            obtain ⟨lt', hlt', rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hu)
            refine ⟨lt', hlt', ?_⟩
            change (decodeRRefSym (encodeRRefSym (.p (refMentionIndex lt'.var)))).idx =
              refMentionIndex lt'.var
            rw [decodeRRefSym_encodeRRefSym]; rfl
          · obtain ⟨lt', hlt', rfl⟩ := List.mem_map.mp hr
            exact ⟨lt', hlt', rfl⟩
        rcases hsingle with ⟨u, hu⟩ | ⟨u, v, huv⟩
        · refine ⟨u, u, fun lt hlt => ?_⟩
          obtain ⟨lt', hlt', heq⟩ := hrel_mem lt hlt
          left; exact heq.trans (hu lt' hlt')
        · refine ⟨u, v, fun lt hlt => ?_⟩
          obtain ⟨lt', hlt', heq⟩ := hrel_mem lt hlt
          rw [heq]; exact huv lt' hlt'
      · obtain ⟨uv, _, rfl⟩ := List.mem_map.mp ha22
        refine ⟨uv.1, uv.2, fun lt hlt => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hlt
        rcases hlt with rfl | rfl | rfl
        · left; change (decodeRRefSym (encodeRRefSym (.p uv.1))).idx = uv.1
          rw [decodeRRefSym_encodeRRefSym]; rfl
        · left; change (decodeRRefSym (encodeRRefSym (.l uv.1 ⟨uv.2.val + 1, by omega⟩))).idx = uv.1
          rw [decodeRRefSym_encodeRRefSym]; rfl
        · right; change (decodeRRefSym (encodeRRefSym (.p uv.2))).idx = uv.2
          rw [decodeRRefSym_encodeRRefSym]; rfl
      · obtain ⟨uv, _, rfl⟩ := List.mem_map.mp ha23
        refine ⟨uv.1, uv.2, fun lt hlt => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hlt
        rcases hlt with rfl | rfl | rfl
        · left; change (decodeRRefSym (encodeRRefSym (.p uv.1))).idx = uv.1
          rw [decodeRRefSym_encodeRRefSym]; rfl
        · left; change (decodeRRefSym (encodeRRefSym (.r uv.1 ⟨uv.2.val + 1, by omega⟩))).idx = uv.1
          rw [decodeRRefSym_encodeRRefSym]; rfl
        · right; change (decodeRRefSym (encodeRRefSym (.p uv.2))).idx = uv.2
          rw [decodeRRefSym_encodeRRefSym]; rfl
      · simp only [List.mem_singleton] at ha24
        subst ha24
        let lastU : Fin s := ⟨s - 1, Nat.sub_lt hspos Nat.zero_lt_one⟩
        refine ⟨lastU, lastU, fun lt hlt => ?_⟩
        simp only [List.mem_singleton] at hlt; subst hlt
        left; change (decodeRRefSym (encodeRRefSym (.p lastU))).idx = lastU
        rw [decodeRRefSym_encodeRRefSym]; rfl
    obtain ⟨u, v, huv⟩ := hpair
    refine dedup_length_le_two_of_mem_pair (a := u) (b := v) fun x hx => ?_
    obtain ⟨lt, hlt, rfl⟩ := List.mem_map.mp hx
    obtain ⟨lt0, hlt0, rfl⟩ := List.mem_map.mp hlt
    have hbl := blockOf_rrefToBlockVar (n := n) (m := F.length) (s := s) lt0.var
    rw [hbl]
    exact huv lt0 hlt0

private def gctxN (gctx : BWord) : BWord := fstWord (fstWord (fstWord (fstWord gctx)))
private def gctxM (gctx : BWord) : BWord := sndWord (fstWord (fstWord (fstWord gctx)))
private def gctxS (gctx : BWord) : BWord := fstWord (sndWord (fstWord (fstWord gctx)))
private def gctxL (gctx : BWord) : BWord := sndWord (sndWord (fstWord (fstWord gctx)))
private def gctxT1 (gctx : BWord) : BWord := fstWord (sndWord (fstWord gctx))
private def gctxT2 (gctx : BWord) : BWord := fstWord (sndWord (sndWord (fstWord gctx)))
private def gctxT3 (gctx : BWord) : BWord := fstWord (sndWord (sndWord (sndWord (fstWord gctx))))
private def gctxT4 (gctx : BWord) : BWord := fstWord (sndWord (sndWord (sndWord (sndWord (fstWord gctx)))))
private def gctxT5 (gctx : BWord) : BWord :=
  fstWord (sndWord (sndWord (sndWord (sndWord (sndWord (fstWord gctx))))))
private def gctxT6 (gctx : BWord) : BWord :=
  sndWord (sndWord (sndWord (sndWord (sndWord (sndWord (fstWord gctx))))))
private def gctxOff2 (gctx : BWord) : BWord := fstWord (fstWord (sndWord gctx))
private def gctxOff3 (gctx : BWord) : BWord := fstWord (sndWord (fstWord (sndWord gctx)))
private def gctxOff4 (gctx : BWord) : BWord := fstWord (sndWord (sndWord (fstWord (sndWord gctx))))
private def gctxOff5 (gctx : BWord) : BWord := fstWord (sndWord (sndWord (sndWord (fstWord (sndWord gctx)))))
private def gctxOff6 (gctx : BWord) : BWord := sndWord (sndWord (sndWord (sndWord (fstWord (sndWord gctx)))))
private def gctxK (gctx : BWord) : BWord := fstWord (sndWord (sndWord gctx))
private def gctxP2K (gctx : BWord) : BWord := fstWord (sndWord (sndWord (sndWord gctx)))
private def gctxSK (gctx : BWord) : BWord := sndWord (sndWord (sndWord (sndWord gctx)))

private theorem core_gctxN {f : BWord → BWord} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => gctxN (f x)) := core_fst_of (core_fst_of (core_fst_of (core_fst_of hf)))
private theorem core_gctxM {f : BWord → BWord} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => gctxM (f x)) := core_snd_of (core_fst_of (core_fst_of (core_fst_of hf)))
private theorem core_gctxS {f : BWord → BWord} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => gctxS (f x)) := core_fst_of (core_snd_of (core_fst_of (core_fst_of hf)))
private theorem core_gctxL {f : BWord → BWord} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => gctxL (f x)) := core_snd_of (core_snd_of (core_fst_of (core_fst_of hf)))
private theorem core_gctxT1 {f : BWord → BWord} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => gctxT1 (f x)) := core_fst_of (core_snd_of (core_fst_of hf))
private theorem core_gctxT2 {f : BWord → BWord} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => gctxT2 (f x)) := core_fst_of (core_snd_of (core_snd_of (core_fst_of hf)))
private theorem core_gctxT3 {f : BWord → BWord} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => gctxT3 (f x)) :=
  core_fst_of (core_snd_of (core_snd_of (core_snd_of (core_fst_of hf))))
private theorem core_gctxT4 {f : BWord → BWord} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => gctxT4 (f x)) :=
  core_fst_of (core_snd_of (core_snd_of (core_snd_of (core_snd_of (core_fst_of hf)))))
private theorem core_gctxT5 {f : BWord → BWord} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => gctxT5 (f x)) :=
  core_fst_of (core_snd_of (core_snd_of (core_snd_of (core_snd_of (core_snd_of (core_fst_of hf))))))
private theorem core_gctxT6 {f : BWord → BWord} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => gctxT6 (f x)) :=
  core_snd_of (core_snd_of (core_snd_of (core_snd_of (core_snd_of (core_snd_of (core_fst_of hf))))))
private theorem core_gctxOff2 {f : BWord → BWord} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => gctxOff2 (f x)) := core_fst_of (core_fst_of (core_snd_of hf))
private theorem core_gctxOff3 {f : BWord → BWord} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => gctxOff3 (f x)) := core_fst_of (core_snd_of (core_fst_of (core_snd_of hf)))
private theorem core_gctxOff4 {f : BWord → BWord} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => gctxOff4 (f x)) :=
  core_fst_of (core_snd_of (core_snd_of (core_fst_of (core_snd_of hf))))
private theorem core_gctxOff5 {f : BWord → BWord} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => gctxOff5 (f x)) :=
  core_fst_of (core_snd_of (core_snd_of (core_snd_of (core_fst_of (core_snd_of hf)))))
private theorem core_gctxOff6 {f : BWord → BWord} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => gctxOff6 (f x)) :=
  core_snd_of (core_snd_of (core_snd_of (core_snd_of (core_fst_of (core_snd_of hf)))))
private theorem core_gctxK {f : BWord → BWord} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => gctxK (f x)) := core_fst_of (core_snd_of (core_snd_of hf))
private theorem core_gctxP2K {f : BWord → BWord} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => gctxP2K (f x)) := core_fst_of (core_snd_of (core_snd_of (core_snd_of hf)))
private theorem core_gctxSK {f : BWord → BWord} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => gctxSK (f x)) := core_snd_of (core_snd_of (core_snd_of (core_snd_of hf)))

private theorem gctx_subword_length_le (gctx : BWord) :
    (gctxN gctx).length ≤ gctx.length ∧ (gctxM gctx).length ≤ gctx.length ∧
    (gctxS gctx).length ≤ gctx.length ∧ (gctxL gctx).length ≤ gctx.length ∧
    (gctxT1 gctx).length ≤ gctx.length ∧ (gctxT2 gctx).length ≤ gctx.length ∧
    (gctxT3 gctx).length ≤ gctx.length ∧ (gctxT4 gctx).length ≤ gctx.length ∧
    (gctxT5 gctx).length ≤ gctx.length ∧ (gctxT6 gctx).length ≤ gctx.length ∧
    (gctxOff2 gctx).length ≤ gctx.length ∧ (gctxOff3 gctx).length ≤ gctx.length ∧
    (gctxOff4 gctx).length ≤ gctx.length ∧ (gctxOff5 gctx).length ≤ gctx.length ∧
    (gctxOff6 gctx).length ≤ gctx.length ∧ (gctxK gctx).length ≤ gctx.length ∧
    (gctxP2K gctx).length ≤ gctx.length ∧ (gctxSK gctx).length ≤ gctx.length := by
  have h1 := fstWord_length_le gctx
  have h2 := sndWord_length_le gctx
  have h3 := fstWord_length_le (fstWord gctx)
  have h4 := sndWord_length_le (fstWord gctx)
  have h5 := fstWord_length_le (sndWord gctx)
  have h6 := sndWord_length_le (sndWord gctx)
  have h7 := fstWord_length_le (fstWord (fstWord gctx))
  have h8 := sndWord_length_le (fstWord (fstWord gctx))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact le_trans (fstWord_length_le _) (le_trans h7 (le_trans h3 h1))
  · exact le_trans (sndWord_length_le _) (le_trans h7 (le_trans h3 h1))
  · exact le_trans (fstWord_length_le _) (le_trans h8 (le_trans h3 h1))
  · exact le_trans (sndWord_length_le _) (le_trans h8 (le_trans h3 h1))
  · exact le_trans (fstWord_length_le _) (le_trans h4 h1)
  · exact le_trans (fstWord_length_le _) (le_trans (sndWord_length_le _) (le_trans h4 h1))
  · exact le_trans (fstWord_length_le _) (le_trans (sndWord_length_le _)
      (le_trans (sndWord_length_le _) (le_trans h4 h1)))
  · exact le_trans (fstWord_length_le _) (le_trans (sndWord_length_le _)
      (le_trans (sndWord_length_le _) (le_trans (sndWord_length_le _) (le_trans h4 h1))))
  · exact le_trans (fstWord_length_le _) (le_trans (sndWord_length_le _)
      (le_trans (sndWord_length_le _) (le_trans (sndWord_length_le _)
        (le_trans (sndWord_length_le _) (le_trans h4 h1)))))
  · exact le_trans (sndWord_length_le _) (le_trans (sndWord_length_le _)
      (le_trans (sndWord_length_le _) (le_trans (sndWord_length_le _)
        (le_trans (sndWord_length_le _) (le_trans h4 h1)))))
  · exact le_trans (fstWord_length_le _) (le_trans h5 h2)
  · exact le_trans (fstWord_length_le _) (le_trans (sndWord_length_le _) (le_trans h5 h2))
  · exact le_trans (fstWord_length_le _) (le_trans (sndWord_length_le _)
      (le_trans (sndWord_length_le _) (le_trans h5 h2)))
  · exact le_trans (fstWord_length_le _) (le_trans (sndWord_length_le _)
      (le_trans (sndWord_length_le _) (le_trans (sndWord_length_le _) (le_trans h5 h2))))
  · exact le_trans (sndWord_length_le _) (le_trans (sndWord_length_le _)
      (le_trans (sndWord_length_le _) (le_trans (sndWord_length_le _) (le_trans h5 h2))))
  · exact le_trans (fstWord_length_le _) (le_trans h6 h2)
  · exact le_trans (fstWord_length_le _) (le_trans (sndWord_length_le _) (le_trans h6 h2))
  · exact le_trans (sndWord_length_le _) (le_trans (sndWord_length_le _) (le_trans h6 h2))

/-- Build the precomputed word context for `rrefToBlockVarW` and `blockLiftFromCtxCNFW`. -/
def mkGKMPWordCtx (nW mW sW kW p2kW : BWord) : BWord :=
  let sn := unaryMulW sW nW
  let t1 := sn
  let t2 := unaryAddW sn sn
  let t3 := unaryAddW t2 (unaryMulW sW (true :: nW))
  let t4 := unaryAddW t3 (unaryMulW sW (true :: mW))
  let ss1 := unaryMulW sW (true :: sW)
  let t5 := unaryAddW t4 ss1
  let t6 := unaryAddW t5 ss1
  let off2 := unaryAddW nW nW
  let off3 := true :: unaryAddW off2 nW
  let off4 := true :: unaryAddW off3 mW
  let off5 := true :: unaryAddW off4 sW
  let off6 := true :: unaryAddW off5 sW
  let lW := true :: off6
  let skW := unaryMulW sW kW
  let metaW := pairWord (pairWord nW mW) (pairWord sW lW)
  let threshW := pairWord t1 (pairWord t2 (pairWord t3 (pairWord t4 (pairWord t5 t6))))
  let offsW := pairWord off2 (pairWord off3 (pairWord off4 (pairWord off5 off6)))
  let liftW := pairWord kW (pairWord p2kW skW)
  pairWord (pairWord metaW threshW) (pairWord offsW liftW)

/-- Polynomial-time closure of `mkGKMPWordCtx`. -/
theorem core_mkGKMPWordCtx {fn fm fs fk fp : BWord → BWord}
    (hn : CorePolyTimeFn fn) (hm : CorePolyTimeFn fm)
    (hs : CorePolyTimeFn fs) (hk : CorePolyTimeFn fk) (hp : CorePolyTimeFn fp) :
    CorePolyTimeFn (fun x => mkGKMPWordCtx (fn x) (fm x) (fs x) (fk x) (fp x)) := by
  let p_sn := core_unaryMul_of hs hn
  let p_t1 := p_sn
  let p_t2 := core_unaryAdd_of p_sn p_sn
  let p_t3 := core_unaryAdd_of p_t2 (core_unaryMul_of hs (core_consBit_of hn true))
  let p_t4 := core_unaryAdd_of p_t3 (core_unaryMul_of hs (core_consBit_of hm true))
  let p_ss1 := core_unaryMul_of hs (core_consBit_of hs true)
  let p_t5 := core_unaryAdd_of p_t4 p_ss1
  let p_t6 := core_unaryAdd_of p_t5 p_ss1
  let p_off2 := core_unaryAdd_of hn hn
  let p_off3 := core_consBit_of (core_unaryAdd_of p_off2 hn) true
  let p_off4 := core_consBit_of (core_unaryAdd_of p_off3 hm) true
  let p_off5 := core_consBit_of (core_unaryAdd_of p_off4 hs) true
  let p_off6 := core_consBit_of (core_unaryAdd_of p_off5 hs) true
  let p_l := core_consBit_of p_off6 true
  let p_sk := core_unaryMul_of hs hk
  let p_meta := core_pair (core_pair hn hm) (core_pair hs p_l)
  let p_thresh := core_pair p_t1 (core_pair p_t2 (core_pair p_t3 (core_pair p_t4 (core_pair p_t5 p_t6))))
  let p_offs := core_pair p_off2 (core_pair p_off3 (core_pair p_off4 (core_pair p_off5 p_off6)))
  let p_lift := core_pair hk (core_pair hp p_sk)
  exact core_pair (core_pair p_meta p_thresh) (core_pair p_offs p_lift)

private structure GKMPWordCtxOK (n m s k : Nat) (gctx : BWord) : Prop where
  hn : gctxN gctx = unary n
  hm : gctxM gctx = unary m
  hs : gctxS gctx = unary s
  hl : gctxL gctx = unary (rrefBlockLen n m s)
  ht1 : gctxT1 gctx = unary (s * n)
  ht2 : gctxT2 gctx = unary (2 * (s * n))
  ht3 : gctxT3 gctx = unary (2 * (s * n) + s * (n + 1))
  ht4 : gctxT4 gctx = unary (2 * (s * n) + s * (n + 1) + s * (m + 1))
  ht5 : gctxT5 gctx = unary (2 * (s * n) + s * (n + 1) + s * (m + 1) + s * (s + 1))
  ht6 : gctxT6 gctx = unary (refVarCount n m s)
  hoff2 : gctxOff2 gctx = unary (2 * n)
  hoff3 : gctxOff3 gctx = unary (3 * n + 1)
  hoff4 : gctxOff4 gctx = unary (3 * n + m + 2)
  hoff5 : gctxOff5 gctx = unary (3 * n + m + s + 3)
  hoff6 : gctxOff6 gctx = unary (3 * n + m + 2 * s + 4)
  hk : gctxK gctx = unary k
  hp2k : gctxP2K gctx = unary (2 ^ k)
  hsk : gctxSK gctx = unary (s * k)

private theorem mkGKMPWordCtx_ok (n m s k : Nat) :
    GKMPWordCtxOK n m s k (mkGKMPWordCtx (unary n) (unary m) (unary s) (unary k) (unary (2 ^ k))) := by
  have hcons : ∀ x : Nat, true :: unary x = unary (x + 1) := fun x => by
    simp [unary, List.replicate_succ]
  dsimp only [mkGKMPWordCtx]
  simp only [hcons, unaryMulW_eq, unaryAddW_eq]
  refine ⟨by simp [gctxN], by simp [gctxM], by simp [gctxS],
    by simp [gctxL]; apply congrArg unary; dsimp only [rrefBlockLen]; ring,
    by simp [gctxT1], by simp [gctxT2]; apply congrArg unary; ring,
    by simp [gctxT3]; apply congrArg unary; ring,
    by simp [gctxT4]; apply congrArg unary; ring,
    by simp [gctxT5]; apply congrArg unary; ring,
    by simp [gctxT6]; apply congrArg unary; dsimp only [refVarCount]; ring,
    by simp [gctxOff2]; apply congrArg unary; ring, by simp [gctxOff3]; apply congrArg unary; ring,
    by simp [gctxOff4]; apply congrArg unary; ring, by simp [gctxOff5]; apply congrArg unary; ring,
    by simp [gctxOff6]; apply congrArg unary; ring,
    by simp [gctxK], by simp [gctxP2K], by simp [gctxSK]⟩

/-- Word-level `(block, offset)` projection corresponding to `(rrefMentionIndex x, symToOffset (decodeRRefSym x))`. -/
def rrefToBlockPairW (gctx xW : BWord) : BWord :=
  let nW := gctxN gctx
  let mW := gctxM gctx
  let sW := gctxS gctx
  if !unaryLeW (gctxT1 gctx) xW then
    let qr := unaryDivModW xW nW
    pairWord (fstWord qr) (sndWord qr)
  else if !unaryLeW (gctxT2 gctx) xW then
    let qr := unaryDivModW (unarySubW xW (gctxT1 gctx)) nW
    pairWord (fstWord qr) (unaryAddW nW (sndWord qr))
  else if !unaryLeW (gctxT3 gctx) xW then
    let qr := unaryDivModW (unarySubW xW (gctxT2 gctx)) (true :: nW)
    pairWord (fstWord qr) (unaryAddW (gctxOff2 gctx) (sndWord qr))
  else if !unaryLeW (gctxT4 gctx) xW then
    let qr := unaryDivModW (unarySubW xW (gctxT3 gctx)) (true :: mW)
    pairWord (fstWord qr) (unaryAddW (gctxOff3 gctx) (sndWord qr))
  else if !unaryLeW (gctxT5 gctx) xW then
    let qr := unaryDivModW (unarySubW xW (gctxT4 gctx)) (true :: sW)
    pairWord (fstWord qr) (unaryAddW (gctxOff4 gctx) (sndWord qr))
  else if !unaryLeW (gctxT6 gctx) xW then
    let qr := unaryDivModW (unarySubW xW (gctxT5 gctx)) (true :: sW)
    pairWord (fstWord qr) (unaryAddW (gctxOff5 gctx) (sndWord qr))
  else
    pairWord (unarySubW xW (gctxT6 gctx)) (gctxOff6 gctx)

/-- Word-level re-indexing map `rrefToBlockVar x = blockVar u off = u * ℓ + off`. -/
def rrefToBlockVarW (gctx xW : BWord) : BWord :=
  let uoff := rrefToBlockPairW gctx xW
  unaryAddW (unaryMulW (fstWord uoff) (gctxL gctx)) (sndWord uoff)

private theorem divmod_block_aux {s : Nat} (u b p : Nat) (hu : u < s) (hb : b < p) :
    0 < p ∧ (u * p + b) / p = u ∧ (u * p + b) % p = b ∧ u * p + b < s * p := by
  have hp : 0 < p := Nat.lt_of_le_of_lt (Nat.zero_le _) hb
  have hd : (u * p + b) / p = u := by
    rw [Nat.mul_comm, Nat.mul_add_div hp, Nat.div_eq_of_lt hb, Nat.add_zero]
  have hm : (u * p + b) % p = b := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
  have hlt : u * p + b < s * p :=
    lt_of_lt_of_le (Nat.add_lt_add_left hb _)
      (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right p hu)
  exact ⟨hp, hd, hm, hlt⟩

/-- Exact specification of `rrefToBlockVarW`: matches `rrefToBlockVar x` on valid `GKMPWordCtxOK`. -/
theorem rrefToBlockVarW_eq {n m s k : Nat} {gctx : BWord} (hc : GKMPWordCtxOK n m s k gctx)
    (x : Fin (rrefVarCount n m s)) :
    rrefToBlockVarW gctx (unary x.val) = unary (rrefToBlockVar x).val := by
  have hℓ := rrefBlockLen_pos n m s
  have hblk_sym : ∀ sym : RRefSym n m s,
      (rrefToBlockVar (encodeRRefSym sym)).val =
        (rrefMentionIndex (encodeRRefSym sym)).val * rrefBlockLen n m s +
          (offsetOf hℓ (rrefToBlockVar (encodeRRefSym sym))).val := fun sym => by
    nth_rw 1 [← blockVar_blockOf_offsetOf hℓ (rrefToBlockVar (encodeRRefSym sym)),
      blockOf_rrefToBlockVar]; rfl
  dsimp only [rrefToBlockVarW, rrefToBlockPairW]
  rw [hc.hn, hc.hm, hc.hs, hc.hl, hc.ht1, hc.ht2, hc.ht3, hc.ht4, hc.ht5, hc.ht6,
    hc.hoff2, hc.hoff3, hc.hoff4, hc.hoff5, hc.hoff6]
  simp only [unaryLeW_eq]
  rw [← encodeRRefSym_decodeRRefSym x]
  cases decodeRRefSym x with
  | d u i b =>
      obtain ⟨hn, hdiv, hmod, hu_lt⟩ := divmod_block_aux u.val i.val n u.isLt i.isLt
      have hidx : rrefMentionIndex (encodeRRefSym (RRefSym.d (n := n) (m := m) (s := s) u i b)) = u := by
        dsimp only [rrefMentionIndex]; rw [decodeRRefSym_encodeRRefSym]; rfl
      have hoff : (offsetOf hℓ (rrefToBlockVar (encodeRRefSym (RRefSym.d (n := n) (m := m) (s := s) u i b)))).val =
          if b then n + i.val else i.val := by
        rw [offsetOf_rrefToBlockVar_encodeRRefSym]; cases b <;> rfl
      rw [hblk_sym, hidx, hoff]; simp only [encodeRRefSym, rrefVarD, liftRefVar, refVarD]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add,
          show ¬ (s * n ≤ u.val * n + i.val) by omega, decide_false, Bool.not_false, ↓reduceIte,
          fstWord_pairWord, sndWord_pairWord, unaryDivModW_eq _ n hn, unaryMulW_eq, unaryAddW_eq, hdiv, hmod]
      · simp only [↓reduceIte, Nat.le_add_right, show ¬ (2 * (s * n) ≤ s * n + (u.val * n + i.val)) by omega,
          decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, unarySubW_eq,
          fstWord_pairWord, sndWord_pairWord,
          show s * n + (u.val * n + i.val) - s * n = u.val * n + i.val by omega,
          unaryDivModW_eq _ n hn, unaryAddW_eq, unaryMulW_eq, hdiv, hmod]
  | v u i =>
      obtain ⟨hn1, hdiv, hmod, hu_lt⟩ := divmod_block_aux u.val i.val (n + 1) u.isLt i.isLt
      have hidx : rrefMentionIndex (encodeRRefSym (RRefSym.v (n := n) (m := m) (s := s) u i)) = u := by
        dsimp only [rrefMentionIndex]; rw [decodeRRefSym_encodeRRefSym]; rfl
      have hoff : (offsetOf hℓ (rrefToBlockVar (encodeRRefSym (RRefSym.v (n := n) (m := m) (s := s) u i)))).val =
          2 * n + i.val := by rw [offsetOf_rrefToBlockVar_encodeRRefSym]
      rw [hblk_sym, hidx, hoff]; simp only [encodeRRefSym, rrefVarV, liftRefVar, refVarV]
      have hcons : true :: unary n = unary (n + 1) := by simp [unary, List.replicate_succ]
      simp only [show s * n ≤ 2 * (s * n) + (u.val * (n + 1) + i.val) by omega, Nat.le_add_right,
        show ¬ (2 * (s * n) + s * (n + 1) ≤ 2 * (s * n) + (u.val * (n + 1) + i.val)) by omega,
        decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
        unarySubW_eq, hcons, fstWord_pairWord, sndWord_pairWord,
        show 2 * (s * n) + (u.val * (n + 1) + i.val) - 2 * (s * n) = u.val * (n + 1) + i.val by omega,
        unaryDivModW_eq _ (n + 1) hn1, unaryAddW_eq, unaryMulW_eq, hdiv, hmod]
  | ax u j =>
      obtain ⟨hm1, hdiv, hmod, hu_lt⟩ := divmod_block_aux u.val j.val (m + 1) u.isLt j.isLt
      have hidx : rrefMentionIndex (encodeRRefSym (RRefSym.ax (n := n) (m := m) (s := s) u j)) = u := by
        dsimp only [rrefMentionIndex]; rw [decodeRRefSym_encodeRRefSym]; rfl
      have hoff : (offsetOf hℓ (rrefToBlockVar (encodeRRefSym (RRefSym.ax (n := n) (m := m) (s := s) u j)))).val =
          3 * n + 1 + j.val := by rw [offsetOf_rrefToBlockVar_encodeRRefSym]
      rw [hblk_sym, hidx, hoff]; simp only [encodeRRefSym, rrefVarI, liftRefVar, refVarI]
      have hcons : true :: unary m = unary (m + 1) := by simp [unary, List.replicate_succ]
      simp only [show s * n ≤ 2 * (s * n) + s * (n + 1) + (u.val * (m + 1) + j.val) by omega,
        show 2 * (s * n) ≤ 2 * (s * n) + s * (n + 1) + (u.val * (m + 1) + j.val) by omega,
        Nat.le_add_right,
        show ¬ (2 * (s * n) + s * (n + 1) + s * (m + 1) ≤
          2 * (s * n) + s * (n + 1) + (u.val * (m + 1) + j.val)) by omega,
        decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
        unarySubW_eq, hcons, fstWord_pairWord, sndWord_pairWord,
        show 2 * (s * n) + s * (n + 1) + (u.val * (m + 1) + j.val) - (2 * (s * n) + s * (n + 1)) =
          u.val * (m + 1) + j.val by omega,
        unaryDivModW_eq _ (m + 1) hm1, unaryAddW_eq, unaryMulW_eq, hdiv, hmod]
  | l u v =>
      obtain ⟨hs1, hdiv, hmod, hu_lt⟩ := divmod_block_aux u.val v.val (s + 1) u.isLt v.isLt
      have hidx : rrefMentionIndex (encodeRRefSym (RRefSym.l (n := n) (m := m) (s := s) u v)) = u := by
        dsimp only [rrefMentionIndex]; rw [decodeRRefSym_encodeRRefSym]; rfl
      have hoff : (offsetOf hℓ (rrefToBlockVar (encodeRRefSym (RRefSym.l (n := n) (m := m) (s := s) u v)))).val =
          3 * n + m + 2 + v.val := by rw [offsetOf_rrefToBlockVar_encodeRRefSym]
      rw [hblk_sym, hidx, hoff]; simp only [encodeRRefSym, rrefVarL, liftRefVar, refVarL]
      have hcons : true :: unary s = unary (s + 1) := by simp [unary, List.replicate_succ]
      simp only [show s * n ≤ 2 * (s * n) + s * (n + 1) + s * (m + 1) + (u.val * (s + 1) + v.val) by omega,
        show 2 * (s * n) ≤ 2 * (s * n) + s * (n + 1) + s * (m + 1) + (u.val * (s + 1) + v.val) by omega,
        show 2 * (s * n) + s * (n + 1) ≤
          2 * (s * n) + s * (n + 1) + s * (m + 1) + (u.val * (s + 1) + v.val) by omega,
        Nat.le_add_right,
        show ¬ (2 * (s * n) + s * (n + 1) + s * (m + 1) + s * (s + 1) ≤
          2 * (s * n) + s * (n + 1) + s * (m + 1) + (u.val * (s + 1) + v.val)) by omega,
        decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
        unarySubW_eq, hcons, fstWord_pairWord, sndWord_pairWord,
        show 2 * (s * n) + s * (n + 1) + s * (m + 1) + (u.val * (s + 1) + v.val) -
          (2 * (s * n) + s * (n + 1) + s * (m + 1)) = u.val * (s + 1) + v.val by omega,
        unaryDivModW_eq _ (s + 1) hs1, unaryAddW_eq, unaryMulW_eq, hdiv, hmod]
  | r u v =>
      obtain ⟨hs1, hdiv, hmod, hu_lt⟩ := divmod_block_aux u.val v.val (s + 1) u.isLt v.isLt
      have hidx : rrefMentionIndex (encodeRRefSym (RRefSym.r (n := n) (m := m) (s := s) u v)) = u := by
        dsimp only [rrefMentionIndex]; rw [decodeRRefSym_encodeRRefSym]; rfl
      have hoff : (offsetOf hℓ (rrefToBlockVar (encodeRRefSym (RRefSym.r (n := n) (m := m) (s := s) u v)))).val =
          3 * n + m + s + 3 + v.val := by rw [offsetOf_rrefToBlockVar_encodeRRefSym]
      rw [hblk_sym, hidx, hoff]; simp only [encodeRRefSym, rrefVarR, liftRefVar, refVarR]
      have hcons : true :: unary s = unary (s + 1) := by simp [unary, List.replicate_succ]
      simp only [
        show s * n ≤ 2 * (s * n) + s * (n + 1) + s * (m + 1) + s * (s + 1) + (u.val * (s + 1) + v.val) by omega,
        show 2 * (s * n) ≤
          2 * (s * n) + s * (n + 1) + s * (m + 1) + s * (s + 1) + (u.val * (s + 1) + v.val) by omega,
        show 2 * (s * n) + s * (n + 1) ≤
          2 * (s * n) + s * (n + 1) + s * (m + 1) + s * (s + 1) + (u.val * (s + 1) + v.val) by omega,
        show 2 * (s * n) + s * (n + 1) + s * (m + 1) ≤
          2 * (s * n) + s * (n + 1) + s * (m + 1) + s * (s + 1) + (u.val * (s + 1) + v.val) by omega,
        Nat.le_add_right,
        show ¬ (refVarCount n m s ≤
          2 * (s * n) + s * (n + 1) + s * (m + 1) + s * (s + 1) + (u.val * (s + 1) + v.val)) by
          dsimp only [refVarCount]; omega,
        decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
        unarySubW_eq, hcons, fstWord_pairWord, sndWord_pairWord,
        show 2 * (s * n) + s * (n + 1) + s * (m + 1) + s * (s + 1) + (u.val * (s + 1) + v.val) -
          (2 * (s * n) + s * (n + 1) + s * (m + 1) + s * (s + 1)) = u.val * (s + 1) + v.val by omega,
        unaryDivModW_eq _ (s + 1) hs1, unaryAddW_eq, unaryMulW_eq, hdiv, hmod]
  | p u =>
      have hidx : rrefMentionIndex (encodeRRefSym (RRefSym.p (n := n) (m := m) (s := s) u)) = u := by
        dsimp only [rrefMentionIndex]; rw [decodeRRefSym_encodeRRefSym]; rfl
      have hoff : (offsetOf hℓ (rrefToBlockVar (encodeRRefSym (RRefSym.p (n := n) (m := m) (s := s) u)))).val =
          3 * n + m + 2 * s + 4 := by rw [offsetOf_rrefToBlockVar_encodeRRefSym]
      rw [hblk_sym, hidx, hoff]; simp only [encodeRRefSym, rrefVarP]
      have hrc : refVarCount n m s =
          2 * (s * n) + s * (n + 1) + s * (m + 1) + s * (s + 1) + s * (s + 1) := by
        dsimp only [refVarCount]; ring
      simp only [show s * n ≤ refVarCount n m s + u.val by omega,
        show 2 * (s * n) ≤ refVarCount n m s + u.val by omega,
        show 2 * (s * n) + s * (n + 1) ≤ refVarCount n m s + u.val by omega,
        show 2 * (s * n) + s * (n + 1) + s * (m + 1) ≤ refVarCount n m s + u.val by omega,
        show 2 * (s * n) + s * (n + 1) + s * (m + 1) + s * (s + 1) ≤ refVarCount n m s + u.val by omega,
        Nat.le_add_right, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        unarySubW_eq, fstWord_pairWord, sndWord_pairWord, Nat.add_sub_cancel_left, unaryAddW_eq, unaryMulW_eq]

private theorem divmod_add_sub_len (gctx xW t d off : BWord) (hoff : off.length ≤ gctx.length) :
    (fstWord (pairWord (fstWord (unaryDivModW (unarySubW xW t) d))
      (unaryAddW off (sndWord (unaryDivModW (unarySubW xW t) d))))).length ≤ xW.length + 3 ∧
    (sndWord (pairWord (fstWord (unaryDivModW (unarySubW xW t) d))
      (unaryAddW off (sndWord (unaryDivModW (unarySubW xW t) d))))).length ≤ gctx.length + xW.length + 5 := by
  have hdm := unaryDivModW_length_le (unarySubW xW t) d
  have hs := unarySubW_length_le xW t
  have ha := unaryAddW_length_le off (sndWord (unaryDivModW (unarySubW xW t) d))
  simp only [fstWord_pairWord, sndWord_pairWord]; omega

private theorem rrefToBlockPairW_length_le (gctx xW : BWord) :
    (fstWord (rrefToBlockPairW gctx xW)).length ≤ xW.length + 3 ∧
    (sndWord (rrefToBlockPairW gctx xW)).length ≤ gctx.length + xW.length + 5 := by
  have hg := gctx_subword_length_le gctx
  dsimp only [rrefToBlockPairW]
  split_ifs
  · have h := unaryDivModW_length_le xW (gctxN gctx)
    simp only [fstWord_pairWord, sndWord_pairWord]; omega
  · exact divmod_add_sub_len gctx xW _ _ _ (by omega)
  · exact divmod_add_sub_len gctx xW _ _ _ (by omega)
  · exact divmod_add_sub_len gctx xW _ _ _ (by omega)
  · exact divmod_add_sub_len gctx xW _ _ _ (by omega)
  · exact divmod_add_sub_len gctx xW _ _ _ (by omega)
  · have hs := unarySubW_length_le xW (gctxT6 gctx)
    simp only [fstWord_pairWord, sndWord_pairWord]; omega

private theorem rrefToBlockVarW_length_le (gctx xW : BWord) :
    (rrefToBlockVarW gctx xW).length ≤ (gctx.length + 1) * xW.length + 4 * gctx.length + 6 := by
  dsimp only [rrefToBlockVarW]
  have hg := gctx_subword_length_le gctx
  have hp := rrefToBlockPairW_length_le gctx xW
  have ha := unaryAddW_length_le
    (unaryMulW (fstWord (rrefToBlockPairW gctx xW)) (gctxL gctx))
    (sndWord (rrefToBlockPairW gctx xW))
  have hm := unaryMulW_length_le (fstWord (rrefToBlockPairW gctx xW)) (gctxL gctx)
  have hmul : (fstWord (rrefToBlockPairW gctx xW)).length * (gctxL gctx).length ≤
      (xW.length + 3) * gctx.length := Nat.mul_le_mul hp.1 hg.2.2.2.1
  have h3g : (xW.length + 3) * gctx.length = gctx.length * xW.length + 3 * gctx.length := by ring
  rw [Nat.add_mul, Nat.one_mul]
  omega

/-- Polynomial-time closure of `rrefToBlockPairW`. -/
theorem core_rrefToBlockPairW_of {fg fx : BWord → BWord}
    (hg : CorePolyTimeFn fg) (hx : CorePolyTimeFn fx) :
    CorePolyTimeFn (fun x => rrefToBlockPairW (fg x) (fx x)) := by
  let p_n := core_gctxN hg
  let p_m := core_gctxM hg
  let p_s := core_gctxS hg
  let br0 := core_pair (core_fst_of (core_unaryDivModW_of hx p_n))
    (core_snd_of (core_unaryDivModW_of hx p_n))
  let qr1 := core_unaryDivModW_of (core_unarySubW_of hx (core_gctxT1 hg)) p_n
  let br1 := core_pair (core_fst_of qr1) (core_unaryAdd_of p_n (core_snd_of qr1))
  let qr2 := core_unaryDivModW_of (core_unarySubW_of hx (core_gctxT2 hg)) (core_consBit_of p_n true)
  let br2 := core_pair (core_fst_of qr2) (core_unaryAdd_of (core_gctxOff2 hg) (core_snd_of qr2))
  let qr3 := core_unaryDivModW_of (core_unarySubW_of hx (core_gctxT3 hg)) (core_consBit_of p_m true)
  let br3 := core_pair (core_fst_of qr3) (core_unaryAdd_of (core_gctxOff3 hg) (core_snd_of qr3))
  let qr4 := core_unaryDivModW_of (core_unarySubW_of hx (core_gctxT4 hg)) (core_consBit_of p_s true)
  let br4 := core_pair (core_fst_of qr4) (core_unaryAdd_of (core_gctxOff4 hg) (core_snd_of qr4))
  let qr5 := core_unaryDivModW_of (core_unarySubW_of hx (core_gctxT5 hg)) (core_consBit_of p_s true)
  let br5 := core_pair (core_fst_of qr5) (core_unaryAdd_of (core_gctxOff5 hg) (core_snd_of qr5))
  let br6 := core_pair (core_unarySubW_of hx (core_gctxT6 hg)) (core_gctxOff6 hg)
  refine (core_iteBool (core_unaryLeW_of (core_gctxT1 hg) hx)
    (core_iteBool (core_unaryLeW_of (core_gctxT2 hg) hx)
      (core_iteBool (core_unaryLeW_of (core_gctxT3 hg) hx)
        (core_iteBool (core_unaryLeW_of (core_gctxT4 hg) hx)
          (core_iteBool (core_unaryLeW_of (core_gctxT5 hg) hx)
            (core_iteBool (core_unaryLeW_of (core_gctxT6 hg) hx) br6 br5)
            br4)
          br3)
        br2)
      br1)
    br0).of_eq fun x => by
    dsimp only [rrefToBlockPairW]
    cases unaryLeW (gctxT1 (fg x)) (fx x) <;>
      cases unaryLeW (gctxT2 (fg x)) (fx x) <;>
      cases unaryLeW (gctxT3 (fg x)) (fx x) <;>
      cases unaryLeW (gctxT4 (fg x)) (fx x) <;>
      cases unaryLeW (gctxT5 (fg x)) (fx x) <;>
      cases unaryLeW (gctxT6 (fg x)) (fx x) <;>
      rfl

/-- Polynomial-time closure of `rrefToBlockVarW`. -/
theorem core_rrefToBlockVarW_of {fg fx : BWord → BWord}
    (hg : CorePolyTimeFn fg) (hx : CorePolyTimeFn fx) :
    CorePolyTimeFn (fun x => rrefToBlockVarW (fg x) (fx x)) :=
  core_unaryAdd_of (core_unaryMul_of (core_fst_of (core_rrefToBlockPairW_of hg hx)) (core_gctxL hg))
    (core_snd_of (core_rrefToBlockPairW_of hg hx))

/-- Word-level `rrefGroupedCNF` from precomputed `GKMPWordCtx` `gctx`. -/
def rrefGroupedFromCtxW (gctx cnfW : BWord) : BWord :=
  let rcnfW := rrefCNFW (gctxN gctx) (gctxS gctx) cnfW
  pairListMapW (fun cW g =>
    pairListMapW (fun ltW g' => pairWord (fstWord ltW) (rrefToBlockVarW g' (sndWord ltW))) cW g)
    rcnfW gctx

/-- Exact specification of `rrefGroupedFromCtxW` against `rrefGroupedCNF F s`. -/
theorem rrefGroupedFromCtxW_eq {n s k : Nat} {gctx : BWord} (F : CNF n)
    (hc : GKMPWordCtxOK n F.length s k gctx) :
    rrefGroupedFromCtxW gctx (encodeCNFW F) = encodeCNFW (rrefGroupedCNF F s) := by
  dsimp only [rrefGroupedFromCtxW, rrefGroupedCNF]
  rw [hc.hn, hc.hs, rrefCNFW_eq F s]
  dsimp only [encodeCNFW]
  have hcl : ∀ c : Clause (rrefVarCount n F.length s),
      pairListMapW (fun ltW g' => pairWord (fstWord ltW) (rrefToBlockVarW g' (sndWord ltW)))
        (encodeClauseW c) gctx =
      encodeClauseW (c.map fun lt => ⟨rrefToBlockVar lt.var, lt.sign⟩) := by
    intro c
    dsimp only [encodeClauseW]
    rw [pairListMapW_encode, List.map_map, List.map_map]
    apply congrArg encodePairList
    apply List.map_congr_left
    intro lt _
    dsimp only [Function.comp_def, encodeLitW]
    rw [fstWord_pairWord, sndWord_pairWord, rrefToBlockVarW_eq hc lt.var]
  rw [pairListMapW_encode, List.map_map, List.map_map]
  apply congrArg encodePairList
  apply List.map_congr_left
  intro c _
  exact hcl c

/-- Polynomial-time closure of `rrefGroupedFromCtxW`. -/
theorem core_rrefGroupedFromCtxW_of {fg fc : BWord → BWord}
    (hg : CorePolyTimeFn fg) (hc : CorePolyTimeFn fc) :
    CorePolyTimeFn (fun x => rrefGroupedFromCtxW (fg x) (fc x)) := by
  let litMap : BWord → BWord → BWord := fun ltW g =>
    pairWord (fstWord ltW) (rrefToBlockVarW g (sndWord ltW))
  have hlit : CorePolyTimeFn (fun p => litMap (fstWord p) (sndWord p)) :=
    core_pair (core_fst_of core_fst) (core_rrefToBlockVarW_of core_snd (core_snd_of core_fst))
  let clsMap : BWord → BWord → BWord := fun cW g => pairListMapW litMap cW g
  have hcls : CorePolyTimeFn (fun p => clsMap (fstWord p) (sndWord p)) :=
    core_pairListPolyMapW_of core_fst core_snd hlit 3 1 10 (fun p item => by
      dsimp only [litMap]
      rw [pairWord_length, Nat.pow_one]
      have h1 := fstWord_length_le item
      have h2 := sndWord_length_le item
      have hv := rrefToBlockVarW_length_le (sndWord p) (sndWord item)
      have hsp := sndWord_length_le p
      have hmul1 : (sndWord p).length * (sndWord item).length ≤ p.length * item.length :=
        Nat.mul_le_mul hsp h2
      have h2eq : 3 * (p.length + 1) * item.length = 3 * (p.length * item.length) + 3 * item.length := by ring
      have h10 : 10 * (p.length + 1) = 10 * p.length + 10 := by ring
      rw [Nat.add_mul, Nat.one_mul] at hv
      rw [h2eq, h10]
      omega)
  have hrcnf := core_rrefCNFW (core_gctxN hg) (core_gctxS hg) hc
  obtain ⟨Cg, Dg, hCg⟩ := core_out_len_bound hg
  refine core_pairListPolyMapW_of hrcnf hg hcls (24 * (Cg + 1)) Dg 0 (fun x item => by
    have hpm := pairListMapW_length_le litMap item (fg x)
      ((fg x).length + 3) (4 * (fg x).length + 7) 0 (fun it => by
      dsimp only [litMap]
      rw [pairWord_length, Nat.pow_zero, Nat.mul_one]
      have h1 := fstWord_length_le it
      have h2 := sndWord_length_le it
      have hv := rrefToBlockVarW_length_le (fg x) (sndWord it)
      have ha : (fg x).length * (sndWord it).length ≤ (fg x).length * it.length :=
        Nat.mul_le_mul_left _ h2
      have hm : ((fg x).length + 3) * it.length = (fg x).length * it.length + 3 * it.length := by ring
      rw [Nat.add_mul, Nat.one_mul] at hv
      omega)
    rw [Nat.pow_zero, Nat.mul_one] at hpm
    have hgbd := hCg x
    have h1x : 1 ≤ (x.length + 1) ^ Dg := Nat.pow_pos (Nat.succ_pos _)
    have hg1 : (fg x).length + 1 ≤ (Cg + 1) * (x.length + 1) ^ Dg := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hlin : (2 * ((fg x).length + 3) + 2 * (4 * (fg x).length + 7) + 1) * item.length ≤
        24 * ((fg x).length + 1) * item.length := by
      refine Nat.mul_le_mul_right _ ?_; omega
    have h23 : 24 * ((fg x).length + 1) * item.length ≤
        24 * (Cg + 1) * (x.length + 1) ^ Dg * item.length := by
      calc 24 * ((fg x).length + 1) * item.length
          ≤ 24 * ((Cg + 1) * (x.length + 1) ^ Dg) * item.length :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 24 hg1)
        _ = 24 * (Cg + 1) * (x.length + 1) ^ Dg * item.length := by ring
    exact le_trans hpm (le_trans hlin (le_trans h23 (Nat.le_add_right _ _))))

/-- Word-level `clauseBlocks` on `(lW, encodeClauseW c)`. -/
def clauseBlocksW (lW cW : BWord) : BWord :=
  cpListDedupRightW (pairListMapW (fun ltW l => unaryDivW (sndWord ltW) l) cW lW)

private theorem cp_pair_len_le_self {z : BWord} (hz : z ≠ []) :
    2 * (fstWord z).length + (sndWord z).length + 1 ≤ z.length := by
  rcases hu : unpairWord z with _ | ⟨a, b⟩
  · simp only [fstWord, sndWord, hu, Option.getD_none, List.length_nil]
    cases z with | nil => exact absurd rfl hz | cons _ _ => simp
  · have hu' := hu; simp only [unpairWord] at hu'
    rcases hp : SATCertificate.parseUnary z with _ | ⟨n, rest⟩
    · rw [hp] at hu'; simp at hu'
    · rw [hp] at hu'; dsimp only at hu'; split_ifs at hu' with hle
      simp only [Option.some.injEq, Prod.mk.injEq] at hu'; rcases hu' with ⟨rfl, rfl⟩
      simp only [fstWord, sndWord, hu, Option.getD_some]
      rw [SATCertificate.parseUnary_sound hp, List.length_append, SATCertificate.unary_length,
        List.length_take, List.length_drop, Nat.min_eq_left hle]; omega

private theorem clauseBlocksW_length_le (lW cW : BWord) :
    (clauseBlocksW lW cW).length ≤ 14 * cW.length + 1 := by
  dsimp only [clauseBlocksW]
  have hd : ∀ xs : BWord, (cpListDedupRightW xs).length ≤ 2 * xs.length + 1 := by
    intro xs; dsimp only [cpListDedupRightW]; have hrev := pairListReverseW_length_le xs
    have hgen : ∀ (bits rem st : BWord),
        st.length + 2 * rem.length ≤ 2 * (pairListReverseW xs).length + 1 →
        (sndWord (bits.foldl (fun acc _ =>
          let r := fstWord acc; let s := sndWord acc
          if r.isEmpty then acc else pairWord (sndWord r)
            (if cpListMemW (fstWord r) s == [true] then s else pairWord (fstWord r) s))
          (pairWord rem st))).length ≤ 2 * (pairListReverseW xs).length + 1 := by
      intro bits
      induction bits with
      | nil => intro rem st hle; rw [List.foldl_nil, sndWord_pairWord]; omega
      | cons _ bs ih =>
          intro rem st hle; rw [List.foldl_cons, fstWord_pairWord, sndWord_pairWord]
          cases rem with
          | nil => simp only [List.isEmpty_nil, ↓reduceIte]; exact ih [] st hle
          | cons b br =>
              simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]; apply ih
              have hlt := cp_pair_len_le_self (z := b :: br) (by simp)
              split_ifs <;> [omega; (rw [pairWord_length]; omega)]
    have h0 := hgen (pairListReverseW xs) (pairListReverseW xs) (encodePairList []) (by simp [encodePairList])
    dsimp only [pairListStateFoldl] at *; omega
  have hm := pairListMapW_length_le (fun ltW l => unaryDivW (sndWord ltW) l) cW lW 1 2 0 (fun it => by
    have h1 := unaryDivW_length_le (sndWord it) lW; have h2 := sndWord_length_le it
    rw [Nat.pow_zero, Nat.mul_one]; omega)
  rw [Nat.pow_zero, Nat.mul_one] at hm
  have h1 := hd (pairListMapW (fun ltW l => unaryDivW (sndWord ltW) l) cW lW); omega

/-- Exact specification of `clauseBlocksW` against `SimplexDAGLiftingCore.clauseBlocks`. -/
theorem clauseBlocksW_eq {N ℓ : Nat} (hℓ : 0 < ℓ) (c : Clause (N * ℓ)) :
    clauseBlocksW (unary ℓ) (encodeClauseW c) =
      encodePairList ((clauseBlocks hℓ c).map fun i => unary i.val) := by
  dsimp only [clauseBlocksW, clauseBlocks, encodeClauseW]
  rw [pairListMapW_encode, List.map_map, cpListDedupRightW_eq]
  apply congrArg encodePairList
  have hinj : Function.Injective (fun i : Fin N => unary i.val) := fun a b h =>
    Fin.ext (unary_inj h)
  rw [← dedup_map_inj hinj, List.map_map]
  apply congrArg List.dedup
  apply List.map_congr_left
  intro lt _
  dsimp only [Function.comp_def, encodeLitW, blockOf]
  rw [sndWord_pairWord, unaryDivW_eq lt.var.val ℓ hℓ]

/-- Polynomial-time closure of `clauseBlocksW`. -/
theorem core_clauseBlocksW_of {fl fc : BWord → BWord}
    (hl : CorePolyTimeFn fl) (hc : CorePolyTimeFn fc) :
    CorePolyTimeFn (fun x => clauseBlocksW (fl x) (fc x)) := by
  have hdiv : CorePolyTimeFn (fun p => unaryDivW (sndWord (fstWord p)) (sndWord p)) :=
    core_unaryDivW_of (core_snd_of core_fst) core_snd
  exact core_cpListDedupRightW_of (core_pairListPolyMapW_of hc hl hdiv 1 0 2 (fun x it => by
    have h1 := unaryDivW_length_le (sndWord it) (fl x)
    have h2 := sndWord_length_le it
    rw [Nat.pow_zero, Nat.mul_one]
    omega))

/-- Word-level `ptrMismatchLits i q`: selector literals `¬(x_{i,b} = q_b)` for `b < k`. -/
def ptrMismatchLitsW (kW iW qW : BWord) : BWord :=
  pairListMapW
    (fun bW p => pairWord [!(unaryTestBitW (sndWord p) bW == [true])] (unaryAddW (fstWord p) bW))
    (natRangeW kW) (pairWord (unaryMulW iW kW) qW)

/-- Exact specification of `ptrMismatchLitsW` against `SimplexDAGLiftingCore.ptrMismatchLits`. -/
theorem ptrMismatchLitsW_eq {N ℓ k : Nat} (i : Fin N) (q : Fin (2 ^ k)) :
    ptrMismatchLitsW (unary k) (unary i.val) (unary q.val) =
      encodeClauseW (ptrMismatchLits (ℓ := ℓ) i q) := by
  dsimp only [ptrMismatchLitsW, ptrMismatchLits, encodeClauseW]
  have hnr : natRangeW (unary k) = encodePairList ((List.finRange k).map fun b => unary b.val) := by
    rw [natRangeW_eq, ← finRange_map_val k, List.map_map]
    rfl
  rw [unaryMulW_eq, hnr, pairListMapW_encode, List.map_map, List.map_map]
  apply congrArg encodePairList
  apply List.map_congr_left
  intro b _
  dsimp only [Function.comp_def, encodeLitW, aliceBitVar]
  rw [fstWord_pairWord, sndWord_pairWord, unaryAddW_eq, unaryTestBitW_eq]
  cases q.val.testBit b.val <;> rfl

private theorem natRangeW_length_poly :
    ∃ C D : Nat, ∀ kW : BWord, (natRangeW kW).length ≤ C * (kW.length + 1) ^ D :=
  core_out_len_bound (core_natRangeW_of core_id)

private theorem mkPairsW_length_poly :
    ∃ C D : Nat, ∀ aW bW : BWord, (mkPairsW aW bW).length ≤ C * (aW.length + bW.length + 1) ^ D := by
  obtain ⟨C, D, hC⟩ := core_out_len_bound (core_mkPairsW_of core_fst core_snd)
  refine ⟨C * 2 ^ D, D, fun a b => ?_⟩
  have h := hC (pairWord a b)
  rw [fstWord_pairWord, sndWord_pairWord, pairWord_length] at h
  have hpow : (2 * a.length + b.length + 1 + 1) ^ D ≤ (2 * (a.length + b.length + 1)) ^ D :=
    Nat.pow_le_pow_left (by omega) D
  rw [Nat.mul_pow] at hpow
  calc (mkPairsW a b).length ≤ C * (2 * a.length + b.length + 1 + 1) ^ D := h
    _ ≤ C * (2 ^ D * (a.length + b.length + 1) ^ D) := Nat.mul_le_mul_left C hpow
    _ = C * 2 ^ D * (a.length + b.length + 1) ^ D := by rw [Nat.mul_assoc]

/-- Polynomial-time closure of `ptrMismatchLitsW`. -/
theorem core_ptrMismatchLitsW_of {fk fi fq : BWord → BWord}
    (hk : CorePolyTimeFn fk) (hi : CorePolyTimeFn fi) (hq : CorePolyTimeFn fq) :
    CorePolyTimeFn (fun x => ptrMismatchLitsW (fk x) (fi x) (fq x)) := by
  let stepFn : BWord → BWord → BWord := fun bW p =>
    pairWord [!(unaryTestBitW (sndWord p) bW == [true])] (unaryAddW (fstWord p) bW)
  have hstep : CorePolyTimeFn (fun q => stepFn (fstWord q) (sndWord q)) := by
    let p_b := core_fst
    let p_p := core_snd
    let p_tb := core_unaryTestBitW_of (core_snd_of p_p) p_b
    let p_cond := core_eq p_tb (core_const [true])
    let p_sgn := core_ite p_cond (core_const [false]) (core_const [true])
    refine (core_pair p_sgn (core_unaryAdd_of (core_fst_of p_p) p_b)).of_eq fun q => ?_
    dsimp only [stepFn]
    cases (unaryTestBitW (sndWord (sndWord q)) (fstWord q) == [true]) <;> rfl
  obtain ⟨Cu, Du, hCu⟩ := core_out_len_bound (core_unaryMul_of hi hk)
  refine core_pairListPolyMapW_of (core_natRangeW_of hk) (core_pair (core_unaryMul_of hi hk) hq)
    hstep 1 Du (Cu + 6) (fun x bW => by
    rw [pairWord_length, List.length_singleton]
    have ha := unaryAddW_length_le (unaryMulW (fi x) (fk x)) bW
    rw [fstWord_pairWord]
    have hmul := hCu x
    have h1 : 1 ≤ (x.length + 1) ^ Du := Nat.pow_pos (Nat.succ_pos _)
    have hbm : bW.length ≤ 1 * (x.length + 1) ^ Du * bW.length := by
      rw [Nat.one_mul]
      exact Nat.le_mul_of_pos_left bW.length h1
    rw [Nat.add_mul]
    omega)

private theorem ptrMismatchLitsW_length_le (kW iW qW : BWord) :
    ∃ Cn Dn : Nat, (ptrMismatchLitsW kW iW qW).length ≤
      (2 * (iW.length * kW.length) + 17) * (Cn * (kW.length + 1) ^ Dn) := by
  obtain ⟨Cn, Dn, hCn⟩ := natRangeW_length_poly
  refine ⟨Cn, Dn, ?_⟩
  dsimp only [ptrMismatchLitsW]
  have hm := pairListMapW_length_le
    (fun bW p => pairWord [!(unaryTestBitW (sndWord p) bW == [true])] (unaryAddW (fstWord p) bW))
    (natRangeW kW) (pairWord (unaryMulW iW kW) qW) 1 (iW.length * kW.length + 7) 0 (fun bW => by
      rw [pairWord_length, List.length_singleton, Nat.pow_zero, Nat.mul_one, fstWord_pairWord]
      have ha := unaryAddW_length_le (unaryMulW iW kW) bW
      have hm1 := unaryMulW_length_le iW kW
      omega)
  rw [Nat.pow_zero, Nat.mul_one] at hm
  have h1 : 2 * 1 + 2 * (iW.length * kW.length + 7) + 1 = 2 * (iW.length * kW.length) + 17 := by ring
  rw [h1] at hm
  exact le_trans hm (Nat.mul_le_mul_left _ (hCn kW))

/-- Lift a single Bob matrix literal inside `blockLiftCNF`. -/
def liftLitBobW (ltW arg : BWord) : BWord :=
  let gctx := fstWord arg
  let b0W := fstWord (fstWord (sndWord arg))
  let b1W := sndWord (fstWord (sndWord arg))
  let q0W := fstWord (sndWord (sndWord arg))
  let q1W := sndWord (sndWord (sndWord arg))
  let qr := unaryDivModW (sndWord ltW) (gctxL gctx)
  let iW := fstWord qr
  let jW := sndWord qr
  let qW := if iW == b0W then q0W else if iW == b1W then q1W else [false]
  let ilj := unaryAddW (unaryMulW iW (gctxL gctx)) jW
  let bobVar := unaryAddW (gctxSK gctx) (unaryAddW (unaryMulW ilj (gctxP2K gctx)) qW)
  pairWord (fstWord ltW) bobVar

private theorem core_liftLitBobW :
    CorePolyTimeFn (fun p => liftLitBobW (fstWord p) (sndWord p)) := by
  let p_lt := core_fst
  let p_arg := core_snd
  let p_g := core_fst_of p_arg
  let p_b0 := core_fst_of (core_fst_of (core_snd_of p_arg))
  let p_b1 := core_snd_of (core_fst_of (core_snd_of p_arg))
  let p_q0 := core_fst_of (core_snd_of (core_snd_of p_arg))
  let p_q1 := core_snd_of (core_snd_of (core_snd_of p_arg))
  let p_qr := core_unaryDivModW_of (core_snd_of p_lt) (core_gctxL p_g)
  let p_i := core_fst_of p_qr
  let p_j := core_snd_of p_qr
  let p_q := core_iteBool (core_eq p_i p_b0) p_q0
    (core_iteBool (core_eq p_i p_b1) p_q1 (core_const [false]))
  let p_ilj := core_unaryAdd_of (core_unaryMul_of p_i (core_gctxL p_g)) p_j
  let p_bob := core_unaryAdd_of (core_gctxSK p_g)
    (core_unaryAdd_of (core_unaryMul_of p_ilj (core_gctxP2K p_g)) p_q)
  exact (core_pair (core_fst_of p_lt) p_bob).of_eq fun _ => rfl

private theorem liftLitBobW_length_le (ltW gctx b0W b1W q0W q1W : BWord) :
    (liftLitBobW ltW (pairWord gctx (pairWord (pairWord b0W b1W) (pairWord q0W q1W)))).length ≤
      4 * (gctx.length + 1) ^ 2 * ltW.length +
        (4 * (gctx.length + 1) ^ 2 + (pairWord q0W q1W).length) := by
  dsimp only [liftLitBobW]
  simp only [fstWord_pairWord, sndWord_pairWord, pairWord_length]
  have hg := gctx_subword_length_le gctx
  have hgL : (gctxL gctx).length ≤ gctx.length := hg.2.2.2.1
  have hgP : (gctxP2K gctx).length ≤ gctx.length := hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hgSK : (gctxSK gctx).length ≤ gctx.length := hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hlt1 := fstWord_length_le ltW
  have hlt2 := sndWord_length_le ltW
  have hdm := unaryDivModW_length_le (sndWord ltW) (gctxL gctx)
  have hq : (if fstWord (unaryDivModW (sndWord ltW) (gctxL gctx)) == b0W then q0W
      else if fstWord (unaryDivModW (sndWord ltW) (gctxL gctx)) == b1W then q1W else [false]).length ≤
      2 * q0W.length + q1W.length + 1 := by
    by_cases h1 : fstWord (unaryDivModW (sndWord ltW) (gctxL gctx)) == b0W
    · simp [h1]; omega
    · by_cases h2 : fstWord (unaryDivModW (sndWord ltW) (gctxL gctx)) == b1W
      · simp [h1, h2]; omega
      · simp [h1, h2]
  have hilj_le : (unaryAddW (unaryMulW (fstWord (unaryDivModW (sndWord ltW) (gctxL gctx))) (gctxL gctx))
      (sndWord (unaryDivModW (sndWord ltW) (gctxL gctx)))).length ≤
      (gctx.length + 1) * ltW.length + 2 * gctx.length + 3 := by
    have ha1 := unaryAddW_length_le
      (unaryMulW (fstWord (unaryDivModW (sndWord ltW) (gctxL gctx))) (gctxL gctx))
      (sndWord (unaryDivModW (sndWord ltW) (gctxL gctx)))
    have hm1 := unaryMulW_length_le (fstWord (unaryDivModW (sndWord ltW) (gctxL gctx))) (gctxL gctx)
    have hi : (fstWord (unaryDivModW (sndWord ltW) (gctxL gctx))).length ≤ ltW.length + 2 := by omega
    have hj : (sndWord (unaryDivModW (sndWord ltW) (gctxL gctx))).length ≤ ltW.length + 2 := by omega
    have hil : (fstWord (unaryDivModW (sndWord ltW) (gctxL gctx))).length * (gctxL gctx).length ≤
        (ltW.length + 2) * gctx.length := Nat.mul_le_mul hi hgL
    have hmul : (ltW.length + 2) * gctx.length = gctx.length * ltW.length + 2 * gctx.length := by ring
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hm2 := unaryMulW_length_le
    (unaryAddW (unaryMulW (fstWord (unaryDivModW (sndWord ltW) (gctxL gctx))) (gctxL gctx))
      (sndWord (unaryDivModW (sndWord ltW) (gctxL gctx)))) (gctxP2K gctx)
  have ha2 := unaryAddW_length_le
    (unaryMulW (unaryAddW (unaryMulW (fstWord (unaryDivModW (sndWord ltW) (gctxL gctx))) (gctxL gctx))
      (sndWord (unaryDivModW (sndWord ltW) (gctxL gctx)))) (gctxP2K gctx))
    (if fstWord (unaryDivModW (sndWord ltW) (gctxL gctx)) == b0W then q0W
      else if fstWord (unaryDivModW (sndWord ltW) (gctxL gctx)) == b1W then q1W else [false])
  have ha3 := unaryAddW_length_le (gctxSK gctx)
    (unaryAddW
      (unaryMulW (unaryAddW (unaryMulW (fstWord (unaryDivModW (sndWord ltW) (gctxL gctx))) (gctxL gctx))
        (sndWord (unaryDivModW (sndWord ltW) (gctxL gctx)))) (gctxP2K gctx))
      (if fstWord (unaryDivModW (sndWord ltW) (gctxL gctx)) == b0W then q0W
        else if fstWord (unaryDivModW (sndWord ltW) (gctxL gctx)) == b1W then q1W else [false]))
  have hp : (unaryAddW (unaryMulW (fstWord (unaryDivModW (sndWord ltW) (gctxL gctx))) (gctxL gctx))
      (sndWord (unaryDivModW (sndWord ltW) (gctxL gctx)))).length * (gctxP2K gctx).length ≤
      ((gctx.length + 1) * ltW.length + 2 * gctx.length + 3) * gctx.length :=
    Nat.mul_le_mul hilj_le hgP
  have hlt_sq : 4 * (gctx.length + 1) ^ 2 * ltW.length =
      (4 * (gctx.length * gctx.length) + 8 * gctx.length + 4) * ltW.length := by ring
  have hconst_sq : 4 * (gctx.length + 1) ^ 2 = 4 * (gctx.length * gctx.length) + 8 * gctx.length + 4 := by ring
  have hexp : ((gctx.length + 1) * ltW.length + 2 * gctx.length + 3) * gctx.length =
      (gctx.length * gctx.length + gctx.length) * ltW.length +
        2 * (gctx.length * gctx.length) + 3 * gctx.length := by ring
  have h1 : (gctx.length * gctx.length + gctx.length) * ltW.length + 2 * ltW.length ≤
      (4 * (gctx.length * gctx.length) + 8 * gctx.length + 4) * ltW.length := by
    have ha : ((gctx.length * gctx.length + gctx.length) + 2) * ltW.length ≤
        (4 * (gctx.length * gctx.length) + 8 * gctx.length + 4) * ltW.length :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul] at ha
    exact ha
  have hconst_le : gctx.length + (2 * (gctx.length * gctx.length) + 3 * gctx.length) + 4 ≤
      4 * (gctx.length * gctx.length) + 8 * gctx.length + 4 := by omega
  have hbob_le :
      2 * (fstWord ltW).length +
        (unaryAddW (gctxSK gctx) (unaryAddW (unaryMulW
          (unaryAddW (unaryMulW (fstWord (unaryDivModW (sndWord ltW) (gctxL gctx))) (gctxL gctx))
            (sndWord (unaryDivModW (sndWord ltW) (gctxL gctx)))) (gctxP2K gctx))
          (if fstWord (unaryDivModW (sndWord ltW) (gctxL gctx)) == b0W then q0W
          else if fstWord (unaryDivModW (sndWord ltW) (gctxL gctx)) == b1W then q1W else [false]))).length +
        1 ≤
      (4 * (gctx.length * gctx.length) + 8 * gctx.length + 4) * ltW.length +
        ((4 * (gctx.length * gctx.length) + 8 * gctx.length + 4) + (2 * q0W.length + q1W.length + 1)) := by
    have hsum : (unaryAddW (unaryMulW (unaryAddW (unaryMulW
        (fstWord (unaryDivModW (sndWord ltW) (gctxL gctx))) (gctxL gctx))
        (sndWord (unaryDivModW (sndWord ltW) (gctxL gctx)))) (gctxP2K gctx))
        (if fstWord (unaryDivModW (sndWord ltW) (gctxL gctx)) == b0W then q0W
        else if fstWord (unaryDivModW (sndWord ltW) (gctxL gctx)) == b1W then q1W
        else [false])).length ≤
        (gctx.length * gctx.length + gctx.length) * ltW.length +
          2 * (gctx.length * gctx.length) + 3 * gctx.length + 1 + (2 * q0W.length + q1W.length + 1) := by
      omega
    omega
  rw [hlt_sq, hconst_sq]
  exact hbob_le

/-- Assemble one lifted clause word from selector prefix `prefixW` and Bob literals. -/
def liftClauseCoreW (gctx cW b0W b1W q0W q1W prefixW : BWord) : BWord :=
  pairListConcatW prefixW
    (pairListMapW liftLitBobW cW (pairWord gctx (pairWord (pairWord b0W b1W) (pairWord q0W q1W))))

private theorem liftClauseCoreW_length_le (gctx cW b0W b1W q0W q1W prefixW : BWord) :
    (liftClauseCoreW gctx cW b0W b1W q0W q1W prefixW).length ≤
      prefixW.length + (16 * (gctx.length + 1) ^ 2 + 2 * (pairWord q0W q1W).length + 1) * cW.length := by
  dsimp only [liftClauseCoreW]
  have hc := pairListConcatW_length_le prefixW
    (pairListMapW liftLitBobW cW (pairWord gctx (pairWord (pairWord b0W b1W) (pairWord q0W q1W))))
  have hm := pairListMapW_length_le liftLitBobW cW
    (pairWord gctx (pairWord (pairWord b0W b1W) (pairWord q0W q1W)))
    (4 * (gctx.length + 1) ^ 2) (4 * (gctx.length + 1) ^ 2 + (pairWord q0W q1W).length) 0
    (fun it => by
      rw [Nat.pow_zero, Nat.mul_one]
      exact liftLitBobW_length_le it gctx b0W b1W q0W q1W)
  rw [Nat.pow_zero, Nat.mul_one] at hm
  have hlin : 2 * (4 * (gctx.length + 1) ^ 2) + 2 * (4 * (gctx.length + 1) ^ 2 + (pairWord q0W q1W).length) + 1 =
      16 * (gctx.length + 1) ^ 2 + 2 * (pairWord q0W q1W).length + 1 := by ring
  rw [hlin] at hm
  omega

private theorem core_liftClauseCoreW_of {fg fc fb0 fb1 fq0 fq1 fpre : BWord → BWord}
    (hg : CorePolyTimeFn fg) (hc : CorePolyTimeFn fc)
    (hb0 : CorePolyTimeFn fb0) (hb1 : CorePolyTimeFn fb1)
    (hq0 : CorePolyTimeFn fq0) (hq1 : CorePolyTimeFn fq1)
    (hpre : CorePolyTimeFn fpre) :
    CorePolyTimeFn (fun x => liftClauseCoreW (fg x) (fc x) (fb0 x) (fb1 x) (fq0 x) (fq1 x) (fpre x)) := by
  let argFn : BWord → BWord := fun x =>
    pairWord (fg x) (pairWord (pairWord (fb0 x) (fb1 x)) (pairWord (fq0 x) (fq1 x)))
  have harg : CorePolyTimeFn argFn :=
    core_pair hg (core_pair (core_pair hb0 hb1) (core_pair hq0 hq1))
  obtain ⟨Ca, Da, hCa⟩ := core_out_len_bound harg
  have hmap : CorePolyTimeFn (fun x => pairListMapW liftLitBobW (fc x) (argFn x)) :=
    core_pairListPolyMapW_of hc harg core_liftLitBobW (8 * (Ca + 1) ^ 2) (2 * Da) (8 * (Ca + 1) ^ 2) (fun x it => by
      have hl := liftLitBobW_length_le it (fg x) (fb0 x) (fb1 x) (fq0 x) (fq1 x)
      have ha := hCa x
      have hfg_le : (fg x).length + 1 ≤ (Ca + 1) * (x.length + 1) ^ Da := by
        have h1 : (fg x).length ≤ (argFn x).length := by
          dsimp only [argFn]; rw [pairWord_length]; omega
        have h1d : 1 ≤ (x.length + 1) ^ Da := Nat.pow_pos (Nat.succ_pos _)
        rw [Nat.add_mul, Nat.one_mul]; omega
      have hsq : (fg x).length + 1 ≤ (Ca + 1) * (x.length + 1) ^ Da := hfg_le
      have hpow_sq : ((fg x).length + 1) ^ 2 ≤ (Ca + 1) ^ 2 * (x.length + 1) ^ (2 * Da) := by
        have hm := Nat.mul_le_mul hsq hsq
        have hp : (x.length + 1) ^ Da * (x.length + 1) ^ Da = (x.length + 1) ^ (2 * Da) := by
          rw [← Nat.pow_add, show Da + Da = 2 * Da by omega]
        calc ((fg x).length + 1) ^ 2 = ((fg x).length + 1) * ((fg x).length + 1) := by ring
          _ ≤ ((Ca + 1) * (x.length + 1) ^ Da) * ((Ca + 1) * (x.length + 1) ^ Da) := hm
          _ = (Ca + 1) ^ 2 * ((x.length + 1) ^ Da * (x.length + 1) ^ Da) := by ring
          _ = (Ca + 1) ^ 2 * (x.length + 1) ^ (2 * Da) := by rw [hp]
      have hq_le : (pairWord (fq0 x) (fq1 x)).length ≤ (argFn x).length := by
        simp only [argFn, pairWord_length]; omega
      have h1_2d : 1 ≤ (x.length + 1) ^ (2 * Da) := Nat.pow_pos (Nat.succ_pos _)
      have hq_2d : (pairWord (fq0 x) (fq1 x)).length ≤ (Ca + 1) ^ 2 * (x.length + 1) ^ (2 * Da) := by
        have hda : (x.length + 1) ^ Da ≤ (x.length + 1) ^ (2 * Da) :=
          Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
        have hc2 : Ca ≤ (Ca + 1) ^ 2 := by rw [Nat.pow_two]; nlinarith
        exact le_trans hq_le (le_trans ha (Nat.mul_le_mul hc2 hda))
      nlinarith)
  exact core_pairListConcatW_of hpre hmap

/-- Lift a `0`-block clause `cW` (`1` lifted clause with `q = 0`). -/
def liftClause0W (gctx cW : BWord) : BWord :=
  pairWord (liftClauseCoreW gctx cW [] [] [false] [false] (encodePairList [])) (encodePairList [])

/-- Lift a `1`-block clause `cW` on block `i0W`. -/
def liftClause1W (gctx cW i0W : BWord) : BWord :=
  pairListMapW
    (fun q0W u =>
      let g := fstWord u
      let c := fstWord (sndWord u)
      let b0 := sndWord (sndWord u)
      liftClauseCoreW g c b0 [] q0W [false] (ptrMismatchLitsW (gctxK g) b0 q0W))
    (natRangeW (gctxP2K gctx)) (pairWord gctx (pairWord cW i0W))

/-- Lift a `2`-block clause `cW` on distinct blocks `i0W, i1W`. -/
def liftClause2W (gctx cW i0W i1W : BWord) : BWord :=
  pairListMapW
    (fun qp u =>
      let g := fstWord u
      let c := fstWord (sndWord u)
      let b0 := fstWord (sndWord (sndWord u))
      let b1 := sndWord (sndWord (sndWord u))
      let q1 := fstWord qp
      let q0 := sndWord qp
      liftClauseCoreW g c b0 b1 q0 q1
        (pairListConcatW (ptrMismatchLitsW (gctxK g) b0 q0) (ptrMismatchLitsW (gctxK g) b1 q1)))
    (mkPairsW (gctxP2K gctx) (gctxP2K gctx)) (pairWord gctx (pairWord cW (pairWord i0W i1W)))

/-- Word-level `blockLiftClause` dispatching on `0`, `1`, or `2` blocks of `cW`. -/
def blockLiftClauseW (cW gctx : BWord) : BWord :=
  let bs := clauseBlocksW (gctxL gctx) cW
  let len := pairListLenW bs
  if len == [false] then liftClause0W gctx cW
  else if len == [true, false] then liftClause1W gctx cW (fstWord bs)
  else liftClause2W gctx cW (fstWord bs) (fstWord (sndWord bs))

/-- Word-level `blockLiftCNF` from precomputed context `gctx` on `encodeCNFW F`. -/
def blockLiftFromCtxCNFW (gctx cnfW : BWord) : BWord :=
  pairListFlatMapW blockLiftClauseW (rrefGroupedFromCtxW gctx cnfW) gctx

private theorem liftClause_poly_bound {U Cn Dn : Nat}
    (hg : Nat) (hc nb0 nb1 nq0 nq1 : Nat)
    (h1 : hg ≤ U) (h2 : hc ≤ U) (h3 : nb0 ≤ U) (h4 : nb1 ≤ U) :
    (2 * (nb0 * hg) + 17) * (Cn * (hg + 1) ^ Dn) +
      (2 * (nb1 * hg) + 17) * (Cn * (hg + 1) ^ Dn) +
      (16 * (hg + 1) ^ 2 + 2 * (2 * nq0 + nq1 + 1) + 1) * hc ≤
    6 * (U + 1) * (nq0 + nq1) + (38 * Cn + 20) * (U + 1) ^ (Dn + 3) := by
  have hu1 : 1 ≤ U + 1 := Nat.succ_pos U
  have hnb0 : nb0 * hg ≤ U * U := Nat.mul_le_mul h3 h1
  have hnb1 : nb1 * hg ≤ U * U := Nat.mul_le_mul h4 h1
  have hu2 : 2 * (U * U) + 17 ≤ 17 * (U + 1) ^ 2 := by
    have hs : (U + 1) ^ 2 = U * U + 2 * U + 1 := by ring
    omega
  have hpow_d : (hg + 1) ^ Dn ≤ (U + 1) ^ Dn := Nat.pow_le_pow_left (by omega) Dn
  have hmul_p : 17 * (U + 1) ^ 2 * (Cn * (U + 1) ^ Dn) = 17 * Cn * (U + 1) ^ (Dn + 2) := by
    rw [show Dn + 2 = 2 + Dn by omega, Nat.pow_add]; ring
  have hptr0 : (2 * (nb0 * hg) + 17) * (Cn * (hg + 1) ^ Dn) ≤ 17 * Cn * (U + 1) ^ (Dn + 2) := by
    calc (2 * (nb0 * hg) + 17) * (Cn * (hg + 1) ^ Dn)
        ≤ (17 * (U + 1) ^ 2) * (Cn * (U + 1) ^ Dn) :=
          Nat.mul_le_mul (le_trans (by omega) hu2) (Nat.mul_le_mul_left _ hpow_d)
      _ = 17 * Cn * (U + 1) ^ (Dn + 2) := hmul_p
  have hptr1 : (2 * (nb1 * hg) + 17) * (Cn * (hg + 1) ^ Dn) ≤ 17 * Cn * (U + 1) ^ (Dn + 2) := by
    calc (2 * (nb1 * hg) + 17) * (Cn * (hg + 1) ^ Dn)
        ≤ (17 * (U + 1) ^ 2) * (Cn * (U + 1) ^ Dn) :=
          Nat.mul_le_mul (le_trans (by omega) hu2) (Nat.mul_le_mul_left _ hpow_d)
      _ = 17 * Cn * (U + 1) ^ (Dn + 2) := hmul_p
  have hdn2 : (U + 1) ^ (Dn + 2) ≤ (U + 1) ^ (Dn + 3) := Nat.pow_le_pow_right hu1 (by omega)
  have h3_ge : 3 ≤ Dn + 3 := by omega
  have hcube : (U + 1) ^ 3 ≤ (U + 1) ^ (Dn + 3) := Nat.pow_le_pow_right hu1 h3_ge
  have hbob1 : (16 * (hg + 1) ^ 2 + 3) * hc ≤ 20 * (U + 1) ^ 3 := by
    have ha : 16 * (hg + 1) ^ 2 + 3 ≤ 16 * (U + 1) ^ 2 + 4 * (U + 1) ^ 2 := by
      have hsq : 1 ≤ (U + 1) ^ 2 := Nat.pow_pos hu1
      have hps : (hg + 1) ^ 2 ≤ (U + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    have hc_u : hc ≤ U + 1 := by omega
    calc (16 * (hg + 1) ^ 2 + 3) * hc
        ≤ (20 * (U + 1) ^ 2) * (U + 1) := Nat.mul_le_mul (by omega) hc_u
      _ = 20 * (U + 1) ^ 3 := by rw [Nat.mul_assoc, ← Nat.pow_succ]
  have hq_le : (4 * nq0 + 2 * nq1) * hc ≤ 6 * (U + 1) * (nq0 + nq1) := by
    have h46 : 4 * nq0 + 2 * nq1 ≤ 6 * (nq0 + nq1) := by omega
    have hc_u : hc ≤ U + 1 := by omega
    calc (4 * nq0 + 2 * nq1) * hc ≤ 6 * (nq0 + nq1) * (U + 1) := Nat.mul_le_mul h46 hc_u
      _ = 6 * (U + 1) * (nq0 + nq1) := by ring
  have hexp_bob : (16 * (hg + 1) ^ 2 + 2 * (2 * nq0 + nq1 + 1) + 1) * hc =
      (16 * (hg + 1) ^ 2 + 3) * hc + (4 * nq0 + 2 * nq1) * hc := by ring
  rw [hexp_bob]
  have hptr_sum : (2 * (nb0 * hg) + 17) * (Cn * (hg + 1) ^ Dn) +
      (2 * (nb1 * hg) + 17) * (Cn * (hg + 1) ^ Dn) ≤ 34 * Cn * (U + 1) ^ (Dn + 3) := by
    have h1 := Nat.add_le_add hptr0 hptr1
    have h2' : 17 * Cn * (U + 1) ^ (Dn + 2) + 17 * Cn * (U + 1) ^ (Dn + 2) =
        34 * Cn * (U + 1) ^ (Dn + 2) := by ring
    exact le_trans h1 (le_trans (le_of_eq h2') (Nat.mul_le_mul_left _ hdn2))
  have h38 : 34 * Cn * (U + 1) ^ (Dn + 3) + 20 * (U + 1) ^ (Dn + 3) ≤
      (38 * Cn + 20) * (U + 1) ^ (Dn + 3) := by
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  omega

private theorem core_liftClause0W_of {fg fc : BWord → BWord}
    (hg : CorePolyTimeFn fg) (hc : CorePolyTimeFn fc) :
    CorePolyTimeFn (fun x => liftClause0W (fg x) (fc x)) :=
  core_pair
    (core_liftClauseCoreW_of hg hc (core_const []) (core_const [])
      (core_const [false]) (core_const [false]) (core_const (encodePairList [])))
    (core_const (encodePairList []))

private theorem core_liftClause1W_of {fg fc fi0 : BWord → BWord}
    (hg : CorePolyTimeFn fg) (hc : CorePolyTimeFn fc) (hi0 : CorePolyTimeFn fi0) :
    CorePolyTimeFn (fun x => liftClause1W (fg x) (fc x) (fi0 x)) := by
  let stepFn : BWord → BWord → BWord := fun q0W u =>
    let g := fstWord u
    let c := fstWord (sndWord u)
    let b0 := sndWord (sndWord u)
    liftClauseCoreW g c b0 [] q0W [false] (ptrMismatchLitsW (gctxK g) b0 q0W)
  have hstep : CorePolyTimeFn (fun p => stepFn (fstWord p) (sndWord p)) :=
    core_liftClauseCoreW_of (core_fst_of core_snd) (core_fst_of (core_snd_of core_snd))
      (core_snd_of (core_snd_of core_snd)) (core_const []) core_fst (core_const [false])
      (core_ptrMismatchLitsW_of (core_gctxK (core_fst_of core_snd))
        (core_snd_of (core_snd_of core_snd)) core_fst)
  let uFn : BWord → BWord := fun x => pairWord (fg x) (pairWord (fc x) (fi0 x))
  have hu : CorePolyTimeFn uFn := core_pair hg (core_pair hc hi0)
  obtain ⟨Cu, Du, hCu⟩ := core_out_len_bound hu
  obtain ⟨Cn, Dn, hCn⟩ := natRangeW_length_poly
  let E := Du * (Dn + 3)
  let B := (38 * Cn + 20) * (Cu + 1) ^ (Dn + 3) + 6 * (Cu + 1)
  refine core_pairListPolyMapW_of (core_natRangeW_of (core_gctxP2K hg)) hu hstep
    (6 * (Cu + 1)) E B (fun x q0W => by
    dsimp only [stepFn]
    simp only [fstWord_pairWord, sndWord_pairWord]
    have hcore := liftClauseCoreW_length_le (fg x) (fc x) (fi0 x) [] q0W [false]
      (ptrMismatchLitsW (gctxK (fg x)) (fi0 x) q0W)
    have hp := ptrMismatchLitsW_length_le (gctxK (fg x)) (fi0 x) q0W
    obtain ⟨Cn', Dn', hptr⟩ := hp
    -- Use uniform `natRangeW_length_poly` explicitly!
    have hptr_u : (ptrMismatchLitsW (gctxK (fg x)) (fi0 x) q0W).length ≤
        (2 * ((fi0 x).length * (gctxK (fg x)).length) + 17) *
          (Cn * ((gctxK (fg x)).length + 1) ^ Dn) := by
      dsimp only [ptrMismatchLitsW]
      have hm := pairListMapW_length_le
        (fun bW p => pairWord [!(unaryTestBitW (sndWord p) bW == [true])] (unaryAddW (fstWord p) bW))
        (natRangeW (gctxK (fg x))) (pairWord (unaryMulW (fi0 x) (gctxK (fg x))) q0W)
        1 ((fi0 x).length * (gctxK (fg x)).length + 7) 0 (fun bW => by
          rw [pairWord_length, List.length_singleton, Nat.pow_zero, Nat.mul_one, fstWord_pairWord]
          have ha := unaryAddW_length_le (unaryMulW (fi0 x) (gctxK (fg x))) bW
          have hm1 := unaryMulW_length_le (fi0 x) (gctxK (fg x))
          omega)
      rw [Nat.pow_zero, Nat.mul_one] at hm
      have hlin : 2 * 1 + 2 * ((fi0 x).length * (gctxK (fg x)).length + 7) + 1 =
          2 * ((fi0 x).length * (gctxK (fg x)).length) + 17 := by ring
      rw [hlin] at hm
      exact le_trans hm (Nat.mul_le_mul_left _ (hCn _))
    have hub := hCu x
    have hg_u : (fg x).length ≤ (uFn x).length := by dsimp only [uFn]; rw [pairWord_length]; omega
    have hc_u : (fc x).length ≤ (uFn x).length := by
      simp only [uFn, pairWord_length]; omega
    have hi_u : (fi0 x).length ≤ (uFn x).length := by
      simp only [uFn, pairWord_length]; omega
    have hgk_u : (gctxK (fg x)).length ≤ (uFn x).length :=
      le_trans (gctx_subword_length_le (fg x)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hg_u
    have hbd := liftClause_poly_bound (U := (uFn x).length) (Cn := Cn) (Dn := Dn)
      (fg x).length (fc x).length (fi0 x).length 0 q0W.length 1
      hg_u hc_u hi_u (Nat.zero_le _)
    have hgk_d : (2 * ((fi0 x).length * (gctxK (fg x)).length) + 17) * (Cn * ((gctxK (fg x)).length + 1) ^ Dn) ≤
        (2 * ((fi0 x).length * (fg x).length) + 17) * (Cn * ((fg x).length + 1) ^ Dn) := by
      have hkk := (gctx_subword_length_le (fg x)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      exact Nat.mul_le_mul (by
        have := Nat.mul_le_mul_left (fi0 x).length hkk; omega)
        (Nat.mul_le_mul_left Cn (Nat.pow_le_pow_left (by omega) Dn))
    have h_zero_mul : (2 * (0 * (fg x).length) + 17) * (Cn * ((fg x).length + 1) ^ Dn) ≥ 0 := Nat.zero_le _
    have hp0 : (ptrMismatchLitsW (gctxK (fg x)) (fi0 x) q0W).length +
        (16 * ((fg x).length + 1) ^ 2 + 2 * (pairWord q0W [false]).length + 1) * (fc x).length ≤
        6 * ((uFn x).length + 1) * (q0W.length + 1) + (38 * Cn + 20) * ((uFn x).length + 1) ^ (Dn + 3) := by
      rw [pairWord_length, List.length_singleton]
      have h_ins := Nat.add_le_add_right
        (Nat.le_add_right ((2 * ((fi0 x).length * (fg x).length) + 17) * (Cn * ((fg x).length + 1) ^ Dn))
          ((2 * (0 * (fg x).length) + 17) * (Cn * ((fg x).length + 1) ^ Dn)))
        ((16 * ((fg x).length + 1) ^ 2 + 2 * (2 * q0W.length + 1 + 1) + 1) * (fc x).length)
      exact le_trans (Nat.add_le_add (le_trans hptr_u hgk_d) le_rfl) (le_trans h_ins hbd)
    have hu1 : (uFn x).length + 1 ≤ (Cu + 1) * (x.length + 1) ^ Du := by
      have h1 : 1 ≤ (x.length + 1) ^ Du := Nat.pow_pos (Nat.succ_pos _)
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hpowE : ((uFn x).length + 1) ^ (Dn + 3) ≤ (Cu + 1) ^ (Dn + 3) * (x.length + 1) ^ E := by
      have hp := Nat.pow_le_pow_left hu1 (Dn + 3)
      rw [Nat.mul_pow, ← Nat.pow_mul] at hp
      exact hp
    have hu_e : (uFn x).length + 1 ≤ (Cu + 1) * (x.length + 1) ^ E := by
      refine le_trans hu1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) ?_))
      exact Nat.le_mul_of_pos_right Du (by omega)
    have hm1 : 6 * ((uFn x).length + 1) * (q0W.length + 1) ≤
        6 * (Cu + 1) * (x.length + 1) ^ E * q0W.length + 6 * (Cu + 1) * (x.length + 1) ^ E := by
      have h6 : 6 * ((uFn x).length + 1) ≤ 6 * (Cu + 1) * (x.length + 1) ^ E := by
        have := Nat.mul_le_mul_left 6 hu_e
        rwa [← Nat.mul_assoc] at this
      calc 6 * ((uFn x).length + 1) * (q0W.length + 1)
          = 6 * ((uFn x).length + 1) * q0W.length + 6 * ((uFn x).length + 1) := by ring
        _ ≤ 6 * (Cu + 1) * (x.length + 1) ^ E * q0W.length + 6 * (Cu + 1) * (x.length + 1) ^ E :=
          Nat.add_le_add (Nat.mul_le_mul_right _ h6) h6
    have hm2 : (38 * Cn + 20) * ((uFn x).length + 1) ^ (Dn + 3) ≤
        (38 * Cn + 20) * (Cu + 1) ^ (Dn + 3) * (x.length + 1) ^ E := by
      have := Nat.mul_le_mul_left (38 * Cn + 20) hpowE
      rwa [← Nat.mul_assoc] at this
    dsimp only [B]
    have hB_exp : ((38 * Cn + 20) * (Cu + 1) ^ (Dn + 3) + 6 * (Cu + 1)) * (x.length + 1) ^ E =
        (38 * Cn + 20) * (Cu + 1) ^ (Dn + 3) * (x.length + 1) ^ E + 6 * (Cu + 1) * (x.length + 1) ^ E := by ring
    omega)

private theorem core_liftClause2W_of {fg fc fi0 fi1 : BWord → BWord}
    (hg : CorePolyTimeFn fg) (hc : CorePolyTimeFn fc)
    (hi0 : CorePolyTimeFn fi0) (hi1 : CorePolyTimeFn fi1) :
    CorePolyTimeFn (fun x => liftClause2W (fg x) (fc x) (fi0 x) (fi1 x)) := by
  let stepFn : BWord → BWord → BWord := fun qp u =>
    let g := fstWord u
    let c := fstWord (sndWord u)
    let b0 := fstWord (sndWord (sndWord u))
    let b1 := sndWord (sndWord (sndWord u))
    let q1 := fstWord qp
    let q0 := sndWord qp
    liftClauseCoreW g c b0 b1 q0 q1
      (pairListConcatW (ptrMismatchLitsW (gctxK g) b0 q0) (ptrMismatchLitsW (gctxK g) b1 q1))
  have hstep : CorePolyTimeFn (fun p => stepFn (fstWord p) (sndWord p)) :=
    core_liftClauseCoreW_of (core_fst_of core_snd) (core_fst_of (core_snd_of core_snd))
      (core_fst_of (core_snd_of (core_snd_of core_snd)))
      (core_snd_of (core_snd_of (core_snd_of core_snd)))
      (core_snd_of core_fst) (core_fst_of core_fst)
      (core_pairListConcatW_of
        (core_ptrMismatchLitsW_of (core_gctxK (core_fst_of core_snd))
          (core_fst_of (core_snd_of (core_snd_of core_snd))) (core_snd_of core_fst))
        (core_ptrMismatchLitsW_of (core_gctxK (core_fst_of core_snd))
          (core_snd_of (core_snd_of (core_snd_of core_snd))) (core_fst_of core_fst)))
  let uFn : BWord → BWord := fun x => pairWord (fg x) (pairWord (fc x) (pairWord (fi0 x) (fi1 x)))
  have hu : CorePolyTimeFn uFn := core_pair hg (core_pair hc (core_pair hi0 hi1))
  obtain ⟨Cu, Du, hCu⟩ := core_out_len_bound hu
  obtain ⟨Cn, Dn, hCn⟩ := natRangeW_length_poly
  let E := Du * (Dn + 3)
  let B := (38 * Cn + 20) * (Cu + 1) ^ (Dn + 3)
  refine core_pairListPolyMapW_of (core_mkPairsW_of (core_gctxP2K hg) (core_gctxP2K hg))
    hu hstep (6 * (Cu + 1)) E B (fun x qp => by
    dsimp only [stepFn]
    simp only [fstWord_pairWord, sndWord_pairWord]
    have hcore := liftClauseCoreW_length_le (fg x) (fc x) (fi0 x) (fi1 x) (sndWord qp) (fstWord qp)
      (pairListConcatW (ptrMismatchLitsW (gctxK (fg x)) (fi0 x) (sndWord qp))
        (ptrMismatchLitsW (gctxK (fg x)) (fi1 x) (fstWord qp)))
    have hcc := pairListConcatW_length_le
      (ptrMismatchLitsW (gctxK (fg x)) (fi0 x) (sndWord qp))
      (ptrMismatchLitsW (gctxK (fg x)) (fi1 x) (fstWord qp))
    have hptr_u : ∀ iW qW : BWord, (ptrMismatchLitsW (gctxK (fg x)) iW qW).length ≤
        (2 * (iW.length * (fg x).length) + 17) * (Cn * ((fg x).length + 1) ^ Dn) := fun iW qW => by
      dsimp only [ptrMismatchLitsW]
      have hm := pairListMapW_length_le
        (fun bW p => pairWord [!(unaryTestBitW (sndWord p) bW == [true])] (unaryAddW (fstWord p) bW))
        (natRangeW (gctxK (fg x))) (pairWord (unaryMulW iW (gctxK (fg x))) qW)
        1 (iW.length * (gctxK (fg x)).length + 7) 0 (fun bW => by
          rw [pairWord_length, List.length_singleton, Nat.pow_zero, Nat.mul_one, fstWord_pairWord]
          have ha := unaryAddW_length_le (unaryMulW iW (gctxK (fg x))) bW
          have hm1 := unaryMulW_length_le iW (gctxK (fg x))
          omega)
      rw [Nat.pow_zero, Nat.mul_one] at hm
      have hlin : 2 * 1 + 2 * (iW.length * (gctxK (fg x)).length + 7) + 1 =
          2 * (iW.length * (gctxK (fg x)).length) + 17 := by ring
      rw [hlin] at hm
      have hgk := (gctx_subword_length_le (fg x)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hmono : (2 * (iW.length * (gctxK (fg x)).length) + 17) *
            (natRangeW (gctxK (fg x))).length ≤
          (2 * (iW.length * (fg x).length) + 17) * (Cn * ((fg x).length + 1) ^ Dn) :=
        Nat.mul_le_mul (by have := Nat.mul_le_mul_left iW.length hgk; omega)
          (le_trans (hCn _) (Nat.mul_le_mul_left Cn (Nat.pow_le_pow_left (by omega) Dn)))
      exact le_trans hm hmono
    have hub := hCu x
    have hg_u : (fg x).length ≤ (uFn x).length := by dsimp only [uFn]; rw [pairWord_length]; omega
    have hc_u : (fc x).length ≤ (uFn x).length := by simp only [uFn, pairWord_length]; omega
    have hi0_u : (fi0 x).length ≤ (uFn x).length := by simp only [uFn, pairWord_length]; omega
    have hi1_u : (fi1 x).length ≤ (uFn x).length := by simp only [uFn, pairWord_length]; omega
    have hbd := liftClause_poly_bound (U := (uFn x).length) (Cn := Cn) (Dn := Dn)
      (fg x).length (fc x).length (fi0 x).length (fi1 x).length
      (sndWord qp).length (fstWord qp).length hg_u hc_u hi0_u hi1_u
    have hq_sum : (sndWord qp).length + (fstWord qp).length ≤ qp.length := by
      cases qp with
      | nil => simp [show fstWord [] = [] from rfl, show sndWord [] = [] from rfl]
      | cons b br =>
          have := cp_pair_len_le_self (z := b :: br) (by simp)
          omega
    have hpw : (pairWord (sndWord qp) (fstWord qp)).length =
        2 * (sndWord qp).length + (fstWord qp).length + 1 := pairWord_length _ _
    have hu1 : (uFn x).length + 1 ≤ (Cu + 1) * (x.length + 1) ^ Du := by
      have h1 : 1 ≤ (x.length + 1) ^ Du := Nat.pow_pos (Nat.succ_pos _)
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hpowE : ((uFn x).length + 1) ^ (Dn + 3) ≤ (Cu + 1) ^ (Dn + 3) * (x.length + 1) ^ E := by
      have hp := Nat.pow_le_pow_left hu1 (Dn + 3)
      rw [Nat.mul_pow, ← Nat.pow_mul] at hp
      exact hp
    have hu_e : (uFn x).length + 1 ≤ (Cu + 1) * (x.length + 1) ^ E := by
      refine le_trans hu1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) ?_))
      exact Nat.le_mul_of_pos_right Du (by omega)
    have hp0 := hptr_u (fi0 x) (sndWord qp)
    have hp1 := hptr_u (fi1 x) (fstWord qp)
    have hmul_q : 6 * ((uFn x).length + 1) * ((sndWord qp).length + (fstWord qp).length) ≤
        6 * (Cu + 1) * (x.length + 1) ^ E * qp.length := by
      calc 6 * ((uFn x).length + 1) * ((sndWord qp).length + (fstWord qp).length)
          ≤ 6 * ((Cu + 1) * (x.length + 1) ^ E) * qp.length :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 6 hu_e) hq_sum
        _ = 6 * (Cu + 1) * (x.length + 1) ^ E * qp.length := by ring
    have hpow_B : (38 * Cn + 20) * ((uFn x).length + 1) ^ (Dn + 3) ≤ B * (x.length + 1) ^ E := by
      dsimp only [B]
      have := Nat.mul_le_mul_left (38 * Cn + 20) hpowE
      rwa [← Nat.mul_assoc] at this
    rw [hpw] at hcore
    have h_all : (ptrMismatchLitsW (gctxK (fg x)) (fi0 x) (sndWord qp)).length +
          (ptrMismatchLitsW (gctxK (fg x)) (fi1 x) (fstWord qp)).length +
          (16 * ((fg x).length + 1) ^ 2 + 2 * (2 * (sndWord qp).length + (fstWord qp).length + 1) + 1) *
            (fc x).length ≤
        6 * (Cu + 1) * (x.length + 1) ^ E * qp.length + B * (x.length + 1) ^ E := by
      omega
    exact le_trans hcore (le_trans (Nat.add_le_add hcc le_rfl) h_all))

private theorem core_blockLiftClauseW_of :
    CorePolyTimeFn (fun p => blockLiftClauseW (fstWord p) (sndWord p)) := by
  let bsFn : BWord → BWord := fun p => clauseBlocksW (gctxL (sndWord p)) (fstWord p)
  have hbs : CorePolyTimeFn bsFn := core_clauseBlocksW_of (core_gctxL core_snd) core_fst
  let lenFn : BWord → BWord := fun p => pairListLenW (bsFn p)
  have hlen : CorePolyTimeFn lenFn := core_pairListLenW_of hbs
  exact (core_ite (core_eq hlen (core_const [false]))
    (core_liftClause0W_of core_snd core_fst)
    (core_ite (core_eq hlen (core_const [true, false]))
      (core_liftClause1W_of core_snd core_fst (core_fst_of hbs))
      (core_liftClause2W_of core_snd core_fst (core_fst_of hbs) (core_fst_of (core_snd_of hbs))))).of_eq
    fun p => by
      dsimp only [blockLiftClauseW, bsFn, lenFn]
      cases (pairListLenW (clauseBlocksW (gctxL (sndWord p)) (fstWord p)) == [false]) <;>
        cases (pairListLenW (clauseBlocksW (gctxL (sndWord p)) (fstWord p)) == [true, false]) <;> rfl

private theorem blockLiftClauseW_length_le :
    ∃ C D : Nat, ∀ cW gctx : BWord,
      (blockLiftClauseW cW gctx).length ≤ C * (gctx.length + 1) ^ D * cW.length + C * (gctx.length + 1) ^ D := by
  obtain ⟨Cn, Dn, hCn⟩ := natRangeW_length_poly
  obtain ⟨Cm, Dm, hCm⟩ := mkPairsW_length_poly
  let D := max (Dn + 3) Dm
  let C1 := 130 * Cn + 60
  refine ⟨C1 * (Cn + Cm * 2 ^ Dm + 1), 2 * D + 3, fun cW gctx => ?_⟩
  have hg1 : 1 ≤ gctx.length + 1 := Nat.succ_pos _
  have hgk := (gctx_subword_length_le gctx).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hgp := (gctx_subword_length_le gctx).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hbs := clauseBlocksW_length_le (gctxL gctx) cW
  have hb0 : (fstWord (clauseBlocksW (gctxL gctx) cW)).length ≤ 14 * cW.length + 1 :=
    le_trans (fstWord_length_le _) hbs
  have hb1 : (fstWord (sndWord (clauseBlocksW (gctxL gctx) cW))).length ≤ 14 * cW.length + 1 :=
    le_trans (fstWord_length_le _) (le_trans (sndWord_length_le _) hbs)
  have hptr_b : ∀ iW qW : BWord, iW.length ≤ 14 * cW.length + 1 →
      (ptrMismatchLitsW (gctxK gctx) iW qW).length ≤
        31 * Cn * (gctx.length + 1) ^ (Dn + 1) * cW.length + 31 * Cn * (gctx.length + 1) ^ (Dn + 1) := by
    intro iW qW hi
    dsimp only [ptrMismatchLitsW]
    have hm := pairListMapW_length_le
      (fun bW p => pairWord [!(unaryTestBitW (sndWord p) bW == [true])] (unaryAddW (fstWord p) bW))
      (natRangeW (gctxK gctx)) (pairWord (unaryMulW iW (gctxK gctx)) qW)
      1 (iW.length * (gctxK gctx).length + 7) 0 (fun bW => by
        rw [pairWord_length, List.length_singleton, Nat.pow_zero, Nat.mul_one, fstWord_pairWord]
        have ha := unaryAddW_length_le (unaryMulW iW (gctxK gctx)) bW
        have hm1 := unaryMulW_length_le iW (gctxK gctx)
        omega)
    rw [Nat.pow_zero, Nat.mul_one] at hm
    have hmul : iW.length * (gctxK gctx).length ≤ 14 * (gctx.length * cW.length) + gctx.length := by
      calc iW.length * (gctxK gctx).length
          ≤ (14 * cW.length + 1) * gctx.length := Nat.mul_le_mul hi hgk
        _ = 14 * (gctx.length * cW.length) + gctx.length := by ring
    have hexp : 2 * 1 + 2 * (iW.length * (gctxK gctx).length + 7) + 1 ≤
        28 * (gctx.length * cW.length) + 2 * gctx.length + 17 := by
      have h2m : 2 * (iW.length * (gctxK gctx).length) ≤
          28 * (gctx.length * cW.length) + 2 * gctx.length := by omega
      omega
    have hnr : (natRangeW (gctxK gctx)).length ≤ Cn * (gctx.length + 1) ^ Dn :=
      le_trans (hCn _) (Nat.mul_le_mul_left Cn (Nat.pow_le_pow_left (by omega) Dn))
    have h28_31 : 28 * (gctx.length * cW.length) ≤ 31 * (gctx.length * cW.length) :=
      Nat.mul_le_mul_right _ (by omega)
    have hlin : 28 * (gctx.length * cW.length) + 2 * gctx.length + 17 ≤
        31 * (gctx.length + 1) * cW.length + 31 * (gctx.length + 1) := by
      have h31a : 31 * (gctx.length + 1) * cW.length = 31 * (gctx.length * cW.length) + 31 * cW.length := by ring
      have h31b : 31 * (gctx.length + 1) = 31 * gctx.length + 31 := by ring
      omega
    have hp1 : (pairListMapW
        (fun bW p => pairWord [!(unaryTestBitW (sndWord p) bW == [true])] (unaryAddW (fstWord p) bW))
        (natRangeW (gctxK gctx)) (pairWord (unaryMulW iW (gctxK gctx)) qW)).length ≤
        (31 * (gctx.length + 1) * cW.length + 31 * (gctx.length + 1)) * (Cn * (gctx.length + 1) ^ Dn) :=
      le_trans hm (Nat.mul_le_mul (by omega) hnr)
    have hp2 : (31 * (gctx.length + 1) * cW.length + 31 * (gctx.length + 1)) * (Cn * (gctx.length + 1) ^ Dn) =
        31 * Cn * (gctx.length + 1) ^ (Dn + 1) * cW.length +
          31 * Cn * (gctx.length + 1) ^ (Dn + 1) := by
      rw [Nat.pow_succ']
      ring
    exact le_trans hp1 (le_of_eq hp2)
  have hnr_g : (natRangeW (gctxP2K gctx)).length ≤ Cn * (gctx.length + 1) ^ D :=
    le_trans (hCn _) (Nat.mul_le_mul_left Cn (le_trans (Nat.pow_le_pow_left (by omega) Dn)
      (Nat.pow_le_pow_right hg1 (by omega))))
  have hmk_g : (mkPairsW (gctxP2K gctx) (gctxP2K gctx)).length ≤
      Cm * 2 ^ Dm * (gctx.length + 1) ^ D := by
    have h1 := hCm (gctxP2K gctx) (gctxP2K gctx)
    have ha : (gctxP2K gctx).length + (gctxP2K gctx).length + 1 ≤ 2 * (gctx.length + 1) := by omega
    have hp := Nat.pow_le_pow_left ha Dm
    rw [Nat.mul_pow] at hp
    have hp2 := le_trans hp (Nat.mul_le_mul_left (2 ^ Dm)
      (Nat.pow_le_pow_right hg1 (by omega : Dm ≤ D)))
    exact le_trans h1 (le_trans (Nat.mul_le_mul_left Cm hp2) (by rw [Nat.mul_assoc]))
  have hdn1 : (gctx.length + 1) ^ (Dn + 1) ≤ (gctx.length + 1) ^ (D + 3) :=
    Nat.pow_le_pow_right hg1 (by omega)
  have h2_d3 : (gctx.length + 1) ^ 2 ≤ (gctx.length + 1) ^ (D + 3) :=
    Nat.pow_le_pow_right hg1 (by omega)
  have h1_d3 : 1 ≤ (gctx.length + 1) ^ (D + 3) := Nat.pow_pos hg1
  have hpow_comb : (gctx.length + 1) ^ (D + 3) * (gctx.length + 1) ^ D = (gctx.length + 1) ^ (2 * D + 3) := by
    rw [← Nat.pow_add, show D + 3 + D = 2 * D + 3 by omega]
  have hc1_ge : 1 ≤ C1 * (Cn + Cm * 2 ^ Dm + 1) :=
    Nat.mul_pos (by dsimp only [C1]; omega) (Nat.succ_pos _)
  dsimp only [blockLiftClauseW]
  split_ifs
  · dsimp only [liftClause0W]
    rw [pairWord_length]
    have hc := liftClauseCoreW_length_le gctx cW [] [] [false] [false] (encodePairList [])
    simp only [encodePairList, List.length_nil, pairWord_length, List.length_singleton, Nat.zero_add] at hc
    have hnorm : (16 * (gctx.length + 1) ^ 2 + (2 * (2 * 1 + 1 + 1) + 1)) * cW.length =
        (16 * (gctx.length + 1) ^ 2 + 9) * cW.length := by ring
    rw [hnorm] at hc
    have h50_c1 : 50 ≤ C1 * (Cn + Cm * 2 ^ Dm + 1) := by
      have hc1_50 : 50 ≤ C1 := by dsimp only [C1]; omega
      exact le_trans hc1_50 (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    have hsq : 2 * ((16 * (gctx.length + 1) ^ 2 + 9) * cW.length) + 1 ≤
        50 * (gctx.length + 1) ^ (2 * D + 3) * cW.length + 50 * (gctx.length + 1) ^ (2 * D + 3) := by
      have ha : 2 * (16 * (gctx.length + 1) ^ 2 + 9) ≤ 50 * (gctx.length + 1) ^ (2 * D + 3) := by
        have h1pos : 1 ≤ (gctx.length + 1) ^ (2 * D + 3) := Nat.pow_pos hg1
        have h2le : (gctx.length + 1) ^ 2 ≤ (gctx.length + 1) ^ (2 * D + 3) :=
          Nat.pow_le_pow_right hg1 (by omega)
        omega
      have hm := Nat.mul_le_mul_right cW.length ha
      have h1pos : 1 ≤ (gctx.length + 1) ^ (2 * D + 3) := Nat.pow_pos hg1
      rw [show 2 * ((16 * (gctx.length + 1) ^ 2 + 9) * cW.length) =
        2 * (16 * (gctx.length + 1) ^ 2 + 9) * cW.length by ring]
      omega
    have h50m : 50 * (gctx.length + 1) ^ (2 * D + 3) ≤
        C1 * (Cn + Cm * 2 ^ Dm + 1) * (gctx.length + 1) ^ (2 * D + 3) :=
      Nat.mul_le_mul_right _ h50_c1
    have h50c := Nat.mul_le_mul_right cW.length h50m
    have he0 : encodePairList [] = ([] : BWord) := rfl
    rw [he0, List.length_nil]
    omega
  · dsimp only [liftClause1W]
    have hm := pairListMapW_length_le
      (fun q0W u => liftClauseCoreW (fstWord u) (fstWord (sndWord u)) (sndWord (sndWord u)) []
        q0W [false] (ptrMismatchLitsW (gctxK (fstWord u)) (sndWord (sndWord u)) q0W))
      (natRangeW (gctxP2K gctx)) (pairWord gctx (pairWord cW (fstWord (clauseBlocksW (gctxL gctx) cW))))
      (4 * cW.length)
      ((31 * Cn * (gctx.length + 1) ^ (Dn + 1) + 16 * (gctx.length + 1) ^ 2 + 7) * cW.length +
        31 * Cn * (gctx.length + 1) ^ (Dn + 1))
      0 (fun q0W => by
        simp only [fstWord_pairWord, sndWord_pairWord, Nat.pow_zero, Nat.mul_one]
        have hc := liftClauseCoreW_length_le gctx cW (fstWord (clauseBlocksW (gctxL gctx) cW)) []
          q0W [false] (ptrMismatchLitsW (gctxK gctx) (fstWord (clauseBlocksW (gctxL gctx) cW)) q0W)
        have hq := hptr_b (fstWord (clauseBlocksW (gctxL gctx) cW)) q0W hb0
        rw [pairWord_length, List.length_singleton] at hc
        have hlin : (16 * (gctx.length + 1) ^ 2 + 2 * (2 * q0W.length + 1 + 1) + 1) * cW.length =
            (16 * (gctx.length + 1) ^ 2 + 5) * cW.length + 4 * cW.length * q0W.length := by ring
        have h16_add : (31 * Cn * (gctx.length + 1) ^ (Dn + 1) + 16 * (gctx.length + 1) ^ 2 + 7) * cW.length =
            31 * Cn * (gctx.length + 1) ^ (Dn + 1) * cW.length +
              (16 * (gctx.length + 1) ^ 2 + 7) * cW.length := by ring
        have h16_57 : (16 * (gctx.length + 1) ^ 2 + 5) * cW.length ≤
            (16 * (gctx.length + 1) ^ 2 + 7) * cW.length := Nat.mul_le_mul_right _ (by omega)
        omega)
    rw [Nat.pow_zero, Nat.mul_one] at hm
    have hm1 := Nat.mul_le_mul_right cW.length (by
      have := Nat.mul_le_mul_left (62 * Cn) hdn1; rw [Nat.add_mul]; omega :
      62 * Cn * (gctx.length + 1) ^ (Dn + 1) + 32 * (gctx.length + 1) ^ 2 + 22 ≤
        (62 * Cn + 60) * (gctx.length + 1) ^ (D + 3))
    have h62 : 62 * Cn * (gctx.length + 1) ^ (Dn + 1) + 1 ≤
        (62 * Cn + 60) * (gctx.length + 1) ^ (D + 3) := by
      have := Nat.mul_le_mul_left (62 * Cn) hdn1; rw [Nat.add_mul]; omega
    have hcoeff : 2 * (4 * cW.length) +
        2 * ((31 * Cn * (gctx.length + 1) ^ (Dn + 1) + 16 * (gctx.length + 1) ^ 2 + 7) * cW.length +
          31 * Cn * (gctx.length + 1) ^ (Dn + 1)) + 1 ≤
        (62 * Cn + 60) * (gctx.length + 1) ^ (D + 3) * cW.length +
          (62 * Cn + 60) * (gctx.length + 1) ^ (D + 3) := by
      have hex_l : 2 * (4 * cW.length) +
          2 * ((31 * Cn * (gctx.length + 1) ^ (Dn + 1) + 16 * (gctx.length + 1) ^ 2 + 7) * cW.length +
            31 * Cn * (gctx.length + 1) ^ (Dn + 1)) + 1 =
          (62 * Cn * (gctx.length + 1) ^ (Dn + 1) + 32 * (gctx.length + 1) ^ 2 + 22) * cW.length +
            (62 * Cn * (gctx.length + 1) ^ (Dn + 1) + 1) := by ring
      omega
    have hmul := le_trans hm (Nat.mul_le_mul hcoeff hnr_g)
    have hrew : ((62 * Cn + 60) * (gctx.length + 1) ^ (D + 3) * cW.length +
          (62 * Cn + 60) * (gctx.length + 1) ^ (D + 3)) * (Cn * (gctx.length + 1) ^ D) =
        (62 * Cn + 60) * Cn * (gctx.length + 1) ^ (2 * D + 3) * cW.length +
          (62 * Cn + 60) * Cn * (gctx.length + 1) ^ (2 * D + 3) := by
      rw [← hpow_comb]; ring
    have hp_le : (62 * Cn + 60) * Cn * (gctx.length + 1) ^ (2 * D + 3) ≤
        C1 * (Cn + Cm * 2 ^ Dm + 1) * (gctx.length + 1) ^ (2 * D + 3) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (by dsimp only [C1]; omega) (by omega))
    have hpc := Nat.mul_le_mul_right cW.length hp_le
    omega
  · dsimp only [liftClause2W]
    have hm := pairListMapW_length_le
      (fun qp u => liftClauseCoreW (fstWord u) (fstWord (sndWord u))
        (fstWord (sndWord (sndWord u))) (sndWord (sndWord (sndWord u))) (sndWord qp) (fstWord qp)
        (pairListConcatW (ptrMismatchLitsW (gctxK (fstWord u)) (fstWord (sndWord (sndWord u))) (sndWord qp))
          (ptrMismatchLitsW (gctxK (fstWord u)) (sndWord (sndWord (sndWord u))) (fstWord qp))))
      (mkPairsW (gctxP2K gctx) (gctxP2K gctx))
      (pairWord gctx (pairWord cW (pairWord (fstWord (clauseBlocksW (gctxL gctx) cW))
        (fstWord (sndWord (clauseBlocksW (gctxL gctx) cW))))))
      (6 * cW.length)
      ((62 * Cn * (gctx.length + 1) ^ (Dn + 1) + 16 * (gctx.length + 1) ^ 2 + 7) * cW.length +
        62 * Cn * (gctx.length + 1) ^ (Dn + 1))
      0 (fun qp => by
        simp only [fstWord_pairWord, sndWord_pairWord, Nat.pow_zero, Nat.mul_one]
        have hc := liftClauseCoreW_length_le gctx cW
          (fstWord (clauseBlocksW (gctxL gctx) cW))
          (fstWord (sndWord (clauseBlocksW (gctxL gctx) cW)))
          (sndWord qp) (fstWord qp)
          (pairListConcatW
            (ptrMismatchLitsW (gctxK gctx) (fstWord (clauseBlocksW (gctxL gctx) cW)) (sndWord qp))
            (ptrMismatchLitsW (gctxK gctx) (fstWord (sndWord (clauseBlocksW (gctxL gctx) cW))) (fstWord qp)))
        have hcc := pairListConcatW_length_le
          (ptrMismatchLitsW (gctxK gctx) (fstWord (clauseBlocksW (gctxL gctx) cW)) (sndWord qp))
          (ptrMismatchLitsW (gctxK gctx) (fstWord (sndWord (clauseBlocksW (gctxL gctx) cW))) (fstWord qp))
        have hq0 := hptr_b (fstWord (clauseBlocksW (gctxL gctx) cW)) (sndWord qp) hb0
        have hq1 := hptr_b (fstWord (sndWord (clauseBlocksW (gctxL gctx) cW))) (fstWord qp) hb1
        have hqs : (sndWord qp).length + (fstWord qp).length ≤ qp.length := by
          cases qp with
          | nil => simp [show fstWord [] = [] from rfl, show sndWord [] = [] from rfl]
          | cons b br => have := cp_pair_len_le_self (z := b :: br) (by simp); omega
        rw [pairWord_length] at hc
        have hexp_hc : (16 * (gctx.length + 1) ^ 2 +
            2 * (2 * (sndWord qp).length + (fstWord qp).length + 1) + 1) * cW.length =
            (16 * (gctx.length + 1) ^ 2 + 3) * cW.length +
              (4 * (sndWord qp).length + 2 * (fstWord qp).length) * cW.length := by ring
        have hmul_q : (4 * (sndWord qp).length + 2 * (fstWord qp).length) * cW.length ≤
            6 * cW.length * qp.length := by
          calc (4 * (sndWord qp).length + 2 * (fstWord qp).length) * cW.length
              ≤ (6 * qp.length) * cW.length := Nat.mul_le_mul_right _ (by omega)
            _ = 6 * cW.length * qp.length := by ring
        have h16_7 : (16 * (gctx.length + 1) ^ 2 + 3) * cW.length ≤
            (16 * (gctx.length + 1) ^ 2 + 7) * cW.length := Nat.mul_le_mul_right _ (by omega)
        have h62_exp : (62 * Cn * (gctx.length + 1) ^ (Dn + 1) + 16 * (gctx.length + 1) ^ 2 + 7) * cW.length =
            31 * Cn * (gctx.length + 1) ^ (Dn + 1) * cW.length +
              31 * Cn * (gctx.length + 1) ^ (Dn + 1) * cW.length +
              (16 * (gctx.length + 1) ^ 2 + 7) * cW.length := by ring
        have h62_c : 62 * Cn * (gctx.length + 1) ^ (Dn + 1) =
            31 * Cn * (gctx.length + 1) ^ (Dn + 1) + 31 * Cn * (gctx.length + 1) ^ (Dn + 1) := by ring
        omega)
    rw [Nat.pow_zero, Nat.mul_one] at hm
    have h32 := Nat.mul_le_mul_left 32 h2_d3
    have h26 := Nat.mul_le_mul_left 18 h1_d3
    have hm1 := Nat.mul_le_mul_right cW.length (by
      have := Nat.mul_le_mul_left (124 * Cn) hdn1; rw [Nat.add_mul]; omega :
      124 * Cn * (gctx.length + 1) ^ (Dn + 1) + 32 * (gctx.length + 1) ^ 2 + 26 ≤
        (124 * Cn + 60) * (gctx.length + 1) ^ (D + 3))
    have h124 : 124 * Cn * (gctx.length + 1) ^ (Dn + 1) + 1 ≤
        (124 * Cn + 60) * (gctx.length + 1) ^ (D + 3) := by
      have := Nat.mul_le_mul_left (124 * Cn) hdn1; rw [Nat.add_mul]; omega
    have hcoeff : 2 * (6 * cW.length) +
        2 * ((62 * Cn * (gctx.length + 1) ^ (Dn + 1) + 16 * (gctx.length + 1) ^ 2 + 7) * cW.length +
          62 * Cn * (gctx.length + 1) ^ (Dn + 1)) + 1 ≤
        (124 * Cn + 60) * (gctx.length + 1) ^ (D + 3) * cW.length +
          (124 * Cn + 60) * (gctx.length + 1) ^ (D + 3) := by
      have hex_l : 2 * (6 * cW.length) +
          2 * ((62 * Cn * (gctx.length + 1) ^ (Dn + 1) + 16 * (gctx.length + 1) ^ 2 + 7) * cW.length +
            62 * Cn * (gctx.length + 1) ^ (Dn + 1)) + 1 =
          (124 * Cn * (gctx.length + 1) ^ (Dn + 1) + 32 * (gctx.length + 1) ^ 2 + 26) * cW.length +
            (124 * Cn * (gctx.length + 1) ^ (Dn + 1) + 1) := by ring
      omega
    have hmul := le_trans hm (Nat.mul_le_mul hcoeff hmk_g)
    have hrew : ((124 * Cn + 60) * (gctx.length + 1) ^ (D + 3) * cW.length +
          (124 * Cn + 60) * (gctx.length + 1) ^ (D + 3)) * (Cm * 2 ^ Dm * (gctx.length + 1) ^ D) =
        (124 * Cn + 60) * (Cm * 2 ^ Dm) * (gctx.length + 1) ^ (2 * D + 3) * cW.length +
          (124 * Cn + 60) * (Cm * 2 ^ Dm) * (gctx.length + 1) ^ (2 * D + 3) := by
      rw [← hpow_comb]; ring
    have hp_le : (124 * Cn + 60) * (Cm * 2 ^ Dm) * (gctx.length + 1) ^ (2 * D + 3) ≤
        C1 * (Cn + Cm * 2 ^ Dm + 1) * (gctx.length + 1) ^ (2 * D + 3) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (by dsimp only [C1]; omega) (by omega))
    have hpc := Nat.mul_le_mul_right cW.length hp_le
    omega

/-- Polynomial-time closure of `blockLiftFromCtxCNFW`. -/
theorem core_blockLiftFromCtxCNFW_of {fg fc : BWord → BWord}
    (hg : CorePolyTimeFn fg) (hc : CorePolyTimeFn fc) :
    CorePolyTimeFn (fun x => blockLiftFromCtxCNFW (fg x) (fc x)) := by
  obtain ⟨Cg, Dg, hCg⟩ := core_out_len_bound hg
  obtain ⟨Cb, Db, hCb⟩ := blockLiftClauseW_length_le
  refine core_pairListPolyFlatMapW_of (core_rrefGroupedFromCtxW_of hg hc) hg core_blockLiftClauseW_of
    (Cb * (Cg + 1) ^ Db) (Dg * Db) (Cb * (Cg + 1) ^ Db) (fun x it => by
      have h1 := hCb it (fg x)
      have hgx : (fg x).length + 1 ≤ (Cg + 1) * (x.length + 1) ^ Dg := by
        have hg1 := hCg x
        have hpos : 1 ≤ (x.length + 1) ^ Dg := Nat.pow_pos (Nat.succ_pos _)
        rw [Nat.add_mul, Nat.one_mul]; omega
      have hpow : ((fg x).length + 1) ^ Db ≤ (Cg + 1) ^ Db * (x.length + 1) ^ (Dg * Db) := by
        have hp := Nat.pow_le_pow_left hgx Db
        rw [Nat.mul_pow, ← Nat.pow_mul] at hp
        exact hp
      have hmul := Nat.mul_le_mul_left Cb hpow
      rw [← Nat.mul_assoc] at hmul
      have hmit := Nat.mul_le_mul_right it.length hmul
      omega)

private theorem liftLitBobW_eq {n m s k : Nat} {gctx : BWord} (hc : GKMPWordCtxOK n m s k gctx)
    (b0W b1W : BWord) (q0 q1 : Fin (2 ^ k))
    (lt : Lit (s * rrefBlockLen n m s)) (α : Fin s → Fin (2 ^ k))
    (hmatch : (if unary (blockOf (rrefBlockLen_pos n m s) lt.var).val == b0W then unary q0.val
      else if unary (blockOf (rrefBlockLen_pos n m s) lt.var).val == b1W then unary q1.val
      else [false]) = unary (α (blockOf (rrefBlockLen_pos n m s) lt.var)).val) :
    liftLitBobW (encodeLitW lt)
        (pairWord gctx (pairWord (pairWord b0W b1W) (pairWord (unary q0.val) (unary q1.val)))) =
      encodeLitW ⟨bobTableVar (blockOf (rrefBlockLen_pos n m s) lt.var)
        (offsetOf (rrefBlockLen_pos n m s) lt.var)
        (α (blockOf (rrefBlockLen_pos n m s) lt.var)), lt.sign⟩ := by
  dsimp only [liftLitBobW, encodeLitW, bobTableVar]
  simp only [fstWord_pairWord, sndWord_pairWord, hc.hl, hc.hp2k, hc.hsk]
  rw [unaryDivModW_eq lt.var.val (rrefBlockLen n m s) (rrefBlockLen_pos n m s),
    fstWord_pairWord, sndWord_pairWord]
  have hblk : lt.var.val / rrefBlockLen n m s =
      (blockOf (rrefBlockLen_pos n m s) lt.var).val := rfl
  have hoff : lt.var.val % rrefBlockLen n m s =
      (offsetOf (rrefBlockLen_pos n m s) lt.var).val := rfl
  rw [hblk, hoff, hmatch, unaryMulW_eq, unaryAddW_eq, unaryMulW_eq, unaryAddW_eq, unaryAddW_eq]

private theorem liftClauseCoreW_eq {n m s k : Nat} {gctx : BWord} (hc : GKMPWordCtxOK n m s k gctx)
    (c : Clause (s * rrefBlockLen n m s)) (b0W b1W : BWord) (q0 q1 : Fin (2 ^ k))
    (α : Fin s → Fin (2 ^ k)) (pre : List (Lit (liftVarCount s (rrefBlockLen n m s) k)))
    (hmatch : ∀ lt ∈ c, (if unary (blockOf (rrefBlockLen_pos n m s) lt.var).val == b0W then unary q0.val
      else if unary (blockOf (rrefBlockLen_pos n m s) lt.var).val == b1W then unary q1.val
      else [false]) = unary (α (blockOf (rrefBlockLen_pos n m s) lt.var)).val) :
    liftClauseCoreW gctx (encodeClauseW c) b0W b1W (unary q0.val) (unary q1.val) (encodeClauseW pre) =
      encodeClauseW (pre ++ c.map fun lt =>
        ⟨bobTableVar (blockOf (rrefBlockLen_pos n m s) lt.var)
          (offsetOf (rrefBlockLen_pos n m s) lt.var)
          (α (blockOf (rrefBlockLen_pos n m s) lt.var)), lt.sign⟩) := by
  dsimp only [liftClauseCoreW, encodeClauseW]
  have hmap : pairListMapW liftLitBobW (encodePairList (c.map encodeLitW))
      (pairWord gctx (pairWord (pairWord b0W b1W) (pairWord (unary q0.val) (unary q1.val)))) =
      encodePairList ((c.map fun lt =>
        ⟨bobTableVar (blockOf (rrefBlockLen_pos n m s) lt.var)
          (offsetOf (rrefBlockLen_pos n m s) lt.var)
          (α (blockOf (rrefBlockLen_pos n m s) lt.var)), lt.sign⟩).map encodeLitW) := by
    rw [pairListMapW_encode, List.map_map, List.map_map]
    apply congrArg encodePairList
    induction c with
    | nil => rfl
    | cons lt rest ih =>
        simp only [List.map_cons]
        exact congrArg₂ List.cons
          (liftLitBobW_eq hc b0W b1W q0 q1 lt α (hmatch lt List.mem_cons_self))
          (ih fun lt' hlt' => hmatch lt' (List.mem_cons_of_mem _ hlt'))
  rw [hmap, pairListConcatW_encode, List.map_append]

private theorem list_flatMap_congr {α β : Type _} {xs : List α} {f g : α → List β}
    (h : ∀ x ∈ xs, f x = g x) : xs.flatMap f = xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
      simp only [List.flatMap_cons]
      exact congrArg₂ List.append (h a List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

private theorem unary_ne_nil (n : Nat) : (unary n == []) = false := by
  simp [unary]

private theorem blockLiftClauseW_eq {n m s k : Nat} {gctx : BWord} (hc : GKMPWordCtxOK n m s k gctx)
    (c : Clause (s * rrefBlockLen n m s))
    (hw : clauseBlockWidth (rrefBlockLen_pos n m s) c ≤ 2) :
    blockLiftClauseW (encodeClauseW c) gctx =
      encodePairList (((allBlockAssigns (2 ^ k) (Nat.pow_pos (by omega))
        (clauseBlocks (rrefBlockLen_pos n m s) c)).map
        (liftClauseWith (rrefBlockLen_pos n m s) k c)).map encodeClauseW) := by
  have hℓ := rrefBlockLen_pos n m s
  have hk : 0 < 2 ^ k := Nat.pow_pos (by omega)
  dsimp only [blockLiftClauseW]
  rw [hc.hl, clauseBlocksW_eq hℓ c, pairListLenW_encode, List.length_map]
  cases hcb : clauseBlocks hℓ c with
  | nil =>
      simp only [List.length_nil, show unary 0 = [false] from rfl, beq_self_eq_true, ↓reduceIte,
        liftClause0W, allBlockAssigns, List.map_cons, List.map_nil]
      have hq0 : unary (⟨0, hk⟩ : Fin (2 ^ k)).val = [false] := rfl
      have hcore := liftClauseCoreW_eq hc c [] [] ⟨0, hk⟩ ⟨0, hk⟩ (fun _ => ⟨0, hk⟩) []
        (fun lt _ => by
          rw [unary_ne_nil]
          rfl)
      rw [hq0, show encodeClauseW ([] : Clause (liftVarCount s (rrefBlockLen n m s) k)) = encodePairList [] from rfl,
        show encodePairList [] = ([] : BWord) from rfl] at hcore
      have hl : liftClauseWith hℓ k c (fun _ => ⟨0, hk⟩) =
          [] ++ c.map fun lt => ⟨bobTableVar (blockOf hℓ lt.var) (offsetOf hℓ lt.var) ⟨0, hk⟩, lt.sign⟩ := by
        dsimp only [liftClauseWith]
        rw [hcb, List.flatMap_nil]
      rw [hl]
      simpa only [List.nil_append, encodePairList] using congrArg (fun w => pairWord w []) hcore
  | cons i0 rest =>
      cases rest with
      | nil =>
          have hb_mem : ∀ lt ∈ c, blockOf hℓ lt.var = i0 := fun lt hlt => by
            have hm : blockOf hℓ lt.var ∈ clauseBlocks hℓ c := by
              dsimp only [clauseBlocks]
              rw [List.mem_dedup]
              exact List.mem_map.mpr ⟨lt, hlt, rfl⟩
            rw [hcb, List.mem_singleton] at hm
            exact hm
          simp only [List.length_cons, List.length_nil, Nat.zero_add,
            show unary 1 = [true, false] from rfl,
            show ([true, false] == [false]) = false from rfl, Bool.false_eq_true, ↓reduceIte,
            beq_self_eq_true, List.map_cons, List.map_nil, encodePairList, fstWord_pairWord]
          dsimp only [liftClause1W]
          rw [hc.hp2k, natRangeW_eq, ← finRange_map_val (2 ^ k), List.map_map, pairListMapW_encode]
          dsimp only [allBlockAssigns]
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_map]
          apply congrArg encodePairList
          apply List.map_congr_left
          intro q0 _
          dsimp only [Function.comp_def]
          simp only [fstWord_pairWord, sndWord_pairWord]
          rw [hc.hk, ptrMismatchLitsW_eq (ℓ := rrefBlockLen n m s) i0 q0]
          have hcore := liftClauseCoreW_eq hc c (unary i0.val) [] q0 ⟨0, hk⟩
            (fun v => if v = i0 then q0 else ⟨0, hk⟩) (ptrMismatchLits i0 q0)
            (fun lt hlt => by
              simp only [hb_mem lt hlt, beq_self_eq_true, ↓reduceIte])
          have hq0 : unary (⟨0, hk⟩ : Fin (2 ^ k)).val = [false] := rfl
          rw [hq0] at hcore
          have hl : liftClauseWith hℓ k c (fun v => if v = i0 then q0 else ⟨0, hk⟩) =
              ptrMismatchLits i0 q0 ++ c.map fun lt =>
                ⟨bobTableVar (blockOf hℓ lt.var) (offsetOf hℓ lt.var)
                  (if blockOf hℓ lt.var = i0 then q0 else ⟨0, hk⟩), lt.sign⟩ := by
            dsimp only [liftClauseWith]
            rw [hcb]
            simp
          rw [hcore, hl]
      | cons i1 rest2 =>
          cases rest2 with
          | nil =>
              have hnod : ([i0, i1] : List (Fin s)).Nodup := by
                rw [← hcb]; exact List.nodup_dedup _
              have hi01 : i0 ≠ i1 := fun h => by subst h; simp at hnod
              have hb_mem : ∀ lt ∈ c, blockOf hℓ lt.var = i0 ∨ blockOf hℓ lt.var = i1 := fun lt hlt => by
                have hm : blockOf hℓ lt.var ∈ clauseBlocks hℓ c := by
                  dsimp only [clauseBlocks]
                  rw [List.mem_dedup]
                  exact List.mem_map.mpr ⟨lt, hlt, rfl⟩
                rw [hcb] at hm
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                exact hm
              simp only [List.length_cons, List.length_nil, Nat.zero_add,
                show unary 2 = [true, true, false] from rfl,
                show ([true, true, false] == [false]) = false from rfl,
                show ([true, true, false] == [true, false]) = false from rfl,
                Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, encodePairList,
                fstWord_pairWord, sndWord_pairWord]
              dsimp only [liftClause2W]
              rw [hc.hp2k, mkPairsW_eq (2 ^ k) (2 ^ k), pairListMapW_encode, List.map_map]
              dsimp only [allBlockAssigns, mkPairs]
              simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
                List.map_flatMap, List.flatMap_map, List.map_map]
              apply congrArg encodePairList
              apply list_flatMap_congr
              intro q1 _
              apply List.map_congr_left
              intro q0 _
              dsimp only [Function.comp_def]
              simp only [fstWord_pairWord, sndWord_pairWord]
              rw [hc.hk, ptrMismatchLitsW_eq (ℓ := rrefBlockLen n m s) i0 q0,
                ptrMismatchLitsW_eq (ℓ := rrefBlockLen n m s) i1 q1]
              have hcc : pairListConcatW
                  (encodeClauseW (ptrMismatchLits (ℓ := rrefBlockLen n m s) i0 q0))
                  (encodeClauseW (ptrMismatchLits (ℓ := rrefBlockLen n m s) i1 q1)) =
                  encodeClauseW (ptrMismatchLits (ℓ := rrefBlockLen n m s) i0 q0 ++
                    ptrMismatchLits (ℓ := rrefBlockLen n m s) i1 q1) := by
                dsimp only [encodeClauseW]
                rw [pairListConcatW_encode, List.map_append]
              rw [hcc]
              let α : Fin s → Fin (2 ^ k) := fun v =>
                if v = i0 then q0 else if v = i1 then q1 else ⟨0, hk⟩
              have hpre : ptrMismatchLits (ℓ := rrefBlockLen n m s) i0 q0 ++
                  ptrMismatchLits (ℓ := rrefBlockLen n m s) i1 q1 =
                  (clauseBlocks hℓ c).flatMap fun i => ptrMismatchLits i (α i) := by
                rw [hcb]
                simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, α,
                  ↓reduceIte, eq_false hi01.symm]
              have hcore := liftClauseCoreW_eq hc c (unary i0.val) (unary i1.val) q0 q1 α
                (ptrMismatchLits i0 q0 ++ ptrMismatchLits i1 q1)
                (fun lt hlt => by
                  rcases hb_mem lt hlt with h0 | h1
                  · simp only [h0, beq_self_eq_true, ↓reduceIte, α]
                  · have hne : (unary i1.val == unary i0.val) = false := by
                      rw [beq_eq_false_iff_ne]
                      exact fun h => hi01.symm (Fin.ext (unary_inj h))
                    simp only [h1, hne, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, α,
                      eq_false hi01.symm])
              have hl : liftClauseWith hℓ k c α =
                  (ptrMismatchLits i0 q0 ++ ptrMismatchLits i1 q1) ++ c.map fun lt =>
                    ⟨bobTableVar (blockOf hℓ lt.var) (offsetOf hℓ lt.var) (α (blockOf hℓ lt.var)), lt.sign⟩ := by
                dsimp only [liftClauseWith]
                rw [← hpre]
              rw [hl, ← hcore]
          | cons i2 rest3 =>
              dsimp only [clauseBlockWidth] at hw
              rw [hcb] at hw
              simp only [List.length_cons] at hw
              omega

private theorem pairListFlatMapW_encode_map {α : Type _} (g : BWord → BWord → BWord) (u : BWord)
    (xs : List α) (enc : α → BWord) (gs : α → List BWord)
    (hg : ∀ x ∈ xs, g (enc x) u = encodePairList (gs x)) :
    pairListFlatMapW g (encodePairList (xs.map enc)) u = encodePairList (xs.flatMap gs) := by
  dsimp only [pairListFlatMapW]
  rw [pairListReverseW_encode, ← List.map_reverse, pairListStateFoldl_encode]
  have hgen : ∀ (as : List α) (bs : List BWord),
      (∀ x ∈ as, g (enc x) u = encodePairList (gs x)) →
      (as.map enc).foldl (fun st item => pairListConcatW (g item u) st) (encodePairList bs) =
        encodePairList ((as.reverse.flatMap gs) ++ bs) := by
    intro as
    induction as with
    | nil => intro bs _; rfl
    | cons a rest ih =>
        intro bs ha
        simp only [List.map_cons, List.foldl_cons, List.reverse_cons, List.flatMap_append,
          List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
        rw [ha a List.mem_cons_self, pairListConcatW_encode]
        exact ih (gs a ++ bs) fun x hx => ha x (List.mem_cons_of_mem _ hx)
  have h0 := hgen xs.reverse [] fun x hx => hg x (List.mem_reverse.mp hx)
  simp only [List.reverse_reverse, List.append_nil] at h0
  exact h0

/-- Exact specification of `blockLiftFromCtxCNFW`: produces `encodeCNFW (gkmpLiftedRRefCNF F s k)`
on any valid `GKMPWordCtxOK n F.length s k gctx`. -/
theorem blockLiftFromCtxCNFW_eq {n s k : Nat} {gctx : BWord} (F : CNF n)
    (hc : GKMPWordCtxOK n F.length s k gctx) :
    blockLiftFromCtxCNFW gctx (encodeCNFW F) = encodeCNFW (gkmpLiftedRRefCNF F s k) := by
  dsimp only [blockLiftFromCtxCNFW, gkmpLiftedRRefCNF, blockLiftCNF]
  rw [rrefGroupedFromCtxW_eq F hc]
  dsimp only [encodeCNFW]
  rw [pairListFlatMapW_encode_map blockLiftClauseW gctx (rrefGroupedCNF F s) encodeClauseW
    (fun c => ((allBlockAssigns (2 ^ k) (Nat.pow_pos (by omega))
      (clauseBlocks (rrefBlockLen_pos n F.length s) c)).map
      (liftClauseWith (rrefBlockLen_pos n F.length s) k c)).map encodeClauseW)
    (fun c hcMem => blockLiftClauseW_eq hc c (rrefGroupedCNF_blockWidth_le_two F s hcMem))]
  rw [List.map_flatMap]

end RRefToBlockAndLiftW

/-! ## Section 3: GKMP Polynomial-Time Reduction and Universal Trade-Off Bounds -/

section GKMPReduction

private def gkmpW (Cw : Nat) (kLogW : BWord) : BWord :=
  unaryAddW (unaryMulW (unary 1200) (unaryMulW (unary (Cw + 1)) kLogW)) (unary 301)

private theorem core_gkmpW {fk : BWord → BWord} (Cw : Nat) (hk : CorePolyTimeFn fk) :
    CorePolyTimeFn (fun x => gkmpW Cw (fk x)) :=
  core_unaryAdd_of (core_unaryMul_of (core_const (unary 1200))
    (core_unaryMul_of (core_const (unary (Cw + 1))) hk)) (core_const (unary 301))

private theorem gkmpW_eq (Cw kLog : Nat) :
    gkmpW Cw (unary kLog) = unary (1200 * ((Cw + 1) * kLog) + 301) := by
  dsimp only [gkmpW]; rw [unaryMulW_eq, unaryMulW_eq, unaryAddW_eq]

private def gkmpN (n₀W wW : BWord) : BWord :=
  unaryAddW n₀W (unaryAddW (unaryAddW wW wW) (unary 30))

private theorem core_gkmpN {fn fw : BWord → BWord} (hn : CorePolyTimeFn fn) (hw : CorePolyTimeFn fw) :
    CorePolyTimeFn (fun x => gkmpN (fn x) (fw x)) :=
  core_unaryAdd_of hn (core_unaryAdd_of (core_unaryAdd_of hw hw) (core_const (unary 30)))

private theorem gkmpN_eq (n₀ w : Nat) : gkmpN (unary n₀) (unary w) = unary (n₀ + (2 * w + 30)) := by
  dsimp only [gkmpN]; simp only [unaryAddW_eq]; apply congrArg unary; omega

private def gkmpS (nW wW : BWord) : BWord := unaryMulW (unary 6) (unaryMulW nW wW)

private theorem core_gkmpS {fn fw : BWord → BWord} (hn : CorePolyTimeFn fn) (hw : CorePolyTimeFn fw) :
    CorePolyTimeFn (fun x => gkmpS (fn x) (fw x)) :=
  core_unaryMul_of (core_const (unary 6)) (core_unaryMul_of hn hw)

private theorem gkmpS_eq (n w : Nat) : gkmpS (unary n) (unary w) = unary (6 * n * w) := by
  dsimp only [gkmpS]; rw [unaryMulW_eq, unaryMulW_eq, ← Nat.mul_assoc]

private def gkmpL (nW mW sW : BWord) : BWord :=
  unaryAddW (unaryAddW (unaryAddW (unaryMulW (unary 3) nW) mW) (unaryAddW sW sW)) (unary 5)

private theorem core_gkmpL {fn fm fs : BWord → BWord}
    (hn : CorePolyTimeFn fn) (hm : CorePolyTimeFn fm) (hs : CorePolyTimeFn fs) :
    CorePolyTimeFn (fun x => gkmpL (fn x) (fm x) (fs x)) :=
  core_unaryAdd_of (core_unaryAdd_of (core_unaryAdd_of
    (core_unaryMul_of (core_const (unary 3)) hn) hm) (core_unaryAdd_of hs hs)) (core_const (unary 5))

private theorem gkmpL_eq (n m s : Nat) :
    gkmpL (unary n) (unary m) (unary s) = unary (rrefBlockLen n m s) := by
  dsimp only [gkmpL, rrefBlockLen]
  simp only [unaryMulW_eq, unaryAddW_eq]
  apply congrArg unary; omega

private def gkmpPow2Clamp10 (MW kW : BWord) : BWord :=
  let p16 := unary 16
  let p256 := unaryMulW p16 p16
  let p65536 := unaryMulW p256 p256
  let p2_20 := unaryMulW p65536 p16
  let base := unaryMulW p2_20 (unaryAddW MW p16)
  let b2 := unaryMulW base base
  let b4 := unaryMulW b2 b2
  let b8 := unaryMulW b4 b4
  unaryPow2ClampedW (unaryMulW b8 b2) kW

private theorem core_gkmpPow2Clamp10 {fM fk : BWord → BWord}
    (hM : CorePolyTimeFn fM) (hk : CorePolyTimeFn fk) :
    CorePolyTimeFn (fun x => gkmpPow2Clamp10 (fM x) (fk x)) := by
  let hp16 := core_const (unary 16)
  let hp2_20 := core_unaryMul_of (core_unaryMul_of (core_unaryMul_of hp16 hp16) (core_unaryMul_of hp16 hp16)) hp16
  let hb := core_unaryMul_of hp2_20 (core_unaryAdd_of hM hp16)
  let hb2 := core_unaryMul_of hb hb
  let hb4 := core_unaryMul_of hb2 hb2
  let hb8 := core_unaryMul_of hb4 hb4
  exact core_unaryPow2ClampedW_of (core_unaryMul_of hb8 hb2) hk

private theorem gkmpPow2Clamp10_eq (M : Nat) :
    gkmpPow2Clamp10 (unary M) (unary (10 * (Nat.log2 (M + 16) + 20))) =
      unary (2 ^ (10 * (Nat.log2 (M + 16) + 20))) := by
  dsimp only [gkmpPow2Clamp10]
  have hb : unaryMulW (unaryMulW (unaryMulW (unaryMulW (unary 16) (unary 16))
        (unaryMulW (unary 16) (unary 16))) (unary 16)) (unaryAddW (unary M) (unary 16)) =
      unary (2 ^ 20 * (M + 16)) := by
    simp only [unaryAddW_eq, unaryMulW_eq]; apply congrArg unary; omega
  have hp : ∀ a : Nat, unaryMulW (unary a) (unary a) = unary (a * a) := fun a => unaryMulW_eq a a
  rw [hb, hp, hp, hp, unaryMulW_eq]
  have h10 : ((((2 ^ 20 * (M + 16)) * (2 ^ 20 * (M + 16))) * ((2 ^ 20 * (M + 16)) * (2 ^ 20 * (M + 16)))) *
        (((2 ^ 20 * (M + 16)) * (2 ^ 20 * (M + 16))) * ((2 ^ 20 * (M + 16)) * (2 ^ 20 * (M + 16))))) *
        ((2 ^ 20 * (M + 16)) * (2 ^ 20 * (M + 16))) = (2 ^ 20 * (M + 16)) ^ 10 := by ring
  rw [h10, unaryPow2ClampedW_eq _ _ (Nat.pow_pos (by omega)), Nat.min_eq_left (gkmp_two_pow_k_poly_bound M)]

/-- GKMP (`STOC 2020`) polynomial-time reduction `gkmpReductionW Cw xs`: compiles a binary-encoded
CNF `xs` via `binWordToCNFW` and `clog2BoundW` into canonical
`encodeFormula (gkmpLiftedRRefCNF (liftCNF n _ F₀) s k).toFormula`. -/
def gkmpReductionW (Cw : Nat) (xs : BWord) : BWord :=
  let bc := binWordToCNFW xs
  let n₀W := fstWord bc
  let cnf₀W := sndWord bc
  let wW := gkmpW Cw (clog2BoundW xs)
  let nW := gkmpN n₀W wW
  let sW := gkmpS nW wW
  let mW := pairListLenW cnf₀W
  let ℓW := gkmpL nW mW sW
  let MW := unaryMulW sW ℓW
  let kW := unaryMulW (unary 10) (unaryAddW (clog2BoundW (unaryAddW MW (unary 13))) (unary 19))
  let p2kW := gkmpPow2Clamp10 MW kW
  let gctx := mkGKMPWordCtx nW mW sW kW p2kW
  let liftV := unaryAddW (unaryMulW sW kW) (unaryMulW MW p2kW)
  encodeCanonicalFormulaW liftV (blockLiftFromCtxCNFW gctx cnf₀W)

/-- `gkmpReductionW Cw` is computable in deterministic polynomial time (`CorePolyTimeFn`). -/
theorem core_gkmpReductionW (Cw : Nat) : CorePolyTimeFn (gkmpReductionW Cw) := by
  let hn₀ := core_fst_of core_binWordToCNFW
  let hcnf := core_snd_of core_binWordToCNFW
  let hw := core_gkmpW Cw core_clog2BoundW
  let hn := core_gkmpN hn₀ hw
  let hs := core_gkmpS hn hw
  let hm := core_pairListLenW_of hcnf
  let hℓ := core_gkmpL hn hm hs
  let hM := core_unaryMul_of hs hℓ
  let hk := core_unaryMul_of (core_const (unary 10))
    (core_unaryAdd_of (core_comp core_clog2BoundW (core_unaryAdd_of hM (core_const (unary 13))))
      (core_const (unary 19)))
  let hp2k := core_gkmpPow2Clamp10 hM hk
  let hgctx := core_mkGKMPWordCtx hn hm hs hk hp2k
  let hliftV := core_unaryAdd_of (core_unaryMul_of hs hk) (core_unaryMul_of hM hp2k)
  let hbl := core_blockLiftFromCtxCNFW_of hgctx hcnf
  exact (core_comp core_encodeCanonicalFormulaW (core_pair hliftV hbl)).of_eq fun xs => by
    simp [gkmpReductionW, fstWord_pairWord, sndWord_pairWord]

private theorem clog2BoundW_unary_add13_eq (M : Nat) :
    clog2BoundW (unary (M + 13)) = unary (Nat.log2 (M + 16) + 1) := by
  obtain ⟨k₀, hk₀W, _, hk₀_ub, hk₀_pow⟩ := clog2BoundW_spec (unary (M + 13))
  rw [unary_length] at hk₀_ub hk₀_pow
  have h16 : M + 13 + 1 + 2 = M + 16 := by omega
  rw [h16] at hk₀_ub hk₀_pow
  have hk_lt : Nat.log2 (M + 16) < k₀ := (Nat.log2_lt (by omega)).mpr (by omega)
  have hk_eq : k₀ = Nat.log2 (M + 16) + 1 := by omega
  rwa [← hk_eq]

private theorem gkmpReductionW_eq_formula (Cw : Nat) (xs : BWord) (n₀ : Nat) (F₀ : CNF n₀)
    (kLog : Nat) (hbc : binWordToCNFW xs = pairWord (unary n₀) (encodeCNFW F₀))
    (hkLogW : clog2BoundW xs = unary kLog)
    (hn : n₀ ≤ n₀ + (2 * (1200 * ((Cw + 1) * kLog) + 301) + 30)) :
    let d := (Cw + 1) * kLog
    let w := 1200 * d + 301
    let n := n₀ + (2 * w + 30)
    let s := 6 * n * w
    let F := ResolutionAutomatabilityHardness.liftCNF n hn F₀
    let M := s * rrefBlockLen n F.length s
    let k := 10 * (Nat.log2 (M + 16) + 20)
    gkmpReductionW Cw xs = encodeFormula (gkmpLiftedRRefCNF F s k).toFormula := by
  intro d w n s F M k
  let ℓ := rrefBlockLen n F.length s
  dsimp only [gkmpReductionW]
  rw [hbc, hkLogW, fstWord_pairWord, sndWord_pairWord, gkmpW_eq, gkmpN_eq, gkmpS_eq]
  have hF_enc : encodeCNFW F₀ = encodeCNFW F := (encodeCNFW_liftCNF hn F₀).symm
  have hF_len : pairListLenW (encodeCNFW F) = unary F.length := by
    dsimp only [encodeCNFW]; rw [pairListLenW_encode, List.length_map]
  rw [hF_enc, hF_len, gkmpL_eq, unaryMulW_eq]
  have hkW : unaryMulW (unary 10)
      (unaryAddW (clog2BoundW (unaryAddW (unary M) (unary 13))) (unary 19)) = unary k := by
    rw [unaryAddW_eq, clog2BoundW_unary_add13_eq, unaryAddW_eq, unaryMulW_eq]
  rw [hkW, gkmpPow2Clamp10_eq M,
    blockLiftFromCtxCNFW_eq F (mkGKMPWordCtx_ok n F.length s k),
    show unaryAddW (unaryMulW (unary s) (unary k)) (unaryMulW (unary M) (unary (2 ^ k))) =
        unary (liftVarCount s ℓ k) from by
      rw [unaryMulW_eq, unaryMulW_eq, unaryAddW_eq]
      apply congrArg unary; dsimp only [liftVarCount, M, ℓ],
    encodeCanonicalFormulaW_eq (gkmpLiftedRRefCNF F s k)]

/-- Exact specification of `gkmpReductionW Cw xs`: yields `encodeFormula (gkmpLiftedRRefCNF F s k).toFormula`
together with all GKMP width/capacity/satisfiability side conditions and the UNSAT proof-length lower bound. -/
theorem gkmpReductionW_spec (Cw : Nat) (xs : BWord) :
    ∃ (n₀ : Nat) (F₀ : CNF n₀) (kLog : Nat)
      (hn_le : n₀ ≤ n₀ + (2 * (1200 * ((Cw + 1) * kLog) + 301) + 30)),
      1 ≤ n₀ ∧ n₀ ≤ xs.length + 1 ∧ F₀.length ≤ xs.length + 2 ∧
      binWordToCNFW xs = pairWord (unary n₀) (encodeCNFW F₀) ∧
      (satWordBin xs = true ↔ ∃ α : Fin n₀ → Bool, PigeonholeTreeResolution.CNF.eval F₀ α = true) ∧
      clog2BoundW xs = unary kLog ∧ 1 ≤ kLog ∧
      kLog ≤ Nat.log2 (xs.length + 2) + 1 ∧ xs.length + 2 < 2 ^ kLog ∧
      let d := (Cw + 1) * kLog
      let w := 1200 * d + 301
      let n := n₀ + (2 * w + 30)
      let s := 6 * n * w
      let F := ResolutionAutomatabilityHardness.liftCNF n hn_le F₀
      let ℓ := rrefBlockLen n F.length s
      let M := s * ℓ
      let k := 10 * (Nat.log2 (M + 16) + 20)
      1 ≤ d ∧ 1 ≤ n ∧ 6 * n * (1200 * d + 301) ≤ s ∧ 400 * d + 100 < s ∧ s ≤ 2 ^ n ∧ d ≤ M ∧
      150 ≤ k ∧ 2 * (k + 1) * s * ℓ + 2 * d * k + 10 ≤ 2 ^ (k / 2) ∧
      s * ℓ * 2 ^ (k / 2) < (2 ^ (k / 5)) ^ 4 ∧
      gkmpReductionW Cw xs = encodeFormula (gkmpLiftedRRefCNF F s k).toFormula ∧
      (satWordBin xs = true ↔ ∃ α : Fin n → Bool, PigeonholeTreeResolution.CNF.eval F α = true) ∧
      (∀ {pf : BWord}, (¬ ∃ α : Fin n₀ → Bool, PigeonholeTreeResolution.CNF.eval F₀ α = true) →
        cpVerifier.accepts (gkmpReductionW Cw xs) pf = true → 2 ^ (d * k) < pf.length) := by
  obtain ⟨n₀, F₀, hn₀1, hn₀le, hF₀len, hbc, hsat₀⟩ := binWordToCNFW_spec xs
  obtain ⟨kLog, hkLogW, hkLog1, hkLog_ub, hkLog_pow⟩ := clog2BoundW_spec xs
  let d := (Cw + 1) * kLog
  let w := 1200 * d + 301
  let n := n₀ + (2 * w + 30)
  let s := 6 * n * w
  have hd1 : 1 ≤ d := Nat.mul_pos (Nat.succ_pos _) hkLog1
  have hn_le : n₀ ≤ n := Nat.le_add_right n₀ _
  have hw_lb : 400 * d + 100 < w := by dsimp only [w]; omega
  have hn_lb : 2 * w + 30 ≤ n := Nat.le_add_left _ n₀
  have hn1 : 1 ≤ n := le_trans (by decide : 1 ≤ 30) (le_trans (Nat.le_add_left 30 _) hn_lb)
  have hS : 400 * d + 100 < s :=
    lt_of_lt_of_le hw_lb (Nat.le_mul_of_pos_left w (Nat.mul_pos (by decide) hn1))
  have hs2 : s ≤ 2 ^ n := by
    have h2w : 2 * w ≤ n := le_trans (Nat.le_add_right _ 30) hn_lb
    have hn10 : 10 ≤ n := le_trans (by decide : 10 ≤ 30) (le_trans (Nat.le_add_left 30 _) hn_lb)
    have h3n2 : s ≤ 3 * n ^ 2 := by
      calc s = 3 * n * (2 * w) := by dsimp only [s]; ring
        _ ≤ 3 * n * n := Nat.mul_le_mul_left _ h2w
        _ = 3 * n ^ 2 := by rw [Nat.pow_two, Nat.mul_assoc]
    exact le_trans h3n2 (three_mul_sq_le_two_pow n hn10)
  let F := ResolutionAutomatabilityHardness.liftCNF n hn_le F₀
  let ℓ := rrefBlockLen n F.length s
  let M := s * ℓ
  let k := 10 * (Nat.log2 (M + 16) + 20)
  have hdM : d ≤ M := by
    have hdw : d ≤ w := by dsimp only [w]; omega
    have h1 : d ≤ s := le_trans hdw (Nat.le_mul_of_pos_left w (Nat.mul_pos (by decide) hn1))
    exact le_trans h1 (Nat.le_mul_of_pos_right s (rrefBlockLen_pos n F.length s))
  obtain ⟨hk150, hk_err, hk_cap⟩ := gkmp_k_lifting_conditions M d hdM
  have hk_err' : 2 * (k + 1) * s * ℓ + 2 * d * k + 10 ≤ 2 ^ (k / 2) := by
    have hM_mul : 2 * (k + 1) * s * ℓ = 2 * (k + 1) * M := Nat.mul_assoc _ _ _
    rw [hM_mul]; exact hk_err
  have hred := gkmpReductionW_eq_formula Cw xs n₀ F₀ kLog hbc hkLogW hn_le
  refine ⟨n₀, F₀, kLog, hn_le, hn₀1, hn₀le, hF₀len, hbc, hsat₀, hkLogW, hkLog1, hkLog_ub, hkLog_pow,
    hd1, hn1, le_refl _, hS, hs2, hdM, hk150, hk_err', hk_cap, hred,
    Iff.trans hsat₀ (eval_liftCNF_iff hn_le F₀), ?_⟩
  intro pf hunsat0 hacc
  rw [hred] at hacc
  exact gkmpLiftedRRef_unsat_cpVerifier_exp_lb hn1 hd1 (le_refl _) hs2 hk150 hS hk_err' hk_cap
    (unsat_liftCNF_of_not_sat hn_le hunsat0) hacc

private theorem poly_gkmp_proof_bound
    (V W Sdag C_V C_W C_Sdag P E_V E_W E_S C_pf D_gk : Nat) (hP1 : 1 ≤ P)
    (hV : V ≤ C_V * P ^ E_V) (hW : W ≤ C_W * P ^ E_W) (hS : Sdag ≤ C_Sdag * P ^ E_S)
    (hprod1 : E_V + E_S + max (E_W + E_V) (E_V + E_S) ≤ D_gk)
    (hC_pf : 1000 * ((6 * C_V + 2) * C_Sdag + 4) *
      ((C_W + 2) * (C_V + 5) + ((6 * C_V + 2) * C_Sdag + 4) + C_V * (C_W + 5) + 10) ≤ C_pf) :
    1000 * ((6 * V + 2) * Sdag + 4) *
      ((W + 2) * (V + 5) + ((6 * V + 2) * Sdag + 4) + V * (W + 5) + 10) ≤ C_pf * P ^ D_gk := by
  have hP_mono : ∀ {a b}, a ≤ b → P ^ a ≤ P ^ b := fun h => Nat.pow_le_pow_right hP1 h
  have hPV : 1 ≤ P ^ E_V := Nat.pow_pos hP1
  have hPW : 1 ≤ P ^ E_W := Nat.pow_pos hP1
  have hV5 : V + 5 ≤ (C_V + 5) * P ^ E_V := by rw [Nat.add_mul]; omega
  have hW2 : W + 2 ≤ (C_W + 2) * P ^ E_W := by rw [Nat.add_mul]; omega
  have hW5 : W + 5 ≤ (C_W + 5) * P ^ E_W := by rw [Nat.add_mul]; omega
  have h6V2 : 6 * V + 2 ≤ (6 * C_V + 2) * P ^ E_V := by
    have hm : 6 * V ≤ (6 * C_V) * P ^ E_V := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 6 hV
    rw [Nat.add_mul]; omega
  have hQ : (6 * V + 2) * Sdag + 4 ≤ ((6 * C_V + 2) * C_Sdag + 4) * P ^ (E_V + E_S) := by
    have hmul : (6 * V + 2) * Sdag ≤ ((6 * C_V + 2) * C_Sdag) * P ^ (E_V + E_S) := by
      rw [Nat.pow_add]
      calc (6 * V + 2) * Sdag ≤ ((6 * C_V + 2) * P ^ E_V) * (C_Sdag * P ^ E_S) := Nat.mul_le_mul h6V2 hS
        _ = (6 * C_V + 2) * C_Sdag * (P ^ E_V * P ^ E_S) := by ring
    have h1 : 1 ≤ P ^ (E_V + E_S) := Nat.pow_pos hP1
    have heq : ((6 * C_V + 2) * C_Sdag + 4) * P ^ (E_V + E_S) =
        ((6 * C_V + 2) * C_Sdag) * P ^ (E_V + E_S) + 4 * P ^ (E_V + E_S) := by ring
    omega
  have hWV : (W + 2) * (V + 5) ≤ (C_W + 2) * (C_V + 5) * P ^ (E_W + E_V) := by
    rw [Nat.pow_add]; calc (W + 2) * (V + 5) ≤ ((C_W + 2) * P ^ E_W) * ((C_V + 5) * P ^ E_V) := Nat.mul_le_mul hW2 hV5
      _ = (C_W + 2) * (C_V + 5) * (P ^ E_W * P ^ E_V) := by ring
  have hVW : V * (W + 5) ≤ C_V * (C_W + 5) * P ^ (E_W + E_V) := by
    rw [Nat.add_comm E_W E_V, Nat.pow_add]
    calc V * (W + 5) ≤ (C_V * P ^ E_V) * ((C_W + 5) * P ^ E_W) := Nat.mul_le_mul hV hW5
      _ = C_V * (C_W + 5) * (P ^ E_V * P ^ E_W) := by ring
  let E_mid := max (E_W + E_V) (E_V + E_S)
  have hPm : 1 ≤ P ^ E_mid := Nat.pow_pos hP1
  have hQ_m : (6 * V + 2) * Sdag + 4 ≤ ((6 * C_V + 2) * C_Sdag + 4) * P ^ E_mid :=
    le_trans hQ (Nat.mul_le_mul_left _ (hP_mono (le_max_right (E_W + E_V) (E_V + E_S))))
  have hWV_m : (W + 2) * (V + 5) ≤ (C_W + 2) * (C_V + 5) * P ^ E_mid :=
    le_trans hWV (Nat.mul_le_mul_left _ (hP_mono (le_max_left (E_W + E_V) (E_V + E_S))))
  have hVW_m : V * (W + 5) ≤ C_V * (C_W + 5) * P ^ E_mid :=
    le_trans hVW (Nat.mul_le_mul_left _ (hP_mono (le_max_left (E_W + E_V) (E_V + E_S))))
  have hS_sum : (W + 2) * (V + 5) + ((6 * V + 2) * Sdag + 4) + V * (W + 5) + 10 ≤
      ((C_W + 2) * (C_V + 5) + ((6 * C_V + 2) * C_Sdag + 4) + C_V * (C_W + 5) + 10) * P ^ E_mid := by
    have hd : ((C_W + 2) * (C_V + 5) + ((6 * C_V + 2) * C_Sdag + 4) + C_V * (C_W + 5) + 10) * P ^ E_mid =
        (C_W + 2) * (C_V + 5) * P ^ E_mid + ((6 * C_V + 2) * C_Sdag + 4) * P ^ E_mid +
          C_V * (C_W + 5) * P ^ E_mid + 10 * P ^ E_mid := by ring
    omega
  calc 1000 * ((6 * V + 2) * Sdag + 4) *
        ((W + 2) * (V + 5) + ((6 * V + 2) * Sdag + 4) + V * (W + 5) + 10)
      ≤ 1000 * (((6 * C_V + 2) * C_Sdag + 4) * P ^ (E_V + E_S)) *
          (((C_W + 2) * (C_V + 5) + ((6 * C_V + 2) * C_Sdag + 4) + C_V * (C_W + 5) + 10) * P ^ E_mid) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 1000 hQ) hS_sum
    _ = 1000 * ((6 * C_V + 2) * C_Sdag + 4) *
          ((C_W + 2) * (C_V + 5) + ((6 * C_V + 2) * C_Sdag + 4) + C_V * (C_W + 5) + 10) *
          P ^ (E_V + E_S + E_mid) := by rw [Nat.pow_add]; ring
    _ ≤ C_pf * P ^ D_gk := Nat.mul_le_mul hC_pf (hP_mono hprod1)

private theorem nat_add_one_le_two_pow : ∀ x : Nat, x + 1 ≤ 2 ^ x
  | 0 => by decide
  | x + 1 => by
      have := nat_add_one_le_two_pow x
      have : 1 ≤ 2 ^ x := Nat.pow_pos (by decide)
      rw [Nat.pow_succ']; omega

private theorem nat_le_two_pow_self (x : Nat) : x ≤ 2 ^ x :=
  le_trans (Nat.le_succ x) (nat_add_one_le_two_pow x)

private theorem mul_pow_le {x y a b P e1 e2 e : Nat} (hP : 1 ≤ P)
    (hx : x ≤ a * P ^ e1) (hy : y ≤ b * P ^ e2) (he : e1 + e2 ≤ e) :
    x * y ≤ (a * b) * P ^ e := by
  calc x * y ≤ (a * P ^ e1) * (b * P ^ e2) := Nat.mul_le_mul hx hy
    _ = (a * b) * P ^ (e1 + e2) := by rw [Nat.pow_add, Nat.mul_mul_mul_comm]
    _ ≤ (a * b) * P ^ e := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hP he)

private theorem gkmp_param_bounds
    (n₀ F_len xs_len w C_2k C_V n s ℓ M k P : Nat)
    (hn₀le : n₀ ≤ xs_len + 1) (hFle : F_len ≤ xs_len + 2)
    (hC2k_lb : (2 ^ 20 * (198 * 507 + 16)) ^ 10 ≤ C_2k)
    (hCV : C_V = 198 * C_2k + 198 * 507 * C_2k)
    (hn : n = n₀ + (2 * w + 30)) (hs : s = 6 * n * w) (hℓ : ℓ = 3 * n + F_len + 2 * s + 5)
    (hM : M = s * ℓ) (hk : k = 10 * (Nat.log2 (M + 16) + 20)) (hP : P = (xs_len + 2) * (w + 1)) :
    1 ≤ P ∧ xs_len + 1 ≤ P ∧ w ≤ P ∧ n ≤ 33 * P ∧ F_len ≤ P ∧ s ≤ 198 * P ^ 2 ∧
    ℓ ≤ 507 * P ^ 2 ∧ M ≤ 198 * 507 * P ^ 4 ∧ 2 ^ k ≤ C_2k * P ^ 40 ∧ k ≤ C_2k * P ^ 40 ∧
    liftVarCount s ℓ k ≤ C_V * P ^ 44 := by
  have hP1 : 1 ≤ P := by rw [hP]; exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hxs_le : xs_len + 1 ≤ P := by
    rw [hP]; exact le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have hw_le : w ≤ P := by rw [hP]; exact le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have hn_ub : n ≤ 33 * P := by
    rw [hn]
    calc n₀ + (2 * w + 30) ≤ P + (2 * P + 30 * P) := Nat.add_le_add (le_trans hn₀le hxs_le)
          (Nat.add_le_add (Nat.mul_le_mul_left 2 hw_le) (Nat.le_mul_of_pos_right 30 hP1))
      _ = 33 * P := by ring
  have hm_ub : F_len ≤ P := le_trans hFle (by rw [hP]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have hs_ub : s ≤ 198 * P ^ 2 := by
    calc s = 6 * n * w := hs
      _ ≤ 6 * (33 * P) * P := Nat.mul_le_mul (Nat.mul_le_mul_left 6 hn_ub) hw_le
      _ = 198 * P ^ 2 := by rw [Nat.pow_two]; ring
  have hℓ_ub : ℓ ≤ 507 * P ^ 2 := by
    have hP12 : P ≤ P ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) P
    have h3n : 3 * n ≤ 99 * P ^ 2 :=
      le_trans (Nat.mul_le_mul_left 3 hn_ub) (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_left 99 hP12)
    have hm2 : F_len ≤ 1 * P ^ 2 := by rw [Nat.one_mul]; exact le_trans hm_ub hP12
    have h2s : 2 * s ≤ 396 * P ^ 2 := by have h1 := Nat.mul_le_mul_left 2 hs_ub; rwa [← Nat.mul_assoc] at h1
    have h5 : 5 ≤ 11 * P ^ 2 := le_trans (by decide : 5 ≤ 11) (Nat.le_mul_of_pos_right 11 (Nat.pow_pos hP1))
    rw [hℓ]
    calc 3 * n + F_len + 2 * s + 5 ≤ 99 * P ^ 2 + 1 * P ^ 2 + 396 * P ^ 2 + 11 * P ^ 2 :=
          Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h3n hm2) h2s) h5
      _ = 507 * P ^ 2 := by ring
  have hM_ub : M ≤ 198 * 507 * P ^ 4 := by rw [hM]; exact mul_pow_le hP1 hs_ub hℓ_ub (le_refl 4)
  have h2k_ub : 2 ^ k ≤ C_2k * P ^ 40 := by
    have hm16 : M + 16 ≤ (198 * 507 + 16) * P ^ 4 := by
      rw [Nat.add_mul]; exact Nat.add_le_add hM_ub (Nat.le_mul_of_pos_right 16 (Nat.pow_pos hP1))
    have hbase : 2 ^ 20 * (M + 16) ≤ (2 ^ 20 * (198 * 507 + 16)) * P ^ 4 := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left (2 ^ 20) hm16
    have hp : (2 ^ 20 * (M + 16)) ^ 10 ≤ (2 ^ 20 * (198 * 507 + 16)) ^ 10 * P ^ 40 := by
      calc (2 ^ 20 * (M + 16)) ^ 10 ≤ ((2 ^ 20 * (198 * 507 + 16)) * P ^ 4) ^ 10 := Nat.pow_le_pow_left hbase 10
        _ = (2 ^ 20 * (198 * 507 + 16)) ^ 10 * (P ^ 4) ^ 10 := Nat.mul_pow _ _ 10
        _ = (2 ^ 20 * (198 * 507 + 16)) ^ 10 * P ^ 40 := by rw [← Nat.pow_mul]
    rw [hk]; exact le_trans (gkmp_two_pow_k_poly_bound M) (le_trans hp (Nat.mul_le_mul_right _ hC2k_lb))
  have hk_ub : k ≤ C_2k * P ^ 40 := le_trans (nat_le_two_pow_self k) h2k_ub
  have hV_ub : liftVarCount s ℓ k ≤ C_V * P ^ 44 := by
    have hsk : s * k ≤ (198 * C_2k) * P ^ 44 := mul_pow_le hP1 hs_ub hk_ub (by decide)
    have hsℓk : s * ℓ * 2 ^ k ≤ (198 * 507 * C_2k) * P ^ 44 := by
      rw [← hM]; exact mul_pow_le hP1 hM_ub h2k_ub (le_refl 44)
    have hv : C_V * P ^ 44 = (198 * C_2k) * P ^ 44 + (198 * 507 * C_2k) * P ^ 44 := by rw [hCV, Nat.add_mul]
    dsimp only [liftVarCount]; rw [hv]; exact Nat.add_le_add hsk hsℓk
  exact ⟨hP1, hxs_le, hw_le, hn_ub, hm_ub, hs_ub, hℓ_ub, hM_ub, h2k_ub, hk_ub, hV_ub⟩

private theorem gkmp_sd_bound
    (n F_len s k P C_2k C_S C_Sdag : Nat) (hP1 : 1 ≤ P)
    (hn_ub : n ≤ 33 * P) (hm_ub : F_len ≤ P) (hs_ub : s ≤ 198 * P ^ 2)
    (h2k_ub : 2 ^ k ≤ C_2k * P ^ 40)
    (hCS_lb : 14 * 199 ^ 2 * 34 ^ 2 + 3 * 199 * 2 + 20 * 199 ≤ C_S)
    (hSdag : C_Sdag = 4 * C_S * C_2k ^ 3 + 1) :
    (14 * (s + 1) ^ 2 * (n + 1) ^ 2 + 3 * (s + 1) * (F_len + 1) + 20 * (s + 1)) *
      ((2 ^ k) ^ 2 * 2 ^ (k + 2)) + 1 ≤ C_Sdag * P ^ 126 := by
  have hs1 : s + 1 ≤ 199 * P ^ 2 := by
    calc s + 1 ≤ 198 * P ^ 2 + P ^ 2 := Nat.add_le_add hs_ub (Nat.pow_pos hP1)
      _ = 199 * P ^ 2 := by ring
  have hn1 : n + 1 ≤ 34 * P := by
    calc n + 1 ≤ 33 * P + P := Nat.add_le_add hn_ub hP1
      _ = 34 * P := by ring
  have hn1p : n + 1 ≤ 34 * P ^ 1 := by simpa only [Nat.pow_one] using hn1
  have hm1 : F_len + 1 ≤ 2 * P ^ 1 := by
    rw [Nat.pow_one]; calc F_len + 1 ≤ P + P := Nat.add_le_add hm_ub hP1
      _ = 2 * P := by ring
  have hS1 : 14 * (s + 1) ^ 2 * (n + 1) ^ 2 ≤ 14 * 199 ^ 2 * 34 ^ 2 * P ^ 6 := by
    have hs2 : (s + 1) ^ 2 ≤ 199 ^ 2 * P ^ 4 := by
      rw [Nat.pow_two, Nat.pow_two 199]; exact mul_pow_le hP1 hs1 hs1 (le_refl 4)
    have hn2 : (n + 1) ^ 2 ≤ 34 ^ 2 * P ^ 2 := by
      rw [Nat.pow_two, Nat.pow_two 34]; exact mul_pow_le hP1 hn1p hn1p (le_refl 2)
    have h14 : 14 * (s + 1) ^ 2 ≤ (14 * 199 ^ 2) * P ^ 4 := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 14 hs2
    exact mul_pow_le hP1 h14 hn2 (le_refl 6)
  have hS2 : 3 * (s + 1) * (F_len + 1) ≤ 3 * 199 * 2 * P ^ 6 := by
    have h3s : 3 * (s + 1) ≤ (3 * 199) * P ^ 2 := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 3 hs1
    exact mul_pow_le hP1 h3s hm1 (by decide)
  have hS3 : 20 * (s + 1) ≤ 20 * 199 * P ^ 6 := by
    have h := Nat.mul_le_mul_left 20
      (le_trans hs1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hP1 (by decide : 2 ≤ 6))))
    rwa [← Nat.mul_assoc] at h
  have hS_tot : 14 * (s + 1) ^ 2 * (n + 1) ^ 2 + 3 * (s + 1) * (F_len + 1) + 20 * (s + 1) ≤
      C_S * P ^ 6 := by
    have hsum := Nat.add_le_add (Nat.add_le_add hS1 hS2) hS3
    rw [← Nat.add_mul, ← Nat.add_mul] at hsum; exact le_trans hsum (Nat.mul_le_mul_right _ hCS_lb)
  have h2k3 : (2 ^ k) ^ 2 * 2 ^ (k + 2) ≤ 4 * C_2k ^ 3 * P ^ 120 := by
    have heq : (2 ^ k) ^ 2 * 2 ^ (k + 2) = 4 * (2 ^ k) ^ 3 := by rw [Nat.pow_add]; ring
    have hp : (2 ^ k) ^ 3 ≤ C_2k ^ 3 * P ^ 120 := by
      have hp0 := Nat.pow_le_pow_left h2k_ub 3; rwa [Nat.mul_pow, ← Nat.pow_mul P 40 3] at hp0
    rw [heq, Nat.mul_assoc]; exact Nat.mul_le_mul_left 4 hp
  have hm : (14 * (s + 1) ^ 2 * (n + 1) ^ 2 + 3 * (s + 1) * (F_len + 1) + 20 * (s + 1)) *
      ((2 ^ k) ^ 2 * 2 ^ (k + 2)) ≤ (4 * C_S * C_2k ^ 3) * P ^ 126 := by
    have hm0 := mul_pow_le hP1 hS_tot h2k3 (le_refl 126)
    rwa [Nat.mul_left_comm C_S 4, ← Nat.mul_assoc 4 C_S] at hm0
  have hc : C_Sdag * P ^ 126 = (4 * C_S * C_2k ^ 3) * P ^ 126 + P ^ 126 := by rw [hSdag, Nat.add_mul, Nat.one_mul]
  rw [hc]; exact Nat.add_le_add hm (Nat.pow_pos hP1)

private theorem gkmp_word_bounds_from_oracle
    (C_b D_b C_g D_g C_bl D_bl C_e D_e C_2k C_S : Nat)
    (C_V C_Sdag E_w1 C_garg E_bl C_W E_W E_xarg C_x E_x E_mid D_gk C_pf C_gk : Nat)
    (hCb : ∀ x : BWord, (binWordToCNFW x).length ≤ C_b * (x.length + 1) ^ D_b)
    (hCg : ∀ u : BWord, (mkGKMPWordCtx (fstWord u) (fstWord (sndWord u))
      (fstWord (sndWord (sndWord u))) (fstWord (sndWord (sndWord (sndWord u))))
      (sndWord (sndWord (sndWord (sndWord u))))).length ≤ C_g * (u.length + 1) ^ D_g)
    (hCbl : ∀ p : BWord, (blockLiftFromCtxCNFW (fstWord p) (sndWord p)).length ≤ C_bl * (p.length + 1) ^ D_bl)
    (hCe : ∀ p : BWord, (encodeCanonicalFormulaW (fstWord p) (sndWord p)).length ≤ C_e * (p.length + 1) ^ D_e)
    (hC2k_lb : (2 ^ 20 * (198 * 507 + 16)) ^ 10 ≤ C_2k)
    (hCS_lb : 14 * 199 ^ 2 * 34 ^ 2 + 3 * 199 * 2 + 20 * 199 ≤ C_S)
    (hCV : C_V = 198 * C_2k + 198 * 507 * C_2k) (hSdag : C_Sdag = 4 * C_S * C_2k ^ 3 + 1)
    (hEw1 : E_w1 = max 40 D_b) (hCgarg : C_garg = 2 * 34 + 2 * 2 + 2 * 199 + 2 * (C_2k + 1) + (C_2k + 1) + 10)
    (hEbl : E_bl = max (E_w1 * D_g) D_b)
    (hCW : C_W = (C_bl + 1) * (2 * (C_g + 1) * C_garg ^ D_g + C_b + 4) ^ D_bl) (hEW : E_W = E_bl * D_bl)
    (hExarg : E_xarg = max 44 E_W) (hCx : C_x = (C_e + 1) * (2 * (C_V + 1) + C_W + 4) ^ D_e) (hEx : E_x = E_xarg * D_e)
    (hEmid : E_mid = max (E_W + 44) (44 + 126)) (hDgk : D_gk = max E_x (max (44 + 126 + E_mid) 1))
    (hCpf : C_pf = 1000 * ((6 * C_V + 2) * C_Sdag + 4) *
      ((C_W + 2) * (C_V + 5) + ((6 * C_V + 2) * C_Sdag + 4) + C_V * (C_W + 5) + 10))
    (hCgk : C_gk = max C_x C_pf)
    (Cw : Nat) (xs : BWord) (n₀ : Nat) (F₀ : CNF n₀) (kLog : Nat)
    (hn₀le : n₀ ≤ xs.length + 1) (hF₀len : F₀.length ≤ xs.length + 2)
    (hbc : binWordToCNFW xs = pairWord (unary n₀) (encodeCNFW F₀))
    (hkLogW : clog2BoundW xs = unary kLog) (_hkLog1 : 1 ≤ kLog)
    (hn : n₀ ≤ n₀ + (2 * (1200 * ((Cw + 1) * kLog) + 301) + 30)) :
    let d := (Cw + 1) * kLog
    let w := 1200 * d + 301
    let n := n₀ + (2 * w + 30)
    let _s := 6 * n * w
    let F := ResolutionAutomatabilityHardness.liftCNF n hn F₀
    let P := (xs.length + 2) * (w + 1)
    (gkmpReductionW Cw xs).length ≤ C_gk * P ^ D_gk ∧
    ((∃ α : Fin n → Bool, F.eval α = true) →
      ∃ pf : BWord, pf.length ≤ C_gk * P ^ D_gk ∧ cpVerifier.accepts (gkmpReductionW Cw xs) pf = true) := by
  let d := (Cw + 1) * kLog
  let w := 1200 * d + 301
  let n := n₀ + (2 * w + 30)
  let s := 6 * n * w
  let F := ResolutionAutomatabilityHardness.liftCNF n hn F₀
  let ℓ := rrefBlockLen n F.length s
  let M := s * ℓ
  let k := 10 * (Nat.log2 (M + 16) + 20)
  let P := (xs.length + 2) * (w + 1)
  have hF_len_le : F.length ≤ xs.length + 2 := by rw [liftCNF_length]; exact hF₀len
  obtain ⟨hP1, hxs_le, _, hn_ub, hm_ub, hs_ub, _, _, h2k_ub, hk_ub, hV_ub⟩ :=
    gkmp_param_bounds n₀ F.length xs.length w C_2k C_V n s ℓ M k P
      hn₀le hF_len_le hC2k_lb hCV rfl rfl rfl rfl rfl rfl
  have hP_mono : ∀ {a b}, a ≤ b → P ^ a ≤ P ^ b := fun h => Nat.pow_le_pow_right hP1 h
  have hcnf0_le : (encodeCNFW F₀).length ≤ C_b * P ^ D_b := by
    have h1 : (encodeCNFW F₀).length ≤ (binWordToCNFW xs).length := by
      rw [hbc, pairWord_length]
      exact le_trans (Nat.le_add_left _ (2 * (unary n₀).length)) (Nat.le_add_right _ 1)
    exact le_trans h1 (le_trans (hCb xs) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hxs_le _)))
  have hred := gkmpReductionW_eq_formula Cw xs n₀ F₀ kLog hbc hkLogW hn
  have hred_canon : gkmpReductionW Cw xs =
      encodeCanonicalFormulaW (unary (liftVarCount s ℓ k)) (encodeCNFW (gkmpLiftedRRefCNF F s k)) := by
    rw [hred, encodeCanonicalFormulaW_eq (gkmpLiftedRRefCNF F s k)]
  let gctx := mkGKMPWordCtx (unary n) (unary F.length) (unary s) (unary k) (unary (2 ^ k))
  have hgctx_le : gctx.length ≤ C_g * C_garg ^ D_g * P ^ (E_w1 * D_g) := by
    let uG := pairWord (unary n) (pairWord (unary F.length) (pairWord (unary s) (pairWord (unary k) (unary (2 ^ k)))))
    have h1 := hCg uG; dsimp only [uG] at h1; simp only [fstWord_pairWord, sndWord_pairWord] at h1
    have huG_len : uG.length + 1 ≤ C_garg * P ^ E_w1 := by
      have hPw : 1 ≤ P ^ E_w1 := Nat.pow_pos hP1
      have h1w : 1 ≤ E_w1 := by rw [hEw1]; exact le_trans (by decide : 1 ≤ 40) (le_max_left 40 D_b)
      have h2w : 2 ≤ E_w1 := by rw [hEw1]; exact le_trans (by decide : 2 ≤ 40) (le_max_left 40 D_b)
      have h40w : 40 ≤ E_w1 := by rw [hEw1]; exact le_max_left 40 D_b
      have hP1w : P ≤ P ^ E_w1 := by simpa only [Nat.pow_one] using hP_mono h1w
      have hP2w := hP_mono h2w
      have hP40w := hP_mono h40w
      have hn_w : n + 1 ≤ 34 * P ^ E_w1 := by
        rw [show 34 * P ^ E_w1 = 33 * P ^ E_w1 + P ^ E_w1 by ring]
        exact Nat.add_le_add (le_trans hn_ub (Nat.mul_le_mul_left 33 hP1w)) hPw
      have hm_w : F.length + 1 ≤ 2 * P ^ E_w1 := by
        rw [show 2 * P ^ E_w1 = P ^ E_w1 + P ^ E_w1 by ring]; exact Nat.add_le_add (le_trans hm_ub hP1w) hPw
      have hs_w : s + 1 ≤ 199 * P ^ E_w1 := by
        rw [show 199 * P ^ E_w1 = 198 * P ^ E_w1 + P ^ E_w1 by ring]
        exact Nat.add_le_add (le_trans hs_ub (Nat.mul_le_mul_left 198 hP2w)) hPw
      have hk_w : k + 1 ≤ (C_2k + 1) * P ^ E_w1 := by
        rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_le_add (le_trans hk_ub (Nat.mul_le_mul_left C_2k hP40w)) hPw
      have h2k_w : 2 ^ k + 1 ≤ (C_2k + 1) * P ^ E_w1 := by
        rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_le_add (le_trans h2k_ub (Nat.mul_le_mul_left C_2k hP40w)) hPw
      have huG_eq : uG.length + 1 =
          2 * (n + 1) + 2 * (F.length + 1) + 2 * (s + 1) + 2 * (k + 1) + (2 ^ k + 1) + 5 := by
        dsimp only [uG]; simp only [pairWord_length, unary_length]; ring
      rw [huG_eq]
      calc 2 * (n + 1) + 2 * (F.length + 1) + 2 * (s + 1) + 2 * (k + 1) + (2 ^ k + 1) + 5
          ≤ 2 * (34 * P ^ E_w1) + 2 * (2 * P ^ E_w1) + 2 * (199 * P ^ E_w1) +
              2 * ((C_2k + 1) * P ^ E_w1) + (C_2k + 1) * P ^ E_w1 + 10 * P ^ E_w1 :=
            Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
              (Nat.mul_le_mul_left 2 hn_w) (Nat.mul_le_mul_left 2 hm_w))
              (Nat.mul_le_mul_left 2 hs_w)) (Nat.mul_le_mul_left 2 hk_w)) h2k_w)
              (le_trans (by decide : 5 ≤ 10) (Nat.le_mul_of_pos_right 10 hPw))
        _ = C_garg * P ^ E_w1 := by rw [hCgarg]; ring
    have hpow := Nat.pow_le_pow_left huG_len D_g; rw [Nat.mul_pow, ← Nat.pow_mul] at hpow
    exact le_trans h1 (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left C_g hpow)
  have hW_le : (encodeCNFW (gkmpLiftedRRefCNF F s k)).length ≤ C_W * P ^ E_W := by
    rw [← blockLiftFromCtxCNFW_eq F (mkGKMPWordCtx_ok n F.length s k), encodeCNFW_liftCNF hn F₀]
    have h1 := hCbl (pairWord gctx (encodeCNFW F₀))
    simp only [fstWord_pairWord, sndWord_pairWord, pairWord_length] at h1
    have hPbl : 1 ≤ P ^ E_bl := Nat.pow_pos hP1
    have hEw_bl : E_w1 * D_g ≤ E_bl := by rw [hEbl]; exact le_max_left _ _
    have hDb_bl : D_b ≤ E_bl := by rw [hEbl]; exact le_max_right _ _
    have hgb : gctx.length ≤ C_g * C_garg ^ D_g * P ^ E_bl :=
      le_trans hgctx_le (Nat.mul_le_mul_left _ (hP_mono hEw_bl))
    have hcb : (encodeCNFW F₀).length ≤ C_b * P ^ E_bl := le_trans hcnf0_le (Nat.mul_le_mul_left C_b (hP_mono hDb_bl))
    have hgb2 : gctx.length ≤ (C_g + 1) * C_garg ^ D_g * P ^ E_bl :=
      le_trans hgb (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ C_g)))
    have harg : 2 * gctx.length + (encodeCNFW F₀).length + 2 ≤
        (2 * (C_g + 1) * C_garg ^ D_g + C_b + 4) * P ^ E_bl := by
      calc 2 * gctx.length + (encodeCNFW F₀).length + 2
          ≤ 2 * ((C_g + 1) * C_garg ^ D_g * P ^ E_bl) + C_b * P ^ E_bl + 4 * P ^ E_bl :=
            Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 hgb2) hcb)
              (le_trans (by decide : 2 ≤ 4) (Nat.le_mul_of_pos_right 4 hPbl))
        _ = (2 * (C_g + 1) * C_garg ^ D_g + C_b + 4) * P ^ E_bl := by ring
    have hpow := Nat.pow_le_pow_left harg D_bl; rw [Nat.mul_pow, ← Nat.pow_mul] at hpow
    have hbm := Nat.mul_le_mul (Nat.le_succ C_bl) hpow
    rw [← Nat.mul_assoc] at hbm; rw [hCW, hEW]; exact le_trans h1 hbm
  have hx_le : (gkmpReductionW Cw xs).length ≤ C_x * P ^ E_x := by
    rw [hred_canon]
    have h1 := hCe (pairWord (unary (liftVarCount s ℓ k)) (encodeCNFW (gkmpLiftedRRefCNF F s k)))
    simp only [fstWord_pairWord, sndWord_pairWord, pairWord_length, unary_length] at h1
    have hPx : 1 ≤ P ^ E_xarg := Nat.pow_pos hP1
    have h44_x : 44 ≤ E_xarg := by rw [hExarg]; exact le_max_left 44 E_W
    have hEW_x : E_W ≤ E_xarg := by rw [hExarg]; exact le_max_right 44 E_W
    have hVx : liftVarCount s ℓ k + 1 ≤ (C_V + 1) * P ^ E_xarg := by
      have hv1 := le_trans hV_ub (Nat.mul_le_mul_left C_V (hP_mono h44_x))
      rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_le_add hv1 hPx
    have hWx : (encodeCNFW (gkmpLiftedRRefCNF F s k)).length ≤ C_W * P ^ E_xarg :=
      le_trans hW_le (Nat.mul_le_mul_left C_W (hP_mono hEW_x))
    have harg : 2 * (liftVarCount s ℓ k + 1) + (encodeCNFW (gkmpLiftedRRefCNF F s k)).length + 2 ≤
        (2 * (C_V + 1) + C_W + 4) * P ^ E_xarg := by
      calc 2 * (liftVarCount s ℓ k + 1) + (encodeCNFW (gkmpLiftedRRefCNF F s k)).length + 2
          ≤ 2 * ((C_V + 1) * P ^ E_xarg) + C_W * P ^ E_xarg + 4 * P ^ E_xarg :=
            Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 hVx) hWx)
              (le_trans (by decide : 2 ≤ 4) (Nat.le_mul_of_pos_right 4 hPx))
        _ = (2 * (C_V + 1) + C_W + 4) * P ^ E_xarg := by ring
    have hpow := Nat.pow_le_pow_left harg D_e; rw [Nat.mul_pow, ← Nat.pow_mul] at hpow
    have hbm := Nat.mul_le_mul (Nat.le_succ C_e) hpow
    rw [← Nat.mul_assoc] at hbm; rw [hCx, hEx]; exact le_trans h1 hbm
  have h_out : (gkmpReductionW Cw xs).length ≤ C_gk * P ^ D_gk := by
    rw [hCgk, hDgk]; exact le_trans hx_le (Nat.mul_le_mul (le_max_left C_x C_pf) (hP_mono (le_max_left E_x _)))
  refine ⟨h_out, ?_⟩
  rintro ⟨α, hα⟩
  obtain ⟨pf, hpf_len, hpf_acc⟩ := gkmpLiftedRRef_sat_cpVerifier_bound F α hα s k
  have hSdag_ub := gkmp_sd_bound n F.length s k P C_2k C_S C_Sdag hP1 hn_ub hm_ub hs_ub h2k_ub hCS_lb hSdag
  have hpf_ub : pf.length ≤ C_pf * P ^ D_gk :=
    le_trans hpf_len (poly_gkmp_proof_bound (liftVarCount s ℓ k)
      (encodeCNFW (gkmpLiftedRRefCNF F s k)).length _ C_V C_W C_Sdag P 44 E_W 126 C_pf D_gk
      hP1 hV_ub hW_le hSdag_ub
      (by rw [hDgk, hEmid]; exact le_trans (le_max_left (44 + 126 + _) 1) (le_max_right E_x _))
      (by rw [hCpf]))
  exact ⟨pf, le_trans hpf_ub (Nat.mul_le_mul_right _ (by rw [hCgk]; exact le_max_right C_x C_pf)),
    by rw [hred]; exact hpf_acc⟩

private theorem gkmp_bounds_from_oracle
    (C_b D_b C_g D_g C_bl D_bl C_e D_e C_2k C_S : Nat)
    (hCb : ∀ x : BWord, (binWordToCNFW x).length ≤ C_b * (x.length + 1) ^ D_b)
    (hCg : ∀ u : BWord, (mkGKMPWordCtx (fstWord u) (fstWord (sndWord u))
      (fstWord (sndWord (sndWord u))) (fstWord (sndWord (sndWord (sndWord u))))
      (sndWord (sndWord (sndWord (sndWord u))))).length ≤ C_g * (u.length + 1) ^ D_g)
    (hCbl : ∀ p : BWord, (blockLiftFromCtxCNFW (fstWord p) (sndWord p)).length ≤ C_bl * (p.length + 1) ^ D_bl)
    (hCe : ∀ p : BWord, (encodeCanonicalFormulaW (fstWord p) (sndWord p)).length ≤ C_e * (p.length + 1) ^ D_e)
    (hC2k_lb : (2 ^ 20 * (198 * 507 + 16)) ^ 10 ≤ C_2k)
    (hCS_lb : 14 * 199 ^ 2 * 34 ^ 2 + 3 * 199 * 2 + 20 * 199 ≤ C_S) :
    ∃ C_gk D_gk : Nat, 1 ≤ D_gk ∧ ∀ (Cw : Nat) (xs : BWord),
      ∀ (n₀ : Nat) (F₀ : CNF n₀) (kLog : Nat),
        n₀ ≤ xs.length + 1 → F₀.length ≤ xs.length + 2 →
        binWordToCNFW xs = pairWord (unary n₀) (encodeCNFW F₀) →
        clog2BoundW xs = unary kLog → 1 ≤ kLog →
        ∀ (hn : n₀ ≤ n₀ + (2 * (1200 * ((Cw + 1) * kLog) + 301) + 30)),
          let d := (Cw + 1) * kLog
          let w := 1200 * d + 301
          let n := n₀ + (2 * w + 30)
          let _s := 6 * n * w
          let F := ResolutionAutomatabilityHardness.liftCNF n hn F₀
          let P := (xs.length + 2) * (w + 1)
          (gkmpReductionW Cw xs).length ≤ C_gk * P ^ D_gk ∧
          ((∃ α : Fin n → Bool, F.eval α = true) →
            ∃ pf : BWord, pf.length ≤ C_gk * P ^ D_gk ∧ cpVerifier.accepts (gkmpReductionW Cw xs) pf = true) := by
  let C_V := 198 * C_2k + 198 * 507 * C_2k
  let C_Sdag := 4 * C_S * C_2k ^ 3 + 1
  let E_w1 := max 40 D_b
  let C_garg := 2 * 34 + 2 * 2 + 2 * 199 + 2 * (C_2k + 1) + (C_2k + 1) + 10
  let E_bl := max (E_w1 * D_g) D_b
  let C_W := (C_bl + 1) * (2 * (C_g + 1) * C_garg ^ D_g + C_b + 4) ^ D_bl
  let E_W := E_bl * D_bl
  let E_xarg := max 44 E_W
  let C_x := (C_e + 1) * (2 * (C_V + 1) + C_W + 4) ^ D_e
  let E_x := E_xarg * D_e
  let E_mid := max (E_W + 44) (44 + 126)
  let D_gk := max E_x (max (44 + 126 + E_mid) 1)
  let C_pf := 1000 * ((6 * C_V + 2) * C_Sdag + 4) *
    ((C_W + 2) * (C_V + 5) + ((6 * C_V + 2) * C_Sdag + 4) + C_V * (C_W + 5) + 10)
  let C_gk := max C_x C_pf
  refine ⟨C_gk, D_gk, le_trans (le_max_right _ 1) (le_max_right E_x _),
    fun Cw xs n₀ F₀ kLog hn₀le hF₀len hbc hkLogW hkLog1 hn =>
      gkmp_word_bounds_from_oracle C_b D_b C_g D_g C_bl D_bl C_e D_e C_2k C_S
        C_V C_Sdag E_w1 C_garg E_bl C_W E_W E_xarg C_x E_x E_mid D_gk C_pf C_gk
        hCb hCg hCbl hCe hC2k_lb hCS_lb rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        Cw xs n₀ F₀ kLog hn₀le hF₀len hbc hkLogW hkLog1 hn⟩

/-- Universal fixed-degree polynomial upper bounds for `gkmpReductionW Cw xs` (output formula
length and SAT-case `cpVerifier` proof length) in `P = (|xs| + 2) * (w + 1)` with constants
`C_gk, D_gk` strictly independent of `Cw` and `xs`. -/
theorem gkmpReductionW_universal_bounds :
    ∃ C_gk D_gk : Nat, 1 ≤ D_gk ∧ ∀ (Cw : Nat) (xs : BWord),
      ∀ (n₀ : Nat) (F₀ : CNF n₀) (kLog : Nat),
        n₀ ≤ xs.length + 1 → F₀.length ≤ xs.length + 2 →
        binWordToCNFW xs = pairWord (unary n₀) (encodeCNFW F₀) →
        clog2BoundW xs = unary kLog → 1 ≤ kLog →
        ∀ (hn : n₀ ≤ n₀ + (2 * (1200 * ((Cw + 1) * kLog) + 301) + 30)),
          let d := (Cw + 1) * kLog
          let w := 1200 * d + 301
          let n := n₀ + (2 * w + 30)
          let _s := 6 * n * w
          let F := ResolutionAutomatabilityHardness.liftCNF n hn F₀
          let P := (xs.length + 2) * (w + 1)
          (gkmpReductionW Cw xs).length ≤ C_gk * P ^ D_gk ∧
          ((∃ α : Fin n → Bool, F.eval α = true) →
            ∃ pf : BWord, pf.length ≤ C_gk * P ^ D_gk ∧
              cpVerifier.accepts (gkmpReductionW Cw xs) pf = true) := by
  obtain ⟨C_b, D_b, hCb⟩ := core_out_len_bound core_binWordToCNFW
  obtain ⟨C_g, D_g, hCg⟩ := core_out_len_bound (core_mkGKMPWordCtx
    core_fst (core_fst_of core_snd) (core_fst_of (core_snd_of core_snd))
    (core_fst_of (core_snd_of (core_snd_of core_snd)))
    (core_snd_of (core_snd_of (core_snd_of core_snd))))
  obtain ⟨C_bl, D_bl, hCbl⟩ := core_out_len_bound (core_blockLiftFromCtxCNFW_of core_fst core_snd)
  obtain ⟨C_e, D_e, hCe⟩ := core_out_len_bound core_encodeCanonicalFormulaW
  exact gkmp_bounds_from_oracle C_b D_b C_g D_g C_bl D_bl C_e D_e
    ((2 ^ 20 * (198 * 507 + 16)) ^ 10) (14 * 199 ^ 2 * 34 ^ 2 + 3 * 199 * 2 + 20 * 199)
    hCb hCg hCbl hCe (le_refl _) (le_refl _)

end GKMPReduction

/-! ## Section 4: `NP`-Hardness of Automating Cutting Planes and Unified Atlas -/

section CPAutomatabilityHardness

private theorem gkmp_exists_pow_two_gt_mul_pow (B D : Nat) :
    ∃ m : Nat, 1 ≤ m ∧ B * m ^ D < 2 ^ m := by
  let k := B + 2 * D + 6
  let m := 2 ^ k
  have hk_lt : 6 * (B + 1) * (D + 1) ^ 2 < m := by
    have hm_eq : m = 2 ^ 6 * 2 ^ B * 2 ^ D * 2 ^ D := by
      dsimp only [m, k]; simp only [Nat.pow_add]; ring
    rw [hm_eq]
    have hmul : (B + 1) * (D + 1) ^ 2 ≤ 2 ^ B * (2 ^ D * 2 ^ D) := by
      rw [Nat.pow_two]
      exact Nat.mul_le_mul (nat_add_one_le_two_pow B)
        (Nat.mul_le_mul (nat_add_one_le_two_pow D) (nat_add_one_le_two_pow D))
    rw [Nat.mul_assoc 6, Nat.mul_assoc (2 ^ 6 * 2 ^ B), Nat.mul_assoc (2 ^ 6)]
    exact Nat.mul_lt_mul_of_lt_of_le (by decide : 6 < 2 ^ 6) hmul
      (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))))
  have hsum_lt : B + D * k < m := by
    have hk_le : k ≤ 6 * (B + 1) * (D + 1) := by
      have h1 : 6 * (B + 1) * (D + 1) = 6 * B * D + 6 * B + 6 * D + 6 := by ring
      dsimp only [k]; omega
    have hdk : B + D * k ≤ (D + 1) * k := by
      have : B ≤ k := by dsimp only [k]; omega
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hle : (D + 1) * k ≤ 6 * (B + 1) * (D + 1) ^ 2 := by
      have := Nat.mul_le_mul_left (D + 1) hk_le
      have hsq : (D + 1) * (6 * (B + 1) * (D + 1)) = 6 * (B + 1) * (D + 1) ^ 2 := by
        rw [Nat.pow_two, Nat.mul_left_comm (D + 1), Nat.mul_assoc]
      omega
    exact lt_of_le_of_lt (le_trans hdk hle) hk_lt
  refine ⟨m, Nat.pow_pos (by decide), ?_⟩
  have hp : m ^ D = 2 ^ (D * k) := by dsimp only [m]; rw [← Nat.pow_mul, Nat.mul_comm]
  have hmD : B * m ^ D < 2 ^ (B + D * k) := by
    rw [Nat.pow_add, ← hp]
    exact Nat.mul_lt_mul_of_pos_right (nat_add_one_le_two_pow B) (Nat.pow_pos (Nat.pow_pos (by decide)))
  exact lt_trans hmD (Nat.pow_lt_pow_right (by decide) hsum_lt)

private theorem gkmp_unsat_contradiction
    (pfLen xsLen w kLog kL d Cw D_T m₀ C_fin B_c : Nat)
    (hd1 : 1 ≤ d) (hkLog1 : 1 ≤ kLog) (hm₀1 : 1 ≤ m₀) (hk1 : 1 ≤ kL)
    (hCw_succ : Cw + 1 = 2 * D_T + m₀)
    (hd_def : d = (Cw + 1) * kLog)
    (hw_def : w = 1200 * d + 301)
    (hB_def : B_c = C_fin * (3004 * D_T + 3004) ^ D_T)
    (hkLog_pow : xsLen + 2 < 2 ^ kLog)
    (hm₀_pow : B_c * m₀ ^ D_T < 2 ^ m₀)
    (hpf_poly : pfLen ≤ C_fin * ((xsLen + 2) * (w + 1)) ^ D_T)
    (hpf_ub_lb : 2 ^ (d * kL) < pfLen) : False := by
  have hP_exp : (xsLen + 2) * (w + 1) ≤ (3004 * D_T + 3004) * m₀ * 2 ^ (2 * kLog) := by
    have hw1_le : w + 1 ≤ 1502 * (Cw + 1) * kLog := by
      have h302 : 302 ≤ 302 * d := Nat.le_mul_of_pos_right 302 hd1
      rw [hw_def, Nat.mul_assoc 1502, ← hd_def]; omega
    have hc_le : 1502 * (Cw + 1) ≤ (3004 * D_T + 3004) * m₀ := by
      have h2d : 2 * D_T + m₀ ≤ (2 * D_T + 1) * m₀ := by
        have := Nat.le_mul_of_pos_right (2 * D_T) hm₀1
        rw [Nat.add_mul, Nat.one_mul]; omega
      rw [hCw_succ]
      calc 1502 * (2 * D_T + m₀) ≤ 1502 * ((2 * D_T + 1) * m₀) := Nat.mul_le_mul_left _ h2d
        _ = (3004 * D_T + 1502) * m₀ := by ring
        _ ≤ (3004 * D_T + 3004) * m₀ := Nat.mul_le_mul_right m₀ (by omega)
    have hk_2k : kLog ≤ 2 ^ kLog := nat_le_two_pow_self kLog
    calc (xsLen + 2) * (w + 1) ≤ 2 ^ kLog * ((3004 * D_T + 3004) * m₀ * 2 ^ kLog) :=
          Nat.mul_le_mul (le_of_lt hkLog_pow) (le_trans hw1_le (Nat.mul_le_mul hc_le hk_2k))
      _ = (3004 * D_T + 3004) * m₀ * (2 ^ kLog * 2 ^ kLog) := by ring
      _ = (3004 * D_T + 3004) * m₀ * 2 ^ (2 * kLog) := by
          rw [← Nat.pow_add, show kLog + kLog = 2 * kLog by omega]
  have hP_pow : ((xsLen + 2) * (w + 1)) ^ D_T ≤
      (3004 * D_T + 3004) ^ D_T * m₀ ^ D_T * 2 ^ (2 * D_T * kLog) := by
    have hp := Nat.pow_le_pow_left hP_exp D_T
    calc ((xsLen + 2) * (w + 1)) ^ D_T
        ≤ ((3004 * D_T + 3004) * m₀ * 2 ^ (2 * kLog)) ^ D_T := hp
      _ = (3004 * D_T + 3004) ^ D_T * m₀ ^ D_T * (2 ^ (2 * kLog)) ^ D_T := by
          rw [Nat.mul_pow, Nat.mul_pow]
      _ = (3004 * D_T + 3004) ^ D_T * m₀ ^ D_T * 2 ^ (2 * D_T * kLog) := by
          rw [← Nat.pow_mul, show 2 * kLog * D_T = 2 * D_T * kLog by ring]
  have hpf_lt : pfLen < 2 ^ (m₀ + 2 * D_T * kLog) := by
    have h1 : pfLen ≤ (B_c * m₀ ^ D_T) * 2 ^ (2 * D_T * kLog) := by
      calc pfLen ≤ C_fin * ((xsLen + 2) * (w + 1)) ^ D_T := hpf_poly
        _ ≤ C_fin * ((3004 * D_T + 3004) ^ D_T * m₀ ^ D_T * 2 ^ (2 * D_T * kLog)) :=
            Nat.mul_le_mul_left _ hP_pow
        _ = (B_c * m₀ ^ D_T) * 2 ^ (2 * D_T * kLog) := by rw [hB_def]; ring
    have h2 := Nat.mul_lt_mul_of_pos_right (k := 2 ^ (2 * D_T * kLog)) hm₀_pow (Nat.pow_pos (by decide))
    rw [← Nat.pow_add] at h2
    exact lt_of_le_of_lt h1 h2
  have hexp_le : m₀ + 2 * D_T * kLog ≤ d * kL := by
    have hm_k : m₀ ≤ m₀ * kLog := Nat.le_mul_of_pos_right m₀ hkLog1
    have hd_eq : d = 2 * D_T * kLog + m₀ * kLog := by rw [hd_def, hCw_succ]; ring
    exact le_trans (by rw [hd_eq, Nat.add_comm (2 * D_T * kLog)]; exact Nat.add_le_add_right hm_k _)
      (Nat.le_mul_of_pos_right d hk1)
  exact absurd (lt_of_lt_of_le hpf_lt (Nat.pow_le_pow_right (by decide) hexp_le)) (Nat.not_lt.mpr hpf_ub_lb.le)

/-- **GKMP (`STOC 2020`) `NP`-Hardness of Automating Cutting Planes (Binary SAT Version):**
if `cpVerifier` is `Automatable`, then binary-indexed CNF satisfiability `satWordBin` is decidable
in deterministic polynomial time (`SATCertificate.InP satWordBin`). -/
theorem automating_cp_implies_satWordBin_inP (hAuto : Automatable cpVerifier) :
    SATCertificate.InP satWordBin := by
  obtain ⟨prog, c, k, hauto⟩ := hAuto
  obtain ⟨C_gk, D_gk, hD_pos, h_gk⟩ := gkmpReductionW_universal_bounds
  let C_tot := c * (2 * C_gk + 1) ^ k + 1
  let D_T := (k + 1) * D_gk
  let C_fin := C_gk + C_tot + 2
  let B_c := C_fin * (3004 * D_T + 3004) ^ D_T
  obtain ⟨m₀, hm₀1, hm₀_pow⟩ := gkmp_exists_pow_two_gt_mul_pow B_c D_T
  generalize hCw_def : 2 * D_T + m₀ - 1 = Cw
  have hCw_succ : Cw + 1 = 2 * D_T + m₀ := by rw [← hCw_def]; omega
  let bX : BWord → BWord := fun xs => List.replicate (C_tot * ((true :: xs).length + 1) ^ D_T) true
  let hw : BWord → BWord := fun xs => gkmpW Cw (clog2BoundW xs)
  let bW : BWord → BWord := fun xs => List.replicate (1 * ((hw xs).tail.length + 1) ^ D_T) true
  let budW : BWord → BWord := fun xs => List.replicate ((bX xs).length * (bW xs).length) true
  let pfRun : BWord → BWord := fun xs =>
    (evalTransducer prog (gkmpReductionW Cw xs) ((budW xs).length + 1)).getD []
  let D_cp : BWord → Bool := fun xs => checkCPProofWord (gkmpReductionW Cw xs) (pfRun xs)
  have hbX : CorePolyTimeFn bX :=
    core_comp (core_polyBudget C_tot D_T) (core_consBit_of core_id true)
  have hhw : CorePolyTimeFn hw := core_gkmpW Cw core_clog2BoundW
  have hbW : CorePolyTimeFn bW :=
    core_comp (core_polyBudget 1 D_T) (core_tailW_of hhw)
  have hbud : CorePolyTimeFn budW := by
    simpa only [budW, List.length_replicate] using core_unaryLenMul hbX hbW
  have hpfRun : CorePolyTimeFn pfRun :=
    core_evalTransducerBounded hbud (core_gkmpReductionW Cw) prog
  have hD_core : CorePolyTimeFn (fun xs => [D_cp xs]) :=
    (core_comp core_checkCPProofWord (core_pair (core_gkmpReductionW Cw) hpfRun)).of_eq fun xs => by
      simp only [D_cp, fstWord_pairWord, sndWord_pairWord]
  have hD_inP : SATCertificate.InP D_cp := corePolyTimeFn_bool_to_inP hD_core
  suffices heq : D_cp = satWordBin by rwa [← heq]
  funext xs
  obtain ⟨n₀, F₀, kLog, hn_le, _, hn₀le, hF₀len, hbc, hsat₀, hkLogW, hkLog1, _, hkLog_pow,
    hd1, _, _, _, _, _, _, _, _, hgk_eq, hsat_iff, hunsat_lb⟩ := gkmpReductionW_spec Cw xs
  let d := (Cw + 1) * kLog
  let w := 1200 * d + 301
  let n := n₀ + (2 * w + 30)
  let s := 6 * n * w
  let F := ResolutionAutomatabilityHardness.liftCNF n hn_le F₀
  let M := s * rrefBlockLen n F.length s
  let kL := 10 * (Nat.log2 (M + 16) + 20)
  let P := (xs.length + 2) * (w + 1)
  have hP1 : 1 ≤ P := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  obtain ⟨hx_len, hsat_pf⟩ := h_gk Cw xs n₀ F₀ kLog hn₀le hF₀len hbc hkLogW hkLog1 hn_le
  have hbud_len : (budW xs).length = C_tot * P ^ D_T := by
    have hhw_eq : hw xs = unary w := by dsimp only [hw]; rw [hkLogW, gkmpW_eq]
    dsimp only [budW, bX, bW]
    rw [List.length_replicate, List.length_replicate, List.length_replicate, hhw_eq,
      unary_tail_length, List.length_cons, Nat.one_mul, Nat.mul_assoc, ← Nat.mul_pow]
  by_cases hsat : satWordBin xs = true
  · rw [hsat]
    obtain ⟨β, hβ⟩ := hsat_iff.mp hsat
    obtain ⟨pf, hpf_len, hpf_acc⟩ := hsat_pf ⟨β, hβ⟩
    obtain ⟨pf_out, hpf_out_acc, hpf_out_ev⟩ := hauto (gkmpReductionW Cw xs) pf hpf_acc
    have hP_gk : 1 ≤ P ^ D_gk := Nat.pow_pos hP1
    have hP_T : P ^ (k * D_gk) ≤ P ^ D_T := Nat.pow_le_pow_right hP1 (Nat.mul_le_mul_right _ (Nat.le_succ _))
    have hsum_le : (gkmpReductionW Cw xs).length + pf.length + 1 ≤ (2 * C_gk + 1) * P ^ D_gk := by
      rw [Nat.add_mul, Nat.two_mul, Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add (Nat.add_le_add hx_len hpf_len) hP_gk
    have hbud_le : c * ((gkmpReductionW Cw xs).length + pf.length + 1) ^ k ≤ (budW xs).length + 1 := by
      have hp := Nat.pow_le_pow_left hsum_le k
      rw [Nat.mul_pow, ← Nat.pow_mul] at hp
      have hm := Nat.mul_le_mul_left c hp
      have hc1 : c * ((2 * C_gk + 1) ^ k * P ^ (D_gk * k)) ≤ C_tot * P ^ D_T := by
        rw [Nat.mul_comm D_gk k, ← Nat.mul_assoc]; exact Nat.mul_le_mul (Nat.le_succ _) hP_T
      rw [hbud_len]; omega
    have hev : evalTransducer prog (gkmpReductionW Cw xs) ((budW xs).length + 1) = some pf_out := by
      rw [evalTransducer_spec] at hpf_out_ev ⊢
      obtain ⟨t, ht, fin, hex, ho⟩ := hpf_out_ev
      exact ⟨t, Nat.le_trans ht hbud_le, fin, hex, ho⟩
    dsimp only [D_cp, pfRun]; rw [hev, hgk_eq]; dsimp only [Option.getD]
    exact (cpVerifier_accepts_formula_iff (gkmpLiftedRRefCNF F s kL).toFormula pf_out).mp (hgk_eq ▸ hpf_out_acc)
  · have hnsat : satWordBin xs = false := Bool.eq_false_iff.mpr hsat
    rw [hnsat]
    by_contra hD_true
    have hD_t : D_cp xs = true := Bool.eq_true_of_not_eq_false hD_true
    have hunsat0 : ¬ ∃ α : Fin n₀ → Bool, F₀.eval α = true := by
      intro h; rw [hsat₀.mpr h] at hnsat; cases hnsat
    have hchk : checkCPProofWord (encodeFormula (gkmpLiftedRRefCNF F s kL).toFormula) (pfRun xs) = true := by
      simpa [D_cp, hgk_eq] using hD_t
    have hacc : cpVerifier.accepts (gkmpReductionW Cw xs) (pfRun xs) = true := by
      rw [hgk_eq]; exact (cpVerifier_accepts_formula_iff (gkmpLiftedRRefCNF F s kL).toFormula (pfRun xs)).mpr hchk
    have hpf_ub_lb := hunsat_lb hunsat0 hacc
    have hpf_len : (pfRun xs).length ≤ (gkmpReductionW Cw xs).length + ((budW xs).length + 1) + 1 := by
      dsimp only [pfRun]
      cases hev : evalTransducer prog (gkmpReductionW Cw xs) ((budW xs).length + 1) with
      | none => simp
      | some out => exact evalTransducer_output_length_le hev
    have hP_gk_T : P ^ D_gk ≤ P ^ D_T :=
      Nat.pow_le_pow_right hP1 (Nat.le_mul_of_pos_left D_gk (Nat.succ_pos _))
    have hP_T_pos : 1 ≤ P ^ D_T := Nat.pow_pos hP1
    have hpf_poly : (pfRun xs).length ≤ C_fin * P ^ D_T := by
      have hx_T : (gkmpReductionW Cw xs).length ≤ C_gk * P ^ D_T :=
        le_trans hx_len (Nat.mul_le_mul_left _ hP_gk_T)
      rw [hbud_len] at hpf_len
      have htot : (pfRun xs).length ≤ C_gk * P ^ D_T + C_tot * P ^ D_T + 2 * P ^ D_T := by omega
      exact le_trans htot (by dsimp only [C_fin]; rw [← Nat.add_mul, ← Nat.add_mul])
    have hkL1 : 1 ≤ kL :=
      Nat.le_trans (by decide : 1 ≤ 10) (Nat.le_mul_of_pos_right 10 (Nat.succ_pos _))
    exact gkmp_unsat_contradiction (pfRun xs).length xs.length w kLog kL d Cw D_T m₀ C_fin B_c
      hd1 hkLog1 hm₀1 hkL1 hCw_succ rfl rfl rfl hkLog_pow hm₀_pow hpf_poly hpf_ub_lb

/-- **GKMP (`STOC 2020`) `NP`-Hardness of Automating Cutting Planes
(`automating_cp_is_np_hard`):** if `cpVerifier` is `Automatable`, then `P = NP`
(`SATCertificate.InP SATCertificate.satWord`), proved via `gkmpReductionW`,
`gkmpLiftedRRef_sat_cpVerifier_bound`, `gkmpLiftedRRef_unsat_cpVerifier_exp_lb`,
and `BinarySATCodecBridge.inP_satWordBin_iff_inP_satWord`. -/
theorem automating_cp_is_np_hard (hAuto : Automatable cpVerifier) :
    SATCertificate.InP SATCertificate.satWord :=
  inP_satWordBin_iff_inP_satWord.mp (automating_cp_implies_satWordBin_inP hAuto)

/-- **Unified Proof-Automatability & Separation Atlas (`cp_and_resolution_automatability_atlas`):**
combines GKMP (`STOC 2020`) `NP`-hardness of automating Cutting Planes (`automating_cp_is_np_hard`),
unconditional explicit exponential-vs-polynomial Cutting Planes separation
(`cp_explicit_exp_poly_separation`), Atserias–Müller (`FOCS 2019`) `NP`-hardness of automating
general DAG Resolution (`automating_resolution_is_np_hard`), and Pudlák / Krajíček–Pudlák /
Extended Frege automatability barriers (`proof_automatability_barriers_synthesis`). -/
theorem cp_and_resolution_automatability_atlas :
    (Automatable cpVerifier → SATCertificate.InP SATCertificate.satWord) ∧
    (∃ C : Nat, ∀ m : Nat,
      let d := m + 1
      let w := 1200 * d + 301
      let n := 2 * w + 30
      let s := 6 * n * w
      let k := 10 * (Nat.log2 (s * rrefBlockLen n 2 s + 16) + 20)
      let F_sat : CNF n := [[⟨⟨0, Nat.zero_lt_succ _⟩, true⟩], [⟨⟨0, Nat.zero_lt_succ _⟩, true⟩]]
      let F_unsat : CNF n := [[⟨⟨0, Nat.zero_lt_succ _⟩, true⟩], [⟨⟨0, Nat.zero_lt_succ _⟩, false⟩]]
      liftVarCount s (rrefBlockLen n 2 s) k ≤ C * (m + 1) ^ 50 ∧
      (∃ ρ : CPProof (gkmpLiftedRRefCNF F_sat s k), ρ.size ≤ C * (m + 1) ^ 200) ∧
      (∀ ρ : CPProof (gkmpLiftedRRefCNF F_unsat s k), 2 ^ (m + 1) < ρ.size)) ∧
    (Automatable dagResVerifier → SATCertificate.InP SATCertificate.satWord) ∧
    (∀ V : CookReckhowVerifier, WeaklyAutomatable V ↔ PolyDistinguishesCanonPair V) ∧
    (∀ {V : CookReckhowVerifier}, SimulatesEF V →
      (∀ C : PNP.BoundedDepthFregeAndInterpolation.CryptoCommitmentPair, ∀ {cRef kRef : Nat},
        (∀ n : Nat,
          ∃ π : PNP.ExtendedFregeTFNPWitnessing.EFProof (C.toDisjointPair.splitCNF n).toCNF,
            π.size + (C.toDisjointPair.splitCNF n).toCNF.length ≤ cRef * (n + 1) ^ kRef) →
        ¬WeaklyAutomatable V ∧ ¬Automatable V)) :=
  ⟨automating_cp_is_np_hard,
   cp_explicit_exp_poly_separation,
   proof_automatability_barriers_synthesis.2.2.2.2,
   proof_automatability_barriers_synthesis.1,
   proof_automatability_barriers_synthesis.2.2.1⟩

end CPAutomatabilityHardness

end PNP.CuttingPlanesAutomatabilityHardness
