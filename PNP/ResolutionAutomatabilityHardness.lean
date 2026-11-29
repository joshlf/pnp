import PNP.RRefExponentialLowerBound
import PNP.BinarySATToCanonicalCNF

/-!
# Atserias–Müller (2020) `NP`-Hardness of Automating Resolution (`Automatable DAGRes → P = NP`)

This module completes the Atserias–Müller (2020) `NP`-hardness reduction and unifies our
proof-automatability barriers on top of `PNP.RRefExponentialLowerBound` (`rref_unsat_size_lower_bound`)
and `PNP.BinarySATToCanonicalCNF` (`binWordToCNFW`, `core_binWordToCNFW`, `binWordToCNFW_spec`):

1. **Polynomial-Time Relativized Reflection Compiler (`rrefCNFW` & `amReductionW`):**
   Constructs the exact `CorePolyTimeFn` encoder `rrefCNFW (nW sW cnfW : BWord) : BWord` producing
   `encodeCNFW (rrefCNF F s)` cleanly across all 24 relativized reflection clause blocks, and proves
   both `rrefCNFW_eq` and `amReductionW` producing canonical `DAGRes` instances `encodeFormula (rrefCNF F s).toFormula`.
2. **Satisfiable Upper Bound (`rref_sat_poly_bound`), `Automatable dagResVerifier → P = NP`,
   & Barrier Synthesis:**
   Proves literal deduplication (`dedupProof`), an explicit polynomial bit-length upper bound for
   `dagResVerifier` refutations of `rrefCNF F s` when `F` is satisfiable, the main theorem
   `automating_resolution_is_np_hard : Automatable dagResVerifier → SATCertificate.InP SATCertificate.satWord`,
   and `proof_automatability_barriers_synthesis`.
-/

set_option maxHeartbeats 800000

namespace PNP.ResolutionAutomatabilityHardness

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
open PNP.DAGResolutionVerifier
open PNP.RRefReflectionCore
open PNP.RRefWidthLowerBound
open PNP.RRefExponentialLowerBound
open PNP.BinarySATToCanonicalCNF
open PNP.HeytingRefutationLattice
  (fstWord sndWord pairWord unpairWord pairWord_length fstWord_pairWord sndWord_pairWord
    fstWord_length_le sndWord_length_le unpairWord_pairWord)

/-! ## Section 1: Context Packing, Variable Offsets, and Clause Relativization -/

section RRefWordCompiler

private def rctxN (rctx : BWord) : BWord := fstWord (fstWord rctx)
private def rctxM (rctx : BWord) : BWord := fstWord (sndWord (fstWord rctx))
private def rctxS (rctx : BWord) : BWord := fstWord (sndWord (sndWord (fstWord rctx)))
private def rctxCNF (rctx : BWord) : BWord := sndWord (sndWord (sndWord (fstWord rctx)))
private def rctxOffV (rctx : BWord) : BWord := fstWord (sndWord rctx)
private def rctxOffI (rctx : BWord) : BWord := fstWord (sndWord (sndWord rctx))
private def rctxOffL (rctx : BWord) : BWord := fstWord (sndWord (sndWord (sndWord rctx)))
private def rctxOffR (rctx : BWord) : BWord := fstWord (sndWord (sndWord (sndWord (sndWord rctx))))
private def rctxOffP (rctx : BWord) : BWord := sndWord (sndWord (sndWord (sndWord (sndWord rctx))))
private def rctxSN (rctx : BWord) : BWord := unaryMulW (rctxS rctx) (rctxN rctx)

private def mkRRefCtx (nW sW cnfW : BWord) : BWord :=
  let mW := pairListLenW cnfW
  let sn := unaryMulW sW nW
  let offV := unaryAddW sn sn
  let offI := unaryAddW offV (unaryMulW sW (true :: nW))
  let offL := unaryAddW offI (unaryMulW sW (true :: mW))
  let offR := unaryAddW offL (unaryMulW sW (true :: sW))
  let offP := unaryAddW offR (unaryMulW sW (true :: sW))
  pairWord (pairWord nW (pairWord mW (pairWord sW cnfW)))
    (pairWord offV (pairWord offI (pairWord offL (pairWord offR offP))))

private theorem core_mkRRefCtx {fn fs fc : BWord → BWord}
    (hfn : CorePolyTimeFn fn) (hfs : CorePolyTimeFn fs) (hfc : CorePolyTimeFn fc) :
    CorePolyTimeFn (fun x => mkRRefCtx (fn x) (fs x) (fc x)) := by
  have hm := core_pairListLenW_of hfc
  have hsn := core_unaryMul_of hfs hfn
  have hoV := core_unaryAdd_of hsn hsn
  have hoI := core_unaryAdd_of hoV (core_unaryMul_of hfs (core_consBit_of hfn true))
  have hoL := core_unaryAdd_of hoI (core_unaryMul_of hfs (core_consBit_of hm true))
  have hoR := core_unaryAdd_of hoL (core_unaryMul_of hfs (core_consBit_of hfs true))
  have hoP := core_unaryAdd_of hoR (core_unaryMul_of hfs (core_consBit_of hfs true))
  exact core_pair (core_pair hfn (core_pair hm (core_pair hfs hfc)))
    (core_pair hoV (core_pair hoI (core_pair hoL (core_pair hoR hoP))))

private theorem mkRRefCtx_eq {n s : Nat} (F : CNF n) :
    let m := F.length
    let rctx := mkRRefCtx (unary n) (unary s) (encodeCNFW F)
    rctxN rctx = unary n ∧ rctxM rctx = unary m ∧ rctxS rctx = unary s ∧
    rctxCNF rctx = encodeCNFW F ∧
    rctxSN rctx = unary (s * n) ∧
    rctxOffV rctx = unary (2 * (s * n)) ∧
    rctxOffI rctx = unary (2 * (s * n) + s * (n + 1)) ∧
    rctxOffL rctx = unary (2 * (s * n) + s * (n + 1) + s * (m + 1)) ∧
    rctxOffR rctx = unary (2 * (s * n) + s * (n + 1) + s * (m + 1) + s * (s + 1)) ∧
    rctxOffP rctx = unary (refVarCount n m s) := by
  dsimp only [mkRRefCtx, rctxN, rctxM, rctxS, rctxCNF, rctxOffV, rctxOffI, rctxOffL, rctxOffR,
    rctxOffP, rctxSN, encodeCNFW]
  rw [pairListLenW_encode, List.length_map]
  have hn1 : true :: unary n = unary (n + 1) := by simp [unary, List.replicate_succ]
  have hm1 : true :: unary F.length = unary (F.length + 1) := by simp [unary, List.replicate_succ]
  have hs1 : true :: unary s = unary (s + 1) := by simp [unary, List.replicate_succ]
  rw [hn1, hm1, hs1]
  dsimp only [refVarCount]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [unaryMulW_eq, unaryAddW_eq, fstWord_pairWord, sndWord_pairWord] <;>
    first | rfl | (congr 1; ring)

private def varGridW (off stride uW iW : BWord) : BWord :=
  unaryAddW off (unaryAddW (unaryMulW uW stride) iW)

private theorem varGridW_eq (off stride u i : Nat) :
    varGridW (unary off) (unary stride) (unary u) (unary i) = unary (off + (u * stride + i)) := by
  simp [varGridW]

private theorem core_varGridW_of {fo fs fu fi : BWord → BWord}
    (ho : CorePolyTimeFn fo) (hs : CorePolyTimeFn fs)
    (hu : CorePolyTimeFn fu) (hi : CorePolyTimeFn fi) :
    CorePolyTimeFn (fun x => varGridW (fo x) (fs x) (fu x) (fi x)) :=
  core_unaryAdd_of ho (core_unaryAdd_of (core_unaryMul_of hu hs) hi)

private theorem varGridW_length_le (off stride u i : BWord) :
    (varGridW off stride u i).length ≤ off.length + u.length * stride.length + i.length := by
  dsimp only [varGridW, unaryAddW, unaryMulW]
  simp only [List.length_append, List.length_replicate, List.length_tail, List.length_cons,
    List.length_nil, Nat.mul_one]
  have h1 : (u.length - 1) * (stride.length - 1) ≤ u.length * stride.length :=
    Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
  omega

private def varDW (rctx uW iW : BWord) (b : Bool) : BWord :=
  unaryAddW (if b then rctxSN rctx else [false])
    (unaryAddW (unaryMulW uW (rctxN rctx)) iW)

private theorem core_varDW_of {fr fu fi : BWord → BWord}
    (hr : CorePolyTimeFn fr) (hu : CorePolyTimeFn fu) (hi : CorePolyTimeFn fi) (b : Bool) :
    CorePolyTimeFn (fun x => varDW (fr x) (fu x) (fi x) b) := by
  have hsn : CorePolyTimeFn (fun x => rctxSN (fr x)) :=
    core_unaryMul_of (core_fst_of (core_snd_of (core_snd_of (core_fst_of hr))))
      (core_fst_of (core_fst_of hr))
  have hb : CorePolyTimeFn (fun x => if b then rctxSN (fr x) else [false]) := by
    cases b
    · simpa using core_const [false]
    · simpa using hsn
  exact core_unaryAdd_of hb
    (core_unaryAdd_of (core_unaryMul_of hu (core_fst_of (core_fst_of hr))) hi)

private theorem varDW_length_le (rctx u i : BWord) (b : Bool) :
    (varDW rctx u i b).length ≤ rctx.length * rctx.length + u.length * rctx.length + i.length + 2 := by
  dsimp only [varDW, unaryAddW, unaryMulW, rctxSN, rctxS, rctxN]
  have hs := fstWord_length_le (sndWord (sndWord (fstWord rctx)))
  have hs1 : (sndWord (sndWord (fstWord rctx))).length ≤ rctx.length :=
    le_trans (sndWord_length_le _) (le_trans (sndWord_length_le _) (fstWord_length_le _))
  have hn : (fstWord (fstWord rctx)).length ≤ rctx.length :=
    le_trans (fstWord_length_le _) (fstWord_length_le _)
  have hm1 : ((fstWord (sndWord (sndWord (fstWord rctx)))).length - 1) *
      ((fstWord (fstWord rctx)).length - 1) ≤ rctx.length * rctx.length :=
    Nat.mul_le_mul (by omega) (by omega)
  have hm2 : (u.length - 1) * ((fstWord (fstWord rctx)).length - 1) ≤ u.length * rctx.length :=
    Nat.mul_le_mul (Nat.sub_le _ _) (by omega)
  cases b <;> simp only [List.length_append, List.length_replicate, List.length_tail,
    List.length_singleton, Nat.mul_one, Bool.false_eq_true, ↓reduceIte] <;> omega

private def varVW (rctx uW iW : BWord) : BWord :=
  varGridW (rctxOffV rctx) (true :: rctxN rctx) uW iW

private def varIW (rctx uW jW : BWord) : BWord :=
  varGridW (rctxOffI rctx) (true :: rctxM rctx) uW jW

private def varLW (rctx uW vW : BWord) : BWord :=
  varGridW (rctxOffL rctx) (true :: rctxS rctx) uW vW

private def varRW (rctx uW vW : BWord) : BWord :=
  varGridW (rctxOffR rctx) (true :: rctxS rctx) uW vW

private def varPW (rctx uW : BWord) : BWord :=
  unaryAddW (rctxOffP rctx) uW

private def litW (b : Bool) (vW : BWord) : BWord :=
  pairWord [b] vW

private theorem litW_length (b : Bool) (vW : BWord) :
    (litW b vW).length = vW.length + 3 := by
  dsimp only [litW]
  rw [pairWord_length, List.length_singleton]
  omega

private def rel1W (rctx uW clsW : BWord) : BWord :=
  pairWord (litW false (varPW rctx uW)) clsW

private def rel2W (rctx uW vW clsW : BWord) : BWord :=
  if uW == vW then rel1W rctx uW clsW
  else pairWord (litW false (varPW rctx uW)) (rel1W rctx vW clsW)

private theorem varPW_length_le (rctx u : BWord) :
    (varPW rctx u).length ≤ rctx.length + u.length := by
  dsimp only [varPW, unaryAddW, rctxOffP]
  have ho : (sndWord (sndWord (sndWord (sndWord (sndWord rctx))))).length ≤ rctx.length :=
    le_trans (sndWord_length_le _) (le_trans (sndWord_length_le _) (le_trans (sndWord_length_le _)
      (le_trans (sndWord_length_le _) (sndWord_length_le _))))
  simp only [List.length_append, List.length_replicate, List.length_tail, Nat.mul_one]
  omega

private theorem rel1W_length_le (rctx u cls : BWord) :
    (rel1W rctx u cls).length ≤ 2 * rctx.length + 2 * u.length + cls.length + 7 := by
  dsimp only [rel1W, litW]
  rw [pairWord_length, pairWord_length]
  have hp := varPW_length_le rctx u
  simp only [List.length_singleton]
  omega

private theorem rel2W_length_le (rctx u v cls : BWord) :
    (rel2W rctx u v cls).length ≤
      6 * rctx.length + 4 * u.length + 2 * v.length + cls.length + 21 := by
  dsimp only [rel2W]
  split_ifs
  · have h1 := rel1W_length_le rctx u cls; omega
  · rw [pairWord_length]
    dsimp only [litW]
    rw [pairWord_length]
    have hpu := varPW_length_le rctx u
    have h1 := rel1W_length_le rctx v cls
    simp only [List.length_singleton]
    omega

private theorem core_rctxN {fr : BWord → BWord} (hr : CorePolyTimeFn fr) :
    CorePolyTimeFn (fun x => rctxN (fr x)) := core_fst_of (core_fst_of hr)
private theorem core_rctxM {fr : BWord → BWord} (hr : CorePolyTimeFn fr) :
    CorePolyTimeFn (fun x => rctxM (fr x)) := core_fst_of (core_snd_of (core_fst_of hr))
private theorem core_rctxS {fr : BWord → BWord} (hr : CorePolyTimeFn fr) :
    CorePolyTimeFn (fun x => rctxS (fr x)) :=
  core_fst_of (core_snd_of (core_snd_of (core_fst_of hr)))
private theorem core_rctxCNF {fr : BWord → BWord} (hr : CorePolyTimeFn fr) :
    CorePolyTimeFn (fun x => rctxCNF (fr x)) :=
  core_snd_of (core_snd_of (core_snd_of (core_fst_of hr)))
private theorem core_rctxOffV {fr : BWord → BWord} (hr : CorePolyTimeFn fr) :
    CorePolyTimeFn (fun x => rctxOffV (fr x)) := core_fst_of (core_snd_of hr)
private theorem core_rctxOffI {fr : BWord → BWord} (hr : CorePolyTimeFn fr) :
    CorePolyTimeFn (fun x => rctxOffI (fr x)) := core_fst_of (core_snd_of (core_snd_of hr))
private theorem core_rctxOffL {fr : BWord → BWord} (hr : CorePolyTimeFn fr) :
    CorePolyTimeFn (fun x => rctxOffL (fr x)) :=
  core_fst_of (core_snd_of (core_snd_of (core_snd_of hr)))
private theorem core_rctxOffR {fr : BWord → BWord} (hr : CorePolyTimeFn fr) :
    CorePolyTimeFn (fun x => rctxOffR (fr x)) :=
  core_fst_of (core_snd_of (core_snd_of (core_snd_of (core_snd_of hr))))
private theorem core_rctxOffP {fr : BWord → BWord} (hr : CorePolyTimeFn fr) :
    CorePolyTimeFn (fun x => rctxOffP (fr x)) :=
  core_snd_of (core_snd_of (core_snd_of (core_snd_of (core_snd_of hr))))

private theorem core_varVW_of {fr fu fi : BWord → BWord}
    (hr : CorePolyTimeFn fr) (hu : CorePolyTimeFn fu) (hi : CorePolyTimeFn fi) :
    CorePolyTimeFn (fun x => varVW (fr x) (fu x) (fi x)) :=
  core_varGridW_of (core_rctxOffV hr) (core_consBit_of (core_rctxN hr) true) hu hi

private theorem core_varIW_of {fr fu fj : BWord → BWord}
    (hr : CorePolyTimeFn fr) (hu : CorePolyTimeFn fu) (hj : CorePolyTimeFn fj) :
    CorePolyTimeFn (fun x => varIW (fr x) (fu x) (fj x)) :=
  core_varGridW_of (core_rctxOffI hr) (core_consBit_of (core_rctxM hr) true) hu hj

private theorem core_varLW_of {fr fu fv : BWord → BWord}
    (hr : CorePolyTimeFn fr) (hu : CorePolyTimeFn fu) (hv : CorePolyTimeFn fv) :
    CorePolyTimeFn (fun x => varLW (fr x) (fu x) (fv x)) :=
  core_varGridW_of (core_rctxOffL hr) (core_consBit_of (core_rctxS hr) true) hu hv

private theorem core_varRW_of {fr fu fv : BWord → BWord}
    (hr : CorePolyTimeFn fr) (hu : CorePolyTimeFn fu) (hv : CorePolyTimeFn fv) :
    CorePolyTimeFn (fun x => varRW (fr x) (fu x) (fv x)) :=
  core_varGridW_of (core_rctxOffR hr) (core_consBit_of (core_rctxS hr) true) hu hv

private theorem core_varPW_of {fr fu : BWord → BWord}
    (hr : CorePolyTimeFn fr) (hu : CorePolyTimeFn fu) :
    CorePolyTimeFn (fun x => varPW (fr x) (fu x)) :=
  core_unaryAdd_of (core_rctxOffP hr) hu

private theorem core_rel1W_of {fr fu fc : BWord → BWord}
    (hr : CorePolyTimeFn fr) (hu : CorePolyTimeFn fu) (hc : CorePolyTimeFn fc) :
    CorePolyTimeFn (fun x => rel1W (fr x) (fu x) (fc x)) :=
  core_pair (core_pair (core_const [false]) (core_varPW_of hr hu)) hc

private theorem core_rel2W_of {fr fu fv fc : BWord → BWord}
    (hr : CorePolyTimeFn fr) (hu : CorePolyTimeFn fu)
    (hv : CorePolyTimeFn fv) (hc : CorePolyTimeFn fc) :
    CorePolyTimeFn (fun x => rel2W (fr x) (fu x) (fv x) (fc x)) := by
  refine (core_ite (core_eq hu hv) (core_rel1W_of hr hu hc)
    (core_pair (core_pair (core_const [false]) (core_varPW_of hr hu))
      (core_rel1W_of hr hv hc))).of_eq fun x => ?_
  dsimp only [rel2W, litW]
  simp only [head?_singleton_eq]

private def slotOff (k : Fin 4) (rctx : BWord) : BWord :=
  match k.val with
  | 0 => rctxOffV rctx
  | 1 => rctxOffI rctx
  | 2 => rctxOffL rctx
  | _ => rctxOffR rctx

private def slotCnt (k : Fin 4) (rctx : BWord) : BWord :=
  match k.val with
  | 0 => true :: rctxN rctx
  | 1 => true :: rctxM rctx
  | _ => true :: rctxS rctx

private def slotVar (k : Fin 4) (rctx uW iW : BWord) : BWord :=
  varGridW (slotOff k rctx) (slotCnt k rctx) uW iW

private theorem core_slotOff (k : Fin 4) {fr : BWord → BWord} (hr : CorePolyTimeFn fr) :
    CorePolyTimeFn (fun x => slotOff k (fr x)) := by
  rcases k with ⟨kv, hkv⟩
  rcases kv with _ | _ | _ | _ | _
  · exact core_rctxOffV hr
  · exact core_rctxOffI hr
  · exact core_rctxOffL hr
  · exact core_rctxOffR hr
  · omega

private theorem core_slotCnt (k : Fin 4) {fr : BWord → BWord} (hr : CorePolyTimeFn fr) :
    CorePolyTimeFn (fun x => slotCnt k (fr x)) := by
  rcases k with ⟨kv, hkv⟩
  rcases kv with _ | _ | _ | _ | _
  · exact core_consBit_of (core_rctxN hr) true
  · exact core_consBit_of (core_rctxM hr) true
  · exact core_consBit_of (core_rctxS hr) true
  · exact core_consBit_of (core_rctxS hr) true
  · omega

private theorem core_slotVar (k : Fin 4) {fr fu fi : BWord → BWord}
    (hr : CorePolyTimeFn fr) (hu : CorePolyTimeFn fu) (hi : CorePolyTimeFn fi) :
    CorePolyTimeFn (fun x => slotVar k (fr x) (fu x) (fi x)) :=
  core_varGridW_of (core_slotOff k hr) (core_slotCnt k hr) hu hi

private theorem slotOff_length_le (k : Fin 4) (rctx : BWord) :
    (slotOff k rctx).length ≤ rctx.length := by
  have hs := sndWord_length_le rctx
  have hss := le_trans (sndWord_length_le _) hs
  have hsss := le_trans (sndWord_length_le _) hss
  have hssss := le_trans (sndWord_length_le _) hsss
  rcases k with ⟨kv, hkv⟩
  rcases kv with _ | _ | _ | _ | _
  · exact le_trans (fstWord_length_le _) hs
  · exact le_trans (fstWord_length_le _) hss
  · exact le_trans (fstWord_length_le _) hsss
  · exact le_trans (fstWord_length_le _) hssss
  · omega

private theorem slotCnt_length_le (k : Fin 4) (rctx : BWord) :
    (slotCnt k rctx).length ≤ rctx.length + 1 := by
  have hf := fstWord_length_le rctx
  have hfs := sndWord_length_le (fstWord rctx)
  have hfss := sndWord_length_le (sndWord (fstWord rctx))
  rcases k with ⟨kv, hkv⟩
  rcases kv with _ | _ | _ | _ | _
  · dsimp only [slotCnt, rctxN]; simp only [List.length_cons]
    have := fstWord_length_le (fstWord rctx); omega
  · dsimp only [slotCnt, rctxM]; simp only [List.length_cons]
    have := fstWord_length_le (sndWord (fstWord rctx)); omega
  · dsimp only [slotCnt, rctxS]; simp only [List.length_cons]
    have := fstWord_length_le (sndWord (sndWord (fstWord rctx))); omega
  · dsimp only [slotCnt, rctxS]; simp only [List.length_cons]
    have := fstWord_length_le (sndWord (sndWord (fstWord rctx))); omega
  · omega

private theorem slotVar_length_le (k : Fin 4) (rctx u i : BWord) :
    (slotVar k rctx u i).length ≤ rctx.length + u.length * (rctx.length + 1) + i.length := by
  have h0 : (slotVar k rctx u i).length ≤
      (slotOff k rctx).length + u.length * (slotCnt k rctx).length + i.length :=
    varGridW_length_le _ _ _ _
  have ho := slotOff_length_le k rctx
  have hc := slotCnt_length_le k rctx
  have hm : u.length * (slotCnt k rctx).length ≤ u.length * (rctx.length + 1) :=
    Nat.mul_le_mul_left _ hc
  omega

private theorem pairListMapW_length_le_const (f : BWord → BWord → BWord) (xsW u : BWord)
    (A K : Nat) (hlen : ∀ item, (f item u).length ≤ A * item.length + K) :
    (pairListMapW f xsW u).length ≤ (2 * A + 2 * K + 1) * xsW.length := by
  have h0 := pairListMapW_length_le f xsW u A K 0 (fun it => by
    simpa only [Nat.pow_zero, Nat.mul_one] using hlen it)
  simpa only [Nat.pow_zero, Nat.mul_one] using h0

private theorem pairListFlatMapW_length_le_const (g : BWord → BWord → BWord) (xsW u : BWord)
    (A K : Nat) (hlen : ∀ item, (g item u).length ≤ A * item.length + K) :
    (pairListFlatMapW g xsW u).length ≤ (A + K) * xsW.length := by
  have h0 := pairListPolyFlatMapW_length_le g xsW u A K 0 (fun it => by
    simpa only [Nat.pow_zero, Nat.mul_one] using hlen it)
  simpa only [Nat.pow_zero, Nat.mul_one] using h0

private theorem core_list2 : CorePolyTimeFn (fun p => pairWord (fstWord p) (pairWord (sndWord p) [])) :=
  core_pair core_fst (core_pair core_snd (core_const []))

private theorem list2_length (a b : BWord) :
    (pairWord a (pairWord b [])).length = 2 * a.length + 2 * b.length + 2 := by
  rw [pairWord_length, pairWord_length, List.length_nil]
  omega

private def rrefExistRowW (k : Fin 4) (uW rctx : BWord) : BWord :=
  rel1W rctx uW
    (pairListMapW (fun i q => litW true (slotVar k (fstWord q) (sndWord q) i))
      (natRangeW (slotCnt k rctx)) (pairWord rctx uW))

private def rrefExistBlockW (k : Fin 4) (rctx : BWord) : BWord :=
  pairListMapW (rrefExistRowW k) (natRangeW (rctxS rctx)) rctx

private theorem core_rrefExistBlockW (k : Fin 4) : CorePolyTimeFn (rrefExistBlockW k) := by
  let litStep : BWord → BWord → BWord := fun i q => litW true (slotVar k (fstWord q) (sndWord q) i)
  have hlit : CorePolyTimeFn (fun p => litStep (fstWord p) (sndWord p)) :=
    core_pair (core_const [true])
      (core_slotVar k (core_fst_of core_snd) (core_snd_of core_snd) core_fst)
  have hcnt : CorePolyTimeFn (fun rctx => natRangeW (slotCnt k rctx)) :=
    core_natRangeW_of (core_slotCnt k core_id)
  obtain ⟨Cr, Dr, hCr⟩ := core_out_len_bound hcnt
  have hrow : CorePolyTimeFn (fun p => rrefExistRowW k (fstWord p) (sndWord p)) := by
    have hmap := core_pairListPolyMapW_of (f := litStep)
      (core_comp hcnt core_snd) (core_pair core_snd core_fst) hlit 1 2 6
      (fun q i => by
        dsimp only [litStep, litW]
        rw [pairWord_length, List.length_singleton, fstWord_pairWord, sndWord_pairWord]
        simp only [Nat.one_mul]
        have hsv := slotVar_length_le k (sndWord q) (fstWord q) i
        have h1 : (sndWord q).length ≤ q.length := sndWord_length_le q
        have h2 : (fstWord q).length ≤ q.length := fstWord_length_le q
        have h1q : 1 ≤ (q.length + 1) ^ 2 := Nat.pow_pos (Nat.succ_pos _)
        have hsq : (fstWord q).length * ((sndWord q).length + 1) ≤ (q.length + 1) ^ 2 := by
          rw [Nat.pow_two]; exact Nat.mul_le_mul (by omega) (Nat.succ_le_succ h1)
        have hq_sq : q.length ≤ (q.length + 1) ^ 2 := by rw [Nat.pow_two]; nlinarith
        have hm : i.length ≤ (q.length + 1) ^ 2 * i.length := Nat.le_mul_of_pos_left _ h1q
        omega)
    exact core_rel1W_of core_snd core_fst hmap
  refine core_pairListPolyMapW_of (core_natRangeW_of (core_rctxS core_id)) core_id hrow
    (2 * Cr + 4) (Dr + 1) (9 * Cr + 16) (fun rctx u => by
      dsimp only [rrefExistRowW]
      have hrel := rel1W_length_le rctx u
        (pairListMapW (fun i q => litW true (slotVar k (fstWord q) (sndWord q) i))
          (natRangeW (slotCnt k rctx)) (pairWord rctx u))
      have hmap := pairListMapW_length_le_const litStep (natRangeW (slotCnt k rctx)) (pairWord rctx u)
        1 (rctx.length + u.length * (rctx.length + 1) + 3) (fun i => by
          dsimp only [litStep]
          rw [litW_length, fstWord_pairWord, sndWord_pairWord, Nat.one_mul]
          have := slotVar_length_le k rctx u i
          omega)
      dsimp only [litStep] at hmap
      have hcr : (natRangeW (slotCnt k rctx)).length ≤ Cr * (rctx.length + 1) ^ Dr := hCr rctx
      have h1 : 1 ≤ (rctx.length + 1) ^ Dr := Nat.pow_pos (Nat.succ_pos _)
      have hm1 : 2 * (rctx.length + 1) * u.length + (2 * rctx.length + 9) ≤
          2 * (rctx.length + 1) * u.length + 9 * (rctx.length + 1) := by omega
      have hmul1 : (2 * (rctx.length + 1) * u.length + 9 * (rctx.length + 1)) *
          (natRangeW (slotCnt k rctx)).length ≤
          (2 * (rctx.length + 1) * u.length + 9 * (rctx.length + 1)) *
            (Cr * (rctx.length + 1) ^ Dr) := Nat.mul_le_mul_left _ hcr
      have hm2 : (pairListMapW (fun i q => litW true (slotVar k (fstWord q) (sndWord q) i))
          (natRangeW (slotCnt k rctx)) (pairWord rctx u)).length ≤
          (2 * (rctx.length + 1) * u.length + 9 * (rctx.length + 1)) *
            (Cr * (rctx.length + 1) ^ Dr) := by
        calc _ ≤ (2 + 2 * (rctx.length + u.length * (rctx.length + 1) + 3) + 1) *
              (natRangeW (slotCnt k rctx)).length := hmap
          _ = (2 * (rctx.length + 1) * u.length + (2 * rctx.length + 9)) *
              (natRangeW (slotCnt k rctx)).length := by ring_nf
          _ ≤ (2 * (rctx.length + 1) * u.length + 9 * (rctx.length + 1)) *
              (natRangeW (slotCnt k rctx)).length := Nat.mul_le_mul_right _ hm1
          _ ≤ _ := hmul1
      have hmul : (2 * (rctx.length + 1) * u.length + 9 * (rctx.length + 1)) *
          (Cr * (rctx.length + 1) ^ Dr) =
          2 * Cr * (rctx.length + 1) ^ (Dr + 1) * u.length +
            9 * Cr * (rctx.length + 1) ^ (Dr + 1) := by
        rw [Nat.pow_succ]; ring
      rw [hmul] at hm2
      have h1d : 1 ≤ (rctx.length + 1) ^ (Dr + 1) := Nat.pow_pos (Nat.succ_pos _)
      have hpow : rctx.length + 1 ≤ (rctx.length + 1) ^ (Dr + 1) := by
        calc rctx.length + 1 = (rctx.length + 1) ^ 1 := (Nat.pow_one _).symm
          _ ≤ (rctx.length + 1) ^ (Dr + 1) := Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
      have h2u : 2 * u.length ≤ 4 * (rctx.length + 1) ^ (Dr + 1) * u.length := by
        have h4 : 2 ≤ 4 * (rctx.length + 1) ^ (Dr + 1) := by omega
        exact Nat.mul_le_mul_right u.length h4
      have h2r : 2 * rctx.length + 7 ≤ 16 * (rctx.length + 1) ^ (Dr + 1) := by omega
      have hexp : (2 * Cr + 4) * (rctx.length + 1) ^ (Dr + 1) * u.length +
          (9 * Cr + 16) * (rctx.length + 1) ^ (Dr + 1) =
          2 * Cr * (rctx.length + 1) ^ (Dr + 1) * u.length +
            4 * (rctx.length + 1) ^ (Dr + 1) * u.length +
            9 * Cr * (rctx.length + 1) ^ (Dr + 1) + 16 * (rctx.length + 1) ^ (Dr + 1) := by ring
      rw [hexp]
      omega)

private def rrefUniquePairW (k : Fin 4) (p q : BWord) : BWord :=
  let rctx := fstWord q
  let uW := sndWord q
  if fstWord p == sndWord p then []
  else pairWord (rel1W rctx uW
    (pairWord (litW false (slotVar k rctx uW (fstWord p)))
      (pairWord (litW false (slotVar k rctx uW (sndWord p))) []))) []

private def rrefUniqueRowW (k : Fin 4) (uW rctx : BWord) : BWord :=
  pairListFlatMapW (rrefUniquePairW k) (mkPairsW (slotCnt k rctx) (slotCnt k rctx)) (pairWord rctx uW)

private def rrefUniqueBlockW (k : Fin 4) (rctx : BWord) : BWord :=
  pairListFlatMapW (rrefUniqueRowW k) (natRangeW (rctxS rctx)) rctx

private theorem core_rrefUniqueBlockW (k : Fin 4) : CorePolyTimeFn (rrefUniqueBlockW k) := by
  let qr := core_fst_of core_snd
  let qu := core_snd_of core_snd
  let pf := core_fst_of core_fst
  let ps := core_snd_of core_fst
  let cl := core_pair
    (core_pair (core_const [false]) (core_slotVar k qr qu pf))
    (core_pair (core_pair (core_const [false]) (core_slotVar k qr qu ps)) (core_const []))
  have hp : CorePolyTimeFn (fun z => rrefUniquePairW k (fstWord z) (sndWord z)) := by
    refine (core_ite (core_eq pf ps) (core_const [])
      (core_pair (core_rel1W_of qr qu cl) (core_const []))).of_eq fun z => ?_
    dsimp only [rrefUniquePairW, litW]
    simp only [head?_singleton_eq]
  have hmk : CorePolyTimeFn (fun rctx => mkPairsW (slotCnt k rctx) (slotCnt k rctx)) :=
    core_mkPairsW_of (core_slotCnt k core_id) (core_slotCnt k core_id)
  obtain ⟨Cm, Dm, hCm⟩ := core_out_len_bound hmk
  have hrow : CorePolyTimeFn (fun p => rrefUniqueRowW k (fstWord p) (sndWord p)) := by
    refine core_pairListPolyFlatMapW_of (g := rrefUniquePairW k)
      (core_mkPairsW_of (core_slotCnt k core_snd) (core_slotCnt k core_snd))
      (core_pair core_snd core_fst)
      hp 10 2 80 (fun q p => by
        dsimp only [rrefUniquePairW]
        rw [fstWord_pairWord, sndWord_pairWord]
        split_ifs
        · simp
        · rw [pairWord_length, List.length_nil]
          have hrel := rel1W_length_le (sndWord q) (fstWord q)
            (pairWord (litW false (slotVar k (sndWord q) (fstWord q) (fstWord p)))
              (pairWord (litW false (slotVar k (sndWord q) (fstWord q) (sndWord p))) []))
          rw [pairWord_length, pairWord_length, List.length_nil, litW_length, litW_length] at hrel
          have hsv1 := slotVar_length_le k (sndWord q) (fstWord q) (fstWord p)
          have hsv2 := slotVar_length_le k (sndWord q) (fstWord q) (sndWord p)
          have hp1 := fstWord_length_le p
          have hp2 := sndWord_length_le p
          have hq1 := sndWord_length_le q
          have hq2 := fstWord_length_le q
          have h1q : 1 ≤ (q.length + 1) ^ 2 := Nat.pow_pos (Nat.succ_pos _)
          have hsq : (fstWord q).length * ((sndWord q).length + 1) ≤ (q.length + 1) ^ 2 := by
            rw [Nat.pow_two]; exact Nat.mul_le_mul (le_trans hq2 (Nat.le_succ _)) (Nat.succ_le_succ hq1)
          have hq_sq : q.length ≤ (q.length + 1) ^ 2 := by rw [Nat.pow_two]; nlinarith
          have hmul : p.length ≤ (q.length + 1) ^ 2 * p.length := Nat.le_mul_of_pos_left _ h1q
          have h10 : 10 * p.length ≤ 10 * (q.length + 1) ^ 2 * p.length := by
            calc 10 * p.length ≤ 10 * ((q.length + 1) ^ 2 * p.length) := Nat.mul_le_mul_left 10 hmul
              _ = 10 * (q.length + 1) ^ 2 * p.length := (Nat.mul_assoc 10 _ _).symm
          omega)
  refine core_pairListPolyFlatMapW_of (core_natRangeW_of (core_rctxS core_id)) core_id hrow
    (16 * Cm) (Dm + 1) (56 * Cm) (fun rctx u => by
      dsimp only [rrefUniqueRowW]
      have hfm := pairListFlatMapW_length_le_const (rrefUniquePairW k)
        (mkPairsW (slotCnt k rctx) (slotCnt k rctx)) (pairWord rctx u)
        10 (16 * rctx.length + 16 * u.length * (rctx.length + 1) + 46) (fun p => by
          dsimp only [rrefUniquePairW]
          rw [fstWord_pairWord, sndWord_pairWord]
          split_ifs
          · simp
          · rw [pairWord_length, List.length_nil]
            have hrel := rel1W_length_le rctx u
              (pairWord (litW false (slotVar k rctx u (fstWord p)))
                (pairWord (litW false (slotVar k rctx u (sndWord p))) []))
            rw [pairWord_length, pairWord_length, List.length_nil, litW_length, litW_length] at hrel
            have hsv1 := slotVar_length_le k rctx u (fstWord p)
            have hsv2 := slotVar_length_le k rctx u (sndWord p)
            have hp1 := fstWord_length_le p
            have hp2 := sndWord_length_le p
            have hu1 : u.length ≤ u.length * (rctx.length + 1) :=
              Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
            have hr1 : rctx.length ≤ rctx.length * (rctx.length + 1) + 1 := by nlinarith
            nlinarith)
      have hmkb := hCm rctx
      have hlin : 10 + (16 * rctx.length + 16 * u.length * (rctx.length + 1) + 46) ≤
          16 * (rctx.length + 1) * u.length + 56 * (rctx.length + 1) := by nlinarith
      calc (pairListFlatMapW (rrefUniquePairW k) _ (pairWord rctx u)).length
          ≤ (10 + (16 * rctx.length + 16 * u.length * (rctx.length + 1) + 46)) *
              (mkPairsW (slotCnt k rctx) (slotCnt k rctx)).length := hfm
        _ ≤ (16 * (rctx.length + 1) * u.length + 56 * (rctx.length + 1)) *
              (Cm * (rctx.length + 1) ^ Dm) := Nat.mul_le_mul hlin hmkb
        _ = 16 * Cm * (rctx.length + 1) ^ (Dm + 1) * u.length +
              56 * Cm * (rctx.length + 1) ^ (Dm + 1) := by rw [Nat.pow_succ]; ring)

private def rrefInitPairRowW (b : Bool) (k1 k2 : Fin 4) (uW rctx : BWord) : BWord :=
  rel1W rctx uW (pairWord (litW b (slotVar k1 rctx uW [false]))
    (pairWord (litW b (slotVar k2 rctx uW [false])) []))

private def rrefInitPairW (b : Bool) (k1 k2 : Fin 4) (rctx : BWord) : BWord :=
  pairListMapW (rrefInitPairRowW b k1 k2) (natRangeW (rctxS rctx)) rctx

private theorem core_rrefInitPairW (b : Bool) (k1 k2 : Fin 4) :
    CorePolyTimeFn (rrefInitPairW b k1 k2) := by
  have hrow : CorePolyTimeFn (fun p => rrefInitPairRowW b k1 k2 (fstWord p) (sndWord p)) :=
    core_rel1W_of core_snd core_fst
      (core_pair (core_pair (core_const [b]) (core_slotVar k1 core_snd core_fst (core_const [false])))
        (core_pair (core_pair (core_const [b]) (core_slotVar k2 core_snd core_fst (core_const [false])))
          (core_const [])))
  refine core_pairListPolyMapW_of (core_natRangeW_of (core_rctxS core_id)) core_id hrow
    14 1 36 (fun rctx u => by
      dsimp only [rrefInitPairRowW]
      have hrel := rel1W_length_le rctx u
        (pairWord (litW b (slotVar k1 rctx u [false]))
          (pairWord (litW b (slotVar k2 rctx u [false])) []))
      rw [pairWord_length, pairWord_length, List.length_nil, litW_length, litW_length] at hrel
      have hs1 := slotVar_length_le k1 rctx u [false]
      have hs2 := slotVar_length_le k2 rctx u [false]
      simp only [List.length_singleton] at hs1 hs2
      rw [Nat.pow_one]
      nlinarith)

private def rrefLeStepW (k : Fin 4) (uv rctx : BWord) : BWord :=
  if unaryLeW (fstWord uv) (sndWord uv) then
    pairWord (rel1W rctx (fstWord uv)
      (pairWord (litW false (slotVar k rctx (fstWord uv) (true :: sndWord uv))) [])) []
  else []

private def rrefLeBlockW (k : Fin 4) (rctx : BWord) : BWord :=
  pairListFlatMapW (rrefLeStepW k) (mkPairsW (rctxS rctx) (rctxS rctx)) rctx

private theorem core_rrefLeBlockW (k : Fin 4) : CorePolyTimeFn (rrefLeBlockW k) := by
  let cl := core_pair
    (core_pair (core_const [false])
      (core_slotVar k core_snd (core_fst_of core_fst) (core_consBit_of (core_snd_of core_fst) true)))
    (core_const [])
  have hstep : CorePolyTimeFn (fun p => rrefLeStepW k (fstWord p) (sndWord p)) := by
    refine (core_ite (core_unaryLeW_of (core_fst_of core_fst) (core_snd_of core_fst))
      (core_pair (core_rel1W_of core_snd (core_fst_of core_fst) cl) (core_const []))
      (core_const [])).of_eq fun p => ?_
    dsimp only [rrefLeStepW, litW]
    simp only [head?_singleton_eq]
  refine core_pairListPolyFlatMapW_of
    (core_mkPairsW_of (core_rctxS core_id) (core_rctxS core_id)) core_id hstep
    16 1 40 (fun rctx uv => by
      dsimp only [rrefLeStepW]
      split_ifs
      · rw [pairWord_length, List.length_nil]
        have hrel := rel1W_length_le rctx (fstWord uv)
          (pairWord (litW false (slotVar k rctx (fstWord uv) (true :: sndWord uv))) [])
        rw [pairWord_length, List.length_nil, litW_length] at hrel
        have hsv := slotVar_length_le k rctx (fstWord uv) (true :: sndWord uv)
        simp only [List.length_cons] at hsv
        have h1 := fstWord_length_le uv
        have h2 := sndWord_length_le uv
        have hm0 : (fstWord uv).length ≤ (rctx.length + 1) * uv.length :=
          le_trans h1 (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
        have hm1 : (fstWord uv).length * (rctx.length + 1) ≤ (rctx.length + 1) * uv.length := by
          rw [Nat.mul_comm (fstWord uv).length]; exact Nat.mul_le_mul_left _ h1
        have hm2 : (sndWord uv).length ≤ (rctx.length + 1) * uv.length :=
          le_trans h2 (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
        have hrw : 16 * (rctx.length + 1) * uv.length = 16 * ((rctx.length + 1) * uv.length) := by ring
        rw [Nat.pow_one]
        nlinarith
      · simp)

private def rrefProp1StepW (k : Fin 4) (bit : Bool) (iW q : BWord) : BWord :=
  let rctx := fstWord q
  let uv := sndWord q
  let uW := fstWord uv
  let vW := sndWord uv
  rel2W rctx uW vW
    (pairWord (litW false (slotVar k rctx uW (true :: vW)))
      (pairWord (litW false (varVW rctx uW (true :: iW)))
        (pairWord (litW true (varDW rctx vW iW bit)) [])))

private def rrefProp1RowW (k : Fin 4) (bit : Bool) (uv rctx : BWord) : BWord :=
  pairListMapW (rrefProp1StepW k bit) (natRangeW (rctxN rctx)) (pairWord rctx uv)

private def rrefProp1BlockW (k : Fin 4) (bit : Bool) (rctx : BWord) : BWord :=
  pairListFlatMapW (rrefProp1RowW k bit) (mkPairsW (rctxS rctx) (rctxS rctx)) rctx

private theorem core_rrefProp1BlockW (k : Fin 4) (bit : Bool) :
    CorePolyTimeFn (rrefProp1BlockW k bit) := by
  let qr := core_fst_of core_snd
  let qu := core_fst_of (core_snd_of core_snd)
  let qv := core_snd_of (core_snd_of core_snd)
  let cl := core_pair
    (core_pair (core_const [false]) (core_slotVar k qr qu (core_consBit_of qv true)))
    (core_pair
      (core_pair (core_const [false]) (core_varVW_of qr qu (core_consBit_of core_fst true)))
      (core_pair (core_pair (core_const [true]) (core_varDW_of qr qv core_fst bit)) (core_const [])))
  have hstep : CorePolyTimeFn (fun z => rrefProp1StepW k bit (fstWord z) (sndWord z)) :=
    core_rel2W_of qr qu qv cl
  have hn : CorePolyTimeFn (fun rctx => natRangeW (rctxN rctx)) :=
    core_natRangeW_of (core_rctxN core_id)
  obtain ⟨Cn, Dn, hCn⟩ := core_out_len_bound hn
  have hrow : CorePolyTimeFn (fun p => rrefProp1RowW k bit (fstWord p) (sndWord p)) := by
    refine core_pairListPolyMapW_of (core_natRangeW_of (core_rctxN core_snd)) (core_pair core_snd core_fst)
      hstep 8 2 64 (fun q i => by
        dsimp only [rrefProp1StepW]
        simp only [fstWord_pairWord, sndWord_pairWord]
        have hr2 := rel2W_length_le (sndWord q) (fstWord (fstWord q)) (sndWord (fstWord q))
          (pairWord (litW false (slotVar k (sndWord q) (fstWord (fstWord q)) (true :: sndWord (fstWord q))))
            (pairWord (litW false (varVW (sndWord q) (fstWord (fstWord q)) (true :: i)))
              (pairWord (litW true (varDW (sndWord q) (sndWord (fstWord q)) i bit)) [])))
        rw [pairWord_length, pairWord_length, pairWord_length, List.length_nil,
          litW_length, litW_length, litW_length] at hr2
        have hsv := slotVar_length_le k (sndWord q) (fstWord (fstWord q)) (true :: sndWord (fstWord q))
        have hvv : (varVW (sndWord q) (fstWord (fstWord q)) (true :: i)).length ≤
            (sndWord q).length + (fstWord (fstWord q)).length * ((sndWord q).length + 1) +
              (i.length + 1) :=
          slotVar_length_le 0 (sndWord q) (fstWord (fstWord q)) (true :: i)
        have hdv := varDW_length_le (sndWord q) (sndWord (fstWord q)) i bit
        simp only [List.length_cons] at hsv hvv
        have hq1 := sndWord_length_le q
        have hq2 := fstWord_length_le q
        have hp1 := le_trans (fstWord_length_le (fstWord q)) hq2
        have hp2 := le_trans (sndWord_length_le (fstWord q)) hq2
        have h1q : 1 ≤ (q.length + 1) ^ 2 := Nat.pow_pos (Nat.succ_pos _)
        have hsq : q.length * q.length ≤ (q.length + 1) ^ 2 := by rw [Nat.pow_two]; nlinarith
        have hmul : i.length ≤ (q.length + 1) ^ 2 * i.length := Nat.le_mul_of_pos_left _ h1q
        nlinarith)
  refine core_pairListPolyFlatMapW_of
    (core_mkPairsW_of (core_rctxS core_id) (core_rctxS core_id)) core_id hrow
    (48 * Cn) (Dn + 2) (225 * Cn) (fun rctx uv => by
      dsimp only [rrefProp1RowW]
      have hmap := pairListMapW_length_le_const (rrefProp1StepW k bit)
        (natRangeW (rctxN rctx)) (pairWord rctx uv)
        8 (20 * rctx.length * rctx.length + 24 * uv.length * (rctx.length + 1) + 84) (fun i => by
          dsimp only [rrefProp1StepW]
          rw [fstWord_pairWord, sndWord_pairWord]
          have hr2 := rel2W_length_le rctx (fstWord uv) (sndWord uv)
            (pairWord (litW false (slotVar k rctx (fstWord uv) (true :: sndWord uv)))
              (pairWord (litW false (varVW rctx (fstWord uv) (true :: i)))
                (pairWord (litW true (varDW rctx (sndWord uv) i bit)) [])))
          rw [pairWord_length, pairWord_length, pairWord_length, List.length_nil,
            litW_length, litW_length, litW_length] at hr2
          have hsv := slotVar_length_le k rctx (fstWord uv) (true :: sndWord uv)
          have hvv : (varVW rctx (fstWord uv) (true :: i)).length ≤
              rctx.length + (fstWord uv).length * (rctx.length + 1) + (i.length + 1) :=
            slotVar_length_le 0 rctx (fstWord uv) (true :: i)
          have hdv := varDW_length_le rctx (sndWord uv) i bit
          simp only [List.length_cons] at hsv hvv
          have h1 := fstWord_length_le uv
          have h2 := sndWord_length_le uv
          have hmul : (fstWord uv).length * (rctx.length + 1) ≤ uv.length * (rctx.length + 1) :=
            Nat.mul_le_mul_right _ h1
          have hmul2 : (sndWord uv).length * rctx.length ≤ uv.length * (rctx.length + 1) :=
            Nat.mul_le_mul h2 (Nat.le_succ _)
          have h1m : (fstWord uv).length ≤ uv.length * (rctx.length + 1) :=
            le_trans h1 (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
          have h2m : (sndWord uv).length ≤ uv.length * (rctx.length + 1) :=
            le_trans h2 (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
          have hr_sq : rctx.length ≤ rctx.length * rctx.length + 1 := by nlinarith
          nlinarith)
      have hnb := hCn rctx
      have h1 : 1 ≤ rctx.length + 1 := Nat.succ_pos _
      have hpow1 : (rctx.length + 1) ^ Dn * (rctx.length + 1) ≤ (rctx.length + 1) ^ (Dn + 2) := by
        rw [← Nat.pow_succ]; exact Nat.pow_le_pow_right h1 (by omega)
      have hpow2 : rctx.length * rctx.length ≤ (rctx.length + 1) ^ 2 := by rw [Nat.pow_two]; nlinarith
      have hpow2d : (rctx.length + 1) ^ 2 * (rctx.length + 1) ^ Dn = (rctx.length + 1) ^ (Dn + 2) := by
        rw [← Nat.pow_add, Nat.add_comm 2 Dn]
      have hm_lin : 2 * 8 + 2 * (20 * rctx.length * rctx.length + 24 * uv.length * (rctx.length + 1) + 84) + 1 ≤
          48 * uv.length * (rctx.length + 1) + 225 * (rctx.length + 1) ^ 2 := by
        nlinarith
      calc (pairListMapW (rrefProp1StepW k bit) (natRangeW (rctxN rctx)) (pairWord rctx uv)).length
          ≤ (2 * 8 + 2 * (20 * rctx.length * rctx.length + 24 * uv.length * (rctx.length + 1) + 84) + 1) *
              (natRangeW (rctxN rctx)).length := hmap
        _ ≤ (48 * uv.length * (rctx.length + 1) + 225 * (rctx.length + 1) ^ 2) *
              (Cn * (rctx.length + 1) ^ Dn) := Nat.mul_le_mul hm_lin hnb
        _ = 48 * Cn * ((rctx.length + 1) ^ Dn * (rctx.length + 1)) * uv.length +
              225 * Cn * ((rctx.length + 1) ^ 2 * (rctx.length + 1) ^ Dn) := by ring
        _ ≤ 48 * Cn * (rctx.length + 1) ^ (Dn + 2) * uv.length +
              225 * Cn * (rctx.length + 1) ^ (Dn + 2) := by
            rw [hpow2d]
            exact Nat.add_le_add_right
              (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow1)) _)

private def rrefProp2OneW (k : Fin 4) (b : Bool) (ii' q : BWord) : BWord :=
  let rctx := fstWord q
  let uv := sndWord q
  let uW := fstWord uv
  let vW := sndWord uv
  rel2W rctx vW uW
    (pairWord (litW false (slotVar k rctx uW (true :: vW)))
      (pairWord (litW false (varVW rctx uW (true :: fstWord ii')))
        (pairWord (litW false (varDW rctx vW (sndWord ii') b))
          (pairWord (litW true (varDW rctx uW (sndWord ii') b)) []))))

private def rrefProp2PairW (k : Fin 4) (ii' q : BWord) : BWord :=
  if fstWord ii' == sndWord ii' then []
  else pairWord (rrefProp2OneW k false ii' q) (pairWord (rrefProp2OneW k true ii' q) [])

private def rrefProp2RowW (k : Fin 4) (uv rctx : BWord) : BWord :=
  pairListFlatMapW (rrefProp2PairW k) (mkPairsW (rctxN rctx) (rctxN rctx)) (pairWord rctx uv)

private def rrefProp2BlockW (k : Fin 4) (rctx : BWord) : BWord :=
  pairListFlatMapW (rrefProp2RowW k) (mkPairsW (rctxS rctx) (rctxS rctx)) rctx

private theorem core_rrefProp2BlockW (k : Fin 4) : CorePolyTimeFn (rrefProp2BlockW k) := by
  let qr := core_fst_of core_snd
  let qu := core_fst_of (core_snd_of core_snd)
  let qv := core_snd_of (core_snd_of core_snd)
  let pi1 := core_fst_of core_fst
  let pi2 := core_snd_of core_fst
  have hone : ∀ b : Bool, CorePolyTimeFn (fun z => rrefProp2OneW k b (fstWord z) (sndWord z)) :=
    fun b => core_rel2W_of qr qv qu
      (core_pair (core_pair (core_const [false]) (core_slotVar k qr qu (core_consBit_of qv true)))
        (core_pair (core_pair (core_const [false]) (core_varVW_of qr qu (core_consBit_of pi1 true)))
          (core_pair (core_pair (core_const [false]) (core_varDW_of qr qv pi2 b))
            (core_pair (core_pair (core_const [true]) (core_varDW_of qr qu pi2 b)) (core_const [])))))
  have hpair : CorePolyTimeFn (fun z => rrefProp2PairW k (fstWord z) (sndWord z)) := by
    refine (core_ite (core_eq pi1 pi2) (core_const [])
      (core_pair (hone false) (core_pair (hone true) (core_const [])))).of_eq fun z => ?_
    dsimp only [rrefProp2PairW, rrefProp2OneW, litW]
    simp only [head?_singleton_eq]
  have hone_len : ∀ (b : Bool) (rctx uv ii' : BWord),
      (rrefProp2OneW k b ii' (pairWord rctx uv)).length ≤
        36 * rctx.length * rctx.length + 30 * uv.length * (rctx.length + 1) + 16 * ii'.length + 120 := by
    intro b rctx uv ii'
    dsimp only [rrefProp2OneW]
    rw [fstWord_pairWord, sndWord_pairWord]
    have hr2 := rel2W_length_le rctx (sndWord uv) (fstWord uv)
      (pairWord (litW false (slotVar k rctx (fstWord uv) (true :: sndWord uv)))
        (pairWord (litW false (varVW rctx (fstWord uv) (true :: fstWord ii')))
          (pairWord (litW false (varDW rctx (sndWord uv) (sndWord ii') b))
            (pairWord (litW true (varDW rctx (fstWord uv) (sndWord ii') b)) []))))
    rw [pairWord_length, pairWord_length, pairWord_length, pairWord_length, List.length_nil,
      litW_length, litW_length, litW_length, litW_length] at hr2
    have hsv := slotVar_length_le k rctx (fstWord uv) (true :: sndWord uv)
    have hvv : (varVW rctx (fstWord uv) (true :: fstWord ii')).length ≤
        rctx.length + (fstWord uv).length * (rctx.length + 1) + ((fstWord ii').length + 1) :=
      slotVar_length_le 0 rctx (fstWord uv) (true :: fstWord ii')
    have hdv1 := varDW_length_le rctx (sndWord uv) (sndWord ii') b
    have hdv2 := varDW_length_le rctx (fstWord uv) (sndWord ii') b
    simp only [List.length_cons] at hsv hvv
    have h1 := fstWord_length_le uv
    have h2 := sndWord_length_le uv
    have hi1 := fstWord_length_le ii'
    have hi2 := sndWord_length_le ii'
    have hm1 : (fstWord uv).length * (rctx.length + 1) ≤ uv.length * (rctx.length + 1) :=
      Nat.mul_le_mul_right _ h1
    have hm2 : (sndWord uv).length * rctx.length ≤ uv.length * (rctx.length + 1) :=
      Nat.mul_le_mul h2 (Nat.le_succ _)
    have hm3 : (fstWord uv).length * rctx.length ≤ uv.length * (rctx.length + 1) :=
      Nat.mul_le_mul h1 (Nat.le_succ _)
    nlinarith
  have hnn : CorePolyTimeFn (fun rctx => mkPairsW (rctxN rctx) (rctxN rctx)) :=
    core_mkPairsW_of (core_rctxN core_id) (core_rctxN core_id)
  obtain ⟨Cnn, Dnn, hCnn⟩ := core_out_len_bound hnn
  have hrow : CorePolyTimeFn (fun p => rrefProp2RowW k (fstWord p) (sndWord p)) := by
    refine core_pairListPolyFlatMapW_of
      (core_mkPairsW_of (core_rctxN core_snd) (core_rctxN core_snd)) (core_pair core_snd core_fst)
      hpair 64 2 500 (fun q ii' => by
        dsimp only [rrefProp2PairW]
        split_ifs
        · simp
        · rw [list2_length]
          have h0 := hone_len false (sndWord q) (fstWord q) ii'
          have h1 := hone_len true (sndWord q) (fstWord q) ii'
          have hq1 := sndWord_length_le q
          have hq2 := fstWord_length_le q
          have h1q : 1 ≤ (q.length + 1) ^ 2 := Nat.pow_pos (Nat.succ_pos _)
          have hsq : q.length * q.length ≤ (q.length + 1) ^ 2 := by rw [Nat.pow_two]; nlinarith
          have hmul1 : (sndWord q).length * (sndWord q).length ≤ (q.length + 1) ^ 2 := by
            have := Nat.mul_le_mul hq1 hq1; exact le_trans this hsq
          have hmul2 : (fstWord q).length * ((sndWord q).length + 1) ≤ (q.length + 1) ^ 2 := by
            rw [Nat.pow_two]; exact Nat.mul_le_mul (le_trans hq2 (Nat.le_succ _)) (Nat.succ_le_succ hq1)
          have hmi : ii'.length ≤ (q.length + 1) ^ 2 * ii'.length := Nat.le_mul_of_pos_left _ h1q
          nlinarith)
  refine core_pairListPolyFlatMapW_of
    (core_mkPairsW_of (core_rctxS core_id) (core_rctxS core_id)) core_id hrow
    (120 * Cnn) (Dnn + 2) (600 * Cnn) (fun rctx uv => by
      dsimp only [rrefProp2RowW]
      have hfm := pairListFlatMapW_length_le_const (rrefProp2PairW k)
        (mkPairsW (rctxN rctx) (rctxN rctx)) (pairWord rctx uv)
        64 (144 * rctx.length * rctx.length + 120 * uv.length * (rctx.length + 1) + 490) (fun ii' => by
          dsimp only [rrefProp2PairW]
          split_ifs
          · simp
          · rw [list2_length]
            have h0 := hone_len false rctx uv ii'
            have h1 := hone_len true rctx uv ii'
            nlinarith)
      have hnnb := hCnn rctx
      have h1 : 1 ≤ rctx.length + 1 := Nat.succ_pos _
      have hpow1 : (rctx.length + 1) ^ Dnn * (rctx.length + 1) ≤ (rctx.length + 1) ^ (Dnn + 2) := by
        rw [← Nat.pow_succ]; exact Nat.pow_le_pow_right h1 (by omega)
      have hpow2 : rctx.length * rctx.length ≤ (rctx.length + 1) ^ 2 := by rw [Nat.pow_two]; nlinarith
      have hpow2d : (rctx.length + 1) ^ 2 * (rctx.length + 1) ^ Dnn = (rctx.length + 1) ^ (Dnn + 2) := by
        rw [← Nat.pow_add, Nat.add_comm 2 Dnn]
      have hlin : 64 + (144 * rctx.length * rctx.length + 120 * uv.length * (rctx.length + 1) + 490) ≤
          120 * uv.length * (rctx.length + 1) + 600 * (rctx.length + 1) ^ 2 := by nlinarith
      calc (pairListFlatMapW (rrefProp2PairW k) _ (pairWord rctx uv)).length
          ≤ (64 + (144 * rctx.length * rctx.length + 120 * uv.length * (rctx.length + 1) + 490)) *
              (mkPairsW (rctxN rctx) (rctxN rctx)).length := hfm
        _ ≤ (120 * uv.length * (rctx.length + 1) + 600 * (rctx.length + 1) ^ 2) *
              (Cnn * (rctx.length + 1) ^ Dnn) := Nat.mul_le_mul hlin hnnb
        _ = 120 * Cnn * ((rctx.length + 1) ^ Dnn * (rctx.length + 1)) * uv.length +
              600 * Cnn * ((rctx.length + 1) ^ 2 * (rctx.length + 1) ^ Dnn) := by ring
        _ ≤ 120 * Cnn * (rctx.length + 1) ^ (Dnn + 2) * uv.length +
              600 * Cnn * (rctx.length + 1) ^ (Dnn + 2) := by
            rw [hpow2d]
            exact Nat.add_le_add_right
              (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow1)) _)

private def rrefB18LitW (lt q : BWord) : BWord :=
  let rctx := fstWord q
  let uW := fstWord (sndWord q)
  let jW := sndWord (sndWord q)
  rel1W rctx uW
    (pairWord (litW false (varIW rctx uW (true :: jW)))
      (pairWord (litW true (varDW rctx uW (sndWord lt) (fstWord lt == [true]))) []))

private def rrefB18StepW (cW st q : BWord) : BWord :=
  let jW := fstWord st
  let acc := sndWord st
  let rowC := pairListMapW rrefB18LitW cW (pairWord (fstWord q) (pairWord (sndWord q) jW))
  pairWord (true :: jW) (pairWord rowC acc)

private def rrefB18RowW (uW rctx : BWord) : BWord :=
  pairListFlatMapW (fun x _ => x)
    (pairListReverseW (sndWord (pairListStateFoldl rrefB18StepW (rctxCNF rctx)
      (pairWord [false] []) (pairWord rctx uW)))) []

private def rrefBlock18W (rctx : BWord) : BWord :=
  pairListFlatMapW rrefB18RowW (natRangeW (rctxS rctx)) rctx

private theorem pairWord_head_tail_len {z : BWord} (hne : z ≠ []) :
    2 * (fstWord z).length + (sndWord z).length + 1 ≤ z.length := by
  rcases hu : unpairWord z with _ | ⟨a, b⟩
  · simp only [fstWord, sndWord, hu, Option.getD_none, List.length_nil]
    cases z with
    | nil => exact absurd rfl hne
    | cons _ _ => simp
  · have hu' := hu
    simp only [unpairWord] at hu'
    rcases hp : SATCertificate.parseUnary z with _ | ⟨n, rest⟩
    · rw [hp] at hu'; simp at hu'
    · rw [hp] at hu'; dsimp only at hu'
      split_ifs at hu' with hle
      simp only [Option.some.injEq, Prod.mk.injEq] at hu'
      rcases hu' with ⟨rfl, rfl⟩
      have hz := SATCertificate.parseUnary_sound hp
      simp only [fstWord, sndWord, hu, Option.getD_some]
      rw [hz, List.length_append, SATCertificate.unary_length, List.length_take, List.length_drop,
        Nat.min_eq_left hle]
      omega

private theorem core_rrefBlock18W : CorePolyTimeFn rrefBlock18W := by
  let qr := core_fst_of core_snd
  let qu := core_fst_of (core_snd_of core_snd)
  let qj := core_snd_of (core_snd_of core_snd)
  let ltf := core_fst_of core_fst
  let lts := core_snd_of core_fst
  let vdt := core_varDW_of qr qu lts true
  let vdf := core_varDW_of qr qu lts false
  have hvd : CorePolyTimeFn (fun z => varDW (fstWord (sndWord z)) (fstWord (sndWord (sndWord z)))
      (sndWord (fstWord z)) (fstWord (fstWord z) == [true])) := by
    refine (core_ite (core_eq ltf (core_const [true])) vdt vdf).of_eq fun z => ?_
    rw [head?_singleton_eq]
    cases (fstWord (fstWord z) == [true]) <;> simp
  have hlit : CorePolyTimeFn (fun z => rrefB18LitW (fstWord z) (sndWord z)) :=
    core_rel1W_of qr qu
      (core_pair (core_pair (core_const [false]) (core_varIW_of qr qu (core_consBit_of qj true)))
        (core_pair (core_pair (core_const [true]) hvd) (core_const [])))
  have hlit_len : ∀ (rctx u j lt : BWord),
      (rrefB18LitW lt (pairWord rctx (pairWord u j))).length ≤
        8 * lt.length + 12 * rctx.length * rctx.length + 12 * u.length * (rctx.length + 1) +
          4 * j.length + 34 := by
    intro rctx u j lt
    dsimp only [rrefB18LitW]
    rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord]
    have hrel := rel1W_length_le rctx u
      (pairWord (litW false (varIW rctx u (true :: j)))
        (pairWord (litW true (varDW rctx u (sndWord lt) (fstWord lt == [true]))) []))
    rw [pairWord_length, pairWord_length, List.length_nil, litW_length, litW_length] at hrel
    have hiv : (varIW rctx u (true :: j)).length ≤
        rctx.length + u.length * (rctx.length + 1) + (j.length + 1) :=
      slotVar_length_le 1 rctx u (true :: j)
    have hdv := varDW_length_le rctx u (sndWord lt) (fstWord lt == [true])
    have hlts := sndWord_length_le lt
    have hur : u.length ≤ u.length * (rctx.length + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have hr1 : rctx.length ≤ rctx.length * rctx.length + 1 := by nlinarith
    have hur2 : u.length * rctx.length ≤ u.length * (rctx.length + 1) :=
      Nat.mul_le_mul_left _ (Nat.le_succ _)
    nlinarith
  have hmapLit : CorePolyTimeFn (fun p => pairListMapW rrefB18LitW (fstWord p)
      (pairWord (fstWord (sndWord (sndWord p)))
        (pairWord (sndWord (sndWord (sndWord p))) (fstWord (fstWord (sndWord p)))))) :=
    core_pairListPolyMapW_of core_fst
      (core_pair (core_fst_of (core_snd_of core_snd))
        (core_pair (core_snd_of (core_snd_of core_snd)) (core_fst_of (core_fst_of core_snd))))
      hlit 8 2 64 (fun p lt => by
        have h0 := hlit_len (fstWord (sndWord (sndWord p))) (sndWord (sndWord (sndWord p)))
          (fstWord (fstWord (sndWord p))) lt
        have hp1 := sndWord_length_le p
        have hps := sndWord_length_le (sndWord p)
        have hpf := fstWord_length_le (sndWord p)
        have hps1 := fstWord_length_le (sndWord (sndWord p))
        have hps2 := sndWord_length_le (sndWord (sndWord p))
        have hpf1 := fstWord_length_le (fstWord (sndWord p))
        have h1p : 1 ≤ (p.length + 1) ^ 2 := Nat.pow_pos (Nat.succ_pos _)
        have hsq : p.length * p.length ≤ (p.length + 1) ^ 2 := by rw [Nat.pow_two]; nlinarith
        have hm1 : (fstWord (sndWord (sndWord p))).length * (fstWord (sndWord (sndWord p))).length ≤
            (p.length + 1) ^ 2 :=
          le_trans (Nat.mul_le_mul (by omega) (by omega)) hsq
        have hm2 : (sndWord (sndWord (sndWord p))).length * ((fstWord (sndWord (sndWord p))).length + 1) ≤
            (p.length + 1) ^ 2 := by
          rw [Nat.pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
        have hm12 : 12 * ((fstWord (sndWord (sndWord p))).length *
            (fstWord (sndWord (sndWord p))).length) ≤ 12 * (p.length + 1) ^ 2 := by nlinarith
        have hm12b : 12 * ((sndWord (sndWord (sndWord p))).length *
            ((fstWord (sndWord (sndWord p))).length + 1)) ≤ 12 * (p.length + 1) ^ 2 := by nlinarith
        have hml : 8 * lt.length ≤ 8 * (p.length + 1) ^ 2 * lt.length := by
          have := Nat.mul_le_mul_left 8 (Nat.le_mul_of_pos_left lt.length h1p)
          simpa [Nat.mul_assoc] using this
        have hmj : (fstWord (fstWord (sndWord p))).length ≤ (p.length + 1) ^ 2 := by nlinarith
        nlinarith)
  have hstep : CorePolyTimeFn
      (fun p => rrefB18StepW (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_pair (core_consBit_of (core_fst_of (core_fst_of core_snd)) true)
      (core_pair hmapLit (core_snd_of (core_fst_of core_snd)))).of_eq fun _ => rfl
  have hrow_eq : ∀ (rctx u : BWord),
      ∃ Cw, Cw = 24 * rctx.length * rctx.length + 24 * u.length * (rctx.length + 1) +
          8 * (rctxCNF rctx).length + 96 ∧
        (rrefB18RowW u rctx).length ≤ Cw * (rctxCNF rctx).length := by
    intro rctx u
    let W := 24 * rctx.length * rctx.length + 24 * u.length * (rctx.length + 1) +
      8 * (rctxCNF rctx).length + 96
    refine ⟨W, rfl, ?_⟩
    dsimp only [rrefB18RowW]
    have hfm := pairListFlatMapW_length_le_const (fun x _ => x)
      (pairListReverseW (sndWord (pairListStateFoldl rrefB18StepW (rctxCNF rctx)
        (pairWord [false] []) (pairWord rctx u)))) [] 1 0 (fun it => by simp)
    simp only [Nat.one_mul, Nat.add_zero] at hfm
    refine le_trans hfm (le_trans (pairListReverseW_length_le _) ?_)
    dsimp only [pairListStateFoldl]
    have hgen : ∀ (bits rem j acc : BWord),
        j.length + rem.length ≤ (rctxCNF rctx).length + 1 →
        acc.length + W * rem.length ≤ W * (rctxCNF rctx).length →
        (sndWord (sndWord (bits.foldl (fun state _ =>
          let r := fstWord state
          let st := sndWord state
          if r.isEmpty then state
          else pairWord (sndWord r) (rrefB18StepW (fstWord r) st (pairWord rctx u)))
          (pairWord rem (pairWord j acc))))).length ≤ W * (rctxCNF rctx).length := by
      intro bits
      induction bits with
      | nil =>
          intro rem j acc _ ha
          rw [List.foldl_nil, sndWord_pairWord, sndWord_pairWord]
          omega
      | cons _ bs ih =>
          intro rem j acc hj ha
          rw [List.foldl_cons]
          cases rem with
          | nil =>
              have hacc0 :
                  (let state := pairWord [] (pairWord j acc)
                   let r := fstWord state
                   let st := sndWord state
                   if r.isEmpty then state
                   else pairWord (sndWord r) (rrefB18StepW (fstWord r) st (pairWord rctx u))) =
                    pairWord [] (pairWord j acc) := by
                simp only [fstWord_pairWord, List.isEmpty_nil, ↓reduceIte]
              rw [hacc0]
              exact ih [] j acc hj ha
          | cons b br =>
              have hacc1 :
                  (let state := pairWord (b :: br) (pairWord j acc)
                   let r := fstWord state
                   let st := sndWord state
                   if r.isEmpty then state
                   else pairWord (sndWord r) (rrefB18StepW (fstWord r) st (pairWord rctx u))) =
                    pairWord (sndWord (b :: br))
                      (pairWord (true :: j)
                        (pairWord (pairListMapW rrefB18LitW (fstWord (b :: br))
                          (pairWord rctx (pairWord u j))) acc)) := by
                simp only [fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
                  Bool.false_eq_true, ↓reduceIte, rrefB18StepW]
              rw [hacc1]
              refine ih (sndWord (b :: br)) (true :: j)
                (pairWord (pairListMapW rrefB18LitW (fstWord (b :: br))
                  (pairWord rctx (pairWord u j))) acc) ?_ ?_
              · have hlt := pairWord_head_tail_len (z := b :: br) (by simp)
                simp only [List.length_cons]
                omega
              · have hlt := pairWord_head_tail_len (z := b :: br) (by simp)
                rw [pairWord_length]
                have hj_le : j.length ≤ (rctxCNF rctx).length + 1 := by omega
                have hrowC := pairListMapW_length_le_const rrefB18LitW (fstWord (b :: br))
                  (pairWord rctx (pairWord u j)) 8
                  (12 * rctx.length * rctx.length + 12 * u.length * (rctx.length + 1) +
                    4 * j.length + 34) (fun lt => by have := hlit_len rctx u j lt; omega)
                have hdiff : 2 * (fstWord (b :: br)).length + 1 ≤
                    (b :: br).length - (sndWord (b :: br)).length := by omega
                have hdiff_eq : W * (b :: br).length =
                    W * ((b :: br).length - (sndWord (b :: br)).length) +
                      W * (sndWord (b :: br)).length := by
                  rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
                have hmul : W * (2 * (fstWord (b :: br)).length + 1) ≤
                    W * ((b :: br).length - (sndWord (b :: br)).length) :=
                  Nat.mul_le_mul_left W hdiff
                have h17 : 17 ≤ W := by dsimp only [W]; omega
                have h2c : 2 * (pairListMapW rrefB18LitW (fstWord (b :: br))
                    (pairWord rctx (pairWord u j))).length + 1 ≤
                    W * (2 * (fstWord (b :: br)).length + 1) := by
                  have hlin_c : (2 * 8 + 2 * (12 * rctx.length * rctx.length +
                      12 * u.length * (rctx.length + 1) + 4 * j.length + 34) + 1) ≤ W := by
                    dsimp only [W]; linarith
                  calc 2 * (pairListMapW _ _ _).length + 1
                      ≤ 2 * (W * (fstWord (b :: br)).length) + 1 := by
                          have := Nat.mul_le_mul_left 2 (le_trans hrowC
                            (Nat.mul_le_mul_right _ hlin_c))
                          omega
                    _ = W * (2 * (fstWord (b :: br)).length) + 1 := by ring
                    _ ≤ W * (2 * (fstWord (b :: br)).length) + 17 := by omega
                    _ ≤ W * (2 * (fstWord (b :: br)).length) + W :=
                        Nat.add_le_add_left h17 (W * (2 * (fstWord (b :: br)).length))
                    _ = W * (2 * (fstWord (b :: br)).length + 1) := by ring
                omega
    exact hgen (rctxCNF rctx) (rctxCNF rctx) [false] []
      (by rw [List.length_singleton]; omega) (by simp)
  have hrow_poly : CorePolyTimeFn (fun p => rrefB18RowW (fstWord p) (sndWord p)) := by
    have hfold := core_pairListStateFoldl (core_rctxCNF core_fst) (core_const (pairWord [false] []))
      hstep
      (fun p st remLen => ∃ j acc, st = pairWord j acc ∧
        j.length + remLen ≤ (rctxCNF (fstWord p)).length + 1 ∧
        acc.length + (24 * (fstWord p).length * (fstWord p).length +
          24 * (sndWord p).length * ((fstWord p).length + 1) +
          8 * (rctxCNF (fstWord p)).length + 96) * remLen ≤
        (24 * (fstWord p).length * (fstWord p).length +
          24 * (sndWord p).length * ((fstWord p).length + 1) +
          8 * (rctxCNF (fstWord p)).length + 96) * (rctxCNF (fstWord p)).length)
      180 3
      (fun p => ⟨[false], [], rfl, by rw [List.length_singleton]; omega, by simp⟩)
      (fun p st remLen _ ⟨j, acc, hst, hj, ha⟩ => by
        subst hst
        have hp1 := fstWord_length_le p
        have hp2 := sndWord_length_le p
        have hcnf : (rctxCNF (fstWord p)).length ≤ (fstWord p).length := by
          dsimp only [rctxCNF]
          exact le_trans (sndWord_length_le _) (le_trans (sndWord_length_le _)
            (le_trans (sndWord_length_le _) (fstWord_length_le _)))
        have h1p : 1 ≤ (p.length + 1) ^ 3 := Nat.pow_pos (Nat.succ_pos _)
        have hpow3 : (p.length + 1) ^ 3 = (p.length + 1) * (p.length + 1) * (p.length + 1) := by ring
        have hm1 : (fstWord p).length * (fstWord p).length ≤ (p.length + 1) ^ 2 := by
          rw [Nat.pow_two]; nlinarith
        have hm2 : (sndWord p).length * ((fstWord p).length + 1) ≤ (p.length + 1) ^ 2 := by
          rw [Nat.pow_two]; nlinarith
        have hW_le : 24 * (fstWord p).length * (fstWord p).length +
            24 * (sndWord p).length * ((fstWord p).length + 1) +
            8 * (rctxCNF (fstWord p)).length + 96 ≤
            152 * (p.length + 1) ^ 2 := by
          rw [Nat.pow_two]; nlinarith
        have hacc_le : acc.length ≤ 152 * (p.length + 1) ^ 2 * (p.length + 1) := by
          have ha0 : acc.length ≤ (24 * (fstWord p).length * (fstWord p).length +
              24 * (sndWord p).length * ((fstWord p).length + 1) +
              8 * (rctxCNF (fstWord p)).length + 96) * (rctxCNF (fstWord p)).length :=
            le_trans (Nat.le_add_right _ _) ha
          exact le_trans ha0 (Nat.mul_le_mul hW_le (by omega))
        have hacc3 : acc.length ≤ 152 * (p.length + 1) ^ 3 := by
          have h23 : (p.length + 1) ^ 2 * (p.length + 1) = (p.length + 1) ^ 3 := by ring
          calc acc.length ≤ 152 * ((p.length + 1) ^ 2 * (p.length + 1)) := by
                simpa [Nat.mul_assoc] using hacc_le
            _ = 152 * (p.length + 1) ^ 3 := by rw [h23]
        have hj1 : j.length ≤ (p.length + 1) ^ 3 := by rw [hpow3]; nlinarith
        rw [pairWord_length]
        omega)
      (fun p item st remLen remNext hlt _ ⟨j, acc, hst, hj, ha⟩ => by
        subst hst
        refine ⟨true :: j, pairWord (pairListMapW rrefB18LitW item
          (pairWord (fstWord p) (pairWord (sndWord p) j))) acc, ?_, ?_, ?_⟩
        · dsimp only [rrefB18StepW]; rw [fstWord_pairWord, sndWord_pairWord]
        · simp only [List.length_cons]; omega
        · rw [pairWord_length]
          let W := 24 * (fstWord p).length * (fstWord p).length +
            24 * (sndWord p).length * ((fstWord p).length + 1) +
            8 * (rctxCNF (fstWord p)).length + 96
          have hj_le : j.length ≤ (rctxCNF (fstWord p)).length + 1 := by omega
          have hrowC := pairListMapW_length_le_const rrefB18LitW item
            (pairWord (fstWord p) (pairWord (sndWord p) j)) 8
            (12 * (fstWord p).length * (fstWord p).length +
              12 * (sndWord p).length * ((fstWord p).length + 1) +
              4 * j.length + 34) (fun lt => by have := hlit_len (fstWord p) (sndWord p) j lt; omega)
          have hlin_c : 2 * 8 + 2 * (12 * (fstWord p).length * (fstWord p).length +
              12 * (sndWord p).length * ((fstWord p).length + 1) + 4 * j.length + 34) + 1 ≤ W := by
            dsimp only [W]; linarith
          have h17 : 17 ≤ W := by dsimp only [W]; omega
          have hdiff : 2 * item.length + 1 ≤ remLen - remNext := by omega
          have hdiff_eq : W * remLen = W * (remLen - remNext) + W * remNext := by
            rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
          have hmul : W * (2 * item.length + 1) ≤ W * (remLen - remNext) :=
            Nat.mul_le_mul_left W hdiff
          have h2c : 2 * (pairListMapW rrefB18LitW item
              (pairWord (fstWord p) (pairWord (sndWord p) j))).length + 1 ≤
              W * (2 * item.length + 1) := by
            calc 2 * (pairListMapW _ _ _).length + 1
                ≤ 2 * (W * item.length) + 1 := by
                    have := Nat.mul_le_mul_left 2 (le_trans hrowC (Nat.mul_le_mul_right _ hlin_c))
                    omega
              _ = W * (2 * item.length) + 1 := by ring
              _ ≤ W * (2 * item.length) + 17 := by omega
              _ ≤ W * (2 * item.length) + W := Nat.add_le_add_left h17 (W * (2 * item.length))
              _ = W * (2 * item.length + 1) := by ring
          have haW : acc.length + W * remLen ≤ W * (rctxCNF (fstWord p)).length := ha
          have hres : 2 * (pairListMapW rrefB18LitW item
              (pairWord (fstWord p) (pairWord (sndWord p) j))).length + acc.length + 1 + W * remNext ≤
              W * (rctxCNF (fstWord p)).length := by omega
          exact hres)
    have hfold_comp := core_comp
      (core_pairListFlatMapW_of (g := fun x _ => x) (core_pairListReverseW_of (core_snd_of hfold))
        core_fst 1 0 0 (fun _ it => by simp))
      (core_pair core_snd core_fst)
    refine hfold_comp.of_eq fun p => ?_
    dsimp only [rrefB18RowW, pairListFlatMapW]
    rw [fstWord_pairWord]
    exact pairListStateFoldl_congr fun _ _ => rfl
  refine core_pairListPolyFlatMapW_of (core_natRangeW_of (core_rctxS core_id)) core_id hrow_poly
    24 3 128 (fun rctx u => by
      obtain ⟨W, hW, hb⟩ := hrow_eq rctx u
      have hcnf : (rctxCNF rctx).length ≤ rctx.length := by
        dsimp only [rctxCNF]
        exact le_trans (sndWord_length_le _) (le_trans (sndWord_length_le _)
          (le_trans (sndWord_length_le _) (fstWord_length_le _)))
      have h1 : 1 ≤ rctx.length + 1 := Nat.succ_pos _
      have hpow3 : (rctx.length + 1) ^ 3 = (rctx.length + 1) * (rctx.length + 1) * (rctx.length + 1) := by ring
      have hsq : rctx.length * rctx.length * (rctxCNF rctx).length ≤ (rctx.length + 1) ^ 3 := by
        rw [hpow3]; nlinarith
      have hc1 : u.length * (rctx.length + 1) * (rctxCNF rctx).length ≤
          (rctx.length + 1) ^ 3 * u.length := by
        rw [hpow3]
        calc u.length * (rctx.length + 1) * (rctxCNF rctx).length
            ≤ u.length * (rctx.length + 1) * (rctx.length + 1) :=
                Nat.mul_le_mul_left _ (by omega)
          _ ≤ u.length * (rctx.length + 1) * (rctx.length + 1) * (rctx.length + 1) :=
                Nat.le_mul_of_pos_right _ h1
          _ = (rctx.length + 1) * (rctx.length + 1) * (rctx.length + 1) * u.length := by ring
      have hc2 : (8 * (rctxCNF rctx).length + 96) * (rctxCNF rctx).length ≤
          104 * (rctx.length + 1) ^ 3 := by
        rw [hpow3]; nlinarith
      rw [hW] at hb
      nlinarith)

private def rrefB19StepW (i q : BWord) : BWord :=
  let rctx := fstWord q
  let uW := sndWord q
  rel1W rctx uW (pairWord (litW false (varDW rctx uW i false))
    (pairWord (litW false (varDW rctx uW i true)) []))

private def rrefB19RowW (uW rctx : BWord) : BWord :=
  pairListMapW rrefB19StepW (natRangeW (rctxN rctx)) (pairWord rctx uW)

private def rrefBlock19W (rctx : BWord) : BWord :=
  pairListFlatMapW rrefB19RowW (natRangeW (rctxS rctx)) rctx

private theorem core_rrefBlock19W : CorePolyTimeFn rrefBlock19W := by
  let qr := core_fst_of core_snd
  let qu := core_snd_of core_snd
  have hstep : CorePolyTimeFn (fun z => rrefB19StepW (fstWord z) (sndWord z)) :=
    core_rel1W_of qr qu
      (core_pair (core_pair (core_const [false]) (core_varDW_of qr qu core_fst false))
        (core_pair (core_pair (core_const [false]) (core_varDW_of qr qu core_fst true)) (core_const [])))
  have hn : CorePolyTimeFn (fun rctx => natRangeW (rctxN rctx)) :=
    core_natRangeW_of (core_rctxN core_id)
  obtain ⟨Cn, Dn, hCn⟩ := core_out_len_bound hn
  have hrow : CorePolyTimeFn (fun p => rrefB19RowW (fstWord p) (sndWord p)) := by
    refine core_pairListPolyMapW_of (core_natRangeW_of (core_rctxN core_snd)) (core_pair core_snd core_fst)
      hstep 4 2 42 (fun q i => by
        dsimp only [rrefB19StepW]
        rw [fstWord_pairWord, sndWord_pairWord]
        have hrel := rel1W_length_le (sndWord q) (fstWord q)
          (pairWord (litW false (varDW (sndWord q) (fstWord q) i false))
            (pairWord (litW false (varDW (sndWord q) (fstWord q) i true)) []))
        rw [pairWord_length, pairWord_length, List.length_nil, litW_length, litW_length] at hrel
        have hd0 := varDW_length_le (sndWord q) (fstWord q) i false
        have hd1 := varDW_length_le (sndWord q) (fstWord q) i true
        have hq1 := sndWord_length_le q
        have hq2 := fstWord_length_le q
        have h1q : 1 ≤ (q.length + 1) ^ 2 := Nat.pow_pos (Nat.succ_pos _)
        have hsq : q.length * q.length ≤ (q.length + 1) ^ 2 := by rw [Nat.pow_two]; nlinarith
        have hmul1 : (sndWord q).length * (sndWord q).length ≤ (q.length + 1) ^ 2 :=
          le_trans (Nat.mul_le_mul hq1 hq1) hsq
        have hmul2 : (fstWord q).length * (sndWord q).length ≤ (q.length + 1) ^ 2 :=
          le_trans (Nat.mul_le_mul hq2 hq1) hsq
        have hmi : 4 * i.length ≤ 4 * (q.length + 1) ^ 2 * i.length := by
          have := Nat.mul_le_mul_left 4 (Nat.le_mul_of_pos_left i.length h1q)
          simpa [Nat.mul_assoc] using this
        nlinarith)
  refine core_pairListPolyFlatMapW_of (core_natRangeW_of (core_rctxS core_id)) core_id hrow
    (18 * Cn) (Dn + 2) (80 * Cn) (fun rctx u => by
      dsimp only [rrefB19RowW]
      have hmap := pairListMapW_length_le_const rrefB19StepW (natRangeW (rctxN rctx)) (pairWord rctx u)
        4 (8 * rctx.length * rctx.length + 9 * u.length * (rctx.length + 1) + 32) (fun i => by
          dsimp only [rrefB19StepW]
          rw [fstWord_pairWord, sndWord_pairWord]
          have hrel := rel1W_length_le rctx u
            (pairWord (litW false (varDW rctx u i false))
              (pairWord (litW false (varDW rctx u i true)) []))
          rw [pairWord_length, pairWord_length, List.length_nil, litW_length, litW_length] at hrel
          have hd0 := varDW_length_le rctx u i false
          have hd1 := varDW_length_le rctx u i true
          have hmul : u.length * rctx.length ≤ u.length * (rctx.length + 1) :=
            Nat.mul_le_mul_left _ (Nat.le_succ _)
          have hum : u.length ≤ u.length * (rctx.length + 1) :=
            Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
          have hr1 : rctx.length ≤ rctx.length * rctx.length + 1 := by nlinarith
          nlinarith)
      have hnb := hCn rctx
      have h1 : 1 ≤ rctx.length + 1 := Nat.succ_pos _
      have hpow1 : (rctx.length + 1) ^ Dn * (rctx.length + 1) ≤ (rctx.length + 1) ^ (Dn + 2) := by
        rw [← Nat.pow_succ]; exact Nat.pow_le_pow_right h1 (by omega)
      have hpow2 : rctx.length * rctx.length ≤ (rctx.length + 1) ^ 2 := by rw [Nat.pow_two]; nlinarith
      have hpow2d : (rctx.length + 1) ^ 2 * (rctx.length + 1) ^ Dn = (rctx.length + 1) ^ (Dn + 2) := by
        rw [← Nat.pow_add, Nat.add_comm 2 Dn]
      have hlin : 2 * 4 + 2 * (8 * rctx.length * rctx.length + 9 * u.length * (rctx.length + 1) + 32) + 1 ≤
          18 * u.length * (rctx.length + 1) + 80 * (rctx.length + 1) ^ 2 := by nlinarith
      calc (pairListMapW rrefB19StepW _ _).length
          ≤ (2 * 4 + 2 * (8 * rctx.length * rctx.length + 9 * u.length * (rctx.length + 1) + 32) + 1) *
              (natRangeW (rctxN rctx)).length := hmap
        _ ≤ (18 * u.length * (rctx.length + 1) + 80 * (rctx.length + 1) ^ 2) *
              (Cn * (rctx.length + 1) ^ Dn) := Nat.mul_le_mul hlin hnb
        _ = 18 * Cn * ((rctx.length + 1) ^ Dn * (rctx.length + 1)) * u.length +
              80 * Cn * ((rctx.length + 1) ^ 2 * (rctx.length + 1) ^ Dn) := by ring
        _ ≤ 18 * Cn * (rctx.length + 1) ^ (Dn + 2) * u.length +
              80 * Cn * (rctx.length + 1) ^ (Dn + 2) := by
            rw [hpow2d]
            exact Nat.add_le_add_right
              (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow1)) _)

private def rrefB20PairW (i rctx : BWord) : BWord :=
  let uW := unaryPredW (rctxS rctx)
  pairWord (rel1W rctx uW (pairWord (litW false (varDW rctx uW i false)) []))
    (pairWord (rel1W rctx uW (pairWord (litW false (varDW rctx uW i true)) [])) [])

private def rrefBlock20W (rctx : BWord) : BWord :=
  pairListFlatMapW rrefB20PairW (natRangeW (rctxN rctx)) rctx

private theorem core_rrefBlock20W : CorePolyTimeFn rrefBlock20W := by
  let hu := core_unaryPred_of (core_rctxS core_snd)
  have hone : ∀ b : Bool, CorePolyTimeFn (fun p =>
      rel1W (sndWord p) (unaryPredW (rctxS (sndWord p)))
        (pairWord (litW false (varDW (sndWord p) (unaryPredW (rctxS (sndWord p))) (fstWord p) b)) [])) :=
    fun b => core_rel1W_of core_snd hu
      (core_pair (core_pair (core_const [false]) (core_varDW_of core_snd hu core_fst b)) (core_const []))
  have hp : CorePolyTimeFn (fun p => rrefB20PairW (fstWord p) (sndWord p)) :=
    core_pair (hone false) (core_pair (hone true) (core_const []))
  refine core_pairListPolyFlatMapW_of (core_natRangeW_of (core_rctxN core_id)) core_id hp
    16 2 120 (fun rctx i => by
      dsimp only [rrefB20PairW]
      rw [list2_length]
      have hl1 := rel1W_length_le rctx (unaryPredW (rctxS rctx))
        (pairWord (litW false (varDW rctx (unaryPredW (rctxS rctx)) i false)) [])
      have hl2 := rel1W_length_le rctx (unaryPredW (rctxS rctx))
        (pairWord (litW false (varDW rctx (unaryPredW (rctxS rctx)) i true)) [])
      rw [pairWord_length, List.length_nil, litW_length] at hl1 hl2
      have hd0 := varDW_length_le rctx (unaryPredW (rctxS rctx)) i false
      have hd1 := varDW_length_le rctx (unaryPredW (rctxS rctx)) i true
      have hup : (unaryPredW (rctxS rctx)).length ≤ rctx.length + 1 := by
        dsimp only [unaryPredW, rctxS]
        have hs := fstWord_length_le (sndWord (sndWord (fstWord rctx)))
        have hs1 := sndWord_length_le (sndWord (fstWord rctx))
        have hs2 := sndWord_length_le (fstWord rctx)
        have hf := fstWord_length_le rctx
        split_ifs <;> simp only [List.length_singleton, List.length_tail] <;> omega
      have h1r : 1 ≤ (rctx.length + 1) ^ 2 := Nat.pow_pos (Nat.succ_pos _)
      have hsq : rctx.length * rctx.length ≤ (rctx.length + 1) ^ 2 := by rw [Nat.pow_two]; nlinarith
      have hr1 : rctx.length ≤ (rctx.length + 1) ^ 2 := by rw [Nat.pow_two]; nlinarith
      have hup2 : (unaryPredW (rctxS rctx)).length ≤ (rctx.length + 1) ^ 2 := by
        rw [Nat.pow_two]; nlinarith
      have hmul : (unaryPredW (rctxS rctx)).length * rctx.length ≤ (rctx.length + 1) ^ 2 := by
        rw [Nat.pow_two]
        exact Nat.mul_le_mul hup (Nat.le_succ _)
      have hmi : 8 * i.length ≤ 16 * (rctx.length + 1) ^ 2 * i.length := by
        have := Nat.mul_le_mul_left 8 (Nat.le_mul_of_pos_left i.length h1r)
        have : 8 * i.length ≤ 8 * (rctx.length + 1) ^ 2 * i.length := by
          simpa [Nat.mul_assoc] using this
        nlinarith
      nlinarith)

private def rrefA2223StepW (k : Fin 4) (uv rctx : BWord) : BWord :=
  pairWord (litW false (varPW rctx (fstWord uv)))
    (pairWord (litW false (slotVar k rctx (fstWord uv) (true :: sndWord uv)))
      (pairWord (litW true (varPW rctx (sndWord uv))) []))

private def rrefA2223W (k : Fin 4) (rctx : BWord) : BWord :=
  pairListMapW (rrefA2223StepW k) (mkPairsW (rctxS rctx) (rctxS rctx)) rctx

private theorem core_rrefA2223W (k : Fin 4) : CorePolyTimeFn (rrefA2223W k) := by
  let pu := core_fst_of core_fst
  let pv := core_snd_of core_fst
  have hstep : CorePolyTimeFn (fun p => rrefA2223StepW k (fstWord p) (sndWord p)) :=
    core_pair (core_pair (core_const [false]) (core_varPW_of core_snd pu))
      (core_pair (core_pair (core_const [false]) (core_slotVar k core_snd pu (core_consBit_of pv true)))
        (core_pair (core_pair (core_const [true]) (core_varPW_of core_snd pv)) (core_const [])))
  refine core_pairListPolyMapW_of (core_mkPairsW_of (core_rctxS core_id) (core_rctxS core_id))
    core_id hstep 24 1 36 (fun rctx uv => by
      dsimp only [rrefA2223StepW]
      rw [pairWord_length, pairWord_length, pairWord_length, List.length_nil]
      dsimp only [litW]
      rw [pairWord_length, pairWord_length, pairWord_length, List.length_singleton,
        List.length_singleton]
      have hpu := varPW_length_le rctx (fstWord uv)
      have hpv := varPW_length_le rctx (sndWord uv)
      have hsv := slotVar_length_le k rctx (fstWord uv) (true :: sndWord uv)
      simp only [List.length_cons] at hsv
      have h1 := fstWord_length_le uv
      have h2 := sndWord_length_le uv
      rw [Nat.pow_one]
      nlinarith)

private def rrefA24W (rctx : BWord) : BWord :=
  pairWord (pairWord (litW true (varPW rctx (unaryPredW (rctxS rctx)))) []) []

private theorem core_rrefA24W : CorePolyTimeFn rrefA24W :=
  core_pair (core_pair (core_pair (core_const [true])
    (core_varPW_of core_id (core_unaryPred_of (core_rctxS core_id)))) (core_const [])) (core_const [])

private def rrefAllBlocksW (rctx : BWord) : BWord :=
  pairListConcatW (rrefExistBlockW 0 rctx) (pairListConcatW (rrefExistBlockW 1 rctx)
    (pairListConcatW (rrefExistBlockW 2 rctx) (pairListConcatW (rrefExistBlockW 3 rctx)
      (pairListConcatW (rrefUniqueBlockW 0 rctx) (pairListConcatW (rrefUniqueBlockW 1 rctx)
        (pairListConcatW (rrefUniqueBlockW 2 rctx) (pairListConcatW (rrefUniqueBlockW 3 rctx)
          (pairListConcatW (rrefInitPairW false 1 0 rctx) (pairListConcatW (rrefInitPairW true 1 0 rctx)
            (pairListConcatW (rrefInitPairW false 1 2 rctx) (pairListConcatW (rrefInitPairW false 1 3 rctx)
              (pairListConcatW (rrefLeBlockW 2 rctx) (pairListConcatW (rrefLeBlockW 3 rctx)
                (pairListConcatW (rrefProp1BlockW 2 false rctx) (pairListConcatW (rrefProp1BlockW 3 true rctx)
                  (pairListConcatW (rrefProp2BlockW 2 rctx) (pairListConcatW (rrefProp2BlockW 3 rctx)
                    (pairListConcatW (rrefBlock18W rctx) (pairListConcatW (rrefBlock19W rctx)
                      (pairListConcatW (rrefBlock20W rctx) (pairListConcatW (rrefA2223W 2 rctx)
                        (pairListConcatW (rrefA2223W 3 rctx) (rrefA24W rctx)))))))))))))))))))))))

private theorem core_rrefAllBlocksW : CorePolyTimeFn rrefAllBlocksW := by
  have hb0 := core_rrefExistBlockW 0; have hb1 := core_rrefExistBlockW 1
  have hb2 := core_rrefExistBlockW 2; have hb3 := core_rrefExistBlockW 3
  have hb4 := core_rrefUniqueBlockW 0; have hb5 := core_rrefUniqueBlockW 1
  have hb6 := core_rrefUniqueBlockW 2; have hb7 := core_rrefUniqueBlockW 3
  have hb8 := core_rrefInitPairW false 1 0; have hb9 := core_rrefInitPairW true 1 0
  have hb10 := core_rrefInitPairW false 1 2; have hb11 := core_rrefInitPairW false 1 3
  have hb12 := core_rrefLeBlockW 2; have hb13 := core_rrefLeBlockW 3
  have hb14 := core_rrefProp1BlockW 2 false; have hb15 := core_rrefProp1BlockW 3 true
  have hb16 := core_rrefProp2BlockW 2; have hb17 := core_rrefProp2BlockW 3
  have hb18 := core_rrefBlock18W; have hb19 := core_rrefBlock19W
  have hb20 := core_rrefBlock20W; have hb22 := core_rrefA2223W 2
  have hb23 := core_rrefA2223W 3; have hb24 := core_rrefA24W
  exact core_pairListConcatW_of hb0 (core_pairListConcatW_of hb1 (core_pairListConcatW_of hb2
    (core_pairListConcatW_of hb3 (core_pairListConcatW_of hb4 (core_pairListConcatW_of hb5
      (core_pairListConcatW_of hb6 (core_pairListConcatW_of hb7 (core_pairListConcatW_of hb8
        (core_pairListConcatW_of hb9 (core_pairListConcatW_of hb10 (core_pairListConcatW_of hb11
          (core_pairListConcatW_of hb12 (core_pairListConcatW_of hb13 (core_pairListConcatW_of hb14
            (core_pairListConcatW_of hb15 (core_pairListConcatW_of hb16 (core_pairListConcatW_of hb17
              (core_pairListConcatW_of hb18 (core_pairListConcatW_of hb19 (core_pairListConcatW_of hb20
                (core_pairListConcatW_of hb22 (core_pairListConcatW_of hb23 hb24))))))))))))))))))))))

/-- Compile `(nW, sW, cnfW) = (unary n, unary s, encodeCNFW F)` into `encodeCNFW (rrefCNF F s)`. -/
def rrefCNFW (nW sW cnfW : BWord) : BWord :=
  if sW == [false] then pairWord [] []
  else rrefAllBlocksW (mkRRefCtx nW sW cnfW)

/-- `rrefCNFW` runs in deterministic polynomial time (`CorePolyTimeFn`). -/
theorem core_rrefCNFW {fn fs fc : BWord → BWord}
    (hfn : CorePolyTimeFn fn) (hfs : CorePolyTimeFn fs) (hfc : CorePolyTimeFn fc) :
    CorePolyTimeFn (fun x => rrefCNFW (fn x) (fs x) (fc x)) := by
  refine (core_ite (core_eq hfs (core_const [false])) (core_const (pairWord [] []))
    (core_comp core_rrefAllBlocksW (core_mkRRefCtx hfn hfs hfc))).of_eq fun x => ?_
  dsimp only [rrefCNFW]
  simp only [head?_singleton_eq]

private theorem natRangeW_eq_fin (k : Nat) :
    natRangeW (unary k) = encodePairList ((List.finRange k).map fun i => unary i.val) := by
  rw [natRangeW_eq, ← finRange_map_val k, List.map_map]
  rfl

private theorem beq_unary_eq (a b : Nat) : (unary a == unary b) = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp
  · rw [decide_eq_false h]
    cases hbeq : (unary a == unary b)
    · rfl
    · exact absurd (unary_inj (beq_iff_eq.mp hbeq)) h

private theorem beq_unary_fin_eq {k : Nat} (a b : Fin k) :
    (unary a.val == unary b.val) = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp
  · have hne : a.val ≠ b.val := fun hv => h (Fin.ext hv)
    rw [beq_unary_eq, decide_eq_false hne, decide_eq_false h]

private theorem dedup_map_const {α β : Type} [DecidableEq α] (l : List β) (hne : l ≠ []) (a : α) :
    (l.map (fun _ => a)).dedup = [a] := by
  induction l with
  | nil => exact absurd rfl hne
  | cons x xs ih =>
      cases xs with
      | nil => simp [List.dedup_cons_of_notMem]
      | cons y ys =>
          have ih' := ih (by simp)
          simp only [List.map_cons] at ih' ⊢
          rw [List.dedup_cons_of_mem' (by rw [ih']; exact List.mem_singleton_self _), ih']

private theorem dedup_two {α : Type} [DecidableEq α] (a b : α) :
    [a, b].dedup = if a = b then [a] else [a, b] := by
  by_cases h : a = b
  · subst h; simp
  · rw [ite_eq_right_iff.mpr (fun ha => absurd ha h), List.dedup_cons_of_notMem (by simp [h]),
      List.dedup_cons_of_notMem (by simp), List.dedup_nil]

private theorem dedup_uuv {α : Type} [DecidableEq α] (a b : α) :
    [a, a, b].dedup = if a = b then [a] else [a, b] := by
  by_cases h : a = b
  · subst h; simp
  · rw [ite_eq_right_iff.mpr (fun ha => absurd ha h), List.dedup_cons_of_mem (by simp),
      List.dedup_cons_of_notMem (by simp [h]), List.dedup_cons_of_notMem (by simp),
      List.dedup_nil]

private theorem dedup_uuvu {α : Type} [DecidableEq α] (a b : α) :
    [a, a, b, a].dedup = if a = b then [a] else [b, a] := by
  by_cases h : a = b
  · subst h; simp
  · rw [ite_eq_right_iff.mpr (fun ha => absurd ha h), List.dedup_cons_of_mem (by simp),
      List.dedup_cons_of_mem (by simp), List.dedup_cons_of_notMem (by simp [Ne.symm h]),
      List.dedup_cons_of_notMem (by simp), List.dedup_nil]

private theorem filterMap_if_some_eq_flatMap {α β : Type} (l : List α)
    (P : α → Prop) [DecidablePred P] (f : α → β) :
    l.filterMap (fun x => if P x then some (f x) else none) =
      l.flatMap (fun x => if P x then [f x] else []) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.filterMap_cons, List.flatMap_cons, ih]
      by_cases hx : P x <;> simp [hx]

private theorem encodeCNFW_append {N : Nat} (A B : CNF N) :
    pairListConcatW (encodeCNFW A) (encodeCNFW B) = encodeCNFW (A ++ B) := by
  dsimp only [encodeCNFW]
  rw [pairListConcatW_encode, List.map_append]

private theorem encodeCNFW_map {N M : Nat} (f : Clause N → Clause M) (xs : CNF N) :
    encodeCNFW (xs.map f) = encodePairList (xs.map fun c => encodeClauseW (f c)) := by
  dsimp only [encodeCNFW]
  rw [List.map_map]
  rfl

private structure RRefCtxOK {n : Nat} (F : CNF n) (s : Nat) (rctx : BWord) : Prop where
  hn : rctxN rctx = unary n
  hm : rctxM rctx = unary F.length
  hS : rctxS rctx = unary s
  hCNF : rctxCNF rctx = encodeCNFW F
  hSN : rctxSN rctx = unary (s * n)
  hov : rctxOffV rctx = unary (2 * (s * n))
  hoi : rctxOffI rctx = unary (2 * (s * n) + s * (n + 1))
  hol : rctxOffL rctx = unary (2 * (s * n) + s * (n + 1) + s * (F.length + 1))
  hor : rctxOffR rctx = unary (2 * (s * n) + s * (n + 1) + s * (F.length + 1) + s * (s + 1))
  hop : rctxOffP rctx = unary (refVarCount n F.length s)

private theorem mkRRefCtx_ok {n : Nat} (F : CNF n) (s : Nat) :
    RRefCtxOK F s (mkRRefCtx (unary n) (unary s) (encodeCNFW F)) := by
  have h := mkRRefCtx_eq F (s := s)
  dsimp only at h
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩

private theorem varDW_rctx {n s : Nat} {F : CNF n} {rctx : BWord}
    (hc : RRefCtxOK F s rctx) (u : Fin s) (i : Fin n) (b : Bool) :
    varDW rctx (unary u.val) (unary i.val) b = unary (@rrefVarD n F.length s u i b).val := by
  dsimp only [varDW, rrefVarD, liftRefVar, refVarD]
  rw [hc.hn, hc.hSN]
  cases b
  · simp [show ([false] : BWord) = unary 0 from rfl, unaryAddW_eq, unaryMulW_eq]
  · simp [unaryAddW_eq, unaryMulW_eq]

private theorem slotVar_rctx_0 {n s : Nat} {F : CNF n} {rctx : BWord}
    (hc : RRefCtxOK F s rctx) (u : Fin s) (i : Fin (n + 1)) :
    slotVar 0 rctx (unary u.val) (unary i.val) = unary (@rrefVarV n F.length s u i).val := by
  change varGridW (rctxOffV rctx) (true :: rctxN rctx) (unary u.val) (unary i.val) = _
  dsimp only [rrefVarV, liftRefVar, refVarV]
  rw [hc.hov, hc.hn, show true :: unary n = unary (n + 1) by simp [unary, List.replicate_succ],
    varGridW_eq]

private theorem slotVar_rctx_1 {n s : Nat} {F : CNF n} {rctx : BWord}
    (hc : RRefCtxOK F s rctx) (u : Fin s) (j : Fin (F.length + 1)) :
    slotVar 1 rctx (unary u.val) (unary j.val) = unary (@rrefVarI n F.length s u j).val := by
  change varGridW (rctxOffI rctx) (true :: rctxM rctx) (unary u.val) (unary j.val) = _
  dsimp only [rrefVarI, liftRefVar, refVarI]
  rw [hc.hoi, hc.hm,
    show true :: unary F.length = unary (F.length + 1) by simp [unary, List.replicate_succ],
    varGridW_eq]

private theorem slotVar_rctx_2 {n s : Nat} {F : CNF n} {rctx : BWord}
    (hc : RRefCtxOK F s rctx) (u : Fin s) (v : Fin (s + 1)) :
    slotVar 2 rctx (unary u.val) (unary v.val) = unary (@rrefVarL n F.length s u v).val := by
  change varGridW (rctxOffL rctx) (true :: rctxS rctx) (unary u.val) (unary v.val) = _
  dsimp only [rrefVarL, liftRefVar, refVarL]
  rw [hc.hol, hc.hS, show true :: unary s = unary (s + 1) by simp [unary, List.replicate_succ],
    varGridW_eq]

private theorem slotVar_rctx_3 {n s : Nat} {F : CNF n} {rctx : BWord}
    (hc : RRefCtxOK F s rctx) (u : Fin s) (v : Fin (s + 1)) :
    slotVar 3 rctx (unary u.val) (unary v.val) = unary (@rrefVarR n F.length s u v).val := by
  change varGridW (rctxOffR rctx) (true :: rctxS rctx) (unary u.val) (unary v.val) = _
  dsimp only [rrefVarR, liftRefVar, refVarR]
  rw [hc.hor, hc.hS, show true :: unary s = unary (s + 1) by simp [unary, List.replicate_succ],
    varGridW_eq]

private theorem varVW_rctx {n s : Nat} {F : CNF n} {rctx : BWord}
    (hc : RRefCtxOK F s rctx) (u : Fin s) (i : Fin (n + 1)) :
    varVW rctx (unary u.val) (unary i.val) = unary (@rrefVarV n F.length s u i).val :=
  slotVar_rctx_0 hc u i

private theorem varIW_rctx {n s : Nat} {F : CNF n} {rctx : BWord}
    (hc : RRefCtxOK F s rctx) (u : Fin s) (j : Fin (F.length + 1)) :
    varIW rctx (unary u.val) (unary j.val) = unary (@rrefVarI n F.length s u j).val :=
  slotVar_rctx_1 hc u j

private theorem varPW_rctx {n s : Nat} {F : CNF n} {rctx : BWord}
    (hc : RRefCtxOK F s rctx) (u : Fin s) :
    varPW rctx (unary u.val) = unary (@rrefVarP n F.length s u).val := by
  dsimp only [varPW, rrefVarP]
  rw [hc.hop, unaryAddW_eq]

private theorem litW_eq (b : Bool) {N : Nat} (x : Fin N) :
    litW b (unary x.val) = encodeLitW ⟨x, b⟩ := rfl

private theorem rel1W_rctx {n s : Nat} {F : CNF n} {rctx : BWord} (hc : RRefCtxOK F s rctx)
    (c : Clause (refVarCount n F.length s)) (u : Fin s) (hidx : refClauseIndices c = [u]) :
    rel1W rctx (unary u.val) (encodePairList (c.map fun lt => litW lt.sign (unary lt.var.val))) =
      encodeClauseW (relativizeClause c) := by
  dsimp only [rel1W, relativizeClause, encodeClauseW]
  rw [hidx, varPW_rctx hc, litW_eq]
  simp only [List.map_cons, List.map_nil, List.singleton_append, encodePairList, encodeLitW,
    List.map_map]
  rfl

private theorem rel2W_rctx {n s : Nat} {F : CNF n} {rctx : BWord} (hc : RRefCtxOK F s rctx)
    (c : Clause (refVarCount n F.length s)) (u v : Fin s)
    (hidx : refClauseIndices c = if u = v then [u] else [u, v]) :
    rel2W rctx (unary u.val) (unary v.val)
      (encodePairList (c.map fun lt => litW lt.sign (unary lt.var.val))) =
      encodeClauseW (relativizeClause c) := by
  dsimp only [rel2W, relativizeClause, encodeClauseW]
  rw [beq_unary_fin_eq, hidx]
  by_cases huv : u = v
  · subst huv
    simp only [decide_true, ↓reduceIte, rel1W, varPW_rctx hc, litW_eq, List.map_cons,
      List.map_nil, List.singleton_append, encodePairList, encodeLitW, List.map_map]
    rfl
  · rw [decide_eq_false huv, ite_eq_right_iff.mpr (fun ha => absurd ha huv)]
    simp only [Bool.false_eq_true, ↓reduceIte, rel1W, varPW_rctx hc, litW_eq]
    dsimp only [encodePairList, encodeLitW]
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.map_map]
    rfl

private theorem rrefExistBlockW_eq {n s : Nat} (hs : 0 < s) (F : CNF n) {rctx : BWord}
    (hc : RRefCtxOK F s rctx) (k : Fin 4) :
    rrefExistBlockW k rctx =
      encodeCNFW ((refBlock F s hs ⟨k.val, by omega⟩).map relativizeClause) := by
  have hrow_ex : ∀ {cnt : Nat} (hne : cnt ≠ 0)
      (fvar : Fin s → Fin cnt → Fin (refVarCount n F.length s))
      (hcnt : slotCnt k rctx = unary cnt)
      (hslot : ∀ (u : Fin s) (x : Fin cnt),
        slotVar k rctx (unary u.val) (unary x.val) = unary (fvar u x).val)
      (hment : ∀ (u : Fin s) (x : Fin cnt), refMentionIndex (fvar u x) = u),
      rrefExistBlockW k rctx =
        encodeCNFW (((List.finRange s).map fun u =>
          (List.finRange cnt).map fun x => ⟨fvar u x, true⟩).map relativizeClause) := by
    intro cnt hne fvar hcnt hslot hment
    dsimp only [rrefExistBlockW, rrefExistRowW]
    rw [hc.hS, natRangeW_eq_fin, pairListMapW_encode, List.map_map, encodeCNFW_map]
    congr 1
    rw [List.map_map]
    apply List.map_congr_left
    intro u _
    dsimp only [Function.comp_def, rrefExistRowW]
    rw [hcnt, natRangeW_eq_fin, pairListMapW_encode, List.map_map]
    let c : Clause (refVarCount n F.length s) := (List.finRange cnt).map fun x => ⟨fvar u x, true⟩
    have hidx : refClauseIndices c = [u] := by
      dsimp only [c, refClauseIndices]
      rw [List.map_map]
      have hmap : ((fun lt : Lit (refVarCount n F.length s) => refMentionIndex lt.var) ∘
          (fun x => (⟨fvar u x, true⟩ : Lit (refVarCount n F.length s)))) = fun _ => u := by
        funext x; exact hment u x
      rw [hmap]
      exact dedup_map_const _ (by simp [hne]) u
    have hrel := rel1W_rctx hc c u hidx
    dsimp only [c] at hrel
    rw [List.map_map] at hrel
    rw [← hrel]
    congr 1
    apply congrArg encodePairList
    apply List.map_congr_left
    intro x _
    dsimp only [Function.comp_def]
    rw [fstWord_pairWord, sndWord_pairWord, hslot u x]
  rcases k with ⟨kv, hkv⟩
  rcases kv with _ | _ | _ | _ | _
  · have href : refBlock F s hs ⟨(⟨0, hkv⟩ : Fin 4).val, by omega⟩ =
        (List.finRange s).map fun u => (List.finRange (n + 1)).map fun i => ⟨refVarV u i, true⟩ :=
      rfl
    rw [href, show (⟨0, hkv⟩ : Fin 4) = 0 from rfl]
    exact hrow_ex (Nat.succ_ne_zero _) (fun u i => refVarV u i)
      (by dsimp only [slotCnt]; rw [hc.hn]; simp [unary, List.replicate_succ])
      (slotVar_rctx_0 hc) refMentionIndex_refVarV
  · have href : refBlock F s hs ⟨(⟨0 + 1, hkv⟩ : Fin 4).val, by omega⟩ =
        (List.finRange s).map fun u =>
          (List.finRange (F.length + 1)).map fun j => ⟨refVarI u j, true⟩ := rfl
    rw [href, show (⟨0 + 1, hkv⟩ : Fin 4) = 1 from rfl]
    exact hrow_ex (Nat.succ_ne_zero _) (fun u j => refVarI u j)
      (by dsimp only [slotCnt]; rw [hc.hm]; simp [unary, List.replicate_succ])
      (slotVar_rctx_1 hc) refMentionIndex_refVarI
  · have href : refBlock F s hs ⟨(⟨0 + 1 + 1, hkv⟩ : Fin 4).val, by omega⟩ =
        (List.finRange s).map fun u => (List.finRange (s + 1)).map fun v => ⟨refVarL u v, true⟩ :=
      rfl
    rw [href, show (⟨0 + 1 + 1, hkv⟩ : Fin 4) = 2 from rfl]
    exact hrow_ex (Nat.succ_ne_zero _) (fun u v => refVarL u v)
      (by dsimp only [slotCnt]; rw [hc.hS]; simp [unary, List.replicate_succ])
      (slotVar_rctx_2 hc) refMentionIndex_refVarL
  · have href : refBlock F s hs ⟨(⟨0 + 1 + 1 + 1, hkv⟩ : Fin 4).val, by omega⟩ =
        (List.finRange s).map fun u => (List.finRange (s + 1)).map fun v => ⟨refVarR u v, true⟩ :=
      rfl
    rw [href, show (⟨0 + 1 + 1 + 1, hkv⟩ : Fin 4) = 3 from rfl]
    exact hrow_ex (Nat.succ_ne_zero _) (fun u v => refVarR u v)
      (by dsimp only [slotCnt]; rw [hc.hS]; simp [unary, List.replicate_succ])
      (slotVar_rctx_3 hc) refMentionIndex_refVarR
  · omega

private theorem pairListFlatMapW_encode_mem (g : BWord → BWord → BWord)
    (gs : BWord → List BWord) (u : BWord) (xs : List BWord)
    (hg : ∀ item ∈ xs, g item u = encodePairList (gs item)) :
    pairListFlatMapW g (encodePairList xs) u = encodePairList (xs.flatMap gs) := by
  dsimp only [pairListFlatMapW]
  rw [pairListReverseW_encode, pairListStateFoldl_encode]
  have hgen : ∀ (as bs : List BWord), (∀ item ∈ as, g item u = encodePairList (gs item)) →
      as.foldl (fun st item => pairListConcatW (g item u) st) (encodePairList bs) =
        encodePairList ((as.reverse.flatMap gs) ++ bs) := by
    intro as
    induction as with
    | nil => intro bs _; rfl
    | cons a rest ih =>
        intro bs ha
        simp only [List.foldl_cons, List.reverse_cons, List.flatMap_append, List.flatMap_cons,
          List.flatMap_nil, List.append_nil, List.append_assoc]
        rw [ha a (by simp), pairListConcatW_encode]
        exact ih (gs a ++ bs) (fun item hm => ha item (by simp [hm]))
  have h0 := hgen xs.reverse [] (fun item hm => hg item (List.mem_reverse.mp hm))
  simp only [List.reverse_reverse, List.append_nil] at h0
  exact h0

private theorem pairListFlatMapW_flatten_encode (rows : List (List BWord)) :
    pairListFlatMapW (fun x _ => x) (encodePairList (rows.map encodePairList)) [] =
      encodePairList rows.flatten := by
  dsimp only [pairListFlatMapW]
  rw [pairListReverseW_encode, ← List.map_reverse, pairListStateFoldl_encode]
  have hgen : ∀ (as : List (List BWord)) (bs : List BWord),
      (as.map encodePairList).foldl (fun st item => pairListConcatW item st) (encodePairList bs) =
        encodePairList (as.reverse.flatten ++ bs) := by
    intro as
    induction as with
    | nil => intro bs; rfl
    | cons a rest ih =>
        intro bs
        simp only [List.map_cons, List.foldl_cons, List.reverse_cons, List.flatten_append,
          List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
        rw [pairListConcatW_encode]
        exact ih (a ++ bs)
  have h0 := hgen rows.reverse []
  simp only [List.reverse_reverse, List.append_nil] at h0
  exact h0

private theorem rrefUniqueBlockW_eq {n s : Nat} (hs : 0 < s) (F : CNF n) {rctx : BWord}
    (hc : RRefCtxOK F s rctx) (k : Fin 4) :
    rrefUniqueBlockW k rctx =
      encodeCNFW ((refBlock F s hs ⟨4 + k.val, by omega⟩).map relativizeClause) := by
  have hrow_aux : ∀ {cnt : Nat}
      (fvar : Fin s → Fin cnt → Fin (refVarCount n F.length s))
      (hcnt : slotCnt k rctx = unary cnt)
      (hslot : ∀ (u : Fin s) (x : Fin cnt),
        slotVar k rctx (unary u.val) (unary x.val) = unary (fvar u x).val)
      (hment : ∀ (u : Fin s) (x : Fin cnt), refMentionIndex (fvar u x) = u),
      rrefUniqueBlockW k rctx =
        encodeCNFW (((List.finRange s).flatMap fun u =>
          (mkPairs cnt cnt).filterMap fun p =>
            if p.1 ≠ p.2 then some [⟨fvar u p.1, false⟩, ⟨fvar u p.2, false⟩] else none).map
          relativizeClause) := by
    intro cnt fvar hcnt hslot hment
    dsimp only [rrefUniqueBlockW]
    rw [hc.hS, natRangeW_eq_fin]
    have hm1 := pairListFlatMapW_encode_mem (rrefUniqueRowW k)
      (fun uW => (mkPairs cnt cnt).flatMap fun p =>
        if p.1 ≠ p.2 then
          [rel1W rctx uW (pairWord (litW false (slotVar k rctx uW (unary p.1.val)))
            (pairWord (litW false (slotVar k rctx uW (unary p.2.val))) []))]
        else [])
      rctx ((List.finRange s).map fun u => unary u.val) (fun uW huW => by
        simp only [List.mem_map, List.mem_finRange, true_and] at huW
        rcases huW with ⟨u, rfl⟩
        dsimp only [rrefUniqueRowW]
        rw [hcnt, mkPairsW_eq]
        rw [pairListFlatMapW_encode_mem (rrefUniquePairW k)
          (fun pW => if fstWord pW == sndWord pW then []
            else [rel1W rctx (unary u.val)
              (pairWord (litW false (slotVar k rctx (unary u.val) (fstWord pW)))
                (pairWord (litW false (slotVar k rctx (unary u.val) (sndWord pW))) []))])
          (pairWord rctx (unary u.val))
          ((mkPairs cnt cnt).map fun p => pairWord (unary p.1.val) (unary p.2.val))
          (fun pW _ => by
            dsimp only [rrefUniquePairW]
            rw [fstWord_pairWord, sndWord_pairWord]
            split_ifs <;> rfl)]
        rw [List.flatMap_map]
        congr 1
        apply List.flatMap_congr
        intro p _
        rw [fstWord_pairWord, sndWord_pairWord, beq_unary_fin_eq]
        by_cases hp : p.1 = p.2 <;> simp [hp])
    rw [hm1, List.flatMap_map, encodeCNFW_map]
    rw [List.map_flatMap]
    congr 1
    apply List.flatMap_congr
    intro u _
    rw [filterMap_if_some_eq_flatMap, List.map_flatMap]
    apply List.flatMap_congr
    intro p _
    by_cases hp : p.1 = p.2
    · simp [hp]
    · simp only [ne_eq, hp, not_false_eq_true, ↓reduceIte, List.map_cons, List.map_nil]
      congr 1
      let c : Clause (refVarCount n F.length s) := [⟨fvar u p.1, false⟩, ⟨fvar u p.2, false⟩]
      have hidx : refClauseIndices c = [u] := by
        dsimp only [c, refClauseIndices]
        simp only [List.map_cons, List.map_nil, hment u p.1, hment u p.2]
        simp [List.dedup_cons_of_mem, List.dedup_cons_of_notMem]
      have hrel := rel1W_rctx hc c u hidx
      dsimp only [c] at hrel
      simp only [List.map_cons, List.map_nil, encodePairList] at hrel
      rw [← hrel, hslot u p.1, hslot u p.2]
  rcases k with ⟨kv, hkv⟩
  rcases kv with _ | _ | _ | _ | _
  · have href : refBlock F s hs ⟨4 + (⟨0, hkv⟩ : Fin 4).val, by omega⟩ =
        (List.finRange s).flatMap fun u => (mkPairs (n + 1) (n + 1)).filterMap fun p =>
          if p.1 ≠ p.2 then some [⟨refVarV u p.1, false⟩, ⟨refVarV u p.2, false⟩] else none :=
      rfl
    rw [href]
    exact hrow_aux refVarV
      (by change true :: rctxN _ = _; rw [hc.hn]; simp [unary, List.replicate_succ])
      (slotVar_rctx_0 hc) refMentionIndex_refVarV
  · have href : refBlock F s hs ⟨4 + (⟨0 + 1, hkv⟩ : Fin 4).val, by omega⟩ =
        (List.finRange s).flatMap fun u => (mkPairs (F.length + 1) (F.length + 1)).filterMap fun p =>
          if p.1 ≠ p.2 then some [⟨refVarI u p.1, false⟩, ⟨refVarI u p.2, false⟩] else none :=
      rfl
    rw [href]
    exact hrow_aux refVarI
      (by change true :: rctxM _ = _; rw [hc.hm]; simp [unary, List.replicate_succ])
      (slotVar_rctx_1 hc) refMentionIndex_refVarI
  · have href : refBlock F s hs ⟨4 + (⟨0 + 1 + 1, hkv⟩ : Fin 4).val, by omega⟩ =
        (List.finRange s).flatMap fun u => (mkPairs (s + 1) (s + 1)).filterMap fun p =>
          if p.1 ≠ p.2 then some [⟨refVarL u p.1, false⟩, ⟨refVarL u p.2, false⟩] else none :=
      rfl
    rw [href]
    exact hrow_aux refVarL
      (by change true :: rctxS _ = _; rw [hc.hS]; simp [unary, List.replicate_succ])
      (slotVar_rctx_2 hc) refMentionIndex_refVarL
  · have href : refBlock F s hs ⟨4 + (⟨0 + 1 + 1 + 1, hkv⟩ : Fin 4).val, by omega⟩ =
        (List.finRange s).flatMap fun u => (mkPairs (s + 1) (s + 1)).filterMap fun p =>
          if p.1 ≠ p.2 then some [⟨refVarR u p.1, false⟩, ⟨refVarR u p.2, false⟩] else none :=
      rfl
    rw [href]
    exact hrow_aux refVarR
      (by change true :: rctxS _ = _; rw [hc.hS]; simp [unary, List.replicate_succ])
      (slotVar_rctx_3 hc) refMentionIndex_refVarR
  · omega

private theorem rrefInitPairW_eq_aux {n s : Nat} (hs : 0 < s) (F : CNF n) {rctx : BWord}
    (hc : RRefCtxOK F s rctx) (b : Bool) (k₁ k₂ : Fin 4) (blk : Fin 21)
    {c₁ c₂ : Nat}
    (f₁ : Fin s → Fin c₁ → Fin (refVarCount n F.length s))
    (f₂ : Fin s → Fin c₂ → Fin (refVarCount n F.length s))
    (z₁ : Fin c₁) (z₂ : Fin c₂) (_hz₁ : z₁.val = 0) (_hz₂ : z₂.val = 0)
    (href : refBlock F s hs blk =
      (List.finRange s).map fun u => [⟨f₁ u z₁, b⟩, ⟨f₂ u z₂, b⟩])
    (hs₁ : ∀ u : Fin s, slotVar k₁ rctx (unary u.val) [false] = unary (f₁ u z₁).val)
    (hs₂ : ∀ u : Fin s, slotVar k₂ rctx (unary u.val) [false] = unary (f₂ u z₂).val)
    (hm₁ : ∀ u : Fin s, refMentionIndex (f₁ u z₁) = u)
    (hm₂ : ∀ u : Fin s, refMentionIndex (f₂ u z₂) = u) :
    rrefInitPairW b k₁ k₂ rctx =
      encodeCNFW ((refBlock F s hs blk).map relativizeClause) := by
  rw [href, encodeCNFW_map, List.map_map]
  dsimp only [rrefInitPairW]
  rw [hc.hS, natRangeW_eq_fin, pairListMapW_encode, List.map_map]
  congr 1
  apply List.map_congr_left
  intro u _
  dsimp only [rrefInitPairRowW, Function.comp_def]
  let c : Clause (refVarCount n F.length s) := [⟨f₁ u z₁, b⟩, ⟨f₂ u z₂, b⟩]
  have hidx : refClauseIndices c = [u] := by
    dsimp only [c, refClauseIndices]
    simp [hm₁ u, hm₂ u, List.dedup_cons_of_mem, List.dedup_cons_of_notMem]
  have hrel := rel1W_rctx hc c u hidx
  dsimp only [c] at hrel
  simp only [List.map_cons, List.map_nil, encodePairList] at hrel
  rw [← hrel, hs₁ u, hs₂ u]

private theorem rrefInitPairW_eq_8 {n s : Nat} (hs : 0 < s) (F : CNF n) {rctx : BWord}
    (hc : RRefCtxOK F s rctx) :
    rrefInitPairW false 1 0 rctx =
      encodeCNFW ((refBlock F s hs ⟨8, by omega⟩).map relativizeClause) :=
  rrefInitPairW_eq_aux hs F hc false 1 0 ⟨8, by omega⟩ refVarI refVarV 0 0 rfl rfl rfl
    (fun u => by simpa [unary, rrefVarI, liftRefVar] using slotVar_rctx_1 hc u 0)
    (fun u => by simpa [unary, rrefVarV, liftRefVar] using slotVar_rctx_0 hc u 0)
    (fun u => refMentionIndex_refVarI u 0) (fun u => refMentionIndex_refVarV u 0)

private theorem rrefInitPairW_eq_9 {n s : Nat} (hs : 0 < s) (F : CNF n) {rctx : BWord}
    (hc : RRefCtxOK F s rctx) :
    rrefInitPairW true 1 0 rctx =
      encodeCNFW ((refBlock F s hs ⟨9, by omega⟩).map relativizeClause) :=
  rrefInitPairW_eq_aux hs F hc true 1 0 ⟨9, by omega⟩ refVarI refVarV 0 0 rfl rfl rfl
    (fun u => by simpa [unary, rrefVarI, liftRefVar] using slotVar_rctx_1 hc u 0)
    (fun u => by simpa [unary, rrefVarV, liftRefVar] using slotVar_rctx_0 hc u 0)
    (fun u => refMentionIndex_refVarI u 0) (fun u => refMentionIndex_refVarV u 0)

private theorem rrefInitPairW_eq_10 {n s : Nat} (hs : 0 < s) (F : CNF n) {rctx : BWord}
    (hc : RRefCtxOK F s rctx) :
    rrefInitPairW false 1 2 rctx =
      encodeCNFW ((refBlock F s hs ⟨10, by omega⟩).map relativizeClause) :=
  rrefInitPairW_eq_aux hs F hc false 1 2 ⟨10, by omega⟩ refVarI refVarL 0 0 rfl rfl rfl
    (fun u => by simpa [unary, rrefVarI, liftRefVar] using slotVar_rctx_1 hc u 0)
    (fun u => by simpa [unary, rrefVarL, liftRefVar] using slotVar_rctx_2 hc u 0)
    (fun u => refMentionIndex_refVarI u 0) (fun u => refMentionIndex_refVarL u 0)

private theorem rrefInitPairW_eq_11 {n s : Nat} (hs : 0 < s) (F : CNF n) {rctx : BWord}
    (hc : RRefCtxOK F s rctx) :
    rrefInitPairW false 1 3 rctx =
      encodeCNFW ((refBlock F s hs ⟨11, by omega⟩).map relativizeClause) :=
  rrefInitPairW_eq_aux hs F hc false 1 3 ⟨11, by omega⟩ refVarI refVarR 0 0 rfl rfl rfl
    (fun u => by simpa [unary, rrefVarI, liftRefVar] using slotVar_rctx_1 hc u 0)
    (fun u => by simpa [unary, rrefVarR, liftRefVar] using slotVar_rctx_3 hc u 0)
    (fun u => refMentionIndex_refVarI u 0) (fun u => refMentionIndex_refVarR u 0)

private theorem rrefLeBlockW_eq_aux {n s : Nat} (hs : 0 < s) (F : CNF n) {rctx : BWord}
    (hc : RRefCtxOK F s rctx) (k : Fin 4) (blk : Fin 21)
    (f : Fin s → Fin (s + 1) → Fin (refVarCount n F.length s))
    (href : refBlock F s hs blk = (mkPairs s s).filterMap fun p =>
      if p.1.val ≤ p.2.val then some [⟨f p.1 ⟨p.2.val + 1, by omega⟩, false⟩] else none)
    (hslot : ∀ u v, slotVar k rctx (unary u.val) (unary v.val) = unary (f u v).val)
    (hment : ∀ u v, refMentionIndex (f u v) = u) :
    rrefLeBlockW k rctx =
      encodeCNFW ((refBlock F s hs blk).map relativizeClause) := by
  rw [href, encodeCNFW_map]
  dsimp only [rrefLeBlockW]
  rw [hc.hS, mkPairsW_eq]
  rw [pairListFlatMapW_encode_mem (rrefLeStepW k)
    (fun uvW => if unaryLeW (fstWord uvW) (sndWord uvW) then
      [rel1W rctx (fstWord uvW)
        (pairWord (litW false (slotVar k rctx (fstWord uvW) (true :: sndWord uvW))) [])]
    else [])
    rctx ((mkPairs s s).map fun p => pairWord (unary p.1.val) (unary p.2.val))
    (fun uvW _ => by dsimp only [rrefLeStepW]; split_ifs <;> rfl)]
  rw [filterMap_if_some_eq_flatMap, List.map_flatMap, List.flatMap_map]
  congr 1
  apply List.flatMap_congr
  intro uv _
  rw [fstWord_pairWord, sndWord_pairWord, unaryLeW_eq]
  by_cases hle : uv.1.val ≤ uv.2.val
  · simp only [hle, decide_true, ↓reduceIte, List.map_cons, List.map_nil]
    congr 1
    let c : Clause (refVarCount n F.length s) := [⟨f uv.1 ⟨uv.2.val + 1, by omega⟩, false⟩]
    have hidx : refClauseIndices c = [uv.1] := by
      dsimp only [c, refClauseIndices]; simp [hment, List.dedup_cons_of_notMem]
    have hrel := rel1W_rctx hc c uv.1 hidx
    dsimp only [c] at hrel
    simp only [List.map_cons, List.map_nil, encodePairList] at hrel
    rw [← hrel,
      show true :: unary uv.2.val = unary (uv.2.val + 1) by simp [unary, List.replicate_succ],
      hslot uv.1 ⟨uv.2.val + 1, by omega⟩]
  · simp [hle]

private theorem rrefLeBlockW_eq_12 {n s : Nat} (hs : 0 < s) (F : CNF n) {rctx : BWord}
    (hc : RRefCtxOK F s rctx) :
    rrefLeBlockW 2 rctx =
      encodeCNFW ((refBlock F s hs ⟨12, by omega⟩).map relativizeClause) :=
  rrefLeBlockW_eq_aux hs F hc 2 ⟨12, by omega⟩ refVarL rfl
    (slotVar_rctx_2 hc) refMentionIndex_refVarL

private theorem rrefLeBlockW_eq_13 {n s : Nat} (hs : 0 < s) (F : CNF n) {rctx : BWord}
    (hc : RRefCtxOK F s rctx) :
    rrefLeBlockW 3 rctx =
      encodeCNFW ((refBlock F s hs ⟨13, by omega⟩).map relativizeClause) :=
  rrefLeBlockW_eq_aux hs F hc 3 ⟨13, by omega⟩ refVarR rfl
    (slotVar_rctx_3 hc) refMentionIndex_refVarR

private theorem rrefProp1BlockW_eq_aux {n s : Nat} (hs : 0 < s) (F : CNF n) {rctx : BWord}
    (hc : RRefCtxOK F s rctx) (k : Fin 4) (b : Bool) (blk : Fin 21)
    (f : Fin s → Fin (s + 1) → Fin (refVarCount n F.length s))
    (href : refBlock F s hs blk = (mkPairs s s).flatMap fun uv =>
      (List.finRange n).map fun i =>
        [⟨f uv.1 ⟨uv.2.val + 1, by omega⟩, false⟩,
          ⟨refVarV uv.1 ⟨i.val + 1, by omega⟩, false⟩,
          ⟨refVarD uv.2 i b, true⟩])
    (hslot : ∀ u v, slotVar k rctx (unary u.val) (unary v.val) = unary (f u v).val)
    (hment : ∀ u v, refMentionIndex (f u v) = u) :
    rrefProp1BlockW k b rctx =
      encodeCNFW ((refBlock F s hs blk).map relativizeClause) := by
  rw [href, encodeCNFW_map]
  dsimp only [rrefProp1BlockW]
  rw [hc.hS, mkPairsW_eq]
  rw [pairListFlatMapW_encode_mem (rrefProp1RowW k b)
    (fun uvW => (List.finRange n).map fun i =>
      rrefProp1StepW k b (unary i.val) (pairWord rctx uvW))
    rctx ((mkPairs s s).map fun p => pairWord (unary p.1.val) (unary p.2.val))
    (fun uvW _ => by
      dsimp only [rrefProp1RowW]
      rw [hc.hn, natRangeW_eq_fin, pairListMapW_encode, List.map_map]
      rfl)]
  rw [List.flatMap_map, List.map_flatMap]
  congr 1
  apply List.flatMap_congr
  intro uv _
  rw [List.map_map]
  apply List.map_congr_left
  intro i _
  dsimp only [rrefProp1StepW, Function.comp_def]
  rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord]
  let c : Clause (refVarCount n F.length s) :=
    [⟨f uv.1 ⟨uv.2.val + 1, by omega⟩, false⟩,
      ⟨refVarV (m := F.length) uv.1 ⟨i.val + 1, by omega⟩, false⟩,
      ⟨refVarD (m := F.length) uv.2 i b, true⟩]
  have hidx : refClauseIndices c = if uv.1 = uv.2 then [uv.1] else [uv.1, uv.2] := by
    dsimp only [c, refClauseIndices]
    simp only [List.map_cons, List.map_nil, hment, refMentionIndex_refVarV, refMentionIndex_refVarD]
    exact dedup_uuv uv.1 uv.2
  have hrel := rel2W_rctx hc c uv.1 uv.2 hidx
  dsimp only [c] at hrel
  simp only [List.map_cons, List.map_nil, encodePairList] at hrel
  rw [← hrel,
    show true :: unary uv.2.val = unary (uv.2.val + 1) by simp [unary, List.replicate_succ],
    show true :: unary i.val = unary (i.val + 1) by simp [unary, List.replicate_succ],
    hslot uv.1 ⟨uv.2.val + 1, by omega⟩,
    varVW_rctx hc uv.1 ⟨i.val + 1, by omega⟩,
    varDW_rctx hc uv.2 i b]
  rfl

private theorem rrefProp1BlockW_eq_14 {n s : Nat} (hs : 0 < s) (F : CNF n) {rctx : BWord}
    (hc : RRefCtxOK F s rctx) :
    rrefProp1BlockW 2 false rctx =
      encodeCNFW ((refBlock F s hs ⟨14, by omega⟩).map relativizeClause) :=
  rrefProp1BlockW_eq_aux hs F hc 2 false ⟨14, by omega⟩ refVarL rfl
    (slotVar_rctx_2 hc) refMentionIndex_refVarL

private theorem rrefProp1BlockW_eq_15 {n s : Nat} (hs : 0 < s) (F : CNF n) {rctx : BWord}
    (hc : RRefCtxOK F s rctx) :
    rrefProp1BlockW 3 true rctx =
      encodeCNFW ((refBlock F s hs ⟨15, by omega⟩).map relativizeClause) :=
  rrefProp1BlockW_eq_aux hs F hc 3 true ⟨15, by omega⟩ refVarR rfl
    (slotVar_rctx_3 hc) refMentionIndex_refVarR

private theorem rrefProp2BlockW_eq_aux {n s : Nat} (hs : 0 < s) (F : CNF n) {rctx : BWord}
    (hc : RRefCtxOK F s rctx) (k : Fin 4) (blk : Fin 21)
    (f : Fin s → Fin (s + 1) → Fin (refVarCount n F.length s))
    (href : refBlock F s hs blk = (mkPairs s s).flatMap fun uv =>
      (mkPairs n n).flatMap fun ii' =>
        if ii'.1 ≠ ii'.2 then
          [false, true].map fun b =>
            [⟨f uv.1 ⟨uv.2.val + 1, by omega⟩, false⟩,
              ⟨refVarV uv.1 ⟨ii'.1.val + 1, by omega⟩, false⟩,
              ⟨refVarD uv.2 ii'.2 b, false⟩, ⟨refVarD uv.1 ii'.2 b, true⟩]
        else [])
    (hslot : ∀ u v, slotVar k rctx (unary u.val) (unary v.val) = unary (f u v).val)
    (hment : ∀ u v, refMentionIndex (f u v) = u) :
    rrefProp2BlockW k rctx =
      encodeCNFW ((refBlock F s hs blk).map relativizeClause) := by
  rw [href, encodeCNFW_map]
  dsimp only [rrefProp2BlockW]
  rw [hc.hS, mkPairsW_eq]
  rw [pairListFlatMapW_encode_mem (rrefProp2RowW k)
    (fun uvW => (mkPairs n n).flatMap fun ii' =>
      if ii'.1 ≠ ii'.2 then
        [false, true].map fun b =>
          rrefProp2OneW k b (pairWord (unary ii'.1.val) (unary ii'.2.val)) (pairWord rctx uvW)
      else [])
    rctx ((mkPairs s s).map fun p => pairWord (unary p.1.val) (unary p.2.val))
    (fun uvW _ => by
      dsimp only [rrefProp2RowW]
      rw [hc.hn, mkPairsW_eq]
      rw [pairListFlatMapW_encode_mem (rrefProp2PairW k)
        (fun ii'W => if fstWord ii'W == sndWord ii'W then []
          else [rrefProp2OneW k false ii'W (pairWord rctx uvW),
            rrefProp2OneW k true ii'W (pairWord rctx uvW)])
        (pairWord rctx uvW)
        ((mkPairs n n).map fun p => pairWord (unary p.1.val) (unary p.2.val))
        (fun ii'W _ => by dsimp only [rrefProp2PairW]; split_ifs <;> rfl)]
      rw [List.flatMap_map]
      congr 1
      apply List.flatMap_congr
      intro ii' _
      rw [fstWord_pairWord, sndWord_pairWord, beq_unary_fin_eq]
      by_cases hii : ii'.1 = ii'.2 <;> simp [hii])]
  rw [List.flatMap_map, List.map_flatMap]
  congr 1
  apply List.flatMap_congr
  intro uv _
  rw [List.map_flatMap]
  apply List.flatMap_congr
  intro ii' _
  by_cases hii : ii'.1 = ii'.2
  · simp [hii]
  · simp only [ne_eq, hii, not_false_eq_true, ↓reduceIte, List.map_cons, List.map_nil]
    have hone : ∀ (b : Bool),
        rrefProp2OneW k b (pairWord (unary ii'.1.val) (unary ii'.2.val))
          (pairWord rctx (pairWord (unary uv.1.val) (unary uv.2.val))) =
        encodeClauseW (relativizeClause
          ([⟨f uv.1 ⟨uv.2.val + 1, by omega⟩, false⟩,
            ⟨refVarV (m := F.length) uv.1 ⟨ii'.1.val + 1, by omega⟩, false⟩,
            ⟨refVarD (m := F.length) uv.2 ii'.2 b, false⟩,
            ⟨refVarD (m := F.length) uv.1 ii'.2 b, true⟩] :
            Clause (refVarCount n F.length s))) := by
      intro b
      dsimp only [rrefProp2OneW]
      rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord,
        fstWord_pairWord, sndWord_pairWord]
      let c : Clause (refVarCount n F.length s) :=
        [⟨f uv.1 ⟨uv.2.val + 1, by omega⟩, false⟩,
          ⟨refVarV (m := F.length) uv.1 ⟨ii'.1.val + 1, by omega⟩, false⟩,
          ⟨refVarD (m := F.length) uv.2 ii'.2 b, false⟩,
          ⟨refVarD (m := F.length) uv.1 ii'.2 b, true⟩]
      have hidx : refClauseIndices c = if uv.2 = uv.1 then [uv.2] else [uv.2, uv.1] := by
        dsimp only [c, refClauseIndices]
        simp only [List.map_cons, List.map_nil, hment, refMentionIndex_refVarV,
          refMentionIndex_refVarD]
        rw [dedup_uuvu uv.1 uv.2]
        by_cases huv : uv.1 = uv.2 <;> simp [huv, eq_comm]
      have hrel := rel2W_rctx hc c uv.2 uv.1 hidx
      dsimp only [c] at hrel
      simp only [List.map_cons, List.map_nil, encodePairList] at hrel
      rw [← hrel,
        show true :: unary uv.2.val = unary (uv.2.val + 1) by simp [unary, List.replicate_succ],
        show true :: unary ii'.1.val = unary (ii'.1.val + 1) by simp [unary, List.replicate_succ],
        hslot uv.1 ⟨uv.2.val + 1, by omega⟩,
        varVW_rctx hc uv.1 ⟨ii'.1.val + 1, by omega⟩,
        varDW_rctx hc uv.2 ii'.2 b,
        varDW_rctx hc uv.1 ii'.2 b]
      rfl
    rw [hone false, hone true]

private theorem rrefProp2BlockW_eq_16 {n s : Nat} (hs : 0 < s) (F : CNF n) {rctx : BWord}
    (hc : RRefCtxOK F s rctx) :
    rrefProp2BlockW 2 rctx =
      encodeCNFW ((refBlock F s hs ⟨16, by omega⟩).map relativizeClause) :=
  rrefProp2BlockW_eq_aux hs F hc 2 ⟨16, by omega⟩ refVarL rfl
    (slotVar_rctx_2 hc) refMentionIndex_refVarL

private theorem rrefProp2BlockW_eq_17 {n s : Nat} (hs : 0 < s) (F : CNF n) {rctx : BWord}
    (hc : RRefCtxOK F s rctx) :
    rrefProp2BlockW 3 rctx =
      encodeCNFW ((refBlock F s hs ⟨17, by omega⟩).map relativizeClause) :=
  rrefProp2BlockW_eq_aux hs F hc 3 ⟨17, by omega⟩ refVarR rfl
    (slotVar_rctx_3 hc) refMentionIndex_refVarR

private theorem flatten_map_eq_flatMap {α β : Type} (l : List α) (f : α → List β) :
    (l.map f).flatten = l.flatMap f := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp [ih]

private theorem rrefBlock18W_eq {n s : Nat} (hs : 0 < s) (F : CNF n) {rctx : BWord}
    (hc : RRefCtxOK F s rctx) :
    rrefBlock18W rctx =
      encodeCNFW ((refBlock F s hs ⟨18, by omega⟩).map relativizeClause) := by
  have href : refBlock F s hs ⟨18, by omega⟩ = (List.finRange s).flatMap fun u =>
      (List.finRange F.length).flatMap fun j => (F[j]).map fun lt =>
        [⟨refVarI u ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, false⟩,
          ⟨refVarD u lt.var lt.sign, true⟩] := rfl
  rw [href, encodeCNFW_map]
  have hlit_eq : ∀ (u : Fin s) (j : Fin F.length) (lt : Lit n),
      rrefB18LitW (encodeLitW lt) (pairWord rctx (pairWord (unary u.val) (unary j.val))) =
        encodeClauseW (relativizeClause
          [⟨refVarI (m := F.length) u ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, false⟩,
            ⟨refVarD u lt.var lt.sign, true⟩]) := by
    intro u j lt
    dsimp only [rrefB18LitW, encodeLitW]
    rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord,
      fstWord_pairWord, sndWord_pairWord]
    have hbeq : ([lt.sign] == [true]) = lt.sign := by cases lt.sign <;> rfl
    rw [hbeq]
    let c18 : Clause (refVarCount n F.length s) :=
      [⟨refVarI (n := n) (m := F.length) u ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, false⟩,
        ⟨refVarD (m := F.length) u lt.var lt.sign, true⟩]
    have hidx : refClauseIndices c18 = [u] := by
      dsimp only [c18, refClauseIndices]
      simp [refMentionIndex_refVarI, refMentionIndex_refVarD, List.dedup_cons_of_mem,
        List.dedup_cons_of_notMem]
    have hrel := rel1W_rctx hc c18 u hidx
    dsimp only [c18] at hrel
    simp only [List.map_cons, List.map_nil, encodePairList] at hrel
    rw [← hrel,
      show true :: unary j.val = unary (j.val + 1) by simp [unary, List.replicate_succ],
      varIW_rctx hc u ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩,
      varDW_rctx hc u lt.var lt.sign]
    rfl
  let rowWords : Fin s → List BWord := fun u =>
    (List.finRange F.length).flatMap fun j => (F[j]).map fun lt =>
      encodeClauseW (relativizeClause
        ([⟨refVarI (n := n) (m := F.length) u ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, false⟩,
          ⟨refVarD (m := F.length) u lt.var lt.sign, true⟩] :
          Clause (refVarCount n F.length s)))
  have hrow_eq : ∀ (u : Fin s),
      rrefB18RowW (unary u.val) rctx = encodePairList (rowWords u) := by
    intro u
    dsimp only [rrefB18RowW, rowWords]
    rw [hc.hCNF]
    dsimp only [encodeCNFW]
    rw [pairListStateFoldl_encode]
    have hgen : ∀ (d k : Nat) (hk : k + d = F.length) (acc : List BWord),
        ((F.drop k).map encodeClauseW).foldl
          (fun st item => rrefB18StepW item st (pairWord rctx (unary u.val)))
          (pairWord (unary k) (encodePairList acc)) =
        pairWord (unary F.length)
          (encodePairList (((List.finRange F.length).drop k).reverse.map
            (fun j => encodePairList ((F[j]).map fun lt =>
              encodeClauseW (relativizeClause
                ([⟨refVarI (n := n) (m := F.length) u ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩,
                    false⟩,
                  ⟨refVarD (m := F.length) u lt.var lt.sign, true⟩] :
                  Clause (refVarCount n F.length s))))) ++ acc)) := by
      intro d
      induction d with
      | zero =>
          intro k hk acc
          have hkf : k = F.length := by omega
          subst hkf
          rw [List.drop_of_length_le (le_refl F.length)]
          have hfinDrop : (List.finRange F.length).drop F.length = [] :=
            List.drop_of_length_le (by simp)
          rw [hfinDrop]
          simp
      | succ d ih =>
          intro k hk acc
          have hklt : k < F.length := by omega
          have hkfin : k < (List.finRange F.length).length := by simpa using hklt
          rw [List.drop_eq_getElem_cons hklt, List.map_cons, List.foldl_cons]
          have hstep : rrefB18StepW (encodeClauseW F[k]) (pairWord (unary k) (encodePairList acc))
              (pairWord rctx (unary u.val)) =
              pairWord (unary (k + 1))
                (encodePairList (encodePairList ((F[k]).map fun lt =>
                  encodeClauseW (relativizeClause
                    ([⟨refVarI (n := n) (m := F.length) u ⟨k + 1, Nat.succ_lt_succ hklt⟩,
                        false⟩,
                      ⟨refVarD (m := F.length) u lt.var lt.sign, true⟩] :
                      Clause (refVarCount n F.length s)))) :: acc)) := by
            dsimp only [rrefB18StepW]
            rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord,
              show true :: unary k = unary (k + 1) by simp [unary, List.replicate_succ]]
            dsimp only [encodeClauseW]
            rw [pairListMapW_encode, List.map_map]
            congr 1
            simp only [encodePairList]
            congr 2
            apply List.map_congr_left
            intro lt _
            exact hlit_eq u ⟨k, hklt⟩ lt
          rw [hstep, ih (k + 1) (by omega)]
          rw [List.drop_eq_getElem_cons hkfin, List.getElem_finRange]
          simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
            List.append_assoc, List.cons_append, List.nil_append]
          rfl
    have h0 := hgen F.length 0 (Nat.zero_add _) []
    simp only [List.drop_zero, List.append_nil] at h0
    have hinit : pairWord ([false] : BWord) ([] : BWord) =
        pairWord (unary 0) (encodePairList []) := rfl
    have hcomp : ((List.finRange F.length).map fun j =>
          encodePairList ((F[j]).map fun lt =>
            encodeClauseW (relativizeClause
              ([⟨refVarI (n := n) (m := F.length) u ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, false⟩,
                ⟨refVarD (m := F.length) u lt.var lt.sign, true⟩] :
                Clause (refVarCount n F.length s))))) =
        ((List.finRange F.length).map fun j =>
          ((F[j]).map fun lt =>
            encodeClauseW (relativizeClause
              ([⟨refVarI (n := n) (m := F.length) u ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, false⟩,
                ⟨refVarD (m := F.length) u lt.var lt.sign, true⟩] :
                Clause (refVarCount n F.length s))))).map encodePairList := by
      rw [List.map_map]; rfl
    rw [hinit, h0, sndWord_pairWord, pairListReverseW_encode, ← List.map_reverse,
      List.reverse_reverse, hcomp, pairListFlatMapW_flatten_encode, flatten_map_eq_flatMap]
  dsimp only [rrefBlock18W]
  rw [hc.hS, natRangeW_eq_fin]
  rw [pairListFlatMapW_encode_mem rrefB18RowW
    (fun uW => if hu : uW.length - 1 < s then rowWords ⟨uW.length - 1, hu⟩ else [])
    rctx ((List.finRange s).map fun u => unary u.val) (fun uW huW => by
      simp only [List.mem_map, List.mem_finRange, true_and] at huW
      rcases huW with ⟨u, rfl⟩
      rw [hrow_eq u]
      have hlen : (unary u.val).length - 1 = u.val := by simp [unary_length]
      have hu' : (unary u.val).length - 1 < s := by rw [hlen]; exact u.isLt
      simp only [hu', ↓reduceDIte]
      have hf : (⟨(unary u.val).length - 1, hu'⟩ : Fin s) = u := Fin.ext hlen
      rw [hf])]
  rw [List.flatMap_map, List.map_flatMap]
  congr 1
  apply List.flatMap_congr
  intro u _
  have hlen : (unary u.val).length - 1 = u.val := by simp [unary_length]
  have hu' : (unary u.val).length - 1 < s := by rw [hlen]; exact u.isLt
  have hf : (⟨(unary u.val).length - 1, hu'⟩ : Fin s) = u := Fin.ext hlen
  simp only [hu', ↓reduceDIte, hf, rowWords]
  rw [List.map_flatMap]
  apply List.flatMap_congr
  intro j _
  rw [List.map_map]
  rfl

private theorem rrefBlock19W_eq {n s : Nat} (hs : 0 < s) (F : CNF n) {rctx : BWord}
    (hc : RRefCtxOK F s rctx) :
    rrefBlock19W rctx =
      encodeCNFW ((refBlock F s hs ⟨19, by omega⟩).map relativizeClause) := by
  have href : refBlock F s hs ⟨19, by omega⟩ = (List.finRange s).flatMap fun u =>
      (List.finRange n).map fun i =>
        [⟨refVarD u i false, false⟩, ⟨refVarD u i true, false⟩] := rfl
  rw [href, encodeCNFW_map]
  dsimp only [rrefBlock19W]
  rw [hc.hS, natRangeW_eq_fin]
  rw [pairListFlatMapW_encode_mem rrefB19RowW
    (fun uW => (List.finRange n).map fun i => rrefB19StepW (unary i.val) (pairWord rctx uW))
    rctx ((List.finRange s).map fun u => unary u.val) (fun uW _ => by
      dsimp only [rrefB19RowW]
      rw [hc.hn, natRangeW_eq_fin, pairListMapW_encode, List.map_map]
      rfl)]
  rw [List.flatMap_map, List.map_flatMap]
  congr 1
  apply List.flatMap_congr
  intro u _
  rw [List.map_map]
  apply List.map_congr_left
  intro i _
  dsimp only [rrefB19StepW, Function.comp_def]
  rw [fstWord_pairWord, sndWord_pairWord]
  let c19 : Clause (refVarCount n F.length s) :=
    [⟨refVarD (m := F.length) u i false, false⟩, ⟨refVarD (m := F.length) u i true, false⟩]
  have hidx : refClauseIndices c19 = [u] := by
    dsimp only [c19, refClauseIndices]
    simp [refMentionIndex_refVarD, List.dedup_cons_of_mem, List.dedup_cons_of_notMem]
  have hrel := rel1W_rctx hc c19 u hidx
  dsimp only [c19] at hrel
  simp only [List.map_cons, List.map_nil, encodePairList] at hrel
  rw [← hrel, varDW_rctx hc u i false, varDW_rctx hc u i true]
  rfl

private theorem unaryPredW_pos {s : Nat} (hs : 0 < s) : unaryPredW (unary s) = unary (s - 1) := by
  cases s with
  | zero => exact absurd hs (Nat.lt_irrefl 0)
  | succ m => simp [unaryPredW, unary, List.replicate_succ]

private theorem rrefBlock20W_eq {n s : Nat} (hs : 0 < s) (F : CNF n) {rctx : BWord}
    (hc : RRefCtxOK F s rctx) :
    rrefBlock20W rctx =
      encodeCNFW ((refBlock F s hs ⟨20, by omega⟩).map relativizeClause) := by
  let lastU : Fin s := ⟨s - 1, Nat.sub_lt hs Nat.zero_lt_one⟩
  have href : refBlock F s hs ⟨20, by omega⟩ = (List.finRange n).flatMap fun i =>
      [false, true].map fun b => [⟨refVarD lastU i b, false⟩] := rfl
  rw [href, encodeCNFW_map]
  dsimp only [rrefBlock20W]
  rw [hc.hn, natRangeW_eq_fin]
  rw [pairListFlatMapW_encode_mem rrefB20PairW
    (fun iW => [false, true].map fun b =>
      rel1W rctx (unaryPredW (rctxS rctx))
        (pairWord (litW false (varDW rctx (unaryPredW (rctxS rctx)) iW b)) []))
    rctx ((List.finRange n).map fun i => unary i.val) (fun iW _ => by
      dsimp only [rrefB20PairW]
      rfl)]
  rw [List.flatMap_map, List.map_flatMap]
  congr 1
  apply List.flatMap_congr
  intro i _
  simp only [List.map_cons, List.map_nil]
  rw [hc.hS, unaryPredW_pos hs]
  have hlit : ∀ b : Bool, rel1W rctx (unary (s - 1))
      (pairWord (litW false (varDW rctx (unary (s - 1)) (unary i.val) b)) []) =
      encodeClauseW (relativizeClause [⟨refVarD (m := F.length) lastU i b, false⟩]) := fun b => by
    let c20 : Clause (refVarCount n F.length s) := [⟨refVarD (m := F.length) lastU i b, false⟩]
    have hidx : refClauseIndices c20 = [lastU] := by
      dsimp only [c20, refClauseIndices]; simp [refMentionIndex_refVarD, List.dedup_cons_of_notMem]
    have hrel := rel1W_rctx hc c20 lastU hidx
    dsimp only [c20] at hrel
    simp only [List.map_cons, List.map_nil, encodePairList] at hrel
    rw [← hrel, varDW_rctx hc lastU i b]
    rfl
  rw [hlit false, hlit true]

private theorem rrefA2223W_eq_aux {n s : Nat} (F : CNF n) {rctx : BWord} (hc : RRefCtxOK F s rctx)
    (k : Fin 4) (f : Fin s → Fin (s + 1) → Fin (rrefVarCount n F.length s))
    (hs : ∀ u : Fin s, ∀ j : Fin (s + 1),
      slotVar k rctx (unary u.val) (unary j.val) = unary (f u j).val) :
    rrefA2223W k rctx =
      encodeCNFW ((mkPairs s s).map fun uv =>
        ([⟨rrefVarP (n := n) (m := F.length) uv.1, false⟩,
          ⟨f uv.1 ⟨uv.2.val + 1, by omega⟩, false⟩,
          ⟨rrefVarP (n := n) (m := F.length) uv.2, true⟩] :
          Clause (rrefVarCount n F.length s))) := by
  dsimp only [rrefA2223W]
  rw [hc.hS, mkPairsW_eq, pairListMapW_encode]
  dsimp only [encodeCNFW]
  rw [List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro uv _
  dsimp only [rrefA2223StepW, Function.comp_def, encodeClauseW, encodePairList]
  rw [fstWord_pairWord, sndWord_pairWord,
    show true :: unary uv.2.val = unary (uv.2.val + 1) by simp [unary, List.replicate_succ],
    varPW_rctx hc uv.1, hs uv.1 ⟨uv.2.val + 1, by omega⟩, varPW_rctx hc uv.2]
  rfl

private theorem rrefA2223W_eq_22 {n s : Nat} (F : CNF n) {rctx : BWord}
    (hc : RRefCtxOK F s rctx) :
    rrefA2223W 2 rctx =
      encodeCNFW ((mkPairs s s).map fun uv =>
        ([⟨rrefVarP (n := n) (m := F.length) uv.1, false⟩,
          ⟨rrefVarL (n := n) (m := F.length) uv.1 ⟨uv.2.val + 1, by omega⟩, false⟩,
          ⟨rrefVarP (n := n) (m := F.length) uv.2, true⟩] :
          Clause (rrefVarCount n F.length s))) :=
  rrefA2223W_eq_aux F hc 2 (fun u j => rrefVarL u j) (slotVar_rctx_2 hc)

private theorem rrefA2223W_eq_23 {n s : Nat} (F : CNF n) {rctx : BWord}
    (hc : RRefCtxOK F s rctx) :
    rrefA2223W 3 rctx =
      encodeCNFW ((mkPairs s s).map fun uv =>
        ([⟨rrefVarP (n := n) (m := F.length) uv.1, false⟩,
          ⟨rrefVarR (n := n) (m := F.length) uv.1 ⟨uv.2.val + 1, by omega⟩, false⟩,
          ⟨rrefVarP (n := n) (m := F.length) uv.2, true⟩] :
          Clause (rrefVarCount n F.length s))) :=
  rrefA2223W_eq_aux F hc 3 (fun u j => rrefVarR u j) (slotVar_rctx_3 hc)

private theorem rrefA24W_eq {n s : Nat} (hs : 0 < s) (F : CNF n) {rctx : BWord}
    (hc : RRefCtxOK F s rctx) :
    rrefA24W rctx =
      encodeCNFW ([([⟨rrefVarP (n := n) (m := F.length)
        ⟨s - 1, Nat.sub_lt hs Nat.zero_lt_one⟩, true⟩] :
          Clause (rrefVarCount n F.length s))]) := by
  dsimp only [rrefA24W]
  rw [hc.hS, unaryPredW_pos hs,
    varPW_rctx hc ⟨s - 1, Nat.sub_lt hs Nat.zero_lt_one⟩]
  rfl

/-- Exact functional specification of `rrefCNFW` against `RRefReflectionCore.rrefCNF`. -/
theorem rrefCNFW_eq {n : Nat} (F : CNF n) (s : Nat) :
    rrefCNFW (unary n) (unary s) (encodeCNFW F) = encodeCNFW (rrefCNF F s) := by
  cases s with
  | zero =>
      dsimp only [rrefCNFW, rrefCNF]
      simp [unary, encodeCNFW, encodeClauseW, encodePairList]
  | succ s' =>
      have hs : 0 < s' + 1 := Nat.succ_pos _
      have hneq : (unary (s' + 1) == [false]) = false := by
        simp [unary, List.replicate_succ]
      dsimp only [rrefCNFW, rrefAllBlocksW, rrefCNF, refCNF]
      rw [dite_eq_left_of_eq_true (eq_true hs)]
      simp only [hneq, Bool.false_eq_true, ↓reduceIte, dite_eq_left_of_eq_true (eq_true hs)]
      have hfin21 : List.finRange 21 =
          [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20] := by
        decide
      rw [hfin21]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append]
      have hok := mkRRefCtx_ok F (s' + 1)
      rw [rrefExistBlockW_eq hs F hok 0, rrefExistBlockW_eq hs F hok 1,
        rrefExistBlockW_eq hs F hok 2, rrefExistBlockW_eq hs F hok 3,
        rrefUniqueBlockW_eq hs F hok 0, rrefUniqueBlockW_eq hs F hok 1,
        rrefUniqueBlockW_eq hs F hok 2, rrefUniqueBlockW_eq hs F hok 3,
        rrefInitPairW_eq_8 hs F hok, rrefInitPairW_eq_9 hs F hok,
        rrefInitPairW_eq_10 hs F hok, rrefInitPairW_eq_11 hs F hok,
        rrefLeBlockW_eq_12 hs F hok, rrefLeBlockW_eq_13 hs F hok,
        rrefProp1BlockW_eq_14 hs F hok, rrefProp1BlockW_eq_15 hs F hok,
        rrefProp2BlockW_eq_16 hs F hok, rrefProp2BlockW_eq_17 hs F hok,
        rrefBlock18W_eq hs F hok, rrefBlock19W_eq hs F hok, rrefBlock20W_eq hs F hok,
        rrefA2223W_eq_22 F hok, rrefA2223W_eq_23 F hok, rrefA24W_eq hs F hok]
      simp only [encodeCNFW_append, List.append_assoc]
      rfl

end RRefWordCompiler

/-! ## Section 3: Atserias–Müller (2020) `NP`-Hardness & Unified Automatability Synthesis -/

section ResolutionAutomatabilityNP

/-- Computable `CorePolyTimeFn` computing `unary (rrefVarCount n m s)` from `unary` counts. -/
def rrefVarCountW (nW mW sW : BWord) : BWord :=
  let sn := unaryMulW sW nW
  let s_n1 := unaryMulW sW (true :: nW)
  let s_m1 := unaryMulW sW (true :: mW)
  let ss1 := unaryMulW sW (true :: sW)
  unaryAddW (unaryAddW sn sn)
    (unaryAddW s_n1 (unaryAddW s_m1 (unaryAddW (unaryAddW ss1 ss1) sW)))

/-- Exact specification of `rrefVarCountW` on `unary` inputs. -/
@[simp] theorem rrefVarCountW_eq (n m s : Nat) :
    rrefVarCountW (unary n) (unary m) (unary s) = unary (rrefVarCount n m s) := by
  dsimp only [rrefVarCountW]
  simp only [show true :: unary n = unary (n + 1) by simp [unary, List.replicate_succ],
    show true :: unary m = unary (m + 1) by simp [unary, List.replicate_succ],
    show true :: unary s = unary (s + 1) by simp [unary, List.replicate_succ],
    unaryMulW_eq, unaryAddW_eq]
  congr 1
  simp only [rrefVarCount, refVarCount]
  ring

/-- Polynomial-time closure of `rrefVarCountW`. -/
theorem core_rrefVarCountW {fn fm fs : BWord → BWord}
    (hn : CorePolyTimeFn fn) (hm : CorePolyTimeFn fm) (hs : CorePolyTimeFn fs) :
    CorePolyTimeFn (fun x => rrefVarCountW (fn x) (fm x) (fs x)) := by
  let sn := core_unaryMul_of hs hn
  let sn1 := core_unaryMul_of hs (core_consBit_of hn true)
  let sm1 := core_unaryMul_of hs (core_consBit_of hm true)
  let ss1 := core_unaryMul_of hs (core_consBit_of hs true)
  exact core_unaryAdd_of (core_unaryAdd_of sn sn)
    (core_unaryAdd_of sn1 (core_unaryAdd_of sm1 (core_unaryAdd_of (core_unaryAdd_of ss1 ss1) hs)))

/-- Embed an `n₀`-variable CNF into a padded `n`-variable alphabet (`n₀ ≤ n`). -/
def liftCNF {n₀ : Nat} (n : Nat) (hn : n₀ ≤ n) (F : CNF n₀) : CNF n :=
  F.map fun c => c.map fun lt => ⟨⟨lt.var.val, Nat.lt_of_lt_of_le lt.var.isLt hn⟩, lt.sign⟩

/-- Variable-padding preserves clause count (`(liftCNF n hn F).length = F.length`). -/
@[simp] theorem liftCNF_length {n₀ n : Nat} (hn : n₀ ≤ n) (F : CNF n₀) :
    (liftCNF n hn F).length = F.length :=
  List.length_map _

/-- Word encoding is invariant under `liftCNF` variable-alphabet padding. -/
@[simp] theorem encodeCNFW_liftCNF {n₀ n : Nat} (hn : n₀ ≤ n) (F : CNF n₀) :
    encodeCNFW (liftCNF n hn F) = encodeCNFW F := by
  simp only [encodeCNFW, liftCNF, List.map_map]
  congr 1
  apply List.map_congr_left
  intro c _
  dsimp only [Function.comp_def, encodeClauseW]
  rw [List.map_map]
  rfl

/-- Satisfiability invariance under `liftCNF` variable-alphabet padding. -/
theorem eval_liftCNF_iff {n₀ n : Nat} (hn : n₀ ≤ n) (F : CNF n₀) :
    (∃ α : Fin n₀ → Bool, F.eval α = true) ↔
      (∃ β : Fin n → Bool, (liftCNF n hn F).eval β = true) := by
  constructor
  · rintro ⟨α, hα⟩
    refine ⟨fun i => if hi : i.val < n₀ then α ⟨i.val, hi⟩ else false, ?_⟩
    simp only [liftCNF, PigeonholeTreeResolution.CNF.eval, List.all_map, List.all_eq_true] at hα ⊢
    intro c hc
    have hca := hα c hc
    simp only [Function.comp_def, PigeonholeTreeResolution.Clause.eval, List.any_map,
      List.any_eq_true] at hca ⊢
    obtain ⟨lt, hlt, hsat⟩ := hca
    refine ⟨lt, hlt, ?_⟩
    simpa [PigeonholeTreeResolution.Lit.eval, lt.var.isLt] using hsat
  · rintro ⟨β, hβ⟩
    refine ⟨fun i => β ⟨i.val, Nat.lt_of_lt_of_le i.isLt hn⟩, ?_⟩
    simp only [liftCNF, PigeonholeTreeResolution.CNF.eval, List.all_map, List.all_eq_true] at hβ ⊢
    intro c hc
    have hcb := hβ c hc
    simp only [Function.comp_def, PigeonholeTreeResolution.Clause.eval, List.any_map,
      List.any_eq_true] at hcb ⊢
    exact hcb

/-- If `F` has no satisfying assignment, then `liftCNF n hn F` is `CNF.Unsatisfiable`. -/
theorem unsat_liftCNF_of_not_sat {n₀ n : Nat} (hn : n₀ ≤ n) {F : CNF n₀}
    (hns : ¬ ∃ α : Fin n₀ → Bool, F.eval α = true) :
    CNF.Unsatisfiable (liftCNF n hn F) := by
  intro β
  cases h : (liftCNF n hn F).eval β with
  | false => rfl
  | true => exact False.elim (hns ((eval_liftCNF_iff hn F).mpr ⟨β, h⟩))

private def dedupStep {n : Nat} : DAGResStep n → DAGResStep n
  | .axiomClause c => .axiomClause c
  | .weaken idx c => .weaken idx c.dedup
  | .resolve v iL iR c => .resolve v iL iR c.dedup

private theorem mem_dedupStep_clause {n : Nat} (st : DAGResStep n) (lt : Lit n) :
    lt ∈ (dedupStep st).clause ↔ lt ∈ st.clause := by
  cases st <;> simp [dedupStep, DAGResStep.clause, List.mem_dedup]

private theorem dedupSteps_valid {n : Nat} (cnf : CNF n) :
    ∀ (steps : List (DAGResStep n)) (prev prev' : List (Clause n)),
      (hlen : prev'.length = prev.length) →
      (∀ (k : Nat) (hk : k < prev.length) (lt : Lit n),
        lt ∈ prev'[k]'(hlen ▸ hk) ↔ lt ∈ prev[k]'hk) →
      dagStepsValid cnf prev steps = true →
      dagStepsValid cnf prev' (steps.map dedupStep) = true := by
  intro steps
  induction steps with
  | nil =>
      intro _ _ _ _ _
      rfl
  | cons st rest ih =>
      intro prev prev' hlen hmem hval
      simp only [dagStepsValid, Bool.and_eq_true] at hval
      rcases hval with ⟨hst, hrest⟩
      have hst' : (dedupStep st).isValid cnf prev' = true := by
        cases st with
        | axiomClause c => simpa [dedupStep, DAGResStep.isValid] using hst
        | weaken idx c =>
            dsimp only [dedupStep, DAGResStep.isValid] at hst ⊢
            rcases hget : prev[idx]? with _ | c₀
            · simp [hget] at hst
            · simp only [hget, List.all_eq_true, decide_eq_true_eq] at hst
              have hidx : idx < prev.length := (List.getElem?_eq_some_iff.mp hget).1
              have hc₀ : prev[idx]'hidx = c₀ := (List.getElem?_eq_some_iff.mp hget).2
              have hidx' : idx < prev'.length := by omega
              have hget' : prev'[idx]? = some (prev'[idx]'hidx') :=
                List.getElem?_eq_some_iff.mpr ⟨hidx', rfl⟩
              rw [hget']
              simp only [List.all_eq_true, decide_eq_true_eq, List.mem_dedup]
              intro lt hlt
              exact hst lt (hc₀ ▸ (hmem idx hidx lt).mp hlt)
        | resolve v iL iR c =>
            dsimp only [dedupStep, DAGResStep.isValid] at hst ⊢
            rcases hgetL : prev[iL]? with _ | cL
            · simp [hgetL] at hst
            · rcases hgetR : prev[iR]? with _ | cR
              · simp [hgetL, hgetR] at hst
              · simp only [hgetL, hgetR, Bool.and_eq_true, decide_eq_true_eq,
                  List.all_eq_true, Bool.or_eq_true] at hst
                rcases hst with ⟨⟨⟨hpos, hneg⟩, hallL⟩, hallR⟩
                have hiL : iL < prev.length := (List.getElem?_eq_some_iff.mp hgetL).1
                have hiR : iR < prev.length := (List.getElem?_eq_some_iff.mp hgetR).1
                have hcL : prev[iL]'hiL = cL := (List.getElem?_eq_some_iff.mp hgetL).2
                have hcR : prev[iR]'hiR = cR := (List.getElem?_eq_some_iff.mp hgetR).2
                have hiL' : iL < prev'.length := by omega
                have hiR' : iR < prev'.length := by omega
                rw [List.getElem?_eq_some_iff.mpr ⟨hiL', rfl⟩,
                  List.getElem?_eq_some_iff.mpr ⟨hiR', rfl⟩]
                simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                  Bool.or_eq_true, List.mem_dedup]
                refine ⟨⟨⟨(hmem iL hiL _).mpr (hcL ▸ hpos),
                    (hmem iR hiR _).mpr (hcR ▸ hneg)⟩, fun lt hlt => ?_⟩, fun lt hlt => ?_⟩
                · exact hallL lt (hcL ▸ (hmem iL hiL lt).mp hlt)
                · exact hallR lt (hcR ▸ (hmem iR hiR lt).mp hlt)
      simp only [List.map_cons, dagStepsValid, hst', Bool.true_and]
      refine ih (prev ++ [st.clause]) (prev' ++ [(dedupStep st).clause]) (by simp [hlen]) ?_ hrest
      intro k hk lt
      simp only [List.length_append, List.length_singleton] at hk
      by_cases hk1 : k < prev.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_left hk1]
        exact hmem k hk1 lt
      · have hkeq : k = prev.length := by omega
        subst hkeq
        rw [List.getElem_append_right (by omega), List.getElem_append_right (le_refl _)]
        simp [hlen, mem_dedupStep_clause]

private def dedupProof {n : Nat} {cnf : CNF n} (π : DAGResProof cnf) : DAGResProof cnf where
  steps := π.steps.map dedupStep
  valid := dedupSteps_valid cnf π.steps [] [] rfl (fun k hk => by simp at hk) π.valid
  nonempty := by
    intro h
    exact π.nonempty (List.map_eq_nil_iff.mp h)
  last_nil := by
    have hne' : π.steps.map dedupStep ≠ [] := fun h => π.nonempty (List.map_eq_nil_iff.mp h)
    have hget : (π.steps.map dedupStep).getLast hne' =
        dedupStep (π.steps.getLast π.nonempty) := by
      rw [List.getLast_eq_getElem, List.getElem_map]
      simp only [List.length_map]
      rw [← List.getLast_eq_getElem]
    rw [hget]
    cases hcl : π.steps.getLast π.nonempty with
    | axiomClause c =>
        have hc := π.last_nil
        rw [hcl, DAGResStep.clause] at hc
        simpa [dedupStep, DAGResStep.clause] using hc
    | weaken idx c =>
        have hc := π.last_nil
        rw [hcl, DAGResStep.clause] at hc
        simp [dedupStep, DAGResStep.clause, hc]
    | resolve v iL iR c =>
        have hc := π.last_nil
        rw [hcl, DAGResStep.clause] at hc
        simp [dedupStep, DAGResStep.clause, hc]

private theorem dedup_clause_length_le {M : Nat} (c : Clause M) :
    c.dedup.length ≤ 2 * M := by
  let enc : Lit M → Fin (2 * M) := fun lt =>
    ⟨if lt.sign then lt.var.val + M else lt.var.val,
      by have hlt := lt.var.isLt; cases lt.sign <;> simp <;> omega⟩
  have hinj : Function.Injective enc := by
    intro a b hab
    have hv := congrArg Fin.val hab
    dsimp only [enc] at hv
    cases ha : a.sign <;> cases hb : b.sign <;> simp [ha, hb] at hv
    · cases a; cases b; simp only at ha hb hv; subst ha; subst hb; congr; exact Fin.ext hv
    · omega
    · omega
    · cases a; cases b; simp only at ha hb hv; subst ha; subst hb; congr; exact Fin.ext (by omega)
  have hnd : (c.dedup.map enc).Nodup := (List.nodup_dedup c).map hinj
  have hcard : (c.dedup.map enc).length ≤ Fintype.card (Fin (2 * M)) := by
    rw [← List.toFinset_card_of_nodup hnd]
    exact Finset.card_le_univ _
  simpa [Fintype.card_fin] using hcard

private theorem mem_encodePairList_length_le {x : BWord} {xs : List BWord} (hx : x ∈ xs) :
    x.length ≤ (encodePairList xs).length := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
      simp only [encodePairList, pairWord_length, List.mem_cons] at hx ⊢
      rcases hx with rfl | hys
      · omega
      · have := ih hys; omega

private theorem encodeLitW_length_le {M : Nat} (lt : Lit M) :
    (encodeLitW lt).length ≤ M + 3 := by
  dsimp only [encodeLitW]
  rw [pairWord_length, List.length_singleton, unary_length]
  have := lt.var.isLt
  omega

private theorem encodeClauseW_length_le {M : Nat} (c : Clause M) :
    (encodeClauseW c).length ≤ c.length * (3 * M + 10) := by
  have hsum : ((c.map encodeLitW).map List.length).sum ≤ c.length * (M + 3) := by
    induction c with
    | nil => simp
    | cons lt rest ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_one_mul]
        have hl := encodeLitW_length_le lt
        omega
  dsimp only [encodeClauseW]
  have hlen := encodePairList_length_le (c.map encodeLitW)
  rw [List.length_map] at hlen
  have h3 := Nat.mul_le_mul_left 3 hsum
  calc (encodePairList (c.map encodeLitW)).length
      ≤ 3 * ((c.map encodeLitW).map List.length).sum + c.length := hlen
    _ ≤ 3 * (c.length * (M + 3)) + c.length := Nat.add_le_add_right h3 _
    _ = c.length * (3 * M + 10) := by ring

private theorem valid_step_indices_lt {M : Nat} (cnf : CNF M) :
    ∀ (steps : List (DAGResStep M)) (prev : List (Clause M)),
      dagStepsValid cnf prev steps = true →
      ∀ st ∈ steps,
        match st with
        | .axiomClause c => c ∈ cnf
        | .weaken idx _ => idx < prev.length + steps.length
        | .resolve _ iL iR _ =>
            iL < prev.length + steps.length ∧ iR < prev.length + steps.length := by
  intro steps
  induction steps with
  | nil => intro _ _ st hst; simp at hst
  | cons st rest ih =>
      intro prev hval x hx
      simp only [dagStepsValid, Bool.and_eq_true] at hval
      rcases hval with ⟨hst, hrest⟩
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hmem
      · cases x with
        | axiomClause c => simpa [DAGResStep.isValid] using hst
        | weaken idx _ =>
            dsimp only [DAGResStep.isValid] at hst
            rcases hget : prev[idx]? with _ | c₀
            · simp [hget] at hst
            · have := (List.getElem?_eq_some_iff.mp hget).1; simp only [List.length_cons]; omega
        | resolve v iL iR _ =>
            dsimp only [DAGResStep.isValid] at hst
            rcases hgetL : prev[iL]? with _ | cL <;> rcases hgetR : prev[iR]? with _ | cR <;>
              simp [hgetL, hgetR] at hst
            have := (List.getElem?_eq_some_iff.mp hgetL).1
            have := (List.getElem?_eq_some_iff.mp hgetR).1
            simp only [List.length_cons]; omega
      · have hr := ih (prev ++ [st.clause]) hrest x hmem
        simp only [List.length_append, List.length_cons, List.length_nil] at hr ⊢
        cases x <;> simp_all <;> omega

private theorem dedupProof_encode_length_le {M : Nat} {cnf : CNF M} (π : DAGResProof cnf) :
    (encodePairList ((dedupProof π).steps.map encodeStepW)).length ≤
      3 * π.size * (4 * π.size + (encodeCNFW cnf).length + 2 * M * (3 * M + 10) + 2 * M + 20) +
        π.size := by
  let B := 4 * π.size + (encodeCNFW cnf).length + 2 * M * (3 * M + 10) + 2 * M + 20
  have hall : ∀ st ∈ (dedupProof π).steps, (encodeStepW st).length ≤ B := by
    intro st hst
    dsimp only [dedupProof] at hst
    obtain ⟨st₀, hst₀, rfl⟩ := List.mem_map.mp hst
    have hidx := valid_step_indices_lt cnf π.steps [] π.valid st₀ hst₀
    simp only [List.length_nil, Nat.zero_add] at hidx
    cases st₀ with
    | axiomClause c =>
        have hcl := mem_encodePairList_length_le (List.mem_map_of_mem hidx : encodeClauseW c ∈ cnf.map encodeClauseW)
        dsimp only [dedupStep, encodeStepW]; rw [pairWord_length, List.length_singleton]
        change 2 * 1 + (encodeClauseW c).length + 1 ≤ B; dsimp only [B, encodeCNFW] at *; omega
    | weaken idx c =>
        have hcl := encodeClauseW_length_le c.dedup
        have hdc : c.dedup.length * (3 * M + 10) ≤ 2 * M * (3 * M + 10) :=
          Nat.mul_le_mul_right _ (dedup_clause_length_le c)
        dsimp only [dedupStep, encodeStepW]
        rw [pairWord_length, pairWord_length, List.length_cons, List.length_singleton, unary_length]
        have : idx < π.size := hidx; omega
    | resolve v iL iR c =>
        have hcl := encodeClauseW_length_le c.dedup
        have hdc : c.dedup.length * (3 * M + 10) ≤ 2 * M * (3 * M + 10) :=
          Nat.mul_le_mul_right _ (dedup_clause_length_le c)
        dsimp only [dedupStep, encodeStepW]
        simp only [pairWord_length, List.length_cons, List.length_nil, unary_length]
        have hv : v.val < M := v.isLt; have hiL : iL < π.size := hidx.1; have hiR : iR < π.size := hidx.2
        omega
  have hlen := encodePairList_length_le ((dedupProof π).steps.map encodeStepW)
  have hsum : (((dedupProof π).steps.map encodeStepW).map List.length).sum ≤ π.size * B := by
    have hsum_aux : ∀ ss : List (DAGResStep M), (∀ x ∈ ss, (encodeStepW x).length ≤ B) →
        ((ss.map encodeStepW).map List.length).sum ≤ ss.length * B := by
      intro ss
      induction ss with
      | nil => intro _; simp
      | cons st rest ih =>
          intro hs
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_one_mul]
          have hb := hs st (by simp); have hr := ih (fun x hx => hs x (by simp [hx])); omega
    simpa [dedupProof, DAGResProof.size] using hsum_aux (dedupProof π).steps hall
  have hsz : ((dedupProof π).steps.map encodeStepW).length = π.size := by
    simp [dedupProof, DAGResProof.size]
  rw [hsz] at hlen
  have h3 := Nat.mul_le_mul_left 3 hsum
  rw [← Nat.mul_assoc] at h3
  dsimp only [B] at h3
  omega

/-- Explicit polynomial upper bound for the `DAGRes` refutation bit-length of `rrefCNF F s`
when `F` is satisfiable (`rref_sat_poly_bound`, sharpening `rref_sat_poly_dagResVerifier` with
clause literal deduplication). -/
theorem rref_sat_poly_bound {n : Nat} (F : CNF n) (α : Fin n → Bool)
    (hsat : PigeonholeTreeResolution.CNF.eval F α = true) (s : Nat) :
    let S_pi := 14 * (s + 1) ^ 2 * (n + 1) ^ 2 + 3 * (s + 1) * (F.length + 1) + 20 * (s + 1)
    let M := rrefVarCount n F.length s
    ∃ pf : BWord,
      pf.length ≤
        8 * (3 * S_pi * (4 * S_pi + (encodeCNFW (rrefCNF F s)).length +
          2 * M * (3 * M + 10) + 2 * M + 20) + S_pi) +
          8 * (encodeCNFW (rrefCNF F s)).length + 4 * M + 32 ∧
      dagResVerifier.accepts (encodeFormula (rrefCNF F s).toFormula) pf = true := by
  obtain ⟨π₀, hπ₀⟩ := rref_sat_upper_bound F α hsat s
  let π := dedupProof π₀
  obtain ⟨pf, hpf_len, hpf_acc⟩ := dagResVerifier_complete_cnf (rrefCNF F s) π
  have hπ_sz : π.size ≤
      14 * (s + 1) ^ 2 * (n + 1) ^ 2 + 3 * (s + 1) * (F.length + 1) + 20 * (s + 1) := by
    simpa [π, dedupProof, DAGResProof.size] using hπ₀
  have henc := dedupProof_encode_length_le π₀
  let S_pi := 14 * (s + 1) ^ 2 * (n + 1) ^ 2 + 3 * (s + 1) * (F.length + 1) + 20 * (s + 1)
  let M := rrefVarCount n F.length s
  have hpi_le : π.size ≤ S_pi := hπ_sz
  have hstep : (encodePairList (π.steps.map encodeStepW)).length ≤
      3 * S_pi * (4 * S_pi + (encodeCNFW (rrefCNF F s)).length +
        2 * M * (3 * M + 10) + 2 * M + 20) + S_pi := by
    have hmul : 3 * π₀.size * (4 * π₀.size + (encodeCNFW (rrefCNF F s)).length +
          2 * M * (3 * M + 10) + 2 * M + 20) ≤
        3 * S_pi * (4 * S_pi + (encodeCNFW (rrefCNF F s)).length +
          2 * M * (3 * M + 10) + 2 * M + 20) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 3 hπ₀) (by omega)
    dsimp only [π]
    exact le_trans henc (Nat.add_le_add hmul hπ₀)
  refine ⟨pf, ?_, hpf_acc⟩
  dsimp only [M] at hpf_len hstep ⊢
  have h8 := Nat.mul_le_mul_left 8 hstep
  dsimp only [S_pi] at h8
  omega

/-- Atserias–Müller (2020) polynomial-time reduction `amReductionW Cw`: translates a binary-encoded
CNF `xs` via `binWordToCNFW` into canonical `encodeFormula (rrefCNF (liftCNF n _ F₀) s).toFormula`
with trade-off parameter `w = (Cw + 1) * kLog`, `n = n₀ + 2 * w + 20`, and `s = 24 * n * w`. -/
def amReductionW (Cw : Nat) (xs : BWord) : BWord :=
  let bc := binWordToCNFW xs
  let n₀W := fstWord bc
  let cnfW := sndWord bc
  let wW := unaryMulW (unary (Cw + 1)) (clog2BoundW xs)
  let nW := unaryAddW n₀W (unaryAddW (unaryAddW wW wW) (unary 20))
  let sW := unaryMulW (unary 24) (unaryMulW nW wW)
  let mW := pairListLenW cnfW
  let vW := rrefVarCountW nW mW sW
  encodeCanonicalFormulaW vW (rrefCNFW nW sW cnfW)

/-- `amReductionW Cw` is computable in deterministic polynomial time (`CorePolyTimeFn`). -/
theorem core_amReductionW (Cw : Nat) : CorePolyTimeFn (amReductionW Cw) := by
  let hn₀ := core_fst_of core_binWordToCNFW
  let hcnf := core_snd_of core_binWordToCNFW
  let hw := core_unaryMul_of (core_const (unary (Cw + 1))) core_clog2BoundW
  let hn := core_unaryAdd_of hn₀ (core_unaryAdd_of (core_unaryAdd_of hw hw) (core_const (unary 20)))
  let hs := core_unaryMul_of (core_const (unary 24)) (core_unaryMul_of hn hw)
  let hm := core_pairListLenW_of hcnf
  let hv := core_rrefVarCountW hn hm hs
  let hrc := core_rrefCNFW hn hs hcnf
  exact (core_comp core_encodeCanonicalFormulaW (core_pair hv hrc)).of_eq fun xs => by
    simp [amReductionW, fstWord_pairWord, sndWord_pairWord]

private theorem mul_twelve_sq_le_two_pow (n : Nat) (hn : 20 ≤ n) : 12 * n ^ 2 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
      have hsq : (k + 1) ^ 2 ≤ 2 * k ^ 2 := by nlinarith
      calc 12 * (k + 1) ^ 2 ≤ 2 * (12 * k ^ 2) := by nlinarith
        _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (k + 1) := by rw [Nat.pow_succ']

private theorem two_pow_two_mul_three_pow_five_le (M : Nat) :
    2 ^ (2 * M) * 3 ^ (5 * M) ≤ 4 ^ (5 * M) := by
  have hbase : 4 * 3 ^ 5 ≤ 4 ^ 5 := by decide
  have hstep : 4 ^ M * (3 ^ 5) ^ M ≤ (4 ^ 5) ^ M := by
    induction M with
    | zero => simp
    | succ m ih =>
        calc 4 ^ (m + 1) * (3 ^ 5) ^ (m + 1)
            = (4 * 3 ^ 5) * (4 ^ m * (3 ^ 5) ^ m) := by rw [Nat.pow_succ, Nat.pow_succ]; ring
          _ ≤ 4 ^ 5 * (4 ^ 5) ^ m := Nat.mul_le_mul hbase ih
          _ = (4 ^ 5) ^ (m + 1) := by rw [Nat.pow_succ]; ring
  have h4 : 2 ^ (2 * M) = 4 ^ M := by rw [Nat.pow_mul]
  rw [← Nat.pow_mul, ← Nat.pow_mul] at hstep
  rwa [h4]

private theorem four_pow_ge_of_ge_five_mul {w M : Nat} (hw : 5 * M ≤ w) :
    2 ^ (2 * M) * 3 ^ w ≤ 4 ^ w := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hw
  have hr : 3 ^ r ≤ 4 ^ r := Nat.pow_le_pow_left (by decide) r
  have hm := two_pow_two_mul_three_pow_five_le M
  calc 2 ^ (2 * M) * 3 ^ (5 * M + r)
      = (2 ^ (2 * M) * 3 ^ (5 * M)) * 3 ^ r := by rw [Nat.pow_add, Nat.mul_assoc]
    _ ≤ 4 ^ (5 * M) * 4 ^ r := Nat.mul_le_mul hm hr
    _ = 4 ^ (5 * M + r) := (Nat.pow_add ..).symm

private theorem nat_add_one_le_two_pow (x : Nat) : x + 1 ≤ 2 ^ x := by
  induction x with
  | zero => decide
  | succ k ih =>
      rw [Nat.pow_succ']
      omega

private theorem exists_pow_two_gt_mul_pow (B D : Nat) :
    ∃ m : Nat, 1 ≤ m ∧ B * m ^ D < 2 ^ m := by
  let k := B + 2 * D + 6
  let m := 2 ^ k
  have hk_lt : 6 * (B + 1) * (D + 1) ^ 2 < m := by
    have h6 : 6 < 2 ^ 6 := by decide
    have hB := nat_add_one_le_two_pow B
    have hD := nat_add_one_le_two_pow D
    have hm_eq : m = 2 ^ 6 * 2 ^ B * 2 ^ D * 2 ^ D := by
      dsimp only [m, k]
      simp only [Nat.pow_add]
      ring
    rw [hm_eq]
    have hmul : (B + 1) * (D + 1) ^ 2 ≤ 2 ^ B * (2 ^ D * 2 ^ D) := by
      rw [Nat.pow_two]
      exact Nat.mul_le_mul hB (Nat.mul_le_mul hD hD)
    nlinarith
  have hk_le : k ≤ 6 * (B + 1) * (D + 1) := by
    have h0 : B + 2 * D + 6 ≤ 6 * B * D + 6 * B + 6 * D + 6 := by nlinarith
    have h1 : 6 * (B + 1) * (D + 1) = 6 * B * D + 6 * B + 6 * D + 6 := by ring
    dsimp only [k]
    omega
  have hsum_lt : B + D * k < m := by
    have hdk : B + D * k ≤ (D + 1) * k := by
      have : B ≤ k := by dsimp only [k]; omega
      nlinarith
    have hle : (D + 1) * k ≤ 6 * (B + 1) * (D + 1) ^ 2 := by
      have : (D + 1) * k ≤ (D + 1) * (6 * (B + 1) * (D + 1)) := Nat.mul_le_mul_left _ hk_le
      have hsq : (D + 1) * (6 * (B + 1) * (D + 1)) = 6 * (B + 1) * (D + 1) ^ 2 := by ring
      omega
    exact lt_of_le_of_lt (le_trans hdk hle) hk_lt
  have hpow2_pos : ∀ e : Nat, 0 < 2 ^ e := fun e => Nat.pow_pos (by decide : 0 < 2)
  refine ⟨m, hpow2_pos k, ?_⟩
  have hB_lt : B < 2 ^ B := nat_add_one_le_two_pow B
  have hmD : B * m ^ D < 2 ^ B * 2 ^ (D * k) := by
    have hp : m ^ D = 2 ^ (D * k) := by dsimp only [m]; rw [← Nat.pow_mul, Nat.mul_comm]
    have h1 : B * m ^ D < 2 ^ B * m ^ D :=
      Nat.mul_lt_mul_of_pos_right hB_lt (Nat.pow_pos (hpow2_pos k))
    have h2 : B * m ^ D < 2 ^ B * 2 ^ (D * k) := by
      calc B * m ^ D < 2 ^ B * m ^ D := h1
        _ = 2 ^ B * 2 ^ (D * k) := by rw [hp]
    exact h2
  have hexp : 2 ^ B * 2 ^ (D * k) = 2 ^ (B + D * k) := (Nat.pow_add 2 B (D * k)).symm
  have h2lt : 2 ^ (B + D * k) < 2 ^ m := Nat.pow_lt_pow_right (by decide) hsum_lt
  omega

/-- Exact specification of `amReductionW`: for every `Cw : Nat` and `xs : BWord`, unpacks
`n₀, F₀, kLog` from `binWordToCNFW_spec` and `clog2BoundW_spec`, producing `w, n, s, F`
satisfying all `rref_unsat_size_lower_bound` side conditions and
`amReductionW Cw xs = encodeFormula (rrefCNF F s).toFormula`. -/
theorem amReductionW_spec (Cw : Nat) (xs : BWord) :
    ∃ (n₀ : Nat) (F₀ : CNF n₀) (kLog : Nat),
      1 ≤ n₀ ∧ n₀ ≤ xs.length + 1 ∧ F₀.length ≤ xs.length + 2 ∧
      binWordToCNFW xs = pairWord (unary n₀) (encodeCNFW F₀) ∧
      (satWordBin xs = true ↔ ∃ α : Fin n₀ → Bool, F₀.eval α = true) ∧
      clog2BoundW xs = unary kLog ∧ 1 ≤ kLog ∧
      kLog ≤ (xs.length + 2).log2 + 1 ∧ xs.length + 2 < 2 ^ kLog ∧
      (let w := (Cw + 1) * kLog
       let n := n₀ + (w + w + 20)
       let s := 24 * n * w
       ∃ hn : n₀ ≤ n,
         let F := liftCNF n hn F₀
         1 ≤ w ∧ 1 ≤ n ∧ 24 * n * w ≤ s ∧ s ≤ 2 ^ n ∧
         amReductionW Cw xs = encodeFormula (rrefCNF F s).toFormula ∧
         (satWordBin xs = true ↔ ∃ β : Fin n → Bool, F.eval β = true)) := by
  obtain ⟨n₀, F₀, hn₀1, hn₀le, hF₀len, hbc, hsat₀⟩ := binWordToCNFW_spec xs
  obtain ⟨kLog, hkLogW, hkLog1, hkLog_ub, hkLog_pow⟩ := clog2BoundW_spec xs
  let w := (Cw + 1) * kLog
  let n := n₀ + (w + w + 20)
  let s := 24 * n * w
  have hw1 : 1 ≤ w := Nat.mul_pos (Nat.succ_pos _) hkLog1
  have hn1 : 1 ≤ n := by omega
  have hn_le : n₀ ≤ n := by omega
  have hn20 : 20 ≤ n := by omega
  have hs_ub : s ≤ 2 ^ n := by
    have h2w : 2 * w ≤ n := by omega
    have h12 : s ≤ 12 * n ^ 2 := by
      calc s = 12 * n * (2 * w) := by dsimp only [s]; ring
        _ ≤ 12 * n * n := Nat.mul_le_mul_left _ h2w
        _ = 12 * n ^ 2 := by rw [Nat.pow_two, Nat.mul_assoc]
    exact le_trans h12 (mul_twelve_sq_le_two_pow n hn20)
  let F := liftCNF n hn_le F₀
  have hred : amReductionW Cw xs = encodeFormula (rrefCNF F s).toFormula := by
    dsimp only [amReductionW]
    rw [hbc, hkLogW, fstWord_pairWord, sndWord_pairWord, unaryMulW_eq]
    have hnW : unaryAddW (unary n₀) (unaryAddW (unaryAddW (unary w) (unary w)) (unary 20)) =
        unary n := by
      simp only [unaryAddW_eq]; rfl
    have hsW : unaryMulW (unary 24) (unaryMulW (unary n) (unary w)) = unary s := by
      rw [unaryMulW_eq, unaryMulW_eq, ← Nat.mul_assoc]
    rw [hnW, hsW]
    have hF_enc : encodeCNFW F₀ = encodeCNFW F := (encodeCNFW_liftCNF hn_le F₀).symm
    have hF_len : pairListLenW (encodeCNFW F) = unary F.length := by
      dsimp only [encodeCNFW]
      rw [pairListLenW_encode, List.length_map]
    rw [hF_enc, hF_len, rrefVarCountW_eq, rrefCNFW_eq F s, encodeCanonicalFormulaW_eq (rrefCNF F s)]
  refine ⟨n₀, F₀, kLog, hn₀1, hn₀le, hF₀len, hbc, hsat₀, hkLogW, hkLog1, hkLog_ub, hkLog_pow,
    hn_le, hw1, hn1, le_refl _, hs_ub, hred, ?_⟩
  exact Iff.trans hsat₀ (eval_liftCNF_iff hn_le F₀)

private theorem poly_am_proof_bound (Spi rc M C_S C_rc C_M P E6 Erc E4 Emid Damp : Nat)
    (hP1 : 1 ≤ P) (hS : Spi ≤ C_S * P ^ E6) (hrc : rc ≤ C_rc * P ^ Erc) (hM : M ≤ C_M * P ^ E4)
    (hM8 : M * (3 * M + 10) ≤ C_M * (3 * C_M + 10) * P ^ 8)
    (h6m : P ^ E6 ≤ P ^ Emid) (h8m : P ^ 8 ≤ P ^ Emid) (h4m : P ^ E4 ≤ P ^ Emid)
    (hrcm : P ^ Erc ≤ P ^ Emid) (hpm : P ^ (E6 + Emid) ≤ P ^ Damp)
    (h6a : P ^ E6 ≤ P ^ Damp) (hrca : P ^ Erc ≤ P ^ Damp) (h4a : P ^ E4 ≤ P ^ Damp) :
    8 * (3 * Spi * (4 * Spi + rc + 2 * M * (3 * M + 10) + 2 * M + 20) + Spi) +
      8 * rc + 4 * M + 32 ≤
      (24 * C_S * (4 * C_S + C_rc + 2 * C_M * (3 * C_M + 10) + 2 * C_M + 20) +
        8 * C_S + 8 * C_rc + 4 * C_M + 32) * P ^ Damp := by
  have hPmid : 1 ≤ P ^ Emid := Nat.pow_pos hP1
  have hm3 : 2 * M * (3 * M + 10) ≤ 2 * (C_M * (3 * C_M + 10) * P ^ Emid) := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 2 (le_trans hM8 (Nat.mul_le_mul_left _ h8m))
  have hmid : 4 * Spi + rc + 2 * M * (3 * M + 10) + 2 * M + 20 ≤
      (4 * C_S + C_rc + 2 * C_M * (3 * C_M + 10) + 2 * C_M + 20) * P ^ Emid := by
    have hm1 := le_trans hS (Nat.mul_le_mul_left _ h6m)
    have hm2 := le_trans hrc (Nat.mul_le_mul_left _ hrcm)
    have hm4 := le_trans hM (Nat.mul_le_mul_left _ h4m)
    have hd : (4 * C_S + C_rc + 2 * C_M * (3 * C_M + 10) + 2 * C_M + 20) * P ^ Emid =
        4 * (C_S * P ^ Emid) + C_rc * P ^ Emid + 2 * (C_M * (3 * C_M + 10) * P ^ Emid) +
          2 * (C_M * P ^ Emid) + 20 * P ^ Emid := by ring
    omega
  have h3S : 3 * Spi ≤ 3 * C_S * P ^ E6 := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 3 hS
  have hprod : 3 * Spi * (4 * Spi + rc + 2 * M * (3 * M + 10) + 2 * M + 20) ≤
      3 * C_S * (4 * C_S + C_rc + 2 * C_M * (3 * C_M + 10) + 2 * C_M + 20) * P ^ Damp :=
    calc _ ≤ (3 * C_S * P ^ E6) * ((4 * C_S + C_rc + 2 * C_M * (3 * C_M + 10) + 2 * C_M + 20) *
          P ^ Emid) := Nat.mul_le_mul h3S hmid
      _ = 3 * C_S * (4 * C_S + C_rc + 2 * C_M * (3 * C_M + 10) + 2 * C_M + 20) *
            P ^ (E6 + Emid) := by rw [Nat.pow_add]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ hpm
  have hSa := le_trans hS (Nat.mul_le_mul_left _ h6a)
  have hrca' := le_trans hrc (Nat.mul_le_mul_left _ hrca)
  have hMa := le_trans hM (Nat.mul_le_mul_left _ h4a)
  have hPa : 1 ≤ P ^ Damp := Nat.pow_pos hP1
  have hdist : (24 * C_S * (4 * C_S + C_rc + 2 * C_M * (3 * C_M + 10) + 2 * C_M + 20) +
        8 * C_S + 8 * C_rc + 4 * C_M + 32) * P ^ Damp =
      8 * (3 * C_S * (4 * C_S + C_rc + 2 * C_M * (3 * C_M + 10) + 2 * C_M + 20) * P ^ Damp) +
        8 * (C_S * P ^ Damp) + 8 * (C_rc * P ^ Damp) + 4 * (C_M * P ^ Damp) + 32 * P ^ Damp := by
    ring
  omega

private theorem amReductionW_universal_bounds :
    ∃ C_amp D_amp : Nat, 1 ≤ D_amp ∧ ∀ (Cw : Nat) (xs : BWord),
      ∀ (n₀ : Nat) (F₀ : CNF n₀) (kLog : Nat),
        n₀ ≤ xs.length + 1 →
        F₀.length ≤ xs.length + 2 →
        binWordToCNFW xs = pairWord (unary n₀) (encodeCNFW F₀) →
        clog2BoundW xs = unary kLog →
        1 ≤ kLog →
        ∀ (hn : n₀ ≤ n₀ + ((Cw + 1) * kLog + (Cw + 1) * kLog + 20)),
          let w := (Cw + 1) * kLog
          let n := n₀ + (w + w + 20)
          let F := liftCNF n hn F₀
          let P := (xs.length + 2) * (w + 1)
          (amReductionW Cw xs).length ≤ C_amp * P ^ D_amp ∧
          ((∃ α : Fin n → Bool, F.eval α = true) →
            ∃ pf : BWord, pf.length ≤ C_amp * P ^ D_amp ∧
              dagResVerifier.accepts (amReductionW Cw xs) pf = true) := by
  obtain ⟨C_b, D_b, hCb⟩ := core_out_len_bound core_binWordToCNFW
  obtain ⟨C_r, D_r, hCr⟩ :=
    core_out_len_bound (core_rrefCNFW core_fst (core_fst_of core_snd) (core_snd_of core_snd))
  obtain ⟨C_e, D_e, hCe⟩ := core_out_len_bound core_encodeCanonicalFormulaW
  have hrc_bnd : ∀ nW sW cnfW : BWord,
      (rrefCNFW nW sW cnfW).length ≤ C_r * (2 * nW.length + 2 * sW.length + cnfW.length + 3) ^ D_r := by
    intro nW sW cnfW
    have h1 := hCr (pairWord nW (pairWord sW cnfW))
    simp only [fstWord_pairWord, sndWord_pairWord] at h1
    have hlen : (pairWord nW (pairWord sW cnfW)).length + 1 =
        2 * nW.length + 2 * sW.length + cnfW.length + 3 := by
      simp only [pairWord_length]; omega
    rwa [hlen] at h1
  let D_rc := max (D_b * D_r + 2 * D_r) 4
  let D_amp := max (D_e * D_rc + 1) (D_rc + 14)
  let C_M := 2 * 528 * 22 + 528 * 23 + 528 * 2 + 2 * 528 * 529 + 528
  let C_S := 14 * 529 ^ 2 * 23 ^ 2 + 3 * 529 * 2 + 20 * 529
  let C_rc := (C_r + 1) * (1500 + C_b) ^ D_r
  let C_x := (C_e + 1) * (2 * C_M + C_rc + 10) ^ D_e
  let C_pf := 24 * C_S * (4 * C_S + C_rc + 2 * C_M * (3 * C_M + 10) + 2 * C_M + 20) +
    8 * C_S + 8 * C_rc + 4 * C_M + 32
  let C_amp := max C_x C_pf
  refine ⟨C_amp, D_amp, by omega, fun Cw xs n₀ F₀ kLog hn₀le hF₀len hbc hkLogW hkLog1 hn => ?_⟩
  let w := (Cw + 1) * kLog
  let n := n₀ + (w + w + 20)
  let s := 24 * n * w
  let F := liftCNF n hn F₀
  let P := (xs.length + 2) * (w + 1)
  have hw1 : 1 ≤ w := Nat.mul_pos (Nat.succ_pos _) hkLog1
  have hP4 : 4 ≤ P := by
    dsimp only [P]; exact Nat.mul_le_mul (show 2 ≤ xs.length + 2 by omega) (show 2 ≤ w + 1 by omega)
  have hP1 : 1 ≤ P := by omega
  have hP_pow_mono : ∀ {a b : Nat}, a ≤ b → P ^ a ≤ P ^ b :=
    fun hab => Nat.pow_le_pow_right hP1 hab
  have hxs_le : xs.length + 1 ≤ P :=
    le_trans (Nat.le_succ _) (by dsimp only [P]; exact Nat.le_mul_of_pos_right _ (by omega))
  have hw_le : w ≤ P :=
    le_trans (Nat.le_succ _) (by dsimp only [P]; exact Nat.le_mul_of_pos_left _ (by omega))
  have hn_le : n ≤ 22 * P := by dsimp only [n]; omega
  have hm_le : F.length ≤ P := by
    rw [liftCNF_length]; dsimp only [P]
    exact le_trans hF₀len (Nat.le_mul_of_pos_right _ (by omega))
  have hs_le : s ≤ 528 * P ^ 2 := by
    dsimp only [s]
    calc 24 * n * w ≤ (24 * (22 * P)) * P := Nat.mul_le_mul (Nat.mul_le_mul_left 24 hn_le) hw_le
      _ = 528 * P ^ 2 := by rw [Nat.pow_two]; ring
  have hM_le : rrefVarCount n F.length s ≤ C_M * P ^ 4 := by
    dsimp only [rrefVarCount, refVarCount]
    have hP12 : P ≤ P ^ 2 := Nat.le_self_pow (by omega) P
    have hP2pos : 1 ≤ P ^ 2 := Nat.pow_pos hP1
    have hmul4 : ∀ {a A b B : Nat}, a ≤ A * P ^ 2 → b ≤ B * P ^ 2 → a * b ≤ A * B * P ^ 4 := by
      intro a A b B ha hb
      calc a * b ≤ (A * P ^ 2) * (B * P ^ 2) := Nat.mul_le_mul ha hb
        _ = A * B * P ^ 4 := by rw [show (4 : Nat) = 2 + 2 from rfl, Nat.pow_add]; ring
    have hP24 : P ^ 2 ≤ P ^ 4 := hP_pow_mono (by omega)
    have hs1 : s + 1 ≤ 529 * P ^ 2 := by omega
    have hsn := Nat.mul_le_mul_left 2 (hmul4 hs_le (le_trans hn_le (Nat.mul_le_mul_left 22 hP12)))
    have hsm := hmul4 hs_le (show F.length ≤ 1 * P ^ 2 by have := le_trans hm_le hP12; omega)
    have hss := Nat.mul_le_mul_left 2 (hmul4 hs_le hs1)
    have hsn1 := hmul4 hs_le (show n + 1 ≤ 23 * P ^ 2 by have := Nat.mul_le_mul_left 22 hP12; omega)
    have hsm1 := hmul4 hs_le (show F.length + 1 ≤ 2 * P ^ 2 by omega)
    have hs4 : s ≤ 528 * P ^ 4 := le_trans hs_le (Nat.mul_le_mul_left _ hP24)
    have hdist : C_M * P ^ 4 =
        2 * (528 * 22 * P ^ 4) + 528 * 23 * P ^ 4 + 528 * 2 * P ^ 4 +
          2 * (528 * 529 * P ^ 4) + 528 * P ^ 4 := by dsimp only [C_M]; ring
    omega
  have hcnf0_le : (encodeCNFW F₀).length ≤ C_b * P ^ D_b := by
    have h1 : (encodeCNFW F₀).length ≤ (binWordToCNFW xs).length := by
      rw [hbc, pairWord_length]; omega
    exact le_trans h1 (le_trans (hCb xs) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hxs_le _)))
  have hrc_len_le : (encodeCNFW (rrefCNF F s)).length ≤ C_rc * P ^ D_rc := by
    rw [← rrefCNFW_eq F s]
    have hbase := hrc_bnd (unary n) (unary s) (encodeCNFW F)
    rw [encodeCNFW_liftCNF hn F₀, unary_length, unary_length] at hbase
    let E_arg := max D_b 2
    have hPb : P ^ D_b ≤ P ^ E_arg := hP_pow_mono (le_max_left _ _)
    have hP2 : P ^ 2 ≤ P ^ E_arg := hP_pow_mono (le_max_right _ _)
    have hP1E : P ≤ P ^ E_arg := le_trans (Nat.le_self_pow (by omega) P) hP2
    have hPE : 1 ≤ P ^ E_arg := Nat.pow_pos hP1
    have hcb_le : (encodeCNFW F₀).length ≤ C_b * P ^ E_arg :=
      le_trans hcnf0_le (Nat.mul_le_mul_left _ hPb)
    have harg : 2 * (n + 1) + 2 * (s + 1) + (encodeCNFW F₀).length + 3 ≤
        (1500 + C_b) * P ^ E_arg := by
      have hn_e : n + 1 ≤ 23 * P ^ E_arg := by have := Nat.mul_le_mul_left 23 hP1E; omega
      have hs_e : s + 1 ≤ 529 * P ^ E_arg := by
        have : 1 ≤ P ^ 2 := Nat.pow_pos hP1
        have := Nat.mul_le_mul_left 529 hP2
        omega
      have hdist : (1500 + C_b) * P ^ E_arg = 1500 * P ^ E_arg + C_b * P ^ E_arg := by ring
      omega
    have hpow := Nat.pow_le_pow_left harg D_r
    rw [Nat.mul_pow, ← Nat.pow_mul] at hpow
    have hD_le : E_arg * D_r ≤ D_rc := by
      dsimp only [D_rc, E_arg]
      by_cases hdb : 2 ≤ D_b
      · rw [Nat.max_eq_left hdb]
        exact le_trans (Nat.le_add_right _ (2 * D_r)) (Nat.le_max_left _ _)
      · rw [Nat.max_eq_right (by omega), Nat.mul_comm]
        exact le_trans (Nat.le_add_left _ (D_b * D_r)) (Nat.le_max_left _ _)
    rw [encodeCNFW_liftCNF hn F₀]
    calc (rrefCNFW (unary n) (unary s) (encodeCNFW F₀)).length
        ≤ C_r * (2 * (n + 1) + 2 * (s + 1) + (encodeCNFW F₀).length + 3) ^ D_r := hbase
      _ ≤ (C_r + 1) * ((1500 + C_b) ^ D_r * P ^ (E_arg * D_r)) := Nat.mul_le_mul (Nat.le_succ _) hpow
      _ = C_rc * P ^ (E_arg * D_r) := by dsimp only [C_rc]; ring
      _ ≤ C_rc * P ^ D_rc := Nat.mul_le_mul_left _ (hP_pow_mono hD_le)
  have ham_canon : amReductionW Cw xs =
      encodeCanonicalFormulaW (unary (rrefVarCount n F.length s)) (encodeCNFW (rrefCNF F s)) := by
    dsimp only [amReductionW]
    rw [hbc, hkLogW, fstWord_pairWord, sndWord_pairWord, unaryMulW_eq]
    have hnW : unaryAddW (unary n₀) (unaryAddW (unaryAddW (unary w) (unary w)) (unary 20)) =
        unary n := by simp only [unaryAddW_eq]; rfl
    have hsW : unaryMulW (unary 24) (unaryMulW (unary n) (unary w)) = unary s := by
      rw [unaryMulW_eq, unaryMulW_eq, ← Nat.mul_assoc]
    rw [hnW, hsW, ← encodeCNFW_liftCNF hn F₀]
    have hfl : pairListLenW (encodeCNFW F) = unary F.length := by
      dsimp only [encodeCNFW]; rw [pairListLenW_encode, List.length_map]
    rw [hfl, rrefVarCountW_eq, rrefCNFW_eq F s]
  have ham_eq : amReductionW Cw xs = encodeFormula (rrefCNF F s).toFormula := by
    rw [ham_canon, encodeCanonicalFormulaW_eq (rrefCNF F s)]
  constructor
  · rw [ham_canon]
    have h1 := hCe (pairWord (unary (rrefVarCount n F.length s)) (encodeCNFW (rrefCNF F s)))
    simp only [fstWord_pairWord, sndWord_pairWord, pairWord_length, unary_length] at h1
    have hM_rc : rrefVarCount n F.length s ≤ C_M * P ^ D_rc :=
      le_trans hM_le (Nat.mul_le_mul_left _ (hP_pow_mono (le_max_right _ _)))
    have hP_rc : 1 ≤ P ^ D_rc := Nat.pow_pos hP1
    have hdist : (2 * C_M + C_rc + 10) * P ^ D_rc =
        2 * (C_M * P ^ D_rc) + C_rc * P ^ D_rc + 10 * P ^ D_rc := by ring
    have harg : 2 * (rrefVarCount n F.length s + 1) + (encodeCNFW (rrefCNF F s)).length + 1 + 1 ≤
        (2 * C_M + C_rc + 10) * P ^ D_rc := by omega
    have hpow := Nat.pow_le_pow_left harg D_e
    rw [Nat.mul_pow, ← Nat.pow_mul] at hpow
    have hDe : D_rc * D_e ≤ D_amp := by
      rw [Nat.mul_comm]; exact le_trans (Nat.le_add_right _ 1) (le_max_left _ _)
    have hx_le : (encodeCanonicalFormulaW (unary (rrefVarCount n F.length s))
          (encodeCNFW (rrefCNF F s))).length ≤ C_x * P ^ D_amp := by
      calc _ ≤ C_e * (2 * (rrefVarCount n F.length s + 1) +
            (encodeCNFW (rrefCNF F s)).length + 1 + 1) ^ D_e := h1
        _ ≤ (C_e + 1) * ((2 * C_M + C_rc + 10) ^ D_e * P ^ (D_rc * D_e)) :=
            Nat.mul_le_mul (Nat.le_succ _) hpow
        _ = C_x * P ^ (D_rc * D_e) := by dsimp only [C_x]; ring
        _ ≤ C_x * P ^ D_amp := Nat.mul_le_mul_left _ (hP_pow_mono hDe)
    exact le_trans hx_le (Nat.mul_le_mul_right _ (le_max_left _ _))
  · rintro ⟨α, hα⟩
    obtain ⟨pf, hpf_len, hpf_acc⟩ := rref_sat_poly_bound F α hα s
    let S_pi := 14 * (s + 1) ^ 2 * (n + 1) ^ 2 + 3 * (s + 1) * (F.length + 1) + 20 * (s + 1)
    have hSpi : S_pi ≤ C_S * P ^ 6 := by
      have hs1 : s + 1 ≤ 529 * P ^ 2 := by
        have : 1 ≤ P ^ 2 := Nat.pow_pos hP1; omega
      have hn1 : n + 1 ≤ 23 * P := by omega
      have hm1 : F.length + 1 ≤ 2 * P := by omega
      have hterm1 : (s + 1) ^ 2 * (n + 1) ^ 2 ≤ (529 ^ 2 * 23 ^ 2) * P ^ 6 := by
        have hp1 : (s + 1) ^ 2 ≤ 529 ^ 2 * P ^ 4 := by
          calc (s + 1) ^ 2 ≤ (529 * P ^ 2) ^ 2 := Nat.pow_le_pow_left hs1 2
            _ = 529 ^ 2 * P ^ 4 := by rw [Nat.mul_pow, ← Nat.pow_mul]
        have hp2 : (n + 1) ^ 2 ≤ 23 ^ 2 * P ^ 2 := by
          calc (n + 1) ^ 2 ≤ (23 * P) ^ 2 := Nat.pow_le_pow_left hn1 2
            _ = 23 ^ 2 * P ^ 2 := by rw [Nat.mul_pow]
        calc (s + 1) ^ 2 * (n + 1) ^ 2 ≤ (529 ^ 2 * P ^ 4) * (23 ^ 2 * P ^ 2) :=
              Nat.mul_le_mul hp1 hp2
          _ = (529 ^ 2 * 23 ^ 2) * (P ^ 4 * P ^ 2) := by ring
          _ = (529 ^ 2 * 23 ^ 2) * P ^ 6 := by rw [← Nat.pow_add]
      have hterm2 : (s + 1) * (F.length + 1) ≤ (529 * 2) * P ^ 6 := by
        have ht : (s + 1) * (F.length + 1) ≤ (529 * 2) * P ^ 3 := by
          calc (s + 1) * (F.length + 1) ≤ (529 * P ^ 2) * (2 * P) := Nat.mul_le_mul hs1 hm1
            _ = (529 * 2) * P ^ 3 := by rw [Nat.pow_succ]; ring
        exact le_trans ht (Nat.mul_le_mul_left _ (hP_pow_mono (by omega)))
      have hterm3 : s + 1 ≤ 529 * P ^ 6 :=
        le_trans hs1 (Nat.mul_le_mul_left _ (hP_pow_mono (by omega)))
      have h1 : 14 * (s + 1) ^ 2 * (n + 1) ^ 2 ≤ 14 * (529 ^ 2 * 23 ^ 2 * P ^ 6) := by
        rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 14 hterm1
      have h2 : 3 * (s + 1) * (F.length + 1) ≤ 3 * (529 * 2 * P ^ 6) := by
        rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 3 hterm2
      have h3 : 20 * (s + 1) ≤ 20 * (529 * P ^ 6) := Nat.mul_le_mul_left 20 hterm3
      have hdist : C_S * P ^ 6 = 14 * (529 ^ 2 * 23 ^ 2 * P ^ 6) +
          3 * (529 * 2 * P ^ 6) + 20 * (529 * P ^ 6) := by dsimp only [C_S]; ring
      dsimp only [S_pi]
      omega
    have hM8 : rrefVarCount n F.length s * (3 * rrefVarCount n F.length s + 10) ≤
        C_M * (3 * C_M + 10) * P ^ 8 := by
      have h3M : 3 * rrefVarCount n F.length s + 10 ≤ (3 * C_M + 10) * P ^ 4 := by
        have : 1 ≤ P ^ 4 := Nat.pow_pos hP1
        have hdist : (3 * C_M + 10) * P ^ 4 = 3 * (C_M * P ^ 4) + 10 * P ^ 4 := by ring
        omega
      calc _ ≤ (C_M * P ^ 4) * ((3 * C_M + 10) * P ^ 4) := Nat.mul_le_mul hM_le h3M
        _ = C_M * (3 * C_M + 10) * (P ^ 4 * P ^ 4) := by ring
        _ = C_M * (3 * C_M + 10) * P ^ 8 := by rw [← Nat.pow_add]
    let E_mid := D_rc + 4
    have h6_amp : 6 ≤ D_amp := le_trans (by omega) (le_max_right (D_e * D_rc + 1) (D_rc + 14))
    have hrc_d_amp : D_rc ≤ D_amp :=
      le_trans (Nat.le_add_right _ 14) (le_max_right (D_e * D_rc + 1) (D_rc + 14))
    have h4_amp : 4 ≤ D_amp := le_trans (le_max_right (D_b * D_r + 2 * D_r) 4) hrc_d_amp
    have hle_pf : pf.length ≤ C_pf * P ^ D_amp := by
      change pf.length ≤ _ at hpf_len
      have hbnd := poly_am_proof_bound S_pi (encodeCNFW (rrefCNF F s)).length
        (rrefVarCount n F.length s) C_S C_rc C_M P 6 D_rc 4 E_mid D_amp hP1 hSpi hrc_len_le
        hM_le hM8 (hP_pow_mono (by dsimp only [E_mid, D_rc]; omega))
        (hP_pow_mono (by dsimp only [E_mid, D_rc]; omega))
        (hP_pow_mono (by dsimp only [E_mid, D_rc]; omega)) (hP_pow_mono (by omega))
        (hP_pow_mono (by dsimp only [E_mid, D_amp]; omega)) (hP_pow_mono h6_amp)
        (hP_pow_mono hrc_d_amp) (hP_pow_mono h4_amp)
      exact le_trans hpf_len hbnd
    exact ⟨pf, le_trans hle_pf (Nat.mul_le_mul_right _ (le_max_right _ _)), ham_eq ▸ hpf_acc⟩

/-- **Atserias–Müller (2020) `NP`-Hardness of Automating Resolution (Binary SAT Version):**
if `dagResVerifier` is `Automatable`, then binary-indexed CNF satisfiability `satWordBin`
is decidable in deterministic polynomial time (`SATCertificate.InP satWordBin`). -/
theorem automating_resolution_implies_satWordBin_inP (hAuto : Automatable dagResVerifier) :
    SATCertificate.InP satWordBin := by
  obtain ⟨prog, c, k, hauto⟩ := hAuto
  obtain ⟨C_amp, D_amp, hD_pos, h_amp⟩ := amReductionW_universal_bounds
  let C_tot := c * (2 * C_amp + 1) ^ k + 1
  let D_T := (k + 1) * D_amp
  let C_fin := C_amp + C_tot + 2
  let B_c := 2 * C_fin * (10 * D_T + 11) ^ D_T
  obtain ⟨m₀, hm₀1, hm₀_pow⟩ := exists_pow_two_gt_mul_pow B_c D_T
  let C_mult := 2 * D_T + m₀ + 1
  let Cw := 5 * C_mult - 1
  have hCw_succ : Cw + 1 = 5 * C_mult := by
    dsimp only [Cw, C_mult]; omega
  let bX : BWord → BWord := fun xs => List.replicate (C_tot * ((true :: xs).length + 1) ^ D_T) true
  let hw : BWord → BWord := fun xs => unaryMulW (unary (Cw + 1)) (clog2BoundW xs)
  let bW : BWord → BWord := fun xs => List.replicate (1 * ((hw xs).tail.length + 1) ^ D_T) true
  let budW : BWord → BWord := fun xs => List.replicate ((bX xs).length * (bW xs).length) true
  let pfRun : BWord → BWord := fun xs =>
    (evalTransducer prog (amReductionW Cw xs) ((budW xs).length + 1)).getD []
  let D_am : BWord → Bool := fun xs => checkDAGProofWord (amReductionW Cw xs) (pfRun xs)
  have hbX : CorePolyTimeFn bX :=
    core_comp (core_polyBudget C_tot D_T) (core_consBit_of core_id true)
  have hhw : CorePolyTimeFn hw :=
    core_unaryMul_of (core_const (unary (Cw + 1))) core_clog2BoundW
  have hbW : CorePolyTimeFn bW :=
    core_comp (core_polyBudget 1 D_T) (core_tailW_of hhw)
  have hbud : CorePolyTimeFn budW := by
    simpa only [budW, List.length_replicate] using core_unaryLenMul hbX hbW
  have hpfRun : CorePolyTimeFn pfRun :=
    core_evalTransducerBounded hbud (core_amReductionW Cw) prog
  have hD_core : CorePolyTimeFn (fun xs => [D_am xs]) :=
    (core_comp core_checkDAGProofWord (core_pair (core_amReductionW Cw) hpfRun)).of_eq fun xs => by
      simp only [D_am, fstWord_pairWord, sndWord_pairWord]
  have hD_inP : SATCertificate.InP D_am := corePolyTimeFn_bool_to_inP hD_core
  suffices heq : D_am = satWordBin by rwa [← heq]
  funext xs
  obtain ⟨n₀, F₀, kLog, hn₀1, hn₀le, hF₀len, hbc, hsat₀, hkLogW, hkLog1, _, hkLog_pow,
    hn_le, hw1, hn1, hs1, hs2, ham_eq, hsat_iff⟩ := amReductionW_spec Cw xs
  let w := (Cw + 1) * kLog
  let n := n₀ + (w + w + 20)
  let s := 24 * n * w
  let F := liftCNF n hn_le F₀
  let P := (xs.length + 2) * (w + 1)
  have hP1 : 1 ≤ P := by dsimp only [P]; nlinarith
  obtain ⟨hx_len, hsat_pf⟩ := h_amp Cw xs n₀ F₀ kLog hn₀le hF₀len hbc hkLogW hkLog1 hn_le
  have hbud_len : (budW xs).length = C_tot * P ^ D_T := by
    have hhw_eq : hw xs = unary w := by
      dsimp only [hw]; rw [hkLogW, unaryMulW_eq]
    dsimp only [budW, bX, bW]
    rw [List.length_replicate, List.length_replicate, List.length_replicate, hhw_eq,
      unary_tail_length, List.length_cons, Nat.one_mul, Nat.mul_assoc, ← Nat.mul_pow]
  by_cases hsat : satWordBin xs = true
  · rw [hsat]
    obtain ⟨β, hβ⟩ := hsat_iff.mp hsat
    obtain ⟨pf, hpf_len, hpf_acc⟩ := hsat_pf ⟨β, hβ⟩
    obtain ⟨pf_out, hpf_out_acc, hpf_out_ev⟩ := hauto (amReductionW Cw xs) pf hpf_acc
    have hP_amp : 1 ≤ P ^ D_amp := Nat.pow_pos hP1
    have hP_T : P ^ (k * D_amp) ≤ P ^ D_T :=
      Nat.pow_le_pow_right hP1 (Nat.mul_le_mul_right _ (Nat.le_succ _))
    have hsum_le : (amReductionW Cw xs).length + pf.length + 1 ≤ (2 * C_amp + 1) * P ^ D_amp := by
      calc (amReductionW Cw xs).length + pf.length + 1
          ≤ C_amp * P ^ D_amp + C_amp * P ^ D_amp + P ^ D_amp := by
            exact Nat.add_le_add (Nat.add_le_add hx_len hpf_len) hP_amp
        _ = (2 * C_amp + 1) * P ^ D_amp := by ring
    have hbud_le : c * ((amReductionW Cw xs).length + pf.length + 1) ^ k ≤ (budW xs).length + 1 := by
      have hp := Nat.pow_le_pow_left hsum_le k
      rw [Nat.mul_pow, ← Nat.pow_mul] at hp
      have hm := Nat.mul_le_mul_left c hp
      have hc1 : c * ((2 * C_amp + 1) ^ k * P ^ (D_amp * k)) ≤ C_tot * P ^ D_T := by
        rw [Nat.mul_comm D_amp k]
        calc c * ((2 * C_amp + 1) ^ k * P ^ (k * D_amp))
            = (c * (2 * C_amp + 1) ^ k) * P ^ (k * D_amp) := by ring
          _ ≤ C_tot * P ^ D_T := Nat.mul_le_mul (Nat.le_succ _) hP_T
      rw [hbud_len]
      omega
    have hev : evalTransducer prog (amReductionW Cw xs) ((budW xs).length + 1) = some pf_out := by
      rw [evalTransducer_spec] at hpf_out_ev ⊢
      obtain ⟨t, ht, fin, hex, ho⟩ := hpf_out_ev
      exact ⟨t, Nat.le_trans ht hbud_le, fin, hex, ho⟩
    have hrun : pfRun xs = pf_out := by dsimp only [pfRun]; rw [hev]; rfl
    dsimp only [D_am]
    rw [hrun, ham_eq]
    exact (dagResVerifier_accepts_formula_iff (rrefCNF F s).toFormula pf_out).mp
      (ham_eq ▸ hpf_out_acc)
  · have hnsat : satWordBin xs = false := Bool.eq_false_iff.mpr hsat
    rw [hnsat]
    by_contra hD_true
    have hD_t : D_am xs = true := Bool.eq_true_of_not_eq_false hD_true
    have hunsat0 : ¬ ∃ α : Fin n₀ → Bool, F₀.eval α = true := by
      intro h; rw [hsat₀.mpr h] at hnsat; cases hnsat
    have hunsat : CNF.Unsatisfiable F := unsat_liftCNF_of_not_sat hn_le hunsat0
    have hchk : checkDAGProofWord (encodeFormula (rrefCNF F s).toFormula) (pfRun xs) = true := by
      simpa [D_am, ham_eq] using hD_t
    have hacc := (dagResVerifier_accepts_formula_iff (rrefCNF F s).toFormula (pfRun xs)).mpr hchk
    obtain ⟨π, hπ_sz⟩ := dagResVerifier_accepts_cnf_sound hacc
    have hpf_len : (pfRun xs).length ≤ (amReductionW Cw xs).length + ((budW xs).length + 1) + 1 := by
      dsimp only [pfRun]
      cases hev : evalTransducer prog (amReductionW Cw xs) ((budW xs).length + 1) with
      | none => simp
      | some out => exact evalTransducer_output_length_le hev
    have hP_amp_T : P ^ D_amp ≤ P ^ D_T :=
      Nat.pow_le_pow_right hP1 (Nat.le_mul_of_pos_left D_amp (Nat.succ_pos _))
    have hP_T_pos : 1 ≤ P ^ D_T := Nat.pow_pos hP1
    have hpi_ub : π.size ≤ C_fin * P ^ D_T := by
      have hx_T : (amReductionW Cw xs).length ≤ C_amp * P ^ D_T :=
        le_trans hx_len (Nat.mul_le_mul_left _ hP_amp_T)
      rw [hbud_len] at hpf_len
      have htot : π.size ≤ C_amp * P ^ D_T + C_tot * P ^ D_T + 2 * P ^ D_T := by
        have := le_trans hπ_sz hpf_len
        omega
      calc π.size ≤ C_amp * P ^ D_T + C_tot * P ^ D_T + 2 * P ^ D_T := htot
        _ = C_fin * P ^ D_T := by dsimp only [C_fin]; ring
    have hlb := rref_unsat_size_lower_bound hn1 hw1 hs1 hs2 F hunsat π
    let M_exp := (2 * D_T + m₀) * kLog
    have hw_sub : 5 * M_exp ≤ w - 1 := by
      have h5k : 1 ≤ 5 * kLog := by omega
      have hweq : w = 5 * M_exp + 5 * kLog := by dsimp only [w, M_exp, C_mult]; rw [hCw_succ]; ring
      omega
    have hpow4 := four_pow_ge_of_ge_five_mul hw_sub
    have hexp_ge : m₀ + 2 * D_T * kLog ≤ 2 * M_exp := by
      have hm_k : m₀ ≤ m₀ * kLog := Nat.le_mul_of_pos_right m₀ hkLog1
      have hM_eq : 2 * M_exp = 2 * (2 * D_T * kLog) + 2 * (m₀ * kLog) := by
        dsimp only [M_exp]; ring
      omega
    have hX_pow : (xs.length + 2) ^ D_T ≤ 2 ^ (D_T * kLog) := by
      have hlt : xs.length + 2 ≤ 2 ^ kLog := le_of_lt hkLog_pow
      calc (xs.length + 2) ^ D_T ≤ (2 ^ kLog) ^ D_T := Nat.pow_le_pow_left hlt D_T
        _ = 2 ^ (D_T * kLog) := by rw [← Nat.pow_mul, Nat.mul_comm]
    have hW_pow : (w + 1) ^ D_T ≤ (10 * D_T + 11) ^ D_T * m₀ ^ D_T * 2 ^ (D_T * kLog) := by
      have hw1_le : w + 1 ≤ ((10 * D_T + 11) * m₀) * kLog := by
        have hweq : w + 1 = (10 * D_T + 5 * m₀ + 5) * kLog + 1 := by
          dsimp only [w]; rw [hCw_succ]; dsimp only [C_mult]; ring
        have h10 : 10 * D_T ≤ 10 * D_T * m₀ := Nat.le_mul_of_pos_right _ hm₀1
        have h11 : 10 * D_T * m₀ + 11 * m₀ = (10 * D_T + 11) * m₀ := by ring
        have hcoeff : 10 * D_T + 5 * m₀ + 6 ≤ (10 * D_T + 11) * m₀ := by omega
        calc w + 1 = (10 * D_T + 5 * m₀ + 5) * kLog + 1 := hweq
          _ ≤ (10 * D_T + 5 * m₀ + 5) * kLog + kLog := Nat.add_le_add_left hkLog1 _
          _ = (10 * D_T + 5 * m₀ + 6) * kLog := by ring
          _ ≤ ((10 * D_T + 11) * m₀) * kLog := Nat.mul_le_mul_right kLog hcoeff
      have hk_2 : kLog ≤ 2 ^ kLog := le_trans (Nat.le_succ _) (nat_add_one_le_two_pow kLog)
      have hw_p := Nat.pow_le_pow_left (le_trans hw1_le (Nat.mul_le_mul_left _ hk_2)) D_T
      rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm kLog D_T] at hw_p
      exact hw_p
    have hP_pow : P ^ D_T ≤ (10 * D_T + 11) ^ D_T * m₀ ^ D_T * 2 ^ (2 * D_T * kLog) := by
      dsimp only [P]
      rw [Nat.mul_pow]
      calc (xs.length + 2) ^ D_T * (w + 1) ^ D_T
          ≤ 2 ^ (D_T * kLog) * ((10 * D_T + 11) ^ D_T * m₀ ^ D_T * 2 ^ (D_T * kLog)) :=
            Nat.mul_le_mul hX_pow hW_pow
        _ = (10 * D_T + 11) ^ D_T * m₀ ^ D_T * (2 ^ (D_T * kLog) * 2 ^ (D_T * kLog)) := by ring
        _ = (10 * D_T + 11) ^ D_T * m₀ ^ D_T * 2 ^ (2 * D_T * kLog) := by
            rw [← Nat.pow_add, show D_T * kLog + D_T * kLog = 2 * D_T * kLog by ring]
    have h2Cpi : 2 * π.size < 2 ^ (2 * M_exp) := by
      have h1 : 2 * π.size ≤ (B_c * m₀ ^ D_T) * 2 ^ (2 * D_T * kLog) := by
        calc 2 * π.size ≤ 2 * (C_fin * P ^ D_T) := Nat.mul_le_mul_left 2 hpi_ub
          _ ≤ 2 * (C_fin * ((10 * D_T + 11) ^ D_T * m₀ ^ D_T * 2 ^ (2 * D_T * kLog))) :=
              Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hP_pow)
          _ = (B_c * m₀ ^ D_T) * 2 ^ (2 * D_T * kLog) := by dsimp only [B_c]; ring
      have h2 : (B_c * m₀ ^ D_T) * 2 ^ (2 * D_T * kLog) < 2 ^ m₀ * 2 ^ (2 * D_T * kLog) :=
        Nat.mul_lt_mul_of_pos_right hm₀_pow (Nat.pow_pos (by decide))
      have h3 : 2 ^ m₀ * 2 ^ (2 * D_T * kLog) ≤ 2 ^ (2 * M_exp) := by
        rw [← Nat.pow_add]
        exact Nat.pow_le_pow_right (by decide) hexp_ge
      exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 h3)
    have hmul : (2 * π.size) * 3 ^ (w - 1) < 2 ^ (2 * M_exp) * 3 ^ (w - 1) :=
      Nat.mul_lt_mul_of_pos_right h2Cpi (Nat.pow_pos (by decide))
    have hcontra : 2 * 3 ^ (w - 1) * π.size < 4 ^ (w - 1) := by
      calc 2 * 3 ^ (w - 1) * π.size = (2 * π.size) * 3 ^ (w - 1) := by ring
        _ < 2 ^ (2 * M_exp) * 3 ^ (w - 1) := hmul
        _ ≤ 4 ^ (w - 1) := hpow4
    change 4 ^ (w - 1) ≤ 2 * 3 ^ (w - 1) * π.size at hlb
    omega

/-- **Atserias–Müller (2020) `NP`-Hardness of Automating Resolution
(`automating_resolution_is_np_hard`):** if `dagResVerifier` is `Automatable`, then `P = NP`
(`SATCertificate.InP SATCertificate.satWord`), proved via `amReductionW`, `rref_sat_poly_bound`,
`rref_unsat_size_lower_bound`, and `BinarySATCodecBridge.inP_satWordBin_iff_inP_satWord`. -/
theorem automating_resolution_is_np_hard (hAuto : Automatable dagResVerifier) :
    SATCertificate.InP SATCertificate.satWord :=
  inP_satWordBin_iff_inP_satWord.mp (automating_resolution_implies_satWordBin_inP hAuto)

/-- **Grand Unified Proof-Automatability & `NP`-Hardness Synthesis
(`proof_automatability_barriers_synthesis`):** combines all landmark proof-complexity
automatability theorems across Pudlák (2003), Krajíček–Pudlák (1998), and Atserias–Müller (2020):
1. `WeaklyAutomatable V ↔ PolyDistinguishesCanonPair V` (`weaklyAutomatable_iff_poly_distinguisher_sat_ref`).
2. Weak automatability yields poly-size circuit interpolants (`weaklyAutomatable_splitTwin_interpolant`).
3. Extended Frege verifiers are neither weakly automatable nor automatable under cryptographic
   commitments (`ef_not_weaklyAutomatable_of_crypto_commitment`).
4. Any automatable `p`-optimal system puts all disjoint `NP`-pairs into `P`
   (`p_optimal_and_automatable_bridge`).
5. Automating `DAGRes` implies `P = NP` (`automating_resolution_is_np_hard`). -/
theorem proof_automatability_barriers_synthesis :
    (∀ V : CookReckhowVerifier, WeaklyAutomatable V ↔ PolyDistinguishesCanonPair V) ∧
    (∀ {V : CookReckhowVerifier}, WeaklyAutomatable V →
      ∃ cI kI, ∀ {nA nB nZ : Nat}
        (split : PNP.BoundedDepthFregeAndInterpolation.SplitCNF nA nB nZ) (s : Nat),
        (∀ z : PNP.FiniteSearch.Assignment nZ,
          (∃ y, split.evalB y z = true) →
          ∃ pf, V.accepts (encodeFormula (splitTwinCNF split z).toFormula) pf = true ∧
            pf.length ≤ s) →
        ∃ I : PNP.BoundedDepthFregeAndInterpolation.InterpCircuit nZ, I.WellFormed ∧
          I.size ≤ cI * ((encodeFormula (splitTwinCNF split (fun _ => false)).toFormula).length +
            s + 1) ^ kI ∧
          (∀ z, (∃ x, split.evalA x z = true) → I.eval z = false) ∧
          (∀ z, (∃ y, split.evalB y z = true) → I.eval z = true)) ∧
    (∀ {V : CookReckhowVerifier}, SimulatesEF V →
      (∀ C : PNP.BoundedDepthFregeAndInterpolation.CryptoCommitmentPair, ∀ {cRef kRef : Nat},
        (∀ n : Nat,
          ∃ π : PNP.ExtendedFregeTFNPWitnessing.EFProof (C.toDisjointPair.splitCNF n).toCNF,
            π.size + (C.toDisjointPair.splitCNF n).toCNF.length ≤ cRef * (n + 1) ^ kRef) →
        ¬WeaklyAutomatable V ∧ ¬Automatable V)) ∧
    (∀ {U : CookReckhowVerifier}, IsPOptimalProofSystem U → Automatable U →
      ∀ P : ClockedDisjointNPPair, ∃ sep : BWord → Bool,
        SATCertificate.InP sep ∧ (∀ x, P.A x = true → sep x = false) ∧
        (∀ x, P.B x = true → sep x = true)) ∧
    (Automatable dagResVerifier → SATCertificate.InP SATCertificate.satWord) :=
  ⟨weaklyAutomatable_iff_poly_distinguisher_sat_ref,
   fun hW => weaklyAutomatable_splitTwin_interpolant hW,
   fun hSim C _ _ hRef => ef_not_weaklyAutomatable_of_crypto_commitment C hRef hSim,
   fun hOpt hAuto => (p_optimal_and_automatable_bridge hOpt hAuto).2.1,
   automating_resolution_is_np_hard⟩

end ResolutionAutomatabilityNP

end PNP.ResolutionAutomatabilityHardness
