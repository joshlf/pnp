import PNP.ViPHFixedNormalForm

/-!
# Self-Certifying `Δ^p_i` Coverage Advice from KPT Protocols

Turns the combinatorial covering advice of `ViPHKPTCoveringGame` / `ViPHKPTSemantics` into a
polynomial-time oracle computation. For a batch layout `B` and a KPT protocol `P` (with Student
moves in `FP^{Σ^p_{lvl}}`), the coverage of an input `x` by an advice context is decided by an
`FP^{Σ^p_{lvl}}` simulation of the restricted honest Teacher run. The decision is *sound for every
advice word* (a positive answer always exhibits a valid witness of the right length) and complete
for the advice produced by `exists_covering_advice`.

## Sections
1. `CorePolyTimeFn` helpers: packed constant-length lists, constant-index lookup, slices.
2. The kernel-check evaluator `phiB` (witness length and `ψ`) inside `FP^{Σ^p_{lvl}}`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.SecondOrderPHHierarchy

open PNP.ParisWilkieAC0FregeIndependence hiding Word
open PNP.BoundedDepthFregeAndInterpolation
open PNP.SecondOrderBoundedArith
open PNP.HeytingRefutationLattice hiding Word
open PNP.HeytingFPBinaryBridge

namespace DeltaAdvice

/-! ## Section 1: Core Helpers -/

/-- Packing a mapped list of words is polynomial time. -/
theorem core_packWords_map {α : Type} (g : α → List Bool → List Bool) :
    ∀ l : List α, (∀ a ∈ l, CorePolyTimeFn (g a)) →
      CorePolyTimeFn (fun x => packWords (l.map (fun a => g a x)))
  | [], _ => (core_const []).of_eq fun _ => rfl
  | a :: l, h => by
      have h1 := h a List.mem_cons_self
      have h2 := core_packWords_map g l (fun b hb => h b (List.mem_cons_of_mem _ hb))
      exact (core_pair h1 h2).of_eq fun _ => rfl

/-- Bit lookup expressed through `drop` and `headD`. -/
theorem lookup_eq_headD_drop (S : List Bool) (j : Nat) :
    OracleCircuit.lookup S j = (S.drop j).headD false := by
  unfold OracleCircuit.lookup
  induction S generalizing j with
  | nil => cases j <;> rfl
  | cons a S ih =>
      cases j with
      | zero => rfl
      | succ j =>
        simp only [List.getElem?_cons_succ, List.drop_succ_cons]
        exact ih j

/-- Lookup at a fixed position is polynomial time. -/
theorem core_lookupConst {f : List Bool → List Bool} (hf : CorePolyTimeFn f) (j : Nat) :
    CorePolyTimeFn (fun x => [OracleCircuit.lookup (f x) j]) :=
  (core_headBool (core_drop hf (core_const (List.replicate j true)))).of_eq fun x => by
    simp [lookup_eq_headD_drop]

/-- Computable slice: `M = |W₀|` bits of `S` starting at `off`, padded by `W₀`. -/
def sliceC (S W₀ : List Bool) (off : Nat) : List Bool := (S.drop off ++ W₀).take W₀.length

/-- The computable slice agrees with the witness slice. -/
theorem sliceC_eq_sliceW (S : List Bool) (K M j : Nat) :
    sliceC S (List.replicate M false) (K + j * M) = BatchLayout.sliceW S K M j := by
  unfold sliceC BatchLayout.sliceW
  refine List.ext_getElem (by simp) (fun b h1 h2 => ?_)
  simp only [List.length_replicate, List.length_take, List.length_append, List.length_drop] at h1
  simp only [List.getElem_take, List.getElem_map, List.getElem_range]
  rw [lookup_eq_headD_drop]
  by_cases hb : b < (S.drop (K + j * M)).length
  · rw [List.getElem_append_left hb]
    have : (S.drop (K + (j * M + b))) = (S.drop (K + j * M)).drop b := by
      rw [List.drop_drop]; congr 1; omega
    rw [this, List.headD_eq_head?_getD, List.head?_drop, List.getElem?_eq_getElem hb]
    rfl
  · rw [List.getElem_append_right (by omega)]
    simp only [List.getElem_replicate]
    have hlen : (S.drop (K + (j * M + b))) = [] := by
      apply List.drop_eq_nil_of_le
      simp only [List.length_drop] at hb
      omega
    rw [hlen]
    rfl

/-- Computable slicing is polynomial time. -/
theorem core_sliceC {f g : List Bool → List Bool} (hf : CorePolyTimeFn f) (hg : CorePolyTimeFn g)
    (c d : Nat) :
    CorePolyTimeFn (fun x => sliceC (f x) (g x) (c + d * (g x).length)) := by
  have hoff : CorePolyTimeFn (fun x =>
      List.replicate c true ++ (List.range d).flatMap (fun _ => g x)) := by
    refine core_append (core_const _) ?_
    induction d with
    | zero => exact (core_const []).of_eq fun _ => by simp
    | succ d ih =>
        exact (core_append ih hg).of_eq fun x => by simp [List.range_succ, List.flatMap_append]
  have hlen : ∀ x, (List.replicate c true ++ (List.range d).flatMap (fun _ => g x)).length =
      c + d * (g x).length := by
    intro x
    simp only [List.length_append, List.length_replicate]
    congr 1
    clear hoff
    induction d with
    | zero => simp
    | succ d ih =>
        simp only [List.range_succ, List.flatMap_append, List.length_append, ih,
          List.flatMap_singleton]
        ring
  exact (core_take (core_append (core_drop hf hoff) hg) hg).of_eq fun x => by
    simp only [sliceC, hlen]

/-! ## Section 2: The Kernel Check `phiB` -/

/-- Kernel-check formula: the witness has the prescribed length and `ψ` holds. -/
def chkForm (B : BatchLayout) : SOFormula := .and (.s0 (.eq (.len 1) B.mLen0)) B.ψ

/-- String environment of a pair word: `0 ↦ fstWord z`, `1 ↦ sndWord z`, otherwise empty. -/
def pairEnv (z : List Bool) (U : Nat) : List Bool :=
  if U = 0 then fstWord z else if U = 1 then sndWord z else []

/-- Kernel check on pair words `z = pairWord x w`. -/
def phiB (B : BatchLayout) (z : List Bool) : Bool := evalSOBool (fun _ => 0) (pairEnv z) (chkForm B)

private theorem evalLen_closed (ρ L : Nat → Nat) :
    ∀ t : NumTerm, (∀ x, numHasNumVar x t = false) → (∀ U, U ≠ 0 → t.hasStrVar U = false) →
      t.evalLen ρ L = t.evalLen (fun _ => 0) (fun _ => L 0)
  | .var x, hn, _ => by have := hn x; simp [numHasNumVar] at this
  | .zero, _, _ | .one, _, _ => rfl
  | .len Z, _, hs => by
      by_cases hZ : Z = 0
      · subst hZ; rfl
      · have := hs Z hZ; simp [NumTerm.hasStrVar] at this
  | .add a b, hn, hs | .mul a b, hn, hs => by
      have hna : ∀ x, numHasNumVar x a = false := fun x => by
        have := hn x; simp only [numHasNumVar, Bool.or_eq_false_iff] at this; exact this.1
      have hnb : ∀ x, numHasNumVar x b = false := fun x => by
        have := hn x; simp only [numHasNumVar, Bool.or_eq_false_iff] at this; exact this.2
      have hsa : ∀ U, U ≠ 0 → a.hasStrVar U = false := fun U hU => by
        have := hs U hU; simp only [NumTerm.hasStrVar, Bool.or_eq_false_iff] at this; exact this.1
      have hsb : ∀ U, U ≠ 0 → b.hasStrVar U = false := fun U hU => by
        have := hs U hU; simp only [NumTerm.hasStrVar, Bool.or_eq_false_iff] at this; exact this.2
      simp only [NumTerm.evalLen, evalLen_closed ρ L a hna hsa, evalLen_closed ρ L b hnb hsb]

/-- The pair environment of `pairWord x w` assigns `x` and `w`. -/
theorem pairEnv_pair (x w : List Bool) :
    pairEnv (pairWord x w) = updateEnv (updateEnv (fun _ => []) 0 x) 1 w := by
  funext U
  by_cases h0 : U = 0
  · subst h0; simp [pairEnv, updateEnv]
  · by_cases h1 : U = 1
    · subst h1; simp [pairEnv, updateEnv]
    · simp [pairEnv, updateEnv, h0, h1]

/-- Semantics of the kernel check. -/
theorem phiB_pair (B : BatchLayout) (hV : B.Valid) (x w : List Bool) :
    phiB B (pairWord x w) = true ↔ w.length = B.mVal x.length ∧ B.phiψ x w := by
  unfold phiB
  rw [evalSOBool_iff_satSO, pairEnv_pair]
  have hM : NumTerm.eval (fun _ => 0) (updateEnv (updateEnv (fun _ => []) 0 x) 1 w) B.mLen0 =
      B.mVal x.length := by
    unfold NumTerm.eval
    rw [evalLen_closed _ _ B.mLen0 hV.mLen0_closed_num hV.mLen0_str_zero]
    simp [BatchLayout.mVal, updateEnv]
  simp only [chkForm, satSO, satSigmaB0, hM, decide_eq_true_eq]
  simp [NumTerm.eval, NumTerm.evalLen, updateEnv, BatchLayout.phiψ]

/-- The kernel check is computable in `FP^{Σ^p_{lvl}}` for a `Π^B_{lvl}` kernel. -/
theorem phiB_fp (B : BatchLayout) {lvl : Nat} (hl : 1 ≤ lvl) (hψ : IsPiB lvl B.ψ = true) :
    InBM_FP_SigmaP lvl (fun z => [phiB B z]) := by
  have hrank : IsSigmaOrPiB lvl (chkForm B) = true := by
    obtain ⟨k, rfl⟩ : ∃ k, lvl = k + 1 := ⟨lvl - 1, by omega⟩
    simp only [IsSigmaOrPiB, chkForm, Bool.or_eq_true, isPiB_succ_and, hψ, Bool.and_true]
    right
    rfl
  refine inBM_FP_SigmaP_of_sigmaOrPi_eval (ρFn := fun _ _ => 0) (σFn := fun z U => pairEnv z U)
    (chkForm B) hrank (fun _ => (core_const []).of_eq fun _ => rfl) (fun U => ?_)
  by_cases h0 : U = 0
  · subst h0; exact core_fst.of_eq fun z => by simp [pairEnv]
  · by_cases h1 : U = 1
    · subst h1; exact core_snd.of_eq fun z => by simp [pairEnv]
    · exact (core_const []).of_eq fun z => by simp [pairEnv, h0, h1]

/-! ## Section 3: Computable Teacher, Encodings, and Protocol Moves -/

/-- Computable restricted Teacher scanning slots `j, j+1, …` (fuel `f`): the advice word of the
first under-claimed slot `≠ p`, otherwise slot `p` of the advice (the fallback word). -/
def teachFrom (p : Nat) (S wsW : List Bool) : Nat → Nat → List Bool
  | 0, _ => getSlot p wsW
  | f + 1, j => if j ≠ p ∧ OracleCircuit.lookup S j = false then getSlot j wsW
      else teachFrom p S wsW f (j + 1)

/-- The computable Teacher reveals the first under-claimed slot when one exists. -/
theorem teachFrom_found (p : Nat) (S wsW : List Bool) (j₀ : Nat) :
    ∀ (f j : Nat), j ≤ j₀ → j₀ < j + f → j₀ ≠ p → OracleCircuit.lookup S j₀ = false →
      (∀ j', j ≤ j' → j' < j₀ → j' ≠ p → OracleCircuit.lookup S j' = true) →
      teachFrom p S wsW f j = getSlot j₀ wsW
  | 0, j, h1, h2, _, _, _ => by omega
  | f + 1, j, h1, h2, hp, hs, hmin => by
      unfold teachFrom
      by_cases hj : j = j₀
      · subst hj; simp [hp, hs]
      · split_ifs with hcond
        · exfalso
          have := hmin j (le_refl _) (by omega) hcond.1
          rw [hcond.2] at this
          exact Bool.false_ne_true this
        · exact teachFrom_found p S wsW j₀ f (j + 1) (by omega) (by omega) hp hs
            (fun j' h1' h2' => hmin j' (by omega) h2')

/-- The computable Teacher replies with the fallback word when no slot is under-claimed. -/
theorem teachFrom_none (p : Nat) (S wsW : List Bool) :
    ∀ (f j : Nat), (∀ j', j ≤ j' → j' < j + f → j' ≠ p → OracleCircuit.lookup S j' = true) →
      teachFrom p S wsW f j = getSlot p wsW
  | 0, _, _ => rfl
  | f + 1, j, h => by
      unfold teachFrom
      split_ifs with hcond
      · exfalso
        have := h j (le_refl _) (by omega) hcond.1
        rw [hcond.2] at this
        exact Bool.false_ne_true this
      · exact teachFrom_none p S wsW f (j + 1) (fun j' h1 h2 => h j' (by omega) (by omega))

open Classical in
/-- The computable Teacher agrees with the restricted honest Teacher of the batch slot game. -/
theorem teachFrom_eq_teach (B : BatchLayout) (n r p : Nat) (S wsW : List Bool)
    (ws : Nat → List Bool) (hws : ∀ j < r, j ≠ p → getSlot j wsW = ws j)
    (hfb : getSlot p wsW = List.replicate (B.mVal n) false) :
    teachFrom p S wsW r 0 = ((B.game n r).teach ws (some p) S).1 := by
  unfold KPTGame.SlotGame.teach
  split_ifs with h
  · have hs := Nat.find_spec h
    have hfr : Nat.find h < r := hs.1
    have hfp : Nat.find h ≠ p := fun he => hs.2.1 (by rw [he])
    have hfs : OracleCircuit.lookup S (Nat.find h) = false := hs.2.2
    have hmin : ∀ j', j' < Nat.find h → j' ≠ p → OracleCircuit.lookup S j' = true := by
      intro j' hj' hjp
      by_contra hc
      exact Nat.find_min h hj' ⟨(by omega : j' < r), fun he => hjp (Option.some.inj he),
        (by simp only [BatchLayout.game]; simpa using hc)⟩
    rw [teachFrom_found p S wsW (Nat.find h) r 0 (Nat.zero_le _) (by omega) hfp hfs
      (fun j' _ h2 hjp => hmin j' h2 hjp)]
    exact hws _ hfr hfp
  · rw [teachFrom_none p S wsW r 0 (fun j' _ h2 hjp => ?_), hfb]
    · rfl
    · by_contra hc
      exact h ⟨j', (by omega : j' < r), fun he => hjp (Option.some.inj he),
        by simp only [BatchLayout.game]; simpa using hc⟩

/-- The computable Teacher is polynomial time. -/
theorem core_teachFrom (p : Nat) {Sf wf : List Bool → List Bool} (hS : CorePolyTimeFn Sf)
    (hw : CorePolyTimeFn wf) : ∀ (f j : Nat),
      CorePolyTimeFn (fun x => teachFrom p (Sf x) (wf x) f j)
  | 0, _ => (core_getSlot p hw).of_eq fun _ => rfl
  | f + 1, j => by
      have hc : CorePolyTimeFn (fun x => [decide (j ≠ p) && !OracleCircuit.lookup (Sf x) j]) := by
        by_cases hjp : j = p
        · exact (core_const [false]).of_eq fun x => by simp [hjp]
        · exact (core_notBool (core_lookupConst hS j)).of_eq fun x => by simp [hjp]
      exact (core_iteBool hc (core_getSlot j hw) (core_teachFrom p hS hw f (j + 1))).of_eq
        fun x => by
          by_cases hjp : j = p <;> cases hl : OracleCircuit.lookup (Sf x) j <;>
            simp [teachFrom, hjp, hl]

/-- Batch environment word with packed batch `Pk` (cf. `BatchLayout.encTuple`). -/
def encP (B : BatchLayout) (n K : Nat) (Pk : List Bool) : List Bool :=
  encodeEnv B.kVar B.BVar (fun y => if y = B.nVar then n else if y = B.kVar then K else 0)
    (fun Y => if Y = B.BVar then Pk else [])

/-- Tuple encodings agree with the computable encoding of packed inputs. -/
theorem encTuple_eq_encP (B : BatchLayout) (n K : Nat) (u : Nat → List Bool) :
    B.encTuple n K u = encP B n K (BatchLayout.packT K u) := rfl

/-- The computable tuple encoding is polynomial time. -/
theorem core_encP (B : BatchLayout) (K : Nat) {xf Pf : List Bool → List Bool}
    (hx : CorePolyTimeFn xf) (hP : CorePolyTimeFn Pf) :
    CorePolyTimeFn (fun z => encP B (xf z).length K (Pf z)) := by
  have hkn : B.kVar ≠ B.nVar := by dsimp only [BatchLayout.kVar]; omega
  unfold encP encodeEnv
  refine core_pair (core_packWords_map
      (fun y z => List.replicate (if y = B.nVar then (xf z).length else if y = B.kVar then K else 0)
        true) _ (fun y _ => ?_)) (core_packWords_map (fun Y z => if Y = B.BVar then Pf z else [])
      _ (fun Y _ => ?_))
  · by_cases h1 : y = B.nVar
    · exact (core_toUnary hx).of_eq fun z => by simp [h1]
    · by_cases h2 : y = B.kVar
      · exact (core_const (List.replicate K true)).of_eq fun z => by simp [h1, h2, hkn]
      · exact (core_const []).of_eq fun z => by simp [h1, h2]
  · by_cases h : Y = B.BVar
    · exact hP.of_eq fun z => by simp [h]
    · exact (core_const []).of_eq fun z => by simp [h]

/-- Student moves of a KPT protocol are `FP^{Σ^p_{lvl}}` functions. -/
theorem moveAt_fp {lvl : Nat} : ∀ {r : Nat} (P : SOKPTProtocol lvl r) (k : Nat),
    InBM_FP_SigmaP lvl (BatchLayout.moveAt P k)
  | _, .single _ hf, _ => hf.of_eq fun _ => rfl
  | _, .step _ hf _, 0 => hf.of_eq fun _ => rfl
  | _, .step _ _ next, k + 1 => (moveAt_fp next k).of_eq fun _ => rfl

/-! ## Section 4: Per-Context Coverage Computation -/

variable (B : BatchLayout) {lvl r : Nat} (P : SOKPTProtocol lvl r)

/-- Input component of a coverage query `z = pairWord x ctx`. -/
def cX (z : List Bool) : List Bool := fstWord z
/-- Unary slot index `p` of the context. -/
def cP (z : List Bool) : List Bool := fstWord (sndWord z)
/-- Packed inputs of the slots before `p`. -/
def cPre (z : List Bool) : List Bool := fstWord (sndWord (sndWord z))
/-- Packed inputs of the slots after `p`. -/
def cSuf (z : List Bool) : List Bool := fstWord (sndWord (sndWord (sndWord z)))
/-- Packed advice witnesses (slot `p` holds the fallback word). -/
def cWs (z : List Bool) : List Bool := sndWord (sndWord (sndWord (sndWord z)))

/-- Context word `(p, pre, suf, ws)`. -/
def mkCtx (p : Nat) (pre suf wsW : List Bool) : List Bool :=
  pairWord (List.replicate p true) (pairWord pre (pairWord suf wsW))

/-- Extracting the input from a context word is polynomial time. -/
theorem core_cX : CorePolyTimeFn cX := core_fst
/-- Extracting the slot index from a context word is polynomial time. -/
theorem core_cP : CorePolyTimeFn cP := core_fst_of core_snd
/-- Extracting the prefix inputs from a context word is polynomial time. -/
theorem core_cPre : CorePolyTimeFn cPre := core_fst_of (core_snd_of core_snd)
/-- Extracting the suffix inputs from a context word is polynomial time. -/
theorem core_cSuf : CorePolyTimeFn cSuf := core_fst_of (core_snd_of (core_snd_of core_snd))
/-- Extracting the packed advice witnesses from a context word is polynomial time. -/
theorem core_cWs : CorePolyTimeFn cWs := core_snd_of (core_snd_of (core_snd_of core_snd))

/-- History word after `k` simulated rounds of the restricted run for slot `p`. -/
def histC (p : Nat) : Nat → List Bool → List Bool
  | 0, z => encP B (cX z).length r (cPre z ++ cX z ++ cSuf z)
  | k + 1, z => pairWord (histC p k z)
      (teachFrom p (BatchLayout.moveAt P k (histC p k z)) (cWs z) r 0)

/-- Round-`k` claim test for slot `p`: selected with a valid witness of the right length. -/
def claimC (p k : Nat) (z : List Bool) : Bool :=
  OracleCircuit.lookup (BatchLayout.moveAt P k (histC B P p k z)) p &&
    phiB B (pairWord (cX z) (sliceC (BatchLayout.moveAt P k (histC B P p k z))
      (getSlot p (cWs z)) (r + p * (getSlot p (cWs z)).length)))

/-- Coverage for a fixed slot `p`: some round validly claims slot `p`. -/
def covFix (p : Nat) (z : List Bool) : Bool := (List.range r).any (fun k => claimC B P p k z)

/-- Coverage of `x` by the context in `z = pairWord x ctx`. -/
def covCtx (z : List Bool) : Bool :=
  (List.range r).any (fun p => decide ((cP z).length = p) && covFix B P p z)

/-- The computed history is in `FP^{Σ^p_lvl}`. -/
theorem histC_fp (p : Nat) : ∀ k, InBM_FP_SigmaP lvl (histC B P p k)
  | 0 => corePolyTimeFn_to_inBM_FP_SigmaP
      (core_encP B r core_cX (core_append (core_append core_cPre core_cX) core_cSuf))
  | k + 1 => by
      have hS : InBM_FP_SigmaP lvl (fun z => BatchLayout.moveAt P k (histC B P p k z)) :=
        inBM_FP_SigmaP_comp (moveAt_fp P k) (histC_fp p k)
      have hT : InBM_FP_SigmaP lvl (fun z =>
          (fun q => teachFrom p (fstWord q) (sndWord q) r 0)
            (pairWord (BatchLayout.moveAt P k (histC B P p k z)) (cWs z))) :=
        inBM_FP_SigmaP_comp (corePolyTimeFn_to_inBM_FP_SigmaP (core_teachFrom p core_fst core_snd r 0))
          (inBM_FP_SigmaP_pair hS (corePolyTimeFn_to_inBM_FP_SigmaP core_cWs))
      exact (inBM_FP_SigmaP_pair (histC_fp p k) hT).of_eq fun z => by
        simp [histC]

/-- The computed claim test is in `FP^{Σ^p_lvl}`. -/
theorem claimC_fp (hl : 1 ≤ lvl) (hψ : IsPiB lvl B.ψ = true) (p k : Nat) :
    InBM_FP_SigmaP lvl (fun z => [claimC B P p k z]) := by
  have hS : InBM_FP_SigmaP lvl (fun z => BatchLayout.moveAt P k (histC B P p k z)) :=
    inBM_FP_SigmaP_comp (moveAt_fp P k) (histC_fp B P p k)
  have hL : InBM_FP_SigmaP lvl (fun z =>
      [OracleCircuit.lookup (BatchLayout.moveAt P k (histC B P p k z)) p]) :=
    inBM_FP_SigmaP_comp (corePolyTimeFn_to_inBM_FP_SigmaP (core_lookupConst core_id p)) hS
  have hslice : CorePolyTimeFn (fun q => sliceC (fstWord q) (getSlot p (sndWord q))
      (r + p * (getSlot p (sndWord q)).length)) :=
    core_sliceC core_fst (core_getSlot p core_snd) r p
  have hW : InBM_FP_SigmaP lvl (fun z => pairWord (cX z)
      ((fun q => sliceC (fstWord q) (getSlot p (sndWord q)) (r + p * (getSlot p (sndWord q)).length))
        (pairWord (BatchLayout.moveAt P k (histC B P p k z)) (cWs z)))) :=
    inBM_FP_SigmaP_pair (corePolyTimeFn_to_inBM_FP_SigmaP core_cX)
      (inBM_FP_SigmaP_comp (corePolyTimeFn_to_inBM_FP_SigmaP hslice)
        (inBM_FP_SigmaP_pair hS (corePolyTimeFn_to_inBM_FP_SigmaP core_cWs)))
  have hP : InBM_FP_SigmaP lvl (fun z => [phiB B (pairWord (cX z)
      ((fun q => sliceC (fstWord q) (getSlot p (sndWord q)) (r + p * (getSlot p (sndWord q)).length))
        (pairWord (BatchLayout.moveAt P k (histC B P p k z)) (cWs z))))]) :=
    inBM_FP_SigmaP_comp (phiB_fp B hl hψ) hW
  exact (inBM_FP_SigmaP_andBool hL hP).of_eq fun z => by
    simp [claimC]

/-- Bounded disjunctions of `FP^{Σ^p_lvl}` tests stay in `FP^{Σ^p_lvl}`. -/
theorem any_range_fp {f : Nat → List Bool → Bool}
    (hf : ∀ k, InBM_FP_SigmaP lvl (fun z => [f k z])) :
    ∀ m, InBM_FP_SigmaP lvl (fun z => [(List.range m).any (fun k => f k z)])
  | 0 => (inBM_FP_SigmaP_const [false]).of_eq fun _ => by simp
  | m + 1 => (inBM_FP_SigmaP_orBool (any_range_fp hf m) (hf m)).of_eq fun z => by
      simp [List.range_succ, List.any_append]

/-- Context coverage is in `FP^{Σ^p_lvl}`. -/
theorem covCtx_fp (hl : 1 ≤ lvl) (hψ : IsPiB lvl B.ψ = true) :
    InBM_FP_SigmaP lvl (fun z => [covCtx B P z]) := by
  refine any_range_fp (fun p => ?_) r
  have h1 : InBM_FP_SigmaP lvl (fun z => [decide ((cP z).length = p)]) :=
    (inBM_FP_SigmaP_lenEq (corePolyTimeFn_to_inBM_FP_SigmaP core_cP)
      (inBM_FP_SigmaP_const (List.replicate p true))).of_eq fun z => by simp
  exact inBM_FP_SigmaP_andBool h1 (any_range_fp (fun k => claimC_fp B P hl hψ p k) r)

/-! ## Section 5: Correctness on Well-Formed Contexts and Soundness -/

/-- Packed inputs of the slots before `p`. -/
def preOf (t : Fin r → List Bool) (p : Nat) : List Bool :=
  (List.range p).flatMap (KPTGame.SlotGame.toU t)

/-- Packed inputs of the slots after `p`. -/
def sufOf (t : Fin r → List Bool) (p : Nat) : List Bool :=
  (List.range (r - p - 1)).flatMap (fun i => KPTGame.SlotGame.toU t (p + 1 + i))

/-- Packed advice witnesses for context `(t, p)`, with the fallback word at slot `p`. -/
def wsWOf (wsOf : List Bool → List Bool) (t : Fin r → List Bool) (p M : Nat) : List Bool :=
  packWords ((List.range r).map (fun j =>
    if j = p then List.replicate M false else wsOf (KPTGame.SlotGame.toU t j)))

/-- Context word of `(t, p)` at input length `n`. -/
def ctxOf (n : Nat) (wsOf : List Bool → List Bool) (t : Fin r → List Bool) (p : Nat) :
    List Bool :=
  mkCtx p (preOf t p) (sufOf t p) (wsWOf wsOf t p (B.mVal n))

private theorem flatMap_congr' {l : List Nat} {f g : Nat → List Bool} (h : ∀ j ∈ l, f j = g j) :
    l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      simp only [List.flatMap_cons]
      rw [h a List.mem_cons_self, ih (fun j hj => h j (List.mem_cons_of_mem _ hj))]

/-- Packing a tuple with slot `p` replaced splits into prefix, new entry, and suffix. -/
theorem packT_update (t : Fin r → List Bool) (p : Nat) (hp : p < r) (x : List Bool) :
    BatchLayout.packT r (Function.update (KPTGame.SlotGame.toU t) p x) =
      preOf t p ++ x ++ sufOf t p := by
  unfold BatchLayout.packT preOf sufOf
  have hsplit : List.range r =
      List.range p ++ p :: (List.range (r - p - 1)).map (fun i => p + 1 + i) := by
    have h := List.range_add (n := p + 1) (m := r - p - 1)
    rw [show p + 1 + (r - p - 1) = r by omega, List.range_succ] at h
    rw [h, List.append_assoc, List.singleton_append]
  rw [hsplit, List.flatMap_append, List.flatMap_cons, Function.update_self, List.flatMap_map]
  rw [flatMap_congr' (fun j hj => Function.update_of_ne (Nat.ne_of_lt (List.mem_range.mp hj)) _ _)]
  rw [flatMap_congr' (l := List.range (r - p - 1))
    (g := fun i => KPTGame.SlotGame.toU t (p + 1 + i))
    (fun i _ => Function.update_of_ne (by omega) _ _)]
  simp only [List.append_assoc]

/-- Slot lookup in the packed advice witnesses of a context. -/
theorem getSlot_wsWOf (wsOf : List Bool → List Bool) (t : Fin r → List Bool) (p M j : Nat)
    (hj : j < r) :
    getSlot j (wsWOf wsOf t p M) =
      if j = p then List.replicate M false else wsOf (KPTGame.SlotGame.toU t j) := by
  simp [wsWOf, getSlot_packWords, List.getD_eq_getElem?_getD, hj]

/-- Components of a canonical context word. -/
theorem cParts (n : Nat) (wsOf : List Bool → List Bool) (t : Fin r → List Bool) (p : Nat)
    (x : List Bool) :
    cX (pairWord x (ctxOf B n wsOf t p)) = x ∧
      cP (pairWord x (ctxOf B n wsOf t p)) = List.replicate p true ∧
      cPre (pairWord x (ctxOf B n wsOf t p)) = preOf t p ∧
      cSuf (pairWord x (ctxOf B n wsOf t p)) = sufOf t p ∧
      cWs (pairWord x (ctxOf B n wsOf t p)) = wsWOf wsOf t p (B.mVal n) := by
  simp [cX, cP, cPre, cSuf, cWs, ctxOf, mkCtx]

/-- On canonical contexts the computed history equals the restricted slot-game history. -/
theorem histC_eq (n : Nat) (wsOf : List Bool → List Bool) (t : Fin r → List Bool) (p : Nat)
    (hp : p < r) (x : List Bool) (hx : x.length = n) :
    ∀ k, k ≤ r - 1 →
      histC B P p k (pairWord x (ctxOf B n wsOf t p)) =
        BatchLayout.histOf (B.encTuple n r (Function.update (KPTGame.SlotGame.toU t) p x))
          (((B.game n r).runFrom (KPTGame.SlotGame.wsCtx wsOf t p) (some p)
            (B.studOf P n r (Function.update (KPTGame.SlotGame.toU t) p x)) (r - 1) [] []).1.take k)
  | 0, _ => by
      obtain ⟨h1, -, h3, h4, -⟩ := cParts B n wsOf t p x
      simp only [histC, h1, h3, h4, hx, List.take_zero, BatchLayout.histOf, List.foldl_nil,
        encTuple_eq_encP, packT_update t p hp x]
  | k + 1, hk => by
      set u' := Function.update (KPTGame.SlotGame.toU t) p x
      set H := ((B.game n r).runFrom (KPTGame.SlotGame.wsCtx wsOf t p) (some p)
        (B.studOf P n r u') (r - 1) [] []).1 with hH
      obtain ⟨hlen, -, -, -, hel⟩ := (B.game n r).runFrom_spec (KPTGame.SlotGame.wsCtx wsOf t p)
        (some p) (B.studOf P n r u') (r - 1) [] [] rfl
      simp only [List.length_nil, Nat.zero_add] at hlen hel
      rw [← hH] at hlen hel
      have ih := histC_eq n wsOf t p hp x hx k (by omega)
      have hk' : k < H.length := by omega
      have hrep := (hel k (Nat.zero_le _) (by omega)).1
      rw [List.getElem?_eq_getElem hk'] at hrep
      have htake : H.take (k + 1) = H.take k ++ [H[k]] := List.take_succ_eq_append_getElem hk'
      obtain ⟨-, -, -, -, h5⟩ := cParts B n wsOf t p x
      simp only [histC]
      rw [ih, htake, h5]
      simp only [BatchLayout.histOf, List.foldl_append, List.foldl_cons, List.foldl_nil]
      congr 1
      rw [Option.some.inj hrep]
      have hstud : B.studOf P n r u' (H.take k) =
          BatchLayout.moveAt P k (BatchLayout.histOf (B.encTuple n r u') (H.take k)) := by
        simp only [BatchLayout.studOf, List.length_take, Nat.min_eq_left (Nat.le_of_lt hk')]
      rw [hstud]
      refine teachFrom_eq_teach B n r p _ _ _ (fun j hj hjp => ?_) ?_
      · rw [getSlot_wsWOf wsOf t p _ j hj]
        simp [hjp, KPTGame.SlotGame.wsCtx]
      · rw [getSlot_wsWOf wsOf t p _ p hp]
        simp

/-- **Correctness.** On a well-formed context, the computed coverage agrees with slot-game
coverage. -/
theorem covCtx_iff (hV : B.Valid) (n : Nat) (wsOf : List Bool → List Bool) (t : Fin r → List Bool)
    (p : Fin r) (x : List Bool) (hx : x.length = n) :
    covCtx B P (pairWord x (ctxOf B n wsOf t p)) = true ↔
      (B.game n r).covT r (B.studOf P n r) wsOf t p x := by
  have hr : 1 ≤ r := BatchLayout.protocol_rounds_pos P
  obtain ⟨h1, h2, -, -, h5⟩ := cParts B n wsOf t p x
  set z := pairWord x (ctxOf B n wsOf t p)
  set u' := Function.update (KPTGame.SlotGame.toU t) p.val x
  set H := ((B.game n r).runFrom (KPTGame.SlotGame.wsCtx wsOf t p) (some p.val)
    (B.studOf P n r u') (r - 1) [] []).1 with hH
  obtain ⟨hlen, -, -, -, -⟩ := (B.game n r).runFrom_spec (KPTGame.SlotGame.wsCtx wsOf t p)
    (some p.val) (B.studOf P n r u') (r - 1) [] [] rfl
  simp only [List.length_nil, Nat.zero_add] at hlen
  rw [← hH] at hlen
  have hS : ∀ k, k ≤ r - 1 →
      BatchLayout.moveAt P k (histC B P p k z) = B.studOf P n r u' (H.take k) := by
    intro k hk
    rw [histC_eq B P n wsOf t p p.2 x hx k hk]
    show _ = BatchLayout.moveAt P (List.take k H).length
      (BatchLayout.histOf (B.encTuple n r u') (List.take k H))
    rw [List.length_take, Nat.min_eq_left (by omega : k ≤ H.length)]
  have hclaim : ∀ k, k ≤ r - 1 → (claimC B P p k z = true ↔
      (B.game n r).sel (B.studOf P n r u' (H.take k)) p = true ∧
        (B.game n r).Φ x ((B.game n r).wit (B.studOf P n r u' (H.take k)) p)) := by
    intro k hk
    unfold claimC
    rw [hS k hk, h1, h5, getSlot_wsWOf wsOf t p _ p p.2]
    simp only [↓reduceIte, List.length_replicate, sliceC_eq_sliceW, Bool.and_eq_true,
      phiB_pair B hV]
    simp [BatchLayout.game, BatchLayout.sliceW, hx]
  have hfix : covFix B P p z = true ↔ (B.game n r).covT r (B.studOf P n r) wsOf t p x := by
    unfold covFix KPTGame.SlotGame.covT KPTGame.SlotGame.Covered
    rw [List.any_eq_true]
    simp only [List.mem_range]
    constructor
    · rintro ⟨k, hk, hc⟩
      exact ⟨k, by omega, (hclaim k (by omega)).mp hc⟩
    · rintro ⟨k, hk, hc⟩
      exact ⟨k, by omega, (hclaim k hk).mpr hc⟩
  unfold covCtx
  rw [List.any_eq_true]
  constructor
  · rintro ⟨q, hq, hc⟩
    rw [Bool.and_eq_true, decide_eq_true_eq, h2, List.length_replicate] at hc
    obtain ⟨rfl, hc⟩ := hc
    exact hfix.mp hc
  · intro hc
    refine ⟨p, List.mem_range.mpr p.2, ?_⟩
    rw [Bool.and_eq_true, decide_eq_true_eq, h2, List.length_replicate]
    exact ⟨rfl, hfix.mpr hc⟩

/-- **Soundness.** For every context word, computed coverage exhibits a witness of the right
length. -/
theorem covCtx_sound (hV : B.Valid) (z : List Bool) (h : covCtx B P z = true) :
    B.IsMember (cX z).length (cX z) := by
  unfold covCtx at h
  rw [List.any_eq_true] at h
  obtain ⟨q, -, hq⟩ := h
  rw [Bool.and_eq_true] at hq
  unfold covFix at hq
  rw [List.any_eq_true] at hq
  obtain ⟨k, -, hk⟩ := hq.2
  unfold claimC at hk
  rw [Bool.and_eq_true, phiB_pair B hV] at hk
  exact ⟨_, hk.2.1, hk.2.2⟩

/-! ## Section 6: Coverage over Advice Lists and `Δ^p_{lvl+1}` Membership -/

/-- Coverage of `x = fstWord z` by some context of the packed advice list `sndWord z`. -/
def covAll (z : List Bool) : Bool :=
  (List.range (sndWord z).length).any (fun t => covCtx B P (pairWord (fstWord z) (getSlot t (sndWord z))))

private theorem foldl_or_any (f : Nat → Bool) :
    ∀ b : Nat, (List.range b).foldl (fun s t => [s.headD false || f t]) [false] =
      [(List.range b).any f]
  | 0 => rfl
  | b + 1 => by
      rw [List.range_succ, List.foldl_append, foldl_or_any f b]
      simp [List.any_append]

/-- Coverage over advice lists is in `FP^{Σ^p_lvl}`. -/
theorem covAll_fp (hl : 1 ≤ lvl) (hψ : IsPiB lvl B.ψ = true) :
    InBM_FP_SigmaP lvl (fun z => [covAll B P z]) := by
  have hcov := covCtx_fp B P hl hψ
  have hstep : InBM_FP_SigmaP lvl (fun q =>
      (fun z t s => [s.headD false ||
        covCtx B P (pairWord (fstWord z) (getSlot t (sndWord z)))])
        (fstWord (fstWord q)) (sndWord (fstWord q)).length (sndWord q)) := by
    have hsl : CorePolyTimeFn (fun q => pairWord (fstWord (fstWord (fstWord q)))
        (nthSlot (sndWord (fstWord (fstWord q))) (sndWord (fstWord q)).length)) :=
      core_pair (core_fst_of (core_fst_of core_fst))
        (core_nthSlot (core_snd_of (core_fst_of core_fst)) (core_toUnary (core_snd_of core_fst)))
    have h2 : InBM_FP_SigmaP lvl (fun q => [covCtx B P (pairWord (fstWord (fstWord (fstWord q)))
        (nthSlot (sndWord (fstWord (fstWord q))) (sndWord (fstWord q)).length))]) :=
      inBM_FP_SigmaP_comp hcov (corePolyTimeFn_to_inBM_FP_SigmaP hsl)
    exact (inBM_FP_SigmaP_orBool
      (corePolyTimeFn_to_inBM_FP_SigmaP (core_headBool core_snd)) h2).of_eq fun q => by
        simp [nthSlot_eq_getSlot]
  have hloop := inBM_FP_SigmaP_loop (lvl := lvl) (bound := fun z => (sndWord z).length)
    (init := fun _ => [false])
    (step := fun z t s => [s.headD false || covCtx B P (pairWord (fstWord z) (getSlot t (sndWord z)))])
    1 1 1 0 (core_toUnary core_snd)
    (fun z => by have := sndWord_length_le z; simp; omega)
    (inBM_FP_SigmaP_const [false]) (fun _ => by simp) hstep (fun _ _ _ _ _ => by simp)
  exact hloop.of_eq fun z => by
    rw [foldl_or_any]
    rfl

/-- **Soundness for every advice word.** -/
theorem covAll_sound (hV : B.Valid) (z : List Bool) (h : covAll B P z = true) :
    B.IsMember (fstWord z).length (fstWord z) := by
  unfold covAll at h
  rw [List.any_eq_true] at h
  obtain ⟨t, -, ht⟩ := h
  have := covCtx_sound B P hV _ ht
  simpa [cX] using this

private theorem length_le_packWords : ∀ cs : List (List Bool), cs.length ≤ (packWords cs).length
  | [] => le_refl _
  | c :: cs => by
      have := length_le_packWords cs
      simp only [packWords, pairWord_length, List.length_cons]
      omega

/-- Completeness: a covering context in the advice list yields coverage. -/
theorem covAll_complete (cs : List (List Bool)) (x c : List Bool) (hc : c ∈ cs)
    (h : covCtx B P (pairWord x c) = true) : covAll B P (pairWord x (packWords cs)) = true := by
  unfold covAll
  rw [List.any_eq_true]
  obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hc
  refine ⟨t, List.mem_range.mpr ?_, ?_⟩
  · simp only [sndWord_pairWord]
    exact Nat.lt_of_lt_of_le ht (length_le_packWords cs)
  · simp only [fstWord_pairWord, sndWord_pairWord, getSlot_packWords,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht, Option.getD_some]
    exact h

/-- Coverage over advice lists is in `Δ^p_{lvl+1}`. -/
theorem covAll_delta (hl : 1 ≤ lvl) (hψ : IsPiB lvl B.ψ = true) :
    InBM_SigmaP (lvl + 1) (covAll B P) ∧ InBM_PiP (lvl + 1) (covAll B P) := by
  have hdec : InBM_P (fun w : List Bool => w.headD false) :=
    (inBM_P_iff_corePolyTimeFn _).mpr (core_headBool core_id)
  exact inBM_FP_SigmaP_decider_in_deltaP (f := fun z => [covAll B P z])
    (dec := fun w => w.headD false) (covAll_fp B P hl hψ) hdec

/-- Advice list words for input length `n`, from the slot-game covering. -/
theorem exists_advice_words (hV : B.Valid)
    (hP : ∀ u₀, P.WinsDelta lvl B.YVar B.lenY B.ZVar B.mLenN B.batchKernel u₀) (n : Nat) :
    ∃ cs : List (List Bool), cs.length ≤ r * (n + 1) ∧
      (∀ c ∈ cs, ∃ t : Fin r → List Bool, ∃ p : Fin r,
        (∀ j, (t j).length = n ∧ B.IsMember n (t j)) ∧ c = ctxOf B n (B.wsOf n) t p) ∧
      ∀ x, x.length = n → B.IsMember n x → ∃ c ∈ cs, covCtx B P (pairWord x c) = true := by
  obtain ⟨ctxs, hlen, hent, hcov⟩ := B.exists_covering_advice hV P hP n
  refine ⟨ctxs.map (fun c => ctxOf B n (B.wsOf n) c.1 c.2), by simpa using hlen, ?_, ?_⟩
  · intro c hc
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
    exact ⟨d.1, d.2, hent d hd, rfl⟩
  · intro x hx hmem
    obtain ⟨d, hd, hcd⟩ := hcov x hx hmem
    exact ⟨_, List.mem_map_of_mem hd, (covCtx_iff B P hV n (B.wsOf n) d.1 d.2 x hx).mpr hcd⟩

end DeltaAdvice

end PNP.SecondOrderPHHierarchy
