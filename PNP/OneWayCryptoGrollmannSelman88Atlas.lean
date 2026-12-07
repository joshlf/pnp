/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GS88PublicKeyAndSharpnessTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# One-Way Functions, `UP`, and Public-Key Cryptography (Grollmann–Selman 1988): Atlas

This capstone module synthesizes the formalization of Joachim Grollmann and Alan L. Selman,
*"Complexity Measures for Public-Key Cryptosystems"*, *SIAM Journal on Computing* 17(2):309–335
(1988), `doi:10.1137/0217018` (preliminary version 25th IEEE FOCS, 1984,
`doi:10.1109/sfcs.1984.715952`), developed across `PNP.GS88HonestOneWayAndUPCore`,
`PNP.GS88PEqUPIffNoOneWayCore`, and `PNP.GS88PublicKeyAndSharpnessTheorem`, and builds five
structural bridges to published modules of this repository:

1. **`PNP.FiniteAutomata` (Section 1):**
   Defines length-preserving invertible finite-state Mealy transducers (`MealyPerm`), instantiates
   a concrete 2-state differential parity stream cipher (`diffStream`) proved to be polynomial-time
   computable, honest, injective, and polynomial-time invertible (hence outside one-way
   injections), and connects injective word maps to `PNP.FiniteAutomata.wordDFA` and
   `PNP.FiniteAutomata.compile`.
2. **`PNP.ComputablePeanoProof` (Section 2):**
   Pairs polynomial-time bounded prefix inversion (`invertByPrefix`) for honest injections with
   primitive-recursive Peano proof verification (`checkProofPeanoNat`, `checkProofBlueprint`,
   `primrecRel_proof_peano`), contrasting polynomially bounded `UP`/`NP` witness search against
   unbounded `Σ₁⁰` proof checking.
3. **`PNP.CKSAPTimeEqPSPACETheorem` (Section 3):**
   Proves the full inclusion chain `P ⊆ UP ⊆ NP` together with concrete polynomial-space path
   replay via `CKSAPTimeEqPSPACETheorem.sigma_in_dspace` (`inNP_decided_by_cks_dspace`,
   `inUP_decided_by_cks_dspace`), paired with `CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations`
   (`APTIME = PSPACE`).
4. **`PNP.SelfReduciblePSPACE` (Section 4):**
   Pairs the exact 2-child OR downward self-reducibility of `Pref(f)` (`prefLang_self_reducible`)
   with `TQBF` alternating `∃`/`∀` local downward self-reducibility
   (`SelfReduciblePSPACE.passesQBFLocalTests_iff_correct`, `encodeQBF_restrict_length_lt`,
   `qbfWord_encode_eq_evalQBF`).
5. **`PNP.GrandBarrierSynthesis` (Section 5):**
   Unites the complete Grollmann–Selman (1988) equivalence suite and sharpness counterexamples with
   constructive circuit lower bounds (`unconditional_constructive_separations_choice_free`) and the
   four formal complexity barriers (`four_barrier_and_escape_route_synthesis`, including the
   Razborov–Rudich natural proofs barrier for pseudorandom functions).

**Scope caveats.**
* All worst-case complexity classes (`InP`, `InUP`, `InNP`, `InCoNP`, `BMPolyTimeFn`) are grounded
  in concrete clocked 3-symbol `BinaryMachine` transducers (`BMPolyTimeFn ↔ CorePolyTimeFn`) and
  `SATCertificate.InP`. Standard open separations (`P ≠ UP`, `P ≠ NP`, `P ≠ NP ∩ co-NP`) remain
  completely open and are stated as equivalences, never asserted.
* Grollmann–Selman (1988) concerns worst-case invertibility (polynomial-time right inverse on all
  of `Range(f)`), as distinct from average-case cryptographic one-way functions (covered in
  `PNP.ImpagliazzoFiveWorldsCore`).
-/

set_option autoImplicit false

namespace PNP.OneWayCryptoGrollmannSelman88Atlas

open PNP.HeytingRefutationLattice (pairWord fstWord sndWord isPairWord
  pairWord_length fstWord_pairWord sndWord_pairWord isPairWord_pairWord)
open PNP.HeytingFPBinaryBridge (BMPolyTimeFn CorePolyTimeFn corePolyTimeFn_iff_bmPolyTimeFn
  core_id core_const core_fst core_snd core_comp core_consBit_of core_tailW_of
  core_isNil_of core_fst_of core_snd_of core_pair core_append core_eq core_ite
  core_iteBool core_loopBits_bounded)
open PNP.GS88HonestOneWayAndUPCore
open PNP.GS88PEqUPIffNoOneWayCore
open PNP.GS88PublicKeyAndSharpnessTheorem

/-! ## Section 1: Bridge to `PNP.FiniteAutomata` — Invertible Mealy Permutations vs. One-Way -/

/-- A length-preserving invertible finite-state Mealy transducer over binary words: at each state
`q`, the output map `out q : Bool → Bool` is inverted by `invOut q : Bool → Bool`. -/
structure MealyPerm (Q : Type) where
  -- Initial automaton state.
  start : Q
  -- State transition function on input bit.
  next : Q → Bool → Q
  -- Per-state output bit bijection.
  out : Q → Bool → Bool
  -- Per-state inverse output bit bijection.
  invOut : Q → Bool → Bool
  -- Left inverse law for per-state bit output.
  left_inv : ∀ q b, invOut q (out q b) = b
  -- Right inverse law for per-state bit output.
  right_inv : ∀ q b, out q (invOut q b) = b

/-- Execute a `MealyPerm` from state `q` on input word `x`. -/
def MealyPerm.runFrom {Q : Type} (M : MealyPerm Q) : Q → Word → Word
  | _, [] => []
  | q, b :: bs => M.out q b :: M.runFrom (M.next q b) bs

/-- Execute the inverse transducer of a `MealyPerm` from state `q` on ciphertext word `y`. -/
def MealyPerm.invRunFrom {Q : Type} (M : MealyPerm Q) : Q → Word → Word
  | _, [] => []
  | q, c :: cs =>
      let b := M.invOut q c
      b :: M.invRunFrom (M.next q b) cs

/-- Total word transduction defined by `M` from its start state. -/
def MealyPerm.run {Q : Type} (M : MealyPerm Q) (x : Word) : Word :=
  M.runFrom M.start x

/-- Total inverse word transduction of `M` from its start state. -/
def MealyPerm.invRun {Q : Type} (M : MealyPerm Q) (y : Word) : Word :=
  M.invRunFrom M.start y

/-- Every `MealyPerm` is strictly length-preserving. -/
theorem MealyPerm.runFrom_length {Q : Type} (M : MealyPerm Q) :
    ∀ (q : Q) (x : Word), (M.runFrom q x).length = x.length
  | _, [] => rfl
  | q, b :: bs => by
      simp only [MealyPerm.runFrom, List.length_cons, M.runFrom_length (M.next q b) bs]

/-- Every `MealyPerm` is polynomially honest (`|x| = |M.run x|`). -/
theorem MealyPerm.isHonest {Q : Type} (M : MealyPerm Q) : IsHonest M.run :=
  isHonest_of_length_le 0 fun x => by rw [MealyPerm.run, M.runFrom_length]; omega

/-- `M.invRunFrom q` is a left inverse to `M.runFrom q`. -/
theorem MealyPerm.invRunFrom_runFrom {Q : Type} (M : MealyPerm Q) :
    ∀ (q : Q) (x : Word), M.invRunFrom q (M.runFrom q x) = x
  | _, [] => rfl
  | q, b :: bs => by
      simp only [MealyPerm.runFrom, MealyPerm.invRunFrom, M.left_inv q b,
        M.invRunFrom_runFrom (M.next q b) bs]

/-- `M.invRunFrom q` is a right inverse to `M.runFrom q`. -/
theorem MealyPerm.runFrom_invRunFrom {Q : Type} (M : MealyPerm Q) :
    ∀ (q : Q) (y : Word), M.runFrom q (M.invRunFrom q y) = y
  | _, [] => rfl
  | q, c :: cs => by
      simp only [MealyPerm.invRunFrom, MealyPerm.runFrom, M.right_inv q c,
        M.runFrom_invRunFrom (M.next q (M.invOut q c)) cs]

/-- Every `MealyPerm` defines a globally bijective (in particular injective) map on `Word`. -/
theorem MealyPerm.run_bijective {Q : Type} (M : MealyPerm Q) : Function.Bijective M.run :=
  Function.bijective_iff_has_inverse.mpr
    ⟨M.invRun, fun x => M.invRunFrom_runFrom M.start x, fun y => M.runFrom_invRunFrom M.start y⟩

/-- Concrete 2-state differential XOR Mealy permutation (`y_i = x_i ⊕ x_{i-1}` with `x_{-1} = 0`). -/
def diffMealy : MealyPerm Bool where
  start := false
  next _ b := b
  out q b := xor q b
  invOut q c := xor q c
  left_inv q b := by cases q <;> cases b <;> rfl
  right_inv q b := by cases q <;> cases b <;> rfl

private def diffLoopStep (_ : Bool) (acc _ : Word) : Word :=
  let rem := fstWord acc
  let stOut := sndWord acc
  let q := (fstWord stOut).headD false
  let out := sndWord stOut
  if rem.isEmpty then acc
  else
    let b := rem.headD false
    pairWord rem.tail (pairWord [b] (out ++ [xor q b]))

private def diffInvLoopStep (_ : Bool) (acc _ : Word) : Word :=
  let rem := fstWord acc
  let stOut := sndWord acc
  let q := (fstWord stOut).headD false
  let out := sndWord stOut
  if rem.isEmpty then acc
  else
    let c := rem.headD false
    let b := xor q c
    pairWord rem.tail (pairWord [b] (out ++ [b]))

private theorem foldl_diffLoopStep (u : Word) :
    ∀ (xs rem : Word) (q : Bool) (out : Word), rem.length = xs.length →
      sndWord (sndWord (xs.foldl (fun a b => diffLoopStep b a u)
        (pairWord rem (pairWord [q] out)))) = out ++ diffMealy.runFrom q rem
  | [], [], q, out, _ => by simp [MealyPerm.runFrom]
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | _ :: xs, b :: rs, q, out, h => by
      rw [List.foldl_cons]
      have hst' : ∀ b0, diffLoopStep b0 (pairWord (b :: rs) (pairWord [q] out)) u =
          pairWord rs (pairWord [b] (out ++ [xor q b])) := fun _ => by simp [diffLoopStep]
      rw [hst', foldl_diffLoopStep u xs rs b (out ++ [xor q b]) (Nat.succ.inj h)]
      simp [diffMealy, MealyPerm.runFrom, List.append_assoc]

private theorem foldl_diffInvLoopStep (u : Word) :
    ∀ (ys rem : Word) (q : Bool) (out : Word), rem.length = ys.length →
      sndWord (sndWord (ys.foldl (fun a c => diffInvLoopStep c a u)
        (pairWord rem (pairWord [q] out)))) = out ++ diffMealy.invRunFrom q rem
  | [], [], q, out, _ => by simp [MealyPerm.invRunFrom]
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | _ :: ys, c :: rs, q, out, h => by
      rw [List.foldl_cons]
      have hst' : ∀ c0, diffInvLoopStep c0 (pairWord (c :: rs) (pairWord [q] out)) u =
          pairWord rs (pairWord [xor q c] (out ++ [xor q c])) := fun _ => by simp [diffInvLoopStep]
      rw [hst', foldl_diffInvLoopStep u ys rs (xor q c) (out ++ [xor q c]) (Nat.succ.inj h)]
      simp [diffMealy, MealyPerm.invRunFrom, List.append_assoc]

/-- The 2-state differential Mealy permutation `diffMealy.run` lies in `BMPolyTimeFn`. -/
theorem diffMealy_run_bmPolyTimeFn : BMPolyTimeFn diffMealy.run := by
  have hacc := core_fst_of core_snd
  have hrem := core_fst_of hacc
  have hstOut := core_snd_of hacc
  have hq := core_fst_of hstOut
  have hout := core_snd_of hstOut
  have hbBit : CorePolyTimeFn (fun p => [(fstWord (fstWord (sndWord p))).headD false]) :=
    (core_ite hrem (core_const [true]) (core_const [false])).of_eq fun p => by
      rcases fstWord (fstWord (sndWord p)) with _ | ⟨b, _⟩
      · rfl
      · cases b <;> rfl
  have hxor : CorePolyTimeFn (fun p =>
      [xor ((fstWord (sndWord (fstWord (sndWord p)))).headD false)
        ((fstWord (fstWord (sndWord p))).headD false)]) :=
    (core_ite hq (core_ite hrem (core_const [false]) (core_const [true]))
      (core_ite hrem (core_const [true]) (core_const [false]))).of_eq fun p => by
      rcases fstWord (sndWord (fstWord (sndWord p))) with _ | ⟨q, _⟩ <;>
        rcases fstWord (fstWord (sndWord p)) with _ | ⟨b, _⟩
      · rfl
      · cases b <;> rfl
      · cases q <;> rfl
      · cases q <;> cases b <;> rfl
  have hstep : CorePolyTimeFn (fun p =>
      diffLoopStep ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of hrem) hacc
      (core_pair (core_tailW_of hrem) (core_pair hbBit (core_append hout hxor)))).of_eq fun p => by
      dsimp only [diffLoopStep]
      cases fstWord (fstWord (sndWord p)) <;> rfl
  let Inv : Word → Word → Prop := fun u acc =>
    ∃ rem q out, acc = pairWord rem (pairWord [q] out) ∧ rem.length + out.length = u.length
  have hloop := core_loopBits_bounded core_id
    (core_pair core_id (core_const (pairWord [false] []))) hstep Inv 5 1
    (fun u => ⟨u, false, [], rfl, Nat.add_zero _⟩)
    (fun u _ acc ⟨rem, q, out, haccEq, hlen⟩ => by
      subst haccEq
      refine ⟨?_, ?_⟩
      · rw [pairWord_length, pairWord_length, List.length_singleton, Nat.pow_one]
        omega
      · cases rem with
        | nil => exact ⟨[], q, out, by simp [diffLoopStep], hlen⟩
        | cons b rs =>
            exact ⟨rs, b, out ++ [xor q b], by simp [diffLoopStep], by
              simp only [List.length_cons, List.length_append, List.length_nil] at hlen ⊢
              omega⟩)
  refine (corePolyTimeFn_iff_bmPolyTimeFn _).mp ((core_snd_of (core_snd_of hloop)).of_eq fun u => ?_)
  simpa only [List.nil_append, MealyPerm.run, diffMealy] using
    foldl_diffLoopStep u u u false [] rfl

/-- The inverse of `diffMealy.run` also lies in `BMPolyTimeFn`. -/
theorem diffMealy_invRun_bmPolyTimeFn : BMPolyTimeFn diffMealy.invRun := by
  have hacc := core_fst_of core_snd
  have hrem := core_fst_of hacc
  have hstOut := core_snd_of hacc
  have hq := core_fst_of hstOut
  have hout := core_snd_of hstOut
  have hxor : CorePolyTimeFn (fun p =>
      [xor ((fstWord (sndWord (fstWord (sndWord p)))).headD false)
        ((fstWord (fstWord (sndWord p))).headD false)]) :=
    (core_ite hq (core_ite hrem (core_const [false]) (core_const [true]))
      (core_ite hrem (core_const [true]) (core_const [false]))).of_eq fun p => by
      rcases fstWord (sndWord (fstWord (sndWord p))) with _ | ⟨q, _⟩ <;>
        rcases fstWord (fstWord (sndWord p)) with _ | ⟨b, _⟩
      · rfl
      · cases b <;> rfl
      · cases q <;> rfl
      · cases q <;> cases b <;> rfl
  have hstep : CorePolyTimeFn (fun p =>
      diffInvLoopStep ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of hrem) hacc
      (core_pair (core_tailW_of hrem) (core_pair hxor (core_append hout hxor)))).of_eq fun p => by
      dsimp only [diffInvLoopStep]
      cases fstWord (fstWord (sndWord p)) <;> rfl
  let Inv : Word → Word → Prop := fun u acc =>
    ∃ rem q out, acc = pairWord rem (pairWord [q] out) ∧ rem.length + out.length = u.length
  have hloop := core_loopBits_bounded core_id
    (core_pair core_id (core_const (pairWord [false] []))) hstep Inv 5 1
    (fun u => ⟨u, false, [], rfl, Nat.add_zero _⟩)
    (fun u _ acc ⟨rem, q, out, haccEq, hlen⟩ => by
      subst haccEq
      refine ⟨?_, ?_⟩
      · rw [pairWord_length, pairWord_length, List.length_singleton, Nat.pow_one]
        omega
      · cases rem with
        | nil => exact ⟨[], q, out, by simp [diffInvLoopStep], hlen⟩
        | cons c rs =>
            exact ⟨rs, xor q c, out ++ [xor q c], by simp [diffInvLoopStep], by
              simp only [List.length_cons, List.length_append, List.length_nil] at hlen ⊢
              omega⟩)
  refine (corePolyTimeFn_iff_bmPolyTimeFn _).mp ((core_snd_of (core_snd_of hloop)).of_eq fun u => ?_)
  simpa only [List.nil_append, MealyPerm.invRun, diffMealy] using
    foldl_diffInvLoopStep u u u false [] rfl

/-- `diffMealy.run` is an honest injective polynomial-time transducer that is polynomial-time
invertible (hence NOT a worst-case one-way injection). -/
theorem diffMealy_invertible_not_oneWay :
    BMPolyTimeFn diffMealy.run ∧ IsHonest diffMealy.run ∧ Function.Injective diffMealy.run ∧
      IsPolyInvertible diffMealy.run ∧ ¬ IsOneWayInjection diffMealy.run := by
  have hinv : IsPolyInvertible diffMealy.run :=
    isPolyInvertible_of_leftInverse diffMealy_invRun_bmPolyTimeFn
      (fun x => diffMealy.invRunFrom_runFrom diffMealy.start x)
  exact ⟨diffMealy_run_bmPolyTimeFn, diffMealy.isHonest, diffMealy.run_bijective.1, hinv,
    fun h => h.1.2.2 hinv⟩

/-- Every single-word image `{f x}` of an injective function `f` is recognized by the concrete
finite-state DFA `PNP.FiniteAutomata.wordDFA (f x)`, accepting `f x'` iff `x' = x`. -/
theorem wordDFA_accepts_injective_image_iff {f : Word → Word} (hinj : Function.Injective f)
    (x x' : Word) :
    f x' ∈ (PNP.FiniteAutomata.wordDFA (f x)).accepts ↔ x' = x := by
  rw [PNP.FiniteAutomata.wordDFA_accepts]
  exact hinj.eq_iff

/-- For any finite list `ws : List Word`, `PNP.FiniteAutomata.compile (ws.map f)` is a concrete
finite-state DFA deciding membership in the finite image `{f x | x ∈ ws}`. -/
theorem compile_image_decideWord_iff (f : Word → Word) (ws : List Word) (y : Word) :
    PNP.FiniteAutomata.decideWord (ws.map f) y = true ↔ ∃ x ∈ ws, f x = y := by
  rw [PNP.FiniteAutomata.decideWord_iff, List.mem_map]

/-! ## Section 2: Bridge to `PNP.ComputablePeanoProof` — Bounded Search vs. Proof Checking -/

open FFL.FirstOrder.Arithmetic.Bootstrapping in
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic in
open scoped FFL.FirstOrder.Arithmetic in
/-- **Bridge 2 (Bounded Prefix Inversion vs. Primitive-Recursive PA Proof Checking):**
Unites primitive-recursive Peano proof verification (`checkProofPeanoNat`, `primrecRel_proof_peano`,
`checkProofBlueprint_eval_nat`) with Grollmann–Selman prefix inversion (`invertByPrefix`):
whenever an honest polynomial-time injection `f` has `Pref(f) ∈ P`, `invertByPrefix` constructs a
concrete clocked `BinaryMachine` right inverse, in contrast to unbounded `Σ₁⁰` PA proof search. -/
theorem gs88_peano_proof_verification_bridge :
    (Primrec₂ PNP.ComputablePeanoProof.checkProofPeanoNat ∧
      PrimrecRel (Proof (V := Nat) FFL.FirstOrder.Arithmetic.Peano) ∧
      (∀ d φ : Nat,
        PNP.ComputablePeanoProof.checkProofBlueprint.resultDef.val.Evalb
          ![1, (⟪d, φ⟫ : Nat)] ↔
          Proof FFL.FirstOrder.Arithmetic.Peano d φ)) ∧
    (∀ f : Word → Word, BMPolyTimeFn f → IsHonest f → InP (prefLang f) → IsPolyInvertible f) := by
  refine ⟨⟨PNP.ComputablePeanoProof.checkProofPeanoNat_primrec,
    PNP.ComputablePeanoProof.primrecRel_proof_peano,
    PNP.ComputablePeanoProof.checkProofBlueprint_eval_nat⟩, ?_⟩
  intro f hbm hhon hP
  obtain ⟨C, D, hC⟩ := (isHonest_iff_add_one f).mp hhon
  exact ⟨invertByPrefix f (prefLang f) C D,
    invertByPrefix_bmPolyTimeFn hbm hP C D,
    invertByPrefix_rightInverse f (prefLang f) (fun _ _ => rfl) C D hC⟩

/-! ## Section 3: Bridge to `PNP.CKSAPTimeEqPSPACETheorem` — `P ⊆ UP ⊆ NP ⊆ PSPACE` -/

/-- Fixed-length `(B + 1)`-bit witness encoding: appends a `true` delimiter and `false` padding. -/
def padWitness (w : Word) (B : Nat) : Word :=
  w ++ true :: List.replicate (B - w.length) false

/-- Inverse decoder for `padWitness`: strips trailing `false` bits and the single `true`
delimiter. -/
def unpadWitness (y : Word) : Word :=
  match y.reverse.dropWhile (!·) with
  | [] => []
  | _ :: rest => rest.reverse

/-- `padWitness w B` has exact length `B + 1` whenever `w.length ≤ B`. -/
theorem padWitness_length (w : Word) {B : Nat} (hB : w.length ≤ B) :
    (padWitness w B).length = B + 1 := by
  simp only [padWitness, List.length_append, List.length_cons, List.length_replicate]
  omega

private theorem dropWhile_replicate_false :
    ∀ (k : Nat) (xs : Word),
      (List.replicate k false ++ true :: xs).dropWhile (!·) = true :: xs
  | 0, xs => by simp
  | k + 1, xs => by
      simp only [List.replicate_succ, List.cons_append, List.dropWhile_cons, Bool.not_false,
        ↓reduceIte]
      exact dropWhile_replicate_false k xs

/-- `unpadWitness` is a literal left inverse to `padWitness w B` for all `w` and `B`. -/
theorem unpadWitness_padWitness (w : Word) (B : Nat) :
    unpadWitness (padWitness w B) = w := by
  unfold unpadWitness padWitness
  have hrev : (w ++ true :: List.replicate (B - w.length) false).reverse =
      List.replicate (B - w.length) false ++ true :: w.reverse := by
    simp [List.reverse_append, List.reverse_replicate]
  rw [hrev, dropWhile_replicate_false]
  exact List.reverse_reverse w

/-- **Bridge 3A (`NP ⊆ DSPACE` via CKS Path Replay):**
Every language `L ∈ InNP` (and hence every `L ∈ InUP` and `L ∈ InP`) is decided at every input `x`
by the CKS deterministic path-replay evaluator `dfsEval (sigmaATM ...)` using a binary branch stack
of polynomial depth `cw * (|x| + 1) ^ kw + 2`. -/
theorem inNP_decided_by_cks_dspace {L : Word → Bool} (hL : InNP L) :
    ∃ (V : Word → Word → Bool) (cw kw : Nat),
      PolyTimeVerifier V ∧
      ∀ x : Word,
        let B := cw * (x.length + 1) ^ kw
        let m := B + 1
        let Vpad : List (List Bool) → Bool := fun ys =>
          match ys with
          | [y] => decide ((unpadWitness y).length ≤ B) && V x (unpadWitness y)
          | _ => false
        (PNP.CKSAlternatingTimeVsSpaceCore.dfsEval (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m Vpad)
          ⟨1, true, [], []⟩ (m + 1) [] = true ↔ L x = true) ∧
        (∀ t' q,
          PNP.CKSAlternatingTimeVsSpaceCore.Calls (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m Vpad)
            ⟨1, true, [], []⟩ (m + 1) [] t' q → q.length ≤ m + 1 ∧ ∀ i ∈ q, i < 2) := by
  rcases hL with ⟨V, cw, kw, hV, hspec⟩
  refine ⟨V, cw, kw, hV, fun x => ?_⟩
  dsimp only
  set B := cw * (x.length + 1) ^ kw
  set m := B + 1
  let Vpad : List (List Bool) → Bool := fun ys =>
    match ys with
    | [y] => decide ((unpadWitness y).length ≤ B) && V x (unpadWitness y)
    | _ => false
  have hcks := PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace m Vpad 1 true
  simp only [Nat.one_mul] at hcks
  refine ⟨hcks.1.trans ?_, hcks.2⟩
  rw [hspec x]
  change (∃ y : Word, y.length = m ∧ Vpad [y] = true) ↔
    ∃ w : Word, w.length ≤ B ∧ V x w = true
  constructor
  · rintro ⟨y, _, hy⟩
    simp only [Vpad, Bool.and_eq_true, decide_eq_true_eq] at hy
    exact ⟨unpadWitness y, hy.1, hy.2⟩
  · rintro ⟨w, hlen, hv⟩
    refine ⟨padWitness w B, padWitness_length w hlen, ?_⟩
    simp [Vpad, unpadWitness_padWitness, hlen, hv]

/-- **Bridge 3B (`P ⊆ UP ⊆ NP ⊆ PSPACE` + CKS `APTIME = PSPACE`):**
Unites the unconditional hierarchy `P ⊆ UP ⊆ NP`, concrete polynomial-space CKS path replay on
every `UP`/`NP` language, and the CKS `APTIME = PSPACE` two-way simulation theorem. -/
theorem gs88_cks_hierarchy_and_pspace_bridge :
    (∀ {L : Word → Bool}, InP L → InUP L) ∧
    (∀ {L : Word → Bool}, InUP L → InNP L) ∧
    (∀ {L : Word → Bool}, InUP L →
      ∃ (V : Word → Word → Bool) (cw kw : Nat),
        PolyTimeVerifier V ∧
        ∀ x : Word,
          let B := cw * (x.length + 1) ^ kw
          let m := B + 1
          let Vpad : List (List Bool) → Bool := fun ys =>
            match ys with
            | [y] => decide ((unpadWitness y).length ≤ B) && V x (unpadWitness y)
            | _ => false
          (PNP.CKSAlternatingTimeVsSpaceCore.dfsEval (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m Vpad)
            ⟨1, true, [], []⟩ (m + 1) [] = true ↔ L x = true) ∧
          (∀ t' q,
            PNP.CKSAlternatingTimeVsSpaceCore.Calls (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m Vpad)
              ⟨1, true, [], []⟩ (m + 1) [] t' q → q.length ≤ m + 1 ∧ ∀ i ∈ q, i < 2)) ∧
    ((∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
        ∃ (Q Γ : Type) (M : PNP.CKSAlternatingTMCore.TapeATM Q Γ) (k b : ℕ),
          ∀ x : List Bool,
            PNP.CKSAlternatingTimeVsSpaceCore.dfsEval (M.toATM x) M.init
              (x.length ^ k + k) [] = L x ∧
            ∀ t' q, PNP.CKSAlternatingTimeVsSpaceCore.Calls (M.toATM x) M.init
              (x.length ^ k + k) [] t' q →
              q.length ≤ x.length ^ k + k ∧ (∀ i ∈ q, i < b) ∧
                ∃ d, PNP.CKSAlternatingTimeVsSpaceCore.follow (M.toATM x) M.init q = some d ∧
                  d.size ≤ x.length ^ k + k + 1) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L →
        PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
        PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x))) :=
  ⟨fun h => inP_subset_inUP h,
   fun h => inUP_subset_inNP h,
   fun h => inNP_decided_by_cks_dspace (inUP_subset_inNP h),
   PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations⟩

/-! ## Section 4: Bridge to `PNP.SelfReduciblePSPACE` — Prefix vs. `TQBF` Self-Reducibility -/

/-- **Bridge 4 (Existential Prefix Self-Reducibility vs. Alternating `TQBF` Self-Reducibility):**
Pairs the 2-child OR downward self-reducibility of `Pref(f)` (which drives `invertByPrefix`) with
the 2-child `∃`/`∀` local downward self-reducibility and strict encoding shrinkage of `TQBF` from
`PNP.SelfReduciblePSPACE`. -/
theorem gs88_self_reducibility_tqbf_bridge :
    (∀ (f : Word → Word) (y u : Word),
      prefLang f (pairWord y u) = true ↔
        f u = y ∨ prefLang f (pairWord y (u ++ [false])) = true ∨
          prefLang f (pairWord y (u ++ [true])) = true) ∧
    (∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
      (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
        (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
    (∀ (q : Bool) (qs : List Bool) (f : PNP.FiniteSearch.Formula (q :: qs).length) (b : Bool),
      (PNP.SelfReduciblePSPACE.encodeQBF qs (f.restrict b)).length <
        (PNP.SelfReduciblePSPACE.encodeQBF (q :: qs) f).length) ∧
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      PNP.SelfReduciblePSPACE.qbfWord (PNP.SelfReduciblePSPACE.encodeQBF qs f) =
        PNP.SelfReduciblePSPACE.evalQBF qs f) :=
  ⟨prefLang_self_reducible,
   PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct,
   PNP.SelfReduciblePSPACE.encodeQBF_restrict_length_lt,
   PNP.SelfReduciblePSPACE.qbfWord_encode_eq_evalQBF⟩

/-! ## Section 5: Bridge to `PNP.GrandBarrierSynthesis` and Grand Atlas Capstone -/

/-- **Bridge 5 (Constructive Separations & Four-Barrier Panorama, Clean Projection):**
Projects the active-variable SAT equivalence, Shannon `∉ P/poly` separation, uniform circuit lower
bounds, and the four-barrier synthesis (relativization, Razborov–Rudich natural proofs for PRFs,
indirect diagonalization, and Williams / meta-complexity `NP`/`coNP` polarity) from
`PNP.GrandBarrierSynthesis`. -/
theorem gs88_grand_barrier_bridge [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      (∀ c k : Nat, ∀ n ≥ 2 ^ (c + k + 5),
        ¬PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
          (PNP.KannanTheorem.kannanHardLang c k) n (c * (n + 1) ^ k)) ∧
      (∀ c k N₀ : Nat,
        let n := PNP.KannanTheorem.constructiveKannanIoWitness c k N₀
        N₀ ≤ n ∧ n ≤ PNP.KannanTheorem.kannanWindowTop c k N₀ ∧
          ¬PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
            (PNP.KannanTheorem.singleKannanLang c k) n (c * (n + 1) ^ k))) ∧
    (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
          PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
          PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
    (SATCertificate.InNP (fun x => !SATCertificate.satWord x) ↔
      PNP.CoNPQuestionsAndKPT.coSatExists.Evalb (M := Nat) ![]) := by
  have hcf := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have hfb := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨⟨hcf.1, hcf.2.1, fun c k => (hcf.2.2.1 c k).2, fun c k => (hcf.2.2.2 c k).2⟩,
    hfb.2.1.1, hfb.2.2.2.2.2.2⟩

/-- **Grand Atlas Synthesis (`grollmann_selman_1988_grand_atlas`):**
Master capstone uniting all Grollmann–Selman (1988) worst-case cryptography theorems, sharpness
counterexamples, kernel-checked witnesses, and the five structural bridges across the repository. -/
theorem grollmann_selman_1988_grand_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Grollmann–Selman Theorem 1 (`P ≠ UP ↔` honest one-way injections exist):
    (((∃ L : Word → Bool, InUP L ∧ ¬ InP L) ↔ ∃ f : Word → Word, IsOneWayInjection f) ∧
      ((∀ L : Word → Bool, InUP L → InP L) ↔
        ∀ f : Word → Word, BMPolyTimeFn f → IsHonest f → Function.Injective f →
          IsPolyInvertible f)) ∧
    -- (2) General `P ≠ NP ↔` worst-case one-way functions exist:
    ((∃ L : Word → Bool, InNP L ∧ ¬ InP L) ↔ ∃ f : Word → Word, IsWorstCaseOneWay f) ∧
    -- (3) `P = NP ∩ co-NP` cracks every total-range PKE, and exact `BitPKESystem` equivalence:
    (((∀ L : Word → Bool, InNPInterCoNP L → InP L) →
        ∀ S : TotalRangePKE, IsPolyCrackablePKE S) ∧
      ((∃ L : Word → Bool, InNPInterCoNP L ∧ ¬ InP L) ↔
        ∃ B : BitPKESystem, ¬ IsPolyCrackableBitPKE B)) ∧
    -- (4) Sharpness counterexamples (honesty & injectivity strictly necessary):
    ((∃ f : Word → Word,
        BMPolyTimeFn f ∧ Function.Injective f ∧ ¬ IsHonest f ∧ ¬ IsPolyInvertible f) ∧
      (∀ y : Word,
        prefVerifier fDropHead (pairWord y []) (false :: y) = true ∧
          prefVerifier fDropHead (pairWord y []) (true :: y) = true ∧
          (false :: y) ≠ (true :: y))) ∧
    -- (5) Structural bridges (`FiniteAutomata`, `ComputablePeanoProof`, `CKSAPTimeEqPSPACETheorem`,
    --     `SelfReduciblePSPACE`, `GrandBarrierSynthesis`):
    ((∀ {f : Word → Word}, Function.Injective f → ∀ x x' : Word,
        f x' ∈ (PNP.FiniteAutomata.wordDFA (f x)).accepts ↔ x' = x) ∧
      Primrec₂ PNP.ComputablePeanoProof.checkProofPeanoNat ∧
      (∀ {L : Word → Bool}, InP L → InUP L) ∧
      (∀ {L : Word → Bool}, InUP L → InNP L) ∧
      (∀ (f : Word → Word) (y u : Word),
        prefLang f (pairWord y u) = true ↔
          f u = y ∨ prefLang f (pairWord y (u ++ [false])) = true ∨
            prefLang f (pairWord y (u ++ [true])) = true) ∧
      (∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
        (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
          (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
      ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S))) := by
  have hbar := gs88_grand_barrier_bridge
  refine ⟨⟨gs88_P_ne_UP_iff_oneWay_injection, gs88_P_eq_UP_iff_all_honest_injections_invertible⟩,
    gs88_P_ne_NP_iff_oneWay_func,
    ⟨gs88_P_eq_NP_inter_coNP_cracks_pke, gs88_P_ne_NP_inter_coNP_iff_uncrackable_bit_pke⟩,
    ⟨dishonest_oneWay_exists_unconditionally, nonInjective_breaks_UP_uniqueness⟩,
    ⟨fun hinj x x' => wordDFA_accepts_injective_image_iff hinj x x',
     PNP.ComputablePeanoProof.checkProofPeanoNat_primrec,
     fun h => inP_subset_inUP h,
     fun h => inUP_subset_inNP h,
     prefLang_self_reducible,
     PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct,
     hbar.1.2.1,
     hbar.2.1⟩⟩

end PNP.OneWayCryptoGrollmannSelman88Atlas
