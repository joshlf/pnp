/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AT25ConstructiveUnivariateFTAS12Core
import PNP.SchwartzZippelAndPITCore
import PNP.S12FreeCutEliminationCore
import PNP.APC1ApproxCountingCore
import Mathlib.Tactic.Ring

/-!
# Feasibly Constructive Multivariate Schwartz–Zippel Coding in `S¹₂` (No `dWPHP`)

This module formalizes Section 3.4 (**Theorem 3.9**) of Albert Atserias and Iddo Tzameret,
*Feasibly Constructive Proof of Schwartz–Zippel Lemma and the Complexity of Finding Hitting Sets*
(STOC '25, pp. 1031–1042, `doi:10.1145/3717823.3718276`; ECCC TR24-174):

1. **Individual Degrees & 1D Coordinate Slices (`Section 1`):**
   Defines syntactic individual degrees `indivDeg C k`, axis-parallel hybrid points
   `hybridPoint a b k`, and univariate restriction circuits `sliceCircuit C a b k : AlgCircuit ℤ 1`,
   proving exact evaluation agreement, `formalDegree = indivDeg C k`, and exact preservation of
   AT25 syntactic degree (`at25MaxDeg (sliceCircuit C a b k) = at25MaxDeg C`).
2. **Axis-Parallel Hybrid-Walk Coding (`Section 2`):**
   Constructs the explicit encoder `encSZ : S_q^n → [n] × [d] × S_q^{n-1}` and decoder `decSZ`
   via the first vanishing coordinate `findPivot C a b`, univariate extraction `extractUniPoly`,
   and sorted root enumeration `uniRootEnum` from `PNP.AT25ConstructiveUnivariateFTAS12Core`.
   Proves the exact left-inverse identity `decSZ (encSZ b) = b` for every root `b ∈ Z_{C,q}`,
   deduces the certified cardinality bound `|Z_{C,q}| ≤ n · d · q^(n-1)` (bridged directly to
   `PNP.SchwartzZippelPIT.gridZeros`), and provides a negative boundary check when `C(a) = 0`.
3. **Clocked `CorePolyTimeFn` / `BMPolyTimeFn` / `PV₁` / `S¹₂` Realizers (`Section 3`):**
   Implements concrete self-delimiting binary codecs (`encodeAlgGateNW`, `encodeAlgCircuitNW`,
   `encodePointW`), degree-guarded multivariate evaluation `evalAlgCircuitW`, coordinate slice
   compiler `sliceCircuitW`, and clocked encoder/decoder pair `(encSZWord, decSZWord)`, proving
   genuinely clocked `CorePolyTimeFn` (hence `BMPolyTimeFn`, `InPV1Func`, `S12Sigma1bWitnessableFn`)
   membership and exact word-level left-inversion.
4. **Theorem 3.9 & Pure `S¹₂` Retraction-to-Cover Bridge (`Section 4`):**
   Derives `coverForm` from any retraction in pure `FullS12Proof` (with zero `dWPHP` / `APC1Ax`
   axioms) and bundles Theorem 3.9 (`at25_theorem39_constructive_schwartz_zippel_s12`).

## Scope Notes

- **Syntactic versus standard-model / clocked-realizer statements.** Following
  `PNP.APC1ApproxCountingCore` and `PNP.AT25ConstructiveUnivariateFTAS12Core`, every `PV` codec,
  evaluator, encoder, and decoder is backed by a genuinely clocked `CorePolyTimeFn` /
  `BMPolyTimeFn` witness lifted to `InPV1Func` and `S12Sigma1bWitnessableFn` (zero unclocked
  arbitrary-function carriers). The retraction-to-cover implication
  `fullS12_retraction_implies_cover` is proved syntactically inside pure `FullS12Proof` (without
  `dWPHP`), while the exact left-inverse verification for concrete algebraic circuits is
  established in the standard model over `ℤ` and binary words.
-/

set_option autoImplicit false

namespace PNP.AT25ConstructiveSchwartzZippelCoding

open PNP.PV1BoundedArithmetic
open PNP.IdealProofSystem
open PNP.SchwartzZippelPIT
open PNP.HeytingRefutationLattice
  (fstWord sndWord pairWord unpairWord pairWord_length fstWord_pairWord sndWord_pairWord
    fstWord_length_le sndWord_length_le unpairWord_pairWord)
open PNP.HeytingFPBinaryBridge
open PNP.DAGResolutionWordCore (encodePairList)
open PNP.CuttingPlanesWordArith hiding
  core_fst_of core_snd_of core_tailW_of core_isNil_of core_consBit_of
open PNP.BellantoniCookFPCharacterization
  (InPV1Func S12Sigma1bWitnessableFn)
open PNP.AT25ConstructiveUnivariateFTAS12Core
open PNP.BussS12Witnessing (BussForm)
open PNP.S12FreeCutElimination
  (FullS12Proof FullS12ProofAx fullS12_eqSubst_any pv1Term_subst_rename pv1Term_subst_var)
open PNP.APC1ApproxCounting
  (ltForm coverForm coverMatrix coverInner fullS12Ax_allBL_mem fullS12Ax_exBR_mem
    fullS12Ax_conjL_mem fullS12Ax_implL_mem fullS12Ax_negL_mem bussForm_rename_liftRen_substOne_var)

/-! ## Section 1: Individual Degrees, Hybrid Points, and 1D Coordinate Slices -/

/-- Evaluation of an `n`-variable integer algebraic circuit at a natural-number grid point
`x : Fin n → Nat`. -/
def evalGrid {n : Nat} (C : AlgCircuit ℤ n) (x : Fin n → Nat) : ℤ :=
  C.eval (fun j => (x j : ℤ))

/-- Syntactic individual degree of a single gate in variable `k : Fin n`. -/
def evalIndivDegGate {n : Nat} (k : Fin n) (degs : List Nat) : AlgGate ℤ n → Nat
  | .const _ => 0
  | .var j => if j = k then 1 else 0
  | .add u v => max (degs.getD u 0) (degs.getD v 0)
  | .mul u v => degs.getD u 0 + degs.getD v 0

/-- Table of syntactic individual degrees in variable `k : Fin n` across all gates. -/
def evalIndivDegs {n : Nat} (k : Fin n) (degs : List Nat) : List (AlgGate ℤ n) → List Nat
  | [] => degs
  | g :: gs => evalIndivDegs k (degs ++ [evalIndivDegGate k degs g]) gs

/-- Syntactic individual degree of circuit `C` in variable `k : Fin n`. -/
def indivDeg {n : Nat} (C : AlgCircuit ℤ n) (k : Fin n) : Nat :=
  (evalIndivDegs k [] C.gates).getD C.out 0

/-- Maximum syntactic individual degree of circuit `C` across all `n` variables. -/
def maxIndivDeg {n : Nat} (C : AlgCircuit ℤ n) : Nat :=
  (List.finRange n).foldl (fun m k => max m (indivDeg C k)) 0

/-- Helper: `x ∈ L → x ≤ L.foldl max m`. -/
private theorem le_foldl_max_of_mem {α : Type} (f : α → Nat) :
    ∀ (L : List α) (m : Nat) (x : α), x ∈ L → f x ≤ L.foldl (fun acc y => max acc (f y)) m := by
  intro L; induction L with
  | nil => intro _ _ h; cases h
  | cons a as ih =>
      intro m x hx; rw [List.foldl_cons]
      rcases List.mem_cons.mp hx with rfl | hm
      · have hmono : ∀ (M : List α) (k : Nat), k ≤ M.foldl (fun acc y => max acc (f y)) k := by
          intro M; induction M with
          | nil => intro k; exact Nat.le_refl k
          | cons y ys ihM => intro k; rw [List.foldl_cons]; exact Nat.le_trans (le_max_left _ _) (ihM _)
        exact Nat.le_trans (le_max_right _ _) (hmono as _)
      · exact ih _ x hm

/-- Every variable's individual degree is bounded by `maxIndivDeg C`. -/
theorem indivDeg_le_maxIndivDeg {n : Nat} (C : AlgCircuit ℤ n) (k : Fin n) :
    indivDeg C k ≤ maxIndivDeg C :=
  le_foldl_max_of_mem (indivDeg C) (List.finRange n) 0 k (List.mem_finRange k)

/-- Individual degree in any variable `k` never exceeds total `formalDegree`. -/
theorem indivDeg_le_formalDegree {n : Nat} (C : AlgCircuit ℤ n) (k : Fin n) :
    indivDeg C k ≤ C.formalDegree := by
  have hgen : ∀ (d₁ d₂ : List Nat) (gs : List (AlgGate ℤ n)),
      d₁.length = d₂.length →
      (∀ i < d₁.length, d₁.getD i 0 ≤ d₂.getD i 0) →
      ∀ u, (evalIndivDegs k d₁ gs).getD u 0 ≤ (evalGateDegs d₂ gs).getD u 0 := by
    intro d₁ d₂ gs; induction gs generalizing d₁ d₂ with
    | nil =>
        intro hl hle u
        by_cases hu : u < d₁.length
        · exact hle u hu
        · simp [evalIndivDegs, evalGateDegs, List.getD_eq_getElem?_getD,
            List.getElem?_eq_none (by omega : d₁.length ≤ u),
            List.getElem?_eq_none (by omega : d₂.length ≤ u)]
    | cons g gs ih =>
        intro hl hle u
        rw [evalIndivDegs, evalGateDegs]
        refine ih _ _ (by simp [hl]) (fun i hi => ?_) u
        rw [List.length_append, List.length_singleton] at hi
        by_cases hlt : i < d₁.length
        · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt,
            List.getElem?_append_left (by omega : i < d₂.length)]
          exact hle i hlt
        · have heq : i = d₁.length := by omega
          subst heq
          have hs1 : (d₁ ++ [evalIndivDegGate k d₁ g]).getD d₁.length 0 = evalIndivDegGate k d₁ g := by
            simp [List.getD_eq_getElem?_getD]
          have hs2 : (d₂ ++ [evalGateDeg d₂ g]).getD d₁.length 0 = evalGateDeg d₂ g := by
            rw [hl]; simp [List.getD_eq_getElem?_getD]
          rw [hs1, hs2]
          cases g with
          | const _ => exact Nat.le_refl 0
          | var j => by_cases hjk : j = k <;> simp [evalIndivDegGate, evalGateDeg, hjk]
          | add a b =>
              have ha : d₁.getD a 0 ≤ d₂.getD a 0 := by
                by_cases h : a < d₁.length
                · exact hle a h
                · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : d₁.length ≤ a)]
              have hb : d₁.getD b 0 ≤ d₂.getD b 0 := by
                by_cases h : b < d₁.length
                · exact hle b h
                · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : d₁.length ≤ b)]
              exact max_le_max ha hb
          | mul a b =>
              have ha : d₁.getD a 0 ≤ d₂.getD a 0 := by
                by_cases h : a < d₁.length
                · exact hle a h
                · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : d₁.length ≤ a)]
              have hb : d₁.getD b 0 ≤ d₂.getD b 0 := by
                by_cases h : b < d₁.length
                · exact hle b h
                · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : d₁.length ≤ b)]
              exact Nat.add_le_add ha hb
  exact hgen [] [] C.gates rfl (fun _ h => nomatch h) C.out

/-- Maximum individual degree never exceeds total `formalDegree`. -/
theorem maxIndivDeg_le_formalDegree {n : Nat} (C : AlgCircuit ℤ n) :
    maxIndivDeg C ≤ C.formalDegree := by
  have haux : ∀ (L : List (Fin n)) (m : Nat), m ≤ C.formalDegree →
      L.foldl (fun acc k => max acc (indivDeg C k)) m ≤ C.formalDegree := by
    intro L; induction L with
    | nil => intro m hm; exact hm
    | cons k ks ih =>
        intro m hm; rw [List.foldl_cons]
        exact ih _ (max_le hm (indivDeg_le_formalDegree C k))
  exact haux (List.finRange n) 0 (Nat.zero_le _)

/-- Axis-parallel hybrid point `h_k(a, b) = (b_0, ..., b_{k-1}, a_k, ..., a_{n-1})`. -/
def hybridPoint {n : Nat} (a b : Fin n → Nat) (k : Nat) : Fin n → Nat :=
  fun j => if j.val < k then b j else a j

/-- `hybridPoint a b 0 = a`. -/
@[simp] theorem hybridPoint_zero {n : Nat} (a b : Fin n → Nat) : hybridPoint a b 0 = a := by
  funext j; simp [hybridPoint]

/-- `hybridPoint a b n = b`. -/
@[simp] theorem hybridPoint_n {n : Nat} (a b : Fin n → Nat) : hybridPoint a b n = b := by
  funext j; simp [hybridPoint, j.isLt]

/-- Stepping from `k` to `k + 1` updates solely coordinate `k` from `a k` to `b k`. -/
theorem hybridPoint_succ_eq {n : Nat} (a b : Fin n → Nat) {k : Nat} (hk : k < n) :
    hybridPoint a b (k + 1) = Function.update (hybridPoint a b k) ⟨k, hk⟩ (b ⟨k, hk⟩) := by
  funext j
  by_cases hjk : j = ⟨k, hk⟩
  · subst hjk; simp [hybridPoint]
  · have hne : j.val ≠ k := fun h => hjk (Fin.ext h)
    rw [Function.update_of_ne hjk]
    unfold hybridPoint
    by_cases hlt : j.val < k
    · simp [hlt, show j.val < k + 1 by omega]
    · simp [hlt, show ¬(j.val < k + 1) by omega]

/-- Univariate restriction of an `n`-variable gate along coordinate `k` at hybrid point
`hybridPoint a b k`. -/
def sliceGate {n : Nat} (a b : Fin n → Nat) (k : Fin n) : AlgGate ℤ n → AlgGate ℤ 1
  | .const c => .const c
  | .var j => if j = k then .var ⟨0, by decide⟩ else .const (hybridPoint a b k.val j : ℤ)
  | .add u v => .add u v
  | .mul u v => .mul u v

/-- Univariate restriction circuit `C_k(x) := C(b_0, ..., b_{k-1}, x, a_{k+1}, ..., a_{n-1})`. -/
def sliceCircuit {n : Nat} (C : AlgCircuit ℤ n) (a b : Fin n → Nat) (k : Fin n) : AlgCircuit ℤ 1 :=
  ⟨C.gates.map (sliceGate a b k), C.out⟩

/-- `sliceCircuit` preserves well-formedness. -/
theorem sliceCircuit_wellFormed {n : Nat} (C : AlgCircuit ℤ n) (a b : Fin n → Nat) (k : Fin n)
    (hwf : C.WellFormed = true) : (sliceCircuit C a b k).WellFormed = true := by
  have hgen : ∀ (m : Nat) (gs : List (AlgGate ℤ n)),
      algGatesValid m gs = true → algGatesValid m (gs.map (sliceGate a b k)) = true := by
    intro m gs; induction gs generalizing m with
    | nil => intro _; rfl
    | cons g gs ih =>
        intro h; simp only [algGatesValid, Bool.and_eq_true] at h
        simp only [List.map_cons, algGatesValid, Bool.and_eq_true]
        refine ⟨?_, ih (m + 1) h.2⟩
        cases g with
        | const _ => rfl
        | var j => by_cases hjk : j = k <;> simp [sliceGate, AlgGate.valid, hjk]
        | add u v => simpa [sliceGate, AlgGate.valid] using h.1
        | mul u v => simpa [sliceGate, AlgGate.valid] using h.1
  unfold AlgCircuit.WellFormed at hwf ⊢
  unfold sliceCircuit
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.length_map] at hwf ⊢
  exact ⟨hgen 0 C.gates hwf.1, hwf.2⟩

/-- Exact evaluation of `sliceCircuit C a b k` at `z : ℤ`. -/
theorem sliceCircuit_eval {n : Nat} (C : AlgCircuit ℤ n) (a b : Fin n → Nat) (k : Fin n) (z : ℤ) :
    (sliceCircuit C a b k).eval (fun _ => z) =
      C.eval (Function.update (fun j => (hybridPoint a b k.val j : ℤ)) k z) := by
  let env : Fin n → ℤ := Function.update (fun j => (hybridPoint a b k.val j : ℤ)) k z
  have hgen : ∀ (vals : List ℤ) (gs : List (AlgGate ℤ n)),
      evalAlgGates (RingHom.id ℤ) (fun _ => z) vals (gs.map (sliceGate a b k)) =
        evalAlgGates (RingHom.id ℤ) env vals gs := by
    intro vals gs; induction gs generalizing vals with
    | nil => rfl
    | cons g gs ih =>
        simp only [List.map_cons, evalAlgGates]
        have hg : evalAlgGate (RingHom.id ℤ) (fun _ => z) vals (sliceGate a b k g) =
            evalAlgGate (RingHom.id ℤ) env vals g := by
          cases g with
          | const c => rfl
          | var j =>
              by_cases hjk : j = k
              · subst hjk; simp [sliceGate, evalAlgGate, env]
              · simp [sliceGate, evalAlgGate, env, hjk]
          | add u v => rfl
          | mul u v => rfl
        rw [hg, ih]
  unfold AlgCircuit.eval AlgCircuit.evalHom sliceCircuit
  rw [hgen [] C.gates]

/-- Evaluating `sliceCircuit C a b k` at `a k` recovers `evalGrid C (hybridPoint a b k)`. -/
theorem sliceCircuit_eval_at_a {n : Nat} (C : AlgCircuit ℤ n) (a b : Fin n → Nat) (k : Fin n) :
    (sliceCircuit C a b k).eval (fun _ => (a k : ℤ)) = evalGrid C (hybridPoint a b k.val) := by
  rw [sliceCircuit_eval]; unfold evalGrid; congr 1; funext j
  by_cases hjk : j = k
  · subst hjk; simp [hybridPoint]
  · simp [Function.update_of_ne hjk]

/-- Evaluating `sliceCircuit C a b k` at `b k` recovers `evalGrid C (hybridPoint a b (k + 1))`. -/
theorem sliceCircuit_eval_at_b {n : Nat} (C : AlgCircuit ℤ n) (a b : Fin n → Nat) (k : Fin n) :
    (sliceCircuit C a b k).eval (fun _ => (b k : ℤ)) = evalGrid C (hybridPoint a b (k.val + 1)) := by
  rw [sliceCircuit_eval]; unfold evalGrid; congr 1; funext j
  rw [hybridPoint_succ_eq a b k.isLt]
  by_cases hjk : j = k
  · subst hjk; simp
  · simp [Function.update_of_ne hjk]

/-- `sliceCircuit C a b k` has exact formal degree `indivDeg C k`. -/
theorem sliceCircuit_formalDegree_eq {n : Nat} (C : AlgCircuit ℤ n) (a b : Fin n → Nat) (k : Fin n) :
    (sliceCircuit C a b k).formalDegree = indivDeg C k := by
  have hgen : ∀ (degs : List Nat) (gs : List (AlgGate ℤ n)),
      evalGateDegs degs (gs.map (sliceGate a b k)) = evalIndivDegs k degs gs := by
    intro degs gs; induction gs generalizing degs with
    | nil => rfl
    | cons g gs ih =>
        simp only [List.map_cons, evalGateDegs, evalIndivDegs]
        have hg : evalGateDeg degs (sliceGate a b k g) = evalIndivDegGate k degs g := by
          cases g with
          | const _ => rfl
          | var j => by_cases hjk : j = k <;> simp [sliceGate, evalGateDeg, evalIndivDegGate, hjk]
          | add _ _ => rfl
          | mul _ _ => rfl
        rw [hg, ih]
  unfold AlgCircuit.formalDegree indivDeg sliceCircuit
  rw [hgen [] C.gates]

/-- `sliceCircuit C a b k` preserves `at25MaxDeg` identically (constants and variables both have
AT25 degree `1`). -/
theorem sliceCircuit_at25MaxDeg_eq {n : Nat} (C : AlgCircuit ℤ n) (a b : Fin n → Nat) (k : Fin n) :
    at25MaxDeg (sliceCircuit C a b k) = at25MaxDeg C := by
  have hgen : ∀ (degs : List Nat) (gs : List (AlgGate ℤ n)),
      at25WireDegs degs (gs.map (sliceGate a b k)) = at25WireDegs degs gs := by
    intro degs gs; induction gs generalizing degs with
    | nil => rfl
    | cons g gs ih =>
        simp only [List.map_cons, at25WireDegs]
        have hg : at25GateDeg degs (sliceGate a b k g) = at25GateDeg degs g := by
          cases g with
          | const _ => rfl
          | var j => by_cases hjk : j = k <;> simp [sliceGate, at25GateDeg, hjk]
          | add _ _ => rfl
          | mul _ _ => rfl
        rw [hg, ih]
  unfold at25MaxDeg sliceCircuit
  rw [hgen [] C.gates]

/-- Constant bit-complexity bound on `sliceCircuit C a b k` for grid points `a, b ∈ S_q^n`. -/
theorem sliceCircuit_constBitBound {n s q : Nat} {C : AlgCircuit ℤ n} {a b : Fin n → Nat}
    (hs : ConstBitBound s C) (ha : ∀ j, a j < q) (hb : ∀ j, b j < q) (k : Fin n) :
    ConstBitBound (max s (bitLen q)) (sliceCircuit C a b k) := by
  intro c hc
  rcases List.mem_map.mp hc with ⟨g, hg, hgc⟩
  cases g with
  | const c' =>
      simp only [sliceGate, AlgGate.const.injEq] at hgc; subst hgc
      exact Nat.le_trans (hs c' hg) (le_max_left _ _)
  | var j =>
      by_cases hjk : j = k
      · simp [sliceGate, hjk] at hgc
      · simp only [sliceGate, hjk, ↓reduceIte, AlgGate.const.injEq] at hgc; subst hgc
        have hlt : hybridPoint a b k.val j < q := by
          unfold hybridPoint; split_ifs; exact hb j; exact ha j
        have hbl : intBitLen (hybridPoint a b k.val j : ℤ) ≤ bitLen q :=
          AT25ConstructiveUnivariateFTAS12Core.bitLen_mono (Nat.le_of_lt hlt)
        exact Nat.le_trans hbl (le_max_right _ _)
  | add _ _ => simp [sliceGate] at hgc
  | mul _ _ => simp [sliceGate] at hgc

/-! ## Section 2: Axis-Parallel Hybrid-Walk Coding (`encSZ`, `decSZ`) & Cardinality Bound -/

/-- Drop coordinate `k` from a point `x : Fin n → Nat` (valid when `k < n`). -/
def dropCoord {n : Nat} (x : Fin n → Nat) (k : Nat) : Fin (n - 1) → Nat :=
  fun j => if h : j.val < k then x ⟨j.val, by have := j.isLt; omega⟩ else x ⟨j.val + 1, by have := j.isLt; omega⟩

/-- Insert value `v` at coordinate `k` into `c : Fin (n - 1) → Nat` (valid when `k < n`). -/
def insertCoord {n : Nat} (c : Fin (n - 1) → Nat) (k : Nat) (v : Nat) : Fin n → Nat :=
  fun j =>
    if h1 : j.val < k then
      if hlt : j.val < n - 1 then c ⟨j.val, hlt⟩ else 0
    else if h2 : j.val = k then v
    else c ⟨j.val - 1, by have := j.isLt; omega⟩

/-- `insertCoord (dropCoord x k) k (x ⟨k, hk⟩) = x` whenever `k < n`. -/
theorem insertCoord_dropCoord {n : Nat} (x : Fin n → Nat) {k : Nat} (hk : k < n) :
    insertCoord (dropCoord x k) k (x ⟨k, hk⟩) = x := by
  funext j
  unfold insertCoord dropCoord
  by_cases h1 : j.val < k
  · have hlt : j.val < n - 1 := by omega
    simp [h1, hlt]
  · by_cases h2 : j.val = k
    · have hj : j = ⟨k, hk⟩ := Fin.ext h2
      subst hj; simp
    · have hge : ¬(j.val - 1 < k) := by omega
      simp only [h1, h2, ↓reduceDIte, hge]
      congr 1; apply Fin.ext; dsimp only; omega

/-- `dropCoord` preserves membership in `S_q`. -/
theorem dropCoord_lt {n q : Nat} {x : Fin n → Nat} (hx : ∀ j, x j < q) (k : Nat) :
    ∀ j, dropCoord x k j < q := fun j => by
  unfold dropCoord; split_ifs <;> exact hx _

/-- `insertCoord` preserves membership in `S_q`. -/
theorem insertCoord_lt {n q : Nat} {c : Fin (n - 1) → Nat} (hc : ∀ j, c j < q)
    {v : Nat} (hv : v < q) (k : Nat) : ∀ j, insertCoord c k v j < q := fun j => by
  unfold insertCoord; split_ifs <;> first | exact hv | exact hc _ | omega

/-- The `k`-th slice circuit depends only on `b_0, ..., b_{k-1}` and `a_{k+1}, ..., a_{n-1}`, so
reconstructing `b` with dummy `0` at coordinate `k` yields the identical slice circuit. -/
theorem sliceCircuit_insertCoord_dropCoord {n : Nat} (C : AlgCircuit ℤ n) (a b : Fin n → Nat)
    {k : Nat} (hk : k < n) (v : Nat) :
    sliceCircuit C a (insertCoord (dropCoord b k) k v) ⟨k, hk⟩ = sliceCircuit C a b ⟨k, hk⟩ := by
  unfold sliceCircuit; congr 1
  refine List.map_congr_left fun g _ => ?_
  cases g with
  | const _ => rfl
  | var j =>
      by_cases hjk : j = ⟨k, hk⟩
      · simp [sliceGate, hjk]
      · simp only [sliceGate, hjk, ↓reduceIte]
        congr 2; unfold hybridPoint
        by_cases hlt : j.val < k
        · have hlt' : j.val < n - 1 := by omega
          simp [hlt, hlt', insertCoord, dropCoord]
        · simp [hlt]
  | add _ _ => rfl
  | mul _ _ => rfl

/-- First coordinate `k < n` where the hybrid walk transitions from nonzero to zero
(`evalGrid C (hybridPoint a b k) ≠ 0 ∧ evalGrid C (hybridPoint a b (k + 1)) = 0`), or `n` if none. -/
def findPivot {n : Nat} (C : AlgCircuit ℤ n) (a b : Fin n → Nat) : Nat :=
  ((List.range n).find? fun k =>
    decide (evalGrid C (hybridPoint a b k) ≠ 0) &&
    decide (evalGrid C (hybridPoint a b (k + 1)) = 0)).getD n

/-- **Pivot Existence Lemma (`findPivot_spec`):**
Whenever `evalGrid C a ≠ 0` and `evalGrid C b = 0`, `k := findPivot C a b` satisfies `k < n`,
`evalGrid C (hybridPoint a b k) ≠ 0`, and `evalGrid C (hybridPoint a b (k + 1)) = 0`. -/
theorem findPivot_spec {n : Nat} (C : AlgCircuit ℤ n) (a b : Fin n → Nat)
    (ha : evalGrid C a ≠ 0) (hb : evalGrid C b = 0) :
    let k := findPivot C a b
    k < n ∧ evalGrid C (hybridPoint a b k) ≠ 0 ∧ evalGrid C (hybridPoint a b (k + 1)) = 0 := by
  let pred : Nat → Bool := fun k =>
    decide (evalGrid C (hybridPoint a b k) ≠ 0) &&
    decide (evalGrid C (hybridPoint a b (k + 1)) = 0)
  have hex : ∃ k < n, pred k = true := by
    -- Bounded induction on `m ≤ n`: if `evalGrid C (hybridPoint a b m) = 0` then a transition exists `< m`.
    have haux : ∀ m ≤ n, evalGrid C (hybridPoint a b m) = 0 → ∃ k < m, pred k = true := by
      intro m; induction m with
      | zero => intro _ h0; rw [hybridPoint_zero] at h0; exact absurd h0 ha
      | succ m' ih =>
          intro hm h0
          by_cases hprev : evalGrid C (hybridPoint a b m') = 0
          · obtain ⟨k, hk, hp⟩ := ih (by omega) hprev
            exact ⟨k, by omega, hp⟩
          · exact ⟨m', Nat.lt_succ_self m', by simp [pred, hprev, h0]⟩
    exact haux n (Nat.le_refl n) (by simpa [hybridPoint_n] using hb)
  unfold findPivot
  cases hf : (List.range n).find? pred with
  | none =>
      obtain ⟨k, hk, hp⟩ := hex
      have hnone := List.find?_eq_none.mp hf k (List.mem_range.mpr hk)
      simp [hp] at hnone
  | some k =>
      have hmem : k ∈ List.range n := List.mem_of_find?_eq_some hf
      have hp : pred k = true := List.find?_some hf
      simp only [Option.getD_some]
      simp only [pred, Bool.and_eq_true, decide_eq_true_eq] at hp
      exact ⟨List.mem_range.mp hmem, hp.1, hp.2⟩

/-- **Axis-Parallel Hybrid-Walk Encoder `enc_{C,a}` (`encSZ`):**
Maps a grid root `b ∈ Z_{C,q}` to `(k, i, c) ∈ [0, n) × [0, d) × S_q^{n-1}` where `k` is the
pivot coordinate, `i` is the sorted root rank of `b_k` in `sliceCircuit C a b k`, and
`c = dropCoord b k`. -/
def encSZ {n : Nat} (C : AlgCircuit ℤ n) (d q : Nat) (a b : Fin n → Nat) :
    Nat × Nat × (Fin (n - 1) → Nat) :=
  let k := findPivot C a b
  if hk : k < n then
    let Q := extractUniPoly (sliceCircuit C a b ⟨k, hk⟩) d
    let i := (uniRootsList Q q).idxOf (b ⟨k, hk⟩)
    (k, i, dropCoord b k)
  else
    (0, 0, dropCoord b 0)

/-- **Axis-Parallel Hybrid-Walk Decoder `dec_{C,a}` (`decSZ`):**
Reconstructs `b` from `(k, i, c)` by forming the `k`-th slice circuit from `(a, c)`, extracting
its univariate polynomial `Q`, reading the `i`-th root `v = uniRootEnum Q q i`, and inserting `v`
at coordinate `k`. -/
def decSZ {n : Nat} (C : AlgCircuit ℤ n) (d q : Nat) (a : Fin n → Nat)
    (code : Nat × Nat × (Fin (n - 1) → Nat)) : Fin n → Nat :=
  let (k, i, c) := code
  if hk : k < n then
    let Q := extractUniPoly (sliceCircuit C a (insertCoord c k 0) ⟨k, hk⟩) d
    let v := uniRootEnum Q q i
    insertCoord c k v
  else
    a

/-- **Exact Left-Inverse of Constructive Schwartz–Zippel Coding (`decSZ_encSZ_eq`):**
For every well-formed circuit `C : AlgCircuit ℤ n` with `maxIndivDeg C ≤ d`, witness `a ∈ S_q^n`
with `C(a) ≠ 0`, and root `b ∈ S_q^n` with `C(b) = 0`, `encSZ C d q a b = (k, i, c)` satisfies
`k < n`, `i < d`, `c ∈ S_q^{n-1}`, and `decSZ C d q a (k, i, c) = b`. -/
theorem decSZ_encSZ_eq {n d q : Nat} (C : AlgCircuit ℤ n) (a b : Fin n → Nat)
    (hwf : C.WellFormed = true) (hdeg : maxIndivDeg C ≤ d)
    (hbq : ∀ j, b j < q) (ha : evalGrid C a ≠ 0) (hb : evalGrid C b = 0) :
    let code := encSZ C d q a b
    code.1 < n ∧ code.2.1 < d ∧ (∀ j, code.2.2 j < q) ∧
    decSZ C d q a code = b := by
  obtain ⟨hk, hne, hzero⟩ := findPivot_spec C a b ha hb
  set k := findPivot C a b
  let Ck := sliceCircuit C a b ⟨k, hk⟩
  have hwf_k : Ck.WellFormed = true := sliceCircuit_wellFormed C a b ⟨k, hk⟩ hwf
  have hdeg_k : Ck.formalDegree ≤ d := by
    rw [sliceCircuit_formalDegree_eq]
    exact Nat.le_trans (indivDeg_le_maxIndivDeg C ⟨k, hk⟩) hdeg
  obtain ⟨hQ_in, hQ_eval⟩ := at25_lemma38_univariate_coeff_extraction Ck d hwf_k hdeg_k
  set Q := extractUniPoly Ck d
  have hQ_a : evalUniPoly Q (a ⟨k, hk⟩ : ℤ) ≠ 0 := by
    rw [hQ_eval, sliceCircuit_eval_at_a]; exact hne
  have hQ_b : evalUniPoly Q (b ⟨k, hk⟩ : ℤ) = 0 := by
    rw [hQ_eval, sliceCircuit_eval_at_b]; exact hzero
  have hQ_nz : IsNonzeroUniPoly Q := by
    by_contra h0
    have hall : ∀ j < Q.length, uniCoeff Q j = 0 := by
      intro j hj; by_contra hcj; exact h0 ⟨j, hj, hcj⟩
    have hev0 : evalUniPoly Q (a ⟨k, hk⟩ : ℤ) = 0 := by
      rw [evalUniPoly_eq_sum]; unfold evalUniPolySum
      have hz : ∀ m ≤ Q.length,
          (List.range m).foldl (fun acc j => acc + uniCoeff Q j * (a ⟨k, hk⟩ : ℤ) ^ j) 0 = 0 := by
        intro m hm; induction m with
        | zero => rfl
        | succ m' ih =>
            rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
              ih (by omega), hall m' (by omega)]; ring
      exact hz Q.length (Nat.le_refl _)
    exact hQ_a hev0
  have hQ_len : (uniRootsList Q q).length ≤ d := by
    -- Pick a uniform bit bound `sQ` for `Q` from its finite list of coefficients.
    let sQ := Q.foldl (fun m c => max m (intBitLen c)) 0
    have hQS : InUniPolyS d sQ Q := by
      refine ⟨hQ_in, fun j hj => ?_⟩
      have hmem : uniCoeff Q j ∈ Q := by
        have hlt : j < Q.length := by rw [hQ_in]; omega
        simp only [uniCoeff, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
        exact List.getElem_mem hlt
      exact le_foldl_max_of_mem intBitLen Q 0 (uniCoeff Q j) hmem
    exact (at25_lemma34_univariate_fta_surj d q sQ d (Nat.le_refl d) Q
      (by simpa [synthBitBound] using hQS) hQ_nz).1
  have hmem_b : b ⟨k, hk⟩ ∈ uniRootsList Q q := by
    unfold uniRootsList
    simp [List.mem_filter, List.mem_range, hbq ⟨k, hk⟩, hQ_b]
  set i := (uniRootsList Q q).idxOf (b ⟨k, hk⟩)
  have hi_lt_roots : i < (uniRootsList Q q).length := List.idxOf_lt_length_iff.mpr hmem_b
  have hi_lt_d : i < d := Nat.lt_of_lt_of_le hi_lt_roots hQ_len
  have hroot_i : uniRootEnum Q q i = b ⟨k, hk⟩ := by
    unfold uniRootEnum
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt_roots, Option.getD_some]
    exact List.getElem_idxOf hi_lt_roots
  have henc : encSZ C d q a b = (k, i, dropCoord b k) := by
    unfold encSZ; simp [k, hk, Q, Ck, i]
  rw [henc]
  refine ⟨hk, hi_lt_d, dropCoord_lt hbq k, ?_⟩
  unfold decSZ
  simp only [hk, ↓reduceDIte]
  rw [sliceCircuit_insertCoord_dropCoord C a b hk 0]
  change insertCoord (dropCoord b k) k (uniRootEnum Q q i) = b
  rw [hroot_i]
  exact insertCoord_dropCoord b hk

/-- Finite zero set `Z_{C,q} ⊆ (Fin n → Fin q)` for a circuit `C : AlgCircuit ℤ n`. -/
def szGridZeros {n : Nat} (C : AlgCircuit ℤ n) (q : Nat) : Finset (Fin n → Fin q) :=
  Finset.univ.filter fun b => evalGrid C (fun j => (b j).val) = 0

/-- **Certified Cardinality Bound (`at25_sz_cardinality_bound`):**
For every well-formed `C : AlgCircuit ℤ n` with `maxIndivDeg C ≤ d` and witness `a ∈ S_q^n`
satisfying `C(a) ≠ 0`, `encSZ` injects `szGridZeros C q` into `Fin n × Fin d × (Fin (n - 1) → Fin q)`,
certifying `|Z_{C,q}| ≤ n * d * q ^ (n - 1)`. -/
theorem at25_sz_cardinality_bound {n d q : Nat} (C : AlgCircuit ℤ n) (a : Fin n → Nat)
    (hwf : C.WellFormed = true) (hdeg : maxIndivDeg C ≤ d) (ha : evalGrid C a ≠ 0) :
    (szGridZeros C q).card ≤ n * d * q ^ (n - 1) := by
  by_cases hq0 : q = 0
  · subst hq0
    by_cases hn0 : n = 0
    · subst hn0
      have ha_eq : ∀ b : Fin 0 → Fin 0, evalGrid C (fun j => (b j).val) = evalGrid C a := fun b => by
        congr 1; funext j; exact j.elim0
      have hemp : szGridZeros C 0 = ∅ := by
        ext b; simp [szGridZeros, ha_eq b, ha]
      simp [hemp]
    · have hemp : szGridZeros C 0 = ∅ := by
        ext b; exact Fin.elim0 (b ⟨0, Nat.pos_of_ne_zero hn0⟩)
      simp [hemp]
  · have hqpos : 0 < q := Nat.pos_of_ne_zero hq0
    by_cases hnd0 : n * d = 0
    · have hemp : szGridZeros C q = ∅ := by
        ext b; simp only [szGridZeros, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro h0
        have hinv := decSZ_encSZ_eq C a (fun j => (b j).val) hwf hdeg (fun j => (b j).isLt) ha h0
        rcases Nat.mul_eq_zero.mp hnd0 with rfl | rfl <;> omega
      simp [hemp]
    · have hn0 : 0 < n := Nat.pos_of_ne_zero (fun h => hnd0 (by simp [h]))
      have hd0 : 0 < d := Nat.pos_of_ne_zero (fun h => hnd0 (by simp [h]))
      let f : (Fin n → Fin q) → Fin n × Fin d × (Fin (n - 1) → Fin q) := fun b =>
        let code := encSZ C d q a (fun j => (b j).val)
        if h : code.1 < n ∧ code.2.1 < d ∧ ∀ j, code.2.2 j < q then
          (⟨code.1, h.1⟩, ⟨code.2.1, h.2.1⟩, fun j => ⟨code.2.2 j, h.2.2 j⟩)
        else
          (⟨0, hn0⟩, ⟨0, hd0⟩, fun _ => ⟨0, hqpos⟩)
      have hinj : Set.InjOn f (szGridZeros C q : Set (Fin n → Fin q)) := by
        intro b₁ hb₁ b₂ hb₂ heq
        have hz₁ : evalGrid C (fun j => (b₁ j).val) = 0 := (Finset.mem_filter.mp hb₁).2
        have hz₂ : evalGrid C (fun j => (b₂ j).val) = 0 := (Finset.mem_filter.mp hb₂).2
        have h1 := decSZ_encSZ_eq C a (fun j => (b₁ j).val) hwf hdeg (fun j => (b₁ j).isLt) ha hz₁
        have h2 := decSZ_encSZ_eq C a (fun j => (b₂ j).val) hwf hdeg (fun j => (b₂ j).isLt) ha hz₂
        have hc1 : encSZ C d q a (fun j => (b₁ j).val) = encSZ C d q a (fun j => (b₂ j).val) := by
          have hp1 : (encSZ C d q a fun j => (b₁ j).val).1 < n ∧
              (encSZ C d q a fun j => (b₁ j).val).2.1 < d ∧
              ∀ j, (encSZ C d q a fun j => (b₁ j).val).2.2 j < q := ⟨h1.1, h1.2.1, h1.2.2.1⟩
          have hp2 : (encSZ C d q a fun j => (b₂ j).val).1 < n ∧
              (encSZ C d q a fun j => (b₂ j).val).2.1 < d ∧
              ∀ j, (encSZ C d q a fun j => (b₂ j).val).2.2 j < q := ⟨h2.1, h2.2.1, h2.2.2.1⟩
          have hf1 : f b₁ = (⟨(encSZ C d q a fun j => (b₁ j).val).1, hp1.1⟩,
              ⟨(encSZ C d q a fun j => (b₁ j).val).2.1, hp1.2.1⟩,
              fun j => ⟨(encSZ C d q a fun j => (b₁ j).val).2.2 j, hp1.2.2 j⟩) := by
            dsimp only [f]; simp [hp1]
          have hf2 : f b₂ = (⟨(encSZ C d q a fun j => (b₂ j).val).1, hp2.1⟩,
              ⟨(encSZ C d q a fun j => (b₂ j).val).2.1, hp2.2.1⟩,
              fun j => ⟨(encSZ C d q a fun j => (b₂ j).val).2.2 j, hp2.2.2 j⟩) := by
            dsimp only [f]; simp [hp2]
          rw [hf1, hf2] at heq
          have hk_eq := congrArg (fun p => p.1.val) heq
          have hi_eq := congrArg (fun p => p.2.1.val) heq
          have hc_eq : (encSZ C d q a fun j => (b₁ j).val).2.2 =
              (encSZ C d q a fun j => (b₂ j).val).2.2 := by
            funext j; exact congrArg (fun p => (p.2.2 j).val) heq
          exact Prod.ext hk_eq (Prod.ext hi_eq hc_eq)
        have hdec : (fun j => (b₁ j).val) = (fun j => (b₂ j).val) := by
          rw [← h1.2.2.2, hc1, h2.2.2.2]
        funext j; exact Fin.ext (congrFun hdec j)
      have hcard := Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hinj
      simpa [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, Nat.mul_assoc] using hcard

/-- Bridge to `PNP.SchwartzZippelPIT.gridZeros`: for `1 ≤ q`, `szGridZeros C q` has the exact
same cardinality as `gridZeros C.toMvPoly (intGrid (q - 1))`. -/
theorem szGridZeros_card_eq_gridZeros {n q : Nat} (C : AlgCircuit ℤ n) (hq : 1 ≤ q) :
    (gridZeros C.toMvPoly (intGrid (q - 1))).card = (szGridZeros C q).card := by
  refine Finset.card_bij (fun x hx => fun j => ⟨(x j).toNat, ?_⟩) ?_ ?_ ?_
  · have hmem : x j ∈ intGrid (q - 1) := (mem_gridZeros.mp hx).1 j
    rcases Finset.mem_image.mp hmem with ⟨k, hk, hkx⟩
    have hklt : k < q := by have := Finset.mem_range.mp hk; omega
    rw [← hkx, Int.toNat_natCast]; exact hklt
  · intro x hx
    simp only [szGridZeros, Finset.mem_filter, Finset.mem_univ, true_and]
    have hpts := (mem_gridZeros.mp hx).1
    have hcast : (fun j : Fin n => ((x j).toNat : ℤ)) = x := by
      funext j
      rcases Finset.mem_image.mp (hpts j) with ⟨k, _, hkx⟩
      rw [← hkx, Int.toNat_natCast]
    unfold evalGrid; dsimp only; rw [hcast, ← eval_toMvPoly_eq_eval]
    exact (mem_gridZeros.mp hx).2
  · intro x₁ hx₁ x₂ hx₂ heq
    have hp1 := (mem_gridZeros.mp hx₁).1
    have hp2 := (mem_gridZeros.mp hx₂).1
    funext j
    rcases Finset.mem_image.mp (hp1 j) with ⟨k₁, _, hk₁⟩
    rcases Finset.mem_image.mp (hp2 j) with ⟨k₂, _, hk₂⟩
    have hv := congrArg Fin.val (congrFun heq j)
    dsimp only at hv
    rw [← hk₁, ← hk₂, Int.toNat_natCast, Int.toNat_natCast] at hv
    rw [← hk₁, ← hk₂, hv]
  · intro b hb
    refine ⟨fun j => ((b j).val : ℤ), ?_, ?_⟩
    · refine mem_gridZeros.mpr ⟨fun j => ?_, ?_⟩
      · exact Finset.mem_image.mpr ⟨(b j).val, Finset.mem_range.mpr (by have := (b j).isLt; omega), rfl⟩
      · rw [eval_toMvPoly_eq_eval]
        exact (Finset.mem_filter.mp hb).2
    · funext j; apply Fin.ext; exact Int.toNat_natCast (b j).val

/-- **Negative Check (`at25_sz_nonwitness_counterexample`):**
When the anchor `a` is itself a root (`C(a) = 0`), the hybrid walk finds no nonzero-to-zero
transition for the identically-zero circuit `C(x) = 0`, so `findPivot C a b = n`. -/
theorem at25_sz_nonwitness_counterexample :
    let C : AlgCircuit ℤ 2 := ⟨[.const 0], 0⟩
    let a : Fin 2 → Nat := fun _ => 0
    let b : Fin 2 → Nat := fun _ => 1
    evalGrid C a = 0 ∧ findPivot C a b = 2 := by
  decide

/-! ## Section 3: Clocked `CorePolyTimeFn` / `BMPolyTimeFn` / `PV₁` / `S¹₂` Word Realizers -/

/-- Canonical encoding of an `n`-variable integer algebraic gate as `(tag, payload)`. -/
def encodeAlgGateNW {n : Nat} : AlgGate ℤ n → BWord
  | .const c => pairWord [] (encodeIntB c)
  | .var j => pairWord [true] (unaryNat j.val)
  | .add u v => pairWord [true, true] (pairWord (unaryNat u) (unaryNat v))
  | .mul u v => pairWord [true, true, true] (pairWord (unaryNat u) (unaryNat v))

/-- Canonical encoding of an `n`-variable integer algebraic circuit as `(gatesW, outU)`. -/
def encodeAlgCircuitNW {n : Nat} (C : AlgCircuit ℤ n) : BWord :=
  pairWord (encodePairList (C.gates.map encodeAlgGateNW)) (unaryNat C.out)

/-- Canonical encoding of a natural-number grid point `x : Fin n → Nat` as a `pairList` of
`encodeNatB` words. -/
def encodePointW {n : Nat} (x : Fin n → Nat) : BWord :=
  encodePairList ((List.finRange n).map fun j => encodeNatB (x j))

/-- Lookup of coordinate `j : Fin n` in `encodePointW x` returns `encodeNatB (x j)`. -/
theorem pairListNthW_encodePointW {n : Nat} (x : Fin n → Nat) (j : Fin n) :
    pairListNthW (encodePointW x) (unaryNat j.val) = encodeNatB (x j) := by
  unfold encodePointW
  rw [pairListNthW_encodePairList]
  have hlt : j.val < (List.finRange n).length := by simp [j.isLt]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlt,
    List.getElem_finRange, Fin.cast_mk, Option.map_some, Option.getD_some]

/-- Reverse-table wire lookup returning `(valW, degU)` for wire `vU`, normalizing `vU` by length
to unary and defaulting to `(encodeIntB 0, [true])` out of bounds. -/
def lookupValW (cntU tblW vU : BWord) : BWord :=
  let vN := unaryNat vU.length
  if leUnaryW (true :: vN) cntU then pairListNthW tblW (subUnaryW cntU (true :: vN))
  else pairWord (encodeIntB 0) [true]

/-- Exact semantics of `lookupValW` on a reversed table of `(val, deg)` entries for any `vU`. -/
theorem lookupValW_spec_any (entries : List (ℤ × Nat)) (vU : BWord) :
    lookupValW (unaryNat entries.length)
      (encodePairList (entries.reverse.map fun e => pairWord (encodeIntB e.1) (unaryNat e.2))) vU =
    let e := entries.getD vU.length (0, 1)
    pairWord (encodeIntB e.1) (unaryNat e.2) := by
  unfold lookupValW; dsimp only; set v := vU.length
  rw [show true :: unaryNat v = unaryNat (v + 1) by simp [unaryNat, List.replicate_succ],
    leUnaryW_unaryNat, subUnaryW_unaryNat]
  by_cases hv : v + 1 ≤ entries.length
  · simp only [hv, decide_true, ↓reduceIte, pairListNthW_encodePairList]
    have hget_rev : entries.reverse[entries.length - (v + 1)]? = entries[v]? := by
      rw [List.getElem?_reverse (by omega)]
      rw [show entries.length - 1 - (entries.length - (v + 1)) = v by omega]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, hget_rev,
      List.getElem?_eq_getElem (by omega : v < entries.length), Option.map_some, Option.getD_some]
  · simp only [hv, decide_false, Bool.false_eq_true, ↓reduceIte]
    simp [unaryNat, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : entries.length ≤ v)]

/-- One degree-guarded multivariate gate evaluation step `(valW, degU)`. -/
def evalAlgGateW (dU ptW cntU tblW gW : BWord) : BWord :=
  let tag := fstWord gW; let pay := sndWord gW
  if tag == [] then pairWord (addIntB pay (encodeIntB 0)) [true]
  else if tag == [true] then
    pairWord (mkIntB false (pairListNthW ptW (unaryNat pay.length))) [true]
  else if tag == [true, true] then
    let e1 := lookupValW cntU tblW (fstWord pay)
    let e2 := lookupValW cntU tblW (sndWord pay)
    pairWord (addIntB (fstWord e1) (fstWord e2)) (maxUnaryW (sndWord e1) (sndWord e2))
  else if tag == [true, true, true] then
    let e1 := lookupValW cntU tblW (fstWord pay)
    let e2 := lookupValW cntU tblW (sndWord pay)
    let degSum := sndWord e1 ++ sndWord e2
    if leUnaryW degSum dU then pairWord (mulIntB (fstWord e1) (fstWord e2)) degSum
    else pairWord (encodeIntB 0) [true]
  else pairWord (encodeIntB 0) [true]

/-- **Clocked Degree-Guarded Multivariate Circuit Evaluation (`evalAlgCircuitW`):**
Evaluates `inp = pairWord (pairWord circW dU) ptW`, computing `encodeIntB (evalGrid C x)` in
polynomial time on all binary inputs by tracking AT25 syntactic wire degrees up to `|dU|`. -/
def evalAlgCircuitW (inp : BWord) : BWord :=
  let circW := fstWord (fstWord inp)
  let dU := unaryNat (sndWord (fstWord inp)).length
  let ptW := sndWord inp
  let gatesW := fstWord circW
  let outU := sndWord circW
  let res := gatesW.foldl (fun acc _ =>
    let rem := fstWord acc; let st := sndWord acc
    if rem.isEmpty then acc
    else
      let cntU := fstWord st; let tblW := sndWord st
      let entry := evalAlgGateW dU ptW cntU tblW (fstWord rem)
      pairWord (sndWord rem) (pairWord (true :: cntU) (pairWord entry tblW)))
    (pairWord gatesW (pairWord [] []))
  let st := sndWord res
  fstWord (lookupValW (fstWord st) (sndWord st) outU)

/-- Componentwise `getD` on zipped lists of equal length. -/
private theorem getD_zip_eq2 {α β : Type} (a₀ : α) (b₀ : β) :
    ∀ (l₁ : List α) (l₂ : List β), l₁.length = l₂.length →
      ∀ v : Nat, (l₁.zip l₂).getD v (a₀, b₀) = (l₁.getD v a₀, l₂.getD v b₀)
  | [], [], _, _ => rfl
  | _ :: _, _ :: _, _, 0 => rfl
  | _ :: as, _ :: bs, h, v + 1 => getD_zip_eq2 a₀ b₀ as bs (by simp at h; exact h) v

/-- Exact semantic correctness of `evalAlgCircuitW` on well-formed circuits with `at25MaxDeg C ≤ d`. -/
theorem evalAlgCircuitW_spec {n : Nat} (C : AlgCircuit ℤ n) (d : Nat) (x : Fin n → Nat)
    (hwf : C.WellFormed = true) (hdeg : at25MaxDeg C ≤ d) :
    evalAlgCircuitW (pairWord (pairWord (encodeAlgCircuitNW C) (unaryNat d)) (encodePointW x)) =
      encodeIntB (evalGrid C x) := by
  have hval : algGatesValid 0 C.gates = true := ((Bool.and_eq_true _ _).mp hwf).1
  let dU := unaryNat d; let ptW := encodePointW x
  let step : BWord → Bool → BWord := fun acc _ =>
    let rem := fstWord acc; let st := sndWord acc
    if rem.isEmpty then acc
    else
      let cntU := fstWord st; let tblW := sndWord st
      pairWord (sndWord rem) (pairWord (true :: cntU) (pairWord (evalAlgGateW dU ptW cntU tblW (fstWord rem)) tblW))
  let encTbl : List (ℤ × Nat) → BWord := fun es =>
    encodePairList (es.reverse.map fun e => pairWord (encodeIntB e.1) (unaryNat e.2))
  have hfold : ∀ (m : BWord) (vals : List ℤ) (degs : List Nat) (gs : List (AlgGate ℤ n)),
      gs.length ≤ m.length → vals.length = degs.length → algGatesValid vals.length gs = true →
      (∀ u < (at25WireDegs degs gs).length, (at25WireDegs degs gs).getD u 1 ≤ d) →
      m.foldl step (pairWord (encodePairList (gs.map encodeAlgGateNW))
          (pairWord (unaryNat vals.length) (encTbl (vals.zip degs)))) =
        pairWord [] (pairWord (unaryNat (vals.length + gs.length))
          (encTbl ((evalAlgGates (RingHom.id ℤ) (fun j => (x j : ℤ)) vals gs).zip (at25WireDegs degs gs)))) := by
    intro m; induction m with
    | nil =>
        intro vals degs gs hle _ _ _
        cases gs with
        | nil => simp [encodePairList, evalAlgGates, at25WireDegs]
        | cons _ _ => simp at hle
    | cons b bs ih =>
        intro vals degs gs hle hvd hvalid hdle
        rw [List.foldl_cons]
        cases gs with
        | nil =>
            have hst : step (pairWord (encodePairList [])
                (pairWord (unaryNat vals.length) (encTbl (vals.zip degs)))) b =
                pairWord (encodePairList []) (pairWord (unaryNat vals.length) (encTbl (vals.zip degs))) := by
              simp [step, encodePairList]
            simp only [List.map_nil]; rw [hst]
            simpa [encodePairList] using ih vals degs [] (Nat.zero_le _) hvd hvalid hdle
        | cons g gs =>
            have hne : (pairWord (encodeAlgGateNW g) (encodePairList (gs.map encodeAlgGateNW))).isEmpty = false := by
              apply List.isEmpty_eq_false_iff.mpr
              intro h0; have := congrArg List.length h0; simp [pairWord_length] at this
            simp only [algGatesValid, Bool.and_eq_true] at hvalid
            have hzip_len : (vals.zip degs).length = vals.length := by simp [List.length_zip, hvd]
            have hget_zip := getD_zip_eq2 (0 : ℤ) 1 vals degs hvd
            have hdeg_g : at25GateDeg degs g ≤ d := by
              have h1 := hdle degs.length (by rw [at25WireDegs_length, List.length_cons]; omega)
              rw [at25WireDegs, at25WireDegs_prefix_getD (degs ++ [at25GateDeg degs g]) gs degs.length (by simp)] at h1
              simpa [List.getD_eq_getElem?_getD] using h1
            have hgate : evalAlgGateW dU ptW (unaryNat vals.length) (encTbl (vals.zip degs)) (encodeAlgGateNW g) =
                pairWord (encodeIntB (evalAlgGate (RingHom.id ℤ) (fun j => (x j : ℤ)) vals g))
                  (unaryNat (at25GateDeg degs g)) := by
              cases g with
              | const c =>
                  have ha : addIntB (encodeIntB c) (encodeIntB 0) = encodeIntB c := by
                    rw [addIntB_eq, (encodeIntB_spec c).2, (encodeIntB_spec 0).2, add_zero]
                  simp only [evalAlgGateW, encodeAlgGateNW, fstWord_pairWord, sndWord_pairWord,
                    beq_self_eq_true, ↓reduceIte, ha, evalAlgGate, RingHom.id_apply, at25GateDeg]
                  rfl
              | var j =>
                  have hmk : mkIntB false (encodeNatB (x j)) = encodeIntB (x j : ℤ) := by
                    have hm := mkIntB_spec false (encodeNatB (x j)); rw [decodeNatB_encodeNatB] at hm; simpa using hm
                  simp only [evalAlgGateW, encodeAlgGateNW, ptW, fstWord_pairWord, sndWord_pairWord,
                    beq_self_eq_true, ↓reduceIte, unaryNat_length, pairListNthW_encodePointW, hmk,
                    evalAlgGate, at25GateDeg]
                  rfl
              | add u v =>
                  have hlu1 := lookupValW_spec_any (vals.zip degs) (unaryNat u)
                  have hlu2 := lookupValW_spec_any (vals.zip degs) (unaryNat v)
                  rw [hzip_len, unaryNat_length] at hlu1 hlu2
                  dsimp only [evalAlgGateW, encodeAlgGateNW, encTbl]
                  simp only [fstWord_pairWord, sndWord_pairWord, hlu1, hlu2, hget_zip,
                    addIntB_eq, (encodeIntB_spec _).2, maxUnaryW_unaryNat, evalAlgGate, at25GateDeg]
                  rfl
              | mul u v =>
                  have hlu1 := lookupValW_spec_any (vals.zip degs) (unaryNat u)
                  have hlu2 := lookupValW_spec_any (vals.zip degs) (unaryNat v)
                  rw [hzip_len, unaryNat_length] at hlu1 hlu2
                  have happ : unaryNat (degs.getD u 1) ++ unaryNat (degs.getD v 1) =
                      unaryNat (degs.getD u 1 + degs.getD v 1) := by
                    rw [unaryNat, unaryNat, unaryNat, ← List.replicate_add]
                  have hle_deg : degs.getD u 1 + degs.getD v 1 ≤ d := by simpa [at25GateDeg] using hdeg_g
                  dsimp only [evalAlgGateW, encodeAlgGateNW, dU, encTbl]
                  simp only [fstWord_pairWord, sndWord_pairWord, hlu1, hlu2, hget_zip, happ,
                    leUnaryW_unaryNat, hle_deg, decide_true, ↓reduceIte,
                    mulIntB_eq, (encodeIntB_spec _).2, evalAlgGate, at25GateDeg]
                  rfl
            have hst : step (pairWord (encodePairList ((g :: gs).map encodeAlgGateNW))
                (pairWord (unaryNat vals.length) (encTbl (vals.zip degs)))) b =
                pairWord (encodePairList (gs.map encodeAlgGateNW))
                  (pairWord (unaryNat (vals ++ [evalAlgGate (RingHom.id ℤ) (fun j => (x j : ℤ)) vals g]).length)
                    (encTbl ((vals ++ [evalAlgGate (RingHom.id ℤ) (fun j => (x j : ℤ)) vals g]).zip
                      (degs ++ [at25GateDeg degs g])))) := by
              have hzip_app : (vals ++ [evalAlgGate (RingHom.id ℤ) (fun j => (x j : ℤ)) vals g]).zip
                  (degs ++ [at25GateDeg degs g]) =
                  vals.zip degs ++ [(evalAlgGate (RingHom.id ℤ) (fun j => (x j : ℤ)) vals g, at25GateDeg degs g)] := by
                rw [List.zip_append hvd]; rfl
              simp only [step, List.map_cons, encodePairList, fstWord_pairWord, sndWord_pairWord,
                hne, Bool.false_eq_true, ↓reduceIte, hgate, hzip_app, encTbl,
                List.reverse_append, List.reverse_singleton, List.singleton_append,
                List.map_cons, List.length_append, List.length_singleton]
              simp [unaryNat, List.replicate_succ]
            rw [hst, evalAlgGates, at25WireDegs]
            have hrec := ih (vals ++ [evalAlgGate (RingHom.id ℤ) (fun j => (x j : ℤ)) vals g])
              (degs ++ [at25GateDeg degs g]) gs (by simp at hle; omega) (by simp [hvd])
              (by simpa [List.length_append, List.length_singleton] using hvalid.2)
              (by simpa [at25WireDegs] using hdle)
            simpa [List.length_append, List.length_singleton, List.length_cons,
              Nat.add_assoc, Nat.add_comm 1] using hrec
  have hd_all : ∀ u < (at25WireDegs [] C.gates).length, (at25WireDegs [] C.gates).getD u 1 ≤ d :=
    fun u hu => Nat.le_trans (at25WireDegs_le_maxDeg C hu) hdeg
  have hlen_gs : C.gates.length ≤ (encodePairList (C.gates.map encodeAlgGateNW)).length := by
    simpa [List.length_map] using
      CuttingPlanesWordArith.list_length_le_encodePairList (C.gates.map encodeAlgGateNW)
  unfold evalAlgCircuitW encodeAlgCircuitNW
  simp only [fstWord_pairWord, sndWord_pairWord, unaryNat_length]
  have h := hfold (encodePairList (C.gates.map encodeAlgGateNW)) [] [] C.gates hlen_gs rfl hval hd_all
  dsimp only [step, dU, ptW, encTbl] at h
  have h0u : unaryNat 0 = [] := rfl
  simp only [List.length_nil, Nat.zero_add, List.zip_nil_left, List.reverse_nil, List.map_nil,
    encodePairList, h0u] at h
  rw [h, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord]
  have hlen_vals : (evalAlgGates (RingHom.id ℤ) (fun j => (x j : ℤ)) [] C.gates).length = C.gates.length := by
    have haux : ∀ (vs : List ℤ) (gs : List (AlgGate ℤ n)),
        (evalAlgGates (RingHom.id ℤ) (fun j => (x j : ℤ)) vs gs).length = vs.length + gs.length := by
      intro vs gs; induction gs generalizing vs with
      | nil => simp [evalAlgGates]
      | cons _ _ ih => rw [evalAlgGates, ih]; simp; omega
    simpa using haux [] C.gates
  have hlen_deg : (at25WireDegs [] C.gates).length = C.gates.length := by simpa using at25WireDegs_length [] C.gates
  have hzip_l : ((evalAlgGates (RingHom.id ℤ) (fun j => (x j : ℤ)) [] C.gates).zip
      (at25WireDegs [] C.gates)).length = C.gates.length := by rw [List.length_zip, hlen_vals, hlen_deg, Nat.min_self]
  have hlu := lookupValW_spec_any ((evalAlgGates (RingHom.id ℤ) (fun j => (x j : ℤ)) [] C.gates).zip
    (at25WireDegs [] C.gates)) (unaryNat C.out)
  rw [hzip_l, unaryNat_length] at hlu
  rw [hlu, fstWord_pairWord]; congr 1
  unfold evalGrid AlgCircuit.eval AlgCircuit.evalHom
  have hgz := getD_zip_eq2 (0 : ℤ) 1 (evalAlgGates (RingHom.id ℤ) (fun j => (x j : ℤ)) [] C.gates)
    (at25WireDegs [] C.gates) (by rw [hlen_vals, hlen_deg]) C.out
  simpa using congrArg Prod.fst hgz

/-- **`evalAlgCircuitW` is clocked `CorePolyTimeFn` (`core_evalAlgCircuitW`):**
polynomial-time execution on ALL inputs via the quadratic wire-value bit-complexity invariant
`(t + 2 + s) * (2 * d_u - 1)`. -/
theorem core_evalAlgCircuitW : CorePolyTimeFn evalAlgCircuitW := by
  have core_lval : ∀ {fc ft fv : BWord → BWord},
      CorePolyTimeFn fc → CorePolyTimeFn ft → CorePolyTimeFn fv →
      CorePolyTimeFn (fun x => lookupValW (fc x) (ft x) (fv x)) := fun hc ht hv =>
    let hvN := core_unaryLen_of hv
    (core_iteBool (core_leUnaryW_of (core_consBit_of hvN true) hc)
      (core_pairListNthW_of ht (core_subUnaryW_of hc (core_consBit_of hvN true)))
      (core_const (pairWord (encodeIntB 0) [true]))).of_eq fun _ => rfl
  let step : Bool → BWord → BWord → BWord := fun _ acc inp =>
    let rem := fstWord acc; let st := sndWord acc
    if rem.isEmpty then acc
    else
      let dU := unaryNat (sndWord (fstWord inp)).length
      let ptW := sndWord inp; let cntU := fstWord st; let tblW := sndWord st
      pairWord (sndWord rem) (pairWord (true :: cntU) (pairWord (evalAlgGateW dU ptW cntU tblW (fstWord rem)) tblW))
  have hacc : CorePolyTimeFn (fun p => fstWord (sndWord p)) := core_fst_of core_snd
  have hinp : CorePolyTimeFn (fun p => sndWord (sndWord p)) := core_snd_of core_snd
  have hrem := core_fst_of hacc; have hst := core_snd_of hacc
  have hdU := core_unaryLen_of (core_snd_of (core_fst_of hinp))
  have hptW := core_snd_of hinp; have hcnt := core_fst_of hst; have htbl := core_snd_of hst
  have hgW := core_fst_of hrem; have htag := core_fst_of hgW; have hpay := core_snd_of hgW
  have he1 := core_lval hcnt htbl (core_fst_of hpay); have he2 := core_lval hcnt htbl (core_snd_of hpay)
  have hdegSum := core_append (core_snd_of he1) (core_snd_of he2)
  have hgate : CorePolyTimeFn (fun p =>
      evalAlgGateW (unaryNat (sndWord (fstWord (sndWord (sndWord p)))).length)
        (sndWord (sndWord (sndWord p))) (fstWord (sndWord (fstWord (sndWord p))))
        (sndWord (sndWord (fstWord (sndWord p)))) (fstWord (fstWord (fstWord (sndWord p))))) :=
    (core_iteBool (core_eq htag (core_const []))
      (core_pair (core_addIntB_of hpay (core_const (encodeIntB 0))) (core_const [true]))
      (core_iteBool (core_eq htag (core_const [true]))
        (core_pair (core_mkIntB_of (core_const [false]) (core_pairListNthW_of hptW (core_unaryLen_of hpay)))
          (core_const [true]))
        (core_iteBool (core_eq htag (core_const [true, true]))
          (core_pair (core_addIntB_of (core_fst_of he1) (core_fst_of he2))
            (core_maxUnaryW_of (core_snd_of he1) (core_snd_of he2)))
          (core_iteBool (core_eq htag (core_const [true, true, true]))
            (core_iteBool (core_leUnaryW_of hdegSum hdU)
              (core_pair (core_mulIntB_of (core_fst_of he1) (core_fst_of he2)) hdegSum)
              (core_const (pairWord (encodeIntB 0) [true])))
            (core_const (pairWord (encodeIntB 0) [true])))))).of_eq fun _ => rfl
  have hstep : CorePolyTimeFn (fun p => step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool (core_isNil_of hrem) hacc
      (core_pair (core_snd_of hrem) (core_pair (core_consBit_of hcnt true) (core_pair hgate htbl)))).of_eq fun _ => rfl
  let encTbl : List (ℤ × Nat) → BWord := fun es =>
    encodePairList (es.reverse.map fun e => pairWord (encodeIntB e.1) (unaryNat e.2))
  let Inv : BWord → BWord → Prop := fun u acc =>
    let d := (sndWord (fstWord u)).length
    let s := (fstWord (fstWord (fstWord u))).length + (sndWord u).length
    ∃ rem entries,
      acc = pairWord rem (pairWord (unaryNat entries.length) (encTbl entries)) ∧
      rem.length + entries.length ≤ (fstWord (fstWord (fstWord u))).length ∧
      ∀ k < entries.length,
        let e := entries.getD k (0, 1)
        1 ≤ e.2 ∧ e.2 ≤ max d 1 ∧ intBitLen e.1 ≤ (k + 2 + s) * (2 * e.2 - 1)
  have hgates : CorePolyTimeFn (fun u => fstWord (fstWord (fstWord u))) := core_fst_of (core_fst_of core_fst)
  have hloop := core_loopBits_bounded hgates
    (core_pair hgates (core_pair (core_const []) (core_const []))) hstep Inv 64 3
    (fun u => ⟨fstWord (fstWord (fstWord u)), [], by simp [encTbl, unaryNat, encodePairList],
      by simp, fun _ h => nomatch h⟩)
    (fun u _ acc ⟨rem, entries, hacc, hl, hinv⟩ => by
      subst hacc
      set d := (sndWord (fstWord u)).length
      set gLen := (fstWord (fstWord (fstWord u))).length
      set s := gLen + (sndWord u).length
      have hd_u : d ≤ u.length := Nat.le_trans (sndWord_length_le _) (fstWord_length_le u)
      have hg_u : gLen ≤ u.length :=
        Nat.le_trans (fstWord_length_le _) (Nat.le_trans (fstWord_length_le _) (fstWord_length_le u))
      have hp_u : (sndWord u).length ≤ u.length := sndWord_length_le u
      have hbd_tbl : (encTbl entries).length ≤ 40 * (u.length + 1) ^ 3 := by
        have hmem_bd : ∀ w ∈ entries.reverse.map (fun e => pairWord (encodeIntB e.1) (unaryNat e.2)),
            w.length ≤ 18 * (u.length + 1) ^ 2 := by
          intro w hw
          rcases List.mem_map.mp hw with ⟨e, he_rev, rfl⟩
          rcases List.mem_iff_getElem.mp (List.mem_reverse.mp he_rev) with ⟨k, hk, hke⟩
          have hki := hinv k hk
          have hget : entries.getD k (0, 1) = e := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, hke]
          rw [hget] at hki
          have hbl : intBitLen e.1 ≤ 6 * (u.length + 1) ^ 2 := by
            have hm := Nat.mul_le_mul (by omega : k + 2 + s ≤ 3 * (u.length + 1))
              (by omega : 2 * e.2 - 1 ≤ 2 * (u.length + 1))
            have h6 : 3 * (u.length + 1) * (2 * (u.length + 1)) = 6 * (u.length + 1) ^ 2 := by ring
            omega
          rw [pairWord_length, encodeIntB_length_eq_bitLen, unaryNat_length]
          have hsq : u.length + 1 ≤ (u.length + 1) ^ 2 := by
            rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
          omega
        have h1 := encodePairList_length_le_of_mem hmem_bd
        rw [List.length_map, List.length_reverse] at h1
        have h2 : entries.length * (2 * (18 * (u.length + 1) ^ 2) + 1) ≤
            (u.length + 1) * (37 * (u.length + 1) ^ 2) :=
          Nat.mul_le_mul (by omega) (by have := Nat.one_le_pow 2 (u.length + 1) (Nat.succ_pos _); omega)
        have h3 : (u.length + 1) * (37 * (u.length + 1) ^ 2) = 37 * (u.length + 1) ^ 3 := by ring
        dsimp only [encTbl]; omega
      have hbd : (pairWord rem (pairWord (unaryNat entries.length) (encTbl entries))).length ≤
          64 * (u.length + 1) ^ 3 := by
        simp only [pairWord_length, unaryNat_length]
        have h1 : u.length + 1 ≤ (u.length + 1) ^ 3 := by
          rw [show (u.length + 1) ^ 3 = (u.length + 1) * (u.length + 1) ^ 2 by ring]
          exact Nat.le_mul_of_pos_right _ (Nat.one_le_pow 2 _ (Nat.succ_pos _))
        omega
      refine ⟨hbd, ?_⟩
      by_cases hemp : rem = []
      · subst hemp; exact ⟨[], entries, by simp [step], hl, hinv⟩
      · have hparts := pairWord_parts_length_le hemp
        have hlu_prop : ∀ vU : BWord,
            let e := entries.getD vU.length (0, 1)
            1 ≤ e.2 ∧ e.2 ≤ max d 1 ∧ (entries.length = 0 → e.1 = 0) ∧
            intBitLen e.1 ≤ (entries.length - 1 + 2 + s) * (2 * e.2 - 1) := by
          intro vU
          by_cases hv : vU.length < entries.length
          · have hki := hinv vU.length hv
            exact ⟨hki.1, hki.2.1, fun h0 => by omega,
              Nat.le_trans hki.2.2 (Nat.mul_le_mul_right _ (by omega))⟩
          · have hdef : entries.getD vU.length (0, 1) = (0, 1) := by
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : entries.length ≤ vU.length)]
            rw [hdef]; exact ⟨Nat.le_refl 1, le_max_right d 1, fun _ => rfl, by simp [intBitLen]⟩
        have hzeroF : ∃ eNew : ℤ × Nat,
            pairWord (encodeIntB 0) [true] = pairWord (encodeIntB eNew.1) (unaryNat eNew.2) ∧
            1 ≤ eNew.2 ∧ eNew.2 ≤ max d 1 ∧ intBitLen eNew.1 ≤ (entries.length + 2 + s) * (2 * eNew.2 - 1) :=
          ⟨(0, 1), rfl, Nat.le_refl 1, le_max_right d 1, by simp [intBitLen]⟩
        have hnext : ∃ eNew : ℤ × Nat,
            evalAlgGateW (unaryNat d) (sndWord u) (unaryNat entries.length) (encTbl entries) (fstWord rem) =
              pairWord (encodeIntB eNew.1) (unaryNat eNew.2) ∧
            1 ≤ eNew.2 ∧ eNew.2 ≤ max d 1 ∧
            intBitLen eNew.1 ≤ (entries.length + 2 + s) * (2 * eNew.2 - 1) := by
          unfold evalAlgGateW; set tag := fstWord (fstWord rem); set pay := sndWord (fstWord rem)
          by_cases ht0 : (tag == []) = true
          · simp only [ht0, ↓reduceIte]
            have ha : addIntB pay (encodeIntB 0) = encodeIntB (decodeIntB pay) := by
              rw [addIntB_eq, (encodeIntB_spec 0).2, add_zero]
            refine ⟨(decodeIntB pay, 1), by rw [ha]; rfl, Nat.le_refl 1, le_max_right d 1, ?_⟩
            have hpl : pay.length ≤ gLen :=
              Nat.le_trans (sndWord_length_le _) (Nat.le_trans (fstWord_length_le _) (by omega))
            have hbl := Nat.le_trans (intBitLen_decodeIntB_le pay) hpl
            dsimp only; omega
          · simp only [ht0, Bool.false_eq_true, ↓reduceIte]
            by_cases ht1 : (tag == [true]) = true
            · simp only [ht1, ↓reduceIte]
              set w := pairListNthW (sndWord u) (unaryNat pay.length)
              have hmk : mkIntB false w = encodeIntB (decodeNatB w : ℤ) := by
                simpa using mkIntB_spec false w
              refine ⟨((decodeNatB w : ℤ), 1), by rw [hmk]; rfl, Nat.le_refl 1, le_max_right d 1, ?_⟩
              have hbl : intBitLen (decodeNatB w : ℤ) ≤ (sndWord u).length := by
                rw [intBitLen_le_iff_natAbs_lt_two_pow, Int.natAbs_natCast]
                exact Nat.lt_of_lt_of_le (decodeNatB_lt_two_pow_len w)
                  (Nat.pow_le_pow_right (by decide) (pairListNthW_length_le _ _))
              dsimp only; omega
            · simp only [ht1, Bool.false_eq_true, ↓reduceIte]
              by_cases ht2 : (tag == [true, true]) = true
              · simp only [ht2, ↓reduceIte]
                have hlu1 := lookupValW_spec_any entries (fstWord pay)
                have hlu2 := lookupValW_spec_any entries (sndWord pay)
                obtain ⟨he1_pos, he1_max, he1_z0, he1_bd⟩ := hlu_prop (fstWord pay)
                obtain ⟨he2_pos, he2_max, he2_z0, he2_bd⟩ := hlu_prop (sndWord pay)
                set e1 := entries.getD (fstWord pay).length (0, 1)
                set e2 := entries.getD (sndWord pay).length (0, 1)
                dsimp only [encTbl]; rw [hlu1, hlu2]
                simp only [fstWord_pairWord, sndWord_pairWord, addIntB_eq, (encodeIntB_spec _).2, maxUnaryW_unaryNat]
                refine ⟨(e1.1 + e2.1, max e1.2 e2.2), rfl, Nat.le_trans he1_pos (le_max_left _ _),
                  max_le he1_max he2_max, ?_⟩
                dsimp only
                by_cases h0 : entries.length = 0
                · rw [he1_z0 h0, he2_z0 h0, add_zero]; simp [intBitLen]
                · have h1 := intBitLen_add_le e1.1 e2.1
                  set M := max e1.2 e2.2; have hM : 1 ≤ M := Nat.le_trans he1_pos (le_max_left _ _)
                  have hmx : max (intBitLen e1.1) (intBitLen e2.1) ≤ (entries.length - 1 + 2 + s) * (2 * M - 1) :=
                    max_le (Nat.le_trans he1_bd (Nat.mul_le_mul_left _ (by omega)))
                      (Nat.le_trans he2_bd (Nat.mul_le_mul_left _ (by omega)))
                  have hrew : entries.length + 2 + s = (entries.length - 1 + 2 + s) + 1 := by omega
                  rw [hrew, Nat.add_mul _ 1 (2 * M - 1), Nat.one_mul]; omega
              · simp only [ht2, Bool.false_eq_true, ↓reduceIte]
                by_cases ht3 : (tag == [true, true, true]) = true
                · simp only [ht3, ↓reduceIte]
                  have hlu1 := lookupValW_spec_any entries (fstWord pay)
                  have hlu2 := lookupValW_spec_any entries (sndWord pay)
                  obtain ⟨he1_pos, _, _, he1_bd⟩ := hlu_prop (fstWord pay)
                  obtain ⟨he2_pos, _, _, he2_bd⟩ := hlu_prop (sndWord pay)
                  set e1 := entries.getD (fstWord pay).length (0, 1)
                  set e2 := entries.getD (sndWord pay).length (0, 1)
                  dsimp only [encTbl]; rw [hlu1, hlu2]; simp only [fstWord_pairWord, sndWord_pairWord]
                  have happ : unaryNat e1.2 ++ unaryNat e2.2 = unaryNat (e1.2 + e2.2) := by
                    rw [unaryNat, unaryNat, unaryNat, ← List.replicate_add]
                  rw [happ, leUnaryW_unaryNat]
                  by_cases hsum : e1.2 + e2.2 ≤ d
                  · simp only [hsum, decide_true, ↓reduceIte, mulIntB_eq, (encodeIntB_spec _).2]
                    refine ⟨(e1.1 * e2.1, e1.2 + e2.2), rfl, by omega, le_trans hsum (le_max_left d 1), ?_⟩
                    dsimp only
                    have h1 := intBitLen_mul_le e1.1 e2.1
                    have hb1 : intBitLen e1.1 ≤ (entries.length + 2 + s) * (2 * e1.2 - 1) :=
                      Nat.le_trans he1_bd (Nat.mul_le_mul_right _ (by omega))
                    have hb2 : intBitLen e2.1 ≤ (entries.length + 2 + s) * (2 * e2.2 - 1) :=
                      Nat.le_trans he2_bd (Nat.mul_le_mul_right _ (by omega))
                    have hadd : (entries.length + 2 + s) * (2 * e1.2 - 1) +
                        (entries.length + 2 + s) * (2 * e2.2 - 1) ≤
                        (entries.length + 2 + s) * (2 * (e1.2 + e2.2) - 1) := by
                      rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
                    omega
                  · simp only [hsum, decide_false, Bool.false_eq_true, ↓reduceIte]; exact hzeroF
                · simp only [ht3, Bool.false_eq_true, ↓reduceIte]; exact hzeroF
        obtain ⟨eNew, heNew_eq, heNew_pos, heNew_max, heNew_bd⟩ := hnext
        have hne_rem : rem.isEmpty = false := List.isEmpty_eq_false_iff.mpr hemp
        refine ⟨sndWord rem, entries ++ [eNew], ?_, by simp; omega, ?_⟩
        · dsimp only [step]; rw [fstWord_pairWord, sndWord_pairWord, hne_rem]
          simp only [Bool.false_eq_true, ↓reduceIte, fstWord_pairWord, sndWord_pairWord]
          change pairWord (sndWord rem) (pairWord (true :: unaryNat entries.length)
            (pairWord (evalAlgGateW (unaryNat d) (sndWord u) (unaryNat entries.length)
              (encTbl entries) (fstWord rem)) (encTbl entries))) = _
          rw [heNew_eq]; simp [encTbl, encodePairList, unaryNat, List.replicate_succ]
        · intro k hk; rw [List.length_append, List.length_singleton] at hk
          by_cases hlt : k < entries.length
          · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]; exact hinv k hlt
          · have heq : k = entries.length := by omega
            subst heq
            simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
              Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
            exact ⟨heNew_pos, heNew_max, heNew_bd⟩)
  have hstOut := core_snd_of hloop
  exact (core_fst_of (core_lval (core_fst_of hstOut) (core_snd_of hstOut)
    (core_snd_of (core_fst_of core_fst)))).of_eq fun _ => rfl

/-- Clocked hybrid point constructor `hybridPointW (pairWord (pairWord nU kU) (pairWord aW bW))`. -/
def hybridPointW (inp : BWord) : BWord :=
  let nU := unaryNat (fstWord (fstWord inp)).length
  let kU := unaryNat (sndWord (fstWord inp)).length
  let aW := fstWord (sndWord inp); let bW := sndWord (sndWord inp)
  let res := nU.foldl (fun acc _ =>
    let rem := fstWord acc; let st := sndWord acc
    if rem.isEmpty then acc
    else
      let curJU := fstWord (fstWord st); let aR := fstWord (sndWord (fstWord st))
      let bR := sndWord (sndWord (fstWord st)); let out := sndWord st
      let coord := if leUnaryW (true :: curJU) kU then fstWord bR else fstWord aR
      pairWord rem.tail (pairWord (pairWord (true :: curJU) (pairWord (sndWord aR) (sndWord bR)))
        (pairWord coord out)))
    (pairWord nU (pairWord (pairWord [] (pairWord aW bW)) []))
  pairListRevW (sndWord (sndWord res))

/-- Helper: advancing `encodePairList (L.drop m)` yields `encodePairList (L.drop (m + 1))`. -/
private theorem sndWord_encodePairList_drop (L : List BWord) (m : Nat) :
    sndWord (encodePairList (L.drop m)) = encodePairList (L.drop (m + 1)) := by
  have hdt : ∀ (M : List BWord) (k : Nat), M.drop (k + 1) = (M.drop k).tail := by
    intro M k; induction k generalizing M with
    | zero => cases M <;> rfl
    | succ k ih => cases M with | nil => rfl | cons _ xs => exact ih xs
  cases h : L.drop m with
  | nil => rw [hdt L m, h]; rfl
  | cons a as => rw [hdt L m, h]; simp [encodePairList]

/-- Helper: `fstWord (encodePairList (L.drop m)) = L.getD m []`. -/
private theorem fstWord_encodePairList_drop (L : List BWord) (m : Nat) :
    fstWord (encodePairList (L.drop m)) = L.getD m [] := by
  cases h : L.drop m with
  | nil =>
      have hge : L.length ≤ m := List.drop_eq_nil_iff.mp h
      simp only [encodePairList, List.getD_eq_getElem?_getD, List.getElem?_eq_none hge, Option.getD_none]; rfl
  | cons a as =>
      have hget : L[m]? = some a := by
        let D := L.drop m; have h0 : D[0]? = some a := by simp only [D]; rw [h]; rfl
        simpa [D, List.getElem?_drop] using h0
      simp only [encodePairList, fstWord_pairWord, List.getD_eq_getElem?_getD, hget, Option.getD_some]

/-- Exact semantics of `hybridPointW` on encoded points `(a, b)`. -/
theorem hybridPointW_spec {n : Nat} (k : Nat) (a b : Fin n → Nat) :
    hybridPointW (pairWord (pairWord (unaryNat n) (unaryNat k)) (pairWord (encodePointW a) (encodePointW b))) =
      encodePointW (hybridPoint a b k) := by
  let La := (List.finRange n).map fun j => encodeNatB (a j)
  let Lb := (List.finRange n).map fun j => encodeNatB (b j)
  let kU := unaryNat k
  let step : BWord → Bool → BWord := fun acc _ =>
    let rem := fstWord acc; let st := sndWord acc
    if rem.isEmpty then acc
    else
      let curJU := fstWord (fstWord st); let aR := fstWord (sndWord (fstWord st))
      let bR := sndWord (sndWord (fstWord st)); let out := sndWord st
      let coord := if leUnaryW (true :: curJU) kU then fstWord bR else fstWord aR
      pairWord rem.tail (pairWord (pairWord (true :: curJU) (pairWord (sndWord aR) (sndWord bR)))
        (pairWord coord out))
  have hfold : ∀ (m r : Nat), m + r = n →
      (unaryNat m).foldl step
          (pairWord (unaryNat n)
            (pairWord (pairWord [] (pairWord (encodePairList La) (encodePairList Lb))) [])) =
        pairWord (unaryNat r) (pairWord (pairWord (unaryNat m)
            (pairWord (encodePairList (La.drop m)) (encodePairList (Lb.drop m))))
          (encodePairList
            (((List.finRange n).take m).map (fun j => encodeNatB (hybridPoint a b k j))).reverse)) := by
    intro m; induction m with
    | zero => intro r hr; simp [show r = n by omega, unaryNat, encodePairList]
    | succ m' ih =>
        intro r hr
        have hrep : unaryNat (m' + 1) = unaryNat m' ++ [true] := by simp [unaryNat, List.replicate_succ']
        conv_lhs => rw [hrep, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (r + 1) (by omega)]
        have htail : (unaryNat (r + 1)).tail = unaryNat r := by simp [unaryNat, List.replicate_succ]
        have hne : (unaryNat (r + 1)).isEmpty = false := by simp [unaryNat, List.replicate_succ]
        have hlt : m' < n := by omega
        have ha_at : La.getD m' [] = encodeNatB (a ⟨m', hlt⟩) := by
          simp [La, List.getD_eq_getElem?_getD, hlt]
        have hb_at : Lb.getD m' [] = encodeNatB (b ⟨m', hlt⟩) := by
          simp [Lb, List.getD_eq_getElem?_getD, hlt]
        have hcoord : (if leUnaryW (true :: unaryNat m') kU then fstWord (encodePairList (Lb.drop m'))
            else fstWord (encodePairList (La.drop m'))) = encodeNatB (hybridPoint a b k ⟨m', hlt⟩) := by
          rw [show true :: unaryNat m' = unaryNat (m' + 1) by simp [unaryNat, List.replicate_succ],
            leUnaryW_unaryNat, fstWord_encodePairList_drop, fstWord_encodePairList_drop, ha_at, hb_at]
          unfold hybridPoint
          by_cases hmk : m' < k
          · simp [show m' + 1 ≤ k by omega, hmk]
          · simp [show ¬(m' + 1 ≤ k) by omega, hmk]
        have htake : (List.finRange n).take (m' + 1) = (List.finRange n).take m' ++ [⟨m', hlt⟩] := by
          rw [List.take_succ_eq_append_getElem (by simp [hlt])]; simp
        have hu1 : true :: unaryNat m' = unaryNat (m' + 1) := by simp [unaryNat, List.replicate_succ]
        dsimp only [step]; rw [fstWord_pairWord, sndWord_pairWord, hne]
        simp only [Bool.false_eq_true, ↓reduceIte, fstWord_pairWord, sndWord_pairWord, htail,
          sndWord_encodePairList_drop]
        rw [hcoord, hu1]
        simp only [htake, List.map_append, List.map_singleton,
          List.reverse_append, List.reverse_singleton, List.singleton_append, encodePairList]
  unfold hybridPointW encodePointW; simp only [fstWord_pairWord, sndWord_pairWord, unaryNat_length]
  have h := hfold n 0 (Nat.add_zero _); dsimp only [step, kU, La, Lb] at h
  rw [h, sndWord_pairWord, sndWord_pairWord, List.take_of_length_le (by simp),
    pairListRevW_encodePairList, List.reverse_reverse]

/-- `hybridPointW` is clocked `CorePolyTimeFn`. -/
theorem core_hybridPointW : CorePolyTimeFn hybridPointW := by
  let step : Bool → BWord → BWord → BWord := fun _ acc inp =>
    let rem := fstWord acc; let st := sndWord acc
    if rem.isEmpty then acc
    else
      let kU := unaryNat (sndWord (fstWord inp)).length
      let curJU := fstWord (fstWord st); let aR := fstWord (sndWord (fstWord st))
      let bR := sndWord (sndWord (fstWord st)); let out := sndWord st
      let coord := if leUnaryW (true :: curJU) kU then fstWord bR else fstWord aR
      pairWord rem.tail (pairWord (pairWord (true :: curJU) (pairWord (sndWord aR) (sndWord bR))) (pairWord coord out))
  have hacc : CorePolyTimeFn (fun p => fstWord (sndWord p)) := core_fst_of core_snd
  have hinp : CorePolyTimeFn (fun p => sndWord (sndWord p)) := core_snd_of core_snd
  have hrem := core_fst_of hacc; have hst := core_snd_of hacc
  have hcur := core_fst_of (core_fst_of hst)
  have haR := core_fst_of (core_snd_of (core_fst_of hst)); have hbR := core_snd_of (core_snd_of (core_fst_of hst))
  have hout := core_snd_of hst; have hkU := core_unaryLen_of (core_snd_of (core_fst_of hinp))
  have hcoord := core_iteBool (core_leUnaryW_of (core_consBit_of hcur true) hkU) (core_fst_of hbR) (core_fst_of haR)
  have hstep : CorePolyTimeFn (fun p => step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool (core_isNil_of hrem) hacc (core_pair (core_tailW_of hrem)
      (core_pair (core_pair (core_consBit_of hcur true) (core_pair (core_snd_of haR) (core_snd_of hbR)))
        (core_pair hcoord hout)))).of_eq fun _ => rfl
  have hnU := core_unaryLen_of (core_fst_of core_fst)
  have hloop := core_loopBits_bounded hnU
    (core_pair hnU (core_pair (core_pair (core_const [])
      (core_pair (core_fst_of core_snd) (core_snd_of core_snd))) (core_const [])))
    hstep (fun u acc => ∃ rem cur aR bR out,
      acc = pairWord rem (pairWord (pairWord cur (pairWord aR bR)) out) ∧
      rem.length + cur.length = (fstWord (fstWord u)).length ∧
      aR.length ≤ u.length ∧ bR.length ≤ u.length ∧
      out.length ≤ cur.length * (2 * u.length + 1)) 32 2
    (fun u => ⟨unaryNat (fstWord (fstWord u)).length, [],
      fstWord (sndWord u), sndWord (sndWord u), [], rfl,
      by simp, Nat.le_trans (fstWord_length_le _) (sndWord_length_le u),
      Nat.le_trans (sndWord_length_le _) (sndWord_length_le u), Nat.zero_le _⟩)
    (fun u _ acc ⟨rem, cur, aR, bR, out, hacc, hl, haL, hbL, hoL⟩ => by
      subst hacc
      have hnL : (fstWord (fstWord u)).length ≤ u.length :=
        Nat.le_trans (fstWord_length_le _) (fstWord_length_le u)
      have hsq : u.length + 1 ≤ (u.length + 1) ^ 2 := by
        rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      have hmo := Nat.mul_le_mul_right (2 * u.length + 1) (by omega : cur.length ≤ u.length + 1)
      have hsq2 : (u.length + 1) * (2 * u.length + 1) ≤ 3 * (u.length + 1) ^ 2 := by
        rw [show 3 * (u.length + 1) ^ 2 = (u.length + 1) * (3 * (u.length + 1)) by ring]
        exact Nat.mul_le_mul_left _ (by omega)
      refine ⟨by simp only [pairWord_length]; omega, ?_⟩
      cases rem with
      | nil => exact ⟨[], cur, aR, bR, out, by simp [step], hl, haL, hbL, hoL⟩
      | cons _ rs =>
          set cW := if leUnaryW (true :: cur) (unaryNat (sndWord (fstWord u)).length)
            then fstWord bR else fstWord aR
          have hcL : cW.length ≤ u.length := by
            dsimp only [cW]; split_ifs
            · exact Nat.le_trans (fstWord_length_le _) hbL
            · exact Nat.le_trans (fstWord_length_le _) haL
          refine ⟨rs, true :: cur, sndWord aR, sndWord bR, pairWord cW out, ?_,
            by simp only [List.length_cons] at hl ⊢; omega,
            Nat.le_trans (sndWord_length_le _) haL,
            Nat.le_trans (sndWord_length_le _) hbL, ?_⟩
          · simp only [step, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
              Bool.false_eq_true, ↓reduceIte, List.tail_cons, cW]
          · rw [pairWord_length, List.length_cons, Nat.add_mul, Nat.one_mul]; omega)
  exact (core_pairListRevW_of (core_snd_of (core_snd_of hloop))).of_eq fun _ => rfl

/-- Clocked coordinate dropper `dropCoordW (pairWord (pairWord nU kU) bW)`. -/
def dropCoordW (inp : BWord) : BWord :=
  let nU := unaryNat (fstWord (fstWord inp)).length
  let kU := unaryNat (sndWord (fstWord inp)).length
  let bW := sndWord inp
  let res := nU.foldl (fun acc _ =>
    let rem := fstWord acc; let st := sndWord acc
    if rem.isEmpty then acc
    else
      let curJU := fstWord (fstWord st); let bR := sndWord (fstWord st); let out := sndWord st
      let nextOut := if curJU == kU then out else pairWord (fstWord bR) out
      pairWord rem.tail (pairWord (pairWord (true :: curJU) (sndWord bR)) nextOut))
    (pairWord nU (pairWord (pairWord [] bW) []))
  pairListRevW (sndWord (sndWord res))

/-- Exact semantics of `dropCoordW` on `encodePointW b` when `k < n`. -/
theorem dropCoordW_spec {n : Nat} (k : Nat) (hk : k < n) (b : Fin n → Nat) :
    dropCoordW (pairWord (pairWord (unaryNat n) (unaryNat k)) (encodePointW b)) =
      encodePointW (dropCoord b k) := by
  let Lb := (List.finRange n).map fun j => encodeNatB (b j)
  let kU := unaryNat k
  let step : BWord → Bool → BWord := fun acc _ =>
    let rem := fstWord acc; let st := sndWord acc
    if rem.isEmpty then acc
    else
      let curJU := fstWord (fstWord st); let bR := sndWord (fstWord st); let out := sndWord st
      let nextOut := if curJU == kU then out else pairWord (fstWord bR) out
      pairWord rem.tail (pairWord (pairWord (true :: curJU) (sndWord bR)) nextOut)
  let pref : Nat → List BWord := fun m =>
    (((List.finRange n).take m).filter (fun j => j.val ≠ k)).map fun j => encodeNatB (b j)
  have hfold : ∀ (m r : Nat), m + r = n →
      (unaryNat m).foldl step (pairWord (unaryNat n) (pairWord (pairWord [] (encodePairList Lb)) [])) =
        pairWord (unaryNat r) (pairWord (pairWord (unaryNat m) (encodePairList (Lb.drop m)))
          (encodePairList (pref m).reverse)) := by
    intro m; induction m with
    | zero => intro r hr; simp [show r = n by omega, unaryNat, encodePairList, pref]
    | succ m' ih =>
        intro r hr
        have hrep : unaryNat (m' + 1) = unaryNat m' ++ [true] := by simp [unaryNat, List.replicate_succ']
        conv_lhs => rw [hrep, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (r + 1) (by omega)]
        have htail : (unaryNat (r + 1)).tail = unaryNat r := by simp [unaryNat, List.replicate_succ]
        have hne : (unaryNat (r + 1)).isEmpty = false := by simp [unaryNat, List.replicate_succ]
        have hlt : m' < n := by omega
        have hb_at : fstWord (encodePairList (Lb.drop m')) = encodeNatB (b ⟨m', hlt⟩) := by
          rw [fstWord_encodePairList_drop]; simp [Lb, List.getD_eq_getElem?_getD, hlt]
        have htake : (List.finRange n).take (m' + 1) = (List.finRange n).take m' ++ [⟨m', hlt⟩] := by
          rw [List.take_succ_eq_append_getElem (by simp [hlt])]; simp
        dsimp only [step]; rw [fstWord_pairWord, sndWord_pairWord, hne]
        simp only [Bool.false_eq_true, ↓reduceIte, fstWord_pairWord, sndWord_pairWord, htail,
          sndWord_encodePairList_drop, hb_at]
        have hu1 : true :: unaryNat m' = unaryNat (m' + 1) := by simp [unaryNat, List.replicate_succ]
        rw [hu1]
        by_cases hmk : m' = k
        · have hbeq : (unaryNat m' == kU) = true := by simp [kU, hmk]
          have hpref : pref (m' + 1) = pref m' := by
            subst hmk; simp [pref, htake, List.filter_append]
          simp [hbeq, hpref]
        · have hbeq : (unaryNat m' == kU) = false := by
            simp only [beq_eq_false_iff_ne, kU]; intro hu
            exact hmk (by simpa [unaryNat_length] using congrArg List.length hu)
          have hpref : pref (m' + 1) = pref m' ++ [encodeNatB (b ⟨m', hlt⟩)] := by
            simp [pref, htake, List.filter_append, hmk]
          simp [hbeq, hpref, encodePairList]
  have hmap_val : (List.finRange n).map Fin.val = List.range n := by
    apply List.ext_getElem <;> simp
  have hlen_range : ∀ t, ((List.range t).filter fun x => decide (x ≠ k)).length =
      if k < t then t - 1 else t := by
    intro t; induction t with
    | zero => simp
    | succ t' iht =>
        rw [List.range_succ, List.filter_append, List.length_append, iht]
        by_cases h1 : t' = k
        · subst h1; simp
        · by_cases h2 : k < t'
          · simp [h1, h2, show k < t' + 1 by omega]; omega
          · simp [h1, h2, show ¬(k < t' + 1) by omega]
  have hfin_map : ((List.finRange n).filter fun j => decide (j.val ≠ k)).map Fin.val =
      (List.range n).filter fun x => decide (x ≠ k) := by
    rw [← hmap_val, List.filter_map]; rfl
  have hlen_f : ((List.finRange n).filter fun j => decide (j.val ≠ k)).length = n - 1 := by
    have h1 := congrArg List.length hfin_map
    rw [List.length_map, hlen_range n] at h1
    simpa [hk] using h1
  have htake_all : (List.finRange n).take n = List.finRange n :=
    List.take_of_length_le (by simp)
  have hpref_n : pref n = (List.finRange (n - 1)).map fun j => encodeNatB (dropCoord b k j) := by
    apply List.ext_getElem
    · simp only [pref, htake_all, List.length_map, List.length_finRange, hlen_f]
    · intro i hi1 hi2
      have hilt : i < n - 1 := by simpa using hi2
      let F := (List.finRange n).filter fun j => decide (j.val ≠ k)
      have hiF : i < F.length := by rw [hlen_f]; exact hilt
      have hidx : (F[i]'hiF).val = if i < k then i else i + 1 := by
        have haux : ∀ m (j : Nat), j < ((List.range m).filter fun x => decide (x ≠ k)).length →
            getElem? ((List.range m).filter fun x => decide (x ≠ k)) j =
              some (if j < k then j else j + 1) := by
          intro m; induction m with
          | zero => intro j hj; simp at hj
          | succ m' ih =>
              intro j hj
              have hrw : (List.range (m' + 1)).filter (fun x => decide (x ≠ k)) =
                  (List.range m').filter (fun x => decide (x ≠ k)) ++
                    [m'].filter (fun x => decide (x ≠ k)) := by
                rw [List.range_succ, List.filter_append]
              rw [hrw] at hj ⊢
              by_cases hmk : m' = k
              · have hnil : [m'].filter (fun x => decide (x ≠ k)) = [] := by simp [hmk]
                rw [hnil, List.append_nil] at hj ⊢
                exact ih j hj
              · have hfilt : [m'].filter (fun x => decide (x ≠ k)) = [m'] := by simp [hmk]
                rw [hfilt] at hj ⊢
                by_cases hlt' : j < ((List.range m').filter fun x => decide (x ≠ k)).length
                · rw [List.getElem?_append_left hlt']; exact ih j hlt'
                · have heq_j : j = ((List.range m').filter fun x => decide (x ≠ k)).length := by
                    simp only [List.length_append, List.length_singleton] at hj; omega
                  rw [List.getElem?_append_right (by omega)]
                  conv_lhs => rw [heq_j, Nat.sub_self]
                  simp only [List.getElem?_cons_zero]
                  rw [hlen_range m'] at heq_j
                  congr 1; split_ifs at heq_j ⊢ <;> omega
        have hget_m := congrArg (fun L => L[i]?) hfin_map
        have hlt_r : i < ((List.range n).filter fun x => decide (x ≠ k)).length := by
          rw [← hfin_map, List.length_map]; exact hiF
        rw [List.getElem?_eq_getElem (by rw [List.length_map]; exact hiF),
          List.getElem_map, haux n i hlt_r] at hget_m
        exact Option.some.inj hget_m
      simp only [pref, htake_all, List.getElem_map, List.getElem_finRange,
        Fin.cast_mk, dropCoord]
      congr 1; split_ifs with h1 <;> (congr 1; apply Fin.ext; simpa [F, h1] using hidx)
  unfold dropCoordW encodePointW; simp only [fstWord_pairWord, sndWord_pairWord, unaryNat_length]
  have h := hfold n 0 (Nat.add_zero _); dsimp only [step, kU, Lb] at h
  rw [h, sndWord_pairWord, sndWord_pairWord, pairListRevW_encodePairList, List.reverse_reverse, hpref_n]

/-- `dropCoordW` is clocked `CorePolyTimeFn`. -/
theorem core_dropCoordW : CorePolyTimeFn dropCoordW := by
  let step : Bool → BWord → BWord → BWord := fun _ acc inp =>
    let rem := fstWord acc; let st := sndWord acc
    if rem.isEmpty then acc
    else
      let kU := unaryNat (sndWord (fstWord inp)).length
      let curJU := fstWord (fstWord st); let bR := sndWord (fstWord st); let out := sndWord st
      let nextOut := if curJU == kU then out else pairWord (fstWord bR) out
      pairWord rem.tail (pairWord (pairWord (true :: curJU) (sndWord bR)) nextOut)
  have hacc : CorePolyTimeFn (fun p => fstWord (sndWord p)) := core_fst_of core_snd
  have hinp : CorePolyTimeFn (fun p => sndWord (sndWord p)) := core_snd_of core_snd
  have hrem := core_fst_of hacc; have hst := core_snd_of hacc
  have hcur := core_fst_of (core_fst_of hst); have hbR := core_snd_of (core_fst_of hst); have hout := core_snd_of hst
  have hkU := core_unaryLen_of (core_snd_of (core_fst_of hinp))
  have hnext := core_iteBool (core_eq hcur hkU) hout (core_pair (core_fst_of hbR) hout)
  have hstep : CorePolyTimeFn (fun p => step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool (core_isNil_of hrem) hacc (core_pair (core_tailW_of hrem)
      (core_pair (core_pair (core_consBit_of hcur true) (core_snd_of hbR)) hnext))).of_eq fun _ => rfl
  have hnU := core_unaryLen_of (core_fst_of core_fst)
  have hloop := core_loopBits_bounded hnU
    (core_pair hnU (core_pair (core_pair (core_const []) core_snd) (core_const [])))
    hstep (fun u acc => ∃ rem cur bR out, acc = pairWord rem (pairWord (pairWord cur bR) out) ∧
      rem.length + cur.length = (fstWord (fstWord u)).length ∧ bR.length ≤ u.length ∧
      out.length ≤ cur.length * (2 * u.length + 1)) 20 2
    (fun u => ⟨unaryNat (fstWord (fstWord u)).length, [], sndWord u, [], rfl,
      by simp, sndWord_length_le u, Nat.zero_le _⟩)
    (fun u _ acc ⟨rem, cur, bR, out, hacc, hl, hbL, hoL⟩ => by
      subst hacc
      have hnL : (fstWord (fstWord u)).length ≤ u.length := Nat.le_trans (fstWord_length_le _) (fstWord_length_le u)
      have hsq : u.length + 1 ≤ (u.length + 1) ^ 2 := by
        rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      have hmo := Nat.mul_le_mul_right (2 * u.length + 1) (by omega : cur.length ≤ u.length + 1)
      have hsq2 : (u.length + 1) * (2 * u.length + 1) ≤ 3 * (u.length + 1) ^ 2 := by
        rw [show 3 * (u.length + 1) ^ 2 = (u.length + 1) * (3 * (u.length + 1)) by ring]
        exact Nat.mul_le_mul_left _ (by omega)
      refine ⟨by simp only [pairWord_length]; omega, ?_⟩
      cases rem with
      | nil => exact ⟨[], cur, bR, out, by simp [step], hl, hbL, hoL⟩
      | cons _ rs =>
          set no := if cur == unaryNat (sndWord (fstWord u)).length then out else pairWord (fstWord bR) out
          have hnoL : no.length ≤ (cur.length + 1) * (2 * u.length + 1) := by
            dsimp only [no]; split_ifs
            · rw [Nat.add_mul, Nat.one_mul]; omega
            · rw [pairWord_length, Nat.add_mul, Nat.one_mul]; have := fstWord_length_le bR; omega
          exact ⟨rs, true :: cur, sndWord bR, no, by simp [step, no],
            by simp only [List.length_cons] at hl ⊢; omega, Nat.le_trans (sndWord_length_le _) hbL,
            by simpa [List.length_cons] using hnoL⟩)
  exact (core_pairListRevW_of (core_snd_of (core_snd_of hloop))).of_eq fun _ => rfl

/-- Clocked coordinate inserter `insertCoordW (pairWord (pairWord nU kU) (pairWord cW vW))`. -/
def insertCoordW (inp : BWord) : BWord :=
  let nU := unaryNat (fstWord (fstWord inp)).length
  let kU := unaryNat (sndWord (fstWord inp)).length
  let cW := fstWord (sndWord inp); let vW := sndWord (sndWord inp)
  let res := nU.foldl (fun acc _ =>
    let rem := fstWord acc; let st := sndWord acc
    if rem.isEmpty then acc
    else
      let curJU := fstWord (fstWord st); let cR := sndWord (fstWord st); let out := sndWord st
      let isK := curJU == kU
      let nextCR := if isK then cR else sndWord cR
      let nextOut := pairWord (if isK then vW else fstWord cR) out
      pairWord rem.tail (pairWord (pairWord (true :: curJU) nextCR) nextOut))
    (pairWord nU (pairWord (pairWord [] cW) []))
  pairListRevW (sndWord (sndWord res))

/-- Exact semantics of `insertCoordW` on `(encodePointW c, encodeNatB v)` when `k < n`. -/
theorem insertCoordW_spec {n : Nat} (k : Nat) (hk : k < n) (c : Fin (n - 1) → Nat) (v : Nat) :
    insertCoordW (pairWord (pairWord (unaryNat n) (unaryNat k)) (pairWord (encodePointW c) (encodeNatB v))) =
      encodePointW (insertCoord c k v) := by
  let Lc := (List.finRange (n - 1)).map fun j => encodeNatB (c j)
  let kU := unaryNat k; let vW := encodeNatB v
  let step : BWord → Bool → BWord := fun acc _ =>
    let rem := fstWord acc; let st := sndWord acc
    if rem.isEmpty then acc
    else
      let curJU := fstWord (fstWord st); let cR := sndWord (fstWord st); let out := sndWord st
      let isK := curJU == kU
      pairWord rem.tail (pairWord (pairWord (true :: curJU) (if isK then cR else sndWord cR))
        (pairWord (if isK then vW else fstWord cR) out))
  have hfold : ∀ (m r : Nat), m + r = n →
      (unaryNat m).foldl step (pairWord (unaryNat n) (pairWord (pairWord [] (encodePairList Lc)) [])) =
        pairWord (unaryNat r) (pairWord (pairWord (unaryNat m) (encodePairList (Lc.drop (if m ≤ k then m else m - 1))))
          (encodePairList (((List.finRange n).take m).map (fun j => encodeNatB (insertCoord c k v j))).reverse)) := by
    intro m; induction m with
    | zero => intro r hr; simp [show r = n by omega, unaryNat, encodePairList]
    | succ m' ih =>
        intro r hr
        have hrep : unaryNat (m' + 1) = unaryNat m' ++ [true] := by simp [unaryNat, List.replicate_succ']
        conv_lhs => rw [hrep, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (r + 1) (by omega)]
        have htail : (unaryNat (r + 1)).tail = unaryNat r := by simp [unaryNat, List.replicate_succ]
        have hne : (unaryNat (r + 1)).isEmpty = false := by simp [unaryNat, List.replicate_succ]
        have hlt : m' < n := by omega
        have htake : (List.finRange n).take (m' + 1) = (List.finRange n).take m' ++ [⟨m', hlt⟩] := by
          rw [List.take_succ_eq_append_getElem (by simp [hlt])]; simp
        have hu1 : true :: unaryNat m' = unaryNat (m' + 1) := by simp [unaryNat, List.replicate_succ]
        dsimp only [step]; rw [fstWord_pairWord, sndWord_pairWord, hne]
        simp only [Bool.false_eq_true, ↓reduceIte, fstWord_pairWord, sndWord_pairWord, htail, hu1,
          htake, List.map_append, List.map_singleton, List.reverse_append, List.reverse_singleton,
          List.singleton_append, encodePairList]
        by_cases hmk : m' = k
        · subst hmk
          have hbeq : (unaryNat m' == kU) = true := by simp [kU]
          have hins : insertCoord c m' v ⟨m', hlt⟩ = v := by simp [insertCoord]
          have hle2 : ¬(m' + 1 ≤ m') := by omega
          have hsub : m' + 1 - 1 = m' := by omega
          simp [hbeq, hins, vW, hle2, hsub]
        · have hbeq : (unaryNat m' == kU) = false := by
            simp only [beq_eq_false_iff_ne, kU]; intro hu
            exact hmk (by simpa [unaryNat_length] using congrArg List.length hu)
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
          by_cases hlt_k : m' < k
          · have h1 : m' ≤ k := by omega
            have h2 : m' + 1 ≤ k := by omega
            have hlt' : m' < n - 1 := by omega
            have hins : insertCoord c k v ⟨m', hlt⟩ = c ⟨m', hlt'⟩ := by
              simp [insertCoord, hlt_k, hlt']
            have hget : Lc.getD m' [] = encodeNatB (c ⟨m', hlt'⟩) := by
              simp [Lc, List.getD_eq_getElem?_getD, hlt']
            simp only [h1, h2, ↓reduceIte, fstWord_encodePairList_drop, sndWord_encodePairList_drop,
              hins, hget]
          · have h1 : ¬(m' ≤ k) := by omega
            have h2 : ¬(m' + 1 ≤ k) := by omega
            have h3 : m' - 1 + 1 = m' := by omega
            have h4 : m' + 1 - 1 = m' := by omega
            have hlt' : m' - 1 < n - 1 := by omega
            have hins : insertCoord c k v ⟨m', hlt⟩ = c ⟨m' - 1, hlt'⟩ := by
              simp [insertCoord, hlt_k, hmk]
            have hget : Lc.getD (m' - 1) [] = encodeNatB (c ⟨m' - 1, hlt'⟩) := by
              simp [Lc, List.getD_eq_getElem?_getD, hlt']
            simp only [h1, h2, ↓reduceIte, fstWord_encodePairList_drop, sndWord_encodePairList_drop,
              h3, h4, hins, hget]
  unfold insertCoordW encodePointW; simp only [fstWord_pairWord, sndWord_pairWord, unaryNat_length]
  have h := hfold n 0 (Nat.add_zero _); dsimp only [step, kU, vW, Lc] at h
  rw [h, sndWord_pairWord, sndWord_pairWord, List.take_of_length_le (by simp),
    pairListRevW_encodePairList, List.reverse_reverse]

/-- `insertCoordW` is clocked `CorePolyTimeFn`. -/
theorem core_insertCoordW : CorePolyTimeFn insertCoordW := by
  let step : Bool → BWord → BWord → BWord := fun _ acc inp =>
    let rem := fstWord acc; let st := sndWord acc
    if rem.isEmpty then acc
    else
      let kU := unaryNat (sndWord (fstWord inp)).length; let vW := sndWord (sndWord inp)
      let curJU := fstWord (fstWord st); let cR := sndWord (fstWord st); let out := sndWord st
      let isK := curJU == kU
      pairWord rem.tail (pairWord (pairWord (true :: curJU) (if isK then cR else sndWord cR))
        (pairWord (if isK then vW else fstWord cR) out))
  have hacc : CorePolyTimeFn (fun p => fstWord (sndWord p)) := core_fst_of core_snd
  have hinp : CorePolyTimeFn (fun p => sndWord (sndWord p)) := core_snd_of core_snd
  have hrem := core_fst_of hacc; have hst := core_snd_of hacc
  have hcur := core_fst_of (core_fst_of hst); have hcR := core_snd_of (core_fst_of hst); have hout := core_snd_of hst
  have hkU := core_unaryLen_of (core_snd_of (core_fst_of hinp)); have hvW := core_snd_of (core_snd_of hinp)
  have hisK := core_eq hcur hkU
  have hstep : CorePolyTimeFn (fun p => step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool (core_isNil_of hrem) hacc (core_pair (core_tailW_of hrem)
      (core_pair (core_pair (core_consBit_of hcur true) (core_iteBool hisK hcR (core_snd_of hcR)))
        (core_pair (core_iteBool hisK hvW (core_fst_of hcR)) hout)))).of_eq fun _ => rfl
  have hnU := core_unaryLen_of (core_fst_of core_fst)
  have hloop := core_loopBits_bounded hnU
    (core_pair hnU (core_pair (core_pair (core_const []) (core_fst_of core_snd)) (core_const []))) hstep
    (fun u acc => ∃ rem cur cR out, acc = pairWord rem (pairWord (pairWord cur cR) out) ∧
      rem.length + cur.length = (fstWord (fstWord u)).length ∧ cR.length ≤ u.length ∧
      out.length ≤ cur.length * (2 * u.length + 1)) 20 2
    (fun u => ⟨unaryNat (fstWord (fstWord u)).length, [], fstWord (sndWord u), [], rfl, by simp,
      Nat.le_trans (fstWord_length_le _) (sndWord_length_le u), Nat.zero_le _⟩)
    (fun u _ acc ⟨rem, cur, cR, out, hacc, hl, hcL, hoL⟩ => by
      subst hacc
      have hnL : (fstWord (fstWord u)).length ≤ u.length := Nat.le_trans (fstWord_length_le _) (fstWord_length_le u)
      have hsq : u.length + 1 ≤ (u.length + 1) ^ 2 := by
        rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      have hmo := Nat.mul_le_mul_right (2 * u.length + 1) (by omega : cur.length ≤ u.length + 1)
      have hsq2 : (u.length + 1) * (2 * u.length + 1) ≤ 3 * (u.length + 1) ^ 2 := by
        rw [show 3 * (u.length + 1) ^ 2 = (u.length + 1) * (3 * (u.length + 1)) by ring]
        exact Nat.mul_le_mul_left _ (by omega)
      refine ⟨by simp only [pairWord_length]; omega, ?_⟩
      cases rem with
      | nil => exact ⟨[], cur, cR, out, by simp [step], hl, hcL, hoL⟩
      | cons _ rs =>
          set isK := cur == unaryNat (sndWord (fstWord u)).length
          set cR' := if isK then cR else sndWord cR
          set xW := if isK then sndWord (sndWord u) else fstWord cR
          have hcR' : cR'.length ≤ u.length := by
            dsimp only [cR']; split_ifs; exact hcL; exact Nat.le_trans (sndWord_length_le _) hcL
          have hxW : xW.length ≤ u.length := by
            dsimp only [xW]; split_ifs
            · exact Nat.le_trans (sndWord_length_le _) (sndWord_length_le u)
            · exact Nat.le_trans (fstWord_length_le _) hcL
          refine ⟨rs, true :: cur, cR', pairWord xW out, by simp [step, isK, cR', xW],
            by simp only [List.length_cons] at hl ⊢; omega, hcR', ?_⟩
          rw [pairWord_length, List.length_cons, Nat.add_mul, Nat.one_mul]; omega)
  exact (core_pairListRevW_of (core_snd_of (core_snd_of hloop))).of_eq fun _ => rfl

/-- One gate mapping step for `sliceCircuitW`: replaces `.var j` by `.var 0` if `j = k`, or by
`.const (hpt j)` otherwise, leaving `.const`, `.add`, and `.mul` gates unchanged. -/
def sliceGateW (kU hptW gW : BWord) : BWord :=
  if fstWord gW == [true] then
    let jU := unaryNat (sndWord gW).length
    if jU == kU then pairWord [true] []
    else pairWord [] (mkIntB false (pairListNthW hptW jU))
  else gW

/-- Clocked univariate restriction compiler `sliceCircuitW (pairWord (pairWord circW kU) hptW)`. -/
def sliceCircuitW (inp : BWord) : BWord :=
  let circW := fstWord (fstWord inp)
  let kU := unaryNat (sndWord (fstWord inp)).length
  let hptW := sndWord inp
  let gatesW := fstWord circW; let outU := sndWord circW
  let res := gatesW.foldl (fun acc _ =>
    let rem := fstWord acc; let out := sndWord acc
    if rem.isEmpty then acc
    else pairWord (sndWord rem) (pairWord (sliceGateW kU hptW (fstWord rem)) out))
    (pairWord gatesW [])
  pairWord (pairListRevW (sndWord res)) outU

/-- Exact semantics of `sliceCircuitW` on `encodeAlgCircuitNW C` and `encodePointW (hybridPoint a b k)`. -/
theorem sliceCircuitW_spec {n : Nat} (C : AlgCircuit ℤ n) (a b : Fin n → Nat) (k : Fin n) :
    sliceCircuitW (pairWord (pairWord (encodeAlgCircuitNW C) (unaryNat k.val))
        (encodePointW (hybridPoint a b k.val))) =
      encodeAlgCircuit1W (sliceCircuit C a b k) := by
  let kU := unaryNat k.val; let hptW := encodePointW (hybridPoint a b k.val)
  have hgate : ∀ g : AlgGate ℤ n,
      sliceGateW kU hptW (encodeAlgGateNW g) = encodeAlgGate1W (sliceGate a b k g) := by
    intro g; cases g with
    | const c => rfl
    | var j =>
        unfold sliceGateW encodeAlgGateNW sliceGate
        simp only [fstWord_pairWord, sndWord_pairWord, beq_self_eq_true, ↓reduceIte, unaryNat_length]
        by_cases hjk : j = k
        · subst hjk; simp [kU, encodeAlgGate1W]
        · have hne : j.val ≠ k.val := fun h => hjk (Fin.ext h)
          have hbeq : (unaryNat j.val == kU) = false := by
            simp only [beq_eq_false_iff_ne, kU]; intro hu
            exact hne (by simpa [unaryNat_length] using congrArg List.length hu)
          have hmk : mkIntB false (encodeNatB (hybridPoint a b k.val j)) =
              encodeIntB (hybridPoint a b k.val j : ℤ) := by
            have hm := mkIntB_spec false (encodeNatB (hybridPoint a b k.val j))
            rw [decodeNatB_encodeNatB] at hm; simpa using hm
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte, hjk, hptW, pairListNthW_encodePointW, hmk, encodeAlgGate1W]
    | add u v => rfl
    | mul u v => rfl
  let step : BWord → Bool → BWord := fun acc _ =>
    let rem := fstWord acc; let out := sndWord acc
    if rem.isEmpty then acc else pairWord (sndWord rem) (pairWord (sliceGateW kU hptW (fstWord rem)) out)
  have hfold : ∀ (m : BWord) (gs : List (AlgGate ℤ n)) (accL : List BWord),
      gs.length ≤ m.length →
      m.foldl step (pairWord (encodePairList (gs.map encodeAlgGateNW)) (encodePairList accL)) =
        pairWord [] (encodePairList ((gs.map fun g => encodeAlgGate1W (sliceGate a b k g)).reverse ++ accL)) := by
    intro m; induction m with
    | nil =>
        intro gs accL hle
        cases gs with
        | nil => simp [encodePairList]
        | cons _ _ => simp at hle
    | cons b' bs ih =>
        intro gs accL hle; rw [List.foldl_cons]
        cases gs with
        | nil =>
            have hst : step (pairWord (encodePairList []) (encodePairList accL)) b' =
                pairWord (encodePairList []) (encodePairList accL) := by simp [step, encodePairList]
            simp only [List.map_nil]; rw [hst]
            simpa [encodePairList] using ih [] accL (Nat.zero_le _)
        | cons g gs =>
            have hne : pairWord (encodeAlgGateNW g) (encodePairList (gs.map encodeAlgGateNW)) ≠ [] := by
              intro h0; have := congrArg List.length h0; simp [pairWord_length] at this
            have hst : step (pairWord (encodePairList ((g :: gs).map encodeAlgGateNW)) (encodePairList accL)) b' =
                pairWord (encodePairList (gs.map encodeAlgGateNW))
                  (encodePairList (encodeAlgGate1W (sliceGate a b k g) :: accL)) := by
              simp [step, encodePairList, hne, hgate g]
            rw [hst, ih gs _ (by simp at hle; omega)]
            simp [List.reverse_cons, List.append_assoc]
  have hlen_gs : C.gates.length ≤ (encodePairList (C.gates.map encodeAlgGateNW)).length := by
    simpa [List.length_map] using
      CuttingPlanesWordArith.list_length_le_encodePairList (C.gates.map encodeAlgGateNW)
  unfold sliceCircuitW encodeAlgCircuitNW encodeAlgCircuit1W sliceCircuit
  simp only [fstWord_pairWord, sndWord_pairWord, unaryNat_length]
  have h := hfold (encodePairList (C.gates.map encodeAlgGateNW)) C.gates [] hlen_gs
  dsimp only [step, kU, hptW] at h
  rw [show encodePairList [] = [] from rfl] at h
  rw [h, sndWord_pairWord, List.append_nil, pairListRevW_encodePairList, List.reverse_reverse, List.map_map]
  rfl

/-- `sliceCircuitW` is clocked `CorePolyTimeFn`. -/
theorem core_sliceCircuitW : CorePolyTimeFn sliceCircuitW := by
  let step : Bool → BWord → BWord → BWord := fun _ acc inp =>
    let rem := fstWord acc; let out := sndWord acc
    if rem.isEmpty then acc
    else pairWord (sndWord rem) (pairWord (sliceGateW (unaryNat (sndWord (fstWord inp)).length)
      (sndWord inp) (fstWord rem)) out)
  have hacc : CorePolyTimeFn (fun p => fstWord (sndWord p)) := core_fst_of core_snd
  have hinp : CorePolyTimeFn (fun p => sndWord (sndWord p)) := core_snd_of core_snd
  have hrem := core_fst_of hacc; have hout := core_snd_of hacc; have hgW := core_fst_of hrem
  have hkU := core_unaryLen_of (core_snd_of (core_fst_of hinp)); have hptW := core_snd_of hinp
  have hjU := core_unaryLen_of (core_snd_of hgW)
  have hsg := core_iteBool (core_eq (core_fst_of hgW) (core_const [true]))
    (core_iteBool (core_eq hjU hkU) (core_const (pairWord [true] []))
      (core_pair (core_const []) (core_mkIntB_of (core_const [false]) (core_pairListNthW_of hptW hjU)))) hgW
  have hstep : CorePolyTimeFn (fun p => step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool (core_isNil_of hrem) hacc (core_pair (core_snd_of hrem) (core_pair hsg hout))).of_eq fun _ => rfl
  have hgates := core_fst_of (core_fst_of core_fst)
  have hloop := core_loopBits_bounded hgates (core_pair hgates (core_const [])) hstep
    (fun u acc => ∃ rem out, acc = pairWord rem out ∧ rem.length ≤ u.length ∧
      out.length ≤ (u.length - rem.length) * (2 * u.length + 12)) 16 2
    (fun u => ⟨fstWord (fstWord (fstWord u)), [], rfl,
      Nat.le_trans (fstWord_length_le _) (Nat.le_trans (fstWord_length_le _) (fstWord_length_le u)), Nat.zero_le _⟩)
    (fun u _ acc ⟨rem, out, hacc, hrL, hoL⟩ => by
      subst hacc
      have hsq : u.length + 1 ≤ (u.length + 1) ^ 2 := by
        rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      have hmo := Nat.mul_le_mul_right (2 * u.length + 12) (by omega : u.length - rem.length ≤ u.length + 1)
      have hsq2 : (u.length + 1) * (2 * u.length + 12) ≤ 12 * (u.length + 1) ^ 2 := by
        rw [show 12 * (u.length + 1) ^ 2 = (u.length + 1) * (12 * (u.length + 1)) by ring]
        exact Nat.mul_le_mul_left _ (by omega)
      refine ⟨by rw [pairWord_length]; omega, ?_⟩
      by_cases hemp : rem = []
      · subst hemp; exact ⟨[], out, by simp [step], hrL, hoL⟩
      · have hparts := pairWord_parts_length_le hemp
        set sg := sliceGateW (unaryNat (sndWord (fstWord u)).length) (sndWord u) (fstWord rem)
        have hsgL : sg.length ≤ u.length + 5 := by
          dsimp only [sg]; unfold sliceGateW
          by_cases htag : (fstWord (fstWord rem) == [true]) = true
          · simp only [htag, ↓reduceIte]
            by_cases hjk : (unaryNat (sndWord (fstWord rem)).length ==
                unaryNat (sndWord (fstWord u)).length) = true
            · simp only [hjk, ↓reduceIte, pairWord_length, List.length_singleton, List.length_nil]; omega
            · simp only [hjk, Bool.false_eq_true, ↓reduceIte]
              set w := pairListNthW (sndWord u) (unaryNat (sndWord (fstWord rem)).length)
              have hmk : (mkIntB false w).length ≤ (sndWord u).length + 3 := by
                rw [show mkIntB false w = encodeIntB (decodeNatB w : ℤ) by simpa using mkIntB_spec false w,
                  encodeIntB_length_eq_bitLen]
                have hbl : intBitLen (decodeNatB w : ℤ) ≤ (sndWord u).length := by
                  rw [intBitLen_le_iff_natAbs_lt_two_pow, Int.natAbs_natCast]
                  exact Nat.lt_of_lt_of_le (decodeNatB_lt_two_pow_len w)
                    (Nat.pow_le_pow_right (by decide) (pairListNthW_length_le _ _))
                omega
              have hsL := sndWord_length_le u
              rw [pairWord_length, List.length_nil]; omega
          · simp only [htag, Bool.false_eq_true, ↓reduceIte]
            have := fstWord_length_le rem; omega
        refine ⟨sndWord rem, pairWord sg out, ?_, by omega, ?_⟩
        · dsimp only [step, sg]; simp [hemp]
        · rw [pairWord_length]
          have hdiff : (u.length - (sndWord rem).length) * (2 * u.length + 12) ≥
              (u.length - rem.length + 1) * (2 * u.length + 12) := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, Nat.one_mul] at hdiff; omega)
  exact (core_pair (core_pairListRevW_of (core_snd_of hloop))
    (core_snd_of (core_fst_of core_fst))).of_eq fun _ => rfl

/-- Clocked pivot finder `findPivotW (pairWord (pairWord (pairWord circW dU) nU) (pairWord aW bW))`. -/
def findPivotW (inp : BWord) : BWord :=
  let cdW := fstWord (fstWord inp); let nU := unaryNat (sndWord (fstWord inp)).length
  let abW := sndWord inp
  let res := nU.foldl (fun acc _ =>
    let rem := fstWord acc; let st := sndWord acc
    if rem.isEmpty then acc
    else
      let curJU := fstWord st; let fp := sndWord st
      let found := fstWord fp == [true]
      let h0 := hybridPointW (pairWord (pairWord nU curJU) abW)
      let h1 := hybridPointW (pairWord (pairWord nU (true :: curJU)) abW)
      let isPiv := !(evalAlgCircuitW (pairWord cdW h0) == encodeIntB 0) &&
        (evalAlgCircuitW (pairWord cdW h1) == encodeIntB 0)
      let nextFP := if !found && isPiv then pairWord [true] curJU else fp
      pairWord rem.tail (pairWord (true :: curJU) nextFP))
    (pairWord nU (pairWord [] (pairWord [false] [])))
  let fp := sndWord (sndWord res)
  if fstWord fp == [true] then sndWord fp else nU

/-- Exact semantics of `findPivotW` on well-formed circuits with `at25MaxDeg C ≤ d`. -/
theorem findPivotW_spec {n : Nat} (C : AlgCircuit ℤ n) (d : Nat) (a b : Fin n → Nat)
    (hwf : C.WellFormed = true) (hdeg : at25MaxDeg C ≤ d) :
    findPivotW (pairWord (pairWord (pairWord (encodeAlgCircuitNW C) (unaryNat d)) (unaryNat n))
        (pairWord (encodePointW a) (encodePointW b))) =
      unaryNat (findPivot C a b) := by
  let cdW := pairWord (encodeAlgCircuitNW C) (unaryNat d)
  let nU := unaryNat n; let abW := pairWord (encodePointW a) (encodePointW b)
  let pred : Nat → Bool := fun k =>
    decide (evalGrid C (hybridPoint a b k) ≠ 0) && decide (evalGrid C (hybridPoint a b (k + 1)) = 0)
  let step : BWord → Bool → BWord := fun acc _ =>
    let rem := fstWord acc; let st := sndWord acc
    if rem.isEmpty then acc
    else
      let curJU := fstWord st; let fp := sndWord st; let found := fstWord fp == [true]
      let h0 := hybridPointW (pairWord (pairWord nU curJU) abW)
      let h1 := hybridPointW (pairWord (pairWord nU (true :: curJU)) abW)
      let isPiv := !(evalAlgCircuitW (pairWord cdW h0) == encodeIntB 0) &&
        (evalAlgCircuitW (pairWord cdW h1) == encodeIntB 0)
      pairWord rem.tail (pairWord (true :: curJU) (if !found && isPiv then pairWord [true] curJU else fp))
  have hfold : ∀ (m r : Nat), m + r = n →
      (unaryNat m).foldl step (pairWord nU (pairWord [] (pairWord [false] []))) =
        pairWord (unaryNat r) (pairWord (unaryNat m)
          (match (List.range m).find? pred with
           | none => pairWord [false] []
           | some p => pairWord [true] (unaryNat p))) := by
    intro m; induction m with
    | zero => intro r hr; simp [show r = n by omega, nU, unaryNat]
    | succ m' ih =>
        intro r hr
        have hrep : unaryNat (m' + 1) = unaryNat m' ++ [true] := by simp [unaryNat, List.replicate_succ']
        conv_lhs => rw [hrep, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (r + 1) (by omega)]
        have htail : (unaryNat (r + 1)).tail = unaryNat r := by simp [unaryNat, List.replicate_succ]
        have hne : (unaryNat (r + 1)).isEmpty = false := by simp [unaryNat, List.replicate_succ]
        have hu1 : true :: unaryNat m' = unaryNat (m' + 1) := by simp [unaryNat, List.replicate_succ]
        have hev0 : (evalAlgCircuitW (pairWord cdW (hybridPointW (pairWord (pairWord nU (unaryNat m')) abW))) ==
            encodeIntB 0) = decide (evalGrid C (hybridPoint a b m') = 0) := by
          rw [hybridPointW_spec m' a b, evalAlgCircuitW_spec C d _ hwf hdeg]
          by_cases h0 : evalGrid C (hybridPoint a b m') = 0
          · simp [h0]
          · simp only [h0, decide_false, beq_eq_false_iff_ne]; intro heq; exact h0 (encodeIntB_inj heq)
        have hev1 : (evalAlgCircuitW (pairWord cdW (hybridPointW (pairWord (pairWord nU (unaryNat (m' + 1))) abW))) ==
            encodeIntB 0) = decide (evalGrid C (hybridPoint a b (m' + 1)) = 0) := by
          rw [hybridPointW_spec (m' + 1) a b, evalAlgCircuitW_spec C d _ hwf hdeg]
          by_cases h0 : evalGrid C (hybridPoint a b (m' + 1)) = 0
          · simp [h0]
          · simp only [h0, decide_false, beq_eq_false_iff_ne]; intro heq; exact h0 (encodeIntB_inj heq)
        have hpiv : (!(evalAlgCircuitW (pairWord cdW (hybridPointW (pairWord (pairWord nU (unaryNat m')) abW))) ==
            encodeIntB 0) &&
            (evalAlgCircuitW (pairWord cdW (hybridPointW (pairWord (pairWord nU (unaryNat (m' + 1))) abW))) ==
            encodeIntB 0)) = pred m' := by
          rw [hev0, hev1]; simp [pred]
        dsimp only [step]; rw [fstWord_pairWord, sndWord_pairWord, hne]
        simp only [Bool.false_eq_true, ↓reduceIte, fstWord_pairWord, sndWord_pairWord, htail, hu1, hpiv,
          List.range_succ, List.find?_append]
        cases (List.range m').find? pred with
        | some p => simp
        | none => cases hpm : pred m' <;> simp [List.find?, hpm]
  unfold findPivotW findPivot; simp only [fstWord_pairWord, sndWord_pairWord, unaryNat_length]
  have h := hfold n 0 (Nat.add_zero _); dsimp only [step, cdW, nU, abW] at h
  rw [h, sndWord_pairWord, sndWord_pairWord]
  cases (List.range n).find? pred <;> simp

/-- `findPivotW` is clocked `CorePolyTimeFn`. -/
theorem core_findPivotW : CorePolyTimeFn findPivotW := by
  let step : Bool → BWord → BWord → BWord := fun _ acc inp =>
    let rem := fstWord acc; let st := sndWord acc
    if rem.isEmpty then acc
    else
      let cdW := fstWord (fstWord inp); let nU := unaryNat (sndWord (fstWord inp)).length
      let abW := sndWord inp; let curJU := fstWord st; let fp := sndWord st
      let found := fstWord fp == [true]
      let h0 := hybridPointW (pairWord (pairWord nU curJU) abW)
      let h1 := hybridPointW (pairWord (pairWord nU (true :: curJU)) abW)
      let isPiv := !(evalAlgCircuitW (pairWord cdW h0) == encodeIntB 0) &&
        (evalAlgCircuitW (pairWord cdW h1) == encodeIntB 0)
      pairWord rem.tail (pairWord (true :: curJU) (if !found && isPiv then pairWord [true] curJU else fp))
  have hacc : CorePolyTimeFn (fun p => fstWord (sndWord p)) := core_fst_of core_snd
  have hinp : CorePolyTimeFn (fun p => sndWord (sndWord p)) := core_snd_of core_snd
  have hrem := core_fst_of hacc; have hst := core_snd_of hacc
  have hcur := core_fst_of hst; have hfp := core_snd_of hst
  have hcd := core_fst_of (core_fst_of hinp); have hnU := core_unaryLen_of (core_snd_of (core_fst_of hinp))
  have hab := core_snd_of hinp
  have hh0 := core_comp core_hybridPointW (core_pair (core_pair hnU hcur) hab)
  have hh1 := core_comp core_hybridPointW (core_pair (core_pair hnU (core_consBit_of hcur true)) hab)
  have he0 := core_eq (core_comp core_evalAlgCircuitW (core_pair hcd hh0)) (core_const (encodeIntB 0))
  have he1 := core_eq (core_comp core_evalAlgCircuitW (core_pair hcd hh1)) (core_const (encodeIntB 0))
  have hfound := core_eq (core_fst_of hfp) (core_const [true])
  have hcond : CorePolyTimeFn (fun p =>
      [!(fstWord (sndWord (sndWord (fstWord (sndWord p)))) == [true]) &&
        (!(evalAlgCircuitW (pairWord (fstWord (fstWord (sndWord (sndWord p))))
            (hybridPointW (pairWord (pairWord (unaryNat (sndWord (fstWord (sndWord (sndWord p)))).length)
              (fstWord (sndWord (fstWord (sndWord p))))) (sndWord (sndWord (sndWord p)))))) == encodeIntB 0) &&
         (evalAlgCircuitW (pairWord (fstWord (fstWord (sndWord (sndWord p))))
            (hybridPointW (pairWord (pairWord (unaryNat (sndWord (fstWord (sndWord (sndWord p)))).length)
              (true :: fstWord (sndWord (fstWord (sndWord p)))))
            (sndWord (sndWord (sndWord p)))))) == encodeIntB 0))]) :=
    (core_iteBool (core_notW hfound) (core_iteBool (core_notW he0) he1 (core_const [false]))
      (core_const [false])).of_eq fun p => by
      cases (fstWord (sndWord (sndWord (fstWord (sndWord p)))) == [true]) <;>
      cases (evalAlgCircuitW (pairWord (fstWord (fstWord (sndWord (sndWord p))))
        (hybridPointW (pairWord (pairWord (unaryNat (sndWord (fstWord (sndWord (sndWord p)))).length)
          (fstWord (sndWord (fstWord (sndWord p))))) (sndWord (sndWord (sndWord p)))))) == encodeIntB 0) <;> rfl
  have hstep : CorePolyTimeFn (fun p => step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool (core_isNil_of hrem) hacc (core_pair (core_tailW_of hrem)
      (core_pair (core_consBit_of hcur true)
        (core_iteBool hcond (core_pair (core_const [true]) hcur) hfp)))).of_eq fun _ => rfl
  have hnU0 := core_unaryLen_of (core_snd_of core_fst)
  have hloop := core_loopBits_bounded hnU0
    (core_pair hnU0 (core_pair (core_const []) (core_const (pairWord [false] [])))) hstep
    (fun u acc => ∃ rem cur found res, acc = pairWord rem (pairWord cur (pairWord [found] res)) ∧
      rem.length + cur.length = (sndWord (fstWord u)).length ∧ res.length ≤ cur.length) 16 1
    (fun u => ⟨unaryNat (sndWord (fstWord u)).length, [], false, [], rfl, by simp, Nat.le_refl _⟩)
    (fun u _ acc ⟨rem, cur, found, res, hacc, hl, hrL⟩ => by
      subst hacc
      have hnL : (sndWord (fstWord u)).length ≤ u.length := Nat.le_trans (sndWord_length_le _) (fstWord_length_le u)
      refine ⟨by simp only [pairWord_length, List.length_singleton, Nat.pow_one]; omega, ?_⟩
      cases rem with
      | nil => exact ⟨[], cur, found, res, by simp [step], hl, hrL⟩
      | cons _ rs =>
          dsimp only [step]
          simp only [fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
            Bool.false_eq_true, ↓reduceIte, List.tail_cons]
          split_ifs
          · exact ⟨rs, true :: cur, true, cur, rfl, by simp at hl ⊢; omega, by simp⟩
          · exact ⟨rs, true :: cur, found, res, rfl, by simp at hl ⊢; omega, by simp; omega⟩)
  have hfpOut := core_snd_of (core_snd_of hloop)
  exact (core_iteBool (core_eq (core_fst_of hfpOut) (core_const [true])) (core_snd_of hfpOut) hnU0).of_eq fun _ => rfl

/-- Clocked root-rank finder `findRootRankW (pairWord (pairWord polyW (pairWord dU qU)) targetW)`:
returns the smallest unary index `i < d` such that `uniRootEnumW (polyW, (qU, i)) = targetW`, or `[]`. -/
def findRootRankW (inp : BWord) : BWord :=
  let polyW := fstWord (fstWord inp)
  let dU := unaryNat (fstWord (sndWord (fstWord inp))).length
  let qU := sndWord (sndWord (fstWord inp)); let targetW := sndWord inp
  let res := dU.foldl (fun acc _ =>
    let rem := fstWord acc; let st := sndWord acc
    if rem.isEmpty then acc
    else
      let curIU := fstWord st; let fp := sndWord st; let found := fstWord fp == [true]
      let hit := uniRootEnumW (pairWord polyW (pairWord qU curIU)) == targetW
      pairWord rem.tail (pairWord (true :: curIU) (if !found && hit then pairWord [true] curIU else fp)))
    (pairWord dU (pairWord [] (pairWord [false] [])))
  let fp := sndWord (sndWord res)
  if fstWord fp == [true] then sndWord fp else []

/-- Exact semantics of `findRootRankW`: finds `(uniRootsList Q q).idxOf v` whenever `v` is a root
in `S_q` and `|uniRootsList Q q| ≤ d`. -/
theorem findRootRankW_spec (Q : List ℤ) (d q v : Nat)
    (hlen : (uniRootsList Q q).length ≤ d) (hmem : v ∈ uniRootsList Q q) :
    findRootRankW (pairWord (pairWord (encodeUniPolyW Q) (pairWord (unaryNat d) (unaryNat q)))
        (encodeNatB v)) =
      unaryNat ((uniRootsList Q q).idxOf v) := by
  let polyW := encodeUniPolyW Q; let qU := unaryNat q; let targetW := encodeNatB v
  let step : BWord → Bool → BWord := fun acc _ =>
    let rem := fstWord acc; let st := sndWord acc
    if rem.isEmpty then acc
    else
      let curIU := fstWord st; let fp := sndWord st; let found := fstWord fp == [true]
      let hit := uniRootEnumW (pairWord polyW (pairWord qU curIU)) == targetW
      pairWord rem.tail (pairWord (true :: curIU) (if !found && hit then pairWord [true] curIU else fp))
  let pred : Nat → Bool := fun i => decide (uniRootEnum Q q i = v)
  have hfold : ∀ (m r : Nat), m + r = d →
      (unaryNat m).foldl step (pairWord (unaryNat d) (pairWord [] (pairWord [false] []))) =
        pairWord (unaryNat r) (pairWord (unaryNat m)
          (match (List.range m).find? pred with
           | none => pairWord [false] []
           | some idx => pairWord [true] (unaryNat idx))) := by
    intro m; induction m with
    | zero => intro r hr; simp [show r = d by omega, unaryNat]
    | succ m' ih =>
        intro r hr
        have hrep : unaryNat (m' + 1) = unaryNat m' ++ [true] := by simp [unaryNat, List.replicate_succ']
        conv_lhs => rw [hrep, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (r + 1) (by omega)]
        have htail : (unaryNat (r + 1)).tail = unaryNat r := by simp [unaryNat, List.replicate_succ]
        have hne : (unaryNat (r + 1)).isEmpty = false := by simp [unaryNat, List.replicate_succ]
        have hu1 : true :: unaryNat m' = unaryNat (m' + 1) := by simp [unaryNat, List.replicate_succ]
        have hhit : (uniRootEnumW (pairWord polyW (pairWord qU (unaryNat m'))) == targetW) = pred m' := by
          rw [uniRootEnumW_spec]
          by_cases h : uniRootEnum Q q m' = v
          · simp [pred, h, targetW]
          · simp only [pred, h, decide_false, beq_eq_false_iff_ne, targetW]
            intro heq; exact h (by simpa [decodeNatB_encodeNatB] using congrArg decodeNatB heq)
        dsimp only [step]; rw [fstWord_pairWord, sndWord_pairWord, hne]
        simp only [Bool.false_eq_true, ↓reduceIte, fstWord_pairWord, sndWord_pairWord, htail, hu1, hhit,
          List.range_succ, List.find?_append]
        cases (List.range m').find? pred with
        | some idx => simp
        | none => cases hpm : pred m' <;> simp [List.find?, hpm]
  have hidx_lt : (uniRootsList Q q).idxOf v < (uniRootsList Q q).length :=
    List.idxOf_lt_length_iff.mpr hmem
  have hfind_eq : (List.range d).find? pred = some ((uniRootsList Q q).idxOf v) := by
    have hpred_idx : pred ((uniRootsList Q q).idxOf v) = true := by
      simp only [pred, decide_eq_true_eq, uniRootEnum, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hidx_lt, Option.getD_some, List.getElem_idxOf hidx_lt]
    have hidx_le : ∀ (L : List Nat) (j : Nat) (hj : j < L.length), L.idxOf L[j] ≤ j := by
      intro L; induction L with
      | nil => intro j hj; simp at hj
      | cons a as ihL =>
          intro j hj; cases j with
          | zero => simp
          | succ j' =>
              simp only [List.getElem_cons_succ, List.idxOf_cons]
              split_ifs
              · exact Nat.zero_le _
              · exact Nat.succ_le_succ (ihL j' (by simp at hj; omega))
    have hpred_lt : ∀ j < (uniRootsList Q q).idxOf v, pred j = false := by
      intro j hj
      have hj_len : j < (uniRootsList Q q).length := Nat.lt_trans hj hidx_lt
      simp only [pred, decide_eq_false_iff_not, uniRootEnum, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hj_len, Option.getD_some]
      intro heq
      have hle : (uniRootsList Q q).idxOf v ≤ j := by rw [← heq]; exact hidx_le _ j hj_len
      omega
    -- By induction on `m`, if `k < m`, `pred k = true`, and `∀ j < k, pred j = false`, then `find? = some k`.
    have haux : ∀ m (k : Nat), k < m → pred k = true → (∀ j < k, pred j = false) →
        (List.range m).find? pred = some k := by
      intro m; induction m with
      | zero => intro k hk; omega
      | succ m' ih =>
          intro k hk hpk hlt
          rw [List.range_succ, List.find?_append]
          by_cases hkm : k < m'
          · rw [ih k hkm hpk hlt]; rfl
          · have heq : k = m' := by omega
            subst heq
            have hnone : (List.range k).find? pred = none :=
              List.find?_eq_none.mpr fun x hx => by simp [hlt x (List.mem_range.mp hx)]
            rw [hnone]; simp [List.find?, hpk]
    exact haux d _ (Nat.lt_of_lt_of_le hidx_lt hlen) hpred_idx hpred_lt
  unfold findRootRankW; simp only [fstWord_pairWord, sndWord_pairWord, unaryNat_length]
  have h := hfold d 0 (Nat.add_zero _); dsimp only [step, polyW, qU, targetW] at h
  rw [h, hfind_eq]; simp

/-- `findRootRankW` is clocked `CorePolyTimeFn`. -/
theorem core_findRootRankW : CorePolyTimeFn findRootRankW := by
  let step : Bool → BWord → BWord → BWord := fun _ acc inp =>
    let rem := fstWord acc; let st := sndWord acc
    if rem.isEmpty then acc
    else
      let polyW := fstWord (fstWord inp); let qU := sndWord (sndWord (fstWord inp))
      let targetW := sndWord inp; let curIU := fstWord st; let fp := sndWord st
      let found := fstWord fp == [true]
      let hit := uniRootEnumW (pairWord polyW (pairWord qU curIU)) == targetW
      pairWord rem.tail (pairWord (true :: curIU) (if !found && hit then pairWord [true] curIU else fp))
  have hacc : CorePolyTimeFn (fun p => fstWord (sndWord p)) := core_fst_of core_snd
  have hinp : CorePolyTimeFn (fun p => sndWord (sndWord p)) := core_snd_of core_snd
  have hrem := core_fst_of hacc; have hst := core_snd_of hacc
  have hcur := core_fst_of hst; have hfp := core_snd_of hst
  have hfound := core_eq (core_fst_of hfp) (core_const [true])
  have hhit := core_eq (core_comp core_uniRootEnumW
    (core_pair (core_fst_of (core_fst_of hinp)) (core_pair (core_snd_of (core_snd_of (core_fst_of hinp))) hcur)))
    (core_snd_of hinp)
  have hcond : CorePolyTimeFn (fun p =>
      [!(fstWord (sndWord (sndWord (fstWord (sndWord p)))) == [true]) &&
        (uniRootEnumW (pairWord (fstWord (fstWord (sndWord (sndWord p))))
          (pairWord (sndWord (sndWord (fstWord (sndWord (sndWord p)))))
            (fstWord (sndWord (fstWord (sndWord p)))))) == sndWord (sndWord (sndWord p)))]) :=
    (core_iteBool (core_notW hfound) hhit (core_const [false])).of_eq fun p => by
      cases (fstWord (sndWord (sndWord (fstWord (sndWord p)))) == [true]) <;> rfl
  have hstep : CorePolyTimeFn (fun p => step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool (core_isNil_of hrem) hacc (core_pair (core_tailW_of hrem)
      (core_pair (core_consBit_of hcur true)
        (core_iteBool hcond (core_pair (core_const [true]) hcur) hfp)))).of_eq fun _ => rfl
  have hdU := core_unaryLen_of (core_fst_of (core_snd_of core_fst))
  have hloop := core_loopBits_bounded hdU
    (core_pair hdU (core_pair (core_const []) (core_const (pairWord [false] [])))) hstep
    (fun u acc => ∃ rem cur found res, acc = pairWord rem (pairWord cur (pairWord [found] res)) ∧
      rem.length + cur.length = (fstWord (sndWord (fstWord u))).length ∧ res.length ≤ cur.length) 16 1
    (fun u => ⟨unaryNat (fstWord (sndWord (fstWord u))).length, [], false, [], rfl, by simp, Nat.le_refl _⟩)
    (fun u _ acc ⟨rem, cur, found, res, hacc, hl, hrL⟩ => by
      subst hacc
      have hdL : (fstWord (sndWord (fstWord u))).length ≤ u.length :=
        Nat.le_trans (fstWord_length_le _) (Nat.le_trans (sndWord_length_le _) (fstWord_length_le u))
      refine ⟨by simp only [pairWord_length, List.length_singleton, Nat.pow_one]; omega, ?_⟩
      cases rem with
      | nil => exact ⟨[], cur, found, res, by simp [step], hl, hrL⟩
      | cons _ rs =>
          dsimp only [step]
          simp only [fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
            Bool.false_eq_true, ↓reduceIte, List.tail_cons]
          split_ifs
          · exact ⟨rs, true :: cur, true, cur, rfl, by simp at hl ⊢; omega, by simp⟩
          · exact ⟨rs, true :: cur, found, res, rfl, by simp at hl ⊢; omega, by simp; omega⟩)
  have hfpOut := core_snd_of (core_snd_of hloop)
  exact (core_iteBool (core_eq (core_fst_of hfpOut) (core_const [true]))
    (core_snd_of hfpOut) (core_const [])).of_eq fun _ => rfl

/-- **Clocked Schwartz–Zippel Word Encoder `enc_{C,a}` (`encSZWord`):**
Input `pairWord (pairWord (pairWord circW dU) (pairWord nU qU)) (pairWord aW bW)`;
output `pairWord kU (pairWord iU cW)`. -/
def encSZWord (inp : BWord) : BWord :=
  let cdW := fstWord (fstWord inp); let nqW := sndWord (fstWord inp)
  let circW := fstWord cdW; let dU := sndWord cdW
  let nU := fstWord nqW; let qU := sndWord nqW
  let abW := sndWord inp; let bW := sndWord abW
  let kU := findPivotW (pairWord (pairWord cdW nU) abW)
  let hptW := hybridPointW (pairWord (pairWord nU kU) abW)
  let sliceW := sliceCircuitW (pairWord (pairWord circW kU) hptW)
  let polyW := extractUniPolyW (pairWord sliceW dU)
  let bkW := pairListNthW bW kU
  let iU := findRootRankW (pairWord (pairWord polyW (pairWord dU qU)) bkW)
  let cW := dropCoordW (pairWord (pairWord nU kU) bW)
  pairWord kU (pairWord iU cW)

/-- **Clocked Schwartz–Zippel Word Decoder `dec_{C,a}` (`decSZWord`):**
Input `pairWord (pairWord (pairWord circW dU) (pairWord nU qU)) (pairWord aW codeW)`;
output reconstructed point word `bW`. -/
def decSZWord (inp : BWord) : BWord :=
  let cdW := fstWord (fstWord inp); let nqW := sndWord (fstWord inp)
  let circW := fstWord cdW; let dU := sndWord cdW
  let nU := fstWord nqW; let qU := sndWord nqW
  let aW := fstWord (sndWord inp); let codeW := sndWord (sndWord inp)
  let kU := fstWord codeW; let iU := fstWord (sndWord codeW); let cW := sndWord (sndWord codeW)
  let b0W := insertCoordW (pairWord (pairWord nU kU) (pairWord cW (encodeNatB 0)))
  let hptW := hybridPointW (pairWord (pairWord nU kU) (pairWord aW b0W))
  let sliceW := sliceCircuitW (pairWord (pairWord circW kU) hptW)
  let polyW := extractUniPolyW (pairWord sliceW dU)
  let vW := uniRootEnumW (pairWord polyW (pairWord qU iU))
  insertCoordW (pairWord (pairWord nU kU) (pairWord cW vW))

/-- `encSZWord` is clocked `CorePolyTimeFn`. -/
theorem core_encSZWord : CorePolyTimeFn encSZWord := by
  have hcd := core_fst_of core_fst; have hnq := core_snd_of core_fst
  have hcirc := core_fst_of hcd; have hdU := core_snd_of hcd
  have hnU := core_fst_of hnq; have hqU := core_snd_of hnq
  have hab := core_snd; have hbW := core_snd_of hab
  have hkU := core_comp core_findPivotW (core_pair (core_pair hcd hnU) hab)
  have hhpt := core_comp core_hybridPointW (core_pair (core_pair hnU hkU) hab)
  have hslice := core_comp core_sliceCircuitW (core_pair (core_pair hcirc hkU) hhpt)
  have hpoly := core_comp core_extractUniPolyW (core_pair hslice hdU)
  have hbk := core_pairListNthW_of hbW hkU
  have hiU := core_comp core_findRootRankW (core_pair (core_pair hpoly (core_pair hdU hqU)) hbk)
  have hcW := core_comp core_dropCoordW (core_pair (core_pair hnU hkU) hbW)
  exact (core_pair hkU (core_pair hiU hcW)).of_eq fun _ => rfl

/-- `decSZWord` is clocked `CorePolyTimeFn`. -/
theorem core_decSZWord : CorePolyTimeFn decSZWord := by
  have hcd := core_fst_of core_fst; have hnq := core_snd_of core_fst
  have hcirc := core_fst_of hcd; have hdU := core_snd_of hcd
  have hnU := core_fst_of hnq; have hqU := core_snd_of hnq
  have haW := core_fst_of core_snd; have hcode := core_snd_of core_snd
  have hkU := core_fst_of hcode
  have hiU := core_fst_of (core_snd_of hcode)
  have hcW := core_snd_of (core_snd_of hcode)
  have hb0 := core_comp core_insertCoordW (core_pair (core_pair hnU hkU) (core_pair hcW (core_const (encodeNatB 0))))
  have hhpt := core_comp core_hybridPointW (core_pair (core_pair hnU hkU) (core_pair haW hb0))
  have hslice := core_comp core_sliceCircuitW (core_pair (core_pair hcirc hkU) hhpt)
  have hpoly := core_comp core_extractUniPolyW (core_pair hslice hdU)
  have hvW := core_comp core_uniRootEnumW (core_pair hpoly (core_pair hqU hiU))
  exact (core_comp core_insertCoordW (core_pair (core_pair hnU hkU) (core_pair hcW hvW))).of_eq fun _ => rfl

/-- Exact word-level specification of `encSZWord` and `decSZWord`, including exact word-level
left-inversion `decSZWord (params, (aW, encSZWord (params, (aW, bW)))) = bW`. -/
theorem encSZWord_decSZWord_spec {n d q : Nat} (C : AlgCircuit ℤ n) (a b : Fin n → Nat)
    (hwf : C.WellFormed = true) (hdeg : at25MaxDeg C ≤ d)
    (hbq : ∀ j, b j < q) (ha : evalGrid C a ≠ 0) (hb : evalGrid C b = 0) :
    let params := pairWord (pairWord (encodeAlgCircuitNW C) (unaryNat d)) (pairWord (unaryNat n) (unaryNat q))
    let code := encSZ C d q a b
    encSZWord (pairWord params (pairWord (encodePointW a) (encodePointW b))) =
      pairWord (unaryNat code.1) (pairWord (unaryNat code.2.1) (encodePointW code.2.2)) ∧
    decSZWord (pairWord params (pairWord (encodePointW a)
        (encSZWord (pairWord params (pairWord (encodePointW a) (encodePointW b)))))) =
      encodePointW b := by
  have hmax : maxIndivDeg C ≤ d :=
    Nat.le_trans (maxIndivDeg_le_formalDegree C)
      (Nat.le_trans (formalDegree_le_at25TotalDeg C) (Nat.le_trans (at25TotalDeg_le_at25MaxDeg hwf) hdeg))
  obtain ⟨hk, hne, hzero⟩ := findPivot_spec C a b ha hb
  set k := findPivot C a b
  let Ck := sliceCircuit C a b ⟨k, hk⟩
  have hwf_k : Ck.WellFormed = true := sliceCircuit_wellFormed C a b ⟨k, hk⟩ hwf
  have hdeg_k : at25MaxDeg Ck ≤ d := by rw [sliceCircuit_at25MaxDeg_eq]; exact hdeg
  have hfd_k : Ck.formalDegree ≤ d := by
    rw [sliceCircuit_formalDegree_eq]; exact Nat.le_trans (indivDeg_le_maxIndivDeg C ⟨k, hk⟩) hmax
  obtain ⟨hQ_in, hQ_eval⟩ := at25_lemma38_univariate_coeff_extraction Ck d hwf_k hfd_k
  set Q := extractUniPoly Ck d
  have hQ_a : evalUniPoly Q (a ⟨k, hk⟩ : ℤ) ≠ 0 := by rw [hQ_eval, sliceCircuit_eval_at_a]; exact hne
  have hQ_b : evalUniPoly Q (b ⟨k, hk⟩ : ℤ) = 0 := by rw [hQ_eval, sliceCircuit_eval_at_b]; exact hzero
  have hQ_nz : IsNonzeroUniPoly Q := by
    by_contra h0
    have hall : ∀ j < Q.length, uniCoeff Q j = 0 := fun j hj => by by_contra hcj; exact h0 ⟨j, hj, hcj⟩
    have hev0 : evalUniPoly Q (a ⟨k, hk⟩ : ℤ) = 0 := by
      rw [evalUniPoly_eq_sum]; unfold evalUniPolySum
      have hz : ∀ m ≤ Q.length,
          (List.range m).foldl (fun acc j => acc + uniCoeff Q j * (a ⟨k, hk⟩ : ℤ) ^ j) 0 = 0 := by
        intro m hm; induction m with
        | zero => rfl
        | succ m' ih =>
            rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
              ih (by omega), hall m' (by omega)]; ring
      exact hz Q.length (Nat.le_refl _)
    exact hQ_a hev0
  have hQ_len : (uniRootsList Q q).length ≤ d := by
    let sQ := Q.foldl (fun m c => max m (intBitLen c)) 0
    have hQS : InUniPolyS d sQ Q := by
      refine ⟨hQ_in, fun j hj => ?_⟩
      have hlt : j < Q.length := by rw [hQ_in]; omega
      have hmem : uniCoeff Q j ∈ Q := by
        simp only [uniCoeff, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
        exact List.getElem_mem hlt
      exact le_foldl_max_of_mem intBitLen Q 0 (uniCoeff Q j) hmem
    exact (at25_lemma34_univariate_fta_surj d q sQ d (Nat.le_refl d) Q (by simpa [synthBitBound] using hQS) hQ_nz).1
  have hmem_b : b ⟨k, hk⟩ ∈ uniRootsList Q q := by
    unfold uniRootsList; simp [List.mem_filter, List.mem_range, hbq ⟨k, hk⟩, hQ_b]
  have henc_w : encSZWord (pairWord (pairWord (pairWord (encodeAlgCircuitNW C) (unaryNat d))
        (pairWord (unaryNat n) (unaryNat q))) (pairWord (encodePointW a) (encodePointW b))) =
      pairWord (unaryNat k) (pairWord (unaryNat ((uniRootsList Q q).idxOf (b ⟨k, hk⟩)))
        (encodePointW (dropCoord b k))) := by
    unfold encSZWord
    simp only [fstWord_pairWord, sndWord_pairWord, findPivotW_spec C d a b hwf hdeg]
    rw [hybridPointW_spec k a b, sliceCircuitW_spec C a b ⟨k, hk⟩,
      extractUniPolyW_spec Ck d hwf_k hdeg_k, pairListNthW_encodePointW b ⟨k, hk⟩,
      findRootRankW_spec Q d q (b ⟨k, hk⟩) hQ_len hmem_b, dropCoordW_spec k hk b]
  have hcode_eq : encSZ C d q a b = (k, (uniRootsList Q q).idxOf (b ⟨k, hk⟩), dropCoord b k) := by
    unfold encSZ; simp [k, hk, Q, Ck]
  refine ⟨by rw [henc_w, hcode_eq], ?_⟩
  rw [henc_w]
  unfold decSZWord
  simp only [fstWord_pairWord, sndWord_pairWord]
  rw [insertCoordW_spec k hk (dropCoord b k) 0, hybridPointW_spec k a (insertCoord (dropCoord b k) k 0),
    sliceCircuitW_spec C a (insertCoord (dropCoord b k) k 0) ⟨k, hk⟩,
    sliceCircuit_insertCoord_dropCoord C a b hk 0, extractUniPolyW_spec Ck d hwf_k hdeg_k,
    uniRootEnumW_spec Q q ((uniRootsList Q q).idxOf (b ⟨k, hk⟩))]
  have hi_lt : (uniRootsList Q q).idxOf (b ⟨k, hk⟩) < (uniRootsList Q q).length :=
    List.idxOf_lt_length_iff.mpr hmem_b
  have hroot : uniRootEnum Q q ((uniRootsList Q q).idxOf (b ⟨k, hk⟩)) = b ⟨k, hk⟩ := by
    unfold uniRootEnum
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt, Option.getD_some,
      List.getElem_idxOf hi_lt]
  rw [hroot, insertCoordW_spec k hk (dropCoord b k) (b ⟨k, hk⟩), insertCoord_dropCoord b hk]

/-- Physical clocked `BinaryMachine`, Cobham `PV₁`, and `S¹₂` witnessing package for all M2
Schwartz–Zippel coding operators (`evalAlgCircuitW`, `sliceCircuitW`, `encSZWord`, `decSZWord`). -/
theorem pv_at25_sz_coding_operators :
    (BMPolyTimeFn evalAlgCircuitW ∧ InPV1Func evalAlgCircuitW ∧ S12Sigma1bWitnessableFn evalAlgCircuitW) ∧
    (BMPolyTimeFn sliceCircuitW ∧ InPV1Func sliceCircuitW ∧ S12Sigma1bWitnessableFn sliceCircuitW) ∧
    (BMPolyTimeFn encSZWord ∧ InPV1Func encSZWord ∧ S12Sigma1bWitnessableFn encSZWord) ∧
    (BMPolyTimeFn decSZWord ∧ InPV1Func decSZWord ∧ S12Sigma1bWitnessableFn decSZWord) :=
  ⟨corePolyTimeFn_to_pv1_and_s12 core_evalAlgCircuitW,
   corePolyTimeFn_to_pv1_and_s12 core_sliceCircuitW,
   corePolyTimeFn_to_pv1_and_s12 core_encSZWord,
   corePolyTimeFn_to_pv1_and_s12 core_decSZWord⟩

/-! ## Section 4: Pure `S¹₂` Retraction-to-Cover Bridge & Theorem 3.9 -/

/-- Syntactic retraction formula in `S¹₂`: `∀ z ≤ B, (φ(z) → enc(z) < a ∧ dec(enc(z)) = z)`. -/
def retractionForm {ctx : Nat} (a B : PV1Term false ctx) (φ : BussForm (ctx + 1))
    (enc dec : PV1Term false (ctx + 1)) : BussForm ctx :=
  .allB B (.impl φ
    (.conj (ltForm enc (a.rename Fin.succ))
      (.eq (dec.subst (substZeroInPlace enc)) (.var 0))))

/-- **Pure `S¹₂` Retraction-to-Cover Derivation (`fullS12_retraction_implies_cover`, NO `dWPHP`):**
In pure `FullS12Proof` (with zero `APC1Ax` / `dWPHP` axioms!), any `PV₁` retraction pair `(enc, dec)`
witnessing `∀ z ≤ B, φ(z) → enc(z) < a ∧ dec(enc(z)) = z` directly proves the exact counting cover
certificate `coverForm a B φ dec` (`∀ z ≤ B, φ(z) → ∃ x ≤ a, x < a ∧ dec(x) = z`). -/
theorem fullS12_retraction_implies_cover {ctx : Nat} (a B : PV1Term false ctx)
    (φ : BussForm (ctx + 1)) (enc dec : PV1Term false (ctx + 1)) :
    FullS12Proof [retractionForm a B φ enc dec] [coverForm a B φ dec] := by
  refine .allBR (.implR ?_)
  -- Context `ctx + 1` (`[z, params]`): hypotheses `[φ(z), z ≤ B, (retractionForm ...).rename succ]`.
  refine fullS12Ax_allBL_mem (t := B.rename Fin.succ)
    (φ := (BussForm.impl φ (.conj (ltForm enc (a.rename Fin.succ))
      (.eq (dec.subst (substZeroInPlace enc)) (.var 0)))).rename (liftRen Fin.succ))
    (.var 0)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    (.ax (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self) ?_
  rw [bussForm_rename_liftRen_substOne_var]
  refine fullS12Ax_implL_mem List.mem_cons_self
    (.ax (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self) ?_
  refine fullS12Ax_conjL_mem List.mem_cons_self ?_
  -- Now we have `ltForm enc (a↑)` (`¬(a↑ ≤ enc)`) and `dec(enc(z)) = z` in context!
  have hle : FullS12Proof
      (ltForm enc (a.rename Fin.succ) :: .eq (dec.subst (substZeroInPlace enc)) (.var 0) ::
        .conj (ltForm enc (a.rename Fin.succ)) (.eq (dec.subst (substZeroInPlace enc)) (.var 0)) ::
        BussForm.impl φ (.conj (ltForm enc (a.rename Fin.succ))
          (.eq (dec.subst (substZeroInPlace enc)) (.var 0))) ::
        φ :: .le (.var 0) (B.rename Fin.succ) :: (retractionForm a B φ enc dec).rename Fin.succ :: [])
      (.le enc (a.rename Fin.succ) :: .exB (a.rename Fin.succ) (coverInner a dec) :: []) :=
    .cut (.disj (.le enc (a.rename Fin.succ)) (.le (a.rename Fin.succ) enc))
      (.basicAx (.leTotal enc (a.rename Fin.succ)) List.mem_cons_self)
      (.disjL (.ax List.mem_cons_self List.mem_cons_self)
        (fullS12Ax_negL_mem (φ := .le (a.rename Fin.succ) enc)
          (List.mem_cons_of_mem _ List.mem_cons_self)
          (.ax List.mem_cons_self List.mem_cons_self)))
  refine fullS12Ax_exBR_mem (t := a.rename Fin.succ) (φ := coverInner a dec) enc
    List.mem_cons_self hle ?_
  -- Substitute `x := enc` into `coverInner a dec` = `(x < a↑↑) ∧ (dec(x) = z)`!
  have hsub_a : ((a.rename Fin.succ).rename Fin.succ).subst (substOne enc) = a.rename Fin.succ := by
    rw [pv1Term_subst_rename]; exact pv1Term_subst_var _
  have hsub_dec : (dec.rename (liftRen Fin.succ)).subst (substOne enc) = dec.subst (substZeroInPlace enc) := by
    rw [pv1Term_subst_rename]; congr 1; funext i; cases i using Fin.cases <;> rfl
  have hsub_cov : (coverInner a dec).subst (substOne enc) =
      .conj (ltForm enc (a.rename Fin.succ)) (.eq (dec.subst (substZeroInPlace enc)) (.var 0)) := by
    simp only [coverInner, ltForm, BussForm.subst, hsub_a, hsub_dec]; rfl
  rw [hsub_cov]
  exact .conjR (.ax List.mem_cons_self List.mem_cons_self)
    (.ax (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self)

/-- **Theorem 3.9 (Feasibly Constructive Multivariate Schwartz–Zippel in `S¹₂` without `dWPHP`):**
Unifies:
1. the explicit axis-parallel hybrid-walk retraction `(encSZ, decSZ)` on `Z_{C,q}`,
2. the certified cardinality bound `|Z_{C,q}| ≤ n · d · q^(n-1)` bridged to `SchwartzZippelPIT.gridZeros`,
3. physical clocked `BMPolyTimeFn` / `InPV1Func` / `S12Sigma1bWitnessableFn` word realizers
   `(evalAlgCircuitW, sliceCircuitW, encSZWord, decSZWord)` with exact word-level left-inversion,
4. pure `FullS12Proof` (zero `dWPHP` / `APC1Ax`) derivation of `coverForm` from any retraction. -/
theorem at25_theorem39_constructive_schwartz_zippel_s12 :
    (∀ {n d q : Nat} (C : AlgCircuit ℤ n) (a b : Fin n → Nat),
      C.WellFormed = true → maxIndivDeg C ≤ d → (∀ j, b j < q) →
      evalGrid C a ≠ 0 → evalGrid C b = 0 →
      let code := encSZ C d q a b
      code.1 < n ∧ code.2.1 < d ∧ (∀ j, code.2.2 j < q) ∧ decSZ C d q a code = b) ∧
    (∀ {n d q : Nat} (C : AlgCircuit ℤ n) (a : Fin n → Nat),
      C.WellFormed = true → maxIndivDeg C ≤ d → evalGrid C a ≠ 0 →
      (szGridZeros C q).card ≤ n * d * q ^ (n - 1) ∧
      (1 ≤ q → (gridZeros C.toMvPoly (intGrid (q - 1))).card ≤ n * d * q ^ (n - 1))) ∧
    (∀ {n d q : Nat} (C : AlgCircuit ℤ n) (a b : Fin n → Nat),
      C.WellFormed = true → at25MaxDeg C ≤ d → (∀ j, b j < q) →
      evalGrid C a ≠ 0 → evalGrid C b = 0 →
      let params := pairWord (pairWord (encodeAlgCircuitNW C) (unaryNat d))
        (pairWord (unaryNat n) (unaryNat q))
      decSZWord (pairWord params (pairWord (encodePointW a)
        (encSZWord (pairWord params (pairWord (encodePointW a) (encodePointW b)))))) =
        encodePointW b) ∧
    ((BMPolyTimeFn evalAlgCircuitW ∧ InPV1Func evalAlgCircuitW ∧ S12Sigma1bWitnessableFn evalAlgCircuitW) ∧
     (BMPolyTimeFn sliceCircuitW ∧ InPV1Func sliceCircuitW ∧ S12Sigma1bWitnessableFn sliceCircuitW) ∧
     (BMPolyTimeFn encSZWord ∧ InPV1Func encSZWord ∧ S12Sigma1bWitnessableFn encSZWord) ∧
     (BMPolyTimeFn decSZWord ∧ InPV1Func decSZWord ∧ S12Sigma1bWitnessableFn decSZWord)) ∧
    (∀ {ctx : Nat} (a B : PV1Term false ctx) (φ : BussForm (ctx + 1)) (enc dec : PV1Term false (ctx + 1)),
      FullS12Proof [retractionForm a B φ enc dec] [coverForm a B φ dec]) :=
  ⟨fun C a b hwf hdeg hbq ha hb => decSZ_encSZ_eq C a b hwf hdeg hbq ha hb,
   fun C a hwf hdeg ha =>
     ⟨at25_sz_cardinality_bound C a hwf hdeg ha,
      fun hq => by rw [szGridZeros_card_eq_gridZeros C hq]; exact at25_sz_cardinality_bound C a hwf hdeg ha⟩,
   fun C a b hwf hdeg hbq ha hb => (encSZWord_decSZWord_spec C a b hwf hdeg hbq ha hb).2,
   pv_at25_sz_coding_operators,
   fun a B φ enc dec => fullS12_retraction_implies_cover a B φ enc dec⟩

end PNP.AT25ConstructiveSchwartzZippelCoding
