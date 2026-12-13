/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SakaiSymAndCircuitCore
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sakai–Seto–Tamaki–Teruyama (`TR15-136` / `MFCS '16 §3`): Dynamic Programming Core (`Algorithm 1`)

Formalizes the deterministic dynamic programming algorithm (`Algorithm 1`, `Theorem 3.1` / `MFCS`
Theorem 6) for `#SAT` of depth-2 weighted symmetric-of-`AND_k` circuits `g ∘ AND_k(n, m, w)` over
canonical syntax from `PNP.SakaiSymAndCircuitCore`:

* Takayuki Sakai, Kazuhisa Seto, Suguru Tamaki, & Junichi Teruyama,
  *"A Satisfiability Algorithm for Depth-2 Circuits with a Symmetric Gate at the Top and AND Gates at
  the Bottom"* (*ECCC TR15-136*, 2015, `https://eccc.weizmann.ac.il/report/2015/136/`);
* Expanded version: *"Bounded Depth Circuits with Weighted Symmetric Gates: Satisfiability, Lower
  Bounds and Compression"* (*MFCS 2016*, `doi:10.4230/LIPIcs.MFCS.2016.82`; *JCSS* 2019,
  `doi:10.1016/j.jcss.2019.04.004`).

## Contents

1. **Subcube `#SAT` Algebra & Variable-Slice Projection (`subcubeSatCard`, `projectCircuit`):**
   - Defines `VarsIn C V`, `FixedOff V x`, `subcubeSatCard C V`, recursive subcube decomposition
     `sumOverVars`, and exact variable-slice compression `projectCircuit U C` onto `Fin U.length`.
   - Proves exact `#SAT` preservation (`subcubeSatCard_splitVar`, `sumOverVars_eq_subcubeSatCard`,
     `exactSatCard_projectCircuit`).
2. **Sorted Dynamic Programming Table & Binary Search (`buildDPTable`, `binarySearchDP`):**
   - Builds the sorted lookup array `buildDPTable g n_dp k w_bound` backed by `enumerateCircuits`,
     proves `circuitCmp_swap`, and verifies exact logarithmic-time binary search `binarySearchDP`
     (`≤ ⌈log₂(|T| + 1)⌉` comparisons) without assuming transitivity of `circuitCmp`.
3. **Executable `Algorithm 1` & Parameter Schedule (`chooseDPDim`, `algorithm1`):**
   - Handles `k = 0` (`C.terms = []`) and `n_dp = 0` edge cases cleanly (`[SSTT-E4]`), implements
     `algorithm1WithTable`, `algorithm1OnSlice`, and `algorithm1`, and proves unconditional exact
     `#SAT` correctness (`algorithm1_eq_exactSatCard`).
4. **Explicit Deterministic Time & Space Bound (`Theorem 3.1` / `MFCS Theorem 6`):**
   - Proves the table-space bound `≤ 2^{n / 2}`, explicit operation count `alg1Ops`, and the
     explicit constant-`1/16` (and `1/2`) sublinear savings exponent bound
     `sstt15_theorem3_1_dp_bound`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.SakaiSymAndDPCore

open scoped BigOperators
open PNP.SakaiSymAndCircuitCore

/-! ## Section 1: Subcube `#SAT` Algebra & Variable-Slice Projection -/

section SubcubeSat

/-- All active variables occurring in `C.terms` belong to variable list `V`. -/
def VarsIn {n : Nat} (C : CanonSymAndCircuit n) (V : List (Fin n)) : Prop :=
  ∀ p ∈ C.terms, ∀ u : Fin n, p.1.memVar u = true → u ∈ V

/-- Every canonical circuit over `Fin n` satisfies `VarsIn C (List.finRange n)`. -/
theorem varsIn_finRange {n : Nat} (C : CanonSymAndCircuit n) :
    VarsIn C (List.finRange n) :=
  fun _ _ u _ => List.mem_finRange u

/-- Variable `u` stays in `V.erase v` after restricting `v` away in `restrictCircuitVar`. -/
theorem varsIn_restrictCircuitVar {n : Nat} {C : CanonSymAndCircuit n} {V : List (Fin n)}
    (hV : VarsIn C V) (v : Fin n) (val : Bool) :
    VarsIn (restrictCircuitVar C v val) (V.erase v) := by
  intro p hp u hu
  obtain ⟨⟨q, hq, hqu⟩, hne⟩ := (restrictCircuitVar_spec C v val).2.2.2.2.2 p hp u hu
  exact List.mem_erase_of_ne hne |>.mpr (hV q hq u hqu)

/-- Variable `u` disappears from `C` after `restrictCircuitVar C v val`, so evaluating `C'` is
insensitive to flipping coordinate `v`. -/
theorem restrictCircuitVar_eval_update_self {n : Nat} (C : CanonSymAndCircuit n) (v : Fin n)
    (val b : Bool) (x : Fin n → Bool) :
    (restrictCircuitVar C v val).eval (Function.update x v b) =
      (restrictCircuitVar C v val).eval x := by
  have hev := (restrictCircuitVar_spec C v val).2.1
  rw [hev, hev]
  congr 1
  funext u
  by_cases huv : u = v
  · subst huv; simp [Function.update]
  · simp [Function.update, huv]

/-- Assignment `x : Fin n → Bool` fixes every variable outside `V` to `false`. -/
def FixedOff {n : Nat} (V : List (Fin n)) (x : Fin n → Bool) : Prop :=
  ∀ i : Fin n, i ∉ V → x i = false

instance {n : Nat} (V : List (Fin n)) (x : Fin n → Bool) : Decidable (FixedOff V x) :=
  inferInstanceAs (Decidable (∀ i : Fin n, i ∉ V → x i = false))

/-- Exact count of assignments `x` agreeing with `FixedOff V x` on which `C.eval x = true`. -/
def subcubeSatCard {n : Nat} (C : CanonSymAndCircuit n) (V : List (Fin n)) : Nat :=
  (Finset.univ.filter fun x : Fin n → Bool => FixedOff V x ∧ C.eval x = true).card

/-- Over all variables `List.finRange n`, `subcubeSatCard C (List.finRange n)` equals
`exactSatCard C`. -/
theorem subcubeSatCard_finRange {n : Nat} (C : CanonSymAndCircuit n) :
    subcubeSatCard C (List.finRange n) = exactSatCard C := by
  dsimp only [subcubeSatCard, exactSatCard]
  congr 1
  ext x
  simp [FixedOff]

/-- On an empty variable slice `V = []`, `VarsIn C []` forces `C.terms = []`, so
`subcubeSatCard C [] = if C.g C.w0 then 1 else 0`. -/
theorem subcubeSatCard_nil {n : Nat} {C : CanonSymAndCircuit n} (hV : VarsIn C []) :
    subcubeSatCard C [] = if C.g C.w0 then 1 else 0 := by
  have hterms : C.terms = [] := by
    cases h : C.terms with
    | nil => rfl
    | cons p rest =>
        have hp_mem : p ∈ C.terms := h ▸ List.mem_cons_self
        have hpos : 0 < p.1.width := by
          have hcl := C.canon
          rw [h] at hcl
          cases rest with
          | nil => simp [isCanonTermList] at hcl; exact hcl.1
          | cons _ _ => simp [isCanonTermList] at hcl; exact hcl.1.1.1
        cases hl : p.1.lits with
        | nil => simp [CanonTerm.width, hl] at hpos
        | cons q _ =>
            have hmv : p.1.memVar q.1 = true :=
              (CanonTerm.memVar_iff p.1 q.1).mpr ⟨q.2, hl ▸ List.mem_cons_self⟩
            have := hV p hp_mem q.1 hmv
            cases this
  have hconst_eval : ∀ x : Fin n → Bool, C.eval x = C.g C.w0 := by
    intro x
    simp [CanonSymAndCircuit.eval, hterms, evalWeightedSum_nil]
  dsimp only [subcubeSatCard]
  cases hg : C.g C.w0
  · simp only [Bool.false_eq_true, ↓reduceIte, Finset.card_eq_zero]
    ext x
    simp [hconst_eval x, hg]
  · simp only [↓reduceIte]
    have hfilt : (Finset.univ.filter fun x : Fin n → Bool => FixedOff [] x ∧ C.eval x = true) =
        {(fun _ => false)} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, FixedOff, List.not_mem_nil,
        not_false_eq_true, forall_const, hconst_eval x, hg, and_true, Finset.mem_singleton]
      exact ⟨fun h => funext h, fun h => by rw [h]; intro _; rfl⟩
    rw [hfilt, Finset.card_singleton]

/-- When `C.maxWidth = 0`, all terms vanish (`C.terms = []`), so `subcubeSatCard` is `2^|V|` when
`C.g C.w0 = true` and `0` otherwise (`[SSTT-E4]`). -/
theorem subcubeSatCard_of_maxWidth_zero {n : Nat} {C : CanonSymAndCircuit n} {V : List (Fin n)}
    (hnd : V.Nodup) (hw : C.maxWidth = 0) :
    subcubeSatCard C V = if C.g C.w0 then 2 ^ V.length else 0 := by
  have hterms : C.terms = [] := by
    cases h : C.terms with
    | nil => rfl
    | cons p rest =>
        have hpos : 0 < p.1.width := by
          have hcl := C.canon
          rw [h] at hcl
          cases rest with
          | nil => simp [isCanonTermList] at hcl; exact hcl.1
          | cons _ _ => simp [isCanonTermList] at hcl; exact hcl.1.1.1
        have hle := C.width_le_maxWidth (h ▸ List.mem_cons_self)
        omega
  have hev : ∀ x : Fin n → Bool, C.eval x = C.g C.w0 := fun x => by
    simp [CanonSymAndCircuit.eval, hterms, evalWeightedSum_nil]
  dsimp only [subcubeSatCard]
  cases hg : C.g C.w0
  · simp only [Bool.false_eq_true, ↓reduceIte, Finset.card_eq_zero]
    ext x
    simp [hev x, hg]
  · simp only [↓reduceIte]
    have hfilt : (Finset.univ.filter fun x : Fin n → Bool => FixedOff V x ∧ C.eval x = true) =
        Finset.univ.filter fun x : Fin n → Bool => FixedOff V x := by
      ext x
      simp [hev x, hg]
    rw [hfilt]
    let toAssign : (Fin V.length → Bool) → Fin n → Bool := fun f i =>
      let idx := V.idxOf i
      if h : idx < V.length then f ⟨idx, h⟩ else false
    have hbij : (Finset.univ.filter fun x : Fin n → Bool => FixedOff V x).card =
        (Finset.univ : Finset (Fin V.length → Bool)).card := by
      refine Finset.card_bij (fun x _ j => x V[j.val]) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro x₁ hx₁ x₂ hx₂ h
        have hf1 := (Finset.mem_filter.mp hx₁).2
        have hf2 := (Finset.mem_filter.mp hx₂).2
        funext i
        by_cases hi : i ∈ V
        · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hi
          exact congrFun h ⟨j, hj⟩
        · rw [hf1 i hi, hf2 i hi]
      · intro f _
        refine ⟨toAssign f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => ?_⟩, ?_⟩
        · dsimp only [toAssign]
          have hge : V.length ≤ V.idxOf i := by
            by_contra hlt
            exact hi (List.idxOf_lt_length_iff.mp (Nat.lt_of_not_le hlt))
          simp [Nat.not_lt_of_le hge]
        · funext j
          dsimp only [toAssign]
          have hidx : V.idxOf V[j.val] = j.val := hnd.idxOf_getElem j.val j.isLt
          simp only [hidx, j.isLt, ↓reduceDIte]
    exact hbij.trans (by simp)

/-- Single-variable Shannon expansion for `subcubeSatCard` over any `v ∈ V` (`V.Nodup`). -/
theorem subcubeSatCard_splitVar {n : Nat} {C : CanonSymAndCircuit n} {V : List (Fin n)}
    (hnd : V.Nodup) {v : Fin n} (hv : v ∈ V) :
    subcubeSatCard C V =
      subcubeSatCard (restrictCircuitVar C v false) (V.erase v) +
        subcubeSatCard (restrictCircuitVar C v true) (V.erase v) := by
  have hv_not_erase : v ∉ V.erase v := hnd.not_mem_erase
  dsimp only [subcubeSatCard]
  have hpart :
      (Finset.univ.filter fun x : Fin n → Bool => FixedOff V x ∧ C.eval x = true).card =
        (Finset.univ.filter fun x : Fin n → Bool =>
          (FixedOff V x ∧ C.eval x = true) ∧ x v = false).card +
        (Finset.univ.filter fun x : Fin n → Bool =>
          (FixedOff V x ∧ C.eval x = true) ∧ x v = true).card := by
    rw [← Finset.card_filter_add_card_filter_not (fun x : Fin n → Bool => x v = false)]
    congr 1
    · congr 1; ext x; simp [Finset.mem_filter, and_assoc]
    · congr 1; ext x; simp [Finset.mem_filter, Bool.not_eq_false, and_assoc]
  rw [hpart]
  have hf_eq :
      (Finset.univ.filter fun x : Fin n → Bool =>
        (FixedOff V x ∧ C.eval x = true) ∧ x v = false).card =
        (Finset.univ.filter fun x : Fin n → Bool =>
          FixedOff (V.erase v) x ∧ (restrictCircuitVar C v false).eval x = true).card := by
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨hfix, hev⟩, hxv⟩
      refine ⟨fun i hi => ?_, ?_⟩
      · by_cases hiv : i = v
        · subst hiv; exact hxv
        · exact hfix i (fun hmem => hi ((List.mem_erase_of_ne hiv).mpr hmem))
      · rw [(restrictCircuitVar_spec C v false).2.1]
        have hupd : Function.update x v false = x := by
          funext u
          by_cases hu : u = v
          · subst hu; simp [Function.update, hxv]
          · simp [Function.update, hu]
        rw [hupd]; exact hev
    · rintro ⟨hfix, hev⟩
      have hxv : x v = false := hfix v hv_not_erase
      refine ⟨⟨fun i hi => hfix i (fun hm => hi (List.mem_of_mem_erase hm)), ?_⟩, hxv⟩
      rw [(restrictCircuitVar_spec C v false).2.1] at hev
      have hupd : Function.update x v false = x := by
        funext u
        by_cases hu : u = v
        · subst hu; simp [Function.update, hxv]
        · simp [Function.update, hu]
      rwa [hupd] at hev
  have ht_eq :
      (Finset.univ.filter fun x : Fin n → Bool =>
        (FixedOff V x ∧ C.eval x = true) ∧ x v = true).card =
        (Finset.univ.filter fun x : Fin n → Bool =>
          FixedOff (V.erase v) x ∧ (restrictCircuitVar C v true).eval x = true).card := by
    refine Finset.card_bij (fun x _ => Function.update x v false) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      rcases hx.2 with ⟨⟨hfix, hev⟩, hxv⟩
      refine ⟨Finset.mem_univ _, fun i hi => ?_, ?_⟩
      · by_cases hiv : i = v
        · subst hiv; simp [Function.update]
        · rw [Function.update_of_ne hiv]
          exact hfix i (fun hm => hi ((List.mem_erase_of_ne hiv).mpr hm))
      · rw [restrictCircuitVar_eval_update_self, (restrictCircuitVar_spec C v true).2.1]
        have hupd : Function.update x v true = x := by
          funext u
          by_cases hu : u = v
          · subst hu; simp [Function.update, hxv]
          · simp [Function.update, hu]
        rw [hupd]; exact hev
    · intro x₁ hx₁ x₂ hx₂ h
      have hxv1 := (Finset.mem_filter.mp hx₁).2.2
      have hxv2 := (Finset.mem_filter.mp hx₂).2.2
      funext u
      by_cases huv : u = v
      · subst huv; rw [hxv1, hxv2]
      · have hcon := congrFun h u
        simpa [Function.update, huv] using hcon
    · intro y hy
      rw [Finset.mem_filter] at hy
      rcases hy.2 with ⟨hfix, hev⟩
      refine ⟨Function.update y v true, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨?_, ?_⟩, ?_⟩, ?_⟩
      · intro i hi
        have hiv : i ≠ v := fun he => by subst he; exact hi hv
        rw [Function.update_of_ne hiv]
        exact hfix i (fun hm => hi (List.mem_of_mem_erase hm))
      · rwa [← (restrictCircuitVar_spec C v true).2.1 y]
      · simp [Function.update]
      · funext u
        by_cases huv : u = v
        · subst huv
          have hy0 : y u = false := hfix u hv_not_erase
          simp [Function.update, hy0]
        · simp [Function.update, huv]
  rw [hf_eq, ht_eq]

/-- Generic branching sum over variable list `W`, preserving suffix slice `U` down to leaves. -/
def sumOverVars {n : Nat} (base : CanonSymAndCircuit n → List (Fin n) → Nat)
    (C : CanonSymAndCircuit n) : List (Fin n) → List (Fin n) → Nat
  | [], U => base C U
  | v :: rest, U =>
      sumOverVars base (restrictCircuitVar C v false) rest U +
        sumOverVars base (restrictCircuitVar C v true) rest U

/-- Exactness of `sumOverVars` under an invariant `Inv` preserved by `restrictCircuitVar`. -/
theorem sumOverVars_eq_subcubeSatCard {n : Nat} {Inv : CanonSymAndCircuit n → Prop}
    (base : CanonSymAndCircuit n → List (Fin n) → Nat) (C : CanonSymAndCircuit n)
    (W U : List (Fin n)) (hnd : (W ++ U).Nodup)
    (hInv0 : Inv C) (hInvStep : ∀ D v b, Inv D → Inv (restrictCircuitVar D v b))
    (hbase : ∀ D : CanonSymAndCircuit n, Inv D → VarsIn D U → base D U = subcubeSatCard D U)
    (hV : VarsIn C (W ++ U)) :
    sumOverVars base C W U = subcubeSatCard C (W ++ U) := by
  induction W generalizing C with
  | nil =>
      exact hbase C hInv0 (by simpa using hV)
  | cons v rest ih =>
      have hnd_cons : ((v :: (rest ++ U)).Nodup) := hnd
      have hnd_rest : (rest ++ U).Nodup := (List.nodup_cons.mp hnd_cons).2
      have herase : (v :: (rest ++ U)).erase v = rest ++ U := by
        simp [List.erase_cons_head]
      have hsplit := subcubeSatCard_splitVar hnd_cons (C := C) (V := v :: (rest ++ U))
        List.mem_cons_self
      rw [herase] at hsplit
      have hVf : VarsIn (restrictCircuitVar C v false) (rest ++ U) := by
        rw [← herase]; exact varsIn_restrictCircuitVar hV v false
      have hVt : VarsIn (restrictCircuitVar C v true) (rest ++ U) := by
        rw [← herase]; exact varsIn_restrictCircuitVar hV v true
      dsimp only [sumOverVars]
      rw [ih _ hnd_rest (hInvStep C v false hInv0) hVf,
        ih _ hnd_rest (hInvStep C v true hInv0) hVt]
      exact hsplit.symm

/-- `sumOverVars` specialized to point evaluation on `[]` equals `subcubeSatCard`. -/
def dpBruteOnVars {n : Nat} (C : CanonSymAndCircuit n) (V : List (Fin n)) : Nat :=
  sumOverVars (fun D _ => if D.g D.w0 then 1 else 0) C V []

/-- `dpBruteOnVars C V = subcubeSatCard C V` whenever `V.Nodup` and `VarsIn C V`. -/
theorem dpBruteOnVars_eq_subcubeSatCard {n : Nat} (C : CanonSymAndCircuit n)
    (V : List (Fin n)) (hnd : V.Nodup) (hV : VarsIn C V) :
    dpBruteOnVars C V = subcubeSatCard C V := by
  have h := sumOverVars_eq_subcubeSatCard (Inv := fun _ => True)
    (fun D _ => if D.g D.w0 then 1 else 0) C V []
    (by simpa using hnd) trivial (fun _ _ _ _ => trivial)
    (fun D _ hD => (subcubeSatCard_nil hD).symm) (by simpa using hV)
  simpa [dpBruteOnVars] using h

/-- Exact `#SAT` by brute force over `Fin d → Bool` for DP table entries (`Step 1` of
`Algorithm 1`). -/
def dpBruteSatCount {d : Nat} (D : CanonSymAndCircuit d) : Nat :=
  dpBruteOnVars D (List.finRange d)

/-- `dpBruteSatCount D = exactSatCard D` for every canonical circuit `D : CanonSymAndCircuit d`. -/
theorem dpBruteSatCount_eq_exactSatCard {d : Nat} (D : CanonSymAndCircuit d) :
    dpBruteSatCount D = exactSatCard D := by
  dsimp only [dpBruteSatCount]
  rw [dpBruteOnVars_eq_subcubeSatCard D (List.finRange d) (List.nodup_finRange d)
      (varsIn_finRange D),
    subcubeSatCard_finRange]

/-- Position index of `v : Fin n` inside `vs : List (Fin n)`, if present. -/
def listPos? {n : Nat} : (vs : List (Fin n)) → Fin n → Option (Fin vs.length)
  | [], _ => none
  | u :: tl, v =>
      if v == u then some ⟨0, Nat.zero_lt_succ _⟩
      else (listPos? tl v).map Fin.succ

/-- Round-trip properties of `listPos?` on duplicate-free variable lists. -/
theorem listPos?_spec {n : Nat} {vs : List (Fin n)} (hnd : vs.Nodup) :
    (∀ (v : Fin n) (j : Fin vs.length), listPos? vs v = some j → vs[j.val] = v) ∧
    (∀ j : Fin vs.length, listPos? vs vs[j.val] = some j) ∧
    (∀ v : Fin n, v ∉ vs → listPos? vs v = none) := by
  induction vs with
  | nil =>
      refine ⟨fun _ j => Fin.elim0 j, fun j => Fin.elim0 j, fun _ _ => rfl⟩
  | cons u tl ih =>
      have hnd_u := (List.nodup_cons.mp hnd).1
      have hnd_tl := (List.nodup_cons.mp hnd).2
      obtain ⟨ih1, ih2, ih3⟩ := ih hnd_tl
      refine ⟨fun v j h => ?_, fun j => ?_, fun v hv => ?_⟩
      · dsimp only [listPos?] at h
        by_cases hvu : v = u
        · subst hvu
          simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
          subst h; rfl
        · have hf : (v == u) = false := beq_false_of_ne hvu
          simp only [hf, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at h
          rcases h with ⟨j', hj', rfl⟩
          exact ih1 v j' hj'
      · refine Fin.cases ?_ (fun k => ?_) j
        · simp [listPos?]
        · dsimp only [listPos?]
          simp only [Fin.val_succ, List.getElem_cons_succ]
          have hne : tl[k.val] ≠ u := fun heq => by
            apply hnd_u
            rw [← heq]
            exact List.getElem_mem k.isLt
          have hf : (tl[k.val] == u) = false := beq_false_of_ne hne
          rw [hf]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [ih2 k]
          rfl
      · dsimp only [listPos?]
        have hne : v ≠ u := fun he => hv (he ▸ List.mem_cons_self)
        have hf : (v == u) = false := beq_false_of_ne hne
        simp only [hf, Bool.false_eq_true, ↓reduceIte, ih3 v (fun hm => hv (List.mem_cons_of_mem _ hm)),
          Option.map_none]

/-- Embed an assignment `f : Fin U.length → Bool` into `Fin n → Bool` matching `FixedOff U`. -/
def embedAssign {n : Nat} (U : List (Fin n)) (f : Fin U.length → Bool) (i : Fin n) : Bool :=
  match listPos? U i with
  | some j => f j
  | none => false

/-- Restrict `x : Fin n → Bool` onto `Fin U.length`. -/
def restrictAssign {n : Nat} (U : List (Fin n)) (x : Fin n → Bool) (j : Fin U.length) : Bool :=
  x U[j.val]

/-- Round-trip bijection between `Fin U.length → Bool` and `{x : Fin n → Bool | FixedOff U x}`
when `U.Nodup`. -/
theorem embedAssign_spec {n : Nat} {U : List (Fin n)} (hnd : U.Nodup) :
    (∀ f : Fin U.length → Bool, FixedOff U (embedAssign U f)) ∧
    (∀ f : Fin U.length → Bool, restrictAssign U (embedAssign U f) = f) ∧
    (∀ x : Fin n → Bool, FixedOff U x → embedAssign U (restrictAssign U x) = x) := by
  obtain ⟨hp1, hp2, hp3⟩ := listPos?_spec hnd
  refine ⟨fun f i hi => ?_, fun f => funext fun j => ?_, fun x hx => funext fun i => ?_⟩
  · dsimp only [embedAssign]; rw [hp3 i hi]
  · dsimp only [restrictAssign, embedAssign]; rw [hp2 j]
  · dsimp only [embedAssign, restrictAssign]
    cases h : listPos? U i with
    | none =>
        have hni : i ∉ U := by
          intro hm
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hm
          rw [hp2 ⟨k, hk⟩] at h; cases h
        exact (hx i hni).symm
    | some j =>
        dsimp only [restrictAssign]
        rw [hp1 i j h]

/-- Project canonical literals onto variable indices in `U : List (Fin n)`. -/
def projectRawTerm {n : Nat} (U : List (Fin n)) (lits : List (RawLit n)) : List (RawLit U.length) :=
  lits.filterMap fun p => (listPos? U p.1).map (·, p.2)

/-- Project canonical circuit `C` over `Fin n` onto a normalized circuit over `Fin U.length`. -/
def projectCircuit {n : Nat} (U : List (Fin n)) (C : CanonSymAndCircuit n) :
    CanonSymAndCircuit U.length :=
  normalizeCircuit ⟨C.g, C.w0, C.terms.map fun p => (projectRawTerm U p.1.lits, p.2)⟩

private theorem evalRawTerm_project {n : Nat} {U : List (Fin n)} (hnd : U.Nodup)
    (t : CanonTerm n) (ht : ∀ u : Fin n, t.memVar u = true → u ∈ U)
    (f : Fin U.length → Bool) :
    evalRawTerm (projectRawTerm U t.lits) f = t.eval (embedAssign U f) := by
  obtain ⟨hp1, hp2, _⟩ := listPos?_spec hnd
  have hgen : ∀ (xs : List (RawLit n)),
      (∀ p ∈ xs, p.1 ∈ U) →
      evalRawTerm (projectRawTerm U xs) f = evalRawTerm xs (embedAssign U f) := by
    intro xs hxs
    induction xs with
    | nil => rfl
    | cons q rest ih =>
        rcases q with ⟨v, pol⟩
        have hv : v ∈ U := hxs (v, pol) List.mem_cons_self
        obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem hv
        have hpos : listPos? U v = some ⟨j, hj⟩ := hj_eq ▸ hp2 ⟨j, hj⟩
        have hmem_v : embedAssign U f v = f ⟨j, hj⟩ := by
          dsimp only [embedAssign]; rw [hpos]
        dsimp only [projectRawTerm, evalRawTerm]
        rw [List.filterMap_cons, hpos, Option.map_some, List.all_cons, List.all_cons, hmem_v]
        congr 1
        exact ih fun p hp => hxs p (List.mem_cons_of_mem _ hp)
  refine hgen t.lits fun p hp => ht p.1 ((CanonTerm.memVar_iff t p.1).mpr ⟨p.2, hp⟩)

private theorem projectRawTerm_length_le {n : Nat} (U : List (Fin n)) (lits : List (RawLit n)) :
    (projectRawTerm U lits).length ≤ lits.length := by
  dsimp only [projectRawTerm]
  exact List.length_filterMap_le _ _

/-- Exact semantics, width, total weight, and `#SAT` preservation of `projectCircuit U C` when
`U.Nodup` and `VarsIn C U`. -/
theorem projectCircuit_spec {n : Nat} {U : List (Fin n)} (hnd : U.Nodup)
    {C : CanonSymAndCircuit n} (hU : VarsIn C U) :
    (projectCircuit U C).g = C.g ∧
    (projectCircuit U C).size ≤ C.size ∧
    (projectCircuit U C).maxWidth ≤ C.maxWidth ∧
    (projectCircuit U C).totalAbsWeight ≤ C.totalAbsWeight ∧
    (projectCircuit U C).maxWeight ≤ C.totalAbsWeight ∧
    exactSatCard (projectCircuit U C) = subcubeSatCard C U := by
  let raw : RawSymAndCircuit U.length :=
    ⟨C.g, C.w0, C.terms.map fun p => (projectRawTerm U p.1.lits, p.2)⟩
  have hnorm := normalizeCircuit_spec raw
  have heval_emb : ∀ f : Fin U.length → Bool,
      (projectCircuit U C).eval f = C.eval (embedAssign U f) := by
    intro f
    dsimp only [projectCircuit]
    rw [hnorm.2.1 f]
    dsimp only [RawSymAndCircuit.eval, raw, CanonSymAndCircuit.eval]
    congr 2
    clear hnorm
    have hgen : ∀ (xs : List (CanonTerm n × Int)),
        (∀ p ∈ xs, ∀ u : Fin n, p.1.memVar u = true → u ∈ U) →
        ((xs.map fun p => (projectRawTerm U p.1.lits, p.2)).map
          fun q => if evalRawTerm q.1 f then q.2 else 0).sum =
          evalWeightedSum xs (embedAssign U f) := by
      intro xs hxs
      induction xs with
      | nil => simp
      | cons q rest ih =>
          rcases q with ⟨t, wt⟩
          have hevt := evalRawTerm_project hnd t (hxs (t, wt) List.mem_cons_self) f
          simp only [List.map_cons, List.sum_cons, evalWeightedSum_cons, hevt, CanonTerm.eval]
          congr 1
          exact ih fun p hp => hxs p (List.mem_cons_of_mem _ hp)
    exact hgen C.terms hU
  have hwtot : (projectCircuit U C).totalAbsWeight ≤ C.totalAbsWeight := by
    refine hnorm.2.2.2.1.trans ?_
    have hsum : (raw.terms.map fun p => p.2.natAbs).sum = totalAbsList C.terms := by
      dsimp only [raw, totalAbsList]
      rw [List.map_map]
      rfl
    dsimp only [CanonSymAndCircuit.totalAbsWeight, raw]
    rw [hsum]
  have hmaxw : (projectCircuit U C).maxWidth ≤ C.maxWidth := by
    have hle_all : ∀ p ∈ (projectCircuit U C).terms, p.1.width ≤ C.maxWidth := by
      intro p hp
      obtain ⟨q, hq, _, _, _, hpw⟩ := hnorm.2.2.2.2 p hp
      simp only [raw, List.mem_map] at hq
      rcases hq with ⟨r, hr, rfl⟩
      dsimp only at hpw
      have h1 : (projectRawTerm U r.1.lits).length ≤ r.1.lits.length :=
        projectRawTerm_length_le U r.1.lits
      have h2 : r.1.width ≤ C.maxWidth := C.width_le_maxWidth hr
      exact hpw.trans (h1.trans h2)
    clear hnorm heval_emb hwtot
    dsimp only [CanonSymAndCircuit.maxWidth, maxWidthList]
    have hfold : ∀ (xs : List (CanonTerm U.length × Int)) (a : Nat),
        a ≤ C.maxWidth → (∀ p ∈ xs, p.1.width ≤ C.maxWidth) →
        xs.foldl (fun acc p => max acc p.1.width) a ≤ C.maxWidth := by
      intro xs
      induction xs with
      | nil => intro a ha _; exact ha
      | cons q tl ih =>
          intro a ha hqs
          rw [List.foldl_cons]
          exact ih _ (max_le ha (hqs q List.mem_cons_self))
            fun p hp => hqs p (List.mem_cons_of_mem _ hp)
    exact hfold _ 0 (Nat.zero_le _) hle_all
  refine ⟨rfl, hnorm.2.2.1.trans (by simp [raw, CanonSymAndCircuit.size]), hmaxw, hwtot,
    (projectCircuit U C).maxWeight_le_totalAbs.trans hwtot, ?_⟩
  obtain ⟨hfix, hre, her⟩ := embedAssign_spec hnd
  dsimp only [exactSatCard, subcubeSatCard]
  refine Finset.card_bij (fun f _ => embedAssign U f) ?_ ?_ ?_
  · intro f hf
    rw [Finset.mem_filter] at hf ⊢
    exact ⟨Finset.mem_univ _, hfix f, (heval_emb f).symm.trans hf.2⟩
  · intro f₁ _ f₂ _ h
    have hcon := congrArg (restrictAssign U) h
    simpa [hre f₁, hre f₂] using hcon
  · intro x hx
    rw [Finset.mem_filter] at hx
    refine ⟨restrictAssign U x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, her x hx.2.1⟩
    rw [heval_emb, her x hx.2.1]
    exact hx.2.2

end SubcubeSat

/-! ## Section 2: Sorted Dynamic Programming Table & Binary Search -/

section DPTable

private theorem int_compare_swap (a b : Int) : compare a b = (compare b a).swap := by
  cases h : compare a b
  · have hlt : a < b := compare_lt_iff_lt.mp h
    rw [compare_gt_iff_gt.mpr hlt]; rfl
  · have heq : a = b := compare_eq_iff_eq.mp h
    rw [compare_eq_iff_eq.mpr heq.symm]; rfl
  · have hgt : b < a := compare_gt_iff_gt.mp h
    rw [compare_lt_iff_lt.mpr hgt]; rfl

private theorem sparseWeightCmp_swap {n : Nat} (xs ys : List (CanonTerm n × Int)) :
    sparseWeightCmp xs ys = (sparseWeightCmp ys xs).swap := by
  induction xs generalizing ys with
  | nil =>
      cases ys with
      | nil => rfl
      | cons q _ =>
          rcases q with ⟨_, w⟩
          simp only [sparseWeightCmp]
          exact int_compare_swap 0 w
  | cons p xs ih =>
      rcases p with ⟨t₁, w₁⟩
      cases ys with
      | nil =>
          simp only [sparseWeightCmp]
          exact int_compare_swap w₁ 0
      | cons q ys =>
          rcases q with ⟨t₂, w₂⟩
          simp only [sparseWeightCmp]
          have hsw := canonTermCmp_swap t₁ t₂
          cases hc : canonTermCmp t₁ t₂ with
          | lt =>
              have hgt : canonTermCmp t₂ t₁ = .gt := by
                rw [hc] at hsw
                cases h2 : canonTermCmp t₂ t₁ <;> simp [h2, Ordering.swap] at hsw
                rfl
              rw [hgt]
              exact int_compare_swap w₁ 0
          | gt =>
              have hlt : canonTermCmp t₂ t₁ = .lt := by
                rw [hc] at hsw
                cases h2 : canonTermCmp t₂ t₁ <;> simp [h2, Ordering.swap] at hsw
                rfl
              rw [hlt]
              exact int_compare_swap 0 w₂
          | eq =>
              have heq : canonTermCmp t₂ t₁ = .eq := by
                rw [hc] at hsw
                cases h2 : canonTermCmp t₂ t₁ <;> simp [h2, Ordering.swap] at hsw
                rfl
              rw [heq]
              by_cases hw : w₁ = w₂
              · subst hw; simp [ih ys]
              · have hf1 : (w₁ == w₂) = false := beq_false_of_ne hw
                have hf2 : (w₂ == w₁) = false := beq_false_of_ne (Ne.symm hw)
                simp only [hf1, hf2, Bool.false_eq_true, ↓reduceIte]
                exact int_compare_swap w₁ w₂

/-- Antisymmetry `circuitCmp C₁ C₂ = (circuitCmp C₂ C₁).swap`. -/
theorem circuitCmp_swap {n : Nat} (C₁ C₂ : CanonSymAndCircuit n) :
    circuitCmp C₁ C₂ = (circuitCmp C₂ C₁).swap := by
  dsimp only [circuitCmp]
  cases h : compare C₁.w0 C₂.w0 with
  | lt =>
      have hgt : compare C₂.w0 C₁.w0 = .gt :=
        compare_gt_iff_gt.mpr (compare_lt_iff_lt.mp h)
      rw [hgt]; rfl
  | gt =>
      have hlt : compare C₂.w0 C₁.w0 = .lt :=
        compare_lt_iff_lt.mpr (compare_gt_iff_gt.mp h)
      rw [hlt]; rfl
  | eq =>
      have heq : compare C₂.w0 C₁.w0 = .eq :=
        compare_eq_iff_eq.mpr (compare_eq_iff_eq.mp h).symm
      rw [heq]
      exact sparseWeightCmp_swap C₁.terms C₂.terms

/-- Sorted DP table storing `(D, exactSatCard D)` for every canonical circuit `D` in
`g ∘ AND_k(n_dp, m_max, w_bound)` in strictly increasing `circuitCmp` order. -/
def buildDPTable (g : Int → Bool) (n_dp k w_bound : Nat) :
    Array (CanonSymAndCircuit n_dp × Nat) :=
  ((enumerateCircuits g n_dp k w_bound).map fun D => (D, dpBruteSatCount D)).toArray

/-- Exact size, membership, strict sorting, and exact-`#SAT` value invariant of
`buildDPTable`. -/
theorem buildDPTable_spec (g : Int → Bool) (n_dp k w_bound : Nat) :
    (buildDPTable g n_dp k w_bound).size = (enumerateCircuits g n_dp k w_bound).length ∧
    (buildDPTable g n_dp k w_bound).toList.Pairwise (fun a b => circuitCmp a.1 b.1 = .lt) ∧
    (∀ p ∈ (buildDPTable g n_dp k w_bound).toList, p.1.g = g ∧ p.2 = exactSatCard p.1) ∧
    (∀ D : CanonSymAndCircuit n_dp, D.g = g → D.maxWidth ≤ k → D.maxWeight ≤ w_bound →
      (D, exactSatCard D) ∈ (buildDPTable g n_dp k w_bound).toList) := by
  have hsp := enumerateCircuits_spec g n_dp k w_bound
  dsimp only [buildDPTable]
  refine ⟨by simp, ?_, ?_, ?_⟩
  · rw [List.pairwise_map]
    exact hsp.2.2.1.imp fun {a b} hab => hab
  · intro p hp
    rw [List.mem_map] at hp
    rcases hp with ⟨D, hD, rfl⟩
    exact ⟨(hsp.1 D hD).1, dpBruteSatCount_eq_exactSatCard D⟩
  · intro D hg hwk hww
    rw [List.mem_map]
    exact ⟨D, hsp.2.1 D hg hwk hww, Prod.ext rfl (dpBruteSatCount_eq_exactSatCard D)⟩

/-- Binary search loop on sorted `arr` in `[lo, hi)`, returning `(result, comparisonCount)`. -/
def binarySearchLoop {d : Nat} (arr : Array (CanonSymAndCircuit d × Nat))
    (target : CanonSymAndCircuit d) (lo hi : Nat) (hhi : hi ≤ arr.size) : Option Nat × Nat :=
  if hlt : lo < hi then
    let mid := (lo + hi) / 2
    have hmid : mid < arr.size := Nat.lt_of_lt_of_le (by omega) hhi
    match circuitCmp arr[mid].1 target with
    | .eq => (some arr[mid].2, 1)
    | .lt =>
        let res := binarySearchLoop arr target (mid + 1) hi hhi
        (res.1, res.2 + 1)
    | .gt =>
        let res := binarySearchLoop arr target lo mid (by omega)
        (res.1, res.2 + 1)
  else (none, 0)
termination_by hi - lo

/-- Binary search in sorted DP table `arr` returning `(result, comparisonCount)`. -/
def binarySearchDP {d : Nat} (arr : Array (CanonSymAndCircuit d × Nat))
    (target : CanonSymAndCircuit d) : Option Nat × Nat :=
  binarySearchLoop arr target 0 arr.size le_rfl

private theorem pairwise_getElem_lt {n : Nat} {arr : Array (CanonSymAndCircuit n × Nat)}
    (hpw : arr.toList.Pairwise (fun a b => circuitCmp a.1 b.1 = .lt))
    {i j : Nat} (hi : i < arr.size) (hj : j < arr.size) (hij : i < j) :
    circuitCmp arr[i].1 arr[j].1 = .lt := by
  have h1 := List.pairwise_iff_getElem.mp hpw i j (by simpa using hi) (by simpa using hj) hij
  simpa using h1

private theorem clog2_succ_div2 {m : Nat} (hm : 1 ≤ m) :
    Nat.clog 2 (m + 1) = Nat.clog 2 (m / 2 + 1) + 1 := by
  have hm2 : 1 < m + 1 := by omega
  rw [Nat.clog_of_one_lt (by decide) hm2]
  have hdiv : (m + 1 + 2 - 1) / 2 = m / 2 + 1 := by omega
  rw [hdiv]

/-- Correctness and exact `≤ ⌈log₂(|arr| + 1)⌉` comparison bound for `binarySearchDP`. -/
theorem binarySearchDP_spec {d : Nat} {g : Int → Bool}
    (arr : Array (CanonSymAndCircuit d × Nat)) (target : CanonSymAndCircuit d)
    (hpw : arr.toList.Pairwise (fun a b => circuitCmp a.1 b.1 = .lt))
    (hg : ∀ p ∈ arr.toList, p.1.g = g) (htg : target.g = g)
    (hmem : ∃ c : Nat, (target, c) ∈ arr.toList) :
    (∃ c, (target, c) ∈ arr.toList ∧ (binarySearchDP arr target).1 = some c) ∧
    (binarySearchDP arr target).2 ≤ Nat.clog 2 (arr.size + 1) := by
  rcases hmem with ⟨c, hc⟩
  obtain ⟨k0, hk0_lt, hk0_eq⟩ := Array.mem_iff_getElem.mp (by simpa using hc)
  have hloop : ∀ (lo hi : Nat) (hhi : hi ≤ arr.size),
      lo ≤ k0 → k0 < hi →
      (binarySearchLoop arr target lo hi hhi).1 = some c ∧
      (binarySearchLoop arr target lo hi hhi).2 ≤ Nat.clog 2 (hi - lo + 1) := by
    intro lo hi hhi hlo hkhi
    have hmeasure : ∀ (m lo hi : Nat) (hhi : hi ≤ arr.size),
        hi - lo ≤ m → lo ≤ k0 → k0 < hi →
        (binarySearchLoop arr target lo hi hhi).1 = some c ∧
        (binarySearchLoop arr target lo hi hhi).2 ≤ Nat.clog 2 (hi - lo + 1) := by
      intro m
      induction m with
      | zero =>
          intro lo hi _ hm hlo hkhi
          omega
      | succ m ih =>
          intro lo hi hhi hm hlo hkhi
          have hlt : lo < hi := Nat.lt_of_le_of_lt hlo hkhi
          rw [binarySearchLoop]
          simp only [hlt, ↓reduceDIte]
          set mid := (lo + hi) / 2
          have hmid_lo : lo ≤ mid := by dsimp only [mid]; omega
          have hmid_hi : mid < hi := by dsimp only [mid]; omega
          have hmid_sz : mid < arr.size := Nat.lt_of_lt_of_le hmid_hi hhi
          have hmid_g : arr[mid].1.g = target.g := by
            rw [htg]; exact hg arr[mid] (by simp [Array.getElem_mem hmid_sz])
          have hd1 : 1 ≤ hi - lo := by omega
          have hclog : Nat.clog 2 (hi - lo + 1) = Nat.clog 2 ((hi - lo) / 2 + 1) + 1 :=
            clog2_succ_div2 hd1
          cases hcmp : circuitCmp arr[mid].1 target with
          | eq =>
              dsimp only
              have heq_D : arr[mid].1 = target := (circuitCmp_eq_iff hmid_g).mp hcmp
              have hk_eq : k0 = mid := by
                by_contra hne
                cases Nat.lt_or_gt_of_ne hne with
                | inl hkm =>
                    have hlt_pw := pairwise_getElem_lt hpw hk0_lt hmid_sz hkm
                    rw [hk0_eq, heq_D, (circuitCmp_eq_iff rfl).mpr rfl] at hlt_pw
                    cases hlt_pw
                | inr hmk =>
                    have hlt_pw := pairwise_getElem_lt hpw hmid_sz hk0_lt hmk
                    rw [hk0_eq, heq_D, (circuitCmp_eq_iff rfl).mpr rfl] at hlt_pw
                    cases hlt_pw
              subst hk_eq
              have hval : arr[mid].2 = c := congrArg Prod.snd hk0_eq
              rw [hval]
              refine ⟨rfl, ?_⟩
              have h1 : 1 ≤ Nat.clog 2 (hi - lo + 1) := by
                rw [hclog]; exact Nat.le_add_left _ _
              exact h1
          | lt =>
              dsimp only
              have hk_gt : mid + 1 ≤ k0 := by
                by_contra hle
                have hkm : k0 ≤ mid := Nat.le_of_not_lt hle
                rcases Nat.eq_or_lt_of_le hkm with rfl | hlt_km
                · rw [hk0_eq, (circuitCmp_eq_iff rfl).mpr rfl] at hcmp; cases hcmp
                · have hlt_pw := pairwise_getElem_lt hpw hk0_lt hmid_sz hlt_km
                  rw [hk0_eq] at hlt_pw
                  have hsw := circuitCmp_swap target arr[mid].1
                  rw [hlt_pw, hcmp] at hsw
                  simp only [Ordering.swap] at hsw
                  cases hsw
              have hih := ih (mid + 1) hi hhi (by dsimp only [mid]; omega) hk_gt hkhi
              refine ⟨hih.1, ?_⟩
              have hmono : Nat.clog 2 (hi - (mid + 1) + 1) ≤ Nat.clog 2 ((hi - lo) / 2 + 1) :=
                Nat.clog_mono_right 2 (by dsimp only [mid]; omega)
              rw [hclog]
              exact Nat.succ_le_succ (Nat.le_trans hih.2 hmono)
          | gt =>
              dsimp only
              have hk_lt : k0 < mid := by
                by_contra hge
                have hmk : mid ≤ k0 := Nat.le_of_not_lt hge
                rcases Nat.eq_or_lt_of_le hmk with rfl | hlt_mk
                · rw [hk0_eq, (circuitCmp_eq_iff rfl).mpr rfl] at hcmp; cases hcmp
                · have hlt_pw := pairwise_getElem_lt hpw hmid_sz hk0_lt hlt_mk
                  rw [hk0_eq] at hlt_pw
                  rw [hlt_pw] at hcmp; cases hcmp
              have hih := ih lo mid (by omega) (by dsimp only [mid]; omega) hlo hk_lt
              refine ⟨hih.1, ?_⟩
              have hmono : Nat.clog 2 (mid - lo + 1) ≤ Nat.clog 2 ((hi - lo) / 2 + 1) :=
                Nat.clog_mono_right 2 (by dsimp only [mid]; omega)
              rw [hclog]
              exact Nat.succ_le_succ (Nat.le_trans hih.2 hmono)
    exact hmeasure (hi - lo) lo hi hhi le_rfl hlo hkhi
  obtain ⟨hres, hsteps⟩ := hloop 0 arr.size le_rfl (Nat.zero_le _) hk0_lt
  refine ⟨⟨c, hc, ?_⟩, ?_⟩
  · simpa [binarySearchDP] using hres
  · simpa [binarySearchDP] using hsteps

end DPTable

/-! ## Section 3: Executable `Algorithm 1` & Parameter Schedule (`chooseDPDim`) -/

section Algorithm1

/-- Table size exponent bound `(k + 1) · (2d)^k · B` matching `Fact 3.2`. -/
def dpTableCost (B k d : Nat) : Nat :=
  (k + 1) * (2 * d) ^ k * B

/-- Find the largest `d ≤ fuel` with `dpTableCost B k d ≤ n / 2`. -/
def findMaxDP (n B k : Nat) : Nat → Nat
  | 0 => 0
  | d + 1 => if dpTableCost B k (d + 1) ≤ n / 2 then d + 1 else findMaxDP n B k d

/-- DP table variable count `n_dp = chooseDPDim n B k` (`≤ n`) for `Theorem 3.1`. -/
def chooseDPDim (n B k : Nat) : Nat :=
  findMaxDP n B k n

/-- Properties of `findMaxDP`: `d ≤ fuel`, `dpTableCost ≤ n / 2` for `1 ≤ k`, and
optimality against `d + 1` when `d < fuel`. -/
theorem findMaxDP_spec (n B k fuel : Nat) (hk : 1 ≤ k) :
    findMaxDP n B k fuel ≤ fuel ∧
    dpTableCost B k (findMaxDP n B k fuel) ≤ n / 2 ∧
    (findMaxDP n B k fuel < fuel → n / 2 < dpTableCost B k (findMaxDP n B k fuel + 1)) := by
  induction fuel with
  | zero =>
      simp [findMaxDP, dpTableCost, Nat.zero_pow hk]
  | succ d ih =>
      dsimp only [findMaxDP]
      split_ifs with hok
      · refine ⟨le_rfl, hok, fun hlt => absurd hlt (Nat.lt_irrefl _)⟩
      · refine ⟨ih.1.trans (Nat.le_succ d), ih.2.1, fun hlt => ?_⟩
        by_cases hfull : findMaxDP n B k d = d
        · rw [hfull]; exact Nat.lt_of_not_le hok
        · exact ih.2.2 (Nat.lt_of_le_of_ne ih.1 hfull)

/-- Explicit upper bound `8 · chooseDPDim n B k ≤ n` for `1 ≤ k` and `1 ≤ B`. -/
theorem chooseDPDim_le_div8 {n B k : Nat} (hk : 1 ≤ k) (hB : 1 ≤ B) :
    8 * chooseDPDim n B k ≤ n := by
  have hcost := (findMaxDP_spec n B k n hk).2.1
  dsimp only [chooseDPDim] at *
  set d := findMaxDP n B k n
  have h4d : 4 * d ≤ dpTableCost B k d := by
    have hpow : 2 * d ≤ (2 * d) ^ k := Nat.le_self_pow (by omega) (2 * d)
    have hk2 : 2 ≤ k + 1 := by omega
    calc 4 * d = 2 * (2 * d) * 1 := by ring
      _ ≤ (k + 1) * (2 * d) ^ k * B :=
          Nat.mul_le_mul (Nat.mul_le_mul hk2 hpow) hB
  omega

/-- Combined Step 1 + Step 2 exponent inequality: `dpTableCost B k n_dp + n_dp ≤ n - n_dp`. -/
theorem chooseDPDim_table_plus_brute_le {n B k : Nat} (hk : 1 ≤ k) (hB : 1 ≤ B) :
    dpTableCost B k (chooseDPDim n B k) + chooseDPDim n B k ≤ n - chooseDPDim n B k := by
  have hcost := (findMaxDP_spec n B k n hk).2.1
  have h8 := chooseDPDim_le_div8 (n := n) hk hB
  dsimp only [chooseDPDim] at *
  omega

/-- Under threshold `(k + 1) · 2^{k+1} · B ≤ n`, `chooseDPDim n B k` is positive and satisfies
`n < (k + 1) · 2^{k+1} · B · (2 · chooseDPDim n B k)^k`. -/
theorem chooseDPDim_lower_nat {n B k : Nat} (hk : 1 ≤ k) (hB : 1 ≤ B)
    (hth : (k + 1) * 2 ^ (k + 1) * B ≤ n) :
    1 ≤ chooseDPDim n B k ∧
    n < (k + 1) * 2 ^ (k + 1) * B * (2 * chooseDPDim n B k) ^ k := by
  have hsp := findMaxDP_spec n B k n hk
  dsimp only [chooseDPDim] at *
  set d := findMaxDP n B k n
  have hcost1 : dpTableCost B k 1 ≤ n / 2 := by
    dsimp only [dpTableCost]
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
    have hmul : (k + 1) * (2 * 1) ^ k * B * 2 = (k + 1) * 2 ^ (k + 1) * B := by
      simp [hpow]; ring
    omega
  have hd1 : 1 ≤ d := by
    by_contra hd0
    have hdz : d = 0 := by omega
    have h1n : 1 ≤ n := by
      have : 4 ≤ (k + 1) * 2 ^ (k + 1) * B := by
        have hp : 2 ^ 2 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        have h4 : 4 ≤ 2 ^ (k + 1) := by simpa using hp
        calc 4 ≤ 2 ^ (k + 1) := h4
          _ ≤ (k + 1) * 2 ^ (k + 1) := Nat.le_mul_of_pos_left _ (by omega)
          _ ≤ (k + 1) * 2 ^ (k + 1) * B := Nat.le_mul_of_pos_right _ hB
      omega
    have hlt_n : d < n := by rw [hdz]; exact h1n
    have hgt := hsp.2.2 hlt_n
    rw [hdz, zero_add] at hgt
    omega
  have h8 := chooseDPDim_le_div8 (n := n) hk hB
  have hlt_n : d < n := by
    have hpos : 0 < d := hd1
    dsimp only [chooseDPDim] at h8
    omega
  have hgt := hsp.2.2 hlt_n
  dsimp only [dpTableCost] at hgt
  have hpow_le : (2 * (d + 1)) ^ k ≤ 2 ^ k * (2 * d) ^ k := by
    rw [← Nat.mul_pow]
    exact Nat.pow_le_pow_left (by omega) k
  have h2pow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
  have hmul : (k + 1) * (2 * (d + 1)) ^ k * B ≤ (k + 1) * 2 ^ k * B * (2 * d) ^ k := by
    calc (k + 1) * (2 * (d + 1)) ^ k * B
        ≤ (k + 1) * (2 ^ k * (2 * d) ^ k) * B :=
            Nat.mul_le_mul_right B (Nat.mul_le_mul_left (k + 1) hpow_le)
      _ = (k + 1) * 2 ^ k * B * (2 * d) ^ k := by ring
  refine ⟨hd1, ?_⟩
  calc n < 2 * (n / 2 + 1) := by omega
    _ ≤ 2 * ((k + 1) * 2 ^ k * B * (2 * d) ^ k) := by omega
    _ = (k + 1) * (2 * 2 ^ k) * B * (2 * d) ^ k := by ring
    _ = (k + 1) * 2 ^ (k + 1) * B * (2 * d) ^ k := by rw [← h2pow]

/-- Explicit real-number lower bound matching `Theorem 3.1`:
`n_dp ≥ (1 / 16) · (n / ((k + 1) · 2^{k+1} · B))^{1/k}` (and indeed `1 / 2`). -/
theorem chooseDPDim_lower_real {n B k : Nat} (hk : 1 ≤ k) (hB : 1 ≤ B)
    (hth : (k + 1) * 2 ^ (k + 1) * B ≤ n) :
    (1 / 16 : ℝ) * ((n : ℝ) / ((k + 1 : ℝ) * (2 ^ (k + 1) : ℝ) * (B : ℝ))) ^ (1 / (k : ℝ)) ≤
      (chooseDPDim n B k : ℝ) := by
  obtain ⟨hd1, hlt⟩ := chooseDPDim_lower_nat hk hB hth
  let D : ℝ := (k + 1 : ℝ) * (2 ^ (k + 1) : ℝ) * (B : ℝ)
  have hD_pos : 0 < D := by positivity
  have hn_lt : (n : ℝ) < D * (2 * (chooseDPDim n B k : ℝ)) ^ (k : ℝ) := by
    have hr : (n : ℝ) < ((k + 1 : ℝ) * (2 : ℝ) ^ (k + 1) * (B : ℝ)) *
        (2 * (chooseDPDim n B k : ℝ)) ^ k := by exact_mod_cast hlt
    simpa [D] using hr
  have hdiv_lt : (n : ℝ) / D ≤ (2 * (chooseDPDim n B k : ℝ)) ^ (k : ℝ) :=
    (div_le_iff₀ hD_pos).mpr (by rw [mul_comm]; exact le_of_lt hn_lt)
  have hbase_nn : 0 ≤ (n : ℝ) / D := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk_inv_nn : 0 ≤ 1 / (k : ℝ) := by positivity
  have hrpow := Real.rpow_le_rpow hbase_nn hdiv_lt hk_inv_nn
  have h2d_pos : 0 ≤ 2 * (chooseDPDim n B k : ℝ) := by positivity
  rw [← Real.rpow_mul h2d_pos, mul_one_div_cancel (ne_of_gt hk_pos), Real.rpow_one] at hrpow
  have hhalf : (1 / 2 : ℝ) * ((n : ℝ) / D) ^ (1 / (k : ℝ)) ≤ (chooseDPDim n B k : ℝ) := by
    linarith
  have hr_nn : 0 ≤ ((n : ℝ) / D) ^ (1 / (k : ℝ)) := Real.rpow_nonneg hbase_nn _
  calc (1 / 16 : ℝ) * ((n : ℝ) / D) ^ (1 / (k : ℝ))
      ≤ (1 / 2 : ℝ) * ((n : ℝ) / D) ^ (1 / (k : ℝ)) := by nlinarith
    _ ≤ (chooseDPDim n B k : ℝ) := hhalf

/-- Reindex `CanonSymAndCircuit m` onto `CanonSymAndCircuit n_dp` along `hm : m = n_dp`. -/
def castCanonCircuit {m n_dp : Nat} (hm : m = n_dp) (C : CanonSymAndCircuit m) :
    CanonSymAndCircuit n_dp :=
  hm ▸ C

/-- Exact `#SAT` preservation under `castCanonCircuit`. -/
theorem exactSatCard_castCanonCircuit {m n_dp : Nat} (hm : m = n_dp) (C : CanonSymAndCircuit m) :
    exactSatCard (castCanonCircuit hm C) = exactSatCard C := by
  subst hm; rfl

private theorem castCanonCircuit_g {m n_dp : Nat} (hm : m = n_dp) (C : CanonSymAndCircuit m) :
    (castCanonCircuit hm C).g = C.g := by subst hm; rfl

private theorem castCanonCircuit_maxWidth {m n_dp : Nat} (hm : m = n_dp)
    (C : CanonSymAndCircuit m) : (castCanonCircuit hm C).maxWidth = C.maxWidth := by
  subst hm; rfl

private theorem castCanonCircuit_maxWeight {m n_dp : Nat} (hm : m = n_dp)
    (C : CanonSymAndCircuit m) : (castCanonCircuit hm C).maxWeight = C.maxWeight := by
  subst hm; rfl

/-- Clean executable `Algorithm 1` core over variable list `V` using prebuilt `table` of
dimension `n_dp`. -/
def algorithm1Slice {n n_dp : Nat} (table : Array (CanonSymAndCircuit n_dp × Nat))
    (C : CanonSymAndCircuit n) (V : List (Fin n)) (k_bound : Nat) : Nat :=
  if k_bound == 0 then
    if C.g C.w0 then 2 ^ V.length else 0
  else if n_dp = 0 ∨ V.length < n_dp then
    dpBruteOnVars C V
  else
    let V_outer := V.take (V.length - n_dp)
    let V_dp := V.drop (V.length - n_dp)
    sumOverVars
      (fun D U =>
        if hU : U.length = n_dp then
          (binarySearchDP table (castCanonCircuit hU (projectCircuit U D))).1.getD 0
        else 0)
      C V_outer V_dp

/-- Self-contained `Algorithm 1` runner building the table of dimension `n_dp` on `V` (`[SSTT-E4]`
safe on `k = 0` and `n_dp = 0`). -/
def algorithm1OnSlice {n : Nat} (C : CanonSymAndCircuit n) (V : List (Fin n))
    (n_dp k_bound w_bound : Nat) : Nat :=
  if k_bound == 0 then
    if C.g C.w0 then 2 ^ V.length else 0
  else if n_dp == 0 then
    dpBruteOnVars C V
  else
    let table := buildDPTable C.g n_dp k_bound w_bound
    algorithm1Slice table C V k_bound

/-- Top-level `Algorithm 1` for `C : CanonSymAndCircuit n` in `g ∘ AND_k(n, m, w)`. -/
def algorithm1 {n : Nat} (C : CanonSymAndCircuit n) (m k w : Nat) : Nat :=
  let w_bound := (m + 1) * w
  let B := Nat.clog 2 (2 * w_bound + 1) + 1
  let n_dp := chooseDPDim n B k
  algorithm1OnSlice C (List.finRange n) n_dp k w_bound

/-- Membership-checked `Algorithm 1` matching `Fig. 1 Line 01` (`none` when
`C ∉ SYM ◦ AND_k(n, m, w)`). -/
def algorithm1Checked {n : Nat} (C : CanonSymAndCircuit n) (m k w : Nat) : Option Nat :=
  if C.size ≤ m ∧ C.maxWidth ≤ k ∧ C.maxWeight ≤ w then
    some (algorithm1 C m k w)
  else none

/-- Exactness of `algorithm1Slice` given a sound DP table covering `(k_bound, w_bound)`. -/
theorem algorithm1Slice_eq_subcubeSatCard {n n_dp : Nat}
    (table : Array (CanonSymAndCircuit n_dp × Nat)) (C : CanonSymAndCircuit n)
    (V : List (Fin n)) (k_bound w_bound : Nat) (hnd : V.Nodup) (hV : VarsIn C V)
    (hC_w : C.maxWidth ≤ k_bound) (hC_wt : C.totalAbsWeight ≤ w_bound)
    (hpw : table.toList.Pairwise (fun a b => circuitCmp a.1 b.1 = .lt))
    (ht_val : ∀ p ∈ table.toList, p.1.g = C.g ∧ p.2 = exactSatCard p.1)
    (ht_mem : ∀ D : CanonSymAndCircuit n_dp, D.g = C.g → D.maxWidth ≤ k_bound →
      D.maxWeight ≤ w_bound → (D, exactSatCard D) ∈ table.toList) :
    algorithm1Slice table C V k_bound = subcubeSatCard C V := by
  dsimp only [algorithm1Slice]
  by_cases hk0 : k_bound = 0
  · subst hk0
    have hw0 : C.maxWidth = 0 := Nat.le_zero.mp hC_w
    simp only [beq_self_eq_true, ↓reduceIte]
    exact (subcubeSatCard_of_maxWidth_zero hnd hw0).symm
  · have hkf : (k_bound == 0) = false := beq_false_of_ne hk0
    simp only [hkf, Bool.false_eq_true, ↓reduceIte]
    split_ifs with hguard
    · exact dpBruteOnVars_eq_subcubeSatCard C V hnd hV
    · have hndp_pos : n_dp ≤ V.length := by omega
      let V_outer := V.take (V.length - n_dp)
      let V_dp := V.drop (V.length - n_dp)
      have hsplit_eq : V_outer ++ V_dp = V := List.take_append_drop _ _
      have hnd_split : (V_outer ++ V_dp).Nodup := hsplit_eq.symm ▸ hnd
      have hnd_dp : V_dp.Nodup := (List.nodup_append.mp hnd_split).2.1
      have hlen_dp : V_dp.length = n_dp := by
        dsimp only [V_dp]; rw [List.length_drop]; omega
      have hV_split : VarsIn C (V_outer ++ V_dp) := hsplit_eq.symm ▸ hV
      let Inv : CanonSymAndCircuit n → Prop :=
        fun D => D.g = C.g ∧ D.maxWidth ≤ k_bound ∧ D.totalAbsWeight ≤ w_bound
      have hInv0 : Inv C := ⟨rfl, hC_w, hC_wt⟩
      have hInvStep : ∀ D v b, Inv D → Inv (restrictCircuitVar D v b) :=
        fun D v b ⟨hg, hw, hwt⟩ =>
          let hsp := restrictCircuitVar_spec D v b
          ⟨hsp.1.trans hg, hsp.2.2.2.1.trans hw, hsp.2.2.2.2.1.trans hwt⟩
      have hsum := sumOverVars_eq_subcubeSatCard
        (fun D U => if hU : U.length = n_dp then
          (binarySearchDP table (castCanonCircuit hU (projectCircuit U D))).1.getD 0 else 0)
        C V_outer V_dp hnd_split hInv0 hInvStep
        (fun D ⟨hgD, hwD, hwtD⟩ hDV => by
          simp only [hlen_dp, ↓reduceDIte]
          have hpj := projectCircuit_spec hnd_dp hDV
          let target := castCanonCircuit hlen_dp (projectCircuit V_dp D)
          have htg : target.g = C.g := by
            rw [castCanonCircuit_g, hpj.1, hgD]
          have htw : target.maxWidth ≤ k_bound := by
            rw [castCanonCircuit_maxWidth]; exact hpj.2.2.1.trans hwD
          have htwt : target.maxWeight ≤ w_bound := by
            rw [castCanonCircuit_maxWeight]; exact hpj.2.2.2.2.1.trans hwtD
          have hmem_t := ht_mem target htg htw htwt
          obtain ⟨⟨c, hc_mem, hc_res⟩, _⟩ :=
            binarySearchDP_spec table target hpw (fun p hp => (ht_val p hp).1) htg ⟨_, hmem_t⟩
          have hc_eq : c = exactSatCard target := by
            have h1 := (ht_val (target, c) hc_mem).2
            simpa using h1
          rw [hc_res, hc_eq, Option.getD_some, exactSatCard_castCanonCircuit, hpj.2.2.2.2.2])
        hV_split
      rw [hsum, hsplit_eq]

/-- Exactness of `algorithm1OnSlice` on any duplicate-free slice `V` covering `C`. -/
theorem algorithm1OnSlice_eq_subcubeSatCard {n : Nat} (C : CanonSymAndCircuit n)
    (V : List (Fin n)) (n_dp k_bound w_bound : Nat) (hnd : V.Nodup) (hV : VarsIn C V)
    (hC_w : C.maxWidth ≤ k_bound) (hC_wt : C.totalAbsWeight ≤ w_bound) :
    algorithm1OnSlice C V n_dp k_bound w_bound = subcubeSatCard C V := by
  dsimp only [algorithm1OnSlice]
  by_cases hk0 : k_bound = 0
  · subst hk0
    have hw0 : C.maxWidth = 0 := Nat.le_zero.mp hC_w
    simp only [beq_self_eq_true, ↓reduceIte]
    exact (subcubeSatCard_of_maxWidth_zero hnd hw0).symm
  · have hkf : (k_bound == 0) = false := beq_false_of_ne hk0
    simp only [hkf, Bool.false_eq_true, ↓reduceIte]
    by_cases h0 : n_dp = 0
    · subst h0; simp only [beq_self_eq_true, ↓reduceIte]
      exact dpBruteOnVars_eq_subcubeSatCard C V hnd hV
    · have hf0 : (n_dp == 0) = false := beq_false_of_ne h0
      simp only [hf0, Bool.false_eq_true, ↓reduceIte]
      have htb := buildDPTable_spec C.g n_dp k_bound w_bound
      exact algorithm1Slice_eq_subcubeSatCard (buildDPTable C.g n_dp k_bound w_bound) C V
        k_bound w_bound hnd hV hC_w hC_wt htb.2.1 htb.2.2.1 htb.2.2.2

/-- Exact `#SAT` correctness of `algorithm1` and `algorithm1Checked` on `g ∘ AND_k(n, m, w)`. -/
theorem algorithm1_eq_exactSatCard {n k m w : Nat} {g : Int → Bool}
    {C : CanonSymAndCircuit n} (hC : InSymAndClass g k m w C) :
    algorithm1 C m k w = exactSatCard C ∧
    algorithm1Checked C m k w = some (exactSatCard C) := by
  have hwt : C.totalAbsWeight ≤ (m + 1) * w :=
    C.totalAbsWeight_le.trans (Nat.mul_le_mul (Nat.succ_le_succ hC.2.1) hC.2.2.2)
  have h1 : algorithm1 C m k w = exactSatCard C := by
    dsimp only [algorithm1]
    rw [algorithm1OnSlice_eq_subcubeSatCard C (List.finRange n) _ k ((m + 1) * w)
        (List.nodup_finRange n) (varsIn_finRange C) hC.2.2.1 hwt,
      subcubeSatCard_finRange]
  refine ⟨h1, ?_⟩
  simp only [algorithm1Checked, hC.2.1, hC.2.2.1, hC.2.2.2, and_self, ↓reduceIte, h1]

end Algorithm1

/-! ## Section 4: Deterministic Complexity & `Theorem 3.1` (`MFCS Theorem 6`) -/

section Theorem31

/-- Canonical DP table size for `(n_dp, k, w_bound)` (independent of top predicate `g`). -/
def alg1TableSize (n_dp k w_bound : Nat) : Nat :=
  (enumerateCircuits (fun _ => false) n_dp k w_bound).length

/-- `(enumerateCircuits g n_dp k w_bound).length` matches `alg1TableSize n_dp k w_bound` for every
`g : Int → Bool`. -/
theorem enumerateCircuits_length_eq_alg1TableSize (g : Int → Bool) (n_dp k w_bound : Nat) :
    (enumerateCircuits g n_dp k w_bound).length = alg1TableSize n_dp k w_bound := by
  dsimp only [alg1TableSize]
  rw [(enumerateCircuits_spec g n_dp k w_bound).2.2.2,
    (enumerateCircuits_spec (fun _ => false) n_dp k w_bound).2.2.2]

/-- Explicit operation counter for `Algorithm 1` over `n_vars` variables, DP dimension `n_dp`,
circuit evaluation cost `evalCost`, and DP table size `tableLen`. -/
def alg1Ops (n_vars n_dp evalCost tableLen : Nat) : Nat :=
  if n_dp == 0 then 2 ^ n_vars * evalCost
  else tableLen * 2 ^ n_dp * evalCost +
    2 ^ (n_vars - n_dp) * (Nat.clog 2 (tableLen + 1) + 1) * evalCost

/-- Under `1 ≤ n_dp ∨ k = 0` and `(k + 1) · (2 * n_dp)^k · B ≤ cap`, `alg1TableSize n_dp k w_bound
≤ 2 ^ cap` whenever `Nat.clog 2 (2 * w_bound + 1) ≤ B`. -/
theorem alg1TableSize_le_two_pow {n_dp k w_bound B cap : Nat} (hnk : 1 ≤ n_dp ∨ k = 0)
    (hB : Nat.clog 2 (2 * w_bound + 1) ≤ B)
    (hcap : (k + 1) * (2 * n_dp) ^ k * B ≤ cap) :
    alg1TableSize n_dp k w_bound ≤ 2 ^ cap := by
  dsimp only [alg1TableSize]
  have hf32 := (fact3_2_class_card_le (fun _ => false) hnk (w := w_bound)).2
  have hexp : (k + 1) * (2 * n_dp) ^ k * Nat.clog 2 (2 * w_bound + 1) ≤ cap :=
    (Nat.mul_le_mul_left _ hB).trans hcap
  exact hf32.trans (Nat.pow_le_pow_right (by decide) hexp)

/-- Explicit `2^{n_vars - n_dp}` complexity bound for `Algorithm 1` under `chooseDPDim`. -/
theorem alg1Ops_le_chooseDPDim {n_vars k w_bound evalCost : Nat} (hk : 1 ≤ k) :
    let B := Nat.clog 2 (2 * w_bound + 1) + 1
    let n_dp := chooseDPDim n_vars B k
    let tableLen := if n_dp == 0 then 1 else alg1TableSize n_dp k w_bound
    tableLen ≤ 2 ^ (n_vars / 2) ∧
    alg1Ops n_vars n_dp evalCost tableLen ≤ (n_vars / 2 + 3) * evalCost * 2 ^ (n_vars - n_dp) := by
  intro B n_dp tableLen
  have hB1 : 1 ≤ B := by dsimp only [B]; omega
  have hBlog : Nat.clog 2 (2 * w_bound + 1) ≤ B := by dsimp only [B]; omega
  have hsp := findMaxDP_spec n_vars B k n_vars hk
  have hcomb := chooseDPDim_table_plus_brute_le hk hB1 (n := n_vars)
  dsimp only [n_dp]
  by_cases h0 : n_dp = 0
  · have hndp0 : chooseDPDim n_vars B k = 0 := h0
    have htl : tableLen = 1 := by simp [tableLen, n_dp, hndp0]
    have hops : alg1Ops n_vars (chooseDPDim n_vars B k) evalCost tableLen =
        2 ^ n_vars * evalCost := by simp [alg1Ops, hndp0]
    refine ⟨htl ▸ Nat.one_le_pow _ 2 (by decide), ?_⟩
    rw [hops, hndp0, Nat.sub_zero]
    have h1 : 1 ≤ n_vars / 2 + 3 := by omega
    calc 2 ^ n_vars * evalCost = 1 * evalCost * 2 ^ n_vars := by ring
      _ ≤ (n_vars / 2 + 3) * evalCost * 2 ^ n_vars :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right evalCost h1)
  · have hndp_ne : chooseDPDim n_vars B k ≠ 0 := h0
    have hpos : 1 ≤ chooseDPDim n_vars B k := Nat.pos_of_ne_zero hndp_ne
    have hf0 : (chooseDPDim n_vars B k == 0) = false := beq_false_of_ne hndp_ne
    have htl : tableLen = alg1TableSize (chooseDPDim n_vars B k) k w_bound := by
      simp [tableLen, n_dp, hf0]
    have hcost : dpTableCost B k (chooseDPDim n_vars B k) ≤ n_vars / 2 := hsp.2.1
    have htbl_le : tableLen ≤ 2 ^ (n_vars / 2) := by
      rw [htl]
      exact alg1TableSize_le_two_pow (Or.inl hpos) hBlog hcost
    refine ⟨htbl_le, ?_⟩
    dsimp only [alg1Ops]
    rw [hf0]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hstep1 : tableLen * 2 ^ chooseDPDim n_vars B k ≤
        2 ^ (n_vars - chooseDPDim n_vars B k) := by
      have htb_c : tableLen ≤ 2 ^ dpTableCost B k (chooseDPDim n_vars B k) := by
        rw [htl]
        exact alg1TableSize_le_two_pow (Or.inl hpos) hBlog le_rfl
      calc tableLen * 2 ^ chooseDPDim n_vars B k
          ≤ 2 ^ dpTableCost B k (chooseDPDim n_vars B k) * 2 ^ chooseDPDim n_vars B k :=
              Nat.mul_le_mul_right _ htb_c
        _ = 2 ^ (dpTableCost B k (chooseDPDim n_vars B k) + chooseDPDim n_vars B k) :=
              (pow_add 2 _ _).symm
        _ ≤ 2 ^ (n_vars - chooseDPDim n_vars B k) :=
              Nat.pow_le_pow_right (by decide) hcomb
    have hclog_le : Nat.clog 2 (tableLen + 1) ≤ n_vars / 2 + 1 := by
      have hp1 : tableLen + 1 ≤ 2 ^ (n_vars / 2 + 1) := by
        have hpow : 2 ^ (n_vars / 2 + 1) = 2 ^ (n_vars / 2) + 2 ^ (n_vars / 2) := by
          rw [pow_succ']; ring
        have hpos_p : 1 ≤ 2 ^ (n_vars / 2) := Nat.one_le_pow _ 2 (by decide)
        omega
      calc Nat.clog 2 (tableLen + 1)
          ≤ Nat.clog 2 (2 ^ (n_vars / 2 + 1)) := Nat.clog_mono_right 2 hp1
        _ = n_vars / 2 + 1 := Nat.clog_pow 2 _ (by decide)
    calc tableLen * 2 ^ chooseDPDim n_vars B k * evalCost +
          2 ^ (n_vars - chooseDPDim n_vars B k) * (Nat.clog 2 (tableLen + 1) + 1) * evalCost
        ≤ 2 ^ (n_vars - chooseDPDim n_vars B k) * evalCost +
            2 ^ (n_vars - chooseDPDim n_vars B k) * (n_vars / 2 + 2) * evalCost := by
            have h1 := Nat.mul_le_mul_right evalCost hstep1
            have h2 := Nat.mul_le_mul_right evalCost
              (Nat.mul_le_mul_left (2 ^ (n_vars - chooseDPDim n_vars B k))
                (Nat.succ_le_succ hclog_le))
            exact Nat.add_le_add h1 h2
      _ = (n_vars / 2 + 3) * evalCost * 2 ^ (n_vars - chooseDPDim n_vars B k) := by ring

/-- **`Theorem 3.1` (`MFCS Theorem 6`, `sstt15_theorem3_1_dp_bound`, `[TR15-136 §3]`):**
For every canonical circuit `C ∈ g ∘ AND_k(n, m, w)` with `1 ≤ k`:
1. `algorithm1 C m k w` (and `algorithm1Checked`) deterministically returns `exactSatCard C`;
2. The DP table size is at most `2^{n/2}`;
3. The exact operation count is at most `(n/2 + 3) · evalCost · 2^{n - n_dp}`;
4. Under `(k + 1) · 2^{k+1} · B ≤ n`, `n_dp ≥ (1 / 16) · (n / ((k + 1) · 2^{k+1} · B))^{1/k}`
   (where `B = ⌈log₂(2(m + 1)w + 1)⌉ + 1`), giving deterministic time
   `poly(n, m, log w) · 2^{n - Ω((n / log(mw))^{1/k})}`. -/
theorem sstt15_theorem3_1_dp_bound {n k m w evalCost : Nat} {g : Int → Bool}
    {C : CanonSymAndCircuit n} (hk : 1 ≤ k) (hC : InSymAndClass g k m w C) :
    let w_bound := (m + 1) * w
    let B := Nat.clog 2 (2 * w_bound + 1) + 1
    let n_dp := chooseDPDim n B k
    let tableLen := if n_dp == 0 then 1 else (buildDPTable C.g n_dp k w_bound).size
    algorithm1 C m k w = exactSatCard C ∧
    algorithm1Checked C m k w = some (exactSatCard C) ∧
    tableLen ≤ 2 ^ (n / 2) ∧
    alg1Ops n n_dp evalCost tableLen ≤ (n / 2 + 3) * evalCost * 2 ^ (n - n_dp) ∧
    ((k + 1) * 2 ^ (k + 1) * B ≤ n →
      (1 / 16 : ℝ) * ((n : ℝ) / ((k + 1 : ℝ) * (2 ^ (k + 1) : ℝ) * (B : ℝ))) ^ (1 / (k : ℝ)) ≤
        (n_dp : ℝ)) := by
  intro w_bound B n_dp tableLen
  have hcor := algorithm1_eq_exactSatCard hC
  have htbl_eq : tableLen = if n_dp == 0 then 1 else alg1TableSize n_dp k w_bound := by
    dsimp only [tableLen]
    split_ifs <;> [rfl; rw [(buildDPTable_spec C.g n_dp k w_bound).1,
      enumerateCircuits_length_eq_alg1TableSize]]
  have hops := alg1Ops_le_chooseDPDim (n_vars := n) (w_bound := w_bound) (evalCost := evalCost) hk
  dsimp only at hops
  have htbl_eq' :
      (if chooseDPDim n (Nat.clog 2 (2 * w_bound + 1) + 1) k == 0 then 1
        else alg1TableSize (chooseDPDim n (Nat.clog 2 (2 * w_bound + 1) + 1) k) k w_bound) =
      tableLen := by
    dsimp only [B, n_dp] at htbl_eq
    exact htbl_eq.symm
  rw [htbl_eq'] at hops
  refine ⟨hcor.1, hcor.2, hops.1, hops.2, fun hth => ?_⟩
  exact chooseDPDim_lower_real hk (by dsimp only [B]; omega) hth

end Theorem31

end PNP.SakaiSymAndDPCore
