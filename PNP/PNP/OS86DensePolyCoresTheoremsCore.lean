/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.OS86ComplexityCoresAndDensityCore

/-!
# Orponen–Schöning (1986) Flagship Theorems: Subexponential, Non-Sparse, and Exponential-Density Cores

This module proves the three flagship theorems of:

> Pekka Orponen and Uwe Schöning,
> *"The density and complexity of polynomial cores for intractable sets"*,
> *Information and Control* **70**(1):54–68, July 1986,
> `doi:10.1016/s0019-9958(86)80024-9`.

Complementing the core/immunity API in `cslib-frontier@785acc5b`
(`Immune/Core.lean`, `Immune/PolyTimeCore.lean`, `Immune/RecursiveCore.lean`), this module
constructs explicit clocked `WordProg` deciders for:

1. **Finite Consistent Cover & `InAPT` Machinery (`Section 1`):**
   - `inP_of_finite_consistent_cover`: any language whose sufficiently long words (or positive
     instances) are covered by finitely many polynomial-consistent machines lies in `InP`.
   - `inAPT_of_sparse_consistent_cover`: if finitely many polynomial-consistent machines leave
     only a sparse uncovered set, then `A ∈ InAPT`.
2. **Flagship Theorem 1 — Subexponential-Time Recognizable Infinite Polynomial Cores (`Section 2`):**
   - `os86_subexp_core_of_not_p`: every decidable language `A ∉ InP` admits an infinite polynomial
     complexity core `C` recognizable in `DTIME(2^{(log₂(n+2))² + 34}) ⊆ InSubEXP` (hence in
     `InDTIME f` for every growth bound `f` dominating `2^{(log₂(n+2))² + 34}`), as well as an
     infinite proper polynomial core `C_prop ⊆ A` recognizable inside `DTIME(O(log n · T_A + 2^{(log n)²}))`.
3. **Flagship Theorem 2 — Non-Sparse `SubEXP` Polynomial Cores for `NP`-Complete Sets (`Section 3`):**
   - Concrete prefix-witness universal `NP`-complete language `univNPLang` (`univNPLang_npComplete`),
     unconditional `InNP ⊆ InEXP`, and Mahaney–Orponen–Schöning pruned-BFS collapse
     (`prunedBFS_decides_univNP_inP`: `InAPT B ∧ (univNPLang ≤_m^p B) → InP univNPLang`).
   - `os86_p_neq_np_nonsparse_np_core` / `os86_np_complete_nonsparse_core`: if `P ≠ NP`, then
     every `≤_m^p`-complete set `B` for `NP` (and every decidable `B ∉ InAPT`) admits a
     non-sparse polynomial complexity core `C` recognizable in `InSubEXP`.
4. **Flagship Theorem 3 — Unconditional Exponential-Density Cores for `EXP`-Complete Sets (`Section 4`):**
   - Greedy `E`-diagonalization language `greedyLang` (`InE`, `IsExpDense`, and self-core
     `IsProperPolyCore greedyLang greedyLang`), explicit `EXP`-complete `univExpLang`, and
     Berman–Orponen–Schöning `≤_{1-1,li,lin}^p` image-core transfer via `preimageSearch`.
   - `os86_exp_complete_exp_dense_core` / `os86_exptime_complete_exp_dense_core`: `univExpLang`
     and every `≤_{1-1,li,lin}^p`-hard set for `E` unconditionally possess a proper polynomial
     complexity core of exponential density (`≥ 2^{n / c}` on infinitely many lengths)
     recognizable in `InE ⊆ InEXP`.
-/

set_option autoImplicit false

namespace PNP.OS86

/-! ## Section 1: Finite Consistent Covers, Timeout Combinator, and `InAPT` -/

private theorem sq_ge_four (n : Nat) : 4 ≤ (n + 2) * (n + 2) :=
  Nat.mul_le_mul (by omega : 2 ≤ n + 2) (by omega : 2 ≤ n + 2)

private theorem mul_const_swap (c1 c2 a b : Nat) :
    c1 * a * (c2 * b) = c1 * c2 * (b * a) := by
  rw [Nat.mul_assoc c1 a (c2 * b), Nat.mul_left_comm a c2 b, ← Nat.mul_assoc c1 c2 (a * b),
    Nat.mul_comm a b]

private theorem pow_add_one_ge_add_one {a m : Nat} (ha : 2 ≤ a) :
    a ^ m + 1 ≤ a ^ (m + 1) := by
  have h1 : 1 ≤ a ^ m := Nat.one_le_pow _ _ (by omega)
  have h2 : 2 * a ^ m ≤ a ^ m * a := by
    rw [Nat.mul_comm 2]; exact Nat.mul_le_mul_left _ ha
  rw [Nat.pow_succ]; omega

private theorem runClocked_evalSteps (cap : Nat) (p : WordProg) (y : Word) (t rem : Nat)
    (hrem : rem ≤ cap) (ht : t + 1 ≤ rem) :
    runClocked cap (fun q z fl _ => evalSteps q z fl) p y t rem hrem =
      some (evalWP p y t, t + 1) := by
  unfold runClocked evalWP
  simp only [ht, dite_true]
  cases evalSteps p y t <;> rfl

private theorem runClocked_const (cap : Nat) (b : Bool) (y : Word) (rem : Nat)
    (hrem : rem ≤ cap) (ht : 2 ≤ rem) :
    runClocked cap (fun q z fl _ => evalSteps q z fl) (.const b) y 1 rem hrem =
      some (some b, 2) := by
  unfold runClocked
  simp only [ht, dite_true, evalSteps]

/-- Builds a finite lookup table for `A` on all words of length `< cutoff`. -/
def buildPatchTable (A : Lang) (cutoff : Nat) : List (Word × Bool) :=
  match cutoff with
  | 0 => []
  | c + 1 => (wordsUpTo c).map (fun w => (w, A w))

/-- `lookupTable` on `buildPatchTable A cutoff` equals `A x` whenever `x.length < cutoff`. -/
theorem lookupTable_buildPatchTable (A : Lang) {cutoff : Nat} {x : Word} (hx : x.length < cutoff) :
    lookupTable x (buildPatchTable A cutoff) = A x := by
  cases cutoff with
  | zero => omega
  | succ c =>
    have hmem : x ∈ wordsUpTo c := (mem_wordsUpTo_iff c x).mpr (by omega)
    have hgen : ∀ l : List Word, x ∈ l → lookupTable x (l.map (fun w => (w, A w))) = A x := by
      intro l hl
      induction l with
      | nil => cases hl
      | cons w ws ih =>
        simp only [List.map_cons, lookupTable]
        by_cases hwx : w = x
        · subst hwx; simp
        · have hne : (w == x) = false := beq_false_of_ne hwx
          simp only [hne, Bool.false_eq_true, ↓reduceIte]
          rcases List.mem_cons.mp hl with rfl | hrest
          · exact absurd rfl hwx
          · exact ih hrest
    exact hgen (wordsUpTo c) hmem

/-- Folds a list of `(WordProg, Nat)` pairs into a cascading `clockedTry` chain ending in `fb`. -/
def clockedTryList (fb : WordProg) : List (WordProg × Nat) → WordProg
  | [] => fb
  | (p, k) :: rest => .clockedTry p k (clockedTryList fb rest)

/-- Maximum exponent appearing in a list of `(WordProg, Nat)` pairs. -/
def maxExpList : List (WordProg × Nat) → Nat
  | [] => 0
  | (_, k) :: rest => max k (maxExpList rest)

/-- Program that intentionally times out on every input `x` at every fuel `≤ (|x|+2)^K`. -/
def timeoutProg (K : Nat) : WordProg := .comp (.unaryPoly (K + 1)) (.const false)

/-- `timeoutProg K` never halts within `(x.length + 2) ^ K` steps. -/
theorem evalSteps_timeoutProg_none (K : Nat) (x : Word) {fuel : Nat}
    (hf : fuel ≤ (x.length + 2) ^ K) :
    evalSteps (timeoutProg K) x fuel = none := by
  cases fuel with
  | zero => simp [evalSteps]
  | succ f =>
    unfold timeoutProg
    simp only [evalSteps, fnCost]
    have hpow := pow_add_one_ge_add_one (m := K) (by omega : 2 ≤ x.length + 2)
    have hgt : ¬ (x.length + 2) ^ (K + 1) + 1 ≤ f := by omega
    simp only [hgt, ↓reduceIte]

/-- If some `(p, k) ∈ L` halts on `x` within `(|x|+2)^k` steps and all entries in `L` are
`ConsistentInPoly` with `A`, then `clockedTryList fb L` halts with `some (A x)` within
`(L.length + 1) * ((|x|+2)^(maxExpList L) + 1)` steps. -/
theorem evalWP_clockedTryList_hit {A : Lang} {fb : WordProg} {L : List (WordProg × Nat)}
    (hcons : ∀ pk ∈ L, ConsistentInPoly pk.1 pk.2 A)
    {x : Word} (hhit : ∃ pk ∈ L, (evalWP pk.1 x ((x.length + 2) ^ pk.2)).isSome = true) :
    evalWP (clockedTryList fb L) x ((L.length + 1) * ((x.length + 2) ^ maxExpList L + 1)) =
      some (A x) := by
  induction L with
  | nil => rcases hhit with ⟨_, hmem, _⟩; cases hmem
  | cons pk rest ih =>
    rcases pk with ⟨p, k⟩
    simp only [clockedTryList, List.length_cons, maxExpList]
    let M := max k (maxExpList rest)
    let T := (rest.length + 1 + 1) * ((x.length + 2) ^ M + 1)
    have hTeq : T = (rest.length + 1) * ((x.length + 2) ^ M + 1) + ((x.length + 2) ^ M + 1) :=
      Nat.succ_mul (rest.length + 1) ((x.length + 2) ^ M + 1)
    have hMpos : 1 ≤ (x.length + 2) ^ M := Nat.one_le_pow _ _ (by omega)
    have hT : T = (T - 1) + 1 := by omega
    have hck : (x.length + 2) ^ k ≤ (x.length + 2) ^ M :=
      Nat.pow_le_pow_right (by omega) (le_max_left _ _)
    have hck_le : (x.length + 2) ^ k ≤ T - 1 := by omega
    change evalWP (.clockedTry p k (clockedTryList fb rest)) x T = some (A x)
    unfold evalWP
    rw [hT]; simp only [evalSteps, hck_le, ite_true]
    cases hp : evalSteps p x ((x.length + 2) ^ k) with
    | some r =>
      have hcons_pk := hcons (p, k) (List.mem_cons_self ..)
      have hwp : evalWP p x ((x.length + 2) ^ k) = some r.1 := by simp [evalWP, hp]
      have hreq := hcons_pk x r.1 hwp
      simp [hreq]
    | none =>
      have hhit_rest : ∃ qk ∈ rest, (evalWP qk.1 x ((x.length + 2) ^ qk.2)).isSome = true := by
        rcases hhit with ⟨qk, hmem, hsome⟩
        rcases List.mem_cons.mp hmem with rfl | hrest
        · simp [evalWP, hp] at hsome
        · exact ⟨qk, hrest, hsome⟩
      have hcons_rest : ∀ qk ∈ rest, ConsistentInPoly qk.1 qk.2 A :=
        fun qk hm => hcons qk (List.mem_cons_of_mem _ hm)
      have hih := ih hcons_rest hhit_rest
      have hrem_ge : (rest.length + 1) * ((x.length + 2) ^ maxExpList rest + 1) ≤
          T - 1 - (x.length + 2) ^ k := by
        have hrm : (x.length + 2) ^ maxExpList rest ≤ (x.length + 2) ^ M :=
          Nat.pow_le_pow_right (by omega) (le_max_right _ _)
        have hmul : (rest.length + 1) * ((x.length + 2) ^ maxExpList rest + 1) ≤
            (rest.length + 1) * ((x.length + 2) ^ M + 1) := Nat.mul_le_mul_left _ (by omega)
        omega
      have hmon := evalWP_mono hih hrem_ge
      unfold evalWP at hmon
      cases hfb : evalSteps (clockedTryList fb rest) x (T - 1 - (x.length + 2) ^ k) with
      | none => rw [hfb] at hmon; cases hmon
      | some r2 =>
        rw [hfb] at hmon; simp only [Option.map_some, Option.some.injEq] at hmon ⊢; exact hmon

/-- When every entry in `L` is `ConsistentInPoly` with `A` and `fb` never disagrees with `A` at
fuels `≤ F`, `clockedTryList fb L` never disagrees with `A` at fuels `≤ F`. -/
theorem evalWP_clockedTryList_consistent {A : Lang} {fb : WordProg} {L : List (WordProg × Nat)}
    {x : Word} {F : Nat}
    (hcons : ∀ pk ∈ L, ConsistentInPoly pk.1 pk.2 A)
    (hfb : ∀ fuel ≤ F, ∀ b, evalWP fb x fuel = some b → b = A x) :
    ∀ fuel ≤ F, ∀ b, evalWP (clockedTryList fb L) x fuel = some b → b = A x := by
  induction L with
  | nil => exact hfb
  | cons pk rest ih =>
    rcases pk with ⟨p, k⟩
    intro fuel hfuel b h
    cases fuel with
    | zero => simp [evalWP, evalSteps] at h
    | succ fuel =>
      simp only [clockedTryList, evalWP, evalSteps] at h
      split_ifs at h with hc
      · cases hp : evalSteps p x ((x.length + 2) ^ k) with
        | some r =>
          rw [hp] at h; simp only [Option.map_some, Option.some.injEq] at h
          have hwp : evalWP p x ((x.length + 2) ^ k) = some r.1 := by simp [evalWP, hp]
          rw [← h]
          exact hcons (p, k) (List.mem_cons_self ..) x r.1 hwp
        | none =>
          rw [hp] at h
          cases hr : evalSteps (clockedTryList fb rest) x (fuel - (x.length + 2) ^ k) with
          | none => rw [hr] at h; cases h
          | some r2 =>
            rw [hr] at h; simp only [Option.map_some, Option.some.injEq] at h
            have hwp : evalWP (clockedTryList fb rest) x (fuel - (x.length + 2) ^ k) = some r2.1 := by
              simp [evalWP, hr]
            rw [← h]
            exact ih (fun qk hm => hcons qk (List.mem_cons_of_mem _ hm))
              (fuel - (x.length + 2) ^ k) (by omega) r2.1 hwp
      · cases h

/-- Polynomial bound dominating `(L.length + 1) * ((n + 2) ^ maxExpList L + 1) + 2`. -/
private theorem poly_bound_clockedTryList (L : List (WordProg × Nat)) (extra : Nat) (n : Nat) :
    (L.length + 1) * ((n + 2) ^ maxExpList L + 1) + 2 ≤
      (n + 2) ^ (maxExpList L + L.length + extra + 4) - 1 := by
  let M := maxExpList L
  let K := M + L.length + extra + 4
  have hL : L.length + 1 ≤ 2 ^ (L.length + 1) := Nat.le_of_lt Nat.lt_two_pow_self
  have hL2 : 2 ^ (L.length + 1) ≤ (n + 2) ^ (L.length + 1) := Nat.pow_le_pow_left (by omega) _
  have h1 : (n + 2) ^ M + 1 ≤ (n + 2) ^ (M + 1) := pow_add_one_ge_add_one (by omega)
  have hmul : (L.length + 1) * ((n + 2) ^ M + 1) ≤ (n + 2) ^ (M + L.length + 2) := by
    have hmul0 := Nat.mul_le_mul (le_trans hL hL2) h1
    rw [← Nat.pow_add, show L.length + 1 + (M + 1) = M + L.length + 2 by omega] at hmul0
    exact hmul0
  have hleK2 : (n + 2) ^ (M + L.length + 2) ≤ (n + 2) ^ (K - 2) :=
    Nat.pow_le_pow_right (by omega) (by dsimp [K]; omega)
  have hKeq : K = (K - 2) + 2 := by dsimp [K]; omega
  have h4K : 4 * (n + 2) ^ (K - 2) ≤ (n + 2) ^ K := by
    rw [hKeq, Nat.pow_add, Nat.pow_two, Nat.mul_comm 4]
    exact Nat.mul_le_mul_left _ (sq_ge_four n)
  have hgeK2 : 1 ≤ (n + 2) ^ (K - 2) := Nat.one_le_pow _ _ (by omega)
  change (L.length + 1) * ((n + 2) ^ M + 1) + 2 ≤ (n + 2) ^ K - 1
  omega

private theorem evalWP_clockedTryList_const_false {A : Lang} {x : Word} (hAx : A x = false)
    (L : List (WordProg × Nat)) (hL : ∀ pk ∈ L, ConsistentInPoly pk.1 pk.2 A) :
    evalWP (clockedTryList (.const false) L) x
      ((L.length + 1) * ((x.length + 2) ^ maxExpList L + 1) + 1) = some false := by
  induction L with
  | nil =>
    simp only [clockedTryList, List.length_nil, maxExpList, Nat.pow_zero]
    unfold evalWP; simp [evalSteps]
  | cons pk rest ih =>
    rcases pk with ⟨p, k⟩
    simp only [clockedTryList, List.length_cons, maxExpList]
    let M' := max k (maxExpList rest)
    let T' := (rest.length + 1 + 1) * ((x.length + 2) ^ M' + 1) + 1
    have hTeq : T' = (rest.length + 1) * ((x.length + 2) ^ M' + 1) +
        ((x.length + 2) ^ M' + 1) + 1 := by
      dsimp [T']; rw [Nat.add_mul, Nat.one_mul]
    have hM' : 1 ≤ (x.length + 2) ^ M' := Nat.one_le_pow _ _ (by omega)
    have hT' : T' = (T' - 1) + 1 := by omega
    have hck : (x.length + 2) ^ k ≤ (x.length + 2) ^ M' :=
      Nat.pow_le_pow_right (by omega) (le_max_left _ _)
    have hck_le : (x.length + 2) ^ k ≤ T' - 1 := by omega
    change evalWP (.clockedTry p k (clockedTryList (.const false) rest)) x T' = some false
    unfold evalWP; rw [hT']; simp only [evalSteps, hck_le, ite_true]
    cases hp : evalSteps p x ((x.length + 2) ^ k) with
    | some r =>
      have hwp : evalWP p x ((x.length + 2) ^ k) = some r.1 := by simp [evalWP, hp]
      have hr := hL (p, k) (List.mem_cons_self ..) x r.1 hwp
      rw [hAx] at hr
      simp [hr]
    | none =>
      have hih := ih (fun qk hm => hL qk (List.mem_cons_of_mem _ hm))
      have hrem : (rest.length + 1) * ((x.length + 2) ^ maxExpList rest + 1) + 1 ≤
          T' - 1 - (x.length + 2) ^ k := by
        have hrm : (x.length + 2) ^ maxExpList rest ≤ (x.length + 2) ^ M' :=
          Nat.pow_le_pow_right (by omega) (le_max_right _ _)
        have hmul : (rest.length + 1) * ((x.length + 2) ^ maxExpList rest + 1) ≤
            (rest.length + 1) * ((x.length + 2) ^ M' + 1) := Nat.mul_le_mul_left _ (by omega)
        omega
      have hmon := evalWP_mono hih hrem
      unfold evalWP at hmon
      cases hfb : evalSteps (clockedTryList (.const false) rest) x
          (T' - 1 - (x.length + 2) ^ k) with
      | none => rw [hfb] at hmon; cases hmon
      | some r2 =>
        rw [hfb] at hmon; simp only [Option.map_some, Option.some.injEq] at hmon ⊢
        exact hmon

/-- If a finite list `L` of `ConsistentInPoly` programs covers every `x ∈ A` of length `≥ cutoff`,
then `A ∈ InP`. -/
theorem inP_of_finite_consistent_cover {A : Lang} {L : List (WordProg × Nat)} {cutoff : Nat}
    (hcons : ∀ pk ∈ L, ConsistentInPoly pk.1 pk.2 A)
    (hcov : ∀ x : Word, cutoff ≤ x.length → A x = true →
      ∃ pk ∈ L, (evalWP pk.1 x ((x.length + 2) ^ pk.2)).isSome = true) :
    InP A := by
  let tbl := buildPatchTable A cutoff
  let body := clockedTryList (.const false) L
  let tblCost := tbl.length * (cutoff + 1) + 1
  let K := maxExpList L + L.length + tblCost + 4
  refine ⟨K, .finitePatch tbl cutoff body, fun x => ?_⟩
  dsimp only
  have hTpos : 1 ≤ (x.length + 2) ^ K := Nat.one_le_pow _ _ (by omega)
  have hT : (x.length + 2) ^ K = ((x.length + 2) ^ K - 1) + 1 := by omega
  have htbl_le : tblCost ≤ (x.length + 2) ^ K := by
    have h1 : tblCost ≤ 2 ^ tblCost := Nat.le_of_lt Nat.lt_two_pow_self
    have h2 : 2 ^ tblCost ≤ (x.length + 2) ^ tblCost := Nat.pow_le_pow_left (by omega) _
    have h3 : (x.length + 2) ^ tblCost ≤ (x.length + 2) ^ K :=
      Nat.pow_le_pow_right (by omega) (by dsimp [K]; omega)
    omega
  have hbody_le := poly_bound_clockedTryList L tblCost x.length
  unfold evalWP; rw [hT]; simp only [evalSteps]
  by_cases hlt : x.length < cutoff
  · simp only [hlt, ite_true]
    have hc : tbl.length * (cutoff + 1) + 1 ≤ (x.length + 2) ^ K - 1 + 1 := by
      dsimp [tblCost] at htbl_le; omega
    simp only [hc, ite_true, Option.map_some, Option.some.injEq]
    exact lookupTable_buildPatchTable A hlt
  · simp only [hlt, ite_false]
    have hbody : evalWP body x ((L.length + 1) * ((x.length + 2) ^ maxExpList L + 1) + 1) =
        some (A x) := by
      cases hAx : A x with
      | true =>
        have hres := evalWP_clockedTryList_hit (fb := .const false) hcons (hcov x (by omega) hAx)
        rw [hAx] at hres
        exact evalWP_mono hres (by omega)
      | false => exact evalWP_clockedTryList_const_false hAx L hcons
    have hmon : evalWP body x ((x.length + 2) ^ K - 1) = some (A x) :=
      evalWP_mono hbody (by
        have hbl : (L.length + 1) * ((x.length + 2) ^ maxExpList L + 1) + 2 ≤ (x.length + 2) ^ K - 1 :=
          hbody_le
        omega)
    unfold evalWP at hmon
    cases hfb : evalSteps body x ((x.length + 2) ^ K - 1) with
    | none => rw [hfb] at hmon; cases hmon
    | some r =>
      rw [hfb] at hmon; simp only [Option.map_some, Option.some.injEq] at hmon ⊢; exact hmon

/-- If a finite list `L` of `ConsistentInPoly` programs leaves only a sparse uncovered set, then
`A ∈ InAPT`. -/
theorem inAPT_of_sparse_consistent_cover {A : Lang} {L : List (WordProg × Nat)}
    (hcons : ∀ pk ∈ L, ConsistentInPoly pk.1 pk.2 A)
    (hsparse : IsSparseDensity (fun x =>
      decide (∀ pk ∈ L, (evalWP pk.1 x ((x.length + 2) ^ pk.2)).isSome = false))) :
    InAPT A := by
  let K := maxExpList L + L.length + 4
  let M := clockedTryList (timeoutProg K) L
  refine ⟨M, K, ?_, ?_⟩
  · intro x b hb
    exact evalWP_clockedTryList_consistent hcons (fun fuel hfuel b' hb' => by
      unfold evalWP at hb'
      rw [evalSteps_timeoutProg_none K x hfuel] at hb'
      cases hb') ((x.length + 2) ^ K) le_rfl b hb
  · refine isSparseDensity_of_subset (fun x hx => ?_) hsparse
    simp only [decide_eq_true_eq]
    intro pk hpk
    cases hs : (evalWP pk.1 x ((x.length + 2) ^ pk.2)).isSome with
    | false => rfl
    | true =>
      have hhit := evalWP_clockedTryList_hit (fb := timeoutProg K) hcons ⟨pk, hpk, hs⟩
      have hle : (L.length + 1) * ((x.length + 2) ^ maxExpList L + 1) + 2 ≤ (x.length + 2) ^ K - 1 := by
        simpa [K] using poly_bound_clockedTryList L 0 x.length
      have hmon : evalWP M x ((x.length + 2) ^ K) = some (A x) :=
        evalWP_mono hhit (by omega)
      rw [hmon] at hx
      simp at hx

/-- Elementary nodup subset cardinality inequality over any decidable type. -/
theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] {xs ys : List α}
    (hnd : xs.Nodup) (hsub : ∀ a ∈ xs, a ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a as iha =>
    have hnd_tail : as.Nodup := (List.nodup_cons.mp hnd).2
    have ha_not : a ∉ as := (List.nodup_cons.mp hnd).1
    have ha_in : a ∈ ys := hsub a (List.mem_cons_self ..)
    have hpos : 0 < ys.length := List.length_pos_of_mem ha_in
    have hlen_er : (ys.erase a).length + 1 = ys.length := by
      have := List.length_erase_of_mem ha_in; omega
    have hsub_er : ∀ b ∈ as, b ∈ ys.erase a := by
      intro b hb
      have hne : b ≠ a := fun heq => ha_not (heq ▸ hb)
      exact (List.mem_erase_of_ne hne).mpr (hsub b (List.mem_cons_of_mem _ hb))
    have hrec := iha hnd_tail hsub_er
    simp; omega

/-! ## Section 2: Flagship Theorem 1 — Subexponential-Time Recognizable Infinite Polynomial Cores -/

/-- Mathematical specification of whether agenda index `i` is canceled at horizon `s` and budget `B`. -/
def isCanceledAt (mA : WordProg) (i s B : Nat) : Bool :=
  (wordsUpTo s).any (fun w =>
    match evalWP mA w B, evalWP (agendaProg i) w ((w.length + 2) ^ agendaExp i) with
    | some bA, some bI => bA != bI
    | _, _ => false)

/-- Exact mathematical core predicate for language `A` (with decider `mA`), parameterized by
`proper` (`C ⊆ A`) and `nonSparse` (non-sparse vs infinite stage advancement). -/
def coreTableSpec (A : Lang) (mA : WordProg) (proper nonSparse : Bool) : Nat → List Nat
  | 0 =>
    let pred : Word → Bool := fun y =>
      (if proper then A y else true) &&
      (List.range 0).all (fun i =>
        isCanceledAt mA i (coreHorizon y.length) (coreCancelBudget y.length) ||
        (evalWP (agendaProg i) y ((y.length + 2) ^ agendaExp i)).isNone)
    [((wordsOfLen 0).filter pred).length]
  | l + 1 =>
    let prev := coreTableSpec A mA proper nonSparse l
    let m := if l + 1 ≤ 3 then 0
      else computeStage nonSparse (coreCap (l + 1)) (prev.take (coreHorizon (l + 1) + 1))
    let pred : Word → Bool := fun y =>
      (if proper then A y else true) &&
      (List.range m).all (fun i =>
        isCanceledAt mA i (coreHorizon y.length) (coreCancelBudget y.length) ||
        (evalWP (agendaProg i) y ((y.length + 2) ^ agendaExp i)).isNone)
    prev ++ [((wordsOfLen (l + 1)).filter pred).length]

/-- Stage number `m(n)` computed by `coreSearch` on inputs of length `n`. -/
def coreStageSpec (A : Lang) (mA : WordProg) (proper nonSparse : Bool) (n : Nat) : Nat :=
  if n ≤ 3 then 0
  else computeStage nonSparse (coreCap n) (coreTableSpec A mA proper nonSparse (coreHorizon n))

/-- The exact core language `C` decided by `WordProg.coreSearch mA proper nonSparse`. -/
def coreLang (A : Lang) (mA : WordProg) (proper nonSparse : Bool) (x : Word) : Bool :=
  let m := coreStageSpec A mA proper nonSparse x.length
  (if proper then A x else true) &&
  (List.range m).all (fun i =>
    isCanceledAt mA i (coreHorizon x.length) (coreCancelBudget x.length) ||
    (evalWP (agendaProg i) x ((x.length + 2) ^ agendaExp i)).isNone)

/-- Length of `coreTableSpec A mA proper nonSparse lim` is `lim + 1`. -/
theorem coreTableSpec_length (A : Lang) (mA : WordProg) (proper nonSparse : Bool) (lim : Nat) :
    (coreTableSpec A mA proper nonSparse lim).length = lim + 1 := by
  induction lim with
  | zero => rfl
  | succ l ih => simp [coreTableSpec, ih]

/-- Taking a prefix of `coreTableSpec` equals computing `coreTableSpec` up to the shorter limit. -/
theorem coreTableSpec_take (A : Lang) (mA : WordProg) (proper nonSparse : Bool)
    {k lim : Nat} (hk : k ≤ lim) :
    (coreTableSpec A mA proper nonSparse lim).take (k + 1) =
      coreTableSpec A mA proper nonSparse k := by
  induction lim, hk using Nat.le_induction with
  | base =>
    rw [← coreTableSpec_length A mA proper nonSparse k, List.take_length]
  | succ l hl ih =>
    simp only [coreTableSpec]
    have hlen : k + 1 ≤ (coreTableSpec A mA proper nonSparse l).length := by
      rw [coreTableSpec_length]; omega
    rw [List.take_append_of_le_length hlen]
    exact ih

/-- Every entry `ℓ ≤ lim` of `coreTableSpec` equals the exact level census `censusAt (coreLang ...) ℓ`. -/
theorem coreTableSpec_eq_censusAt (A : Lang) (mA : WordProg) (proper nonSparse : Bool) (lim : Nat) :
    coreTableSpec A mA proper nonSparse lim =
      (List.range (lim + 1)).map (fun l => censusAt (coreLang A mA proper nonSparse) l) := by
  induction lim with
  | zero =>
    simp only [coreTableSpec, List.range_succ, List.range_zero, List.nil_append, List.map_singleton,
      List.cons.injEq, and_true]
    simp only [censusAt]
    apply congrArg List.length
    apply List.filter_congr
    intro w hw
    have hlen := mem_wordsOfLen_length hw
    simp [coreLang, coreStageSpec, hlen]
  | succ l ih =>
    simp only [coreTableSpec]
    rw [List.range_succ (n := l + 1), List.map_append, List.map_singleton]
    refine congrArg₂ (· ++ ·) ih ?_
    simp only [List.cons.injEq, and_true, censusAt]
    apply congrArg List.length
    apply List.filter_congr
    intro w hw
    have hlen := mem_wordsOfLen_length hw
    simp only [coreLang, coreStageSpec, hlen]
    by_cases h3 : l + 1 ≤ 3
    · simp [h3]
    · simp only [h3, ite_false]
      have hlt : coreHorizon (l + 1) < l + 1 := coreHorizon_lt (by omega)
      have htake := coreTableSpec_take A mA proper nonSparse (k := coreHorizon (l + 1)) (lim := l) (by omega)
      rw [htake]

/-- Sum of `coreTableSpec ... lim` equals `census (coreLang ...) lim`. -/
theorem foldl_add_coreTableSpec (A : Lang) (mA : WordProg) (proper nonSparse : Bool) (lim : Nat) :
    (coreTableSpec A mA proper nonSparse lim).foldl (· + ·) 0 =
      census (coreLang A mA proper nonSparse) lim := by
  induction lim with
  | zero =>
    rw [coreTableSpec_eq_censusAt]
    simp [List.range_succ, census, censusAt, wordsUpTo]
  | succ l ih =>
    rw [coreTableSpec_eq_censusAt] at ih ⊢
    rw [List.range_succ (n := l + 1), List.map_append, List.map_singleton, List.foldl_append,
      List.foldl_cons, List.foldl_nil, ih]
    simp [census, censusAt, wordsUpTo, List.filter_append, List.length_append]

/-- Prefix sums of `coreTableSpec ... lim` equal `census (coreLang ...) ℓ` for every `ℓ ≤ lim`. -/
theorem scanl_coreTableSpec_getD (A : Lang) (mA : WordProg) (proper nonSparse : Bool) (lim : Nat) :
    let pref := ((coreTableSpec A mA proper nonSparse lim).scanl (· + ·) 0).tail
    pref.length = lim + 1 ∧
    ∀ l ≤ lim, pref.getD l 0 = census (coreLang A mA proper nonSparse) l := by
  have hscanl : ∀ (xs : List Nat) (acc : Nat),
      (xs.scanl (· + ·) acc).length = xs.length + 1 ∧
      (∀ i ≤ xs.length, (xs.scanl (· + ·) acc).getD i 0 = acc + (xs.take i).foldl (· + ·) 0) := by
    intro xs
    induction xs with
    | nil =>
      intro acc
      refine ⟨rfl, fun i hi => ?_⟩
      simp only [List.length_nil, Nat.le_zero] at hi
      subst hi; simp
    | cons a as ih =>
      intro acc
      refine ⟨by simp [(ih (acc + a)).1], fun i hi => ?_⟩
      cases i with
      | zero => simp
      | succ i =>
        simp only [List.scanl_cons, List.getD_cons_succ, List.take_succ_cons, List.foldl_cons,
          Nat.zero_add]
        have hstep := (ih (acc + a)).2 i (by simp at hi; omega)
        have hshift : ∀ (l : List Nat) (x : Nat), l.foldl (· + ·) x = x + l.foldl (· + ·) 0 := by
          intro l; induction l with
          | nil => intro x; simp
          | cons b bs ihb => intro x; simp only [List.foldl_cons, Nat.zero_add]; rw [ihb (x + b), ihb b]; omega
        rw [hstep, hshift (as.take i) a]
        omega
  dsimp only
  have hlen_t := coreTableSpec_length A mA proper nonSparse lim
  have hsc := hscanl (coreTableSpec A mA proper nonSparse lim) 0
  have htail_len : ((coreTableSpec A mA proper nonSparse lim).scanl (· + ·) 0).tail.length = lim + 1 := by
    rw [List.length_tail, hsc.1, hlen_t]; omega
  refine ⟨htail_len, fun l hl => ?_⟩
  have htail_get : ∀ (xs : List Nat) (i : Nat), xs.tail.getD i 0 = xs.getD (i + 1) 0 := by
    intro xs i; cases xs <;> simp
  rw [htail_get, hsc.2 (l + 1) (by omega), Nat.zero_add,
    coreTableSpec_take A mA proper nonSparse hl, foldl_add_coreTableSpec]

/-- Monotonicity of `coreStageSpec` cap: `coreStageSpec ... n ≤ coreCap n`. -/
theorem coreStageSpec_le_coreCap (A : Lang) (mA : WordProg) (proper nonSparse : Bool) (n : Nat) :
    coreStageSpec A mA proper nonSparse n ≤ coreCap n := by
  unfold coreStageSpec
  split_ifs with h
  · exact Nat.zero_le _
  · unfold computeStage
    cases nonSparse with
    | false => exact Nat.min_le_left _ _
    | true =>
      exact le_trans (List.length_filter_le _ _) (by simp)

/-! ### Exact Fuel Bound and Correctness of `coreSearchExec` -/

/-- Explicit per-word fuel budget for `checkCancelList` at horizon `s`, cap `b`, cancel budget `B`. -/
def cancelListFuel (wsLen B maxWordLen maxExp : Nat) : Nat :=
  wsLen * (B + (maxWordLen + 2) ^ maxExp + 3) + 1

/-- Exact evaluation and step bound for `checkCancelList`. -/
theorem checkCancelList_eval {cap : Nat} {mA : WordProg} {i B : Nat} {ws : List Word}
    {rem maxWordLen maxExp : Nat} (hrem : rem ≤ cap)
    (hws : ∀ w ∈ ws, w.length ≤ maxWordLen) (hexp : agendaExp i ≤ maxExp)
    (hfuel : cancelListFuel ws.length B maxWordLen maxExp ≤ rem) :
    ∃ s, s ≤ cancelListFuel ws.length B maxWordLen maxExp ∧
      checkCancelList cap (fun q y t _ => evalSteps q y t) mA i B ws rem hrem =
        some (ws.any (fun w =>
          match evalWP mA w B, evalWP (agendaProg i) w ((w.length + 2) ^ agendaExp i) with
          | some bA, some bI => bA != bI
          | _, _ => false), s) := by
  induction ws generalizing rem with
  | nil =>
    refine ⟨1, by simp [cancelListFuel], ?_⟩
    unfold checkCancelList
    have h1 : 1 ≤ rem := by simp [cancelListFuel] at hfuel; omega
    simp [h1]
  | cons w ws ih =>
    have hw_le : w.length ≤ maxWordLen := hws w (List.mem_cons_self ..)
    have hclk_le : (w.length + 2) ^ agendaExp i ≤ (maxWordLen + 2) ^ maxExp :=
      le_trans (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_right (by omega) hexp)
    have hstep_cost : B + 1 + ((w.length + 2) ^ agendaExp i + 1) + 1 ≤
        B + (maxWordLen + 2) ^ maxExp + 3 := by omega
    have hsplit : cancelListFuel (w :: ws).length B maxWordLen maxExp =
        (B + (maxWordLen + 2) ^ maxExp + 3) + cancelListFuel ws.length B maxWordLen maxExp := by
      simp [cancelListFuel, Nat.succ_mul]; omega
    have hB1 : B + 1 ≤ rem := by omega
    have hC1 : (w.length + 2) ^ agendaExp i + 1 ≤ rem - (B + 1) := by omega
    have hS2 : (B + 1) + ((w.length + 2) ^ agendaExp i + 1) + 1 ≤ rem := by omega
    have hrc1 := runClocked_evalSteps cap mA w B rem hrem hB1
    have hrc2 := runClocked_evalSteps cap (agendaProg i) w ((w.length + 2) ^ agendaExp i)
      (rem - (B + 1)) (by omega) hC1
    unfold checkCancelList
    rw [hrc1]
    have hB1' : B + 1 ≤ rem := hB1
    simp only [hB1', dite_true]
    rw [hrc2]
    simp only [hS2, dite_true]
    let d := match evalWP mA w B, evalWP (agendaProg i) w ((w.length + 2) ^ agendaExp i) with
      | some bA, some bI => bA != bI
      | _, _ => false
    cases hd : d with
    | true =>
      refine ⟨B + 1 + ((w.length + 2) ^ agendaExp i + 1) + 1, by omega, ?_⟩
      change (if d = true then _ else _) = some ((d || _) , _)
      simp [hd]
    | false =>
      have hrem3 : cancelListFuel ws.length B maxWordLen maxExp ≤
          rem - (B + 1 + ((w.length + 2) ^ agendaExp i + 1) + 1) := by omega
      obtain ⟨s3, hs3le, hs3eq⟩ := ih (by omega : rem - (B + 1 + ((w.length + 2) ^ agendaExp i + 1) + 1) ≤ cap)
        (fun u hu => hws u (List.mem_cons_of_mem _ hu)) hrem3
      refine ⟨B + 1 + ((w.length + 2) ^ agendaExp i + 1) + 1 + s3, by omega, ?_⟩
      change (if d = true then _ else match checkCancelList _ _ _ _ _ _ _ _ with | none => none | some (res, s3) => _) =
        some ((d || _), _)
      simp only [hd, Bool.false_eq_true, ↓reduceIte, Bool.false_or, hs3eq]

/-- Explicit per-word fuel budget for `checkAgendaList` over `is` with max exponent `maxExp`. -/
def agendaListFuel (isLen wsLen B maxWordLen maxExp : Nat) : Nat :=
  isLen * (cancelListFuel wsLen B maxWordLen maxExp + (maxWordLen + 2) ^ maxExp + 2) + 1

/-- Exact evaluation and step bound for `checkAgendaList`. -/
theorem checkAgendaList_eval {cap : Nat} {mA : WordProg} {ws : List Word} {B : Nat} {x : Word}
    {is : List Nat} {rem maxWordLen maxExp : Nat} (hrem : rem ≤ cap)
    (hx : x.length ≤ maxWordLen) (hws : ∀ w ∈ ws, w.length ≤ maxWordLen)
    (his : ∀ i ∈ is, agendaExp i ≤ maxExp)
    (hfuel : agendaListFuel is.length ws.length B maxWordLen maxExp ≤ rem) :
    ∃ s, s ≤ agendaListFuel is.length ws.length B maxWordLen maxExp ∧
      checkAgendaList cap (fun q y t _ => evalSteps q y t) mA ws B x is rem hrem =
        some (is.all (fun i =>
          ws.any (fun w =>
            match evalWP mA w B, evalWP (agendaProg i) w ((w.length + 2) ^ agendaExp i) with
            | some bA, some bI => bA != bI
            | _, _ => false) ||
          (evalWP (agendaProg i) x ((x.length + 2) ^ agendaExp i)).isNone), s) := by
  induction is generalizing rem with
  | nil =>
    refine ⟨1, by simp [agendaListFuel], ?_⟩
    unfold checkAgendaList
    have h1 : 1 ≤ rem := by simp [agendaListFuel] at hfuel; omega
    simp [h1]
  | cons i is ih =>
    have hi_exp : agendaExp i ≤ maxExp := his i (List.mem_cons_self ..)
    have hclk_le : (x.length + 2) ^ agendaExp i ≤ (maxWordLen + 2) ^ maxExp :=
      le_trans (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_right (by omega) hi_exp)
    have hsplit : agendaListFuel (i :: is).length ws.length B maxWordLen maxExp =
        (cancelListFuel ws.length B maxWordLen maxExp + (maxWordLen + 2) ^ maxExp + 2) +
          agendaListFuel is.length ws.length B maxWordLen maxExp := by
      simp [agendaListFuel, Nat.succ_mul]; omega
    have hc_fuel : cancelListFuel ws.length B maxWordLen maxExp ≤ rem := by omega
    obtain ⟨s1, hs1le, hs1eq⟩ := checkCancelList_eval (mA := mA) (i := i) (B := B) hrem hws hi_exp hc_fuel
    unfold checkAgendaList
    rw [hs1eq]
    have hs1rem : s1 ≤ rem := by omega
    simp only [hs1rem, dite_true]
    set canc := ws.any (fun w =>
      match evalWP mA w B, evalWP (agendaProg i) w ((w.length + 2) ^ agendaExp i) with
      | some bA, some bI => bA != bI
      | _, _ => false)
    cases hcan : canc with
    | true =>
      simp only [ite_true]
      have hrem2 : agendaListFuel is.length ws.length B maxWordLen maxExp ≤ rem - s1 := by omega
      obtain ⟨s2, hs2le, hs2eq⟩ := ih (by omega : rem - s1 ≤ cap)
        (fun j hj => his j (List.mem_cons_of_mem _ hj)) hrem2
      refine ⟨s1 + s2, by omega, ?_⟩
      rw [hs2eq]
      simp [List.all_cons, canc, hcan]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hC1 : (x.length + 2) ^ agendaExp i + 1 ≤ rem - s1 := by omega
      have hrc := runClocked_evalSteps cap (agendaProg i) x ((x.length + 2) ^ agendaExp i)
        (rem - s1) (by omega) hC1
      rw [hrc]
      have hS2 : s1 + ((x.length + 2) ^ agendaExp i + 1) + 1 ≤ rem := by omega
      simp only [hS2, dite_true]
      cases ho : evalWP (agendaProg i) x ((x.length + 2) ^ agendaExp i) with
      | some b =>
        refine ⟨s1 + ((x.length + 2) ^ agendaExp i + 1) + 1, by omega, ?_⟩
        simp [List.all_cons, canc, hcan, ho]
      | none =>
        have hrem3 : agendaListFuel is.length ws.length B maxWordLen maxExp ≤
            rem - (s1 + ((x.length + 2) ^ agendaExp i + 1) + 1) := by omega
        obtain ⟨s3, hs3le, hs3eq⟩ := ih
          (by omega : rem - (s1 + ((x.length + 2) ^ agendaExp i + 1) + 1) ≤ cap)
          (fun j hj => his j (List.mem_cons_of_mem _ hj)) hrem3
        refine ⟨s1 + ((x.length + 2) ^ agendaExp i + 1) + 1 + s3, by omega, ?_⟩
        rw [hs3eq]
        simp [List.all_cons, canc, hcan, ho]

/-- Single-word fuel bound for `evalCoreSingle` (adding `extraA + 1` when `proper = true`). -/
def coreSingleFuel (n : Nat) (extraA : Nat) : Nat :=
  extraA + 1 + agendaListFuel (coreCap n) (2 * Nat.log 2 (n + 2) + 2) (n + 2) n (coreCap n)

/-- Exact evaluation and step bound for `evalCoreSingle` on any word `y` with `|y| ≤ n` and
`m ≤ coreCap n`. -/
theorem evalCoreSingle_eval {A : Lang} {mA : WordProg} {T_A : Nat → Nat}
    (hdec : DecidesIn mA T_A A) {proper : Bool} {cap n m extraA rem : Nat} {y : Word}
    (hrem : rem ≤ cap) (hy : y.length ≤ n) (hm : m ≤ coreCap n)
    (hTA : proper = true → T_A y.length ≤ extraA)
    (hfuel : coreSingleFuel n extraA ≤ rem) :
    ∃ s, s ≤ coreSingleFuel n extraA ∧
      evalCoreSingle cap (fun q z t _ => evalSteps q z t) mA proper m y rem hrem =
        some ((if proper then A y else true) &&
          (List.range m).all (fun i =>
            isCanceledAt mA i (coreHorizon y.length) (coreCancelBudget y.length) ||
            (evalWP (agendaProg i) y ((y.length + 2) ^ agendaExp i)).isNone), s) := by
  have hws_len : (wordsUpTo (coreHorizon y.length)).length ≤ 2 * Nat.log 2 (n + 2) + 2 :=
    le_trans (wordsUpTo_coreHorizon_le y.length) (by
      have := Nat.log_mono_right (b := 2) (by omega : y.length + 2 ≤ n + 2); omega)
  have hws_bound : ∀ w ∈ wordsUpTo (coreHorizon y.length), w.length ≤ n := by
    intro w hw
    have h1 := (mem_wordsUpTo_iff _ w).mp hw
    cases hy0 : y.length with
    | zero =>
      rw [hy0] at h1
      simp only [coreHorizon, Nat.zero_le, ite_true, Nat.le_zero] at h1
      omega
    | succ k =>
      rw [hy0] at h1
      have hlt := coreHorizon_lt (n := k + 1) (by omega)
      omega
  have hB_le : coreCancelBudget y.length ≤ n + 2 := by unfold coreCancelBudget; omega
  have his : ∀ i ∈ List.range m, agendaExp i ≤ coreCap n := by
    intro i hi
    rw [List.mem_range] at hi
    exact le_trans (agendaExp_le i) (by omega)
  have hmono_cancel : cancelListFuel (wordsUpTo (coreHorizon y.length)).length
        (coreCancelBudget y.length) n (coreCap n) ≤
      cancelListFuel (2 * Nat.log 2 (n + 2) + 2) (n + 2) n (coreCap n) := by
    unfold cancelListFuel
    exact Nat.add_le_add_right (Nat.mul_le_mul hws_len (by omega)) 1
  have hmono_ag : agendaListFuel (List.range m).length (wordsUpTo (coreHorizon y.length)).length
        (coreCancelBudget y.length) n (coreCap n) ≤
      agendaListFuel (coreCap n) (2 * Nat.log 2 (n + 2) + 2) (n + 2) n (coreCap n) := by
    unfold agendaListFuel
    rw [List.length_range]
    exact Nat.add_le_add_right (Nat.mul_le_mul hm (by omega)) 1
  unfold evalCoreSingle
  cases hpr : proper with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.true_and]
    have hf : agendaListFuel (List.range m).length (wordsUpTo (coreHorizon y.length)).length
        (coreCancelBudget y.length) n (coreCap n) ≤ rem := by
      unfold coreSingleFuel at hfuel; omega
    obtain ⟨s, hsle, hseq⟩ := checkAgendaList_eval (mA := mA) (ws := wordsUpTo (coreHorizon y.length))
      (B := coreCancelBudget y.length) (x := y) (is := List.range m) hrem hy hws_bound his hf
    refine ⟨s, by unfold coreSingleFuel; omega, ?_⟩
    simpa [isCanceledAt] using hseq
  | true =>
    simp only [ite_true]
    have hTle : T_A y.length ≤ extraA := hTA hpr
    have hTA_rem : T_A y.length ≤ rem := by unfold coreSingleFuel at hfuel; omega
    have hA_run := hdec y
    unfold evalWP at hA_run
    cases hsA : evalSteps mA y (T_A y.length) with
    | none => rw [hsA] at hA_run; cases hA_run
    | some pA =>
      rw [hsA] at hA_run; simp only [Option.map_some, Option.some.injEq] at hA_run
      have hsAle := evalSteps_le_fuel _ mA y pA.1 pA.2 hsA
      have hsA_rem := evalSteps_mono _ mA y rem pA.1 pA.2 hTA_rem hsA
      rw [hsA_rem]
      have hA1 : pA.2 + 1 ≤ rem := by unfold coreSingleFuel at hfuel; omega
      simp only [hA1, dite_true]
      cases hbA : pA.1 with
      | false =>
        rw [hbA] at hA_run; rw [← hA_run]
        refine ⟨pA.2 + 1, by unfold coreSingleFuel; omega, ?_⟩
        simp
      | true =>
        rw [hbA] at hA_run; rw [← hA_run]
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
        have hf : agendaListFuel (List.range m).length (wordsUpTo (coreHorizon y.length)).length
            (coreCancelBudget y.length) n (coreCap n) ≤ rem - (pA.2 + 1) := by
          unfold coreSingleFuel at hfuel; omega
        obtain ⟨s2, hs2le, hs2eq⟩ := checkAgendaList_eval (mA := mA)
          (ws := wordsUpTo (coreHorizon y.length)) (B := coreCancelBudget y.length)
          (x := y) (is := List.range m) (by omega : rem - (pA.2 + 1) ≤ cap) hy hws_bound his hf
        refine ⟨pA.2 + 1 + s2, by unfold coreSingleFuel; omega, ?_⟩
        rw [hs2eq]
        simp [isCanceledAt]

/-- Exact evaluation and step bound for `countCoreLevel` over a word list `ys`. -/
theorem countCoreLevel_eval {A : Lang} {mA : WordProg} {T_A : Nat → Nat}
    (hdec : DecidesIn mA T_A A) {proper : Bool} {cap n m extraA rem : Nat} {ys : List Word}
    (hrem : rem ≤ cap) (hys : ∀ y ∈ ys, y.length ≤ n) (hm : m ≤ coreCap n)
    (hTA : proper = true → ∀ l ≤ n, T_A l ≤ extraA)
    (hfuel : ys.length * coreSingleFuel n extraA + 1 ≤ rem) :
    ∃ s, s ≤ ys.length * coreSingleFuel n extraA + 1 ∧
      countCoreLevel cap (fun q z t _ => evalSteps q z t) mA proper m ys rem hrem =
        some ((ys.filter (fun y =>
          (if proper then A y else true) &&
          (List.range m).all (fun i =>
            isCanceledAt mA i (coreHorizon y.length) (coreCancelBudget y.length) ||
            (evalWP (agendaProg i) y ((y.length + 2) ^ agendaExp i)).isNone))).length, s) := by
  induction ys generalizing rem with
  | nil =>
    refine ⟨1, by simp, ?_⟩
    unfold countCoreLevel
    have h1 : 1 ≤ rem := by simp at hfuel; omega
    simp [h1]
  | cons y ys ih =>
    have hy : y.length ≤ n := hys y (List.mem_cons_self ..)
    have hsplit : (y :: ys).length * coreSingleFuel n extraA + 1 =
        coreSingleFuel n extraA + (ys.length * coreSingleFuel n extraA + 1) := by
      simp [Nat.succ_mul]; omega
    obtain ⟨s1, hs1le, hs1eq⟩ := evalCoreSingle_eval hdec (proper := proper) hrem hy hm
      (fun hpr => hTA hpr y.length hy) (by omega)
    unfold countCoreLevel
    rw [hs1eq]
    have hs1rem : s1 ≤ rem := by omega
    simp only [hs1rem, dite_true]
    obtain ⟨s2, hs2le, hs2eq⟩ := ih (by omega : rem - s1 ≤ cap)
      (fun u hu => hys u (List.mem_cons_of_mem _ hu)) (by omega)
    refine ⟨s1 + s2, by omega, ?_⟩
    rw [hs2eq]
    simp only [List.filter_cons]
    split_ifs <;> simp

/-- Exact evaluation and step bound for `buildCensusTable` up to `lim ≤ n`. -/
theorem buildCensusTable_eval {A : Lang} {mA : WordProg} {T_A : Nat → Nat}
    (hdec : DecidesIn mA T_A A) {proper nonSparse : Bool} {cap n lim extraA rem : Nat}
    (hrem : rem ≤ cap) (hlim : lim ≤ n)
    (hTA : proper = true → ∀ l ≤ n, T_A l ≤ extraA)
    (hfuel : (wordsUpTo lim).length * coreSingleFuel n extraA + (lim + 1) ≤ rem) :
    ∃ s, s ≤ (wordsUpTo lim).length * coreSingleFuel n extraA + (lim + 1) ∧
      buildCensusTable cap (fun q z t _ => evalSteps q z t) mA proper nonSparse lim rem hrem =
        some (coreTableSpec A mA proper nonSparse lim, s) := by
  induction lim generalizing rem with
  | zero =>
    have hys : ∀ y ∈ wordsOfLen 0, y.length ≤ n := fun y hy => by
      rw [mem_wordsOfLen_length hy]; omega
    obtain ⟨s0, hs0le, hs0eq⟩ := countCoreLevel_eval hdec (proper := proper) (m := 0) hrem hys
      (Nat.zero_le _) hTA (by simpa [wordsUpTo] using hfuel)
    refine ⟨s0, by simpa [wordsUpTo] using hs0le, ?_⟩
    unfold buildCensusTable
    rw [hs0eq]; rfl
  | succ l ih =>
    have hsplit : (wordsUpTo (l + 1)).length * coreSingleFuel n extraA + (l + 1 + 1) =
        ((wordsUpTo l).length * coreSingleFuel n extraA + (l + 1)) +
          ((wordsOfLen (l + 1)).length * coreSingleFuel n extraA + 1) := by
      simp only [wordsUpTo, List.length_append, Nat.add_mul]
      omega
    obtain ⟨s1, hs1le, hs1eq⟩ := ih hrem (by omega) (by omega)
    unfold buildCensusTable
    rw [hs1eq]
    have hs1rem : s1 ≤ rem := by omega
    simp only [hs1rem, dite_true]
    let m := if l + 1 ≤ 3 then 0
      else computeStage nonSparse (coreCap (l + 1))
        ((coreTableSpec A mA proper nonSparse l).take (coreHorizon (l + 1) + 1))
    have hm_le : m ≤ coreCap n := by
      dsimp [m]
      split_ifs with h3
      · exact Nat.zero_le _
      · have hcap_mono : coreCap (l + 1) ≤ coreCap n := coreCap_mono hlim
        unfold computeStage
        cases nonSparse with
        | false => exact le_trans (Nat.min_le_left _ _) hcap_mono
        | true => exact le_trans (le_trans (List.length_filter_le _ _) (by simp)) hcap_mono
    have hys : ∀ y ∈ wordsOfLen (l + 1), y.length ≤ n := fun y hy => by
      rw [mem_wordsOfLen_length hy]; exact hlim
    obtain ⟨s2, hs2le, hs2eq⟩ := countCoreLevel_eval hdec (proper := proper) (m := m)
      (by omega : rem - s1 ≤ cap) hys hm_le hTA (by omega)
    refine ⟨s1 + s2, by omega, ?_⟩
    rw [hs2eq]
    rfl

/-- Total fuel sufficient for `evalWP (.coreSearch mA proper nonSparse) x fuel = some (coreLang ...)`. -/
def coreSearchFuel (n extraA : Nat) : Nat :=
  ((2 * Nat.log 2 (n + 2) + 3) * coreSingleFuel n extraA + (Nat.log 2 (n + 2) + 3)) + 1

/-- Exact decision theorem for `WordProg.coreSearch`: computes `coreLang A mA proper nonSparse`
inside `coreSearchFuel x.length extraA` steps. -/
theorem evalWP_coreSearch_decides {A : Lang} {mA : WordProg} {T_A : Nat → Nat}
    (hdec : DecidesIn mA T_A A) (proper nonSparse : Bool) (extraA : Nat → Nat)
    (hTA : proper = true → ∀ n l, l ≤ n → T_A l ≤ extraA n) :
    DecidesIn (.coreSearch mA proper nonSparse)
      (fun n => coreSearchFuel n (extraA n))
      (coreLang A mA proper nonSparse) := by
  intro x
  dsimp only
  set n := x.length
  set F := coreSearchFuel n (extraA n) - 1
  have hFsucc : coreSearchFuel n (extraA n) = F + 1 := rfl
  unfold evalWP
  rw [hFsucc]
  simp only [evalSteps]
  unfold coreSearchExec
  by_cases h3 : x.length ≤ 3
  · simp only [h3, ite_true]
    have hf : coreSingleFuel n (extraA n) ≤ F := by
      dsimp [F, coreSearchFuel]
      have : 1 * coreSingleFuel n (extraA n) ≤ (2 * Nat.log 2 (n + 2) + 3) * coreSingleFuel n (extraA n) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    obtain ⟨s, _, hseq⟩ := evalCoreSingle_eval hdec (proper := proper) (cap := F) (n := n) (m := 0)
      (extraA := extraA n) le_rfl le_rfl (Nat.zero_le _) (fun hpr => hTA hpr n n le_rfl) hf
    rw [hseq]
    simp [coreLang, coreStageSpec, h3]
  · simp only [h3, ite_false]
    have hhor_lt : coreHorizon n < n := coreHorizon_lt (by omega)
    have hhor_le : coreHorizon n ≤ Nat.log 2 (n + 2) := by
      unfold coreHorizon
      have h3n : ¬ n ≤ 3 := h3
      simp only [h3n, ite_false]
      exact Nat.log_le_self 2 _
    have hws_le : (wordsUpTo (coreHorizon n)).length ≤ 2 * Nat.log 2 (n + 2) + 2 :=
      wordsUpTo_coreHorizon_le n
    have htab_fuel : (wordsUpTo (coreHorizon n)).length * coreSingleFuel n (extraA n) +
        (coreHorizon n + 1) + coreSingleFuel n (extraA n) ≤ F := by
      dsimp [F, coreSearchFuel]
      have hmul : (wordsUpTo (coreHorizon n)).length * coreSingleFuel n (extraA n) ≤
          (2 * Nat.log 2 (n + 2) + 2) * coreSingleFuel n (extraA n) :=
        Nat.mul_le_mul_right _ hws_le
      have hadd : (2 * Nat.log 2 (n + 2) + 2) * coreSingleFuel n (extraA n) +
          coreSingleFuel n (extraA n) = (2 * Nat.log 2 (n + 2) + 3) * coreSingleFuel n (extraA n) :=
        (Nat.succ_mul (2 * Nat.log 2 (n + 2) + 2) _).symm
      omega
    obtain ⟨s1, hs1le, hs1eq⟩ := buildCensusTable_eval hdec (proper := proper)
      (nonSparse := nonSparse) (cap := F) (n := n) (lim := coreHorizon n) (extraA := extraA n)
      le_rfl (Nat.le_of_lt hhor_lt) (fun hpr l hl => hTA hpr n l hl) (by omega)
    rw [hs1eq]
    have hs1F : s1 ≤ F := by omega
    simp only [hs1F, dite_true]
    let m := computeStage nonSparse (coreCap n) (coreTableSpec A mA proper nonSparse (coreHorizon n))
    have hm_le : m ≤ coreCap n := by
      dsimp [m]; unfold computeStage
      cases nonSparse with
      | false => exact Nat.min_le_left _ _
      | true => exact le_trans (List.length_filter_le _ _) (by simp)
    obtain ⟨s2, _, hs2eq⟩ := evalCoreSingle_eval hdec (proper := proper) (cap := F) (n := n) (m := m)
      (extraA := extraA n) (rem := F - s1) (by omega) le_rfl hm_le
      (fun hpr => hTA hpr n n le_rfl) (by omega)
    dsimp only [m] at hs2eq
    rw [hs2eq]
    simp [coreLang, coreStageSpec, h3, n]

private theorem two_pow_step (L k : Nat) :
    2 ^ ((L + 1) * (k + 1)) = 2 ^ ((L + 1) * k) * 2 ^ (L + 1) := by
  rw [Nat.mul_add, Nat.mul_one, Nat.pow_add]

/-- Upper bound `coreSearchFuel n 0 ≤ 2 ^ ((Nat.log 2 (n + 2)) ^ 2 + 34)` for all `n`. -/
theorem coreSearchFuel_zero_le_quadLog (n : Nat) :
    coreSearchFuel n 0 ≤ 2 ^ ((Nat.log 2 (n + 2)) ^ 2 + 34) := by
  set L := Nat.log 2 (n + 2)
  have hn_lt : n + 2 < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by omega) (n + 2)
  have hL_le_pow : L + 1 ≤ 2 ^ (L + 1) := Nat.le_of_lt Nat.lt_two_pow_self
  have hpow_cap : (n + 2) ^ coreCap n ≤ 2 ^ ((L + 1) * (L / 4)) :=
    le_trans (Nat.pow_le_pow_left (by omega) _) (Nat.pow_mul 2 _ _).symm.le
  -- Bound `cancelListFuel`:
  have hL1_le_1 : 2 ^ (L + 1) ≤ 2 ^ ((L + 1) * (L / 4 + 1)) :=
    Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right _ (by omega))
  have hcap_le_1 : (n + 2) ^ coreCap n ≤ 2 ^ ((L + 1) * (L / 4 + 1)) :=
    le_trans hpow_cap (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ (by omega)))
  have hpos1 : 1 ≤ 2 ^ ((L + 1) * (L / 4 + 1)) := Nat.one_le_pow _ _ (by omega)
  have hcf_inner : n + 2 + (n + 2) ^ coreCap n + 3 ≤ 4 * 2 ^ ((L + 1) * (L / 4 + 1)) := by omega
  have hws2 : 2 * L + 2 ≤ 2 * 2 ^ (L + 1) := by omega
  have hcf : cancelListFuel (2 * L + 2) (n + 2) n (coreCap n) ≤
      16 * 2 ^ ((L + 1) * (L / 4 + 2)) := by
    unfold cancelListFuel
    have hpos : 1 ≤ 2 ^ ((L + 1) * (L / 4 + 2)) := Nat.one_le_pow _ _ (by omega)
    have hstep := Nat.mul_le_mul hws2 hcf_inner
    have hrew : 2 * 2 ^ (L + 1) * (4 * 2 ^ ((L + 1) * (L / 4 + 1))) =
        8 * 2 ^ ((L + 1) * (L / 4 + 2)) := by
      rw [mul_const_swap, show 2 * 4 = 8 from rfl, ← two_pow_step L (L / 4 + 1)]
    omega
  -- Bound `coreSingleFuel n 0`:
  have hsf : coreSingleFuel n 0 ≤ 64 * 2 ^ ((L + 1) * (L / 4 + 3)) := by
    unfold coreSingleFuel agendaListFuel
    change 0 + 1 + (coreCap n * (cancelListFuel (2 * L + 2) (n + 2) n (coreCap n) +
        (n + 2) ^ coreCap n + 2) + 1) ≤ 64 * 2 ^ ((L + 1) * (L / 4 + 3))
    have hcap2 : coreCap n ≤ 2 ^ (L + 1) := by unfold coreCap; omega
    have hpos2 : 1 ≤ 2 ^ ((L + 1) * (L / 4 + 2)) := Nat.one_le_pow _ _ (by omega)
    have hcap_le2 : (n + 2) ^ coreCap n ≤ 2 ^ ((L + 1) * (L / 4 + 2)) :=
      le_trans hpow_cap (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ (by omega)))
    have hinner : cancelListFuel (2 * L + 2) (n + 2) n (coreCap n) + (n + 2) ^ coreCap n + 2 ≤
        20 * 2 ^ ((L + 1) * (L / 4 + 2)) := by omega
    have hmul := Nat.mul_le_mul hcap2 hinner
    have hrew : 2 ^ (L + 1) * (20 * 2 ^ ((L + 1) * (L / 4 + 2))) =
        20 * 2 ^ ((L + 1) * (L / 4 + 3)) := by
      rw [Nat.mul_left_comm, Nat.mul_comm (2 ^ (L + 1)), ← two_pow_step L (L / 4 + 2)]
    have hpos3 : 1 ≤ 2 ^ ((L + 1) * (L / 4 + 3)) := Nat.one_le_pow _ _ (by omega)
    omega
  -- Bound `coreSearchFuel n 0`:
  unfold coreSearchFuel
  change ((2 * L + 3) * coreSingleFuel n 0 + (L + 3)) + 1 ≤ 2 ^ (L ^ 2 + 34)
  have h2L3 : 2 * L + 3 ≤ 4 * 2 ^ (L + 1) := by omega
  have hmul := Nat.mul_le_mul h2L3 hsf
  have hrew : 4 * 2 ^ (L + 1) * (64 * 2 ^ ((L + 1) * (L / 4 + 3))) =
      256 * 2 ^ ((L + 1) * (L / 4 + 4)) := by
    rw [mul_const_swap, show 4 * 64 = 256 from rfl, ← two_pow_step L (L / 4 + 3)]
  have hpos4 : 1 ≤ 2 ^ ((L + 1) * (L / 4 + 4)) := Nat.one_le_pow _ _ (by omega)
  have hL_le4 : L + 3 + 1 ≤ 4 * 2 ^ ((L + 1) * (L / 4 + 4)) := by
    have : L + 1 ≤ 2 ^ ((L + 1) * (L / 4 + 4)) :=
      le_trans hL_le_pow (Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right _ (by omega)))
    omega
  have hcomb : (2 * L + 3) * coreSingleFuel n 0 + (L + 3) + 1 ≤
      512 * 2 ^ ((L + 1) * (L / 4 + 4)) := by omega
  have h512 : 512 * 2 ^ ((L + 1) * (L / 4 + 4)) = 2 ^ ((L + 1) * (L / 4 + 4) + 9) := by
    have h9 : 512 = 2 ^ 9 := rfl
    rw [h9, ← Nat.pow_add, Nat.add_comm]
  have hq := quadLog_exp_bound L
  have hfin : 2 ^ ((L + 1) * (L / 4 + 4) + 9) ≤ 2 ^ (L ^ 2 + 34) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-- General `coreLang A mA false nonSparse` always belongs to `InDTIME(2^{(log₂(n+2))² + 34})`
and hence `InSubEXP`, independently of `A`'s own time complexity `T_A`! -/
theorem coreLang_general_inSubEXP {A : Lang} {mA : WordProg} {T_A : Nat → Nat}
    (hdec : DecidesIn mA T_A A) (nonSparse : Bool) :
    InDTIME (fun n => 2 ^ ((Nat.log 2 (n + 2)) ^ 2 + 34)) (coreLang A mA false nonSparse) ∧
    InSubEXP (coreLang A mA false nonSparse) := by
  have hd : InDTIME (fun n => 2 ^ ((Nat.log 2 (n + 2)) ^ 2 + 34)) (coreLang A mA false nonSparse) :=
    inDTIME_mono coreSearchFuel_zero_le_quadLog
      ⟨.coreSearch mA false nonSparse,
        evalWP_coreSearch_decides hdec false nonSparse (fun _ => 0) (fun h => by cases h)⟩
  exact ⟨hd, inSubEXP_of_quadLog hd⟩

/-- Monotone prefix-maximum envelope of any time bound `T_A`. -/
def maxBound (T_A : Nat → Nat) : Nat → Nat
  | 0 => T_A 0
  | n + 1 => max (maxBound T_A n) (T_A (n + 1))

/-- `maxBound T_A n` dominates `T_A l` for every `l ≤ n`. -/
theorem le_maxBound {T_A : Nat → Nat} {l n : Nat} (hl : l ≤ n) : T_A l ≤ maxBound T_A n := by
  induction n, hl using Nat.le_induction with
  | base => cases l <;> simp [maxBound]
  | succ m hm ih => simp only [maxBound]; exact le_trans ih (le_max_left _ _)

/-- Proper `coreLang A mA true nonSparse` is always a subset of `A` and decidable within
`coreSearchFuel n (maxBound T_A n)` steps. -/
theorem coreLang_proper_subset_and_dtime {A : Lang} {mA : WordProg} {T_A : Nat → Nat}
    (hdec : DecidesIn mA T_A A) (nonSparse : Bool) :
    (∀ x, coreLang A mA true nonSparse x = true → A x = true) ∧
    InDTIME (fun n => coreSearchFuel n (maxBound T_A n)) (coreLang A mA true nonSparse) := by
  refine ⟨fun x hx => ?_, ?_⟩
  · unfold coreLang at hx
    simp only [ite_true, Bool.and_eq_true] at hx
    exact hx.1
  · exact ⟨.coreSearch mA true nonSparse,
      evalWP_coreSearch_decides hdec true nonSparse (maxBound T_A)
        (fun _ _ _ hl => le_maxBound hl)⟩

/-! ### Cancellation Semantics and Core Unboundedness Proofs -/

/-- A consistent agenda index `i` is NEVER canceled at any horizon `s` or budget `B`. -/
theorem isCanceledAt_false_of_consistent {A : Lang} {mA : WordProg} {T_A : Nat → Nat}
    (hdec : DecidesIn mA T_A A) {i : Nat}
    (hcons : ConsistentInPoly (agendaProg i) (agendaExp i) A) (s B : Nat) :
    isCanceledAt mA i s B = false := by
  unfold isCanceledAt
  rw [List.any_eq_false]
  intro w _
  cases hA : evalWP mA w B with
  | none => simp
  | some bA =>
    cases hI : evalWP (agendaProg i) w ((w.length + 2) ^ agendaExp i) with
    | none => simp
    | some bI =>
      have eqA : bA = A w := consistentWith_of_decidesIn hdec w B bA hA
      have eqI : bI = A w := hcons w bI hI
      simp [eqA, eqI]

/-- Every inconsistent agenda index `i` is canceled for ALL sufficiently large lengths `n`. -/
theorem isCanceledAt_eventually_true_of_inconsistent {A : Lang} {mA : WordProg} {T_A : Nat → Nat}
    (hdec : DecidesIn mA T_A A) {i : Nat}
    (hinc : ¬ ConsistentInPoly (agendaProg i) (agendaExp i) A) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n →
      isCanceledAt mA i (coreHorizon n) (coreCancelBudget n) = true := by
  unfold ConsistentInPoly at hinc
  push Not at hinc
  obtain ⟨w, b, hbw, hne⟩ := hinc
  obtain ⟨N1, hN1⟩ := coreHorizon_unbounded w.length
  refine ⟨max N1 (T_A w.length), fun n hn => ?_⟩
  have hw_mem : w ∈ wordsUpTo (coreHorizon n) :=
    (mem_wordsUpTo_iff _ w).mpr (hN1 n (le_trans (le_max_left _ _) hn))
  have hB_ge : T_A w.length ≤ coreCancelBudget n := by
    unfold coreCancelBudget
    have := le_trans (le_max_right N1 (T_A w.length)) hn
    omega
  have hA : evalWP mA w (coreCancelBudget n) = some (A w) := evalWP_mono (hdec w) hB_ge
  unfold isCanceledAt
  rw [List.any_eq_true]
  refine ⟨w, hw_mem, ?_⟩
  rw [hA, hbw]
  simp [hne.symm]

/-- Uniform cancellation threshold `N` for ALL inconsistent agenda indices `i < M`. -/
theorem uniform_cancel_threshold {A : Lang} {mA : WordProg} {T_A : Nat → Nat}
    (hdec : DecidesIn mA T_A A) (M : Nat) :
    ∃ (N : Nat) (L : List (WordProg × Nat)),
      (∀ pk ∈ L, ConsistentInPoly pk.1 pk.2 A) ∧
      (∀ i < M, ∀ n ≥ N,
        isCanceledAt mA i (coreHorizon n) (coreCancelBudget n) = true ∨
        (agendaProg i, agendaExp i) ∈ L) := by
  induction M with
  | zero => exact ⟨0, [], ⟨(fun _ h => by cases h), (fun i hi => by omega)⟩⟩
  | succ M ih =>
    obtain ⟨N, L, hLcons, hLcov⟩ := ih
    by_cases hM : ConsistentInPoly (agendaProg M) (agendaExp M) A
    · refine ⟨N, (agendaProg M, agendaExp M) :: L, ?_, ?_⟩
      · intro pk hpk
        rcases List.mem_cons.mp hpk with rfl | hrest
        · exact hM
        · exact hLcons pk hrest
      · intro i hi n hn
        by_cases hiM : i = M
        · subst hiM; exact Or.inr (List.mem_cons_self ..)
        · rcases hLcov i (by omega) n hn with hc | hm
          · exact Or.inl hc
          · exact Or.inr (List.mem_cons_of_mem _ hm)
    · obtain ⟨NM, hNM⟩ := isCanceledAt_eventually_true_of_inconsistent hdec hM
      refine ⟨max N NM, L, hLcons, ?_⟩
      intro i hi n hn
      by_cases hiM : i = M
      · subst hiM; exact Or.inl (hNM n (le_trans (le_max_right _ _) hn))
      · exact hLcov i (by omega) n (le_trans (le_max_left _ _) hn)

/-- If `coreStageSpec` diverges (`∀ M, ∃ N, ∀ n ≥ N, M ≤ coreStageSpec ... n`), then every
`ConsistentInPoly` program halts on at most finitely many elements of `coreLang`. -/
theorem coreLang_consistent_finite_of_unbounded_stage {A : Lang} {mA : WordProg} {T_A : Nat → Nat}
    (hdec : DecidesIn mA T_A A) (proper nonSparse : Bool)
    (hunb : ∀ M : Nat, ∃ N : Nat, ∀ n : Nat, N ≤ n → M ≤ coreStageSpec A mA proper nonSparse n) :
    ∀ (p : WordProg) (k : Nat), ConsistentInPoly p k A →
      IsFiniteLang (fun x =>
        coreLang A mA proper nonSparse x && (evalWP p x ((x.length + 2) ^ k)).isSome) := by
  intro p k hcons
  let idx := agendaCode p k
  obtain ⟨N, hN⟩ := hunb (idx + 1)
  refine ⟨N, fun x hx => ?_⟩
  have hm : idx < coreStageSpec A mA proper nonSparse x.length := by
    have := hN x.length hx; omega
  cases hp : evalWP p x ((x.length + 2) ^ k) with
  | none => simp [hp]
  | some b =>
    have hcons_idx : ConsistentInPoly (agendaProg idx) (agendaExp idx) A := by
      simpa [idx] using hcons
    have hnot_canc : isCanceledAt mA idx (coreHorizon x.length) (coreCancelBudget x.length) = false :=
      isCanceledAt_false_of_consistent hdec hcons_idx _ _
    have hcore_false : coreLang A mA proper nonSparse x = false := by
      unfold coreLang
      rw [Bool.and_eq_false_iff]
      right
      rw [List.all_eq_false]
      refine ⟨idx, List.mem_range.mpr hm, ?_⟩
      simp [idx, hnot_canc, hp]
    simp [hcore_false]

/-- For `nonSparse = false` and `A ∉ InP`, `coreLang A mA proper false` is infinite and its stage
diverges, making it a polynomial complexity core of `A` (proper when `proper = true`). -/
theorem coreLang_infinite_and_polyCore {A : Lang} {mA : WordProg} {T_A : Nat → Nat}
    (hdec : DecidesIn mA T_A A) (hnotP : ¬ InP A) (proper : Bool) :
    IsPolyCore A (coreLang A mA proper false) := by
  let C := coreLang A mA proper false
  -- Step 1: Prove `IsInfiniteLang C` by contradiction.
  have hinf : IsInfiniteLang C := by
    intro hfin
    obtain ⟨Nfin, hNfin⟩ := hfin
    let M0 := 2 ^ (Nfin + 1)
    have hstage_le : ∀ n, coreStageSpec A mA proper false n ≤ M0 := by
      intro n
      unfold coreStageSpec
      split_ifs with h3
      · exact Nat.zero_le _
      · unfold computeStage
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [foldl_add_coreTableSpec]
        exact le_trans (Nat.min_le_right _ _) (census_le_of_finite hNfin _)
    obtain ⟨Ncan, L, hLcons, hLcov⟩ := uniform_cancel_threshold hdec M0
    have hP : InP A := by
      refine inP_of_finite_consistent_cover (L := L) (cutoff := max Nfin Ncan) hLcons ?_
      intro x hx hAx
      by_contra hnone
      push Not at hnone
      have hCx : C x = true := by
        dsimp [C]; unfold coreLang
        have hpr : (if proper then A x else true) = true := by cases proper <;> simp [hAx]
        rw [hpr, Bool.true_and, List.all_eq_true]
        intro i hi
        rw [List.mem_range] at hi
        have hiM : i < M0 := lt_of_lt_of_le hi (hstage_le x.length)
        rcases hLcov i hiM x.length (le_trans (le_max_right _ _) hx) with hcan | hmemL
        · simp [hcan]
        · have hnotSome := hnone (agendaProg i, agendaExp i) hmemL
          have hisNone : (evalWP (agendaProg i) x ((x.length + 2) ^ agendaExp i)).isNone = true := by
            cases hrun : evalWP (agendaProg i) x ((x.length + 2) ^ agendaExp i) with
            | none => rfl
            | some b => rw [hrun] at hnotSome; simp at hnotSome
          simp [hisNone]
      have hfalse := hNfin x (le_trans (le_max_left _ _) hx)
      rw [hfalse] at hCx
      exact Bool.noConfusion hCx
    exact hnotP hP
  -- Step 2: Deduce unboundedness of `coreStageSpec` from `IsInfiniteLang C`.
  have hunb : ∀ M : Nat, ∃ N : Nat, ∀ n : Nat, N ≤ n → M ≤ coreStageSpec A mA proper false n := by
    intro M
    obtain ⟨nC, hnC⟩ := census_unbounded_of_infinite hinf M
    obtain ⟨N1, hN1⟩ := coreCap_unbounded M
    obtain ⟨N2, hN2⟩ := coreHorizon_unbounded nC
    refine ⟨max 4 (max N1 N2), fun n hn => ?_⟩
    have hgt3 : ¬ n ≤ 3 := by
      have := le_trans (le_max_left 4 _) hn; omega
    unfold coreStageSpec
    simp only [hgt3, ite_false]
    unfold computeStage
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [foldl_add_coreTableSpec]
    have hcap : M ≤ coreCap n := hN1 n (le_trans (le_max_left N1 N2) (le_trans (le_max_right 4 _) hn))
    have hhor : nC ≤ coreHorizon n :=
      hN2 n (le_trans (le_max_right N1 N2) (le_trans (le_max_right 4 _) hn))
    exact Nat.le_min.mpr ⟨hcap, le_trans hnC (census_mono C hhor)⟩
  exact ⟨hinf, coreLang_consistent_finite_of_unbounded_stage hdec proper false hunb⟩

/-- **Flagship Theorem 1 (Orponen–Schöning 1986 — Subexponential-Time Recognizable Infinite Core):**
For EVERY decidable language `A ∉ InP`:
1. `A` possesses an infinite polynomial complexity core `C` (`IsPolyCore A C`) that is decidable in
   `DTIME(2^{(log₂(n+2))² + 34})` and hence in `InSubEXP` (and in `InDTIME g` for EVERY growth bound
   `g` dominating `2^{(log₂(n+2))² + 34}`), independent of how slow `A`'s own decider is;
2. `A` ALSO possesses an infinite **proper** polynomial complexity core `C_prop ⊆ A`
   (`IsProperPolyCore A C_prop`), decidable within `coreSearchFuel n (maxBound T_A n)` steps
   (which is in `InSubEXP` whenever `A ∈ InSubEXP`, and in `InEXP` whenever `A ∈ InEXP`). -/
theorem os86_subexp_core_of_not_p {A : Lang} (hdecA : IsDecidable A) (hnotP : ¬ InP A) :
    (∃ C : Lang,
      IsPolyCore A C ∧
      InDTIME (fun n => 2 ^ ((Nat.log 2 (n + 2)) ^ 2 + 34)) C ∧
      InSubEXP C ∧
      (∀ g : Nat → Nat, (∀ n, 2 ^ ((Nat.log 2 (n + 2)) ^ 2 + 34) ≤ g n) → InDTIME g C)) ∧
    (∃ C_prop : Lang, IsProperPolyCore A C_prop ∧ IsDecidable C_prop) := by
  obtain ⟨mA, T_A, hdec⟩ := hdecA
  have hgen_sub := coreLang_general_inSubEXP hdec false
  have hgen_core := coreLang_infinite_and_polyCore hdec hnotP false
  have hprop_sub := coreLang_proper_subset_and_dtime hdec false
  have hprop_core := coreLang_infinite_and_polyCore hdec hnotP true
  refine ⟨⟨coreLang A mA false false, hgen_core, hgen_sub.1, hgen_sub.2,
      fun g hg => inDTIME_mono hg hgen_sub.1⟩,
    ⟨coreLang A mA true false, ⟨hprop_sub.1, hprop_core⟩, ?_⟩⟩
  obtain ⟨p, hp⟩ := hprop_sub.2
  exact ⟨p, _, hp⟩

/-- For `nonSparse = true` and any decidable `B ∉ InAPT`, `coreLang B mB false true` is a
**non-sparse** polynomial complexity core of `B` recognizable in `InSubEXP`. -/
theorem coreLang_nonSparse_of_not_inAPT {B : Lang} {mB : WordProg} {T_B : Nat → Nat}
    (hdec : DecidesIn mB T_B B) (hnotAPT : ¬ InAPT B) :
    IsPolyCore B (coreLang B mB false true) ∧
    IsNonSparse (coreLang B mB false true) ∧
    InDTIME (fun n => 2 ^ ((Nat.log 2 (n + 2)) ^ 2 + 34)) (coreLang B mB false true) ∧
    InSubEXP (coreLang B mB false true) := by
  let C := coreLang B mB false true
  -- Step 1: Prove `IsNonSparse C` by contradiction.
  have hns : IsNonSparse C := by
    intro hsp
    obtain ⟨d0, hd0⟩ := hsp
    -- Every `d ≥ d0` fails the filter in `computeStage true`, so `coreStageSpec ... n ≤ d0`!
    have hstage_le : ∀ n, coreStageSpec B mB false true n ≤ d0 := by
      intro n
      unfold coreStageSpec
      split_ifs with h3
      · exact Nat.zero_le _
      · unfold computeStage
        simp only [ite_true]
        have hpref := scanl_coreTableSpec_getD B mB false true (coreHorizon n)
        set pred : Nat → Bool := fun d =>
          (List.range (((coreTableSpec B mB false true (coreHorizon n)).scanl (· + ·) 0).tail).length).any
            (fun l => (l + 2) ^ d <
              (((coreTableSpec B mB false true (coreHorizon n)).scanl (· + ·) 0).tail).getD l 0)
        have hlt_d0 : ∀ d ∈ (List.range (coreCap n)).filter pred, d < d0 := by
          intro d hd
          rw [List.mem_filter, List.mem_range] at hd
          have hany := List.any_eq_true.mp hd.2
          obtain ⟨l, hl, hlt⟩ := hany
          rw [List.mem_range, hpref.1] at hl
          rw [hpref.2 l (by omega)] at hlt
          have hcen := hd0 l
          by_contra hge
          push Not at hge
          have hpow : (l + 2) ^ d0 ≤ (l + 2) ^ d := Nat.pow_le_pow_right (by omega) hge
          have : (l + 2) ^ d < census C l := by simpa using hlt
          omega
        have hsub : ((List.range (coreCap n)).filter pred).length ≤ (List.range d0).length :=
          nodup_length_le_of_subset ((List.nodup_range).filter pred)
            (fun a ha => List.mem_range.mpr (hlt_d0 a ha))
        simpa [List.length_range] using hsub
    obtain ⟨Ncan, L, hLcons, hLcov⟩ := uniform_cancel_threshold hdec d0
    -- Uncovered set of `L` is contained in `{|x| < Ncan} ∪ C`, hence is sparse!
    have hshort_sp : IsSparseDensity (fun x => decide (x.length < Ncan)) :=
      isSparseDensity_of_finite ⟨Ncan, fun x hx => by simp; omega⟩
    have huncov_sp : IsSparseDensity (fun x =>
        decide (∀ pk ∈ L, (evalWP pk.1 x ((x.length + 2) ^ pk.2)).isSome = false)) := by
      refine isSparseDensity_of_subset (T := fun x => decide (x.length < Ncan) || C x) ?_
        (isSparseDensity_or hshort_sp ⟨d0, hd0⟩)
      intro x hx
      simp only [decide_eq_true_eq] at hx
      by_cases hlt : x.length < Ncan
      · simp [hlt]
      · simp only [Bool.or_eq_true]
        right
        dsimp [C]; unfold coreLang
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.true_and, List.all_eq_true]
        intro i hi
        rw [List.mem_range] at hi
        have hid0 : i < d0 := lt_of_lt_of_le hi (hstage_le x.length)
        rcases hLcov i hid0 x.length (by omega) with hcan | hmemL
        · simp [hcan]
        · have hnotSome := hx (agendaProg i, agendaExp i) hmemL
          have hisNone : (evalWP (agendaProg i) x ((x.length + 2) ^ agendaExp i)).isNone = true := by
            cases hrun : evalWP (agendaProg i) x ((x.length + 2) ^ agendaExp i) with
            | none => rfl
            | some b => rw [hrun] at hnotSome; simp at hnotSome
          simp [hisNone]
    exact hnotAPT (inAPT_of_sparse_consistent_cover hLcons huncov_sp)
  -- Step 2: Deduce unboundedness of `coreStageSpec B mB false true` from `IsNonSparse C`.
  have hunb : ∀ M : Nat, ∃ N : Nat, ∀ n : Nat, N ≤ n → M ≤ coreStageSpec B mB false true n := by
    intro M
    -- For every `d < M`, there is `ℓ_d` with `(ℓ_d + 2) ^ d < census C ℓ_d`.
    have hex_all : ∀ K : Nat, ∃ Lmax : Nat, ∀ d < K, ∃ l ≤ Lmax, (l + 2) ^ d < census C l := by
      intro K
      induction K with
      | zero => exact ⟨0, fun _ h => by omega⟩
      | succ K ih =>
        obtain ⟨Lm, hLm⟩ := ih
        obtain ⟨lK, hlK⟩ := (isNonSparse_iff C).mp hns K
        refine ⟨max Lm lK, fun d hd => ?_⟩
        by_cases hdK : d = K
        · subst hdK; exact ⟨lK, le_max_right _ _, hlK⟩
        · obtain ⟨l, hl, hlt⟩ := hLm d (by omega)
          exact ⟨l, le_trans hl (le_max_left _ _), hlt⟩
    obtain ⟨Lmax, hLmax⟩ := hex_all M
    obtain ⟨N1, hN1⟩ := coreCap_unbounded M
    obtain ⟨N2, hN2⟩ := coreHorizon_unbounded Lmax
    refine ⟨max 4 (max N1 N2), fun n hn => ?_⟩
    have hgt3 : ¬ n ≤ 3 := by have := le_trans (le_max_left 4 _) hn; omega
    have hcap : M ≤ coreCap n :=
      hN1 n (le_trans (le_max_left N1 N2) (le_trans (le_max_right 4 _) hn))
    have hhor : Lmax ≤ coreHorizon n :=
      hN2 n (le_trans (le_max_right N1 N2) (le_trans (le_max_right 4 _) hn))
    unfold coreStageSpec
    simp only [hgt3, ite_false]
    unfold computeStage
    simp only [ite_true]
    have hpref := scanl_coreTableSpec_getD B mB false true (coreHorizon n)
    set pred : Nat → Bool := fun d =>
      (List.range (((coreTableSpec B mB false true (coreHorizon n)).scanl (· + ·) 0).tail).length).any
        (fun l => (l + 2) ^ d <
          (((coreTableSpec B mB false true (coreHorizon n)).scanl (· + ·) 0).tail).getD l 0)
    have hall : ∀ d < M, pred d = true := by
      intro d hd
      obtain ⟨l, hl, hlt⟩ := hLmax d hd
      dsimp [pred]
      rw [List.any_eq_true]
      refine ⟨l, List.mem_range.mpr (by rw [hpref.1]; omega), ?_⟩
      rw [hpref.2 l (by omega)]
      simpa using hlt
    have hge_M : M ≤ ((List.range (coreCap n)).filter pred).length := by
      have hinc : ∀ d ∈ List.range M, d ∈ (List.range (coreCap n)).filter pred := by
        intro d hd
        rw [List.mem_range] at hd
        exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), hall d hd⟩
      have := nodup_length_le_of_subset List.nodup_range hinc
      simpa [List.length_range] using this
    exact hge_M
  have hsub := coreLang_general_inSubEXP hdec true
  exact ⟨⟨isInfiniteLang_of_nonSparse hns,
    coreLang_consistent_finite_of_unbounded_stage hdec false true hunb⟩,
    hns, hsub.1, hsub.2⟩

/-! ## Section 3: Flagship Theorem 2 — Non-Sparse `SubEXP` Cores for `NP`-Complete Sets Under `P ≠ NP` -/

/-- `P ≠ NP` in our concrete clocked `WordProg` model. -/
def PNeqNP : Prop := ∃ L : Lang, InNP L ∧ ¬ InP L

/-- Polynomial-time many-one `NP`-hardness. -/
def IsNPHard (B : Lang) : Prop := ∀ A : Lang, InNP A → PolyManyOneRed A B

/-- Polynomial-time many-one `NP`-completeness. -/
def IsNPComplete (B : Lang) : Prop := InNP B ∧ IsNPHard B

/-- Canonical prefix-witness universal `NP` language: accepts `pair4Word eW xW (1^t) pW` iff
`|pW| ≤ t` and some length-`(t - |pW|)` suffix `suf` makes `decodeWP e` accept `pairWord xW (pW ++ suf)`
within `leafClock xW.length t` steps. -/
def univNPLang (w : Word) : Bool :=
  match unpair4Word w with
  | none => false
  | some (eW, xW, tW, pW) =>
    if tW != unaryWord tW.length || tW.length < pW.length then false
    else
      (wordsOfLen (tW.length - pW.length)).any (fun suf =>
        evalWP (decodeWP (decodeNatWord eW)) (pairWord xW (pW ++ suf))
          (leafClock xW.length tW.length) == some true)

/-- Exact existential characterization of `univNPLang` on well-formed 4-tuples. -/
theorem univNPLang_pair4_iff (eW xW pW : Word) (t : Nat) :
    univNPLang (pair4Word eW xW (unaryWord t) pW) = true ↔
      pW.length ≤ t ∧ ∃ suf : Word, suf.length = t - pW.length ∧
        evalWP (decodeWP (decodeNatWord eW)) (pairWord xW (pW ++ suf))
          (leafClock xW.length t) = some true := by
  unfold univNPLang
  rw [unpair4Word_pair4Word]
  simp only [unaryWord_length, bne_self_eq_false, Bool.false_or, decide_eq_true_eq]
  by_cases hle : pW.length ≤ t
  · have hlt : ¬ t < pW.length := by omega
    simp only [hlt, ite_false, List.any_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨suf, hmem, hev⟩
      exact ⟨hle, suf, (mem_wordsOfLen_iff _ suf).mp hmem, hev⟩
    · rintro ⟨_, suf, hsuf, hev⟩
      exact ⟨suf, (mem_wordsOfLen_iff _ suf).mpr hsuf, hev⟩
  · have hlt : t < pW.length := by omega
    simp [hlt, hle]

/-- At full leaf length `pW.length = t`, `univNPLang` reduces to a single `evalWP` check. -/
theorem univNPLang_leaf_iff (eW xW pW : Word) (t : Nat) (hlen : pW.length = t) :
    univNPLang (pair4Word eW xW (unaryWord t) pW) = true ↔
      evalWP (decodeWP (decodeNatWord eW)) (pairWord xW pW) (leafClock xW.length t) = some true := by
  rw [univNPLang_pair4_iff]
  constructor
  · rintro ⟨_, suf, hsuf, hev⟩
    have h0 : suf = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst h0; simpa using hev
  · intro hev
    exact ⟨by omega, [], by simp; omega, by simpa using hev⟩

/-- One-step binary prefix-expansion preserves `univNPLang` witness existence. -/
theorem univNPLang_expand_iff (eW xW : Word) (t : Nat) (q : Word) (hql : q.length < t) :
    univNPLang (pair4Word eW xW (unaryWord t) q) = true ↔
      univNPLang (pair4Word eW xW (unaryWord t) (q ++ [false])) = true ∨
      univNPLang (pair4Word eW xW (unaryWord t) (q ++ [true])) = true := by
  rw [univNPLang_pair4_iff, univNPLang_pair4_iff, univNPLang_pair4_iff]
  constructor
  · rintro ⟨_, suf, hsuf, hev⟩
    cases suf with
    | nil => simp at hsuf; omega
    | cons b bs =>
      have hlen : (q ++ [b]).length ≤ t := by simp; omega
      have hbs : bs.length = t - (q ++ [b]).length := by simp at hsuf ⊢; omega
      have happ : q ++ b :: bs = (q ++ [b]) ++ bs := by simp
      rw [happ] at hev
      cases b
      · exact Or.inl ⟨hlen, bs, hbs, hev⟩
      · exact Or.inr ⟨hlen, bs, hbs, hev⟩
  · rintro (⟨_, bs, hbs, hev⟩ | ⟨_, bs, hbs, hev⟩)
    · refine ⟨by omega, false :: bs, by simp at hbs ⊢; omega, ?_⟩
      simpa using hev
    · refine ⟨by omega, true :: bs, by simp at hbs ⊢; omega, ?_⟩
      simpa using hev

/-- Exact length of `pair4Word a b c d`. -/
theorem pair4Word_length (a b c d : Word) :
    (pair4Word a b c d).length = 2 * a.length + 2 * b.length + 2 * c.length + d.length + 6 := by
  simp only [pair4Word, pairWord_length]; omega

private theorem doubleBits_append_bit (l : List Bool) (b : Bool) :
    doubleBits (l ++ [b]) = doubleBits l ++ [b, b] := by
  induction l with
  | nil => cases b <;> rfl
  | cons a as ih => cases a <;> simp [doubleBits, ih]

private theorem unpairWordAux_spec (n : Nat) :
    ∀ acc rest u v : Word, rest.length ≤ n → unpairWordAux acc rest = some (u, v) →
      doubleBits acc.reverse ++ rest = doubleBits u ++ [false, true] ++ v ∧
      u.length ≤ acc.length + rest.length := by
  induction n with
  | zero =>
    intro acc rest u v hlen h'
    cases rest with
    | nil => simp [unpairWordAux] at h'
    | cons _ _ => simp at hlen
  | succ n ihn =>
    intro acc rest u v hlen h'
    cases rest with
    | nil => simp [unpairWordAux] at h'
    | cons b1 r1 =>
      cases r1 with
      | nil => simp [unpairWordAux] at h'
      | cons b2 r2 =>
        cases b1 <;> cases b2 <;> simp only [unpairWordAux] at h'
        · have hrec := ihn (false :: acc) r2 u v (by simp at hlen; omega) h'
          refine ⟨?_, by simp at hrec ⊢; omega⟩
          simpa [List.reverse_cons, doubleBits_append_bit, List.append_assoc] using hrec.1
        · injection h' with hpair
          have hu : acc.reverse = u := congrArg Prod.fst hpair
          have hv : r2 = v := congrArg Prod.snd hpair
          subst hu hv
          exact ⟨by simp [List.append_assoc], by simp⟩
        · cases h'
        · have hrec := ihn (true :: acc) r2 u v (by simp at hlen; omega) h'
          refine ⟨?_, by simp at hrec ⊢; omega⟩
          simpa [List.reverse_cons, doubleBits_append_bit, List.append_assoc] using hrec.1

private theorem unpairWord_spec {z u v : Word} (h : unpairWord z = some (u, v)) :
    pairWord u v = z ∧ u.length ≤ z.length := by
  have hs := unpairWordAux_spec z.length [] z u v le_rfl h
  exact ⟨by simpa [pairWord, doubleBits] using hs.1.symm, by simpa using hs.2⟩

/-- Upper bound on lengths of components decoded by `unpair4Word`. -/
theorem unpair4Word_lengths {w eW xW tW pW : Word}
    (h : unpair4Word w = some (eW, xW, tW, pW)) :
    eW.length ≤ w.length ∧ xW.length ≤ w.length ∧ tW.length ≤ w.length ∧ pW.length ≤ w.length ∧
      pair4Word eW xW tW pW = w := by
  unfold unpair4Word at h
  cases h1 : unpairWord w with
  | none => rw [h1] at h; cases h
  | some p1 =>
    rcases p1 with ⟨a1, r1⟩
    rw [h1] at h; dsimp only at h
    cases h2 : unpairWord r1 with
    | none => rw [h2] at h; cases h
    | some p2 =>
      rcases p2 with ⟨a2, r2⟩
      rw [h2] at h; dsimp only at h
      cases h3 : unpairWord r2 with
      | none => rw [h3] at h; cases h
      | some p3 =>
        rcases p3 with ⟨a3, a4⟩
        rw [h3] at h; dsimp only at h; injection h with heq
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨he1, he2, he3, he4⟩
        subst he1 he2 he3 he4
        have hEq : pair4Word a1 a2 a3 a4 = w := by
          unfold pair4Word
          rw [(unpairWord_spec h3).1, (unpairWord_spec h2).1, (unpairWord_spec h1).1]
        have hlen := pair4Word_length a1 a2 a3 a4
        rw [hEq] at hlen
        exact ⟨by omega, by omega, by omega, by omega, hEq⟩

/-! ### Exact Linear-Time Evaluation of `prunedBFS .id (.const false/true) 0` -/

private theorem prunedBFS_4w_le_fuel (n : Nat) : 4 * n + 36 ≤ (4 * n + 36) ^ 2 + 23 := by
  have h : 4 * n + 36 ≤ (4 * n + 36) ^ 2 := by
    rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
  omega

private theorem leafClock_le_prunedBFS_fuel_arith (A w : Nat) (hw : w ≤ A) :
    A * A + (w + 10) ≤ (A + 4) * (A + 4) := by
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega

private theorem leafClock_le_prunedBFS_fuel {a b w : Nat} (ha : a ≤ w) (hb : b ≤ w) :
    leafClock a b + w + 10 ≤ (4 * w + 36) ^ 2 + 23 := by
  unfold leafClock
  have h1 : (2 * a + 2 * b + 32) ^ 2 ≤ (4 * w + 32) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h2 := leafClock_le_prunedBFS_fuel_arith (4 * w + 32) w (by omega)
  rw [← Nat.pow_two (4 * w + 32), ← Nat.pow_two (4 * w + 32 + 4),
    show 4 * w + 32 + 4 = 4 * w + 36 by omega] at h2
  omega

private theorem prunedBFS_good_of_not_bad {tW q : Word}
    (hbad : (tW != unaryWord tW.length || decide (tW.length < q.length)) = true → False) :
    tW = unaryWord tW.length ∧ q.length ≤ tW.length := by
  have hb := Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr hbad)
  exact ⟨by simpa [bne_eq_false_iff_eq] using hb.1,
    by have := of_decide_eq_false hb.2; omega⟩

/-- Exact behavior of `prunedBFS .id (.const false) 0`: checks well-formedness, `q.length = tW.length`,
and `evalWP eProg (pairWord xW q) (leafClock xW.length tW.length) == some true` in
`(4 * w.length + 36) ^ 2 + 24` steps. -/
theorem evalWP_prunedBFS_false_zero (w : Word) {fuel : Nat}
    (hf : (4 * w.length + 36) ^ 2 + 24 ≤ fuel) :
    evalWP (.prunedBFS .id (.const false) 0) w fuel =
      some (match unpair4Word w with
        | none => false
        | some (eW, xW, tW, q) =>
          if tW != unaryWord tW.length || tW.length != q.length then false
          else evalWP (decodeWP (decodeNatWord eW)) (pairWord xW q)
            (leafClock xW.length tW.length) == some true) := by
  cases fuel with
  | zero => omega
  | succ F =>
    unfold evalWP
    simp only [evalSteps]
    unfold prunedBFSExec
    have hFbig : 4 * w.length + 36 ≤ F := le_trans (prunedBFS_4w_le_fuel w.length) (by omega)
    have h0 : w.length + 1 ≤ F := by omega
    simp only [h0, dite_true]
    cases hu : unpair4Word w with
    | none => simp
    | some tup =>
      rcases tup with ⟨eW, xW, tW, q⟩
      have hlen := unpair4Word_lengths hu
      dsimp only
      by_cases hbad : (tW != unaryWord tW.length || decide (tW.length < q.length)) = true
      · simp only [hbad, ite_true, Option.map_some, Option.some.injEq]
        rw [Bool.or_eq_true] at hbad
        rcases hbad with hne | hlt
        · simp [hne]
        · have : tW.length < q.length := of_decide_eq_true hlt
          have hne : (tW.length != q.length) = true := bne_iff_ne.mpr (by omega)
          simp [hne]
      · simp only [hbad, Bool.false_eq_true, ↓reduceIte]
        have hgood := prunedBFS_good_of_not_bad hbad
        by_cases hEq : q.length = tW.length
        · have hdiff : tW.length - q.length = 0 := by omega
          rw [hdiff]
          unfold prunedBFSLoop prunedBFSLeaves
          dsimp only
          have hlc_le : leafClock xW.length tW.length + w.length + 10 ≤ F :=
            le_trans (leafClock_le_prunedBFS_fuel hlen.2.1 hlen.2.2.1) (by omega)
          have hrc := runClocked_evalSteps F (decodeWP (decodeNatWord eW)) (pairWord xW q)
            (leafClock xW.length tW.length) (F - (w.length + 1)) (by omega) (by omega)
          rw [hrc]
          have hs1 : leafClock xW.length tW.length + 1 ≤ F - (w.length + 1) := by omega
          simp only [hs1, dite_true]
          have h1r : 1 ≤ F - (w.length + 1) - (leafClock xW.length tW.length + 1) := by omega
          have hne_f : (tW != unaryWord tW.length || tW.length != q.length) = false := by
            have h1 : (tW != unaryWord tW.length) = false := bne_eq_false_iff_eq.mpr hgood.1
            have h2 : (tW.length != q.length) = false := bne_eq_false_iff_eq.mpr hEq.symm
            simp only [h1, h2, Bool.or_self]
          cases hacc : (evalWP (decodeWP (decodeNatWord eW)) (pairWord xW q)
              (leafClock xW.length tW.length) == some true) with
          | true =>
            have hacc' : (Option.map Prod.fst (evalSteps (decodeWP (decodeNatWord eW))
                (pairWord xW q) (leafClock xW.length tW.length)) == some true) = true := hacc
            simp only [Option.map_some, hne_f, Bool.false_eq_true, ↓reduceIte, hacc']
          | false =>
            have hacc' : (Option.map Prod.fst (evalSteps (decodeWP (decodeNatWord eW))
                (pairWord xW q) (leafClock xW.length tW.length)) == some true) = false := hacc
            unfold prunedBFSLeaves
            simp only [Bool.false_eq_true, ↓reduceIte, h1r, Option.map_some, hne_f, hacc']
        · have hlt : q.length < tW.length := by omega
          have hdiff : tW.length - q.length = (tW.length - q.length - 1) + 1 := by omega
          rw [hdiff]
          have hloop_nil : ∀ lv rem (hr : rem ≤ F), lv + 1 ≤ rem →
              ∃ s, s ≤ lv + 1 ∧
                prunedBFSLoop F (fun q y t _ => evalSteps q y t) .id (.const false) 0
                  eW xW tW tW.length lv [] rem hr = some (false, s) := by
            intro lv
            induction lv with
            | zero =>
              intro rem hr hrem
              refine ⟨1, le_rfl, ?_⟩
              unfold prunedBFSLoop prunedBFSLeaves
              have h1 : 1 ≤ rem := by omega
              simp [h1]
            | succ lv ihlv =>
              intro rem hr hrem
              unfold prunedBFSLoop expandFrontier
              simp only [List.flatMap_nil]
              unfold prunedBFSStep
              have h1 : 1 ≤ rem := by omega
              simp only [h1, ite_true, List.reverse_nil, dite_true]
              obtain ⟨s2, hs2le, hs2eq⟩ := ihlv (rem - 1) (by omega) (by omega)
              refine ⟨1 + s2, by omega, ?_⟩
              rw [hs2eq]
          have hne_t : (tW != unaryWord tW.length || tW.length != q.length) = true := by
            have : (tW.length != q.length) = true := bne_iff_ne.mpr (by omega)
            simp [this]
          simp only [hne_t, ite_true]
          unfold prunedBFSLoop expandFrontier
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
          have hlen_c : ∀ b : Bool, (pair4Word eW xW tW (q ++ [b])).length = w.length + 1 := by
            intro b
            have h1 := pair4Word_length eW xW tW (q ++ [b])
            have h2 := pair4Word_length eW xW tW q
            rw [hlen.2.2.2.2] at h2
            simp only [List.length_append, List.length_singleton] at h1
            omega
          have hstep1 : ∀ (b : Bool) (rem : Nat) (hr : rem ≤ F) (rest : List Word),
              w.length + 8 ≤ rem →
              prunedBFSStep F (fun q y t _ => evalSteps q y t) .id (.const false) 0
                eW xW tW [] [] ((q ++ [b]) :: rest) rem hr =
              match prunedBFSStep F (fun q y t _ => evalSteps q y t) .id (.const false) 0
                  eW xW tW [] [] rest (rem - (w.length + 6)) (by omega) with
              | none => none
              | some (res, s3) => some (res, (w.length + 6) + s3) := by
            intro b rem hr rest hrem
            conv_lhs => unfold prunedBFSStep
            simp only [evalFn, fnCost, hlen_c b, Nat.pow_zero, List.length_nil, zero_mul, zero_add]
            have h1 : w.length + 1 + 1 + 1 ≤ rem := by omega
            simp only [h1, dite_true]
            rw [runClocked_const F false (pair4Word eW xW tW (q ++ [b]))
              (rem - (w.length + 1 + 1 + 1)) (by omega) (by omega)]
            have h2 : w.length + 1 + 1 + 1 + 2 + 1 ≤ rem := by omega
            simp only [h2, dite_true, show w.length + 1 + 1 + 1 + 2 + 1 = w.length + 6 by omega]
            rfl
          rw [hstep1 false (F - (w.length + 1)) (by omega) [q ++ [true]] (by omega)]
          rw [hstep1 true (F - (w.length + 1) - (w.length + 6)) (by omega) [] (by omega)]
          have hnil : prunedBFSStep F (fun q y t _ => evalSteps q y t) .id (.const false) 0
              eW xW tW [] [] [] (F - (w.length + 1) - (w.length + 6) - (w.length + 6)) (by omega) =
              some (.inr [], 1) := by
            unfold prunedBFSStep
            have h1 : 1 ≤ F - (w.length + 1) - (w.length + 6) - (w.length + 6) := by omega
            simp [h1]
          rw [hnil]
          have hs1 : w.length + 6 + (w.length + 6 + 1) ≤ F - (w.length + 1) := by omega
          simp only [hs1, dite_true]
          obtain ⟨s2, _, hs2eq⟩ := hloop_nil (tW.length - q.length - 1)
            (F - (w.length + 1) - (w.length + 6 + (w.length + 6 + 1))) (by omega) (by omega)
          rw [hs2eq]
          simp

/-- Exact behavior of `prunedBFS .id (.const true) 0`: checks well-formedness and `q.length ≤ tW.length`,
immediately returning `true` if `q.length < tW.length` and otherwise running leaf evaluation,
all within `(4 * w.length + 36) ^ 2 + 24` steps. -/
theorem evalWP_prunedBFS_true_zero (w : Word) {fuel : Nat}
    (hf : (4 * w.length + 36) ^ 2 + 24 ≤ fuel) :
    evalWP (.prunedBFS .id (.const true) 0) w fuel =
      some (match unpair4Word w with
        | none => false
        | some (eW, xW, tW, q) =>
          if tW != unaryWord tW.length || tW.length < q.length then false
          else if q.length < tW.length then true
          else evalWP (decodeWP (decodeNatWord eW)) (pairWord xW q)
            (leafClock xW.length tW.length) == some true) := by
  cases fuel with
  | zero => omega
  | succ F =>
    unfold evalWP
    simp only [evalSteps]
    unfold prunedBFSExec
    have hFbig : 4 * w.length + 36 ≤ F := le_trans (prunedBFS_4w_le_fuel w.length) (by omega)
    have h0 : w.length + 1 ≤ F := by omega
    simp only [h0, dite_true]
    cases hu : unpair4Word w with
    | none => simp
    | some tup =>
      rcases tup with ⟨eW, xW, tW, q⟩
      have hlen := unpair4Word_lengths hu
      dsimp only
      by_cases hbad : (tW != unaryWord tW.length || decide (tW.length < q.length)) = true
      · simp [hbad]
      · simp only [hbad, Bool.false_eq_true, ↓reduceIte]
        have hgood := prunedBFS_good_of_not_bad hbad
        by_cases hlt : q.length < tW.length
        · simp only [hlt, ite_true]
          have hdiff : tW.length - q.length = (tW.length - q.length - 1) + 1 := by omega
          rw [hdiff]
          unfold prunedBFSLoop expandFrontier
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
          unfold prunedBFSStep
          have hlen_c : (pair4Word eW xW tW (q ++ [false])).length = w.length + 1 := by
            have h1 := pair4Word_length eW xW tW (q ++ [false])
            have h2 := pair4Word_length eW xW tW q
            rw [hlen.2.2.2.2] at h2
            simp only [List.length_append, List.length_singleton] at h1
            omega
          simp only [evalFn, fnCost, hlen_c, Nat.pow_zero, List.length_nil, zero_mul, zero_add]
          have h1 : w.length + 1 + 1 + 1 ≤ F - (w.length + 1) := by omega
          simp only [h1, dite_true]
          rw [runClocked_const F true (pair4Word eW xW tW (q ++ [false]))
            (F - (w.length + 1) - (w.length + 1 + 1 + 1)) (by omega) (by omega)]
          have h2 : w.length + 1 + 1 + 1 + 2 + 1 ≤ F - (w.length + 1) := by omega
          simp only [h2, dite_true]
          simp
        · have hEq : q.length = tW.length := by omega
          have hdiff : tW.length - q.length = 0 := by omega
          simp only [hlt, ite_false]
          rw [hdiff]
          unfold prunedBFSLoop prunedBFSLeaves
          dsimp only
          have hlc_le : leafClock xW.length tW.length + w.length + 10 ≤ F :=
            le_trans (leafClock_le_prunedBFS_fuel hlen.2.1 hlen.2.2.1) (by omega)
          have hrc := runClocked_evalSteps F (decodeWP (decodeNatWord eW)) (pairWord xW q)
            (leafClock xW.length tW.length) (F - (w.length + 1)) (by omega) (by omega)
          rw [hrc]
          have hs1 : leafClock xW.length tW.length + 1 ≤ F - (w.length + 1) := by omega
          simp only [hs1, dite_true]
          have h1r : 1 ≤ F - (w.length + 1) - (leafClock xW.length tW.length + 1) := by omega
          cases hacc : (evalWP (decodeWP (decodeNatWord eW)) (pairWord xW q)
              (leafClock xW.length tW.length) == some true) with
          | true =>
            have hacc' : (Option.map Prod.fst (evalSteps (decodeWP (decodeNatWord eW))
                (pairWord xW q) (leafClock xW.length tW.length)) == some true) = true := hacc
            simp only [↓reduceIte, Option.map_some, hacc']
          | false =>
            have hacc' : (Option.map Prod.fst (evalSteps (decodeWP (decodeNatWord eW))
                (pairWord xW q) (leafClock xW.length tW.length)) == some true) = false := hacc
            unfold prunedBFSLeaves
            simp only [Bool.false_eq_true, ↓reduceIte, h1r, Option.map_some, hacc']

/-- `WordFn` mapping `pairWord (pair4Word eW xW tW pW) suf` to `pair4Word eW xW tW (pW ++ suf)`. -/
def fnExtendWitness : WordFn :=
  .pair (.fst (.fst .id))
    (.pair (.fst (.snd (.fst .id)))
      (.pair (.fst (.snd (.snd (.fst .id))))
        (.concat (.snd (.snd (.snd (.fst .id)))) (.snd .id))))

/-- `evalFn fnExtendWitness` on `pairWord (pair4Word eW xW tW pW) suf` produces
`pair4Word eW xW tW (pW ++ suf)`. -/
theorem evalFn_fnExtendWitness (eW xW tW pW suf : Word) :
    evalFn fnExtendWitness (pairWord (pair4Word eW xW tW pW) suf) =
      pair4Word eW xW tW (pW ++ suf) := by
  simp [fnExtendWitness, pair4Word, evalFn]

/-- Concrete polynomial-time `WordProg` verifier for `univNPLang`. -/
def univNPVerifier : WordProg :=
  .or (.comp (.fst .id) (.prunedBFS .id (.const false) 0))
    (.and (.comp (.fst .id) (.prunedBFS .id (.const true) 0))
      (.comp fnExtendWitness (.prunedBFS .id (.const false) 0)))

/-- Helper evaluating `evalWP (.comp f p) y F` when `fnCost f y + need + 1 ≤ F`. -/
theorem evalWP_comp_of_le {f : WordFn} {p : WordProg} {y : Word} {need F : Nat} {b : Bool}
    (hp : evalWP p (evalFn f y) need = some b) (hF : fnCost f y + need + 1 ≤ F) :
    evalWP (.comp f p) y F = some b := by
  cases F with
  | zero => omega
  | succ F =>
    unfold evalWP
    simp only [evalSteps]
    have hc : fnCost f y ≤ F := by omega
    simp only [hc, ite_true]
    have hmon := evalWP_mono hp (by omega : need ≤ F - fnCost f y)
    unfold evalWP at hmon
    cases hs : evalSteps p (evalFn f y) (F - fnCost f y) with
    | none => rw [hs] at hmon; cases hmon
    | some r => rw [hs] at hmon; simp only [Option.map_some, Option.some.injEq] at hmon ⊢; exact hmon

/-- Helper evaluating `evalWP (.and p q) y F` when both `p` and `q` halt within `T` steps
and `2 * T + 1 ≤ F`. -/
theorem evalWP_and_of_le {p q : WordProg} {y : Word} {T F : Nat} {bp bq : Bool}
    (hp : evalWP p y T = some bp) (hq : evalWP q y T = some bq) (hF : 2 * T + 1 ≤ F) :
    evalWP (.and p q) y F = some (bp && bq) := by
  cases F with
  | zero => omega
  | succ F =>
    unfold evalWP at hp hq ⊢
    simp only [evalSteps]
    cases hs1 : evalSteps p y T with
    | none => rw [hs1] at hp; cases hp
    | some r1 =>
      rw [hs1] at hp; simp only [Option.map_some, Option.some.injEq] at hp
      have hle1 := evalSteps_le_fuel T p y r1.1 r1.2 hs1
      have hs1' := evalSteps_mono T p y F r1.1 r1.2 (by omega) hs1
      rw [hs1']
      rcases r1 with ⟨b1, s1⟩; dsimp only at hp hle1
      subst hp
      cases b1 with
      | false => simp
      | true =>
        have h1 : s1 ≤ F := by omega
        simp only [h1, ite_true]
        cases hs2 : evalSteps q y T with
        | none => rw [hs2] at hq; cases hq
        | some r2 =>
          rw [hs2] at hq; simp only [Option.map_some, Option.some.injEq] at hq
          have hs2' := evalSteps_mono T q y (F - s1) r2.1 r2.2 (by omega) hs2
          rw [hs2']; simp [hq]

/-- Helper evaluating `evalWP (.or p q) y F` when both `p` and `q` halt within `T` steps
and `2 * T + 1 ≤ F`. -/
theorem evalWP_or_of_le {p q : WordProg} {y : Word} {T F : Nat} {bp bq : Bool}
    (hp : evalWP p y T = some bp) (hq : evalWP q y T = some bq) (hF : 2 * T + 1 ≤ F) :
    evalWP (.or p q) y F = some (bp || bq) := by
  cases F with
  | zero => omega
  | succ F =>
    unfold evalWP at hp hq ⊢
    simp only [evalSteps]
    cases hs1 : evalSteps p y T with
    | none => rw [hs1] at hp; cases hp
    | some r1 =>
      rw [hs1] at hp; simp only [Option.map_some, Option.some.injEq] at hp
      have hle1 := evalSteps_le_fuel T p y r1.1 r1.2 hs1
      have hs1' := evalSteps_mono T p y F r1.1 r1.2 (by omega) hs1
      rw [hs1']
      rcases r1 with ⟨b1, s1⟩; dsimp only at hp hle1
      subst hp
      cases b1 with
      | true => simp
      | false =>
        have h1 : s1 ≤ F := by omega
        simp only [h1, ite_true]
        cases hs2 : evalSteps q y T with
        | none => rw [hs2] at hq; cases hq
        | some r2 =>
          rw [hs2] at hq; simp only [Option.map_some, Option.some.injEq] at hq
          have hs2' := evalSteps_mono T q y (F - s1) r2.1 r2.2 (by omega) hs2
          rw [hs2']; simp [hq]

private theorem pairWord_add2_le_cube {w suf : Word} (hsuf : suf.length ≤ (w.length + 2) ^ 1) :
    (pairWord w suf).length + 2 ≤ (w.length + 2) ^ 3 := by
  simp only [pairWord_length, pow_one] at hsuf ⊢
  have h1 : 4 * (w.length + 2) ≤ (w.length + 2) ^ 3 := by
    rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_one]
    exact Nat.mul_le_mul_right _ (sq_ge_four w.length)
  omega

private theorem univNP_inNP_quad (n D a b : Nat)
    (ha : a ≤ (n + 2) ^ (3 * D)) (hb : b ≤ (n + 2) ^ (3 * D)) :
    a + ((4 * b + 36) ^ 2 + 24) + 1 ≤ (n + 2) ^ (6 * D + 15) := by
  set P := (n + 2) ^ (3 * D)
  have hP1 : 1 ≤ P := Nat.one_le_pow _ _ (by omega)
  have h4b : 4 * b + 36 ≤ 40 * P := by omega
  have hsq : (4 * b + 36) ^ 2 ≤ 1600 * (n + 2) ^ (6 * D) := by
    have h1 := Nat.pow_le_pow_left h4b 2
    have hP2 : P * P = (n + 2) ^ (6 * D) := by
      dsimp [P]; rw [← Nat.pow_add, show 3 * D + 3 * D = 6 * D by omega]
    rw [Nat.pow_two, Nat.pow_two, mul_const_swap 40 40 P P, show 40 * 40 = 1600 from rfl,
      hP2, ← Nat.pow_two] at h1
    exact h1
  have h2048 : 2048 ≤ (n + 2) ^ 15 :=
    le_trans (by omega : 2048 ≤ 2 ^ 15) (Nat.pow_le_pow_left (by omega) 15)
  have hmul : 2048 * (n + 2) ^ (6 * D) ≤ (n + 2) ^ (6 * D + 15) := by
    rw [Nat.pow_add, Nat.mul_comm 2048]; exact Nat.mul_le_mul_left _ h2048
  have hPsq1 : 1 ≤ (n + 2) ^ (6 * D) := Nat.one_le_pow _ _ (by omega)
  have hle_p : a ≤ (n + 2) ^ (6 * D) :=
    le_trans ha (Nat.pow_le_pow_right (by omega) (by omega))
  omega

private theorem univNP_inNP_bound {d1 d2 D Kt3 Kt : Nat}
    (hD : D = max d1 d2 + 1) (hKt3 : Kt3 = 6 * D + 15) (hKt : Kt = Kt3 + 3)
    (hd1 : ∀ y, fnCost (.fst .id) y ≤ (y.length + 2) ^ d1 ∧
      (evalFn (.fst .id) y).length ≤ (y.length + 2) ^ d1)
    (hd2 : ∀ y, fnCost fnExtendWitness y ≤ (y.length + 2) ^ d2 ∧
      (evalFn fnExtendWitness y).length ≤ (y.length + 2) ^ d2)
    (w suf : Word) (hsuf : suf.length ≤ (w.length + 2) ^ 1) :
    fnCost (.fst .id) (pairWord w suf) +
      ((4 * (evalFn (.fst .id) (pairWord w suf)).length + 36) ^ 2 + 24) + 1 ≤
      (w.length + 2) ^ Kt3 ∧
    fnCost fnExtendWitness (pairWord w suf) +
      ((4 * (evalFn fnExtendWitness (pairWord w suf)).length + 36) ^ 2 + 24) + 1 ≤
      (w.length + 2) ^ Kt3 ∧
    4 * (w.length + 2) ^ Kt3 + 4 ≤ (w.length + 2) ^ Kt := by
  have hz := pairWord_add2_le_cube hsuf
  have hpow3 : ∀ d, d ≤ D → ((pairWord w suf).length + 2) ^ d ≤ (w.length + 2) ^ (3 * D) :=
    fun d hd => le_trans (Nat.pow_le_pow_left hz _)
      (le_trans (Nat.pow_mul _ _ _).symm.le (Nat.pow_le_pow_right (by omega) (by omega)))
  have h1 := hd1 (pairWord w suf); have hp1 := hpow3 d1 (by omega)
  have h2 := hd2 (pairWord w suf); have hp2 := hpow3 d2 (by omega)
  have h8 : 8 ≤ (w.length + 2) ^ 3 :=
    le_trans (by omega : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_left (by omega) 3)
  have hT1 : 1 ≤ (w.length + 2) ^ Kt3 := Nat.one_le_pow _ _ (by omega)
  have h8T : 8 * (w.length + 2) ^ Kt3 ≤ (w.length + 2) ^ Kt := by
    rw [hKt, Nat.pow_add, Nat.mul_comm 8]
    exact Nat.mul_le_mul_left ((w.length + 2) ^ Kt3) h8
  have hq1 := univNP_inNP_quad w.length D _ _ (le_trans h1.1 hp1) (le_trans h1.2 hp1)
  have hq2 := univNP_inNP_quad w.length D _ _ (le_trans h2.1 hp2) (le_trans h2.2 hp2)
  rw [← hKt3] at hq1 hq2
  exact ⟨hq1, hq2, le_trans (by omega : 4 * (w.length + 2) ^ Kt3 + 4 ≤ 8 * (w.length + 2) ^ Kt3) h8T⟩

private theorem univNP_inNP_ver {d1 d2 : Nat}
    (hd1 : ∀ y, fnCost (.fst .id) y ≤ (y.length + 2) ^ d1 ∧
      (evalFn (.fst .id) y).length ≤ (y.length + 2) ^ d1)
    (hd2 : ∀ y, fnCost fnExtendWitness y ≤ (y.length + 2) ^ d2 ∧
      (evalFn fnExtendWitness y).length ≤ (y.length + 2) ^ d2)
    (w suf : Word) (hsuf : suf.length ≤ (w.length + 2) ^ 1) :
    evalWP univNPVerifier (pairWord w suf) ((w.length + 2) ^ (6 * (max d1 d2 + 1) + 18)) =
      some (match unpair4Word w with
        | none => false
        | some (eW, xW, tW, pW) =>
          if tW != unaryWord tW.length || tW.length < pW.length then false
          else if pW.length = tW.length then
            evalWP (decodeWP (decodeNatWord eW)) (pairWord xW pW)
              (leafClock xW.length tW.length) == some true
          else
            (tW.length == (pW ++ suf).length) &&
              (evalWP (decodeWP (decodeNatWord eW)) (pairWord xW (pW ++ suf))
                (leafClock xW.length tW.length) == some true)) := by
  obtain ⟨hb1, hb2, hb3⟩ := univNP_inNP_bound (Kt := 6 * (max d1 d2 + 1) + 18)
    rfl rfl (by omega) hd1 hd2 w suf hsuf
  set Tsub := (w.length + 2) ^ (6 * (max d1 d2 + 1) + 15)
  have hfst : evalFn (.fst .id) (pairWord w suf) = w := by simp [evalFn]
  have hleaf := evalWP_comp_of_le (f := .fst .id) (p := .prunedBFS .id (.const false) 0)
    (y := pairWord w suf) (F := Tsub)
    (evalWP_prunedBFS_false_zero (evalFn (.fst .id) (pairWord w suf)) le_rfl) hb1
  have hwf := evalWP_comp_of_le (f := .fst .id) (p := .prunedBFS .id (.const true) 0)
    (y := pairWord w suf) (F := Tsub)
    (evalWP_prunedBFS_true_zero (evalFn (.fst .id) (pairWord w suf)) le_rfl) hb1
  have hext := evalWP_comp_of_le (f := fnExtendWitness) (p := .prunedBFS .id (.const false) 0)
    (y := pairWord w suf) (F := Tsub)
    (evalWP_prunedBFS_false_zero (evalFn fnExtendWitness (pairWord w suf)) le_rfl) hb2
  have hand := evalWP_and_of_le hwf hext (F := 2 * Tsub + 1) le_rfl
  have hor := evalWP_or_of_le (evalWP_mono hleaf (by omega : Tsub ≤ 2 * Tsub + 1)) hand
    (F := (w.length + 2) ^ (6 * (max d1 d2 + 1) + 18)) (by omega)
  unfold univNPVerifier
  rw [hor, hfst]
  refine congrArg some ?_
  cases hu : unpair4Word w with
  | none => simp
  | some tup =>
    rcases tup with ⟨eW, xW, tW, pW⟩
    have hEqW := (unpair4Word_lengths hu).2.2.2.2
    rw [← hEqW, evalFn_fnExtendWitness, unpair4Word_pair4Word]
    dsimp only
    by_cases hbad : (tW != unaryWord tW.length || decide (tW.length < pW.length)) = true
    · simp only [hbad, ite_true, Bool.false_and, Bool.or_false]
      rw [Bool.or_eq_true] at hbad
      rcases hbad with h1 | h2
      · simp [h1]
      · have : tW.length < pW.length := of_decide_eq_true h2
        have hne : (tW.length != pW.length) = true := bne_iff_ne.mpr (by omega)
        simp [hne]
    · have hgood := prunedBFS_good_of_not_bad hbad
      simp only [hbad, Bool.false_eq_true, ↓reduceIte]
      by_cases hEq : pW.length = tW.length
      · have hne1 : (tW != unaryWord tW.length || tW.length != pW.length) = false := by
          have h1 : (tW != unaryWord tW.length) = false := bne_eq_false_iff_eq.mpr hgood.1
          have h2 : (tW.length != pW.length) = false := bne_eq_false_iff_eq.mpr hEq.symm
          simp only [h1, h2, Bool.or_self]
        have hltf : ¬ pW.length < tW.length := by omega
        rw [hne1]
        simp only [Bool.false_eq_true, ↓reduceIte, hEq]
        cases (evalWP (decodeWP (decodeNatWord eW)) (pairWord xW pW)
          (leafClock xW.length tW.length) == some true) <;> simp
      · have hlt : pW.length < tW.length := by omega
        have hne1 : (tW != unaryWord tW.length || tW.length != pW.length) = true := by
          have : (tW.length != pW.length) = true := bne_iff_ne.mpr (by omega)
          simp [this]
        rw [hne1]
        simp only [ite_true, hlt, Bool.false_or, Bool.true_and, hEq, ite_false]
        have htu : (tW != unaryWord tW.length) = false := bne_eq_false_iff_eq.mpr hgood.1
        simp only [htu, Bool.false_or]
        by_cases hlenEq : tW.length = (pW ++ suf).length
        · simp [hlenEq]
        · have hne2 : (tW.length != (pW ++ suf).length) = true := bne_iff_ne.mpr hlenEq
          have hbeq : (tW.length == (pW ++ suf).length) = false := beq_false_of_ne hlenEq
          rw [hne2, hbeq]; simp

/-- `univNPLang` belongs to `InNP`, witnessed by `univNPVerifier` with `k_w = 1`. -/
theorem univNPLang_inNP : InNP univNPLang := by
  obtain ⟨d1, hd1⟩ := fnCost_poly_bound (.fst .id)
  obtain ⟨d2, hd2⟩ := fnCost_poly_bound fnExtendWitness
  have hver := univNP_inNP_ver hd1 hd2
  refine ⟨univNPVerifier, 1, 6 * (max d1 d2 + 1) + 18,
    fun w suf hsuf => ⟨_, hver w suf hsuf⟩, fun w => ?_⟩
  constructor
  · intro hU
    unfold univNPLang at hU
    cases hu : unpair4Word w with
    | none => rw [hu] at hU; exact Bool.noConfusion hU
    | some tup =>
      rw [hu] at hU; rcases tup with ⟨eW, xW, tW, pW⟩
      have hlen := unpair4Word_lengths hu
      dsimp only at hU
      by_cases hbad : (tW != unaryWord tW.length || decide (tW.length < pW.length)) = true
      · simp only [hbad, ite_true] at hU; exact Bool.noConfusion hU
      · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hU
        rw [List.any_eq_true] at hU
        obtain ⟨suf, hsuf_mem, hsuf_acc⟩ := hU
        have hsuf_len : suf.length = tW.length - pW.length := (mem_wordsOfLen_iff _ suf).mp hsuf_mem
        have hsuf_le : suf.length ≤ (w.length + 2) ^ 1 := by simp only [pow_one]; omega
        refine ⟨suf, hsuf_le, ?_⟩
        rw [hver w suf hsuf_le, hu]
        dsimp only
        simp only [hbad, Bool.false_eq_true, ↓reduceIte]
        by_cases hEq : pW.length = tW.length
        · have hs0 : suf = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst hs0; simp at hsuf_acc; simp [hEq, hsuf_acc]
        · have hle_pw : pW.length ≤ tW.length := (prunedBFS_good_of_not_bad hbad).2
          have htot : tW.length = (pW ++ suf).length := by simp; omega
          simp only [hEq, ite_false, ← htot, beq_self_eq_true, Bool.true_and, hsuf_acc]
  · rintro ⟨suf, hsuf_le, hacc⟩
    rw [hver w suf hsuf_le] at hacc
    injection hacc with htrue
    unfold univNPLang
    cases hu : unpair4Word w with
    | none => rw [hu] at htrue; exact Bool.noConfusion htrue
    | some tup =>
      rw [hu] at htrue; rcases tup with ⟨eW, xW, tW, pW⟩
      dsimp only at htrue ⊢
      by_cases hbad : (tW != unaryWord tW.length || decide (tW.length < pW.length)) = true
      · simp only [hbad, ite_true] at htrue; exact Bool.noConfusion htrue
      · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at htrue ⊢
        rw [List.any_eq_true]
        by_cases hEq : pW.length = tW.length
        · simp only [hEq, ite_true] at htrue
          refine ⟨[], (mem_wordsOfLen_iff _ []).mpr (by simp; omega), ?_⟩
          simpa using htrue
        · simp only [hEq, ite_false, Bool.and_eq_true, beq_iff_eq] at htrue
          have hlen_suf : suf.length = tW.length - pW.length := by
            have := htrue.1; simp at this; omega
          refine ⟨suf, (mem_wordsOfLen_iff _ suf).mpr hlen_suf, ?_⟩
          simp [htrue.2]

/-- `WordFn` constructing the length-check query `pair4Word [] [] (1^((|x|+2)^kw + 1)) (fst u)`
from `pairWord x u`. -/
def fnLenCheckQuery (kw : Nat) : WordFn :=
  .pair (.const [])
    (.pair (.const [])
      (.pair (.appendBit true (.comp (.unaryPoly kw) (.fst .id)))
        (.fst (.snd .id))))

/-- `WordFn` extracting `pairWord x (fst u)` from `pairWord x u`. -/
def fnExtractWitness : WordFn := .pair (.fst .id) (.fst (.snd .id))

/-- Length bound for `evalFn (.fst .id) u`: never exceeds `u.length`. -/
private theorem evalFn_fst_length_le (u : Word) : (evalFn (.fst .id) u).length ≤ u.length := by
  simp only [evalFn]
  cases h : unpairWord u with
  | none => simp
  | some p => exact (unpairWord_spec h).2

/-- Exact linear-in-`(x.length + u.length + (x.length+2)^kw)` cost bound for `fnLenCheckQuery kw`. -/
private theorem fnCost_lenCheckQuery_le (kw : Nat) (x u : Word) :
    let w := evalFn (.fst .id) u
    evalFn (fnLenCheckQuery kw) (pairWord x u) =
      pair4Word [] [] (unaryWord ((x.length + 2) ^ kw + 1)) w ∧
    fnCost (fnLenCheckQuery kw) (pairWord x u) ≤
      24 * x.length + 24 * u.length + 12 * (x.length + 2) ^ kw + 64 := by
  have hun : unaryWord ((x.length + 2) ^ kw) ++ [true] = unaryWord ((x.length + 2) ^ kw + 1) := by
    simp [unaryWord, List.replicate_succ']
  have hw_le : (evalFn (.fst .id) u).length ≤ u.length := evalFn_fst_length_le u
  refine ⟨by simp [fnLenCheckQuery, pair4Word, evalFn, hun], ?_⟩
  cases hu : unpairWord u with
  | none =>
    simp only [fnLenCheckQuery, fnCost, evalFn, unpairWord_pairWord, hu, unaryWord_length,
      pairWord_length, List.length_nil, hun]
    omega
  | some p =>
    rcases p with ⟨a, b⟩
    have ha : a.length ≤ u.length := by simpa [evalFn, hu] using hw_le
    simp only [fnLenCheckQuery, fnCost, evalFn, unpairWord_pairWord, hu, unaryWord_length,
      pairWord_length, List.length_nil, hun]
    omega

/-- Exact linear-in-`(x.length + u.length)` cost bound for `fnExtractWitness`. -/
private theorem fnCost_extractWitness_le (x u : Word) :
    evalFn fnExtractWitness (pairWord x u) = pairWord x (evalFn (.fst .id) u) ∧
    fnCost fnExtractWitness (pairWord x u) ≤ 24 * x.length + 24 * u.length + 40 := by
  have hw_le : (evalFn (.fst .id) u).length ≤ u.length := evalFn_fst_length_le u
  refine ⟨by simp [fnExtractWitness, evalFn], ?_⟩
  cases hu : unpairWord u with
  | none =>
    simp only [fnExtractWitness, fnCost, evalFn, unpairWord_pairWord, hu, pairWord_length,
      List.length_nil]
    omega
  | some p =>
    rcases p with ⟨a, b⟩
    have ha : a.length ≤ u.length := by simpa [evalFn, hu] using hw_le
    simp only [fnExtractWitness, fnCost, evalFn, unpairWord_pairWord, hu, pairWord_length]
    omega

/-- Arithmetic helper bounding `lenCheck` total cost outside `univNPLang_npHard`'s local `let`s. -/
private theorem lenCheck_cost_arith (a b : Nat) :
    (24 * a + 24 * b + 12 * b + 64) + (20 * b + 1800) + 1 ≤ 100 * a + 100 * b + 2000 := by
  omega

private theorem leafClock_ge_200 {a t : Nat} (ht : 4096 ≤ t) :
    2 * (100 * a + 100 * t + 2000) + 1 ≤ leafClock a t := by
  unfold leafClock
  have h1 : 200 * (2 * a + 2 * t + 32) ≤ (2 * a + 2 * t + 32) * (2 * a + 2 * t + 32) :=
    Nat.mul_le_mul_right _ (by omega)
  have hlin : 2 * (100 * a + 100 * t + 2000) + 1 ≤ 200 * (2 * a + 2 * t + 32) := by
    rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc]; omega
  rw [Nat.pow_two]; exact le_trans hlin h1

private theorem half_le_sub_one {a b : Nat} (h : 2 * a + 1 ≤ b) : a ≤ b - 1 := by omega

private theorem leafClock_pos (a b : Nat) : 1 ≤ leafClock a b := by
  unfold leafClock; exact Nat.one_le_pow _ _ (by omega)

/-- Every `A ∈ InNP` polynomial-time many-one reduces to `univNPLang` (`univNPLang_npHard`). -/
theorem univNPLang_npHard : IsNPHard univNPLang := by
  intro A hA
  obtain ⟨v, kw, kt, htot, hiff⟩ := hA
  let lenCheck : WordProg := .comp (fnLenCheckQuery kw) (.prunedBFS .id (.const true) 0)
  let eProg : WordProg := .and lenCheck (.comp fnExtractWitness v)
  let K := 2 * kw + kt + 12
  let fRed : WordFn :=
    .pair (.const (encodeNatWord (encodeWP eProg)))
      (.pair .id (.pair (.unaryPoly K) (.const [])))
  refine ⟨fRed, fun x => ?_⟩
  let t := (x.length + 2) ^ K
  have hf_eq : evalFn fRed x =
      pair4Word (encodeNatWord (encodeWP eProg)) x (unaryWord t) [] := by
    simp [fRed, pair4Word, evalFn, t]
  rw [hf_eq]
  -- Useful size inequalities for `t = (x.length + 2) ^ K`:
  have hM_le_t : (x.length + 2) ^ kw ≤ t := Nat.pow_le_pow_right (by omega) (by dsimp [K]; omega)
  have hKt_le_t : (x.length + 2) ^ kt ≤ t := Nat.pow_le_pow_right (by omega) (by dsimp [K]; omega)
  have ht_ge_4096 : 4096 ≤ t := by
    have h1 : 2 ^ 12 ≤ (x.length + 2) ^ 12 := Nat.pow_le_pow_left (by omega) 12
    have h2 : (x.length + 2) ^ 12 ≤ t := Nat.pow_le_pow_right (by omega) (by dsimp [K]; omega)
    omega
  have h2M_le_t : 2 * (x.length + 2) ^ kw + 4 ≤ t := by
    have h2 : (x.length + 2) ^ K = (x.length + 2) ^ kw * (x.length + 2) ^ (kw + kt + 12) := by
      rw [← Nat.pow_add, show kw + (kw + kt + 12) = K by dsimp [K]; omega]
    have h3 : 4096 ≤ (x.length + 2) ^ (kw + kt + 12) :=
      le_trans (le_trans (by omega : 4096 ≤ 2 ^ 12) (Nat.pow_le_pow_left (by omega) 12))
        (Nat.pow_le_pow_right (by omega) (by omega))
    have h1 : 4096 * (x.length + 2) ^ kw ≤ t := by
      dsimp only [t]; rw [h2, Nat.mul_comm ((x.length + 2) ^ kw)]
      exact Nat.mul_le_mul_right _ h3
    have hM1 : 1 ≤ (x.length + 2) ^ kw := Nat.one_le_pow _ _ (by omega)
    omega
  have hM2_le_t : 4096 * ((x.length + 2) ^ kw * (x.length + 2) ^ kw) ≤ t := by
    have h2 : (x.length + 2) ^ K =
        ((x.length + 2) ^ kw * (x.length + 2) ^ kw) * (x.length + 2) ^ (kt + 12) := by
      rw [← Nat.pow_add, ← Nat.pow_add, show kw + kw + (kt + 12) = K by dsimp [K]; omega]
    have h3 : 4096 ≤ (x.length + 2) ^ (kt + 12) :=
      le_trans (le_trans (by omega : 4096 ≤ 2 ^ 12) (Nat.pow_le_pow_left (by omega) 12))
        (Nat.pow_le_pow_right (by omega) (by omega))
    dsimp only [t]; rw [h2, Nat.mul_comm ((x.length + 2) ^ kw * (x.length + 2) ^ kw)]
    exact Nat.mul_le_mul_right _ h3
  -- Exact evaluation of `lenCheck` on `pairWord x u` for any `u` of length `t`:
  have hlenCheck : ∀ u : Word, u.length = t →
      evalWP lenCheck (pairWord x u) (100 * x.length + 100 * t + 2000) =
        some (decide ((evalFn (.fst .id) u).length ≤ (x.length + 2) ^ kw)) := by
    intro u hu
    obtain ⟨hq_eq, hq_cost⟩ := fnCost_lenCheckQuery_le kw x u
    set w := evalFn (.fst .id) u
    set Q := pair4Word [] [] (unaryWord ((x.length + 2) ^ kw + 1)) w
    have hQlen : Q.length = 2 * ((x.length + 2) ^ kw + 1) + w.length + 6 := by
      simp [Q, pair4Word_length]
    have hw_le_u : w.length ≤ t := by rw [← hu]; exact evalFn_fst_length_le u
    -- Run `prunedBFS .id (.const true) 0` on `Q` with fuel `20 * t + 1800`:
    have hbfs : evalWP (.prunedBFS .id (.const true) 0) Q (20 * t + 1800) =
        some (decide (w.length ≤ (x.length + 2) ^ kw)) := by
      set F := 20 * t + 1799
      have hF : 20 * t + 1800 = F + 1 := by omega
      unfold evalWP; rw [hF]; simp only [evalSteps]; unfold prunedBFSExec
      have hQ_small : Q.length ≤ 3 * t + 8 := by omega
      have h0 : Q.length + 1 ≤ F := by omega
      have hQunp : unpair4Word Q = some ([], [], unaryWord ((x.length + 2) ^ kw + 1), w) :=
        unpair4Word_pair4Word ..
      simp only [h0, dite_true, hQunp, unaryWord_length, bne_self_eq_false, Bool.false_or]
      by_cases hgt : (x.length + 2) ^ kw + 1 < w.length
      · have hd_t : decide ((x.length + 2) ^ kw + 1 < w.length) = true := decide_eq_true hgt
        have hd_f : decide (w.length ≤ (x.length + 2) ^ kw) = false := decide_eq_false (by omega)
        simp [hd_t, hd_f]
      · have hd_f : decide ((x.length + 2) ^ kw + 1 < w.length) = false := decide_eq_false hgt
        simp only [hd_f, Bool.false_eq_true, ↓reduceIte]
        by_cases hle : w.length ≤ (x.length + 2) ^ kw
        · have hdiff : (x.length + 2) ^ kw + 1 - w.length =
              ((x.length + 2) ^ kw - w.length) + 1 := by omega
          rw [hdiff]
          unfold prunedBFSLoop expandFrontier
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
          unfold prunedBFSStep
          dsimp only
          have hlen_c : (pair4Word [] [] (unaryWord ((x.length + 2) ^ kw + 1)) (w ++ [false])).length =
              Q.length + 1 := by
            simp only [Q, pair4Word_length, List.length_append, List.length_singleton]; omega
          simp only [evalFn, fnCost, hlen_c, Nat.pow_zero, List.length_nil, zero_mul, zero_add]
          have h1 : Q.length + 1 + 1 + 1 ≤ F - (Q.length + 1) := by omega
          simp only [h1, dite_true]
          rw [runClocked_const F true
            (pair4Word [] [] (unaryWord ((x.length + 2) ^ kw + 1)) (w ++ [false]))
            (F - (Q.length + 1) - (Q.length + 1 + 1 + 1)) (by omega) (by omega)]
          have h2 : Q.length + 1 + 1 + 1 + 2 + 1 ≤ F - (Q.length + 1) := by omega
          simp only [h2, dite_true]
          simp [hle]
        · have hEq : w.length = (x.length + 2) ^ kw + 1 := by omega
          have hdiff : (x.length + 2) ^ kw + 1 - w.length = 0 := by omega
          rw [hdiff]
          unfold prunedBFSLoop prunedBFSLeaves
          dsimp only
          have hlc_small : leafClock 0 ((x.length + 2) ^ kw + 1) ≤ 10 * t := by
            unfold leafClock
            set M := (x.length + 2) ^ kw
            have hM1 : 1 ≤ M := Nat.one_le_pow _ _ (by omega)
            have hlin : 2 * 0 + 2 * (M + 1) + 32 ≤ 36 * M := by omega
            have hsq := Nat.pow_le_pow_left hlin 2
            rw [Nat.pow_two, Nat.pow_two, mul_const_swap 36 36 M M,
              show 36 * 36 = 1296 from rfl, ← Nat.pow_two (2 * 0 + 2 * (M + 1) + 32)] at hsq
            omega
          have hrc : runClocked F (fun q y t _ => evalSteps q y t) (decodeWP (decodeNatWord []))
              (pairWord [] w) (leafClock 0 ((x.length + 2) ^ kw + 1))
              (F - (Q.length + 1)) (by omega) =
              some (some false, leafClock 0 ((x.length + 2) ^ kw + 1) + 1) := by
            unfold runClocked
            have hc : leafClock 0 ((x.length + 2) ^ kw + 1) + 1 ≤ F - (Q.length + 1) := by omega
            simp only [hc, dite_true]
            have hdec0 : decodeWP (decodeNatWord []) = .const false := by
              rw [show decodeNatWord [] = 0 from rfl, decodeWP]; simp [decodeBool]
            rw [hdec0]
            have hlc_pos := leafClock_pos 0 ((x.length + 2) ^ kw + 1)
            have hls : leafClock 0 ((x.length + 2) ^ kw + 1) =
                (leafClock 0 ((x.length + 2) ^ kw + 1) - 1) + 1 := by omega
            rw [hls]; simp [evalSteps]
          simp only [List.length_nil]
          rw [hrc]
          have hs1 : leafClock 0 ((x.length + 2) ^ kw + 1) + 1 ≤ F - (Q.length + 1) := by omega
          simp only [hs1, dite_true]
          have h1r : 1 ≤ F - (Q.length + 1) - (leafClock 0 ((x.length + 2) ^ kw + 1) + 1) := by omega
          unfold prunedBFSLeaves
          have hft : (some false == some true) = false := rfl
          simp only [hft, Bool.false_eq_true, ↓reduceIte, h1r, Option.map_some,
            decide_eq_false hle]
    apply evalWP_comp_of_le (f := fnLenCheckQuery kw) (p := .prunedBFS .id (.const true) 0)
      (need := 20 * t + 1800)
    · rw [hq_eq]; exact hbfs
    · have hcq : fnCost (fnLenCheckQuery kw) (pairWord x u) ≤
          24 * x.length + 24 * t + 12 * t + 64 := by
        rw [hu] at hq_cost
        exact le_trans hq_cost (Nat.add_le_add_right
          (Nat.add_le_add_left (Nat.mul_le_mul_left 12 hM_le_t) _) 64)
      exact le_trans (Nat.add_le_add_right (Nat.add_le_add_right hcq _) 1)
        (lenCheck_cost_arith x.length t)
  -- Total fuel `leafClock x.length t` comfortably exceeds `2 * (100 * x.length + 100 * t + 2000) + 1`:
  have hlc_big := leafClock_ge_200 (a := x.length) ht_ge_4096
  apply Bool.eq_iff_iff.mpr
  rw [univNPLang_pair4_iff, hiff x]
  simp only [List.length_nil, Nat.zero_le, Nat.sub_zero, List.nil_append, decodeNatWord_encodeNatWord,
    decodeWP_encodeWP, true_and]
  constructor
  · rintro ⟨w, hw_le, hv⟩
    let pad := List.replicate (t - (2 * w.length + 2)) false
    let u := pairWord w pad
    have hu_len : u.length = t := by
      simp only [u, pairWord_length, pad, List.length_replicate]; omega
    have hfst_u : evalFn (.fst .id) u = w := by simp [u, evalFn]
    refine ⟨u, hu_len, ?_⟩
    have hl := hlenCheck u hu_len
    rw [hfst_u, decide_eq_true hw_le] at hl
    obtain ⟨he_eq, he_cost⟩ := fnCost_extractWitness_le x u
    have hv_ext : evalWP (.comp fnExtractWitness v) (pairWord x u)
        (100 * x.length + 100 * t + 2000) = some true := by
      apply evalWP_comp_of_le (need := (x.length + 2) ^ kt)
      · rw [he_eq, hfst_u]; exact hv
      · omega
    have hand := evalWP_and_of_le hl hv_ext (F := leafClock x.length t) hlc_big
    simpa [eProg] using hand
  · rintro ⟨u, hu_len, hev⟩
    have hl := hlenCheck u hu_len
    set w := evalFn (.fst .id) u
    by_cases hw_le : w.length ≤ (x.length + 2) ^ kw
    · obtain ⟨b, hb⟩ := htot x w hw_le
      obtain ⟨he_eq, he_cost⟩ := fnCost_extractWitness_le x u
      have hv_ext : evalWP (.comp fnExtractWitness v) (pairWord x u)
          (100 * x.length + 100 * t + 2000) = some b := by
        apply evalWP_comp_of_le (need := (x.length + 2) ^ kt)
        · rw [he_eq]; exact hb
        · omega
      rw [decide_eq_true hw_le] at hl
      have hand := evalWP_and_of_le hl hv_ext (F := leafClock x.length t) hlc_big
      have hbeq : b = true := (evalWP_unique hev (by simpa [eProg] using hand)).symm
      subst hbeq
      exact ⟨w, hw_le, hb⟩
    · rw [decide_eq_false hw_le] at hl
      have hev_f : evalWP eProg (pairWord x u) (leafClock x.length t) = some false := by
        unfold evalWP at hl ⊢
        have hlc_pos := leafClock_pos x.length t
        have hls : leafClock x.length t = (leafClock x.length t - 1) + 1 := by omega
        rw [hls]; simp only [eProg, evalSteps]
        cases hs1 : evalSteps lenCheck (pairWord x u) (100 * x.length + 100 * t + 2000) with
        | none => rw [hs1] at hl; cases hl
        | some r1 =>
          rw [hs1] at hl; simp only [Option.map_some, Option.some.injEq] at hl
          have hmono_le : 100 * x.length + 100 * t + 2000 ≤ leafClock x.length t - 1 :=
            half_le_sub_one hlc_big
          have hs1' := evalSteps_mono _ lenCheck (pairWord x u) (leafClock x.length t - 1)
            r1.1 r1.2 hmono_le hs1
          rw [hs1']; rcases r1 with ⟨b1, s1⟩; dsimp only at hl; subst hl; simp
      exact Bool.noConfusion (evalWP_unique hev hev_f)

/-- `univNPLang` is `≤_m^p`-complete for `InNP`. -/
theorem univNPLang_npComplete : IsNPComplete univNPLang := ⟨univNPLang_inNP, univNPLang_npHard⟩

/-! ### Unified Pruned-BFS Engine (`InAPT` Collapse to `P` and Unconditional `InNP ⊆ InEXP`) -/

/-- Exact invariant for `prunedBFSStep`: if `mB` is consistent with `B`, `f` reduces `univNPLang`
to `B`, and every `y` timing out under `mB` of length `≤ maxY` satisfies `U y = true` with at most
`Wmax` distinct such `y`, then `prunedBFSStep` terminates within explicit budget while preserving
witness existence and capping `nextFront.length ≤ Wmax`. -/
theorem prunedBFSStep_spec {B : Lang} {f : WordFn} {mB : WordProg} {kB : Nat}
    (hred : ∀ z, univNPLang z = B (evalFn f z))
    (hcons : ConsistentInPoly mB kB B)
    {cap maxF maxY Wmax : Nat} {eW xW : Word} {t L : Nat}
    (hW : ∀ ys : List Word, ys.Nodup →
      (∀ y ∈ ys, y.length ≤ maxY ∧ (evalWP mB y ((y.length + 2) ^ kB)).isSome = false) →
      ys.length ≤ Wmax)
    (hY : ∀ q : Word, q.length = L →
      fnCost f (pair4Word eW xW (unaryWord t) q) ≤ maxF ∧
      (evalFn f (pair4Word eW xW (unaryWord t) q)).length ≤ maxY)
    (seen acc cands : List Word)
    (hseen_nd : seen.Nodup)
    (hseen_U : ∀ y ∈ seen, y.length ≤ maxY ∧ (evalWP mB y ((y.length + 2) ^ kB)).isSome = false)
    (hacc_len : acc.length = seen.length)
    (hacc_L : ∀ q ∈ acc, q.length = L)
    (hacc_cov : ∀ y ∈ seen, ∃ q ∈ acc, evalFn f (pair4Word eW xW (unaryWord t) q) = y)
    (hcands_L : ∀ q ∈ cands, q.length = L)
    {rem : Nat} (hrem : rem ≤ cap)
    (hfuel : cands.length * (maxF + (maxY + 2) ^ kB + Wmax * (maxY + 1) + 4) + 1 ≤ rem) :
    ∃ (res : Sum Bool (List Word)) (s : Nat),
      s ≤ cands.length * (maxF + (maxY + 2) ^ kB + Wmax * (maxY + 1) + 4) + 1 ∧
      prunedBFSStep cap (fun q y fl _ => evalSteps q y fl) f mB kB
        eW xW (unaryWord t) seen acc cands rem hrem = some (res, s) ∧
      (match res with
        | .inl b => b = true ∧
            ∃ q ∈ cands, univNPLang (pair4Word eW xW (unaryWord t) q) = true
        | .inr nf =>
            nf.length ≤ Wmax ∧
            (∀ q ∈ nf, q.length = L) ∧
            ((∃ q ∈ nf, univNPLang (pair4Word eW xW (unaryWord t) q) = true) ↔
              (∃ q ∈ acc ++ cands, univNPLang (pair4Word eW xW (unaryWord t) q) = true))) := by
  set stepMax := maxF + (maxY + 2) ^ kB + Wmax * (maxY + 1) + 4
  induction cands generalizing seen acc rem with
  | nil =>
    have hseen_le : seen.length ≤ Wmax := hW seen hseen_nd hseen_U
    refine ⟨.inr acc.reverse, 1, by simp, ?_, ?_⟩
    · unfold prunedBFSStep
      have h1 : 1 ≤ rem := by simp at hfuel; omega
      simp [h1]
    · refine ⟨by simp [hacc_len, hseen_le], fun q hq => hacc_L q (List.mem_reverse.mp hq), ?_⟩
      constructor
      · rintro ⟨q, hq, hU⟩; exact ⟨q, by simpa using List.mem_reverse.mp hq, hU⟩
      · rintro ⟨q, hq, hU⟩; exact ⟨q, List.mem_reverse.mpr (by simpa using hq), hU⟩
  | cons q qs ih =>
    have hqL : q.length = L := hcands_L q (List.mem_cons_self ..)
    obtain ⟨hcF, hy_le⟩ := hY q hqL
    have hseen_le : seen.length ≤ Wmax := hW seen hseen_nd hseen_U
    set inst := pair4Word eW xW (unaryWord t) q with hinst_def
    set y := evalFn f inst with hy_def
    have hclk : (y.length + 2) ^ kB ≤ (maxY + 2) ^ kB := Nat.pow_le_pow_left (by omega) kB
    have hded : seen.length * (y.length + 1) + 1 ≤ Wmax * (maxY + 1) + 1 := by
      have := Nat.mul_le_mul hseen_le (by omega : y.length + 1 ≤ maxY + 1)
      omega
    have hsplit : (q :: qs).length * stepMax + 1 = stepMax + (qs.length * stepMax + 1) := by
      simp [Nat.succ_mul]; omega
    have hcost_le : fnCost f inst + 1 + ((y.length + 2) ^ kB + 1) +
        (seen.length * (y.length + 1) + 1) ≤ stepMax := by dsimp [stepMax]; omega
    have h1 : fnCost f inst + 1 ≤ rem := by omega
    have hrc := runClocked_evalSteps cap mB y ((y.length + 2) ^ kB) (rem - (fnCost f inst + 1))
      (by omega) (by omega)
    have h2 : fnCost f inst + 1 + ((y.length + 2) ^ kB + 1) +
        (seen.length * (y.length + 1) + 1) ≤ rem := by omega
    set sc := fnCost f inst + 1 + ((y.length + 2) ^ kB + 1) + (seen.length * (y.length + 1) + 1)
    have hsc_le : sc ≤ stepMax := hcost_le
    have hstep_eq : prunedBFSStep cap (fun q y fl _ => evalSteps q y fl) f mB kB eW xW
        (unaryWord t) seen acc (q :: qs) rem hrem =
        match evalWP mB y ((y.length + 2) ^ kB) with
        | some true => some (.inl true, sc)
        | some false =>
          match prunedBFSStep cap (fun q y fl _ => evalSteps q y fl) f mB kB eW xW
              (unaryWord t) seen acc qs (rem - sc) (by omega) with
          | none => none
          | some (res, s3) => some (res, sc + s3)
        | none =>
          let seen' := if y ∈ seen then seen else y :: seen
          let acc' := if y ∈ seen then acc else q :: acc
          match prunedBFSStep cap (fun q y fl _ => evalSteps q y fl) f mB kB eW xW
              (unaryWord t) seen' acc' qs (rem - sc) (by omega) with
          | none => none
          | some (res, s3) => some (res, sc + s3) := by
      conv_lhs => unfold prunedBFSStep; dsimp only
      have h1' : fnCost f (pair4Word eW xW (unaryWord t) q) + 1 ≤ rem := h1
      have h2' : fnCost f (pair4Word eW xW (unaryWord t) q) + 1 + ((y.length + 2) ^ kB + 1) +
          (seen.length * ((evalFn f (pair4Word eW xW (unaryWord t) q)).length + 1) + 1) ≤ rem := h2
      conv_lhs => simp only [h1', dite_true]; rw [hrc]; simp only [h2', dite_true]
      rfl
    cases ho : evalWP mB y ((y.length + 2) ^ kB) with
    | some b =>
      have hBy : b = B y := hcons y b ho
      have hU_eq : univNPLang inst = b := by rw [hred inst, ← hBy]
      cases b with
      | true =>
        refine ⟨.inl true, sc, by omega, ?_, rfl, q, List.mem_cons_self .., hU_eq⟩
        rw [hstep_eq, ho]
      | false =>
        obtain ⟨res, s3, hs3le, hs3eq, hspec⟩ := ih seen acc hseen_nd hseen_U hacc_len hacc_L
          hacc_cov (fun u hu => hcands_L u (List.mem_cons_of_mem _ hu))
          (rem := rem - sc) (by omega) (by omega)
        refine ⟨res, sc + s3, by omega, ?_, ?_⟩
        · rw [hstep_eq, ho]; dsimp only; rw [hs3eq]
        · cases res with
          | inl b0 =>
            rcases hspec with ⟨rfl, q0, hq0, hU0⟩
            exact ⟨rfl, q0, List.mem_cons_of_mem _ hq0, hU0⟩
          | inr nf =>
            rcases hspec with ⟨hnflen, hnfL, hiff_nf⟩
            refine ⟨hnflen, hnfL, hiff_nf.trans ?_⟩
            constructor
            · rintro ⟨q0, hq0, hU0⟩
              simp only [List.mem_append, List.mem_cons] at hq0 ⊢
              rcases hq0 with ha | hqs
              · exact ⟨q0, Or.inl ha, hU0⟩
              · exact ⟨q0, Or.inr (Or.inr hqs), hU0⟩
            · rintro ⟨q0, hq0, hU0⟩
              simp only [List.mem_append, List.mem_cons] at hq0 ⊢
              rcases hq0 with ha | (rfl | hqs)
              · exact ⟨q0, Or.inl ha, hU0⟩
              · rw [hU_eq] at hU0; exact Bool.noConfusion hU0
              · exact ⟨q0, Or.inr hqs, hU0⟩
    | none =>
      let seen' := if y ∈ seen then seen else y :: seen
      let acc' := if y ∈ seen then acc else q :: acc
      have hseen'_nd : seen'.Nodup := by
        dsimp [seen']; split_ifs with hm
        · exact hseen_nd
        · exact List.nodup_cons.mpr ⟨hm, hseen_nd⟩
      have hseen'_U : ∀ z ∈ seen', z.length ≤ maxY ∧
          (evalWP mB z ((z.length + 2) ^ kB)).isSome = false := by
        intro z hz; dsimp [seen'] at hz
        split_ifs at hz with hm
        · exact hseen_U z hz
        · rcases List.mem_cons.mp hz with rfl | hz'
          · exact ⟨hy_le, by simp [ho]⟩
          · exact hseen_U z hz'
      have hacc'_len : acc'.length = seen'.length := by
        dsimp [seen', acc']; split_ifs <;> simp [hacc_len]
      have hacc'_L : ∀ u ∈ acc', u.length = L := by
        intro u hu; dsimp [acc'] at hu; split_ifs at hu with hm
        · exact hacc_L u hu
        · rcases List.mem_cons.mp hu with rfl | hu'
          · exact hqL
          · exact hacc_L u hu'
      have hacc'_cov : ∀ z ∈ seen', ∃ u ∈ acc', evalFn f (pair4Word eW xW (unaryWord t) u) = z := by
        intro z hz; dsimp [seen', acc'] at hz ⊢; split_ifs at hz ⊢ with hm
        · exact hacc_cov z hz
        · rcases List.mem_cons.mp hz with rfl | hz'
          · exact ⟨q, List.mem_cons_self .., rfl⟩
          · obtain ⟨u, hu, heq⟩ := hacc_cov z hz'
            exact ⟨u, List.mem_cons_of_mem _ hu, heq⟩
      obtain ⟨res, s3, hs3le, hs3eq, hspec⟩ := ih seen' acc' hseen'_nd hseen'_U hacc'_len hacc'_L
        hacc'_cov (fun u hu => hcands_L u (List.mem_cons_of_mem _ hu))
        (rem := rem - sc) (by omega) (by omega)
      refine ⟨res, sc + s3, by omega, ?_, ?_⟩
      · rw [hstep_eq, ho]; dsimp only; rw [hs3eq]
      · cases res with
        | inl b0 =>
          rcases hspec with ⟨rfl, q0, hq0, hU0⟩
          exact ⟨rfl, q0, List.mem_cons_of_mem _ hq0, hU0⟩
        | inr nf =>
          rcases hspec with ⟨hnflen, hnfL, hiff_nf⟩
          refine ⟨hnflen, hnfL, hiff_nf.trans ?_⟩
          by_cases hm : y ∈ seen
          · simp only [acc', hm, ite_true]
            constructor
            · rintro ⟨q0, hq0, hU0⟩
              simp only [List.mem_append, List.mem_cons] at hq0 ⊢
              rcases hq0 with ha | hqs
              · exact ⟨q0, Or.inl ha, hU0⟩
              · exact ⟨q0, Or.inr (Or.inr hqs), hU0⟩
            · rintro ⟨q0, hq0, hU0⟩
              simp only [List.mem_append, List.mem_cons] at hq0 ⊢
              rcases hq0 with ha | (rfl | hqs)
              · exact ⟨q0, Or.inl ha, hU0⟩
              · obtain ⟨q1, hq1, hfeq⟩ := hacc_cov y hm
                have hU1 : univNPLang (pair4Word eW xW (unaryWord t) q1) = true := by
                  rw [hred, hfeq, ← hred]; exact hU0
                exact ⟨q1, Or.inl hq1, hU1⟩
              · exact ⟨q0, Or.inr hqs, hU0⟩
          · simp only [acc', hm, ite_false]
            constructor
            · rintro ⟨q0, hq0, hU0⟩
              simp only [List.mem_append, List.mem_cons] at hq0 ⊢
              rcases hq0 with (rfl | ha) | hqs
              · exact ⟨q0, Or.inr (Or.inl rfl), hU0⟩
              · exact ⟨q0, Or.inl ha, hU0⟩
              · exact ⟨q0, Or.inr (Or.inr hqs), hU0⟩
            · rintro ⟨q0, hq0, hU0⟩
              simp only [List.mem_append, List.mem_cons] at hq0 ⊢
              rcases hq0 with ha | (rfl | hqs)
              · exact ⟨q0, Or.inl (Or.inr ha), hU0⟩
              · exact ⟨q0, Or.inl (Or.inl rfl), hU0⟩
              · exact ⟨q0, Or.inr hqs, hU0⟩

/-- Exact invariant for `prunedBFSLeaves`: evaluates `eProg` on every leaf in `qs` within
`qs.length * (leafClock xW.length t + 1) + 1` steps. -/
theorem prunedBFSLeaves_spec {cap : Nat} {eW xW : Word} {t : Nat} (qs : List Word)
    (hqs : ∀ q ∈ qs, q.length = t) {rem : Nat} (hrem : rem ≤ cap)
    (hfuel : qs.length * (leafClock xW.length t + 1) + 1 ≤ rem) :
    ∃ s, s ≤ qs.length * (leafClock xW.length t + 1) + 1 ∧
      prunedBFSLeaves cap (fun q y fl _ => evalSteps q y fl)
        (decodeWP (decodeNatWord eW)) xW t qs rem hrem =
        some (qs.any (fun q =>
          evalWP (decodeWP (decodeNatWord eW)) (pairWord xW q) (leafClock xW.length t) ==
            some true), s) := by
  induction qs generalizing rem with
  | nil =>
    refine ⟨1, by simp, ?_⟩
    unfold prunedBFSLeaves
    have h1 : 1 ≤ rem := by simp at hfuel; omega
    simp [h1]
  | cons q qs ih =>
    have hsplit : (q :: qs).length * (leafClock xW.length t + 1) + 1 =
        (leafClock xW.length t + 1) + (qs.length * (leafClock xW.length t + 1) + 1) := by
      simp [Nat.succ_mul]; omega
    have hrc := runClocked_evalSteps cap (decodeWP (decodeNatWord eW)) (pairWord xW q)
      (leafClock xW.length t) rem hrem (by omega)
    unfold prunedBFSLeaves
    dsimp only
    rw [hrc]
    have h1 : leafClock xW.length t + 1 ≤ rem := by omega
    simp only [h1, dite_true]
    cases hacc : (evalWP (decodeWP (decodeNatWord eW)) (pairWord xW q)
        (leafClock xW.length t) == some true) with
    | true =>
      refine ⟨leafClock xW.length t + 1, by omega, ?_⟩
      simp [hacc]
    | false =>
      obtain ⟨s2, hs2le, hs2eq⟩ := ih (fun u hu => hqs u (List.mem_cons_of_mem _ hu))
        (rem := rem - (leafClock xW.length t + 1)) (by omega) (by omega)
      refine ⟨leafClock xW.length t + 1 + s2, by omega, ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte, hs2eq, List.any_cons, hacc, Bool.false_or]

/-- Exact multi-level invariant for `prunedBFSLoop`: solves `univNPLang` across `levels` steps
within explicit budget proportional to `Wmax`. -/
theorem prunedBFSLoop_spec {B : Lang} {f : WordFn} {mB : WordProg} {kB : Nat}
    (hred : ∀ z, univNPLang z = B (evalFn f z))
    (hcons : ConsistentInPoly mB kB B)
    {cap maxF maxY Wmax : Nat} {eW xW : Word} {t : Nat}
    (_hW1 : 1 ≤ Wmax)
    (hW : ∀ ys : List Word, ys.Nodup →
      (∀ y ∈ ys, y.length ≤ maxY ∧ (evalWP mB y ((y.length + 2) ^ kB)).isSome = false) →
      ys.length ≤ Wmax)
    (hY : ∀ q : Word, q.length ≤ t →
      fnCost f (pair4Word eW xW (unaryWord t) q) ≤ maxF ∧
      (evalFn f (pair4Word eW xW (unaryWord t) q)).length ≤ maxY)
    (levels : Nat) (fr : List Word)
    (hfr_len : fr.length ≤ Wmax)
    (hfr_L : ∀ q ∈ fr, q.length + levels = t)
    {rem : Nat} (hrem : rem ≤ cap)
    (hfuel : levels * (2 * Wmax * (maxF + (maxY + 2) ^ kB + Wmax * (maxY + 1) + 4) + 1) +
        (Wmax * (leafClock xW.length t + 1) + 1) ≤ rem) :
    ∃ (b : Bool) (s : Nat),
      s ≤ levels * (2 * Wmax * (maxF + (maxY + 2) ^ kB + Wmax * (maxY + 1) + 4) + 1) +
          (Wmax * (leafClock xW.length t + 1) + 1) ∧
      prunedBFSLoop cap (fun q y fl _ => evalSteps q y fl) f mB kB
        eW xW (unaryWord t) t levels fr rem hrem = some (b, s) ∧
      (b = true ↔ ∃ q ∈ fr, univNPLang (pair4Word eW xW (unaryWord t) q) = true) := by
  set perLv := 2 * Wmax * (maxF + (maxY + 2) ^ kB + Wmax * (maxY + 1) + 4) + 1
  set leafBud := Wmax * (leafClock xW.length t + 1) + 1
  induction levels generalizing fr rem with
  | zero =>
    have hqs : ∀ q ∈ fr, q.length = t := fun q hq => by have := hfr_L q hq; omega
    have hfm : fr.length * (leafClock xW.length t + 1) + 1 ≤ rem := by
      have := Nat.mul_le_mul_right (leafClock xW.length t + 1) hfr_len
      omega
    obtain ⟨s, hsle, hseq⟩ := prunedBFSLeaves_spec (cap := cap) (eW := eW) (xW := xW) (t := t)
      fr hqs hrem hfm
    have hsle' : s ≤ 0 * perLv + leafBud := by
      have := Nat.mul_le_mul_right (leafClock xW.length t + 1) hfr_len
      dsimp [leafBud]; omega
    refine ⟨_, s, hsle', by simpa [prunedBFSLoop] using hseq, ?_⟩
    rw [List.any_eq_true]
    constructor
    · rintro ⟨q, hq, hacc⟩
      rw [beq_iff_eq] at hacc
      exact ⟨q, hq, (univNPLang_leaf_iff eW xW q t (hqs q hq)).mpr hacc⟩
    · rintro ⟨q, hq, hU⟩
      exact ⟨q, hq, beq_iff_eq.mpr ((univNPLang_leaf_iff eW xW q t (hqs q hq)).mp hU)⟩
  | succ lv ih =>
    have hexp_len : (expandFrontier fr).length = 2 * fr.length := by
      unfold expandFrontier
      induction fr with
      | nil => rfl
      | cons a as iha => simp; omega
    have hexp_L : ∀ q ∈ expandFrontier fr, q.length = t - lv := by
      intro q hq
      unfold expandFrontier at hq
      rw [List.mem_flatMap] at hq
      rcases hq with ⟨p, hp, hqb⟩
      have hpL := hfr_L p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hqb
      rcases hqb with rfl | rfl <;> simp <;> omega
    have hexp_iff : (∃ q ∈ expandFrontier fr, univNPLang (pair4Word eW xW (unaryWord t) q) = true) ↔
        (∃ p ∈ fr, univNPLang (pair4Word eW xW (unaryWord t) p) = true) := by
      constructor
      · rintro ⟨q, hq, hU⟩
        unfold expandFrontier at hq
        rw [List.mem_flatMap] at hq
        rcases hq with ⟨p, hp, hqb⟩
        have hpL := hfr_L p hp
        refine ⟨p, hp, (univNPLang_expand_iff eW xW t p (by omega)).mpr ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hqb
        rcases hqb with rfl | rfl
        · exact Or.inl hU
        · exact Or.inr hU
      · rintro ⟨p, hp, hU⟩
        have hpL := hfr_L p hp
        rcases (univNPLang_expand_iff eW xW t p (by omega)).mp hU with h0 | h1
        · exact ⟨p ++ [false], List.mem_flatMap.mpr ⟨p, hp, by simp⟩, h0⟩
        · exact ⟨p ++ [true], List.mem_flatMap.mpr ⟨p, hp, by simp⟩, h1⟩
    have hsplit : (lv + 1) * perLv + leafBud = perLv + (lv * perLv + leafBud) := by
      rw [Nat.succ_mul]; omega
    have hstep_le : (expandFrontier fr).length * (maxF + (maxY + 2) ^ kB + Wmax * (maxY + 1) + 4) + 1 ≤
        perLv := by
      rw [hexp_len]
      have := Nat.mul_le_mul_right (maxF + (maxY + 2) ^ kB + Wmax * (maxY + 1) + 4)
        (Nat.mul_le_mul_left 2 hfr_len)
      dsimp [perLv]; omega
    obtain ⟨res, s1, hs1le, hs1eq, hspec⟩ := prunedBFSStep_spec (L := t - lv) hred hcons hW
      (fun q hq => hY q (by omega)) [] [] (expandFrontier fr) List.nodup_nil
      (fun _ h => by cases h) rfl (fun _ h => by cases h) (fun _ h => by cases h)
      hexp_L hrem (by omega)
    unfold prunedBFSLoop
    dsimp only
    rw [hs1eq]
    cases res with
    | inl b0 =>
      rcases hspec with ⟨rfl, q0, hq0, hU0⟩
      refine ⟨true, s1, by omega, rfl, ⟨fun _ => hexp_iff.mp ⟨q0, hq0, hU0⟩, fun _ => rfl⟩⟩
    | inr nf =>
      rcases hspec with ⟨hnf_len, hnf_L, hnf_iff⟩
      have hs1rem : s1 ≤ rem := by omega
      simp only [hs1rem, dite_true]
      have hnf_sum : ∀ q ∈ nf, q.length + lv = t := by
        intro q hq
        have hqL := hnf_L q hq
        -- Notice `lv + 1 ≤ t` whenever `nf` is non-empty; wait: could `fr = []` and `lv ≥ t`?
        -- If `nf` is non-empty, `cands = expandFrontier fr` is non-empty, so `fr` is non-empty, so `lv + 1 ≤ t`!
        have hne_cands : expandFrontier fr ≠ [] := by
          intro hempty
          rw [hempty] at hs1eq
          unfold prunedBFSStep at hs1eq
          have h1r : 1 ≤ rem := by omega
          simp only [h1r, ite_true, List.reverse_nil, Option.some.injEq, Prod.mk.injEq,
            Sum.inr.injEq] at hs1eq
          rw [← hs1eq.1] at hq
          cases hq
        have hne_fr : fr ≠ [] := by intro h; simp [h, expandFrontier] at hne_cands
        obtain ⟨p0, hp0⟩ := List.exists_mem_of_ne_nil fr hne_fr
        have := hfr_L p0 hp0
        omega
      obtain ⟨b2, s2, hs2le, hs2eq, hb2⟩ := ih nf hnf_len hnf_sum
        (rem := rem - s1) (by omega) (by omega)
      refine ⟨b2, s1 + s2, by omega, by rw [hs2eq], ?_⟩
      have hnf_iff' : (∃ q ∈ nf, univNPLang (pair4Word eW xW (unaryWord t) q) = true) ↔
          (∃ q ∈ expandFrontier fr, univNPLang (pair4Word eW xW (unaryWord t) q) = true) := by
        simpa using hnf_iff
      exact hb2.trans (hnf_iff'.trans hexp_iff)

private theorem prunedBFS_np_fuel_ok {D dU kB wLen xLen t pLen : Nat}
    (hD : 1 ≤ D) (hx : xLen ≤ wLen) (ht : t ≤ wLen) (hp : pLen ≤ t) :
    let E := (3 * D + 2) * (dU + kB + 2) + 6
    let K := (2 * E + 4) + 8
    let maxY := (wLen + 2) ^ (3 * D)
    let Wmax := (maxY + 2) ^ dU
    (t - pLen) * (2 * Wmax * (maxY + (maxY + 2) ^ kB + Wmax * (maxY + 1) + 4) + 1) +
      (Wmax * (leafClock xLen t + 1) + 1) ≤ (wLen + 2) ^ K - 1 - (wLen + 1) := by
  dsimp only
  set E := (3 * D + 2) * (dU + kB + 2) + 6
  set K8 := 2 * E + 4
  set K := K8 + 8
  set maxY := (wLen + 2) ^ (3 * D)
  set Wmax := (maxY + 2) ^ dU
  have hM2 : maxY + 2 ≤ (wLen + 2) ^ (3 * D + 2) := by
    have h1 : 1 ≤ maxY := Nat.one_le_pow _ _ (by omega)
    have h4m : 4 * maxY ≤ maxY * ((wLen + 2) * (wLen + 2)) := by
      rw [Nat.mul_comm 4]; exact Nat.mul_le_mul_left _ (sq_ge_four wLen)
    have hp : (wLen + 2) ^ (3 * D + 2) = maxY * ((wLen + 2) * (wLen + 2)) := by
      dsimp [maxY]; rw [Nat.pow_add, Nat.pow_two]
    omega
  have hW_le : Wmax ≤ (wLen + 2) ^ ((3 * D + 2) * dU) :=
    le_trans (Nat.pow_le_pow_left hM2 _) (Nat.pow_mul _ _ _).symm.le
  have hB_le : (maxY + 2) ^ kB ≤ (wLen + 2) ^ ((3 * D + 2) * kB) :=
    le_trans (Nat.pow_le_pow_left hM2 _) (Nat.pow_mul _ _ _).symm.le
  have hEdU : (3 * D + 2) * dU + (3 * D + 2) ≤ E := by
    rw [← Nat.mul_succ]
    exact le_trans (Nat.mul_le_mul_left _ (by omega : dU + 1 ≤ dU + kB + 2)) (Nat.le_add_right _ 6)
  have hEkB : (3 * D + 2) * kB ≤ E :=
    le_trans (Nat.mul_le_mul_left _ (by omega : kB ≤ dU + kB + 2)) (Nat.le_add_right _ 6)
  have hE3D : 3 * D ≤ E :=
    le_trans (le_trans (by omega : 3 * D ≤ (3 * D + 2) * 1)
      (Nat.mul_le_mul_left _ (by omega : 1 ≤ dU + kB + 2))) (Nat.le_add_right _ 6)
  have hE1 : 1 ≤ (wLen + 2) ^ E := Nat.one_le_pow _ _ (by omega)
  have hmaxY_E : maxY ≤ (wLen + 2) ^ E := Nat.pow_le_pow_right (by omega) hE3D
  have hW_E : Wmax ≤ (wLen + 2) ^ E :=
    le_trans hW_le (Nat.pow_le_pow_right (by omega) (by omega))
  have hB_E : (maxY + 2) ^ kB ≤ (wLen + 2) ^ E :=
    le_trans hB_le (Nat.pow_le_pow_right (by omega) hEkB)
  have hWM_E : Wmax * (maxY + 1) ≤ (wLen + 2) ^ E := by
    have hm := Nat.mul_le_mul hW_le (by omega : maxY + 1 ≤ (wLen + 2) ^ (3 * D + 2))
    rw [← Nat.pow_add] at hm
    exact le_trans hm (Nat.pow_le_pow_right (by omega) hEdU)
  have hlc_E : leafClock xLen t + 1 ≤ (wLen + 2) ^ 11 := by
    unfold leafClock
    have h1 : 2 * xLen + 2 * t + 32 ≤ 20 * (wLen + 2) := by omega
    have hw2 : 1 ≤ (wLen + 2) ^ 2 := Nat.one_le_pow _ _ (by omega)
    have hsq : (2 * xLen + 2 * t + 32) ^ 2 + 1 ≤ 401 * (wLen + 2) ^ 2 := by
      have hp := Nat.pow_le_pow_left h1 2
      rw [Nat.pow_two, Nat.pow_two, mul_const_swap 20 20 (wLen + 2) (wLen + 2),
        show 20 * 20 = 400 from rfl, ← Nat.pow_two (2 * xLen + 2 * t + 32),
        ← Nat.pow_two (wLen + 2)] at hp
      omega
    have h512 : 401 ≤ (wLen + 2) ^ 9 :=
      le_trans (by omega : 401 ≤ 2 ^ 9) (Nat.pow_le_pow_left (by omega) 9)
    rw [show 11 = 9 + 2 by omega, Nat.pow_add]
    exact le_trans hsq (Nat.mul_le_mul_right _ h512)
  have h256 : 256 ≤ (wLen + 2) ^ 8 :=
    le_trans (by omega : 256 ≤ 2 ^ 8) (Nat.pow_le_pow_left (by omega) 8)
  have hT8 : (wLen + 2) ^ K = (wLen + 2) ^ K8 * (wLen + 2) ^ 8 := Nat.pow_add (wLen + 2) K8 8
  have hK8_ge : 1 ≤ (wLen + 2) ^ K8 := Nat.one_le_pow _ _ (by omega)
  have hinner : maxY + (maxY + 2) ^ kB + Wmax * (maxY + 1) + 4 ≤ 8 * (wLen + 2) ^ E := by omega
  have hterm1 : (t - pLen) * (2 * Wmax * (maxY + (maxY + 2) ^ kB + Wmax * (maxY + 1) + 4) + 1) ≤
      17 * ((wLen + 2) ^ E * ((wLen + 2) ^ E * (wLen + 2))) := by
    have hm1 := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hW_E) hinner
    have hE2 : 1 ≤ (wLen + 2) ^ E * (wLen + 2) ^ E := Nat.mul_le_mul hE1 hE1
    have h2W : 2 * Wmax * (maxY + (maxY + 2) ^ kB + Wmax * (maxY + 1) + 4) + 1 ≤
        17 * ((wLen + 2) ^ E * (wLen + 2) ^ E) := by
      rw [mul_const_swap 2 8 ((wLen + 2) ^ E) ((wLen + 2) ^ E),
        show 2 * 8 = 16 from rfl] at hm1
      omega
    have hm2 := Nat.mul_le_mul (by omega : t - pLen ≤ wLen + 2) h2W
    rw [Nat.mul_left_comm (wLen + 2) 17, Nat.mul_comm (wLen + 2) (_ * _), Nat.mul_assoc ((wLen + 2) ^ E)] at hm2
    exact hm2
  have hEsq1 : (wLen + 2) ^ E * ((wLen + 2) ^ E * (wLen + 2)) ≤ (wLen + 2) ^ K8 := by
    rw [← mul_assoc, ← Nat.pow_add, ← pow_succ]
    exact Nat.pow_le_pow_right (by omega) (by dsimp [K8]; omega)
  have hterm2 : Wmax * (leafClock xLen t + 1) + 1 ≤ 2 * (wLen + 2) ^ K8 := by
    have hm := Nat.mul_le_mul hW_E hlc_E
    have hEge : 10 ≤ E :=
      le_trans (Nat.mul_le_mul (by omega : 5 ≤ 3 * D + 2) (by omega : 2 ≤ dU + kB + 2))
        (Nat.le_add_right _ 6)
    have hE11 : (wLen + 2) ^ E * (wLen + 2) ^ 11 ≤ (wLen + 2) ^ K8 := by
      rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by omega) (by dsimp [K8]; omega)
    have hle1 := le_trans hm hE11
    omega
  have hw_small : wLen + 2 ≤ (wLen + 2) ^ K8 := by
    simpa using Nat.pow_le_pow_right (by omega : 1 ≤ wLen + 2) (by dsimp [K8]; omega : 1 ≤ K8)
  have hT256 : 256 * (wLen + 2) ^ K8 ≤ (wLen + 2) ^ K := by
    rw [hT8, Nat.mul_comm 256]; exact Nat.mul_le_mul_left _ h256
  have hterm1' := le_trans hterm1 (Nat.mul_le_mul_left 17 hEsq1)
  have hleT : (t - pLen) * (2 * Wmax * (maxY + (maxY + 2) ^ kB + Wmax * (maxY + 1) + 4) + 1) +
      (Wmax * (leafClock xLen t + 1) + 1) + (wLen + 2) ≤ (wLen + 2) ^ K := by
    omega
  omega

/-- Exact polynomial-time collapse (`InAPT B → (univNPLang ≤_m^p B) → InP univNPLang`) via
Mahaney–Orponen–Schöning pruned BFS. -/
theorem prunedBFS_decides_univNP_inP {B : Lang}
    (hred : PolyManyOneRed univNPLang B) (hAPT : InAPT B) : InP univNPLang := by
  obtain ⟨f, hf⟩ := hred
  obtain ⟨mB, kB, hconsB, ⟨dU, hdU⟩⟩ := hAPT
  obtain ⟨df, hdf⟩ := fnCost_poly_bound f
  set D := max df 1
  set E := (3 * D + 2) * (dU + kB + 2) + 6
  set K8 := 2 * E + 4
  set K := K8 + 8
  refine ⟨K, .prunedBFS f mB kB, fun w => ?_⟩
  dsimp only
  set T := (w.length + 2) ^ K
  have hTpos : 1 ≤ T := Nat.one_le_pow _ _ (by omega)
  have hTsucc : T = (T - 1) + 1 := by omega
  unfold evalWP; rw [hTsucc]; simp only [evalSteps]; unfold prunedBFSExec
  have hw1 : w.length + 1 ≤ T - 1 := by
    have h2 : (w.length + 2) ^ 2 ≤ T := Nat.pow_le_pow_right (by omega) (by dsimp [K]; omega)
    have hsq : w.length + 2 ≤ (w.length + 2) ^ 2 := by
      rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
    omega
  simp only [hw1, dite_true]
  cases hu : unpair4Word w with
  | none => simp [univNPLang, hu]
  | some tup =>
    rcases tup with ⟨eW, xW, tW, pW⟩
    have hlen := unpair4Word_lengths hu
    dsimp only
    by_cases hbad : (tW != unaryWord tW.length || decide (tW.length < pW.length)) = true
    · simp [univNPLang, hu, hbad]
    · simp only [hbad, Bool.false_eq_true, ↓reduceIte]
      have hgood := prunedBFS_good_of_not_bad hbad
      set t := tW.length
      set maxY := (w.length + 2) ^ (3 * D)
      set Wmax := (maxY + 2) ^ dU
      have hW1 : 1 ≤ Wmax := Nat.one_le_pow _ _ (by omega)
      have hY : ∀ q : Word, q.length ≤ t →
          fnCost f (pair4Word eW xW (unaryWord t) q) ≤ maxY ∧
          (evalFn f (pair4Word eW xW (unaryWord t) q)).length ≤ maxY := by
        intro q hq
        have hql : (pair4Word eW xW (unaryWord t) q).length + 2 ≤ (w.length + 2) ^ 3 := by
          have hwl := pair4Word_length eW xW tW pW
          rw [hlen.2.2.2.2] at hwl
          rw [pair4Word_length, unaryWord_length]
          have h1 : 4 * (w.length + 2) ≤ (w.length + 2) ^ 3 := by
            rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_one]
            exact Nat.mul_le_mul_right _ (sq_ge_four w.length)
          omega
        have hb := hdf (pair4Word eW xW (unaryWord t) q)
        have hp : ((pair4Word eW xW (unaryWord t) q).length + 2) ^ df ≤ maxY :=
          le_trans (Nat.pow_le_pow_left hql _)
            (le_trans (Nat.pow_mul _ _ _).symm.le (Nat.pow_le_pow_right (by omega) (by omega)))
        exact ⟨le_trans hb.1 hp, le_trans hb.2 hp⟩
      have hW : ∀ ys : List Word, ys.Nodup →
          (∀ y ∈ ys, y.length ≤ maxY ∧ (evalWP mB y ((y.length + 2) ^ kB)).isSome = false) →
          ys.length ≤ Wmax := by
        intro ys hnd hys
        have hsub : ∀ y ∈ ys,
            y ∈ (wordsUpTo maxY).filter (fun z => !(evalWP mB z ((z.length + 2) ^ kB)).isSome) := by
          intro y hy
          obtain ⟨hyl, hyu⟩ := hys y hy
          exact List.mem_filter.mpr ⟨(mem_wordsUpTo_iff maxY y).mpr hyl, by simp [hyu]⟩
        exact le_trans (nodup_length_le_of_subset hnd hsub) (hdU maxY)
      have hfuel_ok := prunedBFS_np_fuel_ok (D := D) (dU := dU) (kB := kB)
        (by omega) hlen.2.1 hlen.2.2.1 hgood.2
      rw [hgood.1]
      obtain ⟨b, s, _, heq, hbiff⟩ := prunedBFSLoop_spec hf hconsB hW1 hW hY
        (t - pW.length) [pW] (by simp [hW1]) (fun q hq => by
          simp only [List.mem_singleton] at hq; subst hq; omega)
        (cap := T - 1) (rem := T - 1 - (w.length + 1)) (by omega) hfuel_ok
      rw [heq]
      simp only [Option.map_some, Option.some.injEq]
      apply Bool.eq_iff_iff.mpr
      rw [hbiff]
      simp only [List.mem_singleton, exists_eq_left]
      rw [← hgood.1, hlen.2.2.2.2]

private theorem sq_le_quad {p : Nat} (hp : 1 ≤ p) : p * p ≤ p * (p * (p * p)) := by
  have h2 : 1 ≤ p * p := Nat.mul_le_mul hp hp
  have h := Nat.mul_le_mul_left (p * p) h2
  rw [Nat.mul_one, Nat.mul_assoc p p (p * p)] at h
  exact h

private theorem le_sq_of_one_le {a p : Nat} (ha : a ≤ p) (hp : 1 ≤ p) : a ≤ p * p := by
  have h := Nat.mul_le_mul_left p hp
  rw [Nat.mul_one] at h
  exact le_trans ha h

private theorem univNP_inEXP_fuel_ok {wLen xLen t pLen maxY Wmax T : Nat}
    (hx : xLen ≤ wLen) (ht : t ≤ wLen) (hp : pLen ≤ t)
    (hmaxY : maxY = 7 * wLen + 10) (hWmax : Wmax = 2 ^ (maxY + 1)) (hT : T = 2 ^ ((wLen + 2) ^ 6)) :
    (t - pLen) * (2 * Wmax * (maxY + (maxY + 2) ^ 0 + Wmax * (maxY + 1) + 4) + 1) +
      (Wmax * (leafClock xLen t + 1) + 1) ≤ T - 1 - (wLen + 1) := by
  have hW1 : 1 ≤ Wmax := by rw [hWmax]; exact Nat.one_le_pow _ _ (by omega)
  have hm1 : maxY + 5 ≤ Wmax := by
    have hbase : ∀ m, 10 ≤ m → m + 5 ≤ 2 ^ (m + 1) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => omega
      | succ m hm ihm => rw [Nat.pow_succ, Nat.mul_two]; omega
    rw [hWmax]; exact hbase maxY (by omega)
  have hlc_le : leafClock xLen t + 1 ≤ Wmax := by
    unfold leafClock
    have h1 : 2 * xLen + 2 * t + 32 ≤ 4 * wLen + 32 := by omega
    have hbase : ∀ n : Nat, (4 * n + 32) ^ 2 + 1 ≤ 2 ^ (7 * n + 11) := by
      intro n
      induction n with
      | zero => omega
      | succ n ihn =>
        have hsq : (4 * (n + 1) + 32) ^ 2 ≤ 4 * (4 * n + 32) ^ 2 := by
          have hlin : 4 * (n + 1) + 32 ≤ 2 * (4 * n + 32) := by omega
          have hp := Nat.pow_le_pow_left hlin 2
          rw [Nat.pow_two, Nat.pow_two, mul_const_swap 2 2 (4 * n + 32) (4 * n + 32),
            show 2 * 2 = 4 from rfl, ← Nat.pow_two (4 * (n + 1) + 32),
            ← Nat.pow_two (4 * n + 32)] at hp
          exact hp
        have hp : 2 ^ (7 * (n + 1) + 11) = 128 * 2 ^ (7 * n + 11) := by
          rw [show 7 * (n + 1) + 11 = (7 * n + 11) + 7 by omega, Nat.pow_add,
            show 2 ^ 7 = 128 from rfl, Nat.mul_comm]
        omega
    rw [hWmax, hmaxY]
    exact le_trans (Nat.add_le_add_right (Nat.pow_le_pow_left h1 2) 1) (hbase wLen)
  have hinner : maxY + (maxY + 2) ^ 0 + Wmax * (maxY + 1) + 4 ≤ 2 * (Wmax * Wmax) := by
    simp only [Nat.pow_zero]
    have h1 := Nat.mul_le_mul_left Wmax (by omega : maxY + 2 ≤ Wmax)
    rw [Nat.mul_succ] at h1
    have hW2 : 1 ≤ Wmax * Wmax := Nat.mul_le_mul hW1 hW1
    omega
  have hterm1 : (t - pLen) *
      (2 * Wmax * (maxY + (maxY + 2) ^ 0 + Wmax * (maxY + 1) + 4) + 1) ≤
      5 * (Wmax * (Wmax * (Wmax * Wmax))) := by
    have hm1' := Nat.mul_le_mul_left (2 * Wmax) hinner
    have hW3 : 1 ≤ Wmax * (Wmax * Wmax) := Nat.mul_le_mul hW1 (Nat.mul_le_mul hW1 hW1)
    have h1 : 2 * Wmax * (maxY + (maxY + 2) ^ 0 + Wmax * (maxY + 1) + 4) + 1 ≤
        5 * (Wmax * (Wmax * Wmax)) := by
      rw [mul_const_swap 2 2 Wmax (Wmax * Wmax), show 2 * 2 = 4 from rfl,
        Nat.mul_comm (Wmax * Wmax) Wmax] at hm1'
      omega
    have hm2 := Nat.mul_le_mul (by omega : t - pLen ≤ Wmax) h1
    rw [Nat.mul_left_comm Wmax 5, Nat.mul_comm Wmax (Wmax * (Wmax * Wmax)),
      Nat.mul_assoc Wmax (Wmax * Wmax) Wmax, Nat.mul_comm (Wmax * Wmax) Wmax] at hm2
    exact hm2
  have hW4 : Wmax * (Wmax * (Wmax * Wmax)) = 2 ^ (4 * (maxY + 1)) := by
    rw [hWmax, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add,
      show maxY + 1 + (maxY + 1 + (maxY + 1 + (maxY + 1))) = 4 * (maxY + 1) by omega]
  have hbig : 8 * 2 ^ (4 * (maxY + 1)) ≤ T := by
    rw [hT, show (8 : Nat) = 2 ^ 3 from rfl, Nat.mul_comm, ← Nat.pow_add]
    apply Nat.pow_le_pow_right (by omega)
    have h3 : (wLen + 2) ^ 3 = (wLen + 2) * (wLen + 2) * (wLen + 2) := by
      rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_one]
    have h3ge : 4 * wLen + 8 ≤ (wLen + 2) ^ 3 := by
      rw [h3]; exact Nat.mul_le_mul (sq_ge_four wLen) (le_refl (wLen + 2))
    have h8_3 : 8 ≤ (wLen + 2) ^ 3 :=
      le_trans (by omega : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_left (by omega) 3)
    have h6 : 8 * (4 * wLen + 8) ≤ (wLen + 2) ^ 6 := by
      rw [show (6 : Nat) = 3 + 3 by omega, Nat.pow_add]
      exact Nat.mul_le_mul h8_3 h3ge
    omega
  have hterm2 : Wmax * (leafClock xLen t + 1) + 1 ≤ 2 * (Wmax * Wmax) := by
    have hm := Nat.mul_le_mul_left Wmax hlc_le
    have hW2 : 1 ≤ Wmax * Wmax := Nat.mul_le_mul hW1 hW1
    omega
  have hW24 : Wmax * Wmax ≤ 2 ^ (4 * (maxY + 1)) := hW4 ▸ sq_le_quad hW1
  have hwl : wLen + 2 ≤ 2 ^ (4 * (maxY + 1)) :=
    hW4 ▸ le_trans (le_sq_of_one_le (by omega : wLen + 2 ≤ Wmax) hW1) (sq_le_quad hW1)
  rw [hW4] at hterm1
  omega

/-- Unconditional `InNP ⊆ InEXP`: `prunedBFS .id (.comp (.unaryPoly 1) (.const false)) 0` decides
`univNPLang` in `EXP`, so every `NP` language belongs to `InEXP` (and is decidable). -/
theorem univNPLang_inEXP : InEXP univNPLang := by
  let m0 : WordProg := .comp (.unaryPoly 1) (.const false)
  have hm0_none : ∀ y : Word, evalWP m0 y ((y.length + 2) ^ 0) = none := by
    intro y
    simp only [Nat.pow_zero, evalWP, m0, evalSteps, fnCost]
    have hgt : ¬ y.length + 2 + 1 ≤ 0 := by omega
    simp [hgt]
  have hcons0 : ConsistentInPoly m0 0 univNPLang := fun y b hb => by
    rw [hm0_none y] at hb; cases hb
  refine ⟨6, .prunedBFS .id m0 0, fun w => ?_⟩
  dsimp only
  set T := 2 ^ ((w.length + 2) ^ 6)
  have hTpos : 1 ≤ T := Nat.one_le_pow _ _ (by omega)
  have hTsucc : T = (T - 1) + 1 := by omega
  unfold evalWP; rw [hTsucc]; simp only [evalSteps]; unfold prunedBFSExec
  have hw1 : w.length + 1 ≤ T - 1 := by
    have h1 : w.length + 2 ≤ 2 ^ (w.length + 2) := Nat.le_of_lt Nat.lt_two_pow_self
    have h2 : 2 ^ (w.length + 2) ≤ T :=
      Nat.pow_le_pow_right (by omega) (by
        have : (w.length + 2) ^ 1 ≤ (w.length + 2) ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
        simpa using this)
    omega
  simp only [hw1, dite_true]
  cases hu : unpair4Word w with
  | none => simp [univNPLang, hu]
  | some tup =>
    rcases tup with ⟨eW, xW, tW, pW⟩
    have hlen := unpair4Word_lengths hu
    dsimp only
    by_cases hbad : (tW != unaryWord tW.length || decide (tW.length < pW.length)) = true
    · simp [univNPLang, hu, hbad]
    · simp only [hbad, Bool.false_eq_true, ↓reduceIte]
      have hgood := prunedBFS_good_of_not_bad hbad
      set t := tW.length
      set maxY := 7 * w.length + 10
      set Wmax := 2 ^ (maxY + 1)
      have hW1 : 1 ≤ Wmax := Nat.one_le_pow _ _ (by omega)
      have hY : ∀ q : Word, q.length ≤ t →
          fnCost .id (pair4Word eW xW (unaryWord t) q) ≤ maxY ∧
          (evalFn .id (pair4Word eW xW (unaryWord t) q)).length ≤ maxY := by
        intro q hq
        simp only [fnCost, evalFn, pair4Word_length, unaryWord_length]
        omega
      have hW : ∀ ys : List Word, ys.Nodup →
          (∀ y ∈ ys, y.length ≤ maxY ∧ (evalWP m0 y ((y.length + 2) ^ 0)).isSome = false) →
          ys.length ≤ Wmax := by
        intro ys hnd hys
        have hsub : ∀ y ∈ ys, y ∈ wordsUpTo maxY :=
          fun y hy => (mem_wordsUpTo_iff maxY y).mpr (hys y hy).1
        exact le_trans (nodup_length_le_of_subset hnd hsub) (wordsUpTo_length_le maxY)
      have hfuel_ok := univNP_inEXP_fuel_ok hlen.2.1 hlen.2.2.1 hgood.2 rfl rfl rfl
      rw [hgood.1]
      obtain ⟨b, s, _, heq, hbiff⟩ := prunedBFSLoop_spec (fun _ => rfl) hcons0 hW1 hW hY
        (t - pW.length) [pW] (by simp [hW1]) (fun q hq => by
          simp only [List.mem_singleton] at hq; subst hq; omega)
        (cap := T - 1) (rem := T - 1 - (w.length + 1)) (by omega) hfuel_ok
      rw [heq]
      simp only [Option.map_some, Option.some.injEq]
      apply Bool.eq_iff_iff.mpr
      rw [hbiff]
      simp only [List.mem_singleton, exists_eq_left]
      rw [← hgood.1, hlen.2.2.2.2]

private theorem inNP_pow_add_two_le {n m K : Nat} (hm : m ≤ K - 1) (hK : 2 ≤ K) :
    (n + 2) ^ m + 2 ≤ (n + 2) ^ K := by
  have h1 : (n + 2) ^ m ≤ (n + 2) ^ (K - 1) := Nat.pow_le_pow_right (by omega) hm
  have hge : 2 ≤ (n + 2) ^ (K - 1) :=
    le_trans (Nat.pow_le_pow_left (by omega : 2 ≤ n + 2) 1)
      (Nat.pow_le_pow_right (by omega) (by omega : 1 ≤ K - 1))
  have hmul : 2 * (n + 2) ^ (K - 1) ≤ (n + 2) ^ (K - 1) * (n + 2) := by
    rw [Nat.mul_comm 2]; exact Nat.mul_le_mul_left _ (by omega)
  rw [show K = (K - 1) + 1 by omega, Nat.pow_succ]
  omega

/-- Every language in `InNP` belongs to `InEXP` and is therefore decidable (`IsDecidable`). -/
theorem inNP_subset_inEXP {A : Lang} (hA : InNP A) : InEXP A := by
  obtain ⟨f, hf⟩ := univNPLang_npHard A hA
  obtain ⟨k, p, hp⟩ := univNPLang_inEXP
  obtain ⟨df, hdf⟩ := fnCost_poly_bound f
  refine ⟨(df + 2) * k + df + 4, .comp f p, fun x => ?_⟩
  dsimp only
  set K := (df + 2) * k + df + 4
  set T := 2 ^ ((x.length + 2) ^ K)
  have h1 := (hdf x).1
  have h2 := (hdf x).2
  have hbase : (evalFn f x).length + 2 ≤ (x.length + 2) ^ (df + 2) := by
    have hge : 1 ≤ (x.length + 2) ^ df := Nat.one_le_pow _ _ (by omega)
    have h4m : 4 * (x.length + 2) ^ df ≤ (x.length + 2) ^ (df + 2) := by
      rw [Nat.pow_add, Nat.pow_two, Nat.mul_comm 4]
      exact Nat.mul_le_mul_left _ (sq_ge_four x.length)
    omega
  have hpk : ((evalFn f x).length + 2) ^ k ≤ (x.length + 2) ^ ((df + 2) * k) :=
    le_trans (Nat.pow_le_pow_left hbase k) (Nat.pow_mul _ _ _).symm.le
  have hcf_exp : fnCost f x + 1 ≤ 2 ^ ((x.length + 2) ^ (df + 1)) := by
    have hlt : fnCost f x < 2 ^ (fnCost f x) := Nat.lt_two_pow_self
    have hle : fnCost f x ≤ (x.length + 2) ^ (df + 1) :=
      le_trans h1 (Nat.pow_le_pow_right (by omega) (by omega))
    have hp2 := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hle
    omega
  have hK1 : (x.length + 2) ^ (df + 1) + 2 ≤ (x.length + 2) ^ K :=
    inNP_pow_add_two_le (by dsimp [K]; omega) (by dsimp [K]; omega)
  have hK2 : ((evalFn f x).length + 2) ^ k + 2 ≤ (x.length + 2) ^ K :=
    le_trans (Nat.add_le_add_right hpk 2) (inNP_pow_add_two_le (by dsimp [K]; omega) (by dsimp [K]; omega))
  have hsum : fnCost f x + 2 ^ (((evalFn f x).length + 2) ^ k) + 1 ≤ T := by
    have ha : 2 ^ ((x.length + 2) ^ (df + 1)) * 4 ≤ T := by
      have : 2 ^ ((x.length + 2) ^ (df + 1) + 2) ≤ T := Nat.pow_le_pow_right (by omega) hK1
      rw [Nat.pow_add] at this; exact this
    have hb : 2 ^ (((evalFn f x).length + 2) ^ k) * 4 ≤ T := by
      have : 2 ^ (((evalFn f x).length + 2) ^ k + 2) ≤ T := Nat.pow_le_pow_right (by omega) hK2
      rw [Nat.pow_add] at this; exact this
    omega
  rw [hf x]
  exact evalWP_comp_of_le (hp (evalFn f x)) hsum

/-- If `P ≠ NP`, then NO `≤_m^p`-hard set for `NP` belongs to `InAPT`. -/
theorem not_inAPT_of_npHard_of_pNeqNP {B : Lang} (hP : PNeqNP) (hHard : IsNPHard B) :
    ¬ InAPT B := by
  intro hAPT
  have hU_inP : InP univNPLang := prunedBFS_decides_univNP_inP (hHard univNPLang univNPLang_inNP) hAPT
  obtain ⟨L, hLNP, hLnotP⟩ := hP
  exact hLnotP (inP_of_polyManyOneRed (univNPLang_npHard L hLNP) hU_inP)

/-- **Flagship Theorem 2 (Orponen–Schöning 1986 — Non-Sparse `SubEXP` Cores for `NP`-Complete Sets):**
Assuming `P ≠ NP`, every `≤_m^p`-complete set `B` for `NP` (and more generally every decidable
`NP`-hard or non-`APT` set) admits a **non-sparse** polynomial complexity core `C`
(`IsPolyCore B C ∧ IsNonSparse C`, i.e., `∀ d, ∃ n, (n + 2) ^ d < census C n`) recognizable in
`DTIME(2^{(log₂(n+2))² + 34}) ⊆ InSubEXP`. -/
theorem os86_p_neq_np_nonsparse_np_core {B : Lang} (hP : PNeqNP) (hB : IsNPComplete B) :
    ∃ C : Lang,
      IsPolyCore B C ∧
      IsNonSparse C ∧
      InDTIME (fun n => 2 ^ ((Nat.log 2 (n + 2)) ^ 2 + 34)) C ∧
      InSubEXP C := by
  obtain ⟨kB, mB, hdecB⟩ := inNP_subset_inEXP hB.1
  have hnotAPT : ¬ InAPT B := not_inAPT_of_npHard_of_pNeqNP hP hB.2
  exact ⟨coreLang B mB false true, coreLang_nonSparse_of_not_inAPT hdecB hnotAPT⟩

/-- General `¬ InAPT` formulation of Flagship Theorem 2 (covering every decidable `NP`-hard or
`P`-incompressible language outside `InAPT`). -/
theorem os86_np_complete_nonsparse_core {B : Lang} (hdecB : IsDecidable B) (hnotAPT : ¬ InAPT B) :
    ∃ C : Lang,
      IsPolyCore B C ∧
      IsNonSparse C ∧
      InDTIME (fun n => 2 ^ ((Nat.log 2 (n + 2)) ^ 2 + 34)) C ∧
      InSubEXP C := by
  obtain ⟨mB, T_B, hdec⟩ := hdecB
  exact ⟨coreLang B mB false true, coreLang_nonSparse_of_not_inAPT hdec hnotAPT⟩

/-- Orponen–Schöning (1986) APT characterization: a decidable language `A` belongs to `InAPT`
if and only if every polynomial complexity core of `A` is sparse. -/
theorem os86_apt_iff_no_nonsparse_core {A : Lang} (hdec : IsDecidable A) :
    InAPT A ↔ ∀ C : Lang, IsPolyCore A C → IsSparseDensity C := by
  constructor
  · rintro ⟨m, k, hcons, hsp⟩ C hcore
    obtain ⟨N, hN⟩ := hcore.2 m k hcons
    refine isSparseDensity_of_subset (T := fun x => decide (x.length < N) ||
      !(evalWP m x ((x.length + 2) ^ k)).isSome) (fun x hCx => ?_)
      (isSparseDensity_or (isSparseDensity_of_finite ⟨N, fun y hy => decide_eq_false (by omega)⟩)
        hsp)
    by_cases hx : x.length < N
    · simp [hx]
    · have hfalse := hN x (by omega)
      simp only [hCx, Bool.true_and] at hfalse
      simp [hfalse]
  · intro hall
    by_contra hnot
    obtain ⟨C, hcore, hns, _, _⟩ := os86_np_complete_nonsparse_core hdec hnot
    exact hns (hall C hcore)

end PNP.OS86

