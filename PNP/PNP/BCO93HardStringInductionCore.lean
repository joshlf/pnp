/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Nat.Log
import PNP.BCO93DiffHierarchyOverPHCore

/-!
# Beigel–Chang–Ogiwara (1993) Hard-String Advice Induction Across Arbitrary `PH` Levels

This module formalizes the hard-string / easy-string advice induction and sharp advice-elimination
machinery of Beigel, Chang, & Ogiwara (1993, *Mathematical Systems Theory* 26(3):293–310,
`doi:10.1007/bf01371729`), extending Kadin (1988) uniformly to all levels `j ≥ 1` of the relativized
Polynomial Hierarchy `PH^A` and all difference-hierarchy levels `k ≥ 1`.

## Main Components

1. **Non-Uniform Advice Classes (`Section 1`):** Defines `InSigmaPAdvice` (`Σ_j^{P,A} / poly`) and
   `InPiPAdvice` (`Π_j^{P,A} / poly`) over our concrete clocked oracle transducer model.
2. **Parity-Uniform Hard-Sequence Induction (`Section 2`):** Given a polynomial-time reduction `h`
   from `co-L_{k,j}^A` to `L_{k,j}^A`, defines `ℓ`-hard sequences (`IsHardSeq`), maximal hard
   sequences (`IsMaxHardSeq`), and easy witnesses (`EasyWitness`), and proves the uniform peeling
   lemma (`hardSeq_peel`), easy-witness soundness (`easyWitness_sound`), existence of maximal hard
   sequences (`exists_maxHardSeq`), and the exact extension dichotomy (`maxHardSeq_dichotomy`):
   at any maximal hard sequence `s*`, `U_j^A(x) = false ↔ EasyWitness(s*, x)` uniformly for both
   even and odd `k - |s*|`.
3. **Exact Quantifier Complexity of Hard Sequences (`Section 3`):** For `j ≥ 1` and fixed `ℓ < k`,
   proves `EasyWitness ∈ Σ_j^{P,A}` (`easyWitness_inSigmaP`), `IsHardSeq ∈ Π_j^{P,A}`
   (`isHardSeq_inPiP`), `ExistsHardSeq ∈ Σ_{j+1}^{P,A}` (`existsHardSeq_inSigmaP_succ`), and
   `IsMaxHardSeq ∈ Π_{j+1}^{P,A}` (`isMaxHardSeq_inPiP_succ`), yielding the non-uniform collapse
   `Π_j^{P,A} ⊆ Σ_j^{P,A} / poly` (`diff_collapse_implies_pi_in_sigma_poly`).
4. **Sharp Advice Elimination (`Section 4`):** Eliminates the non-uniform advice via the maximum
   hard-sequence length `ℓ* ∈ {0, ..., k - 1}` to prove:
   - `Σ_{j+2}^{P,A} ⊆ DIFF_{2k-1}(Σ_{j+1}^{P,A})` (`bco93_sigma_j_plus_2_in_diff_2k_minus_1`),
   - `Σ_{j+2}^{P,A} ⊆ P^{Σ_{j+1}^{P,A}[Nat.clog 2 k + 1]} ⊆ Δ_{j+2}^{P,A}` via binary search on
     `ExistsHardSeq` (`bco93_sigma_j_plus_2_in_pQuery_log`),
   - `Σ_{j+2}^{P,A} = Π_{j+2}^{P,A}` (`bco93_sigma_j_plus_2_eq_pi_j_plus_2`), and
   - sharp `k = 1` collapse all the way to `PH^A = Σ_j^{P,A}` (`bco93_k_eq_1_sharp_collapse`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BCO93HardStringInductionCore

open PNP.BCO93DiffHierarchyOverPHCore

/-- Projection simp helper for left pair component. -/
@[simp] private theorem fstVal_pair_eq (a b : Val) : (Val.pair a b).fstVal = a := rfl

/-- Projection simp helper for right pair component. -/
@[simp] private theorem sndVal_pair_eq (a b : Val) : (Val.pair a b).sndVal = b := rfl

/-! ## Section 1: Non-Uniform Polynomial Advice Classes (`Σ_j^{P,A} / poly`, `Π_j^{P,A} / poly`) -/

/-- Non-uniform advice class `Σ_j^{P,A} / poly`: `L` is decided by a `Σ_j^{P,A}` verifier given a
length-dependent advice string `adv x.size` of polynomial size. -/
def InSigmaPAdvice (A : Oracle) (j : ℕ) (L : Lang) : Prop :=
  ∃ (V : Lang) (c d : ℕ) (adv : ℕ → Val),
    InSigmaP A j V ∧
    (∀ n : ℕ, (adv n).size ≤ c * (n + 1) ^ d) ∧
    ∀ x : Val, L x = V (.pair x (adv x.size))

/-- Non-uniform advice class `Π_j^{P,A} / poly`, dual to `Σ_j^{P,A} / poly`. -/
def InPiPAdvice (A : Oracle) (j : ℕ) (L : Lang) : Prop :=
  InSigmaPAdvice A j (compLang L)

/-- Every uniform `Σ_j^{P,A}` language trivially belongs to `Σ_j^{P,A} / poly`. -/
theorem inSigmaP_subset_inSigmaPAdvice {A : Oracle} {j : ℕ} {L : Lang} (hL : InSigmaP A j L) :
    InSigmaPAdvice A j L :=
  ⟨fun p => L p.fstVal, 1, 0, fun _ => .nil,
    inSigmaP_comp hL (polyPureFn_fst.toPolyOProg A),
    fun _ => by simp [Val.size], fun _ => rfl⟩

/-! ## Section 2: Parity-Uniform Hard-Sequence Induction & Extension Dichotomy -/

/-- `IsHardSeq U h k n s` holds when `s` is a sequence of `U`-complement strings of size `≤ n` that
forces the `co-L_{k} → L_{k}` reduction `h` to map every valid prefix `p` to a `U`-complement string
in each of the trailing `s.length` coordinates of `h (listToVal (p ++ s))`. -/
def IsHardSeq (U : Lang) (h : Val → Val) (k n : ℕ) : List Val → Prop
  | [] => True
  | x :: s =>
    x.size ≤ n ∧ U x = false ∧ IsHardSeq U h k n s ∧
    ∀ p : List Val, p.length = k - (s.length + 1) → (∀ y ∈ p, y.size ≤ n) →
      U (valListGet (k - (s.length + 1)) (h (listToVal (p ++ x :: s)))) = false

/-- `IsMaxHardSeq U h k n s`: `s` is a hard sequence of length `< k` that cannot be extended on the
left by any string `z` of size `≤ n` (when `s.length + 1 < k`). -/
def IsMaxHardSeq (U : Lang) (h : Val → Val) (k n : ℕ) (s : List Val) : Prop :=
  s.length < k ∧ IsHardSeq U h k n s ∧
  (s.length + 1 < k → ∀ z : Val, z.size ≤ n → ¬ IsHardSeq U h k n (z :: s))

/-- `ExistsHardSeq U h k n ℓ`: there exists an `ℓ`-hard sequence at size bound `n`. -/
def ExistsHardSeq (U : Lang) (h : Val → Val) (k n ℓ : ℕ) : Prop :=
  ∃ s : List Val, s.length = ℓ ∧ IsHardSeq U h k n s

/-- `EasyWitness U h k n s x`: there exists a bounded prefix `q` of length `k - (s.length + 1)`
whose image under `h (listToVal (q ++ x :: s))` hits `U = true` at coordinate `k - (s.length + 1)`. -/
def EasyWitness (U : Lang) (h : Val → Val) (k n : ℕ) (s : List Val) (x : Val) : Prop :=
  ∃ q : List Val, q.length = k - (s.length + 1) ∧ (∀ y ∈ q, y.size ≤ n) ∧
    U (valListGet (k - (s.length + 1)) (h (listToVal (q ++ x :: s)))) = true

/-- Every element of a hard sequence has size `≤ n` and satisfies `U y = false`. -/
theorem isHardSeq_mem {U : Lang} {h : Val → Val} {k n : ℕ} {s : List Val}
    (hs : IsHardSeq U h k n s) : ∀ y ∈ s, y.size ≤ n ∧ U y = false := by
  induction s with
  | nil => intro _ hy; simp at hy
  | cons x rest ih =>
    intro y hy; simp only [List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact ⟨hs.1, hs.2.1⟩
    · exact ih hs.2.2.1 y hy

/-- `ExistsHardSeq` always holds at length `0` (witnessed by `[]`). -/
theorem existsHardSeq_zero (U : Lang) (h : Val → Val) (k n : ℕ) :
    ExistsHardSeq U h k n 0 :=
  ⟨[], rfl, trivial⟩

/-- `ExistsHardSeq` is antitone in `ℓ`: any `(ℓ + 1)`-hard sequence yields an `ℓ`-hard tail. -/
theorem existsHardSeq_anti_step {U : Lang} {h : Val → Val} {k n ℓ : ℕ}
    (h1 : ExistsHardSeq U h k n (ℓ + 1)) : ExistsHardSeq U h k n ℓ := by
  rcases h1 with ⟨s, hlen, hs⟩
  cases s with
  | nil => simp at hlen
  | cons _ rest => exact ⟨rest, by simpa using hlen, hs.2.2.1⟩

/-- `ExistsHardSeq` is antitone for all `ℓ₁ ≤ ℓ₂`. -/
theorem existsHardSeq_anti {U : Lang} {h : Val → Val} {k n ℓ₁ ℓ₂ : ℕ}
    (hle : ℓ₁ ≤ ℓ₂) (h2 : ExistsHardSeq U h k n ℓ₂) : ExistsHardSeq U h k n ℓ₁ := by
  induction hle with
  | refl => exact h2
  | @step m _ ih => exact ih (existsHardSeq_anti_step h2)

/-- Existence of a maximal hard sequence length `ℓ* < k` and witness `s*` at every size bound `n`. -/
theorem exists_maxHardSeq (U : Lang) (h : Val → Val) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    ∃ (ℓ : ℕ) (s : List Val), ℓ < k ∧ s.length = ℓ ∧ IsMaxHardSeq U h k n s ∧
      ∀ m : ℕ, ℓ < m → m < k → ¬ ExistsHardSeq U h k n m := by
  have haux : ∀ r : ℕ, r < k → ExistsHardSeq U h k n r →
      ∃ ℓ : ℕ, r ≤ ℓ ∧ ℓ < k ∧ ExistsHardSeq U h k n ℓ ∧
        ∀ m : ℕ, ℓ < m → m < k → ¬ ExistsHardSeq U h k n m := by
    intro r
    have hdesc : ∀ d : ℕ, ∀ r : ℕ, k - 1 - r = d → r < k → ExistsHardSeq U h k n r →
        ∃ ℓ : ℕ, r ≤ ℓ ∧ ℓ < k ∧ ExistsHardSeq U h k n ℓ ∧
          ∀ m : ℕ, ℓ < m → m < k → ¬ ExistsHardSeq U h k n m := by
      intro d
      induction d with
      | zero =>
        intro r hd hr hex
        exact ⟨r, le_rfl, hr, hex, fun m hml hmk => by omega⟩
      | succ d ih =>
        intro r hd hr hex
        by_cases hnext : ExistsHardSeq U h k n (r + 1)
        · obtain ⟨ℓ, hge, hlt, hℓ, hmax⟩ := ih (r + 1) (by omega) (by omega) hnext
          exact ⟨ℓ, by omega, hlt, hℓ, hmax⟩
        · refine ⟨r, le_rfl, hr, hex, fun m hml hmk hm => hnext ?_⟩
          exact existsHardSeq_anti (by omega) hm
    exact fun hr hex => hdesc (k - 1 - r) r rfl hr hex
  obtain ⟨ℓ, _, hlt, ⟨s, hlen, hs⟩, hmax⟩ := haux 0 (by omega) (existsHardSeq_zero U h k n)
  refine ⟨ℓ, s, hlt, hlen, ⟨by omega, hs, fun hlt1 z _ hzs => ?_⟩, hmax⟩
  exact hmax (ℓ + 1) (by omega) (by omega) ⟨z :: s, by simp [hlen], hzs⟩

/-- Helper: splitting `take (m + 1) xs = take m xs ++ [xs.getD m .nil]` when `m < xs.length`. -/
private theorem list_take_succ_eq_append_getD {xs : List Val} {m : ℕ} (hm : m < xs.length) :
    xs.take (m + 1) = xs.take m ++ [xs.getD m .nil] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hm]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm]

/-- **Uniform Hard-Sequence Peeling Lemma (`hardSeq_peel`):** if `h` reduces `co-L_k` to `L_k`
(via `bhEval`) and `s` is a hard sequence of length `< k`, then for every bounded prefix `p` of
length `k - s.length`, the trailing `s.length` coordinates peel off cleanly on BOTH sides:
`(!bhEval (p.map U)) = bhEval (((valToTuple k (h (listToVal (p ++ s)))).take (k - s.length)).map U)`. -/
theorem hardSeq_peel {U : Lang} {h : Val → Val} {k n : ℕ}
    (hred : ∀ v : Val, (!bhEval ((valToTuple k v).map U)) = bhEval ((valToTuple k (h v)).map U)) :
    ∀ (s p : List Val), s.length < k → p.length = k - s.length →
      (∀ y ∈ p, y.size ≤ n) → IsHardSeq U h k n s →
      (!bhEval (p.map U)) =
        bhEval (((valToTuple k (h (listToVal (p ++ s)))).take (k - s.length)).map U) := by
  intro s
  induction s with
  | nil =>
    intro p _ hplen _ _
    simp only [List.length_nil, Nat.sub_zero, List.append_nil] at hplen ⊢
    have htake : (valToTuple k (h (listToVal p))).take k = valToTuple k (h (listToVal p)) :=
      List.take_of_length_le (by simp)
    have hvt : valToTuple k (listToVal p) = p := valToTuple_listToVal hplen
    rw [htake]; simpa [hvt] using hred (listToVal p)
  | cons x rest ih =>
    intro p hslen hplen hpbd hs
    have hrest_lt : rest.length < k := by simp at hslen; omega
    have hp'_len : (p ++ [x]).length = k - rest.length := by simp [hplen]; simp at hslen; omega
    have hp'_bd : ∀ y ∈ p ++ [x], y.size ≤ n := by
      intro y hy; simp only [List.mem_append, List.mem_singleton] at hy
      rcases hy with hy | rfl; exact hpbd y hy; exact hs.1
    have hih := ih (p ++ [x]) hrest_lt hp'_len hp'_bd hs.2.2.1
    have hassoc : p ++ [x] ++ rest = p ++ x :: rest := by simp
    rw [hassoc] at hih
    have hL : bhEval ((p ++ [x]).map U) = bhEval (p.map U) := by
      rw [List.map_append, List.map_singleton, hs.2.1, bhEval_append_false]
    rw [hL] at hih
    set ys := valToTuple k (h (listToVal (p ++ x :: rest)))
    have hm_lt : k - (rest.length + 1) < ys.length := by simp [ys]; simp at hslen; omega
    have hsplit_idx : k - rest.length = (k - (rest.length + 1)) + 1 := by simp at hslen; omega
    have htake_split : ys.take (k - rest.length) =
        ys.take (k - (rest.length + 1)) ++ [ys.getD (k - (rest.length + 1)) .nil] := by
      rw [hsplit_idx]; exact list_take_succ_eq_append_getD hm_lt
    have hget : ys.getD (k - (rest.length + 1)) .nil =
        valListGet (k - (rest.length + 1)) (h (listToVal (p ++ x :: rest))) :=
      valToTuple_getD (by simp at hslen; omega) _
    have hUfalse : U (ys.getD (k - (rest.length + 1)) .nil) = false := by
      rw [hget]; exact hs.2.2.2 p (by simpa using hplen) hpbd
    rw [htake_split, List.map_append, List.map_singleton, hUfalse, bhEval_append_false] at hih
    simpa [ys] using hih

/-- **Easy-Witness Soundness (`easyWitness_sound`):** for ANY hard sequence `s` of length `< k`
(not necessarily maximal!) and ANY `x` of size `≤ n`, if `EasyWitness U h k n s x` holds, then
`U x = false` (uniformly for all parities of `k - s.length`). -/
theorem easyWitness_sound {U : Lang} {h : Val → Val} {k n : ℕ}
    (hred : ∀ v : Val, (!bhEval ((valToTuple k v).map U)) = bhEval ((valToTuple k (h v)).map U))
    {s : List Val} (hslen : s.length < k) (hs : IsHardSeq U h k n s)
    {x : Val} (hx : x.size ≤ n) (hew : EasyWitness U h k n s x) :
    U x = false := by
  rcases hew with ⟨q, hqlen, hqbd, hUtrue⟩
  have hp_len : (q ++ [x]).length = k - s.length := by simp [hqlen]; omega
  have hp_bd : ∀ y ∈ q ++ [x], y.size ≤ n := by
    intro y hy; simp only [List.mem_append, List.mem_singleton] at hy
    rcases hy with hy | rfl; exact hqbd y hy; exact hx
  have hpeel := hardSeq_peel hred s (q ++ [x]) hslen hp_len hp_bd hs
  have hassoc : q ++ [x] ++ s = q ++ x :: s := by simp
  rw [hassoc] at hpeel
  set ys := valToTuple k (h (listToVal (q ++ x :: s)))
  have hm_lt : k - (s.length + 1) < ys.length := by simp [ys]; omega
  have hsplit_idx : k - s.length = (k - (s.length + 1)) + 1 := by omega
  have htake_split : ys.take (k - s.length) =
      ys.take (k - (s.length + 1)) ++ [ys.getD (k - (s.length + 1)) .nil] := by
    rw [hsplit_idx]; exact list_take_succ_eq_append_getD hm_lt
  have hget : ys.getD (k - (s.length + 1)) .nil =
      valListGet (k - (s.length + 1)) (h (listToVal (q ++ x :: s))) :=
    valToTuple_getD (by omega) _
  have hR : bhEval ((ys.take (k - s.length)).map U) = decide ((k - (s.length + 1)) % 2 = 0) := by
    rw [htake_split, List.map_append, List.map_singleton, hget, hUtrue, bhEval_append_true]
    have htl : (ys.take (k - (s.length + 1))).length = k - (s.length + 1) := by
      rw [List.length_take, Nat.min_eq_left (by simp [ys])]
    simp only [List.length_map, htl]
  rw [hR] at hpeel
  cases hUx : U x with
  | false => rfl
  | true =>
    rw [List.map_append, List.map_singleton, hUx, bhEval_append_true] at hpeel
    simp only [List.length_map, hqlen] at hpeel
    cases hpar : decide ((k - (s.length + 1)) % 2 = 0) <;> simp [hpar] at hpeel

/-- **Hard-Sequence Extension Dichotomy (`maxHardSeq_dichotomy`):** at ANY maximal hard sequence
`s*` of length `< k` (whether `|s*| = k - 1` or `|s*| < k - 1`), and for EVERY `x` of size `≤ n`,
`U x = false ↔ EasyWitness U h k n s* x`. -/
theorem maxHardSeq_dichotomy {U : Lang} {h : Val → Val} {k n : ℕ}
    (hred : ∀ v : Val, (!bhEval ((valToTuple k v).map U)) = bhEval ((valToTuple k (h v)).map U))
    {s : List Val} (hmax : IsMaxHardSeq U h k n s) {x : Val} (hx : x.size ≤ n) :
    U x = false ↔ EasyWitness U h k n s x := by
  constructor
  · intro hUfalse
    by_cases htop : s.length + 1 < k
    · have hnot : ¬ IsHardSeq U h k n (x :: s) := hmax.2.2 htop x hx
      unfold IsHardSeq at hnot
      have hnotAll : ¬ ∀ p : List Val, p.length = k - (s.length + 1) → (∀ y ∈ p, y.size ≤ n) →
          U (valListGet (k - (s.length + 1)) (h (listToVal (p ++ x :: s)))) = false :=
        fun hall => hnot ⟨hx, hUfalse, hmax.2.1, hall⟩
      push Not at hnotAll
      rcases hnotAll with ⟨q, hqlen, hqbd, hne⟩
      exact ⟨q, hqlen, hqbd, by cases hb : U _ <;> simp_all⟩
    · have hlen_eq : k - s.length = 1 := by have := hmax.1; omega
      have hidx0 : k - (s.length + 1) = 0 := by have := hmax.1; omega
      have hpeel := hardSeq_peel hred s [x] hmax.1 (by simp [hlen_eq])
        (fun y hy => by simp at hy; subst hy; exact hx) hmax.2.1
      have hL : (!bhEval ([x].map U)) = true := by simp [hUfalse, bhEval, suffixOrs, altDiff]
      rw [hL, hlen_eq] at hpeel
      have htake1 : (valToTuple k (h (listToVal ([x] ++ s)))).take 1 =
          [valListGet 0 (h (listToVal (x :: s)))] := by
        cases hk : k with
        | zero => have := hmax.1; omega
        | succ k' => simp [valToTuple, valListGet]
      rw [htake1] at hpeel
      have hUtrue : U (valListGet 0 (h (listToVal (x :: s)))) = true := by
        simpa [bhEval, suffixOrs, altDiff] using hpeel.symm
      exact ⟨[], by simp [hidx0], fun _ hy => by simp at hy, by simpa [hidx0] using hUtrue⟩
  · exact easyWitness_sound hred hmax.1 hmax.2.1 hx

/-! ## Section 3: Exact Quantifier Complexity of Hard Sequences & `Π_j^{P,A} ⊆ Σ_j^{P,A} / poly` -/

/-- Check that every element of `valToTuple m qv` has size `≤ valToNat nv`. -/
def tupleBounded (m : ℕ) (nv qv : Val) : Bool :=
  (valToTuple m qv).all (fun y => decide (y.size ≤ valToNat nv))

/-- `tupleBounded m` is computable in `InPA A` (in fact `PolyPureFn`). -/
theorem polyPureFn_tupleBounded (m : ℕ) :
    PolyPureFn (fun p => .bit (tupleBounded m p.fstVal p.sndVal)) := by
  induction m with
  | zero => exact polyPureFn_const (.bit true)
  | succ m ih =>
    have hhead : PolyPureFn (fun p => .bit (decide (p.sndVal.fstVal.size ≤ valToNat p.fstVal))) := by
      refine (polyPureFn_unaryLe.comp
        ((polyPureFn_size.comp (polyPureFn_fst.comp polyPureFn_snd)).pair polyPureFn_fst)).of_eq
        fun p => ?_
      change Val.bit (decide (valToNat (natToVal p.sndVal.fstVal.size) ≤ valToNat p.fstVal)) = _
      rw [valToNat_natToVal]
    have htail : PolyPureFn (fun p => .bit (tupleBounded m p.fstVal p.sndVal.sndVal)) :=
      ih.comp (polyPureFn_fst.pair (polyPureFn_snd.comp polyPureFn_snd))
    exact (hhead.andBit htail).of_eq fun p => by simp [tupleBounded, valToTuple]

/-- Exact characterization of `tupleBounded m nv qv = true`. -/
theorem tupleBounded_iff (m : ℕ) (nv qv : Val) :
    tupleBounded m nv qv = true ↔ ∀ y ∈ valToTuple m qv, y.size ≤ valToNat nv := by
  simp [tupleBounded, List.all_eq_true]

/-- Concatenate an `m`-tuple encoded in `qv` onto the front of `sv` (as right-nested pairs). -/
def tupleAppend : ℕ → Val → Val → Val
  | 0, _, sv => sv
  | m + 1, qv, sv => .pair qv.fstVal (tupleAppend m qv.sndVal sv)

/-- `tupleAppend m` is in `PolyPureFn`. -/
theorem polyPureFn_tupleAppend (m : ℕ) :
    PolyPureFn (fun p => tupleAppend m p.fstVal p.sndVal) := by
  induction m with
  | zero => exact polyPureFn_snd
  | succ m ih =>
    exact (polyPureFn_fst.comp polyPureFn_fst).pair
      (ih.comp ((polyPureFn_snd.comp polyPureFn_fst).pair polyPureFn_snd))

/-- `tupleAppend m qv (listToVal s) = listToVal (valToTuple m qv ++ s)`. -/
theorem tupleAppend_listToVal (m : ℕ) : ∀ (qv : Val) (s : List Val),
    tupleAppend m qv (listToVal s) = listToVal (valToTuple m qv ++ s) := by
  induction m with
  | zero => intro _ _; rfl
  | succ m ih =>
    intro qv s
    simp only [tupleAppend, valToTuple, List.cons_append, listToVal, ih qv.sndVal s]

/-- `listToVal (valToTuple ℓ sv)` is computable in `PolyPureFn`. -/
theorem polyPureFn_repackTuple (ℓ : ℕ) :
    PolyPureFn (fun sv => listToVal (valToTuple ℓ sv)) := by
  induction ℓ with
  | zero => exact polyPureFn_const .nil
  | succ ℓ ih => exact polyPureFn_fst.pair (ih.comp polyPureFn_snd)

/-- Indicator language for `EasyWitness (univSigmaLang A j) h k (valToNat nv) (valToTuple ℓ sv) x`,
encoded on `p = (nv, (sv, x))`. -/
noncomputable def easyWitnessLang (A : Oracle) (j k : ℕ) (h : Val → Val) (ℓ : ℕ) (p : Val) :
    Bool := by
  classical
  exact decide (EasyWitness (univSigmaLang A j) h k (valToNat p.fstVal)
    (valToTuple ℓ p.sndVal.fstVal) p.sndVal.sndVal)

/-- Indicator language for `IsHardSeq (univSigmaLang A j) h k (valToNat nv) (valToTuple ℓ sv)`,
encoded on `p = (nv, sv)`. -/
noncomputable def isHardSeqLang (A : Oracle) (j k : ℕ) (h : Val → Val) (ℓ : ℕ) (p : Val) : Bool := by
  classical
  exact decide (IsHardSeq (univSigmaLang A j) h k (valToNat p.fstVal) (valToTuple ℓ p.sndVal))

/-- Indicator language for `ExistsHardSeq (univSigmaLang A j) h k (valToNat nv) ℓ`. -/
noncomputable def existsHardSeqLang (A : Oracle) (j k : ℕ) (h : Val → Val) (ℓ : ℕ) (nv : Val) :
    Bool := by
  classical
  exact decide (ExistsHardSeq (univSigmaLang A j) h k (valToNat nv) ℓ)

/-- Indicator language for `IsMaxHardSeq (univSigmaLang A j) h k (valToNat nv) (valToTuple ℓ sv)`,
encoded on `p = (nv, sv)`. -/
noncomputable def isMaxHardSeqLang (A : Oracle) (j k : ℕ) (h : Val → Val) (ℓ : ℕ) (p : Val) :
    Bool := by
  classical
  exact decide (IsMaxHardSeq (univSigmaLang A j) h k (valToNat p.fstVal) (valToTuple ℓ p.sndVal))

/-- Characterization of `easyWitnessLang = true`. -/
@[simp] theorem easyWitnessLang_eq_true (A : Oracle) (j k : ℕ) (h : Val → Val) (ℓ : ℕ) (p : Val) :
    easyWitnessLang A j k h ℓ p = true ↔
      EasyWitness (univSigmaLang A j) h k (valToNat p.fstVal)
        (valToTuple ℓ p.sndVal.fstVal) p.sndVal.sndVal := by
  unfold easyWitnessLang; simp only [decide_eq_true_eq]

/-- Characterization of `isHardSeqLang = true`. -/
@[simp] theorem isHardSeqLang_eq_true (A : Oracle) (j k : ℕ) (h : Val → Val) (ℓ : ℕ) (p : Val) :
    isHardSeqLang A j k h ℓ p = true ↔
      IsHardSeq (univSigmaLang A j) h k (valToNat p.fstVal) (valToTuple ℓ p.sndVal) := by
  unfold isHardSeqLang; simp only [decide_eq_true_eq]

/-- Characterization of `existsHardSeqLang = true`. -/
@[simp] theorem existsHardSeqLang_eq_true (A : Oracle) (j k : ℕ) (h : Val → Val) (ℓ : ℕ)
    (nv : Val) :
    existsHardSeqLang A j k h ℓ nv = true ↔
      ExistsHardSeq (univSigmaLang A j) h k (valToNat nv) ℓ := by
  unfold existsHardSeqLang; simp only [decide_eq_true_eq]

/-- Characterization of `isMaxHardSeqLang = true`. -/
@[simp] theorem isMaxHardSeqLang_eq_true (A : Oracle) (j k : ℕ) (h : Val → Val) (ℓ : ℕ)
    (p : Val) :
    isMaxHardSeqLang A j k h ℓ p = true ↔
      IsMaxHardSeq (univSigmaLang A j) h k (valToNat p.fstVal) (valToTuple ℓ p.sndVal) := by
  unfold isMaxHardSeqLang; simp only [decide_eq_true_eq]

/-- **Quantifier Complexity 1 (`easyWitness_inSigmaP`):** for every `j ≥ 1`, `k ≥ 1`, `ℓ < k`, and
`PolyPureFn h`, `easyWitnessLang A j k h ℓ ∈ Σ_j^{P,A}`. -/
theorem easyWitness_inSigmaP (A : Oracle) {j k : ℕ} (hj : 1 ≤ j)
    {h : Val → Val} (hh : PolyPureFn h) (ℓ : ℕ) :
    InSigmaP A j (easyWitnessLang A j k h ℓ) := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  let m := k - (ℓ + 1)
  let buildArg : Val → Val := fun z =>
    let p := z.fstVal; let qv := z.sndVal
    let sv := p.sndVal.fstVal; let x := p.sndVal.sndVal
    valListGet m (h (tupleAppend m qv (.pair x (listToVal (valToTuple ℓ sv)))))
  have hbuild : PolyPureFn buildArg :=
    (polyPureFn_valListGet m).comp (hh.comp ((polyPureFn_tupleAppend m).comp
      (polyPureFn_snd.pair ((polyPureFn_snd.comp (polyPureFn_snd.comp polyPureFn_fst)).pair
        ((polyPureFn_repackTuple ℓ).comp
          (polyPureFn_fst.comp (polyPureFn_snd.comp polyPureFn_fst)))))))
  let R : Lang := fun z =>
    tupleBounded m z.fstVal.fstVal z.sndVal && univSigmaLang A (j' + 1) (buildArg z)
  have hR : InSigmaP A (j' + 1) R :=
    inSigmaP_and (inPA_subset_inSigmaP (j' + 1)
      (PolyPureFn.toPolyOProg ((polyPureFn_tupleBounded m).comp
        ((polyPureFn_fst.comp polyPureFn_fst).pair polyPureFn_snd)) A))
      (inSigmaP_comp (univSigmaLang_mem A (j' + 1)) (hbuild.toPolyOProg A))
  refine inSigmaP_exists_absorb (c₁ := m + 1) (d₁ := 1) hR fun p => ?_
  simp only [easyWitnessLang_eq_true, EasyWitness, valToTuple_length, R, Bool.and_eq_true,
    tupleBounded_iff, fstVal_pair_eq, sndVal_pair_eq, pow_one, m]
  constructor
  · rintro ⟨q, hqlen, hqbd, hU⟩
    refine ⟨listToVal q, ?_, ?_, ?_⟩
    · have hsz := listToVal_size_le_of_forall (B := valToNat p.fstVal) hqbd
      have hnv : valToNat p.fstVal < p.size :=
        lt_of_lt_of_le (valToNat_lt_size p.fstVal) p.fstVal_size_le
      have hmul : (k - (ℓ + 1)) * (valToNat p.fstVal + 1) ≤ (k - (ℓ + 1)) * (p.size + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      rw [Nat.add_mul, Nat.one_mul]; rw [hqlen] at hsz; omega
    · simpa [valToTuple_listToVal hqlen] using hqbd
    · have hta := tupleAppend_listToVal (k - (ℓ + 1)) (listToVal q)
        (p.sndVal.sndVal :: valToTuple ℓ p.sndVal.fstVal)
      simp only [listToVal] at hta
      simpa [buildArg, m, hta, valToTuple_listToVal hqlen] using hU
  · rintro ⟨qv, _, hqbd, hU⟩
    refine ⟨valToTuple (k - (ℓ + 1)) qv, valToTuple_length _ qv, hqbd, ?_⟩
    have hta := tupleAppend_listToVal (k - (ℓ + 1)) qv
      (p.sndVal.sndVal :: valToTuple ℓ p.sndVal.fstVal)
    simp only [listToVal] at hta
    simpa [buildArg, m, hta] using hU

/-- **Quantifier Complexity 2 (`isHardSeq_inPiP`):** for every `j ≥ 1`, `k ≥ 1`, `ℓ`, and
`PolyPureFn h`, `isHardSeqLang A j k h ℓ ∈ Π_j^{P,A}`. -/
theorem isHardSeq_inPiP (A : Oracle) {j k : ℕ} (hj : 1 ≤ j)
    {h : Val → Val} (hh : PolyPureFn h) :
    ∀ ℓ : ℕ, InPiP A j (isHardSeqLang A j k h ℓ) := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  intro ℓ
  induction ℓ with
  | zero =>
    refine inSigmaP_of_eq (inPA_subset_inSigmaP (j' + 1) (inPA_const A false)) fun p => ?_
    have ht : isHardSeqLang A (j' + 1) k h 0 p = true :=
      (isHardSeqLang_eq_true _ _ _ _ _ _).mpr (by simp [valToTuple, IsHardSeq])
    simp [compLang, ht]
  | succ ℓ ih =>
    let m := k - (ℓ + 1)
    have hheadBd : InPA A (fun p => decide (p.sndVal.fstVal.size ≤ valToNat p.fstVal)) := by
      refine (PolyPureFn.toPolyOProg (polyPureFn_unaryLe.comp
        ((polyPureFn_size.comp (polyPureFn_fst.comp polyPureFn_snd)).pair polyPureFn_fst)) A).of_eq
        fun p => ?_
      change Val.bit (decide (valToNat (natToVal p.sndVal.fstVal.size) ≤ valToNat p.fstVal)) = _
      rw [valToNat_natToVal]
    have hheadU : InPiP A (j' + 1) (fun p => !univSigmaLang A (j' + 1) p.sndVal.fstVal) := by
      have hU : InPiP A (j' + 1) (compLang (univSigmaLang A (j' + 1))) := by
        simpa [InPiP] using univSigmaLang_mem A (j' + 1)
      exact inPiP_comp hU (PolyPureFn.toPolyOProg (polyPureFn_fst.comp polyPureFn_snd) A)
    have htail : InPiP A (j' + 1)
        (fun p => isHardSeqLang A (j' + 1) k h ℓ (.pair p.fstVal p.sndVal.sndVal)) :=
      inPiP_comp ih
        (PolyPureFn.toPolyOProg (polyPureFn_fst.pair (polyPureFn_snd.comp polyPureFn_snd)) A)
    let buildArg : Val → Val := fun z =>
      let p := z.fstVal; let pv := z.sndVal
      valListGet m (h (tupleAppend m pv (listToVal (valToTuple (ℓ + 1) p.sndVal))))
    have hbuild : PolyPureFn buildArg :=
      (polyPureFn_valListGet m).comp (hh.comp ((polyPureFn_tupleAppend m).comp
        (polyPureFn_snd.pair
          ((polyPureFn_repackTuple (ℓ + 1)).comp (polyPureFn_snd.comp polyPureFn_fst)))))
    let S : Lang := fun z =>
      !tupleBounded m z.fstVal.fstVal z.sndVal || !univSigmaLang A (j' + 1) (buildArg z)
    have hS : InPiP A (j' + 1) S := by
      have h1 : InPA A (fun z => !tupleBounded m z.fstVal.fstVal z.sndVal) :=
        inPA_not (PolyPureFn.toPolyOProg ((polyPureFn_tupleBounded m).comp
          ((polyPureFn_fst.comp polyPureFn_fst).pair polyPureFn_snd)) A)
      have h2 : InPiP A (j' + 1) (fun z => !univSigmaLang A (j' + 1) (buildArg z)) := by
        have hU : InPiP A (j' + 1) (compLang (univSigmaLang A (j' + 1))) := by
          simpa [InPiP] using univSigmaLang_mem A (j' + 1)
        exact inPiP_comp hU (hbuild.toPolyOProg A)
      exact inPiP_or (inPA_subset_inSigmaP (j' + 1) (inPA_not h1)) h2
    classical
    let AllCond : Lang := fun p =>
      decide (∀ q : List Val, q.length = m → (∀ y ∈ q, y.size ≤ valToNat p.fstVal) →
        univSigmaLang A (j' + 1)
          (valListGet m (h (listToVal (q ++ valToTuple (ℓ + 1) p.sndVal)))) = false)
    have hAllCond : ∀ p, AllCond p = true ↔
        ∀ q : List Val, q.length = m → (∀ y ∈ q, y.size ≤ valToNat p.fstVal) →
          univSigmaLang A (j' + 1)
            (valListGet m (h (listToVal (q ++ valToTuple (ℓ + 1) p.sndVal)))) = false :=
      fun p => by simp only [AllCond, decide_eq_true_eq]
    have hAll : InPiP A (j' + 1) AllCond := by
      refine inPiP_forall_absorb (c₁ := m + 1) (d₁ := 1) hS fun p => ?_
      rw [hAllCond p]
      simp only [S, Bool.or_eq_true, Bool.not_eq_true', fstVal_pair_eq, sndVal_pair_eq, pow_one]
      constructor
      · intro hall qv _
        by_cases htb : tupleBounded m p.fstVal qv = true
        · right
          have hqbd := (tupleBounded_iff m p.fstVal qv).mp htb
          simpa [buildArg, tupleAppend_listToVal] using
            hall (valToTuple m qv) (valToTuple_length m qv) hqbd
        · left; cases h : tupleBounded m p.fstVal qv <;> simp_all
      · intro hall q hqlen hqbd
        have hsz : (listToVal q).size ≤ (m + 1) * (p.size + 1) := by
          have h1 := listToVal_size_le_of_forall (B := valToNat p.fstVal) hqbd
          have hnv : valToNat p.fstVal < p.size :=
            lt_of_lt_of_le (valToNat_lt_size p.fstVal) p.fstVal_size_le
          have hmul : m * (valToNat p.fstVal + 1) ≤ m * (p.size + 1) :=
            Nat.mul_le_mul_left m (by omega)
          rw [Nat.add_mul, Nat.one_mul]; rw [hqlen] at h1; omega
        rcases hall (listToVal q) hsz with htb | hUf
        · exfalso
          have htbt : tupleBounded m p.fstVal (listToVal q) = true :=
            (tupleBounded_iff m p.fstVal (listToVal q)).mpr
              (by simpa [valToTuple_listToVal hqlen] using hqbd)
          rw [htbt] at htb; exact Bool.noConfusion htb
        · simpa [buildArg, tupleAppend_listToVal, valToTuple_listToVal hqlen] using hUf
    have hcomb : InPiP A (j' + 1) (fun p =>
        ((decide (p.sndVal.fstVal.size ≤ valToNat p.fstVal) &&
          !univSigmaLang A (j' + 1) p.sndVal.fstVal) &&
          isHardSeqLang A (j' + 1) k h ℓ (.pair p.fstVal p.sndVal.sndVal)) && AllCond p) :=
      inPiP_and (inPiP_and (inPiP_and
        (inPA_subset_inSigmaP (j' + 1) (inPA_not hheadBd)) hheadU) htail) hAll
    refine inPiP_of_eq hcomb fun p => Bool.eq_iff_iff.mpr ?_
    simp only [isHardSeqLang_eq_true, hAllCond, valToTuple, IsHardSeq, valToTuple_length,
      Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, fstVal_pair_eq, sndVal_pair_eq, m]
    tauto

/-- **Quantifier Complexity 3 (`existsHardSeq_inSigmaP_succ`):** for every `j ≥ 1`, `k ≥ 1`, `ℓ`,
and `PolyPureFn h`, `existsHardSeqLang A j k h ℓ ∈ Σ_{j+1}^{P,A}`. -/
theorem existsHardSeq_inSigmaP_succ (A : Oracle) {j k : ℕ} (hj : 1 ≤ j)
    {h : Val → Val} (hh : PolyPureFn h) (ℓ : ℕ) :
    InSigmaP A (j + 1) (existsHardSeqLang A j k h ℓ) := by
  refine ⟨isHardSeqLang A j k h ℓ, ℓ + 1, 1, isHardSeq_inPiP A hj hh ℓ, fun nv => ?_⟩
  simp only [existsHardSeqLang_eq_true, isHardSeqLang_eq_true, ExistsHardSeq,
    fstVal_pair_eq, sndVal_pair_eq, pow_one]
  constructor
  · rintro ⟨s, hlen, hs⟩
    refine ⟨listToVal s, ?_, by simpa [valToTuple_listToVal hlen] using hs⟩
    have hbd : ∀ y ∈ s, y.size ≤ valToNat nv := fun y hy => (isHardSeq_mem hs y hy).1
    have hsz := listToVal_size_le_of_forall hbd
    have hnv : valToNat nv < nv.size := valToNat_lt_size nv
    have hmul : ℓ * (valToNat nv + 1) ≤ ℓ * (nv.size + 1) := Nat.mul_le_mul_left ℓ (by omega)
    rw [Nat.add_mul, Nat.one_mul]; rw [hlen] at hsz; omega
  · rintro ⟨sv, _, hs⟩
    exact ⟨valToTuple ℓ sv, valToTuple_length ℓ sv, hs⟩

/-- **Quantifier Complexity 4 (`isMaxHardSeq_inPiP_succ`):** for every `j ≥ 1`, `k`, `ℓ < k`,
and `PolyPureFn h`, `isMaxHardSeqLang A j k h ℓ ∈ Π_{j+1}^{P,A}`. -/
theorem isMaxHardSeq_inPiP_succ (A : Oracle) {j k : ℕ} (hj : 1 ≤ j)
    {h : Val → Val} (hh : PolyPureFn h) {ℓ : ℕ} (hℓ : ℓ < k) :
    InPiP A (j + 1) (isMaxHardSeqLang A j k h ℓ) := by
  have h1 : InPiP A (j + 1) (isHardSeqLang A j k h ℓ) :=
    inSigmaP_subset_succ (isHardSeq_inPiP A hj hh ℓ)
  by_cases htop : ℓ + 1 < k
  · classical
    let NoExt : Lang := fun p =>
      decide (∀ z : Val, z.size ≤ valToNat p.fstVal →
        ¬ IsHardSeq (univSigmaLang A j) h k (valToNat p.fstVal) (z :: valToTuple ℓ p.sndVal))
    have hNoExt_iff : ∀ p, NoExt p = true ↔
        ∀ z : Val, z.size ≤ valToNat p.fstVal →
          ¬ IsHardSeq (univSigmaLang A j) h k (valToNat p.fstVal) (z :: valToTuple ℓ p.sndVal) :=
      fun p => by simp only [NoExt, decide_eq_true_eq]
    have hNoExt : InPiP A (j + 1) NoExt := by
      rw [inPiP_succ_iff]
      let S : Lang := fun q =>
        !decide (q.sndVal.size ≤ valToNat q.fstVal.fstVal) ||
          !isHardSeqLang A j k h (ℓ + 1) (.pair q.fstVal.fstVal (.pair q.sndVal q.fstVal.sndVal))
      have hbd : InPA A (fun q => !decide (q.sndVal.size ≤ valToNat q.fstVal.fstVal)) := by
        refine inPA_not ((PolyPureFn.toPolyOProg (polyPureFn_unaryLe.comp
          ((polyPureFn_size.comp polyPureFn_snd).pair (polyPureFn_fst.comp polyPureFn_fst))) A).of_eq
          fun q => ?_)
        change Val.bit (decide (valToNat (natToVal q.sndVal.size) ≤ valToNat q.fstVal.fstVal)) = _
        rw [valToNat_natToVal]
      have hnh : InSigmaP A j (fun q =>
          !isHardSeqLang A j k h (ℓ + 1)
            (.pair q.fstVal.fstVal (.pair q.sndVal q.fstVal.sndVal))) :=
        inSigmaP_comp (isHardSeq_inPiP A hj hh (ℓ + 1))
          (PolyPureFn.toPolyOProg ((polyPureFn_fst.comp polyPureFn_fst).pair
            (polyPureFn_snd.pair (polyPureFn_snd.comp polyPureFn_fst))) A)
      refine ⟨S, 1, 1, inSigmaP_or (inPA_subset_inSigmaP j hbd) hnh, fun p => ?_⟩
      rw [hNoExt_iff p]
      simp only [S, Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
        decide_eq_true_eq, isHardSeqLang_eq_true, fstVal_pair_eq, sndVal_pair_eq,
        valToTuple, Nat.one_mul, pow_one]
      constructor
      · intro hall z _
        by_cases hz : z.size ≤ valToNat p.fstVal
        · exact Or.inr (hall z hz)
        · exact Or.inl (fun h => hz (of_decide_eq_true h))
      · intro hall z hz
        have hzp : z.size ≤ p.size + 1 := by
          have := lt_of_lt_of_le (valToNat_lt_size p.fstVal) p.fstVal_size_le; omega
        rcases hall z hzp with hno | hnh'
        · exact absurd (decide_eq_true hz) hno
        · exact hnh'
    refine inPiP_of_eq (inPiP_and h1 hNoExt) fun p => Bool.eq_iff_iff.mpr ?_
    simp only [isMaxHardSeqLang_eq_true, isHardSeqLang_eq_true, hNoExt_iff, IsMaxHardSeq,
      valToTuple_length, Bool.and_eq_true]
    exact ⟨fun ⟨hs, hne⟩ => ⟨hℓ, hs, fun _ => hne⟩, fun ⟨_, hs, hne⟩ => ⟨hs, hne htop⟩⟩
  · refine inPiP_of_eq h1 fun p => Bool.eq_iff_iff.mpr ?_
    simp only [isMaxHardSeqLang_eq_true, isHardSeqLang_eq_true, IsMaxHardSeq, valToTuple_length]
    exact ⟨fun hs => ⟨hℓ, hs, fun h => absurd h htop⟩, fun h => h.2.1⟩

/-- **Non-Uniform Collapse Theorem (`diff_collapse_implies_pi_in_sigma_poly`):** if `j ≥ 1`, `k ≥ 1`,
and `DIFF_k(Σ_j^{P,A}) = co-DIFF_k(Σ_j^{P,A})`, then `Π_j^{P,A} ⊆ Σ_j^{P,A} / poly`. -/
theorem diff_collapse_implies_pi_in_sigma_poly {A : Oracle} {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k)
    (hcol : ∀ L : Lang, InDiffK (InSigmaP A j) k L ↔ InCoDiffK (InSigmaP A j) k L) :
    ∀ L : Lang, InPiP A j L → InSigmaPAdvice A j L := by
  have hcoInDiff : InDiffK (InSigmaP A j) k (coDiffCompleteLang A j k) :=
    (hcol _).mpr (coDiffCompleteLang_complete A j k).1
  obtain ⟨h, hh, hred0⟩ := diffCompleteLang_hard A j k hcoInDiff
  have hred : ∀ v : Val, (!bhEval ((valToTuple k v).map (univSigmaLang A j))) =
      bhEval ((valToTuple k (h v)).map (univSigmaLang A j)) := fun v => by
    simpa [coDiffCompleteLang, diffCompleteLang, compLang] using hred0 v
  intro L hL
  obtain ⟨g, hg, hgeq⟩ := univSigmaLang_hard A j hL
  obtain ⟨cg, dg, hgsz⟩ := hg.size_bound
  let N : ℕ → ℕ := fun n => cg * (n + 1) ^ dg
  let maxChoice : (n : ℕ) → Σ' ℓ : ℕ, { s : List Val // ℓ < k ∧ s.length = ℓ ∧
      IsMaxHardSeq (univSigmaLang A j) h k (N n) s } := fun n =>
    let hex := exists_maxHardSeq (univSigmaLang A j) h hk (N n)
    ⟨Classical.choose hex, ⟨Classical.choose (Classical.choose_spec hex),
      (Classical.choose_spec (Classical.choose_spec hex)).1,
      (Classical.choose_spec (Classical.choose_spec hex)).2.1,
      (Classical.choose_spec (Classical.choose_spec hex)).2.2.1⟩⟩
  -- Pack advice at size `n` as `(natToVal (N n), (natToVal ℓ, listToVal s*))`:
  let adv : ℕ → Val := fun n =>
    let mc := maxChoice n
    .pair (natToVal (N n)) (.pair (natToVal mc.1) (listToVal mc.2.1))
  -- Verifier branches on the finite tag `ℓ ∈ {0, ..., k - 1}` and calls `easyWitnessLang`:
  let V : Lang := fun p =>
    (List.range k).any fun ℓ =>
      decide (valToNat p.sndVal.sndVal.fstVal = ℓ) &&
      easyWitnessLang A j k h ℓ (.pair p.sndVal.fstVal (.pair p.sndVal.sndVal.sndVal (g p.fstVal)))
  have hV : InSigmaP A j V := by
    have hany : ∀ ls : List ℕ, InSigmaP A j (fun p =>
        ls.any fun ℓ =>
          decide (valToNat p.sndVal.sndVal.fstVal = ℓ) &&
          easyWitnessLang A j k h ℓ
            (.pair p.sndVal.fstVal (.pair p.sndVal.sndVal.sndVal (g p.fstVal)))) := by
      intro ls
      induction ls with
      | nil => exact inSigmaP_const A j false
      | cons ℓ rest ih =>
        have htag : InPA A (fun p => decide (valToNat p.sndVal.sndVal.fstVal = ℓ)) := by
          have heq1 : PolyPureFn (fun p => .bit (decide (valToNat p.sndVal.sndVal.fstVal ≤ ℓ))) :=
            (polyPureFn_unaryLe.comp ((polyPureFn_fst.comp (polyPureFn_snd.comp polyPureFn_snd)).pair
              (polyPureFn_const (natToVal ℓ)))).of_eq fun p => by
                change Val.bit (decide (valToNat p.sndVal.sndVal.fstVal ≤ valToNat (natToVal ℓ))) = _
                rw [valToNat_natToVal]
          have heq2 : PolyPureFn (fun p => .bit (decide (ℓ ≤ valToNat p.sndVal.sndVal.fstVal))) :=
            (polyPureFn_unaryLe.comp ((polyPureFn_const (natToVal ℓ)).pair
              (polyPureFn_fst.comp (polyPureFn_snd.comp polyPureFn_snd)))).of_eq fun p => by
                change Val.bit (decide (valToNat (natToVal ℓ) ≤ valToNat p.sndVal.sndVal.fstVal)) = _
                rw [valToNat_natToVal]
          exact (PolyPureFn.toPolyOProg (heq1.andBit heq2) A).of_eq fun p => by
            congr 1; apply Bool.eq_iff_iff.mpr; simp; omega
        have hew : InSigmaP A j (fun p => easyWitnessLang A j k h ℓ
            (.pair p.sndVal.fstVal (.pair p.sndVal.sndVal.sndVal (g p.fstVal)))) :=
          inSigmaP_comp (easyWitness_inSigmaP A hj hh ℓ)
            (PolyPureFn.toPolyOProg ((polyPureFn_fst.comp polyPureFn_snd).pair
              ((polyPureFn_snd.comp (polyPureFn_snd.comp polyPureFn_snd)).pair
                (hg.comp polyPureFn_fst))) A)
        exact inSigmaP_of_eq (inSigmaP_or (inSigmaP_and (inPA_subset_inSigmaP j htag) hew) ih)
          fun p => by simp
    exact hany (List.range k)
  refine ⟨V, (k + 3) * (cg + 2) + 2 * k + 10, dg, adv, hV, fun n => ?_, fun x => ?_⟩
  · simp only [adv, Val.size, natToVal_size]
    have hmc_lt : (maxChoice n).1 < k := (maxChoice n).2.2.1
    have hmc_len : (maxChoice n).2.1.length = (maxChoice n).1 := (maxChoice n).2.2.2.1
    have hmc_bd : ∀ y ∈ (maxChoice n).2.1, y.size ≤ N n :=
      fun y hy => (isHardSeq_mem (maxChoice n).2.2.2.2.2.1 y hy).1
    have hlsz := listToVal_size_le_of_forall hmc_bd
    rw [hmc_len] at hlsz
    have hpow1 : 1 ≤ (n + 1) ^ dg := Nat.one_le_pow dg _ (by omega)
    have hm1 : (maxChoice n).1 * (N n + 1) ≤ k * (N n + 1) := Nat.mul_le_mul_right _ (by omega)
    have hN1 : N n + 1 ≤ (cg + 2) * (n + 1) ^ dg := by
      dsimp [N]; rw [Nat.add_mul]; omega
    have hm2 : (k + 3) * (N n + 1) ≤ (k + 3) * (cg + 2) * (n + 1) ^ dg := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hN1
    have hlin : (k + 3) * (N n + 1) = k * (N n + 1) + 3 * (N n + 1) := by ring
    have hexp : ((k + 3) * (cg + 2) + 2 * k + 10) * (n + 1) ^ dg =
        (k + 3) * (cg + 2) * (n + 1) ^ dg + (2 * k + 10) * (n + 1) ^ dg := by ring
    have h2k : 2 * k + 10 ≤ (2 * k + 10) * (n + 1) ^ dg := Nat.le_mul_of_pos_right _ (by omega)
    omega
  · apply Bool.eq_iff_iff.mpr
    have hLx : L x = true ↔ univSigmaLang A j (g x) = false := by
      have h1 := hgeq x; simp only [compLang] at h1
      cases hL1 : L x <;> cases hU1 : univSigmaLang A j (g x) <;> simp_all
    rw [hLx, maxHardSeq_dichotomy hred (maxChoice x.size).2.2.2.2 (hgsz x)]
    simp only [V, adv, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
      easyWitnessLang_eq_true, fstVal_pair_eq, sndVal_pair_eq, valToNat_natToVal]
    constructor
    · intro hew
      refine ⟨(maxChoice x.size).1, (maxChoice x.size).2.2.1, rfl, ?_⟩
      simpa [valToTuple_listToVal (maxChoice x.size).2.2.2.1] using hew
    · rintro ⟨ℓ, _, hℓeq, hew⟩
      subst hℓeq
      simpa [valToTuple_listToVal (maxChoice x.size).2.2.2.1] using hew

/-! ## Section 4: Sharp Advice Elimination (`DIFF_{2k-1}(Σ_{j+1})`, `O(log k)`-Query, `Δ_{j+2}`, `PH`) -/

/-- Exact evaluation of `altDiff` on the `(2k - 1)`-element BCO interleaved chain built from an
antitone Boolean list `E₀ ≥ E₁ ≥ ... ≥ E_{k-1}` (with `E₀ = true`) and query answers
`Q₀, ..., Q_{k-1}`: the result equals `Q_{ℓ*}` at the unique maximum index `ℓ* < k` with
`E_{ℓ*} = true`. -/
def bcoChainBits (E Q : ℕ → Bool) : ℕ → ℕ → List Bool
  | 0, _ => []
  | 1, r => [E r && Q r]
  | n + 2, r => (E (r + 1) || (E r && Q r)) :: E (r + 1) :: bcoChainBits E Q (n + 1) (r + 1)

/-- Length of `bcoChainBits E Q k r` is `2 * k - 1` (for all `k : ℕ`). -/
theorem bcoChainBits_length (E Q : ℕ → Bool) : ∀ k r : ℕ,
    (bcoChainBits E Q k r).length = 2 * k - 1 := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    cases k with
    | zero => intro _; rfl
    | succ k =>
      intro r; simp only [bcoChainBits, List.length_cons, ih (r + 1)]; omega

/-- Key algebraic identity: `altDiff (bcoChainBits E Q k r) = Q ℓ*` whenever `r ≤ ℓ* < r + k`,
`E m = true` for `r ≤ m ≤ ℓ*`, and `E m = false` for `ℓ* < m < r + k`. -/
theorem altDiff_bcoChainBits {E Q : ℕ → Bool} :
    ∀ (k r ℓ : ℕ), r ≤ ℓ → ℓ < r + k →
      (∀ m, r ≤ m → m ≤ ℓ → E m = true) →
      (∀ m, ℓ < m → m < r + k → E m = false) →
      altDiff (bcoChainBits E Q k r) = Q ℓ := by
  intro k
  induction k with
  | zero => intro r ℓ h1 h2; omega
  | succ k ih =>
    cases k with
    | zero =>
      intro r ℓ h1 h2 hT _
      have hEq : r = ℓ := by omega
      rcases hEq with rfl
      have hEr : E r = true := hT r le_rfl le_rfl
      simp [bcoChainBits, altDiff, hEr]
    | succ k =>
      intro r ℓ h1 h2 hT hF
      simp only [bcoChainBits, altDiff]
      by_cases hgt : r < ℓ
      · have hEr1 : E (r + 1) = true := hT (r + 1) (by omega) (by omega)
        simp only [hEr1, Bool.true_or, Bool.true_and, Bool.not_not]
        exact ih (r + 1) ℓ (by omega) (by omega)
          (fun m hm1 hm2 => hT m (by omega) hm2) (fun m hm1 hm2 => hF m hm1 (by omega))
      · have hEq : r = ℓ := by omega
        rcases hEq with rfl
        have hEr : E r = true := hT r le_rfl le_rfl
        have hEr1 : E (r + 1) = false := hF (r + 1) (by omega) (by omega)
        simp [hEr, hEr1]

/-- Language-level `(2k - 1)`-element BCO chain built from `E_r, Q_r ∈ Σ_{j+1}^{P,A}`. -/
def bcoChainLangs (E Q : ℕ → Lang) : ℕ → ℕ → List Lang
  | 0, _ => []
  | 1, r => [fun x => E r x && Q r x]
  | n + 2, r =>
    (fun x => E (r + 1) x || (E r x && Q r x)) :: E (r + 1) :: bcoChainLangs E Q (n + 1) (r + 1)

/-- Length and membership of `bcoChainLangs`. -/
theorem bcoChainLangs_spec {𝒞 : Lang → Prop}
    (hand : ∀ {M₁ M₂}, 𝒞 M₁ → 𝒞 M₂ → 𝒞 (fun x => M₁ x && M₂ x))
    (hor : ∀ {M₁ M₂}, 𝒞 M₁ → 𝒞 M₂ → 𝒞 (fun x => M₁ x || M₂ x))
    {E Q : ℕ → Lang} (hE : ∀ r, 𝒞 (E r)) (hQ : ∀ r, 𝒞 (Q r)) :
    ∀ k r : ℕ,
      (bcoChainLangs E Q k r).length = 2 * k - 1 ∧
      (∀ M ∈ bcoChainLangs E Q k r, 𝒞 M) ∧
      ∀ x : Val, (bcoChainLangs E Q k r).map (fun M => M x) =
        bcoChainBits (fun i => E i x) (fun i => Q i x) k r := by
  intro k
  induction k with
  | zero => intro _; exact ⟨rfl, fun _ h => by simp [bcoChainLangs] at h, fun _ => rfl⟩
  | succ k ih =>
    cases k with
    | zero =>
      intro r
      refine ⟨rfl, fun M hM => ?_, fun _ => rfl⟩
      simp only [bcoChainLangs, List.mem_singleton] at hM; subst hM; exact hand (hE r) (hQ r)
    | succ k =>
      intro r
      obtain ⟨hlen, hmem, hmap⟩ := ih (r + 1)
      refine ⟨by simp [bcoChainLangs, hlen]; omega, fun M hM => ?_, fun x => ?_⟩
      · simp only [bcoChainLangs, List.mem_cons] at hM
        rcases hM with rfl | rfl | hM
        · exact hor (hE (r + 1)) (hand (hE r) (hQ r))
        · exact hE (r + 1)
        · exact hmem M hM
      · simp [bcoChainLangs, bcoChainBits, hmap x]

/-- General binary-search query-tree lemma: given an antitone sequence of `Σ_{j+1}^{P,A}` flags `E`
and branch languages `Q_r` each decidable in `q₀` queries to `U`, deciding `Q_{ℓ*}` at the maximum
`ℓ* ∈ [a, a + len)` with `E ℓ* x = true` takes at most `Nat.clog 2 len + q₀` queries to `U`. -/
theorem binarySearch_inPQueryFixed {A U : Oracle} {q₀ : ℕ}
    {E Q : ℕ → Lang}
    (hEred : ∀ r : ℕ, PolyReduces A (E r) U)
    (hQ : ∀ r : ℕ, InPQueryFixed A U q₀ (Q r)) :
    ∀ (len : ℕ), 1 ≤ len → ∀ (a : ℕ),
      ∃ L' : Lang, InPQueryFixed A U (Nat.clog 2 len + q₀) L' ∧
        ∀ x : Val, ∀ ℓ : ℕ, a ≤ ℓ → ℓ < a + len →
          (∀ m, a ≤ m → m ≤ ℓ → E m x = true) →
          (∀ m, ℓ < m → m < a + len → E m x = false) →
          L' x = Q ℓ x := by
  intro len
  induction len using Nat.strongRecOn with
  | ind len ih =>
    intro hlen a
    by_cases h1 : len = 1
    · subst h1
      refine ⟨Q a, by simpa [Nat.clog_one_right] using hQ a, fun x ℓ hge hlt _ _ => ?_⟩
      have : ℓ = a := by omega
      subst this; rfl
    · have hlen2 : 2 ≤ len := by omega
      let mid := a + len / 2
      let len₁ := len / 2
      let len₂ := len - len / 2
      have hlen1_pos : 1 ≤ len₁ := by omega
      have hlen2_pos : 1 ≤ len₂ := by omega
      have hlen1_lt : len₁ < len := by omega
      have hlen2_lt : len₂ < len := by omega
      obtain ⟨Lt, hLt_q, hLt_spec⟩ := ih len₂ hlen2_lt hlen2_pos mid
      obtain ⟨Lf, hLf_q, hLf_spec⟩ := ih len₁ hlen1_lt hlen1_pos a
      obtain ⟨fmid, hfmid, hfmid_eq⟩ := hEred mid
      have hclog : Nat.clog 2 len = Nat.clog 2 ((len + 1) / 2) + 1 :=
        Nat.clog_of_one_lt (by omega) (by omega)
      have hlen1_le : len₁ ≤ (len + 1) / 2 := by omega
      have hlen2_le : len₂ ≤ (len + 1) / 2 := by omega
      have hq1 : Nat.clog 2 len₁ + q₀ ≤ Nat.clog 2 ((len + 1) / 2) + q₀ :=
        Nat.add_le_add_right (Nat.clog_mono_right 2 hlen1_le) q₀
      have hq2 : Nat.clog 2 len₂ + q₀ ≤ Nat.clog 2 ((len + 1) / 2) + q₀ :=
        Nat.add_le_add_right (Nat.clog_mono_right 2 hlen2_le) q₀
      let L' : Lang := fun x => if U (fmid x) then Lt x else Lf x
      have hL'_q : InPQueryFixed A U (Nat.clog 2 len + q₀) L' := by
        rw [hclog, Nat.add_right_comm]
        exact ⟨fmid, Lt, Lf, hfmid, inPQueryFixed_mono hq2 hLt_q, inPQueryFixed_mono hq1 hLf_q,
          fun _ => rfl⟩
      refine ⟨L', hL'_q, fun x ℓ hge hlt hT hF => ?_⟩
      simp only [L', ← hfmid_eq x]
      by_cases hmid : mid ≤ ℓ
      · have hEm : E mid x = true := hT mid (by omega) hmid
        simp only [hEm, ↓reduceIte]
        exact hLt_spec x ℓ hmid (by dsimp [mid, len₂]; omega)
          (fun m hm1 hm2 => hT m (by omega) hm2)
          (fun m hm1 hm2 => hF m hm1 (by dsimp [mid, len₂] at hm2; omega))
      · have hEm : E mid x = false := hF mid (by omega) (by dsimp [mid]; omega)
        simp only [hEm, Bool.false_eq_true, ↓reduceIte]
        exact hLf_spec x ℓ hge (by dsimp [mid, len₁] at hmid ⊢; omega)
          (fun m hm1 hm2 => hT m hm1 hm2)
          (fun m hm1 hm2 => hF m hm1 (by dsimp [len₁] at hm2; omega))

/-- **BCO Master Advice-Elimination Decomposition (`bco93_sigma_j_plus_2_master`):**
for ANY oracle `A`, `j ≥ 1`, `k ≥ 1`, assuming `DIFF_k(Σ_j^{P,A}) = co-DIFF_k(Σ_j^{P,A})`,
every language `L ∈ Σ_{j+2}^{P,A}` simultaneously satisfies:
1. `InDiffK (InSigmaP A (j + 1)) (2 * k - 1) L` (`Σ_{j+2}^{P,A} ⊆ DIFF_{2k-1}(Σ_{j+1}^{P,A})`),
2. `InPQueryFixed A (univSigmaLang A (j + 1)) (Nat.clog 2 k + 1) L`
   (`Σ_{j+2}^{P,A} ⊆ P^{Σ_{j+1}^{P,A}[⌈log₂ k⌉ + 1]}`),
3. `InPQueryConst A (InSigmaP A (j + 1)) (Nat.clog 2 k + 1) L`, and
4. `InDeltaP A (j + 2) L`. -/
theorem bco93_sigma_j_plus_2_master {A : Oracle} {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k)
    (hcol : ∀ M : Lang, InDiffK (InSigmaP A j) k M ↔ InCoDiffK (InSigmaP A j) k M)
    {L : Lang} (hL : InSigmaP A (j + 2) L) :
    InDiffK (InSigmaP A (j + 1)) (2 * k - 1) L ∧
    InPQueryFixed A (univSigmaLang A (j + 1)) (Nat.clog 2 k + 1) L ∧
    InPQueryConst A (InSigmaP A (j + 1)) (Nat.clog 2 k + 1) L ∧
    InDeltaP A (j + 2) L := by
  have hcoInDiff : InDiffK (InSigmaP A j) k (coDiffCompleteLang A j k) :=
    (hcol _).mpr (coDiffCompleteLang_complete A j k).1
  obtain ⟨h, hh, hred0⟩ := diffCompleteLang_hard A j k hcoInDiff
  have hred : ∀ v : Val, (!bhEval ((valToTuple k v).map (univSigmaLang A j))) =
      bhEval ((valToTuple k (h v)).map (univSigmaLang A j)) := fun v => by
    simpa [coDiffCompleteLang, diffCompleteLang, compLang] using hred0 v
  rcases hL with ⟨R, c₁, d₁, hRpi, hLspec⟩
  obtain ⟨S, c₂, d₂, hS, hRspec⟩ := (inPiP_succ_iff A j R).mp hRpi
  obtain ⟨g, hg, hgeq⟩ := univSigmaLang_hard A j hS
  obtain ⟨cg, dg, hgsz⟩ := hg.size_bound
  -- Compute uniform polynomial upper bound `N(x)` on `(g ((x, w₁), w₂)).size`:
  let D1 := max d₁ 1
  let D2 := max D1 (D1 * d₂)
  let c₁' := max 1 c₁
  let C2 := c₁' + 2 + c₂ * (c₁' + 3) ^ d₂ + 2
  let CN := cg * (C2 + 1) ^ dg + 1
  let DN := D2 * dg
  let N : Val → ℕ := fun x => CN * (x.size + 1) ^ DN
  have hN_poly : PolyPureFn (fun x => natToVal (N x)) :=
    ((polyPureFn_unaryPoly CN DN).comp polyPureFn_size).of_eq fun x => by rw [valToNat_natToVal]
  have hN_bound : ∀ (x w₁ w₂ : Val),
      w₁.size ≤ c₁ * (x.size + 1) ^ d₁ →
      w₂.size ≤ c₂ * ((Val.pair x w₁).size + 1) ^ d₂ →
      (g (.pair (.pair x w₁) w₂)).size ≤ N x := by
    intro x w₁ w₂ hw₁ hw₂
    have hN : 1 ≤ x.size + 1 := by omega
    have hp1 : (x.size + 1) ^ d₁ ≤ (x.size + 1) ^ D1 := pow_le_pow_of_le hN (le_max_left _ _)
    have hpx : x.size + 1 ≤ (x.size + 1) ^ D1 := by
      simpa [pow_one] using pow_le_pow_of_le hN (le_max_right d₁ 1)
    have hxw1 : (Val.pair x w₁).size + 1 ≤ (c₁' + 1) * (x.size + 1) ^ D1 + 2 := by
      have h1 : c₁ * (x.size + 1) ^ d₁ ≤ c₁' * (x.size + 1) ^ D1 :=
        Nat.mul_le_mul (le_max_right 1 c₁) hp1
      simp only [Val.size]; rw [Nat.add_mul, Nat.one_mul]; omega
    have hw2_pow : ((Val.pair x w₁).size + 1) ^ d₂ ≤ (c₁' + 3) ^ d₂ * (x.size + 1) ^ (D1 * d₂) :=
      le_trans (Nat.pow_le_pow_left hxw1 d₂) (poly_comp_pow_le hN)
    have hD1le : (x.size + 1) ^ D1 ≤ (x.size + 1) ^ D2 := pow_le_pow_of_le hN (le_max_left _ _)
    have hD2le : (x.size + 1) ^ (D1 * d₂) ≤ (x.size + 1) ^ D2 :=
      pow_le_pow_of_le hN (le_max_right _ _)
    have h1p : 1 ≤ (x.size + 1) ^ D2 := Nat.one_le_pow D2 _ hN
    have hxw1_le : (Val.pair x w₁).size ≤ (c₁' + 2) * (x.size + 1) ^ D2 := by
      have h1 : (c₁' + 1) * (x.size + 1) ^ D1 ≤ (c₁' + 1) * (x.size + 1) ^ D2 :=
        Nat.mul_le_mul_left _ hD1le
      have hexp : (c₁' + 2) * (x.size + 1) ^ D2 =
          (c₁' + 1) * (x.size + 1) ^ D2 + (x.size + 1) ^ D2 := by ring
      omega
    have hw2_le : w₂.size ≤ c₂ * (c₁' + 3) ^ d₂ * (x.size + 1) ^ D2 := by
      have hm := Nat.mul_le_mul_left c₂ hw2_pow; rw [← Nat.mul_assoc] at hm
      exact le_trans hw₂ (le_trans hm (Nat.mul_le_mul_left _ hD2le))
    have htriple : (Val.pair (.pair x w₁) w₂).size + 1 ≤ C2 * (x.size + 1) ^ D2 + 1 := by
      have hexp : C2 * (x.size + 1) ^ D2 =
          (c₁' + 2) * (x.size + 1) ^ D2 + c₂ * (c₁' + 3) ^ d₂ * (x.size + 1) ^ D2 +
            2 * (x.size + 1) ^ D2 := by dsimp [C2]; ring
      simp only [Val.size] at hxw1_le ⊢; omega
    have hpow : ((Val.pair (.pair x w₁) w₂).size + 1) ^ dg ≤ (C2 + 1) ^ dg * (x.size + 1) ^ DN :=
      le_trans (Nat.pow_le_pow_left htriple dg) (poly_comp_pow_le hN)
    have hmul := Nat.mul_le_mul_left cg hpow; rw [← Nat.mul_assoc] at hmul
    have hle : cg * (C2 + 1) ^ dg * (x.size + 1) ^ DN ≤ CN * (x.size + 1) ^ DN :=
      Nat.mul_le_mul_right _ (by dsimp [CN]; omega)
    exact le_trans (hgsz _) (le_trans hmul hle)
  -- Define `E r ∈ Σ_{j+1}^{P,A}` and `Q r ∈ Σ_{j+1}^{P,A}`:
  let E : ℕ → Lang := fun r x => existsHardSeqLang A j k h r (natToVal (N x))
  have hE : ∀ r, InSigmaP A (j + 1) (E r) := fun r =>
    inSigmaP_comp (existsHardSeq_inSigmaP_succ A hj hh r) (hN_poly.toPolyOProg A)
  classical
  let Q : ℕ → Lang := fun r x =>
    decide (∃ s : List Val, s.length = r ∧ IsHardSeq (univSigmaLang A j) h k (N x) s ∧
      ∃ w₁ : Val, w₁.size ≤ c₁ * (x.size + 1) ^ d₁ ∧
        ∀ w₂ : Val, w₂.size ≤ c₂ * ((Val.pair x w₁).size + 1) ^ d₂ →
          ¬ EasyWitness (univSigmaLang A j) h k (N x) s (g (.pair (.pair x w₁) w₂)))
  have hQ_iff : ∀ r x, Q r x = true ↔
      ∃ s : List Val, s.length = r ∧ IsHardSeq (univSigmaLang A j) h k (N x) s ∧
        ∃ w₁ : Val, w₁.size ≤ c₁ * (x.size + 1) ^ d₁ ∧
          ∀ w₂ : Val, w₂.size ≤ c₂ * ((Val.pair x w₁).size + 1) ^ d₂ →
            ¬ EasyWitness (univSigmaLang A j) h k (N x) s (g (.pair (.pair x w₁) w₂)) :=
    fun r x => by simp only [Q, decide_eq_true_eq]
  have hQ : ∀ r, InSigmaP A (j + 1) (Q r) := by
    intro r
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    let Inner : Lang := fun u =>
      let x := u.fstVal.fstVal; let sv := u.fstVal.sndVal.fstVal
      let w₁ := u.fstVal.sndVal.sndVal; let w₂ := u.sndVal
      !decide (w₂.size ≤ c₂ * ((Val.pair x w₁).size + 1) ^ d₂) ||
        !easyWitnessLang A (j' + 1) k h r
          (.pair (natToVal (N x)) (.pair sv (g (.pair (.pair x w₁) w₂))))
    have hInner : InPiP A (j' + 1) Inner := by
      have hfst := polyPureFn_fst; have hsnd := polyPureFn_snd
      have hx := hfst.comp hfst
      have hsv := hfst.comp (hsnd.comp hfst)
      have hw1 := hsnd.comp (hsnd.comp hfst)
      have hw2 := hsnd
      have hchk : InPA A (fun u =>
          !decide (u.sndVal.size ≤
            c₂ * ((Val.pair u.fstVal.fstVal u.fstVal.sndVal.sndVal).size + 1) ^ d₂)) :=
        inPA_not (PolyPureFn.toPolyOProg
          ((polyPureFn_sizeLePoly c₂ d₂).comp (hw2.pair (hx.pair hw1))) A)
      have hnew : InPiP A (j' + 1) (fun u =>
          !easyWitnessLang A (j' + 1) k h r
            (.pair (natToVal (N u.fstVal.fstVal)) (.pair u.fstVal.sndVal.fstVal
              (g (.pair (.pair u.fstVal.fstVal u.fstVal.sndVal.sndVal) u.sndVal))))) := by
        have hcomp : InPiP A (j' + 1) (compLang (easyWitnessLang A (j' + 1) k h r)) := by
          simpa [InPiP] using easyWitness_inSigmaP A (by omega) hh r
        exact inPiP_comp hcomp (PolyPureFn.toPolyOProg
          ((hN_poly.comp hx).pair (hsv.pair (hg.comp ((hx.pair hw1).pair hw2)))) A)
      exact inPiP_or (inPA_subset_inSigmaP (j' + 1) (inPA_not hchk)) hnew
    let AllW2 : Lang := fun z =>
      decide (∀ w₂ : Val, w₂.size ≤ c₂ * ((Val.pair z.fstVal z.sndVal.sndVal).size + 1) ^ d₂ →
        ¬ EasyWitness (univSigmaLang A (j' + 1)) h k (N z.fstVal)
          (valToTuple r z.sndVal.fstVal) (g (.pair (.pair z.fstVal z.sndVal.sndVal) w₂)))
    have hAllW2_iff : ∀ z, AllW2 z = true ↔
        ∀ w₂ : Val, w₂.size ≤ c₂ * ((Val.pair z.fstVal z.sndVal.sndVal).size + 1) ^ d₂ →
          ¬ EasyWitness (univSigmaLang A (j' + 1)) h k (N z.fstVal)
            (valToTuple r z.sndVal.fstVal) (g (.pair (.pair z.fstVal z.sndVal.sndVal) w₂)) :=
      fun z => by simp only [AllW2, decide_eq_true_eq]
    have hAllW2 : InPiP A (j' + 1) AllW2 := by
      refine inPiP_forall_absorb (c₁ := c₂ * 4 ^ d₂) (d₁ := d₂) hInner fun z => ?_
      rw [hAllW2_iff z]
      simp only [Inner, Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
        decide_eq_true_eq, easyWitnessLang_eq_true, fstVal_pair_eq, sndVal_pair_eq,
        valToNat_natToVal]
      constructor
      · intro hall w₂ _
        by_cases hw₂ : w₂.size ≤ c₂ * ((Val.pair z.fstVal z.sndVal.sndVal).size + 1) ^ d₂
        · exact Or.inr (hall w₂ hw₂)
        · exact Or.inl (fun h => hw₂ (of_decide_eq_true h))
      · intro hall w₂ hw₂
        have hsz : (Val.pair z.fstVal z.sndVal.sndVal).size + 1 ≤ 4 * (z.size + 1) := by
          have h1 := z.fstVal_size_le
          have h2 := le_trans z.sndVal.sndVal_size_le z.sndVal_size_le
          simp only [Val.size]; omega
        have hle : w₂.size ≤ c₂ * 4 ^ d₂ * (z.size + 1) ^ d₂ := by
          have hpow := Nat.pow_le_pow_left hsz d₂
          rw [Nat.mul_pow] at hpow
          have hm := Nat.mul_le_mul_left c₂ hpow
          rw [← Nat.mul_assoc] at hm
          exact le_trans hw₂ hm
        rcases hall w₂ hle with hno | hok
        · exact absurd (decide_eq_true hw₂) hno
        · exact hok
    let Body : Lang := fun z =>
      decide (z.sndVal.sndVal.size ≤ c₁ * (z.fstVal.size + 1) ^ d₁) &&
      (isHardSeqLang A (j' + 1) k h r (.pair (natToVal (N z.fstVal)) z.sndVal.fstVal) && AllW2 z)
    have hBody : InPiP A (j' + 1) Body := by
      have hw1chk : InPA A (fun z =>
          decide (z.sndVal.sndVal.size ≤ c₁ * (z.fstVal.size + 1) ^ d₁)) :=
        PolyPureFn.toPolyOProg ((polyPureFn_sizeLePoly c₁ d₁).comp
          ((polyPureFn_snd.comp polyPureFn_snd).pair polyPureFn_fst)) A
      have hhs : InPiP A (j' + 1) (fun z =>
          isHardSeqLang A (j' + 1) k h r (.pair (natToVal (N z.fstVal)) z.sndVal.fstVal)) :=
        inPiP_comp (isHardSeq_inPiP A (by omega) hh r)
          (PolyPureFn.toPolyOProg ((hN_poly.comp polyPureFn_fst).pair
            (polyPureFn_fst.comp polyPureFn_snd)) A)
      exact inPiP_and (inPA_subset_inSigmaP (j' + 1) (inPA_not hw1chk)) (inPiP_and hhs hAllW2)
    let Cw := r * (CN + 1) + c₁ + 3
    let Dw := max DN d₁
    refine ⟨Body, Cw, Dw, hBody, fun x => ?_⟩
    rw [hQ_iff r x]
    simp only [Body, Bool.and_eq_true, decide_eq_true_eq, isHardSeqLang_eq_true, hAllW2_iff,
      fstVal_pair_eq, sndVal_pair_eq, valToNat_natToVal]
    constructor
    · rintro ⟨s, hslen, hs, w₁, hw₁, hall⟩
      refine ⟨.pair (listToVal s) w₁, ?_, decide_eq_true hw₁,
        by simpa [valToTuple_listToVal hslen] using hs,
        by simpa [valToTuple_listToVal hslen] using hall⟩
      have hN1 : 1 ≤ x.size + 1 := by omega
      have h1p : 1 ≤ (x.size + 1) ^ Dw := Nat.one_le_pow Dw _ hN1
      have hlsz := listToVal_size_le_of_forall (B := N x) fun y hy => (isHardSeq_mem hs y hy).1
      rw [hslen] at hlsz
      have hNle : N x + 1 ≤ (CN + 1) * (x.size + 1) ^ Dw := by
        have hp : (x.size + 1) ^ DN ≤ (x.size + 1) ^ Dw := pow_le_pow_of_le hN1 (le_max_left DN d₁)
        have hm : CN * (x.size + 1) ^ DN ≤ CN * (x.size + 1) ^ Dw := Nat.mul_le_mul_left CN hp
        rw [Nat.add_mul CN 1 ((x.size + 1) ^ Dw), Nat.one_mul]
        exact Nat.add_le_add hm h1p
      have hrmul : r * (N x + 1) ≤ r * (CN + 1) * (x.size + 1) ^ Dw := by
        rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left r hNle
      have hw1le : w₁.size ≤ c₁ * (x.size + 1) ^ Dw :=
        le_trans hw₁ (Nat.mul_le_mul_left c₁ (pow_le_pow_of_le hN1 (le_max_right DN d₁)))
      have hexp : Cw * (x.size + 1) ^ Dw =
          r * (CN + 1) * (x.size + 1) ^ Dw + c₁ * (x.size + 1) ^ Dw + 3 * (x.size + 1) ^ Dw := by
        dsimp [Cw]; ring
      simp only [Val.size]; omega
    · rintro ⟨w, _, hw₁, hs, hall⟩
      exact ⟨valToTuple r w.fstVal, valToTuple_length r w.fstVal, hs, w.sndVal,
        of_decide_eq_true hw₁, hall⟩
  -- Key semantic equivalence: at any maximal hard-sequence length `ℓ < k`, `L x = Q ℓ x`!
  have hL_eq_Q : ∀ (x : Val) (ℓ : ℕ), ℓ < k →
      (∀ m, m ≤ ℓ → E m x = true) → (∀ m, ℓ < m → m < k → E m x = false) →
      L x = Q ℓ x := by
    intro x ℓ hℓlt hT hF
    apply Bool.eq_iff_iff.mpr
    have hEℓ : ExistsHardSeq (univSigmaLang A j) h k (N x) ℓ := by
      have h1 := hT ℓ le_rfl
      simpa [E, existsHardSeqLang_eq_true, valToNat_natToVal] using h1
    have hMaxAll : ∀ s : List Val, s.length = ℓ → IsHardSeq (univSigmaLang A j) h k (N x) s →
        IsMaxHardSeq (univSigmaLang A j) h k (N x) s := by
      intro s hlen hs
      refine ⟨by omega, hs, fun htop z _ hzs => ?_⟩
      have h1 := hF (ℓ + 1) (by omega) (by omega)
      have hnot : ¬ ExistsHardSeq (univSigmaLang A j) h k (N x) (ℓ + 1) := by
        simpa [E, Bool.eq_false_iff, ne_eq, existsHardSeqLang_eq_true, valToNat_natToVal] using h1
      exact hnot ⟨z :: s, by simp [hlen], hzs⟩
    rw [hLspec x, hQ_iff ℓ x]
    constructor
    · rintro ⟨w₁, hw₁, hRw₁⟩
      rcases hEℓ with ⟨s, hlen, hs⟩
      have hmax := hMaxAll s hlen hs
      refine ⟨s, hlen, hs, w₁, hw₁, fun w₂ hw₂ hew => ?_⟩
      have hSt : S (.pair (.pair x w₁) w₂) = true := (hRspec (.pair x w₁)).mp hRw₁ w₂ hw₂
      have hUt : univSigmaLang A j (g (.pair (.pair x w₁) w₂)) = true := by rw [← hgeq]; exact hSt
      have hUf : univSigmaLang A j (g (.pair (.pair x w₁) w₂)) = false :=
        (maxHardSeq_dichotomy hred hmax (hN_bound x w₁ w₂ hw₁ hw₂)).mpr hew
      rw [hUt] at hUf; exact Bool.noConfusion hUf
    · rintro ⟨s, hlen, hs, w₁, hw₁, hall⟩
      have hmax := hMaxAll s hlen hs
      refine ⟨w₁, hw₁, (hRspec (.pair x w₁)).mpr fun w₂ hw₂ => ?_⟩
      rw [hgeq]
      cases hU : univSigmaLang A j (g (.pair (.pair x w₁) w₂)) with
      | true => rfl
      | false =>
        exfalso
        exact hall w₂ hw₂ ((maxHardSeq_dichotomy hred hmax (hN_bound x w₁ w₂ hw₁ hw₂)).mp hU)
  -- Extract all 4 conclusions!
  have hDiff : InDiffK (InSigmaP A (j + 1)) (2 * k - 1) L := by
    rw [inDiffK_iff_list]
    obtain ⟨hlen, hmem, hmap⟩ :=
      bcoChainLangs_spec (fun h₁ h₂ => inSigmaP_and h₁ h₂) (fun h₁ h₂ => inSigmaP_or h₁ h₂) hE hQ k 0
    refine ⟨bcoChainLangs E Q k 0, hlen, hmem, fun x => ?_⟩
    rw [hmap x]
    obtain ⟨ℓ, s, hℓlt, hslen, hmax, hno⟩ := exists_maxHardSeq (univSigmaLang A j) h hk (N x)
    have hT : ∀ m, 0 ≤ m → m ≤ ℓ → E m x = true := fun m _ hle => by
      simp only [E, existsHardSeqLang_eq_true, valToNat_natToVal]
      exact existsHardSeq_anti hle ⟨s, hslen, hmax.2.1⟩
    have hF : ∀ m, ℓ < m → m < 0 + k → E m x = false := fun m h1 h2 => by
      simp only [E, Bool.eq_false_iff, ne_eq, existsHardSeqLang_eq_true, valToNat_natToVal]
      exact hno m h1 (by omega)
    rw [altDiff_bcoChainBits k 0 ℓ (Nat.zero_le ℓ) (by omega) hT hF]
    exact hL_eq_Q x ℓ hℓlt (fun m hm => hT m (Nat.zero_le m) hm)
      (fun m h1 h2 => hF m h1 (by omega))
  have hQuery : InPQueryFixed A (univSigmaLang A (j + 1)) (Nat.clog 2 k + 1) L := by
    have hEred : ∀ r, PolyReduces A (E r) (univSigmaLang A (j + 1)) := fun r =>
      (univSigmaLang_hard A (j + 1) (hE r)).toPolyReduces A
    have hQ1 : ∀ r, InPQueryFixed A (univSigmaLang A (j + 1)) 1 (Q r) := fun r => by
      obtain ⟨fq, hfq, hfqeq⟩ := univSigmaLang_hard A (j + 1) (hQ r)
      exact ⟨fq, fun _ => true, fun _ => false, hfq.toPolyOProg A,
        inPA_const A true, inPA_const A false, fun x => by
          rw [hfqeq x]; cases univSigmaLang A (j + 1) (fq x) <;> rfl⟩
    obtain ⟨L', hL'_q, hL'_spec⟩ := binarySearch_inPQueryFixed hEred hQ1 k hk 0
    have hEq : L' = L := funext fun x => by
      obtain ⟨ℓ, s, hℓlt, hslen, hmax, hno⟩ := exists_maxHardSeq (univSigmaLang A j) h hk (N x)
      have hT : ∀ m, 0 ≤ m → m ≤ ℓ → E m x = true := fun m _ hle => by
        simp only [E, existsHardSeqLang_eq_true, valToNat_natToVal]
        exact existsHardSeq_anti hle ⟨s, hslen, hmax.2.1⟩
      have hF : ∀ m, ℓ < m → m < 0 + k → E m x = false := fun m h1 h2 => by
        simp only [E, Bool.eq_false_iff, ne_eq, existsHardSeqLang_eq_true, valToNat_natToVal]
        exact hno m h1 (by omega)
      rw [hL'_spec x ℓ (Nat.zero_le ℓ) (by omega) hT hF,
        ← hL_eq_Q x ℓ hℓlt (fun m hm => hT m (Nat.zero_le m) hm)
          (fun m h1 h2 => hF m h1 (by omega))]
    rwa [← hEq]
  have hConst : InPQueryConst A (InSigmaP A (j + 1)) (Nat.clog 2 k + 1) L :=
    ⟨univSigmaLang A (j + 1), univSigmaLang_mem A (j + 1), hQuery⟩
  exact ⟨hDiff, hQuery, hConst, inPQueryConst_subset_inDeltaP hConst⟩

/-- **Sharp BCO Level Collapse (`bco93_sigma_j_plus_2_in_diff_2k_minus_1`):**
`DIFF_k(Σ_j^{P,A}) = co-DIFF_k(Σ_j^{P,A}) → Σ_{j+2}^{P,A} ⊆ DIFF_{2k-1}(Σ_{j+1}^{P,A})`. -/
theorem bco93_sigma_j_plus_2_in_diff_2k_minus_1 {A : Oracle} {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k)
    (hcol : ∀ M : Lang, InDiffK (InSigmaP A j) k M ↔ InCoDiffK (InSigmaP A j) k M) :
    ∀ L : Lang, InSigmaP A (j + 2) L → InDiffK (InSigmaP A (j + 1)) (2 * k - 1) L :=
  fun _ hL => (bco93_sigma_j_plus_2_master hj hk hcol hL).1

/-- **Sharp BCO Logarithmic-Query & `Δ_{j+2}^{P,A}` Collapse (`bco93_sigma_j_plus_2_in_pQuery_log`):**
`DIFF_k(Σ_j^{P,A}) = co-DIFF_k(Σ_j^{P,A}) → Σ_{j+2}^{P,A} ⊆ P^{Σ_{j+1}^{P,A}[⌈log₂ k⌉ + 1]} ⊆ Δ_{j+2}^{P,A}`. -/
theorem bco93_sigma_j_plus_2_in_pQuery_log {A : Oracle} {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k)
    (hcol : ∀ M : Lang, InDiffK (InSigmaP A j) k M ↔ InCoDiffK (InSigmaP A j) k M) :
    ∀ L : Lang, InSigmaP A (j + 2) L →
      InPQueryConst A (InSigmaP A (j + 1)) (Nat.clog 2 k + 1) L ∧ InDeltaP A (j + 2) L :=
  fun _ hL =>
    let h := bco93_sigma_j_plus_2_master hj hk hcol hL
    ⟨h.2.2.1, h.2.2.2⟩

/-- **BCO `Σ_{j+2}^{P,A} = Π_{j+2}^{P,A}` Collapse (`bco93_sigma_j_plus_2_eq_pi_j_plus_2`):**
`DIFF_k(Σ_j^{P,A}) = co-DIFF_k(Σ_j^{P,A}) → Σ_{j+2}^{P,A} = Π_{j+2}^{P,A}`. -/
theorem bco93_sigma_j_plus_2_eq_pi_j_plus_2 {A : Oracle} {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k)
    (hcol : ∀ M : Lang, InDiffK (InSigmaP A j) k M ↔ InCoDiffK (InSigmaP A j) k M) :
    ∀ L : Lang, InSigmaP A (j + 2) L ↔ InPiP A (j + 2) L := by
  have hSub : ∀ M : Lang, InSigmaP A (j + 2) M → InPiP A (j + 2) M := fun M hM =>
    (inPQueryConst_subset_sigma_pi_succ (bco93_sigma_j_plus_2_master hj hk hcol hM).2.2.1).2
  intro L
  exact ⟨hSub L, fun hL => by simpa [InPiP] using hSub (compLang L) hL⟩

/-- **Sharp `k = 1` Collapse (`bco93_k_eq_1_sharp_collapse`):** at `k = 1`, `DIFF_1(Σ_j^{P,A}) =
co-DIFF_1(Σ_j^{P,A})` is identically `Σ_j^{P,A} = Π_j^{P,A}`, collapsing `PH^A` all the way to
`Σ_j^{P,A}` with zero advice strings. -/
theorem bco93_k_eq_1_sharp_collapse {A : Oracle} {j : ℕ} (hj : 1 ≤ j)
    (hcol : ∀ M : Lang, InDiffK (InSigmaP A j) 1 M ↔ InCoDiffK (InSigmaP A j) 1 M) :
    (∀ L : Lang, InSigmaP A j L ↔ InPiP A j L) ∧
    (∀ L : Lang, InPH A L ↔ InSigmaP A j L) := by
  have heq : ∀ L : Lang, InSigmaP A j L ↔ InPiP A j L := fun L => by
    simpa [inDiffK_one_iff, InCoDiffK, InPiP] using hcol L
  exact ⟨heq, (ph_upward_collapse hj heq).2⟩

end PNP.BCO93HardStringInductionCore
