/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CepekChromy20SwitchListCore
import PNP.Bryant86CanonicityAndApplyCore
import PNP.Bryant86OrderingSeparationTheorem

/-!
# Čepek–Chromý (IJCAI 2020) OBDD Succinctness, Repaired Lemma 10, `PI`/`IP`, & `PI || MODS`

This module formalizes Section 3 (`Definitions 5 & 8`, `Lemmas 6, 9, 10`, `Corollary 11`,
`Theorem 12`, `Propositions 13 & 14`, and `Corollary 15`) of Ondřej Čepek and Miloš Chromý,
*"Switch-List Representations in a Knowledge Compilation Map"*, *IJCAI-20*, pp. 1651–1657,
`doi:10.24963/ijcai.2020/229`, with zero direct `import Mathlib.*` dependencies:

1. **Bit Insertion & Relevant / Maximal Relevant Vectors (`Section 1`):**
   - Defines `insertBit` and proves coordinate insertion/deletion identities.
   - Defines `IsRelevant` (`Definition 5`) and `IsMaxRelevant` (`Definition 8`) permitting the
     empty prefix `[]` (`0 ≤ l < n`), and proves `Lemma 6` (`≤ k` relevant vectors of length `l`)
     and `Lemma 9` (`≤ k` maximal relevant vectors across all lengths).
2. **Repaired `Lemma 10`, Published Counterexamples, & `Corollary 11` (`Section 2`):**
   - Refutes the published `1`-indexed `≥ m` and non-empty-prefix restrictions of `Lemma 10` on
     `n = 2, f(x_0, x_1) = x_0, I = {0}` and `n = 3, f(x_0, x_1, x_2) = x_0 ∧ x_1, I = {1}`.
   - Proves the repaired `0`-indexed `Lemma 10` (`length ≥ m_0` with the exact three-way partition
     conservation law `V = V_= ⊔ V_0 ⊔ V_1`), derives `Corollary 11` (`≤ |I| · k + 1` distinct
     subfunctions), and bridges directly to `Bryant86CanonicityAndApplyCore.allCofactors`.
3. **Canonical ROBDD Construction, `Theorem 12`, & `Proposition 13` (`Section 3`):**
   - Builds the canonical ROBDD `buildROBDDFromFn π f` via `Bryant86OBDDCore.reduceOBDD`, bridges
     Wegener's `Theorem 12` to `bryant86_level_width_eq_subfunctions` and
     `robdd_size_eq_sinks_add_sum_essential`, and proves `OBDD_< <_s SL` for every fixed variable
     ordering family `ord` (via parity), `OBDD <_s SL`, and `OBDD <_s OBDD_<` (separating
     free-order `DM02.obddLang` from fixed-order `obddFixedOrderLang` via `Bryant86`).
4. **`Proposition 14` (`SL || PI`, `SL || IP`) & `Corollary 15` (`PI || MODS`) (`Section 4`):**
   - Proves `SL || PI`, `SL || IP`, and resolves the Darwiche–Marquis (2002) open problem
     `PI || MODS` (`Corollary 15`) via the `2n`-variable witness `f_n` (`n ≥ 1`) with `n` models,
     `≤ 2n` switches under every ordering, and `≥ 2^n` prime implicates.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.CepekChromy20OBDDSuccinctnessAndPITheorem

open PNP.DM02KnowledgeCompilationMapCore
open PNP.Bryant86OBDDCore
open PNP.Bryant86CanonicityAndApplyCore
open PNP.Bryant86OrderingSeparationTheorem
open PNP.CepekChromy20SwitchListCore

/-! ## Section 1: Bit Insertion & Relevant / Maximal Relevant Vectors (`Defs 5 & 8`, `Lemmas 6 & 9`) -/

/-- Inserts Boolean bit `val` at coordinate `i : Fin (n + 1)` into an `n`-bit vector `y`. -/
def insertBit {n : Nat} (i : Fin (n + 1)) (val : Bool) (y : Fin n → Bool) (k : Fin (n + 1)) : Bool :=
  if h1 : k.val < i.val then y ⟨k.val, by omega⟩
  else if h2 : k.val = i.val then val
  else y ⟨k.val - 1, by omega⟩

/-- Reading `insertBit i val y` at coordinate `i` returns `val`. -/
@[simp] theorem insertBit_self {n : Nat} (i : Fin (n + 1)) (val : Bool) (y : Fin n → Bool) :
    insertBit i val y i = val := by simp [insertBit]

/-- Reading `insertBit i val y` at `i.succAbove j` returns `y j`. -/
@[simp] theorem insertBit_succAbove {n : Nat} (i : Fin (n + 1)) (val : Bool)
    (y : Fin n → Bool) (j : Fin n) : insertBit i val y (i.succAbove j) = y j := by
  unfold insertBit Fin.succAbove
  split
  · rename_i h; have hlt : j.val < i.val := by simpa [Fin.lt_def] using h
    simp [hlt]
  · rename_i h
    have hge : i.val ≤ j.val := by
      have h' : ¬ j.val < i.val := by simpa [Fin.lt_def] using h
      omega
    simp [Fin.val_succ, show ¬ (j.val + 1 < i.val) by omega, show ¬ (j.val + 1 = i.val) by omega]

/-- Re-inserting `b i` into `b ∘ i.succAbove` recovers `b`. -/
theorem insertBit_self_comp_succAbove {n : Nat} (i : Fin (n + 1)) (b : Fin (n + 1) → Bool) :
    insertBit i (b i) (b ∘ i.succAbove) = b := funext fun k => by
  unfold insertBit
  by_cases hlt : k.val < i.val
  · simp only [hlt, ↓reduceDIte, Function.comp_apply]
    have hs : i.succAbove ⟨k.val, by omega⟩ = k := Fin.ext (by
      unfold Fin.succAbove
      simp only [show (⟨k.val, by omega⟩ : Fin n).castSucc < i by simp [Fin.lt_def, hlt],
        ↓reduceIte]; rfl)
    rw [hs]
  · simp only [hlt, ↓reduceDIte]
    by_cases heq : k.val = i.val
    · simp only [heq, ↓reduceDIte]; exact congrArg b (Fin.ext heq.symm)
    · simp only [heq, ↓reduceDIte, Function.comp_apply]
      have hs : i.succAbove ⟨k.val - 1, by omega⟩ = k := Fin.ext (by
        unfold Fin.succAbove
        simp only [show ¬ (⟨k.val - 1, by omega⟩ : Fin n).castSucc < i by simp [Fin.lt_def]; omega,
          ↓reduceIte, Fin.val_succ]; omega)
      rw [hs]

/-- Length-`l` prefix of a bit-vector `x : Fin n → Bool` (for `l ≤ n`). -/
def vecPrefix {n : Nat} (x : Fin n → Bool) (l : Nat) (hl : l ≤ n) : List Bool :=
  (List.finRange l).map fun j => x ⟨j.val, Nat.lt_of_lt_of_le j.isLt hl⟩

/-- Length of `vecPrefix x l hl` is `l`. -/
@[simp] theorem vecPrefix_length {n : Nat} (x : Fin n → Bool) (l : Nat) (hl : l ≤ n) :
    (vecPrefix x l hl).length = l := by simp [vecPrefix]

/-- Element `j` of `vecPrefix x l hl` is `x ⟨j, _⟩`. -/
theorem vecPrefix_getElem {n : Nat} (x : Fin n → Bool) (l : Nat) (hl : l ≤ n) (j : Nat)
    (hj : j < l) : (vecPrefix x l hl)[j]'(by simp [hj]) = x ⟨j, Nat.lt_of_lt_of_le hj hl⟩ := by
  simp [vecPrefix]

/-- Extracts coordinate `j < p.length` from a prefix match `vecPrefix x l hl = p`. -/
theorem getElem_of_vecPrefix_eq {n : Nat} {x : Fin n → Bool} {l : Nat} {hl : l ≤ n}
    {p : List Bool} (hx : vecPrefix x l hl = p) (j : Nat) (hj : j < p.length) :
    x ⟨j, by have hpl : p.length = l := by rw [← hx, vecPrefix_length]
             omega⟩ = p[j] := by
  subst hx; exact (vecPrefix_getElem x l hl j (by simpa using hj)).symm

/-- Two bit-vectors share the same length-`l` prefix iff they agree on all indices `< l`. -/
theorem vecPrefix_eq_iff {n : Nat} (x y : Fin n → Bool) (l : Nat) (hl : l ≤ n) :
    vecPrefix x l hl = vecPrefix y l hl ↔
      ∀ (j : Nat) (hj : j < l), x ⟨j, Nat.lt_of_lt_of_le hj hl⟩ = y ⟨j, Nat.lt_of_lt_of_le hj hl⟩ := by
  constructor
  · intro h j hj
    have h1 := getElem_of_vecPrefix_eq h j (by simp [hj])
    rw [vecPrefix_getElem y l hl j hj] at h1; exact h1
  · intro h; apply List.ext_getElem (by simp)
    intro j hj1 _; have hjl : j < l := by simpa using hj1
    rw [vecPrefix_getElem x l hl j hjl, vecPrefix_getElem y l hl j hjl]; exact h j hjl

/-- `bitsToNat` quotient by `2 ^ (n - l)` determines the length-`l` prefix of `x`. -/
theorem vecPrefix_eq_iff_div_eq :
    ∀ {n l : Nat} (hl : l ≤ n) (x y : Fin n → Bool),
      vecPrefix x l hl = vecPrefix y l hl ↔
        bitsToNat x / 2 ^ (n - l) = bitsToNat y / 2 ^ (n - l)
  | n, 0, _, x, y => by
    simp [vecPrefix, Nat.div_eq_of_lt (bitsToNat_lt x), Nat.div_eq_of_lt (bitsToNat_lt y)]
  | 0, l + 1, hl, _, _ => by omega
  | m + 1, l + 1, hl, x, y => by
    have hsub : m + 1 - (l + 1) = m - l := by omega
    rw [hsub]; set s := m - l
    have hsplit : ∀ b : Fin (m + 1) → Bool,
        bitsToNat b / 2 ^ s =
          (if b 0 then 2 ^ l else 0) + bitsToNat (fun k : Fin m => b k.succ) / 2 ^ s := fun b => by
      simp only [bitsToNat]
      have hpow : 2 ^ m = 2 ^ s * 2 ^ l := by rw [← Nat.pow_add]; congr 1; omega
      cases b 0
      · simp
      · simp only [↓reduceIte]; rw [hpow, Nat.mul_add_div (Nat.two_pow_pos s)]
    have hlt_tail : ∀ b : Fin (m + 1) → Bool,
        bitsToNat (fun k : Fin m => b k.succ) / 2 ^ s < 2 ^ l := fun b => by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos s)]
      have : 2 ^ l * 2 ^ s = 2 ^ m := by rw [← Nat.pow_add]; congr 1; omega
      have := bitsToNat_lt (fun k : Fin m => b k.succ); omega
    rw [hsplit x, hsplit y]
    have hxlt := hlt_tail x; have hylt := hlt_tail y
    have ih := vecPrefix_eq_iff_div_eq (by omega : l ≤ m)
      (fun k : Fin m => x k.succ) (fun k : Fin m => y k.succ)
    rw [vecPrefix_eq_iff] at ih ⊢
    constructor
    · intro h
      have h0 : x 0 = y 0 := h 0 (Nat.succ_pos l)
      rw [h0, ih.1 (fun j hj => h (j + 1) (Nat.succ_lt_succ hj))]
    · intro hdiv j hj
      have h0 : x 0 = y 0 := by
        cases hx0 : x 0 <;> cases hy0 : y 0
        · rfl
        · exfalso; simp [hx0, hy0] at hdiv
          exact Nat.not_le.2 hxlt (by rw [hdiv]; exact Nat.le_add_right _ _)
        · exfalso; simp [hx0, hy0] at hdiv
          exact Nat.not_le.2 hylt (by rw [← hdiv]; exact Nat.le_add_right _ _)
        · rfl
      have htail_div : bitsToNat (fun k : Fin m => x k.succ) / 2 ^ s =
          bitsToNat (fun k : Fin m => y k.succ) / 2 ^ s := by rw [h0] at hdiv; omega
      cases j with
      | zero => exact h0
      | succ j' => exact ih.2 htail_div j' (Nat.lt_of_succ_lt_succ hj)

/-- **Relevant Vector (`Definition 5`, allowing empty prefix `0 ≤ l < n`):** `p : List Bool` is
relevant for `f` if `p.length < n` and two assignments sharing prefix `p` yield different values. -/
def IsRelevant {n : Nat} (f : (Fin n → Bool) → Bool) (p : List Bool) : Prop :=
  ∃ h : p.length < n, ∃ x y : Fin n → Bool,
    vecPrefix x p.length (Nat.le_of_lt h) = p ∧
    vecPrefix y p.length (Nat.le_of_lt h) = p ∧ f x ≠ f y

/-- **Maximal Relevant Vector (`Definition 8`, allowing empty prefix):** `p` is relevant for `f`,
and neither `p ++ [false]` nor `p ++ [true]` is relevant for `f`. -/
def IsMaxRelevant {n : Nat} (f : (Fin n → Bool) → Bool) (p : List Bool) : Prop :=
  IsRelevant f p ∧ ¬ IsRelevant f (p ++ [false]) ∧ ¬ IsRelevant f (p ++ [true])

/-- Taking a prefix of a relevant vector preserves relevance. -/
theorem isRelevant_take {n : Nat} {f : (Fin n → Bool) → Bool} {q : List Bool}
    (hq : IsRelevant f q) {l : Nat} (hl : l ≤ q.length) : IsRelevant f (q.take l) := by
  rcases hq with ⟨hqlt, x, y, hx, hy, hne⟩
  have hlen : (q.take l).length = l := List.length_take_of_le hl
  have hmk : ∀ z : Fin n → Bool, vecPrefix z q.length (Nat.le_of_lt hqlt) = q →
      vecPrefix z (q.take l).length (by omega) = q.take l := fun z hz =>
    List.ext_getElem (by simp [hlen]) fun j hj1 _ => by
      have hjl : j < l := by simpa [hlen] using hj1
      rw [vecPrefix_getElem z _ _ j (by omega), List.getElem_take]
      exact getElem_of_vecPrefix_eq hz j (by omega)
  exact ⟨by omega, x, y, hmk x hx, hmk y hy, hne⟩

/-- Every relevant vector extends to a maximal relevant vector of at least its length. -/
theorem exists_maxRelevant_extension {n : Nat} {f : (Fin n → Bool) → Bool} :
    ∀ (d : Nat) (p : List Bool), n - p.length ≤ d → IsRelevant f p →
      ∃ q : List Bool, p.length ≤ q.length ∧ q.take p.length = p ∧ IsMaxRelevant f q
  | 0, _, _, hp => by rcases hp with ⟨hlt, _⟩; omega
  | d + 1, p, hd, hp => by
    by_cases h0 : IsRelevant f (p ++ [false])
    · rcases exists_maxRelevant_extension d (p ++ [false]) (by simp; omega) h0 with
        ⟨q, hqlen, hqtake, hqmax⟩
      refine ⟨q, by simp at hqlen; omega, ?_, hqmax⟩
      rw [show q.take p.length = (q.take (p ++ [false]).length).take p.length by
        rw [List.take_take, Nat.min_eq_left (by simp)], hqtake, List.take_left]
    · by_cases h1 : IsRelevant f (p ++ [true])
      · rcases exists_maxRelevant_extension d (p ++ [true]) (by simp; omega) h1 with
          ⟨q, hqlen, hqtake, hqmax⟩
        refine ⟨q, by simp at hqlen; omega, ?_, hqmax⟩
        rw [show q.take p.length = (q.take (p ++ [true]).length).take p.length by
          rw [List.take_take, Nat.min_eq_left (by simp)], hqtake, List.take_left]
      · exact ⟨p, Nat.le_refl _, List.take_length, hp, h0, h1⟩

/-- **`Lemma 6` (Witness Form):** Every relevant vector `p` of a valid identity-ordered SLR `s`
is a prefix of some switch vector `w ∈ s.switches`. -/
theorem lemma6_exists_switch_prefix {n : Nat} {s : SwitchListRep n} (hs : s.Valid)
    (hord : s.order = Equiv.refl (Fin n)) {p : List Bool} (hp : IsRelevant (evalSLR s) p) :
    ∃ w ∈ s.switches, vecPrefix (natToBits n w) p.length (Nat.le_of_lt hp.1) = p := by
  rcases hp with ⟨hlt, x, y, hx, hy, hne⟩
  have hdiv_xy : bitsToNat x / 2 ^ (n - p.length) = bitsToNat y / 2 ^ (n - p.length) :=
    (vecPrefix_eq_iff_div_eq (Nat.le_of_lt hlt) x y).1 (hx.trans hy.symm)
  have hev_x : evalSLR s x = evalAtIdx s.f0 s.switches (bitsToNat x) := by
    simp [evalSLR, vecToNat, hord]
  have hev_y : evalSLR s y = evalAtIdx s.f0 s.switches (bitsToNat y) := by
    simp [evalSLR, vecToNat, hord]
  rw [hev_x, hev_y] at hne
  have hbetween : ∃ w ∈ s.switches,
      min (bitsToNat x) (bitsToNat y) < w ∧ w ≤ max (bitsToNat x) (bitsToNat y) := by
    by_cases hle : bitsToNat x ≤ bitsToNat y
    · rcases exists_switch_of_evalAtIdx_ne hle hne with ⟨w, hw, h1, h2⟩
      exact ⟨w, hw, by omega, by omega⟩
    · rcases exists_switch_of_evalAtIdx_ne (Nat.le_of_not_le hle) hne.symm with ⟨w, hw, h1, h2⟩
      exact ⟨w, hw, by omega, by omega⟩
  rcases hbetween with ⟨w, hw, hgt, hle⟩
  refine ⟨w, hw, ?_⟩
  have hdiv_w : bitsToNat (natToBits n w) / 2 ^ (n - p.length) = bitsToNat x / 2 ^ (n - p.length) := by
    rw [bitsToNat_natToBits (hs.2 w hw).2]
    have h1 := Nat.div_le_div_right (c := 2 ^ (n - p.length)) (Nat.le_of_lt hgt)
    have h2 := Nat.div_le_div_right (c := 2 ^ (n - p.length)) hle
    by_cases hxy : bitsToNat x ≤ bitsToNat y
    · rw [min_eq_left hxy] at h1; rw [max_eq_right hxy] at h2; omega
    · rw [min_eq_right (Nat.le_of_not_le hxy)] at h1
      rw [max_eq_left (Nat.le_of_not_le hxy)] at h2; omega
  exact ((vecPrefix_eq_iff_div_eq (Nat.le_of_lt hlt) (natToBits n w) x).2 hdiv_w).trans hx

/-- Finite set of all Boolean prefixes of length `< n`. -/
def allPrefixes (n : Nat) : Finset (List Bool) :=
  (Finset.range n).biUnion fun l =>
    (Finset.univ : Finset (Fin n → Bool)).image fun x =>
      if h : l ≤ n then vecPrefix x l h else []

/-- Every `p : List Bool` with `p.length < n` belongs to `allPrefixes n`. -/
theorem mem_allPrefixes_iff {n : Nat} (p : List Bool) : p ∈ allPrefixes n ↔ p.length < n := by
  classical
  simp only [allPrefixes, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨l, hl, _, rfl⟩; simp [Nat.le_of_lt hl, hl]
  · intro hlt
    refine ⟨p.length, hlt, fun k => if hk : k.val < p.length then p[k.val] else false, ?_⟩
    simp only [Nat.le_of_lt hlt, ↓reduceDIte]
    apply List.ext_getElem (by simp)
    intro j hj1 _; have hjl : j < p.length := by simpa using hj1
    rw [vecPrefix_getElem _ p.length (Nat.le_of_lt hlt) j hjl]; simp [hjl]

/-- Finite set of all relevant vectors of length `l` for `f`. -/
noncomputable def relevantLenFinset {n : Nat} (f : (Fin n → Bool) → Bool) (l : Nat) :
    Finset (List Bool) := by
  classical
  exact (allPrefixes n).filter fun p => p.length = l ∧ IsRelevant f p

/-- Finite set of all maximal relevant vectors for `f` (across all lengths `0 ≤ l < n`). -/
noncomputable def maxRelevantFinset {n : Nat} (f : (Fin n → Bool) → Bool) : Finset (List Bool) := by
  classical
  exact (allPrefixes n).filter fun p => IsMaxRelevant f p

/-- Membership characterization of `maxRelevantFinset`. -/
theorem mem_maxRelevantFinset {n : Nat} {f : (Fin n → Bool) → Bool} {p : List Bool} :
    p ∈ maxRelevantFinset f ↔ IsMaxRelevant f p := by
  classical
  unfold maxRelevantFinset
  simp only [Finset.mem_filter, mem_allPrefixes_iff]
  exact ⟨fun h => h.2, fun h => ⟨h.1.1, h⟩⟩

/-- **`Lemma 6` (Čepek–Chromý 2020):** A `k`-switch function has at most `k` relevant vectors of
any fixed length `l < n` (including `l = 0`). -/
theorem lemma6_card_relevant_le {n : Nat} {s : SwitchListRep n} (hs : s.Valid)
    (hord : s.order = Equiv.refl (Fin n)) (l : Nat) (hl : l < n) :
    (relevantLenFinset (evalSLR s) l).card ≤ s.switches.length := by
  classical
  have hsub : relevantLenFinset (evalSLR s) l ⊆
      s.switches.toFinset.image fun w => vecPrefix (natToBits n w) l (Nat.le_of_lt hl) := by
    intro p hp; unfold relevantLenFinset at hp; simp only [Finset.mem_filter] at hp
    rcases hp.2 with ⟨rfl, hrel⟩
    rcases lemma6_exists_switch_prefix hs hord hrel with ⟨w, hw, hpref⟩
    exact Finset.mem_image.2 ⟨w, List.mem_toFinset.2 hw, hpref⟩
  exact Nat.le_trans (Finset.card_le_card hsub)
    (Nat.le_trans Finset.card_image_le (List.toFinset_card_le s.switches))

/-- **`Lemma 9` (Čepek–Chromý 2020, including empty prefix `[]`):** A `k`-switch function has at
most `k` maximal relevant vectors across all lengths `0 ≤ l < n`. -/
theorem lemma9_card_maxRelevant_le {n : Nat} {s : SwitchListRep n} (hs : s.Valid)
    (hord : s.order = Equiv.refl (Fin n)) :
    (maxRelevantFinset (evalSLR s)).card ≤ s.switches.length := by
  classical
  have hchoose : ∀ p : List Bool, p ∈ maxRelevantFinset (evalSLR s) →
      ∃ w ∈ s.switches.toFinset, ∃ h : p.length < n,
        vecPrefix (natToBits n w) p.length (Nat.le_of_lt h) = p := fun p hp => by
    have hmax := mem_maxRelevantFinset.1 hp
    rcases lemma6_exists_switch_prefix hs hord hmax.1 with ⟨w, hw, hpref⟩
    exact ⟨w, List.mem_toFinset.2 hw, hmax.1.1, hpref⟩
  choose g hg_mem hg_lt hg_pref using hchoose
  have hno_lt : ∀ {a b : List Bool}, IsMaxRelevant (evalSLR s) a → IsRelevant (evalSLR s) b →
      ∀ (ha : a.length < n) (hb : b.length < n) (w : Nat),
        vecPrefix (natToBits n w) a.length (Nat.le_of_lt ha) = a →
        vecPrefix (natToBits n w) b.length (Nat.le_of_lt hb) = b →
        a.length < b.length → False := by
    intro a b hma hrb ha hb w hwa hwb hlt
    have htake : b.take (a.length + 1) = a ++ [b[a.length]'hlt] := by
      apply List.ext_getElem
      · simp [List.length_take_of_le (Nat.succ_le_of_lt hlt)]
      · intro j hj1 _
        have hj : j < a.length + 1 := by simpa [List.length_take_of_le (Nat.succ_le_of_lt hlt)] using hj1
        rw [List.getElem_take]
        by_cases hja : j < a.length
        · rw [List.getElem_append_left hja]
          exact (getElem_of_vecPrefix_eq hwb j (by omega)).symm.trans (getElem_of_vecPrefix_eq hwa j hja)
        · have hjeq : j = a.length := by omega
          subst hjeq; simp
    have hrel := isRelevant_take hrb (Nat.succ_le_of_lt hlt)
    rw [htake] at hrel
    cases hbval : b[a.length]'hlt
    · rw [hbval] at hrel; exact hma.2.1 hrel
    · rw [hbval] at hrel; exact hma.2.2 hrel
  have hinj : ∀ p₁ (h₁ : p₁ ∈ maxRelevantFinset (evalSLR s))
      p₂ (h₂ : p₂ ∈ maxRelevantFinset (evalSLR s)), g p₁ h₁ = g p₂ h₂ → p₁ = p₂ := by
    intro p₁ h₁ p₂ h₂ heq
    have hm1 := mem_maxRelevantFinset.1 h₁; have hm2 := mem_maxRelevantFinset.1 h₂
    have hp1 := hg_pref p₁ h₁; have hp2 := hg_pref p₂ h₂; rw [heq] at hp1
    by_cases hlen : p₁.length = p₂.length
    · apply List.ext_getElem hlen; intro j hj1 hj2
      exact (getElem_of_vecPrefix_eq hp1 j hj1).symm.trans (getElem_of_vecPrefix_eq hp2 j hj2)
    · rcases Nat.lt_or_gt_of_ne hlen with hlt | hgt
      · exact False.elim (hno_lt hm1 hm2.1 (hg_lt p₁ h₁) (hg_lt p₂ h₂) (g p₂ h₂) hp1 hp2 hlt)
      · exact False.elim (hno_lt hm2 hm1.1 (hg_lt p₂ h₂) (hg_lt p₁ h₁) (g p₂ h₂) hp2 hp1 hgt)
  have hcard := Finset.card_le_card_of_injOn (s := maxRelevantFinset (evalSLR s))
    (t := s.switches.toFinset)
    (fun p => if h : p ∈ maxRelevantFinset (evalSLR s) then g p h else 0)
    (fun p hp => by
      have hp' : p ∈ maxRelevantFinset (evalSLR s) := hp
      simp only [hp', ↓reduceDIte]; exact Finset.mem_coe.2 (hg_mem p hp'))
    (fun p₁ h₁ p₂ h₂ heq => by
      have h1' : p₁ ∈ maxRelevantFinset (evalSLR s) := h₁
      have h2' : p₂ ∈ maxRelevantFinset (evalSLR s) := h₂
      dsimp only at heq; simp only [h1', h2', ↓reduceDIte] at heq
      exact hinj p₁ h1' p₂ h2' heq)
  exact Nat.le_trans hcard (List.toFinset_card_le s.switches)

/-! ## Section 2: Repaired `Lemma 10`, Published Counterexamples, & `Corollary 11` -/

/-- Fixes coordinates in `I : Finset (Fin n)` to `α` while leaving coordinates outside `I` at `x`. -/
def patchOn {n : Nat} (I : Finset (Fin n)) (α x : Fin n → Bool) (v : Fin n) : Bool :=
  if v ∈ I then α v else x v

/-- Set of distinct Boolean subfunctions obtained from `f` by fixing all variables in `I`. -/
noncomputable def subfunctionsOn {n : Nat} (f : (Fin n → Bool) → Bool) (I : Finset (Fin n)) :
    Finset ((Fin n → Bool) → Bool) := by
  classical
  exact Finset.univ.image fun α => fun x => f (patchOn I α x)

private theorem card_subfunctionsOn_singleton_two {n : Nat} (f : (Fin n → Bool) → Bool)
    (v : Fin n) {x₀ : Fin n → Bool}
    (hne : f (patchOn {v} (fun _ => false) x₀) ≠ f (patchOn {v} (fun _ => true) x₀)) :
    (subfunctionsOn f {v}).card = 2 := by
  classical
  have heq : subfunctionsOn f {v} =
      {fun x => f (patchOn {v} (fun _ => false) x), fun x => f (patchOn {v} (fun _ => true) x)} := by
    ext g; simp only [subfunctionsOn, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨α, rfl⟩; cases h : α v
      · left; funext x; congr 1; funext w
        simp only [patchOn, Finset.mem_singleton]; by_cases hw : w = v <;> simp [hw, h]
      · right; funext x; congr 1; funext w
        simp only [patchOn, Finset.mem_singleton]; by_cases hw : w = v <;> simp [hw, h]
    · rintro (rfl | rfl)
      · exact ⟨fun _ => false, rfl⟩
      · exact ⟨fun _ => true, rfl⟩
  rw [heq, Finset.card_pair]; intro h; exact hne (congrFun h x₀)

/-- Exact counterexample 1 refuting published `Lemma 10` without empty prefix: `n = 2`,
`f(x_0, x_1) = x_0`, `I = {0}` has `0` non-empty maximal relevant vectors, yet `2` subfunctions. -/
theorem refute_published_lemma10_empty_prefix :
    let f : (Fin 2 → Bool) → Bool := fun x => x 0
    (∀ p : List Bool, 1 ≤ p.length → ¬ IsMaxRelevant f p) ∧
    (subfunctionsOn f ({0} : Finset (Fin 2))).card = 2 :=
  ⟨fun _ hlen hmax => by
      rcases hmax.1 with ⟨_, _, _, hx, hy, hne⟩
      exact hne ((getElem_of_vecPrefix_eq hx 0 (by omega)).trans
        (getElem_of_vecPrefix_eq hy 0 (by omega)).symm),
    card_subfunctionsOn_singleton_two (fun x : Fin 2 → Bool => x 0) 0
      (x₀ := fun _ => false) (by decide)⟩

/-- Exact counterexample 2 refuting published `1`-indexed `≥ m` in `Lemma 10`: `n = 3`,
`f(x_0, x_1, x_2) = x_0 && x_1`, `I = {1}` has `0` maximal relevant vectors of length `≥ 2`, yet
`2` subfunctions (`1 · 0 + 1 = 1 < 2`). -/
theorem refute_published_lemma10_off_by_one :
    let f : (Fin 3 → Bool) → Bool := fun x => x 0 && x 1
    (∀ p : List Bool, 2 ≤ p.length → ¬ IsMaxRelevant f p) ∧
    (subfunctionsOn f ({1} : Finset (Fin 3))).card = 2 :=
  ⟨fun _ hlen hmax => by
      rcases hmax.1 with ⟨_, x, y, hx, hy, hne⟩
      have h0 : x 0 = y 0 := (getElem_of_vecPrefix_eq hx 0 (by omega)).trans
        (getElem_of_vecPrefix_eq hy 0 (by omega)).symm
      have h1 : x 1 = y 1 := (getElem_of_vecPrefix_eq hx 1 (by omega)).trans
        (getElem_of_vecPrefix_eq hy 1 (by omega)).symm
      exact hne (by change (x 0 && x 1) = (y 0 && y 1); rw [h0, h1]),
    card_subfunctionsOn_singleton_two (fun x : Fin 3 → Bool => x 0 && x 1) 1
      (x₀ := fun _ => true) (by decide)⟩

private theorem eraseIdx_insertIdx_cancel {α : Type} :
    ∀ (i : Nat) (l : List α) (x : α), i ≤ l.length → (l.insertIdx i x).eraseIdx i = l
  | 0, _, _, _ => rfl
  | _ + 1, [], _, hi => by simp at hi
  | i + 1, a :: rest, x, hi => by
    simp only [List.insertIdx_succ_cons, List.eraseIdx_cons_succ]
    exact congrArg (a :: ·) (eraseIdx_insertIdx_cancel i rest x (by simp at hi; omega))

private theorem vecPrefix_insertBit {n : Nat} (m₀ : Fin (n + 1)) (b : Bool) (y : Fin n → Bool)
    (l : Nat) (hl : l ≤ n) (hm : m₀.val ≤ l) :
    vecPrefix (insertBit m₀ b y) (l + 1) (Nat.succ_le_succ hl) =
      (vecPrefix y l hl).insertIdx m₀.val b := by
  have hlen : ((vecPrefix y l hl).insertIdx m₀.val b).length = l + 1 := by
    rw [List.length_insertIdx]; simp [hm]
  apply List.ext_getElem (by simp [hlen])
  intro j hj1 _; have hj : j < l + 1 := by simpa using hj1
  rw [vecPrefix_getElem _ _ _ j hj]; unfold insertBit
  by_cases h1 : j < m₀.val
  · simp only [h1, ↓reduceDIte]
    rw [List.getElem_insertIdx_of_lt h1, vecPrefix_getElem _ _ _ j (by omega)]
  · simp only [h1, ↓reduceDIte]
    by_cases h2 : j = m₀.val
    · subst h2; simp only [↓reduceDIte]
      rw [List.getElem_insertIdx_self]
    · simp only [h2, ↓reduceDIte]
      rw [List.getElem_insertIdx_of_gt (by omega), vecPrefix_getElem _ _ _ (j - 1) (by omega)]

/-- **Repaired `Lemma 10` (Čepek–Chromý 2020, `0`-indexed `length ≥ m₀` + empty prefix + exact
`V = V_= ⊔ V_0 ⊔ V_1` partition conservation law):** For any nonempty `I ⊆ Fin n` with minimum
index `m₀ = I.min' hI`, letting `V` be the set of maximal relevant vectors of `f` of length
`≥ m₀.val`, there are at most `I.card * V.card + 1` distinct subfunctions obtained by fixing `I`. -/
theorem lemma10_repaired : ∀ (k : Nat) {n : Nat} (f : (Fin n → Bool) → Bool) (I : Finset (Fin n))
    (hI : I.Nonempty), I.card = k →
    (subfunctionsOn f I).card ≤
      I.card * ((maxRelevantFinset f).filter fun p => (I.min' hI).val ≤ p.length).card + 1
  | 0, _, _, I, hI, hk => by have := Finset.Nonempty.card_pos hI; omega
  | k + 1, n, f, I, hI, hk => by
    classical
    set m₀ := I.min' hI
    set V := (maxRelevantFinset f).filter fun p => m₀.val ≤ p.length
    by_cases hV0 : V.card = 0
    · have hconst : ∀ α β x : Fin n → Bool, f (patchOn I α x) = f (patchOn I β x) := by
        intro α β x; by_contra hne
        have hpref : vecPrefix (patchOn I α x) m₀.val (Nat.le_of_lt m₀.isLt) =
            vecPrefix (patchOn I β x) m₀.val (Nat.le_of_lt m₀.isLt) := by
          rw [vecPrefix_eq_iff]; intro j hj
          have hnot : (⟨j, Nat.lt_of_lt_of_le hj (Nat.le_of_lt m₀.isLt)⟩ : Fin n) ∉ I :=
            fun hmem => Nat.not_le.2 hj (Finset.min'_le I _ hmem)
          simp [patchOn, hnot]
        have hrel : IsRelevant f (vecPrefix (patchOn I α x) m₀.val (Nat.le_of_lt m₀.isLt)) :=
          ⟨by simp [m₀.isLt], patchOn I α x, patchOn I β x, by simp, by simp [hpref], hne⟩
        rcases exists_maxRelevant_extension n _ (Nat.sub_le _ _) hrel with ⟨q, hqlen, _, hqmax⟩
        simp only [vecPrefix_length] at hqlen
        have hpos : 0 < V.card := Finset.card_pos.2 ⟨q, Finset.mem_filter.2 ⟨mem_maxRelevantFinset.2 hqmax, hqlen⟩⟩
        omega
      have hsub_s : subfunctionsOn f I ⊆ {fun x => f (patchOn I (fun _ => false) x)} := by
        intro g hg; simp only [subfunctionsOn, Finset.mem_image, Finset.mem_univ, true_and] at hg
        rcases hg with ⟨α, rfl⟩; rw [Finset.mem_singleton]; funext x; exact hconst α (fun _ => false) x
      have := Nat.le_trans (Finset.card_le_card hsub_s) (by simp : ({_} : Finset _).card ≤ 1); omega
    · have hVpos : 1 ≤ V.card := Nat.pos_of_ne_zero hV0
      cases k with
      | zero =>
        have hI1 : I = {m₀} := Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.min'_mem I hI, fun v hv => by
          by_contra hne
          have hsub : ({m₀, v} : Finset (Fin n)) ⊆ I := by
            intro u hu; simp at hu; rcases hu with rfl | rfl
            · exact Finset.min'_mem I hI
            · exact hv
          have := Finset.card_le_card hsub; rw [Finset.card_pair (Ne.symm hne)] at this; omega⟩
        have hsub_s : subfunctionsOn f I ⊆
            {fun x => f (patchOn I (fun _ => false) x), fun x => f (patchOn I (fun _ => true) x)} := by
          intro g hg; simp only [subfunctionsOn, Finset.mem_image, Finset.mem_univ, true_and] at hg
          rcases hg with ⟨α, rfl⟩; rw [Finset.mem_insert, Finset.mem_singleton]
          cases hα : α m₀
          · left; funext x; congr 1; funext v; simp only [patchOn, hI1, Finset.mem_singleton]
            by_cases hv : v = m₀ <;> simp [hv, hα]
          · right; funext x; congr 1; funext v; simp only [patchOn, hI1, Finset.mem_singleton]
            by_cases hv : v = m₀ <;> simp [hv, hα]
        have := Nat.le_trans (Finset.card_le_card hsub_s) Finset.card_le_two
        rw [hk]; nlinarith
      | succ k' =>
        cases n with
        | zero => exact Fin.elim0 m₀
        | succ n' =>
          let Veq := V.filter fun p => p.length = m₀.val
          let V0 := V.filter fun p => m₀.val < p.length ∧ p[m₀.val]? = some false
          let V1 := V.filter fun p => m₀.val < p.length ∧ p[m₀.val]? = some true
          have hdisj_01 : Disjoint V0 V1 := Finset.disjoint_left.2 fun p h0 h1 => by
            simp only [V0, V1, Finset.mem_filter] at h0 h1; rw [h0.2.2] at h1; cases h1.2.2
          have hdisj_eq : Disjoint Veq (V0 ∪ V1) := Finset.disjoint_left.2 fun p heq h01 => by
            simp only [Veq, V0, V1, Finset.mem_union, Finset.mem_filter] at heq h01
            rcases h01 with h0 | h1 <;> omega
          have hpart : Veq ∪ (V0 ∪ V1) = V := by
            ext p; simp only [Veq, V0, V1, Finset.mem_union, Finset.mem_filter]
            refine ⟨by rintro (h | h | h) <;> exact h.1, fun hp => ?_⟩
            have hge : m₀.val ≤ p.length := (Finset.mem_filter.1 hp).2
            by_cases he : p.length = m₀.val
            · exact Or.inl ⟨hp, he⟩
            · have hgt : m₀.val < p.length := by omega
              cases hb : p[m₀.val]'hgt
              · exact Or.inr (Or.inl ⟨hp, hgt, by rw [List.getElem?_eq_getElem hgt, hb]⟩)
              · exact Or.inr (Or.inr ⟨hp, hgt, by rw [List.getElem?_eq_getElem hgt, hb]⟩)
          have hcard_part : Veq.card + V0.card + V1.card = V.card := by
            have := congrArg Finset.card hpart
            rw [Finset.card_union_of_disjoint hdisj_eq, Finset.card_union_of_disjoint hdisj_01] at this; omega
          let f0 : (Fin n' → Bool) → Bool := fun y => f (insertBit m₀ false y)
          let f1 : (Fin n' → Bool) → Bool := fun y => f (insertBit m₀ true y)
          let I' : Finset (Fin n') := Finset.univ.filter fun j => m₀.succAbove j ∈ I
          have hI'_img : I'.image m₀.succAbove = I.erase m₀ := by
            ext v; simp only [I', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
            exact ⟨fun ⟨j, hj, h⟩ => by rw [← h]; exact ⟨Fin.succAbove_ne m₀ j, hj⟩,
              fun ⟨hne, hv⟩ => by rcases Fin.exists_succAbove_eq hne with ⟨j, rfl⟩; exact ⟨j, hv, rfl⟩⟩
          have hI'_card : I'.card = k' + 1 := by
            have h1 := Finset.card_image_of_injective I' (Fin.succAbove_right_injective (p := m₀))
            rw [hI'_img, Finset.card_erase_of_mem (Finset.min'_mem I hI), hk] at h1; omega
          have hI'_ne : I'.Nonempty := Finset.card_pos.1 (by omega)
          set m'₀ := I'.min' hI'_ne
          have hm0_le : m₀.val ≤ m'₀.val := by
            have hm'mem : m₀.succAbove m'₀ ∈ I := (Finset.mem_filter.1 (Finset.min'_mem I' hI'_ne)).2
            have hlt : m₀ < m₀.succAbove m'₀ :=
              lt_of_le_of_ne (Finset.min'_le I _ hm'mem) (Fin.succAbove_ne m₀ m'₀).symm
            unfold Fin.succAbove at hlt; split at hlt
            · rename_i hc; simp only [Fin.lt_def] at hlt hc; omega
            · rename_i hc; simp only [Fin.lt_def, Fin.val_castSucc] at hc; omega
          have hinj_b : ∀ (b : Bool),
              ((maxRelevantFinset (fun y : Fin n' → Bool => f (insertBit m₀ b y))).filter
                fun q => m'₀.val ≤ q.length).card ≤ (if b then V1.card else V0.card) := fun b => by
            let Wb := (maxRelevantFinset (fun y : Fin n' → Bool => f (insertBit m₀ b y))).filter
              fun q => m'₀.val ≤ q.length
            have hmap_mem : ∀ q ∈ Wb, q.insertIdx m₀.val b ∈ (if b then V1 else V0) := by
              intro q hq; rcases Finset.mem_filter.1 hq with ⟨hqmax', hqlen⟩
              have hqmax := mem_maxRelevantFinset.1 hqmax'
              have hm0_q : m₀.val ≤ q.length := Nat.le_trans hm0_le hqlen
              have hq_ins_len : (q.insertIdx m₀.val b).length = q.length + 1 := by
                rw [List.length_insertIdx]; simp [hm0_q]
              have hrel_ins : IsRelevant f (q.insertIdx m₀.val b) := by
                rcases hqmax.1 with ⟨hqlt, y₁, y₂, hy₁, hy₂, hne⟩
                refine ⟨by omega, insertBit m₀ b y₁, insertBit m₀ b y₂, ?_, ?_, hne⟩
                · simp only [hq_ins_len]; rw [vecPrefix_insertBit m₀ b y₁ q.length (Nat.le_of_lt hqlt) hm0_q, hy₁]
                · simp only [hq_ins_len]; rw [vecPrefix_insertBit m₀ b y₂ q.length (Nat.le_of_lt hqlt) hm0_q, hy₂]
              have hno_ext : ∀ c : Bool, ¬ IsRelevant f ((q.insertIdx m₀.val b) ++ [c]) := by
                intro c ⟨hclt, x₁, x₂, hx₁, hx₂, hne⟩
                have hlen_c : ((q.insertIdx m₀.val b) ++ [c]).length = q.length + 2 := by simp [hq_ins_len]
                have hxb : ∀ x : Fin (n' + 1) → Bool,
                    vecPrefix x ((q.insertIdx m₀.val b) ++ [c]).length (Nat.le_of_lt hclt) =
                      (q.insertIdx m₀.val b) ++ [c] →
                    x m₀ = b ∧ vecPrefix (x ∘ m₀.succAbove) (q ++ [c]).length (by simp; omega) = q ++ [c] := by
                  intro x hx
                  have hxm0 : x m₀ = b := by
                    have h1 := getElem_of_vecPrefix_eq hx m₀.val (by omega)
                    rw [List.getElem_append_left (by omega), List.getElem_insertIdx_self (by omega)] at h1
                    exact h1
                  refine ⟨hxm0, List.ext_getElem (by simp) fun j hj1 _ => ?_⟩
                  have hjl : j < q.length + 1 := by simpa using hj1
                  rw [vecPrefix_getElem _ _ _ j (by simpa using hjl)]; simp only [Function.comp_apply]
                  by_cases hjlt : j < m₀.val
                  · have hs : m₀.succAbove ⟨j, by omega⟩ = ⟨j, by omega⟩ := by
                      apply Fin.ext; unfold Fin.succAbove
                      have hc : (⟨j, by omega⟩ : Fin n').castSucc < m₀ := by simp [Fin.lt_def, hjlt]
                      simp only [hc, ↓reduceIte]; rfl
                    rw [hs]; have h1 := getElem_of_vecPrefix_eq hx j (by omega)
                    rw [List.getElem_append_left (by omega), List.getElem_insertIdx_of_lt (by omega)] at h1
                    rw [h1, List.getElem_append_left (by omega)]
                  · have hs : m₀.succAbove ⟨j, by omega⟩ = ⟨j + 1, by omega⟩ := by
                      apply Fin.ext; unfold Fin.succAbove
                      have hc : ¬ (⟨j, by omega⟩ : Fin n').castSucc < m₀ := by simp [Fin.lt_def]; omega
                      simp only [hc, ↓reduceIte, Fin.val_succ]
                    rw [hs]; have h1 := getElem_of_vecPrefix_eq hx (j + 1) (by omega)
                    by_cases hjeq : j < q.length
                    · rw [List.getElem_append_left (by omega),
                          List.getElem_insertIdx_of_gt (show m₀.val < j + 1 by omega)] at h1
                      simp only [Nat.add_sub_cancel] at h1; rw [h1, List.getElem_append_left hjeq]
                    · have hjq : j = q.length := by omega
                      subst hjq; rw [List.getElem_append_right (by omega)] at h1
                      simp only [hq_ins_len, Nat.sub_self, List.getElem_singleton] at h1
                      rw [h1, List.getElem_append_right (Nat.le_refl _)]; simp
                rcases hxb x₁ hx₁ with ⟨hx1m, hx1p⟩; rcases hxb x₂ hx₂ with ⟨hx2m, hx2p⟩
                have hrel_c : IsRelevant (fun y : Fin n' → Bool => f (insertBit m₀ b y)) (q ++ [c]) :=
                  ⟨by simp; omega, x₁ ∘ m₀.succAbove, x₂ ∘ m₀.succAbove, hx1p, hx2p, by
                    dsimp only
                    have h1 : insertBit m₀ b (x₁ ∘ m₀.succAbove) = x₁ := by
                      rw [← hx1m, insertBit_self_comp_succAbove]
                    have h2 : insertBit m₀ b (x₂ ∘ m₀.succAbove) = x₂ := by
                      rw [← hx2m, insertBit_self_comp_succAbove]
                    rw [h1, h2]; exact hne⟩
                cases c
                · exact hqmax.2.1 hrel_c
                · exact hqmax.2.2 hrel_c
              have hinV : q.insertIdx m₀.val b ∈ V :=
                Finset.mem_filter.2 ⟨mem_maxRelevantFinset.2 ⟨hrel_ins, hno_ext false, hno_ext true⟩, by omega⟩
              have hget_b : (q.insertIdx m₀.val b)[m₀.val]? = some b := by
                rw [List.getElem?_eq_getElem (by omega), List.getElem_insertIdx_self (by omega)]
              cases b <;> exact Finset.mem_filter.2 ⟨hinV, by omega, hget_b⟩
            have hinj_ins : Set.InjOn (fun q : List Bool => q.insertIdx m₀.val b) Wb := fun q₁ hq₁ q₂ hq₂ heq => by
              have h1 := Nat.le_trans hm0_le (Finset.mem_filter.1 hq₁).2
              have h2 := Nat.le_trans hm0_le (Finset.mem_filter.1 hq₂).2
              have her := congrArg (fun L : List Bool => L.eraseIdx m₀.val) heq
              rwa [eraseIdx_insertIdx_cancel m₀.val q₁ b h1, eraseIdx_insertIdx_cancel m₀.val q₂ b h2] at her
            have hc := Finset.card_le_card_of_injOn (s := Wb) (t := if b then V1 else V0)
              (fun q => q.insertIdx m₀.val b) hmap_mem hinj_ins
            cases b <;> simpa using hc
          have ih0 := lemma10_repaired (k' + 1) f0 I' hI'_ne hI'_card
          have ih1 := lemma10_repaired (k' + 1) f1 I' hI'_ne hI'_card
          have hl0 := hinj_b false; simp only [Bool.false_eq_true, ↓reduceIte] at hl0
          have hl1 := hinj_b true; simp only [↓reduceIte] at hl1
          let lift : ((Fin n' → Bool) → Bool) → ((Fin (n' + 1) → Bool) → Bool) := fun h x => h (x ∘ m₀.succAbove)
          have hsub_u : subfunctionsOn f I ⊆
              (subfunctionsOn f0 I').image lift ∪ (subfunctionsOn f1 I').image lift := by
            intro g hg; simp only [subfunctionsOn, Finset.mem_image, Finset.mem_univ, true_and] at hg
            rcases hg with ⟨α, rfl⟩
            have hpatch_eq : ∀ x : Fin (n' + 1) → Bool,
                patchOn I α x = insertBit m₀ (α m₀) (patchOn I' (α ∘ m₀.succAbove) (x ∘ m₀.succAbove)) := fun x => by
              conv_lhs => rw [← insertBit_self_comp_succAbove m₀ (patchOn I α x)]
              rw [show patchOn I α x m₀ = α m₀ by
                unfold patchOn; simp [m₀, Finset.min'_mem I hI]]
              congr 1; funext j
              simp only [Function.comp_apply, patchOn, I', Finset.mem_filter, Finset.mem_univ, true_and]
            rw [Finset.mem_union]
            cases hα : α m₀
            · left; exact Finset.mem_image.2 ⟨fun y => f0 (patchOn I' (α ∘ m₀.succAbove) y),
                Finset.mem_image.2 ⟨α ∘ m₀.succAbove, Finset.mem_univ _, rfl⟩,
                funext fun x => by simp only [lift, f0]; rw [hpatch_eq x, hα]⟩
            · right; exact Finset.mem_image.2 ⟨fun y => f1 (patchOn I' (α ∘ m₀.succAbove) y),
                Finset.mem_image.2 ⟨α ∘ m₀.succAbove, Finset.mem_univ _, rfl⟩,
                funext fun x => by simp only [lift, f1]; rw [hpatch_eq x, hα]⟩
          have hcard_u : (subfunctionsOn f I).card ≤ (subfunctionsOn f0 I').card + (subfunctionsOn f1 I').card :=
            Nat.le_trans (Finset.card_le_card hsub_u)
              (Nat.le_trans (Finset.card_union_le _ _) (Nat.add_le_add Finset.card_image_le Finset.card_image_le))
          rw [hI'_card] at ih0 ih1; rw [hk]
          have hmul0 := Nat.mul_le_mul_left (k' + 1) hl0
          have hmul1 := Nat.mul_le_mul_left (k' + 1) hl1
          nlinarith

/-- **`Corollary 11` (Čepek–Chromý 2020):** For any valid `k`-switch SLR `s` (under ANY variable
ordering `s.order`) and any subset of variables `I ⊆ Fin n`, at most `I.card * k + 1` distinct
subfunctions arise by fixing variables in `I`. -/
theorem corollary11_switch_subfunctions_le {n : Nat} {s : SwitchListRep n} (hs : s.Valid)
    (I : Finset (Fin n)) :
    (subfunctionsOn (evalSLR s) I).card ≤ I.card * s.switches.length + 1 := by
  classical
  by_cases hI : I.Nonempty
  · let sId : SwitchListRep n := ⟨Equiv.refl (Fin n), s.f0, s.switches⟩
    let J : Finset (Fin n) := I.map s.order.symm.toEmbedding
    have hJ : J.Nonempty := by
      rcases hI with ⟨a, ha⟩; exact ⟨s.order.symm a, Finset.mem_map.2 ⟨a, ha, rfl⟩⟩
    have hJcard : J.card = I.card := Finset.card_map _
    have hlem10 := lemma10_repaired J.card (evalSLR sId) J hJ rfl
    have hfilt : ((maxRelevantFinset (evalSLR sId)).filter fun p => (J.min' hJ).val ≤ p.length).card ≤
        s.switches.length :=
      Nat.le_trans (Finset.card_le_card (Finset.filter_subset _ _))
        (lemma9_card_maxRelevant_le (s := sId) hs rfl)
    let pull : ((Fin n → Bool) → Bool) → ((Fin n → Bool) → Bool) := fun g x => g (fun k => x (s.order k))
    have hsub : subfunctionsOn (evalSLR s) I ⊆ (subfunctionsOn (evalSLR sId) J).image pull := by
      intro h hh; simp only [subfunctionsOn, Finset.mem_image, Finset.mem_univ, true_and] at hh ⊢
      rcases hh with ⟨α, rfl⟩
      refine ⟨fun y => evalSLR sId (patchOn J (fun k => α (s.order k)) y), ⟨fun k => α (s.order k), rfl⟩, ?_⟩
      funext x; simp only [pull, evalSLR, sId, vecToNat, Equiv.refl_apply]
      congr 1; congr 1; funext k
      simp only [patchOn, J, Finset.mem_map, Equiv.coe_toEmbedding]
      have hmem : (∃ a ∈ I, s.order.symm a = k) ↔ s.order k ∈ I := by
        refine ⟨fun ⟨a, ha, h⟩ => ?_, fun hk => ⟨s.order k, hk, by simp⟩⟩
        have hEq : a = s.order k := by rw [← h]; simp
        rwa [← hEq]
      by_cases hk : s.order k ∈ I
      · simp [hk, hmem.2 hk]
      · simp [hk, show ¬ ∃ a ∈ I, s.order.symm a = k from fun h => hk (hmem.1 h)]
    have hcard_eq := Nat.le_trans (Finset.card_le_card hsub) Finset.card_image_le
    have hmul := Nat.mul_le_mul_left J.card hfilt; rw [hJcard] at hlem10 hmul; omega
  · have hI0 : I = ∅ := Finset.not_nonempty_iff_eq_empty.1 hI; subst hI0
    have hsub : subfunctionsOn (evalSLR s) ∅ ⊆ {evalSLR s} := fun g hg => by
      simp only [subfunctionsOn, Finset.mem_image, Finset.mem_univ, true_and] at hg
      rcases hg with ⟨_, rfl⟩; rw [Finset.mem_singleton]
      exact funext fun x => congrArg (evalSLR s) (funext fun v => by simp [patchOn])
    exact Nat.le_trans (Finset.card_le_card hsub) (by simp)

/-- Bridges `Bryant86CanonicityAndApplyCore.allCofactors` to `subfunctionsOn` on `leftVars`. -/
theorem card_allCofactors_le_subfunctionsOn {n : Nat} (π : Equiv.Perm (Fin n))
    (f : (Fin n → Bool) → Bool) (k : Fin n) :
    (allCofactors π f k.val).card ≤ (subfunctionsOn f (leftVars π k.val)).card := by
  classical
  apply Finset.card_le_card; intro g hg
  simp only [allCofactors, Finset.mem_image, Finset.mem_univ, true_and] at hg
  rcases hg with ⟨α, rfl⟩
  simp only [subfunctionsOn, Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨fun v => if h : (π.symm v).val < k.val then α ⟨(π.symm v).val, h⟩ else false, ?_⟩
  funext x; unfold cofactor; congr 1; funext v
  simp only [patchPrefix, patchOn, leftVars, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases h : (π.symm v).val < k.val <;> simp [h]

/-- At level `k` under ANY ordering `π`, a `k_sw`-switch SLR has `≤ k.val * k_sw + 1` essential
cofactors. -/
theorem card_essentialCofactors_slr_le {n : Nat} {s : SwitchListRep n} (hs : s.Valid)
    (π : Equiv.Perm (Fin n)) (k : Fin n) :
    (essentialCofactors π (evalSLR s) k).card ≤ k.val * s.switches.length + 1 := by
  classical
  have h1 : (essentialCofactors π (evalSLR s) k).card ≤ (allCofactors π (evalSLR s) k.val).card :=
    Finset.card_filter_le _ _
  have h2 := card_allCofactors_le_subfunctionsOn π (evalSLR s) k
  have h3 := corollary11_switch_subfunctions_le hs (leftVars π k.val)
  rw [card_leftVars π (Nat.le_of_lt k.isLt)] at h3; omega

/-! ## Section 3: Canonical ROBDD Construction, `Theorem 12`, & `Proposition 13` (`OBDD_< <_s SL`) -/

/-- Builds a full well-ordered decision tree for `f` under ordering `π` with `rem` levels left. -/
def buildTreeRec {n : Nat} (π : Equiv.Perm (Fin n)) (f : (Fin n → Bool) → Bool) :
    (rem : Nat) → (Fin n → Bool) → List (BDDNode n) → List (BDDNode n) × Nat
  | 0, α, table => (table ++ [BDDNode.sink (f α)], table.length)
  | rem + 1, α, table =>
    if h : n - (rem + 1) < n then
      let v := π ⟨n - (rem + 1), h⟩
      let (t₁, lo) := buildTreeRec π f rem (Function.update α v false) table
      let (t₂, hi) := buildTreeRec π f rem (Function.update α v true) t₁
      (t₂ ++ [BDDNode.branch v lo hi], t₂.length)
    else (table ++ [BDDNode.sink (f α)], table.length)

private theorem buildTreeRec_spec {n : Nat} (π : Equiv.Perm (Fin n)) (f : (Fin n → Bool) → Bool) :
    ∀ (rem : Nat) (_hrem : rem ≤ n) (α : Fin n → Bool) (table : List (BDDNode n)),
      WellOrderedNodes π table →
      let res := buildTreeRec π f rem α table
      (∃ ext, res.1 = table ++ ext) ∧ res.2 < res.1.length ∧ WellOrderedNodes π res.1 ∧
      idxRank π res.1 res.2 = n - rem ∧
      (∀ x : Fin n → Bool, (∀ j : Fin n, (π.symm j).val < n - rem → x j = α j) →
        evalNode res.1 res.2 x = f x)
  | 0, _, α, table, hwo => by
    let nd : BDDNode n := BDDNode.sink (f α)
    refine ⟨⟨[nd], rfl⟩, by simp [buildTreeRec, nd], ?_, ?_, fun x hagree => ?_⟩
    · intro u hu v lo hi hnd
      by_cases hu' : u < table.length
      · have hget : (table ++ [nd])[u] = table[u] := List.getElem_append_left hu'
        change (table ++ [nd])[u] = _ at hnd; rw [hget] at hnd
        rcases hwo u hu' v lo hi hnd with ⟨hlo, hhi, hrlo, hrhi⟩
        exact ⟨by simp [buildTreeRec, nd]; omega, by simp [buildTreeRec, nd]; omega,
          by change (π.symm v).val < idxRank π (table ++ [nd]) lo
             rwa [idxRank_append_of_lt π table [nd] hlo],
          by change (π.symm v).val < idxRank π (table ++ [nd]) hi
             rwa [idxRank_append_of_lt π table [nd] hhi]⟩
      · have hueq : u = table.length := by simp [buildTreeRec, nd] at hu; omega
        subst hueq; simp [buildTreeRec, nd] at hnd
    · simp only [buildTreeRec, Nat.sub_zero]
      rw [idxRank_getElem π (table ++ [nd]) table.length (by simp [nd])]
      simp [nd, nodeRank]
    · simp only [buildTreeRec]
      rw [evalNode_sink _ table.length (f α) (by simp)]
      congr 1; funext j; exact (hagree j (by have := (π.symm j).isLt; omega)).symm
  | rem + 1, hrem, α, table, hwo => by
    have hlt : n - (rem + 1) < n := by omega
    set v := π ⟨n - (rem + 1), hlt⟩
    have hvrank : (π.symm v).val = n - (rem + 1) := by simp [v]
    have h1 := buildTreeRec_spec π f rem (by omega) (Function.update α v false) table hwo
    rcases hr1 : buildTreeRec π f rem (Function.update α v false) table with ⟨t₁, lo⟩
    rw [hr1] at h1; dsimp only at h1; rcases h1 with ⟨⟨ext₁, hext₁⟩, hlo_lt, hwo₁, hrank₁, hev₁⟩
    have h2 := buildTreeRec_spec π f rem (by omega) (Function.update α v true) t₁ hwo₁
    rcases hr2 : buildTreeRec π f rem (Function.update α v true) t₁ with ⟨t₂, hi⟩
    rw [hr2] at h2; dsimp only at h2; rcases h2 with ⟨⟨ext₂, hext₂⟩, hhi_lt, hwo₂, hrank₂, hev₂⟩
    have hlo_lt2 : lo < t₂.length := by rw [hext₂, List.length_append]; omega
    have hrank_lo2 : idxRank π t₂ lo = n - rem := by
      rw [hext₂, idxRank_append_of_lt π t₁ ext₂ hlo_lt, hrank₁]
    set resT := t₂ ++ [BDDNode.branch v lo hi]
    have hres_eq : buildTreeRec π f (rem + 1) α table = (resT, t₂.length) := by
      simp [buildTreeRec, hlt, v, hr1, hr2, resT]
    rw [hres_eq]
    have hwo_res : WellOrderedNodes π resT := by
      intro u hu w l r hnd
      by_cases hu' : u < t₂.length
      · have hget : resT[u] = t₂[u] := List.getElem_append_left hu'
        rw [hget] at hnd; rcases hwo₂ u hu' w l r hnd with ⟨hl, hr, hrl, hrr⟩
        exact ⟨by simp [resT]; omega, by simp [resT]; omega,
          by rwa [idxRank_append_of_lt π t₂ _ hl], by rwa [idxRank_append_of_lt π t₂ _ hr]⟩
      · have hueq : u = t₂.length := by simp [resT] at hu; omega
        subst hueq; have hget : resT[t₂.length] = .branch v lo hi := by simp [resT]
        rw [hget] at hnd; injection hnd with hvw hlo_eq hhi_eq; subst hvw; subst hlo_eq; subst hhi_eq
        exact ⟨by simp [resT]; omega, by simp [resT]; omega,
          by rw [idxRank_append_of_lt π t₂ _ hlo_lt2, hrank_lo2, hvrank]; omega,
          by rw [idxRank_append_of_lt π t₂ _ hhi_lt, hrank₂, hvrank]; omega⟩
    refine ⟨⟨ext₁ ++ ext₂ ++ [.branch v lo hi], by simp [resT, hext₂, hext₁, List.append_assoc]⟩,
      by simp [resT], hwo_res,
      by rw [idxRank_getElem π resT t₂.length (by simp [resT])]; simp [resT, nodeRank, hvrank],
      fun x hagree => ?_⟩
    have hget_root : resT[t₂.length]? = some (.branch v lo hi) := by simp [resT]
    rw [evalNode_branch hwo_res hget_root]
    have hstep_agree : ∀ (b : Bool), x v = b →
        ∀ j : Fin n, (π.symm j).val < n - rem → x j = Function.update α v b j := fun b hxv j hj => by
      by_cases hjv : j = v
      · subst hjv; simp [hxv]
      · rw [Function.update_of_ne hjv]; exact hagree j (by
          have hne : (π.symm j).val ≠ n - (rem + 1) := fun h => hjv (by
            have := congrArg π (show π.symm j = ⟨n - (rem + 1), hlt⟩ from Fin.ext h); simpa [v] using this)
          omega)
    cases hxv : x v
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [evalNode_append [BDDNode.branch v lo hi] hwo₂ hlo_lt2 x, hext₂,
          evalNode_append ext₂ hwo₁ hlo_lt x]
      exact hev₁ x (hstep_agree false hxv)
    · simp only [↓reduceIte]
      rw [evalNode_append [BDDNode.branch v lo hi] hwo₂ hhi_lt x]
      exact hev₂ x (hstep_agree true hxv)

/-- Canonical reduced OBDD (`IsReduced π`) computing any `f : (Fin n → Bool) → Bool` under `π`. -/
def buildROBDDFromFn {n : Nat} (π : Equiv.Perm (Fin n)) (f : (Fin n → Bool) → Bool) : OBDD n :=
  let res := buildTreeRec π f n (fun _ => false) []
  reduceOBDD π ⟨res.1, res.2⟩

/-- `buildROBDDFromFn π f` is reduced (`IsReduced π`) and evaluates identically to `f`. -/
theorem buildROBDDFromFn_spec {n : Nat} (π : Equiv.Perm (Fin n)) (f : (Fin n → Bool) → Bool) :
    IsReduced π (buildROBDDFromFn π f) ∧ ∀ x, evalOBDD (buildROBDDFromFn π f) x = f x := by
  have hsp := buildTreeRec_spec π f n (Nat.le_refl n) (fun _ => false) [] (by intro u hu; simp at hu)
  have hwo : WellOrdered π ⟨(buildTreeRec π f n (fun _ => false) []).1,
      (buildTreeRec π f n (fun _ => false) []).2⟩ := ⟨hsp.2.1, hsp.2.2.1⟩
  refine ⟨reduceOBDD_isReduced hwo, fun x => ?_⟩
  unfold buildROBDDFromFn; rw [reduceOBDD_eval hwo x]
  exact hsp.2.2.2.2 x (fun _ hj => by omega)

/-- Any reduced OBDD has at most `2` terminal sink vertices. -/
theorem card_sinkNodes_le_two {n : Nat} {π : Equiv.Perm (Fin n)} {G : OBDD n}
    (hred : IsReduced π G) : (sinkNodes G).card ≤ 2 := by
  classical
  have hcard := Finset.card_le_card_of_injOn (s := sinkNodes G) (t := (Finset.univ : Finset Bool))
    (fun u : Fin G.size => match G.nodes[u.val]? with | some (.sink b) => b | _ => false)
    (fun _ _ => Finset.mem_univ _)
    (fun u₁ hu₁ u₂ hu₂ heq => by
      have hu1 := (Finset.mem_filter.1 hu₁).2; have hu2 := (Finset.mem_filter.1 hu₂).2
      dsimp only at hu1 hu2 heq
      rw [List.getElem?_eq_getElem u₁.isLt] at hu1 heq
      rw [List.getElem?_eq_getElem u₂.isLt] at hu2 heq
      cases h1 : G.nodes[u₁.val]'u₁.isLt with
      | branch _ _ _ => rw [h1] at hu1; simp at hu1
      | sink b₁ =>
        cases h2 : G.nodes[u₂.val]'u₂.isLt with
        | branch _ _ _ => rw [h2] at hu2; simp at hu2
        | sink b₂ =>
          rw [h1, h2] at heq; dsimp only at heq; subst heq
          exact Fin.ext (hred.noDuplicate u₁.val u₂.val u₁.isLt u₂.isLt (h1.trans h2.symm)))
  exact Nat.le_trans hcard (by decide)

/-- **`Theorem 12` (Wegener 2000, Thm 3.2.2) Bridge:** Exact ROBDD level-width and total-size
characterization via `Bryant86CanonicityAndApplyCore`. -/
theorem theorem12_wegener_level_and_size {n : Nat} {π : Equiv.Perm (Fin n)} {G : OBDD n}
    (hred : IsReduced π G) :
    (∀ k : Fin n, (levelNodes π G k).card = (essentialCofactors π (evalOBDD G) k).card) ∧
    G.size = (sinkNodes G).card + ∑ k : Fin n, (essentialCofactors π (evalOBDD G) k).card :=
  ⟨bryant86_level_width_eq_subfunctions hred, robdd_size_eq_sinks_add_sum_essential hred⟩

/-- Quadratic ROBDD size bound for any valid `k`-switch SLR `s` under ANY ordering `π`. -/
theorem slr_robdd_size_bound {n : Nat} {s : SwitchListRep n} (hs : s.Valid)
    (π : Equiv.Perm (Fin n)) :
    let G := buildROBDDFromFn π (evalSLR s)
    IsReduced π G ∧ (∀ x, evalOBDD G x = evalSLR s x) ∧
    G.size ≤ 2 + n * n * s.switches.length + n := by
  classical
  have hsp := buildROBDDFromFn_spec π (evalSLR s)
  set G := buildROBDDFromFn π (evalSLR s)
  have hsz := robdd_size_eq_sinks_add_sum_essential hsp.1
  have hsinks := card_sinkNodes_le_two hsp.1
  rw [show evalOBDD G = evalSLR s from funext hsp.2] at hsz
  have hsum_le : ∀ (S : Finset (Fin n)),
      ∑ k ∈ S, (essentialCofactors π (evalSLR s) k).card ≤ S.card * (n * s.switches.length + 1) := by
    intro S; induction S using Finset.induction with
    | empty => simp
    | insert a t hat ih =>
      rw [Finset.sum_insert hat, Finset.card_insert_of_notMem hat]
      have ha := card_essentialCofactors_slr_le hs π a
      have ha' := Nat.add_le_add_right (Nat.mul_le_mul_right s.switches.length (Nat.le_of_lt a.isLt)) 1
      nlinarith
  have hall := hsum_le Finset.univ
  rw [Finset.card_univ, Fintype.card_fin] at hall
  exact ⟨hsp.1, hsp.2, by nlinarith⟩

/-- `OBDD_< ≤_s SL` for EVERY fixed ordering family `ord` (first half of `Proposition 13`). -/
theorem obddFixedOrder_le_sl (ord : ∀ n : Nat, Equiv.Perm (Fin n)) :
    AtLeastAsSuccinct (obddFixedOrderLang ord) slLang := ⟨4, 2, fun n s hs => by
  dsimp only [obddFixedOrderLang, slLang] at s hs ⊢
  have hsp := slr_robdd_size_bound hs (ord n)
  exact ⟨buildROBDDFromFn (ord n) (evalSLR s), hsp.1.wellOrdered, hsp.2.1, by
    have : s.size = (1 + s.switches.length) * (n + 1) := rfl; nlinarith [hsp.2.2]⟩⟩

/-- The `n`-variable parity function `x_0 ⊕ x_1 ⊕ ... ⊕ x_{n-1}`. -/
def parityFn (n : Nat) (x : Fin n → Bool) : Bool :=
  (List.finRange n).foldl (fun acc i => xor acc (x i)) false

private theorem foldl_xor_init {n : Nat} (l : List (Fin n)) (b : Bool) (x : Fin n → Bool) :
    l.foldl (fun acc i => xor acc (x i)) b = xor b (l.foldl (fun acc i => xor acc (x i)) false) := by
  induction l generalizing b with
  | nil => simp
  | cons a rest ih => simp only [List.foldl_cons, Bool.false_xor]; rw [ih, ih (x a), Bool.xor_assoc]

/-- Flipping a single coordinate `v` negates `parityFn n`. -/
theorem parityFn_update_not {n : Nat} (x : Fin n → Bool) (v : Fin n) :
    parityFn n (Function.update x v (!x v)) = !parityFn n x := by
  have aux : ∀ (l : List (Fin n)), l.Nodup →
      l.foldl (fun acc i => xor acc (Function.update x v (!x v) i)) false =
        xor (decide (v ∈ l)) (l.foldl (fun acc i => xor acc (x i)) false) := by
    intro l; induction l with
    | nil => intro _; simp
    | cons a rest ih =>
      intro hnd; rcases List.nodup_cons.1 hnd with ⟨hanot, hnd_rest⟩
      simp only [List.foldl_cons, Bool.false_xor, List.mem_cons]
      rw [foldl_xor_init rest (Function.update x v (!x v) a) (Function.update x v (!x v)),
          foldl_xor_init rest (x a) x, ih hnd_rest]
      by_cases hav : v = a
      · subst hav; simp only [Function.update_self, hanot, decide_false, true_or, decide_true,
          Bool.false_xor]
        set R := rest.foldl (fun acc i => xor acc (x i)) false
        cases x v <;> cases R <;> rfl
      · simp only [Function.update_of_ne (Ne.symm hav), hav, false_or]
        set R := rest.foldl (fun acc i => xor acc (x i)) false
        cases x a <;> cases decide (v ∈ rest) <;> cases R <;> rfl
  simpa [parityFn, List.mem_finRange] using aux (List.finRange n) (List.nodup_finRange n)

private theorem foldl_xor_split {n : Nat} (π : Equiv.Perm (Fin n)) (k : Fin n)
    (αFull x : Fin n → Bool) (l : List (Fin n)) :
    l.foldl (fun acc i => xor acc (patchPrefix π k.val (fun j => αFull (π ⟨j.val, by omega⟩)) x i)) false =
      xor ((l.filter fun i => decide ((π.symm i).val < k.val)).foldl (fun acc i => xor acc (αFull i)) false)
          ((l.filter fun i => decide (k.val ≤ (π.symm i).val)).foldl (fun acc i => xor acc (x i)) false) := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons, List.filter_cons, Bool.false_xor]
    rw [foldl_xor_init rest _ _, ih]
    by_cases ha : (π.symm a).val < k.val
    · have hnot : ¬ k.val ≤ (π.symm a).val := by omega
      simp only [ha, hnot, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
        List.foldl_cons, Bool.false_xor]
      rw [foldl_xor_init (rest.filter fun i => decide ((π.symm i).val < k.val)) (αFull a) αFull,
          show patchPrefix π k.val (fun j => αFull (π ⟨j.val, by omega⟩)) x a = αFull a by
            simp [patchPrefix, ha], Bool.xor_assoc]
    · have hge : k.val ≤ (π.symm a).val := by omega
      simp only [ha, hge, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
        List.foldl_cons, Bool.false_xor]
      rw [foldl_xor_init (rest.filter fun i => decide (k.val ≤ (π.symm i).val)) (x a) x,
          show patchPrefix π k.val (fun j => αFull (π ⟨j.val, by omega⟩)) x a = x a by
            simp [patchPrefix, ha]]
      set A := (rest.filter fun i => decide ((π.symm i).val < k.val)).foldl (fun acc i => xor acc (αFull i)) false
      set B := (rest.filter fun i => decide (k.val ≤ (π.symm i).val)).foldl (fun acc i => xor acc (x i)) false
      cases x a <;> cases A <;> cases B <;> rfl

/-- For every ordering `π`, `parityFn n` has at most `2` cofactors at every level `k`. -/
theorem parityFn_card_allCofactors_le_two (n : Nat) (π : Equiv.Perm (Fin n)) (k : Fin n) :
    (allCofactors π (parityFn n) k.val).card ≤ 2 := by
  classical
  let tailPar : (Fin n → Bool) → Bool := fun x =>
    ((List.finRange n).filter fun i => decide (k.val ≤ (π.symm i).val)).foldl
      (fun acc i => xor acc (x i)) false
  have hsub : allCofactors π (parityFn n) k.val ⊆ {tailPar, fun x => !tailPar x} := by
    intro g hg; simp only [allCofactors, Finset.mem_image, Finset.mem_univ, true_and] at hg
    rcases hg with ⟨α, rfl⟩
    let αFull : Fin n → Bool := fun v => if h : (π.symm v).val < k.val then α ⟨(π.symm v).val, h⟩ else false
    have hcof_eq : cofactor π (parityFn n) k.val α =
        cofactor π (parityFn n) k.val (fun j => αFull (π ⟨j.val, by omega⟩)) := by
      funext x; unfold cofactor; congr 1; funext v
      simp only [patchPrefix, αFull]; by_cases h : (π.symm v).val < k.val <;> simp [h]
    rw [hcof_eq, Finset.mem_insert, Finset.mem_singleton]
    cases hb : ((List.finRange n).filter fun i => decide ((π.symm i).val < k.val)).foldl
        (fun acc i => xor acc (αFull i)) false
    · left; funext x; unfold cofactor parityFn; rw [foldl_xor_split π k αFull x, hb, Bool.false_xor]
    · right; funext x; unfold cofactor parityFn; rw [foldl_xor_split π k αFull x, hb, Bool.true_xor]
  exact Nat.le_trans (Finset.card_le_card hsub) Finset.card_le_two

/-- Every valid SLR computing `parityFn (m + 1)` (under ANY variable ordering) has at least `2 ^ m`
switches (every odd index `2 * t + 1` flips only the least significant bit). -/
theorem parityFn_slr_switches_ge (m : Nat) (s : SwitchListRep (m + 1)) (hs : s.Valid)
    (hev : ∀ x, evalSLR s x = parityFn (m + 1) x) : 2 ^ m ≤ s.switches.length := by
  classical
  have hodd_mem : ∀ t ∈ Finset.range (2 ^ m), 2 * t + 1 ∈ s.switches.toFinset := by
    intro t ht; rw [Finset.mem_range] at ht
    rw [List.mem_toFinset, mem_switches_iff_evalAtIdx_ne (f0 := s.f0) hs.1 (by omega)]
    have hlt1 : 2 * t < 2 ^ (m + 1) := by rw [Nat.pow_succ]; omega
    have hlt2 : 2 * t + 1 < 2 ^ (m + 1) := by rw [Nat.pow_succ]; omega
    have hev1 : evalAtIdx s.f0 s.switches (2 * t) = parityFn (m + 1) (natToVec s.order (2 * t)) := by
      have := hev (natToVec s.order (2 * t)); unfold evalSLR at this; rwa [vecToNat_natToVec s.order hlt1] at this
    have hev2 : evalAtIdx s.f0 s.switches (2 * t + 1) = parityFn (m + 1) (natToVec s.order (2 * t + 1)) := by
      have := hev (natToVec s.order (2 * t + 1)); unfold evalSLR at this; rwa [vecToNat_natToVec s.order hlt2] at this
    simp only [Nat.add_sub_cancel]; rw [hev1, hev2]
    set vLast := s.order ⟨m, Nat.lt_succ_self m⟩
    have hupd : natToVec s.order (2 * t + 1) =
        Function.update (natToVec s.order (2 * t)) vLast (!natToVec s.order (2 * t) vLast) := by
      funext w; by_cases hw : w = vLast
      · subst hw
        simp only [Function.update_self, natToVec, natToBits, vLast, Equiv.symm_apply_apply,
          Nat.add_sub_cancel, Nat.sub_self, Nat.pow_zero, Nat.div_one]
        simp [show (2 * t + 1) % 2 = 1 by omega, show (2 * t) % 2 = 0 by omega]
      · rw [Function.update_of_ne hw]; unfold natToVec natToBits
        have hlt_k : (s.order.symm w).val < m := by
          have hne : s.order.symm w ≠ ⟨m, Nat.lt_succ_self m⟩ := fun h => hw (by
            have := congrArg s.order h; simpa [vLast] using this)
          have := (s.order.symm w).isLt; have hval : (s.order.symm w).val ≠ m := fun h => hne (Fin.ext h); omega
        set r := m + 1 - 1 - (s.order.symm w).val
        obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
        have hdiv_eq : (2 * t + 1) / 2 ^ r = (2 * t) / 2 ^ r := by
          rw [hr', Nat.pow_succ, Nat.mul_comm (2 ^ r') 2, ← Nat.div_div_eq_div_mul,
              ← Nat.div_div_eq_div_mul, show (2 * t + 1) / 2 = (2 * t) / 2 by omega]
        rw [hdiv_eq]
    rw [hupd, parityFn_update_not]
    cases parityFn (m + 1) (natToVec s.order (2 * t)) <;> decide
  have hcard := Finset.card_le_card_of_injOn (s := Finset.range (2 ^ m)) (t := s.switches.toFinset)
    (fun t : Nat => 2 * t + 1) hodd_mem (fun _ _ _ _ h => by dsimp only at h; omega)
  rw [Finset.card_range] at hcard; exact Nat.le_trans hcard (List.toFinset_card_le s.switches)

/-- `SL ≰_s OBDD_<` for every fixed ordering family `ord` (via `parityFn`). -/
theorem sl_not_le_obddFixedOrder (ord : ∀ n : Nat, Equiv.Perm (Fin n)) :
    ¬ AtLeastAsSuccinct slLang (obddFixedOrderLang ord) := by
  classical
  rintro ⟨C, d, h⟩
  rcases exists_nat_pow_gt_poly C 3 6 d with ⟨m, hm⟩
  have hsp := buildROBDDFromFn_spec (ord (m + 1)) (parityFn (m + 1))
  set G := buildROBDDFromFn (ord (m + 1)) (parityFn (m + 1))
  have hGsz : G.size ≤ 2 * (m + 1) + 2 := by
    have hsz := robdd_size_eq_sinks_add_sum_essential hsp.1
    have hsinks := card_sinkNodes_le_two hsp.1
    rw [show evalOBDD G = parityFn (m + 1) from funext hsp.2] at hsz
    have hsum : ∀ (S : Finset (Fin (m + 1))),
        ∑ k ∈ S, (essentialCofactors (ord (m + 1)) (parityFn (m + 1)) k).card ≤ 2 * S.card := by
      intro S; induction S using Finset.induction with
      | empty => simp
      | insert a t hat ih =>
        rw [Finset.sum_insert hat, Finset.card_insert_of_notMem hat]
        have ha : (essentialCofactors (ord (m + 1)) (parityFn (m + 1)) a).card ≤ 2 :=
          Nat.le_trans (Finset.card_le_card (Finset.filter_subset _ _))
            (parityFn_card_allCofactors_le_two (m + 1) (ord (m + 1)) a)
        omega
    have hall := hsum Finset.univ; rw [Finset.card_univ, Fintype.card_fin] at hall; omega
  rcases h (m + 1) G hsp.1.wellOrdered with ⟨s, hs, hev, hsz⟩
  dsimp only [slLang, obddFixedOrderLang] at s hs hev hsz
  have hlb := parityFn_slr_switches_ge m s hs (fun x => (hev x).trans (hsp.2 x))
  have hssz : s.switches.length ≤ s.size := by unfold SwitchListRep.size; nlinarith
  have hpoly : C * (G.size + (m + 1) + 1) ^ d ≤ C * (3 * m + 6 + 1) ^ d :=
    Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by omega) d)
  omega

/-- **`Proposition 13` (Čepek–Chromý 2020):** `OBDD_< <_s SL` for EVERY fixed ordering family
`ord`, and consequently free-order `OBDD <_s SL` as well. -/
theorem prop13_obddFixedOrder_and_obdd_lt_sl (ord : ∀ n : Nat, Equiv.Perm (Fin n)) :
    StrictlyMoreSuccinct (obddFixedOrderLang ord) slLang ∧ StrictlyMoreSuccinct obddLang slLang := by
  have hfixed : StrictlyMoreSuccinct (obddFixedOrderLang ord) slLang :=
    ⟨obddFixedOrder_le_sl ord, sl_not_le_obddFixedOrder ord⟩
  exact ⟨hfixed, atLeastAsSuccinct_trans (obdd_le_obddFixedOrder ord) hfixed.1,
    fun h => hfixed.2 (atLeastAsSuccinct_trans h (obdd_le_obddFixedOrder ord))⟩

/-- Family of fixed variable orderings equal to Bryant's `separatedOrder k` on even `n = 2 * k`. -/
def separatedOrderFamily : ∀ n : Nat, Equiv.Perm (Fin n)
  | n => if h : n % 2 = 0 then
      (Equiv.cast (congrArg Fin (by omega : n = 2 * (n / 2)))).trans
        ((separatedOrder (n / 2)).trans (Equiv.cast (congrArg Fin (by omega : 2 * (n / 2) = n))))
    else Equiv.refl (Fin n)

/-- Free-order `DM02.obddLang` is strictly more succinct than fixed-order `obddFixedOrderLang`
(witnessed by `Bryant86OrderingSeparationTheorem.innerProd` under `separatedOrderFamily`). -/
theorem obdd_strictly_more_succinct_obddFixedOrder :
    StrictlyMoreSuccinct obddLang (obddFixedOrderLang separatedOrderFamily) := by
  refine ⟨obdd_le_obddFixedOrder separatedOrderFamily, ?_⟩
  rintro ⟨C, d, h⟩
  rcases exists_nat_pow_gt_poly C 4 3 d with ⟨k, hk⟩
  rcases h (2 * k) ⟨interleavedOrder k, goodInnerProdROBDD k⟩ (goodInnerProdROBDD_isReduced k).wellOrdered
    with ⟨G, hGwo, hGev, hGsz⟩
  dsimp only [obddLang, obddFixedOrderLang] at G hGwo hGev hGsz
  have hord_eq : separatedOrderFamily (2 * k) = separatedOrder k := by
    ext j; unfold separatedOrderFamily
    simp only [Nat.mul_mod_right, ↓reduceDIte, Equiv.trans_apply]
    have hdiv : 2 * k / 2 = k := Nat.mul_div_cancel_left k (by omega)
    generalize_proofs h1 h2; revert h1 h2; rw [hdiv]; intro h1 h2; rfl
  rw [hord_eq] at hGwo
  have hlb := bryant86_bad_order_exponential k G hGwo (fun z => (hGev z).trans (goodInnerProdROBDD_eval k z))
  have hgsz_good := goodInnerProdROBDD_size_le k
  have hpoly : C * ((goodInnerProdROBDD k).size + 2 * k + 1) ^ d ≤ C * (4 * k + 3 + 1) ^ d :=
    Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by omega) d)
  omega

/-! ## Section 4: `Proposition 14` (`SL || PI`, `SL || IP`) & `Corollary 15` (`PI || MODS`) -/

/-- `dualDisjConjCNF n` is a valid Prime Implicates (`PI`) representation. -/
theorem dualDisjConjCNF_isPrimeImplicates (n : Nat) : IsPrimeImplicatesCNF (dualDisjConjCNF n) := by
  have hev_all : evalCNF (dualDisjConjCNF n) = dualDisjConj n := funext (evalCNF_dualDisjConjCNF n)
  have himp_pair : ∀ c : Clause (2 * n), IsImplicate (dualDisjConj n) c →
      ∃ i : Fin n, ((⟨i.val, by omega⟩, true) : Lit (2 * n)) ∈ c ∧
        ((⟨n + i.val, by omega⟩, true) : Lit (2 * n)) ∈ c := by
    intro c ⟨hdist, hc⟩; by_contra hnone
    let z : Fin (2 * n) → Bool := fun v =>
      if hv : v.val < n then
        if ((⟨v.val, by omega⟩, true) : Lit (2 * n)) ∈ c then false else true
      else
        if ((⟨v.val - n, by omega⟩, true) : Lit (2 * n)) ∈ c then true
        else if ((⟨v.val, by omega⟩, true) : Lit (2 * n)) ∈ c then false else true
    have hsat : dualDisjConj n z = true := by
      unfold dualDisjConj; rw [List.all_eq_true]; intro i _
      simp only [z, i.isLt, show ¬ (n + i.val < n) by omega, ↓reduceDIte, Nat.add_sub_cancel_left]
      by_cases hxi : ((⟨i.val, by omega⟩, true) : Lit (2 * n)) ∈ c <;> simp [hxi]
    have hcl := hc z hsat; rw [evalClause, List.any_eq_true] at hcl
    rcases hcl with ⟨⟨v, pos⟩, hmem, hlit⟩
    have hnot_both : ∀ p : Bool, (v, p) ∈ c → (v, !p) ∉ c := fun p h1 h2 => by
      rcases List.getElem_of_mem h1 with ⟨a, ha, ha_eq⟩
      rcases List.getElem_of_mem h2 with ⟨b, hb, hb_eq⟩
      have hinj := List.nodup_iff_injective_getElem.1 hdist
      have hfin : (⟨a, by simpa using ha⟩ : Fin (c.map Prod.fst).length) = ⟨b, by simpa using hb⟩ :=
        hinj (by simp [ha_eq, hb_eq])
      have hab : a = b := congrArg Fin.val hfin
      subst hab; rw [ha_eq] at hb_eq; injection hb_eq with _ hp; cases p <;> cases hp
    by_cases hv : v.val < n
    · have hveq : (⟨v.val, by omega⟩ : Fin (2 * n)) = v := Fin.ext rfl
      cases pos
      · simp only [evalLit, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true', z, hv, ↓reduceDIte] at hlit
        by_cases hxt : ((⟨v.val, by omega⟩, true) : Lit (2 * n)) ∈ c
        · rw [hveq] at hxt; exact hnot_both false hmem hxt
        · simp [hxt] at hlit
      · simp only [evalLit, ↓reduceIte, z, hv, ↓reduceDIte] at hlit; rw [hveq] at hlit; simp [hmem] at hlit
    · have hjlt : v.val - n < n := by omega
      have hveq : (⟨n + (v.val - n), by omega⟩ : Fin (2 * n)) = v := Fin.ext (by dsimp only; omega)
      have hveq2 : (⟨v.val, by omega⟩ : Fin (2 * n)) = v := Fin.ext rfl
      cases pos
      · simp only [evalLit, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true', z, hv, ↓reduceDIte] at hlit
        by_cases hx : ((⟨v.val - n, by omega⟩, true) : Lit (2 * n)) ∈ c
        · simp [hx] at hlit
        · by_cases hy : ((⟨v.val, by omega⟩, true) : Lit (2 * n)) ∈ c
          · rw [hveq2] at hy; exact hnot_both false hmem hy
          · simp [hx, hy] at hlit
      · simp only [evalLit, ↓reduceIte, z, hv, ↓reduceDIte] at hlit
        by_cases hx : ((⟨v.val - n, by omega⟩, true) : Lit (2 * n)) ∈ c
        · exact hnone ⟨⟨v.val - n, hjlt⟩, hx, by rwa [hveq]⟩
        · rw [hveq2] at hlit; simp [hx, hmem] at hlit
  have hpi_each : ∀ i : Fin n,
      IsPrimeImplicate (dualDisjConj n) [(⟨i.val, by omega⟩, true), (⟨n + i.val, by omega⟩, true)] := fun i => by
    refine ⟨⟨by simp [DistinctVars, Fin.ext_iff]; have := i.isLt; omega, fun z hz => by
        simpa [evalClause, evalLit] using (List.all_eq_true.1 hz) i (List.mem_finRange i)⟩,
      fun c' hsub hlen hc' => ?_⟩
    rcases himp_pair c' hc' with ⟨j, hjx, hjy⟩
    have hneq : ((⟨j.val, by omega⟩, true) : Lit (2 * n)) ≠ (⟨n + j.val, by omega⟩, true) := by
      intro h; injection h with hv _; have := congrArg Fin.val hv; simp at this; omega
    have h2le : 2 ≤ c'.length := by
      cases c' with
      | nil => simp at hjx
      | cons a rest => cases rest with
        | nil => simp only [List.mem_singleton] at hjx hjy; exact absurd (hjx.trans hjy.symm) hneq
        | cons _ _ => simp
    simp at hlen; omega
  unfold IsPrimeImplicatesCNF; rw [hev_all]
  refine ⟨fun c hc => by rcases List.mem_map.1 hc with ⟨i, _, rfl⟩; exact hpi_each i, fun c hc => ?_⟩
  rcases himp_pair c hc.1 with ⟨i, hix, hiy⟩
  let c₀ : Clause (2 * n) := [(⟨i.val, by omega⟩, true), (⟨n + i.val, by omega⟩, true)]
  have hsub0 : ∀ l ∈ c₀, l ∈ c := fun l hl => by
    simp only [c₀, List.mem_cons, List.not_mem_nil, or_false] at hl; rcases hl with rfl | rfl <;> assumption
  have hlen_le : c.length ≤ 2 := by
    by_contra hgt; exact hc.2 c₀ hsub0 (by simp [c₀]; omega) (hpi_each i).1
  refine ⟨c₀, List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩, fun l => ⟨hsub0 l, fun hl => ?_⟩⟩
  by_contra hnot
  have hne1 : ((⟨i.val, by omega⟩, true) : Lit (2 * n)) ≠ (⟨n + i.val, by omega⟩, true) := by
    intro h; injection h with hv _; have := congrArg Fin.val hv; simp at this; omega
  have hsub3 : ({(⟨i.val, by omega⟩, true), (⟨n + i.val, by omega⟩, true), l} : Finset (Lit (2 * n))) ⊆
      c.toFinset := fun u hu => by
    simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_toFinset] at hu ⊢
    rcases hu with rfl | rfl | rfl <;> assumption
  have hcard := Finset.card_le_card hsub3
  have hne2 : ((⟨i.val, by omega⟩, true) : Lit (2 * n)) ≠ l := fun h => hnot (by simp [c₀, h])
  have hne3 : ((⟨n + i.val, by omega⟩, true) : Lit (2 * n)) ≠ l := fun h => hnot (by simp [c₀, h])
  rw [Finset.card_insert_of_notMem (by simp [hne1, hne2]),
      Finset.card_insert_of_notMem (by simp [hne3]), Finset.card_singleton,
      List.toFinset_card_of_nodup (List.Nodup.of_map Prod.fst hc.1.1)] at hcard; omega

/-- `SL ≰_s PI`: otherwise `DNF ≤_s SL ≤_s PI` yields a poly-size DNF for `dualDisjConj n`. -/
theorem sl_not_le_pi : ¬ AtLeastAsSuccinct slLang piLang := fun h => by
  rcases atLeastAsSuccinct_trans dnf_le_sl h with ⟨C, d, h⟩
  rcases exists_nat_pow_gt_poly C 5 2 d with ⟨n, hn⟩
  rcases h (2 * n) (dualDisjConjCNF n) (dualDisjConjCNF_isPrimeImplicates n) with ⟨φ, _, hev, hsz⟩
  dsimp only [dnfLang, piLang] at φ hev hsz
  have hlb := dualDisjConj_dnf_exp_lb n φ (fun z => (hev z).trans (evalCNF_dualDisjConjCNF n z))
  have hφ_le : φ.length ≤ DNF.size φ := by unfold DNF.size; omega
  rw [dualDisjConjCNF_size n] at hsz
  have := Nat.mul_le_mul_left C (Nat.pow_le_pow_left (show 3 * n + 1 + 2 * n + 1 ≤ 5 * n + 2 + 1 by omega) d)
  omega

/-- `dualConjDisjDNF n` is a valid Prime Implicants (`IP`) representation. -/
theorem dualConjDisjDNF_isPrimeImplicants (n : Nat) : IsPrimeImplicantsDNF (dualConjDisjDNF n) := by
  have hpi := dualDisjConjCNF_isPrimeImplicates n
  have hdual_eval : ∀ z, evalDNF (dualConjDisjDNF n) z = !evalCNF (dualDisjConjCNF n) (fun v => !z v) := fun z => by
    rw [evalDNF_dualConjDisjDNF, evalCNF_dualDisjConjCNF]; unfold dualConjDisj dualDisjConj
    rw [Bool.eq_iff_iff]; simp [List.any_eq_true, List.all_eq_true]
  have hflip_cl : ∀ (c : Clause (2 * n)) (z : Fin (2 * n) → Bool),
      evalClause (flipLits c) (fun v => !z v) = evalClause c z := fun c z => by
    unfold evalClause flipLits; rw [List.any_map]
    induction c with
    | nil => rfl
    | cons l rest ih =>
      rcases l with ⟨v, p⟩; simp only [List.any_cons, Function.comp_apply, evalLit] at ih ⊢
      rw [show (if !p then !z v else !(!z v)) = (if p then z v else !z v) by cases p <;> cases z v <;> rfl, ih]
  have hcomp : ∀ c : Clause (2 * n),
      IsImplicate (fun z => !evalDNF (dualConjDisjDNF n) z) (flipLits c) ↔
        IsImplicate (evalCNF (dualDisjConjCNF n)) c := fun c => by
    unfold IsImplicate; rw [distinctVars_flipLits]
    refine ⟨fun ⟨hd, h⟩ => ⟨hd, fun z hz => by
        have hcl := h (fun v => !z v) (by dsimp only; rw [hdual_eval]; simp [hz])
        rwa [hflip_cl c z] at hcl⟩,
      fun ⟨hd, h⟩ => ⟨hd, fun z hz => by
        have hcl := h (fun v => !z v) (by dsimp only at hz; rw [hdual_eval] at hz; simp at hz; exact hz)
        have hinv : evalClause (flipLits c) z = evalClause c (fun v => !z v) := by
          simpa using hflip_cl c (fun v => !z v)
        rwa [hinv]⟩⟩
  have hflip_eval : ∀ t : Term (2 * n),
      IsPrimeImplicant (evalDNF (dualConjDisjDNF n)) t ↔ IsPrimeImplicate (evalCNF (dualDisjConjCNF n)) t := fun t => by
    rw [isPrimeImplicant_iff_isPrimeImplicate_flipLits]; unfold IsPrimeImplicate; rw [hcomp t]
    refine ⟨fun ⟨hi, hmin⟩ => ⟨hi, fun c' hsub hlen hc' => hmin (flipLits c')
        (fun l hl => by rcases List.mem_map.1 hl with ⟨l', hl', rfl⟩; exact List.mem_map.2 ⟨l', hsub l' hl', rfl⟩)
        (by simpa [flipLits] using hlen) ((hcomp c').2 hc')⟩,
      fun ⟨hi, hmin⟩ => ⟨hi, fun c' hsub hlen hc' => by
        have hsub' : ∀ l ∈ flipLits c', l ∈ t := fun l hl => by
          rcases List.mem_map.1 hl with ⟨⟨w, q⟩, hl', rfl⟩
          rcases List.mem_map.1 (hsub (w, q) hl') with ⟨⟨v, p⟩, hmem, heq⟩
          simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩; simpa using hmem
        have hc'' : IsImplicate (evalCNF (dualDisjConjCNF n)) (flipLits c') := by
          rw [← hcomp, flipLits_involutive]; exact hc'
        exact hmin (flipLits c') hsub' (by simpa [flipLits] using hlen) hc''⟩⟩
  have hlist_eq : dualConjDisjDNF n = dualDisjConjCNF n := rfl
  exact ⟨fun t ht => (hflip_eval t).2 (hpi.1 t (by rwa [← hlist_eq])),
    fun t ht => by rcases hpi.2 t ((hflip_eval t).1 ht) with ⟨c', hc', hm⟩; exact ⟨c', by rwa [hlist_eq], hm⟩⟩

/-- `SL ≰_s IP`: otherwise `CNF ≤_s SL ≤_s IP` yields a poly-size CNF for `dualConjDisj n`. -/
theorem sl_not_le_ip : ¬ AtLeastAsSuccinct slLang ipLang := fun h => by
  rcases atLeastAsSuccinct_trans cnf_le_sl h with ⟨C, d, h⟩
  rcases exists_nat_pow_gt_poly C 5 2 d with ⟨n, hn⟩
  rcases h (2 * n) (dualConjDisjDNF n) (dualConjDisjDNF_isPrimeImplicants n) with ⟨ψ, _, hev, hsz⟩
  dsimp only [cnfLang, ipLang] at ψ hev hsz
  have hlb := dualConjDisj_cnf_exp_lb n ψ (fun z => (hev z).trans (evalDNF_dualConjDisjDNF n z))
  have hψ_le : ψ.length ≤ CNF.size ψ := by unfold CNF.size; omega
  rw [dualConjDisjDNF_size n] at hsz
  have := Nat.mul_le_mul_left C (Nat.pow_le_pow_left (show 3 * n + 1 + 2 * n + 1 ≤ 5 * n + 2 + 1 by omega) d)
  omega

/-- The `i`-th model `v_i` of the `Proposition 14` witness `f_n`: sets strictly `x_i, y_i` to `true`. -/
def prop14Model (n : Nat) (i : Fin n) (v : Fin (2 * n)) : Bool :=
  decide (v.val = i.val ∨ v.val = n + i.val)

/-- The `Proposition 14` / `Corollary 15` witness `f_n` on `2n` variables (`n` models). -/
def prop14Fn (n : Nat) (z : Fin (2 * n) → Bool) : Bool :=
  (List.finRange n).any fun i => decide (z = prop14Model n i)

/-- The `n` models `prop14Model n i` are pairwise distinct. -/
theorem prop14Model_injective (n : Nat) : Function.Injective (prop14Model n) := fun i j h => by
  have hv := congrFun h ⟨i.val, by omega⟩; simp only [prop14Model, true_or, decide_true] at hv
  have := of_decide_eq_true hv.symm; exact Fin.ext (by omega)

/-- `prop14Fn n` has exact model count `n`. -/
theorem prop14Fn_models_card (n : Nat) :
    (Finset.univ.filter fun z : Fin (2 * n) → Bool => prop14Fn n z = true).card = n := by
  classical
  have hset : (Finset.univ.filter fun z : Fin (2 * n) → Bool => prop14Fn n z = true) =
      Finset.univ.image (prop14Model n) := by
    ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, prop14Fn,
      List.any_eq_true, List.mem_finRange, decide_eq_true_eq]
    exact ⟨fun ⟨i, hi⟩ => ⟨i, hi.symm⟩, fun ⟨i, hi⟩ => ⟨i, hi.symm⟩⟩
  rw [hset, Finset.card_image_of_injective _ (prop14Model_injective n)]; simp

/-- Prime implicate clause `C_S = (⋁_{i ∈ S} x_i) ∨ (⋁_{i ∉ S} y_i)` for `S : Finset (Fin n)`. -/
noncomputable def prop14Clause (n : Nat) (S : Finset (Fin n)) : Clause (2 * n) := by
  classical
  exact (List.finRange n).map fun i =>
    if i ∈ S then (⟨i.val, by omega⟩, true) else (⟨n + i.val, by omega⟩, true)

/-- For every `n ≥ 1` and `S ⊆ Fin n`, `prop14Clause n S` is a prime implicate of `prop14Fn n`. -/
theorem prop14Clause_isPrimeImplicate {n : Nat} (hn : 1 ≤ n) (S : Finset (Fin n)) :
    IsPrimeImplicate (prop14Fn n) (prop14Clause n S) := by
  classical
  have hdist : DistinctVars (prop14Clause n S) := by
    unfold DistinctVars prop14Clause; rw [List.map_map]
    refine List.Nodup.map (fun i j hij => ?_) (List.nodup_finRange n)
    simp only [Function.comp_apply] at hij
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp only [hi, hj, ↓reduceIte] at hij
    · exact Fin.ext (by simpa using congrArg Fin.val hij)
    · have := congrArg Fin.val hij; simp at this; omega
    · have := congrArg Fin.val hij; simp at this; omega
    · exact Fin.ext (by have := congrArg Fin.val hij; simp at this; omega)
  have himp : IsImplicate (prop14Fn n) (prop14Clause n S) := ⟨hdist, fun z hz => by
    simp only [prop14Fn, List.any_eq_true, List.mem_finRange, true_and, decide_eq_true_eq] at hz
    rcases hz with ⟨i, rfl⟩; unfold evalClause prop14Clause; rw [List.any_eq_true]
    refine ⟨_, List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩, ?_⟩
    by_cases hi : i ∈ S <;> simp [hi, evalLit, prop14Model]⟩
  refine ⟨himp, fun c' hsub hlen hc' => ?_⟩
  have hmiss : ∃ i : Fin n,
      (if i ∈ S then (⟨i.val, by omega⟩, true) else (⟨n + i.val, by omega⟩, true)) ∉ c' := by
    by_contra hall
    have hsub_rev : (prop14Clause n S).toFinset ⊆ c'.toFinset := fun l hl => by
      rw [List.mem_toFinset] at hl ⊢; rcases List.mem_map.1 hl with ⟨i, _, rfl⟩
      by_contra hni; exact hall ⟨i, hni⟩
    have hcard := Finset.card_le_card hsub_rev
    rw [List.toFinset_card_of_nodup (List.Nodup.of_map Prod.fst hdist)] at hcard
    have := List.toFinset_card_le c'; omega
  rcases hmiss with ⟨i, himiss⟩
  have hcl := hc'.2 (prop14Model n i) (by
    simp only [prop14Fn, List.any_eq_true, List.mem_finRange, true_and, decide_eq_true_eq]; exact ⟨i, rfl⟩)
  rw [evalClause, List.any_eq_true] at hcl
  rcases hcl with ⟨l, hlmem, hlit⟩
  rcases List.mem_map.1 (hsub l hlmem) with ⟨j, _, rfl⟩
  by_cases hj : j ∈ S <;> simp only [hj, ↓reduceIte, evalLit, prop14Model] at hlit
  · have hji : j = i := Fin.ext (by have := of_decide_eq_true hlit; omega)
    subst hji; simp only [hj, ↓reduceIte] at himiss hlmem; exact himiss hlmem
  · have hji : j = i := Fin.ext (by have := of_decide_eq_true hlit; omega)
    subst hji; simp only [hj, ↓reduceIte] at himiss hlmem; exact himiss hlmem

/-- Every valid `PI` representation of `prop14Fn n` (`n ≥ 1`) has at least `2 ^ n` clauses. -/
theorem prop14Fn_pi_exp_lb {n : Nat} (hn : 1 ≤ n) (φ : CNF (2 * n))
    (hpi : IsPrimeImplicatesCNF φ) (hev : ∀ z, evalCNF φ z = prop14Fn n z) :
    2 ^ n ≤ φ.length := by
  classical
  have hchoose : ∀ S : Finset (Fin n), ∃ c ∈ φ, ∀ l, l ∈ c ↔ l ∈ prop14Clause n S := fun S => by
    have hprim := prop14Clause_isPrimeImplicate hn S
    rw [show prop14Fn n = evalCNF φ from (funext hev).symm] at hprim
    exact hpi.2 (prop14Clause n S) hprim
  choose g hg_mem hg_iff using hchoose
  have hinj : Function.Injective g := fun S₁ S₂ heq => by
    ext i
    have hiff : ∀ l, l ∈ prop14Clause n S₁ ↔ l ∈ prop14Clause n S₂ := fun l => by
      rw [← hg_iff S₁ l, heq, hg_iff S₂ l]
    have hmem_x : ∀ S : Finset (Fin n),
        ((⟨i.val, by omega⟩, true) : Lit (2 * n)) ∈ prop14Clause n S ↔ i ∈ S := fun S => by
      unfold prop14Clause; rw [List.mem_map]
      refine ⟨fun ⟨j, _, hj⟩ => ?_, fun hiS => ⟨i, List.mem_finRange i, by simp [hiS]⟩⟩
      by_cases hjS : j ∈ S <;> simp only [hjS, ↓reduceIte, Prod.mk.injEq, Fin.ext_iff, and_true] at hj
      · rwa [show i = j from Fin.ext hj.symm]
      · omega
    rw [← hmem_x S₁, hiff, hmem_x S₂]
  have hcard := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Finset (Fin n))))
    (t := φ.toFinset) g (fun S _ => List.mem_toFinset.2 (hg_mem S)) (fun _ _ _ _ h => hinj h)
  rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin] at hcard
  exact Nat.le_trans hcard (List.toFinset_card_le φ)

private theorem quad_poly_contradiction (C d m k : Nat)
    (hm : C * (4 * m + 8 + 1) ^ (2 * d) < 2 ^ m)
    (h1 : 2 ^ (m + 1) ≤ k) (h2 : k ≤ C * ((4 * m + 8 + 1) ^ 2) ^ d) : False := by
  rw [← Nat.pow_mul] at h2
  have h2m : 2 ^ m ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-- `PI ≰_s SL` and `PI ≰_s MODS` via `prop14Fn n` (`n ≥ 1`). -/
theorem pi_not_le_sl_and_mods :
    ¬ AtLeastAsSuccinct piLang slLang ∧ ¬ AtLeastAsSuccinct piLang modsLang := by
  constructor
  · rintro ⟨C, d, h⟩; rcases exists_nat_pow_gt_poly C 4 8 (2 * d) with ⟨m, hm⟩
    let n := m + 1; let s := fnToSLR (Equiv.refl (Fin (2 * n))) (prop14Fn n)
    have hsw_le : s.switches.length ≤ 2 * n := by
      simpa [prop14Fn_models_card n] using fnToSLR_switches_le_two_mul_models (Equiv.refl (Fin (2 * n))) (prop14Fn n)
    rcases h (2 * n) s (fnToSLR_valid _ _) with ⟨φ, hpi, hev, hsz⟩; dsimp only [piLang, slLang] at φ hpi hev hsz
    have hlb := prop14Fn_pi_exp_lb (show 1 ≤ n by omega) φ hpi (fun z => (hev z).trans (evalSLR_fnToSLR _ _ z))
    have hssz : s.size + 2 * n + 1 ≤ (4 * m + 8 + 1) ^ 2 := by
      change (1 + s.switches.length) * (2 * n + 1) + 2 * n + 1 ≤ _; have : n = m + 1 := rfl; nlinarith
    have hφ_le : φ.length ≤ CNF.size φ := by unfold CNF.size; omega
    exact quad_poly_contradiction C d m φ.length hm hlb
      (Nat.le_trans hφ_le (Nat.le_trans hsz (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hssz d))))
  · rintro ⟨C, d, h⟩; rcases exists_nat_pow_gt_poly C 4 8 (2 * d) with ⟨m, hm⟩
    let n := m + 1; let L : List (Fin (2 * n) → Bool) := (List.finRange n).map (prop14Model n)
    rcases h (2 * n) L (List.Nodup.map (prop14Model_injective n) (List.nodup_finRange n)) with ⟨φ, hpi, hev, hsz⟩
    dsimp only [piLang, modsLang] at φ hpi hev hsz
    have hev' : ∀ z, evalCNF φ z = prop14Fn n z := fun z => by
      rw [hev z]; apply Bool.eq_iff_iff.2
      simp only [L, decide_eq_true_eq, List.mem_map, List.mem_finRange, true_and, prop14Fn, List.any_eq_true]
      exact ⟨fun ⟨i, hi⟩ => ⟨i, hi.symm⟩, fun ⟨i, hi⟩ => ⟨i, hi.symm⟩⟩
    have hlb := prop14Fn_pi_exp_lb (show 1 ≤ n by omega) φ hpi hev'
    have hLsz : (1 + L.length) * (2 * n + 1) + 2 * n + 1 ≤ (4 * m + 8 + 1) ^ 2 := by
      rw [show L.length = n by simp [L]]; have : n = m + 1 := rfl; nlinarith
    have hφ_le : φ.length ≤ CNF.size φ := by unfold CNF.size; omega
    exact quad_poly_contradiction C d m φ.length hm hlb
      (Nat.le_trans hφ_le (Nat.le_trans hsz (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hLsz d))))

/-- De Morgan duality lifts `IsPrimeImplicantsDNF φ` to `IsPrimeImplicatesCNF (dnfToNegCNF φ)`. -/
theorem isPrimeImplicates_dnfToNegCNF {n : Nat} {φ : DNF n} (h : IsPrimeImplicantsDNF φ) :
    IsPrimeImplicatesCNF (dnfToNegCNF φ) := by
  have hev : evalCNF (dnfToNegCNF φ) = fun x => !evalDNF φ x := funext (evalCNF_dnfToNegCNF φ)
  have hmem_flip : ∀ (ls : List (Lit n)) (l : Lit n), l ∈ flipLits ls ↔ (l.1, !l.2) ∈ ls := fun ls l => by
    unfold flipLits; rw [List.mem_map]
    exact ⟨fun ⟨⟨v, p⟩, hm, heq⟩ => by
        simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩; simpa using hm,
      fun hm => ⟨(l.1, !l.2), hm, by simp⟩⟩
  unfold IsPrimeImplicatesCNF; rw [hev]
  refine ⟨fun c hc => ?_, fun c hc => ?_⟩
  · rcases List.mem_map.1 hc with ⟨t, ht, rfl⟩
    exact (isPrimeImplicant_iff_isPrimeImplicate_flipLits (evalDNF φ) t).1 (h.1 t ht)
  · have ht : IsPrimeImplicant (evalDNF φ) (flipLits c) := by
      rw [isPrimeImplicant_iff_isPrimeImplicate_flipLits, flipLits_involutive]; exact hc
    rcases h.2 (flipLits c) ht with ⟨t', ht', hiff⟩
    exact ⟨flipLits t', List.mem_map.2 ⟨t', ht', rfl⟩, fun l => by
      rw [hmem_flip, hiff, hmem_flip]; simp⟩

/-- `IP ≰_s SL` (De Morgan dual of `PI ≰_s SL` via `negSLR` + `isPrimeImplicates_dnfToNegCNF`). -/
theorem ip_not_le_sl : ¬ AtLeastAsSuccinct ipLang slLang := fun ⟨C, d, h⟩ =>
  pi_not_le_sl_and_mods.1 ⟨C, d, fun n s hs => by
    dsimp only [piLang, slLang] at s hs ⊢
    rcases h n (negSLR s) (negSLR_valid hs) with ⟨φ, hip, hev, hsz⟩
    dsimp only [ipLang, slLang] at φ hip hev hsz
    exact ⟨dnfToNegCNF φ, isPrimeImplicates_dnfToNegCNF hip,
      fun x => by rw [evalCNF_dnfToNegCNF, hev x, evalSLR_negSLR, Bool.not_not],
      by rw [size_dnfToNegCNF]; exact hsz⟩⟩

/-- `MODS ≰_s PI`: `dualDisjConj n` has `n` prime implicates yet `≥ 2 ^ n` models. -/
theorem mods_not_le_pi : ¬ AtLeastAsSuccinct modsLang piLang := by
  classical
  rintro ⟨C, d, h⟩; rcases exists_nat_pow_gt_poly C 5 2 d with ⟨n, hn⟩
  rcases h (2 * n) (dualDisjConjCNF n) (dualDisjConjCNF_isPrimeImplicates n) with ⟨L, hL, hev, hsz⟩
  dsimp only [modsLang, piLang] at L hL hev hsz
  let liftY : (Fin n → Bool) → (Fin (2 * n) → Bool) := fun y v =>
    if hv : v.val < n then true else y ⟨v.val - n, by omega⟩
  have hmem : ∀ y : Fin n → Bool, liftY y ∈ L.toFinset := fun y => by
    rw [List.mem_toFinset]; have h1 := hev (liftY y); rw [evalCNF_dualDisjConjCNF] at h1
    have hsat : dualDisjConj n (liftY y) = true := List.all_eq_true.2 fun i _ => by simp [liftY, i.isLt]
    rw [hsat] at h1; exact of_decide_eq_true h1
  have hinj : Function.Injective liftY := fun y₁ y₂ heq => funext fun i => by
    simpa [liftY, show ¬ (n + i.val < n) by omega] using congrFun heq ⟨n + i.val, by omega⟩
  have hcard := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin n → Bool)))
    (t := L.toFinset) liftY (fun y _ => hmem y) (fun _ _ _ _ h => hinj h)
  rw [Finset.card_univ, Fintype.card_pi, List.toFinset_card_of_nodup hL] at hcard
  simp only [Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hcard
  rw [dualDisjConjCNF_size n] at hsz
  have hLsz : L.length ≤ (1 + L.length) * (2 * n + 1) := by nlinarith
  have := Nat.mul_le_mul_left C (Nat.pow_le_pow_left (show 3 * n + 1 + 2 * n + 1 ≤ 5 * n + 2 + 1 by omega) d)
  omega

/-- **`Proposition 14` (Čepek–Chromý 2020):** `SL` is incomparable with both `PI` and `IP`. -/
theorem prop14_sl_incomparable_pi_ip :
    (¬ AtLeastAsSuccinct slLang piLang ∧ ¬ AtLeastAsSuccinct piLang slLang) ∧
    (¬ AtLeastAsSuccinct slLang ipLang ∧ ¬ AtLeastAsSuccinct ipLang slLang) :=
  ⟨⟨sl_not_le_pi, pi_not_le_sl_and_mods.1⟩, ⟨sl_not_le_ip, ip_not_le_sl⟩⟩

/-- **`Corollary 15` (Čepek–Chromý 2020, resolving Darwiche–Marquis 2002 open problem):**
`PI` is incomparable with `MODS`. -/
theorem cor15_pi_incomparable_mods :
    ¬ AtLeastAsSuccinct piLang modsLang ∧ ¬ AtLeastAsSuccinct modsLang piLang :=
  ⟨pi_not_le_sl_and_mods.2, mods_not_le_pi⟩

end PNP.CepekChromy20OBDDSuccinctnessAndPITheorem
