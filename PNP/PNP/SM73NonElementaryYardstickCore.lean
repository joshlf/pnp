/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.SM73ExtendedRegexCore
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Log

/-!
# Stockmeyer–Meyer (1973) Non-Elementary Yardstick & Computation Defect Core
This module builds the constructive polynomial-size star-free regular expressions (`SFRegex`) that
underlie the Stockmeyer–Meyer (1973) non-elementary lower bound for extended regular expressions
with complementation (`ERegExp`):
1. **Star-Free Address Comparison (`Diff` & `Same`):** Using Stockmeyer–Meyer's single-occurrence
   complementation trick (`Same_k = ¬ Diff_k`, with `Diff_{k+1}` calling `Same_k` once across an
   intersection `sfInter`), we obtain `SFRegex (SM73Alpha K)` predicates comparing level-`k` counter
   address frames in polynomial AST size and `O(k)` negation depth.
2. **Constructive Linear/Poly-Size Yardstick Defect (`badFrameRegex` & `nonYardstickRegex`):**
   We construct `nonYardstickRegex K m k hk` with `L(¬ nonYardstickRegex) = {yardstickStr}` and
   AST size polynomial in `k`, yielding an unconditional non-elementary succinctness separation
   against `DFA`, `NFA`, and `PlainRegex`.
3. **Succinct `Tower(k)`-Space TM Computation Encoding (`SM73TM` & `nonAcceptingCompRegex`):**
   For any space-bounded Turing machine `M` and input `x`, we construct a polynomial-size
   star-free expression `nonAcceptingCompRegexFive M x k` over the fixed 5-symbol alphabet `FiveSym`
   whose language is `Σ*` iff `M` does not accept `x` within space `tower k (max 1 x.length)`.
-/
namespace PNP.SM73NonElementaryYardstickCore
open PNP.SM73ExtendedRegexCore

/-! ## Section 2: `Diff`, `Same`, and Polynomial-Size Frame Comparison -/
/-- Separator invariant between two valid level-`k` address frames (`k < j`): starts with zero or more `{b0, b1}`
  bits, then hits a marker `≥ j`, and ends with a marker `≥ j`. -/
def GoodMidSep (K j : ℕ) (mid : List (SM73Alpha K)) : Prop :=
  ∃ (p₀ : List (SM73Alpha K)) (r₁ r₂ : Fin K) (tail : List (SM73Alpha K)), (∀ c ∈ p₀, c = .b0 ∨ c = .b1) ∧
    j ≤ r₁.val ∧ j ≤ r₂.val ∧
    mid = p₀ ++ [.mark r₁] ++ tail ∧
    mid.getLast? = some (.mark r₂)
/-- Left barrier lemma: a `noMarkGe K j` prefix of `F₁ ++ mid ++ F₂` ending with `[.mark r]` (`r.val < j`) cannot
  reach past `F₁` when `GoodMidSep K j mid`. -/
theorem prefix_before_markGe {K j : ℕ} {F₁ mid F₂ P tL Q : List (SM73Alpha K)} (hmid : GoodMidSep K j mid)
    (hP : ∀ c ∈ P, ∀ s : Fin K, j ≤ s.val → c ≠ .mark s)
    (htL : ∀ c ∈ tL, ∀ s : Fin K, j ≤ s.val → c ≠ .mark s)
    (hPend : ∃ r : Fin K, r.val < j ∧ P.getLast? = some (.mark r))
    (heq : P ++ tL ++ Q = F₁ ++ mid ++ F₂) :
    ∃ restF : List (SM73Alpha K), F₁ = P ++ restF := by
  obtain ⟨r, hr, hPlast⟩ := hPend; obtain ⟨p₀, r₁, _, tail, hp₀, hr₁, _, hmid_eq, _⟩ := hmid
  have heq' : (P ++ tL) ++ Q = (F₁ ++ p₀) ++ ([.mark r₁] ++ tail ++ F₂) := by
    rw [heq, hmid_eq]; simp [List.append_assoc]
  have hle_pt : (P ++ tL).length ≤ (F₁ ++ p₀).length := by
    by_contra hlt; have hgt : (F₁ ++ p₀).length < (P ++ tL).length := Nat.lt_of_not_ge hlt
    have hget := congrArg (·[(F₁ ++ p₀).length]?) heq'
    rw [List.getElem?_append_left hgt, List.getElem?_append_right (le_refl _), Nat.sub_self, List.singleton_append,
      List.cons_append, List.getElem?_cons_zero] at hget
    have hmem : (P ++ tL)[(F₁ ++ p₀).length] ∈ P ++ tL := List.getElem_mem hgt
    rw [List.getElem?_eq_getElem hgt, Option.some.injEq] at hget
    rcases List.mem_append.mp hmem with hmP | hmt
    · exact hP _ hmP r₁ hr₁ hget
    · exact htL _ hmt r₁ hr₁ hget
  have hle : P.length ≤ (F₁ ++ p₀).length := le_trans (by simp) hle_pt
  have hPeq : P = (F₁ ++ p₀).take P.length := by
    have htake := congrArg (List.take P.length) heq'
    rw [List.append_assoc P tL Q, List.take_left, List.take_append_of_le_length hle] at htake; exact htake
  have hP_le_F₁ : P.length ≤ F₁.length := by
    by_contra hlt; have hgt : F₁.length < P.length := Nat.lt_of_not_ge hlt
    have hne : P ≠ [] := by intro h0; rw [h0] at hPlast; simp at hPlast
    have hpos : 0 < P.length := List.length_pos_of_ne_nil hne
    have hget_last : P[P.length - 1]? = some (.mark r) := by rw [← List.getLast?_eq_getElem?]; exact hPlast
    have hidx_p₀ : P.length - 1 - F₁.length < p₀.length := by
      have : P.length ≤ F₁.length + p₀.length := by simpa using hle
      omega
    have hget2 := congrArg (·[P.length - 1]?) hPeq
    rw [hget_last, List.getElem?_take_of_lt (Nat.sub_lt hpos (by decide)),
      List.getElem?_append_right (by omega), List.getElem?_eq_getElem hidx_p₀,
      Option.some.injEq] at hget2
    rcases hp₀ _ (List.getElem_mem hidx_p₀) with h0 | h1
    · rw [h0] at hget2; cases hget2
    · rw [h1] at hget2; cases hget2
  have htakeP : P = F₁.take P.length := hPeq.trans (List.take_append_of_le_length hP_le_F₁)
  refine ⟨F₁.drop P.length, ?_⟩; have htd := List.take_append_drop P.length F₁; rw [← htakeP] at htd; exact htd.symm
/-- Right barrier lemma: a `noMarkGe K j` suffix of `F₁ ++ mid ++ F₂` cannot reach backwards past the final `.mark r₂`
  of `mid`, so it is a suffix of `F₂`. -/
theorem suffix_after_markGe {K j : ℕ} {F₁ mid F₂ P Q : List (SM73Alpha K)} (hmid : GoodMidSep K j mid)
    (hQ : ∀ c ∈ Q, ∀ s : Fin K, j ≤ s.val → c ≠ .mark s)
    (heq : P ++ Q = F₁ ++ mid ++ F₂) :
    ∃ preF : List (SM73Alpha K), F₂ = preF ++ Q ∧ P = F₁ ++ mid ++ preF := by
  obtain ⟨_, _, r₂, _, _, _, hr₂, _, hlast⟩ := hmid
  have hmid_ne : mid ≠ [] := by intro h0; rw [h0] at hlast; simp at hlast
  have hmid_split : mid = mid.dropLast ++ [.mark r₂] := by
    have hdl := List.dropLast_append_getLast hmid_ne
    have hgl : mid.getLast hmid_ne = .mark r₂ := by
      rw [List.getLast?_eq_some_getLast hmid_ne, Option.some.injEq] at hlast; exact hlast
    rw [hgl] at hdl; exact hdl.symm
  have hle : Q.length ≤ F₂.length := by
    by_contra hlt; have hgt : F₂.length < Q.length := Nat.lt_of_not_ge hlt
    have hidx_eq : P ++ Q = (F₁ ++ mid.dropLast) ++ ([.mark r₂] ++ F₂) := by
      rw [heq, hmid_split]; simp [List.append_assoc]
    have hlen_eq := congrArg List.length hidx_eq
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen_eq
    have hge_P : P.length ≤ (F₁ ++ mid.dropLast).length := by simp only [List.length_append]; omega
    have hpos : (F₁ ++ mid.dropLast).length - P.length < Q.length := by simp only [List.length_append]; omega
    have hget := congrArg (·[(F₁ ++ mid.dropLast).length]?) hidx_eq
    rw [List.getElem?_append_right hge_P, List.getElem?_append_right (le_refl _), Nat.sub_self, List.singleton_append,
      List.getElem?_cons_zero] at hget
    have hmem : Q[(F₁ ++ mid.dropLast).length - P.length] ∈ Q := List.getElem_mem hpos
    rw [List.getElem?_eq_getElem hpos, Option.some.injEq] at hget; exact hQ _ hmem r₂ hr₂ hget
  have heq' : (P ++ Q).reverse = (F₁ ++ mid ++ F₂).reverse := congrArg List.reverse heq
  rw [List.reverse_append, List.reverse_append, List.reverse_append] at heq'
  have hQ_take : Q.reverse = (F₂.reverse).take Q.length := by
    have h1 := congrArg (List.take Q.length) heq'
    rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp),
      List.take_append_of_le_length (by simpa using hle)] at h1
    exact h1
  have hF₂_eq : F₂ = (F₂.take (F₂.length - Q.length)) ++ Q := by
    have hrev := congrArg List.reverse (List.take_append_drop Q.length F₂.reverse)
    rw [List.reverse_append, ← hQ_take, List.reverse_reverse, List.reverse_reverse, List.reverse_drop] at hrev
    simpa using hrev.symm
  refine ⟨F₂.take (F₂.length - Q.length), hF₂_eq, ?_⟩
  have heq2 : P ++ Q = (F₁ ++ mid ++ F₂.take (F₂.length - Q.length)) ++ Q := by
    rw [heq, List.append_assoc, List.append_assoc, ← hF₂_eq, List.append_assoc]
  exact List.append_cancel_right heq2
/-- Single term of `diffBase`: checks position `p`, bit `pos`, value `b` vs `!b`. -/
def diffBaseTerm (K m : ℕ) (hk : 0 < K) (p : Fin m) (pos : Fin 2) (b : Bool) : SFRegex (SM73Alpha K) :=
  let mark0 : SFRegex (SM73Alpha K) := .char (.mark ⟨0, hk⟩)
  let blk0 : SFRegex (SM73Alpha K) := .concat (bitsLen K 2) mark0
  .concat mark0 (.concat (SFRegex.pow blk0 p.val) (.concat (bitAt K 2 pos b) (.concat mark0 (.concat (noMarkGe K 1)
            (.concat (hasMarkGe K 1) (.concat (noMarkGe K 1) (.concat mark0 (.concat (bitAt K 2 pos (!b))
                    (.concat mark0 (SFRegex.pow blk0 (m - 1 - p.val)))))))))))
/-- Base-level mismatch detector `Diff_0` comparing two level-0 address frames across a separator containing a marker
  `≥ 1`. -/
def diffBase (K m : ℕ) (hk : 0 < K) : SFRegex (SM73Alpha K) :=
  SFRegex.unionList ((List.finRange m).flatMap fun p => (List.finRange 2).flatMap fun pos =>
        [diffBaseTerm K m hk p pos false, diffBaseTerm K m hk p pos true])
/-- AST size bound for `diffBase K m hk`. -/
theorem diffBase_size_le (K m : ℕ) (hk : 0 < K) : (diffBase K m hk).size ≤ 400 * m ^ 2 + 40 * m * K + 200 := by
  have hbits2 : (bitsLen K 2).size ≤ 9 := bitsLen_size_le K 2
  have hblk0 : (SFRegex.concat (bitsLen K 2) (.char (.mark ⟨0, hk⟩))).size ≤ 11 := by
    simp only [SFRegex.size]; omega
  have hpow : ∀ t ≤ m, (SFRegex.pow (.concat (bitsLen K 2) (.char (.mark ⟨0, hk⟩))) t).size ≤ 12 * m + 1 := by
    intro t ht; have hp := SFRegex.pow_size_le (.concat (bitsLen K 2) (.char (.mark ⟨0, hk⟩))) t; nlinarith
  have hno := noMarkGe_size_le K 1; have hhas := hasMarkGe_size_le K 1
  have hterm : ∀ (p : Fin m) (pos : Fin 2) (b : Bool), (diffBaseTerm K m hk p pos b).size ≤ 24 * m + 6 * K + 70 := by
    intro p pos b; have hp1 := hpow p.val (le_of_lt p.isLt); have hp2 := hpow (m - 1 - p.val) (by omega)
    have hb1 := bitAt_size_le K 2 pos b; have hb2 := bitAt_size_le K 2 pos (!b); dsimp only [diffBaseTerm]
    simp only [SFRegex.size]; omega
  let es := (List.finRange m).flatMap fun p =>
    (List.finRange 2).flatMap fun pos =>
      [diffBaseTerm K m hk p pos false, diffBaseTerm K m hk p pos true]
  have hmem : ∀ e ∈ es, e.size ≤ 24 * m + 6 * K + 70 := by
    intro e he
    rcases List.mem_flatMap.mp he with ⟨p, _, he2⟩
    rcases List.mem_flatMap.mp he2 with ⟨pos, _, he3⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he3
    rcases he3 with rfl | rfl
    · exact hterm p pos false
    · exact hterm p pos true
  have hun := SFRegex.unionList_size_le hmem
  have hlen : es.length = 4 * m := by
    dsimp only [es]; rw [List.length_flatMap]
    have h2 : ∀ p : Fin m, ((List.finRange 2).flatMap fun pos : Fin 2 =>
        [diffBaseTerm K m hk p pos false, diffBaseTerm K m hk p pos true]).length = 4 := by
      intro p; rw [List.length_flatMap]; simp [List.finRange_succ]
    simp [h2, Nat.mul_comm]
  rw [hlen] at hun
  have hm2 : m ≤ m ^ 2 := by
    cases m with
    | zero => simp
    | succ m => nlinarith
  dsimp only [diffBase]; change (SFRegex.unionList es).size ≤ _; nlinarith
/-- Negation depth of `diffBase K m hk` is at most `2`. -/
theorem diffBase_negDepth_le (K m : ℕ) (hk : 0 < K) : (diffBase K m hk).negDepth ≤ 2 := by
  dsimp only [diffBase]; apply SFRegex.unionList_negDepth_le; intro e he
  rcases List.mem_flatMap.mp he with ⟨p, _, he2⟩
  rcases List.mem_flatMap.mp he2 with ⟨pos, _, he3⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he3; have hno := noMarkGe_negDepth_le K 1
  have hhas := hasMarkGe_negDepth_le K 1
  have hblk0 : (SFRegex.concat (bitsLen K 2) (.char (.mark ⟨0, hk⟩))).negDepth = 0 := by simp [SFRegex.negDepth]
  have hp1 : (SFRegex.pow (.concat (bitsLen K 2) (.char (.mark ⟨0, hk⟩))) p.val).negDepth = 0 := by
    have h := SFRegex.pow_negDepth (.concat (bitsLen K 2) (.char (.mark ⟨0, hk⟩))) p.val
    rw [hblk0] at h; exact Nat.eq_zero_of_le_zero h
  have hp2 : (SFRegex.pow (.concat (bitsLen K 2) (.char (.mark ⟨0, hk⟩))) (m - 1 - p.val)).negDepth = 0 := by
    have h := SFRegex.pow_negDepth (.concat (bitsLen K 2) (.char (.mark ⟨0, hk⟩))) (m - 1 - p.val)
    rw [hblk0] at h; exact Nat.eq_zero_of_le_zero h
  rcases he3 with rfl | rfl <;>
    · dsimp only [diffBaseTerm]; simp only [SFRegex.negDepth, bitAt_negDepth, hp1, hp2]; omega
/-- Single inner `diffSide` term for recursive `Diff K m (k + 1) hk`. -/
def diffSuccTerm (K k : ℕ) (hk : k + 1 < K) (pos : Fin 2) (b : Bool) : SFRegex (SM73Alpha K) :=
  let markK1 : SFRegex (SM73Alpha K) := .char (.mark ⟨k + 1, hk⟩)
  .concat (noMarkGe K (k + 1)) (.concat (bitAt K 2 pos b) (.concat markK1 (.concat (hasMarkGe K (k + 2))
          (.concat markK1 (.concat (noMarkGe K (k + 1)) (bitAt K 2 pos (!b)))))))
/-- List of inner `diffSide` clauses for recursive `Diff K m (k + 1) hk`. -/
def diffSuccList (K k : ℕ) (hk : k + 1 < K) : List (SFRegex (SM73Alpha K)) := (List.finRange 2).flatMap fun pos =>
    [diffSuccTerm K k hk pos false, diffSuccTerm K k hk pos true]
/-- Recursive star-free mismatch detector `Diff K m k hk`: compares two level-`k` address frames across a separator
  satisfying `GoodMidSep K (k + 1) mid` using a single recursive call to `Same`. -/
def Diff (K m : ℕ) : (k : ℕ) → k < K → SFRegex (SM73Alpha K)
  | 0, hk => diffBase K m hk
  | k + 1, hk =>
    let markK1 : SFRegex (SM73Alpha K) := .char (.mark ⟨k + 1, hk⟩)
    let sameK : SFRegex (SM73Alpha K) := .compl (Diff K m k (Nat.lt_of_succ_lt hk))
    let sameSide : SFRegex (SM73Alpha K) := .concat sameK (bitsLen K 2)
    let diffSide : SFRegex (SM73Alpha K) := SFRegex.unionList (diffSuccList K k hk)
    .concat (noMarkGe K (k + 2)) (.concat markK1 (.concat (SFRegex.sfInter sameSide diffSide)
          (.concat markK1 (noMarkGe K (k + 2)))))
/-- Star-free equality detector `Same K m k hk = ¬ Diff K m k hk`. -/
def Same (K m k : ℕ) (hk : k < K) : SFRegex (SM73Alpha K) := .compl (Diff K m k hk)
/-- Polynomial AST size bound for `Diff K m k hk`. -/
theorem Diff_size_le (K m k : ℕ) (hk : k < K) :
    (Diff K m k hk).size ≤ 400 * m ^ 2 + 40 * m * K + 30 * k * K + 450 * k + 400 := by
  induction k with
  | zero =>
    have h := diffBase_size_le K m hk; dsimp only [Diff]; omega
  | succ k ih =>
    have hih := ih (Nat.lt_of_succ_lt hk); have hno2 := noMarkGe_size_le K (k + 2); have hbits := bitsLen_size_le K 2
    have hmem : ∀ e ∈ diffSuccList K k hk, e.size ≤ 6 * K + 70 := by
      intro e he; dsimp only [diffSuccList] at he
      rcases List.mem_flatMap.mp he with ⟨pos, _, he2⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he2
      rcases he2 with rfl | rfl
      · have hb1 := bitAt_size_le K 2 pos false
        have hb2 := bitAt_size_le K 2 pos (!false); have hno1 := noMarkGe_size_le K (k + 1)
        have hhas := hasMarkGe_size_le K (k + 2); dsimp only [diffSuccTerm]; simp only [SFRegex.size]; omega
      · have hb1 := bitAt_size_le K 2 pos true
        have hb2 := bitAt_size_le K 2 pos (!true); have hno1 := noMarkGe_size_le K (k + 1)
        have hhas := hasMarkGe_size_le K (k + 2); dsimp only [diffSuccTerm]; simp only [SFRegex.size]; omega
    have hun := SFRegex.unionList_size_le hmem
    have hlen : (diffSuccList K k hk).length = 4 := by
      dsimp only [diffSuccList]; rw [List.length_flatMap]; simp [List.finRange_succ]
    rw [hlen] at hun; dsimp only [Diff]; simp only [SFRegex.size, SFRegex.sfInter_size]
    have hmul : 30 * (k + 1) * K = 30 * k * K + 30 * K := by simp [Nat.mul_add, Nat.add_mul]
    omega
/-- Linear negation depth bound for `Diff K m k hk`: at most `3 * k + 2`. -/
theorem Diff_negDepth_le (K m k : ℕ) (hk : k < K) : (Diff K m k hk).negDepth ≤ 3 * k + 2 := by
  induction k with
  | zero => exact diffBase_negDepth_le K m hk
  | succ k ih =>
    have hih := ih (Nat.lt_of_succ_lt hk); have hno1 := noMarkGe_negDepth_le K (k + 1)
    have hno2 := noMarkGe_negDepth_le K (k + 2); have hhas := hasMarkGe_negDepth_le K (k + 2)
    have hdiffSide : (SFRegex.unionList (diffSuccList K k hk)).negDepth ≤ 2 := by
      apply SFRegex.unionList_negDepth_le; intro e he; dsimp only [diffSuccList] at he
      rcases List.mem_flatMap.mp he with ⟨pos, _, he2⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he2
      rcases he2 with rfl | rfl <;>
        · dsimp only [diffSuccTerm]; simp only [SFRegex.negDepth, bitAt_negDepth]; omega
    dsimp only [Diff]; simp only [SFRegex.negDepth, SFRegex.sfInter_negDepth, bitsLen_negDepth]; omega
private theorem pairBits_valid (K : ℕ) (p : Bool × Bool) :
    (pairBits (K := K) p).length = 2 ∧ ∀ c ∈ pairBits (K := K) p, c = .b0 ∨ c = .b1 := by
  refine ⟨by simp [pairBits], fun c hc => ?_⟩
  simp only [pairBits, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> [cases p.1; cases p.2] <;> simp [boolSym]
/-- Exact semantic characterization of `Diff K m k hk` on valid `frame K m k` blocks separated by a `GoodMidSep K (k +
  1) sep`. -/
theorem Diff_lang_iff {K m k : ℕ} (hk : k < K) (_hm : 1 ≤ m) {leaf₁ leaf₂ : Fin (tower k m) → List (SM73Alpha K)}
    (hl₁ : ∀ i, (leaf₁ i).length = 2 ∧ ∀ c ∈ leaf₁ i, c = .b0 ∨ c = .b1)
    (hl₂ : ∀ i, (leaf₂ i).length = 2 ∧ ∀ c ∈ leaf₂ i, c = .b0 ∨ c = .b1)
    {sep : List (SM73Alpha K)} (hsep : GoodMidSep K (k + 1) sep) :
    (frame K m k hk leaf₁ ++ sep ++ frame K m k hk leaf₂) ∈ (Diff K m k hk).lang ↔ leaf₁ ≠ leaf₂ := by
  induction k generalizing sep with
  | zero =>
    have hbits₁ : ∀ i c, c ∈ leaf₁ i → c = .b0 ∨ c = .b1 := fun i c hc => (hl₁ i).2 c hc
    have hbits₂ : ∀ i c, c ∈ leaf₂ i → c = .b0 ∨ c = .b1 := fun i c hc => (hl₂ i).2 c hc
    dsimp only [Diff, diffBase]; rw [SFRegex.mem_unionList_lang]; constructor
    · rintro ⟨e, he, hw⟩
      rcases List.mem_flatMap.mp he with ⟨p, _, he2⟩
      rcases List.mem_flatMap.mp he2 with ⟨pos, _, he3⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he3
      have extract_base : ∀ (b : Bool), frame K m 0 hk leaf₁ ++ sep ++ frame K m 0 hk leaf₂ ∈
            (diffBaseTerm K m hk p pos b).lang → leaf₁ ≠ leaf₂ := by
        intro b hmem hsame; subst hsame; dsimp only [diffBaseTerm] at hmem
        simp only [SFRegex.lang, mem_langConcat, Set.mem_singleton_iff, SFRegex.pow_lang] at hmem
        rcases hmem with ⟨u0, _, rfl, ⟨up, _, hup, ⟨bL, _, hbL, ⟨um0, _, rfl, ⟨tL, _, htL,
          ⟨mH, _, hmH, ⟨hR, _, hhR, ⟨um1, _, rfl, ⟨bR, _, hbR, ⟨um2, upR, rfl, hupR, rfl⟩,
            rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hfull⟩
        obtain ⟨blksL, hblksL_len, hblksL_bits, rfl⟩ := (mem_blk0Pow_iff p.val up).mp hup
        obtain ⟨blksR, hblksR_len, hblksR_bits, rfl⟩ := (mem_blk0Pow_iff (m - 1 - p.val) upR).mp hupR
        rw [bitAt_lang] at hbL hbR
        let P := [SM73Alpha.mark ⟨0, hk⟩] ++ blksL.flatMap (fun x => x ++ [SM73Alpha.mark ⟨0, hk⟩]) ++ bL ++
          [SM73Alpha.mark ⟨0, hk⟩]
        have hP_no : ∀ c ∈ P, ∀ s : Fin K, 1 ≤ s.val → c ≠ .mark s := by
          intro c hc s hs heq; simp only [P, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with (((rfl | hcu) | hcb) | rfl)
          · have hsv : (⟨0, hk⟩ : Fin K).val = s.val := congrArg Fin.val (SM73Alpha.mark.inj heq); dsimp at hsv; omega
          · obtain ⟨x, hx, hcx⟩ := List.mem_flatMap.mp hcu
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hcx
            rcases hcx with hcx' | rfl
            · rcases (hblksL_bits x hx).2 _ hcx' with h | h <;> rw [h] at heq <;> cases heq
            · have hsv : (⟨0, hk⟩ : Fin K).val = s.val := congrArg Fin.val (SM73Alpha.mark.inj heq)
              dsimp at hsv; omega
          · rcases hbL.2.1 _ hcb with h | h <;> rw [h] at heq <;> cases heq
          · have hsv : (⟨0, hk⟩ : Fin K).val = s.val := congrArg Fin.val (SM73Alpha.mark.inj heq); dsimp at hsv; omega
        have hP_end : P.getLast? = some (.mark ⟨0, hk⟩) := by dsimp only [P]; rw [getLast?_append_singleton]
        obtain ⟨restF₁, hF₁_eq⟩ := prefix_before_markGe hsep hP_no
          (fun c hc s hs he => (noMarkGe_lang K 1 tL).mp htL s hs (he ▸ hc))
          ⟨⟨0, hk⟩, by simp, hP_end⟩
          (by simpa [P, List.append_assoc] using hfull)
        let leaf₁' : Fin m → List (SM73Alpha K) := fun r => leaf₁ r
        have hbs₁ : ∀ x ∈ (List.finRange m).map leaf₁', SM73Alpha.mark ⟨0, hk⟩ ∉ x := by
          intro x hx hm0
          rcases List.mem_map.mp hx with ⟨r, _, rfl⟩
          rcases hbits₁ _ _ hm0 with h | h <;> cases h
        have hF₁_rew : frame K m 0 hk leaf₁ = [.mark ⟨0, hk⟩] ++
            ((List.finRange m).map leaf₁').flatMap (· ++ [.mark ⟨0, hk⟩]) := by
          simp only [frame, List.flatMap_map]; rfl
        rw [hF₁_rew] at hF₁_eq
        have hdropL : blksL.flatMap (fun x => x ++ [SM73Alpha.mark ⟨0, hk⟩]) ++
            (bL ++ [SM73Alpha.mark ⟨0, hk⟩] ++ restF₁) =
            ((List.finRange m).map leaf₁').flatMap (· ++ [SM73Alpha.mark ⟨0, hk⟩]) := by
          have hF₁_eq' : [SM73Alpha.mark ⟨0, hk⟩] ++
              (((List.finRange m).map leaf₁').flatMap (· ++ [SM73Alpha.mark ⟨0, hk⟩])) =
              [SM73Alpha.mark ⟨0, hk⟩] ++ (blksL.flatMap (fun x => x ++ [SM73Alpha.mark ⟨0, hk⟩]) ++
                  (bL ++ [SM73Alpha.mark ⟨0, hk⟩] ++ restF₁)) := by
            simpa [P, List.append_assoc] using hF₁_eq
          exact (List.append_cancel_left hF₁_eq').symm
        obtain ⟨postL, hpostL_eq, hpostL_tail⟩ := delim_flatMap_drop_prefix (SM73Alpha.mark ⟨0, hk⟩)
          (fun x hx hm0 => by rcases (hblksL_bits x hx).2 _ hm0 with h | h <;> cases h)
          hbs₁ hdropL
        cases postL with
        | nil =>
          have hlen := congrArg List.length hpostL_tail; simp at hlen
        | cons bL_actual postL' =>
          simp only [List.flatMap_cons, List.append_assoc, List.singleton_append] at hpostL_tail
          have hbL_no : SM73Alpha.mark ⟨0, hk⟩ ∉ bL := by intro hm0; rcases hbL.2.1 _ hm0 with h | h <;> cases h
          have hbL_act_no : SM73Alpha.mark ⟨0, hk⟩ ∉ bL_actual := hbs₁ bL_actual (by rw [hpostL_eq]; simp)
          obtain ⟨hbL_eq, _⟩ := delim_prefix_unique (SM73Alpha.mark ⟨0, hk⟩) hbL_no hbL_act_no hpostL_tail
          have hp_leaf₁ : bL = leaf₁' p := by
            have hidx := congrArg (·[p.val]?) hpostL_eq
            have hfr : (List.finRange m)[p.val]? = some p := by
              rw [List.getElem?_eq_getElem (List.length_finRange.symm ▸ p.isLt), List.getElem_finRange]; rfl
            rw [List.getElem?_map, hfr, Option.map_some, List.getElem?_append_right (by simp [hblksL_len]),
              hblksL_len, Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hidx
            rw [hbL_eq, ← hidx]
          have hR_no : ∀ c ∈ (hR ++ [SM73Alpha.mark ⟨0, hk⟩] ++ bR ++ [SM73Alpha.mark ⟨0, hk⟩] ++
              blksR.flatMap (fun x => x ++ [SM73Alpha.mark ⟨0, hk⟩])),
              ∀ s : Fin K, 1 ≤ s.val → c ≠ .mark s := by
            intro c hc s hs heq; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with (((hcR | rfl) | hcb) | rfl) | hcu
            · exact (noMarkGe_lang K 1 hR).mp hhR s hs (heq ▸ hcR)
            · have hsv : (⟨0, hk⟩ : Fin K).val = s.val := congrArg Fin.val (SM73Alpha.mark.inj heq)
              dsimp at hsv; omega
            · rcases hbR.2.1 _ hcb with h | h <;> rw [h] at heq <;> cases heq
            · have hsv : (⟨0, hk⟩ : Fin K).val = s.val := congrArg Fin.val (SM73Alpha.mark.inj heq)
              dsimp at hsv; omega
            · obtain ⟨x, hx, hcx⟩ := List.mem_flatMap.mp hcu
              simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hcx
              rcases hcx with hcx' | rfl
              · rcases (hblksR_bits x hx).2 _ hcx' with h | h <;> rw [h] at heq <;> cases heq
              · have hsv : (⟨0, hk⟩ : Fin K).val = s.val := congrArg Fin.val (SM73Alpha.mark.inj heq)
                dsimp at hsv; omega
          have hsuf_eq : ([SM73Alpha.mark ⟨0, hk⟩] ++ blksL.flatMap (fun x => x ++ [SM73Alpha.mark ⟨0, hk⟩]) ++ bL ++
              [SM73Alpha.mark ⟨0, hk⟩] ++ tL ++ mH) ++
              (hR ++ [SM73Alpha.mark ⟨0, hk⟩] ++ bR ++ [SM73Alpha.mark ⟨0, hk⟩] ++
                blksR.flatMap (fun x => x ++ [SM73Alpha.mark ⟨0, hk⟩])) =
              frame K m 0 hk leaf₁ ++ sep ++ frame K m 0 hk leaf₁ := by
            simpa [List.append_assoc] using hfull
          obtain ⟨preF₂, hF₂_eq, _⟩ := suffix_after_markGe hsep hR_no hsuf_eq; rw [hF₁_rew] at hF₂_eq
          have hbR_no : SM73Alpha.mark ⟨0, hk⟩ ∉ bR := by intro hm0; rcases hbR.2.1 _ hm0 with h | h <;> cases h
          have hF₂_sub : (preF₂ ++ hR) ++ [SM73Alpha.mark ⟨0, hk⟩] ++ bR ++ [SM73Alpha.mark ⟨0, hk⟩] ++
              blksR.flatMap (fun x => x ++ [SM73Alpha.mark ⟨0, hk⟩]) =
              [SM73Alpha.mark ⟨0, hk⟩] ++ ((List.finRange m).map leaf₁').flatMap (· ++ [SM73Alpha.mark ⟨0, hk⟩]) := by
            simpa [List.append_assoc] using hF₂_eq.symm
          obtain ⟨preR, postR, hbs₂_eq, _, hpostR⟩ :=
            delim_split_subblock (SM73Alpha.mark ⟨0, hk⟩) hbs₁ hbR_no hF₂_sub
          have hpostR_blks := delim_flatMap_injective (SM73Alpha.mark ⟨0, hk⟩)
            (fun x hx => hbs₁ x (by rw [hbs₂_eq]; simp [hx]))
            (fun x hx hm0 => by rcases (hblksR_bits x hx).2 _ hm0 with h | h <;> cases h)
            hpostR
          have hpreR_len : preR.length = p.val := by
            have hl := congrArg List.length hbs₂_eq
            simp only [List.length_map, List.length_finRange, List.length_append,
              List.length_cons, List.length_nil, hpostR_blks, hblksR_len] at hl
            have hp := p.isLt; omega
          have hp_leaf₂ : bR = leaf₁' p := by
            have hidx := congrArg (·[p.val]?) hbs₂_eq
            have hfr : (List.finRange m)[p.val]? = some p := by
              rw [List.getElem?_eq_getElem (List.length_finRange.symm ▸ p.isLt), List.getElem_finRange]; rfl
            rw [List.getElem?_map, hfr, Option.map_some, List.append_assoc,
              List.getElem?_append_right (by omega), hpreR_len, Nat.sub_self,
              List.getElem?_append_left (by simp), List.getElem?_cons_zero,
              Option.some.injEq] at hidx
            exact hidx.symm
          rw [← hp_leaf₁] at hp_leaf₂; have hbit1 := hbL.2.2; have hbit2 := hbR.2.2
          rw [hp_leaf₂, hbit1, Option.some.injEq] at hbit2; have hbf := boolSym_injective hbit2; cases b <;> cases hbf
      rcases he3 with rfl | rfl
      · exact extract_base false hw
      · exact extract_base true hw
    · intro hne
      have hex : ∃ p : Fin m, leaf₁ p ≠ leaf₂ p := by
        by_contra hall
        push Not at hall
        exact hne (funext fun i : Fin (tower 0 m) => hall ⟨i.val, Nat.lt_of_lt_of_eq i.isLt (tower_zero m)⟩)
      obtain ⟨p, hp⟩ := hex; have hlen1 := (hl₁ p).1; have hlen2 := (hl₂ p).1
      have hdiff_pos : ∃ pos : Fin 2, (leaf₁ p)[pos.val]? ≠ (leaf₂ p)[pos.val]? := by
        by_contra hall
        push Not at hall
        apply hp; apply List.ext_getElem (by rw [hlen1, hlen2]); intro t ht1 ht2
        have := hall ⟨t, by rw [hlen1] at ht1; exact ht1⟩
        rwa [List.getElem?_eq_getElem ht1, List.getElem?_eq_getElem ht2, Option.some.injEq] at this
      obtain ⟨pos, hpos⟩ := hdiff_pos
      have hb1_mem : (leaf₁ p)[pos.val] ∈ leaf₁ p := List.getElem_mem (by rw [hlen1]; exact pos.isLt)
      have hb2_mem : (leaf₂ p)[pos.val] ∈ leaf₂ p := List.getElem_mem (by rw [hlen2]; exact pos.isLt)
      have hbool1 : ∃ b : Bool, (leaf₁ p)[pos.val] = boolSym b := by
        rcases hbits₁ p _ hb1_mem with h | h
        · exact ⟨false, by simp [boolSym, h]⟩
        · exact ⟨true, by simp [boolSym, h]⟩
      have hbool2 : ∃ b' : Bool, (leaf₂ p)[pos.val] = boolSym b' := by
        rcases hbits₂ p _ hb2_mem with h | h
        · exact ⟨false, by simp [boolSym, h]⟩
        · exact ⟨true, by simp [boolSym, h]⟩
      obtain ⟨b, hb⟩ := hbool1; obtain ⟨b', hb'⟩ := hbool2
      have hbne : b' = !b := by
        by_contra hnb
        have hbeq : b' = b := by cases b <;> cases b' <;> simp_all
        subst hbeq; apply hpos
        rw [List.getElem?_eq_getElem (by rw [hlen1]; exact pos.isLt),
          List.getElem?_eq_getElem (by rw [hlen2]; exact pos.isLt), hb, hb']
      subst hbne
      refine ⟨diffBaseTerm K m hk p pos b, List.mem_flatMap.mpr ⟨p, List.mem_finRange p,
        List.mem_flatMap.mpr ⟨pos, List.mem_finRange pos, by cases b <;> simp⟩⟩, ?_⟩
      have hsplitF : ∀ (lf : Fin (tower 0 m) → List (SM73Alpha K)), frame K m 0 hk lf = ([.mark ⟨0, hk⟩] ++
              ((List.finRange m).take p.val).flatMap (fun r : Fin m => lf r ++ [.mark ⟨0, hk⟩])) ++
            lf p ++ [.mark ⟨0, hk⟩] ++
            (((List.finRange m).drop (p.val + 1)).flatMap (fun r : Fin m => lf r ++ [.mark ⟨0, hk⟩])) := by
        intro lf
        have htake : List.finRange m = (List.finRange m).take p.val ++ [p] ++ (List.finRange m).drop (p.val + 1) := by
          have h1 := List.take_append_drop p.val (List.finRange m)
          have hdrop : (List.finRange m).drop p.val = p :: (List.finRange m).drop (p.val + 1) := by
            rw [← List.getElem_cons_drop (by simp [p.isLt])]; refine congrArg (· :: _) ?_
            exact Fin.ext (by simp [List.getElem_finRange])
          rw [hdrop, ← List.singleton_append, ← List.append_assoc] at h1; exact h1.symm
        have hrw : (List.finRange m).flatMap (fun r : Fin m => lf r ++ [.mark ⟨0, hk⟩]) =
            ((List.finRange m).take p.val).flatMap (fun r : Fin m => lf r ++ [.mark ⟨0, hk⟩]) ++
            (lf p ++ [.mark ⟨0, hk⟩]) ++
            ((List.finRange m).drop (p.val + 1)).flatMap (fun r : Fin m => lf r ++ [.mark ⟨0, hk⟩]) := by
          conv_lhs => rw [htake, List.flatMap_append, List.flatMap_append, List.flatMap_cons,
            List.flatMap_nil, List.append_nil]
        change [SM73Alpha.mark ⟨0, hk⟩] ++ (List.finRange m).flatMap (fun r : Fin m => lf r ++ [.mark ⟨0, hk⟩]) = _
        rw [hrw]; simp [List.append_assoc]
      let xs₂ := ((List.finRange m).take p.val).map (fun r : Fin m => leaf₂ r)
      obtain ⟨pre₂, hpre₂_eq, hpre₂_mem⟩ := delim_cons_flatMap_eq_append (SM73Alpha.mark ⟨0, hk⟩) xs₂
      have hxs₂_flat : ([SM73Alpha.mark ⟨0, hk⟩] ++ ((List.finRange m).take p.val).flatMap
            (fun r : Fin m => leaf₂ r ++ [.mark ⟨0, hk⟩])) =
          pre₂ ++ [.mark ⟨0, hk⟩] := by
        have hx : ((List.finRange m).take p.val).flatMap (fun r : Fin m => leaf₂ r ++ [.mark ⟨0, hk⟩]) =
            xs₂.flatMap (· ++ [.mark ⟨0, hk⟩]) := by
          simp only [xs₂, List.flatMap_map]
        rw [hx, hpre₂_eq]
      have hF₁s := hsplitF leaf₁
      have hF₂s : frame K m 0 hk leaf₂ = pre₂ ++ [.mark ⟨0, hk⟩] ++ leaf₂ p ++ [.mark ⟨0, hk⟩] ++
            (((List.finRange m).drop (p.val + 1)).flatMap (fun r : Fin m => leaf₂ r ++ [.mark ⟨0, hk⟩])) := by
        rw [hsplitF leaf₂, hxs₂_flat]
      have hsep_has : sep ∈ (hasMarkGe K 1).lang := by
        obtain ⟨_, r₁, _, tail, _, hr₁, _, hmid_eq, _⟩ := hsep; rw [hasMarkGe_lang]
        exact ⟨r₁, hr₁, by rw [hmid_eq]; simp⟩
      have htL_no : (((List.finRange m).drop (p.val + 1)).flatMap
          (fun r : Fin m => leaf₁ r ++ [.mark ⟨0, hk⟩])) ∈ (noMarkGe K 1).lang := by
        rw [noMarkGe_lang]; intro r hr hmem; obtain ⟨x, _, hcx⟩ := List.mem_flatMap.mp hmem
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hcx
        rcases hcx with hx | heqm
        · rcases hbits₁ _ _ hx with h | h <;> cases h
        · have hrv : r.val = (⟨0, hk⟩ : Fin K).val := congrArg Fin.val (SM73Alpha.mark.inj heqm); dsimp at hrv; omega
      have hpre₂_no : pre₂ ∈ (noMarkGe K 1).lang := by
        rw [noMarkGe_lang]; intro r hr hmem
        rcases hpre₂_mem _ hmem with hmk | ⟨blk, hblk, hcb⟩
        · have hrv : r.val = (⟨0, hk⟩ : Fin K).val := congrArg Fin.val (SM73Alpha.mark.inj hmk); dsimp at hrv; omega
        · rcases List.mem_map.mp hblk with ⟨r', _, rfl⟩
          rcases hbits₂ r' _ hcb with h | h <;> cases h
      have hpow_take₁ : (((List.finRange m).take p.val).flatMap (fun r : Fin m => leaf₁ r ++ [.mark ⟨0, hk⟩])) ∈
          (SFRegex.pow (.concat (bitsLen K 2) (.char (.mark ⟨0, hk⟩))) p.val).lang := by
        rw [SFRegex.pow_lang, mem_blk0Pow_iff]
        refine ⟨((List.finRange m).take p.val).map (fun r : Fin m => leaf₁ r), ?_,
          fun y hy => ?_, by rw [List.flatMap_map]⟩
        · rw [List.length_map, List.length_take, List.length_finRange]; exact Nat.min_eq_left (Nat.le_of_lt p.isLt)
        · rcases List.mem_map.mp hy with ⟨r, _, rfl⟩
          exact hl₁ _
      have hpow_drop₂ : (((List.finRange m).drop (p.val + 1)).flatMap (fun r : Fin m => leaf₂ r ++ [.mark ⟨0, hk⟩])) ∈
          (SFRegex.pow (.concat (bitsLen K 2) (.char (.mark ⟨0, hk⟩))) (m - 1 - p.val)).lang := by
        rw [SFRegex.pow_lang, mem_blk0Pow_iff]
        refine ⟨((List.finRange m).drop (p.val + 1)).map (fun r : Fin m => leaf₂ r), ?_,
          fun y hy => ?_, by rw [List.flatMap_map]⟩
        · rw [List.length_map, List.length_drop, List.length_finRange]; omega
        · rcases List.mem_map.mp hy with ⟨r, _, rfl⟩
          exact hl₂ _
      have hbL_mem : leaf₁ p ∈ (bitAt K 2 pos b).lang := by
        rw [bitAt_lang]
        exact ⟨hlen1, hbits₁ p, by rw [List.getElem?_eq_getElem (by omega), hb]⟩
      have hbR_mem : leaf₂ p ∈ (bitAt K 2 pos (!b)).lang := by
        rw [bitAt_lang]
        exact ⟨hlen2, hbits₂ p, by rw [List.getElem?_eq_getElem (by omega), hb']⟩
      have hconcat : ∀ {b0 : Bool}, leaf₁ p ∈ (bitAt K 2 pos b0).lang → leaf₂ p ∈ (bitAt K 2 pos (!b0)).lang →
          frame K m 0 hk leaf₁ ++ sep ++ frame K m 0 hk leaf₂ ∈ (diffBaseTerm K m hk p pos b0).lang := by
        intro b0 hL0 hR0; dsimp only [diffBaseTerm]; rw [hF₁s, hF₂s]
        simp only [SFRegex.lang, mem_langConcat, Set.mem_singleton_iff]
        refine ⟨[.mark ⟨0, hk⟩], _, rfl, ⟨_, _, hpow_take₁, ⟨leaf₁ p, _, hL0,
          ⟨[.mark ⟨0, hk⟩], _, rfl, ⟨_, _, htL_no, ⟨sep, _, hsep_has,
            ⟨pre₂, _, hpre₂_no, ⟨[.mark ⟨0, hk⟩], _, rfl, ⟨leaf₂ p, _, hR0,
              ⟨[.mark ⟨0, hk⟩], _, rfl, hpow_drop₂, rfl⟩,
              rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, ?_⟩
        simp [List.append_assoc]
      cases b
      · exact hconcat hbL_mem hbR_mem
      · exact hconcat hbL_mem hbR_mem
  | succ k ih =>
    have hbits₁ : ∀ i c, c ∈ leaf₁ i → c = .b0 ∨ c = .b1 := fun i c hc => (hl₁ i).2 c hc
    have hbits₂ : ∀ i c, c ∈ leaf₂ i → c = .b0 ∨ c = .b1 := fun i c hc => (hl₂ i).2 c hc
    let addrF (r : Fin (tower (k + 1) m)) : List (SM73Alpha K) :=
      frame K m k (Nat.lt_of_succ_lt hk) (fun p => pairBits (addrBits (tower k m) r.val p.val))
    have haddr_leaf : ∀ (r : Fin (tower (k + 1) m)) (p : Fin (tower k m)),
        (pairBits (K := K) (addrBits (tower k m) r.val p.val)).length = 2 ∧
          ∀ c ∈ pairBits (K := K) (addrBits (tower k m) r.val p.val), c = .b0 ∨ c = .b1 :=
      fun r p => pairBits_valid K (addrBits (tower k m) r.val p.val)
    have haddr_no : ∀ r, addrF r ∈ (noMarkGe K (k + 1)).lang :=
      fun r => frame_mem_noMarkGe_succ (Nat.lt_of_succ_lt hk) (fun p c hc => (haddr_leaf r p).2 c hc)
    have hF_rew : ∀ (lf : Fin (tower (k + 1) m) → List (SM73Alpha K)), (∀ i c, c ∈ lf i → c = .b0 ∨ c = .b1) →
        ∃ bs : List (List (SM73Alpha K)), bs = (List.finRange (tower (k + 1) m)).map (fun r => addrF r ++ lf r) ∧
          (∀ b ∈ bs, SM73Alpha.mark ⟨k + 1, hk⟩ ∉ b) ∧
          frame K m (k + 1) hk lf = [.mark ⟨k + 1, hk⟩] ++ bs.flatMap (· ++ [.mark ⟨k + 1, hk⟩]) := by
      intro lf hlf; refine ⟨_, rfl, fun b hb hm => ?_, ?_⟩
      · rcases List.mem_map.mp hb with ⟨r, _, rfl⟩
        rcases List.mem_append.mp hm with hmA | hmL
        · exact (noMarkGe_lang K (k + 1) (addrF r)).mp (haddr_no r) ⟨k + 1, hk⟩ (le_refl _) hmA
        · rcases hlf r _ hmL with h | h <;> cases h
      · simp only [frame]; rw [List.flatMap_map]
    dsimp only [Diff]; constructor
    · intro hw hsame; subst hsame
      simp only [SFRegex.lang, mem_langConcat, Set.mem_singleton_iff, SFRegex.sfInter_lang,
        Set.mem_inter_iff, Set.mem_compl_iff] at hw
      rcases hw with ⟨uL, _, huL, ⟨um1, _, rfl, ⟨x, _, ⟨hx_same, hx_diff⟩,
        ⟨um2, uR, rfl, huR, rfl⟩, rfl⟩, rfl⟩, hfull⟩
      rw [SFRegex.mem_unionList_lang] at hx_diff
      rcases hx_diff with ⟨e, he, hxe⟩
      dsimp only [diffSuccList] at he
      rcases List.mem_flatMap.mp he with ⟨pos, _, he2⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he2
      have extract_succ : ∀ (b : Bool), x ∈ (diffSuccTerm K k hk pos b).lang → False := by
        intro b hxd; dsimp only [diffSuccTerm] at hxd
        simp only [SFRegex.lang, mem_langConcat, Set.mem_singleton_iff] at hxd
        rcases hxd with ⟨A₁, _, hA₁, ⟨b₁, _, hb₁, ⟨m1, _, rfl, ⟨mid_x, _, hmid_x,
          ⟨m2, _, rfl, ⟨A₂, b₂, hA₂, hb₂, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
        rw [bitAt_lang] at hb₁ hb₂
        have hP_no : ∀ c ∈ (uL ++ [.mark ⟨k + 1, hk⟩] ++ A₁ ++ b₁ ++ [.mark ⟨k + 1, hk⟩]),
            ∀ s : Fin K, k + 2 ≤ s.val → c ≠ .mark s := by
          intro c hc s hs heq; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with ((((hcL | rfl) | hcA) | hcb) | rfl)
          · exact (noMarkGe_lang K (k + 2) uL).mp huL s hs (heq ▸ hcL)
          · have hsv : (⟨k + 1, hk⟩ : Fin K).val = s.val := congrArg Fin.val (SM73Alpha.mark.inj heq)
            dsimp at hsv; omega
          · exact (noMarkGe_lang K (k + 1) A₁).mp hA₁ s (by omega) (heq ▸ hcA)
          · rcases hb₁.2.1 _ hcb with h | h <;> rw [h] at heq <;> cases heq
          · have hsv : (⟨k + 1, hk⟩ : Fin K).val = s.val := congrArg Fin.val (SM73Alpha.mark.inj heq)
            dsimp at hsv; omega
        have hP_end : (uL ++ [SM73Alpha.mark ⟨k + 1, hk⟩] ++ A₁ ++ b₁ ++ [SM73Alpha.mark ⟨k + 1, hk⟩]).getLast? =
            some (SM73Alpha.mark ⟨k + 1, hk⟩) := by
          rw [getLast?_append_singleton]
        have hpre_eq : (uL ++ [.mark ⟨k + 1, hk⟩] ++ A₁ ++ b₁ ++ [.mark ⟨k + 1, hk⟩]) ++ [] ++
            (mid_x ++ [.mark ⟨k + 1, hk⟩] ++ A₂ ++ b₂ ++ [.mark ⟨k + 1, hk⟩] ++ uR) =
            frame K m (k + 1) hk leaf₁ ++ sep ++ frame K m (k + 1) hk leaf₁ := by
          simpa [List.append_assoc] using hfull
        obtain ⟨restF₁, hF₁_eq⟩ := prefix_before_markGe hsep hP_no (tL := [])
          (fun _ hx => False.elim (List.not_mem_nil hx))
          ⟨⟨k + 1, hk⟩, by simp, hP_end⟩ hpre_eq
        obtain ⟨bs₁, hbs₁_def, hbs₁_no, hF₁_rew⟩ := hF_rew leaf₁ hbits₁; rw [hF₁_rew] at hF₁_eq
        have hAb₁_no : SM73Alpha.mark ⟨k + 1, hk⟩ ∉ A₁ ++ b₁ := by
          intro hm
          rcases List.mem_append.mp hm with hmA | hmb
          · exact (noMarkGe_lang K (k + 1) A₁).mp hA₁ ⟨k + 1, hk⟩ (le_refl _) hmA
          · rcases hb₁.2.1 _ hmb with h | h <;> cases h
        have hF₁_sub : uL ++ [SM73Alpha.mark ⟨k + 1, hk⟩] ++ (A₁ ++ b₁) ++ [SM73Alpha.mark ⟨k + 1, hk⟩] ++ restF₁ =
            [SM73Alpha.mark ⟨k + 1, hk⟩] ++ bs₁.flatMap (· ++ [SM73Alpha.mark ⟨k + 1, hk⟩]) := by
          simpa [List.append_assoc] using hF₁_eq.symm
        obtain ⟨pre₁, post₁, hbs₁_split, _, _⟩ := delim_split_subblock (SM73Alpha.mark ⟨k + 1, hk⟩)
          hbs₁_no hAb₁_no hF₁_sub
        let idxL := pre₁.length
        have hidxL_lt : idxL < tower (k + 1) m := by
          have hl := congrArg List.length hbs₁_split; rw [hbs₁_def, List.length_map, List.length_finRange] at hl
          simp only [List.length_append, List.length_cons, List.length_nil] at hl; omega
        let rL : Fin (tower (k + 1) m) := ⟨idxL, hidxL_lt⟩
        have hblkL : A₁ ++ b₁ = addrF rL ++ leaf₁ rL := by
          have hidx := congrArg (·[idxL]?) hbs₁_split
          have hfr : (List.finRange (tower (k + 1) m))[idxL]? = some rL := by
            rw [List.getElem?_eq_getElem (List.length_finRange.symm ▸ hidxL_lt), List.getElem_finRange]; rfl
          rw [hbs₁_def, List.getElem?_map, hfr, Option.map_some, List.append_assoc,
            List.getElem?_append_right (le_refl _), Nat.sub_self,
            List.getElem?_append_left (by simp), List.getElem?_cons_zero,
            Option.some.injEq] at hidx
          exact hidx.symm
        have hlen_bL : b₁.length = (leaf₁ rL).length := by rw [hb₁.1, (hl₁ rL).1]
        have hA₁_eq : A₁ = addrF rL := by
          have hrev := congrArg List.reverse hblkL; rw [List.reverse_append, List.reverse_append] at hrev
          have h1 := congrArg (List.drop b₁.length) hrev
          rw [List.drop_left' (by simp [List.length_reverse]),
            List.drop_left' (by simp [List.length_reverse, hlen_bL])] at h1
          exact List.reverse_injective h1
        have hb₁_eq : b₁ = leaf₁ rL := by rw [hA₁_eq] at hblkL; exact List.append_cancel_left hblkL
        have hQ_no : ∀ c ∈ ([.mark ⟨k + 1, hk⟩] ++ A₂ ++ b₂ ++ [.mark ⟨k + 1, hk⟩] ++ uR),
            ∀ s : Fin K, k + 2 ≤ s.val → c ≠ .mark s := by
          intro c hc s hs heq; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with ((((rfl | hcA) | hcb) | rfl) | hcR)
          · have hsv : (⟨k + 1, hk⟩ : Fin K).val = s.val := congrArg Fin.val (SM73Alpha.mark.inj heq)
            dsimp at hsv; omega
          · exact (noMarkGe_lang K (k + 1) A₂).mp hA₂ s (by omega) (heq ▸ hcA)
          · rcases hb₂.2.1 _ hcb with h | h <;> rw [h] at heq <;> cases heq
          · have hsv : (⟨k + 1, hk⟩ : Fin K).val = s.val := congrArg Fin.val (SM73Alpha.mark.inj heq)
            dsimp at hsv; omega
          · exact (noMarkGe_lang K (k + 2) uR).mp huR s hs (heq ▸ hcR)
        have hsuf_eq : (uL ++ [.mark ⟨k + 1, hk⟩] ++ A₁ ++ b₁ ++ [.mark ⟨k + 1, hk⟩] ++ mid_x) ++
            ([.mark ⟨k + 1, hk⟩] ++ A₂ ++ b₂ ++ [.mark ⟨k + 1, hk⟩] ++ uR) =
            frame K m (k + 1) hk leaf₁ ++ sep ++ frame K m (k + 1) hk leaf₁ := by
          simpa [List.append_assoc] using hfull
        obtain ⟨preF₂, hF₂_eq, _⟩ := suffix_after_markGe hsep hQ_no hsuf_eq; rw [hF₁_rew] at hF₂_eq
        have hAb₂_no : SM73Alpha.mark ⟨k + 1, hk⟩ ∉ A₂ ++ b₂ := by
          intro hm
          rcases List.mem_append.mp hm with hmA | hmb
          · exact (noMarkGe_lang K (k + 1) A₂).mp hA₂ ⟨k + 1, hk⟩ (le_refl _) hmA
          · rcases hb₂.2.1 _ hmb with h | h <;> cases h
        have hF₂_sub : preF₂ ++ [SM73Alpha.mark ⟨k + 1, hk⟩] ++ (A₂ ++ b₂) ++ [SM73Alpha.mark ⟨k + 1, hk⟩] ++ uR =
            [SM73Alpha.mark ⟨k + 1, hk⟩] ++ bs₁.flatMap (· ++ [SM73Alpha.mark ⟨k + 1, hk⟩]) := by
          simpa [List.append_assoc] using hF₂_eq.symm
        obtain ⟨pre₂, post₂, hbs₂_split, _, _⟩ := delim_split_subblock (SM73Alpha.mark ⟨k + 1, hk⟩)
          hbs₁_no hAb₂_no hF₂_sub
        let idxR := pre₂.length
        have hidxR_lt : idxR < tower (k + 1) m := by
          have hl := congrArg List.length hbs₂_split; rw [hbs₁_def, List.length_map, List.length_finRange] at hl
          simp only [List.length_append, List.length_cons, List.length_nil] at hl; omega
        let rR : Fin (tower (k + 1) m) := ⟨idxR, hidxR_lt⟩
        have hblkR : A₂ ++ b₂ = addrF rR ++ leaf₁ rR := by
          have hidx := congrArg (·[idxR]?) hbs₂_split
          have hfr : (List.finRange (tower (k + 1) m))[idxR]? = some rR := by
            rw [List.getElem?_eq_getElem (List.length_finRange.symm ▸ hidxR_lt), List.getElem_finRange]; rfl
          rw [hbs₁_def, List.getElem?_map, hfr, Option.map_some, List.append_assoc,
            List.getElem?_append_right (le_refl _), Nat.sub_self,
            List.getElem?_append_left (by simp), List.getElem?_cons_zero,
            Option.some.injEq] at hidx
          exact hidx.symm
        have hlen_bR : b₂.length = (leaf₁ rR).length := by rw [hb₂.1, (hl₁ rR).1]
        have hA₂_eq : A₂ = addrF rR := by
          have hrev := congrArg List.reverse hblkR; rw [List.reverse_append, List.reverse_append] at hrev
          have h1 := congrArg (List.drop b₂.length) hrev
          rw [List.drop_left' (by simp [List.length_reverse]),
            List.drop_left' (by simp [List.length_reverse, hlen_bR])] at h1
          exact List.reverse_injective h1
        have hb₂_eq : b₂ = leaf₁ rR := by rw [hA₂_eq] at hblkR; exact List.append_cancel_left hblkR
        simp only [bitsLen_lang] at hx_same
        rcases hx_same with ⟨ws, w2, hws, hw2, hx_eq⟩
        have hw2_len : w2.length = b₂.length := by rw [hw2.1, hb₂.1]
        have hws_eq : ws = A₁ ++ (b₁ ++ [.mark ⟨k + 1, hk⟩] ++ mid_x ++ [.mark ⟨k + 1, hk⟩]) ++ A₂ := by
          have hrev := congrArg List.reverse (by simpa [List.append_assoc] using hx_eq :
            ws ++ w2 = (A₁ ++ (b₁ ++ [.mark ⟨k + 1, hk⟩] ++ mid_x ++ [.mark ⟨k + 1, hk⟩]) ++ A₂) ++ b₂)
          rw [List.reverse_append, List.reverse_append] at hrev; have h1 := congrArg (List.drop w2.length) hrev
          rw [List.drop_left' (by simp [List.length_reverse]),
            List.drop_left' (by simp [List.length_reverse, hw2_len])] at h1
          exact List.reverse_injective h1
        have hmid_good : GoodMidSep K (k + 1) (b₁ ++ [.mark ⟨k + 1, hk⟩] ++ mid_x ++ [.mark ⟨k + 1, hk⟩]) := by
          refine ⟨b₁, ⟨k + 1, hk⟩, ⟨k + 1, hk⟩, mid_x ++ [.mark ⟨k + 1, hk⟩], hb₁.2.1,
            le_refl _, le_refl _, by simp [List.append_assoc], ?_⟩
          simpa [List.append_assoc] using getLast?_append_singleton (b₁ ++ [SM73Alpha.mark ⟨k + 1, hk⟩] ++ mid_x)
              (SM73Alpha.mark ⟨k + 1, hk⟩)
        rw [hws_eq, hA₁_eq, hA₂_eq] at hws
        have hih := (ih (by omega) (haddr_leaf rL) (haddr_leaf rR) hmid_good).not.mp hws
        have haddr_eq : ∀ p : Fin (tower k m), pairBits (K := K) (addrBits (tower k m) rL.val p.val) =
              pairBits (K := K) (addrBits (tower k m) rR.val p.val) := by
          by_contra hne_addr; apply hih; intro heq_fn; apply hne_addr; intro p; exact congrFun heq_fn p
        have hr_eq : rL = rR := by
          apply Fin.ext; apply eq_of_testBit_lt rL.isLt rR.isLt; intro p hp
          have hp_eq := pairBits_injective (haddr_eq ⟨p, hp⟩); exact congrArg Prod.fst hp_eq
        have hb_eq : b₁ = b₂ := by rw [hb₁_eq, hb₂_eq, hr_eq]
        have hbt1 := hb₁.2.2; have hbt2 := hb₂.2.2; rw [← hb_eq, hbt1, Option.some.injEq] at hbt2
        have := boolSym_injective hbt2; cases b <;> cases this
      rcases he2 with rfl | rfl
      · exact extract_succ false hxe
      · exact extract_succ true hxe
    · intro hne
      have hex : ∃ p : Fin (tower (k + 1) m), leaf₁ p ≠ leaf₂ p := by
        by_contra hall
        push Not at hall
        exact hne (funext hall)
      obtain ⟨p, hp⟩ := hex; have hlen1 := (hl₁ p).1; have hlen2 := (hl₂ p).1
      have hdiff_pos : ∃ pos : Fin 2, (leaf₁ p)[pos.val]? ≠ (leaf₂ p)[pos.val]? := by
        by_contra hall
        push Not at hall
        apply hp; apply List.ext_getElem (by rw [hlen1, hlen2]); intro t ht1 ht2
        have := hall ⟨t, by rw [hlen1] at ht1; exact ht1⟩
        rwa [List.getElem?_eq_getElem ht1, List.getElem?_eq_getElem ht2, Option.some.injEq] at this
      obtain ⟨pos, hpos⟩ := hdiff_pos
      have hb1_mem : (leaf₁ p)[pos.val] ∈ leaf₁ p := List.getElem_mem (by rw [hlen1]; exact pos.isLt)
      have hb2_mem : (leaf₂ p)[pos.val] ∈ leaf₂ p := List.getElem_mem (by rw [hlen2]; exact pos.isLt)
      have hbool1 : ∃ b : Bool, (leaf₁ p)[pos.val] = boolSym b := by
        rcases hbits₁ p _ hb1_mem with h | h
        · exact ⟨false, by simp [boolSym, h]⟩
        · exact ⟨true, by simp [boolSym, h]⟩
      have hbool2 : ∃ b' : Bool, (leaf₂ p)[pos.val] = boolSym b' := by
        rcases hbits₂ p _ hb2_mem with h | h
        · exact ⟨false, by simp [boolSym, h]⟩
        · exact ⟨true, by simp [boolSym, h]⟩
      obtain ⟨b, hb⟩ := hbool1; obtain ⟨b', hb'⟩ := hbool2
      have hbne : b' = !b := by
        by_contra hnb
        have hbeq : b' = b := by cases b <;> cases b' <;> simp_all
        subst hbeq; apply hpos
        rw [List.getElem?_eq_getElem (by rw [hlen1]; exact pos.isLt),
          List.getElem?_eq_getElem (by rw [hlen2]; exact pos.isLt), hb, hb']
      subst hbne; let M := tower (k + 1) m
      have hsplitF : ∀ (lf : Fin M → List (SM73Alpha K)), frame K m (k + 1) hk lf = ([.mark ⟨k + 1, hk⟩] ++
              ((List.finRange M).take p.val).flatMap (fun r => addrF r ++ lf r ++ [.mark ⟨k + 1, hk⟩])) ++
            (addrF p ++ lf p) ++ [.mark ⟨k + 1, hk⟩] ++
            (((List.finRange M).drop (p.val + 1)).flatMap (fun r => addrF r ++ lf r ++ [.mark ⟨k + 1, hk⟩])) := by
        intro lf
        have htake : List.finRange M = (List.finRange M).take p.val ++ [p] ++ (List.finRange M).drop (p.val + 1) := by
          have h1 := List.take_append_drop p.val (List.finRange M)
          have hdrop : (List.finRange M).drop p.val = p :: (List.finRange M).drop (p.val + 1) := by
            rw [← List.getElem_cons_drop (List.length_finRange.symm ▸ p.isLt)]; refine congrArg (· :: _) ?_
            exact Fin.ext (by simp [List.getElem_finRange])
          rw [hdrop, ← List.singleton_append, ← List.append_assoc] at h1; exact h1.symm
        have hrw : (List.finRange M).flatMap (fun r => addrF r ++ lf r ++ [.mark ⟨k + 1, hk⟩]) =
            ((List.finRange M).take p.val).flatMap (fun r => addrF r ++ lf r ++ [.mark ⟨k + 1, hk⟩]) ++
            (addrF p ++ lf p ++ [.mark ⟨k + 1, hk⟩]) ++
            ((List.finRange M).drop (p.val + 1)).flatMap (fun r => addrF r ++ lf r ++ [.mark ⟨k + 1, hk⟩]) := by
          conv_lhs => rw [htake, List.flatMap_append, List.flatMap_append, List.flatMap_cons,
            List.flatMap_nil, List.append_nil]
        change [SM73Alpha.mark ⟨k + 1, hk⟩] ++
            (List.finRange M).flatMap (fun r => addrF r ++ lf r ++ [.mark ⟨k + 1, hk⟩]) = _
        rw [hrw]; simp [List.append_assoc]
      let blkF (lf : Fin M → List (SM73Alpha K)) (r : Fin M) := addrF r ++ lf r
      let xs₁ := ((List.finRange M).take p.val).map (blkF leaf₁)
      let xs₂ := ((List.finRange M).take p.val).map (blkF leaf₂)
      obtain ⟨pre₁, hpre₁_eq, hpre₁_mem⟩ := delim_cons_flatMap_eq_append (.mark ⟨k + 1, hk⟩) xs₁
      obtain ⟨pre₂, hpre₂_eq, hpre₂_mem⟩ := delim_cons_flatMap_eq_append (.mark ⟨k + 1, hk⟩) xs₂
      let post₁ := ((List.finRange M).drop (p.val + 1)).flatMap (fun r => addrF r ++ leaf₁ r ++ [.mark ⟨k + 1, hk⟩])
      let post₂ := ((List.finRange M).drop (p.val + 1)).flatMap (fun r => addrF r ++ leaf₂ r ++ [.mark ⟨k + 1, hk⟩])
      have hF₁_full : frame K m (k + 1) hk leaf₁ =
          pre₁ ++ [.mark ⟨k + 1, hk⟩] ++ (addrF p ++ leaf₁ p) ++ [.mark ⟨k + 1, hk⟩] ++ post₁ := by
        rw [hsplitF leaf₁]
        have hm1 : ((List.finRange M).take p.val).flatMap (fun r => addrF r ++ leaf₁ r ++ [.mark ⟨k + 1, hk⟩]) =
            xs₁.flatMap (· ++ [.mark ⟨k + 1, hk⟩]) := by
          simp only [xs₁, List.flatMap_map, blkF]; rfl
        rw [hm1, hpre₁_eq]
      have hF₂_full : frame K m (k + 1) hk leaf₂ =
          pre₂ ++ [.mark ⟨k + 1, hk⟩] ++ (addrF p ++ leaf₂ p) ++ [.mark ⟨k + 1, hk⟩] ++ post₂ := by
        rw [hsplitF leaf₂]
        have hm2 : ((List.finRange M).take p.val).flatMap (fun r => addrF r ++ leaf₂ r ++ [.mark ⟨k + 1, hk⟩]) =
            xs₂.flatMap (· ++ [.mark ⟨k + 1, hk⟩]) := by
          simp only [xs₂, List.flatMap_map, blkF]; rfl
        rw [hm2, hpre₂_eq]
      have hno_flat : ∀ (lf : Fin M → List (SM73Alpha K)), (∀ i c, c ∈ lf i → c = .b0 ∨ c = .b1) →
          ∀ (rs : List (Fin M)), (rs.flatMap (fun r => addrF r ++ lf r ++ [.mark ⟨k + 1, hk⟩])) ∈
              (noMarkGe K (k + 2)).lang := by
        intro lf hlf rs; rw [noMarkGe_lang]; intro s hs hmem; obtain ⟨r, _, hcr⟩ := List.mem_flatMap.mp hmem
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hcr
        rcases hcr with (hcA | hcl) | heqm
        · exact (noMarkGe_lang K (k + 1) (addrF r)).mp (haddr_no r) s (by omega) hcA
        · rcases hlf r _ hcl with h | h <;> cases h
        · have hsv := congrArg Fin.val (SM73Alpha.mark.inj heqm); dsimp at hsv; omega
      have hno_pre₁ : pre₁ ∈ (noMarkGe K (k + 2)).lang := by
        rw [noMarkGe_lang]; intro s hs hmem
        rcases hpre₁_mem _ hmem with heqm | ⟨blk, hblk, hcb⟩
        · have hsv := congrArg Fin.val (SM73Alpha.mark.inj heqm); dsimp at hsv; omega
        · rcases List.mem_map.mp hblk with ⟨r, _, rfl⟩
          rcases List.mem_append.mp hcb with hcA | hcl
          · exact (noMarkGe_lang K (k + 1) (addrF r)).mp (haddr_no r) s (by omega) hcA
          · rcases hbits₁ r _ hcl with h | h <;> cases h
      have hno_post₂ : post₂ ∈ (noMarkGe K (k + 2)).lang := hno_flat leaf₂ hbits₂ _
      have hmid_x_has : (post₁ ++ sep ++ pre₂) ∈ (hasMarkGe K (k + 2)).lang := by
        obtain ⟨_, r₁, _, tail, _, hr₁, _, hmid_eq, _⟩ := hsep; rw [hasMarkGe_lang]
        exact ⟨r₁, hr₁, by rw [hmid_eq]; simp⟩
      have hbL_mem : leaf₁ p ∈ (bitAt K 2 pos b).lang := by
        rw [bitAt_lang]
        exact ⟨hlen1, hbits₁ p, by rw [List.getElem?_eq_getElem (by rw [hlen1]; exact pos.isLt), hb]⟩
      have hbR_mem : leaf₂ p ∈ (bitAt K 2 pos (!b)).lang := by
        rw [bitAt_lang]
        exact ⟨hlen2, hbits₂ p, by rw [List.getElem?_eq_getElem (by rw [hlen2]; exact pos.isLt), hb']⟩
      let mid_x := post₁ ++ sep ++ pre₂
      let x := addrF p ++ leaf₁ p ++ [.mark ⟨k + 1, hk⟩] ++ mid_x ++ [.mark ⟨k + 1, hk⟩] ++ addrF p ++ leaf₂ p
      have hx_diff : x ∈ (SFRegex.unionList (diffSuccList K k hk)).lang := by
        rw [SFRegex.mem_unionList_lang]; refine ⟨diffSuccTerm K k hk pos b, ?_, ?_⟩
        · dsimp only [diffSuccList]
          exact List.mem_flatMap.mpr ⟨pos, List.mem_finRange pos, by cases b <;> simp⟩
        · have hx_concat : ∀ {b0 : Bool}, leaf₁ p ∈ (bitAt K 2 pos b0).lang →
              leaf₂ p ∈ (bitAt K 2 pos (!b0)).lang →
              x ∈ (diffSuccTerm K k hk pos b0).lang := by
            intro b0 hL0 hR0; dsimp only [diffSuccTerm]
            simp only [SFRegex.lang, mem_langConcat, Set.mem_singleton_iff]
            exact ⟨addrF p, _, haddr_no p, ⟨leaf₁ p, _, hL0, ⟨[.mark ⟨k + 1, hk⟩], _, rfl, ⟨mid_x, _, hmid_x_has,
                    ⟨[.mark ⟨k + 1, hk⟩], _, rfl, ⟨addrF p, leaf₂ p, haddr_no p, hR0, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩,
              by simp [x, List.append_assoc]⟩
          cases b
          · exact hx_concat hbL_mem hbR_mem
          · exact hx_concat hbL_mem hbR_mem
      have hx_same : x ∈ (SFRegex.concat (.compl (Diff K m k (Nat.lt_of_succ_lt hk))) (bitsLen K 2)).lang := by
        simp only [SFRegex.lang, mem_langConcat, Set.mem_compl_iff, bitsLen_lang]
        refine ⟨addrF p ++ (leaf₁ p ++ [.mark ⟨k + 1, hk⟩] ++ mid_x ++ [.mark ⟨k + 1, hk⟩]) ++ addrF p,
          leaf₂ p, ?_, ⟨hlen2, hbits₂ p⟩, by simp [x, List.append_assoc]⟩
        have hmid_good : GoodMidSep K (k + 1) (leaf₁ p ++ [.mark ⟨k + 1, hk⟩] ++ mid_x ++ [.mark ⟨k + 1, hk⟩]) :=
          ⟨leaf₁ p, ⟨k + 1, hk⟩, ⟨k + 1, hk⟩, mid_x ++ [.mark ⟨k + 1, hk⟩], hbits₁ p,
            le_refl _, le_refl _, by simp [List.append_assoc],
            by simpa [List.append_assoc] using
              getLast?_append_singleton (leaf₁ p ++ [SM73Alpha.mark ⟨k + 1, hk⟩] ++ mid_x)
                (SM73Alpha.mark ⟨k + 1, hk⟩)⟩
        rw [ih (Nat.lt_of_succ_lt hk) (haddr_leaf p) (haddr_leaf p) hmid_good]; exact not_not.mpr rfl
      simp only [SFRegex.lang, mem_langConcat, Set.mem_singleton_iff, SFRegex.sfInter_lang, Set.mem_inter_iff]
      refine ⟨pre₁, _, hno_pre₁, ⟨[.mark ⟨k + 1, hk⟩], _, rfl, ⟨x, _, ⟨hx_same, hx_diff⟩,
            ⟨[.mark ⟨k + 1, hk⟩], post₂, rfl, hno_post₂, rfl⟩, rfl⟩, rfl⟩, ?_⟩
      rw [hF₁_full, hF₂_full]; simp [x, mid_x, List.append_assoc]
/-- Exact semantic characterization of `Same K m k hk` on valid `frame K m k` blocks separated by a `GoodMidSep K (k +
  1) sep`. -/
theorem Same_lang_iff {K m k : ℕ} (hk : k < K) (hm : 1 ≤ m) {leaf₁ leaf₂ : Fin (tower k m) → List (SM73Alpha K)}
    (hl₁ : ∀ i, (leaf₁ i).length = 2 ∧ ∀ c ∈ leaf₁ i, c = .b0 ∨ c = .b1)
    (hl₂ : ∀ i, (leaf₂ i).length = 2 ∧ ∀ c ∈ leaf₂ i, c = .b0 ∨ c = .b1)
    {sep : List (SM73Alpha K)} (hsep : GoodMidSep K (k + 1) sep) :
    (frame K m k hk leaf₁ ++ sep ++ frame K m k hk leaf₂) ∈ (Same K m k hk).lang ↔ leaf₁ = leaf₂ := by
  simp only [Same, SFRegex.lang, Set.mem_compl_iff, Diff_lang_iff hk hm hl₁ hl₂ hsep, not_not]

/-! ## Section 3: Linear-Depth `badFrameRegex`, Yardstick Characterization & Succinctness -/
/-- Bitwise increment identity: `(n + 1).testBit p = xor (n.testBit p) (carryBit n p)`. -/
theorem testBit_succ_eq_xor (n p : ℕ) : (n + 1).testBit p = xor (n.testBit p) (carryBit n p) := by
  induction p generalizing n with
  | zero =>
    simp only [carryBit_zero, Bool.xor_true, Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
    · have hm : (n + 1) % 2 = 1 := by omega
      simp [h0, hm]
    · have hm : (n + 1) % 2 = 0 := by omega
      simp [h1, hm]
  | succ p ih =>
    have hcarry : carryBit n (p + 1) = (n.testBit 0 && carryBit (n / 2) p) := by
      rw [Bool.eq_iff_iff, carryBit_iff, Bool.and_eq_true, carryBit_iff]; constructor
      · intro h
        exact ⟨h 0 (Nat.succ_pos _), fun q hq => by
          simpa [Nat.testBit_succ] using h (q + 1) (Nat.succ_lt_succ hq)⟩
      · rintro ⟨h0, hrest⟩ q hq
        cases q with
        | zero => exact h0
        | succ q => simpa [Nat.testBit_succ] using hrest q (Nat.lt_of_succ_lt_succ hq)
    rw [hcarry, Nat.testBit_succ, Nat.testBit_succ]
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
    · have hb0 : n.testBit 0 = false := by simp [Nat.testBit_zero, h0]
      have hdiv : (n + 1) / 2 = n / 2 := by omega
      rw [hb0, Bool.false_and, Bool.xor_false, hdiv]
    · have hb0 : n.testBit 0 = true := by simp [Nat.testBit_zero, h1]
      have hdiv : (n + 1) / 2 = n / 2 + 1 := by omega
      rw [hb0, Bool.true_and, hdiv]; exact ih (n / 2)
/-- Size of `pairRegex K b c` is `3`. -/
@[simp] theorem pairRegex_size (K : ℕ) (b c : Bool) : (pairRegex K b c).size = 3 := by
  simp [pairRegex, pairBits, SFRegex.exactWord, SFRegex.size]
/-- Negation depth of `pairRegex K b c` is `0`. -/
@[simp] theorem pairRegex_negDepth (K : ℕ) (b c : Bool) : (pairRegex K b c).negDepth = 0 := by
  simp [pairRegex]
/-- Language of `pairRegex K b c` is `{pairBits (b, c)}`. -/
@[simp] theorem pairRegex_lang (K : ℕ) (b c : Bool) :
    (pairRegex K b c).lang = ({pairBits (b, c)} : Set (List (SM73Alpha K))) := by
  simp [pairRegex]
private theorem sfUnionList_size_sum_le {α : Type*} (es : List (SFRegex α)) :
    (SFRegex.unionList es).size ≤ (es.map SFRegex.size).sum + es.length + 1 := by
  induction es with
  | nil => simp [SFRegex.unionList, SFRegex.size]
  | cons e es ih =>
    cases es with
    | nil => simp [SFRegex.unionList]; omega
    | cons e' es' =>
      simp only [SFRegex.unionList, SFRegex.size, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢; omega
/-- Base `k = 0` invalid-frame detector (`m ≥ 1` blocks of `wLeaf` bits, rejecting `badLeaf`). -/
def badFrameBase (K m : ℕ) (hk : 0 < K) (wLeaf : ℕ) (badLeaf : SFRegex (SM73Alpha K)) : SFRegex (SM73Alpha K) :=
  let mark0 : SFRegex (SM73Alpha K) := .char (.mark ⟨0, hk⟩)
  let badShape : SFRegex (SM73Alpha K) := .compl (.concat mark0 (SFRegex.pow (.concat (bitsLen K wLeaf) mark0) m))
  let badSomeLeaf : SFRegex (SM73Alpha K) := .concat SFRegex.sigmaStar (.concat mark0
        (.concat (SFRegex.sfInter (bitsLen K wLeaf) badLeaf) (.concat mark0 SFRegex.sigmaStar)))
  .union badShape badSomeLeaf
/-- Carry-step mismatch detector for `badFrameRegex`. -/
def bfCarryStepTerm (K k' : ℕ) (hk : k' + 1 < K) (b c : Bool) : SFRegex (SM73Alpha K) :=
  let markK : SFRegex (SM73Alpha K) := .char (.mark ⟨k', Nat.lt_of_succ_lt hk⟩)
  .concat SFRegex.sigmaStar (.concat (pairRegex K b c) (.concat markK (.concat (noMarkGe K k')
          (.concat (bitAt K 2 ⟨1, by decide⟩ (!(b && c))) (.concat markK SFRegex.sigmaStar)))))
/-- All 4 carry-step mismatch clauses `(b, c) ∈ Bool × Bool`. -/
def bfCarryStepList (K k' : ℕ) (hk : k' + 1 < K) : List (SFRegex (SM73Alpha K)) :=
  [bfCarryStepTerm K k' hk false false, bfCarryStepTerm K k' hk false true,
   bfCarryStepTerm K k' hk true false, bfCarryStepTerm K k' hk true true]
/-- Level `k = 1` (`k' = 0`) single increment-mismatch clause at position `q : Fin m`. -/
def bfIncZeroTerm (K m : ℕ) (hk : 1 < K) (wLeaf : ℕ) (q : Fin m) (b c : Bool) : SFRegex (SM73Alpha K) :=
  let mark1 : SFRegex (SM73Alpha K) := .char (.mark ⟨1, hk⟩)
  let mark0 : SFRegex (SM73Alpha K) := .char (.mark ⟨0, Nat.lt_of_succ_lt hk⟩)
  let blk0 : SFRegex (SM73Alpha K) := .concat (bitsLen K 2) mark0
  .concat SFRegex.sigmaStar (.concat mark1 (.concat mark0 (.concat (SFRegex.pow blk0 q.val)
          (.concat (pairRegex K b c) (.concat mark0 (.concat (SFRegex.pow blk0 (m - 1 - q.val))
                (.concat (bitsLen K wLeaf) (.concat mark1 (.concat mark0 (.concat (SFRegex.pow blk0 q.val)
                        (.concat (bitAt K 2 ⟨0, by decide⟩ (!(xor b c))) (.concat mark0 SFRegex.sigmaStar))))))))))))
/-- List of all `bfIncZeroTerm` clauses across `q : Fin m` and `(b, c)`. -/
def bfIncZeroList (K m : ℕ) (hk : 1 < K) (wLeaf : ℕ) : List (SFRegex (SM73Alpha K)) :=
  (List.finRange m).flatMap fun q =>
    [bfIncZeroTerm K m hk wLeaf q false false, bfIncZeroTerm K m hk wLeaf q false true,
     bfIncZeroTerm K m hk wLeaf q true false, bfIncZeroTerm K m hk wLeaf q true true]
/-- RHS increment-mismatch comparator for `k = k'' + 2`. -/
def bfIncSuccSideTerm (K k'' : ℕ) (hk : k'' + 2 < K) (b c : Bool) : SFRegex (SM73Alpha K) :=
  let markK1 : SFRegex (SM73Alpha K) := .char (.mark ⟨k'' + 2, hk⟩)
  let markK : SFRegex (SM73Alpha K) := .char (.mark ⟨k'' + 1, Nat.lt_of_succ_lt hk⟩)
  .concat (noMarkGe K (k'' + 1)) (.concat (pairRegex K b c) (.concat markK (.concat (noMarkGe K (k'' + 2))
          (.concat markK1 (.concat (noMarkGe K (k'' + 2)) (.concat markK (.concat (noMarkGe K (k'' + 1))
                  (bitAt K 2 ⟨0, by decide⟩ (!(xor b c))))))))))
/-- All 4 `bfIncSuccSideList` clauses. -/
def bfIncSuccSideList (K k'' : ℕ) (hk : k'' + 2 < K) : List (SFRegex (SM73Alpha K)) :=
  [bfIncSuccSideTerm K k'' hk false false, bfIncSuccSideTerm K k'' hk false true,
   bfIncSuccSideTerm K k'' hk true false, bfIncSuccSideTerm K k'' hk true true]
/-- Increment-mismatch detector for `badFrameRegex` at level `k' + 1`. -/
def bfIncRegex (K m : ℕ) : (k' : ℕ) → k' + 1 < K → ℕ → SFRegex (SM73Alpha K)
  | 0, hk, wLeaf => SFRegex.unionList (bfIncZeroList K m hk wLeaf)
  | k'' + 1, hk, _ =>
    let hk' : k'' + 1 < K := Nat.lt_of_succ_lt hk; let hk'' : k'' < K := Nat.lt_of_succ_lt hk'
    let markK1 : SFRegex (SM73Alpha K) := .char (.mark ⟨k'' + 2, hk⟩)
    let markK : SFRegex (SM73Alpha K) := .char (.mark ⟨k'' + 1, hk'⟩)
    .concat SFRegex.sigmaStar (.concat markK1 (.concat (noMarkGe K (k'' + 2)) (.concat markK (.concat
              (SFRegex.sfInter (.concat (Same K m k'' hk'') (bitsLen K 2))
                (SFRegex.unionList (bfIncSuccSideList K k'' hk)))
              (.concat markK (.concat (noMarkGe K (k'' + 2)) (.concat markK1 SFRegex.sigmaStar)))))))
/-- 9-clause list for recursive `badFrameRegex K m (k' + 1) hk wLeaf badLeaf`. -/
def badFrameClauses (K m k' : ℕ) (hk : k' + 1 < K) (wLeaf : ℕ)
    (badLeaf : SFRegex (SM73Alpha K)) (goodAddr : SFRegex (SM73Alpha K)) :
    List (SFRegex (SM73Alpha K)) :=
  let hk' : k' < K := Nat.lt_of_succ_lt hk; let markK1 : SFRegex (SM73Alpha K) := .char (.mark ⟨k' + 1, hk⟩)
  let markK : SFRegex (SM73Alpha K) := .char (.mark ⟨k', hk'⟩)
  let goodPay : SFRegex (SM73Alpha K) := SFRegex.sfInter (bitsLen K wLeaf) (.compl badLeaf)
  let badSomeBlk : SFRegex (SM73Alpha K) := .concat SFRegex.sigmaStar (.concat markK1
        (.concat (SFRegex.sfInter (noMarkGe K (k' + 1)) (.compl (.concat goodAddr goodPay)))
          (.concat markK1 SFRegex.sigmaStar)))
  let badCarryZero : SFRegex (SM73Alpha K) := .concat SFRegex.sigmaStar (.concat markK1 (.concat markK
          (.concat (noMarkGe K k') (.concat (bitAt K 2 ⟨1, by decide⟩ false) (.concat markK SFRegex.sigmaStar)))))
  let badFirstZero : SFRegex (SM73Alpha K) := .concat markK1 (.concat (noMarkGe K (k' + 1))
        (.concat (bitAt K 2 ⟨0, by decide⟩ true) (.concat markK SFRegex.sigmaStar)))
  let badLastMax : SFRegex (SM73Alpha K) := .concat SFRegex.sigmaStar (.concat markK1 (.concat (noMarkGe K (k' + 1))
          (.concat (bitAt K 2 ⟨0, by decide⟩ false) (.concat markK (.concat (noMarkGe K (k' + 1)) markK1)))))
  let badNonLastMax : SFRegex (SM73Alpha K) := .concat SFRegex.sigmaStar (.concat (pairRegex K true true)
        (.concat markK (.concat (bitsLen K wLeaf) (.concat markK1 SFRegex.sigmaPlus))))
  [hasMarkGe K (k' + 2), .compl (.concat markK1 (.concat SFRegex.sigmaStar markK1)),
   badSomeBlk, badCarryZero, SFRegex.unionList (bfCarryStepList K k' hk),
   badFirstZero, badLastMax, badNonLastMax, bfIncRegex K m k' hk wLeaf]
/-- Polynomial-size, linear-negation-depth invalid-frame detector `badFrameRegex K m k hk wLeaf badLeaf`. Matches
  every word over `SM73Alpha K` EXCEPT `frame K m k hk leaf` with `wLeaf`-bit leaves avoiding `badLeaf`. Uses
  `badFrameRegex` once recursively and `Same` once at level `k ≥ 2`. -/
def badFrameRegex (K m : ℕ) : (k : ℕ) → k < K → ℕ → SFRegex (SM73Alpha K) → SFRegex (SM73Alpha K)
  | 0, hk, wLeaf, badLeaf => badFrameBase K m hk wLeaf badLeaf
  | k' + 1, hk, wLeaf, badLeaf =>
    let goodAddr := .compl (badFrameRegex K m k' (Nat.lt_of_succ_lt hk) 2 .empty)
    SFRegex.unionList (badFrameClauses K m k' hk wLeaf badLeaf goodAddr)
private theorem bitAt2_size_le (K : ℕ) (p : Fin 2) (b : Bool) : (bitAt K 2 p b).size ≤ 13 := by
  exact le_trans (bitAt_size_le K 2 p b) (by decide)
private theorem bitAt2_negDepth (K : ℕ) (p : Fin 2) (b : Bool) : (bitAt K 2 p b).negDepth = 0 :=
  bitAt_negDepth K 2 p b
private theorem badFrame_hw_alg (m wLeaf : ℕ) :
    16 * m * wLeaf + 8 * wLeaf + 240 * (m + 1) ≤ 80 * (m + 1) * (wLeaf + 1) + 400 * m ^ 2 + 400 := by
  nlinarith
private theorem badFrame_step_alg (K m k' : ℕ) (hkK : k' + 1 ≤ K) :
    4000 * (k' + 1) ^ 2 * (K + m + 1) ^ 2 + 800 * m ^ 2 + 40 * m * K + 40 * (k' + 1) * K + 450 * (k' + 1) +
      30 * K + 9000 ≤
      4000 * (k' + 2) ^ 2 * (K + m + 1) ^ 2 := by
  nlinarith
private theorem bfIncRegex_size_le (K m k' : ℕ) (hk : k' + 1 < K) (wLeaf : ℕ) :
    (bfIncRegex K m k' hk wLeaf).size ≤ 400 * m ^ 2 + 40 * m * K + 40 * (k' + 1) * K + 450 * (k' + 1) +
        16 * m * wLeaf + 600 := by
  have hsig := SFRegex.sigmaStar_metrics (α := SM73Alpha K)
  cases k' with
  | zero =>
    have hb2 := bitsLen_size_le K 2; have hbw := bitsLen_size_le K wLeaf
    have hmem : ∀ e ∈ bfIncZeroList K m hk wLeaf, e.size ≤ 36 * m + 4 * wLeaf + 70 := by
      intro e he; dsimp only [bfIncZeroList] at he
      rcases List.mem_flatMap.mp he with ⟨q, _, heq⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at heq
      have hpow1 := SFRegex.pow_size_le (.concat (bitsLen K 2) (.char (.mark ⟨0, Nat.lt_of_succ_lt hk⟩))) q.val
      have hpow2 := SFRegex.pow_size_le
        (.concat (bitsLen K 2) (.char (.mark ⟨0, Nat.lt_of_succ_lt hk⟩))) (m - 1 - q.val)
      have hblk : (SFRegex.concat (bitsLen K 2) (.char (.mark ⟨0, Nat.lt_of_succ_lt hk⟩))).size + 1 ≤ 12 := by
        simp only [SFRegex.size]; omega
      have hq1 : q.val ≤ m := Nat.le_of_lt q.isLt
      have hq2 : m - 1 - q.val ≤ m := by omega
      have hp1 : (SFRegex.pow (.concat (bitsLen K 2)
          (.char (.mark ⟨0, Nat.lt_of_succ_lt hk⟩))) q.val).size ≤ 12 * m + 1 := by
        rw [Nat.mul_comm 12 m]; exact le_trans hpow1 (Nat.add_le_add_right (Nat.mul_le_mul hq1 hblk) 1)
      have hp2 : (SFRegex.pow (.concat (bitsLen K 2)
          (.char (.mark ⟨0, Nat.lt_of_succ_lt hk⟩))) (m - 1 - q.val)).size ≤ 12 * m + 1 := by
        rw [Nat.mul_comm 12 m]; exact le_trans hpow2 (Nat.add_le_add_right (Nat.mul_le_mul hq2 hblk) 1)
      have hbt := bitAt2_size_le K ⟨0, by decide⟩ true
      have hbf := bitAt2_size_le K ⟨0, by decide⟩ false
      rcases heq with rfl | rfl | rfl | rfl <;>
        · dsimp only [bfIncZeroTerm]
          simp only [SFRegex.size, pairRegex_size, hsig.1,
            Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true]
          omega
    have hu := SFRegex.unionList_size_le hmem
    have hlen : (bfIncZeroList K m hk wLeaf).length = 4 * m := by
      dsimp only [bfIncZeroList]; rw [List.length_flatMap]; simp [List.length_finRange, Nat.mul_comm]
    rw [hlen] at hu; dsimp only [bfIncRegex]; nlinarith only [hu]
  | succ k'' =>
    have hk'' : k'' < K := Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hk); have hdif := Diff_size_le K m k'' hk''
    have hno2 := noMarkGe_size_le K (k'' + 2); have hb2 := bitsLen_size_le K 2
    have hside : (SFRegex.unionList (bfIncSuccSideList K k'' hk)).size ≤ 32 * K + 300 := by
      have hmem : ∀ e ∈ bfIncSuccSideList K k'' hk, e.size ≤ 8 * K + 65 := by
        intro e he; dsimp only [bfIncSuccSideList] at he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he; have hno_s := noMarkGe_size_le K (k'' + 1)
        have hbit_f := bitAt2_size_le K ⟨0, by decide⟩ false
        have hbit_t := bitAt2_size_le K ⟨0, by decide⟩ true
        rcases he with rfl | rfl | rfl | rfl <;>
          · dsimp only [bfIncSuccSideTerm]
            simp only [SFRegex.size, pairRegex_size, Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true]
            omega
      have hu := SFRegex.unionList_size_le hmem; have hlen : (bfIncSuccSideList K k'' hk).length = 4 := rfl
      rw [hlen] at hu; omega
    have hkm : 30 * k'' * K + 40 * K ≤ 40 * (k'' + 1 + 1) * K := by
      have h40 : 40 * (k'' + 1 + 1) * K = 40 * k'' * K + 80 * K := by ring
      have hk30 : 30 * k'' * K ≤ 40 * k'' * K := Nat.mul_le_mul_right K (by omega); omega
    dsimp only [bfIncRegex]; simp only [SFRegex.size, SFRegex.sfInter_size, Same, hsig.1]; omega
private theorem bfIncRegex_negDepth_le (K m k' : ℕ) (hk : k' + 1 < K) (wLeaf : ℕ) :
    (bfIncRegex K m k' hk wLeaf).negDepth ≤ 4 * (k' + 1) + 6 := by
  have hsig := SFRegex.sigmaStar_metrics (α := SM73Alpha K)
  cases k' with
  | zero =>
    dsimp only [bfIncRegex]; apply SFRegex.unionList_negDepth_le; intro e he; dsimp only [bfIncZeroList] at he
    rcases List.mem_flatMap.mp he with ⟨q, _, heq⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at heq
    have hblk0 : (SFRegex.concat (bitsLen K 2) (.char (.mark ⟨0, Nat.lt_of_succ_lt hk⟩))).negDepth = 0 := by
      simp [SFRegex.negDepth]
    have hp1 : (SFRegex.pow (.concat (bitsLen K 2)
        (.char (.mark ⟨0, Nat.lt_of_succ_lt hk⟩))) q.val).negDepth = 0 := by
      have h := SFRegex.pow_negDepth (.concat (bitsLen K 2) (.char (.mark ⟨0, Nat.lt_of_succ_lt hk⟩))) q.val
      rw [hblk0] at h; exact Nat.eq_zero_of_le_zero h
    have hp2 : (SFRegex.pow (.concat (bitsLen K 2)
        (.char (.mark ⟨0, Nat.lt_of_succ_lt hk⟩))) (m - 1 - q.val)).negDepth = 0 := by
      have h := SFRegex.pow_negDepth (.concat (bitsLen K 2) (.char (.mark ⟨0, Nat.lt_of_succ_lt hk⟩))) (m - 1 - q.val)
      rw [hblk0] at h; exact Nat.eq_zero_of_le_zero h
    rcases heq with rfl | rfl | rfl | rfl <;>
      · dsimp only [bfIncZeroTerm]
        simp only [SFRegex.negDepth, pairRegex_negDepth, hsig.2, bitsLen_negDepth, bitAt2_negDepth, hp1, hp2]; omega
  | succ k'' =>
    have hk'' : k'' < K := Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hk); have hdif := Diff_negDepth_le K m k'' hk''
    have hno2 := noMarkGe_negDepth_le K (k'' + 2)
    have hside : (SFRegex.unionList (bfIncSuccSideList K k'' hk)).negDepth ≤ 2 := by
      apply SFRegex.unionList_negDepth_le; intro e he; dsimp only [bfIncSuccSideList] at he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he; have hno_s := noMarkGe_negDepth_le K (k'' + 1)
      rcases he with rfl | rfl | rfl | rfl <;>
        · dsimp only [bfIncSuccSideTerm]; simp only [SFRegex.negDepth, pairRegex_negDepth, bitAt2_negDepth]; omega
    dsimp only [bfIncRegex]
    simp only [SFRegex.negDepth, SFRegex.sfInter_negDepth, Same, hsig.2, bitsLen_negDepth]; omega
/-- Polynomial AST size bound for `badFrameRegex K m k hk wLeaf badLeaf`. -/
theorem badFrameRegex_size_le (K m k : ℕ) (hk : k < K) (wLeaf : ℕ) (badLeaf : SFRegex (SM73Alpha K)) :
    (badFrameRegex K m k hk wLeaf badLeaf).size ≤
      4000 * (k + 1) ^ 2 * (K + m + 1) ^ 2 + 80 * (m + 1) * (wLeaf + 1) + 2 * badLeaf.size + 4000 := by
  induction k generalizing wLeaf badLeaf with
  | zero =>
    have hbits := bitsLen_size_le K wLeaf
    have hpow := SFRegex.pow_size_le (.concat (bitsLen K wLeaf) (.char (.mark ⟨0, hk⟩))) m
    have hsig := SFRegex.sigmaStar_metrics (α := SM73Alpha K); dsimp only [badFrameRegex, badFrameBase]
    simp only [SFRegex.size, SFRegex.sfInter_size, hsig.1]
    have hle1 : (SFRegex.pow (.concat (bitsLen K wLeaf) (.char (.mark ⟨0, hk⟩))) m).size ≤
        m * (4 * wLeaf + 9) + 1 := by
      refine le_trans hpow ?_; simp only [SFRegex.size]; nlinarith only [hbits]
    nlinarith only [hbits, hle1]
  | succ k' ih =>
    have hih := ih (Nat.lt_of_succ_lt hk) 2 .empty; have hhas := hasMarkGe_size_le K (k' + 2)
    have hno1 := noMarkGe_size_le K (k' + 1); have hno0 := noMarkGe_size_le K k'
    have hbw := bitsLen_size_le K wLeaf; have hsig := SFRegex.sigmaStar_metrics (α := SM73Alpha K)
    have hsigp := SFRegex.sigmaPlus_metrics (α := SM73Alpha K)
    have hcs : (SFRegex.unionList (bfCarryStepList K k' hk)).size ≤ 10 * K + 240 := by
      have hmem : ∀ e ∈ bfCarryStepList K k' hk, e.size ≤ 2 * K + 55 := by
        intro e he; dsimp only [bfCarryStepList] at he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        have hf := bitAt2_size_le K ⟨1, by decide⟩ false
        have ht := bitAt2_size_le K ⟨1, by decide⟩ true
        rcases he with rfl | rfl | rfl | rfl <;>
          · dsimp only [bfCarryStepTerm]
            simp only [SFRegex.size, pairRegex_size, hsig.1,
              Bool.false_and, Bool.true_and, Bool.not_false, Bool.not_true]
            omega
      have hu := SFRegex.unionList_size_le hmem; have hlen : (bfCarryStepList K k' hk).length = 4 := rfl
      rw [hlen] at hu; omega
    have hinc := bfIncRegex_size_le K m k' hk wLeaf; dsimp only [badFrameRegex]
    have hun := sfUnionList_size_sum_le (badFrameClauses K m k' hk wLeaf badLeaf
        (.compl (badFrameRegex K m k' (Nat.lt_of_succ_lt hk) 2 .empty)))
    dsimp only [badFrameClauses] at hun ⊢
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
      List.length_nil, SFRegex.size, SFRegex.sfInter_size, pairRegex_size,
      hsig.1, hsigp.1] at hun
    have h0t := bitAt2_size_le K ⟨0, by decide⟩ true
    have h0f := bitAt2_size_le K ⟨0, by decide⟩ false
    have h1f := bitAt2_size_le K ⟨1, by decide⟩ false
    have hw_alg := badFrame_hw_alg m wLeaf; have hstep_alg := badFrame_step_alg K m k' (le_of_lt hk)
    have hk_alg : 4000 * (k' + 1 + 1) ^ 2 * (K + m + 1) ^ 2 = 4000 * (k' + 2) ^ 2 * (K + m + 1) ^ 2 := by
      rw [Nat.add_assoc k' 1 1]
    simp only [SFRegex.size] at hih; rw [hk_alg]; omega
/-- Linear negation depth bound for `badFrameRegex K m k hk wLeaf badLeaf`. -/
theorem badFrameRegex_negDepth_le (K m k : ℕ) (hk : k < K) (wLeaf : ℕ) (badLeaf : SFRegex (SM73Alpha K)) :
    (badFrameRegex K m k hk wLeaf badLeaf).negDepth ≤ 4 * k + badLeaf.negDepth + 6 := by
  have hsig := SFRegex.sigmaStar_metrics (α := SM73Alpha K)
  have hsigp := SFRegex.sigmaPlus_metrics (α := SM73Alpha K)
  induction k generalizing wLeaf badLeaf with
  | zero =>
    dsimp only [badFrameRegex, badFrameBase]
    have hblk0 : (SFRegex.concat (bitsLen K wLeaf) (.char (.mark ⟨0, hk⟩))).negDepth = 0 := by
      simp [SFRegex.negDepth]
    have hpow : (SFRegex.pow (.concat (bitsLen K wLeaf) (.char (.mark ⟨0, hk⟩))) m).negDepth = 0 := by
      have h := SFRegex.pow_negDepth (.concat (bitsLen K wLeaf) (.char (.mark ⟨0, hk⟩))) m
      rw [hblk0] at h; exact Nat.eq_zero_of_le_zero h
    simp only [SFRegex.negDepth, SFRegex.sfInter_negDepth, hpow, hsig.2, bitsLen_negDepth]; omega
  | succ k' ih =>
    have hih := ih (Nat.lt_of_succ_lt hk) 2 .empty; simp only [SFRegex.negDepth] at hih
    have hhas := hasMarkGe_negDepth_le K (k' + 2); have hno1 := noMarkGe_negDepth_le K (k' + 1)
    have hno0 := noMarkGe_negDepth_le K k'
    have hcs : (SFRegex.unionList (bfCarryStepList K k' hk)).negDepth ≤ 2 := by
      apply SFRegex.unionList_negDepth_le; intro e he; dsimp only [bfCarryStepList] at he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl <;>
        · dsimp only [bfCarryStepTerm]
          simp only [SFRegex.negDepth, pairRegex_negDepth, hsig.2, bitAt2_negDepth]; omega
    have hinc := bfIncRegex_negDepth_le K m k' hk wLeaf; dsimp only [badFrameRegex, badFrameClauses]
    apply SFRegex.unionList_negDepth_le; intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact le_trans hhas (by omega)
    · simp only [SFRegex.negDepth, hsig.2]; omega
    · simp only [SFRegex.negDepth, SFRegex.sfInter_negDepth, hsig.2, bitsLen_negDepth]; omega
    · simp only [SFRegex.negDepth, hsig.2, bitAt2_negDepth]; omega
    · exact le_trans hcs (by omega)
    · simp only [SFRegex.negDepth, hsig.2, bitAt2_negDepth]; omega
    · simp only [SFRegex.negDepth, hsig.2, bitAt2_negDepth]; omega
    · simp only [SFRegex.negDepth, pairRegex_negDepth, hsig.2, hsigp.2, bitsLen_negDepth]; omega
    · exact le_trans hinc (by omega)
private theorem delim_flatMap_prefix_eq {α : Type*} (sep : α) : ∀ {xs₁ xs₂ : List (List α)} {r₁ r₂ : List α},
      (∀ x ∈ xs₁, sep ∉ x) → (∀ x ∈ xs₂, sep ∉ x) → xs₁.length ≤ xs₂.length →
      xs₁.flatMap (· ++ [sep]) ++ r₁ = xs₂.flatMap (· ++ [sep]) ++ r₂ →
      xs₁ = xs₂.take xs₁.length
  | [], _, _, _, _, _, _, _ => rfl
  | _ :: _, [], _, _, _, _, hle, _ => by simp at hle
  | a :: xs₁, b :: xs₂, r₁, r₂, h1, h2, hle, heq => by
      simp only [List.flatMap_cons, List.append_assoc] at heq
      obtain ⟨hab, hrest⟩ := delim_prefix_unique sep (h1 a List.mem_cons_self) (h2 b List.mem_cons_self) heq
      subst hab
      have ih := delim_flatMap_prefix_eq sep (fun x hx => h1 x (List.mem_cons_of_mem _ hx))
        (fun x hx => h2 x (List.mem_cons_of_mem _ hx)) (Nat.le_of_succ_le_succ hle) hrest
      exact congrArg (a :: ·) ih
/-- Exact characterization of `badFrameRegex K m k hk wLeaf badLeaf`: `w` avoids `badFrameRegex` iff `w = frame K m k
  hk leaf` with every leaf having `wLeaf` bits (`{.b0, .b1}`) and avoiding `badLeaf`. -/
theorem badFrameRegex_lang_iff {K m k : ℕ} (hk : k < K) (hm : 1 ≤ m)
    {wLeaf : ℕ} (badLeaf : SFRegex (SM73Alpha K)) (w : List (SM73Alpha K)) :
    w ∉ (badFrameRegex K m k hk wLeaf badLeaf).lang ↔ ∃ leaf : Fin (tower k m) → List (SM73Alpha K),
        (∀ i, (leaf i).length = wLeaf ∧ (∀ c ∈ leaf i, c = .b0 ∨ c = .b1) ∧ leaf i ∉ badLeaf.lang) ∧
        w = frame K m k hk leaf := by
  induction k generalizing wLeaf badLeaf w with
  | zero =>
    dsimp only [badFrameRegex, badFrameBase]
    simp only [SFRegex.lang, Set.mem_union, Set.mem_compl_iff, not_or, not_not]; constructor
    · rintro ⟨hw_shape, hw_leaf⟩
      simp only [mem_langConcat, Set.mem_singleton_iff, SFRegex.pow_lang, mem_blkLen0Pow_iff] at hw_shape
      obtain ⟨m0, v, hm0, ⟨blks, hblen, hb_valid, hblks_eq⟩, hwm⟩ := hw_shape; subst hm0 hwm hblks_eq
      let leaf : Fin (tower 0 m) → List (SM73Alpha K) := fun i =>
        blks[i.val]'(by rw [hblen]; exact Nat.lt_of_lt_of_eq i.isLt (tower_zero m))
      have hfr : (List.finRange m).flatMap (fun i : Fin m => leaf i ++ [.mark ⟨0, hk⟩]) =
          blks.flatMap (fun b => b ++ [.mark ⟨0, hk⟩]) := by
        have hm_eq : blks = (List.finRange m).map (fun i : Fin m => leaf i) := by
          apply List.ext_getElem
          · rw [List.length_map, List.length_finRange]; exact hblen
          · intro idx _ _; simp [leaf]
        rw [hm_eq, List.flatMap_map]
      refine ⟨leaf, fun i => ?_, hfr.symm ▸ rfl⟩
      have hmem : leaf i ∈ blks := List.getElem_mem _; obtain ⟨hi_len, hi_bits⟩ := hb_valid _ hmem
      refine ⟨hi_len, hi_bits, fun hbad => hw_leaf ?_⟩
      obtain ⟨pre, post, hsub⟩ := delim_block_mem_split (SM73Alpha.mark ⟨0, hk⟩) hmem
      simp only [mem_langConcat, SFRegex.sigmaStar_lang, Set.mem_univ,
        Set.mem_singleton_iff, SFRegex.sfInter_lang, Set.mem_inter_iff, bitsLen_lang]
      refine ⟨pre, _, trivial, ⟨[.mark ⟨0, hk⟩], _, rfl, ⟨leaf i, _, ⟨⟨hi_len, hi_bits⟩, hbad⟩,
          ⟨[.mark ⟨0, hk⟩], post, rfl, trivial, rfl⟩, rfl⟩, rfl⟩,
        by simpa [List.append_assoc] using hsub.symm⟩
    · rintro ⟨leaf, hleaf, rfl⟩
      have hblks : ((List.finRange m).map (fun i : Fin m => leaf i)).length = m ∧
          (∀ b ∈ (List.finRange m).map (fun i : Fin m => leaf i), b.length = wLeaf ∧ ∀ c ∈ b, c = .b0 ∨ c = .b1) := by
        refine ⟨by rw [List.length_map, List.length_finRange], fun b hb => ?_⟩
        rcases List.mem_map.mp hb with ⟨i, _, rfl⟩
        exact ⟨(hleaf i).1, (hleaf i).2.1⟩
      constructor
      · simp only [mem_langConcat, Set.mem_singleton_iff, SFRegex.pow_lang, mem_blkLen0Pow_iff]
        refine ⟨[.mark ⟨0, hk⟩], _, rfl, ⟨(List.finRange m).map (fun i : Fin m => leaf i), hblks.1, hblks.2,
            by rw [List.flatMap_map]; congr 1⟩, rfl⟩
      · simp only [mem_langConcat, SFRegex.sigmaStar_lang, Set.mem_univ,
          Set.mem_singleton_iff, SFRegex.sfInter_lang, Set.mem_inter_iff, bitsLen_lang]
        rintro ⟨pre, v1, _, ⟨m1, v2, hm1, ⟨b, v3, ⟨hb_bits, hb_bad⟩, ⟨m2, post, hm2, _, hv3⟩, hv2⟩, hv1⟩, heq⟩
        subst hm1 hm2 hv3 hv2 hv1
        have hb_no : SM73Alpha.mark ⟨0, hk⟩ ∉ b := fun hm0 => by
          rcases hb_bits.2 _ hm0 with h | h <;> cases h
        have hnot : ∀ x ∈ (List.finRange (tower 0 m)).map leaf, SM73Alpha.mark ⟨0, hk⟩ ∉ x := fun x hx hm0 => by
          rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
          rcases (hleaf i).2.1 _ hm0 with h | h <;> cases h
        have hfr : frame K m 0 hk leaf = [.mark ⟨0, hk⟩] ++
            ((List.finRange (tower 0 m)).map leaf).flatMap (· ++ [.mark ⟨0, hk⟩]) := by
          rw [List.flatMap_map]; rfl
        obtain ⟨_, _, hsp, _, _⟩ := delim_split_subblock (SM73Alpha.mark ⟨0, hk⟩) hnot hb_no
          (by simpa [hfr, List.append_assoc] using heq)
        have hmem_b : b ∈ (List.finRange (tower 0 m)).map leaf := by rw [hsp]; simp
        rcases List.mem_map.mp hmem_b with ⟨i, _, rfl⟩
        exact (hleaf i).2.2 hb_bad
  | succ k' ih =>
    let hk' : k' < K := Nat.lt_of_succ_lt hk; let goodAddr := SFRegex.compl (badFrameRegex K m k' hk' 2 .empty)
    dsimp only [badFrameRegex]; rw [SFRegex.mem_unionList_lang]
    push Not
    simp only [badFrameClauses, List.mem_cons, List.not_mem_nil, or_false]; constructor
    · intro hclauses; have hGe := hclauses _ (Or.inl rfl); have hHL := hclauses _ (Or.inr (Or.inl rfl))
      have hBlk := hclauses _ (Or.inr (Or.inr (Or.inl rfl)))
      have hC0 := hclauses _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      have hCS := hclauses _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      have hF0 := hclauses _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      have hLM := hclauses _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      have hNLM := hclauses _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      have hInc := hclauses _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))
      have hw_marks : ∀ c ∈ w, ∀ s : Fin K, k' + 2 ≤ s.val → c ≠ .mark s := by
        intro c hc s hs heq; apply hGe; rw [hasMarkGe_lang]; exact ⟨s, hs, heq ▸ hc⟩
      simp only [SFRegex.lang, Set.mem_compl_iff, not_not, mem_langConcat,
        Set.mem_singleton_iff, SFRegex.sigmaStar_lang, Set.mem_univ] at hHL
      obtain ⟨m1, t1, hm1, ⟨mid, m2, _, hm2, ht1⟩, hw_hl⟩ := hHL; subst hm1 hm2 ht1
      obtain ⟨bs, hbs_ne, hbs_no, hw_bs⟩ := delim_blocks_of_head_last
        (SM73Alpha.mark ⟨k' + 1, hk⟩) (by simpa [List.append_assoc] using hw_hl.symm)
      have hbs_parsed : ∀ b ∈ bs, ∃ (lf : Fin (tower k' m) → List (SM73Alpha K)) (pay : List (SM73Alpha K)),
          (∀ q, (lf q).length = 2 ∧ ∀ c ∈ lf q, c = .b0 ∨ c = .b1) ∧
          pay.length = wLeaf ∧ (∀ c ∈ pay, c = .b0 ∨ c = .b1) ∧ pay ∉ badLeaf.lang ∧
          b = frame K m k' hk' lf ++ pay := by
        intro b hb; obtain ⟨pre, post, hsub⟩ := delim_block_mem_split (SM73Alpha.mark ⟨k' + 1, hk⟩) hb
        have hb_noGe : b ∈ (noMarkGe K (k' + 1)).lang := by
          rw [noMarkGe_lang]; intro s hs hm_b
          have hm_w : SM73Alpha.mark s ∈ w := by rw [hw_bs, hsub]; simp [hm_b]
          rcases Nat.eq_or_lt_of_le hs with hEq | hgt
          · exact hbs_no b hb ((Fin.ext hEq : (⟨k' + 1, hk⟩ : Fin K) = s) ▸ hm_b)
          · exact hw_marks _ hm_w s hgt rfl
        have hb_good : b ∈ (SFRegex.concat goodAddr (SFRegex.sfInter (bitsLen K wLeaf) (.compl badLeaf))).lang := by
          by_contra hnot; apply hBlk
          simp only [SFRegex.lang, mem_langConcat, SFRegex.sigmaStar_lang, Set.mem_univ,
            Set.mem_singleton_iff, SFRegex.sfInter_lang, Set.mem_inter_iff, Set.mem_compl_iff]
          simp only [SFRegex.lang, SFRegex.sfInter_lang] at hnot
          refine ⟨pre, _, trivial, ⟨[.mark ⟨k' + 1, hk⟩], _, rfl, ⟨b, _, ⟨hb_noGe, hnot⟩,
              ⟨[.mark ⟨k' + 1, hk⟩], post, rfl, trivial, rfl⟩, rfl⟩, rfl⟩,
            by simpa [hw_bs, List.append_assoc] using hsub.symm⟩
        simp only [SFRegex.lang, mem_langConcat, Set.mem_compl_iff, SFRegex.sfInter_lang,
          Set.mem_inter_iff, bitsLen_lang, goodAddr] at hb_good
        rcases hb_good with ⟨A, pay, hA, ⟨⟨hplen, hpbits⟩, hpbad⟩, rfl⟩
        obtain ⟨lf, hlf, rfl⟩ := (ih hk' .empty A).mp hA
        exact ⟨lf, pay, fun q => ⟨(hlf q).1, (hlf q).2.1⟩, hplen, hpbits, hpbad, rfl⟩
      have hchoice : ∃ (lfVec : Fin bs.length → Fin (tower k' m) → List (SM73Alpha K))
          (payVec : Fin bs.length → List (SM73Alpha K)),
          (∀ r q, (lfVec r q).length = 2 ∧ ∀ c ∈ lfVec r q, c = .b0 ∨ c = .b1) ∧
          (∀ r, (payVec r).length = wLeaf ∧ (∀ c ∈ payVec r, c = .b0 ∨ c = .b1) ∧ payVec r ∉ badLeaf.lang) ∧
          (∀ r : Fin bs.length, bs[r.val] = frame K m k' hk' (lfVec r) ++ payVec r) := by
        have hex : ∀ r : Fin bs.length, ∃ pair : (Fin (tower k' m) → List (SM73Alpha K)) × List (SM73Alpha K),
            (∀ q, (pair.1 q).length = 2 ∧ ∀ c ∈ pair.1 q, c = .b0 ∨ c = .b1) ∧
            pair.2.length = wLeaf ∧ (∀ c ∈ pair.2, c = .b0 ∨ c = .b1) ∧
            pair.2 ∉ badLeaf.lang ∧ bs[r.val] = frame K m k' hk' pair.1 ++ pair.2 := by
          intro r; obtain ⟨lf, pay, hlf, hp1, hp2, hp3, heq⟩ := hbs_parsed _ (List.getElem_mem r.isLt)
          exact ⟨⟨lf, pay⟩, hlf, hp1, hp2, hp3, heq⟩
        classical
        choose pair hpair using hex
        exact ⟨fun r => (pair r).1, fun r => (pair r).2, fun r => (hpair r).1,
          fun r => ⟨(hpair r).2.1, (hpair r).2.2.1, (hpair r).2.2.2.1⟩,
          fun r => (hpair r).2.2.2.2⟩
      obtain ⟨lfVec, payVec, hlfVec, hpayVec, hbs_r⟩ := hchoice
      let toPair (l : List (SM73Alpha K)) : Bool × Bool := (decide (l[0]? = some .b1), decide (l[1]? = some .b1))
      have hpair_eq : ∀ l : List (SM73Alpha K),
          l.length = 2 → (∀ c ∈ l, c = .b0 ∨ c = .b1) → pairBits (toPair l) = l := by
        intro l hl hbits; apply List.ext_getElem (by simp [pairBits, hl]); intro t _ ht2
        have hmem : l[t] ∈ l := List.getElem_mem ht2
        cases t with
        | zero =>
          simp only [pairBits, List.getElem_cons_zero, toPair, boolSym, List.getElem?_eq_getElem ht2]
          rcases hbits _ hmem with h | h <;> simp [h]
        | succ t' =>
          have ht0 : t' = 0 := by omega
          subst ht0
          simp only [pairBits, List.getElem_cons_succ, List.getElem_cons_zero, toPair,
            boolSym, List.getElem?_eq_getElem ht2]
          rcases hbits _ hmem with h | h <;> simp [h]
      let bBit (r : Fin bs.length) (q : Fin (tower k' m)) : Bool := (toPair (lfVec r q)).1
      let cBit (r : Fin bs.length) (q : Fin (tower k' m)) : Bool := (toPair (lfVec r q)).2
      have hlf_pair : ∀ r q, lfVec r q = pairBits (bBit r q, cBit r q) := fun r q =>
        (hpair_eq _ (hlfVec r q).1 (hlfVec r q).2).symm
      have hc0 : ∀ r : Fin bs.length, cBit r ⟨0, tower_pos hm⟩ = true := by
        intro r; by_contra hc_false; have hcf : cBit r ⟨0, tower_pos hm⟩ = false := Bool.eq_false_iff.mpr hc_false
        obtain ⟨pre, post, hsub⟩ := delim_block_mem_split (SM73Alpha.mark ⟨k' + 1, hk⟩) (List.getElem_mem r.isLt)
        rw [hbs_r r] at hsub; obtain ⟨bsA, _, _, hbsA_q, hfr⟩ := frame_delim_spec hk' (hlfVec r)
        obtain ⟨sub0, hsub0_no, hsub0_eq⟩ := hbsA_q ⟨0, tower_pos hm⟩
        cases bsA with
        | nil => simp at hsub0_eq
        | cons a0 bsA' =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hsub0_eq; rw [hsub0_eq] at hfr
          have hbit_mem : lfVec r ⟨0, tower_pos hm⟩ ∈ (bitAt K 2 ⟨1, by decide⟩ false).lang := by
            rw [bitAt_lang]; refine ⟨(hlfVec r ⟨0, tower_pos hm⟩).1, (hlfVec r ⟨0, tower_pos hm⟩).2, ?_⟩
            rw [hlf_pair r ⟨0, tower_pos hm⟩, hcf]; rfl
          apply hC0
          simp only [SFRegex.lang, mem_langConcat, SFRegex.sigmaStar_lang, Set.mem_univ, Set.mem_singleton_iff]
          refine ⟨pre, _, trivial, ⟨[.mark ⟨k' + 1, hk⟩], _, rfl, ⟨[.mark ⟨k', hk'⟩], _, rfl,
              ⟨sub0, _, hsub0_no, ⟨lfVec r ⟨0, tower_pos hm⟩, _, hbit_mem, ⟨[.mark ⟨k', hk'⟩],
                  bsA'.flatMap (· ++ [.mark ⟨k', hk'⟩]) ++ payVec r ++ [.mark ⟨k' + 1, hk⟩] ++ post,
                  rfl, trivial, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, ?_⟩
          rw [hw_bs, hsub, hfr]; simp [List.flatMap_cons, List.append_assoc]
      have hcs : ∀ (r : Fin bs.length) (q : ℕ) (hq1 : q + 1 < tower k' m), cBit r ⟨q + 1, hq1⟩ =
            (bBit r ⟨q, Nat.lt_of_succ_lt hq1⟩ && cBit r ⟨q, Nat.lt_of_succ_lt hq1⟩) := by
        intro r q hq1; by_contra hne
        have hneg : cBit r ⟨q + 1, hq1⟩ =
            !(bBit r ⟨q, Nat.lt_of_succ_lt hq1⟩ && cBit r ⟨q, Nat.lt_of_succ_lt hq1⟩) := by
          revert hne
          cases cBit r ⟨q + 1, hq1⟩ <;> cases bBit r ⟨q, Nat.lt_of_succ_lt hq1⟩ <;>
            cases cBit r ⟨q, Nat.lt_of_succ_lt hq1⟩ <;> simp
        obtain ⟨pre, post, hsub⟩ := delim_block_mem_split (SM73Alpha.mark ⟨k' + 1, hk⟩) (List.getElem_mem r.isLt)
        rw [hbs_r r] at hsub; obtain ⟨bsA, hbsA_len, _, hbsA_q, hfr⟩ := frame_delim_spec hk' (hlfVec r)
        obtain ⟨sub1, _, hsub1_eq⟩ := hbsA_q ⟨q, Nat.lt_of_succ_lt hq1⟩
        obtain ⟨sub2, hsub2_no, hsub2_eq⟩ := hbsA_q ⟨q + 1, hq1⟩
        have hbsA_split : bsA = bsA.take q ++ [sub1 ++ lfVec r ⟨q, Nat.lt_of_succ_lt hq1⟩] ++
              [sub2 ++ lfVec r ⟨q + 1, hq1⟩] ++ bsA.drop (q + 2) := by
          have h1 := List.take_append_drop q bsA
          have hd1 : bsA.drop q = (sub1 ++ lfVec r ⟨q, Nat.lt_of_succ_lt hq1⟩) :: bsA.drop (q + 1) := by
            rw [← List.getElem_cons_drop (by omega)]
            rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at hsub1_eq; rw [hsub1_eq]
          have hd2 : bsA.drop (q + 1) = (sub2 ++ lfVec r ⟨q + 1, hq1⟩) :: bsA.drop (q + 2) := by
            rw [← List.getElem_cons_drop (by omega)]
            rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at hsub2_eq; rw [hsub2_eq]
          rw [hd1, hd2] at h1; simpa [List.append_assoc] using h1.symm
        rw [hbsA_split, List.flatMap_append, List.flatMap_append, List.flatMap_append,
          List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hfr
        apply hCS; rw [SFRegex.mem_unionList_lang]
        refine ⟨bfCarryStepTerm K k' hk (bBit r ⟨q, Nat.lt_of_succ_lt hq1⟩)
            (cBit r ⟨q, Nat.lt_of_succ_lt hq1⟩), ?_, ?_⟩
        · dsimp only [bfCarryStepList]
          cases bBit r ⟨q, Nat.lt_of_succ_lt hq1⟩ <;>
            cases cBit r ⟨q, Nat.lt_of_succ_lt hq1⟩ <;> simp
        · have hpmem : lfVec r ⟨q, Nat.lt_of_succ_lt hq1⟩ ∈
              (pairRegex K (bBit r ⟨q, Nat.lt_of_succ_lt hq1⟩) (cBit r ⟨q, Nat.lt_of_succ_lt hq1⟩)).lang := by
            rw [pairRegex_lang, Set.mem_singleton_iff, hlf_pair]
          have hbmem : lfVec r ⟨q + 1, hq1⟩ ∈ (bitAt K 2 ⟨1, by decide⟩ (!(bBit r ⟨q, Nat.lt_of_succ_lt hq1⟩ &&
                  cBit r ⟨q, Nat.lt_of_succ_lt hq1⟩))).lang := by
            rw [bitAt_lang]; refine ⟨(hlfVec r ⟨q + 1, hq1⟩).1, (hlfVec r ⟨q + 1, hq1⟩).2, ?_⟩
            rw [← hneg, hlf_pair r ⟨q + 1, hq1⟩]; rfl
          have hconcat : ∀ {b0 c0 : Bool}, lfVec r ⟨q, Nat.lt_of_succ_lt hq1⟩ ∈ (pairRegex K b0 c0).lang →
              lfVec r ⟨q + 1, hq1⟩ ∈ (bitAt K 2 ⟨1, by decide⟩ (!(b0 && c0))).lang →
              w ∈ (bfCarryStepTerm K k' hk b0 c0).lang := by
            intro b0 c0 hpL hbR; dsimp only [bfCarryStepTerm]
            simp only [SFRegex.lang, mem_langConcat, SFRegex.sigmaStar_lang, Set.mem_univ, Set.mem_singleton_iff]
            refine ⟨pre ++ [.mark ⟨k' + 1, hk⟩] ++ [.mark ⟨k', hk'⟩] ++
                (bsA.take q).flatMap (· ++ [.mark ⟨k', hk'⟩]) ++ sub1,
              _, trivial, ⟨lfVec r ⟨q, Nat.lt_of_succ_lt hq1⟩, _, hpL, ⟨[.mark ⟨k', hk'⟩], _, rfl,
                  ⟨sub2, _, hsub2_no, ⟨lfVec r ⟨q + 1, hq1⟩, _, hbR, ⟨[.mark ⟨k', hk'⟩],
                        (bsA.drop (q + 2)).flatMap (· ++ [.mark ⟨k', hk'⟩]) ++
                          payVec r ++ [.mark ⟨k' + 1, hk⟩] ++ post,
                        rfl, trivial, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, ?_⟩
            rw [hw_bs, hsub, hfr]; simp [List.append_assoc]
          exact hconcat hpmem hbmem
      let M' := tower k' m
      let idx : Fin bs.length → ℕ := fun r =>
        bitsToVal M' (fun q => if hq : q < M' then bBit r ⟨q, hq⟩ else false)
      have hidx_lt : ∀ r, idx r < 2 ^ M' := fun r => (bitsToVal_spec M' _).1
      have hidx_bit : ∀ r q (hq : q < M'), (idx r).testBit q = bBit r ⟨q, hq⟩ := by
        intro r q hq; have h := (bitsToVal_spec M' (fun i => if hi : i < M' then bBit r ⟨i, hi⟩ else false)).2 q hq
        simpa [hq] using h
      have hidx_carry : ∀ r q (hq : q < M'), carryBit (idx r) q = cBit r ⟨q, hq⟩ := by
        intro r q hq; have htp : 0 < tower k' m := tower_pos hm
        have hc0_r : (if h : 0 < M' then cBit r ⟨0, h⟩ else false) = true := by
          simp only [M', htp, ↓reduceDIte]; exact hc0 r
        have hcu := carry_chain_unique (fun i => if hi : i < M' then bBit r ⟨i, hi⟩ else false)
          (fun i => if hi : i < M' then cBit r ⟨i, hi⟩ else false)
          hc0_r
          (fun p hp => by
            simp only [hp, Nat.lt_of_succ_lt hp, ↓reduceDIte]
            exact hcs r p hp)
          q hq
        rw [Bool.eq_iff_iff, carryBit_iff]
        simpa [hq] using (iff_congr (forall₂_congr fun i hi => by
            simp only [Nat.lt_trans hi hq, ↓reduceDIte]
            rw [hidx_bit r i (Nat.lt_trans hi hq)])
          (Iff.rfl)).mp hcu.symm
      have hpos_bs : 0 < bs.length := List.length_pos_of_ne_nil hbs_ne
      have hidx0 : idx ⟨0, hpos_bs⟩ = 0 := by
        rw [← all_bits_false_iff_eq_zero (hidx_lt ⟨0, hpos_bs⟩)]; intro q hq; rw [hidx_bit ⟨0, hpos_bs⟩ q hq]
        by_contra htrue; have hbt : bBit ⟨0, hpos_bs⟩ ⟨q, hq⟩ = true := Bool.eq_true_of_not_eq_false htrue
        obtain ⟨preA, postA, hpre_no, _, _, hfr⟩ := frame_delim_split_at hk' (hlfVec ⟨0, hpos_bs⟩) ⟨q, hq⟩
        have hb_mem : lfVec ⟨0, hpos_bs⟩ ⟨q, hq⟩ ∈ (bitAt K 2 ⟨0, by decide⟩ true).lang := by
          rw [bitAt_lang]; refine ⟨(hlfVec ⟨0, hpos_bs⟩ ⟨q, hq⟩).1, (hlfVec ⟨0, hpos_bs⟩ ⟨q, hq⟩).2, ?_⟩
          rw [hlf_pair ⟨0, hpos_bs⟩ ⟨q, hq⟩, hbt]; rfl
        have hbs_flat : bs.flatMap (· ++ [.mark ⟨k' + 1, hk⟩]) =
            (frame K m k' hk' (lfVec ⟨0, hpos_bs⟩) ++ payVec ⟨0, hpos_bs⟩) ++
              [.mark ⟨k' + 1, hk⟩] ++ (bs.drop 1).flatMap (· ++ [.mark ⟨k' + 1, hk⟩]) := by
          have hd : bs = bs[0] :: bs.drop 1 := by simpa using (List.getElem_cons_drop hpos_bs).symm
          conv_lhs => rw [hd, List.flatMap_cons, hbs_r ⟨0, hpos_bs⟩]
        apply hF0
        simp only [SFRegex.lang, mem_langConcat, Set.mem_singleton_iff, SFRegex.sigmaStar_lang, Set.mem_univ]
        refine ⟨[.mark ⟨k' + 1, hk⟩], _, rfl, ⟨preA, _, hpre_no, ⟨lfVec ⟨0, hpos_bs⟩ ⟨q, hq⟩, _, hb_mem,
              ⟨[.mark ⟨k', hk'⟩], postA ++ payVec ⟨0, hpos_bs⟩ ++ [.mark ⟨k' + 1, hk⟩] ++
                  (bs.drop 1).flatMap (· ++ [.mark ⟨k' + 1, hk⟩]),
                rfl, trivial, rfl⟩, rfl⟩, rfl⟩, ?_⟩
        rw [hw_bs, hbs_flat, hfr]; simp [List.append_assoc]
      let rLast : Fin bs.length := ⟨bs.length - 1, Nat.sub_lt hpos_bs (by decide)⟩
      have hidxLast : idx rLast = 2 ^ M' - 1 := by
        rw [← all_bits_true_iff_eq_pred (hidx_lt rLast)]; intro q hq; rw [hidx_bit rLast q hq]; by_contra hfalse
        have hbf : bBit rLast ⟨q, hq⟩ = false := Bool.eq_false_iff.mpr hfalse
        obtain ⟨preA, postA, hpre_no, hpost_no, _, hfr⟩ := frame_delim_split_at hk' (hlfVec rLast) ⟨q, hq⟩
        have hpost_full_no : (postA ++ payVec rLast) ∈ (noMarkGe K (k' + 1)).lang :=
          noMarkGe_append hpost_no (bits_mem_noMarkGe (hpayVec rLast).2.1)
        have hb_mem : lfVec rLast ⟨q, hq⟩ ∈ (bitAt K 2 ⟨0, by decide⟩ false).lang := by
          rw [bitAt_lang]; refine ⟨(hlfVec rLast ⟨q, hq⟩).1, (hlfVec rLast ⟨q, hq⟩).2, ?_⟩
          rw [hlf_pair rLast ⟨q, hq⟩, hbf]; rfl
        have hbs_last : bs = bs.take (bs.length - 1) ++ [bs[rLast.val]] := by
          have h1 := List.take_append_drop (bs.length - 1) bs
          have hd : bs.drop (bs.length - 1) = [bs[rLast.val]] := by
            rw [← List.getElem_cons_drop rLast.isLt, List.drop_of_length_le (by dsimp [rLast]; omega)]
          rw [hd] at h1; exact h1.symm
        obtain ⟨preB, hpreB_eq, _⟩ :=
          delim_cons_flatMap_eq_append (SM73Alpha.mark ⟨k' + 1, hk⟩) (bs.take (bs.length - 1))
        apply hLM
        simp only [SFRegex.lang, mem_langConcat, SFRegex.sigmaStar_lang, Set.mem_univ, Set.mem_singleton_iff]
        refine ⟨preB, _, trivial, ⟨[.mark ⟨k' + 1, hk⟩], _, rfl, ⟨preA, _, hpre_no,
              ⟨lfVec rLast ⟨q, hq⟩, _, hb_mem, ⟨[.mark ⟨k', hk'⟩], _, rfl,
                  ⟨postA ++ payVec rLast, [.mark ⟨k' + 1, hk⟩], hpost_full_no, rfl, rfl⟩,
                  rfl⟩, rfl⟩, rfl⟩, rfl⟩, ?_⟩
        rw [hw_bs]
        conv_rhs =>
          rw [hbs_last, List.flatMap_append, ← List.append_assoc [SM73Alpha.mark ⟨k' + 1, hk⟩],
            hpreB_eq, List.flatMap_cons, List.flatMap_nil, List.append_nil, hbs_r rLast, hfr]
        simp [List.append_assoc]
      have hidxNonLast : ∀ r : ℕ, (hr1 : r + 1 < bs.length) → idx ⟨r, Nat.lt_of_succ_lt hr1⟩ < 2 ^ M' - 1 := by
        intro r hr1; let rF : Fin bs.length := ⟨r, Nat.lt_of_succ_lt hr1⟩; by_contra hge
        have hlt_rF : idx rF < 2 ^ M' := hidx_lt rF; have hge_rF : 2 ^ M' - 1 ≤ idx rF := Nat.le_of_not_lt hge
        have heq_last : idx rF = 2 ^ M' - 1 := by omega
        have hM_pos : 0 < M' := tower_pos hm; let qL : Fin M' := ⟨M' - 1, Nat.sub_lt hM_pos (by decide)⟩
        have hall := (all_bits_true_iff_eq_pred (hidx_lt rF)).mpr heq_last
        have hbt : bBit rF qL = true := by rw [← hidx_bit rF qL.val qL.isLt]; exact hall qL.val qL.isLt
        have hct : cBit rF qL = true := by
          rw [← hidx_carry rF qL.val qL.isLt, Bool.eq_iff_iff, carryBit_iff]
          simpa using fun i hi => hall i (lt_trans hi qL.isLt)
        obtain ⟨preA, postA, _, _, hpost_nil, hfr⟩ := frame_delim_split_at hk' (hlfVec rF) qL
        have hpost0 : postA = [] := hpost_nil (by dsimp [qL]; omega); rw [hpost0, List.append_nil] at hfr
        obtain ⟨preW, postW, hsplitW⟩ := delim_adj_block_mem_split (SM73Alpha.mark ⟨k' + 1, hk⟩) hr1
        have hpr_mem : lfVec rF qL ∈ (pairRegex K true true).lang := by
          rw [pairRegex_lang, Set.mem_singleton_iff, hlf_pair rF qL, hbt, hct]
        have hpay_mem : payVec rF ∈ (bitsLen K wLeaf).lang := by
          rw [bitsLen_lang]; exact ⟨(hpayVec rF).1, (hpayVec rF).2.1⟩
        apply hNLM
        simp only [SFRegex.lang, mem_langConcat, SFRegex.sigmaStar_lang, Set.mem_univ,
          Set.mem_singleton_iff, SFRegex.sigmaPlus_lang, Set.mem_ofPred_eq]
        refine ⟨preW ++ [.mark ⟨k' + 1, hk⟩] ++ preA, _, trivial, ⟨lfVec rF qL, _, hpr_mem,
            ⟨[.mark ⟨k', hk'⟩], _, rfl, ⟨payVec rF, _, hpay_mem, ⟨[.mark ⟨k' + 1, hk⟩],
                  bs[r + 1] ++ [.mark ⟨k' + 1, hk⟩] ++ postW,
                  rfl, by simp, rfl⟩, rfl⟩, rfl⟩, rfl⟩, ?_⟩
        rw [hw_bs, hsplitW, hbs_r rF, hfr]; simp [List.append_assoc]
      have hidxInc : ∀ r : ℕ, (hr1 : r + 1 < bs.length) → idx ⟨r + 1, hr1⟩ = idx ⟨r, Nat.lt_of_succ_lt hr1⟩ + 1 := by
        intro r hr1; let r0 : Fin bs.length := ⟨r, Nat.lt_of_succ_lt hr1⟩; let r1 : Fin bs.length := ⟨r + 1, hr1⟩
        have hlt_succ : idx r0 + 1 < 2 ^ M' := by
          have := hidxNonLast r hr1; dsimp [r0]; omega
        refine eq_of_testBit_lt (hidx_lt r1) hlt_succ fun q hq => ?_
        rw [hidx_bit r1 q hq, testBit_succ_eq_xor, hidx_bit r0 q hq, hidx_carry r0 q hq]; by_contra hne
        have hneg : bBit r1 ⟨q, hq⟩ = !(xor (bBit r0 ⟨q, hq⟩) (cBit r0 ⟨q, hq⟩)) := by
          revert hne
          cases bBit r1 ⟨q, hq⟩ <;> cases bBit r0 ⟨q, hq⟩ <;>
            cases cBit r0 ⟨q, hq⟩ <;> simp
        obtain ⟨preW, postW, hsplitW⟩ := delim_adj_block_mem_split (SM73Alpha.mark ⟨k' + 1, hk⟩) hr1
        have hb_mem : lfVec r1 ⟨q, hq⟩ ∈
            (bitAt K 2 ⟨0, by decide⟩ (!(xor (bBit r0 ⟨q, hq⟩) (cBit r0 ⟨q, hq⟩)))).lang := by
          rw [bitAt_lang]; refine ⟨(hlfVec r1 ⟨q, hq⟩).1, (hlfVec r1 ⟨q, hq⟩).2, ?_⟩
          rw [hlf_pair r1 ⟨q, hq⟩, hneg]; rfl
        have hp_mem : lfVec r0 ⟨q, hq⟩ ∈ (pairRegex K (bBit r0 ⟨q, hq⟩) (cBit r0 ⟨q, hq⟩)).lang := by
          rw [pairRegex_lang, Set.mem_singleton_iff, hlf_pair]
        apply hInc
        cases k' with
        | zero =>
          have hq_m : q < m := Nat.lt_of_lt_of_eq hq (tower_zero m); let q₀ : Fin (tower 0 m) := ⟨q, hq⟩
          have hpow_fr : ∀ (lf : Fin (tower 0 m) → List (SM73Alpha K)), frame K m 0 hk' lf = [.mark ⟨0, hk'⟩] ++
                  ((List.finRange (tower 0 m)).take q).flatMap (fun p => lf p ++ [.mark ⟨0, hk'⟩]) ++
                  lf q₀ ++ [.mark ⟨0, hk'⟩] ++
                  ((List.finRange (tower 0 m)).drop (q + 1)).flatMap (fun p => lf p ++ [.mark ⟨0, hk'⟩]) := by
            intro lf
            have hf_take : List.finRange (tower 0 m) = (List.finRange (tower 0 m)).take q ++ [q₀] ++
                  (List.finRange (tower 0 m)).drop (q + 1) := by
              have h1 := List.take_append_drop q (List.finRange (tower 0 m))
              have hd : (List.finRange (tower 0 m)).drop q = q₀ :: (List.finRange (tower 0 m)).drop (q + 1) := by
                rw [← List.getElem_cons_drop (List.length_finRange.symm ▸ hq), List.getElem_finRange]; rfl
              rw [hd, ← List.singleton_append, ← List.append_assoc] at h1; exact h1.symm
            have hfr_unfold : frame K m 0 hk' lf = [.mark ⟨0, hk'⟩] ++
                (List.finRange (tower 0 m)).flatMap (fun p => lf p ++ [.mark ⟨0, hk'⟩]) := rfl
            rw [hfr_unfold]
            conv_lhs =>
              rw [hf_take, List.flatMap_append, List.flatMap_append, List.flatMap_cons,
                List.flatMap_nil, List.append_nil]
            simp [List.append_assoc]
          have hpow_blk : ∀ (lf : Fin (tower 0 m) → List (SM73Alpha K))
              (hlf : ∀ p, (lf p).length = 2 ∧ ∀ c ∈ lf p, c = .b0 ∨ c = .b1)
              (ps : List (Fin (tower 0 m))),
              (ps.flatMap (fun p => lf p ++ [.mark ⟨0, hk'⟩])) ∈
                langPow (SFRegex.concat (bitsLen K 2) (.char (.mark ⟨0, hk'⟩))).lang ps.length := by
            intro lf hlf ps; rw [mem_blk0Pow_iff]
            refine ⟨ps.map lf, by rw [List.length_map], fun b hb => ?_, ?_⟩
            · rcases List.mem_map.mp hb with ⟨p, _, rfl⟩; exact hlf p
            · rw [List.flatMap_map]
          have hlen1 : ((List.finRange (tower 0 m)).take q).length = q := by
            rw [List.length_take, List.length_finRange]; omega
          have hlen2 : ((List.finRange (tower 0 m)).drop (q + 1)).length = m - 1 - q := by
            rw [List.length_drop, List.length_finRange, tower_zero]; omega
          dsimp only [bfIncRegex]; rw [SFRegex.mem_unionList_lang]
          refine ⟨bfIncZeroTerm K m hk wLeaf ⟨q, hq_m⟩ (bBit r0 ⟨q, hq⟩) (cBit r0 ⟨q, hq⟩), ?_, ?_⟩
          · dsimp only [bfIncZeroList]; refine List.mem_flatMap.mpr ⟨⟨q, hq_m⟩, List.mem_finRange _, ?_⟩
            cases bBit r0 ⟨q, hq⟩ <;> cases cBit r0 ⟨q, hq⟩ <;> simp
          · have hpay0 : payVec r0 ∈ (bitsLen K wLeaf).lang := by
              rw [bitsLen_lang]; exact ⟨(hpayVec r0).1, (hpayVec r0).2.1⟩
            have hconc : ∀ {b0 c0 : Bool}, lfVec r0 ⟨q, hq⟩ ∈ (pairRegex K b0 c0).lang →
                lfVec r1 ⟨q, hq⟩ ∈ (bitAt K 2 ⟨0, by decide⟩ (!(xor b0 c0))).lang →
                w ∈ (bfIncZeroTerm K m hk wLeaf ⟨q, hq_m⟩ b0 c0).lang := by
              intro b0 c0 hpL hbR; dsimp only [bfIncZeroTerm]
              simp only [SFRegex.lang, mem_langConcat, SFRegex.sigmaStar_lang, Set.mem_univ,
                Set.mem_singleton_iff, SFRegex.pow_lang]
              refine ⟨preW, _, trivial, ⟨[.mark ⟨1, hk⟩], _, rfl, ⟨[.mark ⟨0, hk'⟩], _, rfl,
                ⟨_, _, hlen1 ▸ hpow_blk (lfVec r0) (hlfVec r0) _, ⟨lfVec r0 ⟨q, hq⟩, _, hpL,
                    ⟨[.mark ⟨0, hk'⟩], _, rfl, ⟨_, _, hlen2 ▸ hpow_blk (lfVec r0) (hlfVec r0) _,
                        ⟨payVec r0, _, hpay0, ⟨[.mark ⟨1, hk⟩], _, rfl, ⟨[.mark ⟨0, hk'⟩], _, rfl,
                              ⟨_, _, hlen1 ▸ hpow_blk (lfVec r1) (hlfVec r1) _, ⟨lfVec r1 ⟨q, hq⟩, _, hbR,
                                  ⟨[.mark ⟨0, hk'⟩], ((List.finRange (tower 0 m)).drop (q + 1)).flatMap
                                      (fun p => lfVec r1 p ++ [.mark ⟨0, hk'⟩]) ++
                                      payVec r1 ++ [.mark ⟨1, hk⟩] ++ postW,
                                    rfl, trivial, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩,
                    rfl⟩, rfl⟩, rfl⟩, rfl⟩, ?_⟩
              rw [hw_bs, hsplitW, hbs_r r0, hbs_r r1, hpow_fr (lfVec r0), hpow_fr (lfVec r1)]
              simp [q₀, List.append_assoc]
            exact hconc hp_mem hb_mem
        | succ k'' =>
          have hk'' : k'' < K := Nat.lt_of_succ_lt hk'; let M₀ := tower k'' m
          let addrF (p : Fin (tower (k'' + 1) m)) : List (SM73Alpha K) :=
            frame K m k'' hk'' (fun i => pairBits (addrBits M₀ p.val i.val))
          have haddr_leaf : ∀ (p : Fin (tower (k'' + 1) m)) (i : Fin M₀),
              (pairBits (K := K) (addrBits M₀ p.val i.val)).length = 2 ∧
              ∀ c ∈ pairBits (K := K) (addrBits M₀ p.val i.val), c = .b0 ∨ c = .b1 :=
            fun p i => pairBits_valid K (addrBits M₀ p.val i.val)
          have haddr_no : ∀ p, addrF p ∈ (noMarkGe K (k'' + 1)).lang := fun p =>
            frame_mem_noMarkGe_succ hk'' (fun i c hc => (haddr_leaf p i).2 c hc)
          have hfr_split : ∀ (lf : Fin (tower (k'' + 1) m) → List (SM73Alpha K)),
              (∀ p, (lf p).length = 2 ∧ ∀ c ∈ lf p, c = .b0 ∨ c = .b1) →
              ∃ noPre noPost : List (SM73Alpha K), noPre ∈ (noMarkGe K (k'' + 2)).lang ∧
                noPost ∈ (noMarkGe K (k'' + 2)).lang ∧
                frame K m (k'' + 1) hk' lf = noPre ++ [.mark ⟨k'' + 1, hk'⟩] ++ addrF ⟨q, hq⟩ ++ lf ⟨q, hq⟩ ++
                    [.mark ⟨k'' + 1, hk'⟩] ++ noPost := by
            intro lf hlf
            have hf_take : List.finRange (tower (k'' + 1) m) =
                (List.finRange (tower (k'' + 1) m)).take q ++ [⟨q, hq⟩] ++
                  (List.finRange (tower (k'' + 1) m)).drop (q + 1) := by
              have h1 := List.take_append_drop q (List.finRange (tower (k'' + 1) m))
              have hd : (List.finRange (tower (k'' + 1) m)).drop q =
                  ⟨q, hq⟩ :: (List.finRange (tower (k'' + 1) m)).drop (q + 1) := by
                rw [← List.getElem_cons_drop (List.length_finRange.symm ▸ hq), List.getElem_finRange]; rfl
              rw [hd, ← List.singleton_append, ← List.append_assoc] at h1; exact h1.symm
            let blkF (p : Fin (tower (k'' + 1) m)) : List (SM73Alpha K) := addrF p ++ lf p
            have hblk_no : ∀ p, blkF p ∈ (noMarkGe K (k'' + 2)).lang := fun p =>
              noMarkGe_append (noMarkGe_mono (Nat.le_succ _) (haddr_no p)) (bits_mem_noMarkGe (hlf p).2)
            have hflat_no : ∀ ps : List (Fin (tower (k'' + 1) m)),
                (ps.flatMap (fun p => blkF p ++ [.mark ⟨k'' + 1, hk'⟩])) ∈ (noMarkGe K (k'' + 2)).lang := by
              intro ps; rw [noMarkGe_lang]; intro s hs hmem; obtain ⟨p, _, hc⟩ := List.mem_flatMap.mp hmem
              simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
              rcases hc with hb | hm_m
              · exact (noMarkGe_lang K (k'' + 2) _).mp (hblk_no p) s hs hb
              · have := congrArg Fin.val (SM73Alpha.mark.inj hm_m); dsimp at this; omega
            obtain ⟨noPre, hnoPre_eq, hnoPre_mem⟩ := delim_cons_flatMap_eq_append (SM73Alpha.mark ⟨k'' + 1, hk'⟩)
              (((List.finRange (tower (k'' + 1) m)).take q).map blkF)
            refine ⟨noPre, ((List.finRange (tower (k'' + 1) m)).drop (q + 1)).flatMap
                (fun p => blkF p ++ [.mark ⟨k'' + 1, hk'⟩]),
              ?_, hflat_no _, ?_⟩
            · rw [noMarkGe_lang]; intro s hs hmem
              rcases hnoPre_mem _ hmem with hm_m | ⟨b, hb, hcb⟩
              · have := congrArg Fin.val (SM73Alpha.mark.inj hm_m); dsimp at this; omega
              · rcases List.mem_map.mp hb with ⟨p, _, rfl⟩
                exact (noMarkGe_lang K (k'' + 2) _).mp (hblk_no p) s hs hcb
            · have htake_eq : ([SM73Alpha.mark ⟨k'' + 1, hk'⟩] ++
                  ((List.finRange (tower (k'' + 1) m)).take q).flatMap
                    (fun p => blkF p ++ [SM73Alpha.mark ⟨k'' + 1, hk'⟩])) =
                  noPre ++ [SM73Alpha.mark ⟨k'' + 1, hk'⟩] := by
                have h := hnoPre_eq; simp only [List.flatMap_map] at h; exact h
              change [SM73Alpha.mark ⟨k'' + 1, hk'⟩] ++ ((List.finRange (tower (k'' + 1) m)).flatMap
                    (fun p => blkF p ++ [SM73Alpha.mark ⟨k'' + 1, hk'⟩])) = _
              conv_lhs =>
                rw [hf_take, List.flatMap_append, List.flatMap_append, List.flatMap_cons,
                  List.flatMap_nil, List.append_nil,
                  ← List.append_assoc [SM73Alpha.mark ⟨k'' + 1, hk'⟩],
                  ← List.append_assoc [SM73Alpha.mark ⟨k'' + 1, hk'⟩], htake_eq]
              simp [blkF, List.append_assoc]
          obtain ⟨noL, noM₁, hnoL, hnoM₁, hfr0⟩ := hfr_split (lfVec r0) (hlfVec r0)
          obtain ⟨noM₂, noR, hnoM₂, hnoR, hfr1⟩ := hfr_split (lfVec r1) (hlfVec r1)
          have hnoM₁_pay : (noM₁ ++ payVec r0) ∈ (noMarkGe K (k'' + 2)).lang :=
            noMarkGe_append hnoM₁ (bits_mem_noMarkGe (hpayVec r0).2.1)
          let mid_sep := lfVec r0 ⟨q, hq⟩ ++ [.mark ⟨k'' + 1, hk'⟩] ++ (noM₁ ++ payVec r0) ++
            [.mark ⟨k'' + 2, hk⟩] ++ noM₂ ++ [.mark ⟨k'' + 1, hk'⟩]
          have hgood : GoodMidSep K (k'' + 1) mid_sep := ⟨lfVec r0 ⟨q, hq⟩, ⟨k'' + 1, hk'⟩, ⟨k'' + 1, hk'⟩,
              (noM₁ ++ payVec r0) ++ [.mark ⟨k'' + 2, hk⟩] ++ noM₂ ++ [.mark ⟨k'' + 1, hk'⟩],
              (hlfVec r0 ⟨q, hq⟩).2, le_refl _, le_refl _, by simp [mid_sep, List.append_assoc],
              by simpa [mid_sep, List.append_assoc] using getLast?_append_singleton
                  (lfVec r0 ⟨q, hq⟩ ++ [SM73Alpha.mark ⟨k'' + 1, hk'⟩] ++
                    (noM₁ ++ payVec r0) ++ [SM73Alpha.mark ⟨k'' + 2, hk⟩] ++ noM₂)
                  (SM73Alpha.mark ⟨k'' + 1, hk'⟩)⟩
          have hsame : (addrF ⟨q, hq⟩ ++ mid_sep ++ addrF ⟨q, hq⟩) ∈ (Same K m k'' hk'').lang :=
            (Same_lang_iff hk'' hm (haddr_leaf ⟨q, hq⟩) (haddr_leaf ⟨q, hq⟩) hgood).mpr rfl
          have hside : (addrF ⟨q, hq⟩ ++ mid_sep ++ addrF ⟨q, hq⟩ ++ lfVec r1 ⟨q, hq⟩) ∈
              (SFRegex.unionList (bfIncSuccSideList K k'' hk)).lang := by
            rw [SFRegex.mem_unionList_lang]
            refine ⟨bfIncSuccSideTerm K k'' hk (bBit r0 ⟨q, hq⟩) (cBit r0 ⟨q, hq⟩), ?_, ?_⟩
            · dsimp only [bfIncSuccSideList]; cases bBit r0 ⟨q, hq⟩ <;> cases cBit r0 ⟨q, hq⟩ <;> simp
            · have hside_concat : ∀ {b0 c0 : Bool},
                  lfVec r0 ⟨q, hq⟩ ∈ (pairRegex K b0 c0).lang →
                  lfVec r1 ⟨q, hq⟩ ∈ (bitAt K 2 ⟨0, by decide⟩ (!(xor b0 c0))).lang →
                  (addrF ⟨q, hq⟩ ++ mid_sep ++ addrF ⟨q, hq⟩ ++ lfVec r1 ⟨q, hq⟩) ∈
                    (bfIncSuccSideTerm K k'' hk b0 c0).lang := by
                intro b0 c0 hpL hbR; dsimp only [bfIncSuccSideTerm]
                simp only [SFRegex.lang, mem_langConcat, Set.mem_singleton_iff]
                exact ⟨addrF ⟨q, hq⟩, _, haddr_no _, ⟨lfVec r0 ⟨q, hq⟩, _, hpL, ⟨[.mark ⟨k'' + 1, hk'⟩], _, rfl,
                      ⟨noM₁ ++ payVec r0, _, hnoM₁_pay, ⟨[.mark ⟨k'' + 2, hk⟩], _, rfl, ⟨noM₂, _, hnoM₂,
                            ⟨[.mark ⟨k'' + 1, hk'⟩], _, rfl, ⟨addrF ⟨q, hq⟩, lfVec r1 ⟨q, hq⟩, haddr_no _, hbR, rfl⟩,
                              rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩,
                  by simp [mid_sep, List.append_assoc]⟩
              exact hside_concat hp_mem hb_mem
          dsimp only [bfIncRegex]
          simp only [SFRegex.lang, mem_langConcat, SFRegex.sigmaStar_lang, Set.mem_univ,
            Set.mem_singleton_iff, SFRegex.sfInter_lang, Set.mem_inter_iff, bitsLen_lang]
          refine ⟨preW, _, trivial, ⟨[.mark ⟨k'' + 2, hk⟩], _, rfl, ⟨noL, _, hnoL, ⟨[.mark ⟨k'' + 1, hk'⟩], _, rfl,
                  ⟨addrF ⟨q, hq⟩ ++ mid_sep ++ addrF ⟨q, hq⟩ ++ lfVec r1 ⟨q, hq⟩, _,
                    ⟨⟨addrF ⟨q, hq⟩ ++ mid_sep ++ addrF ⟨q, hq⟩, lfVec r1 ⟨q, hq⟩,
                        hsame, ⟨(hlfVec r1 ⟨q, hq⟩).1, (hlfVec r1 ⟨q, hq⟩).2⟩,
                        by simp [List.append_assoc]⟩, hside⟩,
                    ⟨[.mark ⟨k'' + 1, hk'⟩], _, rfl,
                      ⟨noR ++ payVec r1, _, noMarkGe_append hnoR (bits_mem_noMarkGe (hpayVec r1).2.1),
                        ⟨[.mark ⟨k'' + 2, hk⟩], postW,
                          rfl, trivial, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, ?_⟩
          rw [hw_bs, hsplitW, hbs_r r0, hbs_r r1, hfr0, hfr1]; simp [mid_sep, List.append_assoc]
      have hidx_eq : ∀ r : ℕ, (hr : r < bs.length) → idx ⟨r, hr⟩ = r := by
        intro r
        induction r with
        | zero => intro _; exact hidx0
        | succ r ih_r => intro hr; rw [hidxInc r hr, ih_r (Nat.lt_of_succ_lt hr)]
      have hlen_bs : bs.length = tower (k' + 1) m := by
        have hlast_eq := hidx_eq (bs.length - 1) rLast.isLt; rw [hidxLast] at hlast_eq
        have h2M : 2 ^ M' = tower (k' + 1) m := (tower_succ k' m).symm
        have hpos_t : 0 < tower (k' + 1) m := tower_pos hm; omega
      let leaf : Fin (tower (k' + 1) m) → List (SM73Alpha K) := fun r =>
        payVec ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hlen_bs.symm⟩
      have hleaf_spec : ∀ r, (leaf r).length = wLeaf ∧ (∀ c ∈ leaf r, c = .b0 ∨ c = .b1) ∧
          leaf r ∉ badLeaf.lang := fun r => hpayVec ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hlen_bs.symm⟩
      refine ⟨leaf, hleaf_spec, ?_⟩; let M_full := tower (k' + 1) m
      have hbs_map : bs = (List.finRange M_full).map (fun r =>
          frame K m k' hk' (fun q => pairBits (addrBits M' r.val q.val)) ++ leaf r) := by
        apply List.ext_getElem (by rw [List.length_map, List.length_finRange]; exact hlen_bs)
        intro r hr1 _; rw [List.getElem_map, List.getElem_finRange, hbs_r ⟨r, hr1⟩]; congr 1; congr 1; funext q
        rw [hlf_pair ⟨r, hr1⟩ q]
        have hrb : bBit ⟨r, hr1⟩ q = r.testBit q.val := by rw [← hidx_bit ⟨r, hr1⟩ q.val q.isLt, hidx_eq r hr1]
        have hrc : cBit ⟨r, hr1⟩ q = carryBit r q.val := by rw [← hidx_carry ⟨r, hr1⟩ q.val q.isLt, hidx_eq r hr1]
        rw [hrb, hrc]; rfl
      rw [hw_bs, hbs_map, List.flatMap_map]; rfl
    · rintro ⟨leaf, hleaf, rfl⟩; let M' := tower k' m; let M_full := tower (k' + 1) m
      let addrF (r : Fin M_full) : List (SM73Alpha K) :=
        frame K m k' hk' (fun q => pairBits (addrBits M' r.val q.val))
      have haddr_leaf : ∀ (r : Fin M_full) (q : Fin M'), (pairBits (K := K) (addrBits M' r.val q.val)).length = 2 ∧
          ∀ c ∈ pairBits (K := K) (addrBits M' r.val q.val), c = .b0 ∨ c = .b1 :=
        fun r q => pairBits_valid K (addrBits M' r.val q.val)
      have haddr_no : ∀ r, addrF r ∈ (noMarkGe K (k' + 1)).lang := fun r =>
        frame_mem_noMarkGe_succ hk' (fun q c hc => (haddr_leaf r q).2 c hc)
      let bsF : List (List (SM73Alpha K)) := (List.finRange M_full).map (fun r => addrF r ++ leaf r)
      have hw_bsF : frame K m (k' + 1) hk leaf = [.mark ⟨k' + 1, hk⟩] ++ bsF.flatMap (· ++ [.mark ⟨k' + 1, hk⟩]) := by
        simp only [frame, bsF, List.flatMap_map]; rfl
      have hbsF_no : ∀ b ∈ bsF, b ∈ (noMarkGe K (k' + 1)).lang := by
        intro b hb
        rcases List.mem_map.mp hb with ⟨r, _, rfl⟩
        exact noMarkGe_append (haddr_no r) (bits_mem_noMarkGe (hleaf r).2.1)
      have hbsF_not : ∀ b ∈ bsF, SM73Alpha.mark ⟨k' + 1, hk⟩ ∉ b := fun b hb hm1 =>
        (noMarkGe_lang K (k' + 1) b).mp (hbsF_no b hb) ⟨k' + 1, hk⟩ (le_refl _) hm1
      have hw_bits : ∀ (r : Fin M_full) (c : SM73Alpha K), c ∈ leaf r → c = .b0 ∨ c = .b1 :=
        fun r c hc => (hleaf r).2.1 c hc
      have hleaf_not_mark : ∀ (r : Fin M_full) (s : Fin K), SM73Alpha.mark s ∉ leaf r := by
        intro r s hm_l; rcases hw_bits r _ hm_l with h | h <;> cases h
      have hc_split_mem : ∀ {c : List (SM73Alpha K)}, SM73Alpha.mark ⟨k' + 1, hk⟩ ∉ c →
          ∀ u v, u ++ [.mark ⟨k' + 1, hk⟩] ++ c ++ v = frame K m (k' + 1) hk leaf →
          v ≠ [] → SM73Alpha.mark ⟨k' + 1, hk⟩ ∈ v := by
        intro c _ u v heq_w hv_ne
        have hgl : (u ++ [SM73Alpha.mark ⟨k' + 1, hk⟩] ++ c ++ v).getLast? = some (SM73Alpha.mark ⟨k' + 1, hk⟩) := by
          obtain ⟨mid, hfl⟩ := frame_head_last hk hm leaf; rw [heq_w, hfl]
          simpa [List.append_assoc] using getLast?_append_singleton ([SM73Alpha.mark ⟨k' + 1, hk⟩] ++ mid)
              (SM73Alpha.mark ⟨k' + 1, hk⟩)
        rw [List.getLast?_append_of_ne_nil _ hv_ne] at hgl; exact List.mem_of_mem_getLast? hgl
      have hextract_suffix : ∀ (r : Fin M_full) (x b rest : List (SM73Alpha K)),
          b.length = 2 → (∀ c ∈ b, c = .b0 ∨ c = .b1) →
          addrF r ++ leaf r = x ++ b ++ [.mark ⟨k', hk'⟩] ++ rest →
          ∃ q : Fin M', b = pairBits (addrBits M' r.val q.val) := by
        intro r x b rest hb_len hb_bits hblk_eq; let pfx := x ++ b ++ [SM73Alpha.mark ⟨k', hk'⟩]
        have hblk_pfx : addrF r ++ leaf r = pfx ++ rest := by simpa [pfx, List.append_assoc] using hblk_eq
        have hle_a : pfx.length ≤ (addrF r).length := by
          simpa [pfx] using prefix_mark_le_addr (hleaf_not_mark r ⟨k', hk'⟩) hblk_eq.symm
        have had : addrF r = pfx ++ (addrF r).drop pfx.length := by
          have ht := congrArg (List.take pfx.length) hblk_pfx
          rw [List.take_append_of_le_length hle_a, List.take_left] at ht
          have htd := List.take_append_drop pfx.length (addrF r); rw [ht] at htd; exact htd.symm
        obtain ⟨bsA, hbsA_len, hbsA_no, hbsA_q, hfr⟩ := frame_delim_spec hk' (haddr_leaf r)
        have hb_no : SM73Alpha.mark ⟨k', hk'⟩ ∉ b := fun hm0 => by
          rcases hb_bits _ hm0 with h | h <;> cases h
        have had_eq : x ++ b ++ [SM73Alpha.mark ⟨k', hk'⟩] ++ (addrF r).drop pfx.length =
            [SM73Alpha.mark ⟨k', hk'⟩] ++ bsA.flatMap (· ++ [SM73Alpha.mark ⟨k', hk'⟩]) :=
          calc x ++ b ++ [SM73Alpha.mark ⟨k', hk'⟩] ++ (addrF r).drop pfx.length
              = pfx ++ (addrF r).drop pfx.length := by simp [pfx, List.append_assoc]
            _ = addrF r := had.symm
            _ = _ := hfr
        obtain ⟨preA, _, _, pA, hbsA_eq, hblkA, _, _⟩ := delim_block_suffix_at (SM73Alpha.mark ⟨k', hk'⟩)
          (fun a ha => (noMarkGe_lang K k' a).mp (hbsA_no a ha) ⟨k', hk'⟩ (le_refl _))
          hb_no (by intro h0; have := congrArg List.length h0; simp [hb_len] at this) had_eq
        have hlt_q : preA.length < M' := by
          have hl := congrArg List.length hbsA_eq
          simp only [hbsA_len, List.length_append, List.length_cons, List.length_nil] at hl; omega
        obtain ⟨_, _, hsubq⟩ := hbsA_q ⟨preA.length, hlt_q⟩
        have hget : bsA[preA.length]? = some (pA ++ b) := by
          rw [hbsA_eq, List.append_assoc, List.getElem?_append_right (le_refl _),
            Nat.sub_self, List.singleton_append, List.getElem?_cons_zero, hblkA]
        rw [hget, Option.some.injEq] at hsubq
        exact ⟨⟨preA.length, hlt_q⟩, (leaf_from_block_suffix hb_len (by simp [pairBits]) hsubq).1⟩
      intro e he hmem_e
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hasMarkGe_lang] at hmem_e; obtain ⟨s, hs, hms⟩ := hmem_e
        exact frame_not_mem_mark_gt hk (fun r c hc => hw_bits r c hc) (by omega) hms
      · simp only [SFRegex.lang, Set.mem_compl_iff, mem_langConcat, Set.mem_singleton_iff,
          SFRegex.sigmaStar_lang, Set.mem_univ] at hmem_e
        obtain ⟨mid, hfl⟩ := frame_head_last hk hm leaf
        exact hmem_e ⟨[.mark ⟨k' + 1, hk⟩], _, rfl,
          ⟨mid, [.mark ⟨k' + 1, hk⟩], trivial, rfl, rfl⟩, by simpa [List.append_assoc] using hfl.symm⟩
      · simp only [SFRegex.lang, mem_langConcat, SFRegex.sigmaStar_lang, Set.mem_univ,
          Set.mem_singleton_iff, SFRegex.sfInter_lang, Set.mem_inter_iff,
          Set.mem_compl_iff, bitsLen_lang] at hmem_e
        obtain ⟨_, t1, _, ⟨m1, t2, hm1, ⟨blk, t3, ⟨hblk_no, hblk_bad⟩,
          ⟨m2, post, hm2, _, ht3⟩, ht2⟩, ht1⟩, heq⟩ := hmem_e
        subst hm1 hm2 ht3 ht2 ht1
        have hblk_not : SM73Alpha.mark ⟨k' + 1, hk⟩ ∉ blk := fun hm1 =>
          (noMarkGe_lang K (k' + 1) blk).mp hblk_no ⟨k' + 1, hk⟩ (le_refl _) hm1
        obtain ⟨_, _, hbs_eq, _, _⟩ := delim_split_subblock (SM73Alpha.mark ⟨k' + 1, hk⟩)
          hbsF_not hblk_not (by simpa [hw_bsF, List.append_assoc] using heq)
        have hmem_bsF : blk ∈ bsF := by rw [hbs_eq]; simp
        rcases List.mem_map.mp hmem_bsF with ⟨r, _, rfl⟩
        apply hblk_bad; refine ⟨addrF r, leaf r, ?_, ⟨⟨(hleaf r).1, (hleaf r).2.1⟩, (hleaf r).2.2⟩, rfl⟩
        exact (ih hk' .empty (addrF r)).mpr ⟨_, fun q => ⟨(haddr_leaf r q).1, (haddr_leaf r q).2,
            fun h => False.elim (by cases h)⟩, rfl⟩
      · simp only [SFRegex.lang, mem_langConcat, SFRegex.sigmaStar_lang, Set.mem_univ,
          Set.mem_singleton_iff, bitAt_lang] at hmem_e
        obtain ⟨u, t1, _, ⟨m1, t2, hm1, ⟨m0, t3, hm0, ⟨x, t4, hx, ⟨b, t5, hb,
          ⟨m0', v, hm0', _, ht5⟩, ht4⟩, ht3⟩, ht2⟩, ht1⟩, heq⟩ := hmem_e
        subst hm1 hm0 hm0' ht5 ht4 ht3 ht2 ht1
        have hc_not : SM73Alpha.mark ⟨k' + 1, hk⟩ ∉ [.mark ⟨k', hk'⟩] ++ x ++ b ++ [.mark ⟨k', hk'⟩] := by
          intro hm1; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm1
          rcases hm1 with ((hm' | hmx) | hmb) | hm'
          · have := congrArg Fin.val (SM73Alpha.mark.inj hm'); dsimp at this; omega
          · exact (noMarkGe_lang K k' x).mp hx ⟨k' + 1, hk⟩ (Nat.le_succ k') hmx
          · rcases hb.2.1 _ hmb with h | h <;> cases h
          · have := congrArg Fin.val (SM73Alpha.mark.inj hm'); dsimp at this; omega
        have hv_mem := hc_split_mem hc_not u v (by simpa [List.append_assoc] using heq)
          (by intro h0; subst h0
              obtain ⟨mid, hfl⟩ := frame_head_last hk hm leaf; rw [hfl] at heq; have hgl := congrArg List.getLast? heq
              simp only [List.append_nil, ← List.append_assoc, getLast?_append_singleton] at hgl
              cases hgl)
        obtain ⟨v1, v2, hv1_not, rfl⟩ := first_split_of_mem (SM73Alpha.mark ⟨k' + 1, hk⟩) hv_mem
        have hsub_not : SM73Alpha.mark ⟨k' + 1, hk⟩ ∉
            ([.mark ⟨k', hk'⟩] ++ x ++ b ++ [.mark ⟨k', hk'⟩] ++ v1) := fun hm1 =>
          (List.mem_append.mp hm1).elim hc_not hv1_not
        obtain ⟨_, _, hbs_eq, _, _⟩ := delim_split_subblock (SM73Alpha.mark ⟨k' + 1, hk⟩)
          hbsF_not hsub_not (by simpa [hw_bsF, List.append_assoc] using heq)
        have hmem_bsF : ([.mark ⟨k', hk'⟩] ++ x ++ b ++ [.mark ⟨k', hk'⟩] ++ v1) ∈ bsF := by rw [hbs_eq]; simp
        rcases List.mem_map.mp hmem_bsF with ⟨r, _, hblk_eq⟩
        have hle_a := prefix_mark_le_addr (hleaf_not_mark r ⟨k', hk'⟩)
          (show ([SM73Alpha.mark ⟨k', hk'⟩] ++ x ++ b) ++ [SM73Alpha.mark ⟨k', hk'⟩] ++ v1 =
            addrF r ++ leaf r by rw [hblk_eq])
        let pfx0 := [SM73Alpha.mark ⟨k', hk'⟩] ++ x ++ b ++ [SM73Alpha.mark ⟨k', hk'⟩]
        have hdrop_a : addrF r = pfx0 ++ (addrF r).drop pfx0.length := by
          have ht := congrArg (List.take pfx0.length) hblk_eq
          rw [show [SM73Alpha.mark ⟨k', hk'⟩] ++ x ++ b ++ [SM73Alpha.mark ⟨k', hk'⟩] ++ v1 =
            pfx0 ++ v1 by simp [pfx0, List.append_assoc]] at ht
          rw [List.take_left, List.take_append_of_le_length (by simpa [pfx0] using hle_a)] at ht
          calc addrF r
              = (addrF r).take pfx0.length ++ (addrF r).drop pfx0.length := (List.take_append_drop _ _).symm
            _ = pfx0 ++ (addrF r).drop pfx0.length := by rw [ht]
        have hdrop_eq : [SM73Alpha.mark ⟨k', hk'⟩] ++ x ++ b ++ [SM73Alpha.mark ⟨k', hk'⟩] ++
            (addrF r).drop pfx0.length = addrF r := by
          rw [hdrop_a]; simp [pfx0, List.append_assoc]
        have hb_eq := frame_delim_first hk' hm (haddr_leaf r) hx ⟨hb.1, hb.2.1⟩ hdrop_eq
        have hbit1 := congrArg (·[1]?) hb_eq; rw [hb.2.2] at hbit1
        have hc0_eq : carryBit r.val 0 = true := by simp [carryBit_zero]
        simp [pairBits, addrBits, hc0_eq, boolSym] at hbit1
      · rw [SFRegex.mem_unionList_lang] at hmem_e
        obtain ⟨term, hterm, hmem_t⟩ := hmem_e; dsimp only [bfCarryStepList] at hterm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hterm
        have hstep : ∀ {b0 c0 : Bool}, frame K m (k' + 1) hk leaf ∈ (bfCarryStepTerm K k' hk b0 c0).lang → False := by
          intro b0 c0 hmem_c
          simp only [bfCarryStepTerm, SFRegex.lang, mem_langConcat, SFRegex.sigmaStar_lang,
            Set.mem_univ, pairRegex_lang, Set.mem_singleton_iff, bitAt_lang] at hmem_c
          obtain ⟨u, t1, _, ⟨pB, t2, hpB, ⟨m0, t3, hm0, ⟨x, t4, hx, ⟨b₁, t5, hb₁,
            ⟨m0', v, hm0', _, ht5⟩, ht4⟩, ht3⟩, ht2⟩, ht1⟩, heq⟩ := hmem_c
          subst hpB hm0 hm0' ht5 ht4 ht3 ht2 ht1
          let csub := pairBits (b0, c0) ++ [.mark ⟨k', hk'⟩] ++ x ++ b₁ ++ [.mark ⟨k', hk'⟩]
          have hc_not : SM73Alpha.mark ⟨k' + 1, hk⟩ ∉ csub := by
            intro hm1; simp only [csub, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm1
            rcases hm1 with (((hp | hm') | hmx) | hmb) | hm'
            · simp only [pairBits, List.mem_cons, List.not_mem_nil, or_false] at hp
              rcases hp with h | h <;> [cases b0; cases c0] <;> simp [boolSym] at h
            · have := congrArg Fin.val (SM73Alpha.mark.inj hm'); dsimp at this; omega
            · exact (noMarkGe_lang K k' x).mp hx ⟨k' + 1, hk⟩ (Nat.le_succ k') hmx
            · rcases hb₁.2.1 _ hmb with h | h <;> cases h
            · have := congrArg Fin.val (SM73Alpha.mark.inj hm'); dsimp at this; omega
          obtain ⟨r0, pL, pR, hbs_r⟩ := delim_subword_in_block (SM73Alpha.mark ⟨k' + 1, hk⟩)
            hbsF_not hc_not (by simp [csub]) (by simpa [csub, hw_bsF, List.append_assoc] using heq)
          let r : Fin M_full := ⟨r0.val, Nat.lt_of_lt_of_eq r0.isLt (by simp [bsF])⟩
          have hbs_rF : addrF r ++ leaf r = pL ++ csub ++ pR := by simpa [bsF, r] using hbs_r
          have hle_p := prefix_mark_le_addr (hleaf_not_mark r ⟨k', hk'⟩)
            (show (pL ++ pairBits (b0, c0) ++ [SM73Alpha.mark ⟨k', hk'⟩] ++ x ++ b₁) ++
              [SM73Alpha.mark ⟨k', hk'⟩] ++ pR = addrF r ++ leaf r by
              rw [hbs_rF]; simp [csub, List.append_assoc])
          have had : addrF r = (pL ++ pairBits (b0, c0)) ++ [SM73Alpha.mark ⟨k', hk'⟩] ++
              (x ++ b₁) ++ [SM73Alpha.mark ⟨k', hk'⟩] ++ (addrF r).drop (pL ++ csub).length := by
            have ht := congrArg (List.take (pL ++ csub).length) hbs_rF
            rw [List.take_append_of_le_length (by simpa [csub, List.append_assoc] using hle_p), List.take_left] at ht
            have htd := List.take_append_drop (pL ++ csub).length (addrF r)
            rw [ht] at htd; simpa [csub, List.append_assoc] using htd.symm
          obtain ⟨bsA, hbsA_len, hbsA_no, hbsA_q, hfr⟩ := frame_delim_spec hk' (haddr_leaf r)
          have hxb_not : SM73Alpha.mark ⟨k', hk'⟩ ∉ x ++ b₁ := fun hm0 => by
            rcases List.mem_append.mp hm0 with hmx | hmb
            · exact (noMarkGe_lang K k' x).mp hx ⟨k', hk'⟩ (le_refl _) hmx
            · rcases hb₁.2.1 _ hmb with h | h <;> cases h
          have had_eq : (pL ++ pairBits (b0, c0)) ++ [SM73Alpha.mark ⟨k', hk'⟩] ++ (x ++ b₁) ++
              [SM73Alpha.mark ⟨k', hk'⟩] ++ (addrF r).drop (pL ++ csub).length =
              [SM73Alpha.mark ⟨k', hk'⟩] ++ bsA.flatMap (· ++ [SM73Alpha.mark ⟨k', hk'⟩]) :=
            had.symm.trans hfr
          obtain ⟨preA, postA, hbsA_eq, hpreA_eq, _⟩ := delim_split_subblock (SM73Alpha.mark ⟨k', hk'⟩)
            (fun a ha => (noMarkGe_lang K k' a).mp (hbsA_no a ha) ⟨k', hk'⟩ (le_refl _))
            hxb_not had_eq
          have hpre_ne : preA ≠ [] := by
            intro h0; subst h0; have hl := congrArg List.length hpreA_eq
            simp only [List.flatMap_nil, List.append_nil, List.length_append, List.length_cons,
              List.length_nil, pairBits] at hl; omega
          have hlt_q : preA.length - 1 + 1 < M' := by
            have hl := congrArg List.length hbsA_eq; have hpos : 0 < preA.length := List.length_pos_of_ne_nil hpre_ne
            simp only [hbsA_len, List.length_append, List.length_cons, List.length_nil] at hl; omega
          let q := preA.length - 1
          have hq_lt_pre : q < preA.length := by
            have := List.length_pos_of_ne_nil hpre_ne; dsimp [q]; omega
          have hdl : preA = preA.dropLast ++ [preA.getLast hpre_ne] := (List.dropLast_append_getLast hpre_ne).symm
          have hlast_eq : preA.getLast hpre_ne = bsA[q] := by
            rw [List.getLast_eq_getElem hpre_ne]
            have hq_lt_A : q < bsA.length := by dsimp [q]; omega
            have hget : bsA[q]? = some preA[q] := by
              rw [hbsA_eq, List.append_assoc, List.getElem?_append_left hq_lt_pre, List.getElem?_eq_getElem hq_lt_pre]
            rw [List.getElem?_eq_getElem hq_lt_A, Option.some.injEq] at hget; exact hget.symm
          rw [hdl, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            ← List.append_assoc [SM73Alpha.mark ⟨k', hk'⟩]] at hpreA_eq
          have hstrip : ([SM73Alpha.mark ⟨k', hk'⟩] ++
              preA.dropLast.flatMap (· ++ [SM73Alpha.mark ⟨k', hk'⟩]) ++ preA.getLast hpre_ne) =
              pL ++ pairBits (b0, c0) :=
            List.append_cancel_right (bs := [SM73Alpha.mark ⟨k', hk'⟩])
              (by simpa [List.append_assoc] using hpreA_eq)
          obtain ⟨sub0, _, hsub0⟩ := hbsA_q ⟨q, Nat.lt_of_succ_lt hlt_q⟩
          rw [List.getElem?_eq_getElem (by dsimp [q]; omega), Option.some.injEq, ← hlast_eq] at hsub0
          rw [hsub0] at hstrip
          have hp0 := (leaf_from_block_suffix (by simp [pairBits]) (by simp [pairBits])
            (show ([SM73Alpha.mark ⟨k', hk'⟩] ++ preA.dropLast.flatMap (· ++ [SM73Alpha.mark ⟨k', hk'⟩]) ++ sub0) ++
              pairBits (addrBits M' r.val q) = pL ++ pairBits (b0, c0) by
              simpa [List.append_assoc] using hstrip)).1
          obtain ⟨_, _, hsub1⟩ := hbsA_q ⟨q + 1, hlt_q⟩
          have hget1 : bsA[q + 1]? = some (x ++ b₁) := by
            rw [hbsA_eq, List.append_assoc, List.getElem?_append_right (by dsimp [q]; omega),
              show q + 1 - preA.length = 0 by dsimp [q]; omega,
              List.singleton_append, List.getElem?_cons_zero]
          rw [hget1, Option.some.injEq] at hsub1
          have hp1 := (leaf_from_block_suffix hb₁.1 (by simp [pairBits]) hsub1).1
          have hpair0 := pairBits_injective hp0; have hbit1 := congrArg (·[1]?) hp1; rw [hb₁.2.2] at hbit1
          have hcb : carryBit r.val (q + 1) = (b0 && c0) := by
            rw [carryBit_succ]; exact congrArg₂ (· && ·) (congrArg Prod.fst hpair0) (congrArg Prod.snd hpair0)
          simp only [pairBits, addrBits, hcb] at hbit1; cases b0 <;> cases c0 <;> simp [boolSym] at hbit1
        rcases hterm with rfl | rfl | rfl | rfl <;> exact hstep hmem_t
      · simp only [SFRegex.lang, mem_langConcat, Set.mem_singleton_iff, bitAt_lang,
          SFRegex.sigmaStar_lang, Set.mem_univ] at hmem_e
        obtain ⟨m1, t1, hm1, ⟨x, t2, hx, ⟨b, t3, hb, ⟨m0, v, hm0, _, ht3⟩, ht2⟩, ht1⟩, heq⟩ := hmem_e
        subst hm1 hm0 ht3 ht2 ht1
        have hc_not : SM73Alpha.mark ⟨k' + 1, hk⟩ ∉ x ++ b ++ [.mark ⟨k', hk'⟩] := by
          intro hm1; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm1
          rcases hm1 with (hmx | hmb) | hm'
          · exact (noMarkGe_lang K (k' + 1) x).mp hx ⟨k' + 1, hk⟩ (le_refl _) hmx
          · rcases hb.2.1 _ hmb with h | h <;> cases h
          · have := congrArg Fin.val (SM73Alpha.mark.inj hm'); dsimp at this; omega
        have hv_mem := hc_split_mem hc_not [] v (by simpa [List.append_assoc] using heq)
          (by intro h0; subst h0
              obtain ⟨mid, hfl⟩ := frame_head_last hk hm leaf; rw [hfl] at heq; have hgl := congrArg List.getLast? heq
              simp only [List.append_nil, ← List.append_assoc, getLast?_append_singleton] at hgl
              cases hgl)
        obtain ⟨v1, v2, hv1_not, rfl⟩ := first_split_of_mem (SM73Alpha.mark ⟨k' + 1, hk⟩) hv_mem
        have hsub_not : SM73Alpha.mark ⟨k' + 1, hk⟩ ∉ (x ++ b ++ [.mark ⟨k', hk'⟩] ++ v1) :=
          fun hm1 => (List.mem_append.mp hm1).elim hc_not hv1_not
        obtain ⟨pre, _, hbs_eq, hpre_eq, _⟩ := delim_split_subblock (SM73Alpha.mark ⟨k' + 1, hk⟩) hbsF_not hsub_not
          (show [] ++ [SM73Alpha.mark ⟨k' + 1, hk⟩] ++ (x ++ b ++ [.mark ⟨k', hk'⟩] ++ v1) ++
              [SM73Alpha.mark ⟨k' + 1, hk⟩] ++ v2 =
              [SM73Alpha.mark ⟨k' + 1, hk⟩] ++ bsF.flatMap (· ++ [SM73Alpha.mark ⟨k' + 1, hk⟩]) by
            rw [← hw_bsF, ← heq]; simp [List.append_assoc])
        have hpre_nil : pre = [] := by
          cases pre with
          | nil => rfl
          | cons a as =>
            have hl := congrArg List.length hpre_eq
            simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at hl; omega
        subst hpre_nil
        have hblk0 : addrF ⟨0, tower_pos hm⟩ ++ leaf ⟨0, tower_pos hm⟩ =
            x ++ b ++ [SM73Alpha.mark ⟨k', hk'⟩] ++ v1 := by
          have h0 := congrArg (·[0]?) hbs_eq
          have hlt0 : 0 < (List.finRange M_full).length := by rw [List.length_finRange]; exact tower_pos hm
          simp only [bsF, List.nil_append, List.singleton_append, List.getElem?_cons_zero,
            List.getElem?_map, List.getElem?_eq_getElem hlt0, List.getElem_finRange,
            Option.map_some, Option.some.injEq] at h0
          exact h0
        obtain ⟨q, hp⟩ := hextract_suffix ⟨0, tower_pos hm⟩ x b v1 hb.1 hb.2.1 hblk0
        have hbit0 := congrArg (·[0]?) hp; rw [hb.2.2] at hbit0
        have hz0 : Nat.testBit 0 q.val = false := by simp
        simp [pairBits, addrBits, hz0, boolSym] at hbit0
      · simp only [SFRegex.lang, mem_langConcat, SFRegex.sigmaStar_lang, Set.mem_univ,
          Set.mem_singleton_iff, bitAt_lang] at hmem_e
        obtain ⟨u, t1, _, ⟨m1, t2, hm1, ⟨x, t3, hx, ⟨b, t4, hb,
          ⟨m0, t5, hm0, ⟨y, m1', hy, hm1', ht5⟩, ht4⟩, ht3⟩, ht2⟩, ht1⟩, heq⟩ := hmem_e
        subst hm1 hm0 hm1' ht5 ht4 ht3 ht2 ht1; let c := x ++ b ++ [.mark ⟨k', hk'⟩] ++ y
        have hc_not : SM73Alpha.mark ⟨k' + 1, hk⟩ ∉ c := by
          intro hm1; simp only [c, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm1
          rcases hm1 with ((hmx | hmb) | hm') | hmy
          · exact (noMarkGe_lang K (k' + 1) x).mp hx ⟨k' + 1, hk⟩ (le_refl _) hmx
          · rcases hb.2.1 _ hmb with h | h <;> cases h
          · have := congrArg Fin.val (SM73Alpha.mark.inj hm'); dsimp at this; omega
          · exact (noMarkGe_lang K (k' + 1) y).mp hy ⟨k' + 1, hk⟩ (le_refl _) hmy
        obtain ⟨pre, post, hbs_eq, _, hpost⟩ := delim_split_subblock (SM73Alpha.mark ⟨k' + 1, hk⟩)
          hbsF_not hc_not (by simpa [c, hw_bsF, List.append_assoc] using heq)
        have hpost_nil : post = [] := by
          cases post with
          | nil => rfl
          | cons p0 ps0 => have hl := congrArg List.length hpost; simp at hl
        subst hpost_nil; have hpos_M : 0 < M_full := tower_pos hm
        have hpre_len : pre.length = M_full - 1 := by
          have hl := congrArg List.length hbs_eq
          have hblen : bsF.length = M_full := by simp [bsF]
          simp only [hblen, List.length_append, List.length_cons, List.length_nil] at hl; omega
        let rLast : Fin M_full := ⟨M_full - 1, Nat.sub_lt hpos_M (by decide)⟩
        have hget : bsF[rLast.val]? = some c := by
          dsimp only [rLast]
          rw [hbs_eq, List.append_nil, ← hpre_len, List.getElem?_append_right (le_refl _),
            Nat.sub_self, List.getElem?_cons_zero]
        have hget_f : bsF[rLast.val]? = some (addrF rLast ++ leaf rLast) := by simp [bsF]
        rw [hget_f, Option.some.injEq] at hget; obtain ⟨q, hp⟩ := hextract_suffix rLast x b y hb.1 hb.2.1 hget
        have h2M : 2 ^ M' = M_full := (tower_succ k' m).symm
        have hlt_r : rLast.val < 2 ^ M' := by rw [h2M]; exact rLast.isLt
        have heq_r : rLast.val = 2 ^ M' - 1 := by rw [h2M]
        have hbt : rLast.val.testBit q.val = true := (all_bits_true_iff_eq_pred hlt_r).mpr heq_r q.val q.isLt
        have hbit0 := congrArg (·[0]?) hp; rw [hb.2.2] at hbit0; simp [pairBits, addrBits, hbt, boolSym] at hbit0
      · simp only [SFRegex.lang, mem_langConcat, SFRegex.sigmaStar_lang, Set.mem_univ,
          pairRegex_lang, Set.mem_singleton_iff, bitsLen_lang,
          SFRegex.sigmaPlus_lang, Set.mem_ofPred_eq] at hmem_e
        obtain ⟨u, t1, _, ⟨pB, t2, hpB, ⟨m0, t3, hm0, ⟨pay, t4, hpay,
          ⟨m1, post, hm1, hpost_ne, ht4⟩, ht3⟩, ht2⟩, ht1⟩, heq⟩ := hmem_e
        subst hpB hm0 hm1 ht4 ht3 ht2 ht1; let c := pairBits (true, true) ++ [.mark ⟨k', hk'⟩] ++ pay
        have hc_not : SM73Alpha.mark ⟨k' + 1, hk⟩ ∉ c := by
          intro hm1; simp only [c, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm1
          rcases hm1 with (hp | hm') | hmp
          · simp only [pairBits, List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with h | h <;> simp [boolSym] at h
          · have := congrArg Fin.val (SM73Alpha.mark.inj hm'); dsimp at this; omega
          · rcases hpay.2 _ hmp with h | h <;> cases h
        obtain ⟨pre, postB, blk, p, hbs_eq, hblk_p, _, hpostB⟩ :=
          delim_block_suffix_at (SM73Alpha.mark ⟨k' + 1, hk⟩) hbsF_not hc_not
            (by simp [c]) (by simpa [c, hw_bsF, List.append_assoc] using heq)
        have hpostB_ne : postB ≠ [] := by intro h0; subst h0; simp at hpostB; exact hpost_ne hpostB
        have hpos_pB : 0 < postB.length := List.length_pos_of_ne_nil hpostB_ne
        have hlt1 : pre.length + 1 < M_full := by
          have hl := congrArg List.length hbs_eq
          have hblen : bsF.length = M_full := by simp [bsF]
          simp only [hblen, List.length_append, List.length_cons, List.length_nil] at hl; omega
        let r : Fin M_full := ⟨pre.length, Nat.lt_of_succ_lt hlt1⟩
        have hget : bsF[r.val]? = some blk := by
          rw [hbs_eq, List.append_assoc, List.getElem?_append_right (le_refl _),
            Nat.sub_self, List.singleton_append, List.getElem?_cons_zero]
        have hget_f : bsF[r.val]? = some (addrF r ++ leaf r) := by simp [bsF]
        rw [hget_f, Option.some.injEq] at hget; let sfx := (p ++ pairBits (true, true)) ++ [SM73Alpha.mark ⟨k', hk'⟩]
        have hblk_sfx : addrF r ++ leaf r = sfx ++ pay := by rw [hget, hblk_p]; simp [c, sfx, List.append_assoc]
        have hlen_eq : sfx.length = (addrF r).length := by
          have hl := congrArg List.length hblk_sfx; simp only [List.length_append, (hleaf r).1, hpay.1] at hl; omega
        have had_eq : addrF r = sfx := by
          have ht := congrArg (List.take (addrF r).length) hblk_sfx
          rw [List.take_left, ← hlen_eq, List.take_left] at ht; exact ht
        obtain ⟨bsA, hbsA_len, hbsA_no, hbsA_q, hfr⟩ := frame_delim_spec hk' (haddr_leaf r)
        have had_sub : p ++ pairBits (true, true) ++ [SM73Alpha.mark ⟨k', hk'⟩] ++ [] =
            [SM73Alpha.mark ⟨k', hk'⟩] ++ bsA.flatMap (· ++ [SM73Alpha.mark ⟨k', hk'⟩]) :=
          calc p ++ pairBits (true, true) ++ [SM73Alpha.mark ⟨k', hk'⟩] ++ []
              = sfx := by simp [sfx, List.append_assoc]
            _ = addrF r := had_eq.symm
            _ = _ := hfr
        obtain ⟨preA, postA, xA, pA, hbsA_eq, hxA, _, hpostA⟩ := delim_block_suffix_at (SM73Alpha.mark ⟨k', hk'⟩)
          (fun a ha => (noMarkGe_lang K k' a).mp (hbsA_no a ha) ⟨k', hk'⟩ (le_refl _))
          (by simp only [pairBits, List.mem_cons, List.not_mem_nil, or_false]; intro hm0
              rcases hm0 with h | h <;> simp [boolSym] at h)
          (by simp [pairBits]) had_sub
        have hpostA_nil : postA = [] := by
          cases postA with
          | nil => rfl
          | cons p0 ps0 => have hl := congrArg List.length hpostA; simp at hl
        subst hpostA_nil; have hM'_pos : 0 < M' := tower_pos hm
        have hpreA_len : preA.length = M' - 1 := by
          have hl := congrArg List.length hbsA_eq
          simp only [hbsA_len, List.length_append, List.length_cons, List.length_nil] at hl; omega
        let qLast : Fin M' := ⟨M' - 1, Nat.sub_lt hM'_pos (by decide)⟩; obtain ⟨subQ, _, hsubQ⟩ := hbsA_q qLast
        have hgetA : bsA[qLast.val]? = some (pA ++ pairBits (true, true)) := by
          dsimp only [qLast]
          rw [hbsA_eq, List.append_nil, ← hpreA_len, List.getElem?_append_right (le_refl _),
            Nat.sub_self, List.getElem?_cons_zero, hxA]
        rw [hgetA, Option.some.injEq] at hsubQ
        have hp_last := (leaf_from_block_suffix (by simp [pairBits]) (by simp [pairBits]) hsubQ.symm).1
        have hpair := pairBits_injective hp_last
        have hbit_last : r.val.testBit (M' - 1) = true := congrArg Prod.fst hpair
        have hcar_last : carryBit r.val (M' - 1) = true := congrArg Prod.snd hpair
        have hall : ∀ i < M', r.val.testBit i = true := by
          intro i hi
          by_cases heq_i : i = M' - 1
          · subst heq_i; exact hbit_last
          · exact (carryBit_iff r.val (M' - 1)).mp hcar_last i (by omega)
        have h2M : 2 ^ M' = M_full := (tower_succ k' m).symm
        have hr_eq : r.val = 2 ^ M' - 1 := (all_bits_true_iff_eq_pred (by rw [h2M]; exact r.isLt)).mp hall
        have hpos_2M : 1 ≤ 2 ^ M' := Nat.one_le_two_pow
        have hfull_eq : r.val + 1 = M_full := by rw [hr_eq, ← h2M]; exact Nat.sub_add_cancel hpos_2M
        have : r.val = pre.length := rfl; omega
      · dsimp only [bfIncRegex] at hmem_e
        cases k' with
        | zero =>
          rw [SFRegex.mem_unionList_lang] at hmem_e; obtain ⟨term, hterm, hmem_t⟩ := hmem_e
          dsimp only [bfIncZeroList] at hterm
          rcases List.mem_flatMap.mp hterm with ⟨q, _, hterm_eq⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hterm_eq
          have hzero : ∀ {b0 c0 : Bool}, frame K m 1 hk leaf ∈ (bfIncZeroTerm K m hk wLeaf q b0 c0).lang → False := by
            intro b0 c0 hmc
            simp only [bfIncZeroTerm, SFRegex.lang, mem_langConcat, SFRegex.sigmaStar_lang,
              Set.mem_univ, Set.mem_singleton_iff, SFRegex.pow_lang,
              pairRegex_lang, bitsLen_lang, bitAt_lang] at hmc
            obtain ⟨pre, t1, _, ⟨m1a, t2, hm1a, ⟨m0a, t3, hm0a, ⟨mid1, t4, hmid1,
              ⟨pB, t5, hpB, ⟨m0b, t6, hm0b, ⟨mid2, t7, hmid2, ⟨pay, t8, hpay,
                ⟨m1b, t9, hm1b, ⟨m0c, t10, hm0c, ⟨mid3, t11, hmid3,
                  ⟨bR, t12, hbR, ⟨m0d, post, hm0d, _, ht12⟩, ht11⟩, ht10⟩, ht9⟩,
                ht8⟩, ht7⟩, ht6⟩, ht5⟩, ht4⟩, ht3⟩, ht2⟩, ht1⟩, heq⟩ := hmc
            subst hm1a hm0a hpB hm0b hm1b hm0c hm0d ht12 ht11 ht10 ht9 ht8 ht7 ht6 ht5 ht4 ht3 ht2 ht1
            change mid1 ∈ langPow (SFRegex.concat (bitsLen K 2) (.char (.mark ⟨0, hk'⟩))).lang q.val at hmid1
            change mid2 ∈ langPow (SFRegex.concat (bitsLen K 2) (.char (.mark ⟨0, hk'⟩))).lang
              (m - 1 - q.val) at hmid2
            change mid3 ∈ langPow (SFRegex.concat (bitsLen K 2) (.char (.mark ⟨0, hk'⟩))).lang q.val at hmid3
            rw [mem_blk0Pow_iff (hk := hk')] at hmid1 hmid2 hmid3; obtain ⟨blks1, hlen1, hblks1, rfl⟩ := hmid1
            obtain ⟨blks2, hlen2, hblks2, rfl⟩ := hmid2; obtain ⟨blks3, hlen3, hblks3, rfl⟩ := hmid3
            have hblk_not1 : ∀ {xs : List (List (SM73Alpha K))},
                (∀ x ∈ xs, x.length = 2 ∧ ∀ c ∈ x, c = .b0 ∨ c = .b1) →
                SM73Alpha.mark ⟨1, hk⟩ ∉ xs.flatMap (fun b => b ++ [.mark ⟨0, hk'⟩]) := by
              intro xs hxs hm1; obtain ⟨x, hx, hc⟩ := List.mem_flatMap.mp hm1
              simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
              rcases hc with hcx | hm0
              · rcases (hxs x hx).2 _ hcx with h | h <;> cases h
              · have := congrArg Fin.val (SM73Alpha.mark.inj hm0); dsimp at this; omega
            let xs1 := blks1 ++ [pairBits (b0, c0)] ++ blks2
            have hxs1_bits : ∀ x ∈ xs1, x.length = 2 ∧ ∀ c ∈ x, c = .b0 ∨ c = .b1 := by
              intro x hx; simp only [xs1, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with (h1 | rfl) | h2
              · exact hblks1 x h1
              · refine ⟨by simp [pairBits], fun c hc => ?_⟩
                simp only [pairBits, List.mem_cons, List.not_mem_nil, or_false] at hc
                rcases hc with rfl | rfl <;> [cases b0; cases c0] <;> simp [boolSym]
              · exact hblks2 x h2
            have hxs1_no : ∀ x ∈ xs1, SM73Alpha.mark ⟨0, hk'⟩ ∉ x := fun x hx hm0 => by
              rcases (hxs1_bits x hx).2 _ hm0 with h | h <;> cases h
            let blk0 := [.mark ⟨0, hk'⟩] ++ xs1.flatMap (· ++ [.mark ⟨0, hk'⟩]) ++ pay
            have hblk0_not1 : SM73Alpha.mark ⟨1, hk⟩ ∉ blk0 := by
              intro hm1
              rcases List.mem_append.mp hm1 with hpre_m | hpy
              · rcases List.mem_append.mp hpre_m with hm0 | hflat
                · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm0
                  exact absurd (congrArg Fin.val (SM73Alpha.mark.inj hm0)) (by dsimp; omega)
                · obtain ⟨x, hx, hcx⟩ := List.mem_flatMap.mp hflat
                  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hcx
                  rcases hcx with hcx | hm0
                  · rcases (hxs1_bits x hx).2 _ hcx with h | h <;> cases h
                  · exact absurd (congrArg Fin.val (SM73Alpha.mark.inj hm0)) (by dsimp; omega)
              · rcases hpay.2 _ hpy with h | h <;> cases h
            have hheq : pre ++ [.mark ⟨1, hk⟩] ++ blk0 ++ [.mark ⟨1, hk⟩] ++
                ([.mark ⟨0, hk'⟩] ++ (blks3 ++ [bR]).flatMap (· ++ [.mark ⟨0, hk'⟩]) ++ post) =
                [.mark ⟨1, hk⟩] ++ bsF.flatMap (· ++ [.mark ⟨1, hk⟩]) := by
              rw [← hw_bsF, ← heq]; simp [blk0, xs1, List.flatMap_append, List.append_assoc]
            obtain ⟨preF, postF, hbsF_eq, _, hpostF⟩ := delim_split_subblock
              (SM73Alpha.mark ⟨1, hk⟩) hbsF_not hblk0_not1 hheq
            have hpostF_ne : postF ≠ [] := by intro h0; subst h0; simp at hpostF
            cases postF with
            | nil => exact absurd rfl hpostF_ne
            | cons blkNext postTail =>
              have hlt1 : preF.length + 1 < M_full := by
                have hl := congrArg List.length hbsF_eq
                have hblen : bsF.length = M_full := by simp [bsF]
                simp only [hblen, List.length_append, List.length_cons] at hl; omega
              let r : Fin M_full := ⟨preF.length, Nat.lt_of_succ_lt hlt1⟩
              let r1 : Fin M_full := ⟨preF.length + 1, hlt1⟩
              have hget0 : bsF[r.val]? = some blk0 := by
                rw [hbsF_eq, List.append_assoc, List.getElem?_append_right (le_refl _),
                  Nat.sub_self, List.singleton_append, List.getElem?_cons_zero]
              have hget0_f : bsF[r.val]? = some (addrF r ++ leaf r) := by simp [bsF]
              rw [hget0_f, Option.some.injEq] at hget0
              have haddr_list : ∀ (idx : Fin M_full), addrF idx = [.mark ⟨0, hk'⟩] ++
                    ((List.finRange (tower 0 m)).map (fun j => pairBits (addrBits M' idx.val j.val))).flatMap
                      (· ++ [.mark ⟨0, hk'⟩]) := by
                intro idx; simp only [addrF, frame, List.flatMap_map, M']; rfl
              let xsR := (List.finRange (tower 0 m)).map (fun j => pairBits (K := K) (addrBits M' r.val j.val))
              have hxsR_no : ∀ x ∈ xsR, SM73Alpha.mark ⟨0, hk'⟩ ∉ x := by
                intro x hx hm0
                rcases List.mem_map.mp hx with ⟨j, _, rfl⟩
                rcases (haddr_leaf r j).2 _ hm0 with h | h <;> cases h
              have hflat0 : xs1.flatMap (· ++ [.mark ⟨0, hk'⟩]) ++ pay =
                  xsR.flatMap (· ++ [.mark ⟨0, hk'⟩]) ++ leaf r := by
                have h1 : [.mark ⟨0, hk'⟩] ++ (xs1.flatMap (· ++ [.mark ⟨0, hk'⟩]) ++ pay) =
                    [.mark ⟨0, hk'⟩] ++ (xsR.flatMap (· ++ [.mark ⟨0, hk'⟩]) ++ leaf r) := by
                  have h := hget0.symm; rw [haddr_list r] at h; simpa [blk0, xsR, List.append_assoc] using h
                exact List.append_cancel_left h1
              have hlen_xs1 : xs1.length = xsR.length := by
                simp [xs1, xsR, hlen1, hlen2, List.length_finRange, tower_zero]; omega
              have hpref0 := delim_flatMap_prefix_eq (SM73Alpha.mark ⟨0, hk'⟩)
                hxs1_no hxsR_no (le_of_eq hlen_xs1) hflat0
              rw [List.take_of_length_le (le_of_eq hlen_xs1.symm)] at hpref0
              have hq0 : xs1[q.val]? = xsR[q.val]? := by rw [hpref0]
              have hq_lt_R : q.val < xsR.length := by simp [xsR, List.length_finRange, tower_zero, q.isLt]
              have hq_xs1 : xs1[q.val]? = some (pairBits (b0, c0)) := by
                simp only [xs1, List.append_assoc]
                rw [List.getElem?_append_right (by omega), hlen1, Nat.sub_self,
                  List.singleton_append, List.getElem?_cons_zero]
              have hq_xsR : xsR[q.val]? = some (pairBits (addrBits M' r.val q.val)) := by
                simp only [xsR]; rw [List.getElem?_eq_getElem hq_lt_R, List.getElem_map, List.getElem_finRange]; rfl
              rw [hq_xs1, hq_xsR, Option.some.injEq] at hq0; have hp0 := pairBits_injective hq0
              have hb0_eq : b0 = r.val.testBit q.val := congrArg Prod.fst hp0
              have hc0_eq : c0 = carryBit r.val q.val := congrArg Prod.snd hp0
              have hget1 : bsF[r1.val]? = some blkNext := by
                dsimp only [r1]
                rw [hbsF_eq, List.append_assoc, List.getElem?_append_right (Nat.le_succ _),
                  show preF.length.succ - preF.length = 1 by omega]; rfl
              have hget1_f : bsF[r1.val]? = some (addrF r1 ++ leaf r1) := by simp [bsF]
              rw [hget1_f, Option.some.injEq] at hget1
              have hc3_eq : ([.mark ⟨0, hk'⟩] ++ (blks3 ++ [bR]).flatMap (· ++ [.mark ⟨0, hk'⟩])) ++ post =
                  ([.mark ⟨0, hk'⟩] ++ ((List.finRange (tower 0 m)).map
                      (fun j => pairBits (addrBits M' r1.val j.val))).flatMap
                      (· ++ [.mark ⟨0, hk'⟩])) ++
                    (leaf r1 ++ [.mark ⟨1, hk⟩] ++ postTail.flatMap (· ++ [.mark ⟨1, hk⟩])) := by
                simp only [List.flatMap_cons] at hpostF; rw [← hget1, haddr_list r1] at hpostF
                simpa [List.append_assoc] using hpostF.symm
              have hc3_drop : (blks3 ++ [bR]).flatMap (· ++ [.mark ⟨0, hk'⟩]) ++ post =
                  ((List.finRange (tower 0 m)).map (fun j => pairBits (K := K) (addrBits M' r1.val j.val))).flatMap
                    (· ++ [.mark ⟨0, hk'⟩]) ++
                  (leaf r1 ++ [.mark ⟨1, hk⟩] ++ postTail.flatMap (· ++ [.mark ⟨1, hk⟩])) :=
                List.append_cancel_left (as := [SM73Alpha.mark ⟨0, hk'⟩])
                  (by simpa [List.append_assoc] using hc3_eq)
              let xs3 := blks3 ++ [bR]
              let xsR1 := (List.finRange (tower 0 m)).map (fun j => pairBits (K := K) (addrBits M' r1.val j.val))
              have hxs3_no : ∀ x ∈ xs3, SM73Alpha.mark ⟨0, hk'⟩ ∉ x := by
                intro x hx hm0
                rcases List.mem_append.mp hx with h3 | hb
                · rcases (hblks3 x h3).2 _ hm0 with h | h <;> cases h
                · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
                  subst hb; rcases hbR.2.1 _ hm0 with h | h <;> cases h
              have hxsR1_no : ∀ x ∈ xsR1, SM73Alpha.mark ⟨0, hk'⟩ ∉ x := by
                intro x hx hm0
                rcases List.mem_map.mp hx with ⟨j, _, rfl⟩
                rcases (haddr_leaf r1 j).2 _ hm0 with h | h <;> cases h
              have hlen_le3 : xs3.length ≤ xsR1.length := by
                simp [xs3, xsR1, hlen3, List.length_finRange, tower_zero]; omega
              have hpref1 := delim_flatMap_prefix_eq (SM73Alpha.mark ⟨0, hk'⟩) hxs3_no hxsR1_no hlen_le3 hc3_drop
              have hq1 : xs3[q.val]? = (xsR1.take xs3.length)[q.val]? := congrArg (·[q.val]?) hpref1
              have hq_xs3 : xs3[q.val]? = some bR := by
                simp only [xs3]; rw [List.getElem?_append_right (by omega), hlen3, Nat.sub_self]; rfl
              have hq_xsR1 : (xsR1.take xs3.length)[q.val]? = some (pairBits (addrBits M' r1.val q.val)) := by
                rw [List.getElem?_take_of_lt (by simp [xs3, hlen3])]
                have hq_lt_R1 : q.val < xsR1.length := by
                  simp [xsR1, List.length_finRange, tower_zero, q.isLt]
                simp only [xsR1]; rw [List.getElem?_eq_getElem hq_lt_R1, List.getElem_map, List.getElem_finRange]; rfl
              rw [hq_xs3, hq_xsR1, Option.some.injEq] at hq1; have hbit1 := congrArg (·[0]?) hq1
              rw [hbR.2.2] at hbit1; have hr1_eq : r1.val = r.val + 1 := rfl; rw [hr1_eq] at hbit1
              have htb := testBit_succ_eq_xor r.val q.val
              simp only [pairBits, addrBits, htb, ← hb0_eq, ← hc0_eq] at hbit1
              cases b0 <;> cases c0 <;> simp [boolSym] at hbit1
          rcases hterm_eq with rfl | rfl | rfl | rfl <;> exact hzero hmem_t
        | succ k'' =>
          have hk'' : k'' < K := Nat.lt_of_succ_lt hk'
          simp only [SFRegex.lang, mem_langConcat, SFRegex.sigmaStar_lang, Set.mem_univ,
            Set.mem_singleton_iff, SFRegex.sfInter_lang, Set.mem_inter_iff, bitsLen_lang,
            SFRegex.mem_unionList_lang] at hmem_e
          obtain ⟨pre, t1, _, ⟨m2a, t2, hm2a, ⟨noL, t3, hnoL, ⟨m1a, t4, hm1a,
            ⟨x, t5, ⟨⟨uSame, bR', huSame, hbR', hx_same⟩, ⟨term, hterm, hmem_side⟩⟩,
            ⟨m1b, t6, hm1b, ⟨noR, t7, hnoR, ⟨m2b, post, hm2b, _, ht7⟩, ht6⟩, ht5⟩,
            ht4⟩, ht3⟩, ht2⟩, ht1⟩, heq⟩ := hmem_e
          subst hm2a hm1a hm1b hm2b ht7 ht6 ht5 ht4 ht3 ht2 ht1; dsimp only [bfIncSuccSideList] at hterm
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hterm
          have hsucc : ∀ {b0 c0 : Bool}, x ∈ (bfIncSuccSideTerm K k'' hk b0 c0).lang → False := by
            intro b0 c0 hside_m
            simp only [bfIncSuccSideTerm, SFRegex.lang, mem_langConcat,
              pairRegex_lang, Set.mem_singleton_iff, bitAt_lang] at hside_m
            obtain ⟨aL, s1, haL, ⟨pB, s2, hpB, ⟨m1c, s3, hm1c, ⟨noM1, s4, hnoM1,
              ⟨m2c, s5, hm2c, ⟨noM2, s6, hnoM2, ⟨m1d, s7, hm1d,
                ⟨aR, bR, haR, hbR, hs7⟩, hs6⟩, hs5⟩, hs4⟩, hs3⟩, hs2⟩, hs1⟩, hx_side⟩ := hside_m
            subst hpB hm1c hm2c hm1d hs7 hs6 hs5 hs4 hs3 hs2 hs1
            have huSame_eq : uSame = aL ++ pairBits (b0, c0) ++ [SM73Alpha.mark ⟨k'' + 1, hk'⟩] ++
                noM1 ++ [SM73Alpha.mark ⟨k'' + 2, hk⟩] ++ noM2 ++
                [SM73Alpha.mark ⟨k'' + 1, hk'⟩] ++ aR := by
              have hcomb : uSame ++ bR' = (aL ++ pairBits (b0, c0) ++ [SM73Alpha.mark ⟨k'' + 1, hk'⟩] ++
                    noM1 ++ [SM73Alpha.mark ⟨k'' + 2, hk⟩] ++ noM2 ++
                    [SM73Alpha.mark ⟨k'' + 1, hk'⟩] ++ aR) ++ bR := by
                simpa [List.append_assoc] using hx_same.trans hx_side.symm
              have htake := congrArg (List.take uSame.length) hcomb
              have hlen_u : uSame.length = (aL ++ pairBits (b0, c0) ++ [SM73Alpha.mark ⟨k'' + 1, hk'⟩] ++
                    noM1 ++ [SM73Alpha.mark ⟨k'' + 2, hk⟩] ++ noM2 ++
                    [SM73Alpha.mark ⟨k'' + 1, hk'⟩] ++ aR).length := by
                have hl := congrArg List.length hcomb; simp only [List.length_append, hbR'.1, hbR.1] at hl ⊢; omega
              rw [List.take_left, hlen_u, List.take_left] at htake; exact htake
            let blk1 := noL ++ [SM73Alpha.mark ⟨k'' + 1, hk'⟩] ++ aL ++ pairBits (b0, c0) ++
              [SM73Alpha.mark ⟨k'' + 1, hk'⟩] ++ noM1
            let blk2 := noM2 ++ [SM73Alpha.mark ⟨k'' + 1, hk'⟩] ++ aR ++ bR ++ [SM73Alpha.mark ⟨k'' + 1, hk'⟩] ++ noR
            have hblk1_not : SM73Alpha.mark ⟨k'' + 2, hk⟩ ∉ blk1 := by
              intro hm2; simp only [blk1, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm2
              rcases hm2 with ((((hL | hm1) | ha) | hpb) | hm1') | hm1n
              · exact (noMarkGe_lang K (k'' + 2) noL).mp hnoL ⟨k'' + 2, hk⟩ (le_refl _) hL
              · exact absurd (congrArg Fin.val (SM73Alpha.mark.inj hm1)) (by dsimp; omega)
              · exact (noMarkGe_lang K (k'' + 1) aL).mp haL ⟨k'' + 2, hk⟩ (Nat.le_succ _) ha
              · simp only [pairBits, List.mem_cons, List.not_mem_nil, or_false] at hpb
                rcases hpb with h | h <;> [cases b0; cases c0] <;> simp [boolSym] at h
              · exact absurd (congrArg Fin.val (SM73Alpha.mark.inj hm1')) (by dsimp; omega)
              · exact (noMarkGe_lang K (k'' + 2) noM1).mp hnoM1 ⟨k'' + 2, hk⟩ (le_refl _) hm1n
            have hblk2_not : SM73Alpha.mark ⟨k'' + 2, hk⟩ ∉ blk2 := by
              intro hm2; simp only [blk2, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm2
              rcases hm2 with ((((hM2 | hm1) | ha) | hb) | hm1') | hR
              · exact (noMarkGe_lang K (k'' + 2) noM2).mp hnoM2 ⟨k'' + 2, hk⟩ (le_refl _) hM2
              · exact absurd (congrArg Fin.val (SM73Alpha.mark.inj hm1)) (by dsimp; omega)
              · exact (noMarkGe_lang K (k'' + 1) aR).mp haR ⟨k'' + 2, hk⟩ (Nat.le_succ _) ha
              · rcases hbR.2.1 _ hb with h | h <;> cases h
              · exact absurd (congrArg Fin.val (SM73Alpha.mark.inj hm1')) (by dsimp; omega)
              · exact (noMarkGe_lang K (k'' + 2) noR).mp hnoR ⟨k'' + 2, hk⟩ (le_refl _) hR
            have hheq : pre ++ [SM73Alpha.mark ⟨k'' + 2, hk⟩] ++ blk1 ++
                [SM73Alpha.mark ⟨k'' + 2, hk⟩] ++ blk2 ++ [SM73Alpha.mark ⟨k'' + 2, hk⟩] ++ post =
                [SM73Alpha.mark ⟨k'' + 2, hk⟩] ++ bsF.flatMap (· ++ [SM73Alpha.mark ⟨k'' + 2, hk⟩]) := by
              rw [← hw_bsF, ← heq, ← hx_side]; simp [blk1, blk2, List.append_assoc]
            obtain ⟨preF, postF, hbsF_eq, _⟩ := delim_split_adj_subblocks
              (SM73Alpha.mark ⟨k'' + 2, hk⟩) hbsF_not hblk1_not hblk2_not hheq
            have hlt1 : preF.length + 1 < M_full := by
              have hl := congrArg List.length hbsF_eq
              have hblen : bsF.length = M_full := by simp [bsF]
              simp only [hblen, List.length_append, List.length_cons, List.length_nil] at hl; omega
            let r : Fin M_full := ⟨preF.length, Nat.lt_of_succ_lt hlt1⟩
            let r1 : Fin M_full := ⟨preF.length + 1, hlt1⟩
            have hget1 : bsF[r.val]? = some blk1 := by
              rw [hbsF_eq, List.append_assoc, List.getElem?_append_right (le_refl _),
                Nat.sub_self, List.cons_append, List.getElem?_cons_zero]
            have hget1_f : bsF[r.val]? = some (addrF r ++ leaf r) := by simp [bsF]
            rw [hget1_f, Option.some.injEq] at hget1
            have hget2 : bsF[r1.val]? = some blk2 := by
              rw [hbsF_eq, List.append_assoc, List.getElem?_append_right (by dsimp [r1]; omega),
                show r1.val - preF.length = 1 by dsimp [r1]; omega, List.cons_append,
                List.getElem?_cons_succ, List.singleton_append, List.getElem?_cons_zero]
            have hget2_f : bsF[r1.val]? = some (addrF r1 ++ leaf r1) := by simp [bsF]
            rw [hget2_f, Option.some.injEq] at hget2; let M₀ := tower k'' m
            let addrInner (q : Fin M') : List (SM73Alpha K) :=
              frame K m k'' hk'' (fun i => pairBits (addrBits M₀ q.val i.val))
            have haddrInner_leaf : ∀ (q : Fin M') (i : Fin M₀),
                (pairBits (K := K) (addrBits M₀ q.val i.val)).length = 2 ∧
                ∀ c ∈ pairBits (K := K) (addrBits M₀ q.val i.val), c = .b0 ∨ c = .b1 :=
              fun q i => pairBits_valid K (addrBits M₀ q.val i.val)
            have hextract_mid : ∀ (idx : Fin M_full) (uS aS bS vS : List (SM73Alpha K)),
                aS ∈ (noMarkGe K (k'' + 1)).lang →
                bS.length = 2 → (∀ c ∈ bS, c = .b0 ∨ c = .b1) →
                addrF idx ++ leaf idx = uS ++ [.mark ⟨k'' + 1, hk'⟩] ++ (aS ++ bS) ++ [.mark ⟨k'' + 1, hk'⟩] ++ vS →
                ∃ q : Fin M', aS = addrInner q ∧ bS = pairBits (addrBits M' idx.val q.val) := by
              intro idx uS aS bS vS haS hbS_len hbS_bits hmeq
              let pfx := uS ++ [SM73Alpha.mark ⟨k'' + 1, hk'⟩] ++ (aS ++ bS) ++ [SM73Alpha.mark ⟨k'' + 1, hk'⟩]
              have hmeq_pfx : addrF idx ++ leaf idx = pfx ++ vS := by simpa [pfx, List.append_assoc] using hmeq
              have hle_a : pfx.length ≤ (addrF idx).length := by
                simpa [pfx] using prefix_mark_le_addr (hleaf_not_mark idx ⟨k'' + 1, hk'⟩) hmeq.symm
              have had : addrF idx = pfx ++ (addrF idx).drop pfx.length := by
                have ht := congrArg (List.take pfx.length) hmeq_pfx
                rw [List.take_append_of_le_length hle_a, List.take_left] at ht
                have htd := List.take_append_drop pfx.length (addrF idx); rw [ht] at htd; exact htd.symm
              obtain ⟨bsA, hbsA_len, hbsA_no, hbsA_q, hfr⟩ := frame_delim_spec hk' (haddr_leaf idx)
              have hab_not : SM73Alpha.mark ⟨k'' + 1, hk'⟩ ∉ aS ++ bS := fun hm1 => by
                rcases List.mem_append.mp hm1 with hma | hmb
                · exact (noMarkGe_lang K (k'' + 1) aS).mp haS ⟨k'' + 1, hk'⟩ (le_refl _) hma
                · rcases hbS_bits _ hmb with h | h <;> cases h
              have had_sub : uS ++ [SM73Alpha.mark ⟨k'' + 1, hk'⟩] ++ (aS ++ bS) ++
                  [SM73Alpha.mark ⟨k'' + 1, hk'⟩] ++ (addrF idx).drop pfx.length =
                  [SM73Alpha.mark ⟨k'' + 1, hk'⟩] ++ bsA.flatMap (· ++ [SM73Alpha.mark ⟨k'' + 1, hk'⟩]) :=
                calc uS ++ [SM73Alpha.mark ⟨k'' + 1, hk'⟩] ++ (aS ++ bS) ++
                      [SM73Alpha.mark ⟨k'' + 1, hk'⟩] ++ (addrF idx).drop pfx.length
                    = pfx ++ (addrF idx).drop pfx.length := by simp [pfx, List.append_assoc]
                  _ = addrF idx := had.symm
                  _ = _ := hfr
              obtain ⟨preA, _, hbsA_eq, _, _⟩ := delim_split_subblock (SM73Alpha.mark ⟨k'' + 1, hk'⟩)
                (fun a ha => (noMarkGe_lang K (k'' + 1) a).mp (hbsA_no a ha)
                  ⟨k'' + 1, hk'⟩ (le_refl _)) hab_not had_sub
              have hlt_q : preA.length < M' := by
                have hl := congrArg List.length hbsA_eq
                simp only [hbsA_len, List.length_append, List.length_cons, List.length_nil] at hl; omega
              let q : Fin M' := ⟨preA.length, hlt_q⟩
              have hgetA : bsA[q.val]? = some (aS ++ bS) := by
                rw [hbsA_eq, List.append_assoc, List.getElem?_append_right (le_refl _),
                  Nat.sub_self, List.singleton_append, List.getElem?_cons_zero]
              have hgetA_f : bsA[q.val]? = some (addrInner q ++ pairBits (addrBits M' idx.val q.val)) := by
                have hq_bs : addrF idx = [SM73Alpha.mark ⟨k'' + 1, hk'⟩] ++ ((List.finRange M').map (fun i =>
                      addrInner i ++ pairBits (addrBits M' idx.val i.val))).flatMap
                      (· ++ [SM73Alpha.mark ⟨k'' + 1, hk'⟩]) := by
                  simp only [addrF, frame, addrInner, M₀, List.flatMap_map]; rfl
                have hdrop_f : bsA.flatMap (· ++ [SM73Alpha.mark ⟨k'' + 1, hk'⟩]) = ((List.finRange M').map (fun i =>
                      addrInner i ++ pairBits (addrBits M' idx.val i.val))).flatMap
                      (· ++ [SM73Alpha.mark ⟨k'' + 1, hk'⟩]) :=
                  List.append_cancel_left (hfr.symm.trans hq_bs)
                have hno_inner : ∀ y ∈ (List.finRange M').map (fun i =>
                    addrInner i ++ pairBits (addrBits M' idx.val i.val)),
                    SM73Alpha.mark ⟨k'' + 1, hk'⟩ ∉ y := by
                  intro y hy hm1
                  rcases List.mem_map.mp hy with ⟨i, _, rfl⟩
                  rcases List.mem_append.mp hm1 with hmi | hmp
                  · exact frame_not_mem_mark_gt hk'' (fun j c hc => (haddrInner_leaf i j).2 c hc)
                      (by dsimp; omega) hmi
                  · rcases (haddr_leaf idx i).2 _ hmp with h | h <;> cases h
                have hlen_bsA_eq : bsA.length = ((List.finRange M').map (fun i =>
                    addrInner i ++ pairBits (addrBits M' idx.val i.val))).length := by
                  rw [hbsA_len, List.length_map, List.length_finRange]
                have hdrop_f' : bsA.flatMap (· ++ [SM73Alpha.mark ⟨k'' + 1, hk'⟩]) ++ [] =
                    ((List.finRange M').map (fun i =>
                      addrInner i ++ pairBits (addrBits M' idx.val i.val))).flatMap
                      (· ++ [SM73Alpha.mark ⟨k'' + 1, hk'⟩]) ++ [] :=
                  congrArg (· ++ []) hdrop_f
                have hpref := delim_flatMap_prefix_eq (SM73Alpha.mark ⟨k'' + 1, hk'⟩)
                  (fun a ha => (noMarkGe_lang K (k'' + 1) a).mp (hbsA_no a ha) ⟨k'' + 1, hk'⟩ (le_refl _))
                  hno_inner (le_of_eq hlen_bsA_eq) hdrop_f'
                rw [List.take_of_length_le (le_of_eq hlen_bsA_eq.symm)] at hpref
                rw [hpref, List.getElem?_eq_getElem (by simp [List.length_finRange, q.isLt]),
                  List.getElem_map, List.getElem_finRange]
                rfl
              rw [hgetA_f, Option.some.injEq] at hgetA
              have hpair := leaf_from_block_suffix (by simp [pairBits]) hbS_len hgetA
              exact ⟨q, hpair.2.symm, hpair.1.symm⟩
            obtain ⟨qL, haL_eq, hbL_eq⟩ := hextract_mid r noL aL (pairBits (b0, c0)) noM1 haL
              (by simp [pairBits]) (pairBits_valid K (b0, c0)).2
              (by rw [hget1]; simp [blk1, List.append_assoc])
            obtain ⟨qR, haR_eq, hbR_eq⟩ := hextract_mid r1 noM2 aR bR noR haR
              hbR.1 hbR.2.1 (by rw [hget2]; simp [blk2, List.append_assoc])
            let mid_sep := pairBits (b0, c0) ++ [SM73Alpha.mark ⟨k'' + 1, hk'⟩] ++ noM1 ++
              [SM73Alpha.mark ⟨k'' + 2, hk⟩] ++ noM2 ++ [SM73Alpha.mark ⟨k'' + 1, hk'⟩]
            have hgl_mid : mid_sep.getLast? = some (SM73Alpha.mark ⟨k'' + 1, hk'⟩) := by
              dsimp only [mid_sep]; exact getLast?_append_singleton _ _
            have hgood : GoodMidSep K (k'' + 1) mid_sep := ⟨pairBits (b0, c0), ⟨k'' + 1, hk'⟩, ⟨k'' + 1, hk'⟩,
                noM1 ++ [SM73Alpha.mark ⟨k'' + 2, hk⟩] ++ noM2 ++ [SM73Alpha.mark ⟨k'' + 1, hk'⟩],
                (pairBits_valid K (b0, c0)).2,
                le_refl _, le_refl _, by simp [mid_sep, List.append_assoc], hgl_mid⟩
            have huSame_in : (addrInner qL ++ mid_sep ++ addrInner qR) ∈ (Same K m k'' hk'').lang := by
              rw [huSame_eq, haL_eq, haR_eq] at huSame; simpa [mid_sep, List.append_assoc] using huSame
            have hfn_eq := (Same_lang_iff hk'' hm (haddrInner_leaf qL) (haddrInner_leaf qR) hgood).mp huSame_in
            have hq_eq : qL = qR := by
              apply Fin.ext; apply eq_of_testBit_lt qL.isLt qR.isLt; intro i hi; have := congrFun hfn_eq ⟨i, hi⟩
              exact congrArg Prod.fst (pairBits_injective this)
            subst hq_eq; have hp0 := pairBits_injective hbL_eq
            have hb0_eq : b0 = r.val.testBit qL.val := congrArg Prod.fst hp0
            have hc0_eq : c0 = carryBit r.val qL.val := congrArg Prod.snd hp0
            have hbit1 := congrArg (·[0]?) hbR_eq; rw [hbR.2.2] at hbit1
            have hr1_eq : r1.val = r.val + 1 := rfl; rw [hr1_eq] at hbit1
            have htb := testBit_succ_eq_xor r.val qL.val
            simp only [pairBits, addrBits, htb, ← hb0_eq, ← hc0_eq] at hbit1
            cases b0 <;> cases c0 <;> simp [boolSym] at hbit1
          rcases hterm with rfl | rfl | rfl | rfl <;> exact hsucc hmem_side
/-- Unique level-`k` invalid-yardstick star-free regex over `SM73Alpha K` (`m ≥ 1`). -/
def nonYardstickRegex (K m k : ℕ) (hk : k < K) : SFRegex (SM73Alpha K) :=
  badFrameRegex K m k hk 2 (.compl (pairRegex K false false))
/-- Polynomial AST size bound for `nonYardstickRegex K m k hk`. -/
theorem nonYardstickRegex_size_le (K m k : ℕ) (hk : k < K) :
    (nonYardstickRegex K m k hk).size ≤ 4000 * (k + 1) ^ 2 * (K + m + 1) ^ 2 + 240 * (m + 1) + 4008 := by
  have h := badFrameRegex_size_le K m k hk 2 (.compl (pairRegex K false false))
  simp only [SFRegex.size, pairRegex_size] at h; dsimp only [nonYardstickRegex]; omega
/-- Linear negation-depth bound for `nonYardstickRegex K m k hk`. -/
theorem nonYardstickRegex_negDepth_le (K m k : ℕ) (hk : k < K) :
    (nonYardstickRegex K m k hk).negDepth ≤ 4 * k + 7 := by
  have h := badFrameRegex_negDepth_le K m k hk 2 (.compl (pairRegex K false false))
  simp only [SFRegex.negDepth, pairRegex_negDepth] at h; dsimp only [nonYardstickRegex]; omega
/-- Exact semantics of `nonYardstickRegex`: `w` avoids `nonYardstickRegex` iff `w = yardstickStr`. -/
theorem not_mem_nonYardstickRegex_iff {K m k : ℕ} (hk : k < K) (hm : 1 ≤ m) (w : List (SM73Alpha K)) :
    w ∉ (nonYardstickRegex K m k hk).lang ↔ w = yardstickStr K m k hk := by
  rw [nonYardstickRegex, badFrameRegex_lang_iff hk hm]; constructor
  · rintro ⟨leaf, hleaf, rfl⟩
    have hfun : leaf = fun _ => pairBits (false, false) := by
      funext i
      simpa [SFRegex.lang, Set.mem_compl_iff, not_not, pairRegex_lang, Set.mem_singleton_iff] using (hleaf i).2.2
    rw [hfun]; rfl
  · rintro rfl; refine ⟨fun _ => pairBits (false, false), fun _ => ?_, rfl⟩
    refine ⟨by simp [pairBits], fun c hc => ?_, ?_⟩
    · simp only [pairBits, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> simp [boolSym]
    · simp [SFRegex.lang, pairRegex_lang]
/-- Five-symbol compiled invalid-yardstick regex (`k`-level tower ruler with base `m`). -/
def nonYardstickRegexFive (m k : ℕ) : SFRegex FiveSym :=
  compileToFive (k + 1) (nonYardstickRegex (k + 1) m k (Nat.lt_succ_self k))
/-- Polynomial AST size bound for `nonYardstickRegexFive m k`. -/
theorem nonYardstickRegexFive_size_le (m k : ℕ) : (nonYardstickRegexFive m k).size ≤
      (4 * k + 219) * (4000 * (k + 1) ^ 2 * (k + m + 2) ^ 2 + 240 * (m + 1) + 4008) + (4 * k + 205) := by
  have hc := compileToFive_size_le (k + 1) (nonYardstickRegex (k + 1) m k (Nat.lt_succ_self k))
  have hn := nonYardstickRegex_size_le (k + 1) m k (Nat.lt_succ_self k); dsimp only [nonYardstickRegexFive]; nlinarith
/-- Linear negation-depth bound for `nonYardstickRegexFive m k`. -/
theorem nonYardstickRegexFive_negDepth_le (m k : ℕ) : (nonYardstickRegexFive m k).negDepth ≤ 12 * k + 26 := by
  have hc := compileToFive_negDepth_le (k + 1) (nonYardstickRegex (k + 1) m k (Nat.lt_succ_self k))
  have hn := nonYardstickRegex_negDepth_le (k + 1) m k (Nat.lt_succ_self k); dsimp only [nonYardstickRegexFive]; omega
private theorem encodeAlphaWord_length_ge {K : ℕ} (u : List (SM73Alpha K)) :
    u.length ≤ (encodeAlphaWord u).length := by
  induction u with
  | nil => simp [encodeAlphaWord]
  | cons a u ih =>
    simp only [encodeAlphaWord, List.length_cons, List.length_append]
    have ha := (encodeAlphaSym_length_bounds a).1; omega
/-- Over the fixed 5-symbol alphabet `FiveSym`, `.compl (nonYardstickRegexFive m k)` accepts the unique encoded
  yardstick word of length at least `tower k m`. -/
theorem nonYardstickRegexFive_unique_long {m k : ℕ} (hm : 1 ≤ m) :
    let u0 := encodeAlphaWord (yardstickStr (k + 1) m k (Nat.lt_succ_self k))
    ((nonYardstickRegexFive m k).compl).lang = ({u0} : Set (List FiveSym)) ∧ tower k m ≤ u0.length := by
  let hk : k < k + 1 := Nat.lt_succ_self k; let y := yardstickStr (k + 1) m k hk; let u0 := encodeAlphaWord y
  have hlen : tower k m ≤ u0.length := le_trans (yardstickStr_length_ge hk hm) (encodeAlphaWord_length_ge y)
  refine ⟨?_, hlen⟩
  ext w
  rw [SFRegex.lang, Set.mem_compl_iff, Set.mem_singleton_iff, nonYardstickRegexFive,
    compileToFive, SFRegex.lang, Set.mem_union, not_or]
  constructor
  · rintro ⟨hgood, hnon⟩; obtain ⟨u, rfl⟩ := (not_mem_badMarkerRegex_iff w).mp hgood
    have hu : u ∉ (nonYardstickRegex (k + 1) m k hk).lang := fun hmem =>
      hnon ((liftExact_lang _ (encodeAlphaWord u)).mpr ⟨u, hmem, rfl⟩)
    rw [(not_mem_nonYardstickRegex_iff hk hm u).mp hu]
  · rintro rfl; refine ⟨(not_mem_badMarkerRegex_iff (encodeAlphaWord y)).mpr ⟨y, rfl⟩, fun hmem => ?_⟩
    obtain ⟨u, hu, heq⟩ := (liftExact_lang _ _).mp hmem; have hyu : u = y := encodeAlphaWord_injective heq
    rw [hyu] at hu; exact ((not_mem_nonYardstickRegex_iff hk hm y).mpr rfl) hu
/-- Nondeterministic finite automaton (NFA) over alphabet `α`. -/
structure SM73NFA (α : Type*) where
  Q : Type
  [fintypeQ : Fintype Q]
  [decEqQ : DecidableEq Q]
  start : Q → Bool
  step : Q → α → Q → Bool
  accept : Q → Bool
attribute [instance] SM73NFA.fintypeQ SM73NFA.decEqQ
/-- Reachability predicate for `SM73NFA α` along a word `w`. -/
def SM73NFA.runFrom {α : Type*} (N : SM73NFA α) : N.Q → List α → N.Q → Prop
  | q, [], q' => q = q'
  | q, a :: w, q' => ∃ q1 : N.Q, N.step q a q1 = true ∧ N.runFrom q1 w q'
/-- Language accepted by an `SM73NFA α`. -/
def SM73NFA.lang {α : Type*} (N : SM73NFA α) : Set (List α) :=
  {w | ∃ q0 qf : N.Q, N.start q0 = true ∧ N.accept qf = true ∧ N.runFrom q0 w qf}
private theorem SM73NFA.runFrom_split {α : Type*} (N : SM73NFA α) :
    ∀ (u v : List α) (q q' : N.Q), N.runFrom q (u ++ v) q' ↔ ∃ qm : N.Q, N.runFrom q u qm ∧ N.runFrom qm v q'
  | [], v, q, q' => ⟨fun h => ⟨q, rfl, h⟩, fun ⟨_, rfl, h⟩ => h⟩
  | a :: u, v, q, q' => by
      constructor
      · rintro ⟨q1, hs, hr⟩; obtain ⟨qm, h1, h2⟩ := (N.runFrom_split u v q1 q').mp hr; exact ⟨qm, ⟨q1, hs, h1⟩, h2⟩
      · rintro ⟨qm, ⟨q1, hs, h1⟩, h2⟩; exact ⟨q1, hs, (N.runFrom_split u v q1 q').mpr ⟨qm, h1, h2⟩⟩
/-- Any nonempty language accepted by an NFA `N` contains a word of length `< Fintype.card N.Q`. -/
theorem SM73NFA.exists_short_word_lt_card {α : Type*} (N : SM73NFA α)
    (hne : N.lang.Nonempty) : ∃ w ∈ N.lang, w.length < Fintype.card N.Q := by
  classical
  obtain ⟨w0, hw0⟩ := hne; let P : ℕ → Prop := fun m => ∃ w ∈ N.lang, w.length = m
  let n := Nat.find (⟨w0.length, w0, hw0, rfl⟩ : ∃ m, P m)
  obtain ⟨w, hw_mem, hw_len⟩ := Nat.find_spec (⟨w0.length, w0, hw0, rfl⟩ : ∃ m, P m); refine ⟨w, hw_mem, ?_⟩
  by_contra hge
  have hle_c : Fintype.card N.Q ≤ w.length := Nat.le_of_not_lt hge; obtain ⟨q0, qf, hstart, hacc, hrun⟩ := hw_mem
  have hpath : ∀ (u : List α) (q : N.Q), N.runFrom q u qf → ∃ st : ℕ → N.Q, st 0 = q ∧ st u.length = qf ∧
        ∀ i j, i ≤ j → j ≤ u.length → N.runFrom (st i) ((u.take j).drop i) (st j) := by
    intro u
    induction u with
    | nil =>
      intro q hr
      exact ⟨fun _ => q, rfl, hr, fun i j hij hju => by
        simp only [List.length_nil] at hju
        obtain rfl : j = 0 := by omega
        obtain rfl : i = 0 := by omega
        exact rfl⟩
    | cons a u ih =>
      intro q hr; obtain ⟨q1, hs, hr1⟩ := hr; obtain ⟨st1, hst0, hstL, hsub⟩ := ih q1 hr1
      refine ⟨fun k => if k = 0 then q else st1 (k - 1), rfl, by simp [hstL], fun i j hij hju => ?_⟩
      cases i with
      | zero =>
        cases j with
        | zero => exact rfl
        | succ j' =>
          simp only [List.take_succ_cons, List.drop_zero]; refine ⟨q1, hs, ?_⟩
          rw [← hst0]; simpa using hsub 0 j' (Nat.zero_le _) (Nat.le_of_succ_le_succ hju)
      | succ i' =>
        cases j with
        | zero => omega
        | succ j' =>
          simpa [List.take_succ_cons, List.drop_succ_cons] using
            hsub i' j' (Nat.le_of_succ_le_succ hij) (Nat.le_of_succ_le_succ hju)
  obtain ⟨st, hst0, hstL, hseg⟩ := hpath w q0 hrun; let f : Fin (w.length + 1) → N.Q := fun i => st i.val
  have hnot_inj : ¬ Function.Injective f := fun hinj => by
    have hcard := Fintype.card_le_of_injective f hinj; rw [Fintype.card_fin] at hcard; omega
  rw [Function.Injective] at hnot_inj
  push Not at hnot_inj
  obtain ⟨i, j, hij_eq, hij_ne⟩ := hnot_inj
  have hcut : ∀ a b : Fin (w.length + 1), a.val < b.val → st a.val = st b.val → False := by
    intro a b hab heq; let w' := w.take a.val ++ w.drop b.val
    have hrun0 : N.runFrom q0 (w.take a.val) (st a.val) := by
      rw [← hst0]; simpa using hseg 0 a.val (Nat.zero_le _) (Nat.le_of_lt_succ a.isLt)
    have hrun1 : N.runFrom (st b.val) (w.drop b.val) qf := by
      rw [← hstL]; simpa [List.take_length] using hseg b.val w.length (Nat.le_of_lt_succ b.isLt) (le_refl _)
    have hw'_mem : w' ∈ N.lang := ⟨q0, qf, hstart, hacc, (N.runFrom_split (w.take a.val) (w.drop b.val) q0 qf).mpr
        ⟨st a.val, hrun0, heq ▸ hrun1⟩⟩
    have hw'_len : w'.length < n := by
      have h1 : (w.take a.val).length = a.val := List.length_take_of_le (Nat.le_of_lt_succ a.isLt)
      have h2 : (w.drop b.val).length = w.length - b.val := List.length_drop; have hb_lt := b.isLt
      have : w'.length < w.length := by simp only [w', List.length_append, h1, h2]; omega
      omega
    exact Nat.find_min (⟨w0.length, w0, hw0, rfl⟩ : ∃ m, P m) hw'_len ⟨w', hw'_mem, rfl⟩
  rcases lt_trichotomy i.val j.val with hlt | heq | hgt
  · exact hcut i j hlt hij_eq
  · exact hij_ne (Fin.ext heq)
  · exact hcut j i hgt hij_eq.symm
/-- Minimal deterministic finite automaton (DFA) over alphabet `α`. -/
structure SM73DFA (α : Type*) where
  Q : Type
  [fintypeQ : Fintype Q]
  [decEqQ : DecidableEq Q]
  start : Q
  step : Q → α → Q
  accept : Q → Bool
attribute [instance] SM73DFA.fintypeQ SM73DFA.decEqQ
/-- DFA transition extension to words `List α`. -/
def SM73DFA.run {α : Type*} (D : SM73DFA α) : D.Q → List α → D.Q
  | q, [] => q
  | q, a :: w => D.run (D.step q a) w
/-- Language accepted by a `SM73DFA α`. -/
def SM73DFA.lang {α : Type*} (D : SM73DFA α) : Set (List α) := {w | D.accept (D.run D.start w) = true}
/-- Embed a `SM73DFA α` as an equivalent `SM73NFA α` on the same state type `D.Q`. -/
def SM73DFA.toNFA {α : Type*} (D : SM73DFA α) : SM73NFA α where
  Q := D.Q
  start := fun q => decide (q = D.start)
  step := fun q a q' => decide (D.step q a = q')
  accept := D.accept
private theorem SM73DFA.toNFA_runFrom_iff {α : Type*} (D : SM73DFA α) :
    ∀ (w : List α) (q q' : D.Q), D.toNFA.runFrom q w q' ↔ D.run q w = q'
  | [], _, _ => Iff.rfl
  | a :: w, q, q' => by
      constructor
      · rintro ⟨q1, hst, hr⟩
        have hq1 : D.step q a = q1 := by simpa [SM73DFA.toNFA] using hst
        simpa [SM73DFA.run, hq1] using (D.toNFA_runFrom_iff w q1 q').mp hr
      · intro hr
        exact ⟨D.step q a, by simp [SM73DFA.toNFA], (D.toNFA_runFrom_iff w (D.step q a) q').mpr hr⟩
/-- Language preservation for `SM73DFA.toNFA`: `D.toNFA.lang = D.lang`. -/
theorem SM73DFA.toNFA_lang {α : Type*} (D : SM73DFA α) : D.toNFA.lang = D.lang := by
  ext w
  constructor
  · rintro ⟨q0, qf, hst, hacc, hr⟩
    have hq0 : q0 = D.start := by simpa [SM73DFA.toNFA] using hst
    have hqf : D.run D.start w = qf := by rw [← hq0]; exact (D.toNFA_runFrom_iff w q0 qf).mp hr
    change D.accept (D.run D.start w) = true; rwa [hqf]
  · intro hw
    exact ⟨D.start, D.run D.start w, by simp [SM73DFA.toNFA], hw,
      (D.toNFA_runFrom_iff w D.start (D.run D.start w)).mpr rfl⟩
/-- Any nonempty language accepted by a DFA `D` contains a word of length `< Fintype.card D.Q`. -/
theorem SM73DFA.exists_short_word_lt_card {α : Type*} (D : SM73DFA α)
    (hne : D.lang.Nonempty) : ∃ w ∈ D.lang, w.length < Fintype.card D.Q := by
  have h := D.toNFA.exists_short_word_lt_card (D.toNFA_lang.symm ▸ hne); rw [D.toNFA_lang] at h; exact h
/-- Any nonempty language denoted by a plain regex `e : PlainRegex α` contains a word of length at most `e.size`. -/
theorem plainRegex_exists_short_word_le_size {α : Type*} (e : PlainRegex α)
    (hne : e.lang.Nonempty) : ∃ w ∈ e.lang, w.length ≤ e.size := by
  induction e with
  | empty => simp [PlainRegex.lang] at hne
  | epsilon => exact ⟨[], rfl, by simp [PlainRegex.size]⟩
  | char a => exact ⟨[a], rfl, by simp [PlainRegex.size]⟩
  | union e₁ e₂ ih₁ ih₂ =>
    obtain ⟨w, hw⟩ := hne
    rcases hw with hw1 | hw2
    · obtain ⟨u, hu, hl⟩ := ih₁ ⟨w, hw1⟩; exact ⟨u, Or.inl hu, le_trans hl (by simp only [PlainRegex.size]; omega)⟩
    · obtain ⟨u, hu, hl⟩ := ih₂ ⟨w, hw2⟩; exact ⟨u, Or.inr hu, le_trans hl (by simp only [PlainRegex.size]; omega)⟩
  | concat e₁ e₂ ih₁ ih₂ =>
    obtain ⟨w, u, v, hu, hv, rfl⟩ := hne; obtain ⟨u', hu', hlu⟩ := ih₁ ⟨u, hu⟩; obtain ⟨v', hv', hlv⟩ := ih₂ ⟨v, hv⟩
    exact ⟨u' ++ v', ⟨u', v', hu', hv', rfl⟩, by simp only [List.length_append, PlainRegex.size]; omega⟩
  | star _ _ => exact ⟨[], ⟨0, rfl⟩, by simp [PlainRegex.size]⟩
/-- Non-elementary succinctness of star-free regexes over the fixed 5-symbol alphabet `FiveSym`: for every `k` and `m
  ≥ 1`, `.compl (nonYardstickRegexFive m k)` has polynomial size and linear negation depth `≤ 12 * k + 26`, yet
  accepts a nonempty language `{u0}` whose unique word has length `≥ tower k m`, forcing every equivalent
  `PlainRegex`, `SM73DFA`, and `SM73NFA` to have size / state count at least `tower k m` / `tower k m + 1`. -/
theorem sfRegex_non_elementary_succinctness {m k : ℕ} (hm : 1 ≤ m) :
    let E : SFRegex FiveSym := .compl (nonYardstickRegexFive m k)
    E.size ≤ (4 * k + 219) * (4000 * (k + 1) ^ 2 * (k + m + 2) ^ 2 + 240 * (m + 1) + 4008) + (4 * k + 206) ∧
    E.negDepth ≤ 12 * k + 27 ∧
    E.lang.Nonempty ∧
    (∀ w ∈ E.lang, tower k m ≤ w.length) ∧
    (∀ P : PlainRegex FiveSym, P.lang = E.lang → tower k m ≤ P.size) ∧
    (∀ D : SM73DFA FiveSym, D.lang = E.lang → tower k m + 1 ≤ Fintype.card D.Q) ∧
    (∀ N : SM73NFA FiveSym, N.lang = E.lang → tower k m + 1 ≤ Fintype.card N.Q) := by
  let E : SFRegex FiveSym := .compl (nonYardstickRegexFive m k)
  obtain ⟨hlang, hlen⟩ := nonYardstickRegexFive_unique_long (m := m) (k := k) hm
  have hlong : ∀ w ∈ E.lang, tower k m ≤ w.length := by
    intro w hw; rw [hlang, Set.mem_singleton_iff] at hw; rw [hw]; exact hlen
  have hne : E.lang.Nonempty := ⟨_, by rw [hlang]; exact rfl⟩
  refine ⟨?_, ?_, hne, hlong, ?_, ?_, ?_⟩
  · have := nonYardstickRegexFive_size_le m k; simp only [SFRegex.size]; omega
  · have := nonYardstickRegexFive_negDepth_le m k; simp only [SFRegex.negDepth]; omega
  · intro P hPE; obtain ⟨w, hw, hws⟩ := plainRegex_exists_short_word_le_size P (hPE ▸ hne); rw [hPE] at hw
    exact le_trans (hlong w hw) hws
  · intro D hDE
    obtain ⟨w, hw, hwc⟩ := D.exists_short_word_lt_card (hDE ▸ hne); rw [hDE] at hw; have := hlong w hw; omega
  · intro N hNE
    obtain ⟨w, hw, hwc⟩ := N.exists_short_word_lt_card (hNE ▸ hne); rw [hNE] at hw; have := hlong w hw; omega

/-! ### Section 4: Space-Bounded Turing Machines and `nonAcceptingCompRegex`
We formalize concrete single-tape deterministic Turing machines (`SM73TM`) over a fixed
8-symbol tape alphabet `SM73TapeSym`, prove the exact 3-cell local transition characterization
(`configCell_stepConfig`), and construct the polynomial-size star-free regex
`nonAcceptingCompRegexFive M x k` over `FiveSym` whose universality is equivalent to
`¬ M.acceptsInSpace x (tower k (max 1 x.length)) _`. -/
/-- Head movement direction for a single-tape deterministic Turing machine. -/
inductive SM73Dir : Type
  | left
  | stay
  | right
  deriving DecidableEq, Repr
/-- Fixed 8-symbol tape alphabet for single-tape Turing machines `SM73TM`. -/
inductive SM73TapeSym : Type
  | blank
  | b0
  | b1
  | sep
  | m0
  | m1
  | mSep
  | wall
  deriving DecidableEq, Repr
/-- Canonical code in `{0, …, 7}` for each `SM73TapeSym`. -/
def SM73TapeSym.toNat : SM73TapeSym → ℕ
  | .blank => 0 | .b0 => 1 | .b1 => 2 | .sep => 3
  | .m0 => 4 | .m1 => 5 | .mSep => 6 | .wall => 7
/-- Exhaustive computable list of all 8 tape symbols. -/
def SM73TapeSym.all : List SM73TapeSym := [.blank, .b0, .b1, .sep, .m0, .m1, .mSep, .wall]
/-- Every `SM73TapeSym` code is strictly less than `8 = 2 ^ 3`. -/
theorem SM73TapeSym.toNat_lt (g : SM73TapeSym) : g.toNat < 2 ^ 3 := by
  cases g <;> decide
/-- `SM73TapeSym.toNat` is injective. -/
theorem SM73TapeSym.toNat_injective {g₁ g₂ : SM73TapeSym} (h : g₁.toNat = g₂.toNat) : g₁ = g₂ := by
  cases g₁ <;> cases g₂ <;> first | rfl | cases h
/-- Every `SM73TapeSym` appears in `SM73TapeSym.all`. -/
theorem SM73TapeSym.mem_all (g : SM73TapeSym) : g ∈ SM73TapeSym.all := by
  cases g <;> simp [SM73TapeSym.all]
/-- Concrete single-tape deterministic Turing machine over `SM73TapeSym` with state set `Fin numStates`. Acceptance is
  sticky in `stepConfig`: once `qAccept` is reached, the configuration remains fixed. -/
structure SM73TM : Type where
  -- Number of control states (strictly positive).
  numStates : ℕ
  -- Positivity witness for `numStates`.
  numStates_pos : 0 < numStates
  -- Initial control state.
  qStart : Fin numStates
  -- Accepting control state.
  qAccept : Fin numStates
  -- Deterministic transition function `(state, read) ↦ (nextState, write, dir)`.
  step : Fin numStates → SM73TapeSym → Fin numStates × SM73TapeSym × SM73Dir
/-- A single annotated tape cell `(headState?, symbol)` in a configuration of `M`. -/
abbrev TapeCell (M : SM73TM) : Type := Option (Fin M.numStates) × SM73TapeSym
/-- Instantaneous configuration of `M` on a bounded tape of length `S`. -/
structure TMConfig (M : SM73TM) (S : ℕ) : Type where
  -- Current control state.
  state : Fin M.numStates
  -- Current tape head position in `Fin S`.
  head : Fin S
  -- Current tape contents across `Fin S`.
  tape : Fin S → SM73TapeSym
/-- Clamped single-step head movement on `Fin S`. -/
def moveHead {S : ℕ} (i : Fin S) : SM73Dir → Fin S
  | .left => ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
  | .stay => i
  | .right => if h : i.val + 1 < S then ⟨i.val + 1, h⟩ else i
/-- Initial configuration of `M` on binary input `x` inside a tape of length `S > 0`. -/
def SM73TM.initConfig (M : SM73TM) (x : List Bool) (S : ℕ) (hS : 0 < S) : TMConfig M S where
  state := M.qStart
  head := ⟨0, hS⟩
  tape := fun i => match x[i.val]? with | some false => .b0 | some true => .b1 | none => .blank
/-- Single deterministic step of `M` on a bounded tape (sticky once `qAccept` is reached). -/
def SM73TM.stepConfig (M : SM73TM) {S : ℕ} (C : TMConfig M S) : TMConfig M S := if C.state = M.qAccept then C
  else
    let res := M.step C.state (C.tape C.head)
    ⟨res.1, moveHead C.head res.2.2, Function.update C.tape C.head res.2.1⟩
/-- Configuration of `M` on input `x` in space `S` after `t` steps. -/
def SM73TM.runConfig (M : SM73TM) (x : List Bool) (S : ℕ) (hS : 0 < S) : ℕ → TMConfig M S
  | 0 => M.initConfig x S hS
  | t + 1 => M.stepConfig (M.runConfig x S hS t)
/-- `M` accepts `x` within space `S` iff some step reaches `M.qAccept`. -/
def SM73TM.acceptsInSpace (M : SM73TM) (x : List Bool) (S : ℕ) (hS : 0 < S) : Prop :=
  ∃ t : ℕ, (M.runConfig x S hS t).state = M.qAccept
/-- `M` accepts `x` within space `S` and time `T`. -/
def SM73TM.acceptsInSpaceTime (M : SM73TM) (x : List Bool) (S : ℕ) (hS : 0 < S) (T : ℕ) : Prop :=
  ∃ t ≤ T, (M.runConfig x S hS t).state = M.qAccept
/-- Annotated tape cell at position `i` of configuration `C`. -/
def configCell {M : SM73TM} {S : ℕ} (C : TMConfig M S) (i : Fin S) : TapeCell M :=
  (if C.head = i then some C.state else none, C.tape i)
/-- Next cell when the head is currently at `i` with `(q, g)`, parameterized by whether left/right boundaries are hit
  (`atLeft`, `atRight`). -/
def midHeadNext (M : SM73TM) (atLeft atRight : Bool) (q : Fin M.numStates) (g : SM73TapeSym) : TapeCell M :=
  if q = M.qAccept then (some q, g)
  else
    let res := M.step q g
    let stays : Bool := match res.2.2 with
      | .stay => true | .left => atLeft | .right => atRight
    (if stays then some res.1 else none, res.2.1)
/-- Next cell at `i` (with no head at `i` and tape symbol `g`) when the head is at `i - 1` with `(qL, gL)`. -/
def fromLeftNext (M : SM73TM) (qL : Fin M.numStates) (gL g : SM73TapeSym) : TapeCell M :=
  if qL ≠ M.qAccept ∧ (M.step qL gL).2.2 = .right then (some (M.step qL gL).1, g) else (none, g)
/-- Next cell at `i` (with no head at `i` and tape symbol `g`) when the head is at `i + 1` with `(qR, gR)`. -/
def fromRightNext (M : SM73TM) (qR : Fin M.numStates) (gR g : SM73TapeSym) : TapeCell M :=
  if qR ≠ M.qAccept ∧ (M.step qR gR).2.2 = .left then (some (M.step qR gR).1, g) else (none, g)
/-- Exact 4-case characterization of `configCell (M.stepConfig C) i` in terms of `C.head` relative to `i`. -/
theorem configCell_stepConfig_cases (M : SM73TM) {S : ℕ} (C : TMConfig M S) (i : Fin S) :
    (C.head = i → configCell (M.stepConfig C) i =
      midHeadNext M (decide (i.val = 0)) (decide (i.val + 1 = S)) C.state (C.tape i)) ∧
    (∀ _hL : 0 < i.val, C.head = ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ →
      configCell (M.stepConfig C) i = fromLeftNext M C.state (C.tape C.head) (C.tape i)) ∧
    (∀ hR : i.val + 1 < S, C.head = ⟨i.val + 1, hR⟩ →
      configCell (M.stepConfig C) i = fromRightNext M C.state (C.tape C.head) (C.tape i)) ∧
    (C.head ≠ i → (0 < i.val → C.head.val ≠ i.val - 1) → (i.val + 1 < S → C.head.val ≠ i.val + 1) →
      configCell (M.stepConfig C) i = (none, C.tape i)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hhi; simp only [SM73TM.stepConfig, configCell, midHeadNext]
    by_cases hacc : C.state = M.qAccept
    · simp [hacc, hhi]
    · simp only [hacc, ↓reduceIte, Function.update_apply, hhi]
      rcases hd : (M.step C.state (C.tape i)).2.2 with _ | _ | _
      · by_cases hz : i.val = 0
        · have hm : moveHead i .left = i := by apply Fin.ext; simp [moveHead, hz]
          simp [hz, hm]
        · have hm : moveHead i .left ≠ i := by
            intro he; have := congrArg Fin.val he; simp [moveHead] at this; omega
          simp [hz, hm]
      · simp [moveHead]
      · by_cases he : i.val + 1 = S
        · have hlt : ¬ i.val + 1 < S := by omega
          have hm : moveHead i .right = i := by simp [moveHead, hlt]
          simp [he, hm]
        · have hlt : i.val + 1 < S := by omega
          have hm : moveHead i .right ≠ i := by intro h0; have := congrArg Fin.val h0; simp [moveHead, hlt] at this
          simp [he, hm]
  · intro hL hhead
    have hne : C.head ≠ i := by intro h; rw [hhead] at h; have := congrArg Fin.val h; dsimp at this; omega
    simp only [SM73TM.stepConfig, configCell, fromLeftNext]
    by_cases hacc : C.state = M.qAccept
    · simp [hacc, hne]
    · simp only [hacc, ↓reduceIte, ne_eq, not_false_eq_true, true_and, Function.update_apply, hne.symm]
      rcases hd : (M.step C.state (C.tape C.head)).2.2 with _ | _ | _
      · have hm : moveHead C.head .left ≠ i := by
          intro h0; have := congrArg Fin.val h0; simp [moveHead, hhead] at this; omega
        simp [hm]
      · simp [moveHead, hne]
      · have hlt : i.val - 1 + 1 < S := by omega
        have hm : moveHead C.head .right = i := by apply Fin.ext; simp [moveHead, hhead, hlt]; omega
        simp [hm]
  · intro hR hhead
    have hne : C.head ≠ i := by intro h; rw [hhead] at h; have := congrArg Fin.val h; dsimp at this; omega
    simp only [SM73TM.stepConfig, configCell, fromRightNext]
    by_cases hacc : C.state = M.qAccept
    · simp [hacc, hne]
    · simp only [hacc, ↓reduceIte, ne_eq, not_false_eq_true, true_and, Function.update_apply, hne.symm]
      rcases hd : (M.step C.state (C.tape C.head)).2.2 with _ | _ | _
      · have hm : moveHead C.head .left = i := by
          apply Fin.ext; simp [moveHead, hhead]
        simp [hm]
      · simp [moveHead, hne]
      · have hm : moveHead C.head .right ≠ i := by
          intro h0; have := congrArg Fin.val h0; simp only [moveHead] at this
          split at this
          · simp [hhead] at this; omega
          · simp [hhead] at this
        simp [hm]
  · intro hne hneL hneR; simp only [SM73TM.stepConfig, configCell]
    by_cases hacc : C.state = M.qAccept
    · simp [hacc, hne]
    · simp only [hacc, ↓reduceIte, Function.update_apply, hne.symm]
      have hm : moveHead C.head (M.step C.state (C.tape C.head)).2.2 ≠ i := by
        intro h0; have hv := congrArg Fin.val h0
        rcases hd : (M.step C.state (C.tape C.head)).2.2 with _ | _ | _
        · rw [hd] at hv; simp [moveHead] at hv
          by_cases hz : C.head.val = 0
          · exact hne (Fin.ext (by omega))
          · exact hneR (by omega) (by omega)
        · rw [hd] at hv; exact hne (Fin.ext (by simpa [moveHead] using hv))
        · rw [hd] at hv; simp only [moveHead] at hv
          split at hv
          · dsimp at hv; exact hneL (by omega) (by omega)
          · exact hne (Fin.ext hv)
      simp [hm]
/-- Bit width used to encode `Option (Fin M.numStates)` (`0` for `none`, `q + 1` for `some q`). -/
def stateWidth (M : SM73TM) : ℕ := Nat.log 2 (M.numStates + 1) + 1
/-- Bit width of an encoded `TapeCell M` (`stateWidth M + 3 ≥ 4`). -/
def wCell (M : SM73TM) : ℕ := stateWidth M + 3
/-- Numeric code for `Option (Fin M.numStates)` (`none ↦ 0`, `some q ↦ q.val + 1`). -/
def stateCode {M : SM73TM} : Option (Fin M.numStates) → ℕ
  | none => 0
  | some q => q.val + 1
/-- Every `stateCode o` fits strictly below `2 ^ stateWidth M`. -/
theorem stateCode_lt {M : SM73TM} (o : Option (Fin M.numStates)) : stateCode o < 2 ^ stateWidth M := by
  have hpow : M.numStates + 1 < 2 ^ stateWidth M :=
    Nat.lt_pow_succ_log_self (by decide : 1 < 2) (M.numStates + 1)
  cases o with
  | none => simp [stateCode]
  | some q => simp [stateCode]; have := q.isLt; omega
/-- Fixed-width LSB-first bit encoding of `n` into `SM73Alpha K`. -/
def natBits (K w n : ℕ) : List (SM73Alpha K) := (List.range w).map (fun j => boolSym (n.testBit j))
/-- `natBits K w n` has exact length `w`. -/
theorem natBits_length (K w n : ℕ) : (natBits K w n).length = w := by
  simp [natBits]
/-- Every symbol of `natBits K w n` is `.b0` or `.b1`. -/
theorem natBits_bits (K w n : ℕ) : ∀ c ∈ natBits K w n, c = .b0 ∨ c = .b1 := by
  intro c hc; rcases List.mem_map.mp hc with ⟨j, _, rfl⟩
  cases n.testBit j <;> simp [boolSym]
/-- `natBits K w` is injective on values strictly below `2 ^ w`. -/
theorem natBits_injective {K w a b : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ w)
    (heq : natBits K w a = natBits K w b) : a = b := by
  refine eq_of_testBit_lt ha hb fun j hj => ?_; have h := congrArg (·[j]?) heq
  simp only [natBits, List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.some.injEq] at h
  cases h1 : a.testBit j <;> cases h2 : b.testBit j <;> simp [h1, h2, boolSym] at h ⊢
/-- Fixed-width bit encoding of a `TapeCell M` into `SM73Alpha K`. -/
def cellToBits (M : SM73TM) (K : ℕ) (c : TapeCell M) : List (SM73Alpha K) :=
  natBits K (stateWidth M) (stateCode c.1) ++ natBits K 3 c.2.toNat
/-- `cellToBits M K c` has exact length `wCell M`. -/
theorem cellToBits_length (M : SM73TM) (K : ℕ) (c : TapeCell M) : (cellToBits M K c).length = wCell M := by
  simp [cellToBits, wCell, natBits_length]
/-- Every symbol of `cellToBits M K c` is `.b0` or `.b1`. -/
theorem cellToBits_bits (M : SM73TM) (K : ℕ) (c : TapeCell M) : ∀ a ∈ cellToBits M K c, a = .b0 ∨ a = .b1 := by
  intro a ha; rcases List.mem_append.mp ha with h1 | h2
  · exact natBits_bits K _ _ a h1
  · exact natBits_bits K 3 _ a h2
/-- `cellToBits M K` is injective on `TapeCell M`. -/
theorem cellToBits_injective {M : SM73TM} {K : ℕ} {c₁ c₂ : TapeCell M}
    (heq : cellToBits M K c₁ = cellToBits M K c₂) : c₁ = c₂ := by
  have hlen : (natBits K (stateWidth M) (stateCode c₁.1)).length =
      (natBits K (stateWidth M) (stateCode c₂.1)).length := by simp [natBits_length]
  obtain ⟨h1, h2⟩ := List.append_inj heq hlen
  have hst := natBits_injective (stateCode_lt c₁.1) (stateCode_lt c₂.1) h1
  have hsy := SM73TapeSym.toNat_injective (natBits_injective c₁.2.toNat_lt c₂.2.toNat_lt h2)
  cases c₁ with | mk o1 g1 => cases c₂ with | mk o2 g2 =>
    dsimp at hst hsy; subst hsy; congr 1; cases o1 <;> cases o2 <;> simp [stateCode] at hst
    · rfl
    · exact congrArg some (Fin.ext hst)
/-- Exact-match star-free regex for a single encoded tape cell `c`. -/
def cellRegex (M : SM73TM) (K : ℕ) (c : TapeCell M) : SFRegex (SM73Alpha K) := SFRegex.exactWord (cellToBits M K c)
/-- Star-free regex matching any `wCell M`-bit string other than `cellToBits M K c`. -/
def notCellRegex (M : SM73TM) (K : ℕ) (c : TapeCell M) : SFRegex (SM73Alpha K) :=
  (bitsLen K (wCell M)).sfInter (cellRegex M K c).compl
/-- Star-free regex matching any cell encoding `(none, g)` (head absent at this cell). -/
def noHeadRegex (M : SM73TM) (K : ℕ) : SFRegex (SM73Alpha K) :=
  (SFRegex.exactWord (natBits K (stateWidth M) 0)).concat (bitsLen K 3)
/-- Exact language of `notCellRegex M K c`. -/
theorem notCellRegex_lang (M : SM73TM) (K : ℕ) (c : TapeCell M) (w : List (SM73Alpha K)) :
    w ∈ (notCellRegex M K c).lang ↔ w.length = wCell M ∧ (∀ a ∈ w, a = .b0 ∨ a = .b1) ∧ w ≠ cellToBits M K c := by
  simp [notCellRegex, cellRegex, SFRegex.sfInter_lang, SFRegex.lang, Set.mem_compl_iff,
    bitsLen_lang, SFRegex.exactWord_lang, and_assoc]
/-- Exact language of `noHeadRegex M K` on valid cell encodings. -/
theorem noHeadRegex_cell_iff (M : SM73TM) (K : ℕ) (c : TapeCell M) :
    cellToBits M K c ∈ (noHeadRegex M K).lang ↔ c.1 = none := by
  simp only [noHeadRegex, SFRegex.lang, mem_langConcat, SFRegex.exactWord_lang, Set.mem_singleton_iff, bitsLen_lang]
  constructor
  · rintro ⟨u, v, rfl, ⟨hvlen, _⟩, heq⟩
    have hlen : (natBits K (stateWidth M) 0).length =
        (natBits K (stateWidth M) (stateCode c.1)).length := by simp [natBits_length]
    have hst := natBits_injective (stateCode_lt (M := M) none) (stateCode_lt c.1) (List.append_inj heq hlen).1
    cases ho : c.1 with | none => rfl | some q => rw [ho] at hst; simp [stateCode] at hst
  · intro h0
    refine ⟨natBits K (stateWidth M) 0, natBits K 3 c.2.toNat, rfl,
      ⟨natBits_length K 3 _, natBits_bits K 3 _⟩, by simp [cellToBits, h0, stateCode]⟩
/-- Exhaustive list of all `8 * (M.numStates + 1)` valid `TapeCell M` values. -/
def allCellsList (M : SM73TM) : List (TapeCell M) := (none :: (List.finRange M.numStates).map some).flatMap fun o =>
    SM73TapeSym.all.map fun g => (o, g)
/-- Every `TapeCell M` belongs to `allCellsList M`. -/
theorem mem_allCellsList {M : SM73TM} (c : TapeCell M) : c ∈ allCellsList M := by
  rcases c with ⟨o, g⟩
  rw [allCellsList, List.mem_flatMap]; refine ⟨o, ?_, List.mem_map.mpr ⟨g, g.mem_all, rfl⟩⟩
  cases o with
  | none => simp
  | some q => right; exact List.mem_map.mpr ⟨q, List.mem_finRange q, rfl⟩
/-- Star-free regex matching all strings that are NOT valid cell encodings `cellToBits M K c`. -/
def badCellRegex (M : SM73TM) (K : ℕ) : SFRegex (SM73Alpha K) :=
  (SFRegex.unionList ((allCellsList M).map (cellRegex M K))).compl
/-- A word `w` avoids `badCellRegex M K` iff `w = cellToBits M K c` for some `c : TapeCell M`. -/
theorem not_mem_badCellRegex_iff (M : SM73TM) (K : ℕ) (w : List (SM73Alpha K)) :
    w ∉ (badCellRegex M K).lang ↔ ∃ c : TapeCell M, w = cellToBits M K c := by
  simp only [badCellRegex, SFRegex.lang, Set.mem_compl_iff, not_not, SFRegex.mem_unionList_lang, List.mem_map]
  constructor
  · rintro ⟨_, ⟨c, _, rfl⟩, hw⟩; rw [cellRegex, SFRegex.exactWord_lang, Set.mem_singleton_iff] at hw; exact ⟨c, hw⟩
  · rintro ⟨c, rfl⟩
    exact ⟨cellRegex M K c, ⟨c, mem_allCellsList c, rfl⟩, by rw [cellRegex, SFRegex.exactWord_lang]; rfl⟩
/-- Initial annotated tape cell at position `i` of `M.initConfig x`. -/
def initCellAt (M : SM73TM) (x : List Bool) (i : ℕ) : TapeCell M :=
  (if i = 0 then some M.qStart else none, match x[i]? with | some false => .b0 | some true => .b1 | none => .blank)
/-- `configCell (M.initConfig x S hS) i = initCellAt M x i.val`. -/
theorem configCell_initConfig (M : SM73TM) (x : List Bool) (S : ℕ) (hS : 0 < S) (i : Fin S) :
    configCell (M.initConfig x S hS) i = initCellAt M x i.val := by
  simp only [configCell, SM73TM.initConfig, initCellAt]
  by_cases hz : i.val = 0
  · have : (⟨0, hS⟩ : Fin S) = i := Fin.ext hz.symm; simp [hz, this]
  · have : (⟨0, hS⟩ : Fin S) ≠ i := fun h => hz (congrArg Fin.val h).symm; simp [hz, this]
/-- Shorthand for one `k`-block `(noMarkGe K k) · #_k`. -/
def blkK (K k : ℕ) (hk : k < K) : SFRegex (SM73Alpha K) := (noMarkGe K k).concat (.char (.mark ⟨k, hk⟩))
/-- `row_0` defect regexes checking cells `0 .. m - 1` and trailing cells `≥ m` at level `k' + 1`. -/
def compInitClauses (M : SM73TM) (x : List Bool) (k' : ℕ) : List (SFRegex (SM73Alpha (k' + 3))) :=
  let K := k' + 3; let hk : k' + 1 < K := (by omega); let hk1 : k' + 2 < K := (by omega); let m := max 1 x.length
  let mk1 : SFRegex (SM73Alpha K) := .char (.mark ⟨k' + 2, hk1⟩)
  let mkk : SFRegex (SM73Alpha K) := .char (.mark ⟨k' + 1, hk⟩)
  let perCell := (List.finRange m).map fun i => mk1.concat (mkk.concat (((blkK K (k' + 1) hk).pow i.val).concat
    ((noMarkGe K (k' + 1)).concat ((notCellRegex M K (initCellAt M x i.val)).concat (mkk.concat .sigmaStar)))))
  let tailClause := mk1.concat (mkk.concat (((blkK K (k' + 1) hk).pow m).concat ((noMarkGe K (k' + 2)).concat
    ((notCellRegex M K (none, .blank)).concat (mkk.concat ((noMarkGe K (k' + 2)).concat (mk1.concat .sigmaStar)))))))
  tailClause :: perCell
/-- Final-row defect regex matching traces whose last row contains no accepting cell. -/
def compLastRowClause (M : SM73TM) (k' : ℕ) : SFRegex (SM73Alpha (k' + 3)) :=
  let K := k' + 3; let hk : k' + 1 < K := (by omega); let hk1 : k' + 2 < K := (by omega)
  let hasAcc := SFRegex.sigmaStar.concat
    ((SFRegex.unionList (SM73TapeSym.all.map fun g => cellRegex M K (some M.qAccept, g))).concat
      ((SFRegex.char (.mark ⟨k' + 1, hk⟩)).concat .sigmaStar))
  SFRegex.sigmaStar.concat ((SFRegex.char (.mark ⟨k' + 2, hk1⟩)).concat
    (((noMarkGe K (k' + 2)).sfInter hasAcc.compl).concat (.char (.mark ⟨k' + 2, hk1⟩))))
/-- Left-boundary (`i = 0`) two-row transition wrapper for level `k' + 1`. -/
def compLeftWrap (k' : ℕ) (r0 r1 rN : SFRegex (SM73Alpha (k' + 3))) : SFRegex (SM73Alpha (k' + 3)) :=
  let K := k' + 3; let mkk : SFRegex (SM73Alpha K) := .char (.mark ⟨k' + 1, by omega⟩)
  let mk1 : SFRegex (SM73Alpha K) := .char (.mark ⟨k' + 2, by omega⟩)
  let nmk := noMarkGe K (k' + 1); let nm1 := noMarkGe K (k' + 2)
  SFRegex.sigmaStar.concat (mk1.concat (mkk.concat (nmk.concat (r0.concat (mkk.concat (nmk.concat
    (r1.concat (mkk.concat (nm1.concat (mk1.concat (mkk.concat (nmk.concat
      (rN.concat (mkk.concat (nm1.concat (mk1.concat .sigmaStar))))))))))))))))
/-- Right-boundary (`i = S - 1`) two-row transition wrapper for level `k' + 1`. -/
def compRightWrap (k' : ℕ) (rL rM rN : SFRegex (SM73Alpha (k' + 3))) : SFRegex (SM73Alpha (k' + 3)) :=
  let K := k' + 3; let mkk : SFRegex (SM73Alpha K) := .char (.mark ⟨k' + 1, by omega⟩)
  let mk1 : SFRegex (SM73Alpha K) := .char (.mark ⟨k' + 2, by omega⟩)
  let nmk := noMarkGe K (k' + 1); let nm1 := noMarkGe K (k' + 2)
  SFRegex.sigmaStar.concat (mk1.concat (nm1.concat (mkk.concat (nmk.concat (rL.concat (mkk.concat
    (nmk.concat (rM.concat (mkk.concat (mk1.concat (nm1.concat (mkk.concat
      (nmk.concat (rN.concat (mkk.concat (mk1.concat .sigmaStar))))))))))))))))
/-- Interior transition side pattern paired with `Same K m k'` for level `k' + 1`. -/
def compSide (k' : ℕ) (rM rR rN : SFRegex (SM73Alpha (k' + 3))) : SFRegex (SM73Alpha (k' + 3)) :=
  let K := k' + 3; let mkk : SFRegex (SM73Alpha K) := .char (.mark ⟨k' + 1, by omega⟩)
  let mk1 : SFRegex (SM73Alpha K) := .char (.mark ⟨k' + 2, by omega⟩)
  let nmk := noMarkGe K (k' + 1); let nm1 := noMarkGe K (k' + 2)
  nmk.concat (rM.concat (mkk.concat (nmk.concat (rR.concat (mkk.concat
    (nm1.concat (mk1.concat (nm1.concat (mkk.concat (nmk.concat rN))))))))))
/-- Interior two-row transition wrapper intersecting `Same K m k'` with `sides`. -/
def compIntWrap (M : SM73TM) (m k' : ℕ) (rL : SFRegex (SM73Alpha (k' + 3)))
    (sides : List (SFRegex (SM73Alpha (k' + 3)))) : SFRegex (SM73Alpha (k' + 3)) :=
  let K := k' + 3; let mkk : SFRegex (SM73Alpha K) := .char (.mark ⟨k' + 1, by omega⟩)
  let mk1 : SFRegex (SM73Alpha K) := .char (.mark ⟨k' + 2, by omega⟩)
  let nmk := noMarkGe K (k' + 1); let nm1 := noMarkGe K (k' + 2)
  let sameB := (Same K m k' (by omega)).concat (bitsLen K (wCell M))
  SFRegex.sigmaStar.concat (mk1.concat (nm1.concat (mkk.concat (nmk.concat (rL.concat
    (mkk.concat ((sameB.sfInter (SFRegex.unionList sides)).concat
      (mkk.concat (nm1.concat (mk1.concat .sigmaStar))))))))))
/-- Transition defect clauses at level `k' + 1` (left boundary, right boundary, interior). -/
def compStepSuccClauses (M : SM73TM) (m k' : ℕ) : List (SFRegex (SM73Alpha (k' + 3))) :=
  let K := k' + 3; let bl := bitsLen K (wCell M)
  let leftC := (SM73TapeSym.all.map fun g =>
      compLeftWrap k' (cellRegex M K (none, g)) (noHeadRegex M K) (notCellRegex M K (none, g))) ++
    ((List.finRange M.numStates).flatMap fun q => SM73TapeSym.all.map fun g =>
      compLeftWrap k' (cellRegex M K (some q, g)) bl (notCellRegex M K (midHeadNext M true false q g))) ++
    ((List.finRange M.numStates).flatMap fun qR => SM73TapeSym.all.flatMap fun gR => SM73TapeSym.all.map fun g =>
      compLeftWrap k' (cellRegex M K (none, g)) (cellRegex M K (some qR, gR))
        (notCellRegex M K (fromRightNext M qR gR g)))
  let rightC := (SM73TapeSym.all.map fun g =>
      compRightWrap k' (noHeadRegex M K) (cellRegex M K (none, g)) (notCellRegex M K (none, g))) ++
    ((List.finRange M.numStates).flatMap fun q => SM73TapeSym.all.map fun g =>
      compRightWrap k' bl (cellRegex M K (some q, g)) (notCellRegex M K (midHeadNext M false true q g))) ++
    ((List.finRange M.numStates).flatMap fun qL => SM73TapeSym.all.flatMap fun gL => SM73TapeSym.all.map fun g =>
      compRightWrap k' (cellRegex M K (some qL, gL)) (cellRegex M K (none, g))
        (notCellRegex M K (fromLeftNext M qL gL g)))
  let int0 := compIntWrap M m k' (noHeadRegex M K) (SM73TapeSym.all.map fun g =>
    compSide k' (cellRegex M K (none, g)) (noHeadRegex M K) (notCellRegex M K (none, g)))
  let int1 := compIntWrap M m k' bl ((List.finRange M.numStates).flatMap fun q => SM73TapeSym.all.map fun g =>
    compSide k' (cellRegex M K (some q, g)) bl (notCellRegex M K (midHeadNext M false false q g)))
  let int2 := (List.finRange M.numStates).flatMap fun qL => SM73TapeSym.all.map fun gL =>
    compIntWrap M m k' (cellRegex M K (some qL, gL)) (SM73TapeSym.all.map fun g =>
      compSide k' (cellRegex M K (none, g)) bl (notCellRegex M K (fromLeftNext M qL gL g)))
  let int3 := compIntWrap M m k' bl ((List.finRange M.numStates).flatMap fun qR =>
    SM73TapeSym.all.flatMap fun gR => SM73TapeSym.all.map fun g =>
      compSide k' (cellRegex M K (none, g)) (cellRegex M K (some qR, gR))
        (notCellRegex M K (fromRightNext M qR gR g)))
  leftC ++ rightC ++ [int0, int1, int3] ++ int2
/-- Complete list of defect clauses for `nonAcceptingCompRegexWith M x k'` (space `tower (k' + 1) m`). -/
def compDefectClauses (M : SM73TM) (x : List Bool) (k' : ℕ) : List (SFRegex (SM73Alpha (k' + 3))) :=
  let K := k' + 3; let hk : k' + 1 < K := (by omega); let hk1 : k' + 2 < K := (by omega)
  let m := max 1 x.length; let mk1 : SFRegex (SM73Alpha K) := .char (.mark ⟨k' + 2, hk1⟩)
  let badEnds := (mk1.concat (SFRegex.sigmaStar.concat mk1)).compl
  let badRow := SFRegex.sigmaStar.concat (mk1.concat
    (((noMarkGe K (k' + 2)).sfInter (badFrameRegex K m (k' + 1) hk (wCell M) (badCellRegex M K))).concat
      (mk1.concat .sigmaStar)))
  [badEnds, mk1, badRow, compLastRowClause M k'] ++ compInitClauses M x k' ++ compStepSuccClauses M m k'
/-- Constructive star-free regex over `SM73Alpha (k' + 3)` matching every string that is NOT a valid accepting
  computation trace of `M` on `x` within space `tower (k' + 1) (max 1 x.length)`. -/
def nonAcceptingCompRegexWith (M : SM73TM) (x : List Bool) (k' : ℕ) : SFRegex (SM73Alpha (k' + 3)) :=
  SFRegex.unionList (compDefectClauses M x k')
/-- Constructive star-free regex over `FiveSym` matching all non-accepting computations of `M` on `x` within space
  `tower (k' + 1) (max 1 x.length)`. -/
def nonAcceptingCompRegexFive (M : SM73TM) (x : List Bool) (k' : ℕ) : SFRegex FiveSym :=
  compileToFive (k' + 3) (nonAcceptingCompRegexWith M x k')
/-- Canonical encoded computation trace of `M` on `x` of length `T + 1` rows over `SM73Alpha (k' + 3)`. -/
def compTrace (M : SM73TM) (x : List Bool) (k' T : ℕ) : List (SM73Alpha (k' + 3)) :=
  let m := max 1 x.length; let S := tower (k' + 1) m; let hS := tower_pos (k := k' + 1) (Nat.le_max_left 1 x.length)
  let hk : k' + 1 < k' + 3 := (by omega); let hk1 : k' + 2 < k' + 3 := (by omega)
  [.mark ⟨k' + 2, hk1⟩] ++ ((List.range (T + 1)).map fun t =>
    frame (k' + 3) m (k' + 1) hk fun i => cellToBits M (k' + 3) (configCell (M.runConfig x S hS t) i)).flatMap
      (· ++ [.mark ⟨k' + 2, hk1⟩])
/-- Extract equal-length suffix and prefix from `x ++ b₂ = sub ++ lf`. -/
theorem leaf_from_block_suffix_gen {K w : ℕ} {x b₂ sub lf : List (SM73Alpha K)}
    (hb₂ : b₂.length = w) (hlf : lf.length = w) (heq : x ++ b₂ = sub ++ lf) : b₂ = lf ∧ x = sub := by
  have hl : x.length = sub.length := by have := congrArg List.length heq; simp [hb₂, hlf] at this; omega
  exact (List.append_inj heq hl).symm
/-- Exact language of `((blkK K k hk).pow n)` as `n` delimited `noMarkGe K k` blocks. -/
theorem blkKPow_lang {K k : ℕ} (hk : k < K) : ∀ (n : ℕ) (u : List (SM73Alpha K)), u ∈ ((blkK K k hk).pow n).lang ↔
      ∃ xs : List (List (SM73Alpha K)), xs.length = n ∧ (∀ b ∈ xs, b ∈ (noMarkGe K k).lang) ∧
        u = xs.flatMap (· ++ [.mark ⟨k, hk⟩])
  | 0, u => by
    simp only [SFRegex.pow, SFRegex.lang, Set.mem_singleton_iff]
    exact ⟨fun hu => ⟨[], rfl, fun _ h => False.elim (List.not_mem_nil h), hu⟩,
      fun ⟨xs, h, _, heq⟩ => by cases xs with | nil => exact heq | cons _ _ => simp at h⟩
  | n + 1, u => by
    rw [SFRegex.pow, SFRegex.lang, mem_langConcat]; constructor
    · rintro ⟨_, v, h1, hv, rfl⟩; simp only [blkK, SFRegex.lang, mem_langConcat, Set.mem_singleton_iff] at h1
      obtain ⟨b, _, hb, rfl, rfl⟩ := h1; obtain ⟨xs, hlen, hxs, rfl⟩ := (blkKPow_lang hk n v).mp hv
      exact ⟨b :: xs, by simp [hlen], fun x hx => (List.mem_cons.mp hx).elim (· ▸ hb) (hxs x), by simp⟩
    · rintro ⟨xs, hlen, hxs, rfl⟩
      cases xs with
      | nil => simp at hlen
      | cons b xs =>
        refine ⟨b ++ [.mark ⟨k, hk⟩], xs.flatMap (· ++ [.mark ⟨k, hk⟩]), ?_,
          (blkKPow_lang hk n _).mpr ⟨xs, Nat.succ.inj hlen,
            fun x hx => hxs x (List.mem_cons_of_mem _ hx), rfl⟩, by simp⟩
        simp only [blkK, SFRegex.lang, mem_langConcat, Set.mem_singleton_iff]
        exact ⟨b, [.mark ⟨k, hk⟩], hxs b List.mem_cons_self, rfl, rfl⟩
/-- Injectivity of the level-`k'` address frame map `r ↦ addrF r` on `Fin (tower (k' + 1) m)`. -/
theorem addrFrame_injective {K m k' : ℕ} (hk' : k' < K) {r₁ r₂ : Fin (tower (k' + 1) m)}
    (heq : frame K m k' hk' (fun q => pairBits (addrBits (tower k' m) r₁.val q.val)) =
           frame K m k' hk' (fun q => pairBits (addrBits (tower k' m) r₂.val q.val))) : r₁ = r₂ := by
  have hlf := frame_injective hk' (fun q => (pairBits_valid K _).2) (fun q => (pairBits_valid K _).2) heq
  exact Fin.ext (eq_of_testBit_lt (Nat.lt_of_lt_of_eq r₁.isLt (tower_succ k' m))
    (Nat.lt_of_lt_of_eq r₂.isLt (tower_succ k' m)) fun q hq =>
      congrArg Prod.fst (pairBits_injective (congrFun hlf ⟨q, hq⟩)))
/-- Length and bit-alphabet invariants of words matching `noHeadRegex M K`. -/
theorem noHeadRegex_len_bits {M : SM73TM} {K : ℕ} {w : List (SM73Alpha K)}
    (hw : w ∈ (noHeadRegex M K).lang) : w.length = wCell M ∧ ∀ a ∈ w, a = .b0 ∨ a = .b1 := by
  simp only [noHeadRegex, SFRegex.lang, mem_langConcat, SFRegex.exactWord_lang,
    Set.mem_singleton_iff, bitsLen_lang] at hw
  obtain ⟨_, v, rfl, ⟨hv1, hv2⟩, rfl⟩ := hw
  exact ⟨by simp [wCell, natBits_length, hv1], fun a ha => (List.mem_append.mp ha).elim (natBits_bits K _ _ a) (hv2 a)⟩
/-- Top-level marker avoidance characterization for `noMarkGe (k' + 3) (k' + 2)`. -/
theorem mem_noMarkGe_top {k' : ℕ} {u : List (SM73Alpha (k' + 3))} :
    u ∈ (noMarkGe (k' + 3) (k' + 2)).lang ↔ SM73Alpha.mark ⟨k' + 2, by omega⟩ ∉ u := by
  rw [noMarkGe_lang]; constructor
  · intro h; exact h ⟨k' + 2, by omega⟩ (le_refl _)
  · intro h s hs; have : s = ⟨k' + 2, by omega⟩ := Fin.ext (by have := s.isLt; dsimp; omega); exact this ▸ h
/-- Delimited concatenation of `noMarkGe K k` blocks lies in `noMarkGe K (k + 1)`. -/
theorem flatMap_mem_noMarkGe_succ {K k : ℕ} (hk : k < K) {xs : List (List (SM73Alpha K))}
    (hxs : ∀ b ∈ xs, b ∈ (noMarkGe K k).lang) :
    xs.flatMap (· ++ [.mark ⟨k, hk⟩]) ∈ (noMarkGe K (k + 1)).lang := by
  rw [noMarkGe_lang]; intro s hs hmem; obtain ⟨b, hb, hc⟩ := List.mem_flatMap.mp hmem
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with hcb | hm
  · exact (noMarkGe_lang K k b).mp (hxs b hb) s (by omega) hcb
  · have := congrArg Fin.val (SM73Alpha.mark.inj hm); dsimp at this; omega
/-- Prefix decomposition `[#_k] ++ xs.flatMap (· ++ [#_k]) = u ++ [#_k]` with `u ∈ noMarkGe K (k + 1)`. -/
theorem delim_take_noMarkGe {K k : ℕ} (hk : k < K) {xs : List (List (SM73Alpha K))}
    (hxs : ∀ b ∈ xs, b ∈ (noMarkGe K k).lang) :
    ∃ u : List (SM73Alpha K), u ∈ (noMarkGe K (k + 1)).lang ∧
      [.mark ⟨k, hk⟩] ++ xs.flatMap (· ++ [.mark ⟨k, hk⟩]) = u ++ [.mark ⟨k, hk⟩] := by
  obtain ⟨u, heq, hmem⟩ := delim_cons_flatMap_eq_append (SM73Alpha.mark ⟨k, hk⟩) xs
  refine ⟨u, (noMarkGe_lang K (k + 1) u).mpr fun s hs hsu => ?_, heq⟩
  rcases hmem _ hsu with hm | ⟨b, hb, hcb⟩
  · have := congrArg Fin.val (SM73Alpha.mark.inj hm); dsimp at this; omega
  · exact (noMarkGe_lang K k b).mp (hxs b hb) s (by omega) hcb
/-- Extracting three consecutive blocks `(b₁, b₂, b₃)` from a `sep`-delimited flatMap. -/
theorem delim_match_three {α : Type*} (sep : α) {bs : List (List α)} {u b₁ b₂ b₃ v : List α}
    (hbs : ∀ b ∈ bs, sep ∉ b) (h1 : sep ∉ b₁) (h2 : sep ∉ b₂) (h3 : sep ∉ b₃)
    (heq : u ++ [sep] ++ b₁ ++ [sep] ++ b₂ ++ [sep] ++ b₃ ++ [sep] ++ v = [sep] ++ bs.flatMap (· ++ [sep])) :
    ∃ j : ℕ, ∃ _hj : j + 2 < bs.length,
      bs[j]? = some b₁ ∧ bs[j + 1]? = some b₂ ∧ bs[j + 2]? = some b₃ := by
  obtain ⟨pre, post, hbs_eq, _, hpost⟩ := delim_split_adj_subblocks sep hbs h1 h2
    (show u ++ [sep] ++ b₁ ++ [sep] ++ b₂ ++ [sep] ++ (b₃ ++ [sep] ++ v) =
      [sep] ++ bs.flatMap (· ++ [sep]) by simpa [List.append_assoc] using heq)
  cases post with
  | nil => simp at hpost
  | cons c post' =>
    simp only [List.flatMap_cons, List.append_assoc] at hpost; have hc_not : sep ∉ c := hbs c (by rw [hbs_eq]; simp)
    obtain ⟨hcb, _⟩ := delim_prefix_unique sep hc_not h3 hpost
    have hlen : pre.length + 2 < bs.length := by have hl := congrArg List.length hbs_eq; simp at hl; omega
    refine ⟨pre.length, hlen, ?_, ?_, ?_⟩
    · rw [hbs_eq, List.append_assoc, List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
    · rw [hbs_eq, List.append_assoc, List.getElem?_append_right (Nat.le_succ _),
        show pre.length + 1 - pre.length = 1 by omega]; rfl
    · rw [hbs_eq, List.append_assoc, List.getElem?_append_right (by omega),
        show pre.length + 2 - pre.length = 2 by omega, hcb]; rfl
/-- Extracting the address frame and cell payload from block `q` of a level-`(k' + 1)` row. -/
theorem frame_succ_block_eq {M : SM73TM} {m k' : ℕ}
    {r : Fin (tower (k' + 1) m) → TapeCell M} {q : Fin (tower (k' + 1) m)}
    {x b : List (SM73Alpha (k' + 3))} (hb : b.length = wCell M)
    (hget : ((List.finRange (tower (k' + 1) m)).map (fun j =>
      frame (k' + 3) m k' (by omega) (fun p => pairBits (addrBits (tower k' m) j.val p.val)) ++
        cellToBits M (k' + 3) (r j)))[q.val]? = some (x ++ b)) :
    x = frame (k' + 3) m k' (by omega) (fun p => pairBits (addrBits (tower k' m) q.val p.val)) ∧
    b = cellToBits M (k' + 3) (r q) := by
  have hfr : (List.finRange (tower (k' + 1) m))[q.val]? = some q := by
    rw [List.getElem?_eq_getElem (by rw [List.length_finRange]; exact q.isLt), List.getElem_finRange]; rfl
  rw [List.getElem?_map, hfr, Option.map_some, Option.some.injEq] at hget
  have h := leaf_from_block_suffix_gen (cellToBits_length M (k' + 3) (r q)) hb hget; exact ⟨h.2.symm, h.1.symm⟩
/-- Appending bits to a `noMarkGe K k` word still avoids `.mark ⟨k, hk⟩`. -/
theorem noMark_not_mark_self {K k : ℕ} (hk : k < K) {x b : List (SM73Alpha K)}
    (hx : x ∈ (noMarkGe K k).lang) (hb : ∀ c ∈ b, c = .b0 ∨ c = .b1) :
    SM73Alpha.mark ⟨k, hk⟩ ∉ x ++ b := fun hm =>
  (List.mem_append.mp hm).elim ((noMarkGe_lang K k x).mp hx ⟨k, hk⟩ (le_refl _))
    (fun hmb => by rcases hb _ hmb with h | h <;> cases h)

/-!
## Section 2: Unbounded Time/Space Complexity Classes and Polish Encodings
-/
/-- Unbounded single-tape configuration of `SM73TM` over `ℕ`. -/
structure UnboundedConfig (M : SM73TM) : Type where
  -- Current control state.
  state : Fin M.numStates
  -- Unbounded tape head index.
  head : ℕ
  -- Unbounded tape contents (`blank` outside visited prefix).
  tape : ℕ → SM73TapeSym
/-- Initial unbounded configuration of `M` on binary input `x`. -/
def initUnbounded (M : SM73TM) (x : List Bool) : UnboundedConfig M where
  state := M.qStart
  head := 0
  tape := fun i => match x[i]? with | some false => .b0 | some true => .b1 | none => .blank
/-- Unbounded head step on `ℕ` (clamped at left boundary `0`). -/
def moveHeadNat (i : ℕ) : SM73Dir → ℕ
  | .left => i - 1
  | .stay => i
  | .right => i + 1
/-- Single deterministic step on an unbounded tape (sticky once `qAccept` is reached). -/
def stepUnbounded (M : SM73TM) (C : UnboundedConfig M) : UnboundedConfig M := if C.state = M.qAccept then C
  else
    let res := M.step C.state (C.tape C.head)
    ⟨res.1, moveHeadNat C.head res.2.2, Function.update C.tape C.head res.2.1⟩
/-- Unbounded `t`-step execution of `M` on binary input `x`. -/
def runUnbounded (M : SM73TM) (x : List Bool) : ℕ → UnboundedConfig M
  | 0 => initUnbounded M x
  | t + 1 => stepUnbounded M (runUnbounded M x t)
/-- After `t` steps, the unbounded tape head is at position at most `t`. -/
theorem head_runUnbounded_le (M : SM73TM) (x : List Bool) : ∀ t : ℕ, (runUnbounded M x t).head ≤ t
  | 0 => Nat.zero_le 0
  | t + 1 => by
    dsimp only [runUnbounded, stepUnbounded]
    split
    · exact le_trans (head_runUnbounded_le M x t) (Nat.le_succ t)
    · have ih := head_runUnbounded_le M x t
      cases (M.step (runUnbounded M x t).state ((runUnbounded M x t).tape (runUnbounded M x t).head)).2.2 <;>
        simp only [moveHeadNat] <;> omega
/-- Once an unbounded configuration reaches a fixed point of `stepUnbounded`, all later steps stay equal. -/
theorem runUnbounded_eq_of_fix (M : SM73TM) (x : List Bool) {t₀ : ℕ}
    (hfix : stepUnbounded M (runUnbounded M x t₀) = runUnbounded M x t₀) :
    ∀ d : ℕ, runUnbounded M x (t₀ + d) = runUnbounded M x t₀
  | 0 => rfl
  | d + 1 => by rw [Nat.add_succ, runUnbounded, runUnbounded_eq_of_fix M x hfix d, hfix]
/-- Whenever the unbounded head never visits any cell `≥ S`, bounded `runConfig` in space `S` agrees identically with
  `runUnbounded` at all steps `t`. -/
theorem runConfig_agrees_of_head_lt (M : SM73TM) (x : List Bool) (S : ℕ) (hS : 0 < S)
    (hhead : ∀ t : ℕ, (runUnbounded M x t).head < S) :
    ∀ t : ℕ, (M.runConfig x S hS t).state = (runUnbounded M x t).state ∧
      (M.runConfig x S hS t).head.val = (runUnbounded M x t).head ∧
      (∀ i : Fin S, (M.runConfig x S hS t).tape i = (runUnbounded M x t).tape i.val)
  | 0 => ⟨rfl, rfl, fun _ => rfl⟩
  | t + 1 => by
    obtain ⟨hs, hh, htp⟩ := runConfig_agrees_of_head_lt M x S hS hhead t; have hnext := hhead (t + 1)
    dsimp only [SM73TM.runConfig, runUnbounded] at hnext ⊢
    by_cases hacc : (runUnbounded M x t).state = M.qAccept
    · simp only [SM73TM.stepConfig, stepUnbounded, hs, hacc, ↓reduceIte]; exact ⟨trivial, hh, htp⟩
    · have hcell : (M.runConfig x S hS t).tape (M.runConfig x S hS t).head =
          (runUnbounded M x t).tape (runUnbounded M x t).head := by rw [htp, hh]
      simp only [stepUnbounded, hacc, ↓reduceIte] at hnext
      simp only [SM73TM.stepConfig, stepUnbounded, hs, hacc, ↓reduceIte, hcell]; refine ⟨trivial, ?_, fun i => ?_⟩
      · cases hd : (M.step (runUnbounded M x t).state
            ((runUnbounded M x t).tape (runUnbounded M x t).head)).2.2 <;>
          simp only [hd, moveHead, moveHeadNat] at hnext ⊢
        · simp [hh]
        · exact hh
        · simp [hh, hnext]
      · by_cases hi : i = (M.runConfig x S hS t).head
        · subst hi; simp [Function.update, hh]
        · have hne : i.val ≠ (runUnbounded M x t).head := fun h => hi (Fin.ext (h.trans hh.symm))
          simp [Function.update, hi, hne, htp i]
/-- Under `(runUnbounded M x t).head < S` for all `t`, bounded `acceptsInSpace x S hS` is equivalent to unbounded
  acceptance. -/
theorem acceptsInSpace_iff_unbounded_of_head_lt (M : SM73TM) (x : List Bool) (S : ℕ) (hS : 0 < S)
    (hhead : ∀ t : ℕ, (runUnbounded M x t).head < S) :
    M.acceptsInSpace x S hS ↔ ∃ t : ℕ, (runUnbounded M x t).state = M.qAccept :=
  exists_congr fun t => by rw [(runConfig_agrees_of_head_lt M x S hS hhead t).1]
/-- Unbounded decision predicate: `M` decides binary language `L` on an unbounded tape. -/
def DecidesUnbounded (M : SM73TM) (L : Set (List Bool)) : Prop :=
  ∀ x : List Bool, x ∈ L ↔ ∃ t : ℕ, (runUnbounded M x t).state = M.qAccept
/-- Space-`s` decision predicate: `M` decides `L` and never visits any tape cell `≥ max 1 (s |x|)`. -/
def DecidesInSpace (M : SM73TM) (L : Set (List Bool)) (s : ℕ → ℕ) : Prop :=
  DecidesUnbounded M L ∧ ∀ x : List Bool, ∀ t : ℕ, (runUnbounded M x t).head < max 1 (s x.length)
/-- Deterministic space complexity class `DSPACE(s)` over `SM73TM`. -/
def InDSpace (L : Set (List Bool)) (s : ℕ → ℕ) : Prop := ∃ M : SM73TM, DecidesInSpace M L s
/-- Time-`T` decision predicate: `M` halts (reaches a `stepUnbounded` fixed point) within `T |x|` steps on every input
  `x` and accepts iff `x ∈ L`. -/
def DecidesInTime (M : SM73TM) (L : Set (List Bool)) (T : ℕ → ℕ) : Prop :=
  (∀ x : List Bool, ∃ t ≤ T x.length, stepUnbounded M (runUnbounded M x t) = runUnbounded M x t) ∧
  (∀ x : List Bool, x ∈ L ↔ ∃ t ≤ T x.length, (runUnbounded M x t).state = M.qAccept)
/-- Deterministic time complexity class `DTIME(T)` over `SM73TM`. -/
def InDTime (L : Set (List Bool)) (T : ℕ → ℕ) : Prop := ∃ M : SM73TM, DecidesInTime M L T
/-- Monotonicity of `InDSpace` with respect to pointwise larger space bounds. -/
theorem InDSpace.mono {L : Set (List Bool)} {s₁ s₂ : ℕ → ℕ}
    (hle : ∀ n, s₁ n ≤ s₂ n) (h : InDSpace L s₁) : InDSpace L s₂ := by
  obtain ⟨M, hdec, hsp⟩ := h; refine ⟨M, hdec, fun x t => lt_of_lt_of_le (hsp x t) ?_⟩; have := hle x.length; omega
/-- Fundamental inclusion `DTIME(T) ⊆ DSPACE(T + 1)`: a `T(n)`-time halting `SM73TM` never visits beyond cell
  `T(n)`. -/
theorem sm73_dtime_subset_dspace {L : Set (List Bool)} {T : ℕ → ℕ} (h : InDTime L T) :
    InDSpace L (fun n => T n + 1) := by
  obtain ⟨M, hhalt, hdec⟩ := h; refine ⟨M, fun x => ?_, fun x t => ?_⟩
  · rw [hdec x]; constructor
    · rintro ⟨t, _, ht⟩; exact ⟨t, ht⟩
    · rintro ⟨t, ht⟩; obtain ⟨t₀, ht₀, hfix⟩ := hhalt x
      by_cases hle : t ≤ T x.length
      · exact ⟨t, hle, ht⟩
      · refine ⟨t₀, ht₀, ?_⟩; have heq := runUnbounded_eq_of_fix M x hfix (t - t₀)
        rw [show t₀ + (t - t₀) = t by omega] at heq
        rw [← heq, ht]
  · obtain ⟨t₀, ht₀, hfix⟩ := hhalt x; dsimp only
    by_cases hle : t ≤ t₀
    · have := head_runUnbounded_le M x t; omega
    · have heq := runUnbounded_eq_of_fix M x hfix (t - t₀)
      rw [show t₀ + (t - t₀) = t by omega] at heq
      rw [heq]; have := head_runUnbounded_le M x t₀; omega
/-- Tower time-to-space inclusion `DTIME(tower k) ⊆ DSPACE(tower (k + 1))`. -/
theorem sm73_dtime_tower_subset_dspace_tower_succ {L : Set (List Bool)} (k : ℕ)
    (h : InDTime L (fun n => tower k n)) : InDSpace L (fun n => tower (k + 1) n) := by
  refine InDSpace.mono (fun n => ?_) (sm73_dtime_subset_dspace h); have hlt := tower_lt_succ k n; omega
/-- Fixed 3-bit code for each symbol of `FiveSym`. -/
def encodeFiveSym : FiveSym → List Bool
  | .b0 => [false, false, false]
  | .b1 => [false, false, true]
  | .sep => [false, true, false]
  | .m0 => [false, true, true]
  | .tag => [true, false, false]
/-- Partial 3-bit decoder for `FiveSym` from the head of a bit stream. -/
def decodeFiveSym : List Bool → Option (FiveSym × List Bool)
  | false :: false :: false :: rest => some (.b0, rest)
  | false :: false :: true :: rest => some (.b1, rest)
  | false :: true :: false :: rest => some (.sep, rest)
  | false :: true :: true :: rest => some (.m0, rest)
  | true :: false :: false :: rest => some (.tag, rest)
  | _ => none
/-- Exact round-trip decoding of `encodeFiveSym`. -/
@[simp] theorem decodeFiveSym_encode_append (a : FiveSym) (rest : List Bool) :
    decodeFiveSym (encodeFiveSym a ++ rest) = some (a, rest) := by
  cases a <;> rfl
/-- Prefix-free Polish binary encoding of `SFRegex FiveSym` using 3-bit constructor tags. -/
def encodeSFRegex : SFRegex FiveSym → List Bool
  | .empty => [false, false, false]
  | .epsilon => [false, false, true]
  | .char a => [false, true, false] ++ encodeFiveSym a
  | .union e₁ e₂ => [false, true, true] ++ encodeSFRegex e₁ ++ encodeSFRegex e₂
  | .concat e₁ e₂ => [true, false, false] ++ encodeSFRegex e₁ ++ encodeSFRegex e₂
  | .compl e => [true, false, true] ++ encodeSFRegex e
/-- Linear bit-length bounds `3 * e.size ≤ (encodeSFRegex e).length ≤ 6 * e.size`. -/
theorem encodeSFRegex_length_bounds (e : SFRegex FiveSym) :
    3 * e.size ≤ (encodeSFRegex e).length ∧ (encodeSFRegex e).length ≤ 6 * e.size := by
  induction e with
  | empty => simp [encodeSFRegex, SFRegex.size]
  | epsilon => simp [encodeSFRegex, SFRegex.size]
  | char a => cases a <;> simp [encodeSFRegex, encodeFiveSym, SFRegex.size]
  | union _ _ ih₁ ih₂ | concat _ _ ih₁ ih₂ =>
    simp only [encodeSFRegex, SFRegex.size, List.length_append, List.length_cons, List.length_nil]; omega
  | compl _ ih =>
    simp only [encodeSFRegex, SFRegex.size, List.length_append, List.length_cons, List.length_nil]; omega
/-- Fuel-bounded streaming Polish decoder for `SFRegex FiveSym`. -/
def decodeSFRegexAux : ℕ → List Bool → Option (SFRegex FiveSym × List Bool)
  | 0, _ => none
  | _ + 1, false :: false :: false :: rest => some (.empty, rest)
  | _ + 1, false :: false :: true :: rest => some (.epsilon, rest)
  | _ + 1, false :: true :: false :: rest =>
      match decodeFiveSym rest with
      | some (a, r1) => some (.char a, r1)
      | none => none
  | fuel + 1, false :: true :: true :: rest =>
      match decodeSFRegexAux fuel rest with
      | some (e₁, r1) =>
          match decodeSFRegexAux fuel r1 with
          | some (e₂, r2) => some (.union e₁ e₂, r2)
          | none => none
      | none => none
  | fuel + 1, true :: false :: false :: rest =>
      match decodeSFRegexAux fuel rest with
      | some (e₁, r1) =>
          match decodeSFRegexAux fuel r1 with
          | some (e₂, r2) => some (.concat e₁ e₂, r2)
          | none => none
      | none => none
  | fuel + 1, true :: false :: true :: rest =>
      match decodeSFRegexAux fuel rest with
      | some (e, r1) => some (.compl e, r1)
      | none => none
  | _, _ => none
/-- Exact prefix-free round-trip theorem for `decodeSFRegexAux` whenever `e.size ≤ fuel`. -/
theorem decodeSFRegexAux_encode_append (e : SFRegex FiveSym) : ∀ {fuel : ℕ}, e.size ≤ fuel → ∀ rest : List Bool,
      decodeSFRegexAux fuel (encodeSFRegex e ++ rest) = some (e, rest) := by
  induction e with
  | empty => intro fuel hf _; cases fuel with | zero => simp [SFRegex.size] at hf | succ _ => rfl
  | epsilon => intro fuel hf _; cases fuel with | zero => simp [SFRegex.size] at hf | succ _ => rfl
  | char _ =>
    intro fuel hf _; cases fuel with
    | zero => simp [SFRegex.size] at hf
    | succ _ => simp [encodeSFRegex, decodeSFRegexAux]
  | union e₁ e₂ ih₁ ih₂ =>
    intro fuel hf rest; cases fuel with
    | zero => simp [SFRegex.size] at hf
    | succ f =>
      simp only [SFRegex.size] at hf
      have heq : encodeSFRegex (.union e₁ e₂) ++ rest =
          false :: true :: true :: (encodeSFRegex e₁ ++ (encodeSFRegex e₂ ++ rest)) := by
        simp [encodeSFRegex, List.append_assoc]
      rw [heq, decodeSFRegexAux, ih₁ (by omega) (encodeSFRegex e₂ ++ rest)]; dsimp only; rw [ih₂ (by omega) rest]
  | concat e₁ e₂ ih₁ ih₂ =>
    intro fuel hf rest; cases fuel with
    | zero => simp [SFRegex.size] at hf
    | succ f =>
      simp only [SFRegex.size] at hf
      have heq : encodeSFRegex (.concat e₁ e₂) ++ rest =
          true :: false :: false :: (encodeSFRegex e₁ ++ (encodeSFRegex e₂ ++ rest)) := by
        simp [encodeSFRegex, List.append_assoc]
      rw [heq, decodeSFRegexAux, ih₁ (by omega) (encodeSFRegex e₂ ++ rest)]; dsimp only; rw [ih₂ (by omega) rest]
  | compl e ih =>
    intro fuel hf rest; cases fuel with
    | zero => simp [SFRegex.size] at hf
    | succ f =>
      simp only [SFRegex.size] at hf
      have heq : encodeSFRegex (.compl e) ++ rest = true :: false :: true :: (encodeSFRegex e ++ rest) := rfl
      rw [heq, decodeSFRegexAux, ih (by omega) rest]
/-- Complete binary decoder for `SFRegex FiveSym` requiring full input consumption. -/
def decodeSFRegex (bs : List Bool) : Option (SFRegex FiveSym) :=
  match decodeSFRegexAux bs.length bs with
  | some (e, []) => some e
  | _ => none
/-- `decodeSFRegex (encodeSFRegex e) = some e` for every `e : SFRegex FiveSym`. -/
@[simp] theorem decodeSFRegex_encode (e : SFRegex FiveSym) : decodeSFRegex (encodeSFRegex e) = some e := by
  have hb := (encodeSFRegex_length_bounds e).1
  have haux := decodeSFRegexAux_encode_append e (fuel := (encodeSFRegex e).length) (by omega) []
  rw [List.append_nil] at haux; simp [decodeSFRegex, haux]
/-- `encodeSFRegex` is injective. -/
theorem encodeSFRegex_injective : Function.Injective encodeSFRegex := fun _ _ h => by
  have h1 := congrArg decodeSFRegex h; simp at h1; exact h1
/-- Complete binary decoder for pairs `(e₁, e₂)` of `SFRegex FiveSym` concatenated in Polish form. -/
def decodeSFRegexPair (bs : List Bool) : Option (SFRegex FiveSym × SFRegex FiveSym) :=
  match decodeSFRegexAux bs.length bs with
  | some (e₁, r1) =>
      match decodeSFRegexAux bs.length r1 with
      | some (e₂, []) => some (e₁, e₂)
      | _ => none
  | _ => none
/-- Round-trip decoding of concatenated pairs `encodeSFRegex e₁ ++ encodeSFRegex e₂`. -/
@[simp] theorem decodeSFRegexPair_encode (e₁ e₂ : SFRegex FiveSym) :
    decodeSFRegexPair (encodeSFRegex e₁ ++ encodeSFRegex e₂) = some (e₁, e₂) := by
  have hb1 := (encodeSFRegex_length_bounds e₁).1; have hb2 := (encodeSFRegex_length_bounds e₂).1
  have hlen1 : e₁.size ≤ (encodeSFRegex e₁ ++ encodeSFRegex e₂).length := by simp; omega
  have hlen2 : e₂.size ≤ (encodeSFRegex e₁ ++ encodeSFRegex e₂).length := by simp; omega
  have h1 := decodeSFRegexAux_encode_append e₁ hlen1 (encodeSFRegex e₂)
  have h2 := decodeSFRegexAux_encode_append e₂ hlen2 []; rw [List.append_nil] at h2; unfold decodeSFRegexPair
  rw [h1]; dsimp only; rw [h2]

end PNP.SM73NonElementaryYardstickCore
