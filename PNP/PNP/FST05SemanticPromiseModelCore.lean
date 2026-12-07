/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Concrete Clocked Advice Machines and Unified Five-Class Semantic Promise Framework

This module establishes the computational substrate and unified semantic-promise framework for
Fortnow, Santhanam, & Trevisan (2005), *Hierarchies for Semantic Classes*, *37th Annual ACM
Symposium on Theory of Computing (STOC '05)*, pp. 348–355 (`doi:10.1145/1060590.1060642`):

1. **Binary Words, Fixed-Width Encoding, and Prefix-Lift Counting:**
   - Binary strings `Word := List Bool`, fixed-width least-significant-first binary words
     `bitsOf`, integer decoding `bitsVal`, and vector conversions `vecToWord`/`wordToVec`.
   - Exact cardinality-preservation theorems for prefix slicing (`card_prefix_lift`,
     `exists_prefix_lift`, `forall_prefix_lift`) and range-to-vector counting
     (`card_range_bitsOf_eq_card_vec`).
2. **Triangular Pairing (`triPair` / `triUnpair`):**
   - Elementary bijective pairing on `Nat` computable in `O(i)` bounded-loop steps without
     auxiliary primitives.
3. **Concrete Clocked Advice-Machine Model (`AdvProg`):**
   - Structured clocked register-tape language (`BinOp`, `Expr`, `TapeSpec`, `Stmt`, `AdvProg`)
     operating on input `x`, advice `α`, witness `w`, and random coins `r` with three-valued
     output `Option Bool` (`some true` = accept/yes, `some false` = reject/no, `none` = abort/neither).
   - Explicit computable Gödel encoding `encodeProg`/`decodeProg` (`decodeProg_encodeProg`,
     `encodeProg_injective`, `decodeProg_surjective`) and well-founded step-counted operational
     semantics `execStmt` / `evalProg` / `runUniv` with universal simulation step bound
     `simStepBound code t = 4 * (Nat.size code + 1) * (t + 1) + 4`.
   - Compositional execution laws (`RunsTo`, `runsTo_seq`, `runsTo_ite_true`, `runsTo_ite_false`,
     `runsTo_loop`, `runsTo_sim`, `execStmt_budget_shift`) and helper builders (`pow2Stmt`,
     `polyEvalStmt`, `clockWrapProg`).
4. **Unified `SemanticSpec` Interface & All Five Concrete Semantic Classes:**
   - Single `SemanticSpec` structure packaging `PromiseAt`, `semanticVal`, deterministic closure
     (`det_closure`), universal simulation transfer (`sim_transfer`), and a concrete deterministic
     brute-force promise/flip evaluator `bruteStmt` running within the uniform exponential budget
     `bruteBudget code m t`.
   - Concrete pure-`Nat` counting instantiations for all five semantic classes:
     - `rtimeSpec` (`RTIME` / one-sided error `RP`),
     - `zptimeSpec` (`ZPTIME` / zero-error `ZPP`),
     - `bptimeSpec` (`BPTIME` / two-sided error `BPP`),
     - `matimeSpec` (`MATIME` / Merlin–Arthur `MA`),
     - `npInterCoNPSpec` (`NTIME ∩ co-NTIME`).
-/

set_option autoImplicit false

namespace PNP.FST05SemanticPromiseModelCore

/-! ## Section 1: Binary Words, Fixed-Width Encoding, and Prefix-Lift Counting -/

/-- Binary string over `{false, true}`. -/
abbrev Word := List Bool

/-- Fixed-width `len`-bit least-significant-first binary representation of `val`. -/
def bitsOf : Nat → Nat → Word
  | 0, _ => []
  | len + 1, val => (val % 2 == 1) :: bitsOf len (val / 2)

/-- Integer value of a least-significant-first binary word. -/
def bitsVal : Word → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsVal bs

/-- `bitsOf len val` always has exact length `len`. -/
@[simp] theorem bitsOf_length : ∀ (len val : Nat), (bitsOf len val).length = len
  | 0, _ => rfl
  | len + 1, val => by simp [bitsOf, bitsOf_length len]

/-- `bitsVal (bitsOf len val) = val % 2 ^ len`. -/
theorem bitsVal_bitsOf : ∀ (len val : Nat), bitsVal (bitsOf len val) = val % 2 ^ len
  | 0, val => by simp [bitsOf, bitsVal, Nat.mod_one]
  | len + 1, val => by
      simp only [bitsOf, bitsVal, bitsVal_bitsOf len]
      rw [pow_succ', Nat.mod_mul]
      rcases Nat.mod_two_eq_zero_or_one val with h | h <;> simp [h]

/-- `bitsVal` is a left inverse to `bitsOf len` on naturals `< 2 ^ len`. -/
theorem bitsVal_bitsOf_of_lt {len val : Nat} (h : val < 2 ^ len) :
    bitsVal (bitsOf len val) = val := by
  rw [bitsVal_bitsOf, Nat.mod_eq_of_lt h]

/-- `bitsVal w` is strictly below `2 ^ w.length`. -/
theorem bitsVal_lt_two_pow : ∀ (w : Word), bitsVal w < 2 ^ w.length
  | [] => by simp [bitsVal]
  | b :: bs => by
      have ih := bitsVal_lt_two_pow bs
      simp only [bitsVal, List.length_cons, pow_succ']
      cases b <;> simp <;> omega

/-- `bitsOf w.length (bitsVal w) = w`. -/
theorem bitsOf_bitsVal : ∀ (w : Word), bitsOf w.length (bitsVal w) = w
  | [] => rfl
  | b :: bs => by
      simp only [List.length_cons, bitsOf, bitsVal]
      cases b with
      | false =>
          have hmod : (0 + 2 * bitsVal bs) % 2 = 0 := by omega
          have hdiv : (0 + 2 * bitsVal bs) / 2 = bitsVal bs := by omega
          simp [bitsOf_bitsVal bs]
      | true =>
          have hmod : (1 + 2 * bitsVal bs) % 2 = 1 := by omega
          have hdiv : (1 + 2 * bitsVal bs) / 2 = bitsVal bs := by omega
          simp [hmod, hdiv, bitsOf_bitsVal bs]

/-- `bitsOf t 0` equals `List.replicate t false`. -/
theorem bitsOf_zero_eq_replicate : ∀ t : Nat, bitsOf t 0 = List.replicate t false
  | 0 => rfl
  | t + 1 => by simp [bitsOf, bitsOf_zero_eq_replicate t, List.replicate_succ]

/-- Converts a Boolean vector `Fin t → Bool` into a `Word` of length `t`. -/
def vecToWord {t : Nat} (v : Fin t → Bool) : Word :=
  List.ofFn v

/-- Converts a `Word` into a Boolean vector `Fin t → Bool`, padding missing positions with `false`. -/
def wordToVec (t : Nat) (w : Word) : Fin t → Bool :=
  fun i => w[i.val]?.getD false

/-- `vecToWord v` has length `t`. -/
@[simp] theorem vecToWord_length {t : Nat} (v : Fin t → Bool) : (vecToWord v).length = t := by
  simp [vecToWord]

/-- Indexing into `vecToWord v` returns `some (v ⟨i, hi⟩)`. -/
@[simp] theorem vecToWord_getElem? {t : Nat} (v : Fin t → Bool) {i : Nat} (hi : i < t) :
    (vecToWord v)[i]? = some (v ⟨i, hi⟩) := by
  simp [vecToWord, hi]

/-- `wordToVec t (vecToWord v) = v`. -/
@[simp] theorem wordToVec_vecToWord {t : Nat} (v : Fin t → Bool) :
    wordToVec t (vecToWord v) = v := by
  funext i
  simp [wordToVec, vecToWord]

/-- `vecToWord (wordToVec w.length w) = w`. -/
@[simp] theorem vecToWord_wordToVec (w : Word) :
    vecToWord (wordToVec w.length w) = w := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [vecToWord, wordToVec, h2]

/-- `vecToWord (fun _ : Fin t => false) = bitsOf t 0`. -/
theorem vecToWord_const_false (t : Nat) :
    vecToWord (fun _ : Fin t => false) = bitsOf t 0 := by
  rw [bitsOf_zero_eq_replicate]
  apply List.ext_getElem
  · simp
  · intro i _ _
    simp [vecToWord]

/-- `vecToWord` is injective. -/
theorem vecToWord_injective {t : Nat} : Function.Injective (@vecToWord t) := by
  intro v₁ v₂ h
  have := congrArg (wordToVec t) h
  simpa using this

/-- Prefix projection from `Fin T → Bool` to `Fin t → Bool` when `t ≤ T`. -/
def prefixVec {t T : Nat} (hle : t ≤ T) (v : Fin T → Bool) : Fin t → Bool :=
  fun i => v ⟨i.val, Nat.lt_of_lt_of_le i.isLt hle⟩

/-- `prefixVec hle (fun _ => false) = (fun _ => false)`. -/
@[simp] theorem prefixVec_const_false {t T : Nat} (hle : t ≤ T) :
    prefixVec hle (fun _ : Fin T => false) = (fun _ : Fin t => false) := rfl

/-- Taking the first `t` bits of `vecToWord v` yields `vecToWord (prefixVec hle v)`. -/
theorem vecToWord_take_eq_prefixVec {t T : Nat} (hle : t ≤ T) (v : Fin T → Bool) :
    (vecToWord v).take t = vecToWord (prefixVec hle v) := by
  apply List.ext_getElem
  · simp [hle]
  · intro i _ _
    simp [vecToWord, prefixVec]

/-- Padding a `t`-bit vector to `T ≥ t` bits with `false`. -/
def padVec {t T : Nat} (v : Fin t → Bool) : Fin T → Bool :=
  fun i => if h : i.val < t then v ⟨i.val, h⟩ else false

/-- `prefixVec hle (padVec v) = v`. -/
@[simp] theorem prefixVec_padVec {t T : Nat} (hle : t ≤ T) (v : Fin t → Bool) :
    prefixVec hle (padVec (T := T) v) = v := by
  funext i
  simp [prefixVec, padVec, i.isLt]

/-- Equivalence splitting `Fin T → Bool` into prefix `Fin t → Bool` and suffix `Fin (T - t) → Bool`. -/
def splitVecEquiv {t T : Nat} (hle : t ≤ T) :
    (Fin T → Bool) ≃ (Fin t → Bool) × (Fin (T - t) → Bool) where
  toFun v := (prefixVec hle v, fun j => v ⟨t + j.val, by omega⟩)
  invFun p := fun i =>
    if h : i.val < t then p.1 ⟨i.val, h⟩ else p.2 ⟨i.val - t, by omega⟩
  left_inv v := by
    funext i
    by_cases h : i.val < t
    · simp [prefixVec, h]
    · simp only [h, ↓reduceDIte]
      congr 1
      apply Fin.ext
      dsimp only
      omega
  right_inv p := by
    apply Prod.ext <;> funext i
    · simp [prefixVec, i.isLt]
    · have hge : ¬ (t + i.val < t) := by omega
      simp only [hge, ↓reduceDIte]
      exact congrArg p.2 (Fin.ext (by dsimp only; omega))

/-- Exact cardinality preservation under prefix lifting: lifting a predicate `P` on `t`-bit
vectors to `T`-bit vectors multiplies its count by exactly `2 ^ (T - t)`. -/
theorem card_prefix_lift {t T : Nat} (hle : t ≤ T) (P : (Fin t → Bool) → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun v : Fin T → Bool => P (prefixVec hle v))).card =
      2 ^ (T - t) * (Finset.univ.filter P).card := by
  have hbij :
      (Finset.univ.filter (fun v : Fin T → Bool => P (prefixVec hle v))).card =
      (Finset.univ.filter (fun p : (Fin t → Bool) × (Fin (T - t) → Bool) => P p.1)).card := by
    refine Finset.card_bij (fun v _ => splitVecEquiv hle v) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      exact hv
    · intro v₁ _ v₂ _ heq; exact (splitVecEquiv hle).injective heq
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨(splitVecEquiv hle).symm p, ?_, (splitVecEquiv hle).apply_symm_apply p⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have h1 : prefixVec hle ((splitVecEquiv hle).symm p) = p.1 := by
        simpa [splitVecEquiv] using congrArg Prod.fst ((splitVecEquiv hle).apply_symm_apply p)
      rwa [h1]
  rw [hbij]
  have hprod :
      (Finset.univ.filter (fun p : (Fin t → Bool) × (Fin (T - t) → Bool) => P p.1)) =
      (Finset.univ.filter P) ×ˢ (Finset.univ : Finset (Fin (T - t) → Bool)) := by
    ext ⟨a, b⟩; simp
  rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, Nat.mul_comm]

/-- Existential quantification over `T`-bit vectors of a `t`-bit prefix predicate equals
existential quantification over `t`-bit vectors. -/
theorem exists_prefix_lift {t T : Nat} (hle : t ≤ T) (P : (Fin t → Bool) → Prop) :
    (∃ v : Fin T → Bool, P (prefixVec hle v)) ↔ (∃ u : Fin t → Bool, P u) :=
  ⟨fun ⟨v, hv⟩ => ⟨prefixVec hle v, hv⟩, fun ⟨u, hu⟩ => ⟨padVec u, by simpa using hu⟩⟩

/-- Universal quantification over `T`-bit vectors of a `t`-bit prefix predicate equals
universal quantification over `t`-bit vectors. -/
theorem forall_prefix_lift {t T : Nat} (hle : t ≤ T) (P : (Fin t → Bool) → Prop) :
    (∀ v : Fin T → Bool, P (prefixVec hle v)) ↔ (∀ u : Fin t → Bool, P u) :=
  ⟨fun h u => by simpa using h (padVec u), fun h v => h (prefixVec hle v)⟩

/-- `vecToWord (wordToVec t (bitsOf t idx)) = bitsOf t idx`. -/
@[simp] theorem vecToWord_wordToVec_bitsOf (t idx : Nat) :
    vecToWord (wordToVec t (bitsOf t idx)) = bitsOf t idx := by
  have h := vecToWord_wordToVec (bitsOf t idx)
  rwa [bitsOf_length] at h

/-- Exact count equality between enumerating `idx ∈ {0, …, 2^t - 1}` via `bitsOf t idx` and
enumerating Boolean vectors `v : Fin t → Bool` via `vecToWord v`. -/
theorem card_range_bitsOf_eq_card_vec (t : Nat) (P : Word → Prop) [DecidablePred P] :
    ((Finset.range (2 ^ t)).filter (fun idx => P (bitsOf t idx))).card =
      (Finset.univ.filter (fun v : Fin t → Bool => P (vecToWord v))).card := by
  refine Finset.card_bij (fun idx _ => wordToVec t (bitsOf t idx)) ?_ ?_ ?_
  · intro idx hidx
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_univ, true_and] at hidx ⊢
    rw [vecToWord_wordToVec_bitsOf]; exact hidx.2
  · intro a ha b hb heq
    simp only [Finset.mem_filter, Finset.mem_range] at ha hb
    have hbits : bitsOf t a = bitsOf t b := by
      rw [← vecToWord_wordToVec_bitsOf t a, ← vecToWord_wordToVec_bitsOf t b, heq]
    have hv := congrArg bitsVal hbits
    rwa [bitsVal_bitsOf_of_lt ha.1, bitsVal_bitsOf_of_lt hb.1] at hv
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    have hlt : bitsVal (vecToWord v) < 2 ^ t := by
      simpa [vecToWord_length] using bitsVal_lt_two_pow (vecToWord v)
    have hbo : bitsOf t (bitsVal (vecToWord v)) = vecToWord v := by
      simpa [vecToWord_length] using bitsOf_bitsVal (vecToWord v)
    refine ⟨bitsVal (vecToWord v), ?_, by rw [hbo, wordToVec_vecToWord]⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨hlt, by rwa [hbo]⟩

/-- Every `Word` of length `t` appears as `bitsOf t idx` for a unique `idx < 2 ^ t`. -/
theorem forall_word_length_iff_range_bitsOf (t : Nat) (P : Word → Prop) :
    (∀ w : Word, w.length = t → P w) ↔ (∀ idx < 2 ^ t, P (bitsOf t idx)) := by
  constructor
  · intro h idx _; exact h (bitsOf t idx) (bitsOf_length t idx)
  · intro h w hw
    have hlt : bitsVal w < 2 ^ t := by rw [← hw]; exact bitsVal_lt_two_pow w
    have hbo : bitsOf t (bitsVal w) = w := by rw [← hw]; exact bitsOf_bitsVal w
    rw [← hbo]; exact h (bitsVal w) hlt

/-- Existential quantifier equivalence between `Fin t → Bool` and `idx < 2 ^ t`. -/
theorem exists_vec_iff_range_bitsOf (t : Nat) (P : Word → Prop) :
    (∃ v : Fin t → Bool, P (vecToWord v)) ↔ (∃ idx < 2 ^ t, P (bitsOf t idx)) := by
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨bitsVal (vecToWord v),
      by simpa [vecToWord_length] using bitsVal_lt_two_pow (vecToWord v), ?_⟩
    have hbo : bitsOf t (bitsVal (vecToWord v)) = vecToWord v := by
      simpa [vecToWord_length] using bitsOf_bitsVal (vecToWord v)
    rwa [hbo]
  · rintro ⟨idx, _, hidx⟩
    refine ⟨wordToVec t (bitsOf t idx), ?_⟩
    rwa [vecToWord_wordToVec_bitsOf]

/-- Universal quantifier equivalence between `Fin t → Bool` and `idx < 2 ^ t`. -/
theorem forall_vec_iff_range_bitsOf (t : Nat) (P : Word → Prop) :
    (∀ v : Fin t → Bool, P (vecToWord v)) ↔ (∀ idx < 2 ^ t, P (bitsOf t idx)) := by
  constructor
  · intro h idx _
    rw [← vecToWord_wordToVec_bitsOf t idx]; exact h (wordToVec t (bitsOf t idx))
  · intro h v
    have hlt : bitsVal (vecToWord v) < 2 ^ t := by
      simpa [vecToWord_length] using bitsVal_lt_two_pow (vecToWord v)
    have hbo : bitsOf t (bitsVal (vecToWord v)) = vecToWord v := by
      simpa [vecToWord_length] using bitsOf_bitsVal (vecToWord v)
    rw [← hbo]; exact h (bitsVal (vecToWord v)) hlt

/-! ## Section 2: Triangular Pairing (`triPair` / `triUnpair`) -/

/-- Triangular number `T(d) = d * (d + 1) / 2`. -/
def triNum (d : Nat) : Nat := d * (d + 1) / 2

/-- Recursive step for `triNum`. -/
theorem triNum_succ (d : Nat) : triNum (d + 1) = triNum d + (d + 1) := by
  unfold triNum
  rcases (Nat.even_mul_succ_self d).two_dvd with ⟨k, hk⟩
  have h1 : (d + 1) * (d + 2) = 2 * (k + (d + 1)) := by
    have : (d + 1) * (d + 2) = d * (d + 1) + 2 * (d + 1) := by ring
    omega
  rw [hk, h1]; omega

/-- `triNum` is monotone. -/
theorem triNum_mono {a b : Nat} (h : a ≤ b) : triNum a ≤ triNum b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [triNum_succ]; omega

/-- `d ≤ triNum d` for all `d : Nat`. -/
theorem le_triNum (d : Nat) : d ≤ triNum d := by
  induction d with
  | zero => simp [triNum]
  | succ d ih => rw [triNum_succ]; omega

/-- Cantor triangular pairing `triPair p c = triNum (p + c) + c`. -/
def triPair (p c : Nat) : Nat := triNum (p + c) + c

/-- Bounded linear scan returning the largest `j < j0 + rem` satisfying `triNum j ≤ n`. -/
def triDiagLoop (n : Nat) : Nat → Nat → Nat → Nat
  | 0, _, best => best
  | rem + 1, j, best =>
      triDiagLoop n rem (j + 1) (if triNum j ≤ n then j else best)

/-- Exact invariant for `triDiagLoop`: if `triNum d ≤ n < triNum (d + 1)`, scanning past `d`
returns `d`. -/
theorem triDiagLoop_spec (n d : Nat) (hlo : triNum d ≤ n) (hhi : n < triNum (d + 1)) :
    ∀ (rem j best : Nat),
      (best ≤ d ∧ (j ≤ d ∨ best = d)) → d < j + rem → triDiagLoop n rem j best = d := by
  intro rem
  induction rem with
  | zero =>
      intro j best hinv hlt
      simp only [triDiagLoop]
      rcases hinv.2 with h1 | h2
      · omega
      · exact h2
  | succ rem ih =>
      intro j best hinv hlt
      simp only [triDiagLoop]
      by_cases hjd : j ≤ d
      · have hle : triNum j ≤ n := Nat.le_trans (triNum_mono hjd) hlo
        simp only [hle, ↓reduceIte]
        apply ih (j + 1) j ⟨hjd, by by_cases h : j = d; exact Or.inr h; exact Or.inl (by omega)⟩
        omega
      · have hnot : ¬ triNum j ≤ n := by have := triNum_mono (show d + 1 ≤ j by omega); omega
        simp only [hnot, ↓reduceIte]
        apply ih (j + 1) best ⟨hinv.1, by rcases hinv.2 with h1 | h2; omega; exact Or.inr h2⟩
        omega

/-- Unpairing inverse to `triPair`, computed by scanning `0, …, n`. -/
def triUnpair (n : Nat) : Nat × Nat :=
  let d := triDiagLoop n (n + 1) 0 0
  let c := n - triNum d
  (d - c, c)

/-- Every `n` lies in a unique triangular band `[triNum d, triNum (d + 1))`. -/
theorem exists_triBand (n : Nat) : ∃ d : Nat, triNum d ≤ n ∧ n < triNum (d + 1) := by
  induction n with
  | zero => exact ⟨0, by simp [triNum], by simp [triNum]⟩
  | succ n ih =>
      rcases ih with ⟨d, hlo, hhi⟩
      by_cases h : n + 1 < triNum (d + 1)
      · exact ⟨d, by omega, h⟩
      · exact ⟨d + 1, by omega, by rw [triNum_succ (d + 1)]; omega⟩

/-- `triDiagLoop n (n + 1) 0 0` returns the unique band index `d` with `triNum d ≤ n < triNum (d + 1)`. -/
theorem triDiagLoop_eq_band (n d : Nat) (hlo : triNum d ≤ n) (hhi : n < triNum (d + 1)) :
    triDiagLoop n (n + 1) 0 0 = d := by
  have hdle : d ≤ n := Nat.le_trans (le_triNum d) hlo
  exact triDiagLoop_spec n d hlo hhi (n + 1) 0 0 ⟨Nat.zero_le d, Or.inl (Nat.zero_le d)⟩ (by omega)

/-- `triUnpair (triPair p c) = (p, c)`. -/
@[simp] theorem triUnpair_triPair (p c : Nat) : triUnpair (triPair p c) = (p, c) := by
  have hlo : triNum (p + c) ≤ triPair p c := by unfold triPair; omega
  have hhi : triPair p c < triNum (p + c + 1) := by unfold triPair; rw [triNum_succ]; omega
  have hd := triDiagLoop_eq_band (triPair p c) (p + c) hlo hhi
  unfold triUnpair; rw [hd]; unfold triPair
  simp only [Nat.add_sub_cancel_left, Nat.add_sub_cancel_right]

/-- `triPair (triUnpair n).1 (triUnpair n).2 = n`. -/
@[simp] theorem triPair_triUnpair (n : Nat) : triPair (triUnpair n).1 (triUnpair n).2 = n := by
  rcases exists_triBand n with ⟨d, hlo, hhi⟩
  have hd := triDiagLoop_eq_band n d hlo hhi
  unfold triUnpair; rw [hd]; dsimp only
  have hc : n - triNum d ≤ d := by rw [triNum_succ] at hhi; omega
  unfold triPair; rw [Nat.sub_add_cancel hc]; omega

/-- Both components of `triUnpair n` are bounded by `n`. -/
theorem triUnpair_le (n : Nat) : (triUnpair n).1 ≤ n ∧ (triUnpair n).2 ≤ n := by
  rcases exists_triBand n with ⟨d, hlo, hhi⟩
  have hd := triDiagLoop_eq_band n d hlo hhi
  have hdle : d ≤ n := Nat.le_trans (le_triNum d) hlo
  unfold triUnpair; rw [hd]; dsimp only; omega

/-! ## Section 3: Concrete Clocked Advice-Machine Model (`AdvProg`) -/

/-- Encodes a three-valued machine outcome into `Nat` (`none ↦ 0`, `some false ↦ 1`, `some true ↦ 2`). -/
def encodeTri : Option Bool → Nat
  | none => 0
  | some false => 1
  | some true => 2

/-- Decodes a register value into a three-valued machine outcome. -/
def decodeTri : Nat → Option Bool
  | 2 => some true
  | 1 => some false
  | _ => none

/-- `decodeTri (encodeTri o) = o`. -/
@[simp] theorem decodeTri_encodeTri : ∀ o : Option Bool, decodeTri (encodeTri o) = o
  | none => rfl
  | some false => rfl
  | some true => rfl

/-- Elementary binary arithmetic and comparison operators for clocked expressions. -/
inductive BinOp : Type
  | add | sub | mul | div | mod | lt | eq | le | max
  deriving DecidableEq, Repr

/-- Evaluates a `BinOp` on two natural numbers (`lt`/`eq`/`le` return `1` for true and `0` for false). -/
def evalBinOp : BinOp → Nat → Nat → Nat
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b
  | .div, a, b => a / b
  | .mod, a, b => a % b
  | .lt, a, b => if a < b then 1 else 0
  | .eq, a, b => if a = b then 1 else 0
  | .le, a, b => if a ≤ b then 1 else 0
  | .max, a, b => Nat.max a b

/-- Pure clocked expressions querying the register bank and the four read-only tapes `(x, α, w, r)`. -/
inductive Expr : Type
  | const (n : Nat)
  | reg (r : Nat)
  | lenX
  | lenA
  | bitX (e : Expr)
  | bitA (e : Expr)
  | bitW (e : Expr)
  | bitR (e : Expr)
  | bitLen (e : Expr)
  | bin (op : BinOp) (e₁ e₂ : Expr)
  deriving DecidableEq, Repr

/-- Step cost of evaluating an `Expr` (always at least `1`). -/
def Expr.cost : Expr → Nat
  | .const _ | .reg _ | .lenX | .lenA => 1
  | .bitX e | .bitA e | .bitW e | .bitR e | .bitLen e => e.cost + 1
  | .bin _ e₁ e₂ => e₁.cost + e₂.cost + 1

/-- Every `Expr` has positive step cost (`≥ 1`). -/
theorem Expr.cost_pos : ∀ e : Expr, 1 ≤ e.cost
  | .const _ | .reg _ | .lenX | .lenA => Nat.le_refl 1
  | .bitX _ | .bitA _ | .bitW _ | .bitR _ | .bitLen _ | .bin _ _ _ => by simp [Expr.cost]

/-- Evaluates an `Expr` against input `x`, advice `α`, witness `w`, coins `r`, and registers `regs`. -/
def evalExpr (x α w r : Word) (regs : Nat → Nat) : Expr → Nat
  | .const n => n
  | .reg idx => regs idx
  | .lenX => x.length
  | .lenA => α.length
  | .bitX e => ((x[evalExpr x α w r regs e]?).getD false).toNat
  | .bitA e => ((α[evalExpr x α w r regs e]?).getD false).toNat
  | .bitW e => ((w[evalExpr x α w r regs e]?).getD false).toNat
  | .bitR e => ((r[evalExpr x α w r regs e]?).getD false).toNat
  | .bitLen e => Nat.size (evalExpr x α w r regs e)
  | .bin op e₁ e₂ => evalBinOp op (evalExpr x α w r regs e₁) (evalExpr x α w r regs e₂)

/-- Specification of a tape passed into a universal simulation call `Stmt.sim`. -/
inductive TapeSpec : Type
  | sliceX (off len : Expr)
  | sliceA (off len : Expr)
  | sliceW (len : Expr)
  | sliceR (len : Expr)
  | bitsNat (len val : Expr)
  deriving DecidableEq, Repr

/-- Step cost of computing a `TapeSpec`'s length/offset arguments. -/
def TapeSpec.cost : TapeSpec → Nat
  | .sliceX off len | .sliceA off len | .bitsNat off len => off.cost + len.cost + 1
  | .sliceW len | .sliceR len => len.cost + 1

/-- Evaluates a `TapeSpec` into a concrete `Word`. -/
def evalTape (x α w r : Word) (regs : Nat → Nat) : TapeSpec → Word
  | .sliceX off len => (x.drop (evalExpr x α w r regs off)).take (evalExpr x α w r regs len)
  | .sliceA off len => (α.drop (evalExpr x α w r regs off)).take (evalExpr x α w r regs len)
  | .sliceW len => w.take (evalExpr x α w r regs len)
  | .sliceR len => r.take (evalExpr x α w r regs len)
  | .bitsNat len val => bitsOf (evalExpr x α w r regs len) (evalExpr x α w r regs val)

/-- Structured clocked statements acting on a register bank `Nat → Nat`. -/
inductive Stmt : Type
  | skip
  | assign (r : Nat) (e : Expr)
  | seq (s₁ s₂ : Stmt)
  | ite (cond : Expr) (sT sE : Stmt)
  | loop (bound : Expr) (idxReg : Nat) (body : Stmt)
  | sim (code : Expr) (xSrc aSrc wSrc rSrc : TapeSpec) (tExpr : Expr) (dstReg : Nat)
  deriving DecidableEq, Repr

/-- Structural size of a `Stmt` (used for the lexicographic termination order of `execStmt`). -/
def Stmt.size : Stmt → Nat
  | .skip | .assign _ _ | .sim _ _ _ _ _ _ _ => 1
  | .seq s₁ s₂ | .ite _ s₁ s₂ => s₁.size + s₂.size + 1
  | .loop _ _ body => body.size + 1

/-- Concrete clocked advice program consisting of an executable statement `body` and a designated
output register `outReg` holding the encoded tri-state output (`0 = none`, `1 = some false`,
`2 = some true`). -/
structure AdvProg : Type where
  -- Executable statement body.
  body : Stmt
  -- Register holding the encoded output (`0 = none`, `1 = some false`, `2 = some true`).
  outReg : Nat
  deriving DecidableEq, Repr

/-! ### Explicit Computable Gödel Encoding (`encodeProg` / `decodeProg`) -/

/-- Encodes a `BinOp` into `0..8`. -/
def encodeBinOp : BinOp → Nat
  | .add => 0 | .sub => 1 | .mul => 2 | .div => 3 | .mod => 4
  | .lt => 5 | .eq => 6 | .le => 7 | .max => 8

/-- Decodes a `Nat` into a `BinOp`. -/
def decodeBinOp : Nat → BinOp
  | 0 => .add | 1 => .sub | 2 => .mul | 3 => .div | 4 => .mod
  | 5 => .lt | 6 => .eq | 7 => .le | _ => .max

/-- `decodeBinOp (encodeBinOp op) = op`. -/
@[simp] theorem decodeBinOp_encodeBinOp : ∀ op : BinOp, decodeBinOp (encodeBinOp op) = op
  | .add | .sub | .mul | .div | .mod | .lt | .eq | .le | .max => rfl

/-- Computable Gödel encoding of `Expr` into `Nat`. -/
def encodeExpr : Expr → Nat
  | .const n => 0 + 10 * n
  | .reg r => 1 + 10 * r
  | .lenX => 2
  | .lenA => 3
  | .bitX e => 4 + 10 * encodeExpr e
  | .bitA e => 5 + 10 * encodeExpr e
  | .bitW e => 6 + 10 * encodeExpr e
  | .bitR e => 7 + 10 * encodeExpr e
  | .bitLen e => 8 + 10 * encodeExpr e
  | .bin op e₁ e₂ =>
      9 + 10 * Nat.pair (encodeBinOp op) (Nat.pair (encodeExpr e₁) (encodeExpr e₂))

/-- Computable Gödel decoder for `Expr`. -/
def decodeExpr (n : Nat) : Expr :=
  let tag := n % 10
  let p := n / 10
  if tag = 0 then .const p
  else if tag = 1 then .reg p
  else if tag = 2 then .lenX
  else if tag = 3 then .lenA
  else if tag = 4 then .bitX (decodeExpr p)
  else if tag = 5 then .bitA (decodeExpr p)
  else if tag = 6 then .bitW (decodeExpr p)
  else if tag = 7 then .bitR (decodeExpr p)
  else if tag = 8 then .bitLen (decodeExpr p)
  else
    let op := decodeBinOp (Nat.unpair p).1
    let pairE := Nat.unpair (Nat.unpair p).2
    .bin op (decodeExpr pairE.1) (decodeExpr pairE.2)
termination_by n
decreasing_by
  all_goals
    have h1 := Nat.unpair_left_le (Nat.unpair (n / 10)).2
    have h2 := Nat.unpair_right_le (Nat.unpair (n / 10)).2
    have h3 := Nat.unpair_right_le (n / 10)
    omega

/-- `decodeExpr (encodeExpr e) = e`. -/
@[simp] theorem decodeExpr_encodeExpr : ∀ e : Expr, decodeExpr (encodeExpr e) = e
  | .const n => by rw [decodeExpr]; simp [encodeExpr]
  | .reg r => by
      rw [decodeExpr]
      simp [encodeExpr, show (1 + 10 * r) % 10 = 1 by omega, show (1 + 10 * r) / 10 = r by omega]
  | .lenX => by rw [decodeExpr]; simp [encodeExpr]
  | .lenA => by rw [decodeExpr]; simp [encodeExpr]
  | .bitX e => by
      rw [decodeExpr]; simp [encodeExpr, show (4 + 10 * encodeExpr e) % 10 = 4 by omega,
        show (4 + 10 * encodeExpr e) / 10 = encodeExpr e by omega, decodeExpr_encodeExpr e]
  | .bitA e => by
      rw [decodeExpr]; simp [encodeExpr, show (5 + 10 * encodeExpr e) % 10 = 5 by omega,
        show (5 + 10 * encodeExpr e) / 10 = encodeExpr e by omega, decodeExpr_encodeExpr e]
  | .bitW e => by
      rw [decodeExpr]; simp [encodeExpr, show (6 + 10 * encodeExpr e) % 10 = 6 by omega,
        show (6 + 10 * encodeExpr e) / 10 = encodeExpr e by omega, decodeExpr_encodeExpr e]
  | .bitR e => by
      rw [decodeExpr]; simp [encodeExpr, show (7 + 10 * encodeExpr e) % 10 = 7 by omega,
        show (7 + 10 * encodeExpr e) / 10 = encodeExpr e by omega, decodeExpr_encodeExpr e]
  | .bitLen e => by
      rw [decodeExpr]; simp [encodeExpr, show (8 + 10 * encodeExpr e) % 10 = 8 by omega,
        show (8 + 10 * encodeExpr e) / 10 = encodeExpr e by omega, decodeExpr_encodeExpr e]
  | .bin op e₁ e₂ => by
      rw [decodeExpr]
      set q := Nat.pair (encodeBinOp op) (Nat.pair (encodeExpr e₁) (encodeExpr e₂))
      simp [encodeExpr, show (9 + 10 * q) % 10 = 9 by omega, show (9 + 10 * q) / 10 = q by omega,
            q, Nat.unpair_pair, decodeExpr_encodeExpr e₁, decodeExpr_encodeExpr e₂]

/-- Computable Gödel encoding of `TapeSpec` into `Nat`. -/
def encodeTape : TapeSpec → Nat
  | .sliceX off len => 0 + 5 * Nat.pair (encodeExpr off) (encodeExpr len)
  | .sliceA off len => 1 + 5 * Nat.pair (encodeExpr off) (encodeExpr len)
  | .sliceW len => 2 + 5 * encodeExpr len
  | .sliceR len => 3 + 5 * encodeExpr len
  | .bitsNat len val => 4 + 5 * Nat.pair (encodeExpr len) (encodeExpr val)

/-- Computable Gödel decoder for `TapeSpec`. -/
def decodeTape (n : Nat) : TapeSpec :=
  let tag := n % 5
  let p := n / 5
  if tag = 0 then .sliceX (decodeExpr (Nat.unpair p).1) (decodeExpr (Nat.unpair p).2)
  else if tag = 1 then .sliceA (decodeExpr (Nat.unpair p).1) (decodeExpr (Nat.unpair p).2)
  else if tag = 2 then .sliceW (decodeExpr p)
  else if tag = 3 then .sliceR (decodeExpr p)
  else .bitsNat (decodeExpr (Nat.unpair p).1) (decodeExpr (Nat.unpair p).2)

/-- `decodeTape (encodeTape ts) = ts`. -/
@[simp] theorem decodeTape_encodeTape : ∀ ts : TapeSpec, decodeTape (encodeTape ts) = ts
  | .sliceX off len => by
      unfold decodeTape encodeTape; set q := Nat.pair (encodeExpr off) (encodeExpr len)
      simp [Nat.unpair_pair]
  | .sliceA off len => by
      unfold decodeTape encodeTape; set q := Nat.pair (encodeExpr off) (encodeExpr len)
      simp [show (1 + 5 * q) % 5 = 1 by omega, show (1 + 5 * q) / 5 = q by omega, q, Nat.unpair_pair]
  | .sliceW len => by
      unfold decodeTape encodeTape
      simp [show (2 + 5 * encodeExpr len) % 5 = 2 by omega,
            show (2 + 5 * encodeExpr len) / 5 = encodeExpr len by omega]
  | .sliceR len => by
      unfold decodeTape encodeTape
      simp [show (3 + 5 * encodeExpr len) % 5 = 3 by omega,
            show (3 + 5 * encodeExpr len) / 5 = encodeExpr len by omega]
  | .bitsNat len val => by
      unfold decodeTape encodeTape; set q := Nat.pair (encodeExpr len) (encodeExpr val)
      simp [show (4 + 5 * q) % 5 = 4 by omega, show (4 + 5 * q) / 5 = q by omega, q, Nat.unpair_pair]

/-- Computable Gödel encoding of `Stmt` into `Nat`. -/
def encodeStmt : Stmt → Nat
  | .skip => 0
  | .assign r e => 1 + 6 * Nat.pair r (encodeExpr e)
  | .seq s₁ s₂ => 2 + 6 * Nat.pair (encodeStmt s₁) (encodeStmt s₂)
  | .ite c sT sE => 3 + 6 * Nat.pair (encodeExpr c) (Nat.pair (encodeStmt sT) (encodeStmt sE))
  | .loop b r body => 4 + 6 * Nat.pair (encodeExpr b) (Nat.pair r (encodeStmt body))
  | .sim c xS aS wS rS tE dst =>
      5 + 6 * Nat.pair (encodeExpr c)
        (Nat.pair (encodeTape xS)
          (Nat.pair (encodeTape aS)
            (Nat.pair (encodeTape wS)
              (Nat.pair (encodeTape rS)
                (Nat.pair (encodeExpr tE) dst)))))

/-- Computable Gödel decoder for `Stmt`. -/
def decodeStmt (n : Nat) : Stmt :=
  let tag := n % 6
  let p := n / 6
  if tag = 0 then .skip
  else if tag = 1 then .assign (Nat.unpair p).1 (decodeExpr (Nat.unpair p).2)
  else if tag = 2 then .seq (decodeStmt (Nat.unpair p).1) (decodeStmt (Nat.unpair p).2)
  else if tag = 3 then
    let br := Nat.unpair (Nat.unpair p).2
    .ite (decodeExpr (Nat.unpair p).1) (decodeStmt br.1) (decodeStmt br.2)
  else if tag = 4 then
    let rb := Nat.unpair (Nat.unpair p).2
    .loop (decodeExpr (Nat.unpair p).1) rb.1 (decodeStmt rb.2)
  else
    let p1 := Nat.unpair p
    let p2 := Nat.unpair p1.2
    let p3 := Nat.unpair p2.2
    let p4 := Nat.unpair p3.2
    let p5 := Nat.unpair p4.2
    let p6 := Nat.unpair p5.2
    .sim (decodeExpr p1.1) (decodeTape p2.1) (decodeTape p3.1)
      (decodeTape p4.1) (decodeTape p5.1) (decodeExpr p6.1) p6.2
termination_by n
decreasing_by
  all_goals
    have h1 := Nat.unpair_left_le (n / 6)
    have h2 := Nat.unpair_right_le (n / 6)
    have h3 := Nat.unpair_left_le (Nat.unpair (n / 6)).2
    have h4 := Nat.unpair_right_le (Nat.unpair (n / 6)).2
    omega

/-- `decodeStmt (encodeStmt s) = s`. -/
@[simp] theorem decodeStmt_encodeStmt : ∀ s : Stmt, decodeStmt (encodeStmt s) = s
  | .skip => by rw [decodeStmt]; simp [encodeStmt]
  | .assign r e => by
      rw [decodeStmt]; set q := Nat.pair r (encodeExpr e)
      simp [encodeStmt, q, show (1 + 6 * q) % 6 = 1 by omega, show (1 + 6 * q) / 6 = q by omega,
            Nat.unpair_pair]
  | .seq s₁ s₂ => by
      rw [decodeStmt]; set q := Nat.pair (encodeStmt s₁) (encodeStmt s₂)
      simp [encodeStmt, q, show (2 + 6 * q) % 6 = 2 by omega, show (2 + 6 * q) / 6 = q by omega,
            Nat.unpair_pair, decodeStmt_encodeStmt s₁, decodeStmt_encodeStmt s₂]
  | .ite c sT sE => by
      rw [decodeStmt]; set q := Nat.pair (encodeExpr c) (Nat.pair (encodeStmt sT) (encodeStmt sE))
      simp [encodeStmt, q, show (3 + 6 * q) % 6 = 3 by omega, show (3 + 6 * q) / 6 = q by omega,
            Nat.unpair_pair, decodeStmt_encodeStmt sT, decodeStmt_encodeStmt sE]
  | .loop b r body => by
      rw [decodeStmt]; set q := Nat.pair (encodeExpr b) (Nat.pair r (encodeStmt body))
      simp [encodeStmt, q, show (4 + 6 * q) % 6 = 4 by omega, show (4 + 6 * q) / 6 = q by omega,
            Nat.unpair_pair, decodeStmt_encodeStmt body]
  | .sim c xS aS wS rS tE dst => by
      rw [decodeStmt]
      set q := Nat.pair (encodeExpr c)
        (Nat.pair (encodeTape xS) (Nat.pair (encodeTape aS)
          (Nat.pair (encodeTape wS) (Nat.pair (encodeTape rS) (Nat.pair (encodeExpr tE) dst)))))
      simp [encodeStmt, q, show (5 + 6 * q) % 6 = 5 by omega, show (5 + 6 * q) / 6 = q by omega,
            Nat.unpair_pair]

/-- Computable Gödel encoding of `AdvProg` into `Nat`. -/
def encodeProg (M : AdvProg) : Nat := Nat.pair (encodeStmt M.body) M.outReg

/-- Computable Gödel decoder from `Nat` onto `AdvProg`. -/
def decodeProg (code : Nat) : AdvProg :=
  ⟨decodeStmt (Nat.unpair code).1, (Nat.unpair code).2⟩

/-- `decodeProg` is a left inverse to `encodeProg`. -/
@[simp] theorem decodeProg_encodeProg (M : AdvProg) : decodeProg (encodeProg M) = M := by
  cases M; simp [decodeProg, encodeProg, Nat.unpair_pair]

/-- `encodeProg` is injective. -/
theorem encodeProg_injective : Function.Injective encodeProg := by
  intro M₁ M₂ h; simpa using congrArg decodeProg h

/-- `decodeProg` is surjective onto all `AdvProg`s. -/
theorem decodeProg_surjective : Function.Surjective decodeProg :=
  fun M => ⟨encodeProg M, decodeProg_encodeProg M⟩

/-! ### Step-Counted Operational Semantics and Universal Simulation (`runUniv`) -/

/-- Universal simulation step cost for running `decodeProg code` with step budget `t`:
`4 * (Nat.size code + 1) * (t + 1) + 4 = O(|code| · t)`. -/
def simStepBound (code t : Nat) : Nat :=
  4 * (Nat.size code + 1) * (t + 1) + 4

/-- `t < simStepBound code t` strictly for every `code` and `t`. -/
theorem lt_simStepBound (code t : Nat) : t < simStepBound code t := by
  unfold simStepBound
  have h2 : t + 1 ≤ (Nat.size code + 1) * (t + 1) := Nat.le_mul_of_pos_left (t + 1) (by omega)
  have h3 : 4 * (t + 1) ≤ 4 * (Nat.size code + 1) * (t + 1) := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 4 h2
  omega

/-- `simStepBound` is monotone in both `code` (via `Nat.size`) and `t`. -/
theorem simStepBound_mono {c₁ c₂ t₁ t₂ : Nat} (hc : Nat.size c₁ ≤ Nat.size c₂) (ht : t₁ ≤ t₂) :
    simStepBound c₁ t₁ ≤ simStepBound c₂ t₂ := by
  unfold simStepBound
  have h1 := Nat.mul_le_mul (show Nat.size c₁ + 1 ≤ Nat.size c₂ + 1 by omega)
                            (show t₁ + 1 ≤ t₂ + 1 by omega)
  have h2 : 4 * (Nat.size c₁ + 1) * (t₁ + 1) ≤ 4 * (Nat.size c₂ + 1) * (t₂ + 1) := by
    rw [Nat.mul_assoc, Nat.mul_assoc]; exact Nat.mul_le_mul_left 4 h1
  omega

/-- Bounded iteration helper executing `k` loop steps with strictly decreasing step budget. -/
def execLoopAux {budget : Nat} (idxReg : Nat)
    (runBody : (b : Nat) → b < budget → (Nat → Nat) → Option ((Nat → Nat) × { r : Nat // r ≤ b })) :
    Nat → Nat → (Nat → Nat) → (rem : Nat) → rem < budget →
      Option ((Nat → Nat) × { r : Nat // r ≤ rem })
  | 0, _, regs, rem, _ => some (regs, ⟨rem, Nat.le_refl rem⟩)
  | k + 1, idx, regs, rem, hrem =>
      if hpos : 0 < rem then
        let rem₁ := rem - 1
        have hlt₁ : rem₁ < budget := by omega
        match runBody rem₁ hlt₁ (Function.update regs idxReg idx) with
        | none => none
        | some (regs', ⟨rem₂, hle₂⟩) =>
            have hlt₂ : rem₂ < budget := Nat.lt_of_le_of_lt hle₂ hlt₁
            match execLoopAux idxReg runBody k (idx + 1) regs' rem₂ hlt₂ with
            | none => none
            | some (regs'', ⟨rem₃, hle₃⟩) => some (regs'', ⟨rem₃, by omega⟩)
      else none

/-- Well-founded step-counted operational semantics for `Stmt`. Returns `some (regs', ⟨rem, _⟩)`
when execution completes within `budget` steps with `rem` steps remaining, or `none` on timeout. -/
def execStmt (budget : Nat) (s : Stmt) (x α w r : Word) (regs : Nat → Nat) :
    Option ((Nat → Nat) × { rem : Nat // rem ≤ budget }) :=
  match s with
  | .skip => some (regs, ⟨budget, Nat.le_refl budget⟩)
  | .assign dst e =>
      if h : e.cost ≤ budget then
        some (Function.update regs dst (evalExpr x α w r regs e),
              ⟨budget - e.cost, Nat.sub_le budget e.cost⟩)
      else none
  | .seq s₁ s₂ =>
      match execStmt budget s₁ x α w r regs with
      | none => none
      | some (regs₁, ⟨rem₁, hle₁⟩) =>
          match execStmt rem₁ s₂ x α w r regs₁ with
          | none => none
          | some (regs₂, ⟨rem₂, hle₂⟩) => some (regs₂, ⟨rem₂, Nat.le_trans hle₂ hle₁⟩)
  | .ite cond sT sE =>
      if h : cond.cost ≤ budget then
        let rem₁ := budget - cond.cost
        have hlt : rem₁ < budget := by have := Expr.cost_pos cond; omega
        let branch := if evalExpr x α w r regs cond ≠ 0 then sT else sE
        match execStmt rem₁ branch x α w r regs with
        | none => none
        | some (regs', ⟨rem₂, hle₂⟩) => some (regs', ⟨rem₂, by omega⟩)
      else none
  | .loop bound idxReg body =>
      if h : bound.cost ≤ budget then
        let rem₁ := budget - bound.cost
        have hlt : rem₁ < budget := by have := Expr.cost_pos bound; omega
        let cnt := evalExpr x α w r regs bound
        match execLoopAux idxReg
            (fun b _hb rgs => execStmt b body x α w r rgs) cnt 0 regs rem₁ hlt with
        | none => none
        | some (regs', ⟨rem₂, hle₂⟩) => some (regs', ⟨rem₂, by omega⟩)
      else none
  | .sim codeE xSrc aSrc wSrc rSrc tExpr dstReg =>
      let cVal := evalExpr x α w r regs codeE
      let tVal := evalExpr x α w r regs tExpr
      let overhead := codeE.cost + xSrc.cost + aSrc.cost + wSrc.cost + rSrc.cost + tExpr.cost
      let total := overhead + simStepBound cVal tVal
      if h : total ≤ budget then
        have hlt : tVal < budget := by have := lt_simStepBound cVal tVal; omega
        let x' := evalTape x α w r regs xSrc
        let a' := evalTape x α w r regs aSrc
        let w' := evalTape x α w r regs wSrc
        let r' := evalTape x α w r regs rSrc
        let prog := decodeProg cVal
        let simOut :=
          match execStmt tVal prog.body x' a' w' r' (fun _ => 0) with
          | none => 0
          | some (rFin, _) => encodeTri (decodeTri (rFin prog.outReg))
        some (Function.update regs dstReg simOut, ⟨budget - total, Nat.sub_le budget total⟩)
      else none
termination_by (budget, s.size)
decreasing_by
  all_goals
    simp_wf
    first
      | (apply Prod.Lex.right; simp [Stmt.size]; omega)
      | (apply Prod.Lex.left; omega)
      | (by_cases heq : rem₁ = budget
         · subst heq; apply Prod.Lex.right; simp [Stmt.size]; omega
         · apply Prod.Lex.left; omega)

/-- Evaluates an `AdvProg` on `(x, α, w, r)` with step budget `budget`, returning `Option Bool`. -/
def evalProg (M : AdvProg) (x α w r : Word) (budget : Nat) : Option Bool :=
  match execStmt budget M.body x α w r (fun _ => 0) with
  | none => none
  | some (regs, _) => decodeTri (regs M.outReg)

/-- Concrete universal step-counted simulator running `decodeProg code` for `t` steps. -/
def runUniv (code : Nat) (x α w r : Word) (t : Nat) : Option Bool :=
  evalProg (decodeProg code) x α w r t

/-- `runUniv (encodeProg M) = evalProg M`. -/
@[simp] theorem runUniv_encodeProg (M : AdvProg) (x α w r : Word) (t : Nat) :
    runUniv (encodeProg M) x α w r t = evalProg M x α w r t := by
  simp [runUniv]

/-! ### Compositional Execution Lemmas -/

/-- Predicate asserting `execStmt` finishes within `budget` using at most `cost` steps and
producing register bank `regs'`. -/
def RunsTo (s : Stmt) (x α w r : Word) (regs : Nat → Nat) (budget : Nat)
    (regs' : Nat → Nat) (cost : Nat) : Prop :=
  cost ≤ budget ∧
    ∃ (rem : Nat) (hle : rem ≤ budget),
      execStmt budget s x α w r regs = some (regs', ⟨rem, hle⟩) ∧
      budget - cost ≤ rem

/-- Exact budget-shift lemma for `execLoopAux`. -/
theorem execLoopAux_budget_shift {B Δ : Nat} (idxReg : Nat)
    (run₁ : (b : Nat) → b < B → (Nat → Nat) → Option ((Nat → Nat) × { r : Nat // r ≤ b }))
    (run₂ : (b : Nat) → b < B + Δ → (Nat → Nat) → Option ((Nat → Nat) × { r : Nat // r ≤ b }))
    (hshift : ∀ (b : Nat) (hb : b < B) (rgs rgs' : Nat → Nat) (rem : Nat) (hle : rem ≤ b),
      run₁ b hb rgs = some (rgs', ⟨rem, hle⟩) →
      run₂ (b + Δ) (by omega) rgs = some (rgs', ⟨rem + Δ, by omega⟩)) :
    ∀ (k idx : Nat) (regs regs' : Nat → Nat) (rem remOut : Nat)
      (hrem : rem < B) (hleOut : remOut ≤ rem),
      execLoopAux idxReg run₁ k idx regs rem hrem = some (regs', ⟨remOut, hleOut⟩) →
      execLoopAux idxReg run₂ k idx regs (rem + Δ) (by omega) =
        some (regs', ⟨remOut + Δ, by omega⟩) := by
  intro k
  induction k with
  | zero =>
      intro idx regs regs' rem remOut hrem hleOut h
      simp only [execLoopAux, Option.some.injEq, Prod.mk.injEq, Subtype.mk.injEq] at h ⊢
      exact ⟨h.1, by omega⟩
  | succ k ih =>
      intro idx regs regs' rem remOut hrem hleOut h
      simp only [execLoopAux] at h
      split at h
      · next hpos =>
        cases hbody : run₁ (rem - 1) (by omega) (Function.update regs idxReg idx) with
        | none => rw [hbody] at h; cases h
        | some p₁ =>
          rcases p₁ with ⟨regs₁, ⟨rem₁, hle₁⟩⟩
          rw [hbody] at h; dsimp only at h
          cases hrec : execLoopAux idxReg run₁ k (idx + 1) regs₁ rem₁ (by omega) with
          | none => rw [hrec] at h; cases h
          | some p₂ =>
            rcases p₂ with ⟨regs₂, ⟨rem₂, hle₂⟩⟩
            rw [hrec] at h
            simp only [Option.some.injEq, Prod.mk.injEq, Subtype.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            have hpos' : 0 < rem + Δ := by omega
            have hbody' := hshift (rem - 1) (by omega) (Function.update regs idxReg idx)
              regs₁ rem₁ hle₁ hbody
            have hrec' := ih (idx + 1) regs₁ regs₂ rem₁ rem₂ (by omega) hle₂ hrec
            simp only [execLoopAux, hpos', ↓reduceDIte]
            have hsub : rem + Δ - 1 = (rem - 1) + Δ := by omega
            have hbody'' : run₂ (rem + Δ - 1) (by omega) (Function.update regs idxReg idx) =
                some (regs₁, ⟨rem₁ + Δ, by omega⟩) := by
              generalize_proofs hltA hleA
              revert hltA hleA
              rw [hsub]
              intro _ _
              exact hbody'
            rw [hbody'']; dsimp only; rw [hrec']
      · cases h

/-- Increasing the step budget by `Δ` preserves every successful `execStmt` run and increases the
remaining budget by `Δ`. -/
theorem execStmt_budget_shift (budget Δ : Nat) (s : Stmt) (x α w r : Word)
    (regs regs' : Nat → Nat) (rem : Nat) (hle : rem ≤ budget)
    (h : execStmt budget s x α w r regs = some (regs', ⟨rem, hle⟩)) :
    execStmt (budget + Δ) s x α w r regs = some (regs', ⟨rem + Δ, by omega⟩) := by
  induction budget using Nat.strong_induction_on generalizing s regs regs' rem with
  | h b ihB =>
    induction s generalizing b regs regs' rem with
    | skip =>
        simp only [execStmt, Option.some.injEq, Prod.mk.injEq, Subtype.mk.injEq] at h ⊢
        exact ⟨h.1, by omega⟩
    | assign dst e =>
        simp only [execStmt] at h ⊢
        split at h
        · next hcost =>
          simp only [Option.some.injEq, Prod.mk.injEq, Subtype.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          simp only [show e.cost ≤ b + Δ by omega, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq,
                     Subtype.mk.injEq, true_and]; omega
        · cases h
    | seq s₁ s₂ ih₁ ih₂ =>
        rw [execStmt] at h
        cases h1 : execStmt b s₁ x α w r regs with
        | none => rw [h1] at h; cases h
        | some p₁ =>
          rcases p₁ with ⟨regs₁, ⟨rem₁, hle₁⟩⟩
          rw [h1] at h; dsimp only at h
          cases h2 : execStmt rem₁ s₂ x α w r regs₁ with
          | none => rw [h2] at h; cases h
          | some p₂ =>
            rcases p₂ with ⟨regs₂, ⟨rem₂, hle₂⟩⟩
            rw [h2] at h
            simp only [Option.some.injEq, Prod.mk.injEq, Subtype.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            have h1' := ih₁ b ihB regs regs₁ rem₁ hle₁ h1
            have h2' := ih₂ rem₁ (fun m hm => ihB m (Nat.lt_of_lt_of_le hm hle₁))
              regs₁ regs₂ rem₂ hle₂ h2
            rw [execStmt, h1']; dsimp only; rw [h2']
    | ite cond sT sE _ _ =>
        rw [execStmt] at h
        split at h
        · next hcost =>
          dsimp only at h
          have hhc := Expr.cost_pos cond
          cases hb : execStmt (b - cond.cost)
              (if evalExpr x α w r regs cond ≠ 0 then sT else sE) x α w r regs with
          | none => rw [hb] at h; cases h
          | some p =>
            rcases p with ⟨regs₁, ⟨rem₁, hle₁⟩⟩
            rw [hb] at h
            simp only [Option.some.injEq, Prod.mk.injEq, Subtype.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            have hb' := ihB (b - cond.cost) (by omega)
              (if evalExpr x α w r regs cond ≠ 0 then sT else sE) regs regs₁ rem₁ hle₁ hb
            have hsub : b + Δ - cond.cost = (b - cond.cost) + Δ := by omega
            rw [execStmt]; simp only [show cond.cost ≤ b + Δ by omega, ↓reduceDIte]
            have hb'' : execStmt (b + Δ - cond.cost)
                (if evalExpr x α w r regs cond ≠ 0 then sT else sE) x α w r regs =
                some (regs₁, ⟨rem₁ + Δ, by omega⟩) := by
              generalize_proofs hleA
              revert hleA
              rw [hsub]
              intro _
              exact hb'
            rw [hb'']
        · cases h
    | loop bound idxReg body _ =>
        rw [execStmt] at h
        split at h
        · next hcost =>
          dsimp only at h
          have hhb := Expr.cost_pos bound
          have hltb : b - bound.cost < b := by omega
          cases hl : execLoopAux idxReg (fun b' _ rgs => execStmt b' body x α w r rgs)
              (evalExpr x α w r regs bound) 0 regs (b - bound.cost) hltb with
          | none => rw [hl] at h; cases h
          | some p =>
            rcases p with ⟨regs₁, ⟨rem₁, hle₁⟩⟩
            rw [hl] at h
            simp only [Option.some.injEq, Prod.mk.injEq, Subtype.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            have hsub : b + Δ - bound.cost = (b - bound.cost) + Δ := by omega
            have hl' := execLoopAux_budget_shift (B := b) (Δ := Δ) idxReg
              (fun b' _ rgs => execStmt b' body x α w r rgs)
              (fun b' _ rgs => execStmt b' body x α w r rgs)
              (fun b' hb' rgs rgs' rm hlm hr => ihB b' hb' body rgs rgs' rm hlm hr)
              (evalExpr x α w r regs bound) 0 regs regs₁ (b - bound.cost) rem₁ hltb hle₁ hl
            rw [execStmt]; simp only [show bound.cost ≤ b + Δ by omega, ↓reduceDIte]
            have hl'' : execLoopAux (budget := b + Δ) idxReg
                (fun b' _ rgs => execStmt b' body x α w r rgs)
                (evalExpr x α w r regs bound) 0 regs (b + Δ - bound.cost) (by omega) =
                some (regs₁, ⟨rem₁ + Δ, by omega⟩) := by
              generalize_proofs hltA hleA
              revert hltA hleA
              rw [hsub]
              intro _ _
              exact hl'
            rw [hl'']
        · cases h
    | sim codeE xSrc aSrc wSrc rSrc tExpr dstReg =>
        simp only [execStmt] at h ⊢
        split at h
        · next htot =>
          simp only [Option.some.injEq, Prod.mk.injEq, Subtype.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          simp only [show codeE.cost + xSrc.cost + aSrc.cost + wSrc.cost + rSrc.cost + tExpr.cost +
            simStepBound (evalExpr x α w r regs codeE) (evalExpr x α w r regs tExpr) ≤ b + Δ by omega,
            ↓reduceDIte, Option.some.injEq, Prod.mk.injEq, Subtype.mk.injEq, true_and]; omega
        · cases h

/-- `RunsTo` is closed under relaxing the step budget `budget ≤ budget'` and cost `cost ≤ cost'`. -/
theorem RunsTo.weaken {s : Stmt} {x α w r : Word} {regs regs' : Nat → Nat}
    {budget budget' cost cost' : Nat}
    (h : RunsTo s x α w r regs budget regs' cost)
    (hb : budget ≤ budget') (hc : cost ≤ cost') (hcb : cost' ≤ budget') :
    RunsTo s x α w r regs budget' regs' cost' := by
  rcases Nat.exists_eq_add_of_le hb with ⟨d, rfl⟩
  rcases h with ⟨_, rem, hle, hexec, hrem⟩
  refine ⟨hcb, rem + d, by omega, ?_, by omega⟩
  exact execStmt_budget_shift budget d s x α w r regs regs' rem hle hexec

/-- `RunsTo` for `Stmt.skip` (zero cost). -/
theorem runsTo_skip (x α w r : Word) (regs : Nat → Nat) (budget : Nat) :
    RunsTo .skip x α w r regs budget regs 0 :=
  ⟨Nat.zero_le budget, budget, Nat.le_refl budget, by simp [execStmt], by omega⟩

/-- `RunsTo` for `Stmt.assign` (cost `e.cost`). -/
theorem runsTo_assign (dst : Nat) (e : Expr) (x α w r : Word) (regs : Nat → Nat) (budget : Nat)
    (hb : e.cost ≤ budget) :
    RunsTo (.assign dst e) x α w r regs budget
      (Function.update regs dst (evalExpr x α w r regs e)) e.cost :=
  ⟨hb, budget - e.cost, Nat.sub_le _ _, by simp [execStmt, hb], Nat.le_refl _⟩

/-- `RunsTo` for assigning a constant `v` to register `dst` (cost `1`). -/
theorem runsTo_assign_const (dst v : Nat) (x α w r : Word) (regs : Nat → Nat) (budget : Nat)
    (hb : 1 ≤ budget) :
    RunsTo (.assign dst (.const v)) x α w r regs budget (Function.update regs dst v) 1 :=
  runsTo_assign dst (.const v) x α w r regs budget hb

/-- Compositional `RunsTo` rule for `Stmt.seq` returning an existentially quantified final state. -/
theorem runsTo_seq_exists {s₁ s₂ : Stmt} {x α w r : Word} {regs regs₁ : Nat → Nat}
    {budget c₁ c₂ : Nat} {P : (Nat → Nat) → Prop}
    (h₁ : RunsTo s₁ x α w r regs budget regs₁ c₁)
    (h₂ : ∀ b, budget - c₁ ≤ b → b ≤ budget → ∃ regs₂, RunsTo s₂ x α w r regs₁ b regs₂ c₂ ∧ P regs₂)
    (htot : c₁ + c₂ ≤ budget) :
    ∃ regs₂, RunsTo (.seq s₁ s₂) x α w r regs budget regs₂ (c₁ + c₂) ∧ P regs₂ := by
  rcases h₁ with ⟨_, rem₁, hle₁, hex₁, hrem₁⟩
  rcases h₂ rem₁ hrem₁ hle₁ with ⟨regs₂, ⟨_, rem₂, hle₂, hex₂, hrem₂⟩, hP⟩
  refine ⟨regs₂, ⟨htot, rem₂, Nat.le_trans hle₂ hle₁, ?_, by omega⟩, hP⟩
  rw [execStmt, hex₁]; dsimp only; rw [hex₂]

/-- Compositional `RunsTo` rule for `Stmt.seq`. -/
theorem runsTo_seq {s₁ s₂ : Stmt} {x α w r : Word} {regs regs₁ regs₂ : Nat → Nat}
    {budget c₁ c₂ : Nat}
    (h₁ : RunsTo s₁ x α w r regs budget regs₁ c₁)
    (h₂ : ∀ b, budget - c₁ ≤ b → b ≤ budget → RunsTo s₂ x α w r regs₁ b regs₂ c₂)
    (htot : c₁ + c₂ ≤ budget) :
    RunsTo (.seq s₁ s₂) x α w r regs budget regs₂ (c₁ + c₂) := by
  rcases h₁ with ⟨_, rem₁, hle₁, hex₁, hrem₁⟩
  rcases h₂ rem₁ hrem₁ hle₁ with ⟨_, rem₂, hle₂, hex₂, hrem₂⟩
  refine ⟨htot, rem₂, Nat.le_trans hle₂ hle₁, ?_, by omega⟩
  rw [execStmt, hex₁]; dsimp only; rw [hex₂]

/-- `RunsTo` rule for `Stmt.ite` when the condition evaluates to a nonzero value. -/
theorem runsTo_ite_true {cond : Expr} {sT sE : Stmt} {x α w r : Word} {regs regs' : Nat → Nat}
    {budget c : Nat}
    (hcond : evalExpr x α w r regs cond ≠ 0) (htot : cond.cost + c ≤ budget)
    (hT : RunsTo sT x α w r regs (budget - cond.cost) regs' c) :
    RunsTo (.ite cond sT sE) x α w r regs budget regs' (cond.cost + c) := by
  have hc : cond.cost ≤ budget := by omega
  rcases hT with ⟨_, rem, hle, hex, hrem⟩
  refine ⟨htot, rem, by omega, ?_, by omega⟩
  rw [execStmt]; simp only [hc, ↓reduceDIte, hcond, ne_eq, not_false_eq_true, ↓reduceIte]; rw [hex]

/-- `RunsTo` rule for `Stmt.ite` when the condition evaluates to `0`. -/
theorem runsTo_ite_false {cond : Expr} {sT sE : Stmt} {x α w r : Word} {regs regs' : Nat → Nat}
    {budget c : Nat}
    (hcond : evalExpr x α w r regs cond = 0) (htot : cond.cost + c ≤ budget)
    (hE : RunsTo sE x α w r regs (budget - cond.cost) regs' c) :
    RunsTo (.ite cond sT sE) x α w r regs budget regs' (cond.cost + c) := by
  have hc : cond.cost ≤ budget := by omega
  rcases hE with ⟨_, rem, hle, hex, hrem⟩
  refine ⟨htot, rem, by omega, ?_, by omega⟩
  rw [execStmt]; simp only [hc, ↓reduceDIte, hcond, ne_eq, not_true_eq_false, ↓reduceIte]; rw [hex]

/-- Existential invariant `RunsTo` rule for `Stmt.loop` with uniform per-iteration cost `stepCost`. -/
theorem runsTo_loop_inv {bound : Expr} {idxReg : Nat} {body : Stmt} {x α w r : Word}
    {regs₀ : Nat → Nat} {budget stepCost : Nat} (Inv : Nat → (Nat → Nat) → Prop)
    (hinit : Inv 0 regs₀)
    (htot : bound.cost + evalExpr x α w r regs₀ bound * (stepCost + 1) ≤ budget)
    (hstep : ∀ (idx b : Nat) (rgs : Nat → Nat),
      idx < evalExpr x α w r regs₀ bound → Inv idx rgs → stepCost ≤ b → b < budget →
      ∃ rgs', RunsTo body x α w r (Function.update rgs idxReg idx) b rgs' stepCost ∧
              Inv (idx + 1) rgs') :
    ∃ regsF,
      RunsTo (.loop bound idxReg body) x α w r regs₀ budget regsF
        (bound.cost + evalExpr x α w r regs₀ bound * (stepCost + 1)) ∧
      Inv (evalExpr x α w r regs₀ bound) regsF := by
  have hbc : bound.cost ≤ budget := by omega
  have hbp := Expr.cost_pos bound
  set cnt := evalExpr x α w r regs₀ bound
  have haux : ∀ (k idx rem : Nat) (hrem : rem < budget) (rgs : Nat → Nat),
      idx + k = cnt → Inv idx rgs → k * (stepCost + 1) ≤ rem →
      ∃ (rgsOut : Nat → Nat) (remOut : Nat) (hle : remOut ≤ rem),
        execLoopAux idxReg (fun b _ rg => execStmt b body x α w r rg) k idx rgs rem hrem =
          some (rgsOut, ⟨remOut, hle⟩) ∧
        rem - k * (stepCost + 1) ≤ remOut ∧ Inv (idx + k) rgsOut := by
    intro k
    induction k with
    | zero =>
        intro idx rem hrem rgs _ hI _
        exact ⟨rgs, rem, Nat.le_refl rem, by simp [execLoopAux], by omega, by simpa using hI⟩
    | succ k ih =>
        intro idx rem hrem rgs hik hI hcost
        have hpos : 0 < rem := by
          have : 1 ≤ (k + 1) * (stepCost + 1) :=
            Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le k))
              (Nat.succ_le_succ (Nat.zero_le stepCost))
          omega
        have hstepEq : (k + 1) * (stepCost + 1) = k * (stepCost + 1) + (stepCost + 1) := by ring
        rcases hstep idx (rem - 1) rgs (by omega) hI (by omega) (by omega) with
          ⟨rgs₁, ⟨_, rem₁, hle₁, hex₁, hrem₁⟩, hI₁⟩
        rcases ih (idx + 1) rem₁ (by omega) rgs₁ (by omega) hI₁ (by omega) with
          ⟨rgs₂, rem₂, hle₂, hex₂, hrem₂, hI₂⟩
        refine ⟨rgs₂, rem₂, by omega, ?_, by omega, ?_⟩
        · simp only [execLoopAux, hpos, ↓reduceDIte]; rw [hex₁]; dsimp only; rw [hex₂]
        · rwa [show idx + 1 + k = idx + (k + 1) by omega] at hI₂
  rcases haux cnt 0 (budget - bound.cost) (by omega) regs₀ (by omega) hinit (by omega) with
    ⟨rgsF, remF, hleF, hexLoop, hremF, hIF⟩
  refine ⟨rgsF, ⟨htot, remF, by omega, ?_, by omega⟩, by simpa using hIF⟩
  rw [execStmt]; simp only [hbc, ↓reduceDIte]; rw [show evalExpr x α w r regs₀ bound = cnt from rfl]
  rw [hexLoop]

/-- Exact `RunsTo` rule for `Stmt.sim`. -/
theorem runsTo_sim (codeE : Expr) (xSrc aSrc wSrc rSrc : TapeSpec) (tExpr : Expr) (dstReg : Nat)
    (x α w r : Word) (regs : Nat → Nat) (budget : Nat)
    (htot : codeE.cost + xSrc.cost + aSrc.cost + wSrc.cost + rSrc.cost + tExpr.cost +
      simStepBound (evalExpr x α w r regs codeE) (evalExpr x α w r regs tExpr) ≤ budget) :
    RunsTo (.sim codeE xSrc aSrc wSrc rSrc tExpr dstReg) x α w r regs budget
      (Function.update regs dstReg
        (encodeTri (runUniv (evalExpr x α w r regs codeE)
          (evalTape x α w r regs xSrc) (evalTape x α w r regs aSrc)
          (evalTape x α w r regs wSrc) (evalTape x α w r regs rSrc)
          (evalExpr x α w r regs tExpr))))
      (codeE.cost + xSrc.cost + aSrc.cost + wSrc.cost + rSrc.cost + tExpr.cost +
        simStepBound (evalExpr x α w r regs codeE) (evalExpr x α w r regs tExpr)) := by
  refine ⟨htot, budget - (codeE.cost + xSrc.cost + aSrc.cost + wSrc.cost + rSrc.cost +
    tExpr.cost + simStepBound (evalExpr x α w r regs codeE) (evalExpr x α w r regs tExpr)),
    Nat.sub_le _ _, ?_, Nat.le_refl _⟩
  rw [execStmt]; simp only [htot, ↓reduceDIte, runUniv, evalProg]
  cases execStmt (evalExpr x α w r regs tExpr)
      (decodeProg (evalExpr x α w r regs codeE)).body
      (evalTape x α w r regs xSrc) (evalTape x α w r regs aSrc)
      (evalTape x α w r regs wSrc) (evalTape x α w r regs rSrc) (fun _ => 0) with
  | none => simp [encodeTri]
  | some p => simp

/-- Extracting `evalProg` from a `RunsTo` proof on `M.body`. -/
theorem evalProg_of_runsTo {M : AdvProg} {x α w r : Word} {budget cost : Nat}
    {regs' : Nat → Nat} (h : RunsTo M.body x α w r (fun _ => 0) budget regs' cost) :
    evalProg M x α w r budget = decodeTri (regs' M.outReg) := by
  rcases h with ⟨_, rem, hle, hex, _⟩
  simp [evalProg, hex]

/-! ## Section 4: Unified `SemanticSpec` Framework and Reusable Helpers -/

/-- Uniform exponential deterministic step budget dominating brute-force semantic evaluation
for all five semantic classes: `1024 * 2 ^ (m + 2 * t) * (simStepBound code t + 1) + 1024`. -/
def bruteBudget (code m t : Nat) : Nat :=
  1024 * 2 ^ (m + 2 * t) * (simStepBound code t + 1) + 1024

/-- `2 ^ (m + 2 * t) ≤ bruteBudget code m t`. -/
theorem two_pow_le_bruteBudget (code m t : Nat) : 2 ^ (m + 2 * t) ≤ bruteBudget code m t := by
  unfold bruteBudget
  have h3 : 2 ^ (m + 2 * t) * 1 ≤ 1024 * 2 ^ (m + 2 * t) * (simStepBound code t + 1) := by
    calc 2 ^ (m + 2 * t) * 1 = 1 * 2 ^ (m + 2 * t) * 1 := by ring
      _ ≤ 1024 * 2 ^ (m + 2 * t) * (simStepBound code t + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (by omega)
  omega

/-- Elementary bound `n ≤ 2 ^ n` for all `n : Nat`. -/
theorem nat_le_two_pow : ∀ n : Nat, n ≤ 2 ^ n
  | 0 => Nat.zero_le 1
  | n + 1 => by
      have ih := nat_le_two_pow n
      have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
      rw [pow_succ']; omega

/-- Fixed output register for `SemanticSpec.bruteStmt` (`reg 4`). -/
abbrev bruteOutReg : Nat := 4

section SemanticSpecDef
open Classical

/-- Unified semantic/promise complexity class specification.
Captures any semantic class via:
- `PromiseAt M n α t`: length-`n` semantic promise predicate for machine `M`, advice `α`, budget `t`;
- `semanticVal M x α t`: semantic output bit of `M` on `(x, α)` in budget `t`;
- `det_closure`: deterministic `0`-error computations satisfy `PromiseAt` and preserve their bit;
- `sim_transfer`: prefix-simulation transfer across arbitrary length-preserving maps `φ`;
- `bruteStmt` / `bruteStmt_spec`: deterministic brute-force promise/flip evaluator running within
  `bruteBudget code m t` steps. -/
structure SemanticSpec where
  -- Length-`n` semantic promise predicate for machine `M` with advice `α` and budget `t`.
  PromiseAt : AdvProg → Nat → Word → Nat → Prop
  -- Semantic output bit of machine `M` on input `x` with advice `α` and budget `t`.
  semanticVal : AdvProg → Word → Word → Nat → Bool
  -- Deterministic closure: any machine returning `some (f x)` identically over all `(w, r)`
  -- satisfies `PromiseAt` and computes `f x`.
  det_closure :
    ∀ (M : AdvProg) (n : Nat) (α : Word) (t : Nat) (f : Word → Bool),
      (∀ (x : Word), x.length = n → ∀ (w : Fin t → Bool) (r : Fin t → Bool),
        evalProg M x α (vecToWord w) (vecToWord r) t = some (f x)) →
      PromiseAt M n α t ∧ ∀ (x : Word), x.length = n → semanticVal M x α t = f x
  -- Universal simulation transfer across arbitrary length-preserving maps `φ`.
  sim_transfer :
    ∀ (D M : AdvProg) (m n : Nat) (φ : Word → Word) (αm αD : Word) (t T : Nat) (ht : t ≤ T),
      (∀ x : Word, x.length = n → (φ x).length = m) →
      PromiseAt M m αm t →
      (∀ (x : Word), x.length = n → ∀ (w : Fin T → Bool) (r : Fin T → Bool),
        evalProg D x αD (vecToWord w) (vecToWord r) T =
          evalProg M (φ x) αm (vecToWord (prefixVec ht w)) (vecToWord (prefixVec ht r)) t) →
      PromiseAt D n αD T ∧
        ∀ (x : Word), x.length = n → semanticVal D x αD T = semanticVal M (φ x) αm t
  -- Concrete deterministic brute-force statement reading `(code, m, k, t)` from registers `0..3`
  -- and writing the flipped semantic value (or `some false` if the promise fails) to register `4`.
  bruteStmt : Stmt
  -- Soundness and exact runtime bound for `bruteStmt`.
  bruteStmt_spec :
    ∀ (code m k t : Nat) (x α w r : Word) (regs : Nat → Nat) (budget : Nat),
      regs 0 = code → regs 1 = m → regs 2 = k → regs 3 = t →
      m + k ≤ x.length →
      bruteBudget code m t ≤ budget →
      ∃ (regs' : Nat → Nat),
        RunsTo bruteStmt x α w r regs budget regs' (bruteBudget code m t) ∧
        decodeTri (regs' bruteOutReg) =
          some (if PromiseAt (decodeProg code) m (x.take k) t
                then !(semanticVal (decodeProg code) (x.take m) (x.take k) t)
                else false)

end SemanticSpecDef

/-- Length-`n` decision predicate for `(M, α)` deciding `L` in class `S` with budget `t`. -/
def DecidesAt (S : SemanticSpec) (M : AdvProg) (n : Nat) (α : Word) (t : Nat)
    (L : Word → Bool) : Prop :=
  S.PromiseAt M n α t ∧ ∀ (x : Word), x.length = n → S.semanticVal M x α t = L x

/-- Language `L` lies in the semantic class `S` with time budget `T` and advice length `f`. -/
def InSemanticClass (S : SemanticSpec) (T f : Nat → Nat) (L : Word → Bool) : Prop :=
  ∃ (M : AdvProg) (α : Nat → Word),
    (∀ n, (α n).length = f n) ∧
    (∀ n, DecidesAt S M n (α n) (T n) L)

/-- Language `L` lies in the polynomial-time semantic class `𝒞_S(O(n^a))/k`. -/
def InSemanticPolyClass (S : SemanticSpec) (a k : Nat) (L : Word → Bool) : Prop :=
  ∃ (c : Nat), 1 ≤ c ∧
    InSemanticClass S (fun n => c * (n + 1) ^ a + c) (fun _ => k) L

/-! ### Reusable Clocked Helper Statements (`pow2Stmt`, `polyEvalStmt`, `clockWrapProg`) -/

/-- Statement computing `2 ^ (regs expR)` into `dstR` using loop counter `idxR`. -/
def pow2Stmt (expR dstR idxR : Nat) : Stmt :=
  .seq (.assign dstR (.const 1))
    (.loop (.reg expR) idxR (.assign dstR (.bin .mul (.const 2) (.reg dstR))))

/-- Exact specification and step bound `5 * (regs expR) + 2` for `pow2Stmt`. -/
theorem pow2Stmt_spec (expR dstR idxR : Nat) (h1 : expR ≠ dstR) (_h2 : expR ≠ idxR) (h3 : dstR ≠ idxR)
    (x α w r : Word) (regs : Nat → Nat) (budget : Nat)
    (hb : 5 * regs expR + 2 ≤ budget) :
    ∃ regs' : Nat → Nat,
      RunsTo (pow2Stmt expR dstR idxR) x α w r regs budget regs' (5 * regs expR + 2) ∧
      regs' dstR = 2 ^ regs expR ∧
      (∀ u, u ≠ dstR → u ≠ idxR → regs' u = regs u) := by
  set e := regs expR
  have h1s := runsTo_assign_const dstR 1 x α w r regs budget (by omega)
  have h2s : ∀ b, budget - 1 ≤ b → b ≤ budget →
      ∃ regsF, RunsTo (.loop (.reg expR) idxR (.assign dstR (.bin .mul (.const 2) (.reg dstR))))
        x α w r (Function.update regs dstR 1) b regsF (1 + e * 4) ∧
        (regsF dstR = 2 ^ e ∧ ∀ u, u ≠ dstR → u ≠ idxR → regsF u = regs u) := by
    intro b hblo _
    have hev : evalExpr x α w r (Function.update regs dstR 1) (.reg expR) = e := by
      simp [evalExpr, Function.update, h1, e]
    rcases runsTo_loop_inv
      (Inv := fun j rg => rg dstR = 2 ^ j ∧ ∀ u, u ≠ dstR → u ≠ idxR → rg u = regs u)
      (regs₀ := Function.update regs dstR 1)
      (bound := .reg expR) (idxReg := idxR)
      (body := .assign dstR (.bin .mul (.const 2) (.reg dstR)))
      (x := x) (α := α) (w := w) (r := r) (budget := b) (stepCost := 3)
      ⟨by simp, fun u hu _ => by simp [Function.update, hu]⟩
      (by simp only [Expr.cost, hev]; omega)
      (by
        intro idx b' rgs _ ⟨hdst, hfr⟩ hb' _
        have ha := runsTo_assign dstR (.bin .mul (.const 2) (.reg dstR))
          x α w r (Function.update rgs idxR idx) b' (by simp [Expr.cost]; omega)
        refine ⟨_, by simpa [Expr.cost] using ha, ?_, ?_⟩
        · simp [evalExpr, evalBinOp, Function.update, h3, hdst, pow_succ']
        · intro u hud hui; simp [Function.update, hud, hui, hfr u hud hui]) with
      ⟨regsF, hruns, hinv⟩
    exact ⟨regsF, by simpa [Expr.cost, hev] using hruns, by simpa [hev] using hinv⟩
  rcases runsTo_seq_exists h1s h2s (by omega) with ⟨regsF, hruns, hres⟩
  exact ⟨regsF, hruns.weaken (Nat.le_refl budget) (by omega) (by omega), hres⟩

/-- Statement computing `c * (regs inR + 1) ^ a + c` into `outR` using loop counter `idxR`. -/
def polyEvalStmt (a c inR outR idxR : Nat) : Stmt :=
  .seq (.assign outR (.const c))
    (.seq
      (.loop (.const a) idxR
        (.assign outR (.bin .mul (.reg outR) (.bin .add (.reg inR) (.const 1)))))
      (.assign outR (.bin .add (.reg outR) (.const c))))

/-- Exact specification and constant step bound `6 * a + 6` for `polyEvalStmt`. -/
theorem polyEvalStmt_spec (a c inR outR idxR : Nat)
    (h1 : inR ≠ outR) (h2 : inR ≠ idxR) (h3 : outR ≠ idxR)
    (x α w r : Word) (regs : Nat → Nat) (budget : Nat)
    (hb : 6 * a + 6 ≤ budget) :
    ∃ regs' : Nat → Nat,
      RunsTo (polyEvalStmt a c inR outR idxR) x α w r regs budget regs' (6 * a + 6) ∧
      regs' outR = c * (regs inR + 1) ^ a + c ∧
      (∀ u, u ≠ outR → u ≠ idxR → regs' u = regs u) := by
  set n := regs inR
  have h1s := runsTo_assign_const outR c x α w r regs budget (by omega)
  have hmid : ∀ b, budget - 1 ≤ b → b ≤ budget →
      ∃ regsF, RunsTo
        (.seq
          (.loop (.const a) idxR
            (.assign outR (.bin .mul (.reg outR) (.bin .add (.reg inR) (.const 1)))))
          (.assign outR (.bin .add (.reg outR) (.const c))))
        x α w r (Function.update regs outR c) b regsF ((1 + a * 6) + 3) ∧
        (regsF outR = c * (n + 1) ^ a + c ∧ ∀ u, u ≠ outR → u ≠ idxR → regsF u = regs u) := by
    intro b hblo _
    rcases runsTo_loop_inv
      (Inv := fun j rg => rg outR = c * (n + 1) ^ j ∧ ∀ u, u ≠ outR → u ≠ idxR → rg u = regs u)
      (regs₀ := Function.update regs outR c)
      (bound := .const a) (idxReg := idxR)
      (body := .assign outR (.bin .mul (.reg outR) (.bin .add (.reg inR) (.const 1))))
      (x := x) (α := α) (w := w) (r := r) (budget := b) (stepCost := 5)
      ⟨by simp, fun u hu _ => by simp [Function.update, hu]⟩
      (by simp [Expr.cost, evalExpr]; omega)
      (by
        intro idx b' rgs _ ⟨hout, hfr⟩ hb' _
        have ha := runsTo_assign outR (.bin .mul (.reg outR) (.bin .add (.reg inR) (.const 1)))
          x α w r (Function.update rgs idxR idx) b' (by simp [Expr.cost]; omega)
        refine ⟨_, by simpa [Expr.cost] using ha, ?_, ?_⟩
        · simp only [Function.update_self, evalExpr, evalBinOp, Function.update_of_ne h3,
                     Function.update_of_ne h2, hout, hfr inR h1 h2, n]
          rw [pow_succ, Nat.mul_assoc]
        · intro u huo hui; simp [Function.update, huo, hui, hfr u huo hui]) with
      ⟨regsA, hloopRuns, houtA, hfrA⟩
    refine runsTo_seq_exists (by simpa [Expr.cost, evalExpr] using hloopRuns) ?_ (by omega)
    intro b₂ hb₂lo _
    have ha2 := runsTo_assign outR (.bin .add (.reg outR) (.const c)) x α w r regsA b₂
      (by simp [Expr.cost]; omega)
    refine ⟨_, by simpa [Expr.cost] using ha2, ?_, ?_⟩
    · simp [evalExpr, evalBinOp, houtA]
    · intro u huo hui; simp [Function.update, huo, hfrA u huo hui]
  rcases runsTo_seq_exists h1s hmid (by omega) with ⟨regsF, hruns, hres⟩
  exact ⟨regsF, hruns.weaken (Nat.le_refl budget) (by omega) (by omega), hres⟩

/-- Clocked universal wrapper simulating `decodeProg code` with advice prefix length `k` and
polynomial step budget `c * (|x| + 1)^a + c`. -/
def clockWrapProg (code a c k : Nat) : AdvProg where
  body :=
    .seq (.assign 0 .lenX)
      (.seq (polyEvalStmt a c 0 1 2)
        (.sim (.const code)
          (.sliceX (.const 0) (.reg 0))
          (.sliceA (.const 0) (.const k))
          (.sliceW (.reg 1))
          (.sliceR (.reg 1))
          (.reg 1) 3))
  outReg := 3

/-- Exact evaluation of `clockWrapProg` whenever the outer budget covers `polyEvalStmt` plus
`simStepBound`. -/
theorem evalProg_clockWrapProg (M : AdvProg) (a c k : Nat) (x α w r : Word) (budget : Nat)
    (hb : 6 * a + 20 + simStepBound (encodeProg M) (c * (x.length + 1) ^ a + c) ≤ budget) :
    evalProg (clockWrapProg (encodeProg M) a c k) x α w r budget =
      evalProg M x (α.take k) (w.take (c * (x.length + 1) ^ a + c))
        (r.take (c * (x.length + 1) ^ a + c)) (c * (x.length + 1) ^ a + c) := by
  set tVal := c * (x.length + 1) ^ a + c
  have h1 : RunsTo (.assign 0 .lenX) x α w r (fun _ => 0) budget
      (Function.update (fun _ => 0) 0 x.length) 1 :=
    runsTo_assign 0 .lenX x α w r (fun _ => 0) budget (by simp [Expr.cost]; omega)
  rcases runsTo_seq_exists (c₂ := (6 * a + 6) + (12 + simStepBound (encodeProg M) tVal))
    (P := fun rg => decodeTri (rg 3) = evalProg M x (α.take k) (w.take tVal) (r.take tVal) tVal)
    h1 (by
      intro b hblo _
      rcases polyEvalStmt_spec a c 0 1 2 (by decide) (by decide) (by decide)
        x α w r (Function.update (fun _ => 0) 0 x.length) b (by omega) with
        ⟨regs₁, hpoly, hreg1, hfr⟩
      have hr0 : regs₁ 0 = x.length := by rw [hfr 0 (by decide) (by decide)]; simp
      have hr1 : regs₁ 1 = tVal := by simpa [tVal] using hreg1
      refine runsTo_seq_exists (c₂ := 12 + simStepBound (encodeProg M) tVal) hpoly (by
        intro b₂ hb₂lo _
        have hs := runsTo_sim (.const (encodeProg M))
          (.sliceX (.const 0) (.reg 0)) (.sliceA (.const 0) (.const k))
          (.sliceW (.reg 1)) (.sliceR (.reg 1)) (.reg 1) 3
          x α w r regs₁ b₂ (by simp [Expr.cost, TapeSpec.cost, evalExpr, hr1]; omega)
        refine ⟨_, by simpa [Expr.cost, TapeSpec.cost, evalExpr, hr1] using hs, ?_⟩
        simp [evalTape, evalExpr, hr0, hr1]) (by omega)) (by omega) with ⟨regsF, hruns, hdec⟩
  rw [evalProg_of_runsTo hruns]
  exact hdec

/-- Polynomial-time and advice-width monotonicity of `InSemanticPolyClass`: for any `SemanticSpec S`,
if `a ≤ b` and `k₁ ≤ k₂`, then `𝒞_S(n^a)/k₁ ⊆ 𝒞_S(n^b)/k₂`. -/
theorem inSemanticPolyClass_mono {S : SemanticSpec} {a b k₁ k₂ : Nat} {L : Word → Bool}
    (hab : a ≤ b) (hk : k₁ ≤ k₂) (h : InSemanticPolyClass S a k₁ L) :
    InSemanticPolyClass S b k₂ L := by
  rcases h with ⟨c, hc, M, α, hαlen, hdec⟩
  set C := 6 * a + 20 + 4 * (Nat.size (encodeProg M) + 1) * (2 * c + 1) + 4
  have hszC : 4 * (2 * c + 1) ≤ 4 * (Nat.size (encodeProg M) + 1) * (2 * c + 1) := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left 4 (Nat.le_mul_of_pos_left _ (by omega))
  refine ⟨C, by omega, clockWrapProg (encodeProg M) a c k₁,
    fun n => α n ++ List.replicate (k₂ - k₁) false, ?_, ?_⟩
  · intro n; simp [hαlen n]; omega
  · intro n
    set t := c * (n + 1) ^ a + c
    set T := C * (n + 1) ^ b + C
    have hpow : (n + 1) ^ a ≤ (n + 1) ^ b := Nat.pow_le_pow_right (by omega) hab
    have ht_le : t ≤ T := by
      have h1 : c ≤ C := by omega
      exact Nat.add_le_add (Nat.mul_le_mul h1 hpow) h1
    have hbudget : 6 * a + 20 + simStepBound (encodeProg M) t ≤ T := by
      have hpow1 : 1 ≤ (n + 1) ^ b := Nat.one_le_pow _ _ (by omega)
      have ht1 : t + 1 ≤ (2 * c + 1) * (n + 1) ^ b := by
        have h1 : c * (n + 1) ^ a ≤ c * (n + 1) ^ b := Nat.mul_le_mul_left c hpow
        have h2 : c + 1 ≤ (c + 1) * (n + 1) ^ b := Nat.le_mul_of_pos_right _ (by omega)
        calc t + 1 = c * (n + 1) ^ a + (c + 1) := by omega
          _ ≤ c * (n + 1) ^ b + (c + 1) * (n + 1) ^ b := by omega
          _ = (2 * c + 1) * (n + 1) ^ b := by ring
      unfold simStepBound
      have hmul : 4 * (Nat.size (encodeProg M) + 1) * (t + 1) ≤
          (4 * (Nat.size (encodeProg M) + 1) * (2 * c + 1)) * (n + 1) ^ b := by
        calc 4 * (Nat.size (encodeProg M) + 1) * (t + 1)
            ≤ 4 * (Nat.size (encodeProg M) + 1) * ((2 * c + 1) * (n + 1) ^ b) :=
              Nat.mul_le_mul_left _ ht1
          _ = (4 * (Nat.size (encodeProg M) + 1) * (2 * c + 1)) * (n + 1) ^ b := by ring
      have hmul2 : (4 * (Nat.size (encodeProg M) + 1) * (2 * c + 1)) * (n + 1) ^ b ≤
          C * (n + 1) ^ b := Nat.mul_le_mul_right _ (by omega)
      omega
    have htakeA : (α n ++ List.replicate (k₂ - k₁) false).take k₁ = α n := by
      rw [List.take_append_of_le_length (by rw [hαlen n]), List.take_of_length_le (by rw [hαlen n])]
    rcases hdec n with ⟨hprom, hval⟩
    have htr := S.sim_transfer (clockWrapProg (encodeProg M) a c k₁) M n n id
      (α n) (α n ++ List.replicate (k₂ - k₁) false) t T ht_le (fun _ hx => hx) hprom
      (by
        intro x hx w r
        rw [evalProg_clockWrapProg M a c k₁ x _ _ _ T (by simpa [hx] using hbudget)]
        rw [hx, htakeA, show c * (n + 1) ^ a + c = t from rfl,
            vecToWord_take_eq_prefixVec ht_le w, vecToWord_take_eq_prefixVec ht_le r]; rfl)
    refine ⟨htr.1, fun x hx => ?_⟩
    rw [htr.2 x hx]
    exact hval x hx

/-! ## Section 5: Generic Counting Loops and Outer Brute-Force Harness -/

section BruteForceHarness
open Classical

/-- Generic clocked counting loop enumerating `idx ∈ {0, …, regs powR - 1}` and counting how many
satisfy `encodeTri (runUniv (regs 0) xSrc aSrc wSrc rSrc (regs 3)) = target` into `cntR`. -/
def countLoop (xSrc aSrc wSrc rSrc : TapeSpec) (powR idxR simR cntR target : Nat) : Stmt :=
  .seq (.assign cntR (.const 0))
    (.loop (.reg powR) idxR
      (.seq (.sim (.reg 0) xSrc aSrc wSrc rSrc (.reg 3) simR)
        (.ite (.bin .eq (.reg simR) (.const target))
          (.assign cntR (.bin .add (.reg cntR) (.const 1)))
          .skip)))

/-- Exact specification and step bound for `countLoop`. -/
theorem countLoop_spec (xSrc aSrc wSrc rSrc : TapeSpec) (powR idxR simR cntR target : Nat)
    (hdist : powR ≠ cntR ∧ powR ≠ idxR ∧ powR ≠ simR ∧
             idxR ≠ cntR ∧ idxR ≠ simR ∧ simR ≠ cntR ∧
             0 ≠ cntR ∧ 0 ≠ idxR ∧ 0 ≠ simR ∧
             3 ≠ cntR ∧ 3 ≠ idxR ∧ 3 ≠ simR)
    (x α w r : Word) (regs : Nat → Nat) (budget : Nat)
    (xVal aVal : Word) (wFn rFn : Nat → Word)
    (hsrc : ∀ (idx : Nat) (rgs : Nat → Nat),
      rgs idxR = idx →
      (∀ u, u ≠ cntR → u ≠ idxR → u ≠ simR → rgs u = regs u) →
      evalTape x α w r rgs xSrc = xVal ∧
      evalTape x α w r rgs aSrc = aVal ∧
      evalTape x α w r rgs wSrc = wFn idx ∧
      evalTape x α w r rgs rSrc = rFn idx)
    (hcostSrc : xSrc.cost + aSrc.cost + wSrc.cost + rSrc.cost ≤ 16)
    (hb : regs powR * (simStepBound (regs 0) (regs 3) + 28) + 2 ≤ budget) :
    ∃ regs' : Nat → Nat,
      RunsTo (countLoop xSrc aSrc wSrc rSrc powR idxR simR cntR target)
        x α w r regs budget regs'
        (regs powR * (simStepBound (regs 0) (regs 3) + 28) + 2) ∧
      regs' cntR =
        ((Finset.range (regs powR)).filter (fun idx =>
          encodeTri (runUniv (regs 0) xVal aVal (wFn idx) (rFn idx) (regs 3)) = target)).card ∧
      (∀ u, u ≠ cntR → u ≠ idxR → u ≠ simR → regs' u = regs u) := by
  set P := regs powR
  set code := regs 0
  set t := regs 3
  let cntAt : Nat → Nat := fun j =>
    ((Finset.range j).filter (fun idx =>
      encodeTri (runUniv code xVal aVal (wFn idx) (rFn idx) t) = target)).card
  have h1 := runsTo_assign_const cntR 0 x α w r regs budget (by omega)
  have h2 : ∀ b, budget - 1 ≤ b → b ≤ budget →
      ∃ regsF, RunsTo
        (.loop (.reg powR) idxR
          (.seq (.sim (.reg 0) xSrc aSrc wSrc rSrc (.reg 3) simR)
            (.ite (.bin .eq (.reg simR) (.const target))
              (.assign cntR (.bin .add (.reg cntR) (.const 1)))
              .skip)))
        x α w r (Function.update regs cntR 0) b regsF
        (1 + P * (simStepBound code t + 28)) ∧
        (regsF cntR = cntAt P ∧ ∀ u, u ≠ cntR → u ≠ idxR → u ≠ simR → regsF u = regs u) := by
    intro b hblo _
    have hpow0 : evalExpr x α w r (Function.update regs cntR 0) (.reg powR) = P := by
      simp [evalExpr, Function.update, hdist.1, P]
    rcases runsTo_loop_inv
      (Inv := fun j rg => rg cntR = cntAt j ∧ ∀ u, u ≠ cntR → u ≠ idxR → u ≠ simR → rg u = regs u)
      (regs₀ := Function.update regs cntR 0)
      (bound := .reg powR) (idxReg := idxR)
      (x := x) (α := α) (w := w) (r := r) (budget := b)
      (stepCost := simStepBound code t + 27)
      ⟨by simp [cntAt], fun u hc _ _ => by simp [Function.update, hc]⟩
      (by
        simp only [Expr.cost, hpow0]
        have heq28 : simStepBound code t + 27 + 1 = simStepBound code t + 28 := by omega
        rw [heq28]
        omega)
      (by
        intro idx b' rgs _ ⟨hcnt, hfr⟩ hb' _
        set rgs0 := Function.update rgs idxR idx
        have hfr0 : ∀ u, u ≠ cntR → u ≠ idxR → u ≠ simR → rgs0 u = regs u := by
          intro u hc hi hs; simp [rgs0, hi, hfr u hc hi hs]
        have hr0 : rgs0 0 = code :=
          hfr0 0 hdist.2.2.2.2.2.2.1 hdist.2.2.2.2.2.2.2.1 hdist.2.2.2.2.2.2.2.2.1
        have hr3 : rgs0 3 = t :=
          hfr0 3 hdist.2.2.2.2.2.2.2.2.2.1 hdist.2.2.2.2.2.2.2.2.2.2.1
            hdist.2.2.2.2.2.2.2.2.2.2.2
        have hcnt0 : rgs0 cntR = cntAt idx := by
          simp [rgs0, hdist.2.2.2.1.symm, hcnt]
        rcases hsrc idx rgs0 (by simp [rgs0]) hfr0 with ⟨hxS, haS, hwS, hrS⟩
        set simVal := encodeTri (runUniv code xVal aVal (wFn idx) (rFn idx) t)
        have hsimCost :
            (Expr.reg 0).cost + xSrc.cost + aSrc.cost + wSrc.cost + rSrc.cost + (Expr.reg 3).cost +
              simStepBound (evalExpr x α w r rgs0 (.reg 0)) (evalExpr x α w r rgs0 (.reg 3)) ≤
            simStepBound code t + 18 := by
          simp only [Expr.cost, evalExpr, hr0, hr3]; omega
        have hsim1 := (runsTo_sim (.reg 0) xSrc aSrc wSrc rSrc (.reg 3) simR x α w r rgs0 b'
          (by omega)).weaken (Nat.le_refl b') hsimCost (by omega)
        have hsim1' : RunsTo (.sim (.reg 0) xSrc aSrc wSrc rSrc (.reg 3) simR)
            x α w r rgs0 b' (Function.update rgs0 simR simVal) (simStepBound code t + 18) := by
          simpa only [evalExpr, hr0, hr3, hxS, haS, hwS, hrS] using hsim1
        have hstepSeq := runsTo_seq_exists (c₂ := 9)
          (P := fun rg => rg cntR = cntAt (idx + 1) ∧
                          ∀ u, u ≠ cntR → u ≠ idxR → u ≠ simR → rg u = regs u)
          hsim1' (by
            intro b₂ hb₂lo _
            set rgs1 := Function.update rgs0 simR simVal
            have hcnt1 : rgs1 cntR = cntAt idx := by
              simp [rgs1, hdist.2.2.2.2.2.1.symm, hcnt0]
            have hfr1 : ∀ u, u ≠ cntR → u ≠ idxR → u ≠ simR → rgs1 u = regs u := by
              intro u hc hi hs; simp [rgs1, hs, hfr0 u hc hi hs]
            have hcntStep : cntAt (idx + 1) = cntAt idx + if simVal = target then 1 else 0 := by
              simp only [cntAt, Finset.range_add_one, Finset.filter_insert]
              have hnm : idx ∉ (Finset.range idx).filter
                  (fun j => encodeTri (runUniv code xVal aVal (wFn j) (rFn j) t) = target) := by simp
              by_cases heq : simVal = target
              · have heq' : encodeTri (runUniv code xVal aVal (wFn idx) (rFn idx) t) = target := heq
                simp only [heq', ↓reduceIte, Finset.card_insert_of_notMem hnm, heq]
              · have heq' : encodeTri (runUniv code xVal aVal (wFn idx) (rFn idx) t) ≠ target := heq
                simp only [heq', ↓reduceIte, Nat.add_zero, heq]
            by_cases heq : simVal = target
            · have hcond : evalExpr x α w r rgs1 (.bin .eq (.reg simR) (.const target)) ≠ 0 := by
                simp [evalExpr, evalBinOp, rgs1, heq]
              have hite := (runsTo_ite_true (sE := .skip) hcond (by simp [Expr.cost]; omega)
                (runsTo_assign cntR (.bin .add (.reg cntR) (.const 1)) x α w r rgs1 (b₂ - 3)
                  (by simp [Expr.cost]; omega))).weaken (cost' := 9)
                    (Nat.le_refl b₂) (by simp [Expr.cost]) (by omega)
              refine ⟨_, hite, ?_, ?_⟩
              · simp [evalExpr, evalBinOp, hcnt1, hcntStep, heq]
              · intro u hc hi hs; simp [Function.update, hc, hfr1 u hc hi hs]
            · have hcond : evalExpr x α w r rgs1 (.bin .eq (.reg simR) (.const target)) = 0 := by
                simp [evalExpr, evalBinOp, rgs1, heq]
              have hite := (runsTo_ite_false (sT := .assign cntR (.bin .add (.reg cntR) (.const 1)))
                hcond (by simp [Expr.cost]; omega) (runsTo_skip x α w r rgs1 (b₂ - 3))).weaken
                  (cost' := 9) (Nat.le_refl b₂) (by simp [Expr.cost]) (by omega)
              refine ⟨_, hite, ?_, hfr1⟩
              simp [hcnt1, hcntStep, heq]) (by omega)
        simpa [Nat.add_assoc] using hstepSeq) with ⟨regsF, hloopRuns, hinvF⟩
    exact ⟨regsF, by simpa [Expr.cost, hpow0] using hloopRuns, by simpa [hpow0] using hinvF⟩
  rcases runsTo_seq_exists h1 h2 (by omega) with ⟨regsF, hruns, hres⟩
  exact ⟨regsF, hruns.weaken (Nat.le_refl budget) (by omega) (by omega), hres⟩

/-- Uniform per-input step cost envelope dominating all five semantic classes (up to `MATIME`'s
nested `2^t × 2^t` loop). -/
def perInputCost (code t : Nat) : Nat :=
  2 * 2 ^ t * (2 ^ t * (simStepBound code t + 28) + 32) + 80

/-- Arithmetic lemma showing the full outer brute-force harness with per-input cost `perInputCost`
fits inside `bruteBudget code m t`. -/
theorem outer_harness_le_bruteBudget (code m t : Nat) :
    (5 * m + 2) + (5 * t + 2) + 1 +
      (1 + 2 ^ m * (perInputCost code t + 20 + 1)) +
      perInputCost code t + 20 ≤ bruteBudget code m t := by
  have hm : m ≤ 2 ^ m := nat_le_two_pow m
  have ht : t ≤ 2 ^ t := nat_le_two_pow t
  have hpow2 : 2 ^ t * 2 ^ t = 2 ^ (2 * t) := by rw [← Nat.pow_add, Nat.two_mul]
  have hpow3 : 2 ^ m * (2 ^ t * 2 ^ t) = 2 ^ (m + 2 * t) := by rw [hpow2, ← Nat.pow_add]
  have hpow_mt : 2 ^ m * 2 ^ t ≤ 2 ^ (m + 2 * t) := by
    rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
  have hpow_tt : 2 ^ t * 2 ^ t ≤ 2 ^ (m + 2 * t) := by
    rw [hpow2]; exact Nat.pow_le_pow_right (by omega) (by omega)
  have hpow_m : 2 ^ m ≤ 2 ^ (m + 2 * t) := Nat.pow_le_pow_right (by omega) (by omega)
  have hpow_t : 2 ^ t ≤ 2 ^ (m + 2 * t) := Nat.pow_le_pow_right (by omega) (by omega)
  set S := simStepBound code t
  set P := 2 ^ (m + 2 * t)
  have hpi : perInputCost code t ≤ P * (2 * S + 120) + 80 := by
    unfold perInputCost
    calc 2 * 2 ^ t * (2 ^ t * (S + 28) + 32) + 80
        = (2 ^ t * 2 ^ t) * (2 * S + 56) + 64 * 2 ^ t + 80 := by ring
      _ ≤ P * (2 * S + 56) + 64 * P + 80 := by
          have h1 := Nat.mul_le_mul_right (2 * S + 56) hpow_tt
          have h2 := Nat.mul_le_mul_left 64 hpow_t
          omega
      _ = P * (2 * S + 120) + 80 := by ring
  have houter : 2 ^ m * (perInputCost code t + 21) ≤ P * (2 * S + 221) := by
    unfold perInputCost
    calc 2 ^ m * (2 * 2 ^ t * (2 ^ t * (S + 28) + 32) + 80 + 21)
        = (2 ^ m * (2 ^ t * 2 ^ t)) * (2 * S + 56) + 64 * (2 ^ m * 2 ^ t) + 101 * 2 ^ m := by ring
      _ ≤ P * (2 * S + 56) + 64 * P + 101 * P := by
          rw [hpow3]
          have h1 := Nat.mul_le_mul_left 64 hpow_mt
          have h2 := Nat.mul_le_mul_left 101 hpow_m
          omega
      _ = P * (2 * S + 221) := by ring
  have hmt : 5 * m + 5 * t ≤ 10 * P := by omega
  have hcomb : P * (2 * S + 221) + P * (2 * S + 120) + 10 * P ≤ 351 * P * (S + 1) := by
    have : 4 * S + 351 ≤ 351 * (S + 1) := by omega
    calc P * (2 * S + 221) + P * (2 * S + 120) + 10 * P
        = P * (4 * S + 351) := by ring
      _ ≤ P * (351 * (S + 1)) := Nat.mul_le_mul_left P this
      _ = 351 * P * (S + 1) := by ring
  unfold bruteBudget
  have h1024 : 351 * P * (S + 1) ≤ 1024 * P * (S + 1) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  have h21 : perInputCost code t + 20 + 1 = perInputCost code t + 21 := by omega
  change (5 * m + 2) + (5 * t + 2) + 1 +
      (1 + 2 ^ m * (perInputCost code t + 20 + 1)) +
      perInputCost code t + 20 ≤ 1024 * P * (S + 1) + 1024
  rw [h21]
  omega

/-- Generic outer brute-force statement parameterized by a per-input evaluator `perInput xSrc`
that writes the local promise bit to `reg 16` and the local semantic bit to `reg 17`. -/
def outerBruteStmt (perInput : TapeSpec → Stmt) : Stmt :=
  .seq (pow2Stmt 1 5 7)
    (.seq (pow2Stmt 3 6 7)
      (.seq (.assign 8 (.const 1))
        (.seq
          (.loop (.reg 5) 9
            (.seq (perInput (.bitsNat (.reg 1) (.reg 9)))
              (.ite (.reg 16) .skip (.assign 8 (.const 0)))))
          (.seq (perInput (.sliceX (.const 0) (.reg 1)))
            (.ite (.reg 8)
              (.ite (.reg 17) (.assign bruteOutReg (.const 1)) (.assign bruteOutReg (.const 2)))
              (.assign bruteOutReg (.const 1)))))))

/-- Unified soundness and step-bound theorem for `outerBruteStmt` across all five semantic classes. -/
theorem outerBruteStmt_spec (perInput : TapeSpec → Stmt)
    (LocalProm LocalVal : AdvProg → Word → Word → Nat → Prop)
    [∀ M y a t, Decidable (LocalVal M y a t)]
    (hper : ∀ (xSrc : TapeSpec) (xVal : Word) (code m k t : Nat)
      (x α w r : Word) (rgs : Nat → Nat) (b : Nat),
      rgs 0 = code → rgs 1 = m → rgs 2 = k → rgs 3 = t → rgs 6 = 2 ^ t →
      (xSrc = .bitsNat (.reg 1) (.reg 9) ∧ xVal = bitsOf m (rgs 9) ∨
       xSrc = .sliceX (.const 0) (.reg 1) ∧ xVal = x.take m) →
      perInputCost code t ≤ b →
      ∃ rgs', RunsTo (perInput xSrc) x α w r rgs b rgs' (perInputCost code t) ∧
        (rgs' 16 ≠ 0 ↔ LocalProm (decodeProg code) xVal (x.take k) t) ∧
        (rgs' 17 ≠ 0 ↔ LocalVal (decodeProg code) xVal (x.take k) t) ∧
        rgs' 0 = code ∧ rgs' 1 = m ∧ rgs' 2 = k ∧ rgs' 3 = t ∧ rgs' 6 = 2 ^ t ∧ rgs' 8 = rgs 8)
    (code m k t : Nat) (x α w r : Word) (regs : Nat → Nat) (budget : Nat)
    (hr0 : regs 0 = code) (hr1 : regs 1 = m) (hr2 : regs 2 = k) (hr3 : regs 3 = t)
    (hbudget : bruteBudget code m t ≤ budget) :
    ∃ regs' : Nat → Nat,
      RunsTo (outerBruteStmt perInput) x α w r regs budget regs' (bruteBudget code m t) ∧
      decodeTri (regs' bruteOutReg) =
        some (if (∀ y : Word, y.length = m → LocalProm (decodeProg code) y (x.take k) t)
              then !(decide (LocalVal (decodeProg code) (x.take m) (x.take k) t))
              else false) := by
  have hbb := outer_harness_le_bruteBudget code m t
  set a0 := x.take k
  set w0 := x.take m
  set M := decodeProg code
  rcases pow2Stmt_spec 1 5 7 (by decide) (by decide) (by decide)
    x α w r regs budget (by rw [hr1]; omega) with ⟨regs1, hpowM, hr1_5, hfr1⟩
  have h1_0 : regs1 0 = code := by rw [hfr1 0 (by decide) (by decide), hr0]
  have h1_1 : regs1 1 = m := by rw [hfr1 1 (by decide) (by decide), hr1]
  have h1_2 : regs1 2 = k := by rw [hfr1 2 (by decide) (by decide), hr2]
  have h1_3 : regs1 3 = t := by rw [hfr1 3 (by decide) (by decide), hr3]
  have h1_5 : regs1 5 = 2 ^ m := by simpa [hr1] using hr1_5
  rcases hpowM with ⟨_, rem1, hle1, hex1, hrem1⟩
  have hrem1' : budget - (5 * m + 2) ≤ rem1 := by simpa [hr1] using hrem1
  rcases pow2Stmt_spec 3 6 7 (by decide) (by decide) (by decide)
    x α w r regs1 rem1 (by rw [h1_3]; omega) with ⟨regs2, hpowT, hr2_6, hfr2⟩
  have h2_0 : regs2 0 = code := by rw [hfr2 0 (by decide) (by decide), h1_0]
  have h2_1 : regs2 1 = m := by rw [hfr2 1 (by decide) (by decide), h1_1]
  have h2_2 : regs2 2 = k := by rw [hfr2 2 (by decide) (by decide), h1_2]
  have h2_3 : regs2 3 = t := by rw [hfr2 3 (by decide) (by decide), h1_3]
  have h2_5 : regs2 5 = 2 ^ m := by rw [hfr2 5 (by decide) (by decide), h1_5]
  have h2_6 : regs2 6 = 2 ^ t := by simpa [h1_3] using hr2_6
  rcases hpowT with ⟨_, rem2, hle2, hex2, hrem2⟩
  have hrem2' : rem1 - (5 * t + 2) ≤ rem2 := by simpa [h1_3] using hrem2
  rcases runsTo_assign_const 8 1 x α w r regs2 rem2 (by omega) with ⟨_, rem3, hle3, hex3, hrem3⟩
  let Inv : Nat → (Nat → Nat) → Prop := fun j rg =>
    rg 0 = code ∧ rg 1 = m ∧ rg 2 = k ∧ rg 3 = t ∧ rg 6 = 2 ^ t ∧
    (rg 8 ≠ 0 ↔ ∀ idx < j, LocalProm M (bitsOf m idx) a0 t)
  have h5ev : evalExpr x α w r (Function.update regs2 8 1) (.reg 5) = 2 ^ m := by
    simp [evalExpr, Function.update, h2_5]
  rcases runsTo_loop_inv (Inv := Inv) (regs₀ := Function.update regs2 8 1)
    (bound := .reg 5) (idxReg := 9)
    (body := .seq (perInput (.bitsNat (.reg 1) (.reg 9)))
      (.ite (.reg 16) .skip (.assign 8 (.const 0))))
    (x := x) (α := α) (w := w) (r := r) (budget := rem3)
    (stepCost := perInputCost code t + 20)
    ⟨by simp [h2_0], by simp [h2_1], by simp [h2_2], by simp [h2_3], by simp [h2_6], by simp⟩
    (by simp only [Expr.cost, h5ev]; omega)
    (by
      intro idx b' rgs _ ⟨h0, h1, h2, h3, h6, h8⟩ hb' _
      set rgsI := Function.update rgs 9 idx
      rcases hper (.bitsNat (.reg 1) (.reg 9)) (bitsOf m idx) code m k t x α w r rgsI b'
        (by simp [rgsI, h0]) (by simp [rgsI, h1]) (by simp [rgsI, h2]) (by simp [rgsI, h3])
        (by simp [rgsI, h6]) (Or.inl ⟨rfl, by simp [rgsI]⟩) (by omega) with
        ⟨rgsP, hPruns, hP16, _, hp0, hp1, hp2, hp3, hp6, hp8⟩
      have hp8' : rgsP 8 ≠ 0 ↔ ∀ j < idx, LocalProm M (bitsOf m j) a0 t := by
        rw [hp8]; simpa [rgsI] using h8
      refine runsTo_seq_exists (s₂ := .ite (.reg 16) .skip (.assign 8 (.const 0)))
        (c₂ := 20) hPruns ?_ (by omega)
      intro b'' hb''lo _
      by_cases hloc : LocalProm M (bitsOf m idx) a0 t
      · have hcond : evalExpr x α w r rgsP (.reg 16) ≠ 0 := hP16.mpr hloc
        have hite := (runsTo_ite_true (sE := .assign 8 (.const 0)) hcond
          (by simp [Expr.cost]; omega) (runsTo_skip x α w r rgsP (b'' - 1))).weaken
          (cost' := 20) (Nat.le_refl b'') (by simp [Expr.cost]) (by omega)
        refine ⟨rgsP, hite, hp0, hp1, hp2, hp3, hp6, ?_⟩
        rw [hp8']
        exact ⟨fun hall j hj => by by_cases he : j = idx; subst he; exact hloc; exact hall j (by omega),
               fun hall j hj => hall j (by omega)⟩
      · have hcond : evalExpr x α w r rgsP (.reg 16) = 0 := by
          by_contra hne; exact hloc (hP16.mp hne)
        have hite := (runsTo_ite_false (sT := .skip) hcond (by simp [Expr.cost]; omega)
          (runsTo_assign_const 8 0 x α w r rgsP (b'' - 1) (by omega))).weaken
          (cost' := 20) (Nat.le_refl b'') (by simp [Expr.cost]) (by omega)
        refine ⟨_, hite, by simp [hp0], by simp [hp1], by simp [hp2], by simp [hp3],
          by simp [hp6], ?_⟩
        simp only [Function.update_self, ne_eq, not_true_eq_false, false_iff]
        intro hall; exact hloc (hall idx (by omega))) with
    ⟨regsL, hloopRuns, hl0, hl1, hl2, hl3, hl6, hl8⟩
  have hl8' : regsL 8 ≠ 0 ↔ ∀ y : Word, y.length = m → LocalProm M y a0 t := by
    rw [forall_word_length_iff_range_bitsOf m (fun y => LocalProm M y a0 t)]
    simpa [h5ev] using hl8
  rcases hloopRuns with ⟨_, rem4, hle4, hex4, hrem4⟩
  have hrem4' : rem3 - (1 + 2 ^ m * (perInputCost code t + 20 + 1)) ≤ rem4 := by
    simpa [Expr.cost, h5ev] using hrem4
  rcases hper (.sliceX (.const 0) (.reg 1)) w0 code m k t x α w r regsL rem4
    hl0 hl1 hl2 hl3 hl6 (Or.inr ⟨rfl, rfl⟩) (by omega) with
    ⟨regsV, ⟨_, rem5, hle5, hex5, hrem5⟩, _, hV17, _, _, _, _, _, hv8⟩
  have hprom8 : regsV 8 ≠ 0 ↔ ∀ y : Word, y.length = m → LocalProm M y a0 t := by
    rw [hv8]; exact hl8'
  have hrem5_ge : 20 ≤ rem5 := by omega
  have hfin : ∃ (regsF : Nat → Nat) (rem6 : Nat) (hle6 : rem6 ≤ rem5),
      execStmt rem5
        (.ite (.reg 8)
          (.ite (.reg 17) (.assign bruteOutReg (.const 1)) (.assign bruteOutReg (.const 2)))
          (.assign bruteOutReg (.const 1)))
        x α w r regsV = some (regsF, ⟨rem6, hle6⟩) ∧
      rem5 - 20 ≤ rem6 ∧
      decodeTri (regsF bruteOutReg) =
        some (if (∀ y : Word, y.length = m → LocalProm M y a0 t)
              then !(decide (LocalVal M w0 a0 t))
              else false) := by
    have h20 : 20 ≤ rem5 := hrem5_ge
    clear hbb hbudget hle1 hle2 hle3 hle4 hle5 hrem1 hrem1' hrem2 hrem2' hrem3 hrem4 hrem4' hrem5
      hex1 hex2 hex3 hex4 hex5
    by_cases hprom : ∀ y : Word, y.length = m → LocalProm M y a0 t
    · have hc8 : evalExpr x α w r regsV (.reg 8) ≠ 0 := hprom8.mpr hprom
      by_cases hval : LocalVal M w0 a0 t
      · have hc17 : evalExpr x α w r regsV (.reg 17) ≠ 0 := hV17.mpr hval
        have hin := runsTo_ite_true (sE := .assign bruteOutReg (.const 2)) (c := 1) hc17
          (by simp [Expr.cost]; omega)
          (runsTo_assign_const bruteOutReg 1 x α w r regsV (rem5 - 1 - 1) (by omega))
        have hout := (runsTo_ite_true (sE := .assign bruteOutReg (.const 1)) (c := 2) hc8
          (by simp [Expr.cost]; omega) (by simpa [Expr.cost] using hin)).weaken
          (cost' := 20) (Nat.le_refl rem5) (by simp [Expr.cost]) (by omega)
        rcases hout with ⟨_, rem6, hle6, hex6, hrem6⟩
        refine ⟨_, rem6, hle6, hex6, hrem6, ?_⟩
        rw [ite_eq_left_iff.mpr (fun hn => absurd hprom hn)]; simp [hval, decodeTri]
      · have hc17 : evalExpr x α w r regsV (.reg 17) = 0 := by
          by_contra hne; exact hval (hV17.mp hne)
        have hin := runsTo_ite_false (sT := .assign bruteOutReg (.const 1)) (c := 1) hc17
          (by simp [Expr.cost]; omega)
          (runsTo_assign_const bruteOutReg 2 x α w r regsV (rem5 - 1 - 1) (by omega))
        have hout := (runsTo_ite_true (sE := .assign bruteOutReg (.const 1)) (c := 2) hc8
          (by simp [Expr.cost]; omega) (by simpa [Expr.cost] using hin)).weaken
          (cost' := 20) (Nat.le_refl rem5) (by simp [Expr.cost]) (by omega)
        rcases hout with ⟨_, rem6, hle6, hex6, hrem6⟩
        refine ⟨_, rem6, hle6, hex6, hrem6, ?_⟩
        rw [ite_eq_left_iff.mpr (fun hn => absurd hprom hn)]; simp [hval, decodeTri]
    · have hc8 : evalExpr x α w r regsV (.reg 8) = 0 := by
        by_contra hne; exact hprom (hprom8.mp hne)
      have hout := (runsTo_ite_false
        (sT := .ite (.reg 17) (.assign bruteOutReg (.const 1)) (.assign bruteOutReg (.const 2)))
        hc8 (by simp [Expr.cost]; omega)
        (runsTo_assign_const bruteOutReg 1 x α w r regsV (rem5 - 1) (by omega))).weaken
        (cost' := 20) (Nat.le_refl rem5) (by simp [Expr.cost]) (by omega)
      rcases hout with ⟨_, rem6, hle6, hex6, hrem6⟩
      exact ⟨_, rem6, hle6, hex6, hrem6, by simp [hprom, decodeTri]⟩
  rcases hfin with ⟨regsF, rem6, hle6, hex6, hrem6, hdecF⟩
  refine ⟨regsF, ⟨hbudget, rem6, by omega, ?_, by omega⟩, hdecF⟩
  unfold outerBruteStmt
  rw [execStmt, hex1]; dsimp only
  rw [execStmt, hex2]; dsimp only
  rw [execStmt, hex3]; dsimp only
  rw [execStmt, hex4]; dsimp only
  rw [execStmt, hex5]; dsimp only
  rw [hex6]

end BruteForceHarness

/-! ## Section 6: Concrete Pure-`Nat` Instantiations of All Five Semantic Classes -/

section ConcreteClasses

/-- Acceptance count over `Fin t → Bool` coins (`evalProg = some true`, zero witness tape `bitsOf t 0`). -/
def accCountR (M : AdvProg) (x α : Word) (t : Nat) : Nat :=
  (Finset.univ.filter (fun r : Fin t → Bool =>
    evalProg M x α (bitsOf t 0) (vecToWord r) t = some true)).card

/-- Rejection count over `Fin t → Bool` coins (`evalProg = some false`, zero witness tape `bitsOf t 0`). -/
def rejCountR (M : AdvProg) (x α : Word) (t : Nat) : Nat :=
  (Finset.univ.filter (fun r : Fin t → Bool =>
    evalProg M x α (bitsOf t 0) (vecToWord r) t = some false)).card

/-- Acceptance count over `Fin t → Bool` Arthur coins for a fixed Merlin witness `w`. -/
def accCountMA (M : AdvProg) (x α : Word) {t : Nat} (w : Fin t → Bool) : Nat :=
  (Finset.univ.filter (fun r : Fin t → Bool =>
    evalProg M x α (vecToWord w) (vecToWord r) t = some true)).card

/-- YES-witness count over `Fin t → Bool` witnesses (`evalProg = some true`, zero coin tape `bitsOf t 0`). -/
def yesCountNP (M : AdvProg) (x α : Word) (t : Nat) : Nat :=
  (Finset.univ.filter (fun w : Fin t → Bool =>
    evalProg M x α (vecToWord w) (bitsOf t 0) t = some true)).card

/-- NO-witness count over `Fin t → Bool` witnesses (`evalProg = some false`, zero coin tape `bitsOf t 0`). -/
def noCountNP (M : AdvProg) (x α : Word) (t : Nat) : Nat :=
  (Finset.univ.filter (fun w : Fin t → Bool =>
    evalProg M x α (vecToWord w) (bitsOf t 0) t = some false)).card

/-- Generic bridge converting a range count of `encodeTri (runUniv ...) = target` over `2 ^ t`
into a `Finset.univ.filter` count over `Fin t → Bool`. -/
theorem range_count_eq_vec_card (_code t target : Nat) (o : Option Bool) (ho : encodeTri o = target)
    (hinj : ∀ o', encodeTri o' = target → o' = o)
    (P : Word → Option Bool) :
    ((Finset.range (2 ^ t)).filter (fun idx => encodeTri (P (bitsOf t idx)) = target)).card =
      (Finset.univ.filter (fun v : Fin t → Bool => P (vecToWord v) = o)).card := by
  rw [← card_range_bitsOf_eq_card_vec t (fun w => P w = o)]
  congr 1
  ext idx
  simp only [Finset.mem_filter, Finset.mem_range]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, hinj _ h2⟩, fun ⟨h1, h2⟩ => ⟨h1, by rw [h2, ho]⟩⟩

/-- `encodeTri o = 2 ↔ o = some true`. -/
theorem encodeTri_eq_two_iff (o : Option Bool) : encodeTri o = 2 ↔ o = some true := by
  cases o with
  | none => simp [encodeTri]
  | some b => cases b <;> simp [encodeTri]

/-- `encodeTri o = 1 ↔ o = some false`. -/
theorem encodeTri_eq_one_iff (o : Option Bool) : encodeTri o = 1 ↔ o = some false := by
  cases o with
  | none => simp [encodeTri]
  | some b => cases b <;> simp [encodeTri]

/-- Deterministic-evaluation count lemma for `accCountR`. -/
theorem accCountR_det {M : AdvProg} {n : Nat} {α : Word} {t : Nat} {f : Word → Bool}
    (hdet : ∀ x, x.length = n → ∀ (w r : Fin t → Bool),
      evalProg M x α (vecToWord w) (vecToWord r) t = some (f x))
    {x : Word} (hx : x.length = n) :
    accCountR M x α t = if f x then 2 ^ t else 0 := by
  unfold accCountR
  have h0 : ∀ r : Fin t → Bool, evalProg M x α (bitsOf t 0) (vecToWord r) t = some (f x) := by
    intro r; rw [← vecToWord_const_false t]; exact hdet x hx (fun _ => false) r
  cases hf : f x with
  | false =>
      have : Finset.univ.filter (fun r : Fin t → Bool =>
          evalProg M x α (bitsOf t 0) (vecToWord r) t = some true) = ∅ := by
        ext r; simp [h0 r, hf]
      simp [this]
  | true =>
      have : Finset.univ.filter (fun r : Fin t → Bool =>
          evalProg M x α (bitsOf t 0) (vecToWord r) t = some true) = Finset.univ := by
        ext r; simp [h0 r, hf]
      rw [this, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; rfl

/-- Deterministic-evaluation count lemma for `rejCountR`. -/
theorem rejCountR_det {M : AdvProg} {n : Nat} {α : Word} {t : Nat} {f : Word → Bool}
    (hdet : ∀ x, x.length = n → ∀ (w r : Fin t → Bool),
      evalProg M x α (vecToWord w) (vecToWord r) t = some (f x))
    {x : Word} (hx : x.length = n) :
    rejCountR M x α t = if f x then 0 else 2 ^ t := by
  unfold rejCountR
  have h0 : ∀ r : Fin t → Bool, evalProg M x α (bitsOf t 0) (vecToWord r) t = some (f x) := by
    intro r; rw [← vecToWord_const_false t]; exact hdet x hx (fun _ => false) r
  cases hf : f x with
  | false =>
      have : Finset.univ.filter (fun r : Fin t → Bool =>
          evalProg M x α (bitsOf t 0) (vecToWord r) t = some false) = Finset.univ := by
        ext r; simp [h0 r, hf]
      rw [this, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; rfl
  | true =>
      have : Finset.univ.filter (fun r : Fin t → Bool =>
          evalProg M x α (bitsOf t 0) (vecToWord r) t = some false) = ∅ := by
        ext r; simp [h0 r, hf]
      simp [this]

/-- Simulation prefix-lift scaling lemma for `accCountR`. -/
theorem accCountR_sim_lift {D M : AdvProg} {n : Nat} {φ : Word → Word} {αm αD : Word}
    {t T : Nat} (ht : t ≤ T)
    (hsim : ∀ x, x.length = n → ∀ (w r : Fin T → Bool),
      evalProg D x αD (vecToWord w) (vecToWord r) T =
        evalProg M (φ x) αm (vecToWord (prefixVec ht w)) (vecToWord (prefixVec ht r)) t)
    {x : Word} (hx : x.length = n) :
    accCountR D x αD T = 2 ^ (T - t) * accCountR M (φ x) αm t := by
  unfold accCountR
  have hfilt :
      Finset.univ.filter (fun r : Fin T → Bool => evalProg D x αD (bitsOf T 0) (vecToWord r) T = some true) =
      Finset.univ.filter (fun r : Fin T → Bool =>
        evalProg M (φ x) αm (bitsOf t 0) (vecToWord (prefixVec ht r)) t = some true) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← vecToWord_const_false T, hsim x hx (fun _ => false) r, prefixVec_const_false,
        vecToWord_const_false t]
  rw [hfilt]
  exact card_prefix_lift ht
    (fun r : Fin t → Bool => evalProg M (φ x) αm (bitsOf t 0) (vecToWord r) t = some true)

/-- Simulation prefix-lift scaling lemma for `rejCountR`. -/
theorem rejCountR_sim_lift {D M : AdvProg} {n : Nat} {φ : Word → Word} {αm αD : Word}
    {t T : Nat} (ht : t ≤ T)
    (hsim : ∀ x, x.length = n → ∀ (w r : Fin T → Bool),
      evalProg D x αD (vecToWord w) (vecToWord r) T =
        evalProg M (φ x) αm (vecToWord (prefixVec ht w)) (vecToWord (prefixVec ht r)) t)
    {x : Word} (hx : x.length = n) :
    rejCountR D x αD T = 2 ^ (T - t) * rejCountR M (φ x) αm t := by
  unfold rejCountR
  have hfilt :
      Finset.univ.filter (fun r : Fin T → Bool => evalProg D x αD (bitsOf T 0) (vecToWord r) T = some false) =
      Finset.univ.filter (fun r : Fin T → Bool =>
        evalProg M (φ x) αm (bitsOf t 0) (vecToWord (prefixVec ht r)) t = some false) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← vecToWord_const_false T, hsim x hx (fun _ => false) r, prefixVec_const_false,
        vecToWord_const_false t]
  rw [hfilt]
  exact card_prefix_lift ht
    (fun r : Fin t → Bool => evalProg M (φ x) αm (bitsOf t 0) (vecToWord r) t = some false)

/-- Helper scaling inequality: `p * 2 ^ t ≤ q * c ↔ p * 2 ^ T ≤ q * (2 ^ (T - t) * c)` when `t ≤ T`. -/
theorem pow2_scale_le_iff {t T p q c : Nat} (ht : t ≤ T) :
    p * 2 ^ T ≤ q * (2 ^ (T - t) * c) ↔ p * 2 ^ t ≤ q * c := by
  have hpow : 2 ^ T = 2 ^ (T - t) * 2 ^ t := by rw [← Nat.pow_add, Nat.sub_add_cancel ht]
  have hpos : 0 < 2 ^ (T - t) := Nat.two_pow_pos _
  rw [hpow, show p * (2 ^ (T - t) * 2 ^ t) = 2 ^ (T - t) * (p * 2 ^ t) by ring,
      show q * (2 ^ (T - t) * c) = 2 ^ (T - t) * (q * c) by ring]
  exact Nat.mul_le_mul_left_iff hpos

/-- Helper scaling inequality: `q * (2 ^ (T - t) * c) ≤ p * 2 ^ T ↔ q * c ≤ p * 2 ^ t` when `t ≤ T`. -/
theorem pow2_scale_ge_iff {t T p q c : Nat} (ht : t ≤ T) :
    q * (2 ^ (T - t) * c) ≤ p * 2 ^ T ↔ q * c ≤ p * 2 ^ t := by
  have hpow : 2 ^ T = 2 ^ (T - t) * 2 ^ t := by rw [← Nat.pow_add, Nat.sub_add_cancel ht]
  have hpos : 0 < 2 ^ (T - t) := Nat.two_pow_pos _
  rw [hpow, show p * (2 ^ (T - t) * 2 ^ t) = 2 ^ (T - t) * (p * 2 ^ t) by ring,
      show q * (2 ^ (T - t) * c) = 2 ^ (T - t) * (q * c) by ring]
  exact Nat.mul_le_mul_left_iff hpos

/-- Generic per-input statement for single-coin-count classes (`RTIME` and `BPTIME`). -/
def singleCoinPerInput (checkExpr valExpr : Expr) (xSrc : TapeSpec) : Stmt :=
  .seq
    (countLoop xSrc (.sliceX (.const 0) (.reg 2)) (.bitsNat (.reg 3) (.const 0))
      (.bitsNat (.reg 3) (.reg 11)) 6 11 12 10 2)
    (.seq (.assign 16 checkExpr) (.assign 17 valExpr))

/-- Soundness and step bound for `singleCoinPerInput` inside `perInputCost`. -/
theorem singleCoinPerInput_spec (checkExpr valExpr : Expr)
    (Pchk Pval : Nat → Nat → Prop)
    (hchkCost : checkExpr.cost ≤ 25) (hvalCost : valExpr.cost ≤ 25)
    (hchk : ∀ x α w r rgs, (evalExpr x α w r rgs checkExpr ≠ 0) ↔ Pchk (rgs 10) (rgs 6))
    (hval : ∀ x α w r rgs, (evalExpr x α w r rgs valExpr ≠ 0) ↔ Pval (rgs 10) (rgs 6))
    (xSrc : TapeSpec) (xVal : Word) (code m k t : Nat) (x α w r : Word) (rgs : Nat → Nat) (b : Nat)
    (h0 : rgs 0 = code) (h1 : rgs 1 = m) (h2 : rgs 2 = k) (h3 : rgs 3 = t) (h6 : rgs 6 = 2 ^ t)
    (hx : xSrc = .bitsNat (.reg 1) (.reg 9) ∧ xVal = bitsOf m (rgs 9) ∨
          xSrc = .sliceX (.const 0) (.reg 1) ∧ xVal = x.take m)
    (hb : perInputCost code t ≤ b) :
    ∃ rgs', RunsTo (singleCoinPerInput checkExpr valExpr xSrc) x α w r rgs b rgs'
      (perInputCost code t) ∧
      (rgs' 16 ≠ 0 ↔ Pchk (accCountR (decodeProg code) xVal (x.take k) t) (2 ^ t)) ∧
      (rgs' 17 ≠ 0 ↔ Pval (accCountR (decodeProg code) xVal (x.take k) t) (2 ^ t)) ∧
      rgs' 0 = code ∧ rgs' 1 = m ∧ rgs' 2 = k ∧ rgs' 3 = t ∧ rgs' 6 = 2 ^ t ∧ rgs' 8 = rgs 8 := by
  have h1le : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 (by omega)
  have hlePI : 2 ^ t * (simStepBound code t + 28) + 2 + (checkExpr.cost + valExpr.cost) ≤
      perInputCost code t := by
    unfold perInputCost
    have hmul : 2 ^ t * (simStepBound code t + 28) ≤ 2 ^ t * (2 ^ t * (simStepBound code t + 28)) :=
      Nat.le_mul_of_pos_left _ (by omega)
    have hmul2 : 2 ^ t * (2 ^ t * (simStepBound code t + 28)) ≤
        2 * 2 ^ t * (2 ^ t * (simStepBound code t + 28) + 32) := by
      have h1 : 2 ^ t * (2 ^ t * (simStepBound code t + 28)) ≤
          2 ^ t * (2 ^ t * (simStepBound code t + 28) + 32) := Nat.mul_le_mul_left _ (by omega)
      have h2 : 2 ^ t * (2 ^ t * (simStepBound code t + 28) + 32) ≤
          2 * 2 ^ t * (2 ^ t * (simStepBound code t + 28) + 32) := by
        rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega)
      omega
    omega
  have hcostSrc : xSrc.cost + (TapeSpec.sliceX (.const 0) (.reg 2)).cost +
      (TapeSpec.bitsNat (.reg 3) (.const 0)).cost + (TapeSpec.bitsNat (.reg 3) (.reg 11)).cost ≤ 16 := by
    rcases hx with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [TapeSpec.cost, Expr.cost]
  rcases countLoop_spec xSrc (.sliceX (.const 0) (.reg 2)) (.bitsNat (.reg 3) (.const 0))
    (.bitsNat (.reg 3) (.reg 11)) 6 11 12 10 2 (by decide) x α w r rgs b
    xVal (x.take k) (fun _ => bitsOf t 0) (fun idx => bitsOf t idx)
    (by
      intro idx rg hidx hfr
      refine ⟨?_, ?_, ?_, ?_⟩
      · rcases hx with ⟨rfl, hxVal⟩ | ⟨rfl, hxVal⟩
        · simp [evalTape, evalExpr, hfr 1 (by decide) (by decide) (by decide),
                hfr 9 (by decide) (by decide) (by decide), h1, hxVal]
        · simp [evalTape, evalExpr, hfr 1 (by decide) (by decide) (by decide), h1, hxVal]
      · simp [evalTape, evalExpr, hfr 2 (by decide) (by decide) (by decide), h2]
      · simp [evalTape, evalExpr, hfr 3 (by decide) (by decide) (by decide), h3]
      · simp [evalTape, evalExpr, hfr 3 (by decide) (by decide) (by decide), h3, hidx])
    hcostSrc (by simp only [h6, h0, h3]; omega) with ⟨rgs1, hcntRuns, hcntVal, hfr1⟩
  have h10 : rgs1 10 = accCountR (decodeProg code) xVal (x.take k) t := by
    rw [hcntVal, h6, h0, h3]
    exact range_count_eq_vec_card code t 2 (some true) rfl (fun o h => (encodeTri_eq_two_iff o).mp h)
      (fun rw => runUniv code xVal (x.take k) (bitsOf t 0) rw t)
  have h1_0 : rgs1 0 = code := by rw [hfr1 0 (by decide) (by decide) (by decide), h0]
  have h1_1 : rgs1 1 = m := by rw [hfr1 1 (by decide) (by decide) (by decide), h1]
  have h1_2 : rgs1 2 = k := by rw [hfr1 2 (by decide) (by decide) (by decide), h2]
  have h1_3 : rgs1 3 = t := by rw [hfr1 3 (by decide) (by decide) (by decide), h3]
  have h1_6 : rgs1 6 = 2 ^ t := by rw [hfr1 6 (by decide) (by decide) (by decide), h6]
  have h1_8 : rgs1 8 = rgs 8 := hfr1 8 (by decide) (by decide) (by decide)
  rcases hcntRuns with ⟨_, rem1, hle1, hex1, hrem1⟩
  have hrem1' : b - (2 ^ t * (simStepBound code t + 28) + 2) ≤ rem1 := by
    simpa [h6, h0, h3] using hrem1
  rcases runsTo_assign 16 checkExpr x α w r rgs1 rem1 (by omega) with
    ⟨_, rem2, hle2, hex2, hrem2⟩
  set rgs2 := Function.update rgs1 16 (evalExpr x α w r rgs1 checkExpr)
  rcases runsTo_assign 17 valExpr x α w r rgs2 rem2 (by omega) with
    ⟨_, rem3, hle3, hex3, hrem3⟩
  refine ⟨Function.update rgs2 17 (evalExpr x α w r rgs2 valExpr),
    ⟨hb, rem3, by omega, ?_, by omega⟩, ?_, ?_,
    by simp [rgs2, h1_0], by simp [rgs2, h1_1], by simp [rgs2, h1_2],
    by simp [rgs2, h1_3], by simp [rgs2, h1_6], by simp [rgs2, h1_8]⟩
  · unfold singleCoinPerInput
    rw [execStmt, hex1]; dsimp only
    rw [execStmt, hex2]; dsimp only
    rw [hex3]
  · simp [rgs2, hchk, h10, h1_6]
  · simp [hval, rgs2, h10, h1_6]

/-! ### Instantiation 1: `RTIME` (One-Sided Error `RP`) -/

/-- `RTIME` (`RP`) promise predicate: on every length-`n` input `x`, either `accCountR = 0` or
`2 * accCountR ≥ 2 ^ t`. -/
def rtimePromise (M : AdvProg) (n : Nat) (α : Word) (t : Nat) : Prop :=
  ∀ x : Word, x.length = n → accCountR M x α t = 0 ∨ 2 ^ t ≤ 2 * accCountR M x α t

/-- `RTIME` semantic value: `true` iff `2 * accCountR ≥ 2 ^ t`. -/
def rtimeVal (M : AdvProg) (x α : Word) (t : Nat) : Bool :=
  decide (2 ^ t ≤ 2 * accCountR M x α t)

/-- Concrete `SemanticSpec` instantiation for `RTIME` (`RP`). -/
def rtimeSpec : SemanticSpec where
  PromiseAt := rtimePromise
  semanticVal := rtimeVal
  det_closure := by
    intro M n α t f hdet
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · rw [accCountR_det hdet hx]; cases f x
      · exact Or.inl rfl
      · exact Or.inr (by simp)
    · unfold rtimeVal; rw [accCountR_det hdet hx]
      cases f x <;> simp
  sim_transfer := by
    intro D M m n φ αm αD t T ht hφ hprom hsim
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · rw [accCountR_sim_lift ht hsim hx]
      rcases hprom (φ x) (hφ x hx) with h0 | hhi
      · exact Or.inl (by simp [h0])
      · exact Or.inr (by simpa using (pow2_scale_le_iff (p := 1) (q := 2) ht).mpr (by simpa using hhi))
    · unfold rtimeVal; rw [accCountR_sim_lift ht hsim hx]
      simp only [decide_eq_decide]
      simpa using pow2_scale_le_iff (p := 1) (q := 2) (c := accCountR M (φ x) αm t) ht
  bruteStmt := outerBruteStmt (singleCoinPerInput
    (.bin .add (.bin .eq (.reg 10) (.const 0)) (.bin .le (.reg 6) (.bin .mul (.const 2) (.reg 10))))
    (.bin .le (.reg 6) (.bin .mul (.const 2) (.reg 10))))
  bruteStmt_spec := by
    intro code m k t x α w r regs budget hr0 hr1 hr2 hr3 _ hbudget
    exact outerBruteStmt_spec _
      (fun M y a t => accCountR M y a t = 0 ∨ 2 ^ t ≤ 2 * accCountR M y a t)
      (fun M y a t => 2 ^ t ≤ 2 * accCountR M y a t)
      (fun xSrc xVal code m k t x α w r rgs b h0 h1 h2 h3 h6 hx hb =>
        singleCoinPerInput_spec
          (.bin .add (.bin .eq (.reg 10) (.const 0))
            (.bin .le (.reg 6) (.bin .mul (.const 2) (.reg 10))))
          (.bin .le (.reg 6) (.bin .mul (.const 2) (.reg 10)))
          (fun c p => c = 0 ∨ p ≤ 2 * c) (fun c p => p ≤ 2 * c)
          (by simp [Expr.cost]) (by simp [Expr.cost])
          (by
            intro x α w r rg
            by_cases hc1 : rg 10 = 0 <;> by_cases hc2 : rg 6 ≤ 2 * rg 10 <;>
              simp [evalExpr, evalBinOp, hc1, hc2])
          (by
            intro x α w r rg
            by_cases hc2 : rg 6 ≤ 2 * rg 10 <;> simp [evalExpr, evalBinOp, hc2])
          xSrc xVal code m k t x α w r rgs b h0 h1 h2 h3 h6 hx hb)
      code m k t x α w r regs budget hr0 hr1 hr2 hr3 hbudget

/-! ### Instantiation 2: `ZPTIME` (Zero-Error `ZPP`) -/

/-- `ZPTIME` (`ZPP`) promise predicate: zero error on non-abort outputs (`some true` and `some false`
never coexist) and at least half of all coin strings produce a non-abort answer. -/
def zptimePromise (M : AdvProg) (n : Nat) (α : Word) (t : Nat) : Prop :=
  ∀ x : Word, x.length = n →
    (accCountR M x α t = 0 ∧ 2 ^ t ≤ 2 * rejCountR M x α t) ∨
    (rejCountR M x α t = 0 ∧ 2 ^ t ≤ 2 * accCountR M x α t)

/-- `ZPTIME` semantic value: `true` iff `2 * accCountR ≥ 2 ^ t`. -/
def zptimeVal (M : AdvProg) (x α : Word) (t : Nat) : Bool :=
  decide (2 ^ t ≤ 2 * accCountR M x α t)

/-- Per-input evaluator for `ZPTIME` counting both `some true` (`reg 10`) and `some false` (`reg 13`). -/
def zptimePerInput (xSrc : TapeSpec) : Stmt :=
  .seq
    (countLoop xSrc (.sliceX (.const 0) (.reg 2)) (.bitsNat (.reg 3) (.const 0))
      (.bitsNat (.reg 3) (.reg 11)) 6 11 12 10 2)
    (.seq
      (countLoop xSrc (.sliceX (.const 0) (.reg 2)) (.bitsNat (.reg 3) (.const 0))
        (.bitsNat (.reg 3) (.reg 11)) 6 11 12 13 1)
      (.seq
        (.assign 16 (.bin .add
          (.bin .mul (.bin .eq (.reg 10) (.const 0)) (.bin .le (.reg 6) (.bin .mul (.const 2) (.reg 13))))
          (.bin .mul (.bin .eq (.reg 13) (.const 0)) (.bin .le (.reg 6) (.bin .mul (.const 2) (.reg 10))))))
        (.assign 17 (.bin .le (.reg 6) (.bin .mul (.const 2) (.reg 10))))))

/-- Concrete `SemanticSpec` instantiation for `ZPTIME` (`ZPP`). -/
def zptimeSpec : SemanticSpec where
  PromiseAt := zptimePromise
  semanticVal := zptimeVal
  det_closure := by
    intro M n α t f hdet
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · rw [accCountR_det hdet hx, rejCountR_det hdet hx]; cases f x
      · exact Or.inl ⟨rfl, by simp⟩
      · exact Or.inr ⟨rfl, by simp⟩
    · unfold zptimeVal; rw [accCountR_det hdet hx]
      cases f x <;> simp
  sim_transfer := by
    intro D M m n φ αm αD t T ht hφ hprom hsim
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · rw [accCountR_sim_lift ht hsim hx, rejCountR_sim_lift ht hsim hx]
      rcases hprom (φ x) (hφ x hx) with ⟨h0, hr⟩ | ⟨h0, ha⟩
      · exact Or.inl ⟨by simp [h0],
          by simpa using (pow2_scale_le_iff (p := 1) (q := 2) ht).mpr (by simpa using hr)⟩
      · exact Or.inr ⟨by simp [h0],
          by simpa using (pow2_scale_le_iff (p := 1) (q := 2) ht).mpr (by simpa using ha)⟩
    · unfold zptimeVal; rw [accCountR_sim_lift ht hsim hx]
      simp only [decide_eq_decide]
      simpa using pow2_scale_le_iff (p := 1) (q := 2) (c := accCountR M (φ x) αm t) ht
  bruteStmt := outerBruteStmt zptimePerInput
  bruteStmt_spec := by
    intro code m k t x α w r regs budget hr0 hr1 hr2 hr3 _ hbudget
    exact outerBruteStmt_spec zptimePerInput
      (fun M y a t => (accCountR M y a t = 0 ∧ 2 ^ t ≤ 2 * rejCountR M y a t) ∨
                      (rejCountR M y a t = 0 ∧ 2 ^ t ≤ 2 * accCountR M y a t))
      (fun M y a t => 2 ^ t ≤ 2 * accCountR M y a t)
      (by
        intro xSrc xVal code m k t x α w r rgs b h0 h1 h2 h3 h6 hx hb
        have hcostSrc : xSrc.cost + (TapeSpec.sliceX (.const 0) (.reg 2)).cost +
            (TapeSpec.bitsNat (.reg 3) (.const 0)).cost +
            (TapeSpec.bitsNat (.reg 3) (.reg 11)).cost ≤ 16 := by
          rcases hx with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [TapeSpec.cost, Expr.cost]
        have h1le : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 (by omega)
        have hlePI : (2 ^ t * (simStepBound code t + 28) + 2) +
            ((2 ^ t * (simStepBound code t + 28) + 2) + (19 + 5)) ≤ perInputCost code t := by
          unfold perInputCost
          have h1 : 2 ^ t * (simStepBound code t + 28) ≤
              2 ^ t * (2 ^ t * (simStepBound code t + 28) + 32) := by
            have ha : simStepBound code t + 28 ≤ 2 ^ t * (simStepBound code t + 28) :=
              Nat.le_mul_of_pos_left _ (by omega)
            exact Nat.mul_le_mul_left _ (by omega)
          have h2 : 2 * (2 ^ t * (simStepBound code t + 28)) ≤
              2 * 2 ^ t * (2 ^ t * (simStepBound code t + 28) + 32) := by
            rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 2 h1
          omega
        rcases countLoop_spec xSrc (.sliceX (.const 0) (.reg 2)) (.bitsNat (.reg 3) (.const 0))
          (.bitsNat (.reg 3) (.reg 11)) 6 11 12 10 2 (by decide) x α w r rgs b
          xVal (x.take k) (fun _ => bitsOf t 0) (fun idx => bitsOf t idx)
          (by
            intro idx rg hidx hfr
            refine ⟨?_, ?_, ?_, ?_⟩
            · rcases hx with ⟨rfl, hxVal⟩ | ⟨rfl, hxVal⟩
              · simp [evalTape, evalExpr, hfr 1 (by decide) (by decide) (by decide),
                      hfr 9 (by decide) (by decide) (by decide), h1, hxVal]
              · simp [evalTape, evalExpr, hfr 1 (by decide) (by decide) (by decide), h1, hxVal]
            · simp [evalTape, evalExpr, hfr 2 (by decide) (by decide) (by decide), h2]
            · simp [evalTape, evalExpr, hfr 3 (by decide) (by decide) (by decide), h3]
            · simp [evalTape, evalExpr, hfr 3 (by decide) (by decide) (by decide), h3, hidx])
          hcostSrc (by simp only [h6, h0, h3]; omega) with ⟨rgs1, hcnt1, hval1, hfr1⟩
        have h10 : rgs1 10 = accCountR (decodeProg code) xVal (x.take k) t := by
          rw [hval1, h6, h0, h3]
          exact range_count_eq_vec_card code t 2 (some true) rfl
            (fun o h => (encodeTri_eq_two_iff o).mp h)
            (fun rw => runUniv code xVal (x.take k) (bitsOf t 0) rw t)
        have h1_0 : rgs1 0 = code := by rw [hfr1 0 (by decide) (by decide) (by decide), h0]
        have h1_1 : rgs1 1 = m := by rw [hfr1 1 (by decide) (by decide) (by decide), h1]
        have h1_2 : rgs1 2 = k := by rw [hfr1 2 (by decide) (by decide) (by decide), h2]
        have h1_3 : rgs1 3 = t := by rw [hfr1 3 (by decide) (by decide) (by decide), h3]
        have h1_6 : rgs1 6 = 2 ^ t := by rw [hfr1 6 (by decide) (by decide) (by decide), h6]
        have h1_8 : rgs1 8 = rgs 8 := hfr1 8 (by decide) (by decide) (by decide)
        have h1_9 : rgs1 9 = rgs 9 := hfr1 9 (by decide) (by decide) (by decide)
        rcases hcnt1 with ⟨_, rem1, hle1, hex1, hrem1⟩
        have hrem1' : b - (2 ^ t * (simStepBound code t + 28) + 2) ≤ rem1 := by
          simpa [h6, h0, h3] using hrem1
        rcases countLoop_spec xSrc (.sliceX (.const 0) (.reg 2)) (.bitsNat (.reg 3) (.const 0))
          (.bitsNat (.reg 3) (.reg 11)) 6 11 12 13 1 (by decide) x α w r rgs1 rem1
          xVal (x.take k) (fun _ => bitsOf t 0) (fun idx => bitsOf t idx)
          (by
            intro idx rg hidx hfr
            refine ⟨?_, ?_, ?_, ?_⟩
            · rcases hx with ⟨rfl, hxVal⟩ | ⟨rfl, hxVal⟩
              · simp [evalTape, evalExpr, hfr 1 (by decide) (by decide) (by decide),
                      hfr 9 (by decide) (by decide) (by decide), h1_1, h1_9, hxVal]
              · simp [evalTape, evalExpr, hfr 1 (by decide) (by decide) (by decide), h1_1, hxVal]
            · simp [evalTape, evalExpr, hfr 2 (by decide) (by decide) (by decide), h1_2]
            · simp [evalTape, evalExpr, hfr 3 (by decide) (by decide) (by decide), h1_3]
            · simp [evalTape, evalExpr, hfr 3 (by decide) (by decide) (by decide), h1_3, hidx])
          hcostSrc (by simp only [h1_6, h1_0, h1_3]; omega) with
          ⟨rgs2, ⟨_, rem2, hle2, hex2, hrem2⟩, hval2, hfr2⟩
        have hrem2' : rem1 - (2 ^ t * (simStepBound code t + 28) + 2) ≤ rem2 := by
          simpa [h1_6, h1_0, h1_3] using hrem2
        have h2_10 : rgs2 10 = accCountR (decodeProg code) xVal (x.take k) t := by
          rw [hfr2 10 (by decide) (by decide) (by decide), h10]
        have h2_13 : rgs2 13 = rejCountR (decodeProg code) xVal (x.take k) t := by
          rw [hval2, h1_6, h1_0, h1_3]
          exact range_count_eq_vec_card code t 1 (some false) rfl
            (fun o h => (encodeTri_eq_one_iff o).mp h)
            (fun rw => runUniv code xVal (x.take k) (bitsOf t 0) rw t)
        have h2_0 : rgs2 0 = code := by rw [hfr2 0 (by decide) (by decide) (by decide), h1_0]
        have h2_1 : rgs2 1 = m := by rw [hfr2 1 (by decide) (by decide) (by decide), h1_1]
        have h2_2 : rgs2 2 = k := by rw [hfr2 2 (by decide) (by decide) (by decide), h1_2]
        have h2_3 : rgs2 3 = t := by rw [hfr2 3 (by decide) (by decide) (by decide), h1_3]
        have h2_6 : rgs2 6 = 2 ^ t := by rw [hfr2 6 (by decide) (by decide) (by decide), h1_6]
        have h2_8 : rgs2 8 = rgs 8 := by rw [hfr2 8 (by decide) (by decide) (by decide), h1_8]
        set chkE : Expr := .bin .add
          (.bin .mul (.bin .eq (.reg 10) (.const 0)) (.bin .le (.reg 6) (.bin .mul (.const 2) (.reg 13))))
          (.bin .mul (.bin .eq (.reg 13) (.const 0)) (.bin .le (.reg 6) (.bin .mul (.const 2) (.reg 10))))
        set valE : Expr := .bin .le (.reg 6) (.bin .mul (.const 2) (.reg 10))
        rcases runsTo_assign 16 chkE x α w r rgs2 rem2 (by simp [chkE, Expr.cost]; omega) with
          ⟨_, rem3, hle3, hex3, hrem3⟩
        have hrem3' : rem2 - 19 ≤ rem3 := by simpa [chkE, Expr.cost] using hrem3
        set rgs3 := Function.update rgs2 16 (evalExpr x α w r rgs2 chkE)
        rcases runsTo_assign 17 valE x α w r rgs3 rem3 (by simp [valE, Expr.cost]; omega) with
          ⟨_, rem4, hle4, hex4, hrem4⟩
        have hrem4' : rem3 - 5 ≤ rem4 := by simpa [valE, Expr.cost] using hrem4
        refine ⟨Function.update rgs3 17 (evalExpr x α w r rgs3 valE),
          ⟨hb, rem4, by omega, ?_, by omega⟩, ?_, ?_,
          by simp [rgs3, h2_0], by simp [rgs3, h2_1], by simp [rgs3, h2_2],
          by simp [rgs3, h2_3], by simp [rgs3, h2_6], by simp [rgs3, h2_8]⟩
        · unfold zptimePerInput
          rw [execStmt, hex1]; dsimp only
          rw [execStmt, hex2]; dsimp only
          rw [execStmt, hex3]; dsimp only
          rw [hex4]
        · simp only [Function.update, show (16 : Nat) ≠ 17 by decide, rgs3, chkE,
                     evalExpr, evalBinOp, h2_10, h2_13, h2_6]
          by_cases hc1 : accCountR (decodeProg code) xVal (x.take k) t = 0 <;>
          by_cases hc2 : 2 ^ t ≤ 2 * rejCountR (decodeProg code) xVal (x.take k) t <;>
          by_cases hc3 : rejCountR (decodeProg code) xVal (x.take k) t = 0 <;>
          by_cases hc4 : 2 ^ t ≤ 2 * accCountR (decodeProg code) xVal (x.take k) t <;>
            simp [hc1, hc2, hc3, hc4]
        · simp only [Function.update, rgs3, valE, evalExpr, evalBinOp,
                     show (10 : Nat) ≠ 16 by decide, show (6 : Nat) ≠ 16 by decide, h2_10, h2_6]
          by_cases hc4 : 2 ^ t ≤ 2 * accCountR (decodeProg code) xVal (x.take k) t <;>
            simp [hc4])
      code m k t x α w r regs budget hr0 hr1 hr2 hr3 hbudget

/-! ### Instantiation 3: `BPTIME` (Two-Sided Error `BPP`) -/

/-- `BPTIME` (`BPP`) promise predicate: on every length-`n` input `x`, either
`3 * accCountR ≤ 2 ^ t` (`≤ 1/3`) or `2 * 2 ^ t ≤ 3 * accCountR` (`≥ 2/3`). -/
def bptimePromise (M : AdvProg) (n : Nat) (α : Word) (t : Nat) : Prop :=
  ∀ x : Word, x.length = n → 3 * accCountR M x α t ≤ 2 ^ t ∨ 2 * 2 ^ t ≤ 3 * accCountR M x α t

/-- `BPTIME` semantic value: `true` iff `2 * 2 ^ t ≤ 3 * accCountR`. -/
def bptimeVal (M : AdvProg) (x α : Word) (t : Nat) : Bool :=
  decide (2 * 2 ^ t ≤ 3 * accCountR M x α t)

/-- Concrete `SemanticSpec` instantiation for `BPTIME` (`BPP`). -/
def bptimeSpec : SemanticSpec where
  PromiseAt := bptimePromise
  semanticVal := bptimeVal
  det_closure := by
    intro M n α t f hdet
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · rw [accCountR_det hdet hx]; cases f x
      · exact Or.inl (by simp)
      · exact Or.inr (by simp)
    · unfold bptimeVal; rw [accCountR_det hdet hx]
      cases f x <;> simp
  sim_transfer := by
    intro D M m n φ αm αD t T ht hφ hprom hsim
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · rw [accCountR_sim_lift ht hsim hx]
      rcases hprom (φ x) (hφ x hx) with hlo | hhi
      · exact Or.inl (by simpa using (pow2_scale_ge_iff (p := 1) (q := 3) ht).mpr (by simpa using hlo))
      · exact Or.inr (by simpa using (pow2_scale_le_iff (p := 2) (q := 3) ht).mpr (by simpa using hhi))
    · unfold bptimeVal; rw [accCountR_sim_lift ht hsim hx]
      simp only [decide_eq_decide]
      simpa using pow2_scale_le_iff (p := 2) (q := 3) (c := accCountR M (φ x) αm t) ht
  bruteStmt := outerBruteStmt (singleCoinPerInput
    (.bin .add
      (.bin .le (.bin .mul (.const 3) (.reg 10)) (.reg 6))
      (.bin .le (.bin .mul (.const 2) (.reg 6)) (.bin .mul (.const 3) (.reg 10))))
    (.bin .le (.bin .mul (.const 2) (.reg 6)) (.bin .mul (.const 3) (.reg 10))))
  bruteStmt_spec := by
    intro code m k t x α w r regs budget hr0 hr1 hr2 hr3 _ hbudget
    exact outerBruteStmt_spec _
      (fun M y a t => 3 * accCountR M y a t ≤ 2 ^ t ∨ 2 * 2 ^ t ≤ 3 * accCountR M y a t)
      (fun M y a t => 2 * 2 ^ t ≤ 3 * accCountR M y a t)
      (fun xSrc xVal code m k t x α w r rgs b h0 h1 h2 h3 h6 hx hb =>
        singleCoinPerInput_spec
          (.bin .add
            (.bin .le (.bin .mul (.const 3) (.reg 10)) (.reg 6))
            (.bin .le (.bin .mul (.const 2) (.reg 6)) (.bin .mul (.const 3) (.reg 10))))
          (.bin .le (.bin .mul (.const 2) (.reg 6)) (.bin .mul (.const 3) (.reg 10)))
          (fun c p => 3 * c ≤ p ∨ 2 * p ≤ 3 * c) (fun c p => 2 * p ≤ 3 * c)
          (by simp [Expr.cost]) (by simp [Expr.cost])
          (by
            intro x α w r rg
            by_cases hc1 : 3 * rg 10 ≤ rg 6 <;> by_cases hc2 : 2 * rg 6 ≤ 3 * rg 10 <;>
              simp [evalExpr, evalBinOp, hc1, hc2])
          (by
            intro x α w r rg
            by_cases hc2 : 2 * rg 6 ≤ 3 * rg 10 <;> simp [evalExpr, evalBinOp, hc2])
          xSrc xVal code m k t x α w r rgs b h0 h1 h2 h3 h6 hx hb)
      code m k t x α w r regs budget hr0 hr1 hr2 hr3 hbudget

/-! ### Instantiation 4: `MATIME` (Merlin–Arthur `MA`) -/

/-- `MATIME` (`MA`) promise predicate: on every length-`n` input `x`, either some Merlin witness
`w` achieves `3 * accCountMA ≥ 2 * 2 ^ t` (`≥ 2/3`), or every `w` has `3 * accCountMA ≤ 2 ^ t` (`≤ 1/3`). -/
def matimePromise (M : AdvProg) (n : Nat) (α : Word) (t : Nat) : Prop :=
  ∀ x : Word, x.length = n →
    (∃ w : Fin t → Bool, 2 * 2 ^ t ≤ 3 * accCountMA M x α w) ∨
    (∀ w : Fin t → Bool, 3 * accCountMA M x α w ≤ 2 ^ t)

/-- `MATIME` semantic value: `true` iff `∃ w, 2 * 2 ^ t ≤ 3 * accCountMA`. -/
def matimeVal (M : AdvProg) (x α : Word) (t : Nat) : Bool :=
  decide (∃ w : Fin t → Bool, 2 * 2 ^ t ≤ 3 * accCountMA M x α w)

/-- Per-input nested loop evaluator for `MATIME`: iterates Merlin witnesses `wIdx ∈ 0 .. 2^t - 1`
in `reg 15`, counting Arthur acceptances in `reg 10` and tracking `hasHigh` (`reg 13`) and
`allLow` (`reg 14`). -/
def matimePerInput (xSrc : TapeSpec) : Stmt :=
  .seq (.assign 13 (.const 0))
    (.seq (.assign 14 (.const 1))
      (.seq
        (.loop (.reg 6) 15
          (.seq
            (countLoop xSrc (.sliceX (.const 0) (.reg 2)) (.bitsNat (.reg 3) (.reg 15))
              (.bitsNat (.reg 3) (.reg 11)) 6 11 12 10 2)
            (.seq
              (.ite (.bin .le (.bin .mul (.const 2) (.reg 6)) (.bin .mul (.const 3) (.reg 10)))
                (.assign 13 (.const 1)) .skip)
              (.ite (.bin .le (.bin .mul (.const 3) (.reg 10)) (.reg 6))
                .skip (.assign 14 (.const 0))))))
        (.seq (.assign 16 (.bin .add (.reg 13) (.reg 14)))
          (.assign 17 (.reg 13)))))

/-- Inner witness-flag update step for `matimePerInput`: updates register 13 (`∃` high-acceptance
witness) and register 14 (`∀` low-acceptance witnesses) in at most `14` steps. -/
private lemma matimeUpdate_spec {M : AdvProg} {xVal a0 : Word} {t idx cntW : Nat}
    {x α w r : Word} {rgC : Nat → Nat} {b : Nat}
    (hcnt : cntW = accCountMA M xVal a0 (wordToVec t (bitsOf t idx)))
    (hc6 : rgC 6 = 2 ^ t) (hc10 : rgC 10 = cntW)
    (hc13 : rgC 13 ≠ 0 ↔ ∃ j < idx, 2 * 2 ^ t ≤ 3 * accCountMA M xVal a0 (wordToVec t (bitsOf t j)))
    (hc14 : rgC 14 ≠ 0 ↔ ∀ j < idx, 3 * accCountMA M xVal a0 (wordToVec t (bitsOf t j)) ≤ 2 ^ t)
    (hb : 14 ≤ b) :
    ∃ rg2, RunsTo
      (.seq
        (.ite (.bin .le (.bin .mul (.const 2) (.reg 6)) (.bin .mul (.const 3) (.reg 10)))
          (.assign 13 (.const 1)) .skip)
        (.ite (.bin .le (.bin .mul (.const 3) (.reg 10)) (.reg 6))
          .skip (.assign 14 (.const 0))))
      x α w r rgC b rg2 14 ∧
      (∀ u, u ≠ 13 → u ≠ 14 → rg2 u = rgC u) ∧
      (rg2 13 ≠ 0 ↔ ∃ j < idx + 1, 2 * 2 ^ t ≤ 3 * accCountMA M xVal a0 (wordToVec t (bitsOf t j))) ∧
      (rg2 14 ≠ 0 ↔ ∀ j < idx + 1, 3 * accCountMA M xVal a0 (wordToVec t (bitsOf t j)) ≤ 2 ^ t) := by
  have h1 : ∃ rg1, RunsTo
      (.ite (.bin .le (.bin .mul (.const 2) (.reg 6)) (.bin .mul (.const 3) (.reg 10)))
        (.assign 13 (.const 1)) .skip)
      x α w r rgC b rg1 8 ∧
      (∀ u, u ≠ 13 → rg1 u = rgC u) ∧
      (rg1 13 ≠ 0 ↔ ∃ j < idx + 1, 2 * 2 ^ t ≤ 3 * accCountMA M xVal a0 (wordToVec t (bitsOf t j))) := by
    by_cases hhi : 2 * 2 ^ t ≤ 3 * cntW
    · have hcnd : evalExpr x α w r rgC
          (.bin .le (.bin .mul (.const 2) (.reg 6)) (.bin .mul (.const 3) (.reg 10))) ≠ 0 := by
        simp [evalExpr, evalBinOp, hc6, hc10, hhi]
      have hr := (runsTo_ite_true (sE := .skip) hcnd (by simp [Expr.cost]; omega)
        (runsTo_assign_const 13 1 x α w r rgC (b - 7) (by omega))).weaken
        (cost' := 8) (Nat.le_refl b) (by simp [Expr.cost]) (by omega)
      refine ⟨_, hr, fun u hu => Function.update_of_ne hu _ _, ?_⟩
      simp only [Function.update_self, ne_eq, one_ne_zero, not_false_eq_true, true_iff]
      exact ⟨idx, Nat.lt_succ_self idx, hcnt ▸ hhi⟩
    · have hcnd : evalExpr x α w r rgC
          (.bin .le (.bin .mul (.const 2) (.reg 6)) (.bin .mul (.const 3) (.reg 10))) = 0 := by
        simp [evalExpr, evalBinOp, hc6, hc10, hhi]
      have hr := (runsTo_ite_false (sT := .assign 13 (.const 1)) hcnd
        (by simp [Expr.cost]; omega) (runsTo_skip x α w r rgC (b - 7))).weaken
        (cost' := 8) (Nat.le_refl b) (by simp [Expr.cost]) (by omega)
      refine ⟨rgC, hr, fun _ _ => rfl, ?_⟩
      rw [hc13]
      exact ⟨fun ⟨j, hj, h⟩ => ⟨j, Nat.lt_succ_of_lt hj, h⟩,
             fun ⟨j, hj, h⟩ => by
               rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
               · exact ⟨j, hlt, h⟩
               · exact absurd (hcnt.symm ▸ h) hhi⟩
  rcases h1 with ⟨rg1, ⟨_, rem1, hle1, hex1, hrem1⟩, hfr1, u13⟩
  have u6 : rg1 6 = 2 ^ t := by rw [hfr1 6 (by decide), hc6]
  have u10 : rg1 10 = cntW := by rw [hfr1 10 (by decide), hc10]
  have u14 : rg1 14 ≠ 0 ↔ ∀ j < idx, 3 * accCountMA M xVal a0 (wordToVec t (bitsOf t j)) ≤ 2 ^ t := by
    rw [hfr1 14 (by decide)]; exact hc14
  have hrem1_6 : 6 ≤ rem1 := by clear hc13 hc14 u13 u14; omega
  have h2 : ∃ rg2, RunsTo
      (.ite (.bin .le (.bin .mul (.const 3) (.reg 10)) (.reg 6))
        .skip (.assign 14 (.const 0)))
      x α w r rg1 rem1 rg2 6 ∧
      (∀ u, u ≠ 14 → rg2 u = rg1 u) ∧
      (rg2 14 ≠ 0 ↔ ∀ j < idx + 1, 3 * accCountMA M xVal a0 (wordToVec t (bitsOf t j)) ≤ 2 ^ t) := by
    by_cases hlo : 3 * cntW ≤ 2 ^ t
    · have hcnd : evalExpr x α w r rg1
          (.bin .le (.bin .mul (.const 3) (.reg 10)) (.reg 6)) ≠ 0 := by
        simp [evalExpr, evalBinOp, u6, u10, hlo]
      have hr := (runsTo_ite_true (sE := .assign 14 (.const 0)) hcnd
        (by simp [Expr.cost]; clear hc13 hc14 u13 u14; omega)
        (runsTo_skip x α w r rg1 (rem1 - 5))).weaken
        (cost' := 6) (Nat.le_refl rem1) (by simp [Expr.cost])
        (by clear hc13 hc14 u13 u14; omega)
      refine ⟨rg1, hr, fun _ _ => rfl, ?_⟩
      rw [u14]
      exact ⟨fun hall j hj => by
               rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
               · exact hall j hlt
               · exact hcnt ▸ hlo,
             fun hall j hj => hall j (Nat.lt_succ_of_lt hj)⟩
    · have hcnd : evalExpr x α w r rg1
          (.bin .le (.bin .mul (.const 3) (.reg 10)) (.reg 6)) = 0 := by
        simp [evalExpr, evalBinOp, u6, u10, hlo]
      have hr := (runsTo_ite_false (sT := .skip) hcnd
        (by simp [Expr.cost]; clear hc13 hc14 u13 u14; omega)
        (runsTo_assign_const 14 0 x α w r rg1 (rem1 - 5) (by clear hc13 hc14 u13 u14; omega))).weaken
        (cost' := 6) (Nat.le_refl rem1) (by simp [Expr.cost])
        (by clear hc13 hc14 u13 u14; omega)
      refine ⟨_, hr, fun u hu => Function.update_of_ne hu _ _, ?_⟩
      simp only [Function.update_self, ne_eq, not_true_eq_false, false_iff]
      intro hall; exact hlo (hcnt.symm ▸ hall idx (Nat.lt_succ_self idx))
  rcases h2 with ⟨rg2, ⟨_, rem2, hle2, hex2, hrem2⟩, hfr2, u14'⟩
  refine ⟨rg2, ⟨hb, rem2, Nat.le_trans hle2 hle1, ?_, by clear hc13 hc14 u13 u14 u14'; omega⟩,
    fun u h13 h14 => by rw [hfr2 u h14, hfr1 u h13],
    by rw [hfr2 13 (by decide)]; exact u13, u14'⟩
  rw [execStmt, hex1]; dsimp only; rw [hex2]

/-- Per-input specification for `matimePerInput`. -/
private lemma matimePerInput_spec (xSrc : TapeSpec) (xVal : Word) (code m k t : Nat)
    (x α w r : Word) (rgs : Nat → Nat) (b : Nat)
    (h0 : rgs 0 = code) (h1 : rgs 1 = m) (h2 : rgs 2 = k) (h3 : rgs 3 = t) (h6 : rgs 6 = 2 ^ t)
    (hx : (xSrc = .bitsNat (.reg 1) (.reg 9) ∧ xVal = bitsOf m (rgs 9)) ∨
          (xSrc = .sliceX (.const 0) (.reg 1) ∧ xVal = x.take m))
    (hb : perInputCost code t ≤ b) :
    ∃ rgs', RunsTo (matimePerInput xSrc) x α w r rgs b rgs' (perInputCost code t) ∧
      (rgs' 16 ≠ 0 ↔
        (∃ wv : Fin t → Bool, 2 * 2 ^ t ≤ 3 * accCountMA (decodeProg code) xVal (x.take k) wv) ∨
        (∀ wv : Fin t → Bool, 3 * accCountMA (decodeProg code) xVal (x.take k) wv ≤ 2 ^ t)) ∧
      (rgs' 17 ≠ 0 ↔
        ∃ wv : Fin t → Bool, 2 * 2 ^ t ≤ 3 * accCountMA (decodeProg code) xVal (x.take k) wv) ∧
      rgs' 0 = code ∧ rgs' 1 = m ∧ rgs' 2 = k ∧ rgs' 3 = t ∧ rgs' 6 = 2 ^ t ∧ rgs' 8 = rgs 8 := by
  set a0 := x.take k
  set M := decodeProg code
  have hcostSrc : xSrc.cost + (TapeSpec.sliceX (.const 0) (.reg 2)).cost +
      (TapeSpec.bitsNat (.reg 3) (.reg 15)).cost +
      (TapeSpec.bitsNat (.reg 3) (.reg 11)).cost ≤ 16 := by
    rcases hx with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [TapeSpec.cost, Expr.cost]
  set loopCost := 1 + 2 ^ t * ((2 ^ t * (simStepBound code t + 28) + 2) + 14 + 1)
  have hlePI : 2 + loopCost + 4 ≤ perInputCost code t := by
    unfold perInputCost; dsimp only [loopCost]
    have h1 : 2 ^ t * ((2 ^ t * (simStepBound code t + 28) + 2) + 14 + 1) ≤
        2 ^ t * (2 ^ t * (simStepBound code t + 28) + 32) :=
      Nat.mul_le_mul_left _ (by omega)
    have h2 : 2 ^ t * (2 ^ t * (simStepBound code t + 28) + 32) ≤
        2 * 2 ^ t * (2 ^ t * (simStepBound code t + 28) + 32) := by
      rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega)
    omega
  rcases runsTo_assign_const 13 0 x α w r rgs b (by omega) with ⟨_, rem1, hle1, hex1, hrem1⟩
  rcases runsTo_assign_const 14 1 x α w r (Function.update rgs 13 0) rem1 (by omega) with
    ⟨_, rem2, hle2, hex2, hrem2⟩
  set rgs0 := Function.update (Function.update rgs 13 0) 14 1
  let Inv : Nat → (Nat → Nat) → Prop := fun j rg =>
    rg 0 = code ∧ rg 1 = m ∧ rg 2 = k ∧ rg 3 = t ∧ rg 6 = 2 ^ t ∧
    rg 8 = rgs 8 ∧ rg 9 = rgs 9 ∧
    (rg 13 ≠ 0 ↔ ∃ idx < j, 2 * 2 ^ t ≤ 3 * accCountMA M xVal a0 (wordToVec t (bitsOf t idx))) ∧
    (rg 14 ≠ 0 ↔ ∀ idx < j, 3 * accCountMA M xVal a0 (wordToVec t (bitsOf t idx)) ≤ 2 ^ t)
  have h6ev : evalExpr x α w r rgs0 (.reg 6) = 2 ^ t := by simp [evalExpr, rgs0, h6]
  have hrem2_lo : loopCost + 4 ≤ rem2 := by omega
  rcases runsTo_loop_inv (Inv := Inv) (regs₀ := rgs0) (bound := .reg 6) (idxReg := 15)
    (body := .seq
      (countLoop xSrc (.sliceX (.const 0) (.reg 2)) (.bitsNat (.reg 3) (.reg 15))
        (.bitsNat (.reg 3) (.reg 11)) 6 11 12 10 2)
      (.seq
        (.ite (.bin .le (.bin .mul (.const 2) (.reg 6)) (.bin .mul (.const 3) (.reg 10)))
          (.assign 13 (.const 1)) .skip)
        (.ite (.bin .le (.bin .mul (.const 3) (.reg 10)) (.reg 6))
          .skip (.assign 14 (.const 0)))))
    (x := x) (α := α) (w := w) (r := r) (budget := rem2)
    (stepCost := (2 ^ t * (simStepBound code t + 28) + 2) + 14)
    ⟨by simp [rgs0, h0], by simp [rgs0, h1], by simp [rgs0, h2], by simp [rgs0, h3],
     by simp [rgs0, h6], by simp [rgs0], by simp [rgs0], by simp [rgs0], by simp [rgs0]⟩
    (by simp only [Expr.cost, h6ev]; exact Nat.le_trans (Nat.le_add_right loopCost 4) hrem2_lo)
    (by
      intro idx b' rg _ ⟨g0, g1, g2, g3, g6, g8, g9, g13, g14⟩ hb' _
      set rgI := Function.update rg 15 idx
      have hi0 : rgI 0 = code := by simp [rgI, g0]
      have hi1 : rgI 1 = m := by simp [rgI, g1]
      have hi2 : rgI 2 = k := by simp [rgI, g2]
      have hi3 : rgI 3 = t := by simp [rgI, g3]
      have hi6 : rgI 6 = 2 ^ t := by simp [rgI, g6]
      have hi8 : rgI 8 = rgs 8 := by simp [rgI, g8]
      have hi9 : rgI 9 = rgs 9 := by simp [rgI, g9]
      have hi13 : rgI 13 ≠ 0 ↔
          ∃ j < idx, 2 * 2 ^ t ≤ 3 * accCountMA M xVal a0 (wordToVec t (bitsOf t j)) := by
        simpa [rgI] using g13
      have hi14 : rgI 14 ≠ 0 ↔
          ∀ j < idx, 3 * accCountMA M xVal a0 (wordToVec t (bitsOf t j)) ≤ 2 ^ t := by
        simpa [rgI] using g14
      have hvw : vecToWord (wordToVec t (bitsOf t idx)) = bitsOf t idx :=
        vecToWord_wordToVec_bitsOf t idx
      rcases countLoop_spec xSrc (.sliceX (.const 0) (.reg 2)) (.bitsNat (.reg 3) (.reg 15))
        (.bitsNat (.reg 3) (.reg 11)) 6 11 12 10 2 (by decide) x α w r rgI b'
        xVal a0 (fun _ => bitsOf t idx) (fun rIdx => bitsOf t rIdx)
        (by
          intro rIdx rgg hrIdx hfr
          refine ⟨?_, ?_, ?_, ?_⟩
          · rcases hx with ⟨rfl, hxVal⟩ | ⟨rfl, hxVal⟩
            · simp [evalTape, evalExpr, hfr 1 (by decide) (by decide) (by decide),
                    hfr 9 (by decide) (by decide) (by decide), hi1, hi9, hxVal]
            · simp [evalTape, evalExpr, hfr 1 (by decide) (by decide) (by decide), hi1, hxVal]
          · simp [evalTape, evalExpr, hfr 2 (by decide) (by decide) (by decide), hi2, a0]
          · simp [evalTape, evalExpr, hfr 3 (by decide) (by decide) (by decide),
                  hfr 15 (by decide) (by decide) (by decide), rgI, g3]
          · simp [evalTape, evalExpr, hfr 3 (by decide) (by decide) (by decide), hi3, hrIdx])
        hcostSrc (by simp only [hi6, hi0, hi3]; omega) with
        ⟨rgC, ⟨_, b'', hleC, hexC, hremC⟩, hcntVal, hfrC⟩
      have hremC' : b' - (2 ^ t * (simStepBound code t + 28) + 2) ≤ b'' := by
        simpa [hi6, hi0, hi3] using hremC
      have hc10 : rgC 10 = accCountMA M xVal a0 (wordToVec t (bitsOf t idx)) := by
        rw [hcntVal, hi6, hi0, hi3]
        have hrc := range_count_eq_vec_card code t 2 (some true) rfl
          (fun o h => (encodeTri_eq_two_iff o).mp h)
          (fun rw => runUniv code xVal a0 (bitsOf t idx) rw t)
        unfold accCountMA; rw [hvw]; exact hrc
      have hc0 : rgC 0 = code := by rw [hfrC 0 (by decide) (by decide) (by decide), hi0]
      have hc1 : rgC 1 = m := by rw [hfrC 1 (by decide) (by decide) (by decide), hi1]
      have hc2 : rgC 2 = k := by rw [hfrC 2 (by decide) (by decide) (by decide), hi2]
      have hc3 : rgC 3 = t := by rw [hfrC 3 (by decide) (by decide) (by decide), hi3]
      have hc6 : rgC 6 = 2 ^ t := by rw [hfrC 6 (by decide) (by decide) (by decide), hi6]
      have hc8 : rgC 8 = rgs 8 := by rw [hfrC 8 (by decide) (by decide) (by decide), hi8]
      have hc9 : rgC 9 = rgs 9 := by rw [hfrC 9 (by decide) (by decide) (by decide), hi9]
      have hc13 : rgC 13 ≠ 0 ↔
          ∃ j < idx, 2 * 2 ^ t ≤ 3 * accCountMA M xVal a0 (wordToVec t (bitsOf t j)) := by
        rw [hfrC 13 (by decide) (by decide) (by decide)]; exact hi13
      have hc14 : rgC 14 ≠ 0 ↔
          ∀ j < idx, 3 * accCountMA M xVal a0 (wordToVec t (bitsOf t j)) ≤ 2 ^ t := by
        rw [hfrC 14 (by decide) (by decide) (by decide)]; exact hi14
      have hb''14 : 14 ≤ b'' := by
        exact Nat.le_trans (Nat.le_sub_of_add_le' (by simpa [Nat.add_comm] using hb')) hremC'
      rcases matimeUpdate_spec (x := x) (α := α) (w := w) (r := r)
          rfl hc6 hc10 hc13 hc14 hb''14 with
        ⟨rg2, ⟨_, remU, hleU, hexU, hremU⟩, hfrU, u13, u14⟩
      refine ⟨rg2, ⟨hb', remU, Nat.le_trans hleU hleC, ?_,
        by rw [Nat.sub_add_eq]; exact Nat.le_trans (Nat.sub_le_sub_right hremC' 14) hremU⟩,
        by rw [hfrU 0 (by decide) (by decide), hc0],
        by rw [hfrU 1 (by decide) (by decide), hc1],
        by rw [hfrU 2 (by decide) (by decide), hc2],
        by rw [hfrU 3 (by decide) (by decide), hc3],
        by rw [hfrU 6 (by decide) (by decide), hc6],
        by rw [hfrU 8 (by decide) (by decide), hc8],
        by rw [hfrU 9 (by decide) (by decide), hc9], u13, u14⟩
      rw [execStmt, hexC]; dsimp only; rw [hexU]) with
    ⟨rgsL, ⟨_, rem3, hle3, hex3, hrem3⟩, l0, l1, l2, l3, l6, l8, _, l13, l14⟩
  have hrem3' : rem2 - loopCost ≤ rem3 := by simpa [Expr.cost, h6ev, loopCost] using hrem3
  have hl13' : rgsL 13 ≠ 0 ↔ ∃ wv : Fin t → Bool, 2 * 2 ^ t ≤ 3 * accCountMA M xVal a0 wv := by
    rw [l13, h6ev]
    have hEq := exists_vec_iff_range_bitsOf t
      (fun ww => 2 * 2 ^ t ≤ 3 * accCountMA M xVal a0 (wordToVec t ww))
    have hsimp : (∃ v : Fin t → Bool, 2 * 2 ^ t ≤ 3 * accCountMA M xVal a0 (wordToVec t (vecToWord v))) ↔
        (∃ v : Fin t → Bool, 2 * 2 ^ t ≤ 3 * accCountMA M xVal a0 v) := by
      simp only [wordToVec_vecToWord]
    exact hEq.symm.trans hsimp
  have hl14' : rgsL 14 ≠ 0 ↔ ∀ wv : Fin t → Bool, 3 * accCountMA M xVal a0 wv ≤ 2 ^ t := by
    rw [l14, h6ev]
    have hEq := forall_vec_iff_range_bitsOf t
      (fun ww => 3 * accCountMA M xVal a0 (wordToVec t ww) ≤ 2 ^ t)
    have hsimp : (∀ v : Fin t → Bool, 3 * accCountMA M xVal a0 (wordToVec t (vecToWord v)) ≤ 2 ^ t) ↔
        (∀ v : Fin t → Bool, 3 * accCountMA M xVal a0 v ≤ 2 ^ t) := by
      simp only [wordToVec_vecToWord]
    exact hEq.symm.trans hsimp
  rcases runsTo_assign 16 (.bin .add (.reg 13) (.reg 14)) x α w r rgsL rem3
    (by simp [Expr.cost]; clear l13 l14 hl13' hl14'; omega) with ⟨_, rem4, hle4, hex4, hrem4⟩
  have hrem4' : rem3 - 3 ≤ rem4 := by simpa [Expr.cost] using hrem4
  set rgs3 := Function.update rgsL 16 (evalExpr x α w r rgsL (.bin .add (.reg 13) (.reg 14)))
  rcases runsTo_assign 17 (.reg 13) x α w r rgs3 rem4
    (by simp [Expr.cost]; clear l13 l14 hl13' hl14'; omega) with
    ⟨_, rem5, hle5, hex5, hrem5⟩
  have hrem5' : rem4 - 1 ≤ rem5 := by simpa [Expr.cost] using hrem5
  refine ⟨Function.update rgs3 17 (evalExpr x α w r rgs3 (.reg 13)),
    ⟨hb, rem5, by clear l13 l14 hl13' hl14'; omega, ?_,
     by clear l13 l14 hl13' hl14'; omega⟩, ?_, ?_,
    by simp [rgs3, l0], by simp [rgs3, l1], by simp [rgs3, l2],
    by simp [rgs3, l3], by simp [rgs3, l6], by simp [rgs3, l8]⟩
  · unfold matimePerInput
    rw [execStmt, hex1]; dsimp only
    rw [execStmt, hex2]; dsimp only
    rw [execStmt, hex3]; dsimp only
    rw [execStmt, hex4]; dsimp only
    rw [hex5]
  · simp only [Function.update_of_ne (show (16 : Nat) ≠ 17 by decide), rgs3,
               Function.update_self, evalExpr, evalBinOp]
    rw [← hl13', ← hl14']; omega
  · simp only [Function.update_self, rgs3, evalExpr,
               Function.update_of_ne (show (13 : Nat) ≠ 16 by decide)]
    exact hl13'

/-- Concrete `SemanticSpec` instantiation for `MATIME` (`MA`). -/
def matimeSpec : SemanticSpec where
  PromiseAt := matimePromise
  semanticVal := matimeVal
  det_closure := by
    intro M n α t f hdet
    have hcnt : ∀ (x : Word), x.length = n → ∀ (w : Fin t → Bool),
        accCountMA M x α w = if f x then 2 ^ t else 0 := by
      intro x hx w
      unfold accCountMA
      cases hf : f x with
      | false =>
          have : Finset.univ.filter (fun r : Fin t → Bool =>
              evalProg M x α (vecToWord w) (vecToWord r) t = some true) = ∅ := by
            ext r; simp [hdet x hx w r, hf]
          simp [this]
      | true =>
          have : Finset.univ.filter (fun r : Fin t → Bool =>
              evalProg M x α (vecToWord w) (vecToWord r) t = some true) = Finset.univ := by
            ext r; simp [hdet x hx w r, hf]
          rw [this, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; rfl
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · cases hf : f x with
      | false => exact Or.inr (fun w => by rw [hcnt x hx w, hf]; simp)
      | true => exact Or.inl ⟨fun _ => false, by rw [hcnt x hx, hf]; simp⟩
    · unfold matimeVal
      have hpos : 0 < 2 ^ t := Nat.two_pow_pos t
      cases hf : f x with
      | false =>
          simp only [decide_eq_false_iff_not, not_exists]
          intro w; rw [hcnt x hx w, hf]; simp
      | true =>
          simp only [decide_eq_true_eq]
          exact ⟨fun _ => false, by rw [hcnt x hx, hf]; simp⟩
  sim_transfer := by
    intro D M m n φ αm αD t T ht hφ hprom hsim
    have hcnt : ∀ (x : Word), x.length = n → ∀ (w : Fin T → Bool),
        accCountMA D x αD w = 2 ^ (T - t) * accCountMA M (φ x) αm (prefixVec ht w) := by
      intro x hx w
      unfold accCountMA
      have hfilt :
          Finset.univ.filter (fun r : Fin T → Bool =>
            evalProg D x αD (vecToWord w) (vecToWord r) T = some true) =
          Finset.univ.filter (fun r : Fin T → Bool =>
            evalProg M (φ x) αm (vecToWord (prefixVec ht w))
              (vecToWord (prefixVec ht r)) t = some true) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rw [hsim x hx w r]
      rw [hfilt]
      exact card_prefix_lift ht
        (fun r : Fin t → Bool =>
          evalProg M (φ x) αm (vecToWord (prefixVec ht w)) (vecToWord r) t = some true)
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · rcases hprom (φ x) (hφ x hx) with hex | hall
      · left
        refine (exists_prefix_lift ht
          (fun u => 2 * 2 ^ t ≤ 3 * accCountMA M (φ x) αm u)).mpr hex |>.elim ?_
        intro w hw
        exact ⟨w, by rw [hcnt x hx w]; exact (pow2_scale_le_iff (p := 2) (q := 3) ht).mpr hw⟩
      · right
        intro w
        rw [hcnt x hx w]
        simpa using (pow2_scale_ge_iff (p := 1) (q := 3) ht).mpr (by simpa using hall (prefixVec ht w))
    · unfold matimeVal
      simp only [decide_eq_decide]
      have h1 : (∃ w : Fin T → Bool, 2 * 2 ^ T ≤ 3 * accCountMA D x αD w) ↔
          (∃ w : Fin T → Bool, 2 * 2 ^ t ≤ 3 * accCountMA M (φ x) αm (prefixVec ht w)) := by
        constructor
        · rintro ⟨w, hw⟩; rw [hcnt x hx w] at hw
          exact ⟨w, (pow2_scale_le_iff (p := 2) (q := 3) ht).mp hw⟩
        · rintro ⟨w, hw⟩; exact ⟨w, by rw [hcnt x hx w]; exact (pow2_scale_le_iff (p := 2) (q := 3) ht).mpr hw⟩
      rw [h1]
      exact exists_prefix_lift ht
        (fun u : Fin t → Bool => 2 * 2 ^ t ≤ 3 * accCountMA M (φ x) αm u)
  bruteStmt := outerBruteStmt matimePerInput
  bruteStmt_spec := by
    intro code m k t x α w r regs budget hr0 hr1 hr2 hr3 _ hbudget
    exact outerBruteStmt_spec matimePerInput
      (fun M y a t => (∃ w : Fin t → Bool, 2 * 2 ^ t ≤ 3 * accCountMA M y a w) ∨
                      (∀ w : Fin t → Bool, 3 * accCountMA M y a w ≤ 2 ^ t))
      (fun M y a t => ∃ w : Fin t → Bool, 2 * 2 ^ t ≤ 3 * accCountMA M y a w)
      matimePerInput_spec
      code m k t x α w r regs budget hr0 hr1 hr2 hr3 hbudget

/-! ### Instantiation 5: `NTIME ∩ co-NTIME` (`npInterCoNPSpec`) -/

/-- Existential YES-witness predicate `∃ w, evalProg M x α w 0^t = some true`. -/
def hasYesWitness (M : AdvProg) (x α : Word) (t : Nat) : Prop :=
  ∃ w : Fin t → Bool, evalProg M x α (vecToWord w) (bitsOf t 0) t = some true

/-- Computable decidability of `hasYesWitness` over the finite space `Fin t → Bool`. -/
instance instDecidableHasYesWitness (M : AdvProg) (x α : Word) (t : Nat) :
    Decidable (hasYesWitness M x α t) :=
  inferInstanceAs (Decidable (∃ w : Fin t → Bool, evalProg M x α (vecToWord w) (bitsOf t 0) t = some true))

/-- Existential NO-witness predicate `∃ w, evalProg M x α w 0^t = some false`. -/
def hasNoWitness (M : AdvProg) (x α : Word) (t : Nat) : Prop :=
  ∃ w : Fin t → Bool, evalProg M x α (vecToWord w) (bitsOf t 0) t = some false

/-- `0 < yesCountNP ↔ hasYesWitness`. -/
theorem yesCountNP_pos_iff (M : AdvProg) (x α : Word) (t : Nat) :
    0 < yesCountNP M x α t ↔ hasYesWitness M x α t := by
  unfold yesCountNP hasYesWitness
  rw [Finset.card_pos]
  simp [Finset.Nonempty]

/-- `0 < noCountNP ↔ hasNoWitness`. -/
theorem noCountNP_pos_iff (M : AdvProg) (x α : Word) (t : Nat) :
    0 < noCountNP M x α t ↔ hasNoWitness M x α t := by
  unfold noCountNP hasNoWitness
  rw [Finset.card_pos]
  simp [Finset.Nonempty]

/-- `NTIME ∩ co-NTIME` exact partition promise: on every length-`n` input `x`, a YES-witness exists
if and only if no NO-witness exists (`(∃ w, V_yes x w) ↔ ¬ (∃ w, V_no x w)`). -/
def npInterCoNPPromise (M : AdvProg) (n : Nat) (α : Word) (t : Nat) : Prop :=
  ∀ x : Word, x.length = n → (hasYesWitness M x α t ↔ ¬ hasNoWitness M x α t)

/-- `NTIME ∩ co-NTIME` semantic value: `true` iff `hasYesWitness M x α t`. -/
def npInterCoNPVal (M : AdvProg) (x α : Word) (t : Nat) : Bool :=
  decide (hasYesWitness M x α t)

/-- Per-input evaluator for `NTIME ∩ co-NTIME` counting YES-witnesses (`reg 10`) and NO-witnesses
(`reg 13`). -/
def npInterCoNPPerInput (xSrc : TapeSpec) : Stmt :=
  .seq
    (countLoop xSrc (.sliceX (.const 0) (.reg 2)) (.bitsNat (.reg 3) (.reg 11))
      (.bitsNat (.reg 3) (.const 0)) 6 11 12 10 2)
    (.seq
      (countLoop xSrc (.sliceX (.const 0) (.reg 2)) (.bitsNat (.reg 3) (.reg 11))
        (.bitsNat (.reg 3) (.const 0)) 6 11 12 13 1)
      (.seq
        (.assign 16 (.bin .add
          (.bin .mul (.bin .lt (.const 0) (.reg 10)) (.bin .eq (.reg 13) (.const 0)))
          (.bin .mul (.bin .eq (.reg 10) (.const 0)) (.bin .lt (.const 0) (.reg 13)))))
        (.assign 17 (.bin .lt (.const 0) (.reg 10)))))

/-- Concrete `SemanticSpec` instantiation for `NTIME ∩ co-NTIME`. -/
def npInterCoNPSpec : SemanticSpec where
  PromiseAt := npInterCoNPPromise
  semanticVal := npInterCoNPVal
  det_closure := by
    intro M n α t f hdet
    have h0 : ∀ x, x.length = n → ∀ w : Fin t → Bool,
        evalProg M x α (vecToWord w) (bitsOf t 0) t = some (f x) := by
      intro x hx w; rw [← vecToWord_const_false t]; exact hdet x hx w (fun _ => false)
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · cases hf : f x with
      | false =>
          have hny : ¬ hasYesWitness M x α t := by rintro ⟨w, hw⟩; simp [h0 x hx w, hf] at hw
          have hno : hasNoWitness M x α t := ⟨fun _ => false, by simp [h0 x hx, hf]⟩
          simp [hny, hno]
      | true =>
          have hy : hasYesWitness M x α t := ⟨fun _ => false, by simp [h0 x hx, hf]⟩
          have hnno : ¬ hasNoWitness M x α t := by rintro ⟨w, hw⟩; simp [h0 x hx w, hf] at hw
          simp [hy, hnno]
    · unfold npInterCoNPVal
      cases hf : f x with
      | false =>
          simp only [decide_eq_false_iff_not]
          rintro ⟨w, hw⟩; simp [h0 x hx w, hf] at hw
      | true =>
          simp only [decide_eq_true_eq]
          exact ⟨fun _ => false, by simp [h0 x hx, hf]⟩
  sim_transfer := by
    intro D M m n φ αm αD t T ht hφ hprom hsim
    have hy : ∀ x, x.length = n → (hasYesWitness D x αD T ↔ hasYesWitness M (φ x) αm t) := by
      intro x hx
      unfold hasYesWitness
      have hiff : ∀ w : Fin T → Bool,
          (evalProg D x αD (vecToWord w) (bitsOf T 0) T = some true) ↔
          (evalProg M (φ x) αm (vecToWord (prefixVec ht w)) (bitsOf t 0) t = some true) := by
        intro w
        rw [← vecToWord_const_false T, hsim x hx w (fun _ => false), prefixVec_const_false,
            vecToWord_const_false t]
      simp_rw [hiff]
      exact exists_prefix_lift ht
        (fun w : Fin t → Bool =>
          evalProg M (φ x) αm (vecToWord w) (bitsOf t 0) t = some true)
    have hno : ∀ x, x.length = n → (hasNoWitness D x αD T ↔ hasNoWitness M (φ x) αm t) := by
      intro x hx
      unfold hasNoWitness
      have hiff : ∀ w : Fin T → Bool,
          (evalProg D x αD (vecToWord w) (bitsOf T 0) T = some false) ↔
          (evalProg M (φ x) αm (vecToWord (prefixVec ht w)) (bitsOf t 0) t = some false) := by
        intro w
        rw [← vecToWord_const_false T, hsim x hx w (fun _ => false), prefixVec_const_false,
            vecToWord_const_false t]
      simp_rw [hiff]
      exact exists_prefix_lift ht
        (fun w : Fin t → Bool =>
          evalProg M (φ x) αm (vecToWord w) (bitsOf t 0) t = some false)
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · rw [hy x hx, hno x hx]
      exact hprom (φ x) (hφ x hx)
    · unfold npInterCoNPVal
      simp only [hy x hx]
  bruteStmt := outerBruteStmt npInterCoNPPerInput
  bruteStmt_spec := by
    intro code m k t x α w r regs budget hr0 hr1 hr2 hr3 _ hbudget
    exact outerBruteStmt_spec npInterCoNPPerInput
      (fun M y a t => hasYesWitness M y a t ↔ ¬ hasNoWitness M y a t)
      (fun M y a t => hasYesWitness M y a t)
      (by
        intro xSrc xVal code m k t x α w r rgs b h0 h1 h2 h3 h6 hx hb
        have hcostSrc : xSrc.cost + (TapeSpec.sliceX (.const 0) (.reg 2)).cost +
            (TapeSpec.bitsNat (.reg 3) (.reg 11)).cost +
            (TapeSpec.bitsNat (.reg 3) (.const 0)).cost ≤ 16 := by
          rcases hx with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [TapeSpec.cost, Expr.cost]
        have h1le : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 (by omega)
        have hlePI : (2 ^ t * (simStepBound code t + 28) + 2) +
            ((2 ^ t * (simStepBound code t + 28) + 2) + (15 + 3)) ≤ perInputCost code t := by
          unfold perInputCost
          have h1 : 2 ^ t * (simStepBound code t + 28) ≤
              2 ^ t * (2 ^ t * (simStepBound code t + 28) + 32) := by
            have ha : simStepBound code t + 28 ≤ 2 ^ t * (simStepBound code t + 28) :=
              Nat.le_mul_of_pos_left _ (by omega)
            exact Nat.mul_le_mul_left _ (by omega)
          have h2 : 2 * (2 ^ t * (simStepBound code t + 28)) ≤
              2 * 2 ^ t * (2 ^ t * (simStepBound code t + 28) + 32) := by
            rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 2 h1
          omega
        rcases countLoop_spec xSrc (.sliceX (.const 0) (.reg 2)) (.bitsNat (.reg 3) (.reg 11))
          (.bitsNat (.reg 3) (.const 0)) 6 11 12 10 2 (by decide) x α w r rgs b
          xVal (x.take k) (fun idx => bitsOf t idx) (fun _ => bitsOf t 0)
          (by
            intro idx rg hidx hfr
            refine ⟨?_, ?_, ?_, ?_⟩
            · rcases hx with ⟨rfl, hxVal⟩ | ⟨rfl, hxVal⟩
              · simp [evalTape, evalExpr, hfr 1 (by decide) (by decide) (by decide),
                      hfr 9 (by decide) (by decide) (by decide), h1, hxVal]
              · simp [evalTape, evalExpr, hfr 1 (by decide) (by decide) (by decide), h1, hxVal]
            · simp [evalTape, evalExpr, hfr 2 (by decide) (by decide) (by decide), h2]
            · simp [evalTape, evalExpr, hfr 3 (by decide) (by decide) (by decide), h3, hidx]
            · simp [evalTape, evalExpr, hfr 3 (by decide) (by decide) (by decide), h3])
          hcostSrc (by simp only [h6, h0, h3]; omega) with
          ⟨rgs1, ⟨_, rem1, hle1, hex1, hrem1⟩, hval1, hfr1⟩
        have hrem1' : b - (2 ^ t * (simStepBound code t + 28) + 2) ≤ rem1 := by
          simpa [h6, h0, h3] using hrem1
        have h10 : rgs1 10 = yesCountNP (decodeProg code) xVal (x.take k) t := by
          rw [hval1, h6, h0, h3]
          exact range_count_eq_vec_card code t 2 (some true) rfl
            (fun o h => (encodeTri_eq_two_iff o).mp h)
            (fun ww => runUniv code xVal (x.take k) ww (bitsOf t 0) t)
        have h1_0 : rgs1 0 = code := by rw [hfr1 0 (by decide) (by decide) (by decide), h0]
        have h1_1 : rgs1 1 = m := by rw [hfr1 1 (by decide) (by decide) (by decide), h1]
        have h1_2 : rgs1 2 = k := by rw [hfr1 2 (by decide) (by decide) (by decide), h2]
        have h1_3 : rgs1 3 = t := by rw [hfr1 3 (by decide) (by decide) (by decide), h3]
        have h1_6 : rgs1 6 = 2 ^ t := by rw [hfr1 6 (by decide) (by decide) (by decide), h6]
        have h1_8 : rgs1 8 = rgs 8 := hfr1 8 (by decide) (by decide) (by decide)
        have h1_9 : rgs1 9 = rgs 9 := hfr1 9 (by decide) (by decide) (by decide)
        rcases countLoop_spec xSrc (.sliceX (.const 0) (.reg 2)) (.bitsNat (.reg 3) (.reg 11))
          (.bitsNat (.reg 3) (.const 0)) 6 11 12 13 1 (by decide) x α w r rgs1 rem1
          xVal (x.take k) (fun idx => bitsOf t idx) (fun _ => bitsOf t 0)
          (by
            intro idx rg hidx hfr
            refine ⟨?_, ?_, ?_, ?_⟩
            · rcases hx with ⟨rfl, hxVal⟩ | ⟨rfl, hxVal⟩
              · simp [evalTape, evalExpr, hfr 1 (by decide) (by decide) (by decide),
                      hfr 9 (by decide) (by decide) (by decide), h1_1, h1_9, hxVal]
              · simp [evalTape, evalExpr, hfr 1 (by decide) (by decide) (by decide), h1_1, hxVal]
            · simp [evalTape, evalExpr, hfr 2 (by decide) (by decide) (by decide), h1_2]
            · simp [evalTape, evalExpr, hfr 3 (by decide) (by decide) (by decide), h1_3, hidx]
            · simp [evalTape, evalExpr, hfr 3 (by decide) (by decide) (by decide), h1_3])
          hcostSrc (by simp only [h1_6, h1_0, h1_3]; omega) with
          ⟨rgs2, ⟨_, rem2, hle2, hex2, hrem2⟩, hval2, hfr2⟩
        have hrem2' : rem1 - (2 ^ t * (simStepBound code t + 28) + 2) ≤ rem2 := by
          simpa [h1_6, h1_0, h1_3] using hrem2
        have h2_10 : rgs2 10 = yesCountNP (decodeProg code) xVal (x.take k) t := by
          rw [hfr2 10 (by decide) (by decide) (by decide), h10]
        have h2_13 : rgs2 13 = noCountNP (decodeProg code) xVal (x.take k) t := by
          rw [hval2, h1_6, h1_0, h1_3]
          exact range_count_eq_vec_card code t 1 (some false) rfl
            (fun o h => (encodeTri_eq_one_iff o).mp h)
            (fun ww => runUniv code xVal (x.take k) ww (bitsOf t 0) t)
        have h2_0 : rgs2 0 = code := by rw [hfr2 0 (by decide) (by decide) (by decide), h1_0]
        have h2_1 : rgs2 1 = m := by rw [hfr2 1 (by decide) (by decide) (by decide), h1_1]
        have h2_2 : rgs2 2 = k := by rw [hfr2 2 (by decide) (by decide) (by decide), h1_2]
        have h2_3 : rgs2 3 = t := by rw [hfr2 3 (by decide) (by decide) (by decide), h1_3]
        have h2_6 : rgs2 6 = 2 ^ t := by rw [hfr2 6 (by decide) (by decide) (by decide), h1_6]
        have h2_8 : rgs2 8 = rgs 8 := by rw [hfr2 8 (by decide) (by decide) (by decide), h1_8]
        set chkE : Expr := .bin .add
          (.bin .mul (.bin .lt (.const 0) (.reg 10)) (.bin .eq (.reg 13) (.const 0)))
          (.bin .mul (.bin .eq (.reg 10) (.const 0)) (.bin .lt (.const 0) (.reg 13)))
        set valE : Expr := .bin .lt (.const 0) (.reg 10)
        rcases runsTo_assign 16 chkE x α w r rgs2 rem2 (by simp [chkE, Expr.cost]; omega) with
          ⟨_, rem3, hle3, hex3, hrem3⟩
        have hrem3' : rem2 - 15 ≤ rem3 := by simpa [chkE, Expr.cost] using hrem3
        set rgs3 := Function.update rgs2 16 (evalExpr x α w r rgs2 chkE)
        rcases runsTo_assign 17 valE x α w r rgs3 rem3 (by simp [valE, Expr.cost]; omega) with
          ⟨_, rem4, hle4, hex4, hrem4⟩
        have hrem4' : rem3 - 3 ≤ rem4 := by simpa [valE, Expr.cost] using hrem4
        refine ⟨Function.update rgs3 17 (evalExpr x α w r rgs3 valE),
          ⟨hb, rem4, by omega, ?_, by omega⟩, ?_, ?_,
          by simp [rgs3, h2_0], by simp [rgs3, h2_1], by simp [rgs3, h2_2],
          by simp [rgs3, h2_3], by simp [rgs3, h2_6], by simp [rgs3, h2_8]⟩
        · unfold npInterCoNPPerInput
          rw [execStmt, hex1]; dsimp only
          rw [execStmt, hex2]; dsimp only
          rw [execStmt, hex3]; dsimp only
          rw [hex4]
        · simp only [Function.update_of_ne (show (16 : Nat) ≠ 17 by decide), rgs3,
                     Function.update_self, chkE, evalExpr, evalBinOp, h2_10, h2_13,
                     ← yesCountNP_pos_iff, ← noCountNP_pos_iff]
          by_cases hy : 0 < yesCountNP (decodeProg code) xVal (x.take k) t <;>
          by_cases hn : 0 < noCountNP (decodeProg code) xVal (x.take k) t <;>
          by_cases hy0 : yesCountNP (decodeProg code) xVal (x.take k) t = 0 <;>
          by_cases hn0 : noCountNP (decodeProg code) xVal (x.take k) t = 0 <;>
            simp [hy, hn, hy0, hn0] <;> omega
        · simp only [Function.update_self, rgs3, valE, evalExpr, evalBinOp,
                     Function.update_of_ne (show (10 : Nat) ≠ 16 by decide), h2_10,
                     ← yesCountNP_pos_iff]
          by_cases hy : 0 < yesCountNP (decodeProg code) xVal (x.take k) t <;>
            simp [hy])
      code m k t x α w r regs budget hr0 hr1 hr2 hr3 hbudget

/-- Deterministic time class `DTIME(T)/f`: a machine `M` returning `some (L x)` identically across
all witness/coin strings in budget `T n`. -/
def InDTimeClass (T f : Nat → Nat) (L : Word → Bool) : Prop :=
  ∃ (M : AdvProg) (α : Nat → Word),
    (∀ n, (α n).length = f n) ∧
    (∀ n (x : Word), x.length = n → ∀ (w r : Fin (T n) → Bool),
      evalProg M x (α n) (vecToWord w) (vecToWord r) (T n) = some (L x))

/-- Every deterministic language `L ∈ DTIME(T)/f` belongs to `InSemanticClass S T f L` for EVERY
`SemanticSpec S` (in particular all five classes `RTIME`, `ZPTIME`, `BPTIME`, `MATIME`, and
`NTIME ∩ co-NTIME`). -/
theorem inDTimeClass_subset_semantic (S : SemanticSpec) {T f : Nat → Nat} {L : Word → Bool}
    (h : InDTimeClass T f L) : InSemanticClass S T f L := by
  rcases h with ⟨M, α, hlen, hdet⟩
  exact ⟨M, α, hlen, fun n => S.det_closure M n (α n) (T n) L (hdet n)⟩

end ConcreteClasses

end PNP.FST05SemanticPromiseModelCore
