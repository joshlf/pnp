/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BHW91GapPAndParityClosureCore
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Parity-Reduction Closure of `PP` and `Θ₂^P = P_{||}^{NP} = P^{NP[O(log n)]} ⊆ PP` (BHW 1991)

This module proves the two flagship structural theorems of Richard Beigel, Lane A. Hemachandra,
and Gerd Wechsung, *"Probabilistic polynomial time is closed under parity reductions"*,
*Information Processing Letters* **37**(2):91–94 (1991), `doi:10.1016/0020-0190(91)90140-d`,
uniformly for both pure (`po = true`) and relativized (`po = false`, arbitrary oracle `O`)
concrete clocked machines:

1. **Flagship Theorem 1 (`bhw91_pp_closed_under_parity_red`):**
   `PP` is closed under polynomial-time parity reductions (`≤_{⊕}^p`): if `L ≤_{⊕}^p A` and
   `A ∈ PP`, then `L ∈ PP`. Immediate corollaries establish closure of `PP` under symmetric
   difference (`A Δ B`), polynomial-arity XOR, and parity-truth-table reductions (`≤_{ptt}^p`),
   plus reflexivity and transitivity of `≤_{⊕}^p`.
2. **Concrete `P_{||}^{NP}`, `P^{NP[O(log n)]}`, and Finite Boolean Hierarchy `BH_k`:**
   Defines concrete parallel-query machines (`ParallelQueryMachine`, `InPParNP`), concrete
   `O(log n)`-adaptive-query machines (`AdaptiveLogMachine`, `InPLogNP`), and the Hausdorff
   alternating-difference Boolean hierarchy `InBH k`, proving `∀ k, InBH k L → InPParNP L`.
3. **Census-Threshold Monotone Chain and Telescoping Parity Identity:**
   Proves `Thresh_A(x, k) := (|{i | q_i ∈ A}| ≥ k)` lies in `NP` (`thresh_inNP`), forms a
   monotone decreasing Boolean chain (`thresh_monotone`), and satisfies the exact telescoping
   XOR identity (`telescoping_xor_monotone_chain`).
4. **The Wagner–BHW `2m + 1` Interleaved `NP` Chain (`P_{||}^{NP} ≤_{⊕}^p NP`):**
   For an arbitrary (non-monotone) `P`-time truth-table evaluator `E(x, a₁, ..., aₘ)` over `m`
   `NP` queries `q₁, ..., qₘ`, constructs the `2m + 1` `NP` predicates `Z₀, ..., Z_{2m}` whose
   count of `true` entries is `2 c* + [E(x, a*)]`, yielding an exact one-line parity reduction
   `P_{||}^{NP} ≤_{⊕}^p NP` (`pParNPRel_parityReduces_np`) with zero monotonicity assumptions.
5. **Flagship Theorem 2 (`Θ₂^P = P_{||}^{NP} = P^{NP[O(log n)]} ⊆ PP` and `BH ⊆ PP`):**
   Proves the full equivalence `InPParNP L ↔ InPLogNP L` (both via `2^{O(log n)} = poly(n)`
   path enumeration and via `⌈log₂(m + 1)⌉ + 1`-query census binary search) and deduces
   `Θ₂^P ⊆ PP` and `∀ k, BH_k ⊆ PP` unconditionally (and relative to every oracle `O`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BHW91ParityReductionAndTheta2Core

open PNP.BHW91GapPAndParityClosureCore

/-! ## Section 1: Polynomial-Time Parity Reductions (`≤_{⊕}^p`) & Flagship Theorem 1 -/

/-- Polynomial-time parity reducibility `L ≤_{⊕}^p A` (relativized when `po = false`): a concrete
`PolyClocked` generator `Q` maps each `x` to a query list `q₁, ..., qₘ` such that `x ∈ L` iff an
odd number of queries lie in `A`. -/
def ParityReducesRel (po : Bool) (O : Val → Bool) (L A : Val → Bool) : Prop :=
  ∃ Q : PolyClocked po O, ∀ x : Val, L x = true ↔ Odd ((valToList (Q.eval x)).countP A)

/-- Unrelativized polynomial-time parity reducibility `L ≤_{⊕}^p A`. -/
def ParityReduces (L A : Val → Bool) : Prop := ParityReducesRel true (fun _ => false) L A

/-- Parity equivalence between `Odd (qs.countP A)` and folding `xor` over `qs`. -/
theorem odd_countP_iff_foldr_xor (A : Val → Bool) (qs : List Val) :
    Odd (qs.countP A) ↔ qs.foldr (fun q acc => xor (A q) acc) false = true := by
  induction qs with
  | nil => simp
  | cons q rest ih =>
    simp only [List.countP_cons, List.foldr_cons]
    cases hA : A q with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero, Bool.false_xor]
      exact ih
    | true =>
      simp only [↓reduceIte, Bool.true_xor]
      rw [Nat.odd_add_one, ih]
      cases rest.foldr (fun q acc => xor (A q) acc) false <;> simp

/-- Sign-product parity lemma: for any list `zs : List ℤ` of strictly nonzero integers,
`-zs.prod > 0` iff an odd number of entries in `zs` are strictly negative. -/
theorem neg_prod_pos_iff_odd_neg (zs : List ℤ) (hne : ∀ z ∈ zs, z ≠ 0) :
    0 < -zs.prod ↔ Odd (zs.countP (fun z => decide (z < 0))) := by
  have haux : (0 < zs.prod ↔ Even (zs.countP (fun z => decide (z < 0)))) ∧
      (zs.prod < 0 ↔ Odd (zs.countP (fun z => decide (z < 0)))) := by
    induction zs with
    | nil => simp
    | cons z rest ih =>
      have hz : z ≠ 0 := hne z (by simp)
      have hrest : ∀ u ∈ rest, u ≠ 0 := fun u hu => hne u (by simp [hu])
      obtain ⟨ihPos, ihNeg⟩ := ih hrest
      have hprod_ne : rest.prod ≠ 0 := by
        clear ih ihPos ihNeg hne hz
        induction rest with
        | nil => simp
        | cons u tl ihl =>
          simp only [List.prod_cons]
          exact mul_ne_zero (hrest u (by simp)) (ihl (fun v hv => hrest v (by simp [hv])))
      simp only [List.prod_cons, List.countP_cons]
      rcases lt_or_gt_of_ne hz with hneg | hpos
      · have hd : decide (z < 0) = true := decide_eq_true hneg
        rw [hd]
        simp only [↓reduceIte, Nat.even_add_one, Nat.odd_add_one, Nat.not_even_iff_odd,
          Nat.not_odd_iff_even]
        constructor
        · rw [← ihNeg]
          constructor
          · intro hm; by_contra hge
            have hge' : 0 < rest.prod := by omega
            have : z * rest.prod < 0 := mul_neg_of_neg_of_pos hneg hge'
            omega
          · intro hr; exact mul_pos_of_neg_of_neg hneg hr
        · rw [← ihPos]
          constructor
          · intro hm; by_contra hle
            have hlt : rest.prod < 0 := by omega
            have : 0 < z * rest.prod := mul_pos_of_neg_of_neg hneg hlt
            omega
          · intro hr; exact mul_neg_of_neg_of_pos hneg hr
      · have hd : decide (z < 0) = false := decide_eq_false (by omega)
        rw [hd]
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        constructor
        · rw [← ihPos]
          constructor
          · intro hm; by_contra hle
            have hlt : rest.prod < 0 := by omega
            have : z * rest.prod < 0 := mul_neg_of_pos_of_neg hpos hlt
            omega
          · intro hr; exact mul_pos hpos hr
        · rw [← ihNeg]
          constructor
          · intro hm; by_contra hge
            have hgt : 0 < rest.prod := by omega
            have : 0 < z * rest.prod := mul_pos hpos hgt
            omega
          · intro hr; exact mul_neg_of_pos_of_neg hpos hr
  have hneg_iff : 0 < -zs.prod ↔ zs.prod < 0 := by omega
  rw [hneg_iff]
  exact haux.2

/-- **Flagship Theorem 1 (Relativized, `bhw91_rel_pp_closed_under_parity_red`):**
For every oracle `O` (and purely when `po = true`), `PP` is closed under polynomial-time parity
reductions `≤_{⊕}^p`: if `L ≤_{⊕}^p A` and `A ∈ PP`, then `L ∈ PP`. -/
theorem bhw91_rel_pp_closed_under_parity_red {po : Bool} {O : Val → Bool} {L A : Val → Bool}
    (hRed : ParityReducesRel po O L A) (hA : InPPRel po O A) : InPPRel po O L := by
  obtain ⟨Q, hQ⟩ := hRed
  obtain ⟨g, hg, hspec⟩ := (inPPRel_iff_nonzero_gapPRel A).mp hA
  let h : Val → ℤ := fun y => -g y
  have hh : InGapPRel po O h := inGapPRel_neg hg
  have hprod : InGapPRel po O (fun x => -((valToList (Q.eval x)).map h).prod) :=
    gapPRel_neg_poly_prod_closure hh Q
  refine inPPRel_of_gapPRel hprod (fun x => ?_)
  have hne : ∀ z ∈ (valToList (Q.eval x)).map h, z ≠ 0 := by
    intro z hz
    rcases List.mem_map.mp hz with ⟨y, _, rfl⟩
    have := (hspec y).1
    dsimp only [h]; omega
  rw [neg_prod_pos_iff_odd_neg _ hne, List.countP_map]
  have hpred : ((fun z : ℤ => decide (z < 0)) ∘ h) = A := by
    funext y
    apply Bool.eq_iff_iff.mpr
    simp only [Function.comp, decide_eq_true_eq, h]
    have ⟨hgy_ne, hgy_iff⟩ := hspec y
    rw [hgy_iff]
    omega
  rw [hpred]
  exact hQ x

/-- **Flagship Theorem 1 (Unrelativized, `bhw91_pp_closed_under_parity_red`):**
Beigel–Hemachandra–Wechsung (1991): `PP` is closed under polynomial-time parity reductions
`≤_{⊕}^p`. -/
theorem bhw91_pp_closed_under_parity_red {L A : Val → Bool}
    (hRed : ParityReduces L A) (hA : InPP A) : InPP L :=
  bhw91_rel_pp_closed_under_parity_red hRed hA

/-- `PP` is closed under symmetric difference `A Δ B` (relativized when `po = false`). -/
theorem inPPRel_symmDiff {po : Bool} {O : Val → Bool} {A B : Val → Bool}
    (hA : InPPRel po O A) (hB : InPPRel po O B) :
    InPPRel po O (fun x => xor (A x) (B x)) := by
  have hU : InPPRel po O (taggedUnion A B) := inPPRel_taggedUnion hA hB
  let Q : PolyClocked po O :=
    PolyClocked.mkPair (PolyClocked.mkPair (PolyClocked.const (.bit false)) PolyClocked.id)
      (PolyClocked.mkPair (PolyClocked.mkPair (PolyClocked.const (.bit true)) PolyClocked.id)
        (PolyClocked.const .nil))
  refine bhw91_rel_pp_closed_under_parity_red ⟨Q, fun x => ?_⟩ hU
  simp only [Q, PolyClocked.mkPair_eval, PolyClocked.const_eval, PolyClocked.id_eval, valToList,
    List.countP_cons, List.countP_nil, taggedUnion, Val.fst_pair, Val.snd_pair, Val.toBool_bit,
    Bool.false_eq_true, ↓reduceIte]
  cases A x <;> cases B x <;> decide

/-- Unrelativized closure of `PP` under symmetric difference `A Δ B`. -/
theorem inPP_symmDiff {A B : Val → Bool} (hA : InPP A) (hB : InPP B) :
    InPP (fun x => xor (A x) (B x)) :=
  inPPRel_symmDiff hA hB

/-- Generalized polynomial-time parity-truth-table reducibility `L ≤_{ptt}^p A` (allows an
input-dependent `P`-time parity flip bit `flip(x)` in addition to the XOR of `Q(x)`). -/
def ParityTTReducesRel (po : Bool) (O : Val → Bool) (L A : Val → Bool) : Prop :=
  ∃ (flip Q : PolyClocked po O), ∀ x : Val,
    L x = xor (flip.evalBool x) (decide (Odd ((valToList (Q.eval x)).countP A)))

/-- Unrelativized parity-truth-table reducibility `L ≤_{ptt}^p A`. -/
def ParityTTReduces (L A : Val → Bool) : Prop := ParityTTReducesRel true (fun _ => false) L A

/-- `PolyClocked` list map `xs ↦ listToVal ((valToList xs).map f)` for any `F : PolyClocked`. -/
def mapListProg {po : Bool} {O : Val → Bool} (F : PolyClocked po O) : PolyClocked po O :=
  let revMap : PolyClocked po O :=
    PolyClocked.foldListPoly (PolyClocked.const .nil)
      (PolyClocked.mkPair (F.comp PolyClocked.fst) (PolyClocked.fst.comp PolyClocked.snd))
      (by
        obtain ⟨cf, df, hF⟩ := F.eval_size_le
        refine ⟨cf + 2, df + 1, fun inp pref hpref => ?_⟩
        have hN : 1 ≤ inp.size + 1 := by omega
        have hfold : ∀ (l : List Val) (acc : Val),
            (∀ v ∈ l, v.size ≤ inp.size) →
            (l.foldl (fun a h => Val.pair (F.eval h) a) acc).size ≤
              acc.size + l.length * (cf * (inp.size + 1) ^ df + 1) := by
          intro l
          induction l with
          | nil => intro acc _; simp
          | cons hd tl ih =>
            intro acc hl
            have hhd := hl hd (by simp)
            have h1 := ih (Val.pair (F.eval hd) acc) (fun v hv => hl v (by simp [hv]))
            have h2 : (F.eval hd).size ≤ cf * (inp.size + 1) ^ df :=
              le_trans (hF hd) (Nat.mul_le_mul_left cf (Nat.pow_le_pow_left (by omega) df))
            simp only [List.foldl_cons, List.length_cons, Nat.succ_mul, Val.size] at h1 ⊢
            omega
        have hpm : ∀ v ∈ pref, v.size ≤ inp.size := fun v hv =>
          le_trans (Nat.le_of_lt (mem_valToList_size_lt (hpref.subset hv))) inp.fst_size_le
        have hpl : pref.length ≤ inp.size + 1 :=
          le_trans hpref.length_le (le_trans (Nat.le_of_lt (valToList_length_lt_size inp.fst))
            (le_trans inp.fst_size_le (by omega)))
        simp only [PolyClocked.const_eval, PolyClocked.mkPair_eval, PolyClocked.comp_eval,
          PolyClocked.fst_eval, PolyClocked.snd_eval, Val.fst_pair, Val.snd_pair]
        have hb := hfold pref .nil hpm
        simp only [Val.size] at hb
        have hmul : pref.length * (cf * (inp.size + 1) ^ df + 1) ≤
            (inp.size + 1) * (cf * (inp.size + 1) ^ df + 1) :=
          Nat.mul_le_mul_right _ hpl
        have h1pow : 1 ≤ (inp.size + 1) ^ df := Nat.one_le_pow df (inp.size + 1) hN
        have hpow_succ : (inp.size + 1) * (inp.size + 1) ^ df = (inp.size + 1) ^ (df + 1) := by
          rw [Nat.pow_succ]; ring
        have hmul2 : (inp.size + 1) * (cf * (inp.size + 1) ^ df + 1) ≤
            (cf + 1) * (inp.size + 1) ^ (df + 1) := by
          have : (inp.size + 1) * (cf * (inp.size + 1) ^ df + 1) =
              cf * ((inp.size + 1) * (inp.size + 1) ^ df) + (inp.size + 1) := by ring
          have hlin : inp.size + 1 ≤ (inp.size + 1) ^ (df + 1) := by
            simpa using pow_le_pow_of_le hN (show 1 ≤ df + 1 by omega)
          rw [this, hpow_succ]; nlinarith
        have h1succ : 1 ≤ (inp.size + 1) ^ (df + 1) := Nat.one_le_pow (df + 1) (inp.size + 1) hN
        have hexp : (cf + 2) * (inp.size + 1) ^ (df + 1) =
            (cf + 1) * (inp.size + 1) ^ (df + 1) + (inp.size + 1) ^ (df + 1) := by ring
        omega)
  PolyClocked.reverseListProg.comp (revMap.comp (PolyClocked.mkPair PolyClocked.id
    (PolyClocked.const .nil)))

/-- Evaluation law for `mapListProg`. -/
@[simp] theorem mapListProg_eval {po : Bool} {O : Val → Bool} (F : PolyClocked po O) (xs : Val) :
    (mapListProg F).eval xs = listToVal ((valToList xs).map F.eval) := by
  unfold mapListProg
  simp only [PolyClocked.comp_eval, PolyClocked.mkPair_eval, PolyClocked.id_eval,
    PolyClocked.const_eval, PolyClocked.foldListPoly_eval, Val.fst_pair, Val.snd_pair,
    PolyClocked.fst_eval, PolyClocked.snd_eval]
  have hfold : ∀ (l acc : List Val),
      l.foldl (fun a h => Val.pair (F.eval h) a) (listToVal acc) =
        listToVal ((l.map F.eval).reverse ++ acc) := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons hd tl ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.reverse_cons, List.append_assoc,
        List.singleton_append]
      exact ih (F.eval hd :: acc)
  have h0 := hfold (valToList xs) []
  simp only [listToVal, List.append_nil] at h0
  rw [h0, PolyClocked.reverseListProg_eval, List.reverse_reverse]

/-- `PP` is closed under parity-truth-table reductions `≤_{ptt}^p` (relativized when `po = false`). -/
theorem inPPRel_of_parityTTReducesRel {po : Bool} {O : Val → Bool} {L A : Val → Bool}
    (hRed : ParityTTReducesRel po O L A) (hA : InPPRel po O A) : InPPRel po O L := by
  obtain ⟨flip, Q, hQ⟩ := hRed
  have hTrue : InPPRel po O (fun _ => true) :=
    inPRel_subset_inPPRel ⟨PolyClocked.const (.bit true), fun _ => by simp [PolyClocked.evalBool]⟩
  have hU : InPPRel po O (taggedUnion A (fun _ => true)) := inPPRel_taggedUnion hA hTrue
  let tagFalse : PolyClocked po O :=
    PolyClocked.mkPair (PolyClocked.const (.bit false)) PolyClocked.id
  let taggedQs : PolyClocked po O := (mapListProg tagFalse).comp Q
  let Q' : PolyClocked po O :=
    PolyClocked.cond flip
      (PolyClocked.mkPair (PolyClocked.const (.pair (.bit true) .nil)) taggedQs)
      taggedQs
  refine bhw91_rel_pp_closed_under_parity_red ⟨Q', fun x => ?_⟩ hU
  have hmapCount : ((valToList (Q.eval x)).map tagFalse.eval).countP (taggedUnion A (fun _ => true)) =
      (valToList (Q.eval x)).countP A := by
    rw [List.countP_map]
    congr 1; funext y
    simp [Function.comp, tagFalse, taggedUnion]
  have hQ' : (valToList (Q'.eval x)).countP (taggedUnion A (fun _ => true)) =
      (if flip.evalBool x then 1 else 0) + (valToList (Q.eval x)).countP A := by
    simp only [Q', taggedQs, PolyClocked.cond_eval, PolyClocked.mkPair_eval, PolyClocked.const_eval,
      PolyClocked.comp_eval, mapListProg_eval]
    cases flip.evalBool x with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, valToList_listToVal, hmapCount, zero_add]
    | true =>
      simp only [↓reduceIte, valToList, valToList_listToVal, List.countP_cons, taggedUnion,
        Val.fst_pair, Val.snd_pair, Val.toBool_bit, hmapCount]
      omega
  rw [hQ', hQ x]
  rcases Nat.mod_two_eq_zero_or_one ((valToList (Q.eval x)).countP A) with hev | hodd
  · have hno : ¬Odd ((valToList (Q.eval x)).countP A) := by rw [Nat.odd_iff]; omega
    simp only [decide_eq_false hno, Bool.xor_false, Nat.odd_iff]
    cases flip.evalBool x <;> simp [hev, Nat.add_mod]
  · have hyes : Odd ((valToList (Q.eval x)).countP A) := Nat.odd_iff.mpr hodd
    simp only [decide_eq_true hyes, Bool.xor_true, Nat.odd_iff]
    cases flip.evalBool x <;> simp [hodd, Nat.add_mod]

/-- Unrelativized closure of `PP` under parity-truth-table reductions `≤_{ptt}^p`. -/
theorem inPP_of_parityTTReduces {L A : Val → Bool}
    (hRed : ParityTTReduces L A) (hA : InPP A) : InPP L :=
  inPPRel_of_parityTTReducesRel hRed hA

/-- `PolyClocked` list append `(xs, ys) ↦ listToVal (valToList xs ++ valToList ys)`. -/
def appendListProg {po : Bool} {O : Val → Bool} : PolyClocked po O :=
  (PolyClocked.foldListAdditive
    (Init := PolyClocked.id)
    (Step := PolyClocked.mkPair PolyClocked.fst (PolyClocked.fst.comp PolyClocked.snd))
    1 1 (by
      intro h a env
      simp only [PolyClocked.mkPair_eval, PolyClocked.fst_eval, PolyClocked.comp_eval,
        PolyClocked.snd_eval, Val.fst_pair, Val.snd_pair, Val.size, pow_one, one_mul]
      have : h.size ≤ max h.size env.size := le_max_left _ _
      omega)).comp
    (PolyClocked.mkPair (PolyClocked.reverseListProg.comp PolyClocked.fst) PolyClocked.snd)

/-- Evaluation law for `appendListProg`. -/
@[simp] theorem appendListProg_eval {po : Bool} {O : Val → Bool} (xs ys : List Val) :
    (appendListProg (po := po) (O := O)).eval (.pair (listToVal xs) (listToVal ys)) =
      listToVal (xs ++ ys) := by
  unfold appendListProg
  simp only [PolyClocked.comp_eval, PolyClocked.mkPair_eval, PolyClocked.fst_eval,
    PolyClocked.snd_eval, Val.fst_pair, Val.snd_pair, PolyClocked.reverseListProg_eval,
    PolyClocked.foldListAdditive_eval, PolyClocked.id_eval, valToList_listToVal]
  have hfold : ∀ (l acc : List Val),
      l.foldl (fun a h => Val.pair h a) (listToVal acc) = listToVal (l.reverse ++ acc) := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons hd tl ih =>
      intro acc
      simp only [List.foldl_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
      exact ih (hd :: acc)
  rw [hfold, List.reverse_reverse]

/-- `PolyClocked` list `flatMap`: `xs ↦ listToVal ((valToList xs).flatMap (valToList ∘ F.eval))`. -/
def flatMapListProg {po : Bool} {O : Val → Bool} (F : PolyClocked po O) : PolyClocked po O :=
  let revStep : PolyClocked po O :=
    PolyClocked.foldListAdditive
      (Init := PolyClocked.id)
      (Step := PolyClocked.mkPair PolyClocked.fst (PolyClocked.fst.comp PolyClocked.snd))
      1 1 (by
        intro h a env
        simp only [PolyClocked.mkPair_eval, PolyClocked.fst_eval, PolyClocked.comp_eval,
          PolyClocked.snd_eval, Val.fst_pair, Val.snd_pair, Val.size, pow_one, one_mul]
        have : h.size ≤ max h.size env.size := le_max_left _ _
        omega)
  let foldFlat : PolyClocked po O :=
    PolyClocked.foldListPoly (PolyClocked.const .nil)
      (revStep.comp (PolyClocked.mkPair (F.comp PolyClocked.fst)
        (PolyClocked.fst.comp PolyClocked.snd)))
      (by
        obtain ⟨cf, df, hF⟩ := F.eval_size_le
        refine ⟨cf + 2, df + 1, fun inp pref hpref => ?_⟩
        have hN : 1 ≤ inp.size + 1 := by omega
        have hrevSz : ∀ (v acc : Val),
            (revStep.eval (.pair v acc)).size ≤ acc.size + v.size := by
          intro v acc
          dsimp only [revStep]
          rw [PolyClocked.foldListAdditive_eval]
          simp only [Val.fst_pair, Val.snd_pair, PolyClocked.id_eval, PolyClocked.mkPair_eval,
            PolyClocked.fst_eval, PolyClocked.comp_eval, PolyClocked.snd_eval]
          have hsum : ∀ (u : Val) (a : Val),
              ((valToList u).foldl (fun p h => Val.pair h p) a).size ≤ a.size + u.size := by
            intro u
            induction u with
            | nil => intro a; simp [valToList]
            | bit _ => intro a; simp [valToList]
            | pair x y _ ihy =>
              intro a; simp only [valToList, List.foldl_cons]
              have h1 := ihy (Val.pair x a)
              simp only [Val.size] at h1 ⊢; omega
          exact hsum v acc
        have hfold : ∀ (l : List Val) (acc : Val),
            (∀ v ∈ l, v.size ≤ inp.size) →
            (l.foldl (fun a h => revStep.eval (.pair (F.eval h) a)) acc).size ≤
              acc.size + l.length * (cf * (inp.size + 1) ^ df) := by
          intro l
          induction l with
          | nil => intro acc _; simp
          | cons hd tl ih =>
            intro acc hl
            have hhd := hl hd (by simp)
            have h1 := ih (revStep.eval (.pair (F.eval hd) acc)) (fun v hv => hl v (by simp [hv]))
            have h2 := hrevSz (F.eval hd) acc
            have h3 : (F.eval hd).size ≤ cf * (inp.size + 1) ^ df :=
              le_trans (hF hd) (Nat.mul_le_mul_left cf (Nat.pow_le_pow_left (by omega) df))
            simp only [List.foldl_cons, List.length_cons, Nat.succ_mul] at h1 ⊢; omega
        have hpm : ∀ v ∈ pref, v.size ≤ inp.size := fun v hv =>
          le_trans (Nat.le_of_lt (mem_valToList_size_lt (hpref.subset hv))) inp.fst_size_le
        have hpl : pref.length ≤ inp.size + 1 :=
          le_trans hpref.length_le (le_trans (Nat.le_of_lt (valToList_length_lt_size inp.fst))
            (le_trans inp.fst_size_le (by omega)))
        simp only [PolyClocked.const_eval, PolyClocked.comp_eval, PolyClocked.mkPair_eval,
          PolyClocked.fst_eval, PolyClocked.snd_eval, Val.fst_pair, Val.snd_pair]
        have hb := hfold pref .nil hpm
        simp only [Val.size] at hb
        have hmul : pref.length * (cf * (inp.size + 1) ^ df) ≤
            cf * (inp.size + 1) ^ (df + 1) := by
          calc pref.length * (cf * (inp.size + 1) ^ df)
              ≤ (inp.size + 1) * (cf * (inp.size + 1) ^ df) := Nat.mul_le_mul_right _ hpl
            _ = cf * (inp.size + 1) ^ (df + 1) := by rw [Nat.pow_succ]; ring
        have h1 : 1 ≤ (inp.size + 1) ^ (df + 1) := Nat.one_le_pow (df + 1) (inp.size + 1) hN
        have hexp : (cf + 2) * (inp.size + 1) ^ (df + 1) =
            cf * (inp.size + 1) ^ (df + 1) + 2 * (inp.size + 1) ^ (df + 1) := by ring
        omega)
  PolyClocked.reverseListProg.comp (foldFlat.comp (PolyClocked.mkPair PolyClocked.id
    (PolyClocked.const .nil)))

/-- Evaluation law for `flatMapListProg`. -/
@[simp] theorem flatMapListProg_eval {po : Bool} {O : Val → Bool} (F : PolyClocked po O) (xs : Val) :
    (flatMapListProg F).eval xs = listToVal ((valToList xs).flatMap (fun q => valToList (F.eval q))) := by
  unfold flatMapListProg
  simp only [PolyClocked.comp_eval, PolyClocked.mkPair_eval, PolyClocked.id_eval,
    PolyClocked.const_eval, PolyClocked.foldListPoly_eval, Val.fst_pair, Val.snd_pair,
    PolyClocked.fst_eval, PolyClocked.snd_eval, PolyClocked.foldListAdditive_eval]
  have hinner : ∀ (u acc : List Val),
      u.foldl (fun a h => Val.pair h a) (listToVal acc) = listToVal (u.reverse ++ acc) := by
    intro u
    induction u with
    | nil => intro acc; simp
    | cons hd tl ih =>
      intro acc
      simp only [List.foldl_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
      exact ih (hd :: acc)
  have houter : ∀ (l acc : List Val),
      l.foldl (fun a h => (valToList (F.eval h)).foldl (fun b e => Val.pair e b) a)
        (listToVal acc) =
      listToVal ((l.flatMap (fun q => valToList (F.eval q))).reverse ++ acc) := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons hd tl ih =>
      intro acc
      simp only [List.foldl_cons, hinner, List.flatMap_cons, List.reverse_append,
        List.append_assoc]
      exact ih ((valToList (F.eval hd)).reverse ++ acc)
  have h0 := houter (valToList xs) []
  simp only [listToVal, List.append_nil] at h0
  rw [h0, PolyClocked.reverseListProg_eval, List.reverse_reverse]

/-- Reflexivity of `≤_{⊕}^p`. -/
theorem parityReducesRel_refl {po : Bool} {O : Val → Bool} (L : Val → Bool) :
    ParityReducesRel po O L L := by
  refine ⟨PolyClocked.mkPair PolyClocked.id (PolyClocked.const .nil), fun x => ?_⟩
  simp only [PolyClocked.mkPair_eval, PolyClocked.id_eval, PolyClocked.const_eval, valToList,
    List.countP_cons, List.countP_nil]
  cases L x <;> decide

/-- Transitivity of `≤_{⊕}^p` (via `flatMapListProg`). -/
theorem parityReducesRel_trans {po : Bool} {O : Val → Bool} {L A B : Val → Bool}
    (h1 : ParityReducesRel po O L A) (h2 : ParityReducesRel po O A B) :
    ParityReducesRel po O L B := by
  obtain ⟨Q₁, hQ₁⟩ := h1
  obtain ⟨Q₂, hQ₂⟩ := h2
  refine ⟨(flatMapListProg Q₂).comp Q₁, fun x => ?_⟩
  simp only [PolyClocked.comp_eval, flatMapListProg_eval, valToList_listToVal]
  rw [hQ₁ x]
  have hmod : ∀ (qs : List Val),
      Odd (qs.countP A) ↔ Odd ((qs.flatMap (fun q => valToList (Q₂.eval q))).countP B) := by
    intro qs
    induction qs with
    | nil => simp
    | cons q rest ih =>
      simp only [List.countP_cons, List.flatMap_cons, List.countP_append]
      have hq : A q = true ↔ Odd ((valToList (Q₂.eval q)).countP B) := hQ₂ q
      simp only [Nat.odd_iff] at ih hq ⊢
      have hmr := Nat.mod_two_eq_zero_or_one (rest.countP A)
      have hmb := Nat.mod_two_eq_zero_or_one ((valToList (Q₂.eval q)).countP B)
      have hmf := Nat.mod_two_eq_zero_or_one ((rest.flatMap (fun q => valToList (Q₂.eval q))).countP B)
      cases hAq : A q with
      | false =>
        have hq0 : (valToList (Q₂.eval q)).countP B % 2 = 0 := by
          rcases hmb with h0 | h1; · exact h0
          · have := hq.mpr h1; rw [hAq] at this; cases this
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        rw [Nat.add_mod, hq0, zero_add, Nat.mod_mod]
        exact ih
      | true =>
        have hq1 : (valToList (Q₂.eval q)).countP B % 2 = 1 := hq.mp hAq
        simp only [↓reduceIte]
        rw [Nat.add_mod (rest.countP A), Nat.add_mod ((valToList (Q₂.eval q)).countP B), hq1]
        rcases hmr with hr | hr <;> rcases hmf with hf | hf <;> simp [hr, hf] at ih ⊢
  exact hmod (valToList (Q₁.eval x))

/-! ## Section 2: Concrete `P_{||}^{NP}`, `P^{NP[O(log n)]}`, & Boolean Hierarchy `BH_k` -/

/-- Concrete parallel (non-adaptive truth-table) oracle machine: emits `queries(x) = [q₁, ..., qₘ]`
in one round and evaluates `post(x, [A(q₁), ..., A(qₘ)])`. -/
structure ParallelQueryMachine (po : Bool) (O : Val → Bool) where
  -- Query-list generator `x ↦ listToVal [q₁, ..., qₘ]`.
  queries : PolyClocked po O
  -- Post-processor evaluating `(x, wordToVal answers)`.
  post : PolyClocked po O

/-- Semantic output of a `ParallelQueryMachine` with oracle `A`. -/
noncomputable def ParallelQueryMachine.eval {po : Bool} {O : Val → Bool}
    (M : ParallelQueryMachine po O) (A : Val → Bool) (x : Val) : Bool :=
  M.post.evalBool (.pair x (wordToVal ((valToList (M.queries.eval x)).map A)))

/-- Concrete parallel-query class `P_{||}^{NP}` (relativized when `po = false`). -/
def InPParNPRel (po : Bool) (O : Val → Bool) (L : Val → Bool) : Prop :=
  ∃ (A : Val → Bool), InNPRel po O A ∧
    ∃ (M : ParallelQueryMachine po O), ∀ x : Val, M.eval A x = L x

/-- Unrelativized concrete `P_{||}^{NP}` (`Θ₂^P`). -/
def InPParNP (L : Val → Bool) : Prop := InPParNPRel true (fun _ => false) L

/-- Deterministic trace evaluation of an adaptive machine along a fixed list of oracle answers. -/
noncomputable def runAdaptiveTrace {po : Bool} {O : Val → Bool}
    (initState updateState : PolyClocked po O) (x : Val) (ans : Word) : Val :=
  ans.foldl (fun st b => updateState.eval (.pair st (.bit b))) (initState.eval x)

/-- Online adaptive execution for `k` queries against an oracle `A`. -/
noncomputable def runAdaptiveOracle {po : Bool} {O : Val → Bool}
    (nextQuery updateState : PolyClocked po O) (A : Val → Bool) : ℕ → Val → Val
  | 0, st => st
  | k + 1, st =>
    let q := nextQuery.eval st
    let ans := A q
    runAdaptiveOracle nextQuery updateState A k (updateState.eval (.pair st (.bit ans)))

/-- Concrete `O(log n)`-adaptive-query polynomial-time oracle machine with polynomial configuration
size bound `cs * (x.size + 1) ^ ds`. -/
structure AdaptiveLogMachine (po : Bool) (O : Val → Bool) where
  -- Multiplicative constant on `Nat.clog 2 (x.size + 2)` queries.
  cq : ℕ
  -- Additive constant on queries.
  dq : ℕ
  -- Initial machine state from input `x`.
  initState : PolyClocked po O
  -- Extracts next oracle query from current state.
  nextQuery : PolyClocked po O
  -- Advances state given `(state, answerBit)`.
  updateState : PolyClocked po O
  -- Extracts acceptance decision from final state.
  acceptState : PolyClocked po O
  -- Polynomial configuration-size bound constant.
  cs : ℕ
  -- Polynomial configuration-size bound degree.
  ds : ℕ
  -- Every reachable state within `q(x)` oracle answers has polynomial size.
  state_size_le : ∀ (x : Val) (ans : Word), ans.length ≤ cq * Nat.clog 2 (x.size + 2) + dq →
    (runAdaptiveTrace initState updateState x ans).size ≤ cs * (x.size + 1) ^ ds

/-- Query budget `cq * Nat.clog 2 (x.size + 2) + dq` of an `AdaptiveLogMachine`. -/
def AdaptiveLogMachine.queryBound {po : Bool} {O : Val → Bool}
    (M : AdaptiveLogMachine po O) (x : Val) : ℕ :=
  M.cq * Nat.clog 2 (x.size + 2) + M.dq

/-- Semantic output of an `AdaptiveLogMachine` with oracle `A`. -/
noncomputable def AdaptiveLogMachine.eval {po : Bool} {O : Val → Bool}
    (M : AdaptiveLogMachine po O) (A : Val → Bool) (x : Val) : Bool :=
  M.acceptState.evalBool
    (runAdaptiveOracle M.nextQuery M.updateState A (M.queryBound x) (M.initState.eval x))

/-- Concrete `P^{NP[O(log n)]}` (relativized when `po = false`). -/
def InPLogNPRel (po : Bool) (O : Val → Bool) (L : Val → Bool) : Prop :=
  ∃ (A : Val → Bool), InNPRel po O A ∧
    ∃ (M : AdaptiveLogMachine po O), ∀ x : Val, M.eval A x = L x

/-- Unrelativized concrete `P^{NP[O(log n)]}`. -/
def InPLogNP (L : Val → Bool) : Prop := InPLogNPRel true (fun _ => false) L

/-- Concrete finite Boolean Hierarchy `BH_k` over `NP` via the Hausdorff alternating-difference
recurrence (`BH_0 = ∅`, `BH_1 = NP`, `BH_2 = DP`, `BH_{k+1} = NP - BH_k`). -/
def InBHRel (po : Bool) (O : Val → Bool) : ℕ → (Val → Bool) → Prop
  | 0, L => ∀ x : Val, L x = false
  | k + 1, L => ∃ A B : Val → Bool, InNPRel po O A ∧ InBHRel po O k B ∧
      ∀ x : Val, L x = (A x && !B x)

/-- Unrelativized concrete Boolean Hierarchy `BH_k`. -/
def InBH (k : ℕ) (L : Val → Bool) : Prop := InBHRel true (fun _ => false) k L

/-- `PolyClocked` verifier for the tagged disjoint union of two `NPVerifier`s. -/
private def taggedNPVer {po : Bool} {O : Val → Bool}
    (V₁ V₂ : NPVerifier po O) : PolyClocked po O :=
  let inp := PolyClocked.fst
  let tag := PolyClocked.fst.comp inp
  let body := PolyClocked.snd.comp inp
  let s1 := PolyClocked.splitAtProg.comp
    (PolyClocked.mkPair ((PolyClocked.polyBoundProg V₁.cr V₁.dr).comp body) PolyClocked.snd)
  let s2 := PolyClocked.splitAtProg.comp
    (PolyClocked.mkPair ((PolyClocked.polyBoundProg V₂.cr V₂.dr).comp body) PolyClocked.snd)
  PolyClocked.cond tag
    (V₂.ver.comp (PolyClocked.mkPair body (PolyClocked.fst.comp s2)))
    (V₁.ver.comp (PolyClocked.mkPair body (PolyClocked.fst.comp s1)))

/-- `NP` is closed under tagged disjoint union (`taggedUnion A B`). -/
theorem inNPRel_taggedUnion {po : Bool} {O : Val → Bool} {A B : Val → Bool}
    (hA : InNPRel po O A) (hB : InNPRel po O B) : InNPRel po O (taggedUnion A B) := by
  obtain ⟨V₁, hV₁⟩ := hA
  obtain ⟨V₂, hV₂⟩ := hB
  let V : NPVerifier po O := ⟨taggedNPVer V₁ V₂, max V₁.cr V₂.cr, max V₁.dr V₂.dr⟩
  refine ⟨V, fun p => ?_⟩
  have hsz : p.snd.size ≤ p.size := p.snd_size_le
  have hN : 1 ≤ p.size + 1 := by omega
  have hle1 : V₁.witLen p.snd ≤ V.witLen p :=
    Nat.mul_le_mul (le_max_left _ _)
      (le_trans (Nat.pow_le_pow_left (by omega) V₁.dr) (pow_le_pow_of_le hN (le_max_left _ _)))
  have hle2 : V₂.witLen p.snd ≤ V.witLen p :=
    Nat.mul_le_mul (le_max_right _ _)
      (le_trans (Nat.pow_le_pow_left (by omega) V₂.dr) (pow_le_pow_of_le hN (le_max_right _ _)))
  have hev : ∀ w : Word,
      V.ver.evalBool (.pair p (wordToVal w)) =
        if p.fst.toBool then V₂.ver.evalBool (.pair p.snd (wordToVal (w.take (V₂.witLen p.snd))))
        else V₁.ver.evalBool (.pair p.snd (wordToVal (w.take (V₁.witLen p.snd)))) := by
    intro w
    simp only [V, taggedNPVer, PolyClocked.evalBool, PolyClocked.cond_eval, PolyClocked.comp_eval,
      PolyClocked.mkPair_eval, PolyClocked.fst_eval, PolyClocked.snd_eval,
      PolyClocked.polyBoundProg_eval, PolyClocked.splitAtProg_eval_word, Val.fst_pair, Val.snd_pair,
      NPVerifier.witLen]
    cases p.fst.toBool <;> simp
  unfold taggedUnion
  cases ht : p.fst.toBool with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, hV₁ p.snd]
    constructor
    · rintro ⟨w₁, hw₁, hacc⟩
      refine ⟨w₁ ++ List.replicate (V.witLen p - V₁.witLen p.snd) false,
        by simp [hw₁]; omega, ?_⟩
      rw [hev, ht]; simp [List.take_left' hw₁, hacc]
    · rintro ⟨w, hw, hacc⟩
      rw [hev, ht] at hacc; simp only [Bool.false_eq_true, ↓reduceIte] at hacc
      exact ⟨w.take (V₁.witLen p.snd), by simp [hw]; omega, hacc⟩
  | true =>
    simp only [↓reduceIte, hV₂ p.snd]
    constructor
    · rintro ⟨w₂, hw₂, hacc⟩
      refine ⟨w₂ ++ List.replicate (V.witLen p - V₂.witLen p.snd) false,
        by simp [hw₂]; omega, ?_⟩
      rw [hev, ht]; simp [List.take_left' hw₂, hacc]
    · rintro ⟨w, hw, hacc⟩
      rw [hev, ht] at hacc; simp only [↓reduceIte] at hacc
      exact ⟨w.take (V₂.witLen p.snd), by simp [hw]; omega, hacc⟩

/-- Constant `false` language lies in `P_{||}^{NP}`. -/
theorem inPParNPRel_false {po : Bool} {O : Val → Bool} :
    InPParNPRel po O (fun _ => false) := by
  have hNP : InNPRel po O (fun _ => false) :=
    inPRel_subset_inNPRel ⟨PolyClocked.const (.bit false), fun _ => by simp [PolyClocked.evalBool]⟩
  refine ⟨fun _ => false, hNP, ⟨PolyClocked.const .nil, PolyClocked.const (.bit false)⟩, fun _ => ?_⟩
  simp [ParallelQueryMachine.eval, PolyClocked.evalBool]

/-- `NP ⊆ P_{||}^{NP}`. -/
theorem inNPRel_subset_inPParNPRel {po : Bool} {O : Val → Bool} {L : Val → Bool}
    (hL : InNPRel po O L) : InPParNPRel po O L := by
  refine ⟨L, hL,
    ⟨PolyClocked.mkPair PolyClocked.id (PolyClocked.const .nil),
     PolyClocked.fst.comp PolyClocked.snd⟩, fun x => ?_⟩
  simp [ParallelQueryMachine.eval, PolyClocked.evalBool, valToList, wordToVal, listToVal]

/-- `P_{||}^{NP}` is closed under complement. -/
theorem inPParNPRel_compl {po : Bool} {O : Val → Bool} {L : Val → Bool}
    (hL : InPParNPRel po O L) : InPParNPRel po O (fun x => !L x) := by
  obtain ⟨A, hA, M, hM⟩ := hL
  refine ⟨A, hA, ⟨M.queries, M.post.notB⟩, fun x => ?_⟩
  simp only [ParallelQueryMachine.eval, PolyClocked.evalBool, PolyClocked.notB_eval, Val.toBool_bit]
  exact congrArg (!·) (hM x)

/-- `P_{||}^{NP}` is closed under conjunction with any `NP` language (`A ∧ !B` step of `BH_{k+1}`). -/
theorem inPParNPRel_and_np {po : Bool} {O : Val → Bool} {A B : Val → Bool}
    (hA : InNPRel po O A) (hB : InPParNPRel po O B) :
    InPParNPRel po O (fun x => A x && !B x) := by
  obtain ⟨C, hC, M, hM⟩ := hB
  have hU : InNPRel po O (taggedUnion A C) := inNPRel_taggedUnion hA hC
  let tagA : PolyClocked po O :=
    PolyClocked.mkPair (PolyClocked.const (.bit false)) PolyClocked.id
  let tagC : PolyClocked po O :=
    PolyClocked.mkPair (PolyClocked.const (.bit true)) PolyClocked.id
  let Q' : PolyClocked po O :=
    PolyClocked.mkPair tagA ((mapListProg tagC).comp M.queries)
  let post' : PolyClocked po O :=
    PolyClocked.andB (PolyClocked.fst.comp PolyClocked.snd)
      (PolyClocked.notB (M.post.comp (PolyClocked.mkPair PolyClocked.fst
        (PolyClocked.snd.comp PolyClocked.snd))))
  refine ⟨taggedUnion A C, hU, ⟨Q', post'⟩, fun x => ?_⟩
  have hmap : ((valToList (M.queries.eval x)).map tagC.eval).map (taggedUnion A C) =
      (valToList (M.queries.eval x)).map C := by
    rw [List.map_map]; congr 1; funext y; simp [Function.comp, tagC, taggedUnion]
  have hhead : (taggedUnion A C) (tagA.eval x) = A x := by simp [tagA, taggedUnion]
  simp only [ParallelQueryMachine.eval, Q', post', PolyClocked.evalBool, PolyClocked.andB_eval,
    PolyClocked.notB_eval, PolyClocked.comp_eval, PolyClocked.mkPair_eval, PolyClocked.fst_eval,
    PolyClocked.snd_eval, mapListProg_eval, valToList, valToList_listToVal, List.map_cons,
    hhead, hmap, Val.fst_pair, Val.snd_pair, Val.toBool_bit]
  have hf : (wordToVal (A x :: (valToList (M.queries.eval x)).map C)).fst = .bit (A x) := rfl
  have hs : (wordToVal (A x :: (valToList (M.queries.eval x)).map C)).snd =
      wordToVal ((valToList (M.queries.eval x)).map C) := rfl
  rw [hf, hs, Val.toBool_bit]
  exact congrArg (fun b => A x && !b) (hM x)

/-- Every finite level `BH_k` of the Boolean Hierarchy lies inside `P_{||}^{NP}`. -/
theorem inBHRel_subset_inPParNPRel {po : Bool} {O : Val → Bool} :
    ∀ (k : ℕ) {L : Val → Bool}, InBHRel po O k L → InPParNPRel po O L := by
  intro k
  induction k with
  | zero =>
    intro L hL
    have heq : L = fun _ => false := funext hL
    rw [heq]; exact inPParNPRel_false
  | succ r ih =>
    intro L ⟨A, B, hA, hB, hL⟩
    have heq : L = fun x => A x && !B x := funext hL
    rw [heq]
    exact inPParNPRel_and_np hA (ih hB)

/-! ## Section 3: Census-Threshold Monotone Chain (`Thresh_A ∈ NP`) & Telescoping Parity -/

/-- Census threshold predicate: `Thresh_A(x, k)` holds iff at least `k` queries in `Q(x)` belong
to `A`. -/
noncomputable def threshLang {po : Bool} {O : Val → Bool}
    (A : Val → Bool) (Q : PolyClocked po O) (p : Val) : Bool :=
  decide (valToNat p.snd ≤ (valToList (Q.eval p.fst)).countP A)

/-- Monotonicity of the census threshold chain: `Thresh_A(x, k₂) → Thresh_A(x, k₁)` for `k₁ ≤ k₂`. -/
theorem thresh_monotone {po : Bool} {O : Val → Bool}
    (A : Val → Bool) (Q : PolyClocked po O) (x : Val) {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂)
    (h₂ : threshLang A Q (.pair x (natToVal k₂)) = true) :
    threshLang A Q (.pair x (natToVal k₁)) = true := by
  simp only [threshLang, Val.fst_pair, Val.snd_pair, valToNat_natToVal, decide_eq_true_eq] at h₂ ⊢
  omega

/-- **Exact Telescoping Parity Identity (`telescoping_xor_monotone_chain`):**
For any Boolean predicate `S : ℕ → Bool` on `{0, ..., m}` and any `k* ≤ m`, `S k*` equals the XOR
of `S 0` with every transition `S (i + 1) ≠ S i` occurring at `i + 1 ≤ k*`. -/
theorem telescoping_xor_monotone_chain (S : ℕ → Bool) :
    ∀ (m k : ℕ), k ≤ m →
      S k = xor (S 0) ((List.range m).foldr
        (fun i acc => xor (decide (S (i + 1) ≠ S i) && decide (i + 1 ≤ k)) acc) false) := by
  intro m
  induction m with
  | zero =>
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0; simp
  | succ r ih =>
    intro k hk
    rw [List.range_succ, List.foldr_append]
    simp only [List.foldr_cons, List.foldr_nil, Bool.xor_false]
    have hfold_xor : ∀ (l : List ℕ) (f : ℕ → Bool) (b : Bool),
        l.foldr (fun i acc => xor (f i) acc) b = xor (l.foldr (fun i acc => xor (f i) acc) false) b := by
      intro l f b
      induction l with
      | nil => simp
      | cons hd tl ihl => simp only [List.foldr_cons, ihl, Bool.xor_assoc]
    rw [hfold_xor]
    by_cases hkr : k ≤ r
    · have hgt : ¬(r + 1 ≤ k) := by omega
      simp only [decide_eq_false hgt, Bool.and_false, Bool.xor_false]
      exact ih k hkr
    · have hkeq : k = r + 1 := by omega
      subst hkeq
      have hle_self : r + 1 ≤ r + 1 := le_refl _
      simp only [decide_eq_true hle_self, Bool.and_true]
      have hcongr : (List.range r).foldr
          (fun i acc => xor (decide (S (i + 1) ≠ S i) && decide (i + 1 ≤ r + 1)) acc) false =
          (List.range r).foldr
          (fun i acc => xor (decide (S (i + 1) ≠ S i) && decide (i + 1 ≤ r)) acc) false := by
        have hgen : ∀ (l : List ℕ), (∀ i ∈ l, i < r) →
            l.foldr (fun i acc => xor (decide (S (i + 1) ≠ S i) && decide (i + 1 ≤ r + 1)) acc) false =
            l.foldr (fun i acc => xor (decide (S (i + 1) ≠ S i) && decide (i + 1 ≤ r)) acc) false := by
          intro l hl
          induction l with
          | nil => rfl
          | cons hd tl ihl =>
            have hhd : hd < r := hl hd (by simp)
            have h1 : decide (hd + 1 ≤ r + 1) = true := decide_eq_true (by omega)
            have h2 : decide (hd + 1 ≤ r) = true := decide_eq_true (by omega)
            simp only [List.foldr_cons, h1, h2, ihl (fun i hi => hl i (by simp [hi]))]
        exact hgen (List.range r) (fun i hi => List.mem_range.mp hi)
      rw [hcongr, ← Bool.xor_assoc, ← ih r (le_refl r)]
      cases S r <;> cases S (r + 1) <;> decide

/-! ## Section 4: The Wagner–BHW `2m + 1` Interleaved `NP` Chain (`P_{||}^{NP} ≤_{⊕}^p NP`) -/

/-- Helper: if `t` is pointwise dominated by `l.map A`, then `t.count true ≤ l.countP A`. -/
private theorem count_le_countP_of_sub (A : Val → Bool) (l : List Val) (t : Word)
    (ht : t.length = l.length)
    (hsub : ∀ i (hi : i < l.length), t.getD i false = true → A (l[i]'hi) = true) :
    t.count true ≤ l.countP A := by
  induction l generalizing t with
  | nil => rw [List.eq_nil_of_length_eq_zero ht]; simp
  | cons q0 r0 ihr =>
    cases t with
    | nil => simp at ht
    | cons b0 bt =>
      have hlen' : bt.length = r0.length := by simpa using ht
      have hsub' : ∀ i (hi : i < r0.length), bt.getD i false = true → A (r0[i]'hi) = true := by
        intro i hi hbt
        have h1 : (b0 :: bt).getD (i + 1) false = true := by simpa [List.getD_cons_succ] using hbt
        exact hsub (i + 1) (Nat.succ_lt_succ hi) h1
      have hrec := ihr bt hlen' hsub'
      simp only [List.count_cons, List.countP_cons, beq_iff_eq]
      cases b0 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        cases A q0 <;> simp <;> omega
      | true =>
        have h0 : (true :: bt).getD 0 false = true := rfl
        have hAq0 : A q0 = true := hsub 0 (Nat.zero_lt_succ _) h0
        simp [hAq0]; omega

/-- Helper: Hamming weight of `qs.map A` equals `qs.countP A`. -/
private theorem count_map_eq_countP (A : Val → Bool) (qs : List Val) :
    (qs.map A).count true = qs.countP A := by
  induction qs with
  | nil => simp
  | cons q r ih =>
    simp only [List.map_cons, List.count_cons, List.countP_cons, beq_iff_eq]
    cases A q <;> simp [ih]

/-- Exact subset-census uniqueness lemma: if a Boolean vector `s` of length `qs.length` is
pointwise dominated by `qs.map A` and has the same Hamming weight `qs.countP A`, then `s` equals
`qs.map A`. -/
theorem eq_map_of_sub_of_count_eq (A : Val → Bool) (qs : List Val) (s : Word)
    (hlen : s.length = qs.length)
    (hsub : ∀ i (hi : i < qs.length), s.getD i false = true → A (qs[i]'hi) = true)
    (hcnt : s.count true = qs.countP A) :
    s = qs.map A := by
  induction qs generalizing s with
  | nil =>
    exact List.eq_nil_of_length_eq_zero hlen
  | cons q rest ih =>
    cases s with
    | nil => simp at hlen
    | cons b bs =>
      have hlen' : bs.length = rest.length := by simpa using hlen
      have hsub' : ∀ i (hi : i < rest.length), bs.getD i false = true → A (rest[i]'hi) = true := by
        intro i hi hbs
        have h1 : (b :: bs).getD (i + 1) false = true := by simpa [List.getD_cons_succ] using hbs
        exact hsub (i + 1) (Nat.succ_lt_succ hi) h1
      have hle_tail : bs.count true ≤ rest.countP A :=
        count_le_countP_of_sub A rest bs hlen' hsub'
      simp only [List.count_cons, List.countP_cons, beq_iff_eq] at hcnt
      cases hb : b with
      | true =>
        have h0 : (b :: bs).getD 0 false = true := by simp [hb]
        have hAq : A q = true := hsub 0 (Nat.zero_lt_succ _) h0
        simp only [hb, hAq, ↓reduceIte] at hcnt
        have hbcnt : bs.count true = rest.countP A := by omega
        simp only [List.map_cons, hAq, ih bs hlen' hsub' hbcnt]
      | false =>
        cases hAq : A q with
        | true =>
          simp only [hb, hAq, Bool.false_eq_true, ↓reduceIte, add_zero] at hcnt
          omega
        | false =>
          simp only [hb, hAq, Bool.false_eq_true, ↓reduceIte, add_zero] at hcnt
          simp only [List.map_cons, hAq, ih bs hlen' hsub' hcnt]

/-- One step of the concrete block-witness verifier fold for `Thresh_A` and `ZLang`:
given state `(remQs, (remW, (revS, (cnt, allOk))))` and env `(x, R_each)`, pops one query `q` and
one `(1 + R_each)`-bit block `(s_i, u_i)`, checks `s_i → V.ver(q, u_i.take (V.witLen q))`, prepends
`s_i` to `revS`, and increments `cnt` when `s_i = true`. -/
private def witnessScanStep {po : Bool} {O : Val → Bool} (V : NPVerifier po O)
    (cR dR : ℕ) : PolyClocked po O :=
  let st := PolyClocked.fst.comp PolyClocked.snd
  let env := PolyClocked.snd.comp PolyClocked.snd
  let remQs := PolyClocked.fst.comp st
  let st1 := PolyClocked.snd.comp st
  let remW := PolyClocked.fst.comp st1
  let st2 := PolyClocked.snd.comp st1
  let revS := PolyClocked.fst.comp st2
  let st3 := PolyClocked.snd.comp st2
  let cnt := PolyClocked.fst.comp st3
  let allOk := PolyClocked.snd.comp st3
  let rEachP := (PolyClocked.polyBoundProg cR dR).comp env
  let selBit := PolyClocked.fst.comp remW
  let afterSel := PolyClocked.snd.comp remW
  let splitU := PolyClocked.splitAtProg.comp (PolyClocked.mkPair rEachP afterSel)
  let uBlk := PolyClocked.fst.comp splitU
  let restW := PolyClocked.snd.comp splitU
  let curQ := PolyClocked.fst.comp remQs
  let restQs := PolyClocked.snd.comp remQs
  let qWit := PolyClocked.fst.comp (PolyClocked.splitAtProg.comp
    (PolyClocked.mkPair ((PolyClocked.polyBoundProg V.cr V.dr).comp curQ) uBlk))
  let vOk := PolyClocked.cond selBit
    (V.ver.comp (PolyClocked.mkPair curQ qWit))
    (PolyClocked.const (.bit true))
  let newOk := PolyClocked.andB allOk vOk
  let newCnt := PolyClocked.cond selBit (PolyClocked.mkPair (PolyClocked.const .nil) cnt) cnt
  let newRevS := PolyClocked.mkPair (PolyClocked.cond selBit (PolyClocked.const (.bit true))
    (PolyClocked.const (.bit false))) revS
  PolyClocked.mkPair restQs (PolyClocked.mkPair restW
    (PolyClocked.mkPair newRevS (PolyClocked.mkPair newCnt newOk)))

/-- Additive size bound for `witnessScanStep`: each step adds at most `16` to state size. -/
private theorem witnessScanStep_size_le {po : Bool} {O : Val → Bool} (V : NPVerifier po O)
    (cR dR : ℕ) (h₀ a env : Val) :
    ((witnessScanStep V cR dR).eval (.pair h₀ (.pair a env))).size ≤ a.size + 16 := by
  have hdrop : ∀ (k w : Val),
      ((PolyClocked.splitAtProg (po := po) (O := O)).eval (.pair k w)).snd.size ≤ w.size := by
    intro k w
    unfold PolyClocked.splitAtProg PolyClocked.splitAtRevProg
    simp only [PolyClocked.comp_eval, PolyClocked.mkPair_eval, PolyClocked.snd_eval,
      PolyClocked.foldListBounded_eval, Val.fst_pair, Val.snd_pair, PolyClocked.const_eval,
      PolyClocked.id_eval, PolyClocked.cond_eval, PolyClocked.evalBool, PolyClocked.isPair_eval,
      PolyClocked.fst_eval, Val.toBool_bit]
    have hf : ∀ (l : List Val) (acc : Val),
        (l.foldl (fun p _ => if p.snd.isPair then Val.pair (.pair p.snd.fst p.fst) p.snd.snd
          else p) acc).snd.size ≤ acc.snd.size := by
      intro l
      induction l with
      | nil => intro acc; exact le_refl _
      | cons _ tl ih =>
        intro acc; simp only [List.foldl_cons]; refine le_trans (ih _) ?_
        cases hr : acc.snd with
        | nil => simp [hr, Val.isPair]
        | bit _ => simp [hr, Val.isPair]
        | pair u v => simp only [hr, Val.isPair, ↓reduceIte, Val.snd_pair, Val.size]; omega
    simpa [Val.snd_pair] using hf (valToList k) (.pair .nil w)
  have hrw := hdrop ((PolyClocked.polyBoundProg cR dR (po := po) (O := O)).eval env) a.snd.fst.snd
  have h1 : a.fst.snd.size ≤ a.fst.size := a.fst.snd_size_le
  have h2 : a.snd.fst.snd.size ≤ a.snd.fst.size := a.snd.fst.snd_size_le
  have hsum : a.fst.size + a.snd.fst.size + a.snd.snd.fst.size + a.snd.snd.snd.fst.size ≤
      a.size + 4 := by
    cases a with
    | nil | bit _ => simp [Val.fst, Val.snd, Val.size]
    | pair a0 as1 =>
      cases as1 with
      | nil | bit _ => simp [Val.fst, Val.snd, Val.size]
      | pair a1 as2 =>
        cases as2 with
        | nil | bit _ => simp [Val.fst, Val.snd, Val.size]; omega
        | pair a2 as3 =>
          cases as3 with
          | nil | bit _ => simp [Val.fst, Val.snd, Val.size]; omega
          | pair a3 a4 => simp [Val.fst, Val.snd, Val.size]; omega
  unfold witnessScanStep
  simp only [PolyClocked.mkPair_eval, PolyClocked.comp_eval, PolyClocked.fst_eval,
    PolyClocked.snd_eval, PolyClocked.cond_eval, PolyClocked.evalBool, PolyClocked.andB_eval,
    PolyClocked.const_eval, Val.fst_pair, Val.snd_pair]
  split_ifs <;> (simp only [Val.size]; omega)

/-- Concrete `PolyClocked` scanner running `witnessScanStep` over `qs = Q(x)` and witness `w`,
returning `(wordToVal sVec, (natToVal cnt, .bit allOk))`. -/
private def witnessScanProg {po : Bool} {O : Val → Bool} (V : NPVerifier po O)
    (Q : PolyClocked po O) (cR dR : ℕ) : PolyClocked po O :=
  let initSt : PolyClocked po O :=
    PolyClocked.mkPair (Q.comp PolyClocked.fst)
      (PolyClocked.mkPair PolyClocked.snd
        (PolyClocked.mkPair (PolyClocked.const .nil)
          (PolyClocked.mkPair (PolyClocked.const .nil) (PolyClocked.const (.bit true)))))
  let stepWithX : PolyClocked po O :=
    (witnessScanStep V cR dR).comp
      (PolyClocked.mkPair PolyClocked.fst
        (PolyClocked.mkPair (PolyClocked.fst.comp PolyClocked.snd)
          (PolyClocked.fst.comp (PolyClocked.snd.comp PolyClocked.snd))))
  let foldP : PolyClocked po O :=
    PolyClocked.foldListAdditive initSt stepWithX 16 0 (by
      intro h₀ a env
      simp only [stepWithX, PolyClocked.comp_eval, PolyClocked.mkPair_eval, PolyClocked.fst_eval,
        PolyClocked.snd_eval, Val.fst_pair, Val.snd_pair, pow_zero, mul_one]
      exact witnessScanStep_size_le V cR dR h₀ a env.fst)
  let runP : PolyClocked po O :=
    foldP.comp (PolyClocked.mkPair (Q.comp PolyClocked.fst) PolyClocked.id)
  let tailSt := PolyClocked.snd.comp (PolyClocked.snd.comp runP)
  PolyClocked.mkPair (PolyClocked.reverseListProg.comp (PolyClocked.fst.comp tailSt))
    (PolyClocked.snd.comp tailSt)

/-- Pure functional specification of `witnessScanProg` on a query list `qs` and block witness `w`. -/
noncomputable def scanBlocks {po : Bool} {O : Val → Bool} (V : NPVerifier po O)
    (R : ℕ) : List Val → Word → Word × ℕ × Bool
  | [], _ => ([], 0, true)
  | q :: rest, w =>
    let b := w.headD false
    let blk := (w.drop 1).take R
    let remW := (w.drop 1).drop R
    let okHere := if b then V.ver.evalBool (.pair q (wordToVal (blk.take (V.witLen q)))) else true
    let (sRest, cRest, okRest) := scanBlocks V R rest remW
    (b :: sRest, (if b then 1 else 0) + cRest, okHere && okRest)

/-- Exact evaluation lemma linking `witnessScanProg` to `scanBlocks`. -/
private theorem witnessScanProg_eval {po : Bool} {O : Val → Bool} (V : NPVerifier po O)
    (Q : PolyClocked po O) (cR dR : ℕ) (x : Val) (w : Word) :
    let res := scanBlocks V (cR * (x.size + 1) ^ dR) (valToList (Q.eval x)) w
    (witnessScanProg V Q cR dR).eval (.pair x (wordToVal w)) =
      .pair (wordToVal res.1) (.pair (natToVal res.2.1) (.bit res.2.2)) := by
  let R := cR * (x.size + 1) ^ dR
  have hstep : ∀ (h₀ q : Val) (remQ : Val) (w0 : Word) (revS : Word) (cnt : ℕ) (ok : Bool),
      (witnessScanStep V cR dR).eval (.pair h₀ (.pair
        (.pair (.pair q remQ) (.pair (wordToVal w0)
          (.pair (wordToVal revS) (.pair (natToVal cnt) (.bit ok))))) x)) =
      let b := w0.headD false
      let blk := (w0.drop 1).take R
      let restW := (w0.drop 1).drop R
      let okHere := if b then V.ver.evalBool (.pair q (wordToVal (blk.take (V.witLen q)))) else true
      .pair remQ (.pair (wordToVal restW)
        (.pair (wordToVal (b :: revS))
          (.pair (natToVal ((if b then 1 else 0) + cnt)) (.bit (ok && okHere))))) := by
    intro h₀ q remQ w0 revS cnt ok
    unfold witnessScanStep
    simp only [PolyClocked.mkPair_eval, PolyClocked.comp_eval, PolyClocked.fst_eval,
      PolyClocked.snd_eval, PolyClocked.cond_eval, PolyClocked.evalBool, PolyClocked.andB_eval,
      PolyClocked.const_eval, PolyClocked.polyBoundProg_eval, Val.fst_pair, Val.snd_pair,
      Val.toBool_bit]
    cases w0 with
    | nil =>
      simp only [wordToVal, List.map_nil, listToVal, Val.fst, Val.snd, Val.toBool_nil,
        Bool.false_eq_true, ↓reduceIte, List.headD_nil, List.drop_nil, List.take_nil,
        Bool.and_true, zero_add]
      have hsp : (PolyClocked.splitAtProg (po := po) (O := O)).eval
          (.pair (natToVal R) .nil) = .pair .nil .nil := by
        simpa [wordToVal, listToVal] using
          PolyClocked.splitAtProg_eval_word (po := po) (O := O) R []
      rw [hsp]; simp only [Val.toBool_bit, Bool.and_true]; rfl
    | cons b wt =>
      have hf : (wordToVal (b :: wt)).fst = .bit b := rfl
      have hs : (wordToVal (b :: wt)).snd = wordToVal wt := rfl
      rw [hf, hs, Val.toBool_bit, PolyClocked.splitAtProg_eval_word, Val.fst_pair, Val.snd_pair,
        PolyClocked.splitAtProg_eval_word, Val.fst_pair]
      simp only [List.headD_cons, List.drop_succ_cons, List.drop_zero, NPVerifier.witLen]
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Val.toBool_bit, Bool.and_true, zero_add]
        rfl
      | true =>
        simp only [↓reduceIte, Val.toBool_bit]
        have hcnt : Val.pair .nil (natToVal cnt) = natToVal (1 + cnt) := by
          have : 1 + cnt = cnt + 1 := by omega
          rw [this]; rfl
        rw [hcnt]; rfl
  have hfold : ∀ (qs : Val) (w0 revS : Word) (cnt : ℕ) (ok : Bool),
      ((valToList qs).foldl
        (fun a h₀ => (witnessScanStep V cR dR).eval (.pair h₀ (.pair a x)))
        (.pair qs (.pair (wordToVal w0)
          (.pair (wordToVal revS) (.pair (natToVal cnt) (.bit ok)))))).snd.snd =
      let res := scanBlocks V R (valToList qs) w0
      .pair (wordToVal (res.1.reverse ++ revS))
        (.pair (natToVal (res.2.1 + cnt)) (.bit (ok && res.2.2))) := by
    intro qs
    induction qs with
    | nil | bit _ =>
      intro w0 revS cnt ok
      simp [valToList, scanBlocks]
    | pair q remQ _ ih =>
      intro w0 revS cnt ok
      simp only [valToList, List.foldl_cons, scanBlocks]
      rw [hstep q q remQ w0 revS cnt ok]
      dsimp only
      rw [ih]
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
      congr 2
      · congr 1
        dsimp only [R]
        have hadd : ∀ a b c : ℕ, a + (b + c) = (b + a) + c := fun a b c => by omega
        exact hadd _ _ _
      · congr 1; exact Bool.and_assoc _ _ _
  unfold witnessScanProg
  simp only [PolyClocked.mkPair_eval, PolyClocked.comp_eval, PolyClocked.fst_eval,
    PolyClocked.snd_eval, PolyClocked.foldListAdditive_eval, PolyClocked.id_eval,
    PolyClocked.const_eval, Val.fst_pair, Val.snd_pair]
  have h0 := hfold (Q.eval x) w [] 0 true
  have hnil : wordToVal [] = .nil := rfl
  have hzero : natToVal 0 = .nil := rfl
  rw [hnil, hzero] at h0
  simp only [List.append_nil, add_zero, Bool.true_and] at h0
  rw [h0, Val.fst_pair, Val.snd_pair]
  unfold wordToVal
  rw [PolyClocked.reverseListProg_eval, ← List.map_reverse, List.reverse_reverse]

/-- Exact properties of `scanBlocks`: length, soundness of `allOk`, and completeness via witness
assembly. -/
private theorem scanBlocks_length {po : Bool} {O : Val → Bool} (V : NPVerifier po O)
    (R : ℕ) (qs : List Val) (w : Word) :
    (scanBlocks V R qs w).1.length = qs.length := by
  induction qs generalizing w with
  | nil => rfl
  | cons q rest ih => simp [scanBlocks, ih]

/-- Count of `true` bits in `(scanBlocks V R qs w).1` equals `(scanBlocks V R qs w).2.1`. -/
private theorem scanBlocks_count {po : Bool} {O : Val → Bool} (V : NPVerifier po O)
    (R : ℕ) (qs : List Val) (w : Word) :
    (scanBlocks V R qs w).1.count true = (scanBlocks V R qs w).2.1 := by
  induction qs generalizing w with
  | nil => rfl
  | cons q rest ih =>
    simp only [scanBlocks, List.count_cons, beq_iff_eq, ih]
    cases w.headD false <;> simp [Nat.add_comm]

/-- Soundness of `scanBlocks`: if `allOk = true` and `w` has length `≥ qs.length * (R + 1)` with
`∀ q ∈ qs, V.witLen q ≤ R`, then every selected index `i` satisfies `A (qs[i]) = true`. -/
private theorem scanBlocks_sound {po : Bool} {O : Val → Bool} {A : Val → Bool}
    (V : NPVerifier po O)
    (hV : ∀ y, A y = true ↔ ∃ u : Word, u.length = V.witLen y ∧ V.ver.evalBool (.pair y (wordToVal u)) = true)
    (R : ℕ) (qs : List Val) (w : Word)
    (hR : ∀ q ∈ qs, V.witLen q ≤ R)
    (hwLen : qs.length * (R + 1) ≤ w.length)
    (hOk : (scanBlocks V R qs w).2.2 = true) :
    ∀ i (hi : i < qs.length), (scanBlocks V R qs w).1.getD i false = true →
      A (qs[i]'hi) = true := by
  induction qs generalizing w with
  | nil => intro i hi; simp at hi
  | cons q rest ih =>
    intro i hi hsel
    simp only [scanBlocks, Bool.and_eq_true] at hOk
    have hqR : V.witLen q ≤ R := hR q (by simp)
    have hrestR : ∀ q' ∈ rest, V.witLen q' ≤ R := fun q' hq' => hR q' (by simp [hq'])
    have hwDrop : rest.length * (R + 1) ≤ ((w.drop 1).drop R).length := by
      simp only [List.length_drop, List.length_cons, Nat.succ_mul] at hwLen ⊢; omega
    cases i with
    | zero =>
      simp only [scanBlocks, List.getD_cons_zero] at hsel
      have hver : V.ver.evalBool (.pair q (wordToVal (((w.drop 1).take R).take (V.witLen q)))) = true := by
        have h1 := hOk.1
        rw [hsel] at h1
        exact h1
      have hulen : (((w.drop 1).take R).take (V.witLen q)).length = V.witLen q := by
        simp only [List.length_take, List.length_drop, List.length_cons, Nat.succ_mul] at hwLen ⊢
        omega
      exact (hV q).mpr ⟨_, hulen, hver⟩
    | succ j =>
      simp only [scanBlocks, List.getD_cons_succ] at hsel
      exact ih ((w.drop 1).drop R) hrestR hwDrop hOk.2 j (by simpa using hi) hsel

/-- Completeness of `scanBlocks`: for any valid subset `s` of `{i < qs.length | A qs[i] = true}`,
there exists a witness word `w` of exact length `qs.length * (R + 1)` with `scanBlocks V R qs w =
(s, s.count true, true)`. -/
private theorem scanBlocks_complete {po : Bool} {O : Val → Bool} {A : Val → Bool}
    (V : NPVerifier po O)
    (hV : ∀ y, A y = true ↔ ∃ u : Word, u.length = V.witLen y ∧ V.ver.evalBool (.pair y (wordToVal u)) = true)
    (R : ℕ) (qs : List Val) (s : Word)
    (hR : ∀ q ∈ qs, V.witLen q ≤ R)
    (hlen : s.length = qs.length)
    (hsub : ∀ i (hi : i < qs.length), s.getD i false = true → A (qs[i]'hi) = true) :
    ∃ w : Word, w.length = qs.length * (R + 1) ∧
      scanBlocks V R qs w = (s, s.count true, true) := by
  induction qs generalizing s with
  | nil =>
    have hs : s = [] := List.eq_nil_of_length_eq_zero hlen
    subst hs; exact ⟨[], by simp, rfl⟩
  | cons q rest ih =>
    cases s with
    | nil => simp at hlen
    | cons b bs =>
      have hqR : V.witLen q ≤ R := hR q (by simp)
      have hsub' : ∀ i (hi : i < rest.length), bs.getD i false = true → A (rest[i]'hi) = true := by
        intro i hi hbs
        have h1 : (b :: bs).getD (i + 1) false = true := by simpa [List.getD_cons_succ] using hbs
        exact hsub (i + 1) (Nat.succ_lt_succ hi) h1
      obtain ⟨wRest, hwRestLen, hScanRest⟩ := ih bs
        (fun q' hq' => hR q' (by simp [hq'])) (by simpa using hlen) hsub'
      cases hb : b with
      | false =>
        refine ⟨false :: (List.replicate R false ++ wRest), ?_, ?_⟩
        · simp only [List.length_cons, List.length_append, List.length_replicate, hwRestLen,
            Nat.succ_mul]; omega
        · have hrepLen : (List.replicate R false).length = R := List.length_replicate
          simp only [scanBlocks, List.headD_cons, List.drop_succ_cons, List.drop_zero,
            List.drop_left' hrepLen, hScanRest, Bool.false_eq_true, ↓reduceIte, Bool.true_and,
            zero_add, List.count_cons, beq_iff_eq, add_zero]
      | true =>
        have h0 : (b :: bs).getD 0 false = true := by simp [hb]
        have hAq : A q = true := hsub 0 (Nat.zero_lt_succ _) h0
        obtain ⟨u, huLen, huAcc⟩ := (hV q).mp hAq
        let blk := u ++ List.replicate (R - V.witLen q) false
        have hblkLen : blk.length = R := by simp [blk, huLen]; omega
        refine ⟨true :: (blk ++ wRest), ?_, ?_⟩
        · simp only [List.length_cons, List.length_append, hblkLen, hwRestLen, Nat.succ_mul]; omega
        · simp only [scanBlocks, List.headD_cons, List.drop_succ_cons, List.drop_zero,
            List.take_left' hblkLen, List.drop_left' hblkLen, hScanRest, ↓reduceIte, Bool.and_true]
          have htakeU : blk.take (V.witLen q) = u := List.take_left' huLen
          simp only [htakeU, huAcc, List.count_cons, beq_iff_eq, ↓reduceIte]
          congr 2; omega

/-- **Census-Threshold Membership (`thresh_inNPRel`):**
For any `A ∈ NP` and `PolyClocked` query generator `Q`, the threshold language `Thresh_A(x, k)`
lies in `NP`. -/
theorem thresh_inNPRel {po : Bool} {O : Val → Bool} {A : Val → Bool}
    (hA : InNPRel po O A) (Q : PolyClocked po O) :
    InNPRel po O (threshLang A Q) := by
  obtain ⟨V, hV⟩ := hA
  obtain ⟨cQ, dQ, hQsz⟩ := Q.eval_size_le
  let cR := V.cr * (cQ + 1) ^ V.dr
  let dR := dQ * V.dr
  let scanP : PolyClocked po O := (witnessScanProg V Q cR dR).comp
    (PolyClocked.mkPair (PolyClocked.fst.comp PolyClocked.fst) PolyClocked.snd)
  let verP : PolyClocked po O :=
    PolyClocked.andB (PolyClocked.snd.comp (PolyClocked.snd.comp scanP))
      (PolyClocked.leUnaryProg.comp (PolyClocked.mkPair (PolyClocked.snd.comp PolyClocked.fst)
        (PolyClocked.fst.comp (PolyClocked.snd.comp scanP))))
  let VT : NPVerifier po O := ⟨verP, cQ * (cR + 1), dQ + dR⟩
  refine ⟨VT, fun p => ?_⟩
  let x := p.fst
  let k := valToNat p.snd
  let qs := valToList (Q.eval x)
  let R := cR * (x.size + 1) ^ dR
  have hxSz : x.size ≤ p.size := p.fst_size_le
  have hQle : qs.length ≤ cQ * (x.size + 1) ^ dQ :=
    le_trans (Nat.le_of_lt (valToList_length_lt_size (Q.eval x))) (hQsz x)
  have hRle : ∀ q ∈ qs, V.witLen q ≤ R := by
    intro q hq
    have hqsz : q.size ≤ cQ * (x.size + 1) ^ dQ :=
      le_trans (Nat.le_of_lt (mem_valToList_size_lt hq)) (hQsz x)
    have hbase : q.size + 1 ≤ (cQ + 1) * (x.size + 1) ^ dQ := by
      have : 1 ≤ (x.size + 1) ^ dQ := Nat.one_le_pow dQ (x.size + 1) (by omega)
      rw [Nat.add_mul, one_mul]; omega
    calc V.witLen q = V.cr * (q.size + 1) ^ V.dr := rfl
      _ ≤ V.cr * ((cQ + 1) * (x.size + 1) ^ dQ) ^ V.dr :=
          Nat.mul_le_mul_left V.cr (Nat.pow_le_pow_left hbase V.dr)
      _ = V.cr * ((cQ + 1) ^ V.dr * ((x.size + 1) ^ dQ) ^ V.dr) := by rw [Nat.mul_pow]
      _ = R := by rw [← Nat.pow_mul]; dsimp only [R, cR, dR]; ring
  have hWlen : qs.length * (R + 1) ≤ VT.witLen p := by
    have h1 : cQ * (x.size + 1) ^ dQ ≤ cQ * (p.size + 1) ^ dQ :=
      Nat.mul_le_mul_left cQ (Nat.pow_le_pow_left (by omega) dQ)
    have h2 : R + 1 ≤ (cR + 1) * (p.size + 1) ^ dR := by
      have hpos : 1 ≤ (p.size + 1) ^ dR := Nat.one_le_pow dR (p.size + 1) (by omega)
      have hR' : R ≤ cR * (p.size + 1) ^ dR :=
        Nat.mul_le_mul_left cR (Nat.pow_le_pow_left (by omega) dR)
      rw [Nat.add_mul, one_mul]; omega
    calc qs.length * (R + 1)
        ≤ (cQ * (p.size + 1) ^ dQ) * ((cR + 1) * (p.size + 1) ^ dR) :=
          Nat.mul_le_mul (le_trans hQle h1) h2
      _ = VT.witLen p := by simp only [VT, NPVerifier.witLen, Nat.pow_add]; ring
  have hVerEval : ∀ w : Word,
      VT.ver.evalBool (.pair p (wordToVal w)) =
        ((scanBlocks V R qs w).2.2 && decide (k ≤ (scanBlocks V R qs w).2.1)) := by
    intro w
    have hle_eq : (PolyClocked.leUnaryProg (po := po) (O := O)).eval
        (.pair p.snd (natToVal (scanBlocks V R qs w).2.1)) =
        .bit (decide (k ≤ (scanBlocks V R qs w).2.1)) := by
      -- Note `leUnaryProg` only inspects `valToList p.snd` (whose length is `valToNat p.snd = k`)!
      unfold PolyClocked.leUnaryProg
      simp only [PolyClocked.comp_eval, PolyClocked.fst_eval, PolyClocked.foldListBounded_eval,
        Val.fst_pair, Val.snd_pair, PolyClocked.mkPair_eval, PolyClocked.const_eval,
        PolyClocked.id_eval, PolyClocked.cond_eval, PolyClocked.evalBool, PolyClocked.isPair_eval,
        PolyClocked.snd_eval, Val.toBool_bit]
      have hf : ∀ (l : List Val) (n : ℕ) (ok : Bool),
          (l.foldl (fun (acc : Val) _ => if acc.snd.isPair then Val.pair acc.fst acc.snd.snd
            else Val.pair (.bit false) .nil) (.pair (.bit ok) (natToVal n))).fst =
          .bit (ok && decide (l.length ≤ n)) := by
        intro l
        induction l with
        | nil => intro n ok; simp
        | cons _ tl ih =>
          intro n ok; simp only [List.foldl_cons, List.length_cons]
          cases n with
          | zero =>
            change (tl.foldl (fun (acc : Val) _ => if acc.snd.isPair then Val.pair acc.fst acc.snd.snd
              else Val.pair (.bit false) .nil) (.pair (.bit false) (natToVal 0))).fst = _
            rw [ih 0 false]; simp
          | succ m =>
            change (tl.foldl (fun (acc : Val) _ => if acc.snd.isPair then Val.pair acc.fst acc.snd.snd
              else Val.pair (.bit false) .nil) (.pair (.bit ok) (natToVal m))).fst = _
            rw [ih m ok]
            have : decide (tl.length ≤ m) = decide (tl.length + 1 ≤ m + 1) := by
              apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega
            rw [this]
      simpa [k, valToList_length] using hf (valToList p.snd) (scanBlocks V R qs w).2.1 true
    have hws := witnessScanProg_eval V Q cR dR p.fst w
    change (witnessScanProg V Q cR dR).eval (p.fst.pair (wordToVal w)) =
      Val.pair (wordToVal (scanBlocks V R qs w).1)
        (Val.pair (natToVal (scanBlocks V R qs w).2.1) (.bit (scanBlocks V R qs w).2.2)) at hws
    simp only [VT, verP, scanP, PolyClocked.evalBool, PolyClocked.andB_eval, PolyClocked.comp_eval,
      PolyClocked.mkPair_eval, PolyClocked.fst_eval, PolyClocked.snd_eval, Val.fst_pair,
      Val.snd_pair, hws, hle_eq, Val.toBool_bit]
  simp only [threshLang, decide_eq_true_eq]
  constructor
  · intro hk
    let s := qs.map A
    have hslen : s.length = qs.length := List.length_map ..
    have hscnt : s.count true = qs.countP A := count_map_eq_countP A qs
    have hssub : ∀ i (hi : i < qs.length), s.getD i false = true → A (qs[i]'hi) = true := by
      intro i hi hs
      have hget : s.getD i false = A (qs[i]'hi) := by
        simp [s, List.getD, List.getElem?_eq_getElem (show i < (qs.map A).length by simp; exact hi)]
      rw [← hget]; exact hs
    obtain ⟨w₀, hw₀Len, hw₀Scan⟩ := scanBlocks_complete V hV R qs s hRle hslen hssub
    let w := w₀ ++ List.replicate (VT.witLen p - w₀.length) false
    have hwScan : scanBlocks V R qs w = scanBlocks V R qs w₀ := by
      have hpref : ∀ (l : List Val) (u pad : Word), l.length * (R + 1) ≤ u.length →
          scanBlocks V R l (u ++ pad) = scanBlocks V R l u := by
        intro l
        induction l with
        | nil => intro _ _ _; rfl
        | cons q r ihr =>
          intro u pad hu
          cases u with
          | nil => simp only [List.length_nil, List.length_cons, Nat.succ_mul] at hu; omega
          | cons b ut =>
            have hRle_ut : R ≤ ut.length := by
              simp only [List.length_cons, Nat.succ_mul] at hu; omega
            have hrest : r.length * (R + 1) ≤ (ut.drop R).length := by
              simp only [List.length_drop, List.length_cons, Nat.succ_mul] at hu ⊢; omega
            simp only [scanBlocks, List.cons_append, List.headD_cons, List.drop_succ_cons,
              List.drop_zero, List.take_append_of_le_length hRle_ut,
              List.drop_append_of_le_length hRle_ut, ihr (ut.drop R) pad hrest]
            rfl
      exact hpref qs w₀ _ (by omega)
    refine ⟨w, by simp [w]; omega, ?_⟩
    rw [hVerEval w, hwScan, hw₀Scan, hscnt]
    simp only [Bool.true_and, decide_eq_true_eq]
    exact hk
  · rintro ⟨w, hwLen, hacc⟩
    rw [hVerEval w, Bool.and_eq_true, decide_eq_true_eq] at hacc
    have hsub := scanBlocks_sound V hV R qs w hRle (by omega) hacc.1
    have hle_cnt : (scanBlocks V R qs w).1.count true ≤ qs.countP A :=
      count_le_countP_of_sub A qs (scanBlocks V R qs w).1 (scanBlocks_length V R qs w) hsub
    rw [scanBlocks_count] at hle_cnt
    exact le_trans hacc.2 hle_cnt

/-- Unrelativized Census-Threshold Membership (`thresh_inNP`). -/
theorem thresh_inNP {A : Val → Bool} (hA : InNP A) (Q : PurePoly) :
    InNP (threshLang A Q) :=
  thresh_inNPRel hA Q

/-- The Wagner–BHW `2m + 1` interleaved predicate `Z_j(x)` for a `ParallelQueryMachine M` with
oracle `A`:
- for odd `j = 2k - 1`: `Z_j(x) ↔ c* ≥ k` (`U_k`),
- for even `j = 2k`: `Z_j(x) ↔ c* ≥ k + 1 ∨ (∃ S ⊆ A, |S| = k ∧ E(x, S) = true)` (`U_{k+1} ∨ V_k`). -/
noncomputable def bhwInterleavedPred {po : Bool} {O : Val → Bool}
    (M : ParallelQueryMachine po O) (A : Val → Bool) (x : Val) (j : ℕ) : Bool :=
  let qs := valToList (M.queries.eval x)
  let cStar := qs.countP A
  if j % 2 = 1 then
    decide (j / 2 + 1 ≤ cStar)
  else
    decide (j / 2 + 1 ≤ cStar) ||
      decide (j / 2 = cStar ∧ M.eval A x = true)

/-- **Monotonicity and Exactness of `bhwInterleavedPred` (`bhw_Z_exact`):**
For `c* = qs.countP A`:
- `j < 2 * c* → Z_j(x) = true`,
- `j = 2 * c* → Z_j(x) = M.eval A x`,
- `j > 2 * c* → Z_j(x) = false`. -/
theorem bhw_Z_exact {po : Bool} {O : Val → Bool}
    (M : ParallelQueryMachine po O) (A : Val → Bool) (x : Val) (j : ℕ) :
    let cStar := (valToList (M.queries.eval x)).countP A
    (j < 2 * cStar → bhwInterleavedPred M A x j = true) ∧
    (j = 2 * cStar → bhwInterleavedPred M A x j = M.eval A x) ∧
    (2 * cStar < j → bhwInterleavedPred M A x j = false) := by
  dsimp only [bhwInterleavedPred]
  refine ⟨?_, ?_, ?_⟩
  · intro hlt
    split_ifs with hodd
    · exact decide_eq_true (by omega)
    · simp only [Bool.or_eq_true, decide_eq_true_eq]; exact Or.inl (by omega)
  · intro heq
    subst heq
    have hmod : (2 * (valToList (M.queries.eval x)).countP A) % 2 ≠ 1 := by omega
    simp only [hmod, ↓reduceIte]
    have hdiv : (2 * (valToList (M.queries.eval x)).countP A) / 2 =
        (valToList (M.queries.eval x)).countP A := by omega
    rw [hdiv]
    have hnot : ¬((valToList (M.queries.eval x)).countP A + 1 ≤
        (valToList (M.queries.eval x)).countP A) := by omega
    simp only [decide_eq_false hnot, Bool.false_or, true_and]
    cases M.eval A x <;> rfl
  · intro hgt
    split_ifs with hodd
    · exact decide_eq_false (by omega)
    · simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_and]
      exact ⟨by omega, fun heq _ => by omega⟩

/-- Exact count of `true` entries among `Z₀, ..., Z_{2m}` equals `2 * c* + [M.eval A x]`, hence is
odd iff `M.eval A x = true`! -/
theorem bhw_Z_odd_count_iff {po : Bool} {O : Val → Bool}
    (M : ParallelQueryMachine po O) (A : Val → Bool) (x : Val) :
    Odd ((List.range (2 * (valToList (M.queries.eval x)).length + 1)).countP
      (bhwInterleavedPred M A x)) ↔ M.eval A x = true := by
  let qs := valToList (M.queries.eval x)
  let m := qs.length
  let cStar := qs.countP A
  have hcLe : cStar ≤ m := List.countP_le_length
  have hcount : ∀ n : ℕ, 2 * cStar < n →
      (List.range n).countP (bhwInterleavedPred M A x) =
        2 * cStar + (if M.eval A x then 1 else 0) := by
    intro n hn
    -- Split `List.range n` at `2 * cStar`, then `2 * cStar + 1`.
    have h1 : ∀ k : ℕ, k ≤ 2 * cStar → (List.range k).countP (bhwInterleavedPred M A x) = k := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ r ihr =>
        intro hr
        rw [List.range_succ, List.countP_append, ihr (by omega)]
        have ht : bhwInterleavedPred M A x r = true :=
          (bhw_Z_exact M A x r).1 (by dsimp only [cStar, qs] at hr; omega)
        simp [ht]
    have h2 : ∀ d : ℕ, (List.range (2 * cStar + 1 + d)).countP (bhwInterleavedPred M A x) =
        2 * cStar + (if M.eval A x then 1 else 0) := by
      intro d
      induction d with
      | zero =>
        rw [add_zero, List.range_succ, List.countP_append, h1 (2 * cStar) (le_refl _)]
        have heq : bhwInterleavedPred M A x (2 * cStar) = M.eval A x := (bhw_Z_exact M A x (2 * cStar)).2.1 rfl
        simp [heq]
      | succ t iht =>
        have hsucc : 2 * cStar + 1 + (t + 1) = (2 * cStar + 1 + t) + 1 := by omega
        rw [hsucc, List.range_succ, List.countP_append, iht]
        have hf : bhwInterleavedPred M A x (2 * cStar + 1 + t) = false :=
          (bhw_Z_exact M A x _).2.2 (by dsimp only [cStar, qs]; omega)
        simp [hf]
    have hsplit : n = 2 * cStar + 1 + (n - (2 * cStar + 1)) := by omega
    rw [hsplit]
    exact h2 _
  have hlt : 2 * cStar < 2 * m + 1 := by omega
  change Odd ((List.range (2 * m + 1)).countP (bhwInterleavedPred M A x)) ↔ _
  rw [hcount (2 * m + 1) hlt]
  cases M.eval A x with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero, iff_false, Nat.not_odd_iff_even]
    exact ⟨cStar, by omega⟩
  | true =>
    simp only [↓reduceIte, iff_true]
    exact ⟨cStar, rfl⟩

/-- `PolyClocked` generator emitting `[.pair x (natToVal 0), ..., .pair x (natToVal (2 * m))]`
where `m = (valToList (Q.eval x)).length`. -/
private def bhwRangeQueriesProg {po : Bool} {O : Val → Bool}
    (Q : PolyClocked po O) : PolyClocked po O :=
  -- Fold over `2 * m + 1` steps maintaining `(curIdx, revList)`, then reverse `revList`.
  let lenQ := PolyClocked.foldListAdditive (PolyClocked.const .nil)
    (PolyClocked.mkPair (PolyClocked.const .nil) (PolyClocked.fst.comp PolyClocked.snd)) 2 0 (by
      intro _ a _
      simp only [PolyClocked.mkPair_eval, PolyClocked.const_eval, PolyClocked.comp_eval,
        PolyClocked.fst_eval, PolyClocked.snd_eval, Val.fst_pair, Val.snd_pair, Val.size,
        pow_zero, mul_one]; omega)
  let twoM1 : PolyClocked po O :=
    PolyClocked.mkPair (PolyClocked.const .nil)
      (PolyClocked.addUnaryProg.comp (PolyClocked.mkPair
        (lenQ.comp (PolyClocked.mkPair Q (PolyClocked.const .nil)))
        (lenQ.comp (PolyClocked.mkPair Q (PolyClocked.const .nil)))))
  let buildStep : PolyClocked po O :=
    let curIdx := PolyClocked.fst.comp (PolyClocked.fst.comp PolyClocked.snd)
    let revL := PolyClocked.snd.comp (PolyClocked.fst.comp PolyClocked.snd)
    let envX := PolyClocked.snd.comp PolyClocked.snd
    PolyClocked.mkPair (PolyClocked.mkPair (PolyClocked.const .nil) curIdx)
      (PolyClocked.mkPair (PolyClocked.mkPair envX curIdx) revL)
  let buildFold : PolyClocked po O :=
    PolyClocked.foldListPoly
      (PolyClocked.mkPair (PolyClocked.const .nil) (PolyClocked.const .nil))
      buildStep (by
        refine ⟨8, 2, fun inp pref hpref => ?_⟩
        have hN : 1 ≤ inp.size + 1 := by omega
        have hinv : ∀ (l : List Val) (k : ℕ) (acc : Val),
            (l.foldl (fun a _ => Val.pair (.pair .nil a.fst) (.pair (.pair inp.snd a.fst) a.snd))
              (.pair (natToVal k) acc)).size ≤
            acc.size + (2 * k + 2) + l.length * (inp.size + 2 * (k + l.length) + 6) := by
          intro l
          induction l with
          | nil => intro k acc; simp [Val.size, natToVal_size]; omega
          | cons _ tl ih =>
            intro k acc
            simp only [List.foldl_cons, List.length_cons]
            have h1 := ih (k + 1) (.pair (.pair inp.snd (natToVal k)) acc)
            have hsnd : inp.snd.size ≤ inp.size := inp.snd_size_le
            simp only [natToVal, Val.fst_pair, Val.snd_pair, Val.size, natToVal_size] at h1 ⊢
            nlinarith
        have hpl : pref.length ≤ inp.size :=
          le_trans hpref.length_le (le_trans (Nat.le_of_lt (valToList_length_lt_size inp.fst))
            inp.fst_size_le)
        simp only [buildStep, PolyClocked.mkPair_eval, PolyClocked.const_eval, PolyClocked.comp_eval,
          PolyClocked.fst_eval, PolyClocked.snd_eval, Val.fst_pair, Val.snd_pair]
        have h0 := hinv pref 0 .nil
        simp only [natToVal, Val.size, mul_zero, zero_add] at h0
        nlinarith)
  PolyClocked.reverseListProg.comp (PolyClocked.snd.comp
    (buildFold.comp (PolyClocked.mkPair twoM1 PolyClocked.id)))

/-- Evaluation law for `bhwRangeQueriesProg`. -/
private theorem bhwRangeQueriesProg_eval {po : Bool} {O : Val → Bool}
    (Q : PolyClocked po O) (x : Val) :
    valToList ((bhwRangeQueriesProg Q).eval x) =
      (List.range (2 * (valToList (Q.eval x)).length + 1)).map (fun j => Val.pair x (natToVal j)) := by
  unfold bhwRangeQueriesProg
  simp only [PolyClocked.comp_eval, PolyClocked.snd_eval, PolyClocked.mkPair_eval,
    PolyClocked.id_eval, PolyClocked.const_eval, PolyClocked.foldListPoly_eval,
    PolyClocked.foldListAdditive_eval, Val.fst_pair, Val.snd_pair, PolyClocked.fst_eval]
  have hlen : ∀ (l : List Val) (n : ℕ),
      l.foldl (fun a _ => Val.pair .nil a) (natToVal n) = natToVal (l.length + n) := by
    intro l; induction l with
    | nil => intro n; simp
    | cons _ tl ih =>
      intro n; simp only [List.foldl_cons, List.length_cons]
      have h1 := ih (n + 1)
      have : tl.length + (n + 1) = tl.length + 1 + n := by omega
      rw [this] at h1; exact h1
  have hlen0 : (valToList (Q.eval x)).foldl (fun a _ => Val.pair .nil a) .nil =
      natToVal (valToList (Q.eval x)).length := by
    simpa [natToVal] using hlen (valToList (Q.eval x)) 0
  rw [hlen0, PolyClocked.addUnaryProg_eval]
  have h2m : Val.pair .nil (natToVal ((valToList (Q.eval x)).length + (valToList (Q.eval x)).length)) =
      natToVal (2 * (valToList (Q.eval x)).length + 1) := by
    have : 2 * (valToList (Q.eval x)).length + 1 =
        (valToList (Q.eval x)).length + (valToList (Q.eval x)).length + 1 := by omega
    rw [this]; rfl
  rw [h2m]
  have hbuild : ∀ (n k : ℕ) (acc : List Val),
      ((valToList (natToVal n)).foldl
        (fun a _ => Val.pair (.pair .nil a.fst) (.pair (.pair x a.fst) a.snd))
        (.pair (natToVal k) (listToVal acc))).snd =
      listToVal (((List.range n).map (fun j => Val.pair x (natToVal (k + j)))).reverse ++ acc) := by
    intro n
    induction n with
    | zero => intro k acc; simp [natToVal, valToList]
    | succ r ih =>
      intro k acc
      simp only [natToVal, valToList, List.foldl_cons, Val.fst_pair, Val.snd_pair]
      change ((valToList (natToVal r)).foldl _
        (Val.pair (natToVal (k + 1)) (listToVal (Val.pair x (natToVal k) :: acc)))).snd = _
      rw [ih (k + 1) (Val.pair x (natToVal k) :: acc)]
      congr 1
      have hrange : (List.range (r + 1)).map (fun j => Val.pair x (natToVal (k + j))) =
          Val.pair x (natToVal k) :: (List.range r).map (fun j => Val.pair x (natToVal (k + 1 + j))) := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        congr 1; apply List.map_congr_left; intro j _
        simp only [Function.comp]
        congr 2; omega
      rw [hrange, List.reverse_cons, List.append_assoc, List.singleton_append]
  have hb0 := hbuild (2 * (valToList (Q.eval x)).length + 1) 0 []
  have hnil0 : natToVal 0 = .nil := rfl
  have hnilL : listToVal [] = .nil := rfl
  rw [hnil0, hnilL] at hb0
  simp only [zero_add, List.append_nil] at hb0
  rw [hb0, PolyClocked.reverseListProg_eval, valToList_listToVal, List.reverse_reverse]

/-- **Wagner–BHW Interleaved `NP` Language (`bhw_Z_inNPRel`):**
`ZLang (.pair x (natToVal j)) := bhwInterleavedPred M A x j` lies in `NP`. -/
theorem bhw_Z_inNPRel {po : Bool} {O : Val → Bool} {A : Val → Bool}
    (hA : InNPRel po O A) (M : ParallelQueryMachine po O) :
    InNPRel po O (fun p => bhwInterleavedPred M A p.fst (valToNat p.snd)) := by
  obtain ⟨V, hV⟩ := hA
  obtain ⟨cQ, dQ, hQsz⟩ := M.queries.eval_size_le
  let cR := V.cr * (cQ + 1) ^ V.dr
  let dR := dQ * V.dr
  let scanP : PolyClocked po O := (witnessScanProg V M.queries cR dR).comp
    (PolyClocked.mkPair (PolyClocked.fst.comp PolyClocked.fst) PolyClocked.snd)
  let sVecP : PolyClocked po O := PolyClocked.fst.comp scanP
  let cntP : PolyClocked po O := PolyClocked.fst.comp (PolyClocked.snd.comp scanP)
  let okP : PolyClocked po O := PolyClocked.snd.comp (PolyClocked.snd.comp scanP)
  let dmP : PolyClocked po O :=
    (PolyClocked.divMod2UnaryProg (po := po) (O := O)).comp (PolyClocked.snd.comp PolyClocked.fst)
  let halfJ : PolyClocked po O := PolyClocked.fst.comp dmP
  let isOddJ : PolyClocked po O := PolyClocked.snd.comp dmP
  let halfPlus1 : PolyClocked po O := PolyClocked.mkPair (PolyClocked.const .nil) halfJ
  let geSucc : PolyClocked po O :=
    (PolyClocked.leUnaryProg (po := po) (O := O)).comp (PolyClocked.mkPair halfPlus1 cntP)
  let eqHalf : PolyClocked po O := PolyClocked.eqVal cntP halfJ
  let evalE : PolyClocked po O :=
    M.post.comp (PolyClocked.mkPair (PolyClocked.fst.comp PolyClocked.fst) sVecP)
  let verZ : PolyClocked po O :=
    PolyClocked.andB okP
      (PolyClocked.cond isOddJ geSucc (PolyClocked.orB geSucc (PolyClocked.andB eqHalf evalE)))
  let VZ : NPVerifier po O := ⟨verZ, cQ * (cR + 1), dQ + dR⟩
  refine ⟨VZ, fun p => ?_⟩
  let x := p.fst
  let j := valToNat p.snd
  let qs := valToList (M.queries.eval x)
  let cStar := qs.countP A
  let R := cR * (x.size + 1) ^ dR
  have hxSz : x.size ≤ p.size := p.fst_size_le
  have hQle : qs.length ≤ cQ * (x.size + 1) ^ dQ :=
    le_trans (Nat.le_of_lt (valToList_length_lt_size (M.queries.eval x))) (hQsz x)
  have hRle : ∀ q ∈ qs, V.witLen q ≤ R := by
    intro q hq
    have hqsz : q.size ≤ cQ * (x.size + 1) ^ dQ :=
      le_trans (Nat.le_of_lt (mem_valToList_size_lt hq)) (hQsz x)
    have hbase : q.size + 1 ≤ (cQ + 1) * (x.size + 1) ^ dQ := by
      have : 1 ≤ (x.size + 1) ^ dQ := Nat.one_le_pow dQ (x.size + 1) (by omega)
      rw [Nat.add_mul, one_mul]; omega
    calc V.witLen q = V.cr * (q.size + 1) ^ V.dr := rfl
      _ ≤ V.cr * ((cQ + 1) * (x.size + 1) ^ dQ) ^ V.dr :=
          Nat.mul_le_mul_left V.cr (Nat.pow_le_pow_left hbase V.dr)
      _ = V.cr * ((cQ + 1) ^ V.dr * ((x.size + 1) ^ dQ) ^ V.dr) := by rw [Nat.mul_pow]
      _ = R := by rw [← Nat.pow_mul]; dsimp only [R, cR, dR]; ring
  have hWlen : qs.length * (R + 1) ≤ VZ.witLen p := by
    have h1 : cQ * (x.size + 1) ^ dQ ≤ cQ * (p.size + 1) ^ dQ :=
      Nat.mul_le_mul_left cQ (Nat.pow_le_pow_left (by omega) dQ)
    have h2 : R + 1 ≤ (cR + 1) * (p.size + 1) ^ dR := by
      have hpos : 1 ≤ (p.size + 1) ^ dR := Nat.one_le_pow dR (p.size + 1) (by omega)
      have hR' : R ≤ cR * (p.size + 1) ^ dR :=
        Nat.mul_le_mul_left cR (Nat.pow_le_pow_left (by omega) dR)
      rw [Nat.add_mul, one_mul]; omega
    calc qs.length * (R + 1)
        ≤ (cQ * (p.size + 1) ^ dQ) * ((cR + 1) * (p.size + 1) ^ dR) :=
          Nat.mul_le_mul (le_trans hQle h1) h2
      _ = VZ.witLen p := by simp only [VZ, NPVerifier.witLen, Nat.pow_add]; ring
  -- Helper: `divMod2UnaryProg` on arbitrary `v` depends only on `valToNat v`!
  have hdm : (PolyClocked.divMod2UnaryProg (po := po) (O := O)).eval p.snd =
      .pair (natToVal (j / 2)) (.bit (decide (j % 2 = 1))) := by
    unfold PolyClocked.divMod2UnaryProg
    simp only [PolyClocked.comp_eval, PolyClocked.mkPair_eval, PolyClocked.id_eval,
      PolyClocked.const_eval, PolyClocked.foldListAdditive_eval, Val.fst_pair, Val.snd_pair,
      PolyClocked.cond_eval, PolyClocked.evalBool, PolyClocked.fst_eval, PolyClocked.snd_eval]
    have hf : ∀ (l : List Val) (q : ℕ) (b : Bool),
        l.foldl (fun a _ => if a.snd.toBool then Val.pair (.pair .nil a.fst) (.bit false)
          else Val.pair a.fst (.bit true)) (.pair (natToVal q) (.bit b)) =
        .pair (natToVal ((l.length + 2 * q + b.toNat) / 2))
          (.bit (decide ((l.length + 2 * q + b.toNat) % 2 = 1))) := by
      intro l; induction l with
      | nil => intro q b; cases b <;> simp [Nat.add_div, Nat.add_mod]
      | cons _ tl ih =>
        intro q b; simp only [List.foldl_cons, List.length_cons, Val.snd_pair, Val.fst_pair, Val.toBool_bit]
        cases b with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]; rw [ih q true]
          congr 2 <;> simp <;> omega
        | true =>
          simp only [↓reduceIte]
          change tl.foldl _ (Val.pair (natToVal (q + 1)) (.bit false)) = _
          rw [ih (q + 1) false]; congr 2 <;> simp <;> omega
    simpa [j, valToList_length, natToVal] using hf (valToList p.snd) 0 false
  have hVerEval : ∀ w : Word,
      let res := scanBlocks V R qs w
      VZ.ver.evalBool (.pair p (wordToVal w)) =
        (res.2.2 && if j % 2 = 1 then decide (j / 2 + 1 ≤ res.2.1)
          else (decide (j / 2 + 1 ≤ res.2.1) ||
            (decide (res.2.1 = j / 2) && M.post.evalBool (.pair x (wordToVal res.1))))) := by
    intro w
    have hnatEq : ∀ a b : ℕ, decide (natToVal a = natToVal b) = decide (a = b) := by
      intro a b; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
      exact ⟨fun h => by simpa using congrArg valToNat h, fun h => by rw [h]⟩
    have hsucc : Val.pair .nil (natToVal (j / 2)) = natToVal (j / 2 + 1) := rfl
    have hws := witnessScanProg_eval V M.queries cR dR p.fst w
    change (witnessScanProg V M.queries cR dR).eval (p.fst.pair (wordToVal w)) =
      Val.pair (wordToVal (scanBlocks V R qs w).1)
        (Val.pair (natToVal (scanBlocks V R qs w).2.1) (.bit (scanBlocks V R qs w).2.2)) at hws
    simp only [VZ, verZ, okP, isOddJ, geSucc, eqHalf, evalE, halfPlus1, halfJ, dmP, cntP, sVecP,
      scanP, PolyClocked.evalBool, PolyClocked.andB_eval, PolyClocked.cond_eval,
      PolyClocked.orB_eval, PolyClocked.eqVal_eval, PolyClocked.comp_eval, PolyClocked.mkPair_eval,
      PolyClocked.fst_eval, PolyClocked.snd_eval, PolyClocked.const_eval, Val.fst_pair,
      Val.snd_pair, hws, hdm, hsucc, PolyClocked.leUnaryProg_eval, hnatEq, Val.toBool_bit]
    by_cases hodd : j % 2 = 1 <;> simp [hodd, x]
  -- Helper: witness for `s = qs.map A`.
  have hFullWit : ∃ w : Word, w.length = VZ.witLen p ∧
      scanBlocks V R qs w = (qs.map A, cStar, true) := by
    let s := qs.map A
    have hslen : s.length = qs.length := List.length_map ..
    have hscnt : s.count true = cStar := count_map_eq_countP A qs
    have hssub : ∀ i (hi : i < qs.length), s.getD i false = true → A (qs[i]'hi) = true := by
      intro i hi hs
      have hget : s.getD i false = A (qs[i]'hi) := by
        simp [s, List.getD, List.getElem?_eq_getElem (show i < (qs.map A).length by simp; exact hi)]
      rw [← hget]; exact hs
    obtain ⟨w₀, hw₀Len, hw₀Scan⟩ := scanBlocks_complete V hV R qs s hRle hslen hssub
    let w := w₀ ++ List.replicate (VZ.witLen p - w₀.length) false
    have hwScan : scanBlocks V R qs w = scanBlocks V R qs w₀ := by
      have hpref : ∀ (l : List Val) (u pad : Word), l.length * (R + 1) ≤ u.length →
          scanBlocks V R l (u ++ pad) = scanBlocks V R l u := by
        intro l; induction l with
        | nil => intro _ _ _; rfl
        | cons q r ihr =>
          intro u pad hu; cases u with
          | nil => simp only [List.length_nil, List.length_cons, Nat.succ_mul] at hu; omega
          | cons b ut =>
            have hRle_ut : R ≤ ut.length := by simp only [List.length_cons, Nat.succ_mul] at hu; omega
            have hrest : r.length * (R + 1) ≤ (ut.drop R).length := by
              simp only [List.length_drop, List.length_cons, Nat.succ_mul] at hu ⊢; omega
            simp only [scanBlocks, List.cons_append, List.headD_cons, List.drop_succ_cons,
              List.drop_zero, List.take_append_of_le_length hRle_ut,
              List.drop_append_of_le_length hRle_ut, ihr (ut.drop R) pad hrest]
            rfl
      exact hpref qs w₀ _ (by omega)
    exact ⟨w, by simp [w]; omega, by rw [hwScan, hw₀Scan, hscnt]⟩
  dsimp only [bhwInterleavedPred]
  change (if j % 2 = 1 then decide (j / 2 + 1 ≤ cStar)
    else decide (j / 2 + 1 ≤ cStar) || decide (j / 2 = cStar ∧ M.eval A x = true)) = true ↔ _
  constructor
  · intro hZ
    obtain ⟨w, hwLen, hwScan⟩ := hFullWit
    refine ⟨w, hwLen, ?_⟩
    rw [hVerEval w, hwScan]
    dsimp only
    by_cases hodd : j % 2 = 1
    · simp only [hodd, ↓reduceIte, Bool.true_and] at hZ ⊢; exact hZ
    · simp only [hodd, ↓reduceIte, Bool.true_and, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_eq] at hZ ⊢
      rcases hZ with hge | ⟨heq, hEv⟩
      · exact Or.inl hge
      · exact Or.inr ⟨heq.symm, hEv⟩
  · rintro ⟨w, hwLen, hacc⟩
    rw [hVerEval w, Bool.and_eq_true] at hacc
    have hsub := scanBlocks_sound V hV R qs w hRle (by omega) hacc.1
    have hlenS := scanBlocks_length V R qs w
    have hcntS := scanBlocks_count V R qs w
    have hle_cnt : (scanBlocks V R qs w).2.1 ≤ cStar := by
      rw [← hcntS]
      exact count_le_countP_of_sub A qs (scanBlocks V R qs w).1 hlenS hsub
    by_cases hodd : j % 2 = 1
    · simp only [hodd, ↓reduceIte, decide_eq_true_eq] at hacc ⊢
      omega
    · simp only [hodd, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hacc ⊢
      rcases hacc.2 with hge | ⟨heq, hPost⟩
      · exact Or.inl (by omega)
      · by_cases hlt : j / 2 + 1 ≤ cStar
        · exact Or.inl hlt
        · have heqc : (scanBlocks V R qs w).2.1 = cStar := by omega
          have hsEq : (scanBlocks V R qs w).1 = qs.map A :=
            eq_map_of_sub_of_count_eq A qs (scanBlocks V R qs w).1 hlenS hsub (by omega)
          refine Or.inr ⟨by omega, ?_⟩
          rw [ParallelQueryMachine.eval, ← hsEq]
          exact hPost

/-- **Core Reduction Theorem (`pParNPRel_parityReduces_np`):**
Every language in `P_{||}^{NP}` polynomial-time parity-reduces (`≤_{⊕}^p`) to a single `NP`
language (uniformly for pure and relativized machines). -/
theorem pParNPRel_parityReduces_np {po : Bool} {O : Val → Bool} {L : Val → Bool}
    (hL : InPParNPRel po O L) :
    ∃ B : Val → Bool, InNPRel po O B ∧ ParityReducesRel po O L B := by
  obtain ⟨A, hA, M, hM⟩ := hL
  let B : Val → Bool := fun p => bhwInterleavedPred M A p.fst (valToNat p.snd)
  refine ⟨B, bhw_Z_inNPRel hA M, bhwRangeQueriesProg M.queries, fun x => ?_⟩
  rw [bhwRangeQueriesProg_eval, List.countP_map]
  have hfn : (B ∘ fun j => Val.pair x (natToVal j)) = bhwInterleavedPred M A x := by
    funext j; simp [Function.comp, B]
  rw [hfn, bhw_Z_odd_count_iff M A x, hM x]

/-- Immediate structural inclusion `P_{||}^{NP} ⊆ PP` (uniformly for pure and relativized
machines). -/
theorem inPParNPRel_subset_inPPRel {po : Bool} {O : Val → Bool} {L : Val → Bool}
    (hL : InPParNPRel po O L) : InPPRel po O L := by
  obtain ⟨B, hB, hRed⟩ := pParNPRel_parityReduces_np hL
  exact bhw91_rel_pp_closed_under_parity_red hRed (inNPRel_subset_inPPRel hB)

/-- Immediate structural inclusion `∀ k, BH_k ⊆ PP` (uniformly for pure and relativized
machines). -/
theorem inBHRel_subset_inPPRel {po : Bool} {O : Val → Bool} (k : ℕ) {L : Val → Bool}
    (hL : InBHRel po O k L) : InPPRel po O L :=
  inPParNPRel_subset_inPPRel (inBHRel_subset_inPParNPRel k hL)

/-! ## Section 5: `P^{NP[O(log n)]} = P_{||}^{NP}` (`Θ₂^P`) and Flagship Theorem 2 -/

/-- Step function for computing `(Nat.clog 2 n, 2 ^ Nat.clog 2 n)` in unary. -/
private def clog2Pow2Step {po : Bool} {O : Val → Bool} : PolyClocked po O :=
  let acc := PolyClocked.fst.comp PolyClocked.snd
  let envN := PolyClocked.snd.comp PolyClocked.snd
  let kVal := PolyClocked.fst.comp acc
  let pVal := PolyClocked.snd.comp acc
  let reached := (PolyClocked.leUnaryProg (po := po) (O := O)).comp (PolyClocked.mkPair envN pVal)
  PolyClocked.cond reached acc
    (PolyClocked.mkPair (PolyClocked.mkPair (PolyClocked.const .nil) kVal)
      ((PolyClocked.addUnaryProg (po := po) (O := O)).comp (PolyClocked.mkPair pVal pVal)))

/-- Unary program computing
`x ↦ .pair (natToVal (Nat.clog 2 (x.size + 2))) (natToVal (2 ^ Nat.clog 2 (x.size + 2)))`. -/
private def clog2Pow2Prog {po : Bool} {O : Val → Bool} : PolyClocked po O :=
  let nVal : PolyClocked po O :=
    PolyClocked.mkPair (PolyClocked.const .nil)
      (PolyClocked.mkPair (PolyClocked.const .nil) PolyClocked.sizeUnary)
  let foldP : PolyClocked po O :=
    PolyClocked.foldListPoly
      (PolyClocked.mkPair (PolyClocked.const .nil) (PolyClocked.const (natToVal 1)))
      clog2Pow2Step (by
        refine ⟨12, 1, fun inp pref hpref => ?_⟩
        have hle_eval : ∀ (u : Val) (m : ℕ),
            (PolyClocked.leUnaryProg (po := po) (O := O)).evalBool (.pair u (natToVal m)) =
              decide (valToNat u ≤ m) := by
          intro u m
          unfold PolyClocked.evalBool PolyClocked.leUnaryProg
          simp only [PolyClocked.comp_eval, PolyClocked.fst_eval, PolyClocked.foldListBounded_eval,
            Val.fst_pair, Val.snd_pair, PolyClocked.mkPair_eval, PolyClocked.const_eval,
            PolyClocked.id_eval, PolyClocked.cond_eval, PolyClocked.evalBool, PolyClocked.isPair_eval,
            PolyClocked.snd_eval, Val.toBool_bit]
          have hf : ∀ (l : List Val) (n : ℕ) (ok : Bool),
              (l.foldl (fun (acc : Val) _ => if acc.snd.isPair then Val.pair acc.fst acc.snd.snd
                else Val.pair (.bit false) .nil) (.pair (.bit ok) (natToVal n))).fst =
              .bit (ok && decide (l.length ≤ n)) := by
            intro l; induction l with
            | nil => intro n ok; simp
            | cons _ tl ih =>
              intro n ok; simp only [List.foldl_cons, List.length_cons]
              cases n with
              | zero =>
                change (tl.foldl _ (Val.pair (.bit false) (natToVal 0))).fst = _
                rw [ih 0 false]; simp
              | succ r =>
                change (tl.foldl _ (Val.pair (.bit ok) (natToVal r))).fst = _
                rw [ih r ok]
                have : decide (tl.length ≤ r) = decide (tl.length + 1 ≤ r + 1) := by
                  apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega
                rw [this]
          have h0 := hf (valToList u) m true
          simp only [valToList_length, Bool.true_and] at h0
          rw [h0, Val.toBool_bit]
        have hinv : ∀ (l : List Val) (k p : ℕ), p ≤ 2 * valToNat inp.snd + 1 →
            ∃ k' p' : ℕ,
              l.foldl (fun a h => (clog2Pow2Step (po := po) (O := O)).eval (.pair h (.pair a inp.snd)))
                (.pair (natToVal k) (natToVal p)) = .pair (natToVal k') (natToVal p') ∧
              k' ≤ k + l.length ∧ p' ≤ 2 * valToNat inp.snd + 1 := by
          intro l
          induction l with
          | nil => intro k p hp; exact ⟨k, p, rfl, by omega, hp⟩
          | cons h tl ih =>
            intro k p hp
            simp only [List.foldl_cons, List.length_cons]
            have hs : (clog2Pow2Step (po := po) (O := O)).eval
                (.pair h (.pair (.pair (natToVal k) (natToVal p)) inp.snd)) =
                if decide (valToNat inp.snd ≤ p) then .pair (natToVal k) (natToVal p)
                else .pair (natToVal (k + 1)) (natToVal (p + p)) := by
              simp only [clog2Pow2Step, PolyClocked.cond_eval, PolyClocked.evalBool,
                PolyClocked.comp_eval, PolyClocked.mkPair_eval, PolyClocked.fst_eval,
                PolyClocked.snd_eval, PolyClocked.const_eval, Val.fst_pair, Val.snd_pair]
              rw [show ((PolyClocked.leUnaryProg (po := po) (O := O)).eval
                (.pair inp.snd (natToVal p))).toBool = decide (valToNat inp.snd ≤ p) from
                hle_eval inp.snd p]
              rw [PolyClocked.addUnaryProg_eval]
              rfl
            rw [hs]
            split_ifs with hge
            · obtain ⟨k', p', heq, hk', hp'⟩ := ih k p hp
              exact ⟨k', p', heq, by omega, hp'⟩
            · have hlt : p < valToNat inp.snd := by
                simp only [decide_eq_true_eq] at hge; omega
              obtain ⟨k', p', heq, hk', hp'⟩ := ih (k + 1) (p + p) (by omega)
              exact ⟨k', p', heq, by omega, hp'⟩
        have hvn : valToNat inp.snd ≤ inp.size := by
          have := valToList_length_lt_size inp.snd
          rw [valToList_length] at this
          have := inp.snd_size_le; omega
        have hpl : pref.length ≤ inp.size :=
          le_trans hpref.length_le (le_trans (Nat.le_of_lt (valToList_length_lt_size inp.fst))
            inp.fst_size_le)
        obtain ⟨k', p', heq, hk', hp'⟩ := hinv pref 0 1 (by omega)
        simp only [PolyClocked.mkPair_eval, PolyClocked.const_eval]
        change (pref.foldl _ (Val.pair (natToVal 0) (natToVal 1))).size ≤ _
        rw [heq]
        simp only [Val.size, natToVal_size, pow_one]
        omega)
  foldP.comp (PolyClocked.mkPair nVal nVal)

/-- Evaluation law for `clog2Pow2Prog`. -/
private theorem clog2Pow2Prog_eval {po : Bool} {O : Val → Bool} (x : Val) :
    (clog2Pow2Prog (po := po) (O := O)).eval x =
      .pair (natToVal (Nat.clog 2 (x.size + 2))) (natToVal (2 ^ Nat.clog 2 (x.size + 2))) := by
  unfold clog2Pow2Prog
  simp only [PolyClocked.comp_eval, PolyClocked.mkPair_eval, PolyClocked.const_eval,
    PolyClocked.sizeUnary_eval, PolyClocked.foldListPoly_eval, Val.fst_pair, Val.snd_pair]
  have hn : Val.pair .nil (Val.pair .nil (natToVal x.size)) = natToVal (x.size + 2) := rfl
  rw [hn]
  let n := x.size + 2
  have hstep : ∀ (t k : ℕ),
      (valToList (natToVal t)).foldl
        (fun a h => (clog2Pow2Step (po := po) (O := O)).eval (.pair h (.pair a (natToVal n))))
        (.pair (natToVal k) (natToVal (2 ^ k))) =
      if n ≤ 2 ^ (k + t) then
        .pair (natToVal (max k (Nat.clog 2 n))) (natToVal (2 ^ max k (Nat.clog 2 n)))
      else
        .pair (natToVal (k + t)) (natToVal (2 ^ (k + t))) := by
    intro t
    induction t with
    | zero =>
      intro k
      simp only [natToVal, valToList, List.foldl_nil, add_zero]
      split_ifs with hle
      · have hck : Nat.clog 2 n ≤ k := (Nat.clog_le_iff_le_pow (by omega)).mpr hle
        rw [Nat.max_eq_left hck]
      · rfl
    | succ r ih =>
      intro k
      simp only [natToVal, valToList, List.foldl_cons]
      have hs : (clog2Pow2Step (po := po) (O := O)).eval
          (.pair .nil (.pair (.pair (natToVal k) (natToVal (2 ^ k))) (natToVal n))) =
          if n ≤ 2 ^ k then .pair (natToVal k) (natToVal (2 ^ k))
          else .pair (natToVal (k + 1)) (natToVal (2 ^ (k + 1))) := by
        simp only [clog2Pow2Step, PolyClocked.cond_eval, PolyClocked.evalBool, PolyClocked.comp_eval,
          PolyClocked.mkPair_eval, PolyClocked.fst_eval, PolyClocked.snd_eval,
          PolyClocked.const_eval, Val.fst_pair, Val.snd_pair, PolyClocked.leUnaryProg_eval,
          Val.toBool_bit, PolyClocked.addUnaryProg_eval]
        by_cases h : n ≤ 2 ^ k
        · simp [h]
        · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
          have h2 : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
          rw [h2]; rfl
      rw [hs]
      by_cases hle : n ≤ 2 ^ k
      · simp only [hle, ↓reduceIte]
        have hle_r : n ≤ 2 ^ (k + r) := le_trans hle (Nat.pow_le_pow_right (by omega) (by omega))
        have hle_s : n ≤ 2 ^ (k + (r + 1)) := le_trans hle (Nat.pow_le_pow_right (by omega) (by omega))
        rw [ih k]
        simp only [hle_r, hle_s, ↓reduceIte]
      · simp only [hle, ↓reduceIte]
        have hklt : k < Nat.clog 2 n := by
          by_contra hge
          have h1 : n ≤ 2 ^ k := (Nat.clog_le_iff_le_pow (by omega)).mp (by omega)
          exact hle h1
        have heq : k + 1 + r = k + (r + 1) := by omega
        rw [ih (k + 1), heq]
        have hmax : max (k + 1) (Nat.clog 2 n) = max k (Nat.clog 2 n) := by omega
        rw [hmax]; rfl
  have h0 := hstep n 0
  have hle0 : n ≤ 2 ^ (0 + n) := by simp [Nat.le_of_lt Nat.lt_two_pow_self]
  simp only [hle0, ↓reduceIte, Nat.max_eq_right (Nat.zero_le _)] at h0
  simpa [n, natToVal] using h0

/-- Binary expansion `natToWord k idx` of length `k` (LSB first). -/
def natToWord : ℕ → ℕ → Word
  | 0, _ => []
  | k + 1, idx => decide (idx % 2 = 1) :: natToWord k (idx / 2)

/-- Inverse natural-number decoding of a bitstring (LSB first). -/
def wordToNat : Word → ℕ
  | [] => 0
  | b :: rest => (if b then 1 else 0) + 2 * wordToNat rest

/-- Length of `natToWord k idx` is `k`. -/
@[simp] theorem natToWord_length (k idx : ℕ) : (natToWord k idx).length = k := by
  induction k generalizing idx with
  | zero => rfl
  | succ r ih => simp [natToWord, ih]

/-- `wordToNat w < 2 ^ w.length` for every word `w`. -/
theorem wordToNat_lt (w : Word) : wordToNat w < 2 ^ w.length := by
  induction w with
  | nil => simp [wordToNat]
  | cons b rest ih =>
    simp only [wordToNat, List.length_cons, Nat.pow_succ]
    cases b <;> simp <;> omega

/-- `natToWord` is a left inverse of `wordToNat`. -/
theorem natToWord_wordToNat (w : Word) : natToWord w.length (wordToNat w) = w := by
  induction w with
  | nil => rfl
  | cons b rest ih =>
    simp only [List.length_cons, wordToNat, natToWord]
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
      have h1 : (2 * wordToNat rest) % 2 = 0 := by omega
      have h2 : (2 * wordToNat rest) / 2 = wordToNat rest := by omega
      simp [h1, h2, ih]
    | true =>
      simp only [↓reduceIte]
      have h1 : (1 + 2 * wordToNat rest) % 2 = 1 := by omega
      have h2 : (1 + 2 * wordToNat rest) / 2 = wordToNat rest := by omega
      simp [h1, h2, ih]

/-- `PolyClocked` program decoding `(natToVal k, natToVal idx) ↦ wordToVal (natToWord k idx)`. -/
private def natToWordProg {po : Bool} {O : Val → Bool} : PolyClocked po O :=
  let stepP : PolyClocked po O :=
    let acc := PolyClocked.fst.comp PolyClocked.snd
    let cur := PolyClocked.fst.comp acc
    let rev := PolyClocked.snd.comp acc
    let dm := (PolyClocked.divMod2UnaryProg (po := po) (O := O)).comp cur
    PolyClocked.mkPair (PolyClocked.fst.comp dm) (PolyClocked.mkPair (PolyClocked.snd.comp dm) rev)
  let foldP : PolyClocked po O :=
    PolyClocked.foldListPoly
      (PolyClocked.mkPair PolyClocked.id (PolyClocked.const .nil))
      stepP (by
        refine ⟨8, 1, fun inp pref hpref => ?_⟩
        have hdm_sz : ∀ (v : Val), ((PolyClocked.divMod2UnaryProg (po := po) (O := O)).eval v).fst.size ≤
            2 * valToNat v + 1 ∧
            ((PolyClocked.divMod2UnaryProg (po := po) (O := O)).eval v).snd.size = 1 := by
          intro v
          unfold PolyClocked.divMod2UnaryProg
          simp only [PolyClocked.comp_eval, PolyClocked.mkPair_eval, PolyClocked.id_eval,
            PolyClocked.const_eval, PolyClocked.foldListAdditive_eval, Val.fst_pair, Val.snd_pair,
            PolyClocked.cond_eval, PolyClocked.evalBool, PolyClocked.fst_eval, PolyClocked.snd_eval]
          have hf : ∀ (l : List Val) (q : ℕ) (b : Bool),
              l.foldl (fun a _ => if a.snd.toBool then Val.pair (.pair .nil a.fst) (.bit false)
                else Val.pair a.fst (.bit true)) (.pair (natToVal q) (.bit b)) =
              .pair (natToVal ((l.length + 2 * q + b.toNat) / 2))
                (.bit (decide ((l.length + 2 * q + b.toNat) % 2 = 1))) := by
            intro l; induction l with
            | nil => intro q b; cases b <;> simp [Nat.add_div, Nat.add_mod]
            | cons _ tl ih =>
              intro q b; simp only [List.foldl_cons, List.length_cons, Val.snd_pair, Val.fst_pair, Val.toBool_bit]
              cases b with
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]; rw [ih q true]
                congr 2 <;> simp <;> omega
              | true =>
                simp only [↓reduceIte]
                change tl.foldl _ (Val.pair (natToVal (q + 1)) (.bit false)) = _
                rw [ih (q + 1) false]; congr 2 <;> simp <;> omega
          have h0 := hf (valToList v) 0 false
          simp only [valToList_length, mul_zero, add_zero, Bool.toNat_false, natToVal] at h0
          rw [h0, Val.fst_pair, Val.snd_pair, natToVal_size]
          exact ⟨by omega, rfl⟩
        have hdm_val : ∀ (v : Val),
            valToNat ((PolyClocked.divMod2UnaryProg (po := po) (O := O)).eval v).fst ≤ valToNat v := by
          intro v
          unfold PolyClocked.divMod2UnaryProg
          simp only [PolyClocked.comp_eval, PolyClocked.mkPair_eval, PolyClocked.id_eval,
            PolyClocked.const_eval, PolyClocked.foldListAdditive_eval, Val.fst_pair, Val.snd_pair,
            PolyClocked.cond_eval, PolyClocked.evalBool, PolyClocked.fst_eval, PolyClocked.snd_eval]
          have hf : ∀ (l : List Val) (q : ℕ) (b : Bool),
              valToNat (l.foldl (fun (a : Val) _ => if a.snd.toBool then Val.pair (.pair .nil a.fst) (.bit false)
                else Val.pair a.fst (.bit true)) (.pair (natToVal q) (.bit b))).fst =
              (l.length + 2 * q + b.toNat) / 2 := by
            intro l; induction l with
            | nil => intro q b; cases b <;> simp [Nat.add_div]
            | cons _ tl ih =>
              intro q b; simp only [List.foldl_cons, List.length_cons, Val.snd_pair, Val.fst_pair, Val.toBool_bit]
              cases b with
              | false => simp only [Bool.false_eq_true, ↓reduceIte]; rw [ih q true]; simp; omega
              | true =>
                simp only [↓reduceIte]
                change valToNat (tl.foldl _ (Val.pair (natToVal (q + 1)) (.bit false))).fst = _
                rw [ih (q + 1) false]; simp; omega
          have h0 := hf (valToList v) 0 false
          simp only [valToList_length, mul_zero, add_zero, Bool.toNat_false, natToVal] at h0
          rw [h0]; omega
        have hinv : ∀ (l : List Val) (cur rev : Val),
            (l.foldl (fun a h => stepP.eval (.pair h (.pair a inp.snd))) (.pair cur rev)).size ≤
              max cur.size (2 * valToNat cur + 1) + rev.size + 3 * l.length + 2 := by
          intro l; induction l with
          | nil => intro cur rev; simp only [List.foldl_nil, List.length_nil, Val.size]; omega
          | cons h tl ih =>
            intro cur rev
            simp only [List.foldl_cons, List.length_cons]
            have hs : stepP.eval (.pair h (.pair (.pair cur rev) inp.snd)) =
                .pair ((PolyClocked.divMod2UnaryProg (po := po) (O := O)).eval cur).fst
                  (.pair ((PolyClocked.divMod2UnaryProg (po := po) (O := O)).eval cur).snd rev) := by
              simp only [stepP, PolyClocked.mkPair_eval, PolyClocked.comp_eval, PolyClocked.fst_eval,
                PolyClocked.snd_eval, Val.fst_pair, Val.snd_pair]
            rw [hs]
            have h1 := ih ((PolyClocked.divMod2UnaryProg (po := po) (O := O)).eval cur).fst
              (.pair ((PolyClocked.divMod2UnaryProg (po := po) (O := O)).eval cur).snd rev)
            have hsz := hdm_sz cur
            have hvn := hdm_val cur
            simp only [Val.size] at h1
            omega
        have hvn : valToNat inp.snd ≤ inp.size := by
          have := valToList_length_lt_size inp.snd
          rw [valToList_length] at this
          have := inp.snd_size_le; omega
        have hpl : pref.length ≤ inp.size :=
          le_trans hpref.length_le (le_trans (Nat.le_of_lt (valToList_length_lt_size inp.fst))
            inp.fst_size_le)
        have hss : inp.snd.size ≤ inp.size := inp.snd_size_le
        simp only [PolyClocked.mkPair_eval, PolyClocked.id_eval, PolyClocked.const_eval]
        have h0 := hinv pref inp.snd .nil
        simp only [Val.size, pow_one] at h0 ⊢
        omega)
  PolyClocked.reverseListProg.comp (PolyClocked.snd.comp foldP)

/-- Evaluation law for `natToWordProg`. -/
private theorem natToWordProg_eval {po : Bool} {O : Val → Bool} (k idx : ℕ) :
    (natToWordProg (po := po) (O := O)).eval (.pair (natToVal k) (natToVal idx)) =
      wordToVal (natToWord k idx) := by
  unfold natToWordProg
  simp only [PolyClocked.comp_eval, PolyClocked.snd_eval, PolyClocked.foldListPoly_eval,
    Val.fst_pair, Val.snd_pair, PolyClocked.mkPair_eval, PolyClocked.id_eval,
    PolyClocked.const_eval, PolyClocked.fst_eval]
  have hf : ∀ (m n : ℕ) (acc : Word),
      ((valToList (natToVal m)).foldl
        (fun a _ => Val.pair ((PolyClocked.divMod2UnaryProg (po := po) (O := O)).eval a.fst).fst
          (.pair ((PolyClocked.divMod2UnaryProg (po := po) (O := O)).eval a.fst).snd a.snd))
        (.pair (natToVal n) (wordToVal acc))).snd =
      wordToVal ((natToWord m n).reverse ++ acc) := by
    intro m; induction m with
    | zero => intro n acc; simp [natToVal, valToList, natToWord]
    | succ r ih =>
      intro n acc
      simp only [natToVal, valToList, List.foldl_cons, Val.fst_pair, Val.snd_pair,
        PolyClocked.divMod2UnaryProg_eval]
      change ((valToList (natToVal r)).foldl _
        (Val.pair (natToVal (n / 2)) (wordToVal (decide (n % 2 = 1) :: acc)))).snd = _
      rw [ih (n / 2) (decide (n % 2 = 1) :: acc)]
      simp [natToWord, List.reverse_cons, List.append_assoc]
  have h0 := hf k idx []
  simp only [wordToVal, List.map_nil, listToVal, List.append_nil] at h0
  rw [h0, PolyClocked.reverseListProg_eval, ← List.map_reverse, List.reverse_reverse]
  rfl

/-- Sequence of queries emitted by an adaptive machine starting from state `st` along answer word
`ans`. -/
noncomputable def traceQueriesFrom {po : Bool} {O : Val → Bool}
    (nextQuery updateState : PolyClocked po O) : Val → Word → List Val
  | _, [] => []
  | st, b :: rest =>
    nextQuery.eval st ::
      traceQueriesFrom nextQuery updateState (updateState.eval (.pair st (.bit b))) rest

/-- Length of `traceQueriesFrom` equals `ans.length`. -/
@[simp] theorem traceQueriesFrom_length {po : Bool} {O : Val → Bool}
    (nq up : PolyClocked po O) (st : Val) (ans : Word) :
    (traceQueriesFrom nq up st ans).length = ans.length := by
  induction ans generalizing st with
  | nil => rfl
  | cons b rest ih => simp [traceQueriesFrom, ih]

/-- Snoc decomposition of `traceQueriesFrom`. -/
theorem traceQueriesFrom_append_singleton {po : Bool} {O : Val → Bool}
    (nq up : PolyClocked po O) (st : Val) (ans : Word) (b : Bool) :
    traceQueriesFrom nq up st (ans ++ [b]) =
      traceQueriesFrom nq up st ans ++
        [nq.eval (ans.foldl (fun s c => up.eval (.pair s (.bit c))) st)] := by
  induction ans generalizing st with
  | nil => simp [traceQueriesFrom]
  | cons a rest ih => simp [traceQueriesFrom, ih]

/-- **Soundness of Matching Trace:** If every query emitted along `ans` matches `A`, then the final
trace state equals `runAdaptiveOracle`. -/
theorem runAdaptive_of_trace_match {po : Bool} {O : Val → Bool}
    (nq up : PolyClocked po O) (A : Val → Bool) (st : Val) (ans : Word)
    (hmatch : (traceQueriesFrom nq up st ans).map A = ans) :
    ans.foldl (fun s b => up.eval (.pair s (.bit b))) st =
      runAdaptiveOracle nq up A ans.length st := by
  induction ans generalizing st with
  | nil => rfl
  | cons b rest ih =>
    simp only [traceQueriesFrom, List.map_cons, List.cons.injEq] at hmatch
    simp only [List.foldl_cons, List.length_cons, runAdaptiveOracle]
    rw [← hmatch.1]
    exact ih (up.eval (.pair st (.bit (A (nq.eval st))))) (by rw [hmatch.1]; exact hmatch.2)

/-- **Existence of Matching Trace:** For every `k`, there exists a length-`k` answer word `ans`
matching oracle `A` along `traceQueriesFrom`. -/
theorem exists_matching_trace {po : Bool} {O : Val → Bool}
    (nq up : PolyClocked po O) (A : Val → Bool) (k : ℕ) (st : Val) :
    ∃ ans : Word, ans.length = k ∧ (traceQueriesFrom nq up st ans).map A = ans := by
  induction k generalizing st with
  | zero => exact ⟨[], rfl, rfl⟩
  | succ r ih =>
    let b := A (nq.eval st)
    obtain ⟨rest, hrLen, hrMatch⟩ := ih (up.eval (.pair st (.bit b)))
    exact ⟨b :: rest, by simp [hrLen], by simp [traceQueriesFrom, hrMatch, b]⟩

/-- Clamped single-step trace runner for an `AdaptiveLogMachine`: clamps state size to
`M.cs * (x.size + 1) ^ M.ds + 1` so polynomiality holds unconditionally on all inputs. -/
private def traceClampStep {po : Bool} {O : Val → Bool}
    (M : AdaptiveLogMachine po O) : PolyClocked po O :=
  let bit := PolyClocked.fst
  let acc := PolyClocked.fst.comp PolyClocked.snd
  let envX := PolyClocked.snd.comp PolyClocked.snd
  let st := PolyClocked.fst.comp acc
  let revQs := PolyClocked.snd.comp acc
  let q := M.nextQuery.comp st
  let stNext := M.updateState.comp (PolyClocked.mkPair st bit)
  let bound := PolyClocked.mkPair (PolyClocked.const .nil)
    ((PolyClocked.polyBoundProg M.cs M.ds).comp envX)
  let ok := (PolyClocked.leUnaryProg (po := po) (O := O)).comp
    (PolyClocked.mkPair (PolyClocked.sizeUnary.comp stNext) bound)
  let stClamped := PolyClocked.cond ok stNext (PolyClocked.const .nil)
  PolyClocked.mkPair stClamped (PolyClocked.mkPair q revQs)

/-- Clamped trace simulator `(wordToVal ans, x) ↦ (finalState, listToVal queries)` in `PolyClocked`. -/
private def traceClampProg {po : Bool} {O : Val → Bool}
    (M : AdaptiveLogMachine po O) : PolyClocked po O :=
  let initBound := PolyClocked.mkPair (PolyClocked.const .nil) (PolyClocked.polyBoundProg M.cs M.ds)
  let initOk := (PolyClocked.leUnaryProg (po := po) (O := O)).comp
    (PolyClocked.mkPair (PolyClocked.sizeUnary.comp M.initState) initBound)
  let initSt := PolyClocked.cond initOk M.initState (PolyClocked.const .nil)
  let foldP : PolyClocked po O :=
    PolyClocked.foldListPoly
      (PolyClocked.mkPair initSt (PolyClocked.const .nil))
      (traceClampStep M) (by
        obtain ⟨cN, dN, hN⟩ := M.nextQuery.eval_size_le
        let cQ := cN * (M.cs + 2) ^ dN
        let dQ := M.ds * dN
        refine ⟨M.cs + cQ + 8, M.ds + dQ + 1, fun inp pref hpref => ?_⟩
        let x := inp.snd
        let B := M.cs * (x.size + 1) ^ M.ds + 1
        have hxSz : x.size ≤ inp.size := inp.snd_size_le
        have hB_le : B ≤ M.cs * (inp.size + 1) ^ M.ds + 1 :=
          Nat.add_le_add_right (Nat.mul_le_mul_left M.cs (Nat.pow_le_pow_left (by omega) M.ds)) 1
        have hq_of_st : ∀ st : Val, st.size ≤ B →
            (M.nextQuery.eval st).size ≤ cQ * (inp.size + 1) ^ dQ := by
          intro st hst
          have h1 : st.size + 1 ≤ (M.cs + 2) * (inp.size + 1) ^ M.ds := by
            have hpos : 1 ≤ (inp.size + 1) ^ M.ds := Nat.one_le_pow M.ds (inp.size + 1) (by omega)
            rw [Nat.add_mul]; omega
          calc (M.nextQuery.eval st).size
              ≤ cN * (st.size + 1) ^ dN := hN st
            _ ≤ cN * ((M.cs + 2) * (inp.size + 1) ^ M.ds) ^ dN :=
                Nat.mul_le_mul_left cN (Nat.pow_le_pow_left h1 dN)
            _ = cN * ((M.cs + 2) ^ dN * ((inp.size + 1) ^ M.ds) ^ dN) := by rw [Nat.mul_pow]
            _ = cQ * (inp.size + 1) ^ dQ := by rw [← Nat.pow_mul]; dsimp only [cQ, dQ]; ring
        have hBsucc : Val.pair .nil (natToVal (M.cs * (x.size + 1) ^ M.ds)) = natToVal B := rfl
        have hinv : ∀ (l : List Val) (st revQs : Val), st.size ≤ B →
            let res := l.foldl (fun a h => (traceClampStep M).eval (.pair h (.pair a x)))
              (.pair st revQs)
            res.fst.size ≤ B ∧ res.snd.size ≤ revQs.size + l.length * (cQ * (inp.size + 1) ^ dQ + 1) := by
          intro l; induction l with
          | nil => intro st revQs hst; exact ⟨hst, by simp⟩
          | cons h tl ih =>
            intro st revQs hst
            simp only [List.foldl_cons, List.length_cons]
            have hstep : (traceClampStep M).eval (.pair h (.pair (.pair st revQs) x)) =
                .pair (if (M.updateState.eval (.pair st h)).size ≤ B then M.updateState.eval (.pair st h) else .nil)
                  (.pair (M.nextQuery.eval st) revQs) := by
              simp only [traceClampStep, PolyClocked.mkPair_eval, PolyClocked.cond_eval,
                PolyClocked.evalBool, PolyClocked.comp_eval, PolyClocked.fst_eval,
                PolyClocked.snd_eval, PolyClocked.const_eval, PolyClocked.sizeUnary_eval,
                PolyClocked.polyBoundProg_eval, hBsucc, PolyClocked.leUnaryProg_eval, Val.fst_pair,
                Val.snd_pair, Val.toBool_bit]
              by_cases hle : (M.updateState.eval (.pair st h)).size ≤ B <;> simp [hle]
            rw [hstep]
            have hst' : (if (M.updateState.eval (.pair st h)).size ≤ B then
                M.updateState.eval (.pair st h) else .nil).size ≤ B := by
              split_ifs with hle
              · exact hle
              · simp [Val.size, B]
            have hrec := ih _ (.pair (M.nextQuery.eval st) revQs) hst'
            have hqsz := hq_of_st st hst
            refine ⟨hrec.1, ?_⟩
            have h2 := hrec.2
            simp only [Val.size] at h2 ⊢
            nlinarith
        have hinitSt : initSt.eval x =
            if (M.initState.eval x).size ≤ B then M.initState.eval x else .nil := by
          simp only [initSt, initOk, initBound, PolyClocked.cond_eval, PolyClocked.evalBool,
            PolyClocked.comp_eval, PolyClocked.mkPair_eval, PolyClocked.sizeUnary_eval,
            PolyClocked.polyBoundProg_eval, hBsucc, PolyClocked.leUnaryProg_eval,
            PolyClocked.const_eval, Val.toBool_bit]
          by_cases hle : (M.initState.eval x).size ≤ B <;> simp [hle]
        have hinitSz : (initSt.eval x).size ≤ B := by
          rw [hinitSt]; split_ifs with hle; · exact hle
          · simp [Val.size, B]
        have hpl : pref.length ≤ inp.size :=
          le_trans hpref.length_le (le_trans (Nat.le_of_lt (valToList_length_lt_size inp.fst))
            inp.fst_size_le)
        simp only [PolyClocked.mkPair_eval, PolyClocked.const_eval]
        have hres := hinv pref (initSt.eval x) .nil hinitSz
        have hres_eq : (pref.foldl (fun a h => (traceClampStep M).eval (.pair h (.pair a x)))
            (.pair (initSt.eval x) .nil)).size =
          1 + (pref.foldl (fun a h => (traceClampStep M).eval (.pair h (.pair a x)))
            (.pair (initSt.eval x) .nil)).fst.size +
          (pref.foldl (fun a h => (traceClampStep M).eval (.pair h (.pair a x)))
            (.pair (initSt.eval x) .nil)).snd.size := by
          have hpair : ∀ (l : List Val) (a b : Val),
              ∃ u v, l.foldl (fun acc h => (traceClampStep M).eval (.pair h (.pair acc x)))
                (.pair a b) = .pair u v := by
            intro l; induction l with
            | nil => intro a b; exact ⟨a, b, rfl⟩
            | cons h tl ih =>
              intro a b; simp only [List.foldl_cons]
              have hstepP : ∃ u0 v0, (traceClampStep M).eval (.pair h (.pair (.pair a b) x)) = .pair u0 v0 :=
                ⟨_, _, by simp only [traceClampStep, PolyClocked.mkPair_eval]; rfl⟩
              obtain ⟨u0, v0, h0⟩ := hstepP
              rw [h0]
              exact ih u0 v0
          obtain ⟨u, v, huv⟩ := hpair pref (initSt.eval x) .nil
          rw [huv, Val.fst_pair, Val.snd_pair]; simp only [Val.size]; omega
        rw [hres_eq]
        have hpow1 : (inp.size + 1) ^ M.ds ≤ (inp.size + 1) ^ (M.ds + dQ + 1) :=
          pow_le_pow_of_le (by omega) (by omega)
        have hpow2 : (inp.size + 1) * (inp.size + 1) ^ dQ ≤ (inp.size + 1) ^ (M.ds + dQ + 1) := by
          have : (inp.size + 1) * (inp.size + 1) ^ dQ = (inp.size + 1) ^ (dQ + 1) := by
            rw [Nat.pow_succ, Nat.mul_comm]
          rw [this]; exact pow_le_pow_of_le (by omega) (by omega)
        have hpow3 : (inp.size + 1) ≤ (inp.size + 1) ^ (M.ds + dQ + 1) := by
          calc inp.size + 1 = (inp.size + 1) ^ 1 := (pow_one _).symm
            _ ≤ (inp.size + 1) ^ (M.ds + dQ + 1) := pow_le_pow_of_le (by omega) (by omega)
        have hpow0 : 1 ≤ (inp.size + 1) ^ (M.ds + dQ + 1) :=
          Nat.one_le_pow _ (inp.size + 1) (by omega)
        have h1' : (pref.foldl (fun a h => (traceClampStep M).eval (.pair h (.pair a x)))
            (.pair (initSt.eval x) .nil)).fst.size ≤ B := hres.1
        have h2 := hres.2
        simp only [Val.size] at h2
        have hprod : pref.length * (cQ * (inp.size + 1) ^ dQ + 1) ≤
            (cQ + 1) * (inp.size + 1) ^ (M.ds + dQ + 1) := by
          calc pref.length * (cQ * (inp.size + 1) ^ dQ + 1)
              ≤ (inp.size + 1) * (cQ * (inp.size + 1) ^ dQ + 1) := Nat.mul_le_mul_right _ (by omega)
            _ = cQ * ((inp.size + 1) * (inp.size + 1) ^ dQ) + (inp.size + 1) := by ring
            _ ≤ cQ * (inp.size + 1) ^ (M.ds + dQ + 1) + (inp.size + 1) ^ (M.ds + dQ + 1) :=
                Nat.add_le_add (Nat.mul_le_mul_left cQ hpow2) hpow3
            _ = (cQ + 1) * (inp.size + 1) ^ (M.ds + dQ + 1) := by ring
        have h1 : M.cs * (inp.size + 1) ^ M.ds ≤ M.cs * (inp.size + 1) ^ (M.ds + dQ + 1) :=
          Nat.mul_le_mul_left M.cs hpow1
        nlinarith)
  PolyClocked.mkPair (PolyClocked.fst.comp foldP)
    (PolyClocked.reverseListProg.comp (PolyClocked.snd.comp foldP))

/-- Exact evaluation of `traceClampProg M` on any answer word of length `≤ M.queryBound x`. -/
private theorem traceClampProg_eval {po : Bool} {O : Val → Bool}
    (M : AdaptiveLogMachine po O) (x : Val) (ans : Word)
    (hlen : ans.length ≤ M.queryBound x) :
    (traceClampProg M).eval (.pair (wordToVal ans) x) =
      .pair (runAdaptiveTrace M.initState M.updateState x ans)
        (listToVal (traceQueriesFrom M.nextQuery M.updateState (M.initState.eval x) ans)) := by
  unfold traceClampProg
  have hBsucc : Val.pair .nil (natToVal (M.cs * (x.size + 1) ^ M.ds)) =
      natToVal (M.cs * (x.size + 1) ^ M.ds + 1) := rfl
  simp only [PolyClocked.mkPair_eval, PolyClocked.comp_eval, PolyClocked.fst_eval,
    PolyClocked.snd_eval, PolyClocked.foldListPoly_eval, Val.fst_pair, Val.snd_pair,
    PolyClocked.cond_eval, PolyClocked.evalBool, PolyClocked.sizeUnary_eval,
    PolyClocked.polyBoundProg_eval, hBsucc, PolyClocked.leUnaryProg_eval, PolyClocked.const_eval,
    Val.toBool_bit]
  have hinitLe : (M.initState.eval x).size ≤ M.cs * (x.size + 1) ^ M.ds + 1 :=
    le_trans (M.state_size_le x [] (by simp)) (by omega)
  simp only [hinitLe, decide_true, ↓reduceIte]
  have hvalWord : valToList (wordToVal ans) = ans.map Val.bit := by
    simp [wordToVal, valToList_listToVal]
  rw [hvalWord]
  have hfold : ∀ (pref suf : Word) (revQs : List Val),
      (pref ++ suf).length ≤ M.queryBound x →
      (suf.map Val.bit).foldl
        (fun a h => (traceClampStep M).eval (.pair h (.pair a x)))
        (.pair (runAdaptiveTrace M.initState M.updateState x pref) (listToVal revQs)) =
      .pair (runAdaptiveTrace M.initState M.updateState x (pref ++ suf))
        (listToVal ((traceQueriesFrom M.nextQuery M.updateState
          (runAdaptiveTrace M.initState M.updateState x pref) suf).reverse ++ revQs)) := by
    intro pref suf
    induction suf generalizing pref with
    | nil => intro revQs _; simp [traceQueriesFrom]
    | cons b rest ih =>
      intro revQs htot
      simp only [List.map_cons, List.foldl_cons, traceQueriesFrom, List.reverse_cons,
        List.append_assoc, List.singleton_append]
      have hstNext : M.updateState.eval (.pair (runAdaptiveTrace M.initState M.updateState x pref) (.bit b)) =
          runAdaptiveTrace M.initState M.updateState x (pref ++ [b]) := by
        simp [runAdaptiveTrace]
      have hszNext : (runAdaptiveTrace M.initState M.updateState x (pref ++ [b])).size ≤
          M.cs * (x.size + 1) ^ M.ds + 1 :=
        le_trans (M.state_size_le x (pref ++ [b]) (by
          dsimp only [AdaptiveLogMachine.queryBound] at htot
          simp at htot ⊢; omega)) (by omega)
      have hstep : (traceClampStep M).eval
          (.pair (.bit b) (.pair (.pair (runAdaptiveTrace M.initState M.updateState x pref) (listToVal revQs)) x)) =
          .pair (runAdaptiveTrace M.initState M.updateState x (pref ++ [b]))
            (listToVal (M.nextQuery.eval (runAdaptiveTrace M.initState M.updateState x pref) :: revQs)) := by
        simp only [traceClampStep, PolyClocked.mkPair_eval, PolyClocked.cond_eval,
          PolyClocked.evalBool, PolyClocked.comp_eval, PolyClocked.fst_eval, PolyClocked.snd_eval,
          PolyClocked.const_eval, PolyClocked.sizeUnary_eval, PolyClocked.polyBoundProg_eval,
          hBsucc, PolyClocked.leUnaryProg_eval, Val.fst_pair, Val.snd_pair, Val.toBool_bit,
          hstNext, hszNext, decide_true, ↓reduceIte, listToVal]
      rw [hstep]
      have hlen' : ((pref ++ [b]) ++ rest).length ≤ M.queryBound x := by
        simp only [List.length_append, List.length_cons, List.length_nil] at htot ⊢; omega
      have hrec := ih (pref ++ [b])
        (M.nextQuery.eval (runAdaptiveTrace M.initState M.updateState x pref) :: revQs) hlen'
      simpa [List.append_assoc, hstNext] using hrec
  have h0 := hfold [] ans [] (by simpa using hlen)
  simp only [List.nil_append, listToVal, List.append_nil, runAdaptiveTrace, List.foldl_nil] at h0
  rw [h0, Val.fst_pair, Val.snd_pair, PolyClocked.reverseListProg_eval, List.reverse_reverse]
  rfl

/-- Range-with-environment builder:
`(.pair (natToVal n) env) ↦ listToVal ((List.range n).map (fun j => .pair (natToVal j) env))`. -/
private def rangeWithEnvProg {po : Bool} {O : Val → Bool} : PolyClocked po O :=
  let stepP : PolyClocked po O :=
    let curIdx := PolyClocked.fst.comp (PolyClocked.fst.comp PolyClocked.snd)
    let revL := PolyClocked.snd.comp (PolyClocked.fst.comp PolyClocked.snd)
    let env := PolyClocked.snd.comp PolyClocked.snd
    PolyClocked.mkPair (PolyClocked.mkPair (PolyClocked.const .nil) curIdx)
      (PolyClocked.mkPair (PolyClocked.mkPair curIdx env) revL)
  let foldP : PolyClocked po O :=
    PolyClocked.foldListPoly
      (PolyClocked.mkPair (PolyClocked.const .nil) (PolyClocked.const .nil))
      stepP (by
        refine ⟨8, 2, fun inp pref hpref => ?_⟩
        have hinv : ∀ (l : List Val) (k : ℕ) (acc : Val),
            (l.foldl (fun a _ => Val.pair (.pair .nil a.fst) (.pair (.pair a.fst inp.snd) a.snd))
              (.pair (natToVal k) acc)).size ≤
            acc.size + (2 * k + 2) + l.length * (inp.size + 2 * (k + l.length) + 6) := by
          intro l
          induction l with
          | nil => intro k acc; simp [Val.size, natToVal_size]; omega
          | cons _ tl ih =>
            intro k acc
            simp only [List.foldl_cons, List.length_cons]
            have h1 := ih (k + 1) (.pair (.pair (natToVal k) inp.snd) acc)
            have hsnd : inp.snd.size ≤ inp.size := inp.snd_size_le
            simp only [natToVal, Val.fst_pair, Val.snd_pair, Val.size, natToVal_size] at h1 ⊢
            nlinarith
        have hpl : pref.length ≤ inp.size :=
          le_trans hpref.length_le (le_trans (Nat.le_of_lt (valToList_length_lt_size inp.fst))
            inp.fst_size_le)
        simp only [stepP, PolyClocked.mkPair_eval, PolyClocked.const_eval, PolyClocked.comp_eval,
          PolyClocked.fst_eval, PolyClocked.snd_eval, Val.fst_pair, Val.snd_pair]
        have h0 := hinv pref 0 .nil
        simp only [natToVal, Val.size, mul_zero, zero_add] at h0
        nlinarith)
  PolyClocked.reverseListProg.comp (PolyClocked.snd.comp foldP)

/-- Evaluation law for `rangeWithEnvProg`. -/
private theorem rangeWithEnvProg_eval {po : Bool} {O : Val → Bool} (n : ℕ) (env : Val) :
    (rangeWithEnvProg (po := po) (O := O)).eval (.pair (natToVal n) env) =
      listToVal ((List.range n).map (fun j => Val.pair (natToVal j) env)) := by
  unfold rangeWithEnvProg
  simp only [PolyClocked.comp_eval, PolyClocked.snd_eval, PolyClocked.foldListPoly_eval,
    Val.fst_pair, Val.snd_pair, PolyClocked.mkPair_eval, PolyClocked.const_eval,
    PolyClocked.fst_eval]
  have hbuild : ∀ (m k : ℕ) (acc : List Val),
      ((valToList (natToVal m)).foldl
        (fun a _ => Val.pair (.pair .nil a.fst) (.pair (.pair a.fst env) a.snd))
        (.pair (natToVal k) (listToVal acc))).snd =
      listToVal (((List.range m).map (fun j => Val.pair (natToVal (k + j)) env)).reverse ++ acc) := by
    intro m; induction m with
    | zero => intro k acc; simp [natToVal, valToList]
    | succ r ih =>
      intro k acc
      simp only [natToVal, valToList, List.foldl_cons, Val.fst_pair, Val.snd_pair]
      change ((valToList (natToVal r)).foldl _
        (Val.pair (natToVal (k + 1)) (listToVal (Val.pair (natToVal k) env :: acc)))).snd = _
      rw [ih (k + 1) (Val.pair (natToVal k) env :: acc)]
      congr 1
      have hrange : (List.range (r + 1)).map (fun j => Val.pair (natToVal (k + j)) env) =
          Val.pair (natToVal k) env :: (List.range r).map (fun j => Val.pair (natToVal (k + 1 + j)) env) := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        congr 1; apply List.map_congr_left; intro j _
        simp only [Function.comp]; congr 2; omega
      rw [hrange, List.reverse_cons, List.append_assoc, List.singleton_append]
  have hb0 := hbuild n 0 []
  have hnil0 : natToVal 0 = .nil := rfl
  have hnilL : listToVal [] = .nil := rfl
  rw [hnil0, hnilL] at hb0
  simp only [zero_add, List.append_nil] at hb0
  rw [hb0, PolyClocked.reverseListProg_eval, List.reverse_reverse]

/-- Single-branch query extractor: `(.pair (natToVal idx) (.pair x (natToVal q))) ↦ listToVal qs`. -/
private def idxToQueriesProg {po : Bool} {O : Val → Bool}
    (M : AdaptiveLogMachine po O) : PolyClocked po O :=
  let ansWord := natToWordProg.comp
    (PolyClocked.mkPair (PolyClocked.snd.comp PolyClocked.snd) PolyClocked.fst)
  PolyClocked.snd.comp ((traceClampProg M).comp
    (PolyClocked.mkPair ansWord (PolyClocked.fst.comp PolyClocked.snd)))

/-- Helper producing `natToVal (M.queryBound x)` and `natToVal (2 ^ M.queryBound x)`. -/
private def queryBoundAndPow2Prog {po : Bool} {O : Val → Bool} (cq dq : ℕ) : PolyClocked po O :=
  let cp : PolyClocked po O := clog2Pow2Prog
  let qProg : PolyClocked po O :=
    (PolyClocked.addUnaryProg (po := po) (O := O)).comp
      (PolyClocked.mkPair
        ((PolyClocked.mulUnaryProg (po := po) (O := O)).comp
          (PolyClocked.mkPair (PolyClocked.const (natToVal cq)) (PolyClocked.fst.comp cp)))
        (PolyClocked.const (natToVal dq)))
  let nProg : PolyClocked po O :=
    (PolyClocked.mulUnaryProg (po := po) (O := O)).comp
      (PolyClocked.mkPair (PolyClocked.const (natToVal (2 ^ dq)))
        ((PolyClocked.powConstUnaryProg cq).comp (PolyClocked.snd.comp cp)))
  PolyClocked.mkPair qProg nProg

/-- Evaluation law for `queryBoundAndPow2Prog`. -/
private theorem queryBoundAndPow2Prog_eval {po : Bool} {O : Val → Bool} (cq dq : ℕ) (x : Val) :
    (queryBoundAndPow2Prog (po := po) (O := O) cq dq).eval x =
      .pair (natToVal (cq * Nat.clog 2 (x.size + 2) + dq))
        (natToVal (2 ^ (cq * Nat.clog 2 (x.size + 2) + dq))) := by
  unfold queryBoundAndPow2Prog
  simp only [PolyClocked.mkPair_eval, PolyClocked.comp_eval, PolyClocked.fst_eval,
    PolyClocked.snd_eval, PolyClocked.const_eval, clog2Pow2Prog_eval, Val.fst_pair, Val.snd_pair,
    PolyClocked.mulUnaryProg_eval, PolyClocked.addUnaryProg_eval, PolyClocked.powConstUnaryProg_eval]
  congr 2
  rw [← Nat.pow_mul, ← Nat.pow_add]
  congr 1; ring

/-- Parallel query-list generator simulating an `AdaptiveLogMachine` across all
`2 ^ M.queryBound x` answer indices. -/
private def adaptiveToParQueriesProg {po : Bool} {O : Val → Bool}
    (M : AdaptiveLogMachine po O) : PolyClocked po O :=
  let qn := queryBoundAndPow2Prog (po := po) (O := O) M.cq M.dq
  let branches := rangeWithEnvProg.comp
    (PolyClocked.mkPair (PolyClocked.snd.comp qn)
      (PolyClocked.mkPair PolyClocked.id (PolyClocked.fst.comp qn)))
  (flatMapListProg (idxToQueriesProg M)).comp branches

/-- Exact query-list evaluation of `adaptiveToParQueriesProg M`. -/
private theorem adaptiveToParQueriesProg_eval {po : Bool} {O : Val → Bool}
    (M : AdaptiveLogMachine po O) (x : Val) :
    valToList ((adaptiveToParQueriesProg M).eval x) =
      (List.range (2 ^ M.queryBound x)).flatMap (fun idx =>
        traceQueriesFrom M.nextQuery M.updateState (M.initState.eval x)
          (natToWord (M.queryBound x) idx)) := by
  unfold adaptiveToParQueriesProg
  simp only [PolyClocked.comp_eval, PolyClocked.mkPair_eval, PolyClocked.fst_eval,
    PolyClocked.snd_eval, PolyClocked.id_eval, queryBoundAndPow2Prog_eval, Val.fst_pair,
    Val.snd_pair, rangeWithEnvProg_eval, flatMapListProg_eval, valToList_listToVal,
    List.flatMap_map]
  apply List.flatMap_congr
  intro idx _
  simp only [idxToQueriesProg, PolyClocked.comp_eval, PolyClocked.mkPair_eval, PolyClocked.fst_eval,
    PolyClocked.snd_eval, Val.fst_pair, Val.snd_pair, natToWordProg_eval]
  change valToList ((traceClampProg M).eval
    (.pair (wordToVal (natToWord (M.queryBound x) idx)) x)).snd = _
  rw [traceClampProg_eval M x (natToWord (M.queryBound x) idx) (by simp),
    Val.snd_pair, valToList_listToVal]

/-- Post-processor step for `adaptiveToParPostProg`: splits off `q` answer bits, compares against
`natToWord q idx`, and records `M.acceptState` when matched. -/
private def adaptivePostStep {po : Bool} {O : Val → Bool}
    (M : AdaptiveLogMachine po O) : PolyClocked po O :=
  let hd := PolyClocked.fst
  let acc := PolyClocked.fst.comp PolyClocked.snd
  let idxVal := PolyClocked.fst.comp hd
  let envX := PolyClocked.fst.comp (PolyClocked.snd.comp hd)
  let envQ := PolyClocked.snd.comp (PolyClocked.snd.comp hd)
  let remBits := PolyClocked.fst.comp acc
  let outBit := PolyClocked.snd.comp acc
  let sp := (PolyClocked.splitAtProg (po := po) (O := O)).comp (PolyClocked.mkPair envQ remBits)
  let chunk := PolyClocked.fst.comp sp
  let rem' := PolyClocked.snd.comp sp
  let ansWord := natToWordProg.comp (PolyClocked.mkPair envQ idxVal)
  let eqAns := PolyClocked.eqVal chunk ansWord
  let finalSt := PolyClocked.fst.comp ((traceClampProg M).comp (PolyClocked.mkPair ansWord envX))
  let accBit := PolyClocked.cond (M.acceptState.comp finalSt)
    (PolyClocked.const (.bit true)) (PolyClocked.const (.bit false))
  let out' := PolyClocked.cond eqAns accBit outBit
  PolyClocked.mkPair rem' out'

/-- Parallel post-processor simulating an `AdaptiveLogMachine` from the flattened parallel oracle
answers. -/
private def adaptiveToParPostProg {po : Bool} {O : Val → Bool}
    (M : AdaptiveLogMachine po O) : PolyClocked po O :=
  let qn := (queryBoundAndPow2Prog (po := po) (O := O) M.cq M.dq).comp PolyClocked.fst
  let branches := rangeWithEnvProg.comp
    (PolyClocked.mkPair (PolyClocked.snd.comp qn)
      (PolyClocked.mkPair PolyClocked.fst (PolyClocked.fst.comp qn)))
  let foldP : PolyClocked po O :=
    PolyClocked.foldListPoly
      (PolyClocked.mkPair PolyClocked.id (PolyClocked.const (.bit false)))
      (adaptivePostStep M) (by
        refine ⟨4, 1, fun inp pref _ => ?_⟩
        have hsp_le : ∀ k v : Val,
            ((PolyClocked.splitAtProg (po := po) (O := O)).eval (.pair k v)).snd.size ≤ v.size := by
          intro k v
          unfold PolyClocked.splitAtProg PolyClocked.splitAtRevProg
          simp only [PolyClocked.comp_eval, PolyClocked.mkPair_eval, PolyClocked.fst_eval,
            PolyClocked.snd_eval, PolyClocked.const_eval, PolyClocked.id_eval,
            PolyClocked.foldListBounded_eval, Val.fst_pair, Val.snd_pair, PolyClocked.cond_eval,
            PolyClocked.evalBool, PolyClocked.isPair_eval, Val.toBool_bit]
          have hf : ∀ (l : List Val) (rev rem : Val),
              (l.foldl (fun (acc : Val) _ => if acc.snd.isPair then
                  Val.pair (.pair acc.snd.fst acc.fst) acc.snd.snd
                else acc) (.pair rev rem)).snd.size ≤ rem.size := by
            intro l; induction l with
            | nil => intro _ rem; exact le_refl _
            | cons _ tl ih =>
              intro rev rem; simp only [List.foldl_cons, Val.snd_pair, Val.fst_pair]
              cases rem with
              | nil => exact ih rev .nil
              | bit b => exact ih rev (.bit b)
              | pair x y =>
                have h1 := ih (.pair x rev) y
                simp only [Val.isPair, ↓reduceIte, Val.fst_pair, Val.snd_pair, Val.size] at h1 ⊢
                omega
          exact hf (valToList k) .nil v
        have hinv : ∀ (l : List Val) (rem : Val) (b : Bool),
            ∃ rem' b',
              l.foldl (fun a h => (adaptivePostStep M).eval (.pair h (.pair a inp.snd)))
                (.pair rem (.bit b)) = .pair rem' (.bit b') ∧
              rem'.size ≤ rem.size := by
          intro l; induction l with
          | nil => intro rem b; exact ⟨rem, b, rfl, le_refl _⟩
          | cons h tl ih =>
            intro rem b
            simp only [List.foldl_cons]
            have hstep : ∃ b1, (adaptivePostStep M).eval (.pair h (.pair (.pair rem (.bit b)) inp.snd)) =
                .pair ((PolyClocked.splitAtProg (po := po) (O := O)).eval (.pair h.snd.snd rem)).snd
                  (.bit b1) := by
              simp only [adaptivePostStep, PolyClocked.mkPair_eval, PolyClocked.comp_eval,
                PolyClocked.fst_eval, PolyClocked.snd_eval, PolyClocked.cond_eval,
                PolyClocked.evalBool, PolyClocked.const_eval, PolyClocked.eqVal_eval,
                Val.fst_pair, Val.snd_pair, Val.toBool_bit]
              split_ifs <;> exact ⟨_, rfl⟩
            obtain ⟨b1, hb1⟩ := hstep
            rw [hb1]
            obtain ⟨rem', b', heq, hsz⟩ := ih _ b1
            exact ⟨rem', b', heq, le_trans hsz (hsp_le h.snd.snd rem)⟩
        simp only [PolyClocked.mkPair_eval, PolyClocked.id_eval, PolyClocked.const_eval]
        obtain ⟨rem', b', heq, hsz⟩ := hinv pref inp.snd false
        rw [heq]
        have hsnd := inp.snd_size_le
        simp only [Val.size, pow_one]; omega)
  PolyClocked.snd.comp (foldP.comp (PolyClocked.mkPair branches PolyClocked.snd))

/-- **Theorem (`inPLogNPRel_subset_inPParNPRel`):**
`P^{NP[O(log n)]} ⊆ P_{||}^{NP}` (uniformly for pure and relativized machines). -/
theorem inPLogNPRel_subset_inPParNPRel {po : Bool} {O : Val → Bool} {L : Val → Bool}
    (hL : InPLogNPRel po O L) : InPParNPRel po O L := by
  obtain ⟨A, hA, M, hM⟩ := hL
  let MP : ParallelQueryMachine po O := ⟨adaptiveToParQueriesProg M, adaptiveToParPostProg M⟩
  refine ⟨A, hA, MP, fun x => ?_⟩
  rw [← hM x]
  let q := M.queryBound x
  let N := 2 ^ q
  let allAns : Word :=
    (List.range N).flatMap (fun idx =>
      (traceQueriesFrom M.nextQuery M.updateState (M.initState.eval x) (natToWord q idx)).map A)
  have hMP_ans : (valToList (MP.queries.eval x)).map A = allAns := by
    simp only [MP, adaptiveToParQueriesProg_eval, List.map_flatMap, allAns, q, N]
  have hPost : MP.post.evalBool (.pair x (wordToVal allAns)) = M.eval A x := by
    unfold MP adaptiveToParPostProg PolyClocked.evalBool
    simp only [PolyClocked.comp_eval, PolyClocked.snd_eval, PolyClocked.mkPair_eval,
      PolyClocked.fst_eval, PolyClocked.foldListPoly_eval, Val.fst_pair, Val.snd_pair,
      queryBoundAndPow2Prog_eval, rangeWithEnvProg_eval, valToList_listToVal,
      PolyClocked.id_eval, PolyClocked.const_eval]
    -- Track the fold over any suffix of indices `[i₀, ..., N - 1]` with matching answer chunks.
    have hfold : ∀ (idxs : List ℕ) (tailBits : Word) (curOut : Bool),
        let segBits := idxs.flatMap (fun idx =>
          (traceQueriesFrom M.nextQuery M.updateState (M.initState.eval x) (natToWord q idx)).map A)
        let res := (idxs.map (fun idx => Val.pair (natToVal idx) (.pair x (natToVal q)))).foldl
          (fun a h => (adaptivePostStep M).eval (.pair h (.pair a (wordToVal allAns))))
          (.pair (wordToVal (segBits ++ tailBits)) (.bit curOut))
        res.fst = wordToVal tailBits ∧
        ((∃ idx ∈ idxs, (traceQueriesFrom M.nextQuery M.updateState (M.initState.eval x)
            (natToWord q idx)).map A = natToWord q idx) →
          res.snd = .bit (M.eval A x)) ∧
        ((∀ idx ∈ idxs, (traceQueriesFrom M.nextQuery M.updateState (M.initState.eval x)
            (natToWord q idx)).map A ≠ natToWord q idx) →
          res.snd = .bit curOut) := by
      intro idxs
      induction idxs with
      | nil =>
        intro tailBits curOut
        refine ⟨rfl, ?_, fun _ => rfl⟩
        rintro ⟨_, hmem, _⟩; cases hmem
      | cons idx rest ih =>
        intro tailBits curOut
        let myAns := (traceQueriesFrom M.nextQuery M.updateState (M.initState.eval x)
          (natToWord q idx)).map A
        have hmyLen : myAns.length = q := by simp [myAns]
        let restBits := rest.flatMap (fun j =>
          (traceQueriesFrom M.nextQuery M.updateState (M.initState.eval x) (natToWord q j)).map A)
        have hseg : (idx :: rest).flatMap (fun j =>
            (traceQueriesFrom M.nextQuery M.updateState (M.initState.eval x) (natToWord q j)).map A) ++
            tailBits = myAns ++ (restBits ++ tailBits) := by
          simp [myAns, restBits, List.flatMap_cons, List.append_assoc]
        have hstep : (adaptivePostStep M).eval
            (.pair (.pair (natToVal idx) (.pair x (natToVal q)))
              (.pair (.pair (wordToVal (myAns ++ (restBits ++ tailBits))) (.bit curOut))
                (wordToVal allAns))) =
            .pair (wordToVal (restBits ++ tailBits))
              (.bit (if myAns = natToWord q idx then M.eval A x else curOut)) := by
          have hwordEq : decide (wordToVal myAns = wordToVal (natToWord q idx)) =
              decide (myAns = natToWord q idx) := by
            apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
            exact ⟨fun h => by simpa using congrArg valToWord h, fun h => by rw [h]⟩
          simp only [adaptivePostStep, PolyClocked.mkPair_eval, PolyClocked.comp_eval,
            PolyClocked.fst_eval, PolyClocked.snd_eval, PolyClocked.cond_eval,
            PolyClocked.evalBool, PolyClocked.const_eval, PolyClocked.eqVal_eval,
            Val.fst_pair, Val.snd_pair, PolyClocked.splitAtProg_eval_word,
            List.take_left' hmyLen, List.drop_left' hmyLen, natToWordProg_eval, hwordEq,
            Val.toBool_bit]
          rw [traceClampProg_eval M x (natToWord q idx) (by simp [q]), Val.fst_pair]
          by_cases hmeq : myAns = natToWord q idx
          · simp only [hmeq, decide_true, ↓reduceIte]
            have hst : runAdaptiveTrace M.initState M.updateState x (natToWord q idx) =
                runAdaptiveOracle M.nextQuery M.updateState A q (M.initState.eval x) := by
              have h1 := runAdaptive_of_trace_match M.nextQuery M.updateState A
                (M.initState.eval x) (natToWord q idx) hmeq
              simpa [runAdaptiveTrace, natToWord_length] using h1
            rw [hst]
            change Val.pair _ (if M.eval A x = true then .bit true else .bit false) = _
            cases M.eval A x <;> rfl
          · simp only [hmeq, decide_false, Bool.false_eq_true, ↓reduceIte]
        simp only [List.map_cons, List.foldl_cons]
        rw [hseg, hstep]
        have hrec := ih tailBits (if myAns = natToWord q idx then M.eval A x else curOut)
        refine ⟨hrec.1, ?_, ?_⟩
        · rintro ⟨j, hj, hjEq⟩
          simp only [List.mem_cons] at hj
          rcases hj with rfl | hjRest
          · by_cases hRestHit : ∃ k ∈ rest, (traceQueriesFrom M.nextQuery M.updateState
                (M.initState.eval x) (natToWord q k)).map A = natToWord q k
            · exact hrec.2.1 hRestHit
            · have hRestHit' : ∀ k ∈ rest, (traceQueriesFrom M.nextQuery M.updateState
                  (M.initState.eval x) (natToWord q k)).map A ≠ natToWord q k :=
                fun k hk hEq => hRestHit ⟨k, hk, hEq⟩
              rw [hrec.2.2 hRestHit']
              split_ifs with h
              · rfl
              · exact absurd hjEq h
          · exact hrec.2.1 ⟨j, hjRest, hjEq⟩
        · intro hnone
          have h0 : myAns ≠ natToWord q idx := hnone idx (by simp)
          have hRest : ∀ k ∈ rest, (traceQueriesFrom M.nextQuery M.updateState
              (M.initState.eval x) (natToWord q k)).map A ≠ natToWord q k :=
            fun k hk => hnone k (by simp [hk])
          rw [hrec.2.2 hRest]
          simp only [h0, ↓reduceIte]
    have h0 := hfold (List.range N) [] false
    simp only [List.append_nil] at h0
    obtain ⟨wStar, hwLen, hwMatch⟩ := exists_matching_trace M.nextQuery M.updateState A q
      (M.initState.eval x)
    have hHit : ∃ idx ∈ List.range N, (traceQueriesFrom M.nextQuery M.updateState
        (M.initState.eval x) (natToWord q idx)).map A = natToWord q idx := by
      refine ⟨wordToNat wStar, List.mem_range.mpr ?_, ?_⟩
      · have := wordToNat_lt wStar; rw [hwLen] at this; exact this
      · rw [← hwLen, natToWord_wordToNat]; exact hwMatch
    have hOut := h0.2.1 hHit
    change (((List.map (fun j => (natToVal j).pair (x.pair (natToVal q))) (List.range N)).foldl
      (fun a h => (adaptivePostStep M).eval (h.pair (a.pair (wordToVal allAns))))
      ((wordToVal allAns).pair (Val.bit false))).snd).toBool = M.eval A x
    rw [hOut, Val.toBool_bit]
  rw [ParallelQueryMachine.eval, hMP_ans]
  exact hPost

/-- Initial state program for binary-search simulation of `P_{||}^{NP}` inside `P^{NP[O(log n)]}`:
state layout is `(.pair x (.pair lo (.pair hi (.pair rem ans))))` with `hi ≥ 1`. -/
private def parToLogInitProg {po : Bool} {O : Val → Bool}
    (Q : PolyClocked po O) (dQ cQ : ℕ) : PolyClocked po O :=
  let lenQ : PolyClocked po O :=
    PolyClocked.foldListAdditive (PolyClocked.const .nil)
      (PolyClocked.mkPair (PolyClocked.const .nil) (PolyClocked.fst.comp PolyClocked.snd)) 2 0 (by
        intro _ a _
        simp only [PolyClocked.mkPair_eval, PolyClocked.const_eval, PolyClocked.comp_eval,
          PolyClocked.fst_eval, PolyClocked.snd_eval, Val.fst_pair, Val.snd_pair, Val.size,
          pow_zero, mul_one]; omega)
  let mVal : PolyClocked po O := lenQ.comp (PolyClocked.mkPair Q (PolyClocked.const .nil))
  let hiVal : PolyClocked po O := PolyClocked.mkPair (PolyClocked.const .nil) mVal
  let remVal : PolyClocked po O :=
    PolyClocked.fst.comp (queryBoundAndPow2Prog (po := po) (O := O) dQ (Nat.clog 2 (cQ + 1)))
  PolyClocked.mkPair PolyClocked.id
    (PolyClocked.mkPair (PolyClocked.const .nil)
      (PolyClocked.mkPair hiVal (PolyClocked.mkPair remVal (PolyClocked.const (.bit false)))))

/-- Next-query program for the `P_{||}^{NP} ⊆ P^{NP[O(log n)]}` binary-search machine querying
`bhwInterleavedPred M A`. -/
private def parToLogNextQueryProg {po : Bool} {O : Val → Bool} : PolyClocked po O :=
  let xVal := PolyClocked.fst
  let s1 := PolyClocked.snd
  let lo := PolyClocked.fst.comp s1
  let s2 := PolyClocked.snd.comp s1
  let hi := PolyClocked.fst.comp s2
  let s3 := PolyClocked.snd.comp s2
  let rem := PolyClocked.fst.comp s3
  let hiPred := PolyClocked.snd.comp hi
  let kVal := PolyClocked.fst.comp
    ((PolyClocked.divMod2UnaryProg (po := po) (O := O)).comp
      ((PolyClocked.addUnaryProg (po := po) (O := O)).comp (PolyClocked.mkPair lo hiPred)))
  let oddIdx := PolyClocked.mkPair (PolyClocked.const .nil)
    ((PolyClocked.addUnaryProg (po := po) (O := O)).comp (PolyClocked.mkPair kVal kVal))
  let evenIdx := (PolyClocked.addUnaryProg (po := po) (O := O)).comp (PolyClocked.mkPair lo lo)
  PolyClocked.mkPair xVal (PolyClocked.cond (PolyClocked.isPair.comp rem) oddIdx evenIdx)

/-- State-update program for the `P_{||}^{NP} ⊆ P^{NP[O(log n)]}` binary-search machine. -/
private def parToLogUpdateProg {po : Bool} {O : Val → Bool} : PolyClocked po O :=
  let st := PolyClocked.fst
  let bit := PolyClocked.snd
  let xVal := PolyClocked.fst.comp st
  let s1 := PolyClocked.snd.comp st
  let lo := PolyClocked.fst.comp s1
  let s2 := PolyClocked.snd.comp s1
  let hi := PolyClocked.fst.comp s2
  let s3 := PolyClocked.snd.comp s2
  let rem := PolyClocked.fst.comp s3
  let ans := PolyClocked.snd.comp s3
  let hiPred := PolyClocked.snd.comp hi
  let kVal := PolyClocked.fst.comp
    ((PolyClocked.divMod2UnaryProg (po := po) (O := O)).comp
      ((PolyClocked.addUnaryProg (po := po) (O := O)).comp (PolyClocked.mkPair lo hiPred)))
  let kPlus1 := PolyClocked.mkPair (PolyClocked.const .nil) kVal
  let remPred := PolyClocked.snd.comp rem
  let lo' := PolyClocked.cond bit kPlus1 lo
  let hi' := PolyClocked.cond bit hi kPlus1
  let bsState := PolyClocked.mkPair xVal
    (PolyClocked.mkPair lo' (PolyClocked.mkPair hi' (PolyClocked.mkPair remPred ans)))
  let finState := PolyClocked.mkPair xVal
    (PolyClocked.mkPair lo (PolyClocked.mkPair hi (PolyClocked.mkPair rem bit)))
  PolyClocked.cond (PolyClocked.isPair.comp rem) bsState finState

/-- **Theorem (`inPParNPRel_subset_inPLogNPRel`):**
`P_{||}^{NP} ⊆ P^{NP[O(log n)]}` via binary search over `bhwInterleavedPred` (uniformly for pure
and relativized machines). -/
theorem inPParNPRel_subset_inPLogNPRel {po : Bool} {O : Val → Bool} {L : Val → Bool}
    (hL : InPParNPRel po O L) : InPLogNPRel po O L := by
  obtain ⟨A, hA, M, hM⟩ := hL
  obtain ⟨cQ, dQ, hQsz⟩ := M.queries.eval_size_le
  let B : Val → Bool := fun p => bhwInterleavedPred M A p.fst (valToNat p.snd)
  have hB : InNPRel po O B := bhw_Z_inNPRel hA M
  let dq0 := Nat.clog 2 (cQ + 1)
  let initP := parToLogInitProg M.queries dQ cQ
  let nextQ := parToLogNextQueryProg (po := po) (O := O)
  let updP := parToLogUpdateProg (po := po) (O := O)
  let accP : PolyClocked po O :=
    PolyClocked.snd.comp (PolyClocked.snd.comp (PolyClocked.snd.comp PolyClocked.snd))
  -- Exact evaluation helpers for `initP`, `nextQ`, `updP`.
  have hinit_eval : ∀ x : Val,
      initP.eval x = .pair x (.pair (natToVal 0)
        (.pair (natToVal ((valToList (M.queries.eval x)).length + 1))
          (.pair (natToVal (dQ * Nat.clog 2 (x.size + 2) + dq0)) (.bit false)))) := by
    intro x
    unfold initP parToLogInitProg
    simp only [PolyClocked.mkPair_eval, PolyClocked.id_eval, PolyClocked.const_eval,
      PolyClocked.comp_eval, PolyClocked.fst_eval, PolyClocked.snd_eval,
      PolyClocked.foldListAdditive_eval, Val.fst_pair, Val.snd_pair,
      queryBoundAndPow2Prog_eval]
    have hlen : ∀ (l : List Val) (n : ℕ),
        l.foldl (fun a _ => Val.pair .nil a) (natToVal n) = natToVal (l.length + n) := by
      intro l; induction l with
      | nil => intro n; simp
      | cons _ tl ih =>
        intro n; simp only [List.foldl_cons, List.length_cons]
        have h1 := ih (n + 1)
        have : tl.length + (n + 1) = tl.length + 1 + n := by omega
        rw [this] at h1; exact h1
    have h0 := hlen (valToList (M.queries.eval x)) 0
    simp only [natToVal, add_zero] at h0
    rw [h0]; rfl
  have hnext_bs : ∀ (x : Val) (lo hi r : ℕ) (ans : Bool), 1 ≤ hi →
      nextQ.eval (.pair x (.pair (natToVal lo) (.pair (natToVal hi)
        (.pair (natToVal (r + 1)) (.bit ans))))) =
      .pair x (natToVal (2 * ((lo + (hi - 1)) / 2) + 1)) := by
    intro x lo hi r ans hhi
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : hi ≠ 0) with ⟨hp, rfl⟩
    unfold nextQ parToLogNextQueryProg
    simp only [PolyClocked.mkPair_eval, PolyClocked.cond_eval, PolyClocked.evalBool,
      PolyClocked.comp_eval, PolyClocked.fst_eval, PolyClocked.snd_eval, PolyClocked.isPair_eval,
      PolyClocked.const_eval, Val.fst_pair, Val.snd_pair, Val.toBool_bit, natToVal, Val.isPair,
      ↓reduceIte, PolyClocked.addUnaryProg_eval, PolyClocked.divMod2UnaryProg_eval]
    have h1 : hp + 1 - 1 = hp := by omega
    have h2 : (lo + hp) / 2 + (lo + hp) / 2 = 2 * ((lo + hp) / 2) := by omega
    rw [h1, h2]
  have hnext_fin : ∀ (x : Val) (lo hi : ℕ) (ans : Bool),
      nextQ.eval (.pair x (.pair (natToVal lo) (.pair (natToVal hi)
        (.pair (natToVal 0) (.bit ans))))) =
      .pair x (natToVal (2 * lo)) := by
    intro x lo hi ans
    unfold nextQ parToLogNextQueryProg
    simp only [PolyClocked.mkPair_eval, PolyClocked.cond_eval, PolyClocked.evalBool,
      PolyClocked.comp_eval, PolyClocked.fst_eval, PolyClocked.snd_eval, PolyClocked.isPair_eval,
      PolyClocked.const_eval, Val.fst_pair, Val.snd_pair, Val.toBool_bit, natToVal, Val.isPair,
      Bool.false_eq_true, ↓reduceIte, PolyClocked.addUnaryProg_eval]
    have : lo + lo = 2 * lo := by omega
    rw [this]
  have hupd_bs : ∀ (x : Val) (lo hi r : ℕ) (ans b : Bool), 1 ≤ hi →
      let k := (lo + (hi - 1)) / 2
      updP.eval (.pair (.pair x (.pair (natToVal lo) (.pair (natToVal hi)
        (.pair (natToVal (r + 1)) (.bit ans))))) (.bit b)) =
      .pair x (.pair (natToVal (if b then k + 1 else lo))
        (.pair (natToVal (if b then hi else k + 1)) (.pair (natToVal r) (.bit ans)))) := by
    intro x lo hi r ans b hhi
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : hi ≠ 0) with ⟨hp, rfl⟩
    unfold updP parToLogUpdateProg
    simp only [PolyClocked.cond_eval, PolyClocked.evalBool, PolyClocked.comp_eval,
      PolyClocked.mkPair_eval, PolyClocked.fst_eval, PolyClocked.snd_eval, PolyClocked.isPair_eval,
      PolyClocked.const_eval, Val.fst_pair, Val.snd_pair, Val.toBool_bit, natToVal, Val.isPair,
      ↓reduceIte, PolyClocked.addUnaryProg_eval, PolyClocked.divMod2UnaryProg_eval]
    have h1 : hp + 1 - 1 = hp := by omega
    rw [h1]; cases b <;> rfl
  have hupd_fin : ∀ (x : Val) (lo hi : ℕ) (ans b : Bool),
      updP.eval (.pair (.pair x (.pair (natToVal lo) (.pair (natToVal hi)
        (.pair (natToVal 0) (.bit ans))))) (.bit b)) =
      .pair x (.pair (natToVal lo) (.pair (natToVal hi) (.pair (natToVal 0) (.bit b)))) := by
    intro x lo hi ans b
    unfold updP parToLogUpdateProg
    simp only [PolyClocked.cond_eval, PolyClocked.evalBool, PolyClocked.comp_eval,
      PolyClocked.mkPair_eval, PolyClocked.fst_eval, PolyClocked.snd_eval, PolyClocked.isPair_eval,
      PolyClocked.const_eval, Val.fst_pair, Val.snd_pair, Val.toBool_bit, natToVal, Val.isPair,
      Bool.false_eq_true, ↓reduceIte]
  -- Unconditional state-size bound for all oracle answer sequences.
  have hst_inv : ∀ (x : Val) (ans : Word) (lo hi r : ℕ) (a0 : Bool),
      lo ≤ hi → 1 ≤ hi →
      ∃ lo' hi' r' a',
        ans.foldl (fun st b => updP.eval (.pair st (.bit b)))
          (.pair x (.pair (natToVal lo) (.pair (natToVal hi) (.pair (natToVal r) (.bit a0))))) =
        .pair x (.pair (natToVal lo') (.pair (natToVal hi') (.pair (natToVal r') (.bit a')))) ∧
        lo' ≤ hi' ∧ 1 ≤ hi' ∧ hi' ≤ hi ∧ r' ≤ r := by
    intro x ans
    induction ans with
    | nil => intro lo hi r a0 hle h1; exact ⟨lo, hi, r, a0, rfl, hle, h1, le_refl _, le_refl _⟩
    | cons b rest ih =>
      intro lo hi r a0 hle h1
      simp only [List.foldl_cons]
      cases r with
      | zero =>
        rw [hupd_fin]
        exact ih lo hi 0 b hle h1
      | succ r' =>
        rw [hupd_bs x lo hi r' a0 b h1]
        let k := (lo + (hi - 1)) / 2
        have hk_le : k + 1 ≤ hi := by omega
        have hk_lo : lo ≤ k + 1 := by omega
        cases b with
        | false =>
          obtain ⟨lo', hi', r'', a', heq, hle', h1', hhi', hr'⟩ :=
            ih lo (k + 1) r' a0 hk_lo (by omega)
          exact ⟨lo', hi', r'', a', heq, hle', h1', by omega, by omega⟩
        | true =>
          obtain ⟨lo', hi', r'', a', heq, hle', h1', hhi', hr'⟩ :=
            ih (k + 1) hi r' a0 hk_le h1
          exact ⟨lo', hi', r'', a', heq, hle', h1', hhi', by omega⟩
  let cs := 4 * cQ + 4 * dQ + 2 * dq0 + 25
  let ds := dQ + 1
  let Mlog : AdaptiveLogMachine po O :=
    { cq := dQ
      dq := dq0 + 1
      initState := initP
      nextQuery := nextQ
      updateState := updP
      acceptState := accP
      cs := cs
      ds := ds
      state_size_le := fun x ans _ => by
        unfold runAdaptiveTrace
        rw [hinit_eval x]
        let m := (valToList (M.queries.eval x)).length
        let r0 := dQ * Nat.clog 2 (x.size + 2) + dq0
        obtain ⟨lo', hi', r', a', heq, hle', _, hhi', hr'⟩ :=
          hst_inv x ans 0 (m + 1) r0 false (Nat.zero_le _) (by omega)
        rw [heq]
        have hm_le : m ≤ cQ * (x.size + 1) ^ dQ :=
          le_trans (Nat.le_of_lt (valToList_length_lt_size (M.queries.eval x))) (hQsz x)
        have hcl_le : Nat.clog 2 (x.size + 2) ≤ x.size + 2 :=
          (Nat.clog_le_iff_le_pow (by omega)).mpr (Nat.le_of_lt Nat.lt_two_pow_self)
        have hpow_dQ : (x.size + 1) ^ dQ ≤ (x.size + 1) ^ ds :=
          pow_le_pow_of_le (by omega) (by omega)
        have hpow_1 : x.size + 1 ≤ (x.size + 1) ^ ds := by
          calc x.size + 1 = (x.size + 1) ^ 1 := (pow_one _).symm
            _ ≤ (x.size + 1) ^ ds := pow_le_pow_of_le (by omega) (by omega)
        have hpow_0 : 1 ≤ (x.size + 1) ^ ds := Nat.one_le_pow ds (x.size + 1) (by omega)
        have hm_ds : m ≤ cQ * (x.size + 1) ^ ds :=
          le_trans hm_le (Nat.mul_le_mul_left cQ hpow_dQ)
        have hdq_ds : dQ * Nat.clog 2 (x.size + 2) ≤ 2 * dQ * (x.size + 1) ^ ds := by
          have h2 : Nat.clog 2 (x.size + 2) ≤ 2 * (x.size + 1) ^ ds := by omega
          calc dQ * Nat.clog 2 (x.size + 2)
              ≤ dQ * (2 * (x.size + 1) ^ ds) := Nat.mul_le_mul_left dQ h2
            _ = 2 * dQ * (x.size + 1) ^ ds := by ring
        simp only [Val.size, natToVal_size]
        dsimp only [cs, r0] at hr' ⊢
        nlinarith }
  refine ⟨B, hB, Mlog, fun x => ?_⟩
  rw [← hM x]
  let qs := valToList (M.queries.eval x)
  let m := qs.length
  let cStar := qs.countP A
  let r0 := dQ * Nat.clog 2 (x.size + 2) + dq0
  have hcLe : cStar ≤ m := List.countP_le_length
  have hm_pow : m + 1 ≤ 2 ^ r0 := by
    have hm_le : m ≤ cQ * (x.size + 1) ^ dQ :=
      le_trans (Nat.le_of_lt (valToList_length_lt_size (M.queries.eval x))) (hQsz x)
    have h1 : m + 1 ≤ (cQ + 1) * (x.size + 2) ^ dQ := by
      have hpos : 1 ≤ (x.size + 2) ^ dQ := Nat.one_le_pow dQ (x.size + 2) (by omega)
      have hpow : (x.size + 1) ^ dQ ≤ (x.size + 2) ^ dQ := Nat.pow_le_pow_left (by omega) dQ
      have hmul : cQ * (x.size + 1) ^ dQ ≤ cQ * (x.size + 2) ^ dQ := Nat.mul_le_mul_left cQ hpow
      rw [Nat.add_mul, one_mul]; omega
    have h2 : cQ + 1 ≤ 2 ^ dq0 := Nat.le_pow_clog (by omega) (cQ + 1)
    have h3 : (x.size + 2) ^ dQ ≤ (2 ^ Nat.clog 2 (x.size + 2)) ^ dQ :=
      Nat.pow_le_pow_left (Nat.le_pow_clog (by omega) (x.size + 2)) dQ
    calc m + 1 ≤ (cQ + 1) * (x.size + 2) ^ dQ := h1
      _ ≤ 2 ^ dq0 * (2 ^ Nat.clog 2 (x.size + 2)) ^ dQ := Nat.mul_le_mul h2 h3
      _ = 2 ^ r0 := by rw [← Nat.pow_mul, ← Nat.pow_add]; congr 1; dsimp only [r0]; ring
  -- Binary-search correctness invariant against oracle `B`.
  have hbs : ∀ (r lo hi : ℕ) (a0 : Bool),
      lo ≤ cStar → cStar < hi → hi - lo ≤ 2 ^ r →
      ∃ hi' : ℕ,
        runAdaptiveOracle nextQ updP B r
          (.pair x (.pair (natToVal lo) (.pair (natToVal hi) (.pair (natToVal r) (.bit a0))))) =
        .pair x (.pair (natToVal cStar) (.pair (natToVal hi') (.pair (natToVal 0) (.bit a0)))) := by
    intro r
    induction r with
    | zero =>
      intro lo hi a0 hlo hhi hspan
      have hEq : lo = cStar := by simp only [pow_zero] at hspan; omega
      subst hEq
      exact ⟨hi, rfl⟩
    | succ r' ih =>
      intro lo hi a0 hlo hhi hspan
      simp only [runAdaptiveOracle]
      have hhi1 : 1 ≤ hi := by omega
      rw [hnext_bs x lo hi r' a0 hhi1]
      let k := (lo + (hi - 1)) / 2
      have hBk : B (.pair x (natToVal (2 * k + 1))) = decide (k + 1 ≤ cStar) := by
        simp only [B, Val.fst_pair, Val.snd_pair, valToNat_natToVal, bhwInterleavedPred]
        have hmod : (2 * k + 1) % 2 = 1 := by omega
        have hdiv : (2 * k + 1) / 2 = k := by omega
        simp only [hmod, ↓reduceIte, hdiv]
        rfl
      rw [hBk, hupd_bs x lo hi r' a0 (decide (k + 1 ≤ cStar)) hhi1]
      by_cases hle : k + 1 ≤ cStar
      · simp only [hle, decide_true, ↓reduceIte]
        exact ih (k + 1) hi a0 hle hhi (by rw [Nat.pow_succ] at hspan; dsimp only [k]; omega)
      · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact ih lo (k + 1) a0 hlo (by omega) (by rw [Nat.pow_succ] at hspan; dsimp only [k]; omega)
  -- Execute `r0 + 1` adaptive queries: `r0` binary-search queries + 1 final evaluation query.
  have hrun_add : ∀ (a b : ℕ) (st : Val),
      runAdaptiveOracle nextQ updP B (a + b) st =
        runAdaptiveOracle nextQ updP B b (runAdaptiveOracle nextQ updP B a st) := by
    intro a; induction a with
    | zero => intro b st; simp [runAdaptiveOracle]
    | succ r ih =>
      intro b st
      have : r + 1 + b = (r + b) + 1 := by omega
      rw [this, runAdaptiveOracle, runAdaptiveOracle, ih b]
  have hqEq : Mlog.queryBound x = r0 + 1 := by
    simp only [AdaptiveLogMachine.queryBound, Mlog, r0]; omega
  unfold AdaptiveLogMachine.eval
  rw [hqEq]
  change accP.evalBool (runAdaptiveOracle nextQ updP B (r0 + 1) (initP.eval x)) = M.eval A x
  rw [hinit_eval x, hrun_add r0 1]
  obtain ⟨hi', hbsEq⟩ := hbs r0 0 (m + 1) false (Nat.zero_le _) (by omega) (by omega)
  rw [hbsEq]
  simp only [runAdaptiveOracle]
  rw [hnext_fin x cStar hi' false]
  have hBfin : B (.pair x (natToVal (2 * cStar))) = M.eval A x := by
    simpa [B, cStar, qs] using (bhw_Z_exact M A x (2 * cStar)).2.1 rfl
  rw [hBfin, hupd_fin]
  simp only [accP, PolyClocked.evalBool, PolyClocked.comp_eval, PolyClocked.snd_eval,
    Val.snd_pair, Val.toBool_bit]

/-- **Equivalence Theorem (`inPParNPRel_iff_inPLogNPRel`):**
`P_{||}^{NP} = P^{NP[O(log n)]}` (`Θ₂^P`) uniformly for pure and relativized machines. -/
theorem inPParNPRel_iff_inPLogNPRel {po : Bool} {O : Val → Bool} (L : Val → Bool) :
    InPParNPRel po O L ↔ InPLogNPRel po O L :=
  ⟨inPParNPRel_subset_inPLogNPRel, inPLogNPRel_subset_inPParNPRel⟩

/-- Unrelativized `P_{||}^{NP} = P^{NP[O(log n)]}` (`Θ₂^P`). -/
theorem inPParNP_iff_inPLogNP (L : Val → Bool) : InPParNP L ↔ InPLogNP L :=
  inPParNPRel_iff_inPLogNPRel L

/-- `P^{NP[O(log n)]} ⊆ PP` uniformly for pure and relativized machines. -/
theorem inPLogNPRel_subset_inPPRel {po : Bool} {O : Val → Bool} {L : Val → Bool}
    (hL : InPLogNPRel po O L) : InPPRel po O L :=
  inPParNPRel_subset_inPPRel (inPLogNPRel_subset_inPParNPRel hL)

/-- **BHW (1991) Flagship Theorem 2 (Relativized `Θ₂^P ⊆ PP` and `BH ⊆ PP`):**
For every oracle `O`, `P_{||}^{NP^O} = P^{NP^O[O(log n)]} ⊆ PP^O` and `∀ k, BH_k^O ⊆ PP^O`. -/
theorem bhw91_rel_theta2_and_bh_subset_pp (po : Bool) (O : Val → Bool) :
    (∀ L, InPParNPRel po O L ↔ InPLogNPRel po O L) ∧
    (∀ L, InPParNPRel po O L → InPPRel po O L) ∧
    (∀ L, InPLogNPRel po O L → InPPRel po O L) ∧
    (∀ k L, InBHRel po O k L → InPPRel po O L) :=
  ⟨inPParNPRel_iff_inPLogNPRel,
   fun _ h => inPParNPRel_subset_inPPRel h,
   fun _ h => inPLogNPRel_subset_inPPRel h,
   fun k _ h => inBHRel_subset_inPPRel k h⟩

/-- **BHW (1991) Flagship Theorem 2 (Unrelativized `Θ₂^P ⊆ PP` and `BH ⊆ PP`):**
`P_{||}^{NP} = P^{NP[O(log n)]} ⊆ PP` and `∀ k, BH_k ⊆ PP`. -/
theorem bhw91_theta2_and_bh_subset_pp :
    (∀ L, InPParNP L ↔ InPLogNP L) ∧
    (∀ L, InPParNP L → InPP L) ∧
    (∀ L, InPLogNP L → InPP L) ∧
    (∀ k L, InBH k L → InPP L) :=
  bhw91_rel_theta2_and_bh_subset_pp true (fun _ => false)

end PNP.BHW91ParityReductionAndTheta2Core
