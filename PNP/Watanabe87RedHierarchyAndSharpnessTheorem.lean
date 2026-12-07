/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under the Apache License, Version 2.0 or the MIT license, at your option.
-/
import PNP.Watanabe87ECompletenessSeparationCore
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Watanabe (1987) Complete `E`-Completeness Lattice, `P = NP` Collapse Contrast, and Sharpness Witnesses

This module completes the unconditional separation of polynomial-time completeness degrees in concrete
exponential time `E = DTIME(2^{O(n)})` following Osamu Watanabe, *"A comparison of polynomial time
completeness notions"*, *Theoretical Computer Science* **54**(2–3):249–265 (1987),
`doi:10.1016/0304-3975(87)90132-0`, together with Ladner–Lynch–Selman (1975) and
Homer–Kurtz–Royer (1993):

1. **Section 1 (`Comp_{btt}(E) ⊊ Comp_{tt}(E)`):** Dynamic-arity copy encoding `dynCopy x i`
   producing `|x| + 17` equal-length copies of `x`, proving `∃ A, IsComplete InE RedDTT A ∧
   IsComplete InE RedTT A ∧ ¬ IsComplete InE RedBTT A`.
2. **Section 2 (`Comp_{ctt}(E) ⊥ Comp_{dtt}(E)`):** Disjunctive vs. conjunctive incomparability
   in `E` via a single-query long-kill strategy and exact De Morgan complement duality:
   `∃ A, IsComplete InE (RedKDTT 2) A ∧ IsComplete InE RedDTT A ∧ ¬ IsComplete InE RedCTT A` and
   `∃ A, IsComplete InE (RedKCTT 2) A ∧ IsComplete InE RedCTT A ∧ ¬ IsComplete InE RedDTT A`.
3. **Section 3 (`Comp_{tt}(E) ⊊ Comp_T(E)`):** Adaptive binary-search witness encoding
   (`leafWord`, `bitWord`, `incBitsFixed`, `selectWitness`) separating adaptive Turing completeness
   from non-adaptive truth-table completeness in `E`.
4. **Section 4 (Complete Watanabe `E`-Completeness Lattice & `P = NP` Collapse Contrast):**
   Packages all unconditional separations into `watanabe87_complete_E_lattice` and contrasts them
   against the conditional collapse `P = NP → ∀ A ∈ InNP, nontrivial → (RedM-complete ↔ RedT-complete)`.
5. **Section 5 (Kernel-Checked `decide`/`rfl` Sharpness Witnesses & Diagonalization Traces):**
   Exact finite query-tree vs. non-adaptive truth-table separations (`adaptiveSearch4`), Boolean
   `ctt`/`dtt` non-monotonicity witnesses, and concrete `rfl`/`decide` evaluations of the diagonalization
   machinery on small stage indices `e = 0, 1, 2`.
-/

namespace PNP.Watanabe87RedHierarchyAndSharpnessTheorem

open PNP.Watanabe87PolyReducibilityCore
open PNP.Watanabe87ECompletenessSeparationCore

/-! ## Section 1: Watanabe (1987) `Comp_{btt}(E) ⊊ Comp_{tt}(E)` -/

/-- `PolyFn` converting a binary word `fstWord z` to unary `List.replicate (bitsToNat (fstWord z)) false`
whenever `bitsToNat (fstWord z) ≤ (sndWord z).length`, capped at `(sndWord z).length` otherwise. -/
theorem polyFn_bitsToUnaryCapped :
    PolyFn (fun z : Word =>
      (fstWord z).reverse.foldl
        (fun acc b =>
          let nxt := (if b then [false] else []) ++ acc ++ acc
          if nxt.length ≤ (sndWord z).length then nxt else sndWord z)
        []) := by
  let stepFn : Word → Word → Bool → Word := fun z acc b =>
    let nxt := (if b then [false] else []) ++ acc ++ acc
    if nxt.length ≤ (sndWord z).length then nxt else sndWord z
  have hstep : PolyFn (fun p => stepFn (fstWord p) (fstWord (sndWord p))
      (isTrueHead (sndWord (sndWord p)))) := by
    let zE := polyFn_fst polyFn_id
    let accE := polyFn_fst (polyFn_snd polyFn_id)
    let bE := polyFn_snd (polyFn_snd polyFn_id)
    let capE := polyFn_snd zE
    let preE := polyFn_ite bE (polyFn_const [false]) (polyFn_const [])
    let nxtE := polyFn_append (polyFn_append preE accE) accE
    let leE := polyFn_comp polyFn_lenLe (polyFn_pair nxtE capE)
    exact polyFn_of_eq (polyFn_ite leE nxtE capE) fun p => by
      have hith : ∀ b : Bool, isTrueHead [b] = b := by intro b; cases b <;> rfl
      dsimp only [stepFn]
      simp only [fstWord_pairWord, sndWord_pairWord, hith]
      cases isTrueHead (sndWord (sndWord p)) <;> simp
  exact polyFn_boundedLoop (polyFn_comp polyFn_reverse (polyFn_fst polyFn_id)) (polyFn_const []) hstep
    (fun z acc => acc.length ≤ (sndWord z).length) 2 1
    (fun z acc h => by have := sndWord_length_le z; simp only [Nat.pow_one]; omega)
    (fun _ => Nat.zero_le _)
    (fun z acc b _ => by
      dsimp only [stepFn]
      by_cases h : (((if b then [false] else []) ++ acc ++ acc).length ≤ (sndWord z).length)
      · simp only [h, ↓reduceIte]
      · simp only [h, ↓reduceIte]; exact Nat.le_refl _)

/-- Exact evaluation of the capped binary-to-unary fold whenever `bitsToNat bs ≤ cap.length`. -/
theorem bitsToUnaryCapped_eq :
    ∀ (bs cap : Word), bitsToNat bs ≤ cap.length →
      bs.reverse.foldl
        (fun acc b =>
          let nxt := (if b then [false] else []) ++ acc ++ acc
          if nxt.length ≤ cap.length then nxt else cap)
        [] = List.replicate (bitsToNat bs) false
  | [], _, _ => rfl
  | b :: bs, cap, hle => by
      have hsub : bitsToNat bs ≤ cap.length := by
        cases b <;> simp [bitsToNat] at hle ⊢ <;> omega
      rw [List.reverse_cons, List.foldl_append, bitsToUnaryCapped_eq bs cap hsub]
      simp only [List.foldl_cons, List.foldl_nil]
      cases b with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append]
          have hrep : List.replicate (bitsToNat bs) false ++ List.replicate (bitsToNat bs) false =
              List.replicate (bitsToNat (false :: bs)) false := by
            rw [← List.replicate_add]; congr 1; simp [bitsToNat]; omega
          rw [hrep]; simp [hle]
      | true =>
          simp only [↓reduceIte]
          have hrep : [false] ++ List.replicate (bitsToNat bs) false ++ List.replicate (bitsToNat bs) false =
              List.replicate (bitsToNat (true :: bs)) false := by
            have h1 : [false] = List.replicate 1 false := rfl
            rw [h1, ← List.replicate_add, ← List.replicate_add]
            congr 1; simp [bitsToNat]; omega
          rw [hrep]; simp [hle]

/-- `PolyFn` computing `List.replicate (decodeCode1 (stageOfLen w.length)) false`. -/
theorem polyFn_stageCode1Unary :
    PolyFn (fun w : Word => List.replicate (decodeCode1 (stageOfLen w.length)) false) := by
  let capF : Word → Word := fun w => false :: (w ++ w)
  have hcap : PolyFn capF := polyFn_consBit false (polyFn_append polyFn_id polyFn_id)
  have hbits : PolyFn (fun w : Word => fstWord (natToBits (stageOfLen w.length))) :=
    polyFn_fst polyFn_stageBits
  exact polyFn_of_eq (polyFn_comp polyFn_bitsToUnaryCapped (polyFn_pair hbits hcap)) fun w => by
    simp only [fstWord_pairWord, sndWord_pairWord]
    have h1 := decodeCode1_le (stageOfLen w.length)
    have h2 := stageOfLen_le w.length
    have hle : bitsToNat (fstWord (natToBits (stageOfLen w.length))) ≤ (capF w).length := by
      simp only [decodeCode1] at h1; simp only [capF, List.length_cons, List.length_append]; omega
    exact bitsToUnaryCapped_eq _ _ hle

/-- Tower lower bound: `4 * e + 2 < tower e` for every stage `e`. -/
theorem four_mul_add_two_lt_tower (e : Nat) : 4 * e + 2 < tower e := by
  have h2n : ∀ n : Nat, 4 ≤ n → 2 * n < 2 ^ n := by
    intro n; induction n with
    | zero => omega
    | succ k ih =>
        intro hk
        by_cases h4 : 4 ≤ k
        · have := ih h4; rw [Nat.pow_succ]; omega
        · have hk3 : k = 3 := by omega
          subst hk3; decide
  induction e with
  | zero => decide
  | succ e ih =>
      have h16 := tower_ge_16 e
      have hlt := h2n (tower e) (by omega)
      simp only [tower]; omega

/-- Dynamic-arity pigeonhole bound: whenever `tower e ≤ 2 * x.length + 17`, stage `e`'s query bound
`(decodeCode3 e).1` is strictly less than the number of dynamic copies `x.length + 17`. -/
theorem decodeCode3_fst_lt_dynCopies {e : Nat} {x : Word} (h : tower e ≤ 2 * x.length + 17) :
    (decodeCode3 e).1 < x.length + 17 := by
  have h1 : (decodeCode3 e).1 ≤ 2 * e + 1 := decodeCode1_le e
  have h2 := four_mul_add_two_lt_tower e
  omega

/-- Dynamic-arity padded copy encoding: for `i < x.length + 17`, all `x.length + 17` copies of `x`
share the identical odd length `2 * x.length + 17 ≥ 17`. -/
def dynCopy (x : Word) (i : Nat) : Word :=
  oneHotTag (x.length + 17) i ++ x

/-- Length of `dynCopy x i` is `2 * x.length + 17` for every `i < x.length + 17`. -/
theorem dynCopy_length {x : Word} {i : Nat} (hi : i < x.length + 17) :
    (dynCopy x i).length = 2 * x.length + 17 := by
  simp only [dynCopy, List.length_append, oneHotTag_length hi]; omega

/-- Stage-`e` truncated query list for `Comp_{btt}(E) ⊊ Comp_{tt}(E)`, using `(decodeCode3 e).1`
as the dynamic query cap and `(decodeCode3 e).2.1` as the query generator code. -/
def sepBTT_Q (e : Nat) : List Word :=
  (decodeWordList (simStage (fun n => (decodeCode3 n).2.1) e)).take (decodeCode3 e).1

/-- Concrete `RedDTT`-complete (hence `RedTT`-complete) language `sepBTT_A ∈ InE` defeating every
`≤_{btt}^p` reduction from `sepBTT_B`. -/
def sepBTT_A (w : Word) : Bool :=
  if w.length < 17 ∨ w.length % 2 = 0 then false
  else
    let m := (w.length + 17) / 2
    let tag := w.take m
    let x := w.drop m
    if isOneHotTag tag then
      if oneHotIdx tag == findFreeCopyIdx m x (sepBTT_Q (stageOfLen w.length)) then
        universalELang x
      else false
    else false

/-- Evaluation of `sepBTT_A` on a valid `dynCopy x i` (`i < x.length + 17`). -/
theorem sepBTT_A_dynCopy {x : Word} {i : Nat} (hi : i < x.length + 17) :
    sepBTT_A (dynCopy x i) =
      if i = findFreeCopyIdx (x.length + 17) x (sepBTT_Q (stageOfLen (2 * x.length + 17))) then
        universalELang x
      else false := by
  have hlen := dynCopy_length hi
  have hbad : ¬ (2 * x.length + 17 < 17 ∨ (2 * x.length + 17) % 2 = 0) := by omega
  have hm : (2 * x.length + 17 + 17) / 2 = x.length + 17 := by omega
  have htag : (dynCopy x i).take (x.length + 17) = oneHotTag (x.length + 17) i := by
    simp only [dynCopy, List.take_left' (oneHotTag_length hi)]
  have hx : (dynCopy x i).drop (x.length + 17) = x := by
    simp only [dynCopy, List.drop_left' (oneHotTag_length hi)]
  simp only [sepBTT_A, hlen, hbad, ↓reduceIte, hm, htag, isOneHotTag_oneHotTag, oneHotIdx_oneHotTag, hx]
  by_cases heq : i = findFreeCopyIdx (x.length + 17) x (sepBTT_Q (stageOfLen (2 * x.length + 17))) <;>
    simp [heq]

/-- Every query `q ∈ sepBTT_Q e` of length `≥ tower e` is answered `false` by `sepBTT_A`. -/
theorem sepBTT_A_false_on_Q (e : Nat) {q : Word} (hq : q ∈ sepBTT_Q e) (hge : tower e ≤ q.length) :
    sepBTT_A q = false := by
  have hmem_wl : q ∈ decodeWordList (simStage (fun n => (decodeCode3 n).2.1) e) := List.mem_of_mem_take hq
  have hlt_wl : q.length < (simStage (fun n => (decodeCode3 n).2.1) e).length :=
    decodeWordList_mem_length_lt hmem_wl
  have hlt_next : q.length < tower (e + 1) := Nat.lt_trans hlt_wl (simStage_length_lt_tower_succ _ e)
  have hst : stageOfLen q.length = e := stageOfLen_unique hge hlt_next
  dsimp only [sepBTT_A]
  by_cases hbad : q.length < 17 ∨ q.length % 2 = 0
  · simp [hbad]
  · simp only [hbad, ↓reduceIte]
    cases htag_ok : isOneHotTag (q.take ((q.length + 17) / 2)) with
    | false => rfl
    | true =>
        simp only [↓reduceIte, hst]
        set m := (q.length + 17) / 2
        set x := q.drop m
        have hq_eq_2x : q.length = 2 * x.length + 17 := by
          simp only [x, List.length_drop, m]; omega
        have hm_eq : m = x.length + 17 := by simp only [m]; omega
        have htake_len : (q.take m).length = m := by simp [m]; omega
        obtain ⟨_, htag_eq⟩ := oneHotTag_of_isOneHotTag htag_ok
        rw [htake_len] at htag_eq
        have hq_eq : q = oneHotTag m (oneHotIdx (q.take m)) ++ x := by
          conv_lhs => rw [← List.take_append_drop m q, htag_eq]
        have hcap_lt : (sepBTT_Q e).length < m := by
          have h1 := List.length_take_le (i := (decodeCode3 e).1)
            (l := decodeWordList (simStage (fun n => (decodeCode3 n).2.1) e))
          have h2 := decodeCode3_fst_lt_dynCopies (e := e) (x := x) (by omega)
          simp only [sepBTT_Q]; omega
        have hspec := findFreeCopyIdx_spec (m := m) (payload := x) (qs := sepBTT_Q e) hcap_lt
        have hne : oneHotIdx (q.take m) ≠ findFreeCopyIdx m x (sepBTT_Q e) := by
          intro heq; rw [heq] at hq_eq; exact hspec.2 (hq_eq ▸ hq)
        have hbeq : (oneHotIdx (q.take m) == findFreeCopyIdx m x (sepBTT_Q e)) = false := beq_false_of_ne hne
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]

/-- `sepBTT_A` belongs to concrete `InE`. -/
theorem sepBTT_A_inE : InE sepBTT_A := by
  rw [← expFn_iff_inE]
  have hcodeQ : PolyFn (fun w : Word => fstWord (sndWord (natToBits (stageOfLen w.length)))) :=
    polyFn_fst (polyFn_snd polyFn_stageBits)
  have hsim := expFn_simStage (codeFn := fun n => (decodeCode3 n).2.1) hcodeQ fun w _ => rfl
  have hwlQ : ExpFn (fun w : Word => encodeWordList (if 16 ≤ w.length then sepBTT_Q (stageOfLen w.length) else [])) :=
    expFn_of_eq (expFn_poly_comp_exp polyFn_wordList_take
      (expFn_pair hsim (expFn_of_polyFn polyFn_stageCode1Unary))) fun w => by
      by_cases hw : 16 ≤ w.length
      · simp [hw, sepBTT_Q, decodeCode3, decodeCode1]
      · simp [hw, decodeWordList, decodeWordListAux]
  have hmF : PolyFn (fun w : Word => List.replicate ((w.length + 17) / 2) false) :=
    polyFn_of_eq (polyFn_fst (polyFn_comp polyFn_div2Pair (polyFn_append polyFn_id
      (polyFn_const (List.replicate 17 false))))) fun w => by simp
  have hsplit := polyFn_comp polyFn_splitAtLen (polyFn_pair polyFn_id hmF)
  have htagP : PolyFn (fun w : Word => w.take ((w.length + 17) / 2)) :=
    polyFn_of_eq (polyFn_fst hsplit) fun w => by simp
  have hxP : PolyFn (fun w : Word => w.drop ((w.length + 17) / 2)) :=
    polyFn_of_eq (polyFn_snd hsplit) fun w => by simp
  have hparse := polyFn_comp polyFn_oneHotParse htagP
  have hidxE := expFn_findFreeCopyIdx hmF hxP hwlQ (fun _ => by simp)
  have hge17 := expFn_of_polyFn (polyFn_comp polyFn_lenLe
    (polyFn_pair (polyFn_const (List.replicate 17 false)) polyFn_id))
  have hodd := expFn_of_polyFn (polyFn_snd polyFn_div2Pair)
  have hokTag := expFn_of_polyFn (polyFn_fst hparse)
  have hmatch := expFn_eqWord (expFn_of_polyFn (polyFn_snd hparse)) hidxE
  have huE : ExpFn (fun w : Word => [universalELang (w.drop ((w.length + 17) / 2))]) :=
    expFn_comp_linear (expFn_iff_inE.mpr universalELang_inE) hxP 1 0 (fun w => by simp)
  exact expFn_of_eq
    (expFn_ite hge17 (expFn_ite hodd (expFn_ite hokTag (expFn_ite hmatch huE (expFn_const [false]))
      (expFn_const [false])) (expFn_const [false])) (expFn_const [false])) fun w => by
    have hith : ∀ b : Bool, isTrueHead [b] = b := by intro b; cases b <;> rfl
    simp only [fstWord_pairWord, sndWord_pairWord, hith, List.length_replicate, sepBTT_A]
    by_cases h17 : 17 ≤ w.length
    · by_cases hmod : w.length % 2 = 1
      · have h1 : ¬ w.length < 17 := by omega
        have hw16 : 16 ≤ w.length := by omega
        simp only [h17, hmod, decide_true, ↓reduceIte, h1, hw16, false_or, Nat.one_ne_zero]
        cases ht : isOneHotTag (w.take ((w.length + 17) / 2)) with
        | false => simp
        | true =>
            simp only [↓reduceIte, decodeWordList_encodeWordList]
            have hrep_eq : (List.replicate (oneHotIdx (w.take ((w.length + 17) / 2))) false ==
                List.replicate (findFreeCopyIdx ((w.length + 17) / 2) (w.drop ((w.length + 17) / 2))
                  (sepBTT_Q (stageOfLen w.length))) false) =
                (oneHotIdx (w.take ((w.length + 17) / 2)) ==
                  findFreeCopyIdx ((w.length + 17) / 2) (w.drop ((w.length + 17) / 2))
                    (sepBTT_Q (stageOfLen w.length))) := by
              rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]
              constructor
              · intro h; have := congrArg List.length h; simpa using this
              · intro h; rw [h]
            rw [hrep_eq]
            cases (oneHotIdx (w.take ((w.length + 17) / 2)) ==
              findFreeCopyIdx ((w.length + 17) / 2) (w.drop ((w.length + 17) / 2))
                (sepBTT_Q (stageOfLen w.length))) <;> simp
      · have hbad : w.length < 17 ∨ w.length % 2 = 0 := Or.inr (by omega)
        simp [h17, hmod, hbad]
    · have hbad : w.length < 17 ∨ w.length % 2 = 0 := Or.inl (by omega)
      simp [h17, hbad]

/-- `sepBTT_A` is `RedDTT`-complete (and hence `RedTT`-complete) for `InE`. -/
theorem sepBTT_A_complete : IsComplete InE RedDTT sepBTT_A ∧ IsComplete InE RedTT sepBTT_A := by
  have hred : RedDTT universalELang sepBTT_A := by
    let qs : Word → List Word := fun x => (List.range (x.length + 17)).reverse.map (dynCopy x)
    let stepFn : Word → Word → Bool → Word := fun x acc _ =>
      let rem := fstWord acc
      let curI := fstWord (sndWord acc)
      let out := sndWord (sndWord acc)
      if rem.isEmpty then acc
      else pairWord rem.tail (pairWord (false :: curI) (pairWord (curI ++ (true :: rem.tail) ++ x) out))
    have hstep : PolyFn (fun z => stepFn (fstWord z) (fstWord (sndWord z))
        (isTrueHead (sndWord (sndWord z)))) := by
      let xE := polyFn_fst polyFn_id
      let accE := polyFn_fst (polyFn_snd polyFn_id)
      let remE := polyFn_fst accE
      let curIE := polyFn_fst (polyFn_snd accE)
      let outE := polyFn_snd (polyFn_snd accE)
      let candE := polyFn_append (polyFn_append curIE (polyFn_consBit true (polyFn_tailW remE))) xE
      exact polyFn_of_eq
        (polyFn_ite (polyFn_isNil remE) accE
          (polyFn_pair (polyFn_tailW remE) (polyFn_pair (polyFn_consBit false curIE) (polyFn_pair candE outE))))
        fun z => by
          dsimp only [stepFn]
          cases (fstWord (fstWord (sndWord z))).isEmpty <;> simp [isTrueHead]
    have hmP : PolyFn (fun x : Word => List.replicate (x.length + 17) false) :=
      polyFn_of_eq (polyFn_append (polyFn_const (List.replicate 16 false)) (polyFn_replicate_mul 1)) fun x => by
        rw [← List.replicate_add]; congr 1; omega
    have hloop := polyFn_boundedLoop hmP (polyFn_pair hmP (polyFn_const (pairWord [] []))) hstep
      (fun x acc => ∃ i : Nat, i ≤ x.length + 17 ∧
        (fstWord acc).length = x.length + 17 - i ∧
        (fstWord (sndWord acc)).length = i ∧
        (sndWord (sndWord acc)).length ≤ i * (4 * x.length + 35) ∧
        acc.length ≤ 2 * (x.length + 17) + 2 * (x.length + 17) +
          (x.length + 17) * (4 * x.length + 35) + 4)
      1000 2
      (fun x acc h => by
        rcases h with ⟨_, _, _, _, _, hlen⟩
        have hsq : (x.length + 1) ^ 2 = (x.length + 1) * (x.length + 1) := sq _
        nlinarith)
      (fun x => ⟨0, Nat.zero_le _, by simp, by simp, by simp, by simp [pairWord_length]; nlinarith⟩)
      (fun x acc _ h => by
        rcases h with ⟨i, hi, hr, hc, ho, hlen_acc⟩
        dsimp only [stepFn]
        cases hrem : fstWord acc with
        | nil =>
            simp only [List.isEmpty_nil, ↓reduceIte]
            exact ⟨i, hi, hr, hc, ho, hlen_acc⟩
        | cons r rs =>
            rw [hrem, List.length_cons] at hr
            have hi1 : i + 1 ≤ x.length + 17 := by omega
            simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, fstWord_pairWord, sndWord_pairWord,
              List.tail_cons, List.length_cons, pairWord_length, List.length_append]
            refine ⟨i + 1, hi1, by omega, by omega, ?_, ?_⟩
            · have : (i + 1) * (4 * x.length + 35) = i * (4 * x.length + 35) + (4 * x.length + 35) := by
                rw [Nat.add_mul, Nat.one_mul]
              omega
            · have hmul : (i + 1) * (4 * x.length + 35) ≤ (x.length + 17) * (4 * x.length + 35) :=
                Nat.mul_le_mul_right _ hi1
              have : (i + 1) * (4 * x.length + 35) = i * (4 * x.length + 35) + (4 * x.length + 35) := by
                rw [Nat.add_mul, Nat.one_mul]
              omega)
    have hfold : ∀ (r : Nat) (loopW x : Word) (i : Nat) (out : List Word),
        loopW.length = r → i + r = x.length + 17 →
        sndWord (sndWord (loopW.foldl (stepFn x)
          (pairWord (List.replicate r false) (pairWord (List.replicate i false) (encodeWordList out))))) =
        encodeWordList (((List.range r).map (· + i)).reverse.map (dynCopy x) ++ out) := by
      intro r; induction r with
      | zero => intro l x i out hl _; cases l <;> simp at hl ⊢
      | succ r ih =>
          intro l x i out hl hsum
          cases l with | nil => simp at hl | cons c cs =>
          have hsub : x.length + 17 - 1 - i = r := by omega
          have hcand : List.replicate i false ++ true :: List.replicate r false ++ x = dynCopy x i := by
            simp only [dynCopy, oneHotTag, hsub, List.append_assoc, List.cons_append, List.nil_append]
          have hs : stepFn x (pairWord (false :: List.replicate r false)
              (pairWord (List.replicate i false) (encodeWordList out))) c =
              pairWord (List.replicate r false) (pairWord (List.replicate (i + 1) false)
                (encodeWordList (dynCopy x i :: out))) := by
            simp only [stepFn, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons, Bool.false_eq_true,
              ↓reduceIte, List.tail_cons, hcand, encodeWordList_cons]
            rw [← List.replicate_succ]
          rw [List.foldl_cons, List.replicate_succ, hs, ih cs x (i + 1) (dynCopy x i :: out)
            (by simp at hl; omega) (by omega)]
          congr 1
          have hrange : (List.range (r + 1)).map (· + i) = i :: (List.range r).map (· + (i + 1)) := by
            rw [List.range_succ_eq_map, List.map_cons, Nat.zero_add, List.map_map]
            congr 1; apply List.map_congr_left; intro a _; simp [Function.comp]; omega
          rw [hrange, List.reverse_cons, List.map_append, List.map_singleton, List.append_assoc]
          rfl
    have hqs_poly : PolyFn (fun x : Word => encodeWordList (qs x)) :=
      polyFn_of_eq (polyFn_snd (polyFn_snd hloop)) fun x => by
        have hf := hfold (x.length + 17) (List.replicate (x.length + 17) false) x 0 []
          (by simp) (by omega)
        simp only [List.replicate_zero, encodeWordList_nil, List.append_nil] at hf
        simpa [qs] using hf
    refine ⟨qs, hqs_poly, fun x => ?_⟩
    set e := stageOfLen (2 * x.length + 17)
    have hte : tower e ≤ 2 * x.length + 17 := (stageOfLen_spec (by omega : 16 ≤ 2 * x.length + 17)).1
    have hcap_lt : (sepBTT_Q e).length < x.length + 17 := by
      have h1 := List.length_take_le (i := (decodeCode3 e).1)
        (l := decodeWordList (simStage (fun n => (decodeCode3 n).2.1) e))
      have h2 := decodeCode3_fst_lt_dynCopies (e := e) (x := x) hte
      simp only [sepBTT_Q]; omega
    set iStar := findFreeCopyIdx (x.length + 17) x (sepBTT_Q e)
    have hsp := findFreeCopyIdx_spec (m := x.length + 17) (payload := x) (qs := sepBTT_Q e) hcap_lt
    rw [Bool.eq_iff_iff]
    simp only [qs, List.any_eq_true, List.mem_map, List.mem_reverse, List.mem_range, id_eq]
    constructor
    · intro hu
      refine ⟨sepBTT_A (dynCopy x iStar), ⟨dynCopy x iStar, ⟨iStar, hsp.1, rfl⟩, rfl⟩, ?_⟩
      rw [sepBTT_A_dynCopy hsp.1]; simp [e, hu]
    · rintro ⟨_, ⟨_, ⟨i, hi, rfl⟩, rfl⟩, hA⟩
      rw [sepBTT_A_dynCopy hi] at hA
      split_ifs at hA with heq
      exact hA
  have hdtt : IsComplete InE RedDTT sepBTT_A :=
    ⟨sepBTT_A_inE, fun B hB => redDTT_trans (redM_imp_redDTT (universalELang_m_complete.2 B hB)) hred⟩
  exact ⟨hdtt, ⟨sepBTT_A_inE, fun B hB => redDTT_imp_redTT (hdtt.2 B hB)⟩⟩

/-- Diagonal test language `sepBTT_B ∈ InE` defeating every `≤_{btt}^p` reduction to `sepBTT_A`. -/
def sepBTT_B (w : Word) : Bool :=
  if 16 ≤ w.length ∧ w == List.replicate (tower (stageOfLen w.length)) false then
    let e := stageOfLen w.length
    let ans := (sepBTT_Q e).map (fun q => if q.length < tower e then sepBTT_A q else false)
    match evalOW (stageBud e) (fun _ => false) [pairWord w ans] (decodeProg (decodeCode3 e).2.2) with
    | none => true
    | some (v, _, _) => !(isTrueHead v)
  else false

/-- `sepBTT_B` belongs to concrete `InE`. -/
theorem sepBTT_B_inE : InE sepBTT_B := by
  rw [← expFn_iff_inE]
  have hcodeQ : PolyFn (fun w : Word => fstWord (sndWord (natToBits (stageOfLen w.length)))) :=
    polyFn_fst (polyFn_snd polyFn_stageBits)
  have hcodeEv : PolyFn (fun w : Word => fstWord (sndWord (sndWord (natToBits (stageOfLen w.length))))) :=
    polyFn_fst (polyFn_snd (polyFn_snd polyFn_stageBits))
  have hsimQ := expFn_simStage (codeFn := fun n => (decodeCode3 n).2.1) hcodeQ fun w _ => rfl
  have hwlQ : ExpFn (fun w : Word => encodeWordList (if 16 ≤ w.length then sepBTT_Q (stageOfLen w.length) else [])) :=
    expFn_of_eq (expFn_poly_comp_exp polyFn_wordList_take
      (expFn_pair hsimQ (expFn_of_polyFn polyFn_stageCode1Unary))) fun w => by
      by_cases hw : 16 ≤ w.length
      · simp [hw, sepBTT_Q, decodeCode3, decodeCode1]
      · simp [hw, decodeWordList, decodeWordListAux]
  have hans := expFn_evalShortQueries sepBTT_A_inE hwlQ polyFn_stageAnchorGuarded fun w => by
    by_cases hw : 16 ≤ w.length
    · simpa [hw] using (stageOfLen_spec hw).1
    · simp [hw]
  have hsimEv := expFn_simProg (expFn_of_polyFn hcodeEv) (expFn_pair expFn_id hans) expFn_stageBudget
  have hbitE := expFn_ite (expFn_isNil hsimEv) (expFn_const [true])
    (expFn_ite (expFn_tailW hsimEv) (expFn_const [false]) (expFn_const [true]))
  have hge16 : ExpFn (fun w : Word => [decide (16 ≤ w.length)]) :=
    expFn_of_polyFn (polyFn_of_eq (polyFn_comp polyFn_lenLe (polyFn_pair (polyFn_const (List.replicate 16 false))
      polyFn_id)) fun w => by simp)
  have heqAnc := expFn_eqWord expFn_id (expFn_of_polyFn polyFn_stageAnchor)
  exact expFn_of_eq (expFn_ite hge16 (expFn_ite heqAnc hbitE (expFn_const [false])) (expFn_const [false])) fun w => by
    have hith : ∀ b : Bool, isTrueHead [b] = b := by intro b; cases b <;> rfl
    simp only [hith, sepBTT_B]
    by_cases hw : 16 ≤ w.length
    · simp only [hw, decide_true, ↓reduceIte, true_and, List.length_replicate, decodeWordList_encodeWordList]
      by_cases hanc : (w == List.replicate (tower (stageOfLen w.length)) false) = true
      · simp only [hanc, ↓reduceIte, decodeCode3]
        cases evalOW (stageBud (stageOfLen w.length)) (fun _ => false)
          [pairWord w ((sepBTT_Q (stageOfLen w.length)).map
            (fun q => if q.length < tower (stageOfLen w.length) then sepBTT_A q else false))]
          (decodeProg (bitsToNat (fstWord (sndWord (sndWord (natToBits (stageOfLen w.length))))))) with
        | none => rfl
        | some res =>
            rcases res with ⟨v, r, q⟩
            simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons]
            cases v with | nil => rfl | cons b _ => cases b <;> rfl
      · have hanc' : (w == List.replicate (tower (stageOfLen w.length)) false) = false := Bool.eq_false_iff.mpr hanc
        simp [hanc']
    · simp [hw]

/-- No `≤_{btt}^p` reduction reduces `sepBTT_B` to `sepBTT_A`. -/
theorem sepBTT_B_not_redBTT : ¬ RedBTT sepBTT_B sepBTT_A := by
  rintro ⟨k, qs, ev, ⟨wq⟩, ⟨wev⟩, hqlen, hspec⟩
  let cTot := (wev.coeff + 1) * (wq.coeff + 5) ^ wev.deg + wq.coeff + 1
  let dTot := max wq.deg (max wq.deg 1 * wev.deg)
  obtain ⟨E₀, hE₀⟩ := exists_stage_dominating_poly cTot dTot
  obtain ⟨e, he_ge, hcode⟩ := exists_stage_code3 k (encodeProg wq.prog) (encodeProg wev.prog) E₀
  have hk_eq : (decodeCode3 e).1 = k := by rw [hcode]
  have hcode1 : (decodeCode3 e).2.1 = encodeProg wq.prog := by rw [hcode]
  have hcode2 : (decodeCode3 e).2.2 = encodeProg wev.prog := by rw [hcode]
  let z := List.replicate (tower e) false
  have hz_len : z.length = tower e := List.length_replicate
  have h16 := tower_ge_16 e
  have hbud_all := hE₀ e he_ge
  have hbud_q : wq.coeff * (z.length + 1) ^ wq.deg ≤ stageBud e := by
    rw [hz_len]
    have hpow : (tower e + 1) ^ wq.deg ≤ (tower e + 1) ^ dTot :=
      Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
    have hmul : wq.coeff * (tower e + 1) ^ wq.deg ≤ cTot * (tower e + 1) ^ dTot :=
      Nat.mul_le_mul (by dsimp only [cTot]; omega) hpow
    exact Nat.le_trans hmul hbud_all
  obtain ⟨rq, hrq⟩ := wq.spec z
  have hq_mono := evalOW_fuel_mono hbud_q hrq
  have hsim_eq : simStage (fun n => (decodeCode3 n).2.1) e = encodeWordList (qs z) := by
    simp [simStage, hcode1, decodeProg_encodeProg, z, hq_mono]
  have hQ_eq : sepBTT_Q e = qs z := by
    simp only [sepBTT_Q, hk_eq, hsim_eq, decodeWordList_encodeWordList]
    exact List.take_of_length_le (hqlen z)
  have hans_eq : (sepBTT_Q e).map (fun q => if q.length < tower e then sepBTT_A q else false) =
      (qs z).map sepBTT_A := by
    rw [hQ_eq]
    apply List.map_congr_left
    intro q hq
    by_cases hlt : q.length < tower e
    · simp [hlt]
    · simp only [hlt, ↓reduceIte]
      exact (sepBTT_A_false_on_Q e (hQ_eq.symm ▸ hq) (Nat.le_of_not_lt hlt)).symm
  have hrq_le := evalOW_fuel_le hrq
  obtain ⟨_, hwl_len, _⟩ := evalOW_bounds hrq
  simp only [envMax_singleton, hz_len] at hwl_len
  have harg_len : (pairWord z ((qs z).map sepBTT_A)).length + 1 ≤
      (wq.coeff + 5) * (tower e + 1) ^ max wq.deg 1 := by
    have hq_le_wl : (qs z).length ≤ (encodeWordList (qs z)).length := list_length_le_encodeWordList (qs z)
    have ht_pow : tower e + 1 ≤ (tower e + 1) ^ max wq.deg 1 := by
      calc tower e + 1 = (tower e + 1) ^ 1 := (Nat.pow_one _).symm
        _ ≤ (tower e + 1) ^ max wq.deg 1 := Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
    have hq_pow : (tower e + 1) ^ wq.deg ≤ (tower e + 1) ^ max wq.deg 1 :=
      Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
    have hmul_q : wq.coeff * (tower e + 1) ^ wq.deg ≤ wq.coeff * (tower e + 1) ^ max wq.deg 1 :=
      Nat.mul_le_mul_left _ hq_pow
    have hadd_mul : (wq.coeff + 5) * (tower e + 1) ^ max wq.deg 1 =
        wq.coeff * (tower e + 1) ^ max wq.deg 1 + 5 * (tower e + 1) ^ max wq.deg 1 := Nat.add_mul _ _ _
    simp only [pairWord_length, hz_len, List.length_map]; omega
  have hbud_ev : wev.coeff * ((pairWord z ((qs z).map sepBTT_A)).length + 1) ^ wev.deg ≤ stageBud e := by
    have hpow : ((pairWord z ((qs z).map sepBTT_A)).length + 1) ^ wev.deg ≤
        (wq.coeff + 5) ^ wev.deg * (tower e + 1) ^ dTot := by
      calc ((pairWord z ((qs z).map sepBTT_A)).length + 1) ^ wev.deg
          ≤ ((wq.coeff + 5) * (tower e + 1) ^ max wq.deg 1) ^ wev.deg := Nat.pow_le_pow_left harg_len _
        _ = (wq.coeff + 5) ^ wev.deg * ((tower e + 1) ^ max wq.deg 1) ^ wev.deg := Nat.mul_pow _ _ _
        _ = (wq.coeff + 5) ^ wev.deg * (tower e + 1) ^ (max wq.deg 1 * wev.deg) := by rw [← Nat.pow_mul]
        _ ≤ (wq.coeff + 5) ^ wev.deg * (tower e + 1) ^ dTot :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _))
    have hc_le : wev.coeff * (wq.coeff + 5) ^ wev.deg ≤ cTot := by
      have h1 : wev.coeff * (wq.coeff + 5) ^ wev.deg ≤ (wev.coeff + 1) * (wq.coeff + 5) ^ wev.deg :=
        Nat.mul_le_mul_right _ (by omega)
      dsimp only [cTot]; omega
    have hmul : wev.coeff * ((pairWord z ((qs z).map sepBTT_A)).length + 1) ^ wev.deg ≤
        cTot * (tower e + 1) ^ dTot := by
      calc wev.coeff * ((pairWord z ((qs z).map sepBTT_A)).length + 1) ^ wev.deg
          ≤ wev.coeff * ((wq.coeff + 5) ^ wev.deg * (tower e + 1) ^ dTot) := Nat.mul_le_mul_left _ hpow
        _ = (wev.coeff * (wq.coeff + 5) ^ wev.deg) * (tower e + 1) ^ dTot := by ring
        _ ≤ cTot * (tower e + 1) ^ dTot := Nat.mul_le_mul_right _ hc_le
    exact Nat.le_trans hmul hbud_all
  obtain ⟨rev, hrev⟩ := wev.spec (pairWord z ((qs z).map sepBTT_A))
  simp only [fstWord_pairWord, sndWord_pairWord] at hrev
  have hev_mono := evalOW_fuel_mono hbud_ev hrev
  have hBz : sepBTT_B z = !(ev z ((qs z).map sepBTT_A)) := by
    simp only [sepBTT_B, hz_len, h16, stageOfLen_tower, z, beq_self_eq_true, and_self, ↓reduceIte,
      hans_eq, hcode2, decodeProg_encodeProg, hev_mono]
    cases ev z ((qs z).map sepBTT_A) <;> rfl
  have hcontr := hspec z
  rw [hBz] at hcontr
  cases h : ev z ((qs z).map sepBTT_A) <;> rw [h] at hcontr <;> cases hcontr

/-- **Watanabe (1987) Unbounded vs. Bounded Truth-Table Completeness (`Comp_{btt}(E) ⊊ Comp_{tt}(E)`)**:
There exists `A ∈ InE` that is `≤_{dtt}^p`-complete (hence `≤_{tt}^p`-complete) for `InE` yet NOT
`≤_{btt}^p`-complete for `InE`. -/
theorem watanabe87_btt_strict_sub_tt_inE :
    ∃ A : Lang, IsComplete InE RedDTT A ∧ IsComplete InE RedTT A ∧ ¬ IsComplete InE RedBTT A := by
  obtain ⟨hdtt, htt⟩ := sepBTT_A_complete
  refine ⟨sepBTT_A, hdtt, htt, fun hcomp => ?_⟩
  exact sepBTT_B_not_redBTT (hcomp.2 sepBTT_B sepBTT_B_inE)

/-! ## Section 2: Watanabe (1987) `Comp_{ctt}(E) ⊥ Comp_{dtt}(E)` -/

/-- `PolyFn` finding the first query `q ∈ decodeWordList (fstWord z)` with `(sndWord z).length ≤ q.length`,
returning `pairWord [true] q` if found and `pairWord [false] []` otherwise. -/
theorem polyFn_wordList_findGe :
    PolyFn (fun z : Word =>
      match (decodeWordList (fstWord z)).find? (fun q => decide ((sndWord z).length ≤ q.length)) with
      | none => pairWord [false] []
      | some q => pairWord [true] q) := by
  let stepFn : Word → Word → Bool → Word := fun z acc _ =>
    let rem := fstWord acc
    let res := sndWord acc
    if isTrueHead (fstWord res) then acc
    else if pairWord (fstWord rem) (sndWord rem) == rem then
      if decide ((sndWord z).length ≤ (fstWord rem).length) then
        pairWord (sndWord rem) (pairWord [true] (fstWord rem))
      else pairWord (sndWord rem) res
    else acc
  have hstep : PolyFn (fun p => stepFn (fstWord p) (fstWord (sndWord p))
      (isTrueHead (sndWord (sndWord p)))) := by
    let zE := polyFn_fst polyFn_id
    let accE := polyFn_fst (polyFn_snd polyFn_id)
    let remE := polyFn_fst accE
    let resE := polyFn_snd accE
    let validE := polyFn_eqWord (polyFn_pair (polyFn_fst remE) (polyFn_snd remE)) remE
    let geE := polyFn_comp polyFn_lenLe (polyFn_pair (polyFn_snd zE) (polyFn_fst remE))
    exact polyFn_of_eq
      (polyFn_ite (polyFn_fst resE) accE
        (polyFn_ite validE
          (polyFn_ite geE (polyFn_pair (polyFn_snd remE) (polyFn_pair (polyFn_const [true]) (polyFn_fst remE)))
            (polyFn_pair (polyFn_snd remE) resE))
          accE))
      fun p => by
        have hith : ∀ b : Bool, isTrueHead [b] = b := by intro b; cases b <;> rfl
        dsimp only [stepFn]; simp only [fstWord_pairWord, sndWord_pairWord, hith]
  have hloop := polyFn_boundedLoop (polyFn_fst polyFn_id)
    (polyFn_pair (polyFn_fst polyFn_id) (polyFn_const (pairWord [false] []))) hstep
    (fun z acc => (fstWord acc).length ≤ (fstWord z).length ∧
      (fstWord (sndWord acc)).length = 1 ∧
      (sndWord (sndWord acc)).length ≤ (fstWord z).length ∧
      (sndWord acc).length ≤ (fstWord z).length + 3 ∧
      acc.length ≤ 3 * z.length + 4)
    5 1
    (fun z acc h => by have := h.2.2.2.2; simp only [Nat.pow_one]; omega)
    (fun z => by
      have hf := fstWord_length_le z
      refine ⟨by simp, by simp, by simp, by simp [pairWord_length], ?_⟩
      simp only [pairWord_length, List.length_singleton, List.length_nil]; omega)
    (fun z acc _ h => by
      rcases h with ⟨h1, h2, h3, h4, h5⟩; dsimp only [stepFn]
      have hf := fstWord_length_le z
      cases isTrueHead (fstWord (sndWord acc)) with
      | true => simp only [↓reduceIte]; exact ⟨h1, h2, h3, h4, h5⟩
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases (pairWord (fstWord (fstWord acc)) (sndWord (fstWord acc)) == fstWord acc) with
          | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨h1, h2, h3, h4, h5⟩
          | true =>
              have hhd := Nat.le_trans (fstWord_length_le (fstWord acc)) h1
              have htl := Nat.le_trans (sndWord_length_le (fstWord acc)) h1
              simp only [↓reduceIte]
              split_ifs
              · simp only [fstWord_pairWord, sndWord_pairWord, List.length_singleton, pairWord_length]
                exact ⟨htl, trivial, hhd, by omega, by omega⟩
              · simp only [fstWord_pairWord, sndWord_pairWord, pairWord_length]
                exact ⟨htl, h2, h3, h4, by omega⟩)
  have hfold : ∀ (k : Nat) (loopW z rem : Word), loopW.length = k → rem.length ≤ k →
      sndWord (loopW.foldl (stepFn z) (pairWord rem (pairWord [false] []))) =
        match (decodeWordList rem).find? (fun q => decide ((sndWord z).length ≤ q.length)) with
        | none => pairWord [false] []
        | some q => pairWord [true] q := by
    intro k; induction k with
    | zero => intro l z rem hl hr; cases l <;> cases rem <;> simp [decodeWordList, decodeWordListAux] at hl hr ⊢
    | succ k ih =>
        intro l z rem hl hr; cases l with | nil => simp at hl | cons c cs =>
        by_cases hv : pairWord (fstWord rem) (sndWord rem) = rem
        · obtain ⟨hdec, hlt⟩ := decodeWordList_of_isValidPair hv
          rw [hdec, List.find?_cons]
          by_cases hge : (sndWord z).length ≤ (fstWord rem).length
          · have hs : stepFn z (pairWord rem (pairWord [false] [])) c =
                pairWord (sndWord rem) (pairWord [true] (fstWord rem)) := by
              simp [stepFn, hv, hge, isTrueHead]
            have hfix : ∀ (m : Word) (r0 q0 : Word),
                m.foldl (stepFn z) (pairWord r0 (pairWord [true] q0)) = pairWord r0 (pairWord [true] q0) := by
              intro m; induction m with
              | nil => intro _ _; rfl
              | cons d ds ihd =>
                  intro r0 q0
                  have h1 : stepFn z (pairWord r0 (pairWord [true] q0)) d =
                      pairWord r0 (pairWord [true] q0) := by simp [stepFn, isTrueHead]
                  rw [List.foldl_cons, h1, ihd]
            rw [List.foldl_cons, hs, hfix, sndWord_pairWord]; simp [hge]
          · have hs : stepFn z (pairWord rem (pairWord [false] [])) c =
                pairWord (sndWord rem) (pairWord [false] []) := by
              simp [stepFn, hv, hge, isTrueHead]
            rw [List.foldl_cons, hs, ih cs z (sndWord rem) (by simp at hl; omega) (by omega)]; simp [hge]
        · have hdec := decodeWordList_of_not_isValidPair hv
          have hfix : ∀ m : Word, m.foldl (stepFn z) (pairWord rem (pairWord [false] [])) =
              pairWord rem (pairWord [false] []) := by
            intro m; induction m with
            | nil => rfl
            | cons d ds ihd =>
                have h1 : stepFn z (pairWord rem (pairWord [false] [])) d =
                    pairWord rem (pairWord [false] []) := by simp [stepFn, hv, isTrueHead]
                rw [List.foldl_cons, h1, ihd]
          rw [hfix, sndWord_pairWord, hdec]; rfl
  exact polyFn_of_eq (polyFn_snd hloop) fun z =>
    hfold (fstWord z).length (fstWord z) z (fstWord z) rfl (Nat.le_refl _)

/-- Stage-`e` query list generated by `decodeCode1 e` for `Comp_{ctt}(E) ⊥ Comp_{dtt}(E)`. -/
def sepDTT_Q (e : Nat) : List Word :=
  decodeWordList (simStage decodeCode1 e)

/-- First long query (`length ≥ tower e`) in `sepDTT_Q e`, if any. -/
def sepDTT_kill (e : Nat) : Option Word :=
  (sepDTT_Q e).find? (fun q => decide (tower e ≤ q.length))

/-- Concrete `2-dtt`-complete language `sepDTT_A ∈ InE` defeating every `≤_{ctt}^p` reduction
from `sepDTT_B` (reusing `copyWord 1 i x`, `i ∈ {0, 1}`). -/
def sepDTT_A (w : Word) : Bool :=
  if w.length < 18 then false
  else
    let tag := w.take 2
    let rest := w.drop 2
    if isOneHotTag tag && (rest.take 16 == List.replicate 16 false) then
      let i := oneHotIdx tag
      let x := rest.drop 16
      let target := if sepDTT_kill (stageOfLen w.length) == some (copyWord 1 0 x) then 1 else 0
      if i == target then universalELang x else false
    else false

/-- Evaluation of `sepDTT_A` on `copyWord 1 i x` (`i < 2`). -/
theorem sepDTT_A_copyWord {i : Nat} (hi : i < 2) (x : Word) :
    sepDTT_A (copyWord 1 i x) =
      if i = (if sepDTT_kill (stageOfLen (x.length + 18)) = some (copyWord 1 0 x) then 1 else 0) then
        universalELang x
      else false := by
  have hlen : (copyWord 1 i x).length = x.length + 18 := by
    have := copyWord_length (k := 1) hi x; omega
  have htag : (copyWord 1 i x).take 2 = oneHotTag 2 i := by
    simp only [copyWord, List.append_assoc, List.take_left' (oneHotTag_length (m := 2) hi)]
  have hrest : (copyWord 1 i x).drop 2 = List.replicate 16 false ++ x := by
    simp only [copyWord, List.append_assoc, List.drop_left' (oneHotTag_length (m := 2) hi)]
  have hpad : ((copyWord 1 i x).drop 2).take 16 = List.replicate 16 false := by
    rw [hrest, List.take_left' (by simp : (List.replicate 16 false).length = 16)]
  have hx : ((copyWord 1 i x).drop 2).drop 16 = x := by
    rw [hrest, List.drop_left' (by simp : (List.replicate 16 false).length = 16)]
  have hlt : ¬ x.length + 18 < 18 := by omega
  simp only [sepDTT_A, hlen, hlt, ↓reduceIte, htag, isOneHotTag_oneHotTag, hpad, beq_self_eq_true,
    Bool.and_self, oneHotIdx_oneHotTag, hx]
  by_cases hk : sepDTT_kill (stageOfLen (x.length + 18)) = some (copyWord 1 0 x) <;>
    simp [hk]

/-- If `sepDTT_kill e = some q₀`, then `sepDTT_A q₀ = false`! -/
theorem sepDTT_A_false_on_kill {e : Nat} {q₀ : Word} (hk : sepDTT_kill e = some q₀) :
    sepDTT_A q₀ = false := by
  have hmem : q₀ ∈ sepDTT_Q e := List.mem_of_find?_eq_some hk
  have hge : tower e ≤ q₀.length := by simpa using List.find?_some hk
  have hlt_wl : q₀.length < (simStage decodeCode1 e).length := decodeWordList_mem_length_lt hmem
  have hlt_next : q₀.length < tower (e + 1) := Nat.lt_trans hlt_wl (simStage_length_lt_tower_succ _ e)
  have hst : stageOfLen q₀.length = e := stageOfLen_unique hge hlt_next
  dsimp only [sepDTT_A]
  by_cases hlen : q₀.length < 18
  · simp [hlen]
  · simp only [hlen, ↓reduceIte]
    cases hgood : (isOneHotTag (q₀.take 2) && ((q₀.drop 2).take 16 == List.replicate 16 false)) with
    | false => rfl
    | true =>
        simp only [↓reduceIte, hst, hk]
        simp only [Bool.and_eq_true, beq_iff_eq] at hgood
        obtain ⟨htag_ok, hpad⟩ := hgood
        obtain ⟨hi_lt, htag_eq⟩ := oneHotTag_of_isOneHotTag htag_ok
        have htake_len : (q₀.take 2).length = 2 := by simp; omega
        rw [htake_len] at hi_lt htag_eq
        set x := (q₀.drop 2).drop 16
        have hq_eq : q₀ = copyWord 1 (oneHotIdx (q₀.take 2)) x := by
          simp only [copyWord, List.append_assoc]
          conv_lhs => rw [← List.take_append_drop 2 q₀, htag_eq]
          congr 1; conv_lhs => rw [← List.take_append_drop 16 (q₀.drop 2), hpad]
        have hi01 : oneHotIdx (q₀.take 2) = 0 ∨ oneHotIdx (q₀.take 2) = 1 := by omega
        rcases hi01 with hi0 | hi1
        · rw [hi0]; rw [hi0] at hq_eq; simp [hq_eq]
        · have hne : q₀ ≠ copyWord 1 0 x := by
            intro heq; rw [hq_eq, hi1] at heq
            simp only [copyWord, List.append_assoc] at heq
            have h1 := oneHotTag_inj (List.append_cancel_right heq)
            omega
          simp [hi1, hne]

/-- `sepDTT_A` belongs to concrete `InE`. -/
theorem sepDTT_A_inE : InE sepDTT_A := by
  rw [← expFn_iff_inE]
  have hcode1 : PolyFn (fun w : Word => fstWord (natToBits (stageOfLen w.length))) := polyFn_fst polyFn_stageBits
  have hsim := expFn_simStage (codeFn := decodeCode1) hcode1 fun w _ => rfl
  have hkill := expFn_poly_comp_exp polyFn_wordList_findGe
    (expFn_pair hsim (expFn_of_polyFn polyFn_stageAnchorGuarded))
  have htagP : PolyFn (fun w : Word => w.take 2) :=
    polyFn_of_eq (polyFn_fst (polyFn_comp polyFn_splitAtLen (polyFn_pair polyFn_id
      (polyFn_const [false, false])))) fun w => by simp
  have hrestP : PolyFn (fun w : Word => w.drop 2) :=
    polyFn_of_eq (polyFn_snd (polyFn_comp polyFn_splitAtLen (polyFn_pair polyFn_id
      (polyFn_const [false, false])))) fun w => by simp
  have hpadP : PolyFn (fun w : Word => (w.drop 2).take 16) :=
    polyFn_of_eq (polyFn_fst (polyFn_comp polyFn_splitAtLen (polyFn_pair hrestP
      (polyFn_const (List.replicate 16 false))))) fun w => by simp
  have hxP : PolyFn (fun w : Word => (w.drop 2).drop 16) :=
    polyFn_of_eq (polyFn_snd (polyFn_comp polyFn_splitAtLen (polyFn_pair hrestP
      (polyFn_const (List.replicate 16 false))))) fun w => by simp
  have hcopy0P : PolyFn (fun w : Word => copyWord 1 0 ((w.drop 2).drop 16)) :=
    polyFn_append (polyFn_const (oneHotTag 2 0 ++ List.replicate 16 false)) hxP
  have hparse := polyFn_comp polyFn_oneHotParse htagP
  have hok1 := expFn_of_polyFn (polyFn_comp polyFn_lenLe
    (polyFn_pair (polyFn_const (List.replicate 18 false)) polyFn_id))
  have hok2 := expFn_of_polyFn (polyFn_fst hparse)
  have hok3 := expFn_of_polyFn (polyFn_eqWord hpadP (polyFn_const (List.replicate 16 false)))
  have hkill0 := expFn_ite (expFn_fst hkill) (expFn_eqWord (expFn_snd hkill) (expFn_of_polyFn hcopy0P))
    (expFn_const [false])
  have htarget := expFn_ite hkill0 (expFn_const [false]) (expFn_const [])
  have hmatch := expFn_eqWord (expFn_of_polyFn (polyFn_snd hparse)) htarget
  have huE : ExpFn (fun w : Word => [universalELang ((w.drop 2).drop 16)]) :=
    expFn_comp_linear (expFn_iff_inE.mpr universalELang_inE) hxP 1 0 (fun w => by simp)
  exact expFn_of_eq
    (expFn_ite hok1 (expFn_ite hok2 (expFn_ite hok3 (expFn_ite hmatch huE (expFn_const [false]))
      (expFn_const [false])) (expFn_const [false])) (expFn_const [false])) fun w => by
    have hith : ∀ b : Bool, isTrueHead [b] = b := by intro b; cases b <;> rfl
    simp only [fstWord_pairWord, sndWord_pairWord, hith, List.length_replicate, sepDTT_A]
    by_cases h18 : 18 ≤ w.length
    · have hw16 : 16 ≤ w.length := by omega
      have hnl : ¬ w.length < 18 := by omega
      simp only [h18, decide_true, ↓reduceIte, hnl, hw16]
      cases ht : isOneHotTag (w.take 2) with
      | false => simp
      | true =>
          cases hp : ((w.drop 2).take 16 == List.replicate 16 false) with
          | false => simp
          | true =>
              simp only [Bool.and_self, ↓reduceIte, List.length_replicate]
              have hkill_eq : (decodeWordList (simStage decodeCode1 (stageOfLen w.length))).find?
                  (fun q => decide (tower (stageOfLen w.length) ≤ q.length)) =
                  sepDTT_kill (stageOfLen w.length) := rfl
              rw [hkill_eq]
              have hopt_none : ∀ w₀ : Word, (none == some w₀) = false := fun _ => rfl
              have hopt_some : ∀ w₁ w₂ : Word, (some w₁ == some w₂) = (w₁ == w₂) := fun _ _ => rfl
              cases hopt : sepDTT_kill (stageOfLen w.length) with
              | none =>
                  simp only [fstWord_pairWord, hith, Bool.false_eq_true, ↓reduceIte, hopt_none]
                  cases oneHotIdx (w.take 2) <;> simp
              | some q₀ =>
                  simp only [fstWord_pairWord, sndWord_pairWord, hith, ↓reduceIte, hopt_some]
                  by_cases heq : q₀ = copyWord 1 0 ((w.drop 2).drop 16)
                  · simp only [heq, beq_self_eq_true, ↓reduceIte]
                    cases hidx : oneHotIdx (w.take 2) with
                    | zero => simp
                    | succ n =>
                        cases n with
                        | zero => simp
                        | succ m =>
                            have hne1 : (m + 2 == 1) = false := beq_false_of_ne (by omega)
                            simp [List.replicate_succ, hne1]
                  · have hbeq : (q₀ == copyWord 1 0 ((w.drop 2).drop 16)) = false := beq_false_of_ne heq
                    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
                    cases oneHotIdx (w.take 2) <;> simp
    · have hlt : w.length < 18 := by omega
      simp [h18, hlt]

/-- `sepDTT_A` is `2-dtt`-complete (and hence `dtt`-complete) for `InE`. -/
theorem sepDTT_A_complete :
    IsComplete InE (RedKDTT 2) sepDTT_A ∧ IsComplete InE RedDTT sepDTT_A := by
  have hred : RedKDTT 2 universalELang sepDTT_A := by
    let qs : Word → List Word := fun x => [copyWord 1 0 x, copyWord 1 1 x]
    have hqs : PolyFn (fun x => encodeWordList (qs x)) :=
      polyFn_pair (polyFn_append (polyFn_const (oneHotTag 2 0 ++ List.replicate 16 false)) polyFn_id)
        (polyFn_pair (polyFn_append (polyFn_const (oneHotTag 2 1 ++ List.replicate 16 false)) polyFn_id)
          (polyFn_const []))
    refine ⟨qs, hqs, fun _ => Nat.le_refl 2, fun x => ?_⟩
    have h0 := sepDTT_A_copyWord (i := 0) (by decide) x
    have h1 := sepDTT_A_copyWord (i := 1) (by decide) x
    simp only [qs, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id_eq, Bool.or_false, h0, h1]
    by_cases hk : sepDTT_kill (stageOfLen (x.length + 18)) = some (copyWord 1 0 x) <;> simp [hk]
  have h2dtt : IsComplete InE (RedKDTT 2) sepDTT_A :=
    ⟨sepDTT_A_inE, fun B hB => redM_comp_redKDTT (universalELang_m_complete.2 B hB) hred⟩
  exact ⟨h2dtt, ⟨sepDTT_A_inE, fun B hB => redKDTT_imp_redDTT (h2dtt.2 B hB)⟩⟩

/-- Diagonal test language `sepDTT_B ∈ InE` witnessing `¬ RedCTT sepDTT_B sepDTT_A`. -/
def sepDTT_B (w : Word) : Bool :=
  if 16 ≤ w.length ∧ w == List.replicate (tower (stageOfLen w.length)) false then
    let e := stageOfLen w.length
    if (sepDTT_kill e).isSome then true
    else !(((sepDTT_Q e).map (fun q => if q.length < tower e then sepDTT_A q else false)).all id)
  else false

/-- `sepDTT_B` belongs to concrete `InE`. -/
theorem sepDTT_B_inE : InE sepDTT_B := by
  rw [← expFn_iff_inE]
  have hcode1 : PolyFn (fun w : Word => fstWord (natToBits (stageOfLen w.length))) := polyFn_fst polyFn_stageBits
  have hsim := expFn_simStage (codeFn := decodeCode1) hcode1 fun w _ => rfl
  have hkill := expFn_poly_comp_exp polyFn_wordList_findGe
    (expFn_pair hsim (expFn_of_polyFn polyFn_stageAnchorGuarded))
  have hans := expFn_evalShortQueries sepDTT_A_inE hsim polyFn_stageAnchorGuarded fun w => by
    by_cases hw : 16 ≤ w.length
    · simpa [hw] using (stageOfLen_spec hw).1
    · simp [hw]
  have hall := expFn_poly_comp_exp polyFn_snd_all_true (expFn_pair (expFn_const []) hans)
  have hbitE := expFn_ite (expFn_fst hkill) (expFn_const [true]) (expFn_notBool hall)
  have hge16 : ExpFn (fun w : Word => [decide (16 ≤ w.length)]) :=
    expFn_of_polyFn (polyFn_of_eq (polyFn_comp polyFn_lenLe (polyFn_pair (polyFn_const (List.replicate 16 false))
      polyFn_id)) fun w => by simp)
  have heqAnc := expFn_eqWord expFn_id (expFn_of_polyFn polyFn_stageAnchor)
  exact expFn_of_eq (expFn_ite hge16 (expFn_ite heqAnc hbitE (expFn_const [false])) (expFn_const [false])) fun w => by
    have hith : ∀ b : Bool, isTrueHead [b] = b := by intro b; cases b <;> rfl
    simp only [hith, sepDTT_B]
    by_cases hw : 16 ≤ w.length
    · simp only [hw, decide_true, ↓reduceIte, true_and, List.length_replicate]
      by_cases hanc : (w == List.replicate (tower (stageOfLen w.length)) false) = true
      · simp only [hanc, ↓reduceIte, fstWord_pairWord, sndWord_pairWord, List.length_replicate]
        have hkill_eq : (decodeWordList (simStage decodeCode1 (stageOfLen w.length))).find?
            (fun q => decide (tower (stageOfLen w.length) ≤ q.length)) =
            sepDTT_kill (stageOfLen w.length) := rfl
        rw [hkill_eq]
        cases hopt : sepDTT_kill (stageOfLen w.length) with
        | none => simp [fstWord_pairWord, hith, sepDTT_Q]
        | some q₀ => simp [fstWord_pairWord, hith]
      · have hanc' : (w == List.replicate (tower (stageOfLen w.length)) false) = false := Bool.eq_false_iff.mpr hanc
        simp [hanc']
    · simp [hw]

/-- No `≤_{ctt}^p` reduction reduces `sepDTT_B` to `sepDTT_A`. -/
theorem sepDTT_B_not_redCTT : ¬ RedCTT sepDTT_B sepDTT_A := by
  rintro ⟨qs, ⟨wq⟩, hspec⟩
  obtain ⟨E₀, hE₀⟩ := exists_stage_dominating_poly wq.coeff wq.deg
  obtain ⟨e, he_ge, hcode⟩ := exists_stage_code1 (encodeProg wq.prog) E₀
  let z := List.replicate (tower e) false
  have hz_len : z.length = tower e := List.length_replicate
  have h16 := tower_ge_16 e
  have hbud : wq.coeff * (z.length + 1) ^ wq.deg ≤ stageBud e := by rw [hz_len]; exact hE₀ e he_ge
  obtain ⟨rq, hrq⟩ := wq.spec z
  have hq_mono := evalOW_fuel_mono hbud hrq
  have hQ_eq : sepDTT_Q e = qs z := by
    simp [sepDTT_Q, simStage, hcode, decodeProg_encodeProg, z, hq_mono]
  have hcontr := hspec z
  cases hk : sepDTT_kill e with
  | some q₀ =>
      have hBz : sepDTT_B z = true := by
        simp [sepDTT_B, hz_len, h16, stageOfLen_tower, z, hk]
      have hmem : q₀ ∈ qs z := hQ_eq ▸ List.mem_of_find?_eq_some hk
      have hfalse := sepDTT_A_false_on_kill hk
      have hall_false : ((qs z).map sepDTT_A).all id = false := by
        rw [List.all_eq_false]
        exact ⟨sepDTT_A q₀, List.mem_map.mpr ⟨q₀, hmem, rfl⟩, by simp [hfalse]⟩
      rw [hBz, hall_false] at hcontr; cases hcontr
  | none =>
      have hall_lt : ∀ q ∈ qs z, q.length < tower e := by
        intro q hq
        have hnone := List.find?_eq_none.mp hk q (hQ_eq.symm ▸ hq)
        have : ¬ tower e ≤ q.length := by simpa using hnone
        omega
      have hmap_eq : (sepDTT_Q e).map (fun q => if q.length < tower e then sepDTT_A q else false) =
          (qs z).map sepDTT_A := by
        rw [hQ_eq]; apply List.map_congr_left; intro q hq; simp [hall_lt q hq]
      have hBz : sepDTT_B z = !(((qs z).map sepDTT_A).all id) := by
        simp only [sepDTT_B, hz_len, h16, stageOfLen_tower, z, beq_self_eq_true, and_self, ↓reduceIte, hk,
          Option.isSome_none, Bool.false_eq_true, hmap_eq]
      rw [hBz] at hcontr
      cases h : ((qs z).map sepDTT_A).all id <;> rw [h] at hcontr <;> cases hcontr

/-- Complement dual of `sepDTT_A`: a concrete `2-ctt`-complete (hence `ctt`-complete) language in `InE`
that is NOT `dtt`-complete for `InE`. -/
def sepCTT_A : Lang := complLang sepDTT_A

/-- **Watanabe (1987) Incomparability of Conjunctive and Disjunctive Completeness
(`Comp_{ctt}(E) ⊥ Comp_{dtt}(E)`)**:
There exists a `2-dtt`-complete (hence `dtt`-complete) language in `InE` that is not `ctt`-complete,
and by exact De Morgan complement duality a `2-ctt`-complete (hence `ctt`-complete) language in `InE`
that is not `dtt`-complete. -/
theorem watanabe87_ctt_dtt_incomparable_inE :
    (∃ A : Lang, IsComplete InE (RedKDTT 2) A ∧ IsComplete InE RedDTT A ∧ ¬ IsComplete InE RedCTT A) ∧
    (∃ A : Lang, IsComplete InE (RedKCTT 2) A ∧ IsComplete InE RedCTT A ∧ ¬ IsComplete InE RedDTT A) := by
  obtain ⟨h2dtt, hdtt⟩ := sepDTT_A_complete
  have hcc : complLang sepCTT_A = sepDTT_A := by funext x; simp [sepCTT_A, complLang]
  have hnot_ctt : ¬ IsComplete InE RedCTT sepDTT_A := fun hc =>
    sepDTT_B_not_redCTT (hc.2 sepDTT_B sepDTT_B_inE)
  refine ⟨⟨sepDTT_A, h2dtt, hdtt, hnot_ctt⟩, ⟨sepCTT_A, ?_, ?_, ?_⟩⟩
  · refine ⟨inE_compl sepDTT_A_inE, fun B hB => ?_⟩
    have hcompB := h2dtt.2 (complLang B) (inE_compl hB)
    exact (redKCTT_compl_iff_redKDTT (k := 2) (A := B) (B := sepCTT_A)).mpr (by rw [hcc]; exact hcompB)
  · exact (isComplete_redCTT_iff_compl_redDTT (C := InE) (A := sepCTT_A) (fun _ => inE_compl)).mpr
      (by rw [hcc]; exact hdtt)
  · intro hcomp
    have hctt : IsComplete InE RedCTT sepDTT_A :=
      (isComplete_redCTT_iff_compl_redDTT (C := InE) (A := sepDTT_A) (fun _ => inE_compl)).mpr hcomp
    exact hnot_ctt hctt

/-! ## Section 3: Watanabe (1987) `Comp_{tt}(E) ⊊ Comp_T(E)` -/

/-- Leaf encoding for `Comp_{tt}(E) ⊊ Comp_T(E)`: `leafWord x s` has header `[false, false]`,
16-bit zero padding, `x`, and an `(x.length + 16)`-bit candidate witness `s`, for total even
length `2 * (x.length + 16) + 2 ≥ 34`. -/
def leafWord (x s : Word) : Word :=
  [false, false] ++ List.replicate 16 false ++ x ++ s

/-- Bit-probe encoding for `Comp_{tt}(E) ⊊ Comp_T(E)`: `bitWord x j` has header `[false, true]`,
16-bit zero padding, `x`, and `oneHotTag (x.length + 16) j`, sharing the identical even length
`2 * (x.length + 16) + 2 ≥ 34` with `leafWord x s`. -/
def bitWord (x : Word) (j : Nat) : Word :=
  [false, true] ++ List.replicate 16 false ++ x ++ oneHotTag (x.length + 16) j

/-- Length of `leafWord x s` equals `2 * (x.length + 16) + 2` whenever `s.length = x.length + 16`. -/
theorem leafWord_length {x s : Word} (hs : s.length = x.length + 16) :
    (leafWord x s).length = 2 * (x.length + 16) + 2 := by
  simp only [leafWord, List.length_append, List.length_cons, List.length_nil, List.length_replicate, hs]; omega

/-- Length of `bitWord x j` equals `2 * (x.length + 16) + 2` whenever `j < x.length + 16`. -/
theorem bitWord_length {x : Word} {j : Nat} (hj : j < x.length + 16) :
    (bitWord x j).length = 2 * (x.length + 16) + 2 := by
  simp only [bitWord, List.length_append, List.length_cons, List.length_nil, List.length_replicate,
    oneHotTag_length hj]; omega

/-- Fixed-width LSB-first binary increment preserving word length (wraps modulo `2 ^ s.length`). -/
def incBitsFixed : Word → Word
  | [] => []
  | false :: bs => true :: bs
  | true :: bs => false :: incBitsFixed bs

/-- `incBitsFixed` preserves word length. -/
@[simp] theorem incBitsFixed_length (s : Word) : (incBitsFixed s).length = s.length := by
  induction s with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [incBitsFixed, ih]

/-- `incBitsFixed` increments `bitsToNat s` modulo `2 ^ s.length`. -/
theorem bitsToNat_incBitsFixed (s : Word) :
    bitsToNat (incBitsFixed s) = (bitsToNat s + 1) % 2 ^ s.length := by
  have hlt : ∀ w : Word, bitsToNat w < 2 ^ w.length := by
    intro w; induction w with
    | nil => decide
    | cons b bs ih => cases b <;> simp [bitsToNat, Nat.pow_succ] <;> omega
  induction s with
  | nil => rfl
  | cons b bs ih =>
      cases b with
      | false =>
          have h1 := hlt bs
          simp only [incBitsFixed, bitsToNat, List.length_cons, Nat.pow_succ, Bool.false_eq_true, ↓reduceIte,
            Nat.zero_add]
          rw [Nat.mod_eq_of_lt (by omega)]
          omega
      | true =>
          have h1 := hlt bs
          simp only [incBitsFixed, bitsToNat, List.length_cons, Nat.pow_succ, ↓reduceIte, Bool.false_eq_true,
            Nat.zero_add, ih]
          by_cases hwrap : bitsToNat bs + 1 = 2 ^ bs.length
          · rw [hwrap, Nat.mod_self]
            have heq : 1 + 2 * bitsToNat bs + 1 = 2 ^ bs.length * 2 := by omega
            rw [heq, Nat.mod_self]
          · have hlt2 : bitsToNat bs + 1 < 2 ^ bs.length := by omega
            rw [Nat.mod_eq_of_lt hlt2, Nat.mod_eq_of_lt (by omega)]; omega

/-- `PolyFn` closure for `incBitsFixed`. -/
theorem polyFn_incBitsFixed : PolyFn incBitsFixed := by
  let stepFn : Word → Word → Bool → Word := fun _ acc b =>
    if (sndWord (sndWord acc)).isEmpty then acc
    else if isTrueHead (fstWord acc) then
      if b then pairWord [true] (pairWord (false :: fstWord (sndWord acc)) (sndWord (sndWord acc)).tail)
      else pairWord [false] (pairWord (true :: fstWord (sndWord acc)) (sndWord (sndWord acc)).tail)
    else pairWord [false] (pairWord (b :: fstWord (sndWord acc)) (sndWord (sndWord acc)).tail)
  have hstep : PolyFn (fun z => stepFn (fstWord z) (fstWord (sndWord z))
      (isTrueHead (sndWord (sndWord z)))) := by
    let accE := polyFn_fst (polyFn_snd polyFn_id)
    let cE := polyFn_fst accE; let rE := polyFn_fst (polyFn_snd accE); let remE := polyFn_snd (polyFn_snd accE)
    let bE := polyFn_snd (polyFn_snd polyFn_id)
    exact polyFn_of_eq
      (polyFn_ite (polyFn_isNil remE) accE
        (polyFn_ite cE
          (polyFn_ite bE
            (polyFn_pair (polyFn_const [true]) (polyFn_pair (polyFn_consBit false rE) (polyFn_tailW remE)))
            (polyFn_pair (polyFn_const [false]) (polyFn_pair (polyFn_consBit true rE) (polyFn_tailW remE))))
          (polyFn_pair (polyFn_const [false])
            (polyFn_pair (polyFn_ite bE (polyFn_consBit true rE) (polyFn_consBit false rE)) (polyFn_tailW remE)))))
      fun z => by
        dsimp only [stepFn]
        cases (sndWord (sndWord (fstWord (sndWord z)))).isEmpty with
        | true => simp [isTrueHead]
        | false =>
            cases isTrueHead (fstWord (fstWord (sndWord z))) <;>
              cases isTrueHead (sndWord (sndWord z)) <;> simp [isTrueHead]
  have hloop := polyFn_boundedLoop polyFn_id
    (polyFn_pair (polyFn_const [true]) (polyFn_pair (polyFn_const []) polyFn_id)) hstep
    (fun s acc => (fstWord acc).length = 1 ∧
      (fstWord (sndWord acc)).length + (sndWord (sndWord acc)).length ≤ s.length ∧
      acc.length ≤ 5 * s.length + 6)
    7 1
    (fun s acc h => by have := h.2.2; simp only [Nat.pow_one]; omega)
    (fun s => ⟨rfl, by simp, by simp [pairWord_length]; omega⟩)
    (fun s acc b h => by
      rcases h with ⟨h1, h2, h3⟩; dsimp only [stepFn]
      cases hr : sndWord (sndWord acc) with
      | nil => simp only [List.isEmpty_nil, ↓reduceIte]; exact ⟨h1, h2, h3⟩
      | cons r rs =>
          rw [hr, List.length_cons] at h2
          cases isTrueHead (fstWord acc) <;> cases b <;>
            simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, fstWord_pairWord,
              sndWord_pairWord, List.tail_cons, List.length_cons, List.length_nil, pairWord_length] <;>
            exact ⟨trivial, by omega, by omega⟩)
  have hfold : ∀ (s rem rev : Word) (c : Bool), rem.length = s.length →
      fstWord (sndWord (s.foldl (stepFn []) (pairWord [c] (pairWord rev rem)))) =
      (if c then incBitsFixed s else s).reverse ++ rev := by
    intro s; induction s with
    | nil => intro rem rev c hr; cases rem <;> cases c <;> simp [incBitsFixed] at hr ⊢
    | cons b bs ih =>
        intro rem rev c hr; cases rem with | nil => simp at hr | cons r rs =>
        cases c with
        | false =>
            cases b with
            | false =>
                have hs : stepFn [] (pairWord [false] (pairWord rev (r :: rs))) false =
                    pairWord [false] (pairWord (false :: rev) rs) := by simp [stepFn, isTrueHead]
                rw [List.foldl_cons, hs, ih rs (false :: rev) false (by simp at hr; omega)]
                simp [List.reverse_cons, List.append_assoc]
            | true =>
                have hs : stepFn [] (pairWord [false] (pairWord rev (r :: rs))) true =
                    pairWord [false] (pairWord (true :: rev) rs) := by simp [stepFn, isTrueHead]
                rw [List.foldl_cons, hs, ih rs (true :: rev) false (by simp at hr; omega)]
                simp [List.reverse_cons, List.append_assoc]
        | true =>
            cases b with
            | false =>
                have hs : stepFn [] (pairWord [true] (pairWord rev (r :: rs))) false =
                    pairWord [false] (pairWord (true :: rev) rs) := by simp [stepFn, isTrueHead]
                rw [List.foldl_cons, hs, ih rs (true :: rev) false (by simp at hr; omega)]
                simp [incBitsFixed, List.reverse_cons, List.append_assoc]
            | true =>
                have hs : stepFn [] (pairWord [true] (pairWord rev (r :: rs))) true =
                    pairWord [true] (pairWord (false :: rev) rs) := by simp [stepFn, isTrueHead]
                rw [List.foldl_cons, hs, ih rs (false :: rev) true (by simp at hr; omega)]
                simp [incBitsFixed, List.reverse_cons, List.append_assoc]
  exact polyFn_of_eq (polyFn_comp polyFn_reverse (polyFn_fst (polyFn_snd hloop))) fun s => by
    have hf := hfold s s [] true rfl
    simp only [↓reduceIte, List.append_nil] at hf
    have hst : ∀ a, stepFn a = stepFn [] := fun _ => rfl
    simp only [hst, hf, List.reverse_reverse]

/-- Deterministic witness selector: starting from `0^{x.length + 16}`, iterates `wl.length` times,
incrementing `s` via `incBitsFixed` whenever `leafWord x s ∈ decodeWordList wl`. -/
def selectWitness (x wl : Word) : Word :=
  wl.foldl (fun s _ => if leafWord x s ∈ decodeWordList wl then incBitsFixed s else s)
    (List.replicate (x.length + 16) false)

/-- `selectWitness x wl` always has length `x.length + 16`. -/
theorem selectWitness_length (x wl : Word) : (selectWitness x wl).length = x.length + 16 := by
  have h : ∀ (l s : Word), s.length = x.length + 16 →
      (l.foldl (fun a _ => if leafWord x a ∈ decodeWordList wl then incBitsFixed a else a) s).length =
        x.length + 16 := by
    intro l; induction l with
    | nil => intro s hs; exact hs
    | cons _ ls ih =>
        intro s hs; rw [List.foldl_cons]; apply ih
        split_ifs <;> simp [hs]
  exact h wl _ List.length_replicate

/-- Pigeonhole witness property: whenever `wl.length < 2 ^ (x.length + 16)`, the selected witness
`s* = selectWitness x wl` satisfies `leafWord x s* ∉ decodeWordList wl`. -/
theorem selectWitness_not_mem {x wl : Word} (h : wl.length < 2 ^ (x.length + 16)) :
    leafWord x (selectWitness x wl) ∉ decodeWordList wl := by
  let n := x.length + 16
  let qs := decodeWordList wl
  let step : Word → Word := fun s => if leafWord x s ∈ qs then incBitsFixed s else s
  let iter : Nat → Word := fun m => Nat.iterate incBitsFixed m (List.replicate n false)
  have hiter_len : ∀ m, (iter m).length = n := by
    intro m; induction m with
    | zero => exact List.length_replicate
    | succ m ih =>
        have h1 : iter (m + 1) = incBitsFixed (iter m) := by dsimp only [iter]; rw [Function.iterate_succ_apply']
        rw [h1, incBitsFixed_length, ih]
  have hiter_nat : ∀ m, bitsToNat (iter m) = m % 2 ^ n := by
    intro m; induction m with
    | zero =>
        have h0 : bitsToNat (List.replicate n false) = 0 := by
          clear h; induction n with
          | zero => rfl
          | succ k ihk => simp [List.replicate_succ, bitsToNat, ihk]
        simpa [iter] using h0
    | succ m ih =>
        have hstep_it : iter (m + 1) = incBitsFixed (iter m) := by
          dsimp only [iter]; rw [Function.iterate_succ_apply']
        rw [hstep_it, bitsToNat_incBitsFixed, hiter_len m, ih]
        rw [Nat.mod_add_mod]
  have hfold_dich : ∀ (k : Nat) (l : Word), l.length = k →
      (leafWord x (l.foldl (fun s _ => step s) (iter 0)) ∉ qs) ∨
      (l.foldl (fun s _ => step s) (iter 0) = iter k ∧
        ∀ m < k, leafWord x (iter m) ∈ qs) := by
    intro k; induction k with
    | zero => intro l hl; cases l with | cons _ _ => simp at hl | nil => right; exact ⟨rfl, fun _ hm => by omega⟩
    | succ k ih =>
        intro l hl
        have hne : l ≠ [] := by intro h0; simp [h0] at hl
        have hsp : l = l.dropLast ++ [l.getLast hne] := (List.dropLast_append_getLast hne).symm
        have hdl : l.dropLast.length = k := by simp [hl]
        rw [hsp, List.foldl_append, List.foldl_cons, List.foldl_nil]
        rcases ih l.dropLast hdl with hfree | ⟨heq, hall⟩
        · left
          have hst : step (l.dropLast.foldl (fun s _ => step s) (iter 0)) =
              l.dropLast.foldl (fun s _ => step s) (iter 0) :=
            ite_eq_right_iff.mpr fun hmem => absurd hmem hfree
          rw [hst]; exact hfree
        · rw [heq]
          by_cases hmem : leafWord x (iter k) ∈ qs
          · right
            have hstep_eq : step (iter k) = iter (k + 1) := by
              have h1 : step (iter k) = incBitsFixed (iter k) := ite_eq_left_iff.mpr fun hn => absurd hmem hn
              rw [h1]; dsimp only [iter]; rw [Function.iterate_succ_apply']
            rw [hstep_eq]
            refine ⟨rfl, fun m hm => ?_⟩
            by_cases hml : m < k
            · exact hall m hml
            · have hmeq : m = k := by omega
              rw [hmeq]; exact hmem
          · left
            have hst : step (iter k) = iter k := ite_eq_right_iff.mpr fun h => absurd h hmem
            rw [hst]; exact hmem
  rcases hfold_dich wl.length wl rfl with hfree | ⟨heq, hall⟩
  · exact hfree
  · intro hmem_end
    have hsel_eq : selectWitness x wl = iter wl.length := heq
    rw [hsel_eq] at hmem_end
    have hall1 : ∀ m ∈ List.range (wl.length + 1), leafWord x (iter m) ∈ qs := by
      intro m hm
      have hml : m < wl.length + 1 := List.mem_range.mp hm
      by_cases hlt : m < wl.length
      · exact hall m hlt
      · have hmeq : m = wl.length := by omega
        rw [hmeq]; exact hmem_end
    have hnd : ((List.range (wl.length + 1)).map (fun m => leafWord x (iter m))).Nodup := by
      have hinj : ∀ a ∈ List.range (wl.length + 1), ∀ b ∈ List.range (wl.length + 1),
          leafWord x (iter a) = leafWord x (iter b) → a = b := by
        intro a ha b hb hlw
        have ha' : a < 2 ^ n := by have := List.mem_range.mp ha; dsimp only [n]; omega
        have hb' : b < 2 ^ n := by have := List.mem_range.mp hb; dsimp only [n]; omega
        have hit : iter a = iter b := by
          simp only [leafWord, List.append_assoc] at hlw
          exact List.append_cancel_left (List.append_cancel_left (List.append_cancel_left hlw))
        have hna := hiter_nat a; have hnb := hiter_nat b
        rw [Nat.mod_eq_of_lt ha'] at hna; rw [Nat.mod_eq_of_lt hb'] at hnb
        rw [hit] at hna; omega
      have hsub : ∀ l : List Nat, l.Nodup → (∀ a ∈ l, a ∈ List.range (wl.length + 1)) →
          (l.map (fun m => leafWord x (iter m))).Nodup := by
        intro l; induction l with
        | nil => intro _ _; exact List.nodup_nil
        | cons a as iha =>
            intro hnda hsub_a
            simp only [List.map_cons]; rw [List.nodup_cons] at hnda ⊢
            refine ⟨fun hm => ?_, iha hnda.2 (fun b hb => hsub_a b (List.mem_cons_of_mem _ hb))⟩
            rcases List.mem_map.mp hm with ⟨b, hb, hbeq⟩
            have heq_ab := hinj b (hsub_a b (List.mem_cons_of_mem _ hb)) a (hsub_a a List.mem_cons_self) hbeq
            exact hnda.1 (heq_ab ▸ hb)
      exact hsub (List.range (wl.length + 1)) List.nodup_range (fun _ hm => hm)
    have hle := list_nodup_subset_length_le _ qs hnd fun w hw => by
      rcases List.mem_map.mp hw with ⟨m, hm, rfl⟩; exact hall1 m hm
    simp only [List.length_map, List.length_range] at hle
    have hqle : qs.length ≤ wl.length := decodeWordList_length_le wl
    omega

/-- `PolyFn` closure for `selectWitness (fstWord z) (sndWord z)`. -/
theorem polyFn_selectWitness : PolyFn (fun z : Word => selectWitness (fstWord z) (sndWord z)) := by
  let stepFn : Word → Word → Bool → Word := fun z s _ =>
    if leafWord (fstWord z) s ∈ decodeWordList (sndWord z) then incBitsFixed s else s
  have hstep : PolyFn (fun p => stepFn (fstWord p) (fstWord (sndWord p))
      (isTrueHead (sndWord (sndWord p)))) := by
    let zE := polyFn_fst polyFn_id
    let sE := polyFn_fst (polyFn_snd polyFn_id)
    let lwE := polyFn_append (polyFn_append (polyFn_const ([false, false] ++ List.replicate 16 false))
      (polyFn_fst zE)) sE
    let memE := polyFn_comp polyFn_wordList_mem (polyFn_pair lwE (polyFn_snd zE))
    exact polyFn_of_eq (polyFn_ite memE (polyFn_comp polyFn_incBitsFixed sE) sE) fun p => by
      dsimp only [stepFn]
      have hlw : ([false, false] ++ List.replicate 16 false) ++ fstWord (fstWord p) ++ fstWord (sndWord p) =
          leafWord (fstWord (fstWord p)) (fstWord (sndWord p)) := rfl
      simp only [fstWord_pairWord, sndWord_pairWord, hlw]
      by_cases hm : leafWord (fstWord (fstWord p)) (fstWord (sndWord p)) ∈ decodeWordList (sndWord (fstWord p)) <;>
        simp [hm, isTrueHead]
  have hinit : PolyFn (fun z : Word => List.replicate ((fstWord z).length + 16) false) :=
    polyFn_of_eq (polyFn_append (polyFn_const (List.replicate 15 false))
      (polyFn_comp (polyFn_replicate_mul 1) (polyFn_fst polyFn_id))) fun z => by
      rw [← List.replicate_add]; congr 1; omega
  exact polyFn_boundedLoop (polyFn_snd polyFn_id) hinit hstep
    (fun z s => s.length = (fstWord z).length + 16) 17 1
    (fun z s h => by have := fstWord_length_le z; simp only [Nat.pow_one]; omega)
    (fun _ => List.length_replicate)
    (fun z s _ h => by split_ifs <;> simp [h])

/-- Length bound on `simStage`: `(simStage codeFn e).length ≤ tower e + stageBud e`. -/
theorem simStage_length_le (codeFn : Nat → Nat) (e : Nat) :
    (simStage codeFn e).length ≤ tower e + stageBud e := by
  unfold simStage
  cases h : evalOW (stageBud e) (fun _ => false) [List.replicate (tower e) false] (decodeProg (codeFn e)) with
  | none => simp
  | some res =>
      rcases res with ⟨wl, r, q⟩
      have hr := evalOW_fuel_le h
      obtain ⟨_, hlen, _⟩ := evalOW_bounds h
      simp only [envMax_singleton, List.length_replicate] at hlen
      simp only; omega

/-- Stage-`e` encoded query list for `Comp_{tt}(E) ⊊ Comp_T(E)`. -/
def sepT_wl (e : Nat) : Word :=
  simStage (fun n => (decodeCode2 n).1) e

/-- Concrete `RedT`-complete language `sepT_A ∈ InE` defeating every `≤_{tt}^p` reduction from `sepT_B`. -/
def sepT_A (w : Word) : Bool :=
  if w.length < 34 ∨ w.length % 2 = 1 then false
  else
    let n := (w.length - 2) / 2
    let hdr := w.take 2
    let body := w.drop 2
    let xp := body.take n
    let tail := body.drop n
    if xp.take 16 == List.replicate 16 false then
      let x := xp.drop 16
      let sStar := selectWitness x (sepT_wl (stageOfLen w.length))
      if hdr == [false, false] then
        if tail == sStar then universalELang x else false
      else if hdr == [false, true] then
        if isOneHotTag tail then sStar.getD (oneHotIdx tail) false else false
      else false
    else false

/-- Evaluation of `sepT_A` on `leafWord x s` (`s.length = x.length + 16`). -/
theorem sepT_A_leafWord {x s : Word} (hs : s.length = x.length + 16) :
    sepT_A (leafWord x s) =
      if s = selectWitness x (sepT_wl (stageOfLen (2 * (x.length + 16) + 2))) then
        universalELang x
      else false := by
  have hlen := leafWord_length hs
  have hbad1 : ¬ 2 * (x.length + 16) + 2 < 34 := by omega
  have hbad2 : ¬ (2 * (x.length + 16) + 2) % 2 = 1 := by omega
  have hn : (2 * (x.length + 16) + 2 - 2) / 2 = x.length + 16 := by omega
  have hhdr : (leafWord x s).take 2 = [false, false] := by simp [leafWord]
  have hbody : (leafWord x s).drop 2 = (List.replicate 16 false ++ x) ++ s := by
    simp [leafWord]
  have hxp_len : (List.replicate 16 false ++ x).length = x.length + 16 := by simp
  have hxp : ((leafWord x s).drop 2).take (x.length + 16) = List.replicate 16 false ++ x := by
    rw [hbody, List.take_left' hxp_len]
  have htail : ((leafWord x s).drop 2).drop (x.length + 16) = s := by
    rw [hbody, List.drop_left' hxp_len]
  have hpad : (((leafWord x s).drop 2).take (x.length + 16)).take 16 = List.replicate 16 false := by
    rw [hxp, List.take_left' (by simp : (List.replicate 16 false).length = 16)]
  have hx : (((leafWord x s).drop 2).take (x.length + 16)).drop 16 = x := by
    rw [hxp, List.drop_left' (by simp : (List.replicate 16 false).length = 16)]
  simp only [sepT_A, hlen, hbad1, hbad2, or_self, ↓reduceIte, hn, hhdr, hpad, beq_self_eq_true, hx, htail]
  by_cases heq : s = selectWitness x (sepT_wl (stageOfLen (2 * (x.length + 16) + 2))) <;> simp [heq]

/-- Evaluation of `sepT_A` on `bitWord x j` (`j < x.length + 16`). -/
theorem sepT_A_bitWord {x : Word} {j : Nat} (hj : j < x.length + 16) :
    sepT_A (bitWord x j) =
      (selectWitness x (sepT_wl (stageOfLen (2 * (x.length + 16) + 2)))).getD j false := by
  have hlen := bitWord_length hj
  have hbad1 : ¬ 2 * (x.length + 16) + 2 < 34 := by omega
  have hbad2 : ¬ (2 * (x.length + 16) + 2) % 2 = 1 := by omega
  have hn : (2 * (x.length + 16) + 2 - 2) / 2 = x.length + 16 := by omega
  have hhdr : (bitWord x j).take 2 = [false, true] := by simp [bitWord]
  have hbody : (bitWord x j).drop 2 = (List.replicate 16 false ++ x) ++ oneHotTag (x.length + 16) j := by
    simp [bitWord]
  have hxp_len : (List.replicate 16 false ++ x).length = x.length + 16 := by simp
  have hxp : ((bitWord x j).drop 2).take (x.length + 16) = List.replicate 16 false ++ x := by
    rw [hbody, List.take_left' hxp_len]
  have htail : ((bitWord x j).drop 2).drop (x.length + 16) = oneHotTag (x.length + 16) j := by
    rw [hbody, List.drop_left' hxp_len]
  have hpad : (((bitWord x j).drop 2).take (x.length + 16)).take 16 = List.replicate 16 false := by
    rw [hxp, List.take_left' (by simp : (List.replicate 16 false).length = 16)]
  have hx : (((bitWord x j).drop 2).take (x.length + 16)).drop 16 = x := by
    rw [hxp, List.drop_left' (by simp : (List.replicate 16 false).length = 16)]
  simp only [sepT_A, hlen, hbad1, hbad2, or_self, ↓reduceIte, hn, hhdr, hpad, beq_self_eq_true, hx, htail,
    isOneHotTag_oneHotTag, oneHotIdx_oneHotTag]
  rfl

/-- Every long query `q ∈ decodeWordList (sepT_wl e)` (`tower e ≤ q.length`) with header `[false, false]`
(or any non-`bitWord` shape) is answered `false` by `sepT_A`, whereas a long `bitWord` query is
determined solely by `selectWitness` (without invoking `universalELang`). -/
theorem sepT_A_on_long_query (e : Nat) {q : Word} (hq : q ∈ decodeWordList (sepT_wl e))
    (hge : tower e ≤ q.length) :
    sepT_A q =
      if q.length < 34 ∨ q.length % 2 = 1 then false
      else
        let n := (q.length - 2) / 2
        let hdr := q.take 2
        let body := q.drop 2
        let xp := body.take n
        let tail := body.drop n
        if xp.take 16 == List.replicate 16 false then
          if hdr == [false, true] then
            if isOneHotTag tail then
              (selectWitness (xp.drop 16) (sepT_wl e)).getD (oneHotIdx tail) false
            else false
          else false
        else false := by
  have hlt_wl : q.length < (sepT_wl e).length := decodeWordList_mem_length_lt hq
  have hlt_next : q.length < tower (e + 1) := Nat.lt_trans hlt_wl (simStage_length_lt_tower_succ _ e)
  have hst : stageOfLen q.length = e := stageOfLen_unique hge hlt_next
  dsimp only [sepT_A]
  by_cases hbad : q.length < 34 ∨ q.length % 2 = 1
  · simp [hbad]
  · simp only [hbad, ↓reduceIte, hst]
    set n := (q.length - 2) / 2
    set xp := (q.drop 2).take n
    set tail := (q.drop 2).drop n
    cases hpad : (xp.take 16 == List.replicate 16 false) with
    | false => rfl
    | true =>
        simp only [↓reduceIte]
        cases hhdr : (q.take 2 == [false, false]) with
        | false => rfl
        | true =>
            have hhdr_eq : q.take 2 = [false, false] := beq_iff_eq.mp hhdr
            have hpad_eq : xp.take 16 = List.replicate 16 false := beq_iff_eq.mp hpad
            have hne_ft : (q.take 2 == [false, true]) = false := by rw [hhdr_eq]; rfl
            simp only [↓reduceIte, hne_ft, Bool.false_eq_true]
            set x := xp.drop 16
            have hxp_len : xp.length = n := by simp [xp, n]; omega
            have hx_len : x.length + 16 = n := by simp [x, hxp_len]; omega
            have hq_len : q.length = 2 * n + 2 := by simp only [n]; omega
            have hwl_lt : (sepT_wl e).length < 2 ^ (x.length + 16) := by
              rw [hx_len]
              exact Nat.lt_of_le_of_lt (simStage_length_le _ e)
                (tower_add_stageBud_lt_two_pow e n (by omega))
            have hnotmem := selectWitness_not_mem (x := x) (wl := sepT_wl e) hwl_lt
            have hq_eq : q = leafWord x tail := by
              simp only [leafWord, List.append_assoc]
              conv_lhs => rw [← List.take_append_drop 2 q, hhdr_eq]
              congr 1
              conv_lhs => rw [← List.take_append_drop n (q.drop 2)]
              change xp ++ tail = List.replicate 16 false ++ (x ++ tail)
              conv_lhs => rw [← List.take_append_drop 16 xp, hpad_eq, List.append_assoc]
            have hne_s : tail ≠ selectWitness x (sepT_wl e) := by
              intro hs; rw [hs] at hq_eq; exact hnotmem (hq_eq ▸ hq)
            have hbeq : (tail == selectWitness x (sepT_wl e)) = false := beq_false_of_ne hne_s
            simp only [hbeq, Bool.false_eq_true, ↓reduceIte]

/-- `PolyFn` computing the bit-probe predicate on `pairWord q wl` (for `sepT_A` and `sepT_B`). -/
theorem polyFn_sepT_bitEval :
    PolyFn (fun z : Word =>
      let q := fstWord z
      let wl := sndWord z
      if q.length < 34 ∨ q.length % 2 = 1 then [false]
      else
        let n := (q.length - 2) / 2
        let hdr := q.take 2
        let body := q.drop 2
        let xp := body.take n
        let tail := body.drop n
        if xp.take 16 == List.replicate 16 false then
          if hdr == [false, true] then
            if isOneHotTag tail then
              [(selectWitness (xp.drop 16) wl).getD (oneHotIdx tail) false]
            else [false]
          else [false]
        else [false]) := by
  let qE := polyFn_fst polyFn_id
  let wlE := polyFn_snd polyFn_id
  let hbodyE : PolyFn (fun z : Word => (fstWord z).drop 2) :=
    polyFn_of_eq (polyFn_snd (polyFn_comp polyFn_splitAtLen (polyFn_pair qE (polyFn_const [false, false]))))
      fun z => by simp
  let hhdrE : PolyFn (fun z : Word => (fstWord z).take 2) :=
    polyFn_of_eq (polyFn_fst (polyFn_comp polyFn_splitAtLen (polyFn_pair qE (polyFn_const [false, false]))))
      fun z => by simp
  let hnE : PolyFn (fun z : Word => List.replicate (((fstWord z).length - 2) / 2) false) :=
    polyFn_of_eq (polyFn_fst (polyFn_comp polyFn_div2Pair hbodyE)) fun z => by simp
  let hsplit := polyFn_comp polyFn_splitAtLen (polyFn_pair hbodyE hnE)
  let hxpE : PolyFn (fun z : Word => ((fstWord z).drop 2).take (((fstWord z).length - 2) / 2)) :=
    polyFn_of_eq (polyFn_fst hsplit) fun z => by simp
  let htailE : PolyFn (fun z : Word => ((fstWord z).drop 2).drop (((fstWord z).length - 2) / 2)) :=
    polyFn_of_eq (polyFn_snd hsplit) fun z => by simp
  let hpadE : PolyFn (fun z : Word => (((fstWord z).drop 2).take (((fstWord z).length - 2) / 2)).take 16) :=
    polyFn_of_eq (polyFn_fst (polyFn_comp polyFn_splitAtLen (polyFn_pair hxpE
      (polyFn_const (List.replicate 16 false))))) fun z => by simp
  let hxE : PolyFn (fun z : Word => (((fstWord z).drop 2).take (((fstWord z).length - 2) / 2)).drop 16) :=
    polyFn_of_eq (polyFn_snd (polyFn_comp polyFn_splitAtLen (polyFn_pair hxpE
      (polyFn_const (List.replicate 16 false))))) fun z => by simp
  let hge34 := polyFn_comp polyFn_lenLe (polyFn_pair (polyFn_const (List.replicate 34 false)) qE)
  let hodd := polyFn_snd (polyFn_comp polyFn_div2Pair qE)
  let hokPad := polyFn_eqWord hpadE (polyFn_const (List.replicate 16 false))
  let hokHdr := polyFn_eqWord hhdrE (polyFn_const [false, true])
  let hparse := polyFn_comp polyFn_oneHotParse htailE
  let hsel := polyFn_comp polyFn_selectWitness (polyFn_pair hxE wlE)
  let hget := polyFn_comp polyFn_getBitUnary (polyFn_pair hsel (polyFn_snd hparse))
  exact polyFn_of_eq
    (polyFn_ite hge34
      (polyFn_ite hodd (polyFn_const [false])
        (polyFn_ite hokPad
          (polyFn_ite hokHdr
            (polyFn_ite (polyFn_fst hparse) hget (polyFn_const [false]))
            (polyFn_const [false]))
          (polyFn_const [false])))
      (polyFn_const [false]))
    fun z => by
      have hith : ∀ b : Bool, isTrueHead [b] = b := by intro b; cases b <;> rfl
      simp only [fstWord_pairWord, sndWord_pairWord, hith, List.length_replicate]
      by_cases h34 : 34 ≤ (fstWord z).length
      · by_cases hm : (fstWord z).length % 2 = 1
        · simp [h34, hm]
        · have h1 : ¬ (fstWord z).length < 34 := by omega
          simp only [h34, hm, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, h1, or_self]
      · have hbad : (fstWord z).length < 34 ∨ (fstWord z).length % 2 = 1 := Or.inl (by omega)
        simp [h34, hbad]

/-- `sepT_A` belongs to concrete `InE`. -/
theorem sepT_A_inE : InE sepT_A := by
  rw [← expFn_iff_inE]
  have hcode1 : PolyFn (fun w : Word => fstWord (natToBits (stageOfLen w.length))) := polyFn_fst polyFn_stageBits
  have hsim := expFn_simStage (codeFn := fun n => (decodeCode2 n).1) hcode1 fun w _ => rfl
  have hbodyP : PolyFn (fun w : Word => w.drop 2) :=
    polyFn_of_eq (polyFn_snd (polyFn_comp polyFn_splitAtLen (polyFn_pair polyFn_id
      (polyFn_const [false, false])))) fun w => by simp
  have hhdrP : PolyFn (fun w : Word => w.take 2) :=
    polyFn_of_eq (polyFn_fst (polyFn_comp polyFn_splitAtLen (polyFn_pair polyFn_id
      (polyFn_const [false, false])))) fun w => by simp
  have hnP : PolyFn (fun w : Word => List.replicate ((w.length - 2) / 2) false) :=
    polyFn_of_eq (polyFn_fst (polyFn_comp polyFn_div2Pair hbodyP)) fun w => by simp
  have hsplit := polyFn_comp polyFn_splitAtLen (polyFn_pair hbodyP hnP)
  have hxpP : PolyFn (fun w : Word => (w.drop 2).take ((w.length - 2) / 2)) :=
    polyFn_of_eq (polyFn_fst hsplit) fun w => by simp
  have htailP : PolyFn (fun w : Word => (w.drop 2).drop ((w.length - 2) / 2)) :=
    polyFn_of_eq (polyFn_snd hsplit) fun w => by simp
  have hpadP : PolyFn (fun w : Word => ((w.drop 2).take ((w.length - 2) / 2)).take 16) :=
    polyFn_of_eq (polyFn_fst (polyFn_comp polyFn_splitAtLen (polyFn_pair hxpP
      (polyFn_const (List.replicate 16 false))))) fun w => by simp
  have hxP : PolyFn (fun w : Word => ((w.drop 2).take ((w.length - 2) / 2)).drop 16) :=
    polyFn_of_eq (polyFn_snd (polyFn_comp polyFn_splitAtLen (polyFn_pair hxpP
      (polyFn_const (List.replicate 16 false))))) fun w => by simp
  have hselE := expFn_poly_comp_exp polyFn_selectWitness (expFn_pair (expFn_of_polyFn hxP) hsim)
  have huE : ExpFn (fun w : Word => [universalELang (((w.drop 2).take ((w.length - 2) / 2)).drop 16)]) :=
    expFn_comp_linear (expFn_iff_inE.mpr universalELang_inE) hxP 1 0 (fun w => by simp; omega)
  have hbitE := expFn_poly_comp_exp polyFn_sepT_bitEval (expFn_pair expFn_id hsim)
  have hge34 := expFn_of_polyFn (polyFn_comp polyFn_lenLe (polyFn_pair (polyFn_const (List.replicate 34 false))
    polyFn_id))
  have hodd := expFn_of_polyFn (polyFn_snd polyFn_div2Pair)
  have hokPad := expFn_of_polyFn (polyFn_eqWord hpadP (polyFn_const (List.replicate 16 false)))
  have hhdrFF := expFn_of_polyFn (polyFn_eqWord hhdrP (polyFn_const [false, false]))
  have hmatchS := expFn_eqWord (expFn_of_polyFn htailP) hselE
  exact expFn_of_eq
    (expFn_ite hge34
      (expFn_ite hodd (expFn_const [false])
        (expFn_ite hokPad
          (expFn_ite hhdrFF (expFn_ite hmatchS huE (expFn_const [false])) hbitE)
          (expFn_const [false])))
      (expFn_const [false]))
    fun w => by
      have hith : ∀ b : Bool, isTrueHead [b] = b := by intro b; cases b <;> rfl
      simp only [fstWord_pairWord, sndWord_pairWord, hith, List.length_replicate, sepT_A]
      by_cases h34 : 34 ≤ w.length
      · by_cases hm : w.length % 2 = 1
        · simp [h34, hm]
        · have h1 : ¬ w.length < 34 := by omega
          have hw16 : 16 ≤ w.length := by omega
          simp only [h34, hm, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, h1, or_self, hw16]
          cases hpd : (((w.drop 2).take ((w.length - 2) / 2)).take 16 == List.replicate 16 false) with
          | false => rfl
          | true =>
              simp only [↓reduceIte, sepT_wl]
              cases hff : (w.take 2 == [false, false]) with
              | true =>
                  simp only [↓reduceIte, List.drop_drop]
                  by_cases heqS : w.drop (2 + (w.length - 2) / 2) =
                    selectWitness (((w.drop 2).take ((w.length - 2) / 2)).drop 16)
                      (simStage (fun n => (decodeCode2 n).1) (stageOfLen w.length))
                  · simp [heqS]
                  · simp [heqS]
              | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  cases (w.take 2 == [false, true]) with
                  | false => rfl
                  | true =>
                      cases isOneHotTag ((w.drop 2).drop ((w.length - 2) / 2)) <;> rfl
      · have hbad : w.length < 34 ∨ w.length % 2 = 1 := Or.inl (by omega)
        simp [h34, hbad]

/-- Adaptive Turing completeness: `sepT_A` is `RedT`-complete for `InE` via an explicit oracle `OWProg`
that queries `bitWord x 0, ..., bitWord x (|x| + 15)` to learn `s*` and then queries `leafWord x s*`. -/
theorem sepT_A_redT_complete : IsComplete InE RedT sepT_A := by
  have hred : RedT universalELang sepT_A := by
    obtain ⟨wrev⟩ := polyFn_reverse
    obtain ⟨wlen⟩ := polyFn_replicate_mul 1
    -- `x' := List.replicate 16 false ++ x` has length `n := x.length + 16`:
    let xpP : OWProg := .binary .appendW (.const (List.replicate 16 false)) (.var 0)
    -- Inside `.loopBits`, `env = [bit, acc, x]` where `acc = pairWord rem (pairWord curI revBits)`:
    let remP : OWProg := .unary .fstW (.var 1)
    let curIP : OWProg := .unary .fstW (.unary .sndW (.var 1))
    let revP : OWProg := .unary .sndW (.unary .sndW (.var 1))
    let hdrP : OWProg := .binary .appendW (.const ([false, true] ++ List.replicate 16 false)) (.var 2)
    let tagP : OWProg := .binary .appendW curIP (.unary (.consBit true) (.unary .tailW remP))
    let qBitP : OWProg := .binary .appendW hdrP tagP
    let newRevP : OWProg := .ite (.oracleQuery qBitP) (.unary (.consBit true) revP) (.unary (.consBit false) revP)
    let bodyP : OWProg :=
      .ite (.unary .isNil remP) (.var 1)
        (.binary .pairW (.unary .tailW remP)
          (.binary .pairW (.unary (.consBit false) curIP) newRevP))
    let initP : OWProg := .binary .pairW (.binary .appendW (.const (List.replicate 15 false)) wlen.prog)
      (.const (pairWord [] []))
    let loopP : OWProg := .loopBits xpP initP bodyP
    -- After `.letE loopP`, `env = [loopRes, x]`: reverse `revBits` via `wrev.prog` and query `leafWord x s*`!
    let sStarP : OWProg := .letE (.unary .sndW (.unary .sndW (.var 0))) wrev.prog
    let leafHdrP : OWProg := .binary .appendW (.const ([false, false] ++ List.replicate 16 false)) (.var 2)
    let prog : OWProg := .letE loopP (.letE sStarP (.oracleQuery (.binary .appendW leafHdrP (.var 0))))
    have hcl : Closed1 prog = true := by
      simp [prog, loopP, xpP, initP, bodyP, remP, curIP, revP, hdrP, tagP, qBitP, newRevP, sStarP, leafHdrP,
        Closed1, ClosedAt, wlen.closed1, closedAt_mono (by omega : 1 ≤ 3) wrev.prog wrev.closed1]
    have runQ_oq : ∀ {t : Nat} {O : Lang} {env : List Word} {q : OWProg} {v : Word} {r : Nat} {qs : List Word},
        evalOW t O env q = some (v, r, qs) →
        evalOW (t + 1) O env (.oracleQuery q) = some ([O v], r, qs ++ [v]) := fun h => by
      simp [evalOW, h]
    let d := max (max wlen.deg wrev.deg) 3
    let C := 200 * (wlen.coeff + wrev.coeff + 1) * 18 ^ d + 500
    refine ⟨prog, C, d, hcl, fun x => ?_⟩
    let n := x.length + 16
    let e := stageOfLen (2 * n + 2)
    let sStar := selectWitness x (sepT_wl e)
    have hsStar_len : sStar.length = n := selectWitness_length x (sepT_wl e)
    -- Step-by-step execution of `bodyP` on `env = [b, acc, x]` for each `j < n`:
    let stepFn : Word → Bool → Word := fun acc _ =>
      let rem := fstWord acc
      let curI := fstWord (sndWord acc)
      let rev := sndWord (sndWord acc)
      if rem.isEmpty then acc
      else
        let q := ([false, true] ++ List.replicate 16 false ++ x) ++ (curI ++ (true :: rem.tail))
        pairWord rem.tail (pairWord (false :: curI) (sepT_A q :: rev))
    let Inv : Word → Prop := fun acc =>
      ∃ j : Nat, j ≤ n ∧
        acc = pairWord (List.replicate (n - j) false)
          (pairWord (List.replicate j false) ((sStar.take j).reverse))
    have hstep_run : ∀ (acc : Word) (b : Bool), Inv acc →
        ∃ r q, evalOW (16 * n + 90) sepT_A [([b] : Word), acc, x] bodyP = some (stepFn acc b, r, q) := by
      intro acc b hinv
      rcases hinv with ⟨j, hj, rfl⟩
      let env := [[b], pairWord (List.replicate (n - j) false)
        (pairWord (List.replicate j false) (sStar.take j).reverse), x]
      have hvar1 : ∃ r, evalOW 1 sepT_A env (.var 1) =
          some (pairWord (List.replicate (n - j) false)
            (pairWord (List.replicate j false) (sStar.take j).reverse), r, []) :=
        run_var sepT_A env 1
      have hvar2 : ∃ r, evalOW 1 sepT_A env (.var 2) = some (x, r, []) :=
        run_var sepT_A env 2
      have hrem : ∃ r, evalOW 2 sepT_A env remP =
          some (List.replicate (n - j) false, r, []) := by
        simpa [remP, evalUnaryOp] using run_unary .fstW hvar1
      have hisNil : ∃ r, evalOW 3 sepT_A env (.unary .isNil remP) =
          some ([(List.replicate (n - j) false).isEmpty], r, []) :=
        run_unary .isNil hrem
      by_cases hdone : n - j = 0
      · have hnil : (List.replicate (n - j) false).isEmpty = true := by simp [hdone]
        rcases runQ_ite (f := .binary .pairW (.unary .tailW remP)
            (.binary .pairW (.unary (.consBit false) curIP) newRevP))
          hisNil.choose_spec (by simpa [hnil, isTrueHead] using hvar1.choose_spec) with ⟨ri, hite⟩
        have hlt_b : 3 + 1 + 1 ≤ 16 * n + 90 := by omega
        have hst_d : stepFn (pairWord (List.replicate (n - j) false)
            (pairWord (List.replicate j false) (sStar.take j).reverse)) b =
            pairWord (List.replicate (n - j) false)
              (pairWord (List.replicate j false) (sStar.take j).reverse) := by
          simp [stepFn, hdone]
        rw [hst_d]
        exact ⟨_, _, evalOW_fuel_mono hlt_b hite⟩
      · have hjlt : j < n := by omega
        have hsub : n - j = (n - 1 - j) + 1 := by omega
        have htail_val : (List.replicate (n - j) false).tail = List.replicate (n - 1 - j) false := by
          rw [hsub, List.replicate_succ, List.tail_cons]
        have hnil_val : (List.replicate (n - j) false).isEmpty = false := by
          rw [hsub, List.replicate_succ, List.isEmpty_cons]
        have hcurI : ∃ r, evalOW 3 sepT_A env curIP = some (List.replicate j false, r, []) := by
          simpa [curIP, evalUnaryOp] using run_unary .fstW (run_unary .sndW hvar1)
        have hrev : ∃ r, evalOW 3 sepT_A env revP = some ((sStar.take j).reverse, r, []) := by
          simpa [revP, evalUnaryOp] using run_unary .sndW (run_unary .sndW hvar1)
        have htail : ∃ r, evalOW 3 sepT_A env (.unary .tailW remP) =
            some (List.replicate (n - 1 - j) false, r, []) := by
          simpa [evalUnaryOp, htail_val] using run_unary .tailW hrem
        have hhdr : ∃ r, evalOW (x.length + 40) sepT_A env hdrP =
            some ([false, true] ++ List.replicate 16 false ++ x, r, []) := by
          have hc := run_const sepT_A env ([false, true] ++ List.replicate 16 false)
          have hb := run_binary .appendW hc hvar2
          have hle_h : (([false, true] ++ List.replicate 16 false).length + 1) + 1 +
              binOpCost .appendW ([false, true] ++ List.replicate 16 false) x + 1 ≤ x.length + 40 := by
            simp [binOpCost]; omega
          exact run_mono hle_h hb
        have htag : ∃ r, evalOW (n + 16) sepT_A env tagP = some (oneHotTag n j, r, []) := by
          have hcons := run_unary (.consBit true) htail
          have hb := run_binary .appendW hcurI hcons
          have htag_eq : evalBinOp .appendW (List.replicate j false)
              (evalUnaryOp (.consBit true) (List.replicate (n - 1 - j) false)) = oneHotTag n j := by
            simp [evalBinOp, evalUnaryOp, oneHotTag, List.append_assoc]
          have hle_t : 3 + (3 + 1) + binOpCost .appendW (List.replicate j false)
              (evalUnaryOp (.consBit true) (List.replicate (n - 1 - j) false)) + 1 ≤ n + 16 := by
            simp [binOpCost, evalUnaryOp]; omega
          rw [htag_eq] at hb
          exact run_mono hle_t hb
        have hqBit : ∃ r, evalOW (4 * n + 60) sepT_A env qBitP = some (bitWord x j, r, []) := by
          have hb := run_binary .appendW hhdr htag
          have hbw : evalBinOp .appendW ([false, true] ++ List.replicate 16 false ++ x) (oneHotTag n j) =
              bitWord x j := rfl
          have hle_q : (x.length + 40) + (n + 16) +
              binOpCost .appendW ([false, true] ++ List.replicate 16 false ++ x) (oneHotTag n j) + 1 ≤ 4 * n + 60 := by
            simp [binOpCost, oneHotTag_length hjlt, n]; omega
          rw [hbw] at hb
          exact run_mono hle_q hb
        have hor : ∃ r q, evalOW (4 * n + 61) sepT_A env (.oracleQuery qBitP) =
            some ([sepT_A (bitWord x j)], r, q) := by
          rcases hqBit with ⟨r0, hr0⟩
          exact ⟨r0, [bitWord x j], by simpa using runQ_oq hr0⟩
        have hnewRev : ∃ r q, evalOW (4 * n + 66) sepT_A env newRevP =
            some (sepT_A (bitWord x j) :: (sStar.take j).reverse, r, q) := by
          rcases hor with ⟨r1, q1, hr1⟩
          cases hbit : sepT_A (bitWord x j) with
          | true =>
              rcases run_unary (.consBit true) hrev with ⟨r2, hr2⟩
              rcases runQ_ite (f := .unary (.consBit false) revP) (by simpa [hbit] using hr1)
                (by simpa [isTrueHead, evalUnaryOp] using hr2) with ⟨ri, hi⟩
              exact ⟨_, _, evalOW_fuel_mono (by omega) hi⟩
          | false =>
              rcases run_unary (.consBit false) hrev with ⟨r2, hr2⟩
              rcases runQ_ite (t := .unary (.consBit true) revP) (by simpa [hbit] using hr1)
                (by simpa [isTrueHead, evalUnaryOp] using hr2) with ⟨ri, hi⟩
              exact ⟨_, _, evalOW_fuel_mono (by omega) hi⟩
        have hconsI := run_unary (.consBit false) hcurI
        rcases hnewRev with ⟨rnr, qnr, hrnr⟩
        rcases runQ_binary .pairW hconsI.choose_spec hrnr with ⟨rp2, hp2⟩
        have hlen_rev : (sepT_A (bitWord x j) :: (sStar.take j).reverse).length ≤ j + 1 := by simp
        have hp2' : evalOW (8 * n + 74) sepT_A env (.binary .pairW (.unary (.consBit false) curIP) newRevP) =
            some (pairWord (false :: List.replicate j false) (sepT_A (bitWord x j) :: (sStar.take j).reverse), _, _) :=
          evalOW_fuel_mono (by simp [binOpCost, evalUnaryOp]; omega) hp2
        rcases runQ_binary .pairW htail.choose_spec hp2' with ⟨rp1, hp1⟩
        have hp1' : evalOW (16 * n + 85) sepT_A env (.binary .pairW (.unary .tailW remP)
            (.binary .pairW (.unary (.consBit false) curIP) newRevP)) =
            some (pairWord (List.replicate (n - 1 - j) false)
              (pairWord (false :: List.replicate j false) (sepT_A (bitWord x j) :: (sStar.take j).reverse)), _, _) :=
          evalOW_fuel_mono (by simp [binOpCost, pairWord_length]; omega) hp1
        rcases hisNil with ⟨rnil, hrnil⟩
        rw [hnil_val] at hrnil
        rcases runQ_ite (t := .var 1) hrnil (by simpa [isTrueHead] using hp1') with ⟨ri, hite⟩
        have hstep_eq : stepFn (pairWord (List.replicate (n - j) false)
            (pairWord (List.replicate j false) (sStar.take j).reverse)) b =
            pairWord (List.replicate (n - 1 - j) false)
              (pairWord (false :: List.replicate j false) (sepT_A (bitWord x j) :: (sStar.take j).reverse)) := by
          dsimp only [stepFn]
          simp only [fstWord_pairWord, sndWord_pairWord, hnil_val, htail_val, Bool.false_eq_true, ↓reduceIte]
          congr 2; congr 1; congr 1
          simp [bitWord, oneHotTag, n, List.append_assoc]
        have hle_tot : 3 + (16 * n + 85) + 1 ≤ 16 * n + 90 := by omega
        exact ⟨_, _, evalOW_fuel_mono hle_tot (by simpa [bodyP, hstep_eq] using hite)⟩
    have hinv_step : ∀ acc b, Inv acc → Inv (stepFn acc b) := by
      rintro acc b ⟨j, hj, rfl⟩
      by_cases hdone : n - j = 0
      · exact ⟨j, hj, by simp [stepFn, hdone]⟩
      · have hjlt : j < n := by omega
        have hsub : n - j = (n - 1 - j) + 1 := by omega
        have htail_val : (List.replicate (n - j) false).tail = List.replicate (n - 1 - j) false := by
          rw [hsub, List.replicate_succ, List.tail_cons]
        have hnil_val : (List.replicate (n - j) false).isEmpty = false := by
          rw [hsub, List.replicate_succ, List.isEmpty_cons]
        refine ⟨j + 1, by omega, ?_⟩
        dsimp only [stepFn]
        simp only [fstWord_pairWord, sndWord_pairWord, hnil_val, htail_val, Bool.false_eq_true, ↓reduceIte]
        have hbw : ([false, true] ++ List.replicate 16 false ++ x) ++
            (List.replicate j false ++ true :: List.replicate (n - 1 - j) false) = bitWord x j := by
          simp [bitWord, oneHotTag, n, List.append_assoc]
        have hbt : sepT_A (bitWord x j) = sStar.getD j false := by
          simpa [sStar, e, n] using sepT_A_bitWord (x := x) (j := j) hjlt
        rw [hbw, hbt]
        have hsub2 : n - (j + 1) = n - 1 - j := by omega
        have htake_succ : (sStar.take (j + 1)).reverse = sStar.getD j false :: (sStar.take j).reverse := by
          rw [List.take_add_one, List.reverse_append]
          have hget : sStar[j]? = some (sStar.getD j false) := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : j < sStar.length)]
            rfl
          simp only [hget, Option.toList_some, List.reverse_singleton, List.singleton_append]
        rw [hsub2, ← List.replicate_succ]
        congr 2; exact htake_succ.symm
    -- Fold evaluation for `loopBits`:
    have hfold_loop : ∀ (k : Nat) (l : Word) (j : Nat), l.length = k → j + k = n →
        l.foldl stepFn (pairWord (List.replicate k false) (pairWord (List.replicate j false) (sStar.take j).reverse)) =
          pairWord [] (pairWord (List.replicate n false) sStar.reverse) := by
      intro k; induction k with
      | zero =>
          intro l j hl hsum; cases l with | cons _ _ => simp at hl | nil =>
          have hjn : j = n := by omega
          subst hjn; simp [List.take_of_length_le (Nat.le_of_eq hsStar_len)]
      | succ k ih =>
          intro l j hl hsum; cases l with | nil => simp at hl | cons c cs =>
          have hjlt : j < n := by omega
          have hsub : x.length + 15 - j = k := by simp only [n] at hsum; omega
          have hbw : ([false, true] ++ List.replicate 16 false ++ x) ++
              (List.replicate j false ++ true :: List.replicate k false) = bitWord x j := by
            simp [bitWord, oneHotTag, List.append_assoc]; omega
          have hbt : sepT_A (bitWord x j) = sStar.getD j false := by
            simpa [sStar, e, n] using sepT_A_bitWord (x := x) (j := j) hjlt
          have hs : stepFn (pairWord (false :: List.replicate k false)
              (pairWord (List.replicate j false) (sStar.take j).reverse)) c =
              pairWord (List.replicate k false)
                (pairWord (List.replicate (j + 1) false) (sStar.take (j + 1)).reverse) := by
            simp only [stepFn, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons, Bool.false_eq_true,
              ↓reduceIte, List.tail_cons, hbw, hbt]
            rw [← List.replicate_succ]
            congr 2
            rw [List.take_add_one, List.reverse_append]
            have hget : sStar[j]? = some (sStar.getD j false) := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : j < sStar.length)]
              rfl
            simp only [hget, Option.toList_some, List.reverse_singleton, List.singleton_append]
          rw [List.foldl_cons, List.replicate_succ, hs, ih cs (j + 1) (by simp at hl; omega) (by omega)]
    -- Assemble the complete `evalOW` trace of `prog`:
    have hxp_run : ∃ r, evalOW (x.length + 40) sepT_A [x] xpP = some (List.replicate 16 false ++ x, r, []) := by
      have hc := run_const sepT_A [x] (List.replicate 16 false)
      have hv := run_var sepT_A [x] 0
      have hb := run_binary .appendW hc hv
      have hle_xp : ((List.replicate 16 false).length + 1) + 1 +
          binOpCost .appendW (List.replicate 16 false) x + 1 ≤ x.length + 40 := by
        simp [binOpCost]; omega
      exact run_mono hle_xp (by simpa [xpP, evalBinOp] using hb)
    have hinit_run : ∃ r, evalOW (wlen.coeff * (x.length + 1) ^ wlen.deg + 4 * n + 40) sepT_A [x] initP =
        some (pairWord (List.replicate n false) (pairWord [] []), r, []) := by
      obtain ⟨r0, hr0⟩ := wlen.spec x
      have hr0' : evalOW (wlen.coeff * (x.length + 1) ^ wlen.deg) sepT_A [x] wlen.prog =
          some (List.replicate (1 * (x.length + 1)) false, r0, []) := by
        rw [(evalOW_oracleFree (O₁ := sepT_A) (O₂ := fun _ => false) wlen.oracleFree).1]; exact hr0
      have hc15 := run_const sepT_A [x] (List.replicate 15 false)
      have happ := run_binary .appendW hc15 ⟨r0, hr0'⟩
      have hrep : List.replicate 15 false ++ List.replicate (1 * (x.length + 1)) false = List.replicate n false := by
        rw [← List.replicate_add]; congr 1; simp only [n]; omega
      have happ' : ∃ r, evalOW (wlen.coeff * (x.length + 1) ^ wlen.deg + 2 * n + 20) sepT_A [x]
          (.binary .appendW (.const (List.replicate 15 false)) wlen.prog) =
          some (List.replicate n false, r, []) := by
        have hle_a : ((List.replicate 15 false).length + 1) + wlen.coeff * (x.length + 1) ^ wlen.deg +
            binOpCost .appendW (List.replicate 15 false) (List.replicate (1 * (x.length + 1)) false) + 1 ≤
            wlen.coeff * (x.length + 1) ^ wlen.deg + 2 * n + 20 := by
          simp [binOpCost, n]; omega
        simp only [evalBinOp, hrep] at happ
        exact run_mono hle_a happ
      have hc2 := run_const sepT_A [x] (pairWord [] [])
      have hp := run_binary .pairW happ' hc2
      have hle_p : (wlen.coeff * (x.length + 1) ^ wlen.deg + 2 * n + 20) + ((pairWord [] [] : Word).length + 1) +
          binOpCost .pairW (List.replicate n false) (pairWord [] []) + 1 ≤
          wlen.coeff * (x.length + 1) ^ wlen.deg + 4 * n + 40 := by
        have hlp1 : (pairWord [] [] : Word).length = 1 := rfl
        simp [binOpCost, hlp1]; omega
      exact run_mono hle_p (by simpa [initP, evalBinOp] using hp)
    have hloop_inv : ∀ (l : Word) (acc : Word), Inv acc →
        ∃ r q, evalLoop (l.length * (16 * n + 91)) sepT_A [x] bodyP l acc =
          some (l.foldl stepFn acc, r, q) := by
      intro l; induction l with
      | nil => intro acc _; exact ⟨0, [], by simp [evalLoop]⟩
      | cons b bs ih =>
          intro acc hinv
          rcases hstep_run acc b hinv with ⟨r1, q1, hr1⟩
          rcases ih (stepFn acc b) (hinv_step acc b hinv) with ⟨r2, q2, hr2⟩
          rcases runQ_evalLoop_cons hr1 hr2 with ⟨rl, hstepL⟩
          exact ⟨_, _, evalLoop_fuel_mono (by simp [List.length_cons, Nat.add_mul]; omega) hstepL⟩
    have hloop_res : (List.replicate 16 false ++ x).foldl stepFn
        (pairWord (List.replicate n false) (pairWord [] [])) =
        pairWord [] (pairWord (List.replicate n false) sStar.reverse) := by
      have hf := hfold_loop n (List.replicate 16 false ++ x) 0 (by simp [n]) (by omega)
      simpa [List.replicate_zero] using hf
    rcases hxp_run with ⟨rxp, hrxp⟩
    rcases hinit_run with ⟨rini, hrini⟩
    rcases hloop_inv (List.replicate 16 false ++ x) (pairWord (List.replicate n false) (pairWord [] []))
      ⟨0, Nat.zero_le _, by simp⟩ with ⟨rlp, qlp, hrlp⟩
    rw [hloop_res] at hrlp
    have hlp_len : (List.replicate 16 false ++ x).length = n := by simp [n]
    rw [hlp_len] at hrlp
    rcases runQ_loopBits hrxp hrini hrlp with ⟨rlb, hloop_run⟩
    let loopVal := pairWord [] (pairWord (List.replicate n false) sStar.reverse)
    have hsStar_run : ∃ r, evalOW (wrev.coeff * (n + 1) ^ wrev.deg + 4) sepT_A [loopVal, x] sStarP =
        some (sStar, r, []) := by
      have hsnd2 : ∃ r, evalOW 3 sepT_A [loopVal, x] (.unary .sndW (.unary .sndW (.var 0))) =
          some (sStar.reverse, r, []) := by
        simpa [loopVal, evalUnaryOp] using run_unary .sndW (run_unary .sndW (run_var sepT_A [loopVal, x] 0))
      obtain ⟨rr, hrr⟩ := wrev.spec sStar.reverse
      have hrr' : evalOW (wrev.coeff * (n + 1) ^ wrev.deg) sepT_A [sStar.reverse, loopVal, x] wrev.prog =
          some (sStar, rr, []) := by
        rw [evalOW_closed1 wrev.closed1,
          (evalOW_oracleFree (O₁ := sepT_A) (O₂ := fun _ => false) wrev.oracleFree).1]
        simpa [List.length_reverse, hsStar_len, List.reverse_reverse] using hrr
      exact run_mono (by omega) (run_letE hsnd2 ⟨rr, hrr'⟩)
    rcases hsStar_run with ⟨rss, hrss⟩
    have hleaf_run : ∃ r q, evalOW (4 * n + 40) sepT_A [sStar, loopVal, x]
        (.oracleQuery (.binary .appendW leafHdrP (.var 0))) = some ([universalELang x], r, q) := by
      have hc := run_const sepT_A [sStar, loopVal, x] ([false, false] ++ List.replicate 16 false)
      have hv2 := run_var sepT_A [sStar, loopVal, x] 2
      have hhdr := run_binary .appendW hc hv2
      have hhdr' : ∃ r, evalOW (n + 24) sepT_A [sStar, loopVal, x] leafHdrP =
          some ([false, false] ++ List.replicate 16 false ++ x, r, []) := by
        have hle1 : (([false, false] ++ List.replicate 16 false).length + 1) + 1 +
            binOpCost .appendW ([false, false] ++ List.replicate 16 false) x + 1 ≤ n + 24 := by
          simp [binOpCost, n]; omega
        exact run_mono hle1 (by simpa [leafHdrP, evalBinOp] using hhdr)
      have hv0 : ∃ r, evalOW 1 sepT_A [sStar, loopVal, x] (.var 0) = some (sStar, r, []) :=
        run_var sepT_A [sStar, loopVal, x] 0
      have hlw := run_binary .appendW hhdr' hv0
      have hlw_eq : evalBinOp .appendW ([false, false] ++ List.replicate 16 false ++ x) sStar = leafWord x sStar := rfl
      have hlw' : ∃ r, evalOW (4 * n + 38) sepT_A [sStar, loopVal, x] (.binary .appendW leafHdrP (.var 0)) =
          some (leafWord x sStar, r, []) := by
        have hle2 : (n + 24) + 1 + binOpCost .appendW ([false, false] ++ List.replicate 16 false ++ x) sStar + 1 ≤
            4 * n + 38 := by
          simp [binOpCost, hsStar_len, n]; omega
        rw [hlw_eq] at hlw
        exact run_mono hle2 hlw
      rcases hlw' with ⟨rlw, hrlw⟩
      have hor := runQ_oq hrlw
      have hval : sepT_A (leafWord x sStar) = universalELang x := by
        rw [sepT_A_leafWord hsStar_len]; simp [sStar, e, n]
      rw [hval] at hor
      exact ⟨_, _, evalOW_fuel_mono (by omega : 4 * n + 38 + 1 ≤ 4 * n + 40) hor⟩
    rcases hleaf_run with ⟨rlf, qlf, hrlf⟩
    rcases runQ_letE hrss hrlf with ⟨rbl, hbody_let⟩
    rcases runQ_letE hloop_run hbody_let with ⟨rfl_, hfull⟩
    have hpow_d : (x.length + 1) ^ wlen.deg ≤ (x.length + 1) ^ d :=
      Nat.pow_le_pow_right (by omega) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))
    have hpow_n : (n + 1) ^ wrev.deg ≤ 18 ^ d * (x.length + 1) ^ d := by
      have hn_le : n + 1 ≤ 18 * (x.length + 1) := by simp only [n]; omega
      have hdeg_rev : wrev.deg ≤ d := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
      calc (n + 1) ^ wrev.deg ≤ (18 * (x.length + 1)) ^ wrev.deg := Nat.pow_le_pow_left hn_le _
        _ = 18 ^ wrev.deg * (x.length + 1) ^ wrev.deg := Nat.mul_pow _ _ _
        _ ≤ 18 ^ d * (x.length + 1) ^ d :=
            Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hdeg_rev)
              (Nat.pow_le_pow_right (by omega) hdeg_rev)
    have hpow_n2 : n * n ≤ 18 ^ d * (x.length + 1) ^ d := by
      have h3 : 3 ≤ d := Nat.le_max_right _ _
      have h18 : 18 ^ 2 ≤ 18 ^ d := Nat.pow_le_pow_right (by decide) (by omega)
      have hx2 : (x.length + 1) ^ 2 ≤ (x.length + 1) ^ d := Nat.pow_le_pow_right (by omega) (by omega)
      have hn_le : n ≤ 18 * (x.length + 1) := by simp only [n]; omega
      calc n * n ≤ (18 * (x.length + 1)) * (18 * (x.length + 1)) := Nat.mul_le_mul hn_le hn_le
        _ = 18 ^ 2 * (x.length + 1) ^ 2 := by ring
        _ ≤ 18 ^ d * (x.length + 1) ^ d := Nat.mul_le_mul h18 hx2
    have h1_le_d : 1 ≤ (x.length + 1) ^ d := Nat.one_le_pow _ _ (by omega)
    have h1_le_18 : 1 ≤ 18 ^ d := Nat.one_le_pow _ _ (by decide)
    have hn_le_d : n ≤ 18 ^ d * (x.length + 1) ^ d := by
      have hpos_n : 1 ≤ n := by simp only [n]; omega
      exact Nat.le_trans (Nat.le_mul_of_pos_left n hpos_n) hpow_n2
    have hbudget : ((x.length + 40) + (wlen.coeff * (x.length + 1) ^ wlen.deg + 4 * n + 40) +
        n * (16 * n + 91) + 1) +
        ((wrev.coeff * (n + 1) ^ wrev.deg + 4) + (4 * n + 40) + 1) + 1 ≤ C * (x.length + 1) ^ d := by
      have hw1 : wlen.coeff * (x.length + 1) ^ wlen.deg ≤ wlen.coeff * (x.length + 1) ^ d :=
        Nat.mul_le_mul_left _ hpow_d
      have hw2 : wrev.coeff * (n + 1) ^ wrev.deg ≤ wrev.coeff * (18 ^ d * (x.length + 1) ^ d) :=
        Nat.mul_le_mul_left _ hpow_n
      have hmul_c : (wlen.coeff + wrev.coeff + 1) * (18 ^ d * (x.length + 1) ^ d) =
          wlen.coeff * (18 ^ d * (x.length + 1) ^ d) + wrev.coeff * (18 ^ d * (x.length + 1) ^ d) +
            18 ^ d * (x.length + 1) ^ d := by ring
      have hwl_18 : wlen.coeff * (x.length + 1) ^ d ≤ wlen.coeff * (18 ^ d * (x.length + 1) ^ d) := by
        have hmul1 : (x.length + 1) ^ d ≤ 18 ^ d * (x.length + 1) ^ d := Nat.le_mul_of_pos_left _ h1_le_18
        exact Nat.mul_le_mul_left wlen.coeff hmul1
      have hC_eq : C * (x.length + 1) ^ d =
          200 * ((wlen.coeff + wrev.coeff + 1) * (18 ^ d * (x.length + 1) ^ d)) + 500 * (x.length + 1) ^ d := by
        dsimp only [C]; ring
      have hnn : n * (16 * n + 91) = 16 * (n * n) + 91 * n := by ring
      omega
    exact ⟨_, _, evalOW_fuel_mono hbudget hfull⟩
  exact ⟨sepT_A_inE, fun B hB => redT_trans (redTT_imp_redT (redBTT_imp_redTT (redKTT_imp_redBTT
    (red1TT_imp_redKTT (Nat.le_refl 1) (redM_imp_red1TT (universalELang_m_complete.2 B hB)))))) hred⟩

/-- Diagonal test language `sepT_B ∈ InE` witnessing `¬ RedTT sepT_B sepT_A`. -/
def sepT_B (w : Word) : Bool :=
  if 16 ≤ w.length ∧ w == List.replicate (tower (stageOfLen w.length)) false then
    let e := stageOfLen w.length
    let wl := sepT_wl e
    let ans := (decodeWordList wl).map (fun q =>
      if q.length < tower e then sepT_A q
      else if q.length < 34 ∨ q.length % 2 = 1 then false
      else
        let n := (q.length - 2) / 2
        let hdr := q.take 2
        let body := q.drop 2
        let xp := body.take n
        let tail := body.drop n
        if xp.take 16 == List.replicate 16 false then
          if hdr == [false, true] then
            if isOneHotTag tail then (selectWitness (xp.drop 16) wl).getD (oneHotIdx tail) false else false
          else false
        else false)
    match evalOW (stageBud e) (fun _ => false) [pairWord w ans] (decodeProg (decodeCode2 e).2) with
    | none => true
    | some (v, _, _) => !(isTrueHead v)
  else false

/-- `sepT_B` belongs to concrete `InE`. -/
theorem sepT_B_inE : InE sepT_B := by
  rw [← expFn_iff_inE]
  have hcode1 : PolyFn (fun w : Word => fstWord (natToBits (stageOfLen w.length))) := polyFn_fst polyFn_stageBits
  have hcode2 : PolyFn (fun w : Word => fstWord (sndWord (natToBits (stageOfLen w.length)))) :=
    polyFn_fst (polyFn_snd polyFn_stageBits)
  have hsimQ := expFn_simStage (codeFn := fun n => (decodeCode2 n).1) hcode1 fun w _ => rfl
  -- Evaluate the bit-probe branch via `polyFn_sepT_bitEval` inside `expFn_mapWordList_guard`!
  rcases sepT_A_inE with ⟨wA⟩
  rcases polyFn_sepT_bitEval with ⟨wbit⟩
  have hcond : PolyFn (fun z : Word =>
      [decide ((sndWord z).length < (if 16 ≤ (fstWord z).length
        then List.replicate (tower (stageOfLen (fstWord z).length)) false else []).length)]) :=
    polyFn_of_eq (polyFn_comp polyFn_lenLe (polyFn_pair (polyFn_consBit false (polyFn_snd polyFn_id))
      (polyFn_comp polyFn_stageAnchorGuarded (polyFn_fst polyFn_id)))) fun z => by
      simp only [fstWord_pairWord, sndWord_pairWord, List.length_cons, Nat.lt_iff_add_one_le]
  rcases hcond with ⟨wc⟩
  rcases hsimQ with ⟨wsim⟩
  obtain ⟨Cw, hCw⟩ := expFn_length_bound ⟨wsim⟩
  let wlFn : Word → Word := fun w => if 16 ≤ w.length then sepT_wl (stageOfLen w.length) else []
  let evalQ : Word → Word → Bool := fun w q =>
    if q.length < (if 16 ≤ w.length then List.replicate (tower (stageOfLen w.length)) false else []).length then
      sepT_A q
    else isTrueHead (
      if q.length < 34 ∨ q.length % 2 = 1 then [false]
      else
        let n := (q.length - 2) / 2
        let hdr := q.take 2; let body := q.drop 2; let xp := body.take n; let tail := body.drop n
        if xp.take 16 == List.replicate 16 false then
          if hdr == [false, true] then
            if isOneHotTag tail then [(selectWitness (xp.drop 16) (wlFn w)).getD (oneHotIdx tail) false] else [false]
          else [false]
        else [false])
  -- Oracle-free `qProg` taking `pairWord w q`:
  let simOnWP : OWProg := .letE (.unary .fstW (.var 0)) wsim.prog
  let bitBranchP : OWProg := .letE (.binary .pairW (.unary .sndW (.var 0)) simOnWP) wbit.prog
  let qProg : OWProg := .ite wc.prog (.letE (.unary .sndW (.var 0)) wA.prog) bitBranchP
  have hof : OracleFree qProg = true := by
    simp [qProg, bitBranchP, simOnWP, OracleFree, wc.oracleFree, wA.oracleFree, wsim.oracleFree, wbit.oracleFree]
  have hcl : Closed1 qProg = true := by
    simp [qProg, bitBranchP, simOnWP, Closed1, ClosedAt, wc.closed1,
      closedAt_mono (by omega : 1 ≤ 2) wA.prog wA.closed1,
      closedAt_mono (by omega : 1 ≤ 2) wsim.prog wsim.closed1,
      closedAt_mono (by omega : 1 ≤ 2) wbit.prog wbit.closed1]
  let C_arg := Cw + 6
  let c_q := max (max wA.coeff wsim.coeff)
    (max (wc.coeff + wc.deg * C_arg) (wbit.coeff + wbit.deg * C_arg) + C_arg + 10) + 8
  have hans : ExpFn (fun w => (decodeWordList (wlFn w)).map (evalQ w)) := by
    refine expFn_mapWordList_guard (wlF := wlFn) ⟨wsim⟩ qProg c_q hof hcl fun w q hmem => ?_
    have hq_le : q.length < (wlFn w).length := decodeWordList_mem_length_lt hmem
    have hwl_le : (wlFn w).length ≤ 2 ^ (Cw * (w.length + 1)) := hCw w
    have hw_le : w.length ≤ 2 ^ (w.length + 1) := by have := Nat.lt_two_pow_self (n := w.length + 1); omega
    have hpos_Cw : 1 ≤ 2 ^ (Cw * (w.length + 1)) := Nat.one_le_pow _ _ (by decide)
    have hzl : (pairWord w q).length + 1 ≤ 2 ^ (C_arg * (w.length + 1)) := by
      simp only [pairWord_length]
      have h1 : 2 ^ (w.length + 1) ≤ 2 ^ ((Cw + 1) * (w.length + 1)) := by
        apply Nat.pow_le_pow_right (by decide); nlinarith
      have h2 : 2 ^ (Cw * (w.length + 1)) ≤ 2 ^ ((Cw + 1) * (w.length + 1)) := by
        apply Nat.pow_le_pow_right (by decide); nlinarith
      calc 2 * w.length + q.length + 1 + 1
          ≤ 16 * 2 ^ ((Cw + 1) * (w.length + 1)) := by omega
        _ = 2 ^ (4 + (Cw + 1) * (w.length + 1)) := by rw [Nat.pow_add]
        _ ≤ 2 ^ (C_arg * (w.length + 1)) := by
            apply Nat.pow_le_pow_right (by decide); dsimp only [C_arg]; nlinarith
    have hqwl : (pairWord q (wlFn w)).length + 1 ≤ 2 ^ (C_arg * (w.length + 1)) := by
      simp only [pairWord_length]
      calc 2 * q.length + (wlFn w).length + 1 + 1
          ≤ 4 * 2 ^ (Cw * (w.length + 1)) := by omega
        _ = 2 ^ (2 + Cw * (w.length + 1)) := by rw [Nat.pow_add]
        _ ≤ 2 ^ (C_arg * (w.length + 1)) := by
            apply Nat.pow_le_pow_right (by decide); dsimp only [C_arg]; nlinarith
    have hpoly_to_exp : ∀ (a b len : Nat), len ≤ 2 ^ (C_arg * (w.length + 1)) →
        a * len ^ b ≤ 2 ^ ((a + b * C_arg) * (w.length + 1)) := by
      intro a b len hlen
      have ha : a ≤ 2 ^ (a * (w.length + 1)) := by
        have := Nat.lt_two_pow_self (n := a)
        exact Nat.le_trans (by omega) (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right a (by omega)))
      have hb : len ^ b ≤ 2 ^ (b * C_arg * (w.length + 1)) := by
        calc len ^ b ≤ (2 ^ (C_arg * (w.length + 1))) ^ b := Nat.pow_le_pow_left hlen _
          _ = 2 ^ (C_arg * (w.length + 1) * b) := (Nat.pow_mul _ _ _).symm
          _ = 2 ^ (b * C_arg * (w.length + 1)) := by congr 1; ring
      calc a * len ^ b ≤ 2 ^ (a * (w.length + 1)) * 2 ^ (b * C_arg * (w.length + 1)) := Nat.mul_le_mul ha hb
        _ = 2 ^ (a * (w.length + 1) + b * C_arg * (w.length + 1)) := (Nat.pow_add _ _ _).symm
        _ = 2 ^ ((a + b * C_arg) * (w.length + 1)) := by congr 1; ring
    have hc_pow := hpoly_to_exp wc.coeff wc.deg _ hzl
    have hbit_pow := hpoly_to_exp wbit.coeff wbit.deg _ hqwl
    simp only [pairWord_length] at hc_pow hbit_pow
    have h1 : 2 ^ ((wc.coeff + wc.deg * C_arg) * (w.length + 1)) ≤ 2 ^ ((c_q - 8) * (w.length + 1)) := by
      apply Nat.pow_le_pow_right (by decide); exact Nat.mul_le_mul_right _ (by omega)
    have h2 : 2 ^ ((wbit.coeff + wbit.deg * C_arg) * (w.length + 1)) ≤ 2 ^ ((c_q - 8) * (w.length + 1)) := by
      apply Nat.pow_le_pow_right (by decide); exact Nat.mul_le_mul_right _ (by omega)
    have h3 : 2 ^ (wA.coeff * (w.length + 1)) ≤ 2 ^ ((c_q - 8) * (w.length + 1)) := by
      apply Nat.pow_le_pow_right (by decide); exact Nat.mul_le_mul_right _ (by omega)
    have h4 : 2 ^ (wsim.coeff * (w.length + 1)) ≤ 2 ^ ((c_q - 8) * (w.length + 1)) := by
      apply Nat.pow_le_pow_right (by decide); exact Nat.mul_le_mul_right _ (by omega)
    have h5 : 2 ^ (C_arg * (w.length + 1)) ≤ 2 ^ ((c_q - 8) * (w.length + 1)) := by
      apply Nat.pow_le_pow_right (by decide); exact Nat.mul_le_mul_right _ (by omega)
    have hpow8 : 256 * 2 ^ ((c_q - 8) * (w.length + 1)) ≤ 2 ^ (c_q * (w.length + 1)) := by
      have h256 : (256 : Nat) = 2 ^ 8 := rfl
      have hsub8 : 8 + (c_q - 8) * (w.length + 1) ≤ c_q * (w.length + 1) := by
        have : 8 + (c_q - 8) = c_q := by omega
        nlinarith
      rw [h256, ← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) hsub8
    have hpos8 : 1 ≤ 2 ^ ((c_q - 8) * (w.length + 1)) := Nat.one_le_pow _ _ (by decide)
    have hc_run := wc.spec (pairWord w q)
    simp only [fstWord_pairWord, sndWord_pairWord, pairWord_length] at hc_run
    have hsnd : ∃ r, evalOW 2 (fun _ => false) [pairWord w q] (.unary .sndW (.var 0)) = some (q, r, []) := by
      simpa [evalUnaryOp] using run_unary .sndW (run_var (fun _ => false) [pairWord w q] 0)
    by_cases hlt : q.length < (if 16 ≤ w.length then List.replicate (tower (stageOfLen w.length)) false else []).length
    · have hq_lt_w : q.length + 1 ≤ w.length + 1 := by
        by_cases hw : 16 ≤ w.length
        · have := (stageOfLen_spec hw).1; simp only [hw, ↓reduceIte, List.length_replicate] at hlt; omega
        · simp only [hw, ↓reduceIte, List.length_nil] at hlt; omega
      obtain ⟨rA, hrA⟩ := wA.spec q
      have hrA' : evalOW (2 ^ (wA.coeff * (w.length + 1))) (fun _ => false) [q, pairWord w q] wA.prog =
          some ([sepT_A q], rA + (2 ^ (wA.coeff * (w.length + 1)) - 2 ^ (wA.coeff * (q.length + 1))), []) := by
        rw [evalOW_closed1 wA.closed1]
        exact evalOW_fuel_mono (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hq_lt_w)) hrA
      have hlet := run_letE hsnd ⟨_, hrA'⟩
      have hite := run_ite (f := bitBranchP) hc_run (by simpa [hlt, isTrueHead] using hlet)
      have htot : wc.coeff * (2 * w.length + q.length + 1 + 1) ^ wc.deg +
          (2 + 2 ^ (wA.coeff * (w.length + 1)) + 1) + 1 ≤ 2 ^ (c_q * (w.length + 1)) := by omega
      exact run_mono htot (by simpa [qProg, evalQ, hlt] using hite)
    · have hfst : ∃ r, evalOW 2 (fun _ => false) [pairWord w q] (.unary .fstW (.var 0)) = some (w, r, []) := by
        simpa [evalUnaryOp] using run_unary .fstW (run_var (fun _ => false) [pairWord w q] 0)
      obtain ⟨rsim, hrsim⟩ := wsim.spec w
      have hrsim' : evalOW (2 ^ (wsim.coeff * (w.length + 1))) (fun _ => false) [w, pairWord w q] wsim.prog =
          some (wlFn w, rsim, []) := by rw [evalOW_closed1 wsim.closed1]; exact hrsim
      have hsim_run := run_letE hfst ⟨rsim, hrsim'⟩
      have hpair_run := run_binary .pairW hsnd hsim_run
      obtain ⟨rbit, hrbit⟩ := wbit.spec (pairWord q (wlFn w))
      simp only [fstWord_pairWord, sndWord_pairWord, pairWord_length] at hrbit
      have hrbit' : evalOW (wbit.coeff * (2 * q.length + (wlFn w).length + 1 + 1) ^ wbit.deg) (fun _ => false)
          [pairWord q (wlFn w), pairWord w q] wbit.prog = some ([evalQ w q], rbit, []) := by
        rw [evalOW_closed1 wbit.closed1]
        have hith_b : ∀ b : Bool, [isTrueHead [b]] = [b] := by intro b; cases b <;> rfl
        have hres_eq : (if q.length < 34 ∨ q.length % 2 = 1 then [false]
            else
              let n := (q.length - 2) / 2
              let hdr := q.take 2; let body := q.drop 2; let xp := body.take n; let tail := body.drop n
              if xp.take 16 == List.replicate 16 false then
                if hdr == [false, true] then
                  if isOneHotTag tail then [(selectWitness (xp.drop 16) (wlFn w)).getD (oneHotIdx tail) false]
                  else [false]
                else [false]
              else [false]) = [evalQ w q] := by
          dsimp only [evalQ]; simp only [hlt, ↓reduceIte]
          split_ifs <;> simp [hith_b]
        rw [hres_eq] at hrbit; exact hrbit
      have hbit_let := run_letE hpair_run ⟨rbit, hrbit'⟩
      have hite := run_ite (t := .letE (.unary .sndW (.var 0)) wA.prog) hc_run
        (by simpa [hlt, isTrueHead] using hbit_let)
      have hcost : binOpCost .pairW q (wlFn w) ≤ 2 ^ (C_arg * (w.length + 1)) := by
        simp only [binOpCost]; simp only [pairWord_length] at hqwl; omega
      have htot : wc.coeff * (2 * w.length + q.length + 1 + 1) ^ wc.deg +
          ((2 + (2 + 2 ^ (wsim.coeff * (w.length + 1)) + 1) + binOpCost .pairW q (wlFn w) + 1) +
            wbit.coeff * (2 * q.length + (wlFn w).length + 1 + 1) ^ wbit.deg + 1) + 1 ≤
          2 ^ (c_q * (w.length + 1)) := by omega
      exact run_mono htot hite
  have hsimEv := expFn_simProg (expFn_of_polyFn hcode2) (expFn_pair expFn_id hans) expFn_stageBudget
  have hbitE := expFn_ite (expFn_isNil hsimEv) (expFn_const [true])
    (expFn_ite (expFn_tailW hsimEv) (expFn_const [false]) (expFn_const [true]))
  have hge16 : ExpFn (fun w : Word => [decide (16 ≤ w.length)]) :=
    expFn_of_polyFn (polyFn_of_eq (polyFn_comp polyFn_lenLe (polyFn_pair (polyFn_const (List.replicate 16 false))
      polyFn_id)) fun w => by simp)
  have heqAnc := expFn_eqWord expFn_id (expFn_of_polyFn polyFn_stageAnchor)
  exact expFn_of_eq (expFn_ite hge16 (expFn_ite heqAnc hbitE (expFn_const [false])) (expFn_const [false])) fun w => by
    have hith : ∀ b : Bool, isTrueHead [b] = b := by intro b; cases b <;> rfl
    simp only [hith, sepT_B]
    by_cases hw : 16 ≤ w.length
    · simp only [hw, decide_true, ↓reduceIte, true_and, List.length_replicate]
      by_cases hanc : (w == List.replicate (tower (stageOfLen w.length)) false) = true
      · simp only [hanc, ↓reduceIte, decodeCode2]
        have hmap_eq : (decodeWordList (wlFn w)).map (evalQ w) =
            (decodeWordList (sepT_wl (stageOfLen w.length))).map (fun q =>
              if q.length < tower (stageOfLen w.length) then sepT_A q
              else if q.length < 34 ∨ q.length % 2 = 1 then false
              else
                let n := (q.length - 2) / 2
                let hdr := q.take 2; let body := q.drop 2; let xp := body.take n; let tail := body.drop n
                if xp.take 16 == List.replicate 16 false then
                  if hdr == [false, true] then
                    if isOneHotTag tail then
                      (selectWitness (xp.drop 16) (sepT_wl (stageOfLen w.length))).getD (oneHotIdx tail) false
                    else false
                  else false
                else false) := by
          simp only [wlFn, hw, ↓reduceIte]
          apply List.map_congr_left; intro q _
          dsimp only [evalQ]; simp only [hw, ↓reduceIte, List.length_replicate]
          by_cases hlt : q.length < tower (stageOfLen w.length)
          · simp only [hlt, ↓reduceIte]
          · simp only [hlt, ↓reduceIte]
            split_ifs <;> simp [wlFn, hw, hith]
        rw [hmap_eq]
        cases evalOW (stageBud (stageOfLen w.length)) (fun _ => false)
          [pairWord w ((decodeWordList (sepT_wl (stageOfLen w.length))).map (fun q =>
            if q.length < tower (stageOfLen w.length) then sepT_A q
            else if q.length < 34 ∨ q.length % 2 = 1 then false
            else
              let n := (q.length - 2) / 2
              let hdr := q.take 2; let body := q.drop 2; let xp := body.take n; let tail := body.drop n
              if xp.take 16 == List.replicate 16 false then
                if hdr == [false, true] then
                  if isOneHotTag tail then
                    (selectWitness (xp.drop 16) (sepT_wl (stageOfLen w.length))).getD (oneHotIdx tail) false
                  else false
                else false
              else false))]
          (decodeProg (bitsToNat (fstWord (sndWord (natToBits (stageOfLen w.length)))))) with
        | none => rfl
        | some res =>
            rcases res with ⟨v, r, q⟩
            simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons]
            cases v with | nil => rfl | cons b _ => cases b <;> rfl
      · have hanc' : (w == List.replicate (tower (stageOfLen w.length)) false) = false := Bool.eq_false_iff.mpr hanc
        simp [hanc']
    · simp [hw]

/-- No `≤_{tt}^p` reduction reduces `sepT_B` to `sepT_A`. -/
theorem sepT_B_not_redTT : ¬ RedTT sepT_B sepT_A := by
  rintro ⟨qs, ev, ⟨wq⟩, ⟨wev⟩, hspec⟩
  let cTot := (wev.coeff + 1) * (wq.coeff + 5) ^ wev.deg + wq.coeff + 1
  let dTot := max wq.deg (max wq.deg 1 * wev.deg)
  obtain ⟨E₀, hE₀⟩ := exists_stage_dominating_poly cTot dTot
  obtain ⟨e, he_ge, hcode⟩ := exists_stage_code2 (encodeProg wq.prog) (encodeProg wev.prog) E₀
  have hcode1 : (decodeCode2 e).1 = encodeProg wq.prog := by rw [hcode]
  have hcode2 : (decodeCode2 e).2 = encodeProg wev.prog := by rw [hcode]
  let z := List.replicate (tower e) false
  have hz_len : z.length = tower e := List.length_replicate
  have h16 := tower_ge_16 e
  have hbud_all := hE₀ e he_ge
  have hbud_q : wq.coeff * (z.length + 1) ^ wq.deg ≤ stageBud e := by
    rw [hz_len]
    have hpow : (tower e + 1) ^ wq.deg ≤ (tower e + 1) ^ dTot :=
      Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
    exact Nat.le_trans (Nat.mul_le_mul (by dsimp only [cTot]; omega) hpow) hbud_all
  obtain ⟨rq, hrq⟩ := wq.spec z
  have hq_mono := evalOW_fuel_mono hbud_q hrq
  have hwl_eq : sepT_wl e = encodeWordList (qs z) := by
    simp [sepT_wl, simStage, hcode1, decodeProg_encodeProg, z, hq_mono]
  have hQ_eq : decodeWordList (sepT_wl e) = qs z := by rw [hwl_eq, decodeWordList_encodeWordList]
  have hans_eq : (decodeWordList (sepT_wl e)).map (fun q =>
      if q.length < tower e then sepT_A q
      else if q.length < 34 ∨ q.length % 2 = 1 then false
      else
        let n := (q.length - 2) / 2
        let hdr := q.take 2; let body := q.drop 2; let xp := body.take n; let tail := body.drop n
        if xp.take 16 == List.replicate 16 false then
          if hdr == [false, true] then
            if isOneHotTag tail then (selectWitness (xp.drop 16) (sepT_wl e)).getD (oneHotIdx tail) false else false
          else false
        else false) = (qs z).map sepT_A := by
    rw [hQ_eq]
    apply List.map_congr_left
    intro q hq
    by_cases hlt : q.length < tower e
    · simp [hlt]
    · simp only [hlt, ↓reduceIte]
      exact (sepT_A_on_long_query e (hQ_eq.symm ▸ hq) (Nat.le_of_not_lt hlt)).symm
  have hrq_le := evalOW_fuel_le hrq
  obtain ⟨_, hwl_len, _⟩ := evalOW_bounds hrq
  simp only [envMax_singleton, hz_len] at hwl_len
  have harg_len : (pairWord z ((qs z).map sepT_A)).length + 1 ≤
      (wq.coeff + 5) * (tower e + 1) ^ max wq.deg 1 := by
    have hq_le_wl : (qs z).length ≤ (encodeWordList (qs z)).length := list_length_le_encodeWordList (qs z)
    have ht_pow : tower e + 1 ≤ (tower e + 1) ^ max wq.deg 1 := by
      calc tower e + 1 = (tower e + 1) ^ 1 := (Nat.pow_one _).symm
        _ ≤ (tower e + 1) ^ max wq.deg 1 := Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
    have hq_pow : (tower e + 1) ^ wq.deg ≤ (tower e + 1) ^ max wq.deg 1 :=
      Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
    have hmul_q : wq.coeff * (tower e + 1) ^ wq.deg ≤ wq.coeff * (tower e + 1) ^ max wq.deg 1 :=
      Nat.mul_le_mul_left _ hq_pow
    have hadd_mul : (wq.coeff + 5) * (tower e + 1) ^ max wq.deg 1 =
        wq.coeff * (tower e + 1) ^ max wq.deg 1 + 5 * (tower e + 1) ^ max wq.deg 1 := Nat.add_mul _ _ _
    simp only [pairWord_length, hz_len, List.length_map]; omega
  have hbud_ev : wev.coeff * ((pairWord z ((qs z).map sepT_A)).length + 1) ^ wev.deg ≤ stageBud e := by
    have hpow : ((pairWord z ((qs z).map sepT_A)).length + 1) ^ wev.deg ≤
        (wq.coeff + 5) ^ wev.deg * (tower e + 1) ^ dTot := by
      calc ((pairWord z ((qs z).map sepT_A)).length + 1) ^ wev.deg
          ≤ ((wq.coeff + 5) * (tower e + 1) ^ max wq.deg 1) ^ wev.deg := Nat.pow_le_pow_left harg_len _
        _ = (wq.coeff + 5) ^ wev.deg * ((tower e + 1) ^ max wq.deg 1) ^ wev.deg := Nat.mul_pow _ _ _
        _ = (wq.coeff + 5) ^ wev.deg * (tower e + 1) ^ (max wq.deg 1 * wev.deg) := by rw [← Nat.pow_mul]
        _ ≤ (wq.coeff + 5) ^ wev.deg * (tower e + 1) ^ dTot :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _))
    have hc_le : wev.coeff * (wq.coeff + 5) ^ wev.deg ≤ cTot := by
      have h1 : wev.coeff * (wq.coeff + 5) ^ wev.deg ≤ (wev.coeff + 1) * (wq.coeff + 5) ^ wev.deg :=
        Nat.mul_le_mul_right _ (by omega)
      dsimp only [cTot]; omega
    exact Nat.le_trans (by
      calc wev.coeff * ((pairWord z ((qs z).map sepT_A)).length + 1) ^ wev.deg
          ≤ wev.coeff * ((wq.coeff + 5) ^ wev.deg * (tower e + 1) ^ dTot) := Nat.mul_le_mul_left _ hpow
        _ = (wev.coeff * (wq.coeff + 5) ^ wev.deg) * (tower e + 1) ^ dTot := by ring
        _ ≤ cTot * (tower e + 1) ^ dTot := Nat.mul_le_mul_right _ hc_le) hbud_all
  obtain ⟨rev, hrev⟩ := wev.spec (pairWord z ((qs z).map sepT_A))
  simp only [fstWord_pairWord, sndWord_pairWord] at hrev
  have hev_mono := evalOW_fuel_mono hbud_ev hrev
  have hBz : sepT_B z = !(ev z ((qs z).map sepT_A)) := by
    simp only [sepT_B, hz_len, h16, stageOfLen_tower, z, beq_self_eq_true, and_self, ↓reduceIte,
      hans_eq, hcode2, decodeProg_encodeProg, hev_mono]
    cases ev z ((qs z).map sepT_A) <;> rfl
  have hcontr := hspec z
  rw [hBz] at hcontr
  cases h : ev z ((qs z).map sepT_A) <;> rw [h] at hcontr <;> cases hcontr

/-- **Watanabe (1987) Adaptive vs. Non-Adaptive Completeness (`Comp_{tt}(E) ⊊ Comp_T(E)`)**:
There exists `A ∈ InE` that is `≤_T^p`-complete for `InE` via adaptive binary-search bit queries
yet NOT `≤_{tt}^p`-complete for `InE`. -/
theorem watanabe87_tt_strict_sub_T_inE :
    ∃ A : Lang, IsComplete InE RedT A ∧ ¬ IsComplete InE RedTT A :=
  ⟨sepT_A, sepT_A_redT_complete, fun hcomp => sepT_B_not_redTT (hcomp.2 sepT_B sepT_B_inE)⟩

/-! ## Section 4: Complete Watanabe (1987) `E`-Completeness Lattice & `P = NP` Collapse Contrast -/

/-- **Complete Watanabe (1987) Polynomial-Time Completeness Lattice in Concrete `E`**:
Unconditionally (with zero unproved complexity hypotheses), concrete exponential time `InE` satisfies:
1. `Comp_m(E) = Comp_{1-tt}(E)` (Homer–Kurtz–Royer 1993),
2. `≤_m^p ⊊ ≤_{1-tt}^p` on non-trivial languages in `E` (Ladner–Lynch–Selman 1975),
3. `Comp_{k-tt}(E) ⊊ Comp_{(k+1)-tt}(E)` for every `k ≥ 1` (Watanabe 1987, witnessed by `(k+1)-dtt`-complete sets),
4. `Comp_{btt}(E) ⊊ Comp_{tt}(E)` (Watanabe 1987, witnessed by a `dtt`-complete set),
5. `Comp_{ctt}(E) ⊥ Comp_{dtt}(E)` (Watanabe 1987, via `2-dtt`/`2-ctt` complement duality),
6. `Comp_{tt}(E) ⊊ Comp_T(E)` (Watanabe 1987, via adaptive bit-probe witness recovery). -/
theorem watanabe87_complete_E_lattice :
    (∀ A : Lang, IsComplete InE Red1TT A ↔ IsComplete InE RedM A) ∧
    (∃ A : Lang, InE A ∧ (∃ w₁ w₀ : Word, A w₁ = true ∧ A w₀ = false) ∧
      Red1TT (complLang A) A ∧ ¬ RedM (complLang A) A) ∧
    (∀ k : Nat, 1 ≤ k → ∃ A : Lang,
      IsComplete InE (RedKDTT (k + 1)) A ∧ IsComplete InE (RedKTT (k + 1)) A ∧ ¬ IsComplete InE (RedKTT k) A) ∧
    (∃ A : Lang, IsComplete InE RedDTT A ∧ IsComplete InE RedTT A ∧ ¬ IsComplete InE RedBTT A) ∧
    ((∃ A : Lang, IsComplete InE (RedKDTT 2) A ∧ IsComplete InE RedDTT A ∧ ¬ IsComplete InE RedCTT A) ∧
     (∃ A : Lang, IsComplete InE (RedKCTT 2) A ∧ IsComplete InE RedCTT A ∧ ¬ IsComplete InE RedDTT A)) ∧
    (∃ A : Lang, IsComplete InE RedT A ∧ ¬ IsComplete InE RedTT A) :=
  ⟨fun _ => hkr93_oneTT_complete_iff_m_complete_inE,
   lls75_m_strict_sub_oneTT_inE,
   watanabe87_kTT_strict_hierarchy,
   watanabe87_btt_strict_sub_tt_inE,
   watanabe87_ctt_dtt_incomparable_inE,
   watanabe87_tt_strict_sub_T_inE⟩

/-- Every language in `InP` many-one reduces to any non-trivial language `A`. -/
theorem inP_redM_of_nontrivial {L A : Lang} (hL : InP L) {w₁ w₀ : Word}
    (h1 : A w₁ = true) (h0 : A w₀ = false) : RedM L A := by
  refine ⟨fun x => if L x then w₁ else w₀, ?_, fun x => by cases hx : L x <;> simp [hx, h1, h0]⟩
  exact polyFn_of_eq (polyFn_ite hL (polyFn_const w₁) (polyFn_const w₀)) fun x => by
    cases L x <;> rfl

/-- **`P = NP` Collapse Contrast**: If `InNP ⊆ InP`, then every non-trivial language `A ∈ InNP` is
already `RedM`-complete for `InNP`, collapsing every completeness notion from `RedM` through `RedT`
on non-trivial `InNP` sets (`IsComplete InNP RedM A ↔ IsComplete InNP RedT A`). -/
theorem p_eq_np_collapses_np_completeness_degrees (hPeqNP : ∀ L : Lang, InNP L → InP L)
    {A : Lang} (hA : InNP A) (hnt : ∃ w₁ w₀ : Word, A w₁ = true ∧ A w₀ = false) :
    IsComplete InNP RedM A ∧ (IsComplete InNP RedM A ↔ IsComplete InNP RedT A) := by
  rcases hnt with ⟨w₁, w₀, h1, h0⟩
  have hM : IsComplete InNP RedM A := ⟨hA, fun B hB => inP_redM_of_nontrivial (hPeqNP B hB) h1 h0⟩
  refine ⟨hM, ⟨fun hm => ⟨hm.1, fun B hB =>
      redTT_imp_redT (redBTT_imp_redTT (redKTT_imp_redBTT (red1TT_imp_redKTT (Nat.le_refl 1)
        (redM_imp_red1TT (hm.2 B hB)))))⟩, fun _ => hM⟩⟩

/-- **Contrapositive Barrier (`NP` vs. `E`)**: Separating `RedM`-completeness from `RedT`-completeness
for any non-trivial `A ∈ InNP` implies `¬ (∀ L, InNP L → InP L)` (`P ≠ NP`), explaining why Watanabe
(1987) obtains unconditional completeness separations in `E` where `E ≠ P` is already provable. -/
theorem np_completeness_separation_implies_p_ne_np
    (hsep : ∃ A : Lang, (∃ w₁ w₀ : Word, A w₁ = true ∧ A w₀ = false) ∧
      IsComplete InNP RedT A ∧ ¬ IsComplete InNP RedM A) :
    ¬ (∀ L : Lang, InNP L → InP L) := by
  rintro hPeqNP
  rcases hsep with ⟨A, hnt, hT, hnotM⟩
  exact hnotM ((p_eq_np_collapses_np_completeness_degrees hPeqNP hT.1 hnt).1)

/-! ## Section 5: Kernel-Checked `decide`/`rfl` Sharpness Witnesses & Diagonalization Traces -/

/-- Finite 2-query adaptive binary-search oracle functional over 4 addresses:
queries address `0`, then adaptively chooses address `2` (if `O 0 = true`) or `3` (if `O 0 = false`). -/
def adaptiveSearch4 (O : Fin 4 → Bool) : Bool :=
  if O 0 then O 2 else O 3

private theorem adaptiveSearch4_not_1tt_bits :
    ∀ (q : Fin 4) (b0 b1 : Bool),
      ∃ (o0 o1 o2 o3 : Bool),
        (if o0 then o2 else o3) ≠
          (let v := match q.val with | 0 => o0 | 1 => o1 | 2 => o2 | _ => o3
           if v then b1 else b0) := by
  decide

/-- Sharpness witness (1-query non-adaptive impossibility): no 1-query non-adaptive truth-table
`(q, f)` computes `adaptiveSearch4` across all 16 oracles `O : Fin 4 → Bool` (backed by `decide`). -/
theorem adaptiveSearch4_not_1tt :
    ∀ (q : Fin 4) (f : Bool → Bool), ∃ O : Fin 4 → Bool, adaptiveSearch4 O ≠ f (O q) := by
  intro q f
  obtain ⟨o0, o1, o2, o3, hne⟩ := adaptiveSearch4_not_1tt_bits q (f false) (f true)
  refine ⟨fun i => match i.val with | 0 => o0 | 1 => o1 | 2 => o2 | _ => o3, ?_⟩
  have hval : ∀ b : Bool, (if b then f true else f false) = f b := fun b => by cases b <;> rfl
  simpa [adaptiveSearch4, hval] using hne

private theorem adaptiveSearch4_not_2tt_bits :
    ∀ (q₁ q₂ : Fin 4) (b00 b01 b10 b11 : Bool),
      ∃ (o0 o1 o2 o3 : Bool),
        (if o0 then o2 else o3) ≠
          (let v1 := match q₁.val with | 0 => o0 | 1 => o1 | 2 => o2 | _ => o3
           let v2 := match q₂.val with | 0 => o0 | 1 => o1 | 2 => o2 | _ => o3
           if v1 then (if v2 then b11 else b10) else (if v2 then b01 else b00)) := by
  decide

/-- Sharpness witness (2-query non-adaptive impossibility): even with 2 non-adaptive queries `(q₁, q₂)`
and an arbitrary truth table `f : Bool → Bool → Bool`, no non-adaptive 2-query truth-table computes the
2-query adaptive search `adaptiveSearch4` (backed by `decide`). -/
theorem adaptiveSearch4_not_2tt :
    ∀ (q₁ q₂ : Fin 4) (f : Bool → Bool → Bool),
      ∃ O : Fin 4 → Bool, adaptiveSearch4 O ≠ f (O q₁) (O q₂) := by
  intro q₁ q₂ f
  obtain ⟨o0, o1, o2, o3, hne⟩ :=
    adaptiveSearch4_not_2tt_bits q₁ q₂ (f false false) (f false true) (f true false) (f true true)
  refine ⟨fun i => match i.val with | 0 => o0 | 1 => o1 | 2 => o2 | _ => o3, ?_⟩
  have hval : ∀ a b : Bool, (if a then (if b then f true true else f true false)
      else (if b then f false true else f false false)) = f a b := fun a b => by cases a <;> cases b <;> rfl
  simpa [adaptiveSearch4, hval] using hne

/-- Finite Boolean witness: 2-input conjunction `a && b` cannot be expressed as any 2-variable
disjunction over subsets of `{a, b}` (or constants), kernel-checked by `decide`. -/
theorem ctt_not_dtt_bool2 :
    ∀ (c₀ c₁ c₂ : Bool), ∃ a b : Bool,
      (a && b) ≠ (c₀ || (c₁ && a) || (c₂ && b)) := by
  decide

/-- Finite Boolean witness: 2-input disjunction `a || b` cannot be expressed as any 2-variable
conjunction over subsets of `{a, b}` (or constants), kernel-checked by `decide`. -/
theorem dtt_not_ctt_bool2 :
    ∀ (c₀ c₁ c₂ : Bool), ∃ a b : Bool,
      (a || b) ≠ (c₀ && (!c₁ || a) && (!c₂ || b)) := by
  decide

/-- Finite Boolean witness: unary negation `!a` is neither conjunctive nor disjunctive over `{a}`,
capturing the non-monotonicity separation between `≤_{1-tt}^p` and `≤_m^p`/`≤_{ctt}^p`/`≤_{dtt}^p`. -/
theorem negation_not_monotone_bool :
    (∀ (c₀ c₁ : Bool), ∃ a : Bool, (!a) ≠ (c₀ || (c₁ && a))) ∧
    (∀ (c₀ c₁ : Bool), ∃ a : Bool, (!a) ≠ (c₀ && (!c₁ || a))) := by
  decide

/-- Concrete kernel-checked trace of the Watanabe tower schedule and stage decoding
on small machine indices `e = 0, 1, 2`. -/
theorem watanabe87_schedule_trace_012 :
    tower 0 = 16 ∧ stageBud 0 = 16 ∧
    decodeCode1 0 = 0 ∧ decodeCode1 1 = 0 ∧ decodeCode1 2 = 0 ∧
    decodeCode2 0 = (0, 0) ∧ decodeCode2 1 = (0, 0) ∧ decodeCode2 2 = (0, 0) ∧
    decodeCode3 0 = (0, 0, 0) ∧ decodeCode3 1 = (0, 0, 0) ∧ decodeCode3 2 = (0, 0, 0) := by
  have hb1 : natToBits 1 = [true] := by rw [natToBits_succ 0]; simp [natToBits_zero]
  have hb2 : natToBits 2 = [false, true] := by rw [natToBits_succ 1]; simp [hb1]
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [decodeCode1, decodeCode2, decodeCode3, natToBits_zero, hb1, hb2, fstWord, sndWord,
      unpairWord, parseUnary, bitsToNat]

/-- Concrete kernel-checked `decide` trace of one-hot copy tags, free-copy selection, and fixed-width
binary increment, paired with the concrete witness-avoidance trace on a single-query list. -/
theorem watanabe87_witness_selection_trace :
    oneHotTag 3 0 = [true, false, false] ∧
    oneHotTag 3 1 = [false, true, false] ∧
    oneHotTag 3 2 = [false, false, true] ∧
    findFreeCopyIdx 3 [] [oneHotTag 3 0, oneHotTag 3 1] = 2 ∧
    incBitsFixed [false, false, false] = [true, false, false] ∧
    incBitsFixed [true, false, false] = [false, true, false] ∧
    incBitsFixed [true, true, false] = [false, false, true] ∧
    incBitsFixed [true, true, true] = [false, false, false] ∧
    leafWord [] (selectWitness [] (encodeWordList [leafWord [] (List.replicate 16 false)])) ∉
      [leafWord [] (List.replicate 16 false)] := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  have hlen : (encodeWordList [leafWord [] (List.replicate 16 false)]).length < 2 ^ (([ ] : Word).length + 16) := by
    simp [encodeWordList, leafWord, pairWord_length]
  have hnot := selectWitness_not_mem hlen
  rw [decodeWordList_encodeWordList] at hnot
  exact hnot

/-- Concrete kernel-checked trace of `OWProg` evaluation and Ladner–Lynch–Selman stage initialization
(`llsDecisionTable 0`, `llsLang`, and concrete negation evaluation in `evalOW`). -/
theorem watanabe87_evalOW_and_lls_trace :
    evalOW 10 (fun _ => false) [[true]] (.ite (.var 0) (.const [false]) (.const [true])) =
      some ([false], 6, []) ∧
    evalOW 10 (fun _ => false) [[false]] (.ite (.var 0) (.const [false]) (.const [true])) =
      some ([true], 6, []) ∧
    llsDecisionTable 0 = [] ∧
    llsLang [true] = true ∧ llsLang [] = false := by
  refine ⟨?_, ?_, rfl, llsLang_nontrivial.1, llsLang_nontrivial.2⟩ <;>
    simp [evalOW, isTrueHead]

end PNP.Watanabe87RedHierarchyAndSharpnessTheorem
