/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.HL94SparseCensusAndTreePruningCore
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Dedup
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Homer–Longpré (1994): Unified `k`-Induction, Conjunctive/Dual-Disjunctive, and Log-Advice Collapses

This module implements the core polynomial-time tree-pruning collapse algorithms for Steven Homer
and Luc Longpré, *"On reductions of `NP` sets to sparse sets"*, *Journal of Computer and System
Sciences* **48**(2):324–336 (1994), `doi:10.1016/s0022-0000(05)80006-6` (conference version: *6th
IEEE Structure in Complexity Theory Conference*, pp. 79–88, 1991, `doi:10.1109/sct.1991.160246`).

## Main Components

1. **Composable `WordProg` combinators and padding invariance (Section 1).** Polynomial evaluation
   programs `polyEvalProg`, list predicates `subsetListProg`/`disjointListProg`, truth-table
   padding and bounded-index restriction `padTTProg`/`restrictAtDynProg`/`indexOfBoundedProg`,
   and self-delimiting trailing-zero padding invariance `decodeCNF_encodeCNF_append`.
2. **Generic dyadic-frontier `CNF-SAT` solver (Section 2).** Constructs one unified `WordProg`
   `dyadicSatProg` that walks depths `0 … n` of the lexicographic assignment tree, doubling
   prefixes and invoking any sound polynomial-time frontier-pruning program `pruneStepProg`,
   proving `dyadic_frontier_sat_inP`.
3. **Elementary `k`-induction interval elimination for `≤_{k-tt}^p SPARSE` (Section 3).**
   Defines the recurrence `mReq 0 B = 1`, `mReq (k + 1) B = (2 * B * (k + 1) + 1) * (2 * mReq k B)`,
   greedy maximal pairwise-disjoint query extraction `greedyDisjointProg`, and recursive
   `elimProg k : WordProg`. Proves `elimProg_sound` and `hl94_btt_sparse_implies_sat_inP` for every
   fixed `k : Nat`, together with the quasipolynomial bound `hl94_logTT_quasipoly_bound` for
   `k = c * (Nat.log 2 n + 1)`.
4. **Unbounded conjunctive (`≤_c^p`) and dual disjunctive (`≤_d^p` to co-sparse / `UNSAT ≤_c^p`)
   collapses (Section 4).** Proves `hl94_conj_sparse_implies_sat_inP`,
   `hl94_unsat_conj_sparse_implies_sat_inP`, and `hl94_disj_cosparse_implies_sat_inP` with
   frontier cap `B + 1` via cumulative-union inclusion pruning.
5. **Adaptive query-tree expansion and logarithmic-advice / tally collapse (Section 5).**
   Compiles `ReducesBoundedT k L S` to `ReducesBTT (2 ^ k - 1) L S` (`hl94_boundedT_implies_reducesBTT`),
   `ReducesLogT c L S` to `ReducesTT L S` (`hl94_logT_implies_reducesTT`), and proves
   `hl94_inPLogAdvice_sat_implies_inP` and `hl94_logTOblivious_tally_implies_sat_inP`.
-/

set_option autoImplicit false

namespace PNP.HL94

/-! ## Section 1: `WordProg` Combinators and Trailing-Zero Padding Invariance -/

/-- `pairWord a b ++ pad = pairWord a (b ++ pad)` because `pairWord` is self-delimiting in `a`. -/
theorem pairWord_append_right (a b pad : Word) :
    pairWord a b ++ pad = pairWord a (b ++ pad) := by
  simp [pairWord, List.append_assoc]

/-- Appending arbitrary trailing padding bits to `encodeWordList xs` leaves `decodeWordList`
unchanged because the empty-list terminator is `false`. -/
theorem decodeWordList_encodeWordList_append (xs : List Word) (pad : Word) :
    decodeWordList (encodeWordList xs ++ pad) = xs := by
  induction xs with
  | nil => simp [encodeWordList, decodeWordList]
  | cons w ws ih =>
    simp only [encodeWordList, List.cons_append, pairWord_append_right]
    rw [decodeWordList]
    simp [fstWord_pairWord, sndWord_pairWord, ih]

/-- Appending arbitrary trailing padding bits to `encodeCNF φ` leaves `decodeCNF` unchanged. -/
theorem decodeCNF_encodeCNF_append (φ : CNF) (pad : Word) :
    decodeCNF (encodeCNF φ ++ pad) = φ := by
  simp [encodeCNF, decodeCNF, decodeWordList_encodeWordList_append, List.map_map,
    Function.comp_def]

/-- Appending trailing bits to any valid `encodeWordList` word preserves `decodeCNF` and hence
`cnfSatLang`. -/
theorem cnfSatLang_encodeWordList_append (xs : List Word) (pad : Word) :
    cnfSatLang (encodeWordList xs ++ pad) = cnfSatLang (encodeWordList xs) := by
  simp [cnfSatLang, decodeCNF, decodeWordList_encodeWordList_append]

/-- `WordProg` computing `unary ((xP.eval w).length ^ d)`. -/
def powLenProg : Nat → WordProg → WordProg
  | 0, _ => .const [true]
  | d + 1, xP => .mulLen xP (powLenProg d xP)

/-- Exact evaluation of `powLenProg`. -/
@[simp] theorem powLenProg_eval (d : Nat) (xP : WordProg) (w : Word) :
    (powLenProg d xP).eval w = unary ((xP.eval w).length ^ d) := by
  induction d with
  | zero => simp [powLenProg, WordProg.eval, unary]
  | succ k ih =>
    simp only [powLenProg, WordProg.eval, ih, unary_length, pow_succ']

/-- `WordProg` computing `unary (p.eval (xP.eval w).length)`. -/
def polyEvalProg (p : PolyBound) (xP : WordProg) : WordProg :=
  .mulLen (.const (unary p.coeff)) (powLenProg p.deg (.app xP (.const [true])))

/-- Exact evaluation of `polyEvalProg`. -/
@[simp] theorem polyEvalProg_eval (p : PolyBound) (xP : WordProg) (w : Word) :
    (polyEvalProg p xP).eval w = unary (p.eval (xP.eval w).length) := by
  simp [polyEvalProg, PolyBound.eval, WordProg.eval]

/-- Universal quantifier combinator over an encoded word list (`!anyList (!pred)`). -/
def allListProg (pred : WordProg) : WordProg :=
  (WordProg.anyList pred.notB).notB

/-- Exact acceptance of `allListProg pred`. -/
theorem allListProg_accepts (pred : WordProg) (ctx listW : Word) :
    (allListProg pred).accepts (pairWord ctx listW) =
      (decodeWordList listW).all (fun x => pred.accepts (pairWord ctx x)) := by
  rw [allListProg, WordProg.accepts_notB]
  simp only [WordProg.accepts, WordProg.eval, fstWord_pairWord, sndWord_pairWord,
    wordToBool_singleton, List.all_eq_not_any_not]
  congr 1
  induction decodeWordList listW with
  | nil => rfl
  | cons a as ih =>
    simp only [List.any_cons, ih]
    congr 1
    exact WordProg.accepts_notB pred (pairWord ctx a)

/-- `WordProg` checking whether every element of `decodeWordList (aP w)` belongs to
`decodeWordList (bP w)`. -/
def subsetListProg (aP bP : WordProg) : WordProg :=
  .comp (allListProg (.memList .snd .fst)) (.pair bP aP)

/-- Exact acceptance of `subsetListProg`. -/
theorem subsetListProg_accepts (aP bP : WordProg) (w : Word) :
    (subsetListProg aP bP).accepts w =
      (decodeWordList (aP.eval w)).all (fun x => decide (x ∈ decodeWordList (bP.eval w))) := by
  have h := allListProg_accepts (.memList .snd .fst) (bP.eval w) (aP.eval w)
  change (allListProg (.memList .snd .fst)).accepts (pairWord (bP.eval w) (aP.eval w)) = _
  rw [h]
  simp [WordProg.accepts, WordProg.eval]

/-- `WordProg` checking whether `decodeWordList (aP w)` and `decodeWordList (bP w)` are disjoint. -/
def disjointListProg (aP bP : WordProg) : WordProg :=
  .comp (allListProg (WordProg.memList .snd .fst).notB) (.pair bP aP)

/-- Exact acceptance of `disjointListProg`. -/
theorem disjointListProg_accepts (aP bP : WordProg) (w : Word) :
    (disjointListProg aP bP).accepts w =
      (decodeWordList (aP.eval w)).all (fun x => !(decide (x ∈ decodeWordList (bP.eval w)))) := by
  have h := allListProg_accepts (WordProg.memList .snd .fst).notB (bP.eval w) (aP.eval w)
  change (allListProg (WordProg.memList .snd .fst).notB).accepts
    (pairWord (bP.eval w) (aP.eval w)) = _
  rw [h]
  congr 1
  funext x
  rw [WordProg.accepts_notB]
  simp [WordProg.accepts, WordProg.eval]

/-- `WordProg` computing `padTT k (ttP.eval w)`. -/
def padTTProg (k : Nat) (ttP : WordProg) : WordProg :=
  .app (.takeWord (.const (unary (2 ^ k))) ttP)
    (.zeroLen (.subLen (.const (unary (2 ^ k))) ttP))

/-- Exact evaluation of `padTTProg`. -/
@[simp] theorem padTTProg_eval (k : Nat) (ttP : WordProg) (w : Word) :
    (padTTProg k ttP).eval w = padTT k (ttP.eval w) := by
  simp [padTTProg, padTT, WordProg.eval]

/-- Static `WordProg` computing `restrictAt k idx b (ttP.eval w)`. -/
def restrictAtStaticProg : Nat → Nat → Bool → WordProg → WordProg
  | k, 0, true, ttP => .dropWord (.const (unary (2 ^ k))) ttP
  | k, 0, false, ttP => .takeWord (.const (unary (2 ^ k))) ttP
  | 0, _ + 1, _, ttP => .takeWord (.const [true]) ttP
  | k + 1, idx + 1, b, ttP =>
      .app
        (restrictAtStaticProg k idx b (.takeWord (.const (unary (2 ^ (k + 1)))) ttP))
        (restrictAtStaticProg k idx b (.dropWord (.const (unary (2 ^ (k + 1)))) ttP))

/-- Exact evaluation of `restrictAtStaticProg`. -/
theorem restrictAtStaticProg_eval : ∀ (k idx : Nat) (b : Bool) (ttP : WordProg) (w : Word),
    (restrictAtStaticProg k idx b ttP).eval w = restrictAt k idx b (ttP.eval w)
  | k, 0, true, ttP, w => by simp [restrictAtStaticProg, restrictAt, WordProg.eval]
  | k, 0, false, ttP, w => by simp [restrictAtStaticProg, restrictAt, WordProg.eval]
  | 0, _ + 1, _, ttP, w => by simp [restrictAtStaticProg, restrictAt, WordProg.eval]
  | k + 1, idx + 1, b, ttP, w => by
    simp only [restrictAtStaticProg, restrictAt, WordProg.eval]
    rw [restrictAtStaticProg_eval k idx b, restrictAtStaticProg_eval k idx b]
    simp [WordProg.eval]

/-- Dynamic-index `WordProg` dispatching `idx ∈ {0, …, m}` to `restrictAtStaticProg k idx b`. -/
def restrictAtDynAux (k : Nat) (b : Bool) (idxP ttP : WordProg) : Nat → WordProg
  | 0 => restrictAtStaticProg k 0 b ttP
  | m + 1 =>
      .ite (.eqW (.unaryLen idxP) (.const (unary (m + 1))))
        (restrictAtStaticProg k (m + 1) b ttP)
        (restrictAtDynAux k b idxP ttP m)

/-- Exact evaluation of `restrictAtDynAux` whenever `(idxP.eval w).length ≤ m`. -/
theorem restrictAtDynAux_eval (k : Nat) (b : Bool) (idxP ttP : WordProg) (w : Word) :
    ∀ m : Nat, (idxP.eval w).length ≤ m →
      (restrictAtDynAux k b idxP ttP m).eval w = restrictAt k (idxP.eval w).length b (ttP.eval w)
  | 0, hle => by
    have h0 : (idxP.eval w).length = 0 := by omega
    rw [h0]
    exact restrictAtStaticProg_eval k 0 b ttP w
  | m + 1, hle => by
    have heq_cond : wordToBool ((WordProg.eqW idxP.unaryLen (.const (unary (m + 1)))).eval w) =
        decide ((idxP.eval w).length = m + 1) := by
      simp only [WordProg.eval, wordToBool_singleton]
      by_cases h : (idxP.eval w).length = m + 1
      · simp [h]
      · have hu : unary (idxP.eval w).length ≠ unary (m + 1) := fun he => h (by simpa using congrArg List.length he)
        simp [h, hu]
    unfold restrictAtDynAux
    rw [WordProg.eval, heq_cond]
    by_cases hlen : (idxP.eval w).length = m + 1
    · simp only [hlen, decide_true, ↓reduceIte]
      exact restrictAtStaticProg_eval k (m + 1) b ttP w
    · simp only [hlen, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact restrictAtDynAux_eval k b idxP ttP w m (by omega)

/-- `WordProg` finding the first index `j < m` with `(decodeWordList (listP w))[j]? = some (xP w)`,
returning `unary j` (or `unary m` if not found within the first `m` entries). -/
def indexOfBoundedAux (xP listP : WordProg) : Nat → Nat → WordProg
  | _, 0 => .const []
  | j, rem + 1 =>
      .ite (.andB (.lenLt (.const (unary j)) (.lenList listP))
            (.eqW (.nthList (.const (unary j)) listP) xP))
        (.const (unary j))
        (indexOfBoundedAux xP listP (j + 1) rem)

/-- Exact specification of `indexOfBoundedAux`: if `x` occurs in `xs` at some index `j ≤ t < j + rem`,
it returns `unary idx` with `idx < xs.length` and `xs[idx]? = some x`. -/
theorem indexOfBoundedAux_spec (xP listP : WordProg) (w : Word) :
    ∀ (rem j : Nat),
      (∃ t, j ≤ t ∧ t < j + rem ∧ (decodeWordList (listP.eval w))[t]? = some (xP.eval w)) →
      let idx := ((indexOfBoundedAux xP listP j rem).eval w).length
      idx < (decodeWordList (listP.eval w)).length ∧
        (decodeWordList (listP.eval w))[idx]? = some (xP.eval w)
  | 0, _, ⟨_, h1, h2, _⟩ => by omega
  | rem + 1, j, ⟨t, h1, h2, ht⟩ => by
    simp only [indexOfBoundedAux, WordProg.eval]
    have hcond : wordToBool (((WordProg.lenLt (.const (unary j)) (.lenList listP)).andB
        (.eqW (.nthList (.const (unary j)) listP) xP)).eval w) =
        (decide (j < (decodeWordList (listP.eval w)).length) &&
          decide ((decodeWordList (listP.eval w)).getD j [] = xP.eval w)) := by
      have h := WordProg.accepts_andB (WordProg.lenLt (.const (unary j)) (.lenList listP))
        (WordProg.eqW (.nthList (.const (unary j)) listP) xP) w
      simpa [WordProg.accepts, WordProg.eval] using h
    rw [hcond]
    by_cases hhit : j < (decodeWordList (listP.eval w)).length ∧
        (decodeWordList (listP.eval w)).getD j [] = xP.eval w
    · have hbt : (decide (j < (decodeWordList (listP.eval w)).length) &&
          decide ((decodeWordList (listP.eval w)).getD j [] = xP.eval w)) = true := by
        rw [decide_eq_true hhit.1, decide_eq_true hhit.2, Bool.and_true]
      simp only [hbt, ↓reduceIte, unary_length]
      refine ⟨hhit.1, ?_⟩
      have hget : (decodeWordList (listP.eval w))[j]? =
          some ((decodeWordList (listP.eval w)).getD j []) := by
        simp [List.getD_eq_getElem?_getD, hhit.1]
      rw [hget, hhit.2]
    · have hbf : (decide (j < (decodeWordList (listP.eval w)).length) &&
          decide ((decodeWordList (listP.eval w)).getD j [] = xP.eval w)) = false := by
        by_cases hlt : j < (decodeWordList (listP.eval w)).length
        · have hne : (decodeWordList (listP.eval w)).getD j [] ≠ xP.eval w :=
            fun he => hhit ⟨hlt, he⟩
          simp only [hlt, hne, decide_true, decide_false, Bool.true_and]
        · simp only [hlt, decide_false, Bool.false_and]
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      have hne_jt : t ≠ j := by
        intro heq
        subst heq
        have hlt : t < (decodeWordList (listP.eval w)).length := by
          by_contra hge
          rw [List.getElem?_eq_none (by omega)] at ht
          cases ht
        have hgd : (decodeWordList (listP.eval w)).getD t [] = xP.eval w := by
          simp [List.getD_eq_getElem?_getD, ht]
        exact hhit ⟨hlt, hgd⟩
      exact indexOfBoundedAux_spec xP listP w rem (j + 1) ⟨t, by omega, by omega, ht⟩

/-! ## Section 2: Generic Dyadic-Frontier `CNF-SAT` Solver (`dyadicSatProg`) -/

/-- Strictly increasing lexicographic order on equal-length prefixes of depth `d`. -/
def PrefixSorted (d : Nat) (ps : List Word) : Prop :=
  (∀ p ∈ ps, p.length = d) ∧
  (∀ i j, (hi : i < ps.length) → (hj : j < ps.length) → i < j →
    toNatMSB (ps[i]'hi) < toNatMSB (ps[j]'hj))

/-- Erasing an index from a `PrefixSorted d` list preserves `PrefixSorted d`. -/
theorem prefixSorted_eraseIdx {d : Nat} {ps : List Word} (hs : PrefixSorted d ps) (idx : Nat) :
    PrefixSorted d (ps.eraseIdx idx) := by
  refine ⟨fun p hp => hs.1 p (List.mem_of_mem_eraseIdx hp), fun i j hi hj hlt => ?_⟩
  by_cases hidx : idx < ps.length
  · have hlen : (ps.eraseIdx idx).length = ps.length - 1 := List.length_eraseIdx_of_lt hidx
    have hget : ∀ (u : Nat) (hu : u < (ps.eraseIdx idx).length),
        (ps.eraseIdx idx)[u]'hu =
          if _ : u < idx then ps[u]'(by omega) else ps[u + 1]'(by omega) := by
      intro u hu
      by_cases hlt' : u < idx
      · simp only [hlt', ↓reduceDIte]
        exact List.getElem_eraseIdx_of_lt hu hlt'
      · simp only [hlt', ↓reduceDIte]
        exact List.getElem_eraseIdx_of_ge hu (by omega)
    rw [hget i hi, hget j hj]
    by_cases hi' : i < idx <;> by_cases hj' : j < idx
    · simp only [hi', hj', ↓reduceDIte]; exact hs.2 i j _ _ hlt
    · simp only [hi', hj', ↓reduceDIte]; exact hs.2 i (j + 1) _ _ (by omega)
    · omega
    · simp only [hi', hj', ↓reduceDIte]; exact hs.2 (i + 1) (j + 1) _ _ (by omega)
  · have heq : ps.eraseIdx idx = ps := List.eraseIdx_of_length_le (by omega)
    simp only [heq] at hi hj ⊢
    exact hs.2 i j hi hj hlt

/-- Doubling each prefix `p ↦ [p ++ [false], p ++ [true]]` maps `PrefixSorted d` to
`PrefixSorted (d + 1)`. -/
def expandPrefixes (ps : List Word) : List Word :=
  ps.flatMap fun p => [p ++ [false], p ++ [true]]

/-- Length of `expandPrefixes ps` is `2 * ps.length`. -/
@[simp] theorem expandPrefixes_length (ps : List Word) :
    (expandPrefixes ps).length = 2 * ps.length := by
  induction ps with
  | nil => simp [expandPrefixes]
  | cons p ps ih => simp [expandPrefixes] at ih ⊢; omega

/-- Indexing into `expandPrefixes ps` at position `u < 2 * ps.length`. -/
theorem expandPrefixes_getElem (ps : List Word) (u : Nat) (hu : u < (expandPrefixes ps).length) :
    (expandPrefixes ps)[u]'hu =
      ps[u / 2]'(by rw [expandPrefixes_length] at hu; omega) ++ [decide (u % 2 = 1)] := by
  induction ps generalizing u with
  | nil => simp [expandPrefixes] at hu
  | cons p ps ih =>
    cases u with
    | zero => simp [expandPrefixes]
    | succ v =>
      cases v with
      | zero => simp [expandPrefixes]
      | succ w =>
        have hw : w < (expandPrefixes ps).length := by
          simp only [expandPrefixes_length, List.length_cons] at hu ⊢; omega
        have hstep : (expandPrefixes (p :: ps))[w + 2]'hu = (expandPrefixes ps)[w]'hw := rfl
        rw [hstep, ih w hw]
        have hdiv : (w + 2) / 2 = w / 2 + 1 := by omega
        have hmod : (w + 2) % 2 = w % 2 := by omega
        simp [hdiv, hmod]

/-- `expandPrefixes` preserves strict lexicographic order and increments depth by `1`. -/
theorem prefixSorted_expandPrefixes {d : Nat} {ps : List Word} (hs : PrefixSorted d ps) :
    PrefixSorted (d + 1) (expandPrefixes ps) := by
  refine ⟨?_, ?_⟩
  · intro q hq
    simp only [expandPrefixes, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hq
    obtain ⟨p, hp, rfl | rfl⟩ := hq <;> simp [hs.1 p hp]
  · intro i j hi hj hlt
    rw [expandPrefixes_getElem ps i hi, expandPrefixes_getElem ps j hj,
      toNatMSB_append, toNatMSB_append]
    simp only [List.length_singleton, pow_one, toNatMSB, List.length_nil, pow_zero, Nat.mul_one,
      Nat.add_zero]
    have hdiv_le : i / 2 ≤ j / 2 := Nat.div_le_div_right (Nat.le_of_lt hlt)
    rcases Nat.lt_or_eq_of_le hdiv_le with hdiv_lt | hdiv_eq
    · have hbase := hs.2 (i / 2) (j / 2) (by rw [expandPrefixes_length] at hi; omega)
        (by rw [expandPrefixes_length] at hj; omega) hdiv_lt
      by_cases h1 : i % 2 = 1 <;> by_cases h2 : j % 2 = 1 <;> simp [h1, h2] <;> omega
    · have hi0 : i % 2 = 0 := by omega
      have hj1 : j % 2 = 1 := by omega
      have hpeq : ps[i / 2]'(by rw [expandPrefixes_length] at hi; omega) =
          ps[j / 2]'(by rw [expandPrefixes_length] at hj; omega) := by congr 1
      rw [hpeq]
      simp [hi0, hj1]

/-- If `α.take d ∈ ps` and `d < α.length`, then `α.take (d + 1) ∈ expandPrefixes ps`. -/
theorem take_succ_mem_expandPrefixes {d : Nat} {α : Word} {ps : List Word}
    (hd : d < α.length) (hmem : α.take d ∈ ps) :
    α.take (d + 1) ∈ expandPrefixes ps := by
  simp only [expandPrefixes, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  refine ⟨α.take d, hmem, ?_⟩
  have hsplit : α.take (d + 1) = α.take d ++ [α[d]'hd] := List.take_succ_eq_append_getElem hd
  rw [hsplit]
  cases α[d]'hd
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Generic dyadic-frontier `CNF-SAT` `WordProg` parameterized by a polynomial frontier cap `capB`
and a single-step pruning program `pruneStepProg`.
On input `cnfW`, runs `n = cnfW.length + 1` levels starting from `[[]]`, expanding each prefix
and pruning down to `≤ capB.eval cnfW.length + 1`, then checking `cnfEvalProg`. -/
def dyadicSatProg (capB : PolyBound) (pruneStepProg : WordProg) : WordProg :=
  -- Input: `w = cnfW`.
  let nP : WordProg := .app (.unaryLen .id) (.const [true])
  let capP : WordProg := .app (polyEvalProg capB .id) (.const [true])
  -- Outer clamp: `(cap + 1) * (2 * n + 2) + 4` exceeds `(encodeWordList F).length` for `|F| ≤ cap`.
  let outerClampP : WordProg :=
    .app (.mulLen capP (.app (.app nP nP) (.const (unary 2)))) (.const (unary 4))
  -- Expand step on `pairWord _ F`: `flatMap (p ↦ [p ++ [false], p ++ [true]])`.
  let expandOne : WordProg :=
    .consList (.app .snd (.const [false]))
      (.consList (.app .snd (.const [true])) (.const (encodeWordList [])))
  let expandF (fP : WordProg) : WordProg :=
    .comp (.flatMapList expandOne) (.pair (.const []) fP)
  -- Inner pruning loop on input `pairWord cnfW F_exp`:
  -- `orig = pairWord cnfW F_exp`, `acc = F_cur`, `bound = capP`, `clamp = unaryLen F_exp`.
  let innerStep : WordProg :=
    let cnfOrig : WordProg := .comp .fst .fst
    let capOrig : WordProg := .app (polyEvalProg capB cnfOrig) (.const [true])
    let fCur : WordProg := .comp .snd .snd
    .ite (.lenLt capOrig (.lenList fCur))
      (.eraseIdxList (.comp pruneStepProg (.pair cnfOrig fCur)) fCur)
      fCur
  let innerLoop : WordProg :=
    .iter
      (.app (polyEvalProg capB .fst) (.const [true]))
      (.unaryLen .snd)
      .snd
      innerStep
  -- Outer step on `pairWord cnfW (pairWord (unary rem) F)`:
  let outerStep : WordProg :=
    .comp innerLoop (.pair .fst (expandF (.comp .snd .snd)))
  let finalFrontier : WordProg :=
    .iter nP outerClampP (.const (encodeWordList [[]])) outerStep
  .comp (.anyList (.comp cnfEvalProg (.pair .fst .snd))) (.pair .id finalFrontier)

/-- Soundness of the generic dyadic-frontier `CNF-SAT` solver: if `pruneStepProg` eliminates one
prefix strictly distinct from `αStar.take d` whenever `prefixes` is `PrefixSorted d` of length
`> capB.eval cnfW.length + 1` (`1 ≤ d ≤ cnfW.length + 1`), then `dyadicSatProg` decides `cnfSatLang`
in `InP`. -/
theorem dyadic_frontier_sat_inP (capB : PolyBound) (pruneStepProg : WordProg)
    (hprune : ∀ (cnfW : Word) (d : Nat) (ps : List Word),
      1 ≤ d → d ≤ cnfW.length + 1 →
      PrefixSorted d ps →
      capB.eval cnfW.length + 1 < ps.length →
      let j := (pruneStepProg.eval (pairWord cnfW (encodeWordList ps))).length
      j < ps.length ∧
        ∀ αStar : Word, αStar.length = cnfW.length + 1 →
          (decodeCNF cnfW).evalWord αStar = true →
          (∀ β : Word, β.length = cnfW.length + 1 → (decodeCNF cnfW).evalWord β = true →
            toNatMSB β ≤ toNatMSB αStar) →
          ps[j]? ≠ some (αStar.take d)) :
    InP cnfSatLang := by
  let prog := dyadicSatProg capB pruneStepProg
  obtain ⟨Tp, hTp⟩ := prog.exists_clock
  refine ⟨prog, Tp, fun w => (hTp w).1, fun w => ?_⟩
  set n := w.length + 1
  set cap := capB.eval w.length + 1
  set clampOut := cap * (2 * n + 2) + 4
  have hcap_pos : 1 ≤ cap := by omega
  let expandFn : Word → Word := fun fW => encodeWordList (expandPrefixes (decodeWordList fW))
  let innerStepFn : Word → Word := fun z =>
    let cnfOrig := fstWord (fstWord z)
    let fCur := sndWord (sndWord z)
    if capB.eval cnfOrig.length + 1 < (decodeWordList fCur).length then
      encodeWordList ((decodeWordList fCur).eraseIdx
        (pruneStepProg.eval (pairWord cnfOrig fCur)).length)
    else fCur
  let outerStepFn : Word → Word := fun z =>
    let fExp := expandFn (sndWord (sndWord z))
    iterEval innerStepFn (pairWord (fstWord z) fExp) fExp.length (capB.eval (fstWord z).length + 1) fExp
  -- Show `innerStepFn` preserves `PrefixSorted d`, shrinks length by 1 when `> cap`, and keeps `αStar.take d`.
  have hinner : ∀ (d : Nat) (fExpW : Word) (ps : List Word) (steps : Nat),
      1 ≤ d → d ≤ n →
      PrefixSorted d ps →
      (encodeWordList ps).length ≤ fExpW.length →
      ps.length ≤ cap + steps →
      let outW := iterEval innerStepFn (pairWord w fExpW) fExpW.length steps (encodeWordList ps)
      ∃ qs : List Word, outW = encodeWordList qs ∧ PrefixSorted d qs ∧ qs.length ≤ cap ∧
        (∀ αStar : Word, αStar.length = n →
          (decodeCNF w).evalWord αStar = true →
          (∀ β : Word, β.length = n → (decodeCNF w).evalWord β = true →
            toNatMSB β ≤ toNatMSB αStar) →
          αStar.take d ∈ ps → αStar.take d ∈ qs) := by
    intro d fExpW ps steps
    induction steps generalizing ps with
    | zero =>
      intro _ _ hsort hlen hcap_le
      refine ⟨ps, ?_, hsort, by omega, fun _ _ _ _ hmem => hmem⟩
      simp [iterEval, List.take_of_length_le hlen]
    | succ s ih =>
      intro hd1 hdn hsort hlen hcap_le
      simp only [iterEval]
      by_cases hgt : cap < ps.length
      · have hpr := hprune w d ps hd1 hdn hsort hgt
        set j := (pruneStepProg.eval (pairWord w (encodeWordList ps))).length
        have hstep_eq : innerStepFn (pairWord w fExpW |> fun o =>
            pairWord o (pairWord (unary s) (encodeWordList ps))) =
            encodeWordList (ps.eraseIdx j) := by
          simp [innerStepFn, fstWord_pairWord, sndWord_pairWord, decodeWordList_encodeWordList,
            cap, hgt, j]
        have hlen' : (encodeWordList (ps.eraseIdx j)).length ≤ fExpW.length :=
          le_trans (encodeWordList_eraseIdx_length_le ps j) hlen
        have htake_eq : (innerStepFn (pairWord (pairWord w fExpW)
            (pairWord (unary s) (encodeWordList ps)))).take fExpW.length =
            encodeWordList (ps.eraseIdx j) := by
          rw [hstep_eq, List.take_of_length_le hlen']
        rw [htake_eq]
        have hsort' := prefixSorted_eraseIdx hsort j
        have hps_len' : (ps.eraseIdx j).length ≤ cap + s := by
          rw [List.length_eraseIdx_of_lt hpr.1]; omega
        obtain ⟨qs, hqs_eq, hqs_sort, hqs_len, hqs_mem⟩ := ih (ps.eraseIdx j) hd1 hdn hsort' hlen' hps_len'
        refine ⟨qs, hqs_eq, hqs_sort, hqs_len, fun αStar hα hsat hmax hmem => ?_⟩
        apply hqs_mem αStar hα hsat hmax
        obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hmem
        have hne : idx ≠ j := by
          intro heq
          have hsome : ps[j]? = some (αStar.take d) := by
            rw [← heq, List.getElem?_eq_getElem hidx, hget]
          exact hpr.2 αStar hα hsat hmax hsome
        by_cases hlt : idx < j
        · have hidx' : idx < (ps.eraseIdx j).length := by
            rw [List.length_eraseIdx_of_lt hpr.1]; omega
          have hget' : (ps.eraseIdx j)[idx]'hidx' = ps[idx]'hidx :=
            List.getElem_eraseIdx_of_lt hidx' hlt
          rw [← hget, ← hget']
          exact List.getElem_mem hidx'
        · have hidx' : idx - 1 < (ps.eraseIdx j).length := by
            rw [List.length_eraseIdx_of_lt hpr.1]; omega
          have hge : j ≤ idx - 1 := by omega
          have hget' : (ps.eraseIdx j)[idx - 1]'hidx' = ps[idx]'hidx := by
            have := List.getElem_eraseIdx_of_ge hidx' hge
            simpa [show idx - 1 + 1 = idx by omega] using this
          rw [← hget, ← hget']
          exact List.getElem_mem hidx'
      · have hstep_eq : innerStepFn (pairWord (pairWord w fExpW)
            (pairWord (unary s) (encodeWordList ps))) = encodeWordList ps := by
          simp [innerStepFn, fstWord_pairWord, sndWord_pairWord, decodeWordList_encodeWordList,
            cap, hgt]
        rw [hstep_eq, List.take_of_length_le hlen]
        exact ih ps hd1 hdn hsort hlen (by omega)
  -- Outer induction: `t` remaining steps from depth `d` (`d + t = n`) yields depth-`n` frontier.
  have houter : ∀ (t d : Nat) (ps : List Word),
      d + t = n →
      PrefixSorted d ps →
      ps.length ≤ cap →
      let outW := iterEval outerStepFn w clampOut t (encodeWordList ps)
      ∃ qs : List Word, outW = encodeWordList qs ∧ PrefixSorted n qs ∧ qs.length ≤ cap ∧
        (∀ αStar : Word, αStar.length = n →
          (decodeCNF w).evalWord αStar = true →
          (∀ β : Word, β.length = n → (decodeCNF w).evalWord β = true →
            toNatMSB β ≤ toNatMSB αStar) →
          αStar.take d ∈ ps → αStar ∈ qs) := by
    intro t
    induction t with
    | zero =>
      intro d ps hdt hsort hplen
      have hdn : d = n := by omega
      subst hdn
      have hlen_le : (encodeWordList ps).length ≤ clampOut := by
        have hfor : ∀ p ∈ ps, p.length ≤ n := fun p hp => by rw [hsort.1 p hp]
        have h1 := encodeWordList_length_le_of_forall hfor
        have h2 : ps.length * (2 * n + 2) ≤ cap * (2 * n + 2) := Nat.mul_le_mul_right _ hplen
        omega
      refine ⟨ps, ?_, hsort, hplen, fun αStar hα _ _ hmem => ?_⟩
      · simp [iterEval, List.take_of_length_le hlen_le]
      · simpa [List.take_of_length_le (le_of_eq hα)] using hmem
    | succ t' ih =>
      intro d ps hdt hsort hplen
      simp only [iterEval]
      have hsort_exp : PrefixSorted (d + 1) (expandPrefixes ps) := prefixSorted_expandPrefixes hsort
      have hexp_len : (expandPrefixes ps).length ≤ cap + cap := by
        rw [expandPrefixes_length]; omega
      have hstep_inner := hinner (d + 1) (encodeWordList (expandPrefixes ps)) (expandPrefixes ps) cap
        (by omega) (by omega) hsort_exp (Nat.le_refl _) hexp_len
      obtain ⟨mid, hmid_eq, hmid_sort, hmid_len, hmid_mem⟩ := hstep_inner
      have hmid_enc_le : (encodeWordList mid).length ≤ clampOut := by
        have hfor : ∀ p ∈ mid, p.length ≤ n := fun p hp => by rw [hmid_sort.1 p hp]; omega
        have h1 := encodeWordList_length_le_of_forall hfor
        have h2 : mid.length * (2 * n + 2) ≤ cap * (2 * n + 2) := Nat.mul_le_mul_right _ hmid_len
        omega
      have houter_eq : outerStepFn (pairWord w (pairWord (unary t') (encodeWordList ps))) =
          encodeWordList mid := by
        simpa [outerStepFn, expandFn, fstWord_pairWord, sndWord_pairWord,
          decodeWordList_encodeWordList, cap] using hmid_eq
      rw [houter_eq, List.take_of_length_le hmid_enc_le]
      obtain ⟨qs, hqs_eq, hqs_sort, hqs_len, hqs_mem⟩ := ih (d + 1) mid (by omega) hmid_sort hmid_len
      refine ⟨qs, hqs_eq, hqs_sort, hqs_len, fun αStar hα hsat hmax hmem => ?_⟩
      apply hqs_mem αStar hα hsat hmax
      apply hmid_mem αStar hα hsat hmax
      exact take_succ_mem_expandPrefixes (by omega) hmem
  -- Connect `dyadicSatProg.eval w` to `iterEval outerStepFn`!
  have heval_innerStep : ∀ z : Word,
      (WordProg.ite
        (.lenLt (.app (polyEvalProg capB (.comp .fst .fst)) (.const [true]))
          (.lenList (.comp .snd .snd)))
        (.eraseIdxList (.comp pruneStepProg (.pair (.comp .fst .fst) (.comp .snd .snd)))
          (.comp .snd .snd))
        (.comp .snd .snd)).eval z = innerStepFn z := by
    intro z
    simp only [WordProg.eval, polyEvalProg_eval, innerStepFn, List.length_append, unary_length,
      List.length_singleton, wordToBool_singleton]
    by_cases h : capB.eval (fstWord (fstWord z)).length + 1 <
        (decodeWordList (sndWord (sndWord z))).length <;> simp [h]
  have heval_outerStep : ∀ z : Word,
      (WordProg.comp
        (.iter
          (.app (polyEvalProg capB .fst) (.const [true]))
          (.unaryLen .snd)
          .snd
          (.ite
            (.lenLt (.app (polyEvalProg capB (.comp .fst .fst)) (.const [true]))
              (.lenList (.comp .snd .snd)))
            (.eraseIdxList (.comp pruneStepProg (.pair (.comp .fst .fst) (.comp .snd .snd)))
              (.comp .snd .snd))
            (.comp .snd .snd)))
        (.pair .fst
          (.comp
            (.flatMapList (.consList (.app .snd (.const [false]))
              (.consList (.app .snd (.const [true])) (.const (encodeWordList [])))))
            (.pair (.const []) (.comp .snd .snd))))).eval z = outerStepFn z := by
    intro z
    have hfn : (WordProg.ite
        (.lenLt (.app (polyEvalProg capB (.comp .fst .fst)) (.const [true]))
          (.lenList (.comp .snd .snd)))
        (.eraseIdxList (.comp pruneStepProg (.pair (.comp .fst .fst) (.comp .snd .snd)))
          (.comp .snd .snd))
        (.comp .snd .snd)).eval = innerStepFn := funext heval_innerStep
    change iterEval _ _ _ _ _ = outerStepFn z
    rw [hfn]
    simp [WordProg.eval, polyEvalProg_eval, outerStepFn, expandFn, expandPrefixes]
  have hclamp_eq :
      ((WordProg.app
        (.mulLen (.app (polyEvalProg capB .id) (.const [true]))
          (.app (.app (.app (.unaryLen .id) (.const [true])) (.app (.unaryLen .id) (.const [true])))
            (.const (unary 2))))
        (.const (unary 4))).eval w).length = clampOut := by
    simp only [WordProg.eval, polyEvalProg_eval, List.length_append, unary_length,
      List.length_singleton, clampOut, cap, n]
    ring
  have hinit_sort : PrefixSorted 0 [[]] := ⟨by simp, fun i j hi hj hlt => by simp at hj; omega⟩
  obtain ⟨qs, hqs_eq, _, _, hqs_mem⟩ := houter n 0 [[]] (Nat.zero_add n) hinit_sort hcap_pos
  have hprog_acc : prog.accepts w = qs.any fun α => (decodeCNF w).evalWord α := by
    have hfn : (WordProg.comp
        (.iter
          (.app (polyEvalProg capB .fst) (.const [true]))
          (.unaryLen .snd)
          .snd
          (.ite
            (.lenLt (.app (polyEvalProg capB (.comp .fst .fst)) (.const [true]))
              (.lenList (.comp .snd .snd)))
            (.eraseIdxList (.comp pruneStepProg (.pair (.comp .fst .fst) (.comp .snd .snd)))
              (.comp .snd .snd))
            (.comp .snd .snd)))
        (.pair .fst
          (.comp
            (.flatMapList (.consList (.app .snd (.const [false]))
              (.consList (.app .snd (.const [true])) (.const (encodeWordList [])))))
            (.pair (.const []) (.comp .snd .snd))))).eval = outerStepFn := funext heval_outerStep
    have hfront :
        (WordProg.iter
          (.app (.unaryLen .id) (.const [true]))
          (.app
            (.mulLen (.app (polyEvalProg capB .id) (.const [true]))
              (.app (.app (.app (.unaryLen .id) (.const [true])) (.app (.unaryLen .id) (.const [true])))
                (.const (unary 2))))
            (.const (unary 4)))
          (.const (encodeWordList [[]]))
          (.comp
            (.iter
              (.app (polyEvalProg capB .fst) (.const [true]))
              (.unaryLen .snd)
              .snd
              (.ite
                (.lenLt (.app (polyEvalProg capB (.comp .fst .fst)) (.const [true]))
                  (.lenList (.comp .snd .snd)))
                (.eraseIdxList (.comp pruneStepProg (.pair (.comp .fst .fst) (.comp .snd .snd)))
                  (.comp .snd .snd))
                (.comp .snd .snd)))
            (.pair .fst
              (.comp
                (.flatMapList (.consList (.app .snd (.const [false]))
                  (.consList (.app .snd (.const [true])) (.const (encodeWordList [])))))
                (.pair (.const []) (.comp .snd .snd)))))).eval w = encodeWordList qs := by
      change iterEval _ w _ _ _ = encodeWordList qs
      rw [hfn, hclamp_eq]
      simpa [WordProg.eval, n] using hqs_eq
    change wordToBool ((WordProg.anyList (.comp cnfEvalProg (.pair .fst .snd))).eval
      (pairWord w _)) = _
    rw [hfront]
    simp only [WordProg.eval, fstWord_pairWord, sndWord_pairWord, decodeWordList_encodeWordList,
      wordToBool_singleton]
    congr 1
    funext α
    exact cnfEvalProg_accepts w α
  apply Bool.eq_iff_iff.mpr
  rw [hprog_acc, cnfSatLang_iff, List.any_eq_true]
  constructor
  · rintro ⟨α, _, hsat⟩
    exact ⟨fun i => α.getD i false, hsat⟩
  · intro hsat
    obtain ⟨αStar, hα_len, hα_sat, hα_max⟩ :=
      max_sat_assignment_exists (decodeCNF_varBound_le w) hsat
    have hmem : αStar ∈ qs := hqs_mem αStar hα_len hα_sat hα_max (by simp)
    exact ⟨αStar, hmem, hα_sat⟩

/-! ## Section 3: Elementary `k`-Induction Interval Elimination for `≤_{k-tt}^p SPARSE` -/

/-- Exact sample-size threshold `M(k, B)` for `k`-bounded truth-table cut elimination with
census bound `B`: `M(0, B) = 1` and `M(k + 1, B) = (2 * B * (k + 1) + 1) * (2 * M(k, B))`. -/
def mReq : Nat → Nat → Nat
  | 0, _ => 1
  | k + 1, B => (2 * B * (k + 1) + 1) * (2 * mReq k B)

/-- `mReq k B` is always at least `1`. -/
theorem mReq_pos (k B : Nat) : 1 ≤ mReq k B := by
  induction k with
  | zero => exact Nat.le_refl 1
  | succ k ih =>
    simp only [mReq]
    have h1 : 0 < 2 * B * (k + 1) + 1 := by omega
    have h2 : 0 < 2 * mReq k B := by omega
    exact Nat.mul_pos h1 h2

/-- `mReq k B` is monotone in the census bound `B`. -/
theorem mReq_mono_B (k : Nat) {B₁ B₂ : Nat} (h : B₁ ≤ B₂) : mReq k B₁ ≤ mReq k B₂ := by
  induction k with
  | zero => exact Nat.le_refl 1
  | succ k ih =>
    simp only [mReq]
    have h1 : 2 * B₁ * (k + 1) + 1 ≤ 2 * B₂ * (k + 1) + 1 := by
      have hm : 2 * B₁ ≤ 2 * B₂ := by omega
      have := Nat.mul_le_mul_right (k + 1) hm
      omega
    exact Nat.mul_le_mul h1 (by omega)

/-- Explicit polynomial upper bound `mReqPoly k` dominating `mReq k B` as a polynomial in `B`
for every fixed constant `k : Nat`. -/
def mReqPoly : Nat → PolyBound
  | 0 => PolyBound.const 1
  | k + 1 =>
      (PolyBound.const (4 * (k + 1) + 2)).mul (PolyBound.lin.mul (mReqPoly k))

/-- `mReq k B ≤ (mReqPoly k).eval B` for all `k` and `B`. -/
theorem mReq_le_mReqPoly (k B : Nat) : mReq k B ≤ (mReqPoly k).eval B := by
  induction k with
  | zero => simp [mReq, mReqPoly]
  | succ k ih =>
    simp only [mReq, mReqPoly, PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_lin]
    have h1 : 2 * (2 * B * (k + 1) + 1) ≤ (4 * (k + 1) + 2) * (B + 1) := by
      nlinarith
    have h2 : (2 * B * (k + 1) + 1) * (2 * mReq k B) =
        2 * (2 * B * (k + 1) + 1) * mReq k B := by ring
    rw [h2, ← mul_assoc]
    exact Nat.mul_le_mul h1 ih

/-- `WordProg` computing `unary (mReq k (bP.eval w).length)` for static `k : Nat`. -/
def mReqProg : Nat → WordProg → WordProg
  | 0, _ => .const [true]
  | k + 1, bP =>
      let prev := mReqProg k bP
      let twoPrev := .app prev prev
      let twoB := .app bP bP
      let factor := .app (.mulLen twoB (.const (unary (k + 1)))) (.const [true])
      .mulLen factor twoPrev

/-- Exact evaluation of `mReqProg`. -/
@[simp] theorem mReqProg_eval (k : Nat) (bP : WordProg) (w : Word) :
    (mReqProg k bP).eval w = unary (mReq k (bP.eval w).length) := by
  induction k with
  | zero => simp [mReqProg, WordProg.eval, mReq, unary]
  | succ k ih =>
    simp only [mReqProg, WordProg.eval, ih, mReq, List.length_append, unary_length,
      List.length_singleton]
    congr 1
    ring

/-- Pure-`ℕ` upper bound `mReq k B ≤ (4 * (B + 1) * (k + 1)) ^ k`, establishing Homer–Longpré's
`2^{O(log² n)}` quasipolynomial elimination threshold for `k = c * (Nat.log 2 n + 1)`. -/
theorem hl94_mReq_le_pow (k B : Nat) : mReq k B ≤ (4 * (B + 1) * (k + 1)) ^ k := by
  induction k with
  | zero => simp [mReq]
  | succ k ih =>
    simp only [mReq, pow_succ']
    have hbase : 4 * (B + 1) * (k + 1) ≤ 4 * (B + 1) * (k + 1 + 1) :=
      Nat.mul_le_mul_left _ (Nat.le_succ _)
    have hpow : (4 * (B + 1) * (k + 1)) ^ k ≤ (4 * (B + 1) * (k + 1 + 1)) ^ k :=
      Nat.pow_le_pow_left hbase k
    have hfac : 2 * (2 * B * (k + 1) + 1) ≤ 4 * (B + 1) * (k + 1 + 1) := by nlinarith
    have hmul : (2 * B * (k + 1) + 1) * (2 * mReq k B) =
        2 * (2 * B * (k + 1) + 1) * mReq k B := by ring
    rw [hmul]
    exact Nat.mul_le_mul hfac (le_trans ih hpow)

/-- Homer–Longpré quasipolynomial elimination-size theorem: for any polynomial sparsity bound
`B ≤ C * (n + 1) ^ d` and logarithmic query count `k = c * (Nat.log 2 n + 1)`, the elimination
sample threshold `mReq k B` is bounded by `2 ^ (A * (Nat.log 2 n + 1) ^ 2)` for an explicit
constant `A` depending only on `C, d, c`. -/
theorem hl94_logTT_quasipoly_bound (C d c : Nat) :
    ∃ A : Nat, ∀ n B : Nat,
      B ≤ C * (n + 1) ^ d →
      mReq (c * (Nat.log 2 n + 1)) B ≤ 2 ^ (A * (Nat.log 2 n + 1) ^ 2) := by
  let L := Nat.log 2 (4 * (C + 1) * (c + 1)) + d + 4
  refine ⟨L * c + 1, fun n B hB => ?_⟩
  set l := Nat.log 2 n + 1
  set k := c * l
  have hl_pos : 1 ≤ l := by omega
  have h1 := hl94_mReq_le_pow k B
  have h2pow : n + 1 ≤ 2 ^ l := by
    cases n with
    | zero => simp [l]
    | succ m => exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) (m + 1)
  have hB1 : B + 1 ≤ (C + 1) * (2 ^ l) ^ d := by
    have hpow_le : (n + 1) ^ d ≤ (2 ^ l) ^ d := Nat.pow_le_pow_left h2pow d
    have hpos : 1 ≤ (2 ^ l) ^ d := Nat.one_le_pow _ _ (Nat.two_pow_pos l)
    nlinarith
  have hk1 : k + 1 ≤ (c + 1) * 2 ^ l := by
    have hl_le : l ≤ 2 ^ l := Nat.le_of_lt Nat.lt_two_pow_self
    have hpow_pos : 1 ≤ 2 ^ l := Nat.one_le_pow l 2 (by decide)
    have hmul : c * l ≤ c * 2 ^ l := Nat.mul_le_mul_left c hl_le
    have hdist : (c + 1) * 2 ^ l = c * 2 ^ l + 2 ^ l := by ring
    omega
  have hconst : 4 * (C + 1) * (c + 1) ≤ 2 ^ (Nat.log 2 (4 * (C + 1) * (c + 1)) + 1) :=
    Nat.le_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _)
  have hbase_le : 4 * (B + 1) * (k + 1) ≤ 2 ^ (L * l) := by
    have hprod : 4 * (B + 1) * (k + 1) ≤ 4 * ((C + 1) * (2 ^ l) ^ d) * ((c + 1) * 2 ^ l) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 4 hB1) hk1
    have hrearr : 4 * ((C + 1) * (2 ^ l) ^ d) * ((c + 1) * 2 ^ l) =
        (4 * (C + 1) * (c + 1)) * 2 ^ ((d + 1) * l) := by
      rw [← pow_mul, add_mul, one_mul, pow_add]; ring
    have hexp : Nat.log 2 (4 * (C + 1) * (c + 1)) + 1 + (d + 1) * l ≤ L * l := by
      have : L = Nat.log 2 (4 * (C + 1) * (c + 1)) + d + 4 := rfl
      nlinarith
    calc
      4 * (B + 1) * (k + 1)
          ≤ (4 * (C + 1) * (c + 1)) * 2 ^ ((d + 1) * l) := by rw [← hrearr]; exact hprod
      _ ≤ 2 ^ (Nat.log 2 (4 * (C + 1) * (c + 1)) + 1) * 2 ^ ((d + 1) * l) :=
          Nat.mul_le_mul_right _ hconst
      _ = 2 ^ (Nat.log 2 (4 * (C + 1) * (c + 1)) + 1 + (d + 1) * l) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ (L * l) := Nat.pow_le_pow_right (by decide) hexp
  have hpow_fin : (4 * (B + 1) * (k + 1)) ^ k ≤ 2 ^ ((L * c + 1) * l ^ 2) := by
    have h1' : (4 * (B + 1) * (k + 1)) ^ k ≤ (2 ^ (L * l)) ^ k :=
      Nat.pow_le_pow_left hbase_le k
    rw [← pow_mul] at h1'
    have hexp2 : L * l * k ≤ (L * c + 1) * l ^ 2 := by
      have : L * l * (c * l) = L * c * l ^ 2 := by ring
      rw [show k = c * l from rfl, this]
      nlinarith
    exact le_trans h1' (Nat.pow_le_pow_right (by decide) hexp2)
  exact le_trans h1 hpow_fin

/-- Greedy maximal pairwise-disjoint query-set extractor on an encoded list of items
`item = pairWord (encodeWordList Q) tt`. Scans in order, keeping every item whose query list is
disjoint from all previously chosen queries; returns `pairWord chosenW usedQW`. -/
def greedyDisjointStep (items : List Word) (rem : Nat) (acc : Word) : Word :=
  let idx := items.length - 1 - rem
  let it := items.getD idx []
  let qList := decodeWordList (fstWord it)
  let chosen := decodeWordList (fstWord acc)
  let usedQ := decodeWordList (sndWord acc)
  if qList.all (fun q => !(decide (q ∈ usedQ))) then
    pairWord (encodeWordList (it :: chosen)) (encodeWordList (qList ++ usedQ))
  else acc

/-- Functional execution of greedy maximal pairwise-disjoint extraction over `items`. -/
def greedyDisjointRun (items : List Word) : Nat → Word → Word
  | 0, acc => acc
  | r + 1, acc => greedyDisjointRun items r (greedyDisjointStep items r acc)

/-- `WordProg` implementing `greedyDisjointRun` with non-truncating polynomial clamp. -/
def greedyDisjointProg : WordProg :=
  -- Input: `w = itemsW = encodeWordList items`.
  let lenW : WordProg := .unaryLen .id
  -- Clamp length: `8 * |w| * |w| + 16 * |w| + 32`.
  let w2 : WordProg := .mulLen lenW lenW
  let clampP : WordProg :=
    .app (.app (.mulLen (.const (unary 8)) w2) (.mulLen (.const (unary 16)) lenW))
      (.const (unary 32))
  let initP : WordProg := .const (pairWord (encodeWordList []) (encodeWordList []))
  let stepP : WordProg :=
    let itemsW : WordProg := .fst
    let remU : WordProg := .comp .fst .snd
    let accW : WordProg := .comp .snd .snd
    let idxU : WordProg := .subLen (.subLen (.lenList itemsW) (.const [true])) remU
    let itW : WordProg := .nthList idxU itemsW
    let qListW : WordProg := .comp .fst itW
    let chosenW : WordProg := .comp .fst accW
    let usedQW : WordProg := .comp .snd accW
    .ite (disjointListProg qListW usedQW)
      (.pair (.consList itW chosenW) (.appendList qListW usedQW))
      accW
  .iter (.lenList .id) clampP initP stepP

/-- Structural invariant maintained by `greedyDisjointRun`:
`chosen` consists of members of `items` with pairwise-disjoint query lists, `usedQ` is the
concatenation of their query lists, every already-scanned item with a non-empty query list
intersects `usedQ`, and both encodings fit inside `(encodeWordList (items.take scanned)).length`. -/
def GreedyInv (items : List Word) (scanned : Nat) (acc : Word) : Prop :=
  ∃ chosen usedQ : List Word,
    acc = pairWord (encodeWordList chosen) (encodeWordList usedQ) ∧
    (∀ it ∈ chosen, it ∈ items) ∧
    (∀ q, q ∈ usedQ ↔ ∃ it ∈ chosen, q ∈ decodeWordList (fstWord it)) ∧
    usedQ.length = (chosen.map fun it => (decodeWordList (fstWord it)).length).sum ∧
    (∀ i j, (hi : i < chosen.length) → (hj : j < chosen.length) → i ≠ j →
      ∀ q, q ∈ decodeWordList (fstWord (chosen[i]'hi)) →
        q ∉ decodeWordList (fstWord (chosen[j]'hj))) ∧
    (∀ idx < scanned, idx < items.length →
      decodeWordList (fstWord (items.getD idx [])) ≠ [] →
      ∃ q ∈ decodeWordList (fstWord (items.getD idx [])), q ∈ usedQ) ∧
    (encodeWordList chosen).length ≤ (encodeWordList (items.take scanned)).length ∧
    (encodeWordList usedQ).length ≤ (encodeWordList (items.take scanned)).length

private theorem sum_map_le_mul_of_forall {α : Type} (f : α → Nat) (xs : List α) (M : Nat)
    (h : ∀ x ∈ xs, f x ≤ M) : (xs.map f).sum ≤ xs.length * M := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    have h1 := h a (List.mem_cons_self ..)
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

private theorem encodeWordList_take_succ_length (items : List Word) (idx : Nat)
    (hidx : idx < items.length) :
    (encodeWordList (items.take (idx + 1))).length =
      (encodeWordList (items.take idx)).length + 2 * (items.getD idx []).length + 2 := by
  have hsplit : items.take (idx + 1) = items.take idx ++ [items[idx]'hidx] :=
    List.take_succ_eq_append_getElem hidx
  have hget : items.getD idx [] = items[idx]'hidx := by
    simp [List.getD_eq_getElem?_getD, hidx]
  rw [hsplit, hget]
  have happ := encodeWordList_append_length (items.take idx) [items[idx]'hidx]
  simp only [encodeWordList_cons_length, encodeWordList_nil_length] at happ
  omega

private theorem greedyDisjointStep_preserves (items : List Word) (rem : Nat) (acc : Word)
    (hrem : rem < items.length)
    (hinv : GreedyInv items (items.length - 1 - rem) acc) :
    GreedyInv items (items.length - rem) (greedyDisjointStep items rem acc) := by
  obtain ⟨chosen, usedQ, hacc, hsub, hused_iff, hused_len, hdisj, hcov, hch_len, huq_len⟩ := hinv
  set idx := items.length - 1 - rem
  have hidx_lt : idx < items.length := by omega
  have hnext_scan : items.length - rem = idx + 1 := by omega
  rw [hnext_scan]
  have htake_succ := encodeWordList_take_succ_length items idx hidx_lt
  set it := items.getD idx []
  have hit_mem : it ∈ items := by
    simp only [it, List.getD_eq_getElem?_getD, hidx_lt, getElem?_pos, Option.getD_some]
    exact List.getElem_mem hidx_lt
  set qL := decodeWordList (fstWord it)
  have hstep_def : greedyDisjointStep items rem acc =
      if qL.all (fun q => !(decide (q ∈ usedQ))) then
        pairWord (encodeWordList (it :: chosen)) (encodeWordList (qL ++ usedQ))
      else acc := by
    simp only [greedyDisjointStep, hacc, fstWord_pairWord, sndWord_pairWord,
      decodeWordList_encodeWordList, idx, it, qL]
  rw [hstep_def]
  by_cases hcond : qL.all (fun q => !(decide (q ∈ usedQ))) = true
  · simp only [hcond, ↓reduceIte]
    have hq_disj : ∀ q ∈ qL, q ∉ usedQ := by
      intro q hq
      have hall := List.all_eq_true.mp hcond q hq
      simpa using hall
    refine ⟨it :: chosen, qL ++ usedQ, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hit_mem
      · exact hsub x hx'
    · intro q
      simp only [List.mem_append, List.mem_cons, exists_eq_or_imp, hused_iff, qL]
    · simp [qL, hused_len]
    · intro i j hi hj hne q hqi hqj
      cases i with
      | zero =>
        cases j with
        | zero => exact hne rfl
        | succ j' =>
          have hj' : j' < chosen.length := by simpa using hj
          have hmem_u : q ∈ usedQ := (hused_iff q).mpr ⟨chosen[j']'hj', List.getElem_mem hj', hqj⟩
          exact hq_disj q hqi hmem_u
      | succ i' =>
        cases j with
        | zero =>
          have hi' : i' < chosen.length := by simpa using hi
          have hmem_u : q ∈ usedQ := (hused_iff q).mpr ⟨chosen[i']'hi', List.getElem_mem hi', hqi⟩
          exact hq_disj q hqj hmem_u
        | succ j' =>
          exact hdisj i' j' (by simpa using hi) (by simpa using hj) (by omega) q hqi hqj
    · intro k hk hkl hne_q
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | heq
      · obtain ⟨q, hq1, hq2⟩ := hcov k hlt hkl hne_q
        exact ⟨q, hq1, List.mem_append_right _ hq2⟩
      · subst heq
        cases hqL : qL with
        | nil => exact False.elim (hne_q hqL)
        | cons q0 qs0 =>
          refine ⟨q0, ?_, List.mem_append_left _ (List.mem_cons_self ..)⟩
          change q0 ∈ qL
          rw [hqL]
          exact List.mem_cons_self ..
    · simp only [encodeWordList_cons_length]
      omega
    · have happ := encodeWordList_append_length qL usedQ
      have hqdec : (encodeWordList qL).length ≤ 2 * (fstWord it).length + 1 :=
        encodeWordList_decodeWordList_length_le (fstWord it)
      have hfst : (fstWord it).length ≤ it.length := fstWord_length_le it
      omega
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    have hhit : ∃ q ∈ qL, q ∈ usedQ := by
      by_contra hnone
      push Not at hnone
      have hall : qL.all (fun q => !(decide (q ∈ usedQ))) = true := by
        rw [List.all_eq_true]
        intro q hq
        simp [hnone q hq]
      exact hcond hall
    refine ⟨chosen, usedQ, hacc, hsub, hused_iff, hused_len, hdisj, ?_, by omega, by omega⟩
    intro k hk hkl hne_q
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | heq
    · exact hcov k hlt hkl hne_q
    · subst heq; exact hhit

/-- Exact specification of `greedyDisjointProg`: on `encodeWordList items`, returns
`pairWord (encodeWordList chosen) (encodeWordList usedQ)` satisfying `GreedyInv items items.length`. -/
theorem greedyDisjointProg_spec (items : List Word) :
    GreedyInv items items.length (greedyDisjointProg.eval (encodeWordList items)) := by
  set w := encodeWordList items
  set clamp := 8 * (w.length * w.length) + 16 * w.length + 32
  have hinv_len : ∀ s acc, GreedyInv items s acc → acc.length ≤ clamp := by
    intro s acc ⟨chosen, usedQ, hacc, _, _, _, _, _, hch, huq⟩
    have htake : (encodeWordList (items.take s)).length ≤ w.length :=
      encodeWordList_take_length_le items s
    rw [hacc, pairWord_length]
    omega
  have hstep_eq : ∀ (r : Nat) (acc : Word),
      (WordProg.ite
        (disjointListProg
          (.comp .fst (.nthList (.subLen (.subLen (.lenList .fst) (.const [true])) (.comp .fst .snd)) .fst))
          (.comp .snd (.comp .snd .snd)))
        (.pair
          (.consList (.nthList (.subLen (.subLen (.lenList .fst) (.const [true])) (.comp .fst .snd)) .fst)
            (.comp .fst (.comp .snd .snd)))
          (.appendList
            (.comp .fst (.nthList (.subLen (.subLen (.lenList .fst) (.const [true])) (.comp .fst .snd)) .fst))
            (.comp .snd (.comp .snd .snd))))
        (.comp .snd .snd)).eval (pairWord w (pairWord (unary r) acc)) =
        greedyDisjointStep items r acc := by
    intro r acc
    simp only [WordProg.eval, fstWord_pairWord, sndWord_pairWord, unary_length, w,
      decodeWordList_encodeWordList, greedyDisjointStep]
    have hdisj := disjointListProg_accepts
      (.comp .fst (.nthList (.subLen (.subLen (.lenList .fst) (.const [true])) (.comp .fst .snd)) .fst))
      (.comp .snd (.comp .snd .snd))
      (pairWord w (pairWord (unary r) acc))
    simp only [WordProg.accepts, WordProg.eval, fstWord_pairWord, sndWord_pairWord, unary_length, w,
      decodeWordList_encodeWordList] at hdisj
    rw [hdisj]
    simp only [List.length_cons, List.length_nil]
  have hloop : ∀ (rem : Nat) (acc : Word), rem ≤ items.length →
      GreedyInv items (items.length - rem) acc →
      GreedyInv items items.length
        (iterEval
          (WordProg.ite
            (disjointListProg
              (.comp .fst (.nthList (.subLen (.subLen (.lenList .fst) (.const [true])) (.comp .fst .snd)) .fst))
              (.comp .snd (.comp .snd .snd)))
            (.pair
              (.consList (.nthList (.subLen (.subLen (.lenList .fst) (.const [true])) (.comp .fst .snd)) .fst)
                (.comp .fst (.comp .snd .snd)))
              (.appendList
                (.comp .fst (.nthList (.subLen (.subLen (.lenList .fst) (.const [true])) (.comp .fst .snd)) .fst))
                (.comp .snd (.comp .snd .snd))))
            (.comp .snd .snd)).eval
          w clamp rem acc) := by
    intro rem
    induction rem with
    | zero =>
      intro acc _ hinv
      simp only [Nat.sub_zero] at hinv
      simp only [iterEval, List.take_of_length_le (hinv_len _ _ hinv)]
      exact hinv
    | succ r ih =>
      intro acc hle hinv
      simp only [iterEval, hstep_eq]
      have hinv' : GreedyInv items (items.length - r) (greedyDisjointStep items r acc) :=
        greedyDisjointStep_preserves items r acc (by omega) (by
          have : items.length - 1 - r = items.length - (r + 1) := by omega
          rwa [this])
      rw [List.take_of_length_le (hinv_len _ _ hinv')]
      exact ih _ (by omega) hinv'
  have hinit : GreedyInv items 0 (pairWord (encodeWordList []) (encodeWordList [])) :=
    ⟨[], [], rfl, by simp, by simp, by simp, fun _ _ hi => by simp at hi, fun _ h => by omega,
      by simp, by simp⟩
  have hclamp_eval :
      ((WordProg.app
        (.app (.mulLen (.const (unary 8)) (.mulLen (.unaryLen .id) (.unaryLen .id)))
          (.mulLen (.const (unary 16)) (.unaryLen .id)))
        (.const (unary 32))).eval w).length = clamp := by
    simp only [WordProg.eval, List.length_append, unary_length, clamp]
  change GreedyInv items items.length (greedyDisjointProg.eval w)
  unfold greedyDisjointProg
  dsimp only
  change GreedyInv items items.length (iterEval _ w _ _ _)
  rw [hclamp_eval]
  have hlen_w : ((WordProg.lenList .id).eval w).length = items.length := by
    simp [WordProg.eval, w]
  rw [hlen_w]
  exact hloop items.length _ (Nat.le_refl _) (by simpa [WordProg.eval] using hinit)

/-- Sparse pigeonhole lemma on pairwise-disjoint query sets: if `chosen` has at least `B + 1`
items whose query lists are pairwise disjoint and all queries have length `≤ M`, and `S` has
at most `B` members of length `≤ M`, then at least one item in `chosen` has NO query in `S`. -/
theorem sparse_misses_one_disjoint {S : Lang} {M B : Nat}
    (hB : ∀ xs : List Word, xs.Nodup → (∀ q ∈ xs, q.length ≤ M ∧ S q = true) → xs.length ≤ B)
    {chosen : List Word}
    (hcard : B + 1 ≤ chosen.length)
    (hlen : ∀ it ∈ chosen, ∀ q ∈ decodeWordList (fstWord it), q.length ≤ M)
    (hdisj : ∀ i j, (hi : i < chosen.length) → (hj : j < chosen.length) → i ≠ j →
      ∀ q, q ∈ decodeWordList (fstWord (chosen[i]'hi)) →
        q ∉ decodeWordList (fstWord (chosen[j]'hj))) :
    ∃ it ∈ chosen, ∀ q ∈ decodeWordList (fstWord it), S q = false := by
  by_contra hnone
  push Not at hnone
  have hpick : ∀ i : Fin chosen.length,
      ∃ q ∈ decodeWordList (fstWord (chosen[i.val]'i.isLt)), S q = true := by
    intro i
    obtain ⟨q, hq, hne⟩ := hnone (chosen[i.val]'i.isLt) (List.getElem_mem i.isLt)
    exact ⟨q, hq, Bool.eq_true_of_not_eq_false hne⟩
  choose f hf_mem hf_sat using hpick
  let witnesses : List Word := (List.finRange chosen.length).map f
  have hnd : witnesses.Nodup := by
    apply List.Nodup.map _ (List.nodup_finRange chosen.length)
    intro i j hij
    by_contra hne
    have hval_ne : i.val ≠ j.val := fun h => hne (Fin.ext h)
    exact hdisj i.val j.val i.isLt j.isLt hval_ne (f i) (hf_mem i) (hij ▸ hf_mem j)
  have hprops : ∀ q ∈ witnesses, q.length ≤ M ∧ S q = true := by
    intro q hq
    simp only [witnesses, List.mem_map] at hq
    obtain ⟨i, _, rfl⟩ := hq
    exact ⟨hlen (chosen[i.val]'i.isLt) (List.getElem_mem i.isLt) (f i) (hf_mem i), hf_sat i⟩
  have hle := hB witnesses hnd hprops
  simp only [witnesses, List.length_map, List.length_finRange] at hle
  omega

/-- Heavy-query pigeonhole lemma: if every item in `items` has a query in `usedQ`, and
`items.length ≥ (usedQ.length + 1) * D` with `1 ≤ D`, then some `q ∈ usedQ` appears in at least
`D` items of `items`. -/
theorem pigeonhole_heavy_query {items usedQ : List Word} {D : Nat}
    (hD : 1 ≤ D)
    (hlen : (usedQ.length + 1) * D ≤ items.length)
    (hcov : ∀ it ∈ items, ∃ q ∈ usedQ, q ∈ decodeWordList (fstWord it)) :
    ∃ q ∈ usedQ, D ≤ (items.filter fun it => decide (q ∈ decodeWordList (fstWord it))).length := by
  by_contra hnone
  push Not at hnone
  have hsum_le :
      (usedQ.map fun q =>
        (items.filter fun it => decide (q ∈ decodeWordList (fstWord it))).length).sum ≤
        usedQ.length * D :=
    sum_map_le_mul_of_forall _ usedQ D (fun q hq => Nat.le_of_lt (hnone q hq))
  have hsum_ge :
      items.length ≤
        (usedQ.map fun q =>
          (items.filter fun it => decide (q ∈ decodeWordList (fstWord it))).length).sum := by
    suffices ∀ (xs : List Word), (∀ it ∈ xs, ∃ q ∈ usedQ, q ∈ decodeWordList (fstWord it)) →
        xs.length ≤ (usedQ.map fun q =>
          (xs.filter fun it => decide (q ∈ decodeWordList (fstWord it))).length).sum from
      this items hcov
    intro xs hxs
    induction xs with
    | nil => simp
    | cons a as ih =>
      have ha := hxs a (List.mem_cons_self ..)
      have has := ih (fun it hit => hxs it (List.mem_cons_of_mem a hit))
      obtain ⟨q0, hq0_mem, hq0_in⟩ := ha
      have hinc :
          (usedQ.map fun q =>
            (as.filter fun it => decide (q ∈ decodeWordList (fstWord it))).length).sum + 1 ≤
          (usedQ.map fun q =>
            ((a :: as).filter fun it => decide (q ∈ decodeWordList (fstWord it))).length).sum := by
        suffices ∀ (qs : List Word), q0 ∈ qs →
            (qs.map fun q => (as.filter fun it => decide (q ∈ decodeWordList (fstWord it))).length).sum + 1 ≤
            (qs.map fun q => ((a :: as).filter fun it => decide (q ∈ decodeWordList (fstWord it))).length).sum from
          this usedQ hq0_mem
        intro qs hqmem
        induction qs with
        | nil => cases hqmem
        | cons u us ihu =>
          simp only [List.map_cons, List.sum_cons]
          have hstep_le : ∀ v : Word,
              (as.filter fun it => decide (v ∈ decodeWordList (fstWord it))).length ≤
              ((a :: as).filter fun it => decide (v ∈ decodeWordList (fstWord it))).length := by
            intro v; simp only [List.filter_cons]; split <;> simp
          have hrest_le :
              (us.map fun q => (as.filter fun it => decide (q ∈ decodeWordList (fstWord it))).length).sum ≤
              (us.map fun q => ((a :: as).filter fun it => decide (q ∈ decodeWordList (fstWord it))).length).sum := by
            clear ihu hqmem
            induction us with
            | nil => simp
            | cons v vs ihv =>
              simp only [List.map_cons, List.sum_cons]
              have hv := hstep_le v
              omega
          rcases List.mem_cons.mp hqmem with rfl | hmem_us
          · have hhead : ((a :: as).filter fun it => decide (q0 ∈ decodeWordList (fstWord it))).length =
                (as.filter fun it => decide (q0 ∈ decodeWordList (fstWord it))).length + 1 := by
              simp [hq0_in]
            omega
          · have hrec := ihu hmem_us
            have hu := hstep_le u
            omega
      simp only [List.length_cons]
      omega
  have : usedQ.length * D + D ≤ usedQ.length * D := by
    have : (usedQ.length + 1) * D = usedQ.length * D + D := by ring
    omega
  omega

/-- Valid `k`-tt frontier entry list for an unknown cut position `cut` in `entries`:
each entry `e_t = pairWord tag_t (pairWord (encodeWordList Q_t) tt_t)` (`t ≥ 1`) has
`Q_t.length ≤ k`, `tt_t.length = 2 ^ k`, all queries of length `≤ M`, and
`evalTT k tt_t (Q_t.map S) = decide (t ≤ cut)`! (Notice `e_0`'s oracle payload is never read.) -/
def ValidBTTEntries (k M : Nat) (S : Lang) (cut : Nat) (entries : List Word) : Prop :=
  (∀ i j, (hi : i < entries.length) → (hj : j < entries.length) → i ≠ j →
    fstWord (entries[i]'hi) ≠ fstWord (entries[j]'hj)) ∧
  (∀ t, (ht : t < entries.length) → 1 ≤ t →
    let payload := sndWord (entries[t]'ht)
    let Q := decodeWordList (fstWord payload)
    let tt := sndWord payload
    Q.length ≤ k ∧ tt.length = 2 ^ k ∧ (∀ q ∈ Q, q.length ≤ M) ∧
      evalTT k tt (Q.map S) = decide (t ≤ cut))

/-- Helper: specializing one `(k + 1)`-tt entry `e = pairWord tag (pairWord Q_W tt)` by setting
query `qStar` to Boolean `b` (removes the first occurrence of `qStar` in `Q` and restricts `tt`). -/
def specializeBTTEntryProg (k : Nat) (b : Bool) : WordProg :=
  -- Input: `pairWord qStar entry`.
  let qStarP : WordProg := .fst
  let entryP : WordProg := .snd
  let tagP : WordProg := .comp .fst entryP
  let payP : WordProg := .comp .snd entryP
  let qListP : WordProg := .comp .fst payP
  let ttP : WordProg := .comp .snd payP
  let idxP : WordProg := indexOfBoundedAux qStarP qListP 0 (k + 1)
  .pair tagP (.pair (.eraseIdxList idxP qListP) (restrictAtDynAux k b idxP ttP k))

/-- Mapping an oracle membership predicate `S` commutes with erasing a single query at index `i`. -/
theorem hl94_map_eraseIdx (S : Lang) :
    ∀ (Q : List Word) (i : Nat), (Q.eraseIdx i).map S = (Q.map S).eraseIdx i
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | q :: qs, i + 1 => by simp [List.eraseIdx_cons_succ, hl94_map_eraseIdx S qs i]

/-- Exact soundness of `specializeBTTEntryProg k b` on an entry containing `qStar` when `S qStar = b`. -/
theorem specializeBTTEntryProg_sound (k M : Nat) (S : Lang) (b : Bool) (qStar e : Word)
    (hSq : S qStar = b)
    (hQ_len : (decodeWordList (fstWord (sndWord e))).length ≤ k + 1)
    (htt_len : (sndWord (sndWord e)).length = 2 ^ (k + 1))
    (hM : ∀ q ∈ decodeWordList (fstWord (sndWord e)), q.length ≤ M)
    (hmem : qStar ∈ decodeWordList (fstWord (sndWord e))) :
    let e' := (specializeBTTEntryProg k b).eval (pairWord qStar e)
    fstWord e' = fstWord e ∧
    (decodeWordList (fstWord (sndWord e'))).length ≤ k ∧
    (sndWord (sndWord e')).length = 2 ^ k ∧
    (∀ q ∈ decodeWordList (fstWord (sndWord e')), q.length ≤ M) ∧
    evalTT k (sndWord (sndWord e')) ((decodeWordList (fstWord (sndWord e'))).map S) =
      evalTT (k + 1) (sndWord (sndWord e)) ((decodeWordList (fstWord (sndWord e))).map S) := by
  set Q := decodeWordList (fstWord (sndWord e))
  set tt := sndWord (sndWord e)
  obtain ⟨t, ht, hqt⟩ := List.getElem_of_mem hmem
  have hex : ∃ t', 0 ≤ t' ∧ t' < 0 + (k + 1) ∧ Q[t']? = some qStar :=
    ⟨t, Nat.zero_le _, by omega, by rw [List.getElem?_eq_getElem ht, hqt]⟩
  have hidx_spec := indexOfBoundedAux_spec .fst (.comp .fst (.comp .snd .snd)) (pairWord qStar e)
    (k + 1) 0 (by simpa [WordProg.eval, Q] using hex)
  set idx := ((indexOfBoundedAux .fst (.comp .fst (.comp .snd .snd)) 0 (k + 1)).eval
    (pairWord qStar e)).length
  have hidx_lt_Q : idx < Q.length := by simpa [WordProg.eval, Q] using hidx_spec.1
  have hidx_get : Q[idx]? = some qStar := by simpa [WordProg.eval, Q] using hidx_spec.2
  have hidx_le_k : idx ≤ k := by omega
  have hrest := restrictAtDynAux_eval k b
    (indexOfBoundedAux .fst (.comp .fst (.comp .snd .snd)) 0 (k + 1))
    (.comp .snd (.comp .snd .snd)) (pairWord qStar e) k hidx_le_k
  simp only [WordProg.eval, sndWord_pairWord] at hrest
  have he' : (specializeBTTEntryProg k b).eval (pairWord qStar e) =
      pairWord (fstWord e) (pairWord (encodeWordList (Q.eraseIdx idx)) (restrictAt k idx b tt)) := by
    simp only [specializeBTTEntryProg, WordProg.eval, sndWord_pairWord, hrest]
    rfl
  dsimp only
  rw [he']
  refine ⟨by simp [fstWord_pairWord], ?_, ?_, ?_, ?_⟩
  · simp only [fstWord_pairWord, sndWord_pairWord, decodeWordList_encodeWordList]
    rw [List.length_eraseIdx_of_lt hidx_lt_Q]; omega
  · simp only [sndWord_pairWord]
    exact restrictAt_length k idx b tt htt_len
  · simp only [fstWord_pairWord, sndWord_pairWord, decodeWordList_encodeWordList]
    intro q hq; exact hM q (List.mem_of_mem_eraseIdx hq)
  · simp only [fstWord_pairWord, sndWord_pairWord, decodeWordList_encodeWordList]
    rw [hl94_map_eraseIdx]
    have hmap_get : (Q.map S)[idx]? = some b := by
      rw [List.getElem?_map, hidx_get, Option.map_some, hSq]
    exact evalTT_restrictAt k idx b tt (Q.map S) htt_len (by omega)
      (by simpa using hidx_lt_Q) hmap_get

/-- Helper `WordProg`: given `pairWord tag entriesW`, finds the index of the first entry whose
`fstWord` equals `tag` (by scanning `entriesW` via `iter`, returning `unary j`). -/
def findTagIdxProg : WordProg :=
  -- Input: `pairWord tag entriesW`.
  let initP : WordProg := .const []
  let clampP : WordProg := .lenList .snd
  let stepP : WordProg :=
    -- `orig = pairWord tag entriesW`, `rem = fst (snd z)`, `acc = snd (snd z)`.
    let tagP : WordProg := .comp .fst .fst
    let entsP : WordProg := .comp .snd .fst
    let remP : WordProg := .comp .fst .snd
    let accP : WordProg := .comp .snd .snd
    .ite (.eqW (.comp .fst (.nthList remP entsP)) tagP) remP accP
  .iter (.lenList .snd) clampP initP stepP

/-- Exact correctness of `findTagIdxProg`: if `tag = fstWord entries[idx]` and tags in `entries`
are pairwise distinct, `findTagIdxProg` returns `unary idx`. -/
theorem findTagIdxProg_spec (entries : List Word) (idx : Nat) (hidx : idx < entries.length)
    (huniq : ∀ i j, (hi : i < entries.length) → (hj : j < entries.length) → i ≠ j →
      fstWord (entries[i]'hi) ≠ fstWord (entries[j]'hj)) :
    (findTagIdxProg.eval (pairWord (fstWord (entries[idx]'hidx)) (encodeWordList entries))).length =
      idx := by
  set tag := fstWord (entries[idx]'hidx)
  set orig := pairWord tag (encodeWordList entries)
  let stepFn : Word → Word := fun z =>
    let r := (fstWord (sndWord z)).length
    if fstWord (entries.getD r []) = tag then unary r else sndWord (sndWord z)
  have hstep_eq : ∀ r acc,
      (WordProg.ite (.eqW (.comp .fst (.nthList (.comp .fst .snd) (.comp .snd .fst)))
        (.comp .fst .fst)) (.comp .fst .snd) (.comp .snd .snd)).eval
          (pairWord orig (pairWord (unary r) acc)) =
        stepFn (pairWord orig (pairWord (unary r) acc)) := by
    intro r acc
    simp only [WordProg.eval, stepFn, orig, fstWord_pairWord, sndWord_pairWord,
      decodeWordList_encodeWordList, unary_length, wordToBool_singleton, decide_eq_true_eq]
  have hloop : ∀ (rem : Nat) (acc : Word),
      rem ≤ entries.length →
      acc.length ≤ entries.length →
      (rem ≤ idx → acc = unary idx) →
      iterEval stepFn orig entries.length rem acc = unary idx := by
    intro rem
    induction rem with
    | zero =>
      intro acc _ _ hacc
      simp only [iterEval, hacc (Nat.zero_le idx),
        List.take_of_length_le (show (unary idx).length ≤ entries.length by simp; omega)]
    | succ r ih =>
      intro acc hle hacc_len hacc
      simp only [iterEval]
      by_cases hr : r = idx
      · subst hr
        have hhit : fstWord (entries.getD r []) = tag := by
          simp [List.getD_eq_getElem?_getD, hidx, tag]
        have hstep : stepFn (pairWord orig (pairWord (unary r) acc)) = unary r := by
          dsimp only [stepFn]
          simp only [fstWord_pairWord, sndWord_pairWord, unary_length, hhit, ↓reduceIte]
        rw [hstep, List.take_of_length_le (show (unary r).length ≤ entries.length by simp; omega)]
        exact ih (unary r) (by omega) (by simp; omega) (fun _ => rfl)
      · have hne : fstWord (entries.getD r []) ≠ tag := by
          have hrlt : r < entries.length := by omega
          have hget : entries.getD r [] = entries[r]'hrlt := by
            simp [List.getD_eq_getElem?_getD, hrlt]
          rw [hget]
          exact huniq r idx hrlt hidx hr
        have hstep : stepFn (pairWord orig (pairWord (unary r) acc)) = acc := by
          dsimp only [stepFn]
          simp only [fstWord_pairWord, sndWord_pairWord, unary_length, hne, ↓reduceIte]
        rw [hstep, List.take_of_length_le hacc_len]
        exact ih acc (by omega) hacc_len (fun hle' => hacc (by omega))
  change ((findTagIdxProg.eval orig).length) = idx
  have hiter_eq : ∀ rem acc,
      iterEval
        (WordProg.ite (.eqW (.comp .fst (.nthList (.comp .fst .snd) (.comp .snd .fst)))
          (.comp .fst .fst)) (.comp .fst .snd) (.comp .snd .snd)).eval
        orig entries.length rem acc =
      iterEval stepFn orig entries.length rem acc := by
    intro rem
    induction rem with
    | zero => intro _; rfl
    | succ r ih =>
      intro acc
      simp only [iterEval, hstep_eq r acc]
      exact ih _
  have heval_find : findTagIdxProg.eval orig =
      iterEval
        (WordProg.ite (.eqW (.comp .fst (.nthList (.comp .fst .snd) (.comp .snd .fst)))
          (.comp .fst .fst)) (.comp .fst .snd) (.comp .snd .snd)).eval
        orig entries.length entries.length [] := by
    unfold findTagIdxProg
    rw [WordProg.eval]
    simp only [WordProg.eval, orig, sndWord_pairWord, decodeWordList_encodeWordList, unary_length]
  rw [heval_find, hiter_eq, hloop entries.length [] (Nat.le_refl _) (Nat.zero_le _) (fun h => by omega)]
  simp


/-- `WordProg` extracting all tail entries of `entries` whose query list is empty. -/
def bttEmptyTailProg : WordProg :=
  .comp (.filterList (.eqW (.lenList (.comp .fst (.comp .snd .snd))) (.const [])))
    (.pair (.const []) (.dropList (.const [true]) .id))

/-- Exact evaluation of `bttEmptyTailProg`. -/
@[simp] theorem bttEmptyTailProg_eval (entries : List Word) :
    bttEmptyTailProg.eval (encodeWordList entries) =
      encodeWordList ((entries.drop 1).filter fun e =>
        decide ((decodeWordList (fstWord (sndWord e))).length = 0)) := by
  simp only [bttEmptyTailProg, WordProg.eval, fstWord_pairWord, sndWord_pairWord,
    decodeWordList_encodeWordList, List.length_singleton, wordToBool_singleton]
  congr 1
  apply List.filter_congr
  intro e _
  cases h : (decodeWordList (fstWord (sndWord e))).length <;> simp [unary]

/-- `WordProg` running `greedyDisjointProg` on the payload list `(entries.drop 1).map sndWord`. -/
def bttGreedyProg : WordProg :=
  .comp greedyDisjointProg
    (.comp (.mapList (.comp .snd .snd)) (.pair (.const []) (.dropList (.const [true]) .id)))

/-- Exact evaluation of `bttGreedyProg`. -/
@[simp] theorem bttGreedyProg_eval (entries : List Word) :
    bttGreedyProg.eval (encodeWordList entries) =
      greedyDisjointProg.eval (encodeWordList ((entries.drop 1).map sndWord)) := by
  simp [bttGreedyProg, WordProg.eval]

/-- `WordProg` filtering a payload list to entries whose all-false truth-table bit is `true`. -/
def bttChosenTrueProg : WordProg :=
  .comp (.filterList (.comp .snd .snd)) (.pair (.const []) .id)

/-- Exact evaluation of `bttChosenTrueProg`. -/
@[simp] theorem bttChosenTrueProg_eval (chosen : List Word) :
    bttChosenTrueProg.eval (encodeWordList chosen) =
      encodeWordList (chosen.filter fun it => wordToBool (sndWord it)) := by
  simp [bttChosenTrueProg, WordProg.eval]

/-- `WordProg` filtering `entries.drop 1` to entries whose query list contains `qStar`.
Input: `pairWord qStar (encodeWordList entries)`. -/
def bttHitTailProg : WordProg :=
  .comp (.filterList (.memList .fst (.comp .fst (.comp .snd .snd))))
    (.pair .fst (.dropList (.const [true]) .snd))

/-- Exact evaluation of `bttHitTailProg`. -/
@[simp] theorem bttHitTailProg_eval (qStar : Word) (entries : List Word) :
    bttHitTailProg.eval (pairWord qStar (encodeWordList entries)) =
      encodeWordList ((entries.drop 1).filter fun e =>
        decide (qStar ∈ decodeWordList (fstWord (sndWord e)))) := by
  simp [bttHitTailProg, WordProg.eval]

/-- `WordProg` selecting the first heavy query `q ∈ usedQ` appearing in at least `2 * mReq k B`
tail entries of `entries`. Input: `pairWord (pairWord (unary B) (encodeWordList entries)) (encodeWordList usedQ)`. -/
def bttHeavyQueryProg (k : Nat) : WordProg :=
  let twoD : WordProg := .app (mReqProg k (.comp .fst .fst)) (mReqProg k (.comp .fst .fst))
  let pred : WordProg :=
    (WordProg.lenLt
      (.lenList (.comp bttHitTailProg (.pair .snd (.comp .fst .fst))))
      (.comp .snd .fst)).notB
  .headList (.comp (.filterList pred) (.pair (.pair (.comp .snd .fst) twoD) .snd))

/-- Exact evaluation of `bttHeavyQueryProg`. -/
@[simp] theorem bttHeavyQueryProg_eval (k B : Nat) (entries usedQ : List Word) :
    (bttHeavyQueryProg k).eval
      (pairWord (pairWord (unary B) (encodeWordList entries)) (encodeWordList usedQ)) =
      (usedQ.filter fun q =>
        !(decide (((entries.drop 1).filter fun e =>
          decide (q ∈ decodeWordList (fstWord (sndWord e)))).length < 2 * mReq k B))).headD [] := by
  simp only [bttHeavyQueryProg, WordProg.eval, fstWord_pairWord, sndWord_pairWord,
    decodeWordList_encodeWordList, mReqProg_eval]
  congr 1
  apply List.filter_congr
  intro q _
  have hnot := WordProg.accepts_notB
    (WordProg.lenLt
      (.lenList (.comp bttHitTailProg (.pair .snd (.comp .fst .fst))))
      (.comp .snd .fst))
    (pairWord (pairWord (encodeWordList entries) (unary (mReq k B) ++ unary (mReq k B))) q)
  simp only [WordProg.accepts, WordProg.eval, fstWord_pairWord, sndWord_pairWord,
    bttHitTailProg_eval, decodeWordList_encodeWordList, List.length_append, unary_length,
    wordToBool_singleton] at hnot
  have h2m : mReq k B + mReq k B = 2 * mReq k B := by omega
  simpa [unary_length, h2m] using hnot

/-- `WordProg` selecting the first entry of `subOrig` whose tag `fstWord e` appears in neither
`survT` nor `survF`. Input: `pairWord (pairWord survTW survFW) subOrigW`. -/
def bttDropEntryProg : WordProg :=
  let survTagsT : WordProg := .comp (.mapList (.comp .fst .snd)) (.pair (.const []) (.comp .fst .fst))
  let survTagsF : WordProg := .comp (.mapList (.comp .fst .snd)) (.pair (.const []) (.comp .snd .fst))
  let survTags : WordProg := .appendList survTagsT survTagsF
  .headList (.comp (.filterList (WordProg.memList (.comp .fst .snd) .fst).notB)
    (.pair survTags .snd))

/-- Exact evaluation of `bttDropEntryProg`. -/
@[simp] theorem bttDropEntryProg_eval (survT survF subOrig : List Word) :
    bttDropEntryProg.eval
      (pairWord (pairWord (encodeWordList survT) (encodeWordList survF)) (encodeWordList subOrig)) =
      (subOrig.filter fun e =>
        !(decide (fstWord e ∈ survT.map fstWord ++ survF.map fstWord))).headD [] := by
  simp only [bttDropEntryProg, WordProg.eval, fstWord_pairWord, sndWord_pairWord,
    decodeWordList_encodeWordList]
  congr 1
  apply List.filter_congr
  intro e _
  have hnot := WordProg.accepts_notB (WordProg.memList (.comp .fst .snd) .fst)
    (pairWord (encodeWordList (survT.map fstWord ++ survF.map fstWord)) e)
  simpa [WordProg.accepts, WordProg.eval] using hnot

/-- `WordProg` executing one recursive specialization-and-pruning branch of `bttElimProg (k + 1)`:
specializes `hitTail` by setting `qStar := bVal`, prepends `e0`, and iterates `elimK` until at
most `mReq k B` entries survive.
Input: `pairWord (pairWord (unary B) qStar) (pairWord e0 (encodeWordList hitTail))`. -/
def bttBranchPruneProg (k : Nat) (elimK : WordProg) (bVal : Bool) : WordProg :=
  let bP : WordProg := .comp .fst .fst
  let qStarP : WordProg := .comp .snd .fst
  let e0P : WordProg := .comp .fst .snd
  let hitTailP : WordProg := .comp .snd .snd
  let specTail : WordProg := .comp (.mapList (specializeBTTEntryProg k bVal)) (.pair qStarP hitTailP)
  let subInit : WordProg := .consList e0P specTail
  let pruneStep : WordProg :=
    .ite (.lenLt (mReqProg k (.comp .fst .fst)) (.lenList (.comp .snd .snd)))
      (.eraseIdxList (.comp elimK (.pair (.comp .fst .fst) (.comp .snd .snd))) (.comp .snd .snd))
      (.comp .snd .snd)
  .comp (.iter (.lenList .snd) (.unaryLen .snd) .snd pruneStep) (.pair bP subInit)

/-- Order-preserving index embedding witnessed by any `List.Sublist` relation. -/
theorem hl94_sublist_order_embed {α : Type} :
    ∀ {xs ys : List α}, xs.Sublist ys →
      ∃ g : Fin xs.length → Fin ys.length,
        (∀ i j, i.val < j.val → (g i).val < (g j).val) ∧
        (∀ i, ys[(g i).val]'(g i).isLt = xs[i.val]'i.isLt)
  | _, _, .slnil =>
      ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | _, _, .cons _ hsub => by
      obtain ⟨g, hmono, hget⟩ := hl94_sublist_order_embed hsub
      refine ⟨fun i => ⟨(g i).val + 1, Nat.succ_lt_succ (g i).isLt⟩, ?_, ?_⟩
      · intro i j hij; exact Nat.succ_lt_succ (hmono i j hij)
      · intro i; exact hget i
  | _, _, .cons_cons _ hsub => by
      obtain ⟨g, hmono, hget⟩ := hl94_sublist_order_embed hsub
      let g' : Fin (_ + 1) → Fin (_ + 1) := fun ⟨i, hi⟩ =>
        match i, hi with
        | 0, _ => ⟨0, Nat.zero_lt_succ _⟩
        | i' + 1, hi' => ⟨(g ⟨i', Nat.lt_of_succ_lt_succ hi'⟩).val + 1,
            Nat.succ_lt_succ (g ⟨i', Nat.lt_of_succ_lt_succ hi'⟩).isLt⟩
      refine ⟨g', ?_, ?_⟩
      · rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
        cases i with
        | zero =>
          cases j with
          | zero => simp at hij
          | succ j' => simp [g']
        | succ i' =>
          cases j with
          | zero => simp at hij
          | succ j' =>
            simp only [g']
            exact Nat.succ_lt_succ (hmono ⟨i', Nat.lt_of_succ_lt_succ hi⟩
              ⟨j', Nat.lt_of_succ_lt_succ hj⟩ (Nat.lt_of_succ_lt_succ hij))
      · rintro ⟨i, hi⟩
        cases i with
        | zero => simp [g']
        | succ i' =>
          simp only [g', List.getElem_cons_succ]
          exact hget ⟨i', Nat.lt_of_succ_lt_succ hi⟩

/-- Strict monotonicity transfers a threshold cut `f i + 1 ≤ cut` to a prefix cut `i + 1 ≤ c`. -/
theorem hl94_monotone_cut_exists (n cut : Nat) (f : Nat → Nat)
    (hmono : ∀ i j, i < j → j < n → f i < f j) :
    ∃ c ≤ n, ∀ i < n, (i + 1 ≤ c ↔ f i + 1 ≤ cut) := by
  induction n with
  | zero => exact ⟨0, Nat.le_refl 0, fun _ hi => by omega⟩
  | succ m ih =>
    obtain ⟨c, hcle, hc⟩ := ih (fun i j hij hjm => hmono i j hij (by omega))
    by_cases hlast : f m + 1 ≤ cut
    · refine ⟨m + 1, Nat.le_refl _, fun i hi => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
      · have hfm := hmono i m hlt (Nat.lt_succ_self m)
        constructor <;> intro _ <;> omega
      · constructor <;> intro _ <;> omega
    · refine ⟨c, by omega, fun i hi => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
      · exact hc i hlt
      · constructor <;> intro h <;> [omega; exact False.elim (hlast h)]

/-- Pigeonhole principle on duplicate-free lists: if `xs` has no duplicates and `ys.length < xs.length`,
then some element of `xs` does not appear in `ys`. -/
theorem hl94_exists_not_mem_of_nodup_lt {α : Type} [DecidableEq α] :
    ∀ (xs ys : List α), xs.Nodup → ys.length < xs.length → ∃ x ∈ xs, x ∉ ys
  | [], _, _, hlen => by simp at hlen
  | a :: as, ys, hnd, hlen => by
      rw [List.nodup_cons] at hnd
      by_cases ha : a ∈ ys
      · have herase_len : (ys.erase a).length = ys.length - 1 := List.length_erase_of_mem ha
        have hpos : 0 < ys.length := List.length_pos_of_mem ha
        have hlt : (ys.erase a).length < as.length := by simp only [List.length_cons] at hlen; omega
        obtain ⟨x, hx_mem, hx_not⟩ := hl94_exists_not_mem_of_nodup_lt as (ys.erase a) hnd.2 hlt
        refine ⟨x, List.mem_cons_of_mem a hx_mem, fun hx_ys => hx_not ?_⟩
        have hne : x ≠ a := fun h => hnd.1 (h ▸ hx_mem)
        exact (List.mem_erase_of_ne hne).mpr hx_ys
      · exact ⟨a, List.mem_cons_self .., ha⟩

/-- Unconditional bounds safety of `findTagIdxProg`: on any non-empty `entries` list and any `tag`,
the returned unary index has length strictly less than `entries.length`. -/
theorem findTagIdxProg_lt (tag : Word) (entries : List Word) (hne : 0 < entries.length) :
    (findTagIdxProg.eval (pairWord tag (encodeWordList entries))).length < entries.length := by
  set orig := pairWord tag (encodeWordList entries)
  let stepFn : Word → Word := fun z =>
    let r := (fstWord (sndWord z)).length
    if fstWord (entries.getD r []) = tag then unary r else sndWord (sndWord z)
  have hstep_eq : ∀ r acc,
      (WordProg.ite (.eqW (.comp .fst (.nthList (.comp .fst .snd) (.comp .snd .fst)))
        (.comp .fst .fst)) (.comp .fst .snd) (.comp .snd .snd)).eval
          (pairWord orig (pairWord (unary r) acc)) =
        stepFn (pairWord orig (pairWord (unary r) acc)) := by
    intro r acc
    simp only [WordProg.eval, stepFn, orig, fstWord_pairWord, sndWord_pairWord,
      decodeWordList_encodeWordList, unary_length, wordToBool_singleton, decide_eq_true_eq]
  have hiter_eq : ∀ rem acc,
      iterEval
        (WordProg.ite (.eqW (.comp .fst (.nthList (.comp .fst .snd) (.comp .snd .fst)))
          (.comp .fst .fst)) (.comp .fst .snd) (.comp .snd .snd)).eval
        orig entries.length rem acc =
      iterEval stepFn orig entries.length rem acc := by
    intro rem
    induction rem with
    | zero => intro _; rfl
    | succ r ih => intro acc; simp only [iterEval, hstep_eq r acc]; exact ih _
  have hloop : ∀ (rem : Nat) (acc : Word),
      rem ≤ entries.length → acc.length < entries.length →
      (iterEval stepFn orig entries.length rem acc).length < entries.length := by
    intro rem
    induction rem with
    | zero =>
      intro acc _ hacc
      simp only [iterEval, List.take_of_length_le (Nat.le_of_lt hacc)]
      exact hacc
    | succ r ih =>
      intro acc hle hacc
      simp only [iterEval]
      have hnext : (stepFn (pairWord orig (pairWord (unary r) acc))).length < entries.length := by
        dsimp only [stepFn]
        simp only [fstWord_pairWord, sndWord_pairWord, unary_length]
        split
        · simp; omega
        · exact hacc
      rw [List.take_of_length_le (Nat.le_of_lt hnext)]
      exact ih _ (by omega) hnext
  have heval_find : findTagIdxProg.eval orig =
      iterEval
        (WordProg.ite (.eqW (.comp .fst (.nthList (.comp .fst .snd) (.comp .snd .fst)))
          (.comp .fst .fst)) (.comp .fst .snd) (.comp .snd .snd)).eval
        orig entries.length entries.length [] := by
    unfold findTagIdxProg
    rw [WordProg.eval]
    simp only [WordProg.eval, orig, sndWord_pairWord, decodeWordList_encodeWordList, unary_length]
  change (findTagIdxProg.eval orig).length < entries.length
  rw [heval_find, hiter_eq]
  exact hloop entries.length [] (Nat.le_refl _) (by simpa using hne)

/-- Erasing any index `j ≠ cut` preserves `ValidBTTEntries k M S` with shifted cut
`if j < cut then cut - 1 else cut`, and preserves the entry at `cut` whenever `cut < entries.length`. -/
theorem validBTTEntries_eraseIdx {k M : Nat} {S : Lang} {cut j : Nat} {entries : List Word}
    (hvalid : ValidBTTEntries k M S cut entries)
    (hj : j < entries.length) (hne : j ≠ cut) :
    let cut' := if j < cut then cut - 1 else cut
    ValidBTTEntries k M S cut' (entries.eraseIdx j) ∧
      (∀ (hcut : cut < entries.length),
        ∃ (hcut' : cut' < (entries.eraseIdx j).length),
          (entries.eraseIdx j)[cut']'hcut' = entries[cut]'hcut) := by
  dsimp only
  set cut' := if j < cut then cut - 1 else cut
  have hlen' : (entries.eraseIdx j).length = entries.length - 1 := List.length_eraseIdx_of_lt hj
  have hget_map : ∀ t (ht : t < (entries.eraseIdx j).length),
      ∃ idx, ∃ (hidx : idx < entries.length),
        idx = (if t < j then t else t + 1) ∧
        (entries.eraseIdx j)[t]'ht = entries[idx]'hidx := by
    intro t ht
    by_cases htj : t < j
    · refine ⟨t, by omega, by simp [htj], List.getElem_eraseIdx_of_lt ht htj⟩
    · refine ⟨t + 1, by omega, by simp [htj], List.getElem_eraseIdx_of_ge ht (by omega)⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro a b ha hb hab
    obtain ⟨ia, hia, hia_eq, hga⟩ := hget_map a ha
    obtain ⟨ib, hib, hib_eq, hgb⟩ := hget_map b hb
    rw [hga, hgb]
    apply hvalid.1 ia ib hia hib
    intro heq
    subst hia_eq; subst hib_eq
    split_ifs at heq <;> omega
  · intro t ht ht1
    obtain ⟨idx, hidx, hidx_eq, hgt⟩ := hget_map t ht
    have hidx1 : 1 ≤ idx := by subst hidx_eq; split_ifs <;> omega
    have hs := hvalid.2 idx hidx hidx1
    dsimp only at hs ⊢
    rw [hgt]
    refine ⟨hs.1, hs.2.1, hs.2.2.1, ?_⟩
    rw [hs.2.2.2]
    congr 1
    apply propext
    subst hidx_eq
    by_cases hjc : j < cut
    · simp only [cut', hjc, ↓reduceIte]
      split_ifs <;> omega
    · simp only [cut', hjc, ↓reduceIte]
      split_ifs <;> omega
  · intro hcut
    by_cases hjc : j < cut
    · have hcut' : cut' < (entries.eraseIdx j).length := by simp only [cut', hjc, ↓reduceIte]; omega
      refine ⟨hcut', ?_⟩
      have hge : j ≤ cut' := by simp only [cut', hjc, ↓reduceIte]; omega
      have := List.getElem_eraseIdx_of_ge hcut' hge
      simpa [cut', hjc, show cut - 1 + 1 = cut by omega] using this
    · have hcut' : cut' < (entries.eraseIdx j).length := by simp only [cut', hjc, ↓reduceIte]; omega
      refine ⟨hcut', ?_⟩
      have hlt : cut' < j := by simp only [cut', hjc, ↓reduceIte]; omega
      have := List.getElem_eraseIdx_of_lt hcut' hlt
      simpa [cut', hjc] using this

/-- Unconditional size-reduction theorem for `bttBranchPruneProg`: whenever `elimK` returns a valid
index `< cur.length` on lists of length `≥ mReq k B + 1`, `bttBranchPruneProg k elimK bVal`
terminates with an encoded list `surv` of length `≤ mReq k B`. -/
theorem bttBranchPruneProg_len (k B : Nat) (elimK : WordProg) (bVal : Bool)
    (qStar e0 : Word) (hitTail : List Word)
    (helim_lt : ∀ cur : List Word, mReq k B + 1 ≤ cur.length →
      (elimK.eval (pairWord (unary B) (encodeWordList cur))).length < cur.length) :
    ∃ surv : List Word,
      (bttBranchPruneProg k elimK bVal).eval
        (pairWord (pairWord (unary B) qStar) (pairWord e0 (encodeWordList hitTail))) =
        encodeWordList surv ∧
      surv.length ≤ mReq k B := by
  set subInit : List Word :=
    e0 :: hitTail.map (fun e => (specializeBTTEntryProg k bVal).eval (pairWord qStar e))
  let pruneStepP : WordProg :=
    .ite (.lenLt (mReqProg k (.comp .fst .fst)) (.lenList (.comp .snd .snd)))
      (.eraseIdxList (.comp elimK (.pair (.comp .fst .fst) (.comp .snd .snd))) (.comp .snd .snd))
      (.comp .snd .snd)
  have hloop : ∀ (rem : Nat) (cur : List Word),
      (encodeWordList cur).length ≤ (encodeWordList subInit).length →
      cur.length ≤ mReq k B + rem →
      ∃ surv : List Word,
        iterEval pruneStepP.eval
          (pairWord (unary B) (encodeWordList subInit))
          (encodeWordList subInit).length rem (encodeWordList cur) =
          encodeWordList surv ∧
        surv.length ≤ mReq k B := by
    intro rem
    induction rem with
    | zero =>
      intro cur hclen hle
      refine ⟨cur, ?_, by omega⟩
      simp [iterEval, List.take_of_length_le hclen]
    | succ r ih =>
      intro cur hclen hle
      simp only [iterEval]
      have hstep_eval : pruneStepP.eval
          (pairWord (pairWord (unary B) (encodeWordList subInit))
            (pairWord (unary r) (encodeWordList cur))) =
          if mReq k B < cur.length then
            encodeWordList (cur.eraseIdx
              (elimK.eval (pairWord (unary B) (encodeWordList cur))).length)
          else encodeWordList cur := by
        simp only [pruneStepP, WordProg.eval, fstWord_pairWord, sndWord_pairWord,
          decodeWordList_encodeWordList, mReqProg_eval, unary_length,
          wordToBool_singleton, decide_eq_true_eq]
      rw [hstep_eval]
      by_cases hgt : mReq k B < cur.length
      · simp only [hgt, ↓reduceIte]
        set j := (elimK.eval (pairWord (unary B) (encodeWordList cur))).length
        have hjlt : j < cur.length := helim_lt cur (by omega)
        have hclen' : (encodeWordList (cur.eraseIdx j)).length ≤ (encodeWordList subInit).length :=
          le_trans (encodeWordList_eraseIdx_length_le cur j) hclen
        rw [List.take_of_length_le hclen']
        exact ih (cur.eraseIdx j) hclen' (by rw [List.length_eraseIdx_of_lt hjlt]; omega)
      · simp only [hgt, ↓reduceIte, List.take_of_length_le hclen]
        exact ih cur hclen (by omega)
  have heval_bp :
      (bttBranchPruneProg k elimK bVal).eval
        (pairWord (pairWord (unary B) qStar) (pairWord e0 (encodeWordList hitTail))) =
      iterEval pruneStepP.eval
        (pairWord (unary B) (encodeWordList subInit))
        (encodeWordList subInit).length subInit.length (encodeWordList subInit) := by
    unfold bttBranchPruneProg
    dsimp only
    rw [WordProg.eval, WordProg.eval]
    simp only [WordProg.eval, fstWord_pairWord, sndWord_pairWord,
      decodeWordList_encodeWordList, unary_length, subInit, pruneStepP]
  rw [heval_bp]
  exact hloop subInit.length subInit (Nat.le_refl _) (by omega)

/-- Cut-preservation soundness theorem for `bttBranchPruneProg`: whenever `elimK` is sound for
`ValidBTTEntries k M S` and `subInit` satisfies `ValidBTTEntries k M S subCut subInit` with
`subCut < subInit.length`, the true cut entry `subInit[subCut]` survives in the output list! -/
theorem bttBranchPruneProg_sound (k M B : Nat) (S : Lang) (elimK : WordProg) (bVal : Bool)
    (qStar e0 : Word) (hitTail : List Word) (subCut : Nat)
    (helim_sound : ∀ (c : Nat) (cur : List Word),
      ValidBTTEntries k M S c cur → mReq k B + 1 ≤ cur.length →
      let j := (elimK.eval (pairWord (unary B) (encodeWordList cur))).length
      j < cur.length ∧ j ≠ c)
    (hvalid : ValidBTTEntries k M S subCut
      (e0 :: hitTail.map (fun e => (specializeBTTEntryProg k bVal).eval (pairWord qStar e))))
    (hcut_lt : subCut <
      (e0 :: hitTail.map (fun e => (specializeBTTEntryProg k bVal).eval (pairWord qStar e))).length) :
    let subInit := e0 :: hitTail.map (fun e => (specializeBTTEntryProg k bVal).eval (pairWord qStar e))
    ∃ surv : List Word,
      (bttBranchPruneProg k elimK bVal).eval
        (pairWord (pairWord (unary B) qStar) (pairWord e0 (encodeWordList hitTail))) =
        encodeWordList surv ∧
      subInit[subCut]'hcut_lt ∈ surv := by
  dsimp only
  set subInit : List Word :=
    e0 :: hitTail.map (fun e => (specializeBTTEntryProg k bVal).eval (pairWord qStar e))
  let pruneStepP : WordProg :=
    .ite (.lenLt (mReqProg k (.comp .fst .fst)) (.lenList (.comp .snd .snd)))
      (.eraseIdxList (.comp elimK (.pair (.comp .fst .fst) (.comp .snd .snd))) (.comp .snd .snd))
      (.comp .snd .snd)
  have hloop : ∀ (rem : Nat) (c : Nat) (cur : List Word),
      (encodeWordList cur).length ≤ (encodeWordList subInit).length →
      ValidBTTEntries k M S c cur →
      (hc : c < cur.length) →
      ∃ surv : List Word,
        iterEval pruneStepP.eval
          (pairWord (unary B) (encodeWordList subInit))
          (encodeWordList subInit).length rem (encodeWordList cur) =
          encodeWordList surv ∧
        cur[c]'hc ∈ surv := by
    intro rem
    induction rem with
    | zero =>
      intro c cur hclen _ hc
      refine ⟨cur, ?_, List.getElem_mem hc⟩
      simp [iterEval, List.take_of_length_le hclen]
    | succ r ih =>
      intro c cur hclen hval hc
      simp only [iterEval]
      have hstep_eval : pruneStepP.eval
          (pairWord (pairWord (unary B) (encodeWordList subInit))
            (pairWord (unary r) (encodeWordList cur))) =
          if mReq k B < cur.length then
            encodeWordList (cur.eraseIdx
              (elimK.eval (pairWord (unary B) (encodeWordList cur))).length)
          else encodeWordList cur := by
        simp only [pruneStepP, WordProg.eval, fstWord_pairWord, sndWord_pairWord,
          decodeWordList_encodeWordList, mReqProg_eval, unary_length,
          wordToBool_singleton, decide_eq_true_eq]
      rw [hstep_eval]
      by_cases hgt : mReq k B < cur.length
      · simp only [hgt, ↓reduceIte]
        have hsnd := helim_sound c cur hval (by omega)
        set j := (elimK.eval (pairWord (unary B) (encodeWordList cur))).length
        have hclen' : (encodeWordList (cur.eraseIdx j)).length ≤ (encodeWordList subInit).length :=
          le_trans (encodeWordList_eraseIdx_length_le cur j) hclen
        rw [List.take_of_length_le hclen']
        obtain ⟨hval', hkeep⟩ := validBTTEntries_eraseIdx hval hsnd.1 hsnd.2
        obtain ⟨hc', hget'⟩ := hkeep hc
        obtain ⟨surv, hsurv_eq, hmem_surv⟩ := ih _ (cur.eraseIdx j) hclen' hval' hc'
        rw [hget'] at hmem_surv
        exact ⟨surv, hsurv_eq, hmem_surv⟩
      · simp only [hgt, ↓reduceIte, List.take_of_length_le hclen]
        exact ih c cur hclen hval hc
  have heval_bp :
      (bttBranchPruneProg k elimK bVal).eval
        (pairWord (pairWord (unary B) qStar) (pairWord e0 (encodeWordList hitTail))) =
      iterEval pruneStepP.eval
        (pairWord (unary B) (encodeWordList subInit))
        (encodeWordList subInit).length subInit.length (encodeWordList subInit) := by
    unfold bttBranchPruneProg
    dsimp only
    rw [WordProg.eval, WordProg.eval]
    simp only [WordProg.eval, fstWord_pairWord, sndWord_pairWord,
      decodeWordList_encodeWordList, unary_length, subInit, pruneStepP]
  rw [heval_bp]
  exact hloop subInit.length subCut subInit (Nat.le_refl _) hvalid hcut_lt

/-- `WordProg` executing the heavy-query branching action of `bttElimProg (k + 1)`:
given `pairWord (pairWord (unary B) (encodeWordList entries)) (encodeWordList usedQ)`,
selects the first heavy query `qStar`, runs both `bttBranchPruneProg` branches (`true`/`false`),
extracts a tag dropped by both branches via `bttDropEntryProg`, and returns its index in `entries`. -/
def bttHeavyActionProg (k : Nat) (elimK : WordProg) : WordProg :=
  let bP : WordProg := .comp .fst .fst
  let entsP : WordProg := .comp .snd .fst
  let qStarP : WordProg := .comp (bttHeavyQueryProg k) .id
  let hitTailP : WordProg := .comp bttHitTailProg (.pair qStarP entsP)
  let branchIn : WordProg := .pair (.pair bP qStarP) (.pair (.headList entsP) hitTailP)
  let survTP : WordProg := .comp (bttBranchPruneProg k elimK true) branchIn
  let survFP : WordProg := .comp (bttBranchPruneProg k elimK false) branchIn
  let dropE : WordProg :=
    .comp bttDropEntryProg (.pair (.pair survTP survFP) (.consList (.headList entsP) hitTailP))
  .comp findTagIdxProg (.pair (.comp .fst dropE) entsP)

/-- Exact evaluation of `bttHeavyActionProg`. -/
theorem bttHeavyActionProg_eval (k B : Nat) (elimK : WordProg)
    (entries usedQ survT survF : List Word) (e0 : Word)
    (he0 : entries.headD [] = e0)
    (hT : (bttBranchPruneProg k elimK true).eval
      (pairWord (pairWord (unary B)
        ((usedQ.filter fun q => !(decide (((entries.drop 1).filter fun e =>
          decide (q ∈ decodeWordList (fstWord (sndWord e)))).length < 2 * mReq k B))).headD []))
        (pairWord e0 (encodeWordList ((entries.drop 1).filter fun e =>
          decide (((usedQ.filter fun q => !(decide (((entries.drop 1).filter fun e' =>
            decide (q ∈ decodeWordList (fstWord (sndWord e')))).length < 2 * mReq k B))).headD []) ∈
            decodeWordList (fstWord (sndWord e))))))) = encodeWordList survT)
    (hF : (bttBranchPruneProg k elimK false).eval
      (pairWord (pairWord (unary B)
        ((usedQ.filter fun q => !(decide (((entries.drop 1).filter fun e =>
          decide (q ∈ decodeWordList (fstWord (sndWord e)))).length < 2 * mReq k B))).headD []))
        (pairWord e0 (encodeWordList ((entries.drop 1).filter fun e =>
          decide (((usedQ.filter fun q => !(decide (((entries.drop 1).filter fun e' =>
            decide (q ∈ decodeWordList (fstWord (sndWord e')))).length < 2 * mReq k B))).headD []) ∈
            decodeWordList (fstWord (sndWord e))))))) = encodeWordList survF) :
    let qStar := (usedQ.filter fun q => !(decide (((entries.drop 1).filter fun e =>
      decide (q ∈ decodeWordList (fstWord (sndWord e)))).length < 2 * mReq k B))).headD []
    let hitTail := (entries.drop 1).filter fun e =>
      decide (qStar ∈ decodeWordList (fstWord (sndWord e)))
    let dropE := ((e0 :: hitTail).filter fun e =>
      !(decide (fstWord e ∈ survT.map fstWord ++ survF.map fstWord))).headD []
    (bttHeavyActionProg k elimK).eval
      (pairWord (pairWord (unary B) (encodeWordList entries)) (encodeWordList usedQ)) =
      findTagIdxProg.eval (pairWord (fstWord dropE) (encodeWordList entries)) := by
  dsimp only
  simp only [bttHeavyActionProg, WordProg.eval, fstWord_pairWord, sndWord_pairWord,
    bttHeavyQueryProg_eval, bttHitTailProg_eval, decodeWordList_encodeWordList, he0,
    hT, hF, bttDropEntryProg_eval]

/-- Unconditional bounds safety of `bttHeavyActionProg`: on any non-empty `entries`, returns an index
strictly less than `entries.length`. -/
theorem bttHeavyActionProg_lt (k : Nat) (elimK : WordProg) (bW usedQW : Word) (entries : List Word)
    (hpos : 0 < entries.length) :
    ((bttHeavyActionProg k elimK).eval
      (pairWord (pairWord bW (encodeWordList entries)) usedQW)).length < entries.length := by
  simp only [bttHeavyActionProg, WordProg.eval, fstWord_pairWord, sndWord_pairWord]
  exact findTagIdxProg_lt _ entries hpos

/-- Recursive Homer–Longpré `k`-induction elimination program `bttElimProg k : WordProg`.
Input: `pairWord (unary B) (encodeWordList entries)` where `entries.length ≥ mReq k B + 1`.
Output: `unary j` with `j < entries.length` identifying an entry strictly distinct from the
true cut index `cut`. -/
def bttElimProg : Nat → WordProg
  | 0 =>
      let e1P : WordProg := .nthList (.const [true]) .snd
      .ite (.comp .snd (.comp .snd e1P)) (.const []) (.const [true])
  | k + 1 =>
      let bP : WordProg := .fst
      let entsP : WordProg := .snd
      let emptyTail : WordProg := .comp bttEmptyTailProg entsP
      let firstEmpty : WordProg := .headList emptyTail
      let emptyAction : WordProg :=
        .ite (.comp .snd (.comp .snd firstEmpty))
          (.const [])
          (.comp findTagIdxProg (.pair (.comp .fst firstEmpty) entsP))
      let greedyRes : WordProg := .comp bttGreedyProg entsP
      let chosenP : WordProg := .comp .fst greedyRes
      let usedQP : WordProg := .comp .snd greedyRes
      let disjointAction : WordProg :=
        .ite (.lenLt bP (.lenList (.comp bttChosenTrueProg chosenP)))
          (.const [])
          (.subLen (.lenList entsP) (.const [true]))
      let heavyAction : WordProg :=
        .comp (bttHeavyActionProg k (bttElimProg k)) (.pair (.pair bP entsP) usedQP)
      .ite (.lenLt (.const []) (.lenList emptyTail))
        emptyAction
        (.ite (.lenLt (.app bP bP) (.lenList chosenP)) disjointAction heavyAction)

/-- Unconditional bounds safety of `bttElimProg k`: on any `entries` with `mReq k B + 1 ≤ entries.length`
(even without assuming `ValidBTTEntries`), the returned unary index is strictly less than `entries.length`. -/
theorem bttElimProg_lt (k B : Nat) (entries : List Word) (hlen : mReq k B + 1 ≤ entries.length) :
    ((bttElimProg k).eval (pairWord (unary B) (encodeWordList entries))).length < entries.length := by
  have hmpos : 1 ≤ mReq k B := mReq_pos k B
  have hpos : 0 < entries.length := by omega
  cases k with
  | zero =>
    simp only [mReq] at hlen
    unfold bttElimProg
    rw [WordProg.eval]
    split <;> simp [WordProg.eval] <;> omega
  | succ k' =>
    unfold bttElimProg
    dsimp only
    rw [WordProg.eval]
    split
    · rw [WordProg.eval]
      split
      · simp [WordProg.eval]; omega
      · simp only [WordProg.eval, sndWord_pairWord]
        exact findTagIdxProg_lt _ entries hpos
    · rw [WordProg.eval]
      split
      · rw [WordProg.eval]
        split
        · simp [WordProg.eval]; omega
        · simp only [WordProg.eval, sndWord_pairWord, decodeWordList_encodeWordList,
            List.length_singleton, unary_length]
          omega
      · simp only [WordProg.eval, fstWord_pairWord, sndWord_pairWord]
        exact bttHeavyActionProg_lt k' (bttElimProg k') _ _ entries hpos

/-- Exact soundness of the `k`-induction elimination program `bttElimProg k`:
whenever `S` has at most `B` members of length `≤ M`, `entries` satisfies `ValidBTTEntries k M S cut`,
and `entries.length ≥ mReq k B + 1`, the index `j = (bttElimProg k).eval (pairWord (unary B) (encodeWordList entries))`
satisfies `j < entries.length` and `j ≠ cut`. -/
theorem bttElimProg_sound :
    ∀ (k : Nat) (M B : Nat) (S : Lang) (cut : Nat) (entries : List Word),
      (∀ xs : List Word, xs.Nodup → (∀ q ∈ xs, q.length ≤ M ∧ S q = true) → xs.length ≤ B) →
      ValidBTTEntries k M S cut entries →
      mReq k B + 1 ≤ entries.length →
      let j := ((bttElimProg k).eval (pairWord (unary B) (encodeWordList entries))).length
      j < entries.length ∧ j ≠ cut := by
  intro k
  induction k with
  | zero =>
    intro M B S cut entries _ hvalid hlen
    simp only [mReq] at hlen
    have h1lt : 1 < entries.length := by omega
    have hspec1 := hvalid.2 1 h1lt (Nat.le_refl 1)
    dsimp only at hspec1
    obtain ⟨hQ0, _, _, heval1⟩ := hspec1
    have hQnil : decodeWordList (fstWord (sndWord (entries[1]'h1lt))) = [] :=
      List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hQ0)
    have hget1 : entries.getD 1 [] = entries[1]'h1lt := by
      simp [List.getD_eq_getElem?_getD, h1lt]
    have htt_eval : wordToBool (sndWord (sndWord (entries[1]'h1lt))) = decide (1 ≤ cut) := by
      have h0 := evalTT_all_false 0 (sndWord (sndWord (entries[1]'h1lt))) [] (fun _ h => by cases h)
      rw [hQnil, List.map_nil] at heval1
      rw [← h0, heval1]
    simp only [bttElimProg, WordProg.eval, sndWord_pairWord,
      decodeWordList_encodeWordList, List.length_singleton, hget1, htt_eval]
    by_cases hcut : 1 ≤ cut
    · simp only [hcut, decide_true, ↓reduceIte, List.length_nil]
      exact ⟨by omega, by omega⟩
    · simp only [hcut, decide_false, Bool.false_eq_true, ↓reduceIte, List.length_singleton]
      exact ⟨h1lt, by omega⟩
  | succ k ih =>
    intro M B S cut entries hB hvalid hlen
    have hmpos : 1 ≤ mReq (k + 1) B := mReq_pos (k + 1) B
    have h0lt : 0 < entries.length := by omega
    set e0 : Word := entries[0]'h0lt
    have he0_hd : entries.headD [] = e0 := by
      cases entries with
      | nil => simp at h0lt
      | cons a as => rfl
    set tail : List Word := entries.drop 1
    have htail_len : tail.length = entries.length - 1 := by simp [tail]
    have htail_ge : mReq (k + 1) B ≤ tail.length := by omega
    have htail_get : ∀ i (hi : i < tail.length), tail[i]'hi = entries[i + 1]'(by omega) := by
      intro i hi; simp [tail]
    have htail_mem_idx : ∀ e ∈ tail, ∃ t, ∃ (ht : t < entries.length), 1 ≤ t ∧ entries[t]'ht = e := by
      intro e he
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
      exact ⟨i + 1, by omega, by omega, (htail_get i hi).symm⟩
    set wIn := pairWord (unary B) (encodeWordList entries)
    set emptyTailL : List Word :=
      tail.filter fun e => decide ((decodeWordList (fstWord (sndWord e))).length = 0)
    dsimp only
    unfold bttElimProg
    dsimp only
    rw [WordProg.eval]
    have hcond1 : wordToBool ((WordProg.lenLt (.const [])
        (.lenList (.comp bttEmptyTailProg .snd))).eval wIn) = decide (0 < emptyTailL.length) := by
      simp [WordProg.eval, wIn, emptyTailL, tail]
    rw [hcond1]
    by_cases hempty : 0 < emptyTailL.length
    · -- Branch 1: some `e ∈ tail` has empty query list `Q = []`.
      simp only [hempty, decide_true, ↓reduceIte]
      have he1_mem : emptyTailL.headD [] ∈ emptyTailL := by
        cases h : emptyTailL with
        | nil => simp [h] at hempty
        | cons a as => simp
      have he1_tail : emptyTailL.headD [] ∈ tail := (List.mem_filter.mp he1_mem).1
      have he1_q0 : (decodeWordList (fstWord (sndWord (emptyTailL.headD [])))).length = 0 := by
        simpa using (List.mem_filter.mp he1_mem).2
      obtain ⟨t, ht, ht1, het⟩ := htail_mem_idx _ he1_tail
      have hspec_t := hvalid.2 t ht ht1
      dsimp only at hspec_t
      rw [het] at hspec_t
      obtain ⟨_, _, _, heval_t⟩ := hspec_t
      have hQnil : decodeWordList (fstWord (sndWord (emptyTailL.headD []))) = [] :=
        List.eq_nil_of_length_eq_zero he1_q0
      have htt_val : wordToBool (sndWord (sndWord (emptyTailL.headD []))) = decide (t ≤ cut) := by
        have h0 := evalTT_all_false (k + 1) (sndWord (sndWord (emptyTailL.headD []))) []
          (fun _ h => by cases h)
        rw [hQnil, List.map_nil] at heval_t
        rw [← h0, heval_t]
      rw [WordProg.eval]
      have hhd_empty : ((decodeWordList (bttEmptyTailProg.eval (encodeWordList entries))).headD []) =
          emptyTailL.headD [] := by
        simp only [bttEmptyTailProg_eval, decodeWordList_encodeWordList, emptyTailL, tail]
      simp only [WordProg.eval, wIn, sndWord_pairWord, hhd_empty, htt_val]
      by_cases hcut : t ≤ cut
      · simp only [hcut, decide_true, ↓reduceIte, List.length_nil]
        exact ⟨h0lt, by omega⟩
      · simp only [hcut, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hfind := findTagIdxProg_spec entries t ht hvalid.1
        rw [het] at hfind
        rw [hfind]
        exact ⟨ht, by omega⟩
    · -- Branch 2: no entry in `tail` has empty query list.
      simp only [hempty, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hno_empty : ∀ e ∈ tail, decodeWordList (fstWord (sndWord e)) ≠ [] := by
        intro e he hnil
        have hmem : e ∈ emptyTailL := List.mem_filter.mpr ⟨he, by simp [hnil]⟩
        have : 0 < emptyTailL.length := List.length_pos_of_mem hmem
        omega
      set tailPayL : List Word := tail.map sndWord
      have hgreedy := greedyDisjointProg_spec tailPayL
      obtain ⟨chosen, usedQ, hgr_eq, hch_sub, _, hused_len, hch_disj, hch_cov, _, _⟩ := hgreedy
      have hgr_raw : bttGreedyProg.eval (encodeWordList entries) =
          pairWord (encodeWordList chosen) (encodeWordList usedQ) := by
        rw [bttGreedyProg_eval]
        exact hgr_eq
      have hch_props : ∀ it ∈ chosen, (decodeWordList (fstWord it)).length ≤ k + 1 ∧
          (sndWord it).length = 2 ^ (k + 1) ∧
          (∀ q ∈ decodeWordList (fstWord it), q.length ≤ M) ∧
          (∃ t, ∃ (_ht : t < entries.length), 1 ≤ t ∧
            evalTT (k + 1) (sndWord it) ((decodeWordList (fstWord it)).map S) = decide (t ≤ cut)) := by
        intro it hit
        have hmem_tp : it ∈ tailPayL := hch_sub it hit
        rw [List.mem_map] at hmem_tp
        obtain ⟨e, he, rfl⟩ := hmem_tp
        obtain ⟨t, ht, ht1, rfl⟩ := htail_mem_idx e he
        have hs := hvalid.2 t ht ht1
        exact ⟨hs.1, hs.2.1, hs.2.2.1, t, ht, ht1, hs.2.2.2⟩
      rw [WordProg.eval]
      have hcond2 : wordToBool ((WordProg.lenLt (.app .fst .fst)
          (.lenList (.comp .fst (.comp bttGreedyProg .snd)))).eval wIn) =
          decide (2 * B < chosen.length) := by
        have h2B : B + B = 2 * B := by omega
        simp only [WordProg.eval, wIn, fstWord_pairWord, sndWord_pairWord, hgr_raw,
          decodeWordList_encodeWordList, List.length_append, unary_length,
          wordToBool_singleton, h2B]
      rw [hcond2]
      by_cases hmany : 2 * B < chosen.length
      · -- Case 2a: `chosen.length ≥ 2 * B + 1` pairwise-disjoint payloads!
        simp only [hmany, decide_true, ↓reduceIte]
        set chosenTrueL : List Word := chosen.filter fun it => wordToBool (sndWord it)
        set chosenFalseL : List Word := chosen.filter fun it => !wordToBool (sndWord it)
        have hpart : chosenTrueL.length + chosenFalseL.length = chosen.length := by
          have := @List.length_eq_length_filter_add _ chosen (fun it => wordToBool (sndWord it))
          dsimp only [chosenTrueL, chosenFalseL]
          omega
        have hsub_disj : ∀ (sub : List Word), sub.Sublist chosen →
            ∀ i j, (hi : i < sub.length) → (hj : j < sub.length) → i ≠ j →
              ∀ q ∈ decodeWordList (fstWord (sub[i]'hi)),
                q ∉ decodeWordList (fstWord (sub[j]'hj)) := by
          intro sub hsub_ch i j hi hj hne q hqi hqj
          obtain ⟨g, hmono, hget⟩ := hl94_sublist_order_embed hsub_ch
          have hgne : (g ⟨i, hi⟩).val ≠ (g ⟨j, hj⟩).val := by
            rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
            · exact Nat.ne_of_lt (hmono ⟨i, hi⟩ ⟨j, hj⟩ hlt)
            · exact Nat.ne_of_gt (hmono ⟨j, hj⟩ ⟨i, hi⟩ hgt)
          rw [← hget ⟨i, hi⟩] at hqi
          rw [← hget ⟨j, hj⟩] at hqj
          exact hch_disj (g ⟨i, hi⟩).val (g ⟨j, hj⟩).val (g ⟨i, hi⟩).isLt (g ⟨j, hj⟩).isLt hgne q hqi hqj
        rw [WordProg.eval]
        have hcond3 : wordToBool ((WordProg.lenLt .fst
            (.lenList (.comp bttChosenTrueProg (.comp .fst (.comp bttGreedyProg .snd))))).eval wIn) =
            decide (B < chosenTrueL.length) := by
          simp only [WordProg.eval, wIn, fstWord_pairWord, sndWord_pairWord, hgr_raw,
            bttChosenTrueProg_eval, decodeWordList_encodeWordList, unary_length,
            wordToBool_singleton, chosenTrueL]
        rw [hcond3]
        by_cases hct : B < chosenTrueL.length
        · simp only [hct, decide_true, ↓reduceIte, WordProg.eval, List.length_nil]
          have hct_ge : B + 1 ≤ chosenTrueL.length := by omega
          obtain ⟨it, hit_mem, hmiss⟩ := sparse_misses_one_disjoint hB hct_ge
            (fun it hit => (hch_props it (List.mem_of_mem_filter hit)).2.2.1)
            (hsub_disj chosenTrueL List.filter_sublist)
          have hit_ch : it ∈ chosen := List.mem_of_mem_filter hit_mem
          have hit_true : wordToBool (sndWord it) = true := (List.mem_filter.mp hit_mem).2
          obtain ⟨_, _, _, t, _, ht1, heval_t⟩ := hch_props it hit_ch
          have hall_f : ∀ b ∈ (decodeWordList (fstWord it)).map S, b = false := by
            intro b hb
            rw [List.mem_map] at hb
            obtain ⟨q, hq, rfl⟩ := hb
            exact hmiss q hq
          have h0 := evalTT_all_false (k + 1) (sndWord it) ((decodeWordList (fstWord it)).map S) hall_f
          rw [h0, hit_true] at heval_t
          have ht_le : t ≤ cut := of_decide_eq_true heval_t.symm
          exact ⟨h0lt, by omega⟩
        · simp only [hct, decide_false, Bool.false_eq_true, ↓reduceIte, WordProg.eval, wIn,
            sndWord_pairWord, decodeWordList_encodeWordList, List.length_singleton, unary_length]
          have hcf : B + 1 ≤ chosenFalseL.length := by omega
          obtain ⟨it, hit_mem, hmiss⟩ := sparse_misses_one_disjoint hB hcf
            (fun it hit => (hch_props it (List.mem_of_mem_filter hit)).2.2.1)
            (hsub_disj chosenFalseL List.filter_sublist)
          have hit_ch : it ∈ chosen := List.mem_of_mem_filter hit_mem
          have hit_false : wordToBool (sndWord it) = false := by
            simpa using (List.mem_filter.mp hit_mem).2
          obtain ⟨_, _, _, t, ht, _, heval_t⟩ := hch_props it hit_ch
          have hall_f : ∀ b ∈ (decodeWordList (fstWord it)).map S, b = false := by
            intro b hb
            rw [List.mem_map] at hb
            obtain ⟨q, hq, rfl⟩ := hb
            exact hmiss q hq
          have h0 := evalTT_all_false (k + 1) (sndWord it) ((decodeWordList (fstWord it)).map S) hall_f
          rw [h0, hit_false] at heval_t
          have hnot_le : ¬ (t ≤ cut) := of_decide_eq_false heval_t.symm
          exact ⟨by omega, by omega⟩
      · -- Case 2b: `chosen.length ≤ 2 * B` ⇒ heavy query `qStar ∈ usedQ` hits `≥ 2 * mReq k B` entries!
        simp only [hmany, decide_false, Bool.false_eq_true, ↓reduceIte]
        have husedQ_bound : usedQ.length ≤ 2 * B * (k + 1) := by
          rw [hused_len]
          have h1 := sum_map_le_mul_of_forall (fun it => (decodeWordList (fstWord it)).length)
            chosen (k + 1) (fun it hit => (hch_props it hit).1)
          have h2 : chosen.length * (k + 1) ≤ (2 * B) * (k + 1) :=
            Nat.mul_le_mul_right (k + 1) (by omega)
          exact le_trans h1 h2
        have hD_pos : 1 ≤ 2 * mReq k B := by have := mReq_pos k B; omega
        have htp_len : (usedQ.length + 1) * (2 * mReq k B) ≤ tailPayL.length := by
          have h1 : (usedQ.length + 1) * (2 * mReq k B) ≤
              (2 * B * (k + 1) + 1) * (2 * mReq k B) :=
            Nat.mul_le_mul_right _ (by omega)
          have h2 : tailPayL.length = tail.length := List.length_map ..
          simp only [mReq] at htail_ge
          omega
        have htp_cov : ∀ it ∈ tailPayL, ∃ q ∈ usedQ, q ∈ decodeWordList (fstWord it) := by
          intro it hit
          obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hit
          have hget : tailPayL.getD idx [] = tailPayL[idx]'hidx := by
            simp [List.getD_eq_getElem?_getD, hidx]
          have hne_q : decodeWordList (fstWord (tailPayL.getD idx [])) ≠ [] := by
            rw [hget]
            have hidx_t : idx < tail.length := by simpa [tailPayL] using hidx
            have hmem_t : tail[idx]'hidx_t ∈ tail := List.getElem_mem hidx_t
            have heq_p : tailPayL[idx]'hidx = sndWord (tail[idx]'hidx_t) := by simp [tailPayL]
            rw [heq_p]
            exact hno_empty _ hmem_t
          obtain ⟨q, hq1, hq2⟩ := hch_cov idx hidx hidx hne_q
          rw [hget] at hq1
          exact ⟨q, hq2, hq1⟩
        obtain ⟨qHeavy, hqHeavy_mem, hqHeavy_cnt⟩ :=
          pigeonhole_heavy_query hD_pos htp_len htp_cov
        have hfilter_len_eq : ∀ q : Word,
            (tail.filter fun e => decide (q ∈ decodeWordList (fstWord (sndWord e)))).length =
            (tailPayL.filter fun it => decide (q ∈ decodeWordList (fstWord it))).length := by
          intro q
          simp only [tailPayL, List.filter_map]
          rw [List.length_map]
          rfl
        set heavyL : List Word :=
          usedQ.filter fun q =>
            !(decide ((tail.filter fun e =>
              decide (q ∈ decodeWordList (fstWord (sndWord e)))).length < 2 * mReq k B))
        have hqHeavy_in_heavy : qHeavy ∈ heavyL := by
          rw [List.mem_filter]
          refine ⟨hqHeavy_mem, ?_⟩
          rw [hfilter_len_eq qHeavy]
          simp [show ¬ ((tailPayL.filter fun it =>
            decide (qHeavy ∈ decodeWordList (fstWord it))).length < 2 * mReq k B) by omega]
        set qStar : Word := heavyL.headD []
        have hqStar_mem : qStar ∈ heavyL := by
          cases hh : heavyL with
          | nil => rw [hh] at hqHeavy_in_heavy; cases hqHeavy_in_heavy
          | cons a as => simp [qStar, hh]
        set hitTailL : List Word :=
          tail.filter fun e => decide (qStar ∈ decodeWordList (fstWord (sndWord e)))
        have hhitTail_ge : 2 * mReq k B ≤ hitTailL.length := by
          have h2 := (List.mem_filter.mp hqStar_mem).2
          have hnot_lt : ¬ (hitTailL.length < 2 * mReq k B) := by simpa [hitTailL] using h2
          omega
        -- Run both specialized pruning branches using `bttBranchPruneProg_len`.
        obtain ⟨survT, hsurvT_eq, hsurvT_le⟩ :=
          bttBranchPruneProg_len k B (bttElimProg k) true qStar e0 hitTailL (bttElimProg_lt k B)
        obtain ⟨survF, hsurvF_eq, hsurvF_le⟩ :=
          bttBranchPruneProg_len k B (bttElimProg k) false qStar e0 hitTailL (bttElimProg_lt k B)
        -- Build valid `k`-tt instance on the true branch `S qStar`.
        obtain ⟨g, hg_mono, hg_get⟩ := hl94_sublist_order_embed (List.filter_sublist : hitTailL.Sublist tail)
        have hsub_cut_ex := hl94_monotone_cut_exists hitTailL.length cut
          (fun i => if h : i < hitTailL.length then (g ⟨i, h⟩).val else 0)
          (fun i j hij hjn => by
            have hi : i < hitTailL.length := Nat.lt_trans hij hjn
            simp only [hi, hjn, ↓reduceDIte]
            exact hg_mono ⟨i, hi⟩ ⟨j, hjn⟩ hij)
        obtain ⟨subCut, hsubCut_le, hsubCut_iff⟩ := hsub_cut_ex
        set subInitTrue : List Word :=
          e0 :: hitTailL.map (fun e => (specializeBTTEntryProg k (S qStar)).eval (pairWord qStar e))
        have hsubInit_len : subInitTrue.length = hitTailL.length + 1 := by simp [subInitTrue]
        have hspec_hit : ∀ i (hi : i < hitTailL.length),
            let e' := (specializeBTTEntryProg k (S qStar)).eval (pairWord qStar (hitTailL[i]'hi))
            fstWord e' = fstWord (entries[(g ⟨i, hi⟩).val + 1]'(by have := (g ⟨i, hi⟩).isLt; omega)) ∧
            (decodeWordList (fstWord (sndWord e'))).length ≤ k ∧
            (sndWord (sndWord e')).length = 2 ^ k ∧
            (∀ q ∈ decodeWordList (fstWord (sndWord e')), q.length ≤ M) ∧
            evalTT k (sndWord (sndWord e')) ((decodeWordList (fstWord (sndWord e'))).map S) =
              decide (i + 1 ≤ subCut) := by
          intro i hi
          have hmem_hit : hitTailL[i]'hi ∈ hitTailL := List.getElem_mem hi
          have hq_in : qStar ∈ decodeWordList (fstWord (sndWord (hitTailL[i]'hi))) := by
            simpa [hitTailL] using (List.mem_filter.mp hmem_hit).2
          have hgt_eq : hitTailL[i]'hi = entries[(g ⟨i, hi⟩).val + 1]'(by have := (g ⟨i, hi⟩).isLt; omega) := by
            rw [← hg_get ⟨i, hi⟩, htail_get (g ⟨i, hi⟩).val (g ⟨i, hi⟩).isLt]
          have hs := hvalid.2 ((g ⟨i, hi⟩).val + 1) (by have := (g ⟨i, hi⟩).isLt; omega) (by omega)
          dsimp only at hs
          rw [← hgt_eq] at hs
          have hsp := specializeBTTEntryProg_sound k M S (S qStar) qStar (hitTailL[i]'hi) rfl
            hs.1 hs.2.1 hs.2.2.1 hq_in
          dsimp only at hsp ⊢
          refine ⟨by rw [hsp.1, hgt_eq], hsp.2.1, hsp.2.2.1, hsp.2.2.2.1, ?_⟩
          rw [hsp.2.2.2.2, hs.2.2.2]
          congr 1
          apply propext
          have hiff := hsubCut_iff i hi
          simpa [hi] using hiff.symm
        have hvalid_sub : ValidBTTEntries k M S subCut subInitTrue := by
          refine ⟨?_, ?_⟩
          · intro a b ha hb hab
            have hidx_tag : ∀ t (ht : t < subInitTrue.length),
                ∃ u, ∃ (hu : u < entries.length),
                  (t = 0 → u = 0) ∧
                  (∀ t' (ht' : t' < hitTailL.length), t = t' + 1 → u = (g ⟨t', ht'⟩).val + 1) ∧
                  fstWord (subInitTrue[t]'ht) = fstWord (entries[u]'hu) := by
              intro t ht
              cases t with
              | zero => exact ⟨0, h0lt, fun _ => rfl, fun _ _ h => by omega, rfl⟩
              | succ t' =>
                have ht' : t' < hitTailL.length := by omega
                refine ⟨(g ⟨t', ht'⟩).val + 1, by have := (g ⟨t', ht'⟩).isLt; omega,
                  fun h => by omega, ?_, ?_⟩
                · intro s hs hEq
                  have hs' : s = t' := by omega
                  subst hs'; rfl
                · simpa [subInitTrue] using (hspec_hit t' ht').1
            obtain ⟨ua, hua, hua0, huas, hta⟩ := hidx_tag a ha
            obtain ⟨ub, hub, hub0, hubs, htb⟩ := hidx_tag b hb
            rw [hta, htb]
            apply hvalid.1 ua ub hua hub
            intro heq
            cases a with
            | zero =>
              cases b with
              | zero => exact hab rfl
              | succ b' =>
                have hb' : b' < hitTailL.length := by omega
                have h1 := hua0 rfl
                have h2 := hubs b' hb' rfl
                omega
            | succ a' =>
              have ha' : a' < hitTailL.length := by omega
              cases b with
              | zero =>
                have h1 := huas a' ha' rfl
                have h2 := hub0 rfl
                omega
              | succ b' =>
                have hb' : b' < hitTailL.length := by omega
                have h1 := huas a' ha' rfl
                have h2 := hubs b' hb' rfl
                have hg_eq : (g ⟨a', ha'⟩).val = (g ⟨b', hb'⟩).val := by omega
                rcases Nat.lt_or_gt_of_ne (show a' ≠ b' by omega) with hlt | hgt
                · exact absurd hg_eq (Nat.ne_of_lt (hg_mono ⟨a', ha'⟩ ⟨b', hb'⟩ hlt))
                · exact absurd hg_eq (Nat.ne_of_gt (hg_mono ⟨b', hb'⟩ ⟨a', ha'⟩ hgt))
          · intro t ht ht1
            cases t with
            | zero => omega
            | succ t' =>
              have ht' : t' < hitTailL.length := by omega
              have hsp := hspec_hit t' ht'
              simpa [subInitTrue] using ⟨hsp.2.1, hsp.2.2.1, hsp.2.2.2.1, hsp.2.2.2.2⟩
        have hsubCut_lt : subCut < subInitTrue.length := by omega
        obtain ⟨survTrue, hsurvTrue_eq, hkeep_subCut⟩ :=
          bttBranchPruneProg_sound k M B S (bttElimProg k) (S qStar) qStar e0 hitTailL subCut
            (fun c cur hval hle => ih M B S c cur hB hval hle) hvalid_sub hsubCut_lt
        have hkeep_tag_in_survTags :
            fstWord (subInitTrue[subCut]'hsubCut_lt) ∈
              survT.map fstWord ++ survF.map fstWord := by
          have hmem_either : ∀ (bVal : Bool) (survB : List Word),
              S qStar = bVal →
              (bttBranchPruneProg k (bttElimProg k) bVal).eval
                (pairWord (pairWord (unary B) qStar) (pairWord e0 (encodeWordList hitTailL))) =
                encodeWordList survB →
              subInitTrue[subCut]'hsubCut_lt ∈ survB := by
            intro bVal survB hSq hbeq
            subst hSq
            have hdec := congrArg decodeWordList (hsurvTrue_eq.symm.trans hbeq)
            simp only [decodeWordList_encodeWordList] at hdec
            rwa [← hdec]
          cases hSq : S qStar
          · exact List.mem_append_right _ (List.mem_map_of_mem (hmem_either false survF hSq hsurvF_eq))
          · exact List.mem_append_left _ (List.mem_map_of_mem (hmem_either true survT hSq hsurvT_eq))
        set subOrigL : List Word := e0 :: hitTailL
        have hsubOrig_len : subOrigL.length = hitTailL.length + 1 := by simp [subOrigL]
        set survTagsL : List Word := survT.map fstWord ++ survF.map fstWord
        set droppedL : List Word := subOrigL.filter fun e => !(decide (fstWord e ∈ survTagsL))
        have hsubOrig_nodup : (subOrigL.map fstWord).Nodup := by
          rw [List.nodup_iff_injective_getElem]
          intro ⟨a, ha⟩ ⟨b, hb⟩ heq
          simp only [List.length_map] at ha hb
          simp only [List.getElem_map] at heq
          have hidx_o : ∀ t (ht : t < subOrigL.length),
              ∃ u, ∃ (hu : u < entries.length),
                (t = 0 → u = 0) ∧
                (∀ t' (ht' : t' < hitTailL.length), t = t' + 1 → u = (g ⟨t', ht'⟩).val + 1) ∧
                subOrigL[t]'ht = entries[u]'hu := by
            intro t ht
            cases t with
            | zero => exact ⟨0, h0lt, fun _ => rfl, fun _ _ h => by omega, rfl⟩
            | succ t' =>
              have ht' : t' < hitTailL.length := by omega
              refine ⟨(g ⟨t', ht'⟩).val + 1, by have := (g ⟨t', ht'⟩).isLt; omega,
                fun h => by omega, ?_, ?_⟩
              · intro s hs hEq
                have hs' : s = t' := by omega
                subst hs'; rfl
              · simp only [subOrigL, List.getElem_cons_succ]
                rw [← hg_get ⟨t', ht'⟩, htail_get (g ⟨t', ht'⟩).val (g ⟨t', ht'⟩).isLt]
          obtain ⟨ua, hua, hua0, huas, hga⟩ := hidx_o a ha
          obtain ⟨ub, hub, hub0, hubs, hgb⟩ := hidx_o b hb
          rw [hga, hgb] at heq
          have hu_eq : ua = ub := by
            by_contra hne
            exact hvalid.1 ua ub hua hub hne heq
          apply Fin.ext
          dsimp only
          cases a with
          | zero =>
            cases b with
            | zero => rfl
            | succ b' =>
              have hb' : b' < hitTailL.length := by omega
              have h1 := hua0 rfl
              have h2 := hubs b' hb' rfl
              omega
          | succ a' =>
            have ha' : a' < hitTailL.length := by omega
            cases b with
            | zero =>
              have h1 := huas a' ha' rfl
              have h2 := hub0 rfl
              omega
            | succ b' =>
              have hb' : b' < hitTailL.length := by omega
              have h1 := huas a' ha' rfl
              have h2 := hubs b' hb' rfl
              have hg_eq : (g ⟨a', ha'⟩).val = (g ⟨b', hb'⟩).val := by omega
              by_contra hab
              rcases Nat.lt_or_gt_of_ne (show a' ≠ b' by omega) with hlt | hgt
              · exact absurd hg_eq (Nat.ne_of_lt (hg_mono ⟨a', ha'⟩ ⟨b', hb'⟩ hlt))
              · exact absurd hg_eq (Nat.ne_of_gt (hg_mono ⟨b', hb'⟩ ⟨a', ha'⟩ hgt))
        have hsurvTags_lt : survTagsL.length < (subOrigL.map fstWord).length := by
          simp only [survTagsL, List.length_append, List.length_map, subOrigL, List.length_cons]
          omega
        obtain ⟨tagMiss, htagMiss_mem, htagMiss_not⟩ :=
          hl94_exists_not_mem_of_nodup_lt (subOrigL.map fstWord) survTagsL hsubOrig_nodup hsurvTags_lt
        rw [List.mem_map] at htagMiss_mem
        obtain ⟨eMiss, heMiss_mem, rfl⟩ := htagMiss_mem
        have heMiss_dropped : eMiss ∈ droppedL :=
          List.mem_filter.mpr ⟨heMiss_mem, by simp [htagMiss_not]⟩
        set dropE : Word := droppedL.headD []
        have hdrop_mem_dropped : dropE ∈ droppedL := by
          cases hd : droppedL with
          | nil => rw [hd] at heMiss_dropped; cases heMiss_dropped
          | cons a as => simp [dropE, hd]
        have hdrop_in_subOrig : dropE ∈ subOrigL := (List.mem_filter.mp hdrop_mem_dropped).1
        have hdrop_not_surv : fstWord dropE ∉ survTagsL := by
          simpa [droppedL] using (List.mem_filter.mp hdrop_mem_dropped).2
        have hdrop_idx_ex : ∃ idx, ∃ (hidx : idx < entries.length), entries[idx]'hidx = dropE := by
          rcases List.mem_cons.mp hdrop_in_subOrig with hde0 | hmem_ht
          · exact ⟨0, h0lt, hde0.symm⟩
          · obtain ⟨t, ht, _, het⟩ := htail_mem_idx dropE (List.mem_of_mem_filter hmem_ht)
            exact ⟨t, ht, het⟩
        obtain ⟨dropIdx, hdropIdx_lt, hdropIdx_eq⟩ := hdrop_idx_ex
        have hdropIdx_ne_cut : dropIdx ≠ cut := by
          intro hEq
          subst hEq
          rcases List.mem_cons.mp hdrop_in_subOrig with hde0 | hmem_ht
          · have h0_eq : dropIdx = 0 := by
              by_contra hne0
              exact hvalid.1 dropIdx 0 hdropIdx_lt h0lt hne0 (by rw [hdropIdx_eq, hde0])
            have hsubCut0 : subCut = 0 := by
              by_contra hne
              have hlt0 : 0 < hitTailL.length := by omega
              have hiff := hsubCut_iff 0 hlt0
              have h1 : 0 + 1 ≤ subCut := by omega
              have h2 := hiff.mp h1
              simp only [hlt0, ↓reduceDIte] at h2
              omega
            have hsurv0 : fstWord e0 ∈ survTagsL := by
              simpa [hsubCut0, subInitTrue] using hkeep_tag_in_survTags
            rw [← hde0] at hsurv0
            exact hdrop_not_surv hsurv0
          · obtain ⟨i0, hi0, hi0_eq⟩ := List.getElem_of_mem hmem_ht
            have hgi0_eq : (g ⟨i0, hi0⟩).val + 1 = dropIdx := by
              have h1 : entries[(g ⟨i0, hi0⟩).val + 1]'(by have := (g ⟨i0, hi0⟩).isLt; omega) =
                  entries[dropIdx]'hdropIdx_lt := by
                rw [hdropIdx_eq, ← hi0_eq, ← hg_get ⟨i0, hi0⟩, htail_get (g ⟨i0, hi0⟩).val (g ⟨i0, hi0⟩).isLt]
              by_contra hne
              exact hvalid.1 _ _ (by have := (g ⟨i0, hi0⟩).isLt; omega) hdropIdx_lt hne
                (congrArg fstWord h1)
            have hsubCut_eq : subCut = i0 + 1 := by
              have hle1 : i0 + 1 ≤ subCut := by
                have hiff := hsubCut_iff i0 hi0
                simp only [hi0, ↓reduceDIte, hgi0_eq, le_refl, iff_true] at hiff
                exact hiff
              have hle2 : subCut ≤ i0 + 1 := by
                by_contra hgt
                have hi1 : i0 + 1 < hitTailL.length := by omega
                have hiff := hsubCut_iff (i0 + 1) hi1
                have h1 : (i0 + 1) + 1 ≤ subCut := by omega
                have h2 := hiff.mp h1
                simp only [hi1, ↓reduceDIte] at h2
                have hm := hg_mono ⟨i0, hi0⟩ ⟨i0 + 1, hi1⟩ (Nat.lt_succ_self i0)
                omega
              omega
            have htag_sub : fstWord (subInitTrue[subCut]'hsubCut_lt) = fstWord dropE := by
              have h1 : subInitTrue[subCut]'hsubCut_lt =
                  (specializeBTTEntryProg k (S qStar)).eval (pairWord qStar (hitTailL[i0]'hi0)) := by
                simp [hsubCut_eq, subInitTrue]
              rw [h1, (hspec_hit i0 hi0).1, ← hdropIdx_eq]
              congr 1; congr 1
            rw [htag_sub] at hkeep_tag_in_survTags
            exact hdrop_not_surv hkeep_tag_in_survTags
        -- Evaluate `bttHeavyActionProg` cleanly in one step!
        have hheavy_eval :
            (WordProg.comp (bttHeavyActionProg k (bttElimProg k))
              (.pair (.pair .fst .snd) (.comp .snd (.comp bttGreedyProg .snd)))).eval wIn =
            findTagIdxProg.eval (pairWord (fstWord dropE) (encodeWordList entries)) := by
          simp only [WordProg.eval, wIn, fstWord_pairWord, sndWord_pairWord, hgr_raw]
          exact bttHeavyActionProg_eval k B (bttElimProg k) entries usedQ survT survF e0
            he0_hd hsurvT_eq hsurvF_eq
        rw [hheavy_eval]
        have hfind := findTagIdxProg_spec entries dropIdx hdropIdx_lt hvalid.1
        rw [hdropIdx_eq] at hfind
        rw [hfind]
        exact ⟨hdropIdx_lt, hdropIdx_ne_cut⟩

/-- Every query element `q ∈ decodeWordList w` has length bounded by `w.length`. -/
theorem decodeWordList_mem_length_le :
    ∀ (w : Word) (q : Word), q ∈ decodeWordList w → q.length ≤ w.length := by
  intro w
  induction hw : w.length using Nat.strongRecOn generalizing w with
  | ind n ih =>
    intro q hq
    cases w with
    | nil => simp [decodeWordList] at hq
    | cons b rest =>
      cases b with
      | false => simp [decodeWordList] at hq
      | true =>
        rw [decodeWordList] at hq
        simp only [List.length_cons] at hw
        rcases List.mem_cons.mp hq with rfl | htail
        · have hf := fstWord_length_le rest
          omega
        · have hs := sndWord_length_le rest
          have hlt : (sndWord rest).length < n := by omega
          have hrec := ih (sndWord rest).length hlt (sndWord rest) rfl q htail
          omega

/-- Characterization of `leftSatLang false (pairWord cnfW (prefixLo (cnfW.length + 1) p))` on
any prefix `p` of length `d` (`1 ≤ d ≤ cnfW.length + 1`) relative to the lexicographically
maximum satisfying assignment `αStar` of `decodeCNF cnfW`. -/
theorem leftSatLang_prefixLo_eq_decide (cnfW p αStar : Word) (d : Nat)
    (hp : p.length = d) (hd : d ≤ cnfW.length + 1)
    (hα_len : αStar.length = cnfW.length + 1)
    (hα_sat : (decodeCNF cnfW).evalWord αStar = true)
    (hα_max : ∀ β : Word, β.length = cnfW.length + 1 → (decodeCNF cnfW).evalWord β = true →
      toNatMSB β ≤ toNatMSB αStar) :
    leftSatLang false (pairWord cnfW (prefixLo (cnfW.length + 1) p)) =
      decide (toNatMSB p ≤ toNatMSB (αStar.take d)) := by
  set n := cnfW.length + 1
  have hvb : (decodeCNF cnfW).varBound ≤ n := by
    have := decodeCNF_varBound_le cnfW; omega
  have hplo_len : (prefixLo n p).length = n := prefixLo_length (by omega)
  have hmem := (take_eq_iff_toNatMSB_mem_prefix hα_len (show (αStar.take d).length = d by simp [hα_len, hd]) hd).mp rfl
  have hiff : leftSatLang false (pairWord cnfW (prefixLo n p)) = true ↔
      toNatMSB p ≤ toNatMSB (αStar.take d) := by
    simp only [leftSatLang, fstWord_pairWord, sndWord_pairWord, hplo_len, hvb, decide_true,
      Bool.true_and, List.any_eq_true, List.mem_range, Bool.and_eq_true]
    constructor
    · rintro ⟨a, ha_lt, hcmp, hev⟩
      have hαa_len : (natToWordMSB n a).length = n := natToWordMSB_length n a
      have hle_a : toNatMSB (prefixLo n p) ≤ toNatMSB (natToWordMSB n a) :=
        (lexLe_iff_toNatMSB_le (by rw [hplo_len, hαa_len])).mp hcmp
      have hmax_a : toNatMSB (natToWordMSB n a) ≤ toNatMSB αStar := hα_max _ hαa_len hev
      by_contra hnot
      have hgt : toNatMSB (αStar.take d) < toNatMSB p := by omega
      have hsep := prefixHi_lt_prefixLo (n := n) (d := d)
        (show (αStar.take d).length = d by simp [hα_len, hd]) hp hgt
      omega
    · intro hle
      have hrt : natToWordMSB n (toNatMSB αStar) = αStar := by
        rw [← hα_len]; exact natToWordMSB_toNatMSB αStar
      refine ⟨toNatMSB αStar, by simpa [hα_len] using toNatMSB_lt_pow αStar, ?_, ?_⟩
      · rw [hrt]
        have hplo_le : toNatMSB (prefixLo n p) ≤ toNatMSB (prefixLo n (αStar.take d)) := by
          rw [toNatMSB_prefixLo, toNatMSB_prefixLo, hp, show (αStar.take d).length = d by simp [hα_len, hd]]
          exact Nat.mul_le_mul_right _ hle
        have hle_α : toNatMSB (prefixLo n p) ≤ toNatMSB αStar := le_trans hplo_le hmem.1
        change lexLe (prefixLo n p) αStar = true
        rw [lexLe_iff_toNatMSB_le (by rw [hplo_len, hα_len])]
        exact hle_α
      · rwa [hrt]
  cases h : leftSatLang false (pairWord cnfW (prefixLo n p))
  · have hnot : ¬ (toNatMSB p ≤ toNatMSB (αStar.take d)) := fun hle => by
      have := hiff.mpr hle; rw [h] at this; cases this
    simp [hnot]
  · simp [hiff.mp h]

/-- **Homer–Longpré (1994) Bounded-Truth-Table Sparse Collapse (Core Decision Theorem):**
for every fixed constant `k : Nat`, if `cnfSatLang ≤_{k-tt}^p S` for a sparse oracle `S`,
then `cnfSatLang ∈ InP` via the unified `k`-induction dyadic-frontier pruning algorithm. -/
theorem hl94_btt_sparse_implies_sat_inP (k : Nat) (S : Lang)
    (hS : IsSparse S) (hred : ReducesBTT k cnfSatLang S) :
    InP cnfSatLang := by
  have hleft : ReducesBTT k (leftSatLang false) S :=
    reducesBTT_comp_reducesM (leftSatLang_reducesM_cnfSatLang false) hred
  obtain ⟨qP, ttP, _, _, _, _, hq_len, heval⟩ := hleft
  obtain ⟨sp, hsp⟩ := hS
  obtain ⟨Tq, hTq⟩ := qP.exists_clock
  -- Every query instance `pairWord cnfW (prefixLo (cnfW.length + 1) p)` has length `3 * cnfW.length + 3`.
  let zLenPoly : PolyBound := (PolyBound.const 3).mul PolyBound.lin
  let mPoly : PolyBound := Tq.comp zLenPoly
  let bPoly : PolyBound := sp.comp mPoly
  let capB : PolyBound := (mReqPoly k).comp bPoly
  -- Build the `pruneStepProg` operating on `pairWord cnfW (encodeWordList ps)`.
  let entryMapBody : WordProg :=
    -- Context: `cnfW` (`.fst`), item: `p` (`.snd`).
    let nP : WordProg := .app (.unaryLen .fst) (.const [true])
    let loP : WordProg := .app .snd (.zeroLen (.subLen nP .snd))
    let zP : WordProg := .pair .fst loP
    .pair .snd (.pair (.comp qP zP) (padTTProg k (.comp ttP zP)))
  let pruneStepProg : WordProg :=
    .comp (bttElimProg k)
      (.pair (polyEvalProg bPoly .fst)
        (.comp (.mapList entryMapBody) (.pair .fst .snd)))
  apply dyadic_frontier_sat_inP capB pruneStepProg
  intro cnfW d ps hd1 hdn hsort hps_gt
  set B := bPoly.eval cnfW.length
  set M := mPoly.eval cnfW.length
  set entries : List Word :=
    ps.map fun p =>
      let z := pairWord cnfW (prefixLo (cnfW.length + 1) p)
      pairWord p (pairWord (qP.eval z) (padTT k (ttP.eval z)))
  have hstep_eval :
      pruneStepProg.eval (pairWord cnfW (encodeWordList ps)) =
      (bttElimProg k).eval (pairWord (unary B) (encodeWordList entries)) := by
    simp only [pruneStepProg, entryMapBody, WordProg.eval, fstWord_pairWord, sndWord_pairWord,
      polyEvalProg_eval, decodeWordList_encodeWordList, padTTProg_eval, List.length_append,
      unary_length, List.length_singleton, B, entries, prefixLo]
  have hmReq_le : mReq k B ≤ capB.eval cnfW.length := by
    have h1 : mReq k B ≤ (mReqPoly k).eval B := mReq_le_mReqPoly k B
    have h2 : (mReqPoly k).eval B ≤ ((mReqPoly k).comp bPoly).eval cnfW.length :=
      PolyBound.eval_comp_le (mReqPoly k) bPoly cnfW.length
    exact le_trans h1 h2
  have hent_len : entries.length = ps.length := List.length_map ..
  have hge_mReq : mReq k B + 1 ≤ entries.length := by omega
  dsimp only
  rw [hstep_eval]
  refine ⟨?_, ?_⟩
  · have hlt := bttElimProg_lt k B entries hge_mReq
    omega
  · intro αStar hα_len hα_sat hα_max
    by_cases hmem : αStar.take d ∈ ps
    · obtain ⟨cut, hcut_lt, hcut_eq⟩ := List.getElem_of_mem hmem
      have hvalid : ValidBTTEntries k M S cut entries := by
        refine ⟨?_, ?_⟩
        · intro i j hi hj hne heq
          have hi' : i < ps.length := by simpa [hent_len] using hi
          have hj' : j < ps.length := by simpa [hent_len] using hj
          simp only [entries, List.getElem_map, fstWord_pairWord] at heq
          rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
          · have := hsort.2 i j hi' hj' hlt
            rw [heq] at this; omega
          · have := hsort.2 j i hj' hi' hgt
            rw [heq] at this; omega
        · intro t ht _
          have ht' : t < ps.length := by simpa [hent_len] using ht
          set p := ps[t]'ht'
          have hp_len : p.length = d := hsort.1 p (List.getElem_mem ht')
          set z := pairWord cnfW (prefixLo (cnfW.length + 1) p)
          have hplo_l : (prefixLo (cnfW.length + 1) p).length = cnfW.length + 1 :=
            prefixLo_length (by omega)
          have hz_len : z.length = 3 * cnfW.length + 2 := by
            dsimp only [z]
            rw [pairWord_length, hplo_l]
            omega
          simp only [entries, List.getElem_map, fstWord_pairWord, sndWord_pairWord]
          refine ⟨hq_len z, padTT_length k (ttP.eval z), ?_, ?_⟩
          · intro q hq
            have h1 := decodeWordList_mem_length_le (qP.eval z) q hq
            have h2 : (qP.eval z).length ≤ Tq.eval z.length := (hTq z).2
            have h3 : z.length ≤ zLenPoly.eval cnfW.length := by
              simp only [zLenPoly, PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_lin]
              omega
            have h4 : Tq.eval z.length ≤ Tq.eval (zLenPoly.eval cnfW.length) := Tq.mono h3
            have h5 : Tq.eval (zLenPoly.eval cnfW.length) ≤ mPoly.eval cnfW.length :=
              PolyBound.eval_comp_le Tq zLenPoly cnfW.length
            omega
          · rw [heval z, leftSatLang_prefixLo_eq_decide cnfW p αStar d hp_len hdn hα_len hα_sat hα_max]
            congr 1
            apply propext
            rw [← hcut_eq]
            dsimp only [p]
            constructor
            · intro hle
              by_contra hgt
              have hlt_ct : cut < t := by omega
              have := hsort.2 cut t hcut_lt ht' hlt_ct
              omega
            · intro hle
              rcases Nat.lt_or_eq_of_le hle with hlt | rfl
              · exact Nat.le_of_lt (hsort.2 t cut ht' hcut_lt hlt)
              · exact Nat.le_refl _
      have hB_bound : ∀ xs : List Word, xs.Nodup → (∀ q ∈ xs, q.length ≤ M ∧ S q = true) →
          xs.length ≤ B := by
        intro xs hnd hxs
        exact le_trans (hsp M xs hnd hxs) (PolyBound.eval_comp_le sp mPoly cnfW.length)
      have hsnd := bttElimProg_sound k M B S cut entries hB_bound hvalid hge_mReq
      dsimp only at hsnd
      set j := ((bttElimProg k).eval (pairWord (unary B) (encodeWordList entries))).length
      have hj_ps : j < ps.length := by omega
      rw [List.getElem?_eq_getElem hj_ps]
      intro hsome
      have hpeq : ps[j]'hj_ps = ps[cut]'hcut_lt := by
        have := Option.some.inj hsome
        rw [this, hcut_eq]
      rcases Nat.lt_or_gt_of_ne hsnd.2 with hlt | hgt
      · have := hsort.2 j cut hj_ps hcut_lt hlt
        rw [hpeq] at this; omega
      · have := hsort.2 cut j hcut_lt hj_ps hgt
        rw [hpeq] at this; omega
    · set j := ((bttElimProg k).eval (pairWord (unary B) (encodeWordList entries))).length
      have hj_ps : j < ps.length := by
        have := bttElimProg_lt k B entries hge_mReq; omega
      rw [List.getElem?_eq_getElem hj_ps]
      intro hsome
      have hpeq := Option.some.inj hsome
      exact hmem (hpeq ▸ List.getElem_mem hj_ps)

/-! ## Section 4: Unbounded Conjunctive (`≤_c^p`) and Co-Sparse Disjunctive (`≤_d^p`) Collapses -/

/-- `WordProg` performing a left-to-right cumulative-union inclusion scan over an encoded list of
encoded query sets `qs = [Q_0, Q_1, ..., Q_{m-1}]`. Returns `unary j` for the first `1 ≤ j < m`
such that `Q_j ⊆ Q_0 ∪ ... ∪ Q_{j-1}` (actually returning `unary (j - 1)`, eliminating `j - 1`),
or `unary (m - 1)` if every `Q_j` contributes at least one new query! -/
def conjScanL2RProg : WordProg :=
  -- Input: `qsW = encodeWordList [encodeWordList Q_0, ..., encodeWordList Q_{m-1}]`.
  -- Loop state `acc = pairWord foundFlag (pairWord idxU unionW)` scanning `t = 0, 1, ..., m - 1`
  -- via `t = m - 1 - rem`.
  let initP : WordProg :=
    .pair (.const []) (.pair (.subLen (.lenList .id) (.const [true])) (.const (encodeWordList [])))
  let clampP : WordProg :=
    .app (.app (.mulLen (.const (unary 8)) (.mulLen (.unaryLen .id) (.unaryLen .id)))
      (.mulLen (.const (unary 16)) (.unaryLen .id))) (.const (unary 32))
  let stepP : WordProg :=
    -- `orig = qsW` (`.fst`), `rem` (`.comp .fst .snd`), `acc` (`.comp .snd .snd`).
    let qsP : WordProg := .fst
    let remP : WordProg := .comp .fst .snd
    let accP : WordProg := .comp .snd .snd
    let foundP : WordProg := .comp .fst accP
    let idxP : WordProg := .comp .fst (.comp .snd accP)
    let unionP : WordProg := .comp .snd (.comp .snd accP)
    let tP : WordProg := .subLen (.subLen (.lenList qsP) (.const [true])) remP
    let curQP : WordProg := .nthList tP qsP
    -- Check if `t > 0` and `curQ ⊆ union`.
    let isSub : WordProg := .andB (.lenLt (.const []) tP) (subsetListProg curQP unionP)
    .ite foundP accP
      (.ite isSub
        (.pair (.const [true]) (.pair (.subLen tP (.const [true])) unionP))
        (.pair (.const []) (.pair idxP (.appendList curQP unionP))))
  .comp .fst (.comp .snd (.iter (.lenList .id) clampP initP stepP))

/-- Structural invariant for `conjScanL2RProg` after scanning `s` items `Q_0, ..., Q_{s-1}`. -/
def ConjScanInv (qs : List Word) (s : Nat) (acc : Word) : Prop :=
  ∃ (found : Bool) (outIdx : Nat) (unionQ : List Word),
    acc = pairWord (if found then [true] else []) (pairWord (unary outIdx) (encodeWordList unionQ)) ∧
    outIdx < qs.length ∧
    (found = true →
      outIdx + 1 < qs.length ∧
      ∀ q ∈ decodeWordList (qs.getD (outIdx + 1) []),
        ∃ t ≤ outIdx, q ∈ decodeWordList (qs.getD t [])) ∧
    (found = false →
      outIdx = qs.length - 1 ∧
      (∀ q, q ∈ unionQ ↔ ∃ t < s, q ∈ decodeWordList (qs.getD t [])) ∧
      (∀ t, 1 ≤ t → t < s →
        ∃ q ∈ decodeWordList (qs.getD t []), ∀ r < t, q ∉ decodeWordList (qs.getD r []))) ∧
    (encodeWordList unionQ).length ≤ (encodeWordList (qs.take s)).length

/-- Exact specification of `conjScanL2RProg` on any list `qs` with `qs.length ≥ 2`:
returns `j < qs.length` such that either `j + 1 < qs.length` and `Q_{j+1} ⊆ Q_0 ∪ ... ∪ Q_j`,
or `j = qs.length - 1` and every `1 ≤ t < qs.length` contains a query fresh relative to `0..t-1`. -/
theorem conjScanL2RProg_spec (qs : List Word) (hge2 : 2 ≤ qs.length) :
    let j := (conjScanL2RProg.eval (encodeWordList qs)).length
    j < qs.length ∧
      ((j + 1 < qs.length ∧
        ∀ q ∈ decodeWordList (qs.getD (j + 1) []),
          ∃ t ≤ j, q ∈ decodeWordList (qs.getD t [])) ∨
       (j = qs.length - 1 ∧
        ∀ t, 1 ≤ t → t < qs.length →
          ∃ q ∈ decodeWordList (qs.getD t []), ∀ r < t, q ∉ decodeWordList (qs.getD r []))) := by
  set w := encodeWordList qs
  set clamp := 8 * (w.length * w.length) + 16 * w.length + 32
  have hinv_len : ∀ s acc, ConjScanInv qs s acc → acc.length ≤ clamp := by
    intro s acc ⟨found, outIdx, unionQ, hacc, hout, _, _, huq⟩
    have htake : (encodeWordList (qs.take s)).length ≤ w.length := encodeWordList_take_length_le qs s
    have hqs_le : qs.length ≤ w.length := by
      have : ∀ xs : List Word, xs.length ≤ (encodeWordList xs).length := by
        intro xs; induction xs with
        | nil => simp [encodeWordList]
        | cons a as ih => simp only [encodeWordList_cons_length, List.length_cons]; omega
      exact this qs
    rw [hacc, pairWord_length, pairWord_length]
    cases found
    · simp only [Bool.false_eq_true, ↓reduceIte, List.length_nil, unary_length]
      omega
    · simp only [↓reduceIte, List.length_singleton, unary_length]
      omega
  let stepP : WordProg :=
    let qsP : WordProg := .fst
    let remP : WordProg := .comp .fst .snd
    let accP : WordProg := .comp .snd .snd
    let foundP : WordProg := .comp .fst accP
    let idxP : WordProg := .comp .fst (.comp .snd accP)
    let unionP : WordProg := .comp .snd (.comp .snd accP)
    let tP : WordProg := .subLen (.subLen (.lenList qsP) (.const [true])) remP
    let curQP : WordProg := .nthList tP qsP
    let isSub : WordProg := .andB (.lenLt (.const []) tP) (subsetListProg curQP unionP)
    .ite foundP accP
      (.ite isSub
        (.pair (.const [true]) (.pair (.subLen tP (.const [true])) unionP))
        (.pair (.const []) (.pair idxP (.appendList curQP unionP))))
  have hloop : ∀ (rem : Nat) (acc : Word), rem ≤ qs.length →
      ConjScanInv qs (qs.length - rem) acc →
      ConjScanInv qs qs.length (iterEval stepP.eval w clamp rem acc) := by
    intro rem
    induction rem with
    | zero =>
      intro acc _ hinv
      simp only [Nat.sub_zero] at hinv
      simp only [iterEval, List.take_of_length_le (hinv_len _ _ hinv)]
      exact hinv
    | succ r ih =>
      intro acc hle hinv
      simp only [iterEval]
      obtain ⟨found, outIdx, unionQ, hacc, hout, hfoundT, hfoundF, huq_len⟩ := hinv
      set t := qs.length - 1 - r
      have ht_lt : t < qs.length := by omega
      have hs_eq : qs.length - (r + 1) = t := by omega
      have hs_next : qs.length - r = t + 1 := by omega
      rw [hs_eq] at hfoundF huq_len
      have htake_succ := encodeWordList_take_succ_length qs t ht_lt
      have hstep_inv : ConjScanInv qs (t + 1) (stepP.eval (pairWord w (pairWord (unary r) acc))) := by
        cases found with
        | true =>
          have hstep_eq : stepP.eval (pairWord w (pairWord (unary r) acc)) = acc := by
            simp [stepP, WordProg.eval, hacc]
          rw [hstep_eq]
          exact ⟨true, outIdx, unionQ, hacc, hout, hfoundT, (fun h => by cases h), by omega⟩
        | false =>
          obtain ⟨hout_eq, hunion_iff, hfresh⟩ := hfoundF rfl
          set curQ := decodeWordList (qs.getD t [])
          have hisSub_ev : wordToBool
              ((WordProg.andB
                (.lenLt (.const []) (.subLen (.subLen (.lenList .fst) (.const [true])) (.comp .fst .snd)))
                (subsetListProg
                  (.nthList (.subLen (.subLen (.lenList .fst) (.const [true])) (.comp .fst .snd)) .fst)
                  (.comp .snd (.comp .snd (.comp .snd .snd))))).eval
                (pairWord w (pairWord (unary r) acc))) =
              (decide (0 < t) && curQ.all fun x => decide (x ∈ unionQ)) := by
            have h1 := WordProg.accepts_andB
              (.lenLt (.const []) (.subLen (.subLen (.lenList .fst) (.const [true])) (.comp .fst .snd)))
              (subsetListProg
                (.nthList (.subLen (.subLen (.lenList .fst) (.const [true])) (.comp .fst .snd)) .fst)
                (.comp .snd (.comp .snd (.comp .snd .snd))))
              (pairWord w (pairWord (unary r) acc))
            have hsub := subsetListProg_accepts
              (.nthList (.subLen (.subLen (.lenList .fst) (.const [true])) (.comp .fst .snd)) .fst)
              (.comp .snd (.comp .snd (.comp .snd .snd)))
              (pairWord w (pairWord (unary r) acc))
            simp only [WordProg.accepts, WordProg.eval, w, hacc, fstWord_pairWord, sndWord_pairWord,
              decodeWordList_encodeWordList, unary_length, List.length_singleton, List.length_nil,
              wordToBool_singleton, t, curQ] at h1 hsub ⊢
            rw [h1, hsub]
          have hstep_ev : stepP.eval (pairWord w (pairWord (unary r) acc)) =
              if (decide (0 < t) && curQ.all fun x => decide (x ∈ unionQ)) = true then
                pairWord [true] (pairWord (unary (t - 1)) (encodeWordList unionQ))
              else
                pairWord [] (pairWord (unary outIdx) (encodeWordList (curQ ++ unionQ))) := by
            dsimp only [stepP]
            rw [WordProg.eval]
            have hf0 : wordToBool ((WordProg.comp .fst (.comp .snd .snd)).eval
                (pairWord w (pairWord (unary r) acc))) = false := by
              simp [WordProg.eval, hacc]
            simp only [hf0, Bool.false_eq_true, ↓reduceIte]
            rw [WordProg.eval, hisSub_ev]
            simp only [WordProg.eval, w, hacc, fstWord_pairWord, sndWord_pairWord,
              decodeWordList_encodeWordList, unary_length, List.length_singleton, t, curQ]
          rw [hstep_ev]
          by_cases hsub_hit : 0 < t ∧ curQ.all (fun x => decide (x ∈ unionQ)) = true
          · have hbt : (decide (0 < t) && curQ.all fun x => decide (x ∈ unionQ)) = true := by
              rw [decide_eq_true hsub_hit.1, hsub_hit.2, Bool.and_true]
            simp only [hbt, ↓reduceIte]
            refine ⟨true, t - 1, unionQ, rfl, by omega, ?_, (fun h => by cases h), by omega⟩
            intro _
            refine ⟨by omega, fun q hq => ?_⟩
            have hq_cur : q ∈ curQ := by simpa [curQ, show t - 1 + 1 = t by omega] using hq
            have hq_u : q ∈ unionQ := by
              have := List.all_eq_true.mp hsub_hit.2 q hq_cur
              simpa using this
            obtain ⟨s0, hs0_lt, hs0_mem⟩ := (hunion_iff q).mp hq_u
            exact ⟨s0, by omega, hs0_mem⟩
          · have hbf : (decide (0 < t) && curQ.all fun x => decide (x ∈ unionQ)) = false := by
              by_cases ht0 : 0 < t
              · have hna : curQ.all (fun x => decide (x ∈ unionQ)) = false := by
                  cases ha : curQ.all (fun x => decide (x ∈ unionQ))
                  · rfl
                  · exact False.elim (hsub_hit ⟨ht0, ha⟩)
                rw [decide_eq_true ht0, hna, Bool.true_and]
              · rw [decide_eq_false ht0, Bool.false_and]
            simp only [hbf, Bool.false_eq_true, ↓reduceIte]
            refine ⟨false, outIdx, curQ ++ unionQ, rfl, hout, (fun h => by cases h), ?_, ?_⟩
            · intro _
              refine ⟨hout_eq, ?_, ?_⟩
              · intro q
                simp only [List.mem_append, hunion_iff, curQ]
                constructor
                · rintro (hq | ⟨s0, hs0, hqs0⟩)
                  · exact ⟨t, Nat.lt_succ_self t, hq⟩
                  · exact ⟨s0, by omega, hqs0⟩
                · rintro ⟨s0, hs0, hqs0⟩
                  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hs0) with hlt | rfl
                  · exact Or.inr ⟨s0, hlt, hqs0⟩
                  · exact Or.inl hqs0
              · intro k hk1 hkt
                rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hkt) with hlt | rfl
                · exact hfresh k hk1 hlt
                · have hnot_all : ¬ (curQ.all (fun x => decide (x ∈ unionQ)) = true) :=
                    fun ha => hsub_hit ⟨by omega, ha⟩
                  have hex : ∃ q ∈ curQ, q ∉ unionQ := by
                    by_contra hnone; push Not at hnone
                    apply hnot_all
                    rw [List.all_eq_true]
                    intro q hq; simp [hnone q hq]
                  obtain ⟨q, hq_cur, hq_not⟩ := hex
                  refine ⟨q, hq_cur, fun r hr hqr => hq_not ((hunion_iff q).mpr ⟨r, hr, hqr⟩)⟩
            · have happ := encodeWordList_append_length curQ unionQ
              have hdec : (encodeWordList curQ).length ≤ 2 * (qs.getD t []).length + 1 :=
                encodeWordList_decodeWordList_length_le (qs.getD t [])
              omega
      rw [← hs_next] at hstep_inv
      rw [List.take_of_length_le (hinv_len _ _ hstep_inv)]
      exact ih _ (by omega) hstep_inv
  have hinit : ConjScanInv qs 0
      (pairWord [] (pairWord (unary (qs.length - 1)) (encodeWordList []))) :=
    ⟨false, qs.length - 1, [], rfl, by omega, (fun h => by cases h),
      (fun _ => ⟨rfl, by simp, fun _ _ h => by omega⟩), by simp⟩
  have hclamp_ev :
      ((WordProg.app (.app (.mulLen (.const (unary 8)) (.mulLen (.unaryLen .id) (.unaryLen .id)))
        (.mulLen (.const (unary 16)) (.unaryLen .id))) (.const (unary 32))).eval w).length = clamp := by
    simp only [WordProg.eval, List.length_append, unary_length, clamp]
  have hfin : ConjScanInv qs qs.length
      ((WordProg.iter (.lenList .id)
        (.app (.app (.mulLen (.const (unary 8)) (.mulLen (.unaryLen .id) (.unaryLen .id)))
          (.mulLen (.const (unary 16)) (.unaryLen .id))) (.const (unary 32)))
        (.pair (.const []) (.pair (.subLen (.lenList .id) (.const [true])) (.const (encodeWordList []))))
        stepP).eval w) := by
    rw [WordProg.eval, hclamp_ev]
    simp only [WordProg.eval, w, decodeWordList_encodeWordList, List.length_singleton,
      unary_length]
    exact hloop qs.length _ (Nat.le_refl _) (by simpa [Nat.sub_self] using hinit)
  obtain ⟨found, outIdx, unionQ, hacc, hout, hfoundT, hfoundF, _⟩ := hfin
  dsimp only
  have heval_out : conjScanL2RProg.eval w = unary outIdx := by
    change fstWord (sndWord ((WordProg.iter _ _ _ stepP).eval w)) = unary outIdx
    rw [hacc, sndWord_pairWord, fstWord_pairWord]
  rw [heval_out, unary_length]
  refine ⟨hout, ?_⟩
  cases found with
  | true => exact Or.inl (hfoundT rfl)
  | false =>
    obtain ⟨heq, _, hfresh⟩ := hfoundF rfl
    exact Or.inr ⟨heq, hfresh⟩

/-- **Homer–Longpré (1994) Unbounded Conjunctive Sparse Collapse (`SAT ≤_c^p SPARSE ⇒ SAT ∈ P`):**
uses the cumulative-union inclusion scan `conjScanL2RProg` over `B + 2` sorted frontier prefixes
to shrink the dyadic frontier at every depth to size `≤ B + 1`. -/
theorem hl94_conj_sparse_implies_sat_inP (S : Lang)
    (hS : IsSparse S) (hred : ReducesConj cnfSatLang S) :
    InP cnfSatLang := by
  have hleft : ReducesConj (leftSatLang false) S :=
    reducesConj_comp_reducesM (leftSatLang_reducesM_cnfSatLang false) hred
  obtain ⟨qP, _, _, hq_spec⟩ := hleft
  obtain ⟨sp, hsp⟩ := hS
  obtain ⟨Tq, hTq⟩ := qP.exists_clock
  let zLenPoly : PolyBound := (PolyBound.const 3).mul PolyBound.lin
  let mPoly : PolyBound := Tq.comp zLenPoly
  let bPoly : PolyBound := sp.comp mPoly
  -- `dyadic_frontier_sat_inP` invokes `pruneStepProg` whenever `ps.length > bPoly.eval cnfW.length + 1`,
  -- i.e. `ps.length ≥ B + 2`, so `tail = ps.drop 1` has length `≥ B + 1`!
  let mapBody : WordProg :=
    let nP : WordProg := .app (.unaryLen .fst) (.const [true])
    let loP : WordProg := .app .snd (.zeroLen (.subLen nP .snd))
    .comp qP (.pair .fst loP)
  let pruneStepProg : WordProg :=
    -- Map `ps` (all of `ps` starting from index 0: index 0 has `ps[0]`, indices `1..m-1` have `ps[t]`).
    -- Wait: run `conjScanL2RProg` on `ps.drop 1`? Better: run on `ps.drop 1` (length `≥ B + 1 ≥ 1`)?
    -- Running on `ps.drop 1` needs `length ≥ 2`; if `B = 0`, `ps.length ≥ 2` so `ps.drop 1` might have length 1.
    -- Running on `ps` directly (`ps.length ≥ B + 2 ≥ 2`): `Q_t` for `t = 0..m-1` corresponds to `ps[t]`!
    -- Wait: if `j + 1 < m` and `Q_{j+1} ⊆ Q_0 ∪ ... ∪ Q_j`, then if `cut = j` (so `t ≤ j` are TRUE and `j+1` is FALSE),
    -- every `q ∈ Q_0 ∪ ... ∪ Q_j` is in `S`, hence `Q_{j+1} ⊆ S`, contradicting `eval(j+1) = false`!
    -- So `j ≠ cut` directly on `ps` itself (starting from index `0`, no sentinel shift needed)!
    -- And if no subset occurs, `Q_1, ..., Q_{m-1}` contribute `m - 1 ≥ B + 1` distinct fresh queries,
    -- so at least one `t ∈ {1, ..., m-1}` has a query `∉ S`, hence `eval(t) = false`, so `cut < t ≤ m - 1`,
    -- hence `cut ≠ m - 1`! That works for EVERY `B ≥ 0` since `ps.length ≥ B + 2 ≥ 2`!
    .comp conjScanL2RProg (.comp (.mapList mapBody) (.pair .fst .snd))
  apply dyadic_frontier_sat_inP bPoly pruneStepProg
  intro cnfW d ps hd1 hdn hsort hps_gt
  set B := bPoly.eval cnfW.length
  set M := mPoly.eval cnfW.length
  set qs : List Word := ps.map fun p => qP.eval (pairWord cnfW (prefixLo (cnfW.length + 1) p))
  have hqs_len : qs.length = ps.length := List.length_map ..
  have hqs_ge2 : 2 ≤ qs.length := by omega
  have heval_step : pruneStepProg.eval (pairWord cnfW (encodeWordList ps)) =
      conjScanL2RProg.eval (encodeWordList qs) := by
    simp only [pruneStepProg, mapBody, WordProg.eval, fstWord_pairWord, sndWord_pairWord,
      decodeWordList_encodeWordList, List.length_append, unary_length, List.length_singleton,
      qs, prefixLo]
  have hspec := conjScanL2RProg_spec qs hqs_ge2
  dsimp only at hspec ⊢
  rw [heval_step]
  set j := (conjScanL2RProg.eval (encodeWordList qs)).length
  have hj_ps : j < ps.length := by omega
  refine ⟨hj_ps, fun αStar hα_len hα_sat hα_max => ?_⟩
  rw [List.getElem?_eq_getElem hj_ps]
  intro hsome
  have hcut_eq : ps[j]'hj_ps = αStar.take d := Option.some.inj hsome
  -- For every `t < ps.length`, `(decodeWordList qs[t]).all S = decide (t ≤ j)`.
  have hq_eval : ∀ t (ht : t < ps.length),
      (decodeWordList (qs.getD t [])).all S = decide (t ≤ j) ∧
      (∀ q ∈ decodeWordList (qs.getD t []), q.length ≤ M) := by
    intro t ht
    have ht_qs : t < qs.length := by omega
    have hget : qs.getD t [] = qP.eval (pairWord cnfW (prefixLo (cnfW.length + 1) (ps[t]'ht))) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht_qs, Option.getD_some]
      simp [qs]
    rw [hget]
    set p := ps[t]'ht
    have hp_len : p.length = d := hsort.1 p (List.getElem_mem ht)
    set z := pairWord cnfW (prefixLo (cnfW.length + 1) p)
    have hplo_l : (prefixLo (cnfW.length + 1) p).length = cnfW.length + 1 := prefixLo_length (by omega)
    have hz_len : z.length = 3 * cnfW.length + 2 := by
      dsimp only [z]; rw [pairWord_length, hplo_l]; omega
    refine ⟨?_, ?_⟩
    · rw [hq_spec z, leftSatLang_prefixLo_eq_decide cnfW p αStar d hp_len hdn hα_len hα_sat hα_max]
      congr 1; apply propext; rw [← hcut_eq]
      dsimp only [p]
      constructor
      · intro hle; by_contra hgt
        have := hsort.2 j t hj_ps ht (by omega); omega
      · intro hle
        rcases Nat.lt_or_eq_of_le hle with hlt | rfl
        · exact Nat.le_of_lt (hsort.2 t j ht hj_ps hlt)
        · exact Nat.le_refl _
    · intro q hq
      have h1 := decodeWordList_mem_length_le (qP.eval z) q hq
      have h2 : (qP.eval z).length ≤ Tq.eval z.length := (hTq z).2
      have h3 : z.length ≤ zLenPoly.eval cnfW.length := by
        simp only [zLenPoly, PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_lin]; omega
      have h4 : Tq.eval z.length ≤ Tq.eval (zLenPoly.eval cnfW.length) := Tq.mono h3
      have h5 : Tq.eval (zLenPoly.eval cnfW.length) ≤ mPoly.eval cnfW.length :=
        PolyBound.eval_comp_le Tq zLenPoly cnfW.length
      omega
  rcases hspec.2 with ⟨hj1_lt, hsub⟩ | ⟨hj_last, hfresh⟩
  · -- Case 1: `Q_{j+1} ⊆ Q_0 ∪ ... ∪ Q_j`, contradicting `eval(j+1) = false` while `eval(0..j) = true`!
    have hj1_ps : j + 1 < ps.length := by omega
    have hfalse : (decodeWordList (qs.getD (j + 1) [])).all S = false := by
      simpa using (hq_eval (j + 1) hj1_ps).1
    have htrue : (decodeWordList (qs.getD (j + 1) [])).all S = true := by
      rw [List.all_eq_true]
      intro q hq
      obtain ⟨t, ht_le, hqt⟩ := hsub q hq
      have ht_all : (decodeWordList (qs.getD t [])).all S = true := by
        simpa [ht_le] using (hq_eval t (by omega)).1
      exact List.all_eq_true.mp ht_all q hqt
    rw [htrue] at hfalse; cases hfalse
  · -- Case 2: `j = ps.length - 1` ⇒ every `t ∈ {1, ..., ps.length - 1}` has `eval(t) = true`,
    -- yielding `ps.length - 1 ≥ B + 1` pairwise-distinct fresh queries in `S` of length `≤ M`!
    have hpick : ∀ i : Fin (ps.length - 1),
        ∃ q ∈ decodeWordList (qs.getD (i.val + 1) []),
          ∀ r < i.val + 1, q ∉ decodeWordList (qs.getD r []) := fun i =>
      hfresh (i.val + 1) (by omega) (by omega)
    choose f hf_mem hf_fresh using hpick
    let wits : List Word := (List.finRange (ps.length - 1)).map f
    have hnd : wits.Nodup := by
      apply List.Nodup.map _ (List.nodup_finRange (ps.length - 1))
      intro a b hab
      by_contra hne
      have hne_val : a.val ≠ b.val := fun h => hne (Fin.ext h)
      rcases Nat.lt_or_gt_of_ne hne_val with hlt | hgt
      · exact hf_fresh b (a.val + 1) (by omega) (hab ▸ hf_mem a)
      · exact hf_fresh a (b.val + 1) (by omega) (hab.symm ▸ hf_mem b)
    have hprops : ∀ q ∈ wits, q.length ≤ M ∧ S q = true := by
      intro q hq
      rw [List.mem_map] at hq
      obtain ⟨i, _, rfl⟩ := hq
      have hi_lt : i.val + 1 < ps.length := by omega
      have hqev := hq_eval (i.val + 1) hi_lt
      have hall : (decodeWordList (qs.getD (i.val + 1) [])).all S = true := by
        simpa [show i.val + 1 ≤ j by omega] using hqev.1
      exact ⟨hqev.2 (f i) (hf_mem i), List.all_eq_true.mp hall (f i) (hf_mem i)⟩
    have hle := le_trans (hsp M wits hnd hprops) (PolyBound.eval_comp_le sp mPoly cnfW.length)
    have hleB : wits.length ≤ B := hle
    simp only [wits, List.length_map, List.length_finRange] at hleB
    omega

/-- `WordProg` reversing an encoded list of words `encodeWordList xs ↦ encodeWordList xs.reverse`. -/
def revListProg : WordProg :=
  let stepP : WordProg :=
    let idxP : WordProg := .subLen (.subLen (.lenList .fst) (.const [true])) (.comp .fst .snd)
    .consList (.nthList idxP .fst) (.comp .snd .snd)
  .iter (.lenList .id) (.unaryLen .id) (.const (encodeWordList [])) stepP

/-- Exact evaluation of `revListProg`. -/
@[simp] theorem revListProg_eval (xs : List Word) :
    revListProg.eval (encodeWordList xs) = encodeWordList xs.reverse := by
  set w := encodeWordList xs
  let stepP : WordProg :=
    .consList (.nthList (.subLen (.subLen (.lenList .fst) (.const [true])) (.comp .fst .snd)) .fst)
      (.comp .snd .snd)
  have hlen_rev : ∀ ys : List Word, (encodeWordList ys.reverse).length = (encodeWordList ys).length := by
    intro ys
    induction ys with
    | nil => rfl
    | cons a as ih =>
      rw [List.reverse_cons]
      have happ := encodeWordList_append_length as.reverse [a]
      simp only [encodeWordList_cons_length, encodeWordList_nil_length] at happ ⊢
      omega
  have hloop : ∀ (rem : Nat), rem ≤ xs.length →
      iterEval stepP.eval w w.length rem (encodeWordList (xs.take (xs.length - rem)).reverse) =
        encodeWordList xs.reverse := by
    intro rem
    induction rem with
    | zero =>
      intro _
      have htake : xs.take (xs.length - 0) = xs := by simp
      rw [htake]
      simp [iterEval, hlen_rev, w]
    | succ r ih =>
      intro hle
      simp only [iterEval]
      set t := xs.length - 1 - r
      have ht_lt : t < xs.length := by omega
      have hsub1 : xs.length - (r + 1) = t := by omega
      have hsub2 : xs.length - r = t + 1 := by omega
      rw [hsub1]
      have hstep : stepP.eval
          (pairWord w (pairWord (unary r) (encodeWordList (xs.take t).reverse))) =
          encodeWordList (xs.take (t + 1)).reverse := by
        have hget : xs.getD t [] = xs[t]'ht_lt := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht_lt, Option.getD_some]
        have htake_s : (xs.take (t + 1)).reverse = xs[t]'ht_lt :: (xs.take t).reverse := by
          rw [List.take_succ_eq_append_getElem ht_lt, List.reverse_append]; rfl
        simp only [stepP, WordProg.eval, w, fstWord_pairWord, sndWord_pairWord,
          decodeWordList_encodeWordList, unary_length, List.length_singleton, t, hget, htake_s]
      rw [hstep]
      have hle_w : (encodeWordList (xs.take (t + 1)).reverse).length ≤ w.length := by
        rw [hlen_rev]; exact encodeWordList_take_length_le xs (t + 1)
      rw [List.take_of_length_le hle_w, ← hsub2]
      exact ih (by omega)
  unfold revListProg
  dsimp only
  change iterEval stepP.eval w ((WordProg.unaryLen .id).eval w).length
    ((WordProg.lenList .id).eval w).length ((WordProg.const (encodeWordList [])).eval w) =
    encodeWordList xs.reverse
  simp only [WordProg.eval, w, decodeWordList_encodeWordList, unary_length]
  simpa [Nat.sub_self] using hloop xs.length (Nat.le_refl _)

/-- Dual cumulative-union scan `conjScanR2LProg`: reverses `qs`, runs `conjScanL2RProg`, and
maps `j'` to the strictly-cut-eliminating original index (`m - 2 - j'` when `j' + 1 < m`,
or `0` when `j' = m - 1`). -/
def conjScanR2LProg : WordProg :=
  let lenP : WordProg := .lenList .id
  let jRevP : WordProg := .comp conjScanL2RProg revListProg
  .ite (.lenLt (.app jRevP (.const [true])) lenP)
    (.subLen (.subLen lenP (.const [true, true])) jRevP)
    (.const [])

/-- **Homer–Longpré (1994) Dual Conjunctive Collapse (`UNSAT ≤_c^p SPARSE ⇒ SAT ∈ P`):**
reverses the monotone cut direction (since `¬Left(φ, p)` is `false` on `t ≤ cut` and `true`
on `t > cut`) and applies `conjScanR2LProg` over `B + 3` sorted frontier prefixes. -/
theorem hl94_unsat_conj_sparse_implies_sat_inP (S : Lang)
    (hS : IsSparse S) (hred : ReducesConj unsatLang S) :
    InP cnfSatLang := by
  obtain ⟨f, Tf, _, hf⟩ := leftSatLang_reducesM_cnfSatLang false
  obtain ⟨qP, _, _, hq_spec⟩ := hred
  let qLeft : WordProg := .comp qP f
  obtain ⟨Tq, hTq⟩ := qLeft.exists_clock
  obtain ⟨sp, hsp⟩ := hS
  have hqLeft_spec : ∀ z : Word, (decodeWordList (qLeft.eval z)).all S = !(leftSatLang false z) := by
    intro z
    simp only [qLeft, WordProg.eval, hq_spec, unsatLang, hf z]
  let zLenPoly : PolyBound := (PolyBound.const 3).mul PolyBound.lin
  let mPoly : PolyBound := Tq.comp zLenPoly
  let bPoly : PolyBound := sp.comp mPoly
  let capB : PolyBound := bPoly.add (PolyBound.const 1)
  let mapBody : WordProg :=
    let nP : WordProg := .app (.unaryLen .fst) (.const [true])
    let loP : WordProg := .app .snd (.zeroLen (.subLen nP .snd))
    .comp qLeft (.pair .fst loP)
  let pruneStepProg : WordProg :=
    .comp conjScanR2LProg (.comp (.mapList mapBody) (.pair .fst .snd))
  apply dyadic_frontier_sat_inP capB pruneStepProg
  intro cnfW d ps hd1 hdn hsort hps_gt
  set B := bPoly.eval cnfW.length
  set M := mPoly.eval cnfW.length
  have hB_le : B + 1 ≤ capB.eval cnfW.length := by
    have := PolyBound.eval_add_le bPoly (PolyBound.const 1) cnfW.length
    simp only [PolyBound.eval_const] at this
    exact this
  set qs : List Word := ps.map fun p => qLeft.eval (pairWord cnfW (prefixLo (cnfW.length + 1) p))
  have hqs_len : qs.length = ps.length := List.length_map ..
  have hrev_len : qs.reverse.length = ps.length := by simp [hqs_len]
  have hrev_ge2 : 2 ≤ qs.reverse.length := by omega
  set j' := (conjScanL2RProg.eval (encodeWordList qs.reverse)).length
  have hspec := conjScanL2RProg_spec qs.reverse hrev_ge2
  dsimp only at hspec
  have heval_step : (pruneStepProg.eval (pairWord cnfW (encodeWordList ps))).length =
      if j' + 1 < ps.length then ps.length - 2 - j' else 0 := by
    have hmap_ev : ((WordProg.comp (.mapList mapBody) (.pair .fst .snd)).eval
        (pairWord cnfW (encodeWordList ps))) = encodeWordList qs := by
      simp only [mapBody, WordProg.eval, fstWord_pairWord, sndWord_pairWord,
        decodeWordList_encodeWordList, List.length_append, unary_length, List.length_singleton,
        qs, prefixLo]
    have hstep_rw : pruneStepProg.eval (pairWord cnfW (encodeWordList ps)) =
        conjScanR2LProg.eval (encodeWordList qs) := by
      change conjScanR2LProg.eval
        (((WordProg.comp (.mapList mapBody) (.pair .fst .snd)).eval
          (pairWord cnfW (encodeWordList ps)))) = conjScanR2LProg.eval (encodeWordList qs)
      rw [hmap_ev]
    rw [hstep_rw]
    unfold conjScanR2LProg
    dsimp only
    rw [WordProg.eval]
    have hcond : wordToBool ((WordProg.lenLt
        (.app (.comp conjScanL2RProg revListProg) (.const [true])) (.lenList .id)).eval
        (encodeWordList qs)) = decide (j' + 1 < ps.length) := by
      simp only [WordProg.eval, revListProg_eval, decodeWordList_encodeWordList, hqs_len,
        List.length_append, List.length_singleton, unary_length, wordToBool_singleton, j']
    rw [hcond]
    by_cases hlt : j' + 1 < ps.length
    · simp only [hlt, decide_true, ↓reduceIte, WordProg.eval, revListProg_eval,
        decodeWordList_encodeWordList, hqs_len, List.length_cons, List.length_nil,
        unary_length, j']
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, WordProg.eval,
        List.length_nil]
  dsimp only
  rw [heval_step]
  set j := if j' + 1 < ps.length then ps.length - 2 - j' else 0
  have hj_ps : j < ps.length := by
    dsimp only [j]; split_ifs <;> omega
  refine ⟨hj_ps, fun αStar hα_len hα_sat hα_max => ?_⟩
  rw [List.getElem?_eq_getElem hj_ps]
  intro hsome
  have hcut_eq : ps[j]'hj_ps = αStar.take d := Option.some.inj hsome
  set cutRev := ps.length - 1 - j
  have hrev_eval : ∀ u (hu : u < ps.length),
      (decodeWordList (qs.reverse.getD u [])).all S = decide (u < cutRev) ∧
      (∀ q ∈ decodeWordList (qs.reverse.getD u []), q.length ≤ M) := by
    intro u hu
    have hu_r : u < qs.reverse.length := by omega
    set t := ps.length - 1 - u
    have ht : t < ps.length := by omega
    have hget_r : qs.reverse.getD u [] =
        qLeft.eval (pairWord cnfW (prefixLo (cnfW.length + 1) (ps[t]'ht))) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu_r, Option.getD_some,
        List.getElem_reverse]
      have hidx_eq : qs.length - 1 - u = t := by omega
      simp only [qs, List.getElem_map]
      have hpeq : ps[qs.length - 1 - u]'(by omega) = ps[t]'ht := by congr 1
      rw [hpeq]
    rw [hget_r]
    set p := ps[t]'ht
    have hp_len : p.length = d := hsort.1 p (List.getElem_mem ht)
    set z := pairWord cnfW (prefixLo (cnfW.length + 1) p)
    have hplo_l : (prefixLo (cnfW.length + 1) p).length = cnfW.length + 1 := prefixLo_length (by omega)
    have hz_len : z.length = 3 * cnfW.length + 2 := by
      dsimp only [z]; rw [pairWord_length, hplo_l]; omega
    refine ⟨?_, ?_⟩
    · rw [hqLeft_spec z, leftSatLang_prefixLo_eq_decide cnfW p αStar d hp_len hdn hα_len hα_sat hα_max]
      have hlt_iff : ¬ (toNatMSB p ≤ toNatMSB (αStar.take d)) ↔ u < cutRev := by
        rw [← hcut_eq]; dsimp only [p]
        constructor
        · intro hnot
          have hgt : toNatMSB (ps[j]'hj_ps) < toNatMSB (ps[t]'ht) := by omega
          by_contra hle
          have htj : t ≤ j := by omega
          rcases Nat.lt_or_eq_of_le htj with hlt | heq
          · have := hsort.2 t j ht hj_ps hlt; omega
          · have hpeq : ps[t]'ht = ps[j]'hj_ps := by congr 1
            rw [hpeq] at hgt; omega
        · intro hlt
          have hjt : j < t := by omega
          have := hsort.2 j t hj_ps ht hjt; omega
      by_cases hle : toNatMSB p ≤ toNatMSB (αStar.take d)
      · have hnu : ¬ (u < cutRev) := fun hu' => (hlt_iff.mpr hu') hle
        simp [hle, hnu]
      · have hu' : u < cutRev := hlt_iff.mp hle
        simp [hle, hu']
    · intro q hq
      have h1 := decodeWordList_mem_length_le (qLeft.eval z) q hq
      have h2 : (qLeft.eval z).length ≤ Tq.eval z.length := (hTq z).2
      have h3 : z.length ≤ zLenPoly.eval cnfW.length := by
        simp only [zLenPoly, PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_lin]; omega
      have h4 : Tq.eval z.length ≤ Tq.eval (zLenPoly.eval cnfW.length) := Tq.mono h3
      have h5 : Tq.eval (zLenPoly.eval cnfW.length) ≤ mPoly.eval cnfW.length :=
        PolyBound.eval_comp_le Tq zLenPoly cnfW.length
      omega
  rcases hspec.2 with ⟨hj1_lt, hsub⟩ | ⟨hj_last, hfresh⟩
  · have hlt_ps : j' + 1 < ps.length := by omega
    have hj_val : j = ps.length - 2 - j' := by simp [j, hlt_ps]
    have hcr : cutRev = j' + 1 := by omega
    have hfalse : (decodeWordList (qs.reverse.getD (j' + 1) [])).all S = false := by
      simpa [hcr] using (hrev_eval (j' + 1) hlt_ps).1
    have htrue : (decodeWordList (qs.reverse.getD (j' + 1) [])).all S = true := by
      rw [List.all_eq_true]
      intro q hq
      obtain ⟨t, ht_le, hqt⟩ := hsub q hq
      have ht_all : (decodeWordList (qs.reverse.getD t [])).all S = true := by
        simpa [hcr, show t < j' + 1 by omega] using (hrev_eval t (by omega)).1
      exact List.all_eq_true.mp ht_all q hqt
    rw [htrue] at hfalse; cases hfalse
  · have hnot_lt : ¬ (j' + 1 < ps.length) := by omega
    have hj_val : j = 0 := by simp [j, hnot_lt]
    have hcr : cutRev = ps.length - 1 := by omega
    have hpick : ∀ i : Fin (ps.length - 2),
        ∃ q ∈ decodeWordList (qs.reverse.getD (i.val + 1) []),
          ∀ r < i.val + 1, q ∉ decodeWordList (qs.reverse.getD r []) := fun i =>
      hfresh (i.val + 1) (by omega) (by omega)
    choose f hf_mem hf_fresh using hpick
    let wits : List Word := (List.finRange (ps.length - 2)).map f
    have hnd : wits.Nodup := by
      apply List.Nodup.map _ (List.nodup_finRange (ps.length - 2))
      intro a b hab
      by_contra hne
      have hne_val : a.val ≠ b.val := fun h => hne (Fin.ext h)
      rcases Nat.lt_or_gt_of_ne hne_val with hlt | hgt
      · exact hf_fresh b (a.val + 1) (by omega) (hab ▸ hf_mem a)
      · exact hf_fresh a (b.val + 1) (by omega) (hab.symm ▸ hf_mem b)
    have hprops : ∀ q ∈ wits, q.length ≤ M ∧ S q = true := by
      intro q hq
      rw [List.mem_map] at hq
      obtain ⟨i, _, rfl⟩ := hq
      have hi_lt : i.val + 1 < ps.length := by omega
      have hqev := hrev_eval (i.val + 1) hi_lt
      have hall : (decodeWordList (qs.reverse.getD (i.val + 1) [])).all S = true := by
        simpa [hcr, show i.val + 1 < ps.length - 1 by omega] using hqev.1
      exact ⟨hqev.2 (f i) (hf_mem i), List.all_eq_true.mp hall (f i) (hf_mem i)⟩
    have hle := le_trans (hsp M wits hnd hprops) (PolyBound.eval_comp_le sp mPoly cnfW.length)
    have hleB : wits.length ≤ B := hle
    simp only [wits, List.length_map, List.length_finRange] at hleB
    omega

/-- **Homer–Longpré (1994) Unbounded Disjunctive Co-Sparse Collapse (`SAT ≤_d^p co-SPARSE ⇒ SAT ∈ P`):**
direct dual corollary of `hl94_unsat_conj_sparse_implies_sat_inP` via `reducesDisj_iff_reducesConj_compl`. -/
theorem hl94_disj_cosparse_implies_sat_inP (S : Lang)
    (hS : IsCoSparse S) (hred : ReducesDisj cnfSatLang S) :
    InP cnfSatLang := by
  have hconj : ReducesConj unsatLang (fun w => !S w) :=
    (reducesDisj_iff_reducesConj_compl cnfSatLang S).mp hred
  exact hl94_unsat_conj_sparse_implies_sat_inP (fun w => !S w) hS hconj

end PNP.HL94
