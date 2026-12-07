/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Rat.BigOperators
import PNP.Ko88AlternatingOracleCircuitCore

/-!
# Ko (1988) Switching Lemma & Controlled `PSPACE`-Above-`k` Coding Core

This module builds the two core combinatorial engines required for Ker-I Ko's
*"Relativized polynomial time hierarchies having exactly `k` levels"*
(STOC 1988, pp. 245–253, `doi:10.1145/62212.62235`):

1. **Controlled `PSPACE`-above-`k` coding (Section 1):**
   Defines disjoint coding addresses `codeAddr` (tag bit `true`, strictly longer than the encoded
   query `q`), depth-`(k + 1)` top-`AND` coding trees `evalCodeTree`, global and prefix coding
   consistency (`CodingConsistent`, `PrefixCodingConsistent`), well-founded coding extensions
   (`extendCodingUpTo_consistent`), and the exact collapse implication
   `CodingConsistent k A → ∀ L, InPSPACE A L → InSigmaP (k + 1) A L`.
2. **Heterogeneous block-restriction spaces & exact counting bounds (Section 2):**
   Defines the heterogeneous block-restriction probability space `Omega m Q` and its padded
   extension `ExtOmega m Q` for arbitrary block sizes `m : Fin R → Nat`, proves the exact
   rational reciprocal-sum bound `∑_i (1 / m i : ℚ) ≤ 1 / 2 → |ExtOmega| ≤ 2 * |Omega|`, and
   proves the elementary binomial sub-block starvation bound `Starved(u).card * 2 ^ B ≤ |Omega|`.
3. **Razborov-encoding heterogeneous Switching Lemma (Section 3):**
   Defines canonical block decision trees (`cdtAux`), constructs an explicit injective Razborov
   encoding `Φ : Bad(F, s) × (Fin s → Fin (Q - 1)) ↪ ExtOmega m Q × (Fin s → Fin t × Bool × Bool)`
   with a verified left inverse `decodeRazborov`, and derives both the `t`-DNF and (via De Morgan
   duality) `t`-CNF heterogeneous block Switching Lemmas, together with `AltCircuit` depth-merging.
4. **Simultaneous single-round depth reduction (Section 4):**
   Defines `AltCircuit.subst`, `evalLayered`, and `LayeredFamily`, proves the exact equivalence
   `evalKoTree_eq_evalLayered`, and proves `simultaneous_reduction_round`: applying the
   heterogeneous Switching Lemma and deterministic sub-block thinning simultaneously to an
   `AltCircuit` and any disjoint-leaf family of layered alternating trees sharing bottom polarity
   `botPol`, reducing circuit depth and every tree's depth by `1` in a single round.
-/

set_option autoImplicit false

namespace PNP.Ko88

/-! ## Section 1: Disjoint `PSPACE` Coding Trees & `PSPACE^A ⊆ Σ_{k+1}^{P,A}` -/

/-- Disjoint oracle address for Ko's `PSPACE` coding tree of query `q` at witness tuple `zs`.
Starts with tag bit `true`, making every coding address syntactically disjoint from `diagAddr`. -/
def codeAddr (q : Word) (zs : List Word) : Word :=
  true :: pairWord q zs.flatten

/-- Exact word length of `codeAddr q zs` when `zs` follows the level-`(k + 1)` width schedule
`diagWidth 0 |q|, ..., diagWidth k |q|`. -/
def codeAddrLen (k u : Nat) : Nat :=
  1 + (2 * u + ((List.range (k + 1)).map (fun j => diagWidth j u)).sum + 1)

/-- Width schedule for a depth-`(k + 1)` coding tree at query length `u`. -/
def codeWidths (k u : Nat) : List Nat :=
  (List.range (k + 1)).map (fun j => diagWidth j u)

/-- Width schedule for a depth-`k` diagonalization tree at stage `n`. -/
def diagWidths (k n : Nat) : List Nat :=
  (List.range k).map (fun j => diagWidth j n)

/-- Every diagonalization address is strictly disjoint from every coding address. -/
theorem diagAddr_ne_codeAddr (n : Nat) (ys : List Word) (q : Word) (zs : List Word) :
    diagAddr n ys ≠ codeAddr q zs := by
  intro h; simp [diagAddr, codeAddr] at h

/-- `codeAddrLen k u` is strictly greater than `u` for every `k` and `u`. -/
theorem codeAddrLen_gt (k u : Nat) : u < codeAddrLen k u := by
  unfold codeAddrLen; omega

/-- `codeAddrLen k` is strictly monotone in the query length `u`. -/
theorem codeAddrLen_strictMono (k : Nat) {u₁ u₂ : Nat} (h : u₁ < u₂) :
    codeAddrLen k u₁ < codeAddrLen k u₂ := by
  unfold codeAddrLen
  have hsum : ((List.range (k + 1)).map (fun j => diagWidth j u₁)).sum ≤
      ((List.range (k + 1)).map (fun j => diagWidth j u₂)).sum := by
    have haux : ∀ l : List Nat,
        (l.map (fun j => diagWidth j u₁)).sum ≤ (l.map (fun j => diagWidth j u₂)).sum := by
      intro l
      induction l with
      | nil => simp
      | cons a as ih =>
        simp only [List.map_cons, List.sum_cons]
        have hm : diagWidth a u₁ ≤ diagWidth a u₂ := Nat.mul_le_mul_left _ (by omega); omega
    exact haux (List.range (k + 1))
  omega

/-- Exact length of `diagAddr n ys` when `ys` has widths `diagWidths k n`. -/
theorem diagAddr_length {k n : Nat} {ys : List Word}
    (hys : ys.map List.length = diagWidths k n) :
    (diagAddr n ys).length = diagAddrLen k n := by
  have hflat : ys.flatten.length = (diagWidths k n).sum := by
    rw [List.length_flatten, hys]
  simp only [diagAddr, diagAddrLen, diagWidths, List.length_append, List.length_cons,
    List.length_replicate, List.length_nil] at hflat ⊢
  omega

/-- Exact length of `codeAddr q zs` when `zs` has widths `codeWidths k q.length`. -/
theorem codeAddr_length {k : Nat} {q : Word} {zs : List Word}
    (hzs : zs.map List.length = codeWidths k q.length) :
    (codeAddr q zs).length = codeAddrLen k q.length := by
  have hflat : zs.flatten.length = (codeWidths k q.length).sum := by
    rw [List.length_flatten, hzs]
  simp only [codeAddr, codeAddrLen, codeWidths, List.length_cons, pairWord_length] at hflat ⊢; omega

/-- `codeAddr` is injective across `(q, zs)` for fixed-width tuples `zs`. -/
theorem codeAddr_injective {k : Nat} {q₁ q₂ : Word} {zs₁ zs₂ : List Word}
    (h₁ : zs₁.map List.length = codeWidths k q₁.length)
    (h₂ : zs₂.map List.length = codeWidths k q₂.length)
    (heq : codeAddr q₁ zs₁ = codeAddr q₂ zs₂) : q₁ = q₂ ∧ zs₁ = zs₂ := by
  have hp : pairWord q₁ zs₁.flatten = pairWord q₂ zs₂.flatten := (List.cons.inj heq).2
  obtain ⟨hq, hflat⟩ := pairWord_injective hp; subst hq
  exact ⟨rfl, flatten_injective_of_lengths h₁ h₂ hflat⟩

/-- Evaluates Ko's depth-`(k + 1)` top-`AND` (`Π_{k+1}`) coding tree for query `q` under `A`. -/
def evalCodeTree (k : Nat) (A : Oracle) (q : Word) : Bool :=
  evalKoTree (codeWidths k q.length) false (fun zs => A (codeAddr q zs)) []

/-- Helper: `evalKoTree` depends only on `leaf` on tuples matching the exact width schedule. -/
theorem evalKoTree_congr (ws : List Nat) (pol : Bool) (leaf₁ leaf₂ : List Word → Bool)
    (acc : List Word)
    (h : ∀ ys : List Word, ys.map List.length = ws → leaf₁ (acc ++ ys) = leaf₂ (acc ++ ys)) :
    evalKoTree ws pol leaf₁ acc = evalKoTree ws pol leaf₂ acc := by
  induction ws generalizing pol acc with
  | nil =>
    simpa [evalKoTree] using h [] rfl
  | cons w ws ih =>
    cases pol with
    | true =>
      simp only [evalKoTree]
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, mem_wordsOfLen_iff]
      apply exists_congr; intro y; apply and_congr_right; intro hy
      rw [ih false (acc ++ [y]) (fun ys hys => by
        simpa [List.append_assoc] using h (y :: ys) (by simp [hy, hys]))]
    | false =>
      simp only [evalKoTree]
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true, mem_wordsOfLen_iff]
      apply forall_congr'; intro y; apply imp_congr_right; intro hy
      rw [ih true (acc ++ [y]) (fun ys hys => by
        simpa [List.append_assoc] using h (y :: ys) (by simp [hy, hys]))]

/-- `evalCodeTree k A q` depends only on oracle answers at addresses `codeAddr q zs` of exact
length `codeAddrLen k q.length`. -/
theorem evalCodeTree_congr {k : Nat} {A B : Oracle} {q : Word}
    (hAB : ∀ zs : List Word, zs.map List.length = codeWidths k q.length →
      A (codeAddr q zs) = B (codeAddr q zs)) :
    evalCodeTree k A q = evalCodeTree k B q := by
  unfold evalCodeTree
  apply evalKoTree_congr
  intro zs hzs
  simpa using hAB zs hzs

/-- `evalCodeTree k A q` is unchanged when `A` and `B` agree on all words of length
`codeAddrLen k q.length`. -/
theorem evalCodeTree_congr_len {k : Nat} {A B : Oracle} {q : Word}
    (hAB : ∀ w : Word, w.length = codeAddrLen k q.length → A w = B w) :
    evalCodeTree k A q = evalCodeTree k B q :=
  evalCodeTree_congr (fun zs hzs => hAB (codeAddr q zs) (codeAddr_length hzs))

/-- `evalKoTree` on `diagWidths k n` depends only on `A` at words of length `diagAddrLen k n`. -/
theorem evalDiagTree_congr_len {k n : Nat} {A B : Oracle}
    (hAB : ∀ w : Word, w.length = diagAddrLen k n → A w = B w) :
    evalKoTree (diagWidths k n) true (fun ys => A (diagAddr n ys)) [] =
      evalKoTree (diagWidths k n) true (fun ys => B (diagAddr n ys)) [] := by
  apply evalKoTree_congr
  intro ys hys
  simpa using hAB (diagAddr n ys) (diagAddr_length hys)

/-- Sum of `diagWidth j u` for `j < m` is `(2 ^ (m + 1) - 2) * u ≤ 2 ^ (m + 1) * u`. -/
theorem sum_diagWidths_le (m u : Nat) :
    ((List.range m).map (fun j => diagWidth j u)).sum ≤ 2 ^ (m + 1) * u := by
  induction m with
  | zero => simp
  | succ m ihm =>
    rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.sum_append,
      List.sum_cons, List.sum_nil, Nat.add_zero]
    have hpow : 2 ^ (m + 2) * u = 2 ^ (m + 1) * u + 2 ^ (m + 1) * u := by
      rw [pow_succ']; ring
    have hd : diagWidth m u = 2 ^ (m + 1) * u := rfl; rw [hd, hpow]; omega

/-- Lower bound `diagAddrLen k n ≥ 2 * n` for every `k ≥ 1`. -/
theorem diagAddrLen_ge_two_mul {k : Nat} (hk : 1 ≤ k) (n : Nat) :
    2 * n ≤ diagAddrLen k n := by
  unfold diagAddrLen
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [List.range_succ_eq_map, List.map_cons, List.sum_cons]; unfold diagWidth
  omega

/-- Global Ko coding consistency: every query `q`'s depth-`(k + 1)` coding tree equals
`univPSPACE A q`. -/
def CodingConsistent (k : Nat) (A : Oracle) : Prop :=
  ∀ q : Word, evalCodeTree k A q = univPSPACE A q

/-- Prefix coding consistency up to oracle word length `L`: every query `q` whose coding slice
lives at length `≤ L` satisfies `evalCodeTree k A q = univPSPACE A q`. -/
def PrefixCodingConsistent (k : Nat) (A : Oracle) (L : Nat) : Prop :=
  ∀ q : Word, codeAddrLen k q.length ≤ L → evalCodeTree k A q = univPSPACE A q

/-- Unconditional upper bound: `evalCodeTree k A` lies in `Π_{k+1}^{P,A}` for every `k` and `A`. -/
theorem evalCodeTree_mem_piP_succ (k : Nat) (A : Oracle) :
    InPiP (k + 1) A (evalCodeTree k A) := by
  let slices : List WordProg :=
    (List.range (k + 1)).map (fun j => .takeLen (.repUnary (2 ^ (j + 1)) (.arg 0)) (.arg (j + 1)))
  let addrProg : WordProg :=
    .append (.const [true]) (.pair (.arg 0) (appendProgList slices))
  let codeProg : WordProg := .query addrProg
  let codeBound : PolyBound := PolyBound.linear (2 ^ (k + 3)) (k + 20)
  refine ⟨⟨codeProg, codeBound⟩, fun q => ?_⟩
  set t := codeBound.eval q.length
  have ht_ge : 2 ^ (k + 3) * q.length + (k + 20) ≤ t := PolyBound.linear_ge _ _ q.length
  have hsum_le : (codeWidths k q.length).sum ≤ 2 ^ (k + 2) * q.length :=
    sum_diagWidths_le (k + 1) q.length
  have hwidths_le : ∀ w ∈ codeWidths k q.length, w ≤ t := by
    intro w hw; simp only [codeWidths, List.mem_map, List.mem_range] at hw
    rcases hw with ⟨j, hj, rfl⟩; unfold diagWidth
    have hpow : 2 ^ (j + 1) ≤ 2 ^ (k + 3) := Nat.pow_le_pow_right (by omega) (by omega); nlinarith
  unfold evalCodeTree OracleMachine.acceptsAlt
  rw [evalKoTree_iff_evalQuant t (fun zs => A (codeAddr q zs)) (codeWidths k q.length) false []
    hwidths_le]
  simp only [codeWidths, List.length_map, List.length_range, List.nil_append]
  apply evalQuant_congr t (k + 1) false []
  intro zs hzs _; simp only [List.nil_append]
  let ws := codeWidths k q.length
  let zs' := List.zipWith (fun w y => y.take w) ws zs
  have hzs'_len : zs'.length = k + 1 := by simp [zs', ws, codeWidths, hzs]
  have hflat_len : zs'.flatten.length ≤ 2 ^ (k + 2) * q.length := by
    have hsum_flat : ∀ (l : List Word) (us : List Nat),
        (List.zipWith (fun w y => y.take w) us l).flatten.length ≤ us.sum := by
      intro l us
      induction us generalizing l with
      | nil => simp
      | cons u us ihus =>
        cases l with
        | nil => simp
        | cons a as =>
          simp only [List.zipWith_cons_cons, List.flatten_cons, List.length_append, List.sum_cons]
          exact Nat.add_le_add (List.length_take_le u a) (ihus as)
    exact le_trans (hsum_flat zs ws) hsum_le
  have haddr_len : (codeAddr q zs').length ≤ t := by
    have hlen : (codeAddr q zs').length = 2 * q.length + zs'.flatten.length + 2 := by
      simp only [codeAddr, List.length_cons, pairWord_length]
    have hpow : 2 ^ (k + 3) = 2 ^ (k + 2) + 2 ^ (k + 2) := by rw [pow_succ']; ring
    have hge2 : 2 ≤ 2 ^ (k + 2) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have hmul : (2 ^ (k + 2) + 2) * q.length ≤ 2 ^ (k + 3) * q.length :=
      Nat.mul_le_mul_right q.length (by omega)
    nlinarith
  obtain ⟨f, hfeq⟩ : ∃ f, t = f + k + 12 := ⟨t - (k + 12), by omega⟩
  have happ : evalProgFuel A t (f + k + 9) (appendProgList slices) (q :: zs) = some zs'.flatten := by
    apply eval_appendProgList A t slices zs' (f + k + 9) (q :: zs)
      (by simp [slices, hzs'_len])
      (fun i hi g hg => by
        have hik : i < k + 1 := by simp [slices] at hi; exact hi
        obtain ⟨g0, rfl⟩ : ∃ g0, g = g0 + 3 := ⟨g - 3, by omega⟩
        simp only [slices, List.getElem_map, List.getElem_range, evalProgFuel, List.getD_cons_zero,
          Option.map_some, List.length_replicate, List.getD_cons_succ]
        congr 1
        have hi_zs' : i < zs'.length := by omega
        have hi_zs : i < zs.length := by omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_zs, Option.getD_some,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_zs', Option.getD_some]
        simp only [zs', ws, codeWidths, List.getElem_zipWith, List.getElem_map, List.getElem_range,
          diagWidth])
      (by simp [slices]; omega)
  have haddr_eval : evalProgFuel A t (f + k + 11) addrProg (q :: zs) = some (codeAddr q zs') := by
    dsimp only [addrProg]; simp only [evalProgFuel, List.getD_cons_zero]
    rw [happ]; rfl
  conv_rhs => unfold evalProgBool
  dsimp only [codeProg]
  rw [show evalProgFuel A t t _ (q :: zs) = evalProgFuel A t ((f + k + 11) + 1) _ (q :: zs) by
    exact congrArg (fun n => evalProgFuel A t n _ (q :: zs)) (by omega : t = (f + k + 11) + 1)]
  simp only [evalProgFuel, haddr_eval, haddr_len, ↓reduceIte]
  have hbool : ∀ b : Bool, b = match some (if b = true then [true] else []) with
      | some (_ :: _) => true | _ => false := fun b => by cases b <;> rfl
  exact hbool _

/-- Polynomial-time many-one reduction from any `L ∈ PSPACE^A` to `univPSPACE A`:
every `L ∈ InPSPACE A` agrees with `univPSPACE A (q x)` for a `WordProg`-computable query `q x`. -/
theorem inPSPACE_reduces_to_univPSPACE (A : Oracle) (L : Word → Bool) (hL : InPSPACE A L) :
    ∃ (M : OracleMachine) (eWord : Word),
      ∀ x : Word,
        let s := M.bound.eval x.length
        L x = univPSPACE A (pairWord eWord (pairWord x (List.replicate s false))) := by
  rcases hL with ⟨M, hM⟩
  let clampedProg : WordProg := .clamped (.polyUnary M.bound (.arg 0)) M.prog
  let eWord : Word := natToMinBits (encodeWordProg clampedProg)
  refine ⟨M, eWord, fun x => ?_⟩
  dsimp only; rw [hM x]
  set s := M.bound.eval x.length
  set q := pairWord eWord (pairWord x (List.replicate s false))
  have hq_len : s + 3 ≤ q.length := by
    dsimp only [q]; rw [pairWord_length, pairWord_length, List.length_replicate]
    have he : 1 ≤ eWord.length := by simp [eWord, natToMinBits]
    omega
  have hunp : unpairWord q = (eWord, pairWord x (List.replicate s false)) := unpairWord_pairWord _ _
  have hunp2 : unpairWord (pairWord x (List.replicate s false)) = (x, List.replicate s false) :=
    unpairWord_pairWord _ _
  have hdec : decodeWordProg (bitsToNat eWord) = clampedProg := by
    simp [eWord, bitsToNat_natToMinBits, decodeWordProg_encodeWordProg]
  unfold univPSPACE; simp only [hunp, hunp2, hdec, List.length_replicate]
  have hsim : ∀ (d : Nat) (pol : Bool) (bits : Word),
      evalAltBits A s s M.prog x d pol bits =
        evalAltBits A q.length q.length clampedProg x d pol bits := by
    intro d
    induction d with
    | zero =>
      intro pol bits; simp only [evalAltBits]
      conv_rhs => unfold evalProgBool
      rw [evalProgFuel_clamped_poly A q.length q.length M.bound M.prog x [bits]
        (by omega) (by omega)]
      cases evalProgBool A s s M.prog [x, bits] <;> rfl
    | succ d ihd =>
      intro pol bits
      cases pol with
      | true => simp only [evalAltBits, ihd false]
      | false => simp only [evalAltBits, ihd true]
  exact hsim s true []

/-- **Coding-to-Collapse Theorem (`codingConsistent_implies_pspace_subset_piP_succ`):**
If `A` satisfies `CodingConsistent k A`, then `PSPACE^A ⊆ Π_{k+1}^{P,A}` (and hence also
`PSPACE^A ⊆ Σ_{k+1}^{P,A}` by complement closure of `PSPACE^A`). -/
theorem codingConsistent_implies_pspace_subset_piP_succ {k : Nat} {A : Oracle}
    (hcod : CodingConsistent k A) (L : Word → Bool) (hL : InPSPACE A L) :
    InPiP (k + 1) A L := by
  obtain ⟨M, eWord, hred⟩ := inPSPACE_reduces_to_univPSPACE A L hL
  obtain ⟨U, hU⟩ := evalCodeTree_mem_piP_succ k A
  let zeroPad : WordProg :=
    .iter (.polyUnary M.bound (.arg 0)) (.const []) (.append (.const [false]) (.arg 0))
  let qProg : WordProg := .pair (.const eWord) (.pair (.arg 0) zeroPad)
  let qLenBound : PolyBound :=
    (PolyBound.const (2 * eWord.length + 4)).add ((PolyBound.linear 2 2).add M.bound)
  let simBound : PolyBound := (U.bound.comp qLenBound).add (M.bound.add (PolyBound.const 24))
  let simArgs : List WordProg :=
    qProg :: (List.range (k + 1)).map (fun i =>
      .takeLen (.polyUnary U.bound qProg) (.arg (i + 1)))
  let simProg : WordProg :=
    .mapArgs simArgs (.clamped (.polyUnary U.bound (.arg 0)) U.prog)
  refine ⟨⟨simProg, simBound⟩, fun x => ?_⟩
  set s := M.bound.eval x.length
  set q := pairWord eWord (pairWord x (List.replicate s false))
  set u := U.bound.eval q.length
  set W := simBound.eval x.length
  have hq_le : q.length ≤ qLenBound.eval x.length := by
    have h1 := PolyBound.add_ge_sum (PolyBound.const (2 * eWord.length + 4))
      ((PolyBound.linear 2 2).add M.bound) x.length
    have h2 := PolyBound.add_ge_sum (PolyBound.linear 2 2) M.bound x.length
    have h3 := PolyBound.linear_ge 2 2 x.length
    have hc : (PolyBound.const (2 * eWord.length + 4)).eval x.length =
        2 * (2 * eWord.length + 4) := by
      simp [PolyBound.const, PolyBound.eval]; omega
    dsimp only [q, qLenBound, s] at h1 h2 h3 ⊢; rw [pairWord_length, pairWord_length, List.length_replicate]
    omega
  have hu_le : u ≤ (U.bound.comp qLenBound).eval x.length :=
    le_trans (U.bound.mono hq_le) (PolyBound.comp_ge U.bound qLenBound x.length)
  have hW_ge : u + s + 16 ≤ W := by
    have h1 := PolyBound.add_ge_sum (U.bound.comp qLenBound)
      (M.bound.add (PolyBound.const 24)) x.length
    have h2 := PolyBound.add_ge_sum M.bound (PolyBound.const 24) x.length
    have hc : (PolyBound.const 24).eval x.length = 48 := by simp [PolyBound.const, PolyBound.eval]
    dsimp only [W, simBound, s] at h1 h2 ⊢; omega
  have hzero : ∀ (env : List Word) (f : Nat), env.getD 0 [] = x → s + 4 ≤ f →
      evalProgFuel A W f zeroPad env = some (List.replicate s false) := by
    intro env f h0 hf
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 3 := ⟨f - 3, by omega⟩
    have hloop : ∀ (rem g : Nat) (acc : Word), rem + 2 ≤ g →
        evalProgFuel.loop A W env (.append (.const [false]) (.arg 0)) rem g acc =
          some (List.replicate rem false ++ acc) := by
      intro rem
      induction rem with
      | zero =>
        intro g acc _; simp [evalProgFuel.loop]
      | succ rem ih =>
        intro g acc hg
        obtain ⟨g', rfl⟩ : ∃ g', g = g' + 3 := ⟨g - 3, by omega⟩
        simp only [evalProgFuel.loop, evalProgFuel, List.getD_cons_zero, List.singleton_append]
        rw [ih (g' + 2) (false :: acc) (by omega)]; simp [List.replicate_succ']
    dsimp only [zeroPad]; simp only [evalProgFuel, h0, Option.map_some, List.length_replicate, s]
    have hl := hloop s (f' + 2) [] (by omega)
    simpa [List.append_nil] using hl
  have hqProg : ∀ (env : List Word) (f : Nat), env.getD 0 [] = x → s + 6 ≤ f →
      evalProgFuel A W f qProg env = some q := by
    intro env f h0 hf
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 2 := ⟨f - 2, by omega⟩
    have hz := hzero env f' h0 (by omega)
    have ha0 : evalProgFuel A W (f' + 1) (.arg 0) env = some x := by
      simp only [evalProgFuel, h0]
    have ha0' : evalProgFuel A W f' (.arg 0) env = some x := by
      obtain ⟨f'', rfl⟩ : ∃ f'', f' = f'' + 1 := ⟨f' - 1, by omega⟩; simp only [evalProgFuel, h0]
    dsimp only [qProg]; simp only [evalProgFuel, ha0', hz, q]
  rw [hred x, ← hcod q, hU q]; unfold OracleMachine.acceptsAlt
  dsimp only
  rw [show evalQuant (U.bound.eval q.length) (fun ys =>
      evalProgBool A (U.bound.eval q.length) (U.bound.eval q.length) U.prog (q :: ys)) (k + 1) false [] ↔
      evalQuant W (fun ys => evalProgBool A u u U.prog (q :: ys.map (·.take u))) (k + 1) false [] by
    simpa [List.map_nil, u] using
      (evalQuant_take_prefix (by omega : u ≤ W)
        (fun ys => evalProgBool A u u U.prog (q :: ys)) (k + 1) false []).symm]
  apply evalQuant_congr W (k + 1) false []
  intro ys hys _; simp only [List.nil_append]
  obtain ⟨f, hfeq⟩ : ∃ f, W = f + u + s + 12 := ⟨W - (u + s + 12), by omega⟩
  have hargs : evalProgList (fun p => evalProgFuel A W (f + u + s + 11) p (x :: ys)) simArgs =
      some (q :: ys.map (·.take u)) := by
    dsimp only [simArgs]; simp only [evalProgList]
    rw [hqProg (x :: ys) (f + u + s + 11) rfl (by omega)]
    have hr := evalProgList_range_map (fun p => evalProgFuel A W (f + u + s + 11) p (x :: ys))
      (fun i => WordProg.takeLen (.polyUnary U.bound qProg) (.arg (i + 1)))
      (fun i => (ys.getD i []).take u) (k + 1) (by
        intro i _
        have hqp := hqProg (x :: ys) (f + u + s + 9) rfl (by omega)
        simp only [evalProgFuel, List.getD_cons_succ, hqp, Option.map_some, List.length_replicate, u])
    rw [hr, range_map_getD_eq_take ys (·.take u) (k + 1) (by omega), ← hys, List.take_length]
  have hcl := evalProgFuel_clamped_poly A W (f + u + s + 11) U.bound U.prog q
    (ys.map (·.take u)) (by omega) (by omega)
  dsimp only [simProg]
  conv_rhs => unfold evalProgBool
  rw [show evalProgFuel A W W _ (x :: ys) = evalProgFuel A W (f + u + s + 12) _ (x :: ys) by
    exact congrArg (fun n => evalProgFuel A W n _ (x :: ys)) hfeq]
  rw [evalProgFuel_mapArgs, hargs]; dsimp only
  rw [hcl]
  cases evalProgBool A u u U.prog (q :: ys.map (·.take u)) <;> rfl

/-- **Coding-to-`Σ_{k+1}` Collapse Theorem (`codingConsistent_implies_pspace_subset_sigmaP_succ`):**
If `A` satisfies `CodingConsistent k A`, then `PSPACE^A ⊆ Σ_{k+1}^{P,A}` and
`Σ_{k+1}^{P,A} = Π_{k+1}^{P,A} = PH^A = PSPACE^A`. -/
theorem codingConsistent_implies_pspace_subset_sigmaP_succ {k : Nat} {A : Oracle}
    (hcod : CodingConsistent k A) (L : Word → Bool) (hL : InPSPACE A L) :
    InSigmaP (k + 1) A L := by
  have hpi := codingConsistent_implies_pspace_subset_piP_succ hcod (fun x => !L x)
    (inPSPACE_compl A L hL)
  exact (inSigmaP_iff_compl_inPiP (k + 1) A L).mpr hpi

/-- Decides whether a word `w` is an exact coding-slice address `codeAddr q zs` for query `q`
with flattened witness length `(codeWidths k q.length).sum`. -/
def isCodeSliceWord (k : Nat) (q w : Word) : Bool :=
  match w with
  | true :: rest =>
    let (q', flat) := unpairWord rest
    decide (rest = pairWord q' flat ∧ q' = q ∧ flat.length = (codeWidths k q.length).sum)
  | _ => false

/-- Every `codeAddr q zs` with widths `codeWidths k q.length` satisfies `isCodeSliceWord`. -/
theorem isCodeSliceWord_codeAddr {k : Nat} {q : Word} {zs : List Word}
    (hzs : zs.map List.length = codeWidths k q.length) :
    isCodeSliceWord k q (codeAddr q zs) = true := by
  unfold isCodeSliceWord codeAddr
  simp only [unpairWord_pairWord, List.length_flatten, hzs, and_self, decide_true]

/-- Any word satisfying `isCodeSliceWord k q w = true` has exact length `codeAddrLen k q.length`
and leading bit `true`. -/
theorem isCodeSliceWord_props {k : Nat} {q w : Word} (h : isCodeSliceWord k q w = true) :
    w.length = codeAddrLen k q.length ∧ w.head? = some true ∧
      ∀ q', q' ≠ q → isCodeSliceWord k q' w = false := by
  cases w with
  | nil => simp [isCodeSliceWord] at h
  | cons bit rest =>
    cases bit with
    | false => simp [isCodeSliceWord] at h
    | true =>
      unfold isCodeSliceWord at h; simp only [decide_eq_true_eq] at h
      rcases h with ⟨hpair, hq, hflat⟩
      refine ⟨?_, rfl, fun q' hne => ?_⟩
      · have hlen : rest.length = 2 * q.length + (codeWidths k q.length).sum + 1 := by
          rw [hpair, pairWord_length, hq, hflat]
        simp only [List.length_cons, hlen, codeAddrLen, codeWidths]; omega
      · unfold isCodeSliceWord
        simp only [decide_eq_false_iff_not]
        intro ⟨_, hq', _⟩; exact hne (hq'.symm.trans hq)

/-- Sets a single coding tree `codeTree q` to constant Boolean value `b` by updating only words
satisfying `isCodeSliceWord k q w`. -/
def setCodeSliceConst (k : Nat) (q : Word) (b : Bool) (A : Oracle) : Oracle :=
  fun w => if isCodeSliceWord k q w then b else A w

/-- `setCodeSliceConst` makes `evalCodeTree k _ q` evaluate to `b`. -/
theorem evalCodeTree_setCodeSliceConst (k : Nat) (q : Word) (b : Bool) (A : Oracle) :
    evalCodeTree k (setCodeSliceConst k q b A) q = b := by
  have hconst : ∀ (ws : List Nat) (pol : Bool) (acc : List Word),
      evalKoTree ws pol (fun _ => b) acc = b := by
    intro ws
    induction ws with
    | nil => intro pol acc; rfl
    | cons w ws ih =>
      intro pol acc
      have hpos : 0 < (wordsOfLen w).length := by
        rw [wordsOfLen_length]; exact Nat.one_le_pow w 2 (by omega)
      cases pol with
      | true =>
        simp only [evalKoTree, ih false]
        cases b with
        | true =>
          rw [List.any_eq_true]
          rcases List.exists_mem_of_length_pos hpos with ⟨y, hy⟩; exact ⟨y, hy, rfl⟩
        | false =>
          rw [List.any_eq_false]
          intro _ _; exact Bool.false_ne_true
      | false =>
        simp only [evalKoTree, ih true]
        cases b with
        | true =>
          rw [List.all_eq_true]
          intro _ _; rfl
        | false =>
          rw [List.all_eq_false]
          rcases List.exists_mem_of_length_pos hpos with ⟨y, hy⟩; exact ⟨y, hy, Bool.false_ne_true⟩
  rw [evalCodeTree_congr (B := fun _ => b) (fun zs hzs => by
    unfold setCodeSliceConst
    rw [isCodeSliceWord_codeAddr hzs]; rfl)]
  exact hconst (codeWidths k q.length) false []

/-- `setCodeSliceConst k q b A` leaves every word with `isCodeSliceWord k q w = false` untouched. -/
theorem setCodeSliceConst_eq_of_false {k : Nat} {q : Word} {b : Bool} {A : Oracle} {w : Word}
    (h : isCodeSliceWord k q w = false) : setCodeSliceConst k q b A w = A w := by
  simp [setCodeSliceConst, h]

/-- `setCodeSliceConst k q b A` leaves every word of length `≠ codeAddrLen k q.length` untouched. -/
theorem setCodeSliceConst_eq_of_len_ne {k : Nat} {q : Word} {b : Bool} {A : Oracle} {w : Word}
    (h : w.length ≠ codeAddrLen k q.length) : setCodeSliceConst k q b A w = A w := by
  apply setCodeSliceConst_eq_of_false
  cases hc : isCodeSliceWord k q w with
  | false => rfl
  | true => exact absurd (isCodeSliceWord_props hc).1 h

/-- Extends an oracle `A` across a list of queries `qs` by setting `codeTree q` to
`univPSPACE A q` whenever `L_keep < codeAddrLen k q.length`. -/
noncomputable def extendCodingList (k L_keep : Nat) : List Word → Oracle → Oracle
  | [], A => A
  | q :: qs, A =>
    let A' := if L_keep < codeAddrLen k q.length
              then setCodeSliceConst k q (univPSPACE A q) A
              else A
    extendCodingList k L_keep qs A'

/-- `extendCodingList` preserves every word `w` with `w.length ≤ L_keep`, every `false`-prefixed
word, and every `isCodeSliceWord k q' w` for `q' ∉ qs`. -/
theorem extendCodingList_preserves (k L_keep : Nat) :
    ∀ (qs : List Word) (A : Oracle) (w : Word),
      (w.length ≤ L_keep ∨ w.head? ≠ some true ∨ ∀ q ∈ qs, isCodeSliceWord k q w = false) →
      extendCodingList k L_keep qs A w = A w
  | [], _, _, _ => rfl
  | q :: qs, A, w, h => by
    simp only [extendCodingList]
    have hstep : (if L_keep < codeAddrLen k q.length
        then setCodeSliceConst k q (univPSPACE A q) A else A) w = A w := by
      split_ifs with hlt
      · rcases h with hlen | hhd | hnot
        · exact setCodeSliceConst_eq_of_len_ne (by omega)
        · apply setCodeSliceConst_eq_of_false
          cases hc : isCodeSliceWord k q w with
          | false => rfl
          | true => exact absurd (isCodeSliceWord_props hc).2.1 hhd
        · exact setCodeSliceConst_eq_of_false (hnot q (List.mem_cons_self ..))
      · rfl
    have hrec : extendCodingList k L_keep qs
        (if L_keep < codeAddrLen k q.length
          then setCodeSliceConst k q (univPSPACE A q) A else A) w =
        (if L_keep < codeAddrLen k q.length
          then setCodeSliceConst k q (univPSPACE A q) A else A) w := by
      apply extendCodingList_preserves k L_keep qs
      rcases h with hlen | hhd | hnot
      · exact Or.inl hlen
      · exact Or.inr (Or.inl hhd)
      · exact Or.inr (Or.inr fun q' hq' => hnot q' (List.mem_cons_of_mem q hq'))
    rw [hrec, hstep]

/-- Extends coding consistency layer by layer for all queries of length `< U`, preserving all
words of length `≤ L_keep` and all `false`-prefixed words. -/
noncomputable def extendCodingUpTo (k L_keep : Nat) : Nat → Oracle → Oracle
  | 0, A => A
  | U + 1, A => extendCodingList k L_keep (wordsOfLen U) (extendCodingUpTo k L_keep U A)

/-- `extendCodingUpTo` preserves every word `w` with `w.length ≤ L_keep`, every `false`-prefixed
word, and every `codeAddr q zs` with `U ≤ q.length`. -/
theorem extendCodingUpTo_preserves (k L_keep : Nat) :
    ∀ (U : Nat) (A : Oracle) (w : Word),
      (w.length ≤ L_keep ∨ w.head? ≠ some true ∨
        ∀ q : Word, q.length < U → isCodeSliceWord k q w = false) →
      extendCodingUpTo k L_keep U A w = A w
  | 0, _, _, _ => rfl
  | U + 1, A, w, h => by
    simp only [extendCodingUpTo]
    have h1 : extendCodingList k L_keep (wordsOfLen U) (extendCodingUpTo k L_keep U A) w =
        extendCodingUpTo k L_keep U A w := by
      apply extendCodingList_preserves
      rcases h with hlen | hhd | hnot
      · exact Or.inl hlen
      · exact Or.inr (Or.inl hhd)
      · exact Or.inr (Or.inr fun q hq => hnot q (by rw [mem_wordsOfLen_iff] at hq; omega))
    rw [h1]
    apply extendCodingUpTo_preserves k L_keep U A w
    rcases h with hlen | hhd | hnot
    · exact Or.inl hlen
    · exact Or.inr (Or.inl hhd)
    · exact Or.inr (Or.inr fun q hq => hnot q (by omega))

/-- **Well-Founded Coding Extension Theorem (`extendCodingUpTo_consistent`):**
If `A` is already prefix-coding-consistent up to `L_keep`, then `A' := extendCodingUpTo k L_keep U A`
satisfies `evalCodeTree k A' q = univPSPACE A' q` for EVERY `q` with `q.length < U` (as well as
every `q` with `codeAddrLen k q.length ≤ L_keep`). -/
theorem extendCodingUpTo_consistent (k L_keep : Nat) :
    ∀ (U : Nat) (A : Oracle),
      PrefixCodingConsistent k A L_keep →
      (∀ q : Word, q.length < U ∨ codeAddrLen k q.length ≤ L_keep →
        evalCodeTree k (extendCodingUpTo k L_keep U A) q =
          univPSPACE (extendCodingUpTo k L_keep U A) q)
  | 0, A, hpre => fun q hq => by
    rcases hq with hlt | hle
    · omega
    · exact hpre q hle
  | U + 1, A, hpre => by
    set A0 := extendCodingUpTo k L_keep U A
    have hA0 : ∀ q : Word, q.length < U ∨ codeAddrLen k q.length ≤ L_keep →
        evalCodeTree k A0 q = univPSPACE A0 q :=
      extendCodingUpTo_consistent k L_keep U A hpre
    -- Helper: `extendCodingList` over any `qs ⊆ wordsOfLen U` never alters words of length `≤ U`,
    -- and sets every `q ∈ qs` with `L_keep < codeAddrLen k U` to `univPSPACE A0 q`.
    have hlist : ∀ (qs : List Word) (B : Oracle),
        (∀ q ∈ qs, q.length = U) →
        qs.Nodup →
        (∀ w : Word, w.length ≤ U → B w = A0 w) →
        (∀ w : Word, w.length ≤ U → extendCodingList k L_keep qs B w = A0 w) ∧
        (∀ q ∈ qs, L_keep < codeAddrLen k U →
          evalCodeTree k (extendCodingList k L_keep qs B) q = univPSPACE A0 q) ∧
        (∀ q : Word, q ∉ qs →
          evalCodeTree k (extendCodingList k L_keep qs B) q = evalCodeTree k B q) := by
      intro qs
      induction qs with
      | nil =>
        intro B _ _ hB; exact ⟨hB, by simp, fun _ _ => rfl⟩
      | cons q₀ qs ih =>
        intro B hlen hnd hB; simp only [List.nodup_cons] at hnd
        have hq₀ : q₀.length = U := hlen q₀ (List.mem_cons_self ..)
        let B₁ := if L_keep < codeAddrLen k q₀.length
                  then setCodeSliceConst k q₀ (univPSPACE B q₀) B else B
        have hB₁_le : ∀ w : Word, w.length ≤ U → B₁ w = A0 w := by
          intro w hw; dsimp only [B₁]
          split_ifs with hlt
          · rw [setCodeSliceConst_eq_of_len_ne (by
              have hgt := codeAddrLen_gt k q₀.length; omega)]
            exact hB w hw
          · exact hB w hw
        have hrec := ih B₁ (fun q hq => hlen q (List.mem_cons_of_mem q₀ hq)) hnd.2 hB₁_le
        refine ⟨hrec.1, fun q hq hlt => ?_, fun q hq => ?_⟩
        · simp only [List.mem_cons] at hq
          rcases hq with rfl | hmem
          · rw [extendCodingList, hrec.2.2 q hnd.1]
            dsimp only [B₁]; simp only [hq₀, hlt, ↓reduceIte, evalCodeTree_setCodeSliceConst]
            exact univPSPACE_depends_only_le (fun w hw => hB w (by omega))
          · exact hrec.2.1 q hmem hlt
        · simp only [List.mem_cons, not_or] at hq
          rw [extendCodingList, hrec.2.2 q hq.2]; dsimp only [B₁]
          split_ifs with hlt
          · apply evalCodeTree_congr
            intro zs hzs
            apply setCodeSliceConst_eq_of_false
            exact (isCodeSliceWord_props (isCodeSliceWord_codeAddr hzs)).2.2 q₀ (Ne.symm hq.1)
          · rfl
    have hnodup : ∀ m : Nat, (wordsOfLen m).Nodup := by
      intro m
      induction m with
      | zero => simp [wordsOfLen]
      | succ m ihm =>
        simp only [wordsOfLen, List.nodup_append]
        refine ⟨ihm.map (fun _ _ h => (List.cons.inj h).2),
          ihm.map (fun _ _ h => (List.cons.inj h).2), ?_⟩
        intro a ha b hb hab; simp only [List.mem_map] at ha hb
        rcases ha with ⟨_, _, rfl⟩
        rcases hb with ⟨_, _, rfl⟩
        simp at hab
    have hmain := hlist (wordsOfLen U) A0 (fun q hq => (mem_wordsOfLen_iff U q).mp hq)
      (hnodup U) (fun _ _ => rfl)
    intro q hq; simp only [extendCodingUpTo]
    by_cases hUeq : q.length = U
    · by_cases hlt : L_keep < codeAddrLen k U
      · rw [hmain.2.1 q ((mem_wordsOfLen_iff U q).mpr hUeq) hlt]
        exact (univPSPACE_depends_only_le (fun w hw => hmain.1 w (by omega))).symm
      · have hle : codeAddrLen k q.length ≤ L_keep := by rw [hUeq]; omega
        rw [evalCodeTree_congr_len (fun w hw => extendCodingList_preserves k L_keep _ A0 w
          (Or.inl (by omega)))]
        rw [hA0 q (Or.inr hle)]; exact (univPSPACE_depends_only_le (fun w hw => hmain.1 w (by omega))).symm
    · have hprev : q.length < U ∨ codeAddrLen k q.length ≤ L_keep := by
        rcases hq with h1 | h2
        · exact Or.inl (by omega)
        · exact Or.inr h2
      have hqnot : q ∉ wordsOfLen U := by
        rw [mem_wordsOfLen_iff]; exact hUeq
      rw [hmain.2.2 q hqnot, hA0 q hprev]
      by_cases hqle : q.length ≤ U
      · exact (univPSPACE_depends_only_le (fun w hw => hmain.1 w (by omega))).symm
      · have hkle : codeAddrLen k q.length ≤ L_keep := by
          rcases hprev with h1 | h2
          · omega
          · exact h2
        have hgt := codeAddrLen_gt k q.length
        exact (univPSPACE_depends_only_le (fun w hw =>
          extendCodingList_preserves k L_keep _ A0 w (Or.inl (by omega)))).symm

/-! ## Section 2: Heterogeneous Block Restrictions & Exact Counting Bounds -/

/-- State of block `i` (size `mi`) in the heterogeneous block-restriction space `Ω`:
either `star j` (keeps variable `j` free and pads all `k ≠ j` with `!botPol`), or `kill j c`
(fixes variable `j` to `botPol` — killing the bottom gate to the parent gate's identity — and
pads all `k ≠ j` with `!botPol`, tagged with a colour `c : Fin (Q - 1)`). -/
inductive BlockState (mi Q : Nat) where
  -- Keeps variable `j` live (`none`), sets all `k ≠ j` to `!botPol`.
  | star (j : Fin mi)
  -- Sets variable `j` to `botPol`, sets all `k ≠ j` to `!botPol`, with colour `c`.
  | kill (j : Fin mi) (c : Fin (Q - 1))
  deriving DecidableEq

/-- Extended block state in `Ω_ext`: adds `pad c` (sets ALL variables in block `i` to `!botPol`)
so that every live literal `(i, j, pos)` can be satisfied by a strict monotone extension of
`star j` during the Razborov encoding. -/
inductive ExtBlockState (mi Q : Nat) where
  -- Keeps variable `j` live (`none`), sets all `k ≠ j` to `!botPol`.
  | star (j : Fin mi)
  -- Sets variable `j` to `botPol`, sets all `k ≠ j` to `!botPol`, with colour `c`.
  | kill (j : Fin mi) (c : Fin (Q - 1))
  -- Sets every variable in the block to `!botPol`, with colour `c`.
  | pad (c : Fin (Q - 1))
  deriving DecidableEq

/-- Embedding `BlockState mi Q → ExtBlockState mi Q`. -/
def BlockState.toExt {mi Q : Nat} : BlockState mi Q → ExtBlockState mi Q
  | .star j => .star j
  | .kill j c => .kill j c

/-- Partial assignment induced by an `ExtBlockState` on `Fin mi` for bottom gate polarity `botPol`.
The padding value (identity of the bottom gate) is `!botPol`; the killing value (identity of the
parent gate) is `botPol`. -/
def ExtBlockState.eval (botPol : Bool) {mi Q : Nat} : ExtBlockState mi Q → Fin mi → Option Bool
  | .star j, k => if k = j then none else some (!botPol)
  | .kill j _, k => if k = j then some botPol else some (!botPol)
  | .pad _, _ => some (!botPol)

/-- Sets the live variable `j` to concrete Boolean value `b` inside `ExtBlockState`, preserving
all other variables at `!botPol` and embedding colour `c : Fin (Q - 1)`. -/
def ExtBlockState.setBit (botPol : Bool) {mi Q : Nat} (b : Bool) (j : Fin mi) (c : Fin (Q - 1)) :
    ExtBlockState mi Q :=
  if b == botPol then .kill j c else .pad c

/-- `ExtBlockState.setBit` evaluates to `some b` on `j` and `some (!botPol)` on `k ≠ j`. -/
theorem ExtBlockState.eval_setBit (botPol : Bool) {mi Q : Nat} (b : Bool) (j k : Fin mi)
    (c : Fin (Q - 1)) :
    (ExtBlockState.setBit botPol b j c).eval botPol k =
      if k = j then some b else some (!botPol) := by
  unfold setBit
  cases botPol <;> cases b <;> simp [eval]

/-- Extracts the colour `c : Fin (Q - 1)` from `ExtBlockState.setBit`. -/
def ExtBlockState.getColor {mi Q : Nat} : ExtBlockState mi Q → Option (Fin (Q - 1))
  | .star _ => none
  | .kill _ c => some c
  | .pad c => some c

/-- `getColor` recovers the exact colour stored by `setBit`. -/
theorem ExtBlockState.getColor_setBit (botPol : Bool) {mi Q : Nat} (b : Bool) (j : Fin mi)
    (c : Fin (Q - 1)) :
    (ExtBlockState.setBit botPol b j c).getColor = some c := by
  unfold setBit
  split_ifs <;> rfl

/-- Explicit equivalence `BlockState mi Q ≃ Fin mi ⊕ (Fin mi × Fin (Q - 1))`. -/
def BlockState.equivSum (mi Q : Nat) : BlockState mi Q ≃ Fin mi ⊕ (Fin mi × Fin (Q - 1)) where
  toFun
    | .star j => Sum.inl j
    | .kill j c => Sum.inr (j, c)
  invFun
    | Sum.inl j => .star j
    | Sum.inr (j, c) => .kill j c
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | ⟨_, _⟩ <;> rfl

/-- Explicit equivalence `ExtBlockState mi Q ≃ Fin mi ⊕ (Fin mi × Fin (Q - 1)) ⊕ Fin (Q - 1)`. -/
def ExtBlockState.equivSum (mi Q : Nat) :
    ExtBlockState mi Q ≃ Fin mi ⊕ ((Fin mi × Fin (Q - 1)) ⊕ Fin (Q - 1)) where
  toFun
    | .star j => Sum.inl j
    | .kill j c => Sum.inr (Sum.inl (j, c))
    | .pad c => Sum.inr (Sum.inr c)
  invFun
    | Sum.inl j => .star j
    | Sum.inr (Sum.inl (j, c)) => .kill j c
    | Sum.inr (Sum.inr c) => .pad c
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | ⟨⟨_, _⟩ | _⟩ <;> rfl

instance instFintypeBlockState (mi Q : Nat) : Fintype (BlockState mi Q) :=
  Fintype.ofEquiv _ (BlockState.equivSum mi Q).symm

instance instFintypeExtBlockState (mi Q : Nat) : Fintype (ExtBlockState mi Q) :=
  Fintype.ofEquiv _ (ExtBlockState.equivSum mi Q).symm

/-- Exact cardinality of `BlockState mi Q` is `mi * Q` whenever `1 ≤ Q`. -/
theorem card_blockState (mi Q : Nat) (hQ : 1 ≤ Q) :
    Fintype.card (BlockState mi Q) = mi * Q := by
  rw [Fintype.card_congr (BlockState.equivSum mi Q)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  have h : mi + mi * (Q - 1) = mi * (1 + (Q - 1)) := by ring
  rw [h, show 1 + (Q - 1) = Q by omega]

/-- Exact cardinality of `ExtBlockState mi Q` is `mi * Q + (Q - 1)` whenever `1 ≤ Q`. -/
theorem card_extBlockState (mi Q : Nat) (hQ : 1 ≤ Q) :
    Fintype.card (ExtBlockState mi Q) = mi * Q + (Q - 1) := by
  rw [Fintype.card_congr (ExtBlockState.equivSum mi Q)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  have h : mi + (mi * (Q - 1) + (Q - 1)) = mi * (1 + (Q - 1)) + (Q - 1) := by ring
  rw [h, show 1 + (Q - 1) = Q by omega]

/-- Variable universe `(i : Fin R) × Fin (m i)` for `R` heterogeneous blocks. -/
abbrev BlockVar {R : Nat} (m : Fin R → Nat) := (i : Fin R) × Fin (m i)

/-- Heterogeneous block-restriction sample space `Ω`. -/
abbrev Omega {R : Nat} (m : Fin R → Nat) (Q : Nat) := (i : Fin R) → BlockState (m i) Q

/-- Extended heterogeneous block-restriction space `Ω_ext`. -/
abbrev ExtOmega {R : Nat} (m : Fin R → Nat) (Q : Nat) := (i : Fin R) → ExtBlockState (m i) Q

/-- Exact cardinality of `Omega m Q` is `∏ i, m i * Q`. -/
theorem card_omega {R : Nat} (m : Fin R → Nat) {Q : Nat} (hQ : 1 ≤ Q) :
    Fintype.card (Omega m Q) = ∏ i : Fin R, (m i * Q) := by
  simp only [Fintype.card_pi, card_blockState _ Q hQ]

/-- Exact cardinality of `ExtOmega m Q` is `∏ i, (m i * Q + (Q - 1))`. -/
theorem card_extOmega {R : Nat} (m : Fin R → Nat) {Q : Nat} (hQ : 1 ≤ Q) :
    Fintype.card (ExtOmega m Q) = ∏ i : Fin R, (m i * Q + (Q - 1)) := by
  simp only [Fintype.card_pi, card_extBlockState _ Q hQ]

/-- Helper: sum of a list of nonnegative rationals is nonnegative. -/
theorem list_rat_sum_nonneg : ∀ (l : List ℚ), (∀ x ∈ l, (0 : ℚ) ≤ x) → (0 : ℚ) ≤ l.sum
  | [], _ => le_refl 0
  | x :: xs, hx => by
    simp only [List.sum_cons]
    have h1 := hx x (List.mem_cons_self ..)
    have h2 := list_rat_sum_nonneg xs (fun y hy => hx y (List.mem_cons_of_mem x hy)); linarith

/-- Helper: product of a list of nonnegative rationals is nonnegative. -/
theorem list_rat_prod_nonneg : ∀ (l : List ℚ), (∀ x ∈ l, (0 : ℚ) ≤ x) → (0 : ℚ) ≤ l.prod
  | [], _ => by norm_num
  | x :: xs, hx => by
    simp only [List.prod_cons]; exact mul_nonneg (hx x (List.mem_cons_self ..))
      (list_rat_prod_nonneg xs (fun y hy => hx y (List.mem_cons_of_mem x hy)))

/-- Elementary rational product inequality: for any list of nonnegative rationals `l`,
`(∏_{x ∈ l} (1 + x)) * (1 - ∑_{x ∈ l} x) ≤ 1`. -/
theorem prod_one_add_mul_one_sub_sum_le_one :
    ∀ (l : List ℚ), (∀ x ∈ l, (0 : ℚ) ≤ x) →
      (l.map (fun x => 1 + x)).prod * (1 - l.sum) ≤ 1
  | [], _ => by simp
  | x :: xs, hx => by
    have hx0 : 0 ≤ x := hx x (List.mem_cons_self ..)
    have hxs : ∀ y ∈ xs, (0 : ℚ) ≤ y := fun y hy => hx y (List.mem_cons_of_mem x hy)
    have ih := prod_one_add_mul_one_sub_sum_le_one xs hxs
    have hsum_nn : 0 ≤ xs.sum := list_rat_sum_nonneg xs hxs
    have hprod_nn : 0 ≤ (xs.map (fun y => 1 + y)).prod :=
      list_rat_prod_nonneg _ (fun y hy => by
        simp only [List.mem_map] at hy
        rcases hy with ⟨z, hz, rfl⟩
        linarith [hxs z hz])
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    have hstep : (1 + x) * (1 - (x + xs.sum)) ≤ 1 - xs.sum := by nlinarith
    have hmul : (xs.map (fun y => 1 + y)).prod * ((1 + x) * (1 - (x + xs.sum))) ≤
        (xs.map (fun y => 1 + y)).prod * (1 - xs.sum) :=
      mul_le_mul_of_nonneg_left hstep hprod_nn
    linarith

/-- **Heterogeneous Extended-Space Cardinality Bound (`card_extOmega_le_two_mul`):**
Whenever `∑ i : Fin R, (1 : ℚ) / m i ≤ 1 / 2` (with `m i ≥ 1` and `Q ≥ 1`), the extended
block-restriction space `ExtOmega m Q` has size at most `2 * Fintype.card (Omega m Q)`. -/
theorem card_extOmega_le_two_mul {R : Nat} (m : Fin R → Nat) (hm : ∀ i, 1 ≤ m i)
    {Q : Nat} (hQ : 1 ≤ Q)
    (hsum : ∑ i : Fin R, ((1 : ℚ) / (m i : ℚ)) ≤ (1 : ℚ) / 2) :
    Fintype.card (ExtOmega m Q) ≤ 2 * Fintype.card (Omega m Q) := by
  rw [card_extOmega m hQ, card_omega m hQ]
  suffices hq : ((∏ i : Fin R, (m i * Q + (Q - 1)) : Nat) : ℚ) ≤
      (2 : ℚ) * ((∏ i : Fin R, (m i * Q) : Nat) : ℚ) by
    exact_mod_cast hq
  have hcast_prod : ∀ f : Fin R → Nat, ((∏ i : Fin R, f i : Nat) : ℚ) = ∏ i : Fin R, (f i : ℚ) := by
    intro f; exact map_prod (Nat.castRingHom ℚ) f Finset.univ
  rw [hcast_prod, hcast_prod]
  have hcast : ∀ i : Fin R,
      ((m i * Q + (Q - 1) : Nat) : ℚ) = (m i : ℚ) * (Q : ℚ) + ((Q - 1 : Nat) : ℚ) := by
    intro i; push_cast; rfl
  have hcast2 : ∀ i : Fin R, ((m i * Q : Nat) : ℚ) = (m i : ℚ) * (Q : ℚ) := by
    intro i; push_cast; rfl
  simp_rw [hcast, hcast2]
  have hpos : ∀ i : Fin R, (0 : ℚ) < (m i : ℚ) * (Q : ℚ) := by
    intro i
    have h1 : (0 : ℚ) < (m i : ℚ) := by exact_mod_cast hm i
    have h2 : (0 : ℚ) < (Q : ℚ) := by exact_mod_cast hQ
    exact mul_pos h1 h2
  have hfactor : ∀ i : Fin R,
      ((m i : ℚ) * (Q : ℚ) + ((Q - 1 : Nat) : ℚ)) =
        ((m i : ℚ) * (Q : ℚ)) * (1 + ((Q - 1 : Nat) : ℚ) / ((m i : ℚ) * (Q : ℚ))) := by
    intro i
    have hne : (m i : ℚ) * (Q : ℚ) ≠ 0 := ne_of_gt (hpos i); rw [mul_add, mul_one, mul_div_cancel₀ _ hne]
  simp_rw [hfactor]
  rw [Finset.prod_mul_distrib]
  have hfinset_prod_nn : ∀ (s : Finset (Fin R)) (f : Fin R → ℚ),
      (∀ i ∈ s, (0 : ℚ) ≤ f i) → (0 : ℚ) ≤ ∏ i ∈ s, f i := by
    intro s f hf
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.prod_cons]; exact mul_nonneg (hf a (Finset.mem_cons_self a s))
        (ih (fun i hi => hf i (Finset.mem_cons_of_mem hi)))
  have hfinset_prod_le : ∀ (s : Finset (Fin R)) (f g : Fin R → ℚ),
      (∀ i ∈ s, (0 : ℚ) ≤ f i) → (∀ i ∈ s, f i ≤ g i) →
      ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
    intro s f g hf hfg
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.prod_cons, Finset.prod_cons]
      have ha_nn : 0 ≤ f a := hf a (Finset.mem_cons_self a s)
      have ha_le : f a ≤ g a := hfg a (Finset.mem_cons_self a s)
      have hs_nn : 0 ≤ ∏ i ∈ s, f i := hfinset_prod_nn s f (fun i hi => hf i (Finset.mem_cons_of_mem hi))
      have hs_le : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
        ih (fun i hi => hf i (Finset.mem_cons_of_mem hi))
          (fun i hi => hfg i (Finset.mem_cons_of_mem hi))
      have hg_nn : 0 ≤ g a := le_trans ha_nn ha_le; nlinarith
  have hprod_pos : (0 : ℚ) ≤ ∏ i : Fin R, ((m i : ℚ) * (Q : ℚ)) :=
    hfinset_prod_nn Finset.univ _ (fun i _ => le_of_lt (hpos i))
  have hratio_le : ∀ i : Fin R,
      ((Q - 1 : Nat) : ℚ) / ((m i : ℚ) * (Q : ℚ)) ≤ (1 : ℚ) / (m i : ℚ) := by
    intro i
    have hm_pos : (0 : ℚ) < (m i : ℚ) := by exact_mod_cast hm i
    have hQ_pos : (0 : ℚ) < (Q : ℚ) := by exact_mod_cast hQ
    have hQm1 : ((Q - 1 : Nat) : ℚ) ≤ (Q : ℚ) := by exact_mod_cast Nat.sub_le Q 1
    rw [div_le_div_iff₀ (mul_pos hm_pos hQ_pos) hm_pos]; nlinarith
  have hprod_le : ∏ i : Fin R, (1 + ((Q - 1 : Nat) : ℚ) / ((m i : ℚ) * (Q : ℚ))) ≤
      ∏ i : Fin R, (1 + (1 : ℚ) / (m i : ℚ)) :=
    hfinset_prod_le Finset.univ _ _
      (fun i _ => by
        have hnn : (0 : ℚ) ≤ ((Q - 1 : Nat) : ℚ) / ((m i : ℚ) * (Q : ℚ)) :=
          div_nonneg (Nat.cast_nonneg _) (le_of_lt (hpos i))
        linarith)
      (fun i _ => by linarith [hratio_le i])
  have hlist_bound : ∏ i : Fin R, (1 + (1 : ℚ) / (m i : ℚ)) ≤ 2 := by
    let l : List ℚ := (List.finRange R).map (fun i => (1 : ℚ) / (m i : ℚ))
    have hl_nn : ∀ x ∈ l, (0 : ℚ) ≤ x := by
      intro x hx; simp only [l, List.mem_map] at hx
      rcases hx with ⟨i, _, rfl⟩; exact div_nonneg (by norm_num) (Nat.cast_nonneg _)
    have hfin_univ : (Finset.univ : Finset (Fin R)) = (List.finRange R).toFinset := by
      ext i; simp
    have hsum_nodup : ∀ (xs : List (Fin R)) (f : Fin R → ℚ), xs.Nodup →
        (xs.map f).sum = ∑ i ∈ xs.toFinset, f i := by
      intro xs f hnd
      induction xs with
      | nil => simp
      | cons a as ih =>
        simp only [List.nodup_cons] at hnd
        have ha : a ∉ as.toFinset := by simpa [List.mem_toFinset] using hnd.1
        rw [List.map_cons, List.sum_cons, List.toFinset_cons, Finset.sum_insert ha, ih hnd.2]
    have hprod_nodup : ∀ (xs : List (Fin R)) (f : Fin R → ℚ), xs.Nodup →
        (xs.map f).prod = ∏ i ∈ xs.toFinset, f i := by
      intro xs f hnd
      induction xs with
      | nil => simp
      | cons a as ih =>
        simp only [List.nodup_cons] at hnd
        have ha : a ∉ as.toFinset := by simpa [List.mem_toFinset] using hnd.1
        rw [List.map_cons, List.prod_cons, List.toFinset_cons, Finset.prod_insert ha, ih hnd.2]
    have hlsum : l.sum = ∑ i : Fin R, (1 : ℚ) / (m i : ℚ) := by
      dsimp only [l]; rw [hsum_nodup _ _ (List.nodup_finRange R), ← hfin_univ]
    have hlprod : (l.map (fun x => 1 + x)).prod = ∏ i : Fin R, (1 + (1 : ℚ) / (m i : ℚ)) := by
      dsimp only [l]; rw [List.map_map]
      exact (hprod_nodup _ _ (List.nodup_finRange R)).trans (by rw [← hfin_univ]; rfl)
    have hmain := prod_one_add_mul_one_sub_sum_le_one l hl_nn; rw [hlprod, hlsum] at hmain
    have hhalf : (1 : ℚ) / 2 ≤ 1 - ∑ i : Fin R, (1 : ℚ) / (m i : ℚ) := by linarith
    have hpn : (0 : ℚ) ≤ ∏ i : Fin R, (1 + (1 : ℚ) / (m i : ℚ)) :=
      hfinset_prod_nn Finset.univ _ (fun i _ => by
        have : (0 : ℚ) ≤ (1 : ℚ) / (m i : ℚ) := div_nonneg (by norm_num) (Nat.cast_nonneg _)
        linarith)
    nlinarith
  have hle2 : ∏ i : Fin R, (1 + ((Q - 1 : Nat) : ℚ) / ((m i : ℚ) * (Q : ℚ))) ≤ 2 :=
    le_trans hprod_le hlist_bound
  nlinarith

/-- Elementary `Nat` Bernoulli inequality: `a ^ n + n * a ^ (n - 1) ≤ (a + 1) ^ n` for `n ≥ 1`. -/
theorem bernoulli_nat (a : Nat) :
    ∀ n : Nat, 1 ≤ n → a ^ n + n * a ^ (n - 1) ≤ (a + 1) ^ n
  | 0, h => by omega
  | 1, _ => by simp
  | n + 2, _ => by
    have ih := bernoulli_nat a (n + 1) (by omega)
    have hstep : (a + 1) ^ (n + 2) = (a + 1) * (a + 1) ^ (n + 1) := pow_succ' (a + 1) (n + 1)
    have h1 : (a + 1) * (a ^ (n + 1) + (n + 1) * a ^ n) ≤ (a + 1) * (a + 1) ^ (n + 1) :=
      Nat.mul_le_mul_left (a + 1) ih
    have ha2 : a ^ (n + 2) = a * a ^ (n + 1) := pow_succ' a (n + 1)
    have ha1 : a ^ (n + 1) = a * a ^ n := pow_succ' a n
    have hmul_eq : (a + 1) * (a ^ (n + 1) + (n + 1) * a ^ n) =
        a * a ^ (n + 1) + a ^ (n + 1) + (n + 1) * (a * a ^ n) + (n + 1) * a ^ n := by ring
    rw [← ha2, ← ha1] at hmul_eq
    have h2 : (n + 2) * a ^ (n + 1) = (n + 1) * a ^ (n + 1) + a ^ (n + 1) := by ring
    have hexp : a ^ (n + 2) + (n + 2) * a ^ (n + 1) ≤
        (a + 1) * (a ^ (n + 1) + (n + 1) * a ^ n) := by
      rw [hmul_eq, h2]; omega
    simpa [hstep] using le_trans hexp h1

/-- Elementary `Nat` exponential decay lemma: `2 * (Q - 1) ^ Q ≤ Q ^ Q` for every `Q ≥ 1`. -/
theorem two_mul_pred_pow_le_pow {Q : Nat} (hQ : 1 ≤ Q) : 2 * (Q - 1) ^ Q ≤ Q ^ Q := by
  obtain ⟨a, rfl⟩ : ∃ a, Q = a + 1 := ⟨Q - 1, by omega⟩
  have hb := bernoulli_nat a (a + 1) (by omega)
  have ha : a ^ (a + 1) = a * a ^ a := pow_succ' a a
  have hmul : (a + 1) * a ^ a = a * a ^ a + a ^ a := by ring
  rw [← ha] at hmul
  simp only [Nat.add_sub_cancel] at hb ⊢; omega

/-- Boosted `Nat` decay lemma: `2 ^ B * (Q - 1) ^ (Q * B) ≤ Q ^ (Q * B)` for `Q ≥ 1`. -/
theorem two_pow_mul_pred_pow_le {Q B : Nat} (hQ : 1 ≤ Q) :
    2 ^ B * (Q - 1) ^ (Q * B) ≤ Q ^ (Q * B) := by
  rw [pow_mul, pow_mul, ← mul_pow]; exact Nat.pow_le_pow_left (two_mul_pred_pow_le_pow hQ) B

/-- Predicate asserting that block `i` in `ω` is a `.star` state. -/
def BlockState.isStar {mi Q : Nat} : BlockState mi Q → Bool
  | .star _ => true
  | .kill _ _ => false

/-- Number of non-star states in `BlockState mi Q` is `mi * (Q - 1)`. -/
theorem card_blockState_nonStar (mi Q : Nat) :
    (Finset.univ.filter (fun s : BlockState mi Q => s.isStar = false)).card = mi * (Q - 1) := by
  have heq : Finset.univ.filter (fun s : BlockState mi Q => s.isStar = false) =
      Finset.univ.image (fun p : Fin mi × Fin (Q - 1) => BlockState.kill p.1 p.2) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    cases s with
    | star j => simp [BlockState.isStar]
    | kill j c =>
      simp only [BlockState.isStar, true_iff]; exact ⟨(j, c), rfl⟩
  rw [heq, Finset.card_image_of_injective _ (fun ⟨j₁, c₁⟩ ⟨j₂, c₂⟩ h => by
    injection h with h1 h2; subst h1; subst h2; rfl)]
  simp

/-- **Sub-Block Starvation Counting Bound (`card_starved_subblock_bound`):**
For any subset `U : Finset (Fin R)` of `L = Q * B` blocks (`Q ≥ 1`), the set of restrictions
`ω ∈ Omega m Q` leaving EVERY block `i ∈ U` without a `.star` satisfies
`Starved(U).card * 2 ^ B ≤ Fintype.card (Omega m Q)`. -/
theorem card_starved_subblock_bound {R : Nat} (m : Fin R → Nat) {Q B : Nat} (hQ : 1 ≤ Q)
    (U : Finset (Fin R)) (hU : U.card = Q * B) :
    (Finset.univ.filter (fun ω : Omega m Q => ∀ i ∈ U, (ω i).isStar = false)).card * 2 ^ B ≤
      Fintype.card (Omega m Q) := by
  let S : (i : Fin R) → Finset (BlockState (m i) Q) :=
    fun i => if i ∈ U then Finset.univ.filter (fun s => s.isStar = false) else Finset.univ
  have hpi : Finset.univ.filter (fun ω : Omega m Q => ∀ i ∈ U, (ω i).isStar = false) =
      Fintype.piFinset S := by
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, S]
    constructor
    · intro h i
      split_ifs with hi
      · simp [h i hi]
      · exact Finset.mem_univ _
    · intro h i hi
      have h' := h i; simp only [hi, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at h'
      exact h'
  rw [hpi, Fintype.card_piFinset, card_omega m hQ]
  have hcard : ∀ i : Fin R, (S i).card = if i ∈ U then m i * (Q - 1) else m i * Q := by
    intro i; dsimp only [S]
    split_ifs with hi
    · exact card_blockState_nonStar (m i) Q
    · rw [Finset.card_univ, card_blockState (m i) Q hQ]
  simp_rw [hcard]
  have hmul_eq : (∏ i : Fin R, if i ∈ U then m i * (Q - 1) else m i * Q) * Q ^ (Q * B) =
      (∏ i : Fin R, (m i * Q)) * (Q - 1) ^ (Q * B) := by
    have hsplit : ∀ (f g : Fin R → Nat),
        ∏ i : Fin R, (if i ∈ U then f i else g i) =
          (∏ i ∈ U, f i) * (∏ i ∈ Finset.univ \ U, g i) := by
      intro f g; rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => i ∈ U)]
      have h1 : Finset.univ.filter (fun i : Fin R => i ∈ U) = U := by ext i; simp
      have h2 : Finset.univ.filter (fun i : Fin R => i ∉ U) = Finset.univ \ U := by ext i; simp
      rw [h1, h2]
      congr 1
      · apply Finset.prod_congr rfl; intro i hi; simp [hi]
      · apply Finset.prod_congr rfl; intro i hi
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hi; simp [hi]
    rw [hsplit (fun i => m i * (Q - 1)) (fun i => m i * Q)]
    have hsplit2 : ∏ i : Fin R, (m i * Q) =
        (∏ i ∈ U, (m i * Q)) * (∏ i ∈ Finset.univ \ U, (m i * Q)) := by
      simpa using hsplit (fun i => m i * Q) (fun i => m i * Q)
    rw [hsplit2]; simp only [Finset.prod_mul_distrib, Finset.prod_const, hU]
    ring
  have hposQ : 0 < Q ^ (Q * B) := Nat.pow_pos (by omega)
  have hstep : (∏ i : Fin R, if i ∈ U then m i * (Q - 1) else m i * Q) * 2 ^ B * Q ^ (Q * B) ≤
      (∏ i : Fin R, (m i * Q)) * Q ^ (Q * B) := by
    calc (∏ i : Fin R, if i ∈ U then m i * (Q - 1) else m i * Q) * 2 ^ B * Q ^ (Q * B)
        = ((∏ i : Fin R, if i ∈ U then m i * (Q - 1) else m i * Q) * Q ^ (Q * B)) * 2 ^ B := by ring
      _ = (∏ i : Fin R, (m i * Q)) * (2 ^ B * (Q - 1) ^ (Q * B)) := by rw [hmul_eq]; ring
      _ ≤ (∏ i : Fin R, (m i * Q)) * Q ^ (Q * B) :=
          Nat.mul_le_mul_left _ (two_pow_mul_pred_pow_le hQ)
  exact Nat.le_of_mul_le_mul_right hstep hposQ

/-! ## Section 3: Heterogeneous Block Switching Lemma & `AltCircuit` Depth Merging -/

/-- Binary decision tree querying live blocks `i : Fin R` and returning a Boolean output. -/
inductive BlockDT (R : Nat) where
  -- Constant Boolean leaf.
  | leaf (b : Bool)
  -- Branch on the surviving variable of block `i`.
  | branch (i : Fin R) (lo hi : BlockDT R)
  deriving DecidableEq

/-- Evaluates a `BlockDT R` under block-variable assignment `α : Fin R → Bool`. -/
def BlockDT.eval {R : Nat} (α : Fin R → Bool) : BlockDT R → Bool
  | .leaf b => b
  | .branch i lo hi => if α i then hi.eval α else lo.eval α

/-- Maximum root-to-leaf query depth of a `BlockDT R`. -/
def BlockDT.depth {R : Nat} : BlockDT R → Nat
  | .leaf _ => 0
  | .branch _ lo hi => max lo.depth hi.depth + 1

/-- Compiles a `BlockDT R` into a DNF (`pol = true`) or CNF (`pol = false`) over `Fin R`. -/
def BlockDT.toClauses {R : Nat} (pol : Bool) : BlockDT R → List (List (Lit (Fin R)))
  | .leaf b => if b == pol then [[]] else []
  | .branch i lo hi =>
    (lo.toClauses pol).map (fun c => ⟨i, !pol⟩ :: c) ++
    (hi.toClauses pol).map (fun c => ⟨i, pol⟩ :: c)

/-- `BlockDT.toClauses pol t` agrees with `t.eval α` on every assignment `α`. -/
theorem BlockDT.toClauses_eval {R : Nat} (pol : Bool) (t : BlockDT R) (α : Fin R → Bool) :
    AltCircuit.eval α 0 pol (t.toClauses pol) = t.eval α := by
  induction t with
  | leaf b => cases pol <;> cases b <;> rfl
  | branch i lo hi ihlo ihhi =>
    cases pol with
    | true =>
      simp only [AltCircuit.eval, BlockDT.toClauses, List.any_append, List.any_map, BlockDT.eval,
        Bool.not_true, Function.comp_def, List.all_cons, Lit.eval] at ihlo ihhi ⊢
      cases α i <;> simp [ihlo, ihhi]
    | false =>
      simp only [AltCircuit.eval, BlockDT.toClauses, List.all_append, List.all_map, BlockDT.eval,
        Bool.not_false, Function.comp_def, List.any_cons, Lit.eval] at ihlo ihhi ⊢
      cases α i <;> simp [ihlo, ihhi]

/-- Every clause/term in `BlockDT.toClauses pol t` has width `≤ t.depth`. -/
theorem BlockDT.toClauses_width {R : Nat} (pol : Bool) (t : BlockDT R) :
    ∀ c ∈ t.toClauses pol, c.length ≤ t.depth := by
  induction t with
  | leaf b =>
    intro c hc; simp only [BlockDT.toClauses] at hc
    split_ifs at hc
    · simp only [List.mem_singleton] at hc; subst hc; exact le_refl 0
    · simp at hc
  | branch i lo hi ihlo ihhi =>
    intro c hc; simp only [BlockDT.toClauses, List.mem_append, List.mem_map] at hc
    rcases hc with ⟨c₀, hc₀, rfl⟩ | ⟨c₀, hc₀, rfl⟩
    · have h := ihlo c₀ hc₀; simp only [List.length_cons, BlockDT.depth]; omega
    · have h := ihhi c₀ hc₀; simp only [List.length_cons, BlockDT.depth]; omega

/-- Negates a literal's polarity. -/
def Lit.neg {V : Type*} (l : Lit V) : Lit V := ⟨l.var, !l.pos⟩

/-- Negating every literal turns a CNF into the negation of a DNF (De Morgan duality). -/
theorem altCircuit_eval_cnf_eq_not_dnf {V : Type*} (α : V → Bool) (cs : List (List (Lit V))) :
    AltCircuit.eval α 0 false cs = !AltCircuit.eval α 0 true (cs.map (List.map Lit.neg)) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [AltCircuit.eval, List.all_cons, List.map_cons, List.any_cons, Bool.not_or] at ih ⊢; rw [ih]
    congr 1
    induction c with
    | nil => rfl
    | cons l ls ihls =>
      simp only [List.any_cons, List.map_cons, List.all_cons, Bool.not_and, ihls, Lit.eval, Lit.neg]
      cases α l.var <;> cases l.pos <;> rfl

/-- Deduplicates a term over `[DecidableEq V]`, dropping contradictory terms containing both
`⟨v, true⟩` and `⟨v, false⟩`. -/
def dedupTerm {V : Type*} [DecidableEq V] : List (Lit V) → Option (List (Lit V))
  | [] => some []
  | l :: ls =>
    match dedupTerm ls with
    | none => none
    | some acc =>
      if acc.any (fun l' => l'.var == l.var && l'.pos != l.pos) then none
      else if acc.any (fun l' => l'.var == l.var) then some acc
      else some (l :: acc)

/-- Properties of `dedupTerm`: preserves length bound, ensures variable-`Nodup`, and preserves
conjunction evaluation. -/
theorem dedupTerm_props {V : Type*} [DecidableEq V] (T : List (Lit V)) :
    match dedupTerm T with
    | none => ∀ α : V → Bool, T.all (Lit.eval α) = false
    | some T' =>
      T'.length ≤ T.length ∧ (T'.map Lit.var).Nodup ∧
        ∀ α : V → Bool, T'.all (Lit.eval α) = T.all (Lit.eval α) := by
  induction T with
  | nil => simp [dedupTerm]
  | cons l ls ih =>
    simp only [dedupTerm]
    cases h : dedupTerm ls with
    | none =>
      rw [h] at ih
      intro α; simp [ih α]
    | some acc =>
      rw [h] at ih
      rcases ih with ⟨hlen, hnd, hev⟩; dsimp only
      split_ifs with hcontra hdup
      · intro α
        simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcontra
        rcases hcontra with ⟨l', hl', hvar, hpos⟩; simp only [List.all_cons, ← hev α]
        cases h1 : Lit.eval α l with
        | false => rfl
        | true =>
          have h2 : Lit.eval α l' = false := by
            simp only [Lit.eval] at h1 ⊢; rw [hvar]
            cases ha : α l.var <;> cases hp1 : l.pos <;> cases hp2 : l'.pos <;> simp_all
          have hall : acc.all (Lit.eval α) = false := by
            rw [List.all_eq_false]; exact ⟨l', hl', by simp [h2]⟩
          simp [hall]
      · refine ⟨by simp; omega, hnd, fun α => ?_⟩
        simp only [List.any_eq_true, beq_iff_eq] at hdup
        rcases hdup with ⟨l', hl', hvar⟩
        have hpos : l'.pos = l.pos := by
          by_contra hne
          apply hcontra
          rw [List.any_eq_true]; exact ⟨l', hl', by simp [hvar, hne]⟩
        simp only [List.all_cons, ← hev α]
        cases ha : acc.all (Lit.eval α) with
        | false => simp
        | true =>
          rw [List.all_eq_true] at ha
          have hl't := ha l' hl'
          have hlt : Lit.eval α l = true := by
            simpa [Lit.eval, hvar, hpos] using hl't
          simp [hlt]
      · refine ⟨by simp; omega, ?_, fun α => by simp [hev α]⟩
        simp only [List.map_cons, List.nodup_cons]
        refine ⟨fun hmem => ?_, hnd⟩
        simp only [List.mem_map] at hmem
        rcases hmem with ⟨l', hl', hvar⟩
        apply hdup
        rw [List.any_eq_true]; exact ⟨l', hl', by simp [hvar]⟩

/-- Cleans a DNF by deduplicating variables in each term and removing contradictory terms. -/
def cleanDNF {V : Type*} [DecidableEq V] (F : List (List (Lit V))) : List (List (Lit V)) :=
  F.filterMap dedupTerm

/-- `cleanDNF` preserves DNF evaluation, width bound, and enforces variable-`Nodup` per term. -/
theorem cleanDNF_props {V : Type*} [DecidableEq V] (F : List (List (Lit V))) :
    (∀ α : V → Bool, AltCircuit.eval α 0 true (cleanDNF F) = AltCircuit.eval α 0 true F) ∧
    (∀ T ∈ cleanDNF F, (T.map Lit.var).Nodup ∧
      ∃ T₀ ∈ F, T.length ≤ T₀.length) := by
  induction F with
  | nil => simp [cleanDNF, AltCircuit.eval]
  | cons T Fs ih =>
    refine ⟨fun α => ?_, fun T' hT' => ?_⟩
    · simp only [cleanDNF, List.filterMap_cons, AltCircuit.eval, List.any_cons]
      have hp := dedupTerm_props T
      have hih := ih.1 α; simp only [cleanDNF, AltCircuit.eval] at hih
      cases h : dedupTerm T with
      | none =>
        rw [h] at hp; dsimp only at hp ⊢
        rw [hp α, hih]; rfl
      | some T' =>
        rw [h] at hp; dsimp only at hp ⊢
        rw [List.any_cons, hp.2.2 α, hih]
    · simp only [cleanDNF, List.filterMap_cons] at hT'
      have hp := dedupTerm_props T
      cases h : dedupTerm T with
      | none =>
        rw [h] at hT'
        obtain ⟨hnd, T₀, hT₀, hlen⟩ := ih.2 T' hT'; exact ⟨hnd, T₀, List.mem_cons_of_mem T hT₀, hlen⟩
      | some T₁ =>
        rw [h] at hT' hp; simp only [List.mem_cons] at hT'
        rcases hT' with rfl | hmem
        · exact ⟨hp.2.1, T, List.mem_cons_self .., hp.1⟩
        · obtain ⟨hnd, T₀, hT₀, hlen⟩ := ih.2 T' hmem
          exact ⟨hnd, T₀, List.mem_cons_of_mem T hT₀, hlen⟩

/-- Extends a block restriction `ω : Omega m Q` with an assignment `α : Fin R → Bool` to the
surviving `.star` variables into a full Boolean assignment on `BlockVar m`. -/
def extendStar (botPol : Bool) {R : Nat} {m : Fin R → Nat} {Q : Nat}
    (ω : Omega m Q) (α : Fin R → Bool) (v : BlockVar m) : Bool :=
  match ω v.1 with
  | .star j => if v.2 = j then α v.1 else !botPol
  | .kill j _ => if v.2 = j then botPol else !botPol

/-- Partial assignment induced by `ω : Omega m Q` together with queried block answers
`β : Fin R → Option Bool`. -/
def applyBranch (botPol : Bool) {R : Nat} {m : Fin R → Nat} {Q : Nat}
    (ω : Omega m Q) (β : Fin R → Option Bool) (v : BlockVar m) : Option Bool :=
  match ω v.1 with
  | .star j => if v.2 = j then β v.1 else some (!botPol)
  | .kill j _ => if v.2 = j then some botPol else some (!botPol)

/-- Evaluates a literal under a partial assignment `ρ : V → Option Bool`. -/
def evalLitOpt {V : Type*} (ρ : V → Option Bool) (l : Lit V) : Option Bool :=
  (ρ l.var).map (· == l.pos)

/-- Decides whether a term is falsified under partial assignment `ρ`. -/
def termFalsified {V : Type*} (ρ : V → Option Bool) (T : List (Lit V)) : Bool :=
  T.any (fun l => evalLitOpt ρ l == some false)

/-- Finds the first term in `F` not falsified by `ρ`. -/
def findFirstUndecided {V : Type*} (F : List (List (Lit V))) (ρ : V → Option Bool) :
    Option (List (Lit V)) :=
  F.find? (fun T => !termFalsified ρ T)

/-- Returns the first literal in `stage` that is still undecided (`none`) under `ρ`, together
with the remaining suffix of `stage`. -/
def nextLive {V : Type*} (ρ : V → Option Bool) : List (Lit V) → Option (Lit V × List (Lit V))
  | [] => none
  | l :: ls => if evalLitOpt ρ l == none then some (l, ls) else nextLive ρ ls

/-- Canonical block decision tree constructor with explicit depth budget `rem`. Returns `some dt`
if the canonical tree finishes within depth `rem`, and `none` otherwise (`ω ∈ Bad(F, rem)`). -/
def cdtAux (botPol : Bool) {R : Nat} {m : Fin R → Nat} {Q : Nat}
    (F : List (List (Lit (BlockVar m)))) (ω : Omega m Q) :
    Nat → (Fin R → Option Bool) → List (Lit (BlockVar m)) → Option (BlockDT R)
  | rem, β, stage =>
    let ρ := applyBranch botPol ω β
    match nextLive ρ stage with
    | some (l, rest) =>
      match rem with
      | 0 => none
      | rem' + 1 =>
        match cdtAux botPol F ω rem' (Function.update β l.var.1 (some false)) rest,
              cdtAux botPol F ω rem' (Function.update β l.var.1 (some true)) rest with
        | some lo, some hi => some (.branch l.var.1 lo hi)
        | _, _ => none
    | none =>
      match findFirstUndecided F ρ with
      | none => some (.leaf false)
      | some T =>
        match nextLive ρ T with
        | none => some (.leaf true)
        | some (l, rest) =>
          match rem with
          | 0 => none
          | rem' + 1 =>
            match cdtAux botPol F ω rem' (Function.update β l.var.1 (some false)) rest,
                  cdtAux botPol F ω rem' (Function.update β l.var.1 (some true)) rest with
            | some lo, some hi => some (.branch l.var.1 lo hi)
            | _, _ => none

/-- Helper: `nextLive ρ T = none` implies every literal in `T` is decided (`≠ none`). -/
theorem nextLive_eq_none_iff {V : Type*} (ρ : V → Option Bool) (T : List (Lit V)) :
    nextLive ρ T = none ↔ ∀ l ∈ T, evalLitOpt ρ l ≠ none := by
  induction T with
  | nil => simp [nextLive]
  | cons l ls ih =>
    simp only [nextLive]
    cases h : evalLitOpt ρ l with
    | none => simp [h]
    | some b =>
      simp only [Option.some_ne_none, beq_iff_eq, ↓reduceIte, ih, List.mem_cons, forall_eq_or_imp]
      exact ⟨fun h2 => ⟨by simp [h], h2⟩, fun h2 => h2.2⟩

/-- Helper: if `α` agrees with `β` on all decided blocks, then `applyBranch botPol ω β` agrees
with `extendStar botPol ω α` on every decided variable. -/
theorem applyBranch_sound (botPol : Bool) {R : Nat} {m : Fin R → Nat} {Q : Nat}
    (ω : Omega m Q) (β : Fin R → Option Bool) (α : Fin R → Bool)
    (hag : ∀ i b, β i = some b → α i = b) (v : BlockVar m) (b : Bool)
    (h : applyBranch botPol ω β v = some b) :
    extendStar botPol ω α v = b := by
  unfold applyBranch at h; unfold extendStar
  cases hω : ω v.1 with
  | star j =>
    rw [hω] at h; dsimp only at h ⊢
    split_ifs at h ⊢
    · exact hag v.1 b h
    · exact Option.some.inj h
  | kill j c =>
    rw [hω] at h; dsimp only at h ⊢
    split_ifs at h ⊢ <;> exact Option.some.inj h

/-- Soundness and depth bound for `cdtAux`: whenever `cdtAux` succeeds (`some dt`), `dt` has
depth `≤ rem` and computes the DNF `F` under `extendStar botPol ω α` for every `α` agreeing
with `β`. -/
theorem cdtAux_sound (botPol : Bool) {R : Nat} {m : Fin R → Nat} {Q : Nat}
    (F : List (List (Lit (BlockVar m)))) (ω : Omega m Q) :
    ∀ (rem : Nat) (β : Fin R → Option Bool) (stage : List (Lit (BlockVar m))) (dt : BlockDT R),
      cdtAux botPol F ω rem β stage = some dt →
      dt.depth ≤ rem ∧
      ∀ α : Fin R → Bool, (∀ i b, β i = some b → α i = b) →
        dt.eval α = AltCircuit.eval (extendStar botPol ω α) 0 true F
  | rem, β, stage, dt, hdt => by
    unfold cdtAux at hdt; dsimp only at hdt
    have hbranch : ∀ (l : Lit (BlockVar m)) (rest : List (Lit (BlockVar m))) (rem' : Nat)
        (lo hi : BlockDT R),
        rem = rem' + 1 →
        cdtAux botPol F ω rem' (Function.update β l.var.1 (some false)) rest = some lo →
        cdtAux botPol F ω rem' (Function.update β l.var.1 (some true)) rest = some hi →
        (BlockDT.branch l.var.1 lo hi).depth ≤ rem ∧
        ∀ α : Fin R → Bool, (∀ i b, β i = some b → α i = b) →
          (BlockDT.branch l.var.1 lo hi).eval α =
            AltCircuit.eval (extendStar botPol ω α) 0 true F := by
      intro l rest rem' lo hi hrem hlo hhi
      have ihlo := cdtAux_sound botPol F ω rem' _ rest lo hlo
      have ihhi := cdtAux_sound botPol F ω rem' _ rest hi hhi
      refine ⟨by simp only [BlockDT.depth]; omega, fun α hag => ?_⟩
      simp only [BlockDT.eval]
      cases hα : α l.var.1 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        apply ihlo.2 α
        intro i b hib
        by_cases hi_eq : i = l.var.1
        · subst hi_eq; simp only [Function.update_self, Option.some.injEq] at hib; rw [hα, hib]
        · rw [Function.update_of_ne hi_eq] at hib; exact hag i b hib
      | true =>
        simp only [↓reduceIte]
        apply ihhi.2 α
        intro i b hib
        by_cases hi_eq : i = l.var.1
        · subst hi_eq; simp only [Function.update_self, Option.some.injEq] at hib; rw [hα, hib]
        · rw [Function.update_of_ne hi_eq] at hib; exact hag i b hib
    cases hnl : nextLive (applyBranch botPol ω β) stage with
    | some p =>
      rcases p with ⟨l, rest⟩; rw [hnl] at hdt
      cases rem with
      | zero => simp at hdt
      | succ rem' =>
        dsimp only at hdt
        cases hlo : cdtAux botPol F ω rem' (Function.update β l.var.1 (some false)) rest with
        | none => rw [hlo] at hdt; simp at hdt
        | some lo =>
          cases hhi : cdtAux botPol F ω rem' (Function.update β l.var.1 (some true)) rest with
          | none => rw [hlo, hhi] at hdt; simp at hdt
          | some hi =>
            rw [hlo, hhi] at hdt
            injection hdt with hdt_eq; subst hdt_eq
            exact hbranch l rest rem' lo hi rfl hlo hhi
    | none =>
      rw [hnl] at hdt; dsimp only at hdt
      cases hff : findFirstUndecided F (applyBranch botPol ω β) with
      | none =>
        rw [hff] at hdt
        injection hdt with hdt_eq; subst hdt_eq
        refine ⟨Nat.zero_le _, fun α hag => ?_⟩
        simp only [BlockDT.eval, AltCircuit.eval]
        symm
        rw [List.any_eq_false]
        intro T hT
        have hfals : termFalsified (applyBranch botPol ω β) T = true := by
          unfold findFirstUndecided at hff
          have h1 := List.find?_eq_none.mp hff T hT
          cases ht : termFalsified (applyBranch botPol ω β) T with
          | true => rfl
          | false => exact absurd (by simp [ht]) h1
        simp only [termFalsified, List.any_eq_true, beq_iff_eq] at hfals
        rcases hfals with ⟨l, hl, hlfalse⟩
        intro hall; rw [List.all_eq_true] at hall
        have hlt := hall l hl; unfold evalLitOpt at hlfalse
        cases hv : applyBranch botPol ω β l.var with
        | none => simp [hv] at hlfalse
        | some bv =>
          rw [hv] at hlfalse; simp only [Option.map_some, Option.some.injEq] at hlfalse
          have hst := applyBranch_sound botPol ω β α hag l.var bv hv; simp [Lit.eval, hst, hlfalse] at hlt
      | some T =>
        rw [hff] at hdt; dsimp only at hdt
        cases hnlT : nextLive (applyBranch botPol ω β) T with
        | none =>
          rw [hnlT] at hdt
          injection hdt with hdt_eq; subst hdt_eq
          refine ⟨Nat.zero_le _, fun α hag => ?_⟩
          simp only [BlockDT.eval, AltCircuit.eval]
          symm
          rw [List.any_eq_true]
          have hTmem : T ∈ F := List.mem_of_find?_eq_some hff
          have hTnotf : termFalsified (applyBranch botPol ω β) T = false := by
            have h1 := List.find?_some hff
            simpa using h1
          have halldec := (nextLive_eq_none_iff _ T).mp hnlT
          refine ⟨T, hTmem, ?_⟩
          rw [List.all_eq_true]
          intro l hl
          have hne := halldec l hl
          cases hv : applyBranch botPol ω β l.var with
          | none =>
            exfalso; apply hne; simp [evalLitOpt, hv]
          | some bv =>
            have hst := applyBranch_sound botPol ω β α hag l.var bv hv
            have hnotf : (bv == l.pos) ≠ false := by
              intro hbf
              have : termFalsified (applyBranch botPol ω β) T = true := by
                unfold termFalsified; rw [List.any_eq_true]
                exact ⟨l, hl, by simp [evalLitOpt, hv, hbf]⟩
              rw [this] at hTnotf; exact Bool.noConfusion hTnotf
            cases hval : (bv == l.pos) with
            | false => exact absurd hval hnotf
            | true => simpa [Lit.eval, hst] using hval
        | some p =>
          rcases p with ⟨l, rest⟩; rw [hnlT] at hdt
          cases rem with
          | zero => simp at hdt
          | succ rem' =>
            dsimp only at hdt
            cases hlo : cdtAux botPol F ω rem' (Function.update β l.var.1 (some false)) rest with
            | none => rw [hlo] at hdt; simp at hdt
            | some lo =>
              cases hhi : cdtAux botPol F ω rem' (Function.update β l.var.1 (some true)) rest with
              | none => rw [hlo, hhi] at hdt; simp at hdt
              | some hi =>
                rw [hlo, hhi] at hdt
                injection hdt with hdt_eq; subst hdt_eq
                exact hbranch l rest rem' lo hi rfl hlo hhi

/-- A single Razborov trace step extracted when `cdtAux` exhausts depth budget `s`. -/
structure RazStep {R : Nat} (m : Fin R → Nat) where
  -- Queried live literal `⟨⟨i, j⟩, pos⟩`.
  lit : Lit (BlockVar m)
  -- Index of `lit` inside the active term `T`.
  pos : Nat
  -- Branch bit (`false` or `true`) followed in the failing subtree.
  branch : Bool
  -- Whether this step begins a new `findFirstUndecided` stage.
  newStage : Bool

/-- Extracts a concrete `rem`-step Razborov trace whenever `cdtAux` returns `none` and `stage` is
a suffix of the active term `curT`. -/
def extractTrace (botPol : Bool) {R : Nat} {m : Fin R → Nat} {Q : Nat}
    (F : List (List (Lit (BlockVar m)))) (ω : Omega m Q) :
    Nat → (Fin R → Option Bool) → List (Lit (BlockVar m)) → List (Lit (BlockVar m)) →
    List (RazStep m)
  | 0, _, _, _ => []
  | rem' + 1, β, curT, stage =>
    let ρ := applyBranch botPol ω β
    match nextLive ρ stage with
    | some (l, rest) =>
      let idx := (curT.findIdx? (· == l)).getD 0
      if cdtAux botPol F ω rem' (Function.update β l.var.1 (some false)) rest == none then
        ⟨l, idx, false, false⟩ ::
          extractTrace botPol F ω rem' (Function.update β l.var.1 (some false)) curT rest
      else
        ⟨l, idx, true, false⟩ ::
          extractTrace botPol F ω rem' (Function.update β l.var.1 (some true)) curT rest
    | none =>
      match findFirstUndecided F ρ with
      | none => []
      | some T =>
        match nextLive ρ T with
        | none => []
        | some (l, rest) =>
          let idx := (T.findIdx? (· == l)).getD 0
          if cdtAux botPol F ω rem' (Function.update β l.var.1 (some false)) rest == none then
            ⟨l, idx, false, true⟩ ::
              extractTrace botPol F ω rem' (Function.update β l.var.1 (some false)) T rest
          else
            ⟨l, idx, true, true⟩ ::
              extractTrace botPol F ω rem' (Function.update β l.var.1 (some true)) T rest

/-- Helper: `nextLive ρ l = some (x, rest)` implies `x ∈ l`, `evalLitOpt ρ x = none`, and
`rest` is a suffix (`∃ pref, l = pref ++ x :: rest`). -/
theorem nextLive_some_props {V : Type*} (ρ : V → Option Bool) :
    ∀ (l : List (Lit V)) (x : Lit V) (rest : List (Lit V)),
      nextLive ρ l = some (x, rest) →
      evalLitOpt ρ x = none ∧
      (∀ y, y ∈ rest → y ∈ l) ∧
      x ∈ l ∧
      ∃ pref, l = pref ++ x :: rest ∧ ∀ y ∈ pref, evalLitOpt ρ y ≠ none
  | [], _, _, h => by simp [nextLive] at h
  | a :: as, x, rest, h => by
    simp only [nextLive] at h
    cases ha : evalLitOpt ρ a with
    | none =>
      simp only [ha, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨ha, fun y hy => List.mem_cons_of_mem a hy, List.mem_cons_self .., [], rfl, by simp⟩
    | some b =>
      simp only [ha, Option.some_ne_none, beq_iff_eq, ↓reduceIte] at h
      obtain ⟨hxn, hsub, hmem, pref, heq, hpref⟩ := nextLive_some_props ρ as x rest h
      refine ⟨hxn, fun y hy => List.mem_cons_of_mem a (hsub y hy), List.mem_cons_of_mem a hmem,
        a :: pref, by simp [heq], fun y hy => ?_⟩
      simp only [List.mem_cons] at hy
      rcases hy with rfl | hy
      · simp [ha]
      · exact hpref y hy

/-- Helper: if `x ∈ l`, then `(l.findIdx? (· == x)).getD 0 < l.length` and
`l[(l.findIdx? (· == x)).getD 0]? = some x`. -/
theorem list_getElem?_findIdx?_of_mem {α : Type*} [DecidableEq α] (l : List α) (x : α)
    (hx : x ∈ l) :
    ∃ idx, (l.findIdx? (· == x)).getD 0 = idx ∧ idx < l.length ∧ l[idx]? = some x := by
  induction l with
  | nil => simp at hx
  | cons a as ih =>
    by_cases hax : a = x
    · subst hax
      refine ⟨0, ?_, by simp, by simp⟩
      simp [List.findIdx?, List.findIdx?.go]
    · have hx' : x ∈ as := by
        simp only [List.mem_cons] at hx; exact hx.resolve_left (Ne.symm hax)
      obtain ⟨idx, hidx, hlt, hget⟩ := ih hx'
      have hfind : List.findIdx? (· == x) (a :: as) =
          (List.findIdx? (· == x) as).map (· + 1) := by
        have hgo : ∀ (l : List α) (k : Nat),
            List.findIdx?.go (· == x) l (k + 1) =
              (List.findIdx?.go (· == x) l k).map (· + 1) := by
          intro l
          induction l with
          | nil => intro k; rfl
          | cons b bs ihb =>
            intro k; simp only [List.findIdx?.go]
            split_ifs
            · rfl
            · exact ihb (k + 1)
        simp only [List.findIdx?, List.findIdx?.go, beq_iff_eq, hax, ↓reduceIte]; exact hgo as 0
      cases hf : List.findIdx? (· == x) as with
      | none =>
        have hnone := List.findIdx?_eq_none_iff.mp hf x hx'
        simp at hnone
      | some k =>
        rw [hf] at hidx; simp only [Option.getD_some] at hidx
        subst hidx
        refine ⟨k + 1, ?_, by simp; omega, by simpa using hget⟩
        simp [hfind, hf]

/-- Applies a sequence of block-updates `(lit.var, lit.pos)` (satisfying every literal in `tr`)
with colours `cs` to `ω.toExt`. -/
def applySatTrace (botPol : Bool) {R : Nat} {m : Fin R → Nat} {Q : Nat}
    (ω : Omega m Q) : List (RazStep m × Fin (Q - 1)) → ExtOmega m Q
  | [] => fun i => (ω i).toExt
  | (st, c) :: rest =>
    Function.update (applySatTrace botPol ω rest) st.lit.var.1
      (ExtBlockState.setBit botPol st.lit.pos st.lit.var.2 c)

/-- Applies `ExtOmega` evaluation to a variable `v : BlockVar m`. -/
def ExtOmega.eval (botPol : Bool) {R : Nat} {m : Fin R → Nat} {Q : Nat}
    (ω' : ExtOmega m Q) (v : BlockVar m) : Option Bool :=
  (ω' v.1).eval botPol v.2

/-- Reverts a list of `(BlockVar m, Bool)` pairs in `cur : ExtOmega m Q` to their branch values
using default colour `c0`. -/
def revertStage (botPol : Bool) {R : Nat} {m : Fin R → Nat} {Q : Nat} (c0 : Fin (Q - 1))
    (cur : ExtOmega m Q) : List (BlockVar m × Bool) → ExtOmega m Q
  | [] => cur
  | (v, b) :: rest =>
    revertStage botPol c0
      (Function.update cur v.1 (ExtBlockState.setBit botPol b v.2 c0)) rest

/-- Razborov decoder step function: walks a list of `(pos, branch, newStage)` records, recovering
the queried blocks' `.star` indices and their colours `c : Fin (Q - 1)`. -/
def decodeTraceAux (botPol : Bool) {R : Nat} {m : Fin R → Nat} {Q : Nat}
    (c0 : Fin (Q - 1)) (F : List (List (Lit (BlockVar m)))) :
    List (Nat × Bool × Bool) → ExtOmega m Q → List (Lit (BlockVar m)) →
    List (BlockVar m × Bool) → List (BlockVar m × Fin (Q - 1)) →
    Option (List (BlockVar m × Fin (Q - 1)))
  | [], _, _, _, acc => some acc.reverse
  | (pos, b, newStage) :: rest, cur, curT, pending, acc =>
    let (cur', T', pending') :=
      if newStage then
        let cur1 := revertStage botPol c0 cur pending
        (cur1, (findFirstUndecided F (cur1.eval botPol)).getD [], [])
      else
        (cur, curT, pending)
    match T'[pos]? with
    | none => none
    | some l =>
      match (cur' l.var.1).getColor with
      | none => none
      | some c =>
        decodeTraceAux botPol c0 F rest cur' T' ((l.var, b) :: pending') ((l.var, c) :: acc)

/-- Full Razborov decoder recovering `(ω, cs)` from `(ω', rec)`. -/
def decodeRazborov (botPol : Bool) {R : Nat} {m : Fin R → Nat} {Q : Nat}
    (c0 : Fin (Q - 1)) (F : List (List (Lit (BlockVar m)))) (s t : Nat)
    (p : ExtOmega m Q × (Fin s → Fin t × Bool × Bool)) :
    Option (Omega m Q × (Fin s → Fin (Q - 1))) :=
  let (ω', rec) := p
  let recList : List (Nat × Bool × Bool) :=
    (List.finRange s).map (fun idx =>
      let (pos, b, ns) := rec idx
      (pos.val, b, ns))
  match decodeTraceAux botPol c0 F recList ω' [] [] [] with
  | none => none
  | some decoded =>
    if hlen : decoded.length = s then
      let cs : Fin s → Fin (Q - 1) := fun idx => (decoded[idx.val]'(by omega)).2
      let starOf : (i : Fin R) → Option (Fin (m i)) := fun i =>
        match decoded.find? (fun vc => vc.1.1 == i) with
        | some (⟨i', j⟩, _) =>
          if h : i' = i then some (h ▸ j) else none
        | none => none
      let ω_opt : (i : Fin R) → Option (BlockState (m i) Q) := fun i =>
        match starOf i with
        | some j => some (.star j)
        | none =>
          match ω' i with
          | .star j => some (.star j)
          | .kill j c => some (.kill j c)
          | .pad _ => none
      if hall : ∀ i : Fin R, (ω_opt i).isSome then
        some (fun i => (ω_opt i).get (hall i), cs)
      else
        none
    else
      none

/-- Helper: `revertStage` sets every block in `pending` (assuming `Nodup` on `.1`) to its
reverted branch state and leaves all other blocks untouched. -/
theorem revertStage_apply (botPol : Bool) {R : Nat} {m : Fin R → Nat} {Q : Nat}
    (c0 : Fin (Q - 1)) :
    ∀ (pending : List (BlockVar m × Bool)) (cur : ExtOmega m Q),
      (pending.map (fun vb => vb.1.1)).Nodup →
      (∀ i : Fin R, (∀ v b, (v, b) ∈ pending → v.1 ≠ i) →
        revertStage botPol c0 cur pending i = cur i) ∧
      (∀ v b, (v, b) ∈ pending →
        revertStage botPol c0 cur pending v.1 = ExtBlockState.setBit botPol b v.2 c0)
  | [], cur, _ => ⟨fun _ _ => rfl, by simp⟩
  | (v₀, b₀) :: rest, cur, hnd => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hrec := revertStage_apply botPol c0 rest
      (Function.update cur v₀.1 (ExtBlockState.setBit botPol b₀ v₀.2 c0)) hnd.2
    refine ⟨fun i hi => ?_, fun v b hmem => ?_⟩
    · simp only [revertStage]
      rw [hrec.1 i (fun v b h => hi v b (List.mem_cons_of_mem _ h))]
      exact Function.update_of_ne (Ne.symm (hi v₀ b₀ (List.mem_cons_self ..))) _ _
    · simp only [List.mem_cons, Prod.mk.injEq] at hmem
      simp only [revertStage]
      rcases hmem with ⟨rfl, rfl⟩ | hmem
      · rw [hrec.1 v.1 (fun v' b' h' => by
          intro heq
          apply hnd.1
          rw [List.mem_map]
          exact ⟨(v', b'), h', heq⟩)]
        simp
      · exact hrec.2 v b hmem

/-- Structural properties and exact decoder replay for `extractTrace` on a cleaned DNF `F` of
width `≤ t`. -/
theorem extractTrace_spec (botPol : Bool) {R : Nat} {m : Fin R → Nat} {Q t : Nat}
    (F : List (List (Lit (BlockVar m))))
    (hclean : ∀ T ∈ F, (T.map Lit.var).Nodup ∧ T.length ≤ t)
    (ω : Omega m Q) :
    ∀ (rem : Nat) (β : Fin R → Option Bool) (curT stage : List (Lit (BlockVar m))),
      cdtAux botPol F ω rem β stage = none →
      (stage ≠ [] → curT ∈ F ∧ (∀ l ∈ stage, l ∈ curT) ∧
        (∀ l ∈ curT, l ∉ stage → evalLitOpt (applyBranch botPol ω β) l ≠ none)) →
      let tr := extractTrace botPol F ω rem β curT stage
      tr.length = rem ∧
      (tr.map (fun st => st.lit.var.1)).Nodup ∧
      (∀ st ∈ tr, ω st.lit.var.1 = .star st.lit.var.2 ∧ β st.lit.var.1 = none ∧ st.pos < t) ∧
      (stage ≠ [] → ∀ l' ∈ curT, evalLitOpt (applyBranch botPol ω β) l' = none →
        l'.var.1 ∉ tr.map (fun st => st.lit.var.1) ∨ ∃ st ∈ tr, st.lit = l') ∧
      (∀ (c0 : Fin (Q - 1)) (cs : List (Fin (Q - 1)))
          (cur : ExtOmega m Q) (pending : List (BlockVar m × Bool))
          (acc : List (BlockVar m × Fin (Q - 1))),
        cs.length = rem →
        (∀ i : Fin R, i ∉ tr.map (fun st => st.lit.var.1) →
          (∀ v b, (v, b) ∈ pending → v.1 ≠ i) →
          (cur i).eval botPol = fun k => applyBranch botPol ω β ⟨i, k⟩) →
        (∀ (p : Nat) (st : RazStep m) (c : Fin (Q - 1)),
          tr[p]? = some st → cs[p]? = some c →
          cur st.lit.var.1 = ExtBlockState.setBit botPol st.lit.pos st.lit.var.2 c) →
        (∀ v b, (v, b) ∈ pending →
          ω v.1 = .star v.2 ∧ β v.1 = some b ∧
          v.1 ∉ tr.map (fun st => st.lit.var.1)) →
        (pending.map (fun vb => vb.1.1)).Nodup →
        decodeTraceAux botPol c0 F
          (tr.map (fun st => (st.pos, st.branch, st.newStage))) cur curT pending acc =
          some (acc.reverse ++ List.zipWith (fun st c => (st.lit.var, c)) tr cs)) := by
  intro rem
  induction rem with
  | zero =>
    intro β curT stage _ _
    refine ⟨rfl, List.nodup_nil, by simp [extractTrace],
      fun _ _ _ _ => Or.inl (by simp [extractTrace]),
      fun c0 cs cur pending acc hcs _ _ _ _ => ?_⟩
    cases cs with
    | nil => simp [extractTrace, decodeTraceAux]
    | cons _ _ => simp at hcs
  | succ rem' ih =>
    intro β curT stage hnone hstage
    have hlive_star : ∀ (l : Lit (BlockVar m)),
        evalLitOpt (applyBranch botPol ω β) l = none →
        ω l.var.1 = .star l.var.2 ∧ β l.var.1 = none := by
      intro l hl; unfold evalLitOpt applyBranch at hl
      cases hω : ω l.var.1 with
      | star j =>
        rw [hω] at hl; dsimp only at hl
        by_cases hj : l.var.2 = j
        · subst hj; simp only [↓reduceIte, Option.map_eq_none_iff] at hl; exact ⟨rfl, hl⟩
        · simp [hj] at hl
      | kill j c =>
        rw [hω] at hl; dsimp only at hl; split_ifs at hl <;> simp at hl
    have hff_congr : ∀ (cur1 : ExtOmega m Q) (T : List (Lit (BlockVar m))),
        findFirstUndecided F (applyBranch botPol ω β) = some T →
        (∀ v b, applyBranch botPol ω β v = some b → cur1.eval botPol v = some b) →
        (∀ l ∈ T, evalLitOpt (applyBranch botPol ω β) l = none →
          evalLitOpt (cur1.eval botPol) l ≠ some false) →
        findFirstUndecided F (cur1.eval botPol) = some T := by
      intro cur1 T hff hext hT_notf
      have hext_fals : ∀ T' : List (Lit (BlockVar m)),
          termFalsified (applyBranch botPol ω β) T' = true →
          termFalsified (cur1.eval botPol) T' = true := by
        intro T' hf; simp only [termFalsified, List.any_eq_true, beq_iff_eq] at hf ⊢
        rcases hf with ⟨l, hl, hlf⟩
        refine ⟨l, hl, ?_⟩
        unfold evalLitOpt at hlf ⊢
        cases hv : applyBranch botPol ω β l.var with
        | none => simp [hv] at hlf
        | some bv => rw [hv] at hlf; rw [hext l.var bv hv]; exact hlf
      have hT_ok : termFalsified (cur1.eval botPol) T = false := by
        have hT0 : termFalsified (applyBranch botPol ω β) T = false := by
          simpa using List.find?_some hff
        cases hf : termFalsified (cur1.eval botPol) T with
        | false => rfl
        | true =>
          exfalso
          simp only [termFalsified, List.any_eq_true, beq_iff_eq] at hf
          rcases hf with ⟨l, hl, hlf⟩
          cases hv : applyBranch botPol ω β l.var with
          | none => exact hT_notf l hl (by simp [evalLitOpt, hv]) hlf
          | some bv =>
            have h1 := hext l.var bv hv
            have h2 : evalLitOpt (applyBranch botPol ω β) l = some false := by
              unfold evalLitOpt at hlf ⊢; rw [hv]; rw [h1] at hlf; exact hlf
            have : termFalsified (applyBranch botPol ω β) T = true := by
              unfold termFalsified; rw [List.any_eq_true]; exact ⟨l, hl, by simp [h2]⟩
            rw [this] at hT0; exact Bool.noConfusion hT0
      unfold findFirstUndecided at hff ⊢
      rcases List.find?_eq_some_iff_append.mp hff with ⟨_, pref, suf, hF, hpref⟩
      rw [List.find?_eq_some_iff_append]
      refine ⟨by simp [hT_ok], pref, suf, hF, fun T' hT' => ?_⟩
      have h1 := hpref T' hT'
      have hf0 : termFalsified (applyBranch botPol ω β) T' = true := by
        cases h0 : termFalsified (applyBranch botPol ω β) T' with
        | true => rfl
        | false => simp [h0] at h1
      simp [hext_fals T' hf0]
    have hstep_common : ∀ (T : List (Lit (BlockVar m))) (l : Lit (BlockVar m))
        (rest : List (Lit (BlockVar m))) (ns : Bool),
        T ∈ F →
        l ∈ T →
        (∀ x ∈ rest, x ∈ T) →
        evalLitOpt (applyBranch botPol ω β) l = none →
        (∀ x ∈ T, x ∉ l :: rest → evalLitOpt (applyBranch botPol ω β) x ≠ none) →
        (cdtAux botPol F ω rem' (Function.update β l.var.1 (some false)) rest = none ∨
         cdtAux botPol F ω rem' (Function.update β l.var.1 (some true)) rest = none) →
        (ns = false → T = curT) →
        (ns = true → findFirstUndecided F (applyBranch botPol ω β) = some T) →
        let idx := (T.findIdx? (· == l)).getD 0
        let b := !(cdtAux botPol F ω rem' (Function.update β l.var.1 (some false)) rest == none)
        let β' := Function.update β l.var.1 (some b)
        let tr' := extractTrace botPol F ω rem' β' T rest
        let tr := ⟨l, idx, b, ns⟩ :: tr'
        tr.length = rem' + 1 ∧
        (tr.map (fun st => st.lit.var.1)).Nodup ∧
        (∀ st ∈ tr, ω st.lit.var.1 = .star st.lit.var.2 ∧ β st.lit.var.1 = none ∧ st.pos < t) ∧
        (∀ l' ∈ T, evalLitOpt (applyBranch botPol ω β) l' = none →
          l'.var.1 ∉ tr.map (fun st => st.lit.var.1) ∨ ∃ st ∈ tr, st.lit = l') ∧
        (∀ (c0 : Fin (Q - 1)) (cs : List (Fin (Q - 1)))
            (cur : ExtOmega m Q) (pending : List (BlockVar m × Bool))
            (acc : List (BlockVar m × Fin (Q - 1))),
          cs.length = rem' + 1 →
          (∀ i : Fin R, i ∉ tr.map (fun st => st.lit.var.1) →
            (∀ v b', (v, b') ∈ pending → v.1 ≠ i) →
            (cur i).eval botPol = fun k => applyBranch botPol ω β ⟨i, k⟩) →
          (∀ (p : Nat) (st : RazStep m) (c : Fin (Q - 1)),
            tr[p]? = some st → cs[p]? = some c →
            cur st.lit.var.1 = ExtBlockState.setBit botPol st.lit.pos st.lit.var.2 c) →
          (∀ v b', (v, b') ∈ pending →
            ω v.1 = .star v.2 ∧ β v.1 = some b' ∧
            v.1 ∉ tr.map (fun st => st.lit.var.1)) →
          (pending.map (fun vb => vb.1.1)).Nodup →
          decodeTraceAux botPol c0 F
            (tr.map (fun st => (st.pos, st.branch, st.newStage))) cur curT pending acc =
            some (acc.reverse ++ List.zipWith (fun st c => (st.lit.var, c)) tr cs)) := by
      intro T l rest ns hTF hlT hrestT hlnone hother hfail hns_f hns_t; dsimp only
      obtain ⟨hωl, hβl⟩ := hlive_star l hlnone
      obtain ⟨idx, hidx_eq, hidx_lt, hTget⟩ := list_getElem?_findIdx?_of_mem T l hlT
      have hTlen : T.length ≤ t := (hclean T hTF).2
      have hTnd : (T.map Lit.var).Nodup := (hclean T hTF).1
      set b := !(cdtAux botPol F ω rem' (Function.update β l.var.1 (some false)) rest == none)
      set β' := Function.update β l.var.1 (some b)
      have hfail' : cdtAux botPol F ω rem' β' rest = none := by
        dsimp only [β', b]
        cases h0 : cdtAux botPol F ω rem' (Function.update β l.var.1 (some false)) rest with
        | none => simpa using h0
        | some lo =>
          have hbe : (some lo == (none : Option (BlockDT R))) = false := rfl; rw [hbe, Bool.not_false]
          exact hfail.resolve_left (by simp [h0])
      have hβ'_dec : ∀ x : Lit (BlockVar m),
          evalLitOpt (applyBranch botPol ω β) x ≠ none →
          evalLitOpt (applyBranch botPol ω β') x ≠ none := by
        intro x hx; unfold evalLitOpt applyBranch at hx ⊢
        by_cases hi : x.var.1 = l.var.1
        · cases hωx : ω x.var.1 with
          | star j =>
            dsimp only
            split_ifs
            · simp [β', hi]
            · simp
          | kill j c => dsimp only; split_ifs <;> simp
        · simp [β', Function.update_of_ne hi] at hx ⊢; exact hx
      have hstage' : rest ≠ [] → T ∈ F ∧ (∀ x ∈ rest, x ∈ T) ∧
          (∀ x ∈ T, x ∉ rest → evalLitOpt (applyBranch botPol ω β') x ≠ none) := by
        intro _
        refine ⟨hTF, hrestT, fun x hxT hxnot => ?_⟩
        by_cases hxl : x = l
        · subst hxl
          unfold evalLitOpt applyBranch; rw [hωl]; simp [β']
        · exact hβ'_dec x (hother x hxT (by simp [hxl, hxnot]))
      have ih' := ih β' T rest hfail' hstage'
      set tr' := extractTrace botPol F ω rem' β' T rest
      have htr'_len : tr'.length = rem' := ih'.1
      have htr'_nd : (tr'.map (fun st => st.lit.var.1)).Nodup := ih'.2.1
      have htr'_mem : ∀ st ∈ tr', ω st.lit.var.1 = .star st.lit.var.2 ∧
          β' st.lit.var.1 = none ∧ st.pos < t := ih'.2.2.1
      have htr'_exh : rest ≠ [] → ∀ l' ∈ T, evalLitOpt (applyBranch botPol ω β') l' = none →
          l'.var.1 ∉ tr'.map (fun st => st.lit.var.1) ∨ ∃ st ∈ tr', st.lit = l' := ih'.2.2.2.1
      have htr'_dec := ih'.2.2.2.2
      have hl_notin : l.var.1 ∉ tr'.map (fun st => st.lit.var.1) := by
        intro hmem; simp only [List.mem_map] at hmem
        rcases hmem with ⟨st, hst, heq⟩
        have hβst := (htr'_mem st hst).2.1; rw [heq] at hβst
        simp [β'] at hβst
      have htr_mem : ∀ st ∈ (⟨l, idx, b, ns⟩ :: tr' : List (RazStep m)),
          ω st.lit.var.1 = .star st.lit.var.2 ∧ β st.lit.var.1 = none ∧ st.pos < t := by
        intro st hst; simp only [List.mem_cons] at hst
        rcases hst with rfl | hst
        · exact ⟨hωl, hβl, by dsimp only; omega⟩
        · obtain ⟨h1, h2, h3⟩ := htr'_mem st hst
          have hne : st.lit.var.1 ≠ l.var.1 := by
            intro heq; exact hl_notin (List.mem_map.mpr ⟨st, hst, heq⟩)
          dsimp only [β'] at h2; rw [Function.update_of_ne hne] at h2
          exact ⟨h1, h2, h3⟩
      have htr_exh : ∀ l' ∈ T, evalLitOpt (applyBranch botPol ω β) l' = none →
          l'.var.1 ∉ ((⟨l, idx, b, ns⟩ :: tr' : List (RazStep m)).map (fun st => st.lit.var.1)) ∨
            ∃ st ∈ (⟨l, idx, b, ns⟩ :: tr' : List (RazStep m)), st.lit = l' := by
        intro l' hl'T hl'none
        by_cases hll' : l' = l
        · subst hll'; exact Or.inr ⟨⟨l', idx, b, ns⟩, List.mem_cons_self .., rfl⟩
        · obtain ⟨hωl', _⟩ := hlive_star l' hl'none
          have hne_blk : l'.var.1 ≠ l.var.1 := by
            intro hblk
            have hvar_eq : l'.var = l.var := by
              rcases l with ⟨⟨i1, j1⟩, p1⟩
              rcases l' with ⟨⟨i2, j2⟩, p2⟩; dsimp only at hblk hωl hωl' ⊢
              subst hblk; rw [hωl] at hωl'
              injection hωl' with hj; subst hj; rfl
            have hsame : l' = l := by
              have hnodup_iff : ∀ (xs : List (Lit (BlockVar m))),
                  (xs.map Lit.var).Nodup → ∀ a ∈ xs, ∀ c ∈ xs, a.var = c.var → a = c := by
                intro xs hnd
                induction xs with
                | nil => simp
                | cons a as ihas =>
                  simp only [List.map_cons, List.nodup_cons] at hnd
                  intro x hx y hy hxy; simp only [List.mem_cons] at hx hy
                  rcases hx with rfl | hx <;> rcases hy with rfl | hy
                  · rfl
                  · exfalso; exact hnd.1 (List.mem_map.mpr ⟨y, hy, hxy.symm⟩)
                  · exfalso; exact hnd.1 (List.mem_map.mpr ⟨x, hx, hxy⟩)
                  · exact ihas hnd.2 x hx y hy hxy
              exact hnodup_iff T hTnd l' hl'T l hlT hvar_eq
            exact hll' hsame
          have hl'rest : l' ∈ rest := by
            by_contra hnot
            exact hother l' hl'T (by simp [hll', hnot]) hl'none
          have hrest_ne : rest ≠ [] := by intro he; rw [he] at hl'rest; simp at hl'rest
          have hl'none' : evalLitOpt (applyBranch botPol ω β') l' = none := by
            unfold evalLitOpt applyBranch at hl'none ⊢
            simpa [β', Function.update_of_ne hne_blk] using hl'none
          rcases htr'_exh hrest_ne l' hl'T hl'none' with hnot | ⟨st, hst, hst_eq⟩
          · exact Or.inl (by simp [hne_blk, hnot])
          · exact Or.inr ⟨st, List.mem_cons_of_mem _ hst, hst_eq⟩
      rw [hidx_eq]
      refine ⟨by simp [htr'_len], List.nodup_cons.mpr ⟨hl_notin, htr'_nd⟩, htr_mem, htr_exh, ?_⟩
      intro c0 cs cur pending acc hcs hcur_other hcur_tr hpend hpend_nd
      cases cs with
      | nil => simp at hcs
      | cons c₀ cs' =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hcs
        have hc₀ : cur l.var.1 = ExtBlockState.setBit botPol l.pos l.var.2 c₀ :=
          hcur_tr 0 ⟨l, idx, b, ns⟩ c₀ rfl rfl
        cases ns with
        | false =>
          have hTeq : T = curT := hns_f rfl; subst hTeq
          simp only [List.map_cons, decodeTraceAux, Bool.false_eq_true, ↓reduceIte, hTget,
            hc₀, ExtBlockState.getColor_setBit]
          have hrec := htr'_dec c0 cs' cur ((l.var, b) :: pending) ((l.var, c₀) :: acc) hcs
            (fun i hi hnotp => by
              have hne_l : i ≠ l.var.1 := Ne.symm (hnotp l.var b (List.mem_cons_self ..))
              have h1 := hcur_other i (by simp [hne_l, hi])
                (fun v b' h => hnotp v b' (List.mem_cons_of_mem _ h))
              rw [h1]
              funext k; unfold applyBranch; simp [β', Function.update_of_ne hne_l])
            (fun p st c hstp hcp => hcur_tr (p + 1) st c hstp hcp)
            (fun v b' hmem => by
              simp only [List.mem_cons, Prod.mk.injEq] at hmem
              rcases hmem with ⟨rfl, rfl⟩ | hmem
              · exact ⟨hωl, by simp [β'], hl_notin⟩
              · obtain ⟨h1, h2, h3⟩ := hpend v b' hmem
                have hne : v.1 ≠ l.var.1 := by
                  intro heq; exact h3 (by simp [heq])
                exact ⟨h1, by simpa [β', Function.update_of_ne hne] using h2,
                  fun hmem' => h3 (List.mem_cons_of_mem _ hmem')⟩)
            (List.nodup_cons.mpr ⟨fun hmem => by
              simp only [List.mem_map] at hmem
              rcases hmem with ⟨⟨v, b'⟩, hvb, heq⟩
              have hnot := (hpend v b' hvb).2.2; rw [heq] at hnot
              exact hnot (List.mem_cons_self ..), hpend_nd⟩)
          simpa [List.reverse_cons, List.append_assoc, List.zipWith_cons_cons] using hrec
        | true =>
          have hffT : findFirstUndecided F (applyBranch botPol ω β) = some T := hns_t rfl
          set cur1 := revertStage botPol c0 cur pending
          have hrev := revertStage_apply botPol c0 pending cur hpend_nd
          have hcur1_tr : ∀ (p : Nat) (st : RazStep m) (c : Fin (Q - 1)),
              (⟨l, idx, b, true⟩ :: tr' : List (RazStep m))[p]? = some st →
              (c₀ :: cs')[p]? = some c →
              cur1 st.lit.var.1 = ExtBlockState.setBit botPol st.lit.pos st.lit.var.2 c := by
            intro p st c hstp hcp
            have hst_mem : st ∈ (⟨l, idx, b, true⟩ :: tr' : List (RazStep m)) :=
              List.mem_of_getElem? hstp
            have hnotp : ∀ v b', (v, b') ∈ pending → v.1 ≠ st.lit.var.1 := by
              intro v b' hvb heq; exact (hpend v b' hvb).2.2 (List.mem_map.mpr ⟨st, hst_mem, heq.symm⟩)
            dsimp only [cur1]; rw [hrev.1 _ hnotp]
            exact hcur_tr p st c hstp hcp
          have hcur1_other : ∀ i : Fin R,
              i ∉ ((⟨l, idx, b, true⟩ :: tr' : List (RazStep m)).map (fun st => st.lit.var.1)) →
              (cur1 i).eval botPol = fun k => applyBranch botPol ω β ⟨i, k⟩ := by
            intro i hi
            by_cases hp : ∃ v b', (v, b') ∈ pending ∧ v.1 = i
            · rcases hp with ⟨v, b', hvb, rfl⟩
              obtain ⟨hωv, hβv, _⟩ := hpend v b' hvb; dsimp only [cur1]
              rw [hrev.2 v b' hvb]
              funext k
              rw [ExtBlockState.eval_setBit]; unfold applyBranch; rw [hωv]; simp [hβv]
            · push Not at hp
              dsimp only [cur1]; rw [hrev.1 i (fun v b' h => hp v b' h)]
              exact hcur_other i hi (fun v b' h => hp v b' h)
          have hff_cur1 : findFirstUndecided F (cur1.eval botPol) = some T := by
            apply hff_congr cur1 T hffT
            · intro v bv hv
              by_cases hin : v.1 ∈ ((⟨l, idx, b, true⟩ :: tr' : List (RazStep m)).map (fun st => st.lit.var.1))
              · simp only [List.mem_map] at hin
                rcases hin with ⟨st, hst, heq⟩
                obtain ⟨hωst, hβst, _⟩ := htr_mem st hst
                obtain ⟨p, hp, hstp⟩ := List.getElem_of_mem hst
                have hp_cs : p < (c₀ :: cs').length := by
                  simp only [List.length_cons, htr'_len, hcs] at hp ⊢; exact hp
                have hcur_p : cur1 st.lit.var.1 = ExtBlockState.setBit botPol st.lit.pos st.lit.var.2
                    ((c₀ :: cs')[p]'hp_cs) :=
                  hcur1_tr p st ((c₀ :: cs')[p]'hp_cs) (by rw [List.getElem?_eq_getElem hp, hstp])
                    (List.getElem?_eq_getElem hp_cs)
                rcases v with ⟨i, k⟩; dsimp only at heq hv ⊢
                subst heq; unfold applyBranch at hv
                rw [hωst, hβst] at hv
                by_cases hk : k = st.lit.var.2
                · subst hk; simp at hv
                · simp only [hk, ↓reduceIte, Option.some.injEq] at hv
                  unfold ExtOmega.eval; dsimp only; rw [hcur_p, ExtBlockState.eval_setBit]
                  simp [hk, hv]
              · unfold ExtOmega.eval
                rw [hcur1_other v.1 hin]; exact hv
            · intro l' hl'T hl'none
              rcases htr_exh l' hl'T hl'none with hnot | ⟨st, hst, hst_eq⟩
              · unfold evalLitOpt ExtOmega.eval
                rw [hcur1_other l'.var.1 hnot]
                change evalLitOpt (applyBranch botPol ω β) l' ≠ some false
                rw [hl'none]; simp
              · subst hst_eq
                obtain ⟨p, hp, hstp⟩ := List.getElem_of_mem hst
                have hp_cs : p < (c₀ :: cs').length := by
                  simp only [List.length_cons, htr'_len, hcs] at hp ⊢; exact hp
                have hcur_p : cur1 st.lit.var.1 = ExtBlockState.setBit botPol st.lit.pos st.lit.var.2
                    ((c₀ :: cs')[p]'hp_cs) :=
                  hcur1_tr p st ((c₀ :: cs')[p]'hp_cs) (by rw [List.getElem?_eq_getElem hp, hstp])
                    (List.getElem?_eq_getElem hp_cs)
                unfold evalLitOpt ExtOmega.eval; rw [hcur_p, ExtBlockState.eval_setBit]
                simp
          have hc₀1 : cur1 l.var.1 = ExtBlockState.setBit botPol l.pos l.var.2 c₀ :=
            hcur1_tr 0 ⟨l, idx, b, true⟩ c₀ rfl rfl
          simp only [List.map_cons, decodeTraceAux, ↓reduceIte]
          rw [show revertStage botPol c0 cur pending = cur1 from rfl, hff_cur1]
          simp only [Option.getD_some, hTget, hc₀1, ExtBlockState.getColor_setBit]
          have hrec := htr'_dec c0 cs' cur1 [(l.var, b)] ((l.var, c₀) :: acc) hcs
            (fun i hi hnotp => by
              have hne_l : i ≠ l.var.1 := Ne.symm (hnotp l.var b (List.mem_cons_self ..))
              rw [hcur1_other i (by simp [hne_l, hi])]
              funext k; unfold applyBranch; simp [β', Function.update_of_ne hne_l])
            (fun p st c hstp hcp => hcur1_tr (p + 1) st c hstp hcp)
            (fun v b' hmem => by
              simp only [List.mem_singleton, Prod.mk.injEq] at hmem
              rcases hmem with ⟨rfl, rfl⟩
              exact ⟨hωl, by simp [β'], hl_notin⟩)
            (by simp)
          simpa [List.reverse_cons, List.append_assoc, List.zipWith_cons_cons] using hrec
    -- Dispatch `nextLive (applyBranch botPol ω β) stage`:
    unfold extractTrace; dsimp only
    cases hnl : nextLive (applyBranch botPol ω β) stage with
    | some p =>
      rcases p with ⟨l, rest⟩
      have hst_ne : stage ≠ [] := by intro h; rw [h] at hnl; simp [nextLive] at hnl
      obtain ⟨hcurTF, hsubT, hother_st⟩ := hstage hst_ne
      obtain ⟨hlnone, hrest_sub, hl_st, pref, hst_eq, hpref_dec⟩ :=
        nextLive_some_props (applyBranch botPol ω β) stage l rest hnl
      have hfail : cdtAux botPol F ω rem' (Function.update β l.var.1 (some false)) rest = none ∨
          cdtAux botPol F ω rem' (Function.update β l.var.1 (some true)) rest = none := by
        unfold cdtAux at hnone; dsimp only at hnone; rw [hnl] at hnone; dsimp only at hnone
        cases h0 : cdtAux botPol F ω rem' (Function.update β l.var.1 (some false)) rest with
        | none => exact Or.inl rfl
        | some lo =>
          cases h1 : cdtAux botPol F ω rem' (Function.update β l.var.1 (some true)) rest with
          | none => exact Or.inr rfl
          | some hi => rw [h0, h1] at hnone; simp at hnone
      have hother_all : ∀ x ∈ curT, x ∉ l :: rest → evalLitOpt (applyBranch botPol ω β) x ≠ none := by
        intro x hxT hxnot
        by_cases hxs : x ∈ stage
        · rw [hst_eq, List.mem_append] at hxs
          exact hpref_dec x (hxs.resolve_right hxnot)
        · exact hother_st x hxT hxs
      have hres := hstep_common curT l rest false hcurTF (hsubT l hl_st)
        (fun x hx => hsubT x (hrest_sub x hx)) hlnone hother_all hfail (fun _ => rfl)
        (fun h => absurd h Bool.false_ne_true)
      have hite_eq :
          (if (cdtAux botPol F ω rem' (Function.update β l.var.1 (some false)) rest == none) = true
           then ⟨l, (curT.findIdx? (· == l)).getD 0, false, false⟩ ::
             extractTrace botPol F ω rem' (Function.update β l.var.1 (some false)) curT rest
           else ⟨l, (curT.findIdx? (· == l)).getD 0, true, false⟩ ::
             extractTrace botPol F ω rem' (Function.update β l.var.1 (some true)) curT rest) =
          ⟨l, (curT.findIdx? (· == l)).getD 0,
            !(cdtAux botPol F ω rem' (Function.update β l.var.1 (some false)) rest == none), false⟩ ::
            extractTrace botPol F ω rem'
              (Function.update β l.var.1
                (some !(cdtAux botPol F ω rem' (Function.update β l.var.1 (some false)) rest == none)))
              curT rest := by
        cases cdtAux botPol F ω rem' (Function.update β l.var.1 (some false)) rest <;> rfl
      dsimp only; rw [hite_eq]
      exact ⟨hres.1, hres.2.1, hres.2.2.1, fun _ => hres.2.2.2.1, hres.2.2.2.2⟩
    | none =>
      unfold cdtAux at hnone; dsimp only at hnone; rw [hnl] at hnone; dsimp only at hnone
      cases hff : findFirstUndecided F (applyBranch botPol ω β) with
      | none => rw [hff] at hnone; simp at hnone
      | some T =>
        rw [hff] at hnone; dsimp only at hnone
        cases hnlT : nextLive (applyBranch botPol ω β) T with
        | none => rw [hnlT] at hnone; simp at hnone
        | some p =>
          rcases p with ⟨l, rest⟩; rw [hnlT] at hnone; dsimp only at hnone
          have hTF : T ∈ F := List.mem_of_find?_eq_some hff
          obtain ⟨hlnone, hrest_sub, hlT, pref, hT_eq, hpref_dec⟩ :=
            nextLive_some_props (applyBranch botPol ω β) T l rest hnlT
          have hfail : cdtAux botPol F ω rem' (Function.update β l.var.1 (some false)) rest = none ∨
              cdtAux botPol F ω rem' (Function.update β l.var.1 (some true)) rest = none := by
            cases h0 : cdtAux botPol F ω rem' (Function.update β l.var.1 (some false)) rest with
            | none => exact Or.inl rfl
            | some lo =>
              cases h1 : cdtAux botPol F ω rem' (Function.update β l.var.1 (some true)) rest with
              | none => exact Or.inr rfl
              | some hi => rw [h0, h1] at hnone; simp at hnone
          have hother_all : ∀ x ∈ T, x ∉ l :: rest → evalLitOpt (applyBranch botPol ω β) x ≠ none := by
            intro x hxT hxnot; rw [hT_eq, List.mem_append] at hxT
            exact hpref_dec x (hxT.resolve_right hxnot)
          have hres := hstep_common T l rest true hTF hlT hrest_sub hlnone hother_all hfail
            (fun h => Bool.noConfusion h) (fun _ => hff)
          have hite_eq :
              (if (cdtAux botPol F ω rem' (Function.update β l.var.1 (some false)) rest == none) = true
               then ⟨l, (T.findIdx? (· == l)).getD 0, false, true⟩ ::
                 extractTrace botPol F ω rem' (Function.update β l.var.1 (some false)) T rest
               else ⟨l, (T.findIdx? (· == l)).getD 0, true, true⟩ ::
                 extractTrace botPol F ω rem' (Function.update β l.var.1 (some true)) T rest) =
              ⟨l, (T.findIdx? (· == l)).getD 0,
                !(cdtAux botPol F ω rem' (Function.update β l.var.1 (some false)) rest == none), true⟩ ::
                extractTrace botPol F ω rem'
                  (Function.update β l.var.1
                    (some !(cdtAux botPol F ω rem' (Function.update β l.var.1 (some false)) rest == none)))
                  T rest := by
            cases cdtAux botPol F ω rem' (Function.update β l.var.1 (some false)) rest <;> rfl
          dsimp only; rw [hnlT]
          dsimp only; rw [hite_eq]
          refine ⟨hres.1, hres.2.1, hres.2.2.1, fun hst_ne l' hl'curT hl'none => ?_, hres.2.2.2.2⟩
          -- Since `nextLive ρ stage = none`, EVERY literal in `curT` is already decided (contradiction)!
          obtain ⟨_, _, hother_st⟩ := hstage hst_ne
          exfalso
          by_cases hmem : l' ∈ stage
          · exact ((nextLive_eq_none_iff _ stage).mp hnl l' hmem) hl'none
          · exact hother_st l' hl'curT hmem hl'none

/-- Helper: `applySatTrace` updates each block in `tr` to `setBit` and leaves all blocks outside
`tr` equal to `(ω i).toExt`. -/
theorem applySatTrace_apply (botPol : Bool) {R : Nat} {m : Fin R → Nat} {Q : Nat}
    (ω : Omega m Q) :
    ∀ (tr : List (RazStep m)) (cs : List (Fin (Q - 1))),
      tr.length = cs.length →
      (tr.map (fun st => st.lit.var.1)).Nodup →
      (∀ i : Fin R, i ∉ tr.map (fun st => st.lit.var.1) →
        applySatTrace botPol ω (tr.zip cs) i = (ω i).toExt) ∧
      (∀ (p : Nat) (st : RazStep m) (c : Fin (Q - 1)),
        tr[p]? = some st → cs[p]? = some c →
        applySatTrace botPol ω (tr.zip cs) st.lit.var.1 =
          ExtBlockState.setBit botPol st.lit.pos st.lit.var.2 c)
  | [], [], _, _ => ⟨fun _ _ => rfl, fun _ _ _ h _ => by simp at h⟩
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen
  | st₀ :: tr', c₀ :: cs', hlen, hnd => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    simp only [List.map_cons, List.nodup_cons] at hnd
    have ih := applySatTrace_apply botPol ω tr' cs' hlen hnd.2
    refine ⟨fun i hi => ?_, fun p st c hstp hcp => ?_⟩
    · simp only [List.map_cons, List.mem_cons, not_or] at hi
      simp only [List.zip_cons_cons, applySatTrace]; rw [Function.update_of_ne hi.1]
      exact ih.1 i hi.2
    · cases p with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hstp hcp; subst hstp; subst hcp
        simp only [List.zip_cons_cons, applySatTrace, Function.update_self]
      | succ p' =>
        simp only [List.getElem?_cons_succ] at hstp hcp; simp only [List.zip_cons_cons, applySatTrace]
        have hne : st.lit.var.1 ≠ st₀.lit.var.1 := by
          intro heq; exact hnd.1 (List.mem_map.mpr ⟨st, List.mem_of_getElem? hstp, heq⟩)
        rw [Function.update_of_ne hne]; exact ih.2 p' st c hstp hcp

/-- **Heterogeneous Block Switching Lemma for `t`-DNFs (`het_block_switching_dnf`):**
For any `t`-DNF `F` over heterogeneous blocks `m : Fin R → Nat` (`m i ≥ 1`, `∑ 1/m_i ≤ 1/2`),
any `Q ≥ 2`, `s ≥ 0`, and `t ≥ 1`, the set `Bad(F, s)` of restrictions `ω ∈ Omega m Q` where
`cdtAux botPol (cleanDNF F) ω s (fun _ => none) [] = none` satisfies:
`Bad(F, s).card * (Q - 1) ^ s ≤ 2 * Fintype.card (Omega m Q) * (4 * t) ^ s`. -/
theorem het_block_switching_dnf (botPol : Bool) {R : Nat} (m : Fin R → Nat)
    (hm : ∀ i, 1 ≤ m i) {Q s t : Nat} (hQ : 2 ≤ Q)
    (hsum : ∑ i : Fin R, ((1 : ℚ) / (m i : ℚ)) ≤ (1 : ℚ) / 2)
    (F : List (List (Lit (BlockVar m))))
    (hwidth : AltCircuit.maxWidth 0 true F ≤ t) :
    (Finset.univ.filter (fun ω : Omega m Q =>
      cdtAux botPol (cleanDNF F) ω s (fun _ => none) [] = none)).card * (Q - 1) ^ s ≤
      2 * Fintype.card (Omega m Q) * (4 * t) ^ s := by
  set F' := cleanDNF F
  have hclean : ∀ T ∈ F', (T.map Lit.var).Nodup ∧ T.length ≤ t := by
    intro T hT
    obtain ⟨hnd, T₀, hT₀, hle⟩ := (cleanDNF_props F).2 T hT
    have hT₀_le : T₀.length ≤ AltCircuit.maxWidth 0 true F :=
      (foldl_max_ge List.length F 0).2 T₀ hT₀
    exact ⟨hnd, le_trans hle (le_trans hT₀_le hwidth)⟩
  set Bad := Finset.univ.filter (fun ω : Omega m Q =>
    cdtAux botPol F' ω s (fun _ => none) [] = none)
  let c0 : Fin (Q - 1) := ⟨0, by omega⟩
  let encode : {ω : Omega m Q // ω ∈ Bad} × (Fin s → Fin (Q - 1)) →
      ExtOmega m Q × (Fin s → Fin t × Bool × Bool) := fun ⟨⟨ω, hω⟩, cs⟩ =>
    let hnone : cdtAux botPol F' ω s (fun _ => none) [] = none :=
      (Finset.mem_filter.mp hω).2
    let hspec := extractTrace_spec botPol F' hclean ω s (fun _ => none) [] [] hnone (by simp)
    let tr := extractTrace botPol F' ω s (fun _ => none) [] []
    let csList := (List.finRange s).map cs
    let ω' := applySatTrace botPol ω (tr.zip csList)
    let traceRec : Fin s → Fin t × Bool × Bool := fun idx =>
      let st := tr[idx.val]'(by rw [hspec.1]; exact idx.isLt)
      let hpos : st.pos < t := (hspec.2.2.1 st (List.getElem_mem _)).2.2
      (⟨st.pos, hpos⟩, st.branch, st.newStage)
    (ω', traceRec)
  have hleft : ∀ x : {ω : Omega m Q // ω ∈ Bad} × (Fin s → Fin (Q - 1)),
      decodeRazborov botPol c0 F' s t (encode x) = some (x.1.val, x.2) := by
    rintro ⟨⟨ω, hω⟩, cs⟩
    have hnone : cdtAux botPol F' ω s (fun _ => none) [] = none :=
      (Finset.mem_filter.mp hω).2
    have hspec := extractTrace_spec botPol F' hclean ω s (fun _ => none) [] [] hnone (by simp)
    set tr := extractTrace botPol F' ω s (fun _ => none) [] []
    set csList := (List.finRange s).map cs
    set ω' := applySatTrace botPol ω (tr.zip csList)
    have htr_len : tr.length = s := hspec.1
    have hcs_len : csList.length = s := by simp [csList]
    have hsat := applySatTrace_apply botPol ω tr csList (by omega) hspec.2.1
    have hdec_aux : decodeTraceAux botPol c0 F'
        (tr.map (fun st => (st.pos, st.branch, st.newStage))) ω' [] [] [] =
        some (List.zipWith (fun st c => (st.lit.var, c)) tr csList) := by
      have h := hspec.2.2.2.2 c0 csList ω' [] [] hcs_len
        (fun i hi _ => by
          dsimp only [ω']; rw [hsat.1 i hi]
          funext k
          cases hωi : ω i with
          | star j => simp [BlockState.toExt, ExtBlockState.eval, applyBranch, hωi]
          | kill j c => simp [BlockState.toExt, ExtBlockState.eval, applyBranch, hωi])
        hsat.2
        (by simp) (by simp)
      simpa using h
    set decoded := List.zipWith (fun st c => (st.lit.var, c)) tr csList
    have hdec_len : decoded.length = s := by simp [decoded, htr_len, hcs_len]
    unfold decodeRazborov
    dsimp only [encode]
    rw [show (List.finRange s).map (fun idx : Fin s =>
      let st := tr[idx.val]'(by rw [htr_len]; exact idx.isLt)
      (st.pos, st.branch, st.newStage)) = tr.map (fun st => (st.pos, st.branch, st.newStage)) from by
      apply List.ext_getElem
      · simp [htr_len]
      · intro i h1 h2; simp]
    rw [hdec_aux]; simp only [hdec_len, ↓reduceDIte]
    have hcs_rec : (fun idx : Fin s => (decoded[idx.val]'(by rw [hdec_len]; exact idx.isLt)).2) = cs := by
      funext idx
      simp only [decoded, List.getElem_zipWith, csList, List.getElem_map, List.getElem_finRange]; rfl
    have hω_rec : ∀ i : Fin R,
        (match (match decoded.find? (fun vc : BlockVar m × Fin (Q - 1) => vc.1.1 == i) with
          | some (⟨i', j⟩, _) => if h : i' = i then some (h ▸ j) else none
          | none => none) with
        | some j => some (BlockState.star j)
        | none => match ω' i with
          | .star j => some (.star j)
          | .kill j c => some (.kill j c)
          | .pad _ => none) = some (ω i) := by
      intro i
      cases hf : decoded.find? (fun vc : BlockVar m × Fin (Q - 1) => vc.1.1 == i) with
      | some vc =>
        have hmem := List.mem_of_find?_eq_some hf
        have hpred : vc.1.1 = i := by simpa using List.find?_some hf
        rcases vc with ⟨⟨i', j⟩, c⟩; dsimp only at hpred
        subst hpred; simp only [↓reduceDIte]
        obtain ⟨p, hp, hp_eq⟩ := List.getElem_of_mem hmem; simp only [decoded, List.getElem_zipWith] at hp_eq
        have hst_mem : tr[p]'(by simp [decoded, htr_len, hcs_len] at hp; omega) ∈ tr :=
          List.getElem_mem _
        have hωstar := (hspec.2.2.1 _ hst_mem).1
        have hvar : (tr[p]'(by simp [decoded, htr_len, hcs_len] at hp; omega)).lit.var = ⟨i', j⟩ :=
          congrArg Prod.fst hp_eq
        rw [hvar] at hωstar; simp [hωstar]
      | none =>
        have hnot_in : i ∉ tr.map (fun st => st.lit.var.1) := by
          intro hmem; simp only [List.mem_map] at hmem
          rcases hmem with ⟨st, hst, rfl⟩
          obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hst
          have hp' : p < decoded.length := by rw [hdec_len, ← htr_len]; exact hp
          have hmem_dec : decoded[p]'hp' ∈ decoded := List.getElem_mem _
          have hnone_p := List.find?_eq_none.mp hf (decoded[p]'hp') hmem_dec; simp [decoded] at hnone_p
        dsimp only [ω']; rw [hsat.1 i hnot_in]
        cases ω i <;> rfl
    have hall : ∀ i : Fin R, (match (match decoded.find? (fun vc : BlockVar m × Fin (Q - 1) => vc.1.1 == i) with
        | some (⟨i', j⟩, _) => if h : i' = i then some (h ▸ j) else none
        | none => none) with
      | some j => some (BlockState.star j)
      | none => match ω' i with
        | .star j => some (.star j)
        | .kill j c => some (.kill j c)
        | .pad _ => none).isSome = true := by
      intro i; rw [hω_rec i]; rfl
    split_ifs with h_all
    · congr 1
      apply Prod.ext
      · funext i
        have hi := hω_rec i; exact Option.some.inj ((Option.some_get (h_all i)).trans hi)
      · exact hcs_rec
    · exact absurd hall h_all
  have hinj : Function.Injective encode := by
    intro x y hxy
    have h1 := congrArg (decodeRazborov botPol c0 F' s t) hxy; rw [hleft x, hleft y] at h1
    injection h1 with hpair
    rcases x with ⟨⟨ω₁, h₁⟩, cs₁⟩
    rcases y with ⟨⟨ω₂, h₂⟩, cs₂⟩; simp only [Prod.mk.injEq] at hpair
    rcases hpair with ⟨rfl, rfl⟩; rfl
  have hcard := Fintype.card_le_of_injective encode hinj
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_coe, Fintype.card_fun, Fintype.card_fun] at hcard
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hcard
  have h4t : (t * (2 * 2)) ^ s = (4 * t) ^ s := by ring
  rw [h4t] at hcard
  have hext := card_extOmega_le_two_mul m hm (by omega : 1 ≤ Q) hsum
  exact le_trans hcard (Nat.mul_le_mul_right ((4 * t) ^ s) hext)

/-- **Heterogeneous Block Switching Lemma for General Depth-`0` `AltCircuit` (`het_block_switching`):**
For ANY depth-`0` formula `F : AltCircuit (BlockVar m) 0 pol` (DNF if `pol = true`, CNF if
`pol = false`) of width `≤ t`, setting `Q = 16 * s + 1` with `max t 1 ≤ s`, the set of
restrictions `ω ∈ Omega m Q` for which NO depth-`≤ s` `BlockDT R` computes `F` under
`extendStar botPol ω` has cardinality `Bad.card * 4 ^ s ≤ 2 * Fintype.card (Omega m Q)`. -/
theorem het_block_switching (botPol : Bool) {R : Nat} (m : Fin R → Nat)
    (hm : ∀ i, 1 ≤ m i) {s t : Nat} (hs1 : 1 ≤ s) (hts : t ≤ s)
    (hsum : ∑ i : Fin R, ((1 : ℚ) / (m i : ℚ)) ≤ (1 : ℚ) / 2)
    (pol : Bool) (F : AltCircuit (BlockVar m) 0 pol)
    (hwidth : AltCircuit.maxWidth 0 pol F ≤ t) :
    let Q := 16 * s + 1
    let Fdnf : List (List (Lit (BlockVar m))) :=
      if pol then F else F.map (List.map Lit.neg)
    (Finset.univ.filter (fun ω : Omega m Q =>
      cdtAux botPol (cleanDNF Fdnf) ω s (fun _ => none) [] = none)).card * 4 ^ s ≤
      2 * Fintype.card (Omega m Q) := by
  intro Q Fdnf
  have hw' : AltCircuit.maxWidth 0 true Fdnf ≤ s := by
    cases pol with
    | true => exact le_trans hwidth hts
    | false =>
      dsimp only [Fdnf]; simp only [AltCircuit.maxWidth] at hwidth ⊢
      apply foldl_max_le List.length _ 0 s (Nat.zero_le s)
      intro c hc; simp only [Bool.false_eq_true, ↓reduceIte, List.mem_map] at hc
      rcases hc with ⟨c₀, hc₀, rfl⟩; rw [List.length_map]
      exact le_trans ((foldl_max_ge List.length F 0).2 c₀ hc₀) (le_trans hwidth hts)
  have hsw := het_block_switching_dnf botPol m hm (Q := Q) (s := s) (t := s)
    (by omega) hsum Fdnf hw'
  have hQeq : Q - 1 = 4 * (4 * s) := by dsimp only [Q]; omega
  rw [hQeq, mul_pow] at hsw
  have hpos : 0 < (4 * s) ^ s := Nat.pow_pos (by omega)
  have hmul : (Finset.univ.filter (fun ω : Omega m Q =>
      cdtAux botPol (cleanDNF Fdnf) ω s (fun _ => none) [] = none)).card * 4 ^ s * (4 * s) ^ s ≤
      2 * Fintype.card (Omega m Q) * (4 * s) ^ s := by
    calc _ = (Finset.univ.filter (fun ω : Omega m Q =>
            cdtAux botPol (cleanDNF Fdnf) ω s (fun _ => none) [] = none)).card *
            (4 ^ s * (4 * s) ^ s) := by ring
      _ ≤ 2 * Fintype.card (Omega m Q) * (4 * s) ^ s := hsw
  exact Nat.le_of_mul_le_mul_right hmul hpos

/-- Negates the leaf outputs of a `BlockDT R`. -/
def BlockDT.neg {R : Nat} : BlockDT R → BlockDT R
  | .leaf b => .leaf (!b)
  | .branch i lo hi => .branch i lo.neg hi.neg

/-- `BlockDT.neg` negates `BlockDT.eval` and preserves `BlockDT.depth`. -/
theorem BlockDT.neg_props {R : Nat} (t : BlockDT R) :
    t.neg.depth = t.depth ∧ ∀ α : Fin R → Bool, t.neg.eval α = !t.eval α := by
  induction t with
  | leaf b => simp [BlockDT.neg, BlockDT.depth, BlockDT.eval]
  | branch i lo hi ihlo ihhi =>
    refine ⟨by simp [BlockDT.neg, BlockDT.depth, ihlo.1, ihhi.1], fun α => ?_⟩
    simp only [BlockDT.neg, BlockDT.eval]
    cases α i <;> simp [ihlo.2, ihhi.2]

/-- Collects all bottom depth-`0` subformulas (together with their polarity) of an `AltCircuit`. -/
def AltCircuit.bottomLeaves {V : Type*} :
    (d : Nat) → (p : Bool) → AltCircuit V d p → List ((q : Bool) × AltCircuit V 0 q)
  | 0, p, C => [⟨p, C⟩]
  | d + 1, p, cs => (cs.map (AltCircuit.bottomLeaves d (!p))).flatten

/-- Number of leaves in `AltCircuit.bottomLeaves` equals `AltCircuit.bottomCount`. -/
theorem AltCircuit.bottomLeaves_length {V : Type*} :
    ∀ (d : Nat) (p : Bool) (C : AltCircuit V d p),
      (AltCircuit.bottomLeaves d p C).length = AltCircuit.bottomCount d p C
  | 0, _, _ => rfl
  | d + 1, p, cs => by
    simp only [AltCircuit.bottomLeaves, AltCircuit.bottomCount, List.length_flatten, List.map_map,
      Function.comp_def]
    congr 1
    apply List.map_congr_left
    intro c _; exact AltCircuit.bottomLeaves_length d (!p) c

/-- Every leaf in `AltCircuit.bottomLeaves d p C` has width `≤ AltCircuit.maxWidth d p C`. -/
theorem AltCircuit.bottomLeaves_maxWidth {V : Type*} :
    ∀ (d : Nat) (p : Bool) (C : AltCircuit V d p) (leaf : (q : Bool) × AltCircuit V 0 q),
      leaf ∈ AltCircuit.bottomLeaves d p C →
      AltCircuit.maxWidth 0 leaf.1 leaf.2 ≤ AltCircuit.maxWidth d p C
  | 0, p, C, leaf, hleaf => by
    simp only [AltCircuit.bottomLeaves, List.mem_singleton] at hleaf; subst hleaf; exact le_refl _
  | d + 1, p, cs, leaf, hleaf => by
    simp only [AltCircuit.bottomLeaves, List.mem_flatten, List.mem_map] at hleaf
    rcases hleaf with ⟨ls, ⟨c, hc, rfl⟩, hleaf⟩
    exact le_trans (AltCircuit.bottomLeaves_maxWidth d (!p) c leaf hleaf)
      ((foldl_max_ge (AltCircuit.maxWidth d (!p)) cs 0).2 c hc)

/-- Predicate stating that `ω ∈ Omega m Q` switches EVERY bottom depth-`0` subformula of `C` to
a `BlockDT R` of depth `≤ s`. -/
def SwitchesCircuit (botPol : Bool) {R : Nat} {m : Fin R → Nat} {Q : Nat}
    (s : Nat) {d : Nat} {p : Bool} (C : AltCircuit (BlockVar m) d p) (ω : Omega m Q) : Prop :=
  ∀ leaf ∈ AltCircuit.bottomLeaves d p C,
    let Fdnf := if leaf.1 then leaf.2 else leaf.2.map (List.map Lit.neg)
    (cdtAux botPol (cleanDNF Fdnf) ω s (fun _ => none) []).isSome

/-- Depth-merging of an `AltCircuit (BlockVar m) (d + 1) p` into an `AltCircuit (Fin R) d p`
under a switching restriction `ω`. -/
def mergeCircuit (botPol : Bool) {R : Nat} {m : Fin R → Nat} {Q : Nat} (s : Nat) (ω : Omega m Q) :
    (d : Nat) → (p : Bool) → AltCircuit (BlockVar m) (d + 1) p → AltCircuit (Fin R) d p
  | 0, p, cs =>
    (cs.map fun F =>
      let Fdnf := if !p then F else F.map (List.map Lit.neg)
      match cdtAux botPol (cleanDNF Fdnf) ω s (fun _ => none) [] with
      | some dt =>
        let dt' := if !p then dt else dt.neg
        dt'.toClauses p
      | none => []).flatten
  | d + 1, p, cs =>
    cs.map (mergeCircuit botPol s ω d (!p))

/-- **Depth-Merging Correctness (`mergeCircuit_spec`):**
Whenever `SwitchesCircuit botPol s C ω` holds, `C' := mergeCircuit botPol s ω d p C` has depth
reduced by `1`, satisfies `AltCircuit.eval α d p C' = AltCircuit.eval (extendStar botPol ω α) (d + 1) p C`
for EVERY `α : Fin R → Bool`, has `maxWidth ≤ s`, and `bottomCount ≤ max 1 (bottomCount C)`
(specifically, `bottomCount C' ≤ bottomCount C` whenever `bottomLeaves` is non-empty, and in
general `bottomCount C' ≤ max 1 (bottomCount C)` at `d = 0`). -/
theorem mergeCircuit_spec (botPol : Bool) {R : Nat} {m : Fin R → Nat} {Q : Nat}
    (s : Nat) (ω : Omega m Q) :
    ∀ (d : Nat) (p : Bool) (C : AltCircuit (BlockVar m) (d + 1) p),
      SwitchesCircuit botPol s C ω →
      let C' := mergeCircuit botPol s ω d p C
      (∀ α : Fin R → Bool,
        AltCircuit.eval α d p C' = AltCircuit.eval (extendStar botPol ω α) (d + 1) p C) ∧
      AltCircuit.maxWidth d p C' ≤ s := by
  intro d
  induction d with
  | zero =>
    intro p cs hsw
    have hleaf_ok : ∀ F ∈ cs,
        let Fdnf := if !p then F else F.map (List.map Lit.neg)
        ∃ dt : BlockDT R,
          cdtAux botPol (cleanDNF Fdnf) ω s (fun _ => none) [] = some dt ∧
          dt.depth ≤ s ∧
          ∀ α : Fin R → Bool,
            (if !p then dt else dt.neg).eval α =
              AltCircuit.eval (extendStar botPol ω α) 0 (!p) F := by
      intro F hF
      have hmem : (⟨!p, F⟩ : (q : Bool) × AltCircuit (BlockVar m) 0 q) ∈
          AltCircuit.bottomLeaves 1 p cs := by
        simp only [AltCircuit.bottomLeaves, List.mem_flatten, List.mem_map]
        exact ⟨[⟨!p, F⟩], ⟨F, hF, rfl⟩, List.mem_cons_self ..⟩
      have his := hsw ⟨!p, F⟩ hmem; dsimp only at his
      cases hdt : cdtAux botPol (cleanDNF (if !p then F else F.map (List.map Lit.neg))) ω s
          (fun _ => none) [] with
      | none => rw [hdt] at his; exact Bool.noConfusion his
      | some dt =>
        obtain ⟨hdep, hev⟩ := cdtAux_sound botPol _ ω s (fun _ => none) [] dt hdt
        refine ⟨dt, hdt, hdep, fun α => ?_⟩
        have hev' := hev α (by simp); rw [(cleanDNF_props _).1] at hev'
        cases p with
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hev' ⊢
          rw [(BlockDT.neg_props dt).2 α, hev', ← altCircuit_eval_cnf_eq_not_dnf]; rfl
        | false =>
          simp only [Bool.not_false, ↓reduceIte] at hev' ⊢; exact hev'
    refine ⟨fun α => ?_, ?_⟩
    · cases p with
      | true =>
        simp only [mergeCircuit, AltCircuit.eval, List.any_flatten, List.any_map, Function.comp_def]
        apply Bool.eq_iff_iff.mpr
        simp only [List.any_eq_true]
        apply exists_congr; intro F; apply and_congr_right; intro hF
        obtain ⟨dt, hdt, _, hev⟩ := hleaf_ok F hF
        have heq := BlockDT.toClauses_eval true dt.neg α; simp only [AltCircuit.eval] at heq
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hdt hev ⊢; rw [hdt]; dsimp only
        rw [← List.any_eq_true, heq, hev α]; rfl
      | false =>
        simp only [mergeCircuit, AltCircuit.eval, List.all_flatten, List.all_map, Function.comp_def]
        apply Bool.eq_iff_iff.mpr
        simp only [List.all_eq_true]
        apply forall_congr'; intro F; apply imp_congr_right; intro hF
        obtain ⟨dt, hdt, _, hev⟩ := hleaf_ok F hF
        have heq := BlockDT.toClauses_eval false dt α; simp only [AltCircuit.eval] at heq
        simp only [Bool.not_false, ↓reduceIte] at hdt hev ⊢; rw [hdt]; dsimp only
        rw [← List.all_eq_true, heq, hev α]; rfl
    · simp only [mergeCircuit, AltCircuit.maxWidth]
      apply foldl_max_le List.length _ 0 s (Nat.zero_le s)
      intro c hc; simp only [List.mem_flatten, List.mem_map] at hc
      rcases hc with ⟨cls, ⟨F, hF, rfl⟩, hc⟩
      obtain ⟨dt, hdt, hdep, _⟩ := hleaf_ok F hF; rw [hdt] at hc; dsimp only at hc
      have hw := BlockDT.toClauses_width p (if !p then dt else dt.neg) c hc
      cases p with
      | true => simpa [(BlockDT.neg_props dt).1] using le_trans hw (by simpa [(BlockDT.neg_props dt).1] using hdep)
      | false => exact le_trans hw hdep
  | succ d ihd =>
    intro p cs hsw
    have hchild : ∀ c ∈ cs, SwitchesCircuit botPol s c ω := by
      intro c hc leaf hleaf
      apply hsw leaf
      simp only [AltCircuit.bottomLeaves, List.mem_flatten, List.mem_map]
      exact ⟨AltCircuit.bottomLeaves (d + 1) (!p) c, ⟨c, hc, rfl⟩, hleaf⟩
    refine ⟨fun α => ?_, ?_⟩
    · cases p with
      | true =>
        simp only [mergeCircuit, AltCircuit.eval, List.any_map, Function.comp_def]
        apply Bool.eq_iff_iff.mpr
        simp only [List.any_eq_true]
        exact exists_congr (fun c => and_congr_right (fun hc => by
          have h := (ihd false c (hchild c hc)).1 α
          change AltCircuit.eval α d false (mergeCircuit botPol s ω d false c) = true ↔ _
          rw [h]; rfl))
      | false =>
        simp only [mergeCircuit, AltCircuit.eval, List.all_map, Function.comp_def]
        apply Bool.eq_iff_iff.mpr
        simp only [List.all_eq_true]
        exact forall_congr' (fun c => imp_congr_right (fun hc => by
          have h := (ihd true c (hchild c hc)).1 α
          change AltCircuit.eval α d true (mergeCircuit botPol s ω d true c) = true ↔ _
          rw [h]; rfl))
    · simp only [mergeCircuit, AltCircuit.maxWidth]
      apply foldl_max_le (AltCircuit.maxWidth d (!p)) _ 0 s (Nat.zero_le s)
      intro c' hc'; simp only [List.mem_map] at hc'
      rcases hc' with ⟨c, hc, rfl⟩; exact (ihd (!p) c (hchild c hc)).2

/-! ## Section 4: Simultaneous Depth Reduction & Base-Case Dual-Coding Fooling -/

/-- Upper bound on bottom leaf count that is monotonically non-increasing under `mergeCircuit`
even when subcircuits contain empty gates. -/
def AltCircuit.leafBudget {V : Type*} : (d : Nat) → (p : Bool) → AltCircuit V d p → Nat
  | 0, _, _ => 1
  | d + 1, p, cs => max 1 (cs.map (AltCircuit.leafBudget d (!p))).sum

/-- `bottomCount` is always bounded by `leafBudget`. -/
theorem AltCircuit.bottomCount_le_leafBudget {V : Type*} :
    ∀ (d : Nat) (p : Bool) (C : AltCircuit V d p),
      AltCircuit.bottomCount d p C ≤ AltCircuit.leafBudget d p C
  | 0, _, _ => le_refl 1
  | d + 1, p, cs => by
    simp only [AltCircuit.bottomCount, AltCircuit.leafBudget]
    have hsum : ∀ l : List (AltCircuit V d (!p)),
        (l.map (AltCircuit.bottomCount d (!p))).sum ≤ (l.map (AltCircuit.leafBudget d (!p))).sum := by
      intro l; induction l with
      | nil => simp
      | cons c cs ih =>
        simp only [List.map_cons, List.sum_cons]
        exact Nat.add_le_add (AltCircuit.bottomCount_le_leafBudget d (!p) c) ih
    exact le_trans (hsum cs) (le_max_right 1 _)

/-- `mergeCircuit` never increases `leafBudget`. -/
theorem mergeCircuit_leafBudget_le (botPol : Bool) {R : Nat} {m : Fin R → Nat} {Q : Nat}
    (s : Nat) (ω : Omega m Q) :
    ∀ (d : Nat) (p : Bool) (C : AltCircuit (BlockVar m) (d + 1) p),
      AltCircuit.leafBudget d p (mergeCircuit botPol s ω d p C) ≤
        AltCircuit.leafBudget (d + 1) p C
  | 0, _, _ => le_max_left 1 _
  | d + 1, p, cs => by
    simp only [mergeCircuit, AltCircuit.leafBudget, List.map_map, Function.comp_def]
    have hsum : ∀ l : List (AltCircuit (BlockVar m) (d + 1) (!p)),
        (l.map (fun x => AltCircuit.leafBudget d (!p) (mergeCircuit botPol s ω d (!p) x))).sum ≤
          (l.map (AltCircuit.leafBudget (d + 1) (!p))).sum := by
      intro l; induction l with
      | nil => simp
      | cons c cs ih =>
        simp only [List.map_cons, List.sum_cons]
        exact Nat.add_le_add (mergeCircuit_leafBudget_le botPol s ω d (!p) c) ih
    exact max_le_max_left 1 (hsum cs)

/-- Substitutes a partial assignment / variable renaming `sub : V → Sum Bool V'` into a single
clause/term (`pol = true` for DNF term, `pol = false` for CNF clause). -/
def substClause {V V' : Type*} (pol : Bool) (sub : V → Sum Bool V') :
    List (Lit V) → Option (List (Lit V'))
  | [] => some []
  | l :: ls =>
    match substClause pol sub ls with
    | none => none
    | some acc =>
      match sub l.var with
      | .inl b =>
        if (b == l.pos) == pol then some acc else none
      | .inr v' => some (⟨v', l.pos⟩ :: acc)

/-- Substitutes `sub : V → Sum Bool V'` throughout an `AltCircuit V d p`. -/
def AltCircuit.subst {V V' : Type*} (sub : V → Sum Bool V') :
    (d : Nat) → (p : Bool) → AltCircuit V d p → AltCircuit V' d p
  | 0, p, cs => cs.filterMap (substClause p sub)
  | d + 1, p, cs => cs.map (AltCircuit.subst sub d (!p))

/-- Semantic and size preservation for `AltCircuit.subst`. -/
theorem AltCircuit.subst_spec {V V' : Type*} (sub : V → Sum Bool V') :
    ∀ (d : Nat) (p : Bool) (C : AltCircuit V d p),
      (∀ α : V' → Bool,
        AltCircuit.eval α d p (AltCircuit.subst sub d p C) =
          AltCircuit.eval (fun v => match sub v with | .inl b => b | .inr v' => α v') d p C) ∧
      AltCircuit.maxWidth d p (AltCircuit.subst sub d p C) ≤ AltCircuit.maxWidth d p C ∧
      AltCircuit.leafBudget d p (AltCircuit.subst sub d p C) = AltCircuit.leafBudget d p C := by
  let ext (α : V' → Bool) (v : V) : Bool :=
    match sub v with | .inl b => b | .inr v' => α v'
  have hcl : ∀ (pol : Bool) (c : List (Lit V)),
      match substClause pol sub c with
      | none => ∀ α : V' → Bool,
          (if pol then c.all (Lit.eval (ext α)) else c.any (Lit.eval (ext α))) = !pol
      | some c' => c'.length ≤ c.length ∧
          ∀ α : V' → Bool,
            (if pol then c'.all (Lit.eval α) else c'.any (Lit.eval α)) =
            (if pol then c.all (Lit.eval (ext α)) else c.any (Lit.eval (ext α))) := by
    intro pol c
    induction c with
    | nil => cases pol <;> simp [substClause]
    | cons l ls ih =>
      simp only [substClause]
      cases h : substClause pol sub ls with
      | none =>
        rw [h] at ih; dsimp only at ih ⊢
        intro α
        cases pol with
        | true =>
          simp only [↓reduceIte, Bool.not_true] at ih ⊢; rw [List.all_cons, ih α, Bool.and_false]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false] at ih ⊢
          rw [List.any_cons, ih α, Bool.or_true]
      | some acc =>
        rw [h] at ih; dsimp only at ih ⊢
        cases hs : sub l.var with
        | inl b =>
          dsimp only
          have hl_ev : ∀ α : V' → Bool, Lit.eval (ext α) l = (b == l.pos) :=
            fun α => by simp [Lit.eval, ext, hs]
          by_cases hb : (b == l.pos) == pol
          · simp only [hb, ↓reduceIte]
            refine ⟨by simp; omega, fun α => ?_⟩
            have ihα := ih.2 α
            cases pol with
            | true =>
              simp only [↓reduceIte] at ihα ⊢; rw [List.all_cons, hl_ev α, ihα]
              cases hb2 : (b == l.pos) <;> simp_all
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at ihα ⊢; rw [List.any_cons, hl_ev α, ihα]
              cases hb2 : (b == l.pos) <;> simp_all
          · simp only [hb]
            intro α
            cases pol with
            | true =>
              simp only [↓reduceIte, Bool.not_true]; rw [List.all_cons, hl_ev α]
              cases hb2 : (b == l.pos) <;> simp_all
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]; rw [List.any_cons, hl_ev α]
              cases hb2 : (b == l.pos) <;> simp_all
        | inr v' =>
          dsimp only
          refine ⟨by simp; omega, fun α => ?_⟩
          have ihα := ih.2 α
          have hl_ev : Lit.eval (ext α) l = Lit.eval α ⟨v', l.pos⟩ := by simp [Lit.eval, ext, hs]
          cases pol with
          | true =>
            simp only [↓reduceIte] at ihα ⊢; rw [List.all_cons, List.all_cons, hl_ev, ihα]
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at ihα ⊢; rw [List.any_cons, List.any_cons, hl_ev, ihα]
  intro d
  induction d with
  | zero =>
    intro p cs
    refine ⟨fun α => ?_, ?_, rfl⟩
    · induction cs with
      | nil => cases p <;> rfl
      | cons c cs ih =>
        have hc := hcl p c
        cases h : substClause p sub c with
        | none =>
          rw [h] at hc; dsimp only at hc
          cases p with
          | true =>
            simp only [↓reduceIte, Bool.not_true] at hc
            simp only [AltCircuit.subst, List.filterMap_cons, h, AltCircuit.eval, List.any_cons] at ih ⊢
            rw [hc α, Bool.false_or, ih]
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false] at hc
            simp only [AltCircuit.subst, List.filterMap_cons, h, AltCircuit.eval, List.all_cons] at ih ⊢
            rw [hc α, Bool.true_and, ih]
        | some c' =>
          rw [h] at hc; dsimp only at hc
          cases p with
          | true =>
            have hc2 := hc.2 α; simp only [↓reduceIte] at hc2
            simp only [AltCircuit.subst, List.filterMap_cons, h, AltCircuit.eval, List.any_cons] at ih ⊢
            rw [hc2, ih]
          | false =>
            have hc2 := hc.2 α; simp only [Bool.false_eq_true, ↓reduceIte] at hc2
            simp only [AltCircuit.subst, List.filterMap_cons, h, AltCircuit.eval, List.all_cons] at ih ⊢
            rw [hc2, ih]
    · simp only [AltCircuit.subst, AltCircuit.maxWidth]
      apply foldl_max_le List.length _ 0 _ (Nat.zero_le _)
      intro c' hc'; rw [List.mem_filterMap] at hc'
      rcases hc' with ⟨c, hc, hsub⟩
      have h1 := hcl p c; rw [hsub] at h1
      exact le_trans h1.1 ((foldl_max_ge List.length cs 0).2 c hc)
  | succ d ihd =>
    intro p cs
    refine ⟨fun α => ?_, ?_, ?_⟩
    · cases p with
      | true =>
        simp only [AltCircuit.subst, AltCircuit.eval, List.any_map, Function.comp_def]
        apply Bool.eq_iff_iff.mpr; simp only [List.any_eq_true]
        exact exists_congr (fun c => and_congr_right (fun _ => by
          have h := (ihd false c).1 α
          change AltCircuit.eval α d false (AltCircuit.subst sub d false c) = true ↔ _
          rw [h]))
      | false =>
        simp only [AltCircuit.subst, AltCircuit.eval, List.all_map, Function.comp_def]
        apply Bool.eq_iff_iff.mpr; simp only [List.all_eq_true]
        exact forall_congr' (fun c => imp_congr_right (fun _ => by
          have h := (ihd true c).1 α
          change AltCircuit.eval α d true (AltCircuit.subst sub d true c) = true ↔ _
          rw [h]))
    · simp only [AltCircuit.subst, AltCircuit.maxWidth]
      apply foldl_max_le (AltCircuit.maxWidth d (!p)) _ 0 _ (Nat.zero_le _)
      intro c' hc'
      simp only [List.mem_map] at hc'
      rcases hc' with ⟨c, hc, rfl⟩
      exact le_trans (ihd (!p) c).2.1 ((foldl_max_ge (AltCircuit.maxWidth d (!p)) cs 0).2 c hc)
    · simp only [AltCircuit.subst, AltCircuit.leafBudget, List.map_map, Function.comp_def]
      congr 2; apply List.map_congr_left; intro c _; exact (ihd (!p) c).2.2

/-- Gate polarity at depth `j` below a root of polarity `topPol`. -/
def levelPol (topPol : Bool) (j : Nat) : Bool :=
  if j % 2 == 0 then topPol else !topPol

/-- `levelPol` flips on `j + 1`. -/
theorem levelPol_succ (topPol : Bool) (j : Nat) :
    levelPol topPol (j + 1) = !levelPol topPol j := by
  unfold levelPol
  by_cases h : j % 2 = 0
  · have h1 : (j + 1) % 2 ≠ 0 := by omega
    simp [h, h1]
  · have h1 : (j + 1) % 2 = 0 := by omega
    simp [h, h1]

/-- Index tuple for a uniform layered alternating tree with fan-in list `dims`. -/
abbrev TreeIdx : List Nat → Type
  | [] => Unit
  | d :: ds => Fin d × TreeIdx ds

/-- `Fintype` instance for `TreeIdx dims`. -/
instance instFintypeTreeIdx : (dims : List Nat) → Fintype (TreeIdx dims)
  | [] => inferInstanceAs (Fintype Unit)
  | d :: ds => @instFintypeProd (Fin d) (TreeIdx ds) _ (instFintypeTreeIdx ds)

/-- `DecidableEq` instance for `TreeIdx dims`. -/
instance instDecidableEqTreeIdx : (dims : List Nat) → DecidableEq (TreeIdx dims)
  | [] => inferInstanceAs (DecidableEq Unit)
  | d :: ds => @instDecidableEqProd (Fin d) (TreeIdx ds) _ (instDecidableEqTreeIdx ds)

/-- Exact cardinality of `TreeIdx dims` is `dims.prod`. -/
theorem card_treeIdx : ∀ (dims : List Nat), Fintype.card (TreeIdx dims) = dims.prod
  | [] => rfl
  | d :: ds => by
    change Fintype.card (Fin d × TreeIdx ds) = d * ds.prod
    rw [Fintype.card_prod, Fintype.card_fin, card_treeIdx ds]

/-- Concatenates two `TreeIdx` tuples across `ds₁ ++ ds₂`. -/
def treeIdxAppend : (ds₁ ds₂ : List Nat) → TreeIdx ds₁ → TreeIdx ds₂ → TreeIdx (ds₁ ++ ds₂)
  | [], _, (), q => q
  | _ :: ds₁, ds₂, (i, p), q => (i, treeIdxAppend ds₁ ds₂ p q)

/-- Splits a `TreeIdx (ds₁ ++ ds₂)` back into `(TreeIdx ds₁, TreeIdx ds₂)`. -/
def treeIdxSplit : (ds₁ ds₂ : List Nat) → TreeIdx (ds₁ ++ ds₂) → TreeIdx ds₁ × TreeIdx ds₂
  | [], _, q => ((), q)
  | _ :: ds₁, ds₂, (i, rest) =>
    let (p, q) := treeIdxSplit ds₁ ds₂ rest
    ((i, p), q)

/-- `treeIdxSplit` and `treeIdxAppend` are mutual inverses. -/
theorem treeIdxSplit_append :
    ∀ (ds₁ ds₂ : List Nat) (p : TreeIdx ds₁) (q : TreeIdx ds₂),
      treeIdxSplit ds₁ ds₂ (treeIdxAppend ds₁ ds₂ p q) = (p, q)
  | [], _, (), _ => rfl
  | _ :: ds₁, ds₂, (i, p), q => by
    simp [treeIdxAppend, treeIdxSplit, treeIdxSplit_append ds₁ ds₂ p q]

/-- `treeIdxAppend` is a right inverse of `treeIdxSplit`. -/
theorem treeIdxAppend_split :
    ∀ (ds₁ ds₂ : List Nat) (x : TreeIdx (ds₁ ++ ds₂)),
      treeIdxAppend ds₁ ds₂ (treeIdxSplit ds₁ ds₂ x).1 (treeIdxSplit ds₁ ds₂ x).2 = x
  | [], _, _ => rfl
  | _ :: ds₁, ds₂, (i, rest) => by
    simp only [treeIdxSplit, treeIdxAppend, treeIdxAppend_split ds₁ ds₂ rest]

/-- Evaluates a uniform layered alternating tree with fan-ins `dims`, top polarity `pol`, and
leaf map `f : TreeIdx dims → V` under assignment `α : V → Bool`. -/
def evalLayered {V : Type*} (α : V → Bool) :
    (dims : List Nat) → (pol : Bool) → (TreeIdx dims → V) → Bool
  | [], _, f => α (f ())
  | d :: ds, true, f =>
    (List.finRange d).any (fun i => evalLayered α ds false (fun idx => f (i, idx)))
  | d :: ds, false, f =>
    (List.finRange d).all (fun i => evalLayered α ds true (fun idx => f (i, idx)))

/-- Congruence for `evalLayered` when leaf values agree pointwise. -/
theorem evalLayered_congr {V₁ V₂ : Type*} (α₁ : V₁ → Bool) (α₂ : V₂ → Bool) :
    ∀ (ds : List Nat) (pol : Bool) (f₁ : TreeIdx ds → V₁) (f₂ : TreeIdx ds → V₂),
      (∀ p, α₁ (f₁ p) = α₂ (f₂ p)) → evalLayered α₁ ds pol f₁ = evalLayered α₂ ds pol f₂
  | [], _, _, _, h => h ()
  | _ :: ds, true, f₁, f₂, h => by
    simp only [evalLayered]
    apply Bool.eq_iff_iff.mpr; simp only [List.any_eq_true]
    exact exists_congr (fun i => and_congr_right (fun _ => by
      rw [evalLayered_congr α₁ α₂ ds false (fun p => f₁ (i, p)) (fun p => f₂ (i, p))
        (fun p => h (i, p))]))
  | _ :: ds, false, f₁, f₂, h => by
    simp only [evalLayered]
    apply Bool.eq_iff_iff.mpr; simp only [List.all_eq_true]
    exact forall_congr' (fun i => imp_congr_right (fun _ => by
      rw [evalLayered_congr α₁ α₂ ds true (fun p => f₁ (i, p)) (fun p => f₂ (i, p))
        (fun p => h (i, p))]))

/-- Splits `evalLayered` along `ds₁ ++ ds₂`. -/
theorem evalLayered_append {V : Type*} (α : V → Bool) :
    ∀ (ds₁ ds₂ : List Nat) (pol : Bool) (f : TreeIdx (ds₁ ++ ds₂) → V),
      evalLayered α (ds₁ ++ ds₂) pol f =
        evalLayered
          (fun p => evalLayered α ds₂ (levelPol pol ds₁.length)
            (fun q => f (treeIdxAppend ds₁ ds₂ p q)))
          ds₁ pol id
  | [], _, pol, f => by simp [evalLayered, levelPol, treeIdxAppend]
  | d :: ds₁, ds₂, pol, f => by
    have hpol : levelPol (!pol) ds₁.length = levelPol pol (ds₁.length + 1) := by
      rw [levelPol_succ]; unfold levelPol; split_ifs <;> simp
    cases pol with
    | true =>
      simp only [List.cons_append, evalLayered]
      apply Bool.eq_iff_iff.mpr; simp only [List.any_eq_true]
      exact exists_congr (fun i => and_congr_right (fun _ => by
        rw [evalLayered_append α ds₁ ds₂ false (fun idx => f (i, idx))]
        simp only [Bool.not_true] at hpol; rw [hpol]
        exact Bool.eq_iff_iff.mp (evalLayered_congr _ _ ds₁ false _ _ (fun _ => rfl))))
    | false =>
      simp only [List.cons_append, evalLayered]
      apply Bool.eq_iff_iff.mpr; simp only [List.all_eq_true]
      exact forall_congr' (fun i => imp_congr_right (fun _ => by
        rw [evalLayered_append α ds₁ ds₂ true (fun idx => f (i, idx))]
        simp only [Bool.not_false] at hpol; rw [hpol]
        exact Bool.eq_iff_iff.mp (evalLayered_congr _ _ ds₁ true _ _ (fun _ => rfl))))

/-- Converts a `TreeIdx (ws.map (2 ^ ·))` into a fixed-width tuple of words matching `ws`. -/
def treeIdxToWords : (ws : List Nat) → TreeIdx (ws.map (2 ^ ·)) → List Word
  | [], () => []
  | w :: ws, (i, rest) => natToBits w i.val :: treeIdxToWords ws rest

/-- `treeIdxToWords` produces tuples of exact widths `ws` and is injective. -/
theorem treeIdxToWords_props :
    ∀ (ws : List Nat),
      (∀ idx : TreeIdx (ws.map (2 ^ ·)), (treeIdxToWords ws idx).map List.length = ws) ∧
      Function.Injective (treeIdxToWords ws)
  | [] => ⟨fun () => rfl, fun () () _ => rfl⟩
  | w :: ws => by
    obtain ⟨hlen, hinj⟩ := treeIdxToWords_props ws
    refine ⟨fun (i, rest) => by simp [treeIdxToWords, hlen rest], fun (i₁, r₁) (i₂, r₂) h => ?_⟩
    simp only [treeIdxToWords, List.cons.injEq] at h
    have hi : i₁ = i₂ := Fin.ext (by
      have h1 := congrArg bitsToNat h.1
      rw [bitsToNat_natToBits_of_lt i₁.isLt, bitsToNat_natToBits_of_lt i₂.isLt] at h1
      exact h1)
    exact Prod.ext hi (hinj h.2)

/-- Exact equivalence between `evalKoTree ws pol leaf acc` and `evalLayered`. -/
theorem evalKoTree_eq_evalLayered (ws : List Nat) (pol : Bool) (leaf : List Word → Bool)
    (acc : List Word) :
    evalKoTree ws pol leaf acc =
      evalLayered leaf (ws.map (2 ^ ·)) pol (fun idx => acc ++ treeIdxToWords ws idx) := by
  induction ws generalizing pol acc with
  | nil =>
    change leaf acc = leaf (acc ++ [])
    rw [List.append_nil]
  | cons w ws ih =>
    cases pol with
    | true =>
      change (wordsOfLen w).any (fun y => evalKoTree ws false leaf (acc ++ [y])) =
        (List.finRange (2 ^ w)).any (fun i =>
          evalLayered leaf (ws.map (2 ^ ·)) false
            (fun idx => acc ++ (natToBits w i.val :: treeIdxToWords ws idx)))
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, mem_wordsOfLen_iff, List.mem_finRange, true_and]
      refine ⟨fun ⟨y, hy, hrec⟩ => ?_, fun ⟨i, hrec⟩ => ?_⟩
      · refine ⟨⟨bitsToNat y, hy ▸ bitsToNat_lt_pow y⟩, ?_⟩
        have hnb : natToBits w (bitsToNat y) = y := by rw [← hy]; exact natToBits_bitsToNat y
        rw [ih false (acc ++ [y])] at hrec
        simpa [hnb, List.append_assoc] using hrec
      · refine ⟨natToBits w i.val, natToBits_length w i.val, ?_⟩
        rw [ih false (acc ++ [natToBits w i.val])]
        simpa [List.append_assoc] using hrec
    | false =>
      change (wordsOfLen w).all (fun y => evalKoTree ws true leaf (acc ++ [y])) =
        (List.finRange (2 ^ w)).all (fun i =>
          evalLayered leaf (ws.map (2 ^ ·)) true
            (fun idx => acc ++ (natToBits w i.val :: treeIdxToWords ws idx)))
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true, mem_wordsOfLen_iff, List.mem_finRange]
      refine ⟨fun hall i _ => ?_, fun hall y hy => ?_⟩
      · have h1 := hall (natToBits w i.val) (natToBits_length w i.val)
        rw [ih true (acc ++ [natToBits w i.val])] at h1
        simpa [List.append_assoc] using h1
      · have h1 := hall ⟨bitsToNat y, hy ▸ bitsToNat_lt_pow y⟩ trivial
        have hnb : natToBits w (bitsToNat y) = y := by rw [← hy]; exact natToBits_bitsToNat y
        rw [ih true (acc ++ [y])]
        simpa [hnb, List.append_assoc] using h1

/-- Helper: right distributivity of `Nat` multiplication over `Finset.sum`. -/
theorem finset_sum_mul_nat {α : Type*} (s : Finset α) (f : α → Nat) (c : Nat) :
    (∑ x ∈ s, f x) * c = ∑ x ∈ s, (f x * c) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, add_mul, ih]

/-- Helper: product of positive naturals over a `Finset` is positive. -/
theorem finset_prod_pos_nat {α : Type*} (s : Finset α) (f : α → Nat) (h : ∀ x ∈ s, 0 < f x) :
    0 < ∏ x ∈ s, f x := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons]
    exact Nat.mul_pos (h a (Finset.mem_cons_self a s))
      (ih (fun x hx => h x (Finset.mem_cons_of_mem hx)))

/-- A finite family of uniform layered trees sharing bottom gate polarity `botPol` and having
pairwise disjoint oracle addresses across all leaves. -/
structure LayeredFamily where
  -- Number of active trees in the family.
  count : Nat
  -- Dimensions strictly above the bottom two levels.
  prefDims : Fin count → List Nat
  -- Parent-level fan-in `M_a`.
  parentDim : Fin count → Nat
  -- Bottom-level fan-in `m_a`.
  botDim : Fin count → Nat
  -- Top gate polarity (`true` = OR, `false` = AND).
  topPol : Fin count → Bool
  -- Oracle address assigned to each leaf `(pref, parentIdx, botIdx)`.
  addr : (a : Fin count) → TreeIdx (prefDims a ++ [parentDim a, botDim a]) → Word

/-- Predicate asserting that all leaves across a `LayeredFamily` have pairwise distinct words. -/
def LayeredFamily.DisjointLeaves (F : LayeredFamily) : Prop :=
  Function.Injective (fun p : (a : Fin F.count) ×
    TreeIdx (F.prefDims a ++ [F.parentDim a, F.botDim a]) => F.addr p.1 p.2)

/-- Membership of a word `w` in the union of leaves of `F`. -/
def LayeredFamily.HasLeaf (F : LayeredFamily) (w : Word) : Prop :=
  ∃ (a : Fin F.count) (idx : TreeIdx (F.prefDims a ++ [F.parentDim a, F.botDim a])),
    F.addr a idx = w

/-- Block identifier `(tree, prefix, parentIdx)` in a `LayeredFamily`. -/
abbrev LayeredFamily.BlkId (F : LayeredFamily) :=
  (a : Fin F.count) × TreeIdx (F.prefDims a) × Fin (F.parentDim a)

/-- Sub-block identifier `(tree, prefix, subIdx)` for thinning stride `L`. -/
abbrev LayeredFamily.SubId (F : LayeredFamily) (L : Nat) :=
  (a : Fin F.count) × TreeIdx (F.prefDims a) × Fin (F.parentDim a / L)

/-- Helper: sum of naturals bounded pointwise by `c` is at most `s.card * c`. -/
theorem finset_sum_le_const_nat {α : Type*} (s : Finset α) (f : α → Nat) (c : Nat)
    (h : ∀ x ∈ s, f x ≤ c) : ∑ x ∈ s, f x ≤ s.card * c := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.card_cons, add_mul, one_mul, add_comm (s.card * c) c]
    exact Nat.add_le_add (h a (Finset.mem_cons_self a s))
      (ih (fun x hx => h x (Finset.mem_cons_of_mem hx)))

/-- Helper: extracts the bottom-gate word from `(b : F.BlkId, j : Fin (F.botDim b.1))`. -/
def LayeredFamily.leafAt (F : LayeredFamily) (b : F.BlkId) (j : Fin (F.botDim b.1)) : Word :=
  F.addr b.1 (treeIdxAppend (F.prefDims b.1) [F.parentDim b.1, F.botDim b.1] b.2.1 (b.2.2, j, ()))

/-- `F.leafAt` depends only on the block and the underlying `Nat` index `j.val`. -/
theorem LayeredFamily.leafAt_congr (F : LayeredFamily) {b₁ b₂ : F.BlkId} (hb : b₁ = b₂)
    {j₁ : Fin (F.botDim b₁.1)} {j₂ : Fin (F.botDim b₂.1)} (hj : j₁.val = j₂.val) :
    F.leafAt b₁ j₁ = F.leafAt b₂ j₂ := by
  subst hb; exact congrArg (F.leafAt b₁) (Fin.ext hj)

/-- `F.leafAt` is injective on `(b : F.BlkId) × Fin (F.botDim b.1)` whenever `F.DisjointLeaves`. -/
theorem LayeredFamily.leafAt_inj {F : LayeredFamily} (hdisj : F.DisjointLeaves) :
    Function.Injective (fun p : (b : F.BlkId) × Fin (F.botDim b.1) => F.leafAt p.1 p.2) := by
  rintro ⟨⟨a₁, p₁, u₁⟩, j₁⟩ ⟨⟨a₂, p₂, u₂⟩, j₂⟩ heq
  dsimp only [LayeredFamily.leafAt] at heq
  have hp := hdisj
    (a₁ := ⟨a₁, treeIdxAppend (F.prefDims a₁) [F.parentDim a₁, F.botDim a₁] p₁ (u₁, j₁, ())⟩)
    (a₂ := ⟨a₂, treeIdxAppend (F.prefDims a₂) [F.parentDim a₂, F.botDim a₂] p₂ (u₂, j₂, ())⟩) heq
  have ha : a₁ = a₂ := congrArg Sigma.fst hp
  subst ha
  have hidx : treeIdxAppend (F.prefDims a₁) [F.parentDim a₁, F.botDim a₁] p₁ (u₁, j₁, ()) =
      treeIdxAppend (F.prefDims a₁) [F.parentDim a₁, F.botDim a₁] p₂ (u₂, j₂, ()) :=
    eq_of_heq (Sigma.mk.inj hp).2
  have hsp := congrArg (treeIdxSplit (F.prefDims a₁) [F.parentDim a₁, F.botDim a₁]) hidx
  rw [treeIdxSplit_append, treeIdxSplit_append] at hsp
  rcases Prod.mk.inj hsp with ⟨rfl, htail⟩
  rcases Prod.mk.inj htail with ⟨rfl, htail2⟩
  rcases Prod.mk.inj htail2 with ⟨rfl, _⟩
  rfl

/-- **Single-Round Simultaneous Depth Reduction (`simultaneous_reduction_round`):**
Given a base oracle `A_fix`, an `AltCircuit Word (d + 1) topPolC` (`leafBudget ≤ S`,
`maxWidth ≤ w_cur`), and a `LayeredFamily` `F` of disjoint-leaf trees all sharing bottom
polarity `botPol`, if `s ≥ max w_cur 1`, `Q = 16 * s + 1`, `B ≥ 1`, `L = Q * B` satisfy the
switching and starvation counting bounds, then there exist `A_next` (agreeing with `A_fix`
outside `F.HasLeaf`), a depth-reduced circuit `C' : AltCircuit Word d topPolC` (`maxWidth ≤ s`,
`leafBudget ≤ S`), and thinned leaf maps `addr'` preserving both `C` and every tree in `F`. -/
theorem simultaneous_reduction_round
    (botPol topPolC : Bool) {d S w_cur s B : Nat}
    (A_fix : Oracle) (C : AltCircuit Word (d + 1) topPolC)
    (hS : AltCircuit.leafBudget (d + 1) topPolC C ≤ S)
    (hw : AltCircuit.maxWidth (d + 1) topPolC C ≤ w_cur)
    (hs1 : 1 ≤ s) (hws : w_cur ≤ s) (hB1 : 1 ≤ B) (h4S : 4 * S < 4 ^ s)
    (F : LayeredFamily) (hdisj : F.DisjointLeaves)
    (hpol : ∀ a : Fin F.count, levelPol (F.topPol a) ((F.prefDims a).length + 1) = botPol)
    (hm1 : ∀ a : Fin F.count, 1 ≤ F.botDim a)
    (hsumQ : ∑ a : Fin F.count,
      (((F.prefDims a).prod * F.parentDim a : Nat) : ℚ) / (F.botDim a : ℚ) ≤ (1 : ℚ) / 2)
    (hsubB : 2 * (∑ a : Fin F.count, (F.prefDims a).prod * (F.parentDim a / ((16 * s + 1) * B))) <
      2 ^ B) :
    let Q := 16 * s + 1
    let L := Q * B
    ∃ (A_next : Oracle)
      (C' : AltCircuit Word d topPolC)
      (addr' : (a : Fin F.count) → TreeIdx (F.prefDims a ++ [F.parentDim a / L]) → Word),
      (∀ w : Word, ¬F.HasLeaf w → A_next w = A_fix w) ∧
      (∀ a idx, ∃ orig, F.addr a orig = addr' a idx) ∧
      Function.Injective (fun p : (a : Fin F.count) ×
        TreeIdx (F.prefDims a ++ [F.parentDim a / L]) => addr' p.1 p.2) ∧
      AltCircuit.maxWidth d topPolC C' ≤ s ∧
      AltCircuit.leafBudget d topPolC C' ≤ S ∧
      ∀ A : Oracle,
        (∀ w : Word, (∀ a idx, addr' a idx ≠ w) → A w = A_next w) →
        AltCircuit.eval A d topPolC C' = AltCircuit.eval A (d + 1) topPolC C ∧
        ∀ a : Fin F.count,
          evalLayered A (F.prefDims a ++ [F.parentDim a / L]) (F.topPol a) (addr' a) =
            evalLayered A (F.prefDims a ++ [F.parentDim a, F.botDim a]) (F.topPol a) (F.addr a) := by
  classical
  intro Q L
  let eBlk : F.BlkId ≃ Fin (Fintype.card F.BlkId) := Fintype.equivFin F.BlkId
  let R := Fintype.card F.BlkId
  let m : Fin R → Nat := fun i => F.botDim (eBlk.symm i).1
  have hm : ∀ i : Fin R, 1 ≤ m i := fun i => hm1 (eBlk.symm i).1
  have hsum_blk : ∑ i : Fin R, ((1 : ℚ) / (m i : ℚ)) ≤ (1 : ℚ) / 2 := by
    rw [Fintype.sum_equiv eBlk.symm _ (fun b : F.BlkId => ((1 : ℚ) / (F.botDim b.1 : ℚ))) (fun _ => rfl),
      Fintype.sum_sigma]
    have h2 : ∑ a : Fin F.count, ∑ _ : TreeIdx (F.prefDims a) × Fin (F.parentDim a),
        ((1 : ℚ) / (F.botDim a : ℚ)) =
        ∑ a : Fin F.count, (((F.prefDims a).prod * F.parentDim a : Nat) : ℚ) / (F.botDim a : ℚ) := by
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, card_treeIdx, Fintype.card_fin,
        nsmul_eq_mul, mul_one_div]
    rw [h2]; exact hsumQ
  let blkWord : BlockVar m → Word := fun ⟨i, j⟩ => F.leafAt (eBlk.symm i) j
  have hblkWord_inj : Function.Injective blkWord := by
    intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
    dsimp only [blkWord] at heq
    have hp := F.leafAt_inj hdisj (a₁ := ⟨eBlk.symm i₁, j₁⟩) (a₂ := ⟨eBlk.symm i₂, j₂⟩) heq
    have hi : i₁ = i₂ := eBlk.symm.injective (congrArg Sigma.fst hp)
    subst hi
    exact Sigma.ext rfl (Sigma.mk.inj hp).2
  let subIn : Word → Sum Bool (BlockVar m) := fun w =>
    if h : ∃ v : BlockVar m, blkWord v = w then .inr (Classical.choose h) else .inl (A_fix w)
  let C_blk : AltCircuit (BlockVar m) (d + 1) topPolC := AltCircuit.subst subIn (d + 1) topPolC C
  have hC_blk := AltCircuit.subst_spec subIn (d + 1) topPolC C
  let badCirc : Finset (Omega m Q) :=
    (AltCircuit.bottomLeaves (d + 1) topPolC C_blk).toFinset.biUnion fun leaf =>
      let Fdnf := if leaf.1 then leaf.2 else leaf.2.map (List.map Lit.neg)
      Finset.univ.filter (fun ω : Omega m Q => cdtAux botPol (cleanDNF Fdnf) ω s (fun _ => none) [] = none)
  let subIdx (a : Fin F.count) (u : Fin (F.parentDim a / L)) (v : Fin L) : Fin (F.parentDim a) :=
    ⟨u.val * L + v.val, by
      have hu : (u.val + 1) * L ≤ F.parentDim a :=
        le_trans (Nat.mul_le_mul_right L u.isLt) (Nat.div_mul_le_self (F.parentDim a) L)
      have hv : v.val < L := v.isLt; nlinarith⟩
  let subSet : F.SubId L → Finset (Fin R) := fun ⟨a, pref, u⟩ =>
    Finset.univ.image (fun v : Fin L => eBlk ⟨a, pref, subIdx a u v⟩)
  have hsubSet_card : ∀ sb : F.SubId L, (subSet sb).card = Q * B := by
    rintro ⟨a, pref, u⟩; dsimp only [subSet]
    rw [Finset.card_image_of_injective _ (fun v₁ v₂ hv => by
      have h1 := congrArg (fun x : F.BlkId => x.2.2.val) (eBlk.injective hv)
      dsimp only [subIdx] at h1; exact Fin.ext (by omega))]
    simp [L]
  let starvedAll : Finset (Omega m Q) :=
    Finset.univ.biUnion fun sb : F.SubId L =>
      Finset.univ.filter (fun ω : Omega m Q => ∀ i ∈ subSet sb, (ω i).isStar = false)
  have hbad_card : badCirc.card * 4 ^ s ≤ 2 * S * Fintype.card (Omega m Q) := by
    have hbi := Finset.card_biUnion_le (s := (AltCircuit.bottomLeaves (d + 1) topPolC C_blk).toFinset)
      (t := fun leaf => Finset.univ.filter (fun ω : Omega m Q =>
        cdtAux botPol (cleanDNF (if leaf.1 then leaf.2 else leaf.2.map (List.map Lit.neg))) ω s
          (fun _ => none) [] = none))
    have hsum_le : (∑ leaf ∈ (AltCircuit.bottomLeaves (d + 1) topPolC C_blk).toFinset,
        (Finset.univ.filter (fun ω : Omega m Q =>
          cdtAux botPol (cleanDNF (if leaf.1 then leaf.2 else leaf.2.map (List.map Lit.neg)))
            ω s (fun _ => none) [] = none)).card) * 4 ^ s ≤
        (AltCircuit.bottomLeaves (d + 1) topPolC C_blk).toFinset.card * (2 * Fintype.card (Omega m Q)) := by
      rw [finset_sum_mul_nat]
      exact finset_sum_le_const_nat _ _ _ (fun leaf hleaf => by
        rw [List.mem_toFinset] at hleaf
        exact het_block_switching botPol m hm hs1 hws hsum_blk leaf.1 leaf.2
          (le_trans (AltCircuit.bottomLeaves_maxWidth (d + 1) topPolC C_blk leaf hleaf)
            (le_trans hC_blk.2.1 hw)))
    have hcnt : (AltCircuit.bottomLeaves (d + 1) topPolC C_blk).toFinset.card ≤ S :=
      le_trans (List.toFinset_card_le _) (by
        rw [AltCircuit.bottomLeaves_length]
        exact le_trans (AltCircuit.bottomCount_le_leafBudget _ _ _) (by rw [hC_blk.2.2]; exact hS))
    calc badCirc.card * 4 ^ s ≤ _ := Nat.mul_le_mul_right (4 ^ s) hbi
      _ ≤ _ := hsum_le
      _ ≤ S * (2 * Fintype.card (Omega m Q)) := Nat.mul_le_mul_right _ hcnt
      _ = 2 * S * Fintype.card (Omega m Q) := by ring
  have hstarv_card : starvedAll.card * 2 ^ B ≤
      (∑ a : Fin F.count, (F.prefDims a).prod * (F.parentDim a / L)) * Fintype.card (Omega m Q) := by
    have hbi := Finset.card_biUnion_le (s := (Finset.univ : Finset (F.SubId L)))
      (t := fun sb => Finset.univ.filter (fun ω : Omega m Q => ∀ i ∈ subSet sb, (ω i).isStar = false))
    have hsum_le : (∑ sb : F.SubId L,
        (Finset.univ.filter (fun ω : Omega m Q => ∀ i ∈ subSet sb, (ω i).isStar = false)).card) *
          2 ^ B ≤ Fintype.card (F.SubId L) * Fintype.card (Omega m Q) := by
      rw [finset_sum_mul_nat]
      simpa [Finset.card_univ] using finset_sum_le_const_nat (Finset.univ : Finset (F.SubId L)) _ _
        (fun sb _ => card_starved_subblock_bound m (by omega) (subSet sb) (hsubSet_card sb))
    have hcard_sub : Fintype.card (F.SubId L) = ∑ a : Fin F.count, (F.prefDims a).prod * (F.parentDim a / L) := by
      rw [Fintype.card_sigma]
      exact Finset.sum_congr rfl (fun a _ => by rw [Fintype.card_prod, card_treeIdx, Fintype.card_fin])
    rw [hcard_sub] at hsum_le
    exact le_trans (Nat.mul_le_mul_right (2 ^ B) hbi) hsum_le
  have hOmega_pos : 0 < Fintype.card (Omega m Q) := by
    rw [card_omega m (by omega)]
    exact finset_prod_pos_nat Finset.univ _ (fun i _ => Nat.mul_pos (hm i) (by omega))
  have hgood_exists : ∃ ω : Omega m Q, ω ∉ badCirc ∧ ω ∉ starvedAll := by
    have hlt : (badCirc ∪ starvedAll).card < (Finset.univ : Finset (Omega m Q)).card := by
      rw [Finset.card_univ]
      have hbad2 : 2 * badCirc.card < Fintype.card (Omega m Q) :=
        Nat.lt_of_mul_lt_mul_right (a := 4 ^ s) (by
          have h2 := Nat.mul_lt_mul_of_pos_right h4S hOmega_pos; nlinarith)
      have hst2 : 2 * starvedAll.card < Fintype.card (Omega m Q) :=
        Nat.lt_of_mul_lt_mul_right (a := 2 ^ B) (by
          have h2 := Nat.mul_lt_mul_of_pos_right hsubB hOmega_pos; nlinarith)
      have hunion := Finset.card_union_le badCirc starvedAll; omega
    obtain ⟨ω, _, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [Finset.mem_union, not_or] at hnot
    exact ⟨ω, hnot.1, hnot.2⟩
  obtain ⟨ω, hω_circ, hω_starv⟩ := hgood_exists
  have hsw : SwitchesCircuit botPol s C_blk ω := by
    intro leaf hleaf; dsimp only
    cases hdt : cdtAux botPol (cleanDNF (if leaf.1 then leaf.2 else leaf.2.map (List.map Lit.neg)))
        ω s (fun _ => none) [] with
    | some _ => rfl
    | none =>
      exfalso; apply hω_circ; rw [Finset.mem_biUnion]
      exact ⟨leaf, List.mem_toFinset.mpr hleaf, by simp [hdt]⟩
  have hsurv : ∀ sb : F.SubId L, ∃ v : Fin L, (ω (eBlk ⟨sb.1, sb.2.1, subIdx sb.1 sb.2.2 v⟩)).isStar = true := by
    intro sb; by_contra hnone; push Not at hnone; apply hω_starv
    rw [Finset.mem_biUnion]; refine ⟨sb, Finset.mem_univ sb, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro i hi; rcases sb with ⟨a, pref, u⟩
    simp only [subSet, Finset.mem_image, Finset.mem_univ, true_and] at hi
    rcases hi with ⟨v, rfl⟩
    cases hs_i : (ω (eBlk ⟨a, pref, subIdx a u v⟩)).isStar with
    | false => rfl
    | true => exact absurd hs_i (hnone v)
  let chosenV : F.SubId L → Fin L := fun sb => Classical.choose (hsurv sb)
  let chosenBlk : F.SubId L → Fin R := fun sb => eBlk ⟨sb.1, sb.2.1, subIdx sb.1 sb.2.2 (chosenV sb)⟩
  have hchosen_star : ∀ sb, (ω (chosenBlk sb)).isStar = true := fun sb => Classical.choose_spec (hsurv sb)
  have hchosen_inj : Function.Injective chosenBlk := by
    rintro ⟨a₁, p₁, u₁⟩ ⟨a₂, p₂, u₂⟩ heq
    have hblk := eBlk.injective heq
    have ha : a₁ = a₂ := congrArg Sigma.fst hblk
    subst ha
    have hpair := Prod.mk.inj (eq_of_heq (Sigma.mk.inj hblk).2)
    have hp : p₁ = p₂ := hpair.1
    subst hp
    have hval : u₁.val * L + (chosenV ⟨a₁, p₁, u₁⟩).val = u₂.val * L + (chosenV ⟨a₁, p₁, u₂⟩).val :=
      congrArg Fin.val hpair.2
    have hLpos : 0 < L := Nat.mul_pos (by omega) hB1
    have hd1 : (u₁.val * L + (chosenV ⟨a₁, p₁, u₁⟩).val) / L = u₁.val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hLpos, Nat.div_eq_of_lt (chosenV _).isLt]; omega
    have hd2 : (u₂.val * L + (chosenV ⟨a₁, p₁, u₂⟩).val) / L = u₂.val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hLpos, Nat.div_eq_of_lt (chosenV _).isLt]; omega
    have hdiv := congrArg (· / L) hval
    rw [hd1, hd2] at hdiv
    have hu : u₁ = u₂ := Fin.ext hdiv
    subst hu; rfl
  let starWord (i : Fin R) : Word :=
    match ω i with | .star j => blkWord ⟨i, j⟩ | .kill _ _ => []
  let addr' : (a : Fin F.count) → TreeIdx (F.prefDims a ++ [F.parentDim a / L]) → Word := fun a idx =>
    let (pref, u, ()) := treeIdxSplit (F.prefDims a) [F.parentDim a / L] idx
    starWord (chosenBlk ⟨a, pref, u⟩)
  have haddr'_orig : ∀ a idx, ∃ orig, F.addr a orig = addr' a idx := by
    intro a idx; dsimp only [addr']
    rcases treeIdxSplit (F.prefDims a) [F.parentDim a / L] idx with ⟨pref, u, ⟨⟩⟩
    set sb : F.SubId L := ⟨a, pref, u⟩
    cases hω : ω (chosenBlk sb) with
    | kill _ _ => exfalso; have := hchosen_star sb; rw [hω] at this; exact Bool.noConfusion this
    | star j =>
      have hsym : eBlk.symm (chosenBlk sb) = ⟨a, pref, subIdx a u (chosenV sb)⟩ :=
        Equiv.symm_apply_apply eBlk _
      have hj' : j.val < F.botDim a := by simpa [m, hsym] using j.isLt
      refine ⟨treeIdxAppend (F.prefDims a) [F.parentDim a, F.botDim a] pref
        (subIdx a u (chosenV sb), ⟨j.val, hj'⟩, ()), ?_⟩
      dsimp only [starWord]; rw [hω]; dsimp only [blkWord]
      exact F.leafAt_congr hsym.symm rfl
  have haddr'_inj : Function.Injective (fun p : (a : Fin F.count) ×
      TreeIdx (F.prefDims a ++ [F.parentDim a / L]) => addr' p.1 p.2) := by
    rintro ⟨a₁, idx₁⟩ ⟨a₂, idx₂⟩ heq
    dsimp only [addr'] at heq
    rcases hsp1 : treeIdxSplit (F.prefDims a₁) [F.parentDim a₁ / L] idx₁ with ⟨p₁, u₁, ⟨⟩⟩
    rcases hsp2 : treeIdxSplit (F.prefDims a₂) [F.parentDim a₂ / L] idx₂ with ⟨p₂, u₂, ⟨⟩⟩
    rw [hsp1, hsp2] at heq
    cases hω1 : ω (chosenBlk ⟨a₁, p₁, u₁⟩) with
    | kill _ _ => exfalso; have := hchosen_star ⟨a₁, p₁, u₁⟩; rw [hω1] at this; exact Bool.noConfusion this
    | star j₁ =>
      cases hω2 : ω (chosenBlk ⟨a₂, p₂, u₂⟩) with
      | kill _ _ => exfalso; have := hchosen_star ⟨a₂, p₂, u₂⟩; rw [hω2] at this; exact Bool.noConfusion this
      | star j₂ =>
        dsimp only [starWord] at heq; rw [hω1, hω2] at heq; dsimp only at heq
        have hv := hblkWord_inj (a₁ := ⟨chosenBlk ⟨a₁, p₁, u₁⟩, j₁⟩)
          (a₂ := ⟨chosenBlk ⟨a₂, p₂, u₂⟩, j₂⟩) heq
        have hsb := hchosen_inj (congrArg Sigma.fst hv)
        cases hsb
        have hidx : idx₁ = idx₂ := by
          rw [← treeIdxAppend_split (F.prefDims a₁) [F.parentDim a₁ / L] idx₁,
            ← treeIdxAppend_split (F.prefDims a₁) [F.parentDim a₁ / L] idx₂, hsp1, hsp2]
        subst hidx; rfl
  let subOut : Fin R → Sum Bool Word := fun i =>
    if (∃ sb : F.SubId L, chosenBlk sb = i) then
      match ω i with | .star j => .inr (blkWord ⟨i, j⟩) | .kill _ _ => .inl botPol
    else .inl botPol
  let C' : AltCircuit Word d topPolC := AltCircuit.subst subOut d topPolC (mergeCircuit botPol s ω d topPolC C_blk)
  let A_next : Oracle := fun w =>
    if h : ∃ v : BlockVar m, blkWord v = w then extendStar botPol ω (fun _ => botPol) (Classical.choose h)
    else A_fix w
  have hC'_spec := AltCircuit.subst_spec subOut d topPolC (mergeCircuit botPol s ω d topPolC C_blk)
  have hmerge := mergeCircuit_spec botPol s ω d topPolC C_blk hsw
  dsimp only at hmerge
  refine ⟨A_next, C', addr', ?_, haddr'_orig, haddr'_inj, le_trans hC'_spec.2.1 hmerge.2, ?_, ?_⟩
  · intro w hnot; dsimp only [A_next]
    split_ifs with hex
    · exfalso; rcases hex with ⟨⟨i, j⟩, hw⟩
      exact hnot ⟨(eBlk.symm i).1,
        treeIdxAppend (F.prefDims (eBlk.symm i).1)
          [F.parentDim (eBlk.symm i).1, F.botDim (eBlk.symm i).1]
          (eBlk.symm i).2.1 ((eBlk.symm i).2.2, j, ()), hw⟩
    · rfl
  · rw [hC'_spec.2.2]
    exact le_trans (mergeCircuit_leafBudget_le botPol s ω d topPolC C_blk) (by rw [hC_blk.2.2]; exact hS)
  · intro A hA
    let α_A : Fin R → Bool := fun i => match subOut i with | .inl b => b | .inr w => A w
    have hA_blk : ∀ v : BlockVar m, A (blkWord v) = extendStar botPol ω α_A v := by
      rintro ⟨i, j⟩
      by_cases hsurv_v : ∃ sb : F.SubId L, chosenBlk sb = i ∧ ω i = .star j
      · rcases hsurv_v with ⟨sb, hsb, hωi⟩
        unfold extendStar; rw [hωi]
        simp only [↓reduceIte, α_A, subOut, show ∃ sb' : F.SubId L, chosenBlk sb' = i from ⟨sb, hsb⟩, hωi]
      · have hnot_addr : ∀ a idx, addr' a idx ≠ blkWord ⟨i, j⟩ := by
          intro a idx heq; dsimp only [addr'] at heq
          rcases hsp : treeIdxSplit (F.prefDims a) [F.parentDim a / L] idx with ⟨pref, u, ⟨⟩⟩
          rw [hsp] at heq
          set sb : F.SubId L := ⟨a, pref, u⟩
          cases hω : ω (chosenBlk sb) with
          | kill _ _ => exfalso; have := hchosen_star sb; rw [hω] at this; exact Bool.noConfusion this
          | star j' =>
            dsimp only [starWord] at heq; rw [hω] at heq; dsimp only at heq
            have hv := hblkWord_inj (a₁ := ⟨chosenBlk sb, j'⟩) (a₂ := ⟨i, j⟩) heq
            have hi_eq : chosenBlk sb = i := congrArg Sigma.fst hv
            subst hi_eq
            have hj_eq : j' = j := eq_of_heq (Sigma.mk.inj hv).2
            subst hj_eq; exact hsurv_v ⟨sb, rfl, hω⟩
        rw [hA (blkWord ⟨i, j⟩) hnot_addr]
        dsimp only [A_next]
        have hexv : ∃ v : BlockVar m, blkWord v = blkWord ⟨i, j⟩ := ⟨⟨i, j⟩, rfl⟩
        have hch : Classical.choose hexv = ⟨i, j⟩ := hblkWord_inj (Classical.choose_spec hexv)
        simp only [hexv, ↓reduceDIte, hch]
        unfold extendStar
        cases hωi : ω i with
        | kill _ _ => rfl
        | star j' =>
          dsimp only
          by_cases hj : j = j'
          · subst hj
            have hnot_sb : ¬∃ sb : F.SubId L, chosenBlk sb = i := fun ⟨sb, hsb⟩ => hsurv_v ⟨sb, hsb, hωi⟩
            simp only [↓reduceIte, α_A, subOut, hnot_sb]
          · simp only [hj, ↓reduceIte]
    refine ⟨?_, ?_⟩
    · dsimp only [C']
      rw [hC'_spec.1 A]
      trans (AltCircuit.eval α_A d topPolC (mergeCircuit botPol s ω d topPolC C_blk))
      · congr 1; funext i; dsimp only [α_A]; cases subOut i <;> rfl
      rw [hmerge.1 α_A, hC_blk.1]
      congr 1; funext w; dsimp only [subIn]
      split_ifs with hex
      · dsimp only; rw [← hA_blk, Classical.choose_spec hex]
      · dsimp only; push Not at hex
        have hnot_surv : ∀ a idx, addr' a idx ≠ w := by
          intro a idx heq; dsimp only [addr'] at heq
          rcases hsp : treeIdxSplit (F.prefDims a) [F.parentDim a / L] idx with ⟨pref, u, ⟨⟩⟩
          rw [hsp] at heq
          cases hω : ω (chosenBlk ⟨a, pref, u⟩) with
          | kill _ _ => exfalso; have := hchosen_star ⟨a, pref, u⟩; rw [hω] at this; exact Bool.noConfusion this
          | star j =>
            dsimp only [starWord] at heq; rw [hω] at heq; dsimp only at heq
            exact hex ⟨chosenBlk ⟨a, (pref, u)⟩, j⟩ heq
        rw [hA w hnot_surv]
        dsimp only [A_next]
        simp only [show ¬∃ v : BlockVar m, blkWord v = w from fun ⟨v, hv⟩ => hex v hv, ↓reduceDIte]
    · intro a
      rw [evalLayered_append A (F.prefDims a) [F.parentDim a / L] (F.topPol a),
        evalLayered_append A (F.prefDims a) [F.parentDim a, F.botDim a] (F.topPol a)]
      apply evalLayered_congr
      intro pref
      simp only [id_eq]
      have hbot_pol : levelPol (F.topPol a) ((F.prefDims a).length + 1) = botPol := hpol a
      have hpar_pol : levelPol (F.topPol a) (F.prefDims a).length = !botPol := by
        rw [levelPol_succ] at hbot_pol
        cases hlp : levelPol (F.topPol a) (F.prefDims a).length <;> cases botPol <;> simp_all
      rw [hpar_pol]
      have hblk_val : ∀ pIdx : Fin (F.parentDim a),
          let i := eBlk ⟨a, pref, pIdx⟩
          evalLayered A [F.botDim a] botPol
            (fun idx : TreeIdx [F.botDim a] =>
              F.addr a (treeIdxAppend (F.prefDims a) [F.parentDim a, F.botDim a] pref (pIdx, idx))) =
            match ω i with | .star _ => α_A i | .kill _ _ => botPol := by
        intro pIdx i
        have hsym : eBlk.symm i = ⟨a, pref, pIdx⟩ := Equiv.symm_apply_apply eBlk _
        have hmi : m i = F.botDim a := by simp [m, hsym]
        have hleaf_eq : ∀ j : Fin (F.botDim a),
            A (F.addr a (treeIdxAppend (F.prefDims a) [F.parentDim a, F.botDim a] pref (pIdx, j, ()))) =
              extendStar botPol ω α_A ⟨i, ⟨j.val, by omega⟩⟩ := by
          intro j
          rw [← hA_blk ⟨i, ⟨j.val, by omega⟩⟩]
          exact congrArg A (F.leafAt_congr hsym.symm rfl)
        cases botPol with
        | true =>
          simp only [evalLayered]
          apply Bool.eq_iff_iff.mpr
          simp only [List.any_eq_true, List.mem_finRange, true_and, hleaf_eq]
          cases hωi : ω i with
          | star j₀ =>
            refine ⟨fun ⟨j, hj⟩ => ?_, fun hα => ⟨⟨j₀.val, by omega⟩, ?_⟩⟩
            · unfold extendStar at hj; rw [hωi] at hj; dsimp only at hj
              split_ifs at hj; exact hj; exact Bool.noConfusion hj
            · unfold extendStar; rw [hωi]; simp [hα]
          | kill j₀ c =>
            refine ⟨fun _ => rfl, fun _ => ⟨⟨j₀.val, by omega⟩, ?_⟩⟩
            unfold extendStar; rw [hωi]; simp
        | false =>
          simp only [evalLayered]
          apply Bool.eq_iff_iff.mpr
          simp only [List.all_eq_true, List.mem_finRange, hleaf_eq]
          cases hωi : ω i with
          | star j₀ =>
            refine ⟨fun hall => ?_, fun hα j _ => ?_⟩
            · have h1 := hall ⟨j₀.val, by omega⟩ trivial
              unfold extendStar at h1; rw [hωi] at h1; simpa using h1
            · unfold extendStar; rw [hωi]; dsimp only; split_ifs <;> simp [hα]
          | kill j₀ c =>
            refine ⟨fun hall => ?_, fun h => Bool.noConfusion h⟩
            have h1 := hall ⟨j₀.val, by omega⟩ trivial
            unfold extendStar at h1; rw [hωi] at h1; simp at h1
      have hparent_step : ∀ pIdx : Fin (F.parentDim a),
          let i := eBlk ⟨a, pref, pIdx⟩
          (match ω i with | .star _ => α_A i | .kill _ _ => botPol) =
            if h : ∃ u : Fin (F.parentDim a / L), chosenBlk ⟨a, pref, u⟩ = i then
              A (addr' a (treeIdxAppend (F.prefDims a) [F.parentDim a / L] pref (Classical.choose h, ())))
            else botPol := by
        intro pIdx i
        split_ifs with hu
        · set u := Classical.choose hu
          have hu_eq : chosenBlk ⟨a, pref, u⟩ = i := Classical.choose_spec hu
          cases hω : ω i with
          | kill _ _ =>
            exfalso; have := hchosen_star ⟨a, pref, u⟩; rw [hu_eq, hω] at this; exact Bool.noConfusion this
          | star j =>
            dsimp only [α_A, subOut, addr']
            rw [treeIdxSplit_append]
            simp only [show ∃ sb : F.SubId L, chosenBlk sb = i from ⟨⟨a, pref, u⟩, hu_eq⟩, ↓reduceIte,
              hω, starWord, hu_eq]
        · cases hω : ω i with
          | kill _ _ => rfl
          | star _ =>
            have hnot_sb : ¬∃ sb : F.SubId L, chosenBlk sb = i := by
              rintro ⟨⟨a', pref', u'⟩, hsb_eq⟩
              have hblk := eBlk.injective hsb_eq
              have ha' : a' = a := congrArg Sigma.fst hblk
              subst ha'
              have hp' : pref' = pref := (Prod.mk.inj (eq_of_heq (Sigma.mk.inj hblk).2)).1
              subst hp'
              exact hu ⟨u', hsb_eq⟩
            simp only [α_A, subOut, hnot_sb, ↓reduceIte]
      have heq_u : ∀ u : Fin (F.parentDim a / L),
          let pIdx := subIdx a u (chosenV ⟨a, pref, u⟩)
          evalLayered A [F.botDim a] botPol
            (fun idx : TreeIdx [F.botDim a] =>
              F.addr a (treeIdxAppend (F.prefDims a) [F.parentDim a, F.botDim a] pref (pIdx, idx))) =
            A (addr' a (treeIdxAppend (F.prefDims a) [F.parentDim a / L] pref (u, ()))) := by
        intro u pIdx
        rw [hblk_val pIdx, hparent_step pIdx]
        have hex : ∃ u' : Fin (F.parentDim a / L), chosenBlk ⟨a, pref, u'⟩ = eBlk ⟨a, pref, pIdx⟩ :=
          ⟨u, rfl⟩
        have hch : Classical.choose hex = u := by
          have h1 : chosenBlk ⟨a, pref, Classical.choose hex⟩ = chosenBlk ⟨a, pref, u⟩ :=
            Classical.choose_spec hex
          have h2 := hchosen_inj h1
          exact (Prod.mk.inj (eq_of_heq (Sigma.mk.inj h2).2)).2
        simp only [hex, ↓reduceDIte, hch]
      cases botPol with
      | true =>
        simp only [Bool.not_true, evalLayered]
        apply Bool.eq_iff_iff.mpr
        simp only [List.all_eq_true, List.mem_finRange]
        refine ⟨fun hall pIdx _ => ?_, fun hall u _ => ?_⟩
        · have h1 := hblk_val pIdx; have h2 := hparent_step pIdx
          simp only [evalLayered] at h1
          rw [h1, h2]
          split_ifs with hu
          · exact hall (Classical.choose hu) trivial
          · rfl
        · have h1 := heq_u u; simp only [evalLayered] at h1
          rw [← h1]; exact hall (subIdx a u (chosenV ⟨a, pref, u⟩)) trivial
      | false =>
        simp only [Bool.not_false, evalLayered]
        apply Bool.eq_iff_iff.mpr
        simp only [List.any_eq_true, List.mem_finRange, true_and]
        refine ⟨fun ⟨u, hu⟩ => ⟨subIdx a u (chosenV ⟨a, pref, u⟩), ?_⟩, fun ⟨pIdx, hp⟩ => ?_⟩
        · have h1 := heq_u u; simp only [evalLayered] at h1; rw [h1]; exact hu
        · have h1 := hblk_val pIdx; have h2 := hparent_step pIdx
          simp only [evalLayered] at h1
          rw [h1, h2] at hp
          split_ifs at hp with hu
          exact ⟨Classical.choose hu, hp⟩

end PNP.Ko88


