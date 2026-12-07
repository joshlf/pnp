/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.OH91FeasibleClosureOpsCore

/-!
# Ogiwara–Hemachandra (1991): Unconditional Algebraic Closures of Counting and Witness Classes

This module proves **Flagship Theorem 1** of Mitsunori Ogiwara and Lane A. Hemachandra,
*"A complexity theory for feasible closure properties"*, *Proceedings of the 6th Annual Structure
in Complexity Theory Conference (SCT '91)*, pp. 16–29 (1991), `doi:10.1109/sct.1991.160240`
(journal version *J. Comput. System Sci.* 46(3):295–325, 1993), establishing the unconditional
feasible closure properties of concrete witness-counting classes:

1. **Concrete `PolyVerifier` Counting Algebra (Section 1):**
   Constructs physical clocked `BinaryMachine` polynomial-time verifiers (`verConst`, `verOfP`,
   `verCompl`, `verSum`, `verProd`, `verSucc`, `verPrecomp`, `verIfP`, `verThreshold`,
   `verOneHotSum`, `verTupleProd`) together with their exact witness-count identities (`0/1`,
   `2^p - #V`, `#V₁ + #V₂`, `#V₁ · #V₂`, `1 + #V`, `#V(f x)`, `if p x then #V₁ else #V₂`, `f(x)`,
   `∑_{q ∈ qs x} #V(q)`, and `∏_{q ∈ qs x} #V(q)`), plus canonical binary normalization
   (`core_canonicalBits`) for exact threshold arithmetic.
2. **Unconditional `NP` Closures (Section 2):**
   Proves `InNP` is closed under `≤_m^p`, `∪`, `∩`, `Join`, `≤_{dtt}^p`, `≤_{ctt}^p`,
   `PolyUnion`, `PolyInter`, and full monotone truth-table reductions `≤_{pos}^p`
   (`inNP_closed_redPosTT`).
3. **Unconditional `UP` and `FewP` Closures & Polynomial-vs-Constant Conjunction Distinction
   (Section 3):**
   Proves `InUP` is closed under `≤_m^p`, `∩`, `Join`, `P`-partition, and **disjoint union**
   (`inUP_closed_disjoint_union`); proves `InFewP` is closed under `≤_m^p`, `∪`, `∩`, `Join`,
   `≤_{dtt}^p`, and bounded constant-`k` conjunctions (`fewP_closed_bounded_k_conj`), while
   proving unconditionally that naive polynomial-length `≤_{ctt}^p` witness tupling on a
   2-witness `FewP` verifier blows up exponentially to `2 ^ |x|`, exceeding every polynomial
   (`fewP_naive_ctt_product_superpoly`).
4. **Unconditional `⊕P` Full Parity-Ring & Adaptive Turing Closure (Section 4):**
   Proves `InParityP` is closed under `Compl`, `∩`, `∪`, `SymDiff`, `Join`, `≤_m^p`, `≤_{1-tt}^p`,
   `≤_{ctt}^p`, `≤_{dtt}^p`, `≤_{pos}^p`, `≤_{maj}^p`, `≤_{⊕}^p`, `≤_{tt}^p`, AND full adaptive
   polynomial-time Turing reductions `≤_T^p` (`inParityP_closed_redT`, i.e., `P^{⊕P} = ⊕P`, via
   Papadimitriou–Zachos / Ogiwara–Hemachandra parity cancellation of every off-transcript branch).
5. **Unconditional `C=P` Sum-of-Squares `≤_{ctt}^p` and Product-of-Differences `∪` Closures
   (Section 5):**
   Proves the exact non-negative sum-of-squares witness identity
   `∑ (#V(q)^2 + 2·f(q)·(2^{p(q)} - #V(q)) + f(q)^2) = ∑ 2·f(q)·2^{p(q)} ↔ ∀ q, #V(q) = f(q)`
   and constructs the concrete `PolyVerifier` + binary threshold proving unconditionally that
   `InCeqP` is closed under `≤_m^p`, `Join`, `P`-partition, `∩`, `≤_{ctt}^p`
   (`inCeqP_closed_redCTT`), `PolyInter`, AND `∪` (`inCeqP_closed_union`).
-/

set_option autoImplicit false

namespace PNP.OH91CountingClassClosureCore

open PNP.HeytingRefutationLattice (pairWord fstWord sndWord isPairWord
  pairWord_length fstWord_pairWord sndWord_pairWord isPairWord_pairWord
  fstWord_length_le sndWord_length_le pairWord_inj
  bitsToNat bitsToNat_natToBits bitsToNat_lt_two_pow)
open PNP.WindowCollapseAndMetaComplexity (natToBits)
open PNP.HeytingFPBinaryBridge (BMPolyTimeFn CorePolyTimeFn corePolyTimeFn_iff_bmPolyTimeFn
  bmPolyTimeFn_id bmPolyTimeFn_const bmPolyTimeFn_comp bmPolyTimeFn_pair
  bmPolyTimeFn_append bmPolyTimeFn_eq bmPolyTimeFn_ite bmPolyTimeFn_iteBool
  bmPolyTimeFn_fst bmPolyTimeFn_snd bmPolyTimeFn_tailW bmPolyTimeFn_consBit
  bmPolyTimeFn_headBit bmPolyTimeFn_isNil bmPolyTimeFn_isPairWord bmPolyTimeFn_polyBudget
  core_id core_const core_consBit core_headBit core_tailW core_isNil
  core_fst core_snd core_comp core_consBit_of core_tailW_of core_isNil_of
  core_fst_of core_snd_of core_pair core_append core_eq core_ite core_iteBool
  core_loopBits_bounded core_unaryLenMul core_polyBudget core_polyBudget_of)
open PNP.OH91FeasibleClosureOpsCore

/-! ## Section 1: Concrete `PolyVerifier` Counting Algebra and Canonical Binary Arithmetic -/

private theorem isEmpty_pairWord_local (x y : Word) : (pairWord x y).isEmpty = false := by
  cases h : pairWord x y with
  | nil =>
      have hl := pairWord_length x y
      rw [h, List.length_nil] at hl
      omega
  | cons _ _ => rfl

/-- Strip leading `false` bits from a binary word. -/
def stripLeadingFalse : Word → Word
  | [] => []
  | false :: r => stripLeadingFalse r
  | true :: r => true :: r

/-- Canonical little-endian bitstring trimming trailing `false` bits. -/
def trimTrailingFalse (w : Word) : Word :=
  (stripLeadingFalse w.reverse).reverse

private theorem stripLeadingFalse_length_le : ∀ w : Word, (stripLeadingFalse w).length ≤ w.length
  | [] => Nat.le_refl 0
  | false :: r => le_trans (stripLeadingFalse_length_le r) (Nat.le_succ _)
  | true :: _ => Nat.le_refl _

private theorem bitsToNat_append_false : ∀ w : Word, bitsToNat (w ++ [false]) = bitsToNat w
  | [] => rfl
  | b :: bs => by simp [bitsToNat, bitsToNat_append_false bs]

private theorem bitsToNat_trimTrailingFalse (w : Word) :
    bitsToNat (trimTrailingFalse w) = bitsToNat w := by
  unfold trimTrailingFalse
  have haux : ∀ r : Word, bitsToNat (stripLeadingFalse r).reverse = bitsToNat r.reverse := by
    intro r
    induction r with
    | nil => rfl
    | cons b rs ih =>
        cases b with
        | true => rfl
        | false =>
            simp only [stripLeadingFalse, List.reverse_cons, bitsToNat_append_false]
            exact ih
  simpa [List.reverse_reverse] using haux w.reverse

private theorem stripLeadingFalse_no_head_false :
    ∀ r : Word, stripLeadingFalse r = [] ∨ ∃ t, stripLeadingFalse r = true :: t
  | [] => Or.inl rfl
  | false :: r => stripLeadingFalse_no_head_false r
  | true :: r => Or.inr ⟨r, rfl⟩

private theorem natToBits_eq_of_no_trailing_false :
    ∀ w : Word, (w = [] ∨ ∃ p, w = p ++ [true]) → natToBits (bitsToNat w) = w
  | [], _ => by rw [bitsToNat, natToBits]
  | b :: bs, h => by
      cases bs with
      | nil =>
          rcases h with hnil | ⟨p, hp⟩
          · cases hnil
          · cases p with
            | nil =>
                simp only [List.nil_append, List.cons.injEq] at hp
                rw [hp.1]
                change natToBits 1 = [true]
                rw [natToBits]; simp [natToBits]
            | cons _ _ =>
                have hl := congrArg List.length hp
                simp at hl
      | cons c cs =>
          have hsub : (c :: cs) = [] ∨ ∃ p, (c :: cs) = p ++ [true] := by
            rcases h with hnil | ⟨p, hp⟩
            · cases hnil
            · cases p with
              | nil =>
                  have hl := congrArg List.length hp
                  simp at hl
              | cons p0 ps =>
                  simp only [List.cons_append, List.cons.injEq] at hp
                  exact Or.inr ⟨ps, hp.2⟩
          have hpos : 0 < bitsToNat (c :: cs) := by
            rcases hsub with hnil | ⟨p, hp⟩
            · cases hnil
            · rw [hp]
              have haux : ∀ u : Word, 0 < bitsToNat (u ++ [true]) := by
                intro u
                induction u with
                | nil => decide
                | cons _ us ihu => simp only [List.cons_append, bitsToNat]; omega
              exact haux p
          have hbit : bitsToNat (b :: c :: cs) = (if b then 1 else 0) + 2 * bitsToNat (c :: cs) := rfl
          have hposAll : 0 < bitsToNat (b :: c :: cs) := by rw [hbit]; omega
          have hmod : bitsToNat (b :: c :: cs) % 2 = if b then 1 else 0 := by
            rw [hbit]
            cases b with
            | false => simp only [Bool.false_eq_true, ↓reduceIte]; omega
            | true => simp only [↓reduceIte]; omega
          have hdiv : bitsToNat (b :: c :: cs) / 2 = bitsToNat (c :: cs) := by
            rw [hbit]
            cases b with
            | false => simp only [Bool.false_eq_true, ↓reduceIte]; omega
            | true => simp only [↓reduceIte]; omega
          have hih := natToBits_eq_of_no_trailing_false (c :: cs) hsub
          have hne : bitsToNat (b :: c :: cs) ≠ 0 := by omega
          cases hval : bitsToNat (b :: c :: cs) with
          | zero => exact absurd hval hne
          | succ k =>
              rw [natToBits]
              rw [← hval, hmod, hdiv, hih]
              cases b <;> rfl

/-- `trimTrailingFalse w` equals canonical `natToBits (bitsToNat w)`. -/
theorem trimTrailingFalse_eq_natToBits (w : Word) :
    trimTrailingFalse w = natToBits (bitsToNat w) := by
  rw [← bitsToNat_trimTrailingFalse w]
  symm
  apply natToBits_eq_of_no_trailing_false
  unfold trimTrailingFalse
  rcases stripLeadingFalse_no_head_false w.reverse with hnil | ⟨t, ht⟩
  · left; rw [hnil]; rfl
  · right; rw [ht, List.reverse_cons]; exact ⟨t.reverse, rfl⟩

/-- Canonical binary normalization `w ↦ natToBits (bitsToNat w)` lies in `CorePolyTimeFn`. -/
theorem core_canonicalBits :
    CorePolyTimeFn (fun w : Word => natToBits (bitsToNat w)) := by
  let step : Bool → Word → Word → Word := fun _ acc _ =>
    let rem := fstWord acc
    if rem.isEmpty then acc
    else if rem.headD false then acc
    else pairWord rem.tail []
  have hacc : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
  have hrem := core_fst_of hacc
  have hstep : CorePolyTimeFn (fun p =>
      step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of hrem) hacc
      (core_ite (core_comp core_headBit hrem) hacc (core_pair (core_tailW_of hrem) (core_const [])))).of_eq
      fun p => by
        dsimp only [step]
        cases fstWord (fstWord (sndWord p)) with
        | nil => rfl
        | cons b _ => cases b <;> rfl
  have hloop := core_loopBits_bounded core_id (core_pair core_id (core_const [])) hstep
    (fun u acc => ∃ rem, acc = pairWord rem [] ∧ rem.length ≤ u.length) 3 1
    (fun u => ⟨u, rfl, le_rfl⟩)
    (fun u _ acc ⟨rem, haccEq, hlen⟩ => by
      subst haccEq
      refine ⟨by rw [pairWord_length, List.length_nil, Nat.pow_one]; omega, ?_⟩
      cases rem with
      | nil => exact ⟨[], by simp [step], hlen⟩
      | cons b rs =>
          cases b with
          | true => exact ⟨true :: rs, by simp [step], hlen⟩
          | false =>
              exact ⟨rs, by simp [step], by simp only [List.length_cons] at hlen; omega⟩)
  have hfold : ∀ (xs rem u : Word), rem.length ≤ xs.length →
      fstWord (xs.foldl (fun a b => step b a u) (pairWord rem [])) = stripLeadingFalse rem := by
    intro xs
    induction xs with
    | nil =>
        intro rem u hlen
        have hr0 : rem = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
        subst hr0; rfl
    | cons b xs ih =>
        intro rem u hlen
        cases rem with
        | nil =>
            rw [List.foldl_cons]
            have hst : step b (pairWord [] []) u = pairWord [] [] := by simp [step]
            rw [hst, ih [] u (Nat.zero_le _)]
        | cons r0 rs =>
            cases r0 with
            | true =>
                rw [List.foldl_cons]
                have hst : step b (pairWord (true :: rs) []) u = pairWord (true :: rs) [] := by
                  simp [step]
                rw [hst]
                have hconst : ∀ ys : Word,
                    fstWord (ys.foldl (fun a b => step b a u) (pairWord (true :: rs) [])) =
                      true :: rs := by
                  intro ys
                  induction ys with
                  | nil => simp
                  | cons c ys ihy =>
                      rw [List.foldl_cons]
                      have hsc : step c (pairWord (true :: rs) []) u =
                          pairWord (true :: rs) [] := by simp [step]
                      rw [hsc, ihy]
                exact hconst xs
            | false =>
                rw [List.foldl_cons]
                have hst : step b (pairWord (false :: rs) []) u = pairWord rs [] := by simp [step]
                rw [hst]
                exact ih rs u (by simp at hlen; omega)
  have hstrip : CorePolyTimeFn stripLeadingFalse :=
    (core_fst_of hloop).of_eq fun x => hfold x x x le_rfl
  exact (core_comp core_reverse (core_comp hstrip core_reverse)).of_eq fun w =>
    trimTrailingFalse_eq_natToBits w

/-- Left-shifting `natToBits n` by `k` zero bits computes `n * 2 ^ k` in little-endian binary. -/
theorem bitsToNat_shiftLeft (k n : Nat) :
    bitsToNat (List.replicate k false ++ natToBits n) = n * 2 ^ k := by
  induction k with
  | zero => simp [bitsToNat_natToBits]
  | succ k ih =>
      simp only [List.replicate_succ, List.cons_append, bitsToNat, Bool.false_eq_true, ↓reduceIte,
        Nat.zero_add, ih, Nat.pow_succ]
      ring

/-- Constant Boolean `PolyVerifier` (`wLen = 0`, count `1` if `b` else `0`). -/
def verConst (b : Bool) : PolyVerifier where
  eval := fun _ _ => b
  poly := bmPolyTimeFn_const [b]
  wCoeff := 0
  wDeg := 0

/-- Exact witness count of `verConst b`. -/
@[simp] theorem witnessCount_verConst (b : Bool) (x : Word) :
    witnessCount (verConst b) x = if b then 1 else 0 := by
  unfold witnessCount PolyVerifier.wLen verConst
  simp [countWords_zero]

/-- Deterministic `P` language packaged as a `0`-witness-bit `PolyVerifier`. -/
def verOfP (L : Language) (hL : InP L) : PolyVerifier where
  eval := fun x _ => L x
  poly := bmPolyTimeFn_comp hL bmPolyTimeFn_fst
  wCoeff := 0
  wDeg := 0

/-- Exact witness count of `verOfP L hL`: `1` if `L x = true` and `0` if `L x = false`. -/
theorem witnessCount_verOfP (L : Language) (hL : InP L) (x : Word) :
    witnessCount (verOfP L hL) x = if L x then 1 else 0 := by
  unfold witnessCount PolyVerifier.wLen verOfP
  simp [countWords_zero]

/-- Complemented `PolyVerifier` flipping the acceptance bit on every witness. -/
def verCompl (V : PolyVerifier) : PolyVerifier where
  eval := fun x w => !V.eval x w
  poly := (corePolyTimeFn_iff_bmPolyTimeFn _).mp
    (core_notBool ((corePolyTimeFn_iff_bmPolyTimeFn _).mpr V.poly))
  wCoeff := V.wCoeff
  wDeg := V.wDeg

/-- Exact witness count of `verCompl V`: `2 ^ (V.wLen x) - witnessCount V x`. -/
theorem witnessCount_verCompl (V : PolyVerifier) (x : Word) :
    witnessCount (verCompl V) x = 2 ^ (V.wLen x) - witnessCount V x :=
  countWords_compl (V.wLen x) (V.eval x)

/-- Tagged disjoint sum of two `PolyVerifier`s with exact witness count `#V₁(x) + #V₂(x)`. -/
def verSum (V₁ V₂ : PolyVerifier) : PolyVerifier where
  eval := fun x w =>
    match w with
    | [] => false
    | false :: r => (r.drop (V₁.wLen x)).all (!·) && V₁.eval x (r.take (V₁.wLen x))
    | true :: r => (r.drop (V₂.wLen x)).all (!·) && V₂.eval x (r.take (V₂.wLen x))
  poly := by
    have hV₁ : CorePolyTimeFn (fun p => [V₁.eval (fstWord p) (sndWord p)]) :=
      (corePolyTimeFn_iff_bmPolyTimeFn _).mpr V₁.poly
    have hV₂ : CorePolyTimeFn (fun p => [V₂.eval (fstWord p) (sndWord p)]) :=
      (corePolyTimeFn_iff_bmPolyTimeFn _).mpr V₂.poly
    have hx := core_fst
    have hw := core_snd
    have hr := core_tailW_of hw
    have hb₁ : CorePolyTimeFn (fun p => List.replicate (V₁.wLen (fstWord p)) true) :=
      core_comp (core_polyBudget V₁.wCoeff V₁.wDeg) hx
    have hb₂ : CorePolyTimeFn (fun p => List.replicate (V₂.wLen (fstWord p)) true) :=
      core_comp (core_polyBudget V₂.wCoeff V₂.wDeg) hx
    have hbr₁ : CorePolyTimeFn (fun p =>
        [((sndWord p).tail.drop (V₁.wLen (fstWord p))).all (!·) &&
          V₁.eval (fstWord p) ((sndWord p).tail.take (V₁.wLen (fstWord p)))]) :=
      core_andBool
        ((core_comp core_allFalse (core_comp core_dropUnary (core_pair hr hb₁))).of_eq fun p => by
          simp [List.length_replicate])
        ((core_comp hV₁ (core_pair hx (core_comp core_takeUnary (core_pair hr hb₁)))).of_eq fun p => by
          simp [List.length_replicate])
    have hbr₂ : CorePolyTimeFn (fun p =>
        [((sndWord p).tail.drop (V₂.wLen (fstWord p))).all (!·) &&
          V₂.eval (fstWord p) ((sndWord p).tail.take (V₂.wLen (fstWord p)))]) :=
      core_andBool
        ((core_comp core_allFalse (core_comp core_dropUnary (core_pair hr hb₂))).of_eq fun p => by
          simp [List.length_replicate])
        ((core_comp hV₂ (core_pair hx (core_comp core_takeUnary (core_pair hr hb₂)))).of_eq fun p => by
          simp [List.length_replicate])
    refine (corePolyTimeFn_iff_bmPolyTimeFn _).mp ?_
    exact (core_ite (core_isNil_of hw) (core_const [false])
      (core_ite (core_comp core_headBit hw) hbr₂ hbr₁)).of_eq fun p => by
      cases sndWord p with
      | nil => rfl
      | cons b r => cases b <;> rfl
  wCoeff := V₁.wCoeff + V₂.wCoeff + 1
  wDeg := max V₁.wDeg V₂.wDeg

/-- Exact witness count of `verSum V₁ V₂`: literally `witnessCount V₁ x + witnessCount V₂ x`. -/
theorem witnessCount_verSum (V₁ V₂ : PolyVerifier) (x : Word) :
    witnessCount (verSum V₁ V₂) x = witnessCount V₁ x + witnessCount V₂ x := by
  change countWords ((V₁.wCoeff + V₂.wCoeff + 1) * (x.length + 1) ^ max V₁.wDeg V₂.wDeg)
      ((verSum V₁ V₂).eval x) = witnessCount V₁ x + witnessCount V₂ x
  have h1 : 1 ≤ (x.length + 1) ^ max V₁.wDeg V₂.wDeg := one_le_succ_pow x.length _
  have hsum : V₁.wLen x + V₂.wLen x ≤ (V₁.wCoeff + V₂.wCoeff) * (x.length + 1) ^ max V₁.wDeg V₂.wDeg :=
    poly_add_le V₁.wCoeff V₁.wDeg V₂.wCoeff V₂.wDeg x.length
  set M := (V₁.wCoeff + V₂.wCoeff + 1) * (x.length + 1) ^ max V₁.wDeg V₂.wDeg - 1
  have hMpos : (V₁.wCoeff + V₂.wCoeff + 1) * (x.length + 1) ^ max V₁.wDeg V₂.wDeg = M + 1 := by
    have hmul : (V₁.wCoeff + V₂.wCoeff + 1) * (x.length + 1) ^ max V₁.wDeg V₂.wDeg =
        (V₁.wCoeff + V₂.wCoeff) * (x.length + 1) ^ max V₁.wDeg V₂.wDeg +
        (x.length + 1) ^ max V₁.wDeg V₂.wDeg := by rw [Nat.add_mul, Nat.one_mul]
    omega
  have hle1 : V₁.wLen x ≤ M := by
    have hmul : (V₁.wCoeff + V₂.wCoeff + 1) * (x.length + 1) ^ max V₁.wDeg V₂.wDeg =
        (V₁.wCoeff + V₂.wCoeff) * (x.length + 1) ^ max V₁.wDeg V₂.wDeg +
        (x.length + 1) ^ max V₁.wDeg V₂.wDeg := by rw [Nat.add_mul, Nat.one_mul]
    omega
  have hle2 : V₂.wLen x ≤ M := by
    have hmul : (V₁.wCoeff + V₂.wCoeff + 1) * (x.length + 1) ^ max V₁.wDeg V₂.wDeg =
        (V₁.wCoeff + V₂.wCoeff) * (x.length + 1) ^ max V₁.wDeg V₂.wDeg +
        (x.length + 1) ^ max V₁.wDeg V₂.wDeg := by rw [Nat.add_mul, Nat.one_mul]
    omega
  rw [hMpos, countWords_succ]
  exact congrArg₂ (· + ·) (countWords_pad hle1 (V₁.eval x)) (countWords_pad hle2 (V₂.eval x))

/-- Cartesian product of two `PolyVerifier`s with exact witness count `#V₁(x) * #V₂(x)`. -/
def verProd (V₁ V₂ : PolyVerifier) : PolyVerifier where
  eval := fun x w =>
    let n₁ := V₁.wLen x
    let n₂ := V₂.wLen x
    let u := w.take n₁
    let rest := w.drop n₁
    let v := rest.take n₂
    let pad := rest.drop n₂
    pad.all (!·) && V₁.eval x u && V₂.eval x v
  poly := by
    have hV₁ : CorePolyTimeFn (fun p => [V₁.eval (fstWord p) (sndWord p)]) :=
      (corePolyTimeFn_iff_bmPolyTimeFn _).mpr V₁.poly
    have hV₂ : CorePolyTimeFn (fun p => [V₂.eval (fstWord p) (sndWord p)]) :=
      (corePolyTimeFn_iff_bmPolyTimeFn _).mpr V₂.poly
    have hx := core_fst
    have hw := core_snd
    have hb₁ : CorePolyTimeFn (fun p => List.replicate (V₁.wLen (fstWord p)) true) :=
      core_comp (core_polyBudget V₁.wCoeff V₁.wDeg) hx
    have hb₂ : CorePolyTimeFn (fun p => List.replicate (V₂.wLen (fstWord p)) true) :=
      core_comp (core_polyBudget V₂.wCoeff V₂.wDeg) hx
    have hu : CorePolyTimeFn (fun p => (sndWord p).take (V₁.wLen (fstWord p))) :=
      (core_comp core_takeUnary (core_pair hw hb₁)).of_eq fun p => by simp [List.length_replicate]
    have hrest : CorePolyTimeFn (fun p => (sndWord p).drop (V₁.wLen (fstWord p))) :=
      (core_comp core_dropUnary (core_pair hw hb₁)).of_eq fun p => by simp [List.length_replicate]
    have hv : CorePolyTimeFn (fun p => ((sndWord p).drop (V₁.wLen (fstWord p))).take (V₂.wLen (fstWord p))) :=
      (core_comp core_takeUnary (core_pair hrest hb₂)).of_eq fun p => by simp [List.length_replicate]
    have hpad : CorePolyTimeFn (fun p => ((sndWord p).drop (V₁.wLen (fstWord p))).drop (V₂.wLen (fstWord p))) :=
      (core_comp core_dropUnary (core_pair hrest hb₂)).of_eq fun p => by simp [List.length_replicate]
    refine (corePolyTimeFn_iff_bmPolyTimeFn _).mp ?_
    exact core_andBool (core_andBool (core_comp core_allFalse hpad)
      ((core_comp hV₁ (core_pair hx hu)).of_eq fun p => by simp))
      ((core_comp hV₂ (core_pair hx hv)).of_eq fun p => by simp)
  wCoeff := V₁.wCoeff + V₂.wCoeff
  wDeg := max V₁.wDeg V₂.wDeg

/-- Exact witness count of `verProd V₁ V₂`: literally `witnessCount V₁ x * witnessCount V₂ x`. -/
theorem witnessCount_verProd (V₁ V₂ : PolyVerifier) (x : Word) :
    witnessCount (verProd V₁ V₂) x = witnessCount V₁ x * witnessCount V₂ x := by
  change countWords ((V₁.wCoeff + V₂.wCoeff) * (x.length + 1) ^ max V₁.wDeg V₂.wDeg)
      ((verProd V₁ V₂).eval x) = witnessCount V₁ x * witnessCount V₂ x
  have hle : V₁.wLen x + V₂.wLen x ≤ (V₁.wCoeff + V₂.wCoeff) * (x.length + 1) ^ max V₁.wDeg V₂.wDeg :=
    poly_add_le V₁.wCoeff V₁.wDeg V₂.wCoeff V₂.wDeg x.length
  set N := (V₁.wCoeff + V₂.wCoeff) * (x.length + 1) ^ max V₁.wDeg V₂.wDeg
  have hsplit : N = V₁.wLen x + (N - V₁.wLen x) := by omega
  have hle2 : V₂.wLen x ≤ N - V₁.wLen x := by omega
  rw [hsplit]
  have hcongr : countWords (V₁.wLen x + (N - V₁.wLen x)) ((verProd V₁ V₂).eval x) =
      countWords (V₁.wLen x + (N - V₁.wLen x))
        (fun w =>
          V₁.eval x (w.take (V₁.wLen x)) &&
            (((w.drop (V₁.wLen x)).drop (V₂.wLen x)).all (!·) &&
              V₂.eval x ((w.drop (V₁.wLen x)).take (V₂.wLen x)))) := by
    apply countWords_congr
    intro w _
    dsimp only [verProd]
    cases ((w.drop (V₁.wLen x)).drop (V₂.wLen x)).all (!·) <;>
      cases V₁.eval x (w.take (V₁.wLen x)) <;>
      cases V₂.eval x ((w.drop (V₁.wLen x)).take (V₂.wLen x)) <;> rfl
  rw [hcongr, countWords_prod (V₁.wLen x) (N - V₁.wLen x) (V₁.eval x)
    (fun r => (r.drop (V₂.wLen x)).all (!·) && V₂.eval x (r.take (V₂.wLen x)))]
  exact congrArg (witnessCount V₁ x * ·) (countWords_pad hle2 (V₂.eval x))

/-- Incrementing a `PolyVerifier`'s witness count by `1`: `#(verSucc V)(x) = 1 + #V(x)`. -/
def verSucc (V : PolyVerifier) : PolyVerifier :=
  verSum (verConst true) V

/-- Exact witness count of `verSucc V`: literally `1 + witnessCount V x`. -/
theorem witnessCount_verSucc (V : PolyVerifier) (x : Word) :
    witnessCount (verSucc V) x = 1 + witnessCount V x := by
  unfold verSucc
  rw [witnessCount_verSum, witnessCount_verConst]
  rfl

/-- Precomposing a `PolyVerifier` with a `BMPolyTimeFn` map `f`, preserving exact witness counts
via zero-padding. -/
noncomputable def verPrecomp (V : PolyVerifier) (f : Word → Word) (hf : BMPolyTimeFn f) :
    PolyVerifier :=
  let hlen := bmPolyTimeFn_len_le hf
  let cF := Classical.choose hlen
  let dF := Classical.choose (Classical.choose_spec hlen)
  { eval := fun x w =>
      (w.drop (V.wLen (f x))).all (!·) && V.eval (f x) (w.take (V.wLen (f x)))
    poly := by
      have hfCore : CorePolyTimeFn f := (corePolyTimeFn_iff_bmPolyTimeFn _).mpr hf
      have hVCore : CorePolyTimeFn (fun p => [V.eval (fstWord p) (sndWord p)]) :=
        (corePolyTimeFn_iff_bmPolyTimeFn _).mpr V.poly
      have hfx : CorePolyTimeFn (fun p => f (fstWord p)) := core_comp hfCore core_fst
      have hbud : CorePolyTimeFn (fun p => List.replicate (V.wLen (f (fstWord p))) true) :=
        core_comp (core_polyBudget V.wCoeff V.wDeg) hfx
      have hdrop : CorePolyTimeFn (fun p => (sndWord p).drop (V.wLen (f (fstWord p)))) :=
        (core_comp core_dropUnary (core_pair core_snd hbud)).of_eq fun p => by
          simp [List.length_replicate]
      have htake : CorePolyTimeFn (fun p => (sndWord p).take (V.wLen (f (fstWord p)))) :=
        (core_comp core_takeUnary (core_pair core_snd hbud)).of_eq fun p => by
          simp [List.length_replicate]
      refine (corePolyTimeFn_iff_bmPolyTimeFn _).mp ?_
      exact core_andBool (core_comp core_allFalse hdrop)
        ((core_comp hVCore (core_pair hfx htake)).of_eq fun p => by simp)
    wCoeff := V.wCoeff * (cF + 1) ^ V.wDeg
    wDeg := dF * V.wDeg }

/-- Exact witness count of `verPrecomp V f hf`: literally `witnessCount V (f x)`. -/
theorem witnessCount_verPrecomp (V : PolyVerifier) (f : Word → Word) (hf : BMPolyTimeFn f)
    (x : Word) :
    witnessCount (verPrecomp V f hf) x = witnessCount V (f x) := by
  unfold witnessCount verPrecomp PolyVerifier.wLen
  dsimp only
  have hspec := Classical.choose_spec (Classical.choose_spec (bmPolyTimeFn_len_le hf)) x
  have hle : V.wLen (f x) ≤
      V.wCoeff * (Classical.choose (bmPolyTimeFn_len_le hf) + 1) ^ V.wDeg *
        (x.length + 1) ^ (Classical.choose (Classical.choose_spec (bmPolyTimeFn_len_le hf)) * V.wDeg) :=
    poly_comp_le hspec
  exact countWords_pad hle (V.eval (f x))

/-- Conditional `P`-partition of two `PolyVerifier`s: selects `V₁` when `p x = true` and `V₂`
when `p x = false`, with exact witness count `if p x then #V₁(x) else #V₂(x)`. -/
def verIfP (p : Language) (hp : InP p) (V₁ V₂ : PolyVerifier) : PolyVerifier where
  eval := fun x w =>
    if p x then (w.drop (V₁.wLen x)).all (!·) && V₁.eval x (w.take (V₁.wLen x))
    else (w.drop (V₂.wLen x)).all (!·) && V₂.eval x (w.take (V₂.wLen x))
  poly := by
    have hpCore : CorePolyTimeFn (fun x => [p x]) := (inP_iff_corePolyTimeFn _).mp hp
    have hV₁ : CorePolyTimeFn (fun z => [V₁.eval (fstWord z) (sndWord z)]) :=
      (corePolyTimeFn_iff_bmPolyTimeFn _).mpr V₁.poly
    have hV₂ : CorePolyTimeFn (fun z => [V₂.eval (fstWord z) (sndWord z)]) :=
      (corePolyTimeFn_iff_bmPolyTimeFn _).mpr V₂.poly
    have hx := core_fst
    have hw := core_snd
    have hb₁ : CorePolyTimeFn (fun z => List.replicate (V₁.wLen (fstWord z)) true) :=
      core_comp (core_polyBudget V₁.wCoeff V₁.wDeg) hx
    have hb₂ : CorePolyTimeFn (fun z => List.replicate (V₂.wLen (fstWord z)) true) :=
      core_comp (core_polyBudget V₂.wCoeff V₂.wDeg) hx
    have hbr₁ : CorePolyTimeFn (fun z =>
        [((sndWord z).drop (V₁.wLen (fstWord z))).all (!·) &&
          V₁.eval (fstWord z) ((sndWord z).take (V₁.wLen (fstWord z)))]) :=
      core_andBool
        ((core_comp core_allFalse (core_comp core_dropUnary (core_pair hw hb₁))).of_eq fun z => by
          simp [List.length_replicate])
        ((core_comp hV₁ (core_pair hx (core_comp core_takeUnary (core_pair hw hb₁)))).of_eq fun z => by
          simp [List.length_replicate])
    have hbr₂ : CorePolyTimeFn (fun z =>
        [((sndWord z).drop (V₂.wLen (fstWord z))).all (!·) &&
          V₂.eval (fstWord z) ((sndWord z).take (V₂.wLen (fstWord z)))]) :=
      core_andBool
        ((core_comp core_allFalse (core_comp core_dropUnary (core_pair hw hb₂))).of_eq fun z => by
          simp [List.length_replicate])
        ((core_comp hV₂ (core_pair hx (core_comp core_takeUnary (core_pair hw hb₂)))).of_eq fun z => by
          simp [List.length_replicate])
    have hpFst : CorePolyTimeFn (fun z => [p (fstWord z)]) := core_comp hpCore hx
    refine (corePolyTimeFn_iff_bmPolyTimeFn _).mp ?_
    exact (core_iteBool hpFst hbr₁ hbr₂).of_eq fun z => by
      cases p (fstWord z) <;> rfl
  wCoeff := V₁.wCoeff + V₂.wCoeff
  wDeg := max V₁.wDeg V₂.wDeg

/-- Exact witness count of `verIfP p hp V₁ V₂`. -/
theorem witnessCount_verIfP (p : Language) (hp : InP p) (V₁ V₂ : PolyVerifier) (x : Word) :
    witnessCount (verIfP p hp V₁ V₂) x =
      if p x then witnessCount V₁ x else witnessCount V₂ x := by
  change countWords ((V₁.wCoeff + V₂.wCoeff) * (x.length + 1) ^ max V₁.wDeg V₂.wDeg)
      ((verIfP p hp V₁ V₂).eval x) = if p x then witnessCount V₁ x else witnessCount V₂ x
  have hsum : V₁.wLen x + V₂.wLen x ≤ (V₁.wCoeff + V₂.wCoeff) * (x.length + 1) ^ max V₁.wDeg V₂.wDeg :=
    poly_add_le V₁.wCoeff V₁.wDeg V₂.wCoeff V₂.wDeg x.length
  dsimp only [verIfP]
  cases hpx : p x with
  | true =>
      simp only [↓reduceIte]
      exact countWords_pad (by omega) (V₁.eval x)
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact countWords_pad (by omega) (V₂.eval x)

/-- Threshold `PolyVerifier` whose exact witness count on `x` is `f x`, for any function `f` whose
binary encoding `natToBits (f x)` is polynomial-time computable (`BMPolyTimeFn`). -/
noncomputable def verThreshold (f : Word → Nat) (hf : BMPolyTimeFn (fun x => natToBits (f x))) :
    PolyVerifier :=
  let hlen := bmPolyTimeFn_len_le hf
  let cF := Classical.choose hlen
  let dF := Classical.choose (Classical.choose_spec hlen)
  { eval := fun x w => decide (bitsToNat w < f x)
    poly := by
      have hfCore : CorePolyTimeFn (fun x => natToBits (f x)) :=
        (corePolyTimeFn_iff_bmPolyTimeFn _).mpr hf
      refine (corePolyTimeFn_iff_bmPolyTimeFn _).mp ?_
      exact (core_comp core_ltBits (core_pair core_snd (core_comp hfCore core_fst))).of_eq fun p => by
        simp [bitsToNat_natToBits]
    wCoeff := cF
    wDeg := dF }

/-- Exact witness count of `verThreshold f hf`: literally `f x`. -/
theorem witnessCount_verThreshold (f : Word → Nat)
    (hf : BMPolyTimeFn (fun x => natToBits (f x))) (x : Word) :
    witnessCount (verThreshold f hf) x = f x := by
  unfold witnessCount verThreshold PolyVerifier.wLen
  dsimp only
  have hspec := Classical.choose_spec (Classical.choose_spec (bmPolyTimeFn_len_le hf)) x
  have hlt : f x < 2 ^ (natToBits (f x)).length := by
    simpa [bitsToNat_natToBits] using bitsToNat_lt_two_pow (natToBits (f x))
  have hpow : 2 ^ (natToBits (f x)).length ≤
      2 ^ (Classical.choose (bmPolyTimeFn_len_le hf) *
        (x.length + 1) ^ Classical.choose (Classical.choose_spec (bmPolyTimeFn_len_le hf))) :=
    Nat.pow_le_pow_right (by decide) hspec
  exact countWords_lt_nat _ (f x) (le_of_lt (lt_of_lt_of_le hlt hpow))

/-- One-hot indexed query lookup: scans an index bitstring `idx` alongside an encoded query list
`encWordList ws`, returning `some q` iff `idx` is one-hot at some `i < ws.length` with `ws[i] = q`. -/
def oneHotSelect (idx : Word) (ws : List Word) : Option Word :=
  match oneHotIdx idx with
  | some i => getElem? ws i
  | none => none

private theorem core_oneHotSelect {qs : Word → List Word} (hqs : PolyQueryList qs) :
    CorePolyTimeFn (fun z : Word =>
      match oneHotSelect (sndWord z) (qs (fstWord z)) with
      | some q => pairWord [true] q
      | none => pairWord [false] []) := by
  have hqsCore : CorePolyTimeFn (fun x => encWordList (qs x)) :=
    (corePolyTimeFn_iff_bmPolyTimeFn _).mpr hqs
  obtain ⟨cQ, dQ, hqLen⟩ := corePolyTimeFn_len_le hqsCore
  -- State: `pairWord remQs (pairWord status chosenQ)`, where `status = []` (scanning),
  -- `[true]` (matched one `true` bit), `[false]` (invalid).
  let step : Bool → Word → Word → Word := fun b acc _ =>
    let remQs := fstWord acc
    let r0 := sndWord acc
    let st := fstWord r0
    let chosen := sndWord r0
    if st.isEmpty then
      if b then
        if remQs.isEmpty then pairWord [] (pairWord [false] [])
        else pairWord (sndWord remQs) (pairWord [true] (fstWord remQs))
      else
        if remQs.isEmpty then pairWord [] (pairWord [] [])
        else pairWord (sndWord remQs) (pairWord [] [])
    else if st.headD false then
      if b then pairWord [] (pairWord [false] [])
      else acc
    else acc
  have hacc : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
  have hrem := core_fst_of hacc
  have hr0 := core_snd_of hacc
  have hst := core_fst_of hr0
  have hstep : CorePolyTimeFn (fun p =>
      step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of hst)
      (core_ite core_fst
        (core_ite (core_isNil_of hrem) (core_const (pairWord [] (pairWord [false] [])))
          (core_pair (core_snd_of hrem) (core_pair (core_const [true]) (core_fst_of hrem))))
        (core_ite (core_isNil_of hrem) (core_const (pairWord [] (pairWord [] [])))
          (core_pair (core_snd_of hrem) (core_const (pairWord [] [])))))
      (core_ite (core_comp core_headBit hst)
        (core_ite core_fst (core_const (pairWord [] (pairWord [false] []))) hacc)
        hacc)).of_eq fun p => by
      dsimp only [step]
      cases fstWord (sndWord (fstWord (sndWord p))) with
      | nil =>
          cases fstWord p with
          | nil => cases fstWord (fstWord (sndWord p)) <;> rfl
          | cons b _ => cases b <;> cases fstWord (fstWord (sndWord p)) <;> rfl
      | cons s _ =>
          cases s with
          | false => rfl
          | true =>
              cases fstWord p with
              | nil => rfl
              | cons b _ => cases b <;> rfl
  have hloop := core_loopBits_bounded core_snd
    (core_pair (core_comp hqsCore core_fst) (core_const (pairWord [] []))) hstep
    (fun u acc => ∃ remQs st chosen,
      acc = pairWord remQs (pairWord st chosen) ∧
      remQs.length ≤ cQ * (u.length + 1) ^ dQ ∧
      st.length ≤ 1 ∧
      chosen.length ≤ cQ * (u.length + 1) ^ dQ)
    (4 * cQ + 6) dQ
    (fun u => ⟨encWordList (qs (fstWord u)), [], [], rfl,
      le_trans (hqLen (fstWord u))
        (Nat.mul_le_mul_left cQ (Nat.pow_le_pow_left (Nat.succ_le_succ (fstWord_length_le u)) dQ)),
      Nat.zero_le 1, Nat.zero_le _⟩)
    (fun u b acc ⟨remQs, st, chosen, haccEq, hremLe, hstLe, hchLe⟩ => by
      subst haccEq
      have h1 : 1 ≤ (u.length + 1) ^ dQ := one_le_succ_pow u.length dQ
      refine ⟨?_, ?_⟩
      · rw [pairWord_length, pairWord_length, Nat.add_mul, Nat.mul_assoc]
        omega
      · cases st with
        | nil =>
            cases b with
            | true =>
                cases remQs with
                | nil =>
                    exact ⟨[], [false], [], by simp [step], Nat.zero_le _, le_rfl, Nat.zero_le _⟩
                | cons r0 rs =>
                    exact ⟨sndWord (r0 :: rs), [true], fstWord (r0 :: rs),
                      by simp [step], le_trans (sndWord_length_le _) hremLe, le_rfl,
                      le_trans (fstWord_length_le _) hremLe⟩
            | false =>
                cases remQs with
                | nil =>
                    exact ⟨[], [], [], by simp [step], Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
                | cons r0 rs =>
                    exact ⟨sndWord (r0 :: rs), [], [], by simp [step],
                      le_trans (sndWord_length_le _) hremLe, Nat.zero_le _, Nat.zero_le _⟩
        | cons s ss =>
            cases s with
            | false =>
                exact ⟨remQs, false :: ss, chosen, by simp [step], hremLe, hstLe, hchLe⟩
            | true =>
                cases b with
                | true =>
                    exact ⟨[], [false], [], by simp [step], Nat.zero_le _, le_rfl, Nat.zero_le _⟩
                | false =>
                    exact ⟨remQs, true :: ss, chosen, by simp [step], hremLe, hstLe, hchLe⟩)
  have hfail : ∀ (xs remQs chosen u : Word),
      sndWord (xs.foldl (fun a b => step b a u) (pairWord remQs (pairWord [false] chosen))) =
        pairWord [false] chosen := by
    intro xs
    induction xs with
    | nil => intro remQs chosen u; simp
    | cons b xs ih =>
        intro remQs chosen u
        rw [List.foldl_cons]
        have hst' : step b (pairWord remQs (pairWord [false] chosen)) u =
            pairWord remQs (pairWord [false] chosen) := by simp [step]
        rw [hst', ih remQs chosen u]
  have hmatched : ∀ (xs remQs chosen u : Word),
      sndWord (xs.foldl (fun a b => step b a u) (pairWord remQs (pairWord [true] chosen))) =
        if xs.all (!·) then pairWord [true] chosen else pairWord [false] [] := by
    intro xs
    induction xs with
    | nil => intro remQs chosen u; simp
    | cons b xs ih =>
        intro remQs chosen u
        rw [List.foldl_cons]
        cases b with
        | true =>
            have hst' : step true (pairWord remQs (pairWord [true] chosen)) u =
                pairWord [] (pairWord [false] []) := by simp [step]
            rw [hst', hfail xs [] [] u]
            simp
        | false =>
            have hst' : step false (pairWord remQs (pairWord [true] chosen)) u =
                pairWord remQs (pairWord [true] chosen) := by simp [step]
            rw [hst', ih remQs chosen u]
            simp
  have hscan : ∀ (xs : Word) (ws : List Word) (u : Word),
      let r := sndWord (xs.foldl (fun a b => step b a u) (pairWord (encWordList ws) (pairWord [] [])))
      (if (fstWord r).headD false then pairWord [true] (sndWord r) else pairWord [false] []) =
        match oneHotSelect xs ws with
        | some q => pairWord [true] q
        | none => pairWord [false] [] := by
    intro xs
    induction xs with
    | nil =>
        intro ws u
        simp [oneHotSelect, oneHotIdx]
    | cons b xs ih =>
        intro ws u
        dsimp only
        rw [List.foldl_cons]
        cases b with
        | true =>
            cases ws with
            | nil =>
                have hst' : step true (pairWord (encWordList []) (pairWord [] [])) u =
                    pairWord [] (pairWord [false] []) := by simp [step, encWordList]
                rw [hst', hfail xs [] [] u]
                cases hall : xs.all (!·) <;> simp [oneHotSelect, oneHotIdx, hall]
            | cons w rest =>
                have hne := isEmpty_pairWord_local w (encWordList rest)
                have hst' : step true (pairWord (encWordList (w :: rest)) (pairWord [] [])) u =
                    pairWord (encWordList rest) (pairWord [true] w) := by
                  simp only [step, encWordList, fstWord_pairWord, sndWord_pairWord,
                    List.isEmpty_nil, ↓reduceIte, hne, Bool.false_eq_true]
                rw [hst', hmatched xs (encWordList rest) w u]
                cases hall : xs.all (!·) <;> simp [oneHotSelect, oneHotIdx, hall]
        | false =>
            cases ws with
            | nil =>
                have hst' : step false (pairWord (encWordList []) (pairWord [] [])) u =
                    pairWord [] (pairWord [] []) := by simp [step, encWordList]
                rw [hst']
                have h := ih [] u
                dsimp only [encWordList] at h
                rw [h]
                unfold oneHotSelect
                simp only [oneHotIdx]
                cases oneHotIdx xs <;> simp
            | cons w rest =>
                have hne := isEmpty_pairWord_local w (encWordList rest)
                have hst' : step false (pairWord (encWordList (w :: rest)) (pairWord [] [])) u =
                    pairWord (encWordList rest) (pairWord [] []) := by
                  simp only [step, encWordList, fstWord_pairWord, sndWord_pairWord,
                    List.isEmpty_nil, ↓reduceIte, hne, Bool.false_eq_true]
                rw [hst']
                have h := ih rest u
                dsimp only at h
                rw [h]
                unfold oneHotSelect
                simp only [oneHotIdx]
                cases oneHotIdx xs <;> rfl
  have hr := core_snd_of hloop
  exact (core_ite (core_comp core_headBit (core_fst_of hr))
    (core_pair (core_const [true]) (core_snd_of hr))
    (core_const (pairWord [false] []))).of_eq fun z => by
    have h := hscan (sndWord z) (qs (fstWord z)) z
    dsimp only at h
    set r := sndWord ((sndWord z).foldl (fun a b => step b a z)
      (pairWord (encWordList (qs (fstWord z))) (pairWord [] [])))
    cases hf : fstWord r with
    | nil =>
        rw [hf] at h
        simpa [hf] using h
    | cons b _ =>
        rw [hf] at h
        cases b <;> simpa [hf] using h

/-- One-hot indexed sum `PolyVerifier` over a polynomial query list `qs`: exact witness count
equals `∑_{q ∈ qs x} witnessCount V q`. -/
noncomputable def verOneHotSum (V : PolyVerifier) (qs : Word → List Word) (hqs : PolyQueryList qs) :
    PolyVerifier :=
  let hb := polyQueryList_bounds hqs
  let cQ := Classical.choose hb
  let dQ := Classical.choose (Classical.choose_spec hb)
  let cL := V.wCoeff * (cQ + 1) ^ V.wDeg
  let dL := dQ * V.wDeg
  let cB := cQ + cL
  let dB := max dQ dL
  { eval := fun x w =>
      let B := cB * (x.length + 1) ^ dB
      match oneHotSelect (w.take B) (qs x) with
      | some q => ((w.drop B).drop (V.wLen q)).all (!·) && V.eval q ((w.drop B).take (V.wLen q))
      | none => false
    poly := by
      have hsel := core_oneHotSelect hqs
      have hVCore : CorePolyTimeFn (fun p => [V.eval (fstWord p) (sndWord p)]) :=
        (corePolyTimeFn_iff_bmPolyTimeFn _).mpr V.poly
      have hx := core_fst
      have hw := core_snd
      have hB : CorePolyTimeFn (fun p => List.replicate (cB * ((fstWord p).length + 1) ^ dB) true) :=
        core_comp (core_polyBudget cB dB) hx
      have hidx : CorePolyTimeFn (fun p => (sndWord p).take (cB * ((fstWord p).length + 1) ^ dB)) :=
        (core_comp core_takeUnary (core_pair hw hB)).of_eq fun p => by simp [List.length_replicate]
      have hbody : CorePolyTimeFn (fun p => (sndWord p).drop (cB * ((fstWord p).length + 1) ^ dB)) :=
        (core_comp core_dropUnary (core_pair hw hB)).of_eq fun p => by simp [List.length_replicate]
      have hres := core_comp hsel (core_pair hx hidx)
      have hflag := core_fst_of hres
      have hq := core_snd_of hres
      have hqClean : CorePolyTimeFn (fun p => sndWord (
          match oneHotSelect ((sndWord p).take (cB * ((fstWord p).length + 1) ^ dB)) (qs (fstWord p)) with
          | some q => pairWord [true] q
          | none => pairWord [false] [])) :=
        hq.of_eq fun p => by simp
      have hqBud : CorePolyTimeFn (fun p => List.replicate (V.wLen (sndWord (
          match oneHotSelect ((sndWord p).take (cB * ((fstWord p).length + 1) ^ dB)) (qs (fstWord p)) with
          | some q => pairWord [true] q
          | none => pairWord [false] []))) true) :=
        core_comp (core_polyBudget V.wCoeff V.wDeg) hqClean
      have hpad : CorePolyTimeFn (fun p =>
          [((sndWord p).drop (cB * ((fstWord p).length + 1) ^ dB)).drop
            (V.wLen (sndWord (
              match oneHotSelect ((sndWord p).take (cB * ((fstWord p).length + 1) ^ dB)) (qs (fstWord p)) with
              | some q => pairWord [true] q
              | none => pairWord [false] []))) |>.all (!·)]) :=
        (core_comp core_allFalse (core_comp core_dropUnary (core_pair hbody hqBud))).of_eq fun p => by
          simp [List.length_replicate]
      have htakeQ : CorePolyTimeFn (fun p =>
          ((sndWord p).drop (cB * ((fstWord p).length + 1) ^ dB)).take
            (V.wLen (sndWord (
              match oneHotSelect ((sndWord p).take (cB * ((fstWord p).length + 1) ^ dB)) (qs (fstWord p)) with
              | some q => pairWord [true] q
              | none => pairWord [false] [])))) :=
        (core_comp core_takeUnary (core_pair hbody hqBud)).of_eq fun p => by
          simp [List.length_replicate]
      have hchk : CorePolyTimeFn (fun p =>
          let q0 := sndWord (
            match oneHotSelect ((sndWord p).take (cB * ((fstWord p).length + 1) ^ dB)) (qs (fstWord p)) with
            | some q => pairWord [true] q
            | none => pairWord [false] [])
          [V.eval q0 (((sndWord p).drop (cB * ((fstWord p).length + 1) ^ dB)).take (V.wLen q0))]) :=
        (core_comp hVCore (core_pair hqClean htakeQ)).of_eq fun p => by simp
      refine (corePolyTimeFn_iff_bmPolyTimeFn _).mp ?_
      exact (core_ite hflag (core_andBool hpad hchk) (core_const [false])).of_eq fun p => by
        dsimp only
        cases hso : oneHotSelect ((sndWord p).take (cB * ((fstWord p).length + 1) ^ dB)) (qs (fstWord p)) <;>
          simp [hso]
    wCoeff := 2 * cB
    wDeg := dB }

/-- Exact witness count of `verOneHotSum V qs hqs`: literally `((qs x).map (witnessCount V)).sum`. -/
theorem witnessCount_verOneHotSum (V : PolyVerifier) (qs : Word → List Word) (hqs : PolyQueryList qs)
    (x : Word) :
    witnessCount (verOneHotSum V qs hqs) x = ((qs x).map (witnessCount V)).sum := by
  set cQ := Classical.choose (polyQueryList_bounds hqs)
  set dQ := Classical.choose (Classical.choose_spec (polyQueryList_bounds hqs))
  set cL := V.wCoeff * (cQ + 1) ^ V.wDeg
  set dL := dQ * V.wDeg
  set cB := cQ + cL
  set dB := max dQ dL
  set B := cB * (x.length + 1) ^ dB
  change countWords (2 * cB * (x.length + 1) ^ dB)
      (fun w => match oneHotSelect (w.take B) (qs x) with
        | some q => ((w.drop B).drop (V.wLen q)).all (!·) && V.eval q ((w.drop B).take (V.wLen q))
        | none => false) = ((qs x).map (witnessCount V)).sum
  have hspec := Classical.choose_spec (Classical.choose_spec (polyQueryList_bounds hqs)) x
  have hsumB := poly_add_le cQ dQ cL dL x.length
  have hmLe : (qs x).length ≤ B := by
    have h1 : (qs x).length ≤ cQ * (x.length + 1) ^ dQ := hspec.1
    dsimp only [B, cB, dB]
    omega
  have htwo : 2 * cB * (x.length + 1) ^ dB = B + B := by dsimp [B]; ring
  rw [htwo]
  let p : Nat → Word → Bool := fun i body =>
    match getElem? (qs x) i with
    | some q => (body.drop (V.wLen q)).all (!·) && V.eval q (body.take (V.wLen q))
    | none => false
  have hcongr :
      countWords (B + B)
        (fun w => match oneHotSelect (w.take B) (qs x) with
          | some q => ((w.drop B).drop (V.wLen q)).all (!·) && V.eval q ((w.drop B).take (V.wLen q))
          | none => false) =
      countWords (B + B)
        (fun w => match oneHotIdx (w.take B) with
          | some i => if i < (qs x).length then p i (w.drop B) else false
          | none => false) := by
    apply countWords_congr
    intro w _
    unfold oneHotSelect p
    cases oneHotIdx (w.take B) with
    | none => rfl
    | some i =>
        dsimp only
        by_cases hi : i < (qs x).length
        · simp [hi]
        · rw [List.getElem?_eq_none (Nat.le_of_not_lt hi)]
          simp [hi]
  have hoh := countWords_oneHot B (qs x).length B p hmLe
  have hrange : (List.range (qs x).length).map (fun i => countWords B (p i)) =
      (qs x).map (witnessCount V) := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.length_map, List.length_range] at hi1
      simp only [List.getElem_map, List.getElem_range]
      dsimp only [p]
      rw [List.getElem?_eq_getElem hi1]
      let l := qs x
      have hqMem : l[i] ∈ qs x := List.getElem_mem hi1
      have hqLen : l[i].length ≤ cQ * (x.length + 1) ^ dQ := hspec.2 l[i] hqMem
      have hVLe : V.wLen l[i] ≤ B := by
        have hcomp : V.wLen l[i] ≤ cL * (x.length + 1) ^ dL := poly_comp_le hqLen
        dsimp only [B, cB, dB]
        omega
      exact countWords_pad hVLe (V.eval l[i])
  exact hcongr.trans (hoh.trans (congrArg List.sum hrange))

/-- Fixed-width tuple product `PolyVerifier` over a polynomial query list `qs`: exact witness count
equals `∏_{q ∈ qs x} witnessCount V q`. -/
noncomputable def verTupleProd (V : PolyVerifier) (qs : Word → List Word) (hqs : PolyQueryList qs) :
    PolyVerifier :=
  let hb := polyQueryList_bounds hqs
  let cQ := Classical.choose hb
  let dQ := Classical.choose (Classical.choose_spec hb)
  let cL := V.wCoeff * (cQ + 1) ^ V.wDeg
  let dL := dQ * V.wDeg
  { eval := fun x w =>
      let M := cQ * (x.length + 1) ^ dQ
      let L := cL * (x.length + 1) ^ dL
      checkBlocks L M (fun i blk =>
        match getElem? (qs x) i with
        | some q => (blk.drop (V.wLen q)).all (!·) && V.eval q (blk.take (V.wLen q))
        | none => blk.all (!·)) w
    poly := by
      have hqsCore : CorePolyTimeFn (fun x => encWordList (qs x)) :=
        (corePolyTimeFn_iff_bmPolyTimeFn _).mpr hqs
      have hVCore : CorePolyTimeFn (fun p => [V.eval (fstWord p) (sndWord p)]) :=
        (corePolyTimeFn_iff_bmPolyTimeFn _).mpr V.poly
      obtain ⟨cE, dE, heLen⟩ := corePolyTimeFn_len_le hqsCore
      let step : Bool → Word → Word → Word := fun _ acc u =>
        let x := fstWord u
        let L := cL * (x.length + 1) ^ dL
        let remQs := fstWord acc
        let r0 := sndWord acc
        let remW := fstWord r0
        let ok := (sndWord r0).headD false
        let blk := remW.take L
        let remW' := remW.drop L
        let stepOk :=
          if remQs.isEmpty then blk.all (!·)
          else
            let q := fstWord remQs
            (blk.drop (V.wLen q)).all (!·) && V.eval q (blk.take (V.wLen q))
        let remQs' := if remQs.isEmpty then [] else sndWord remQs
        pairWord remQs' (pairWord remW' [ok && stepOk])
      have hacc : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
      have hu : CorePolyTimeFn (fun p : Word => sndWord (sndWord p)) := core_snd_of core_snd
      have hx := core_fst_of hu
      have hL : CorePolyTimeFn (fun p =>
          List.replicate (cL * ((fstWord (sndWord (sndWord p))).length + 1) ^ dL) true) :=
        core_comp (core_polyBudget cL dL) hx
      have hremQs := core_fst_of hacc
      have hr0 := core_snd_of hacc
      have hremW := core_fst_of hr0
      have hokW := core_snd_of hr0
      have hblk : CorePolyTimeFn (fun p =>
          (fstWord (sndWord (fstWord (sndWord p)))).take (cL * ((fstWord (sndWord (sndWord p))).length + 1) ^ dL)) :=
        (core_comp core_takeUnary (core_pair hremW hL)).of_eq fun p => by simp [List.length_replicate]
      have hremW' : CorePolyTimeFn (fun p =>
          (fstWord (sndWord (fstWord (sndWord p)))).drop (cL * ((fstWord (sndWord (sndWord p))).length + 1) ^ dL)) :=
        (core_comp core_dropUnary (core_pair hremW hL)).of_eq fun p => by simp [List.length_replicate]
      have hq := core_fst_of hremQs
      have hqBud : CorePolyTimeFn (fun p => List.replicate (V.wLen (fstWord (fstWord (fstWord (sndWord p))))) true) :=
        core_comp (core_polyBudget V.wCoeff V.wDeg) hq
      have hblkTake : CorePolyTimeFn (fun p =>
          ((fstWord (sndWord (fstWord (sndWord p)))).take
            (cL * ((fstWord (sndWord (sndWord p))).length + 1) ^ dL)).take
            (V.wLen (fstWord (fstWord (fstWord (sndWord p)))))) :=
        (core_comp core_takeUnary (core_pair hblk hqBud)).of_eq fun p => by
          simp [List.length_replicate]
      have hqOk : CorePolyTimeFn (fun p =>
          let blk := (fstWord (sndWord (fstWord (sndWord p)))).take
            (cL * ((fstWord (sndWord (sndWord p))).length + 1) ^ dL)
          let q := fstWord (fstWord (fstWord (sndWord p)))
          [(blk.drop (V.wLen q)).all (!·) && V.eval q (blk.take (V.wLen q))]) :=
        core_andBool
          ((core_comp core_allFalse (core_comp core_dropUnary (core_pair hblk hqBud))).of_eq fun p => by
            simp [List.length_replicate])
          ((core_comp hVCore (core_pair hq hblkTake)).of_eq fun p => by simp)
      have hstepOk : CorePolyTimeFn (fun p =>
          let remQs := fstWord (fstWord (sndWord p))
          let blk := (fstWord (sndWord (fstWord (sndWord p)))).take
            (cL * ((fstWord (sndWord (sndWord p))).length + 1) ^ dL)
          [if remQs.isEmpty then blk.all (!·)
           else (blk.drop (V.wLen (fstWord remQs))).all (!·) &&
             V.eval (fstWord remQs) (blk.take (V.wLen (fstWord remQs)))]) :=
        (core_ite (core_isNil_of hremQs) (core_comp core_allFalse hblk) hqOk).of_eq fun p => by
          cases fstWord (fstWord (sndWord p)) <;> rfl
      have hokB : CorePolyTimeFn (fun p => [(sndWord (sndWord (fstWord (sndWord p)))).headD false]) :=
        (core_ite (core_comp core_headBit hokW) (core_const [true]) (core_const [false])).of_eq fun p => by
          cases sndWord (sndWord (fstWord (sndWord p))) with | nil => rfl | cons b _ => cases b <;> rfl
      have hremQs' := core_ite (core_isNil_of hremQs) (core_const []) (core_snd_of hremQs)
      have hstep : CorePolyTimeFn (fun p =>
          step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
        (core_pair hremQs' (core_pair hremW' (core_andBool hokB hstepOk))).of_eq fun p => by
          dsimp only [step]
          cases fstWord (fstWord (sndWord p)) <;> rfl
      have hloop := core_loopBits_bounded
        (core_comp (core_polyBudget cQ dQ) core_fst)
        (core_pair (core_comp hqsCore core_fst) (core_pair core_snd (core_const [true])))
        hstep
        (fun u acc => ∃ remQs remW ok,
          acc = pairWord remQs (pairWord remW [ok]) ∧
          remQs.length ≤ cE * (u.length + 1) ^ dE ∧
          remW.length ≤ u.length)
        (2 * cE + 6) (max dE 1)
        (fun u => ⟨encWordList (qs (fstWord u)), sndWord u, true, rfl,
          le_trans (heLen (fstWord u))
            (Nat.mul_le_mul_left cE (Nat.pow_le_pow_left (Nat.succ_le_succ (fstWord_length_le u)) dE)),
          sndWord_length_le u⟩)
        (fun u _ acc ⟨remQs, remW, ok, haccEq, hqLe, hwLe⟩ => by
          subst haccEq
          have h1 : 1 ≤ (u.length + 1) ^ max dE 1 := one_le_succ_pow u.length _
          have hE : (u.length + 1) ^ dE ≤ (u.length + 1) ^ max dE 1 :=
            Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)
          have huP : u.length + 1 ≤ (u.length + 1) ^ max dE 1 :=
            Nat.le_self_pow (by omega) _
          have hqLe' : remQs.length ≤ cE * (u.length + 1) ^ max dE 1 :=
            le_trans hqLe (Nat.mul_le_mul_left cE hE)
          refine ⟨?_, ?_⟩
          · rw [pairWord_length, pairWord_length, List.length_singleton, Nat.add_mul, Nat.mul_assoc]
            omega
          · refine ⟨if remQs.isEmpty then [] else sndWord remQs,
              remW.drop (cL * ((fstWord u).length + 1) ^ dL),
              ok && (if remQs.isEmpty then (remW.take (cL * ((fstWord u).length + 1) ^ dL)).all (!·)
                else (((remW.take (cL * ((fstWord u).length + 1) ^ dL)).drop (V.wLen (fstWord remQs))).all (!·) &&
                  V.eval (fstWord remQs)
                    ((remW.take (cL * ((fstWord u).length + 1) ^ dL)).take (V.wLen (fstWord remQs))))),
              by simp only [step, fstWord_pairWord, sndWord_pairWord, List.headD_cons],
              ?_, le_trans (List.length_drop .. ▸ Nat.sub_le _ _) hwLe⟩
            cases remQs with
            | nil => simp
            | cons r0 rs => exact le_trans (sndWord_length_le _) hqLe)
      have hfold : ∀ (m : Nat) (ws : List Word) (remW : Word) (ok : Bool) (u : Word),
          let L := cL * ((fstWord u).length + 1) ^ dL
          sndWord (sndWord ((List.replicate m true).foldl (fun a b => step b a u)
            (pairWord (encWordList ws) (pairWord remW [ok])))) =
          [ok && checkBlocks L m (fun i blk =>
            match getElem? ws i with
            | some q => (blk.drop (V.wLen q)).all (!·) && V.eval q (blk.take (V.wLen q))
            | none => blk.all (!·)) remW] := by
        intro m
        induction m with
        | zero => intro ws remW ok u; simp [checkBlocks]
        | succ m ih =>
            intro ws remW ok u
            rw [List.replicate_succ, List.foldl_cons]
            cases ws with
            | nil =>
                have hst : step true (pairWord (encWordList []) (pairWord remW [ok])) u =
                    pairWord (encWordList []) (pairWord (remW.drop (cL * ((fstWord u).length + 1) ^ dL))
                      [ok && (remW.take (cL * ((fstWord u).length + 1) ^ dL)).all (!·)]) := by
                  simp [step, encWordList]
                rw [hst, ih [] _ _ u]
                simp [checkBlocks, Bool.and_assoc]
            | cons q rest =>
                have hne := isEmpty_pairWord_local q (encWordList rest)
                have hst : step true (pairWord (encWordList (q :: rest)) (pairWord remW [ok])) u =
                    pairWord (encWordList rest)
                      (pairWord (remW.drop (cL * ((fstWord u).length + 1) ^ dL))
                        [ok && (((remW.take (cL * ((fstWord u).length + 1) ^ dL)).drop (V.wLen q)).all (!·) &&
                          V.eval q ((remW.take (cL * ((fstWord u).length + 1) ^ dL)).take (V.wLen q)))]) := by
                  simp only [step, encWordList, fstWord_pairWord, sndWord_pairWord, List.headD_cons,
                    hne, Bool.false_eq_true, ↓reduceIte]
                rw [hst, ih rest _ _ u]
                simp [checkBlocks, Bool.and_assoc]
      refine (corePolyTimeFn_iff_bmPolyTimeFn _).mp ?_
      exact (core_snd_of (core_snd_of hloop)).of_eq fun p => by
        simpa using hfold (cQ * ((fstWord p).length + 1) ^ dQ) (qs (fstWord p)) (sndWord p) true p
    wCoeff := cQ * cL
    wDeg := dQ + dL }

/-- Exact witness count of `verTupleProd V qs hqs`: literally `((qs x).map (witnessCount V)).prod`. -/
theorem witnessCount_verTupleProd (V : PolyVerifier) (qs : Word → List Word)
    (hqs : PolyQueryList qs) (x : Word) :
    witnessCount (verTupleProd V qs hqs) x = ((qs x).map (witnessCount V)).prod := by
  set cQ := Classical.choose (polyQueryList_bounds hqs)
  set dQ := Classical.choose (Classical.choose_spec (polyQueryList_bounds hqs))
  set cL := V.wCoeff * (cQ + 1) ^ V.wDeg
  set dL := dQ * V.wDeg
  set M := cQ * (x.length + 1) ^ dQ
  set L := cL * (x.length + 1) ^ dL
  change countWords (cQ * cL * (x.length + 1) ^ (dQ + dL))
      (checkBlocks L M (fun i blk =>
        match getElem? (qs x) i with
        | some q => (blk.drop (V.wLen q)).all (!·) && V.eval q (blk.take (V.wLen q))
        | none => blk.all (!·))) = ((qs x).map (witnessCount V)).prod
  have hspec := Classical.choose_spec (Classical.choose_spec (polyQueryList_bounds hqs)) x
  have hmul : cQ * cL * (x.length + 1) ^ (dQ + dL) = M * L := by
    dsimp [M, L]; rw [Nat.pow_add]; ring
  rw [hmul, countWords_checkBlocks L M]
  have hsplit : List.range M = List.range (qs x).length ++
      (List.range (M - (qs x).length)).map (fun j => (qs x).length + j) := by
    have hM : M = (qs x).length + (M - (qs x).length) := by
      have hmLe : (qs x).length ≤ M := hspec.1
      omega
    conv_lhs => rw [hM]
    exact List.range_add
  rw [hsplit, List.map_append, List.prod_append]
  have htail1 :
      (((List.range (M - (qs x).length)).map (fun j => (qs x).length + j)).map
        (fun i => countWords L (fun blk =>
          match getElem? (qs x) i with
          | some q => (blk.drop (V.wLen q)).all (!·) && V.eval q (blk.take (V.wLen q))
          | none => blk.all (!·)))).prod = 1 := by
    have hall : ∀ y ∈ (((List.range (M - (qs x).length)).map (fun j => (qs x).length + j)).map
        (fun i => countWords L (fun blk =>
          match getElem? (qs x) i with
          | some q => (blk.drop (V.wLen q)).all (!·) && V.eval q (blk.take (V.wLen q))
          | none => blk.all (!·)))), y = 1 := by
      intro y hy
      rcases List.mem_map.mp hy with ⟨i, hi, rfl⟩
      rcases List.mem_map.mp hi with ⟨j, _, rfl⟩
      rw [List.getElem?_eq_none (Nat.le_add_right _ _)]
      exact countWords_allFalse L
    generalize (((List.range (M - (qs x).length)).map (fun j => (qs x).length + j)).map _) = ys at hall ⊢
    induction ys with
    | nil => rfl
    | cons a as ih =>
        rw [List.prod_cons, hall a (List.mem_cons_self ..), Nat.one_mul]
        exact ih (fun y hy => hall y (List.mem_cons_of_mem a hy))
  rw [htail1, Nat.mul_one]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.length_map, List.length_range] at hi1
    simp only [List.getElem_map, List.getElem_range]
    rw [List.getElem?_eq_getElem hi1]
    let l := qs x
    have hqLen : l[i].length ≤ cQ * (x.length + 1) ^ dQ := hspec.2 l[i] (List.getElem_mem hi1)
    exact countWords_pad (poly_comp_le hqLen) (V.eval l[i])

/-! ## Section 2: Unconditional Closures of `NP` (`≤_m^p`, `∪`, `∩`, `Join`, `≤_{dtt}^p`,
`≤_{ctt}^p`, `≤_{pos}^p`) -/

/-- `InP` is contained in `InNP`. -/
theorem inP_subset_inNP {L : Language} (hL : InP L) : InNP L := by
  refine ⟨verOfP L hL, fun x => ?_⟩
  rw [witnessCount_verOfP]
  cases L x <;> simp

/-- `InNP` is closed under `≤_m^p`. -/
theorem inNP_closed_redM : ClosedUnderRedM InNP := by
  rintro L A ⟨V, hV⟩ ⟨f, hf, hred⟩
  refine ⟨verPrecomp V f hf, fun x => ?_⟩
  rw [witnessCount_verPrecomp, hred x, hV (f x)]

/-- `InNP` is closed under finite union `∪`. -/
theorem inNP_closed_union : ClosedUnderUnion InNP := by
  rintro A B ⟨V₁, hV₁⟩ ⟨V₂, hV₂⟩
  refine ⟨verSum V₁ V₂, fun x => ?_⟩
  rw [witnessCount_verSum, langUnion, Bool.or_eq_true, hV₁ x, hV₂ x]
  omega

/-- `InNP` is closed under finite intersection `∩`. -/
theorem inNP_closed_inter : ClosedUnderInter InNP := by
  rintro A B ⟨V₁, hV₁⟩ ⟨V₂, hV₂⟩
  refine ⟨verProd V₁ V₂, fun x => ?_⟩
  rw [witnessCount_verProd, langInter, Bool.and_eq_true, hV₁ x, hV₂ x]
  constructor
  · rintro ⟨h1, h2⟩; exact Nat.mul_pos h1 h2
  · intro hmul
    have h1 : 0 < witnessCount V₁ x := Nat.pos_of_mul_pos_right hmul
    have h2 : 0 < witnessCount V₂ x := Nat.pos_of_mul_pos_left hmul
    exact ⟨h1, h2⟩

/-- `InNP` is closed under marked disjoint join `A ⊕ B`. -/
theorem inNP_closed_join : ClosedUnderJoin InNP := by
  rintro A B ⟨V₁, hV₁⟩ ⟨V₂, hV₂⟩
  have hNil : InP (fun x : Word => x.isEmpty) := bmPolyTimeFn_isNil
  have hHead : InP (fun x : Word => x.headD false) :=
    (corePolyTimeFn_iff_bmPolyTimeFn _).mp
      ((core_ite core_headBit (core_const [true]) (core_const [false])).of_eq fun x => by
        cases x with | nil => rfl | cons b _ => cases b <;> rfl)
  let V₁' := verPrecomp V₁ List.tail bmPolyTimeFn_tailW
  let V₂' := verPrecomp V₂ List.tail bmPolyTimeFn_tailW
  refine ⟨verIfP _ hNil (verConst false) (verIfP _ hHead V₂' V₁'), fun x => ?_⟩
  rw [witnessCount_verIfP]
  cases x with
  | nil => simp [langJoin]
  | cons b r =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, witnessCount_verIfP,
        List.headD_cons]
      cases b with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, V₁', witnessCount_verPrecomp, List.tail_cons]
          exact hV₁ r
      | true =>
          simp only [↓reduceIte, V₂', witnessCount_verPrecomp, List.tail_cons]
          exact hV₂ r

private theorem one_le_list_sum_iff {xs : List Nat} :
    1 ≤ xs.sum ↔ ∃ n ∈ xs, 1 ≤ n := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
      simp only [List.sum_cons, List.mem_cons, exists_eq_or_imp]
      constructor
      · intro h
        by_cases ha : 1 ≤ a
        · exact Or.inl ha
        · exact Or.inr (ih.mp (by omega))
      · rintro (ha | hr)
        · omega
        · have := ih.mpr hr; omega

private theorem one_le_list_prod_iff {xs : List Nat} :
    1 ≤ xs.prod ↔ ∀ n ∈ xs, 1 ≤ n := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
      simp only [List.prod_cons, List.mem_cons, forall_eq_or_imp]
      constructor
      · intro h
        have ha : 1 ≤ a := Nat.pos_of_mul_pos_right h
        have hr : 1 ≤ rest.prod := Nat.pos_of_mul_pos_left h
        exact ⟨ha, ih.mp hr⟩
      · rintro ⟨ha, hr⟩
        exact Nat.mul_pos ha (ih.mpr hr)

/-- `InNP` is unconditionally closed under `≤_{dtt}^p` (polynomial disjunction via one-hot query
selection + witness). -/
theorem inNP_closed_redDTT : ClosedUnderRedDTT InNP := by
  rintro L A ⟨V, hV⟩ ⟨qs, hqs, hspec⟩
  refine ⟨verOneHotSum V qs hqs, fun x => ?_⟩
  rw [witnessCount_verOneHotSum, hspec x, List.any_eq_true, one_le_list_sum_iff]
  constructor
  · rintro ⟨q, hq, hAq⟩
    exact ⟨witnessCount V q, List.mem_map.mpr ⟨q, hq, rfl⟩, (hV q).mp hAq⟩
  · rintro ⟨n, hn, hpos⟩
    rcases List.mem_map.mp hn with ⟨q, hq, rfl⟩
    exact ⟨q, hq, (hV q).mpr hpos⟩

/-- `InNP` is unconditionally closed under `≤_{ctt}^p` (polynomial conjunction via fixed-width
witness tupling). -/
theorem inNP_closed_redCTT : ClosedUnderRedCTT InNP := by
  rintro L A ⟨V, hV⟩ ⟨qs, hqs, hspec⟩
  refine ⟨verTupleProd V qs hqs, fun x => ?_⟩
  rw [witnessCount_verTupleProd, hspec x, List.all_eq_true, one_le_list_prod_iff]
  constructor
  · intro hall n hn
    rcases List.mem_map.mp hn with ⟨q, hq, rfl⟩
    exact (hV q).mp (hall q hq)
  · intro hall q hq
    exact (hV q).mpr (hall (witnessCount V q) (List.mem_map.mpr ⟨q, hq, rfl⟩))

/-- `InNP` is unconditionally closed under polynomial-bounded unions (`PolyUnion`). -/
theorem inNP_closed_polyUnion : ClosedUnderPolyUnion InNP :=
  closed_redDTT_imp_polyUnion inNP_closed_redDTT

/-- `InNP` is unconditionally closed under polynomial-bounded intersections (`PolyInter`). -/
theorem inNP_closed_polyInter : ClosedUnderPolyInter InNP :=
  closed_redCTT_imp_polyInter inNP_closed_redCTT

/-- `InNP` is unconditionally closed under full monotone / positive truth-table reductions
`≤_{pos}^p`: guess an answer vector `a` accepted by the monotone evaluator `eval` together with
accepting witnesses for every query `q_i` marked `a[i] = true`. -/
theorem inNP_closed_redPosTT : ClosedUnderRedPosTT InNP := by
  rintro L A ⟨V, hV⟩ ⟨qs, eval, hqs, heval, hmono, hspec⟩
  have hqsCore : CorePolyTimeFn (fun x => encWordList (qs x)) :=
    (corePolyTimeFn_iff_bmPolyTimeFn _).mpr hqs
  have hevalCore : CorePolyTimeFn (fun p => [eval (fstWord p) (sndWord p)]) :=
    (corePolyTimeFn_iff_bmPolyTimeFn _).mpr heval
  have hVCore : CorePolyTimeFn (fun p => [V.eval (fstWord p) (sndWord p)]) :=
    (corePolyTimeFn_iff_bmPolyTimeFn _).mpr V.poly
  obtain ⟨cQ, dQ, hqBound⟩ := polyQueryList_bounds hqs
  obtain ⟨cE, dE, heLen⟩ := corePolyTimeFn_len_le hqsCore
  let cL := V.wCoeff * (cQ + 1) ^ V.wDeg
  let dL := dQ * V.wDeg
  -- Witness layout of length `M * (L + 1)`: first `M` bits are guessed answers `a`, followed by
  -- `M` witness blocks of length `L`.
  let checkAnsAndBlocks : Word → Word → Word → Bool := fun x a blks =>
    let M := cQ * (x.length + 1) ^ dQ
    let L := cL * (x.length + 1) ^ dL
    let m := (qs x).length
    (a.drop m).all (!·) &&
    eval x (a.take m) &&
    checkBlocks L M (fun i blk =>
      match getElem? (qs x) i with
      | some q =>
          if a.getD i false then (blk.drop (V.wLen q)).all (!·) && V.eval q (blk.take (V.wLen q))
          else blk.all (!·)
      | none => blk.all (!·)) blks
  -- Compute `|qs x|` in unary via a bounded loop over `encWordList (qs x)`.
  have hqsUnaryLen : CorePolyTimeFn (fun x => List.replicate (qs x).length true) := by
    let lstep : Bool → Word → Word → Word := fun _ acc _ =>
      let rem := fstWord acc
      let cnt := sndWord acc
      if rem.isEmpty then acc else pairWord (sndWord rem) (true :: cnt)
    have hacc := core_fst_of core_snd
    have hrem := core_fst_of hacc
    have hcnt := core_snd_of hacc
    have hlstep : CorePolyTimeFn (fun p =>
        lstep ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
      (core_ite (core_isNil_of hrem) hacc
        (core_pair (core_snd_of hrem) (core_consBit_of hcnt true))).of_eq fun p => by
        dsimp only [lstep]
        cases fstWord (fstWord (sndWord p)) <;> rfl
    have hloop := core_loopBits_bounded (core_polyBudget cQ dQ)
      (core_pair hqsCore (core_const [])) hlstep
      (fun u acc => ∃ ws k, acc = pairWord (encWordList ws) (List.replicate k true) ∧
        ws.length + k = (qs u).length ∧ (encWordList ws).length ≤ (encWordList (qs u)).length)
      (2 * cE + cQ + 4) (max dE dQ)
      (fun u => ⟨qs u, 0, rfl, Nat.add_zero _, le_rfl⟩)
      (fun u _ acc ⟨ws, k, haccEq, hsum, hlen⟩ => by
        subst haccEq
        have h1 : 1 ≤ (u.length + 1) ^ max dE dQ := one_le_succ_pow u.length _
        have hE : (u.length + 1) ^ dE ≤ (u.length + 1) ^ max dE dQ :=
          Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)
        have hQ : (u.length + 1) ^ dQ ≤ (u.length + 1) ^ max dE dQ :=
          Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)
        have heu := le_trans hlen (le_trans (heLen u) (Nat.mul_le_mul_left cE hE))
        have hku : k ≤ cQ * (u.length + 1) ^ max dE dQ :=
          le_trans (by omega : k ≤ (qs u).length)
            (le_trans (hqBound u).1 (Nat.mul_le_mul_left cQ hQ))
        refine ⟨?_, ?_⟩
        · rw [pairWord_length, List.length_replicate, Nat.add_mul, Nat.add_mul, Nat.mul_assoc]
          omega
        · cases ws with
          | nil => exact ⟨[], k, by simp [lstep, encWordList], hsum, hlen⟩
          | cons q rest =>
              have hne := isEmpty_pairWord_local q (encWordList rest)
              refine ⟨rest, k + 1, ?_, by simp at hsum ⊢; omega, ?_⟩
              · simp only [lstep, encWordList, fstWord_pairWord, sndWord_pairWord, hne,
                  Bool.false_eq_true, ↓reduceIte, List.replicate_succ]
              · simp only [encWordList, pairWord_length] at hlen
                omega)
    have hfold : ∀ (m : Nat) (ws : List Word) (k : Nat) (u : Word),
        ws.length ≤ m →
        sndWord ((List.replicate m true).foldl (fun a b => lstep b a u)
          (pairWord (encWordList ws) (List.replicate k true))) =
          List.replicate (k + ws.length) true := by
      intro m
      induction m with
      | zero =>
          intro ws k u hle
          have hnil : ws = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hle)
          subst hnil; simp
      | succ m ih =>
          intro ws k u hle
          rw [List.replicate_succ, List.foldl_cons]
          cases ws with
          | nil =>
              have hst : lstep true (pairWord (encWordList []) (List.replicate k true)) u =
                  pairWord (encWordList []) (List.replicate k true) := by simp [lstep, encWordList]
              rw [hst, ih [] k u (Nat.zero_le _)]
          | cons q rest =>
              have hne := isEmpty_pairWord_local q (encWordList rest)
              have hst : lstep true (pairWord (encWordList (q :: rest)) (List.replicate k true)) u =
                  pairWord (encWordList rest) (List.replicate (k + 1) true) := by
                simp only [lstep, encWordList, fstWord_pairWord, sndWord_pairWord, hne,
                  Bool.false_eq_true, ↓reduceIte, List.replicate_succ]
              rw [hst, ih rest (k + 1) u (by simp at hle; omega)]
              simp only [List.length_cons]
              rw [show k + 1 + rest.length = k + (rest.length + 1) by omega]
    exact (core_snd_of hloop).of_eq fun x => by
      simpa using hfold (cQ * (x.length + 1) ^ dQ) (qs x) 0 x (hqBound x).1
  -- Build the `CorePolyTimeFn` proof for `checkBlocks` step with answer stream `remA`.
  have hpoly : BMPolyTimeFn (fun p =>
      let x := fstWord p
      let w := sndWord p
      let M := cQ * (x.length + 1) ^ dQ
      [checkAnsAndBlocks x (w.take M) (w.drop M)]) := by
    let bstep : Bool → Word → Word → Word := fun _ acc u =>
      let x := fstWord u
      let L := cL * (x.length + 1) ^ dL
      let remQs := fstWord acc
      let r1 := sndWord acc
      let remA := fstWord r1
      let r2 := sndWord r1
      let remW := fstWord r2
      let ok := (sndWord r2).headD false
      let blk := remW.take L
      let remW' := remW.drop L
      let ai := remA.headD false
      let stepOk :=
        if remQs.isEmpty then blk.all (!·)
        else if ai then
          let q := fstWord remQs
          (blk.drop (V.wLen q)).all (!·) && V.eval q (blk.take (V.wLen q))
        else blk.all (!·)
      let remQs' := if remQs.isEmpty then [] else sndWord remQs
      pairWord remQs' (pairWord remA.tail (pairWord remW' [ok && stepOk]))
    have hacc := core_fst_of core_snd
    have hu := core_snd_of core_snd
    have hx := core_fst_of hu
    have hL : CorePolyTimeFn (fun p => List.replicate (cL * ((fstWord (sndWord (sndWord p))).length + 1) ^ dL) true) :=
      core_comp (core_polyBudget cL dL) hx
    have hremQs := core_fst_of hacc
    have hr1 := core_snd_of hacc
    have hremA := core_fst_of hr1
    have hr2 := core_snd_of hr1
    have hremW := core_fst_of hr2
    have hokW := core_snd_of hr2
    have hblk : CorePolyTimeFn (fun p =>
        (fstWord (sndWord (sndWord (fstWord (sndWord p))))).take
          (cL * ((fstWord (sndWord (sndWord p))).length + 1) ^ dL)) :=
      (core_comp core_takeUnary (core_pair hremW hL)).of_eq fun p => by simp [List.length_replicate]
    have hremW' : CorePolyTimeFn (fun p =>
        (fstWord (sndWord (sndWord (fstWord (sndWord p))))).drop
          (cL * ((fstWord (sndWord (sndWord p))).length + 1) ^ dL)) :=
      (core_comp core_dropUnary (core_pair hremW hL)).of_eq fun p => by simp [List.length_replicate]
    have hq := core_fst_of hremQs
    have hqBud : CorePolyTimeFn (fun p => List.replicate (V.wLen (fstWord (fstWord (fstWord (sndWord p))))) true) :=
      core_comp (core_polyBudget V.wCoeff V.wDeg) hq
    have hblkTake : CorePolyTimeFn (fun p =>
        ((fstWord (sndWord (sndWord (fstWord (sndWord p))))).take
          (cL * ((fstWord (sndWord (sndWord p))).length + 1) ^ dL)).take
          (V.wLen (fstWord (fstWord (fstWord (sndWord p)))))) :=
      (core_comp core_takeUnary (core_pair hblk hqBud)).of_eq fun p => by
        simp [List.length_replicate]
    have hqOk : CorePolyTimeFn (fun p =>
        let blk := (fstWord (sndWord (sndWord (fstWord (sndWord p))))).take
          (cL * ((fstWord (sndWord (sndWord p))).length + 1) ^ dL)
        let q := fstWord (fstWord (fstWord (sndWord p)))
        [(blk.drop (V.wLen q)).all (!·) && V.eval q (blk.take (V.wLen q))]) :=
      core_andBool
        ((core_comp core_allFalse (core_comp core_dropUnary (core_pair hblk hqBud))).of_eq fun p => by
          simp [List.length_replicate])
        ((core_comp hVCore (core_pair hq hblkTake)).of_eq fun p => by simp)
    have hstepOk : CorePolyTimeFn (fun p =>
        let remQs := fstWord (fstWord (sndWord p))
        let ai := (fstWord (sndWord (fstWord (sndWord p)))).headD false
        let blk := (fstWord (sndWord (sndWord (fstWord (sndWord p))))).take
          (cL * ((fstWord (sndWord (sndWord p))).length + 1) ^ dL)
        [if remQs.isEmpty then blk.all (!·)
         else if ai then (blk.drop (V.wLen (fstWord remQs))).all (!·) &&
           V.eval (fstWord remQs) (blk.take (V.wLen (fstWord remQs)))
         else blk.all (!·)]) :=
      (core_ite (core_isNil_of hremQs) (core_comp core_allFalse hblk)
        (core_ite (core_comp core_headBit hremA) hqOk (core_comp core_allFalse hblk))).of_eq fun p => by
        cases fstWord (fstWord (sndWord p)) with
        | nil => rfl
        | cons _ _ =>
            cases fstWord (sndWord (fstWord (sndWord p))) with
            | nil => rfl
            | cons a _ => cases a <;> rfl
    have hokB : CorePolyTimeFn (fun p =>
        [(sndWord (sndWord (sndWord (fstWord (sndWord p))))).headD false]) :=
      (core_ite (core_comp core_headBit hokW) (core_const [true]) (core_const [false])).of_eq fun p => by
        cases sndWord (sndWord (sndWord (fstWord (sndWord p)))) with | nil => rfl | cons b _ => cases b <;> rfl
    have hremQs' := core_ite (core_isNil_of hremQs) (core_const []) (core_snd_of hremQs)
    have hbstep : CorePolyTimeFn (fun p =>
        bstep ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
      (core_pair hremQs' (core_pair (core_tailW_of hremA) (core_pair hremW' (core_andBool hokB hstepOk)))).of_eq
        fun p => by
          dsimp only [bstep]
          cases fstWord (fstWord (sndWord p)) <;> rfl
    have hM := core_comp (core_polyBudget cQ dQ) core_fst
    have haFn : CorePolyTimeFn (fun p => (sndWord p).take (cQ * ((fstWord p).length + 1) ^ dQ)) :=
      (core_comp core_takeUnary (core_pair core_snd hM)).of_eq fun p => by simp [List.length_replicate]
    have hblksFn : CorePolyTimeFn (fun p => (sndWord p).drop (cQ * ((fstWord p).length + 1) ^ dQ)) :=
      (core_comp core_dropUnary (core_pair core_snd hM)).of_eq fun p => by simp [List.length_replicate]
    have hloop := core_loopBits_bounded hM
      (core_pair (core_comp hqsCore core_fst) (core_pair haFn (core_pair hblksFn (core_const [true]))))
      hbstep
      (fun u acc => ∃ remQs remA remW ok,
        acc = pairWord remQs (pairWord remA (pairWord remW [ok])) ∧
        remQs.length ≤ cE * (u.length + 1) ^ dE ∧
        remA.length ≤ u.length ∧ remW.length ≤ u.length)
      (2 * cE + 10) (max dE 1)
      (fun u => ⟨encWordList (qs (fstWord u)),
        (sndWord u).take (cQ * ((fstWord u).length + 1) ^ dQ),
        (sndWord u).drop (cQ * ((fstWord u).length + 1) ^ dQ), true, rfl,
        le_trans (heLen (fstWord u))
          (Nat.mul_le_mul_left cE (Nat.pow_le_pow_left (Nat.succ_le_succ (fstWord_length_le u)) dE)),
        (by rw [List.length_take]; exact le_trans (Nat.min_le_right _ _) (sndWord_length_le u)),
        le_trans (List.length_drop .. ▸ Nat.sub_le _ _) (sndWord_length_le u)⟩)
      (fun u _ acc ⟨remQs, remA, remW, ok, haccEq, hqLe, haLe, hwLe⟩ => by
        subst haccEq
        have h1 : 1 ≤ (u.length + 1) ^ max dE 1 := one_le_succ_pow u.length _
        have hE : (u.length + 1) ^ dE ≤ (u.length + 1) ^ max dE 1 :=
          Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)
        have huP : u.length + 1 ≤ (u.length + 1) ^ max dE 1 := Nat.le_self_pow (by omega) _
        have hqLe' : remQs.length ≤ cE * (u.length + 1) ^ max dE 1 :=
          le_trans hqLe (Nat.mul_le_mul_left cE hE)
        refine ⟨?_, ?_⟩
        · rw [pairWord_length, pairWord_length, pairWord_length, List.length_singleton,
            Nat.add_mul, Nat.mul_assoc]
          omega
        · refine ⟨if remQs.isEmpty then [] else sndWord remQs, remA.tail,
            remW.drop (cL * ((fstWord u).length + 1) ^ dL),
            ok && (if remQs.isEmpty then (remW.take (cL * ((fstWord u).length + 1) ^ dL)).all (!·)
              else if remA.headD false then
                (((remW.take (cL * ((fstWord u).length + 1) ^ dL)).drop (V.wLen (fstWord remQs))).all (!·) &&
                  V.eval (fstWord remQs)
                    ((remW.take (cL * ((fstWord u).length + 1) ^ dL)).take (V.wLen (fstWord remQs))))
              else (remW.take (cL * ((fstWord u).length + 1) ^ dL)).all (!·)),
            by simp only [bstep, fstWord_pairWord, sndWord_pairWord, List.headD_cons],
            ?_, le_trans (by cases remA <;> simp) haLe,
            le_trans (List.length_drop .. ▸ Nat.sub_le _ _) hwLe⟩
          cases remQs with
          | nil => simp
          | cons _ _ => exact le_trans (sndWord_length_le _) hqLe)
    have hfold : ∀ (m : Nat) (ws : List Word) (remA remW : Word) (ok : Bool) (u : Word),
        let L := cL * ((fstWord u).length + 1) ^ dL
        sndWord (sndWord (sndWord ((List.replicate m true).foldl (fun a b => bstep b a u)
          (pairWord (encWordList ws) (pairWord remA (pairWord remW [ok])))))) =
        [ok && checkBlocks L m (fun i blk =>
          match getElem? ws i with
          | some q =>
              if remA.getD i false then (blk.drop (V.wLen q)).all (!·) && V.eval q (blk.take (V.wLen q))
              else blk.all (!·)
          | none => blk.all (!·)) remW] := by
      intro m
      induction m with
      | zero => intro ws remA remW ok u; simp [checkBlocks]
      | succ m ih =>
          intro ws remA remW ok u
          rw [List.replicate_succ, List.foldl_cons]
          have hgetD0 : remA.getD 0 false = remA.headD false := by cases remA <;> rfl
          have hgetDS : ∀ i : Nat, remA.tail.getD i false = remA.getD (i + 1) false := by
            intro i; cases remA <;> simp
          cases ws with
          | nil =>
              have hst : bstep true (pairWord (encWordList []) (pairWord remA (pairWord remW [ok]))) u =
                  pairWord (encWordList []) (pairWord remA.tail
                    (pairWord (remW.drop (cL * ((fstWord u).length + 1) ^ dL))
                      [ok && (remW.take (cL * ((fstWord u).length + 1) ^ dL)).all (!·)])) := by
                simp [bstep, encWordList]
              rw [hst, ih [] remA.tail _ _ u]
              simp only [checkBlocks, List.getElem?_nil, Bool.and_assoc]
          | cons q rest =>
              have hne := isEmpty_pairWord_local q (encWordList rest)
              have hst : bstep true (pairWord (encWordList (q :: rest)) (pairWord remA (pairWord remW [ok]))) u =
                  pairWord (encWordList rest) (pairWord remA.tail
                    (pairWord (remW.drop (cL * ((fstWord u).length + 1) ^ dL))
                      [ok && (if remA.headD false then
                        ((remW.take (cL * ((fstWord u).length + 1) ^ dL)).drop (V.wLen q)).all (!·) &&
                          V.eval q ((remW.take (cL * ((fstWord u).length + 1) ^ dL)).take (V.wLen q))
                        else (remW.take (cL * ((fstWord u).length + 1) ^ dL)).all (!·))])) := by
                simp only [bstep, encWordList, fstWord_pairWord, sndWord_pairWord, List.headD_cons,
                  hne, Bool.false_eq_true, ↓reduceIte]
              rw [hst, ih rest remA.tail _ _ u]
              simp only [checkBlocks, List.getElem?_cons_zero, List.getElem?_cons_succ, hgetD0,
                Bool.and_assoc]
              congr 3
              have hfun : (fun (i : Nat) (blk : Word) =>
                  match getElem? rest i with
                  | some q' =>
                      if remA.tail.getD i false then
                        (blk.drop (V.wLen q')).all (!·) && V.eval q' (blk.take (V.wLen q'))
                      else blk.all (!·)
                  | none => blk.all (!·)) =
                (fun (i : Nat) (blk : Word) =>
                  match getElem? rest i with
                  | some q' =>
                      if remA.getD (i + 1) false then
                        (blk.drop (V.wLen q')).all (!·) && V.eval q' (blk.take (V.wLen q'))
                      else blk.all (!·)
                  | none => blk.all (!·)) := by
                funext i blk; rw [hgetDS i]
              rw [hfun]
    have hblksOk : CorePolyTimeFn (fun p =>
        let x := fstWord p
        let M := cQ * (x.length + 1) ^ dQ
        let L := cL * (x.length + 1) ^ dL
        [checkBlocks L M (fun i blk =>
          match getElem? (qs x) i with
          | some q =>
              if ((sndWord p).take M).getD i false then
                (blk.drop (V.wLen q)).all (!·) && V.eval q (blk.take (V.wLen q))
              else blk.all (!·)
          | none => blk.all (!·)) ((sndWord p).drop M)]) :=
      (core_snd_of (core_snd_of (core_snd_of hloop))).of_eq fun p => by
        simpa using hfold (cQ * ((fstWord p).length + 1) ^ dQ) (qs (fstWord p))
          ((sndWord p).take (cQ * ((fstWord p).length + 1) ^ dQ))
          ((sndWord p).drop (cQ * ((fstWord p).length + 1) ^ dQ)) true p
    have hmU := core_comp hqsUnaryLen core_fst
    have haPad : CorePolyTimeFn (fun p =>
        [(((sndWord p).take (cQ * ((fstWord p).length + 1) ^ dQ)).drop (qs (fstWord p)).length).all (!·)]) :=
      (core_comp core_allFalse (core_comp core_dropUnary (core_pair haFn hmU))).of_eq fun p => by
        simp [List.length_replicate]
    have haTakeM : CorePolyTimeFn (fun p =>
        ((sndWord p).take (cQ * ((fstWord p).length + 1) ^ dQ)).take (qs (fstWord p)).length) :=
      (core_comp core_takeUnary (core_pair haFn hmU)).of_eq fun p => by
        simp [List.length_replicate]
    have hevA : CorePolyTimeFn (fun p =>
        [eval (fstWord p) (((sndWord p).take (cQ * ((fstWord p).length + 1) ^ dQ)).take (qs (fstWord p)).length)]) :=
      (core_comp hevalCore (core_pair core_fst haTakeM)).of_eq fun p => by simp
    refine (corePolyTimeFn_iff_bmPolyTimeFn _).mp ?_
    exact (core_andBool (core_andBool haPad hevA) hblksOk).of_eq fun p => rfl
  let W : PolyVerifier :=
    { eval := fun x w =>
        let M := cQ * (x.length + 1) ^ dQ
        checkAnsAndBlocks x (w.take M) (w.drop M)
      poly := hpoly
      wCoeff := cQ * (cL + 1)
      wDeg := dQ + dL }
  refine ⟨W, fun x => ?_⟩
  set M := cQ * (x.length + 1) ^ dQ
  set L := cL * (x.length + 1) ^ dL
  have hWlen : W.wLen x = M + M * L + (W.wLen x - (M + M * L)) := by
    have h1 : 1 ≤ (x.length + 1) ^ dL := one_le_succ_pow x.length dL
    have hle : M + M * L ≤ W.wLen x := by
      dsimp only [W, PolyVerifier.wLen, M, L]
      rw [Nat.pow_add]
      have : cQ * (x.length + 1) ^ dQ + cQ * (x.length + 1) ^ dQ * (cL * (x.length + 1) ^ dL) ≤
          cQ * (x.length + 1) ^ dQ * (x.length + 1) ^ dL +
          cQ * (x.length + 1) ^ dQ * (cL * (x.length + 1) ^ dL) := by
        have hstep := Nat.mul_le_mul_left (cQ * (x.length + 1) ^ dQ) h1
        omega
      have hring : cQ * (cL + 1) * ((x.length + 1) ^ dQ * (x.length + 1) ^ dL) =
          cQ * (x.length + 1) ^ dQ * (x.length + 1) ^ dL +
          cQ * (x.length + 1) ^ dQ * (cL * (x.length + 1) ^ dL) := by ring
      omega
    omega
  rw [hspec x, witnessCount, countWords_pos_iff]
  constructor
  · intro hev
    let aStar := (qs x).map A ++ List.replicate (M - (qs x).length) false
    have haStarLen : aStar.length = M := by
      have hmLe := (hqBound x).1
      simp only [aStar, List.length_append, List.length_map, List.length_replicate]
      omega
    have hblkExists : ∀ i : Nat, ∃ blk : Word, blk.length = L ∧
        (match getElem? (qs x) i with
         | some q =>
             if aStar.getD i false then (blk.drop (V.wLen q)).all (!·) && V.eval q (blk.take (V.wLen q))
             else blk.all (!·)
         | none => blk.all (!·)) = true := by
      intro i
      by_cases hi : i < (qs x).length
      · rw [List.getElem?_eq_getElem hi]
        let l := qs x
        have hqLen : l[i].length ≤ cQ * (x.length + 1) ^ dQ := (hqBound x).2 l[i] (List.getElem_mem hi)
        have hVLe : V.wLen l[i] ≤ L := poly_comp_le hqLen
        have haI : aStar.getD i false = A l[i] := by
          have hiMap : i < ((qs x).map A).length := by simp [hi]
          simp [aStar, List.getD_eq_getElem?_getD, List.getElem?_append_left hiMap,
            List.getElem?_eq_getElem hiMap, l]
        rw [haI]
        cases hAi : A l[i] with
        | false => exact ⟨List.replicate L false, List.length_replicate, by simp⟩
        | true =>
            have hpos := (hV l[i]).mp hAi
            rcases (countWords_pos_iff (V.wLen l[i]) (V.eval l[i])).mp hpos with ⟨v, hvLen, hvOk⟩
            refine ⟨v ++ List.replicate (L - V.wLen l[i]) false, by simp [hvLen]; omega, ?_⟩
            simp only [↓reduceIte, Bool.and_eq_true]
            refine ⟨?_, ?_⟩
            · rw [← hvLen, List.drop_append_of_le_length le_rfl]
              simp
            · rw [← hvLen, List.take_append_of_le_length le_rfl, List.take_length]
              exact hvOk
      · rw [List.getElem?_eq_none (Nat.le_of_not_lt hi)]
        exact ⟨List.replicate L false, List.length_replicate, by simp⟩
    have hmkBlks : ∀ (k : Nat) (pred : Nat → Word → Bool),
        (∀ i, ∃ blk : Word, blk.length = L ∧ pred i blk = true) →
        ∃ ws : Word, ws.length = k * L ∧ checkBlocks L k pred ws = true := by
      intro k
      induction k with
      | zero => intro pred _; exact ⟨[], by simp, rfl⟩
      | succ k ih =>
          intro pred hex
          rcases hex 0 with ⟨b0, hb0Len, hb0Ok⟩
          rcases ih (fun i => pred (i + 1)) (fun i => hex (i + 1)) with ⟨bs, hbsLen, hbsOk⟩
          refine ⟨b0 ++ bs, by rw [List.length_append, hb0Len, hbsLen, Nat.add_mul, Nat.one_mul]; omega, ?_⟩
          simp [checkBlocks, hb0Len, hb0Ok, hbsOk]
    rcases hmkBlks M _ hblkExists with ⟨blks, hblksLen, hblksOk⟩
    let w := aStar ++ blks ++ List.replicate (W.wLen x - (M + M * L)) false
    refine ⟨w, ?_, ?_⟩
    · simp only [w, List.length_append, haStarLen, hblksLen, List.length_replicate]
      omega
    · have htakeM : w.take M = aStar := by
        simp [w, List.append_assoc, haStarLen]
      have hdropM : w.drop M = blks ++ List.replicate (W.wLen x - (M + M * L)) false := by
        simp [w, List.append_assoc, haStarLen]
      have hchkAppend : ∀ (k : Nat) (pred : Nat → Word → Bool) (u extra : Word),
          u.length = k * L → checkBlocks L k pred u = true →
          checkBlocks L k pred (u ++ extra) = true := by
        intro k
        induction k with
        | zero => intro pred u extra _ _; rfl
        | succ k ih =>
            intro pred u extra huLen huOk
            simp only [checkBlocks, Bool.and_eq_true] at huOk ⊢
            have hLle : L ≤ u.length := by rw [huLen, Nat.add_mul, Nat.one_mul]; omega
            rw [List.take_append_of_le_length hLle, List.drop_append_of_le_length hLle]
            exact ⟨huOk.1, ih (fun i => pred (i + 1)) (u.drop L) extra
              (by rw [List.length_drop, huLen, Nat.add_mul, Nat.one_mul]; omega) huOk.2⟩
      dsimp only [W, checkAnsAndBlocks]
      rw [htakeM, hdropM]
      have hmapLen : ((qs x).map A).length = (qs x).length := List.length_map ..
      have hdropA : (aStar.drop (qs x).length).all (!·) = true := by
        dsimp only [aStar]
        rw [← hmapLen, List.drop_append_of_le_length le_rfl, List.drop_length]
        simp
      have htakeA : aStar.take (qs x).length = (qs x).map A := by
        dsimp only [aStar]
        rw [← hmapLen, List.take_append_of_le_length le_rfl, List.take_length]
      simp only [Bool.and_eq_true, hdropA, htakeA, hev, true_and]
      exact hchkAppend M _ blks _ hblksLen hblksOk
  · rintro ⟨w, _, hwOk⟩
    dsimp only [W, checkAnsAndBlocks] at hwOk
    simp only [Bool.and_eq_true] at hwOk
    rcases hwOk with ⟨⟨_, hevTake⟩, hblksOk⟩
    have haLen : (w.take M).length = M := by
      rw [List.length_take]
      have : M ≤ w.length := by omega
      omega
    have hmLeM : (qs x).length ≤ M := (hqBound x).1
    have htakeLen : ((w.take M).take (qs x).length).length = (qs x).length := by
      rw [List.length_take, haLen]; omega
    have hchkExtract : ∀ (k : Nat) (pred : Nat → Word → Bool) (u : Word),
        checkBlocks L k pred u = true → ∀ i < k, ∃ blk : Word, pred i blk = true := by
      intro k
      induction k with
      | zero => intro pred u _ i hi; omega
      | succ k ih =>
          intro pred u hok i hi
          simp only [checkBlocks, Bool.and_eq_true] at hok
          cases i with
          | zero => exact ⟨u.take L, hok.1⟩
          | succ j => exact ih (fun r => pred (r + 1)) (u.drop L) hok.2 j (Nat.lt_of_succ_lt_succ hi)
    have hpointwise : ∀ i : Nat,
        ((w.take M).take (qs x).length).getD i false = true →
        ((qs x).map A).getD i false = true := by
      intro i hiTrue
      by_cases hi : i < (qs x).length
      · have hiA : (w.take M).getD i false = true := by
          simpa [List.getD_eq_getElem?_getD, List.getElem?_take, hi] using hiTrue
        rcases hchkExtract M _ (w.drop M) hblksOk i (lt_of_lt_of_le hi hmLeM) with ⟨blk, hblkOk⟩
        rw [List.getElem?_eq_getElem hi, hiA] at hblkOk
        simp only [↓reduceIte, Bool.and_eq_true] at hblkOk
        let l := qs x
        have hqLen : l[i].length ≤ cQ * (x.length + 1) ^ dQ := (hqBound x).2 l[i] (List.getElem_mem hi)
        have hVLe : V.wLen l[i] ≤ L := poly_comp_le hqLen
        -- `blk` comes from `take L`, wait: `blk` might be shorter if `w` was shorter, so use `w.length`!
        -- Wait: we know `M + M * L ≤ w.length`, so `blk.length = L`! Let's prove `blk.length = L` in `hchkExtract`!
        have hAi : A l[i] = true := by
          -- We need `(blk.take (V.wLen l[i])).length = V.wLen l[i]`, which holds iff `V.wLen l[i] ≤ blk.length`!
          -- Strengthen `hchkExtract` to require `k * L ≤ u.length` and yield `blk.length = L`.
          have hchkLen : ∀ (k : Nat) (pred : Nat → Word → Bool) (u : Word),
              k * L ≤ u.length → checkBlocks L k pred u = true →
              ∀ j < k, ∃ blk : Word, blk.length = L ∧ pred j blk = true := by
            intro k
            induction k with
            | zero => intro pred u _ _ j hj; omega
            | succ k ih =>
                intro pred u huLen hok j hj
                simp only [checkBlocks, Bool.and_eq_true] at hok
                have hLle : L ≤ u.length := by rw [Nat.add_mul, Nat.one_mul] at huLen; omega
                cases j with
                | zero => exact ⟨u.take L, by rw [List.length_take]; omega, hok.1⟩
                | succ r =>
                    exact ih (fun s => pred (s + 1)) (u.drop L)
                      (by rw [List.length_drop]; rw [Nat.add_mul, Nat.one_mul] at huLen; omega)
                      hok.2 r (Nat.lt_of_succ_lt_succ hj)
          have hdropLen : M * L ≤ (w.drop M).length := by
            rw [List.length_drop]; omega
          rcases hchkLen M _ (w.drop M) hdropLen hblksOk i (lt_of_lt_of_le hi hmLeM) with
            ⟨blk', hblk'Len, hblk'Ok⟩
          rw [List.getElem?_eq_getElem hi, hiA] at hblk'Ok
          simp only [↓reduceIte, Bool.and_eq_true] at hblk'Ok
          exact (hV l[i]).mpr ((countWords_pos_iff (V.wLen l[i]) (V.eval l[i])).mpr
            ⟨blk'.take (V.wLen l[i]), by rw [List.length_take, hblk'Len]; omega, hblk'Ok.2⟩)
        have hiMap : i < ((qs x).map A).length := by simp [hi]
        simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiMap, l] using hAi
      · have hnone : getElem? ((w.take M).take (qs x).length) i = none :=
          List.getElem?_eq_none (by rw [htakeLen]; exact Nat.le_of_not_lt hi)
        simp [List.getD_eq_getElem?_getD, hnone] at hiTrue
    exact hmono x ((w.take M).take (qs x).length) ((qs x).map A)
      htakeLen (List.length_map ..) hpointwise hevTake

/-! ## Section 3: Unconditional Closures of `UP` and `FewP` & Polynomial-vs-Constant Distinction -/

/-- `InP` is contained in `InUP`. -/
theorem inP_subset_inUP {L : Language} (hL : InP L) : InUP L := by
  refine ⟨verOfP L hL, fun x => ?_, fun x => ?_⟩
  · rw [witnessCount_verOfP]; cases L x <;> decide
  · rw [witnessCount_verOfP]; cases L x <;> simp

/-- `InUP` is closed under `≤_m^p`. -/
theorem inUP_closed_redM : ClosedUnderRedM InUP := by
  rintro L A ⟨V, huniq, hV⟩ ⟨f, hf, hred⟩
  refine ⟨verPrecomp V f hf, fun x => ?_, fun x => ?_⟩
  · rw [witnessCount_verPrecomp]; exact huniq (f x)
  · rw [witnessCount_verPrecomp, hred x]; exact hV (f x)

/-- `InUP` is closed under finite intersection `∩` (pairing unique witnesses preserves `# ≤ 1`). -/
theorem inUP_closed_inter : ClosedUnderInter InUP := by
  rintro A B ⟨V₁, hu₁, hV₁⟩ ⟨V₂, hu₂, hV₂⟩
  refine ⟨verProd V₁ V₂, fun x => ?_, fun x => ?_⟩
  · rw [witnessCount_verProd]
    have h1 := hu₁ x; have h2 := hu₂ x
    exact Nat.mul_le_mul h1 h2
  · rw [witnessCount_verProd, langInter, Bool.and_eq_true, hV₁ x, hV₂ x]
    have h1 := hu₁ x; have h2 := hu₂ x
    constructor
    · rintro ⟨e1, e2⟩; rw [e1, e2]
    · intro hmul
      have : witnessCount V₁ x = 1 ∧ witnessCount V₂ x = 1 := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with h10 | h11
        · rw [h10] at hmul; simp at hmul
        · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h2 with h20 | h21
          · rw [h20] at hmul; simp at hmul
          · exact ⟨h11, h21⟩
      exact this

/-- `InUP` is closed under `P`-partition (`if p x then A x else B x`). -/
theorem inUP_closed_ifP {p A B : Language} (hp : InP p) (hA : InUP A) (hB : InUP B) :
    InUP (fun x => if p x then A x else B x) := by
  rcases hA with ⟨V₁, hu₁, hV₁⟩
  rcases hB with ⟨V₂, hu₂, hV₂⟩
  refine ⟨verIfP p hp V₁ V₂, fun x => ?_, fun x => ?_⟩
  · rw [witnessCount_verIfP]; cases hpx : p x <;> simp [hu₁ x, hu₂ x]
  · rw [witnessCount_verIfP]; cases hpx : p x <;> simp [hpx, hV₁ x, hV₂ x]

/-- `InUP` is closed under marked disjoint join `A ⊕ B`. -/
theorem inUP_closed_join : ClosedUnderJoin InUP := by
  rintro A B ⟨V₁, hu₁, hV₁⟩ ⟨V₂, hu₂, hV₂⟩
  have hNil : InP (fun x : Word => x.isEmpty) := bmPolyTimeFn_isNil
  have hHead : InP (fun x : Word => x.headD false) :=
    (corePolyTimeFn_iff_bmPolyTimeFn _).mp
      ((core_ite core_headBit (core_const [true]) (core_const [false])).of_eq fun x => by
        cases x with | nil => rfl | cons b _ => cases b <;> rfl)
  let V₁' := verPrecomp V₁ List.tail bmPolyTimeFn_tailW
  let V₂' := verPrecomp V₂ List.tail bmPolyTimeFn_tailW
  refine ⟨verIfP _ hNil (verConst false) (verIfP _ hHead V₂' V₁'), fun x => ?_, fun x => ?_⟩
  · rw [witnessCount_verIfP]
    cases x with
    | nil => simp
    | cons b r =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, witnessCount_verIfP,
          List.headD_cons]
        cases b with
        | false => simpa [V₁', witnessCount_verPrecomp] using hu₁ r
        | true => simpa [V₂', witnessCount_verPrecomp] using hu₂ r
  · rw [witnessCount_verIfP]
    cases x with
    | nil => simp [langJoin]
    | cons b r =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, witnessCount_verIfP,
          List.headD_cons]
        cases b with
        | false => simpa [langJoin, V₁', witnessCount_verPrecomp] using hV₁ r
        | true => simpa [langJoin, V₂', witnessCount_verPrecomp] using hV₂ r

/-- `InUP` is unconditionally closed under **disjoint union**: if `A` and `B` never both accept
the same input `x`, then `A ∪ B ∈ UP` via `verSum`. -/
theorem inUP_closed_disjoint_union {A B : Language}
    (hdisj : ∀ x : Word, ¬ (A x = true ∧ B x = true))
    (hA : InUP A) (hB : InUP B) :
    InUP (langUnion A B) := by
  rcases hA with ⟨V₁, hu₁, hV₁⟩
  rcases hB with ⟨V₂, hu₂, hV₂⟩
  refine ⟨verSum V₁ V₂, fun x => ?_, fun x => ?_⟩
  · rw [witnessCount_verSum]
    have h1 := hu₁ x; have h2 := hu₂ x
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with h10 | h11
    · omega
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h2 with h20 | h21
      · omega
      · exact absurd ⟨(hV₁ x).mpr h11, (hV₂ x).mpr h21⟩ (hdisj x)
  · rw [witnessCount_verSum, langUnion, Bool.or_eq_true, hV₁ x, hV₂ x]
    have h1 := hu₁ x; have h2 := hu₂ x
    constructor
    · rintro (h11 | h21)
      · have h20 : witnessCount V₂ x = 0 := by
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h2 with h20 | h21
          · exact h20
          · exact absurd ⟨(hV₁ x).mpr h11, (hV₂ x).mpr h21⟩ (hdisj x)
        omega
      · have h10 : witnessCount V₁ x = 0 := by
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with h10 | h11
          · exact h10
          · exact absurd ⟨(hV₁ x).mpr h11, (hV₂ x).mpr h21⟩ (hdisj x)
        omega
    · intro hsum
      omega

/-- `InFewP` is closed under `≤_m^p`. -/
theorem inFewP_closed_redM : ClosedUnderRedM InFewP := by
  rintro L A ⟨V, c, d, hbound, hV⟩ ⟨f, hf, hred⟩
  obtain ⟨cF, dF, hfLen⟩ := bmPolyTimeFn_len_le hf
  refine ⟨verPrecomp V f hf, c * (cF + 1) ^ d, dF * d, fun x => ?_, fun x => ?_⟩
  · rw [witnessCount_verPrecomp]
    exact le_trans (hbound (f x)) (poly_comp_le (hfLen x))
  · rw [witnessCount_verPrecomp, hred x]; exact hV (f x)

/-- `InFewP` is closed under finite union `∪`. -/
theorem inFewP_closed_union : ClosedUnderUnion InFewP := by
  rintro A B ⟨V₁, c₁, d₁, hb₁, hV₁⟩ ⟨V₂, c₂, d₂, hb₂, hV₂⟩
  refine ⟨verSum V₁ V₂, c₁ + c₂, max d₁ d₂, fun x => ?_, fun x => ?_⟩
  · rw [witnessCount_verSum]
    exact le_trans (Nat.add_le_add (hb₁ x) (hb₂ x)) (poly_add_le c₁ d₁ c₂ d₂ x.length)
  · rw [witnessCount_verSum, langUnion, Bool.or_eq_true, hV₁ x, hV₂ x]
    omega

/-- `InFewP` is closed under finite intersection `∩` (`# ≤ q₁(n) · q₂(n)` stays polynomial). -/
theorem inFewP_closed_inter : ClosedUnderInter InFewP := by
  rintro A B ⟨V₁, c₁, d₁, hb₁, hV₁⟩ ⟨V₂, c₂, d₂, hb₂, hV₂⟩
  refine ⟨verProd V₁ V₂, c₁ * c₂, d₁ + d₂, fun x => ?_, fun x => ?_⟩
  · rw [witnessCount_verProd, Nat.pow_add]
    calc witnessCount V₁ x * witnessCount V₂ x
        ≤ (c₁ * (x.length + 1) ^ d₁) * (c₂ * (x.length + 1) ^ d₂) :=
          Nat.mul_le_mul (hb₁ x) (hb₂ x)
      _ = c₁ * c₂ * ((x.length + 1) ^ d₁ * (x.length + 1) ^ d₂) := by ring
  · rw [witnessCount_verProd, langInter, Bool.and_eq_true, hV₁ x, hV₂ x]
    constructor
    · rintro ⟨h1, h2⟩; exact Nat.mul_pos h1 h2
    · intro hmul
      exact ⟨Nat.pos_of_mul_pos_right hmul, Nat.pos_of_mul_pos_left hmul⟩

/-- `InFewP` is closed under `P`-partition (`if p x then A x else B x`). -/
theorem inFewP_closed_ifP {p A B : Language} (hp : InP p) (hA : InFewP A) (hB : InFewP B) :
    InFewP (fun x => if p x then A x else B x) := by
  rcases hA with ⟨V₁, c₁, d₁, hb₁, hV₁⟩
  rcases hB with ⟨V₂, c₂, d₂, hb₂, hV₂⟩
  refine ⟨verIfP p hp V₁ V₂, c₁ + c₂, max d₁ d₂, fun x => ?_, fun x => ?_⟩
  · rw [witnessCount_verIfP]
    have hsum := poly_add_le c₁ d₁ c₂ d₂ x.length
    cases hpx : p x with
    | true => exact le_trans (hb₁ x) (by omega)
    | false => exact le_trans (hb₂ x) (by omega)
  · rw [witnessCount_verIfP]; cases hpx : p x <;> simp [hpx, hV₁ x, hV₂ x]

/-- `InFewP` is closed under marked disjoint join `A ⊕ B`. -/
theorem inFewP_closed_join : ClosedUnderJoin InFewP := by
  rintro A B ⟨V₁, c₁, d₁, hb₁, hV₁⟩ ⟨V₂, c₂, d₂, hb₂, hV₂⟩
  have hNil : InP (fun x : Word => x.isEmpty) := bmPolyTimeFn_isNil
  have hHead : InP (fun x : Word => x.headD false) :=
    (corePolyTimeFn_iff_bmPolyTimeFn _).mp
      ((core_ite core_headBit (core_const [true]) (core_const [false])).of_eq fun x => by
        cases x with | nil => rfl | cons b _ => cases b <;> rfl)
  let V₁' := verPrecomp V₁ List.tail bmPolyTimeFn_tailW
  let V₂' := verPrecomp V₂ List.tail bmPolyTimeFn_tailW
  refine ⟨verIfP _ hNil (verConst false) (verIfP _ hHead V₂' V₁'), c₁ + c₂, max d₁ d₂,
    fun x => ?_, fun x => ?_⟩
  · rw [witnessCount_verIfP]
    cases x with
    | nil => simp
    | cons b r =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, witnessCount_verIfP,
          List.headD_cons]
        have hsum := poly_add_le c₁ d₁ c₂ d₂ (b :: r).length
        have hpow1 : (r.length + 1) ^ d₁ ≤ ((b :: r).length + 1) ^ d₁ :=
          Nat.pow_le_pow_left (by simp) d₁
        have hpow2 : (r.length + 1) ^ d₂ ≤ ((b :: r).length + 1) ^ d₂ :=
          Nat.pow_le_pow_left (by simp) d₂
        cases b with
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, V₁', witnessCount_verPrecomp, List.tail_cons]
            exact le_trans (hb₁ r) (le_trans (Nat.mul_le_mul_left c₁ hpow1) (by omega))
        | true =>
            simp only [↓reduceIte, V₂', witnessCount_verPrecomp, List.tail_cons]
            exact le_trans (hb₂ r) (le_trans (Nat.mul_le_mul_left c₂ hpow2) (by omega))
  · rw [witnessCount_verIfP]
    cases x with
    | nil => simp [langJoin]
    | cons b r =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, witnessCount_verIfP,
          List.headD_cons]
        cases b with
        | false => simpa [langJoin, V₁', witnessCount_verPrecomp] using hV₁ r
        | true => simpa [langJoin, V₂', witnessCount_verPrecomp] using hV₂ r

private theorem list_sum_le_length_mul_max {xs : List Nat} {B : Nat}
    (h : ∀ a ∈ xs, a ≤ B) : xs.sum ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
      simp only [List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      have ha := h a (List.mem_cons_self ..)
      have hr := ih (fun y hy => h y (List.mem_cons_of_mem a hy))
      omega

private theorem list_prod_le_pow_of_le {xs : List Nat} {B : Nat}
    (h : ∀ a ∈ xs, a ≤ B) : xs.prod ≤ B ^ xs.length := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
      simp only [List.prod_cons, List.length_cons, Nat.pow_succ]
      have ha := h a (List.mem_cons_self ..)
      have hr := ih (fun y hy => h y (List.mem_cons_of_mem a hy))
      calc a * rest.prod ≤ B * B ^ rest.length := Nat.mul_le_mul ha hr
        _ = B ^ rest.length * B := Nat.mul_comm _ _

/-- `InFewP` is unconditionally closed under `≤_{dtt}^p` (polynomial disjunction sums polynomial
witness bounds: `∑_{i < m} q(|q_i|) ≤ m · q(L) = poly`). -/
theorem inFewP_closed_redDTT : ClosedUnderRedDTT InFewP := by
  rintro L A ⟨V, c, d, hbound, hV⟩ ⟨qs, hqs, hspec⟩
  obtain ⟨cQ, dQ, hqBound⟩ := polyQueryList_bounds hqs
  refine ⟨verOneHotSum V qs hqs, cQ * (c * (cQ + 1) ^ d), dQ + dQ * d, fun x => ?_, fun x => ?_⟩
  · rw [witnessCount_verOneHotSum]
    have hall : ∀ n ∈ (qs x).map (witnessCount V),
        n ≤ c * (cQ + 1) ^ d * (x.length + 1) ^ (dQ * d) := by
      intro n hn
      rcases List.mem_map.mp hn with ⟨q, hq, rfl⟩
      exact le_trans (hbound q) (poly_comp_le ((hqBound x).2 q hq))
    have hsum := list_sum_le_length_mul_max hall
    rw [List.length_map] at hsum
    calc ((qs x).map (witnessCount V)).sum
        ≤ (qs x).length * (c * (cQ + 1) ^ d * (x.length + 1) ^ (dQ * d)) := hsum
      _ ≤ (cQ * (x.length + 1) ^ dQ) * (c * (cQ + 1) ^ d * (x.length + 1) ^ (dQ * d)) :=
          Nat.mul_le_mul_right _ (hqBound x).1
      _ = cQ * (c * (cQ + 1) ^ d) * (x.length + 1) ^ (dQ + dQ * d) := by
          rw [Nat.pow_add]; ring
  · rw [witnessCount_verOneHotSum, hspec x, List.any_eq_true, one_le_list_sum_iff]
    constructor
    · rintro ⟨q, hq, hAq⟩
      exact ⟨witnessCount V q, List.mem_map.mpr ⟨q, hq, rfl⟩, (hV q).mp hAq⟩
    · rintro ⟨n, hn, hpos⟩
      rcases List.mem_map.mp hn with ⟨q, hq, rfl⟩
      exact ⟨q, hq, (hV q).mpr hpos⟩

/-- **Constant-`k` Conjunction Closure of `FewP`:**
For any fixed constant `k : Nat`, a `k`-bounded conjunctive reduction (`(qs x).length ≤ k`)
preserves `InFewP`, because `∏_{i < k} q(|q_i|) ≤ (q(L(|x|)))^k` remains polynomial in `|x|`. -/
theorem fewP_closed_bounded_k_conj (k : Nat) {L A : Language} (hA : InFewP A)
    {qs : Word → List Word} (hqs : PolyQueryList qs)
    (hk : ∀ x : Word, (qs x).length ≤ k)
    (hspec : ∀ x : Word, L x = (qs x).all A) :
    InFewP L := by
  rcases hA with ⟨V, c, d, hbound, hV⟩
  obtain ⟨cQ, dQ, hqBound⟩ := polyQueryList_bounds hqs
  let C := c * (cQ + 1) ^ d + 1
  refine ⟨verTupleProd V qs hqs, C ^ k, dQ * d * k, fun x => ?_, fun x => ?_⟩
  · rw [witnessCount_verTupleProd]
    let B := C * (x.length + 1) ^ (dQ * d)
    have hBpos : 1 ≤ B := by
      have h1 : 1 ≤ (x.length + 1) ^ (dQ * d) := one_le_succ_pow x.length _
      have hC : 1 ≤ C := Nat.succ_pos _
      exact Nat.mul_pos hC h1
    have hall : ∀ n ∈ (qs x).map (witnessCount V), n ≤ B := by
      intro n hn
      rcases List.mem_map.mp hn with ⟨q, hq, rfl⟩
      have hstep := le_trans (hbound q) (poly_comp_le ((hqBound x).2 q hq))
      exact le_trans hstep (Nat.mul_le_mul_right _ (Nat.le_succ _))
    calc ((qs x).map (witnessCount V)).prod
        ≤ B ^ ((qs x).map (witnessCount V)).length := list_prod_le_pow_of_le hall
      _ = B ^ (qs x).length := by rw [List.length_map]
      _ ≤ B ^ k := Nat.pow_le_pow_right hBpos (hk x)
      _ = C ^ k * (x.length + 1) ^ (dQ * d * k) := by
          dsimp [B]; rw [Nat.mul_pow, ← Nat.pow_mul]
  · rw [witnessCount_verTupleProd, hspec x, List.all_eq_true, one_le_list_prod_iff]
    constructor
    · intro hall n hn
      rcases List.mem_map.mp hn with ⟨q, hq, rfl⟩
      exact (hV q).mp (hall q hq)
    · intro hall q hq
      exact (hV q).mpr (hall (witnessCount V q) (List.mem_map.mpr ⟨q, hq, rfl⟩))

/-- Concrete `FewP` verifier with exact constant witness count `2` on every input `x`. -/
def verTwoWitnesses : PolyVerifier where
  eval := fun _ _ => true
  poly := bmPolyTimeFn_const [true]
  wCoeff := 1
  wDeg := 0

/-- `verTwoWitnesses` has exact witness count `2` on every input `x`. -/
@[simp] theorem witnessCount_verTwoWitnesses (x : Word) :
    witnessCount verTwoWitnesses x = 2 := by
  unfold witnessCount verTwoWitnesses PolyVerifier.wLen
  simp

private theorem core_replicateNilQueries :
    PolyQueryList (fun x : Word => List.replicate x.length ([] : Word)) := by
  let step : Bool → Word → Word → Word := fun _ acc _ =>
    let rem := fstWord acc
    let out := sndWord acc
    if rem.isEmpty then acc else pairWord rem.tail (pairWord [] out)
  have hacc := core_fst_of core_snd
  have hrem := core_fst_of hacc
  have hout := core_snd_of hacc
  have hstep : CorePolyTimeFn (fun p =>
      step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of hrem) hacc
      (core_pair (core_tailW_of hrem) (core_pair (core_const []) hout))).of_eq fun p => by
      dsimp only [step]
      cases fstWord (fstWord (sndWord p)) <;> rfl
  have hloop := core_loopBits_bounded core_id (core_pair core_id (core_const [])) hstep
    (fun u acc => ∃ rem out, acc = pairWord rem out ∧ rem.length + out.length = u.length) 3 1
    (fun u => ⟨u, [], rfl, Nat.add_zero _⟩)
    (fun u _ acc ⟨rem, out, haccEq, hlen⟩ => by
      subst haccEq
      refine ⟨by rw [pairWord_length, Nat.pow_one]; omega, ?_⟩
      cases rem with
      | nil => exact ⟨[], out, by simp [step], hlen⟩
      | cons _ rs =>
          refine ⟨rs, pairWord [] out, by simp [step], ?_⟩
          rw [pairWord_length, List.length_nil]
          simp only [List.length_cons] at hlen
          omega)
  have hfold : ∀ (xs rem out u : Word), rem.length = xs.length →
      sndWord (xs.foldl (fun a b => step b a u) (pairWord rem out)) =
        encWordList (List.replicate xs.length []) ++ out := by
    intro xs
    induction xs with
    | nil =>
        intro rem out u hlen
        have hr0 : rem = [] := List.eq_nil_of_length_eq_zero hlen
        subst hr0; simp [encWordList]
    | cons b xs ih =>
        intro rem out u hlen
        cases rem with
        | nil => simp at hlen
        | cons r0 rs =>
            rw [List.foldl_cons]
            have hst : step b (pairWord (r0 :: rs) out) u = pairWord rs (pairWord [] out) := by
              simp [step]
            rw [hst, ih rs (pairWord [] out) u (Nat.succ.inj hlen)]
            have happ : ∀ (n : Nat) (z : Word),
                encWordList (List.replicate n []) ++ pairWord [] z =
                  encWordList (List.replicate (n + 1) []) ++ z := by
              intro n
              induction n with
              | zero => intro z; simp [encWordList, pairWord]
              | succ n ihn =>
                  intro z
                  simp only [List.replicate_succ, encWordList, pairWord, List.length_nil,
                    List.nil_append, List.append_assoc]
                  have := ihn z
                  simpa only [List.replicate_succ, encWordList, pairWord, List.length_nil,
                    List.nil_append, List.append_assoc] using
                    congrArg (fun t => SATCertificate.unary 0 ++ t) this
            simpa only [List.length_cons] using happ xs.length out
  exact (corePolyTimeFn_iff_bmPolyTimeFn _).mp ((core_snd_of hloop).of_eq fun x => by
    simpa only [List.append_nil] using hfold x x [] x rfl)

private theorem exists_pow_two_gt_poly (c d : Nat) :
    ∃ n : Nat, c * (n + 1) ^ d < 2 ^ n := by
  have hlt_pow : ∀ m : Nat, m < 2 ^ m := by
    intro m
    induction m with
    | zero => decide
    | succ m ih => rw [Nat.pow_succ]; omega
  have hsq : ∀ k : Nat, k ≥ 5 → k * k < 2 ^ k := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
        by_cases h5 : k < 5
        · have hk4 : k = 4 := by omega
          subst hk4; decide
        · have hih := ih (by omega)
          have hlin : 2 * k + 1 < k * k := by nlinarith
          rw [Nat.pow_succ]
          nlinarith
  let r := max (max c (d + 1)) 5
  have hr5 : 5 ≤ r := le_max_right _ _
  have hrc : c ≤ r := le_trans (le_max_left c (d + 1)) (le_max_left _ _)
  have hrd : d + 1 ≤ r := le_trans (le_max_right c (d + 1)) (le_max_left _ _)
  have hrr : r * r < 2 ^ r := hsq r hr5
  let n := 2 ^ r - 1
  refine ⟨n, ?_⟩
  have hpowPos : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
  have hn1 : n + 1 = 2 ^ r := by omega
  rw [hn1]
  have hcLt : c < 2 ^ r := lt_of_le_of_lt hrc (hlt_pow r)
  have h1 : c * (2 ^ r) ^ d < 2 ^ r * (2 ^ r) ^ d :=
    Nat.mul_lt_mul_of_pos_right hcLt (Nat.pow_pos hpowPos)
  have h2 : 2 ^ r * (2 ^ r) ^ d = 2 ^ (r * (d + 1)) := by
    rw [← Nat.pow_mul, ← Nat.pow_add]; congr 1; ring
  have h3 : r * (d + 1) ≤ n := by
    have : r * (d + 1) ≤ r * r := Nat.mul_le_mul_left r hrd
    omega
  exact lt_of_lt_of_le (h2 ▸ h1) (Nat.pow_le_pow_right (by decide) h3)

/-- **Polynomial-vs-Constant Conjunction Distinction for `FewP`:**
While constant-`k` conjunctions preserve `InFewP` (`fewP_closed_bounded_k_conj`), naive
polynomial-length `≤_{ctt}^p` witness tupling (`verTupleProd`) on the 2-witness `FewP` verifier
`verTwoWitnesses` produces `2 ^ |x|` accepting witnesses on input `x`, exceeding EVERY polynomial
bound `c * (|x| + 1)^d`. -/
theorem fewP_naive_ctt_product_superpoly :
    (∀ x : Word, witnessCount verTwoWitnesses x = 2) ∧
    (∀ x : Word,
      witnessCount (verTupleProd verTwoWitnesses
        (fun u => List.replicate u.length []) core_replicateNilQueries) x = 2 ^ x.length) ∧
    (∀ c d : Nat, ∃ x : Word,
      c * (x.length + 1) ^ d <
        witnessCount (verTupleProd verTwoWitnesses
          (fun u => List.replicate u.length []) core_replicateNilQueries) x) := by
  have hcnt : ∀ x : Word,
      witnessCount (verTupleProd verTwoWitnesses
        (fun u => List.replicate u.length []) core_replicateNilQueries) x = 2 ^ x.length := by
    intro x
    rw [witnessCount_verTupleProd]
    have hmap : (List.replicate x.length ([] : Word)).map (witnessCount verTwoWitnesses) =
        List.replicate x.length 2 := by
      simp
    rw [hmap, List.prod_replicate]
  refine ⟨witnessCount_verTwoWitnesses, hcnt, fun c d => ?_⟩
  rcases exists_pow_two_gt_poly c d with ⟨n, hn⟩
  refine ⟨List.replicate n false, ?_⟩
  rw [hcnt, List.length_replicate]
  exact hn

/-! ## Section 4: `⊕P` Full Parity-Ring and Adaptive `≤_T^p` Closure (`P^{⊕P} = ⊕P`) -/

/-- `InP` is contained in `InParityP`. -/
theorem inP_subset_inParityP {L : Language} (hL : InP L) : InParityP L := by
  refine ⟨verOfP L hL, fun x => ?_⟩
  rw [witnessCount_verOfP]
  cases L x <;> simp

/-- `InParityP` is unconditionally closed under complementation `Compl` (`1 + #V`). -/
theorem inParityP_closed_compl : ClosedUnderCompl InParityP := by
  rintro A ⟨V, hV⟩
  refine ⟨verSucc V, fun x => ?_⟩
  rw [witnessCount_verSucc, langCompl, Nat.add_comm, Nat.odd_add_one]
  cases hAx : A x with
  | true => simp [(hV x).mp hAx]
  | false =>
      have hne : ¬ Odd (witnessCount V x) := fun hodd => by
        have := (hV x).mpr hodd
        rw [hAx] at this; cases this
      simp [hne]

/-- `InParityP` is unconditionally closed under intersection `∩` (`#V₁ · #V₂`). -/
theorem inParityP_closed_inter : ClosedUnderInter InParityP := by
  rintro A B ⟨V₁, hV₁⟩ ⟨V₂, hV₂⟩
  refine ⟨verProd V₁ V₂, fun x => ?_⟩
  rw [witnessCount_verProd, langInter, Bool.and_eq_true, Nat.odd_mul, hV₁ x, hV₂ x]

/-- `InParityP` is unconditionally closed under symmetric difference `△` (`#V₁ + #V₂`). -/
theorem inParityP_closed_symDiff : ClosedUnderSymDiff InParityP := by
  rintro A B ⟨V₁, hV₁⟩ ⟨V₂, hV₂⟩
  refine ⟨verSum V₁ V₂, fun x => ?_⟩
  rw [witnessCount_verSum, langSymDiff]
  have h1 := hV₁ x; have h2 := hV₂ x
  cases hA : A x <;> cases hB : B x <;> simp only [hA, hB, Bool.xor_false, Bool.xor_true,
    Bool.not_false, Bool.not_true, Bool.false_eq_true, false_iff, true_iff] at h1 h2 ⊢
  · rcases Nat.not_odd_iff_even.mp h1 with ⟨k1, hk1⟩
    rcases Nat.not_odd_iff_even.mp h2 with ⟨k2, hk2⟩
    rintro ⟨j, hj⟩; omega
  · rcases Nat.not_odd_iff_even.mp h1 with ⟨k1, hk1⟩
    rcases h2 with ⟨k2, hk2⟩
    exact ⟨k1 + k2, by omega⟩
  · rcases h1 with ⟨k1, hk1⟩
    rcases Nat.not_odd_iff_even.mp h2 with ⟨k2, hk2⟩
    exact ⟨k1 + k2, by omega⟩
  · rcases h1 with ⟨k1, hk1⟩
    rcases h2 with ⟨k2, hk2⟩
    rintro ⟨j, hj⟩; omega

/-- `InParityP` is unconditionally closed under union `∪` (`a + b + a·b mod 2`). -/
theorem inParityP_closed_union : ClosedUnderUnion InParityP := by
  rintro A B ⟨V₁, hV₁⟩ ⟨V₂, hV₂⟩
  refine ⟨verSum (verSum V₁ V₂) (verProd V₁ V₂), fun x => ?_⟩
  rw [witnessCount_verSum, witnessCount_verSum, witnessCount_verProd, langUnion, Bool.or_eq_true]
  have h1 := hV₁ x; have h2 := hV₂ x
  cases hA : A x <;> cases hB : B x <;> simp only [hA, hB, Bool.false_eq_true, or_self, or_true,
    true_or, false_iff, true_iff] at h1 h2 ⊢
  · rcases Nat.not_odd_iff_even.mp h1 with ⟨k1, hk1⟩
    rcases Nat.not_odd_iff_even.mp h2 with ⟨k2, hk2⟩
    rintro ⟨j, hj⟩
    rw [hk1, hk2] at hj
    have : 2 * (k1 + k2 + 2 * k1 * k2) = 2 * j + 1 := by linarith
    omega
  · rcases Nat.not_odd_iff_even.mp h1 with ⟨k1, hk1⟩
    rcases h2 with ⟨k2, hk2⟩
    refine ⟨k1 + k2 + k1 * (2 * k2 + 1), ?_⟩
    rw [hk1, hk2]; ring
  · rcases h1 with ⟨k1, hk1⟩
    rcases Nat.not_odd_iff_even.mp h2 with ⟨k2, hk2⟩
    refine ⟨k1 + k2 + (2 * k1 + 1) * k2, ?_⟩
    rw [hk1, hk2]; ring
  · rcases h1 with ⟨k1, hk1⟩
    rcases h2 with ⟨k2, hk2⟩
    refine ⟨k1 + k2 + 2 * k1 * k2 + k1 + k2 + 1, ?_⟩
    rw [hk1, hk2]; ring

/-- `InParityP` is unconditionally closed under `≤_m^p`. -/
theorem inParityP_closed_redM : ClosedUnderRedM InParityP := by
  rintro L A ⟨V, hV⟩ ⟨f, hf, hred⟩
  refine ⟨verPrecomp V f hf, fun x => ?_⟩
  rw [witnessCount_verPrecomp, hred x]; exact hV (f x)

/-- `InParityP` is unconditionally closed under marked disjoint join `A ⊕ B`. -/
theorem inParityP_closed_join : ClosedUnderJoin InParityP := by
  rintro A B ⟨V₁, hV₁⟩ ⟨V₂, hV₂⟩
  have hNil : InP (fun x : Word => x.isEmpty) := bmPolyTimeFn_isNil
  have hHead : InP (fun x : Word => x.headD false) :=
    (corePolyTimeFn_iff_bmPolyTimeFn _).mp
      ((core_ite core_headBit (core_const [true]) (core_const [false])).of_eq fun x => by
        cases x with | nil => rfl | cons b _ => cases b <;> rfl)
  let V₁' := verPrecomp V₁ List.tail bmPolyTimeFn_tailW
  let V₂' := verPrecomp V₂ List.tail bmPolyTimeFn_tailW
  refine ⟨verIfP _ hNil (verConst false) (verIfP _ hHead V₂' V₁'), fun x => ?_⟩
  rw [witnessCount_verIfP]
  cases x with
  | nil => simp [langJoin]
  | cons b r =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, witnessCount_verIfP,
        List.headD_cons]
      cases b with
      | false => simpa [langJoin, V₁', witnessCount_verPrecomp] using hV₁ r
      | true => simpa [langJoin, V₂', witnessCount_verPrecomp] using hV₂ r

private theorem odd_list_prod_iff {xs : List Nat} :
    Odd xs.prod ↔ ∀ n ∈ xs, Odd n := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
      simp only [List.prod_cons, List.mem_cons, forall_eq_or_imp, Nat.odd_mul, ih]

/-- `InParityP` is unconditionally closed under `≤_{ctt}^p` (`∏ #V(q_i) mod 2`). -/
theorem inParityP_closed_redCTT : ClosedUnderRedCTT InParityP := by
  rintro L A ⟨V, hV⟩ ⟨qs, hqs, hspec⟩
  refine ⟨verTupleProd V qs hqs, fun x => ?_⟩
  rw [witnessCount_verTupleProd, hspec x, List.all_eq_true, odd_list_prod_iff]
  constructor
  · intro hall n hn
    rcases List.mem_map.mp hn with ⟨q, hq, rfl⟩
    exact (hV q).mp (hall q hq)
  · intro hall q hq
    exact (hV q).mpr (hall (witnessCount V q) (List.mem_map.mpr ⟨q, hq, rfl⟩))

/-- `InParityP` is unconditionally closed under `≤_{dtt}^p` (by De Morgan from `Compl` and
`≤_{ctt}^p`). -/
theorem inParityP_closed_redDTT : ClosedUnderRedDTT InParityP := by
  intro L A hA ⟨qs, hqs, hspec⟩
  have hComplA : InParityP (langCompl A) := inParityP_closed_compl A hA
  have hComplL : InParityP (langCompl L) := by
    refine inParityP_closed_redCTT (langCompl L) (langCompl A) hComplA ⟨qs, hqs, fun x => ?_⟩
    rw [langCompl, hspec x]
    induction qs x with
    | nil => rfl
    | cons q rest ih =>
        simp only [List.any_cons, List.all_cons, Bool.not_or, langCompl, ih]
  have hLL : langCompl (langCompl L) = L := by funext x; simp [langCompl]
  rw [← hLL]
  exact inParityP_closed_compl (langCompl L) hComplL

/-- Real adaptive oracle answer transcript of length `k` produced by running `R` from state `s`
against oracle `A`. -/
def oracleTranscript (R : PolyOracleRed) (A : Language) : Nat → Word → Word
  | 0, _ => []
  | k + 1, s =>
      let b := A (R.nextQuery s)
      b :: oracleTranscript R A k (R.step s b)

private theorem oracleTranscript_length (R : PolyOracleRed) (A : Language) :
    ∀ (k : Nat) (s : Word), (oracleTranscript R A k s).length = k
  | 0, _ => rfl
  | k + 1, s => by simp [oracleTranscript, oracleTranscript_length R A k]

private theorem foldl_step_oracleTranscript (R : PolyOracleRed) (A : Language) :
    ∀ (k : Nat) (s : Word),
      (oracleTranscript R A k s).foldl R.step s = R.runSteps A k s
  | 0, _ => rfl
  | k + 1, s => by
      simp only [oracleTranscript, List.foldl_cons, PolyOracleRed.runSteps]
      exact foldl_step_oracleTranscript R A k (R.step s (A (R.nextQuery s)))

private theorem odd_sum_unique_odd {xs : List Word} {f : Word → Nat} {u : Word}
    (hnd : xs.Nodup) (hmem : u ∈ xs)
    (heven : ∀ a ∈ xs, a ≠ u → ¬ Odd (f a)) :
    Odd ((xs.map f).sum) ↔ Odd (f u) := by
  induction xs with
  | nil => cases hmem
  | cons a rest ih =>
      simp only [List.map_cons, List.sum_cons]
      rcases List.nodup_cons.mp hnd with ⟨haNotMem, hndRest⟩
      rcases List.mem_cons.mp hmem with rfl | hmemRest
      · have hrestEven : ¬ Odd ((rest.map f).sum) := by
          have hall : ∀ y ∈ rest.map f, ¬ Odd y := by
            intro y hy
            rcases List.mem_map.mp hy with ⟨z, hz, rfl⟩
            exact heven z (List.mem_cons_of_mem u hz) (fun heq => haNotMem (heq ▸ hz))
          generalize rest.map f = ys at hall
          induction ys with
          | nil => simp
          | cons y ys ihy =>
              simp only [List.sum_cons]
              rcases Nat.not_odd_iff_even.mp (hall y (List.mem_cons_self ..)) with ⟨k1, hk1⟩
              rcases Nat.not_odd_iff_even.mp (ihy (fun z hz => hall z (List.mem_cons_of_mem y hz))) with
                ⟨k2, hk2⟩
              rintro ⟨j, hj⟩; omega
        rcases Nat.not_odd_iff_even.mp hrestEven with ⟨k, hk⟩
        constructor
        · rintro ⟨j, hj⟩; exact ⟨j - k, by omega⟩
        · rintro ⟨j, hj⟩; exact ⟨j + k, by omega⟩
      · have haEven : ¬ Odd (f a) :=
          heven a (List.mem_cons_self ..) (fun heq => haNotMem (heq ▸ hmemRest))
        rcases Nat.not_odd_iff_even.mp haEven with ⟨k, hk⟩
        rw [← ih hndRest hmemRest (fun z hz => heven z (List.mem_cons_of_mem a hz))]
        constructor
        · rintro ⟨j, hj⟩; exact ⟨j - k, by omega⟩
        · rintro ⟨j, hj⟩; exact ⟨j + k, by omega⟩

/-- **Flagship Parity Closure (`P^{⊕P} = ⊕P`, Papadimitriou–Zachos / Ogiwara–Hemachandra 1991):**
`InParityP` is unconditionally closed under full adaptive polynomial-time Turing reductions
`≤_T^p`. On input `x`, the verifier guesses a complete `M`-bit oracle transcript `a` together
with `M` witness blocks verifying `#V(q_i(a))` (if `a_i = true`) or `1 + #V(q_i(a))` (if
`a_i = false`). Every off-transcript branch `a ≠ a*` has an even factor at its first divergence
index and cancels modulo 2, leaving solely the true oracle transcript `a*`. -/
theorem inParityP_closed_redT : ClosedUnderRedT InParityP := by
  rintro L A ⟨V, hV⟩ ⟨R, hR⟩
  have hinitCore : CorePolyTimeFn R.init := (corePolyTimeFn_iff_bmPolyTimeFn _).mpr R.init_poly
  have hnextCore : CorePolyTimeFn R.nextQuery := (corePolyTimeFn_iff_bmPolyTimeFn _).mpr R.nextQuery_poly
  have hstepCore : CorePolyTimeFn (fun p => R.step (fstWord p) ((sndWord p).headD false)) :=
    (corePolyTimeFn_iff_bmPolyTimeFn _).mpr R.step_poly
  have haccCore : CorePolyTimeFn (fun s => [R.accept s]) := (corePolyTimeFn_iff_bmPolyTimeFn _).mpr R.accept_poly
  have hVCore : CorePolyTimeFn (fun p => [V.eval (fstWord p) (sndWord p)]) :=
    (corePolyTimeFn_iff_bmPolyTimeFn _).mpr V.poly
  obtain ⟨cN, dN, hnextLen⟩ := corePolyTimeFn_len_le hnextCore
  -- Uniform polynomial bound on every query length `|R.nextQuery s|` along any transcript `a`:
  let cQmax := cN * (R.sCoeff + 1) ^ dN
  let dQmax := R.sDeg * dN
  -- Uniform polynomial bound on `V.wLen (R.nextQuery s)`:
  let cL := V.wCoeff * (cQmax + 1) ^ V.wDeg
  let dL := dQmax * V.wDeg
  -- Block width is `L + 1` (1 tag bit for `1 + #V` vs `#V`, plus `L` padded witness bits):
  let chkBlock : Word → Bool → Word → Bool := fun q bit blk =>
    match blk with
    | [] => false
    | tag :: rest =>
        if bit then
          !tag && (rest.drop (V.wLen q)).all (!·) && V.eval q (rest.take (V.wLen q))
        else
          if tag then rest.all (!·)
          else (rest.drop (V.wLen q)).all (!·) && V.eval q (rest.take (V.wLen q))
  -- Exact count of `chkBlock q bit` on length `L + 1` whenever `V.wLen q ≤ L`:
  have hchkCount : ∀ (L : Nat) (q : Word) (bit : Bool), V.wLen q ≤ L →
      countWords (L + 1) (chkBlock q bit) =
        if bit then witnessCount V q else 1 + witnessCount V q := by
    intro L q bit hle
    rw [countWords_succ]
    cases bit with
    | true =>
        have h0 : countWords L (fun r => chkBlock q true (false :: r)) = witnessCount V q := by
          unfold witnessCount
          simpa [chkBlock] using countWords_pad hle (V.eval q)
        have h1 : countWords L (fun r => chkBlock q true (true :: r)) = 0 := by
          simp [chkBlock]
        rw [h0, h1, Nat.add_zero]; rfl
    | false =>
        have h0 : countWords L (fun r => chkBlock q false (false :: r)) = witnessCount V q := by
          unfold witnessCount
          simpa [chkBlock] using countWords_pad hle (V.eval q)
        have h1 : countWords L (fun r => chkBlock q false (true :: r)) = 1 := by
          simpa [chkBlock] using countWords_allFalse L
        rw [h0, h1, Nat.add_comm]; rfl
  -- Build the adaptive checking predicate over `(x, a, blks)`:
  let checkRun : Nat → Nat → Word → Word → Word → Bool := fun M L x a blks =>
    let sFin := a.foldl R.step (R.init x)
    R.accept sFin &&
    checkBlocks (L + 1) M (fun i blk =>
      let si := (a.take i).foldl R.step (R.init x)
      chkBlock (R.nextQuery si) (a.getD i false) blk) blks
  -- Build the adaptive loop verifier directly from `core_loopBits_bounded`:
  let tstep : Bool → Word → Word → Word := fun _ acc u =>
    let x := fstWord u
    let L := cL * (x.length + 1) ^ dL
    let st := fstWord acc
    let r1 := sndWord acc
    let remA := fstWord r1
    let r2 := sndWord r1
    let remW := fstWord r2
    let ok := (sndWord r2).headD false
    let ai := remA.headD false
    let blk := remW.take (L + 1)
    let remW' := remW.drop (L + 1)
    let q := R.nextQuery st
    let stepOk := chkBlock q ai blk
    pairWord (R.step st ai) (pairWord remA.tail (pairWord remW' [ok && stepOk]))
  let runLoop : Word → Word → Word := fun x w =>
    let M := R.qCoeff * (x.length + 1) ^ R.qDeg
    (List.replicate M true).foldl (fun a b => tstep b a (pairWord x w))
      (pairWord (R.init x) (pairWord (w.take M) (pairWord (w.drop M) [true])))
  have hloopCore : CorePolyTimeFn (fun p => runLoop (fstWord p) (sndWord p)) := by
    have hacc := core_fst_of core_snd
    have hu := core_snd_of core_snd
    have hx := core_fst_of hu
    have hL1 : CorePolyTimeFn (fun p =>
        List.replicate (cL * ((fstWord (sndWord (sndWord p))).length + 1) ^ dL + 1) true) :=
      core_consBit_of (core_comp (core_polyBudget cL dL) hx) true
    have hstW := core_fst_of hacc
    have hr1 := core_snd_of hacc
    have hremA := core_fst_of hr1
    have hr2 := core_snd_of hr1
    have hremW := core_fst_of hr2
    have hokW := core_snd_of hr2
    have hai : CorePolyTimeFn (fun p => [(fstWord (sndWord (fstWord (sndWord p)))).headD false]) :=
      (core_ite (core_comp core_headBit hremA) (core_const [true]) (core_const [false])).of_eq fun p => by
        cases fstWord (sndWord (fstWord (sndWord p))) with | nil => rfl | cons b _ => cases b <;> rfl
    have hblk : CorePolyTimeFn (fun p =>
        (fstWord (sndWord (sndWord (fstWord (sndWord p))))).take
          (cL * ((fstWord (sndWord (sndWord p))).length + 1) ^ dL + 1)) :=
      (core_comp core_takeUnary (core_pair hremW hL1)).of_eq fun p => by
        simp [List.length_replicate]
    have hremW' : CorePolyTimeFn (fun p =>
        (fstWord (sndWord (sndWord (fstWord (sndWord p))))).drop
          (cL * ((fstWord (sndWord (sndWord p))).length + 1) ^ dL + 1)) :=
      (core_comp core_dropUnary (core_pair hremW hL1)).of_eq fun p => by
        simp [List.length_replicate]
    have hq := core_comp hnextCore hstW
    have hqBud : CorePolyTimeFn (fun p =>
        List.replicate (V.wLen (R.nextQuery (fstWord (fstWord (sndWord p))))) true) :=
      core_comp (core_polyBudget V.wCoeff V.wDeg) hq
    have hblkTail := core_tailW_of hblk
    have hblkTailTake : CorePolyTimeFn (fun p =>
        ((fstWord (sndWord (sndWord (fstWord (sndWord p))))).take
          (cL * ((fstWord (sndWord (sndWord p))).length + 1) ^ dL + 1)).tail.take
          (V.wLen (R.nextQuery (fstWord (fstWord (sndWord p)))))) :=
      (core_comp core_takeUnary (core_pair hblkTail hqBud)).of_eq fun p => by
        simp [List.length_replicate]
    have hVchk : CorePolyTimeFn (fun p =>
        let blk := (fstWord (sndWord (sndWord (fstWord (sndWord p))))).take
          (cL * ((fstWord (sndWord (sndWord p))).length + 1) ^ dL + 1)
        let q := R.nextQuery (fstWord (fstWord (sndWord p)))
        [(blk.tail.drop (V.wLen q)).all (!·) && V.eval q (blk.tail.take (V.wLen q))]) :=
      core_andBool
        ((core_comp core_allFalse (core_comp core_dropUnary (core_pair hblkTail hqBud))).of_eq fun p => by
          simp [List.length_replicate])
        ((core_comp hVCore (core_pair hq hblkTailTake)).of_eq fun p => by simp)
    have hchkStep : CorePolyTimeFn (fun p =>
        let blk := (fstWord (sndWord (sndWord (fstWord (sndWord p))))).take
          (cL * ((fstWord (sndWord (sndWord p))).length + 1) ^ dL + 1)
        let q := R.nextQuery (fstWord (fstWord (sndWord p)))
        let ai := (fstWord (sndWord (fstWord (sndWord p)))).headD false
        [chkBlock q ai blk]) :=
      (core_ite (core_isNil_of hblk) (core_const [false])
        (core_ite hai
          (core_ite (core_comp core_headBit hblk) (core_const [false]) hVchk)
          (core_ite (core_comp core_headBit hblk) (core_comp core_allFalse hblkTail) hVchk))).of_eq
        fun p => by
          dsimp only [chkBlock]
          cases (fstWord (sndWord (sndWord (fstWord (sndWord p))))).take
            (cL * ((fstWord (sndWord (sndWord p))).length + 1) ^ dL + 1) with
          | nil => rfl
          | cons tag rest =>
              cases (fstWord (sndWord (fstWord (sndWord p)))).headD false <;> cases tag <;> rfl
    have hokB : CorePolyTimeFn (fun p =>
        [(sndWord (sndWord (sndWord (fstWord (sndWord p))))).headD false]) :=
      (core_ite (core_comp core_headBit hokW) (core_const [true]) (core_const [false])).of_eq fun p => by
        cases sndWord (sndWord (sndWord (fstWord (sndWord p)))) with | nil => rfl | cons b _ => cases b <;> rfl
    have hnextSt : CorePolyTimeFn (fun p =>
        R.step (fstWord (fstWord (sndWord p))) ((fstWord (sndWord (fstWord (sndWord p)))).headD false)) :=
      (core_comp hstepCore (core_pair hstW hai)).of_eq fun p => by simp
    have htstep : CorePolyTimeFn (fun p =>
        tstep ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
      (core_pair hnextSt (core_pair (core_tailW_of hremA)
        (core_pair hremW' (core_andBool hokB hchkStep)))).of_eq fun p => rfl
    have hM := core_comp (core_polyBudget R.qCoeff R.qDeg) core_fst
    have haFn : CorePolyTimeFn (fun p => (sndWord p).take (R.qCoeff * ((fstWord p).length + 1) ^ R.qDeg)) :=
      (core_comp core_takeUnary (core_pair core_snd hM)).of_eq fun p => by simp [List.length_replicate]
    have hblksFn : CorePolyTimeFn (fun p => (sndWord p).drop (R.qCoeff * ((fstWord p).length + 1) ^ R.qDeg)) :=
      (core_comp core_dropUnary (core_pair core_snd hM)).of_eq fun p => by simp [List.length_replicate]
    have hloop := core_loopBits_bounded hM
      (core_pair (core_comp hinitCore core_fst) (core_pair haFn (core_pair hblksFn (core_const [true]))))
      htstep
      (fun u acc => ∃ (pref remA remW : Word) (ok : Bool),
        acc = pairWord (pref.foldl R.step (R.init (fstWord u))) (pairWord remA (pairWord remW [ok])) ∧
        remA.length ≤ u.length ∧ remW.length ≤ u.length)
      (2 * R.sCoeff + 10) (max R.sDeg 1)
      (fun u => ⟨[], (sndWord u).take (R.qCoeff * ((fstWord u).length + 1) ^ R.qDeg),
        (sndWord u).drop (R.qCoeff * ((fstWord u).length + 1) ^ R.qDeg), true, rfl,
        (by rw [List.length_take]; exact le_trans (Nat.min_le_right _ _) (sndWord_length_le u)),
        le_trans (List.length_drop .. ▸ Nat.sub_le _ _) (sndWord_length_le u)⟩)
      (fun u _ acc ⟨pref, remA, remW, ok, haccEq, haLe, hwLe⟩ => by
        subst haccEq
        have h1 : 1 ≤ (u.length + 1) ^ max R.sDeg 1 := one_le_succ_pow u.length _
        have hS : (u.length + 1) ^ R.sDeg ≤ (u.length + 1) ^ max R.sDeg 1 :=
          Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)
        have huP : u.length + 1 ≤ (u.length + 1) ^ max R.sDeg 1 := Nat.le_self_pow (by omega) _
        have hstLe : (pref.foldl R.step (R.init (fstWord u))).length ≤
            R.sCoeff * (u.length + 1) ^ max R.sDeg 1 :=
          le_trans (R.state_bound (fstWord u) pref)
            (le_trans (Nat.mul_le_mul_left R.sCoeff
              (Nat.pow_le_pow_left (Nat.succ_le_succ (fstWord_length_le u)) R.sDeg))
              (Nat.mul_le_mul_left R.sCoeff hS))
        refine ⟨?_, ?_⟩
        · rw [pairWord_length, pairWord_length, pairWord_length, List.length_singleton,
            Nat.add_mul, Nat.mul_assoc]
          omega
        · refine ⟨pref ++ [remA.headD false], remA.tail,
            remW.drop (cL * ((fstWord u).length + 1) ^ dL + 1),
            ok && chkBlock (R.nextQuery (pref.foldl R.step (R.init (fstWord u))))
              (remA.headD false) (remW.take (cL * ((fstWord u).length + 1) ^ dL + 1)),
            by simp only [tstep, fstWord_pairWord, sndWord_pairWord, List.headD_cons,
              List.foldl_append, List.foldl_cons, List.foldl_nil],
            le_trans (by cases remA <;> simp) haLe,
            le_trans (List.length_drop .. ▸ Nat.sub_le _ _) hwLe⟩)
    -- `tstep` depends on `u` only through `fstWord u`, so `pairWord (fstWord p) (sndWord p)` agrees!
    have hstepIndep : ∀ (b : Bool) (acc u₁ u₂ : Word),
        fstWord u₁ = fstWord u₂ → tstep b acc u₁ = tstep b acc u₂ := by
      intro b acc u₁ u₂ heq
      simp only [tstep, heq]
    have hfoldIndep : ∀ (xs : Word) (acc u₁ u₂ : Word),
        fstWord u₁ = fstWord u₂ →
        xs.foldl (fun a b => tstep b a u₁) acc = xs.foldl (fun a b => tstep b a u₂) acc := by
      intro xs
      induction xs with
      | nil => intro _ _ _ _; rfl
      | cons b xs ih =>
          intro acc u₁ u₂ heq
          rw [List.foldl_cons, List.foldl_cons, hstepIndep b acc u₁ u₂ heq]
          exact ih _ u₁ u₂ heq
    exact hloop.of_eq fun p =>
      hfoldIndep _ _ p (pairWord (fstWord p) (sndWord p)) (by simp)
  have hfold : ∀ (m : Nat) (st remA remW : Word) (ok : Bool) (u : Word),
      remA.length = m →
      let L := cL * ((fstWord u).length + 1) ^ dL
      let res := (List.replicate m true).foldl (fun a b => tstep b a u)
        (pairWord st (pairWord remA (pairWord remW [ok])))
      fstWord res = remA.foldl R.step st ∧
      sndWord (sndWord (sndWord res)) =
        [ok && checkBlocks (L + 1) m (fun i blk =>
          chkBlock (R.nextQuery ((remA.take i).foldl R.step st)) (remA.getD i false) blk) remW] := by
    intro m
    induction m with
    | zero =>
        intro st remA remW ok u hlen
        have ha0 : remA = [] := List.eq_nil_of_length_eq_zero hlen
        subst ha0; simp [checkBlocks]
    | succ m ih =>
        intro st remA remW ok u hlen
        cases remA with
        | nil => simp at hlen
        | cons a0 aRest =>
            rw [List.replicate_succ, List.foldl_cons]
            have hst : tstep true (pairWord st (pairWord (a0 :: aRest) (pairWord remW [ok]))) u =
                pairWord (R.step st a0)
                  (pairWord aRest
                    (pairWord (remW.drop (cL * ((fstWord u).length + 1) ^ dL + 1))
                      [ok && chkBlock (R.nextQuery st) a0
                        (remW.take (cL * ((fstWord u).length + 1) ^ dL + 1))])) := by
              simp only [tstep, fstWord_pairWord, sndWord_pairWord, List.headD_cons, List.tail_cons]
            rw [hst]
            rcases ih (R.step st a0) aRest _ _ u (Nat.succ.inj hlen) with ⟨h1, h2⟩
            refine ⟨by simpa [List.foldl_cons] using h1, ?_⟩
            rw [h2]
            simp only [checkBlocks, List.take_zero, List.foldl_nil, List.getD_cons_zero,
              List.take_succ_cons, List.foldl_cons, List.getD_cons_succ, Bool.and_assoc]
  let W : PolyVerifier :=
    { eval := fun x w =>
        let res := runLoop x w
        let M := R.qCoeff * (x.length + 1) ^ R.qDeg
        let L := cL * (x.length + 1) ^ dL
        R.accept (fstWord res) && (sndWord (sndWord (sndWord res))).headD false &&
          ((w.drop (M + M * (L + 1)))).all (!·)
      poly := by
        have hokRes : CorePolyTimeFn (fun p =>
            [(sndWord (sndWord (sndWord (runLoop (fstWord p) (sndWord p))))).headD false]) :=
          (core_ite (core_comp core_headBit (core_snd_of (core_snd_of (core_snd_of hloopCore))))
            (core_const [true]) (core_const [false])).of_eq fun p => by
            cases sndWord (sndWord (sndWord (runLoop (fstWord p) (sndWord p)))) with
            | nil => rfl
            | cons b _ => cases b <;> rfl
        have hM := core_comp (core_polyBudget R.qCoeff R.qDeg) core_fst
        have hL1 := core_consBit_of (core_comp (core_polyBudget cL dL) core_fst) true
        have hTot : CorePolyTimeFn (fun p =>
            List.replicate (R.qCoeff * ((fstWord p).length + 1) ^ R.qDeg +
              R.qCoeff * ((fstWord p).length + 1) ^ R.qDeg *
                (cL * ((fstWord p).length + 1) ^ dL + 1)) true) :=
          (core_append hM (core_unaryLenMul hM hL1)).of_eq fun p => by
            rw [List.replicate_add]; simp [List.length_replicate]
        have hpad : CorePolyTimeFn (fun p =>
            [((sndWord p).drop (R.qCoeff * ((fstWord p).length + 1) ^ R.qDeg +
              R.qCoeff * ((fstWord p).length + 1) ^ R.qDeg *
                (cL * ((fstWord p).length + 1) ^ dL + 1))).all (!·)]) :=
          (core_comp core_allFalse (core_comp core_dropUnary (core_pair core_snd hTot))).of_eq fun p => by
            simp [List.length_replicate]
        refine (corePolyTimeFn_iff_bmPolyTimeFn _).mp ?_
        exact core_andBool (core_andBool (core_comp haccCore (core_fst_of hloopCore)) hokRes) hpad
      wCoeff := R.qCoeff * (cL + 2)
      wDeg := R.qDeg + dL }
  refine ⟨W, fun x => ?_⟩
  set M := R.qCoeff * (x.length + 1) ^ R.qDeg
  set L := cL * (x.length + 1) ^ dL
  have h1dL : 1 ≤ (x.length + 1) ^ dL := one_le_succ_pow x.length dL
  have hWle : M + M * (L + 1) ≤ W.wLen x := by
    dsimp only [W, PolyVerifier.wLen, M, L]
    rw [Nat.pow_add]
    have hmul : R.qCoeff * (cL + 2) * ((x.length + 1) ^ R.qDeg * (x.length + 1) ^ dL) =
        R.qCoeff * (x.length + 1) ^ R.qDeg * (cL * (x.length + 1) ^ dL) +
        2 * (R.qCoeff * (x.length + 1) ^ R.qDeg * (x.length + 1) ^ dL) := by ring
    have h2 : R.qCoeff * (x.length + 1) ^ R.qDeg ≤
        R.qCoeff * (x.length + 1) ^ R.qDeg * (x.length + 1) ^ dL :=
      Nat.le_mul_of_pos_right _ h1dL
    have hexp : R.qCoeff * (x.length + 1) ^ R.qDeg +
        R.qCoeff * (x.length + 1) ^ R.qDeg * (cL * (x.length + 1) ^ dL + 1) =
        R.qCoeff * (x.length + 1) ^ R.qDeg * (cL * (x.length + 1) ^ dL) +
        2 * (R.qCoeff * (x.length + 1) ^ R.qDeg) := by ring
    omega
  -- Strip the outer zero padding of length `W.wLen x - (M + M * (L + 1))` cleanly:
  have hcntStrip : witnessCount W x =
      countWords (M + M * (L + 1)) (fun w =>
        checkRun M L x (w.take M) (w.drop M)) := by
    have hpadEq : witnessCount W x =
        countWords (W.wLen x) (fun w =>
          (w.drop (M + M * (L + 1))).all (!·) &&
            (let w0 := w.take (M + M * (L + 1))
             checkRun M L x (w0.take M) (w0.drop M))) := by
      unfold witnessCount
      apply countWords_congr
      intro w hwLen
      dsimp only [W]
      have htakeM : w.take M = (w.take (M + M * (L + 1))).take M := by
        rw [List.take_take, Nat.min_eq_left (Nat.le_add_right _ _)]
      have htakeMLen : (w.take M).length = M := by
        rw [List.length_take]; omega
      have hres := hfold M (R.init x) (w.take M) (w.drop M) true (pairWord x w) htakeMLen
      dsimp only [runLoop]
      simp only [fstWord_pairWord] at hres
      rw [hres.1, hres.2, List.headD_cons, Bool.true_and]
      -- Note: `checkBlocks (L + 1) M pred (w.drop M)` depends only on the first `M * (L + 1)` bits!
      have hchkTake : ∀ (k : Nat) (pred : Nat → Word → Bool) (u : Word),
          checkBlocks (L + 1) k pred u =
            checkBlocks (L + 1) k pred (u.take (k * (L + 1))) := by
        intro k
        induction k with
        | zero => intro pred u; rfl
        | succ k ih =>
            intro pred u
            simp only [checkBlocks]
            have h1 : L + 1 ≤ (k + 1) * (L + 1) := by
              rw [Nat.add_mul, Nat.one_mul]; omega
            rw [List.take_take, Nat.min_eq_left h1]
            congr 1
            rw [ih (fun i => pred (i + 1)) (u.drop (L + 1)), List.drop_take]
            have hsub : (k + 1) * (L + 1) - (L + 1) = k * (L + 1) := by
              rw [Nat.add_mul, Nat.one_mul]; omega
            rw [hsub]
      have hdropTake : (w.take (M + M * (L + 1))).drop M = (w.drop M).take (M * (L + 1)) := by
        rw [List.drop_take]; congr 1; omega
      dsimp only [checkRun]
      rw [← htakeM, hdropTake, ← hchkTake M _ (w.drop M)]
      cases R.accept ((w.take M).foldl R.step (R.init x)) <;>
        cases checkBlocks (L + 1) M _ (w.drop M) <;>
        cases (w.drop (M + M * (L + 1))).all (!·) <;> rfl
    rw [hpadEq, countWords_pad hWle (fun w0 => checkRun M L x (w0.take M) (w0.drop M))]
  -- Evaluate the split sum over all `a ∈ bitstrings M`:
  rw [hcntStrip, countWords_split_sum M (M * (L + 1)) (checkRun M L x)]
  -- For each `a ∈ bitstrings M`, compute `countWords (M * (L + 1)) (checkRun M L x a)`:
  let prodCount : Word → Nat := fun a =>
    if R.accept (a.foldl R.step (R.init x)) then
      ((List.range M).map (fun i =>
        let q := R.nextQuery ((a.take i).foldl R.step (R.init x))
        if a.getD i false then witnessCount V q else 1 + witnessCount V q)).prod
    else 0
  have hmapEq : (bitstrings M).map (fun a => countWords (M * (L + 1)) (checkRun M L x a)) =
      (bitstrings M).map prodCount := by
    apply List.map_congr_left
    intro a _
    dsimp only [checkRun, prodCount]
    cases hAcc : R.accept (a.foldl R.step (R.init x)) with
    | false => simp
    | true =>
        simp only [Bool.true_and, ↓reduceIte]
        rw [countWords_checkBlocks (L + 1) M]
        congr 1
        apply List.map_congr_left
        intro i _
        have hstLen : ((a.take i).foldl R.step (R.init x)).length ≤ R.sCoeff * (x.length + 1) ^ R.sDeg :=
          R.state_bound x (a.take i)
        have hqLen : (R.nextQuery ((a.take i).foldl R.step (R.init x))).length ≤
            cQmax * (x.length + 1) ^ dQmax :=
          le_trans (hnextLen _) (poly_comp_le hstLen)
        have hVLe : V.wLen (R.nextQuery ((a.take i).foldl R.step (R.init x))) ≤ L :=
          poly_comp_le hqLen
        exact hchkCount L _ _ hVLe
  rw [hmapEq]
  -- Apply `odd_sum_unique_odd` with `aStar := oracleTranscript R A M (R.init x)`!
  let aStar := oracleTranscript R A M (R.init x)
  have haStarMem : aStar ∈ bitstrings M :=
    (mem_bitstrings_iff M aStar).mpr (oracleTranscript_length R A M (R.init x))
  -- Key lemma: for every `a` of length `M` with `a ≠ aStar`, at the first differing index `i`,
  -- `a.take i = aStar.take i`, so the queried state matches, and `a.getD i false ≠ A (q_i)`!
  have hfirstDiff : ∀ (k : Nat) (s a : Word), a.length = k → a ≠ oracleTranscript R A k s →
      ∃ i < k, a.getD i false ≠ A (R.nextQuery ((a.take i).foldl R.step s)) := by
    intro k
    induction k with
    | zero =>
        intro s a haLen hne
        have ha0 : a = [] := List.eq_nil_of_length_eq_zero haLen
        exact absurd ha0 hne
    | succ k ih =>
        intro s a haLen hne
        cases a with
        | nil => simp at haLen
        | cons b rest =>
            by_cases hb : b = A (R.nextQuery s)
            · subst hb
              have hneRest : rest ≠ oracleTranscript R A k (R.step s (A (R.nextQuery s))) := by
                intro heq; exact hne (by simp [oracleTranscript, heq])
              rcases ih (R.step s (A (R.nextQuery s))) rest (Nat.succ.inj haLen) hneRest with
                ⟨j, hj, hdiff⟩
              exact ⟨j + 1, Nat.succ_lt_succ hj, by simpa [List.take_succ_cons, List.foldl_cons] using hdiff⟩
            · exact ⟨0, Nat.zero_lt_succ k, by simpa using hb⟩
  have hevenOff : ∀ a ∈ bitstrings M, a ≠ aStar → ¬ Odd (prodCount a) := by
    intro a haMem hne
    dsimp only [prodCount]
    cases R.accept (a.foldl R.step (R.init x)) with
    | false => simp
    | true =>
        simp only [↓reduceIte]
        rcases hfirstDiff M (R.init x) a ((mem_bitstrings_iff M a).mp haMem) hne with ⟨i, hi, hdiff⟩
        rw [odd_list_prod_iff]
        intro hall
        have hiMem : i ∈ List.range M := List.mem_range.mpr hi
        have hoddI := hall _ (List.mem_map.mpr ⟨i, hiMem, rfl⟩)
        let q := R.nextQuery ((a.take i).foldl R.step (R.init x))
        cases hbi : a.getD i false with
        | true =>
            rw [hbi] at hoddI hdiff
            simp only [↓reduceIte] at hoddI
            exact hdiff ((hV q).mpr hoddI).symm
        | false =>
            rw [hbi] at hoddI hdiff
            simp only [Bool.false_eq_true, ↓reduceIte] at hoddI
            have hnotOdd : ¬ Odd (witnessCount V q) := by
              rw [Nat.add_comm] at hoddI
              exact Nat.odd_add_one.mp hoddI
            have hAq : A q = true := by
              cases hq0 : A q with
              | true => rfl
              | false => exact absurd hq0.symm hdiff
            exact hnotOdd ((hV q).mp hAq)
  rw [odd_sum_unique_odd (bitstrings_nodup M) haStarMem hevenOff]
  -- Evaluate `prodCount aStar`: every factor along `aStar` is odd!
  have haStarFactorOdd : ∀ (k : Nat) (s : Word) (i : Nat), i < k →
      let tr := oracleTranscript R A k s
      let q := R.nextQuery ((tr.take i).foldl R.step s)
      Odd (if tr.getD i false then witnessCount V q else 1 + witnessCount V q) := by
    intro k
    induction k with
    | zero => intro s i hi; omega
    | succ k ih =>
        intro s i hi
        cases i with
        | zero =>
            simp only [oracleTranscript, List.take_zero, List.foldl_nil, List.getD_cons_zero]
            cases hAq : A (R.nextQuery s) with
            | true =>
                simp only [↓reduceIte]
                exact (hV _).mp hAq
            | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                rw [Nat.add_comm]
                apply Nat.odd_add_one.mpr
                intro hodd
                have := (hV _).mpr hodd
                rw [hAq] at this; cases this
        | succ j =>
            simp only [oracleTranscript, List.take_succ_cons, List.foldl_cons, List.getD_cons_succ]
            exact ih (R.step s (A (R.nextQuery s))) j (Nat.lt_of_succ_lt_succ hi)
  have hprodOdd : Odd (((List.range M).map (fun i =>
      let q := R.nextQuery ((aStar.take i).foldl R.step (R.init x))
      if aStar.getD i false then witnessCount V q else 1 + witnessCount V q)).prod) := by
    rw [odd_list_prod_iff]
    intro n hn
    rcases List.mem_map.mp hn with ⟨i, hi, rfl⟩
    exact haStarFactorOdd M (R.init x) i (List.mem_range.mp hi)
  rw [hR x]
  unfold PolyOracleRed.run
  dsimp only [prodCount]
  rw [foldl_step_oracleTranscript R A M (R.init x)]
  cases hAcc : R.accept (R.runSteps A M (R.init x)) with
  | true =>
      simp only [↓reduceIte, true_iff]
      exact hprodOdd
  | false => simp

/-- `InParityP` is unconditionally closed under full non-adaptive truth-table reductions
`≤_{tt}^p` (corollary of `inParityP_closed_redT`). -/
theorem inParityP_closed_redTT : ClosedUnderRedTT InParityP :=
  closed_redT_imp_redTT inParityP_closed_redT

/-- `InParityP` is unconditionally closed under `≤_{1-tt}^p`. -/
theorem inParityP_closed_red1TT : ClosedUnderRed1TT InParityP :=
  closed_redTT_imp_red1TT inParityP_closed_redTT

/-- `InParityP` is unconditionally closed under `≤_{pos}^p`. -/
theorem inParityP_closed_redPosTT : ClosedUnderRedPosTT InParityP :=
  closed_redTT_imp_redPosTT inParityP_closed_redTT

/-- `InParityP` is unconditionally closed under majority reductions `≤_{maj}^p`. -/
theorem inParityP_closed_maj : ClosedUnderMaj InParityP :=
  closed_redTT_imp_maj inParityP_closed_redTT

/-- `InParityP` is unconditionally closed under parity reductions `≤_{⊕}^p`. -/
theorem inParityP_closed_xor : ClosedUnderXor InParityP :=
  closed_redTT_imp_xor inParityP_closed_redTT

/-! ## Section 5: `C=P` Exact-Equality Closures (Sum-of-Squares `≤_{ctt}^p` and Union `∪`) -/

/-- Pure non-negative sum-of-squares inequality in `ℕ`: for any `a ≤ N` and `b : Nat`,
`2 * b * N ≤ a * a + 2 * b * (N - a) + b * b`. -/
theorem sq_diff_nonneg_nat {a b N : Nat} (ha : a ≤ N) :
    2 * b * N ≤ a * a + 2 * b * (N - a) + b * b := by
  have h1 : 2 * b * N = 2 * b * (N - a) + 2 * b * a := by
    have : N = (N - a) + a := by omega
    conv_lhs => rw [this]
    ring
  rw [h1]
  have hsq : 2 * b * a ≤ a * a + b * b := by
    rcases le_total a b with hab | hba
    · have : (b - a) * (b - a) + 2 * b * a = a * a + b * b := by
        zify [hab]; ring
      omega
    · have : (a - b) * (a - b) + 2 * b * a = a * a + b * b := by
        zify [hba]; ring
      omega
  omega

/-- Pure non-negative single-term sum-of-squares equality characterization: for `a ≤ N`,
`a * a + 2 * b * (N - a) + b * b = 2 * b * N ↔ a = b`. -/
theorem sq_diff_eq_iff_nat {a b N : Nat} (ha : a ≤ N) :
    a * a + 2 * b * (N - a) + b * b = 2 * b * N ↔ a = b := by
  have h1 : 2 * b * N = 2 * b * (N - a) + 2 * b * a := by
    have : N = (N - a) + a := by omega
    conv_lhs => rw [this]
    ring
  rw [h1]
  constructor
  · intro heq
    have h2 : a * a + b * b = 2 * b * a := by omega
    have hz : ((a : Int) - (b : Int)) * ((a : Int) - (b : Int)) = 0 := by
      have : (a : Int) * a + (b : Int) * b = 2 * b * a := by exact_mod_cast h2
      linarith
    rcases mul_eq_zero.mp hz with h0 | h0 <;> omega
  · rintro rfl; ring

/-- Pure non-negative multi-query sum-of-squares identity in `ℕ`: summing
`a_i^2 + 2·b_i·(N_i - a_i) + b_i^2` over a list of queries equals `∑ 2·b_i·N_i` if and only if
`a_i = b_i` for EVERY query simultaneously. -/
theorem sum_sq_diff_eq_iff_nat {α : Type} (xs : List α) (a b N : α → Nat)
    (hbound : ∀ x ∈ xs, a x ≤ N x) :
    (xs.map (fun x => a x * a x + 2 * b x * (N x - a x) + b x * b x)).sum =
      (xs.map (fun x => 2 * b x * N x)).sum ↔
    ∀ x ∈ xs, a x = b x := by
  induction xs with
  | nil => simp
  | cons u rest ih =>
      simp only [List.map_cons, List.sum_cons, List.mem_cons, forall_eq_or_imp]
      have huLe : a u ≤ N u := hbound u (List.mem_cons_self ..)
      have hrestLe : ∀ x ∈ rest, a x ≤ N x := fun x hx => hbound x (List.mem_cons_of_mem u hx)
      have h1 : 2 * b u * N u ≤ a u * a u + 2 * b u * (N u - a u) + b u * b u :=
        sq_diff_nonneg_nat huLe
      have h2 : (rest.map (fun x => 2 * b x * N x)).sum ≤
          (rest.map (fun x => a x * a x + 2 * b x * (N x - a x) + b x * b x)).sum := by
        clear ih hbound
        induction rest with
        | nil => simp
        | cons v vs ihr =>
            simp only [List.map_cons, List.sum_cons]
            have hv : 2 * b v * N v ≤ a v * a v + 2 * b v * (N v - a v) + b v * b v :=
              sq_diff_nonneg_nat (hrestLe v (List.mem_cons_self ..))
            have hvs := ihr (fun x hx => hrestLe x (List.mem_cons_of_mem v hx))
            omega
      constructor
      · intro heq
        have heqU : a u * a u + 2 * b u * (N u - a u) + b u * b u = 2 * b u * N u := by omega
        have heqRest :
            (rest.map (fun x => a x * a x + 2 * b x * (N x - a x) + b x * b x)).sum =
              (rest.map (fun x => 2 * b x * N x)).sum := by omega
        exact ⟨(sq_diff_eq_iff_nat huLe).mp heqU, (ih hrestLe).mp heqRest⟩
      · rintro ⟨huEq, hrestEq⟩
        rw [(sq_diff_eq_iff_nat huLe).mpr huEq, (ih hrestLe).mpr hrestEq]

/-- Pure non-negative product-of-differences equality characterization for `C=P` union: for
`a ≤ N₁` and `b ≤ N₂`,
`a * b + t₁ * (N₂ - b) + t₂ * (N₁ - a) + t₁ * t₂ = t₁ * N₂ + t₂ * N₁ ↔ a = t₁ ∨ b = t₂`. -/
theorem prod_diff_eq_iff_nat {a b t₁ t₂ N₁ N₂ : Nat} (ha : a ≤ N₁) (hb : b ≤ N₂) :
    a * b + t₁ * (N₂ - b) + t₂ * (N₁ - a) + t₁ * t₂ = t₁ * N₂ + t₂ * N₁ ↔
      a = t₁ ∨ b = t₂ := by
  have hz : ((a : Int) - t₁) * ((b : Int) - t₂) = 0 ↔
      a * b + t₁ * (N₂ - b) + t₂ * (N₁ - a) + t₁ * t₂ = t₁ * N₂ + t₂ * N₁ := by
    constructor
    · intro h0
      have hInt : ((a * b + t₁ * (N₂ - b) + t₂ * (N₁ - a) + t₁ * t₂ : Nat) : Int) =
          ((t₁ * N₂ + t₂ * N₁ : Nat) : Int) := by
        push_cast [Nat.cast_sub ha, Nat.cast_sub hb]
        linarith
      exact_mod_cast hInt
    · intro heq
      have hInt : ((a * b + t₁ * (N₂ - b) + t₂ * (N₁ - a) + t₁ * t₂ : Nat) : Int) =
          ((t₁ * N₂ + t₂ * N₁ : Nat) : Int) := by exact_mod_cast heq
      push_cast [Nat.cast_sub ha, Nat.cast_sub hb] at hInt
      linarith
  rw [← hz, mul_eq_zero]
  constructor
  · rintro (h | h) <;> [left; right] <;> omega
  · rintro (rfl | rfl) <;> [left; right] <;> omega

private theorem core_flipToFalse : CorePolyTimeFn (fun w : Word => List.replicate w.length false) := by
  let step : Bool → Word → Word → Word := fun _ acc _ =>
    let rem := fstWord acc
    if rem.isEmpty then acc else pairWord rem.tail (false :: sndWord acc)
  have hacc := core_fst_of core_snd
  have hrem := core_fst_of hacc
  have hout := core_snd_of hacc
  have hstep : CorePolyTimeFn (fun p =>
      step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of hrem) hacc
      (core_pair (core_tailW_of hrem) (core_consBit_of hout false))).of_eq fun p => by
      dsimp only [step]
      cases fstWord (fstWord (sndWord p)) <;> rfl
  have hloop := core_loopBits_bounded core_id (core_pair core_id (core_const [])) hstep
    (fun u acc => ∃ rem out, acc = pairWord rem out ∧ rem.length + out.length = u.length) 3 1
    (fun u => ⟨u, [], rfl, Nat.add_zero _⟩)
    (fun u _ acc ⟨rem, out, haccEq, hlen⟩ => by
      subst haccEq
      refine ⟨by rw [pairWord_length, Nat.pow_one]; omega, ?_⟩
      cases rem with
      | nil => exact ⟨[], out, by simp [step], hlen⟩
      | cons _ rs => exact ⟨rs, false :: out, by simp [step], by simp at hlen ⊢; omega⟩)
  have hfold : ∀ (xs rem out u : Word), rem.length = xs.length →
      sndWord (xs.foldl (fun a b => step b a u) (pairWord rem out)) =
        List.replicate rem.length false ++ out := by
    intro xs
    induction xs with
    | nil =>
        intro rem out u hlen
        have hr0 : rem = [] := List.eq_nil_of_length_eq_zero hlen
        subst hr0; simp
    | cons b xs ih =>
        intro rem out u hlen
        cases rem with
        | nil => simp at hlen
        | cons c rs =>
            rw [List.foldl_cons]
            have hst : step b (pairWord (c :: rs) out) u = pairWord rs (false :: out) := by
              simp [step]
            rw [hst, ih rs (false :: out) u (Nat.succ.inj hlen)]
            simp only [List.length_cons, List.replicate_succ', List.append_assoc,
              List.singleton_append]
  exact (core_snd_of hloop).of_eq fun w => by
    simpa only [List.append_nil] using hfold w w [] w rfl

private theorem natToBits_length_le_of_lt_pow :
    ∀ (k n : Nat), n < 2 ^ k → (natToBits n).length ≤ k
  | 0, n, hn => by
      have h0 : n = 0 := by omega
      subst h0
      rw [natToBits]
      exact Nat.le_refl 0
  | k + 1, n, hn => by
      cases n with
      | zero => rw [natToBits]; exact Nat.zero_le _
      | succ m =>
          rw [natToBits, List.length_cons]
          have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
          have hdiv : (m + 1) / 2 < 2 ^ k := by omega
          have ih := natToBits_length_le_of_lt_pow k ((m + 1) / 2) hdiv
          omega

/-- `InP` is contained in `InCeqP`. -/
theorem inP_subset_inCeqP {L : Language} (hL : InP L) : InCeqP L := by
  refine ⟨verOfP L hL, fun _ => 1, bmPolyTimeFn_const (natToBits 1), fun x => ?_⟩
  rw [witnessCount_verOfP]
  cases L x <;> simp

/-- `InCeqP` is closed under `≤_m^p`. -/
theorem inCeqP_closed_redM : ClosedUnderRedM InCeqP := by
  rintro L A ⟨V, f, hf, hV⟩ ⟨g, hg, hred⟩
  refine ⟨verPrecomp V g hg, fun x => f (g x), bmPolyTimeFn_comp hf hg, fun x => ?_⟩
  rw [witnessCount_verPrecomp, hred x]; exact hV (g x)

/-- `InCeqP` is closed under `P`-partition (`if p x then A x else B x`). -/
theorem inCeqP_closed_ifP {p A B : Language} (hp : InP p) (hA : InCeqP A) (hB : InCeqP B) :
    InCeqP (fun x => if p x then A x else B x) := by
  rcases hA with ⟨V₁, f₁, hf₁, hV₁⟩
  rcases hB with ⟨V₂, f₂, hf₂, hV₂⟩
  refine ⟨verIfP p hp V₁ V₂, fun x => if p x then f₁ x else f₂ x, ?_, fun x => ?_⟩
  · exact (bmPolyTimeFn_iteBool hp hf₁ hf₂).of_eq fun x => by cases hpx : p x <;> simp [hpx]
  · rw [witnessCount_verIfP]; cases hpx : p x <;> simp [hpx, hV₁ x, hV₂ x]

/-- `InCeqP` is closed under marked disjoint join `A ⊕ B`. -/
theorem inCeqP_closed_join : ClosedUnderJoin InCeqP := by
  rintro A B ⟨V₁, f₁, hf₁, hV₁⟩ ⟨V₂, f₂, hf₂, hV₂⟩
  have hNil : InP (fun x : Word => x.isEmpty) := bmPolyTimeFn_isNil
  have hHead : InP (fun x : Word => x.headD false) :=
    (corePolyTimeFn_iff_bmPolyTimeFn _).mp
      ((core_ite core_headBit (core_const [true]) (core_const [false])).of_eq fun x => by
        cases x with | nil => rfl | cons b _ => cases b <;> rfl)
  let V₁' := verPrecomp V₁ List.tail bmPolyTimeFn_tailW
  let V₂' := verPrecomp V₂ List.tail bmPolyTimeFn_tailW
  let fJoin : Word → Nat := fun x =>
    match x with
    | [] => 1
    | false :: r => f₁ r
    | true :: r => f₂ r
  refine ⟨verIfP _ hNil (verConst false) (verIfP _ hHead V₂' V₁'), fJoin, ?_, fun x => ?_⟩
  · have h1 := bmPolyTimeFn_comp hf₁ bmPolyTimeFn_tailW
    have h2 := bmPolyTimeFn_comp hf₂ bmPolyTimeFn_tailW
    exact (bmPolyTimeFn_iteBool hNil (bmPolyTimeFn_const (natToBits 1))
      (bmPolyTimeFn_iteBool hHead h2 h1)).of_eq fun x => by
      cases x with
      | nil => rfl
      | cons b r => cases b <;> rfl
  · rw [witnessCount_verIfP]
    cases x with
    | nil => simp [langJoin, fJoin]
    | cons b r =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, witnessCount_verIfP,
          List.headD_cons]
        cases b with
        | false => simpa [langJoin, fJoin, V₁', witnessCount_verPrecomp] using hV₁ r
        | true => simpa [langJoin, fJoin, V₂', witnessCount_verPrecomp] using hV₂ r

/-- **Flagship `C=P` Sum-of-Squares Closure (`≤_{ctt}^p`, Ogiwara–Hemachandra 1991):**
`InCeqP` is unconditionally closed under full polynomial-length conjunctive truth-table reductions
`≤_{ctt}^p`. Using the exact non-negative sum-of-squares verifier
`V_sq(q) = #V(q)^2 + 2·f(q)·(2^{p(q)} - #V(q)) + f(q)^2` summed via `verOneHotSum` over `qs x`,
the total witness count equals the polynomial-time binary threshold `∑_{q ∈ qs x} 2·f(q)·2^{p(q)}`
if and only if `#V(q) = f(q)` for every query `q ∈ qs x`. -/
theorem inCeqP_closed_redCTT : ClosedUnderRedCTT InCeqP := by
  rintro L A ⟨V, f, hf, hV⟩ ⟨qs, hqs, hspec⟩
  let Vf := verThreshold f hf
  let Vc := verCompl V
  let Vsq := verSum (verProd V V)
    (verSum (verSum (verProd Vf Vc) (verProd Vf Vc)) (verProd Vf Vf))
  let W := verOneHotSum Vsq qs hqs
  let rhs : Word → Nat := fun x =>
    ((qs x).map (fun q => 2 * f q * 2 ^ (V.wLen q))).sum
  -- Prove `fun x => natToBits (rhs x)` lies in `BMPolyTimeFn`:
  have hrhsPoly : BMPolyTimeFn (fun x => natToBits (rhs x)) := by
    have hqsCore : CorePolyTimeFn (fun x => encWordList (qs x)) :=
      (corePolyTimeFn_iff_bmPolyTimeFn _).mpr hqs
    have hfCore : CorePolyTimeFn (fun x => natToBits (f x)) :=
      (corePolyTimeFn_iff_bmPolyTimeFn _).mpr hf
    obtain ⟨cQ, dQ, hqBound⟩ := polyQueryList_bounds hqs
    obtain ⟨cE, dE, heLen⟩ := corePolyTimeFn_len_le hqsCore
    obtain ⟨cF, dF, hfLen⟩ := corePolyTimeFn_len_le hfCore
    let shiftTerm : Word → Word := fun q =>
      false :: List.replicate (V.wLen q) false ++ natToBits (f q)
    have hzerosV : CorePolyTimeFn (fun q => List.replicate (V.wLen q) false) :=
      (core_comp core_flipToFalse (core_polyBudget V.wCoeff V.wDeg)).of_eq fun q => by
        simp [PolyVerifier.wLen]
    have hshiftCore : CorePolyTimeFn shiftTerm :=
      core_append (core_consBit_of hzerosV false) hfCore
    have hshiftBits : ∀ q : Word, bitsToNat (shiftTerm q) = 2 * f q * 2 ^ (V.wLen q) := by
      intro q
      have h1 : shiftTerm q = List.replicate (V.wLen q + 1) false ++ natToBits (f q) := by
        simp [shiftTerm, List.replicate_succ]
      rw [h1, bitsToNat_shiftLeft, Nat.pow_succ]
      ring
    -- Uniform polynomial bound `T(u)` on `(shiftTerm q).length` for all `q ∈ qs u`:
    let cV := V.wCoeff * (cQ + 1) ^ V.wDeg
    let dV := dQ * V.wDeg
    let cF' := cF * (cQ + 1) ^ dF
    let dF' := dQ * dF
    let cT := cV + cF' + 1
    let dT := max dV dF'
    have htermLen : ∀ (u q : Word), q ∈ qs u →
        (shiftTerm q).length ≤ cT * (u.length + 1) ^ dT := by
      intro u q hq
      have hqLe := (hqBound u).2 q hq
      have hVLe : V.wLen q ≤ cV * (u.length + 1) ^ dV := poly_comp_le hqLe
      have hFLe : (natToBits (f q)).length ≤ cF' * (u.length + 1) ^ dF' :=
        le_trans (hfLen q) (poly_comp_le hqLe)
      have hsum : cV * (u.length + 1) ^ dV + cF' * (u.length + 1) ^ dF' ≤
          (cV + cF') * (u.length + 1) ^ dT := poly_add_le cV dV cF' dF' u.length
      have h1 : 1 ≤ (u.length + 1) ^ dT := one_le_succ_pow u.length dT
      simp only [shiftTerm, List.cons_append, List.length_cons, List.length_append,
        List.length_replicate]
      have hct : cT * (u.length + 1) ^ dT =
          (cV + cF') * (u.length + 1) ^ dT + (u.length + 1) ^ dT := by
        dsimp [cT]; rw [Nat.add_mul, Nat.one_mul]
      omega
    let step : Bool → Word → Word → Word := fun _ acc _ =>
      let remQs := fstWord acc
      let sumBits := sndWord acc
      if remQs.isEmpty then acc
      else
        let q := fstWord remQs
        pairWord (sndWord remQs) (natToBits (bitsToNat (addBits sumBits (shiftTerm q))))
    have hacc := core_fst_of core_snd
    have hrem := core_fst_of hacc
    have hsumW := core_snd_of hacc
    have hstep : CorePolyTimeFn (fun p =>
        step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
      (core_ite (core_isNil_of hrem) hacc
        (core_pair (core_snd_of hrem)
          (core_comp core_canonicalBits
            (core_comp core_addBits (core_pair hsumW (core_comp hshiftCore (core_fst_of hrem))))))).of_eq
        fun p => by
          dsimp only [step]
          cases fstWord (fstWord (sndWord p)) <;> simp
    have hloop := core_loopBits_bounded (core_polyBudget cQ dQ)
      (core_pair hqsCore (core_const [])) hstep
      (fun u acc => ∃ (ws : List Word) (k s : Nat),
        (∀ q ∈ ws, q ∈ qs u) ∧
        (encWordList ws).length ≤ (encWordList (qs u)).length ∧
        k + ws.length = (qs u).length ∧
        s ≤ k * 2 ^ (cT * (u.length + 1) ^ dT) ∧
        acc = pairWord (encWordList ws) (natToBits s))
      (2 * cE + cT + cQ + 6) (max (max dE dT) dQ)
      (fun u => ⟨qs u, 0, 0, fun _ h => h, le_rfl, Nat.zero_add _, Nat.zero_le _,
        by rw [natToBits]⟩)
      (fun u _ acc ⟨ws, k, s, hsub, helen, hkLen, hsBound, haccEq⟩ => by
        subst haccEq
        set D := max (max dE dT) dQ
        have h1 : 1 ≤ (u.length + 1) ^ D := one_le_succ_pow u.length D
        have hE : (u.length + 1) ^ dE ≤ (u.length + 1) ^ D :=
          Nat.pow_le_pow_right (Nat.succ_pos _) (le_trans (le_max_left _ _) (le_max_left _ _))
        have hT : (u.length + 1) ^ dT ≤ (u.length + 1) ^ D :=
          Nat.pow_le_pow_right (Nat.succ_pos _) (le_trans (le_max_right _ _) (le_max_left _ _))
        have hQ : (u.length + 1) ^ dQ ≤ (u.length + 1) ^ D :=
          Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)
        have hkLtPow : k < 2 ^ k := by
          clear * -; induction k with | zero => decide | succ j ih => rw [Nat.pow_succ]; omega
        have hsLt : s < 2 ^ (cT * (u.length + 1) ^ dT + k) := by
          rw [Nat.pow_add, Nat.mul_comm]
          exact lt_of_le_of_lt hsBound
            (Nat.mul_lt_mul_of_pos_right hkLtPow (Nat.pow_pos (by decide)))
        have hsLen : (natToBits s).length ≤ cT * (u.length + 1) ^ dT + k :=
          natToBits_length_le_of_lt_pow _ s hsLt
        have hkLeQ : k ≤ cQ * (u.length + 1) ^ D :=
          le_trans (by omega : k ≤ (qs u).length)
            (le_trans (hqBound u).1 (Nat.mul_le_mul_left cQ hQ))
        have heu : (encWordList ws).length ≤ cE * (u.length + 1) ^ D :=
          le_trans helen (le_trans (heLen u) (Nat.mul_le_mul_left cE hE))
        have hTu : cT * (u.length + 1) ^ dT ≤ cT * (u.length + 1) ^ D :=
          Nat.mul_le_mul_left cT hT
        refine ⟨?_, ?_⟩
        · rw [pairWord_length]
          have hring : (2 * cE + cT + cQ + 6) * (u.length + 1) ^ D =
              2 * (cE * (u.length + 1) ^ D) + cT * (u.length + 1) ^ D +
              cQ * (u.length + 1) ^ D + 6 * (u.length + 1) ^ D := by ring
          omega
        · cases ws with
          | nil =>
              exact ⟨[], k, s, hsub, helen, hkLen, hsBound, by simp [step, encWordList]⟩
          | cons q rest =>
              have hne := isEmpty_pairWord_local q (encWordList rest)
              have hqIn : q ∈ qs u := hsub q (List.mem_cons_self ..)
              have hqBitsLt : bitsToNat (shiftTerm q) < 2 ^ (cT * (u.length + 1) ^ dT) :=
                lt_of_lt_of_le (bitsToNat_lt_two_pow (shiftTerm q))
                  (Nat.pow_le_pow_right (by decide) (htermLen u q hqIn))
              refine ⟨rest, k + 1, s + bitsToNat (shiftTerm q),
                fun z hz => hsub z (List.mem_cons_of_mem q hz),
                by simp only [encWordList, pairWord_length] at helen; omega,
                by simp only [List.length_cons] at hkLen; omega,
                by rw [Nat.add_mul, Nat.one_mul]; omega, ?_⟩
              simp only [step, encWordList, fstWord_pairWord, sndWord_pairWord, hne,
                Bool.false_eq_true, ↓reduceIte, bitsToNat_addBits, bitsToNat_natToBits])
    have hfold : ∀ (m : Nat) (ws : List Word) (s : Nat) (u : Word),
        ws.length ≤ m →
        sndWord ((List.replicate m true).foldl (fun a b => step b a u)
          (pairWord (encWordList ws) (natToBits s))) =
          natToBits (s + (ws.map (fun q => 2 * f q * 2 ^ (V.wLen q))).sum) := by
      intro m
      induction m with
      | zero =>
          intro ws s u hle
          have hnil : ws = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hle)
          subst hnil; simp
      | succ m ih =>
          intro ws s u hle
          rw [List.replicate_succ, List.foldl_cons]
          cases ws with
          | nil =>
              have hst : step true (pairWord (encWordList []) (natToBits s)) u =
                  pairWord (encWordList []) (natToBits s) := by simp [step, encWordList]
              rw [hst, ih [] s u (Nat.zero_le _)]
          | cons q rest =>
              have hne := isEmpty_pairWord_local q (encWordList rest)
              have hst : step true (pairWord (encWordList (q :: rest)) (natToBits s)) u =
                  pairWord (encWordList rest) (natToBits (s + 2 * f q * 2 ^ (V.wLen q))) := by
                simp only [step, encWordList, fstWord_pairWord, sndWord_pairWord, hne,
                  Bool.false_eq_true, ↓reduceIte, bitsToNat_addBits, bitsToNat_natToBits, hshiftBits]
              rw [hst, ih rest (s + 2 * f q * 2 ^ (V.wLen q)) u (by simp at hle; omega)]
              simp only [List.map_cons, List.sum_cons, Nat.add_assoc]
    exact (corePolyTimeFn_iff_bmPolyTimeFn _).mp ((core_snd_of hloop).of_eq fun x => by
      have h0 : natToBits 0 = [] := by rw [natToBits]
      simpa [rhs, h0] using hfold (cQ * (x.length + 1) ^ dQ) (qs x) 0 x (hqBound x).1)
  refine ⟨W, rhs, hrhsPoly, fun x => ?_⟩
  rw [hspec x, List.all_eq_true]
  have hcntW : witnessCount W x =
      ((qs x).map (fun q =>
        witnessCount V q * witnessCount V q +
          2 * f q * (2 ^ (V.wLen q) - witnessCount V q) + f q * f q)).sum := by
    dsimp only [W]
    rw [witnessCount_verOneHotSum]
    congr 1
    apply List.map_congr_left
    intro q _
    dsimp only [Vsq, Vf, Vc]
    rw [witnessCount_verSum, witnessCount_verSum, witnessCount_verSum,
      witnessCount_verProd, witnessCount_verProd, witnessCount_verProd,
      witnessCount_verThreshold, witnessCount_verCompl]
    ring
  rw [hcntW]
  dsimp only [rhs]
  rw [sum_sq_diff_eq_iff_nat (qs x) (witnessCount V) f (fun q => 2 ^ (V.wLen q))
    (fun q _ => witnessCount_le V q)]
  constructor
  · intro hall q hq; exact (hV q).mp (hall q hq)
  · intro hall q hq; exact (hV q).mpr (hall q hq)

/-- `InCeqP` is unconditionally closed under finite intersection `∩`. -/
theorem inCeqP_closed_inter : ClosedUnderInter InCeqP :=
  closed_redCTT_imp_inter inCeqP_closed_join inCeqP_closed_redCTT

/-- `InCeqP` is unconditionally closed under polynomial-bounded intersections (`PolyInter`). -/
theorem inCeqP_closed_polyInter : ClosedUnderPolyInter InCeqP :=
  closed_redCTT_imp_polyInter inCeqP_closed_redCTT

/-- **Flagship `C=P` Union Closure (`∪`, Product-of-Differences Trick):**
`InCeqP` is unconditionally closed under finite union `∪` via the non-negative product-of-differences
verifier `#V₁·#V₂ + t₁·(N₂ - #V₂) + t₂·(N₁ - #V₁) + t₁·t₂ = t₁·N₂ + t₂·N₁ ↔ #V₁ = t₁ ∨ #V₂ = t₂`. -/
theorem inCeqP_closed_union : ClosedUnderUnion InCeqP := by
  rintro A B ⟨V₁, t₁, ht₁, hV₁⟩ ⟨V₂, t₂, ht₂, hV₂⟩
  let Vt₁ := verThreshold t₁ ht₁
  let Vt₂ := verThreshold t₂ ht₂
  let Vc₁ := verCompl V₁
  let Vc₂ := verCompl V₂
  let W := verSum (verProd V₁ V₂)
    (verSum (verProd Vt₁ Vc₂) (verSum (verProd Vt₂ Vc₁) (verProd Vt₁ Vt₂)))
  let rhs : Word → Nat := fun x => t₁ x * 2 ^ (V₂.wLen x) + t₂ x * 2 ^ (V₁.wLen x)
  have hrhsPoly : BMPolyTimeFn (fun x => natToBits (rhs x)) := by
    have ht₁Core : CorePolyTimeFn (fun x => natToBits (t₁ x)) :=
      (corePolyTimeFn_iff_bmPolyTimeFn _).mpr ht₁
    have ht₂Core : CorePolyTimeFn (fun x => natToBits (t₂ x)) :=
      (corePolyTimeFn_iff_bmPolyTimeFn _).mpr ht₂
    have hsh1 : CorePolyTimeFn (fun x => List.replicate (V₂.wLen x) false ++ natToBits (t₁ x)) :=
      core_append ((core_comp core_flipToFalse (core_polyBudget V₂.wCoeff V₂.wDeg)).of_eq fun x => by
        simp [PolyVerifier.wLen]) ht₁Core
    have hsh2 : CorePolyTimeFn (fun x => List.replicate (V₁.wLen x) false ++ natToBits (t₂ x)) :=
      core_append ((core_comp core_flipToFalse (core_polyBudget V₁.wCoeff V₁.wDeg)).of_eq fun x => by
        simp [PolyVerifier.wLen]) ht₂Core
    refine (corePolyTimeFn_iff_bmPolyTimeFn _).mp ?_
    exact (core_comp core_canonicalBits (core_comp core_addBits (core_pair hsh1 hsh2))).of_eq fun x => by
      simp [bitsToNat_addBits, bitsToNat_shiftLeft, rhs]
  refine ⟨W, rhs, hrhsPoly, fun x => ?_⟩
  have hcnt : witnessCount W x =
      witnessCount V₁ x * witnessCount V₂ x +
      t₁ x * (2 ^ (V₂.wLen x) - witnessCount V₂ x) +
      t₂ x * (2 ^ (V₁.wLen x) - witnessCount V₁ x) +
      t₁ x * t₂ x := by
    dsimp only [W, Vt₁, Vt₂, Vc₁, Vc₂]
    rw [witnessCount_verSum, witnessCount_verSum, witnessCount_verSum,
      witnessCount_verProd, witnessCount_verProd, witnessCount_verProd, witnessCount_verProd,
      witnessCount_verThreshold, witnessCount_verThreshold,
      witnessCount_verCompl, witnessCount_verCompl]
    ring
  rw [hcnt, prod_diff_eq_iff_nat (witnessCount_le V₁ x) (witnessCount_le V₂ x),
    langUnion, Bool.or_eq_true, hV₁ x, hV₂ x]

end PNP.OH91CountingClassClosureCore

