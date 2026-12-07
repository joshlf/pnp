/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.BonfanteMarionSupInterpretationsLinear

/-!
# Bonfante–Marion–Moyen Suffix-DP Evaluator & `FP` Soundness (`PNP.BonfanteMarionSupInterpretationsDP`)

This module completes Section 3b of Bonfante, Marion, & Moyen (*Theoret. Comput. Sci.*
412(25):2745–2777, 2011; Marion, *LICS* 2003) over first-order constructor functional programs
(`PNP.BonfanteMarionSupInterpretationsCore` and `PNP.BonfanteMarionSupInterpretationsLinear`),
delivering non-linear suffix dynamic programming and precedence-rank `FP` soundness:

1. **Suffix Dynamic Programming (`evalDPFn`, `evalDPFn_spec`, `core_evalDPFn`):**
   Evaluates arbitrary non-linear (`O.isLinear f = false`) predicative symbols `f` in
   `CorePolyTimeFn` by enumerating `allTuplesOfVs := cartesianPow (allNormSuffixes P O f vs) m` of
   normal-argument suffix tuples (since every recursive self-call has invariant safe arguments and
   `[]`/subpattern normal arguments), executing `allTuplesOfVs.length` bottom-up DP sweep passes
   (`dpSweepOnce`) with safe-value memoization (`lookupMemo`), and certifying additive safe-size
   polynomial bounds independent of safe input lengths.
2. **Precedence-Rank Compilation & Soundness (`supInterp_predicative_to_fp`):**
   Combines `evalLinearFn` (`O.isLinear f = true`) and `evalDPFn` (`O.isLinear f = false`) by
   induction on precedence rank `O.rank` into a uniform `LowerSpec` evaluator, proving
   `InSupInterpFOPComputable F → BMPolyTimeFn F` on physical clocked `BinaryMachine`s.

## Prior Art & Contribution

In external proof assistants, Férée, Hainry, Hoyrup, & Péchoux (*CPP* 2018) formalized
first-order polynomial quasi-interpretations in Coq, Heraud & Nowak (*ITP* 2011) formalized
Bellantoni–Cook safe recursion in Coq, and Glover & Hoffmann (*LICS* 2026) formalized Hofmann's
`LFPL` in Istari. Building on `PNP.BonfanteMarionSupInterpretationsCore` and
`PNP.BonfanteMarionSupInterpretationsLinear`, this file delivers the non-linear suffix-DP
evaluator and the `InSupInterpFOPComputable F → BMPolyTimeFn F` soundness direction.
-/

set_option autoImplicit false

namespace PNP.BonfanteMarionSupInterpretations

open PNP.BellantoniCookSafeRecCore (Word)
open PNP.HeytingFPBinaryBridge
open PNP.HeytingRefutationLattice
  (pairWord pairWord_length fstWord sndWord fstWord_pairWord sndWord_pairWord
   fstWord_length_le sndWord_length_le
   encodeWordList length_le_encodeWordList encodeWordList_length_le)
open PNP.LeivantTieredWordRecCore
open PNP.LeivantTieredWordRecFPEquiv

section SuffixDPAndSoundness

/-! ## Section 3b (Part 2): Suffix Dynamic Programming (`isLinear f = false`)
and `InSupInterpFOPComputable → BMPolyTimeFn` -/

/-- Helper proving `(pairWord a b).isEmpty = false`. -/
private theorem pairWord_isEmpty_false_dp (a b : Word) : (pairWord a b).isEmpty = false := by
  have hlen : 1 ≤ (pairWord a b).length := by rw [pairWord_length]; omega
  cases h : pairWord a b with
  | nil => simp [h] at hlen
  | cons _ _ => rfl

/-- Encoding a list of words of length `≤ M` produces a `Word` of length `≤ ws.length * (2 * M + 1)`. -/
private theorem encodeWordList_len_le_of_bounds : ∀ (ws : List Word) (M : Nat),
    (∀ w ∈ ws, w.length ≤ M) → (encodeWordList ws).length ≤ ws.length * (2 * M + 1)
  | [], _, _ => by simp [encodeWordList]
  | w :: ws, M, hw => by
      have hw0 : w.length ≤ M := hw w List.mem_cons_self
      have ih := encodeWordList_len_le_of_bounds ws M (fun x hx => hw x (List.mem_cons_of_mem _ hx))
      simp only [encodeWordList, pairWord_length, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

/-- Appending suffix slices preserves the `encodeWordList` length bound cleanly. -/
private theorem encodeWordList_suffix_len_le : ∀ (xs ys : List Word),
    (encodeWordList ys).length ≤ (encodeWordList (xs ++ ys)).length
  | [], _ => Nat.le_refl _
  | x :: xs, ys => by
      have ih := encodeWordList_suffix_len_le xs ys
      simp only [List.cons_append, encodeWordList, pairWord_length]
      omega

/-- Generic single-step wrapper for folding an `encodeWordList`-encoded list over
`core_loopBits_bounded`. -/
private def foldWordListStep (elemStep : Word → Word → Word → Word)
    (_b : Bool) (st u : Word) : Word :=
  let rem := fstWord st
  let acc := sndWord st
  if rem.isEmpty then st
  else pairWord (sndWord rem) (elemStep (fstWord rem) acc u)

private theorem foldWordListStep_foldl_eq (elemStep : Word → Word → Word → Word)
    (u : Word) : ∀ (ys : List Word) (clk : Word) (acc : Word),
    (encodeWordList ys).length ≤ clk.length →
    clk.foldl (fun st b => foldWordListStep elemStep b st u)
      (pairWord (encodeWordList ys) acc) =
    pairWord [] (ys.foldl (fun a y => elemStep y a u) acc)
  | [], clk, acc, _ => by
      have hidle : ∀ (xs : Word) (a : Word),
          xs.foldl (fun st b => foldWordListStep elemStep b st u) (pairWord [] a) = pairWord [] a := by
        intro xs a
        induction xs generalizing a with
        | nil => rfl
        | cons _ _ ih =>
            simp only [List.foldl_cons, foldWordListStep, fstWord_pairWord, List.isEmpty_nil, ↓reduceIte]
            exact ih a
      simpa only [encodeWordList, List.foldl_nil] using hidle clk acc
  | y :: ys, clk, acc, hlen => by
      cases clk with
      | nil =>
          simp only [encodeWordList, pairWord_length, List.length_nil] at hlen
          omega
      | cons b bs =>
          have hne := pairWord_isEmpty_false_dp y (encodeWordList ys)
          have hstep : foldWordListStep elemStep b (pairWord (encodeWordList (y :: ys)) acc) u =
              pairWord (encodeWordList ys) (elemStep y acc u) := by
            simp only [foldWordListStep, encodeWordList, fstWord_pairWord, sndWord_pairWord,
              hne, Bool.false_eq_true, ↓reduceIte]
          have hlen' : (encodeWordList ys).length ≤ bs.length := by
            simp only [encodeWordList, pairWord_length, List.length_cons] at hlen
            omega
          simp only [List.foldl_cons, hstep]
          exact foldWordListStep_foldl_eq elemStep u ys bs (elemStep y acc u) hlen'

/-- Lift a step-indexed polynomial invariant over `xsFn u` into `CorePolyTimeFn` for
`fun u => (xsFn u).foldl (fun a y => elemStep y a u) (initFn u)`. -/
private theorem core_foldWordList {xsFn : Word → List Word} {initFn : Word → Word}
    {elemStep : Word → Word → Word → Word}
    (hxs : CorePolyTimeFn (fun u => encodeWordList (xsFn u)))
    (hinit : CorePolyTimeFn initFn)
    (helem : CorePolyTimeFn fun p =>
      elemStep (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p)))
    (P : Word → Nat → Word → Prop) (cB kB : Nat)
    (hP0 : ∀ u, P u 0 (initFn u))
    (hPbd : ∀ u k acc, k ≤ (xsFn u).length → P u k acc → acc.length ≤ cB * (u.length + 1) ^ kB)
    (hPstep : ∀ u k x acc, k < (xsFn u).length → x ∈ xsFn u → P u k acc →
      P u (k + 1) (elemStep x acc u)) :
    CorePolyTimeFn (fun u => (xsFn u).foldl (fun a y => elemStep y a u) (initFn u)) := by
  have hxs_bd : ∃ cx kx, 1 ≤ cx ∧ ∀ u, (encodeWordList (xsFn u)).length ≤ cx * (u.length + 1) ^ kx := by
    rcases hxs with ⟨wx⟩
    exact ⟨wx.coeff + 1, wx.deg, Nat.succ_pos _, fun u =>
      Nat.le_trans (wx.len_le u) (Nat.mul_le_mul_right _ (Nat.le_succ _))⟩
  obtain ⟨cx, kx, _, hcx⟩ := hxs_bd
  let cTot := 2 * (cx + cB) + 2
  let kTot := max kx kB
  have hstep : CorePolyTimeFn (fun p =>
      foldWordListStep elemStep ((fstWord p).headD false)
        (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    have hst : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
    have hrem := core_fst_of hst
    have hacc := core_snd_of hst
    have hu : CorePolyTimeFn (fun p : Word => sndWord (sndWord p)) := core_snd_of core_snd
    have he := core_comp helem (core_pair (core_fst_of hrem) (core_pair hacc hu))
    exact (core_ite (core_isNil_of hrem) hst (core_pair (core_snd_of hrem) he)).of_eq fun p => by
      dsimp only [foldWordListStep]
      have hfst' : fstWord (pairWord (fstWord (fstWord (fstWord (sndWord p))))
          (pairWord (sndWord (fstWord (sndWord p))) (sndWord (sndWord p)))) =
          fstWord (fstWord (fstWord (sndWord p))) := fstWord_pairWord _ _
      have hsnd1 : fstWord (sndWord (pairWord (fstWord (fstWord (fstWord (sndWord p))))
          (pairWord (sndWord (fstWord (sndWord p))) (sndWord (sndWord p))))) =
          sndWord (fstWord (sndWord p)) := by rw [sndWord_pairWord, fstWord_pairWord]
      have hsnd2 : sndWord (sndWord (pairWord (fstWord (fstWord (fstWord (sndWord p))))
          (pairWord (sndWord (fstWord (sndWord p))) (sndWord (sndWord p))))) =
          sndWord (sndWord p) := by rw [sndWord_pairWord, sndWord_pairWord]
      cases hne : (fstWord (fstWord (sndWord p))).isEmpty with
      | true => rfl
      | false =>
          have hf0 : ([false].head? == some true) = false := rfl
          simp only [hf0, Bool.false_eq_true, ↓reduceIte, hfst', hsnd1, hsnd2]
  let Inv : Word → Word → Prop := fun u st =>
    ∃ done rem : List Word, ∃ acc : Word,
      xsFn u = done ++ rem ∧
      st = pairWord (encodeWordList rem) acc ∧
      P u done.length acc
  have hloop := core_loopBits_bounded hxs (core_pair hxs hinit) hstep Inv cTot kTot
    (fun u => ⟨[], xsFn u, initFn u, rfl, rfl, hP0 u⟩)
    (fun u _ st ⟨done, rem, acc, hsplit, hst, hPacc⟩ => by
      subst hst
      have hrem_bd : (encodeWordList rem).length ≤ cx * (u.length + 1) ^ kx := by
        have hsuf := encodeWordList_suffix_len_le done rem
        rw [← hsplit] at hsuf
        exact Nat.le_trans hsuf (hcx u)
      have hdone_le : done.length ≤ (xsFn u).length := by
        rw [hsplit, List.length_append]
        exact Nat.le_add_right _ _
      have hacc_bd : acc.length ≤ cB * (u.length + 1) ^ kB := hPbd u done.length acc hdone_le hPacc
      have h1 : 1 ≤ u.length + 1 := Nat.succ_pos _
      have hrem_tot : (encodeWordList rem).length ≤ cx * (u.length + 1) ^ kTot :=
        Nat.le_trans hrem_bd (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h1 (Nat.le_max_left _ _)))
      have hacc_tot : acc.length ≤ cB * (u.length + 1) ^ kTot :=
        Nat.le_trans hacc_bd (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h1 (Nat.le_max_right _ _)))
      have hpw_len : (pairWord (encodeWordList rem) acc).length =
          2 * (encodeWordList rem).length + acc.length + 1 := pairWord_length _ _
      have h1_pow : 1 ≤ (u.length + 1) ^ kTot := Nat.pow_pos h1
      have hst_len : (pairWord (encodeWordList rem) acc).length ≤ cTot * (u.length + 1) ^ kTot := by
        dsimp only [cTot]
        have h2rem : 2 * (encodeWordList rem).length ≤ (2 * cx) * (u.length + 1) ^ kTot := by
          rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 2 hrem_tot
        have h2a : acc.length ≤ (2 * cB) * (u.length + 1) ^ kTot := by
          have h1a : cB * (u.length + 1) ^ kTot ≤ 2 * (cB * (u.length + 1) ^ kTot) :=
            Nat.le_mul_of_pos_left _ (by decide)
          rw [Nat.mul_assoc]
          exact Nat.le_trans hacc_tot h1a
        have he1 : (2 * (cx + cB) + 2) * (u.length + 1) ^ kTot =
            (2 * cx) * (u.length + 1) ^ kTot + (2 * cB) * (u.length + 1) ^ kTot +
              2 * (u.length + 1) ^ kTot := by ring
        omega
      refine ⟨hst_len, ?_⟩
      cases rem with
      | nil =>
      refine ⟨done, [], acc, hsplit, ?_, hPacc⟩
      simp only [foldWordListStep, encodeWordList, fstWord_pairWord, List.isEmpty_nil, ↓reduceIte]
      | cons y ys =>
          have hne := pairWord_isEmpty_false_dp y (encodeWordList ys)
          have hstep_eq : foldWordListStep elemStep false (pairWord (encodeWordList (y :: ys)) acc) u =
              pairWord (encodeWordList ys) (elemStep y acc u) := by
            simp only [foldWordListStep, encodeWordList, fstWord_pairWord, sndWord_pairWord,
              hne, Bool.false_eq_true, ↓reduceIte]
          have hy_mem : y ∈ xsFn u := by
            rw [hsplit]
            exact List.mem_append_right _ List.mem_cons_self
          have hdone_lt : done.length < (xsFn u).length := by
            rw [hsplit, List.length_append, List.length_cons]
            omega
          have hsplit' : xsFn u = (done ++ [y]) ++ ys := by
            rw [hsplit, List.append_assoc, List.singleton_append]
          have hPnext := hPstep u done.length y acc hdone_lt hy_mem hPacc
          have hlen_done : (done ++ [y]).length = done.length + 1 := by simp
          rw [← hlen_done] at hPnext
          exact ⟨done ++ [y], ys, elemStep y acc u, hsplit', hstep_eq, hPnext⟩)
  refine (core_snd_of hloop).of_eq fun u => ?_
  rw [foldWordListStep_foldl_eq elemStep u (xsFn u) (encodeWordList (xsFn u)) (initFn u) (Nat.le_refl _),
    sndWord_pairWord]

/-- Structural helper: all nonempty suffixes of `w`, i.e., `(b :: bs)` down to single-bit tail. -/
def wordSuffixes : Word → List Word
  | [] => [[]]
  | b :: bs => (b :: bs) :: wordSuffixes bs

/-- Push all nonempty suffixes of `w` onto `acc` (in tail-first order). -/
def wordSuffixesPush : Word → List Word → List Word
  | [], acc => acc
  | b :: bs, acc => wordSuffixesPush bs ((b :: bs) :: acc)

/-- Prepend all suffixes of `w` (including `[]`) onto `acc`. -/
def prependSuffixes (w : Word) (acc : List Word) : List Word :=
  [] :: wordSuffixesPush w acc

/-- Every word in `wordSuffixes w` has length `≤ w.length`. -/
theorem wordSuffixes_len_le : ∀ {w s : Word}, s ∈ wordSuffixes w → s.length ≤ w.length
  | [], s, h => by simp only [wordSuffixes, List.mem_singleton] at h; subst h; exact Nat.le_refl 0
  | b :: bs, s, h => by
      simp only [wordSuffixes, List.mem_cons] at h
      rcases h with rfl | hmem
      · exact Nat.le_refl _
      · exact Nat.le_trans (wordSuffixes_len_le hmem) (Nat.le_succ _)

/-- `w` itself belongs to `wordSuffixes w`. -/
theorem self_mem_wordSuffixes : ∀ w : Word, w ∈ wordSuffixes w
  | [] => List.mem_cons_self
  | _ :: _ => List.mem_cons_self

/-- `[]` belongs to `wordSuffixes w`. -/
theorem nil_mem_wordSuffixes : ∀ w : Word, [] ∈ wordSuffixes w
  | [] => List.mem_cons_self
  | _ :: bs => List.mem_cons_of_mem _ (nil_mem_wordSuffixes bs)

/-- Suffix membership is transitive. -/
theorem wordSuffixes_trans : ∀ {w s t : Word},
    s ∈ wordSuffixes w → t ∈ wordSuffixes s → t ∈ wordSuffixes w
  | [], s, t, hs, ht => by
      simp only [wordSuffixes, List.mem_singleton] at hs; subst hs; exact ht
  | _ :: bs, s, t, hs, ht => by
      simp only [wordSuffixes, List.mem_cons] at hs
      rcases hs with rfl | hs'
      · exact ht
      · exact List.mem_cons_of_mem _ (wordSuffixes_trans hs' ht)

private theorem mem_wordSuffixesPush : ∀ (w : Word) (acc : List Word) (s : Word),
    s ∈ wordSuffixesPush w acc ↔ (s ∈ wordSuffixes w ∧ s ≠ []) ∨ s ∈ acc
  | [], acc, s => by simp [wordSuffixesPush, wordSuffixes]
  | b :: bs, acc, s => by
      rw [wordSuffixesPush, mem_wordSuffixesPush bs ((b :: bs) :: acc) s]
      simp only [wordSuffixes, List.mem_cons]
      constructor
      · rintro (⟨hbs, hne⟩ | hrem)
        · exact Or.inl ⟨Or.inr hbs, hne⟩
        · rcases hrem with rfl | hacc
          · exact Or.inl ⟨Or.inl rfl, by simp⟩
          · exact Or.inr hacc
      · rintro (⟨rfl | hbs, hne⟩ | hacc)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl ⟨hbs, hne⟩
        · exact Or.inr (Or.inr hacc)

/-- `s ∈ prependSuffixes w acc ↔ s ∈ wordSuffixes w ∨ s ∈ acc`. -/
theorem mem_prependSuffixes (w : Word) (acc : List Word) (s : Word) :
    s ∈ prependSuffixes w acc ↔ s ∈ wordSuffixes w ∨ s ∈ acc := by
  simp only [prependSuffixes, List.mem_cons, mem_wordSuffixesPush]
  constructor
  · rintro (rfl | ⟨hs, _⟩ | hacc)
    · exact Or.inl (nil_mem_wordSuffixes w)
    · exact Or.inl hs
    · exact Or.inr hacc
  · rintro (hs | hacc)
    · cases s with
      | nil => exact Or.inl rfl
      | cons x xs => exact Or.inr (Or.inl ⟨hs, by simp⟩)
    · exact Or.inr (Or.inr hacc)

private theorem wordSuffixesPush_length : ∀ (w : Word) (acc : List Word),
    (wordSuffixesPush w acc).length = w.length + acc.length
  | [], acc => by simp [wordSuffixesPush]
  | b :: bs, acc => by
      rw [wordSuffixesPush, wordSuffixesPush_length bs ((b :: bs) :: acc), List.length_cons,
        List.length_cons]
      omega

/-- Exact element count of `prependSuffixes w acc`. -/
theorem prependSuffixes_length (w : Word) (acc : List Word) :
    (prependSuffixes w acc).length = w.length + 1 + acc.length := by
  simp only [prependSuffixes, List.length_cons, wordSuffixesPush_length]; omega

private def wordSuffixesPushStep (_b : Bool) (st _u : Word) : Word :=
  let rem := fstWord st
  let acc := sndWord st
  if rem.isEmpty then st else pairWord rem.tail (pairWord rem acc)

private theorem wordSuffixesPushStep_foldl_eq (u : Word) :
    ∀ (xs rem : Word) (acc : List Word),
      rem.length = xs.length →
      xs.foldl (fun st b => wordSuffixesPushStep b st u) (pairWord rem (encodeWordList acc)) =
      pairWord [] (encodeWordList (wordSuffixesPush rem acc))
  | [], rem, acc, hlen => by
      cases rem with
      | nil => rfl
      | cons _ _ => simp at hlen
  | b0 :: xs, rem, acc, hlen => by
      cases rem with
      | nil => simp at hlen
      | cons b rs =>
          have hstep : wordSuffixesPushStep b0 (pairWord (b :: rs) (encodeWordList acc)) u =
              pairWord rs (pairWord (b :: rs) (encodeWordList acc)) := by
            simp [wordSuffixesPushStep, fstWord_pairWord, sndWord_pairWord]
          dsimp only [List.foldl_cons]
          rw [hstep]
          exact wordSuffixesPushStep_foldl_eq u xs rs ((b :: rs) :: acc) (Nat.succ.inj hlen)

private theorem core_prependSuffixes {wFn : Word → Word} {accFn : Word → List Word}
    (hw : CorePolyTimeFn wFn) (hacc : CorePolyTimeFn (fun u => encodeWordList (accFn u))) :
    CorePolyTimeFn (fun u => encodeWordList (prependSuffixes (wFn u) (accFn u))) := by
  have hw_bd : ∃ cw kw, 1 ≤ cw ∧ ∀ u, (wFn u).length ≤ cw * (u.length + 1) ^ kw := by
    rcases hw with ⟨ww⟩
    exact ⟨ww.coeff + 1, ww.deg, Nat.succ_pos _, fun u =>
      Nat.le_trans (ww.len_le u) (Nat.mul_le_mul_right _ (Nat.le_succ _))⟩
  have ha_bd : ∃ ca ka, 1 ≤ ca ∧ ∀ u, (encodeWordList (accFn u)).length ≤ ca * (u.length + 1) ^ ka := by
    rcases hacc with ⟨wa⟩
    exact ⟨wa.coeff + 1, wa.deg, Nat.succ_pos _, fun u =>
      Nat.le_trans (wa.len_le u) (Nat.mul_le_mul_right _ (Nat.le_succ _))⟩
  obtain ⟨cw, kw, _, hcw⟩ := hw_bd
  obtain ⟨ca, ka, _, hca⟩ := ha_bd
  let cTot := 2 * cw + (2 * cw + 1) * cw + ca + 2
  let kTot := max (2 * kw) ka
  have hstep : CorePolyTimeFn (fun p =>
      wordSuffixesPushStep ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    have hst : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
    have hrem := core_fst_of hst
    have hacc_p := core_snd_of hst
    exact (core_ite (core_isNil_of hrem) hst
      (core_pair (core_tailW_of hrem) (core_pair hrem hacc_p))).of_eq fun p => by
      dsimp only [wordSuffixesPushStep]
      cases (fstWord (fstWord (sndWord p))).isEmpty <;> rfl
  let Inv : Word → Word → Prop := fun u st =>
    ∃ rem : Word, ∃ out : Word,
      rem.length ≤ (wFn u).length ∧
      st = pairWord rem out ∧
      out.length ≤ ((wFn u).length - rem.length) * (2 * (wFn u).length + 1) +
        (encodeWordList (accFn u)).length
  have hloop := core_loopBits_bounded hw (core_pair hw hacc) hstep Inv cTot kTot
    (fun u => ⟨wFn u, encodeWordList (accFn u), Nat.le_refl _, rfl,
      by simp⟩)
    (fun u _ st ⟨rem, out, hrem_le, hst, hout_le⟩ => by
      subst hst
      have h1 : 1 ≤ u.length + 1 := Nat.succ_pos _
      have hw_len : (wFn u).length ≤ cw * (u.length + 1) ^ kw := hcw u
      have hw_pow : (u.length + 1) ^ kw ≤ (u.length + 1) ^ kTot :=
        Nat.pow_le_pow_right h1 (le_trans (Nat.le_mul_of_pos_left kw (by decide : 0 < 2)) (Nat.le_max_left _ _))
      have hw2_pow : (u.length + 1) ^ (2 * kw) ≤ (u.length + 1) ^ kTot :=
        Nat.pow_le_pow_right h1 (Nat.le_max_left _ _)
      have ha_pow : (u.length + 1) ^ ka ≤ (u.length + 1) ^ kTot :=
        Nat.pow_le_pow_right h1 (Nat.le_max_right _ _)
      have hsq : (wFn u).length * (2 * (wFn u).length + 1) ≤ ((2 * cw + 1) * cw) * (u.length + 1) ^ kTot := by
        have h1_pow : 1 ≤ (u.length + 1) ^ kw := Nat.pow_pos h1
        have h2w : 2 * (wFn u).length + 1 ≤ (2 * cw + 1) * (u.length + 1) ^ kw := by
          have : 1 ≤ (u.length + 1) ^ kw := h1_pow
          calc 2 * (wFn u).length + 1 ≤ 2 * (cw * (u.length + 1) ^ kw) + (u.length + 1) ^ kw := by omega
            _ = (2 * cw + 1) * (u.length + 1) ^ kw := by ring
        calc (wFn u).length * (2 * (wFn u).length + 1)
            ≤ (cw * (u.length + 1) ^ kw) * ((2 * cw + 1) * (u.length + 1) ^ kw) := Nat.mul_le_mul hw_len h2w
          _ = ((2 * cw + 1) * cw) * ((u.length + 1) ^ kw * (u.length + 1) ^ kw) := by ring
          _ = ((2 * cw + 1) * cw) * (u.length + 1) ^ (2 * kw) := by rw [← Nat.pow_add, ← Nat.two_mul]
          _ ≤ ((2 * cw + 1) * cw) * (u.length + 1) ^ kTot := Nat.mul_le_mul_left _ hw2_pow
      have hrem_tot : rem.length ≤ cw * (u.length + 1) ^ kTot :=
        Nat.le_trans hrem_le (Nat.le_trans hw_len (Nat.mul_le_mul_left _ hw_pow))
      have h2rem_tot : 2 * rem.length ≤ (2 * cw) * (u.length + 1) ^ kTot := by
        rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 2 hrem_tot
      have ha_tot : (encodeWordList (accFn u)).length ≤ ca * (u.length + 1) ^ kTot :=
        Nat.le_trans (hca u) (Nat.mul_le_mul_left _ ha_pow)
      have hsub_mul : ((wFn u).length - rem.length) * (2 * (wFn u).length + 1) ≤
          (wFn u).length * (2 * (wFn u).length + 1) :=
        Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      have h1_tot : 1 ≤ (u.length + 1) ^ kTot := Nat.pow_pos h1
      have hpw_len : (pairWord rem out).length = 2 * rem.length + out.length + 1 := pairWord_length _ _
      have hbd : (pairWord rem out).length ≤ cTot * (u.length + 1) ^ kTot := by
        dsimp only [cTot]
        have he1 : (2 * cw + (2 * cw + 1) * cw + ca + 2) * (u.length + 1) ^ kTot =
            (2 * cw) * (u.length + 1) ^ kTot + ((2 * cw + 1) * cw) * (u.length + 1) ^ kTot +
              ca * (u.length + 1) ^ kTot + 2 * (u.length + 1) ^ kTot := by ring
        omega
      refine ⟨hbd, ?_⟩
      cases rem with
      | nil =>
          refine ⟨[], out, Nat.zero_le _, ?_, hout_le⟩
          simp [wordSuffixesPushStep, fstWord_pairWord]
      | cons b bs =>
          have hstep_eq : wordSuffixesPushStep false (pairWord (b :: bs) out) u =
              pairWord bs (pairWord (b :: bs) out) := by
            simp [wordSuffixesPushStep, fstWord_pairWord, sndWord_pairWord]
          refine ⟨bs, pairWord (b :: bs) out, by simp at hrem_le; omega, hstep_eq, ?_⟩
          rw [pairWord_length]
          have hdiff : (wFn u).length - bs.length = ((wFn u).length - (b :: bs).length) + 1 := by
            simp only [List.length_cons] at hrem_le ⊢; omega
          rw [hdiff, Nat.add_mul, Nat.one_mul]
          have h2le : 2 * (b :: bs).length + 1 ≤ 2 * (wFn u).length + 1 := by omega
          omega)
  refine (core_pair (core_const []) (core_snd_of hloop)).of_eq fun u => ?_
  rw [wordSuffixesPushStep_foldl_eq u (wFn u) (wFn u) (accFn u) rfl, sndWord_pairWord]
  rfl

/-- Suffix universe along a static list of normal indices `idxs`. -/
def allNormSuffixesAux (vs : List Word) : List Nat → List Word
  | [] => []
  | idx :: rest => prependSuffixes (vs.getD idx []) (allNormSuffixesAux vs rest)

/-- All suffixes of normal arguments of `f` evaluated at argument tuple `vs`. -/
def allNormSuffixes (P : FOPProgram) (O : PredicativePathOrder P) (f : Fin P.numFuncs)
    (vs : List Word) : List Word :=
  allNormSuffixesAux vs (O.normIdxs f)

private theorem mem_allNormSuffixesAux_len_le : ∀ (vs : List Word) (idxs : List Nat) (M : Nat),
    (∀ idx ∈ idxs, (vs.getD idx []).length ≤ M) →
    ∀ w ∈ allNormSuffixesAux vs idxs, w.length ≤ M
  | _, [], _, _, _, h => by cases h
  | vs, idx :: rest, M, hM, w, hw => by
      simp only [allNormSuffixesAux, mem_prependSuffixes] at hw
      rcases hw with hw1 | hw2
      · exact Nat.le_trans (wordSuffixes_len_le hw1) (hM idx List.mem_cons_self)
      · exact mem_allNormSuffixesAux_len_le vs rest M
          (fun j hj => hM j (List.mem_cons_of_mem _ hj)) w hw2

private theorem suffix_mem_allNormSuffixesAux : ∀ (vs : List Word) (idxs : List Nat)
    {idx : Nat} (_hidx : idx ∈ idxs) {s : Word}, s ∈ wordSuffixes (vs.getD idx []) →
    s ∈ allNormSuffixesAux vs idxs
  | _, [], _, h, _, _ => by cases h
  | vs, j :: rest, idx, hidx, s, hs => by
      simp only [List.mem_cons] at hidx
      simp only [allNormSuffixesAux, mem_prependSuffixes]
      rcases hidx with rfl | hrest
      · exact Or.inl hs
      · exact Or.inr (suffix_mem_allNormSuffixesAux vs rest hrest hs)

private theorem allNormSuffixesAux_len_le : ∀ (vs : List Word) (idxs : List Nat) (M : Nat),
    (∀ idx ∈ idxs, (vs.getD idx []).length ≤ M) →
    (allNormSuffixesAux vs idxs).length ≤ idxs.length * (M + 1)
  | _, [], _, _ => by simp [allNormSuffixesAux]
  | vs, idx :: rest, M, hM => by
      have h0 : (vs.getD idx []).length ≤ M := hM idx List.mem_cons_self
      have ih := allNormSuffixesAux_len_le vs rest M (fun j hj => hM j (List.mem_cons_of_mem _ hj))
      simp only [allNormSuffixesAux, prependSuffixes_length, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

/-- Every word in `allNormSuffixes P O f vs` has length `≤ maxNormVec P O f vs`. -/
theorem mem_allNormSuffixes_len_le (P : FOPProgram) (O : PredicativePathOrder P)
    (f : Fin P.numFuncs) (vs : List Word) {w : Word} (hw : w ∈ allNormSuffixes P O f vs) :
    w.length ≤ maxNormVec P O f vs := by
  apply mem_allNormSuffixesAux_len_le vs (O.normIdxs f) (maxNormVec P O f vs) _ w hw
  intro idx hidx
  obtain ⟨hi, hsafe⟩ := (O.normIdxs_wf f idx).mp hidx
  exact norm_arg_le_maxNormVec O f vs ⟨idx, hi⟩ hsafe

/-- Every suffix of a normal coordinate `vs.getD idx []` (`idx ∈ O.normIdxs f`) belongs to
`allNormSuffixes P O f vs`. -/
theorem suffix_mem_allNormSuffixes (P : FOPProgram) (O : PredicativePathOrder P)
    (f : Fin P.numFuncs) (vs : List Word) {idx : Nat} (hidx : idx ∈ O.normIdxs f)
    {s : Word} (hs : s ∈ wordSuffixes (vs.getD idx [])) :
    s ∈ allNormSuffixes P O f vs :=
  suffix_mem_allNormSuffixesAux vs (O.normIdxs f) hidx hs

/-- If `w ∈ allNormSuffixes P O f vs` and `t ∈ wordSuffixes w`, then `t ∈ allNormSuffixes P O f vs`. -/
theorem suffix_closed_allNormSuffixes (P : FOPProgram) (O : PredicativePathOrder P)
    (f : Fin P.numFuncs) (vs : List Word) :
    ∀ {w t : Word}, w ∈ allNormSuffixes P O f vs → t ∈ wordSuffixes w →
      t ∈ allNormSuffixes P O f vs := by
  have haux : ∀ (idxs : List Nat) {w t : Word},
      w ∈ allNormSuffixesAux vs idxs → t ∈ wordSuffixes w → t ∈ allNormSuffixesAux vs idxs := by
    intro idxs
    induction idxs with
    | nil => intro _ _ h; cases h
    | cons j rest ih =>
        intro w t hw ht
        simp only [allNormSuffixesAux, mem_prependSuffixes] at hw ⊢
        rcases hw with hw1 | hw2
        · exact Or.inl (wordSuffixes_trans hw1 ht)
        · exact Or.inr (ih hw2 ht)
  exact fun {w t} hw ht => haux (O.normIdxs f) hw ht

/-- Length of `allNormSuffixes P O f vs` is `≤ (O.normIdxs f).length * (maxNormVec P O f vs + 1)`. -/
theorem allNormSuffixes_len_le (P : FOPProgram) (O : PredicativePathOrder P)
    (f : Fin P.numFuncs) (vs : List Word) :
    (allNormSuffixes P O f vs).length ≤ (O.normIdxs f).length * (maxNormVec P O f vs + 1) := by
  apply allNormSuffixesAux_len_le vs (O.normIdxs f) (maxNormVec P O f vs)
  intro idx hidx
  obtain ⟨hi, hsafe⟩ := (O.normIdxs_wf f idx).mp hidx
  exact norm_arg_le_maxNormVec O f vs ⟨idx, hi⟩ hsafe

/-- Helper proving `maxNormVec P O f vs + 1 ≤ (allNormSuffixes P O f vs).length` whenever
`O.normIdxs f ≠ []`. -/
theorem maxNorm_add_one_le_allNormSuffixes_len (P : FOPProgram) (O : PredicativePathOrder P)
    (f : Fin P.numFuncs) (vs : List Word) (hne : O.normIdxs f ≠ []) :
    maxNormVec P O f vs + 1 ≤ (allNormSuffixes P O f vs).length := by
  have hex_max : ∀ (xs : List (Fin (P.arity f))) (a : Nat),
      xs.foldl (fun acc i => if O.isSafe f i then acc else max acc (vs.getD i.1 []).length) a = a ∨
      ∃ i ∈ xs, O.isSafe f i = false ∧
        (vs.getD i.1 []).length =
          xs.foldl (fun acc i => if O.isSafe f i then acc else max acc (vs.getD i.1 []).length) a := by
    intro xs
    induction xs with
    | nil => intro a; exact Or.inl rfl
    | cons j js ih =>
        intro a
        simp only [List.foldl_cons]
        cases hj : O.isSafe f j
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rcases ih (max a (vs.getD j.1 []).length) with heq | ⟨k, hk, hsk, hvk⟩
          · rw [heq]
            rcases Nat.le_total a (vs.getD j.1 []).length with hle | hge
            · rw [Nat.max_eq_right hle]
              exact Or.inr ⟨j, List.mem_cons_self, hj, rfl⟩
            · rw [Nat.max_eq_left hge]
              exact Or.inl rfl
          · exact Or.inr ⟨k, List.mem_cons_of_mem _ hk, hsk, hvk⟩
        · simp only [↓reduceIte]
          rcases ih a with heq | ⟨k, hk, hsk, hvk⟩
          · exact Or.inl heq
          · exact Or.inr ⟨k, List.mem_cons_of_mem _ hk, hsk, hvk⟩
  have hge_idx : ∀ (idxs : List Nat) (idx : Nat), idx ∈ idxs →
      (vs.getD idx []).length + 1 ≤ (allNormSuffixesAux vs idxs).length := by
    intro idxs
    induction idxs with
    | nil => intro _ h; cases h
    | cons hd tl ih =>
        intro idx hmem
        simp only [allNormSuffixesAux, prependSuffixes_length]
        rcases List.mem_cons.mp hmem with rfl | htl
        · omega
        · have := ih idx htl; omega
  rcases hex_max (List.finRange (P.arity f)) 0 with h0 | ⟨i, _, hsi, hvi⟩
  · have hM0 : maxNormVec P O f vs = 0 := h0
    rw [hM0]
    cases hid : O.normIdxs f with
    | nil => exact False.elim (hne hid)
    | cons hd tl =>
        dsimp only [allNormSuffixes]
        rw [hid, allNormSuffixesAux, prependSuffixes_length]
        omega
  · have hM : maxNormVec P O f vs = (vs.getD i.1 []).length := hvi.symm
    have hi_mem : i.1 ∈ O.normIdxs f := (O.normIdxs_wf f i.1).mpr ⟨i.2, hsi⟩
    rw [hM]
    exact hge_idx (O.normIdxs f) i.1 hi_mem

private theorem core_allNormSuffixesAux_pack {vsFn : Word → List Word}
    (hvs : CorePolyTimeFn (fun u => encodeWordList (vsFn u))) :
    ∀ idxs : List Nat,
      CorePolyTimeFn (fun u => encodeWordList (allNormSuffixesAux (vsFn u) idxs))
  | [] => core_const []
  | idx :: rest => by
      have hw : CorePolyTimeFn (fun u => (vsFn u).getD idx []) :=
        (core_nthWord idx hvs).of_eq fun u => nthWord_encodeWordList idx (vsFn u)
      exact core_prependSuffixes hw (core_allNormSuffixesAux_pack hvs rest)

/-- `[]` belongs to `allNormSuffixes P O f vs` whenever `O.normIdxs f ≠ []`. -/
theorem nil_mem_allNormSuffixes (P : FOPProgram) (O : PredicativePathOrder P)
    (f : Fin P.numFuncs) (vs : List Word) (hne : O.normIdxs f ≠ []) :
    [] ∈ allNormSuffixes P O f vs := by
  cases hid : O.normIdxs f with
  | nil => exact False.elim (hne hid)
  | cons hd _ =>
      exact suffix_mem_allNormSuffixes P O f vs (hid ▸ List.mem_cons_self) (nil_mem_wordSuffixes _)

/-- Prepend `x` to every tuple in `ts` and push onto `acc`. -/
def prependTupleElem (x : Word) (ts acc : List (List Word)) : List (List Word) :=
  ts.foldl (fun a t => (x :: t) :: a) acc

/-- Cartesian product `us × ts` (in fold order). -/
def cartesianProd (us : List Word) (ts : List (List Word)) : List (List Word) :=
  us.foldl (fun acc x => prependTupleElem x ts acc) []

/-- `k`-fold Cartesian power of word universe `us`. -/
def cartesianPow (us : List Word) : Nat → List (List Word)
  | 0 => [[]]
  | k + 1 => cartesianProd us (cartesianPow us k)

private theorem prependTupleElem_length (x : Word) (ts acc : List (List Word)) :
    (prependTupleElem x ts acc).length = ts.length + acc.length := by
  dsimp only [prependTupleElem]
  induction ts generalizing acc with
  | nil => simp
  | cons _ _ ih => simp only [List.foldl_cons, ih, List.length_cons]; omega

private theorem cartesianProd_length (us : List Word) (ts : List (List Word)) :
    (cartesianProd us ts).length = us.length * ts.length := by
  dsimp only [cartesianProd]
  have hgen : ∀ (xs : List Word) (acc : List (List Word)),
      (xs.foldl (fun a x => prependTupleElem x ts a) acc).length = xs.length * ts.length + acc.length := by
    intro xs
    induction xs with
    | nil => intro acc; simp
    | cons x xs ih =>
        intro acc
        simp only [List.foldl_cons, ih, prependTupleElem_length, List.length_cons, Nat.add_mul, Nat.one_mul]
        omega
  simpa using hgen us []

/-- Exact tuple count of `cartesianPow us k`: `us.length ^ k`. -/
@[simp] theorem cartesianPow_length (us : List Word) : ∀ k : Nat, (cartesianPow us k).length = us.length ^ k
  | 0 => rfl
  | k + 1 => by
      simp only [cartesianPow, cartesianProd_length, cartesianPow_length us k, Nat.pow_succ, Nat.mul_comm]

private theorem mem_prependTupleElem (x : Word) (ts acc : List (List Word)) (t : List Word) :
    t ∈ prependTupleElem x ts acc ↔ (∃ s ∈ ts, t = x :: s) ∨ t ∈ acc := by
  dsimp only [prependTupleElem]
  induction ts generalizing acc with
  | nil => simp
  | cons u us ih =>
      simp only [List.foldl_cons, ih, List.mem_cons]
      constructor
      · rintro (⟨s, hs, rfl⟩ | (rfl | hacc))
        · exact Or.inl ⟨s, Or.inr hs, rfl⟩
        · exact Or.inl ⟨u, Or.inl rfl, rfl⟩
        · exact Or.inr hacc
      · rintro (⟨s, rfl | hs, rfl⟩ | hacc)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl ⟨s, hs, rfl⟩
        · exact Or.inr (Or.inr hacc)

private theorem mem_cartesianProd (us : List Word) (ts : List (List Word)) (t : List Word) :
    t ∈ cartesianProd us ts ↔ ∃ x ∈ us, ∃ s ∈ ts, t = x :: s := by
  dsimp only [cartesianProd]
  have hgen : ∀ (xs : List Word) (acc : List (List Word)),
      t ∈ xs.foldl (fun a x => prependTupleElem x ts a) acc ↔
        (∃ x ∈ xs, ∃ s ∈ ts, t = x :: s) ∨ t ∈ acc := by
    intro xs
    induction xs with
    | nil => intro acc; simp
    | cons x xs ih =>
        intro acc
        simp only [List.foldl_cons, ih, mem_prependTupleElem, List.mem_cons]
        constructor
        · rintro (⟨y, hy, s, hs, rfl⟩ | ⟨s, hs, rfl⟩ | hacc)
          · exact Or.inl ⟨y, Or.inr hy, s, hs, rfl⟩
          · exact Or.inl ⟨x, Or.inl rfl, s, hs, rfl⟩
          · exact Or.inr hacc
        · rintro (⟨y, rfl | hy, s, hs, rfl⟩ | hacc)
          · exact Or.inr (Or.inl ⟨s, hs, rfl⟩)
          · exact Or.inl ⟨y, hy, s, hs, rfl⟩
          · exact Or.inr (Or.inr hacc)
  simpa using hgen us []

/-- Exact membership characterization of `cartesianPow us k`. -/
theorem mem_cartesianPow (us : List Word) :
    ∀ (k : Nat) (t : List Word), t ∈ cartesianPow us k ↔ t.length = k ∧ ∀ w ∈ t, w ∈ us
  | 0, t => by
      simp only [cartesianPow, List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨rfl, fun _ h => by cases h⟩
      · rintro ⟨hlen, _⟩; exact List.eq_nil_of_length_eq_zero hlen
  | k + 1, t => by
      simp only [cartesianPow, mem_cartesianProd, mem_cartesianPow us k]
      constructor
      · rintro ⟨x, hx, s, ⟨hslen, hs_mem⟩, rfl⟩
        refine ⟨by simp [hslen], fun w hw => ?_⟩
        rcases List.mem_cons.mp hw with rfl | hmem
        · exact hx
        · exact hs_mem w hmem
      · rintro ⟨htlen, ht_mem⟩
        cases t with
        | nil => simp at htlen
        | cons x s =>
            exact ⟨x, ht_mem x List.mem_cons_self, s,
              ⟨by simp at htlen; exact htlen, fun w hw => ht_mem w (List.mem_cons_of_mem _ hw)⟩, rfl⟩

private theorem encodeWordList_map_prependTupleElem (x : Word) (ts acc : List (List Word)) :
    encodeWordList ((prependTupleElem x ts acc).map encodeWordList) =
      (ts.map encodeWordList).foldl (fun a tEnc => pairWord (pairWord x tEnc) a)
        (encodeWordList (acc.map encodeWordList)) := by
  dsimp only [prependTupleElem]
  induction ts generalizing acc with
  | nil => rfl
  | cons s ss ih =>
      simp only [List.foldl_cons, List.map_cons]
      exact ih ((x :: s) :: acc)

private theorem encodeWordList_map_cartesianProd (us : List Word) (ts : List (List Word)) :
    encodeWordList ((cartesianProd us ts).map encodeWordList) =
      us.foldl (fun accEnc x =>
        (ts.map encodeWordList).foldl (fun a tEnc => pairWord (pairWord x tEnc) a) accEnc) [] := by
  dsimp only [cartesianProd]
  have hgen : ∀ (xs : List Word) (acc : List (List Word)),
      encodeWordList ((xs.foldl (fun a x => prependTupleElem x ts a) acc).map encodeWordList) =
        xs.foldl (fun accEnc x =>
          (ts.map encodeWordList).foldl (fun a tEnc => pairWord (pairWord x tEnc) a) accEnc)
          (encodeWordList (acc.map encodeWordList)) := by
    intro xs
    induction xs with
    | nil => intro _; rfl
    | cons x xs ih =>
        intro acc
        simp only [List.foldl_cons, ← encodeWordList_map_prependTupleElem]
        exact ih (prependTupleElem x ts acc)
  simpa [encodeWordList] using hgen us []

private theorem core_cartesianProd_fold {usFn : Word → List Word} {tsFn : Word → List (List Word)}
    (hus : CorePolyTimeFn (fun u => encodeWordList (usFn u)))
    (hts : CorePolyTimeFn (fun u => encodeWordList ((tsFn u).map encodeWordList)))
    (cu du ct dt cM dM : Nat)
    (_hcu : 1 ≤ cu) (_hct : 1 ≤ ct) (hcM : 1 ≤ cM) (hdM : 1 ≤ dM)
    (hu_len : ∀ u, (usFn u).length ≤ cu * (u.length + 1) ^ du)
    (ht_len : ∀ u, (tsFn u).length ≤ ct * (u.length + 1) ^ dt)
    (hmem_u : ∀ u w, w ∈ usFn u → w.length ≤ cM * (u.length + 1) ^ dM)
    (hmem_t : ∀ u t, t ∈ tsFn u → (encodeWordList t).length ≤ cM * (u.length + 1) ^ dM) :
    CorePolyTimeFn (fun u => encodeWordList ((cartesianProd (usFn u) (tsFn u)).map encodeWordList)) := by
  let stepInner (x : Word) (ts : List (List Word)) (acc0 : Word) : Word :=
    (ts.map encodeWordList).foldl (fun a tEnc => pairWord (pairWord x tEnc) a) acc0
  have hinner : CorePolyTimeFn (fun z =>
      stepInner (fstWord z) (tsFn (fstWord (sndWord z))) (sndWord (sndWord z))) := by
    let xsFn : Word → List Word := fun z => (tsFn (fstWord (sndWord z))).map encodeWordList
    let initFn : Word → Word := fun z => sndWord (sndWord z)
    let elemStep : Word → Word → Word → Word := fun tEnc a z => pairWord (pairWord (fstWord z) tEnc) a
    have hxs_c : CorePolyTimeFn (fun z => encodeWordList (xsFn z)) :=
      core_comp hts (core_fst_of core_snd)
    have hinit_c : CorePolyTimeFn initFn := core_snd_of core_snd
    have helem_c : CorePolyTimeFn (fun p => elemStep (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
      core_pair (core_pair (core_fst_of (core_snd_of core_snd)) core_fst) (core_fst_of core_snd)
    let P : Word → Nat → Word → Prop := fun z k acc =>
      acc.length ≤ (sndWord (sndWord z)).length + k * (6 * cM * (z.length + 1) ^ dM + 3)
    have hPbd : ∀ z k acc, k ≤ (xsFn z).length → P z k acc →
        acc.length ≤ ((6 * cM + 3) * ct + 1) * (z.length + 1) ^ (dt + dM + 1) := by
      intro z k acc hk hP
      have h1 : 1 ≤ z.length + 1 := Nat.succ_pos _
      have hz_u : (fstWord (sndWord z)).length ≤ z.length :=
        Nat.le_trans (fstWord_length_le _) (sndWord_length_le _)
      have hz_init : (sndWord (sndWord z)).length ≤ z.length :=
        Nat.le_trans (sndWord_length_le _) (sndWord_length_le _)
      have hk_ts : k ≤ ct * (z.length + 1) ^ dt := by
        have ht1 := ht_len (fstWord (sndWord z))
        have hpow : ((fstWord (sndWord z)).length + 1) ^ dt ≤ (z.length + 1) ^ dt :=
          Nat.pow_le_pow_left (by omega) dt
        have hm := Nat.mul_le_mul_left ct hpow
        have hxl : (xsFn z).length = (tsFn (fstWord (sndWord z))).length := by simp [xsFn]
        omega
      have hpow1 : 1 ≤ (z.length + 1) ^ dM := Nat.pow_pos h1
      have hstep1 : 6 * cM * (z.length + 1) ^ dM + 3 ≤ (6 * cM + 3) * (z.length + 1) ^ dM := by
        have h3 : 3 ≤ 3 * (z.length + 1) ^ dM := Nat.le_mul_of_pos_right 3 hpow1
        have h6 : 6 * cM * (z.length + 1) ^ dM + 3 * (z.length + 1) ^ dM =
            (6 * cM + 3) * (z.length + 1) ^ dM := by ring
        omega
      have hk_mul : k * (6 * cM * (z.length + 1) ^ dM + 3) ≤
          ((6 * cM + 3) * ct) * (z.length + 1) ^ (dt + dM + 1) := by
        have hle1 := Nat.mul_le_mul hk_ts hstep1
        have hpow_le : (z.length + 1) ^ (dt + dM) ≤ (z.length + 1) ^ (dt + dM + 1) :=
          Nat.pow_le_pow_right h1 (Nat.le_succ _)
        calc k * (6 * cM * (z.length + 1) ^ dM + 3)
            ≤ (ct * (z.length + 1) ^ dt) * ((6 * cM + 3) * (z.length + 1) ^ dM) := hle1
          _ = ((6 * cM + 3) * ct) * ((z.length + 1) ^ dt * (z.length + 1) ^ dM) := by ring
          _ = ((6 * cM + 3) * ct) * (z.length + 1) ^ (dt + dM) := by rw [← Nat.pow_add]
          _ ≤ ((6 * cM + 3) * ct) * (z.length + 1) ^ (dt + dM + 1) := Nat.mul_le_mul_left _ hpow_le
      have hpow_z : z.length + 1 ≤ (z.length + 1) ^ (dt + dM + 1) := by
        calc z.length + 1 = (z.length + 1) ^ 1 := (Nat.pow_one _).symm
          _ ≤ (z.length + 1) ^ (dt + dM + 1) := Nat.pow_le_pow_right h1 (by omega)
      have he_tot : ((6 * cM + 3) * ct + 1) * (z.length + 1) ^ (dt + dM + 1) =
          ((6 * cM + 3) * ct) * (z.length + 1) ^ (dt + dM + 1) + (z.length + 1) ^ (dt + dM + 1) := by ring
      omega
    have hPstep : ∀ z k tEnc acc, k < (xsFn z).length → tEnc ∈ xsFn z → P z k acc →
        P z (k + 1) (elemStep tEnc acc z) := by
      intro z k tEnc acc _ ht_mem hP
      simp only [xsFn, List.mem_map] at ht_mem
      rcases ht_mem with ⟨t, ht_in, rfl⟩
      have hxt : (fstWord z).length ≤ z.length := fstWord_length_le z
      have hxu : (fstWord (sndWord z)).length ≤ z.length :=
        Nat.le_trans (fstWord_length_le _) (sndWord_length_le _)
      have hte : (encodeWordList t).length ≤ cM * (z.length + 1) ^ dM := by
        have h1 := hmem_t (fstWord (sndWord z)) t ht_in
        have hpow : ((fstWord (sndWord z)).length + 1) ^ dM ≤ (z.length + 1) ^ dM :=
          Nat.pow_le_pow_left (by omega) dM
        exact Nat.le_trans h1 (Nat.mul_le_mul_left _ hpow)
      have hxz : (fstWord z).length ≤ cM * (z.length + 1) ^ dM := by
        have hz_le : z.length ≤ (z.length + 1) ^ dM := by
          have : z.length + 1 ≤ (z.length + 1) ^ dM := by
            calc z.length + 1 = (z.length + 1) ^ 1 := (Nat.pow_one _).symm
              _ ≤ (z.length + 1) ^ dM := Nat.pow_le_pow_right (Nat.succ_pos _) hdM
          omega
        exact Nat.le_trans hxt (Nat.le_trans hz_le (Nat.le_mul_of_pos_left _ hcM))
      dsimp only [P, elemStep] at hP ⊢
      rw [pairWord_length, pairWord_length, Nat.add_mul, Nat.one_mul]
      have h42 : 4 * (fstWord z).length + 2 * (encodeWordList t).length ≤ 6 * cM * (z.length + 1) ^ dM := by
        have h4 : 4 * (fstWord z).length ≤ 4 * (cM * (z.length + 1) ^ dM) := Nat.mul_le_mul_left 4 hxz
        have h2 : 2 * (encodeWordList t).length ≤ 2 * (cM * (z.length + 1) ^ dM) := Nat.mul_le_mul_left 2 hte
        have he6 : 4 * (cM * (z.length + 1) ^ dM) + 2 * (cM * (z.length + 1) ^ dM) =
            6 * cM * (z.length + 1) ^ dM := by ring
        omega
      omega
    exact core_foldWordList hxs_c hinit_c helem_c P ((6 * cM + 3) * ct + 1) (dt + dM + 1)
      (fun _ => by simp [P]) hPbd hPstep
  have houter : CorePolyTimeFn (fun u =>
      (usFn u).foldl (fun accEnc x => stepInner x (tsFn u) accEnc) []) := by
    let elemOut : Word → Word → Word → Word := fun x acc u => stepInner x (tsFn u) acc
    have helem_out : CorePolyTimeFn (fun p =>
        elemOut (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
      (core_comp hinner (core_pair core_fst (core_pair (core_snd_of core_snd) (core_fst_of core_snd)))).of_eq
        fun p => by simp only [elemOut, fstWord_pairWord, sndWord_pairWord]
    let Pout : Word → Nat → Word → Prop := fun u k acc =>
      acc.length ≤ k * (ct * (u.length + 1) ^ dt * (6 * cM * (u.length + 1) ^ dM + 3))
    have hPout_bd : ∀ u k acc, k ≤ (usFn u).length → Pout u k acc →
        acc.length ≤ cu * ct * (6 * cM + 3) * (u.length + 1) ^ (du + dt + dM) := by
      intro u k acc hk hP
      have h1 : 1 ≤ u.length + 1 := Nat.succ_pos _
      have hpow1 : 1 ≤ (u.length + 1) ^ dM := Nat.pow_pos h1
      have hku : k ≤ cu * (u.length + 1) ^ du := Nat.le_trans hk (hu_len u)
      have h63 : 6 * cM * (u.length + 1) ^ dM + 3 ≤ (6 * cM + 3) * (u.length + 1) ^ dM := by
        have h3 : 3 ≤ 3 * (u.length + 1) ^ dM := Nat.le_mul_of_pos_right 3 hpow1
        have h6 : 6 * cM * (u.length + 1) ^ dM + 3 * (u.length + 1) ^ dM =
            (6 * cM + 3) * (u.length + 1) ^ dM := by ring
        omega
      have hprod : k * (ct * (u.length + 1) ^ dt * (6 * cM * (u.length + 1) ^ dM + 3)) ≤
          cu * ct * (6 * cM + 3) * (u.length + 1) ^ (du + dt + dM) := by
        have hm := Nat.mul_le_mul hku (Nat.mul_le_mul_left (ct * (u.length + 1) ^ dt) h63)
        calc k * (ct * (u.length + 1) ^ dt * (6 * cM * (u.length + 1) ^ dM + 3))
            ≤ (cu * (u.length + 1) ^ du) * (ct * (u.length + 1) ^ dt * ((6 * cM + 3) * (u.length + 1) ^ dM)) := hm
          _ = cu * ct * (6 * cM + 3) * ((u.length + 1) ^ du * (u.length + 1) ^ dt * (u.length + 1) ^ dM) := by ring
          _ = cu * ct * (6 * cM + 3) * (u.length + 1) ^ (du + dt + dM) := by
              rw [← Nat.pow_add, ← Nat.pow_add]
      exact Nat.le_trans hP hprod
    have hPout_step : ∀ u k x acc, k < (usFn u).length → x ∈ usFn u → Pout u k acc →
        Pout u (k + 1) (elemOut x acc u) := by
      intro u k x acc _ hx_mem hP
      have hx_bd : x.length ≤ cM * (u.length + 1) ^ dM := hmem_u u x hx_mem
      have hinner_bd : ∀ (ts : List (List Word)) (a0 : Word),
          (∀ t ∈ ts, (encodeWordList t).length ≤ cM * (u.length + 1) ^ dM) →
          (stepInner x ts a0).length ≤ a0.length + ts.length * (6 * cM * (u.length + 1) ^ dM + 3) := by
        intro ts
        induction ts with
        | nil => intro a0 _; simp [stepInner]
        | cons t ts ih =>
            intro a0 hts_m
            have ht0 := hts_m t List.mem_cons_self
            have h1 := ih (pairWord (pairWord x (encodeWordList t)) a0)
              (fun s hs => hts_m s (List.mem_cons_of_mem _ hs))
            dsimp only [stepInner] at h1 ⊢
            rw [List.map_cons, List.foldl_cons]
            rw [pairWord_length, pairWord_length] at h1
            simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
            have h42 : 4 * x.length + 2 * (encodeWordList t).length ≤ 6 * cM * (u.length + 1) ^ dM := by
              have h4 := Nat.mul_le_mul_left 4 hx_bd
              have h2 := Nat.mul_le_mul_left 2 ht0
              have he6 : 4 * (cM * (u.length + 1) ^ dM) + 2 * (cM * (u.length + 1) ^ dM) =
                  6 * cM * (u.length + 1) ^ dM := by ring
              omega
            omega
      have hlen_step := hinner_bd (tsFn u) acc (hmem_t u)
      have hts_len := ht_len u
      dsimp only [Pout, elemOut] at hP ⊢
      have hmul_ts : (tsFn u).length * (6 * cM * (u.length + 1) ^ dM + 3) ≤
          ct * (u.length + 1) ^ dt * (6 * cM * (u.length + 1) ^ dM + 3) :=
        Nat.mul_le_mul_right _ hts_len
      rw [Nat.add_mul, Nat.one_mul]
      omega
    exact core_foldWordList hus (core_const []) helem_out Pout
      (cu * ct * (6 * cM + 3)) (du + dt + dM) (fun _ => by simp [Pout]) hPout_bd hPout_step
  exact houter.of_eq fun u => (encodeWordList_map_cartesianProd (usFn u) (tsFn u)).symm

private theorem core_cartesianPow_pack {usFn : Word → List Word}
    (hus : CorePolyTimeFn (fun u => encodeWordList (usFn u)))
    (cu du cM dM : Nat) (hcu : 1 ≤ cu) (hcM : 1 ≤ cM) (hdM : 1 ≤ dM)
    (hu_len : ∀ u, (usFn u).length ≤ cu * (u.length + 1) ^ du)
    (hmem_u : ∀ u w, w ∈ usFn u → w.length ≤ cM * (u.length + 1) ^ dM) :
    ∀ k : Nat, CorePolyTimeFn (fun u => encodeWordList ((cartesianPow (usFn u) k).map encodeWordList))
  | 0 => core_const [false]
  | k + 1 => by
      have ih := core_cartesianPow_pack hus cu du cM dM hcu hcM hdM hu_len hmem_u k
      have hk_len : ∀ u, (cartesianPow (usFn u) k).length ≤ cu ^ k * (u.length + 1) ^ (k * du) := by
        intro u
        rw [cartesianPow_length]
        calc (usFn u).length ^ k ≤ (cu * (u.length + 1) ^ du) ^ k := Nat.pow_le_pow_left (hu_len u) k
          _ = cu ^ k * ((u.length + 1) ^ du) ^ k := Nat.mul_pow _ _ _
          _ = cu ^ k * (u.length + 1) ^ (du * k) := by rw [← Nat.pow_mul]
          _ = cu ^ k * (u.length + 1) ^ (k * du) := by rw [Nat.mul_comm du k]
      have hk_mem : ∀ u t, t ∈ cartesianPow (usFn u) k →
          (encodeWordList t).length ≤ (3 * k + 1) * cM * (u.length + 1) ^ dM := by
        intro u t ht
        obtain ⟨ht_len, ht_in⟩ := (mem_cartesianPow (usFn u) k t).mp ht
        have hbd := encodeWordList_len_le_of_bounds t (cM * (u.length + 1) ^ dM)
          (fun w hw => hmem_u u w (ht_in w hw))
        have h1 : 1 ≤ cM * (u.length + 1) ^ dM := Nat.mul_pos hcM (Nat.pow_pos (Nat.succ_pos _))
        have h21 : 2 * (cM * (u.length + 1) ^ dM) + 1 ≤ 3 * (cM * (u.length + 1) ^ dM) := by omega
        calc (encodeWordList t).length ≤ t.length * (2 * (cM * (u.length + 1) ^ dM) + 1) := hbd
          _ ≤ k * (3 * (cM * (u.length + 1) ^ dM)) := by
              rw [ht_len]; exact Nat.mul_le_mul_left k h21
          _ = (3 * k) * cM * (u.length + 1) ^ dM := by ring
          _ ≤ (3 * k + 1) * cM * (u.length + 1) ^ dM := by
              apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_right; omega
      have hcM' : 1 ≤ (3 * k + 1) * cM := Nat.mul_pos (Nat.succ_pos _) hcM
      have hcu_pow : 1 ≤ cu ^ k := Nat.pow_pos hcu
      have hmem_u' : ∀ u w, w ∈ usFn u → w.length ≤ (3 * k + 1) * cM * (u.length + 1) ^ dM := by
        intro u w hw
        have h0 := hmem_u u w hw
        have hk1 : cM ≤ (3 * k + 1) * cM := Nat.le_mul_of_pos_left cM (Nat.succ_pos _)
        exact Nat.le_trans h0 (Nat.mul_le_mul_right _ hk1)
      exact core_cartesianProd_fold hus ih cu du (cu ^ k) (k * du) ((3 * k + 1) * cM) dM
        hcu hcu_pow hcM' hdM hu_len hk_len hmem_u' hk_mem

/-- Single-step word-encoded association-list lookup for `lookupMemo`. -/
private def lookupMemoStep (_b : Bool) (st key : Word) : Word :=
  let rem := fstWord st
  let found := sndWord st
  if rem.isEmpty then st
  else if found.isEmpty then
    let entry := fstWord rem
    if key == fstWord entry then pairWord (sndWord rem) (sndWord entry)
    else pairWord (sndWord rem) []
  else pairWord (sndWord rem) found

/-- Lookup `key` in a `pairWord key val` encoded association list `memo`, returning `[]` if absent. -/
def lookupMemo (memo key : Word) : Word :=
  sndWord (memo.foldl (fun st b => lookupMemoStep b st key) (pairWord memo []))

private theorem lookupMemoStep_len_inv (memo key : Word) (b : Bool) (st : Word)
    (h1 : (fstWord st).length ≤ memo.length) (h2 : (sndWord st).length ≤ memo.length) :
    (fstWord (lookupMemoStep b st key)).length ≤ memo.length ∧
    (sndWord (lookupMemoStep b st key)).length ≤ memo.length := by
  dsimp only [lookupMemoStep]
  split_ifs with hr hf heq
  · exact ⟨h1, h2⟩
  · have hrem_snd : (sndWord (fstWord st)).length ≤ memo.length :=
      Nat.le_trans (sndWord_length_le _) h1
    have hrem_fst : (fstWord (fstWord st)).length ≤ memo.length :=
      Nat.le_trans (fstWord_length_le _) h1
    have hent_snd : (sndWord (fstWord (fstWord st))).length ≤ memo.length :=
      Nat.le_trans (sndWord_length_le _) hrem_fst
    simp only [fstWord_pairWord, sndWord_pairWord]
    exact ⟨hrem_snd, hent_snd⟩
  · simp only [fstWord_pairWord, sndWord_pairWord, List.length_nil, Nat.zero_le, and_true]
    exact Nat.le_trans (sndWord_length_le _) h1
  · simp only [fstWord_pairWord, sndWord_pairWord]
    exact ⟨Nat.le_trans (sndWord_length_le _) h1, h2⟩

/-- For ANY `memo key : Word` (even malformed), `(lookupMemo memo key).length ≤ memo.length`. -/
theorem lookupMemo_length_le (memo key : Word) : (lookupMemo memo key).length ≤ memo.length := by
  have hgen : ∀ (xs : Word) (st : Word),
      (fstWord st).length ≤ memo.length → (sndWord st).length ≤ memo.length →
      (fstWord (xs.foldl (fun a b => lookupMemoStep b a key) st)).length ≤ memo.length ∧
      (sndWord (xs.foldl (fun a b => lookupMemoStep b a key) st)).length ≤ memo.length := by
    intro xs
    induction xs with
    | nil => intro st h1 h2; exact ⟨h1, h2⟩
    | cons b bs ih =>
        intro st h1 h2
        have hstep := lookupMemoStep_len_inv memo key b st h1 h2
        exact ih _ hstep.1 hstep.2
  dsimp only [lookupMemo]
  exact (hgen memo (pairWord memo []) (by simp [fstWord_pairWord]) (by simp [sndWord_pairWord])).2

private theorem lookupMemoStep_snd_of_found (key v : Word) (hv : v ≠ []) :
    ∀ (xs rem : Word), sndWord (xs.foldl (fun st b => lookupMemoStep b st key) (pairWord rem v)) = v
  | [], rem => sndWord_pairWord rem v
  | b :: bs, rem => by
      have hne : v.isEmpty = false := by
        cases v with
        | nil => exact False.elim (hv rfl)
        | cons _ _ => rfl
      have hstep : lookupMemoStep b (pairWord rem v) key =
          if rem.isEmpty then pairWord rem v else pairWord (sndWord rem) v := by
        dsimp only [lookupMemoStep]
        rw [fstWord_pairWord, sndWord_pairWord]
        cases hr : rem.isEmpty
        · simp [hne]
        · rfl
      dsimp only [List.foldl_cons]
      rw [hstep]
      split_ifs
      · exact lookupMemoStep_snd_of_found key v hv bs rem
      · exact lookupMemoStep_snd_of_found key v hv bs (sndWord rem)

private theorem lookupMemo_foldl_encode_eq (key : Word) :
    ∀ (entries : List (Word × Word)) (clk : Word),
      (∀ p ∈ entries, p.2 ≠ []) →
      (encodeWordList (entries.map fun p => pairWord p.1 p.2)).length ≤ clk.length →
      sndWord (clk.foldl (fun st b => lookupMemoStep b st key)
        (pairWord (encodeWordList (entries.map fun p => pairWord p.1 p.2)) [])) =
      match entries.find? (fun p => key == p.1) with
      | none => []
      | some p => p.2
  | [], clk, _, _ => by
      have hidle : ∀ (xs : Word),
          sndWord (xs.foldl (fun st b => lookupMemoStep b st key) (pairWord [] [])) = [] := by
        intro xs
        induction xs with
        | nil => rfl
        | cons b bs ih =>
            simp only [List.foldl_cons, lookupMemoStep, fstWord_pairWord, List.isEmpty_nil, ↓reduceIte]
            exact ih
      simpa [encodeWordList] using hidle clk
  | (k, v) :: rest, clk, hne, hlen => by
      cases clk with
      | nil =>
          simp only [List.map_cons, encodeWordList, pairWord_length, List.length_nil] at hlen
          omega
      | cons b bs =>
          have hne_rem := pairWord_isEmpty_false_dp (pairWord k v)
            (encodeWordList (rest.map fun p => pairWord p.1 p.2))
          have hv_ne : v ≠ [] := hne (k, v) List.mem_cons_self
          dsimp only [List.foldl_cons]
          cases hkeq : key == k with
          | true =>
              have hst1 : lookupMemoStep b
                  (pairWord (encodeWordList (((k, v) :: rest).map fun p => pairWord p.1 p.2)) []) key =
                  pairWord (encodeWordList (rest.map fun p => pairWord p.1 p.2)) v := by
                simp only [List.map_cons, encodeWordList, lookupMemoStep, fstWord_pairWord, sndWord_pairWord,
                  hne_rem, Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil, hkeq]
              have hrhs : (match List.find? (fun p => key == p.1) ((k, v) :: rest) with
                  | none => [] | some p => p.2) = v := by
                simp only [List.find?_cons, hkeq]
              rw [hst1, hrhs]
              have hfin := lookupMemoStep_snd_of_found key v hv_ne bs
                (encodeWordList (rest.map fun p => pairWord p.1 p.2))
              exact hfin
          | false =>
              have hst0 : lookupMemoStep b
                  (pairWord (encodeWordList (((k, v) :: rest).map fun p => pairWord p.1 p.2)) []) key =
                  pairWord (encodeWordList (rest.map fun p => pairWord p.1 p.2)) [] := by
                simp only [List.map_cons, encodeWordList, lookupMemoStep, fstWord_pairWord, sndWord_pairWord,
                  hne_rem, Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil, hkeq, Bool.false_eq_true]
              have hrhs : (match List.find? (fun p => key == p.1) ((k, v) :: rest) with
                  | none => [] | some p => p.2) =
                  (match List.find? (fun p => key == p.1) rest with | none => [] | some p => p.2) := by
                simp only [List.find?_cons, hkeq]
              rw [hst0, hrhs]
              have hlen' : (encodeWordList (rest.map fun p => pairWord p.1 p.2)).length ≤ bs.length := by
                have hmap : encodeWordList (((k, v) :: rest).map fun p => pairWord p.1 p.2) =
                    pairWord (pairWord k v) (encodeWordList (rest.map fun p => pairWord p.1 p.2)) := rfl
                rw [hmap, pairWord_length] at hlen
                simp only [List.length_cons] at hlen
                omega
              have hrec := lookupMemo_foldl_encode_eq key rest bs
                (fun p hp => hne p (List.mem_cons_of_mem _ hp)) hlen'
              exact hrec

/-- Exact association-list lookup specification for `lookupMemo` when all values are nonempty. -/
theorem lookupMemo_encode_eq (entries : List (Word × Word)) (key : Word)
    (hne : ∀ p ∈ entries, p.2 ≠ []) :
    lookupMemo (encodeWordList (entries.map fun p => pairWord p.1 p.2)) key =
      match entries.find? (fun p => key == p.1) with
      | none => []
      | some p => p.2 :=
  lookupMemo_foldl_encode_eq key entries _ hne (Nat.le_refl _)

/-- `lookupMemo` lies in `CorePolyTimeFn` over `pairWord memo key`. -/
theorem core_lookupMemo : CorePolyTimeFn (fun p => lookupMemo (fstWord p) (sndWord p)) := by
  let stepFn : Bool → Word → Word → Word := fun b st u => lookupMemoStep b st (sndWord u)
  have hst : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
  have hrem := core_fst_of hst
  have hfound := core_snd_of hst
  have hkey : CorePolyTimeFn (fun p : Word => sndWord (sndWord (sndWord p))) :=
    core_snd_of (core_snd_of core_snd)
  have hent := core_fst_of hrem
  have heq : CorePolyTimeFn (fun p =>
      [sndWord (sndWord (sndWord p)) == fstWord (fstWord (fstWord (fstWord (sndWord p))))]) :=
    core_eq hkey (core_fst_of hent)
  have hbranch := core_ite (core_isNil_of hrem) hst
    (core_ite (core_isNil_of hfound)
      (core_ite heq (core_pair (core_snd_of hrem) (core_snd_of hent))
        (core_pair (core_snd_of hrem) (core_const [])))
      (core_pair (core_snd_of hrem) hfound))
  have hstep : CorePolyTimeFn (fun p =>
      stepFn ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    refine hbranch.of_eq fun p => ?_
    dsimp only [stepFn, lookupMemoStep]
    have hb1 : ([true].head? == some true) = true := rfl
    have hb0 : ([false].head? == some true) = false := rfl
    cases hr : (fstWord (fstWord (sndWord p))).isEmpty with
    | true => simp only [hb1, ↓reduceIte]
    | false =>
        cases hf : (sndWord (fstWord (sndWord p))).isEmpty with
        | false => simp only [hb0, Bool.false_eq_true, ↓reduceIte]
        | true =>
            cases hq : (sndWord (sndWord (sndWord p)) == fstWord (fstWord (fstWord (fstWord (sndWord p))))) with
            | true => simp only [hb1, hb0, Bool.false_eq_true, ↓reduceIte]
            | false => simp only [hb1, hb0, Bool.false_eq_true, ↓reduceIte]
  let P : Word → Word → Prop := fun u st =>
    ∃ a b : Word, st = pairWord a b ∧ a.length ≤ (fstWord u).length ∧ b.length ≤ (fstWord u).length
  have hloop := core_loopBits_bounded core_fst (core_pair core_fst (core_const [])) hstep P 3 1
    (fun u => ⟨fstWord u, [], rfl, Nat.le_refl _, Nat.zero_le _⟩)
    (fun u b st ⟨a, c, hst_eq, h1, h2⟩ => by
      subst hst_eq
      have hu_f : (fstWord u).length ≤ u.length := fstWord_length_le u
      have hpw := pairWord_length a c
      have hst_len : (pairWord a c).length ≤ 3 * (u.length + 1) ^ 1 := by
        rw [hpw, Nat.pow_one]; omega
      refine ⟨hst_len, ?_⟩
      have hsnd_a : (sndWord a).length ≤ (fstWord u).length :=
        Nat.le_trans (sndWord_length_le a) h1
      have hsnd_fa : (sndWord (fstWord a)).length ≤ (fstWord u).length :=
        Nat.le_trans (sndWord_length_le _) (Nat.le_trans (fstWord_length_le a) h1)
      dsimp only [stepFn, lookupMemoStep]
      rw [fstWord_pairWord, sndWord_pairWord]
      split_ifs
      · exact ⟨a, c, rfl, h1, h2⟩
      · exact ⟨sndWord a, sndWord (fstWord a), rfl, hsnd_a, hsnd_fa⟩
      · exact ⟨sndWord a, [], rfl, hsnd_a, Nat.zero_le _⟩
      · exact ⟨sndWord a, c, rfl, hsnd_a, h2⟩)
  exact (core_snd_of hloop).of_eq fun p => rfl

/-- Merge invariant safe coordinates from `vs0` with normal coordinates from `key`. -/
def mergeNormSafe (P : FOPProgram) (O : PredicativePathOrder P) (f : Fin P.numFuncs)
    (vs0 key : List Word) : List Word :=
  (List.finRange (P.arity f)).map fun j =>
    if O.isSafe f j then vs0.getD j.1 [] else key.getD ((O.normIdxs f).idxOf j.1) []

/-- Word-packed auxiliary builder for `mergeArgsPack`. -/
def mergeArgsPackAux (P : FOPProgram) (O : PredicativePathOrder P) (f : Fin P.numFuncs)
    (vs0Pack keyEnc : Word) : List (Fin (P.arity f)) → Word
  | [] => []
  | j :: js =>
      let w := if O.isSafe f j then nthWord j.1 vs0Pack
               else nthWord ((O.normIdxs f).idxOf j.1) keyEnc
      pairWord w (mergeArgsPackAux P O f vs0Pack keyEnc js)

/-- Word-packed version of `mergeNormSafe`. -/
def mergeArgsPack (P : FOPProgram) (O : PredicativePathOrder P) (f : Fin P.numFuncs)
    (vs0Pack keyEnc : Word) : Word :=
  mergeArgsPackAux P O f vs0Pack keyEnc (List.finRange (P.arity f))

private theorem mergeArgsPackAux_eq (P : FOPProgram) (O : PredicativePathOrder P)
    (f : Fin P.numFuncs) (vs0 key : List Word) :
    ∀ js : List (Fin (P.arity f)),
      mergeArgsPackAux P O f (encodeWordList vs0) (encodeWordList key) js =
      encodeWordList (js.map fun j =>
        if O.isSafe f j then vs0.getD j.1 [] else key.getD ((O.normIdxs f).idxOf j.1) [])
  | [] => rfl
  | j :: js => by
      dsimp only [mergeArgsPackAux, List.map_cons, encodeWordList]
      rw [mergeArgsPackAux_eq P O f vs0 key js]
      cases hj : O.isSafe f j
      · simp [hj, nthWord_encodeWordList, encodeWordList]
      · simp [hj, nthWord_encodeWordList, encodeWordList]

/-- `mergeArgsPack` encodes `mergeNormSafe` verbatim. -/
theorem mergeArgsPack_eq (P : FOPProgram) (O : PredicativePathOrder P) (f : Fin P.numFuncs)
    (vs0 key : List Word) :
    mergeArgsPack P O f (encodeWordList vs0) (encodeWordList key) =
      encodeWordList (mergeNormSafe P O f vs0 key) :=
  mergeArgsPackAux_eq P O f vs0 key (List.finRange (P.arity f))

private theorem core_mergeArgsPackAux (P : FOPProgram) (O : PredicativePathOrder P)
    (f : Fin P.numFuncs) {vs0Fn keyFn : Word → Word} (h0 : CorePolyTimeFn vs0Fn)
    (hk : CorePolyTimeFn keyFn) :
    ∀ js : List (Fin (P.arity f)),
      CorePolyTimeFn (fun u => mergeArgsPackAux P O f (vs0Fn u) (keyFn u) js)
  | [] => core_const []
  | j :: js => by
      have hw : CorePolyTimeFn (fun u =>
          if O.isSafe f j then nthWord j.1 (vs0Fn u)
          else nthWord ((O.normIdxs f).idxOf j.1) (keyFn u)) := by
        cases O.isSafe f j
        · exact core_nthWord ((O.normIdxs f).idxOf j.1) hk
        · exact core_nthWord j.1 h0
      exact core_pair hw (core_mergeArgsPackAux P O f h0 hk js)

/-- `mergeArgsPack` lies in `CorePolyTimeFn` under `CorePolyTimeFn` inputs. -/
theorem core_mergeArgsPack (P : FOPProgram) (O : PredicativePathOrder P) (f : Fin P.numFuncs)
    {vs0Fn keyFn : Word → Word} (h0 : CorePolyTimeFn vs0Fn) (hk : CorePolyTimeFn keyFn) :
    CorePolyTimeFn (fun u => mergeArgsPack P O f (vs0Fn u) (keyFn u)) :=
  core_mergeArgsPackAux P O f h0 hk (List.finRange (P.arity f))

private theorem list_getD_eq_getElem_of_lt {α : Type} [Inhabited α] :
    ∀ (xs : List α) {i : Nat} (hi : i < xs.length), xs.getD i default = xs[i]
  | _ :: _, 0, _ => rfl
  | _ :: xs, i + 1, hi => list_getD_eq_getElem_of_lt xs (i := i) (Nat.lt_of_succ_lt_succ hi)

private theorem finRange_map_getD {α : Type} [Inhabited α] (n : Nat) (g : Fin n → α)
    (k : Fin n) : ((List.finRange n).map g).getD k.1 default = g k := by
  have hlt : k.1 < ((List.finRange n).map g).length := by simp [k.2]
  rw [list_getD_eq_getElem_of_lt _ hlt, List.getElem_map, List.getElem_finRange]
  exact congrArg g (Fin.ext rfl)

/-- Length of `mergeNormSafe P O f vs0 key` equals `P.arity f`. -/
@[simp] theorem mergeNormSafe_length (P : FOPProgram) (O : PredicativePathOrder P)
    (f : Fin P.numFuncs) (vs0 key : List Word) :
    (mergeNormSafe P O f vs0 key).length = P.arity f := by
  simp [mergeNormSafe]

/-- Safe coordinates of `mergeNormSafe` match `vs0`. -/
theorem mergeNormSafe_safe (P : FOPProgram) (O : PredicativePathOrder P)
    (f : Fin P.numFuncs) (vs0 key : List Word) (j : Fin (P.arity f)) (hj : O.isSafe f j = true) :
    (mergeNormSafe P O f vs0 key).getD j.1 [] = vs0.getD j.1 [] := by
  dsimp only [mergeNormSafe]
  change ((List.finRange (P.arity f)).map fun j =>
    if O.isSafe f j then vs0.getD j.1 [] else key.getD ((O.normIdxs f).idxOf j.1) []).getD j.1 default = _
  rw [finRange_map_getD, hj]; rfl

/-- Normal coordinates of `mergeNormSafe` match `key` at `(O.normIdxs f).idxOf j.1`. -/
theorem mergeNormSafe_norm (P : FOPProgram) (O : PredicativePathOrder P)
    (f : Fin P.numFuncs) (vs0 key : List Word) (j : Fin (P.arity f)) (hj : O.isSafe f j = false) :
    (mergeNormSafe P O f vs0 key).getD j.1 [] = key.getD ((O.normIdxs f).idxOf j.1) [] := by
  dsimp only [mergeNormSafe]
  change ((List.finRange (P.arity f)).map fun j =>
    if O.isSafe f j then vs0.getD j.1 [] else key.getD ((O.normIdxs f).idxOf j.1) []).getD j.1 default = _
  rw [finRange_map_getD, hj]; rfl

/-- Project the normal coordinates of `vs` in canonical `O.normIdxs f` order. -/
def normProject (P : FOPProgram) (O : PredicativePathOrder P) (f : Fin P.numFuncs)
    (vs : List Word) : List Word :=
  (O.normIdxs f).map fun idx => vs.getD idx []

/-- Word-packed auxiliary builder for `normProjectPack`. -/
def normProjectPackAux (argsEnc : Word) : List Nat → Word
  | [] => []
  | idx :: idxs => pairWord (nthWord idx argsEnc) (normProjectPackAux argsEnc idxs)

/-- Word-packed version of `normProject`. -/
def normProjectPack (P : FOPProgram) (O : PredicativePathOrder P) (f : Fin P.numFuncs)
    (argsEnc : Word) : Word :=
  normProjectPackAux argsEnc (O.normIdxs f)

private theorem normProjectPackAux_eq (vs : List Word) :
    ∀ idxs : List Nat,
      normProjectPackAux (encodeWordList vs) idxs =
      encodeWordList (idxs.map fun idx => vs.getD idx [])
  | [] => rfl
  | idx :: idxs => by
      dsimp only [normProjectPackAux, List.map_cons, encodeWordList]
      rw [nthWord_encodeWordList, normProjectPackAux_eq vs idxs]
      rfl

/-- `normProjectPack` encodes `normProject` verbatim. -/
theorem normProjectPack_eq (P : FOPProgram) (O : PredicativePathOrder P) (f : Fin P.numFuncs)
    (vs : List Word) :
    normProjectPack P O f (encodeWordList vs) = encodeWordList (normProject P O f vs) :=
  normProjectPackAux_eq vs (O.normIdxs f)

private theorem core_normProjectPackAux (argsFn : Word → Word) (ha : CorePolyTimeFn argsFn) :
    ∀ idxs : List Nat, CorePolyTimeFn (fun u => normProjectPackAux (argsFn u) idxs)
  | [] => core_const []
  | idx :: idxs => core_pair (core_nthWord idx ha) (core_normProjectPackAux argsFn ha idxs)

/-- `normProjectPack` lies in `CorePolyTimeFn`. -/
theorem core_normProjectPack (P : FOPProgram) (O : PredicativePathOrder P) (f : Fin P.numFuncs)
    {argsFn : Word → Word} (ha : CorePolyTimeFn argsFn) :
    CorePolyTimeFn (fun u => normProjectPack P O f (argsFn u)) :=
  core_normProjectPackAux argsFn ha (O.normIdxs f)

private theorem list_idxOf_getElem_of_nodup :
    ∀ (l : List Nat), l.Nodup → ∀ (p : Nat) (hp : p < l.length), l.idxOf (l[p]) = p
  | [], _, _, hp => by cases hp
  | a :: l, hnd, 0, _ => by simp
  | a :: l, hnd, p + 1, hp => by
      rw [List.nodup_cons] at hnd
      have hp' : p < l.length := Nat.lt_of_succ_lt_succ hp
      have hne : a ≠ l[p] := fun h => hnd.1 (h ▸ List.getElem_mem hp')
      have hbeq : (a == l[p]) = false := beq_false_of_ne hne
      simp only [List.getElem_cons_succ, List.idxOf_cons, hbeq]
      exact congrArg Nat.succ (list_idxOf_getElem_of_nodup l hnd.2 p hp')

private theorem list_getElem_idxOf_of_mem :
    ∀ (l : List Nat) (a : Nat), a ∈ l → ∃ (hp : l.idxOf a < l.length), l[l.idxOf a] = a
  | [], _, h => by cases h
  | x :: xs, a, h => by
      rcases List.mem_cons.mp h with rfl | hxs
      · exact ⟨by simp, by simp⟩
      · by_cases hx : x = a
        · subst hx; exact ⟨by simp, by simp⟩
        · have hbeq : (x == a) = false := beq_false_of_ne hx
          obtain ⟨hp, hget⟩ := list_getElem_idxOf_of_mem xs a hxs
          refine ⟨by simp [List.idxOf_cons, hbeq]; omega, ?_⟩
          simp [List.idxOf_cons, hbeq, hget]

/-- Projecting normal coordinates from `mergeNormSafe` recovers `key`. -/
theorem normProject_mergeNormSafe (P : FOPProgram) (O : PredicativePathOrder P)
    (f : Fin P.numFuncs) (vs0 key : List Word) (hkey : key.length = (O.normIdxs f).length) :
    normProject P O f (mergeNormSafe P O f vs0 key) = key := by
  apply List.ext_getElem
  · simp [normProject, hkey]
  · intro p hp1 hp2
    simp only [normProject, List.getElem_map]
    let idxs := O.normIdxs f
    let idx := idxs[p]
    have hidx_mem : idx ∈ O.normIdxs f := List.getElem_mem _
    obtain ⟨hi, hsafe⟩ := (O.normIdxs_wf f idx).mp hidx_mem
    rw [mergeNormSafe_norm P O f vs0 key ⟨idx, hi⟩ hsafe]
    rw [list_idxOf_getElem_of_nodup (O.normIdxs f) (O.normIdxs_nodup f) p (by simpa [hkey] using hp2)]
    exact list_getD_eq_getElem_of_lt key hp2

/-- Reconstructing `mergeNormSafe` from `normProject` recovers `vs` whenever safe coords match. -/
theorem mergeNormSafe_normProject (P : FOPProgram) (O : PredicativePathOrder P)
    (f : Fin P.numFuncs) (vs0 vs : List Word) (hvs : vs.length = P.arity f)
    (hsafe_eq : ∀ j : Fin (P.arity f), O.isSafe f j = true → vs.getD j.1 [] = vs0.getD j.1 []) :
    mergeNormSafe P O f vs0 (normProject P O f vs) = vs := by
  apply List.ext_getElem
  · simp [hvs]
  · intro j hj1 hj2
    have hget := list_getD_eq_getElem_of_lt (mergeNormSafe P O f vs0 (normProject P O f vs)) hj1
    have hget_vs := list_getD_eq_getElem_of_lt vs hj2
    rw [← hget, ← hget_vs]
    have hj_ar : j < P.arity f := hvs ▸ hj2
    cases hsf : O.isSafe f ⟨j, hj_ar⟩
    · change (mergeNormSafe P O f vs0 (normProject P O f vs)).getD j [] = vs.getD j []
      rw [mergeNormSafe_norm P O f vs0 (normProject P O f vs) ⟨j, hj_ar⟩ hsf]
      have hmem : j ∈ O.normIdxs f := (O.normIdxs_wf f j).mpr ⟨hj_ar, hsf⟩
      obtain ⟨hp, hget_idx⟩ := list_getElem_idxOf_of_mem (O.normIdxs f) j hmem
      have hp' : (O.normIdxs f).idxOf j < (normProject P O f vs).length := by
        simpa [normProject] using hp
      change (normProject P O f vs).getD ((O.normIdxs f).idxOf j) default = vs.getD j []
      rw [list_getD_eq_getElem_of_lt _ hp']
      simp [normProject, hget_idx]
    · change (mergeNormSafe P O f vs0 (normProject P O f vs)).getD j [] = vs.getD j []
      rw [mergeNormSafe_safe P O f vs0 (normProject P O f vs) ⟨j, hj_ar⟩ hsf]
      exact (hsafe_eq ⟨j, hj_ar⟩ hsf).symm

/-- `normLengths` equals the lengths of `normProject`. -/
theorem normLengths_eq_normProject_map (P : FOPProgram) (O : PredicativePathOrder P)
    (f : Fin P.numFuncs) (vs : List Word) :
    normLengths P O f vs = (normProject P O f vs).map List.length := by
  dsimp only [normLengths, normProject]
  rw [List.map_map]
  rfl

/-- DP recursive oracle: projects normal coordinates and queries `memo`. -/
def dpRecFn (P : FOPProgram) (O : PredicativePathOrder P) (f : Fin P.numFuncs)
    (memo : Word) (ws : Word) : Word :=
  lookupMemo memo (normProjectPack P O f ws)

/-- Evaluate ordered rewrite rules `rs` for `f` on `argsPack` using lower-rank `lower` and
read-only `memo`. -/
def dpEvalRules (P : FOPProgram) (O : PredicativePathOrder P) (f : Fin P.numFuncs)
    (lower : Nat → Word → Word) (memo argsPack : Word) : List FOPRule → Word
  | [] => [false]
  | r :: rest =>
      let vars := FOPPat.listVars r.lhs
      let envPack := extractVarsPack r.lhs vars argsPack
      if checkPatsAt r.lhs 0 argsPack then
        evalTermFn lower (dpRecFn P O f memo) f.1 vars r.rhs envPack
      else
        dpEvalRules P O f lower memo argsPack rest

mutual
private theorem core_evalTermDP (P : FOPProgram) (O : PredicativePathOrder P) (f : Fin P.numFuncs)
    (L : LowerSpec P O (O.rank f)) (vars : List Nat) {memoFn envFn : Word → Word}
    (hmemo : CorePolyTimeFn memoFn) (henv : CorePolyTimeFn envFn) :
    ∀ t : FOPTerm, t.WellScoped P.numFuncs P.arity →
      TermCallsAllowed f.1 (fun g => ∃ hg : g < P.numFuncs, O.rank ⟨g, hg⟩ < O.rank f) t →
      CorePolyTimeFn fun u => evalTermFn L.eval (dpRecFn P O f (memoFn u)) f.1 vars t (envFn u)
  | .nil, _, _ => core_const [true]
  | .var x, _, _ => core_consBit_of (core_nthWord (varIndex x vars) henv) true
  | .cons0 u, hws, hca => by
      unfold FOPTerm.WellScoped at hws
      dsimp only [TermCallsAllowed] at hca
      have ih := core_evalTermDP P O f L vars hmemo henv u hws hca
      exact (core_ite ih
        (core_consBit_of (core_consBit_of (core_tailW_of ih) false) true) ih).of_eq fun x => rfl
  | .cons1 u, hws, hca => by
      unfold FOPTerm.WellScoped at hws
      dsimp only [TermCallsAllowed] at hca
      have ih := core_evalTermDP P O f L vars hmemo henv u hws hca
      exact (core_ite ih
        (core_consBit_of (core_consBit_of (core_tailW_of ih) true) true) ih).of_eq fun x => rfl
  | .call g args, hws, hca => by
      unfold FOPTerm.WellScoped at hws
      dsimp only [TermCallsAllowed] at hca
      have ihList := core_evalTermListDP P O f L vars hmemo henv args hws.2.2 hca.2
      by_cases hgf : g = f.1
      · have hrec : CorePolyTimeFn fun u =>
            dpRecFn P O f (memoFn u) (evalTermListFn L.eval (dpRecFn P O f (memoFn u)) f.1 vars args (envFn u)).tail :=
          (core_comp core_lookupMemo (core_pair hmemo (core_normProjectPack P O f (core_tailW_of ihList)))).of_eq
            fun u => by simp only [dpRecFn, fstWord_pairWord, sndWord_pairWord]
        have hres : CorePolyTimeFn fun u =>
            if (evalTermListFn L.eval (dpRecFn P O f (memoFn u)) f.1 vars args (envFn u)).head? == some true then
              dpRecFn P O f (memoFn u) (evalTermListFn L.eval (dpRecFn P O f (memoFn u)) f.1 vars args (envFn u)).tail
            else evalTermListFn L.eval (dpRecFn P O f (memoFn u)) f.1 vars args (envFn u) :=
          core_ite ihList hrec ihList
        exact hres.of_eq fun u => by
          dsimp only [evalTermFn, dpRecFn]
          have hbeq : (g == f.1) = true := beq_iff_eq.mpr hgf
          simp only [hbeq, ↓reduceIte]
      · have hg : g < P.numFuncs := hws.1
        have hrank : O.rank ⟨g, hg⟩ < O.rank f := by
          rcases hca.1 with heq | ⟨_, hr⟩
          · exact False.elim (hgf heq)
          · exact hr
        have hlow : CorePolyTimeFn fun u =>
            L.eval g (evalTermListFn L.eval (dpRecFn P O f (memoFn u)) f.1 vars args (envFn u)).tail :=
          core_comp (L.eval_core ⟨g, hg⟩ hrank) (core_tailW_of ihList)
        have hres : CorePolyTimeFn fun u =>
            if (evalTermListFn L.eval (dpRecFn P O f (memoFn u)) f.1 vars args (envFn u)).head? == some true then
              L.eval g (evalTermListFn L.eval (dpRecFn P O f (memoFn u)) f.1 vars args (envFn u)).tail
            else evalTermListFn L.eval (dpRecFn P O f (memoFn u)) f.1 vars args (envFn u) :=
          core_ite ihList hlow ihList
        exact hres.of_eq fun u => by
          dsimp only [evalTermFn]
          have hbeq : (g == f.1) = false := beq_false_of_ne hgf
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte]

private theorem core_evalTermListDP (P : FOPProgram) (O : PredicativePathOrder P) (f : Fin P.numFuncs)
    (L : LowerSpec P O (O.rank f)) (vars : List Nat) {memoFn envFn : Word → Word}
    (hmemo : CorePolyTimeFn memoFn) (henv : CorePolyTimeFn envFn) :
    ∀ ts : List FOPTerm, (∀ a ∈ ts, a.WellScoped P.numFuncs P.arity) →
      TermListCallsAllowed f.1 (fun g => ∃ hg : g < P.numFuncs, O.rank ⟨g, hg⟩ < O.rank f) ts →
      CorePolyTimeFn fun u => evalTermListFn L.eval (dpRecFn P O f (memoFn u)) f.1 vars ts (envFn u)
  | [], _, _ => core_const [true]
  | a :: as, hws, hca => by
      have ih1 := core_evalTermDP P O f L vars hmemo henv a
        (hws a List.mem_cons_self) hca.1
      have ih2 := core_evalTermListDP P O f L vars hmemo henv as
        (fun b hb => hws b (List.mem_cons_of_mem _ hb)) hca.2
      exact (core_ite ih1
        (core_ite ih2
          (core_consBit_of (core_pair (core_tailW_of ih1) (core_tailW_of ih2)) true)
          ih2)
        ih1).of_eq fun _ => rfl
end

private theorem core_dpEvalRules (P : FOPProgram) (O : PredicativePathOrder P) (f : Fin P.numFuncs)
    (L : LowerSpec P O (O.rank f)) {memoFn argsFn : Word → Word}
    (hmemo : CorePolyTimeFn memoFn) (hargs : CorePolyTimeFn argsFn) :
    ∀ rs : List FOPRule, (∀ r ∈ rs, r ∈ P.rules f) →
      CorePolyTimeFn fun u => dpEvalRules P O f L.eval (memoFn u) (argsFn u) rs
  | [], _ => core_const [false]
  | r :: rest, hrs => by
      have hr : r ∈ P.rules f := hrs r List.mem_cons_self
      have hws : r.rhs.WellScoped P.numFuncs P.arity := (P.rules_wf f r hr).2.2
      have hca : TermCallsAllowed f.1 (fun g => ∃ hg : g < P.numFuncs, O.rank ⟨g, hg⟩ < O.rank f) r.rhs :=
        predicativeTerm_callsAllowed P O f r.lhs r.rhs (O.rule_predicative f r hr).1
      have hchk : CorePolyTimeFn fun u => [checkPatsAt r.lhs 0 (argsFn u)] :=
        core_checkPatsAt r.lhs 0 hargs
      have henv : CorePolyTimeFn fun u => extractVarsPack r.lhs (FOPPat.listVars r.lhs) (argsFn u) :=
        core_extractVarsPack r.lhs (FOPPat.listVars r.lhs) hargs
      have hrhs := core_evalTermDP P O f L (FOPPat.listVars r.lhs) hmemo henv r.rhs hws hca
      have hrest := core_dpEvalRules P O f L hmemo hargs rest (fun q hq => hrs q (List.mem_cons_of_mem _ hq))
      exact (core_iteB hchk hrhs hrest).of_eq fun u => rfl

/-- Extract the canonical `n`-element `Word` tuple from `w` via `nthWord`. -/
def canonVec (n : Nat) (w : Word) : List Word :=
  (List.finRange n).map fun i => nthWord i.1 w

/-- Length of `canonVec n w` equals `n`. -/
@[simp] theorem canonVec_length (n : Nat) (w : Word) : (canonVec n w).length = n := by
  simp [canonVec]

/-- Applying `canonVec n` to `encodeWordList vs` recovers `vs` verbatim when `vs.length = n`. -/
theorem canonVec_encodeWordList (n : Nat) (vs : List Word) (hvs : vs.length = n) :
    canonVec n (encodeWordList vs) = vs := by
  apply List.ext_getElem
  · simp [hvs]
  · intro i hi1 hi2
    simp only [canonVec, List.getElem_map, List.getElem_finRange, nthWord_encodeWordList]
    exact list_getD_eq_getElem_of_lt vs hi2

/-- Every component word of `canonVec n w` has length at most `w.length`. -/
theorem mem_canonVec_length_le (n : Nat) (w : Word) :
    ∀ v ∈ canonVec n w, v.length ≤ w.length := by
  intro v hv
  simp only [canonVec, List.mem_map] at hv
  rcases hv with ⟨i, _, rfl⟩
  exact nthWord_length_le i.1 w

/-- Normal-argument length envelope `maxNormVec` on `canonVec (P.arity f) w` is at most `w.length`. -/
theorem maxNormVec_canonVec_le (P : FOPProgram) (O : PredicativePathOrder P)
    (f : Fin P.numFuncs) (w : Word) :
    maxNormVec P O f (canonVec (P.arity f) w) ≤ w.length := by
  apply maxNormVec_le
  intro i _
  have hlt : i.1 < (canonVec (P.arity f) w).length := by simp [i.2]
  have hget := list_getD_eq_getElem_of_lt (canonVec (P.arity f) w) hlt
  change ((canonVec (P.arity f) w).getD i.1 default).length ≤ w.length
  rw [hget]
  exact mem_canonVec_length_le (P.arity f) w _ (List.getElem_mem hlt)

/-- Safe-argument length envelope `maxSafeVec` on `canonVec (P.arity f) w` is at most `w.length`. -/
theorem maxSafeVec_canonVec_le (P : FOPProgram) (O : PredicativePathOrder P)
    (f : Fin P.numFuncs) (w : Word) :
    maxSafeVec P O f (canonVec (P.arity f) w) ≤ w.length := by
  apply maxSafeVec_le
  intro i _
  have hlt : i.1 < (canonVec (P.arity f) w).length := by simp [i.2]
  have hget := list_getD_eq_getElem_of_lt (canonVec (P.arity f) w) hlt
  change ((canonVec (P.arity f) w).getD i.1 default).length ≤ w.length
  rw [hget]
  exact mem_canonVec_length_le (P.arity f) w _ (List.getElem_mem hlt)

private theorem core_canonVecPackAux (n : Nat) : ∀ xs : List (Fin n),
    CorePolyTimeFn (fun w => encodeWordList (xs.map fun i => nthWord i.1 w))
  | [] => core_const []
  | i :: is => core_pair (core_nthWord i.1 core_id) (core_canonVecPackAux n is)

/-- `encodeWordList (canonVec n w)` lies in `CorePolyTimeFn`. -/
theorem core_canonVecPack (n : Nat) :
    CorePolyTimeFn (fun w => encodeWordList (canonVec n w)) :=
  core_canonVecPackAux n (List.finRange n)

/-- Universe of normal-argument suffix tuples for symbol `f` on input vector `vs`. -/
def allTuplesOfVs (P : FOPProgram) (O : PredicativePathOrder P) (f : Fin P.numFuncs)
    (vs : List Word) : List (List Word) :=
  cartesianPow (allNormSuffixes P O f vs) (O.normIdxs f).length

/-- Single DP table-sweep step processing one normal suffix tuple `keyEnc`:
if `keyEnc` is not yet in `acc`, evaluate `f` on `mergeArgsPack vs0Pack keyEnc` using
read-only `readMemo` and prepend `(keyEnc, res)` whenever `res ≠ []`. -/
def dpSweepStep (P : FOPProgram) (O : PredicativePathOrder P) (f : Fin P.numFuncs)
    (lower : Nat → Word → Word) (vs0Pack readMemo keyEnc acc : Word) : Word :=
  if (lookupMemo acc keyEnc).isEmpty then
    let argsPack := mergeArgsPack P O f vs0Pack keyEnc
    let res := dpEvalRules P O f lower readMemo argsPack (P.rules f)
    if res.isEmpty then acc else pairWord (pairWord keyEnc res) acc
  else acc

/-- Execute one full sweep over all encoded normal suffix tuples `tuples`. -/
def dpSweepOnce (P : FOPProgram) (O : PredicativePathOrder P) (f : Fin P.numFuncs)
    (lower : Nat → Word → Word) (u readMemo : Word) : Word :=
  let vs0 := canonVec (P.arity f) u
  let vs0Pack := encodeWordList vs0
  let tuples := allTuplesOfVs P O f vs0
  (tuples.map encodeWordList).foldl
    (fun acc keyEnc => dpSweepStep P O f lower vs0Pack readMemo keyEnc acc) readMemo

/-- Suffix-DP evaluator for non-linear (`O.isLinear f = false`) predicative symbols `f`. -/
def evalDPFn (P : FOPProgram) (O : PredicativePathOrder P) (f : Fin P.numFuncs)
    (lower : Nat → Word → Word) (u : Word) : Word :=
  let vs0 := canonVec (P.arity f) u
  let tuples := allTuplesOfVs P O f vs0
  let memoFinal := (tuples.map encodeWordList).foldl
    (fun memo _ => dpSweepOnce P O f lower u memo) []
  let res := lookupMemo memoFinal (normProjectPack P O f (encodeWordList vs0))
  if res.isEmpty then [false] else res

private theorem allTuplesOfVs_poly_bounds (P : FOPProgram) (O : PredicativePathOrder P)
    (f : Fin P.numFuncs) (vs : List Word) (M : Nat) (hM : maxNormVec P O f vs ≤ M) :
    (allTuplesOfVs P O f vs).length ≤ ((O.normIdxs f).length * (M + 1)) ^ (O.normIdxs f).length ∧
    (∀ t ∈ allTuplesOfVs P O f vs, t.length = (O.normIdxs f).length ∧ ∀ w ∈ t, w.length ≤ M) ∧
    (encodeWordList ((allTuplesOfVs P O f vs).map encodeWordList)).length ≤
      ((O.normIdxs f).length * (M + 1)) ^ (O.normIdxs f).length *
        (2 * ((O.normIdxs f).length * (2 * M + 1)) + 1) := by
  have hus_len : (allNormSuffixes P O f vs).length ≤ (O.normIdxs f).length * (M + 1) := by
    have h1 := allNormSuffixes_len_le P O f vs
    exact Nat.le_trans h1 (Nat.mul_le_mul_left _ (Nat.add_le_add_right hM 1))
  have ht_len : (allTuplesOfVs P O f vs).length ≤
      ((O.normIdxs f).length * (M + 1)) ^ (O.normIdxs f).length := by
    dsimp only [allTuplesOfVs]
    rw [cartesianPow_length]
    exact Nat.pow_le_pow_left hus_len _
  have hmem : ∀ t ∈ allTuplesOfVs P O f vs,
      t.length = (O.normIdxs f).length ∧ ∀ w ∈ t, w.length ≤ M := by
    intro t ht
    obtain ⟨hl, hm⟩ := (mem_cartesianPow _ _ t).mp ht
    refine ⟨hl, fun w hw => Nat.le_trans (mem_allNormSuffixes_len_le P O f vs (hm w hw)) hM⟩
  have henc : (encodeWordList ((allTuplesOfVs P O f vs).map encodeWordList)).length ≤
      ((O.normIdxs f).length * (M + 1)) ^ (O.normIdxs f).length *
        (2 * ((O.normIdxs f).length * (2 * M + 1)) + 1) := by
    have hbd := encodeWordList_len_le_of_bounds ((allTuplesOfVs P O f vs).map encodeWordList)
      ((O.normIdxs f).length * (2 * M + 1)) (by
        intro tEnc htEnc
        simp only [List.mem_map] at htEnc
        rcases htEnc with ⟨t, ht, rfl⟩
        obtain ⟨hl, hm⟩ := hmem t ht
        rw [← hl]
        exact encodeWordList_len_le_of_bounds t M hm)
    simp only [List.length_map] at hbd
    exact Nat.le_trans hbd (Nat.mul_le_mul_right _ ht_len)
  exact ⟨ht_len, hmem, henc⟩

private theorem core_allTuplesOfVs_pack (P : FOPProgram) (O : PredicativePathOrder P)
    (f : Fin P.numFuncs) {uFn : Word → Word} (hu : CorePolyTimeFn uFn) :
    CorePolyTimeFn (fun u =>
      encodeWordList ((allTuplesOfVs P O f (canonVec (P.arity f) (uFn u))).map encodeWordList)) := by
  let usFn : Word → List Word := fun u => allNormSuffixes P O f (canonVec (P.arity f) (uFn u))
  have hvs_c : CorePolyTimeFn (fun u => encodeWordList (canonVec (P.arity f) (uFn u))) :=
    core_comp (core_canonVecPack (P.arity f)) hu
  have hus_c : CorePolyTimeFn (fun u => encodeWordList (usFn u)) :=
    core_allNormSuffixesAux_pack hvs_c (O.normIdxs f)
  rcases hu with ⟨wu⟩
  let cu0 := wu.coeff + 1
  let du := wu.deg
  have hcu0 : 1 ≤ cu0 := Nat.succ_pos _
  have hufn : ∀ u, (uFn u).length ≤ cu0 * (u.length + 1) ^ du := fun u =>
    Nat.le_trans (wu.len_le u) (Nat.mul_le_mul_right _ (Nat.le_succ _))
  let cu := ((O.normIdxs f).length + 1) * (cu0 + 1)
  have hcu : 1 ≤ cu := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  let du' := max du 1
  have hdu' : 1 ≤ du' := Nat.le_max_right _ _
  have hu_len : ∀ u, (usFn u).length ≤ cu * (u.length + 1) ^ du' := by
    intro u
    have h1 : 1 ≤ u.length + 1 := Nat.succ_pos _
    have hpow_du : (u.length + 1) ^ du ≤ (u.length + 1) ^ du' :=
      Nat.pow_le_pow_right h1 (Nat.le_max_left _ _)
    have hpow_1 : 1 ≤ (u.length + 1) ^ du' := Nat.pow_pos h1
    have hM := maxNormVec_canonVec_le P O f (uFn u)
    have hsl := allNormSuffixes_len_le P O f (canonVec (P.arity f) (uFn u))
    have hadd1 : (uFn u).length + 1 ≤ (cu0 + 1) * (u.length + 1) ^ du' := by
      have h0 : (uFn u).length ≤ cu0 * (u.length + 1) ^ du' :=
        Nat.le_trans (hufn u) (Nat.mul_le_mul_left _ hpow_du)
      rw [Nat.add_mul, Nat.one_mul]
      omega
    have hmul : (O.normIdxs f).length * (maxNormVec P O f (canonVec (P.arity f) (uFn u)) + 1) ≤
        ((O.normIdxs f).length + 1) * ((cu0 + 1) * (u.length + 1) ^ du') :=
      Nat.mul_le_mul (Nat.le_succ _) (Nat.le_trans (Nat.add_le_add_right hM 1) hadd1)
    rw [← Nat.mul_assoc] at hmul
    exact Nat.le_trans hsl hmul
  have hmem_u : ∀ u w, w ∈ usFn u → w.length ≤ cu * (u.length + 1) ^ du' := by
    intro u w hw
    have hwl := mem_allNormSuffixes_len_le P O f (canonVec (P.arity f) (uFn u)) hw
    have hM := maxNormVec_canonVec_le P O f (uFn u)
    have hpow_du : (u.length + 1) ^ du ≤ (u.length + 1) ^ du' :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_max_left _ _)
    have hle1 : cu0 ≤ cu := by
      dsimp only [cu]
      exact Nat.le_trans (Nat.le_succ cu0) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    exact Nat.le_trans hwl (Nat.le_trans hM (Nat.le_trans (hufn u) (Nat.mul_le_mul hle1 hpow_du)))
  exact core_cartesianPow_pack hus_c cu du' cu du' hcu hcu hdu' hu_len hmem_u (O.normIdxs f).length

/-- `dpSweepStep` lies in `CorePolyTimeFn`. -/
private theorem core_dpSweepStep (P : FOPProgram) (O : PredicativePathOrder P)
    (f : Fin P.numFuncs) (L : LowerSpec P O (O.rank f))
    {vs0Fn readFn keyFn accFn : Word → Word}
    (hvs0 : CorePolyTimeFn vs0Fn) (hread : CorePolyTimeFn readFn)
    (hkey : CorePolyTimeFn keyFn) (hacc : CorePolyTimeFn accFn) :
    CorePolyTimeFn fun u => dpSweepStep P O f L.eval (vs0Fn u) (readFn u) (keyFn u) (accFn u) := by
  have hlu : CorePolyTimeFn fun u => lookupMemo (accFn u) (keyFn u) :=
    (core_comp core_lookupMemo (core_pair hacc hkey)).of_eq fun u => by
      simp only [fstWord_pairWord, sndWord_pairWord]
  have hargs : CorePolyTimeFn fun u => mergeArgsPack P O f (vs0Fn u) (keyFn u) :=
    core_mergeArgsPack P O f hvs0 hkey
  have hres : CorePolyTimeFn fun u =>
      dpEvalRules P O f L.eval (readFn u) (mergeArgsPack P O f (vs0Fn u) (keyFn u)) (P.rules f) :=
    core_dpEvalRules P O f L hread hargs (P.rules f) (fun _ h => h)
  have hins : CorePolyTimeFn fun u =>
      if (dpEvalRules P O f L.eval (readFn u) (mergeArgsPack P O f (vs0Fn u) (keyFn u)) (P.rules f)).isEmpty = true then
        accFn u
      else pairWord (pairWord (keyFn u)
        (dpEvalRules P O f L.eval (readFn u) (mergeArgsPack P O f (vs0Fn u) (keyFn u)) (P.rules f))) (accFn u) :=
    core_iteB (core_isNil_of hres) hacc (core_pair (core_pair hkey hres) hacc)
  exact (core_iteB (core_isNil_of hlu) hins hacc).of_eq fun _ => rfl

/-- DP table invariant for `readMemo` / `acc`: every stored entry has a valid `(key, res)`
form with `res = [false] ∨ ∃ v, res = true :: v ∧ v.length ≤ S + c_s * (M + 1)^d_s`, and every
lookup returns `[false]` or `true :: v` satisfying the same bound and `EvalFOP` soundness! -/
private def DPMemoInv (P : FOPProgram) (O : PredicativePathOrder P) (f : Fin P.numFuncs)
    (vs0 : List Word) (M S c_s d_s : Nat) (entries : List (Word × Word)) (memo : Word) : Prop :=
  memo = encodeWordList (entries.map fun p => pairWord p.1 p.2) ∧
  ∀ p ∈ entries, ∃ key : List Word,
    p.1 = encodeWordList key ∧
    key ∈ allTuplesOfVs P O f vs0 ∧
    (p.2 = [false] ∨ ∃ v : Word, p.2 = true :: v ∧ v.length ≤ S + c_s * (M + 1) ^ d_s) ∧
    (∀ v : Word, p.2 = true :: v →
      EvalFOP P (.call f.1 ((mergeNormSafe P O f vs0 key).map wordToTerm)) (fun _ => []) v) ∧
    (p.2 = [false] →
      ∀ v : Word, ¬ EvalFOP P (.call f.1 ((mergeNormSafe P O f vs0 key).map wordToTerm)) (fun _ => []) v)

private theorem dpMemoInv_entries_ne_nil {P : FOPProgram} {O : PredicativePathOrder P}
    {f : Fin P.numFuncs} {vs0 : List Word} {M S c_s d_s : Nat} {entries : List (Word × Word)}
    {memo : Word} (h : DPMemoInv P O f vs0 M S c_s d_s entries memo) :
    ∀ p ∈ entries, p.2 ≠ [] := by
  intro p hp
  obtain ⟨_, _, _, h2, _⟩ := h.2 p hp
  rcases h2 with hfalse | ⟨v, htrue, _⟩
  · simp [hfalse]
  · simp [htrue]

private theorem dpMemoInv_lookup_props {P : FOPProgram} (O : PredicativePathOrder P)
    (f : Fin P.numFuncs) {vs0 : List Word} {M S c_s d_s : Nat} {entries : List (Word × Word)}
    {memo : Word} (h : DPMemoInv P O f vs0 M S c_s d_s entries memo) (ws : Word) :
    (lookupMemo memo ws = [] ∨ lookupMemo memo ws = [false] ∨
      ∃ v, lookupMemo memo ws = true :: v) ∧
    (∀ v, lookupMemo memo ws = true :: v → v.length ≤ S + c_s * (M + 1) ^ d_s) ∧
    (∀ (vs : List Word) (v : Word), vs.length = P.arity f →
      (∀ j : Fin (P.arity f), O.isSafe f j = true → vs.getD j.1 [] = vs0.getD j.1 []) →
      lookupMemo memo (encodeWordList (normProject P O f vs)) = true :: v →
      EvalFOP P (.call f.1 (vs.map wordToTerm)) (fun _ => []) v) ∧
    (∀ (vs : List Word), vs.length = P.arity f →
      (∀ j : Fin (P.arity f), O.isSafe f j = true → vs.getD j.1 [] = vs0.getD j.1 []) →
      lookupMemo memo (encodeWordList (normProject P O f vs)) = [false] →
      ∀ v, ¬ EvalFOP P (.call f.1 (vs.map wordToTerm)) (fun _ => []) v) := by
  have hne := dpMemoInv_entries_ne_nil h
  have hlu : ∀ k, lookupMemo memo k =
      match entries.find? (fun p => k == p.1) with | none => [] | some p => p.2 := by
    intro k
    rw [h.1]
    exact lookupMemo_encode_eq entries k hne
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hlu ws]
    cases hf : entries.find? (fun p => ws == p.1) with
    | none => exact Or.inl rfl
    | some p =>
        obtain ⟨_, _, _, htag, _⟩ := h.2 p (List.mem_of_find?_eq_some hf)
        rcases htag with hfalse | ⟨v, htrue, _⟩
        · exact Or.inr (Or.inl hfalse)
        · exact Or.inr (Or.inr ⟨v, htrue⟩)
  · intro v hv
    rw [hlu ws] at hv
    cases hf : entries.find? (fun p => ws == p.1) with
    | none => simp [hf] at hv
    | some p =>
        simp only [hf] at hv
        obtain ⟨_, _, _, htag, _⟩ := h.2 p (List.mem_of_find?_eq_some hf)
        rcases htag with hfalse | ⟨v', htrue, hlen⟩
        · rw [hfalse] at hv; cases hv
        · rw [htrue] at hv; cases hv; exact hlen
  · intro vs v hvs hsafe hlookup
    rw [hlu _] at hlookup
    cases hf : entries.find? (fun p => encodeWordList (normProject P O f vs) == p.1) with
    | none => simp [hf] at hlookup
    | some p =>
        simp only [hf] at hlookup
        have hp_mem := List.mem_of_find?_eq_some hf
        have hp_beq : encodeWordList (normProject P O f vs) == p.1 :=
          List.find?_some (p := fun q : Word × Word => encodeWordList (normProject P O f vs) == q.1) hf
        have hp_eq : encodeWordList (normProject P O f vs) = p.1 := beq_iff_eq.mp hp_beq
        obtain ⟨key, hp1, _, _, hsound, _⟩ := h.2 p hp_mem
        rw [hp1] at hp_eq
        have hkey_eq : normProject P O f vs = key := encodeWordList_inj hp_eq
        have hmerge : mergeNormSafe P O f vs0 key = vs := by
          rw [← hkey_eq]
          exact mergeNormSafe_normProject P O f vs0 vs hvs hsafe
        have hev := hsound v hlookup
        rwa [hmerge] at hev
  · intro vs hvs hsafe hlookup v
    rw [hlu _] at hlookup
    cases hf : entries.find? (fun p => encodeWordList (normProject P O f vs) == p.1) with
    | none => simp [hf] at hlookup
    | some p =>
        simp only [hf] at hlookup
        have hp_mem := List.mem_of_find?_eq_some hf
        have hp_beq : encodeWordList (normProject P O f vs) == p.1 :=
          List.find?_some (p := fun q : Word × Word => encodeWordList (normProject P O f vs) == q.1) hf
        have hp_eq : encodeWordList (normProject P O f vs) = p.1 := beq_iff_eq.mp hp_beq
        obtain ⟨key, hp1, _, _, _, hnone⟩ := h.2 p hp_mem
        rw [hp1] at hp_eq
        have hkey_eq : normProject P O f vs = key := encodeWordList_inj hp_eq
        have hmerge : mergeNormSafe P O f vs0 key = vs := by
          rw [← hkey_eq]
          exact mergeNormSafe_normProject P O f vs0 vs hvs hsafe
        have hno := hnone hlookup v
        rwa [hmerge] at hno

private theorem dpMemoInv_mono_cs {P : FOPProgram} {O : PredicativePathOrder P}
    {f : Fin P.numFuncs} {vs0 : List Word} {M S c1 c2 d_s : Nat} {entries : List (Word × Word)}
    {memo : Word} (hle : c1 ≤ c2) (h : DPMemoInv P O f vs0 M S c1 d_s entries memo) :
    DPMemoInv P O f vs0 M S c2 d_s entries memo := by
  refine ⟨h.1, fun p hp => ?_⟩
  obtain ⟨key, hp1, hkey, htag, hsnd, hno⟩ := h.2 p hp
  refine ⟨key, hp1, hkey, ?_, hsnd, hno⟩
  rcases htag with hfalse | ⟨v, htrue, hv⟩
  · exact Or.inl hfalse
  · have hmul : c1 * (M + 1) ^ d_s ≤ c2 * (M + 1) ^ d_s := Nat.mul_le_mul_right _ hle
    exact Or.inr ⟨v, htrue, Nat.le_trans hv (Nat.add_le_add_left hmul S)⟩

private theorem dpMemoInv_word_len_le {P : FOPProgram} {O : PredicativePathOrder P}
    {f : Fin P.numFuncs} {vs0 : List Word} {M S c_s d_s : Nat} {entries : List (Word × Word)}
    {memo : Word} (hM : maxNormVec P O f vs0 ≤ M) (h : DPMemoInv P O f vs0 M S c_s d_s entries memo) :
    memo.length ≤
      entries.length * (2 * (2 * ((O.normIdxs f).length * (2 * M + 1)) +
        (S + c_s * (M + 1) ^ d_s + 1) + 1) + 1) := by
  rw [h.1]
  have hbd := encodeWordList_len_le_of_bounds (entries.map fun p => pairWord p.1 p.2)
    (2 * ((O.normIdxs f).length * (2 * M + 1)) + (S + c_s * (M + 1) ^ d_s + 1) + 1)
    (fun w hw => by
      simp only [List.mem_map] at hw
      rcases hw with ⟨p, hp, rfl⟩
      obtain ⟨key, hp1, hkey_mem, htag, _, _⟩ := h.2 p hp
      obtain ⟨hk_len, hk_w⟩ := (allTuplesOfVs_poly_bounds P O f vs0 M hM).2.1 key hkey_mem
      have hp1_len : p.1.length ≤ (O.normIdxs f).length * (2 * M + 1) := by
        rw [hp1, ← hk_len]
        exact encodeWordList_len_le_of_bounds key M hk_w
      have hp2_len : p.2.length ≤ S + c_s * (M + 1) ^ d_s + 1 := by
        rcases htag with hfalse | ⟨v, htrue, hv⟩
        · simp [hfalse]
        · simp only [htrue, List.length_cons]; omega
      rw [pairWord_length]
      omega)
  simpa only [List.length_map] using hbd

private noncomputable def dpRecOracle (P : FOPProgram) (O : PredicativePathOrder P)
    (f : Fin P.numFuncs) (vs0 : List Word) (memo ws : Word) : Word := by
  classical
  exact if ∃ vs : List Word, vs.length = P.arity f ∧ ws = encodeWordList vs ∧
      (∀ j : Fin (P.arity f), O.isSafe f j = true → vs.getD j.1 [] = vs0.getD j.1 [])
    then dpRecFn P O f memo ws
    else []

private theorem dpRecOracle_tag {P : FOPProgram} (O : PredicativePathOrder P)
    (f : Fin P.numFuncs) {vs0 : List Word} {M S c_s d_s : Nat} {entries : List (Word × Word)}
    {memo : Word} (h : DPMemoInv P O f vs0 M S c_s d_s entries memo) (ws : Word) :
    dpRecOracle P O f vs0 memo ws = [] ∨
    dpRecOracle P O f vs0 memo ws = [false] ∨
    ∃ v, dpRecOracle P O f vs0 memo ws = true :: v := by
  classical
  dsimp only [dpRecOracle]
  split_ifs
  · exact (dpMemoInv_lookup_props O f h _).1
  · exact Or.inl rfl

private theorem dpRecOracle_len {P : FOPProgram} (O : PredicativePathOrder P)
    (f : Fin P.numFuncs) {vs0 : List Word} {M S c_s d_s : Nat} {entries : List (Word × Word)}
    {memo : Word} (h : DPMemoInv P O f vs0 M S c_s d_s entries memo) (ws v : Word)
    (hv : dpRecOracle P O f vs0 memo ws = true :: v) :
    v.length ≤ S + c_s * (M + 1) ^ d_s := by
  classical
  dsimp only [dpRecOracle] at hv
  split_ifs at hv
  exact (dpMemoInv_lookup_props O f h _).2.1 v hv

private theorem dpRecOracle_some {P : FOPProgram} (O : PredicativePathOrder P)
    (f : Fin P.numFuncs) {vs0 : List Word} {M S c_s d_s : Nat} {entries : List (Word × Word)}
    {memo : Word} (h : DPMemoInv P O f vs0 M S c_s d_s entries memo)
    (vs : List Word) (v : Word) (hvs : vs.length = P.arity f)
    (hev : dpRecOracle P O f vs0 memo (encodeWordList vs) = true :: v) :
    EvalFOP P (.call f.1 (vs.map wordToTerm)) (fun _ => []) v := by
  classical
  dsimp only [dpRecOracle] at hev
  split_ifs at hev with hcond
  obtain ⟨vs', _, henc, hsafe⟩ := hcond
  have hveq : vs' = vs := encodeWordList_inj henc.symm
  cases hveq
  have hlu : lookupMemo memo (encodeWordList (normProject P O f vs)) = true :: v := by
    simpa only [dpRecFn, normProjectPack_eq] using hev
  exact (dpMemoInv_lookup_props O f h []).2.2.1 vs v hvs hsafe hlu

private theorem dpRecOracle_none {P : FOPProgram} (O : PredicativePathOrder P)
    (f : Fin P.numFuncs) {vs0 : List Word} {M S c_s d_s : Nat} {entries : List (Word × Word)}
    {memo : Word} (h : DPMemoInv P O f vs0 M S c_s d_s entries memo)
    (vs : List Word) (hvs : vs.length = P.arity f)
    (hev : dpRecOracle P O f vs0 memo (encodeWordList vs) = [false]) :
    ∀ v, ¬ EvalFOP P (.call f.1 (vs.map wordToTerm)) (fun _ => []) v := by
  classical
  dsimp only [dpRecOracle] at hev
  split_ifs at hev with hcond
  obtain ⟨vs', _, henc, hsafe⟩ := hcond
  have hveq : vs' = vs := encodeWordList_inj henc.symm
  cases hveq
  have hlu : lookupMemo memo (encodeWordList (normProject P O f vs)) = [false] := by
    simpa only [dpRecFn, normProjectPack_eq] using hev
  exact (dpMemoInv_lookup_props O f h []).2.2.2 vs hvs hsafe hlu

private def simpleArgVal (vars : List Nat) (envPack : Word) : FOPTerm → Word
  | .var x => nthWord (varIndex x vars) envPack
  | _ => []

private theorem evalTermListFn_simple (lower : Nat → Word → Word) (recFn : Word → Word)
    (fIdx : Nat) (vars : List Nat) (envPack : Word) :
    ∀ ts : List FOPTerm, (∀ a ∈ ts, a = .nil ∨ ∃ x, a = .var x) →
      evalTermListFn lower recFn fIdx vars ts envPack =
        true :: encodeWordList (ts.map (simpleArgVal vars envPack))
  | [], _ => rfl
  | a :: as, h => by
      have ha := h a List.mem_cons_self
      have has : ∀ b ∈ as, b = .nil ∨ ∃ x, b = .var x := fun b hb => h b (List.mem_cons_of_mem _ hb)
      have ih := evalTermListFn_simple lower recFn fIdx vars envPack as has
      rcases ha with rfl | ⟨x, rfl⟩
      · simp only [evalTermListFn, evalTermFn, simpleArgVal, List.map_cons, encodeWordList]
        have hb1 : ([true].head? == some true) = true := rfl
        have hb2 : ((true :: encodeWordList (as.map (simpleArgVal vars envPack))).head? == some true) = true := rfl
        rw [ih]
        simp only [hb1, hb2, ↓reduceIte, List.tail_cons]
      · simp only [evalTermListFn, evalTermFn, simpleArgVal, List.map_cons, encodeWordList]
        have hb1 : ((true :: nthWord (varIndex x vars) envPack).head? == some true) = true := rfl
        have hb2 : ((true :: encodeWordList (as.map (simpleArgVal vars envPack))).head? == some true) = true := rfl
        rw [ih]
        simp only [hb1, hb2, ↓reduceIte, List.tail_cons]

private theorem getD_map_simpleArgVal (vars : List Nat) (envPack : Word)
    (ts : List FOPTerm) (j x : Nat) (hget : ts[j]? = some (.var x)) :
    (ts.map (simpleArgVal vars envPack)).getD j [] = nthWord (varIndex x vars) envPack := by
  let mapped := ts.map (simpleArgVal vars envPack)
  have h1 : mapped[j]? = some (nthWord (varIndex x vars) envPack) := by
    simp only [mapped, List.getElem?_map, hget]; rfl
  change mapped.getD j [] = nthWord (varIndex x vars) envPack
  simp [List.getD, h1]

mutual
private theorem evalTermFn_dpRec_eq_recOracle (P : FOPProgram) (O : PredicativePathOrder P)
    (f : Fin P.numFuncs) (L : LowerSpec P O (O.rank f)) (vs0 : List Word) (memo : Word)
    (hnonlin : O.isLinear f = false) (lhs : List FOPPat) (vars : List Nat) (envPack : Word)
    (hsafe_env : ∀ (j : Fin (P.arity f)) (y : Nat), O.isSafe f j = true →
      lhs[j.1]? = some (.pvar y) → nthWord (varIndex y vars) envPack = vs0.getD j.1 []) :
    ∀ t : FOPTerm,
      PredicativeTerm P f O.rank O.isSafe O.isLinear (O.normIdxs f) lhs t →
      evalTermFn L.eval (dpRecFn P O f memo) f.1 vars t envPack =
      evalTermFn L.eval (dpRecOracle P O f vs0 memo) f.1 vars t envPack
  | .nil, _ => rfl
  | .var _, _ => rfl
  | .cons0 u, hp => by
      unfold PredicativeTerm at hp
      dsimp only [evalTermFn]
      rw [evalTermFn_dpRec_eq_recOracle P O f L vs0 memo hnonlin lhs vars envPack hsafe_env u hp]
  | .cons1 u, hp => by
      unfold PredicativeTerm at hp
      dsimp only [evalTermFn]
      rw [evalTermFn_dpRec_eq_recOracle P O f L vs0 memo hnonlin lhs vars envPack hsafe_env u hp]
  | .call g args, hp => by
      unfold PredicativeTerm at hp
      rcases hp with ⟨hg, hrk, har, hca⟩ | ⟨rfl, har, _, hnorm, hrest⟩
      · have hne : g ≠ f.1 := fun h => by subst h; exact Nat.lt_irrefl _ hrk
        have hbeq : (g == f.1) = false := beq_false_of_ne hne
        have ih := evalTermListFn_dpRec_eq_recOracle_callArgs P O f L vs0 memo hnonlin lhs vars
          envPack hsafe_env ⟨g, hg⟩ 0 args (by simpa using har) hca
        dsimp only [evalTermFn]
        simp only [ih, hbeq, Bool.false_eq_true, ↓reduceIte]
      · simp only [hnonlin, Bool.false_eq_true, ↓reduceIte] at hrest
        have hsimple : ∀ a ∈ args, a = .nil ∨ ∃ x, a = .var x := by
          intro a ha
          obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp ha
          have hk_ar : k < P.arity f := by rw [← har]; exact hk
          have hget' : args[k]? = some a := by simp [List.getElem?_eq_getElem hk, hget]
          cases hs : O.isSafe f ⟨k, hk_ar⟩
          · rcases (hnorm ⟨k, hk_ar⟩ hs).2 with hnil | ⟨x, hvar, _⟩
            · rw [hnil] at hget'; cases hget'; exact Or.inl rfl
            · rw [hvar] at hget'; cases hget'; exact Or.inr ⟨x, rfl⟩
          · rcases hrest ⟨k, hk_ar⟩ hs with ⟨y, _, hvar⟩
            rw [hvar] at hget'; cases hget'; exact Or.inr ⟨y, rfl⟩
        have he1 := evalTermListFn_simple L.eval (dpRecFn P O f memo) f.1 vars envPack args hsimple
        have he2 := evalTermListFn_simple L.eval (dpRecOracle P O f vs0 memo) f.1 vars envPack args hsimple
        let argVals := args.map (simpleArgVal vars envPack)
        have harg_len : argVals.length = P.arity f := by simp [argVals, har]
        have harg_safe : ∀ j : Fin (P.arity f), O.isSafe f j = true →
            argVals.getD j.1 [] = vs0.getD j.1 [] := by
          intro j hj
          obtain ⟨y, hy_lhs, hy_arg⟩ := hrest j hj
          rw [getD_map_simpleArgVal vars envPack args j.1 y hy_arg]
          exact hsafe_env j y hj hy_lhs
        have horacle : dpRecOracle P O f vs0 memo (encodeWordList argVals) =
            dpRecFn P O f memo (encodeWordList argVals) := by
          classical
          dsimp only [dpRecOracle]
          split_ifs with hcond
          · rfl
          · exact False.elim (hcond ⟨argVals, harg_len, rfl, harg_safe⟩)
        dsimp only [evalTermFn]
        rw [he1, he2]
        have hbeqt : (f.1 == f.1) = true := beq_self_eq_true _
        simp only [↓reduceIte, hbeqt, List.tail_cons]
        exact horacle.symm

private theorem evalTermListFn_dpRec_eq_recOracle_callArgs (P : FOPProgram) (O : PredicativePathOrder P)
    (f : Fin P.numFuncs) (L : LowerSpec P O (O.rank f)) (vs0 : List Word) (memo : Word)
    (hnonlin : O.isLinear f = false) (lhs : List FOPPat) (vars : List Nat) (envPack : Word)
    (hsafe_env : ∀ (j : Fin (P.arity f)) (y : Nat), O.isSafe f j = true →
      lhs[j.1]? = some (.pvar y) → nthWord (varIndex y vars) envPack = vs0.getD j.1 [])
    (g : Fin P.numFuncs) :
    ∀ (j : Nat) (as : List FOPTerm),
      j + as.length = P.arity g →
      PredicativeCallArgs P f O.rank O.isSafe O.isLinear (O.normIdxs f) lhs g j as →
      evalTermListFn L.eval (dpRecFn P O f memo) f.1 vars as envPack =
      evalTermListFn L.eval (dpRecOracle P O f vs0 memo) f.1 vars as envPack
  | _, [], _, _ => rfl
  | j, a :: as, hlen, ⟨ha, has⟩ => by
      have hj : j < P.arity g := by simp only [List.length_cons] at hlen; omega
      have hlen' : j + 1 + as.length = P.arity g := by simp only [List.length_cons] at hlen; omega
      have ih_tail := evalTermListFn_dpRec_eq_recOracle_callArgs P O f L vs0 memo hnonlin lhs vars
        envPack hsafe_env g (j + 1) as hlen' has
      have ha_eq : evalTermFn L.eval (dpRecFn P O f memo) f.1 vars a envPack =
          evalTermFn L.eval (dpRecOracle P O f vs0 memo) f.1 vars a envPack := by
        simp only [hj, ↓reduceDIte] at ha
        cases hs : O.isSafe g ⟨j, hj⟩
        · simp only [hs, Bool.false_eq_true, ↓reduceIte] at ha
          exact evalTermFn_noRec_indep L.eval (dpRecFn P O f memo) (dpRecOracle P O f vs0 memo)
            f.1 vars envPack a (normOnlyTerm_recCallCount_zero P O.rank _ _ f a ha)
        · simp only [hs, ↓reduceIte] at ha
          exact evalTermFn_dpRec_eq_recOracle P O f L vs0 memo hnonlin lhs vars envPack hsafe_env a ha
      dsimp only [evalTermListFn]
      rw [ha_eq, ih_tail]
end

private theorem pvar_env_of_match {lhs : List FOPPat} {vs : List Word} {acc : List (Nat × Word)}
    (hlen : lhs.length = vs.length) (hlin : FOPPat.LinearList lhs)
    (hm : matchPats lhs vs [] = some acc)
    {j y : Nat} (hpat : lhs[j]? = some (.pvar y)) :
    assocToEnv acc y = vs.getD j [] := by
  have hj_lhs : j < lhs.length := (List.getElem?_eq_some_iff.mp hpat).1
  have hj_vs : j < vs.length := by rw [← hlen]; exact hj_lhs
  have hσ := matchPats_sound hlin (fun _ hp => False.elim (List.not_mem_nil hp)) hm
  have hm_eq := congrArg (fun l => l[j]?) hσ
  rw [List.getElem?_eq_getElem hj_vs, List.getElem?_map, hpat, Option.map_some, Option.some.injEq] at hm_eq
  have hget : vs.getD j [] = vs[j] := list_getD_eq_getElem_of_lt vs hj_vs
  rw [hget, hm_eq]; rfl

private theorem dpEvalRules_sound_bound (P : FOPProgram) (O : PredicativePathOrder P)
    (f : Fin P.numFuncs) (L : LowerSpec P O (O.rank f)) (hnonlin : O.isLinear f = false)
    {vs0 args : List Word} {M S c_s d_s c_r d_r : Nat}
    {entries : List (Word × Word)} {memo : Word}
    (hS : maxSafeVec P O f vs0 ≤ S)
    (hmemo : DPMemoInv P O f vs0 M S c_s d_s entries memo)
    (hargs_len : args.length = P.arity f) (hargs_M : maxNormVec P O f args ≤ M)
    (hargs_safe : ∀ j : Fin (P.arity f), O.isSafe f j = true → args.getD j.1 [] = vs0.getD j.1 [])
    (hc_r : ∀ r ∈ P.rules f, ∀ M', predTermAdd P O L.c0 L.d0 r.rhs M' ≤ c_r * (M' + 1) ^ d_r) :
    ∀ rs : List FOPRule, (∀ r ∈ rs, r ∈ P.rules f) →
      (dpEvalRules P O f L.eval memo (encodeWordList args) rs = [] ∨
       dpEvalRules P O f L.eval memo (encodeWordList args) rs = [false] ∨
       ∃ v, dpEvalRules P O f L.eval memo (encodeWordList args) rs = true :: v) ∧
      (∀ v, dpEvalRules P O f L.eval memo (encodeWordList args) rs = true :: v →
        v.length ≤ max S (S + c_s * (M + 1) ^ d_s) + c_r * (M + 1) ^ d_r ∧
        ∃ r σ, findRule rs args = some (r, σ) ∧ EvalFOP P r.rhs σ v) ∧
      (dpEvalRules P O f L.eval memo (encodeWordList args) rs = [false] →
        ∀ r σ, findRule rs args = some (r, σ) → ∀ v, ¬ EvalFOP P r.rhs σ v)
  | [], _ => ⟨Or.inr (Or.inl rfl), (fun _ h => by cases h), (fun _ _ _ hf => by cases hf)⟩
  | r :: rest, hrs => by
      have hr : r ∈ P.rules f := hrs r List.mem_cons_self
      have hwf := P.rules_wf f r hr
      have hpred := (O.rule_predicative f r hr).1
      have hcalls := predicativeTerm_callsAllowed P O f r.lhs r.rhs hpred
      have hchk : checkPatsAt r.lhs 0 (encodeWordList args) = checkPats r.lhs args :=
        checkPatsAt_encodeWordList (by rw [hwf.1, hargs_len])
      cases hm : matchPats r.lhs args [] with
      | none =>
          have hnc : checkPats r.lhs args = false := Bool.eq_false_iff.mpr fun hc => by
            obtain ⟨acc, hm'⟩ := (checkPats_iff_matchPats r.lhs args []).mp hc
            rw [hm] at hm'; cases hm'
          have ih := dpEvalRules_sound_bound P O f L hnonlin hS hmemo hargs_len hargs_M hargs_safe hc_r
            rest (fun q hq => hrs q (List.mem_cons_of_mem _ hq))
          have hstep : dpEvalRules P O f L.eval memo (encodeWordList args) (r :: rest) =
              dpEvalRules P O f L.eval memo (encodeWordList args) rest := by
            dsimp only [dpEvalRules]
            rw [hchk, hnc]
            rfl
          rw [hstep]
          refine ⟨ih.1, fun v hv => ?_, fun hf r' σ' hfind => ?_⟩
          · obtain ⟨hv_bd, r', σ', hfind', hev'⟩ := ih.2.1 v hv
            exact ⟨hv_bd, r', σ', by simpa [findRule, hm] using hfind', hev'⟩
          · dsimp only [findRule] at hfind
            rw [hm] at hfind
            exact ih.2.2 hf r' σ' hfind
      | some acc =>
          have hc : checkPats r.lhs args = true :=
            (checkPats_iff_matchPats r.lhs args []).mpr ⟨acc, hm⟩
          have hstep : dpEvalRules P O f L.eval memo (encodeWordList args) (r :: rest) =
              evalTermFn L.eval (dpRecFn P O f memo) f.1 (FOPPat.listVars r.lhs) r.rhs
                (extractVarsPack r.lhs (FOPPat.listVars r.lhs) (encodeWordList args)) := by
            dsimp only [dpEvalRules]
            rw [hchk, hc]
            rfl
          let vars := FOPPat.listVars r.lhs
          let envPack := extractVarsPack r.lhs vars (encodeWordList args)
          have henv : ∀ x, nthWord (varIndex x vars) envPack = assocToEnv acc x :=
            nthWord_extractVarsPack_all (by rw [hwf.1, hargs_len]) hwf.2.1 hm
          have hsafe_env : ∀ (j : Fin (P.arity f)) (y : Nat), O.isSafe f j = true →
              r.lhs[j.1]? = some (.pvar y) → nthWord (varIndex y vars) envPack = vs0.getD j.1 [] := by
            intro j y hj hy
            rw [henv y, pvar_env_of_match (by rw [hwf.1, hargs_len]) hwf.2.1 hm hy]
            exact hargs_safe j hj
          have hdp_eq := evalTermFn_dpRec_eq_recOracle P O f L vs0 memo hnonlin r.lhs vars envPack
            hsafe_env r.rhs hpred
          have hsnd := evalTermFn_sound P O f L (dpRecOracle P O f vs0 memo)
            (dpRecOracle_tag O f hmemo) (dpRecOracle_some O f hmemo)
            (dpRecOracle_none O f hmemo) vars envPack (assocToEnv acc) henv
            r.rhs hwf.2.2 hcalls
          have hS_args : maxSafeVec P O f args ≤ S := by
            apply maxSafeVec_le O f args S
            intro j hj
            rw [hargs_safe j hj]
            exact Nat.le_trans (safe_arg_le_maxSafeVec O f vs0 j hj) hS
          obtain ⟨hbN, hbS⟩ := assocToEnv_bounds_of_match O f hwf.1 hargs_len hwf.2.1 hm hargs_M hS_args
          have hvarN : ∀ x, varBoundInLHS r.lhs x = true →
              varIsSafeInLHS r.lhs (fun j => if hj : j < P.arity f then O.isSafe f ⟨j, hj⟩ else true)
                x = false →
              (nthWord (varIndex x vars) envPack).length ≤ M := fun x h1 h2 => by
            rw [henv x]; exact hbN x h1 h2
          have hvarS : ∀ x, varBoundInLHS r.lhs x = true →
              (nthWord (varIndex x vars) envPack).length ≤ max M S := fun x h1 => by
            rw [henv x]; exact hbS x h1
          rw [hstep, hdp_eq]
          refine ⟨hsnd.1, fun v hv => ?_, fun hf r' σ' hfind => ?_⟩
          · have hbd := evalTermFn_safe_bound P O f L (dpRecOracle P O f vs0 memo) vars envPack
              r.lhs M S (S + c_s * (M + 1) ^ d_s) hvarN hvarS
              (dpRecOracle_len O f hmemo) r.rhs v hpred hv
            have hstep_bd := hc_r r hr M
            refine ⟨by omega, r, assocToEnv acc, ?_, hsnd.2.1 v hv⟩
            dsimp only [findRule]; rw [hm]
          · dsimp only [findRule] at hfind
            rw [hm] at hfind
            cases Option.some.inj hfind
            exact hsnd.2.2 hf

private theorem dpEvalRules_complete_of_ready (P : FOPProgram) (O : PredicativePathOrder P)
    (f : Fin P.numFuncs) (L : LowerSpec P O (O.rank f)) (hnonlin : O.isLinear f = false)
    {vs0 args : List Word} {M S c_s d_s : Nat}
    {entries : List (Word × Word)} {memo : Word}
    (hmemo : DPMemoInv P O f vs0 M S c_s d_s entries memo)
    (hargs_len : args.length = P.arity f)
    (hargs_safe : ∀ j : Fin (P.arity f), O.isSafe f j = true → args.getD j.1 [] = vs0.getD j.1 [])
    (recReady : List Word → Prop)
    (hready_ok : ∀ subvs, subvs.length = P.arity f → recReady subvs →
      (∀ j : Fin (P.arity f), O.isSafe f j = true → subvs.getD j.1 [] = vs0.getD j.1 []) ∧
      lookupMemo memo (encodeWordList (normProject P O f subvs)) ≠ [])
    (hstep_ready : ∀ r ∈ P.rules f, ∀ σ : Nat → Word,
      args = r.lhs.map (evalPatWord σ) →
      (∀ (j : Fin (P.arity f)) (y : Nat), O.isSafe f j = true →
        r.lhs[j.1]? = some (.pvar y) → σ y = vs0.getD j.1 []) →
      TermRecReady P f.1 recReady σ r.rhs) :
    ∀ rs : List FOPRule, (∀ r ∈ rs, r ∈ P.rules f) →
      dpEvalRules P O f L.eval memo (encodeWordList args) rs ≠ []
  | [], _ => by simp [dpEvalRules]
  | r :: rest, hrs => by
      have hr : r ∈ P.rules f := hrs r List.mem_cons_self
      have hwf := P.rules_wf f r hr
      have hpred := (O.rule_predicative f r hr).1
      have hcalls := predicativeTerm_callsAllowed P O f r.lhs r.rhs hpred
      have hchk : checkPatsAt r.lhs 0 (encodeWordList args) = checkPats r.lhs args :=
        checkPatsAt_encodeWordList (by rw [hwf.1, hargs_len])
      cases hm : matchPats r.lhs args [] with
      | none =>
          have hnc : checkPats r.lhs args = false := Bool.eq_false_iff.mpr fun hc => by
            obtain ⟨acc, hm'⟩ := (checkPats_iff_matchPats r.lhs args []).mp hc
            rw [hm] at hm'; cases hm'
          have hst : dpEvalRules P O f L.eval memo (encodeWordList args) (r :: rest) =
              dpEvalRules P O f L.eval memo (encodeWordList args) rest := by
            dsimp only [dpEvalRules]; rw [hchk, hnc]; rfl
          rw [hst]
          exact dpEvalRules_complete_of_ready P O f L hnonlin hmemo hargs_len hargs_safe recReady
            hready_ok hstep_ready rest fun q hq => hrs q (List.mem_cons_of_mem _ hq)
      | some acc =>
          have hc : checkPats r.lhs args = true :=
            (checkPats_iff_matchPats r.lhs args []).mpr ⟨acc, hm⟩
          have hst : dpEvalRules P O f L.eval memo (encodeWordList args) (r :: rest) =
              evalTermFn L.eval (dpRecFn P O f memo) f.1 (FOPPat.listVars r.lhs) r.rhs
                (extractVarsPack r.lhs (FOPPat.listVars r.lhs) (encodeWordList args)) := by
            dsimp only [dpEvalRules]; rw [hchk, hc]; rfl
          let vars := FOPPat.listVars r.lhs
          let envPack := extractVarsPack r.lhs vars (encodeWordList args)
          have henv : ∀ x, nthWord (varIndex x vars) envPack = assocToEnv acc x :=
            nthWord_extractVarsPack_all (by rw [hwf.1, hargs_len]) hwf.2.1 hm
          have hsafe_σ : ∀ (j : Fin (P.arity f)) (y : Nat), O.isSafe f j = true →
              r.lhs[j.1]? = some (.pvar y) → assocToEnv acc y = vs0.getD j.1 [] := by
            intro j y hj hy
            rw [pvar_env_of_match (by rw [hwf.1, hargs_len]) hwf.2.1 hm hy]
            exact hargs_safe j hj
          have hsafe_env : ∀ (j : Fin (P.arity f)) (y : Nat), O.isSafe f j = true →
              r.lhs[j.1]? = some (.pvar y) → nthWord (varIndex y vars) envPack = vs0.getD j.1 [] := by
            intro j y hj hy
            rw [henv y]
            exact hsafe_σ j y hj hy
          have hdp_eq := evalTermFn_dpRec_eq_recOracle P O f L vs0 memo hnonlin r.lhs vars envPack
            hsafe_env r.rhs hpred
          have hσ_sound := matchPats_sound hwf.2.1 (fun _ hp => False.elim (List.not_mem_nil hp)) hm
          have htr := hstep_ready r hr (assocToEnv acc) hσ_sound hsafe_σ
          have hrec_r : ∀ subvs, subvs.length = P.arity f → recReady subvs →
              dpRecOracle P O f vs0 memo (encodeWordList subvs) ≠ [] := by
            intro subvs hsub_len hsub_rd
            obtain ⟨hsafe_sub, hlu_sub⟩ := hready_ok subvs hsub_len hsub_rd
            classical
            dsimp only [dpRecOracle]
            split_ifs with hcond
            · simpa only [dpRecFn, normProjectPack_eq] using hlu_sub
            · exact False.elim (hcond ⟨subvs, hsub_len, rfl, hsafe_sub⟩)
          rw [hst, hdp_eq]
          exact evalTermFn_complete P O f L (dpRecOracle P O f vs0 memo) recReady
            (dpRecOracle_tag O f hmemo) (dpRecOracle_some O f hmemo)
            (dpRecOracle_none O f hmemo) hrec_r vars envPack (assocToEnv acc) henv
            r.rhs hwf.2.2 hcalls htr

private theorem dpSweepStep_preserves_inv (P : FOPProgram) (O : PredicativePathOrder P)
    (f : Fin P.numFuncs) (L : LowerSpec P O (O.rank f)) (hnonlin : O.isLinear f = false)
    {vs0 : List Word} {M S k c_r d_r : Nat}
    {entriesRead entriesAcc : List (Word × Word)} {readMemo accMemo : Word}
    (_hvs0_len : vs0.length = P.arity f) (hM : maxNormVec P O f vs0 ≤ M) (hS : maxSafeVec P O f vs0 ≤ S)
    (hread : DPMemoInv P O f vs0 M S (k * c_r) d_r entriesRead readMemo)
    (hacc : DPMemoInv P O f vs0 M S ((k + 1) * c_r) d_r entriesAcc accMemo)
    (hc_r : ∀ r ∈ P.rules f, ∀ M', predTermAdd P O L.c0 L.d0 r.rhs M' ≤ c_r * (M' + 1) ^ d_r)
    {key : List Word} (hkey_mem : key ∈ allTuplesOfVs P O f vs0) :
    ∃ entriesNext : List (Word × Word),
      entriesNext.length ≤ entriesAcc.length + 1 ∧
      (∀ q ∈ entriesAcc, q ∈ entriesNext) ∧
      DPMemoInv P O f vs0 M S ((k + 1) * c_r) d_r entriesNext
        (dpSweepStep P O f L.eval (encodeWordList vs0) readMemo (encodeWordList key) accMemo) := by
  dsimp only [dpSweepStep]
  split_ifs with hlu hres
  · exact ⟨entriesAcc, Nat.le_succ _, fun _ h => h, hacc⟩
  · have hkey_bd := (allTuplesOfVs_poly_bounds P O f vs0 M hM).2.1 key hkey_mem
    have hkey_len : key.length = (O.normIdxs f).length := hkey_bd.1
    let args := mergeNormSafe P O f vs0 key
    have hargs_len : args.length = P.arity f := by simp [args]
    have hargs_pack : mergeArgsPack P O f (encodeWordList vs0) (encodeWordList key) =
        encodeWordList args := by
      simp [args, mergeArgsPack_eq P O f vs0 key]
    have hargs_safe : ∀ j : Fin (P.arity f), O.isSafe f j = true →
        args.getD j.1 [] = vs0.getD j.1 [] := fun j hj =>
      mergeNormSafe_safe P O f vs0 key j hj
    have hargs_M : maxNormVec P O f args ≤ M := by
      apply maxNormVec_le O f args M
      intro i hi
      dsimp only [args]
      rw [mergeNormSafe_norm P O f vs0 key i hi]
      have hidx_mem : i.1 ∈ O.normIdxs f := (O.normIdxs_wf f i.1).mpr ⟨i.2, hi⟩
      cases hget : key[(O.normIdxs f).idxOf i.1]? with
      | none => simp [List.getD, hget]
      | some w =>
          simp only [List.getD, hget]
          exact hkey_bd.2 w (List.mem_of_getElem? hget)
    have hrules := dpEvalRules_sound_bound P O f L hnonlin hS hread hargs_len hargs_M hargs_safe hc_r
      (P.rules f) (fun _ h => h)
    rw [hargs_pack] at hres ⊢
    set resVal := dpEvalRules P O f L.eval readMemo (encodeWordList args) (P.rules f)
    have hres_ne : resVal ≠ [] := fun h => hres (by simp [resVal, h])
    rcases hrules.1 with hnil | hfalse | ⟨v, hv⟩
    · exact False.elim (hres_ne hnil)
    · refine ⟨(encodeWordList key, [false]) :: entriesAcc, by simp, fun q hq => List.mem_cons_of_mem _ hq,
        ?_, fun p hp => ?_⟩
      · have hfe : resVal = [false] := hfalse
        rw [← hfe, hacc.1]
        rfl
      · rcases List.mem_cons.mp hp with rfl | hp_old
        · refine ⟨key, rfl, hkey_mem, Or.inl rfl, (fun _ h => by cases h), fun _ v hev => ?_⟩
          rw [evalFOP_call_wordToTerm_iff] at hev
          rcases hev with ⟨r, σ, hfind, hrhs⟩
          exact hrules.2.2 hfalse r σ hfind v hrhs
        · exact hacc.2 p hp_old
    · refine ⟨(encodeWordList key, true :: v) :: entriesAcc, by simp, fun q hq => List.mem_cons_of_mem _ hq,
        ?_, fun p hp => ?_⟩
      · have hve : resVal = true :: v := hv
        rw [← hve, hacc.1]
        rfl
      · rcases List.mem_cons.mp hp with rfl | hp_old
        · obtain ⟨hv_bd, r, σ, hfind, hrhs⟩ := hrules.2.1 v hv
          have hv_bd' : v.length ≤ S + (k + 1) * c_r * (M + 1) ^ d_r := by
            have hmx : max S (S + k * c_r * (M + 1) ^ d_r) = S + k * c_r * (M + 1) ^ d_r := by omega
            rw [hmx] at hv_bd
            rw [Nat.add_mul, Nat.one_mul, Nat.add_mul]
            omega
          refine ⟨key, rfl, hkey_mem, Or.inr ⟨v, rfl, hv_bd'⟩, (fun v' hv' => ?_), (fun h => by cases h)⟩
          cases hv'
          exact evalFOP_call_wordToTerm_iff.mpr ⟨r, σ, hfind, hrhs⟩
        · exact hacc.2 p hp_old
  · exact ⟨entriesAcc, Nat.le_succ _, fun _ h => h, hacc⟩

private theorem dpSweepOnce_preserves_inv (P : FOPProgram) (O : PredicativePathOrder P)
    (f : Fin P.numFuncs) (L : LowerSpec P O (O.rank f)) (hnonlin : O.isLinear f = false)
    {vs0 : List Word} {M S k c_r d_r : Nat}
    {entriesRead : List (Word × Word)} {readMemo : Word}
    (hvs0_len : vs0.length = P.arity f) (hM : maxNormVec P O f vs0 ≤ M) (hS : maxSafeVec P O f vs0 ≤ S)
    (hread : DPMemoInv P O f vs0 M S (k * c_r) d_r entriesRead readMemo)
    (hc_r : ∀ r ∈ P.rules f, ∀ M', predTermAdd P O L.c0 L.d0 r.rhs M' ≤ c_r * (M' + 1) ^ d_r) :
    ∃ entriesNext : List (Word × Word),
      entriesNext.length ≤ entriesRead.length + (allTuplesOfVs P O f vs0).length ∧
      (∀ q ∈ entriesRead, q ∈ entriesNext) ∧
      DPMemoInv P O f vs0 M S ((k + 1) * c_r) d_r entriesNext
        (dpSweepOnce P O f L.eval (encodeWordList vs0) readMemo) := by
  have hfold : ∀ (keys : List (List Word)), (∀ key ∈ keys, key ∈ allTuplesOfVs P O f vs0) →
      ∀ (entriesAcc : List (Word × Word)) (accMemo : Word),
        DPMemoInv P O f vs0 M S ((k + 1) * c_r) d_r entriesAcc accMemo →
        ∃ entriesNext : List (Word × Word),
          entriesNext.length ≤ entriesAcc.length + keys.length ∧
          (∀ q ∈ entriesAcc, q ∈ entriesNext) ∧
          DPMemoInv P O f vs0 M S ((k + 1) * c_r) d_r entriesNext
            ((keys.map encodeWordList).foldl
              (fun acc keyEnc => dpSweepStep P O f L.eval (encodeWordList vs0) readMemo keyEnc acc)
              accMemo) := by
    intro keys
    induction keys with
    | nil => intro _ entriesAcc accMemo hacc; exact ⟨entriesAcc, by simp, fun _ h => h, hacc⟩
    | cons key rest ih =>
        intro hkeys entriesAcc accMemo hacc
        obtain ⟨entriesMid, hmid_len, hmid_sub, hmid_inv⟩ :=
          dpSweepStep_preserves_inv P O f L hnonlin hvs0_len hM hS hread hacc hc_r
            (hkeys key List.mem_cons_self)
        obtain ⟨entriesEnd, hend_len, hend_sub, hend_inv⟩ :=
          ih (fun k' hk' => hkeys k' (List.mem_cons_of_mem _ hk')) entriesMid _ hmid_inv
        refine ⟨entriesEnd, by simp only [List.length_cons]; omega,
          fun q hq => hend_sub q (hmid_sub q hq), ?_⟩
        simpa only [List.map_cons, List.foldl_cons] using hend_inv
  have hread' : DPMemoInv P O f vs0 M S ((k + 1) * c_r) d_r entriesRead readMemo :=
    dpMemoInv_mono_cs (Nat.le_succ k |> fun h => Nat.mul_le_mul_right c_r h) hread
  have hcan : canonVec (P.arity f) (encodeWordList vs0) = vs0 :=
    canonVec_encodeWordList (P.arity f) vs0 hvs0_len
  dsimp only [dpSweepOnce]
  rw [hcan]
  exact hfold (allTuplesOfVs P O f vs0) (fun _ h => h) entriesRead readMemo hread'

private theorem lookupMemo_ne_nil_of_sub {P : FOPProgram} {O : PredicativePathOrder P}
    {f : Fin P.numFuncs} {vs0 : List Word} {M S c1 c2 d_s : Nat}
    {entries1 entries2 : List (Word × Word)} {memo1 memo2 : Word}
    (h1 : DPMemoInv P O f vs0 M S c1 d_s entries1 memo1)
    (h2 : DPMemoInv P O f vs0 M S c2 d_s entries2 memo2)
    (hsub : ∀ q ∈ entries1, q ∈ entries2) {ws : Word}
    (hne : lookupMemo memo1 ws ≠ []) :
    lookupMemo memo2 ws ≠ [] := by
  have hne1 := dpMemoInv_entries_ne_nil h1
  have hne2 := dpMemoInv_entries_ne_nil h2
  rw [h1.1, lookupMemo_encode_eq entries1 ws hne1] at hne
  rw [h2.1, lookupMemo_encode_eq entries2 ws hne2]
  cases hf1 : entries1.find? (fun p => ws == p.1) with
  | none => simp [hf1] at hne
  | some p =>
      have hp_mem2 : p ∈ entries2 := hsub p (List.mem_of_find?_eq_some hf1)
      have hp_beq : (ws == p.1) = true := List.find?_some (p := fun q : Word × Word => ws == q.1) hf1
      cases hf2 : entries2.find? (fun q => ws == q.1) with
      | none => exact False.elim ((List.find?_eq_none.mp hf2 p hp_mem2) hp_beq)
      | some p2 =>
          simp only
          exact hne2 p2 (List.mem_of_find?_eq_some hf2)

private theorem dpSweep_foldl_preserves (P : FOPProgram) (O : PredicativePathOrder P)
    (f : Fin P.numFuncs) (L : LowerSpec P O (O.rank f)) (hnonlin : O.isLinear f = false)
    {vs0 : List Word} {M S k c_r d_r : Nat}
    {entriesRead : List (Word × Word)} {readMemo : Word}
    (hvs0_len : vs0.length = P.arity f) (hM : maxNormVec P O f vs0 ≤ M) (hS : maxSafeVec P O f vs0 ≤ S)
    (hread : DPMemoInv P O f vs0 M S (k * c_r) d_r entriesRead readMemo)
    (hc_r : ∀ r ∈ P.rules f, ∀ M', predTermAdd P O L.c0 L.d0 r.rhs M' ≤ c_r * (M' + 1) ^ d_r) :
    ∀ (keys : List (List Word)), (∀ key ∈ keys, key ∈ allTuplesOfVs P O f vs0) →
      ∀ (entriesAcc : List (Word × Word)) (accMemo : Word),
        DPMemoInv P O f vs0 M S ((k + 1) * c_r) d_r entriesAcc accMemo →
        ∃ entriesNext : List (Word × Word),
          entriesNext.length ≤ entriesAcc.length + keys.length ∧
          (∀ q ∈ entriesAcc, q ∈ entriesNext) ∧
          DPMemoInv P O f vs0 M S ((k + 1) * c_r) d_r entriesNext
            ((keys.map encodeWordList).foldl
              (fun acc keyEnc => dpSweepStep P O f L.eval (encodeWordList vs0) readMemo keyEnc acc)
              accMemo)
  | [], _, entriesAcc, accMemo, hacc => ⟨entriesAcc, by simp, fun _ h => h, hacc⟩
  | key :: rest, hkeys, entriesAcc, accMemo, hacc => by
      obtain ⟨entriesMid, _, hmid_sub, hmid_inv⟩ :=
        dpSweepStep_preserves_inv P O f L hnonlin hvs0_len hM hS hread hacc hc_r
          (hkeys key List.mem_cons_self)
      obtain ⟨entriesEnd, hend_len, hend_sub, hend_inv⟩ :=
        dpSweep_foldl_preserves P O f L hnonlin hvs0_len hM hS hread hc_r
          rest (fun k' hk' => hkeys k' (List.mem_cons_of_mem _ hk')) entriesMid _ hmid_inv
      refine ⟨entriesEnd, by simp only [List.length_cons]; omega,
        fun q hq => hend_sub q (hmid_sub q hq), ?_⟩
      simpa only [List.map_cons, List.foldl_cons] using hend_inv

private theorem mem_wordSuffixes_evalPatWord_of_hasVar (σ : Nat → Word) {x : Nat} :
    ∀ {p : FOPPat}, p.hasVar x = true → σ x ∈ wordSuffixes (evalPatWord σ p)
  | .pvar y, h => by
      simp only [FOPPat.hasVar, beq_iff_eq] at h
      subst h
      exact self_mem_wordSuffixes _
  | .pnil, h => by simp [FOPPat.hasVar] at h
  | .pcons0 p, h =>
      List.mem_cons_of_mem _ (mem_wordSuffixes_evalPatWord_of_hasVar σ h)
  | .pcons1 p, h =>
      List.mem_cons_of_mem _ (mem_wordSuffixes_evalPatWord_of_hasVar σ h)

private theorem evalFOPList_getD_nil {P : FOPProgram} {σ : Nat → Word} :
    ∀ {ts : List FOPTerm} {vs : List Word} {j : Nat},
      EvalFOPList P ts σ vs → ts[j]? = some .nil → vs.getD j [] = []
  | _ :: _, _ :: _, 0, .cons ht _, hget => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      cases ht
      rfl
  | _ :: _, _ :: _, j + 1, .cons _ hts, hget => by
      simp only [List.getElem?_cons_succ] at hget
      simpa only [List.getD_cons_succ] using evalFOPList_getD_nil hts hget

private theorem evalFOPList_getD_var {P : FOPProgram} {σ : Nat → Word} :
    ∀ {ts : List FOPTerm} {vs : List Word} {j x : Nat},
      EvalFOPList P ts σ vs → ts[j]? = some (.var x) → vs.getD j [] = σ x
  | _ :: _, _ :: _, 0, x, .cons ht _, hget => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      cases ht
      rfl
  | _ :: _, _ :: _, j + 1, x, .cons _ hts, hget => by
      simp only [List.getElem?_cons_succ] at hget
      simpa only [List.getD_cons_succ] using evalFOPList_getD_var hts hget

private theorem termListRecReady_of_simple (P : FOPProgram) (fIdx : Nat) (Q : List Word → Prop)
    (σ : Nat → Word) :
    ∀ ts : List FOPTerm, (∀ a ∈ ts, a = .nil ∨ ∃ x, a = .var x) → TermListRecReady P fIdx Q σ ts
  | [], _ => trivial
  | a :: as, h => by
      have ha := h a List.mem_cons_self
      have h1 : TermRecReady P fIdx Q σ a := by
        rcases ha with rfl | ⟨_, rfl⟩ <;> trivial
      exact ⟨h1, termListRecReady_of_simple P fIdx Q σ as fun b hb => h b (List.mem_cons_of_mem _ hb)⟩

mutual
private theorem termRecReady_mono {P : FOPProgram} {fIdx : Nat} {Q₁ Q₂ : List Word → Prop}
    (himp : ∀ ws, Q₁ ws → Q₂ ws) {ρ : Nat → Word} :
    ∀ t : FOPTerm, TermRecReady P fIdx Q₁ ρ t → TermRecReady P fIdx Q₂ ρ t
  | .nil, h => h
  | .var _, h => h
  | .cons0 u, h => termRecReady_mono himp u h
  | .cons1 u, h => termRecReady_mono himp u h
  | .call _ args, ⟨ha, hrec⟩ =>
      ⟨termListRecReady_mono himp args ha, fun hg vs hev => himp vs (hrec hg vs hev)⟩

private theorem termListRecReady_mono {P : FOPProgram} {fIdx : Nat} {Q₁ Q₂ : List Word → Prop}
    (himp : ∀ ws, Q₁ ws → Q₂ ws) {ρ : Nat → Word} :
    ∀ ts : List FOPTerm, TermListRecReady P fIdx Q₁ ρ ts → TermListRecReady P fIdx Q₂ ρ ts
  | [], h => h
  | t :: ts, ⟨ht, hts⟩ => ⟨termRecReady_mono himp t ht, termListRecReady_mono himp ts hts⟩
end

mutual
private theorem predicativeTerm_recReady_of_dp (P : FOPProgram) (O : PredicativePathOrder P)
    (f : Fin P.numFuncs) (hnonlin : O.isLinear f = false) (vs0 args : List Word) (M k : Nat)
    (r : FOPRule) (hr : r ∈ P.rules f) (σ : Nat → Word)
    (hargs_len : args.length = P.arity f)
    (hargs_sound : args = r.lhs.map (evalPatWord σ))
    (hargs_norm_mem : ∀ p ∈ O.normIdxs f, args.getD p [] ∈ allNormSuffixes P O f vs0)
    (hargs_M : maxNormVec P O f args ≤ M)
    (hsafe_σ : ∀ (j : Fin (P.arity f)) (y : Nat), O.isSafe f j = true →
      r.lhs[j.1]? = some (.pvar y) → σ y = vs0.getD j.1 [])
    (hlex_k : lexCode M (normLengths P O f args) < k + 1) :
    ∀ t : FOPTerm,
      PredicativeTerm P f O.rank O.isSafe O.isLinear (O.normIdxs f) r.lhs t →
      TermRecReady P f.1 (fun subvs =>
        subvs.length = P.arity f ∧
        (∀ j : Fin (P.arity f), O.isSafe f j = true → subvs.getD j.1 [] = vs0.getD j.1 []) ∧
        normProject P O f subvs ∈ allTuplesOfVs P O f vs0 ∧
        lexCode M ((normProject P O f subvs).map List.length) < k) σ t
  | .nil, _ => trivial
  | .var _, _ => trivial
  | .cons0 u, hp => predicativeTerm_recReady_of_dp P O f hnonlin vs0 args M k r hr σ
      hargs_len hargs_sound hargs_norm_mem hargs_M hsafe_σ hlex_k u hp
  | .cons1 u, hp => predicativeTerm_recReady_of_dp P O f hnonlin vs0 args M k r hr σ
      hargs_len hargs_sound hargs_norm_mem hargs_M hsafe_σ hlex_k u hp
  | .call g subargs, hp => by
      unfold PredicativeTerm at hp
      dsimp only [TermRecReady]
      rcases hp with ⟨hg, hrk, har, hca⟩ | ⟨rfl, har, hdec, hnorm, hrest⟩
      · have hne : g ≠ f.1 := fun h => by subst h; exact Nat.lt_irrefl _ hrk
        exact ⟨predicativeCallArgs_recReady_of_dp P O f hnonlin vs0 args M k r hr σ
          hargs_len hargs_sound hargs_norm_mem hargs_M hsafe_σ hlex_k ⟨g, hg⟩ 0 subargs
          (by simpa using har) hca, fun heq => False.elim (hne heq)⟩
      · simp only [hnonlin, Bool.false_eq_true, ↓reduceIte] at hrest
        have hsimple : ∀ a ∈ subargs, a = .nil ∨ ∃ x, a = .var x := by
          intro a ha
          obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp ha
          have hk_ar : idx < P.arity f := by rw [← har]; exact hidx
          have hget' : subargs[idx]? = some a := by simp [List.getElem?_eq_getElem hidx, hget]
          cases hs : O.isSafe f ⟨idx, hk_ar⟩
          · rcases (hnorm ⟨idx, hk_ar⟩ hs).2 with hnil | ⟨x, hvar, _⟩
            · rw [hnil] at hget'; cases hget'; exact Or.inl rfl
            · rw [hvar] at hget'; cases hget'; exact Or.inr ⟨x, rfl⟩
          · rcases hrest ⟨idx, hk_ar⟩ hs with ⟨y, _, hvar⟩
            rw [hvar] at hget'; cases hget'; exact Or.inr ⟨y, rfl⟩
        let Q : List Word → Prop := fun subvs =>
          subvs.length = P.arity f ∧
          (∀ j : Fin (P.arity f), O.isSafe f j = true → subvs.getD j.1 [] = vs0.getD j.1 []) ∧
          normProject P O f subvs ∈ allTuplesOfVs P O f vs0 ∧
          lexCode M ((normProject P O f subvs).map List.length) < k
        have htl_ready : TermListRecReady P f.1 Q σ subargs :=
          termListRecReady_of_simple P f.1 Q σ subargs hsimple
        refine ⟨htl_ready, fun _ subvs hev_sub => ?_⟩
        have hwf := P.rules_wf f r hr
        have hdec_step := decLex_step P O f hwf.1 hargs_len hargs_sound hargs_M har hdec hnorm hev_sub
        have hsub_safe : ∀ j : Fin (P.arity f), O.isSafe f j = true →
            subvs.getD j.1 [] = vs0.getD j.1 [] := by
          intro j hj
          obtain ⟨y, hy_lhs, hy_arg⟩ := hrest j hj
          rw [evalFOPList_getD_var hev_sub hy_arg]
          exact hsafe_σ j y hj hy_lhs
        have hnorm_ne : O.normIdxs f ≠ [] := by
          rcases hdec with ⟨idx, _⟩
          intro hem
          have hlt : idx.1 < ([] : List Nat).length := by rw [← hem]; exact idx.2
          simp at hlt
        have hproj_mem : normProject P O f subvs ∈ allTuplesOfVs P O f vs0 := by
          dsimp only [allTuplesOfVs]
          rw [mem_cartesianPow]
          refine ⟨by simp [normProject], fun w hw => ?_⟩
          simp only [normProject, List.mem_map] at hw
          rcases hw with ⟨idx, hidx_mem, rfl⟩
          obtain ⟨hi, hs⟩ := (O.normIdxs_wf f idx).mp hidx_mem
          rcases (hnorm ⟨idx, hi⟩ hs).2 with hnil | ⟨x, hvar, hbd, hns⟩
          · rw [evalFOPList_getD_nil hev_sub hnil]
            exact nil_mem_allNormSuffixes P O f vs0 hnorm_ne
          · rw [evalFOPList_getD_var hev_sub hvar]
            obtain ⟨j, hjS, hjHas⟩ := varIsSafeInLHS_false_implies_norm_idx P O f hwf.1 hbd hns
            have hj_mem : j.1 ∈ O.normIdxs f := (O.normIdxs_wf f j.1).mpr ⟨j.2, hjS⟩
            have harg_j : args.getD j.1 [] ∈ allNormSuffixes P O f vs0 := hargs_norm_mem j.1 hj_mem
            have hj_ar : j.1 < args.length := by rw [hargs_len]; exact j.2
            have hj_lhs : j.1 < r.lhs.length := by rw [hwf.1]; exact j.2
            have hpat_eq : args.getD j.1 [] = evalPatWord σ r.lhs[j.1] := by
              have hm_eq := congrArg (fun l => l[j.1]?) hargs_sound
              rw [List.getElem?_eq_getElem hj_ar, List.getElem?_map,
                List.getElem?_eq_getElem hj_lhs, Option.map_some] at hm_eq
              simp [List.getD, List.getElem?_eq_getElem hj_ar, Option.some.inj hm_eq]
            have hsub_suf := mem_wordSuffixes_evalPatWord_of_hasVar σ hjHas
            rw [← hpat_eq] at hsub_suf
            exact suffix_closed_allNormSuffixes P O f vs0 harg_j hsub_suf
        have hlex_sub : lexCode M ((normProject P O f subvs).map List.length) < k := by
          rw [← normLengths_eq_normProject_map P O f subvs]
          have hlt := hdec_step.2.2
          omega
        exact ⟨hdec_step.1, hsub_safe, hproj_mem, hlex_sub⟩

private theorem predicativeCallArgs_recReady_of_dp (P : FOPProgram) (O : PredicativePathOrder P)
    (f : Fin P.numFuncs) (hnonlin : O.isLinear f = false) (vs0 args : List Word) (M k : Nat)
    (r : FOPRule) (hr : r ∈ P.rules f) (σ : Nat → Word)
    (hargs_len : args.length = P.arity f)
    (hargs_sound : args = r.lhs.map (evalPatWord σ))
    (hargs_norm_mem : ∀ p ∈ O.normIdxs f, args.getD p [] ∈ allNormSuffixes P O f vs0)
    (hargs_M : maxNormVec P O f args ≤ M)
    (hsafe_σ : ∀ (j : Fin (P.arity f)) (y : Nat), O.isSafe f j = true →
      r.lhs[j.1]? = some (.pvar y) → σ y = vs0.getD j.1 [])
    (hlex_k : lexCode M (normLengths P O f args) < k + 1)
    (g : Fin P.numFuncs) :
    ∀ (j : Nat) (ts : List FOPTerm),
      j + ts.length = P.arity g →
      PredicativeCallArgs P f O.rank O.isSafe O.isLinear (O.normIdxs f) r.lhs g j ts →
      TermListRecReady P f.1 (fun subvs =>
        subvs.length = P.arity f ∧
        (∀ j : Fin (P.arity f), O.isSafe f j = true → subvs.getD j.1 [] = vs0.getD j.1 []) ∧
        normProject P O f subvs ∈ allTuplesOfVs P O f vs0 ∧
        lexCode M ((normProject P O f subvs).map List.length) < k) σ ts
  | _, [], _, _ => trivial
  | j, a :: as, hlen, ⟨ha, has⟩ => by
      have hj : j < P.arity g := by simp only [List.length_cons] at hlen; omega
      have hlen' : j + 1 + as.length = P.arity g := by simp only [List.length_cons] at hlen; omega
      have ih_tail := predicativeCallArgs_recReady_of_dp P O f hnonlin vs0 args M k r hr σ
        hargs_len hargs_sound hargs_norm_mem hargs_M hsafe_σ hlex_k g (j + 1) as hlen' has
      let Q : List Word → Prop := fun subvs =>
        subvs.length = P.arity f ∧
        (∀ j : Fin (P.arity f), O.isSafe f j = true → subvs.getD j.1 [] = vs0.getD j.1 []) ∧
        normProject P O f subvs ∈ allTuplesOfVs P O f vs0 ∧
        lexCode M ((normProject P O f subvs).map List.length) < k
      have ha_rd : TermRecReady P f.1 Q σ a := by
        simp only [hj, ↓reduceDIte] at ha
        cases hs : O.isSafe g ⟨j, hj⟩
        · simp only [hs, Bool.false_eq_true, ↓reduceIte] at ha
          exact termRecReady_mono (fun _ h => False.elim h) a
            (termRecReady_of_noRec P f.1 σ a (normOnlyTerm_recCallCount_zero P O.rank _ _ f a ha))
        · simp only [hs, ↓reduceIte] at ha
          exact predicativeTerm_recReady_of_dp P O f hnonlin vs0 args M k r hr σ
            hargs_len hargs_sound hargs_norm_mem hargs_M hsafe_σ hlex_k a ha
      exact ⟨ha_rd, ih_tail⟩
end

private theorem dpSweepOnce_progress (P : FOPProgram) (O : PredicativePathOrder P)
    (f : Fin P.numFuncs) (L : LowerSpec P O (O.rank f)) (hnonlin : O.isLinear f = false)
    {vs0 : List Word} {M S k c_r d_r : Nat}
    {entriesRead : List (Word × Word)} {readMemo : Word}
    (hvs0_len : vs0.length = P.arity f) (hM : maxNormVec P O f vs0 ≤ M) (hS : maxSafeVec P O f vs0 ≤ S)
    (hread : DPMemoInv P O f vs0 M S (k * c_r) d_r entriesRead readMemo)
    (hprog : ∀ key ∈ allTuplesOfVs P O f vs0,
      lexCode M (key.map List.length) < k →
      lookupMemo readMemo (encodeWordList key) ≠ [])
    (hc_r : ∀ r ∈ P.rules f, ∀ M', predTermAdd P O L.c0 L.d0 r.rhs M' ≤ c_r * (M' + 1) ^ d_r) :
    ∀ key ∈ allTuplesOfVs P O f vs0,
      lexCode M (key.map List.length) < k + 1 →
      lookupMemo (dpSweepOnce P O f L.eval (encodeWordList vs0) readMemo) (encodeWordList key) ≠ [] := by
  have hcan : canonVec (P.arity f) (encodeWordList vs0) = vs0 :=
    canonVec_encodeWordList (P.arity f) vs0 hvs0_len
  let recReady : List Word → Prop := fun subvs =>
    subvs.length = P.arity f ∧
    (∀ j : Fin (P.arity f), O.isSafe f j = true → subvs.getD j.1 [] = vs0.getD j.1 []) ∧
    normProject P O f subvs ∈ allTuplesOfVs P O f vs0 ∧
    lexCode M ((normProject P O f subvs).map List.length) < k
  have hfold_gen : ∀ (keys : List (List Word)), (∀ key ∈ keys, key ∈ allTuplesOfVs P O f vs0) →
      ∀ (entriesAcc : List (Word × Word)) (accMemo : Word),
        DPMemoInv P O f vs0 M S ((k + 1) * c_r) d_r entriesAcc accMemo →
        ∀ target ∈ keys, lexCode M (target.map List.length) < k + 1 →
          lookupMemo ((keys.map encodeWordList).foldl
            (fun acc keyEnc => dpSweepStep P O f L.eval (encodeWordList vs0) readMemo keyEnc acc)
            accMemo) (encodeWordList target) ≠ [] := by
    intro keys
    induction keys with
    | nil => intro _ _ _ _ _ h; cases h
    | cons key rest ih =>
        intro hkeys entriesAcc accMemo hacc target htarget hlex
        have hkey_mem : key ∈ allTuplesOfVs P O f vs0 := hkeys key List.mem_cons_self
        obtain ⟨entriesMid, _, hmid_sub, hmid_inv⟩ :=
          dpSweepStep_preserves_inv P O f L hnonlin hvs0_len hM hS hread hacc hc_r hkey_mem
        simp only [List.map_cons, List.foldl_cons]
        rcases List.mem_cons.mp htarget with rfl | hrest
        · have hstep_ne : lookupMemo (dpSweepStep P O f L.eval (encodeWordList vs0) readMemo
              (encodeWordList target) accMemo) (encodeWordList target) ≠ [] := by
            by_cases hlu : (lookupMemo accMemo (encodeWordList target)).isEmpty = false
            · dsimp only [dpSweepStep]
              simp only [hlu, Bool.false_eq_true, ↓reduceIte]
              cases hres_lu : lookupMemo accMemo (encodeWordList target) with
              | nil => simp [hres_lu] at hlu
              | cons _ _ => simp
            · have hlu_e : (lookupMemo accMemo (encodeWordList target)).isEmpty = true := by
                cases h : (lookupMemo accMemo (encodeWordList target)).isEmpty <;> simp_all
              have hkey_bd := (allTuplesOfVs_poly_bounds P O f vs0 M hM).2.1 target hkey_mem
              let args := mergeNormSafe P O f vs0 target
              have hargs_len : args.length = P.arity f := by simp [args]
              have hargs_pack : mergeArgsPack P O f (encodeWordList vs0) (encodeWordList target) =
                  encodeWordList args := by simp [args, mergeArgsPack_eq P O f vs0 target]
              have hargs_safe : ∀ j : Fin (P.arity f), O.isSafe f j = true →
                  args.getD j.1 [] = vs0.getD j.1 [] := fun j hj =>
                mergeNormSafe_safe P O f vs0 target j hj
              have hargs_M : maxNormVec P O f args ≤ M := by
                apply maxNormVec_le O f args M
                intro i hi
                dsimp only [args]
                rw [mergeNormSafe_norm P O f vs0 target i hi]
                cases hget : target[(O.normIdxs f).idxOf i.1]? with
                | none => simp [List.getD, hget]
                | some w => simp only [List.getD, hget]; exact hkey_bd.2 w (List.mem_of_getElem? hget)
              have hargs_norm_mem : ∀ p ∈ O.normIdxs f, args.getD p [] ∈ allNormSuffixes P O f vs0 := by
                intro p hp
                obtain ⟨hp_lt, hpS⟩ := (O.normIdxs_wf f p).mp hp
                dsimp only [args]
                rw [mergeNormSafe_norm P O f vs0 target ⟨p, hp_lt⟩ hpS]
                obtain ⟨idx_lt, _⟩ := list_getElem_idxOf_of_mem (O.normIdxs f) p hp
                have hidx_k : (O.normIdxs f).idxOf p < target.length := by rw [hkey_bd.1]; exact idx_lt
                simp only [List.getD, List.getElem?_eq_getElem hidx_k, Option.getD_some]
                have hmem_k := List.getElem_mem hidx_k
                exact ((mem_cartesianPow (allNormSuffixes P O f vs0) (O.normIdxs f).length target).mp
                  hkey_mem).2 _ hmem_k
              have hlex_args : lexCode M (normLengths P O f args) < k + 1 := by
                rw [normLengths_eq_normProject_map, normProject_mergeNormSafe P O f vs0 target hkey_bd.1]
                exact hlex
              have hready_ok : ∀ subvs, subvs.length = P.arity f → recReady subvs →
                  (∀ j : Fin (P.arity f), O.isSafe f j = true →
                    subvs.getD j.1 [] = vs0.getD j.1 []) ∧
                  lookupMemo readMemo (encodeWordList (normProject P O f subvs)) ≠ [] := by
                intro subvs _ ⟨_, hsf, hmem, hlt⟩
                exact ⟨hsf, hprog _ hmem hlt⟩
              have hstep_ready : ∀ r ∈ P.rules f, ∀ σ : Nat → Word,
                  args = r.lhs.map (evalPatWord σ) →
                  (∀ (j : Fin (P.arity f)) (y : Nat), O.isSafe f j = true →
                    r.lhs[j.1]? = some (.pvar y) → σ y = vs0.getD j.1 []) →
                  TermRecReady P f.1 recReady σ r.rhs := by
                intro r hr σ hargs_sound hsafe_σ
                have hpred := (O.rule_predicative f r hr).1
                exact predicativeTerm_recReady_of_dp P O f hnonlin vs0 args M k r hr σ
                  hargs_len hargs_sound hargs_norm_mem hargs_M hsafe_σ hlex_args r.rhs hpred
              have hcomp := dpEvalRules_complete_of_ready P O f L hnonlin hread hargs_len hargs_safe
                recReady hready_ok hstep_ready (P.rules f) (fun _ h => h)
              set resVal := dpEvalRules P O f L.eval readMemo
                (mergeArgsPack P O f (encodeWordList vs0) (encodeWordList target)) (P.rules f)
              have hres_ne : resVal ≠ [] := by
                simpa only [resVal, hargs_pack] using hcomp
              have hres_emp : resVal.isEmpty = false := by
                cases hrv : resVal with
                | nil => exact False.elim (hres_ne hrv)
                | cons _ _ => rfl
              have hstep_eq : dpSweepStep P O f L.eval (encodeWordList vs0) readMemo
                  (encodeWordList target) accMemo =
                  pairWord (pairWord (encodeWordList target) resVal) accMemo := by
                dsimp only [dpSweepStep]
                simp only [hlu_e, ↓reduceIte, resVal, hres_emp, Bool.false_eq_true]
              have hmid_eq : dpSweepStep P O f L.eval (encodeWordList vs0) readMemo
                  (encodeWordList target) accMemo =
                  encodeWordList (((encodeWordList target, resVal) :: entriesAcc).map
                    fun p => pairWord p.1 p.2) := by
                rw [hstep_eq, hacc.1]
                rfl
              have hne_ent : ∀ p ∈ ((encodeWordList target, resVal) :: entriesAcc), p.2 ≠ [] := by
                intro p hp
                rcases List.mem_cons.mp hp with rfl | hp_old
                · exact hres_ne
                · exact dpMemoInv_entries_ne_nil hacc p hp_old
              rw [hmid_eq, lookupMemo_encode_eq _ _ hne_ent]
              have hbeq : (encodeWordList target == encodeWordList target) = true := beq_self_eq_true _
              simp only [List.find?_cons, hbeq]
              exact hres_ne
          obtain ⟨entriesEnd, _, hend_sub, hend_inv⟩ :=
            dpSweep_foldl_preserves P O f L hnonlin hvs0_len hM hS hread hc_r
              rest (fun k' hk' => hkeys k' (List.mem_cons_of_mem _ hk')) entriesMid _ hmid_inv
          exact lookupMemo_ne_nil_of_sub hmid_inv hend_inv hend_sub hstep_ne
        · exact ih (fun k' hk' => hkeys k' (List.mem_cons_of_mem _ hk')) entriesMid _ hmid_inv
            target hrest hlex
  have hread' : DPMemoInv P O f vs0 M S ((k + 1) * c_r) d_r entriesRead readMemo :=
    dpMemoInv_mono_cs (Nat.mul_le_mul_right c_r (Nat.le_succ k)) hread
  dsimp only [dpSweepOnce]
  rw [hcan]
  exact hfold_gen (allTuplesOfVs P O f vs0) (fun _ h => h) entriesRead readMemo hread'

private theorem dpSweepOnce_iterate_inv (P : FOPProgram) (O : PredicativePathOrder P)
    (f : Fin P.numFuncs) (L : LowerSpec P O (O.rank f)) (hnonlin : O.isLinear f = false)
    {vs0 : List Word} {M S c_r d_r : Nat}
    (hvs0_len : vs0.length = P.arity f) (hM : maxNormVec P O f vs0 ≤ M) (hS : maxSafeVec P O f vs0 ≤ S)
    (hc_r : ∀ r ∈ P.rules f, ∀ M', predTermAdd P O L.c0 L.d0 r.rhs M' ≤ c_r * (M' + 1) ^ d_r) :
    ∀ k : Nat, ∃ entries : List (Word × Word),
      entries.length ≤ k * (allTuplesOfVs P O f vs0).length ∧
      DPMemoInv P O f vs0 M S (k * c_r) d_r entries
        (Nat.iterate (dpSweepOnce P O f L.eval (encodeWordList vs0)) k []) ∧
      ∀ key ∈ allTuplesOfVs P O f vs0,
        lexCode M (key.map List.length) < k →
        lookupMemo (Nat.iterate (dpSweepOnce P O f L.eval (encodeWordList vs0)) k [])
          (encodeWordList key) ≠ []
  | 0 => ⟨[], by simp, ⟨rfl, fun _ h => by cases h⟩, fun _ _ h => by omega⟩
  | k + 1 => by
      obtain ⟨entries_k, hlen_k, hinv_k, hprog_k⟩ :=
        dpSweepOnce_iterate_inv P O f L hnonlin hvs0_len hM hS hc_r k
      obtain ⟨entries_n, hlen_n, _, hinv_n⟩ :=
        dpSweepOnce_preserves_inv P O f L hnonlin hvs0_len hM hS hinv_k hc_r
      have hprog_n := dpSweepOnce_progress P O f L hnonlin hvs0_len hM hS hinv_k hprog_k hc_r
      rw [Function.iterate_succ_apply']
      refine ⟨entries_n, ?_, hinv_n, hprog_n⟩
      rw [Nat.add_mul, Nat.one_mul]
      omega

/-- Exact functional correctness and additive safe-size polynomial bound for `evalDPFn` when
`O.isLinear f = false`. -/
theorem evalDPFn_spec (P : FOPProgram) (O : PredicativePathOrder P) (f : Fin P.numFuncs)
    (L : LowerSpec P O (O.rank f)) (hnonlin : O.isLinear f = false) :
    ∃ c d : Nat, 1 ≤ c ∧ ∀ (vs : List Word), vs.length = P.arity f →
      (∀ v, evalDPFn P O f L.eval (encodeWordList vs) = true :: v ↔
        EvalFOP P (.call f.1 (vs.map wordToTerm)) (fun _ => []) v) ∧
      (evalDPFn P O f L.eval (encodeWordList vs) = [false] ∨
        ∃ v, evalDPFn P O f L.eval (encodeWordList vs) = true :: v) ∧
      (∀ v, evalDPFn P O f L.eval (encodeWordList vs) = true :: v →
        v.length ≤ maxSafeVec P O f vs + c * (maxNormVec P O f vs + 1) ^ d) := by
  obtain ⟨c_r, d_r, hc_r0, hc_r_pair⟩ := rules_uniform_step_poly P O f L (P.rules f)
  have hc_r : ∀ r ∈ P.rules f, ∀ M', predTermAdd P O L.c0 L.d0 r.rhs M' ≤ c_r * (M' + 1) ^ d_r :=
    fun r hr M' => (hc_r_pair r hr M').1
  let m := (O.normIdxs f).length
  refine ⟨c_r * (m + 1) ^ m, m + d_r, Nat.mul_pos hc_r0 (Nat.pow_pos (Nat.succ_pos _)), fun vs hvs_len => ?_⟩
  let M := maxNormVec P O f vs
  let S := maxSafeVec P O f vs
  let T := (allTuplesOfVs P O f vs).length
  obtain ⟨entries, _, hinv, hprog⟩ :=
    dpSweepOnce_iterate_inv P O f L hnonlin hvs_len (le_refl M) (le_refl S) hc_r T
  have hT_bound : T ≤ (m + 1) ^ m * (M + 1) ^ m := by
    have htb := (allTuplesOfVs_poly_bounds P O f vs M (le_refl M)).1
    have hmul_le : m * (M + 1) ≤ (m + 1) * (M + 1) := Nat.mul_le_mul_right _ (Nat.le_succ _)
    calc T ≤ (m * (M + 1)) ^ m := htb
      _ ≤ ((m + 1) * (M + 1)) ^ m := Nat.pow_le_pow_left hmul_le m
      _ = (m + 1) ^ m * (M + 1) ^ m := Nat.mul_pow _ _ _
  have hproj_mem : normProject P O f vs ∈ allTuplesOfVs P O f vs := by
    dsimp only [allTuplesOfVs]
    rw [mem_cartesianPow]
    refine ⟨by simp [normProject], fun w hw => ?_⟩
    simp only [normProject, List.mem_map] at hw
    rcases hw with ⟨idx, hidx_mem, rfl⟩
    exact suffix_mem_allNormSuffixes P O f vs hidx_mem (self_mem_wordSuffixes _)
  have hlex_lt : lexCode M ((normProject P O f vs).map List.length) < T := by
    by_cases hnorm_empty : O.normIdxs f = []
    · have hp_nil : normProject P O f vs = [] := by simp [normProject, hnorm_empty]
      have hT1 : T = 1 := by simp [T, allTuplesOfVs, hnorm_empty, cartesianPow]
      rw [hp_nil, hT1]
      simp [lexCode]
    · have hlt_pow := lexCode_lt_pow M ((normProject P O f vs).map List.length) fun a ha => by
        simp only [normProject, List.mem_map] at ha
        rcases ha with ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        obtain ⟨hp_lt, hpS⟩ := (O.normIdxs_wf f p).mp hp
        exact norm_arg_le_maxNormVec O f vs ⟨p, hp_lt⟩ hpS
      have hlen_m : ((normProject P O f vs).map List.length).length = m := by simp [normProject, m]
      rw [hlen_m] at hlt_pow
      have hsuf_ge := maxNorm_add_one_le_allNormSuffixes_len P O f vs hnorm_empty
      have hpow_ge : (M + 1) ^ m ≤ T := by
        dsimp only [T, allTuplesOfVs]
        rw [cartesianPow_length]
        exact Nat.pow_le_pow_left hsuf_ge m
      exact Nat.lt_of_lt_of_le hlt_pow hpow_ge
  have heval_eq : evalDPFn P O f L.eval (encodeWordList vs) =
      lookupMemo (Nat.iterate (dpSweepOnce P O f L.eval (encodeWordList vs)) T [])
        (encodeWordList (normProject P O f vs)) := by
    dsimp only [evalDPFn]
    have hcan : canonVec (P.arity f) (encodeWordList vs) = vs :=
      canonVec_encodeWordList (P.arity f) vs hvs_len
    simp only [hcan, normProjectPack_eq]
    rw [foldl_ignore_elem_eq_iterate, List.length_map]
    have hne := hprog _ hproj_mem hlex_lt
    have hemp : (lookupMemo (Nat.iterate (dpSweepOnce P O f L.eval (encodeWordList vs)) T [])
        (encodeWordList (normProject P O f vs))).isEmpty = false := by
      cases h : lookupMemo (Nat.iterate (dpSweepOnce P O f L.eval (encodeWordList vs)) T [])
          (encodeWordList (normProject P O f vs)) with
      | nil => exact False.elim (hne h)
      | cons _ _ => rfl
    simp [T, hemp]
  have hlu_props := dpMemoInv_lookup_props O f hinv (encodeWordList (normProject P O f vs))
  have hne_fin := hprog _ hproj_mem hlex_lt
  rw [heval_eq]
  refine ⟨?_, ?_, ?_⟩
  · intro v
    refine ⟨fun hv => hlu_props.2.2.1 vs v hvs_len (fun _ _ => rfl) hv, fun hev => ?_⟩
    rcases hlu_props.1 with hnil | hfalse | ⟨w, hw⟩
    · exact False.elim (hne_fin hnil)
    · exact False.elim (hlu_props.2.2.2 vs hvs_len (fun _ _ => rfl) hfalse v hev)
    · have hevw := hlu_props.2.2.1 vs w hvs_len (fun _ _ => rfl) hw
      rw [evalFOP_det hev hevw]
      exact hw
  · rcases hlu_props.1 with hnil | hfalse | ⟨w, hw⟩
    · exact False.elim (hne_fin hnil)
    · exact Or.inl hfalse
    · exact Or.inr ⟨w, hw⟩
  · intro v hv
    have hv_bd := hlu_props.2.1 v hv
    calc v.length
        ≤ S + (T * c_r) * (M + 1) ^ d_r := hv_bd
      _ ≤ S + (((m + 1) ^ m * (M + 1) ^ m) * c_r) * (M + 1) ^ d_r := by
          apply Nat.add_le_add_left
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hT_bound)
      _ = S + (c_r * (m + 1) ^ m) * ((M + 1) ^ m * (M + 1) ^ d_r) := by
          ring
      _ = maxSafeVec P O f vs + (c_r * (m + 1) ^ m) * (maxNormVec P O f vs + 1) ^ (m + d_r) := by
          rw [← Nat.pow_add]

private theorem core_dpSweepOnce (P : FOPProgram) (O : PredicativePathOrder P)
    (f : Fin P.numFuncs) (L : LowerSpec P O (O.rank f)) :
    CorePolyTimeFn fun z => dpSweepOnce P O f L.eval (fstWord z) (sndWord z) := by
  let xsFn : Word → List Word := fun z =>
    (allTuplesOfVs P O f (canonVec (P.arity f) (fstWord z))).map encodeWordList
  let initFn : Word → Word := sndWord
  let elemStep : Word → Word → Word → Word := fun keyEnc acc z =>
    dpSweepStep P O f L.eval (encodeWordList (canonVec (P.arity f) (fstWord z))) (sndWord z) keyEnc acc
  have hxs : CorePolyTimeFn fun z => encodeWordList (xsFn z) :=
    core_allTuplesOfVs_pack P O f core_fst
  have helem : CorePolyTimeFn fun p =>
      elemStep (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p)) :=
    core_dpSweepStep P O f L (core_comp (core_canonVecPack (P.arity f)) (core_comp core_fst (core_snd_of core_snd)))
      (core_comp core_snd (core_snd_of core_snd)) core_fst (core_fst_of core_snd)
  have hres_core : CorePolyTimeFn fun p =>
      dpEvalRules P O f L.eval (sndWord (sndWord p))
        (mergeArgsPack P O f (encodeWordList (canonVec (P.arity f) (fstWord (sndWord p)))) (fstWord p))
        (P.rules f) :=
    core_dpEvalRules P O f L (core_snd_of core_snd)
      (core_mergeArgsPack P O f
        (core_comp (core_canonVecPack (P.arity f)) (core_fst_of core_snd))
        core_fst) (P.rules f) (fun _ h => h)
  obtain ⟨wr⟩ := hres_core
  let cr := wr.coeff + 1
  let dr := wr.deg
  let m := (O.normIdxs f).length
  let Inv : Word → Nat → Word → Prop := fun z k acc =>
    acc.length ≤ (sndWord z).length + k * (4 * (m * (2 * (fstWord z).length + 1)) +
      2 * (cr * (4 * (m + 1) * (z.length + 1)) ^ dr) + 3)
  have hP0 : ∀ z, Inv z 0 (initFn z) := fun z => by simp [Inv, initFn]
  have hPstep : ∀ z k keyEnc acc, k < (xsFn z).length → keyEnc ∈ xsFn z → Inv z k acc →
      Inv z (k + 1) (elemStep keyEnc acc z) := by
    intro z k keyEnc acc _ hmem hinv
    simp only [xsFn, List.mem_map] at hmem
    rcases hmem with ⟨key, hkey_mem, rfl⟩
    have hM := maxNormVec_canonVec_le P O f (fstWord z)
    have hkey_bd := (allTuplesOfVs_poly_bounds P O f (canonVec (P.arity f) (fstWord z)) (fstWord z).length hM).2.1
      key hkey_mem
    have hkey_len : (encodeWordList key).length ≤ m * (2 * (fstWord z).length + 1) := by
      dsimp only [m]
      rw [← hkey_bd.1]
      exact encodeWordList_len_le_of_bounds key (fstWord z).length hkey_bd.2
    have hres_len : (dpEvalRules P O f L.eval (sndWord z)
        (mergeArgsPack P O f (encodeWordList (canonVec (P.arity f) (fstWord z))) (encodeWordList key))
        (P.rules f)).length ≤ cr * (4 * (m + 1) * (z.length + 1)) ^ dr := by
      have hrl := wr.len_le (pairWord (encodeWordList key) z)
      have hcr : wr.coeff ≤ cr := Nat.le_succ _
      have hp_len : (pairWord (encodeWordList key) z).length + 1 ≤
          4 * (m + 1) * (z.length + 1) := by
        rw [pairWord_length]
        have hfz : (fstWord z).length ≤ z.length := fstWord_length_le z
        have h2f : 2 * (fstWord z).length + 1 ≤ 2 * (z.length + 1) := by omega
        have hke_le : (encodeWordList key).length ≤ m * (2 * (z.length + 1)) :=
          Nat.le_trans hkey_len (Nat.mul_le_mul_left m h2f)
        have h2ke : 2 * (encodeWordList key).length ≤ 4 * m * (z.length + 1) := by
          calc 2 * (encodeWordList key).length ≤ 2 * (m * (2 * (z.length + 1))) := Nat.mul_le_mul_left 2 hke_le
            _ = 4 * m * (z.length + 1) := by ring
        have hmul4 : 4 * (m + 1) * (z.length + 1) = 4 * m * (z.length + 1) + 4 * (z.length + 1) := by ring
        omega
      have h1 := Nat.le_trans hrl (Nat.mul_le_mul hcr (Nat.pow_le_pow_left hp_len dr))
      simpa only [fstWord_pairWord, sndWord_pairWord] using h1
    dsimp only [Inv, elemStep, dpSweepStep] at hinv ⊢
    split_ifs
    · rw [Nat.add_mul, Nat.one_mul]
      exact Nat.le_trans hinv (Nat.add_le_add_left (Nat.le_add_right _ _) _)
    · rw [pairWord_length, pairWord_length, Nat.add_mul, Nat.one_mul]
      omega
    · rw [Nat.add_mul, Nat.one_mul]
      exact Nat.le_trans hinv (Nat.add_le_add_left (Nat.le_add_right _ _) _)
  let dOut := m + dr + 1
  let cStepOut := 8 * m + 2 * (cr * (4 * (m + 1)) ^ dr) + 5
  let cOut := 1 + (m + 1) ^ m * cStepOut
  have hPbd : ∀ z k acc, k ≤ (xsFn z).length → Inv z k acc →
      acc.length ≤ cOut * (z.length + 1) ^ dOut := by
    intro z k acc hk hinv
    have hfz := fstWord_length_le z
    have hsz := sndWord_length_le z
    have hM := maxNormVec_canonVec_le P O f (fstWord z)
    have ht_len : (xsFn z).length ≤ (m + 1) ^ m * (z.length + 1) ^ m := by
      have htb := (allTuplesOfVs_poly_bounds P O f (canonVec (P.arity f) (fstWord z))
        (fstWord z).length hM).1
      have hm_le : (xsFn z).length ≤ (m * ((fstWord z).length + 1)) ^ m := by
        simpa only [xsFn, List.length_map] using htb
      have hbase : m * ((fstWord z).length + 1) ≤ (m + 1) * (z.length + 1) :=
        Nat.mul_le_mul (Nat.le_succ _) (by omega)
      calc (xsFn z).length ≤ ((m + 1) * (z.length + 1)) ^ m := Nat.le_trans hm_le (Nat.pow_le_pow_left hbase m)
        _ = (m + 1) ^ m * (z.length + 1) ^ m := Nat.mul_pow _ _ _
    have hk_bd : k ≤ (m + 1) ^ m * (z.length + 1) ^ m := Nat.le_trans hk ht_len
    have h1 : 1 ≤ z.length + 1 := Nat.succ_pos _
    have hpow_dr : (z.length + 1) ^ dr ≤ (z.length + 1) ^ (dr + 1) :=
      Nat.pow_le_pow_right h1 (Nat.le_succ _)
    have hpow_1 : (z.length + 1) ≤ (z.length + 1) ^ (dr + 1) := by
      calc z.length + 1 = (z.length + 1) ^ 1 := (Nat.pow_one _).symm
        _ ≤ (z.length + 1) ^ (dr + 1) := Nat.pow_le_pow_right h1 (by omega)
    have h1_dr : 1 ≤ (z.length + 1) ^ (dr + 1) := Nat.pow_pos h1
    have hstep_bd : 4 * (m * (2 * (fstWord z).length + 1)) +
        2 * (cr * (4 * (m + 1) * (z.length + 1)) ^ dr) + 3 ≤
        cStepOut * (z.length + 1) ^ (dr + 1) := by
      have hm_fz : 2 * (fstWord z).length + 1 ≤ 2 * (z.length + 1) := by omega
      have h2m : 4 * (m * (2 * (fstWord z).length + 1)) ≤ 8 * m * (z.length + 1) ^ (dr + 1) := by
        have hm2 : 4 * (m * (2 * (fstWord z).length + 1)) ≤ (8 * m) * (z.length + 1) := by
          calc 4 * (m * (2 * (fstWord z).length + 1))
              ≤ 4 * (m * (2 * (z.length + 1))) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left m hm_fz)
            _ = (8 * m) * (z.length + 1) := by ring
        exact Nat.le_trans hm2 (Nat.mul_le_mul_left _ hpow_1)
      have hcr_pow : 2 * (cr * (4 * (m + 1) * (z.length + 1)) ^ dr) ≤
          (2 * (cr * (4 * (m + 1)) ^ dr)) * (z.length + 1) ^ (dr + 1) := by
        calc 2 * (cr * (4 * (m + 1) * (z.length + 1)) ^ dr)
            = 2 * (cr * ((4 * (m + 1)) ^ dr * (z.length + 1) ^ dr)) := by rw [Nat.mul_pow]
          _ = (2 * (cr * (4 * (m + 1)) ^ dr)) * (z.length + 1) ^ dr := by ring
          _ ≤ (2 * (cr * (4 * (m + 1)) ^ dr)) * (z.length + 1) ^ (dr + 1) :=
              Nat.mul_le_mul_left _ hpow_dr
      have h3_bd : 3 ≤ 5 * (z.length + 1) ^ (dr + 1) := by
        have := Nat.le_mul_of_pos_right 5 h1_dr
        omega
      dsimp only [cStepOut]
      have heq : (8 * m + 2 * (cr * (4 * (m + 1)) ^ dr) + 5) * (z.length + 1) ^ (dr + 1) =
          8 * m * (z.length + 1) ^ (dr + 1) +
            (2 * (cr * (4 * (m + 1)) ^ dr)) * (z.length + 1) ^ (dr + 1) +
            5 * (z.length + 1) ^ (dr + 1) := by ring
      omega
    have hmul_bd : k * (4 * (m * (2 * (fstWord z).length + 1)) +
        2 * (cr * (4 * (m + 1) * (z.length + 1)) ^ dr) + 3) ≤
        ((m + 1) ^ m * cStepOut) * (z.length + 1) ^ dOut := by
      calc k * (4 * (m * (2 * (fstWord z).length + 1)) +
            2 * (cr * (4 * (m + 1) * (z.length + 1)) ^ dr) + 3)
          ≤ ((m + 1) ^ m * (z.length + 1) ^ m) * (cStepOut * (z.length + 1) ^ (dr + 1)) :=
            Nat.mul_le_mul hk_bd hstep_bd
        _ = ((m + 1) ^ m * cStepOut) * ((z.length + 1) ^ m * (z.length + 1) ^ (dr + 1)) := by ring
        _ = ((m + 1) ^ m * cStepOut) * (z.length + 1) ^ dOut := by
            rw [← Nat.pow_add]; rfl
    have hsz_bd : (sndWord z).length ≤ 1 * (z.length + 1) ^ dOut := by
      have hpow_d : z.length + 1 ≤ (z.length + 1) ^ dOut := by
        calc z.length + 1 = (z.length + 1) ^ 1 := (Nat.pow_one _).symm
          _ ≤ (z.length + 1) ^ dOut := Nat.pow_le_pow_right h1 (by dsimp only [dOut]; omega)
      omega
    dsimp only [Inv] at hinv
    dsimp only [cOut]
    rw [Nat.add_mul]
    exact Nat.le_trans hinv (Nat.add_le_add hsz_bd hmul_bd)
  exact core_foldWordList hxs core_snd helem Inv cOut dOut hP0 hPbd hPstep

private theorem dpSweepOnce_eq_canonVec (P : FOPProgram) (O : PredicativePathOrder P)
    (f : Fin P.numFuncs) (lower : Nat → Word → Word) (u readMemo : Word) :
    dpSweepOnce P O f lower u readMemo =
      dpSweepOnce P O f lower (encodeWordList (canonVec (P.arity f) u)) readMemo := by
  have hcan : canonVec (P.arity f) (encodeWordList (canonVec (P.arity f) u)) = canonVec (P.arity f) u :=
    canonVec_encodeWordList (P.arity f) _ (canonVec_length _ _)
  dsimp only [dpSweepOnce]
  rw [hcan]

private theorem core_evalDPFn (P : FOPProgram) (O : PredicativePathOrder P)
    (f : Fin P.numFuncs) (L : LowerSpec P O (O.rank f)) (hnonlin : O.isLinear f = false) :
    CorePolyTimeFn (evalDPFn P O f L.eval) := by
  obtain ⟨c_r, d_r, hc_r0, hc_r_pair⟩ := rules_uniform_step_poly P O f L (P.rules f)
  have hc_r : ∀ r ∈ P.rules f, ∀ M', predTermAdd P O L.c0 L.d0 r.rhs M' ≤ c_r * (M' + 1) ^ d_r :=
    fun r hr M' => (hc_r_pair r hr M').1
  let xsFn : Word → List Word := fun u =>
    (allTuplesOfVs P O f (canonVec (P.arity f) u)).map encodeWordList
  let initFn : Word → Word := fun _ => []
  let elemStep : Word → Word → Word → Word := fun _ memo u => dpSweepOnce P O f L.eval u memo
  have hxs : CorePolyTimeFn fun u => encodeWordList (xsFn u) :=
    core_allTuplesOfVs_pack P O f core_id
  have hsweep := core_dpSweepOnce P O f L
  have helem : CorePolyTimeFn fun p =>
      elemStep (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p)) :=
    (core_comp hsweep (core_pair (core_snd_of core_snd) (core_fst_of core_snd))).of_eq fun p => by
      simp only [elemStep, fstWord_pairWord, sndWord_pairWord]
  let P_inv : Word → Nat → Word → Prop := fun u k memo =>
    k ≤ (allTuplesOfVs P O f (canonVec (P.arity f) u)).length →
    ∃ entries : List (Word × Word),
      entries.length ≤ k * (allTuplesOfVs P O f (canonVec (P.arity f) u)).length ∧
      DPMemoInv P O f (canonVec (P.arity f) u) u.length u.length (k * c_r) d_r entries memo
  have hP0 : ∀ u, P_inv u 0 (initFn u) := fun u _ =>
    ⟨[], by simp, ⟨rfl, fun _ h => by cases h⟩⟩
  have hPstep : ∀ u k x memo, k < (xsFn u).length → x ∈ xsFn u → P_inv u k memo →
      P_inv u (k + 1) (elemStep x memo u) := by
    intro u k _ memo hk _ hp hk1
    have hlt : k ≤ (allTuplesOfVs P O f (canonVec (P.arity f) u)).length := by omega
    obtain ⟨entries_k, hlen_k, hinv_k⟩ := hp hlt
    have hvs0_len : (canonVec (P.arity f) u).length = P.arity f := canonVec_length _ _
    have hM := maxNormVec_canonVec_le P O f u
    have hS := maxSafeVec_canonVec_le P O f u
    obtain ⟨entries_n, hlen_n, _, hinv_n⟩ :=
      dpSweepOnce_preserves_inv P O f L hnonlin hvs0_len hM hS hinv_k hc_r
    refine ⟨entries_n, ?_, ?_⟩
    · rw [Nat.add_mul, Nat.one_mul]; omega
    · dsimp only [elemStep]
      rw [dpSweepOnce_eq_canonVec P O f L.eval u memo]
      exact hinv_n
  let m := (O.normIdxs f).length
  let cEnt := 8 * m + 7 + 2 * c_r
  let cB := (m + 1) ^ (3 * m) * cEnt
  let kB := 3 * m + d_r + 1
  have hPbd : ∀ u k memo, k ≤ (xsFn u).length → P_inv u k memo →
      memo.length ≤ cB * (u.length + 1) ^ kB := by
    intro u k memo hk hp
    have hk' : k ≤ (allTuplesOfVs P O f (canonVec (P.arity f) u)).length := by
      simpa only [xsFn, List.length_map] using hk
    obtain ⟨entries, hlen_e, hinv_e⟩ := hp hk'
    have hM := maxNormVec_canonVec_le P O f u
    have hml := dpMemoInv_word_len_le hM hinv_e
    have ht_bd : (allTuplesOfVs P O f (canonVec (P.arity f) u)).length ≤
        (m + 1) ^ m * (u.length + 1) ^ m := by
      have h1 := (allTuplesOfVs_poly_bounds P O f (canonVec (P.arity f) u) u.length hM).1
      have hm1 : m * (u.length + 1) ≤ (m + 1) * (u.length + 1) :=
        Nat.mul_le_mul_right _ (Nat.le_succ _)
      have h2 := Nat.le_trans h1 (Nat.pow_le_pow_left hm1 m)
      simpa only [Nat.mul_pow] using h2
    have hk_bd : k ≤ (m + 1) ^ m * (u.length + 1) ^ m := Nat.le_trans hk' ht_bd
    have hent_bd : entries.length ≤ (m + 1) ^ (2 * m) * (u.length + 1) ^ (2 * m) := by
      calc entries.length ≤ k * (allTuplesOfVs P O f (canonVec (P.arity f) u)).length := hlen_e
        _ ≤ ((m + 1) ^ m * (u.length + 1) ^ m) * ((m + 1) ^ m * (u.length + 1) ^ m) :=
            Nat.mul_le_mul hk_bd ht_bd
        _ = ((m + 1) ^ m * (m + 1) ^ m) * ((u.length + 1) ^ m * (u.length + 1) ^ m) := by ring
        _ = (m + 1) ^ (2 * m) * (u.length + 1) ^ (2 * m) := by
            rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.two_mul]
    have h1 : 1 ≤ u.length + 1 := Nat.succ_pos _
    have hpow_mdr : (u.length + 1) ^ (m + d_r) ≤ (u.length + 1) ^ (m + d_r + 1) :=
      Nat.pow_le_pow_right h1 (Nat.le_succ _)
    have hpow_1 : u.length + 1 ≤ (u.length + 1) ^ (m + d_r + 1) := by
      calc u.length + 1 = (u.length + 1) ^ 1 := (Nat.pow_one _).symm
        _ ≤ (u.length + 1) ^ (m + d_r + 1) := Nat.pow_le_pow_right h1 (by omega)
    have h1_mdr : 1 ≤ (u.length + 1) ^ (m + d_r + 1) := Nat.pow_pos h1
    have h1_mpow : 1 ≤ (m + 1) ^ m := Nat.pow_pos (Nat.succ_pos _)
    have hcell_bd : 2 * (2 * (m * (2 * u.length + 1)) +
        (u.length + k * c_r * (u.length + 1) ^ d_r + 1) + 1) + 1 ≤
        ((m + 1) ^ m * cEnt) * (u.length + 1) ^ (m + d_r + 1) := by
      have hkc : 2 * (k * c_r * (u.length + 1) ^ d_r) ≤
          (2 * (m + 1) ^ m * c_r) * (u.length + 1) ^ (m + d_r + 1) := by
        calc 2 * (k * c_r * (u.length + 1) ^ d_r)
            ≤ 2 * (((m + 1) ^ m * (u.length + 1) ^ m) * c_r * (u.length + 1) ^ d_r) := by
                apply Nat.mul_le_mul_left 2
                exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hk_bd)
          _ = (2 * (m + 1) ^ m * c_r) * ((u.length + 1) ^ m * (u.length + 1) ^ d_r) := by ring
          _ = (2 * (m + 1) ^ m * c_r) * (u.length + 1) ^ (m + d_r) := by rw [← Nat.pow_add]
          _ ≤ (2 * (m + 1) ^ m * c_r) * (u.length + 1) ^ (m + d_r + 1) :=
              Nat.mul_le_mul_left _ hpow_mdr
      have hlin_bd : 8 * m * u.length + 4 * m + 2 * u.length + 5 ≤
          ((m + 1) ^ m * (8 * m + 7)) * (u.length + 1) ^ (m + d_r + 1) := by
        have hstep1 : 8 * m * u.length + 4 * m + 2 * u.length + 5 ≤ (8 * m + 7) * (u.length + 1) := by
          have : (8 * m + 7) * (u.length + 1) = 8 * m * u.length + 8 * m + 7 * u.length + 7 := by ring
          omega
        have hstep2 : (8 * m + 7) * (u.length + 1) ≤ (8 * m + 7) * (u.length + 1) ^ (m + d_r + 1) :=
          Nat.mul_le_mul_left _ hpow_1
        have hstep3 : 8 * m + 7 ≤ (m + 1) ^ m * (8 * m + 7) := Nat.le_mul_of_pos_left _ h1_mpow
        exact Nat.le_trans hstep1 (Nat.le_trans hstep2 (Nat.mul_le_mul_right _ hstep3))
      have heq_l : 2 * (2 * (m * (2 * u.length + 1)) +
          (u.length + k * c_r * (u.length + 1) ^ d_r + 1) + 1) + 1 =
          (8 * m * u.length + 4 * m + 2 * u.length + 5) + 2 * (k * c_r * (u.length + 1) ^ d_r) := by
        ring
      have heq_r : ((m + 1) ^ m * cEnt) * (u.length + 1) ^ (m + d_r + 1) =
          ((m + 1) ^ m * (8 * m + 7)) * (u.length + 1) ^ (m + d_r + 1) +
          (2 * (m + 1) ^ m * c_r) * (u.length + 1) ^ (m + d_r + 1) := by
        dsimp only [cEnt]; ring
      rw [heq_l, heq_r]
      exact Nat.add_le_add hlin_bd hkc
    calc memo.length
        ≤ entries.length * (2 * (2 * (m * (2 * u.length + 1)) +
            (u.length + k * c_r * (u.length + 1) ^ d_r + 1) + 1) + 1) := hml
      _ ≤ ((m + 1) ^ (2 * m) * (u.length + 1) ^ (2 * m)) *
            (((m + 1) ^ m * cEnt) * (u.length + 1) ^ (m + d_r + 1)) :=
          Nat.mul_le_mul hent_bd hcell_bd
      _ = ((m + 1) ^ (2 * m) * (m + 1) ^ m * cEnt) *
            ((u.length + 1) ^ (2 * m) * (u.length + 1) ^ (m + d_r + 1)) := by ring
      _ = cB * (u.length + 1) ^ kB := by
          rw [← Nat.pow_add, ← Nat.pow_add]
          have hm3 : 2 * m + m = 3 * m := by omega
          have hk3 : 2 * m + (m + d_r + 1) = kB := by dsimp only [kB]; omega
          rw [hm3, hk3]
  have hmemo := core_foldWordList hxs (core_const []) helem P_inv cB kB hP0 hPbd hPstep
  have hlu : CorePolyTimeFn fun u =>
      lookupMemo ((xsFn u).foldl (fun memo x => elemStep x memo u) [])
        (normProjectPack P O f (encodeWordList (canonVec (P.arity f) u))) :=
    (core_comp core_lookupMemo
      (core_pair hmemo (core_normProjectPack P O f (core_canonVecPack (P.arity f))))).of_eq fun u => by
      simp only [fstWord_pairWord, sndWord_pairWord]
  exact (core_iteB (core_isNil_of hlu) (core_const [false]) hlu).of_eq fun u => rfl

private theorem exists_lowerSpec (P : FOPProgram) (O : PredicativePathOrder P) :
    ∀ r : Nat, Nonempty (LowerSpec P O r)
  | 0 => ⟨⟨fun _ _ => [], 1, 0, Nat.le_refl 1,
      (fun g h => by omega), (fun g _ h => by omega), (fun g _ _ h => by omega)⟩⟩
  | r + 1 => by
      obtain ⟨L⟩ := exists_lowerSpec P O r
      let evalAtR (g : Fin P.numFuncs) : Word → Word :=
        if O.isLinear g then evalLinearFn P O g L.eval else evalDPFn P O g L.eval
      let evalNext (g : Nat) (w : Word) : Word :=
        if hg : g < P.numFuncs then
          if O.rank ⟨g, hg⟩ = r then evalAtR ⟨g, hg⟩ w else L.eval g w
        else []
      have hevalAtR_core : ∀ g : Fin P.numFuncs, O.rank g = r → CorePolyTimeFn (evalAtR g) := by
        intro g hgr
        dsimp only [evalAtR]
        by_cases hlin : O.isLinear g = true
        · simp only [hlin, ↓reduceIte]
          let L' : LowerSpec P O (O.rank g) := { L with
            eval_core := fun k hk => L.eval_core k (hgr ▸ hk)
            eval_spec := fun k vs hk har => L.eval_spec k vs (hgr ▸ hk) har
            eval_safe_bound := fun k vs v hk har hv => L.eval_safe_bound k vs v (hgr ▸ hk) har hv }
          exact core_evalLinearFn P O g L' hlin
        · have hnonlin : O.isLinear g = false := Bool.eq_false_iff.mpr hlin
          simp only [hnonlin, Bool.false_eq_true, ↓reduceIte]
          let L' : LowerSpec P O (O.rank g) := { L with
            eval_core := fun k hk => L.eval_core k (hgr ▸ hk)
            eval_spec := fun k vs hk har => L.eval_spec k vs (hgr ▸ hk) har
            eval_safe_bound := fun k vs v hk har hv => L.eval_safe_bound k vs v (hgr ▸ hk) har hv }
          exact core_evalDPFn P O g L' hnonlin
      have hevalAtR_spec : ∀ g : Fin P.numFuncs, O.rank g = r →
          ∃ c d : Nat, 1 ≤ c ∧ ∀ vs : List Word, vs.length = P.arity g →
            (∀ v, evalAtR g (encodeWordList vs) = true :: v ↔
              EvalFOP P (.call g.1 (vs.map wordToTerm)) (fun _ => []) v) ∧
            (evalAtR g (encodeWordList vs) = [false] ∨
              ∃ v, evalAtR g (encodeWordList vs) = true :: v) ∧
            (∀ v, evalAtR g (encodeWordList vs) = true :: v →
              v.length ≤ maxSafeVec P O g vs + c * (maxNormVec P O g vs + 1) ^ d) := by
        intro g hgr
        dsimp only [evalAtR]
        by_cases hlin : O.isLinear g = true
        · simp only [hlin, ↓reduceIte]
          let L' : LowerSpec P O (O.rank g) := { L with
            eval_core := fun k hk => L.eval_core k (hgr ▸ hk)
            eval_spec := fun k vs hk har => L.eval_spec k vs (hgr ▸ hk) har
            eval_safe_bound := fun k vs v hk har hv => L.eval_safe_bound k vs v (hgr ▸ hk) har hv }
          exact evalLinearFn_spec P O g L' hlin
        · have hnonlin : O.isLinear g = false := Bool.eq_false_iff.mpr hlin
          simp only [hnonlin, Bool.false_eq_true, ↓reduceIte]
          let L' : LowerSpec P O (O.rank g) := { L with
            eval_core := fun k hk => L.eval_core k (hgr ▸ hk)
            eval_spec := fun k vs hk har => L.eval_spec k vs (hgr ▸ hk) har
            eval_safe_bound := fun k vs v hk har hv => L.eval_safe_bound k vs v (hgr ▸ hk) har hv }
          exact evalDPFn_spec P O g L' hnonlin
      have hunif : ∀ gs : List (Fin P.numFuncs),
          (∀ g ∈ gs, O.rank g = r →
            ∃ c d : Nat, 1 ≤ c ∧ ∀ vs v, vs.length = P.arity g →
              evalAtR g (encodeWordList vs) = true :: v →
              v.length ≤ maxSafeVec P O g vs + c * (maxNormVec P O g vs + 1) ^ d) →
          ∃ c d : Nat, 1 ≤ c ∧ ∀ g ∈ gs, O.rank g = r → ∀ vs v, vs.length = P.arity g →
            evalAtR g (encodeWordList vs) = true :: v →
            v.length ≤ maxSafeVec P O g vs + c * (maxNormVec P O g vs + 1) ^ d := by
        intro gs hgs
        induction gs with
        | nil => exact ⟨L.c0, L.d0, L.hc0, fun _ h => by cases h⟩
        | cons g gs ih =>
            obtain ⟨c2, d2, hc2, ih2⟩ := ih fun q hq => hgs q (List.mem_cons_of_mem _ hq)
            by_cases hgr : O.rank g = r
            · obtain ⟨c1, d1, hc1, hg1⟩ := hgs g List.mem_cons_self hgr
              let c := max c1 c2
              let d := max d1 d2
              refine ⟨c, d, Nat.le_trans hc1 (Nat.le_max_left _ _), fun q hq hqr vs v har hv => ?_⟩
              rcases List.mem_cons.mp hq with rfl | hmem
              · have hb := hg1 vs v har hv
                have hmul := Nat.mul_le_mul (Nat.le_max_left c1 c2)
                  (Nat.pow_le_pow_right (Nat.succ_pos (maxNormVec P O q vs)) (Nat.le_max_left d1 d2))
                exact Nat.le_trans hb (Nat.add_le_add_left hmul _)
              · have hb := ih2 q hmem hqr vs v har hv
                have hmul := Nat.mul_le_mul (Nat.le_max_right c1 c2)
                  (Nat.pow_le_pow_right (Nat.succ_pos (maxNormVec P O q vs)) (Nat.le_max_right d1 d2))
                exact Nat.le_trans hb (Nat.add_le_add_left hmul _)
            · refine ⟨c2, d2, hc2, fun q hq hqr vs v har hv => ?_⟩
              rcases List.mem_cons.mp hq with rfl | hmem
              · exact False.elim (hgr hqr)
              · exact ih2 q hmem hqr vs v har hv
      obtain ⟨cR, dR, hcR, hR_bd⟩ := hunif (List.finRange P.numFuncs) fun g _ hgr => by
        obtain ⟨c, d, hc, hsp⟩ := hevalAtR_spec g hgr
        exact ⟨c, d, hc, fun vs v har hv => (hsp vs har).2.2 v hv⟩
      let cNew := max L.c0 cR
      let dNew := max L.d0 dR
      have hcNew : 1 ≤ cNew := Nat.le_trans L.hc0 (Nat.le_max_left _ _)
      refine ⟨{
        eval := evalNext
        c0 := cNew
        d0 := dNew
        hc0 := hcNew
        eval_core := fun g hg => by
          by_cases hgr : O.rank g = r
          · exact (hevalAtR_core g hgr).of_eq fun w => by simp [evalNext, g.isLt, hgr]
          · have hlt : O.rank g < r := by omega
            exact (L.eval_core g hlt).of_eq fun w => by simp [evalNext, g.isLt, hgr]
        eval_spec := fun g vs hg hvs => by
          by_cases hgr : O.rank g = r
          · obtain ⟨_, _, _, hsp⟩ := hevalAtR_spec g hgr
            have hsp' := hsp vs hvs
            simpa [evalNext, g.isLt, hgr] using And.intro hsp'.1 hsp'.2.1
          · have hlt : O.rank g < r := by omega
            simpa [evalNext, g.isLt, hgr] using L.eval_spec g vs hlt hvs
        eval_safe_bound := fun g vs v hg hvs hv => by
          by_cases hgr : O.rank g = r
          · have hv' : evalAtR g (encodeWordList vs) = true :: v := by
              simpa [evalNext, g.isLt, hgr] using hv
            have hb := hR_bd g (List.mem_finRange g) hgr vs v hvs hv'
            have hmul := Nat.mul_le_mul (Nat.le_max_right L.c0 cR)
              (Nat.pow_le_pow_right (Nat.succ_pos (maxNormVec P O g vs)) (Nat.le_max_right L.d0 dR))
            exact Nat.le_trans hb (Nat.add_le_add_left hmul _)
          · have hlt : O.rank g < r := by omega
            have hv' : L.eval g.1 (encodeWordList vs) = true :: v := by
              simpa [evalNext, g.isLt, hgr] using hv
            have hb := L.eval_safe_bound g vs v hlt hvs hv'
            have hmul := Nat.mul_le_mul (Nat.le_max_left L.c0 cR)
              (Nat.pow_le_pow_right (Nat.succ_pos (maxNormVec P O g vs)) (Nat.le_max_left L.d0 dR))
            exact Nat.le_trans hb (Nat.add_le_add_left hmul _) }⟩

/-- **Bonfante–Marion–Moyen `FP` Soundness (`supInterp_predicative_to_fp`):**
Every word function computed by a first-order program admitting a polynomial sup-interpretation
and predicative path ordering (`InSupInterpFOPComputable F`) is polynomial-time computable on
physical clocked `BinaryMachine`s (`BMPolyTimeFn F`). -/
theorem supInterp_predicative_to_fp {F : Word → Word}
    (h : InSupInterpFOPComputable F) : BMPolyTimeFn F := by
  rcases h with ⟨P, _, O, heval⟩
  obtain ⟨L⟩ := exists_lowerSpec P O (O.rank P.main + 1)
  have hmain_core : CorePolyTimeFn fun w => (L.eval P.main.1 (pairWord w [])).tail :=
    core_tailW_of (core_comp (L.eval_core P.main (Nat.lt_succ_self _))
      (core_pair core_id (core_const [])))
  have hmain_eq : ∀ w : Word, (L.eval P.main.1 (pairWord w [])).tail = F w := by
    intro w
    have hsp := (L.eval_spec P.main [w] (Nat.lt_succ_self _) P.main_arity.symm).1 (F w)
    have hev : EvalFOP P (.call P.main.1 ([w].map wordToTerm)) (fun _ => []) (F w) := by
      simpa using heval w
    have hl : L.eval P.main.1 (pairWord w []) = true :: F w := hsp.mpr hev
    rw [hl]
    rfl
  exact (corePolyTimeFn_iff_bmPolyTimeFn F).mp (hmain_core.of_eq hmain_eq)

end SuffixDPAndSoundness
end PNP.BonfanteMarionSupInterpretations
