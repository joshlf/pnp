/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.HNOS96MultivaluedAndTournamentCore

/-!
# Self-Checking Tournament Domination, `co-NP ⊆ NP/poly`, and `Σ_2^P` Collapse (HNOS 1996)

This module proves the core complexity-theoretic collapses of
Lane A. Hemaspaandra, Ashish V. Naik, Mitsunori Ogiwara, and Alan L. Selman,
*"P-Selective Sets and Reducing Search to Decision vs. Self-Reducibility"*,
*Journal of Computer and System Sciences* **53**(2):194–209 (1996),
`doi:10.1006/jcss.1996.0061` (preliminary version: A. V. Naik, M. Ogiwara, and A. L. Selman,
*8th IEEE Structure in Complexity Theory Conference (SCT '93)*, pp. 52–64,
`doi:10.1109/sct.1993.336541`).

## Main Components

1. **Dual characterization of single-valued selectors and `Fin r` Skolemization (Section 1).**
   Whenever `d ∈ L`, an `NPSV`-selector `g` is guaranteed to be defined on `(z, d)` with a unique
   output in `{z, d}`. Consequently, for `z ≠ d`, the existential condition `g(z, d) = d` is
   equivalent to the purely universal (`co-NP`) condition `∀ w, G(z, d, w) ≠ some z`
   (`npsv_selector_mem_iff_not_other`). Combined with finite Skolemization over `Fin r`
   (`fin_exists_forall_iff_forall_exists`) and the tournament dominating-set lemma of
   `PNP.HNOS96MultivaluedAndTournamentCore`, every length slice `L^{=m}` admits a dominating list
   `D` of size at most `m + 1` (`sliceDominatingSet_of_symSelector`).
2. **`co-NP ⊆ NP/poly` (Section 2).** Using `D_n` as quadratic-length advice, a concrete clocked
   verifier `coNPAdviceVerifier` decides `L̄` in `NP/poly` for every `NPSV`-selective language `L`
   (`hnos96_npsv_selective_compl_in_npPoly`,
   `hnos96_npmv_refines_npsv_implies_coNP_in_npPoly`).
3. **Self-checking `Σ_2^P` collapse: `Π_2^P ⊆ Σ_2^P` (Section 3).** Given `A ∈ Π_2^P` with
   `A x ↔ ∀ y (|y| ≤ p_y(|x|)), B(x, y) = true` (`B ∈ NP`), we pass to the padded `NP` language
   `padLang B` so all queries `z_y = padWord M_raw (pairWord x y)` share a single length
   `M = 2|x| + 2 + p_y(|x|)`. A single existential block guesses a candidate dominating list `D`
   of at most `M + 1` members of `(padLang B)^{=M}` together with their `NP`-witnesses, and a
   single universal block simultaneously certifies:
   - *Self-checking domination (`Fin r` Skolemization):* every `z ∈ (padLang B)^{=M}` either lies
     in `D` or beats some `d_i ∈ D` (`∃ i < r, G(z, d_i, W i) ≠ some d_i`), and
   - *Membership certification (`Fin r` Skolemization):* every query `z_y` either lies in `D` or
     beats some `d_i ∈ D` (`∃ i < r, G(z_y, d_i, W i) ≠ some d_i`), which forces `z_y ∈ padLang B`
     because any `z_y ∉ padLang B` loses to every `d_i ∈ D ⊆ padLang B`.
   The concrete clocked verifier `hnosSigma2Verifier` witnesses `A ∈ Σ_2^P`
   (`hnos96_pi2_subset_sigma2_of_all_np_npsv_selective`,
   `hnos96_pi2_subset_sigma2_of_npmv_refines_npsv`). We also record the dual self-checking
   rejection predicate `SelfCheckingRejectionPred` certifying non-membership via domination.
4. **Upward Polynomial Hierarchy collapse (Section 4).** Closure of `Σ_k^P` and `Π_k^P` under
   `WordProg` preimages, `P` Boolean combinations, dummy-quantifier lifting, and adjacent
   existential quantifier merging yields `Π_2^P ⊆ Σ_2^P → PH = Σ_2^P = Π_2^P`
   (`ph_collapse_to_sigma2_of_pi2_subset_sigma2`, `hnos96_ph_eq_sigma2_of_npmv_refines_npsv`).
-/

set_option autoImplicit false

namespace PNP.HNOS96

/-! ## Section 1: Dual Characterization of `NPSV`-Selectors and `Fin r` Skolemization -/

/-- **Dual characterization of single-valued selectors.** Let `g` be an `NPSV`-selector for `L`
implemented by clocked verifier `G` with witness bound `pG`. Whenever `L d = true` and `z ≠ d`:
1. `g (pairWord z d) d ↔ ¬ g (pairWord z d) z`,
2. `g (pairWord z d) d ↔ ∀ w, |w| ≤ pG(|pairWord z d|) → G(pairWord (pairWord z d) w) ≠ true :: z`,
3. `g (pairWord z d) z ↔ ∀ w, |w| ≤ pG(|pairWord z d|) → G(pairWord (pairWord z d) w) ≠ true :: d`. -/
theorem npsv_selector_mem_iff_not_other {L : Lang} {g : MVFun}
    {G : WordProg} {tG pG : PolyBound}
    (hSel : IsNPSVSelector L g)
    (hG : Clocked G tG ∧ ∀ p out : Word, g p out ↔
      ∃ w : Word, w.length ≤ pG.eval p.length ∧ decodeOption (G.eval (pairWord p w)) = some out)
    {z d : Word} (hd : L d = true) (hne : z ≠ d) :
    (g (pairWord z d) d ↔ ¬ g (pairWord z d) z) ∧
    (g (pairWord z d) d ↔
      ∀ w : Word, w.length ≤ pG.eval (pairWord z d).length →
        G.eval (pairWord (pairWord z d) w) ≠ true :: z) ∧
    (g (pairWord z d) z ↔
      ∀ w : Word, w.length ≤ pG.eval (pairWord z d).length →
        G.eval (pairWord (pairWord z d) w) ≠ true :: d) := by
  obtain ⟨⟨_, hSV⟩, hDom, hOut⟩ := hSel
  have hdef : ∃ out : Word, g (pairWord z d) out := hDom z d (Or.inr hd)
  have h1 : g (pairWord z d) d ↔ ¬ g (pairWord z d) z := by
    constructor
    · intro hgd hgz
      exact hne (hSV (pairWord z d) z d hgz hgd)
    · intro hnz
      obtain ⟨out, hout⟩ := hdef
      rcases hOut z d out hout with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact absurd hout hnz
      · exact hout
  have h2 : g (pairWord z d) d ↔
      ∀ w : Word, w.length ≤ pG.eval (pairWord z d).length →
        G.eval (pairWord (pairWord z d) w) ≠ true :: z := by
    rw [h1, hG.2 (pairWord z d) z]
    simp only [decodeOption_eq_some_iff]
    constructor
    · intro hno w hw heq
      exact hno ⟨w, hw, heq⟩
    · rintro hall ⟨w, hw, heq⟩
      exact hall w hw heq
  have h3 : g (pairWord z d) z ↔
      ∀ w : Word, w.length ≤ pG.eval (pairWord z d).length →
        G.eval (pairWord (pairWord z d) w) ≠ true :: d := by
    have hzd : g (pairWord z d) z ↔ ¬ g (pairWord z d) d := by
      constructor
      · intro hgz hgd
        exact hne (hSV (pairWord z d) z d hgz hgd)
      · intro hnd
        obtain ⟨out, hout⟩ := hdef
        rcases hOut z d out hout with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact hout
        · exact absurd hout hnd
    rw [hzd, hG.2 (pairWord z d) d]
    simp only [decodeOption_eq_some_iff]
    constructor
    · intro hno w hw heq
      exact hno ⟨w, hw, heq⟩
    · rintro hall ⟨w, hw, heq⟩
      exact hall w hw heq
  exact ⟨h1, h2, h3⟩

/-- If `z ∉ L` and `d ∈ L`, every `NPSV`-selector `g` for `L` outputs `d` on `(z, d)` and never
outputs `z`. -/
theorem npsv_selector_out_of_not_mem {L : Lang} {g : MVFun} (hSel : IsNPSVSelector L g)
    {z d : Word} (hz : L z = false) (hd : L d = true) :
    g (pairWord z d) d ∧ ¬ g (pairWord z d) z := by
  obtain ⟨⟨_, hSV⟩, hDom, hOut⟩ := hSel
  have hne : z ≠ d := by
    intro h
    rw [h, hd] at hz
    cases hz
  obtain ⟨out, hout⟩ := hDom z d (Or.inr hd)
  rcases hOut z d out hout with ⟨houtEq, hLz⟩ | ⟨houtEq, _⟩
  · rw [hz] at hLz; cases hLz
  · rw [houtEq] at hout
    exact ⟨hout, fun hgz => hne (hSV (pairWord z d) z d hgz hout)⟩

/-- **Finite Skolemization over `Fin r`.** Distributing an existential quantifier over a finite
index set `Fin r` across a universal quantifier is equivalent to swapping the quantifiers via a
finite tuple `W : Fin r → α`. -/
theorem fin_exists_forall_iff_forall_exists {α : Type*} {r : Nat} (P : Fin r → α → Prop) :
    (∃ i : Fin r, ∀ w : α, P i w) ↔ (∀ W : Fin r → α, ∃ i : Fin r, P i (W i)) := by
  constructor
  · rintro ⟨i, hi⟩ W
    exact ⟨i, hi (W i)⟩
  · intro hall
    by_contra hno
    push Not at hno
    choose W hW using hno
    obtain ⟨i, hi⟩ := hall W
    exact hW i hi

/-- **Slice dominating list from a symmetric `NPSV`-selector.** For any language `L`, any
symmetric `NPSV`-selector `g` for `L`, and any length `m`, there exists a list `D` of at most
`m + 1` length-`m` words in `L` such that every `z ∈ L` of length `m` either lies in `D` or
satisfies `g (pairWord z d) z` for some `d ∈ D`. -/
theorem sliceDominatingSet_of_symSelector {L : Lang} {g : MVFun}
    (hSel : IsNPSVSelector L g) (hSym : IsSymmetricMVFun g) (m : Nat) :
    ∃ D : List Word, D.length ≤ m + 1 ∧
      (∀ d ∈ D, d.length = m ∧ L d = true) ∧
      (∀ z : Word, z.length = m → L z = true → z ∈ D ∨ ∃ d ∈ D, g (pairWord z d) z) := by
  classical
  obtain ⟨⟨_, hSV⟩, hDom, hOut⟩ := hSel
  let S : Finset Word := (wordSliceUniv m).filter (fun z => L z = true)
  have hS_mem : ∀ z : Word, z ∈ S ↔ z.length = m ∧ L z = true := fun z => by
    simp [S, mem_wordSliceUniv]
  let sel : Word → Word → Word := fun x y =>
    if h : L x = true ∨ L y = true then Classical.choose (hDom x y h) else x
  have hsel_spec : ∀ x y : Word, (h : L x = true ∨ L y = true) → g (pairWord x y) (sel x y) := by
    intro x y h
    simp only [sel, h, ↓reduceDIte]
    exact Classical.choose_spec (hDom x y h)
  have hsel_tour : ∀ x ∈ S, ∀ y ∈ S, (sel x y = x ∨ sel x y = y) ∧ sel x y = sel y x := by
    intro x hx y hy
    have hLx : L x = true := ((hS_mem x).mp hx).2
    have hLy : L y = true := ((hS_mem y).mp hy).2
    have hxy : g (pairWord x y) (sel x y) := hsel_spec x y (Or.inl hLx)
    have hyx : g (pairWord y x) (sel y x) := hsel_spec y x (Or.inl hLy)
    have hxy' : g (pairWord x y) (sel y x) := (hSym x y (sel y x)).mpr hyx
    have hchoice : sel x y = x ∨ sel x y = y := by
      rcases hOut x y (sel x y) hxy with ⟨h, _⟩ | ⟨h, _⟩
      · exact Or.inl h
      · exact Or.inr h
    exact ⟨hchoice, hSV (pairWord x y) (sel x y) (sel y x) hxy hxy'⟩
  obtain ⟨Dset, hDsub, hDcard, hDdom⟩ :=
    tournament_word_slice_dominating_set m S (fun w hw => ((hS_mem w).mp hw).1) sel hsel_tour
  refine ⟨Dset.toList, ?_, ?_, ?_⟩
  · simpa [Finset.length_toList] using hDcard
  · intro d hd
    exact (hS_mem d).mp (hDsub (Finset.mem_toList.mp hd))
  · intro z hzLen hLz
    have hzS : z ∈ S := (hS_mem z).mpr ⟨hzLen, hLz⟩
    rcases hDdom z hzS with hzD | ⟨d, hdD, hbeat⟩
    · exact Or.inl (Finset.mem_toList.mpr hzD)
    · refine Or.inr ⟨d, Finset.mem_toList.mpr hdD, ?_⟩
      have hg := hsel_spec z d (Or.inl hLz)
      rwa [hbeat] at hg

/-! ## Section 2: Flagship Theorem 1 — `co-NP ⊆ NP/poly` -/

/-- Clocked `NP/poly` verifier for `compLang L` given an `NPSV`-selector transducer `G` (with
witness bound `pG`). On `pairWord x (pairWord adv wit)`, parses `r = |fstWord adv|`,
`D_enc = sndWord adv`, and checks for every `i < r` that `x ≠ d_i`, `|w_i| ≤ pG(|pairWord x d_i|)`,
and `G.eval (pairWord (pairWord x d_i) w_i) = true :: d_i`. -/
def coNPAdviceVerifier (G : WordProg) (pG : PolyBound) : WordProg :=
  let inp := WordProg.fst
  let idx := WordProg.snd
  let xP := WordProg.comp .fst inp
  let advP := WordProg.comp .fst (.comp .snd inp)
  let witP := WordProg.comp .snd (.comp .snd inp)
  let dEncP := WordProg.comp .snd advP
  let dP := nthProg dEncP idx
  let wP := nthProg witP idx
  let xdP := WordProg.pair xP dP
  let itemCheck : WordProg :=
    ((WordProg.eqW xP dP).notB).andB
      ((lenLeProg wP (polyLenProg pG xdP)).andB
        (.eqW (.comp G (.pair xdP wP)) (.app (.const [true]) dP)))
  allIdxProg (.comp .fst (.comp .fst .snd)) itemCheck

/-- Exact acceptance characterization of `coNPAdviceVerifier`. -/
theorem accepts_coNPAdviceVerifier (G : WordProg) (pG : PolyBound) (x adv wit : Word) :
    (coNPAdviceVerifier G pG).accepts (pairWord x (pairWord adv wit)) = true ↔
      ∀ i < (fstWord adv).length,
        let d := nthWord (sndWord adv) i
        let w := nthWord wit i
        x ≠ d ∧ w.length ≤ pG.eval (pairWord x d).length ∧
          G.eval (pairWord (pairWord x d) w) = true :: d := by
  unfold coNPAdviceVerifier
  rw [accepts_allIdxProg, decide_eq_true_eq]
  simp only [WordProg.eval, fstWord_pairWord, sndWord_pairWord]
  constructor
  · intro hall i hi
    have hitem := hall i hi
    simp only [WordProg.accepts_andB, WordProg.accepts_notB, WordProg.accepts_eqW,
      accepts_lenLeProg, eval_polyLenProg, eval_nthProg, unary_length, WordProg.eval,
      fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq, List.cons_append, List.nil_append] at hitem
    exact ⟨hitem.1, hitem.2.1, hitem.2.2⟩
  · intro hall i hi
    obtain ⟨hne, hlen, hGe⟩ := hall i hi
    simp only [WordProg.accepts_andB, WordProg.accepts_notB, WordProg.accepts_eqW,
      accepts_lenLeProg, eval_polyLenProg, eval_nthProg, unary_length, WordProg.eval,
      fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq, List.cons_append, List.nil_append]
    exact ⟨hne, hlen, hGe⟩

/-- **HNOS (1996), Flagship Theorem 1A.** The complement of every `NPSV`-selective language lies
in `NP/poly`. -/
theorem hnos96_npsv_selective_compl_in_npPoly {L : Lang} (hSel : InNPSVSelective L) :
    InNPPoly (compLang L) := by
  classical
  obtain ⟨g, hSelG, hSymG⟩ := npsv_selector_symmetrize hSel
  have ⟨⟨⟨G, tG, pG, htG, hG_spec⟩, _⟩, _, _⟩ := hSelG
  let Dfam : Nat → List Word := fun n =>
    Classical.choose (sliceDominatingSet_of_symSelector hSelG hSymG n)
  have hDfam : ∀ n : Nat,
      (Dfam n).length ≤ n + 1 ∧
      (∀ d ∈ Dfam n, d.length = n ∧ L d = true) ∧
      (∀ z : Word, z.length = n → L z = true →
        z ∈ Dfam n ∨ ∃ d ∈ Dfam n, g (pairWord z d) z) :=
    fun n => Classical.choose_spec (sliceDominatingSet_of_symSelector hSelG hSymG n)
  let adv : Nat → Word := fun n => pairWord (unary (Dfam n).length) (encodeList (Dfam n))
  let pA : PolyBound :=
    (((PolyBound.const 2).mul PolyBound.lin).add (PolyBound.const 1)).add
      (PolyBound.lin.mul (((PolyBound.const 2).mul PolyBound.lin).add (PolyBound.const 1)))
  have hAdvLen : ∀ n : Nat, (adv n).length ≤ pA.eval n := by
    intro n
    have hDlen : (Dfam n).length ≤ n + 1 := (hDfam n).1
    have hDmem : ∀ d ∈ Dfam n, d.length ≤ n := fun d hd => le_of_eq ((hDfam n).2.1 d hd).1
    have hEnc : (encodeList (Dfam n)).length ≤ (n + 1) * (2 * n + 1) := by
      have h1 := encodeList_length_le (Dfam n) n hDmem
      exact h1.trans (Nat.mul_le_mul_right _ hDlen)
    have h1 : 2 * (Dfam n).length + 1 ≤
        (((PolyBound.const 2).mul PolyBound.lin).add (PolyBound.const 1)).eval n := by
      have ha : 2 * (Dfam n).length ≤ ((PolyBound.const 2).mul PolyBound.lin).eval n :=
        PolyBound.mul_le (PolyBound.const_le 2 n) (by simpa using hDlen)
      exact PolyBound.add_le ha (PolyBound.const_le 1 n)
    have h2 : (n + 1) * (2 * n + 1) ≤
        (PolyBound.lin.mul (((PolyBound.const 2).mul PolyBound.lin).add (PolyBound.const 1))).eval n := by
      have hb : 2 * n + 1 ≤
          (((PolyBound.const 2).mul PolyBound.lin).add (PolyBound.const 1)).eval n :=
        PolyBound.add_le (PolyBound.mul_le (PolyBound.const_le 2 n) (PolyBound.id_le n))
          (PolyBound.const_le 1 n)
      exact PolyBound.mul_le (by simp) hb
    simpa [adv, pairWord_length, unary_length] using PolyBound.add_le h1 (hEnc.trans h2)
  let pairSliceLen : PolyBound := ((PolyBound.const 3).mul PolyBound.lin).add (PolyBound.const 1)
  let pGSlice : PolyBound := pG.comp pairSliceLen
  let pW : PolyBound :=
    PolyBound.lin.mul (((PolyBound.const 2).mul pGSlice).add (PolyBound.const 1))
  let V : WordProg := coNPAdviceVerifier G pG
  obtain ⟨tV, htV⟩ := V.exists_clock
  refine ⟨V, tV, pA, pW, adv, htV, hAdvLen, fun x => ?_⟩
  have hDspec := hDfam x.length
  rw [compLang, Bool.not_eq_true']
  constructor
  · intro hLxF
    have hexW : ∀ i : Fin (Dfam x.length).length,
        ∃ w : Word, w.length ≤ pG.eval (pairWord x ((Dfam x.length)[i.val])).length ∧
          G.eval (pairWord (pairWord x ((Dfam x.length)[i.val])) w) =
            true :: (Dfam x.length)[i.val] := by
      intro i
      have hdMem : (Dfam x.length)[i.val] ∈ Dfam x.length := List.getElem_mem i.isLt
      have hdL : L ((Dfam x.length)[i.val]) = true := (hDspec.2.1 _ hdMem).2
      have hgd : g (pairWord x ((Dfam x.length)[i.val])) ((Dfam x.length)[i.val]) :=
        (npsv_selector_out_of_not_mem hSelG hLxF hdL).1
      obtain ⟨w, hw, hdec⟩ := (hG_spec _ _).mp hgd
      exact ⟨w, hw, (decodeOption_eq_some_iff _ _).mp hdec⟩
    choose W hW using hexW
    let wList : List Word := List.ofFn W
    refine ⟨encodeList wList, ?_, ?_⟩
    · have hWlen : ∀ w ∈ wList, w.length ≤ pGSlice.eval x.length := by
        intro w hw
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
        have hdLen : ((Dfam x.length)[i.val]).length = x.length :=
          (hDspec.2.1 _ (List.getElem_mem i.isLt)).1
        have hpair : (pairWord x ((Dfam x.length)[i.val])).length ≤ pairSliceLen.eval x.length := by
          rw [pairWord_length, hdLen]
          have h3 : 3 * x.length ≤ ((PolyBound.const 3).mul PolyBound.lin).eval x.length :=
            PolyBound.mul_le (PolyBound.const_le 3 x.length) (PolyBound.id_le x.length)
          have htot : 3 * x.length + 1 ≤ pairSliceLen.eval x.length :=
            PolyBound.add_le h3 (PolyBound.const_le 1 x.length)
          omega
        exact (hW i).1.trans (PolyBound.comp_le hpair)
      have hEnc := encodeList_length_le wList (pGSlice.eval x.length) hWlen
      have hLen : wList.length ≤ x.length + 1 := by
        simpa [wList, List.length_ofFn] using hDspec.1
      have h1 : (encodeList wList).length ≤ (x.length + 1) * (2 * pGSlice.eval x.length + 1) :=
        hEnc.trans (Nat.mul_le_mul_right _ hLen)
      have h2 : 2 * pGSlice.eval x.length + 1 ≤
          (((PolyBound.const 2).mul pGSlice).add (PolyBound.const 1)).eval x.length :=
        PolyBound.add_le (PolyBound.mul_le (PolyBound.const_le 2 x.length) (le_refl _))
          (PolyBound.const_le 1 x.length)
      exact h1.trans (PolyBound.mul_le (by simp) h2)
    · rw [accepts_coNPAdviceVerifier]
      intro i hi
      simp only [adv, fstWord_pairWord, sndWord_pairWord, unary_length] at hi ⊢
      rw [nthWord_encodeList (Dfam x.length) i hi,
        nthWord_encodeList wList i (by simpa [wList] using hi)]
      have hwi : wList[i]'(by simpa [wList] using hi) = W ⟨i, hi⟩ := by simp [wList]
      rw [hwi]
      have hdL : L ((Dfam x.length)[i]) = true := (hDspec.2.1 _ (List.getElem_mem hi)).2
      have hne : x ≠ (Dfam x.length)[i] := by
        intro h
        rw [h, hdL] at hLxF
        cases hLxF
      exact ⟨hne, (hW ⟨i, hi⟩).1, (hW ⟨i, hi⟩).2⟩
  · rintro ⟨wit, _, hacc⟩
    rw [accepts_coNPAdviceVerifier] at hacc
    cases hLx : L x with
    | false => rfl
    | true =>
      rcases hDspec.2.2 x rfl hLx with hxD | ⟨d, hdD, hbeat⟩
      · obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hxD
        have hstep := hacc i (by simp [adv, hi])
        simp only [adv, sndWord_pairWord, nthWord_encodeList (Dfam x.length) i hi] at hstep
        exact absurd heq.symm hstep.1
      · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hdD
        have hstep := hacc i (by simp [adv, hi])
        simp only [adv, sndWord_pairWord, nthWord_encodeList (Dfam x.length) i hi] at hstep
        have hgd : g (pairWord x ((Dfam x.length)[i])) ((Dfam x.length)[i]) :=
          (hG_spec _ _).mpr ⟨nthWord wit i, hstep.2.1,
            (decodeOption_eq_some_iff _ _).mpr hstep.2.2⟩
        exact absurd (hSelG.1.2 _ _ _ hbeat hgd) hstep.1

/-- **HNOS (1996), Flagship Theorem 1B.** If every `NP` language is `NPSV`-selective, then
`co-NP ⊆ NP/poly`. -/
theorem hnos96_all_np_npsv_selective_implies_coNP_in_npPoly
    (hAll : ∀ L : Lang, InNP L → InNPSVSelective L) :
    ∀ L : Lang, InCoNP L → InNPPoly L := by
  intro L hCoNP
  have hSel : InNPSVSelective (compLang L) := hAll (compLang L) hCoNP
  simpa using hnos96_npsv_selective_compl_in_npPoly hSel

/-- **HNOS (1996), Flagship Theorem 1C (`NPMV ⊆_c NPSV → co-NP ⊆ NP/poly`).** If every `NPMV`
function has an `NPSV` refinement, then every `co-NP` language lies in `NP/poly`. -/
theorem hnos96_npmv_refines_npsv_implies_coNP_in_npPoly
    (hRef : ∀ f : MVFun, InNPMV f → ∃ g : MVFun, InNPSV g ∧ Refines g f) :
    ∀ L : Lang, InCoNP L → InNPPoly L :=
  hnos96_all_np_npsv_selective_implies_coNP_in_npPoly
    (hnos96_npmv_refines_npsv_implies_all_np_npsv_selective hRef)

/-! ## Section 3: Self-Checking `Σ_2^P` Collapse (`Π_2^P ⊆ Σ_2^P`) -/

/-- Padded version of a language `L`: strips fixed-width padding with `unpadWord` before testing
membership in `L`. -/
def padLang (L : Lang) : Lang := fun u => L (unpadWord u)

/-- `padLang L` agrees with `L` on every padded word `padWord m w`. -/
@[simp] theorem padLang_padWord (L : Lang) (m : Nat) (w : Word) :
    padLang L (padWord m w) = L w := by
  simp [padLang]

/-- If `L ∈ NP`, then `padLang L ∈ NP` (with the exact same witness-length bound). -/
theorem inNP_padLang {L : Lang} (hL : InNP L) : InNP (padLang L) := by
  obtain ⟨V, _, pV, _, hV⟩ := hL
  let uP := WordProg.fst
  let wP := WordProg.snd
  let unpP := WordProg.comp unpadProg uP
  let V' : WordProg :=
    (lenLeProg wP (polyLenProg pV unpP)).andB (.comp V (.pair unpP wP))
  obtain ⟨tV', htV'⟩ := V'.exists_clock
  refine ⟨V', tV', pV, htV', fun u => ?_⟩
  have hV'_acc : ∀ w : Word,
      V'.accepts (pairWord u w) =
        (decide (w.length ≤ pV.eval (unpadWord u).length) &&
          V.accepts (pairWord (unpadWord u) w)) := by
    intro w
    simp only [V', WordProg.accepts_andB, accepts_lenLeProg, eval_polyLenProg, unary_length]
    simp [uP, wP, unpP, WordProg.accepts, WordProg.eval]
  rw [padLang, hV (unpadWord u)]
  constructor
  · rintro ⟨w, hw, hacc⟩
    refine ⟨w, hw.trans (pV.mono (unpadWord_length_le u)), ?_⟩
    rw [hV'_acc w]
    simp [hw, hacc]
  · rintro ⟨w, _, hacc⟩
    rw [hV'_acc w] at hacc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hacc
    exact ⟨w, hacc.1, hacc.2⟩

/-- The `WordProg` computing the raw padding width `M_raw(|x|) = 2 * |x| + 1 + p_y(|x|)` in unary
from a program `xP` evaluating to `x`. -/
def mRawProg (p_y : PolyBound) (xP : WordProg) : WordProg :=
  .app (.app xP xP) (.app (.const [true]) (polyLenProg p_y xP))

/-- `mRawProg p_y xP` has length `2 * |xP x| + 1 + p_y(|xP x|)`. -/
@[simp] theorem length_eval_mRawProg (p_y : PolyBound) (xP : WordProg) (u : Word) :
    ((mRawProg p_y xP).eval u).length = 2 * (xP.eval u).length + 1 + p_y.eval (xP.eval u).length := by
  simp only [mRawProg, WordProg.eval, eval_polyLenProg, List.length_append, List.length_singleton,
    unary_length]
  omega

/-- The `WordProg` computing `M(|x|) = M_raw(|x|) + 1` in unary from `xP`. -/
def mFixedProg (p_y : PolyBound) (xP : WordProg) : WordProg :=
  .app (mRawProg p_y xP) (.const [true])

/-- `mFixedProg p_y xP` has length `2 * |xP x| + 2 + p_y(|xP x|)`. -/
@[simp] theorem length_eval_mFixedProg (p_y : PolyBound) (xP : WordProg) (u : Word) :
    ((mFixedProg p_y xP).eval u).length =
      2 * (xP.eval u).length + 1 + p_y.eval (xP.eval u).length + 1 := by
  simp only [mFixedProg, WordProg.eval, List.length_append, length_eval_mRawProg,
    List.length_singleton]

/-- The `WordProg` computing `3 * M(|x|) + 1` in unary from `xP`, the exact length of
`pairWord z d` for `|z| = |d| = M(|x|)`. -/
def mPairProg (p_y : PolyBound) (xP : WordProg) : WordProg :=
  let mP := mFixedProg p_y xP
  .app (.app mP mP) (.app mP (.const [true]))

/-- `mPairProg p_y xP` has length `3 * M(|xP x|) + 1`. -/
@[simp] theorem length_eval_mPairProg (p_y : PolyBound) (xP : WordProg) (u : Word) :
    ((mPairProg p_y xP).eval u).length =
      3 * (2 * (xP.eval u).length + 1 + p_y.eval (xP.eval u).length + 1) + 1 := by
  simp only [mPairProg, WordProg.eval, List.length_append, length_eval_mFixedProg,
    List.length_singleton]
  omega

/-- **The HNOS (1996) Self-Checking `Σ_2^P` Verifier.**
Given:
- `V_pad` with witness bound `p_L`: `NP`-verifier for `padLang B`,
- `G` with witness bound `p_G`: symmetric `NPSV`-selector transducer for `padLang B`,
- `p_y`: universal quantifier bound for `A x ↔ ∀ y (|y| ≤ p_y(|x|)), B (pairWord x y) = true`.

On input `pairWord x (pairWord u_ex u_all)`:
- Parses `u_ex` into `r = |fstWord u_ex|`, `D_enc = fstWord (sndWord u_ex)`,
  `sw_enc = sndWord (sndWord u_ex)`.
- Parses `u_all` into `y = nthWord u_all 0`, `z = nthWord u_all 1`, `w_z = nthWord u_all 2`,
  `W_enc = nthWord u_all 3`.
- Verifies:
  0. *Validity of `D`*: `r ≤ M + 1` and `∀ i < r, |d_i| = M ∧ |sw_i| ≤ p_L(M) ∧ V_pad(d_i, sw_i)`.
  1. *Self-checking domination (`Fin r` Skolemization)*: if `|z| = M ∧ |w_z| ≤ p_L(M) ∧ V_pad(z, w_z)`
     and `∀ i < r, |W_i| ≤ p_G(3M + 1)`, then
     `(∃ i < r, z = d_i) ∨ (∃ i < r, G(z, d_i, W_i) ≠ true :: d_i)`.
  2. *Membership certification of `z_y = padWord M_raw (pairWord x y)` (`Fin r` Skolemization)*:
     if `|y| ≤ p_y(|x|) ∧ ∀ i < r, |W_i| ≤ p_G(3M + 1)`, then
     `(∃ i < r, z_y = d_i) ∨ (∃ i < r, G(z_y, d_i, W_i) ≠ true :: d_i)`. -/
def hnosSigma2Verifier (V_pad G : WordProg) (p_y p_L p_G : PolyBound) : WordProg :=
  let xP := WordProg.fst
  let uExP := WordProg.comp .fst .snd
  let uAllP := WordProg.comp .snd .snd
  let rP := WordProg.comp .fst uExP
  let dEncP := WordProg.comp .fst (.comp .snd uExP)
  let swEncP := WordProg.comp .snd (.comp .snd uExP)
  let mRawP := mRawProg p_y xP
  let mP := mFixedProg p_y xP
  let mPairP := mPairProg p_y xP
  let bYP := polyLenProg p_y xP
  let bLP := polyLenProg p_L mP
  let bGP := polyLenProg p_G mPairP
  let inpI := WordProg.fst
  let iI := WordProg.snd
  let xI := WordProg.comp xP inpI
  let dEncI := WordProg.comp dEncP inpI
  let swEncI := WordProg.comp swEncP inpI
  let mI := WordProg.comp mP inpI
  let bLI := WordProg.comp bLP inpI
  let bGI := WordProg.comp bGP inpI
  let mRawI := WordProg.comp mRawP inpI
  let dI := nthProg dEncI iI
  let swI := nthProg swEncI iI
  let check0Item : WordProg :=
    (lenEqProg dI mI).andB
      ((lenLeProg swI bLI).andB (.comp V_pad (.pair dI swI)))
  let check0 : WordProg :=
    (lenLeProg rP (.app mP (.const [true]))).andB (allIdxProg rP check0Item)
  let yP := nthProg uAllP (.const [])
  let zP := nthProg uAllP (.const (unary 1))
  let wzP := nthProg uAllP (.const (unary 2))
  let wEncP := nthProg uAllP (.const (unary 3))
  let yI := WordProg.comp yP inpI
  let zI := WordProg.comp zP inpI
  let wEncI := WordProg.comp wEncP inpI
  let wiI := nthProg wEncI iI
  let allWLen : WordProg := allIdxProg rP (lenLeProg wiI bGI)
  let check1Ant : WordProg :=
    (lenEqProg zP mP).andB
      ((lenLeProg wzP bLP).andB ((WordProg.comp V_pad (.pair zP wzP)).andB allWLen))
  let check1Mem : WordProg := anyIdxProg rP (.eqW zI dI)
  let check1Beat : WordProg :=
    anyIdxProg rP
      ((WordProg.eqW (.comp G (.pair (.pair zI dI) wiI)) (.app (.const [true]) dI)).notB)
  let check1 : WordProg := check1Ant.impB (check1Mem.orB check1Beat)
  let zyI : WordProg := padProg mRawI (.pair xI yI)
  let check2Ant : WordProg := (lenLeProg yP bYP).andB allWLen
  let check2Mem : WordProg := anyIdxProg rP (.eqW zyI dI)
  let check2Beat : WordProg :=
    anyIdxProg rP
      ((WordProg.eqW (.comp G (.pair (.pair zyI dI) wiI)) (.app (.const [true]) dI)).notB)
  let check2 : WordProg := check2Ant.impB (check2Mem.orB check2Beat)
  check0.andB (check1.andB check2)

/-- Acceptance of a sequential composition `WordProg.comp p q` evaluates `p.accepts` on `q.eval x`. -/
theorem accepts_comp_wordProg (p q : WordProg) (x : Word) :
    (WordProg.comp p q).accepts x = p.accepts (q.eval x) := rfl

/-- Exact logical specification of `hnosSigma2Verifier`. -/
theorem accepts_hnosSigma2Verifier (V_pad G : WordProg) (p_y p_L p_G : PolyBound)
    (x uEx uAll : Word) :
    (hnosSigma2Verifier V_pad G p_y p_L p_G).accepts (pairWord x (pairWord uEx uAll)) = true ↔
      ((fstWord uEx).length ≤ 2 * x.length + 1 + p_y.eval x.length + 1 + 1 ∧
        ∀ i < (fstWord uEx).length,
          (nthWord (fstWord (sndWord uEx)) i).length = 2 * x.length + 1 + p_y.eval x.length + 1 ∧
          (nthWord (sndWord (sndWord uEx)) i).length ≤
            p_L.eval (2 * x.length + 1 + p_y.eval x.length + 1) ∧
          V_pad.accepts
            (pairWord (nthWord (fstWord (sndWord uEx)) i)
              (nthWord (sndWord (sndWord uEx)) i)) = true) ∧
      (((nthWord uAll 1).length = 2 * x.length + 1 + p_y.eval x.length + 1 ∧
          (nthWord uAll 2).length ≤ p_L.eval (2 * x.length + 1 + p_y.eval x.length + 1) ∧
          V_pad.accepts (pairWord (nthWord uAll 1) (nthWord uAll 2)) = true ∧
          ∀ i < (fstWord uEx).length,
            (nthWord (nthWord uAll 3) i).length ≤
              p_G.eval (3 * (2 * x.length + 1 + p_y.eval x.length + 1) + 1)) →
        (∃ i < (fstWord uEx).length, nthWord uAll 1 = nthWord (fstWord (sndWord uEx)) i) ∨
        (∃ i < (fstWord uEx).length,
          G.eval (pairWord (pairWord (nthWord uAll 1) (nthWord (fstWord (sndWord uEx)) i))
            (nthWord (nthWord uAll 3) i)) ≠
          true :: nthWord (fstWord (sndWord uEx)) i)) ∧
      (((nthWord uAll 0).length ≤ p_y.eval x.length ∧
          ∀ i < (fstWord uEx).length,
            (nthWord (nthWord uAll 3) i).length ≤
              p_G.eval (3 * (2 * x.length + 1 + p_y.eval x.length + 1) + 1)) →
        (∃ i < (fstWord uEx).length,
          padWord (2 * x.length + 1 + p_y.eval x.length) (pairWord x (nthWord uAll 0)) =
            nthWord (fstWord (sndWord uEx)) i) ∨
        (∃ i < (fstWord uEx).length,
          G.eval (pairWord
            (pairWord (padWord (2 * x.length + 1 + p_y.eval x.length) (pairWord x (nthWord uAll 0)))
              (nthWord (fstWord (sndWord uEx)) i))
            (nthWord (nthWord uAll 3) i)) ≠
          true :: nthWord (fstWord (sndWord uEx)) i)) := by
  unfold hnosSigma2Verifier
  dsimp only
  simp only [WordProg.accepts_andB, WordProg.accepts_impB, WordProg.accepts_orB,
    accepts_lenLeProg, accepts_lenEqProg, accepts_allIdxProg, accepts_anyIdxProg,
    WordProg.accepts_notB, WordProg.accepts_eqW, accepts_comp_wordProg]
  simp only [eval_polyLenProg, eval_nthProg, eval_padProg,
    length_eval_mRawProg, length_eval_mFixedProg, length_eval_mPairProg,
    WordProg.eval, fstWord_pairWord, sndWord_pairWord, unary_length,
    List.length_append, List.length_singleton, List.length_nil, List.cons_append, List.nil_append,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
    decide_eq_true_eq]
  simp only [ne_eq, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hr, hD⟩, h1, h2⟩
    refine ⟨⟨hr, fun i hi => ?_⟩, fun hAnt1 => ?_, fun hAnt2 => ?_⟩
    · have hi' := hD i hi
      exact ⟨hi'.1, hi'.2.1, hi'.2.2⟩
    · rcases h1 with hnot | hok
      · exfalso
        exact hnot ⟨hAnt1.1, hAnt1.2.1, hAnt1.2.2.1, hAnt1.2.2.2⟩
      · exact hok
    · rcases h2 with hnot | hok
      · exfalso
        exact hnot hAnt2
      · exact hok
  · rintro ⟨⟨hr, hD⟩, h1, h2⟩
    refine ⟨⟨hr, fun i hi => hD i hi⟩, ?_, ?_⟩
    · by_cases hAnt1 :
          (nthWord uAll 1).length = 2 * x.length + 1 + p_y.eval x.length + 1 ∧
          (nthWord uAll 2).length ≤ p_L.eval (2 * x.length + 1 + p_y.eval x.length + 1) ∧
          V_pad.accepts (pairWord (nthWord uAll 1) (nthWord uAll 2)) = true ∧
          ∀ i < (fstWord uEx).length,
            (nthWord (nthWord uAll 3) i).length ≤
              p_G.eval (3 * (2 * x.length + 1 + p_y.eval x.length + 1) + 1)
      · exact Or.inr (h1 hAnt1)
      · exact Or.inl hAnt1
    · by_cases hAnt2 :
          (nthWord uAll 0).length ≤ p_y.eval x.length ∧
          ∀ i < (fstWord uEx).length,
            (nthWord (nthWord uAll 3) i).length ≤
              p_G.eval (3 * (2 * x.length + 1 + p_y.eval x.length + 1) + 1)
      · exact Or.inr (h2 hAnt2)
      · exact Or.inl hAnt2

/-- Helper arithmetic bound: the existential witness encoding
`pairWord (unary r) (pairWord (encodeList D) (encodeList sw))` has length bounded by an explicit
polynomial in `|x|`. -/
theorem polyBound_hnos_uEx (p_y p_L : PolyBound) :
    ∃ pEx : PolyBound, ∀ (x : Word) (D sw : List Word),
      let M := 2 * x.length + 1 + p_y.eval x.length + 1
      D.length ≤ M + 1 →
      sw.length = D.length →
      (∀ d ∈ D, d.length = M) →
      (∀ w ∈ sw, w.length ≤ p_L.eval M) →
      (pairWord (unary D.length) (pairWord (encodeList D) (encodeList sw))).length ≤
        pEx.eval x.length := by
  let mB : PolyBound :=
    (((PolyBound.const 2).mul PolyBound.lin).add (PolyBound.const 2)).add p_y
  let rB : PolyBound := mB.add (PolyBound.const 1)
  let dEncB : PolyBound := rB.mul (((PolyBound.const 2).mul mB).add (PolyBound.const 1))
  let swEncB : PolyBound := rB.mul (((PolyBound.const 2).mul (p_L.comp mB)).add (PolyBound.const 1))
  let innerB : PolyBound := (((PolyBound.const 2).mul dEncB).add (PolyBound.const 1)).add swEncB
  let pEx : PolyBound := (((PolyBound.const 2).mul rB).add (PolyBound.const 1)).add innerB
  refine ⟨pEx, fun x D sw hDlen hswLen hDmem hswMem => ?_⟩
  have hM : 2 * x.length + 1 + p_y.eval x.length + 1 ≤ mB.eval x.length := by
    have h2x : 2 * x.length ≤ ((PolyBound.const 2).mul PolyBound.lin).eval x.length :=
      PolyBound.mul_le (PolyBound.const_le 2 x.length) (PolyBound.id_le x.length)
    have h2x2 : 2 * x.length + 2 ≤
        (((PolyBound.const 2).mul PolyBound.lin).add (PolyBound.const 2)).eval x.length :=
      PolyBound.add_le h2x (PolyBound.const_le 2 x.length)
    have htot : 2 * x.length + 2 + p_y.eval x.length ≤ mB.eval x.length :=
      PolyBound.add_le h2x2 (le_refl (p_y.eval x.length))
    omega
  have hr : D.length ≤ rB.eval x.length :=
    hDlen.trans (PolyBound.add_le hM (PolyBound.const_le 1 x.length))
  have hdEnc : (encodeList D).length ≤ dEncB.eval x.length := by
    have h1 := encodeList_length_le D (2 * x.length + 1 + p_y.eval x.length + 1)
      (fun d hd => le_of_eq (hDmem d hd))
    have h2 : 2 * (2 * x.length + 1 + p_y.eval x.length + 1) + 1 ≤
        (((PolyBound.const 2).mul mB).add (PolyBound.const 1)).eval x.length :=
      PolyBound.add_le (PolyBound.mul_le (PolyBound.const_le 2 x.length) hM)
        (PolyBound.const_le 1 x.length)
    exact h1.trans (PolyBound.mul_le hr h2)
  have hswEnc : (encodeList sw).length ≤ swEncB.eval x.length := by
    have h1 := encodeList_length_le sw (p_L.eval (2 * x.length + 1 + p_y.eval x.length + 1)) hswMem
    have hL : p_L.eval (2 * x.length + 1 + p_y.eval x.length + 1) ≤ (p_L.comp mB).eval x.length :=
      PolyBound.comp_le hM
    have h2 : 2 * p_L.eval (2 * x.length + 1 + p_y.eval x.length + 1) + 1 ≤
        (((PolyBound.const 2).mul (p_L.comp mB)).add (PolyBound.const 1)).eval x.length :=
      PolyBound.add_le (PolyBound.mul_le (PolyBound.const_le 2 x.length) hL)
        (PolyBound.const_le 1 x.length)
    have hr' : sw.length ≤ rB.eval x.length := hswLen ▸ hr
    exact h1.trans (PolyBound.mul_le hr' h2)
  have hInner : (pairWord (encodeList D) (encodeList sw)).length ≤ innerB.eval x.length := by
    rw [pairWord_length]
    exact PolyBound.add_le
      (PolyBound.add_le (PolyBound.mul_le (PolyBound.const_le 2 x.length) hdEnc)
        (PolyBound.const_le 1 x.length))
      hswEnc
  rw [pairWord_length, unary_length]
  exact PolyBound.add_le
    (PolyBound.add_le (PolyBound.mul_le (PolyBound.const_le 2 x.length) hr)
      (PolyBound.const_le 1 x.length))
    hInner

/-- Helper arithmetic bound: the universal challenge encoding
`encodeList [y, z, wz, encodeList W]` has length bounded by an explicit polynomial in `|x|`. -/
theorem polyBound_hnos_uAll (p_y p_L p_G : PolyBound) :
    ∃ pAll : PolyBound, ∀ (x y z wz : Word) (W : List Word),
      let M := 2 * x.length + 1 + p_y.eval x.length + 1
      y.length ≤ p_y.eval x.length →
      z.length ≤ M →
      wz.length ≤ p_L.eval M →
      W.length ≤ M + 1 →
      (∀ w ∈ W, w.length ≤ p_G.eval (3 * M + 1)) →
      (encodeList [y, z, wz, encodeList W]).length ≤ pAll.eval x.length := by
  let mB : PolyBound :=
    (((PolyBound.const 2).mul PolyBound.lin).add (PolyBound.const 2)).add p_y
  let rB : PolyBound := mB.add (PolyBound.const 1)
  let m3B : PolyBound := ((PolyBound.const 3).mul mB).add (PolyBound.const 1)
  let bLB : PolyBound := p_L.comp mB
  let bGB : PolyBound := p_G.comp m3B
  let wEncB : PolyBound := rB.mul (((PolyBound.const 2).mul bGB).add (PolyBound.const 1))
  let elemB : PolyBound := ((p_y.add mB).add bLB).add wEncB
  let pAll : PolyBound :=
    (PolyBound.const 4).mul (((PolyBound.const 2).mul elemB).add (PolyBound.const 1))
  refine ⟨pAll, fun x y z wz W hy hz hwz hWlen hWmem => ?_⟩
  have hM : 2 * x.length + 1 + p_y.eval x.length + 1 ≤ mB.eval x.length := by
    have h2x : 2 * x.length ≤ ((PolyBound.const 2).mul PolyBound.lin).eval x.length :=
      PolyBound.mul_le (PolyBound.const_le 2 x.length) (PolyBound.id_le x.length)
    have h2x2 : 2 * x.length + 2 ≤
        (((PolyBound.const 2).mul PolyBound.lin).add (PolyBound.const 2)).eval x.length :=
      PolyBound.add_le h2x (PolyBound.const_le 2 x.length)
    have htot : 2 * x.length + 2 + p_y.eval x.length ≤ mB.eval x.length :=
      PolyBound.add_le h2x2 (le_refl (p_y.eval x.length))
    omega
  have hr : W.length ≤ rB.eval x.length :=
    hWlen.trans (PolyBound.add_le hM (PolyBound.const_le 1 x.length))
  have h3M : 3 * (2 * x.length + 1 + p_y.eval x.length + 1) + 1 ≤ m3B.eval x.length :=
    PolyBound.add_le (PolyBound.mul_le (PolyBound.const_le 3 x.length) hM)
      (PolyBound.const_le 1 x.length)
  have hL : p_L.eval (2 * x.length + 1 + p_y.eval x.length + 1) ≤ bLB.eval x.length :=
    PolyBound.comp_le hM
  have hG : p_G.eval (3 * (2 * x.length + 1 + p_y.eval x.length + 1) + 1) ≤ bGB.eval x.length :=
    PolyBound.comp_le h3M
  have hwEnc : (encodeList W).length ≤ wEncB.eval x.length := by
    have h1 := encodeList_length_le W
      (p_G.eval (3 * (2 * x.length + 1 + p_y.eval x.length + 1) + 1)) hWmem
    have h2 : 2 * p_G.eval (3 * (2 * x.length + 1 + p_y.eval x.length + 1) + 1) + 1 ≤
        (((PolyBound.const 2).mul bGB).add (PolyBound.const 1)).eval x.length :=
      PolyBound.add_le (PolyBound.mul_le (PolyBound.const_le 2 x.length) hG)
        (PolyBound.const_le 1 x.length)
    exact h1.trans (PolyBound.mul_le hr h2)
  have hElem : ∀ u ∈ ([y, z, wz, encodeList W] : List Word), u.length ≤ elemB.eval x.length := by
    intro u hu
    have hpy_le : p_y.eval x.length ≤ elemB.eval x.length := by
      calc p_y.eval x.length
          ≤ (p_y.add mB).eval x.length :=
            (Nat.le_add_right _ _).trans (p_y.eval_add_le mB x.length)
        _ ≤ ((p_y.add mB).add bLB).eval x.length :=
            (Nat.le_add_right _ _).trans ((p_y.add mB).eval_add_le bLB x.length)
        _ ≤ elemB.eval x.length :=
            (Nat.le_add_right _ _).trans (((p_y.add mB).add bLB).eval_add_le wEncB x.length)
    have hm_le : mB.eval x.length ≤ elemB.eval x.length := by
      calc mB.eval x.length
          ≤ (p_y.add mB).eval x.length :=
            (Nat.le_add_left _ _).trans (p_y.eval_add_le mB x.length)
        _ ≤ ((p_y.add mB).add bLB).eval x.length :=
            (Nat.le_add_right _ _).trans ((p_y.add mB).eval_add_le bLB x.length)
        _ ≤ elemB.eval x.length :=
            (Nat.le_add_right _ _).trans (((p_y.add mB).add bLB).eval_add_le wEncB x.length)
    have hL_le : bLB.eval x.length ≤ elemB.eval x.length := by
      calc bLB.eval x.length
          ≤ ((p_y.add mB).add bLB).eval x.length :=
            (Nat.le_add_left _ _).trans ((p_y.add mB).eval_add_le bLB x.length)
        _ ≤ elemB.eval x.length :=
            (Nat.le_add_right _ _).trans (((p_y.add mB).add bLB).eval_add_le wEncB x.length)
    have hW_le : wEncB.eval x.length ≤ elemB.eval x.length :=
      (Nat.le_add_left _ _).trans (((p_y.add mB).add bLB).eval_add_le wEncB x.length)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact hy.trans hpy_le
    · exact (hz.trans hM).trans hm_le
    · exact (hwz.trans hL).trans hL_le
    · exact hwEnc.trans hW_le
  have h1 := encodeList_length_le [y, z, wz, encodeList W] (elemB.eval x.length) hElem
  have h2 : 2 * elemB.eval x.length + 1 ≤
      (((PolyBound.const 2).mul elemB).add (PolyBound.const 1)).eval x.length :=
    PolyBound.add_le (PolyBound.mul_le (PolyBound.const_le 2 x.length) (le_refl _))
      (PolyBound.const_le 1 x.length)
  simpa using h1.trans (PolyBound.mul_le (PolyBound.const_le 4 x.length) h2)

/-- **HNOS (1996), Flagship Theorem 2A (`NP ⊆ NPSV-sel → Π_2^P ⊆ Σ_2^P`).**
If every `NP` language is `NPSV`-selective, then every `Π_2^P` language lies in `Σ_2^P`.
A single existential block guesses a tournament dominating list `D` of `(padLang B)^{=M}` with
its `NP`-witnesses, and a single universal block both verifies self-checking domination of `D`
and certifies membership of every universal query `z_y = padWord M_raw (pairWord x y)` via
`Fin r` Skolemization. -/
theorem hnos96_pi2_subset_sigma2_of_all_np_npsv_selective
    (hAll : ∀ L : Lang, InNP L → InNPSVSelective L) :
    ∀ A : Lang, InPiP 2 A → InSigmaP 2 A := by
  classical
  intro A hPi2
  obtain ⟨B, p_y, hB_sig1, hA_eq⟩ := hPi2
  have hB_np : InNP B := (inSigmaP_one_iff_inNP B).mp hB_sig1
  have hBpad_np : InNP (padLang B) := inNP_padLang hB_np
  have ⟨V_pad, tV_pad, p_L, htV_pad, hV_pad⟩ := hBpad_np
  obtain ⟨g, hSelG, hSymG⟩ := npsv_selector_symmetrize (hAll (padLang B) hBpad_np)
  have ⟨⟨⟨G, tG, p_G, htG, hG_spec⟩, _⟩, _, _⟩ := hSelG
  obtain ⟨pEx, hpEx⟩ := polyBound_hnos_uEx p_y p_L
  obtain ⟨pAll, hpAll⟩ := polyBound_hnos_uAll p_y p_L p_G
  let V : WordProg := hnosSigma2Verifier V_pad G p_y p_L p_G
  obtain ⟨tV, htV⟩ := V.exists_clock
  rw [inSigmaP2_iff_explicit]
  refine ⟨V, tV, pEx, pAll, htV, fun x => ?_⟩
  let bY : Nat := p_y.eval x.length
  let mRaw : Nat := 2 * x.length + 1 + bY
  let M : Nat := mRaw + 1
  let bL : Nat := p_L.eval M
  let bG : Nat := p_G.eval (3 * M + 1)
  have hDomCert : ∀ (D : List Word) (z : Word) (wEnc : Word),
      (∀ d ∈ D, d.length = M ∧ padLang B d = true) →
      (z ∈ D ∨ ∃ d ∈ D, g (pairWord z d) z) →
      z.length = M →
      (∀ i < D.length, (nthWord wEnc i).length ≤ bG) →
      (∃ i : Fin D.length, z = D[i.val]) ∨
      (∃ i : Fin D.length,
        G.eval (pairWord (pairWord z D[i.val]) (nthWord wEnc i.val)) ≠ true :: D[i.val]) := by
    intro D z wEnc hDmem hDomZ hzLen hwLen
    by_cases hzD : z ∈ D
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hzD
      exact Or.inl ⟨⟨i, hi⟩, rfl⟩
    · rcases hDomZ with hmem | ⟨d, hdD, hbeat⟩
      · exact absurd hmem hzD
      · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hdD
        refine Or.inr ⟨⟨i, hi⟩, ?_⟩
        have hdSpec := hDmem D[i] (List.getElem_mem hi)
        have hne : z ≠ D[i] := fun heq => hzD (heq ▸ List.getElem_mem hi)
        have hdual := (npsv_selector_mem_iff_not_other hSelG ⟨htG, hG_spec⟩ hdSpec.2 hne).2.2
        have hpairLen : (pairWord z D[i]).length = 3 * M + 1 := by
          rw [pairWord_length, hzLen, hdSpec.1]
          omega
        exact hdual.mp hbeat (nthWord wEnc i) (by rw [hpairLen]; exact hwLen i hi)
  constructor
  · intro hAx
    have hallY : ∀ y : Word, y.length ≤ bY → B (pairWord x y) = true := (hA_eq x).mp hAx
    obtain ⟨D, hDlen, hDmem, hDdom⟩ := sliceDominatingSet_of_symSelector hSelG hSymG M
    have hexSW : ∀ i : Fin D.length,
        ∃ w : Word, w.length ≤ bL ∧ V_pad.accepts (pairWord D[i.val] w) = true := by
      intro i
      have hdSpec := hDmem D[i.val] (List.getElem_mem i.isLt)
      have ⟨w, hw, hacc⟩ := (hV_pad D[i.val]).mp hdSpec.2
      exact ⟨w, by simpa [bL, hdSpec.1] using hw, hacc⟩
    choose swFn hswFn using hexSW
    let sw : List Word := List.ofFn swFn
    have hswLen : sw.length = D.length := List.length_ofFn
    have hswMem : ∀ w ∈ sw, w.length ≤ bL := by
      intro w hw
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
      exact (hswFn i).1
    let uEx : Word := pairWord (unary D.length) (pairWord (encodeList D) (encodeList sw))
    refine ⟨uEx, hpEx x D sw hDlen hswLen (fun d hd => (hDmem d hd).1) hswMem, fun uAll _ => ?_⟩
    rw [accepts_hnosSigma2Verifier]
    simp only [uEx, fstWord_pairWord, sndWord_pairWord, unary_length]
    refine ⟨⟨hDlen, fun i hi => ?_⟩, ?_, ?_⟩
    · rw [nthWord_encodeList D i hi, nthWord_encodeList sw i (by omega)]
      have hswi : sw[i]'(by omega) = swFn ⟨i, hi⟩ := by simp [sw]
      rw [hswi]
      exact ⟨(hDmem D[i] (List.getElem_mem hi)).1, (hswFn ⟨i, hi⟩).1, (hswFn ⟨i, hi⟩).2⟩
    · rintro ⟨hzLen, hwzLen, hVz, hwEncLen⟩
      have hzL : padLang B (nthWord uAll 1) = true :=
        (hV_pad (nthWord uAll 1)).mpr ⟨nthWord uAll 2, by simpa [hzLen] using hwzLen, hVz⟩
      have hres := hDomCert D (nthWord uAll 1) (nthWord uAll 3) hDmem
        (hDdom (nthWord uAll 1) hzLen hzL) hzLen hwEncLen
      rcases hres with ⟨i, heq⟩ | ⟨i, hne⟩
      · exact Or.inl ⟨i.val, i.isLt, by rwa [nthWord_encodeList D i.val i.isLt]⟩
      · exact Or.inr ⟨i.val, i.isLt, by rwa [nthWord_encodeList D i.val i.isLt]⟩
    · rintro ⟨hyLen, hwEncLen⟩
      have hpairLe : (pairWord x (nthWord uAll 0)).length ≤ mRaw := by
        rw [pairWord_length]
        omega
      have hzyLen : (padWord mRaw (pairWord x (nthWord uAll 0))).length = M :=
        padWord_length hpairLe
      have hzyL : padLang B (padWord mRaw (pairWord x (nthWord uAll 0))) = true := by
        rw [padLang_padWord]
        exact hallY (nthWord uAll 0) hyLen
      have hres := hDomCert D (padWord mRaw (pairWord x (nthWord uAll 0))) (nthWord uAll 3) hDmem
        (hDdom _ hzyLen hzyL) hzyLen hwEncLen
      rcases hres with ⟨i, heq⟩ | ⟨i, hne⟩
      · exact Or.inl ⟨i.val, i.isLt, by rwa [nthWord_encodeList D i.val i.isLt]⟩
      · exact Or.inr ⟨i.val, i.isLt, by rwa [nthWord_encodeList D i.val i.isLt]⟩
  · rintro ⟨uEx, _, hall⟩
    let r := (fstWord uEx).length
    let dEnc := fstWord (sndWord uEx)
    let swEnc := sndWord (sndWord uEx)
    have hu0 : (encodeList [[], [], [], encodeList []]).length ≤ pAll.eval x.length :=
      hpAll x [] [] [] [] (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
        (fun _ h => absurd h (List.not_mem_nil))
    have h0 := (accepts_hnosSigma2Verifier V_pad G p_y p_L p_G x uEx _).mp (hall _ hu0)
    have hrLe : r ≤ M + 1 := h0.1.1
    have hDvalid : ∀ i < r, (nthWord dEnc i).length = M ∧ padLang B (nthWord dEnc i) = true := by
      intro i hi
      obtain ⟨hdLen, hswLen, hVacc⟩ := h0.1.2 i hi
      have hswLen' : (nthWord swEnc i).length ≤ p_L.eval (nthWord dEnc i).length := by
        rw [hdLen]
        exact hswLen
      exact ⟨hdLen, (hV_pad (nthWord dEnc i)).mpr ⟨nthWord swEnc i, hswLen', hVacc⟩⟩
    rw [hA_eq x]
    intro y hyLen
    let zy := padWord mRaw (pairWord x y)
    have hpairLe : (pairWord x y).length ≤ mRaw := by
      rw [pairWord_length]
      omega
    have hzyLen : zy.length = M := padWord_length hpairLe
    by_contra hBfalse
    have hzyFalse : padLang B zy = false := by
      rw [padLang_padWord]
      cases hval : B (pairWord x y) <;> simp_all
    have hexW : ∀ i : Fin r,
        ∃ w : Word, w.length ≤ bG ∧
          G.eval (pairWord (pairWord zy (nthWord dEnc i.val)) w) = true :: nthWord dEnc i.val := by
      intro i
      obtain ⟨hdLen, hdL⟩ := hDvalid i.val i.isLt
      have hgd : g (pairWord zy (nthWord dEnc i.val)) (nthWord dEnc i.val) :=
        (npsv_selector_out_of_not_mem hSelG hzyFalse hdL).1
      obtain ⟨w, hw, hdec⟩ := (hG_spec _ _).mp hgd
      have hpairLen : (pairWord zy (nthWord dEnc i.val)).length = 3 * M + 1 := by
        rw [pairWord_length, hzyLen, hdLen]
        omega
      exact ⟨w, by simpa [bG, hpairLen] using hw, (decodeOption_eq_some_iff _ _).mp hdec⟩
    choose wFn hwFn using hexW
    let W : List Word := List.ofFn wFn
    have hWlen : W.length ≤ M + 1 := by simpa [W, List.length_ofFn] using hrLe
    have hWmem : ∀ w ∈ W, w.length ≤ bG := by
      intro w hw
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
      exact (hwFn i).1
    let uAll : Word := encodeList [y, [], [], encodeList W]
    have huAllLen : uAll.length ≤ pAll.eval x.length :=
      hpAll x y [] [] W hyLen (Nat.zero_le _) (Nat.zero_le _) hWlen hWmem
    have hstep := (accepts_hnosSigma2Verifier V_pad G p_y p_L p_G x uEx uAll).mp
      (hall uAll huAllLen)
    have h0y : nthWord uAll 0 = y :=
      nthWord_encodeList [y, [], [], encodeList W] 0 (by simp)
    have h3W : nthWord uAll 3 = encodeList W :=
      nthWord_encodeList [y, [], [], encodeList W] 3 (by simp)
    have hAnt2 :
        (nthWord uAll 0).length ≤ bY ∧
        ∀ i < r, (nthWord (nthWord uAll 3) i).length ≤ bG := by
      refine ⟨by rw [h0y]; exact hyLen, fun i hi => ?_⟩
      rw [h3W, nthWord_encodeList W i (by simpa [W] using hi)]
      have hwi : W[i]'(by simpa [W] using hi) = wFn ⟨i, hi⟩ := by simp [W]
      rw [hwi]
      exact (hwFn ⟨i, hi⟩).1
    rcases hstep.2.2 hAnt2 with ⟨i, hi, heq⟩ | ⟨i, hi, hne⟩
    · rw [h0y] at heq
      have hdL := (hDvalid i hi).2
      rw [← heq, hzyFalse] at hdL
      cases hdL
    · rw [h0y, h3W, nthWord_encodeList W i (by simpa [W] using hi)] at hne
      have hwi : W[i]'(by simpa [W] using hi) = wFn ⟨i, hi⟩ := by simp [W]
      rw [hwi] at hne
      exact hne (hwFn ⟨i, hi⟩).2

/-- **HNOS (1996), Flagship Theorem 2B (`NPMV ⊆_c NPSV → Π_2^P ⊆ Σ_2^P`).** -/
theorem hnos96_pi2_subset_sigma2_of_npmv_refines_npsv
    (hRef : ∀ f : MVFun, InNPMV f → ∃ g : MVFun, InNPSV g ∧ Refines g f) :
    ∀ A : Lang, InPiP 2 A → InSigmaP 2 A :=
  hnos96_pi2_subset_sigma2_of_all_np_npsv_selective
    (hnos96_npmv_refines_npsv_implies_all_np_npsv_selective hRef)

/-- **HNOS (1996), Flagship Theorem 2C (`NPMV ⊆_c NPSV → Σ_2^P = Π_2^P`).** -/
theorem hnos96_sigma2_eq_pi2_of_npmv_refines_npsv
    (hRef : ∀ f : MVFun, InNPMV f → ∃ g : MVFun, InNPSV g ∧ Refines g f) :
    ∀ A : Lang, InSigmaP 2 A ↔ InPiP 2 A := by
  have hPiToSig := hnos96_pi2_subset_sigma2_of_npmv_refines_npsv hRef
  intro A
  constructor
  · intro hSig
    rw [← inSigmaP_compLang_iff_inPiP]
    exact hPiToSig (compLang A) ((inPiP_compLang_iff_inSigmaP 2 A).mpr hSig)
  · exact hPiToSig A

/-- Abstract self-checking rejection predicate for `z ∉ L` at length `M`: asserts that there
exists a finite list `D` of at most `M + 1` members of `L^{=M}` satisfying BOTH:
1. *Self-checking domination (`Fin r` Skolemization):* every `u ∈ L^{=M}` either lies in `D` or
   defeats some `d_i ∈ D` under `G`, and
2. *Rejection:* `z` lies outside `D` and never defeats any `d_i ∈ D` under `G`. -/
def SelfCheckingRejectionPred (L : Lang) (G : WordProg) (pG : PolyBound) (M : Nat) (z : Word) :
    Prop :=
  ∃ D : List Word, D.length ≤ M + 1 ∧
    (∀ d ∈ D, d.length = M ∧ L d = true) ∧
    (∀ u : Word, u.length = M → L u = true →
      ∀ W : Fin D.length → Word,
        (∀ i : Fin D.length, (W i).length ≤ pG.eval (3 * M + 1)) →
        u ∈ D ∨ ∃ i : Fin D.length, G.eval (pairWord (pairWord u D[i.val]) (W i)) ≠ true :: D[i.val]) ∧
    (z ∉ D ∧ ∀ i : Fin D.length, ∀ wg : Word, wg.length ≤ pG.eval (3 * M + 1) →
      G.eval (pairWord (pairWord z D[i.val]) wg) ≠ true :: z)

/-- **Soundness and completeness of `SelfCheckingRejectionPred`.** For a symmetric `NPSV`-selector
`g` (implemented by `G, pG`) of `L` and any word `z` of length `M`,
`SelfCheckingRejectionPred L G pG M z ↔ L z = false`. -/
theorem selfCheckingRejectionPred_iff {L : Lang} {g : MVFun} {G : WordProg} {tG pG : PolyBound}
    (hSel : IsNPSVSelector L g) (hSym : IsSymmetricMVFun g)
    (hG : Clocked G tG ∧ ∀ p out : Word, g p out ↔
      ∃ w : Word, w.length ≤ pG.eval p.length ∧ decodeOption (G.eval (pairWord p w)) = some out)
    {M : Nat} {z : Word} (hzLen : z.length = M) :
    SelfCheckingRejectionPred L G pG M z ↔ L z = false := by
  constructor
  · rintro ⟨D, _, hDmem, hDom, hzNotD, hRej⟩
    cases hLz : L z with
    | false => rfl
    | true =>
      have hexW : ∀ i : Fin D.length,
          ∃ w : Word, w.length ≤ pG.eval (3 * M + 1) ∧
            G.eval (pairWord (pairWord z D[i.val]) w) = true :: D[i.val] := by
        intro i
        have hdSpec := hDmem D[i.val] (List.getElem_mem i.isLt)
        have hne : z ≠ D[i.val] := fun h => hzNotD (h ▸ List.getElem_mem i.isLt)
        have hpairLen : (pairWord z D[i.val]).length = 3 * M + 1 := by
          rw [pairWord_length, hzLen, hdSpec.1]
          omega
        have hdual := (npsv_selector_mem_iff_not_other hSel hG hdSpec.2 hne).2.1
        have hgd : g (pairWord z D[i.val]) D[i.val] :=
          hdual.mpr (fun w hw => hRej i w (by rwa [← hpairLen]))
        obtain ⟨w, hw, hdec⟩ := (hG.2 _ _).mp hgd
        exact ⟨w, by simpa [hpairLen] using hw, (decodeOption_eq_some_iff _ _).mp hdec⟩
      choose W hW using hexW
      rcases hDom z hzLen hLz W (fun i => (hW i).1) with hzD | ⟨i, hne⟩
      · exact absurd hzD hzNotD
      · exact absurd (hW i).2 hne
  · intro hLzF
    obtain ⟨D, hDlen, hDmem, hDdom⟩ := sliceDominatingSet_of_symSelector hSel hSym M
    refine ⟨D, hDlen, hDmem, ?_, ?_, ?_⟩
    · intro u huLen huL W hW
      by_cases huD : u ∈ D
      · exact Or.inl huD
      · rcases hDdom u huLen huL with hmem | ⟨d, hdD, hbeat⟩
        · exact absurd hmem huD
        · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hdD
          have hdSpec := hDmem D[i] (List.getElem_mem hi)
          have hne : u ≠ D[i] := fun h => huD (h ▸ List.getElem_mem hi)
          have hpairLen : (pairWord u D[i]).length = 3 * M + 1 := by
            rw [pairWord_length, huLen, hdSpec.1]
            omega
          have hdual := (npsv_selector_mem_iff_not_other hSel hG hdSpec.2 hne).2.2
          exact Or.inr ⟨⟨i, hi⟩, hdual.mp hbeat (W ⟨i, hi⟩) (by rw [hpairLen]; exact hW ⟨i, hi⟩)⟩
    · intro hzD
      have hT := (hDmem z hzD).2
      rw [hLzF] at hT
      cases hT
    · intro i wg hwg
      have hdSpec := hDmem D[i.val] (List.getElem_mem i.isLt)
      have hpairLen : (pairWord z D[i.val]).length = 3 * M + 1 := by
        rw [pairWord_length, hzLen, hdSpec.1]
        omega
      have hnotz : ¬ g (pairWord z D[i.val]) z :=
        (npsv_selector_out_of_not_mem hSel hLzF hdSpec.2).2
      intro heq
      exact hnotz ((hG.2 _ _).mpr ⟨wg, by rw [hpairLen]; exact hwg,
        (decodeOption_eq_some_iff _ _).mpr heq⟩)

/-! ## Section 4: Upward Polynomial Hierarchy Collapse (`Π_2^P ⊆ Σ_2^P → PH = Σ_2^P = Π_2^P`) -/

/-- Closure of `Σ_k^P` and `Π_k^P` under `WordProg` preimages and conjunction with `P` languages,
proved simultaneously by induction on `k`. -/
theorem ph_closure_preimage_and_inP :
    ∀ k : Nat,
      (∀ (f : WordProg) (L : Lang), InSigmaP k L → InSigmaP k (fun x => L (f.eval x))) ∧
      (∀ (f : WordProg) (L : Lang), InPiP k L → InPiP k (fun x => L (f.eval x))) ∧
      (∀ (P L : Lang), InP P → InSigmaP k L → InSigmaP k (fun x => P x && L x)) ∧
      (∀ (P L : Lang), InP P → InPiP k L → InPiP k (fun x => P x && L x))
  | 0 =>
    ⟨fun f _ hL => inP_preimage f hL,
     fun f _ hL => inP_preimage f hL,
     fun _ _ hP hL => inP_and hP hL,
     fun _ _ hP hL => inP_and hP hL⟩
  | k + 1 => by
    obtain ⟨ihS_pre, ihP_pre, ihS_and, ihP_and⟩ := ph_closure_preimage_and_inP k
    have hP_or : ∀ (P L : Lang), InP P → InPiP k L → InPiP k (fun x => P x || L x) := by
      intro P L hP hL
      have h1 : InSigmaP k (fun x => compLang P x && compLang L x) :=
        ihS_and (compLang P) (compLang L) (inP_compLang hP)
          ((inSigmaP_compLang_iff_inPiP k L).mpr hL)
      have h2 : InPiP k (compLang (fun x => compLang P x && compLang L x)) :=
        (inPiP_compLang_iff_inSigmaP k _).mpr h1
      have heq : compLang (fun x => compLang P x && compLang L x) = fun x => P x || L x := by
        funext x
        simp [compLang]
      rwa [heq] at h2
    have hS_or : ∀ (P L : Lang), InP P → InSigmaP k L → InSigmaP k (fun x => P x || L x) := by
      intro P L hP hL
      have h1 : InPiP k (fun x => compLang P x && compLang L x) :=
        ihP_and (compLang P) (compLang L) (inP_compLang hP)
          ((inPiP_compLang_iff_inSigmaP k L).mpr hL)
      have h2 : InSigmaP k (compLang (fun x => compLang P x && compLang L x)) :=
        (inSigmaP_compLang_iff_inPiP k _).mpr h1
      have heq : compLang (fun x => compLang P x && compLang L x) = fun x => P x || L x := by
        funext x
        simp [compLang]
      rwa [heq] at h2
    have hS_pre : ∀ (f : WordProg) (L : Lang),
        InSigmaP (k + 1) L → InSigmaP (k + 1) (fun x => L (f.eval x)) := by
      rintro f L ⟨B, p, hB, hL⟩
      obtain ⟨Tf, hTf⟩ := f.exists_clock
      let fPair : WordProg := .pair (.comp f .fst) .snd
      have hB' : InPiP k (fun z => B (fPair.eval z)) := ihP_pre fPair B hB
      let lenProg : WordProg := lenLeProg .snd (polyLenProg p (.comp f .fst))
      obtain ⟨Tl, hTl⟩ := lenProg.exists_clock
      have hLenP : InP (fun z => lenProg.accepts z) := ⟨lenProg, Tl, hTl, fun _ => rfl⟩
      refine ⟨fun z => lenProg.accepts z && B (fPair.eval z), p.comp Tf,
        ihP_and _ _ hLenP hB', fun x => ?_⟩
      rw [hL (f.eval x)]
      have hfxLen : (f.eval x).length ≤ Tf.eval x.length := (f.eval_length_le_cost x).trans (hTf x)
      constructor
      · rintro ⟨y, hy, hBy⟩
        refine ⟨y, hy.trans (PolyBound.comp_le hfxLen), ?_⟩
        simp [lenProg, fPair, WordProg.eval, hy, hBy]
      · rintro ⟨y, _, hcomb⟩
        simp only [lenProg, fPair, accepts_lenLeProg, eval_polyLenProg, unary_length, WordProg.eval,
          fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true, decide_eq_true_eq] at hcomb
        exact ⟨y, hcomb.1, hcomb.2⟩
    have hP_pre : ∀ (f : WordProg) (L : Lang),
        InPiP (k + 1) L → InPiP (k + 1) (fun x => L (f.eval x)) := by
      intro f L hL
      have h1 : InSigmaP (k + 1) (fun x => compLang L (f.eval x)) :=
        hS_pre f (compLang L) ((inSigmaP_compLang_iff_inPiP (k + 1) L).mpr hL)
      exact (inSigmaP_compLang_iff_inPiP (k + 1) (fun x => L (f.eval x))).mp h1
    have hS_and : ∀ (P L : Lang), InP P → InSigmaP (k + 1) L →
        InSigmaP (k + 1) (fun x => P x && L x) := by
      rintro P L hP ⟨B, p, hB, hL⟩
      have hPfst : InP (fun z => P (fstWord z)) := inP_preimage .fst hP
      refine ⟨fun z => P (fstWord z) && B z, p, ihP_and _ _ hPfst hB, fun x => ?_⟩
      simp only [Bool.and_eq_true, fstWord_pairWord, hL x]
      constructor
      · rintro ⟨hPx, y, hy, hBy⟩
        exact ⟨y, hy, hPx, hBy⟩
      · rintro ⟨y, hy, hPx, hBy⟩
        exact ⟨hPx, y, hy, hBy⟩
    have hP_and : ∀ (P L : Lang), InP P → InPiP (k + 1) L →
        InPiP (k + 1) (fun x => P x && L x) := by
      rintro P L hP ⟨B, p, hB, hL⟩
      have hPfst : InP (fun z => P (fstWord z)) := inP_preimage .fst hP
      refine ⟨fun z => P (fstWord z) && B z, p, ihS_and _ _ hPfst hB, fun x => ?_⟩
      simp only [Bool.and_eq_true, fstWord_pairWord, hL x]
      constructor
      · rintro ⟨hPx, hall⟩ y hy
        exact ⟨hPx, hall y hy⟩
      · intro hall
        exact ⟨(hall [] (Nat.zero_le _)).1, fun y hy => (hall y hy).2⟩
    exact ⟨hS_pre, hP_pre, hS_and, hP_and⟩

/-- `Σ_k^P` is closed under `WordProg` preimages. -/
theorem inSigmaP_preimage (k : Nat) (f : WordProg) {L : Lang} (hL : InSigmaP k L) :
    InSigmaP k (fun x => L (f.eval x)) :=
  (ph_closure_preimage_and_inP k).1 f L hL

/-- `Π_k^P` is closed under `WordProg` preimages. -/
theorem inPiP_preimage (k : Nat) (f : WordProg) {L : Lang} (hL : InPiP k L) :
    InPiP k (fun x => L (f.eval x)) :=
  (ph_closure_preimage_and_inP k).2.1 f L hL

/-- `Π_k^P` is closed under conjunction with `P` languages. -/
theorem inPiP_and_inP (k : Nat) {P L : Lang} (hP : InP P) (hL : InPiP k L) :
    InPiP k (fun x => P x && L x) :=
  (ph_closure_preimage_and_inP k).2.2.2 P L hP hL

/-- Dummy-quantifier lift: `Σ_k^P ⊆ Π_{k + 1}^P`. -/
theorem inSigmaP_subset_inPiP_succ (k : Nat) {L : Lang} (hL : InSigmaP k L) :
    InPiP (k + 1) L := by
  refine ⟨fun z => L (fstWord z), PolyBound.const 0, inSigmaP_preimage k .fst hL, fun x => ?_⟩
  constructor
  · intro hLx _ _
    simpa using hLx
  · intro hall
    simpa using hall [] (Nat.zero_le _)

/-- Dummy-quantifier lift: `Π_k^P ⊆ Σ_{k + 1}^P`. -/
theorem inPiP_subset_inSigmaP_succ (k : Nat) {L : Lang} (hL : InPiP k L) :
    InSigmaP (k + 1) L := by
  refine ⟨fun z => L (fstWord z), PolyBound.const 0, inPiP_preimage k .fst hL, fun x => ?_⟩
  constructor
  · intro hLx
    exact ⟨[], Nat.zero_le _, by simpa using hLx⟩
  · rintro ⟨_, _, hacc⟩
    simpa using hacc

/-- **Adjacent existential quantifier merging.** For every `k`, `Σ_{k + 1}^P` is closed under
polynomially bounded existential quantification. -/
theorem inSigmaP_exists_merge (k : Nat) {L B : Lang} {p : PolyBound}
    (hB : InSigmaP (k + 1) B)
    (hL : ∀ x : Word, L x = true ↔ ∃ y : Word, y.length ≤ p.eval x.length ∧ B (pairWord x y) = true) :
    InSigmaP (k + 1) L := by
  obtain ⟨C, q, hC, hB_eq⟩ := hB
  let xP := WordProg.fst
  let yP := WordProg.comp .fst .snd
  let uP := WordProg.comp .snd .snd
  let xyP := WordProg.pair xP yP
  let mapP : WordProg := .pair xyP uP
  let lenCheckP : WordProg :=
    (lenLeProg yP (polyLenProg p xP)).andB (lenLeProg uP (polyLenProg q xyP))
  obtain ⟨Tl, hTl⟩ := lenCheckP.exists_clock
  have hLenP : InP (fun z => lenCheckP.accepts z) := ⟨lenCheckP, Tl, hTl, fun _ => rfl⟩
  have hC' : InPiP k (fun z => lenCheckP.accepts z && C (mapP.eval z)) :=
    inPiP_and_inP k hLenP (inPiP_preimage k mapP hC)
  let pairLenB : PolyBound :=
    (((PolyBound.const 2).mul PolyBound.lin).add (PolyBound.const 1)).add p
  let r : PolyBound := (((PolyBound.const 2).mul p).add (PolyBound.const 1)).add (q.comp pairLenB)
  refine ⟨fun z => lenCheckP.accepts z && C (mapP.eval z), r, hC', fun x => ?_⟩
  rw [hL x]
  constructor
  · rintro ⟨y, hy, hBy⟩
    obtain ⟨u, hu, hCu⟩ := (hB_eq (pairWord x y)).mp hBy
    refine ⟨pairWord y u, ?_, ?_⟩
    · have hxyLen : (pairWord x y).length ≤ pairLenB.eval x.length := by
        rw [pairWord_length]
        exact PolyBound.add_le
          (PolyBound.add_le (PolyBound.mul_le (PolyBound.const_le 2 x.length) (PolyBound.id_le x.length))
            (PolyBound.const_le 1 x.length))
          hy
      have hu' : u.length ≤ (q.comp pairLenB).eval x.length := hu.trans (PolyBound.comp_le hxyLen)
      rw [pairWord_length]
      exact PolyBound.add_le
        (PolyBound.add_le (PolyBound.mul_le (PolyBound.const_le 2 x.length) hy)
          (PolyBound.const_le 1 x.length))
        hu'
    · simp only [lenCheckP, mapP, xP, yP, uP, xyP, WordProg.accepts_andB, accepts_lenLeProg,
        eval_polyLenProg, unary_length, WordProg.eval, fstWord_pairWord, sndWord_pairWord,
        Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨hy, hu⟩, hCu⟩
  · rintro ⟨w, _, hcomb⟩
    simp only [lenCheckP, mapP, xP, yP, uP, xyP, WordProg.accepts_andB, accepts_lenLeProg,
      eval_polyLenProg, unary_length, WordProg.eval, fstWord_pairWord, sndWord_pairWord,
      Bool.and_eq_true, decide_eq_true_eq] at hcomb
    exact ⟨fstWord w, hcomb.1.1, (hB_eq (pairWord x (fstWord w))).mpr ⟨sndWord w, hcomb.1.2, hcomb.2⟩⟩

/-- **Upward Polynomial Hierarchy collapse to `Σ_2^P`.** If `Π_2^P ⊆ Σ_2^P`, then every level
`Σ_k^P` and `Π_k^P` of the Polynomial Hierarchy collapses into `Σ_2^P` (and `Σ_2^P = Π_2^P`). -/
theorem ph_collapse_to_sigma2_of_pi2_subset_sigma2
    (hCol : ∀ A : Lang, InPiP 2 A → InSigmaP 2 A) :
    ∀ k : Nat, (∀ A : Lang, InSigmaP k A → InSigmaP 2 A) ∧ (∀ A : Lang, InPiP k A → InSigmaP 2 A) := by
  have hSig2Pi2 : ∀ A : Lang, InSigmaP 2 A → InPiP 2 A := by
    intro A hSig
    rw [← inSigmaP_compLang_iff_inPiP]
    exact hCol (compLang A) ((inPiP_compLang_iff_inSigmaP 2 A).mpr hSig)
  intro k
  induction k with
  | zero =>
    have h0 : ∀ A : Lang, InP A → InSigmaP 2 A := fun A hP =>
      inPiP_subset_inSigmaP_succ 1 (inSigmaP_subset_inPiP_succ 0 hP)
    exact ⟨h0, h0⟩
  | succ k ih =>
    obtain ⟨ihS, ihP⟩ := ih
    have hS : ∀ A : Lang, InSigmaP (k + 1) A → InSigmaP 2 A := by
      rintro A ⟨B, p, hB, hA⟩
      exact inSigmaP_exists_merge 1 (ihP B hB) hA
    have hP : ∀ A : Lang, InPiP (k + 1) A → InSigmaP 2 A := by
      intro A hPi
      have hc : InSigmaP 2 (compLang A) :=
        hS (compLang A) ((inSigmaP_compLang_iff_inPiP (k + 1) A).mpr hPi)
      have hPi2 : InPiP 2 A := (inSigmaP_compLang_iff_inPiP 2 A).mp hc
      exact hCol A hPi2
    exact ⟨hS, hP⟩

/-- **HNOS (1996), Full PH Collapse from `NP ⊆ NPSV-sel`.** If every `NP` language is
`NPSV`-selective, then `PH = Σ_2^P = Π_2^P` and `co-NP ⊆ NP/poly`. -/
theorem hnos96_ph_eq_sigma2_of_all_np_npsv_selective
    (hAll : ∀ L : Lang, InNP L → InNPSVSelective L) :
    (∀ k : Nat, ∀ A : Lang, InSigmaP k A → InSigmaP 2 A) ∧
    (∀ k : Nat, ∀ A : Lang, InPiP k A → InSigmaP 2 A) ∧
    (∀ A : Lang, InPH A ↔ InSigmaP 2 A) ∧
    (∀ A : Lang, InSigmaP 2 A ↔ InPiP 2 A) := by
  have hPi2Sig2 := hnos96_pi2_subset_sigma2_of_all_np_npsv_selective hAll
  have hCol := ph_collapse_to_sigma2_of_pi2_subset_sigma2 hPi2Sig2
  refine ⟨fun k => (hCol k).1, fun k => (hCol k).2, ?_, ?_⟩
  · intro A
    exact ⟨fun ⟨k, hk⟩ => (hCol k).1 A hk, fun h => ⟨2, h⟩⟩
  · intro A
    constructor
    · intro hSig
      rw [← inSigmaP_compLang_iff_inPiP]
      exact hPi2Sig2 (compLang A) ((inPiP_compLang_iff_inSigmaP 2 A).mpr hSig)
    · exact hPi2Sig2 A

/-- **HNOS (1996), Full PH Collapse from `NPMV ⊆_c NPSV`.** If every `NPMV` function has an
`NPSV` refinement, then `PH = Σ_2^P = Π_2^P`. -/
theorem hnos96_ph_eq_sigma2_of_npmv_refines_npsv
    (hRef : ∀ f : MVFun, InNPMV f → ∃ g : MVFun, InNPSV g ∧ Refines g f) :
    (∀ k : Nat, ∀ A : Lang, InSigmaP k A → InSigmaP 2 A) ∧
    (∀ k : Nat, ∀ A : Lang, InPiP k A → InSigmaP 2 A) ∧
    (∀ A : Lang, InPH A ↔ InSigmaP 2 A) ∧
    (∀ A : Lang, InSigmaP 2 A ↔ InPiP 2 A) :=
  hnos96_ph_eq_sigma2_of_all_np_npsv_selective
    (hnos96_npmv_refines_npsv_implies_all_np_npsv_selective hRef)

end PNP.HNOS96
