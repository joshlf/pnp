/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.AR88PPrintableAndKolmogorovCore
import PNP.AR88TallyIsomorphismAndUECore

/-!
# One-Way Function Inversion and Sharpness Theorems (Allender–Rubinstein 1988)

Building on `PNP.AR88PPrintableAndKolmogorovCore` and `PNP.AR88TallyIsomorphismAndUECore`, this
module proves the one-way-function inversion characterization of `1`-sparse `P`-printability and
four unconditional sharpness results for Eric W. Allender and Roy S. Rubinstein,
"`P`-Printable Sets", *SIAM Journal on Computing* 17(6):1193–1202 (1988),
`doi:10.1137/0217075`:

1. **Exact One-Way Inversion Equivalence (`ar88_oneSparseP_pPrintable_iff_all_tallyInj_invertible`)**
   and **Flagship Theorem 4 (`ar88_owf_refutes_oneSparseP_pPrintable`)**: every `1`-sparse set in
   `P` is `P`-printable if and only if every honest, injective, polynomial-time computable function
   is polynomial-time invertible on its tally (`1^*`) range. Consequently, the existence of an
   honest `1-1` polynomial-time function that cannot be inverted on `1^*` yields a `1`-sparse set
   in `P` that is not `P`-printable, refuting both `E = UE` and `P = UP`.
2. **`P`-Printable `⊊` `P ∩ P`-Rankable (`ar88_univ_pRankable_inP_not_pPrintable`)**: the universal
   language `{0,1}^*` is in `P` and is `P`-rankable, yet is neither sparse nor `P`-printable.
3. **Necessity of `InP` in Theorem 1 (`exists_oneSparse_outside_P`)**: every tally language has
   constant-length `K^p[O(1), poly]` descriptions, yet a concrete diagonal `1`-sparse tally set
   lies outside `P` and is therefore not `P`-printable.
4. **Necessity of `K^p[O(log n), poly]` in Theorem 1 (`ar88_superLog_density_refutes_logKolm`)**:
   any language containing `2^{f(n)}` length-`n` strings with `f(n) = ω(log n)` fails
   `HasLogPolyKolmogorov`; in particular, a concrete language in `P` with `2^{⌊√n⌋}` strings of
   length `n` lies in `P` yet fails `HasLogPolyKolmogorov` and `IsPPrintable`.
5. **Executable `decide` Witnesses**: concrete `n = 3` witnesses for index encoding/decoding,
   `1`-sparse bit extraction, and `1-1` tally-index round-trips verified purely by `decide`.
-/

namespace PNP.AR88OneWayInversionAndSharpnessTheorem

open PNP.AR88PPrintableAndKolmogorovCore
open PNP.AR88TallyIsomorphismAndUECore

/-! ## Section 1: Honest `1-1` One-Way Functions vs. `1`-Sparse `P`-Printability -/

/-- If `f : Word → ℕ` is polynomially bounded and its binary representation is in `FP`, then
computing the unary word `1^{f(x)}` lies in `FP`. -/
theorem inFP_unary_of_polyBound {f : Word → ℕ} {cb db : ℕ}
    (hf : InFP (fun x => natToBin (f x)))
    (hb : ∀ x, f x ≤ PolyBound cb db x.length) :
    InFP (fun x => unary (f x)) := by
  rcases hf with ⟨pf, cf, df, hpf⟩
  refine ⟨.seq pf (.prim .binToUnary), cf + 3 * cb + 5, max df db, fun x => ?_⟩
  have h1 := hpf x
  have hlen : (natToBin (f x)).length ≤ f x := natToBin_length_le_self (f x)
  have hfx := hb x
  have h2 : ComputesIn (.prim .binToUnary) (natToBin (f x)) (unary (f x)) (2 * f x + 1) := by
    have h := ComputesIn.prim (op := .binToUnary) (x := natToBin (f x)) (b := 2 * f x + 1) (by
      simp only [evalPrim, binToNat_natToBin, unary_length]; omega)
    simpa [evalPrim, binToNat_natToBin] using h
  refine ComputesIn.seq h1 h2 ?_
  have hp1 : PolyBound cf df x.length ≤ (cf + 1) * (x.length + 2) ^ max df db :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  have hp2 : PolyBound cb db x.length ≤ (cb + 1) * (x.length + 2) ^ max df db :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
  have hpos : 1 ≤ (x.length + 2) ^ max df db := Nat.one_le_pow _ _ (by omega)
  have hfx' : f x ≤ (cb + 1) * (x.length + 2) ^ max df db := le_trans hfx hp2
  unfold PolyBound at hp1 ⊢
  nlinarith

/-- A function `f : Word → Word` is polynomially honest if input length is polynomially bounded in
output length. -/
def IsPolyHonest (f : Word → Word) : Prop :=
  ∃ ch dh : ℕ, ∀ x : Word, x.length ≤ PolyBound ch dh (f x).length

/-- A function `f : Word → Word` is an honest `1-1` polynomial-time computable function. -/
def IsPolyHonestInj (f : Word → Word) : Prop :=
  InFP f ∧ Function.Injective f ∧ IsPolyHonest f

/-- `f` is polynomial-time invertible on the tally range `1^*`: there is `g ∈ FP` recovering `x`
from `1^n` whenever `f x = 1^n`. -/
def PolyInvertibleOnTally (f : Word → Word) : Prop :=
  ∃ g : Word → Word, InFP g ∧ ∀ (x : Word) (n : ℕ), f x = unary n → g (unary n) = x

/-- A worst-case honest `1-1` polynomial-time one-way function on the tally range `1^*`: honest,
injective, in `FP`, and not polynomial-time invertible on `1^*`. -/
def IsTallyOneWayInj (f : Word → Word) : Prop :=
  IsPolyHonestInj f ∧ ¬ PolyInvertibleOnTally f

/-- Strictly increasing canonical length `ℓ(n)` assigned to the unique preimage of `1^n` in
`TallyGraph f ch dh`. -/
def tallyGraphLen (ch dh n : ℕ) : ℕ :=
  6 * PolyBound ch dh n + 4 * n + 20

/-- `tallyGraphLen ch dh` is strictly increasing in `n`. -/
theorem tallyGraphLen_strictMono (ch dh : ℕ) {n₁ n₂ : ℕ} (h : n₁ < n₂) :
    tallyGraphLen ch dh n₁ < tallyGraphLen ch dh n₂ := by
  have hpb : PolyBound ch dh n₁ ≤ PolyBound ch dh n₂ :=
    polyBound_mono_n (c := ch) (d := dh) (le_of_lt h)
  simp only [tallyGraphLen]; omega

/-- `tallyGraphLen ch dh` is injective in `n`. -/
theorem tallyGraphLen_inj (ch dh : ℕ) {n₁ n₂ : ℕ}
    (h : tallyGraphLen ch dh n₁ = tallyGraphLen ch dh n₂) : n₁ = n₂ := by
  rcases lt_trichotomy n₁ n₂ with hlt | heq | hgt
  · exact False.elim (ne_of_lt (tallyGraphLen_strictMono ch dh hlt) h)
  · exact heq
  · exact False.elim (ne_of_gt (tallyGraphLen_strictMono ch dh hgt) h)

/-- Every honest preimage pair `⟨x, 1^n⟩` fits inside `tallyGraphLen ch dh n` bits. -/
theorem tallyGraphLen_fits {ch dh n : ℕ} {x : Word} (hx : x.length ≤ PolyBound ch dh n) :
    (encodeUnaryPrefix (pairWord x (unary n))).length ≤ tallyGraphLen ch dh n := by
  simp only [encodeUnaryPrefix_length, pairWord_length, unary_length, tallyGraphLen]
  omega

/-- Canonical `1`-sparse padded graph of tally preimages of `f`:
`{ pairWord (pairWord x (1^n)) (0^{ℓ(n) - |enc(pairWord x (1^n))|}) | f x = 1^n }`. -/
def TallyGraph (f : Word → Word) (ch dh : ℕ) : Lang :=
  fun z =>
    ∃ (x : Word) (n : ℕ), f x = unary n ∧
      z = pairWord (pairWord x (unary n))
        (List.replicate
          (tallyGraphLen ch dh n - (encodeUnaryPrefix (pairWord x (unary n))).length) false)

/-- Every element of `TallyGraph f ch dh` witnessing `f x = 1^n` has exact length
`tallyGraphLen ch dh n`. -/
theorem tallyGraph_elem_length {f : Word → Word} {ch dh n : ℕ} {x z : Word}
    (hhon : ∀ w, w.length ≤ PolyBound ch dh (f w).length)
    (hfx : f x = unary n)
    (hz : z = pairWord (pairWord x (unary n))
      (List.replicate
        (tallyGraphLen ch dh n - (encodeUnaryPrefix (pairWord x (unary n))).length) false)) :
    z.length = tallyGraphLen ch dh n := by
  have hx : x.length ≤ PolyBound ch dh n := by
    have := hhon x; rw [hfx, unary_length] at this; exact this
  have hfit := tallyGraphLen_fits hx
  rw [hz, pairWord, List.length_append, List.length_replicate]
  omega

/-- For any honest injective `f`, `TallyGraph f ch dh` is `1`-sparse. -/
theorem tallyGraph_isOneSparse {f : Word → Word} {ch dh : ℕ}
    (hfInj : Function.Injective f)
    (hhon : ∀ w, w.length ≤ PolyBound ch dh (f w).length) :
    IsOneSparse (TallyGraph f ch dh) := by
  intro m z₁ z₂ hz₁m hz₂m hz₁ hz₂
  rcases hz₁ with ⟨x₁, n₁, hf₁, rfl⟩
  rcases hz₂ with ⟨x₂, n₂, hf₂, rfl⟩
  have hl₁ := tallyGraph_elem_length hhon hf₁ rfl
  have hl₂ := tallyGraph_elem_length hhon hf₂ rfl
  have hn : n₁ = n₂ := tallyGraphLen_inj ch dh (by omega)
  subst hn
  have hx : x₁ = x₂ := hfInj (hf₁.trans hf₂.symm)
  subst hx; rfl

/-- Helper: a word whose bits are all `false` equals `List.replicate u.length false`. -/
theorem eq_replicate_false_of_all_not {u : Word} (h : u.all (!·) = true) :
    u = List.replicate u.length false := by
  induction u with
  | nil => rfl
  | cons a as ih =>
      simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at h
      rcases h with ⟨rfl, has⟩
      rw [List.length_cons, List.replicate_succ]
      exact congrArg (List.cons false) (ih has)

/-- For any honest `f ∈ FP`, `TallyGraph f ch dh` lies in `P`. -/
theorem tallyGraph_inP {f : Word → Word} {ch dh : ℕ}
    (hfFP : InFP f)
    (hhon : ∀ w, w.length ≤ PolyBound ch dh (f w).length) :
    InP (TallyGraph f ch dh) := by
  let xwOf : Word → Word := fun z => evalPrim .fst z
  let padOf : Word → Word := fun z => evalPrim .snd z
  let xOf : Word → Word := fun z => evalPrim .fst (xwOf z)
  let uOf : Word → Word := fun z => evalPrim .snd (xwOf z)
  let decG : Word → Bool := fun z =>
    (z == pairWord (pairWord (xOf z) (uOf z)) (padOf z)) &&
    (padOf z).all (!·) &&
    (uOf z).all id &&
    (natToBin z.length == natToBin (tallyGraphLen ch dh (uOf z).length)) &&
    (f (xOf z) == uOf z)
  have hxwFP : InFP xwOf := inFP_fst
  have hpadFP : InFP padOf := inFP_snd
  have hxFP : InFP xOf := inFP_comp hxwFP inFP_fst
  have huFP : InFP uOf := inFP_comp hxwFP inFP_snd
  have hEqStruct : InFP (fun z => boolWord (z == pairWord (pairWord (xOf z) (uOf z)) (padOf z))) :=
    inFP_of_eq (inFP_comp (inFP_pair inFP_id (inFP_pair (inFP_pair hxFP huFP) hpadFP)) inFP_eqPair)
      (fun z => by simp only [evalPrim_eqPair])
  have hPadF : InFP (fun z => boolWord ((padOf z).all (!·))) :=
    inFP_of_eq (inFP_comp hpadFP inFP_isAllFalse)
      (fun z => by simp only [evalPrim_isAllFalse])
  have hUT : InFP (fun z => boolWord ((uOf z).all id)) :=
    inFP_of_eq (inFP_comp huFP inFP_isAllTrue)
      (fun z => by simp only [evalPrim_isAllTrue])
  have huLenFP : InFP (fun z => natToBin (uOf z).length) :=
    inFP_of_eq (inFP_comp huFP inFP_lenBin) (fun z => by simp only [evalPrim_lenBin])
  have hPBFP : InFP (fun z => natToBin (PolyBound ch dh (uOf z).length)) :=
    inFP_of_eq (inFP_comp huLenFP (inFP_polyBound ch dh))
      (fun z => by simp only [binToNat_natToBin])
  have h6PB : InFP (fun z => natToBin (6 * PolyBound ch dh (uOf z).length)) :=
    inFP_of_eq (inFP_comp (inFP_pair (inFP_const (natToBin 6)) hPBFP) inFP_natMul)
      (fun z => by simp only [evalPrim_natMul, binToNat_natToBin])
  have h4U : InFP (fun z => natToBin (4 * (uOf z).length)) :=
    inFP_of_eq (inFP_comp (inFP_pair (inFP_const (natToBin 4)) huLenFP) inFP_natMul)
      (fun z => by simp only [evalPrim_natMul, binToNat_natToBin])
  have hTglFP : InFP (fun z => natToBin (tallyGraphLen ch dh (uOf z).length)) :=
    inFP_of_eq
      (inFP_comp (inFP_pair (inFP_comp (inFP_pair h6PB h4U) inFP_natAdd)
        (inFP_const (natToBin 20))) inFP_natAdd)
      (fun z => by simp only [evalPrim_natAdd, binToNat_natToBin, tallyGraphLen])
  have hLenEq : InFP (fun z => boolWord
      (natToBin z.length == natToBin (tallyGraphLen ch dh (uOf z).length))) :=
    inFP_of_eq (inFP_comp (inFP_pair inFP_lenBin hTglFP) inFP_eqPair)
      (fun z => by simp only [evalPrim_eqPair, evalPrim_lenBin])
  have hFEq : InFP (fun z => boolWord (f (xOf z) == uOf z)) :=
    inFP_of_eq (inFP_comp (inFP_pair (inFP_comp hxFP hfFP) huFP) inFP_eqPair)
      (fun z => by simp only [evalPrim_eqPair])
  have hdecFP : InFP (fun z => boolWord (decG z)) := by
    refine inFP_of_eq
      (inFP_if hEqStruct (inFP_if hPadF (inFP_if hUT (inFP_if hLenEq hFEq (inFP_const []))
        (inFP_const [])) (inFP_const [])) (inFP_const [])) fun z => ?_
    simp only [decG]
    by_cases h1 : (z == pairWord (pairWord (xOf z) (uOf z)) (padOf z)) = true
    · by_cases h2 : (padOf z).all (!·) = true
      · by_cases h3 : (uOf z).all id = true
        · by_cases h4 : (natToBin z.length == natToBin (tallyGraphLen ch dh (uOf z).length)) = true
          · simp [h1, h2, h3, h4, boolWord]
          · have h4f := Bool.eq_false_iff.mpr h4; simp [h1, h2, h3, h4f, boolWord]
        · have h3f := Bool.eq_false_iff.mpr h3; simp [h1, h2, h3f, boolWord]
      · have h2f := Bool.eq_false_iff.mpr h2; simp [h1, h2f, boolWord]
    · have h1f := Bool.eq_false_iff.mpr h1; simp [h1f, boolWord]
  refine (inP_iff_inFP_bool _).2 ⟨decG, hdecFP, fun z => ?_⟩
  constructor
  · intro h
    simp only [decG, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨hzEq, hpadF⟩, huT⟩, hlenEq⟩, hfEq⟩
    have huUn : uOf z = unary (uOf z).length := eq_unary_of_all_id huT
    have hzl : z.length = tallyGraphLen ch dh (uOf z).length := natToBin_inj hlenEq
    have hpadRep : padOf z = List.replicate (padOf z).length false :=
      eq_replicate_false_of_all_not hpadF
    have hpl : (padOf z).length =
        tallyGraphLen ch dh (uOf z).length -
          (encodeUnaryPrefix (pairWord (xOf z) (unary (uOf z).length))).length := by
      have hl := congrArg List.length hzEq
      rw [← huUn]
      simp only [pairWord, List.length_append] at hl
      rw [hzl] at hl
      exact Nat.eq_sub_of_add_eq' hl.symm
    refine ⟨xOf z, (uOf z).length, by rw [← huUn]; exact hfEq, ?_⟩
    conv_lhs => rw [hzEq, hpadRep, hpl]
    rw [huUn]; simp only [unary_length]
  · rintro ⟨x, n, hfx, rfl⟩
    let pad : Word := List.replicate
      (tallyGraphLen ch dh n - (encodeUnaryPrefix (pairWord x (unary n))).length) false
    have hxw : xwOf (pairWord (pairWord x (unary n)) pad) = pairWord x (unary n) :=
      evalPrim_fst_pair _ _
    have hx : xOf (pairWord (pairWord x (unary n)) pad) = x := by
      simp only [xOf, hxw, evalPrim_fst_pair]
    have hu : uOf (pairWord (pairWord x (unary n)) pad) = unary n := by
      simp only [uOf, hxw, evalPrim_snd_pair]
    have hpad : padOf (pairWord (pairWord x (unary n)) pad) = pad :=
      evalPrim_snd_pair _ _
    have hzl : (pairWord (pairWord x (unary n)) pad).length = tallyGraphLen ch dh n :=
      tallyGraph_elem_length hhon hfx rfl
    have hpadAll : pad.all (!·) = true := by simp [pad]
    change decG (pairWord (pairWord x (unary n)) pad) = true
    simp only [decG, hx, hu, hpad, hzl, unary_length, hfx, hpadAll, unary_all_id,
      beq_self_eq_true, Bool.and_self]

/-- Forward direction of the one-way inversion equivalence: if every `1`-sparse set in `P` is
`P`-printable, then every honest `1-1` `FP` function is polynomial-time invertible on `1^*`. -/
theorem oneSparseP_pPrintable_implies_all_tallyInj_invertible
    (hPrint : ∀ S : Lang, IsOneSparse S → InP S → IsPPrintable S) :
    ∀ f : Word → Word, IsPolyHonestInj f → PolyInvertibleOnTally f := by
  intro f ⟨hfFP, hfInj, ch, dh, hhon⟩
  obtain ⟨pPr, cPr, dPr, hpPr⟩ :=
    hPrint (TallyGraph f ch dh) (tallyGraph_isOneSparse hfInj hhon) (tallyGraph_inP hfFP hhon)
  let prTotal : Word → Word := fun u =>
    if u.all id then
      match evalW (PolyBound cPr dPr u.length) pPr u with
      | some (out, _) => out
      | none => []
    else []
  have hprTotalFP : InFP prTotal := by
    refine ⟨.ifNonEmpty (.prim .isAllTrue) pPr (.const []), cPr + 4, max dPr 1, fun u => ?_⟩
    have hAll : ComputesIn (.prim .isAllTrue) u (boolWord (u.all id)) (u.length + 2) := by
      have h := ComputesIn.prim (op := .isAllTrue) (x := u) (b := u.length + 2) (by
        have := boolWord_length_le (u.all id); simp only [evalPrim_isAllTrue]; omega)
      simpa [evalPrim_isAllTrue] using h
    have hB : PolyBound cPr dPr u.length + u.length + 4 ≤ PolyBound (cPr + 4) (max dPr 1) u.length := by
      have hp1 : PolyBound cPr dPr u.length ≤ (cPr + 1) * (u.length + 2) ^ max dPr 1 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
      have hp2 : u.length + 2 ≤ (u.length + 2) ^ max dPr 1 := by
        simpa using Nat.pow_le_pow_right (n := u.length + 2) (by omega) (le_max_right dPr 1)
      have hpos : 1 ≤ (u.length + 2) ^ max dPr 1 := Nat.one_le_pow _ _ (by omega)
      unfold PolyBound at hp1 ⊢; nlinarith
    by_cases hU : u.all id = true
    · have huEq : u = unary u.length := eq_unary_of_all_id hU
      obtain ⟨L, _, _, hComp⟩ := hpPr u.length
      rw [← huEq] at hComp
      rcases hComp with ⟨cost, hcost⟩
      have hOut : prTotal u = encodeList L := by simp only [prTotal, hU, ↓reduceIte, hcost]
      rw [hOut]
      exact ComputesIn.ifTrue (by simpa [hU, boolWord] using hAll) (by rfl) ⟨cost, hcost⟩ (by omega)
    · have hUf := Bool.eq_false_iff.mpr hU
      have hOut : prTotal u = [] := by simp only [prTotal, hUf, Bool.false_eq_true, ↓reduceIte]
      rw [hOut]
      exact ComputesIn.ifFalse (by simpa [hUf, boolWord] using hAll)
        (ComputesIn.const (w := []) (b := 1) (by simp)) (by omega)
  have hprTotal_spec : ∀ N : ℕ, ∃ L : List Word,
      (∀ w, w ∈ L ↔ w.length ≤ N ∧ TallyGraph f ch dh w) ∧ prTotal (unary N) = encodeList L := by
    intro N
    obtain ⟨L, _, hmem, cost, hcost⟩ := hpPr N
    refine ⟨L, hmem, ?_⟩
    simp only [prTotal, unary_all_id, ↓reduceIte, unary_length, hcost]
  have hTglBinFP : InFP (fun u => natToBin (tallyGraphLen ch dh u.length)) := by
    have hPB : InFP (fun u => natToBin (PolyBound ch dh u.length)) :=
      inFP_of_eq (inFP_comp inFP_lenBin (inFP_polyBound ch dh))
        (fun u => by simp only [evalPrim_lenBin, binToNat_natToBin])
    have h6 : InFP (fun u => natToBin (6 * PolyBound ch dh u.length)) :=
      inFP_of_eq (inFP_comp (inFP_pair (inFP_const (natToBin 6)) hPB) inFP_natMul)
        (fun u => by simp only [evalPrim_natMul, binToNat_natToBin])
    have h4 : InFP (fun u => natToBin (4 * u.length)) :=
      inFP_of_eq (inFP_comp (inFP_pair (inFP_const (natToBin 4)) inFP_lenBin) inFP_natMul)
        (fun u => by simp only [evalPrim_natMul, evalPrim_lenBin, binToNat_natToBin])
    exact inFP_of_eq
      (inFP_comp (inFP_pair (inFP_comp (inFP_pair h6 h4) inFP_natAdd)
        (inFP_const (natToBin 20))) inFP_natAdd)
      (fun u => by simp only [evalPrim_natAdd, binToNat_natToBin, tallyGraphLen])
  have hTglBound : ∀ u : Word, tallyGraphLen ch dh u.length ≤
      PolyBound (6 * ch + 30) (max dh 1) u.length := by
    intro u
    have hp1 : PolyBound ch dh u.length ≤ (ch + 1) * (u.length + 2) ^ max dh 1 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
    have hp2 : u.length + 2 ≤ (u.length + 2) ^ max dh 1 := by
      simpa using Nat.pow_le_pow_right (n := u.length + 2) (by omega) (le_max_right dh 1)
    have hpos : 1 ≤ (u.length + 2) ^ max dh 1 := Nat.one_le_pow _ _ (by omega)
    simp only [tallyGraphLen]
    unfold PolyBound at hp1 ⊢; nlinarith
  have hTglUnFP : InFP (fun u => unary (tallyGraphLen ch dh u.length)) :=
    inFP_unary_of_polyBound hTglBinFP hTglBound
  let g : Word → Word := fun u =>
    let N := tallyGraphLen ch dh u.length
    let encL := prTotal (unary N)
    let filt := evalPrim .listFilterLen (pairWord encL (natToBin N))
    let nth := evalPrim .listNth (pairWord filt (natToBin 0))
    let z := nth.tail
    evalPrim .fst (evalPrim .fst z)
  have hgFP : InFP g := by
    have hEnc := inFP_comp hTglUnFP hprTotalFP
    have hFilt := inFP_comp (inFP_pair hEnc hTglBinFP) inFP_listFilterLen
    have hNth := inFP_comp (inFP_pair hFilt (inFP_const (natToBin 0))) inFP_listNth
    have hZ : InFP (fun u =>
        (evalPrim .listNth (pairWord
          (evalPrim .listFilterLen (pairWord (prTotal (unary (tallyGraphLen ch dh u.length)))
            (natToBin (tallyGraphLen ch dh u.length)))) (natToBin 0))).tail) :=
      inFP_of_eq (inFP_comp hNth inFP_tail) (fun _ => rfl)
    exact inFP_comp (inFP_comp hZ inFP_fst) inFP_fst
  refine ⟨g, hgFP, fun x n hfx => ?_⟩
  let N := tallyGraphLen ch dh n
  let z₀ : Word := pairWord (pairWord x (unary n))
    (List.replicate (N - (encodeUnaryPrefix (pairWord x (unary n))).length) false)
  have hz₀G : TallyGraph f ch dh z₀ := ⟨x, n, hfx, rfl⟩
  have hz₀Len : z₀.length = N := tallyGraph_elem_length hhon hfx rfl
  obtain ⟨L, hLmem, hLpr⟩ := hprTotal_spec N
  have hz₀Mem : z₀ ∈ L := (hLmem z₀).2 ⟨le_of_eq hz₀Len, hz₀G⟩
  let fl := L.filter (fun w => w.length == N)
  have hfl_mem : z₀ ∈ fl := List.mem_filter.2 ⟨hz₀Mem, beq_iff_eq.2 hz₀Len⟩
  have hfl_ne : fl ≠ [] := by intro h; rw [h] at hfl_mem; cases hfl_mem
  cases hfl_eq : fl with
  | nil => exact False.elim (hfl_ne hfl_eq)
  | cons z₁ zs =>
      have hz₁_in : z₁ ∈ fl := by rw [hfl_eq]; simp
      have hz₁_parts := List.mem_filter.1 hz₁_in
      have hz₁_G : TallyGraph f ch dh z₁ := ((hLmem z₁).1 hz₁_parts.1).2
      have hz₁_len : z₁.length = N := beq_iff_eq.1 hz₁_parts.2
      have hz₁_eq : z₁ = z₀ := tallyGraph_isOneSparse hfInj hhon N z₁ z₀ hz₁_len hz₀Len hz₁_G hz₀G
      subst hz₁_eq
      have hfilt_eval : evalPrim .listFilterLen (pairWord (encodeList L) (natToBin N)) =
          encodeList (z₀ :: zs) := by
        simp only [evalPrim, unpairWord_pairWord, decodeList_encodeList, binToNat_natToBin]
        exact congrArg encodeList hfl_eq
      have hnth_eval : evalPrim .listNth (pairWord (encodeList (z₀ :: zs)) (natToBin 0)) =
          true :: z₀ := by
        simp only [evalPrim, unpairWord_pairWord, decodeList_encodeList, binToNat_natToBin, optWord]
        rfl
      simp only [g, unary_length]
      change evalPrim .fst (evalPrim .fst
        (evalPrim .listNth (pairWord
          (evalPrim .listFilterLen (pairWord (prTotal (unary N)) (natToBin N)))
          (natToBin 0))).tail) = x
      rw [hLpr, hfilt_eval, hnth_eval]
      simp only [List.tail_cons, z₀, evalPrim_fst_pair]

/-- Reverse direction of the one-way inversion equivalence: if every honest `1-1` `FP` function is
polynomial-time invertible on `1^*`, then every `1`-sparse language in `P` is `P`-printable. -/
theorem all_tallyInj_invertible_implies_oneSparseP_pPrintable
    (hInv : ∀ f : Word → Word, IsPolyHonestInj f → PolyInvertibleOnTally f) :
    ∀ S : Lang, IsOneSparse S → InP S → IsPPrintable S := by
  intro S h1 hSP
  obtain ⟨decS, hdecSFP, hdecSIff⟩ := (inP_iff_inFP_bool S).1 hSP
  let f : Word → Word := fun w => if decS w then unary (2 * w.length + 1) else false :: w
  have hfFP : InFP f := by
    have h2u : InFP (fun w => unary (2 * w.length + 1)) := by
      have h1 := inFP_comp (inFP_pair inFP_lenUnary inFP_lenUnary) inFP_appendPair
      have h2 := inFP_comp h1 inFP_consTrue
      refine inFP_of_eq h2 fun w => ?_
      simp only [evalPrim_appendPair, evalPrim_lenUnary]
      simp only [evalPrim, unary]
      rw [← List.replicate_add, ← List.replicate_succ]
      congr 1; omega
    have hfls : InFP (fun w => false :: w) :=
      inFP_of_eq inFP_consFalse (fun _ => by simp [evalPrim])
    refine inFP_of_eq (inFP_if hdecSFP h2u hfls) fun w => ?_
    cases h : decS w <;> simp [f, h, boolWord]
  have hfInj : Function.Injective f := by
    intro w₁ w₂ heq
    by_cases h1w : decS w₁ = true <;> by_cases h2w : decS w₂ = true
    · simp only [f, h1w, h2w, ↓reduceIte] at heq
      have hlen : w₁.length = w₂.length := by have := unary_inj heq; omega
      exact h1 w₁.length w₁ w₂ rfl hlen.symm ((hdecSIff w₁).1 h1w) ((hdecSIff w₂).1 h2w)
    · have h2f := Bool.eq_false_iff.mpr h2w
      simp only [f, h1w, h2f, ↓reduceIte, Bool.false_eq_true, unary, List.replicate_succ] at heq
      cases heq
    · have h1f := Bool.eq_false_iff.mpr h1w
      simp only [f, h1f, h2w, ↓reduceIte, Bool.false_eq_true, unary, List.replicate_succ] at heq
      cases heq
    · have h1f := Bool.eq_false_iff.mpr h1w
      have h2f := Bool.eq_false_iff.mpr h2w
      simp only [f, h1f, h2f, Bool.false_eq_true, ↓reduceIte] at heq
      exact List.cons.inj heq |>.2
  have hfHon : IsPolyHonest f := ⟨0, 1, fun w => by
    simp only [PolyBound, pow_one, f]
    split_ifs <;> simp [unary_length] <;> omega⟩
  obtain ⟨g, hgFP, hgSpec⟩ := hInv f ⟨hfFP, hfInj, hfHon⟩
  let cand : Word → Word := fun u => g (true :: (u ++ u))
  have hcandFP : InFP cand :=
    inFP_comp (inFP_comp (inFP_comp (inFP_pair inFP_id inFP_id) inFP_appendPair) inFP_consTrue) hgFP
      |> fun h => inFP_of_eq h (fun u => by simp [cand, evalPrim])
  have hcand_unary : ∀ k : ℕ, cand (unary k) = g (unary (2 * k + 1)) := by
    intro k; simp only [cand, unary]; rw [← List.replicate_add, ← List.replicate_succ]
    congr 2; omega
  let exFn : Word → Bool := fun u => ((cand u).length == u.length) && decS (cand u)
  have hexFP : InFP (fun u => boolWord (exFn u)) := by
    have hlenEq : InFP (fun u => boolWord (natToBin (cand u).length == natToBin u.length)) :=
      inFP_of_eq (inFP_comp (inFP_pair (inFP_comp hcandFP inFP_lenBin) inFP_lenBin) inFP_eqPair)
        (fun u => by simp only [evalPrim_eqPair, evalPrim_lenBin])
    refine inFP_of_eq (inFP_if hlenEq (inFP_comp hcandFP hdecSFP) (inFP_const [])) fun u => ?_
    have hiff : (natToBin (cand u).length == natToBin u.length) = ((cand u).length == u.length) := by
      by_cases he : (cand u).length = u.length
      · simp [he]
      · have hne : natToBin (cand u).length ≠ natToBin u.length := fun h => he (natToBin_inj h)
        simp [he, hne]
    rw [hiff]
    by_cases hc : ((cand u).length == u.length) = true
    · simp [exFn, hc, boolWord]
    · have hcf := Bool.eq_false_iff.mpr hc; simp [exFn, hcf, boolWord]
  let bitFn : Word → Bool := fun z =>
    let u := evalPrim .fst z
    let jb := evalPrim .snd z
    exFn u && ((cand u)[binToNat jb]? == some true)
  have hbitFP : InFP (fun z => boolWord (bitFn z)) := by
    have hGet : InFP (fun z => boolWord ((cand (evalPrim .fst z))[binToNat (evalPrim .snd z)]? ==
        some true)) :=
      inFP_of_eq (inFP_comp (inFP_pair (inFP_comp inFP_fst hcandFP) inFP_snd) inFP_getBitPair)
        (fun z => by simp only [evalPrim_getBitPair])
    refine inFP_of_eq (inFP_if (inFP_comp inFP_fst hexFP) hGet (inFP_const [])) fun z => ?_
    by_cases he : exFn (evalPrim .fst z) = true
    · simp [bitFn, he, boolWord]
    · have hef := Bool.eq_false_iff.mpr he; simp [bitFn, hef, boolWord]
  refine pPrintable_of_unary_exist_and_bit h1 hexFP ?_ hbitFP ?_
  · intro k
    simp only [exFn, unary_length, Bool.and_eq_true, beq_iff_eq, hdecSIff]
    constructor
    · rintro ⟨hlen, hSm⟩; exact ⟨cand (unary k), hlen, hSm⟩
    · rintro ⟨w, hwl, hSw⟩
      have hfw : f w = unary (2 * k + 1) := by
        simp [f, (hdecSIff w).2 hSw, hwl]
      have hcw : cand (unary k) = w := by rw [hcand_unary, hgSpec w (2 * k + 1) hfw]
      rw [hcw]; exact ⟨hwl, hSw⟩
  · intro k j _
    simp only [bitFn, evalPrim_fst_pair, evalPrim_snd_pair, binToNat_natToBin,
      exFn, unary_length, Bool.and_eq_true, beq_iff_eq, hdecSIff]
    constructor
    · rintro ⟨⟨hlen, hSm⟩, hbit⟩; exact ⟨cand (unary k), hlen, hSm, hbit⟩
    · rintro ⟨w, hwl, hSw, hbit⟩
      have hfw : f w = unary (2 * k + 1) := by
        simp [f, (hdecSIff w).2 hSw, hwl]
      have hcw : cand (unary k) = w := by rw [hcand_unary, hgSpec w (2 * k + 1) hfw]
      rw [hcw]; exact ⟨⟨hwl, hSw⟩, hbit⟩

/-- **Exact One-Way Inversion Equivalence (Allender & Rubinstein 1988):**
every `1`-sparse set in `P` is `P`-printable if and only if every honest `1-1` polynomial-time
computable function is polynomial-time invertible on `1^*`. -/
theorem ar88_oneSparseP_pPrintable_iff_all_tallyInj_invertible :
    (∀ S : Lang, IsOneSparse S → InP S → IsPPrintable S) ↔
      (∀ f : Word → Word, IsPolyHonestInj f → PolyInvertibleOnTally f) :=
  ⟨oneSparseP_pPrintable_implies_all_tallyInj_invertible,
    all_tallyInj_invertible_implies_oneSparseP_pPrintable⟩

/-- **Flagship Theorem 4 (Allender & Rubinstein 1988):**
the existence of a worst-case honest `1-1` one-way function on the tally range `1^*` refutes
`1`-sparse `P`-printability and implies both `E ≠ UE` and `P ≠ UP`. -/
theorem ar88_owf_refutes_oneSparseP_pPrintable
    (hOWF : ∃ f : Word → Word, IsTallyOneWayInj f) :
    (∃ S : Lang, IsOneSparse S ∧ InP S ∧ ¬ IsPPrintable S) ∧
    (¬ ∀ L : Lang, InUE L ↔ InE L) ∧
    (¬ ∀ L : Lang, InUP L → InP L) := by
  rcases hOWF with ⟨f, hfHI, hfNotInv⟩
  have hNotAll : ¬ ∀ S : Lang, IsOneSparse S → InP S → IsPPrintable S := fun hAll =>
    hfNotInv (ar88_oneSparseP_pPrintable_iff_all_tallyInj_invertible.1 hAll f hfHI)
  have hEx : ∃ S : Lang, IsOneSparse S ∧ InP S ∧ ¬ IsPPrintable S := by
    by_contra h
    push Not at h
    exact hNotAll h
  have hNotEUE : ¬ ∀ L : Lang, InUE L ↔ InE L := fun hEUE =>
    hNotAll (ar88_E_eq_UE_iff_oneSparseP_pPrintable.1 hEUE)
  have hNotPUP : ¬ ∀ L : Lang, InUP L → InP L := fun hPUP =>
    hNotAll (ar88_P_eq_UP_implies_oneSparseP_pPrintable hPUP)
  exact ⟨hEx, hNotEUE, hNotPUP⟩

/-! ## Section 2: Unconditional Sharpness and Non-Vacuity Separations -/

/-- Exact duplicate-free enumeration of all `2^n` binary words of length `n`. -/
def allWords : ℕ → List Word
  | 0 => [[]]
  | n + 1 => (allWords n).map (false :: ·) ++ (allWords n).map (true :: ·)

/-- `allWords n` has exact length `2 ^ n`. -/
theorem allWords_length (n : ℕ) : (allWords n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [allWords, List.length_append, List.length_map, ih, pow_succ]
      omega

/-- Every element of `allWords n` has length `n`, and conversely every word of length `n` lies in
`allWords n`. -/
theorem mem_allWords_iff (n : ℕ) (w : Word) : w ∈ allWords n ↔ w.length = n := by
  induction n generalizing w with
  | zero =>
      simp only [allWords, List.mem_singleton, List.length_eq_zero_iff]
  | succ n ih =>
      cases w with
      | nil => simp [allWords]
      | cons b ws =>
          simp only [allWords, List.mem_append, List.mem_map, List.length_cons, Nat.add_right_cancel_iff]
          cases b
          · constructor
            · rintro (⟨u, hu, heq⟩ | ⟨u, _, heq⟩)
              · cases heq; exact (ih ws).1 hu
              · cases heq
            · intro h; left; exact ⟨ws, (ih ws).2 h, rfl⟩
          · constructor
            · rintro (⟨u, _, heq⟩ | ⟨u, hu, heq⟩)
              · cases heq
              · cases heq; exact (ih ws).1 hu
            · intro h; right; exact ⟨ws, (ih ws).2 h, rfl⟩

/-- `allWords n` is duplicate-free. -/
theorem allWords_nodup (n : ℕ) : (allWords n).Nodup := by
  induction n with
  | zero => simp [allWords]
  | succ n ih =>
      simp only [allWords]
      refine List.nodup_append.2 ⟨?_, ?_, ?_⟩
      · exact ih.map (fun _ _ h => (List.cons.inj h).2)
      · exact ih.map (fun _ _ h => (List.cons.inj h).2)
      · intro x hx y hy hxy
        rcases List.mem_map.1 hx with ⟨_, _, rfl⟩
        rcases List.mem_map.1 hy with ⟨_, _, rfl⟩
        cases hxy

/-- The universal binary language `{0,1}^*`. -/
def UnivLang : Lang := fun _ => True

/-- `{0,1}^*` lies in `P`. -/
theorem univLang_inP : InP UnivLang := by
  refine ⟨.const [true], 1, 0, fun x => ⟨true, ?_, by simp [UnivLang]⟩⟩
  exact ComputesIn.const (w := [true]) (b := PolyBound 1 0 x.length)
    (by simp [PolyBound])

/-- `{0,1}^*` is `P`-rankable: the rank of `x` in shortlex order is `wordToNat x + 1`. -/
theorem univLang_isPRankable : IsPRankable UnivLang := by
  have hRankFP : InFP (fun x => natToBin (wordToNat x + 1)) :=
    inFP_of_eq (inFP_comp inFP_wordToNatBin inFP_natSucc)
      (fun x => by simp only [evalPrim_natSucc, evalPrim_wordToNatBin, binToNat_natToBin])
  rcases hRankFP with ⟨p, c, d, hp⟩
  refine ⟨p, c, d, fun x => ⟨wordToNat x + 1, ?_, hp x⟩⟩
  refine ⟨(List.range (wordToNat x + 1)).map natToWord, ?_, ?_, ?_⟩
  · exact (List.nodup_range).map (fun a b h => by
      have := congrArg wordToNat h; simpa [wordToNat_natToWord] using this)
  · simp
  · intro w
    simp only [UnivLang, and_true, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨k, hk, rfl⟩; rw [wordToNat_natToWord]; omega
    · intro hle; exact ⟨wordToNat w, by omega, natToWord_wordToNat w⟩

/-- `{0,1}^*` is not sparse (by pigeonhole counting of `2^n` length-`n` words). -/
theorem univLang_not_isSparse : ¬ IsSparse UnivLang := by
  rintro ⟨c, d, hS⟩
  obtain ⟨m, _, hm⟩ := exists_pad_const_exp_gt_poly c d
  obtain ⟨L, hLlen, hLmem⟩ := hS m
  have hsub : (allWords m).toFinset ⊆ L.toFinset := by
    intro w hw
    rw [List.mem_toFinset] at hw ⊢
    exact hLmem w ((mem_allWords_iff m w).1 hw) trivial
  have hcard1 : (allWords m).toFinset.card = 2 ^ m := by
    rw [List.toFinset_card_of_nodup (allWords_nodup m), allWords_length]
  have hcard2 : L.toFinset.card ≤ L.length := List.toFinset_card_le L
  have hle : (allWords m).toFinset.card ≤ L.toFinset.card := Finset.card_le_card hsub
  have hlt : PolyBound c d m < 2 ^ m := by simpa using hm 0
  omega

/-- **Unconditional Separation 1 (`P`-Printable `⊊` `P ∩ P`-Rankable):**
`{0,1}^*` is in `P` and `P`-rankable, yet is neither sparse nor `P`-printable. -/
theorem ar88_univ_pRankable_inP_not_pPrintable :
    InP UnivLang ∧ IsPRankable UnivLang ∧ ¬ IsSparse UnivLang ∧ ¬ IsPPrintable UnivLang :=
  ⟨univLang_inP, univLang_isPRankable, univLang_not_isSparse,
    fun h => univLang_not_isSparse (pPrintable_implies_isSparse h)⟩

/-- Every tally language has constant-length, polynomial-time conditional Kolmogorov descriptions
`K^p[O(1), poly]` (and hence `HasLogPolyKolmogorov`), because the fixed program `.prim .snd`
copies `1^{|x|}` directly from the auxiliary length input. -/
theorem tally_hasLogPolyKolmogorov {T : Lang} (hT : IsTally T) : HasLogPolyKolmogorov T := by
  let q : WProg := .prim .snd
  let d₀ : Word := encodeProg q
  refine ⟨d₀.length, 4, 1, fun x hx => ?_⟩
  obtain ⟨m, rfl⟩ := hT x hx
  refine ⟨d₀, by omega, ?_⟩
  have hdec : decodeProg d₀ = some (q, []) := by
    simpa [d₀] using decodeProg_encodeProg q []
  have hComp : ComputesIn q (pairWord [] (unary m)) (unary m) (PolyBound 4 1 m) := by
    have h := ComputesIn.prim (op := .snd) (x := pairWord [] (unary m))
      (b := PolyBound 4 1 m) (by
        simp only [evalPrim_snd_pair, pairWord_length, List.length_nil, unary_length,
          PolyBound, pow_one]; omega)
    simpa [q, evalPrim_snd_pair] using h
  rcases hComp with ⟨cost, hcost⟩
  simp [runUniv, hdec, unary_length, hcost]

/-- Concrete diagonal `1`-sparse tally language outside `P`: on `1^n` with
`Nat.unpair n = (pCode, Nat.pair c d)`, accepts `1^n` iff `pCode` decodes to a closed `WProg` `p`
that does not output `[true]` on `1^n` within `PolyBound c d n` steps. -/
def diagTally : Lang := fun w =>
  w = unary w.length ∧
  match decodeProg (natToWord (Nat.unpair w.length).1) with
  | some (p, []) =>
      ¬ ComputesIn p w [true]
          (PolyBound (Nat.unpair (Nat.unpair w.length).2).1
            (Nat.unpair (Nat.unpair w.length).2).2 w.length)
  | _ => False

/-- `diagTally` is a tally language. -/
theorem diagTally_isTally : IsTally diagTally := fun w h => ⟨w.length, h.1⟩

/-- `diagTally` is `1`-sparse. -/
theorem diagTally_isOneSparse : IsOneSparse diagTally := isOneSparse_of_isTally diagTally_isTally

/-- `diagTally` satisfies `HasLogPolyKolmogorov`. -/
theorem diagTally_hasLogPolyKolmogorov : HasLogPolyKolmogorov diagTally :=
  tally_hasLogPolyKolmogorov diagTally_isTally

/-- `diagTally` does not lie in `P` (by direct diagonalization over all clocked `WProg` deciders). -/
theorem diagTally_not_inP : ¬ InP diagTally := by
  rintro ⟨p, c, d, hp⟩
  let n : ℕ := Nat.pair (wordToNat (encodeProg p)) (Nat.pair c d)
  obtain ⟨b, hbComp, hbIff⟩ := hp (unary n)
  have hdec : decodeProg (natToWord (Nat.unpair (unary n).length).1) = some (p, []) := by
    simp only [unary_length, n, Nat.unpair_pair, natToWord_wordToNat]
    simpa using decodeProg_encodeProg p []
  have hcd1 : (Nat.unpair (Nat.unpair (unary n).length).2).1 = c := by
    simp [unary_length, n]
  have hcd2 : (Nat.unpair (Nat.unpair (unary n).length).2).2 = d := by
    simp [unary_length, n]
  have hdiag : diagTally (unary n) ↔ ¬ ComputesIn p (unary n) [true] (PolyBound c d n) := by
    simp only [diagTally]
    rw [hdec, hcd1, hcd2, unary_length]
    simp
  cases b
  · have hnot : ¬ diagTally (unary n) := by intro h; cases hbIff.2 h
    have hcompT : ComputesIn p (unary n) [true] (PolyBound c d n) := by
      by_contra hnc; exact hnot (hdiag.2 hnc)
    have hEq := ComputesIn.det hbComp hcompT
    simp [boolWord] at hEq
  · have hmem : diagTally (unary n) := hbIff.1 rfl
    have hcompT : ComputesIn p (unary n) [true] (PolyBound c d n) := by
      simpa [boolWord, unary_length] using hbComp
    exact hdiag.1 hmem hcompT

/-- **Unconditional Separation 2 (Necessity of `InP` in Theorem 1):**
there exists a `1`-sparse tally set that satisfies `HasLogPolyKolmogorov` yet lies outside `P`
(and is therefore not `P`-printable). -/
theorem exists_oneSparse_outside_P :
    ∃ S : Lang, IsTally S ∧ IsOneSparse S ∧ HasLogPolyKolmogorov S ∧ ¬ InP S ∧ ¬ IsPPrintable S :=
  ⟨diagTally, diagTally_isTally, diagTally_isOneSparse, diagTally_hasLogPolyKolmogorov,
    diagTally_not_inP, fun h => diagTally_not_inP (pPrintable_implies_inP h)⟩

/-- Exact pigeonhole counting bound for `HasLogPolyKolmogorov`: if `S` has
`K^p[c log(n+2) + c, T]` descriptions, then for every `n` there is a list of length at most
`2 ^ (c * Nat.log 2 (n + 2) + c + 1)` containing all strings in `S^{=n}`. -/
theorem hasLogPolyKolmogorov_card_le {S : Lang} (hK : HasLogPolyKolmogorov S) :
    ∃ c : ℕ, ∀ n : ℕ, ∃ L : List Word,
      L.length ≤ 2 ^ (c * Nat.log 2 (n + 2) + c + 1) ∧
      ∀ w : Word, w.length = n → S w → w ∈ L := by
  rcases hK with ⟨c, cT, dT, hK⟩
  refine ⟨c, fun n => ?_⟩
  let B : ℕ := c * Nat.log 2 (n + 2) + c
  let L : List Word := (List.range (2 ^ (B + 1))).filterMap
    (fun i => runUniv (natToWord i) (unary n) (PolyBound cT dT n))
  refine ⟨L, ?_, ?_⟩
  · calc L.length ≤ (List.range (2 ^ (B + 1))).length := List.length_filterMap_le _ _
      _ = 2 ^ (B + 1) := List.length_range
  · intro w hwl hSw
    obtain ⟨d, hdlen, hdrun⟩ := hK w hSw
    rw [hwl] at hdlen hdrun
    have hi_lt : wordToNat d < 2 ^ (B + 1) := by
      have h1 := lt_of_le_of_lt (Nat.le_succ _) (wordToNat_bounds d).2
      have h2 : 2 ^ (d.length + 1) ≤ 2 ^ (B + 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      exact lt_of_lt_of_le h1 h2
    exact List.mem_filterMap.2 ⟨wordToNat d, List.mem_range.2 hi_lt, by
      rw [natToWord_wordToNat]; exact hdrun⟩

/-- General super-logarithmic density refutation of `HasLogPolyKolmogorov`: any language with
`≥ 2^{f(n)}` length-`n` words where `f(n)` eventually exceeds every `c log₂(n + 2) + c + 1`
cannot satisfy `HasLogPolyKolmogorov` (nor `IsPPrintable`). -/
theorem superLog_density_not_hasLogPolyKolmogorov {S : Lang} {f : ℕ → ℕ}
    (hDense : ∀ n : ℕ, ∃ L : List Word, L.Nodup ∧ 2 ^ f n ≤ L.length ∧
      ∀ w ∈ L, w.length = n ∧ S w)
    (hGrow : ∀ c : ℕ, ∃ n : ℕ, c * Nat.log 2 (n + 2) + c + 1 < f n) :
    ¬ HasLogPolyKolmogorov S ∧ ¬ IsPPrintable S := by
  have hNotK : ¬ HasLogPolyKolmogorov S := by
    intro hK
    obtain ⟨c, hC⟩ := hasLogPolyKolmogorov_card_le hK
    obtain ⟨n, hn⟩ := hGrow c
    obtain ⟨L₁, hnd, hL₁len, hL₁mem⟩ := hDense n
    obtain ⟨L₂, hL₂len, hL₂mem⟩ := hC n
    have hsub : L₁.toFinset ⊆ L₂.toFinset := by
      intro w hw
      rw [List.mem_toFinset] at hw ⊢
      have ⟨hwl, hSw⟩ := hL₁mem w hw
      exact hL₂mem w hwl hSw
    have h1 : L₁.length = L₁.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    have h2 : L₁.toFinset.card ≤ L₂.toFinset.card := Finset.card_le_card hsub
    have h3 : L₂.toFinset.card ≤ L₂.length := List.toFinset_card_le L₂
    have hlt : 2 ^ (c * Nat.log 2 (n + 2) + c + 1) < 2 ^ f n :=
      Nat.pow_lt_pow_right (by omega) hn
    omega
  exact ⟨hNotK, fun hP => hNotK ((ar88_pPrintable_iff_inP_and_logKolm S).1 hP).2⟩

/-- Computing `natToBin (Nat.sqrt x.length)` lies in `FP` via `x.length` bounded trial-increment
steps starting from `k = 0`. -/
theorem inFP_sqrtLen : InFP (fun x => natToBin (Nat.sqrt x.length)) := by
  let init : Word → Word := fun x => pairWord (natToBin x.length) (natToBin 0)
  have hinitFP : InFP init := inFP_pair inFP_lenBin (inFP_const (natToBin 0))
  let cnt : Word → ℕ := fun z => binToNat (evalPrim .fst z)
  have hcntFP : InFP (fun z => natToBin (cnt z)) :=
    inFP_of_eq (inFP_comp (inFP_pair inFP_fst (inFP_const (natToBin 0))) inFP_natAdd)
      (fun z => by simp only [cnt, evalPrim_natAdd, binToNat_natToBin, Nat.add_zero])
  have hcntB : ∀ x, cnt (init x) ≤ PolyBound 0 1 x.length := by
    intro x; simp only [cnt, init, evalPrim_fst_pair, binToNat_natToBin, PolyBound, pow_one]; omega
  let step : Word → Word := fun z =>
    let n := binToNat (evalPrim .fst z)
    let k := binToNat (evalPrim .snd z)
    let k' := if (k + 1) * (k + 1) ≤ n then k + 1 else k
    pairWord (natToBin n) (natToBin k')
  have hstepFP : InFP step := by
    have hN : InFP (fun z => natToBin (binToNat (evalPrim .fst z))) :=
      inFP_of_eq (inFP_comp (inFP_pair inFP_fst (inFP_const (natToBin 0))) inFP_natAdd)
        (fun z => by simp only [evalPrim_natAdd, binToNat_natToBin, Nat.add_zero])
    have hK : InFP (fun z => natToBin (binToNat (evalPrim .snd z))) :=
      inFP_of_eq (inFP_comp (inFP_pair inFP_snd (inFP_const (natToBin 0))) inFP_natAdd)
        (fun z => by simp only [evalPrim_natAdd, binToNat_natToBin, Nat.add_zero])
    have hK1 : InFP (fun z => natToBin (binToNat (evalPrim .snd z) + 1)) :=
      inFP_of_eq (inFP_comp hK inFP_natSucc)
        (fun z => by simp only [evalPrim_natSucc, binToNat_natToBin])
    have hSq : InFP (fun z => natToBin ((binToNat (evalPrim .snd z) + 1) *
        (binToNat (evalPrim .snd z) + 1))) :=
      inFP_of_eq (inFP_comp (inFP_pair hK1 hK1) inFP_natMul)
        (fun z => by simp only [evalPrim_natMul, binToNat_natToBin])
    have hCond : InFP (fun z => boolWord (decide ((binToNat (evalPrim .snd z) + 1) *
        (binToNat (evalPrim .snd z) + 1) ≤ binToNat (evalPrim .fst z)))) :=
      inFP_of_eq (inFP_comp (inFP_pair hSq hN) inFP_natLe)
        (fun z => by simp only [evalPrim_natLe, binToNat_natToBin])
    have hNextK : InFP (fun z => natToBin (if (binToNat (evalPrim .snd z) + 1) *
        (binToNat (evalPrim .snd z) + 1) ≤ binToNat (evalPrim .fst z)
        then binToNat (evalPrim .snd z) + 1 else binToNat (evalPrim .snd z))) := by
      refine inFP_of_eq (inFP_if hCond hK1 hK) fun z => ?_
      by_cases hc : (binToNat (evalPrim .snd z) + 1) * (binToNat (evalPrim .snd z) + 1) ≤
          binToNat (evalPrim .fst z)
      · simp [hc, boolWord]
      · simp [hc, boolWord]
    exact inFP_pair hN hNextK
  have hIterEq : ∀ (x : Word) (i : ℕ),
      step^[i] (init x) = pairWord (natToBin x.length) (natToBin (min i (Nat.sqrt x.length))) := by
    intro x i
    induction i with
    | zero => simp [init]
    | succ i ih =>
        rw [Function.iterate_succ_apply', ih]
        simp only [step, evalPrim_fst_pair, evalPrim_snd_pair, binToNat_natToBin]
        by_cases hi : i < Nat.sqrt x.length
        · have hmin : min i (Nat.sqrt x.length) = i := Nat.min_eq_left (le_of_lt hi)
          have hmin' : min (i + 1) (Nat.sqrt x.length) = i + 1 := Nat.min_eq_left hi
          have hle : (i + 1) * (i + 1) ≤ x.length := Nat.le_sqrt.1 hi
          rw [hmin, hmin']; simp only [hle, ↓reduceIte]
        · have hge : Nat.sqrt x.length ≤ i := Nat.le_of_not_lt hi
          have hmin : min i (Nat.sqrt x.length) = Nat.sqrt x.length := Nat.min_eq_right hge
          have hmin' : min (i + 1) (Nat.sqrt x.length) = Nat.sqrt x.length :=
            Nat.min_eq_right (by omega)
          have hgt : x.length < (Nat.sqrt x.length + 1) * (Nat.sqrt x.length + 1) :=
            Nat.lt_succ_sqrt x.length
          have hnot : ¬ (Nat.sqrt x.length + 1) * (Nat.sqrt x.length + 1) ≤ x.length := by omega
          rw [hmin, hmin']; simp only [hnot, ↓reduceIte]
  have hsizeB : ∀ x i, i < cnt (init x) → (step^[i] (init x)).length ≤ PolyBound 3 1 x.length := by
    intro x i _
    rw [hIterEq x i, pairWord_length]
    have h1 := natToBin_length_le_self x.length
    have h2 := natToBin_length_le_self (min i (Nat.sqrt x.length))
    have h3 : min i (Nat.sqrt x.length) ≤ x.length := le_trans (Nat.min_le_right _ _) (Nat.sqrt_le_self _)
    simp only [PolyBound, pow_one]; omega
  have hIterFP := inFP_iter_on hinitFP hcntFP hcntB hstepFP hsizeB
  refine inFP_of_eq (inFP_comp hIterFP inFP_snd) fun x => ?_
  have hcnt_eq : cnt (init x) = x.length := by
    simp [cnt, init, evalPrim_fst_pair, binToNat_natToBin]
  rw [hcnt_eq, hIterEq x x.length, evalPrim_snd_pair, Nat.min_eq_right (Nat.sqrt_le_self x.length)]

/-- Concrete language in `P` with `2^{⌊√n⌋}` strings of length `n`: words whose trailing
`n - ⌊√n⌋` bits are all `false`. -/
def sqrtDenseLang : Lang := fun w =>
  w.drop (Nat.sqrt w.length) = List.replicate (w.length - Nat.sqrt w.length) false

/-- `sqrtDenseLang` lies in `P`. -/
theorem sqrtDenseLang_inP : InP sqrtDenseLang := by
  let dec : Word → Bool := fun w => (w.drop (Nat.sqrt w.length)).all (!·)
  have hdecFP : InFP (fun w => boolWord (dec w)) := by
    have hDrop := inFP_comp (inFP_pair inFP_id inFP_sqrtLen) inFP_dropPair
    exact inFP_of_eq (inFP_comp hDrop inFP_isAllFalse) fun w => by
      simp only [dec, evalPrim, unpairWord_pairWord, binToNat_natToBin]
  refine (inP_iff_inFP_bool _).2 ⟨dec, hdecFP, fun w => ?_⟩
  constructor
  · intro h
    have hrep := eq_replicate_false_of_all_not h
    simpa [sqrtDenseLang, List.length_drop] using hrep
  · intro h
    simp only [sqrtDenseLang] at h
    simp only [dec]; rw [h, List.all_replicate]; simp

/-- `sqrtDenseLang` contains `2^{⌊√n⌋}` distinct strings of length `n`. -/
theorem sqrtDenseLang_card_ge (n : ℕ) :
    ∃ L : List Word, L.Nodup ∧ 2 ^ Nat.sqrt n ≤ L.length ∧
      ∀ w ∈ L, w.length = n ∧ sqrtDenseLang w := by
  let k := Nat.sqrt n
  let pad := List.replicate (n - k) false
  let L := (allWords k).map (· ++ pad)
  have hk_le : k ≤ n := Nat.sqrt_le_self n
  refine ⟨L, ?_, ?_, ?_⟩
  · exact (allWords_nodup k).map (fun _ _ h => List.append_cancel_right h)
  · simp [L, allWords_length, k]
  · intro w hw
    rcases List.mem_map.1 hw with ⟨u, hu, rfl⟩
    have hul : u.length = k := (mem_allWords_iff k u).1 hu
    have hwl : (u ++ pad).length = n := by
      simp only [List.length_append, hul, pad, List.length_replicate]; omega
    refine ⟨hwl, ?_⟩
    simp only [sqrtDenseLang, hwl]
    change (u ++ pad).drop k = pad
    rw [List.drop_append_of_le_length (le_of_eq hul.symm), List.drop_eq_nil_of_le (le_of_eq hul),
      List.nil_append]

/-- For every `c : ℕ`, there exists `n` with `c * Nat.log 2 (n + 2) + c + 1 < Nat.sqrt n`. -/
theorem exists_sqrt_gt_log (c : ℕ) :
    ∃ n : ℕ, c * Nat.log 2 (n + 2) + c + 1 < Nat.sqrt n := by
  let m : ℕ := 2 ^ (2 * c + 6)
  refine ⟨m * m, ?_⟩
  rw [Nat.sqrt_eq m]
  have hlog : Nat.log 2 (m * m + 2) ≤ 4 * c + 12 := by
    have hlt : m * m + 2 < 2 ^ (4 * c + 13) := by
      have hmm : m * m = 2 ^ (4 * c + 12) := by
        simp only [m, ← pow_add]; congr 1; omega
      have hpos : 2 < 2 ^ (4 * c + 12) := by
        have h2 : 2 < 2 ^ 12 := by decide
        exact lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by omega) (by omega))
      rw [hmm, show 4 * c + 13 = (4 * c + 12) + 1 by omega, pow_succ 2 (4 * c + 12)]
      omega
    have hlt' := Nat.log_lt_of_lt_pow (by positivity) hlt
    omega
  have hpowAll : ∀ k : ℕ, 4 * k * k + 13 * k + 1 < 2 ^ (2 * k + 6) := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
        have hstep : 2 ^ (2 * (k + 1) + 6) = 4 * 2 ^ (2 * k + 6) := by
          rw [show 2 * (k + 1) + 6 = (2 * k + 6) + 2 by omega, pow_add]; ring
        rw [hstep]
        cases k with
        | zero => decide
        | succ k' => nlinarith
  have hpow := hpowAll c
  have hmul : c * Nat.log 2 (m * m + 2) ≤ c * (4 * c + 12) := Nat.mul_le_mul_left c hlog
  dsimp only [m]
  nlinarith

/-- **Unconditional Separation 3 (Necessity of `K^p[O(log n), poly]` in Theorem 1):**
`sqrtDenseLang` lies in `P`, yet fails both `HasLogPolyKolmogorov` and `IsPPrintable`. -/
theorem ar88_superLog_density_refutes_logKolm :
    InP sqrtDenseLang ∧ ¬ HasLogPolyKolmogorov sqrtDenseLang ∧ ¬ IsPPrintable sqrtDenseLang :=
  ⟨sqrtDenseLang_inP,
    (superLog_density_not_hasLogPolyKolmogorov sqrtDenseLang_card_ge exists_sqrt_gt_log).1,
    (superLog_density_not_hasLogPolyKolmogorov sqrtDenseLang_card_ge exists_sqrt_gt_log).2⟩

/-! ## Section 3: Executable `decide` Witnesses (Concrete `n = 3`) -/

/-- Concrete sorted list of three binary words of length `≤ 3` used for executable `decide`
witnesses. -/
def concreteWords3 : List Word :=
  [[false, true], [true, false, true], [true, true, true]]

/-- Concrete `n = 3` printer-to-Kolmogorov index encoding and prefix-pair round-trip witness,
verified purely by `decide`. -/
theorem decide_printer_index_roundtrip_n3 :
    indexOfWord [true, false, true] concreteWords3 = some 1 ∧
    concreteWords3[1]? = some [true, false, true] ∧
    unpairWord (pairWord [true, false, true] (unary 3)) = some ([true, false, true], unary 3) := by
  decide

/-- Concrete `n = 3` `1`-sparse bit-extraction witness: reconstructing the unique string
`w = [true, false, true]` of length `3` from its length-`3` existence and bit-query predicates,
verified purely by `decide`. -/
theorem decide_oneSparse_bit_extraction_n3 :
    let w : Word := [true, false, true]
    let ex3 : Bool := decide (w.length = 3)
    let bit3 : ℕ → Bool := fun j => w[j]? == some true
    ex3 = true ∧ List.ofFn (fun j : Fin 3 => bit3 j.1) = w := by
  decide

/-- Concrete `n = 3` `1-1` tally-isomorphism index witness: distinct words in `concreteWords3`
map via `Nat.pair |w| i + 1` to distinct unary codes `1^{Nat.pair |w| i + 1}` whose index recovers
the original word, verified purely by `decide`. -/
theorem decide_tally_isomorphism_roundtrip_n3 :
    let w₀ : Word := [false, true]
    let w₁ : Word := [true, false, true]
    let w₂ : Word := [true, true, true]
    let n₀ := Nat.pair w₀.length 0 + 1
    let n₁ := Nat.pair w₁.length 1 + 1
    let n₂ := Nat.pair w₂.length 2 + 1
    n₀ ≠ n₁ ∧ n₁ ≠ n₂ ∧ n₀ ≠ n₂ ∧
    n₁ = 14 ∧
    (unary n₁).length = n₁ ∧
    indexOfWord w₁ concreteWords3 = some 1 ∧
    concreteWords3[1]? = some w₁ := by
  decide

end PNP.AR88OneWayInversionAndSharpnessTheorem
