/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.AR88PPrintableAndKolmogorovCore

/-!
# `P`-Isomorphism to Tally Sets and the `E = UE` Characterization: Allender–Rubinstein (1988)

This module proves the two central structural characterizations of `P`-printable sets from
Allender & Rubinstein (1988) over the concrete clocked word-program model `WProg`:

1. **Flagship Theorem 2 — `P`-Isomorphism & `P`-Invertible `1-1` Tally Characterization
   (`ar88_pPrintable_tally_isomorphism`):**
   A language `S` is `P`-printable if and only if `S` is `P`-isomorphic (`PIsomorphic S T`, via
   total `FP` bijection with `FP` inverse) to a tally set `T ∈ P` (and equivalently, `P`-invertibly
   `1-1` honestly reducible to a tally set `T ∈ P`). The full `P`-isomorphism is constructed by an
   effective polynomial-time Cantor–Bernstein argument from strictly length-increasing `P`-invertible
   injections `h₁ : Sᶜ → Tᶜ` and `h₂ : Tᶜ → Sᶜ`.

2. **Flagship Theorem 3 — Exact `E = UE` Equivalence
   (`ar88_E_eq_UE_iff_oneSparseP_pPrintable`):**
   `E = UE` (i.e., `∀ L, InUE L ↔ InE L`) holds if and only if every `1`-sparse language in `P` is
   `P`-printable. As a direct corollary (`ar88_P_eq_UP_implies_oneSparseP_pPrintable`), `P = UP`
   implies every `1`-sparse language in `P` is `P`-printable.

## Literature Reference

- Eric W. Allender & Roy S. Rubinstein (1988), *"`P`-Printable Sets"*,
  *SIAM Journal on Computing* **17**(6):1193–1202 (December 1988), `doi:10.1137/0217075`.
-/

namespace PNP.AR88TallyIsomorphismAndUECore

open PNP.AR88PPrintableAndKolmogorovCore

/-! ## Section 1: Compositional `InFP` / `InP` / `InE` Combinators over `WProg` -/

/-- Extensionality for `InFP`. -/
theorem inFP_of_eq {f g : Word → Word} (hf : InFP f) (h : ∀ x, f x = g x) : InFP g := by
  rcases hf with ⟨p, c, d, hp⟩
  exact ⟨p, c, d, fun x => h x ▸ hp x⟩

/-- Identity function lies in `FP`. -/
theorem inFP_id : InFP (fun x : Word => x) :=
  ⟨.id, 0, 0, fun _ => ComputesIn.id (polyBound_pos 0 0 _)⟩

/-- Constant word function lies in `FP`. -/
theorem inFP_const (w : Word) : InFP (fun _ : Word => w) :=
  ⟨.const w, w.length + 1, 0, fun _ => ComputesIn.const (by simp [PolyBound])⟩

/-- Every `InFP` function has a polynomial output-length bound. -/
theorem inFP_output_len_le {f : Word → Word} (hf : InFP f) :
    ∃ c d : ℕ, ∀ x : Word, (f x).length ≤ PolyBound c d x.length := by
  rcases hf with ⟨p, c, d, hp⟩
  refine ⟨c + 1, d + 1, fun x => ?_⟩
  have h1 := (hp x).output_len_le
  have hp1 : (x.length + 2) ^ d ≤ (x.length + 2) ^ (d + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hp2 : x.length + 2 ≤ (x.length + 2) ^ (d + 1) := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < x.length + 2) (by omega : 1 ≤ d + 1)
  unfold PolyBound at h1 ⊢; nlinarith

/-- Composition of two `InFP` functions lies in `FP`. -/
theorem inFP_comp {f g : Word → Word} (hf : InFP f) (hg : InFP g) :
    InFP (fun x => g (f x)) := by
  rcases hf with ⟨pf, cf, df, hpf⟩
  rcases hg with ⟨pg, cg, dg, hpg⟩
  obtain ⟨cl, dl, hlen⟩ := inFP_output_len_le ⟨pf, cf, df, hpf⟩
  let C1 := (cg + 1) * (cl + 3) ^ dg
  let D1 := dg * dl
  refine ⟨.seq pf pg, cf + C1 + 3, max df D1, fun x => ?_⟩
  have h2 : ComputesIn pg (f x) (g (f x)) (PolyBound C1 D1 x.length) :=
    (hpg (f x)).mono (le_trans (polyBound_mono_n (hlen x)) (polyBound_comp_le cg dg cl dl x.length))
  refine ComputesIn.seq (hpf x) h2 ?_
  have hs := polyBound_add_le cf df C1 D1 x.length
  have hpos := polyBound_pos 0 (max df D1) x.length
  unfold PolyBound at hs hpos ⊢; nlinarith

/-- Pairing of two `InFP` functions lies in `FP`. -/
theorem inFP_pair {f g : Word → Word} (hf : InFP f) (hg : InFP g) :
    InFP (fun x => pairWord (f x) (g x)) := by
  rcases hf with ⟨pf, cf, df, hpf⟩
  rcases hg with ⟨pg, cg, dg, hpg⟩
  let D := max df dg + 1
  let C := 4 * (cf + cg + 4)
  refine ⟨.pair pf pg, C, D, fun x => ?_⟩
  have hl1 := (hpf x).output_len_le
  have hl2 := (hpg x).output_len_le
  refine ComputesIn.pair (hpf x) (hpg x) ?_
  have hp1 : (x.length + 2) ^ df ≤ (x.length + 2) ^ D :=
    Nat.pow_le_pow_right (by omega) (le_trans (le_max_left _ _) (Nat.le_succ _))
  have hp2 : (x.length + 2) ^ dg ≤ (x.length + 2) ^ D :=
    Nat.pow_le_pow_right (by omega) (le_trans (le_max_right _ _) (Nat.le_succ _))
  have hp3 : x.length + 2 ≤ (x.length + 2) ^ D := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < x.length + 2) (by omega : 1 ≤ D)
  have hp4 : 1 ≤ (x.length + 2) ^ D := Nat.one_le_pow _ _ (by omega)
  have h1' := Nat.mul_le_mul_left (cf + 1) hp1
  have h2' := Nat.mul_le_mul_left (cg + 1) hp2
  simp only [pairWord_length, PolyBound, C] at hl1 hl2 ⊢; nlinarith

/-- Conditional branching of `InFP` functions lies in `FP`. -/
theorem inFP_if {c t e : Word → Word} (hc : InFP c) (ht : InFP t) (he : InFP e) :
    InFP (fun x => if (c x).isEmpty then e x else t x) := by
  rcases hc with ⟨pc, cc, dc, hpc⟩
  rcases ht with ⟨pt, ct, dt, hpt⟩
  rcases he with ⟨pe, ce, de, hpe⟩
  let D := max dc (max dt de)
  let C := cc + ct + ce + 4
  refine ⟨.ifNonEmpty pc pt pe, C, D, fun x => ?_⟩
  have hpc_le : PolyBound cc dc x.length ≤ (cc + 1) * (x.length + 2) ^ D :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  have hpt_le : PolyBound ct dt x.length ≤ (ct + 1) * (x.length + 2) ^ D :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_trans (le_max_left _ _) (le_max_right _ _)))
  have hpe_le : PolyBound ce de x.length ≤ (ce + 1) * (x.length + 2) ^ D :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have h1p : 1 ≤ (x.length + 2) ^ D := Nat.one_le_pow _ _ (by omega)
  cases hem : (c x).isEmpty with
  | true =>
      simp only [hem, ↓reduceIte]
      refine ComputesIn.ifFalse ((List.isEmpty_iff.mp hem) ▸ hpc x) (hpe x) ?_
      unfold PolyBound at hpc_le hpe_le ⊢; simp only [C]; nlinarith
  | false =>
      simp only [hem, Bool.false_eq_true, ↓reduceIte]
      refine ComputesIn.ifTrue (hpc x) hem (hpt x) ?_
      unfold PolyBound at hpc_le hpt_le ⊢; simp only [C]; nlinarith

/-- Any `WPrim` with polynomial output length lies in `FP`. -/
theorem inFP_prim (op : WPrim) {c d : ℕ}
    (hlen : ∀ x : Word, (evalPrim op x).length ≤ PolyBound c d x.length) :
    InFP (evalPrim op) := by
  refine ⟨.prim op, c + 3, d + 1, fun x => ComputesIn.prim ?_⟩
  have h1 := hlen x
  have hp1 : (x.length + 2) ^ d ≤ (x.length + 2) ^ (d + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hp2 : x.length + 2 ≤ (x.length + 2) ^ (d + 1) := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < x.length + 2) (by omega : 1 ≤ d + 1)
  unfold PolyBound at h1 ⊢; nlinarith

/-- Initialized polynomially bounded iteration: `init x ↦ step^[cnt (init x)] (init x)` lies in
`FP` whenever `cnt (init x)` and all intermediate state lengths `(step^[i] (init x)).length`
are polynomially bounded in `x.length`. -/
theorem inFP_iter_on {init step : Word → Word} {cnt : Word → ℕ} {ck dk cs ds : ℕ}
    (hinit : InFP init)
    (hcntFP : InFP (fun z => natToBin (cnt z)))
    (hcntB : ∀ x, cnt (init x) ≤ PolyBound ck dk x.length)
    (hstepFP : InFP step)
    (hsizeB : ∀ x i, i < cnt (init x) → (step^[i] (init x)).length ≤ PolyBound cs ds x.length) :
    InFP (fun x => step^[cnt (init x)] (init x)) := by
  rcases hinit with ⟨pi, ci, di, hpi⟩
  rcases hcntFP with ⟨pc, cc, dc, hpc⟩
  rcases hstepFP with ⟨ps, cstep, dstep, hps⟩
  obtain ⟨cli, dli, hilen⟩ := inFP_output_len_le ⟨pi, ci, di, hpi⟩
  let Ccnt := (cc + 1) * (cli + 3) ^ dc
  let Dcnt := dc * dli
  let C1 := (cstep + 1) * (cs + 3) ^ dstep
  let D1 := dstep * ds
  let D := max (max di Dcnt) (dk + D1) + 1
  let C := ci + Ccnt + (ck + 1) * (C1 + 3) + 8
  refine ⟨.seq pi (.iter pc ps), C, D, fun x => ?_⟩
  have hcnt_x : ComputesIn pc (init x) (natToBin (cnt (init x))) (PolyBound Ccnt Dcnt x.length) := by
    have hm : PolyBound cc dc (init x).length ≤ PolyBound cc dc (PolyBound cli dli x.length) :=
      polyBound_mono_n (hilen x)
    exact (hpc (init x)).mono (le_trans hm (polyBound_comp_le cc dc cli dli x.length))
  have hstep_x : ∀ i < cnt (init x),
      ComputesIn ps (step^[i] (init x)) (step^[i + 1] (init x)) (PolyBound C1 D1 x.length) := by
    intro i hi
    rw [Function.iterate_succ_apply']
    have hm : PolyBound cstep dstep (step^[i] (init x)).length ≤
        PolyBound cstep dstep (PolyBound cs ds x.length) :=
      polyBound_mono_n (hsizeB x i hi)
    exact (hps (step^[i] (init x))).mono (le_trans hm (polyBound_comp_le cstep dstep cs ds x.length))
  have hiter_x : ComputesIn (.iter pc ps) (init x) (step^[cnt (init x)] (init x))
      (PolyBound Ccnt Dcnt x.length + cnt (init x) * (PolyBound C1 D1 x.length + 1) + 2) :=
    ComputesIn.iter (s := fun i => step^[i] (init x)) rfl hcnt_x hstep_x (le_refl _)
  refine ComputesIn.seq (hpi x) hiter_x ?_
  have h1 : cnt (init x) * (PolyBound C1 D1 x.length + 1) ≤
      PolyBound ck dk x.length * (PolyBound C1 D1 x.length + 1) :=
    Nat.mul_le_mul_right _ (hcntB x)
  have h2 : PolyBound C1 D1 x.length + 1 ≤ (C1 + 2) * (x.length + 2) ^ D1 := by
    have hp : 1 ≤ (x.length + 2) ^ D1 := Nat.one_le_pow _ _ (by omega)
    unfold PolyBound; nlinarith
  have h3 : PolyBound ck dk x.length * (PolyBound C1 D1 x.length + 1) ≤
      (ck + 1) * (C1 + 2) * (x.length + 2) ^ (dk + D1) := by
    calc PolyBound ck dk x.length * (PolyBound C1 D1 x.length + 1)
        ≤ ((ck + 1) * (x.length + 2) ^ dk) * ((C1 + 2) * (x.length + 2) ^ D1) :=
          Nat.mul_le_mul_left _ h2
      _ = (ck + 1) * (C1 + 2) * ((x.length + 2) ^ dk * (x.length + 2) ^ D1) := by ring
      _ = (ck + 1) * (C1 + 2) * (x.length + 2) ^ (dk + D1) := by rw [pow_add]
  have hp_i : (x.length + 2) ^ di ≤ (x.length + 2) ^ D :=
    Nat.pow_le_pow_right (by omega)
      (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (Nat.le_succ _))
  have hp_c : (x.length + 2) ^ Dcnt ≤ (x.length + 2) ^ D :=
    Nat.pow_le_pow_right (by omega)
      (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (Nat.le_succ _))
  have hp_k : (x.length + 2) ^ (dk + D1) ≤ (x.length + 2) ^ D :=
    Nat.pow_le_pow_right (by omega) (le_trans (le_max_right _ _) (Nat.le_succ _))
  have hp1 : 1 ≤ (x.length + 2) ^ D := Nat.one_le_pow _ _ (by omega)
  have hprod : (ck + 1) * (C1 + 2) ≤ (ck + 1) * (C1 + 3) := Nat.mul_le_mul_left _ (by omega)
  have h3' : cnt (init x) * (PolyBound C1 D1 x.length + 1) ≤
      (ck + 1) * (C1 + 3) * (x.length + 2) ^ D :=
    le_trans (le_trans h1 h3) (Nat.mul_le_mul hprod hp_k)
  have ha : PolyBound ci di x.length ≤ (ci + 1) * (x.length + 2) ^ D :=
    Nat.mul_le_mul_left _ hp_i
  have hb : PolyBound Ccnt Dcnt x.length ≤ (Ccnt + 1) * (x.length + 2) ^ D :=
    Nat.mul_le_mul_left _ hp_c
  unfold PolyBound
  have hCge : (ci + 1) + (Ccnt + 1) + (ck + 1) * (C1 + 3) + 3 ≤ C + 1 := by simp only [C]; omega
  calc PolyBound ci di x.length +
        (PolyBound Ccnt Dcnt x.length + cnt (init x) * (PolyBound C1 D1 x.length + 1) + 2) + 1
      ≤ (ci + 1) * (x.length + 2) ^ D + (Ccnt + 1) * (x.length + 2) ^ D +
          (ck + 1) * (C1 + 3) * (x.length + 2) ^ D + 3 * (x.length + 2) ^ D := by nlinarith
    _ = ((ci + 1) + (Ccnt + 1) + (ck + 1) * (C1 + 3) + 3) * (x.length + 2) ^ D := by ring
    _ ≤ (C + 1) * (x.length + 2) ^ D := Nat.mul_le_mul_right _ hCge

/-- Polynomially bounded iteration of an `InFP` state transition with polynomial state-size
bound lies in `FP`. -/
theorem inFP_iter {cnt : Word → ℕ} {step : Word → Word} {ck dk cs ds : ℕ}
    (hcntFP : InFP (fun x => natToBin (cnt x)))
    (hcntB : ∀ x, cnt x ≤ PolyBound ck dk x.length)
    (hstepFP : InFP step)
    (hsizeB : ∀ x i, i < cnt x → (step^[i] x).length ≤ PolyBound cs ds x.length) :
    InFP (fun x => step^[cnt x] x) :=
  inFP_iter_on inFP_id hcntFP hcntB hstepFP hsizeB

/-- Helper: `(natToBin n).length ≤ k` whenever `n < 2 ^ k`. -/
theorem natToBin_len_le_of_lt_two_pow {n k : ℕ} (h : n < 2 ^ k) :
    (natToBin n).length ≤ k := by
  by_cases h0 : n = 0
  · simp [h0]
  · have h1 := natToBin_length_le n
    have h2 : Nat.log 2 n < k := Nat.log_lt_of_lt_pow h0 h
    omega

/-- Helper: `(evalPrim .fst x).length ≤ x.length`. -/
theorem evalPrim_fst_len_le (x : Word) : (evalPrim .fst x).length ≤ x.length := by
  simp only [evalPrim]
  cases hd : unpairWord x with
  | none => simp
  | some ab => exact (decodeUnaryPrefix_length_lt hd).2

/-- Helper: `(evalPrim .snd x).length ≤ x.length`. -/
theorem evalPrim_snd_len_le (x : Word) : (evalPrim .snd x).length ≤ x.length := by
  simp only [evalPrim]
  cases hd : unpairWord x with
  | none => simp
  | some ab => dsimp only; have := (decodeUnaryPrefix_length_lt hd).1; omega

/-- Linear-time primitive: `fst` lies in `FP`. -/
theorem inFP_fst : InFP (evalPrim .fst) := inFP_prim .fst (c := 0) (d := 1) fun x => by
  have := evalPrim_fst_len_le x; simp [PolyBound]; omega

/-- Linear-time primitive: `snd` lies in `FP`. -/
theorem inFP_snd : InFP (evalPrim .snd) := inFP_prim .snd (c := 0) (d := 1) fun x => by
  have := evalPrim_snd_len_le x; simp [PolyBound]; omega

/-- Linear-time primitive: `consFalse` lies in `FP`. -/
theorem inFP_consFalse : InFP (evalPrim .consFalse) := inFP_prim .consFalse (c := 0) (d := 1)
  fun x => by simp [evalPrim, PolyBound]

/-- Linear-time primitive: `consTrue` lies in `FP`. -/
theorem inFP_consTrue : InFP (evalPrim .consTrue) := inFP_prim .consTrue (c := 0) (d := 1)
  fun x => by simp [evalPrim, PolyBound]

/-- Linear-time primitive: `tail` lies in `FP`. -/
theorem inFP_tail : InFP (evalPrim .tail) := inFP_prim .tail (c := 0) (d := 1)
  fun x => by simp [evalPrim, PolyBound]; omega

/-- Linear-time primitive: `headBit` lies in `FP`. -/
theorem inFP_headBit : InFP (evalPrim .headBit) := inFP_prim .headBit (c := 0) (d := 0)
  fun x => by cases x with | nil => simp [evalPrim, PolyBound] | cons b _ => cases b <;> simp [evalPrim, PolyBound]

/-- Linear-time primitive: `isNil` lies in `FP`. -/
theorem inFP_isNil : InFP (evalPrim .isNil) := inFP_prim .isNil (c := 0) (d := 0)
  fun x => by simp [evalPrim, PolyBound]; exact boolWord_length_le _

/-- Linear-time primitive: `eqPair` lies in `FP`. -/
theorem inFP_eqPair : InFP (evalPrim .eqPair) := inFP_prim .eqPair (c := 0) (d := 0) fun x => by
  simp only [evalPrim, PolyBound, pow_zero]
  cases unpairWord x with | none => simp | some _ => exact boolWord_length_le _
/-- Linear-time primitive: `appendPair` lies in `FP`. -/
theorem inFP_appendPair : InFP (evalPrim .appendPair) := inFP_prim .appendPair (c := 1) (d := 1) fun x => by
  simp only [evalPrim, PolyBound, pow_one]
  cases hd : unpairWord x with
  | none => simp
  | some ab => have := decodeUnaryPrefix_length_lt hd; simp only [List.length_append]; omega
/-- Linear-time primitive: `takePair` lies in `FP`. -/
theorem inFP_takePair : InFP (evalPrim .takePair) := inFP_prim .takePair (c := 0) (d := 1) fun x => by
  simp only [evalPrim, PolyBound, pow_one]
  cases hd : unpairWord x with
  | none => simp
  | some ab => have := (decodeUnaryPrefix_length_lt hd).2; simp only [List.length_take]; omega
/-- Linear-time primitive: `dropPair` lies in `FP`. -/
theorem inFP_dropPair : InFP (evalPrim .dropPair) := inFP_prim .dropPair (c := 0) (d := 1) fun x => by
  simp only [evalPrim, PolyBound, pow_one]
  cases hd : unpairWord x with
  | none => simp
  | some ab => have := (decodeUnaryPrefix_length_lt hd).2; simp only [List.length_drop]; omega
/-- Linear-time primitive: `getBitPair` lies in `FP`. -/
theorem inFP_getBitPair : InFP (evalPrim .getBitPair) := inFP_prim .getBitPair (c := 0) (d := 0) fun x => by
  simp only [evalPrim, PolyBound, pow_zero]
  cases unpairWord x with | none => simp | some _ => exact boolWord_length_le _
/-- Linear-time primitive: `isAllTrue` lies in `FP`. -/
theorem inFP_isAllTrue : InFP (evalPrim .isAllTrue) := inFP_prim .isAllTrue (c := 0) (d := 0) fun x => by
  simp [evalPrim, PolyBound]; exact boolWord_length_le _
/-- Linear-time primitive: `isAllFalse` lies in `FP`. -/
theorem inFP_isAllFalse : InFP (evalPrim .isAllFalse) := inFP_prim .isAllFalse (c := 0) (d := 0) fun x => by
  simp [evalPrim, PolyBound]; exact boolWord_length_le _
/-- Linear-time primitive: `lenUnary` lies in `FP`. -/
theorem inFP_lenUnary : InFP (evalPrim .lenUnary) := inFP_prim .lenUnary (c := 0) (d := 1) fun x => by
  simp [evalPrim, PolyBound]
/-- Linear-time primitive: `lenBin` lies in `FP`. -/
theorem inFP_lenBin : InFP (evalPrim .lenBin) := inFP_prim .lenBin (c := 0) (d := 1) fun x => by
  have := natToBin_length_le_self x.length; simp [evalPrim, PolyBound]; omega

/-- Linear-time primitive: `natSucc` lies in `FP`. -/
theorem inFP_natSucc : InFP (evalPrim .natSucc) := inFP_prim .natSucc (c := 0) (d := 1) fun x => by
  have hlt : binToNat x + 1 < 2 ^ (x.length + 1) := by
    have := binToNat_lt_two_pow x; have := Nat.one_le_two_pow (n := x.length); rw [pow_succ]; omega
  have := natToBin_len_le_of_lt_two_pow hlt
  simp [evalPrim, PolyBound]; omega

/-- Linear-time primitive: `natPred` lies in `FP`. -/
theorem inFP_natPred : InFP (evalPrim .natPred) := inFP_prim .natPred (c := 0) (d := 1) fun x => by
  have := natToBin_len_le_of_lt_two_pow (lt_of_le_of_lt (Nat.sub_le _ 1) (binToNat_lt_two_pow x))
  simp [evalPrim, PolyBound]; omega

/-- Linear-time primitive: `natAdd` lies in `FP`. -/
theorem inFP_natAdd : InFP (evalPrim .natAdd) := inFP_prim .natAdd (c := 1) (d := 1) fun x => by
  simp only [evalPrim, PolyBound, pow_one]
  cases hd : unpairWord x with
  | none => simp
  | some ab =>
      rcases ab with ⟨a, b⟩; dsimp only
      rcases decodeUnaryPrefix_length_lt hd with ⟨hb_lt, ha_le⟩
      have ha := lt_of_lt_of_le (binToNat_lt_two_pow a) (Nat.pow_le_pow_right (by omega) ha_le)
      have hb := lt_of_lt_of_le (binToNat_lt_two_pow b)
        (Nat.pow_le_pow_right (by omega) (by omega : b.length ≤ x.length))
      have := natToBin_len_le_of_lt_two_pow (by rw [pow_succ]; omega : binToNat a + binToNat b < 2 ^ (x.length + 1))
      omega

/-- Linear-time primitive: `natSub` lies in `FP`. -/
theorem inFP_natSub : InFP (evalPrim .natSub) := inFP_prim .natSub (c := 1) (d := 1) fun x => by
  simp only [evalPrim, PolyBound, pow_one]
  cases hd : unpairWord x with
  | none => simp
  | some ab =>
      rcases ab with ⟨a, b⟩; dsimp only
      rcases decodeUnaryPrefix_length_lt hd with ⟨_, ha_le⟩
      have ha := lt_of_lt_of_le (binToNat_lt_two_pow a) (Nat.pow_le_pow_right (by omega) ha_le)
      have := natToBin_len_le_of_lt_two_pow (lt_of_le_of_lt (Nat.sub_le (binToNat a) (binToNat b)) ha)
      omega

/-- Linear-time primitive: `natMul` lies in `FP`. -/
theorem inFP_natMul : InFP (evalPrim .natMul) := inFP_prim .natMul (c := 2) (d := 1) fun x => by
  simp only [evalPrim, PolyBound, pow_one]
  cases hd : unpairWord x with
  | none => simp
  | some ab =>
      rcases ab with ⟨a, b⟩; dsimp only
      rcases decodeUnaryPrefix_length_lt hd with ⟨hb_lt, ha_le⟩
      have hprod : binToNat a * binToNat b < 2 ^ (a.length + b.length) := by
        rw [pow_add]; exact Nat.mul_lt_mul_of_lt_of_lt (binToNat_lt_two_pow a) (binToNat_lt_two_pow b)
      have := natToBin_len_le_of_lt_two_pow hprod
      omega

/-- Linear-time primitive: `natDiv2` lies in `FP`. -/
theorem inFP_natDiv2 : InFP (evalPrim .natDiv2) := inFP_prim .natDiv2 (c := 0) (d := 1) fun x => by
  have := natToBin_len_le_of_lt_two_pow
    (lt_of_le_of_lt (Nat.div_le_self _ 2) (binToNat_lt_two_pow x))
  simp [evalPrim, PolyBound]; omega

/-- Linear-time primitive: `natMod2` lies in `FP`. -/
theorem inFP_natMod2 : InFP (evalPrim .natMod2) := inFP_prim .natMod2 (c := 0) (d := 0) fun x => by
  simp only [evalPrim, PolyBound, pow_zero]
  have hmod : binToNat x % 2 < 2 := Nat.mod_lt _ (by omega)
  have hcases : binToNat x % 2 = 0 ∨ binToNat x % 2 = 1 := by omega
  rcases hcases with h | h <;> simp [h]

/-- Linear-time primitive: `natLe` lies in `FP`. -/
theorem inFP_natLe : InFP (evalPrim .natLe) := inFP_prim .natLe (c := 0) (d := 0) fun x => by
  simp only [evalPrim, PolyBound, pow_zero]
  cases unpairWord x with | none => simp | some _ => exact boolWord_length_le _

/-- Linear-time primitive: `natPair` lies in `FP`. -/
theorem inFP_natPair : InFP (evalPrim .natPair) := inFP_prim .natPair (c := 3) (d := 1) fun x => by
  simp only [evalPrim, PolyBound, pow_one]
  cases hd : unpairWord x with
  | none => simp
  | some ab =>
      rcases ab with ⟨a, b⟩; dsimp only
      rcases decodeUnaryPrefix_length_lt hd with ⟨hb_lt, ha_le⟩
      have ha := lt_of_lt_of_le (binToNat_lt_two_pow a) (Nat.pow_le_pow_right (by omega) ha_le)
      have hb := lt_of_lt_of_le (binToNat_lt_two_pow b)
        (Nat.pow_le_pow_right (by omega) (by omega : b.length ≤ x.length))
      have hpair : Nat.pair (binToNat a) (binToNat b) < 2 ^ (2 * x.length + 2) := by
        have hsq : ∀ m, m < 2 ^ x.length → m * m < 2 ^ (2 * x.length) := fun m hm => by
          rw [show 2 * x.length = x.length + x.length by omega, pow_add]
          exact Nat.mul_lt_mul_of_lt_of_lt hm hm
        have hle : 2 ^ x.length ≤ 2 ^ (2 * x.length) := Nat.pow_le_pow_right (by omega) (by omega)
        unfold Nat.pair
        split_ifs <;> (have := hsq _ ha; have := hsq _ hb; rw [pow_succ, pow_succ]; omega)
      have := natToBin_len_le_of_lt_two_pow hpair
      omega

/-- Linear-time primitive: `natUnpairFst` lies in `FP`. -/
theorem inFP_natUnpairFst : InFP (evalPrim .natUnpairFst) :=
  inFP_prim .natUnpairFst (c := 0) (d := 1) fun x => by
    have := natToBin_len_le_of_lt_two_pow
      (lt_of_le_of_lt (Nat.unpair_left_le _) (binToNat_lt_two_pow x))
    simp [evalPrim, PolyBound]; omega

/-- Linear-time primitive: `natUnpairSnd` lies in `FP`. -/
theorem inFP_natUnpairSnd : InFP (evalPrim .natUnpairSnd) :=
  inFP_prim .natUnpairSnd (c := 0) (d := 1) fun x => by
    have := natToBin_len_le_of_lt_two_pow
      (lt_of_le_of_lt (Nat.unpair_right_le _) (binToNat_lt_two_pow x))
    simp [evalPrim, PolyBound]; omega

/-- Helper: `evalPrim .eqPair` on a pair word. -/
@[simp] theorem evalPrim_eqPair (a b : Word) :
    evalPrim .eqPair (pairWord a b) = boolWord (a == b) := by simp [evalPrim]
/-- Helper: `evalPrim .appendPair` on a pair word. -/
@[simp] theorem evalPrim_appendPair (a b : Word) :
    evalPrim .appendPair (pairWord a b) = a ++ b := by simp [evalPrim]
/-- Helper: `evalPrim .takePair` on a pair word. -/
@[simp] theorem evalPrim_takePair (a b : Word) :
    evalPrim .takePair (pairWord a b) = a.take (binToNat b) := by simp [evalPrim]
/-- Helper: `evalPrim .getBitPair` on a pair word. -/
@[simp] theorem evalPrim_getBitPair (a b : Word) :
    evalPrim .getBitPair (pairWord a b) = boolWord (a[binToNat b]? == some true) := by simp [evalPrim]
/-- Helper: `evalPrim .natAdd` on a pair word. -/
@[simp] theorem evalPrim_natAdd (a b : Word) :
    evalPrim .natAdd (pairWord a b) = natToBin (binToNat a + binToNat b) := by simp [evalPrim]
/-- Helper: `evalPrim .natSub` on a pair word. -/
@[simp] theorem evalPrim_natSub (a b : Word) :
    evalPrim .natSub (pairWord a b) = natToBin (binToNat a - binToNat b) := by simp [evalPrim]
/-- Helper: `evalPrim .natMul` on a pair word. -/
@[simp] theorem evalPrim_natMul (a b : Word) :
    evalPrim .natMul (pairWord a b) = natToBin (binToNat a * binToNat b) := by simp [evalPrim]
/-- Helper: `evalPrim .natLe` on a pair word. -/
@[simp] theorem evalPrim_natLe (a b : Word) :
    evalPrim .natLe (pairWord a b) = boolWord (decide (binToNat a ≤ binToNat b)) := by simp [evalPrim]
/-- Helper: `evalPrim .listInsert` on a pair word. -/
@[simp] theorem evalPrim_listInsert (a b : Word) :
    evalPrim .listInsert (pairWord a b) = encodeList (insertSortedDedup a (decodeList b)) := by simp [evalPrim]
/-- Helper: `evalPrim .fst` on a pair word. -/
@[simp] theorem evalPrim_fst_pair (a b : Word) : evalPrim .fst (pairWord a b) = a := by simp [evalPrim]
/-- Helper: `evalPrim .snd` on a pair word. -/
@[simp] theorem evalPrim_snd_pair (a b : Word) : evalPrim .snd (pairWord a b) = b := by simp [evalPrim]
/-- Helper: `evalPrim .lenBin`. -/
@[simp] theorem evalPrim_lenBin (x : Word) : evalPrim .lenBin x = natToBin x.length := rfl
/-- Helper: `evalPrim .lenUnary`. -/
@[simp] theorem evalPrim_lenUnary (x : Word) : evalPrim .lenUnary x = unary x.length := rfl
/-- Helper: `evalPrim .isAllTrue`. -/
@[simp] theorem evalPrim_isAllTrue (x : Word) : evalPrim .isAllTrue x = boolWord (x.all id) := rfl
/-- Helper: `evalPrim .isAllFalse`. -/
@[simp] theorem evalPrim_isAllFalse (x : Word) : evalPrim .isAllFalse x = boolWord (x.all (!·)) := rfl
/-- Helper: `evalPrim .natSucc`. -/
@[simp] theorem evalPrim_natSucc (x : Word) : evalPrim .natSucc x = natToBin (binToNat x + 1) := rfl
/-- Helper: `evalPrim .natPred`. -/
@[simp] theorem evalPrim_natPred (x : Word) : evalPrim .natPred x = natToBin (binToNat x - 1) := rfl
/-- Helper: `evalPrim .wordToNatBin`. -/
@[simp] theorem evalPrim_wordToNatBin (x : Word) : evalPrim .wordToNatBin x = natToBin (wordToNat x) := rfl
/-- Helper: `evalPrim .replicateFalse`. -/
@[simp] theorem evalPrim_replicateFalse (x : Word) :
    evalPrim .replicateFalse x = List.replicate (binToNat x) false := rfl

/-- Linear-time primitive: `wordToNatBin` lies in `FP`. -/
theorem inFP_wordToNatBin : InFP (evalPrim .wordToNatBin) :=
  inFP_prim .wordToNatBin (c := 1) (d := 1) fun x => by
    have := natToBin_len_le_of_lt_two_pow (lt_of_le_of_lt (Nat.le_succ _) (wordToNat_bounds x).2)
    simp [evalPrim, PolyBound]; omega

/-- Helper: `decodeUnaryPrefix bits = some (u, rest)` preserves exact length. -/
theorem decodeUnaryPrefix_length_eq :
    ∀ (n : ℕ) (bits u rest : Word), bits.length ≤ n →
      decodeUnaryPrefix bits = some (u, rest) →
      (encodeUnaryPrefix u).length + rest.length = bits.length := by
  intro n
  induction n with
  | zero =>
      intro bits _ _ hlen hdec
      cases bits with
      | nil => simp [decodeUnaryPrefix] at hdec
      | cons _ _ => simp at hlen
  | succ n ih =>
      intro bits u rest hlen hdec
      match bits with
      | true :: true :: r =>
          simp only [decodeUnaryPrefix, Option.some.injEq, Prod.mk.injEq] at hdec
          rcases hdec with ⟨rfl, rfl⟩; simp [encodeUnaryPrefix_length]; omega
      | false :: b :: r =>
          cases b <;> (
            simp only [decodeUnaryPrefix] at hdec
            cases hr : decodeUnaryPrefix r with
            | none => simp [hr] at hdec
            | some p =>
                rcases p with ⟨u0, r0⟩
                simp only [hr, Option.some.injEq, Prod.mk.injEq] at hdec
                rcases hdec with ⟨rfl, rfl⟩
                have := ih r u0 r0 (by simp at hlen; omega) hr
                simp [encodeUnaryPrefix_length] at this ⊢; omega)
      | [] => simp [decodeUnaryPrefix] at hdec
      | [c] => cases c <;> simp [decodeUnaryPrefix] at hdec
      | true :: false :: r => simp [decodeUnaryPrefix] at hdec

/-- Helper: `(encodeList (decodeList w)).length ≤ w.length`. -/
theorem encodeList_decodeList_length_le (w : Word) :
    (encodeList (decodeList w)).length ≤ w.length := by
  suffices h : ∀ n (v : Word), v.length ≤ n → (encodeList (decodeList v)).length ≤ v.length from
    h w.length w (le_refl _)
  intro n
  induction n with
  | zero =>
      intro v hv
      cases v with
      | nil => simp [decodeList, encodeList]
      | cons _ _ => simp at hv
  | succ n ih =>
      intro v hv
      cases v with
      | nil => simp [decodeList, encodeList]
      | cons b bs =>
          rw [decodeList.eq_def]
          cases hd : unpairWord (b :: bs) with
          | none => simp [hd, encodeList]
          | some wr =>
              rcases wr with ⟨u, rest⟩
              rcases decodeUnaryPrefix_length_lt hd with ⟨hrest_lt, _⟩
              have hrec := ih rest (by simp at hv hrest_lt; omega)
              have hpe := decodeUnaryPrefix_length_eq (b :: bs).length (b :: bs) u rest
                (le_refl _) hd
              simp only [hd]
              split_ifs with hlt
              · simp only [encodeList, pairWord_length, encodeUnaryPrefix_length] at hpe ⊢; omega
              · omega

/-- Helper: `(encodeList (L.filter p)).length ≤ (encodeList L).length`. -/
theorem encodeList_filter_length_le (L : List Word) (p : Word → Bool) :
    (encodeList (L.filter p)).length ≤ (encodeList L).length := by
  induction L with
  | nil => simp [encodeList]
  | cons w ws ih =>
      simp only [List.filter_cons]
      cases p w <;> (simp [encodeList, pairWord_length]; omega)

/-- Helper: `(encodeList (insertSortedDedup w L)).length ≤ 2 * w.length + 2 + (encodeList L).length`. -/
theorem encodeList_insertSortedDedup_length_le (w : Word) (L : List Word) :
    (encodeList (insertSortedDedup w L)).length ≤ 2 * w.length + 2 + (encodeList L).length := by
  induction L with
  | nil => simp [insertSortedDedup, encodeList, pairWord_length]
  | cons y ys ih =>
      unfold insertSortedDedup
      split_ifs <;> (simp [encodeList, pairWord_length]; try omega)

/-- Linear-time primitive: `listMem` lies in `FP`. -/
theorem inFP_listMem : InFP (evalPrim .listMem) := inFP_prim .listMem (c := 0) (d := 0) fun x => by
  simp only [evalPrim, PolyBound, pow_zero]
  cases unpairWord x with | none => simp | some _ => exact boolWord_length_le _

/-- Linear-time primitive: `listInsert` lies in `FP`. -/
theorem inFP_listInsert : InFP (evalPrim .listInsert) :=
  inFP_prim .listInsert (c := 2) (d := 1) fun x => by
    simp only [evalPrim, PolyBound, pow_one]
    cases hd : unpairWord x with
    | none => simp
    | some ab =>
        rcases ab with ⟨w, lW⟩; dsimp only
        rcases decodeUnaryPrefix_length_lt hd with ⟨hlW_lt, hw_le⟩
        have := encodeList_insertSortedDedup_length_le w (decodeList lW)
        have := encodeList_decodeList_length_le lW
        omega

/-- Linear-time primitive: `listFilterLen` lies in `FP`. -/
theorem inFP_listFilterLen : InFP (evalPrim .listFilterLen) :=
  inFP_prim .listFilterLen (c := 1) (d := 1) fun x => by
    simp only [evalPrim, PolyBound, pow_one]
    cases hd : unpairWord x with
    | none => simp
    | some ab =>
        rcases ab with ⟨lW, nB⟩; dsimp only
        rcases decodeUnaryPrefix_length_lt hd with ⟨_, hlW_le⟩
        have := encodeList_filter_length_le (decodeList lW) (fun w => w.length == binToNat nB)
        have := encodeList_decodeList_length_le lW
        omega

/-- Linear-time primitive: `listNth` lies in `FP`. -/
theorem inFP_listNth : InFP (evalPrim .listNth) :=
  inFP_prim .listNth (c := 1) (d := 1) fun x => by
    simp only [evalPrim, PolyBound, pow_one]
    cases hd : unpairWord x with
    | none => simp
    | some ab =>
        rcases ab with ⟨lW, iB⟩; dsimp only
        rcases decodeUnaryPrefix_length_lt hd with ⟨_, hlW_le⟩
        cases hget : (decodeList lW)[binToNat iB]? with
        | none => simp [optWord]
        | some w =>
            simp only [optWord, List.length_cons]
            have hw_le : ∀ L : List Word, ∀ u ∈ L, u.length ≤ (encodeList L).length := fun L => by
              induction L with
              | nil => intro _ hu; cases hu
              | cons a as iha =>
                  intro u hu
                  rcases List.mem_cons.mp hu with rfl | hu'
                  · simp [encodeList, pairWord_length]; omega
                  · have := iha u hu'; simp [encodeList, pairWord_length]; omega
            have := hw_le (decodeList lW) w (List.mem_of_getElem? hget)
            have := encodeList_decodeList_length_le lW
            omega

/-- Linear-time primitive: `listIndexOf` lies in `FP`. -/
theorem inFP_listIndexOf : InFP (evalPrim .listIndexOf) :=
  inFP_prim .listIndexOf (c := 1) (d := 1) fun x => by
    simp only [evalPrim, PolyBound, pow_one]
    cases hd : unpairWord x with
    | none => simp
    | some ab =>
        rcases ab with ⟨w, lW⟩; dsimp only
        rcases decodeUnaryPrefix_length_lt hd with ⟨hlW_lt, _⟩
        cases hidx : indexOfWord w (decodeList lW) with
        | none => simp [optWord]
        | some i =>
            simp only [Option.map_some, optWord, List.length_cons]
            have := (indexOfWord_some hidx).1
            have := two_mul_length_le_encodeList (decodeList lW)
            have := encodeList_decodeList_length_le lW
            have := natToBin_length_le_self i
            omega

/-- Linear-time primitive: `listLen` lies in `FP`. -/
theorem inFP_listLen : InFP (evalPrim .listLen) :=
  inFP_prim .listLen (c := 0) (d := 1) fun x => by
    simp only [evalPrim, PolyBound, pow_one]
    have h1 := natToBin_length_le_self (decodeList x).length
    have h2 := two_mul_length_le_encodeList (decodeList x)
    have h3 := encodeList_decodeList_length_le x
    omega

/-- Computing `natToBin (PolyBound c d (binToNat w))` from binary word `w` lies in `FP`. -/
theorem inFP_polyBound (c d : ℕ) :
    InFP (fun w => natToBin (PolyBound c d (binToNat w))) := by
  have hpow : ∀ k : ℕ, InFP (fun w => natToBin ((binToNat w + 2) ^ k)) := by
    intro k
    induction k with
    | zero =>
        exact inFP_of_eq (inFP_const (natToBin 1)) (fun _ => by simp)
    | succ k ih =>
        have hadd : InFP (fun w => natToBin (binToNat w + 2)) :=
          inFP_of_eq (inFP_comp (inFP_pair inFP_id (inFP_const (natToBin 2))) inFP_natAdd)
            (fun w => by simp [evalPrim])
        exact inFP_of_eq (inFP_comp (inFP_pair ih hadd) inFP_natMul) fun w => by
          simp [evalPrim, pow_succ]
  exact inFP_of_eq (inFP_comp (inFP_pair (inFP_const (natToBin (c + 1))) (hpow d)) inFP_natMul)
    fun w => by simp [evalPrim, PolyBound]

/-- `InP` characterization via `InFP` boolean indicator functions. -/
theorem inP_iff_inFP_bool (S : Lang) :
    InP S ↔ ∃ f : Word → Bool, InFP (fun x => boolWord (f x)) ∧ ∀ x, f x = true ↔ S x := by
  constructor
  · rintro ⟨p, c, d, hp⟩
    classical
    refine ⟨fun x => decide (S x), ⟨p, c, d, fun x => ?_⟩, fun _ => decide_eq_true_iff⟩
    obtain ⟨b, hb, hiff⟩ := hp x
    have hbe : b = decide (S x) := by
      cases b with
      | true => exact (decide_eq_true (hiff.mp rfl)).symm
      | false =>
          have hns : ¬ S x := fun h => Bool.false_ne_true (hiff.mpr h)
          exact (decide_eq_false hns).symm
    dsimp only; rw [← hbe]; exact hb
  · rintro ⟨f, ⟨p, c, d, hp⟩, hiff⟩
    exact ⟨p, c, d, fun x => ⟨f x, hp x, hiff x⟩⟩

/-- Composing an `InE` decider with a logarithmically short `InFP` input map yields an `InFP`
boolean decider (the `2^{O(log n)} = poly(n)` bridge). -/
theorem inFP_of_inE_on_log {L : Lang} {u : Word → Word} {cL : ℕ}
    (hLE : InE L) (huFP : InFP u)
    (huLog : ∀ x : Word, (u x).length ≤ cL * Nat.log 2 (x.length + 2) + cL) :
    ∃ f : Word → Bool, InFP (fun x => boolWord (f x)) ∧ ∀ x, f x = true ↔ L (u x) := by
  classical
  rcases hLE with ⟨pL, cE, hpL⟩
  rcases huFP with ⟨pu, cu, du, hpu⟩
  let D := max du ((cE + 1) * cL) + 1
  let C := cu + 2 ^ ((cE + 1) * (cL + 1)) + 4
  refine ⟨fun x => decide (L (u x)), ⟨.seq pu pL, C, D, fun x => ?_⟩, fun _ => decide_eq_true_iff⟩
  obtain ⟨b, hb, hiff⟩ := hpL (u x)
  have hbe : b = decide (L (u x)) := by
    cases b with
    | true => exact (decide_eq_true (hiff.mp rfl)).symm
    | false =>
        have hnl : ¬ L (u x) := fun h => Bool.false_ne_true (hiff.mpr h)
        exact (decide_eq_false hnl).symm
  rw [hbe] at hb
  have hexp_le : ExpBound cE (u x).length ≤
      2 ^ ((cE + 1) * (cL + 1)) * (x.length + 2) ^ ((cE + 1) * cL) := by
    unfold ExpBound
    have h1 : (u x).length + 1 ≤ cL * Nat.log 2 (x.length + 2) + (cL + 1) := by
      have := huLog x; omega
    have h2 : (cE + 1) * ((u x).length + 1) ≤
        (cE + 1) * (cL * Nat.log 2 (x.length + 2)) + (cE + 1) * (cL + 1) := by
      calc (cE + 1) * ((u x).length + 1)
          ≤ (cE + 1) * (cL * Nat.log 2 (x.length + 2) + (cL + 1)) := Nat.mul_le_mul_left _ h1
        _ = _ := by ring
    have hlog : 2 ^ Nat.log 2 (x.length + 2) ≤ x.length + 2 := Nat.pow_log_le_self 2 (by omega)
    have hpow : 2 ^ ((cE + 1) * (cL * Nat.log 2 (x.length + 2))) ≤
        (x.length + 2) ^ ((cE + 1) * cL) := by
      have heq : (cE + 1) * (cL * Nat.log 2 (x.length + 2)) =
          Nat.log 2 (x.length + 2) * ((cE + 1) * cL) := by ring
      rw [heq, pow_mul]
      exact Nat.pow_le_pow_left hlog _
    calc 2 ^ ((cE + 1) * ((u x).length + 1))
        ≤ 2 ^ ((cE + 1) * (cL * Nat.log 2 (x.length + 2)) + (cE + 1) * (cL + 1)) :=
          Nat.pow_le_pow_right (by omega) h2
      _ = 2 ^ ((cE + 1) * (cL * Nat.log 2 (x.length + 2))) * 2 ^ ((cE + 1) * (cL + 1)) :=
          pow_add _ _ _
      _ = 2 ^ ((cE + 1) * (cL + 1)) * 2 ^ ((cE + 1) * (cL * Nat.log 2 (x.length + 2))) :=
          Nat.mul_comm _ _
      _ ≤ 2 ^ ((cE + 1) * (cL + 1)) * (x.length + 2) ^ ((cE + 1) * cL) :=
          Nat.mul_le_mul_left _ hpow
  refine ComputesIn.seq (hpu x) hb ?_
  have hp1 : (x.length + 2) ^ du ≤ (x.length + 2) ^ D :=
    Nat.pow_le_pow_right (by omega) (le_trans (le_max_left _ _) (Nat.le_succ _))
  have hp2 : (x.length + 2) ^ ((cE + 1) * cL) ≤ (x.length + 2) ^ D :=
    Nat.pow_le_pow_right (by omega) (le_trans (le_max_right _ _) (Nat.le_succ _))
  have hp3 : 1 ≤ (x.length + 2) ^ D := Nat.one_le_pow _ _ (by omega)
  have ha : PolyBound cu du x.length ≤ (cu + 1) * (x.length + 2) ^ D :=
    Nat.mul_le_mul_left _ hp1
  have hbb : ExpBound cE (u x).length ≤ 2 ^ ((cE + 1) * (cL + 1)) * (x.length + 2) ^ D :=
    le_trans hexp_le (Nat.mul_le_mul_left _ hp2)
  unfold PolyBound
  have hsum : (cu + 1) + 2 ^ ((cE + 1) * (cL + 1)) + 1 ≤ C + 1 := by simp only [C]; omega
  calc PolyBound cu du x.length + ExpBound cE (u x).length + 1
      ≤ (cu + 1) * (x.length + 2) ^ D + 2 ^ ((cE + 1) * (cL + 1)) * (x.length + 2) ^ D +
          1 * (x.length + 2) ^ D := by nlinarith
    _ = ((cu + 1) + 2 ^ ((cE + 1) * (cL + 1)) + 1) * (x.length + 2) ^ D := by ring
    _ ≤ (C + 1) * (x.length + 2) ^ D := Nat.mul_le_mul_right _ hsum

/-! ## Section 2: Flagship Theorem 2 — `P`-Isomorphism & `P`-Invertible Tally Characterization -/

/-- `P`-invertible `1-1` polynomially honest many-one reduction `S ≤_{1-1, h, inv}^p T`. -/
def PInvertibleOneOneRed (S T : Lang) : Prop :=
  ∃ (f g : Word → Word) (ch dh : ℕ),
    InFP f ∧ InFP g ∧
    Function.Injective f ∧
    (∀ x : Word, x.length ≤ PolyBound ch dh (f x).length) ∧
    (∀ x : Word, g (f x) = x) ∧
    (∀ x : Word, S x ↔ T (f x))

/-- Every `P`-isomorphism is in particular a `P`-invertible `1-1` honest reduction. -/
theorem pIsomorphic_implies_pInvertibleOneOneRed {S T : Lang} (h : PIsomorphic S T) :
    PInvertibleOneOneRed S T := by
  rcases h with ⟨φ, ψ, hφ, hψ, hψφ, hφψ, hmem⟩
  obtain ⟨ch, dh, hlen⟩ := inFP_output_len_le hψ
  refine ⟨φ, ψ, ch, dh, hφ, hψ, fun x₁ x₂ hx => by rw [← hψφ x₁, ← hψφ x₂, hx],
    fun x => by simpa [hψφ x] using hlen (φ x), hψφ, hmem⟩

/-- Helper: `binToNat` ignores trailing `false` bits. -/
theorem binToNat_append_replicate_false (w : Word) (k : ℕ) :
    binToNat (w ++ List.replicate k false) = binToNat w := by
  induction w with
  | nil =>
      induction k with
      | zero => rfl
      | succ k ih => simpa [List.replicate_succ, binToNat] using ih
  | cons b bs ih =>
      simp [binToNat, ih]

/-- Helper: for any polynomial `PolyBound c d`, there exists a padding constant `C ≥ 1` such
that `PolyBound c d (2 * m + C) < 2 ^ (m + C)` for ALL `m : ℕ`. -/
theorem exists_pad_const_exp_gt_poly (c d : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ m : ℕ, PolyBound c d (2 * m + C) < 2 ^ (m + C) := by
  have hpoly_exp : ∀ k : ℕ, ∃ A : ℕ, 1 ≤ A ∧ ∀ m : ℕ, (m + 1) ^ k ≤ A * 2 ^ m := by
    intro k
    induction k with
    | zero => exact ⟨1, le_refl 1, fun m => by simp [Nat.one_le_two_pow]⟩
    | succ k _ =>
        refine ⟨(k + 2) ^ (k + 1), Nat.one_le_pow _ _ (by omega), fun m => ?_⟩
        have hstep : m + 1 ≤ (k + 2) * 2 ^ (m / (k + 1)) := by
          have hdm : m = (k + 1) * (m / (k + 1)) + m % (k + 1) :=
            (Nat.div_add_mod m (k + 1)).symm
          have hmod : m % (k + 1) < k + 1 := Nat.mod_lt m (by omega)
          have hq : m / (k + 1) + 1 ≤ 2 ^ (m / (k + 1)) := by
            have := Nat.lt_two_pow_self (n := m / (k + 1)); omega
          have h1 : m + 1 ≤ (k + 1) * (m / (k + 1) + 1) := by nlinarith
          exact le_trans h1 (Nat.mul_le_mul (by omega) hq)
        have hpow := Nat.pow_le_pow_left hstep (k + 1)
        rw [mul_pow, ← pow_mul, Nat.mul_comm (m / (k + 1)) (k + 1)] at hpow
        exact le_trans hpow
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.mul_div_le m (k + 1))))
  obtain ⟨A, _, hA⟩ := hpoly_exp d
  let K := (c + 1) * A * (2 * d + 3) ^ d + 1
  let C := 2 * K + 2
  have hKdef : K = (c + 1) * A * (2 * d + 3) ^ d + 1 := rfl
  have hCdef : C = 2 * K + 2 := rfl
  refine ⟨C, by omega, fun m => ?_⟩
  have h1 : (2 * m + C + 2) ^ d ≤ (C + 2) ^ d * (m + 1) ^ d := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left (by nlinarith) d
  have h2 : C + 2 ≤ (2 * d + 3) * 2 ^ ((C + 1) / (2 * d + 2)) := by
    set s := 2 * d + 2
    have hdm : C + 1 = s * ((C + 1) / s) + (C + 1) % s := (Nat.div_add_mod (C + 1) s).symm
    have hmod : (C + 1) % s < s := Nat.mod_lt _ (by omega)
    have hq : (C + 1) / s + 1 ≤ 2 ^ ((C + 1) / s) := by
      have := Nat.lt_two_pow_self (n := (C + 1) / s); omega
    exact le_trans (by nlinarith : C + 2 ≤ s * ((C + 1) / s + 1)) (Nat.mul_le_mul (by omega) hq)
  have h3 : (C + 2) ^ d ≤ (2 * d + 3) ^ d * 2 ^ (K + 1) := by
    have hp := Nat.pow_le_pow_left h2 d
    rw [mul_pow, ← pow_mul, Nat.mul_comm ((C + 1) / (2 * d + 2)) d] at hp
    have hdiv : d * ((C + 1) / (2 * d + 2)) ≤ K + 1 := by
      have hmul : (2 * d + 2) * ((C + 1) / (2 * d + 2)) ≤ C + 1 := Nat.mul_div_le _ _
      set Q := d * ((C + 1) / (2 * d + 2))
      have h2d : 2 * Q ≤ (2 * d + 2) * ((C + 1) / (2 * d + 2)) := by
        calc 2 * Q = (2 * d) * ((C + 1) / (2 * d + 2)) := by simp only [Q]; ring
          _ ≤ (2 * d + 2) * ((C + 1) / (2 * d + 2)) := Nat.mul_le_mul_right _ (by omega)
      omega
    exact le_trans hp (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hdiv))
  have hKlt : (c + 1) * A * (2 * d + 3) ^ d < 2 ^ (K + 1) :=
    lt_trans (by simp only [K]; omega) Nat.lt_two_pow_self
  have hCpow : 2 ^ (K + 1) * 2 ^ (K + 1) = 2 ^ C := by rw [← pow_add]; congr 1; omega
  unfold PolyBound
  calc (c + 1) * (2 * m + C + 2) ^ d
      ≤ (c + 1) * ((C + 2) ^ d * (m + 1) ^ d) := Nat.mul_le_mul_left _ h1
    _ ≤ (c + 1) * (((2 * d + 3) ^ d * 2 ^ (K + 1)) * (A * 2 ^ m)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul h3 (hA m))
    _ = ((c + 1) * A * (2 * d + 3) ^ d) * (2 ^ (K + 1) * 2 ^ m) := by ring
    _ < 2 ^ (K + 1) * (2 ^ (K + 1) * 2 ^ m) :=
        Nat.mul_lt_mul_of_pos_right hKlt (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _))
    _ = (2 ^ (K + 1) * 2 ^ (K + 1)) * 2 ^ m := by ring
    _ = 2 ^ C * 2 ^ m := by rw [hCpow]
    _ = 2 ^ (m + C) := by rw [← pow_add, Nat.add_comm]

/-- Canonical tally set `tallyOfPrinter p c d` associated with a `P`-printer `p` for `S`:
contains `unary (Nat.pair n i + 1)` whenever the length-`n` slice printed by `p` on `unary n`
has an `i`-th entry. -/
def tallyOfList (Lfn : ℕ → List Word) : Lang :=
  fun y => ∃ n i : ℕ, y = unary (Nat.pair n i + 1) ∧ i < (Lfn n).length

/-- Every `tallyOfList Lfn` is a tally language. -/
theorem tallyOfList_isTally (Lfn : ℕ → List Word) : IsTally (tallyOfList Lfn) := by
  rintro y ⟨n, i, rfl, _⟩
  exact ⟨Nat.pair n i + 1, rfl⟩

/-- **Forward direction of `P`-invertible `1-1` tally reduction:**
every `P`-printable language `S` has a `P`-invertible `1-1` polynomially honest reduction to
a tally language `T ∈ P`. -/
theorem pPrintable_implies_pInvertibleOneOneRed_tally {S : Lang} (hP : IsPPrintable S) :
    ∃ T : Lang, IsTally T ∧ InP T ∧ PInvertibleOneOneRed S T := by
  classical
  rcases hP with ⟨p, c, d, hp⟩
  -- Extract canonical printed list `Lfn n` = sorted nodup list of `S^{=n}`
  let fullL : ℕ → List Word := fun n => (hp n).choose
  have hfull_spec : ∀ n, (fullL n).Pairwise (fun a b => wordLt a b = true) ∧
      (∀ w, w ∈ fullL n ↔ w.length ≤ n ∧ S w) ∧
      ComputesIn p (unary n) (encodeList (fullL n)) (PolyBound c d n) :=
    fun n => (hp n).choose_spec
  let sliceL : ℕ → List Word := fun n => (fullL n).filter (fun w => w.length == n)
  have hslice_nodup : ∀ n, (sliceL n).Nodup := fun n =>
    (nodup_of_pairwise_wordLt (hfull_spec n).1).filter _
  have hslice_mem : ∀ n w, w ∈ sliceL n ↔ w.length = n ∧ S w := by
    intro n w
    simp only [sliceL, List.mem_filter, (hfull_spec n).2.1, beq_iff_eq]
    constructor
    · rintro ⟨⟨_, hS⟩, hlen⟩; exact ⟨hlen, hS⟩
    · rintro ⟨hlen, hS⟩; exact ⟨⟨by omega, hS⟩, hlen⟩
  have hslice_len : ∀ n, (sliceL n).length ≤ n + PolyBound c d n := by
    intro n
    have h1 : (sliceL n).length ≤ (fullL n).length := List.length_filter_le _ _
    have h2 := two_mul_length_le_encodeList (fullL n)
    have h3 : (encodeList (fullL n)).length ≤ n + PolyBound c d n := by
      simpa [unary_length] using (hfull_spec n).2.2.output_len_le
    omega
  -- `InFP` for `n ↦ encodeList (sliceL n)` given `unary n`
  have hPrintUnary : InFP (fun x => encodeList (sliceL x.length)) := by
    have hpU : InFP (fun x => encodeList (fullL x.length)) := by
      have hp1 : InFP (fun x => unary x.length) := inFP_lenUnary
      rcases hp1 with ⟨pu, cu, du, hpu⟩
      refine ⟨.seq pu p, cu + c + 3, max du d + 1, fun x => ?_⟩
      refine ComputesIn.seq (hpu x) (hfull_spec x.length).2.2 ?_
      have h1 := polyBound_add_le cu du c d x.length
      have hp := Nat.pow_le_pow_right (by omega : 0 < x.length + 2) (Nat.le_succ (max du d))
      have hpos := Nat.one_le_pow (max du d + 1) (x.length + 2) (by omega)
      have h1' : (cu + 1 + (c + 1)) * (x.length + 2) ^ max du d ≤
          (cu + 1 + (c + 1)) * (x.length + 2) ^ (max du d + 1) := Nat.mul_le_mul_left _ hp
      unfold PolyBound at h1 ⊢
      nlinarith
    have hpair := inFP_pair hpU inFP_lenBin
    exact inFP_of_eq (inFP_comp hpair inFP_listFilterLen) fun x => by
      simp [evalPrim, sliceL]
  let T : Lang := tallyOfList sliceL
  have hM : InFP (fun y => natToBin (y.length - 1)) :=
    inFP_of_eq (inFP_comp inFP_lenBin inFP_natPred) (fun y => by simp [evalPrim])
  have hN : InFP (fun y => natToBin (Nat.unpair (y.length - 1)).1) :=
    inFP_of_eq (inFP_comp hM inFP_natUnpairFst) (fun y => by simp [evalPrim])
  have hI : InFP (fun y => natToBin (Nat.unpair (y.length - 1)).2) :=
    inFP_of_eq (inFP_comp hM inFP_natUnpairSnd) (fun y => by simp [evalPrim])
  have hUn : InFP (fun y => unary (Nat.unpair (y.length - 1)).1) :=
    inFP_of_eq (inFP_comp (inFP_pair inFP_lenUnary hN) inFP_takePair) fun y => by
      have hle : (Nat.unpair (y.length - 1)).1 ≤ y.length :=
        le_trans (Nat.unpair_left_le _) (Nat.sub_le _ _)
      simp [evalPrim, unary, List.take_replicate, Nat.min_eq_left hle]
  have hTinP : InP T := by
    rw [inP_iff_inFP_bool]
    let decT : Word → Bool := fun y =>
      if y.isEmpty then false
      else if !y.all id then false
      else decide ((Nat.unpair (y.length - 1)).2 < (sliceL (Nat.unpair (y.length - 1)).1).length)
    have hdec_iff : ∀ y, decT y = true ↔ T y := by
      intro y
      unfold decT T tallyOfList
      cases y with
      | nil =>
          simp only [List.isEmpty_nil, ↓reduceIte, Bool.false_eq_true, false_iff, not_exists]
          intro n i h; have := congrArg List.length h.1; simp at this
      | cons b bs =>
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
          by_cases hall : (b :: bs).all id = true
          · simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte, decide_eq_true_iff,
              List.length_cons, Nat.add_sub_cancel]
            have hun : b :: bs = unary (bs.length + 1) := by
              simpa [List.length_cons] using eq_unary_of_all_id hall
            constructor
            · intro hi
              exact ⟨(Nat.unpair bs.length).1, (Nat.unpair bs.length).2,
                by simpa [Nat.pair_unpair] using hun, hi⟩
            · rintro ⟨n, i, heq, hi⟩
              have hlen : bs.length + 1 = Nat.pair n i + 1 := by
                simpa using congrArg List.length heq
              rw [show bs.length = Nat.pair n i by omega, Nat.unpair_pair]; exact hi
          · have hallf : (b :: bs).all id = false := Bool.eq_false_iff.mpr hall
            simp only [hallf, Bool.not_false, ↓reduceIte, Bool.false_eq_true, false_iff]
            rintro ⟨n, i, heq, _⟩; rw [heq, unary_all_id] at hallf; cases hallf
    refine ⟨decT, ?_, hdec_iff⟩
    have hSliceLen : InFP (fun y => natToBin (sliceL (Nat.unpair (y.length - 1)).1).length) :=
      inFP_of_eq (inFP_comp (inFP_comp hUn hPrintUnary) inFP_listLen)
        (fun y => by simp [evalPrim, unary_length])
    have hLt : InFP (fun y => boolWord (decide ((Nat.unpair (y.length - 1)).2 <
        (sliceL (Nat.unpair (y.length - 1)).1).length))) := by
      have hISucc : InFP (fun y => natToBin ((Nat.unpair (y.length - 1)).2 + 1)) :=
        inFP_of_eq (inFP_comp hI inFP_natSucc) (fun y => by simp [evalPrim_natSucc])
      exact inFP_of_eq (inFP_comp (inFP_pair hISucc hSliceLen) inFP_natLe) fun y => by
        simp [evalPrim_natLe, Nat.add_one_le_iff]
    refine inFP_of_eq (inFP_if inFP_isNil (inFP_const [])
      (inFP_if inFP_isAllTrue hLt (inFP_const []))) fun y => ?_
    unfold decT
    cases y with
    | nil => simp [evalPrim, boolWord]
    | cons b bs =>
        simp only [evalPrim, List.isEmpty_cons, boolWord, List.isEmpty_nil, ↓reduceIte]
        by_cases hall : (b :: bs).all id = true
        · simp [hall]
        · have hf : (b :: bs).all id = false := Bool.eq_false_iff.mpr hall; simp [hf]
  -- Forward map `f`: `x ∈ S ↦ unary (Nat.pair |x| i + 1)`, `x ∉ S ↦ false :: x`
  let f : Word → Word := fun x =>
    match indexOfWord x (sliceL x.length) with
    | some i => unary (Nat.pair x.length i + 1)
    | none => false :: x
  -- Inverse map `g`: `false :: x ↦ x`, `unary (m + 1) ↦ (sliceL (unpair m).1)[(unpair m).2]?.getD []`
  let g : Word → Word := fun y =>
    match y with
    | false :: x => x
    | true :: bs =>
        if bs.all id then
          let n := (Nat.unpair bs.length).1
          let i := (Nat.unpair bs.length).2
          ((sliceL n)[i]?).getD []
        else []
    | [] => []
  have hf_inFP : InFP f := by
    have hIdxOpt : InFP (fun x => optWord ((indexOfWord x (sliceL x.length)).map natToBin)) :=
      inFP_of_eq (inFP_comp (inFP_pair inFP_id hPrintUnary) inFP_listIndexOf)
        (fun x => by simp [evalPrim])
    have hPairVal : InFP (fun x =>
        match indexOfWord x (sliceL x.length) with
        | some i => natToBin (Nat.pair x.length i + 1)
        | none => natToBin (Nat.pair x.length 0 + 1)) := by
      have hTail := inFP_comp hIdxOpt inFP_tail
      have hP := inFP_comp (inFP_pair inFP_lenBin hTail) inFP_natPair
      refine inFP_of_eq (inFP_comp hP inFP_natSucc) fun x => ?_
      cases hidx : indexOfWord x (sliceL x.length) <;> simp [evalPrim, optWord, binToNat]
    have hUnBranch : InFP (fun x =>
        match indexOfWord x (sliceL x.length) with
        | some i => unary (Nat.pair x.length i + 1)
        | none => unary (Nat.pair x.length 0 + 1)) := by
      have hCnt : ∀ x,
          (match indexOfWord x (sliceL x.length) with
           | some i => Nat.pair x.length i + 1
           | none => Nat.pair x.length 0 + 1) ≤
          PolyBound (4 * (c + 2) ^ 2 + 4) (2 * d + 2) x.length := by
        intro x
        have hpair_le : ∀ a b, Nat.pair a b ≤ (a + b + 1) ^ 2 := by
          intro a b; unfold Nat.pair; split_ifs <;> nlinarith
        have hxi : ∀ i, i ≤ x.length + PolyBound c d x.length →
            Nat.pair x.length i + 1 ≤ PolyBound (4 * (c + 2) ^ 2 + 4) (2 * d + 2) x.length := by
          intro i hi
          have hp := hpair_le x.length i
          have hsum : x.length + i + 1 ≤ 2 * (c + 2) * (x.length + 2) ^ (d + 1) := by
            have h1 : x.length + 2 ≤ (x.length + 2) ^ (d + 1) := by
              simpa using Nat.pow_le_pow_right (by omega : 0 < x.length + 2) (by omega : 1 ≤ d + 1)
            have h2 : (x.length + 2) ^ d ≤ (x.length + 2) ^ (d + 1) :=
              Nat.pow_le_pow_right (by omega) (by omega)
            unfold PolyBound at hi
            nlinarith
          have hsq : (x.length + i + 1) ^ 2 ≤
              4 * (c + 2) ^ 2 * (x.length + 2) ^ (2 * d + 2) := by
            have := Nat.pow_le_pow_left hsum 2
            have heq : (2 * (c + 2) * (x.length + 2) ^ (d + 1)) ^ 2 =
                4 * (c + 2) ^ 2 * (x.length + 2) ^ (2 * d + 2) := by
              rw [mul_pow, mul_pow, ← pow_mul]
              have : (d + 1) * 2 = 2 * d + 2 := by omega
              rw [this]; ring
            omega
          unfold PolyBound
          have h1 : 1 ≤ (x.length + 2) ^ (2 * d + 2) := Nat.one_le_pow _ _ (by omega)
          nlinarith
        cases hidx : indexOfWord x (sliceL x.length) with
        | none => exact hxi 0 (by omega)
        | some i =>
            have h1 := (indexOfWord_some hidx).1
            have h2 := hslice_len x.length
            exact hxi i (by omega)
      let cntFn : Word → ℕ := fun x =>
        match indexOfWord x (sliceL x.length) with
        | some i => Nat.pair x.length i + 1
        | none => Nat.pair x.length 0 + 1
      have hInit : InFP (fun x => pairWord x ([] : Word)) := inFP_pair inFP_id (inFP_const [])
      have hCntOnPair : InFP (fun z => natToBin (cntFn (evalPrim .fst z))) :=
        inFP_of_eq (inFP_comp inFP_fst hPairVal) fun z => by
          simp only [cntFn]
          cases indexOfWord (evalPrim .fst z) (sliceL (evalPrim .fst z).length) <;> rfl
      have hCntPairB : ∀ z, cntFn (evalPrim .fst z) ≤
          PolyBound (4 * (c + 2) ^ 2 + 4) (2 * d + 2) z.length := fun z =>
        le_trans (hCnt _) (polyBound_mono_n (evalPrim_fst_len_le z))
      let stepU : Word → Word := fun z => pairWord (evalPrim .fst z) (true :: evalPrim .snd z)
      have hStepU : InFP stepU :=
        inFP_of_eq (inFP_pair inFP_fst (inFP_comp inFP_snd inFP_consTrue)) (fun _ => rfl)
      have hIterEq : ∀ k a b, stepU^[k] (pairWord a b) = pairWord a (unary k ++ b) := by
        intro k
        induction k with
        | zero => intro a b; simp [unary]
        | succ k ih =>
            intro a b
            rw [Function.iterate_succ_apply', ih]
            simp [stepU, evalPrim, unary, List.replicate_succ]
      have hSizeU : ∀ z i, i < cntFn (evalPrim .fst z) →
          (stepU^[i] z).length ≤ PolyBound (8 * (c + 2) ^ 2 + 12) (2 * d + 2) z.length := by
        intro z i hi
        have hstep_len : ∀ k w, (stepU^[k] w).length ≤ 3 * w.length + k + 4 := by
          intro k
          induction k with
          | zero => intro w; simp; omega
          | succ k ih =>
              intro w
              rw [Function.iterate_succ_apply']
              cases k with
              | zero =>
                  simp only [Function.iterate_zero_apply, stepU, pairWord_length, List.length_cons]
                  have := evalPrim_fst_len_le w
                  have := evalPrim_snd_len_le w
                  omega
              | succ k' =>
                  have hform : ∃ a b, stepU^[k' + 1] w = pairWord a b := by
                    rw [Function.iterate_succ_apply']; exact ⟨_, _, rfl⟩
                  rcases hform with ⟨a, b, hab⟩
                  have hprev := ih w
                  rw [hab] at hprev ⊢
                  simp only [stepU, evalPrim_fst_pair, evalPrim_snd_pair, pairWord_length,
                    List.length_cons] at hprev ⊢
                  omega
        have h1 := hstep_len i z
        have h2 := hCntPairB z
        have hp1 : z.length + 2 ≤ (z.length + 2) ^ (2 * d + 2) := by
          simpa using Nat.pow_le_pow_right (by omega : 0 < z.length + 2) (by omega : 1 ≤ 2 * d + 2)
        have hp2 : 1 ≤ (z.length + 2) ^ (2 * d + 2) := Nat.one_le_pow _ _ (by omega)
        unfold PolyBound at h2 ⊢
        nlinarith
      have hRun := inFP_iter (cnt := fun z => cntFn (evalPrim .fst z)) hCntOnPair hCntPairB
        hStepU hSizeU
      refine inFP_of_eq (inFP_comp (inFP_comp hInit hRun) inFP_snd) fun x => ?_
      simp only [evalPrim, unpairWord_pairWord, hIterEq, List.append_nil, cntFn]
      cases indexOfWord x (sliceL x.length) <;> rfl
    have hF := inFP_if hIdxOpt hUnBranch inFP_consFalse
    refine inFP_of_eq hF fun x => ?_
    simp only [f]
    cases indexOfWord x (sliceL x.length) <;> simp [optWord, evalPrim]
  have hg_inFP : InFP g := by
    have hNth : InFP (fun y =>
        ((sliceL (Nat.unpair (y.length - 1)).1)[(Nat.unpair (y.length - 1)).2]?).getD []) := by
      have h1 := inFP_comp (inFP_pair (inFP_comp hUn hPrintUnary) hI) inFP_listNth
      refine inFP_of_eq (inFP_comp h1 inFP_tail) fun y => ?_
      simp only [evalPrim, unpairWord_pairWord, unary_length, decodeList_encodeList,
        binToNat_natToBin]
      cases (sliceL (Nat.unpair (y.length - 1)).1)[(Nat.unpair (y.length - 1)).2]? <;>
        simp [optWord]
    have hG := inFP_if inFP_isNil (inFP_const [])
      (inFP_if inFP_headBit (inFP_if inFP_isAllTrue hNth (inFP_const [])) inFP_tail)
    refine inFP_of_eq hG fun y => ?_
    cases y with
    | nil => simp [g, evalPrim, boolWord]
    | cons b bs =>
        cases b with
        | false => simp [g, evalPrim, boolWord]
        | true =>
            simp only [g, evalPrim, List.isEmpty_cons, boolWord, List.isEmpty_nil, ↓reduceIte,
              List.all_cons, id_eq, Bool.true_and, List.length_cons, Nat.add_sub_cancel]
            by_cases hall : bs.all id = true
            · simp [hall]
            · have hf : bs.all id = false := Bool.eq_false_iff.mpr hall; simp [hf]
  have hgf : ∀ x, g (f x) = x := by
    intro x
    unfold f
    cases hidx : indexOfWord x (sliceL x.length) with
    | none => rfl
    | some i =>
        obtain ⟨_, hget⟩ := indexOfWord_some hidx
        simp only [unary, List.replicate_succ, g]
        have hall : (List.replicate (Nat.pair x.length i) true).all id = true := unary_all_id _
        simp only [hall, ↓reduceIte, List.length_replicate, Nat.unpair_pair, hget, Option.getD_some]
  have hhon : ∀ x, x.length ≤ PolyBound 0 1 (f x).length := by
    intro x
    unfold f
    cases hidx : indexOfWord x (sliceL x.length) with
    | none => simp [PolyBound]; omega
    | some i =>
        have hle : x.length ≤ Nat.pair x.length i := Nat.left_le_pair x.length i
        simp [PolyBound, unary_length]; omega
  have hred : ∀ x, S x ↔ T (f x) := by
    intro x
    unfold f T tallyOfList
    cases hidx : indexOfWord x (sliceL x.length) with
    | none =>
        constructor
        · intro hSx
          have hmem : x ∈ sliceL x.length := (hslice_mem x.length x).2 ⟨rfl, hSx⟩
          obtain ⟨i, _, hi, _⟩ := indexOfWord_of_mem hmem
          rw [hidx] at hi; cases hi
        · rintro ⟨n, i, heq, _⟩
          simp [unary, List.replicate_succ] at heq
    | some i =>
        obtain ⟨hilt, hget⟩ := indexOfWord_some hidx
        have hmem : x ∈ sliceL x.length := List.mem_of_getElem? hget
        have hSx : S x := ((hslice_mem x.length x).1 hmem).2
        exact ⟨fun _ => ⟨x.length, i, rfl, hilt⟩, fun _ => hSx⟩
  exact ⟨T, tallyOfList_isTally sliceL, hTinP, f, g, 0, 1, hf_inFP, hg_inFP,
    fun x₁ x₂ hx => by rw [← hgf x₁, ← hgf x₂, hx], hhon, hgf, hred⟩

/-- **Reverse direction of `P`-invertible `1-1` tally reduction:**
any language with a `P`-invertible `1-1` reduction to a tally language `T ∈ P` is `P`-printable. -/
theorem pInvertibleOneOneRed_tally_implies_pPrintable {S T : Lang}
    (hT : IsTally T) (hTinP : InP T) (hRed : PInvertibleOneOneRed S T) :
    IsPPrintable S := by
  classical
  rcases hRed with ⟨f, g, _, _, hfFP, hgFP, _, _, hgf, hmem⟩
  obtain ⟨cf, df, hflen⟩ := inFP_output_len_le hfFP
  obtain ⟨decT, hdecTFP, hdecTIff⟩ := (inP_iff_inFP_bool T).1 hTinP
  -- On `unary n`, iterate `m = 0 .. PolyBound cf df n` testing `T (unary m)`:
  -- if true, compute `w = g (unary m)`; if `w.length ≤ n` and `f w = unary m`, insert `w`.
  let Mbound : ℕ → ℕ := fun n => PolyBound cf df n + 1
  let stepAcc : ℕ → ℕ → List Word → List Word := fun n m acc =>
    if decT (unary m) then
      let w := g (unary m)
      if w.length ≤ n ∧ f w = unary m then insertSortedDedup w acc else acc
    else acc
  let runList : ℕ → ℕ → List Word := fun n =>
    Nat.rec (motive := fun _ => List Word) [] (fun m acc => stepAcc n m acc)
  have hrun_zero : ∀ n, runList n 0 = [] := fun _ => rfl
  have hrun_succ : ∀ n k, runList n (k + 1) = stepAcc n k (runList n k) := fun _ _ => rfl
  have hrun_pw : ∀ n k, (runList n k).Pairwise (fun a b => wordLt a b = true) := by
    intro n k
    induction k with
    | zero => simp [hrun_zero]
    | succ k ih =>
        rw [hrun_succ]; simp only [stepAcc]
        split_ifs
        · exact pairwise_wordLt_insertSortedDedup _ ih
        · exact ih
        · exact ih
  have hrun_len : ∀ n k, (runList n k).length ≤ k := by
    intro n k
    induction k with
    | zero => simp [hrun_zero]
    | succ k ih =>
        rw [hrun_succ]; simp only [stepAcc]
        split_ifs
        · have := insertSortedDedup_length_le (g (unary k)) (runList n k); omega
        · omega
        · omega
  have hrun_mem : ∀ n k w, w ∈ runList n k ↔
      w.length ≤ n ∧ S w ∧ (f w).length < k := by
    intro n k w
    induction k with
    | zero => simp [hrun_zero]
    | succ k ih =>
        rw [hrun_succ]; simp only [stepAcc]
        by_cases hTk : decT (unary k) = true
        · simp only [hTk, ↓reduceIte]
          have hTk' : T (unary k) := (hdecTIff _).1 hTk
          by_cases hcond : (g (unary k)).length ≤ n ∧ f (g (unary k)) = unary k
          · simp only [hcond.1, hcond.2, and_self, ↓reduceIte, mem_insertSortedDedup, ih]
            constructor
            · rintro (rfl | ⟨hl, hs, hfl⟩)
              · exact ⟨hcond.1, (hmem _).2 (hcond.2.symm ▸ hTk'), by rw [hcond.2, unary_length]; omega⟩
              · exact ⟨hl, hs, by omega⟩
            · rintro ⟨hl, hs, hfl⟩
              by_cases hlt : (f w).length < k
              · exact Or.inr ⟨hl, hs, hlt⟩
              · have heqlen : (f w).length = k := by omega
                have hTfw : T (f w) := (hmem w).1 hs
                obtain ⟨m, hm⟩ := hT (f w) hTfw
                have hmk : m = k := by
                  have := congrArg List.length hm
                  simp only [unary_length] at this; omega
                subst hmk
                left
                rw [← hm, hgf w]
          · simp only [hcond, ↓reduceIte, ih]
            constructor
            · rintro ⟨hl, hs, hfl⟩; exact ⟨hl, hs, by omega⟩
            · rintro ⟨hl, hs, hfl⟩
              refine ⟨hl, hs, ?_⟩
              by_contra hge
              have heqlen : (f w).length = k := by omega
              obtain ⟨m, hm⟩ := hT (f w) ((hmem w).1 hs)
              have hmk : m = k := by
                have := congrArg List.length hm
                simp only [unary_length] at this; omega
              subst hmk
              have hgw : g (unary m) = w := by rw [← hm, hgf w]
              exact hcond ⟨hgw.symm ▸ hl, by rw [hgw, hm]⟩
        · have hTkf : decT (unary k) = false := Bool.eq_false_iff.mpr hTk
          simp only [hTkf, Bool.false_eq_true, ↓reduceIte, ih]
          constructor
          · rintro ⟨hl, hs, hfl⟩; exact ⟨hl, hs, by omega⟩
          · rintro ⟨hl, hs, hfl⟩
            refine ⟨hl, hs, ?_⟩
            by_contra hge
            have heqlen : (f w).length = k := by omega
            obtain ⟨m, hm⟩ := hT (f w) ((hmem w).1 hs)
            have hmk : m = k := by
              have := congrArg List.length hm
              simp only [unary_length] at this; omega
            subst hmk
            have hTm : T (unary m) := hm ▸ (hmem w).1 hs
            exact Bool.false_ne_true (hTkf ▸ (hdecTIff _).2 hTm)
  -- Express the printer `unary n ↦ encodeList (runList n (Mbound n))` as an `InFP` function!
  -- State: `pairWord (pairWord (unary m) (encodeList acc)) (natToBin n)`
  let stepSt : Word → Word := fun st =>
    let lm := evalPrim .fst st
    let u := evalPrim .fst lm
    let accW := evalPrim .snd lm
    let nB := evalPrim .snd st
    let newAcc :=
      if (boolWord (decT u)).isEmpty then accW
      else
        let w := g u
        if (boolWord (decide (w.length ≤ binToNat nB))).isEmpty then accW
        else if (boolWord (f w == u)).isEmpty then accW
        else encodeList (insertSortedDedup w (decodeList accW))
    pairWord (pairWord (true :: u) newAcc) nB
  have hStepStFP : InFP stepSt := by
    have hU : InFP (fun st => evalPrim .fst (evalPrim .fst st)) := inFP_comp inFP_fst inFP_fst
    have hAcc : InFP (fun st => evalPrim .snd (evalPrim .fst st)) := inFP_comp inFP_fst inFP_snd
    have hNB : InFP (fun st => evalPrim .snd st) := inFP_snd
    have hDec : InFP (fun st => boolWord (decT (evalPrim .fst (evalPrim .fst st)))) :=
      inFP_comp hU hdecTFP
    have hW : InFP (fun st => g (evalPrim .fst (evalPrim .fst st))) := inFP_comp hU hgFP
    have hLenOk : InFP (fun st =>
        boolWord (decide ((g (evalPrim .fst (evalPrim .fst st))).length ≤
          binToNat (evalPrim .snd st)))) :=
      inFP_of_eq (inFP_comp (inFP_pair (inFP_comp hW inFP_lenBin) hNB) inFP_natLe)
        (fun st => by simp only [evalPrim_natLe, evalPrim_lenBin, binToNat_natToBin])
    have hEqOk : InFP (fun st =>
        boolWord (f (g (evalPrim .fst (evalPrim .fst st))) == evalPrim .fst (evalPrim .fst st))) :=
      inFP_of_eq (inFP_comp (inFP_pair (inFP_comp hW hfFP) hU) inFP_eqPair)
        (fun st => by simp only [evalPrim_eqPair])
    have hIns : InFP (fun st =>
        encodeList (insertSortedDedup (g (evalPrim .fst (evalPrim .fst st)))
          (decodeList (evalPrim .snd (evalPrim .fst st))))) :=
      inFP_of_eq (inFP_comp (inFP_pair hW hAcc) inFP_listInsert)
        (fun st => by simp only [evalPrim_listInsert])
    have hNewAcc := inFP_if hDec (inFP_if hLenOk (inFP_if hEqOk hIns hAcc) hAcc) hAcc
    exact inFP_pair (inFP_pair (inFP_comp hU inFP_consTrue) hNewAcc) hNB
  have hStepSt_eq : ∀ n m,
      stepSt^[m] (pairWord (pairWord ([] : Word) (encodeList [])) (natToBin n)) =
        pairWord (pairWord (unary m) (encodeList (runList n m))) (natToBin n) := by
    intro n m
    induction m with
    | zero => simp [hrun_zero, unary]
    | succ m ih =>
        rw [Function.iterate_succ_apply', ih, hrun_succ]
        simp only [stepSt, evalPrim_fst_pair, evalPrim_snd_pair, binToNat_natToBin,
          decodeList_encodeList, unary, List.replicate_succ, stepAcc]
        by_cases hdt : decT (List.replicate m true) = true
        · simp only [hdt, boolWord, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
          by_cases hl : (g (List.replicate m true)).length ≤ n
          · simp only [hl, decide_true, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, true_and]
            by_cases he : f (g (List.replicate m true)) = List.replicate m true
            · simp [he]
            · have hne : (f (g (List.replicate m true)) == List.replicate m true) = false :=
                beq_false_of_ne he
              simp [he, hne]
          · simp [hl]
        · have hdtf : decT (List.replicate m true) = false := Bool.eq_false_iff.mpr hdt
          simp [hdtf, boolWord]
  -- Initializer + `inFP_iter_on` for `Mbound n` steps
  let initFn : Word → Word := fun x =>
    pairWord (pairWord ([] : Word) (encodeList [])) (natToBin x.length)
  have hInitFP : InFP initFn :=
    inFP_pair (inFP_pair (inFP_const []) (inFP_const (encodeList []))) inFP_lenBin
  let cntSt : Word → ℕ := fun st => Mbound (binToNat (evalPrim .snd st))
  have hCntStFP : InFP (fun st => natToBin (cntSt st)) :=
    inFP_of_eq (inFP_comp (inFP_comp inFP_snd (inFP_polyBound cf df)) inFP_natSucc)
      (fun st => by simp [evalPrim, cntSt, Mbound])
  have hCntB : ∀ x, cntSt (initFn x) ≤ PolyBound (cf + 2) df x.length := by
    intro x
    simp only [cntSt, initFn, evalPrim, unpairWord_pairWord, binToNat_natToBin, Mbound, PolyBound]
    have h1 : 1 ≤ (x.length + 2) ^ df := Nat.one_le_pow _ _ (by omega)
    nlinarith
  have hSizeB : ∀ x i, i < cntSt (initFn x) →
      (stepSt^[i] (initFn x)).length ≤
        PolyBound (8 * (cf + 3)) (df + 2) x.length := by
    intro x i hi
    have hi' : i ≤ PolyBound cf df x.length := by
      simp only [cntSt, initFn, evalPrim, unpairWord_pairWord, binToNat_natToBin, Mbound] at hi
      omega
    have hst : stepSt^[i] (initFn x) =
        pairWord (pairWord (unary i) (encodeList (runList x.length i))) (natToBin x.length) :=
      hStepSt_eq x.length i
    rw [hst]
    have hall : ∀ w ∈ runList x.length i, w.length ≤ x.length := fun w hw =>
      ((hrun_mem x.length i w).1 hw).1
    have hElen : (encodeList (runList x.length i)).length ≤
        PolyBound cf df x.length * (2 * x.length + 2) := by
      calc (encodeList (runList x.length i)).length
          ≤ (runList x.length i).length * (2 * x.length + 2) := encodeList_length_le_of_all hall
        _ ≤ i * (2 * x.length + 2) := Nat.mul_le_mul_right _ (hrun_len x.length i)
        _ ≤ PolyBound cf df x.length * (2 * x.length + 2) := Nat.mul_le_mul_right _ hi'
    have hnn : (natToBin x.length).length ≤ x.length := natToBin_length_le_self x.length
    have hprod : PolyBound cf df x.length * (2 * x.length + 2) ≤
        2 * (cf + 1) * (x.length + 2) ^ (df + 1) := by
      unfold PolyBound
      have h2x : 2 * x.length + 2 ≤ 2 * (x.length + 2) := by omega
      calc (cf + 1) * (x.length + 2) ^ df * (2 * x.length + 2)
          ≤ (cf + 1) * (x.length + 2) ^ df * (2 * (x.length + 2)) := Nat.mul_le_mul_left _ h2x
        _ = 2 * (cf + 1) * ((x.length + 2) ^ df * (x.length + 2)) := by ring
        _ = 2 * (cf + 1) * (x.length + 2) ^ (df + 1) := by rw [pow_succ]
    have hElen' : (encodeList (runList x.length i)).length ≤
        2 * (cf + 1) * (x.length + 2) ^ (df + 1) := le_trans hElen hprod
    have hp1 : (x.length + 2) ^ df ≤ (x.length + 2) ^ (df + 2) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hp2 : (x.length + 2) ^ (df + 1) ≤ (x.length + 2) ^ (df + 2) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hp3 : x.length + 2 ≤ (x.length + 2) ^ (df + 2) := by
      simpa using Nat.pow_le_pow_right (by omega : 0 < x.length + 2) (by omega : 1 ≤ df + 2)
    have hp4 : 1 ≤ (x.length + 2) ^ (df + 2) := Nat.one_le_pow _ _ (by omega)
    have h1' : (cf + 1) * (x.length + 2) ^ df ≤ (cf + 1) * (x.length + 2) ^ (df + 2) :=
      Nat.mul_le_mul_left _ hp1
    have h2' : 2 * (cf + 1) * (x.length + 2) ^ (df + 1) ≤
        2 * (cf + 1) * (x.length + 2) ^ (df + 2) := Nat.mul_le_mul_left _ hp2
    simp only [pairWord_length, unary_length, PolyBound] at hi' hElen' ⊢
    nlinarith
  have hIterFP : InFP (fun x => stepSt^[cntSt (initFn x)] (initFn x)) :=
    inFP_iter_on hInitFP hCntStFP hCntB hStepStFP hSizeB
  have hPrintFP : InFP (fun x => encodeList (runList x.length (Mbound x.length))) := by
    refine inFP_of_eq (inFP_comp (inFP_comp hIterFP inFP_fst) inFP_snd) fun x => ?_
    have hcntEq : cntSt (initFn x) = Mbound x.length := by
      simp [cntSt, initFn, evalPrim]
    rw [hcntEq]
    dsimp only [initFn]
    rw [hStepSt_eq]
    simp [evalPrim]
  rcases hPrintFP with ⟨pPr, cPr, dPr, hpPr⟩
  refine ⟨pPr, cPr, dPr, fun n => ?_⟩
  refine ⟨runList n (Mbound n), hrun_pw n (Mbound n), ?_, ?_⟩
  · intro w
    rw [hrun_mem n (Mbound n) w]
    constructor
    · rintro ⟨hl, hs, _⟩; exact ⟨hl, hs⟩
    · rintro ⟨hl, hs⟩
      refine ⟨hl, hs, ?_⟩
      have h1 := hflen w
      have h2 := polyBound_mono_n (c := cf) (d := df) hl
      simp only [Mbound]; omega
  · simpa [unary_length] using hpPr (unary n)

/-- Pure ancestor-parity step for the effective Cantor–Bernstein construction.
Starting from `(parity = 0, cur = x, stopped = false)` on the `Sᶜ` side, alternates
`h₂Inv` (even parity) and `h₁Inv` (odd parity) until a root is reached. -/
def cbStep (h₂Inv h₁Inv : Word → Option Word) : Bool × Word × Bool → Bool × Word × Bool
  | (par, cur, true) => (par, cur, true)
  | (false, cur, false) =>
      match h₂Inv cur with
      | some y => (true, y, false)
      | none => (false, cur, true)
  | (true, cur, false) =>
      match h₁Inv cur with
      | some x => (false, x, false)
      | none => (true, cur, true)

/-- Monotonicity / termination invariant of `cbStep`: once `stopped = true` the state freezes,
and while `stopped = false` each step strictly decreases `cur.length`. -/
theorem cbStep_terminates {h₂Inv h₁Inv : Word → Option Word}
    (hdec₂ : ∀ x y, h₂Inv x = some y → y.length < x.length)
    (hdec₁ : ∀ y x, h₁Inv y = some x → x.length < y.length) :
    ∀ (k : ℕ) (par : Bool) (cur : Word),
      cur.length < k → ((cbStep h₂Inv h₁Inv)^[k] (par, cur, false)).2.2 = true ∧
      ∀ m ≥ k, (cbStep h₂Inv h₁Inv)^[m] (par, cur, false) =
        (cbStep h₂Inv h₁Inv)^[k] (par, cur, false) := by
  have hfreeze : ∀ m p w, (cbStep h₂Inv h₁Inv)^[m] (p, w, true) = (p, w, true) := by
    intro m; induction m with
    | zero => intro _ _; rfl
    | succ m ih => intro p w; rw [Function.iterate_succ_apply, cbStep, ih]
  intro k
  induction k with
  | zero => intro _ _ h; omega
  | succ k ih =>
      intro par cur hlt
      cases par with
      | false =>
          cases h2 : h₂Inv cur with
          | none =>
              have hs : cbStep h₂Inv h₁Inv (false, cur, false) = (false, cur, true) := by simp [cbStep, h2]
              rw [Function.iterate_succ_apply, hs, hfreeze]
              refine ⟨rfl, fun m hm => ?_⟩
              cases m with | zero => omega | succ m' => rw [Function.iterate_succ_apply, hs, hfreeze]
          | some y =>
              have hs : cbStep h₂Inv h₁Inv (false, cur, false) = (true, y, false) := by simp [cbStep, h2]
              obtain ⟨hterm, hstab⟩ := ih true y (by have := hdec₂ cur y h2; omega)
              rw [Function.iterate_succ_apply, hs]
              refine ⟨hterm, fun m hm => ?_⟩
              cases m with | zero => omega | succ m' => rw [Function.iterate_succ_apply, hs]; exact hstab m' (by omega)
      | true =>
          cases h1 : h₁Inv cur with
          | none =>
              have hs : cbStep h₂Inv h₁Inv (true, cur, false) = (true, cur, true) := by simp [cbStep, h1]
              rw [Function.iterate_succ_apply, hs, hfreeze]
              refine ⟨rfl, fun m hm => ?_⟩
              cases m with | zero => omega | succ m' => rw [Function.iterate_succ_apply, hs, hfreeze]
          | some x =>
              have hs : cbStep h₂Inv h₁Inv (true, cur, false) = (false, x, false) := by simp [cbStep, h1]
              obtain ⟨hterm, hstab⟩ := ih false x (by have := hdec₁ cur x h1; omega)
              rw [Function.iterate_succ_apply, hs]
              refine ⟨hterm, fun m hm => ?_⟩
              cases m with | zero => omega | succ m' => rw [Function.iterate_succ_apply, hs]; exact hstab m' (by omega)

/-- Word length never increases along `cbStep` iterations. -/
theorem cbStep_len_le {h₂Inv h₁Inv : Word → Option Word}
    (hdec₂ : ∀ x y, h₂Inv x = some y → y.length < x.length)
    (hdec₁ : ∀ y x, h₁Inv y = some x → x.length < y.length) :
    ∀ k st, ((cbStep h₂Inv h₁Inv)^[k] st).2.1.length ≤ st.2.1.length := by
  intro k; induction k with
  | zero => intro _; exact le_refl _
  | succ k ih =>
      intro ⟨par, cur, stop⟩
      rw [Function.iterate_succ_apply]
      refine le_trans (ih _) ?_
      cases stop with
      | true => exact le_refl _
      | false =>
          cases par with
          | false =>
              cases h2 : h₂Inv cur with
              | none => simp [cbStep, h2]
              | some y => simp [cbStep, h2]; exact le_of_lt (hdec₂ cur y h2)
          | true =>
              cases h1 : h₁Inv cur with
              | none => simp [cbStep, h1]
              | some x => simp [cbStep, h1]; exact le_of_lt (hdec₁ cur x h1)

/-- **General Effective Cantor–Bernstein `P`-Isomorphism Theorem:**
Given `S, T ∈ P`, a `P`-computable bijection `S ≃ T` with `P`-computable inverse, and strictly
length-increasing `P`-computable injections `h₁ : Sᶜ → Tᶜ` and `h₂ : Tᶜ → Sᶜ` with `P`-computable
partial inverses, `S` and `T` are `P`-isomorphic (`PIsomorphic S T`). -/
theorem cantorBernstein_pIsomorphic {S T : Lang}
    (hSP : InP S) (hTP : InP T)
    {fS gT h₁ h₂ : Word → Word} {h₁Inv h₂Inv : Word → Option Word}
    (hfS : InFP fS) (hgT : InFP gT)
    (hST_bij : (∀ x, S x → T (fS x) ∧ gT (fS x) = x) ∧
               (∀ y, T y → S (gT y) ∧ fS (gT y) = y))
    (hh₁ : InFP h₁) (hh₂ : InFP h₂)
    (hh₁Inv : InFP (fun y => optWord (h₁Inv y)))
    (hh₂Inv : InFP (fun x => optWord (h₂Inv x)))
    (hh₁_spec : (∀ x, ¬ S x → ¬ T (h₁ x) ∧ x.length < (h₁ x).length ∧ h₁Inv (h₁ x) = some x) ∧
                (∀ y x, h₁Inv y = some x → ¬ S x ∧ h₁ x = y))
    (hh₂_spec : (∀ y, ¬ T y → ¬ S (h₂ y) ∧ y.length < (h₂ y).length ∧ h₂Inv (h₂ y) = some y) ∧
                (∀ x y, h₂Inv x = some y → ¬ T y ∧ h₂ y = x)) :
    PIsomorphic S T := by
  classical
  obtain ⟨decS, hdecSFP, hdecSIff⟩ := (inP_iff_inFP_bool S).1 hSP
  obtain ⟨decT, hdecTFP, hdecTIff⟩ := (inP_iff_inFP_bool T).1 hTP
  have hdec₂ : ∀ x y, h₂Inv x = some y → y.length < x.length := fun x y h => by
    obtain ⟨hny, heq⟩ := hh₂_spec.2 x y h
    rw [← heq]
    exact (hh₂_spec.1 y hny).2.1
  have hdec₁ : ∀ y x, h₁Inv y = some x → x.length < y.length := fun y x h => by
    obtain ⟨hnx, heq⟩ := hh₁_spec.2 y x h
    rw [← heq]
    exact (hh₁_spec.1 x hnx).2.1
  -- Parity functions on `Sᶜ` (`parS x`) and `Tᶜ` (`parT y`)
  -- `parS x = true` means ancestor chain starting at `(false, x, false)` ends at `par = true`
  -- (root in `Tᶜ`, so `x ∈ Im(h₂)` and `φ x = h₂Inv x`).
  -- `parT y = true` means ancestor chain starting at `(true, y, false)` ends at `par = false`
  -- (root in `Sᶜ`, so `y ∈ Im(h₁)` and `ψ y = h₁Inv y`).
  let parS : Word → Bool := fun x =>
    ((cbStep h₂Inv h₁Inv)^[x.length + 1] (false, x, false)).1
  let parT : Word → Bool := fun y =>
    !((cbStep h₂Inv h₁Inv)^[y.length + 1] (true, y, false)).1
  have hparS_of_h₂ : ∀ y, ¬ T y → parS (h₂ y) = !parT y := by
    intro y hny
    have hstep1 : cbStep h₂Inv h₁Inv (false, h₂ y, false) = (true, y, false) := by
      simp [cbStep, (hh₂_spec.1 y hny).2.2]
    simp only [parS, parT, Bool.not_not]
    rw [Function.iterate_succ_apply, hstep1,
      (cbStep_terminates hdec₂ hdec₁ (y.length + 1) true y (by omega)).2 (h₂ y).length
        (by have := (hh₂_spec.1 y hny).2.1; omega)]
  have hparT_of_h₁ : ∀ x, ¬ S x → parT (h₁ x) = !parS x := by
    intro x hnx
    have hstep1 : cbStep h₂Inv h₁Inv (true, h₁ x, false) = (false, x, false) := by
      simp [cbStep, (hh₁_spec.1 x hnx).2.2]
    simp only [parS, parT]
    rw [Function.iterate_succ_apply, hstep1,
      (cbStep_terminates hdec₂ hdec₁ (x.length + 1) false x (by omega)).2 (h₁ x).length
        (by have := (hh₁_spec.1 x hnx).2.1; omega)]
  have hfreeze : ∀ m p w, (cbStep h₂Inv h₁Inv)^[m] (p, w, true) = (p, w, true) := by
    intro m; induction m with
    | zero => intro _ _; rfl
    | succ m ih => intro p w; rw [Function.iterate_succ_apply, cbStep, ih]
  have hparS_true_some : ∀ x, parS x = true → ∃ y, h₂Inv x = some y := by
    intro x hp; cases h2 : h₂Inv x with | some y => exact ⟨y, rfl⟩ | none =>
      simp only [parS] at hp
      rw [Function.iterate_succ_apply,
        show cbStep h₂Inv h₁Inv (false, x, false) = (false, x, true) by simp [cbStep, h2],
        hfreeze] at hp; simp at hp
  have hparT_true_some : ∀ y, parT y = true → ∃ x, h₁Inv y = some x := by
    intro y hp
    cases h1 : h₁Inv y with
    | some x => exact ⟨x, rfl⟩
    | none =>
        simp only [parT] at hp
        rw [Function.iterate_succ_apply, show cbStep h₂Inv h₁Inv (true, y, false) = (true, y, true)
          by simp [cbStep, h1], hfreeze] at hp; simp at hp
  -- Define `φ` and `ψ`
  let φ : Word → Word := fun x =>
    if decS x then fS x
    else if parS x then (h₂Inv x).getD []
    else h₁ x
  let ψ : Word → Word := fun y =>
    if decT y then gT y
    else if parT y then (h₁Inv y).getD []
    else h₂ y
  -- Verify `S x ↔ T (φ x)` and bijectivity `ψ (φ x) = x`, `φ (ψ y) = y`
  have hmem : ∀ x, S x ↔ T (φ x) := by
    intro x
    unfold φ
    by_cases hSx : S x
    · have hd : decS x = true := (hdecSIff x).2 hSx
      simp only [hd, ↓reduceIte]
      exact ⟨fun _ => (hST_bij.1 x hSx).1, fun _ => hSx⟩
    · have hd : decS x = false := Bool.eq_false_iff.mpr (mt (hdecSIff x).1 hSx)
      simp only [hd, Bool.false_eq_true, ↓reduceIte]
      cases hp : parS x with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact ⟨fun h => False.elim (hSx h), fun hT => False.elim ((hh₁_spec.1 x hSx).1 hT)⟩
      | true =>
          simp only [↓reduceIte]
          obtain ⟨y, hy⟩ := hparS_true_some x hp
          rw [hy, Option.getD_some]
          exact ⟨fun h => False.elim (hSx h), fun hT => False.elim ((hh₂_spec.2 x y hy).1 hT)⟩
  have hψφ : ∀ x, ψ (φ x) = x := by
    intro x
    unfold φ ψ
    by_cases hSx : S x
    · have hdS : decS x = true := (hdecSIff x).2 hSx
      have hdT : decT (fS x) = true := (hdecTIff _).2 (hST_bij.1 x hSx).1
      simp only [hdS, hdT, ↓reduceIte]
      exact (hST_bij.1 x hSx).2
    · have hdS : decS x = false := Bool.eq_false_iff.mpr (mt (hdecSIff x).1 hSx)
      simp only [hdS, Bool.false_eq_true, ↓reduceIte]
      cases hp : parS x with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hnT : ¬ T (h₁ x) := (hh₁_spec.1 x hSx).1
          have hdT : decT (h₁ x) = false := Bool.eq_false_iff.mpr (mt (hdecTIff _).1 hnT)
          have hpT : parT (h₁ x) = true := by rw [hparT_of_h₁ x hSx, hp]; rfl
          simp only [hdT, Bool.false_eq_true, ↓reduceIte, hpT, (hh₁_spec.1 x hSx).2.2,
            Option.getD_some]
      | true =>
          simp only [↓reduceIte]
          obtain ⟨y, hy⟩ := hparS_true_some x hp
          obtain ⟨hnTy, h2y⟩ := hh₂_spec.2 x y hy
          rw [hy, Option.getD_some]
          have hdT : decT y = false := Bool.eq_false_iff.mpr (mt (hdecTIff y).1 hnTy)
          have hpT : parT y = false := by
            have := hparS_of_h₂ y hnTy
            rw [h2y, hp] at this
            cases hpy : parT y <;> simp [hpy] at this ⊢
          simp only [hdT, hpT, Bool.false_eq_true, ↓reduceIte, h2y]
  have hφψ : ∀ y, φ (ψ y) = y := by
    intro y
    unfold φ ψ
    by_cases hTy : T y
    · have hdT : decT y = true := (hdecTIff y).2 hTy
      have hdS : decS (gT y) = true := (hdecSIff _).2 (hST_bij.2 y hTy).1
      simp only [hdT, hdS, ↓reduceIte]
      exact (hST_bij.2 y hTy).2
    · have hdT : decT y = false := Bool.eq_false_iff.mpr (mt (hdecTIff y).1 hTy)
      simp only [hdT, Bool.false_eq_true, ↓reduceIte]
      cases hp : parT y with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hnS : ¬ S (h₂ y) := (hh₂_spec.1 y hTy).1
          have hdS : decS (h₂ y) = false := Bool.eq_false_iff.mpr (mt (hdecSIff _).1 hnS)
          have hpS : parS (h₂ y) = true := by rw [hparS_of_h₂ y hTy, hp]; rfl
          simp only [hdS, Bool.false_eq_true, ↓reduceIte, hpS, (hh₂_spec.1 y hTy).2.2,
            Option.getD_some]
      | true =>
          simp only [↓reduceIte]
          obtain ⟨x, hx⟩ := hparT_true_some y hp
          obtain ⟨hnSx, h1x⟩ := hh₁_spec.2 y x hx
          rw [hx, Option.getD_some]
          have hdS : decS x = false := Bool.eq_false_iff.mpr (mt (hdecSIff x).1 hnSx)
          have hpS : parS x = false := by
            have := hparT_of_h₁ x hnSx
            rw [h1x, hp] at this
            cases hpx : parS x <;> simp [hpx] at this ⊢
          simp only [hdS, hpS, Bool.false_eq_true, ↓reduceIte, h1x]
  -- Prove `parS` and `parT` lie in `FP` via `inFP_iter_on`!
  let encCB : Bool × Word × Bool → Word := fun s =>
    pairWord (pairWord (boolWord s.1) (boolWord s.2.2)) s.2.1
  let stepW : Word → Word := fun st =>
    let flags := evalPrim .fst st
    let parW := evalPrim .fst flags
    let stopW := evalPrim .snd flags
    let cur := evalPrim .snd st
    if !stopW.isEmpty then st
    else if parW.isEmpty then
      let o := optWord (h₂Inv cur)
      if o.isEmpty then pairWord (pairWord [] [true]) cur
      else pairWord (pairWord [true] []) o.tail
    else
      let o := optWord (h₁Inv cur)
      if o.isEmpty then pairWord (pairWord [true] [true]) cur
      else pairWord (pairWord [] []) o.tail
  have hStepW_eq : ∀ s, stepW (encCB s) = encCB (cbStep h₂Inv h₁Inv s) := by
    rintro ⟨par, cur, stop⟩
    cases stop with
    | true => simp [stepW, encCB, cbStep, evalPrim, boolWord]
    | false =>
        cases par with
        | false =>
            simp only [stepW, encCB, cbStep, evalPrim, unpairWord_pairWord, boolWord,
              List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            cases h₂Inv cur <;> simp [optWord]
        | true =>
            simp only [stepW, encCB, cbStep, evalPrim, unpairWord_pairWord, boolWord,
              List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, List.isEmpty_cons, ↓reduceIte]
            cases h₁Inv cur <;> simp [optWord]
  have hStepW_iter : ∀ k s, stepW^[k] (encCB s) = encCB ((cbStep h₂Inv h₁Inv)^[k] s) := by
    intro k
    induction k with
    | zero => intro s; rfl
    | succ k ih =>
        intro s
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hStepW_eq, ih]
  have hStepWFP : InFP stepW := by
    have hFlags := inFP_fst
    have hParW := inFP_comp hFlags inFP_fst
    have hStopW := inFP_comp hFlags inFP_snd
    have hCur := inFP_snd
    have hO2 := inFP_comp hCur hh₂Inv
    have hO1 := inFP_comp hCur hh₁Inv
    have hBrFalse := inFP_if hO2
      (inFP_pair (inFP_const (pairWord [true] [])) (inFP_comp hO2 inFP_tail))
      (inFP_pair (inFP_const (pairWord [] [true])) hCur)
    have hBrTrue := inFP_if hO1
      (inFP_pair (inFP_const (pairWord [] [])) (inFP_comp hO1 inFP_tail))
      (inFP_pair (inFP_const (pairWord [true] [true])) hCur)
    have hActive := inFP_if hParW hBrTrue hBrFalse
    have hAll := inFP_if hStopW inFP_id hActive
    refine inFP_of_eq hAll fun st => ?_
    simp only [stepW]
    cases hst : (evalPrim .snd (evalPrim .fst st)).isEmpty with
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
    | true =>
        simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        cases hpw : (evalPrim .fst (evalPrim .fst st)).isEmpty with
        | true =>
            simp only [↓reduceIte]
            cases ho : (optWord (h₂Inv (evalPrim .snd st))).isEmpty <;> simp [evalPrim]
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            cases ho : (optWord (h₁Inv (evalPrim .snd st))).isEmpty <;> simp [evalPrim]
  have hParFP : ∀ initPar : Bool,
      InFP (fun x => boolWord ((cbStep h₂Inv h₁Inv)^[x.length + 1] (initPar, x, false)).1) := by
    intro initPar
    let initFn : Word → Word := fun x => encCB (initPar, x, false)
    have hInitFP : InFP initFn :=
      inFP_pair (inFP_const (pairWord (boolWord initPar) (boolWord false))) inFP_id
    let cntFn : Word → ℕ := fun st => (evalPrim .snd st).length + 1
    have hCntFP : InFP (fun st => natToBin (cntFn st)) :=
      inFP_of_eq (inFP_comp (inFP_comp inFP_snd inFP_lenBin) inFP_natSucc)
        (fun st => by simp [evalPrim, cntFn])
    have hCntB : ∀ x, cntFn (initFn x) ≤ PolyBound 0 1 x.length := by
      intro x; simp [cntFn, initFn, encCB, evalPrim, PolyBound]
    have hSizeB : ∀ x i, i < cntFn (initFn x) →
        (stepW^[i] (initFn x)).length ≤ PolyBound 8 1 x.length := by
      intro x i _
      dsimp only [initFn]
      rw [hStepW_iter]
      have hle := cbStep_len_le hdec₂ hdec₁ i (initPar, x, false)
      have hb1 := boolWord_length_le ((cbStep h₂Inv h₁Inv)^[i] (initPar, x, false)).1
      have hb2 := boolWord_length_le ((cbStep h₂Inv h₁Inv)^[i] (initPar, x, false)).2.2
      simp only [encCB, pairWord_length, PolyBound, pow_one] at hle ⊢
      omega
    have hIter := inFP_iter_on hInitFP hCntFP hCntB hStepWFP hSizeB
    refine inFP_of_eq (inFP_comp (inFP_comp hIter inFP_fst) inFP_fst) fun x => ?_
    have hc : cntFn (initFn x) = x.length + 1 := by simp [cntFn, initFn, encCB, evalPrim]
    rw [hc]; dsimp only [initFn]; rw [hStepW_iter]; simp [encCB, evalPrim]
  have hparSFP : InFP (fun x => boolWord (parS x)) := hParFP false
  have hparTFP : InFP (fun y => boolWord (parT y)) := by
    refine inFP_of_eq (inFP_comp (hParFP true) inFP_isNil) fun y => ?_
    simp only [parT, evalPrim]
    cases ((cbStep h₂Inv h₁Inv)^[y.length + 1] (true, y, false)).1 <;> rfl
  have hφFP : InFP φ := by
    have hInv2 : InFP (fun x => (h₂Inv x).getD []) :=
      inFP_of_eq (inFP_comp hh₂Inv inFP_tail) fun x => by cases h₂Inv x <;> simp [optWord, evalPrim]
    refine inFP_of_eq (inFP_if hdecSFP hfS (inFP_if hparSFP hInv2 hh₁)) fun x => ?_
    simp only [φ]
    cases decS x with
    | true => simp [boolWord]
    | false =>
        simp only [boolWord, List.isEmpty_nil, ↓reduceIte]
        cases parS x <;> simp
  have hψFP : InFP ψ := by
    have hInv1 : InFP (fun y => (h₁Inv y).getD []) :=
      inFP_of_eq (inFP_comp hh₁Inv inFP_tail) fun y => by cases h₁Inv y <;> simp [optWord, evalPrim]
    refine inFP_of_eq (inFP_if hdecTFP hgT (inFP_if hparTFP hInv1 hh₂)) fun y => ?_
    simp only [ψ]
    cases decT y with
    | true => simp [boolWord]
    | false =>
        simp only [boolWord, List.isEmpty_nil, ↓reduceIte]
        cases parT y <;> simp
  exact ⟨φ, ψ, hφFP, hψFP, hψφ, hφψ, hmem⟩

/-- **Full `P`-Isomorphism Theorem for `P`-Printable Sets:**
every `P`-printable set `S` is `P`-isomorphic (`PIsomorphic S T`) to a tally set `T ∈ P`. -/
theorem pPrintable_implies_pIsomorphic_tally {S : Lang} (hP : IsPPrintable S) :
    ∃ T : Lang, IsTally T ∧ InP T ∧ PIsomorphic S T := by
  classical
  have hSP : InP S := pPrintable_implies_inP hP
  obtain ⟨decS, hdecSFP, hdecSIff⟩ := (inP_iff_inFP_bool S).1 hSP
  obtain ⟨cs, ds, hSparse⟩ := pPrintable_implies_isSparse hP
  obtain ⟨T, hT, hTinP, f, g, _, _, hfFP, hgFP, _, _, hgf, hred⟩ :=
    pPrintable_implies_pInvertibleOneOneRed_tally hP
  obtain ⟨decT, hdecTFP, hdecTIff⟩ := (inP_iff_inFP_bool T).1 hTinP
  -- Shifted image tally set `T'` so `S ≃ T'` via `fS`/`gT` and `false :: x ∉ T'`.
  let T' : Lang := fun y =>
    match y with
    | true :: u => T u ∧ S (g u) ∧ f (g u) = u
    | _ => False
  have hT'_tally : IsTally T' := by
    intro y hy
    cases y with
    | nil => exact False.elim hy
    | cons b u =>
        cases b with
        | false => exact False.elim hy
        | true => obtain ⟨m, rfl⟩ := hT u hy.1; exact ⟨m + 1, rfl⟩
  have hT'_inP : InP T' := by
    rw [inP_iff_inFP_bool]
    let decT' : Word → Bool := fun y =>
      match y with
      | true :: u => decT u && decS (g u) && (f (g u) == u)
      | _ => false
    refine ⟨decT', ?_, fun y => ?_⟩
    · have hU := inFP_tail
      have hGu := inFP_comp hU hgFP
      have hFgu := inFP_comp hGu hfFP
      have h1 := inFP_comp hU hdecTFP
      have h2 := inFP_comp hGu hdecSFP
      have h3 : InFP (fun y => boolWord (f (g y.tail) == y.tail)) :=
        inFP_of_eq (inFP_comp (inFP_pair hFgu hU) inFP_eqPair)
          (fun y => by simp only [evalPrim_eqPair]; rfl)
      have hAll := inFP_if inFP_headBit
        (inFP_if h1 (inFP_if h2 h3 (inFP_const [])) (inFP_const []))
        (inFP_const [])
      refine inFP_of_eq hAll fun y => ?_
      cases y with
      | nil => simp [decT', evalPrim, boolWord]
      | cons b u =>
          cases b with
          | false => simp [decT', evalPrim, boolWord]
          | true =>
              simp only [decT', evalPrim, List.tail_cons, List.isEmpty_cons, Bool.false_eq_true,
                ↓reduceIte]
              by_cases h1 : decT u = true <;> by_cases h2 : decS (g u) = true <;>
                by_cases h3 : (f (g u) == u) = true <;>
                simp [h1, h2, h3, boolWord]
    · cases y with
      | nil => simp [decT', T']
      | cons b u =>
          cases b with
          | false => simp [decT', T']
          | true =>
              simp only [decT', T', Bool.and_eq_true, beq_iff_eq, hdecTIff, hdecSIff]
              tauto
  let fS : Word → Word := fun x => true :: f x
  let gT : Word → Word := fun y => g y.tail
  have hfS_FP : InFP fS := inFP_comp hfFP inFP_consTrue
  have hgT_FP : InFP gT := inFP_comp inFP_tail hgFP
  have hST_bij : (∀ x, S x → T' (fS x) ∧ gT (fS x) = x) ∧
      (∀ y, T' y → S (gT y) ∧ fS (gT y) = y) := by
    constructor
    · intro x hSx
      exact ⟨⟨(hred x).1 hSx, by rw [hgf]; exact hSx, by rw [hgf]⟩, hgf x⟩
    · intro y hy
      cases y with
      | nil => exact False.elim hy
      | cons b u =>
          cases b with
          | false => exact False.elim hy
          | true => exact ⟨hy.2.1, by simp [fS, gT, hy.2.2]⟩
  let h₁ : Word → Word := fun x => false :: x
  let h₁Inv : Word → Option Word := fun y =>
    match y with
    | false :: x => if decS x then none else some x
    | _ => none
  have hh₁_FP : InFP h₁ := inFP_consFalse
  have hh₁Inv_FP : InFP (fun y => optWord (h₁Inv y)) := by
    have hBody := inFP_if (inFP_comp inFP_tail hdecSFP) (inFP_const [])
      (inFP_comp inFP_tail inFP_consTrue)
    have hNonNil := inFP_if inFP_headBit (inFP_const []) hBody
    have hAll := inFP_if inFP_isNil (inFP_const []) hNonNil
    refine inFP_of_eq hAll fun y => ?_
    cases y with
    | nil => simp [h₁Inv, optWord, evalPrim, boolWord]
    | cons b x =>
        cases b with
        | true => simp [h₁Inv, optWord, evalPrim, boolWord]
        | false =>
            simp only [h₁Inv, evalPrim, List.isEmpty_cons, boolWord, List.isEmpty_nil,
              List.tail_cons, ↓reduceIte]
            by_cases hdx : decS x = true
            · simp [hdx, optWord]
            · have hf : decS x = false := Bool.eq_false_iff.mpr hdx
              simp [hf, optWord]
  have hh₁_spec : (∀ x, ¬ S x → ¬ T' (h₁ x) ∧ x.length < (h₁ x).length ∧ h₁Inv (h₁ x) = some x) ∧
      (∀ y x, h₁Inv y = some x → ¬ S x ∧ h₁ x = y) := by
    constructor
    · intro x hnx
      have hd : decS x = false := Bool.eq_false_iff.mpr (mt (hdecSIff x).1 hnx)
      exact ⟨by simp [T', h₁], by simp [h₁], by simp [h₁, h₁Inv, hd]⟩
    · intro y x h
      cases y with
      | nil => simp [h₁Inv] at h
      | cons b u =>
          cases b with
          | true => simp [h₁Inv] at h
          | false =>
              simp only [h₁Inv] at h
              cases hd : decS u with
              | true => simp [hd] at h
              | false =>
                  simp only [hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
                  subst h
                  exact ⟨fun hS => Bool.false_ne_true (hd ▸ (hdecSIff u).2 hS), rfl⟩
  obtain ⟨C, hCpos, hCgt⟩ := exists_pad_const_exp_gt_poly cs ds
  let padTag : ℕ → ℕ → Word := fun len j =>
    natToBin j ++ List.replicate (len - (natToBin j).length) false
  let boundOf : ℕ → ℕ := fun m => PolyBound cs ds (2 * m + C) + 1
  let recLoop : Word → ℕ → ℕ × Bool := fun y =>
    Nat.rec (motive := fun _ => ℕ × Bool) (0, false) fun j acc =>
      if acc.2 then acc
      else if !decS (y ++ padTag (y.length + C) j) then (j, true)
      else (j + 1, false)
  have hrec_zero : ∀ y, recLoop y 0 = (0, false) := fun _ => rfl
  have hrec_succ : ∀ y k, recLoop y (k + 1) =
      if (recLoop y k).2 then recLoop y k
      else if !decS (y ++ padTag (y.length + C) k) then (k, true)
      else (k + 1, false) := fun _ _ => rfl
  let findTagIdx : Word → ℕ := fun y => (recLoop y (boundOf y.length)).1
  have hfindTag_spec : ∀ y,
      findTagIdx y < boundOf y.length ∧
      ¬ S (y ++ padTag (y.length + C) (findTagIdx y)) := by
    intro y
    have hex : ∃ j < boundOf y.length, ¬ S (y ++ padTag (y.length + C) j) := by
      by_contra hall
      push Not at hall
      obtain ⟨L, hLlen, hLmem⟩ := hSparse (2 * y.length + C)
      let fInj : Fin (boundOf y.length) → Word := fun j => y ++ padTag (y.length + C) j.1
      have hinj : Function.Injective fInj := by
        intro j₁ j₂ heq
        have htag : padTag (y.length + C) j₁.1 = padTag (y.length + C) j₂.1 :=
          List.append_cancel_left heq
        have hb := congrArg binToNat htag
        simp only [padTag, binToNat_append_replicate_false, binToNat_natToBin] at hb
        exact Fin.ext hb
      have hmemL : ∀ j : Fin (boundOf y.length), fInj j ∈ L.toFinset := by
        intro j
        rw [List.mem_toFinset]
        refine hLmem (fInj j) ?_ (hall j.1 j.2)
        have hjlt : j.1 < 2 ^ (y.length + C) := by
          have := hCgt y.length; have hj2 := j.2; simp only [boundOf] at hj2; omega
        have hlenj := natToBin_len_le_of_lt_two_pow hjlt
        simp only [fInj, padTag, List.length_append, List.length_replicate]; omega
      have hcard : boundOf y.length ≤ L.toFinset.card := by
        have h1 : (Finset.range (boundOf y.length)).card ≤ L.toFinset.card :=
          Finset.card_le_card_of_injOn (fun j => y ++ padTag (y.length + C) j)
            (fun j hj => hmemL ⟨j, Finset.mem_range.mp hj⟩)
            (fun a ha b hb heq => by
              have := hinj (a₁ := ⟨a, Finset.mem_range.mp ha⟩) (a₂ := ⟨b, Finset.mem_range.mp hb⟩) heq
              exact congrArg Fin.val this)
        simpa using h1
      have h2 := List.toFinset_card_le L
      simp only [boundOf] at hcard; omega
    have hinv : ∀ k, (recLoop y k).2 = true →
        (recLoop y k).1 < k ∧ ¬ S (y ++ padTag (y.length + C) (recLoop y k).1) := by
      intro k
      induction k with
      | zero => simp [hrec_zero]
      | succ k ih =>
          rw [hrec_succ]
          cases hr : (recLoop y k).2 with
          | true =>
              simp only [↓reduceIte]
              intro _; obtain ⟨h1, h2⟩ := ih hr; exact ⟨by omega, h2⟩
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              cases hd : decS (y ++ padTag (y.length + C) k) with
              | true => simp
              | false =>
                  simp only [Bool.not_false, ↓reduceIte]
                  intro _; exact ⟨by omega, fun hS => Bool.false_ne_true (hd ▸ (hdecSIff _).2 hS)⟩
    have hdone : ∀ k, (∃ j < k, ¬ S (y ++ padTag (y.length + C) j)) → (recLoop y k).2 = true := by
      intro k
      induction k with
      | zero => rintro ⟨j, hj, _⟩; omega
      | succ k ih =>
          rintro ⟨j, hj, hnj⟩
          rw [hrec_succ]
          cases hr : (recLoop y k).2 with
          | true => simp [hr]
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              by_cases hjk : j < k
              · exact False.elim (Bool.false_ne_true (hr ▸ ih ⟨j, hjk, hnj⟩))
              · have hjeq : j = k := by omega
                subst hjeq
                have hd : decS (y ++ padTag (y.length + C) j) = false :=
                  Bool.eq_false_iff.mpr (mt (hdecSIff _).1 hnj)
                simp [hd]
    exact hinv (boundOf y.length) (hdone (boundOf y.length) hex)
  let h₂ : Word → Word := fun y => y ++ padTag (y.length + C) (findTagIdx y)
  have hh₂_len : ∀ y, (h₂ y).length = 2 * y.length + C := by
    intro y
    have hlt : findTagIdx y < 2 ^ (y.length + C) := by
      have h1 := (hfindTag_spec y).1; have h2 := hCgt y.length; simp only [boundOf] at h1; omega
    have hlenj := natToBin_len_le_of_lt_two_pow hlt
    simp only [h₂, padTag, List.length_append, List.length_replicate]; omega
  have hh₂_FP : InFP h₂ := by
    have hPadTagFP : InFP (fun p => padTag (evalPrim .fst p).length (binToNat (evalPrim .snd p))) := by
      have hRepF : InFP (fun p =>
          List.replicate ((evalPrim .fst p).length - (evalPrim .snd p).length) false) := by
        have hDiff : InFP (fun p =>
            natToBin ((evalPrim .fst p).length - (evalPrim .snd p).length)) :=
          inFP_of_eq (inFP_comp (inFP_pair (inFP_comp inFP_fst inFP_lenBin)
            (inFP_comp inFP_snd inFP_lenBin)) inFP_natSub) (fun p => by simp [evalPrim])
        rcases hDiff with ⟨pd, cd, dd, hpd⟩
        refine ⟨.seq pd (.prim .replicateFalse), cd + 4, dd + 1, fun p => ?_⟩
        have hfl := evalPrim_fst_len_le p
        have hdl : (natToBin ((evalPrim .fst p).length - (evalPrim .snd p).length)).length ≤
            p.length := le_trans (natToBin_length_le_self _) (by omega)
        have hsub : (evalPrim .fst p).length - (evalPrim .snd p).length ≤ p.length := by omega
        have hprim := ComputesIn.prim (op := .replicateFalse)
          (x := natToBin ((evalPrim .fst p).length - (evalPrim .snd p).length))
          (b := 2 * p.length + 1) (by
            simp only [evalPrim_replicateFalse, binToNat_natToBin, List.length_replicate]; omega)
        refine ComputesIn.seq (hpd p) (by simpa [evalPrim_replicateFalse] using hprim) ?_
        have hp1 : (p.length + 2) ^ dd ≤ (p.length + 2) ^ (dd + 1) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        have hp2 : p.length + 2 ≤ (p.length + 2) ^ (dd + 1) := by
          simpa using Nat.pow_le_pow_right (by omega : 0 < p.length + 2) (by omega : 1 ≤ dd + 1)
        unfold PolyBound; nlinarith
      have hNorm : InFP (fun w => natToBin (binToNat w)) :=
        inFP_of_eq (inFP_comp (inFP_pair inFP_id (inFP_const (natToBin 0))) inFP_natAdd)
          (fun w => by simp [evalPrim_natAdd, binToNat])
      have hPairN := inFP_pair inFP_fst (inFP_comp inFP_snd hNorm)
      have hApp := inFP_comp (inFP_pair (inFP_comp inFP_snd hNorm) (inFP_comp hPairN hRepF))
        inFP_appendPair
      refine inFP_of_eq hApp fun p => ?_
      simp only [evalPrim_appendPair, evalPrim_fst_pair, evalPrim_snd_pair, padTag]
    let stepTag : Word → Word := fun st =>
      let jf := evalPrim .fst st
      let jB := evalPrim .fst jf
      let foundW := evalPrim .snd jf
      let yu := evalPrim .snd st
      let y := evalPrim .fst yu
      let uLen := evalPrim .snd yu
      if !foundW.isEmpty then st
      else
        let cand := y ++ padTag uLen.length (binToNat jB)
        if (boolWord (decS cand)).isEmpty then
          pairWord (pairWord jB [true]) yu
        else
          pairWord (pairWord (natToBin (binToNat jB + 1)) []) yu
    have hStepTagFP : InFP stepTag := by
      have hJB := inFP_comp inFP_fst inFP_fst
      have hFound := inFP_comp inFP_fst inFP_snd
      have hYU := inFP_snd
      have hY := inFP_comp hYU inFP_fst
      have hULen := inFP_comp hYU inFP_snd
      have hTag : InFP (fun st =>
          padTag (evalPrim .snd (evalPrim .snd st)).length
            (binToNat (evalPrim .fst (evalPrim .fst st)))) :=
        inFP_of_eq (inFP_comp (inFP_pair hULen hJB) hPadTagFP)
          (fun st => by simp only [evalPrim_fst_pair, evalPrim_snd_pair])
      have hCand := inFP_of_eq (inFP_comp (inFP_pair hY hTag) inFP_appendPair)
        (fun st => by simp only [evalPrim_appendPair]; rfl)
      have hTest := inFP_comp hCand hdecSFP
      have hElse := inFP_if hTest
        (inFP_pair (inFP_pair (inFP_comp hJB inFP_natSucc) (inFP_const [])) hYU)
        (inFP_pair (inFP_pair hJB (inFP_const [true])) hYU)
      have hAll := inFP_if hFound inFP_id hElse
      refine inFP_of_eq hAll fun st => ?_
      simp only [stepTag]
      cases (evalPrim .snd (evalPrim .fst st)).isEmpty with
      | false => simp
      | true =>
          simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
          cases (boolWord (decS (evalPrim .fst (evalPrim .snd st) ++
            padTag (evalPrim .snd (evalPrim .snd st)).length
              (binToNat (evalPrim .fst (evalPrim .fst st)))))).isEmpty <;>
            simp [evalPrim_natSucc]
    have hrec_eq_k : ∀ y k, (recLoop y k).2 = false → (recLoop y k).1 = k := by
      intro y k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
          rw [hrec_succ]
          cases hr : (recLoop y k).2 with
          | true => simp [hr]
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              cases hd : decS (y ++ padTag (y.length + C) k) <;> simp
    have hStepTag_iter : ∀ y k,
        stepTag^[k] (pairWord (pairWord (natToBin 0) (boolWord false))
          (pairWord y (unary (y.length + C)))) =
        pairWord (pairWord (natToBin (recLoop y k).1) (boolWord (recLoop y k).2))
          (pairWord y (unary (y.length + C))) := by
      intro y k
      induction k with
      | zero => simp [hrec_zero]
      | succ k ih =>
          rw [Function.iterate_succ_apply', ih, hrec_succ]
          simp only [stepTag, evalPrim_fst_pair, evalPrim_snd_pair, unary_length, binToNat_natToBin]
          cases hr : (recLoop y k).2 with
          | true => simp [hr, boolWord]
          | false =>
              have hk1 : (recLoop y k).1 = k := hrec_eq_k y k hr
              simp only [hk1, boolWord, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              cases hd : decS (y ++ padTag (y.length + C) k) <;> simp
    let initTag : Word → Word := fun y =>
      pairWord (pairWord (natToBin 0) (boolWord false)) (pairWord y (unary (y.length + C)))
    have hUL : InFP (fun y => unary (y.length + C)) :=
      inFP_of_eq (inFP_comp (inFP_pair inFP_lenUnary (inFP_const (unary C))) inFP_appendPair)
        (fun y => by simp only [evalPrim_appendPair, evalPrim_lenUnary, unary]; rw [List.replicate_add])
    have hInitTagFP : InFP initTag :=
      inFP_pair (inFP_const (pairWord (natToBin 0) (boolWord false))) (inFP_pair inFP_id hUL)
    let cntTag : Word → ℕ := fun st =>
      boundOf (evalPrim .fst (evalPrim .snd st)).length
    have hCntTagFP : InFP (fun st => natToBin (cntTag st)) := by
      have hLen := inFP_comp (inFP_comp inFP_snd inFP_fst) inFP_lenBin
      have h2m : InFP (fun st => natToBin (2 * (evalPrim .fst (evalPrim .snd st)).length)) :=
        inFP_of_eq (inFP_comp (inFP_pair hLen hLen) inFP_natAdd)
          (fun st => by simp only [evalPrim_natAdd, evalPrim_lenBin, binToNat_natToBin]; congr 1; omega)
      have h2mC := inFP_of_eq (inFP_comp (inFP_pair h2m (inFP_const (natToBin C))) inFP_natAdd)
        (fun st => by simp only [evalPrim_natAdd, binToNat_natToBin]; rfl)
      have hPB := inFP_comp h2mC (inFP_polyBound cs ds)
      refine inFP_of_eq (inFP_comp hPB inFP_natSucc) fun st => ?_
      simp only [evalPrim_natSucc, binToNat_natToBin, cntTag, boundOf]
    have hCntTagB : ∀ y, cntTag (initTag y) ≤ PolyBound ((cs + 2) * (C + 3) ^ ds + 2) ds y.length := by
      intro y
      simp only [cntTag, initTag, evalPrim_fst_pair, evalPrim_snd_pair, boundOf, PolyBound]
      have h1 : 2 * y.length + C + 2 ≤ (C + 3) * (y.length + 2) := by nlinarith
      have h2 : (2 * y.length + C + 2) ^ ds ≤ (C + 3) ^ ds * (y.length + 2) ^ ds := by
        rw [← mul_pow]; exact Nat.pow_le_pow_left h1 ds
      have h3 : (cs + 1) * (2 * y.length + C + 2) ^ ds ≤
          (cs + 2) * (C + 3) ^ ds * (y.length + 2) ^ ds := by
        calc (cs + 1) * (2 * y.length + C + 2) ^ ds
            ≤ (cs + 1) * ((C + 3) ^ ds * (y.length + 2) ^ ds) := Nat.mul_le_mul_left _ h2
          _ = ((cs + 1) * (C + 3) ^ ds) * (y.length + 2) ^ ds := by ring
          _ ≤ ((cs + 2) * (C + 3) ^ ds) * (y.length + 2) ^ ds :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
      have hp : 1 ≤ (y.length + 2) ^ ds := Nat.one_le_pow _ _ (by omega)
      nlinarith
    have hSizeTagB : ∀ y i, i < cntTag (initTag y) →
        (stepTag^[i] (initTag y)).length ≤
          PolyBound (4 * (cs + 2) * (C + 3) ^ ds + 8 * C + 40) (ds + 1) y.length := by
      intro y i hi
      dsimp only [initTag]
      rw [hStepTag_iter]
      have hrec_le : ∀ k, (recLoop y k).1 ≤ k := by
        intro k; induction k with
        | zero => simp [hrec_zero]
        | succ k ih => rw [hrec_succ]; split_ifs <;> omega
      have hj_le : (recLoop y i).1 ≤ cntTag (initTag y) := le_trans (hrec_le i) (le_of_lt hi)
      have hnl : (natToBin (recLoop y i).1).length ≤ cntTag (initTag y) :=
        le_trans (natToBin_length_le_self _) hj_le
      have hcb := hCntTagB y
      have hb := boolWord_length_le (recLoop y i).2
      have hp1 : (y.length + 2) ^ ds ≤ (y.length + 2) ^ (ds + 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hp2 : y.length + 2 ≤ (y.length + 2) ^ (ds + 1) := by
        simpa using Nat.pow_le_pow_right (by omega : 0 < y.length + 2) (by omega : 1 ≤ ds + 1)
      have hp3 : 1 ≤ (y.length + 2) ^ (ds + 1) := Nat.one_le_pow _ _ (by omega)
      have hcb' : cntTag (initTag y) ≤ ((cs + 2) * (C + 3) ^ ds + 3) * (y.length + 2) ^ (ds + 1) :=
        le_trans hcb (Nat.mul_le_mul_left _ hp1)
      simp only [pairWord_length, unary_length, PolyBound]
      nlinarith
    have hIterTag := inFP_iter_on hInitTagFP hCntTagFP hCntTagB hStepTagFP hSizeTagB
    have hIdxFP : InFP (fun y => natToBin (findTagIdx y)) := by
      refine inFP_of_eq (inFP_comp (inFP_comp hIterTag inFP_fst) inFP_fst) fun y => ?_
      have hc : cntTag (initTag y) = boundOf y.length := by simp [cntTag, initTag, evalPrim]
      rw [hc]; dsimp only [initTag]; rw [hStepTag_iter]; simp [evalPrim, findTagIdx]
    have hTagFinal := inFP_of_eq (inFP_comp (inFP_pair hUL hIdxFP) hPadTagFP)
      (fun y => by simp only [evalPrim_fst_pair, evalPrim_snd_pair, unary_length, binToNat_natToBin]; rfl)
    exact inFP_of_eq (inFP_comp (inFP_pair inFP_id hTagFinal) inFP_appendPair)
      (fun y => by simp only [evalPrim_appendPair, h₂])
  obtain ⟨decT', hdecT'FP, hdecT'Iff⟩ := (inP_iff_inFP_bool T').1 hT'_inP
  let h₂Inv : Word → Option Word := fun z =>
    if C ≤ z.length ∧ (z.length - C) % 2 = 0 then
      let y := z.take ((z.length - C) / 2)
      if !decT' y ∧ h₂ y = z then some y else none
    else none
  have hh₂Inv_FP : InFP (fun z => optWord (h₂Inv z)) := by
    have hGeC : InFP (fun z => boolWord (decide (C ≤ z.length))) :=
      inFP_of_eq (inFP_comp (inFP_pair (inFP_const (natToBin C)) inFP_lenBin) inFP_natLe)
        (fun z => by simp [evalPrim])
    have hDiff : InFP (fun z => natToBin (z.length - C)) :=
      inFP_of_eq (inFP_comp (inFP_pair inFP_lenBin (inFP_const (natToBin C))) inFP_natSub)
        (fun z => by simp [evalPrim])
    have hEven : InFP (fun z => boolWord (decide ((z.length - C) % 2 = 0))) := by
      have hMod := inFP_comp hDiff inFP_natMod2
      refine inFP_of_eq (inFP_comp hMod inFP_isNil) fun z => ?_
      simp only [evalPrim, binToNat_natToBin]
      have hlt : (z.length - C) % 2 < 2 := Nat.mod_lt _ (by omega)
      cases hm : (z.length - C) % 2 with
      | zero => simp [boolWord]
      | succ k =>
          have hk0 : k = 0 := by omega
          subst hk0
          simp [boolWord, natToBin_one]
    have hHalf : InFP (fun z => natToBin ((z.length - C) / 2)) :=
      inFP_of_eq (inFP_comp hDiff inFP_natDiv2) (fun z => by simp [evalPrim])
    have hY : InFP (fun z => z.take ((z.length - C) / 2)) :=
      inFP_of_eq (inFP_comp (inFP_pair inFP_id hHalf) inFP_takePair) (fun z => by simp [evalPrim])
    have hT'y : InFP (fun z => boolWord (decT' (z.take ((z.length - C) / 2)))) :=
      inFP_comp hY hdecT'FP
    have hEqz : InFP (fun z => boolWord (h₂ (z.take ((z.length - C) / 2)) == z)) :=
      inFP_of_eq (inFP_comp (inFP_pair (inFP_comp hY hh₂_FP) inFP_id) inFP_eqPair)
        (fun z => by simp [evalPrim])
    have hBody := inFP_if hT'y (inFP_const [])
      (inFP_if hEqz (inFP_comp hY inFP_consTrue) (inFP_const []))
    have hAll := inFP_if hGeC (inFP_if hEven hBody (inFP_const [])) (inFP_const [])
    refine inFP_of_eq hAll fun z => ?_
    simp only [h₂Inv]
    by_cases h1 : C ≤ z.length
    · by_cases h2 : (z.length - C) % 2 = 0
      · simp only [h1, h2, and_self, decide_true, boolWord, List.isEmpty_cons,
          Bool.false_eq_true, ↓reduceIte]
        by_cases hd : decT' (z.take ((z.length - C) / 2)) = true
        · simp [hd, optWord]
        · have hdf : decT' (z.take ((z.length - C) / 2)) = false := Bool.eq_false_iff.mpr hd
          simp only [hdf, List.isEmpty_nil, ↓reduceIte, Bool.not_false, true_and]
          by_cases he : h₂ (z.take ((z.length - C) / 2)) = z
          · simp [he, optWord, evalPrim]
          · have hne : (h₂ (z.take ((z.length - C) / 2)) == z) = false := beq_false_of_ne he
            simp [he, hne, optWord]
      · simp [h1, h2, boolWord, optWord]
    · simp [h1, boolWord, optWord]
  have hh₂_spec : (∀ y, ¬ T' y → ¬ S (h₂ y) ∧ y.length < (h₂ y).length ∧ h₂Inv (h₂ y) = some y) ∧
      (∀ z y, h₂Inv z = some y → ¬ T' y ∧ h₂ y = z) := by
    constructor
    · intro y hny
      refine ⟨(hfindTag_spec y).2, by rw [hh₂_len]; omega, ?_⟩
      have hlen := hh₂_len y
      have h1 : C ≤ (h₂ y).length := by omega
      have h2 : ((h₂ y).length - C) % 2 = 0 := by omega
      have h3 : ((h₂ y).length - C) / 2 = y.length := by omega
      have htake' : (h₂ y).take (((h₂ y).length - C) / 2) = y := by rw [h3]; simp [h₂]
      have hd : decT' y = false := Bool.eq_false_iff.mpr (mt (hdecT'Iff y).1 hny)
      simp only [h₂Inv, h1, h2, and_self, ↓reduceIte, htake', hd, Bool.not_false]
    · intro z y h
      simp only [h₂Inv] at h
      split_ifs at h with h1 h2
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨fun hT => Bool.false_ne_true ((Bool.not_eq_true' _).mp h2.1 ▸ (hdecT'Iff _).2 hT),
        h2.2⟩
  exact ⟨T', hT'_tally, hT'_inP,
    cantorBernstein_pIsomorphic hSP hT'_inP hfS_FP hgT_FP hST_bij
      hh₁_FP hh₂_FP hh₁Inv_FP hh₂Inv_FP hh₁_spec hh₂_spec⟩

/-- **Flagship Theorem 2 (Allender & Rubinstein 1988, Theorem 4 / Corollary 2):**
A language `S` is `P`-printable iff `S` is `P`-isomorphic to a tally set `T ∈ P`, and
equivalently iff `S` is `P`-invertibly `1-1` honestly reducible to a tally set `T ∈ P`. -/
theorem ar88_pPrintable_tally_isomorphism (S : Lang) :
    (IsPPrintable S ↔ ∃ T : Lang, IsTally T ∧ InP T ∧ PIsomorphic S T) ∧
    (IsPPrintable S ↔ ∃ T : Lang, IsTally T ∧ InP T ∧ PInvertibleOneOneRed S T) :=
  ⟨⟨pPrintable_implies_pIsomorphic_tally,
    fun ⟨_, hT, hTP, hIso⟩ =>
      pInvertibleOneOneRed_tally_implies_pPrintable hT hTP
        (pIsomorphic_implies_pInvertibleOneOneRed hIso)⟩,
   ⟨pPrintable_implies_pInvertibleOneOneRed_tally,
    fun ⟨_, hT, hTP, hRed⟩ => pInvertibleOneOneRed_tally_implies_pPrintable hT hTP hRed⟩⟩

/-! ## Section 3: Flagship Theorem 3 — Exact `E = UE` Equivalence & `P = UP` Corollary -/

/-- Helper: polynomial bound on `pairWord u w` is absorbed into `ExpBound` when `|w| ≤ ExpBound 0 |u|`. -/
theorem polyBound_pair_exp_le (cV dV : ℕ) (u w : Word) (hw : w.length ≤ ExpBound 0 u.length) :
    PolyBound cV dV (pairWord u w).length ≤ ExpBound (cV + 4 * dV + 12) u.length := by
  have hu : u.length + 2 ≤ 2 ^ (u.length + 1) := by
    induction u.length with
    | zero => decide
    | succ k ih => rw [pow_succ]; have := Nat.one_le_two_pow (n := k + 1); omega
  have hbase : (pairWord u w).length + 2 ≤ 2 ^ (3 * (u.length + 1)) := by
    simp only [pairWord_length, ExpBound, zero_add, one_mul] at hw ⊢
    have h4 : 4 * 2 ^ (u.length + 1) ≤ 2 ^ (3 * (u.length + 1)) := by
      have h1 : 4 * 2 ^ (u.length + 1) = 2 ^ (u.length + 3) := by
        rw [show u.length + 3 = (u.length + 1) + 2 by omega, pow_add]; ring
      rw [h1]; exact Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hpow : ((pairWord u w).length + 2) ^ dV ≤ 2 ^ (3 * dV * (u.length + 1)) := by
    calc ((pairWord u w).length + 2) ^ dV ≤ (2 ^ (3 * (u.length + 1))) ^ dV :=
          Nat.pow_le_pow_left hbase dV
      _ = 2 ^ (3 * dV * (u.length + 1)) := by rw [← pow_mul]; congr 1; ring
  have hc : cV + 1 ≤ 2 ^ ((cV + 1) * (u.length + 1)) :=
    le_trans (le_of_lt Nat.lt_two_pow_self)
      (Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right _ (by omega)))
  unfold PolyBound ExpBound
  calc (cV + 1) * ((pairWord u w).length + 2) ^ dV
      ≤ 2 ^ ((cV + 1) * (u.length + 1)) * 2 ^ (3 * dV * (u.length + 1)) := Nat.mul_le_mul hc hpow
    _ = 2 ^ ((cV + 1) * (u.length + 1) + 3 * dV * (u.length + 1)) := (pow_add _ _ _).symm
    _ ≤ 2 ^ ((cV + 4 * dV + 12 + 1) * (u.length + 1)) :=
        Nat.pow_le_pow_right (by omega) (by nlinarith)

/-- Helper: polynomial bound on `pairWord u w` stays polynomial when `|w| ≤ PolyBound 0 1 |u|`. -/
theorem polyBound_pair_poly_le (cV dV : ℕ) (u w : Word) (hw : w.length ≤ PolyBound 0 1 u.length) :
    PolyBound cV dV (pairWord u w).length ≤ PolyBound ((cV + 1) * 4 ^ dV) dV u.length := by
  simp only [PolyBound, pairWord_length, pow_one] at hw ⊢
  have h1' : 2 * u.length + 2 + w.length + 2 ≤ 4 * (u.length + 2) := by omega
  have h2' : (2 * u.length + 2 + w.length + 2) ^ dV ≤ 4 ^ dV * (u.length + 2) ^ dV := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left h1' dV
  calc (cV + 1) * (2 * u.length + 2 + w.length + 2) ^ dV
      ≤ (cV + 1) * (4 ^ dV * (u.length + 2) ^ dV) := Nat.mul_le_mul_left _ h2'
    _ = ((cV + 1) * 4 ^ dV) * (u.length + 2) ^ dV := by ring
    _ ≤ ((cV + 1) * 4 ^ dV + 1) * (u.length + 2) ^ dV := Nat.mul_le_mul_right _ (by omega)

/-- Every language in `E` lies in `UE` (using the empty witness `[]`). -/
theorem inE_implies_inUE {L : Lang} (hE : InE L) : InUE L := by
  rcases hE with ⟨p, c, hp⟩
  let V : WProg := .ifNonEmpty (.prim .snd) (.const []) (.seq (.prim .fst) p)
  have hV_spec : ∀ (x w : Word), w.length ≤ ExpBound 0 x.length →
      ∀ b, ComputesIn p x (boolWord b) (ExpBound c x.length) →
        ComputesIn V (pairWord x w) (if w.isEmpty then boolWord b else [])
          (ExpBound (c + 6) x.length) := by
    intro x w hw b hb
    have hlen : (pairWord x w).length ≤ ExpBound (c + 2) x.length := by
      have hx : x.length + 2 ≤ 2 ^ (x.length + 1) := by
        induction x.length with
        | zero => decide
        | succ k ih => rw [pow_succ]; have := Nat.one_le_two_pow (n := k + 1); omega
      have h3 : 4 * 2 ^ (x.length + 1) ≤ 2 ^ ((c + 2 + 1) * (x.length + 1)) := by
        have h22 : 4 * 2 ^ (x.length + 1) = 2 ^ (x.length + 3) := by
          rw [show x.length + 3 = (x.length + 1) + 2 by omega, pow_add]; ring
        rw [h22]; exact Nat.pow_le_pow_right (by omega) (by nlinarith)
      simp only [pairWord_length, ExpBound, zero_add, one_mul] at hw ⊢; omega
    have hE1 : ExpBound c x.length ≤ ExpBound (c + 2) x.length :=
      expBound_mono (by omega) (le_refl _)
    have hE6 : 16 * ExpBound (c + 2) x.length ≤ ExpBound (c + 6) x.length := by
      unfold ExpBound
      have : 16 * 2 ^ ((c + 2 + 1) * (x.length + 1)) = 2 ^ ((c + 2 + 1) * (x.length + 1) + 4) := by
        rw [pow_add]; ring
      rw [this]; exact Nat.pow_le_pow_right (by omega) (by nlinarith)
    have hpos : 1 ≤ ExpBound (c + 2) x.length := Nat.one_le_two_pow
    have hSnd : ComputesIn (.prim .snd) (pairWord x w) w (2 * (pairWord x w).length + 1) := by
      simpa [evalPrim] using ComputesIn.prim (op := .snd) (x := pairWord x w)
        (b := 2 * (pairWord x w).length + 1) (by simp [evalPrim, pairWord_length]; omega)
    cases w with
    | nil =>
        simp only [List.isEmpty_nil, ↓reduceIte]
        have hFst : ComputesIn (.prim .fst) (pairWord x []) x (2 * (pairWord x []).length + 1) := by
          simpa [evalPrim] using ComputesIn.prim (op := .fst) (x := pairWord x [])
            (b := 2 * (pairWord x []).length + 1) (by simp [evalPrim, pairWord_length]; omega)
        have hSeq := ComputesIn.seq hFst hb
          (b := 2 * (pairWord x []).length + ExpBound c x.length + 2) (by omega)
        exact ComputesIn.ifFalse hSnd hSeq (by omega)
    | cons a as =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
        exact ComputesIn.ifTrue hSnd (by rfl) (ComputesIn.const (w := []) (b := 1) (by simp))
          (by omega)
  refine ⟨V, c + 6, 0, ?_, ?_, ?_⟩
  · intro x w hw
    obtain ⟨b, hb, _⟩ := hp x
    refine ⟨if w.isEmpty then b else false, ?_⟩
    cases w <;> simpa [boolWord] using hV_spec x _ hw b hb
  · intro x
    obtain ⟨b, hb, hiff⟩ := hp x
    constructor
    · intro hLx
      have hbt : b = true := hiff.mpr hLx; subst hbt
      exact ⟨[], by simp [ExpBound], by simpa [boolWord] using hV_spec x [] (by simp [ExpBound]) true hb⟩
    · rintro ⟨w, hwb, hw⟩
      have hdet := ComputesIn.det (hV_spec x w hwb b hb) hw
      cases w with
      | nil => exact hiff.mp ((boolWord_eq_true b).1 (by simpa using hdet))
      | cons _ _ => simp at hdet
  · intro x w₁ w₂ hw₁ hw₂ h1 h2
    obtain ⟨b, hb, _⟩ := hp x
    have hnil : ∀ w, w.length ≤ ExpBound 0 x.length →
        ComputesIn V (pairWord x w) [true] (ExpBound (c + 6) x.length) → w = [] := by
      intro w hwb hw
      have hdet := ComputesIn.det (hV_spec x w hwb b hb) hw
      cases w with | nil => rfl | cons _ _ => simp at hdet
    rw [hnil w₁ hw₁ h1, hnil w₂ hw₂ h2]

/-- Binary-indexed existence language for a `1`-sparse set `S`:
`ExistLang S := { natToBin n | ∃ w, |w| = n ∧ S w }`. -/
def ExistLang (S : Lang) : Lang :=
  fun u => ∃ n : ℕ, u = natToBin n ∧ ∃ w : Word, w.length = n ∧ S w

/-- Binary-indexed bit-extraction language for a `1`-sparse set `S`:
`BitLang S := { pairWord (natToBin n) (natToBin j) | ∃ w, |w| = n ∧ S w ∧ w[j]? = some true }`. -/
def BitLang (S : Lang) : Lang :=
  fun u => ∃ n j : ℕ, u = pairWord (natToBin n) (natToBin j) ∧
    ∃ w : Word, w.length = n ∧ S w ∧ w[j]? = some true

/-- For any `1`-sparse `S ∈ P`, `ExistLang S` lies in `UE`. -/
theorem existLang_inUE {S : Lang} (h1 : IsOneSparse S) (hP : InP S) : InUE (ExistLang S) := by
  obtain ⟨decS, hdecSFP, hdecSIff⟩ := (inP_iff_inFP_bool S).1 hP
  let ver : Word → Bool := fun z =>
    (evalPrim .fst z == natToBin (evalPrim .snd z).length) && decS (evalPrim .snd z)
  have hverFP : InFP (fun z => boolWord (ver z)) := by
    have hEq := inFP_of_eq (inFP_comp (inFP_pair inFP_fst (inFP_comp inFP_snd inFP_lenBin))
      inFP_eqPair) (fun z => by simp only [evalPrim_eqPair, evalPrim_lenBin]; rfl)
    refine inFP_of_eq (inFP_if hEq (inFP_comp inFP_snd hdecSFP) (inFP_const [])) fun z => ?_
    simp only [ver]
    cases (evalPrim .fst z == natToBin (evalPrim .snd z).length) <;>
      cases decS (evalPrim .snd z) <;> simp [boolWord]
  rcases hverFP with ⟨V, cV, dV, hV⟩
  refine ⟨V, cV + 4 * dV + 12, 0, ?_, ?_, ?_⟩
  · intro u w hw
    exact ⟨ver (pairWord u w), (hV (pairWord u w)).mono (polyBound_pair_exp_le cV dV u w hw)⟩
  · intro u
    constructor
    · rintro ⟨n, rfl, w, hwl, hSw⟩
      have hwb : w.length ≤ ExpBound 0 (natToBin n).length := by
        have hlt := lt_two_pow_natToBin_length n
        simp only [ExpBound, zero_add, one_mul, pow_succ]; omega
      refine ⟨w, hwb, ?_⟩
      have hvt : ver (pairWord (natToBin n) w) = true := by
        simp [ver, evalPrim, hwl, (hdecSIff w).2 hSw]
      simpa [hvt, boolWord] using
        (hV (pairWord (natToBin n) w)).mono (polyBound_pair_exp_le cV dV _ w hwb)
    · rintro ⟨w, hwb, hw⟩
      have hvt := (boolWord_eq_true _).1
        (ComputesIn.det ((hV _).mono (polyBound_pair_exp_le cV dV u w hwb)) hw)
      simp only [ver, evalPrim, unpairWord_pairWord, Bool.and_eq_true, beq_iff_eq, hdecSIff] at hvt
      exact ⟨w.length, hvt.1, w, rfl, hvt.2⟩
  · intro u w₁ w₂ hw₁ hw₂ h1a h2a
    have hd1 := (boolWord_eq_true _).1
      (ComputesIn.det ((hV _).mono (polyBound_pair_exp_le cV dV u w₁ hw₁)) h1a)
    have hd2 := (boolWord_eq_true _).1
      (ComputesIn.det ((hV _).mono (polyBound_pair_exp_le cV dV u w₂ hw₂)) h2a)
    simp only [ver, evalPrim, unpairWord_pairWord, Bool.and_eq_true, beq_iff_eq, hdecSIff] at hd1 hd2
    have hlen : w₁.length = w₂.length := natToBin_inj (hd1.1.symm.trans hd2.1)
    exact h1 w₁.length w₁ w₂ rfl hlen.symm hd1.2 hd2.2

/-- For any `1`-sparse `S ∈ P`, `BitLang S` lies in `UE`. -/
theorem bitLang_inUE {S : Lang} (h1 : IsOneSparse S) (hP : InP S) : InUE (BitLang S) := by
  obtain ⟨decS, hdecSFP, hdecSIff⟩ := (inP_iff_inFP_bool S).1 hP
  let ver : Word → Bool := fun z =>
    let u := evalPrim .fst z
    let w := evalPrim .snd z
    let j := binToNat (evalPrim .snd u)
    (u == pairWord (natToBin w.length) (natToBin j)) && (w[j]? == some true) && decS w
  have hverFP : InFP (fun z => boolWord (ver z)) := by
    have hJB := inFP_comp inFP_fst inFP_snd
    have hJNorm := inFP_of_eq (inFP_comp (inFP_pair hJB (inFP_const (natToBin 0))) inFP_natAdd)
      (fun z => by simp only [evalPrim_natAdd, binToNat_natToBin, Nat.add_zero]; rfl)
    have hEqU := inFP_of_eq (inFP_comp (inFP_pair inFP_fst
      (inFP_pair (inFP_comp inFP_snd inFP_lenBin) hJNorm)) inFP_eqPair)
      (fun z => by simp only [evalPrim_eqPair, evalPrim_lenBin]; rfl)
    have hBit := inFP_of_eq (inFP_comp (inFP_pair inFP_snd hJB) inFP_getBitPair)
      (fun z => by simp only [evalPrim_getBitPair]; rfl)
    refine inFP_of_eq (inFP_if hEqU (inFP_if hBit (inFP_comp inFP_snd hdecSFP) (inFP_const []))
      (inFP_const [])) fun z => ?_
    simp only [ver]
    cases (evalPrim .fst z == pairWord (natToBin (evalPrim .snd z).length)
        (natToBin (binToNat (evalPrim .snd (evalPrim .fst z))))) <;>
      cases ((evalPrim .snd z)[binToNat (evalPrim .snd (evalPrim .fst z))]? == some true) <;>
      cases decS (evalPrim .snd z) <;> simp [boolWord]
  rcases hverFP with ⟨V, cV, dV, hV⟩
  refine ⟨V, cV + 4 * dV + 12, 0, ?_, ?_, ?_⟩
  · intro u w hw
    exact ⟨ver (pairWord u w), (hV (pairWord u w)).mono (polyBound_pair_exp_le cV dV u w hw)⟩
  · intro u
    constructor
    · rintro ⟨n, j, rfl, w, hwl, hSw, hbit⟩
      have hwb : w.length ≤ ExpBound 0 (pairWord (natToBin n) (natToBin j)).length := by
        have hlt := lt_two_pow_natToBin_length n
        have hplen : (natToBin n).length ≤ (pairWord (natToBin n) (natToBin j)).length := by
          simp [pairWord_length]; omega
        have hpow : 2 ^ (natToBin n).length ≤
            ExpBound 0 (pairWord (natToBin n) (natToBin j)).length := by
          unfold ExpBound; exact Nat.pow_le_pow_right (by omega) (by omega)
        omega
      refine ⟨w, hwb, ?_⟩
      have hvt : ver (pairWord (pairWord (natToBin n) (natToBin j)) w) = true := by
        simp [ver, evalPrim, hwl, hbit, (hdecSIff w).2 hSw]
      simpa [hvt, boolWord] using (hV _).mono (polyBound_pair_exp_le cV dV _ w hwb)
    · rintro ⟨w, hwb, hw⟩
      have hvt := (boolWord_eq_true _).1
        (ComputesIn.det ((hV _).mono (polyBound_pair_exp_le cV dV u w hwb)) hw)
      simp only [ver, evalPrim, unpairWord_pairWord, Bool.and_eq_true, beq_iff_eq, hdecSIff] at hvt
      exact ⟨w.length, binToNat (evalPrim .snd u), hvt.1.1, w, rfl, hvt.2, hvt.1.2⟩
  · intro u w₁ w₂ hw₁ hw₂ h1a h2a
    have hd1 := (boolWord_eq_true _).1
      (ComputesIn.det ((hV _).mono (polyBound_pair_exp_le cV dV u w₁ hw₁)) h1a)
    have hd2 := (boolWord_eq_true _).1
      (ComputesIn.det ((hV _).mono (polyBound_pair_exp_le cV dV u w₂ hw₂)) h2a)
    simp only [ver, evalPrim, unpairWord_pairWord, Bool.and_eq_true, beq_iff_eq, hdecSIff] at hd1 hd2
    have hlen : w₁.length = w₂.length :=
      natToBin_inj (pairWord_inj (hd1.1.1.symm.trans hd2.1.1)).1
    exact h1 w₁.length w₁ w₂ rfl hlen.symm hd1.2 hd2.2

/-- Helper: reconstructs the unique `w ∈ S^{=k}` bit-by-bit in `FP` from `InFP` unary
existence/bit oracles, yielding `IsPPrintable S`. -/
theorem pPrintable_of_unary_exist_and_bit {S : Lang} (h1 : IsOneSparse S)
    {exFn : Word → Bool} {bitFn : Word → Bool}
    (hexFP : InFP (fun x => boolWord (exFn x)))
    (hexSpec : ∀ k : ℕ, exFn (unary k) = true ↔ ∃ w : Word, w.length = k ∧ S w)
    (hbitFP : InFP (fun x => boolWord (bitFn x)))
    (hbitSpec : ∀ k j : ℕ, j < k →
      (bitFn (pairWord (unary k) (natToBin j)) = true ↔
        ∃ w : Word, w.length = k ∧ S w ∧ w[j]? = some true)) :
    IsPPrintable S := by
  classical
  let reconLoop : ℕ → ℕ → Word := fun k =>
    Nat.rec (motive := fun _ => Word) [] fun i acc =>
      bitFn (pairWord (unary k) (natToBin (k - 1 - i))) :: acc
  have hrecon_zero : ∀ k, reconLoop k 0 = [] := fun _ => rfl
  have hrecon_succ : ∀ k m, reconLoop k (m + 1) =
      bitFn (pairWord (unary k) (natToBin (k - 1 - m))) :: reconLoop k m := fun _ _ => rfl
  have hrecon_len : ∀ k m, (reconLoop k m).length = m := by
    intro k m; induction m with | zero => rfl | succ m ih => rw [hrecon_succ]; simp [ih]
  have hrecon_get : ∀ k m idx, idx < m → m ≤ k →
      (reconLoop k m)[idx]? = some (bitFn (pairWord (unary k) (natToBin (k - m + idx)))) := by
    intro k m
    induction m with
    | zero => intro idx h; omega
    | succ m ih =>
        intro idx hidx hm
        rw [hrecon_succ]
        cases idx with
        | zero =>
            simp only [List.getElem?_cons_zero, show k - (m + 1) + 0 = k - 1 - m by omega]
        | succ idx' =>
            simp only [List.getElem?_cons_succ]
            rw [ih idx' (by omega) (by omega), show k - m + idx' = k - (m + 1) + (idx' + 1) by omega]
  have hrecon_eq : ∀ k w, w.length = k → S w → reconLoop k k = w := by
    intro k w hwl hSw
    apply List.ext_getElem?
    intro idx
    by_cases hi : idx < k
    · rw [hrecon_get k k idx hi (le_refl _)]
      have hidx_eq : k - k + idx = idx := by omega
      rw [hidx_eq]
      have hwget : ∃ b, w[idx]? = some b := by
        rw [List.getElem?_eq_getElem (by omega)]
        exact ⟨_, rfl⟩
      rcases hwget with ⟨b, hb⟩
      rw [hb]
      congr 1
      cases b with
      | true => exact (hbitSpec k idx hi).2 ⟨w, hwl, hSw, hb⟩
      | false =>
          apply Bool.eq_false_iff.mpr
          intro hbt
          obtain ⟨w', hw'l, hSw', hw'b⟩ := (hbitSpec k idx hi).1 hbt
          have heq : w' = w := h1 k w' w hw'l hwl hSw' hSw
          rw [heq, hb] at hw'b
          cases hw'b
    · have h1' : (reconLoop k k)[idx]? = none := List.getElem?_eq_none (by rw [hrecon_len]; omega)
      have h2' : w[idx]? = none := List.getElem?_eq_none (by omega)
      rw [h1', h2']
  -- Build `recon k` in `FP` from `unary k` via `inFP_iter_on`:
  -- State: `pairWord (pairWord (natToBin i) acc) (unary k)`
  let stepR : Word → Word := fun st =>
    let ia := evalPrim .fst st
    let iB := evalPrim .fst ia
    let acc := evalPrim .snd ia
    let uk := evalPrim .snd st
    let j := uk.length - 1 - binToNat iB
    let bit := bitFn (pairWord uk (natToBin j))
    let acc' := if (boolWord bit).isEmpty then false :: acc else true :: acc
    pairWord (pairWord (natToBin (binToNat iB + 1)) acc') uk
  have hStepRFP : InFP stepR := by
    have hIB := inFP_comp inFP_fst inFP_fst
    have hAcc := inFP_comp inFP_fst inFP_snd
    have hUK := inFP_snd
    have hK1 := inFP_of_eq (inFP_comp (inFP_comp hUK inFP_lenBin) inFP_natPred)
      (fun st => by simp only [evalPrim_natPred, evalPrim_lenBin, binToNat_natToBin]; rfl)
    have hJ := inFP_of_eq (inFP_comp (inFP_pair hK1 hIB) inFP_natSub)
      (fun st => by simp only [evalPrim_natSub, binToNat_natToBin]; rfl)
    have hBit := inFP_comp (inFP_pair hUK hJ) hbitFP
    have hAcc' := inFP_if hBit (inFP_comp hAcc inFP_consTrue) (inFP_comp hAcc inFP_consFalse)
    have hAll := inFP_pair (inFP_pair (inFP_comp hIB inFP_natSucc) hAcc') hUK
    refine inFP_of_eq hAll fun st => ?_
    simp only [stepR, evalPrim_natSucc]
    cases bitFn (pairWord (evalPrim .snd st) (natToBin ((evalPrim .snd st).length - 1 -
        binToNat (evalPrim .fst (evalPrim .fst st))))) <;> simp [boolWord, evalPrim]
  have hStepR_iter : ∀ k m,
      stepR^[m] (pairWord (pairWord (natToBin 0) []) (unary k)) =
        pairWord (pairWord (natToBin m) (reconLoop k m)) (unary k) := by
    intro k m
    induction m with
    | zero => simp [hrecon_zero]
    | succ m ih =>
        rw [Function.iterate_succ_apply', ih, hrecon_succ]
        simp only [stepR, evalPrim, unpairWord_pairWord, unary_length, binToNat_natToBin]
        cases bitFn (pairWord (unary k) (natToBin (k - 1 - m))) <;> simp [boolWord]
  have hReconFP : InFP (fun uk => reconLoop uk.length uk.length) := by
    let initR : Word → Word := fun uk => pairWord (pairWord (natToBin 0) []) (unary uk.length)
    have hInitR : InFP initR :=
      inFP_pair (inFP_const (pairWord (natToBin 0) [])) inFP_lenUnary
    let cntR : Word → ℕ := fun st => (evalPrim .snd st).length
    have hCntR : InFP (fun st => natToBin (cntR st)) := inFP_comp inFP_snd inFP_lenBin
    have hCntRB : ∀ uk, cntR (initR uk) ≤ PolyBound 0 1 uk.length := by
      intro uk; simp [cntR, initR, evalPrim, PolyBound]
    have hSizeRB : ∀ uk i, i < cntR (initR uk) →
        (stepR^[i] (initR uk)).length ≤ PolyBound 8 1 uk.length := by
      intro uk i hi
      have hik : i < uk.length := by simpa [cntR, initR, evalPrim] using hi
      rw [show initR uk = pairWord (pairWord (natToBin 0) []) (unary uk.length) from rfl,
        hStepR_iter]
      have hni := natToBin_length_le_self i
      simp only [pairWord_length, hrecon_len, unary_length, PolyBound, pow_one]; omega
    have hIter := inFP_iter_on hInitR hCntR hCntRB hStepRFP hSizeRB
    refine inFP_of_eq (inFP_comp (inFP_comp hIter inFP_fst) inFP_snd) fun uk => ?_
    have hc : cntR (initR uk) = uk.length := by simp [cntR, initR, evalPrim]
    rw [hc]; dsimp only [initR]; rw [hStepR_iter]; simp [evalPrim]
  let printList : ℕ → List Word :=
    Nat.rec (motive := fun _ => List Word) [] fun k acc =>
      if exFn (unary k) then insertSortedDedup (reconLoop k k) acc else acc
  have hprint_zero : printList 0 = [] := rfl
  have hprint_succ : ∀ m, printList (m + 1) =
      if exFn (unary m) then insertSortedDedup (reconLoop m m) (printList m) else printList m :=
    fun _ => rfl
  have hprint_pw : ∀ m, (printList m).Pairwise (fun a b => wordLt a b = true) := by
    intro m; induction m with
    | zero => simp [hprint_zero]
    | succ m ih => rw [hprint_succ]; split_ifs; exact pairwise_wordLt_insertSortedDedup _ ih; exact ih
  have hprint_len : ∀ m, (printList m).length ≤ m := by
    intro m; induction m with
    | zero => simp [hprint_zero]
    | succ m ih =>
        rw [hprint_succ]; split_ifs
        · have := insertSortedDedup_length_le (reconLoop m m) (printList m); omega
        · omega
  have hprint_mem : ∀ m w, w ∈ printList m ↔ w.length < m ∧ S w := by
    intro m w
    induction m with
    | zero => simp [hprint_zero]
    | succ m ih =>
        rw [hprint_succ]
        cases hex : exFn (unary m) with
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, ih]
            constructor
            · rintro ⟨hl, hs⟩; exact ⟨by omega, hs⟩
            · rintro ⟨hl, hs⟩
              refine ⟨?_, hs⟩
              by_contra hge
              have ht := (hexSpec m).2 ⟨w, by omega, hs⟩
              rw [hex] at ht; cases ht
        | true =>
            simp only [↓reduceIte, mem_insertSortedDedup, ih]
            obtain ⟨w₀, hw₀l, hSw₀⟩ := (hexSpec m).1 hex
            rw [hrecon_eq m w₀ hw₀l hSw₀]
            constructor
            · rintro (rfl | ⟨hl, hs⟩)
              · exact ⟨by omega, hSw₀⟩
              · exact ⟨by omega, hs⟩
            · rintro ⟨hl, hs⟩
              by_cases hlt : w.length < m
              · exact Or.inr ⟨hlt, hs⟩
              · exact Or.inl (h1 m w w₀ (by omega) hw₀l hs hSw₀)
  let stepP : Word → Word := fun st =>
    let uk := evalPrim .fst st
    let accW := evalPrim .snd st
    let acc' :=
      if (boolWord (exFn uk)).isEmpty then accW
      else encodeList (insertSortedDedup (reconLoop uk.length uk.length) (decodeList accW))
    pairWord (true :: uk) acc'
  have hStepPFP : InFP stepP := by
    have hIns := inFP_of_eq (inFP_comp (inFP_pair (inFP_comp inFP_fst hReconFP) inFP_snd)
      inFP_listInsert) (fun st => by simp only [evalPrim_listInsert]; rfl)
    exact inFP_pair (inFP_comp inFP_fst inFP_consTrue) (inFP_if (inFP_comp inFP_fst hexFP) hIns inFP_snd)
  have hStepP_iter : ∀ m,
      stepP^[m] (pairWord [] (encodeList [])) = pairWord (unary m) (encodeList (printList m)) := by
    intro m
    induction m with
    | zero => simp [hprint_zero, unary]
    | succ m ih =>
        rw [Function.iterate_succ_apply', ih, hprint_succ]
        simp only [stepP, evalPrim_fst_pair, evalPrim_snd_pair, unary, List.replicate_succ,
          decodeList_encodeList, List.length_replicate]
        by_cases hx : exFn (List.replicate m true) = true
        · simp [hx, boolWord]
        · have hf : exFn (List.replicate m true) = false := Bool.eq_false_iff.mpr hx
          simp [hf, boolWord]
  let initP : Word → Word := fun x => pairWord (pairWord [] (encodeList [])) (unary x.length)
  have hInitP : InFP initP :=
    inFP_pair (inFP_const (pairWord [] (encodeList []))) inFP_lenUnary
  let stepP2 : Word → Word := fun z => pairWord (stepP (evalPrim .fst z)) (evalPrim .snd z)
  have hStepP2 : InFP stepP2 := inFP_pair (inFP_comp inFP_fst hStepPFP) inFP_snd
  have hStepP2_iter : ∀ m u,
      stepP2^[m] (pairWord (pairWord [] (encodeList [])) u) =
        pairWord (pairWord (unary m) (encodeList (printList m))) u := by
    intro m u
    induction m with
    | zero => simp [hprint_zero, unary]
    | succ m ih =>
        rw [Function.iterate_succ_apply', ih]
        simp only [stepP2, evalPrim_fst_pair, evalPrim_snd_pair]
        have := hStepP_iter (m + 1)
        rw [Function.iterate_succ_apply', hStepP_iter m] at this
        rw [this]
  let cntP : Word → ℕ := fun z => (evalPrim .snd z).length + 1
  have hCntP : InFP (fun z => natToBin (cntP z)) :=
    inFP_of_eq (inFP_comp (inFP_comp inFP_snd inFP_lenBin) inFP_natSucc)
      (fun z => by simp only [evalPrim, binToNat_natToBin, cntP])
  have hCntPB : ∀ x, cntP (initP x) ≤ PolyBound 0 1 x.length := by
    intro x; simp [cntP, initP, evalPrim, PolyBound]
  have hSizePB : ∀ x i, i < cntP (initP x) →
      (stepP2^[i] (initP x)).length ≤ PolyBound 16 2 x.length := by
    intro x i hi
    have hix : i ≤ x.length := by
      have : cntP (initP x) = x.length + 1 := by simp [cntP, initP, evalPrim]
      omega
    simp only [initP, hStepP2_iter, pairWord_length, unary_length]
    have hall : ∀ w ∈ printList i, w.length ≤ x.length := fun w hw => by
      have := ((hprint_mem i w).1 hw).1; omega
    have hEl : (encodeList (printList i)).length ≤ x.length * (2 * x.length + 2) :=
      le_trans (encodeList_length_le_of_all hall) (Nat.mul_le_mul_right _ (le_trans (hprint_len i) hix))
    unfold PolyBound; nlinarith
  have hIterP := inFP_iter_on hInitP hCntP hCntPB hStepP2 hSizePB
  have hPrFP : InFP (fun x => encodeList (printList (x.length + 1))) := by
    refine inFP_of_eq (inFP_comp (inFP_comp hIterP inFP_fst) inFP_snd) fun x => ?_
    have hc : cntP (initP x) = x.length + 1 := by simp [cntP, initP, evalPrim]
    rw [hc]; simp only [initP, hStepP2_iter, evalPrim_fst_pair, evalPrim_snd_pair]
  rcases hPrFP with ⟨pPr, cPr, dPr, hpPr⟩
  refine ⟨pPr, cPr, dPr, fun n => ⟨printList (n + 1), hprint_pw (n + 1), ?_, ?_⟩⟩
  · intro w; rw [hprint_mem (n + 1) w]
    constructor <;> rintro ⟨h1', h2'⟩ <;> exact ⟨by omega, h2'⟩
  · simpa [unary_length] using hpPr (unary n)

/-- **Forward direction of Allender–Rubinstein Theorem 5 (`E = UE → 1`-sparse `P` is `P`-printable):**
if `InUE = InE`, then every `1`-sparse language in `P` is `P`-printable. -/
theorem E_eq_UE_implies_oneSparseP_pPrintable
    (hEUE : ∀ L : Lang, InUE L → InE L) :
    ∀ S : Lang, IsOneSparse S → InP S → IsPPrintable S := by
  intro S h1 hSP
  have hExE : InE (ExistLang S) := hEUE _ (existLang_inUE h1 hSP)
  have hBitE : InE (BitLang S) := hEUE _ (bitLang_inUE h1 hSP)
  -- Compose `ExistLang S ∈ InE` with `x ↦ natToBin x.length` (`O(log |x|)` length!)
  obtain ⟨exFn, hexFP, hexIff⟩ := inFP_of_inE_on_log hExE inFP_lenBin (cL := 2) fun x => by
    have h1' := natToBin_length_le x.length
    have h2' : Nat.log 2 x.length ≤ Nat.log 2 (x.length + 2) := Nat.log_mono_right (by omega)
    simp only [evalPrim]; omega
  let safeBitArg : Word → Word := fun p =>
    let k := (evalPrim .fst p).length
    let jRaw := binToNat (evalPrim .snd p)
    let j := if jRaw ≤ k then jRaw else 0
    pairWord (natToBin k) (natToBin j)
  have hSafeFP : InFP safeBitArg := by
    have hK := inFP_comp inFP_fst inFP_lenBin
    have hJNorm := inFP_of_eq (inFP_comp (inFP_pair inFP_snd (inFP_const (natToBin 0))) inFP_natAdd)
      (fun p => by simp only [evalPrim_natAdd, binToNat_natToBin, Nat.add_zero]; rfl)
    have hLe := inFP_of_eq (inFP_comp (inFP_pair inFP_snd hK) inFP_natLe)
      (fun p => by simp only [evalPrim_natLe, evalPrim_lenBin, binToNat_natToBin]; rfl)
    have hJ := inFP_if hLe hJNorm (inFP_const (natToBin 0))
    refine inFP_of_eq (inFP_pair hK hJ) fun p => ?_
    simp only [safeBitArg, evalPrim_lenBin]
    by_cases hle : binToNat (evalPrim .snd p) ≤ (evalPrim .fst p).length
    · simp [hle, boolWord]
    · simp [hle, boolWord]
  have hSafeLog : ∀ p : Word, (safeBitArg p).length ≤ 4 * Nat.log 2 (p.length + 2) + 6 := by
    intro p
    have hk := evalPrim_fst_len_le p
    have hlk : (natToBin (evalPrim .fst p).length).length ≤ Nat.log 2 (p.length + 2) + 1 :=
      le_trans (natToBin_length_le _) (Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1)
    have hlj : (natToBin (if binToNat (evalPrim .snd p) ≤ (evalPrim .fst p).length
        then binToNat (evalPrim .snd p) else 0)).length ≤ Nat.log 2 (p.length + 2) + 1 := by
      split_ifs with hle
      · exact le_trans (natToBin_length_le _) (Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1)
      · simp
    simp only [safeBitArg, pairWord_length]; omega
  obtain ⟨bitFn, hbitFP, hbitIff⟩ := inFP_of_inE_on_log hBitE hSafeFP (cL := 6) (fun p => by
    have := hSafeLog p; omega)
  refine pPrintable_of_unary_exist_and_bit h1 hexFP ?_ hbitFP ?_
  · intro k
    rw [hexIff]
    simp only [evalPrim, unary_length, ExistLang]
    constructor
    · rintro ⟨n, hn, w, hwl, hSw⟩
      have hkn : k = n := natToBin_inj hn
      exact ⟨w, hkn ▸ hwl, hSw⟩
    · rintro ⟨w, hwl, hSw⟩
      exact ⟨k, rfl, w, hwl, hSw⟩
  · intro k j hjk
    rw [hbitIff]
    have hs : safeBitArg (pairWord (unary k) (natToBin j)) = pairWord (natToBin k) (natToBin j) := by
      simp [safeBitArg, evalPrim, show j ≤ k by omega]
    rw [hs]
    simp only [BitLang]
    constructor
    · rintro ⟨n, j', hpair, w, hwl, hSw, hbit⟩
      obtain ⟨hn, hj⟩ := pairWord_inj hpair
      have hkn : k = n := natToBin_inj hn
      have hjj : j = j' := natToBin_inj hj
      exact ⟨w, hkn ▸ hwl, hSw, hjj ▸ hbit⟩
    · rintro ⟨w, hwl, hSw, hbit⟩
      exact ⟨k, j, rfl, w, hwl, hSw, hbit⟩

/-- Canonical padded length `uePadLen k m = (2 * (m + 2)) ^ (k + 2)` assigning each binary
word `x` (via `m = wordToNat x`) a strictly distinct polynomial-in-`2^{|x|}` length. -/
def uePadLen (k m : ℕ) : ℕ := (2 * (m + 2)) ^ (k + 2)

/-- `uePadLen k` is strictly monotone (hence injective) in `m`. -/
theorem uePadLen_inj {k m₁ m₂ : ℕ} (h : uePadLen k m₁ = uePadLen k m₂) : m₁ = m₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := Nat.pow_lt_pow_left (show 2 * (m₁ + 2) < 2 * (m₂ + 2) by omega) (by omega : k + 2 ≠ 0)
    unfold uePadLen at h; omega
  · have := Nat.pow_lt_pow_left (show 2 * (m₂ + 2) < 2 * (m₁ + 2) by omega) (by omega : k + 2 ≠ 0)
    unfold uePadLen at h; omega

/-- Lower bound: `uePadLen k (wordToNat x) ≥ 2 ^ ((k + 2) * (x.length + 1))`. -/
theorem uePadLen_ge_exp (k : ℕ) (x : Word) :
    2 ^ ((k + 2) * (x.length + 1)) ≤ uePadLen k (wordToNat x) := by
  have h1 : 2 ^ x.length ≤ wordToNat x + 2 := by
    have := (wordToNat_bounds x).1
    have := Nat.one_le_two_pow (n := x.length)
    omega
  have h2 : 2 ^ (x.length + 1) ≤ 2 * (wordToNat x + 2) := by
    rw [pow_succ, Nat.mul_comm]
    exact Nat.mul_le_mul_left 2 h1
  unfold uePadLen
  calc 2 ^ ((k + 2) * (x.length + 1))
      = (2 ^ (x.length + 1)) ^ (k + 2) := by rw [← pow_mul, Nat.mul_comm]
    _ ≤ (2 * (wordToNat x + 2)) ^ (k + 2) := Nat.pow_le_pow_left h2 (k + 2)

/-- Upper bound: `uePadLen k (wordToNat x) ≤ ExpBound (3 * (k + 2)) x.length`. -/
theorem uePadLen_le_exp (k : ℕ) (x : Word) :
    uePadLen k (wordToNat x) ≤ ExpBound (3 * (k + 2)) x.length := by
  have h1 : wordToNat x + 2 ≤ 2 ^ (x.length + 2) := by
    have := (wordToNat_bounds x).2
    have h2 : 2 ^ (x.length + 1) ≤ 2 ^ (x.length + 2) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hpos : 2 ≤ 2 ^ (x.length + 1) := by
      have : 2 ^ 1 ≤ 2 ^ (x.length + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      simpa using this
    rw [pow_succ] at h2 ⊢
    omega
  have h2 : 2 * (wordToNat x + 2) ≤ 2 ^ (x.length + 3) := by
    rw [show x.length + 3 = (x.length + 2) + 1 by omega, pow_succ, Nat.mul_comm (2 ^ (x.length + 2)) 2]
    exact Nat.mul_le_mul_left 2 h1
  unfold uePadLen ExpBound
  calc (2 * (wordToNat x + 2)) ^ (k + 2)
      ≤ (2 ^ (x.length + 3)) ^ (k + 2) := Nat.pow_le_pow_left h2 (k + 2)
    _ = 2 ^ ((x.length + 3) * (k + 2)) := (pow_mul _ _ _).symm
    _ ≤ 2 ^ ((3 * (k + 2) + 1) * (x.length + 1)) :=
        Nat.pow_le_pow_right (by omega) (by nlinarith)

/-- Padded `1`-sparse witness graph `UEWitnessGraph V c cw` for a `UE` verifier `V`. -/
def UEWitnessGraph (V : WProg) (c cw : ℕ) : Lang :=
  let k := max c cw + 4
  fun z =>
    ∃ (x w : Word),
      w.length ≤ ExpBound cw x.length ∧
      ComputesIn V (pairWord x w) [true] (ExpBound c x.length) ∧
      z = pairWord (pairWord x w)
            (List.replicate (uePadLen k (wordToNat x) -
              (encodeUnaryPrefix (pairWord x w)).length) false)

/-- Padding fits: `(encodeUnaryPrefix (pairWord x w)).length ≤ uePadLen (max c cw + 4) (wordToNat x)`
whenever `w.length ≤ ExpBound cw x.length`. -/
theorem uePadLen_fits (c cw : ℕ) (x w : Word) (hw : w.length ≤ ExpBound cw x.length) :
    (encodeUnaryPrefix (pairWord x w)).length ≤ uePadLen (max c cw + 4) (wordToNat x) := by
  have hx : x.length + 2 ≤ 2 ^ (x.length + 1) := by
    induction x.length with
    | zero => decide
    | succ m ih => rw [pow_succ]; have := Nat.one_le_two_pow (n := m + 1); omega
  have hge := uePadLen_ge_exp (max c cw + 4) x
  have hcw : ExpBound cw x.length ≤ 2 ^ ((max c cw + 1) * (x.length + 1)) :=
    expBound_mono (le_max_right c cw) (le_refl _)
  have h1 : 2 ^ (x.length + 1) ≤ 2 ^ ((max c cw + 1) * (x.length + 1)) :=
    Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_left _ (by omega))
  have h2 : 8 * 2 ^ ((max c cw + 1) * (x.length + 1)) ≤
      2 ^ ((max c cw + 4 + 2) * (x.length + 1)) := by
    have heq : 8 * 2 ^ ((max c cw + 1) * (x.length + 1)) =
        2 ^ ((max c cw + 1) * (x.length + 1) + 3) := by rw [pow_add]; ring
    rw [heq]
    exact Nat.pow_le_pow_right (by omega) (by nlinarith)
  simp only [encodeUnaryPrefix_length, pairWord_length]
  omega

/-- Every string in `UEWitnessGraph V c cw` constructed from `(x, w)` has exact length
`uePadLen (max c cw + 4) (wordToNat x)`. -/
theorem ueWitnessGraph_elem_length {c cw : ℕ} {x w : Word}
    (hw : w.length ≤ ExpBound cw x.length) :
    (pairWord (pairWord x w)
      (List.replicate (uePadLen (max c cw + 4) (wordToNat x) -
        (encodeUnaryPrefix (pairWord x w)).length) false)).length =
    uePadLen (max c cw + 4) (wordToNat x) := by
  have hfit := uePadLen_fits c cw x w hw
  simp only [pairWord, List.length_append, List.length_replicate] at hfit ⊢
  omega

/-- **Reverse direction of Allender–Rubinstein Theorem 5 (`1`-sparse `P` is `P`-printable `→ E = UE`):**
if every `1`-sparse language in `P` is `P`-printable, then every language in `UE` lies in `E`. -/
theorem oneSparseP_pPrintable_implies_E_eq_UE
    (hPrint1 : ∀ S : Lang, IsOneSparse S → InP S → IsPPrintable S) :
    ∀ L : Lang, InUE L → InE L := by
  intro L hLUE
  rcases hLUE with ⟨V, c, cw, hVtot, hLiff, hVuniq⟩
  let k := max c cw + 4
  let G : Lang := UEWitnessGraph V c cw
  have hG1 : IsOneSparse G := by
    intro N z₁ z₂ hz₁ hz₂ hGz₁ hGz₂
    rcases hGz₁ with ⟨x₁, w₁, hw₁, hV₁, rfl⟩
    rcases hGz₂ with ⟨x₂, w₂, hw₂, hV₂, rfl⟩
    have hl₁ := ueWitnessGraph_elem_length (c := c) (cw := cw) hw₁
    have hl₂ := ueWitnessGraph_elem_length (c := c) (cw := cw) hw₂
    have hpad_eq : uePadLen (max c cw + 4) (wordToNat x₁) =
        uePadLen (max c cw + 4) (wordToNat x₂) := by rw [← hl₁, ← hl₂, hz₁, hz₂]
    have hx_eq : x₁ = x₂ := wordToNat_inj (uePadLen_inj hpad_eq)
    subst hx_eq
    have hw_eq : w₁ = w₂ := hVuniq x₁ w₁ w₂ hw₁ hw₂ hV₁ hV₂
    subst hw_eq; rfl
  have hGP : InP G := by
    have hPadLenFP : InFP (fun x => natToBin (uePadLen k (wordToNat x))) := by
      have hBase : InFP (fun x => natToBin (2 * (wordToNat x + 2))) := by
        have h1 := inFP_of_eq (inFP_comp (inFP_pair inFP_wordToNatBin (inFP_const (natToBin 2)))
          inFP_natAdd) (fun x => by simp only [evalPrim_natAdd, evalPrim_wordToNatBin, binToNat_natToBin]; rfl)
        exact inFP_of_eq (inFP_comp (inFP_pair (inFP_const (natToBin 2)) h1) inFP_natMul)
          (fun x => by simp only [evalPrim_natMul, binToNat_natToBin])
      have hPow : ∀ e : ℕ, InFP (fun x => natToBin ((2 * (wordToNat x + 2)) ^ e)) := by
        intro e; induction e with
        | zero => exact inFP_of_eq (inFP_const (natToBin 1)) (fun _ => by simp)
        | succ e ih =>
            exact inFP_of_eq (inFP_comp (inFP_pair ih hBase) inFP_natMul)
              (fun x => by simp only [evalPrim_natMul, binToNat_natToBin, pow_succ])
      exact hPow (k + 2)
    let xOf : Word → Word := fun z => evalPrim .fst (evalPrim .fst z)
    let wOf : Word → Word := fun z => evalPrim .snd (evalPrim .fst z)
    let padOf : Word → Word := fun z => evalPrim .snd z
    have hXFP : InFP xOf := inFP_comp inFP_fst inFP_fst
    have hWFP : InFP wOf := inFP_comp inFP_fst inFP_snd
    have hPadFP : InFP padOf := inFP_snd
    let structOk : Word → Bool := fun z =>
      (z == pairWord (pairWord (xOf z) (wOf z)) (padOf z)) &&
      (padOf z).all (!·) &&
      (natToBin z.length == natToBin (uePadLen k (wordToNat (xOf z))))
    have hStructFP : InFP (fun z => boolWord (structOk z)) := by
      have hEq1 := inFP_of_eq (inFP_comp (inFP_pair inFP_id (inFP_pair (inFP_pair hXFP hWFP) hPadFP))
        inFP_eqPair) (fun z => by simp only [evalPrim_eqPair]; rfl)
      have hAllF := inFP_comp hPadFP inFP_isAllFalse
      have hEq2 := inFP_of_eq (inFP_comp (inFP_pair inFP_lenBin (inFP_comp hXFP hPadLenFP))
        inFP_eqPair) (fun z => by simp only [evalPrim_eqPair, evalPrim_lenBin]; rfl)
      refine inFP_of_eq (inFP_if hEq1 (inFP_if hAllF hEq2 (inFP_const [])) (inFP_const []))
        fun z => ?_
      simp only [structOk, evalPrim_isAllFalse]
      by_cases h1 : (z == pairWord (pairWord (xOf z) (wOf z)) (padOf z)) = true <;>
        by_cases h2 : (padOf z).all (!·) = true <;>
        by_cases h3 : (natToBin z.length == natToBin (uePadLen k (wordToNat (xOf z)))) = true <;>
        simp [h1, h2, h3, boolWord]
    have hStructExp : ∀ z, structOk z = true →
        ExpBound cw (xOf z).length ≤ z.length ∧ ExpBound c (xOf z).length ≤ z.length := by
      intro z hz
      simp only [structOk, Bool.and_eq_true, beq_iff_eq] at hz
      have hzl : z.length = uePadLen k (wordToNat (xOf z)) := natToBin_inj hz.2
      have hge := uePadLen_ge_exp k (xOf z)
      have h1 : ExpBound cw (xOf z).length ≤ 2 ^ ((k + 2) * ((xOf z).length + 1)) :=
        Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ (by simp only [k]; omega))
      have h2 : ExpBound c (xOf z).length ≤ 2 ^ ((k + 2) * ((xOf z).length + 1)) :=
        Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ (by simp only [k]; omega))
      omega
    rcases hStructFP with ⟨pSt, cSt, dSt, hpSt⟩
    let pX : WProg := .seq (.prim .fst) (.prim .fst)
    let pW : WProg := .seq (.prim .fst) (.prim .snd)
    let pXW : WProg := .prim .fst
    let pExpW : WProg := .seq (.seq pX (.prim .lenBin)) (expBoundProg cw)
    let pExpC : WProg := .seq (.seq pX (.prim .lenBin)) (expBoundProg c)
    let pWLe : WProg := .seq (.pair (.seq pW (.prim .lenBin)) pExpW) (.prim .natLe)
    let qV : WProg := .seq (.prim .snd) V
    let pSimBud : WProg :=
      .seq (.pair pExpC
        (.seq (.pair (.const (natToBin 4)) (.seq pXW (.prim .lenBin))) (.prim .natMul)))
        (.prim .natAdd)
    let pSimBud2 : WProg := .seq (.pair pSimBud (.const (natToBin 20))) (.prim .natAdd)
    let pSimV : WProg := .sim (.const (encodeProg qV)) pXW pSimBud2
    let pCheckTrue : WProg := .seq (.pair pSimV (.const (true :: [true]))) (.prim .eqPair)
    let pG : WProg := .ifNonEmpty pSt (.ifNonEmpty pWLe pCheckTrue (.const [])) (.const [])
    let CG := cSt + 220 * (c + cw + (encodeProg qV).length + 20)
    let DG := max dSt 2
    have hBoundCG : ∀ (z : Word) (B : ℕ),
        B + 1 ≤ 200 * (c + cw + (encodeProg qV).length + 20) * (z.length + 2) ^ DG →
        PolyBound cSt dSt z.length + B + 1 ≤ PolyBound CG DG z.length := by
      intro z B hB
      have hp1 : (z.length + 2) ^ dSt ≤ (z.length + 2) ^ DG :=
        Nat.pow_le_pow_right (by omega) (le_max_left _ _)
      have ha : (cSt + 1) * (z.length + 2) ^ dSt ≤ (cSt + 1) * (z.length + 2) ^ DG :=
        Nat.mul_le_mul_left _ hp1
      have hCge : (cSt + 1) + 200 * (c + cw + (encodeProg qV).length + 20) ≤ CG + 1 := by
        simp only [CG]; omega
      unfold PolyBound
      calc (cSt + 1) * (z.length + 2) ^ dSt + B + 1
          ≤ (cSt + 1) * (z.length + 2) ^ DG +
            200 * (c + cw + (encodeProg qV).length + 20) * (z.length + 2) ^ DG := by omega
        _ = ((cSt + 1) + 200 * (c + cw + (encodeProg qV).length + 20)) * (z.length + 2) ^ DG := by ring
        _ ≤ (CG + 1) * (z.length + 2) ^ DG := Nat.mul_le_mul_right _ hCge
    refine ⟨pG, CG, DG, fun z => ?_⟩
    have hp2_DG : z.length + 2 ≤ (z.length + 2) ^ DG := by
      simpa using Nat.pow_le_pow_right (by omega : 0 < z.length + 2)
        (le_trans (by omega : 1 ≤ 2) (le_max_right dSt 2))
    have hp3_DG : 1 ≤ (z.length + 2) ^ DG := Nat.one_le_pow _ _ (by omega)
    by_cases hst : structOk z = true
    · obtain ⟨hExpW, hExpC⟩ := hStructExp z hst
      have hstParts : z = pairWord (pairWord (xOf z) (wOf z)) (padOf z) ∧
          (padOf z).all (!·) = true ∧ z.length = uePadLen k (wordToNat (xOf z)) := by
        simp only [structOk, Bool.and_eq_true, beq_iff_eq] at hst
        exact ⟨hst.1.1, hst.1.2, natToBin_inj hst.2⟩
      have hXW_eq : evalPrim .fst z = pairWord (xOf z) (wOf z) := by
        conv_lhs => rw [hstParts.1]; simp [evalPrim]
      have hX_le : (xOf z).length ≤ z.length := by
        have := congrArg List.length hstParts.1; simp only [pairWord_length] at this; omega
      have hW_le : (wOf z).length ≤ z.length := by
        have := congrArg List.length hstParts.1; simp only [pairWord_length] at this; omega
      have hXW_le : (pairWord (xOf z) (wOf z)).length ≤ z.length := by
        have := congrArg List.length hstParts.1; rw [pairWord_length] at this; omega
      have hpXW : ComputesIn pXW z (pairWord (xOf z) (wOf z)) (2 * z.length + 1) := by
        simpa [pXW, hXW_eq] using ComputesIn.prim (op := .fst) (x := z) (b := 2 * z.length + 1)
          (by rw [hXW_eq]; omega)
      have hpX : ComputesIn pX z (xOf z) (4 * z.length + 3) := by
        have h := ComputesIn.prim (op := .fst) (x := pairWord (xOf z) (wOf z))
          (b := 2 * z.length + 1) (by simp only [evalPrim_fst_pair]; omega)
        exact ComputesIn.seq hpXW (by simpa [evalPrim_fst_pair] using h) (by omega)
      have hpW : ComputesIn pW z (wOf z) (4 * z.length + 3) := by
        have h := ComputesIn.prim (op := .snd) (x := pairWord (xOf z) (wOf z))
          (b := 2 * z.length + 1) (by simp only [evalPrim_snd_pair]; omega)
        exact ComputesIn.seq hpXW (by simpa [evalPrim_snd_pair] using h) (by omega)
      have hpXlen : ComputesIn (.seq pX (.prim .lenBin)) z (natToBin (xOf z).length)
          (6 * z.length + 5) := by
        have h := ComputesIn.prim (op := .lenBin) (x := xOf z) (b := 2 * z.length + 1)
          (by have := natToBin_length_le_self (xOf z).length; simp [evalPrim]; omega)
        exact ComputesIn.seq hpX (by simpa [evalPrim] using h) (by omega)
      have hpExpOf : ∀ c0 : ℕ, ComputesIn (.seq (.seq pX (.prim .lenBin)) (expBoundProg c0)) z
          (natToBin (ExpBound c0 (xOf z).length)) (50 * (c0 + 1) * (z.length + 1) + 80) := by
        intro c0
        have h := (expBoundProg_computes c0 (xOf z).length).mono
          (b₂ := 12 * z.length + 12 * (c0 + 1) * (z.length + 1) + 20 * (c0 + 1) + 60) (by
            have := natToBin_length_le_self (xOf z).length
            have hm : 12 * (c0 + 1) * ((xOf z).length + 1) ≤ 12 * (c0 + 1) * (z.length + 1) :=
              Nat.mul_le_mul_left _ (by omega)
            omega)
        exact ComputesIn.seq hpXlen h (by nlinarith)
      have hpExpW : ComputesIn pExpW z (natToBin (ExpBound cw (xOf z).length))
          (50 * (cw + 1) * (z.length + 1) + 80) := hpExpOf cw
      have hpWLe : ComputesIn pWLe z (boolWord (decide ((wOf z).length ≤ ExpBound cw (xOf z).length)))
          (65 * (cw + 1) * (z.length + 1) + 120) := by
        have hwl := ComputesIn.prim (op := .lenBin) (x := wOf z) (b := 2 * z.length + 1)
          (by have := natToBin_length_le_self (wOf z).length; simp [evalPrim]; omega)
        have h1 := ComputesIn.seq hpW (by simpa [evalPrim] using hwl) (b := 6 * z.length + 5) (by omega)
        have h2 := ComputesIn.pair h1 hpExpW (b := 60 * (cw + 1) * (z.length + 1) + 100) (by
          have := natToBin_length_le_self (wOf z).length
          have := natToBin_length_le_self (ExpBound cw (xOf z).length)
          simp [pairWord_length]; nlinarith)
        have h3 := ComputesIn.prim (op := .natLe)
          (x := pairWord (natToBin (wOf z).length) (natToBin (ExpBound cw (xOf z).length)))
          (b := 4 * z.length + 6) (by
            have := natToBin_length_le_self (wOf z).length
            have := natToBin_length_le_self (ExpBound cw (xOf z).length)
            have := boolWord_length_le (decide ((wOf z).length ≤ ExpBound cw (xOf z).length))
            simp [evalPrim_natLe, pairWord_length]; omega)
        exact ComputesIn.seq h2 (by simpa [evalPrim_natLe] using h3) (by nlinarith)
      by_cases hwb : (wOf z).length ≤ ExpBound cw (xOf z).length
      · obtain ⟨b, hbComp⟩ := hVtot (xOf z) (wOf z) hwb
        have hpExpC : ComputesIn pExpC z (natToBin (ExpBound c (xOf z).length))
            (50 * (c + 1) * (z.length + 1) + 80) := hpExpOf c
        set xw := pairWord (xOf z) (wOf z)
        have hXW_le' : xw.length ≤ z.length := hXW_le
        set budV := ExpBound c (xOf z).length + 4 * xw.length + 20
        have hbudV_le : budV ≤ 5 * z.length + 20 := by simp only [budV]; omega
        have hpBud2 : ComputesIn pSimBud2 z (natToBin budV) (135 * (c + 1) * (z.length + 1) + 270) := by
          have h4len : (natToBin 4).length ≤ 4 := natToBin_length_le_self 4
          have h20len : (natToBin 20).length ≤ 20 := natToBin_length_le_self 20
          have hMul4 : ComputesIn (.seq (.pair (.const (natToBin 4)) (.seq pXW (.prim .lenBin))) (.prim .natMul))
              z (natToBin (4 * xw.length)) (20 * z.length + 50) := by
            have hxwL := ComputesIn.prim (op := .lenBin) (x := xw) (b := 2 * z.length + 1) (by
              have := natToBin_length_le_self xw.length; simp only [evalPrim_lenBin]; omega)
            have h1 := ComputesIn.seq hpXW (by simpa [evalPrim_lenBin] using hxwL) (b := 4 * z.length + 3) (by omega)
            have h2 := ComputesIn.pair (ComputesIn.const (w := natToBin 4) (b := 5) (by omega)) h1
              (b := 8 * z.length + 20) (by
                have := natToBin_length_le_self xw.length; simp only [pairWord_length]; omega)
            have h3 := ComputesIn.prim (op := .natMul)
              (x := pairWord (natToBin 4) (natToBin xw.length))
              (b := 10 * z.length + 24) (by
                have := natToBin_length_le_self xw.length
                have := natToBin_length_le_self (4 * xw.length)
                simp only [evalPrim_natMul, binToNat_natToBin, pairWord_length]; omega)
            exact ComputesIn.seq h2 (by simpa [evalPrim_natMul] using h3) (by omega)
          have hAdd1 : ComputesIn pSimBud z
              (natToBin (ExpBound c (xOf z).length + 4 * xw.length))
              (100 * (c + 1) * (z.length + 1) + 170) := by
            have h1 := ComputesIn.pair hpExpC hMul4 (b := 80 * (c + 1) * (z.length + 1) + 145) (by
              have := natToBin_length_le_self (ExpBound c (xOf z).length)
              have := natToBin_length_le_self (4 * xw.length)
              simp only [pairWord_length]; nlinarith)
            have h2 := ComputesIn.prim (op := .natAdd)
              (x := pairWord (natToBin (ExpBound c (xOf z).length)) (natToBin (4 * xw.length)))
              (b := 12 * z.length + 10) (by
                have := natToBin_length_le_self (ExpBound c (xOf z).length)
                have := natToBin_length_le_self (4 * xw.length)
                have := natToBin_length_le_self (ExpBound c (xOf z).length + 4 * xw.length)
                simp only [evalPrim_natAdd, binToNat_natToBin, pairWord_length]; omega)
            exact ComputesIn.seq h1 (by simpa [evalPrim_natAdd] using h2) (by nlinarith)
          have hP2 := ComputesIn.pair hAdd1 (ComputesIn.const (w := natToBin 20) (b := 21) (by omega))
            (b := 115 * (c + 1) * (z.length + 1) + 215) (by
              have := natToBin_length_le_self (ExpBound c (xOf z).length + 4 * xw.length)
              simp only [pairWord_length]; nlinarith)
          have hA2 := ComputesIn.prim (op := .natAdd)
            (x := pairWord (natToBin (ExpBound c (xOf z).length + 4 * xw.length)) (natToBin 20))
            (b := 16 * z.length + 50) (by
              have := natToBin_length_le_self (ExpBound c (xOf z).length + 4 * xw.length)
              have h2' := natToBin_length_le_self budV
              simp only [evalPrim_natAdd, binToNat_natToBin, pairWord_length]
              have : (natToBin (ExpBound c (xOf z).length + 4 * xw.length + 20)).length ≤ budV := h2'
              omega)
          exact ComputesIn.seq hP2 (by simpa [evalPrim_natAdd, budV] using hA2) (by nlinarith)
        have hRunU : runUniv (encodeProg qV) xw budV = some (boolWord b) := by
          have hSnd0 : ComputesIn (.prim .snd) (pairWord [] xw) xw (2 * xw.length + 4) := by
            have h := ComputesIn.prim (op := .snd) (x := pairWord [] xw) (b := 2 * xw.length + 4)
              (by simp only [evalPrim_snd_pair, pairWord_length, List.length_nil]; omega)
            simpa [evalPrim_snd_pair] using h
          have hqComp : ComputesIn qV (pairWord [] xw) (boolWord b) budV :=
            ComputesIn.seq hSnd0 hbComp (by simp only [budV]; omega)
          rcases hqComp with ⟨cost, hcost⟩
          have hdec : decodeProg (encodeProg qV) = some (qV, []) := by
            simpa using decodeProg_encodeProg qV []
          simp [runUniv, hdec, hcost]
        have hpSim : ComputesIn pSimV z (true :: boolWord b)
            (150 * (c + 1) * (z.length + 1) + 4 * (encodeProg qV).length + 310) := by
          have h := ComputesIn.sim
            (ComputesIn.const (w := encodeProg qV) (b := (encodeProg qV).length + 1) (le_refl _))
            hpXW hpBud2
            (b := 150 * (c + 1) * (z.length + 1) + 4 * (encodeProg qV).length + 310) (by nlinarith)
          simpa [pSimV, hRunU, optWord] using h
        have hpCheck : ComputesIn pCheckTrue z (boolWord b)
            (150 * (c + 1) * (z.length + 1) + 4 * (encodeProg qV).length + 340) := by
          have h1 := ComputesIn.pair hpSim (ComputesIn.const (w := true :: [true]) (b := 3) (by simp))
            (b := 150 * (c + 1) * (z.length + 1) + 4 * (encodeProg qV).length + 325) (by
              have := boolWord_length_le b
              simp only [pairWord_length, List.length_cons, List.length_nil]; omega)
          have h2 := ComputesIn.prim (op := .eqPair)
            (x := pairWord (true :: boolWord b) (true :: [true])) (b := 12) (by
              have := boolWord_length_le b
              have := boolWord_length_le (true :: boolWord b == true :: [true])
              simp only [evalPrim_eqPair, pairWord_length, List.length_cons, List.length_nil]; omega)
          have heqb : ((true :: boolWord b) == (true :: [true])) = b := by cases b <;> rfl
          exact ComputesIn.seq h1 (by simpa [evalPrim_eqPair, heqb] using h2) (by omega)
        have hIfInner := ComputesIn.ifTrue (els := .const [])
          (by simpa [hwb, boolWord] using hpWLe) (by rfl) hpCheck
          (b := 160 * (c + cw + 2) * (z.length + 1) + 4 * (encodeProg qV).length + 480) (by nlinarith)
        have hFull : ComputesIn pG z (boolWord b) (PolyBound CG DG z.length) := by
          refine ComputesIn.ifTrue (by simpa [hst, boolWord] using hpSt z) (by rfl) hIfInner ?_
          refine hBoundCG z _ ?_
          set ql := (encodeProg qV).length
          have h0 : 160 * (c + cw + 2) * (z.length + 1) ≤
              160 * (c + cw + 2) * (z.length + 2) ^ DG := Nat.mul_le_mul_left _ (by omega)
          have h1 : 4 * ql + 481 ≤ (4 * ql + 481) * (z.length + 2) ^ DG :=
            Nat.le_mul_of_pos_right _ hp3_DG
          have hrearr : (160 * (c + cw + 2) * (z.length + 1) + 4 * ql + 480) + 1 =
              160 * (c + cw + 2) * (z.length + 1) + (4 * ql + 481) := by omega
          rw [hrearr]
          calc 160 * (c + cw + 2) * (z.length + 1) + (4 * ql + 481)
              ≤ 160 * (c + cw + 2) * (z.length + 2) ^ DG +
                (4 * ql + 481) * (z.length + 2) ^ DG := Nat.add_le_add h0 h1
            _ = (160 * (c + cw + 2) + (4 * ql + 481)) * (z.length + 2) ^ DG := by ring
            _ ≤ 200 * (c + cw + ql + 20) * (z.length + 2) ^ DG :=
                Nat.mul_le_mul_right _ (by clear * -; linarith)
        refine ⟨b, hFull, ?_⟩
        constructor
        · intro hbt
          subst hbt
          refine ⟨xOf z, wOf z, hwb, hbComp, ?_⟩
          have hpadF : padOf z = List.replicate (padOf z).length false := by
            have hall : ∀ u : Word, u.all (!·) = true → u = List.replicate u.length false := by
              intro u; induction u with
              | nil => intro _; rfl
              | cons a as iha =>
                  intro h
                  simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at h
                  rcases h with ⟨rfl, has⟩
                  rw [List.length_cons, List.replicate_succ]
                  exact congrArg (List.cons false) (iha has)
            exact hall (padOf z) hstParts.2.1
          have hpadLen : (padOf z).length =
              uePadLen k (wordToNat (xOf z)) - (encodeUnaryPrefix (pairWord (xOf z) (wOf z))).length := by
            have hl := congrArg List.length hstParts.1
            simp only [pairWord, List.length_append] at hl
            rw [hstParts.2.2] at hl
            exact Nat.eq_sub_of_add_eq' hl.symm
          conv_lhs => rw [hstParts.1, hpadF, hpadLen]
        · rintro ⟨x', w', hw', hV', hz'⟩
          have hxw' : evalPrim .fst z = pairWord x' w' := by
            rw [hz']; exact evalPrim_fst_pair _ _
          have hx' : xOf z = x' := by simp only [xOf, hxw', evalPrim_fst_pair]
          have hw'' : wOf z = w' := by simp only [wOf, hxw', evalPrim_snd_pair]
          have hxw_eq : xw = pairWord x' w' := by simp only [xw, hx', hw'']
          rw [hxw_eq, hx'] at hbComp
          exact (boolWord_eq_true b).1 (ComputesIn.det hbComp hV')
      · have hIfInner := ComputesIn.ifFalse (thn := pCheckTrue) (by simpa [hwb, boolWord] using hpWLe)
          (ComputesIn.const (w := []) (b := 1) (by simp))
          (b := 65 * (cw + 1) * (z.length + 1) + 125) (by omega)
        have hFull : ComputesIn pG z (boolWord false) (PolyBound CG DG z.length) := by
          refine ComputesIn.ifTrue (by simpa [hst, boolWord] using hpSt z) (by rfl) hIfInner ?_
          refine hBoundCG z _ ?_
          have h0 : 65 * (cw + 1) * (z.length + 1) ≤
              65 * (cw + 1) * (z.length + 2) ^ DG := Nat.mul_le_mul_left _ (by omega)
          have h1 : 126 ≤ 126 * (z.length + 2) ^ DG := Nat.le_mul_of_pos_right _ hp3_DG
          calc _ ≤ 65 * (cw + 1) * (z.length + 2) ^ DG + 126 * (z.length + 2) ^ DG := Nat.add_le_add h0 h1
            _ = (65 * (cw + 1) + 126) * (z.length + 2) ^ DG := by ring
            _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
        refine ⟨false, hFull, ?_⟩
        simp only [Bool.false_eq_true, false_iff]
        rintro ⟨x', w', hw', _, hz'⟩
        have hxw' : evalPrim .fst z = pairWord x' w' := by rw [hz']; exact evalPrim_fst_pair _ _
        exact hwb ((by simp only [xOf, hxw', evalPrim_fst_pair] : xOf z = x').symm ▸
          (by simp only [wOf, hxw', evalPrim_snd_pair] : wOf z = w').symm ▸ hw')
    · have hstf : structOk z = false := Bool.eq_false_iff.mpr hst
      have hFull : ComputesIn pG z (boolWord false) (PolyBound CG DG z.length) := by
        refine ComputesIn.ifFalse (by simpa [hstf, boolWord] using hpSt z)
          (ComputesIn.const (w := []) (b := 1) (by simp)) ?_
        exact hBoundCG z 1 (le_trans (by omega) (Nat.le_mul_of_pos_right _ hp3_DG))
      refine ⟨false, hFull, ?_⟩
      simp only [Bool.false_eq_true, false_iff]
      rintro ⟨x', w', hw', _, hz'⟩
      have hxw' : evalPrim .fst z = pairWord x' w' := by rw [hz']; simp only [evalPrim_fst_pair]
      have hx' : xOf z = x' := by simp only [xOf, hxw', evalPrim_fst_pair]
      have hw'' : wOf z = w' := by simp only [wOf, hxw', evalPrim_snd_pair]
      have hpad' : padOf z = List.replicate (uePadLen k (wordToNat x') -
          (encodeUnaryPrefix (pairWord x' w')).length) false := by
        rw [hz']; simp only [padOf, evalPrim_snd_pair]; rfl
      have hst_true : structOk z = true := by
        simp only [structOk, Bool.and_eq_true, beq_iff_eq]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · rw [hx', hw'', hpad']; exact hz'
        · rw [hpad']; simp
        · rw [hx', hz']
          exact congrArg natToBin (ueWitnessGraph_elem_length (c := c) (cw := cw) hw')
      rw [hstf] at hst_true; cases hst_true
  obtain ⟨pPr, cPr, dPr, hpPr⟩ := hPrint1 G hG1 hGP
  let pBase : WProg :=
    .seq (.pair (.const (natToBin 2))
      (.seq (.pair (.prim .wordToNatBin) (.const (natToBin 2))) (.prim .natAdd))) (.prim .natMul)
  let pN : WProg := .seq (.pair pBase (.const (natToBin (k + 2)))) (.prim .natPow)
  let pUn : WProg := .seq pN (.prim .binToUnary)
  let pL : WProg :=
    .seq (.seq (.pair (.seq pUn pPr) pN) (.prim .listFilterLen)) (.prim .listLen)
  let pLBool : WProg := .ifNonEmpty pL (.const [true]) (.const [])
  let CE := (3 * (k + 2) + 1) * (2 * dPr + 3) + cPr + 20 * k + 40
  refine ⟨pLBool, CE, fun x => ?_⟩
  set N := uePadLen k (wordToNat x)
  have hN_le : N ≤ ExpBound (3 * (k + 2)) x.length := uePadLen_le_exp k x
  have hN_pos : 1 ≤ N := by
    have := uePadLen_ge_exp k x; have := Nat.one_le_two_pow (n := (k + 2) * (x.length + 1)); omega
  obtain ⟨Lpr, _, hLpr_mem, hLpr_comp⟩ := hpPr N
  set filt := Lpr.filter (fun z => z.length == N)
  have hfilt_iff : filt.length ≠ 0 ↔ L x := by
    rw [ne_eq, List.length_eq_zero_iff]
    constructor
    · intro hne
      obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil filt hne
      simp only [filt, List.mem_filter, beq_iff_eq] at hz
      rcases ((hLpr_mem z).1 hz.1).2 with ⟨x', w', hw', hV', rfl⟩
      have hl' := ueWitnessGraph_elem_length (c := c) (cw := cw) hw'
      have hx' : x' = x := wordToNat_inj (uePadLen_inj (by rw [← hl', hz.2]))
      rw [hx'] at hw' hV'
      exact (hLiff x).2 ⟨w', hw', hV'⟩
    · intro hLx
      obtain ⟨w, hw, hV⟩ := (hLiff x).1 hLx
      let z := pairWord (pairWord x w)
        (List.replicate (N - (encodeUnaryPrefix (pairWord x w)).length) false)
      have hz_len : z.length = N := ueWitnessGraph_elem_length (c := c) (cw := cw) hw
      have hz_in : z ∈ filt := by
        simp only [filt, List.mem_filter, hLpr_mem, beq_iff_eq]
        exact ⟨⟨le_of_eq hz_len, ⟨x, w, hw, hV, rfl⟩⟩, hz_len⟩
      intro hnil; rw [hnil] at hz_in; cases hz_in
  have hwn_le : (natToBin (wordToNat x)).length ≤ x.length + 1 :=
    natToBin_len_le_of_lt_two_pow (lt_of_le_of_lt (Nat.le_succ _) (wordToNat_bounds x).2)
  have hlen2 : (natToBin (wordToNat x + 2)).length ≤ x.length + 2 :=
    natToBin_len_le_of_lt_two_pow (by
      have := (wordToNat_bounds x).2; have := Nat.one_le_two_pow (n := x.length + 1)
      rw [pow_succ]; omega)
  have hlenB : (natToBin (2 * (wordToNat x + 2))).length ≤ x.length + 3 :=
    natToBin_len_le_of_lt_two_pow (by
      have := (wordToNat_bounds x).2; have := Nat.one_le_two_pow (n := x.length + 1)
      rw [show x.length + 3 = (x.length + 1) + 2 by omega, pow_add]; omega)
  have hNbin_le : (natToBin N).length ≤ N := natToBin_length_le_self N
  have hpBase : ComputesIn pBase x (natToBin (2 * (wordToNat x + 2))) (20 * x.length + 72) := by
    have hW := ComputesIn.prim (op := .wordToNatBin) (x := x) (b := 2 * x.length + 4) (by
      simp [evalPrim_wordToNatBin]; omega)
    have hP1 := ComputesIn.pair (by simpa [evalPrim_wordToNatBin] using hW)
      (ComputesIn.const (w := natToBin 2) (b := 3) (by simp))
      (b := 4 * x.length + 16) (by simp [pairWord_length]; omega)
    have hA1 := ComputesIn.prim (op := .natAdd) (x := pairWord (natToBin (wordToNat x)) (natToBin 2))
      (b := 4 * x.length + 18) (by simp [evalPrim_natAdd, pairWord_length]; omega)
    have hAdd := ComputesIn.seq hP1 (by simpa [evalPrim_natAdd] using hA1) (b := 8 * x.length + 36) (by omega)
    have hP2 := ComputesIn.pair (ComputesIn.const (w := natToBin 2) (b := 3) (by simp)) hAdd
      (b := 10 * x.length + 48) (by simp [pairWord_length]; omega)
    have hM2 := ComputesIn.prim (op := .natMul) (x := pairWord (natToBin 2) (natToBin (wordToNat x + 2)))
      (b := 4 * x.length + 18) (by simp [evalPrim_natMul, pairWord_length]; omega)
    exact ComputesIn.seq hP2 (by simpa [evalPrim_natMul] using hM2) (by omega)
  have hklen : (natToBin (k + 2)).length ≤ k + 2 := natToBin_length_le_self (k + 2)
  have hpN : ComputesIn pN x (natToBin N) (30 * x.length + 4 * k + N + 120) := by
    have h1 := ComputesIn.pair hpBase (ComputesIn.const (w := natToBin (k + 2)) (b := k + 3) (by omega))
      (b := 24 * x.length + 2 * k + 90) (by simp [pairWord_length]; omega)
    have hev : evalPrim .natPow (pairWord (natToBin (2 * (wordToNat x + 2))) (natToBin (k + 2))) =
        natToBin N := by simp [evalPrim, N, uePadLen]
    have h2 := ComputesIn.prim (op := .natPow)
      (x := pairWord (natToBin (2 * (wordToNat x + 2))) (natToBin (k + 2)))
      (b := 2 * x.length + k + N + 16) (by rw [hev]; simp only [pairWord_length]; omega)
    exact ComputesIn.seq h1 (by simpa [hev] using h2) (by omega)
  have hpUn : ComputesIn pUn x (unary N) (30 * x.length + 4 * k + 3 * N + 125) := by
    have h := ComputesIn.prim (op := .binToUnary) (x := natToBin N) (b := 2 * N + 1)
      (by simp [evalPrim, unary_length]; omega)
    exact ComputesIn.seq hpN (by simpa [evalPrim] using h) (by omega)
  have hEL_le : (encodeList Lpr).length ≤ N + PolyBound cPr dPr N := by
    simpa [unary_length] using hLpr_comp.output_len_le
  have hEF_le : (encodeList filt).length ≤ N + PolyBound cPr dPr N :=
    le_trans (encodeList_filter_length_le Lpr _) hEL_le
  have hFL_le : (natToBin filt.length).length ≤ N + PolyBound cPr dPr N := by
    have := natToBin_length_le_self filt.length; have := two_mul_length_le_encodeList filt; omega
  have hpL : ComputesIn pL x (natToBin filt.length)
      (60 * x.length + 8 * k + 14 * N + 8 * PolyBound cPr dPr N + 290) := by
    have h1 := ComputesIn.seq hpUn hLpr_comp
      (b := 30 * x.length + 4 * k + 3 * N + PolyBound cPr dPr N + 130) (by omega)
    have h2 := ComputesIn.pair h1 hpN
      (b := 60 * x.length + 8 * k + 7 * N + 3 * PolyBound cPr dPr N + 260)
      (by simp [pairWord_length]; omega)
    have h3 := ComputesIn.prim (op := .listFilterLen) (x := pairWord (encodeList Lpr) (natToBin N))
      (b := 4 * N + 3 * PolyBound cPr dPr N + 4) (by
        simp only [evalPrim, unpairWord_pairWord, decodeList_encodeList, binToNat_natToBin,
          pairWord_length]
        have hflEq : (encodeList (Lpr.filter (fun w => w.length == N))).length = (encodeList filt).length := rfl
        omega)
    have h4 := ComputesIn.seq h2 (by simpa [evalPrim, filt] using h3)
      (b := 60 * x.length + 8 * k + 11 * N + 6 * PolyBound cPr dPr N + 275) (by omega)
    have h5 := ComputesIn.prim (op := .listLen) (x := encodeList filt)
      (b := 2 * N + 2 * PolyBound cPr dPr N + 1) (by
        simp only [evalPrim, decodeList_encodeList]; omega)
    exact ComputesIn.seq h4 (by simpa [evalPrim] using h5) (by omega)
  have hTotalLe : 60 * x.length + 8 * k + 14 * N + 8 * PolyBound cPr dPr N + 300 ≤
      ExpBound CE x.length := by
    set A := 3 * (k + 2) + 1
    set B := x.length + 1
    have hA : 1 ≤ A := by simp only [A]; omega
    have hB : 1 ≤ B := by simp only [B]; omega
    have hN_le' : N ≤ 2 ^ (A * B) := hN_le
    set E0 := 2 ^ ((cPr + 1) + A * (2 * dPr + 1) * B)
    have hPB : PolyBound cPr dPr N ≤ E0 := by
      have hN2 : N + 2 ≤ 2 ^ (A * B + 1) := by
        rw [pow_succ]
        have hpos : 2 ≤ 2 ^ (A * B) := by
          simpa using Nat.pow_le_pow_right (by omega : 0 < 2) (Nat.mul_pos hA hB)
        omega
      have hpow : (N + 2) ^ dPr ≤ 2 ^ ((A * B + 1) * dPr) := by
        calc (N + 2) ^ dPr ≤ (2 ^ (A * B + 1)) ^ dPr := Nat.pow_le_pow_left hN2 dPr
          _ = _ := (pow_mul _ _ _).symm
      unfold PolyBound
      calc (cPr + 1) * (N + 2) ^ dPr
          ≤ 2 ^ (cPr + 1) * 2 ^ ((A * B + 1) * dPr) :=
            Nat.mul_le_mul (le_of_lt Nat.lt_two_pow_self) hpow
        _ = 2 ^ ((cPr + 1) + (A * B + 1) * dPr) := (pow_add _ _ _).symm
        _ ≤ E0 := Nat.pow_le_pow_right (by omega) (by
            have hAB : 1 ≤ A * B := Nat.mul_pos hA hB
            have : (A * B + 1) * dPr ≤ 2 * (A * B) * dPr :=
              Nat.mul_le_mul_right dPr (by omega)
            have : 2 * (A * B) * dPr ≤ A * (2 * dPr + 1) * B := by
              calc 2 * (A * B) * dPr = A * (2 * dPr) * B := by ring
                _ ≤ A * (2 * dPr + 1) * B := Nat.mul_le_mul_right B (Nat.mul_le_mul_left A (by omega))
            omega)
    have hN_E0 : N ≤ E0 := le_trans hN_le' (Nat.pow_le_pow_right (by omega) (by
      have : A * B ≤ A * (2 * dPr + 1) * B := by
        calc A * B = A * 1 * B := by ring
          _ ≤ A * (2 * dPr + 1) * B := Nat.mul_le_mul_right B (Nat.mul_le_mul_left A (by omega))
      omega))
    have hx_E0 : x.length ≤ E0 := le_trans (le_of_lt Nat.lt_two_pow_self)
      (Nat.pow_le_pow_right (by omega) (by
        have : B ≤ A * (2 * dPr + 1) * B := by
          have : 1 ≤ A * (2 * dPr + 1) := Nat.mul_pos hA (by omega)
          calc B = 1 * B := (Nat.one_mul B).symm
            _ ≤ A * (2 * dPr + 1) * B := Nat.mul_le_mul_right B this
        omega))
    have hk_le : 8 * k + 300 ≤ 2 ^ (k + 12) := by
      have h1 : 8 * k + 300 ≤ 308 * 2 ^ k := by
        have := Nat.lt_two_pow_self (n := k); have := Nat.one_le_two_pow (n := k); omega
      have h2 : 308 * 2 ^ k ≤ 2 ^ 12 * 2 ^ k := Nat.mul_le_mul_right _ (by decide)
      rw [← pow_add, Nat.add_comm] at h2; omega
    have h2p : 82 + 2 ^ (k + 12) ≤ 2 ^ (k + 16) := by
      have h1 : 82 ≤ 2 ^ (k + 12) := le_trans (by decide : 82 ≤ 2 ^ 12)
        (Nat.pow_le_pow_right (by omega) (by omega))
      have h2 : 2 * 2 ^ (k + 12) ≤ 2 ^ (k + 16) := by
        have hstep : 2 * 2 ^ (k + 12) = 2 ^ (k + 13) := by
          rw [show k + 13 = (k + 12) + 1 by omega, pow_succ 2 (k + 12), Nat.mul_comm]
        rw [hstep]; exact Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hSum : 60 * x.length + 8 * k + 14 * N + 8 * PolyBound cPr dPr N + 300 ≤
        2 ^ (k + 16) * E0 := by
      have h2 : 8 * k + 300 ≤ 2 ^ (k + 12) * E0 := le_trans hk_le (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
      calc 60 * x.length + 8 * k + 14 * N + 8 * PolyBound cPr dPr N + 300
          = (60 * x.length + 14 * N + 8 * PolyBound cPr dPr N) + (8 * k + 300) := by omega
        _ ≤ 82 * E0 + 2 ^ (k + 12) * E0 := Nat.add_le_add (by omega) h2
        _ = (82 + 2 ^ (k + 12)) * E0 := by ring
        _ ≤ 2 ^ (k + 16) * E0 := Nat.mul_le_mul_right E0 h2p
    refine le_trans hSum ?_
    unfold ExpBound E0; rw [← pow_add, show x.length + 1 = B from rfl]
    exact Nat.pow_le_pow_right (by omega) (by
      have hCE : (CE + 1) * B = A * (2 * dPr + 3) * B + (cPr + 20 * k + 41) * B := by
        simp only [CE, A]; ring
      have : (k + 16) + (cPr + 1) ≤ (cPr + 20 * k + 41) * B := by nlinarith
      have : A * (2 * dPr + 1) * B ≤ A * (2 * dPr + 3) * B :=
        Nat.mul_le_mul_right B (Nat.mul_le_mul_left A (by omega))
      omega)
  cases hfl : filt.length with
  | zero =>
      refine ⟨false, ?_, by simp only [Bool.false_eq_true, false_iff]; intro hLx; exact hfilt_iff.2 hLx hfl⟩
      exact ComputesIn.ifFalse (by simpa [hfl] using hpL)
        (ComputesIn.const (w := []) (b := 1) (by simp)) (by omega)
  | succ m =>
      have hne : (natToBin (m + 1)).isEmpty = false := by
        rw [natToBin_pos (by omega)]; rfl
      refine ⟨true, ?_, by simp only [true_iff]; exact hfilt_iff.1 (by omega)⟩
      exact ComputesIn.ifTrue (by simpa [hfl] using hpL) hne
        (ComputesIn.const (w := [true]) (b := 2) (by simp)) (by omega)

/-- **Flagship Theorem 3 (Allender & Rubinstein 1988, Theorem 5):**
`E = UE` holds if and only if every `1`-sparse language in `P` is `P`-printable. -/
theorem ar88_E_eq_UE_iff_oneSparseP_pPrintable :
    (∀ L : Lang, InUE L ↔ InE L) ↔
    (∀ S : Lang, IsOneSparse S → InP S → IsPPrintable S) :=
  ⟨fun h => E_eq_UE_implies_oneSparseP_pPrintable (fun L hL => (h L).1 hL),
   fun h L => ⟨oneSparseP_pPrintable_implies_E_eq_UE h L, inE_implies_inUE⟩⟩

/-- Unary existence language for `P = UP` corollary: `{ unary n | ∃ w, |w| = n ∧ S w }`. -/
def ExistUnaryLang (S : Lang) : Lang :=
  fun u => ∃ n : ℕ, u = unary n ∧ ∃ w : Word, w.length = n ∧ S w

/-- Unary bit-extraction language for `P = UP` corollary:
`{ pairWord (unary n) (natToBin j) | ∃ w, |w| = n ∧ S w ∧ w[j]? = some true }`. -/
def BitUnaryLang (S : Lang) : Lang :=
  fun u => ∃ n j : ℕ, u = pairWord (unary n) (natToBin j) ∧
    ∃ w : Word, w.length = n ∧ S w ∧ w[j]? = some true

/-- For any `1`-sparse `S ∈ P`, `ExistUnaryLang S` lies in `UP`. -/
theorem existUnaryLang_inUP {S : Lang} (h1 : IsOneSparse S) (hP : InP S) :
    InUP (ExistUnaryLang S) := by
  obtain ⟨decS, hdecSFP, hdecSIff⟩ := (inP_iff_inFP_bool S).1 hP
  let ver : Word → Bool := fun z =>
    let u := evalPrim .fst z
    let w := evalPrim .snd z
    u.all id && (natToBin u.length == natToBin w.length) && decS w
  have hverFP : InFP (fun z => boolWord (ver z)) := by
    have hAllT := inFP_comp inFP_fst inFP_isAllTrue
    have hEqL := inFP_of_eq (inFP_comp (inFP_pair (inFP_comp inFP_fst inFP_lenBin)
      (inFP_comp inFP_snd inFP_lenBin)) inFP_eqPair)
      (fun z => by simp only [evalPrim_eqPair, evalPrim_lenBin]; rfl)
    refine inFP_of_eq (inFP_if hAllT (inFP_if hEqL (inFP_comp inFP_snd hdecSFP) (inFP_const []))
      (inFP_const [])) fun z => ?_
    simp only [ver, evalPrim_isAllTrue]
    by_cases h1' : (evalPrim .fst z).all id = true <;>
      by_cases h2' : (natToBin (evalPrim .fst z).length == natToBin (evalPrim .snd z).length) = true <;>
      by_cases h3' : decS (evalPrim .snd z) = true <;>
      simp [h1', h2', h3', boolWord]
  rcases hverFP with ⟨V, cV, dV, hV⟩
  refine ⟨V, (cV + 1) * 4 ^ dV, dV, 0, 1, ?_, ?_, ?_⟩
  · intro u w hw; exact ⟨ver (pairWord u w), (hV (pairWord u w)).mono (polyBound_pair_poly_le cV dV u w hw)⟩
  · intro u
    constructor
    · rintro ⟨n, rfl, w, hwl, hSw⟩
      have hwb : w.length ≤ PolyBound 0 1 (unary n).length := by simp [PolyBound]; omega
      refine ⟨w, hwb, ?_⟩
      have hvt : ver (pairWord (unary n) w) = true := by
        simp [ver, evalPrim, hwl, (hdecSIff w).2 hSw]
      simpa [hvt, boolWord] using (hV _).mono (polyBound_pair_poly_le cV dV _ w hwb)
    · rintro ⟨w, hwb, hw⟩
      have hvt := (boolWord_eq_true _).1
        (ComputesIn.det ((hV _).mono (polyBound_pair_poly_le cV dV u w hwb)) hw)
      simp only [ver, evalPrim, unpairWord_pairWord, Bool.and_eq_true, beq_iff_eq, hdecSIff] at hvt
      exact ⟨u.length, eq_unary_of_all_id hvt.1.1, w, (natToBin_inj hvt.1.2).symm, hvt.2⟩
  · intro u w₁ w₂ hw₁ hw₂ h1a h2a
    have hd1 := (boolWord_eq_true _).1
      (ComputesIn.det ((hV _).mono (polyBound_pair_poly_le cV dV u w₁ hw₁)) h1a)
    have hd2 := (boolWord_eq_true _).1
      (ComputesIn.det ((hV _).mono (polyBound_pair_poly_le cV dV u w₂ hw₂)) h2a)
    simp only [ver, evalPrim, unpairWord_pairWord, Bool.and_eq_true, beq_iff_eq, hdecSIff] at hd1 hd2
    exact h1 u.length w₁ w₂ (natToBin_inj hd1.1.2).symm (natToBin_inj hd2.1.2).symm hd1.2 hd2.2

/-- For any `1`-sparse `S ∈ P`, `BitUnaryLang S` lies in `UP`. -/
theorem bitUnaryLang_inUP {S : Lang} (h1 : IsOneSparse S) (hP : InP S) :
    InUP (BitUnaryLang S) := by
  obtain ⟨decS, hdecSFP, hdecSIff⟩ := (inP_iff_inFP_bool S).1 hP
  let ver : Word → Bool := fun z =>
    let u := evalPrim .fst z
    let w := evalPrim .snd z
    let j := binToNat (evalPrim .snd u)
    (u == pairWord (unary w.length) (natToBin j)) && (w[j]? == some true) && decS w
  have hverFP : InFP (fun z => boolWord (ver z)) := by
    have hJB := inFP_comp inFP_fst inFP_snd
    have hJNorm := inFP_of_eq (inFP_comp (inFP_pair hJB (inFP_const (natToBin 0))) inFP_natAdd)
      (fun z => by simp only [evalPrim_natAdd, binToNat_natToBin, Nat.add_zero]; rfl)
    have hEqU := inFP_of_eq (inFP_comp (inFP_pair inFP_fst
      (inFP_pair (inFP_comp inFP_snd inFP_lenUnary) hJNorm)) inFP_eqPair)
      (fun z => by simp only [evalPrim_eqPair, evalPrim_lenUnary]; rfl)
    have hBit := inFP_of_eq (inFP_comp (inFP_pair inFP_snd hJB) inFP_getBitPair)
      (fun z => by simp only [evalPrim_getBitPair]; rfl)
    refine inFP_of_eq (inFP_if hEqU (inFP_if hBit (inFP_comp inFP_snd hdecSFP) (inFP_const []))
      (inFP_const [])) fun z => ?_
    simp only [ver]
    cases (evalPrim .fst z == pairWord (unary (evalPrim .snd z).length)
        (natToBin (binToNat (evalPrim .snd (evalPrim .fst z))))) <;>
      cases ((evalPrim .snd z)[binToNat (evalPrim .snd (evalPrim .fst z))]? == some true) <;>
      cases decS (evalPrim .snd z) <;> simp [boolWord]
  rcases hverFP with ⟨V, cV, dV, hV⟩
  refine ⟨V, (cV + 1) * 4 ^ dV, dV, 0, 1, ?_, ?_, ?_⟩
  · intro u w hw; exact ⟨ver (pairWord u w), (hV (pairWord u w)).mono (polyBound_pair_poly_le cV dV u w hw)⟩
  · intro u
    refine ⟨?_, ?_⟩
    · rintro ⟨n, j, rfl, w, hwl, hSw, hbit⟩
      have hwb : w.length ≤ PolyBound 0 1 (pairWord (unary n) (natToBin j)).length := by
        simp [PolyBound, pairWord_length]; omega
      refine ⟨w, hwb, ?_⟩
      have hvt : ver (pairWord (pairWord (unary n) (natToBin j)) w) = true := by
        simp [ver, evalPrim, hwl, hbit, (hdecSIff w).2 hSw]
      simpa [hvt, boolWord] using (hV _).mono (polyBound_pair_poly_le cV dV _ w hwb)
    · rintro ⟨w, hwb, hw⟩
      have hvt := (boolWord_eq_true _).1
        (ComputesIn.det ((hV _).mono (polyBound_pair_poly_le cV dV u w hwb)) hw)
      simp only [ver, evalPrim, unpairWord_pairWord, Bool.and_eq_true, beq_iff_eq, hdecSIff] at hvt
      exact ⟨w.length, binToNat (evalPrim .snd u), hvt.1.1, w, rfl, hvt.2, hvt.1.2⟩
  · intro u w₁ w₂ hw₁ hw₂ h1a h2a
    have hd1 := (boolWord_eq_true _).1 (ComputesIn.det ((hV _).mono (polyBound_pair_poly_le cV dV u w₁ hw₁)) h1a)
    have hd2 := (boolWord_eq_true _).1 (ComputesIn.det ((hV _).mono (polyBound_pair_poly_le cV dV u w₂ hw₂)) h2a)
    simp only [ver, evalPrim, unpairWord_pairWord, Bool.and_eq_true, beq_iff_eq, hdecSIff] at hd1 hd2
    exact h1 w₁.length w₁ w₂ rfl (unary_inj (pairWord_inj (hd1.1.1.symm.trans hd2.1.1)).1).symm hd1.2 hd2.2

/-- **Corollary (Allender & Rubinstein 1988):**
`P = UP` implies that every `1`-sparse language in `P` is `P`-printable. -/
theorem ar88_P_eq_UP_implies_oneSparseP_pPrintable
    (hPUP : ∀ L : Lang, InUP L → InP L) :
    ∀ S : Lang, IsOneSparse S → InP S → IsPPrintable S := by
  intro S h1 hSP
  obtain ⟨exFn, hexFP, hexIff⟩ := (inP_iff_inFP_bool _).1 (hPUP _ (existUnaryLang_inUP h1 hSP))
  obtain ⟨bitFn, hbitFP, hbitIff⟩ := (inP_iff_inFP_bool _).1 (hPUP _ (bitUnaryLang_inUP h1 hSP))
  refine pPrintable_of_unary_exist_and_bit h1 hexFP ?_ hbitFP ?_
  · intro k; rw [hexIff]; simp only [ExistUnaryLang]
    exact ⟨fun ⟨_, hn, w, hwl, hSw⟩ => ⟨w, (unary_inj hn) ▸ hwl, hSw⟩,
      fun ⟨w, hwl, hSw⟩ => ⟨k, rfl, w, hwl, hSw⟩⟩
  · intro k j _; rw [hbitIff]; simp only [BitUnaryLang]
    exact ⟨fun ⟨_, _, hp, w, hwl, hSw, hb⟩ =>
        let ⟨hn, hj⟩ := pairWord_inj hp; ⟨w, (unary_inj hn) ▸ hwl, hSw, (natToBin_inj hj) ▸ hb⟩,
      fun ⟨w, hwl, hSw, hb⟩ => ⟨k, j, rfl, w, hwl, hSw, hb⟩⟩

end PNP.AR88TallyIsomorphismAndUECore


