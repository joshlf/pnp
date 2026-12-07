/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.LLS74PolyReducibilityLatticeCore
import PNP.LLS74ExpDiagonalSeparationCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Complete LLS 1974 Reducibility Lattice, Closure Contrasts, and Sharpness Witnesses

This module assembles the complete structural theorem of Ladner, Lynch, and Selman
(*"Comparison of polynomial-time reducibilities"*, 6th Annual ACM STOC '74, pp. 110–121,
`doi:10.1145/800119.803891`; journal *Theor. Comput. Sci.* 1(2):103–123, 1975) together with its
structural complexity contrasts (`P` collapse and `NP` closure) and concrete sharpness witnesses:

1. **Structural Collapse on `P` (`all_poly_reducibilities_collapse_on_P`) and Trivial-Target
   Sharpness (`red1TT_not_redM_const_targets`):** For any `A ∈ P` and any non-trivial target `B`
   (`∃ b₀ b₁, B b₀ = false ∧ B b₁ = true`), all eight polynomial-time reducibilities (`m`, `1-tt`,
   `ctt`, `dtt`, `btt`, `pos`, `tt`, `T`) hold simultaneously and therefore coincide on `(A, B)`.
   Conversely, omitting non-triviality breaks `m` already on constant languages in `P` (`Σ*` vs `∅`).
2. **`NP` Closure Contrast (`inNP_closed_redPosTT`, `np_closed_1tt_iff_np_eq_conp`,
   `np_closed_btt_iff_np_eq_conp`, `np_closed_tt_iff_np_eq_conp`, `np_closed_T_implies_np_eq_conp`):**
   `NP` is unconditionally closed downward under `≤_{pos}^p` (and hence under `≤_m^p`, `≤_{ctt}^p`,
   and `≤_{dtt}^p`), whereas closure of `NP` under `≤_{1-tt}^p`, `≤_{btt}^p`, or `≤_{tt}^p` is
   equivalent to `NP = co-NP` (and closure under `≤_T^p` implies `NP = co-NP`).
3. **Flagship Theorem 2 — Unified Complete Hasse Diagram in `E`
   (`lls74_complete_reducibility_lattice_in_E`):** Combines all preorder laws and inclusions from
   `PNP.LLS74PolyReducibilityLatticeCore` with all unconditional `E`-diagonal separations from
   `PNP.LLS74ExpDiagonalSeparationCore`, classifying every ordered pair among the eight
   reducibilities `{m, 1-tt, ctt, dtt, btt, pos, tt, T}` plus the infinite strict `k-tt ⊊ (k+1)-tt`
   hierarchy.
4. **Flagship Theorem 3 — Sharpness Counterexamples and Kernel-Checked `decide` Witnesses:**
   - `ktt_not_transitive_for_2`: concrete languages `A, B, C ∈ E` with `RedKTT 2 A B`,
     `RedKTT 2 B C`, `¬ RedKTT 2 A C`, and `¬ RedKTT 3 A C`, paired with the finite `XOR₄`
     adversary witness (`xor4_two_stage_not_three_query`).
   - Depth-3 (`n = 3`, `8` leaves) adaptive-vs-nonadaptive pointer-chasing witness: concrete
     trace checks by `rfl`/`decide` plus a universal adversary proof (`nonadaptive_4query_fails_depth3`)
     showing any 4 non-adaptive queries miss a leaf that flips the adaptive pointer chase.
   - Concrete `decide` witnesses (`lls74_concrete_table_witnesses`) verifying `m`, all four `1-tt`
     tables, `ctt`, `dtt`, `pos` monotonicity, `tt` XOR tables, and 2-query polarity flips on 3-bit
     strings.

**Scope.** All results operate on the concrete clocked `LLSProg` model of
`PNP.LLS74PolyReducibilityLatticeCore` with zero axioms beyond standard Lean foundations
(`[propext, Classical.choice, Quot.sound]`). Open questions such as `P ≠ NP`, `NP ≠ co-NP`, and
whether `≤_m^p` separates from `≤_T^p` inside `NP` are not claimed.
-/

namespace PNP.LLS74CompleteLatticeAndSharpnessTheorem

open PNP.LLS74PolyReducibilityLatticeCore PNP.LLS74ExpDiagonalSeparationCore

/-! ## Section 1: Structural Collapse on `P`, Downward Closure, and Trivial-Target Sharpness -/

/-- Every language in `P` many-one reduces to any non-trivial target language `B`
(`∃ b₀ b₁, B b₀ = false ∧ B b₁ = true`). -/
theorem inP_redM_of_nontrivial {A B : Lang} (hA : InP A)
    (hb : ∃ b₀ b₁ : Word, B b₀ = false ∧ B b₁ = true) : RedM A B := by
  obtain ⟨f, hf, hfeq⟩ := hA
  obtain ⟨b₀, b₁, hb₀, hb₁⟩ := hb
  refine ⟨fun x => if wordToBool (f x) then b₁ else b₀,
    polyFn_ite hf (polyFn_const b₁) (polyFn_const b₀), fun x => ?_⟩
  rw [← hfeq x]
  cases h : wordToBool (f x) with
  | false => simp [h, hb₀]
  | true => simp [h, hb₁]

/-- `P` is closed downward under `≤_m^p`. -/
theorem inP_closed_redM {A B : Lang} (hred : RedM A B) (hB : InP B) : InP A := by
  obtain ⟨f, hf, hfeq⟩ := hred
  obtain ⟨g, hg, hgeq⟩ := hB
  exact ⟨fun x => g (f x), polyFn_comp hg hf, fun x => by rw [hgeq (f x), hfeq x]⟩

/-- `P` is closed downward under general non-adaptive truth-table reducibility `≤_{tt}^p`. -/
theorem inP_closed_redTT {A B : Lang} (hred : RedTT A B) (hB : InP B) : InP A := by
  obtain ⟨Q, E, hQ, hE, hA⟩ := hred
  obtain ⟨g, hg, hgeq⟩ := hB
  let stepB : Word → Word → Word → Word := fun acc q _ => wordToBool (g q) :: acc
  have hstepB : PolyFn (fun p => stepB (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    have hacc := polyFn_fst polyFn_id
    have hq := polyFn_fst (polyFn_snd polyFn_id)
    have h := polyFn_ite (polyFn_comp hg hq) (polyFn_consBit true hacc) (polyFn_consBit false hacc)
    convert h using 1; funext p
    cases h' : wordToBool (g (fstWord (sndWord p))) <;> simp [stepB, h']
  have hfold_eq : ∀ (qs : List Word) (acc : Word) (x : Word),
      qs.foldl (fun a q => stepB a q x) acc = (qs.map (fun q => wordToBool (g q))).reverse ++ acc := by
    intro qs; induction qs with
    | nil => intro _ _; simp
    | cons q qs ih =>
        intro acc x; simp only [List.foldl_cons, stepB, List.map_cons, List.reverse_cons,
          List.append_assoc, List.singleton_append]
        exact ih (wordToBool (g q) :: acc) x
  obtain ⟨cQ, hcQ⟩ := polyFn_length_bound hQ
  have hmapRev : PolyFn (fun x => ((decodeWordList (Q x)).map (fun q => wordToBool (g q))).reverse) := by
    have hfold := polyFn_wordListFold hQ (polyFn_const []) hstepB ⟨cQ, fun x k _ => by
      rw [hfold_eq _ [] x]; simp only [List.append_nil, List.length_reverse, List.length_map, List.length_take]
      exact le_trans (Nat.min_le_right _ _) (le_trans (decodeWordList_length_le (Q x)) (hcQ x))⟩
    convert hfold using 1; funext x; rw [hfold_eq _ [] x]; simp
  have hmap : PolyFn (fun x => (decodeWordList (Q x)).map (fun q => wordToBool (g q))) := by
    have h := polyFn_rev hmapRev
    convert h using 1; funext x; simp
  refine ⟨fun x => E (pairWord x ((decodeWordList (Q x)).map (fun q => wordToBool (g q)))),
    polyFn_comp hE (polyFn_pair polyFn_id hmap), fun x => ?_⟩
  have hcongr : (decodeWordList (Q x)).map (fun q => wordToBool (g q)) = (decodeWordList (Q x)).map B := by
    apply List.map_congr_left; intro q _; exact hgeq q
  dsimp only; rw [hcongr, ← hA x]

/-- **Structural Collapse on `P`:** Whenever `A ∈ P` and `B` is non-trivial (`∅ ≠ B ≠ Σ*`), every
one of the eight polynomial-time reducibilities holds between `A` and `B`, so all eight collapse
to a single equivalence class on non-trivial languages in `P`. -/
theorem all_poly_reducibilities_collapse_on_P {A B : Lang} (hA : InP A)
    (hB_nontriv : ∃ b₀ b₁ : Word, B b₀ = false ∧ B b₁ = true) :
    (RedM A B ∧ Red1TT A B ∧ RedCTT A B ∧ RedDTT A B ∧
     RedBTT A B ∧ RedPosTT A B ∧ RedTT A B ∧ RedT A B) ∧
    (RedM A B ↔ RedT A B) ∧
    (RedM A B ↔ Red1TT A B) ∧
    (RedCTT A B ↔ RedDTT A B) ∧
    (RedBTT A B ↔ RedPosTT A B) ∧
    (RedPosTT A B ↔ RedTT A B) := by
  have hm : RedM A B := inP_redM_of_nontrivial hA hB_nontriv
  have h1 : Red1TT A B := redM_to_red1TT hm
  have hc : RedCTT A B := redM_to_redCTT hm
  have hd : RedDTT A B := redM_to_redDTT hm
  have hb : RedBTT A B := red1TT_to_redBTT h1
  have hp : RedPosTT A B := redCTT_to_redPosTT hc
  have htt : RedTT A B := redPosTT_to_redTT hp
  have ht : RedT A B := redTT_to_redT htt
  exact ⟨⟨hm, h1, hc, hd, hb, hp, htt, ht⟩,
    ⟨fun _ => ht, fun _ => hm⟩, ⟨fun _ => h1, fun _ => hm⟩,
    ⟨fun _ => hd, fun _ => hc⟩, ⟨fun _ => hp, fun _ => hb⟩, ⟨fun _ => htt, fun _ => hp⟩⟩

/-- **Trivial-Target Sharpness for `P`-Collapse:** Dropping non-triviality breaks `≤_m^p` even on
constant languages in `P`: `Σ* ≤_{1-tt}^p ∅` while `¬(Σ* ≤_m^p ∅)`. -/
theorem red1TT_not_redM_const_targets :
    InP (fun _ => true) ∧ InP (fun _ => false) ∧
    Red1TT (fun _ => true) (fun _ => false) ∧ ¬ RedM (fun _ => true) (fun _ => false) := by
  refine ⟨⟨fun _ => [true], polyFn_const [true], fun _ => rfl⟩,
    ⟨fun _ => [], polyFn_const [], fun _ => rfl⟩,
    ⟨fun _ => [], fun _ => encodeOneBitTable .const1, polyFn_const [], polyFn_const _,
      fun _ => rfl⟩, ?_⟩
  rintro ⟨f, _, hf⟩
  have h0 := hf []
  simp at h0

/-! ## Section 2: `NP` Downward Closure Under `≤_{pos}^p` vs. `NP = co-NP` Barrier -/

/-- Unary padding word of exact length `x.length ^ c`. -/
def powPadWord : Nat → Word → Word
  | 0, _ => [false]
  | c + 1, x => List.replicate (x.length ^ (c + 1)) false

/-- Length of `powPadWord c x` is `x.length ^ c`. -/
@[simp] theorem powPadWord_length (c : Nat) (x : Word) : (powPadWord c x).length = x.length ^ c := by
  cases c <;> simp [powPadWord]

/-- `powPadWord c` is `PolyFn` for every fixed exponent `c`. -/
theorem polyFn_powPadWord (c : Nat) : PolyFn (powPadWord c) := by
  induction c with
  | zero => exact polyFn_const [false]
  | succ c ih =>
      obtain ⟨cp, hcp⟩ := polyFn_length_bound ih
      obtain ⟨c1, hc1⟩ := polyBound_mul_le 1 cp
      let stepP : Word → Bool → Word → Word := fun acc _ x => acc ++ powPadWord c x
      have hstepP : PolyFn (fun p => stepP (fstWord p) (wordToBool (fstWord (sndWord p))) (sndWord (sndWord p))) :=
        polyFn_append (polyFn_fst polyFn_id) (polyFn_comp ih (polyFn_snd (polyFn_snd polyFn_id)))
      have hfold_eq : ∀ (bs : Word) (x : Word) (m : Nat),
          bs.foldl (fun acc b => stepP acc b x) (List.replicate m false) =
            List.replicate (m + bs.length * x.length ^ c) false := by
        intro bs; induction bs with
        | nil => intro _ _; simp
        | cons b bs ih' =>
            intro x m
            rw [List.foldl_cons]
            have houter : stepP (List.replicate m false) b x = List.replicate (m + x.length ^ c) false := by
              have hpw : powPadWord c x = List.replicate (x.length ^ c) false := by cases c <;> rfl
              dsimp only [stepP]; rw [hpw, ← List.replicate_add]
            rw [houter, ih', List.length_cons]
            congr 1; ring
      have hfold := polyFn_bitFold polyFn_id (polyFn_const []) hstepP ⟨c1, fun x k _ => by
        have h0 := hfold_eq (x.take k) x 0
        simp only [List.replicate_zero, Nat.zero_add] at h0
        rw [h0, List.length_replicate]
        have hk : (x.take k).length ≤ polyBound 1 x.length := by
          simp only [List.length_take, polyBound, Nat.pow_one]; omega
        have hp : x.length ^ c ≤ polyBound cp x.length := by
          simpa using hcp x
        exact le_trans (Nat.mul_le_mul hk hp) (hc1 x.length)⟩
      convert hfold using 1; funext x
      have h0 := hfold_eq x x 0
      simp only [List.replicate_zero, Nat.zero_add] at h0
      rw [h0]; simp only [powPadWord, Nat.pow_succ']

/-- Unary padding word of exact length `polyBound c x.length = x.length ^ c + c`. -/
def polyBoundWord (c : Nat) (x : Word) : Word :=
  powPadWord c x ++ List.replicate c false

/-- Exact length of `polyBoundWord c x`. -/
@[simp] theorem polyBoundWord_length (c : Nat) (x : Word) :
    (polyBoundWord c x).length = polyBound c x.length := by
  simp [polyBoundWord, polyBound]

/-- `polyBoundWord c` is `PolyFn` for every fixed polynomial parameter `c`. -/
theorem polyFn_polyBoundWord (c : Nat) : PolyFn (polyBoundWord c) :=
  polyFn_append (polyFn_powPadWord c) (polyFn_const (List.replicate c false))

/-- Lockstep witness checker for `RedPosTT`: walks a query list `qs` alongside an encoded witness
list `W`, emitting `true` for query `q` iff the corresponding witness `w` satisfies
`w.length ≤ polyBound cV q.length` and `wordToBool (V (pairWord q w)) = true`. -/
def checkPosWitnesses (V : Word → Word) (cV : Nat) (qs : List Word) (W : Word) : Word :=
  (sndWord (qs.foldl (fun st q =>
    let remW := fstWord st; let revBits := sndWord st
    let w := fstWord remW; let remW' := sndWord remW
    let ok := decide (w.length ≤ polyBound cV q.length) && wordToBool (V (pairWord q w))
    pairWord remW' (ok :: revBits)) (pairWord W []))).reverse

/-- Exact specification of `checkPosWitnesses`: produces a bit vector of length `qs.length`
matching the pointwise witness check on `(qs, decodeWordList W)`. -/
theorem checkPosWitnesses_eq (V : Word → Word) (cV : Nat) (qs : List Word) (ws : List Word) :
    qs.length = ws.length →
    checkPosWitnesses V cV qs (encodeWordList ws) =
      (List.zipWith (fun q w =>
        decide (w.length ≤ polyBound cV q.length) && wordToBool (V (pairWord q w))) qs ws) := by
  let stepC : Word → Word → Word := fun st q =>
    let remW := fstWord st; let revBits := sndWord st
    let w := fstWord remW; let remW' := sndWord remW
    let ok := decide (w.length ≤ polyBound cV q.length) && wordToBool (V (pairWord q w))
    pairWord remW' (ok :: revBits)
  suffices hgen : ∀ (qs ws : List Word) (acc : Word), qs.length = ws.length →
      qs.foldl stepC (pairWord (encodeWordList ws) acc) =
        pairWord [] ((List.zipWith (fun q w =>
          decide (w.length ≤ polyBound cV q.length) && wordToBool (V (pairWord q w))) qs ws).reverse ++ acc) by
    intro hlen
    have h0 := hgen qs ws [] hlen
    simp only [List.append_nil] at h0
    unfold checkPosWitnesses
    change (sndWord (qs.foldl stepC (pairWord (encodeWordList ws) []))).reverse = _
    rw [h0, sndWord_pairWord, List.reverse_reverse]
  intro qs; induction qs with
  | nil =>
      intro ws acc hlen
      cases ws with
      | nil => simp
      | cons _ _ => simp at hlen
  | cons q qs ih =>
      intro ws acc hlen
      cases ws with
      | nil => simp at hlen
      | cons w ws =>
          simp only [List.foldl_cons, stepC, encodeWordList_cons, fstWord_pairWord, sndWord_pairWord,
            List.zipWith_cons_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
          exact ih ws _ (by simp at hlen; exact hlen)

/-- Soundness of `checkPosWitnesses` on ANY raw witness word `W`: the emitted bit vector is
pointwise `BitwiseLe (qs.map B)` whenever `(V, cV)` is an `NP` verifier for `B`. -/
theorem checkPosWitnesses_bitwiseLe {V : Word → Word} {cV : Nat} {B : Lang}
    (hV : ∀ q : Word, B q = true ↔
      ∃ w : Word, w.length ≤ polyBound cV q.length ∧ wordToBool (V (pairWord q w)) = true)
    (qs : List Word) (W : Word) :
    BitwiseLe (checkPosWitnesses V cV qs W) (qs.map B) := by
  let stepC : Word → Word → Word := fun st q =>
    let remW := fstWord st; let revBits := sndWord st
    let w := fstWord remW; let remW' := sndWord remW
    let ok := decide (w.length ≤ polyBound cV q.length) && wordToBool (V (pairWord q w))
    pairWord remW' (ok :: revBits)
  suffices hgen : ∀ (qs : List Word) (rem acc : Word),
      ∃ bits : Word, sndWord (qs.foldl stepC (pairWord rem acc)) = bits.reverse ++ acc ∧
        BitwiseLe bits (qs.map B) by
    obtain ⟨bits, heq, hle⟩ := hgen qs W []
    simp only [List.append_nil] at heq
    unfold checkPosWitnesses
    change BitwiseLe (sndWord (qs.foldl stepC (pairWord W []))).reverse (qs.map B)
    rw [heq, List.reverse_reverse]; exact hle
  intro qs; induction qs with
  | nil => intro rem acc; exact ⟨[], by simp, List.Forall₂.nil⟩
  | cons q qs ih =>
      intro rem acc
      simp only [List.foldl_cons, stepC, fstWord_pairWord, sndWord_pairWord]
      let ok := decide ((fstWord rem).length ≤ polyBound cV q.length) &&
        wordToBool (V (pairWord q (fstWord rem)))
      obtain ⟨bits, heq, hle⟩ := ih (sndWord rem) (ok :: acc)
      refine ⟨ok :: bits, ?_, ?_⟩
      · simpa [List.reverse_cons, List.append_assoc] using heq
      · refine List.Forall₂.cons (fun htrue => ?_) hle
        simp only [Bool.and_eq_true, decide_eq_true_eq, ok] at htrue
        exact (hV q).mpr ⟨fstWord rem, htrue.1, htrue.2⟩

/-- `checkPosWitnesses V cV` is `PolyFn` whenever `V` is `PolyFn`. -/
theorem polyFn_checkPosWitnesses {V qF wF : Word → Word} (cV : Nat)
    (hV : PolyFn V) (hq : PolyFn qF) (hw : PolyFn wF) :
    PolyFn (fun u => checkPosWitnesses V cV (decodeWordList (qF u)) (wF u)) := by
  obtain ⟨cq, hcq⟩ := polyFn_length_bound hq
  obtain ⟨cw, hcw⟩ := polyFn_length_bound hw
  obtain ⟨c1, hc1⟩ := polyBound_add_le cw cw
  obtain ⟨c2, hc2⟩ := polyBound_add_le c1 cq
  obtain ⟨c3, hc3⟩ := polyBound_add_le c2 4
  let stepC : Word → Word → Word → Word := fun st q _ =>
    let remW := fstWord st; let revBits := sndWord st
    let w := fstWord remW; let remW' := sndWord remW
    let ok := decide (w.length ≤ polyBound cV q.length) && wordToBool (V (pairWord q w))
    pairWord remW' (ok :: revBits)
  have hstepC : PolyFn (fun p => stepC (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    have hst := polyFn_fst polyFn_id
    have hq0 := polyFn_fst (polyFn_snd polyFn_id)
    have hrem := polyFn_fst hst; have hrev := polyFn_snd hst
    have hw0 := polyFn_fst hrem; have hrem' := polyFn_snd hrem
    have hlenOk := polyFn_wordLeLen hw0 (polyFn_comp (polyFn_polyBoundWord cV) hq0)
    have hVok := polyFn_comp hV (polyFn_pair hq0 hw0)
    have hok := polyFn_boolAnd hlenOk hVok
    have hrev' := polyFn_ite hok (polyFn_consBit true hrev) (polyFn_consBit false hrev)
    have h := polyFn_pair hrem' hrev'
    convert h using 1; funext p
    simp only [stepC, polyBoundWord_length, wordToBool_singleton]
    cases decide ((fstWord (fstWord (fstWord p))).length ≤ polyBound cV (fstWord (sndWord p)).length) <;>
      cases wordToBool (V (pairWord (fstWord (sndWord p)) (fstWord (fstWord (fstWord p))))) <;>
      simp
  have hinv : ∀ (qs : List Word) (rem acc : Word),
      ∃ rem' acc', qs.foldl (fun s q => stepC s q []) (pairWord rem acc) = pairWord rem' acc' ∧
        rem'.length ≤ rem.length ∧ acc'.length = acc.length + qs.length := by
    intro qs; induction qs with
    | nil => intro rem acc; exact ⟨rem, acc, rfl, le_refl _, by simp⟩
    | cons q qs ih =>
        intro rem acc
        simp only [List.foldl_cons, stepC, fstWord_pairWord, sndWord_pairWord]
        obtain ⟨r', a', heq, hr, ha⟩ := ih (sndWord rem) _
        refine ⟨r', a', heq, le_trans hr (sndWord_length_le rem), ?_⟩
        simp only [List.length_cons] at ha ⊢; omega
  have hfold := polyFn_wordListFold hq (polyFn_pair hw (polyFn_const [])) hstepC ⟨c3, fun u k _ => by
    have heq : ((decodeWordList (qF u)).take k).foldl (fun s q => stepC s q u) (pairWord (wF u) []) =
        ((decodeWordList (qF u)).take k).foldl (fun s q => stepC s q []) (pairWord (wF u) []) := rfl
    rw [heq]
    obtain ⟨r', a', hst, hr, ha⟩ := hinv ((decodeWordList (qF u)).take k) (wF u) []
    rw [hst, pairWord_length]
    have htk : ((decodeWordList (qF u)).take k).length ≤ polyBound cq u.length := by
      simp only [List.length_take]
      exact le_trans (Nat.min_le_right _ _) (le_trans (decodeWordList_length_le (qF u)) (hcq u))
    have hr' : r'.length ≤ polyBound cw u.length := le_trans hr (hcw u)
    have := hc1 u.length; have := hc2 u.length; have := hc3 u.length
    have : 4 ≤ polyBound 4 u.length := by simp [polyBound]
    simp only [List.length_nil, Nat.zero_add] at ha; omega⟩
  exact polyFn_rev (polyFn_snd hfold)

/-- **`NP` Is Closed Downward Under `≤_{pos}^p` (Ladner–Lynch–Selman 1974):**
If `A ≤_{pos}^p B` and `B ∈ NP`, then `A ∈ NP`. -/
theorem inNP_closed_redPosTT {A B : Lang} (hred : RedPosTT A B) (hB : InNP B) : InNP A := by
  obtain ⟨Q, E, hQ, hE, hmono, hA⟩ := hred
  obtain ⟨V, cV, hV, hVspec⟩ := hB
  obtain ⟨cQ, hcQ⟩ := polyFn_length_bound hQ
  obtain ⟨cVcQ, hcVcQ⟩ := polyBound_comp_le cV cQ
  obtain ⟨c2, hc2⟩ := polyBound_add_le cVcQ cVcQ
  obtain ⟨c3, hc3⟩ := polyBound_add_le c2 2
  obtain ⟨cW, hcW⟩ := polyBound_mul_le cQ c3
  let V' : Word → Word := fun p =>
    let x := fstWord p; let W := sndWord p
    E (pairWord x (checkPosWitnesses V cV (decodeWordList (Q x)) W))
  have hV' : PolyFn V' :=
    polyFn_comp hE (polyFn_pair (polyFn_fst polyFn_id)
      (polyFn_checkPosWitnesses cV hV (polyFn_comp hQ (polyFn_fst polyFn_id)) (polyFn_snd polyFn_id)))
  refine ⟨V', cW, hV', fun x => ⟨fun hAx => ?_, fun ⟨W, _, hEW⟩ => ?_⟩⟩
  · -- Forward: choose an `NP` witness for each positive query `q ∈ decodeWordList (Q x)`
    let qs := decodeWordList (Q x)
    have hchoose : ∀ q : Word, ∃ w : Word, w.length ≤ polyBound cV q.length ∧
        (decide (w.length ≤ polyBound cV q.length) && wordToBool (V (pairWord q w))) = B q := by
      intro q
      cases hBq : B q with
      | true =>
          obtain ⟨w, hwlen, hwV⟩ := (hVspec q).mp hBq
          exact ⟨w, hwlen, by simp [hwlen, hwV]⟩
      | false =>
          refine ⟨[], Nat.zero_le _, ?_⟩
          cases hV0 : wordToBool (V (pairWord q [])) with
          | false => simp
          | true =>
              have := (hVspec q).mpr ⟨[], Nat.zero_le _, hV0⟩
              rw [hBq] at this; cases this
    have hex_ws : ∀ l : List Word, (∀ q ∈ l, q.length ≤ polyBound cQ x.length) →
        ∃ ws : List Word, l.length = ws.length ∧
          (encodeWordList ws).length ≤ l.length * (2 * polyBound cVcQ x.length + 2) ∧
          List.zipWith (fun q w =>
            decide (w.length ≤ polyBound cV q.length) && wordToBool (V (pairWord q w))) l ws =
            l.map B := by
      intro l; induction l with
      | nil => intro _; exact ⟨[], rfl, by simp, rfl⟩
      | cons q l ih =>
          intro hqlen
          obtain ⟨w, hwlen, hwok⟩ := hchoose q
          obtain ⟨ws, hlen, henc, hzip⟩ := ih (fun r hr => hqlen r (List.mem_cons_of_mem q hr))
          have hqle : q.length ≤ polyBound cQ x.length := hqlen q (List.mem_cons_self ..)
          have hwbd : w.length ≤ polyBound cVcQ x.length :=
            le_trans hwlen (le_trans (polyBound_mono_n hqle) (hcVcQ x.length))
          refine ⟨w :: ws, by simp [hlen], ?_, by simp [hwok, hzip]⟩
          simp only [encodeWordList_cons, pairWord_length, List.length_cons]
          have : (l.length + 1) * (2 * polyBound cVcQ x.length + 2) =
              l.length * (2 * polyBound cVcQ x.length + 2) + (2 * polyBound cVcQ x.length + 2) := by ring
          omega
    obtain ⟨ws, hlen, henc, hzip⟩ := hex_ws qs (fun q hq =>
      le_trans (le_of_lt (decodeWordList_mem_length_lt hq)) (hcQ x))
    refine ⟨encodeWordList ws, ?_, ?_⟩
    · have hqslen : qs.length ≤ polyBound cQ x.length :=
        le_trans (decodeWordList_length_le (Q x)) (hcQ x)
      have hbd2 : 2 * polyBound cVcQ x.length + 2 ≤ polyBound c3 x.length := by
        have := hc2 x.length; have := hc3 x.length
        have : 2 ≤ polyBound 2 x.length := by simp [polyBound]
        omega
      exact le_trans henc (le_trans (Nat.mul_le_mul hqslen hbd2) (hcW x.length))
    · simp only [V', fstWord_pairWord, sndWord_pairWord]
      rw [checkPosWitnesses_eq V cV qs ws hlen, hzip]
      rw [← hA x]; exact hAx
  · -- Backward: monotonicity transfers verified positive answers to `B`
    simp only [V', fstWord_pairWord, sndWord_pairWord] at hEW
    have hle := checkPosWitnesses_bitwiseLe hVspec (decodeWordList (Q x)) W
    rw [hA x]
    exact hmono x _ _ hle hEW

/-- `NP` is closed downward under `≤_m^p`. -/
theorem inNP_closed_redM {A B : Lang} (hred : RedM A B) (hB : InNP B) : InNP A :=
  inNP_closed_redPosTT (redCTT_to_redPosTT (redM_to_redCTT hred)) hB

/-- `NP` is closed downward under `≤_{ctt}^p`. -/
theorem inNP_closed_redCTT {A B : Lang} (hred : RedCTT A B) (hB : InNP B) : InNP A :=
  inNP_closed_redPosTT (redCTT_to_redPosTT hred) hB

/-- `NP` is closed downward under `≤_{dtt}^p`. -/
theorem inNP_closed_redDTT {A B : Lang} (hred : RedDTT A B) (hB : InNP B) : InNP A :=
  inNP_closed_redPosTT (redDTT_to_redPosTT hred) hB

/-- Under `NP = co-NP`, `NP` is closed downward under general truth-table reducibility `≤_{tt}^p`. -/
theorem inNP_closed_redTT_of_np_eq_conp (heq : ∀ L : Lang, InNP L → InNP (complLang L))
    {A B : Lang} (hred : RedTT A B) (hB : InNP B) : InNP A := by
  obtain ⟨Q, E, hQ, hE, hA⟩ := hred
  obtain ⟨V₀, c₀, hV₀, hV₀spec⟩ := heq B hB
  obtain ⟨V₁, c₁, hV₁, hV₁spec⟩ := hB
  let cV := max (max c₁ c₀) 1
  have hpoly_le : ∀ a b n : Nat, a ≤ b → 1 ≤ b → polyBound a n ≤ polyBound b n := by
    intro a b n hab hb
    unfold polyBound
    cases n with
    | zero =>
        cases b with
        | zero => omega
        | succ b =>
            cases a with
            | zero => simp
            | succ a => simp; omega
    | succ n =>
        have hp : (n + 1) ^ a ≤ (n + 1) ^ b := Nat.pow_le_pow_right (by omega) hab
        omega
  have hc₁ : ∀ n, polyBound c₁ n ≤ polyBound cV n := fun n => hpoly_le c₁ cV n (by omega) (by omega)
  have hc₀ : ∀ n, polyBound c₀ n ≤ polyBound cV n := fun n => hpoly_le c₀ cV n (by omega) (by omega)
  obtain ⟨cQ, hcQ⟩ := polyFn_length_bound hQ
  obtain ⟨cVcQ, hcVcQ⟩ := polyBound_comp_le cV cQ
  obtain ⟨c2, hc2⟩ := polyBound_add_le cVcQ cVcQ
  obtain ⟨c3, hc3⟩ := polyBound_add_le c2 10
  obtain ⟨cW, hcW⟩ := polyBound_mul_le cQ c3
  -- Each witness entry encodes `pairWord [bit] w`: `bit = true` verified by `V₁`, `bit = false` by `V₀`.
  let stepCheck : Word → Word → Word → Word := fun st q _ =>
    let remW := fstWord st; let acc := sndWord st
    let okAll := wordToBool (fstWord acc); let revBits := sndWord acc
    let entry := fstWord remW; let remW' := sndWord remW
    let b := wordToBool (fstWord entry); let w := sndWord entry
    let okEntry :=
      if b then decide (w.length ≤ polyBound c₁ q.length) && wordToBool (V₁ (pairWord q w))
      else decide (w.length ≤ polyBound c₀ q.length) && wordToBool (V₀ (pairWord q w))
    pairWord remW' (pairWord [okAll && okEntry] (b :: revBits))
  have hstepCheck : PolyFn (fun p => stepCheck (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    have hst := polyFn_fst polyFn_id
    have hq0 := polyFn_fst (polyFn_snd polyFn_id)
    have hrem := polyFn_fst hst; have hacc := polyFn_snd hst
    have hokAll := polyFn_fst hacc; have hrev := polyFn_snd hacc
    have hent := polyFn_fst hrem; have hrem' := polyFn_snd hrem
    have hb := polyFn_fst hent; have hw := polyFn_snd hent
    have hok1 := polyFn_boolAnd (polyFn_wordLeLen hw (polyFn_comp (polyFn_polyBoundWord c₁) hq0))
      (polyFn_comp hV₁ (polyFn_pair hq0 hw))
    have hok0 := polyFn_boolAnd (polyFn_wordLeLen hw (polyFn_comp (polyFn_polyBoundWord c₀) hq0))
      (polyFn_comp hV₀ (polyFn_pair hq0 hw))
    have hokE := polyFn_ite hb hok1 hok0
    have hokNew := polyFn_boolAnd hokAll hokE
    have hrev' := polyFn_ite hb (polyFn_consBit true hrev) (polyFn_consBit false hrev)
    have h := polyFn_pair hrem' (polyFn_pair hokNew hrev')
    convert h using 1; funext p
    simp only [stepCheck, polyBoundWord_length, wordToBool_singleton]
    cases wordToBool (fstWord (fstWord (fstWord (fstWord p)))) <;>
      cases wordToBool (fstWord (sndWord (fstWord p))) <;>
      cases decide ((sndWord (fstWord (fstWord (fstWord p)))).length ≤
        polyBound c₁ (fstWord (sndWord p)).length) <;>
      cases decide ((sndWord (fstWord (fstWord (fstWord p)))).length ≤
        polyBound c₀ (fstWord (sndWord p)).length) <;>
      cases wordToBool (V₁ (pairWord (fstWord (sndWord p)) (sndWord (fstWord (fstWord (fstWord p)))))) <;>
      cases wordToBool (V₀ (pairWord (fstWord (sndWord p)) (sndWord (fstWord (fstWord (fstWord p)))))) <;>
      simp
  have hinv : ∀ (qs : List Word) (rem rev : Word) (ok : Bool),
      ∃ rem' rev' ok', qs.foldl (fun s q => stepCheck s q []) (pairWord rem (pairWord [ok] rev)) =
        pairWord rem' (pairWord [ok'] rev') ∧
        rem'.length ≤ rem.length ∧ rev'.length = rev.length + qs.length ∧
        (ok' = true → ok = true ∧ rev'.reverse = rev.reverse ++ qs.map B) := by
    intro qs; induction qs with
    | nil =>
        intro rem rev ok
        exact ⟨rem, rev, ok, rfl, le_refl _, by simp, fun h => ⟨h, by simp⟩⟩
    | cons q qs ih =>
        intro rem rev ok
        simp only [List.foldl_cons, stepCheck, fstWord_pairWord, sndWord_pairWord, wordToBool_singleton]
        let b := wordToBool (fstWord (fstWord rem))
        let w := sndWord (fstWord rem)
        let okE := if b then decide (w.length ≤ polyBound c₁ q.length) && wordToBool (V₁ (pairWord q w))
          else decide (w.length ≤ polyBound c₀ q.length) && wordToBool (V₀ (pairWord q w))
        obtain ⟨r', rv', o', heq, hr, hrv, hok⟩ := ih (sndWord rem) (b :: rev) (ok && okE)
        refine ⟨r', rv', o', heq, le_trans hr (sndWord_length_le rem),
          by simp only [List.length_cons] at hrv ⊢; omega, fun ho => ?_⟩
        obtain ⟨hboth, hrev_eq⟩ := hok ho
        simp only [Bool.and_eq_true] at hboth
        have hbEq : b = B q := by
          cases hb : b with
          | true =>
              simp only [okE, hb, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hboth
              exact ((hV₁spec q).mpr ⟨w, hboth.2.1, hboth.2.2⟩).symm
          | false =>
              simp only [okE, hb, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hboth
              have hcomp := (hV₀spec q).mpr ⟨w, hboth.2.1, hboth.2.2⟩
              simp only [complLang, Bool.not_eq_true'] at hcomp
              exact hcomp.symm
        refine ⟨hboth.1, ?_⟩
        simpa [List.reverse_cons, List.append_assoc, hbEq] using hrev_eq
  obtain ⟨c4, hc4⟩ := polyBound_add_le cQ 8
  obtain ⟨c5, hc5⟩ := polyBound_add_le 1 1
  obtain ⟨c6, hc6⟩ := polyBound_add_le c5 c4
  obtain ⟨c7, hc7⟩ := polyBound_add_le c6 6
  have hfold := polyFn_wordListFold (polyFn_comp hQ (polyFn_fst polyFn_id))
    (polyFn_pair (polyFn_snd polyFn_id) (polyFn_pair (polyFn_const [true]) (polyFn_const [])))
    hstepCheck ⟨c7, fun p k _ => by
      have heq : ((decodeWordList (Q (fstWord p))).take k).foldl (fun s q => stepCheck s q p)
            (pairWord (sndWord p) (pairWord [true] [])) =
          ((decodeWordList (Q (fstWord p))).take k).foldl (fun s q => stepCheck s q [])
            (pairWord (sndWord p) (pairWord [true] [])) := rfl
      rw [heq]
      obtain ⟨r', rv', o', hst, hr, hrv, _⟩ :=
        hinv ((decodeWordList (Q (fstWord p))).take k) (sndWord p) [] true
      rw [hst, pairWord_length, pairWord_length]
      have hrp : r'.length ≤ polyBound 1 p.length := by
        have := sndWord_length_le p; simp only [polyBound, Nat.pow_one]; omega
      have hqtk : ((decodeWordList (Q (fstWord p))).take k).length ≤ polyBound cQ p.length := by
        simp only [List.length_take]
        exact le_trans (Nat.min_le_right _ _)
          (le_trans (decodeWordList_length_le _) (le_trans (hcQ _) (polyBound_mono_n (fstWord_length_le p))))
      simp only [List.length_nil, Nat.zero_add, List.length_singleton] at hrv ⊢
      have := hc4 p.length; have := hc5 p.length; have := hc6 p.length; have := hc7 p.length
      have : 8 ≤ polyBound 8 p.length := by simp [polyBound]
      have : 6 ≤ polyBound 6 p.length := by simp [polyBound]
      omega⟩
  let V' : Word → Word := fun p =>
    let st := (decodeWordList (Q (fstWord p))).foldl (fun s q => stepCheck s q p)
      (pairWord (sndWord p) (pairWord [true] []))
    let acc := sndWord st
    [wordToBool (fstWord acc) && wordToBool (E (pairWord (fstWord p) (sndWord acc).reverse))]
  have hV' : PolyFn V' :=
    polyFn_boolAnd (polyFn_fst (polyFn_snd hfold))
      (polyFn_comp hE (polyFn_pair (polyFn_fst polyFn_id) (polyFn_rev (polyFn_snd (polyFn_snd hfold)))))
  refine ⟨V', cW, hV', fun x => ⟨fun hAx => ?_, fun ⟨W, _, hWok⟩ => ?_⟩⟩
  · -- Forward: pack `(B q, witness_q)` for every query `q ∈ decodeWordList (Q x)`
    let qs := decodeWordList (Q x)
    have hchoose : ∀ q : Word, ∃ w : Word, w.length ≤ polyBound cV q.length ∧
        (if B q then decide (w.length ≤ polyBound c₁ q.length) && wordToBool (V₁ (pairWord q w))
         else decide (w.length ≤ polyBound c₀ q.length) && wordToBool (V₀ (pairWord q w))) = true := by
      intro q
      cases hBq : B q with
      | true =>
          obtain ⟨w, hwlen, hwV⟩ := (hV₁spec q).mp hBq
          exact ⟨w, le_trans hwlen (hc₁ q.length), by simp [hwlen, hwV]⟩
      | false =>
          have hcB : complLang B q = true := by simp [complLang, hBq]
          obtain ⟨w, hwlen, hwV⟩ := (hV₀spec q).mp hcB
          exact ⟨w, le_trans hwlen (hc₀ q.length), by simp [hwlen, hwV]⟩
    have hex_ws : ∀ l : List Word, (∀ q ∈ l, q.length ≤ polyBound cQ x.length) →
        ∃ ws : List Word,
          (encodeWordList ws).length ≤ l.length * (2 * polyBound cVcQ x.length + 10) ∧
          ∀ rev : Word, l.foldl (fun s q => stepCheck s q [])
              (pairWord (encodeWordList ws) (pairWord [true] rev)) =
            pairWord [] (pairWord [true] ((l.map B).reverse ++ rev)) := by
      intro l; induction l with
      | nil => intro _; exact ⟨[], by simp, fun _ => by simp⟩
      | cons q l ih =>
          intro hqlen
          obtain ⟨w, hwlen, hwok⟩ := hchoose q
          obtain ⟨ws, henc, hsim⟩ := ih (fun r hr => hqlen r (List.mem_cons_of_mem q hr))
          have hqle : q.length ≤ polyBound cQ x.length := hqlen q (List.mem_cons_self ..)
          have hwbd : w.length ≤ polyBound cVcQ x.length :=
            le_trans hwlen (le_trans (polyBound_mono_n hqle) (hcVcQ x.length))
          refine ⟨pairWord [B q] w :: ws, ?_, fun rev => ?_⟩
          · rw [encodeWordList_cons, pairWord_length, pairWord_length]
            simp only [List.length_cons, List.length_nil]
            have : (l.length + 1) * (2 * polyBound cVcQ x.length + 10) =
                l.length * (2 * polyBound cVcQ x.length + 10) + (2 * polyBound cVcQ x.length + 10) := by ring
            omega
          · simp only [List.foldl_cons, stepCheck, encodeWordList_cons, fstWord_pairWord,
              sndWord_pairWord, wordToBool_singleton, Bool.true_and, hwok]
            simpa [List.reverse_cons, List.append_assoc] using hsim (B q :: rev)
    obtain ⟨ws, henc, hsim⟩ := hex_ws qs (fun q hq =>
      le_trans (le_of_lt (decodeWordList_mem_length_lt hq)) (hcQ x))
    refine ⟨encodeWordList ws, ?_, ?_⟩
    · have hqslen : qs.length ≤ polyBound cQ x.length :=
        le_trans (decodeWordList_length_le (Q x)) (hcQ x)
      have hbd2 : 2 * polyBound cVcQ x.length + 10 ≤ polyBound c3 x.length := by
        have := hc2 x.length; have := hc3 x.length
        have : 10 ≤ polyBound 10 x.length := by simp [polyBound]
        omega
      exact le_trans henc (le_trans (Nat.mul_le_mul hqslen hbd2) (hcW x.length))
    · simp only [V', fstWord_pairWord, sndWord_pairWord, wordToBool_singleton]
      have h0 : (decodeWordList (Q x)).foldl (fun s q => stepCheck s q (pairWord x (encodeWordList ws)))
          (pairWord (encodeWordList ws) (pairWord [true] [])) =
          pairWord [] (pairWord [true] ((decodeWordList (Q x)).map B).reverse) := by
        simpa [qs] using hsim []
      rw [h0]; simp only [sndWord_pairWord, fstWord_pairWord, wordToBool_singleton,
        List.reverse_reverse, Bool.true_and]
      rw [← hA x]; exact hAx
  · -- Backward: if `V' (pairWord x W) = true`, every query bit was verified against `V₁`/`V₀`
    simp only [V', fstWord_pairWord, sndWord_pairWord, wordToBool_singleton, Bool.and_eq_true] at hWok
    obtain ⟨r', rv', o', hst, _, _, hok⟩ := hinv (decodeWordList (Q x)) W [] true
    have hst' : (decodeWordList (Q x)).foldl (fun s q => stepCheck s q (pairWord x W))
        (pairWord W (pairWord [true] [])) = pairWord r' (pairWord [o'] rv') := hst
    rw [hst'] at hWok
    simp only [sndWord_pairWord, fstWord_pairWord, wordToBool_singleton] at hWok
    obtain ⟨_, hrev_eq⟩ := hok hWok.1
    simp only [List.reverse_nil, List.nil_append] at hrev_eq
    rw [hrev_eq] at hWok
    rw [hA x]; exact hWok.2

/-- **`NP` Closure Contrast for `≤_{1-tt}^p` (Ladner–Lynch–Selman 1974):**
`NP` is closed downward under `≤_{1-tt}^p` if and only if `NP = co-NP`. -/
theorem np_closed_1tt_iff_np_eq_conp :
    (∀ A B : Lang, Red1TT A B → InNP B → InNP A) ↔
    (∀ L : Lang, InNP L → InNP (complLang L)) :=
  ⟨fun h L hL => h (complLang L) L (red1TT_compl_self L) hL,
   fun heq _ _ h1tt hB => inNP_closed_redTT_of_np_eq_conp heq (redBTT_to_redTT (red1TT_to_redBTT h1tt)) hB⟩

/-- `NP` is closed downward under `≤_{btt}^p` if and only if `NP = co-NP`. -/
theorem np_closed_btt_iff_np_eq_conp :
    (∀ A B : Lang, RedBTT A B → InNP B → InNP A) ↔
    (∀ L : Lang, InNP L → InNP (complLang L)) :=
  ⟨fun h L hL => h (complLang L) L (red1TT_to_redBTT (red1TT_compl_self L)) hL,
   fun heq _ _ hbtt hB => inNP_closed_redTT_of_np_eq_conp heq (redBTT_to_redTT hbtt) hB⟩

/-- `NP` is closed downward under `≤_{tt}^p` if and only if `NP = co-NP`. -/
theorem np_closed_tt_iff_np_eq_conp :
    (∀ A B : Lang, RedTT A B → InNP B → InNP A) ↔
    (∀ L : Lang, InNP L → InNP (complLang L)) :=
  ⟨fun h L hL => h (complLang L) L (redBTT_to_redTT (red1TT_to_redBTT (red1TT_compl_self L))) hL,
   fun heq _ _ htt hB => inNP_closed_redTT_of_np_eq_conp heq htt hB⟩

/-- Downward closure of `NP` under `≤_T^p` implies `NP = co-NP`. -/
theorem np_closed_T_implies_np_eq_conp :
    (∀ A B : Lang, RedT A B → InNP B → InNP A) →
    (∀ L : Lang, InNP L → InNP (complLang L)) :=
  fun h L hL => h (complLang L) L (redTT_to_redT (redBTT_to_redTT (red1TT_to_redBTT (red1TT_compl_self L)))) hL

/-! ## Section 3: Flagship Theorem 2 — Unified LLS 1974 Hasse Diagram in `E` -/

/-- **Flagship Theorem 2 — Complete Polynomial-Time Reducibility Lattice in `E`
(Ladner–Lynch–Selman 1974):**
Unifies all preorder laws and lattice inclusions (`red_lattice_inclusions`), every strict separation
and pairwise incomparability across all 8 reducibilities `{m, 1-tt, ctt, dtt, btt, pos, tt, T}` in
`E = DTIME(2^{O(n)})`, the infinite strict `k-tt ⊊ (k+1)-tt` hierarchy, the `P`-collapse contrast,
and the `NP` closure / `NP = co-NP` contrast. -/
theorem lls74_complete_reducibility_lattice_in_E :
    -- 1. All inclusions, preorders, De Morgan duality, and quadratic `k-tt` composition:
    ((∀ A, RedM A A ∧ Red1TT A A ∧ RedCTT A A ∧ RedDTT A A ∧
           RedBTT A A ∧ RedPosTT A A ∧ RedTT A A ∧ RedT A A) ∧
     (∀ {A B}, RedM A B → Red1TT A B) ∧
     (∀ {A B}, Red1TT A B → RedBTT A B) ∧
     (∀ {A B}, RedBTT A B → RedTT A B) ∧
     (∀ {A B}, RedTT A B → RedT A B) ∧
     (∀ {A B}, RedM A B → RedCTT A B) ∧
     (∀ {A B}, RedM A B → RedDTT A B) ∧
     (∀ {A B}, RedCTT A B → RedPosTT A B) ∧
     (∀ {A B}, RedDTT A B → RedPosTT A B) ∧
     (∀ {A B}, RedPosTT A B → RedTT A B)) ∧
    -- 2. Complete strict separations and incomparabilities in `E` (covering all non-inclusions):
    ((∃ A B : Lang, InE A ∧ InE B ∧ Red1TT A B ∧ ¬ RedPosTT A B ∧ ¬ RedCTT A B ∧ ¬ RedDTT A B ∧ ¬ RedM A B) ∧
     (∃ A B : Lang, InE A ∧ InE B ∧ RedCTT A B ∧ ¬ RedDTT A B ∧ ¬ RedM A B) ∧
     (∃ A B : Lang, InE A ∧ InE B ∧ RedDTT A B ∧ ¬ RedCTT A B ∧ ¬ RedM A B) ∧
     (∃ A B : Lang, InE A ∧ InE B ∧ RedCTT A B ∧ RedPosTT A B ∧ ¬ RedBTT A B ∧ ¬ Red1TT A B) ∧
     (∃ A B : Lang, InE A ∧ InE B ∧ RedDTT A B ∧ RedPosTT A B ∧ RedTT A B ∧ ¬ RedBTT A B ∧ ¬ Red1TT A B) ∧
     (∀ k : Nat, 1 ≤ k → ∃ A B : Lang, InE A ∧ InE B ∧ RedKTT (k + 1) A B ∧ ¬ RedKTT k A B) ∧
     (∃ A B : Lang, InE A ∧ InE B ∧ RedBTT A B ∧ ¬ Red1TT A B) ∧
     (∃ A B : Lang, InE A ∧ InE B ∧ RedT A B ∧ ¬ RedTT A B)) ∧
    -- 3. `P`-collapse and `NP`-closure structural contrasts:
    ((∀ A B : Lang, InP A → (∃ b₀ b₁, B b₀ = false ∧ B b₁ = true) → (RedM A B ↔ RedT A B)) ∧
     (∀ A B : Lang, RedPosTT A B → InNP B → InNP A) ∧
     ((∀ A B : Lang, Red1TT A B → InNP B → InNP A) ↔ (∀ L : Lang, InNP L → InNP (complLang L)))) := by
  obtain ⟨A1, hA1, hA1c, h1tt1, hnpos1⟩ := sep_1tt_not_pos_in_E
  obtain ⟨A2, B2, A2', B2', hA2, hB2, hA2', hB2', hctt2, hndtt2, hnm2, hdtt2, hnctt2, hnm2'⟩ :=
    sep_ctt_dtt_incomparable_in_E
  obtain ⟨Ac4, Bc4, hAc4, hBc4, hctt4, hnbtt4⟩ := sep_ctt_not_btt_in_E
  obtain ⟨Ad4, Bd4, hAd4, hBd4, hdtt4, hpos4, htt4, hnbtt4'⟩ := sep_dtt_not_btt_in_E
  obtain ⟨A2tt, B2tt, hA2tt, hB2tt, h2tt, hn1tt⟩ := sep_ktt_strict_succ_in_E 1 (le_refl 1)
  obtain ⟨A5, B5, hA5, hB5, hredT5, hnredTT5⟩ := sep_tt_strict_T_in_E
  refine ⟨⟨fun A => ⟨redM_refl A, red1TT_refl A, redCTT_refl A, redDTT_refl A,
        redBTT_refl A, redPosTT_refl A, redTT_refl A, redT_refl A⟩,
      redM_to_red1TT, red1TT_to_redBTT, redBTT_to_redTT, redTT_to_redT,
      redM_to_redCTT, redM_to_redDTT, redCTT_to_redPosTT, redDTT_to_redPosTT, redPosTT_to_redTT⟩,
    ⟨⟨complLang A1, A1, hA1c, hA1, h1tt1, hnpos1,
        fun hc => hnpos1 (redCTT_to_redPosTT hc),
        fun hd => hnpos1 (redDTT_to_redPosTT hd),
        fun hm => hnpos1 (redCTT_to_redPosTT (redM_to_redCTT hm))⟩,
     ⟨A2, B2, hA2, hB2, hctt2, hndtt2, hnm2⟩,
     ⟨A2', B2', hA2', hB2', hdtt2, hnctt2, hnm2'⟩,
     ⟨Ac4, Bc4, hAc4, hBc4, hctt4, redCTT_to_redPosTT hctt4, hnbtt4,
        fun h1 => hnbtt4 (red1TT_to_redBTT h1)⟩,
     ⟨Ad4, Bd4, hAd4, hBd4, hdtt4, hpos4, htt4, hnbtt4',
        fun h1 => hnbtt4' (red1TT_to_redBTT h1)⟩,
     sep_ktt_strict_succ_in_E,
     ⟨A2tt, B2tt, hA2tt, hB2tt, redKTT_to_redBTT h2tt, fun h1 => hn1tt (red1TT_to_redKTT_one h1)⟩,
     ⟨B5, A5, hB5, hA5, hredT5, hnredTT5⟩⟩,
    ⟨fun A B hA hb => (all_poly_reducibilities_collapse_on_P hA hb).2.1,
     fun _ _ hr hB => inNP_closed_redPosTT hr hB,
     np_closed_1tt_iff_np_eq_conp⟩⟩

/-! ## Section 4: Flagship Theorem 3 — Sharpness Counterexamples and Kernel-Checked `decide` Witnesses -/

/-- Intermediate `2`-XOR language for `k = 2` non-transitivity: splits the 4-way XOR of `sep3Xor 3`
into two 2-way XOR halves indexed by a selector bit (`[false]` for probes `0, 1`; `[true]` for
probes `2, 3`). -/
def midXor2 : Lang := fun w =>
  match unpairWord w with
  | none => false
  | some (x, tag) =>
      if tag == [false] then xor (sep3Base 3 (probe x 0)) (sep3Base 3 (probe x 1))
      else if tag == [true] then xor (sep3Base 3 (probe x 2)) (sep3Base 3 (probe x 3))
      else false

/-- **Flagship Sharpness 3a (`k-tt` Non-Transitivity in `E`):**
There exist concrete languages `A, B, C ∈ E` such that `A ≤_{2-tt}^p B` and `B ≤_{2-tt}^p C`, yet
neither `A ≤_{2-tt}^p C` nor even `A ≤_{3-tt}^p C` holds (composition requires all 4 queries!). -/
theorem ktt_not_transitive_for_2 :
    ∃ A B C : Lang, InE A ∧ InE B ∧ InE C ∧
      RedKTT 2 A B ∧ RedKTT 2 B C ∧ ¬ RedKTT 2 A C ∧ ¬ RedKTT 3 A C := by
  obtain ⟨hA_inE, hC_inE, _, hn3, ca, fn, hfn, hspec⟩ := sep3_witness_in_E 3 (by omega)
  have hB_inE : InE midXor2 := by
    let K := (2 + 4 + 2) * (ca + 4)
    let comb : Word → Word := fun p =>
      let w := fstWord p; let pad := sndWord p
      let x := fstWord w; let tag := sndWord w
      if isValidPair w then
        if tag == [false] then
          [xor (wordToBool (fn (pairWord (probe x 0) pad))) (wordToBool (fn (pairWord (probe x 1) pad)))]
        else if tag == [true] then
          [xor (wordToBool (fn (pairWord (probe x 2) pad))) (wordToBool (fn (pairWord (probe x 3) pad)))]
        else []
      else []
    have hcomb : PolyFn comb := by
      have hw := polyFn_fst polyFn_id; have hpad := polyFn_snd polyFn_id
      have hx := polyFn_fst hw; have htag := polyFn_snd hw
      have hp0 := polyFn_pair hx (polyFn_const [])
      have hp1 := polyFn_pair hx (polyFn_const [false])
      have hp2 := polyFn_pair hx (polyFn_const [false, false])
      have hp3 := polyFn_pair hx (polyFn_const [false, false, false])
      have hx01 := polyFn_boolXor (polyFn_comp hfn (polyFn_pair hp0 hpad))
        (polyFn_comp hfn (polyFn_pair hp1 hpad))
      have hx23 := polyFn_boolXor (polyFn_comp hfn (polyFn_pair hp2 hpad))
        (polyFn_comp hfn (polyFn_pair hp3 hpad))
      have hbr2 := polyFn_ite (polyFn_eqWord htag (polyFn_const [true])) hx23 (polyFn_const [])
      have hbr1 := polyFn_ite (polyFn_eqWord htag (polyFn_const [false])) hx01 hbr2
      have h := polyFn_ite (polyFn_isValidPair hw) hbr1 (polyFn_const [])
      convert h using 1; funext p
      simp only [comb, probe, wordToBool_singleton]
      by_cases h1 : isValidPair (fstWord p) = true <;>
        by_cases h2 : sndWord (fstWord p) = [false] <;>
        by_cases h3 : sndWord (fstWord p) = [true] <;>
        simp [h1, h2, h3]
    have hE := inE_of_polyFn_padExp K hcomb
    have heq : (fun w => wordToBool (comb (padExpWord K w))) = midXor2 := by
      funext w
      obtain ⟨hd1, hd2⟩ := expPad_dominates_linear ca 2 4 w.length
      simp only [comb, padExpWord, fstWord_pairWord, sndWord_pairWord, midXor2]
      cases hu : unpairWord w with
      | none =>
          have hvp : isValidPair w = false := by
            cases hc : isValidPair w with
            | false => rfl
            | true =>
                obtain ⟨a, b, hab⟩ := (isValidPair_eq_true_iff w).mp hc
                rw [hu] at hab; cases hab
          simp [hvp]
      | some ab =>
          rcases ab with ⟨x, tag⟩
          have hw_eq : w = pairWord x tag := unpairWord_sound hu
          have hvp : isValidPair w = true := (isValidPair_eq_true_iff w).mpr ⟨x, tag, hu⟩
          have hxle : x.length ≤ w.length := by rw [hw_eq, pairWord_length]; omega
          have heval : ∀ i < 4,
              wordToBool (fn (pairWord (probe x i) (List.replicate (2 ^ (K * w.length + K)) false))) =
                sep3Base 3 (probe x i) := by
            intro i hi
            have hplen : (probe x i).length ≤ 2 * w.length + 4 := by simp; omega
            exact hspec (probe x i) _
              (by rw [List.length_replicate]; exact le_trans (Nat.pow_le_pow_right (by omega) hplen) hd1)
              (by rw [List.length_replicate]
                  exact le_trans (Nat.mul_le_mul (by omega) (polyBound_mono_n hplen)) hd2)
          have hfst : fstWord w = x := by rw [hw_eq, fstWord_pairWord]
          have hsnd : sndWord w = tag := by rw [hw_eq, sndWord_pairWord]
          simp only [hvp, ↓reduceIte, hfst, hsnd]
          by_cases ht0 : (tag == [false]) = true
          · simp only [ht0, ↓reduceIte, wordToBool_singleton, heval 0 (by omega), heval 1 (by omega)]
          · by_cases ht1 : (tag == [true]) = true
            · simp only [Bool.eq_false_iff.mpr ht0, ht1, Bool.false_eq_true, ↓reduceIte,
                wordToBool_singleton, heval 2 (by omega), heval 3 (by omega)]
            · simp [Bool.eq_false_iff.mpr ht0, Bool.eq_false_iff.mpr ht1]
    rw [heq] at hE; exact hE
  have hAB : RedKTT 2 (sep3Xor 3) midXor2 := by
    let Q : Word → Word := fun x => encodeWordList [pairWord x [false], pairWord x [true]]
    have hQ : PolyFn Q := by
      have h := polyFn_pair (polyFn_pair polyFn_id (polyFn_const [false]))
        (polyFn_pair (polyFn_pair polyFn_id (polyFn_const [true])) (polyFn_const []))
      simpa [Q, encodeWordList] using h
    refine ⟨Q, fun p => [(sndWord p).foldl xor false], hQ,
      polyFn_comp polyFn_bitsXor (polyFn_snd polyFn_id),
      fun x => by dsimp only [Q]; rw [decodeWordList_encodeWordList]; simp, fun x => ?_⟩
    simp only [Q, decodeWordList_encodeWordList, List.map_cons, List.map_nil, sndWord_pairWord,
      wordToBool_singleton, List.foldl_cons, List.foldl_nil, Bool.false_xor]
    simp only [midXor2, unpairWord_pairWord, beq_self_eq_true, ↓reduceIte]
    have hneq : ([true] == [false]) = false := rfl
    simp only [hneq, Bool.false_eq_true, ↓reduceIte]
    simp only [sep3Xor, List.range_succ, List.range_zero, List.nil_append, List.map_append,
      List.map_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil, Bool.false_xor]
    cases sep3Base 3 (probe x 0) <;> cases sep3Base 3 (probe x 1) <;>
      cases sep3Base 3 (probe x 2) <;> cases sep3Base 3 (probe x 3) <;> rfl
  have hBC : RedKTT 2 midXor2 (sep3Base 3) := by
    let Q : Word → Word := fun w =>
      if isValidPair w then
        if sndWord w == [false] then encodeWordList [probe (fstWord w) 0, probe (fstWord w) 1]
        else if sndWord w == [true] then encodeWordList [probe (fstWord w) 2, probe (fstWord w) 3]
        else []
      else []
    have hQ : PolyFn Q := by
      have hx := polyFn_fst polyFn_id; have htag := polyFn_snd polyFn_id
      have hp0 := polyFn_pair hx (polyFn_const [])
      have hp1 := polyFn_pair hx (polyFn_const [false])
      have hp2 := polyFn_pair hx (polyFn_const [false, false])
      have hp3 := polyFn_pair hx (polyFn_const [false, false, false])
      have hl01 := polyFn_pair hp0 (polyFn_pair hp1 (polyFn_const []))
      have hl23 := polyFn_pair hp2 (polyFn_pair hp3 (polyFn_const []))
      have hbr2 := polyFn_ite (polyFn_eqWord htag (polyFn_const [true])) hl23 (polyFn_const [])
      have hbr1 := polyFn_ite (polyFn_eqWord htag (polyFn_const [false])) hl01 hbr2
      have h := polyFn_ite (polyFn_isValidPair polyFn_id) hbr1 (polyFn_const [])
      convert h using 1; funext w
      simp only [Q, encodeWordList, probe]
      by_cases h1 : isValidPair w = true <;>
        by_cases h2 : sndWord w = [false] <;>
        by_cases h3 : sndWord w = [true] <;>
        simp [h1, h2, h3]
    refine ⟨Q, fun p => [(sndWord p).foldl xor false], hQ,
      polyFn_comp polyFn_bitsXor (polyFn_snd polyFn_id), fun w => ?_, fun w => ?_⟩
    · dsimp only [Q]
      split_ifs
      · rw [decodeWordList_encodeWordList]; simp
      · rw [decodeWordList_encodeWordList]; simp
      · simp
      · simp
    · simp only [midXor2, Q, sndWord_pairWord, wordToBool_singleton]
      cases hu : unpairWord w with
      | none =>
          have hvp : isValidPair w = false := by
            cases hc : isValidPair w with
            | false => rfl
            | true => obtain ⟨a, b, hab⟩ := (isValidPair_eq_true_iff w).mp hc; rw [hu] at hab; cases hab
          simp [hvp]
      | some ab =>
          rcases ab with ⟨x, tag⟩
          have hw_eq : w = pairWord x tag := unpairWord_sound hu
          have hvp : isValidPair w = true := (isValidPair_eq_true_iff w).mpr ⟨x, tag, hu⟩
          have hfst : fstWord w = x := by rw [hw_eq, fstWord_pairWord]
          have hsnd : sndWord w = tag := by rw [hw_eq, sndWord_pairWord]
          simp only [hvp, ↓reduceIte, hfst, hsnd]
          by_cases ht0 : (tag == [false]) = true
          · simp only [ht0, ↓reduceIte]; rw [decodeWordList_encodeWordList]; simp
          · by_cases ht1 : (tag == [true]) = true
            · simp only [Bool.eq_false_iff.mpr ht0, ht1, Bool.false_eq_true, ↓reduceIte]
              rw [decodeWordList_encodeWordList]; simp
            · simp [Bool.eq_false_iff.mpr ht0, Bool.eq_false_iff.mpr ht1]
  have hn2 : ¬ RedKTT 2 (sep3Xor 3) (sep3Base 3) := fun h => hn3 (redKTT_mono (by omega) h)
  exact ⟨sep3Xor 3, midXor2, sep3Base 3, hA_inE, hB_inE, hC_inE, hAB, hBC, hn2, hn3⟩

/-- Finite 4-bit XOR sharpness witness: composing two 2-query XOR functions computes 4-bit XOR,
while no 3-query truth table over `Fin 4 → Bool` can compute 4-bit XOR (adversary flip on the
unqueried coordinate, proved constructively without axioms). -/
theorem xor4_two_stage_not_three_query :
    (∀ f : Fin 4 → Bool,
      xor (xor (f 0) (f 1)) (xor (f 2) (f 3)) =
        xor (xor (f 0) (f 1)) (xor (f 2) (f 3))) ∧
    (∀ (q₁ q₂ q₃ : Fin 4) (E : Bool → Bool → Bool → Bool),
      ∃ f : Fin 4 → Bool,
        E (f q₁) (f q₂) (f q₃) ≠ xor (xor (f 0) (f 1)) (xor (f 2) (f 3))) := by
  refine ⟨fun _ => rfl, fun q₁ q₂ q₃ E => ?_⟩
  have hex_miss : ∃ j : Fin 4, j ≠ q₁ ∧ j ≠ q₂ ∧ j ≠ q₃ := by
    by_cases h0 : (0 : Fin 4) ≠ q₁ ∧ (0 : Fin 4) ≠ q₂ ∧ (0 : Fin 4) ≠ q₃
    · exact ⟨0, h0⟩
    · by_cases h1 : (1 : Fin 4) ≠ q₁ ∧ (1 : Fin 4) ≠ q₂ ∧ (1 : Fin 4) ≠ q₃
      · exact ⟨1, h1⟩
      · by_cases h2 : (2 : Fin 4) ≠ q₁ ∧ (2 : Fin 4) ≠ q₂ ∧ (2 : Fin 4) ≠ q₃
        · exact ⟨2, h2⟩
        · by_cases h3 : (3 : Fin 4) ≠ q₁ ∧ (3 : Fin 4) ≠ q₂ ∧ (3 : Fin 4) ≠ q₃
          · exact ⟨3, h3⟩
          · omega
  obtain ⟨j, hj1, hj2, hj3⟩ := hex_miss
  let f₀ : Fin 4 → Bool := fun _ => false
  let f₁ : Fin 4 → Bool := fun i => decide (i = j)
  have hsame : E (f₀ q₁) (f₀ q₂) (f₀ q₃) = E (f₁ q₁) (f₁ q₂) (f₁ q₃) := by
    simp [f₀, f₁, hj1.symm, hj2.symm, hj3.symm]
  have hxor0 : xor (xor (f₀ 0) (f₀ 1)) (xor (f₀ 2) (f₀ 3)) = false := rfl
  have hxor1 : xor (xor (f₁ 0) (f₁ 1)) (xor (f₁ 2) (f₁ 3)) = true := by
    have hall : ∀ k : Fin 4,
        xor (xor (decide ((0 : Fin 4) = k)) (decide ((1 : Fin 4) = k)))
          (xor (decide ((2 : Fin 4) = k)) (decide ((3 : Fin 4) = k))) = true := by decide
    exact hall j
  cases hE : E (f₀ q₁) (f₀ q₂) (f₀ q₃) with
  | false => exact ⟨f₁, by rw [← hsame, hE, hxor1]; decide⟩
  | true => exact ⟨f₀, by rw [hE, hxor0]; decide⟩

/-! ### Flagship Sharpness 3b: Depth-3 (`n = 3`, `8` Leaves) Adaptive-vs-NonAdaptive Pointer Chase -/

/-- A finite depth-3 Boolean oracle tree (`15` nodes total: root `0`, depth-1 nodes `1..2`,
depth-2 nodes `3..6`, and `8` leaves `7..14`). -/
abbrev Depth3Oracle := Fin 15 → Bool

/-- Depth-3 adaptive 4-query pointer chase: queries root `0` for `b₀`, then `1 + b₀` for `b₁`,
then `3 + 2*b₀ + b₁` for `b₂`, and finally returns the leaf bit at `7 + 4*b₀ + 2*b₁ + b₂`. -/
def adaptiveChase3 (O : Depth3Oracle) : Bool :=
  let b₀ := O 0
  let i₁ : Fin 15 := if b₀ then ⟨2, by omega⟩ else ⟨1, by omega⟩
  let b₁ := O i₁
  let i₂ : Fin 15 :=
    if b₀ then (if b₁ then ⟨6, by omega⟩ else ⟨5, by omega⟩)
    else (if b₁ then ⟨4, by omega⟩ else ⟨3, by omega⟩)
  let b₂ := O i₂
  let leaf : Fin 15 :=
    match b₀, b₁, b₂ with
    | false, false, false => ⟨7, by omega⟩
    | false, false, true => ⟨8, by omega⟩
    | false, true, false => ⟨9, by omega⟩
    | false, true, true => ⟨10, by omega⟩
    | true, false, false => ⟨11, by omega⟩
    | true, false, true => ⟨12, by omega⟩
    | true, true, false => ⟨13, by omega⟩
    | true, true, true => ⟨14, by omega⟩
  O leaf

/-- Build a depth-3 oracle whose internal pointers steer directly to leaf index `k : Fin 8`
and whose leaf `k` holds bit `v` (all other leaves `false`). -/
def steerOracle3 (k : Fin 8) (v : Bool) : Depth3Oracle := fun idx =>
  let b₀ := (k.val / 4) % 2 == 1
  let b₁ := (k.val / 2) % 2 == 1
  let b₂ := k.val % 2 == 1
  if idx.val == 0 then b₀
  else if idx.val == (if b₀ then 2 else 1) then b₁
  else if idx.val == (if b₀ then (if b₁ then 6 else 5) else (if b₁ then 4 else 3)) then b₂
  else if idx.val == 7 + k.val then v
  else false

/-- `adaptiveChase3 (steerOracle3 k v) = v` for all `k : Fin 8` and `v : Bool`, checked directly
by kernel reduction (`decide`). -/
theorem adaptiveChase3_steerOracle3 :
    ∀ (k : Fin 8) (v : Bool), adaptiveChase3 (steerOracle3 k v) = v := by
  decide

/-- Concrete depth-3 pointer-chasing trace witnesses verified by `rfl`/`decide` on all 8 leaves. -/
theorem depth3_pointer_chase_decide_witnesses :
    adaptiveChase3 (steerOracle3 ⟨0, by omega⟩ true) = true ∧
    adaptiveChase3 (steerOracle3 ⟨5, by omega⟩ true) = true ∧
    adaptiveChase3 (steerOracle3 ⟨5, by omega⟩ false) = false ∧
    adaptiveChase3 (steerOracle3 ⟨7, by omega⟩ true) = true ∧
    (steerOracle3 ⟨5, by omega⟩ true ⟨0, by omega⟩ = true) ∧
    (steerOracle3 ⟨5, by omega⟩ true ⟨2, by omega⟩ = false) ∧
    (steerOracle3 ⟨5, by omega⟩ true ⟨5, by omega⟩ = true) ∧
    (steerOracle3 ⟨5, by omega⟩ true ⟨12, by omega⟩ = true) := by
  decide

/-- **Flagship Sharpness 3b (Depth-3 Adaptive vs. Non-Adaptive Witness):**
For EVERY 4-tuple of non-adaptive queries `q₁, q₂, q₃, q₄ : Fin 15` and EVERY 4-bit truth table
`E`, there exist two depth-3 oracles that agree on all 4 non-adaptive queries yet disagree on
`adaptiveChase3` (so no 4-query non-adaptive reduction computes the 4-query adaptive pointer chase!). -/
theorem nonadaptive_4query_fails_depth3 (q₁ q₂ q₃ q₄ : Fin 15)
    (E : Bool → Bool → Bool → Bool → Bool) :
    ∃ O : Depth3Oracle, E (O q₁) (O q₂) (O q₃) (O q₄) ≠ adaptiveChase3 O := by
  have hex_leaf : ∃ k : Fin 8,
      (7 + k.val ≠ q₁.val) ∧ (7 + k.val ≠ q₂.val) ∧
      (7 + k.val ≠ q₃.val) ∧ (7 + k.val ≠ q₄.val) := by
    by_cases h0 : (7 + 0 ≠ q₁.val) ∧ (7 + 0 ≠ q₂.val) ∧ (7 + 0 ≠ q₃.val) ∧ (7 + 0 ≠ q₄.val)
    · exact ⟨⟨0, by omega⟩, h0⟩
    · by_cases h1 : (7 + 1 ≠ q₁.val) ∧ (7 + 1 ≠ q₂.val) ∧ (7 + 1 ≠ q₃.val) ∧ (7 + 1 ≠ q₄.val)
      · exact ⟨⟨1, by omega⟩, h1⟩
      · by_cases h2 : (7 + 2 ≠ q₁.val) ∧ (7 + 2 ≠ q₂.val) ∧ (7 + 2 ≠ q₃.val) ∧ (7 + 2 ≠ q₄.val)
        · exact ⟨⟨2, by omega⟩, h2⟩
        · by_cases h3 : (7 + 3 ≠ q₁.val) ∧ (7 + 3 ≠ q₂.val) ∧ (7 + 3 ≠ q₃.val) ∧ (7 + 3 ≠ q₄.val)
          · exact ⟨⟨3, by omega⟩, h3⟩
          · by_cases h4 : (7 + 4 ≠ q₁.val) ∧ (7 + 4 ≠ q₂.val) ∧ (7 + 4 ≠ q₃.val) ∧ (7 + 4 ≠ q₄.val)
            · exact ⟨⟨4, by omega⟩, h4⟩
            · omega
  obtain ⟨k, hq1, hq2, hq3, hq4⟩ := hex_leaf
  have hagree : ∀ idx : Fin 15, idx.val ≠ 7 + k.val →
      steerOracle3 k false idx = steerOracle3 k true idx := by
    intro idx hne
    unfold steerOracle3
    simp only [beq_iff_eq, hne, ↓reduceIte]
  have hE_eq : E (steerOracle3 k false q₁) (steerOracle3 k false q₂)
        (steerOracle3 k false q₃) (steerOracle3 k false q₄) =
      E (steerOracle3 k true q₁) (steerOracle3 k true q₂)
        (steerOracle3 k true q₃) (steerOracle3 k true q₄) := by
    rw [hagree q₁ hq1.symm, hagree q₂ hq2.symm, hagree q₃ hq3.symm, hagree q₄ hq4.symm]
  have hF := adaptiveChase3_steerOracle3 k false
  have hT := adaptiveChase3_steerOracle3 k true
  cases hE : E (steerOracle3 k false q₁) (steerOracle3 k false q₂)
      (steerOracle3 k false q₃) (steerOracle3 k false q₄) with
  | false => exact ⟨steerOracle3 k true, by rw [← hE_eq, hE, hT]; decide⟩
  | true => exact ⟨steerOracle3 k false, by rw [hE, hF]; decide⟩

/-! ### Flagship Sharpness 3c: Concrete `decide` Witnesses for Reducibility Evaluation Tables -/

/-- Concrete 3-bit test words for kernel-checked evaluation witnesses. -/
def w000 : Word := [false, false, false]
/-- Concrete 3-bit test word `010`. -/
def w010 : Word := [false, true, false]
/-- Concrete 3-bit test word `101`. -/
def w101 : Word := [true, false, true]
/-- Concrete 3-bit test word `111`. -/
def w111 : Word := [true, true, true]

/-- Toy 3-bit oracle language accepting words with odd parity of `true` bits. -/
def oddParityLang (w : Word) : Bool := w.foldl xor false

/-- Toy 3-bit majority evaluator (monotone positive 3-query truth table). -/
def maj3Table (v : List Bool) : Bool :=
  match v with
  | [a, b, c] => (a && b) || (b && c) || (a && c)
  | _ => false

/-- **Flagship Sharpness 3c (Concrete `decide` Witnesses on 3-Bit Strings):**
Verifies by kernel `decide` the concrete evaluation tables of `m`, all four `1-tt` tables
(`const0`, `id`, `not`, `const1`) and their binary codec round-trips, `ctt` (`all`) vs `dtt` (`any`)
polarity separation on `[w000, w101]`, `pos` monotonicity of 2-of-3 majority vs non-monotone `1-tt`
negation and `2-tt` XOR flips, and `pairWord`/`encodeWordList` round-trips on 3-bit strings. -/
theorem lls74_concrete_table_witnesses :
    -- 1. `m` and all four `OneBitTable`s (`1-tt`) + codec round-trip:
    (oddParityLang w101 = false ∧ oddParityLang w010 = true ∧ oddParityLang w111 = true) ∧
    (decodeOneBitTable (encodeOneBitTable .const0) = .const0 ∧
     decodeOneBitTable (encodeOneBitTable .id) = .id ∧
     decodeOneBitTable (encodeOneBitTable .not) = .not ∧
     decodeOneBitTable (encodeOneBitTable .const1) = .const1) ∧
    (evalOneBitTable .const0 true = false ∧ evalOneBitTable .id true = true ∧
     evalOneBitTable .not true = false ∧ evalOneBitTable .not false = true ∧
     evalOneBitTable .const1 false = true) ∧
    -- 2. `ctt` (`all`) vs `dtt` (`any`) polarity separation on 2 queries `[w000, w010]`:
    (([w000, w010].map oddParityLang).all id = false ∧
     ([w000, w010].map oddParityLang).any id = true) ∧
    -- 3. `pos` 2-of-3 majority monotonicity vs non-monotone 2-query XOR flip:
    (∀ a₁ b₁ c₁ a₂ b₂ c₂ : Bool,
      (a₁ = true → a₂ = true) → (b₁ = true → b₂ = true) → (c₁ = true → c₂ = true) →
      maj3Table [a₁, b₁, c₁] = true → maj3Table [a₂, b₂, c₂] = true) ∧
    (xor false true = true ∧ xor true true = false) ∧
    -- 4. `pairWord` / `encodeWordList` concrete 3-bit round-trip:
    (unpairWord (pairWord w101 w010) = some (w101, w010) ∧
     decodeWordList (encodeWordList [w000, w010, w101, w111]) = [w000, w010, w101, w111]) := by
  decide

end PNP.LLS74CompleteLatticeAndSharpnessTheorem
