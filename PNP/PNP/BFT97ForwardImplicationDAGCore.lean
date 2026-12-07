/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BFT97SauerBinarySearchCore

/-!
# The Relativizing Forward Implication DAG Among the Six Hypotheses of Buhrman–Fortnow–Torenvliet (1997)

This module proves the complete forward implication web among the six relativized complexity
hypotheses from Harry Buhrman, Lance Fortnow, and Leen Torenvliet, *"Six Hypotheses in Search of a
Theorem"* (*Proceedings of the Twelfth Annual IEEE Conference on Computational Complexity (CCC '97)*,
pp. 2–12, `doi:10.1109/ccc.1997.612295`), relativizing uniformly to every Boolean oracle `A`:

```
  H1^A (P^A = NP^A)
    │
    ▼
  H2^A (SAT^A ≤_{tt}^{P,A} P^A-sel)
    │
    ▼
  H3^A (∃ k ≥ 2, SAT^A ≤_{tt}^{P,A} P^A-mc(k))
    │
    ▼
  H4^A (FP_{||}^{NP^A} = FP^{NP^A[O(log n)]})
   ╱ ╲
  ▼   ▼
H5^A  H6^A
```

where `H5^A` is `SAT^A ∈ P^A-mc(O(log n))` and `H6^A` is `PromiseUSAT^A ∈ P^A`.

## Contents

1. **Compositional `RunsTo` Algebra and Modular Sauer–Shelah Candidate Generation (`Section 1`):**
   Provides the existential execution predicate `RunsTo` and modular polynomial-time stage lemmas
   (`h3_stage1_flat_spec`, `h3_stage2_sauer_spec`, `h3_stage3_push_spec`) composing into
   `h3CandGenProg_spec`.
2. **Main Collapse Theorem `H3^A → H4^A` (`Section 2`):**
   Constructs clocked adaptive `OracleProg` machines witnessing `FP_{||}^{NP^A} = FP^{NP^A[O(log n)]}`
   from any truth-table reduction from `SAT^A` to a `k`-approximable set (`bft97_H3_implies_H4`).
3. **Downstream Collapses `H4^A → H5^A` and `H4^A → H6^A` (`Section 3`):**
   Uses a shared logarithmic history-simulation engine (`h4_sim_histories_spec`) to prove
   `SAT^A ∈ P^A-mc(O(log n))` (`bft97_H4_implies_H5`) and `PromiseUSAT^A ∈ P^A`
   (`bft97_H4_implies_H6`).
4. **Unified Implication DAG Capstones (`Section 4`):**
   Packages all five direct edges and transitive consequences uniformly for every oracle `A`
   (`bft97_six_hypotheses_implication_dag`) and specializes to unrelativized classes at
   `emptyOracle`.
-/

set_option autoImplicit false

namespace PNP.BFT97ForwardImplicationDAGCore

open scoped BigOperators
open PNP.BFT97SixHypothesesAndSauerCore
open PNP.BFT97SauerBinarySearchCore

/-! ## Section 1: `RunsTo` Algebra and Modular Sauer–Shelah Candidate Generation -/

/-- Existential clocked execution predicate: `p` halts on `(A, x)` within `fuel` steps and outputs
`out`. -/
def RunsTo (p : OracleProg) (A : Oracle) (x : Word) (fuel : Nat) (out : Word) : Prop :=
  ∃ r : RunOut, p.run A x fuel = some r ∧ r.output = out

/-- Monotonicity of `RunsTo` in the fuel budget. -/
theorem RunsTo.mono {p : OracleProg} {A : Oracle} {x out : Word} {f₁ f₂ : Nat}
    (hle : f₁ ≤ f₂) (h : RunsTo p A x f₁ out) : RunsTo p A x f₂ out := by
  rcases h with ⟨r, hr, ho⟩
  obtain ⟨r', hr', ho', _⟩ := OracleProg.run_fuel_mono hle hr
  exact ⟨r', hr', ho'.trans ho⟩

/-- Primitive stepping rule for `RunsTo`. -/
theorem RunsTo.prim (op : PrimWordOp) (A : Oracle) (x : Word) {fuel : Nat}
    (h : primCost op x ≤ fuel) : RunsTo (.prim op) A x fuel (evalPrim op x) :=
  OracleProg.run_prim_of_le op A x h

/-- Primitive stepping rule with explicit output rewrite. -/
theorem RunsTo.prim_eq (op : PrimWordOp) (A : Oracle) (x out : Word) {fuel : Nat}
    (heq : evalPrim op x = out) (h : out.length + x.length + 1 ≤ fuel) :
    RunsTo (.prim op) A x fuel out := by
  have hc : primCost op x ≤ fuel := by unfold primCost; rw [heq]; exact h
  simpa [heq] using RunsTo.prim op A x hc

/-- Sequential composition rule for `RunsTo`. -/
theorem RunsTo.seq {p₁ p₂ : OracleProg} {A : Oracle} {x mid out : Word} {f₁ f₂ fuel : Nat}
    (h1 : RunsTo p₁ A x f₁ mid) (h2 : RunsTo p₂ A mid f₂ out) (hle : f₁ + f₂ ≤ fuel) :
    RunsTo (.seq p₁ p₂) A x fuel out := by
  rcases h1 with ⟨r1, hr1, ho1⟩
  rcases h2 with ⟨r2, hr2, ho2⟩
  obtain ⟨r, hr, ho⟩ := OracleProg.run_seq_of_le hr1 (ho1 ▸ hr2) hle
  exact ⟨r, hr, ho.trans ho2⟩

/-- Pairing rule for `RunsTo`. -/
theorem RunsTo.pair {p₁ p₂ : OracleProg} {A : Oracle} {x o₁ o₂ : Word} {f₁ f₂ fuel : Nat}
    (h1 : RunsTo p₁ A x f₁ o₁) (h2 : RunsTo p₂ A x f₂ o₂)
    (hle : f₁ + f₂ + (pairWord o₁ o₂).length + 1 ≤ fuel) :
    RunsTo (.pair p₁ p₂) A x fuel (pairWord o₁ o₂) := by
  rcases h1 with ⟨r1, hr1, ho1⟩
  rcases h2 with ⟨r2, hr2, ho2⟩
  obtain ⟨r, hr, ho⟩ := OracleProg.run_pair_of_le (fuel := fuel) hr1 hr2 (by rw [ho1, ho2]; exact hle)
  exact ⟨r, hr, by rw [ho, ho1, ho2]⟩

/-- Conditional `true`-branch rule for `RunsTo`. -/
theorem RunsTo.ite_true {c t f : OracleProg} {A : Oracle} {x cb out : Word} {fc ft fuel : Nat}
    (hc : RunsTo c A x fc cb) (hbit : cb.headD false = true)
    (ht : RunsTo t A x ft out) (hle : fc + ft ≤ fuel) :
    RunsTo (.ite c t f) A x fuel out := by
  rcases hc with ⟨rc, hrc, hoc⟩
  rcases ht with ⟨rt, hrt, hot⟩
  obtain ⟨r, hr, ho⟩ := OracleProg.run_ite_true_of_le hrc (hoc ▸ hbit) hrt hle
  exact ⟨r, hr, ho.trans hot⟩

/-- Conditional `false`-branch rule for `RunsTo`. -/
theorem RunsTo.ite_false {c t f : OracleProg} {A : Oracle} {x cb out : Word} {fc ff fuel : Nat}
    (hc : RunsTo c A x fc cb) (hbit : cb.headD false = false)
    (hf : RunsTo f A x ff out) (hle : fc + ff ≤ fuel) :
    RunsTo (.ite c t f) A x fuel out := by
  rcases hc with ⟨rc, hrc, hoc⟩
  rcases hf with ⟨rf, hrf, hof⟩
  obtain ⟨r, hr, ho⟩ := OracleProg.run_ite_false_of_le hrc (hoc ▸ hbit) hrf hle
  exact ⟨r, hr, ho.trans hof⟩

/-- Raw `mapList` rule for `RunsTo` on any input word `x`. -/
theorem RunsTo.mapList_raw {body : OracleProg} {A : Oracle} {x : Word}
    {f : Word → Word} {bound fuel : Nat}
    (hstep : ∀ w ∈ decodeWordList x, RunsTo body A w bound (f w))
    (hle : x.length + 1 + (decodeWordList x).length * (bound + 1) +
      (encodeWordList ((decodeWordList x).map f)).length + 1 ≤ fuel) :
    RunsTo (.mapList body) A x fuel (encodeWordList ((decodeWordList x).map f)) :=
  OracleProg.run_mapList_raw_of_le hstep hle

/-- Canonical `mapList` rule for `RunsTo` on `encodeWordList xs`. -/
theorem RunsTo.mapList {body : OracleProg} {A : Oracle} {xs : List Word}
    {f : Word → Word} {bound fuel : Nat}
    (hstep : ∀ w ∈ xs, RunsTo body A w bound (f w))
    (hle : (encodeWordList xs).length + 1 + xs.length * (bound + 1) +
      (encodeWordList (xs.map f)).length + 1 ≤ fuel) :
    RunsTo (.mapList body) A (encodeWordList xs) fuel (encodeWordList (xs.map f)) :=
  OracleProg.run_mapList_of_le hstep hle

/-- Helper bounding `(C * N ^ E + a) ^ d` by a single polynomial term `((C + a) ^ d) * N ^ (E * d)`
whenever `1 ≤ N`. -/
theorem poly_pow_le {C E a d N : Nat} (hN : 1 ≤ N) :
    (C * N ^ E + a) ^ d ≤ (C + a) ^ d * N ^ (E * d) := by
  have h1 : C * N ^ E + a ≤ (C + a) * N ^ E := by
    have : 1 ≤ N ^ E := Nat.pow_pos hN; nlinarith
  calc (C * N ^ E + a) ^ d ≤ ((C + a) * N ^ E) ^ d := Nat.pow_le_pow_left h1 d
    _ = (C + a) ^ d * N ^ (E * d) := by rw [mul_pow, ← pow_mul]

/-- Helper dominating a sum of two polynomial terms `A * N ^ a + B * N ^ b` by `(A + B) * N ^ (max a b)`. -/
theorem poly_add_le {A B a b N : Nat} (hN : 1 ≤ N) :
    A * N ^ a + B * N ^ b ≤ (A + B) * N ^ (max a b) := by
  have ha : N ^ a ≤ N ^ max a b := Nat.pow_le_pow_right hN (le_max_left a b)
  have hb : N ^ b ≤ N ^ max a b := Nat.pow_le_pow_right hN (le_max_right a b)
  have h1 := Nat.mul_le_mul_left A ha
  have h2 := Nat.mul_le_mul_left B hb
  rw [Nat.add_mul]; omega

/-- Polynomial upper bound on `Nat.choose M k` (`Nat.choose M k ≤ (M + 1) ^ k`). -/
theorem choose_le_pow_succ (M k : Nat) : Nat.choose M k ≤ (M + 1) ^ k := by
  induction M generalizing k with
  | zero => cases k <;> simp
  | succ M ih =>
      cases k with
      | zero => simp
      | succ k' =>
          rw [Nat.choose_succ_succ]
          have h1 := ih (k' + 1); have h2 := ih k'
          calc Nat.choose M k' + Nat.choose M (k' + 1)
              ≤ (M + 1) ^ k' + (M + 1) ^ (k' + 1) := Nat.add_le_add h2 h1
            _ = (M + 1) ^ k' * (M + 2) := by rw [pow_succ]; ring
            _ ≤ (M + 2) ^ k' * (M + 2) :=
                Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) k')
            _ = (M + 2) ^ (k' + 1) := by rw [pow_succ]

/-- Candidate-vector generator `OracleProg` used in `H3^A → H4^A`: runs `QGen_par`, maps `QGen_tt`,
flattens queries, invokes `G_mc` on all `k`-tuples, runs `sauerEnum`, and pushes candidate vectors
through `Eval_tt`, returning `pairWord φsW (encodeWordList U)`. -/
def h3CandGenProg (QGen_par QGen_tt Eval_tt G_mc : OracleProg) (k : Nat) : OracleProg :=
  let step1 : OracleProg := .seq QGen_par (.pair (.prim .idOp) (.mapList QGen_tt))
  let getFlat : OracleProg := .seq (.prim .sndOp) (.prim .flattenListsOp)
  let getCandsM : OracleProg :=
    .seq getFlat
      (.seq (.pair (.prim .listLenOp) (.seq (.prim (.genKTuplesOp k)) (.mapList G_mc)))
        (.prim (.sauerEnumOp k)))
  let evalOneVec : OracleProg :=
    .seq (.prim .sliceEvalInputsOp) (.seq (.mapList Eval_tt) (.prim .listHeadBitsOp))
  let getU : OracleProg :=
    .seq (.pair (.prim .idOp) getCandsM)
      (.seq (.prim .pairWithEachOp) (.mapList evalOneVec))
  .seq step1 (.pair (.prim .fstOp) getU)

/-- Adaptive next-query `OracleProg` for `H3^A → H4^A`: Phase 1 (`hist.length < B₁`) emits
`censusCNF` for the range midpoint; Phase 2 emits `subsetSatCNF` on the left half of `R`. -/
def h3NextQProg (QGen_par QGen_tt Eval_tt G_mc : OracleProg) (k c₁ d₁ : Nat) : OracleProg :=
  let candGen := h3CandGenProg QGen_par QGen_tt Eval_tt G_mc k
  let getPhi := .seq (.prim .fstOp) QGen_par
  let getMid :=
    .seq (.pair (.seq getPhi (.prim .listLenOp)) (.prim .sndOp))
      (.seq (.prim .replayRangeOp) (.prim .rangeMidOp))
  let phase1 := .seq (.pair getPhi getMid) (.prim .cnfCensusOp)
  let getPhiU := .seq (.prim .fstOp) candGen
  let getH1 := .prim (.sliceHistOp c₁ d₁ false)
  let getH2 := .prim (.sliceHistOp c₁ d₁ true)
  let getWStar :=
    .seq (.pair (.seq getPhiU (.seq (.prim .fstOp) (.prim .listLenOp))) getH1)
      (.seq (.prim .replayRangeOp) (.prim .extractRangeLoOp))
  let getUw := .seq (.pair (.seq getPhiU (.prim .sndOp)) getWStar) (.prim .filterWeightOp)
  let getR := .seq (.pair getUw getH2) (.prim .replayCandsOp)
  let phase2 :=
    .seq (.pair (.seq getPhiU (.prim .fstOp)) (.seq getR (.prim (.splitHalfOp false))))
      (.prim .cnfSubsetSatOp)
  .ite (.prim (.histPhaseOp c₁ d₁)) phase1 phase2

/-- Adaptive finish `OracleProg` for `H3^A → H4^A`: replays both binary-search phases, checks that
candidate `v̂ = R.getD 0 []` has length `m`, and invokes `Post_par` on `(x, v̂)`. -/
def h3FinishProg (QGen_par Post_par QGen_tt Eval_tt G_mc : OracleProg) (k c₁ d₁ : Nat) :
    OracleProg :=
  let candGen := h3CandGenProg QGen_par QGen_tt Eval_tt G_mc k
  let getPhiU := .seq (.prim .fstOp) candGen
  let getH1 := .prim (.sliceHistOp c₁ d₁ false)
  let getH2 := .prim (.sliceHistOp c₁ d₁ true)
  let getWStar :=
    .seq (.pair (.seq getPhiU (.seq (.prim .fstOp) (.prim .listLenOp))) getH1)
      (.seq (.prim .replayRangeOp) (.prim .extractRangeLoOp))
  let getUw := .seq (.pair (.seq getPhiU (.prim .sndOp)) getWStar) (.prim .filterWeightOp)
  let getR := .seq (.pair getUw getH2) (.prim .replayCandsOp)
  let getV := .seq getR (.prim (.listGetOp 0))
  let cond :=
    .seq (.pair (.seq getV (.prim .lenUnaryOp))
        (.seq getPhiU (.seq (.prim .fstOp) (.prim .listLenOp))))
      (.prim .eqPairOp)
  .ite cond (.seq (.pair (.prim .fstOp) getV) Post_par) (.prim (.constOp []))

/-- Flattening length bounds for `qsList.map decodeWordList`. -/
theorem flatten_decodeWordList_bounds (ls : List Word) :
    (ls.map decodeWordList).flatten.length ≤ (encodeWordList ls).length ∧
    (∀ y ∈ (ls.map decodeWordList).flatten, y.length ≤ (encodeWordList ls).length) ∧
    (encodeWordList (ls.map decodeWordList).flatten).length ≤ 2 * (encodeWordList ls).length + 2 := by
  have haux : ∀ xs : List Word,
      (xs.map decodeWordList).flatten.length ≤ (encodeWordList xs).length ∧
      (∀ y ∈ (xs.map decodeWordList).flatten, y.length ≤ (encodeWordList xs).length) ∧
      ((xs.map decodeWordList).flatten.map (fun y => 2 * y.length + 2)).sum ≤
        2 * (encodeWordList xs).length := by
    intro xs; induction xs with
    | nil => simp [encodeWordList]
    | cons w ws ih =>
        obtain ⟨hw1, hw2, hw3⟩ := decodeWordList_bounds w
        have hwsum : ((decodeWordList w).map (fun y => 2 * y.length + 2)).sum ≤ w.length := by
          rw [encodeWordList_length] at hw3; omega
        simp only [List.map_cons, List.flatten_cons, List.length_append, List.map_append,
          List.sum_append, encodeWordList, List.length_cons, encodePrefixed_length]
        refine ⟨by omega, fun y hy => ?_, by omega⟩
        rcases List.mem_append.mp hy with hy1 | hy2
        · have := hw2 y hy1; omega
        · have := ih.2.1 y hy2; omega
  obtain ⟨h1, h2, h3⟩ := haux ls
  refine ⟨h1, h2, ?_⟩
  rw [encodeWordList_length]; omega

/-- Modular Stage 1 of `h3CandGenProg`: executes `step1` and `getFlat` in uniform polynomial time,
producing `hdr = pairWord φsW (encodeWordList qsList)` and flattened query list `ys`. -/
theorem h3_stage1_flat_spec (A : Oracle) (QGen_par QGen_tt : OracleProg)
    (c_p d_p c_tt d_tt : Nat)
    (hPar : ∀ x : Word, ∃ r₁ : RunOut, QGen_par.run A x (c_p * (x.length + 1) ^ d_p) = some r₁)
    (hQtt : ∀ φ : Word, ∃ r₁ : RunOut, QGen_tt.run A φ (c_tt * (φ.length + 1) ^ d_tt) = some r₁) :
    ∃ (C1 K1 : Nat), ∀ x : Word,
      ∃ (φsW : Word) (qsList : List Word) (r_par : RunOut),
        QGen_par.run A x (c_p * (x.length + 1) ^ d_p) = some r_par ∧
        r_par.output = φsW ∧
        qsList.length = (decodeWordList φsW).length ∧
        (∀ (i : Nat) (hi : i < (decodeWordList φsW).length) (r1 : RunOut),
          QGen_tt.run A ((decodeWordList φsW)[i]'hi)
            (c_tt * (((decodeWordList φsW)[i]'hi).length + 1) ^ d_tt) = some r1 →
          qsList.getD i [] = r1.output) ∧
        let hdr := pairWord φsW (encodeWordList qsList)
        let ys := (qsList.map decodeWordList).flatten
        RunsTo (.seq QGen_par (.pair (.prim .idOp) (.mapList QGen_tt))) A x
          (C1 * (x.length + 1) ^ K1) hdr ∧
        RunsTo (.seq (.prim .sndOp) (.prim .flattenListsOp)) A hdr
          (C1 * (x.length + 1) ^ K1) (encodeWordList ys) ∧
        hdr.length ≤ C1 * (x.length + 1) ^ K1 ∧
        (encodeWordList ys).length ≤ C1 * (x.length + 1) ^ K1 := by
  let B := c_p + 1
  let Bq := (c_tt + 1) * (B + 1) ^ d_tt
  let K1 := d_p * d_tt + d_p + 1
  let C1 := 120 * (B + 1) * (Bq + 2)
  refine ⟨C1, K1, fun x => ?_⟩
  set N := x.length + 1 with hNdef
  have hN1 : 1 ≤ N := Nat.succ_pos _
  obtain ⟨r_par, hr_par⟩ := hPar x
  set φsW := r_par.output
  set φs := decodeWordList φsW
  have hφsW_le : φsW.length ≤ B * N ^ d_p := by
    have hro := OracleProg.run_output_length_le _ _ _ _ r_par hr_par
    rw [← hNdef] at hro
    have hle : c_p * N ^ d_p ≤ B * N ^ d_p := Nat.mul_le_mul_right _ (by dsimp only [B]; omega)
    exact le_trans hro hle
  obtain ⟨hφs_len, hφs_mem, _⟩ := decodeWordList_bounds φsW
  let qBound := Bq * N ^ (d_p * d_tt)
  have hqBound_ge : ∀ φ ∈ φs, c_tt * (φ.length + 1) ^ d_tt ≤ qBound := by
    intro φ hφ
    have h1 : φ.length + 1 ≤ B * N ^ d_p + 1 := by have := hφs_mem φ hφ; omega
    have h2 : (B * N ^ d_p + 1) ^ d_tt ≤ (B + 1) ^ d_tt * N ^ (d_p * d_tt) := poly_pow_le hN1
    calc c_tt * (φ.length + 1) ^ d_tt
        ≤ (c_tt + 1) * ((B + 1) ^ d_tt * N ^ (d_p * d_tt)) :=
          Nat.mul_le_mul (by omega) (le_trans (Nat.pow_le_pow_left h1 d_tt) h2)
      _ = qBound := by dsimp only [qBound, Bq]; ring
  let qOut : Word → Word := fun φ =>
    match QGen_tt.run A φ qBound with | some r => r.output | none => []
  have hqStep : ∀ φ ∈ φs, RunsTo QGen_tt A φ qBound (qOut φ) := by
    intro φ hφ
    obtain ⟨r1, hr1⟩ := hQtt φ
    obtain ⟨r1', hr1', _⟩ := OracleProg.run_fuel_mono (hqBound_ge φ hφ) hr1
    exact ⟨r1', hr1', by simp [qOut, hr1']⟩
  set qsList := φs.map qOut
  set qsListW := encodeWordList qsList
  set hdr := pairWord φsW qsListW
  set ys := (qsList.map decodeWordList).flatten
  have hqs_mem : ∀ w ∈ qsList, w.length ≤ qBound := by
    intro w hw; simp only [qsList, List.mem_map] at hw
    rcases hw with ⟨φ, hφ, rfl⟩
    obtain ⟨r, hr, ho⟩ := hqStep φ hφ
    rw [← ho]; exact OracleProg.run_output_length_le _ _ _ _ r hr
  have h1K : 1 ≤ N ^ K1 := Nat.pow_pos hN1
  have hqsW_le : qsListW.length ≤ (B * (2 * Bq + 2) + 2) * N ^ K1 := by
    have hu := encodeWordList_length_le_of_uniform qsList qBound hqs_mem
    have hl : qsList.length ≤ B * N ^ d_p := by
      have := le_trans hφs_len hφsW_le; simp only [qsList, List.length_map]; exact this
    have hpow1 : N ^ d_p * N ^ (d_p * d_tt) ≤ N ^ K1 := by
      rw [← pow_add]; exact Nat.pow_le_pow_right hN1 (by dsimp only [K1]; omega)
    have hpow2 : N ^ d_p ≤ N ^ K1 := Nat.pow_le_pow_right hN1 (by dsimp only [K1]; omega)
    have h2q : 2 * qBound + 2 = 2 * Bq * N ^ (d_p * d_tt) + 2 := by dsimp only [qBound]; ring
    have hprod : qsList.length * (2 * qBound + 2) ≤ B * (2 * Bq + 2) * N ^ K1 := by
      calc qsList.length * (2 * qBound + 2)
          ≤ (B * N ^ d_p) * (2 * Bq * N ^ (d_p * d_tt) + 2) :=
            Nat.mul_le_mul hl (le_of_eq h2q)
        _ = 2 * B * Bq * (N ^ d_p * N ^ (d_p * d_tt)) + 2 * B * N ^ d_p := by ring
        _ ≤ 2 * B * Bq * N ^ K1 + 2 * B * N ^ K1 :=
            Nat.add_le_add (Nat.mul_le_mul_left _ hpow1) (Nat.mul_le_mul_left _ hpow2)
        _ = B * (2 * Bq + 2) * N ^ K1 := by ring
    change qsListW.length ≤ _ at hu
    rw [Nat.add_mul]; linarith only [hu, hprod, h1K]
  have hφsW_K : φsW.length ≤ B * N ^ K1 :=
    le_trans hφsW_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN1 (by dsimp only [K1]; omega)))
  have hhdr_le : hdr.length ≤ (3 * B * (2 * Bq + 2) + 6) * N ^ K1 := by
    have hp : hdr.length = 2 * φsW.length + 1 + qsListW.length := pairWord_length φsW qsListW
    have hexp : (3 * B * (2 * Bq + 2) + 6) * N ^ K1 =
        2 * (B * (2 * Bq + 2) * N ^ K1) + B * (2 * Bq + 2) * N ^ K1 + 6 * N ^ K1 := by ring
    have hB1 : B * N ^ K1 ≤ B * (2 * Bq + 2) * N ^ K1 :=
      Nat.mul_le_mul_right _ (by nlinarith)
    rw [hexp]; rw [Nat.add_mul] at hqsW_le; linarith only [hp, hφsW_K, hB1, hqsW_le, h1K]
  have hysW_le : (encodeWordList ys).length ≤ (2 * B * (2 * Bq + 2) + 8) * N ^ K1 := by
    have hf := (flatten_decodeWordList_bounds qsList).2.2
    change (encodeWordList ys).length ≤ 2 * qsListW.length + 2 at hf
    have hexp : (2 * B * (2 * Bq + 2) + 8) * N ^ K1 = 2 * (B * (2 * Bq + 2) * N ^ K1) + 8 * N ^ K1 := by ring
    rw [hexp]; rw [Nat.add_mul] at hqsW_le; linarith only [hf, hqsW_le, h1K]
  have hφq_le : φs.length * (qBound + 1) ≤ B * (Bq + 1) * N ^ K1 := by
    have hl : φs.length ≤ B * N ^ d_p := le_trans hφs_len hφsW_le
    have hpow1 : N ^ d_p * N ^ (d_p * d_tt) ≤ N ^ K1 := by
      rw [← pow_add]; exact Nat.pow_le_pow_right hN1 (by dsimp only [K1]; omega)
    have hpow2 : N ^ d_p ≤ N ^ K1 := Nat.pow_le_pow_right hN1 (by dsimp only [K1]; omega)
    calc φs.length * (qBound + 1) ≤ (B * N ^ d_p) * (Bq * N ^ (d_p * d_tt) + 1) :=
          Nat.mul_le_mul hl le_rfl
      _ = B * Bq * (N ^ d_p * N ^ (d_p * d_tt)) + B * N ^ d_p := by ring
      _ ≤ B * Bq * N ^ K1 + B * N ^ K1 :=
          Nat.add_le_add (Nat.mul_le_mul_left _ hpow1) (Nat.mul_le_mul_left _ hpow2)
      _ = B * (Bq + 1) * N ^ K1 := by ring
  have hC1_ge : 40 * (B * (2 * Bq + 2) + 6) ≤ C1 := by
    dsimp only [C1]; nlinarith
  have hrId : RunsTo (.prim .idOp) A φsW (2 * φsW.length + 1) φsW :=
    RunsTo.prim_eq .idOp A φsW φsW rfl (by omega)
  have hrMap : RunsTo (.mapList QGen_tt) A φsW
      (φsW.length + 1 + φs.length * (qBound + 1) + qsListW.length + 1) qsListW :=
    RunsTo.mapList_raw hqStep le_rfl
  have hrPair : RunsTo (.pair (.prim .idOp) (.mapList QGen_tt)) A φsW
      ((2 * φsW.length + 1) + (φsW.length + 1 + φs.length * (qBound + 1) + qsListW.length + 1) +
        hdr.length + 1) hdr := hrId.pair hrMap le_rfl
  have hrStep1 : RunsTo (.seq QGen_par (.pair (.prim .idOp) (.mapList QGen_tt))) A x
      (C1 * N ^ K1) hdr :=
    RunsTo.seq ⟨r_par, hr_par, rfl⟩ hrPair (by
      have hcp : c_p * (x.length + 1) ^ d_p ≤ B * N ^ K1 := by
        rw [← hNdef]
        exact Nat.mul_le_mul (by dsimp only [B]; omega) (Nat.pow_le_pow_right hN1 (by dsimp only [K1]; omega))
      have hB1 : B * N ^ K1 ≤ B * (2 * Bq + 2) * N ^ K1 := Nat.mul_le_mul_right _ (by nlinarith)
      have hB2 : B * (Bq + 1) * N ^ K1 ≤ B * (2 * Bq + 2) * N ^ K1 := Nat.mul_le_mul_right _ (by nlinarith)
      have hexp : 40 * (B * (2 * Bq + 2) + 6) * N ^ K1 = 40 * (B * (2 * Bq + 2) * N ^ K1) + 240 * N ^ K1 := by ring
      have hqs1 : qsListW.length ≤ B * (2 * Bq + 2) * N ^ K1 + 2 * N ^ K1 := by rwa [Nat.add_mul] at hqsW_le
      have hhd1 : hdr.length ≤ 3 * (B * (2 * Bq + 2) * N ^ K1) + 6 * N ^ K1 := by
        have : (3 * B * (2 * Bq + 2) + 6) * N ^ K1 = 3 * (B * (2 * Bq + 2) * N ^ K1) + 6 * N ^ K1 := by ring
        rwa [this] at hhdr_le
      have hsum : c_p * (x.length + 1) ^ d_p + (2 * φsW.length + 1 +
          (φsW.length + 1 + φs.length * (qBound + 1) + qsListW.length + 1) + hdr.length + 1) ≤
          40 * (B * (2 * Bq + 2) + 6) * N ^ K1 := by
        rw [hexp]; linarith only [hcp, hφsW_K, hB1, hB2, hφq_le, hqs1, hhd1, h1K]
      exact le_trans hsum (Nat.mul_le_mul_right _ hC1_ge))
  have hrSnd : RunsTo (.prim .sndOp) A hdr (qsListW.length + hdr.length + 1) qsListW :=
    RunsTo.prim_eq .sndOp A hdr qsListW (by simp [evalPrim, hdr]) le_rfl
  have hrFlat : RunsTo (.prim .flattenListsOp) A qsListW
      ((encodeWordList ys).length + qsListW.length + 1) (encodeWordList ys) :=
    RunsTo.prim_eq .flattenListsOp A qsListW (encodeWordList ys)
      (by simp [evalPrim, qsListW, ys]) le_rfl
  have hrGetFlat : RunsTo (.seq (.prim .sndOp) (.prim .flattenListsOp)) A hdr
      (C1 * N ^ K1) (encodeWordList ys) := hrSnd.seq hrFlat (by
    have hqs1 : qsListW.length ≤ B * (2 * Bq + 2) * N ^ K1 + 2 * N ^ K1 := by rwa [Nat.add_mul] at hqsW_le
    have hhd1 : hdr.length ≤ 3 * (B * (2 * Bq + 2) * N ^ K1) + 6 * N ^ K1 := by
      have : (3 * B * (2 * Bq + 2) + 6) * N ^ K1 = 3 * (B * (2 * Bq + 2) * N ^ K1) + 6 * N ^ K1 := by ring
      rwa [this] at hhdr_le
    have hys1 : (encodeWordList ys).length ≤ 2 * (B * (2 * Bq + 2) * N ^ K1) + 8 * N ^ K1 := by
      have : (2 * B * (2 * Bq + 2) + 8) * N ^ K1 = 2 * (B * (2 * Bq + 2) * N ^ K1) + 8 * N ^ K1 := by ring
      rwa [this] at hysW_le
    have hexp : 40 * (B * (2 * Bq + 2) + 6) * N ^ K1 = 40 * (B * (2 * Bq + 2) * N ^ K1) + 240 * N ^ K1 := by ring
    have hsum : qsListW.length + hdr.length + 1 + ((encodeWordList ys).length + qsListW.length + 1) ≤
        40 * (B * (2 * Bq + 2) + 6) * N ^ K1 := by
      rw [hexp]; linarith only [hqs1, hhd1, hys1, h1K]
    exact le_trans hsum (Nat.mul_le_mul_right _ hC1_ge))
  have hhdr_C1 : hdr.length ≤ C1 * N ^ K1 :=
    le_trans hhdr_le (Nat.mul_le_mul_right _ (by linarith only [hC1_ge]))
  have hysW_C1 : (encodeWordList ys).length ≤ C1 * N ^ K1 :=
    le_trans hysW_le (Nat.mul_le_mul_right _ (by linarith only [hC1_ge]))
  refine ⟨φsW, qsList, r_par, hr_par, rfl, by simp [qsList, φs], fun i hi r1 hr1 => ?_,
    hrStep1, hrGetFlat, hhdr_C1, hysW_C1⟩
  have hi' : i < φs.length := hi
  have hilt : i < qsList.length := by simp [qsList, hi']
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hilt]
  simp only [Option.getD_some, qsList, List.getElem_map]
  obtain ⟨r1', hr1', ho1'⟩ := hqStep (φs[i]'hi') (List.getElem_mem hi')
  exact ((OracleProg.run_det hr1 hr1').1.trans ho1').symm

/-- Modular Stage 2 of `h3CandGenProg`: given flattened queries `ys` with `(encodeWordList ys).length ≤ C1 * N ^ K1`
and `k`-approximator `G_mc` for `S`, runs `genKTuplesOp k`, `mapList G_mc`, and `sauerEnumOp k` in
uniform polynomial time, producing `candsM` of size `≤ C_U * N ^ K_U` containing `ys.map S`. -/
theorem h3_stage2_sauer_spec (A : Oracle) (k : Nat) (hk : 2 ≤ k) (S : Word → Bool)
    (G_mc : OracleProg) (c_mc d_mc C1 K1 : Nat)
    (hMc : ∀ xs : List Word, xs.length = k →
      let inp := encodeWordList xs
      ∃ r : RunOut, G_mc.run A inp (c_mc * (inp.length + 1) ^ d_mc) = some r ∧
        r.output.length = k ∧ r.output ≠ xs.map S) :
    ∃ (C2 K2 C_U K_U : Nat),
      ∀ (ys : List Word) (N : Nat), 1 ≤ N → (encodeWordList ys).length ≤ C1 * N ^ K1 →
        ∃ candsM : List Word,
          RunsTo (.seq (.pair (.prim .listLenOp) (.seq (.prim (.genKTuplesOp k)) (.mapList G_mc)))
            (.prim (.sauerEnumOp k))) A (encodeWordList ys) (C2 * N ^ K2) (encodeWordList candsM) ∧
          candsM.length ≤ C_U * N ^ K_U ∧
          (∀ v ∈ candsM, v.length = ys.length) ∧
          ys.map S ∈ candsM := by
  let B1 := C1 + 1
  let C_U := (B1 + 1) ^ k
  let K_U := k * K1
  let B_tup := (4 * k + 8) * C_U * B1 + 4
  let eTup := K_U + K1
  let B_mc := (c_mc + 1) * (B_tup + 1) ^ d_mc
  let eMc := eTup * d_mc
  let K2 := K_U + eMc + eTup + K1 + 1
  let C2 := 60 * (C_U + 1) * (B_mc + B_tup + B1 + k + 4)
  refine ⟨C2, K2, C_U, K_U, fun ys N hN1 hysW => ?_⟩
  set M := ys.length
  set ysW := encodeWordList ys
  have hM_le : M ≤ C1 * N ^ K1 := le_trans (le_of_lt (length_lt_encodeWordList ys)) hysW
  have hy_mem : ∀ y ∈ ys, y.length ≤ C1 * N ^ K1 :=
    fun y hy => le_trans (le_of_lt (mem_length_lt_encodeWordList hy)) hysW
  set tuples := increasingTuples M k
  set tupleWords := tuples.map (fun idx => encodeWordList (idx.map (fun i => ys.getD i [])))
  set tuplesW := encodeWordList tupleWords
  have htup_len : tupleWords.length ≤ C_U * N ^ K_U := by
    have h1 : M + 1 ≤ (B1 + 1) * N ^ K1 := by
      have : 1 ≤ N ^ K1 := Nat.pow_pos hN1; dsimp only [B1]; nlinarith
    calc tupleWords.length = tuples.length := List.length_map _
      _ = Nat.choose M k := increasingTuples_length M k
      _ ≤ (M + 1) ^ k := choose_le_pow_succ M k
      _ ≤ ((B1 + 1) * N ^ K1) ^ k := Nat.pow_le_pow_left h1 k
      _ = C_U * N ^ K_U := by rw [mul_pow, ← pow_mul, Nat.mul_comm K1 k]
  have htw_mem : ∀ tw ∈ tupleWords, tw.length ≤ (2 * k + 2) * B1 * N ^ K1 := by
    intro tw htw; simp only [tupleWords, List.mem_map] at htw
    rcases htw with ⟨idx, hidx, rfl⟩
    have hl : (idx.map (fun i => ys.getD i [])).length = k := by simp [mem_increasingTuples_length hidx]
    have hm : ∀ y ∈ idx.map (fun i => ys.getD i []), y.length ≤ C1 * N ^ K1 := by
      intro y hy; simp only [List.mem_map] at hy; rcases hy with ⟨i, hi, rfl⟩
      have hilt : i < ys.length := mem_increasingTuples_lt hidx i hi
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hilt]
      exact hy_mem _ (List.getElem_mem hilt)
    have hu := encodeWordList_length_le_of_uniform _ (C1 * N ^ K1) hm
    rw [hl] at hu
    have : 1 ≤ N ^ K1 := Nat.pow_pos hN1; dsimp only [B1]; nlinarith
  have htuplesW_le : tuplesW.length ≤ B_tup * N ^ eTup := by
    have hu := encodeWordList_length_le_of_uniform tupleWords ((2 * k + 2) * B1 * N ^ K1) htw_mem
    have h1 : 2 * ((2 * k + 2) * B1 * N ^ K1) + 2 ≤ (4 * k + 6) * B1 * N ^ K1 := by
      have : 1 ≤ N ^ K1 := Nat.pow_pos hN1; dsimp only [B1]; nlinarith
    have hprod : tupleWords.length * (2 * ((2 * k + 2) * B1 * N ^ K1) + 2) ≤
        C_U * ((4 * k + 6) * B1) * N ^ eTup := by
      calc tupleWords.length * (2 * ((2 * k + 2) * B1 * N ^ K1) + 2)
          ≤ (C_U * N ^ K_U) * ((4 * k + 6) * B1 * N ^ K1) := Nat.mul_le_mul htup_len h1
        _ = C_U * ((4 * k + 6) * B1) * N ^ eTup := by rw [pow_add]; ring
    have : 1 ≤ N ^ eTup := Nat.pow_pos hN1
    have hB : C_U * ((4 * k + 6) * B1) + 1 ≤ B_tup := by dsimp only [B_tup]; nlinarith
    nlinarith
  let mcBound := B_mc * N ^ eMc
  have hGmc_each : ∀ idx ∈ tuples, ∃ r : RunOut,
      G_mc.run A (encodeWordList (idx.map (fun i => ys.getD i []))) mcBound = some r ∧
      r.output.length = k ∧ r.output ≠ (idx.map (fun i => ys.getD i [])).map S := by
    intro idx hidx
    have hlen : (idx.map (fun i => ys.getD i [])).length = k := by simp [mem_increasingTuples_length hidx]
    obtain ⟨r, hr, hrl, hrne⟩ := hMc (idx.map (fun i => ys.getD i [])) hlen
    have htw_mem' : encodeWordList (idx.map (fun i => ys.getD i [])) ∈ tupleWords :=
      List.mem_map.mpr ⟨idx, hidx, rfl⟩
    have htw_le : (encodeWordList (idx.map (fun i => ys.getD i []))).length + 1 ≤
        B_tup * N ^ eTup + 1 := by
      have hlt : (encodeWordList (idx.map (fun i => ys.getD i []))).length < tuplesW.length :=
        mem_length_lt_encodeWordList htw_mem'
      omega
    have hle : c_mc * ((encodeWordList (idx.map (fun i => ys.getD i []))).length + 1) ^ d_mc ≤
        mcBound := by
      calc c_mc * ((encodeWordList (idx.map (fun i => ys.getD i []))).length + 1) ^ d_mc
          ≤ (c_mc + 1) * (B_tup * N ^ eTup + 1) ^ d_mc :=
            Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left htw_le d_mc)
        _ ≤ (c_mc + 1) * ((B_tup + 1) ^ d_mc * N ^ (eTup * d_mc)) :=
            Nat.mul_le_mul_left _ (poly_pow_le hN1)
        _ = mcBound := by dsimp only [mcBound, B_mc, eMc]; ring
    obtain ⟨r', hr', ho', _⟩ := OracleProg.run_fuel_mono hle hr
    exact ⟨r', hr', ho' ▸ hrl, ho' ▸ hrne⟩
  let gOut : Word → Word := fun tw => match G_mc.run A tw mcBound with | some r => r.output | none => []
  have hGmc_step : ∀ tw ∈ tupleWords, RunsTo G_mc A tw mcBound (gOut tw) := by
    intro tw htw; simp only [tupleWords, List.mem_map] at htw
    rcases htw with ⟨idx, hidx, rfl⟩
    obtain ⟨r, hr, _⟩ := hGmc_each idx hidx
    exact ⟨r, hr, by dsimp only [gOut]; rw [hr]⟩
  set pats := tupleWords.map gOut
  set patsW := encodeWordList pats
  have hpats_len : ∀ p ∈ pats, p.length = k := by
    intro p hp; simp only [pats, tupleWords, List.map_map, List.mem_map] at hp
    rcases hp with ⟨idx, hidx, rfl⟩
    obtain ⟨r, hr, hrl, _⟩ := hGmc_each idx hidx
    dsimp only [Function.comp_apply, gOut]; rw [hr]; exact hrl
  let excl := lookupExclTable tuples pats
  have hexcl_len : ∀ idx, idx.length = k → (excl idx).length = k :=
    fun idx hidx => lookupExclTable_length tuples pats k hpats_len idx hidx
  set candsM := sauerEnum M k excl
  set candsM_W := encodeWordList candsM
  have hcandsM_len : candsM.length ≤ C_U * N ^ K_U := by
    have hss := (bft97_constructive_sauer_shelah_enum M k (by omega) excl hexcl_len).2.2.2
    have h1 : M + 1 ≤ (B1 + 1) * N ^ K1 := by
      have : 1 ≤ N ^ K1 := Nat.pow_pos hN1; dsimp only [B1]; nlinarith
    calc candsM.length ≤ (M + 1) ^ (k - 1) := hss
      _ ≤ (M + 1) ^ k := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ ((B1 + 1) * N ^ K1) ^ k := Nat.pow_le_pow_left h1 k
      _ = C_U * N ^ K_U := by rw [mul_pow, ← pow_mul, Nat.mul_comm K1 k]
  have hvS_mem : ys.map S ∈ candsM := by
    rw [mem_sauerEnum_iff M k excl hexcl_len]
    simp only [isConsistentVec, Bool.and_eq_true, decide_eq_true_eq, List.length_map, M,
      true_and, List.all_eq_true]
    intro idx hidx
    have hmap_idx : idx.map (fun i => (ys.map S).getD i false) =
        (idx.map (fun i => ys.getD i [])).map S := by
      rw [List.map_map]; apply List.map_congr_left; intro i hi
      have hilt : i < ys.length := mem_increasingTuples_lt hidx i hi
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hilt,
        Function.comp_apply]; rfl
    rw [hmap_idx]
    have hpats_eq : pats = tuples.map (fun t => gOut (encodeWordList (t.map (fun i => ys.getD i [])))) := by
      simp [pats, tupleWords, List.map_map]
    have hlu : excl idx = gOut (encodeWordList (idx.map (fun i => ys.getD i []))) := by
      dsimp only [excl]; rw [hpats_eq]
      exact lookupExclTable_map_eq (increasingTuples_nodup M k) _ hidx
    rw [hlu]; obtain ⟨r, hr, _, hrne⟩ := hGmc_each idx hidx
    dsimp only [gOut]; rw [hr]; exact hrne.symm
  -- Assemble `RunsTo` for `getCandsM` body and bound fuel cleanly by `C2 * N ^ K2`.
  have h1K2 : 1 ≤ N ^ K2 := Nat.pow_pos hN1
  have hpow : ∀ e ≤ K2, N ^ e ≤ N ^ K2 := fun e he => Nat.pow_le_pow_right hN1 he
  have hpatsW_le : patsW.length ≤ C_U * (2 * k + 2) * N ^ K_U + 2 := by
    have hu := encodeWordList_length_le_of_uniform pats k (fun p hp => le_of_eq (hpats_len p hp))
    change patsW.length ≤ _ at hu
    have hl : pats.length ≤ C_U * N ^ K_U := by simpa [pats] using htup_len
    have hm := Nat.mul_le_mul_right (2 * k + 2) hl
    rw [show C_U * N ^ K_U * (2 * k + 2) = C_U * (2 * k + 2) * N ^ K_U by ring] at hm
    omega
  have hcandsW_le : candsM_W.length ≤ 4 * C_U * B1 * N ^ (K_U + K1) + 2 := by
    have hu := encodeWordList_length_le_of_uniform candsM M
      (fun v hv => le_of_eq (mem_sauerEnum_length M k excl hv))
    change candsM_W.length ≤ _ at hu
    have h1 : 2 * M + 2 ≤ 4 * B1 * N ^ K1 := by
      have : 1 ≤ N ^ K1 := Nat.pow_pos hN1; dsimp only [B1]; nlinarith
    have hm := Nat.mul_le_mul hcandsM_len h1
    rw [show C_U * N ^ K_U * (4 * B1 * N ^ K1) = 4 * C_U * B1 * N ^ (K_U + K1) by rw [pow_add]; ring] at hm
    omega
  have htup_mc : tupleWords.length * (mcBound + 1) ≤ C_U * (B_mc + 1) * N ^ (K_U + eMc) := by
    have h1 : mcBound + 1 ≤ (B_mc + 1) * N ^ eMc := by
      have : 1 ≤ N ^ eMc := Nat.pow_pos hN1; dsimp only [mcBound]; nlinarith
    calc tupleWords.length * (mcBound + 1)
        ≤ (C_U * N ^ K_U) * ((B_mc + 1) * N ^ eMc) := Nat.mul_le_mul htup_len h1
      _ = C_U * (B_mc + 1) * N ^ (K_U + eMc) := by rw [pow_add]; ring
  have hrLen : RunsTo (.prim .listLenOp) A ysW (M + ysW.length + 1) (encodeNat M) :=
    RunsTo.prim_eq .listLenOp A ysW (encodeNat M) (by simp [evalPrim, ysW, M]) (by simp)
  have hrGen : RunsTo (.prim (.genKTuplesOp k)) A ysW (tuplesW.length + ysW.length + 1) tuplesW :=
    RunsTo.prim_eq (.genKTuplesOp k) A ysW tuplesW
      (by simp [evalPrim, ysW, tuplesW, tupleWords, tuples, M]) le_rfl
  have hrMap : RunsTo (.mapList G_mc) A tuplesW
      (tuplesW.length + 1 + tupleWords.length * (mcBound + 1) + patsW.length + 1) patsW :=
    RunsTo.mapList hGmc_step le_rfl
  have hrGmc := hrGen.seq hrMap le_rfl
  let mPats := pairWord (encodeNat M) patsW
  have hrPair := hrLen.pair hrGmc le_rfl
  have hrSauer : RunsTo (.prim (.sauerEnumOp k)) A mPats (candsM_W.length + mPats.length + 1) candsM_W :=
    RunsTo.prim_eq (.sauerEnumOp k) A mPats candsM_W
      (by simp [evalPrim, mPats, candsM_W, candsM, excl, tuples, patsW]) le_rfl
  have hStep : RunsTo (.seq (.pair (.prim .listLenOp) (.seq (.prim (.genKTuplesOp k)) (.mapList G_mc)))
      (.prim (.sauerEnumOp k))) A ysW (C2 * N ^ K2) candsM_W := by
    apply hrPair.seq hrSauer
    have hys_K2 : ysW.length ≤ B1 * N ^ K2 :=
      le_trans hysW (Nat.mul_le_mul (by dsimp only [B1]; omega) (hpow K1 (by dsimp only [K2]; omega)))
    have hM_K2 : M ≤ B1 * N ^ K2 := le_trans (le_of_lt (length_lt_encodeWordList ys)) hys_K2
    have htup_K2 : tuplesW.length ≤ B_tup * N ^ K2 :=
      le_trans htuplesW_le (Nat.mul_le_mul_left _ (hpow eTup (by dsimp only [K2]; omega)))
    have hpats_K2 : patsW.length ≤ C_U * (2 * k + 2) * N ^ K2 + 2 * N ^ K2 := by
      have hm := Nat.mul_le_mul_left (C_U * (2 * k + 2)) (hpow K_U (by dsimp only [K2]; omega))
      linarith only [hpatsW_le, hm, h1K2]
    have hcands_K2 : candsM_W.length ≤ 4 * C_U * B1 * N ^ K2 + 2 * N ^ K2 := by
      have hm := Nat.mul_le_mul_left (4 * C_U * B1) (hpow (K_U + K1) (by dsimp only [K2]; omega))
      linarith only [hcandsW_le, hm, h1K2]
    have hmc_K2 : tupleWords.length * (mcBound + 1) ≤ C_U * (B_mc + 1) * N ^ K2 :=
      le_trans htup_mc (Nat.mul_le_mul_left _ (hpow (K_U + eMc) (by dsimp only [K2]; omega)))
    have hmPats_le : mPats.length ≤ 2 * M + 2 + patsW.length := by
      simp only [mPats, pairWord_length, encodeNat_length]; omega
    have hC2_big : 10 * (B1 + B_tup + C_U * (2 * k + 2) + 4 * C_U * B1 + C_U * (B_mc + 1) + 6) ≤ C2 := by
      dsimp only [C2]; nlinarith
    have hsum : M + ysW.length + 1 + (tuplesW.length + ysW.length + 1 +
        (tuplesW.length + 1 + tupleWords.length * (mcBound + 1) + patsW.length + 1)) +
        mPats.length + 1 + (candsM_W.length + mPats.length + 1) ≤
        10 * (B1 + B_tup + C_U * (2 * k + 2) + 4 * C_U * B1 + C_U * (B_mc + 1) + 6) * N ^ K2 := by
      set Z := N ^ K2
      have hZ : 10 * (B1 + B_tup + C_U * (2 * k + 2) + 4 * C_U * B1 + C_U * (B_mc + 1) + 6) * Z =
          10 * (B1 * Z) + 10 * (B_tup * Z) + 10 * (C_U * (2 * k + 2) * Z) +
          10 * (4 * C_U * B1 * Z) + 10 * (C_U * (B_mc + 1) * Z) + 60 * Z := by
        simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
        omega
      rw [hZ]; omega
    exact le_trans hsum (Nat.mul_le_mul_right _ hC2_big)
  exact ⟨candsM, hStep, hcandsM_len, fun v hv => mem_sauerEnum_length M k excl hv, hvS_mem⟩

/-- Modular Stage 3 of `h3CandGenProg`: pushes every candidate vector `v ∈ candsM` through
`sliceEvalInputsOp`, `mapList Eval_tt`, and `listHeadBitsOp` in uniform polynomial time. -/
theorem h3_stage3_push_spec (A : Oracle) (S : Word → Bool)
    (QGen_tt Eval_tt : OracleProg) (c_tt d_tt C1 K1 C_U K_U : Nat)
    (hTT : ∀ φ : Word,
      ∃ r₁ : RunOut, QGen_tt.run A φ (c_tt * (φ.length + 1) ^ d_tt) = some r₁ ∧
        let qs := decodeWordList r₁.output
        (∀ v : Word, v.length = qs.length →
          ∃ r₂ : RunOut, Eval_tt.run A (pairWord φ v)
            (c_tt * ((pairWord φ v).length + 1) ^ d_tt) = some r₂) ∧
        ∃ r₂ : RunOut, Eval_tt.run A (pairWord φ (qs.map S))
          (c_tt * ((pairWord φ (qs.map S)).length + 1) ^ d_tt) = some r₂ ∧
          r₂.output = [SAT_Oracle A φ]) :
    ∃ (C3 K3 : Nat),
      ∀ (φsW : Word) (qsList candsM : List Word) (N : Nat),
        1 ≤ N →
        let φs := decodeWordList φsW
        let hdr := pairWord φsW (encodeWordList qsList)
        let qss := qsList.map decodeWordList
        let ys := qss.flatten
        qsList.length = φs.length →
        (∀ (i : Nat) (hi : i < φs.length) (r1 : RunOut),
          QGen_tt.run A (φs[i]'hi) (c_tt * ((φs[i]'hi).length + 1) ^ d_tt) = some r1 →
          qsList.getD i [] = r1.output) →
        hdr.length ≤ C1 * N ^ K1 →
        (encodeWordList ys).length ≤ C1 * N ^ K1 →
        candsM.length ≤ C_U * N ^ K_U →
        (∀ v ∈ candsM, v.length = ys.length) →
        ys.map S ∈ candsM →
        ∃ U : List Word,
          let evalOneVec : OracleProg :=
            .seq (.prim .sliceEvalInputsOp) (.seq (.mapList Eval_tt) (.prim .listHeadBitsOp))
          RunsTo (.seq (.prim .pairWithEachOp) (.mapList evalOneVec)) A
            (pairWord hdr (encodeWordList candsM)) (C3 * N ^ K3) (encodeWordList U) ∧
          U.length = candsM.length ∧
          (∀ u ∈ U, u.length = φs.length) ∧
          φs.map (SAT_Oracle A) ∈ U := by
  let B1 := C1 + 1
  let B_ev := (c_tt + 1) * (4 * B1 + 3) ^ d_tt
  let eEv := K1 * d_tt
  let B_vec := 24 * B1 * (B_ev + B1 + 6)
  let eVec := K1 + eEv + K1
  let K3 := K_U + eVec + K1 + 1
  let C3 := 80 * (C_U + 1) * (B_vec + B1 + 6)
  refine ⟨C3, K3, fun φsW qsList candsM N hN1 hqLen hqEq hhdr hysW hcLen hcEl hvS => ?_⟩
  dsimp only
  set φs := decodeWordList φsW
  set qsListW := encodeWordList qsList
  set hdr := pairWord φsW qsListW
  set qss := qsList.map decodeWordList
  set ys := qss.flatten
  set M := ys.length
  have hφsW_le : φsW.length ≤ C1 * N ^ K1 := by simp only [hdr, pairWord_length] at hhdr; omega
  obtain ⟨hφs_len, hφs_mem, _⟩ := decodeWordList_bounds φsW
  have hM_le : M ≤ C1 * N ^ K1 := le_trans (le_of_lt (length_lt_encodeWordList ys)) hysW
  have hqss_len : qss.length = φs.length := by simp [qss, hqLen]
  let evBound := B_ev * N ^ eEv
  have hev_each : ∀ v ∈ candsM,
      let slices := sliceByLens (qss.map List.length) v
      let evInputs := (φs.zip slices).map (fun p => pairWord p.1 p.2)
      (∀ w ∈ evInputs, ∃ r : RunOut, Eval_tt.run A w evBound = some r) ∧
      (∀ w ∈ evInputs, w.length ≤ 3 * B1 * N ^ K1 + 1) ∧
      evInputs.length = φs.length := by
    intro v hv
    have hvlen : v.length = (qss.map List.length).sum := by
      have h1 := hcEl v hv; rw [show M = (qss.map List.length).sum by simp [M, ys, List.length_flatten]] at h1
      exact h1
    have hsl_len : (sliceByLens (qss.map List.length) v).length = φs.length := by simp [hqss_len]
    have hpw_le : ∀ w ∈ (φs.zip (sliceByLens (qss.map List.length) v)).map (fun p => pairWord p.1 p.2),
        w.length ≤ 3 * B1 * N ^ K1 + 1 := by
      intro w hw; simp only [List.mem_map] at hw
      rcases hw with ⟨⟨φ, sl⟩, hzip, rfl⟩
      obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hzip
      simp only [List.length_zip, hsl_len, min_self] at hi
      simp only [List.getElem_zip, Prod.mk.injEq] at hget; rcases hget with ⟨rfl, rfl⟩
      have hφl : (φs[i]'hi).length ≤ C1 * N ^ K1 := le_trans (hφs_mem _ (List.getElem_mem hi)) hφsW_le
      have hsll : ((sliceByLens (qss.map List.length) v)[i]'(by simp [hqss_len, hi])).length ≤ M := by
        have hl := sliceByLens_getElem_length (qss.map List.length) v hvlen i (by simp [hqss_len, hi])
        have hle := List.le_sum_of_mem (x := (qss[i]'(by omega)).length)
          (List.mem_map.mpr ⟨qss[i]'(by omega), List.getElem_mem _, rfl⟩)
        have hflat : (qss.map List.length).sum = M := by simp [M, ys, List.length_flatten]
        simp only [List.getElem_map] at hl
        omega
      have hp := pairWord_length (φs[i]'hi) ((sliceByLens (qss.map List.length) v)[i]'(by simp [hqss_len, hi]))
      have hC1B : C1 * N ^ K1 ≤ B1 * N ^ K1 := Nat.mul_le_mul_right _ (by dsimp only [B1]; omega)
      linarith only [hp, hφl, hsll, hM_le, hC1B]
    refine ⟨fun w hw => ?_, hpw_le, by simp [hsl_len]⟩
    have hw_le := hpw_le w hw
    simp only [List.mem_map] at hw
    rcases hw with ⟨⟨φ, sl⟩, hzip, rfl⟩
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hzip
    simp only [List.length_zip, hsl_len, min_self] at hi
    simp only [List.getElem_zip, Prod.mk.injEq] at hget; rcases hget with ⟨rfl, rfl⟩
    obtain ⟨r1, hr1, hEvAll, _⟩ := hTT (φs[i]'hi)
    have hqss_i : qss[i]'(by omega) = decodeWordList r1.output := by
      have hge := hqEq i hi r1 hr1
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at hge
      simp [qss, hge]
    have hsl_i : ((sliceByLens (qss.map List.length) v)[i]'(by simp [hqss_len, hi])).length =
        (decodeWordList r1.output).length := by
      have := sliceByLens_getElem_length (qss.map List.length) v hvlen i (by simp [hqss_len, hi])
      simpa [hqss_i] using this
    obtain ⟨r2, hr2⟩ := hEvAll _ hsl_i
    set sli := (sliceByLens (qss.map List.length) v)[i]'(by simp [hqss_len, hi])
    have hle : c_tt * ((pairWord (φs[i]'hi) sli).length + 1) ^ d_tt ≤ evBound := by
      have h1 : (pairWord (φs[i]'hi) sli).length + 1 ≤ 4 * B1 * N ^ K1 + 3 := by
        linarith only [hw_le]
      calc c_tt * ((pairWord (φs[i]'hi) sli).length + 1) ^ d_tt
          ≤ (c_tt + 1) * (4 * B1 * N ^ K1 + 3) ^ d_tt :=
            Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left h1 d_tt)
        _ ≤ (c_tt + 1) * ((4 * B1 + 3) ^ d_tt * N ^ (K1 * d_tt)) :=
            Nat.mul_le_mul_left _ (poly_pow_le hN1)
        _ = evBound := by dsimp only [evBound, B_ev, eEv]; ring
    obtain ⟨r2', hr2', _⟩ := OracleProg.run_fuel_mono hle hr2
    exact ⟨r2', hr2'⟩
  let evalOut : Word → Word := fun w =>
    match Eval_tt.run A w evBound with | some r => r.output | none => []
  let pushVec : Word → Word := fun v =>
    (((φs.zip (sliceByLens (qss.map List.length) v)).map (fun p => pairWord p.1 p.2)).map
      evalOut).map (fun w => w.headD false)
  set U := candsM.map pushVec
  have hU_el : ∀ u ∈ U, u.length = φs.length := by
    intro u hu; simp only [U, List.mem_map] at hu; rcases hu with ⟨v, _, rfl⟩
    simp [pushVec, hqss_len]
  have hU_mem : φs.map (SAT_Oracle A) ∈ U := by
    refine List.mem_map.mpr ⟨ys.map S, hvS, ?_⟩
    apply List.ext_getElem
    · simp [pushVec, hqss_len]
    · intro i hi₁ hi₂
      simp only [List.length_map] at hi₂
      have hsl := sliceByLens_map_flatten S qss
      have hget : (pushVec (ys.map S))[i]'hi₁ =
          (evalOut (pairWord (φs[i]'hi₂) ((qss[i]'(by omega)).map S))).headD false := by
        simp only [pushVec, ys, hsl, List.getElem_map, List.getElem_zip]
      rw [hget]
      obtain ⟨r1, hr1, _, r2, hr2, ho2⟩ := hTT (φs[i]'hi₂)
      have hqss_i : qss[i]'(by omega) = decodeWordList r1.output := by
        have hge := hqEq i hi₂ r1 hr1
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at hge
        simp [qss, hge]
      have hmem_in : pairWord (φs[i]'hi₂) ((qss[i]'(by omega)).map S) ∈
          (φs.zip (sliceByLens (qss.map List.length) (ys.map S))).map (fun p => pairWord p.1 p.2) := by
        rw [show ys = qss.flatten from rfl, hsl, List.mem_map]
        exact ⟨(φs[i]'hi₂, (qss[i]'(by omega)).map S), by
          rw [List.mem_iff_getElem]; exact ⟨i, by simp [hqss_len, hi₂], by simp⟩, rfl⟩
      obtain ⟨r2', hr2'⟩ := (hev_each (ys.map S) hvS).1 _ hmem_in
      have hdet := (OracleProg.run_det (by simpa [hqss_i] using hr2) hr2').1
      have hout : evalOut (pairWord (φs[i]'hi₂) ((qss[i]'(by omega)).map S)) = [SAT_Oracle A (φs[i]'hi₂)] := by
        dsimp only [evalOut]; rw [hr2']; dsimp only; rw [← hdet, ho2]
      rw [hout]; simp
  -- Prove `evalOneVec` succeeds on every `pairWord hdr v` (`v ∈ candsM`) in `B_vec * N ^ eVec`.
  let evalOneVec : OracleProg :=
    .seq (.prim .sliceEvalInputsOp) (.seq (.mapList Eval_tt) (.prim .listHeadBitsOp))
  have hevVec : ∀ v ∈ candsM, RunsTo evalOneVec A (pairWord hdr v) (B_vec * N ^ eVec) (pushVec v) := by
    intro v hv
    set slices := sliceByLens (qss.map List.length) v
    set evInputs := (φs.zip slices).map (fun p => pairWord p.1 p.2)
    obtain ⟨hev1, hev2, hev3⟩ := hev_each v hv
    have hvlen : v.length = M := hcEl v hv
    have hC1B : C1 * N ^ K1 ≤ B1 * N ^ K1 := Nat.mul_le_mul_right _ (by dsimp only [B1]; omega)
    have hphv : (pairWord hdr v).length ≤ 3 * B1 * N ^ K1 + 1 := by
      have hp := pairWord_length hdr v; linarith only [hp, hvlen, hhdr, hM_le, hC1B]
    have hevIn_W : (encodeWordList evInputs).length ≤ φs.length * (6 * B1 * N ^ K1 + 4) + 1 := by
      have hu := encodeWordList_length_le_of_uniform evInputs (3 * B1 * N ^ K1 + 1) hev2
      rw [hev3] at hu
      have hmul : 2 * (3 * B1 * N ^ K1 + 1) + 2 = 6 * B1 * N ^ K1 + 4 := by ring
      rw [hmul] at hu; exact hu
    have hevOut_W : (encodeWordList (evInputs.map evalOut)).length ≤ φs.length * (2 * evBound + 2) + 1 := by
      have hm : ∀ o ∈ evInputs.map evalOut, o.length ≤ evBound := by
        intro o ho; simp only [List.mem_map] at ho; rcases ho with ⟨w, hw, rfl⟩
        obtain ⟨r, hr⟩ := hev1 w hw
        dsimp only [evalOut]; rw [hr]; exact OracleProg.run_output_length_le _ _ _ _ r hr
      have hu := encodeWordList_length_le_of_uniform (evInputs.map evalOut) evBound hm
      rw [List.length_map, hev3] at hu; exact hu
    have hslice_eq : evalPrim .sliceEvalInputsOp (pairWord hdr v) = encodeWordList evInputs := by
      simp [evalPrim, hdr, φs, qsListW, qss, slices, evInputs, List.map_map, Function.comp_def]
    have hr1 : RunsTo (.prim .sliceEvalInputsOp) A (pairWord hdr v)
        ((encodeWordList evInputs).length + (pairWord hdr v).length + 1) (encodeWordList evInputs) :=
      RunsTo.prim_eq .sliceEvalInputsOp A (pairWord hdr v) (encodeWordList evInputs) hslice_eq le_rfl
    have hr2 : RunsTo (.mapList Eval_tt) A (encodeWordList evInputs)
        ((encodeWordList evInputs).length + 1 + evInputs.length * (evBound + 1) +
          (encodeWordList (evInputs.map evalOut)).length + 1) (encodeWordList (evInputs.map evalOut)) :=
      RunsTo.mapList (fun w hw => let ⟨r, hr⟩ := hev1 w hw; ⟨r, hr, by dsimp only [evalOut]; rw [hr]⟩) le_rfl
    have hr3 : RunsTo (.prim .listHeadBitsOp) A (encodeWordList (evInputs.map evalOut))
        ((pushVec v).length + (encodeWordList (evInputs.map evalOut)).length + 1) (pushVec v) :=
      RunsTo.prim_eq .listHeadBitsOp A (encodeWordList (evInputs.map evalOut)) (pushVec v)
        (by simp [evalPrim, pushVec, evInputs, slices]) le_rfl
    apply hr1.seq (hr2.seq hr3 le_rfl)
    have hφs_B : φs.length ≤ B1 * N ^ K1 := le_trans (le_trans hφs_len hφsW_le) hC1B
    have h1e : 1 ≤ N ^ eVec := Nat.pow_pos hN1
    have hpow1 : N ^ K1 * N ^ K1 ≤ N ^ eVec := by
      rw [← pow_add]; exact Nat.pow_le_pow_right hN1 (by dsimp only [eVec]; omega)
    have hpow2 : N ^ K1 * N ^ eEv ≤ N ^ eVec := by
      rw [← pow_add]; exact Nat.pow_le_pow_right hN1 (by dsimp only [eVec]; omega)
    have hpow3 : N ^ K1 ≤ N ^ eVec := Nat.pow_le_pow_right hN1 (by dsimp only [eVec]; omega)
    have hpA : φs.length * (6 * B1 * N ^ K1 + 4) ≤ B1 * (6 * B1 + 4) * N ^ eVec := by
      have h1 : 6 * B1 * N ^ K1 + 4 ≤ (6 * B1 + 4) * N ^ K1 := by
        have := Nat.pow_pos (n := K1) hN1; rw [Nat.add_mul]; linarith only [this]
      calc φs.length * (6 * B1 * N ^ K1 + 4)
          ≤ (B1 * N ^ K1) * ((6 * B1 + 4) * N ^ K1) := Nat.mul_le_mul hφs_B h1
        _ = B1 * (6 * B1 + 4) * (N ^ K1 * N ^ K1) := by ring
        _ ≤ B1 * (6 * B1 + 4) * N ^ eVec := Nat.mul_le_mul_left _ hpow1
    have hpB : φs.length * (2 * evBound + 2) ≤ B1 * (2 * B_ev + 2) * N ^ eVec := by
      have h1 : 2 * evBound + 2 ≤ (2 * B_ev + 2) * N ^ eEv := by
        have := Nat.pow_pos (n := eEv) hN1; dsimp only [evBound]; rw [Nat.add_mul]; linarith only [this]
      calc φs.length * (2 * evBound + 2)
          ≤ (B1 * N ^ K1) * ((2 * B_ev + 2) * N ^ eEv) := Nat.mul_le_mul hφs_B h1
        _ = B1 * (2 * B_ev + 2) * (N ^ K1 * N ^ eEv) := by ring
        _ ≤ B1 * (2 * B_ev + 2) * N ^ eVec := Nat.mul_le_mul_left _ hpow2
    have hpB1 : φs.length * (evBound + 1) ≤ B1 * (2 * B_ev + 2) * N ^ eVec :=
      le_trans (Nat.mul_le_mul_left _ (by omega)) hpB
    have hpush_len : (pushVec v).length = φs.length := by simp [pushVec, hqss_len]
    have hB1e : B1 * N ^ K1 ≤ B1 * N ^ eVec := Nat.mul_le_mul_left _ hpow3
    have hB1ge : 1 ≤ B1 := by dsimp only [B1]; omega
    have hBvec_ge : 2 * (B1 * (6 * B1 + 4)) + 3 * (B1 * (2 * B_ev + 2)) + 4 * B1 + 14 ≤ B_vec := by
      dsimp only [B_vec]; nlinarith only [hB1ge]
    have hexp : (2 * (B1 * (6 * B1 + 4)) + 3 * (B1 * (2 * B_ev + 2)) + 4 * B1 + 14) * N ^ eVec =
        2 * (B1 * (6 * B1 + 4) * N ^ eVec) + 3 * (B1 * (2 * B_ev + 2) * N ^ eVec) +
        4 * (B1 * N ^ eVec) + 14 * N ^ eVec := by ring
    rw [hev3, hpush_len]
    have hsum : (encodeWordList evInputs).length + (pairWord hdr v).length + 1 +
        ((encodeWordList evInputs).length + 1 + φs.length * (evBound + 1) +
          (encodeWordList (evInputs.map evalOut)).length + 1 +
          (φs.length + (encodeWordList (evInputs.map evalOut)).length + 1)) ≤
        (2 * (B1 * (6 * B1 + 4)) + 3 * (B1 * (2 * B_ev + 2)) + 4 * B1 + 14) * N ^ eVec := by
      rw [hexp]; linarith only [hevIn_W, hphv, hpA, hpB, hpB1, hevOut_W, hφs_B, hB1e, h1e]
    exact le_trans hsum (Nat.mul_le_mul_right _ hBvec_ge)
  -- Run `pairWithEachOp` followed by `mapList evalOneVec`.
  set paired := candsM.map (fun v => pairWord hdr v)
  let getPush : Word → Word := fun w => match unpairWord w with | some (_, v) => pushVec v | none => []
  have hpaired_map : paired.map getPush = U := by simp [paired, getPush, U, List.map_map]
  have hstep_p : ∀ w ∈ paired, RunsTo evalOneVec A w (B_vec * N ^ eVec) (getPush w) := by
    intro w hw; simp only [paired, List.mem_map] at hw; rcases hw with ⟨v, hv, rfl⟩
    simpa [getPush] using hevVec v hv
  let inp := pairWord hdr (encodeWordList candsM)
  have hrPWE : RunsTo (.prim .pairWithEachOp) A inp
      ((encodeWordList paired).length + inp.length + 1) (encodeWordList paired) :=
    RunsTo.prim_eq .pairWithEachOp A inp (encodeWordList paired) (by simp [evalPrim, inp, paired]) le_rfl
  have hrMap : RunsTo (.mapList evalOneVec) A (encodeWordList paired)
      ((encodeWordList paired).length + 1 + paired.length * (B_vec * N ^ eVec + 1) +
        (encodeWordList U).length + 1) (encodeWordList U) := by
    have h := RunsTo.mapList hstep_p le_rfl
    simpa [hpaired_map] using h
  refine ⟨U, hrPWE.seq hrMap ?_, by simp [U], hU_el, hU_mem⟩
  have h1K3 : 1 ≤ N ^ K3 := Nat.pow_pos hN1
  have hpow : ∀ e ≤ K3, N ^ e ≤ N ^ K3 := fun e he => Nat.pow_le_pow_right hN1 he
  have hC1B : C1 * N ^ K1 ≤ B1 * N ^ K1 := Nat.mul_le_mul_right _ (by dsimp only [B1]; omega)
  have hcW : (encodeWordList candsM).length ≤ 4 * C_U * B1 * N ^ (K_U + K1) + 1 := by
    have hu := encodeWordList_length_le_of_uniform candsM M (fun v hv => le_of_eq (hcEl v hv))
    have h1 : 2 * M + 2 ≤ 4 * B1 * N ^ K1 := by
      have := Nat.pow_pos (n := K1) hN1; dsimp only [B1]; nlinarith only [hM_le, this]
    have hm := Nat.mul_le_mul hcLen h1
    rw [show C_U * N ^ K_U * (4 * B1 * N ^ K1) = 4 * C_U * B1 * N ^ (K_U + K1) by rw [pow_add]; ring] at hm
    omega
  have hpW : (encodeWordList paired).length ≤ 10 * C_U * B1 * N ^ (K_U + K1) + 1 := by
    have hm : ∀ w ∈ paired, w.length ≤ 3 * B1 * N ^ K1 + 1 := by
      intro w hw; simp only [paired, List.mem_map] at hw; rcases hw with ⟨v, hv, rfl⟩
      have hv1 := hcEl v hv; have hp := pairWord_length hdr v; linarith only [hp, hv1, hhdr, hM_le, hC1B]
    have hu := encodeWordList_length_le_of_uniform paired (3 * B1 * N ^ K1 + 1) hm
    have h1 : 2 * (3 * B1 * N ^ K1 + 1) + 2 ≤ 10 * B1 * N ^ K1 := by
      have h1k := Nat.pow_pos (n := K1) hN1; have hB1 : 1 ≤ B1 := by dsimp only [B1]; omega
      nlinarith only [h1k, hB1]
    have hl : paired.length ≤ C_U * N ^ K_U := by simpa [paired] using hcLen
    have hm2 := Nat.mul_le_mul hl h1
    rw [show C_U * N ^ K_U * (10 * B1 * N ^ K1) = 10 * C_U * B1 * N ^ (K_U + K1) by rw [pow_add]; ring] at hm2
    omega
  have hUW : (encodeWordList U).length ≤ 4 * C_U * B1 * N ^ (K_U + K1) + 1 := by
    have hu := encodeWordList_length_le_of_uniform U (C1 * N ^ K1)
      (fun u hu => le_trans (le_of_eq (hU_el u hu)) (le_trans hφs_len hφsW_le))
    have h1 : 2 * (C1 * N ^ K1) + 2 ≤ 4 * B1 * N ^ K1 := by
      have := Nat.pow_pos (n := K1) hN1; dsimp only [B1]; nlinarith only [this]
    have hl : U.length ≤ C_U * N ^ K_U := by simpa [U] using hcLen
    have hm2 := Nat.mul_le_mul hl h1
    rw [show C_U * N ^ K_U * (4 * B1 * N ^ K1) = 4 * C_U * B1 * N ^ (K_U + K1) by rw [pow_add]; ring] at hm2
    omega
  have hprod : paired.length * (B_vec * N ^ eVec + 1) ≤ C_U * (B_vec + 1) * N ^ (K_U + eVec) := by
    have hl : paired.length ≤ C_U * N ^ K_U := by simpa [paired] using hcLen
    have h1 : B_vec * N ^ eVec + 1 ≤ (B_vec + 1) * N ^ eVec := by
      have := Nat.pow_pos (n := eVec) hN1; rw [Nat.add_mul]; linarith only [this]
    calc paired.length * (B_vec * N ^ eVec + 1)
        ≤ (C_U * N ^ K_U) * ((B_vec + 1) * N ^ eVec) := Nat.mul_le_mul hl h1
      _ = C_U * (B_vec + 1) * N ^ (K_U + eVec) := by rw [pow_add]; ring
  have hhdr_K3 : hdr.length ≤ B1 * N ^ K3 :=
    le_trans (le_trans hhdr hC1B) (Nat.mul_le_mul_left _ (hpow K1 (by dsimp only [K3]; omega)))
  have hcW_K3 : (encodeWordList candsM).length ≤ 4 * C_U * B1 * N ^ K3 + N ^ K3 := by
    have hm := Nat.mul_le_mul_left (4 * C_U * B1) (hpow (K_U + K1) (by dsimp only [K3]; omega))
    linarith only [hcW, hm, h1K3]
  have hpW_K3 : (encodeWordList paired).length ≤ 10 * C_U * B1 * N ^ K3 + N ^ K3 := by
    have hm := Nat.mul_le_mul_left (10 * C_U * B1) (hpow (K_U + K1) (by dsimp only [K3]; omega))
    linarith only [hpW, hm, h1K3]
  have hUW_K3 : (encodeWordList U).length ≤ 4 * C_U * B1 * N ^ K3 + N ^ K3 := by
    have hm := Nat.mul_le_mul_left (4 * C_U * B1) (hpow (K_U + K1) (by dsimp only [K3]; omega))
    linarith only [hUW, hm, h1K3]
  have hprod_K3 : paired.length * (B_vec * N ^ eVec + 1) ≤ C_U * (B_vec + 1) * N ^ K3 :=
    le_trans hprod (Nat.mul_le_mul_left _ (hpow (K_U + eVec) (by dsimp only [K3]; omega)))
  have hinp_le : inp.length ≤ 2 * (B1 * N ^ K3) + 4 * C_U * B1 * N ^ K3 + 2 * N ^ K3 := by
    have hp := pairWord_length hdr (encodeWordList candsM); change inp.length = _ at hp
    linarith only [hp, hhdr_K3, hcW_K3, h1K3]
  have hC3_big : 40 * (C_U * B1 + B1 + C_U * (B_vec + 1) + 4) ≤ C3 := by dsimp only [C3]; nlinarith
  have hsum : (encodeWordList paired).length + inp.length + 1 +
      ((encodeWordList paired).length + 1 + paired.length * (B_vec * N ^ eVec + 1) +
        (encodeWordList U).length + 1) ≤
      40 * (C_U * B1 + B1 + C_U * (B_vec + 1) + 4) * N ^ K3 := by
    set Z := N ^ K3
    have hZ : 40 * (C_U * B1 + B1 + C_U * (B_vec + 1) + 4) * Z =
        40 * (C_U * B1 * Z) + 40 * (B1 * Z) + 40 * (C_U * (B_vec + 1) * Z) + 160 * Z := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]; omega
    rw [hZ]; simp only [Nat.mul_assoc] at hpW_K3 hinp_le hprod_K3 hUW_K3 ⊢; omega
  exact le_trans hsum (Nat.mul_le_mul_right _ hC3_big)

/-- **Candidate-Generation Specification (`h3CandGenProg_spec`):**
Composes Stages 1, 2, and 3 into a uniform polynomial-time execution of `h3CandGenProg`. -/
theorem h3CandGenProg_spec (A : Oracle) (k : Nat) (hk : 2 ≤ k) (S : Word → Bool)
    (G_mc QGen_tt Eval_tt QGen_par : OracleProg)
    (c_mc d_mc c_tt d_tt c_p d_p : Nat)
    (hMc : ∀ xs : List Word, xs.length = k →
      let inp := encodeWordList xs
      ∃ r : RunOut, G_mc.run A inp (c_mc * (inp.length + 1) ^ d_mc) = some r ∧
        r.output.length = k ∧ r.output ≠ xs.map S)
    (hTT : ∀ φ : Word,
      ∃ r₁ : RunOut, QGen_tt.run A φ (c_tt * (φ.length + 1) ^ d_tt) = some r₁ ∧
        let qs := decodeWordList r₁.output
        (∀ v : Word, v.length = qs.length →
          ∃ r₂ : RunOut, Eval_tt.run A (pairWord φ v)
            (c_tt * ((pairWord φ v).length + 1) ^ d_tt) = some r₂) ∧
        ∃ r₂ : RunOut, Eval_tt.run A (pairWord φ (qs.map S))
          (c_tt * ((pairWord φ (qs.map S)).length + 1) ^ d_tt) = some r₂ ∧
          r₂.output = [SAT_Oracle A φ])
    (hPar : ∀ x : Word, ∃ r₁ : RunOut, QGen_par.run A x (c_p * (x.length + 1) ^ d_p) = some r₁) :
    ∃ (C_cg K_cg C_U K_U : Nat),
      ∀ x : Word,
        ∃ (φsW : Word) (U : List Word) (r_par : RunOut),
          QGen_par.run A x (c_p * (x.length + 1) ^ d_p) = some r_par ∧
          r_par.output = φsW ∧
          RunsTo (h3CandGenProg QGen_par QGen_tt Eval_tt G_mc k) A x
            (C_cg * (x.length + 1) ^ K_cg) (pairWord φsW (encodeWordList U)) ∧
          U.length ≤ C_U * (x.length + 1) ^ K_U ∧
          (∀ u ∈ U, u.length = (decodeWordList φsW).length) ∧
          (decodeWordList φsW).map (SAT_Oracle A) ∈ U := by
  obtain ⟨C1, K1, hS1⟩ := h3_stage1_flat_spec A QGen_par QGen_tt c_p d_p c_tt d_tt hPar
    (fun φ => let ⟨r1, hr1, _⟩ := hTT φ; ⟨r1, hr1⟩)
  obtain ⟨C2, K2, C_U, K_U, hS2⟩ := h3_stage2_sauer_spec A k hk S G_mc c_mc d_mc C1 K1 hMc
  obtain ⟨C3, K3, hS3⟩ := h3_stage3_push_spec A S QGen_tt Eval_tt c_tt d_tt C1 K1 C_U K_U hTT
  let K_cg := max (max K1 K2) K3
  let C_cg := 20 * (C1 + C2 + C3 + 2)
  refine ⟨C_cg, K_cg, C_U, K_U, fun x => ?_⟩
  set N := x.length + 1 with hNdef
  have hN1 : 1 ≤ N := Nat.succ_pos _
  obtain ⟨φsW, qsList, r_par, hr_par, hφsW_eq, hqLen, hqEq, hrStep1, hrGetFlat, hhdr_le, hysW_le⟩ :=
    hS1 x
  rw [← hNdef] at hrStep1 hrGetFlat hhdr_le hysW_le
  set hdr := pairWord φsW (encodeWordList qsList)
  set ys := (qsList.map decodeWordList).flatten
  obtain ⟨candsM, hrCandsM_body, hcLen, hcEl, hvS⟩ := hS2 ys N hN1 hysW_le
  obtain ⟨U, hrPush, hULen, hUEl, hUMem⟩ :=
    hS3 φsW qsList candsM N hN1 hqLen hqEq hhdr_le hysW_le hcLen hcEl hvS
  have hφsW_le : φsW.length ≤ C1 * N ^ K1 := by
    have hp := pairWord_length φsW (encodeWordList qsList)
    change (pairWord φsW (encodeWordList qsList)).length ≤ C1 * N ^ K1 at hhdr_le; omega
  have hcW_le : (encodeWordList candsM).length ≤ C2 * N ^ K2 := by
    rcases hrCandsM_body with ⟨r, hr, ho⟩
    rw [← ho]; exact OracleProg.run_output_length_le _ _ _ _ r hr
  have hUW_le : (encodeWordList U).length ≤ C3 * N ^ K3 := by
    rcases hrPush with ⟨r, hr, ho⟩
    rw [← ho]; exact OracleProg.run_output_length_le _ _ _ _ r hr
  have hrGetCandsM := hrGetFlat.seq hrCandsM_body le_rfl
  have hrId : RunsTo (.prim .idOp) A hdr (2 * hdr.length + 1) hdr :=
    RunsTo.prim_eq .idOp A hdr hdr rfl (by omega)
  have hrPairHC := hrId.pair hrGetCandsM le_rfl
  have hrGetU := hrPairHC.seq hrPush le_rfl
  have hrFst : RunsTo (.prim .fstOp) A hdr (φsW.length + hdr.length + 1) φsW :=
    RunsTo.prim_eq .fstOp A hdr φsW (by simp [evalPrim, hdr]) le_rfl
  have hrPairFinal := hrFst.pair hrGetU le_rfl
  have hrAll : RunsTo (h3CandGenProg QGen_par QGen_tt Eval_tt G_mc k) A x (C_cg * N ^ K_cg)
      (pairWord φsW (encodeWordList U)) := by
    apply hrStep1.seq hrPairFinal
    have hp1 : N ^ K1 ≤ N ^ K_cg := Nat.pow_le_pow_right hN1 (le_trans (le_max_left _ _) (le_max_left _ _))
    have hp2 : N ^ K2 ≤ N ^ K_cg := Nat.pow_le_pow_right hN1 (le_trans (le_max_right _ _) (le_max_left _ _))
    have hp3 : N ^ K3 ≤ N ^ K_cg := Nat.pow_le_pow_right hN1 (le_max_right _ _)
    have h1 : 1 ≤ N ^ K_cg := Nat.pow_pos hN1
    have h1l : (pairWord hdr (encodeWordList candsM)).length ≤ 2 * (C1 * N ^ K1) + 1 + C2 * N ^ K2 := by
      have hp := pairWord_length hdr (encodeWordList candsM); change hdr.length ≤ C1 * N ^ K1 at hhdr_le
      linarith only [hp, hhdr_le, hcW_le]
    have h2l : (pairWord φsW (encodeWordList U)).length ≤ 2 * (C1 * N ^ K1) + 1 + C3 * N ^ K3 := by
      have hp := pairWord_length φsW (encodeWordList U); linarith only [hp, hφsW_le, hUW_le]
    have hC1 : C1 * N ^ K1 ≤ C1 * N ^ K_cg := Nat.mul_le_mul_left _ hp1
    have hC2 : C2 * N ^ K2 ≤ C2 * N ^ K_cg := Nat.mul_le_mul_left _ hp2
    have hC3 : C3 * N ^ K3 ≤ C3 * N ^ K_cg := Nat.mul_le_mul_left _ hp3
    have hCcg : C_cg * N ^ K_cg = 20 * (C1 * N ^ K_cg) + 20 * (C2 * N ^ K_cg) +
        20 * (C3 * N ^ K_cg) + 40 * N ^ K_cg := by dsimp only [C_cg]; ring
    change hdr.length ≤ C1 * N ^ K1 at hhdr_le
    rw [hCcg]
    linarith only [h1l, h2l, hC1, hC2, hC3, h1, hhdr_le, hφsW_le, hcW_le, hUW_le]
  exact ⟨φsW, U, r_par, hr_par, hφsW_eq, hrAll, hULen ▸ hcLen, hUEl, hUMem⟩

/-! ## Section 2: Main Collapse Theorem `H3^A → H4^A` (`bft97_H3_implies_H4`) -/

/-- Bounds the endpoints of `replayRange m bs` by `m` for every history `bs`. -/
theorem replayRange_le (m : Nat) (bs : Word) :
    (replayRange m bs).1 ≤ m ∧ (replayRange m bs).2 ≤ m := by
  have haux : ∀ (l : Word) (lo hi : Nat), lo ≤ m → hi ≤ m →
      (l.foldl (fun (a, b) bit => let mid := (a + b + 1) / 2; if bit then (mid, b) else (a, mid - 1))
        (lo, hi)).1 ≤ m ∧
      (l.foldl (fun (a, b) bit => let mid := (a + b + 1) / 2; if bit then (mid, b) else (a, mid - 1))
        (lo, hi)).2 ≤ m := by
    intro l; induction l with
    | nil => intro lo hi h1 h2; exact ⟨h1, h2⟩
    | cons bit rest ih =>
        intro lo hi h1 h2; simp only [List.foldl_cons]
        cases bit <;> simp only [↓reduceIte, Bool.false_eq_true] <;> apply ih <;> omega
  exact haux bs 0 m (Nat.zero_le m) le_rfl

/-- Shared replay subrun helper for `h3NextQProg` (Phase 2) and `h3FinishProg`: given opaque
polynomial bounds for `candGen` and `U`, runs `getPhiU`, `getM`, and `getR` cleanly in a single
polynomial budget. -/
theorem h3_replay_subruns_spec (A : Oracle) (candGen : OracleProg)
    (c₁ d₁ C_cg K_cg C_U K_U : Nat) (x φsW : Word) (U : List Word)
    (hCG : RunsTo candGen A x (C_cg * (x.length + 1) ^ K_cg) (pairWord φsW (encodeWordList U)))
    (hU_len : U.length ≤ C_U * (x.length + 1) ^ K_U)
    (hU_el : ∀ u ∈ U, u.length = (decodeWordList φsW).length)
    (h : Word) (B_h : Nat) (hB : h.length ≤ B_h * (x.length + 1)) :
    let N := x.length + 1
    let B₁ := c₁ * Nat.log 2 (x.length + 2) + d₁
    let inp := pairWord x h
    let m := (decodeWordList φsW).length
    let wHat := (replayRange m (h.take B₁)).1
    let Uw := U.filter (fun u => decide (hammingWeight u = wHat))
    let R := replayCands Uw (h.drop B₁)
    let S0 := C_cg + C_U + B_h + 10
    let E0 := K_cg + K_U + 1
    let getPhiU : OracleProg := .seq (.prim .fstOp) candGen
    let getM : OracleProg := .seq getPhiU (.seq (.prim .fstOp) (.prim .listLenOp))
    let getH1 : OracleProg := .prim (.sliceHistOp c₁ d₁ false)
    let getH2 : OracleProg := .prim (.sliceHistOp c₁ d₁ true)
    let getWStar : OracleProg :=
      .seq (.pair getM getH1) (.seq (.prim .replayRangeOp) (.prim .extractRangeLoOp))
    let getUw : OracleProg := .seq (.pair (.seq getPhiU (.prim .sndOp)) getWStar) (.prim .filterWeightOp)
    let getR : OracleProg := .seq (.pair getUw getH2) (.prim .replayCandsOp)
    RunsTo getPhiU A inp (20 * S0 * N ^ E0) (pairWord φsW (encodeWordList U)) ∧
    RunsTo getM A inp (40 * S0 * N ^ E0) (encodeNat m) ∧
    RunsTo getR A inp (600 * S0 ^ 2 * N ^ E0) (encodeWordList R) ∧
    (encodeWordList R).length ≤ 6 * S0 ^ 2 * N ^ E0 := by
  dsimp only
  set N := x.length + 1 with hNdef
  set B₁ := c₁ * Nat.log 2 (x.length + 2) + d₁
  have hN1 : 1 ≤ N := Nat.succ_pos _
  set inp := pairWord x h
  set φs := decodeWordList φsW
  set m := φs.length
  set h₁ := h.take B₁; set h₂ := h.drop B₁
  set wHat := (replayRange m h₁).1
  set Uw := U.filter (fun u => decide (hammingWeight u = wHat))
  set R := replayCands Uw h₂
  set S0 := C_cg + C_U + B_h + 10
  set E0 := K_cg + K_U + 1
  have h1E : 1 ≤ N ^ E0 := Nat.pow_pos hN1
  have hpowN : N ≤ N ^ E0 := le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hN1 (by dsimp only [E0]; omega))
  have hpowC : N ^ K_cg ≤ N ^ E0 := Nat.pow_le_pow_right hN1 (by dsimp only [E0]; omega)
  have hpowCK : N ^ (K_U + K_cg) ≤ N ^ E0 := Nat.pow_le_pow_right hN1 (by dsimp only [E0]; omega)
  have hcg_len : (pairWord φsW (encodeWordList U)).length ≤ C_cg * N ^ K_cg := by
    rcases hCG with ⟨r, hr, ho⟩; rw [← ho]; exact OracleProg.run_output_length_le _ _ _ _ r hr
  have hφsW_le : φsW.length ≤ C_cg * N ^ K_cg := by simp only [pairWord_length] at hcg_len; omega
  have hUW_le : (encodeWordList U).length ≤ C_cg * N ^ K_cg := by simp only [pairWord_length] at hcg_len; omega
  have hm_le : m ≤ C_cg * N ^ K_cg := le_trans (decodeWordList_bounds φsW).1 hφsW_le
  have hCcg_E0 : C_cg * N ^ K_cg ≤ S0 * N ^ E0 :=
    Nat.mul_le_mul (by dsimp only [S0]; omega) hpowC
  have hBh_E0 : B_h * N ≤ S0 * N ^ E0 := Nat.mul_le_mul (by dsimp only [S0]; omega) hpowN
  have hN_E0 : N ≤ S0 * N ^ E0 := le_trans hpowN (Nat.le_mul_of_pos_left _ (by dsimp only [S0]; omega))
  have hS0_pos : 10 ≤ S0 := by dsimp only [S0]; omega
  have hS12 : S0 * N ^ E0 ≤ S0 ^ 2 * N ^ E0 := Nat.mul_le_mul_right _ (by nlinarith only [hS0_pos])
  have hinp_le : inp.length ≤ 3 * S0 * N ^ E0 := by
    have hp := pairWord_length x h; change inp.length = _ at hp
    linarith only [hp, hB, hBh_E0, hN_E0, h1E, hNdef]
  have hlo := replayRange_le m h₁
  have hR_sub := replayCands_subset_and_length Uw h₂
  have hUw_sub : ∀ u ∈ Uw, u ∈ U := fun u hu => (List.mem_filter.mp hu).1
  have hUw_len : Uw.length ≤ C_U * N ^ K_U := le_trans (List.length_filter_le _ _) hU_len
  have hEnc : ∀ ls : List Word, (∀ u ∈ ls, u ∈ U) → ls.length ≤ C_U * N ^ K_U →
      (encodeWordList ls).length ≤ 5 * S0 ^ 2 * N ^ E0 := by
    intro ls hsub hll
    have hu := encodeWordList_length_le_of_uniform ls m (fun u hu => le_of_eq (hU_el u (hsub u hu)))
    have h2 : 2 * m + 2 ≤ 4 * S0 * N ^ K_cg := by
      have h1c := Nat.pow_pos (n := K_cg) hN1
      have hCS : C_cg * N ^ K_cg ≤ S0 * N ^ K_cg := Nat.mul_le_mul_right _ (by dsimp only [S0]; omega)
      have h1S : 2 ≤ 2 * S0 * N ^ K_cg := by nlinarith only [h1c, hS0_pos]
      linarith only [hm_le, hCS, h1S]
    have hmul := Nat.mul_le_mul hll h2
    rw [show C_U * N ^ K_U * (4 * S0 * N ^ K_cg) = 4 * C_U * S0 * N ^ (K_U + K_cg) by
      rw [pow_add]; ring] at hmul
    have hCU : C_U ≤ S0 := by dsimp only [S0]; omega
    have h4 : 4 * C_U * S0 ≤ 4 * S0 ^ 2 := by nlinarith only [hCU]
    have h5 := Nat.mul_le_mul h4 hpowCK
    have h2le : 2 ≤ S0 ^ 2 * N ^ E0 := by nlinarith only [hS0_pos, h1E]
    linarith only [hu, hmul, h5, h2le]
  have hUwW_le := hEnc Uw hUw_sub hUw_len
  have hRW_le := hEnc R (fun u hu => hUw_sub u (hR_sub.1 u hu)) (le_trans hR_sub.2 hUw_len)
  have hh1_le : h₁.length ≤ S0 * N ^ E0 :=
    le_trans (by simp only [h₁, List.length_take]; exact Nat.min_le_right _ _) (le_trans hB hBh_E0)
  have hh2_le : h₂.length ≤ S0 * N ^ E0 :=
    le_trans (by simp only [h₂, List.length_drop]; exact Nat.sub_le _ _) (le_trans hB hBh_E0)
  have hx_le : x.length ≤ S0 * N ^ E0 := le_trans (by omega) hN_E0
  have h1SE : 10 ≤ S0 * N ^ E0 := by nlinarith only [hS0_pos, h1E]
  have h1S2E : 10 ≤ S0 ^ 2 * N ^ E0 := le_trans h1SE hS12
  -- Execute subprograms via `RunsTo`.
  have hrFx : RunsTo (.prim .fstOp) A inp (5 * S0 * N ^ E0) x :=
    RunsTo.prim_eq .fstOp A inp x (by simp [evalPrim, inp])
      (by simp only [Nat.mul_assoc] at hinp_le ⊢; omega)
  have hrPU : RunsTo (.seq (.prim .fstOp) candGen) A inp (20 * S0 * N ^ E0)
      (pairWord φsW (encodeWordList U)) :=
    hrFx.seq hCG (by simp only [Nat.mul_assoc]; omega)
  have hrF1 : RunsTo (.prim .fstOp) A (pairWord φsW (encodeWordList U)) (4 * S0 * N ^ E0) φsW :=
    RunsTo.prim_eq .fstOp A _ φsW (by simp [evalPrim]) (by simp only [Nat.mul_assoc]; omega)
  have hrL1 : RunsTo (.prim .listLenOp) A φsW (4 * S0 * N ^ E0) (encodeNat m) :=
    RunsTo.prim_eq .listLenOp A φsW (encodeNat m) (by simp [evalPrim, m, φs])
      (by rw [encodeNat_length]; simp only [Nat.mul_assoc]; omega)
  have hrM : RunsTo (.seq (.seq (.prim .fstOp) candGen) (.seq (.prim .fstOp) (.prim .listLenOp)))
      A inp (40 * S0 * N ^ E0) (encodeNat m) :=
    hrPU.seq (hrF1.seq hrL1 le_rfl) (by simp only [Nat.mul_assoc]; omega)
  have hrH1 : RunsTo (.prim (.sliceHistOp c₁ d₁ false)) A inp (6 * S0 * N ^ E0) h₁ :=
    RunsTo.prim_eq (.sliceHistOp c₁ d₁ false) A inp h₁ (by simp [evalPrim, inp, h₁, B₁])
      (by simp only [Nat.mul_assoc] at hinp_le ⊢; omega)
  have hrH2 : RunsTo (.prim (.sliceHistOp c₁ d₁ true)) A inp (6 * S0 * N ^ E0) h₂ :=
    RunsTo.prim_eq (.sliceHistOp c₁ d₁ true) A inp h₂ (by simp [evalPrim, inp, h₂, B₁])
      (by simp only [Nat.mul_assoc] at hinp_le ⊢; omega)
  have hrPMH : RunsTo (.pair _ (.prim (.sliceHistOp c₁ d₁ false))) A inp (60 * S0 * N ^ E0)
      (pairWord (encodeNat m) h₁) := hrM.pair hrH1 (by
    have hp := pairWord_length (encodeNat m) h₁; rw [encodeNat_length] at hp
    simp only [Nat.mul_assoc]; omega)
  let rngW := pairWord (encodeNat (replayRange m h₁).1) (encodeNat (replayRange m h₁).2)
  have hrng_le : rngW.length ≤ 4 * (S0 * N ^ E0) := by
    have hp := pairWord_length (encodeNat (replayRange m h₁).1) (encodeNat (replayRange m h₁).2)
    rw [encodeNat_length, encodeNat_length] at hp
    change (pairWord (encodeNat (replayRange m h₁).1) (encodeNat (replayRange m h₁).2)).length ≤ _
    linarith only [hp, hlo.1, hlo.2, hm_le, hCcg_E0, h1SE]
  have hrRR : RunsTo (.prim .replayRangeOp) A (pairWord (encodeNat m) h₁) (10 * S0 * N ^ E0) rngW :=
    RunsTo.prim_eq .replayRangeOp A _ rngW (by simp [evalPrim, rngW]) (by
      have hp := pairWord_length (encodeNat m) h₁; rw [encodeNat_length] at hp
      simp only [Nat.mul_assoc]; omega)
  have hrLo : RunsTo (.prim .extractRangeLoOp) A rngW (10 * S0 * N ^ E0) (encodeNat wHat) :=
    RunsTo.prim_eq .extractRangeLoOp A rngW (encodeNat wHat) (by simp [evalPrim, rngW, wHat]) (by
      rw [encodeNat_length]; simp only [Nat.mul_assoc]; omega)
  have hrW := hrPMH.seq (hrRR.seq hrLo le_rfl) (fuel := 100 * S0 * N ^ E0) (by
    simp only [Nat.mul_assoc]; omega)
  have hrSnd : RunsTo (.prim .sndOp) A (pairWord φsW (encodeWordList U)) (4 * S0 * N ^ E0)
      (encodeWordList U) :=
    RunsTo.prim_eq .sndOp A _ (encodeWordList U) (by simp [evalPrim])
      (by simp only [Nat.mul_assoc]; omega)
  have hrU := hrPU.seq hrSnd (fuel := 30 * S0 * N ^ E0) (by simp only [Nat.mul_assoc]; omega)
  have hrPUW := hrU.pair hrW (fuel := 150 * S0 * N ^ E0) (by
    have hp := pairWord_length (encodeWordList U) (encodeNat wHat); rw [encodeNat_length] at hp
    simp only [Nat.mul_assoc]; omega)
  have hrFilt : RunsTo (.prim .filterWeightOp) A (pairWord (encodeWordList U) (encodeNat wHat))
      (12 * S0 ^ 2 * N ^ E0) (encodeWordList Uw) :=
    RunsTo.prim_eq .filterWeightOp A _ (encodeWordList Uw) (by simp [evalPrim, Uw]) (by
      have hp := pairWord_length (encodeWordList U) (encodeNat wHat); rw [encodeNat_length] at hp
      simp only [Nat.mul_assoc] at hUwW_le ⊢; omega)
  have hrUw := hrPUW.seq hrFilt (fuel := 300 * S0 ^ 2 * N ^ E0) (by
    simp only [Nat.mul_assoc]; omega)
  have hrPR := hrUw.pair hrH2 (fuel := 400 * S0 ^ 2 * N ^ E0) (by
    have hp := pairWord_length (encodeWordList Uw) h₂
    simp only [Nat.mul_assoc] at hUwW_le ⊢; omega)
  have hrRep : RunsTo (.prim .replayCandsOp) A (pairWord (encodeWordList Uw) h₂)
      (30 * S0 ^ 2 * N ^ E0) (encodeWordList R) :=
    RunsTo.prim_eq .replayCandsOp A _ (encodeWordList R) (by simp [evalPrim, R]) (by
      have hp := pairWord_length (encodeWordList Uw) h₂
      simp only [Nat.mul_assoc] at hRW_le hUwW_le ⊢; omega)
  have hrR := hrPR.seq hrRep (fuel := 600 * S0 ^ 2 * N ^ E0) (by simp only [Nat.mul_assoc]; omega)
  exact ⟨hrPU, hrM, hrR, by simp only [Nat.mul_assoc] at hRW_le ⊢; omega⟩

/-- **Main Collapse Theorem `H3^A → H4^A` (`bft97_H3_implies_H4`):**
For every oracle `A`, if `SAT^A` is polynomial-time truth-table reducible to a `k`-approximable set
(`k ≥ 2`), then every parallel `NP^A` function is computable with `O(log n)` adaptive `NP^A`
queries (`FP_{||}^{NP^A} = FP^{NP^A[O(log n)]}`). -/
theorem bft97_H3_implies_H4 (A : Oracle) : H3Oracle A → H4Oracle A := by
  rintro ⟨k, hk, S, ⟨G_mc, c_mc, d_mc, hMc⟩, ⟨QGen_tt, Eval_tt, c_tt, d_tt, hTT⟩⟩
  intro f ⟨QGen_par, Post_par, c_p, d_p, hPar⟩
  obtain ⟨C_cg, K_cg, C_U, K_U, hCG⟩ := h3CandGenProg_spec A k hk S G_mc QGen_tt Eval_tt QGen_par
    c_mc d_mc c_tt d_tt c_p d_p hMc hTT (fun x => let ⟨r1, hr1, _⟩ := hPar x; ⟨r1, hr1⟩)
  let c₁ := d_p
  let d₁ := d_p + c_p + 1
  let c₂ := K_U
  let d₂ := K_U + C_U + 1
  let B_h := 2 * (c₁ + c₂) + d₁ + d₂ + 2
  let S0 := C_cg + C_U + B_h + c_p + 10
  let E0 := max d_p (K_cg + K_U + 1)
  let K_clk := 4 * E0 * (d_p + 1) + 4
  let C_clk := 2000000 * (4 * S0) ^ (d_p + 5)
  let NextQ := h3NextQProg QGen_par QGen_tt Eval_tt G_mc k c₁ d₁
  let Finish := h3FinishProg QGen_par Post_par QGen_tt Eval_tt G_mc k c₁ d₁
  refine ⟨NextQ, Finish, c₁ + c₂, d₁ + d₂, C_clk, K_clk, fun x => ?_⟩
  set N := x.length + 1 with hNdef
  have hN1 : 1 ≤ N := Nat.succ_pos _
  set B₁ := c₁ * Nat.log 2 (x.length + 2) + d₁
  set B₂ := c₂ * Nat.log 2 (x.length + 2) + d₂
  set qBound := (c₁ + c₂) * Nat.log 2 (x.length + 2) + (d₁ + d₂)
  have hqB : qBound = B₁ + B₂ := by dsimp only [qBound, B₁, B₂]; ring
  set clk := C_clk * N ^ K_clk
  obtain ⟨φsW, U, r_par, hrun_par, hφsW_eq, hrun_cg, hU_len, hU_el, hU_mem⟩ := hCG x
  obtain ⟨r_par', hrun_par', hPostAll, r_postTrue, hPostTrue, hPostOut⟩ := hPar x
  have hpar_eq : r_par'.output = φsW := (OracleProg.run_det hrun_par' hrun_par).1.trans hφsW_eq
  set φs := decodeWordList φsW
  set m := φs.length
  set vStar := φs.map (SAT_Oracle A)
  set wStar := hammingWeight vStar
  have hφsW_len : φsW.length ≤ c_p * N ^ d_p := by
    rw [← hφsW_eq]; exact OracleProg.run_output_length_le _ _ _ _ r_par hrun_par
  obtain ⟨hm_le_φ, _, hφ_enc_le⟩ := decodeWordList_bounds φsW
  have hm_lt_B1 : m < 2 ^ B₁ := by
    have h1 : m ≤ c_p * N ^ d_p := le_trans hm_le_φ hφsW_len
    have h2 := poly_lt_two_pow_log c_p d_p x.length
    rw [← hNdef] at h2
    have h3 : 2 ^ (d_p * Nat.log 2 (x.length + 2) + (d_p + c_p)) ≤ 2 ^ B₁ :=
      Nat.pow_le_pow_right (by omega) (by dsimp only [B₁, c₁, d₁]; omega)
    omega
  have hU_lt_B2 : U.length ≤ 2 ^ B₂ := by
    have hU' : U.length ≤ C_U * N ^ K_U := hU_len
    have h2 := poly_lt_two_pow_log C_U K_U x.length
    rw [← hNdef] at h2
    have h3 : 2 ^ (K_U * Nat.log 2 (x.length + 2) + (K_U + C_U)) ≤ 2 ^ B₂ :=
      Nat.pow_le_pow_right (by omega) (by dsimp only [B₂, c₂, d₂]; omega)
    omega
  have hwStar_le : wStar ≤ m := by simpa [vStar, m] using hammingWeight_le_length vStar
  have hqB_le : qBound ≤ B_h * N := by
    have hlog := Nat.log_le_self 2 (x.length + 2)
    have h1 : qBound ≤ (c₁ + c₂) * (x.length + 2) + (d₁ + d₂) := by
      dsimp only [qBound]; exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hlog) _
    have h2 : x.length + 2 ≤ 2 * N := by omega
    have h3 : (c₁ + c₂) * (x.length + 2) ≤ 2 * (c₁ + c₂) * N := by
      have := Nat.mul_le_mul_left (c₁ + c₂) h2; linarith only [this]
    have h4 : d₁ + d₂ ≤ (d₁ + d₂) * N := Nat.le_mul_of_pos_right _ hN1
    have h5 : 2 * (c₁ + c₂) + (d₁ + d₂) ≤ B_h := by dsimp only [B_h]; omega
    have h6 : 2 * (c₁ + c₂) * N + (d₁ + d₂) * N ≤ B_h * N := by
      rw [← Nat.add_mul]; exact Nat.mul_le_mul_right N h5
    linarith only [h1, h3, h4, h6]
  have hS0_ge : 10 ≤ S0 := by dsimp only [S0]; omega
  have hS0_sub : C_cg + C_U + B_h + 10 ≤ S0 := by dsimp only [S0]; omega
  have hE0_sub : K_cg + K_U + 1 ≤ E0 := le_max_right _ _
  have hE0_dp : d_p ≤ E0 := le_max_left _ _
  have hN_pow : ∀ e ≤ K_clk, N ^ e ≤ N ^ K_clk := fun e he => Nat.pow_le_pow_right hN1 he
  have hS_pow : ∀ j ≤ d_p + 5, (4 * S0) ^ j ≤ (4 * S0) ^ (d_p + 5) :=
    fun j hj => Nat.pow_le_pow_right (by omega) hj
  have h1_clk : 1 ≤ N ^ K_clk := Nat.pow_pos hN1
  have hN_E0 : N ≤ N ^ E0 := le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hN1 (by omega))
  have hφsW_E0 : φsW.length ≤ S0 * N ^ E0 :=
    le_trans hφsW_len (Nat.mul_le_mul (by dsimp only [S0]; omega) (Nat.pow_le_pow_right hN1 hE0_dp))
  have hm_E0 : m ≤ S0 * N ^ E0 := le_trans hm_le_φ hφsW_E0
  have hBh_E0 : B_h * N ≤ S0 * N ^ E0 := Nat.mul_le_mul (by dsimp only [S0]; omega) hN_E0
  have hN_SE0 : N ≤ S0 * N ^ E0 := le_trans hN_E0 (Nat.le_mul_of_pos_left _ (by omega))
  have hx_E0 : x.length ≤ S0 * N ^ E0 := le_trans (by omega) hN_SE0
  have h1E : 1 ≤ N ^ E0 := Nat.pow_pos hN1
  have h1SE : 10 ≤ S0 * N ^ E0 := by nlinarith only [hS0_ge, h1E]
  have hS12 : S0 * N ^ E0 ≤ S0 ^ 2 * N ^ E0 := Nat.mul_le_mul_right _ (by nlinarith only [hS0_ge])
  have h1S2E : 10 ≤ S0 ^ 2 * N ^ E0 := le_trans h1SE hS12
  have hKclk_E0 : E0 ≤ K_clk := by
    have h1 : E0 ≤ 4 * E0 * (d_p + 1) :=
      le_trans (by omega : E0 ≤ 4 * E0) (Nat.le_mul_of_pos_right _ (Nat.succ_pos d_p))
    dsimp only [K_clk]; omega
  have hKclk_3E0 : 3 * E0 ≤ K_clk := by
    have h1 : 3 * E0 ≤ 4 * E0 * (d_p + 1) :=
      le_trans (by omega : 3 * E0 ≤ 4 * E0) (Nat.le_mul_of_pos_right _ (Nat.succ_pos d_p))
    dsimp only [K_clk]; omega
  have hKclk_4E0 : 4 * E0 ≤ K_clk := by
    have h1 : 4 * E0 ≤ 4 * E0 * (d_p + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos d_p)
    dsimp only [K_clk]; omega
  have hKclk_Edp : E0 * d_p ≤ K_clk := by
    have h1 : E0 * d_p ≤ 4 * E0 * (d_p + 1) := Nat.mul_le_mul (by omega) (by omega)
    dsimp only [K_clk]; omega
  -- (A) `Finish` halts on every `h` of length `qBound` and outputs `Post_par(x, R.getD 0 [])` when `R ≠ []`.
  have hFinish_any : ∀ h : Word, h.length = qBound →
      let wHat := (replayRange m (h.take B₁)).1
      let Uw := U.filter (fun u => decide (hammingWeight u = wHat))
      let R := replayCands Uw (h.drop B₁)
      ∃ rFin : RunOut, Finish.run A (pairWord x h) clk = some rFin ∧
        (R.length > 0 →
          ∃ rP : RunOut, Post_par.run A (pairWord x (R.getD 0 []))
            (c_p * ((pairWord x (R.getD 0 [])).length + 1) ^ d_p) = some rP ∧
            rFin.output = rP.output) := by
    intro h hlen; dsimp only
    set inp := pairWord x h
    set wHat := (replayRange m (h.take B₁)).1
    set Uw := U.filter (fun u => decide (hammingWeight u = wHat))
    set R := replayCands Uw (h.drop B₁)
    set vHat := R.getD 0 []
    have hSub := h3_replay_subruns_spec A (h3CandGenProg QGen_par QGen_tt Eval_tt G_mc k)
      c₁ d₁ C_cg K_cg C_U K_U x φsW U hrun_cg hU_len hU_el h B_h (by rw [← hNdef]; omega)
    dsimp only at hSub
    obtain ⟨_, hrM, hrR, hRW_le⟩ := hSub
    have hrM' : RunsTo _ A inp (40 * S0 * N ^ E0) (encodeNat m) :=
      hrM.mono (Nat.mul_le_mul (Nat.mul_le_mul_left 40 hS0_sub) (Nat.pow_le_pow_right hN1 hE0_sub))
    have hrR' : RunsTo _ A inp (600 * S0 ^ 2 * N ^ E0) (encodeWordList R) :=
      hrR.mono (Nat.mul_le_mul (Nat.mul_le_mul_left 600 (Nat.pow_le_pow_left hS0_sub 2))
        (Nat.pow_le_pow_right hN1 hE0_sub))
    have hRW' : (encodeWordList R).length ≤ 6 * S0 ^ 2 * N ^ E0 :=
      le_trans hRW_le (Nat.mul_le_mul (Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left hS0_sub 2))
        (Nat.pow_le_pow_right hN1 hE0_sub))
    have hR_sub := replayCands_subset_and_length Uw (h.drop B₁)
    have hUw_sub : ∀ u ∈ Uw, u ∈ U := fun u hu => (List.mem_filter.mp hu).1
    have hvHat_le : vHat.length ≤ m := by
      cases hR : R with
      | nil => simp [vHat, hR]
      | cons u us =>
          have hmemR : u ∈ R := by rw [hR]; exact List.mem_cons_self ..
          have hu_len := hU_el u (hUw_sub u (hR_sub.1 u hmemR))
          simp only [vHat, hR, List.getD_cons_zero]; exact le_of_eq hu_len
    have hinp_le : inp.length ≤ 4 * (S0 * N ^ E0) := by
      have hp := pairWord_length x h; change inp.length = _ at hp
      linarith only [hp, hx_E0, hlen, hqB_le, hBh_E0, h1SE]
    have hrGetV : RunsTo _ A inp (620 * S0 ^ 2 * N ^ E0) vHat :=
      hrR'.seq (RunsTo.prim_eq (.listGetOp 0) A (encodeWordList R) vHat (by simp [evalPrim, vHat]) le_rfl)
        (by
          simp only [Nat.mul_assoc] at hRW' ⊢
          linarith only [hvHat_le, hm_E0, hRW', hS12, h1S2E])
    have hrLenV : RunsTo _ A inp (640 * S0 ^ 2 * N ^ E0) (encodeNat vHat.length) :=
      hrGetV.seq (RunsTo.prim_eq .lenUnaryOp A vHat (encodeNat vHat.length) (by simp [evalPrim]) le_rfl)
        (by
          rw [encodeNat_length]; simp only [Nat.mul_assoc]
          linarith only [hvHat_le, hm_E0, hS12, h1S2E])
    have hrPairMM := hrLenV.pair hrM' (fuel := 700 * S0 ^ 2 * N ^ E0) (by
      have hp := pairWord_length (encodeNat vHat.length) (encodeNat m)
      rw [encodeNat_length, encodeNat_length] at hp; simp only [Nat.mul_assoc]
      linarith only [hp, hvHat_le, hm_E0, hS12, h1S2E])
    have hrCond : RunsTo _ A inp (800 * S0 ^ 2 * N ^ E0) [decide (vHat.length = m)] :=
      hrPairMM.seq (RunsTo.prim_eq .eqPairOp A _ [decide (vHat.length = m)] (by
        have hinj : (encodeNat vHat.length = encodeNat m) ↔ (vHat.length = m) :=
          ⟨fun h => by simpa using congrArg decodeNat h, congrArg encodeNat⟩
        simp [evalPrim, hinj]) le_rfl)
        (by
          have hp := pairWord_length (encodeNat vHat.length) (encodeNat m)
          rw [encodeNat_length, encodeNat_length] at hp
          rw [List.length_singleton]; simp only [Nat.mul_assoc]
          linarith only [hp, hvHat_le, hm_E0, hS12, h1S2E])
    have hpowE : N ^ E0 ≤ N ^ K_clk := hN_pow E0 hKclk_E0
    have hS2_le : S0 ^ 2 ≤ (4 * S0) ^ (d_p + 5) :=
      le_trans (Nat.pow_le_pow_left (by omega) 2) (hS_pow 2 (by omega))
    have hSE_clk : S0 ^ 2 * N ^ E0 ≤ (4 * S0) ^ (d_p + 5) * N ^ K_clk := Nat.mul_le_mul hS2_le hpowE
    by_cases hvlen : vHat.length = m
    · obtain ⟨rP, hrP⟩ := hPostAll vHat (by simpa [hpar_eq, φs, m] using hvlen)
      have hpXV_le : (pairWord x vHat).length + 1 ≤ 4 * (S0 * N ^ E0) := by
        have hp := pairWord_length x vHat; linarith only [hp, hx_E0, hvHat_le, hm_E0, h1SE]
      have hPost_clk : c_p * ((pairWord x vHat).length + 1) ^ d_p ≤
          (4 * S0) ^ (d_p + 1) * N ^ (E0 * d_p) := by
        have hpXV_le' : (pairWord x vHat).length + 1 ≤ 4 * S0 * N ^ E0 := by
          simpa only [Nat.mul_assoc] using hpXV_le
        calc c_p * ((pairWord x vHat).length + 1) ^ d_p
            ≤ (4 * S0) * (4 * S0 * N ^ E0) ^ d_p :=
              Nat.mul_le_mul (by dsimp only [S0]; omega) (Nat.pow_le_pow_left hpXV_le' d_p)
          _ = (4 * S0) ^ (d_p + 1) * N ^ (E0 * d_p) := by rw [mul_pow, ← pow_mul, pow_succ]; ring
      have hrFx : RunsTo (.prim .fstOp) A inp (6 * S0 * N ^ E0) x :=
        RunsTo.prim_eq .fstOp A inp x (by simp [evalPrim, inp])
          (by simp only [Nat.mul_assoc]; linarith only [hx_E0, hinp_le, h1SE])
      have hrPXV := hrFx.pair hrGetV (fuel := 700 * S0 ^ 2 * N ^ E0) (by
        simp only [Nat.mul_assoc]; linarith only [hpXV_le, hS12, h1S2E])
      have hrBr := hrPXV.seq ⟨rP, hrP, rfl⟩ le_rfl
      have hrFin : RunsTo Finish A inp clk rP.output := by
        apply hrCond.ite_true (by simp [hvlen]) hrBr
        have hpowP : N ^ (E0 * d_p) ≤ N ^ K_clk := hN_pow _ hKclk_Edp
        have hS1 := hS_pow (d_p + 1) (by omega)
        have hP_clk : c_p * ((pairWord x vHat).length + 1) ^ d_p ≤ (4 * S0) ^ (d_p + 5) * N ^ K_clk :=
          le_trans hPost_clk (Nat.mul_le_mul hS1 hpowP)
        dsimp only [clk, C_clk]; simp only [Nat.mul_assoc]; omega
      rcases hrFin with ⟨rFin, hrFin, hoFin⟩
      exact ⟨rFin, hrFin, fun _ => ⟨rP, hrP, hoFin⟩⟩
    · have hrBr : RunsTo (.prim (.constOp [])) A inp (6 * S0 * N ^ E0) [] :=
        RunsTo.prim_eq (.constOp []) A inp [] (by simp [evalPrim])
          (by rw [List.length_nil]; simp only [Nat.mul_assoc]; linarith only [hinp_le, h1SE])
      have hrFin : RunsTo Finish A inp clk [] :=
        hrCond.ite_false (by simp [hvlen]) hrBr (by
          dsimp only [clk, C_clk]; simp only [Nat.mul_assoc]; omega)
      rcases hrFin with ⟨rFin, hrFin, _⟩
      refine ⟨rFin, hrFin, fun hRpos => ?_⟩
      cases hR : R with
      | nil => simp [hR] at hRpos
      | cons u us =>
          have hmemR : u ∈ R := by rw [hR]; exact List.mem_cons_self ..
          have : vHat.length = m := by
            simp only [vHat, hR, List.getD_cons_zero]
            exact hU_el u (hUw_sub u (hR_sub.1 u hmemR))
          exact absurd this hvlen
  -- (B) `NextQ` Phase 1 (`h.length < B₁`).
  have hNextQ_p1 : ∀ h : Word, h.length < B₁ →
      ∃ rq : RunOut, NextQ.run A (pairWord x h) clk = some rq ∧
        SAT_Oracle A rq.output =
          decide (((replayRange m h).1 + (replayRange m h).2 + 1) / 2 ≤ wStar) := by
    intro h hlt
    set inp := pairWord x h
    have hh_E0 : h.length ≤ S0 * N ^ E0 := le_trans (by omega : h.length ≤ qBound) (le_trans hqB_le hBh_E0)
    have hinp_le : inp.length ≤ 4 * (S0 * N ^ E0) := by
      have hp := pairWord_length x h; change inp.length = _ at hp
      linarith only [hp, hx_E0, hh_E0, h1SE]
    have hrC : RunsTo (.prim (.histPhaseOp c₁ d₁)) A inp (5 * S0 * N ^ E0) [true] :=
      RunsTo.prim_eq (.histPhaseOp c₁ d₁) A inp [true] (by simp [evalPrim, inp, B₁, hlt])
        (by rw [List.length_singleton]; simp only [Nat.mul_assoc]; linarith only [hinp_le, h1SE])
    have hrFx : RunsTo (.prim .fstOp) A inp (6 * S0 * N ^ E0) x :=
      RunsTo.prim_eq .fstOp A inp x (by simp [evalPrim, inp])
        (by simp only [Nat.mul_assoc]; linarith only [hx_E0, hinp_le, h1SE])
    have hrPhi : RunsTo (.seq (.prim .fstOp) QGen_par) A inp (10 * S0 * N ^ E0) φsW :=
      hrFx.seq ⟨r_par, hrun_par, hφsW_eq⟩ (by
        have hcp : c_p * (x.length + 1) ^ d_p ≤ S0 * N ^ E0 := by
          rw [← hNdef]; exact Nat.mul_le_mul (by dsimp only [S0]; omega) (Nat.pow_le_pow_right hN1 hE0_dp)
        simp only [Nat.mul_assoc]; omega)
    have hrPM : RunsTo (.seq (.seq (.prim .fstOp) QGen_par) (.prim .listLenOp)) A inp
        (20 * S0 * N ^ E0) (encodeNat m) :=
      hrPhi.seq (RunsTo.prim_eq .listLenOp A φsW (encodeNat m) (by simp [evalPrim, m, φs]) le_rfl)
        (by rw [encodeNat_length]; simp only [Nat.mul_assoc]; linarith only [hm_E0, hφsW_E0, h1SE])
    have hrH : RunsTo (.prim .sndOp) A inp (6 * S0 * N ^ E0) h :=
      RunsTo.prim_eq .sndOp A inp h (by simp [evalPrim, inp])
        (by simp only [Nat.mul_assoc]; linarith only [hh_E0, hinp_le, h1SE])
    have hrP1 := hrPM.pair hrH (fuel := 40 * S0 * N ^ E0) (by
      have hp := pairWord_length (encodeNat m) h; rw [encodeNat_length] at hp
      simp only [Nat.mul_assoc]; linarith only [hp, hm_E0, hh_E0, h1SE])
    let rngW := pairWord (encodeNat (replayRange m h).1) (encodeNat (replayRange m h).2)
    let mid := ((replayRange m h).1 + (replayRange m h).2 + 1) / 2
    have hlo := replayRange_le m h
    have hrng_le : rngW.length ≤ 4 * (S0 * N ^ E0) := by
      have hp := pairWord_length (encodeNat (replayRange m h).1) (encodeNat (replayRange m h).2)
      rw [encodeNat_length, encodeNat_length] at hp
      linarith only [hp, hlo.1, hlo.2, hm_E0, h1SE]
    have hrRR : RunsTo (.prim .replayRangeOp) A (pairWord (encodeNat m) h) (10 * S0 * N ^ E0) rngW :=
      RunsTo.prim_eq .replayRangeOp A _ rngW (by simp [evalPrim, rngW]) (by
        have hp := pairWord_length (encodeNat m) h; rw [encodeNat_length] at hp
        simp only [Nat.mul_assoc]; linarith only [hp, hrng_le, hm_E0, hh_E0, h1SE])
    have hmid_le : mid ≤ m := by dsimp only [mid]; omega
    have hrMid : RunsTo (.prim .rangeMidOp) A rngW (10 * S0 * N ^ E0) (encodeNat mid) :=
      RunsTo.prim_eq .rangeMidOp A rngW (encodeNat mid) (by simp [evalPrim, rngW, mid]) (by
        rw [encodeNat_length]; simp only [Nat.mul_assoc]; linarith only [hrng_le, hmid_le, hm_E0, h1SE])
    have hrGetMid := hrP1.seq (hrRR.seq hrMid le_rfl) (fuel := 80 * S0 * N ^ E0) (by
      simp only [Nat.mul_assoc]; omega)
    have hrPP := hrPhi.pair hrGetMid (fuel := 120 * S0 * N ^ E0) (by
      have hp := pairWord_length φsW (encodeNat mid); rw [encodeNat_length] at hp
      simp only [Nat.mul_assoc]; linarith only [hp, hφsW_E0, hmid_le, hm_E0, h1SE])
    let pPM := pairWord φsW (encodeNat mid)
    have hpPM_le : pPM.length ≤ 4 * (S0 * N ^ E0) := by
      have hp := pairWord_length φsW (encodeNat mid); rw [encodeNat_length] at hp
      linarith only [hp, hφsW_E0, hmid_le, hm_E0, h1SE]
    have hcen_le : (evalPrim .cnfCensusOp pPM).length ≤ 50000 * (2 * S0 * N ^ E0) ^ 4 := by
      simp only [evalPrim, pPM, unpairWord_pairWord, decodeNat_encodeNat]
      have h1 := encodeOracleCNF_census_length_le φs mid
      have h2 : (encodeWordList φs).length + 1 ≤ 2 * S0 * N ^ E0 := by
        simp only [Nat.mul_assoc]; linarith only [hφ_enc_le, hφsW_E0, h1SE]
      exact le_trans h1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 4))
    have hrCen : RunsTo (.prim .cnfCensusOp) A pPM
        (50000 * (2 * S0 * N ^ E0) ^ 4 + 5 * S0 * N ^ E0) (evalPrim .cnfCensusOp pPM) :=
      RunsTo.prim_eq .cnfCensusOp A pPM _ rfl (by
        simp only [Nat.mul_assoc]; linarith only [hcen_le, hpPM_le, h1SE])
    have hrAll : RunsTo NextQ A inp clk (evalPrim .cnfCensusOp pPM) := by
      apply hrC.ite_true rfl (hrPP.seq hrCen le_rfl)
      have h4p : (2 * S0 * N ^ E0) ^ 4 = (2 * S0) ^ 4 * N ^ (4 * E0) := by rw [mul_pow, ← pow_mul]; ring
      have hS4 : (2 * S0) ^ 4 ≤ (4 * S0) ^ (d_p + 5) :=
        le_trans (Nat.pow_le_pow_left (by omega) 4) (hS_pow 4 (by omega))
      have hS1 : S0 ≤ (4 * S0) ^ (d_p + 5) :=
        le_trans (show S0 ≤ (4 * S0) ^ 1 by rw [pow_one]; omega) (hS_pow 1 (by omega))
      have hpow4 : N ^ (4 * E0) ≤ N ^ K_clk := hN_pow _ hKclk_4E0
      have hpowE : N ^ E0 ≤ N ^ K_clk := hN_pow _ hKclk_E0
      have hA : (2 * S0 * N ^ E0) ^ 4 ≤ (4 * S0) ^ (d_p + 5) * N ^ K_clk := by
        rw [h4p]; exact Nat.mul_le_mul hS4 hpow4
      have hB : S0 * N ^ E0 ≤ (4 * S0) ^ (d_p + 5) * N ^ K_clk := Nat.mul_le_mul hS1 hpowE
      dsimp only [clk, C_clk]; simp only [Nat.mul_assoc] at hA hB ⊢; omega
    rcases hrAll with ⟨rq, hrq, hoq⟩
    refine ⟨rq, hrq, ?_⟩
    rw [hoq]
    have heq : evalPrim .cnfCensusOp pPM =
        evalPrim .cnfCensusOp (pairWord (encodeWordList φs) (encodeNat mid)) := by simp [evalPrim, pPM, φs]
    rw [heq, sat_oracle_census_op]
  -- (C) `NextQ` Phase 2 (`B₁ ≤ h.length < qBound`).
  have hNextQ_p2 : ∀ h : Word, B₁ ≤ h.length → h.length < qBound →
      let wHat := (replayRange m (h.take B₁)).1
      let Uw := U.filter (fun u => decide (hammingWeight u = wHat))
      let R := replayCands Uw (h.drop B₁)
      ∃ rq : RunOut, NextQ.run A (pairWord x h) clk = some rq ∧
        (wHat = wStar →
          SAT_Oracle A rq.output = decide (vStar ∈ R.take ((R.length + 1) / 2))) := by
    intro h hge hlt; dsimp only
    set inp := pairWord x h
    set wHat := (replayRange m (h.take B₁)).1
    set Uw := U.filter (fun u => decide (hammingWeight u = wHat))
    set R := replayCands Uw (h.drop B₁)
    set leftR := R.take ((R.length + 1) / 2)
    have hh_E0 : h.length ≤ S0 * N ^ E0 := le_trans (by omega : h.length ≤ qBound) (le_trans hqB_le hBh_E0)
    have hinp_le : inp.length ≤ 4 * (S0 * N ^ E0) := by
      have hp := pairWord_length x h; change inp.length = _ at hp
      linarith only [hp, hx_E0, hh_E0, h1SE]
    have hSub := h3_replay_subruns_spec A (h3CandGenProg QGen_par QGen_tt Eval_tt G_mc k)
      c₁ d₁ C_cg K_cg C_U K_U x φsW U hrun_cg hU_len hU_el h B_h (by rw [← hNdef]; omega)
    dsimp only at hSub
    obtain ⟨hrPU, _, hrR, hRW_le⟩ := hSub
    have hrPU' : RunsTo _ A inp (20 * S0 * N ^ E0) (pairWord φsW (encodeWordList U)) :=
      hrPU.mono (Nat.mul_le_mul (Nat.mul_le_mul_left 20 hS0_sub) (Nat.pow_le_pow_right hN1 hE0_sub))
    have hrR' : RunsTo _ A inp (600 * S0 ^ 2 * N ^ E0) (encodeWordList R) :=
      hrR.mono (Nat.mul_le_mul (Nat.mul_le_mul_left 600 (Nat.pow_le_pow_left hS0_sub 2))
        (Nat.pow_le_pow_right hN1 hE0_sub))
    have hRW' : (encodeWordList R).length ≤ 6 * S0 ^ 2 * N ^ E0 :=
      le_trans hRW_le (Nat.mul_le_mul (Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left hS0_sub 2))
        (Nat.pow_le_pow_right hN1 hE0_sub))
    have hR_sub := replayCands_subset_and_length Uw (h.drop B₁)
    have hUw_sub : ∀ u ∈ Uw, u ∈ U := fun u hu => (List.mem_filter.mp hu).1
    have hleft_le_R : leftR.length ≤ R.length := by simp only [leftR, List.length_take]; exact Nat.min_le_right _ _
    have hleft_len_le : leftR.length ≤ S0 * N ^ E0 := by
      have h1 : leftR.length ≤ C_U * N ^ K_U :=
        le_trans hleft_le_R (le_trans hR_sub.2 (le_trans (List.length_filter_le _ _) hU_len))
      exact le_trans h1 (Nat.mul_le_mul (by dsimp only [S0]; omega)
        (Nat.pow_le_pow_right hN1 (by omega)))
    have hcg_l : (pairWord φsW (encodeWordList U)).length ≤ C_cg * N ^ K_cg := by
      rcases hrun_cg with ⟨r, hr, ho⟩; rw [← ho]; exact OracleProg.run_output_length_le _ _ _ _ r hr
    have hleftW_le : (encodeWordList leftR).length ≤ 6 * S0 ^ 2 * N ^ E0 := by
      have hu := encodeWordList_length_le_of_uniform leftR m (fun u hu =>
        le_of_eq (hU_el u (hUw_sub u (hR_sub.1 u (List.mem_of_mem_take hu)))))
      have hll : leftR.length ≤ C_U * N ^ K_U :=
        le_trans hleft_le_R (le_trans hR_sub.2 (le_trans (List.length_filter_le _ _) hU_len))
      have h2 : 2 * m + 2 ≤ 4 * S0 * N ^ K_cg := by
        have hm' : m ≤ C_cg * N ^ K_cg := le_trans hm_le_φ (by simp only [pairWord_length] at hcg_l; omega)
        have hCS : C_cg * N ^ K_cg ≤ S0 * N ^ K_cg := Nat.mul_le_mul_right _ (by dsimp only [S0]; omega)
        have h1c := Nat.pow_pos (n := K_cg) hN1
        have h1S : 2 ≤ 2 * S0 * N ^ K_cg := by nlinarith only [h1c, hS0_ge]
        simp only [Nat.mul_assoc] at h1S ⊢; linarith only [hm', hCS, h1S]
      have hm := Nat.mul_le_mul hll h2
      rw [show C_U * N ^ K_U * (4 * S0 * N ^ K_cg) = 4 * C_U * S0 * N ^ (K_U + K_cg) by rw [pow_add]; ring] at hm
      have hpow : N ^ (K_U + K_cg) ≤ N ^ E0 := Nat.pow_le_pow_right hN1 (by omega)
      have hCU : C_U ≤ S0 := by dsimp only [S0]; omega
      have h4 : 4 * C_U * S0 ≤ 4 * S0 ^ 2 := by nlinarith only [hCU]
      have h5 := Nat.mul_le_mul h4 hpow
      have h2le : 2 ≤ S0 ^ 2 * N ^ E0 := by nlinarith only [hS0_ge, h1E]
      simp only [Nat.mul_assoc] at h5 ⊢; linarith only [hu, hm, h5, h2le]
    have hrC : RunsTo (.prim (.histPhaseOp c₁ d₁)) A inp (5 * S0 * N ^ E0) [false] :=
      RunsTo.prim_eq (.histPhaseOp c₁ d₁) A inp [false]
        (by
          simp only [evalPrim, inp, unpairWord_pairWord]
          congr 1; exact decide_eq_false (by dsimp only [B₁] at hge; omega))
        (by rw [List.length_singleton]; simp only [Nat.mul_assoc]; linarith only [hinp_le, h1SE])
    have hrPhi : RunsTo _ A inp (30 * S0 * N ^ E0) φsW :=
      hrPU'.seq (RunsTo.prim_eq .fstOp A _ φsW (by simp [evalPrim]) le_rfl) (by
        have hcg_E : (pairWord φsW (encodeWordList U)).length ≤ S0 * N ^ E0 :=
          le_trans hcg_l (Nat.mul_le_mul (by dsimp only [S0]; omega) (Nat.pow_le_pow_right hN1 (by omega)))
        simp only [Nat.mul_assoc]; linarith only [hφsW_E0, hcg_E, h1SE])
    have hrLeft : RunsTo _ A inp (620 * S0 ^ 2 * N ^ E0) (encodeWordList leftR) :=
      hrR'.seq (RunsTo.prim_eq (.splitHalfOp false) A (encodeWordList R) (encodeWordList leftR)
        (by simp [evalPrim, leftR]) le_rfl) (by
          simp only [Nat.mul_assoc] at hleftW_le hRW' ⊢; linarith only [hleftW_le, hRW', h1S2E])
    let pSub := pairWord φsW (encodeWordList leftR)
    have hpSub_le : pSub.length ≤ 10 * (S0 ^ 2 * N ^ E0) := by
      have hp := pairWord_length φsW (encodeWordList leftR)
      simp only [Nat.mul_assoc] at hleftW_le
      linarith only [hp, hφsW_E0, hleftW_le, hS12, h1S2E]
    have hrPSub := hrPhi.pair hrLeft (fuel := 700 * S0 ^ 2 * N ^ E0) (by
      simp only [Nat.mul_assoc]; linarith only [hpSub_le, hS12, h1S2E])
    have hsub_le : (evalPrim .cnfSubsetSatOp pSub).length ≤ 50000 * (3 * S0 * N ^ E0) ^ 3 := by
      simp only [evalPrim, pSub, unpairWord_pairWord, decodeWordList_encodeWordList]
      have h1 := encodeOracleCNF_subsetSat_length_le φs leftR
      have h2 : (encodeWordList φs).length + leftR.length + 1 ≤ 3 * S0 * N ^ E0 := by
        simp only [Nat.mul_assoc]; linarith only [hφ_enc_le, hφsW_E0, hleft_len_le, h1SE]
      exact le_trans h1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 3))
    have hrSub : RunsTo (.prim .cnfSubsetSatOp) A pSub
        (50000 * (3 * S0 * N ^ E0) ^ 3 + 12 * S0 ^ 2 * N ^ E0) (evalPrim .cnfSubsetSatOp pSub) :=
      RunsTo.prim_eq .cnfSubsetSatOp A pSub _ rfl (by
        simp only [Nat.mul_assoc]; linarith only [hsub_le, hpSub_le, h1S2E])
    have hrAll : RunsTo NextQ A inp clk (evalPrim .cnfSubsetSatOp pSub) := by
      apply hrC.ite_false rfl (hrPSub.seq hrSub le_rfl)
      have h3p : (3 * S0 * N ^ E0) ^ 3 = (3 * S0) ^ 3 * N ^ (3 * E0) := by rw [mul_pow, ← pow_mul]; ring
      have hS3 : (3 * S0) ^ 3 ≤ (4 * S0) ^ (d_p + 5) :=
        le_trans (Nat.pow_le_pow_left (by omega) 3) (hS_pow 3 (by omega))
      have hS2 : S0 ^ 2 ≤ (4 * S0) ^ (d_p + 5) :=
        le_trans (Nat.pow_le_pow_left (by omega) 2) (hS_pow 2 (by omega))
      have hpow3 : N ^ (3 * E0) ≤ N ^ K_clk := hN_pow _ hKclk_3E0
      have hpowE : N ^ E0 ≤ N ^ K_clk := hN_pow _ hKclk_E0
      have hA : (3 * S0 * N ^ E0) ^ 3 ≤ (4 * S0) ^ (d_p + 5) * N ^ K_clk := by
        rw [h3p]; exact Nat.mul_le_mul hS3 hpow3
      have hB : S0 ^ 2 * N ^ E0 ≤ (4 * S0) ^ (d_p + 5) * N ^ K_clk := Nat.mul_le_mul hS2 hpowE
      dsimp only [clk, C_clk]; simp only [Nat.mul_assoc] at hA hB ⊢; omega
    rcases hrAll with ⟨rq, hrq, hoq⟩
    refine ⟨rq, hrq, fun hwEq => ?_⟩
    rw [hoq]
    have heq : evalPrim .cnfSubsetSatOp pSub =
        evalPrim .cnfSubsetSatOp (pairWord (encodeWordList φs) (encodeWordList leftR)) := by
      simp [evalPrim, pSub, φs]
    rw [heq]
    apply sat_oracle_subsetSat_op_of_weight
    · intro u hu; exact hU_el u (hUw_sub u (hR_sub.1 u (List.mem_of_mem_take hu)))
    · intro u hu
      have hmem := List.mem_filter.mp (hR_sub.1 u (List.mem_of_mem_take hu))
      exact (of_decide_eq_true hmem.2).trans hwEq
  -- (D) Execute Phase 1 (`B₁` rounds) and Phase 2 (`B₂` rounds) via `runAdaptiveNP`.
  have hPhase1 : ∀ t ≤ B₁, ∃ h₁ : Word, h₁.length = t ∧
      runAdaptiveNP A NextQ clk x t [] = some h₁ ∧
      ∀ (i : Nat) (hi : i < h₁.length),
        h₁[i]'hi =
          decide (((replayRange m (h₁.take i)).1 + (replayRange m (h₁.take i)).2 + 1) / 2 ≤ wStar) := by
    intro t ht; induction t with
    | zero => exact ⟨[], rfl, rfl, fun i hi => by simp at hi⟩
    | succ t ih =>
        obtain ⟨h₁, hlen1, hrun1, hstep1⟩ := ih (by omega)
        obtain ⟨rq, hrq, hsatq⟩ := hNextQ_p1 h₁ (by omega)
        let b := SAT_Oracle A rq.output
        have hrun_next : runAdaptiveNP A NextQ clk x (t + 1) [] = some (h₁ ++ [b]) := by
          apply runAdaptiveNP_add A NextQ clk x t 1 [] h₁ (h₁ ++ [b]) hrun1
          simp [runAdaptiveNP, hrq, b]
        refine ⟨h₁ ++ [b], by simp [hlen1], hrun_next, fun i hi => ?_⟩
        have hilt : i < t + 1 := by simp [hlen1] at hi; omega
        by_cases hit : i < t
        · rw [List.getElem_append_left (by omega), List.take_append_of_le_length (by omega)]
          exact hstep1 i (by omega)
        · have hieq : i = t := by omega
          have htk : (h₁ ++ [b]).take i = h₁ := by
            rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
          rw [List.getElem_append_right (by omega), htk]; simp [hlen1, hieq, b, hsatq]
  obtain ⟨h₁, hlen1, hrun1, hstep1⟩ := hPhase1 B₁ le_rfl
  have hconv1 : replayRange m h₁ = (wStar, wStar) :=
    replayRange_converges m wStar B₁ hwStar_le hm_lt_B1 h₁ hlen1 (fun i hi => hstep1 i (by omega))
  set UwStar := U.filter (fun u => decide (hammingWeight u = wStar))
  have hvStar_Uw : vStar ∈ UwStar := List.mem_filter.mpr ⟨hU_mem, decide_eq_true rfl⟩
  have hUwStar_le : UwStar.length ≤ 2 ^ B₂ := le_trans (List.length_filter_le _ _) hU_lt_B2
  have hPhase2 : ∀ t ≤ B₂, ∃ h₂ : Word, h₂.length = t ∧
      runAdaptiveNP A NextQ clk x t h₁ = some (h₁ ++ h₂) ∧
      ∀ (i : Nat) (hi : i < h₂.length),
        let xs := replayCands UwStar (h₂.take i)
        h₂[i]'hi = decide (vStar ∈ xs.take ((xs.length + 1) / 2)) := by
    intro t ht; induction t with
    | zero => exact ⟨[], rfl, by simp [runAdaptiveNP], fun i hi => by simp at hi⟩
    | succ t ih =>
        obtain ⟨h₂, hlen2, hrun2, hstep2⟩ := ih (by omega)
        have hlen12 : (h₁ ++ h₂).length = B₁ + t := by simp [hlen1, hlen2]
        obtain ⟨rq, hrq, hsatq⟩ := hNextQ_p2 (h₁ ++ h₂) (by omega) (by rw [hqB]; omega)
        have htk1 : (h₁ ++ h₂).take B₁ = h₁ := by
          rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
        have hdr1 : (h₁ ++ h₂).drop B₁ = h₂ := by
          rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega), List.nil_append]
        have hwEq : (replayRange m ((h₁ ++ h₂).take B₁)).1 = wStar := by rw [htk1, hconv1]
        have hsatq' := hsatq hwEq; rw [hwEq, hdr1] at hsatq'
        let b := SAT_Oracle A rq.output
        have hrun_next : runAdaptiveNP A NextQ clk x (t + 1) h₁ = some (h₁ ++ (h₂ ++ [b])) := by
          apply runAdaptiveNP_add A NextQ clk x t 1 h₁ (h₁ ++ h₂) (h₁ ++ (h₂ ++ [b])) hrun2
          simp [runAdaptiveNP, hrq, b, List.append_assoc]
        refine ⟨h₂ ++ [b], by simp [hlen2], hrun_next, fun i hi => ?_⟩
        have hilt : i < t + 1 := by simp [hlen2] at hi; omega
        by_cases hit : i < t
        · dsimp only; rw [List.getElem_append_left (by omega), List.take_append_of_le_length (by omega)]
          exact hstep2 i (by omega)
        · have hieq : i = t := by omega
          have htk : (h₂ ++ [b]).take i = h₂ := by
            rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
          dsimp only; rw [List.getElem_append_right (by omega), htk]
          simp [hlen2, hieq, b, hsatq', UwStar]
  obtain ⟨h₂, hlen2, hrun2, hstep2⟩ := hPhase2 B₂ le_rfl
  have hconv2 : replayCands UwStar h₂ = [vStar] :=
    replayCands_converges UwStar vStar B₂ hvStar_Uw hUwStar_le h₂ hlen2 (fun i hi => hstep2 i (by omega))
  have hfull_run : runAdaptiveNP A NextQ clk x qBound [] = some (h₁ ++ h₂) := by
    rw [hqB]; exact runAdaptiveNP_add A NextQ clk x B₁ B₂ [] h₁ (h₁ ++ h₂) hrun1 hrun2
  refine ⟨fun h hlen => let ⟨rFin, hrFin, _⟩ := hFinish_any h hlen; ⟨rFin, hrFin⟩,
    h₁ ++ h₂, hfull_run, ?_⟩
  obtain ⟨rFin, hrFin, hOut⟩ := hFinish_any (h₁ ++ h₂) (by simp [hlen1, hlen2, hqB])
  have htk1 : (h₁ ++ h₂).take B₁ = h₁ := by
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have hdr1 : (h₁ ++ h₂).drop B₁ = h₂ := by
    rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega), List.nil_append]
  have hR_eq : replayCands (U.filter (fun u => decide (hammingWeight u =
      (replayRange m ((h₁ ++ h₂).take B₁)).1))) ((h₁ ++ h₂).drop B₁) = [vStar] := by
    rw [htk1, hconv1, hdr1]; exact hconv2
  obtain ⟨rP, hrP, hFinEq⟩ := hOut (by rw [hR_eq]; simp)
  rw [hR_eq] at hrP
  have hdet := (OracleProg.run_det (by simpa [List.getD] using hrP)
    (by simpa [hpar_eq, φs, vStar] using hPostTrue)).1
  exact ⟨rFin, hrFin, hFinEq.trans (hdet.trans hPostOut)⟩

/-! ## Section 3: Downstream Collapses `H4^A → H5^A` and `H4^A → H6^A` -/

/-- Shared logarithmic history-simulation engine for `H4^A → H5^A` and `H4^A → H6^A`: enumerates
all `2^{c₀ log₂(|x| + 2) + d₀} = poly(|x|)` oracle answer histories and runs `Finish` on every
`(x, h)` in uniform polynomial time. -/
theorem h4_sim_histories_spec (A : Oracle) (Finish : OracleProg) (c₀ d₀ c k : Nat)
    (hFinAll : ∀ x h : Word, h.length = c₀ * Nat.log 2 (x.length + 2) + d₀ →
      ∃ r : RunOut, Finish.run A (pairWord x h) (c * (x.length + 1) ^ k) = some r) :
    let simProg : OracleProg :=
      .seq (.pair (.prim .idOp) (.seq (.prim (.logBudgetOp c₀ d₀)) (.prim .allHistoriesOp)))
        (.seq (.prim .pairWithEachOp) (.mapList Finish))
    ∃ (C_sim K_sim : Nat), ∀ x : Word,
      let qB := c₀ * Nat.log 2 (x.length + 2) + d₀
      let finOut : Word → Word := fun p =>
        match Finish.run A p (c * (x.length + 1) ^ k) with | some r => r.output | none => []
      let cands := ((allBitvecs qB).map (fun h => pairWord x h)).map finOut
      RunsTo simProg A x (C_sim * (x.length + 1) ^ K_sim) (encodeWordList cands) ∧
      cands.length = 2 ^ qB ∧
      (∀ u ∈ cands, u.length ≤ c * (x.length + 1) ^ k) ∧
      (encodeWordList cands).length ≤ C_sim * (x.length + 1) ^ K_sim := by
  dsimp only
  let B0 := 2 ^ (c₀ + d₀ + 2) * (c + 2 * c₀ + d₀ + 4)
  let C_sim := 120 * B0 ^ 2
  let K_sim := c₀ + k + 2
  refine ⟨C_sim, K_sim, fun x => ?_⟩
  set M := x.length + 1
  have hM1 : 1 ≤ M := Nat.succ_pos _
  set qB := c₀ * Nat.log 2 (x.length + 2) + d₀
  have hqB_le : qB ≤ (2 * c₀ + d₀ + 2) * M := by
    have hlog := Nat.log_le_self 2 (x.length + 2)
    have h1 : qB ≤ c₀ * (x.length + 2) + d₀ := by dsimp only [qB]; nlinarith
    have h2 : x.length + 2 ≤ 2 * M := by omega
    have h3 : c₀ * (x.length + 2) ≤ 2 * c₀ * M := by
      have := Nat.mul_le_mul_left c₀ h2; linarith only [this]
    have h4 : d₀ ≤ d₀ * M := Nat.le_mul_of_pos_right _ hM1
    have h5 : (2 * c₀ + d₀ + 2) * M = 2 * c₀ * M + d₀ * M + 2 * M := by ring
    rw [h5]; linarith only [h1, h3, h4]
  have h2qB := two_pow_log_poly_le c₀ d₀ x.length
  let finOut : Word → Word := fun p =>
    match Finish.run A p (c * M ^ k) with | some r => r.output | none => []
  set hists := allBitvecs qB
  set paired := hists.map (fun h => pairWord x h)
  set cands := paired.map finOut
  have hstep : ∀ p ∈ paired, RunsTo Finish A p (c * M ^ k) (finOut p) := by
    intro p hp; simp only [paired, List.mem_map] at hp; rcases hp with ⟨h, hh, rfl⟩
    obtain ⟨r, hr⟩ := hFinAll x h (mem_allBitvecs_length hh)
    exact ⟨r, hr, by dsimp only [finOut]; rw [hr]⟩
  have hmem_len : ∀ u ∈ cands, u.length ≤ c * M ^ k := by
    intro u hu; simp only [cands, List.mem_map] at hu; rcases hu with ⟨p, hp, rfl⟩
    obtain ⟨r, hr, ho⟩ := hstep p hp; rw [← ho]; exact OracleProg.run_output_length_le _ _ _ _ r hr
  have hhistsW : (encodeWordList hists).length ≤ 2 ^ qB * (2 * qB + 2) + 1 := by
    simpa [hists] using encodeWordList_length_le_of_uniform hists qB
      (fun h hh => le_of_eq (mem_allBitvecs_length hh))
  have hpairedW : (encodeWordList paired).length ≤ 2 ^ qB * (4 * x.length + 2 * qB + 4) + 1 := by
    have hm : ∀ p ∈ paired, p.length ≤ 2 * x.length + 1 + qB := by
      intro p hp; simp only [paired, List.mem_map] at hp; rcases hp with ⟨h, hh, rfl⟩
      simp [pairWord_length, mem_allBitvecs_length hh]
    have hu := encodeWordList_length_le_of_uniform paired _ hm
    rw [show paired.length = 2 ^ qB by simp [paired, hists]] at hu
    have hmul : 2 * (2 * x.length + 1 + qB) + 2 = 4 * x.length + 2 * qB + 4 := by ring
    rw [hmul] at hu; exact hu
  have hcandsW : (encodeWordList cands).length ≤ 2 ^ qB * (2 * (c * M ^ k) + 2) + 1 := by
    simpa [cands, paired, hists] using encodeWordList_length_le_of_uniform cands _ hmem_len
  -- Polynomial envelope bounds.
  have hB0_pos : 4 ≤ B0 := by have : 1 ≤ 2 ^ (c₀ + d₀ + 2) := Nat.pow_pos (by omega); dsimp only [B0]; nlinarith
  have h2qB_B : 2 ^ qB ≤ B0 * M ^ c₀ := by
    have hle : 2 ^ (c₀ + d₀) ≤ B0 := by
      have h1 : 2 ^ (c₀ + d₀) ≤ 2 ^ (c₀ + d₀ + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      exact le_trans h1 (Nat.le_mul_of_pos_right _ (by omega : 0 < c + 2 * c₀ + d₀ + 4))
    exact le_trans h2qB (Nat.mul_le_mul_right _ hle)
  have hpowC : M ^ c₀ * M ^ k ≤ M ^ K_sim := by
    rw [← pow_add]; exact Nat.pow_le_pow_right hM1 (by dsimp only [K_sim]; omega)
  have hpowC1 : M ^ c₀ * M ≤ M ^ K_sim := by
    rw [← pow_succ]; exact Nat.pow_le_pow_right hM1 (by dsimp only [K_sim]; omega)
  have hpowM : M ≤ M ^ K_sim := le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hM1 (by dsimp only [K_sim]; omega))
  have h1S : 1 ≤ M ^ K_sim := Nat.pow_pos hM1
  have h2qB_M : 2 ^ qB * (4 * x.length + 2 * qB + 4) ≤ 10 * B0 ^ 2 * M ^ K_sim := by
    have h1 : 4 * x.length + 2 * qB + 4 ≤ 10 * B0 * M := by
      have hle : 2 * c₀ + d₀ + 2 ≤ B0 := by
        have : 1 ≤ 2 ^ (c₀ + d₀ + 2) := Nat.pow_pos (by omega); dsimp only [B0]; nlinarith
      have hqm : qB ≤ B0 * M := le_trans hqB_le (Nat.mul_le_mul_right M hle)
      have hxM : x.length ≤ M := by omega
      have h1M : 1 ≤ B0 * M := by nlinarith only [hB0_pos, hM1]
      have hM_BM : M ≤ B0 * M := Nat.le_mul_of_pos_left M (by omega)
      simp only [Nat.mul_assoc]; linarith only [hqm, hxM, h1M, hM_BM]
    calc 2 ^ qB * (4 * x.length + 2 * qB + 4) ≤ (B0 * M ^ c₀) * (10 * B0 * M) := Nat.mul_le_mul h2qB_B h1
      _ = 10 * B0 ^ 2 * (M ^ c₀ * M) := by ring
      _ ≤ 10 * B0 ^ 2 * M ^ K_sim := Nat.mul_le_mul_left _ hpowC1
  have h2qB_clk : 2 ^ qB * (2 * (c * M ^ k) + 2) ≤ 4 * B0 ^ 2 * M ^ K_sim := by
    have h1 : 2 * (c * M ^ k) + 2 ≤ 4 * B0 * M ^ k := by
      have : c + 1 ≤ B0 := by have : 1 ≤ 2 ^ (c₀ + d₀ + 2) := Nat.pow_pos (by omega); dsimp only [B0]; nlinarith
      have : 1 ≤ M ^ k := Nat.pow_pos hM1; nlinarith
    calc 2 ^ qB * (2 * (c * M ^ k) + 2) ≤ (B0 * M ^ c₀) * (4 * B0 * M ^ k) := Nat.mul_le_mul h2qB_B h1
      _ = 4 * B0 ^ 2 * (M ^ c₀ * M ^ k) := by ring
      _ ≤ 4 * B0 ^ 2 * M ^ K_sim := Nat.mul_le_mul_left _ hpowC
  have hrId := RunsTo.prim_eq .idOp A x x rfl (by omega : x.length + x.length + 1 ≤ 3 * M)
  have hrLB := RunsTo.prim_eq (.logBudgetOp c₀ d₀) A x (encodeNat qB) (by simp [evalPrim, qB])
    (by
      rw [encodeNat_length]
      have hle : 2 * c₀ + d₀ + 2 ≤ B0 := by
        have : 1 ≤ 2 ^ (c₀ + d₀ + 2) := Nat.pow_pos (by omega); dsimp only [B0]; nlinarith
      have hqm : qB ≤ B0 * M := le_trans hqB_le (Nat.mul_le_mul_right M hle)
      have hM_BM : M ≤ B0 * M := Nat.le_mul_of_pos_left M (by omega)
      simp only [Nat.mul_assoc]; linarith only [hqm, hM_BM, show x.length + 1 = M from rfl] :
      (encodeNat qB).length + x.length + 1 ≤ 4 * B0 * M)
  have hrAH := RunsTo.prim_eq .allHistoriesOp A (encodeNat qB) (encodeWordList hists)
    (by simp [evalPrim, hists]) (by
      rw [encodeNat_length]
      have hle : 2 * c₀ + d₀ + 2 ≤ B0 := by
        have : 1 ≤ 2 ^ (c₀ + d₀ + 2) := Nat.pow_pos (by omega); dsimp only [B0]; nlinarith
      have hqm : qB ≤ B0 * M := le_trans hqB_le (Nat.mul_le_mul_right M hle)
      have hqS : qB ≤ B0 ^ 2 * M ^ K_sim :=
        le_trans hqm (Nat.mul_le_mul (by nlinarith only [hB0_pos]) hpowM)
      have h2m : 2 ^ qB * (2 * qB + 2) ≤ 10 * B0 ^ 2 * M ^ K_sim :=
        le_trans (Nat.mul_le_mul_left _ (by omega)) h2qB_M
      have h1B : 1 ≤ B0 ^ 2 * M ^ K_sim := by nlinarith only [hB0_pos, h1S]
      simp only [Nat.mul_assoc] at h2m ⊢; linarith only [hhistsW, hqS, h2m, h1B] :
      (encodeWordList hists).length + (encodeNat qB).length + 1 ≤ 15 * B0 ^ 2 * M ^ K_sim)
  have hrPair := hrId.pair (hrLB.seq hrAH le_rfl) (fuel := 40 * B0 ^ 2 * M ^ K_sim) (by
    have hp := pairWord_length x (encodeWordList hists)
    have h2m : 2 ^ qB * (2 * qB + 2) ≤ 10 * B0 ^ 2 * M ^ K_sim :=
      le_trans (Nat.mul_le_mul_left _ (by omega)) h2qB_M
    have hBM : B0 * M ≤ B0 ^ 2 * M ^ K_sim := Nat.mul_le_mul (by nlinarith only [hB0_pos]) hpowM
    have hM_B : M ≤ B0 ^ 2 * M ^ K_sim := le_trans (Nat.le_mul_of_pos_left M (by omega)) hBM
    have h1B : 1 ≤ B0 ^ 2 * M ^ K_sim := by nlinarith only [hB0_pos, h1S]
    simp only [Nat.mul_assoc] at h2m ⊢
    linarith only [hp, hhistsW, h2m, hBM, hM_B, h1B, show x.length + 1 = M from rfl])
  have hrPWE := RunsTo.prim_eq .pairWithEachOp A (pairWord x (encodeWordList hists))
    (encodeWordList paired) (by simp [evalPrim, paired]) (by
      have hp := pairWord_length x (encodeWordList hists)
      have h2m : 2 ^ qB * (2 * qB + 2) ≤ 10 * B0 ^ 2 * M ^ K_sim :=
        le_trans (Nat.mul_le_mul_left _ (by omega)) h2qB_M
      have hM_B : M ≤ B0 ^ 2 * M ^ K_sim :=
        le_trans hpowM (Nat.le_mul_of_pos_left _ (by nlinarith only [hB0_pos]))
      have h1B : 1 ≤ B0 ^ 2 * M ^ K_sim := by nlinarith only [hB0_pos, h1S]
      simp only [Nat.mul_assoc] at h2qB_M h2m ⊢
      linarith only [hp, hhistsW, hpairedW, h2qB_M, h2m, hM_B, h1B, show x.length + 1 = M from rfl] :
      (encodeWordList paired).length + (pairWord x (encodeWordList hists)).length + 1 ≤
        35 * B0 ^ 2 * M ^ K_sim)
  have hrMap := RunsTo.mapList hstep (fuel := 35 * B0 ^ 2 * M ^ K_sim) (by
    rw [show paired.length = 2 ^ qB by simp [paired, hists]]
    have h2c : 2 ^ qB * (c * M ^ k + 1) ≤ 4 * B0 ^ 2 * M ^ K_sim :=
      le_trans (Nat.mul_le_mul_left _ (by omega)) h2qB_clk
    have h1B : 1 ≤ B0 ^ 2 * M ^ K_sim := by nlinarith only [hB0_pos, h1S]
    simp only [Nat.mul_assoc] at h2qB_M h2c h2qB_clk ⊢
    linarith only [hpairedW, h2qB_M, h2c, hcandsW, h2qB_clk, h1B])
  have hrSim := hrPair.seq (hrPWE.seq hrMap le_rfl) (fuel := C_sim * M ^ K_sim) (by
    dsimp only [C_sim]; simp only [Nat.mul_assoc]; omega)
  refine ⟨hrSim, by simp [cands, paired, hists], hmem_len, ?_⟩
  have h1B : 1 ≤ B0 ^ 2 * M ^ K_sim := by nlinarith only [hB0_pos, h1S]
  dsimp only [C_sim]; simp only [Nat.mul_assoc] at h2qB_clk ⊢; omega

/-- **Relativizing Implication `H4^A → H5^A` (`bft97_H4_implies_H5`):**
If `FP_{||}^{NP^A} = FP^{NP^A[O(log n)]}`, then `SAT^A ∈ P^A-mc(O(log n))`. -/
theorem bft97_H4_implies_H5 (A : Oracle) : H4Oracle A → H5Oracle A := by
  intro h4
  let fSat : Word → Word := fun x => (decodeWordList x).map (SAT_Oracle A)
  have hfPar : FP_NP_ParOracle A fSat := by
    refine ⟨.prim .idOp, .prim .sndOp, 10, 2, fun x => ?_⟩
    have hxsq : x.length + 1 ≤ (x.length + 1) ^ 2 := by nlinarith
    obtain ⟨r1, hr1, ho1⟩ := RunsTo.prim_eq .idOp A x x rfl (fuel := 10 * (x.length + 1) ^ 2) (by linarith only [hxsq])
    refine ⟨r1, hr1, fun v _ => ?_, ?_⟩
    · have hp : (pairWord x v).length = 2 * x.length + 1 + v.length := pairWord_length x v
      have hsq : (pairWord x v).length + 1 ≤ ((pairWord x v).length + 1) ^ 2 := by nlinarith
      obtain ⟨r2, hr2, _⟩ := RunsTo.prim_eq .sndOp A (pairWord x v) v (by simp [evalPrim])
        (fuel := 10 * ((pairWord x v).length + 1) ^ 2) (by linarith only [hp, hsq])
      exact ⟨r2, hr2⟩
    · let ans := (decodeWordList r1.output).map (SAT_Oracle A)
      have hp : (pairWord x ans).length = 2 * x.length + 1 + ans.length := pairWord_length x ans
      have hsq : (pairWord x ans).length + 1 ≤ ((pairWord x ans).length + 1) ^ 2 := by nlinarith
      obtain ⟨r2, hr2, ho2⟩ := RunsTo.prim_eq .sndOp A (pairWord x ans) ans (by simp [evalPrim])
        (fuel := 10 * ((pairWord x ans).length + 1) ^ 2) (by linarith only [hp, hsq])
      exact ⟨r2, hr2, by rw [ho2]; dsimp only [ans]; rw [ho1]⟩
  obtain ⟨NextQ, Finish, c₀, d₀, c, k, hLog⟩ := h4 fSat hfPar
  obtain ⟨C_sim, K_sim, hSim⟩ := h4_sim_histories_spec A Finish c₀ d₀ c k (fun x h hl => (hLog x).1 h hl)
  let simProg : OracleProg :=
    .seq (.pair (.prim .idOp) (.seq (.prim (.logBudgetOp c₀ d₀)) (.prim .allHistoriesOp)))
      (.seq (.prim .pairWithEachOp) (.mapList Finish))
  let G : OracleProg := .seq (.pair (.prim .listLenOp) simProg) (.prim .lexFirstMissingOp)
  refine ⟨G, c₀, d₀, 10 * (C_sim + 2), K_sim + 1, fun xs hxs => ?_⟩
  set x := encodeWordList xs
  set M := x.length + 1 with hMdef
  have hM1 : 1 ≤ M := Nat.succ_pos _
  set qB := c₀ * Nat.log 2 (x.length + 2) + d₀
  obtain ⟨_, hist, hRunHist, rFinTrue, hFinTrue, hFinOut⟩ := hLog x
  have hhist_len : hist.length = qB := by
    have := runAdaptiveNP_length A NextQ (c * M ^ k) x qB [] hist hRunHist; simpa using this
  obtain ⟨hrSim, hforb_len, _, hforbW_le⟩ := hSim x
  rw [← hMdef] at hrSim hforbW_le
  let finOut : Word → Word := fun p => match Finish.run A p (c * M ^ k) with | some r => r.output | none => []
  set forb := ((allBitvecs qB).map (fun h => pairWord x h)).map finOut
  have hforb_lt : forb.length < 2 ^ xs.length := by
    rw [hforb_len, hxs]; exact Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self qB)
  obtain ⟨v, hv_eq, hv_len, hv_not⟩ := lexFirstMissing_some_of_lt hforb_lt
  have htrue_in : xs.map (SAT_Oracle A) ∈ forb := by
    refine List.mem_map.mpr ⟨pairWord x hist,
      List.mem_map.mpr ⟨hist, mem_allBitvecs_iff.mpr hhist_len, rfl⟩, ?_⟩
    dsimp only [finOut]; rw [hFinTrue]; dsimp only; rw [hFinOut]; simp [fSat, x]
  have hv_ne : v ≠ xs.map (SAT_Oracle A) := fun heq => hv_not (heq ▸ htrue_in)
  have hxs_lt : xs.length < x.length := length_lt_encodeWordList xs
  have hpow : M ^ K_sim ≤ M ^ (K_sim + 1) := Nat.pow_le_pow_right hM1 (by omega)
  have hM_le : M ≤ M ^ (K_sim + 1) := le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hM1 (by omega))
  have h1 : 1 ≤ M ^ (K_sim + 1) := Nat.pow_pos hM1
  have hCsim : C_sim * M ^ K_sim ≤ C_sim * M ^ (K_sim + 1) := Nat.mul_le_mul_left _ hpow
  have hexp4 : 4 * (C_sim + 2) * M ^ (K_sim + 1) = 4 * (C_sim * M ^ (K_sim + 1)) + 8 * M ^ (K_sim + 1) := by ring
  have hrLen := RunsTo.prim_eq .listLenOp A x (encodeNat xs.length) (by simp [evalPrim, x])
    (by rw [encodeNat_length]; omega : (encodeNat xs.length).length + x.length + 1 ≤ 3 * M)
  have hrPair := hrLen.pair hrSim (fuel := 4 * (C_sim + 2) * M ^ (K_sim + 1)) (by
    have hp := pairWord_length (encodeNat xs.length) (encodeWordList forb)
    rw [encodeNat_length] at hp; rw [hexp4]
    change (encodeWordList forb).length ≤ C_sim * M ^ K_sim at hforbW_le
    linarith only [hp, hxs_lt, hforbW_le, hCsim, hM_le, h1, hMdef])
  have hrLex := RunsTo.prim_eq .lexFirstMissingOp A (pairWord (encodeNat xs.length) (encodeWordList forb)) v
    (by simp [evalPrim, hv_eq]) (by
      have hp := pairWord_length (encodeNat xs.length) (encodeWordList forb)
      rw [encodeNat_length] at hp; rw [hexp4]
      change (encodeWordList forb).length ≤ C_sim * M ^ K_sim at hforbW_le
      linarith only [hp, hv_len, hxs_lt, hforbW_le, hCsim, hM_le, h1, hMdef] :
      v.length + (pairWord (encodeNat xs.length) (encodeWordList forb)).length + 1 ≤
        4 * (C_sim + 2) * M ^ (K_sim + 1))
  obtain ⟨r, hr, ho⟩ := hrPair.seq hrLex (fuel := 10 * (C_sim + 2) * M ^ (K_sim + 1)) (by
    simp only [Nat.mul_assoc]; linarith)
  exact ⟨r, hr, ho ▸ hv_len, ho ▸ hv_ne⟩

/-- **Relativizing Implication `H4^A → H6^A` (`bft97_H4_implies_H6`):**
If `FP_{||}^{NP^A} = FP^{NP^A[O(log n)]}`, then `PromiseUSAT^A ∈ P^A`. -/
theorem bft97_H4_implies_H6 (A : Oracle) : H4Oracle A → H6Oracle A := by
  intro h4
  let fUsat : Word → Word := fun w =>
    (decodeWordList (evalPrim .cnfAllSubstTrueListOp w)).map (SAT_Oracle A)
  have hfPar : FP_NP_ParOracle A fUsat := by
    refine ⟨.prim .cnfAllSubstTrueListOp, .prim .sndOp, 200, 3, fun x => ?_⟩
    have h1 : primCost .cnfAllSubstTrueListOp x ≤ 200 * (x.length + 1) ^ 3 := by
      have hcu1 : x.length + 1 ≤ (x.length + 1) ^ 3 := Nat.le_self_pow (by omega) _
      unfold primCost; simp only [evalPrim]
      cases hd : decodeOracleCNF x with
      | none => simp [encodeWordList]; linarith only [hcu1]
      | some φ =>
          have hnv := decodeOracleCNF_numVars_le hd
          have hlen := encodeOracleCNF_decodeOracleCNF_length hd
          have hu := encodeWordList_length_le_of_uniform
            ((List.range φ.numVars).map (fun i => encodeOracleCNF (φ.substVar i true)))
            (17 * x.length + 32) (by
              intro w hw; simp only [List.mem_map, List.mem_range] at hw; rcases hw with ⟨i, hi, rfl⟩
              have := encodeOracleCNF_substVar_length_le φ i true; omega)
          simp only [List.length_map, List.length_range] at hu
          have hsq : x.length * (34 * x.length + 66) ≤ 100 * (x.length + 1) ^ 2 := by nlinarith
          have hcu : (x.length + 1) ^ 2 ≤ (x.length + 1) ^ 3 :=
            Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
          have hm1 : φ.numVars * (34 * x.length + 66) ≤ x.length * (34 * x.length + 66) :=
            Nat.mul_le_mul_right _ hnv
          linarith only [hu, hm1, hsq, hcu, hcu1]
    obtain ⟨r1, hr1, ho1⟩ := RunsTo.prim .cnfAllSubstTrueListOp A x h1
    refine ⟨r1, hr1, fun v _ => ?_, ?_⟩
    · have hp : (pairWord x v).length = 2 * x.length + 1 + v.length := pairWord_length x v
      have hcu : (pairWord x v).length + 1 ≤ ((pairWord x v).length + 1) ^ 3 := Nat.le_self_pow (by omega) _
      obtain ⟨r2, hr2, _⟩ := RunsTo.prim_eq .sndOp A (pairWord x v) v (by simp [evalPrim])
        (fuel := 200 * ((pairWord x v).length + 1) ^ 3) (by linarith only [hp, hcu])
      exact ⟨r2, hr2⟩
    · let ans := (decodeWordList r1.output).map (SAT_Oracle A)
      have hp : (pairWord x ans).length = 2 * x.length + 1 + ans.length := pairWord_length x ans
      have hcu : (pairWord x ans).length + 1 ≤ ((pairWord x ans).length + 1) ^ 3 := Nat.le_self_pow (by omega) _
      obtain ⟨r2, hr2, ho2⟩ := RunsTo.prim_eq .sndOp A (pairWord x ans) ans (by simp [evalPrim])
        (fuel := 200 * ((pairWord x ans).length + 1) ^ 3) (by linarith only [hp, hcu])
      exact ⟨r2, hr2, by rw [ho2]; dsimp only [ans]; rw [ho1]⟩
  obtain ⟨NextQ, Finish, c₀, d₀, c, k, hLog⟩ := h4 fUsat hfPar
  obtain ⟨C_sim, K_sim, hSim⟩ := h4_sim_histories_spec A Finish c₀ d₀ c k (fun x h hl => (hLog x).1 h hl)
  let simProg : OracleProg :=
    .seq (.pair (.prim .idOp) (.seq (.prim (.logBudgetOp c₀ d₀)) (.prim .allHistoriesOp)))
      (.seq (.prim .pairWithEachOp) (.mapList Finish))
  let P : OracleProg :=
    .seq (.pair (.prim .idOp) simProg)
      (.seq (.prim .pairWithEachOp)
        (.seq (.mapList cnfEvalProg) (.seq (.prim .listHeadBitsOp) (.prim .anyTrueOp))))
  let B0 := 2 ^ (c₀ + d₀) + C_sim + c + 10
  let C_P := 800 * B0 ^ 2
  let K_P := max K_sim (c₀ + k + 2) + 1
  refine ⟨P, C_P, K_P, fun φ hwf hprom => ?_⟩
  set w := encodeOracleCNF φ
  set M := w.length + 1 with hMdef
  have hM1 : 1 ≤ M := Nat.succ_pos _
  set qB := c₀ * Nat.log 2 (w.length + 2) + d₀
  obtain ⟨_, hist, hRunHist, rFinTrue, hFinTrue, hFinOut⟩ := hLog w
  have hhist_len : hist.length = qB := by
    have := runAdaptiveNP_length A NextQ (c * M ^ k) w qB [] hist hRunHist; simpa using this
  obtain ⟨hrSim, hcands_len, hcands_el, hcandsW_le⟩ := hSim w
  rw [← hMdef] at hrSim hcandsW_le
  let finOut : Word → Word := fun p => match Finish.run A p (c * M ^ k) with | some r => r.output | none => []
  set cands := ((allBitvecs qB).map (fun h => pairWord w h)).map finOut
  set pairedC := cands.map (fun σ => pairWord w σ)
  let evalFuel := 40 * (2 * w.length + 1 + c * M ^ k + 1)
  let evFn : Word → Word := fun p =>
    [match unpairWord p with | some (_, σ) => φ.evalWord A σ | none => false]
  have hstep_ev : ∀ p ∈ pairedC, RunsTo cnfEvalProg A p evalFuel (evFn p) := by
    intro p hp; simp only [pairedC, List.mem_map] at hp; rcases hp with ⟨σ, hσ, rfl⟩
    obtain ⟨r, hr, ho⟩ := cnfEvalProg_correct A w σ
    have hle : 40 * ((pairWord w σ).length + 1) ≤ evalFuel := by
      have h1 := hcands_el σ hσ; rw [← hMdef] at h1
      have hp := pairWord_length w σ; dsimp only [evalFuel]; omega
    obtain ⟨r', hr', ho', _⟩ := OracleProg.run_fuel_mono hle hr
    exact ⟨r', hr', by simp [ho', ho, evFn, w, hwf]⟩
  have h2qB := two_pow_log_poly_le c₀ d₀ w.length
  rw [← hMdef] at h2qB
  have hKsim_le : K_sim ≤ K_P := le_trans (le_max_left _ _) (Nat.le_succ _)
  have hC0k_le : c₀ + k + 2 ≤ K_P := le_trans (le_max_right _ _) (Nat.le_succ _)
  have hpow1 : M ^ K_sim ≤ M ^ K_P := Nat.pow_le_pow_right hM1 hKsim_le
  have hpowC : M ^ c₀ * M ^ k ≤ M ^ K_P := by
    rw [← pow_add]; exact Nat.pow_le_pow_right hM1 (by omega)
  have hpowC1 : M ^ c₀ * M ≤ M ^ K_P := by
    rw [← pow_succ]; exact Nat.pow_le_pow_right hM1 (by omega)
  have hpowM : M ≤ M ^ K_P :=
    le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hM1 (by omega))
  have h1P : 1 ≤ M ^ K_P := Nat.pow_pos hM1
  have hB0_ge : 10 ≤ B0 := by dsimp only [B0]; exact Nat.le_add_left 10 _
  have hB12 : B0 ≤ B0 ^ 2 := by nlinarith only [hB0_ge]
  have hB12M : B0 * M ^ K_P ≤ B0 ^ 2 * M ^ K_P := Nat.mul_le_mul_right _ hB12
  have h2qB_ev : 2 ^ qB * (evalFuel + 4 * w.length + 2 * (c * M ^ k) + 12) ≤ 200 * B0 ^ 2 * M ^ K_P := by
    have h1 : evalFuel + 4 * w.length + 2 * (c * M ^ k) + 12 ≤ 132 * M + 42 * c * M ^ k := by
      have h1k := Nat.pow_pos (n := k) hM1; dsimp only [evalFuel]
      have hmw : w.length + 1 = M := hMdef.symm; simp only [Nat.mul_assoc]; omega
    have h2 : 2 ^ qB * (132 * M) ≤ 132 * B0 * M ^ K_P := by
      have hpow_B0 : 2 ^ (c₀ + d₀) ≤ B0 := by
        dsimp only [B0]; exact le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
      have h132 : 132 * 2 ^ (c₀ + d₀) ≤ 132 * B0 := Nat.mul_le_mul_left _ hpow_B0
      calc 2 ^ qB * (132 * M) ≤ (2 ^ (c₀ + d₀) * M ^ c₀) * (132 * M) := Nat.mul_le_mul_right _ h2qB
        _ = 132 * 2 ^ (c₀ + d₀) * (M ^ c₀ * M) := by ring
        _ ≤ 132 * B0 * M ^ K_P := Nat.mul_le_mul h132 hpowC1
    have h3 : 2 ^ qB * (42 * c * M ^ k) ≤ 42 * B0 ^ 2 * M ^ K_P := by
      have hbc : 2 ^ (c₀ + d₀) * c ≤ B0 ^ 2 := by
        have ha : 2 ^ (c₀ + d₀) ≤ B0 := by
          dsimp only [B0]
          exact le_trans (Nat.le_add_right _ _)
            (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
        have hb : c ≤ B0 := by
          dsimp only [B0]; exact le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
        nlinarith only [ha, hb]
      calc 2 ^ qB * (42 * c * M ^ k) ≤ (2 ^ (c₀ + d₀) * M ^ c₀) * (42 * c * M ^ k) :=
            Nat.mul_le_mul_right _ h2qB
        _ = 42 * (2 ^ (c₀ + d₀) * c) * (M ^ c₀ * M ^ k) := by ring
        _ ≤ 42 * B0 ^ 2 * M ^ K_P := Nat.mul_le_mul (Nat.mul_le_mul_left 42 hbc) hpowC
    have h4 := Nat.mul_le_mul_left (2 ^ qB) h1
    rw [Nat.mul_add (2 ^ qB) (132 * M)] at h4
    calc 2 ^ qB * (evalFuel + 4 * w.length + 2 * (c * M ^ k) + 12)
        ≤ 2 ^ qB * (132 * M) + 2 ^ qB * (42 * c * M ^ k) := h4
      _ ≤ 132 * B0 * M ^ K_P + 42 * B0 ^ 2 * M ^ K_P := Nat.add_le_add h2 h3
      _ ≤ 200 * B0 ^ 2 * M ^ K_P := by simp only [Nat.mul_assoc] at hB12M ⊢; omega
  have hpairedCW : (encodeWordList pairedC).length ≤ 2 ^ qB * (4 * w.length + 2 * (c * M ^ k) + 4) + 1 := by
    have hm : ∀ p ∈ pairedC, p.length ≤ 2 * w.length + 1 + c * M ^ k := by
      intro p hp; simp only [pairedC, List.mem_map] at hp; rcases hp with ⟨σ, hσ, rfl⟩
      have h1 := hcands_el σ hσ; rw [← hMdef] at h1
      have hp := pairWord_length w σ; omega
    have hu := encodeWordList_length_le_of_uniform pairedC _ hm
    rw [show pairedC.length = 2 ^ qB by simp [pairedC, hcands_len, qB]] at hu
    have hmul : 2 * (2 * w.length + 1 + c * M ^ k) + 2 = 4 * w.length + 2 * (c * M ^ k) + 4 := by ring
    rw [hmul] at hu; exact hu
  have hevW : (encodeWordList (pairedC.map evFn)).length ≤ 2 ^ qB * 4 + 1 := by
    have hm : ∀ u ∈ pairedC.map evFn, u.length ≤ 1 := by
      intro u hu; simp only [List.mem_map] at hu; rcases hu with ⟨_, _, rfl⟩; simp [evFn]
    have hu := encodeWordList_length_le_of_uniform (pairedC.map evFn) 1 hm
    rw [show (pairedC.map evFn).length = 2 ^ qB by simp [pairedC, hcands_len, qB]] at hu
    exact hu
  have hCsim_B0 : C_sim ≤ B0 := by
    dsimp only [B0]; exact le_trans (Nat.le_add_left _ _) (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  have hcW_P : (encodeWordList cands).length ≤ B0 * M ^ K_P := by
    have hC := Nat.mul_le_mul hCsim_B0 hpow1
    change (encodeWordList cands).length ≤ C_sim * M ^ K_sim at hcandsW_le
    exact le_trans hcandsW_le hC
  have hCsim_P : C_sim * M ^ K_sim ≤ B0 * M ^ K_P := Nat.mul_le_mul hCsim_B0 hpow1
  have hrId := RunsTo.prim_eq .idOp A w w rfl (by omega : w.length + w.length + 1 ≤ 3 * M)
  have hrPWC := hrId.pair hrSim (fuel := 10 * B0 * M ^ K_P) (by
    have hp := pairWord_length w (encodeWordList cands)
    have hMB : M ≤ B0 * M ^ K_P := le_trans hpowM (Nat.le_mul_of_pos_left _ (by omega))
    have h1B : 1 ≤ B0 * M ^ K_P := by nlinarith only [hB0_ge, h1P]
    simp only [Nat.mul_assoc]; linarith only [hp, hcW_P, hCsim_P, hMB, h1B, hMdef])
  have hrPWE := RunsTo.prim_eq .pairWithEachOp A (pairWord w (encodeWordList cands))
    (encodeWordList pairedC) (by simp [evalPrim, pairedC]) (by
      have hp := pairWord_length w (encodeWordList cands)
      have hle1 : 2 ^ qB * (4 * w.length + 2 * (c * M ^ k) + 4) ≤ 200 * B0 ^ 2 * M ^ K_P :=
        le_trans (Nat.mul_le_mul_left _ (by omega)) h2qB_ev
      have hMB : M ≤ B0 * M ^ K_P := le_trans hpowM (Nat.le_mul_of_pos_left _ (by omega))
      have h1B : 1 ≤ B0 * M ^ K_P := by nlinarith only [hB0_ge, h1P]
      simp only [Nat.mul_assoc] at hle1 ⊢
      linarith only [hp, hpairedCW, hle1, hcW_P, hMB, h1B, hB12M, hMdef] :
      (encodeWordList pairedC).length + (pairWord w (encodeWordList cands)).length + 1 ≤
        210 * B0 ^ 2 * M ^ K_P)
  have hrMap := RunsTo.mapList hstep_ev (fuel := 220 * B0 ^ 2 * M ^ K_P) (by
    rw [show pairedC.length = 2 ^ qB by simp [pairedC, hcands_len, qB]]
    have hle1 : 2 ^ qB * (evalFuel + 1) + 2 ^ qB * (4 * w.length + 2 * (c * M ^ k) + 4) + 2 ^ qB * 4 ≤
        200 * B0 ^ 2 * M ^ K_P := by
      rw [← Nat.mul_add, ← Nat.mul_add]
      exact le_trans (Nat.mul_le_mul_left _ (by omega)) h2qB_ev
    have h1B : 1 ≤ B0 ^ 2 * M ^ K_P := by nlinarith only [hB0_ge, h1P]
    simp only [Nat.mul_assoc] at hle1 ⊢; linarith only [hpairedCW, hevW, hle1, h1B])
  set bits := cands.map (fun σ => φ.evalWord A σ)
  have hbits_eq : evalPrim .listHeadBitsOp (encodeWordList (pairedC.map evFn)) = bits := by
    simp [evalPrim, pairedC, evFn, bits, List.map_map]
  have hrHB := RunsTo.prim_eq .listHeadBitsOp A (encodeWordList (pairedC.map evFn)) bits hbits_eq (by
    have hbl : bits.length = 2 ^ qB := by simp [bits, hcands_len, qB]
    have hle1 : 2 ^ qB * 5 ≤ 200 * B0 ^ 2 * M ^ K_P :=
      le_trans (Nat.mul_le_mul_left _ (by dsimp only [evalFuel]; omega)) h2qB_ev
    have h1B : 1 ≤ B0 ^ 2 * M ^ K_P := by nlinarith only [hB0_ge, h1P]
    rw [hbl]; simp only [Nat.mul_assoc] at hle1 ⊢; linarith only [hevW, hle1, h1B] :
    bits.length + (encodeWordList (pairedC.map evFn)).length + 1 ≤ 210 * B0 ^ 2 * M ^ K_P)
  have hrAny := RunsTo.prim_eq .anyTrueOp A bits [bits.any id] rfl (by
    have hbl : bits.length = 2 ^ qB := by simp [bits, hcands_len, qB]
    have hle1 : 2 ^ qB ≤ B0 ^ 2 * M ^ K_P := by
      have hp0 : M ^ c₀ ≤ M ^ K_P := Nat.pow_le_pow_right hM1 (by omega)
      have hpow_B0 : 2 ^ (c₀ + d₀) ≤ B0 := by
        dsimp only [B0]
        exact le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
      have hb0 : 2 ^ (c₀ + d₀) ≤ B0 ^ 2 := le_trans hpow_B0 hB12
      exact le_trans h2qB (Nat.mul_le_mul hb0 hp0)
    have h1B : 1 ≤ B0 ^ 2 * M ^ K_P := by nlinarith only [hB0_ge, h1P]
    rw [List.length_singleton, hbl]; simp only [Nat.mul_assoc]; linarith only [hle1, h1B] :
    [bits.any id].length + bits.length + 1 ≤ 3 * B0 ^ 2 * M ^ K_P)
  have hrAll : RunsTo P A w (C_P * M ^ K_P) [bits.any id] :=
    hrPWC.seq (hrPWE.seq (hrMap.seq (hrHB.seq hrAny le_rfl) le_rfl) le_rfl)
      (by dsimp only [C_P]; simp only [Nat.mul_assoc]; omega)
  rcases hrAll with ⟨r, hr, ho⟩
  refine ⟨r, hr, ho.trans ?_⟩
  congr 1; apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true, OracleCNF.satBool_eq_true_iff]
  constructor
  · rintro ⟨b, hb, rfl⟩
    simp only [bits, List.mem_map] at hb; rcases hb with ⟨σ, _, hev⟩
    exact ⟨wordToAssign φ.numVars σ, by rw [OracleCNF.eval_wordToAssign A φ hwf σ]; exact hev⟩
  · intro hsat
    rcases hprom with ⟨σStar, hσStar, huniq⟩ | hunsat
    · have hf_eq : fUsat w = assignToWord σStar := by
        apply List.ext_getElem
        · simp [fUsat, evalPrim, w]
        · intro i hi₁ hi₂
          simp only [assignToWord_length] at hi₂
          simp only [fUsat, evalPrim, w, decodeOracleCNF_encodeOracleCNF, decodeWordList_encodeWordList,
            List.map_map, List.getElem_map, List.getElem_range, Function.comp_apply, assignToWord,
            List.getElem_ofFn]
          apply Bool.eq_iff_iff.mpr
          rw [sat_oracle_encodeOracleCNF A _ (φ.isWellFormed_substVar hwf hi₂ true)]
          constructor
          · rintro ⟨τ, hτ⟩
            rw [φ.eval_substVar A i hi₂ true τ, Bool.and_eq_true, decide_eq_true_eq] at hτ
            exact (huniq τ hτ.2) ▸ hτ.1
          · intro hbit
            exact ⟨σStar, by rw [φ.eval_substVar A i hi₂ true σStar, hbit, hσStar]; rfl⟩
      have hmem : assignToWord σStar ∈ cands := by
        rw [← hf_eq]
        refine List.mem_map.mpr ⟨pairWord w hist,
          List.mem_map.mpr ⟨hist, mem_allBitvecs_iff.mpr hhist_len, rfl⟩, ?_⟩
        dsimp only [finOut]; rw [hFinTrue]; dsimp only; exact hFinOut
      exact ⟨true, List.mem_map.mpr ⟨assignToWord σStar, hmem, hσStar⟩, rfl⟩
    · exact absurd hsat hunsat

/-! ## Section 4: Unified Relativizing Implication DAG Capstones -/

/-- **Complete Relativizing Forward Implication DAG (`bft97_six_hypotheses_implication_dag`):**
For every Boolean oracle `A`, all five edges and all transitive consequences of the
Buhrman–Fortnow–Torenvliet (1997) implication web hold unconditionally:
`H1^A → H2^A → H3^A → H4^A`, `H4^A → H5^A`, and `H4^A → H6^A`. -/
theorem bft97_six_hypotheses_implication_dag (A : Oracle) :
    (H1Oracle A → H2Oracle A) ∧
    (H2Oracle A → H3Oracle A) ∧
    (H3Oracle A → H4Oracle A) ∧
    (H4Oracle A → H5Oracle A) ∧
    (H4Oracle A → H6Oracle A) ∧
    (H1Oracle A → H5Oracle A ∧ H6Oracle A) ∧
    (H2Oracle A → H5Oracle A ∧ H6Oracle A) ∧
    (H3Oracle A → H5Oracle A ∧ H6Oracle A) := by
  have h12 := bft97_H1_implies_H2 A
  have h23 := bft97_H2_implies_H3 A
  have h34 := bft97_H3_implies_H4 A
  have h45 := bft97_H4_implies_H5 A
  have h46 := bft97_H4_implies_H6 A
  exact ⟨h12, h23, h34, h45, h46,
    fun h1 => ⟨h45 (h34 (h23 (h12 h1))), h46 (h34 (h23 (h12 h1)))⟩,
    fun h2 => ⟨h45 (h34 (h23 h2)), h46 (h34 (h23 h2))⟩,
    fun h3 => ⟨h45 (h34 h3), h46 (h34 h3)⟩⟩

/-- **Unrelativized Forward Implication DAG (`bft97_six_hypotheses_implication_dag_unrelativized`):**
Specialization of `bft97_six_hypotheses_implication_dag` at `emptyOracle`, establishing
`H1 → H2 → H3 → H4 → H5 ∧ H6` in the unrelativized setting. -/
theorem bft97_six_hypotheses_implication_dag_unrelativized :
    (H1 → H2) ∧ (H2 → H3) ∧ (H3 → H4) ∧ (H4 → H5) ∧ (H4 → H6) ∧
    (H1 → H5 ∧ H6) ∧ (H2 → H5 ∧ H6) ∧ (H3 → H5 ∧ H6) :=
  bft97_six_hypotheses_implication_dag emptyOracle

end PNP.BFT97ForwardImplicationDAGCore
