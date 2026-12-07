/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import PNP.KW98PHCollapseAndSharpnessTheorem

/-!
# Köbler–Watanabe (1998) Certified Circuit Learner & `PH = ZPP^{NP}` Collapse

Completes the zero-error `ZPP^{NP}` self-reducible circuit learner and proves the flagship
collapse theorem of Johannes Köbler and Osamu Watanabe (1998), *"New Collapse Consequences of
`NP` Having Small Circuits"*, *SIAM Journal on Computing* **27**(3):632–646
(`doi:10.1137/s0097539795296206`; preliminary version *22nd ICALP '95*, LNCS 944, pp. 196–207,
`doi:10.1007/3-540-60084-1_74`).

## Contents

1. **Section 1 (Certified Circuit Learner):** Layers D–F (`kw98ProbeScaleOracle`,
   `kw98RoundOracle`, `kw98LearnerProg`), zero-error preservation, adaptive `O(M)`-round
   counting and `(15/16)^R` hypothesis exhaustion, yielding `kw98_zppnp_finds_certified_circuit`
   and `kw98_zppnp_finds_certified_sat_circuit`.
2. **Section 2 (Flagship Theorem 1 — `NP ⊆ P/poly ⇒ PH = ZPP^{NP}`):** Composes the certified
   learner on `prefixSelfRedSpec` with a single `NP` oracle query to prove `Σ_2^P ⊆ ZPP^{NP}`
   (`kw98_sat_in_ppoly_implies_sigma2_in_zppnp`, `kw98_np_in_ppoly_implies_sigma2_in_zppnp`) and
   invokes `ph_collapse_from_sigma2_in_zppnp` for the full collapse
   (`kw98_sat_in_ppoly_implies_ph_eq_zppnp`, `kw98_np_in_ppoly_implies_ph_eq_zppnp`).
-/

namespace PNP.KW98

open Classical in
attribute [local instance] Classical.propDecidable

/-! ## Section 1: Certified Circuit Learner (Layers D–F) & Zero-Error Success Analysis -/

/-- Local `getD` reduction for in-bounds indices. -/
private theorem kw98p_getD_lt {α : Type} (l : List α) (d : α) {i : Nat} (hi : i < l.length) :
    l.getD i d = l[i]'hi := by
  simp [List.getD, hi]

/-- `slicePad (a ++ b) 0 len = a` whenever `a.length = len`. -/
private theorem slicePad_left_eq {a b : Word} {len : Nat} (ha : a.length = len) :
    slicePad (a ++ b) 0 len = a := by
  subst ha; exact slicePad_append_left a b

/-- `slicePad (a ++ (b ++ c)) off len = b` whenever `a.length = off` and `b.length = len`. -/
private theorem slicePad_midR {a b c : Word} {off len : Nat}
    (ha : a.length = off) (hb : b.length = len) :
    slicePad (a ++ (b ++ c)) off len = b := by
  apply List.ext_getElem
  · simp [hb]
  · intro i hi _
    have hi' : i < b.length := by simpa [hb] using hi
    simp only [slicePad, List.getElem_map, List.getElem_range]
    rw [kw98p_getD_lt _ _ (by simp [ha]; omega), List.getElem_append_right (by omega)]
    have hsub : off + i - a.length = i := by omega
    simp only [hsub, List.getElem_append_left hi']

/-- `slicePad (a ++ b ++ c) off len = b` whenever `a.length = off` and `b.length = len`. -/
private theorem slicePad_mid {a b c : Word} {off len : Nat}
    (ha : a.length = off) (hb : b.length = len) :
    slicePad (a ++ b ++ c) off len = b := by
  rw [List.append_assoc]; exact slicePad_midR ha hb

/-- Evaluates `(mkKW98Params spec S).SE.eval n = S.eval (spec.inLen.eval n)` explicitly without
forcing definitional unfolding of `PolyExpr.subst`. -/
private theorem mkKW98Params_SE_eval (spec : SelfRedSpec) (S : PolyBound) (n : Nat) :
    (mkKW98Params spec S).SE.eval n = S.eval (spec.inLen.eval n) := by
  simp [mkKW98Params, PolyExpr.eval_subst, PolyBound.eval_toPolyExpr]

/-- Sum of `k` copies of `a`. -/
private theorem sum_replicate_eq (k a : Nat) : (List.replicate k a).sum = k * a := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, ih, Nat.succ_mul, Nat.add_comm]

/-- Length of `ws.flatten` when every word in `ws` has fixed width `w`. -/
private theorem flatten_length_eq (ws : List Word) (w : Nat) (hW : ∀ u ∈ ws, u.length = w) :
    ws.flatten.length = ws.length * w := by
  rw [List.length_flatten]
  have hM : ws.map List.length = List.replicate ws.length w := by
    apply List.ext_getElem; · simp
    intro i hi _; simp only [List.getElem_map, List.getElem_replicate]
    exact hW _ (List.getElem_mem _)
  rw [hM, sum_replicate_eq]

/-- Extracts the `idx`-th fixed-width block from a flattened list of `eW`-bit words. -/
private theorem slicePad_flatten_at (ws : List Word) (eW : Nat) :
    ∀ (idx : Nat) (hi : idx < ws.length),
      (∀ u ∈ ws, u.length = eW) → slicePad ws.flatten (idx * eW) eW = ws[idx] := by
  induction ws with
  | nil => intro _ hi; simp at hi
  | cons w ws ih =>
    intro idx hi hW
    cases idx with
    | zero => simpa using slicePad_left_eq (hW w (List.mem_cons_self ..))
    | succ idx' =>
      simp only [List.flatten_cons, List.getElem_cons_succ]
      have h1 : (idx' + 1) * eW = eW + idx' * eW := by ring
      have hSl := slicePad_append_shift w ws.flatten (idx' * eW) eW
      rw [hW w (List.mem_cons_self ..)] at hSl
      rw [h1, hSl]
      exact ih idx' (by simpa using hi) (fun u hu => hW u (List.mem_cons_of_mem w hu))

/-- Splits a zero-padded word `slicePad [] 0 (a + b)` into two adjacent zero-padded words. -/
private theorem slicePad_nil_split (a b : Nat) :
    slicePad [] 0 (a + b) = slicePad [] 0 a ++ slicePad [] 0 b := by
  apply List.ext_getElem; · simp
  intro i hi _
  by_cases hlt : i < a
  · rw [List.getElem_append_left (by simp [hlt])]; simp [slicePad]
  · rw [List.getElem_append_right (by simp; omega)]; simp [slicePad]

/-- Leading bit of `slicePad w 0 (1 + k)` agrees with `w.headD false`. -/
private theorem headD_slicePad_zero (w : Word) (k : Nat) :
    (slicePad w 0 (1 + k)).headD false = w.headD false := by
  have hAt : (slicePad w 0 (1 + k)).getD 0 false = w.getD 0 false := by
    rw [kw98p_getD_lt _ _ (by simp)]; simp [slicePad]
  cases h1 : slicePad w 0 (1 + k) with
  | nil => simp [slicePad] at h1
  | cons b bs =>
    cases h2 : w with
    | nil => rw [h1, h2] at hAt; simpa using hAt
    | cons b2 bs2 => rw [h1, h2] at hAt; simpa using hAt

/-- `runRounds` preserves state length `L` whenever `step` always returns length `L`. -/
private theorem runRounds_len_eq {C : Type} (step : Word → C → Word) (L : Nat)
    (hStep : ∀ s c, (step s c).length = L) :
    ∀ (d : Nat) (g : Fin d → C) (s : Word), s.length = L → (runRounds step s g).length = L := by
  intro d; induction d with
  | zero => intro _ _ hs; exact hs
  | succ d ih => intro g s _; exact ih (fun i => g i.succ) _ (hStep s (g 0))

/-- Width of one labeled sample-table entry `[valid] ++ φ (N) ++ [b]`. -/
def kw98EntryW (P : KW98Params) : PolyExpr := P.NE.add (.const 2)

/-- Width of a counterexample triple `(φ*, child0 φ*, child1 φ*)` of labeled entries. -/
def kw98TripleW (P : KW98Params) : PolyExpr := PolyExpr.mul (.const 3) (kw98EntryW P)

/-- Width of the per-round new-entries buffer (`3 * K * (N + 2)`). -/
def kw98RoundEntriesW (P : KW98Params) : PolyExpr := P.KE.mul (kw98TripleW P)

/-- Width of the inner per-scale scan state
`[found] ++ bestMaj ++ kMask ++ kCur ++ newEntries`. -/
def kw98ScaleStW (P : KW98Params) : PolyExpr :=
  PolyExpr.add (.const 1)
    (.add (kw98MajW P) (.add P.KE (.add P.KE (kw98RoundEntriesW P))))

/-- Width of the outer per-round state `[found] ++ bestMaj ++ tab`. -/
def kw98RoundStW (P : KW98Params) : PolyExpr :=
  PolyExpr.add (.const 1) (.add (kw98MajW P) (kw98TabW P))

/-- Evaluates a Tag-2 (`kw98CertBadLang`) query on `zs ++ pm ++ pv`. -/
theorem kw98Oracle_tag2_eval (spec : SelfRedSpec) (S : PolyBound) (n : Nat) (zs pm pv : Word)
    (hzs : zs.length = (kw98MajW (mkKW98Params spec S)).eval n)
    (hpm : pm.length = (mkKW98Params spec S).NE.eval n)
    (hpv : pv.length = (mkKW98Params spec S).NE.eval n) :
    kw98Oracle spec S (slicePad ([false, true] ++
      slicePad (zs ++ (pm ++ pv)) 0 (n + (mkKW98Params spec S).qPadB.eval n)) 0
        (2 + (n + (mkKW98Params spec S).qPadB.eval n))) = true ↔
      ∃ φ : BinVec (spec.inLen.eval n),
        prefixAgree (spec.inLen.eval n) pm pv φ ∧
        violatesSelfRed spec S (mkKW98Params spec S).mE n zs φ = true := by
  let P := mkKW98Params spec S
  have hMaj : (kw98MajW P).eval n = P.tE.eval n * P.ME.eval n := rfl
  have hPB : P.tE.eval n * P.ME.eval n + 2 * P.NE.eval n ≤ P.qPadB.eval n := by
    have h := kw98_body_le_qPadB spec S n
    dsimp only [P]; omega
  set pay := zs ++ (pm ++ pv)
  have hL : ([false, true] ++ slicePad pay 0 (n + P.qPadB.eval n)).length =
      2 + (n + P.qPadB.eval n) := by simp; omega
  have hSelf := slicePad_self ([false, true] ++ slicePad pay 0 (n + P.qPadB.eval n))
  rw [hL] at hSelf; rw [hSelf]
  have hEv := kw98Oracle_tag_eval spec S n false true pay
  dsimp only [kw98QueryBodyLen] at hEv; rw [hEv]
  have hBodyL : (slicePad pay 0 (n + P.qPadB.eval n)).length = n + P.qPadB.eval n :=
    slicePad_length ..
  have hsp : findSplit P.qPadB (slicePad pay 0 (n + P.qPadB.eval n)).length = some n :=
    (findSplit_eq_some_iff P.qPadB _ n).mpr hBodyL.symm
  have hPB' : P.tE.eval n * P.ME.eval n + 2 * P.NE.eval n ≤ n + P.qPadB.eval n := by omega
  have hS1 : slicePad (slicePad pay 0 (n + P.qPadB.eval n)) 0 (P.tE.eval n * P.ME.eval n) = zs := by
    rw [kw98_slice_of_pad (n + P.qPadB.eval n) pay _ _ (by omega)]
    exact slicePad_left_eq hzs
  have hS2 : slicePad (slicePad pay 0 (n + P.qPadB.eval n))
      (P.tE.eval n * P.ME.eval n) (P.NE.eval n) = pm := by
    rw [kw98_slice_of_pad (n + P.qPadB.eval n) pay _ _ (by omega)]
    exact slicePad_midR hzs hpm
  have hS3 : slicePad (slicePad pay 0 (n + P.qPadB.eval n))
      (P.tE.eval n * P.ME.eval n + P.NE.eval n) (P.NE.eval n) = pv := by
    rw [kw98_slice_of_pad (n + P.qPadB.eval n) pay _ _ (by omega)]
    have h1 : (zs ++ pm).length = P.tE.eval n * P.ME.eval n + P.NE.eval n := by
      rw [List.length_append, hzs, hpm, hMaj]
    have hre : pay = (zs ++ pm) ++ pv := by simp [pay, List.append_assoc]
    rw [hre]
    have hR := slicePad_append_right (zs ++ pm) pv
    rw [h1, hpv] at hR; exact hR
  simp only [kw98CertBadLang]
  rw [show findSplit (mkKW98Params spec S).qPadB (slicePad pay 0 (n + P.qPadB.eval n)).length =
    some n from hsp]
  simp only [decide_eq_true_eq]
  change (∃ φ : BinVec (spec.inLen.eval n),
    prefixAgree (spec.inLen.eval n)
      (slicePad (slicePad pay 0 (n + P.qPadB.eval n)) (P.tE.eval n * P.ME.eval n) (P.NE.eval n))
      (slicePad (slicePad pay 0 (n + P.qPadB.eval n))
        (P.tE.eval n * P.ME.eval n + P.NE.eval n) (P.NE.eval n)) φ ∧
    violatesSelfRed spec S P.mE n
      (slicePad (slicePad pay 0 (n + P.qPadB.eval n)) 0 (P.tE.eval n * P.ME.eval n)) φ = true) ↔ _
  rw [hS1, hS2, hS3]

/-- Evaluates a Tag-3 (`kw98LangQuery`) query on a `P.NE.eval n`-bit word `φ`. -/
theorem kw98Oracle_tag3_eval (spec : SelfRedSpec) (S : PolyBound) (n : Nat) (φ : Word)
    (hφ : φ.length = (mkKW98Params spec S).NE.eval n) :
    kw98Oracle spec S (slicePad ([true, true] ++
      slicePad φ 0 (n + (mkKW98Params spec S).qPadB.eval n)) 0
        (2 + (n + (mkKW98Params spec S).qPadB.eval n))) = spec.lang φ := by
  let P := mkKW98Params spec S
  have hPB : P.NE.eval n ≤ n + P.qPadB.eval n := by
    have h := kw98_body_le_qPadB spec S n
    dsimp only [P]; omega
  have hL : ([true, true] ++ slicePad φ 0 (n + P.qPadB.eval n)).length =
      2 + (n + P.qPadB.eval n) := by simp; omega
  have hSelf := slicePad_self ([true, true] ++ slicePad φ 0 (n + P.qPadB.eval n))
  rw [hL] at hSelf; rw [hSelf]
  have hEv := kw98Oracle_tag_eval spec S n true true φ
  dsimp only [kw98QueryBodyLen] at hEv; rw [hEv]
  have hBodyL : (slicePad φ 0 (n + P.qPadB.eval n)).length = n + P.qPadB.eval n :=
    slicePad_length ..
  have hsp : findSplit P.qPadB (slicePad φ 0 (n + P.qPadB.eval n)).length = some n :=
    (findSplit_eq_some_iff P.qPadB _ n).mpr hBodyL.symm
  have hS1 : slicePad (slicePad φ 0 (n + P.qPadB.eval n)) 0 (P.NE.eval n) = φ := by
    rw [kw98_slice_of_pad (n + P.qPadB.eval n) φ _ _ (by omega)]
    have hS := slicePad_self φ; rw [hφ] at hS; exact hS
  simp only [kw98LangQuery]
  rw [show findSplit (mkKW98Params spec S).qPadB (slicePad φ 0 (n + P.qPadB.eval n)).length =
    some n from hsp]
  change spec.lang (slicePad (slicePad φ 0 (n + P.qPadB.eval n)) 0 (P.NE.eval n)) = _
  rw [hS1]

/-- Disjunctive self-reducibility counterexample lemma: if `violatesSelfRed` holds at `φ`, then at
least one of `{φ, child0 φ, child1 φ}` is misclassified by `decodeMajEval`. -/
theorem violatesSelfRed_implies_triple_disagree (spec : SelfRedSpec) (S : PolyBound)
    (mE : PolyExpr) (n : Nat) (zs : Word) (φ : BinVec (spec.inLen.eval n))
    (hV : violatesSelfRed spec S mE n zs φ = true) :
    let N := spec.inLen.eval n
    let f := decodeMajEval N (S.eval N) (mE.eval n) zs
    let φ0 := wordToBinVec N (spec.child0Prog.eval n (List.ofFn φ))
    let φ1 := wordToBinVec N (spec.child1Prog.eval n (List.ofFn φ))
    f φ ≠ spec.lang (List.ofFn φ) ∨
    f φ0 ≠ spec.lang (List.ofFn φ0) ∨
    f φ1 ≠ spec.lang (List.ofFn φ1) := by
  intro N f φ0 φ1
  simp only [violatesSelfRed] at hV
  cases hb : spec.isBaseProg.acceptsAt n (List.ofFn φ)
  · simp only [hb, Bool.false_eq_true, ↓reduceIte, bne_iff_ne] at hV
    have hStep := (spec.step_spec n (List.ofFn φ) List.length_ofFn hb).1
    have hC0L := spec.child0_length n (List.ofFn φ) List.length_ofFn
    have hC1L := spec.child1_length n (List.ofFn φ) List.length_ofFn
    have hL0 : List.ofFn φ0 = spec.child0Prog.eval n (List.ofFn φ) :=
      list_ofFn_wordToBinVec_eq hC0L
    have hL1 : List.ofFn φ1 = spec.child1Prog.eval n (List.ofFn φ) :=
      list_ofFn_wordToBinVec_eq hC1L
    by_contra hAll
    push Not at hAll
    obtain ⟨hA, hB, hC⟩ := hAll
    apply hV
    change f φ = (f φ0 || f φ1)
    rw [hA, hB, hC, hL0, hL1, ← hStep]
  · simp only [hb, ↓reduceIte, bne_iff_ne] at hV
    left
    have hBase := spec.base_spec n (List.ofFn φ) List.length_ofFn hb
    change f φ ≠ spec.lang (List.ofFn φ)
    rw [← hBase]; exact hV

/-- **Layer D (`kw98ProbeScaleOracle`):** On `tab (tabW) ++ ρ_tuple (tupleW) ++ st (scaleStW)`,
draws `t` isolated circuit samples at the current scale `kMask`, certifies their majority via
Tag 2 (setting `found := true, bestMaj := zs` unconditionally on certification), recovers a
self-reducibility counterexample `φ*` via `prefixSearchOracle`, queries `spec.lang` on
`{φ*, child0 φ*, child1 φ*}` via Tag 3, and pushes the 3 labeled entries into `newEntries`. -/
def kw98ProbeScaleOracle (spec : SelfRedSpec) (S : PolyBound) : OracleProg :=
  let P := mkKW98Params spec S
  let tabW := kw98TabW P
  let tupW := kw98TupleW P
  let majW := kw98MajW P
  let rEntW := kw98RoundEntriesW P
  let stW := kw98ScaleStW P
  let qBodyW := kw98QueryBodyLenExpr P
  let qLen := kw98QueryLenExpr P
  let in0 := PolyExpr.add tabW (.add tupW stW)
  let mkTag (b0 b1 : Bool) (pay : PolyProg) : PolyProg :=
    .concat (.constBits [b0, b1]) (.comp pay (.slice (.const 0) qBodyW))
  -- Offsets inside `in0 = tab ++ ρ_tuple ++ ([found] ++ bestMaj ++ kMask ++ kCur ++ newEntries)`:
  let oFound := PolyExpr.add tabW tupW
  let oBest := PolyExpr.add oFound (.const 1)
  let oKm := PolyExpr.add oBest majW
  let oCur := PolyExpr.add oKm P.KE
  let oNew := PolyExpr.add oCur P.KE
  let tabE := PolyProg.slice (.const 0) tabW
  let ρE := PolyProg.slice tabW tupW
  let foundE := PolyProg.slice oFound (.const 1)
  let bestE := PolyProg.slice oBest majW
  let kmE := PolyProg.slice oKm P.KE
  let curE := PolyProg.slice oCur P.KE
  let newE := PolyProg.slice oNew rEntW
  -- Stage 1: run `kw98SampleTupleOracle` -> outputs `tup = [allHit] ++ zs` (`1 + majW`).
  let tupInit : PolyProg :=
    .concat (.constBits [true]) (.comp (.constBits []) (.slice (.const 0) majW))
  let m1 := (kw98SampleTupleOracle spec S).mapInput
    (.concat (.concat tabE kmE) (.concat ρE tupInit)) in0
  let in1 := PolyExpr.add in0 (.add (.const 1) majW)
  let zsE := PolyProg.slice (.add in0 (.const 1)) majW
  -- Stage 2: Tag-2 certification check on `zs ++ 0^N ++ 0^N` -> `[hasBad]` (`1`).
  let z2N := PolyProg.comp (.constBits []) (.slice (.const 0) (.mul (.const 2) P.NE))
  let m2 := OracleProg.singleQuery in1 qLen (mkTag false true (.concat zsE z2N))
    (.slice in1 (.const 1))
  let in2 := PolyExpr.add in1 (.const 1)
  let hasBadE := PolyProg.slice in1 (.const 1)
  -- Stage 3: `prefixSearchOracle` on Tag 2 with `zs` -> `φ*` (`N`).
  let pmS := PolyProg.slice majW P.NE
  let pvS := PolyProg.slice (.add majW P.NE) P.NE
  let m3Core := prefixSearchOracle majW qLen P.NE
    (mkTag false true (.concat (.slice (.const 0) majW) (.concat pmS pvS)))
  let m3 := m3Core.mapInput zsE in2
  let in3 := PolyExpr.add in2 P.NE
  let phiE := PolyProg.slice in2 P.NE
  let c0E := PolyProg.comp phiE spec.child0Prog
  let c1E := PolyProg.comp phiE spec.child1Prog
  -- Stage 4a/4b/4c: 3× Tag-3 queries on `φ*`, `child0 φ*`, `child1 φ*` -> `[b*]`, `[b0]`, `[b1]`.
  let m4a := OracleProg.singleQuery in3 qLen (mkTag true true phiE) (.slice in3 (.const 1))
  let in4 := PolyExpr.add in3 (.const 1)
  let bStarE := PolyProg.slice in3 (.const 1)
  let m4b := OracleProg.singleQuery in4 qLen (mkTag true true c0E) (.slice in4 (.const 1))
  let in5 := PolyExpr.add in4 (.const 1)
  let b0E := PolyProg.slice in4 (.const 1)
  let m4c := OracleProg.singleQuery in5 qLen (mkTag true true c1E) (.slice in5 (.const 1))
  let b1E := PolyProg.slice in5 (.const 1)
  -- Stage 5: pure state update (`found'`, `bestMaj'`, `kMask'`, `kCur'`, `newEntries'`).
  let goodNow := PolyProg.bitNot hasBadE
  let found' := PolyProg.bitOr foundE goodNow
  let best' := PolyProg.mux foundE bestE (.mux goodNow zsE bestE)
  let km' := PolyProg.bitOr kmE curE
  let cur' := PolyProg.comp (.concat (.constBits [false]) curE) (.slice (.const 0) P.KE)
  let ent (p b : PolyProg) : PolyProg := .concat (.constBits [true]) (.concat p b)
  let trip := PolyProg.concat (ent phiE bStarE) (.concat (ent c0E b0E) (ent c1E b1E))
  let new' := PolyProg.comp (.concat newE trip) (.slice (kw98TripleW P) rEntW)
  let m5 := OracleProg.pure qLen
    (.concat found' (.concat best' (.concat km' (.concat cur' new'))))
  OracleProg.seq in0 (.add (.const 1) majW) m1
    (OracleProg.seq in1 (.const 1) m2
      (OracleProg.seq in2 P.NE m3
        (OracleProg.seq in3 (.const 1) m4a
          (OracleProg.seq in4 (.const 1) m4b
            (OracleProg.seq in5 (.const 1) m4c m5)))))

/-- Valid sample-table invariant: `tab` holds `(maxS - used)` zero-padded inactive slots followed
by `used` active entries `[true] ++ φ ++ [spec.lang φ]` of length `N + 2`. -/
def ValidTable (spec : SelfRedSpec) (n maxS used : Nat) (tab : Word) : Prop :=
  let N := spec.inLen.eval n
  let eW := N + 2
  used ≤ maxS ∧
  ∃ entries : List Word, entries.length = used ∧
    (∀ e ∈ entries, e.length = eW ∧ e.getD 0 false = true ∧
      e.getD (N + 1) false = spec.lang (slicePad e 1 N)) ∧
    tab = slicePad [] 0 ((maxS - used) * eW) ++ entries.flatten

/-- Helper: length of a `ValidTable` is `maxS * (N + 2)`. -/
theorem ValidTable.length_eq {spec : SelfRedSpec} {n maxS used : Nat} {tab : Word}
    (h : ValidTable spec n maxS used tab) :
    tab.length = maxS * (spec.inLen.eval n + 2) := by
  rcases h with ⟨hle, entries, hLen, hMem, rfl⟩
  have hFlatL := flatten_length_eq entries (spec.inLen.eval n + 2) (fun u hu => (hMem u hu).1)
  simp only [List.length_append, slicePad_length, hFlatL, hLen]
  rw [← Nat.add_mul, Nat.sub_add_cancel hle]

/-- Empty zero-padded table satisfies `ValidTable spec n maxS 0`. -/
theorem validTable_zero (spec : SelfRedSpec) (n maxS : Nat) :
    ValidTable spec n maxS 0 (slicePad [] 0 (maxS * (spec.inLen.eval n + 2))) :=
  ⟨Nat.zero_le _, [], rfl, by simp, by simp⟩

/-- Any well-formed circuit `c` of size `≤ Sn` computing `spec.lang` on `N`-bit inputs is
consistent with every `ValidTable`. -/
theorem encodeCircuit_tableConsistent (spec : SelfRedSpec) (n Sn maxS used : Nat) (tab : Word)
    (hTab : ValidTable spec n maxS used tab) (c : Circuit (spec.inLen.eval n))
    (hWf : c.WellFormed) (hSz : c.size ≤ Sn)
    (hEv : ∀ x : BinVec (spec.inLen.eval n), c.eval x = spec.lang (List.ofFn x)) :
    tableConsistent (spec.inLen.eval n) Sn maxS tab
      (encodeCircuit (spec.inLen.eval n) Sn c) := by
  let N := spec.inLen.eval n
  let eW := N + 2
  rcases hTab with ⟨hle, entries, hLen, hMem, rfl⟩
  intro i
  dsimp only
  intro hi
  by_cases hLeft : i.1 < maxS - used
  · have hZero : (slicePad (slicePad [] 0 ((maxS - used) * eW) ++ entries.flatten)
        (i.1 * eW) eW).getD 0 false = false := by
      have hB : i.1 * eW < (maxS - used) * eW := Nat.mul_lt_mul_of_pos_right hLeft (by omega)
      rw [kw98p_getD_lt _ _ (by simp [eW])]
      simp only [slicePad, List.getElem_map, List.getElem_range, Nat.add_zero]
      rw [kw98p_getD_lt _ _ (by simp; omega), List.getElem_append_left (by simp [hB])]
      simp
    rw [hZero] at hi; cases hi
  · have hIdx : i.1 - (maxS - used) < entries.length := by omega
    have hOff : i.1 * eW = (maxS - used) * eW + (i.1 - (maxS - used)) * eW := by
      rw [← Nat.add_mul, Nat.add_sub_of_le (by omega)]
    have hSl := slicePad_append_shift (slicePad [] 0 ((maxS - used) * eW)) entries.flatten
      ((i.1 - (maxS - used)) * eW) eW
    rw [slicePad_length] at hSl
    rw [hOff, hSl, slicePad_flatten_at entries eW (i.1 - (maxS - used)) hIdx (fun w hw => (hMem w hw).1)]
    have hEnt := hMem entries[i.1 - (maxS - used)] (List.getElem_mem _)
    rw [encodeCircuit_eval N Sn c hWf hSz, hEv, list_ofFn_wordToBinVec_eq (slicePad_length ..),
      ← hEnt.2.2]

/-- FIFO pushing `d` valid entries into a `ValidTable` (with `used + d ≤ maxS`) preserves
`ValidTable`, shrinks the consistent set `H`, and forces consistency on every new entry. -/
theorem validTable_push_entries (spec : SelfRedSpec) (n Sn maxS used : Nat) (tab : Word)
    (newEntries : List Word) (hTab : ValidTable spec n maxS used tab)
    (hCap : used + newEntries.length ≤ maxS)
    (hNew : ∀ e ∈ newEntries, e.length = spec.inLen.eval n + 2 ∧ e.getD 0 false = true ∧
      e.getD (spec.inLen.eval n + 1) false = spec.lang (slicePad e 1 (spec.inLen.eval n))) :
    let N := spec.inLen.eval n
    let eW := N + 2
    let tab' := slicePad (tab ++ newEntries.flatten) (newEntries.length * eW) (maxS * eW)
    ValidTable spec n maxS (used + newEntries.length) tab' ∧
    (∀ z, tableConsistent N Sn maxS tab' z → tableConsistent N Sn maxS tab z) ∧
    (∀ e ∈ newEntries, ∀ z, tableConsistent N Sn maxS tab' z →
      decodeCircuitEval N Sn z (wordToBinVec N (slicePad e 1 N)) =
        spec.lang (slicePad e 1 N)) := by
  intro N eW tab'
  rcases hTab with ⟨hle, entries, hLen, hMem, hTabEq⟩
  have hTab'Eq : tab' = slicePad [] 0 ((maxS - (used + newEntries.length)) * eW) ++
      (entries ++ newEntries).flatten := by
    have hSplitZ : slicePad [] 0 ((maxS - used) * eW) =
        slicePad [] 0 (newEntries.length * eW) ++
          slicePad [] 0 ((maxS - (used + newEntries.length)) * eW) := by
      rw [show (maxS - used) * eW = newEntries.length * eW + (maxS - (used + newEntries.length)) * eW by
        rw [← Nat.add_mul]; congr 1; omega]
      exact slicePad_nil_split ..
    have hRhsL : (slicePad [] 0 ((maxS - (used + newEntries.length)) * eW) ++
        (entries ++ newEntries).flatten).length = maxS * eW := by
      have hF1 := flatten_length_eq (entries ++ newEntries) eW (fun w hw => by
        rcases List.mem_append.mp hw with h1 | h2
        · exact (hMem w h1).1
        · exact (hNew w h2).1)
      simp only [List.length_append, slicePad_length, hF1, hLen]
      rw [← Nat.add_mul, Nat.sub_add_cancel hCap]
    have hRe : tab ++ newEntries.flatten =
        slicePad [] 0 (newEntries.length * eW) ++
          (slicePad [] 0 ((maxS - (used + newEntries.length)) * eW) ++
            (entries ++ newEntries).flatten) := by
      rw [hTabEq, hSplitZ]; simp [List.append_assoc, List.flatten_append]
    dsimp only [tab']
    rw [hRe]
    have hR := slicePad_append_right (slicePad [] 0 (newEntries.length * eW))
      (slicePad [] 0 ((maxS - (used + newEntries.length)) * eW) ++ (entries ++ newEntries).flatten)
    rw [slicePad_length, hRhsL] at hR; exact hR
  have hAllValid : ∀ e ∈ entries ++ newEntries,
      e.length = eW ∧ e.getD 0 false = true ∧ e.getD (N + 1) false = spec.lang (slicePad e 1 N) := by
    intro e he
    rcases List.mem_append.mp he with h1 | h2
    · exact hMem e h1
    · exact hNew e h2
  refine ⟨⟨hCap, entries ++ newEntries, by simp [hLen], hAllValid, hTab'Eq⟩, ?_, ?_⟩
  · intro z hz i
    dsimp only
    intro hi
    by_cases hLeft : i.1 < maxS - used
    · have hZero : (slicePad tab (i.1 * eW) eW).getD 0 false = false := by
        have hB : i.1 * eW < (maxS - used) * eW := Nat.mul_lt_mul_of_pos_right hLeft (by omega)
        have hAppB : i.1 * eW < (slicePad [] 0 ((maxS - used) * eW) ++ entries.flatten).length := by
          simp only [List.length_append, slicePad_length]; omega
        have hAt0 : (slicePad tab (i.1 * eW) eW).getD 0 false = tab.getD (i.1 * eW) false := by
          rw [kw98p_getD_lt _ _ (by simp [eW])]; simp [slicePad]
        rw [hAt0, hTabEq, kw98p_getD_lt _ _ hAppB, List.getElem_append_left (by simp [hB])]
        simp [slicePad]
      rw [hZero] at hi; cases hi
    · let idx := i.1 - (maxS - used)
      have hIdx : idx < entries.length := by omega
      have hOff : i.1 * eW = (maxS - used) * eW + idx * eW := by
        rw [← Nat.add_mul]; congr 1; omega
      have hSl := slicePad_append_shift (slicePad [] 0 ((maxS - used) * eW)) entries.flatten
        (idx * eW) eW
      rw [slicePad_length] at hSl
      have hEntOld : slicePad tab (i.1 * eW) eW = entries[idx] := by
        rw [hTabEq, hOff, hSl, slicePad_flatten_at entries eW idx hIdx (fun w hw => (hMem w hw).1)]
      let i' : Fin maxS := ⟨maxS - (used + newEntries.length) + idx, by omega⟩
      have hOff' : i'.1 * eW = (maxS - (used + newEntries.length)) * eW + idx * eW := by
        simp only [i', Nat.add_mul]
      have hSl' := slicePad_append_shift
        (slicePad [] 0 ((maxS - (used + newEntries.length)) * eW))
        (entries ++ newEntries).flatten (idx * eW) eW
      rw [slicePad_length] at hSl'
      have hEntNew : slicePad tab' (i'.1 * eW) eW = entries[idx] := by
        rw [hTab'Eq, hOff', hSl',
          slicePad_flatten_at (entries ++ newEntries) eW idx (by simp; omega) (fun w hw => (hAllValid w hw).1),
          List.getElem_append_left hIdx]
      have hz' := hz i' (by rw [hEntNew, ← hEntOld]; exact hi)
      rwa [hEntNew, ← hEntOld] at hz'
  · intro e he z hz
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
    let idx := entries.length + j
    let i' : Fin maxS := ⟨maxS - (used + newEntries.length) + idx, by omega⟩
    have hOff' : i'.1 * eW = (maxS - (used + newEntries.length)) * eW + idx * eW := by
      simp only [i', Nat.add_mul]
    have hSl' := slicePad_append_shift
      (slicePad [] 0 ((maxS - (used + newEntries.length)) * eW))
      (entries ++ newEntries).flatten (idx * eW) eW
    rw [slicePad_length] at hSl'
    have hEntNew : slicePad tab' (i'.1 * eW) eW = newEntries[j] := by
      rw [hTab'Eq, hOff', hSl',
        slicePad_flatten_at (entries ++ newEntries) eW idx (by simp; omega) (fun w hw => (hAllValid w hw).1),
        List.getElem_append_right (by omega)]
      simp [idx]
    have hV := hNew newEntries[j] (List.getElem_mem _)
    have hz' := hz i' (by rw [hEntNew]; exact hV.2.1)
    rw [hEntNew, hV.2.2] at hz'
    exact hz'

/-- Exact semantics of `kw98ProbeScaleOracle` at scale `k` (`1 ≤ k ≤ K = M + 1`) on frozen table
`tab`: preserves zero error, advances `kMask`/`kCur` from `k` to `k + 1`, appends 3 valid entries
to `newEntries`, and when `found' = false` and all `t` samples hit `hs`, guarantees that one of
the 3 appended entries disagrees with `decodeMajEval` on the sampled tuple. -/
theorem kw98ProbeScaleOracle_eval (spec : SelfRedSpec) (S : PolyBound) (n k : Nat)
    (tab : Word)
    (F : Fin ((mkKW98Params spec S).tE.eval n) → Fin ((mkKW98Params spec S).qTriesE.eval n) →
      BinVec ((kw98HashW (mkKW98Params spec S)).eval n))
    (found : Bool) (bestMaj kMask kCur newEntries : Word)
    (_hk1 : 1 ≤ k) (hk : k ≤ (mkKW98Params spec S).KE.eval n)
    (htab : tab.length = (kw98TabW (mkKW98Params spec S)).eval n)
    (hbest : bestMaj.length = (kw98MajW (mkKW98Params spec S)).eval n)
    (hkm : kMask.length = (mkKW98Params spec S).KE.eval n)
    (hcur : kCur.length = (mkKW98Params spec S).KE.eval n)
    (hnew : newEntries.length = (kw98RoundEntriesW (mkKW98Params spec S)).eval n)
    (hMask : ∀ r < (mkKW98Params spec S).KE.eval n, kMask.getD r false = decide (r < k))
    (hCurAt : ∀ r < (mkKW98Params spec S).KE.eval n, kCur.getD r false = decide (r = k)) :
    let P := mkKW98Params spec S
    let N := P.NE.eval n
    let Sn := P.SE.eval n
    let M := circuitCodeLen N Sn
    let eW := N + 2
    let H : Finset (BinVec M) :=
      Finset.univ.filter fun z => tableConsistent N Sn (P.maxSE.eval n) tab z
    let U : Finset (HashSpec M k) := Finset.univ.filter fun h => HasUniqueHit h H
    let ρ := List.ofFn ((chunkEquiv (P.tE.eval n) ((kw98SampleW P).eval n)).symm fun i =>
      (chunkEquiv (P.qTriesE.eval n) ((kw98HashW P).eval n)).symm (F i))
    let st := [found] ++ bestMaj ++ kMask ++ kCur ++ newEntries
    let out := (kw98ProbeScaleOracle spec S).eval (kw98Oracle spec S) n (tab ++ ρ ++ st)
    ∃ (found' : Bool) (best' kMask' kCur' : Word) (eStar e0 e1 : Word),
      out = [found'] ++ best' ++ kMask' ++ kCur' ++
        slicePad (newEntries ++ (eStar ++ (e0 ++ e1))) (3 * eW) ((kw98RoundEntriesW P).eval n) ∧
      best'.length = (kw98MajW P).eval n ∧
      kMask'.length = P.KE.eval n ∧
      kCur'.length = P.KE.eval n ∧
      (∀ r < P.KE.eval n, kMask'.getD r false = decide (r < k + 1)) ∧
      (∀ r < P.KE.eval n, kCur'.getD r false = decide (r = k + 1)) ∧
      (found = true → found' = true ∧ best' = bestMaj) ∧
      ((found = true → spec.Consistent n (decodeMajEval N Sn (P.mE.eval n) bestMaj)) →
        (found' = true → spec.Consistent n (decodeMajEval N Sn (P.mE.eval n) best'))) ∧
      (∀ e ∈ [eStar, e0, e1], e.length = eW ∧ e.getD 0 false = true ∧
        e.getD (N + 1) false = spec.lang (slicePad e 1 N)) ∧
      (found' = false → ∀ hs : Fin (P.tE.eval n) → HashSpec M k,
        (∀ i, firstHit U (fun j => unpackHashSpec M k (List.ofFn (F i j))) = some (hs i)) →
        ∃ (zs : Fin (P.tE.eval n) → BinVec M),
          (∀ i, Isolates (hs i) H (zs i)) ∧
          ∃ e ∈ [eStar, e0, e1],
            majBool (fun i : Fin (2 * P.mE.eval n + 1) =>
              decodeCircuitEval N Sn (zs i) (wordToBinVec N (slicePad e 1 N))) ≠
              spec.lang (slicePad e 1 N)) := by
  intro P N Sn M eW H U ρ st
  let tabW := kw98TabW P
  let tupW := kw98TupleW P
  let majW := kw98MajW P
  let rEntW := kw98RoundEntriesW P
  let stW := kw98ScaleStW P
  let qBodyW := kw98QueryBodyLenExpr P
  let qLen := kw98QueryLenExpr P
  let in0 := PolyExpr.add tabW (.add tupW stW)
  let mkTag (b0 b1 : Bool) (pay : PolyProg) : PolyProg :=
    .concat (.constBits [b0, b1]) (.comp pay (.slice (.const 0) qBodyW))
  let oFound := PolyExpr.add tabW tupW
  let oBest := PolyExpr.add oFound (.const 1)
  let oKm := PolyExpr.add oBest majW
  let oCur := PolyExpr.add oKm P.KE
  let oNew := PolyExpr.add oCur P.KE
  let tabE := PolyProg.slice (.const 0) tabW
  let ρE := PolyProg.slice tabW tupW
  let foundE := PolyProg.slice oFound (.const 1)
  let bestE := PolyProg.slice oBest majW
  let kmE := PolyProg.slice oKm P.KE
  let curE := PolyProg.slice oCur P.KE
  let newE := PolyProg.slice oNew rEntW
  let tupInit : PolyProg :=
    .concat (.constBits [true]) (.comp (.constBits []) (.slice (.const 0) majW))
  let m1 := (kw98SampleTupleOracle spec S).mapInput
    (.concat (.concat tabE kmE) (.concat ρE tupInit)) in0
  let in1 := PolyExpr.add in0 (.add (.const 1) majW)
  let zsE := PolyProg.slice (.add in0 (.const 1)) majW
  let z2N := PolyProg.comp (.constBits []) (.slice (.const 0) (.mul (.const 2) P.NE))
  let m2 := OracleProg.singleQuery in1 qLen (mkTag false true (.concat zsE z2N))
    (.slice in1 (.const 1))
  let in2 := PolyExpr.add in1 (.const 1)
  let hasBadE := PolyProg.slice in1 (.const 1)
  let pmS := PolyProg.slice majW P.NE
  let pvS := PolyProg.slice (.add majW P.NE) P.NE
  let m3Core := prefixSearchOracle majW qLen P.NE
    (mkTag false true (.concat (.slice (.const 0) majW) (.concat pmS pvS)))
  let m3 := m3Core.mapInput zsE in2
  let in3 := PolyExpr.add in2 P.NE
  let phiE := PolyProg.slice in2 P.NE
  let c0E := PolyProg.comp phiE spec.child0Prog
  let c1E := PolyProg.comp phiE spec.child1Prog
  let m4a := OracleProg.singleQuery in3 qLen (mkTag true true phiE) (.slice in3 (.const 1))
  let in4 := PolyExpr.add in3 (.const 1)
  let bStarE := PolyProg.slice in3 (.const 1)
  let m4b := OracleProg.singleQuery in4 qLen (mkTag true true c0E) (.slice in4 (.const 1))
  let in5 := PolyExpr.add in4 (.const 1)
  let b0E := PolyProg.slice in4 (.const 1)
  let m4c := OracleProg.singleQuery in5 qLen (mkTag true true c1E) (.slice in5 (.const 1))
  let b1E := PolyProg.slice in5 (.const 1)
  let goodNow := PolyProg.bitNot hasBadE
  let foundP := PolyProg.bitOr foundE goodNow
  let bestP := PolyProg.mux foundE bestE (.mux goodNow zsE bestE)
  let kmP := PolyProg.bitOr kmE curE
  let curP := PolyProg.comp (.concat (.constBits [false]) curE) (.slice (.const 0) P.KE)
  let ent (p b : PolyProg) : PolyProg := .concat (.constBits [true]) (.concat p b)
  let trip := PolyProg.concat (ent phiE bStarE) (.concat (ent c0E b0E) (ent c1E b1E))
  let newP := PolyProg.comp (.concat newE trip) (.slice (kw98TripleW P) rEntW)
  let m5 := OracleProg.pure qLen
    (.concat foundP (.concat bestP (.concat kmP (.concat curP newP))))
  let x0 := tab ++ ρ ++ st
  have htab' : tab.length = tabW.eval n := htab
  have hρL : ρ.length = tupW.eval n := List.length_ofFn
  have hbest' : bestMaj.length = majW.eval n := hbest
  have hkm' : kMask.length = P.KE.eval n := hkm
  have hcur' : kCur.length = P.KE.eval n := hcur
  have hnew' : newEntries.length = rEntW.eval n := hnew
  have hstL : st.length = stW.eval n := by
    simp only [st, stW, kw98ScaleStW, PolyExpr.eval, List.length_append, List.length_singleton]
    rw [hbest', hkm', hcur', hnew']; dsimp only [majW, rEntW]; omega
  have hx0L : x0.length = in0.eval n := by
    simp only [x0, in0, PolyExpr.eval, List.length_append]; rw [htab', hρL, hstL]; omega
  -- Helper slicing `x0 ++ tail`:
  have hX0Sub : ∀ tail : Word,
      slicePad (x0 ++ tail) 0 (tabW.eval n) = tab ∧
      slicePad (x0 ++ tail) (tabW.eval n) (tupW.eval n) = ρ ∧
      slicePad (x0 ++ tail) (oFound.eval n) 1 = [found] ∧
      slicePad (x0 ++ tail) (oBest.eval n) (majW.eval n) = bestMaj ∧
      slicePad (x0 ++ tail) (oKm.eval n) (P.KE.eval n) = kMask ∧
      slicePad (x0 ++ tail) (oCur.eval n) (P.KE.eval n) = kCur ∧
      slicePad (x0 ++ tail) (oNew.eval n) (rEntW.eval n) = newEntries := by
    intro tail
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hre : x0 ++ tail = tab ++ (ρ ++ st ++ tail) := by simp [x0, List.append_assoc]
      rw [hre]; exact slicePad_left_eq htab'
    · have hre : x0 ++ tail = tab ++ (ρ ++ (st ++ tail)) := by simp [x0, List.append_assoc]
      rw [hre]; exact slicePad_midR htab' hρL
    · have h1 : (tab ++ ρ).length = oFound.eval n := by simp [oFound, PolyExpr.eval, htab', hρL]
      have hre : x0 ++ tail = (tab ++ ρ) ++ ([found] ++ (bestMaj ++ kMask ++ kCur ++ newEntries ++ tail)) := by
        simp [x0, st, List.append_assoc]
      rw [hre]; exact slicePad_midR h1 rfl
    · have h1 : (tab ++ ρ ++ [found]).length = oBest.eval n := by
        simp [oBest, oFound, PolyExpr.eval, htab', hρL]; omega
      have hre : x0 ++ tail = (tab ++ ρ ++ [found]) ++ (bestMaj ++ (kMask ++ kCur ++ newEntries ++ tail)) := by
        simp [x0, st, List.append_assoc]
      rw [hre]; exact slicePad_midR h1 hbest'
    · have h1 : (tab ++ ρ ++ [found] ++ bestMaj).length = oKm.eval n := by
        simp [oKm, oBest, oFound, PolyExpr.eval, htab', hρL, hbest']; omega
      have hre : x0 ++ tail = (tab ++ ρ ++ [found] ++ bestMaj) ++ (kMask ++ (kCur ++ newEntries ++ tail)) := by
        simp [x0, st, List.append_assoc]
      rw [hre]; exact slicePad_midR h1 hkm'
    · have h1 : (tab ++ ρ ++ [found] ++ bestMaj ++ kMask).length = oCur.eval n := by
        simp [oCur, oKm, oBest, oFound, PolyExpr.eval, htab', hρL, hbest', hkm']; omega
      have hre : x0 ++ tail = (tab ++ ρ ++ [found] ++ bestMaj ++ kMask) ++ (kCur ++ (newEntries ++ tail)) := by
        simp [x0, st, List.append_assoc]
      rw [hre]; exact slicePad_midR h1 hcur'
    · have h1 : (tab ++ ρ ++ [found] ++ bestMaj ++ kMask ++ kCur).length = oNew.eval n := by
        simp [oNew, oCur, oKm, oBest, oFound, PolyExpr.eval, htab', hρL, hbest', hkm', hcur']; omega
      have hre : x0 ++ tail = (tab ++ ρ ++ [found] ++ bestMaj ++ kMask ++ kCur) ++ (newEntries ++ tail) := by
        simp [x0, st, List.append_assoc]
      rw [hre]; exact slicePad_midR h1 hnew'
  -- Stage 1 evaluation:
  set tupOut := (kw98SampleTupleOracle spec S).eval (kw98Oracle spec S) n
    ((tab ++ kMask) ++ ρ ++ ([true] ++ slicePad [] 0 (majW.eval n)))
  have hTupSpec := kw98SampleTupleOracle_eval spec S n k tab kMask F hk htab hkm hMask
  have htupL : tupOut.length = 1 + majW.eval n := hTupSpec.1
  have hM1 : m1.eval (kw98Oracle spec S) n x0 = tupOut := by
    rw [OracleProg.mapInput_eval _ in0 _ _ n x0 hx0L]
    have h0 := hX0Sub []; simp only [List.append_nil] at h0
    simp only [tabE, kmE, ρE, tupInit, PolyProg.eval, PolyExpr.eval, h0.1, h0.2.1, h0.2.2.2.2.1]
    simp [tupOut, List.append_assoc]
  set zs := slicePad tupOut 1 (majW.eval n)
  have hzsL : zs.length = majW.eval n := slicePad_length ..
  -- Stage 2 evaluation:
  let x1 := x0 ++ tupOut
  have hx1L : x1.length = in1.eval n := by simp [x1, in1, PolyExpr.eval, hx0L, htupL]
  have hZsIn : ∀ tail : Word, slicePad (x1 ++ tail) (in0.eval n + 1) (majW.eval n) = zs := by
    intro tail
    have hR : slicePad (x1 ++ tail) (in0.eval n) (1 + majW.eval n) = tupOut :=
      slicePad_mid hx0L htupL
    apply List.ext_getElem; · simp [hzsL]
    intro i hi _; have hi' : i < majW.eval n := by simpa using hi
    have hAt := congrArg (fun l => l.getD (1 + i) false) hR
    rw [kw98p_getD_lt _ _ (by simp; omega)] at hAt
    simp only [zs, slicePad, List.getElem_map, List.getElem_range] at hAt ⊢
    rw [show in0.eval n + 1 + i = in0.eval n + (1 + i) by omega, hAt]
  have hZero2N : slicePad [] 0 (2 * P.NE.eval n) =
      slicePad [] 0 (P.NE.eval n) ++ slicePad [] 0 (P.NE.eval n) := by
    apply List.ext_getElem; · simp; omega
    intro i hi _
    by_cases h1 : i < P.NE.eval n
    · rw [List.getElem_append_left (by simp [h1])]; simp [slicePad]
    · rw [List.getElem_append_right (by simp; omega)]; simp [slicePad]
  set hasBad := kw98Oracle spec S (slicePad ([false, true] ++
    slicePad (zs ++ (slicePad [] 0 (P.NE.eval n) ++ slicePad [] 0 (P.NE.eval n))) 0 (n + P.qPadB.eval n)) 0
    (2 + (n + P.qPadB.eval n)))
  have hM2 : m2.eval (kw98Oracle spec S) n x1 = [hasBad] := by
    rw [OracleProg.singleQuery_eval in1 qLen _ _ _ n x1 hx1L]
    have hZ0 := hZsIn []; simp only [List.append_nil] at hZ0
    simp only [mkTag, zsE, z2N, qBodyW, qLen, kw98QueryBodyLenExpr, kw98QueryLenExpr,
      PolyProg.eval, PolyExpr.eval, PolyBound.eval_toPolyExpr, hZ0, hZero2N]
    have hR := slicePad_append_right x1 [hasBad]
    rw [hx1L] at hR; exact hR
  have hHasBadIff : hasBad = true ↔ ∃ φ : BinVec (spec.inLen.eval n), violatesSelfRed spec S P.mE n zs φ = true := by
    rw [kw98Oracle_tag2_eval spec S n zs _ _ hzsL (slicePad_length ..) (slicePad_length ..)]
    exact exists_congr fun φ => by
      simp only [prefixAgree, slicePad]
      constructor
      · intro h; exact h.2
      · intro h; refine ⟨fun j hj => ?_, h⟩
        rw [kw98p_getD_lt _ _ (by simp; exact j.2)] at hj; simp [List.getD] at hj
  -- Stage 3 evaluation (`prefixSearchOracle` on Tag 2):
  let x2 := x1 ++ [hasBad]
  have hx2L : x2.length = in2.eval n := by simp [x2, in2, PolyExpr.eval, hx1L]
  have hRec3 := prefixSearchOracle_spec majW qLen P.NE
    (mkTag false true (.concat (.slice (.const 0) majW) (.concat pmS pvS)))
    (kw98Oracle spec S) n zs hzsL (fun φ => violatesSelfRed spec S P.mE n zs φ = true)
    (fun pm pv hpm hpv => by
      have hS1 : slicePad (zs ++ (pm ++ pv)) 0 (majW.eval n) = zs := slicePad_left_eq hzsL
      have hS2 : slicePad (zs ++ (pm ++ pv)) (majW.eval n) (P.NE.eval n) = pm := slicePad_midR hzsL hpm
      have hS3 : slicePad (zs ++ (pm ++ pv)) (majW.eval n + P.NE.eval n) (P.NE.eval n) = pv := by
        have h1 : (zs ++ pm).length = majW.eval n + P.NE.eval n := by simp [hzsL, hpm]
        have hre : zs ++ (pm ++ pv) = (zs ++ pm) ++ pv := by simp [List.append_assoc]
        rw [hre]; have hR := slicePad_append_right (zs ++ pm) pv; rw [h1, hpv] at hR; exact hR
      simp only [mkTag, pmS, pvS, qBodyW, qLen, kw98QueryBodyLenExpr, kw98QueryLenExpr,
        PolyProg.eval, PolyExpr.eval, PolyBound.eval_toPolyExpr, hS1, hS2, hS3]
      exact kw98Oracle_tag2_eval spec S n zs pm pv hzsL hpm hpv)
  set phiStar := m3Core.eval (kw98Oracle spec S) n zs
  have hphiL : phiStar.length = N := hRec3.1
  have hM3 : m3.eval (kw98Oracle spec S) n x2 = phiStar := by
    rw [OracleProg.mapInput_eval zsE in2 m3Core _ n x2 hx2L]
    have hZ2 := hZsIn [hasBad]
    change m3Core.eval (kw98Oracle spec S) n (slicePad (x1 ++ [hasBad]) (in0.eval n + 1) (majW.eval n)) = _
    rw [hZ2]
  -- Stage 4a/4b/4c evaluations (Tag 3 queries):
  let x3 := x2 ++ phiStar
  have hx3L : x3.length = in3.eval n := by simp [x3, in3, PolyExpr.eval, hx2L, hphiL, N]
  let c0 := spec.child0Prog.eval n phiStar
  let c1 := spec.child1Prog.eval n phiStar
  have hc0L : c0.length = N := spec.child0_length n phiStar hphiL
  have hc1L : c1.length = N := spec.child1_length n phiStar hphiL
  let bStar := spec.lang phiStar
  let b0 := spec.lang c0
  let b1 := spec.lang c1
  have hPhiIn : ∀ tail : Word, slicePad (x3 ++ tail) (in2.eval n) (P.NE.eval n) = phiStar :=
    fun _ => slicePad_mid hx2L hphiL
  have hM4a : m4a.eval (kw98Oracle spec S) n x3 = [bStar] := by
    rw [OracleProg.singleQuery_eval in3 qLen _ _ _ n x3 hx3L]
    have hP0 := hPhiIn []; simp only [List.append_nil] at hP0
    simp only [mkTag, phiE, qBodyW, qLen, kw98QueryBodyLenExpr, kw98QueryLenExpr,
      PolyProg.eval, PolyExpr.eval, PolyBound.eval_toPolyExpr, hP0]
    rw [kw98Oracle_tag3_eval spec S n phiStar hphiL]
    have hR := slicePad_append_right x3 [bStar]; rw [hx3L] at hR; exact hR
  let x4 := x3 ++ [bStar]
  have hx4L : x4.length = in4.eval n := by simp [x4, in4, PolyExpr.eval, hx3L]
  have hM4b : m4b.eval (kw98Oracle spec S) n x4 = [b0] := by
    rw [OracleProg.singleQuery_eval in4 qLen _ _ _ n x4 hx4L]
    have hP1 : slicePad x4 (in2.eval n) (P.NE.eval n) = phiStar := hPhiIn [bStar]
    simp only [mkTag, c0E, phiE, qBodyW, qLen, kw98QueryBodyLenExpr, kw98QueryLenExpr,
      PolyProg.eval, PolyExpr.eval, PolyBound.eval_toPolyExpr, hP1]
    rw [show spec.child0Prog.eval n phiStar = c0 from rfl, kw98Oracle_tag3_eval spec S n c0 hc0L]
    have hR := slicePad_append_right x4 [b0]; rw [hx4L] at hR; exact hR
  let x5 := x4 ++ [b0]
  have hx5L : x5.length = in5.eval n := by simp [x5, in5, PolyExpr.eval, hx4L]
  have hM4c : m4c.eval (kw98Oracle spec S) n x5 = [b1] := by
    rw [OracleProg.singleQuery_eval in5 qLen _ _ _ n x5 hx5L]
    have hP2 : slicePad x5 (in2.eval n) (P.NE.eval n) = phiStar := by
      simpa [x5, x4, List.append_assoc] using hPhiIn ([bStar] ++ [b0])
    simp only [mkTag, c1E, phiE, qBodyW, qLen, kw98QueryBodyLenExpr, kw98QueryLenExpr,
      PolyProg.eval, PolyExpr.eval, PolyBound.eval_toPolyExpr, hP2]
    rw [show spec.child1Prog.eval n phiStar = c1 from rfl, kw98Oracle_tag3_eval spec S n c1 hc1L]
    have hR := slicePad_append_right x5 [b1]; rw [hx5L] at hR; exact hR
  -- Stage 5 evaluation on `x6 = x5 ++ [b1]`:
  let x6 := x5 ++ [b1]
  have hSeqAll : (kw98ProbeScaleOracle spec S).eval (kw98Oracle spec S) n x0 = m5.eval (kw98Oracle spec S) n x6 := by
    have hS1 : slicePad tupOut 0 (1 + majW.eval n) = tupOut := by
      have hS := slicePad_self tupOut; rw [htupL] at hS; exact hS
    have hS3 : slicePad phiStar 0 (P.NE.eval n) = phiStar := by
      have hS := slicePad_self phiStar; rw [hphiL] at hS; exact hS
    let s5 := OracleProg.seq in5 (.const 1) m4c m5
    let s4 := OracleProg.seq in4 (.const 1) m4b s5
    let s3 := OracleProg.seq in3 (.const 1) m4a s4
    let s2 := OracleProg.seq in2 P.NE m3 s3
    let s1 := OracleProg.seq in1 (.const 1) m2 s2
    change (OracleProg.seq in0 (.add (.const 1) majW) m1 s1).eval (kw98Oracle spec S) n x0 = _
    have hSl1 : ∀ b : Bool, slicePad [b] 0 ((PolyExpr.const 1).eval n) = [b] := fun b => slicePad_self [b]
    rw [OracleProg.seq_eval in0 (.add (.const 1) majW) m1 s1 rfl _ n x0 hx0L, hM1,
      show (PolyExpr.add (.const 1) majW).eval n = 1 + majW.eval n from rfl, hS1,
      OracleProg.seq_eval in1 (.const 1) m2 s2 rfl _ n x1 hx1L, hM2, hSl1 hasBad,
      OracleProg.seq_eval in2 P.NE m3 s3 rfl _ n x2 hx2L, hM3, hS3,
      OracleProg.seq_eval in3 (.const 1) m4a s4 rfl _ n x3 hx3L, hM4a, hSl1 bStar,
      OracleProg.seq_eval in4 (.const 1) m4b s5 rfl _ n x4 hx4L, hM4b, hSl1 b0,
      OracleProg.seq_eval in5 (.const 1) m4c m5 rfl _ n x5 hx5L, hM4c, hSl1 b1]
  have hTail : x6 = x0 ++ (tupOut ++ [hasBad] ++ phiStar ++ [bStar] ++ [b0] ++ [b1]) := by
    simp [x6, x5, x4, x3, x2, x1, List.append_assoc]
  have hSub6 := hX0Sub (tupOut ++ [hasBad] ++ phiStar ++ [bStar] ++ [b0] ++ [b1])
  rw [← hTail] at hSub6
  have hZs6 : zsE.eval n x6 = zs := by
    have h := hZsIn ([hasBad] ++ phiStar ++ [bStar] ++ [b0] ++ [b1])
    have hre : x6 = x1 ++ ([hasBad] ++ phiStar ++ [bStar] ++ [b0] ++ [b1]) := by
      simp [x6, x5, x4, x3, x2, List.append_assoc]
    change slicePad x6 (in0.eval n + 1) (majW.eval n) = zs
    rw [hre]; exact h
  have hHB6 : hasBadE.eval n x6 = [hasBad] := by
    have hre : x6 = x1 ++ ([hasBad] ++ (phiStar ++ [bStar] ++ [b0] ++ [b1])) := by
      simp [x6, x5, x4, x3, x2, List.append_assoc]
    change slicePad x6 (in1.eval n) 1 = _
    rw [hre]; exact slicePad_midR hx1L rfl
  have hPhi6 : phiE.eval n x6 = phiStar := by
    have h := hPhiIn ([bStar] ++ [b0] ++ [b1])
    have hre : x6 = x3 ++ ([bStar] ++ [b0] ++ [b1]) := by
      simp [x6, x5, x4, List.append_assoc]
    change slicePad x6 (in2.eval n) (P.NE.eval n) = phiStar
    rw [hre]; exact h
  have hBs6 : bStarE.eval n x6 = [bStar] := by
    have hre : x6 = x3 ++ ([bStar] ++ ([b0] ++ [b1])) := by simp [x6, x5, x4, List.append_assoc]
    change slicePad x6 (in3.eval n) 1 = _; rw [hre]; exact slicePad_midR hx3L rfl
  have hB06 : b0E.eval n x6 = [b0] := by
    have hre : x6 = x4 ++ ([b0] ++ [b1]) := by simp [x6, x5, List.append_assoc]
    change slicePad x6 (in4.eval n) 1 = _; rw [hre]; exact slicePad_midR hx4L rfl
  have hB16 : b1E.eval n x6 = [b1] := by
    have hR := slicePad_append_right x5 [b1]; rw [hx5L] at hR; exact hR
  set kMask' := kmP.eval n x6
  set kCur' := curP.eval n x6
  have hKm'L : kMask'.length = P.KE.eval n := by
    simp only [kMask', kmP, kmE, curE, PolyProg.bitOr, PolyProg.eval, hSub6.2.2.2.2.1,
      hSub6.2.2.2.2.2.1, List.length_map, binOpPad, List.length_range, hkm']
  have hCur'L : kCur'.length = P.KE.eval n := by
    simp only [kCur', curP, PolyProg.eval, slicePad_length]
  have hKm'At : ∀ r < P.KE.eval n, kMask'.getD r false = decide (r < k + 1) := by
    intro r hr
    have h1 := bitOr_eval_getD kmE curE n x6 (P.KE.eval n) r
      (by rw [show kmE.eval n x6 = kMask from hSub6.2.2.2.2.1]; exact hkm')
      (by rw [show curE.eval n x6 = kCur from hSub6.2.2.2.2.2.1]; exact hcur') hr
    rw [show kmE.eval n x6 = kMask from hSub6.2.2.2.2.1,
      show curE.eval n x6 = kCur from hSub6.2.2.2.2.2.1, hMask r hr, hCurAt r hr] at h1
    simpa [kMask', kmP] using
      (h1.trans (by by_cases hlt : r < k <;> by_cases heq : r = k <;> simp_all <;> omega))
  have hCur'At : ∀ r < P.KE.eval n, kCur'.getD r false = decide (r = k + 1) := by
    intro r hr
    have hCeq : kCur' = slicePad ([false] ++ kCur) 0 (P.KE.eval n) := by
      simp only [kCur', curP, curE, PolyProg.eval, PolyExpr.eval, hSub6.2.2.2.2.2.1]
    rw [hCeq, kw98p_getD_lt _ _ (by simp [hr])]
    simp only [slicePad, List.getElem_map, List.getElem_range, Nat.zero_add]
    cases r with
    | zero => simp
    | succ r' => simp only [Nat.succ.injEq]; exact hCurAt r' (by omega)
  let found' := found || !hasBad
  let best' := if found then bestMaj else if !hasBad then zs else bestMaj
  let eStar := [true] ++ (phiStar ++ [bStar])
  let e0 := [true] ++ (c0 ++ [b0])
  let e1 := [true] ++ (c1 ++ [b1])
  have hOutEq : m5.eval (kw98Oracle spec S) n x6 =
      [found'] ++ best' ++ kMask' ++ kCur' ++
        slicePad (newEntries ++ (eStar ++ (e0 ++ e1))) (3 * eW) (rEntW.eval n) := by
    rw [OracleProg.pure_eval]
    have hFE : foundP.eval n x6 = [found'] := by
      simp only [foundP, foundE, goodNow, PolyProg.bitOr, PolyProg.eval, PolyExpr.eval,
        hSub6.2.2.1, hHB6, List.map_cons, List.map_nil, binOpPad, found']
      cases found <;> cases hasBad <;> rfl
    have hBE : bestP.eval n x6 = best' := by
      have hBestF : bestE.eval n x6 = bestMaj := hSub6.2.2.2.1
      have hFndF : foundE.eval n x6 = [found] := hSub6.2.2.1
      have hLenEq : bestMaj.length = zs.length := by rw [hbest', hzsL]
      have hSBest : slicePad bestMaj 0 zs.length = bestMaj := by rw [← hLenEq]; exact slicePad_self bestMaj
      have hSZs : slicePad zs 0 zs.length = zs := slicePad_self zs
      cases hHB : hasBad
      · cases found <;>
          simp only [bestP, goodNow, PolyProg.eval, hFndF, hBestF, hHB6, hZs6, hHB, best',
            List.map_cons, List.map_nil, List.headD_cons, Bool.not_false, hLenEq, hSZs,
            ↓reduceIte, Bool.false_eq_true]
      · cases found <;>
          simp only [bestP, goodNow, PolyProg.eval, hFndF, hBestF, hHB6, hZs6, hHB, best',
            List.map_cons, List.map_nil, List.headD_cons, Bool.not_true, hLenEq, hSBest,
            ↓reduceIte, Bool.false_eq_true]
    have hNE : newP.eval n x6 =
        slicePad (newEntries ++ (eStar ++ (e0 ++ e1))) (3 * eW) (rEntW.eval n) := by
      simp only [newP, newE, trip, ent, c0E, c1E, PolyProg.eval, PolyExpr.eval, kw98TripleW,
        kw98EntryW, hSub6.2.2.2.2.2.2, hPhi6, hBs6, hB06, hB16, eStar, e0, e1, c0, c1, eW, N]
    change foundP.eval n x6 ++ (bestP.eval n x6 ++ (kmP.eval n x6 ++ (curP.eval n x6 ++ newP.eval n x6))) = _
    rw [hFE, hBE, hNE]; simp [kMask', kCur', List.append_assoc]
  have hSE : Sn = S.eval (spec.inLen.eval n) := mkKW98Params_SE_eval spec S n
  have hBest'L : best'.length = (kw98MajW P).eval n := by
    dsimp only [best']
    split_ifs
    · exact hbest'
    · exact hzsL
    · exact hbest'
  refine ⟨found', best', kMask', kCur', eStar, e0, e1, hSeqAll.trans hOutEq,
    hBest'L, hKm'L, hCur'L,
    hKm'At, hCur'At, fun hf => by simp [found', best', hf], ?_, ?_, ?_⟩
  · intro hPrev hF'
    cases hf : found
    · simp only [found', hf, Bool.false_or, Bool.not_eq_true'] at hF'
      simp only [best', hf, Bool.false_eq_true, ↓reduceIte, hF', Bool.not_false]
      rw [hSE]
      apply (not_exists_violatesSelfRed_iff spec S P.mE n zs).mp
      intro hEx
      have hT := hHasBadIff.mpr hEx
      rw [hF'] at hT; cases hT
    · simp only [best', hf, ↓reduceIte]; exact hPrev hf
  · intro e he
    have hMake : ∀ (w : Word), w.length = N →
        let entW := [true] ++ (w ++ [spec.lang w])
        entW.length = eW ∧ entW.getD 0 false = true ∧ entW.getD (N + 1) false = spec.lang (slicePad entW 1 N) := by
      intro w hw
      have hSl : slicePad ([true] ++ (w ++ [spec.lang w])) 1 N = w := slicePad_midR rfl hw
      have hAt : ([true] ++ (w ++ [spec.lang w])).getD (N + 1) false = spec.lang w := by
        have h1 : ([true] ++ w).length = N + 1 := by simp [hw]
        have hre : [true] ++ (w ++ [spec.lang w]) = ([true] ++ w) ++ [spec.lang w] := rfl
        have hAppL : N + 1 < (([true] ++ w) ++ [spec.lang w]).length := by
          rw [List.length_append, h1]; simp
        rw [hre, kw98p_getD_lt _ _ hAppL, List.getElem_append_right (by rw [h1])]
        simp
      exact ⟨by simp [hw, eW], rfl, by rw [hSl, hAt]⟩
    rcases List.mem_cons.mp he with rfl | he'
    · exact hMake phiStar hphiL
    · rcases List.mem_cons.mp he' with rfl | he''
      · exact hMake c0 hc0L
      · rw [List.mem_singleton.mp he'']; exact hMake c1 hc1L
  · intro hF' hs hHits
    have hF0 : found = false ∧ hasBad = true := by
      dsimp only [found'] at hF'
      cases hFound : found <;> cases hHB : hasBad <;> rw [hFound, hHB] at hF' <;> simp at hF' ⊢
    have hV : violatesSelfRed spec S P.mE n zs (wordToBinVec N phiStar) = true :=
      hRec3.2 (hHasBadIff.mp hF0.2)
    have hTup := hTupSpec.2 hs hHits
    have hME : P.ME.eval n = M := circuitCodeLenExpr_eval ..
    have hTE : P.tE.eval n = 2 * P.mE.eval n + 1 := rfl
    choose zVec hzIso hzAt using hTup.2
    refine ⟨zVec, hzIso, ?_⟩
    have hDis := violatesSelfRed_implies_triple_disagree spec S P.mE n zs (wordToBinVec N phiStar) hV
    dsimp only at hDis
    rw [← hSE] at hDis
    have hPhiW : List.ofFn (wordToBinVec N phiStar) = phiStar := list_ofFn_wordToBinVec_eq hphiL
    have hMajEq : ∀ (x : BinVec N),
        decodeMajEval N Sn (P.mE.eval n) zs x =
          majBool (fun i : Fin (2 * P.mE.eval n + 1) => decodeCircuitEval N Sn (zVec i) x) := by
      intro x
      simp only [decodeMajEval, unpackCircuitTuple]
      congr 1; funext i
      have hAtI := hzAt i
      have hSlEq : slicePad zs (i.1 * circuitCodeLen N Sn) (circuitCodeLen N Sn) = List.ofFn (zVec i) := by
        rw [hME] at hAtI; exact hAtI
      rw [hSlEq]
      congr 1; funext j
      simp only [wordToBinVec]
      rw [kw98p_getD_lt _ _ (by simp; exact j.2), List.getElem_ofFn]
    have hPick : ∀ (w : Word) (hw : w.length = N),
        decodeMajEval N Sn (P.mE.eval n) zs (wordToBinVec N w) ≠ spec.lang (List.ofFn (wordToBinVec N w)) →
        let entW := [true] ++ (w ++ [spec.lang w])
        majBool (fun i : Fin (2 * P.mE.eval n + 1) =>
          decodeCircuitEval N Sn (zVec i) (wordToBinVec N (slicePad entW 1 N))) ≠
          spec.lang (slicePad entW 1 N) := by
      intro w hw hNe entW
      have hSl : slicePad entW 1 N = w := slicePad_midR rfl hw
      rw [hSl, ← hMajEq (wordToBinVec N w)]
      simpa [list_ofFn_wordToBinVec_eq hw] using hNe
    have hDisN :
        decodeMajEval N Sn (P.mE.eval n) zs (wordToBinVec N phiStar) ≠
          spec.lang (List.ofFn (wordToBinVec N phiStar)) ∨
        decodeMajEval N Sn (P.mE.eval n) zs (wordToBinVec N c0) ≠
          spec.lang (List.ofFn (wordToBinVec N c0)) ∨
        decodeMajEval N Sn (P.mE.eval n) zs (wordToBinVec N c1) ≠
          spec.lang (List.ofFn (wordToBinVec N c1)) := by
      change decodeMajEval N Sn (P.mE.eval n) zs (wordToBinVec N phiStar) ≠
          spec.lang (List.ofFn (wordToBinVec N phiStar)) ∨
        decodeMajEval N Sn (P.mE.eval n) zs
            (wordToBinVec N (spec.child0Prog.eval n (List.ofFn (wordToBinVec N phiStar)))) ≠
          spec.lang (List.ofFn (wordToBinVec N
            (spec.child0Prog.eval n (List.ofFn (wordToBinVec N phiStar))))) ∨
        decodeMajEval N Sn (P.mE.eval n) zs
            (wordToBinVec N (spec.child1Prog.eval n (List.ofFn (wordToBinVec N phiStar)))) ≠
          spec.lang (List.ofFn (wordToBinVec N
            (spec.child1Prog.eval n (List.ofFn (wordToBinVec N phiStar))))) at hDis
      rw [hPhiW] at hDis ⊢; exact hDis
    rcases hDisN with hD1 | hD2 | hD3
    · exact ⟨eStar, by simp, hPick phiStar hphiL hD1⟩
    · exact ⟨e0, by simp, hPick c0 hc0L hD2⟩
    · exact ⟨e1, by simp, hPick c1 hc1L hD3⟩

/-- **Layer E (`kw98RoundOracle`):** Scans all `K = M + 1` hash scales on a frozen table `tab` via
`OracleProg.repeat` of `kw98ProbeScaleOracle`, then appends all `3 * K` collected entries into
`tab` at the end of the round. Input: `() ++ ρ_round (K * tupleW) ++ ([found] ++ bestMaj ++ tab)`. -/
def kw98RoundOracle (spec : SelfRedSpec) (S : PolyBound) : OracleProg :=
  let P := mkKW98Params spec S
  let tabW := kw98TabW P
  let tupW := kw98TupleW P
  let majW := kw98MajW P
  let rW := kw98RoundW P
  let rEntW := kw98RoundEntriesW P
  let rStW := kw98RoundStW P
  let scStW := kw98ScaleStW P
  let inW := PolyExpr.add rW rStW
  let ρE := PolyProg.slice (.const 0) rW
  let foundE := PolyProg.slice rW (.const 1)
  let bestE := PolyProg.slice (.add rW (.const 1)) majW
  let tabE := PolyProg.slice (.add rW (.add (.const 1) majW)) tabW
  let km0 := PolyProg.comp (.constBits [true]) (.slice (.const 0) P.KE)
  let cur0 := PolyProg.comp (.constBits [false, true]) (.slice (.const 0) P.KE)
  let new0 := PolyProg.comp (.constBits []) (.slice (.const 0) rEntW)
  let scInit := PolyProg.concat foundE (.concat bestE (.concat km0 (.concat cur0 new0)))
  let rep := (OracleProg.repeat tabW P.KE tupW scStW (kw98ProbeScaleOracle spec S)).mapInput
    (.concat tabE (.concat ρE scInit)) inW
  let outF := PolyProg.slice inW (.const 1)
  let outB := PolyProg.slice (.add inW (.const 1)) majW
  let outNew := PolyProg.slice (.add inW (.add (.const 1) (.add majW (.add P.KE P.KE)))) rEntW
  let nextTab := PolyProg.comp (.concat tabE outNew) (.slice rEntW tabW)
  OracleProg.seq inW scStW rep
    (OracleProg.pure (kw98QueryLenExpr P) (.concat outF (.concat outB nextTab)))

/-- **Layer F (`kw98LearnerProg`):** Full `R = 11 * (M + 1)`-round zero-error `NP`-oracle circuit
learner taking `x (varN) ++ ρ (kw98RandLenExpr P)` and outputting `[found] ++ bestMaj`. -/
def kw98LearnerProg (spec : SelfRedSpec) (S : PolyBound) : OracleProg :=
  let P := mkKW98Params spec S
  let majW := kw98MajW P
  let rW := kw98RoundW P
  let rStW := kw98RoundStW P
  let randW := kw98RandLenExpr P
  let inW := PolyExpr.add .varN randW
  let ρE := PolyProg.slice .varN randW
  let st0 := PolyProg.comp (.constBits []) (.slice (.const 0) rStW)
  let rep := (OracleProg.repeat (.const 0) P.RE rW rStW (kw98RoundOracle spec S)).mapInput
    (.concat ρE st0) inW
  rep.mapOutput (.slice (.const 0) (.add (.const 1) majW))

/-- Bijection splitting a packed `(K * (M + 1))`-bit hash block into its first `k` rows
(`HashSpec M k`) and the remaining `(K - k) * (M + 1)` unused bits. -/
def hashBitsEquiv (M k K : Nat) (hk : k ≤ K) :
    BinVec (K * (M + 1)) ≃ HashSpec M k × BinVec ((K - k) * (M + 1)) where
  toFun v :=
    (unpackHashSpec M k (List.ofFn v),
     fun idx => v ⟨k * (M + 1) + idx.1, by
       have h1 : k * (M + 1) + (K - k) * (M + 1) = K * (M + 1) := by
         rw [← Nat.add_mul, Nat.add_sub_of_le hk]
       omega⟩)
  invFun p idx :=
    if hlt : idx.1 < k * (M + 1) then
      have hPos : 0 < M + 1 := Nat.succ_pos M
      let r : Fin k := ⟨idx.1 / (M + 1),
        Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hlt (Nat.mul_comm k (M + 1)))⟩
      let c := idx.1 % (M + 1)
      if hc : c < M then p.1.1 r ⟨c, hc⟩ else p.1.2 r
    else
      p.2 ⟨idx.1 - k * (M + 1), by
        have h1 : k * (M + 1) + (K - k) * (M + 1) = K * (M + 1) := by
          rw [← Nat.add_mul, Nat.add_sub_of_le hk]
        omega⟩
  left_inv v := by
    funext idx
    dsimp only
    split_ifs with hlt hc
    · have hPos : 0 < M + 1 := Nat.succ_pos M
      have hMul : idx.1 / (M + 1) * (M + 1) + idx.1 % (M + 1) = idx.1 := by
        have h1 := Nat.div_add_mod idx.1 (M + 1)
        rw [Nat.mul_comm (M + 1)] at h1; exact h1
      simp only [unpackHashSpec, unpackHashRow, wordToBinVec, slicePad]
      rw [kw98p_getD_lt _ _ (by simp [hc]), List.getElem_map, List.getElem_range, Nat.zero_add,
        kw98p_getD_lt _ _ (by simp; omega), List.getElem_map, List.getElem_range, hMul,
        kw98p_getD_lt _ _ (by simp [idx.2]), List.getElem_ofFn]
    · have hPos : 0 < M + 1 := Nat.succ_pos M
      have hModEq : idx.1 % (M + 1) = M := by
        have h1 := Nat.mod_lt idx.1 hPos; omega
      have hMul : idx.1 / (M + 1) * (M + 1) + M = idx.1 := by
        have h1 := Nat.div_add_mod idx.1 (M + 1)
        rw [Nat.mul_comm (M + 1), hModEq] at h1; exact h1
      simp only [unpackHashSpec, unpackHashRow, slicePad]
      rw [kw98p_getD_lt _ _ (by simp), List.getElem_map, List.getElem_range, hMul,
        kw98p_getD_lt _ _ (by simp [idx.2]), List.getElem_ofFn]
    · congr 1; apply Fin.ext; dsimp only; omega
  right_inv p := by
    rcases p with ⟨⟨A, b⟩, rest⟩
    apply Prod.ext
    · apply Prod.ext
      · funext r j
        have hPos : 0 < M + 1 := Nat.succ_pos M
        have hLt : r.1 * (M + 1) + j.1 < k * (M + 1) := by
          have h1 : (r.1 + 1) * (M + 1) ≤ k * (M + 1) := Nat.mul_le_mul_right _ r.2
          rw [Nat.add_mul, Nat.one_mul] at h1; omega
        have hLtK : r.1 * (M + 1) + j.1 < K * (M + 1) :=
          lt_of_lt_of_le hLt (Nat.mul_le_mul_right _ hk)
        have hDiv : (r.1 * (M + 1) + j.1) / (M + 1) = r.1 := by
          rw [Nat.mul_comm, Nat.mul_add_div hPos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
        have hMod : (r.1 * (M + 1) + j.1) % (M + 1) = j.1 := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        simp only [unpackHashSpec, unpackHashRow, wordToBinVec, slicePad]
        rw [kw98p_getD_lt _ _ (by simp [j.2]), List.getElem_map, List.getElem_range, Nat.zero_add,
          kw98p_getD_lt _ _ (by simp), List.getElem_map, List.getElem_range,
          kw98p_getD_lt _ _ (by simp [hLtK]), List.getElem_ofFn]
        simp only [hLt, ↓reduceDIte, hMod, j.2]
        congr 1; exact Fin.ext hDiv
      · funext r
        have hPos : 0 < M + 1 := Nat.succ_pos M
        have hLt : r.1 * (M + 1) + M < k * (M + 1) := by
          have h1 : (r.1 + 1) * (M + 1) ≤ k * (M + 1) := Nat.mul_le_mul_right _ r.2
          rw [Nat.add_mul, Nat.one_mul] at h1; omega
        have hLtK : r.1 * (M + 1) + M < K * (M + 1) :=
          lt_of_lt_of_le hLt (Nat.mul_le_mul_right _ hk)
        have hDiv : (r.1 * (M + 1) + M) / (M + 1) = r.1 := by
          rw [Nat.mul_comm, Nat.mul_add_div hPos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
        have hMod : (r.1 * (M + 1) + M) % (M + 1) = M := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        simp only [unpackHashSpec, unpackHashRow, slicePad]
        rw [kw98p_getD_lt _ _ (by simp), List.getElem_map, List.getElem_range,
          kw98p_getD_lt _ _ (by simp [hLtK]), List.getElem_ofFn]
        simp only [hLt, ↓reduceDIte, hMod, lt_irrefl]
        congr 1; exact Fin.ext hDiv
    · funext idx
      have hNot : ¬ (k * (M + 1) + idx.1 < k * (M + 1)) := by omega
      simp only [hNot, ↓reduceDIte, Nat.add_sub_cancel_left]

/-- Exact cardinality scaling when filtering a product `α × β` by a predicate on the first factor. -/
theorem card_filter_proj_fst {α β : Type} [Fintype α] [Fintype β] (P : α → Prop)
    [DecidablePred P] :
    (Finset.univ.filter fun p : α × β => P p.1).card =
      (Finset.univ.filter P).card * Fintype.card β := by
  have hEq : (Finset.univ.filter fun p : α × β => P p.1) =
      (Finset.univ.filter P) ×ˢ (Finset.univ : Finset β) := by
    ext ⟨a, b⟩; simp
  rw [hEq, Finset.card_product, Finset.card_univ]

/-- Arithmetic bound: `4 * R * t ≤ 2 ^ qExp` for all `N, M : Nat`. -/
theorem kw98_miss_union_arith (N M : Nat) :
    4 * (11 * (M + 1)) * (2 * (N + (M + 8)) + 1) ≤ 2 ^ (2 * M + N + 12) := by
  have hPow : ∀ k : Nat, k + 1 ≤ 2 ^ k := by
    intro k; induction k with
    | zero => simp
    | succ k ih => rw [Nat.pow_succ]; omega
  have hM := hPow M
  have hN := hPow N
  have hPowPos : 1 ≤ 2 ^ M := Nat.one_le_two_pow
  have hNPos : 1 ≤ 2 ^ N := Nat.one_le_two_pow
  have h1 : 2 * (N + (M + 8)) + 1 ≤ 21 * (2 ^ M * 2 ^ N) := by nlinarith
  have h2 : 4 * (11 * (M + 1)) ≤ 44 * 2 ^ M := by omega
  have h3 : 2 ^ (2 * M + N + 12) = 4096 * (2 ^ M * (2 ^ M * 2 ^ N)) := by
    rw [Nat.pow_add, Nat.pow_add, Nat.two_mul, Nat.pow_add]; ring
  rw [h3]
  calc 4 * (11 * (M + 1)) * (2 * (N + (M + 8)) + 1)
      ≤ (44 * 2 ^ M) * (21 * (2 ^ M * 2 ^ N)) := Nat.mul_le_mul h2 h1
    _ = 924 * (2 ^ M * (2 ^ M * 2 ^ N)) := by ring
    _ ≤ 4096 * (2 ^ M * (2 ^ M * 2 ^ N)) := Nat.mul_le_mul_right _ (by omega)

/-- Arithmetic bound: `4 * R ≤ 8 * 2 ^ (M + 8)` for all `M : Nat`. -/
theorem kw98_maj_union_arith (M : Nat) :
    4 * (11 * (M + 1)) ≤ 8 * 2 ^ (M + 8) := by
  have hPow : M + 1 ≤ 2 ^ M := by
    induction M with
    | zero => simp
    | succ k ih => rw [Nat.pow_succ]; omega
  rw [Nat.pow_add]; omega

/-- Per-round good-coin predicate for a fixed hypothesis set `H ⊆ BinVec M`. -/
private def kw98GoodCoin (spec : SelfRedSpec) (S : PolyBound) (n : Nat)
    (H : Finset (BinVec (circuitCodeLen (spec.inLen.eval n) ((mkKW98Params spec S).SE.eval n))))
    (c : BinVec ((kw98RoundW (mkKW98Params spec S)).eval n)) : Prop :=
  let P := mkKW98Params spec S
  let N := spec.inLen.eval n
  let Sn := P.SE.eval n
  let M := circuitCodeLen N Sn
  let m := P.mE.eval n
  let tupW := kw98TupleW P
  let errFn (φ : BinVec N) (z : BinVec M) : Bool :=
    decodeCircuitEval N Sn z φ != spec.lang (List.ofFn φ)
  ∀ (hNe : H.Nonempty),
    let kStar := Classical.choose (exists_hash_scale_match H hNe)
    let hkSpec := Classical.choose_spec (exists_hash_scale_match H hNe)
    let kIdx : Fin (P.KE.eval n) := ⟨kStar - 1, by
      have hME : P.ME.eval n = M := circuitCodeLenExpr_eval P.NE P.SE n
      have hKE : P.KE.eval n = M + 1 := by change P.ME.eval n + 1 = M + 1; rw [hME]
      have h1 : 1 ≤ kStar := hkSpec.1
      have h2 : kStar ≤ M + 1 := hkSpec.2.1
      omega⟩
    let U : Finset (HashSpec M kStar) := Finset.univ.filter fun h => HasUniqueHit h H
    let F := fun i => chunkEquiv (P.qTriesE.eval n) ((kw98HashW P).eval n)
      (chunkEquiv (P.tE.eval n) ((kw98SampleW P).eval n)
        (chunkEquiv (P.KE.eval n) (tupW.eval n) c kIdx) i)
    let G : Fin (P.tE.eval n) → Fin (P.qTriesE.eval n) → HashSpec M kStar :=
      fun i j => unpackHashSpec M kStar (List.ofFn (F i j))
    (∀ i, firstHit U (G i) ≠ none) ∧
    ¬ (∃ hs : Fin (P.tE.eval n) → HashSpec M kStar,
        (∀ i, firstHit U (G i) = some (hs i)) ∧
        (∀ i, hs i ∈ U) ∧
        ∃ φ : BinVec N,
          16 * (H.filter fun z => errFn φ z = true).card ≤ H.card ∧
          m + 1 ≤ (Finset.univ.filter fun i : Fin (2 * m + 1) =>
            ∃ z ∈ H, Isolates (hs i) H z ∧ errFn φ z = true).card)

/-- Per-round bad-coin cardinality bound: for any hypothesis set `H`, at most a `1 / (2 R)`
fraction of round coin tapes violate `kw98GoodCoin spec S n H`. -/
private theorem kw98_perRound_bad_bound (spec : SelfRedSpec) (S : PolyBound) (n : Nat)
    (H : Finset (BinVec (circuitCodeLen (spec.inLen.eval n) ((mkKW98Params spec S).SE.eval n)))) :
    let P := mkKW98Params spec S
    let C := BinVec ((kw98RoundW P).eval n)
    2 * P.RE.eval n * (Finset.univ.filter fun c : C => ¬ kw98GoodCoin spec S n H c).card ≤
      Fintype.card C := by
  intro P C
  let N := spec.inLen.eval n
  let Sn := P.SE.eval n
  let M := circuitCodeLen N Sn
  let m := P.mE.eval n
  let tupW := kw98TupleW P
  let errFn (φ : BinVec N) (z : BinVec M) : Bool :=
    decodeCircuitEval N Sn z φ != spec.lang (List.ofFn φ)
  have hME : P.ME.eval n = M := circuitCodeLenExpr_eval P.NE P.SE n
  have hKE : P.KE.eval n = M + 1 := by change P.ME.eval n + 1 = M + 1; rw [hME]
  have hRE : P.RE.eval n = 11 * (M + 1) := by change 11 * (P.ME.eval n + 1) = 11 * (M + 1); rw [hME]
  by_cases hNe : H.Nonempty
  · set kStar := Classical.choose (exists_hash_scale_match H hNe)
    have hkSpec := Classical.choose_spec (exists_hash_scale_match H hNe)
    have hk1 : 1 ≤ kStar := hkSpec.1
    have hkLe : kStar ≤ M + 1 := hkSpec.2.1
    have hkLeK : kStar ≤ P.KE.eval n := by omega
    let kIdx : Fin (P.KE.eval n) := ⟨kStar - 1, by omega⟩
    let U : Finset (HashSpec M kStar) := Finset.univ.filter fun h => HasUniqueHit h H
    have hEighth : Fintype.card (HashSpec M kStar) ≤ 8 * U.card := hkSpec.2.2.2.2
    have hUNe : U.Nonempty := by
      apply Finset.card_pos.mp
      have hPos : 0 < Fintype.card (HashSpec M kStar) := Fintype.card_pos
      omega
    let BRest := (Fin (P.tE.eval n) → Fin (P.qTriesE.eval n) →
        BinVec ((P.KE.eval n - kStar) * (M + 1))) ×
      ((j : {x : Fin (P.KE.eval n) // x ≠ kIdx}) → BinVec (tupW.eval n))
    let eRow : BinVec ((kw98HashW P).eval n) ≃
        HashSpec M kStar × BinVec ((P.KE.eval n - kStar) * (M + 1)) :=
      (Equiv.cast (by simp [kw98HashW, PolyExpr.eval, hME])).trans
        (hashBitsEquiv M kStar (P.KE.eval n) hkLeK)
    let e1 := chunkEquiv (P.tE.eval n) ((kw98SampleW P).eval n)
    let e2 := chunkEquiv (P.qTriesE.eval n) ((kw98HashW P).eval n)
    let eTup : BinVec (tupW.eval n) ≃
        (Fin (P.tE.eval n) → Fin (P.qTriesE.eval n) → HashSpec M kStar) ×
        (Fin (P.tE.eval n) → Fin (P.qTriesE.eval n) →
          BinVec ((P.KE.eval n - kStar) * (M + 1))) :=
      { toFun := fun v =>
          (fun i j => (eRow (e2 (e1 v i) j)).1,
           fun i j => (eRow (e2 (e1 v i) j)).2)
        invFun := fun p =>
          e1.symm fun i => e2.symm fun j => eRow.symm (p.1 i j, p.2 i j)
        left_inv := fun v => by
          apply e1.injective
          have h1 := e1.apply_symm_apply
            (fun i => e2.symm fun j => eRow.symm ((eRow (e2 (e1 v i) j)).1, (eRow (e2 (e1 v i) j)).2))
          change e1 (e1.symm _) = e1 v
          rw [h1]; funext i
          apply e2.injective
          have h2 := e2.apply_symm_apply
            (fun j => eRow.symm ((eRow (e2 (e1 v i) j)).1, (eRow (e2 (e1 v i) j)).2))
          rw [h2]; funext j
          exact eRow.symm_apply_apply _
        right_inv := fun ⟨g1, g2⟩ => by
          apply Prod.ext
          · funext i j
            have h1 := congrFun (e1.apply_symm_apply (fun i => e2.symm fun j => eRow.symm (g1 i j, g2 i j))) i
            have h2 := congrFun (e2.apply_symm_apply (fun j => eRow.symm (g1 i j, g2 i j))) j
            dsimp only
            rw [h1, h2, eRow.apply_symm_apply]
          · funext i j
            have h1 := congrFun (e1.apply_symm_apply (fun i => e2.symm fun j => eRow.symm (g1 i j, g2 i j))) i
            have h2 := congrFun (e2.apply_symm_apply (fun j => eRow.symm (g1 i j, g2 i j))) j
            dsimp only
            rw [h1, h2, eRow.apply_symm_apply] }
    let eAll : C ≃
        (Fin (P.tE.eval n) → Fin (P.qTriesE.eval n) → HashSpec M kStar) × BRest :=
      (chunkEquiv (P.KE.eval n) (tupW.eval n)).trans <|
      (Equiv.piSplitAt kIdx (fun _ => BinVec (tupW.eval n))).trans <|
      (Equiv.prodCongr eTup (Equiv.refl _)).trans (Equiv.prodAssoc ..)
    let badG (G : Fin (P.tE.eval n) → Fin (P.qTriesE.eval n) → HashSpec M kStar) : Prop :=
      (∃ i, firstHit U (G i) = none) ∨
      (∃ hs : Fin (P.tE.eval n) → HashSpec M kStar,
        (∀ i, firstHit U (G i) = some (hs i)) ∧
        (∀ i, hs i ∈ U) ∧
        ∃ φ : BinVec N,
          16 * (H.filter fun z => errFn φ z = true).card ≤ H.card ∧
          m + 1 ≤ (Finset.univ.filter fun i : Fin (2 * m + 1) =>
            ∃ z ∈ H, Isolates (hs i) H z ∧ errFn φ z = true).card)
    have hBadIff : ∀ c : C, ¬ kw98GoodCoin spec S n H c ↔ badG (eAll c).1 := by
      intro c
      let F := fun i => chunkEquiv (P.qTriesE.eval n) ((kw98HashW P).eval n)
        (chunkEquiv (P.tE.eval n) ((kw98SampleW P).eval n)
          (chunkEquiv (P.KE.eval n) (tupW.eval n) c kIdx) i)
      have hGeq : (eAll c).1 =
          fun i j => unpackHashSpec M kStar (List.ofFn (F i j)) := by
        funext i j
        have hW : (kw98HashW P).eval n = P.KE.eval n * (M + 1) := by
          simp [kw98HashW, PolyExpr.eval, hME]
        change unpackHashSpec M kStar
            (List.ofFn (cast (congrArg BinVec hW) (F i j))) =
          unpackHashSpec M kStar (List.ofFn (F i j))
        generalize F i j = v
        cases hW; rfl
      rw [hGeq]
      dsimp only [kw98GoodCoin, badG]
      constructor
      · intro hNeg
        by_cases h1 : ∀ i, firstHit U (fun j => unpackHashSpec M kStar (List.ofFn (F i j))) ≠ none
        · right
          by_contra h2
          exact hNeg fun _ => ⟨h1, h2⟩
        · left
          rw [not_forall] at h1
          rcases h1 with ⟨i, hi⟩
          exact ⟨i, not_ne_iff.mp hi⟩
      · intro hB hGood
        have hG := hGood hNe
        rcases hB with ⟨i, hi⟩ | h2
        · exact hG.1 i hi
        · exact hG.2 h2
    have hCardC : Fintype.card C =
        Fintype.card (Fin (P.tE.eval n) → Fin (P.qTriesE.eval n) → HashSpec M kStar) *
          Fintype.card BRest := by
      rw [Fintype.card_congr eAll, Fintype.card_prod]
    have hCardBad : (Finset.univ.filter fun c : C => ¬ kw98GoodCoin spec S n H c).card =
        (Finset.univ.filter badG).card * Fintype.card BRest := by
      have hBij : (Finset.univ.filter fun c : C => ¬ kw98GoodCoin spec S n H c).card =
          (Finset.univ.filter fun p : (Fin (P.tE.eval n) → Fin (P.qTriesE.eval n) →
              HashSpec M kStar) × BRest => badG p.1).card := by
        refine Finset.card_bij (fun c _ => eAll c) ?_ ?_ ?_
        · intro c hc
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hBadIff c).mp (Finset.mem_filter.mp hc).2⟩
        · intro _ _ _ _ h; exact eAll.injective h
        · intro p hp
          refine ⟨eAll.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, eAll.apply_symm_apply p⟩
          rw [hBadIff, eAll.apply_symm_apply]; exact (Finset.mem_filter.mp hp).2
      rw [hBij]
      convert card_filter_proj_fst badG
    rw [hCardBad, hCardC]
    have hCardG : Fintype.card (Fin (P.tE.eval n) → Fin (P.qTriesE.eval n) → HashSpec M kStar) =
        (Fintype.card (HashSpec M kStar)) ^ (P.tE.eval n * P.qTriesE.eval n) := by
      simp only [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.pow_mul, Nat.mul_comm]
    let sMiss := Finset.univ.filter fun G : Fin (P.tE.eval n) → Fin (P.qTriesE.eval n) →
        HashSpec M kStar => ∃ i, firstHit U (G i) = none
    let extraW := P.ME.eval n + 8
    let badTups : Finset (Fin (2 * (N + extraW) + 1) → HashSpec M kStar) :=
      (Fintype.piFinset fun _ : Fin (2 * (N + extraW) + 1) => U).filter fun hs =>
        ∃ φ : BinVec N,
          16 * (H.filter fun z => errFn φ z = true).card ≤ H.card ∧
          (N + extraW) + 1 ≤ (Finset.univ.filter fun i : Fin (2 * (N + extraW) + 1) =>
            ∃ z ∈ H, Isolates (hs i) H z ∧ errFn φ z = true).card
    let sMaj := Finset.univ.filter fun G : Fin (2 * (N + extraW) + 1) → Fin (P.qTriesE.eval n) →
        HashSpec M kStar =>
      ∃ hs ∈ badTups, ∀ i : Fin (2 * (N + extraW) + 1), firstHit U (G i) = some (hs i)
    have hSubBad : Finset.univ.filter badG ⊆ sMiss ∪ sMaj := by
      intro G hG
      rcases (Finset.mem_filter.mp hG).2 with h1 | ⟨hs, hHits, hInU, φ, hSm, hMajC⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
      · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs, ?_, hHits⟩)
        refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr hInU, φ, hSm, ?_⟩
        refine le_trans hMajC (le_of_eq (congrArg Finset.card ?_))
        apply Finset.filter_congr_decidable
    have hMissBound : 4 * P.RE.eval n * sMiss.card ≤
        (Fintype.card (HashSpec M kStar)) ^ (P.tE.eval n * P.qTriesE.eval n) := by
      have hUnion : sMiss ⊆ Finset.univ.biUnion fun i0 : Fin (P.tE.eval n) =>
          Finset.univ.filter fun G : Fin (P.tE.eval n) → Fin (P.qTriesE.eval n) →
            HashSpec M kStar => firstHit U (G i0) = none := by
        intro G hG
        obtain ⟨i0, hi0⟩ := (Finset.mem_filter.mp hG).2
        exact Finset.mem_biUnion.mpr ⟨i0, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0⟩⟩
      have hPerI : ∀ i0 : Fin (P.tE.eval n),
          2 ^ (P.qExpE.eval n) *
            (Finset.univ.filter fun G : Fin (P.tE.eval n) → Fin (P.qTriesE.eval n) →
              HashSpec M kStar => firstHit U (G i0) = none).card ≤
            (Fintype.card (HashSpec M kStar)) ^ (P.tE.eval n * P.qTriesE.eval n) := by
        intro i0
        let eSp := Equiv.piSplitAt i0
          (fun _ : Fin (P.tE.eval n) => Fin (P.qTriesE.eval n) → HashSpec M kStar)
        have hEqCard : (Finset.univ.filter fun G : Fin (P.tE.eval n) → Fin (P.qTriesE.eval n) →
            HashSpec M kStar => firstHit U (G i0) = none).card =
            (Finset.univ.filter fun f : Fin (P.qTriesE.eval n) → HashSpec M kStar =>
              firstHit U f = none).card *
            Fintype.card ((j : {x : Fin (P.tE.eval n) // x ≠ i0}) →
              Fin (P.qTriesE.eval n) → HashSpec M kStar) := by
          rw [← card_filter_proj_fst]
          refine Finset.card_bij (fun G _ => eSp G) ?_ ?_ ?_
          · intro G hG; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hG).2⟩
          · intro _ _ _ _ h; exact eSp.injective h
          · intro p hp
            refine ⟨eSp.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, eSp.apply_symm_apply p⟩
            simpa [eSp] using (Finset.mem_filter.mp hp).2
        have hTotSp : Fintype.card (Fin (P.qTriesE.eval n) → HashSpec M kStar) *
            Fintype.card ((j : {x : Fin (P.tE.eval n) // x ≠ i0}) →
              Fin (P.qTriesE.eval n) → HashSpec M kStar) =
            (Fintype.card (HashSpec M kStar)) ^ (P.tE.eval n * P.qTriesE.eval n) := by
          rw [← Fintype.card_prod, ← Fintype.card_congr eSp, hCardG]
        have h1 := firstHit_miss_card_le U (P.qExpE.eval n) hEighth
        rw [hEqCard, ← hTotSp]
        have h2 : 2 ^ P.qExpE.eval n *
            (Finset.univ.filter fun f : Fin (P.qTriesE.eval n) → HashSpec M kStar =>
              firstHit U f = none).card ≤
            Fintype.card (Fin (P.qTriesE.eval n) → HashSpec M kStar) := by
          simp only [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          exact h1
        calc 2 ^ P.qExpE.eval n * ((Finset.univ.filter fun f : Fin (P.qTriesE.eval n) →
                HashSpec M kStar => firstHit U f = none).card * _)
            = (2 ^ P.qExpE.eval n * (Finset.univ.filter fun f : Fin (P.qTriesE.eval n) →
                HashSpec M kStar => firstHit U f = none).card) * _ := by ring
          _ ≤ Fintype.card (Fin (P.qTriesE.eval n) → HashSpec M kStar) * _ :=
              Nat.mul_le_mul_right _ h2
      have hSumLe : 2 ^ P.qExpE.eval n * sMiss.card ≤
          P.tE.eval n * (Fintype.card (HashSpec M kStar)) ^ (P.tE.eval n * P.qTriesE.eval n) := by
        calc 2 ^ P.qExpE.eval n * sMiss.card
            ≤ 2 ^ P.qExpE.eval n * ∑ i0 : Fin (P.tE.eval n),
                (Finset.univ.filter fun G : Fin (P.tE.eval n) → Fin (P.qTriesE.eval n) →
                  HashSpec M kStar => firstHit U (G i0) = none).card :=
              Nat.mul_le_mul_left _ ((Finset.card_le_card hUnion).trans Finset.card_biUnion_le)
          _ = ∑ i0 : Fin (P.tE.eval n), 2 ^ P.qExpE.eval n *
                (Finset.univ.filter fun G : Fin (P.tE.eval n) → Fin (P.qTriesE.eval n) →
                  HashSpec M kStar => firstHit U (G i0) = none).card := by rw [Finset.mul_sum]
          _ ≤ ∑ _i0 : Fin (P.tE.eval n),
                (Fintype.card (HashSpec M kStar)) ^ (P.tE.eval n * P.qTriesE.eval n) :=
              Finset.sum_le_sum fun i0 _ => hPerI i0
          _ = P.tE.eval n * (Fintype.card (HashSpec M kStar)) ^ (P.tE.eval n * P.qTriesE.eval n) := by
              simp [Finset.sum_const]
      have hArith : 4 * P.RE.eval n * P.tE.eval n ≤ 2 ^ P.qExpE.eval n := by
        have hQ : P.qExpE.eval n = 2 * M + N + 12 := by
          change 2 * P.ME.eval n + (N + 12) = 2 * M + N + 12; rw [hME]; omega
        have hT : P.tE.eval n = 2 * (N + (M + 8)) + 1 := by
          change 2 * (N + (P.ME.eval n + 8)) + 1 = 2 * (N + (M + 8)) + 1; rw [hME]
        rw [hRE, hT, hQ]; exact kw98_miss_union_arith N M
      have hPos : 0 < 2 ^ P.qExpE.eval n := Nat.pow_pos (by omega)
      have hMul : 2 ^ P.qExpE.eval n * (4 * P.RE.eval n * sMiss.card) ≤
          2 ^ P.qExpE.eval n * (Fintype.card (HashSpec M kStar)) ^ (P.tE.eval n * P.qTriesE.eval n) := by
        calc 2 ^ P.qExpE.eval n * (4 * P.RE.eval n * sMiss.card)
            = (4 * P.RE.eval n) * (2 ^ P.qExpE.eval n * sMiss.card) := by ring
          _ ≤ (4 * P.RE.eval n) * (P.tE.eval n *
                (Fintype.card (HashSpec M kStar)) ^ (P.tE.eval n * P.qTriesE.eval n)) :=
              Nat.mul_le_mul_left _ hSumLe
          _ = (4 * P.RE.eval n * P.tE.eval n) *
                (Fintype.card (HashSpec M kStar)) ^ (P.tE.eval n * P.qTriesE.eval n) := by ring
          _ ≤ 2 ^ P.qExpE.eval n *
                (Fintype.card (HashSpec M kStar)) ^ (P.tE.eval n * P.qTriesE.eval n) :=
              Nat.mul_le_mul_right _ hArith
      exact Nat.le_of_mul_le_mul_left hMul hPos
    have hMajBound : 4 * P.RE.eval n * sMaj.card ≤
        (Fintype.card (HashSpec M kStar)) ^ (P.tE.eval n * P.qTriesE.eval n) := by
      have hBadC := majority_error_implies_sixteenth_bad_extra (extra := extraW) H hNe hkSpec.2.2.1 errFn
      dsimp only at hBadC
      have hBadCard : 8 * 2 ^ extraW * badTups.card ≤ U.card ^ (2 * (N + extraW) + 1) := by
        refine le_trans ?_ hBadC
        refine Nat.mul_le_mul_left _ (le_of_eq (congrArg Finset.card ?_))
        ext hs
        simp only [badTups, U, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨h1, φ, h2, h3⟩
          refine ⟨h1, φ, h2, le_trans h3 (le_of_eq (congrArg Finset.card ?_))⟩
          apply Finset.filter_congr_decidable
        · rintro ⟨h1, φ, h2, h3⟩
          refine ⟨h1, φ, h2, le_trans h3 (le_of_eq (congrArg Finset.card ?_))⟩
          apply Finset.filter_congr_decidable
      have hTupB := firstHit_tuple_bad_bound U hUNe (2 * (N + extraW) + 1) (P.qTriesE.eval n)
        (8 * 2 ^ extraW) badTups
        (fun hs hhs i => Fintype.mem_piFinset.mp (Finset.mem_filter.mp hhs).1 i) hBadCard
      have hTEq : P.tE.eval n = 2 * (N + extraW) + 1 := rfl
      have hArith : 4 * P.RE.eval n ≤ 8 * 2 ^ extraW := by
        have hEx : extraW = M + 8 := by dsimp only [extraW]; rw [hME]
        rw [hRE, hEx]; exact kw98_maj_union_arith M
      calc 4 * P.RE.eval n * sMaj.card
          ≤ 8 * 2 ^ extraW * sMaj.card := Nat.mul_le_mul_right _ hArith
        _ ≤ (Fintype.card (HashSpec M kStar)) ^ (P.tE.eval n * P.qTriesE.eval n) := by
            rw [hTEq]; exact hTupB
    have hGsum : 2 * P.RE.eval n * (Finset.univ.filter badG).card ≤
        Fintype.card (Fin (P.tE.eval n) → Fin (P.qTriesE.eval n) → HashSpec M kStar) := by
      rw [hCardG]
      have hLe : (Finset.univ.filter badG).card ≤ sMiss.card + sMaj.card :=
        (Finset.card_le_card hSubBad).trans (Finset.card_union_le ..)
      have h2 : 2 * (2 * P.RE.eval n * (Finset.univ.filter badG).card) ≤
          2 * (Fintype.card (HashSpec M kStar)) ^ (P.tE.eval n * P.qTriesE.eval n) := by
        calc 2 * (2 * P.RE.eval n * (Finset.univ.filter badG).card)
            = 4 * P.RE.eval n * (Finset.univ.filter badG).card := by ring
          _ ≤ 4 * P.RE.eval n * (sMiss.card + sMaj.card) := Nat.mul_le_mul_left _ hLe
          _ = 4 * P.RE.eval n * sMiss.card + 4 * P.RE.eval n * sMaj.card := Nat.mul_add ..
          _ ≤ _ + _ := Nat.add_le_add hMissBound hMajBound
          _ = 2 * _ := by ring
      exact Nat.le_of_mul_le_mul_left h2 (by omega)
    calc 2 * P.RE.eval n * ((Finset.univ.filter badG).card * Fintype.card BRest)
        = (2 * P.RE.eval n * (Finset.univ.filter badG).card) * Fintype.card BRest := by ring
      _ ≤ _ * Fintype.card BRest := Nat.mul_le_mul_right _ hGsum
  · have hEmpty : (Finset.univ.filter fun c : C => ¬ kw98GoodCoin spec S n H c) = ∅ := by
      ext c; simp [kw98GoodCoin, hNe]
    simp [hEmpty]

/-- Generic last-step unfolding for `runRounds`. -/
private theorem runRounds_snoc {S C : Type} (step : S → C → S) :
    ∀ (d : Nat) (f : Fin (d + 1) → C) (s : S),
      runRounds step s f =
        step (runRounds step s (fun i : Fin d => f i.castSucc)) (f (Fin.last d))
  | 0, _, _ => rfl
  | d + 1, f, s => runRounds_snoc step d (fun i => f i.succ) (step s (f 0))

/-- Generic step-level extraction from `allRoundsGood`. -/
private theorem allRoundsGood_at {S C : Type} (step : S → C → S) (good : S → C → Prop) :
    ∀ (d : Nat) (s : S) (f : Fin d → C),
      allRoundsGood step good s f →
      ∀ (i : Fin d), good (runRounds step s (fun j : Fin i.1 => f ⟨j.1, lt_trans j.2 i.2⟩)) (f i)
  | 0, _, _, _, i => Fin.elim0 i
  | _ + 1, s, f, ⟨h0, hRest⟩, i =>
      Fin.cases h0 (fun i' => allRoundsGood_at step good _ (step s (f 0)) (fun j => f j.succ) hRest i') i

/-- **Köbler–Watanabe Zero-Error `NP`-Oracle Certified Circuit Learner
(`kw98_zppnp_finds_certified_circuit`):**
For any `SelfRedSpec` whose language has polynomial-size circuits (`c : Circuit N`, `c.size ≤ S(N)`),
`kw98LearnerProg spec S` querying the `NP` oracle `kw98Oracle spec S` satisfies:
1. **Unconditional Zero Error:** for EVERY random tape `ρ`, whenever `found = true`, the returned
   majority circuit evaluates identically to `spec.lang` on ALL `N`-bit inputs (and decodes to a
   well-formed `Circuit N` via `Circuit.maj`).
2. **Success Probability `≥ 1/2`:** at least half of all random tapes `ρ` yield `found = true`. -/
theorem kw98_zppnp_finds_certified_circuit (spec : SelfRedSpec) (S : PolyBound) (n : Nat) :
    let P := mkKW98Params spec S
    let N := spec.inLen.eval n
    let Sn := S.eval N
    let m := P.mE.eval n
    let randW := (kw98RandLenExpr P).eval n
    let Mprog := kw98LearnerProg spec S
    -- (1) Unconditional zero error on every coin tape:
    (∀ (x : Word) (ρ : BinVec randW), x.length = n →
      let out := Mprog.eval (kw98Oracle spec S) n (x ++ List.ofFn ρ)
      out.headD false = true →
      (∀ φ : BinVec N, decodeMajEval N Sn m (slicePad out 1 ((kw98MajW P).eval n)) φ =
        spec.lang (List.ofFn φ)) ∧
      ∃ C : Circuit N, C.WellFormed ∧
        ∀ φ : BinVec N, C.eval φ = spec.lang (List.ofFn φ)) ∧
    -- (2) Success probability `≥ 1/2` whenever a size-`≤ S(N)` circuit exists:
    ((∃ c : Circuit N, c.WellFormed ∧ c.size ≤ Sn ∧
        ∀ φ : BinVec N, c.eval φ = spec.lang (List.ofFn φ)) →
      ∀ (x : Word), x.length = n →
        2 ^ randW ≤ 2 * (Finset.univ.filter fun ρ : BinVec randW =>
          (Mprog.eval (kw98Oracle spec S) n (x ++ List.ofFn ρ)).headD false = true).card) := by
  intro P N SnOrig m randW Mprog
  have hSE : P.SE.eval n = SnOrig := mkKW98Params_SE_eval spec S n
  rw [← hSE]
  let Sn := P.SE.eval n
  let tabW := kw98TabW P
  let tupW := kw98TupleW P
  let majW := kw98MajW P
  let rW := kw98RoundW P
  let rEntW := kw98RoundEntriesW P
  let rStW := kw98RoundStW P
  let scStW := kw98ScaleStW P
  let eW := N + 2
  let M := circuitCodeLen N Sn
  have hME : P.ME.eval n = M := circuitCodeLenExpr_eval P.NE P.SE n
  have hKE : P.KE.eval n = M + 1 := by
    change P.ME.eval n + 1 = M + 1; rw [hME]
  have hRE : P.RE.eval n = 11 * (M + 1) := by
    change 11 * (P.ME.eval n + 1) = 11 * (M + 1); rw [hME]
  have hMaxSE : P.maxSE.eval n = 3 * (P.RE.eval n * P.KE.eval n) := rfl
  -- Define pure round transition `roundStep` matching `kw98RoundOracle`:
  let roundStep (rSt : Word) (c : BinVec (rW.eval n)) : Word :=
    slicePad ((kw98RoundOracle spec S).eval (kw98Oracle spec S) n ([] ++ List.ofFn c ++ rSt)) 0
      (rStW.eval n)
  let rSt0 : Word := slicePad [] 0 (rStW.eval n)
  have hLearnerEq : ∀ (x : Word) (ρ : BinVec randW), x.length = n →
      Mprog.eval (kw98Oracle spec S) n (x ++ List.ofFn ρ) =
        slicePad (runRounds roundStep rSt0 (chunkEquiv (P.RE.eval n) (rW.eval n) ρ)) 0
          (1 + majW.eval n) := by
    intro x ρ hxL
    have hInL : (x ++ List.ofFn ρ).length = (PolyExpr.add .varN (kw98RandLenExpr P)).eval n := by
      simp [PolyExpr.eval, hxL, randW]
    dsimp only [Mprog, kw98LearnerProg]
    rw [OracleProg.mapOutput_eval]
    simp only [PolyProg.eval, PolyExpr.eval]
    rw [OracleProg.mapInput_eval _ (.add .varN (kw98RandLenExpr P)) _ _ n _ hInL]
    have hSlρ : slicePad (x ++ List.ofFn ρ) n ((kw98RandLenExpr P).eval n) = List.ofFn ρ := by
      have hR := slicePad_append_right x (List.ofFn ρ)
      rw [hxL, List.length_ofFn] at hR; exact hR
    simp only [PolyProg.eval]
    rw [show PolyExpr.varN.eval n = n from rfl, hSlρ, show (PolyExpr.const 0).eval n = 0 from rfl]
    have hRep := OracleProg.repeat_eval (.const 0) P.RE rW rStW (kw98RoundOracle spec S)
      (kw98Oracle spec S) n [] (List.ofFn ρ) rSt0 rfl List.length_ofFn (slicePad_length ..)
    simp only [List.nil_append] at hRep
    rw [hRep]
    have hFlat : List.ofFn ρ =
        (List.ofFn fun i => List.ofFn (chunkEquiv (P.RE.eval n) (rW.eval n) ρ i)).flatten ++ [] := by
      rw [List.append_nil]; exact list_ofFn_eq_flatten_chunkEquiv (P.RE.eval n) (rW.eval n) ρ
    rw [hFlat]
    have hRun := repeatSpec_of_chunks (kw98RoundOracle spec S) (kw98Oracle spec S) n []
      (rW.eval n) (rStW.eval n) (P.RE.eval n * rW.eval n) (P.RE.eval n)
      (fun i => List.ofFn (chunkEquiv (P.RE.eval n) (rW.eval n) ρ i)) [] rSt0
      (fun _ => List.length_ofFn) (by simp)
    have hEqRun : ∀ (c : Nat) (f : Fin c → BinVec (rW.eval n)) (s : Word),
        runRounds (fun s ch => slicePad ((kw98RoundOracle spec S).eval (kw98Oracle spec S) n
            ([] ++ ch ++ s)) 0 (rStW.eval n)) s (fun i => List.ofFn (f i)) =
          runRounds roundStep s f := by
      intro c; induction c with
      | zero => intro _ _; rfl
      | succ c ih => intro f s; exact ih (fun i => f i.succ) _
    rw [hRun, hEqRun]
  -- Helper unpacking a round-coin block `c : BinVec (rW.eval n)` at scale `kIdx : Fin (P.KE.eval n)`:
  let unpackScaleTuple (c : BinVec (rW.eval n)) (kIdx : Fin (P.KE.eval n)) :
      Fin (P.tE.eval n) → Fin (P.qTriesE.eval n) → BinVec ((kw98HashW P).eval n) :=
    fun i => chunkEquiv (P.qTriesE.eval n) ((kw98HashW P).eval n)
      (chunkEquiv (P.tE.eval n) ((kw98SampleW P).eval n)
        (chunkEquiv (P.KE.eval n) (tupW.eval n) c kIdx) i)
  -- Helper: evaluate one round `roundStep` on `rSt = [found] ++ bestMaj ++ tab` (`ValidTable used`):
  have hRoundStepSpec : ∀ (used : Nat) (found : Bool) (bestMaj tab : Word)
      (c : BinVec (rW.eval n)),
      used + 3 * P.KE.eval n ≤ P.maxSE.eval n →
      bestMaj.length = majW.eval n →
      ValidTable spec n (P.maxSE.eval n) used tab →
      ∃ (found' : Bool) (best' : Word) (newEnts : List Word),
        newEnts.length = 3 * P.KE.eval n ∧
        (∀ e ∈ newEnts, e.length = eW ∧ e.getD 0 false = true ∧
          e.getD (N + 1) false = spec.lang (slicePad e 1 N)) ∧
        roundStep ([found] ++ bestMaj ++ tab) c =
          [found'] ++ best' ++
            slicePad (tab ++ newEnts.flatten) (3 * P.KE.eval n * eW) (tabW.eval n) ∧
        best'.length = majW.eval n ∧
        (found = true → found' = true) ∧
        ((found = true → spec.Consistent n (decodeMajEval N Sn m bestMaj)) →
          (found' = true → spec.Consistent n (decodeMajEval N Sn m best'))) ∧
        (found' = false → ∀ (kIdx : Fin (P.KE.eval n)),
          let k := kIdx.1 + 1
          let H : Finset (BinVec M) :=
            Finset.univ.filter fun z => tableConsistent N Sn (P.maxSE.eval n) tab z
          let U : Finset (HashSpec M k) := Finset.univ.filter fun h => HasUniqueHit h H
          ∀ hs : Fin (P.tE.eval n) → HashSpec M k,
            (∀ i, firstHit U (fun j => unpackHashSpec M k (List.ofFn (unpackScaleTuple c kIdx i j))) =
              some (hs i)) →
            ∃ (zs : Fin (P.tE.eval n) → BinVec M),
              (∀ i, Isolates (hs i) H (zs i)) ∧
              ∃ e ∈ newEnts,
                majBool (fun i : Fin (2 * m + 1) =>
                  decodeCircuitEval N Sn (zs i) (wordToBinVec N (slicePad e 1 N))) ≠
                  spec.lang (slicePad e 1 N)) := by
    intro used found bestMaj tab c hCap hbestL hTabV
    have htabL : tab.length = tabW.eval n := hTabV.length_eq
    let rSt := [found] ++ bestMaj ++ tab
    have hrStL : rSt.length = rStW.eval n := by
      simp only [rSt, rStW, kw98RoundStW, PolyExpr.eval, List.length_append, List.length_singleton]
      rw [hbestL, htabL]; dsimp only [majW, tabW]; omega
    let inW := PolyExpr.add rW rStW
    have hInL : (List.ofFn c ++ rSt).length = inW.eval n := by
      simp [inW, PolyExpr.eval, hrStL]
    let km0 := slicePad [true] 0 (P.KE.eval n)
    let cur0 := slicePad [false, true] 0 (P.KE.eval n)
    let new0 := slicePad [] 0 (rEntW.eval n)
    let sc0 := [found] ++ bestMaj ++ km0 ++ cur0 ++ new0
    have hsc0L : sc0.length = scStW.eval n := by
      simp only [sc0, scStW, kw98ScaleStW, PolyExpr.eval, List.length_append, List.length_singleton,
        km0, cur0, new0, slicePad_length, hbestL]
      dsimp only [majW, rEntW]; omega
    -- Unfold `kw98RoundOracle` via `OracleProg.seq_eval`, `mapInput_eval`, `repeat_eval`:
    let scaleStep (s ch : Word) : Word :=
      slicePad ((kw98ProbeScaleOracle spec S).eval (kw98Oracle spec S) n (tab ++ ch ++ s)) 0
        (scStW.eval n)
    have hRepOut :
        let repOut := runRounds scaleStep sc0
          (fun kIdx : Fin (P.KE.eval n) => List.ofFn (chunkEquiv (P.KE.eval n) (tupW.eval n) c kIdx))
        roundStep rSt c =
          slicePad repOut 0 1 ++ slicePad repOut 1 (majW.eval n) ++
            slicePad (tab ++ slicePad repOut (1 + (majW.eval n + (P.KE.eval n + P.KE.eval n)))
              (rEntW.eval n)) (rEntW.eval n) (tabW.eval n) := by
      intro repOut
      let ρE := PolyProg.slice (.const 0) rW
      let foundE := PolyProg.slice rW (.const 1)
      let bestE := PolyProg.slice (.add rW (.const 1)) majW
      let tabE := PolyProg.slice (.add rW (.add (.const 1) majW)) tabW
      let km0P := PolyProg.comp (.constBits [true]) (.slice (.const 0) P.KE)
      let cur0P := PolyProg.comp (.constBits [false, true]) (.slice (.const 0) P.KE)
      let new0P := PolyProg.comp (.constBits []) (.slice (.const 0) rEntW)
      let scInitP := PolyProg.concat foundE (.concat bestE (.concat km0P (.concat cur0P new0P)))
      let repM := (OracleProg.repeat tabW P.KE tupW scStW (kw98ProbeScaleOracle spec S)).mapInput
        (.concat tabE (.concat ρE scInitP)) inW
      let outF := PolyProg.slice inW (.const 1)
      let outB := PolyProg.slice (.add inW (.const 1)) majW
      let outNew := PolyProg.slice (.add inW (.add (.const 1) (.add majW (.add P.KE P.KE)))) rEntW
      let nextTab := PolyProg.comp (.concat tabE outNew) (.slice rEntW tabW)
      let postM := OracleProg.pure (kw98QueryLenExpr P) (.concat outF (.concat outB nextTab))
      change slicePad ((OracleProg.seq inW scStW repM postM).eval (kw98Oracle spec S) n
        ([] ++ List.ofFn c ++ rSt)) 0 (rStW.eval n) = _
      rw [List.nil_append, OracleProg.seq_eval inW scStW repM postM rfl _ n _ hInL,
        OracleProg.pure_eval]
      have hSlc : slicePad (List.ofFn c ++ rSt) 0 (rW.eval n) = List.ofFn c :=
        slicePad_left_eq List.length_ofFn
      have hSlF : slicePad (List.ofFn c ++ rSt) (rW.eval n) 1 = [found] := by
        have hre : List.ofFn c ++ rSt = List.ofFn c ++ ([found] ++ (bestMaj ++ tab)) := by
          simp [rSt, List.append_assoc]
        rw [hre]; exact slicePad_midR List.length_ofFn rfl
      have hSlB : slicePad (List.ofFn c ++ rSt) (rW.eval n + 1) (majW.eval n) = bestMaj := by
        have h1 : (List.ofFn c ++ [found]).length = rW.eval n + 1 := by simp
        have hre : List.ofFn c ++ rSt = (List.ofFn c ++ [found]) ++ (bestMaj ++ tab) := by
          simp [rSt, List.append_assoc]
        rw [hre]; exact slicePad_midR h1 hbestL
      have hSlT : slicePad (List.ofFn c ++ rSt) (rW.eval n + (1 + majW.eval n)) (tabW.eval n) = tab := by
        have h1 : (List.ofFn c ++ [found] ++ bestMaj).length = rW.eval n + (1 + majW.eval n) := by
          simp [hbestL]; omega
        have hre : List.ofFn c ++ rSt = (List.ofFn c ++ [found] ++ bestMaj) ++ tab := by
          simp [rSt, List.append_assoc]
        rw [hre]; have hR := slicePad_append_right (List.ofFn c ++ [found] ++ bestMaj) tab
        rw [h1, htabL] at hR; exact hR
      have hRepEq : ((OracleProg.repeat tabW P.KE tupW scStW (kw98ProbeScaleOracle spec S)).mapInput
          (.concat (.slice (.add rW (.add (.const 1) majW)) tabW)
            (.concat (.slice (.const 0) rW)
              (.concat (.slice rW (.const 1))
                (.concat (.slice (.add rW (.const 1)) majW)
                  (.concat (.comp (.constBits [true]) (.slice (.const 0) P.KE))
                    (.concat (.comp (.constBits [false, true]) (.slice (.const 0) P.KE))
                      (.comp (.constBits []) (.slice (.const 0) rEntW)))))))) inW).eval
            (kw98Oracle spec S) n (List.ofFn c ++ rSt) = repOut := by
        rw [OracleProg.mapInput_eval _ inW _ _ n _ hInL]
        simp only [PolyProg.eval, PolyExpr.eval, hSlc, hSlF, hSlB, hSlT]
        have hAssoc : tab ++ (List.ofFn c ++ ([found] ++ (bestMaj ++ (km0 ++ (cur0 ++ new0))))) =
            tab ++ List.ofFn c ++ sc0 := by simp [sc0, km0, cur0, new0, List.append_assoc]
        have hcLen : (List.ofFn c).length = P.KE.eval n * tupW.eval n := List.length_ofFn
        rw [hAssoc, OracleProg.repeat_eval tabW P.KE tupW scStW (kw98ProbeScaleOracle spec S)
          (kw98Oracle spec S) n tab (List.ofFn c) sc0 htabL hcLen hsc0L]
        have hFlat := list_ofFn_eq_flatten_chunkEquiv (P.KE.eval n) (tupW.eval n) c
        rw [show List.ofFn c =
            (List.ofFn fun kIdx => List.ofFn (chunkEquiv (P.KE.eval n) (tupW.eval n) c kIdx)).flatten ++ [] by
          rw [List.append_nil]; exact hFlat]
        exact repeatSpec_of_chunks (kw98ProbeScaleOracle spec S) (kw98Oracle spec S) n tab
          (tupW.eval n) (scStW.eval n) (P.KE.eval n * tupW.eval n) (P.KE.eval n)
          (fun kIdx => List.ofFn (chunkEquiv (P.KE.eval n) (tupW.eval n) c kIdx)) [] sc0
          (fun _ => List.length_ofFn) (by simp)
      rw [hRepEq]
      have hRepLen : repOut.length = scStW.eval n :=
        runRounds_len_eq scaleStep (scStW.eval n) (fun _ _ => slicePad_length ..) _ _ _ hsc0L
      have hRepL : (slicePad repOut 0 (scStW.eval n)).length = scStW.eval n := slicePad_length ..
      have hRepSelf : slicePad repOut 0 (scStW.eval n) = repOut := by
        have hS := slicePad_self repOut; rw [hRepLen] at hS; exact hS
      rw [hRepSelf]
      set buf := (List.ofFn c ++ rSt) ++ repOut
      have hTabB : slicePad buf (rW.eval n + (1 + majW.eval n)) (tabW.eval n) = tab := by
        have h1 : (List.ofFn c ++ [found] ++ bestMaj).length = rW.eval n + (1 + majW.eval n) := by
          simp [hbestL]; omega
        have hre : buf = (List.ofFn c ++ [found] ++ bestMaj) ++ (tab ++ repOut) := by
          simp [buf, rSt, List.append_assoc]
        rw [hre]; exact slicePad_midR h1 htabL
      have hOutSub : ∀ off len, off + len ≤ scStW.eval n →
          slicePad buf (inW.eval n + off) len = slicePad repOut off len := by
        intro off len hol
        have hR := slicePad_append_right (List.ofFn c ++ rSt) repOut
        rw [hInL, hRepLen] at hR
        apply List.ext_getElem; · simp
        intro i hi _; have hi' : i < len := by simpa using hi
        have hAt := congrArg (fun l => l.getD (off + i) false) hR
        rw [kw98p_getD_lt _ _ (by simp; omega)] at hAt
        simp only [slicePad, List.getElem_map, List.getElem_range] at hAt ⊢
        rw [show inW.eval n + off + i = inW.eval n + (off + i) by omega, hAt]
      have hF1 := hOutSub 0 1 (by simp only [scStW, kw98ScaleStW, PolyExpr.eval]; omega)
      have hB1 := hOutSub 1 (majW.eval n) (by simp only [scStW, kw98ScaleStW, PolyExpr.eval, majW]; omega)
      have hN1 := hOutSub (1 + (majW.eval n + (P.KE.eval n + P.KE.eval n))) (rEntW.eval n)
        (by simp only [scStW, kw98ScaleStW, PolyExpr.eval, majW, rEntW]; omega)
      simp only [outF, outB, nextTab, tabE, outNew, PolyProg.eval, PolyExpr.eval, Nat.add_zero] at hF1 ⊢
      rw [hF1, hB1, hTabB, hN1]
      have hOutL : (slicePad repOut 0 1 ++ (slicePad repOut 1 (majW.eval n) ++
          slicePad (tab ++ slicePad repOut (1 + (majW.eval n + (P.KE.eval n + P.KE.eval n)))
            (rEntW.eval n)) (rEntW.eval n) (tabW.eval n))).length = rStW.eval n := by
        simp [rStW, kw98RoundStW, PolyExpr.eval, majW, tabW]
      have hS := slicePad_self (slicePad repOut 0 1 ++ (slicePad repOut 1 (majW.eval n) ++
        slicePad (tab ++ slicePad repOut (1 + (majW.eval n + (P.KE.eval n + P.KE.eval n)))
          (rEntW.eval n)) (rEntW.eval n) (tabW.eval n)))
      rw [hOutL] at hS; simpa [List.append_assoc] using hS
    -- Now induct over the `K` inner scale steps!
    have hScan : ∀ (rem : Nat) (kDone : Nat) (f0 : Bool) (b0 km cur : Word) (accEnts : List Word)
        (chunks : Fin rem → BinVec (tupW.eval n)),
        kDone + rem = P.KE.eval n →
        b0.length = majW.eval n →
        km.length = P.KE.eval n →
        cur.length = P.KE.eval n →
        accEnts.length = 3 * kDone →
        (∀ e ∈ accEnts, e.length = eW ∧ e.getD 0 false = true ∧
          e.getD (N + 1) false = spec.lang (slicePad e 1 N)) →
        (∀ r < P.KE.eval n, km.getD r false = decide (r < kDone + 1)) →
        (∀ r < P.KE.eval n, cur.getD r false = decide (r = kDone + 1)) →
        let newBuf := slicePad [] 0 ((P.KE.eval n - kDone) * (3 * eW)) ++ accEnts.flatten
        let res := runRounds scaleStep ([f0] ++ b0 ++ km ++ cur ++ newBuf)
          (fun i => List.ofFn (chunks i))
        ∃ (f' : Bool) (b' km' cur' : Word) (tailEnts : List Word),
          tailEnts.length = 3 * rem ∧
          (∀ e ∈ tailEnts, e.length = eW ∧ e.getD 0 false = true ∧
            e.getD (N + 1) false = spec.lang (slicePad e 1 N)) ∧
          res = [f'] ++ b' ++ km' ++ cur' ++ (accEnts ++ tailEnts).flatten ∧
          b'.length = majW.eval n ∧
          km'.length = P.KE.eval n ∧
          cur'.length = P.KE.eval n ∧
          (f0 = true → f' = true) ∧
          ((f0 = true → spec.Consistent n (decodeMajEval N Sn m b0)) →
            (f' = true → spec.Consistent n (decodeMajEval N Sn m b'))) ∧
          (f' = false → ∀ (i : Fin rem),
            let k := kDone + i.1 + 1
            let H : Finset (BinVec M) :=
              Finset.univ.filter fun z => tableConsistent N Sn (P.maxSE.eval n) tab z
            let U : Finset (HashSpec M k) := Finset.univ.filter fun h => HasUniqueHit h H
            let Fi := fun tIdx => chunkEquiv (P.qTriesE.eval n) ((kw98HashW P).eval n)
              (chunkEquiv (P.tE.eval n) ((kw98SampleW P).eval n) (chunks i) tIdx)
            ∀ hs : Fin (P.tE.eval n) → HashSpec M k,
              (∀ tIdx, firstHit U (fun j => unpackHashSpec M k (List.ofFn (Fi tIdx j))) =
                some (hs tIdx)) →
              ∃ (zs : Fin (P.tE.eval n) → BinVec M),
                (∀ tIdx, Isolates (hs tIdx) H (zs tIdx)) ∧
                ∃ e ∈ tailEnts,
                  majBool (fun tIdx : Fin (2 * m + 1) =>
                    decodeCircuitEval N Sn (zs tIdx) (wordToBinVec N (slicePad e 1 N))) ≠
                    spec.lang (slicePad e 1 N)) := by
      intro rem
      induction rem with
      | zero =>
        intro kDone f0 b0 km cur accEnts chunks hSum hb0 hkm0 hcur0 hAccL hAccV hKm0 hCur0
        have hkFull : kDone = P.KE.eval n := by omega
        refine ⟨f0, b0, km, cur, [], rfl, by simp, ?_, hb0, hkm0, hcur0, id, id, fun _ i => Fin.elim0 i⟩
        simp [runRounds, hkFull, slicePad]
      | succ rem ih =>
        intro kDone f0 b0 km cur accEnts chunks hSum hb0 hkm0 hcur0 hAccL hAccV hKm0 hCur0
        have hAccFlatL : accEnts.flatten.length = kDone * (3 * eW) := by
          rw [flatten_length_eq accEnts eW (fun u hu => (hAccV u hu).1), hAccL]; ring
        have hNewBufL : (slicePad [] 0 ((P.KE.eval n - kDone) * (3 * eW)) ++ accEnts.flatten).length =
            rEntW.eval n := by
          have hNE : P.NE.eval n = N := rfl
          simp only [List.length_append, slicePad_length, hAccFlatL, rEntW, kw98RoundEntriesW,
            kw98TripleW, kw98EntryW, PolyExpr.eval, hNE, eW]
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        let F0 := fun tIdx => chunkEquiv (P.qTriesE.eval n) ((kw98HashW P).eval n)
          (chunkEquiv (P.tE.eval n) ((kw98SampleW P).eval n) (chunks 0) tIdx)
        have hCh0Eq : List.ofFn (chunks 0) =
            List.ofFn ((chunkEquiv (P.tE.eval n) ((kw98SampleW P).eval n)).symm fun i =>
              (chunkEquiv (P.qTriesE.eval n) ((kw98HashW P).eval n)).symm (F0 i)) := by
          congr 1; apply (chunkEquiv (P.tE.eval n) ((kw98SampleW P).eval n)).injective
          have hA := (chunkEquiv (P.tE.eval n) ((kw98SampleW P).eval n)).apply_symm_apply
            (fun i => (chunkEquiv (P.qTriesE.eval n) ((kw98HashW P).eval n)).symm (F0 i))
          rw [hA]; funext i
          exact ((chunkEquiv (P.qTriesE.eval n) ((kw98HashW P).eval n)).symm_apply_apply _).symm
        obtain ⟨f1, b1, km1, cur1, eStar, e0, e1, hProbeEq, hb1L, hkm1L, hcur1L,
            hKm1At, hCur1At, hMonoF, hZero1, hEntsV, hBad1⟩ :=
          kw98ProbeScaleOracle_eval spec S n (kDone + 1) tab F0 f0 b0 km cur
            (slicePad [] 0 ((P.KE.eval n - kDone) * (3 * eW)) ++ accEnts.flatten)
            (by omega) (by dsimp only [P] at hSum; omega) htabL hb0 hkm0 hcur0 hNewBufL hKm0 hCur0
        have hNewShift : slicePad ((slicePad [] 0 ((P.KE.eval n - kDone) * (3 * eW)) ++ accEnts.flatten) ++
            (eStar ++ (e0 ++ e1))) (3 * eW) (rEntW.eval n) =
            slicePad [] 0 ((P.KE.eval n - (kDone + 1)) * (3 * eW)) ++ (accEnts ++ [eStar, e0, e1]).flatten := by
          have hSplitZ : slicePad [] 0 ((P.KE.eval n - kDone) * (3 * eW)) =
              slicePad [] 0 (3 * eW) ++ slicePad [] 0 ((P.KE.eval n - (kDone + 1)) * (3 * eW)) := by
            rw [show (P.KE.eval n - kDone) * (3 * eW) =
                3 * eW + (P.KE.eval n - (kDone + 1)) * (3 * eW) by
              have h2 : P.KE.eval n - kDone = 1 + (P.KE.eval n - (kDone + 1)) := by omega
              rw [h2, Nat.add_mul, Nat.one_mul]]
            exact slicePad_nil_split ..
          have hE1L : eStar.length = eW := (hEntsV eStar (by simp)).1
          have hE2L : e0.length = eW := (hEntsV e0 (by simp)).1
          have hE3L : e1.length = eW := (hEntsV e1 (by simp)).1
          have hRhsL : (slicePad [] 0 ((P.KE.eval n - (kDone + 1)) * (3 * eW)) ++
              (accEnts ++ [eStar, e0, e1]).flatten).length = rEntW.eval n := by
            simp only [List.length_append, slicePad_length, List.flatten_append, List.flatten_cons,
              List.flatten_nil, List.append_nil, hAccFlatL, hE1L, hE2L, hE3L, rEntW,
              kw98RoundEntriesW, kw98TripleW, kw98EntryW, PolyExpr.eval, eW]
            have h1 : P.KE.eval n - (kDone + 1) + kDone + 1 = P.KE.eval n := by omega
            calc (P.KE.eval n - (kDone + 1)) * (3 * (N + 2)) +
                  (kDone * (3 * (N + 2)) + (N + 2 + (N + 2 + (N + 2))))
                = (P.KE.eval n - (kDone + 1) + kDone + 1) * (3 * (N + 2)) := by ring
              _ = P.KE.eval n * (3 * (N + 2)) := by rw [h1]
          rw [hSplitZ]
          have hRe : (slicePad [] 0 (3 * eW) ++ slicePad [] 0 ((P.KE.eval n - (kDone + 1)) * (3 * eW)) ++
              accEnts.flatten) ++ (eStar ++ (e0 ++ e1)) =
              slicePad [] 0 (3 * eW) ++ (slicePad [] 0 ((P.KE.eval n - (kDone + 1)) * (3 * eW)) ++
                (accEnts ++ [eStar, e0, e1]).flatten) := by
            simp [List.append_assoc, List.flatten_append]
          rw [hRe]
          have hR := slicePad_append_right (slicePad [] 0 (3 * eW))
            (slicePad [] 0 ((P.KE.eval n - (kDone + 1)) * (3 * eW)) ++ (accEnts ++ [eStar, e0, e1]).flatten)
          rw [slicePad_length, hRhsL] at hR; exact hR
        have hStepEq : scaleStep ([f0] ++ b0 ++ km ++ cur ++
            (slicePad [] 0 ((P.KE.eval n - kDone) * (3 * eW)) ++ accEnts.flatten)) (List.ofFn (chunks 0)) =
            [f1] ++ b1 ++ km1 ++ cur1 ++
              (slicePad [] 0 ((P.KE.eval n - (kDone + 1)) * (3 * eW)) ++ (accEnts ++ [eStar, e0, e1]).flatten) := by
          dsimp only [scaleStep]
          rw [hCh0Eq, hProbeEq]
          have hSh : slicePad ((slicePad [] 0 ((P.KE.eval n - kDone) * (3 * eW)) ++ accEnts.flatten) ++
              (eStar ++ (e0 ++ e1))) (3 * ((mkKW98Params spec S).NE.eval n + 2))
              ((kw98RoundEntriesW (mkKW98Params spec S)).eval n) =
              slicePad [] 0 ((P.KE.eval n - (kDone + 1)) * (3 * eW)) ++ (accEnts ++ [eStar, e0, e1]).flatten :=
            hNewShift
          rw [hSh]
          have hL : ([f1] ++ b1 ++ km1 ++ cur1 ++
              (slicePad [] 0 ((P.KE.eval n - (kDone + 1)) * (3 * eW)) ++ (accEnts ++ [eStar, e0, e1]).flatten)).length =
              scStW.eval n := by
            have hE1L : eStar.length = eW := (hEntsV eStar (by simp)).1
            have hE2L : e0.length = eW := (hEntsV e0 (by simp)).1
            have hE3L : e1.length = eW := (hEntsV e1 (by simp)).1
            have hNE : P.NE.eval n = N := rfl
            simp only [scStW, kw98ScaleStW, PolyExpr.eval, List.length_append, List.length_singleton,
              slicePad_length, List.flatten_append, List.flatten_cons, List.flatten_nil,
              List.append_nil, hb1L, hkm1L, hcur1L, hAccFlatL, hE1L, hE2L, hE3L,
              kw98RoundEntriesW, kw98TripleW, kw98EntryW, hNE, eW]
            have h1 : P.KE.eval n - (kDone + 1) + kDone + 1 = P.KE.eval n := by omega
            have h2 : (P.KE.eval n - (kDone + 1)) * (3 * (N + 2)) +
                (kDone * (3 * (N + 2)) + (N + 2 + (N + 2 + (N + 2)))) =
                P.KE.eval n * (3 * (N + 2)) := by
              calc _ = (P.KE.eval n - (kDone + 1) + kDone + 1) * (3 * (N + 2)) := by ring
                _ = P.KE.eval n * (3 * (N + 2)) := by rw [h1]
            linarith [h2]
          have hS := slicePad_self ([f1] ++ b1 ++ km1 ++ cur1 ++
            (slicePad [] 0 ((P.KE.eval n - (kDone + 1)) * (3 * eW)) ++ (accEnts ++ [eStar, e0, e1]).flatten))
          rw [hL] at hS; exact hS
        have hRec := ih (kDone + 1) f1 b1 km1 cur1 (accEnts ++ [eStar, e0, e1])
          (fun i => chunks i.succ) (by omega) hb1L hkm1L hcur1L (by simp [hAccL]; omega)
          (fun e he => by
            rcases List.mem_append.mp he with h1 | h2
            · exact hAccV e h1
            · exact hEntsV e h2)
          hKm1At hCur1At
        obtain ⟨f', b', km', cur', tailEnts, hTL, hTV, hResEq, hb'L, hkm'L, hcur'L,
            hMonoRec, hZeroRec, hBadRec⟩ := hRec
        have hF1FalseOfF'False : f' = false → f1 = false := by
          intro hF'
          cases hf1 : f1
          · rfl
          · exact absurd (hMonoRec hf1) (by rw [hF']; simp)
        refine ⟨f', b', km', cur', [eStar, e0, e1] ++ tailEnts,
          by rw [List.length_append, hTL]; dsimp only [List.length_cons, List.length_nil]; omega,
          fun e he => by
            rcases List.mem_append.mp he with h1 | h2
            · exact hEntsV e h1
            · exact hTV e h2,
          ?_, hb'L, hkm'L, hcur'L,
          fun h0 => hMonoRec (hMonoF h0).1,
          fun hZ => hZeroRec (hZero1 hZ), fun hF' i => ?_⟩
        · simp only [runRounds]
          rw [hStepEq, hResEq]; simp only [List.append_assoc]
        · refine Fin.cases ?_ (fun i' => ?_) i
          · dsimp only; intro hs hHits
            obtain ⟨zs, hzIso, e, heMem, hDis⟩ := hBad1 (hF1FalseOfF'False hF') hs hHits
            exact ⟨zs, hzIso, e, List.mem_append_left _ heMem, hDis⟩
          · dsimp only; intro hs hHits
            have hRecAt := hBadRec hF' i'
            dsimp only at hRecAt
            have hEqK : kDone + 1 + i'.1 + 1 = kDone + i'.succ.1 + 1 := by simp; omega
            generalize hkG : kDone + 1 + i'.1 + 1 = k1 at hRecAt hEqK
            subst hEqK
            obtain ⟨zs, hzIso, e, heMem, hDis⟩ := hRecAt hs hHits
            exact ⟨zs, hzIso, e, List.mem_append_right _ heMem, hDis⟩
    have hKm0At : ∀ r < P.KE.eval n, km0.getD r false = decide (r < 1) := by
      intro r hr
      rw [kw98p_getD_lt _ _ (by simp [km0, hr])]
      simp only [km0, slicePad, List.getElem_map, List.getElem_range, Nat.zero_add]
      cases r <;> simp
    have hCur0At : ∀ r < P.KE.eval n, cur0.getD r false = decide (r = 1) := by
      intro r hr
      rw [kw98p_getD_lt _ _ (by simp [cur0, hr])]
      simp only [cur0, slicePad, List.getElem_map, List.getElem_range, Nat.zero_add]
      match r with
      | 0 => simp
      | 1 => simp
      | r' + 2 => simp
    have hInitBuf : slicePad [] 0 ((P.KE.eval n - 0) * (3 * eW)) ++ ([] : List Word).flatten = new0 := by
      have hNE : P.NE.eval n = N := rfl
      simp [new0, rEntW, kw98RoundEntriesW, kw98TripleW, kw98EntryW, PolyExpr.eval, hNE, eW]
    obtain ⟨f', b', km', cur', newEnts, hNL, hNV, hResEq, hb'L, hkm'L, hcur'L,
        hMonoR, hZeroR, hBadR⟩ :=
      hScan (P.KE.eval n) 0 found bestMaj km0 cur0 [] (chunkEquiv (P.KE.eval n) (tupW.eval n) c)
        (by omega) hbestL (slicePad_length ..) (slicePad_length ..) rfl (by simp) hKm0At hCur0At
    rw [hInitBuf] at hResEq
    have hNewFlatL : newEnts.flatten.length = rEntW.eval n := by
      have hNE : P.NE.eval n = N := rfl
      rw [flatten_length_eq newEnts eW (fun u hu => (hNV u hu).1), hNL]
      simp only [rEntW, kw98RoundEntriesW, kw98TripleW, kw98EntryW, PolyExpr.eval, hNE, eW]; ring
    refine ⟨f', b', newEnts, hNL, hNV, ?_, hb'L, hMonoR, hZeroR, fun hF' kIdx => ?_⟩
    · rw [hRepOut, hResEq, List.nil_append]
      have hSlF' : slicePad ([f'] ++ b' ++ km' ++ cur' ++ newEnts.flatten) 0 1 = [f'] := by
        have hre : [f'] ++ b' ++ km' ++ cur' ++ newEnts.flatten =
            [f'] ++ (b' ++ km' ++ cur' ++ newEnts.flatten) := by simp [List.append_assoc]
        rw [hre]; exact slicePad_left_eq rfl
      have hSlB' : slicePad ([f'] ++ b' ++ km' ++ cur' ++ newEnts.flatten) 1 (majW.eval n) = b' := by
        have hre : [f'] ++ b' ++ km' ++ cur' ++ newEnts.flatten =
            [f'] ++ (b' ++ (km' ++ cur' ++ newEnts.flatten)) := by simp [List.append_assoc]
        rw [hre]; exact slicePad_midR rfl hb'L
      have hSlN' : slicePad ([f'] ++ b' ++ km' ++ cur' ++ newEnts.flatten)
          (1 + (majW.eval n + (P.KE.eval n + P.KE.eval n))) (rEntW.eval n) = newEnts.flatten := by
        have h1 : ([f'] ++ b' ++ km' ++ cur').length =
            1 + (majW.eval n + (P.KE.eval n + P.KE.eval n)) := by
          simp [hb'L, hkm'L, hcur'L]; omega
        have hR := slicePad_append_right ([f'] ++ b' ++ km' ++ cur') newEnts.flatten
        rw [h1, hNewFlatL] at hR; exact hR
      rw [hSlF', hSlB', hSlN']
      have hREntEq : rEntW.eval n = 3 * P.KE.eval n * eW := by
        have hNE : P.NE.eval n = N := rfl
        simp only [rEntW, kw98RoundEntriesW, kw98TripleW, kw98EntryW, PolyExpr.eval, hNE, eW]; ring
      rw [hREntEq]
    · have hAt := hBadR hF' kIdx
      dsimp only at hAt ⊢
      have hEq0 : 0 + kIdx.1 + 1 = kIdx.1 + 1 := Nat.zero_add _ ▸ rfl
      generalize hk0 : 0 + kIdx.1 + 1 = k0 at hAt hEq0
      subst hEq0; exact hAt
  -- Initial round state `rSt0 = [false] ++ 0^{majW} ++ 0^{tabW}`:
  have hInitSplit : rSt0 = [false] ++ slicePad [] 0 (majW.eval n) ++ slicePad [] 0 (tabW.eval n) := by
    apply List.ext_getElem
    · simp [rSt0, rStW, kw98RoundStW, PolyExpr.eval, majW, tabW]; omega
    · intro i hi _
      have h1 : ([false] ++ slicePad [] 0 (majW.eval n)).length = 1 + majW.eval n := by simp; omega
      simp only [rSt0, slicePad, List.getElem_map, List.getElem_range]
      by_cases h0 : i = 0
      · subst h0; simp
      · by_cases hlt : i < 1 + majW.eval n
        · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
          simp
        · rw [List.getElem_append_right (by simp; omega)]; simp
  -- Induction over `r ≤ R` rounds tracking `(found, bestMaj, tab)` and zero-error preservation:
  have hRoundsZeroErr : ∀ (r : Nat) (used : Nat) (f0 : Bool) (b0 tab0 : Word)
      (cs : Fin r → BinVec (rW.eval n)),
      used + r * (3 * P.KE.eval n) ≤ P.maxSE.eval n →
      b0.length = majW.eval n →
      ValidTable spec n (P.maxSE.eval n) used tab0 →
      (f0 = true → spec.Consistent n (decodeMajEval N Sn m b0)) →
      ∃ (fR : Bool) (bR tabR : Word),
        runRounds roundStep ([f0] ++ b0 ++ tab0) cs = [fR] ++ bR ++ tabR ∧
        bR.length = majW.eval n ∧
        ValidTable spec n (P.maxSE.eval n) (used + r * (3 * P.KE.eval n)) tabR ∧
        (fR = true → spec.Consistent n (decodeMajEval N Sn m bR)) := by
    intro r; induction r with
    | zero =>
      intro used f0 b0 tab0 _ _ hb0 hTab0 hZ0
      exact ⟨f0, b0, tab0, rfl, hb0, by simpa using hTab0, hZ0⟩
    | succ r ih =>
      intro used f0 b0 tab0 cs hCap hb0 hTab0 hZ0
      have hCap1 : used + 3 * P.KE.eval n ≤ P.maxSE.eval n := by
        rw [Nat.succ_mul] at hCap; omega
      obtain ⟨f1, b1, newEnts, hNL, hNV, hStepEq, hb1L, _, hZ1, _⟩ :=
        hRoundStepSpec used f0 b0 tab0 (cs 0) hCap1 hb0 hTab0
      have hPush := validTable_push_entries spec n Sn (P.maxSE.eval n) used tab0 newEnts
        hTab0 (by omega) hNV
      have hTab1V : ValidTable spec n (P.maxSE.eval n) (used + 3 * P.KE.eval n)
          (slicePad (tab0 ++ newEnts.flatten) (3 * P.KE.eval n * eW) (tabW.eval n)) := by
        have hP1 := hPush.1
        have hTabEq : tabW.eval n = P.maxSE.eval n * eW := rfl
        rw [hTabEq]; rwa [hNL] at hP1
      obtain ⟨fR, bR, tabR, hRecEq, hbRL, hTabRV, hZR⟩ :=
        ih (used + 3 * P.KE.eval n) f1 b1 _ (fun i => cs i.succ)
          (by rw [Nat.succ_mul] at hCap; omega) hb1L hTab1V (hZ1 hZ0)
      refine ⟨fR, bR, tabR, ?_, hbRL, ?_, hZR⟩
      · simp only [runRounds, hStepEq, hRecEq]
      · have hEq : used + 3 * P.KE.eval n + r * (3 * P.KE.eval n) =
            used + (r + 1) * (3 * P.KE.eval n) := by ring
        rwa [hEq] at hTabRV
  constructor
  · -- Part (1): Unconditional zero error on every coin tape `ρ`:
    intro x ρ hxL
    dsimp only
    rw [hLearnerEq x ρ hxL, hInitSplit]
    obtain ⟨fR, bR, tabR, hRunEq, hbRL, hTabRV, hZR⟩ :=
      hRoundsZeroErr (P.RE.eval n) 0 false (slicePad [] 0 (majW.eval n))
        (slicePad [] 0 (tabW.eval n)) (chunkEquiv (P.RE.eval n) (rW.eval n) ρ)
        (by rw [hMaxSE]; ring_nf; exact le_rfl) (slicePad_length ..)
        (validTable_zero spec n (P.maxSE.eval n)) (fun h => by cases h)
    rw [hRunEq]
    have hOutEq : slicePad ([fR] ++ bR ++ tabR) 0 (1 + majW.eval n) = [fR] ++ bR := by
      have h1 : ([fR] ++ bR).length = 1 + majW.eval n := by simp [hbRL]; omega
      exact slicePad_left_eq h1
    rw [hOutEq]
    intro hHead
    have hfT : fR = true := by simpa using hHead
    have hCons : spec.Consistent n (decodeMajEval N Sn m bR) := hZR hfT
    have hSlB : slicePad ([fR] ++ bR) 1 (majW.eval n) = bR := by
      have hR := slicePad_append_right [fR] bR; rw [hbRL] at hR; exact hR
    rw [hSlB]
    have hEqLang : ∀ φ : BinVec N, decodeMajEval N Sn m bR φ = spec.lang (List.ofFn φ) :=
      (spec.consistent_iff_eq_lang n (decodeMajEval N Sn m bR)).mp hCons
    refine ⟨hEqLang, ?_⟩
    let cs : List (Circuit N) :=
      List.ofFn fun i : Fin (2 * m + 1) => decodeCircuit N Sn (unpackCircuitTuple N Sn (2 * m + 1) bR i)
    refine ⟨Circuit.maj cs, ?_, ?_⟩
    · exact (Circuit.maj_spec cs (fun c hc => by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc
        exact (decodeCircuit_wf N Sn _).1)).1
    · intro φ
      rw [(Circuit.maj_spec cs (fun c hc => by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc
        exact (decodeCircuit_wf N Sn _).1)).2.2 φ, ← hEqLang φ]
      simp only [cs, decodeMajEval, List.getElem_ofFn, decodeCircuit_eval, majBool]
      have hLen : (List.ofFn fun i : Fin (2 * m + 1) =>
          decodeCircuit N Sn (unpackCircuitTuple N Sn (2 * m + 1) bR i)).length = 2 * m + 1 :=
        List.length_ofFn
      have hCard : (Finset.univ.filter fun i : Fin (List.ofFn fun i : Fin (2 * m + 1) =>
            decodeCircuit N Sn (unpackCircuitTuple N Sn (2 * m + 1) bR i)).length =>
            decodeCircuitEval N Sn (unpackCircuitTuple N Sn (2 * m + 1) bR ⟨i.1, by omega⟩) φ = true).card =
          (Finset.univ.filter fun i : Fin (2 * m + 1) =>
            decodeCircuitEval N Sn (unpackCircuitTuple N Sn (2 * m + 1) bR i) φ = true).card := by
        refine Finset.card_bij (fun i _ => ⟨i.1, by omega⟩) ?_ ?_ ?_
        · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
        · intro i1 _ i2 _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro j hj
          exact ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, rfl⟩
      rw [hCard, hLen]
  · -- Part (2): Success probability `≥ 1/2` whenever a size-`≤ Sn` circuit exists:
    rintro ⟨cStar, hcWf, hcSz, hcEv⟩ x hxL
    let zStar : BinVec M := encodeCircuit N Sn cStar
    let tabOf (rSt : Word) : Word := slicePad rSt (1 + majW.eval n) (tabW.eval n)
    let HOf (rSt : Word) : Finset (BinVec M) :=
      Finset.univ.filter fun z : BinVec M => tableConsistent N Sn (P.maxSE.eval n) (tabOf rSt) z
    let errFn (φ : BinVec N) (z : BinVec M) : Bool := decodeCircuitEval N Sn z φ != spec.lang (List.ofFn φ)
    -- Per-round good-coin predicate depending ONLY on `HOf rSt`:
    let goodRound (rSt : Word) (c : BinVec (rW.eval n)) : Prop :=
      kw98GoodCoin spec S n (HOf rSt) c
    -- Bound per-round bad coins: `2 * R * badRound ≤ |C|`:
    let C := BinVec (rW.eval n)
    let badNum := Fintype.card C / (2 * P.RE.eval n)
    have hPerRound : ∀ rSt : Word,
        2 * P.RE.eval n * (Finset.univ.filter fun c : C => ¬ goodRound rSt c).card ≤
          Fintype.card C := fun rSt => kw98_perRound_bad_bound spec S n (HOf rSt)
    -- Apply `adaptive_rounds_bad_card_le` across `R` rounds:
    have hBadAllLe : 2 * (Finset.univ.filter fun ρs : Fin (P.RE.eval n) → C =>
        ¬ allRoundsGood roundStep goodRound rSt0 ρs).card ≤ (Fintype.card C) ^ (P.RE.eval n) := by
      have hStepLe : ∀ rSt : Word,
          (Finset.univ.filter fun c : C => ¬ goodRound rSt c).card ≤ badNum := by
        intro rSt
        have h1 := hPerRound rSt
        exact Nat.le_div_iff_mul_le (by rw [hRE]; omega) |>.mpr (by rw [Nat.mul_comm]; exact h1)
      have hAdapt := adaptive_rounds_bad_card_le roundStep goodRound badNum hStepLe (P.RE.eval n) rSt0
      have h2RBad : 2 * (P.RE.eval n * badNum) ≤ Fintype.card C := by
        have h1 := Nat.mul_div_le (Fintype.card C) (2 * P.RE.eval n)
        calc 2 * (P.RE.eval n * badNum) = 2 * P.RE.eval n * badNum := by ring
          _ ≤ Fintype.card C := h1
      have hCPos : 0 < Fintype.card C := Fintype.card_pos
      have hMul : Fintype.card C * (2 * (Finset.univ.filter fun ρs : Fin (P.RE.eval n) → C =>
          ¬ allRoundsGood roundStep goodRound rSt0 ρs).card) ≤
          Fintype.card C * (Fintype.card C) ^ (P.RE.eval n) := by
        calc Fintype.card C * (2 * (Finset.univ.filter fun ρs : Fin (P.RE.eval n) → C =>
                ¬ allRoundsGood roundStep goodRound rSt0 ρs).card)
            = 2 * (Fintype.card C * (Finset.univ.filter fun ρs : Fin (P.RE.eval n) → C =>
                ¬ allRoundsGood roundStep goodRound rSt0 ρs).card) := by ring
          _ ≤ 2 * (P.RE.eval n * badNum * (Fintype.card C) ^ (P.RE.eval n)) :=
              Nat.mul_le_mul_left 2 hAdapt
          _ = (2 * (P.RE.eval n * badNum)) * (Fintype.card C) ^ (P.RE.eval n) := by ring
          _ ≤ Fintype.card C * (Fintype.card C) ^ (P.RE.eval n) := Nat.mul_le_mul_right _ h2RBad
      exact Nat.le_of_mul_le_mul_left hMul hCPos
    -- Deterministic exhaustion: `allRoundsGood → found_R = true`:
    have hGoodImpliesFound : ∀ ρs : Fin (P.RE.eval n) → C,
        allRoundsGood roundStep goodRound rSt0 ρs →
        (runRounds roundStep rSt0 ρs).headD false = true := by
      intro ρs hAllGood
      by_contra hNotT
      -- Build the shrinking table trajectory `stAt r` (`0 ≤ r ≤ R`) via prefix of `ρs`:
      let pref (r : Nat) (hr : r ≤ P.RE.eval n) : Fin r → C := fun i => ρs ⟨i.1, lt_of_lt_of_le i.2 hr⟩
      let stAt (r : Nat) : Word :=
        if hr : r ≤ P.RE.eval n then runRounds roundStep rSt0 (pref r hr) else rSt0
      have hStepAt : ∀ (r : Nat) (hr : r < P.RE.eval n),
          stAt (r + 1) = roundStep (stAt r) (ρs ⟨r, hr⟩) := by
        intro r hr
        have hr1 : r + 1 ≤ P.RE.eval n := hr
        have hr0 : r ≤ P.RE.eval n := Nat.le_of_lt hr
        simp only [stAt, hr1, hr0, ↓reduceDIte]
        exact runRounds_snoc roundStep r (pref (r + 1) hr1) rSt0
      have hGoodAt : ∀ (r : Nat) (hr : r < P.RE.eval n), goodRound (stAt r) (ρs ⟨r, hr⟩) := by
        intro r hr
        have hr0 : r ≤ P.RE.eval n := Nat.le_of_lt hr
        simp only [stAt, hr0, ↓reduceDIte]
        exact allRoundsGood_at roundStep goodRound (P.RE.eval n) rSt0 ρs hAllGood ⟨r, hr⟩
      -- Track `stAt r = [f_r] ++ b_r ++ tab_r` with `ValidTable (r * 3K)` for all `r ≤ R`:
      have hDecomp : ∀ (r : Nat) (hr : r ≤ P.RE.eval n),
          ∃ (fr : Bool) (br tabr : Word),
            stAt r = [fr] ++ br ++ tabr ∧
            br.length = majW.eval n ∧
            ValidTable spec n (P.maxSE.eval n) (r * (3 * P.KE.eval n)) tabr := by
        intro r hr
        simp only [stAt, hr, ↓reduceDIte]
        rw [hInitSplit]
        obtain ⟨fr, br, tabr, hEq, hbL, hTV, _⟩ :=
          hRoundsZeroErr r 0 false (slicePad [] 0 (majW.eval n))
            (slicePad [] 0 (tabW.eval n)) (pref r hr)
            (by rw [hMaxSE]; have := Nat.mul_le_mul_right (3 * P.KE.eval n) hr; linarith)
            (slicePad_length ..) (validTable_zero spec n (P.maxSE.eval n)) (fun h => by cases h)
        exact ⟨fr, br, tabr, hEq, hbL, by simpa using hTV⟩
      -- Since final head is `false` and `found` is monotone, every `stAt r` has `fr = false`:
      have hFoundFalse : ∀ (r : Nat) (hr : r ≤ P.RE.eval n), (stAt r).headD false = false := by
        intro r hr
        cases h0 : (stAt r).headD false
        · rfl
        · exfalso
          have hStayR : ∀ (d : Nat) (hd : r + d ≤ P.RE.eval n), (stAt (r + d)).headD false = true := by
            intro d; induction d with
            | zero => intro _; exact h0
            | succ d ih =>
              intro hd
              have hPrev := ih (by omega)
              obtain ⟨fr, br, tabr, hEq, hbL, hTV⟩ := hDecomp (r + d) (by omega)
              have hFrT : fr = true := by rw [hEq] at hPrev; simpa using hPrev
              rw [show r + (d + 1) = (r + d) + 1 by omega, hStepAt (r + d) (by omega), hEq, hFrT]
              obtain ⟨fNext, _, _, _, _, hSEq, _, hMonoNext, _, _⟩ :=
                hRoundStepSpec ((r + d) * (3 * P.KE.eval n)) true br tabr (ρs ⟨r + d, by omega⟩)
                  (by rw [hMaxSE]; have := Nat.mul_le_mul_right (3 * P.KE.eval n) hd; linarith)
                  hbL hTV
              rw [hSEq, hMonoNext rfl]; rfl
          have hEnd := hStayR (P.RE.eval n - r) (by omega)
          have hEqEnd : stAt (r + (P.RE.eval n - r)) = runRounds roundStep rSt0 ρs := by
            have h1 : r + (P.RE.eval n - r) = P.RE.eval n := by omega
            rw [h1]; simp only [stAt, le_refl, ↓reduceDIte]; rfl
          rw [hEqEnd] at hEnd; exact hNotT hEnd
      -- Shrinking step: `16 * |H(stAt (r + 1))| ≤ 15 * |H(stAt r)|` for all `r < R`:
      let hCard (r : Nat) : Nat := (HOf (stAt r)).card
      have hShrink : ∀ r < P.RE.eval n, 16 * hCard (r + 1) ≤ 15 * hCard r := by
        intro r hr
        obtain ⟨fr, br, tabr, hEqR, hbrL, hTabRV⟩ := hDecomp r (by omega)
        have hTabOfR : tabOf (stAt r) = tabr := by
          dsimp only [tabOf]; rw [hEqR]
          have h1 : ([fr] ++ br).length = 1 + majW.eval n := by simp [hbrL]; omega
          have hR := slicePad_append_right ([fr] ++ br) tabr
          rw [h1, hTabRV.length_eq] at hR; exact hR
        have hzInR : zStar ∈ HOf (stAt r) := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [hTabOfR]
          exact encodeCircuit_tableConsistent spec n Sn (P.maxSE.eval n) (r * (3 * P.KE.eval n))
            tabr hTabRV cStar hcWf hcSz hcEv
        have hNeR : (HOf (stAt r)).Nonempty := ⟨zStar, hzInR⟩
        have hGoodR := hGoodAt r hr hNeR
        set kStar := Classical.choose (exists_hash_scale_match (HOf (stAt r)) hNeR)
        have hkSpec := Classical.choose_spec (exists_hash_scale_match (HOf (stAt r)) hNeR)
        let kIdx : Fin (P.KE.eval n) := ⟨kStar - 1, by omega⟩
        obtain ⟨f1, b1, newEnts, hNL, hNV, hStepEq, hb1L, _, _, hBadAt⟩ :=
          hRoundStepSpec (r * (3 * P.KE.eval n)) fr br tabr (ρs ⟨r, hr⟩)
            (by rw [hMaxSE]; have := Nat.mul_le_mul_right (3 * P.KE.eval n) hr; linarith)
            hbrL hTabRV
        have hSt1 : stAt (r + 1) = [f1] ++ b1 ++
            slicePad (tabr ++ newEnts.flatten) (3 * P.KE.eval n * eW) (tabW.eval n) := by
          rw [hStepAt r hr, hEqR, hStepEq]
        have hf1False : f1 = false := by
          have hF := hFoundFalse (r + 1) (by omega)
          rw [hSt1] at hF; simpa using hF
        have hTabOf1 : tabOf (stAt (r + 1)) =
            slicePad (tabr ++ newEnts.flatten) (3 * P.KE.eval n * eW) (tabW.eval n) := by
          dsimp only [tabOf]; rw [hSt1]
          have h1 : ([f1] ++ b1).length = 1 + majW.eval n := by simp [hb1L]; omega
          have hR := slicePad_append_right ([f1] ++ b1)
            (slicePad (tabr ++ newEnts.flatten) (3 * P.KE.eval n * eW) (tabW.eval n))
          rw [h1, slicePad_length] at hR; exact hR
        -- Extract the `firstHit` witnesses `hs` from `hGoodR.1`:
        have hAllSome : ∀ i, ∃ h, firstHit (Finset.univ.filter fun h => HasUniqueHit h (HOf (stAt r)))
            (fun j => unpackHashSpec M kStar (List.ofFn (unpackScaleTuple (ρs ⟨r, hr⟩) kIdx i j))) = some h := by
          intro i
          cases hO : firstHit (Finset.univ.filter fun h => HasUniqueHit h (HOf (stAt r)))
              (fun j => unpackHashSpec M kStar (List.ofFn (unpackScaleTuple (ρs ⟨r, hr⟩) kIdx i j))) with
          | none => exact absurd hO (hGoodR.1 i)
          | some h => exact ⟨h, rfl⟩
        choose hs hHits using hAllSome
        have hkEq : kIdx.1 + 1 = kStar := by simp [kIdx]; omega
        have hBadK : ∀ (k' : Nat) (hk' : kIdx.1 + 1 = k')
            (hs' : Fin (P.tE.eval n) → HashSpec M k'),
            (∀ i, firstHit (Finset.univ.filter fun h =>
                HasUniqueHit h (Finset.univ.filter fun z => tableConsistent N Sn (P.maxSE.eval n) tabr z))
                (fun j => unpackHashSpec M k' (List.ofFn (unpackScaleTuple (ρs ⟨r, hr⟩) kIdx i j))) =
                some (hs' i)) →
            ∃ (zs : Fin (P.tE.eval n) → BinVec M),
              (∀ i, Isolates (hs' i)
                (Finset.univ.filter fun z => tableConsistent N Sn (P.maxSE.eval n) tabr z) (zs i)) ∧
              ∃ e ∈ newEnts,
                majBool (fun i : Fin (2 * m + 1) =>
                  decodeCircuitEval N Sn (zs i) (wordToBinVec N (slicePad e 1 N))) ≠
                  spec.lang (slicePad e 1 N) := by
          intro k' hk'
          subst hk'
          exact hBadAt hf1False kIdx
        obtain ⟨zs, hzIso, eBad, heBadMem, hDis⟩ :=
          hBadK kStar hkEq hs (fun i => by have h1 := hHits i; simpa only [HOf, hTabOfR] using h1)
        let φBad : BinVec N := wordToBinVec N (slicePad eBad 1 N)
        have hPhiBadEq : List.ofFn φBad = slicePad eBad 1 N :=
          list_ofFn_wordToBinVec_eq (slicePad_length ..)
        -- Majority disagrees on `φBad`, so `≥ m + 1` of `zs i` err on `φBad`:
        have hManyErr : m + 1 ≤ (Finset.univ.filter fun i : Fin (2 * m + 1) =>
            ∃ z ∈ HOf (stAt r), Isolates (hs i) (HOf (stAt r)) z ∧ errFn φBad z = true).card := by
          have hMajNe : majBool (fun i : Fin (2 * m + 1) => decodeCircuitEval N Sn (zs i) φBad) =
              !(spec.lang (List.ofFn φBad)) := by
            rw [hPhiBadEq]
            cases h1 : majBool (fun i : Fin (2 * m + 1) => decodeCircuitEval N Sn (zs i) φBad) <;>
              cases h2 : spec.lang (slicePad eBad 1 N)
            · exact absurd (h1.trans h2.symm) hDis
            · rfl
            · rfl
            · exact absurd (h1.trans h2.symm) hDis
          have hMajCnt := (majBool_eq_iff (fun i : Fin (2 * m + 1) => decodeCircuitEval N Sn (zs i) φBad)
            (!(spec.lang (List.ofFn φBad)))).mp hMajNe
          refine le_trans hMajCnt (Finset.card_le_card fun i hi => ?_)
          have hEqB := (Finset.mem_filter.mp hi).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, zs i, ?_, ?_, ?_⟩
          · have hI := hzIso i
            have hM1 : zs i ∈ Finset.univ.filter fun z => tableConsistent N Sn (P.maxSE.eval n) tabr z := hI.1
            simp only [HOf, hTabOfR]; exact hM1
          · have hI := hzIso i
            simpa only [HOf, hTabOfR] using hI
          · simp only [errFn, hEqB]; cases spec.lang (List.ofFn φBad) <;> rfl
        -- By `hGoodR.2`, `φBad` MUST have `|H| < 16 * |B_{φBad}|`:
        have hLargeB : (HOf (stAt r)).card <
            16 * ((HOf (stAt r)).filter fun z => errFn φBad z = true).card := by
          by_contra hLe
          push Not at hLe
          apply hGoodR.2
          refine ⟨hs, hHits, fun i => firstHit_eq_some_mem (hHits i), φBad, hLe, hManyErr⟩
        -- By `validTable_push_entries`, `H(stAt (r + 1)) ⊆ H(stAt r) \ B_{φBad}`:
        have hPush := validTable_push_entries spec n Sn (P.maxSE.eval n) (r * (3 * P.KE.eval n))
          tabr newEnts hTabRV
          (by rw [hNL, hMaxSE]; have := Nat.mul_le_mul_right (3 * P.KE.eval n) hr; linarith) hNV
        have hSubDiff : HOf (stAt (r + 1)) ⊆
            HOf (stAt r) \ ((HOf (stAt r)).filter fun z => errFn φBad z = true) := by
          intro z hz
          have hz1 : tableConsistent N Sn (P.maxSE.eval n)
              (slicePad (tabr ++ newEnts.flatten) (newEnts.length * eW) (P.maxSE.eval n * eW)) z := by
            have hT := (Finset.mem_filter.mp hz).2
            rw [hTabOf1] at hT
            have hTabEq : tabW.eval n = P.maxSE.eval n * eW := rfl
            rw [hTabEq] at hT
            rwa [hNL]
          have hzOld : z ∈ HOf (stAt r) := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            rw [hTabOfR]; exact hPush.2.1 z hz1
          have hzAgree : decodeCircuitEval N Sn z φBad = spec.lang (List.ofFn φBad) := by
            rw [hPhiBadEq]; exact hPush.2.2 eBad heBadMem z hz1
          refine Finset.mem_sdiff.mpr ⟨hzOld, fun hB => ?_⟩
          have hErr := (Finset.mem_filter.mp hB).2
          simp only [errFn, hzAgree, bne_self_eq_false] at hErr; cases hErr
        have hCardDiff : (HOf (stAt (r + 1))).card +
            ((HOf (stAt r)).filter fun z => errFn φBad z = true).card ≤ (HOf (stAt r)).card := by
          have h1 := Finset.card_le_card hSubDiff
          have h2 := Finset.card_sdiff_add_card_eq_card
            (Finset.filter_subset (fun z => errFn φBad z = true) (HOf (stAt r)))
          omega
        dsimp only [hCard]
        omega
      -- Apply `fifteen_sixteenths_rounds_exhaust` to derive `hCard R = 0`, contradicting `zStar ∈ H(stAt R)`:
      have hH0Le : hCard 0 ≤ 2 ^ M := by
        calc (HOf (stAt 0)).card ≤ (Finset.univ : Finset (BinVec M)).card := Finset.card_le_univ _
          _ = 2 ^ M := by simp [Fintype.card_pi, Fintype.card_bool]
      have hZeroEnd : hCard (11 * (M + 1)) = 0 :=
        fifteen_sixteenths_rounds_exhaust M hCard hH0Le (fun r hr => hShrink r (by omega))
      obtain ⟨fEnd, bEnd, tabEnd, hEqEnd, hbrEnd, hTabEndV⟩ := hDecomp (P.RE.eval n) le_rfl
      have hTabOfEnd : tabOf (stAt (P.RE.eval n)) = tabEnd := by
        dsimp only [tabOf]; rw [hEqEnd]
        have h1 : ([fEnd] ++ bEnd).length = 1 + majW.eval n := by simp [hbrEnd]; omega
        have hR := slicePad_append_right ([fEnd] ++ bEnd) tabEnd
        rw [h1, hTabEndV.length_eq] at hR; exact hR
      have hzEnd : zStar ∈ HOf (stAt (P.RE.eval n)) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [hTabOfEnd]
        exact encodeCircuit_tableConsistent spec n Sn (P.maxSE.eval n) _ tabEnd hTabEndV cStar hcWf hcSz hcEv
      have hPosEnd : 0 < hCard (P.RE.eval n) := Finset.card_pos.mpr ⟨zStar, hzEnd⟩
      rw [hRE] at hPosEnd; omega
    -- Transfer `allRoundsGood` count from `Fin R → C` back to `BinVec randW`:
    let eRand : BinVec randW ≃ (Fin (P.RE.eval n) → C) := chunkEquiv (P.RE.eval n) (rW.eval n)
    have hGoodCard : (Finset.univ.filter fun ρs : Fin (P.RE.eval n) → C =>
        allRoundsGood roundStep goodRound rSt0 ρs).card ≤
        (Finset.univ.filter fun ρ : BinVec randW =>
          (Mprog.eval (kw98Oracle spec S) n (x ++ List.ofFn ρ)).headD false = true).card := by
      refine Finset.card_le_card_of_injOn eRand.symm ?_ (fun _ _ _ _ h => eRand.symm.injective h)
      intro ρs hρs
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [hLearnerEq x (eRand.symm ρs) hxL]
      have hCh : chunkEquiv (P.RE.eval n) (rW.eval n) (eRand.symm ρs) = ρs := eRand.apply_symm_apply ρs
      rw [hCh, headD_slicePad_zero]
      exact hGoodImpliesFound ρs (Finset.mem_filter.mp hρs).2
    have hCompCard : (Finset.univ.filter fun ρs : Fin (P.RE.eval n) → C =>
        allRoundsGood roundStep goodRound rSt0 ρs).card +
        (Finset.univ.filter fun ρs : Fin (P.RE.eval n) → C =>
          ¬ allRoundsGood roundStep goodRound rSt0 ρs).card =
        (Fintype.card C) ^ (P.RE.eval n) := by
      have hDisj : Disjoint
          (Finset.univ.filter fun ρs : Fin (P.RE.eval n) → C => allRoundsGood roundStep goodRound rSt0 ρs)
          (Finset.univ.filter fun ρs : Fin (P.RE.eval n) → C => ¬ allRoundsGood roundStep goodRound rSt0 ρs) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
      have hUn : (Finset.univ.filter fun ρs : Fin (P.RE.eval n) → C => allRoundsGood roundStep goodRound rSt0 ρs) ∪
          (Finset.univ.filter fun ρs : Fin (P.RE.eval n) → C => ¬ allRoundsGood roundStep goodRound rSt0 ρs) =
          Finset.univ := by
        ext ρs; simp [em]
      rw [← Finset.card_union_of_disjoint hDisj, hUn, Finset.card_univ, Fintype.card_pi,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hPowEq : 2 ^ randW = (Fintype.card C) ^ (P.RE.eval n) := by
      have h1 : Fintype.card (BinVec randW) = Fintype.card (Fin (P.RE.eval n) → C) :=
        Fintype.card_congr eRand
      simpa [Fintype.card_pi, Fintype.card_bool] using h1
    omega

/-- Specialization of `kw98_zppnp_finds_certified_circuit` to `satSelfRedSpec` (`3-CNF SAT`):
whenever `satLang` has size-`≤ S(cnfWordLen n)` circuits, `kw98LearnerProg satSelfRedSpec S`
finds a zero-error certified `SAT` circuit with probability `≥ 1/2`. -/
theorem kw98_zppnp_finds_certified_sat_circuit (S : PolyBound) (n : Nat) :
    let P := mkKW98Params satSelfRedSpec S
    let N := satSelfRedSpec.inLen.eval n
    let Sn := S.eval N
    let m := P.mE.eval n
    let randW := (kw98RandLenExpr P).eval n
    let Mprog := kw98LearnerProg satSelfRedSpec S
    (∀ (x : Word) (ρ : BinVec randW), x.length = n →
      let out := Mprog.eval (kw98Oracle satSelfRedSpec S) n (x ++ List.ofFn ρ)
      out.headD false = true →
      (∀ φ : BinVec N, decodeMajEval N Sn m (slicePad out 1 ((kw98MajW P).eval n)) φ =
        satLang (List.ofFn φ)) ∧
      ∃ C : Circuit N, C.WellFormed ∧
        ∀ φ : BinVec N, C.eval φ = satLang (List.ofFn φ)) ∧
    ((∃ c : Circuit N, c.WellFormed ∧ c.size ≤ Sn ∧
        ∀ φ : BinVec N, c.eval φ = satLang (List.ofFn φ)) →
      ∀ (x : Word), x.length = n →
        2 ^ randW ≤ 2 * (Finset.univ.filter fun ρ : BinVec randW =>
          (Mprog.eval (kw98Oracle satSelfRedSpec S) n (x ++ List.ofFn ρ)).headD false = true).card) :=
  kw98_zppnp_finds_certified_circuit satSelfRedSpec S n

/-! ## Section 2: Flagship Theorem 1 (`NP ⊆ P/poly ⇒ Σ_2^P ⊆ ZPP^{NP} ⇒ PH = ZPP^{NP}`)

Composes `kw98LearnerProg` on `prefixSelfRedSpec V w₁ w₂` with one `NP` oracle query checking
whether there exists a `Σ_2^P` existential witness `y₁` whose certified `prefixLang` circuit
outputs `false` (equivalently `∀ y₂, V(x, y₁, y₂) = true`). -/

/-- Prefixes every oracle query of `M` with a fixed tag bit `tag`, increasing `queryLen` by `1`. -/
def OracleProg.tagQuery (tag : Bool) (M : OracleProg) : OracleProg :=
  { queryCount := M.queryCount
    queryLen := .add (.const 1) M.queryLen
    stateLen := M.stateLen
    initProg := M.initProg
    queryProg := .concat (.constBits [tag]) (.comp M.queryProg (.slice (.const 0) M.queryLen))
    stepProg := M.stepProg
    outProg := M.outProg }

/-- Exact semantics of `OracleProg.tagQuery`: whenever `O₂ ([tag] ++ q) = O₁ q` on all
`M.queryLen.eval n`-bit queries `q`, `(M.tagQuery tag).eval O₂ n xs = M.eval O₁ n xs`. -/
theorem OracleProg.tagQuery_eval (tag : Bool) (M : OracleProg) (O₁ O₂ : Lang) (n : Nat)
    (xs : Word) (hO : ∀ q : Word, q.length = M.queryLen.eval n → O₂ ([tag] ++ q) = O₁ q) :
    (M.tagQuery tag).eval O₂ n xs = M.eval O₁ n xs := by
  have hLoop : ∀ k s, oracleLoopAux (M.tagQuery tag) O₂ n xs k s =
      oracleLoopAux M O₁ n xs k s := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro s
      simp only [oracleLoopAux, OracleProg.tagQuery, PolyProg.eval, PolyExpr.eval]
      set q := slicePad (M.queryProg.eval n (xs ++ s)) 0 (M.queryLen.eval n)
      have hqL : ([tag] ++ q).length = 1 + M.queryLen.eval n := by simp [q]; omega
      have hSelf := slicePad_self ([tag] ++ q)
      rw [hqL] at hSelf
      rw [hSelf, hO q (slicePad_length ..)]
      exact ih _
  unfold OracleProg.eval
  dsimp only
  rw [hLoop]
  rfl

/-- Inner `NP` decision query for `Σ_2^P` collapse: given `x (n) ++ zs (majW) ++ pad` (with
`findSplit P.qPadB w.length = some n`), accepts iff there exists `y₁ : BinVec (w₁(n))` on which
the majority circuit encoded by `zs` evaluates `prefixLang` at `(x, y₁, 0^{w₂}, 0^{w₂})` to
`false`. -/
def kw98Sigma2FinalInner (V : PolyProg) (w₁ w₂ S : PolyBound) : Lang := fun w =>
  let spec := prefixSelfRedSpec V w₁ w₂
  let P := mkKW98Params spec S
  match findSplit P.qPadB w.length with
  | none => false
  | some n =>
    let N := prefixWordLen w₁ w₂ n
    let Sn := P.SE.eval n
    let m := P.mE.eval n
    let x := slicePad w 0 n
    let zs := slicePad w n ((kw98MajW P).eval n)
    decide (∃ y₁ : BinVec (w₁.eval n),
      decodeMajEval N Sn m zs (wordToBinVec N (slicePad (x ++ List.ofFn y₁) 0 N)) = false)

/-- `kw98Sigma2FinalInner V w₁ w₂ S` lies in `InNP` via `PolyProg.onSplit` and
`evalMajCircuitsProg`. -/
theorem kw98Sigma2FinalInner_inNP (V : PolyProg) (w₁ w₂ S : PolyBound) :
    InNP (kw98Sigma2FinalInner V w₁ w₂ S) := by
  let spec := prefixSelfRedSpec V w₁ w₂
  let P := mkKW98Params spec S
  let xE := PolyProg.slice (.const 0) .varN
  let zsE := PolyProg.slice .varN (kw98MajW P)
  let y1E := PolyProg.slice (kw98QueryBodyLenExpr P) w₁.toPolyExpr
  let phiE := PolyProg.comp (.concat xE y1E) (.slice (.const 0) P.NE)
  let verifP := PolyProg.bitNot (.comp (.concat zsE phiE) (evalMajCircuitsProg P.NE P.SE P.mE))
  refine ⟨.onSplit P.qPadB [w₁] verifP, w₁, fun w => ?_⟩
  simp only [kw98Sigma2FinalInner]
  cases hsp : findSplit P.qPadB w.length with
  | none => simp [PolyProg.acceptsAt, PolyProg.eval, hsp]
  | some n =>
    dsimp only
    rw [decide_eq_true_eq]
    simp only [PolyProg.acceptsAt, PolyProg.eval, hsp, List.headD_cons]
    have hwLen : w.length = n + P.qPadB.eval n :=
      ((findSplit_eq_some_iff P.qPadB w.length n).mp hsp).symm
    have hMajLe : (kw98MajW P).eval n ≤ P.qPadB.eval n := by
      have h := kw98_body_le_qPadB spec S n
      change P.tE.eval n * P.ME.eval n ≤ P.qPadB.eval n
      dsimp only [P]; omega
    have hw1Le : w₁.eval n ≤ w₁.eval w.length := w₁.eval_mono (by omega)
    have hEvalY : ∀ y : BinVec (w₁.eval w.length),
        (verifP.eval n (slicePad (w ++ List.ofFn y) 0 w.length ++
          unpackSplitBlocks n w.length [w₁] w.length (w ++ List.ofFn y))).headD false = true ↔
          decodeMajEval (prefixWordLen w₁ w₂ n) (P.SE.eval n) (P.mE.eval n)
            (slicePad w n ((kw98MajW P).eval n))
            (wordToBinVec (prefixWordLen w₁ w₂ n)
              (slicePad (slicePad w 0 n ++
                List.ofFn (fun j : Fin (w₁.eval n) => y ⟨j.1, lt_of_lt_of_le j.2 hw1Le⟩))
                0 (prefixWordLen w₁ w₂ n))) = false := by
      intro y
      let yT : BinVec (w₁.eval n) := fun j => y ⟨j.1, lt_of_lt_of_le j.2 hw1Le⟩
      have hHead : slicePad (w ++ List.ofFn y) 0 w.length = w := slicePad_append_left ..
      have hTail : unpackSplitBlocks n w.length [w₁] w.length (w ++ List.ofFn y) = List.ofFn yT := by
        simp only [unpackSplitBlocks, List.append_nil]
        apply List.ext_getElem; · simp [yT]
        intro i hi _; have hi' : i < w₁.eval n := by simpa using hi
        have hiy : i < (List.ofFn y).length := by simp; exact lt_of_lt_of_le hi' hw1Le
        simp only [slicePad, List.getElem_map, List.getElem_range, List.getElem_ofFn, yT]
        rw [kw98p_getD_lt _ _ (by simp only [List.length_append, List.length_ofFn] at hiy ⊢; omega),
          List.getElem_append_right (by omega)]
        simp
      rw [hHead, hTail]
      set buf := w ++ List.ofFn yT
      have hSx : slicePad buf 0 n = slicePad w 0 n := by
        apply List.ext_getElem; · simp
        intro i hi _; have hi' : i < n := by simpa using hi
        simp only [slicePad, List.getElem_map, List.getElem_range, Nat.zero_add, buf]
        rw [kw98p_getD_lt _ _ (by simp; omega), List.getElem_append_left (by omega),
          kw98p_getD_lt _ _ (by omega)]
      have hSzs : slicePad buf n ((kw98MajW P).eval n) = slicePad w n ((kw98MajW P).eval n) := by
        apply List.ext_getElem; · simp
        intro i hi _; have hi' : i < (kw98MajW P).eval n := by simpa using hi
        simp only [slicePad, List.getElem_map, List.getElem_range, buf]
        rw [kw98p_getD_lt _ _ (by simp; omega), List.getElem_append_left (by omega),
          kw98p_getD_lt _ _ (by omega)]
      have hSy1 : slicePad buf (n + P.qPadB.eval n) (w₁.eval n) = List.ofFn yT := by
        have h1 := slicePad_append_right w (List.ofFn yT)
        simpa [buf, hwLen] using h1
      have hZsL : (slicePad w n ((kw98MajW P).eval n)).length =
          (2 * P.mE.eval n + 1) * circuitCodeLen (P.NE.eval n) (P.SE.eval n) := by
        rw [slicePad_length]
        change (2 * P.mE.eval n + 1) * (circuitCodeLenExpr P.NE P.SE).eval n = _
        rw [circuitCodeLenExpr_eval P.NE P.SE n]
      have hMajEv := evalMajCircuitsProg_eval_word P.NE P.SE P.mE n
        (slicePad w n ((kw98MajW P).eval n))
        (slicePad (slicePad w 0 n ++ List.ofFn yT) 0 (P.NE.eval n)) hZsL (slicePad_length ..)
      have hNE : P.NE.eval n = prefixWordLen w₁ w₂ n := prefixWordLenExpr_eval w₁ w₂ n
      simp only [verifP, phiE, xE, zsE, y1E, kw98QueryBodyLenExpr, PolyProg.eval, PolyExpr.eval,
        PolyBound.eval_toPolyExpr, hSx, hSzs, hSy1, hMajEv, List.map_cons, List.map_nil,
        List.headD_cons, Bool.not_eq_true']
      generalize P.NE.eval n = N' at hNE ⊢
      subst hNE; exact Iff.rfl
    constructor
    · rintro ⟨y₁, hy₁⟩
      let yExt : BinVec (w₁.eval w.length) := fun j =>
        if hj : j.1 < w₁.eval n then y₁ ⟨j.1, hj⟩ else false
      refine ⟨yExt, (hEvalY yExt).mpr ?_⟩
      have hEqY : (fun j : Fin (w₁.eval n) => yExt ⟨j.1, lt_of_lt_of_le j.2 hw1Le⟩) = y₁ := by
        funext j; simp [yExt, j.2]
      rwa [hEqY]
    · rintro ⟨y, hy⟩
      exact ⟨fun j => y ⟨j.1, lt_of_lt_of_le j.2 hw1Le⟩, (hEvalY y).mp hy⟩

/-- Two-branch `NP` oracle combining the learner's `kw98Oracle` (leading tag `false`) and the
final `Σ_2^P` existential check `kw98Sigma2FinalInner` (leading tag `[true, false, false]`). -/
def kw98Sigma2Oracle (V : PolyProg) (w₁ w₂ S : PolyBound) : Lang :=
  let spec := prefixSelfRedSpec V w₁ w₂
  let finalPad := taggedUnionLang 2
    (fun i : Fin 4 => if i.1 = 0 then kw98Sigma2FinalInner V w₁ w₂ S else fun _ => false)
  taggedUnionLang 1 (fun i : Fin 2 => if i.1 = 0 then kw98Oracle spec S else finalPad)

/-- `kw98Sigma2Oracle V w₁ w₂ S` lies in `InNP`. -/
theorem kw98Sigma2Oracle_inNP (V : PolyProg) (w₁ w₂ S : PolyBound) :
    InNP (kw98Sigma2Oracle V w₁ w₂ S) := by
  have hFalseNP : InNP (fun _ : Word => false) :=
    ⟨.constBits [false], PolyBound.const 0, fun _ => by simp [PolyProg.acceptsAt, PolyProg.eval]⟩
  have hPadNP : InNP (taggedUnionLang 2
      (fun i : Fin 4 => if i.1 = 0 then kw98Sigma2FinalInner V w₁ w₂ S else fun _ => false)) := by
    apply inNP_taggedUnionLang
    intro ⟨t, ht⟩
    cases t with
    | zero => simpa using kw98Sigma2FinalInner_inNP V w₁ w₂ S
    | succ _ => simpa using hFalseNP
  unfold kw98Sigma2Oracle
  dsimp only
  apply inNP_taggedUnionLang
  intro ⟨t, ht⟩
  cases t with
  | zero => simpa using kw98Oracle_inNP (prefixSelfRedSpec V w₁ w₂) S
  | succ _ => simpa using hPadNP

/-- Prefixing `false` routes `kw98Sigma2Oracle` directly to `kw98Oracle`. -/
private theorem kw98Sigma2Oracle_false (V : PolyProg) (w₁ w₂ S : PolyBound) (q : Word) :
    kw98Sigma2Oracle V w₁ w₂ S ([false] ++ q) = kw98Oracle (prefixSelfRedSpec V w₁ w₂) S q := by
  simp [kw98Sigma2Oracle, taggedUnionLang, bitsToNat, slicePad]

/-- Prefixing `[true, false, false]` routes `kw98Sigma2Oracle` to `kw98Sigma2FinalInner`. -/
private theorem kw98Sigma2Oracle_true (V : PolyProg) (w₁ w₂ S : PolyBound) (body : Word) :
    kw98Sigma2Oracle V w₁ w₂ S ([true, false, false] ++ body) =
      kw98Sigma2FinalInner V w₁ w₂ S body := by
  have hr2 : List.range 2 = [0, 1] := rfl
  simp [kw98Sigma2Oracle, taggedUnionLang, bitsToNat, slicePad, hr2]

/-- Equivalence splitting `BinVec b` into its `a`-bit prefix and `(b - a)`-bit suffix (`a ≤ b`). -/
private def splitBinVecEquiv (a b : Nat) (hab : a ≤ b) :
    BinVec b ≃ BinVec a × BinVec (b - a) where
  toFun v := (fun i => v ⟨i.1, lt_of_lt_of_le i.2 hab⟩, fun j => v ⟨a + j.1, by omega⟩)
  invFun p k := if hk : k.1 < a then p.1 ⟨k.1, hk⟩ else p.2 ⟨k.1 - a, by omega⟩
  left_inv v := by
    funext k; dsimp only; split_ifs with hk
    · rfl
    · congr 1; apply Fin.ext; dsimp only; omega
  right_inv p := by
    rcases p with ⟨p1, p2⟩
    apply Prod.ext
    · funext i; simp [i.2]
    · funext j; simp [show ¬ a + j.1 < a by omega]

/-- If `Q` on `BinVec b` depends only on the `a`-bit prefix (`a ≤ b`) via `P`, and `P` holds on at
least half of `BinVec a`, then `Q` holds on at least half of `BinVec b`. -/
private theorem half_of_prefix_half {a b : Nat} (hab : a ≤ b)
    (P : BinVec a → Prop) [DecidablePred P] (Q : BinVec b → Prop) [DecidablePred Q]
    (hPQ : ∀ ρ : BinVec b, Q ρ ↔ P (fun i => ρ ⟨i.1, lt_of_lt_of_le i.2 hab⟩))
    (hHalf : 2 ^ a ≤ 2 * (Finset.univ.filter P).card) :
    2 ^ b ≤ 2 * (Finset.univ.filter Q).card := by
  let eS := splitBinVecEquiv a b hab
  have hBij : (Finset.univ.filter Q).card =
      (Finset.univ.filter P).card * Fintype.card (BinVec (b - a)) := by
    rw [← card_filter_proj_fst]
    refine Finset.card_bij (fun ρ _ => eS ρ) ?_ ?_ ?_
    · intro ρ hρ
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hPQ ρ).mp (Finset.mem_filter.mp hρ).2⟩
    · intro _ _ _ _ h; exact eS.injective h
    · intro p hp
      refine ⟨eS.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, eS.apply_symm_apply p⟩
      have h1 : (fun i : Fin a => (eS.symm p) ⟨i.1, lt_of_lt_of_le i.2 hab⟩) = p.1 :=
        congrArg Prod.fst (eS.apply_symm_apply p)
      rw [hPQ, h1]; exact (Finset.mem_filter.mp hp).2
  have hPow : 2 ^ b = 2 ^ a * Fintype.card (BinVec (b - a)) := by
    simp only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← Nat.pow_add, Nat.add_sub_of_le hab]
  rw [hBij, hPow]
  calc 2 ^ a * Fintype.card (BinVec (b - a))
      ≤ (2 * (Finset.univ.filter P).card) * Fintype.card (BinVec (b - a)) :=
        Nat.mul_le_mul_right _ hHalf
    _ = 2 * ((Finset.univ.filter P).card * Fintype.card (BinVec (b - a))) := by ring

/-- **Flagship Theorem 1a (`kw98_sat_in_ppoly_implies_sigma2_in_zppnp`):**
If `SAT ∈ P/poly`, then every language in `Σ_2^P` lies in `ZPP^{NP}` (zero-error probabilistic
polynomial time with an `NP` oracle). -/
theorem kw98_sat_in_ppoly_implies_sigma2_in_zppnp (hSat : InPPoly satLang) :
    ∀ L : Lang, InSigmaP 2 L → InZPPNP L := by
  intro L ⟨V, ws, hL⟩
  let w₁ := ws 0
  let w₂ := ws 1
  have hPrefPP : InPPoly (prefixLang V w₁ w₂) :=
    sat_in_ppoly_implies_np_in_ppoly hSat (prefixLang V w₁ w₂) (prefixLang_inNP V w₁ w₂)
  rcases hPrefPP with ⟨S, hCirc⟩
  let spec := prefixSelfRedSpec V w₁ w₂
  let P := mkKW98Params spec S
  let randE := kw98RandLenExpr P
  let randB := randE.toPolyBound
  let in0 := PolyExpr.add .varN randB.toPolyExpr
  let mLearn := ((kw98LearnerProg spec S).mapInput
    (.slice (.const 0) (.add .varN randE)) in0).tagQuery false
  let majW := kw98MajW P
  let in1 := PolyExpr.add in0 (.add (.const 1) majW)
  let fullQLen := PolyExpr.add (.const 1) (kw98QueryLenExpr P)
  let xE := PolyProg.slice (.const 0) .varN
  let foundE := PolyProg.slice in0 (.const 1)
  let zsE := PolyProg.slice (.add in0 (.const 1)) majW
  let qProg := PolyProg.concat (.constBits [true, false, false])
    (.comp (.concat xE zsE) (.slice (.const 0) (kw98QueryBodyLenExpr P)))
  let mAsk := OracleProg.singleQuery in1 fullQLen qProg
    (.concat foundE (.slice in1 (.const 1)))
  let M := OracleProg.seq in0 (.add (.const 1) majW) mLearn mAsk
  let A := kw98Sigma2Oracle V w₁ w₂ S
  -- Evaluate `M` on `x ++ List.ofFn ρ`:
  have hEvalM : ∀ (n : Nat) (x : Word) (hx : x.length = n) (ρ : BinVec (randB.eval n)),
      let ρPref : BinVec (randE.eval n) :=
        fun i => ρ ⟨i.1, lt_of_lt_of_le i.2 (randE.eval_le_toPolyBound n)⟩
      let outL := (kw98LearnerProg spec S).eval (kw98Oracle spec S) n (x ++ List.ofFn ρPref)
      let found := (slicePad outL 0 (1 + majW.eval n)).headD false
      let zs := slicePad (slicePad outL 0 (1 + majW.eval n)) 1 (majW.eval n)
      M.eval A n (x ++ List.ofFn ρ) =
        [found, kw98Sigma2FinalInner V w₁ w₂ S (slicePad (x ++ zs) 0 (n + P.qPadB.eval n))] := by
    intro n x hx ρ
    let ρPref : BinVec (randE.eval n) :=
      fun i => ρ ⟨i.1, lt_of_lt_of_le i.2 (randE.eval_le_toPolyBound n)⟩
    have hIn0L : (x ++ List.ofFn ρ).length = in0.eval n := by
      simp [in0, PolyExpr.eval, PolyBound.eval_toPolyExpr, hx]
    have hPrefSl : slicePad (x ++ List.ofFn ρ) 0 (n + randE.eval n) = x ++ List.ofFn ρPref := by
      apply List.ext_getElem; · simp [hx]
      intro i hi _; have hi' : i < n + randE.eval n := by simpa using hi
      have hRL : randE.eval n ≤ randB.eval n := randE.eval_le_toPolyBound n
      simp only [slicePad, List.getElem_map, List.getElem_range, Nat.zero_add]
      rw [kw98p_getD_lt _ _ (by simp [hx]; omega)]
      by_cases hix : i < n
      · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
      · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        simp [ρPref, hx]
    have hLearnEv : mLearn.eval A n (x ++ List.ofFn ρ) =
        (kw98LearnerProg spec S).eval (kw98Oracle spec S) n (x ++ List.ofFn ρPref) := by
      dsimp only [mLearn]
      rw [OracleProg.tagQuery_eval false _ (kw98Oracle spec S) A n _
        (fun q _ => kw98Sigma2Oracle_false V w₁ w₂ S q)]
      rw [OracleProg.mapInput_eval _ in0 _ _ n _ hIn0L]
      simp only [PolyProg.eval, PolyExpr.eval, hPrefSl]
    set outL := (kw98LearnerProg spec S).eval (kw98Oracle spec S) n (x ++ List.ofFn ρPref)
    set mid := slicePad outL 0 (1 + majW.eval n)
    have hMidL : mid.length = 1 + majW.eval n := slicePad_length ..
    have hIn1L : ((x ++ List.ofFn ρ) ++ mid).length = in1.eval n := by
      rw [List.length_append, hIn0L, hMidL]; rfl
    have hX1 : slicePad ((x ++ List.ofFn ρ) ++ mid) 0 n = x := by
      have hre : (x ++ List.ofFn ρ) ++ mid = x ++ (List.ofFn ρ ++ mid) := by
        simp [List.append_assoc]
      rw [hre]; exact slicePad_left_eq hx
    have hZs1 : slicePad ((x ++ List.ofFn ρ) ++ mid) (in0.eval n + 1) (majW.eval n) =
        slicePad mid 1 (majW.eval n) := by
      have hR := slicePad_append_right (x ++ List.ofFn ρ) mid
      rw [hIn0L, hMidL] at hR
      apply List.ext_getElem; · simp
      intro i hi _; have hi' : i < majW.eval n := by simpa using hi
      have hAt := congrArg (fun l => l.getD (1 + i) false) hR
      rw [kw98p_getD_lt _ _ (by simp; omega)] at hAt
      simp only [slicePad, List.getElem_map, List.getElem_range] at hAt ⊢
      rw [show in0.eval n + 1 + i = in0.eval n + (1 + i) by omega, hAt]
    have hQLen : ([true, false, false] ++
        slicePad (x ++ slicePad mid 1 (majW.eval n)) 0 (n + P.qPadB.eval n)).length =
        fullQLen.eval n := by
      simp [fullQLen, kw98QueryLenExpr, kw98QueryBodyLenExpr, PolyExpr.eval,
        PolyBound.eval_toPolyExpr]; omega
    have hQSelf := slicePad_self ([true, false, false] ++
      slicePad (x ++ slicePad mid 1 (majW.eval n)) 0 (n + P.qPadB.eval n))
    rw [hQLen] at hQSelf
    have hSeq : M.eval A n (x ++ List.ofFn ρ) = mAsk.eval A n ((x ++ List.ofFn ρ) ++ mid) := by
      dsimp only [M]
      rw [OracleProg.seq_eval in0 (.add (.const 1) majW) mLearn mAsk rfl A n _ hIn0L, hLearnEv]
      rfl
    rw [hSeq]
    dsimp only [mAsk]
    rw [OracleProg.singleQuery_eval in1 fullQLen qProg _ A n _ hIn1L]
    have hQEv : qProg.eval n ((x ++ List.ofFn ρ) ++ mid) =
        [true, false, false] ++ slicePad (x ++ slicePad mid 1 (majW.eval n)) 0 (n + P.qPadB.eval n) := by
      simp only [qProg, xE, zsE, kw98QueryBodyLenExpr, PolyProg.eval, PolyExpr.eval,
        PolyBound.eval_toPolyExpr, hX1, hZs1]
    dsimp only [A]
    rw [hQEv, hQSelf, kw98Sigma2Oracle_true]
    set ans := kw98Sigma2FinalInner V w₁ w₂ S
      (slicePad (x ++ slicePad mid 1 (majW.eval n)) 0 (n + P.qPadB.eval n))
    have hF2 : foundE.eval n (((x ++ List.ofFn ρ) ++ mid) ++ [ans]) = [mid.headD false] := by
      have hre : ((x ++ List.ofFn ρ) ++ mid) ++ [ans] =
          (x ++ List.ofFn ρ) ++ (mid ++ [ans]) := by simp [List.append_assoc]
      change slicePad (((x ++ List.ofFn ρ) ++ mid) ++ [ans]) (in0.eval n) 1 = _
      rw [hre]
      have hR := slicePad_midR hIn0L (b := mid) (c := [ans]) hMidL
      have hAt := congrArg (fun l => l.getD 0 false) hR
      rw [kw98p_getD_lt _ _ (by simp)] at hAt
      simp only [slicePad, List.getElem_map, List.getElem_range, Nat.add_zero] at hAt
      simp only [slicePad, List.range_one, List.map_cons, List.map_nil, Nat.add_zero]
      rw [hAt]; cases mid <;> rfl
    have hAns2 : (PolyProg.slice in1 (.const 1)).eval n (((x ++ List.ofFn ρ) ++ mid) ++ [ans]) = [ans] := by
      have hR := slicePad_append_right ((x ++ List.ofFn ρ) ++ mid) [ans]
      rw [hIn1L] at hR; exact hR
    rw [PolyProg.eval, hF2, hAns2]; rfl
  have hInnerSlice : ∀ (w : Word) (k : Nat),
      slicePad (slicePad w 0 (1 + k)) 1 k = slicePad w 1 k := by
    intro w k
    apply List.ext_getElem; · simp
    intro i hi _; have hi' : i < k := by simpa using hi
    simp only [slicePad, List.getElem_map, List.getElem_range]
    rw [kw98p_getD_lt _ _ (by simp; omega), List.getElem_map, List.getElem_range, Nat.zero_add]
  refine ⟨A, M, randB, kw98Sigma2Oracle_inNP V w₁ w₂ S, ?_, ?_⟩
  · -- Zero error:
    intro x ρ b hOpt
    let ρPref : BinVec (randE.eval x.length) :=
      fun i => ρ ⟨i.1, lt_of_lt_of_le i.2 (randE.eval_le_toPolyBound x.length)⟩
    have hEv := hEvalM x.length x rfl ρ
    dsimp only at hEv
    rw [headD_slicePad_zero, hInnerSlice] at hEv
    simp only [OracleProg.evalOpt, hEv, decodeOptBool, List.getD_cons_zero,
      List.getD_cons_succ] at hOpt
    split_ifs at hOpt with hF
    have hb := Option.some.inj hOpt
    subst hb
    set zs := slicePad ((kw98LearnerProg spec S).eval (kw98Oracle spec S) x.length
      (x ++ List.ofFn ρPref)) 1 (majW.eval x.length)
    have hCert := ((kw98_zppnp_finds_certified_circuit spec S x.length).1 x ρPref rfl hF).1
    have hSE : P.SE.eval x.length = S.eval (prefixWordLen w₁ w₂ x.length) := by
      have h1 := mkKW98Params_SE_eval spec S x.length
      change (mkKW98Params spec S).SE.eval x.length =
        S.eval ((prefixWordLenExpr w₁ w₂).eval x.length) at h1
      rw [prefixWordLenExpr_eval w₁ w₂ x.length] at h1; exact h1
    have hPB : majW.eval x.length ≤ P.qPadB.eval x.length := by
      have h := kw98_body_le_qPadB spec S x.length
      change P.tE.eval x.length * P.ME.eval x.length ≤ P.qPadB.eval x.length
      dsimp only [P]; omega
    have hsp : findSplit P.qPadB (slicePad (x ++ zs) 0 (x.length + P.qPadB.eval x.length)).length =
        some x.length :=
      (findSplit_eq_some_iff P.qPadB _ x.length).mpr (slicePad_length ..).symm
    have hSx : slicePad (slicePad (x ++ zs) 0 (x.length + P.qPadB.eval x.length)) 0 x.length = x := by
      rw [kw98_slice_of_pad (x.length + P.qPadB.eval x.length) (x ++ zs) 0 x.length (by omega)]
      exact slicePad_left_eq rfl
    have hSzs : slicePad (slicePad (x ++ zs) 0 (x.length + P.qPadB.eval x.length))
        x.length (majW.eval x.length) = zs := by
      rw [kw98_slice_of_pad (x.length + P.qPadB.eval x.length) (x ++ zs)
        x.length (majW.eval x.length) (by omega)]
      have hR := slicePad_append_right x zs
      rw [slicePad_length] at hR; exact hR
    simp only [kw98Sigma2FinalInner]
    rw [show findSplit (mkKW98Params (prefixSelfRedSpec V w₁ w₂) S).qPadB
        (slicePad (x ++ zs) 0 (x.length + P.qPadB.eval x.length)).length = some x.length from hsp]
    dsimp only
    rw [hSx, hSzs, decide_eq_true_eq, hL x]
    simp only [evalAltQuant]
    refine exists_congr fun y₁ => ?_
    have hN : spec.inLen.eval x.length = prefixWordLen w₁ w₂ x.length :=
      prefixWordLenExpr_eval w₁ w₂ x.length
    let φ : BinVec (prefixWordLen w₁ w₂ x.length) :=
      wordToBinVec (prefixWordLen w₁ w₂ x.length)
        (slicePad (x ++ List.ofFn y₁) 0 (prefixWordLen w₁ w₂ x.length))
    have hAg : decodeMajEval (prefixWordLen w₁ w₂ x.length) (P.SE.eval x.length)
          (P.mE.eval x.length) zs φ = prefixLang V w₁ w₂ (List.ofFn φ) := by
      rw [hSE]
      have hC : ∀ ψ : BinVec (spec.inLen.eval x.length),
          decodeMajEval (spec.inLen.eval x.length) (S.eval (spec.inLen.eval x.length))
            (P.mE.eval x.length) zs ψ = prefixLang V w₁ w₂ (List.ofFn ψ) := hCert
      generalize spec.inLen.eval x.length = N' at hN hC
      subst hN; exact hC φ
    rw [hAg, list_ofFn_wordToBinVec_eq (slicePad_length ..)]
    have hPadGe : x.length + w₁.eval x.length + 2 * w₂.eval x.length ≤
        prefixWordLen w₁ w₂ x.length := by
      simp only [prefixWordLen]; have := prefixPadBound_ge w₁ w₂ x.length; omega
    have hPx : slicePad (slicePad (x ++ List.ofFn y₁) 0 (prefixWordLen w₁ w₂ x.length))
        0 x.length = x := by
      rw [kw98_slice_of_pad (prefixWordLen w₁ w₂ x.length) (x ++ List.ofFn y₁)
        0 x.length (by omega)]
      exact slicePad_left_eq rfl
    have hPy1 : slicePad (slicePad (x ++ List.ofFn y₁) 0 (prefixWordLen w₁ w₂ x.length))
        x.length (w₁.eval x.length) = List.ofFn y₁ := by
      rw [kw98_slice_of_pad (prefixWordLen w₁ w₂ x.length) (x ++ List.ofFn y₁)
        x.length (w₁.eval x.length) (by omega)]
      have hR := slicePad_append_right x (List.ofFn y₁)
      rw [List.length_ofFn] at hR; exact hR
    have hPm0 : ∀ j : Fin (w₂.eval x.length),
        (slicePad (slicePad (x ++ List.ofFn y₁) 0 (prefixWordLen w₁ w₂ x.length))
          (x.length + w₁.eval x.length) (w₂.eval x.length)).getD j.1 false = false := by
      intro j
      rw [kw98_slice_of_pad (prefixWordLen w₁ w₂ x.length) (x ++ List.ofFn y₁)
        (x.length + w₁.eval x.length) (w₂.eval x.length) (by omega),
        kw98p_getD_lt _ _ (by simp)]
      simp only [slicePad, List.getElem_map, List.getElem_range]
      have hGe : (x ++ List.ofFn y₁).length ≤ x.length + w₁.eval x.length + j.1 := by
        simp only [List.length_append, List.length_ofFn]; omega
      rw [List.getD, List.getElem?_eq_none hGe]; rfl
    simp only [prefixLang, slicePad_length, findSplit_prefixWordLen, hPx, hPy1,
      decide_eq_false_iff_not, not_exists, not_and]
    constructor
    · intro h y₂
      cases hV : V.acceptsAt x.length (x ++ List.ofFn y₁ ++ List.ofFn y₂)
      · exfalso
        exact h y₂ (fun j hj => by rw [hPm0 j] at hj; cases hj) hV
      · rfl
    · intro h y₂ _ hF
      have hT := h y₂
      rw [hF] at hT; cases hT
  · -- Success probability `≥ 1/2`:
    intro x
    have hRL : randE.eval x.length ≤ randB.eval x.length := randE.eval_le_toPolyBound x.length
    refine half_of_prefix_half hRL
      (fun ρ₁ => ((kw98LearnerProg spec S).eval (kw98Oracle spec S) x.length
        (x ++ List.ofFn ρ₁)).headD false = true)
      (fun ρ => (M.evalOpt A x (List.ofFn ρ)).isSome) (fun ρ => ?_)
      ((kw98_zppnp_finds_certified_circuit spec S x.length).2
        (hCirc (spec.inLen.eval x.length)) x rfl)
    have hEv := hEvalM x.length x rfl ρ
    dsimp only at hEv
    rw [headD_slicePad_zero] at hEv
    simp only [OracleProg.evalOpt, hEv, decodeOptBool, List.getD_cons_zero]
    cases ((kw98LearnerProg spec S).eval (kw98Oracle spec S) x.length
      (x ++ List.ofFn fun i => ρ ⟨i.1, lt_of_lt_of_le i.2 hRL⟩)).headD false <;> rfl

/-- **Flagship Theorem 1b (`kw98_np_in_ppoly_implies_sigma2_in_zppnp`):**
If `NP ⊆ P/poly`, then `Σ_2^P ⊆ ZPP^{NP}`. -/
theorem kw98_np_in_ppoly_implies_sigma2_in_zppnp (hNP : ∀ L : Lang, InNP L → InPPoly L) :
    ∀ L : Lang, InSigmaP 2 L → InZPPNP L :=
  kw98_sat_in_ppoly_implies_sigma2_in_zppnp (hNP satLang satLang_inNP)

/-- **Flagship Theorem 1c (`kw98_sat_in_ppoly_implies_ph_eq_zppnp`):**
Köbler–Watanabe (1998): if `SAT ∈ P/poly`, then the entire Polynomial Hierarchy collapses to
`ZPP^{NP}` (`∀ L, InPH L ↔ InZPPNP L`, and for every `k ≥ 2`, `Σ_k^P = Π_k^P = ZPP^{NP}`). -/
theorem kw98_sat_in_ppoly_implies_ph_eq_zppnp (hSat : InPPoly satLang) :
    (∀ L : Lang, InPH L ↔ InZPPNP L) ∧
    (∀ k : Nat, 2 ≤ k → ∀ L : Lang, (InSigmaP k L ↔ InZPPNP L) ∧ (InPiP k L ↔ InZPPNP L)) :=
  ph_collapse_from_sigma2_in_zppnp (kw98_sat_in_ppoly_implies_sigma2_in_zppnp hSat)

/-- **Flagship Theorem 1d (`kw98_np_in_ppoly_implies_ph_eq_zppnp`):**
Köbler–Watanabe (1998): if `NP ⊆ P/poly`, then `PH = ZPP^{NP}`. -/
theorem kw98_np_in_ppoly_implies_ph_eq_zppnp (hNP : ∀ L : Lang, InNP L → InPPoly L) :
    (∀ L : Lang, InPH L ↔ InZPPNP L) ∧
    (∀ k : Nat, 2 ≤ k → ∀ L : Lang, (InSigmaP k L ↔ InZPPNP L) ∧ (InPiP k L ↔ InZPPNP L)) :=
  kw98_sat_in_ppoly_implies_ph_eq_zppnp (hNP satLang satLang_inNP)

end PNP.KW98
