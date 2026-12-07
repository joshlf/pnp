/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Sch88OracleMachineCore
import PNP.Sch88AMProtocolAndGNICore
import PNP.Sch88LowHierarchyL2AndPHCollapseCore
import Mathlib.Tactic.Ring

/-!
# Schöning (1988): Sharpness of the Low Hierarchy (`L₀`, `L₁`, `L₂`) and Executable Witnesses

This module establishes the exact characterizations of the first two levels of Schöning's low
hierarchy inside our concrete clocked model, explains why `L₂` is the exact threshold reached by
`NP ∩ co-AM`, demonstrates the sharpness of the `error < 1 / k` union-bound threshold, and
provides four kernel-checked `decide` witnesses for the `n = 3` GMW protocol, `2`-round parallel
soundness amplification, and the union bound.

## Main Results

1. **Exact Characterizations of `L₀` and `L₁` (`Section 1`):**
   - `sch88_L0_eq_P`: `InLow 0 L ↔ InP0 L` (`L₀ = P`), with corollary `sch88_gi_in_L0_iff_P`.
   - `sch88_L1_iff_np_inter_conp`: for every `L ∈ NP`, `InLow 1 L ↔ InNP0 L ∧ InCoNP0 L`
     (`L₁ ∩ NP = NP ∩ co-NP`), with corollary `sch88_gi_in_L1_iff_coNP`.
   - `sch88_L0_subset_L1`, `sch88_L1_subset_L2`, `sch88_L0_subset_L2`: monotone inclusions
     `L₀ ⊆ L₁ ⊆ L₂` (on `NP`), showing that placing `GI ∈ L₂` requires only `GI ∈ NP ∩ co-AM`
     without assuming `GNI ∈ NP`.

2. **Sharpness of the Union-Bound Error Threshold (`Section 2`):**
   - `sch88_union_bound_sharpness_counterexample`: concrete finite counterexample (`4` cheating
     branches of error `1/4 = 1/k` over `Fin 4`) covering `4/4` of all Arthur coins so `0`
     uncheatable coins survive (`decide`).
   - `sch88_witness4_union_bound_16_decide`: concrete finite witness (`3` cheating branches of
     size `≤ 1` over `Fin 16`) leaving `13 / 16` uncheatable challenges (`decide`).

3. **Executable `n = 3` GMW Protocol & Parallel Amplification Witnesses (`Section 3`):**
   - `sch88_witness1_k3_p3_completeness_decide`: on `K₃` vs `P₃`, all `2 · 3! = 12` Arthur
     challenges `(b, π)` are uniquely distinguished (`12/12` completeness, `decide`).
   - `sch88_witness2_p3_iso_flip_soundness_decide`: on `P₃` vs its `(0 1 2)` relabeling, exact
     `flipChallenge` pairing equates the adjacency matrices of `(false, π)` and `(true, π * τ⁻¹)`
     across all `12` challenges (`decide`) and bounds every prover to `≤ 6/12 = 1/2`.
   - `sch88_witness3_parallel2_soundness_decide`: on `2`-round parallel repetition over all
     `12 × 12 = 144` challenges for isomorphic `P₃`, exact `4`-way pairing preserves both graphs
     and bounds every prover to `≤ 36/144 = 1/4` (`decide` + general proof).
-/

namespace PNP.Sch88

/-! ## Section 1: Exact Characterizations of `L₀` and `L₁` and Hierarchy Monotonicity -/

/-- Any polynomial-time language `L ∈ P` reduces to the empty oracle (`PolyTuringRed L emptyOracle`),
and therefore lies in every level `L_k` of Schöning's low hierarchy. -/
theorem sch88_inLow_of_inP0 {L : Word → Bool} (k : Nat) (hL : InP0 L) : InLow k L := by
  rcases hL with ⟨pL, _, _, hpL⟩
  have hred : PolyTuringRed L emptyOracle := by
    refine ⟨pL, fun x => ?_⟩
    have hx := hpL x
    simp only [evalAlt] at hx
    exact Bool.eq_iff_iff.mpr hx
  intro B hB
  exact inSigmaK_oracle_mono_polyTuring k hred hB

/-- Every language in `L₀` (`P^L = P`) belongs to `P` (`InP0 L`). -/
theorem sch88_inP0_of_inLow0 {L : Word → Bool} (hL : InLow 0 L) : InP0 L := by
  have hSelf : InSigmaK 0 L L := by
    refine ⟨.query .id, 0, 0, fun x => ?_⟩
    simp [evalAlt, evalB, evalW]
  exact hL L hSelf

/-- **Exact Characterization of `L₀`:** `L ∈ L₀` iff `L ∈ P`. -/
theorem sch88_L0_eq_P {L : Word → Bool} : InLow 0 L ↔ InP0 L :=
  ⟨sch88_inP0_of_inLow0, sch88_inLow_of_inP0 0⟩

/-- **Sharpness at Level `0`:** `GI ∈ L₀` iff `GI ∈ P`. -/
theorem sch88_gi_in_L0_iff_P : InLow 0 giLang ↔ InP0 giLang :=
  sch88_L0_eq_P

/-- Every language in `L₁` (`NP^L = NP`) lies in `co-NP` (`InCoNP0 L`), because `L̄ ∈ NP^L`. -/
theorem sch88_inCoNP0_of_inLow1 {L : Word → Bool} (hL : InLow 1 L) : InCoNP0 L := by
  have hCompl : InSigmaK 1 L (fun x => !L x) := by
    refine ⟨.not (.query (.fst .id)), 0, 0, fun x => ?_⟩
    simp only [evalAlt, evalB, evalW, fstWord_pairWord, Bool.not_eq_true']
    exact ⟨fun h => ⟨[], by simp, h⟩, fun ⟨_, _, h⟩ => h⟩
  have hNPCompl : InNP0 (fun x => !L x) := hL (fun x => !L x) hCompl
  exact (inPiK_iff_compl_inSigmaK 1 emptyOracle L).mpr hNPCompl

/-- **Deterministic Oracle Elimination (`NP ∩ co-NP ⊆ L₁`):**
If `L ∈ NP ∩ co-NP`, every `NP^L` computation can nondeterministically guess a table of verified
positive `NP` certificates and verified negative `co-NP` certificates for all oracle queries,
eliminating the `L`-oracle completely inside `NP` (with zero randomness). -/
theorem sch88_np_inter_conp_in_L1 {L : Word → Bool} (hNP : InNP0 L) (hCoNP : InCoNP0 L) :
    InLow 1 L := by
  have hNegNP : InNP0 (fun x => !L x) := (inPiK_iff_compl_inSigmaK 1 emptyOracle L).mp hCoNP
  rcases hNP with ⟨pPos, cPos, dPos, hpPos⟩
  rcases hNegNP with ⟨pNeg, cNeg, dNeg, hpNeg⟩
  have hpPos' : ∀ q : Word, L q = true ↔
      ∃ w : Word, w.length ≤ cPos * (q.length + 1) ^ dPos ∧
        evalB emptyOracle pPos (pairWord q w) = true := fun q => by
    simpa [evalAlt] using hpPos q
  have hpNeg' : ∀ q : Word, L q = false ↔
      ∃ w : Word, w.length ≤ cNeg * (q.length + 1) ^ dNeg ∧
        evalB emptyOracle pNeg (pairWord q w) = true := fun q => by
    have h := hpNeg q
    simp only [evalAlt, Bool.not_eq_true'] at h
    exact h
  let pPosFree : OracleBoolProg := .comp (substB (.const false) pPos) (.pair (.const []) .id)
  let pNegFree : OracleBoolProg := .comp (substB (.const false) pNeg) (.pair (.const []) .id)
  have hpPosFree : IsOracleFreeB pPosFree :=
    ⟨(subst_oracleFree_mutual (op := .const false) trivial).2 pPos, trivial, trivial⟩
  have hpNegFree : IsOracleFreeB pNegFree :=
    ⟨(subst_oracleFree_mutual (op := .const false) trivial).2 pNeg, trivial, trivial⟩
  have hpPos_eval : ∀ z : Word, evalB emptyOracle pPosFree z = evalB emptyOracle pPos z := fun z => by
    simp only [pPosFree, evalB, evalW]
    exact (eval_subst_mutual emptyOracle (.const false) []).2 pPos z
  have hpNeg_eval : ∀ z : Word, evalB emptyOracle pNegFree z = evalB emptyOracle pNeg z := fun z => by
    simp only [pNegFree, evalB, evalW]
    exact (eval_subst_mutual emptyOracle (.const false) []).2 pNeg z
  intro B hB
  rcases hB with ⟨p, cB, dB, hpB⟩
  obtain ⟨cp, dp, hpb⟩ := poly_bounds_mutual.2 p
  let dBase := max dB 1
  let cIn := 2 * cB + 3
  let cQ := cp * (cIn + 1) ^ dp + 1
  let dQ := dBase * dp
  let dW := dQ * max dPos dNeg
  let cW := max cPos cNeg * (cQ + 1) ^ max dPos dNeg + 1
  let dTab := dQ + max dQ dW
  let cTab := cQ * (4 * cQ + 2 * cW + 3) + 1
  let dTot := max dB dTab
  let cTot := 2 * cB + 4 * cTab + 4
  -- Input to `simProg` is `pairWord x uBig`, where `uBig = pairWord u (pairWord posTab negTab)`.
  let xE : OracleWordProg := .fst .id
  let uBigE : OracleWordProg := .snd .id
  let uE : OracleWordProg := .fst uBigE
  let tabsE : OracleWordProg := .snd uBigE
  let posE : OracleWordProg := .fst tabsE
  let negE : OracleWordProg := .snd tabsE
  let UE : OracleWordProg := .polyPad cB dB xE
  let zE : OracleWordProg := .pair xE uE
  -- `opPos` on `pairWord tabs q`: checks `∃ e ∈ decodeWordList (fst tabs), fst e = q`.
  let opPos : OracleBoolProg :=
    bAnyEntries (.fst (.fst .id)) (.eq (.fst (.snd .id)) (.snd (.fst .id)))
  -- `opNeg` on `pairWord tabs q`: checks `∃ e ∈ decodeWordList (snd tabs), fst e = q`.
  let opNeg : OracleBoolProg :=
    bAnyEntries (.snd (.fst .id)) (.eq (.fst (.snd .id)) (.snd (.fst .id)))
  let cqEither : OracleBoolProg := bOr opPos opNeg
  have hopPosFree : IsOracleFreeB opPos := by
    simp [opPos, bAnyEntries, IsOracleFreeB, IsOracleFreeW]
  have hopNegFree : IsOracleFreeB opNeg := by
    simp [opNeg, bAnyEntries, IsOracleFreeB, IsOracleFreeW]
  have hcqFree : IsOracleFreeB cqEither := by
    dsimp only [cqEither, bOr]; exact ⟨hopPosFree, hopNegFree⟩
  let posEntryOk : OracleBoolProg :=
    .and (.leLen (.snd (.snd .id)) (.polyPad cPos dPos (.fst (.snd .id))))
      (.comp pPosFree (.pair (.fst (.snd .id)) (.snd (.snd .id))))
  let negEntryOk : OracleBoolProg :=
    .and (.leLen (.snd (.snd .id)) (.polyPad cNeg dNeg (.fst (.snd .id))))
      (.comp pNegFree (.pair (.fst (.snd .id)) (.snd (.snd .id))))
  let simProg : OracleBoolProg :=
    .and (.leLen uE UE)
      (.and (.allEntries posE posEntryOk)
        (.and (.allEntries negE negEntryOk)
          (.and (.comp (substB opPos p) (.pair tabsE zE))
            (.comp (checkQueriesB opPos cqEither p) (.pair tabsE zE)))))
  refine ⟨simProg, cTot, dTot, fun x => ?_⟩
  set N := x.length + 1
  have hN1 : 1 ≤ N := Nat.succ_pos _
  set U := cB * N ^ dB
  set Q := cQ * N ^ dQ
  set W := cW * N ^ dW
  set Tab := cTab * N ^ dTab
  set mTot := cTot * N ^ dTot
  have hpow : ∀ {a b : Nat}, a ≤ b → N ^ a ≤ N ^ b := fun h => Nat.pow_le_pow_right hN1 h
  have hU_le_in : (pairWord x ([] : Word)).length ≤ cIn * N ^ dBase := by
    simp only [pairWord_length, List.length_nil]
    have h1 : N ≤ N ^ dBase := by
      simpa using hpow (show 1 ≤ dBase from le_max_right dB 1)
    have h2 : 2 * x.length + 1 ≤ 2 * N := by omega
    calc 2 * x.length + 1 ≤ 2 * N := h2
      _ ≤ 2 * N ^ dBase := Nat.mul_le_mul_left 2 h1
      _ ≤ cIn * N ^ dBase := Nat.mul_le_mul_right _ (by omega)
  have hqBounds : ∀ (A : Word → Bool) (u : Word), u.length ≤ U →
      (queriesB A p (pairWord x u)).length ≤ Q ∧
      ∀ q ∈ queriesB A p (pairWord x u),
        q.length ≤ Q ∧
        cPos * (q.length + 1) ^ dPos ≤ W ∧
        cNeg * (q.length + 1) ^ dNeg ≤ W := by
    intro A u hu
    have hzu : (pairWord x u).length + 1 ≤ cIn * N ^ dBase := by
      simp only [pairWord_length]
      have h1 : N ≤ N ^ dBase := by
        simpa using hpow (show 1 ≤ dBase from le_max_right dB 1)
      have h2 : U ≤ cB * N ^ dBase :=
        Nat.mul_le_mul_left cB (hpow (le_max_left dB 1))
      have h3 : cIn * N ^ dBase = 2 * (cB * N ^ dBase) + 3 * N ^ dBase := by
        dsimp only [cIn]; ring
      have hNdef : N = x.length + 1 := rfl
      omega
    have hbnd := hpb A (pairWord x u)
    have hcp : cp * ((pairWord x u).length + 1) ^ dp ≤ Q := by
      have h1 : ((pairWord x u).length + 1) ^ dp ≤ (cIn * N ^ dBase) ^ dp :=
        Nat.pow_le_pow_left hzu dp
      rw [Nat.mul_pow, ← Nat.pow_mul] at h1
      have h2 : cIn ^ dp ≤ (cIn + 1) ^ dp := Nat.pow_le_pow_left (by omega) dp
      calc cp * ((pairWord x u).length + 1) ^ dp
          ≤ cp * (cIn ^ dp * N ^ (dBase * dp)) := Nat.mul_le_mul_left cp h1
        _ = (cp * cIn ^ dp) * N ^ dQ := by ring
        _ ≤ (cp * (cIn + 1) ^ dp) * N ^ dQ :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left cp h2)
        _ ≤ cQ * N ^ dQ := Nat.mul_le_mul_right _ (by omega)
    refine ⟨hbnd.2.1.trans hcp, fun q hq => ?_⟩
    have hqL : q.length ≤ Q := (hbnd.2.2 q hq).trans hcp
    have hq1 : q.length + 1 ≤ (cQ + 1) * N ^ dQ := by
      have h1 : 1 ≤ N ^ dQ := Nat.one_le_pow dQ N hN1
      have h2 : (cQ + 1) * N ^ dQ = cQ * N ^ dQ + N ^ dQ := by ring
      omega
    have hWbound : ∀ c' d', c' ≤ max cPos cNeg → d' ≤ max dPos dNeg →
        c' * (q.length + 1) ^ d' ≤ W := by
      intro c' d' hc' hd'
      have h1 : (q.length + 1) ^ d' ≤ ((cQ + 1) * N ^ dQ) ^ d' := Nat.pow_le_pow_left hq1 d'
      have h2 : ((cQ + 1) * N ^ dQ) ^ d' ≤ ((cQ + 1) * N ^ dQ) ^ max dPos dNeg :=
        Nat.pow_le_pow_right (by positivity) hd'
      have h3 : ((cQ + 1) * N ^ dQ) ^ max dPos dNeg =
          (cQ + 1) ^ max dPos dNeg * N ^ (dQ * max dPos dNeg) := by
        rw [Nat.mul_pow, ← Nat.pow_mul]
      calc c' * (q.length + 1) ^ d'
          ≤ max cPos cNeg * ((cQ + 1) ^ max dPos dNeg * N ^ (dQ * max dPos dNeg)) :=
            Nat.mul_le_mul hc' (h3 ▸ h1.trans h2)
        _ = (max cPos cNeg * (cQ + 1) ^ max dPos dNeg) * N ^ dW := by ring
        _ ≤ cW * N ^ dW := Nat.mul_le_mul_right _ (by omega)
    exact ⟨hqL, hWbound cPos dPos (le_max_left _ _) (le_max_left _ _),
      hWbound cNeg dNeg (le_max_right _ _) (le_max_right _ _)⟩
  have hTab_bound : Q * (2 * (2 * Q + 1 + W) + 1) ≤ Tab := by
    have hNpow : 1 ≤ N ^ max dQ dW := Nat.one_le_pow _ N hN1
    have hQle : Q ≤ cQ * N ^ max dQ dW := Nat.mul_le_mul_left cQ (hpow (le_max_left dQ dW))
    have hWle : W ≤ cW * N ^ max dQ dW := Nat.mul_le_mul_left cW (hpow (le_max_right dQ dW))
    have hinner : 2 * (2 * Q + 1 + W) + 1 ≤ (4 * cQ + 2 * cW + 3) * N ^ max dQ dW := by
      have hdist : (4 * cQ + 2 * cW + 3) * N ^ max dQ dW =
          4 * (cQ * N ^ max dQ dW) + 2 * (cW * N ^ max dQ dW) + 3 * N ^ max dQ dW := by ring
      omega
    calc Q * (2 * (2 * Q + 1 + W) + 1)
        ≤ Q * ((4 * cQ + 2 * cW + 3) * N ^ max dQ dW) := Nat.mul_le_mul_left Q hinner
      _ = (cQ * (4 * cQ + 2 * cW + 3)) * (N ^ dQ * N ^ max dQ dW) := by ring
      _ = (cQ * (4 * cQ + 2 * cW + 3)) * N ^ dTab := by rw [← Nat.pow_add]
      _ ≤ cTab * N ^ dTab := Nat.mul_le_mul_right _ (by omega)
  have hmTot_bound : 2 * U + 1 + (2 * Tab + 1 + Tab) ≤ mTot := by
    have h1 : 1 ≤ N ^ dTot := Nat.one_le_pow _ N hN1
    have hUle : U ≤ cB * N ^ dTot := Nat.mul_le_mul_left cB (hpow (le_max_left dB dTab))
    have hTle : Tab ≤ cTab * N ^ dTot := Nat.mul_le_mul_left cTab (hpow (le_max_right dB dTab))
    have hdist : mTot = 2 * (cB * N ^ dTot) + 4 * (cTab * N ^ dTot) + 4 * N ^ dTot := by
      dsimp only [mTot, cTot]; ring
    omega
  let inTable : Word → Word → Bool := fun tab q =>
    (decodeWordList tab).any fun e => fstWord e == q
  have hopPos_eval : ∀ (tabs q : Word),
      evalB emptyOracle opPos (pairWord tabs q) = inTable (fstWord tabs) q := fun tabs q => by
    simp [opPos, inTable, evalB_bAnyEntries, evalB, evalW]
  have hopNeg_eval : ∀ (tabs q : Word),
      evalB emptyOracle opNeg (pairWord tabs q) = inTable (sndWord tabs) q := fun tabs q => by
    simp [opNeg, inTable, evalB_bAnyEntries, evalB, evalW]
  have hsim_eval : ∀ uBig : Word,
      evalB emptyOracle simProg (pairWord x uBig) = true ↔
        let u := fstWord uBig
        let posTab := fstWord (sndWord uBig)
        let negTab := sndWord (sndWord uBig)
        u.length ≤ U ∧
        (∀ e ∈ decodeWordList posTab,
          (sndWord e).length ≤ cPos * ((fstWord e).length + 1) ^ dPos ∧
            evalB emptyOracle pPos (pairWord (fstWord e) (sndWord e)) = true) ∧
        (∀ e ∈ decodeWordList negTab,
          (sndWord e).length ≤ cNeg * ((fstWord e).length + 1) ^ dNeg ∧
            evalB emptyOracle pNeg (pairWord (fstWord e) (sndWord e)) = true) ∧
        evalB (inTable posTab) p (pairWord x u) = true ∧
        ∀ q ∈ queriesB (inTable posTab) p (pairWord x u),
          inTable posTab q = true ∨ inTable negTab q = true := by
    intro uBig
    let tabs := sndWord uBig
    let z := pairWord x (fstWord uBig)
    have hsub := (eval_subst_mutual emptyOracle opPos tabs).2 p z
    have hchk := (eval_checkQueries_mutual opPos cqEither tabs).2 p z
    have hOeq : (fun q => evalB emptyOracle opPos (pairWord tabs q)) = inTable (fstWord tabs) :=
      funext fun q => hopPos_eval tabs q
    rw [hOeq] at hsub hchk
    dsimp only [simProg, posEntryOk, negEntryOk, xE, uBigE, uE, tabsE, posE, negE, UE, zE]
    simp only [evalB, evalW, fstWord_pairWord, sndWord_pairWord, List.length_replicate,
      Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, hpPos_eval, hpNeg_eval]
    rw [hsub, hchk]
    simp only [cqEither, evalB_bOr, Bool.or_eq_true, hopPos_eval, hopNeg_eval]
    tauto
  rw [hpB x]
  simp only [evalAlt]
  constructor
  · -- Completeness: given `u` with `evalB L p (pairWord x u) = true`, build verified tables.
    rintro ⟨u, huLen, hpAcc⟩
    let qs := queriesB L p (pairWord x u)
    obtain ⟨hqsLen, hqsEach⟩ := hqBounds L u huLen
    let posEntries : List Word := (qs.filter fun q => L q).map fun q =>
      pairWord q (if h : L q = true then Classical.choose ((hpPos' q).mp h) else [])
    let negEntries : List Word := (qs.filter fun q => !L q).map fun q =>
      pairWord q (if h : L q = false then Classical.choose ((hpNeg' q).mp h) else [])
    let posTab := encodeWordList posEntries
    let negTab := encodeWordList negEntries
    have hpos_mem : ∀ e ∈ posEntries,
        e.length ≤ 2 * Q + 1 + W ∧
        (sndWord e).length ≤ cPos * ((fstWord e).length + 1) ^ dPos ∧
        evalB emptyOracle pPos (pairWord (fstWord e) (sndWord e)) = true := by
      intro e he
      simp only [posEntries, List.mem_map, List.mem_filter] at he
      rcases he with ⟨q, ⟨hq, hLq⟩, rfl⟩
      obtain ⟨hqL, hqW, _⟩ := hqsEach q hq
      have hspec := Classical.choose_spec ((hpPos' q).mp hLq)
      have hdit : (if h : L q = true then Classical.choose ((hpPos' q).mp h) else []) =
          Classical.choose ((hpPos' q).mp hLq) := by split_ifs; rfl
      simp only [fstWord_pairWord, sndWord_pairWord, hdit, pairWord_length]
      exact ⟨by omega, hspec.1, hspec.2⟩
    have hneg_mem : ∀ e ∈ negEntries,
        e.length ≤ 2 * Q + 1 + W ∧
        (sndWord e).length ≤ cNeg * ((fstWord e).length + 1) ^ dNeg ∧
        evalB emptyOracle pNeg (pairWord (fstWord e) (sndWord e)) = true := by
      intro e he
      simp only [negEntries, List.mem_map, List.mem_filter] at he
      rcases he with ⟨q, ⟨hq, hLq⟩, rfl⟩
      have hLq' : L q = false := by simpa using hLq
      obtain ⟨hqL, _, hqW⟩ := hqsEach q hq
      have hspec := Classical.choose_spec ((hpNeg' q).mp hLq')
      have hdit : (if h : L q = false then Classical.choose ((hpNeg' q).mp h) else []) =
          Classical.choose ((hpNeg' q).mp hLq') := by split_ifs; rfl
      simp only [fstWord_pairWord, sndWord_pairWord, hdit, pairWord_length]
      exact ⟨by omega, hspec.1, hspec.2⟩
    have hposLen : posTab.length ≤ Tab := by
      have h1 := encodeWordList_length_le (M := 2 * Q + 1 + W) (fun e he => (hpos_mem e he).1)
      have hcnt : posEntries.length ≤ Q := by
        have : posEntries.length = (qs.filter fun q => L q).length := by simp [posEntries]
        rw [this]; exact (List.length_filter_le _ _).trans hqsLen
      exact h1.trans ((Nat.mul_le_mul_right _ hcnt).trans hTab_bound)
    have hnegLen : negTab.length ≤ Tab := by
      have h1 := encodeWordList_length_le (M := 2 * Q + 1 + W) (fun e he => (hneg_mem e he).1)
      have hcnt : negEntries.length ≤ Q := by
        have : negEntries.length = (qs.filter fun q => !L q).length := by simp [negEntries]
        rw [this]; exact (List.length_filter_le _ _).trans hqsLen
      exact h1.trans ((Nat.mul_le_mul_right _ hcnt).trans hTab_bound)
    have hOpos_eq : ∀ q ∈ qs, inTable posTab q = L q := by
      intro q hq
      dsimp only [inTable, posTab]; rw [decodeWordList_encodeWordList]
      cases hLq : L q
      · apply Bool.eq_false_iff.mpr
        intro ht; rw [List.any_eq_true] at ht
        rcases ht with ⟨e, he, hbeq⟩
        simp only [posEntries, List.mem_map, List.mem_filter] at he
        rcases he with ⟨q', ⟨_, hLq'⟩, rfl⟩
        simp only [fstWord_pairWord, beq_iff_eq] at hbeq
        subst hbeq; rw [hLq] at hLq'; cases hLq'
      · rw [List.any_eq_true]
        refine ⟨pairWord q (if h : L q = true then Classical.choose ((hpPos' q).mp h) else []),
          List.mem_map.mpr ⟨q, List.mem_filter.mpr ⟨hq, hLq⟩, rfl⟩, by simp⟩
    have hpSim : evalB (inTable posTab) p (pairWord x u) = true := by
      rw [← evalB_congr_queries (A₁ := L) (A₂ := inTable posTab) (fun q hq => (hOpos_eq q hq).symm)]
      exact hpAcc
    have hqSim : queriesB (inTable posTab) p (pairWord x u) = qs :=
      ((queries_congr_queries_mutual L (inTable posTab)).2 p _
        (fun q hq => (hOpos_eq q hq).symm)).symm
    let uBig := pairWord u (pairWord posTab negTab)
    have huLenU : u.length ≤ U := huLen
    have huBigLen : uBig.length ≤ mTot := by
      simp only [uBig, pairWord_length]; omega
    refine ⟨uBig, huBigLen, (hsim_eval uBig).mpr ?_⟩
    dsimp only
    simp only [uBig, fstWord_pairWord, sndWord_pairWord]
    refine ⟨huLen, ?_, ?_, hpSim, ?_⟩
    · intro e he
      rw [show decodeWordList posTab = posEntries from decodeWordList_encodeWordList _] at he
      exact ⟨(hpos_mem e he).2.1, (hpos_mem e he).2.2⟩
    · intro e he
      rw [show decodeWordList negTab = negEntries from decodeWordList_encodeWordList _] at he
      exact ⟨(hneg_mem e he).2.1, (hneg_mem e he).2.2⟩
    · rw [hqSim]; intro q hq
      cases hLq : L q
      · right
        dsimp only [inTable, negTab]
        rw [decodeWordList_encodeWordList, List.any_eq_true]
        refine ⟨pairWord q (if h : L q = false then Classical.choose ((hpNeg' q).mp h) else []),
          List.mem_map.mpr ⟨q, List.mem_filter.mpr ⟨hq, by simp [hLq]⟩, rfl⟩, by simp⟩
      · left; rw [hOpos_eq q hq, hLq]
  · -- Soundness: verified positive and negative tables force `inTable posTab q = L q` on all queries.
    rintro ⟨uBig, _, hAcc⟩
    have hres := (hsim_eval uBig).mp hAcc
    dsimp only at hres
    rcases hres with ⟨huLen, hposOk, hnegOk, hpSim, hqCov⟩
    set u := fstWord uBig
    set posTab := fstWord (sndWord uBig)
    set negTab := sndWord (sndWord uBig)
    have hpos_sound : ∀ q, inTable posTab q = true → L q = true := by
      intro q hq
      dsimp only [inTable] at hq
      rw [List.any_eq_true] at hq
      rcases hq with ⟨e, he, hbeq⟩
      simp only [beq_iff_eq] at hbeq
      rw [← hbeq]
      exact (hpPos' (fstWord e)).mpr ⟨sndWord e, hposOk e he⟩
    have hneg_sound : ∀ q, inTable negTab q = true → L q = false := by
      intro q hq
      dsimp only [inTable] at hq
      rw [List.any_eq_true] at hq
      rcases hq with ⟨e, he, hbeq⟩
      simp only [beq_iff_eq] at hbeq
      rw [← hbeq]
      exact (hpNeg' (fstWord e)).mpr ⟨sndWord e, hnegOk e he⟩
    have hag : ∀ q ∈ queriesB (inTable posTab) p (pairWord x u), inTable posTab q = L q := by
      intro q hq
      rcases hqCov q hq with hp | hn
      · rw [hp, hpos_sound q hp]
      · have hLf : L q = false := hneg_sound q hn
        cases hO : inTable posTab q
        · exact hLf.symm
        · have hLt := hpos_sound q hO; rw [hLf] at hLt; cases hLt
    refine ⟨u, huLen, ?_⟩
    rw [← evalB_congr_queries hag]
    exact hpSim

/-- **Exact Characterization of `L₁` Inside `NP`:**
For any `L ∈ NP`, `L ∈ L₁` (`NP^L = NP`) if and only if `L ∈ NP ∩ co-NP`. -/
theorem sch88_L1_iff_np_inter_conp {L : Word → Bool} (hNP : InNP0 L) :
    InLow 1 L ↔ InNP0 L ∧ InCoNP0 L :=
  ⟨fun h => ⟨hNP, sch88_inCoNP0_of_inLow1 h⟩, fun ⟨h1, h2⟩ => sch88_np_inter_conp_in_L1 h1 h2⟩

/-- **Sharpness at Level `1` for Graph Isomorphism:**
Placing `GI` in `L₁` is equivalent to `GI ∈ co-NP` (i.e., `GNI ∈ NP`), which remains open;
Schöning's `GI ∈ L₂` theorem strictly weakens `GNI ∈ NP` to `GNI ∈ AM`. -/
theorem sch88_gi_in_L1_iff_coNP : InLow 1 giLang ↔ InCoNP0 giLang := by
  have h := sch88_L1_iff_np_inter_conp sch88_gi_in_NP
  exact ⟨fun h1 => (h.mp h1).2, fun h2 => h.mpr ⟨sch88_gi_in_NP, h2⟩⟩

/-- Every `co-NP` language embeds into perfect-completeness `co-AM₁` (`0` random coins). -/
theorem sch88_inCoNP0_to_inCoAM1 {L : Word → Bool} (h : InCoNP0 L) : InCoAM1 L :=
  inNP0_to_inAM1 ((inPiK_iff_compl_inSigmaK 1 emptyOracle L).mp h)

/-- **Hierarchy Monotonicity (`L₀ ⊆ L₁`):** every `L ∈ L₀ = P` lies in `L₁`. -/
theorem sch88_L0_subset_L1 {L : Word → Bool} (h : InLow 0 L) : InLow 1 L :=
  sch88_inLow_of_inP0 1 (sch88_inP0_of_inLow0 h)

/-- **Hierarchy Monotonicity (`L₁ ∩ NP ⊆ L₂`):** every `L ∈ NP ∩ L₁` lies in `L₂`, via
`NP ∩ co-NP ⊆ NP ∩ co-AM ⊆ L₂`. -/
theorem sch88_L1_subset_L2 {L : Word → Bool} (hNP : InNP0 L) (h : InLow 1 L) : InLow 2 L :=
  sch88_np_inter_coam_in_L2 hNP (inAM1_to_inAM (sch88_inCoNP0_to_inCoAM1 (sch88_inCoNP0_of_inLow1 h)))

/-- **Hierarchy Monotonicity (`L₀ ⊆ L₂`):** every `L ∈ L₀ = P` lies in `L₂`. -/
theorem sch88_L0_subset_L2 {L : Word → Bool} (h : InLow 0 L) : InLow 2 L :=
  sch88_inLow_of_inP0 2 (sch88_inP0_of_inLow0 h)

/-! ## Section 2: Sharpness of the Union-Bound Error Threshold (`error < 1/k` vs `error = 1/k`) -/

/-- Cheating-branch predicate for the `4`-branch, `4`-coin sharpness counterexample: branch `i`
cheats on random challenge `r` iff `r = i`. -/
def sharpCounterBranch (i r : Fin 4) : Bool := decide (r = i)

/-- **Sharpness Counterexample (`error = 1/k` Breaks the Union Bound, `decide`):**
With `k = 4` cheating branches over `4` random Arthur challenges (`Fin 4`), each branch succeeds
on exactly `1 / 4 = 1 / k` of the challenges, yet their union covers `4 / 4` (100%) of all
challenges — leaving `0` uncheatable coins. Hence strict amplification `error < 1 / k` in
`sch88_np_inter_coam1_in_Pi2` is quantitatively sharp. -/
theorem sch88_union_bound_sharpness_counterexample :
    (∀ i : Fin 4, 4 * ((List.finRange 4).filter (sharpCounterBranch i)).length = 4) ∧
    ((List.finRange 4).filter fun r =>
      !(List.finRange 4).any fun i => sharpCounterBranch i r).length = 0 := by
  decide

/-- Cheating-branch predicate for the `3`-branch, `16`-coin union-bound witness:
the `3` branches cheat on coins `0`, `5`, and `11` respectively (`≤ 1 / 16` each). -/
def unionWitnessBranch (i : Fin 3) (r : Fin 16) : Bool :=
  match i.val with
  | 0 => decide (r.val = 0)
  | 1 => decide (r.val = 5)
  | _ => decide (r.val = 11)

/-- **Executable Witness 4 (Union Bound Over `16` Challenges, `decide`):**
`3` cheating branches each covering `≤ 1` of `16` random challenges leave `13 ≥ 13` strictly
uncheatable Arthur challenges. -/
theorem sch88_witness4_union_bound_16_decide :
    (∀ i : Fin 3, ((List.finRange 16).filter (unionWitnessBranch i)).length ≤ 1) ∧
    ((List.finRange 16).filter fun r =>
      !(List.finRange 3).any fun i => unionWitnessBranch i r).length = 13 ∧
    13 ≤ ((List.finRange 16).filter fun r =>
      !(List.finRange 3).any fun i => unionWitnessBranch i r).length := by
  decide

/-! ## Section 3: Executable `decide` Witnesses on `n = 3` Simple Graphs -/

/-- The complete graph `K₃` on `Fin 3` (all `3` unordered pairs of distinct vertices adjacent). -/
def k3Graph : SimpleGraphFin 3 where
  adj u v := decide (u ≠ v)
  symm u v := by simp [ne_comm]
  loopless u := by simp

/-- The `3`-vertex path graph `P₃` (`0 — 1 — 2`, with non-edge `{0, 2}`). -/
def p3Graph : SimpleGraphFin 3 where
  adj u v := decide ((u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 0) ∨
    (u.val = 1 ∧ v.val = 2) ∨ (u.val = 2 ∧ v.val = 1))
  symm u v := by
    rcases u with ⟨u, hu⟩; rcases v with ⟨v, hv⟩
    match u, v with
    | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 => rfl
  loopless u := by
    rcases u with ⟨u, hu⟩
    match u with
    | 0 | 1 | 2 => rfl

/-- The `3`-cycle permutation `(0 1 2)` on `Fin 3`, sending `0 ↦ 1 ↦ 2 ↦ 0`. -/
def cycle3 : Equiv.Perm (Fin 3) where
  toFun := fun i => match i with
    | ⟨0, _⟩ => ⟨1, by decide⟩
    | ⟨1, _⟩ => ⟨2, by decide⟩
    | ⟨2, _⟩ => ⟨0, by decide⟩
  invFun := fun i => match i with
    | ⟨0, _⟩ => ⟨2, by decide⟩
    | ⟨1, _⟩ => ⟨0, by decide⟩
    | ⟨2, _⟩ => ⟨1, by decide⟩
  left_inv := fun ⟨i, hi⟩ => match i with | 0 | 1 | 2 => rfl
  right_inv := fun ⟨i, hi⟩ => match i with | 0 | 1 | 2 => rfl

/-- The relabeled path `P₃'` obtained by applying `cycle3` to `p3Graph`. -/
def p3Shift : SimpleGraphFin 3 := permuteGraph cycle3 p3Graph

/-- Canonical isomorphism witnessing `IsGraphIso p3Graph p3Shift cycle3`. -/
theorem p3Iso_cycle3 : IsGraphIso p3Graph p3Shift cycle3 := rfl

/-- Existential isomorphism witness `GraphIso p3Graph p3Shift`. -/
theorem p3Iso : GraphIso p3Graph p3Shift := ⟨cycle3, p3Iso_cycle3⟩

/-- Flattened `9`-bit adjacency matrix of a `3`-vertex simple graph for fast `decide` equality. -/
def adjBits3 (G : SimpleGraphFin 3) : List Bool :=
  (List.finRange 3).flatMap fun u => (List.finRange 3).map fun v => G.adj u v

/-- Explicit list of all `6` permutations in `S₃ = Equiv.Perm (Fin 3)`. -/
def allPerms3 : List (Equiv.Perm (Fin 3)) :=
  [ Equiv.refl (Fin 3),
    cycle3,
    cycle3 * cycle3,
    Equiv.swap (0 : Fin 3) (1 : Fin 3),
    Equiv.swap (0 : Fin 3) (2 : Fin 3),
    Equiv.swap (1 : Fin 3) (2 : Fin 3) ]

/-- `allPerms3` has exact length `6 = 3!`. -/
theorem allPerms3_length : allPerms3.length = 6 := rfl

/-- Every element of `Fin 3` is `0`, `1`, or `2`. -/
private theorem fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  rcases i with ⟨v, hv⟩
  match v with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr (Or.inl rfl)
  | 2 => exact Or.inr (Or.inr rfl)

/-- Every permutation of `Fin 3` belongs to `allPerms3`. -/
theorem allPerms3_complete (π : Equiv.Perm (Fin 3)) : π ∈ allPerms3 := by
  have h0 := fin3_cases (π 0)
  have h1 := fin3_cases (π 1)
  have h2 := fin3_cases (π 2)
  have hne01 : π 0 ≠ π 1 := fun h => absurd (π.injective h) (by decide)
  have hne02 : π 0 ≠ π 2 := fun h => absurd (π.injective h) (by decide)
  have hne12 : π 1 ≠ π 2 := fun h => absurd (π.injective h) (by decide)
  have hExt : ∀ σ : Equiv.Perm (Fin 3), π 0 = σ 0 → π 1 = σ 1 → π 2 = σ 2 → π = σ := by
    intro σ e0 e1 e2; ext i
    rcases fin3_cases i with rfl | rfl | rfl
    · exact congrArg Fin.val e0
    · exact congrArg Fin.val e1
    · exact congrArg Fin.val e2
  rcases h0 with h0 | h0 | h0 <;> rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2
  all_goals first
    | (rw [h0, h1] at hne01; exact absurd rfl hne01)
    | (rw [h0, h2] at hne02; exact absurd rfl hne02)
    | (rw [h1, h2] at hne12; exact absurd rfl hne12)
    | (simp only [allPerms3, List.mem_cons, List.not_mem_nil, or_false]
       first
         | exact Or.inl (hExt _ (by rw [h0]; decide) (by rw [h1]; decide) (by rw [h2]; decide))
         | exact Or.inr (Or.inl
             (hExt _ (by rw [h0]; decide) (by rw [h1]; decide) (by rw [h2]; decide)))
         | exact Or.inr (Or.inr (Or.inl
             (hExt _ (by rw [h0]; decide) (by rw [h1]; decide) (by rw [h2]; decide))))
         | exact Or.inr (Or.inr (Or.inr (Or.inl
             (hExt _ (by rw [h0]; decide) (by rw [h1]; decide) (by rw [h2]; decide)))))
         | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
             (hExt _ (by rw [h0]; decide) (by rw [h1]; decide) (by rw [h2]; decide))))))
         | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
             (hExt _ (by rw [h0]; decide) (by rw [h1]; decide) (by rw [h2]; decide)))))))

/-- Complete enumeration of all `2 · 3! = 12` single-round Arthur challenges `(b, π)` on `n = 3`. -/
def gmwChallenges3 : List (Bool × Equiv.Perm (Fin 3)) :=
  [false, true].flatMap fun b => allPerms3.map fun π => (b, π)

/-- Concrete deterministic prover distinguishing `K₃` (6 directed edges) from `P₃` (4 directed edges). -/
def proverK3P3 (H : SimpleGraphFin 3) : Bool :=
  decide ((adjBits3 H).count true == 4)

/-- `K₃` and `P₃` are non-isomorphic (`¬ GraphIso k3Graph p3Graph`). -/
theorem k3_not_iso_p3 : ¬ GraphIso k3Graph p3Graph := by
  rintro ⟨π, hπ⟩
  have hmem := allPerms3_complete π
  have hbad : ∀ σ ∈ allPerms3,
      ∃ u v : Fin 3, p3Graph.adj (σ u) (σ v) ≠ k3Graph.adj u v := by decide
  obtain ⟨u, v, hne⟩ := hbad π hmem
  exact hne ((isGraphIso_iff_adj k3Graph p3Graph π).mp hπ u v)

/-- **Executable Witness 1 (Completeness `12/12` on Non-Isomorphic `K₃` vs `P₃`, `decide`):**
Every one of the `2 · 3! = 12` Arthur challenges `(b, π)` yields a graph whose adjacency matrix
uniquely identifies `b`, giving `12/12` completeness for `proverK3P3` and pairwise disjointness
between the `K₃` and `P₃` orbits. -/
theorem sch88_witness1_k3_p3_completeness_decide :
    gmwChallenges3.length = 12 ∧
    (gmwChallenges3.filter fun c =>
      proverK3P3 (gmwChallenge k3Graph p3Graph c) == c.1).length = 12 ∧
    (allPerms3.all fun π₀ => allPerms3.all fun π₁ =>
      adjBits3 (permuteGraph π₀ k3Graph) != adjBits3 (permuteGraph π₁ p3Graph)) = true := by
  decide

/-- **Executable Witness 2 (Soundness `≤ 6/12 = 1/2` on Isomorphic `P₃` vs `P₃'`, `decide`):**
For the isomorphic pair `(p3Graph, p3Shift)` with `p3Iso_cycle3 : IsGraphIso p3Graph p3Shift cycle3`,
`flipChallenge cycle3` is an exact involution on the `12` challenges that preserves the
challenge graph `adjBits3 (gmwChallenge p3Graph p3Shift c)` while flipping `c.1`; the canonical
constant-`false` prover wins on `6/12` challenges (`decide`), and by `gmw_soundness_half` every
deterministic prover succeeds on at most `6/12` of all challenges. -/
theorem sch88_witness2_p3_iso_flip_soundness_decide :
    (gmwChallenges3.all fun c =>
      let c' := flipChallenge cycle3 c
      c'.1 == !c.1 &&
      (adjBits3 (gmwChallenge p3Graph p3Shift c) ==
        adjBits3 (gmwChallenge p3Graph p3Shift c'))) = true ∧
    (gmwChallenges3.filter fun c => false == c.1).length = 6 ∧
    ∀ P : SimpleGraphFin 3 → Bool,
      2 * gmwAcceptCount p3Graph p3Shift P ≤ 12 := by
  refine ⟨by decide, by decide, fun P => ?_⟩
  have h := gmw_soundness_half p3Iso P
  have h6 : 2 * Nat.factorial 3 = 12 := by decide
  rw [h6] at h; exact h

/-- **Executable Witness 3 (`2`-Round Parallel Repetition Soundness `36/144 = 1/4`, `decide`):**
Over all `12 × 12 = 144` two-round challenges `(c₁, c₂)` on `(p3Graph, p3Shift)`, flipping either
or both coordinates via `flipChallenge cycle3` preserves the observed graph pair `(H₁, H₂)`
(`decide`), the canonical constant-`(false, false)` prover succeeds on `36 / 144 = 1/4`
(`decide`), and by `gmw_parallel_soundness_pow` every deterministic prover succeeds on at most
`36/144 = 1/4` of all `144` challenges. -/
theorem sch88_witness3_parallel2_soundness_decide :
    (gmwChallenges3.map fun _ => gmwChallenges3.length).sum = 144 ∧
    (gmwChallenges3.all fun c₁ => gmwChallenges3.all fun c₂ =>
      let c₁' := flipChallenge cycle3 c₁
      let c₂' := flipChallenge cycle3 c₂
      (adjBits3 (gmwChallenge p3Graph p3Shift c₁) ==
        adjBits3 (gmwChallenge p3Graph p3Shift c₁')) &&
      (adjBits3 (gmwChallenge p3Graph p3Shift c₂) ==
        adjBits3 (gmwChallenge p3Graph p3Shift c₂'))) = true ∧
    (gmwChallenges3.map fun c₁ =>
      (gmwChallenges3.filter fun c₂ => (false == c₁.1) && (false == c₂.1)).length).sum = 36 ∧
    ∀ P : (Fin 2 → SimpleGraphFin 3) → (Fin 2 → Bool),
      4 * gmwParallelAcceptCount p3Graph p3Shift P ≤ 144 := by
  refine ⟨by decide, by decide, by decide, fun P => ?_⟩
  have h := gmw_parallel_soundness_pow (t := 2) p3Iso P
  have h144 : (2 * Nat.factorial 3) ^ 2 = 144 := by decide
  rw [h144] at h; simpa using h

end PNP.Sch88
