import PNP.UniformOUHCanonicalOptP

/-!
# Canonical Four-Way `OGTD[NP] = P/OptP` Equivalence (`TR26-352` Section 3)

This module proves Lemma 3.1 and Corollary 3.2 of Edward A. Hirsch
(*A note on input-oblivious unambiguous hierarchies*, `ECCC TR26-352`, 2026) natively on
uniform clocked `BinaryMachine.Program`s and `ClockedOracleMachine`s, building on the compiled
machines in `PNP.UniformOUHCanonicalOptP`:

1. **`inBM_OGTD_NP_implies_inBM_P_OptP` (`OGTD[NP] ⊆ P/OptP`):** Serializes the oracle query
   transcript and `NP` certificates of an `OGTD[NP]` transducer into fixed-width slots and
   proves that the lexicographically largest verified `OptP` string agrees with the canonical
   `NP` oracle on every adaptive query.
2. **`inBM_P_OptP_implies_inBM_OUGTD_ONP_coONP` (`P/OptP ⊆ OUGTD[FP^{ONP}, coONP, P]`):**
   Recovers the lexicographically largest `OptP` advice bit-by-bit via a length-tagged `ONP`
   prefix-comparison oracle and checks maximality via a `coONP` tester.
3. **`lem_3_1_ogtd_np_canonical` & `cor_3_2_ogtd_np_eq_p_optp`:** Establishes the complete
   four-way equivalence `OGTD[NP] = OGTD[ONP] = OUGTD[FP^{ONP}, coONP, P] = P/OptP`.
-/

namespace PNP.UniformOUHCanonicalEquiv

open PNP.OracleCircuit hiding Word
open PNP.FiniteSearch
open PNP.BinaryMachine hiding Word
open PNP.BinarySubroutineComposition
open PNP.BinaryBlock
open PNP.ClockedSearch
open PNP.FramedCallLayout
open PNP.SATCertificate hiding Word
open PNP.ConstructiveKarpLipton hiding Word
open PNP.SATUniversalSearch
open PNP.OptimalProofSystems
open PNP.KannanTheorem hiding Word
open PNP.SymmetricAlternationKannan hiding Word
open PNP.UniformOMCollapse hiding Word
open PNP.ClockedAlternationCore hiding Word
open PNP.ClockedAlternationHierarchy
open PNP.UniformOUP
open PNP.UniformOUHHierarchy
open PNP.UniformOUHMainTheorems
open PNP.UniformOUHTallyCollapse
open PNP.UniformOUHCanonicalCollapse
open PNP.UniformOUHCanonicalOptP

/-! ## Section 1: `OGTD[NP] ⊆ P/OptP` via Lexicographically Maximal Witness Transcripts -/

section OGTDToOptPSoundness

private lemma promiseValid_self (O_yes : Word → Bool) :
    PromiseValid O_yes (fun q => !O_yes q) O_yes :=
  fun q => ⟨fun hq => hq, fun hq => by cases h : O_yes q <;> simp_all⟩

private lemma verifySlotFn_append {pA : BinaryMachine.Program} {cwA kwA ctA ktA Wmax : Nat}
    {q slot tail₁ : Word} {y : Bool}
    (hslot : slot.length = 1 + Wmax)
    (hv : verifySlotFn pA cwA kwA ctA ktA Wmax q (slot ++ tail₁) = some (y, tail₁)) :
    ∀ tail₂ : Word, verifySlotFn pA cwA kwA ctA ktA Wmax q (slot ++ tail₂) = some (y, tail₂) := by
  intro tail₂
  cases slot with
  | nil => simp only [List.length_nil] at hslot; omega
  | cons b0 rest =>
      simp only [List.length_cons] at hslot
      have hrest : rest.length = Wmax := by omega
      have h1_not_lt : ¬ (rest ++ tail₁).length < Wmax := by simp [hrest]
      have h2_not_lt : ¬ (rest ++ tail₂).length < Wmax := by simp [hrest]
      have ht1 : (rest ++ tail₁).take Wmax = rest := by simp [hrest]
      have ht2 : (rest ++ tail₂).take Wmax = rest := by simp [hrest]
      have hd1 : (rest ++ tail₁).drop Wmax = tail₁ := by simp [hrest]
      have hd2 : (rest ++ tail₂).drop Wmax = tail₂ := by simp [hrest]
      simp only [verifySlotFn, List.cons_append, h1_not_lt, ↓reduceIte, ht1, hd1] at hv
      simp only [verifySlotFn, List.cons_append, h2_not_lt, ↓reduceIte, ht2, hd2]
      cases b0 <;> simp_all

private lemma verifySlotFn_split {pA : BinaryMachine.Program} {cwA kwA ctA ktA Wmax : Nat}
    {q rem rem' : Word} {y : Bool}
    (hv : verifySlotFn pA cwA kwA ctA ktA Wmax q rem = some (y, rem')) :
    ∃ rest, rem = (y :: rest.take Wmax) ++ rem' ∧ (y :: rest.take Wmax).length = 1 + Wmax ∧
      rem = y :: rest ∧ rem' = rest.drop Wmax ∧ Wmax ≤ rest.length ∧
      verifySlotFn pA cwA kwA ctA ktA Wmax q ((y :: rest.take Wmax) ++ rem') = some (y, rem') := by
  cases rem with
  | nil => simp [verifySlotFn] at hv
  | cons b0 rest =>
      have hv0 := hv
      dsimp only [verifySlotFn] at hv
      by_cases hlt : rest.length < Wmax
      · simp [hlt] at hv
      · simp only [hlt, ↓reduceIte] at hv
        have hW : Wmax ≤ rest.length := by omega
        cases b0
        · simp only [↓reduceIte] at hv
          by_cases hslot : (rest.take Wmax == List.replicate Wmax false) = true
          · simp only [hslot, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hv
            rcases hv with ⟨rfl, rfl⟩
            have heq : (false :: rest.take Wmax) ++ rest.drop Wmax = false :: rest := by
              simp [List.take_append_drop]
            refine ⟨rest, heq.symm, ?_, rfl, rfl, hW, ?_⟩
            · simp [List.length_take, hW]; omega
            · rwa [heq]
          · simp [hslot] at hv
        · simp only [Bool.true_eq_false, ↓reduceIte] at hv
          by_cases hwl : (rest.take Wmax).length < cwA * (q.length + 1) ^ kwA
          · simp only [hwl, ↓reduceIte] at hv; cases hv
          · simp only [hwl, ↓reduceIte] at hv
            by_cases hz : ((rest.take Wmax).drop (cwA * (q.length + 1) ^ kwA) ==
                List.replicate ((rest.take Wmax).drop (cwA * (q.length + 1) ^ kwA)).length false) = true
            · simp only [hz, ↓reduceIte] at hv
              by_cases hev : BinaryMachine.evaluate pA
                  (q ++ (rest.take Wmax).take (cwA * (q.length + 1) ^ kwA))
                  (ctA * (q.length + 1) ^ ktA) = some true
              · simp only [hev, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hv
                rcases hv with ⟨rfl, rfl⟩
                have heq : (true :: rest.take Wmax) ++ rest.drop Wmax = true :: rest := by
                  simp [List.take_append_drop]
                refine ⟨rest, heq.symm, ?_, rfl, rfl, hW, ?_⟩
                · simp [List.length_take, hW]; omega
                · rwa [heq]
              · simp only [hev, ↓reduceIte] at hv; cases hv
            · simp only [hz, Bool.false_eq_true, ↓reduceIte] at hv; cases hv

private lemma verifySlotFn_sound_true {pA : BinaryMachine.Program} {cwA kwA ctA ktA Wmax Lmax : Nat}
    {O_yes : Word → Bool}
    (hNP : ∀ x : Word, O_yes x = true ↔
      ∃ w : Word, w.length = cwA * (x.length + 1) ^ kwA ∧
        BinaryMachine.evaluate pA (x ++ w) (ctA * (x.length + 1) ^ ktA) = some true)
    (hW : cwA * (Lmax + 1) ^ kwA ≤ Wmax)
    {q rem rem' : Word} (hq : q.length ≤ Lmax)
    (hv : verifySlotFn pA cwA kwA ctA ktA Wmax q rem = some (true, rem')) :
    O_yes q = true := by
  cases rem with
  | nil => simp [verifySlotFn] at hv
  | cons b0 rest =>
      dsimp only [verifySlotFn] at hv
      by_cases hlt : rest.length < Wmax
      · simp [hlt] at hv
      · simp only [hlt, ↓reduceIte] at hv
        cases b0
        · simp only [↓reduceIte] at hv
          split_ifs at hv; cases hv
        · simp only [Bool.true_eq_false, ↓reduceIte] at hv
          split_ifs at hv with hlen hzero hev
          · refine (hNP q).2 ⟨(rest.take Wmax).take (cwA * (q.length + 1) ^ kwA), ?_, hev⟩
            have hW_rest : Wmax ≤ rest.length := by omega
            have hlen_slot : (rest.take Wmax).length = Wmax := by simp [List.length_take, hW_rest]
            have hwl' : cwA * (q.length + 1) ^ kwA ≤ (rest.take Wmax).length := by
              rw [hlen_slot]
              exact le_trans (Nat.mul_le_mul_left cwA (Nat.pow_le_pow_left (by omega) kwA)) hW
            rw [List.length_take]
            exact Nat.min_eq_left hwl'

private lemma verifyRoundFn_split {M : ClockedOracleMachine} {pA : BinaryMachine.Program}
    {cwA kwA ctA ktA Wmax : Nat} {pkt : Word} :
    ∀ {r : Nat} {ansFwd rem ansEnd remEnd : Word},
      verifyRoundFn M pA cwA kwA ctA ktA Wmax pkt r ansFwd rem = some (ansEnd, remEnd) →
      ∃ p : Word, p.length = r * (1 + Wmax) ∧ rem = p ++ remEnd ∧
        ∀ tail : Word,
          verifyRoundFn M pA cwA kwA ctA ktA Wmax pkt r ansFwd (p ++ tail) = some (ansEnd, tail)
  | 0, ansFwd, rem, ansEnd, remEnd, hv => by
      simp only [verifyRoundFn, Option.some.injEq, Prod.mk.injEq] at hv
      rcases hv with ⟨rfl, rfl⟩
      exact ⟨[], by simp, rfl, fun tail => by simp [verifyRoundFn]⟩
  | r + 1, ansFwd, rem, ansEnd, remEnd, hv => by
      dsimp only [verifyRoundFn] at hv
      cases hs : verifySlotFn pA cwA kwA ctA ktA Wmax
          (bmBuildQuery M.p_qcont M.p_qbit M.cq M.kq (M.maxQueryLen pkt) pkt ansFwd) rem with
      | none => rw [hs] at hv; cases hv
      | some res =>
          rcases res with ⟨y, rem1⟩
          rw [hs] at hv
          obtain ⟨rest, hrem_eq, hslot_len, _, _, _, hs_app⟩ := verifySlotFn_split hs
          obtain ⟨p2, hp2_len, hrem1_eq, hv2⟩ := verifyRoundFn_split hv
          refine ⟨(y :: rest.take Wmax) ++ p2, ?_, ?_, fun tail => ?_⟩
          · rw [List.length_append, hslot_len, hp2_len, Nat.succ_mul, Nat.add_comm (1 + Wmax)]
          · rw [hrem_eq, hrem1_eq, List.append_assoc]
          · dsimp only [verifyRoundFn]
            rw [List.append_assoc]
            rw [verifySlotFn_append hslot_len hs_app (p2 ++ tail)]
            exact hv2 tail

private lemma verifyOuterFn_split {G : ClockedOracleTransducer} {pA : BinaryMachine.Program}
    {cwA kwA ctA ktA Wmax n : Nat} :
    ∀ {m i : Nat} {rem remEnd : Word},
      verifyOuterFn G pA cwA kwA ctA ktA Wmax n m i rem = some remEnd →
      ∃ p : Word, rem = p ++ remEnd ∧
        ∀ tail : Word, verifyOuterFn G pA cwA kwA ctA ktA Wmax n m i (p ++ tail) = some tail
  | 0, _, rem, remEnd, hv => by
      simp only [verifyOuterFn, Option.some.injEq] at hv
      subst hv
      exact ⟨[], rfl, fun tail => by simp [verifyOuterFn]⟩
  | m + 1, i, rem, remEnd, hv => by
      dsimp only [verifyOuterFn] at hv
      cases hr : verifyRoundFn G.mach pA cwA kwA ctA ktA Wmax
          (pairPacket (List.replicate n true) (List.replicate i true))
          (G.mach.queryCount (pairPacket (List.replicate n true) (List.replicate i true))) [] rem with
      | none => rw [hr] at hv; cases hv
      | some res =>
          rcases res with ⟨ans, rem1⟩
          rw [hr] at hv
          obtain ⟨p1, _, hrem_eq, hr_app⟩ := verifyRoundFn_split hr
          obtain ⟨p2, hrem1_eq, hv2⟩ := verifyOuterFn_split hv
          refine ⟨p1 ++ p2, ?_, fun tail => ?_⟩
          · rw [hrem_eq, hrem1_eq, List.append_assoc]
          · dsimp only [verifyOuterFn]
            rw [List.append_assoc, hr_app (p2 ++ tail)]
            exact hv2 tail

private lemma verifyRoundFn_matches_decideRoundFn {M : ClockedOracleMachine}
    {pA : BinaryMachine.Program} {cwA kwA ctA ktA Wmax : Nat} {pkt : Word} :
    ∀ {r : Nat} {ansFwd rem ansEnd remEnd : Word},
      verifyRoundFn M pA cwA kwA ctA ktA Wmax pkt r ansFwd rem = some (ansEnd, remEnd) →
      decideRoundFn M Wmax pkt r ansFwd rem = some (ansEnd, remEnd)
  | 0, ansFwd, rem, ansEnd, remEnd, hv => by
      simp only [verifyRoundFn] at hv
      simpa [decideRoundFn] using hv
  | r + 1, ansFwd, rem, ansEnd, remEnd, hv => by
      dsimp only [verifyRoundFn] at hv
      cases hs : verifySlotFn pA cwA kwA ctA ktA Wmax
          (bmBuildQuery M.p_qcont M.p_qbit M.cq M.kq (M.maxQueryLen pkt) pkt ansFwd) rem with
      | none => rw [hs] at hv; cases hv
      | some res =>
          rcases res with ⟨y, rem1⟩
          rw [hs] at hv
          obtain ⟨rest, _, _, rfl, rfl, hW, _⟩ := verifySlotFn_split hs
          dsimp only [decideRoundFn]
          have hnotlt : ¬ rest.length < Wmax := by omega
          simp only [hnotlt, ↓reduceIte]
          exact verifyRoundFn_matches_decideRoundFn hv

private lemma verifyRoundFn_totalLen {M : ClockedOracleMachine} {pA : BinaryMachine.Program}
    {cwA kwA ctA ktA Wmax : Nat} {pkt : Word} {r : Nat} {ansFwd rem ansEnd remEnd : Word}
    (hv : verifyRoundFn M pA cwA kwA ctA ktA Wmax pkt r ansFwd rem = some (ansEnd, remEnd)) :
    rem.length = r * (1 + Wmax) + remEnd.length := by
  obtain ⟨p, hp, hrem, _⟩ := verifyRoundFn_split hv
  rw [hrem, List.length_append, hp]

private lemma verifyOuterFn_totalLen {G : ClockedOracleTransducer} {pA : BinaryMachine.Program}
    {cwA kwA ctA ktA Wmax n : Nat} :
    ∀ {m i : Nat} {rem remEnd : Word},
      verifyOuterFn G pA cwA kwA ctA ktA Wmax n m i rem = some remEnd →
      remEnd.length ≤ rem.length
  | 0, _, rem, remEnd, hv => by
      simp only [verifyOuterFn, Option.some.injEq] at hv
      subst hv; exact le_rfl
  | m + 1, i, rem, remEnd, hv => by
      dsimp only [verifyOuterFn] at hv
      cases hr : verifyRoundFn G.mach pA cwA kwA ctA ktA Wmax
          (pairPacket (List.replicate n true) (List.replicate i true))
          (G.mach.queryCount (pairPacket (List.replicate n true) (List.replicate i true))) [] rem with
      | none => rw [hr] at hv; cases hv
      | some res =>
          rcases res with ⟨ans, rem1⟩
          rw [hr] at hv
          have h1 := verifyRoundFn_totalLen hr
          have h2 := verifyOuterFn_totalLen hv
          omega

private lemma verifyRoundFn_add {M : ClockedOracleMachine} {pA : BinaryMachine.Program}
    {cwA kwA ctA ktA Wmax : Nat} {pkt : Word} :
    ∀ (r₁ r₂ : Nat) (ansFwd rem : Word),
      verifyRoundFn M pA cwA kwA ctA ktA Wmax pkt (r₁ + r₂) ansFwd rem =
        match verifyRoundFn M pA cwA kwA ctA ktA Wmax pkt r₁ ansFwd rem with
        | none => none
        | some (ansMid, remMid) =>
            verifyRoundFn M pA cwA kwA ctA ktA Wmax pkt r₂ ansMid remMid
  | 0, r₂, ansFwd, rem => by
      simp [verifyRoundFn]
  | r₁ + 1, r₂, ansFwd, rem => by
      rw [Nat.add_right_comm]
      dsimp only [verifyRoundFn]
      cases hs : verifySlotFn pA cwA kwA ctA ktA Wmax
          (bmBuildQuery M.p_qcont M.p_qbit M.cq M.kq (M.maxQueryLen pkt) pkt ansFwd) rem with
      | none => simp
      | some res =>
          rcases res with ⟨y, rem'⟩
          simp only
          exact verifyRoundFn_add r₁ r₂ (ansFwd ++ [y]) rem'

private lemma verifyOuterFn_add {G : ClockedOracleTransducer} {pA : BinaryMachine.Program}
    {cwA kwA ctA ktA Wmax n : Nat} :
    ∀ (m₁ m₂ i : Nat) (rem : Word),
      verifyOuterFn G pA cwA kwA ctA ktA Wmax n (m₁ + m₂) i rem =
        match verifyOuterFn G pA cwA kwA ctA ktA Wmax n m₁ i rem with
        | none => none
        | some remMid => verifyOuterFn G pA cwA kwA ctA ktA Wmax n m₂ (i + m₁) remMid
  | 0, m₂, i, rem => by
      simp [verifyOuterFn]
  | m₁ + 1, m₂, i, rem => by
      rw [Nat.add_right_comm]
      dsimp only [verifyOuterFn]
      cases hr : verifyRoundFn G.mach pA cwA kwA ctA ktA Wmax
          (pairPacket (List.replicate n true) (List.replicate i true))
          (G.mach.queryCount (pairPacket (List.replicate n true) (List.replicate i true))) [] rem with
      | none => simp
      | some res =>
          rcases res with ⟨ans, rem'⟩
          simp only
          rw [verifyOuterFn_add m₁ m₂ (i + 1) rem', Nat.add_assoc, Nat.add_comm 1 m₁]

private noncomputable def buildTruthfulSlot (pA : BinaryMachine.Program)
    (cwA kwA ctA ktA Wmax : Nat) (O_yes : Word → Bool)
    (hNP : ∀ x : Word, O_yes x = true →
      ∃ w : Word, w.length = cwA * (x.length + 1) ^ kwA ∧
        BinaryMachine.evaluate pA (x ++ w) (ctA * (x.length + 1) ^ ktA) = some true)
    (q : Word) : Word :=
  if hO : O_yes q = true then
    let w := Classical.choose (hNP q hO)
    true :: w ++ List.replicate (Wmax - w.length) false
  else
    false :: List.replicate Wmax false

private lemma buildTruthfulSlot_spec {pA : BinaryMachine.Program} {cwA kwA ctA ktA Wmax Lmax : Nat}
    {O_yes : Word → Bool}
    (hNP : ∀ x : Word, O_yes x = true →
      ∃ w : Word, w.length = cwA * (x.length + 1) ^ kwA ∧
        BinaryMachine.evaluate pA (x ++ w) (ctA * (x.length + 1) ^ ktA) = some true)
    (hW : cwA * (Lmax + 1) ^ kwA ≤ Wmax) {q : Word} (hq : q.length ≤ Lmax) :
    (buildTruthfulSlot pA cwA kwA ctA ktA Wmax O_yes hNP q).length = 1 + Wmax ∧
    ∀ tail : Word,
      verifySlotFn pA cwA kwA ctA ktA Wmax q
        (buildTruthfulSlot pA cwA kwA ctA ktA Wmax O_yes hNP q ++ tail) = some (O_yes q, tail) := by
  by_cases hO : O_yes q = true
  · let w := Classical.choose (hNP q hO)
    have hw := Classical.choose_spec (hNP q hO)
    have hw_len : w.length = cwA * (q.length + 1) ^ kwA := hw.1
    have hw_le : w.length ≤ Wmax := by
      rw [hw_len]
      exact le_trans (Nat.mul_le_mul_left cwA (Nat.pow_le_pow_left (by omega) kwA)) hW
    let slot := w ++ List.replicate (Wmax - w.length) false
    have hslot_def : buildTruthfulSlot pA cwA kwA ctA ktA Wmax O_yes hNP q = true :: slot := by
      simp [buildTruthfulSlot, hO, slot, w]
    have hrest_len : slot.length = Wmax := by dsimp [slot]; simp [hw_le]
    refine ⟨by rw [hslot_def, List.length_cons, hrest_len]; omega, fun tail => ?_⟩
    rw [hslot_def, hO]
    have hnotlt : ¬ (slot ++ tail).length < Wmax := by simp [hrest_len]
    have htake : (slot ++ tail).take Wmax = slot := by simp [hrest_len]
    have hdrop : (slot ++ tail).drop Wmax = tail := by simp [hrest_len]
    have hsl_len : ¬ slot.length < cwA * (q.length + 1) ^ kwA := by
      rw [hrest_len, ← hw_len]; omega
    have htu : slot.take (cwA * (q.length + 1) ^ kwA) = w := by
      dsimp [slot]; rw [← hw_len]; simp
    have htz : slot.drop (cwA * (q.length + 1) ^ kwA) = List.replicate (Wmax - w.length) false := by
      dsimp [slot]; rw [← hw_len]; simp
    dsimp only [verifySlotFn]
    simp only [List.cons_append, hnotlt, ↓reduceIte, Bool.true_eq_false, htake, hdrop,
      hsl_len, htu, htz, List.length_replicate, beq_self_eq_true]
    rw [hw.2]
    simp only [↓reduceIte]
  · have hOf : O_yes q = false := Bool.eq_false_iff.mpr hO
    have hslot_def : buildTruthfulSlot pA cwA kwA ctA ktA Wmax O_yes hNP q =
        false :: List.replicate Wmax false := by
      simp [buildTruthfulSlot, hO]
    refine ⟨by rw [hslot_def, List.length_cons, List.length_replicate]; omega, fun tail => ?_⟩
    rw [hslot_def, hOf]
    have hnotlt : ¬ (List.replicate Wmax false ++ tail).length < Wmax := by simp
    have htake : (List.replicate Wmax false ++ tail).take Wmax = List.replicate Wmax false := by simp
    have hdrop : (List.replicate Wmax false ++ tail).drop Wmax = tail := by simp
    simp only [verifySlotFn, List.cons_append, hnotlt, ↓reduceIte, htake, hdrop,
      beq_self_eq_true]

private noncomputable def buildTruthfulRound (M : ClockedOracleMachine)
    (pA : BinaryMachine.Program) (cwA kwA ctA ktA Wmax : Nat) (O_yes : Word → Bool)
    (hNP : ∀ x : Word, O_yes x = true →
      ∃ w : Word, w.length = cwA * (x.length + 1) ^ kwA ∧
        BinaryMachine.evaluate pA (x ++ w) (ctA * (x.length + 1) ^ ktA) = some true)
    (pkt : Word) : Nat → Word → Word
  | 0, _ => []
  | r + 1, ansFwd =>
      let q := bmBuildQuery M.p_qcont M.p_qbit M.cq M.kq (M.maxQueryLen pkt) pkt ansFwd
      buildTruthfulSlot pA cwA kwA ctA ktA Wmax O_yes hNP q ++
        buildTruthfulRound M pA cwA kwA ctA ktA Wmax O_yes hNP pkt r (ansFwd ++ [O_yes q])

private lemma buildTruthfulRound_spec {M : ClockedOracleMachine} {pA : BinaryMachine.Program}
    {cwA kwA ctA ktA Wmax : Nat} {O_yes : Word → Bool}
    (hNP : ∀ x : Word, O_yes x = true →
      ∃ w : Word, w.length = cwA * (x.length + 1) ^ kwA ∧
        BinaryMachine.evaluate pA (x ++ w) (ctA * (x.length + 1) ^ ktA) = some true)
    {pkt : Word} {Lmax : Nat}
    (hL : M.maxQueryLen pkt ≤ Lmax) (hW : cwA * (Lmax + 1) ^ kwA ≤ Wmax) :
    ∀ (r r0 : Nat),
      let ans0 := bmOracleAnswers M.p_qcont M.p_qbit M.cq M.kq (M.maxQueryLen pkt) O_yes pkt r0
      (buildTruthfulRound M pA cwA kwA ctA ktA Wmax O_yes hNP pkt r ans0).length = r * (1 + Wmax) ∧
      ∀ tail : Word,
        verifyRoundFn M pA cwA kwA ctA ktA Wmax pkt r ans0
          (buildTruthfulRound M pA cwA kwA ctA ktA Wmax O_yes hNP pkt r ans0 ++ tail) =
          some (bmOracleAnswers M.p_qcont M.p_qbit M.cq M.kq (M.maxQueryLen pkt) O_yes pkt (r0 + r),
            tail) := by
  intro r
  induction r with
  | zero =>
      intro r0
      simp [buildTruthfulRound, verifyRoundFn]
  | succ r ih =>
      intro r0
      dsimp only
      set ans0 := bmOracleAnswers M.p_qcont M.p_qbit M.cq M.kq (M.maxQueryLen pkt) O_yes pkt r0
      set q := bmBuildQuery M.p_qcont M.p_qbit M.cq M.kq (M.maxQueryLen pkt) pkt ans0
      have hq_len : q.length ≤ Lmax :=
        le_trans (UniformOUP.bmBuildQuery_length_le M.p_qcont M.p_qbit M.cq M.kq
          (M.maxQueryLen pkt) pkt ans0) hL
      obtain ⟨hs_len, hs_fn⟩ := buildTruthfulSlot_spec hNP hW hq_len
      have hans1 : ans0 ++ [O_yes q] =
          bmOracleAnswers M.p_qcont M.p_qbit M.cq M.kq (M.maxQueryLen pkt) O_yes pkt (r0 + 1) := by
        simp [bmOracleAnswers, ans0, q]
      obtain ⟨hr_len, hr_fn⟩ := ih (r0 + 1)
      rw [← hans1] at hr_len hr_fn
      refine ⟨?_, fun tail => ?_⟩
      · simp only [buildTruthfulRound, List.length_append]
        rw [hs_len, hr_len, Nat.succ_mul, Nat.add_comm (1 + Wmax)]
      · simp only [buildTruthfulRound, verifyRoundFn, List.append_assoc]
        rw [hs_fn]
        dsimp only
        rw [hr_fn tail, Nat.add_assoc, Nat.add_comm 1 r]

private noncomputable def buildTruthfulOuter (G : ClockedOracleTransducer)
    (pA : BinaryMachine.Program) (cwA kwA ctA ktA Wmax : Nat) (O_yes : Word → Bool)
    (hNP : ∀ x : Word, O_yes x = true →
      ∃ w : Word, w.length = cwA * (x.length + 1) ^ kwA ∧
        BinaryMachine.evaluate pA (x ++ w) (ctA * (x.length + 1) ^ ktA) = some true)
    (n : Nat) : Nat → Nat → Word
  | 0, _ => []
  | m + 1, i =>
      let pkt := pairPacket (List.replicate n true) (List.replicate i true)
      let Q := G.mach.queryCount pkt
      buildTruthfulRound G.mach pA cwA kwA ctA ktA Wmax O_yes hNP pkt Q [] ++
        buildTruthfulOuter G pA cwA kwA ctA ktA Wmax O_yes hNP n m (i + 1)

private lemma buildTruthfulRound_length {M : ClockedOracleMachine} {pA : BinaryMachine.Program}
    {cwA kwA ctA ktA Wmax : Nat} {O_yes : Word → Bool}
    (hNP : ∀ x : Word, O_yes x = true →
      ∃ w : Word, w.length = cwA * (x.length + 1) ^ kwA ∧
        BinaryMachine.evaluate pA (x ++ w) (ctA * (x.length + 1) ^ ktA) = some true)
    {pkt : Word} {Lmax : Nat}
    (hL : M.maxQueryLen pkt ≤ Lmax) (hW : cwA * (Lmax + 1) ^ kwA ≤ Wmax) :
    ∀ (r : Nat) (ansFwd : Word),
      (buildTruthfulRound M pA cwA kwA ctA ktA Wmax O_yes hNP pkt r ansFwd).length = r * (1 + Wmax)
  | 0, _ => by simp [buildTruthfulRound]
  | r + 1, ansFwd => by
      dsimp only [buildTruthfulRound]
      set q := bmBuildQuery M.p_qcont M.p_qbit M.cq M.kq (M.maxQueryLen pkt) pkt ansFwd
      have hq : q.length ≤ Lmax :=
        le_trans (UniformOUP.bmBuildQuery_length_le M.p_qcont M.p_qbit M.cq M.kq
          (M.maxQueryLen pkt) pkt ansFwd) hL
      have hs := (buildTruthfulSlot_spec hNP hW hq).1
      have hr := buildTruthfulRound_length hNP hL hW r (ansFwd ++ [O_yes q])
      rw [List.length_append, hs, hr, Nat.succ_mul, Nat.add_comm (1 + Wmax)]

private lemma buildTruthfulOuter_len_eq {G : ClockedOracleTransducer} {pA : BinaryMachine.Program}
    {cwA kwA ctA ktA Wmax n mOut : Nat} {O_yes : Word → Bool}
    (hNP : ∀ x : Word, O_yes x = true →
      ∃ w : Word, w.length = cwA * (x.length + 1) ^ kwA ∧
        BinaryMachine.evaluate pA (x ++ w) (ctA * (x.length + 1) ^ ktA) = some true)
    (hmOut : mOut = G.outLen (List.replicate n true))
    (hW : cwA * (G.mach.cL * (2 * n + mOut + 2) ^ G.mach.kL + 1) ^ kwA ≤ Wmax) :
    ∀ (m i : Nat) {rem remEnd : Word}, i + m ≤ mOut →
      verifyOuterFn G pA cwA kwA ctA ktA Wmax n m i rem = some remEnd →
      rem.length = (buildTruthfulOuter G pA cwA kwA ctA ktA Wmax O_yes hNP n m i).length + remEnd.length
  | 0, _, rem, remEnd, _, hv => by
      simp only [verifyOuterFn, Option.some.injEq] at hv
      subst hv; simp [buildTruthfulOuter]
  | m + 1, i, rem, remEnd, him, hv => by
      dsimp only [verifyOuterFn, buildTruthfulOuter] at hv ⊢
      set pkt := pairPacket (List.replicate n true) (List.replicate i true)
      set Q := G.mach.queryCount pkt
      cases hr : verifyRoundFn G.mach pA cwA kwA ctA ktA Wmax pkt Q [] rem with
      | none => rw [hr] at hv; cases hv
      | some res =>
          rcases res with ⟨ans, rem1⟩
          rw [hr] at hv
          have hL : G.mach.maxQueryLen pkt ≤ G.mach.cL * (2 * n + mOut + 2) ^ G.mach.kL := by
            dsimp [ClockedOracleMachine.maxQueryLen, pkt]
            rw [pairPacket_length, List.length_replicate, List.length_replicate]
            exact Nat.mul_le_mul_left G.mach.cL (Nat.pow_le_pow_left (by omega) _)
          have h1 := verifyRoundFn_totalLen hr
          have hbuild := buildTruthfulRound_length hNP hL hW Q []
          have h2 := buildTruthfulOuter_len_eq hNP hmOut hW m (i + 1) (by omega) hv
          rw [List.length_append, hbuild]
          omega

private lemma buildTruthfulOuter_length_le {G : ClockedOracleTransducer} {pA : BinaryMachine.Program}
    {cwA kwA ctA ktA Wmax n mOut : Nat} {O_yes : Word → Bool}
    (hNP : ∀ x : Word, O_yes x = true →
      ∃ w : Word, w.length = cwA * (x.length + 1) ^ kwA ∧
        BinaryMachine.evaluate pA (x ++ w) (ctA * (x.length + 1) ^ ktA) = some true)
    (hmOut : mOut = G.outLen (List.replicate n true))
    (hW : cwA * (G.mach.cL * (2 * n + mOut + 2) ^ G.mach.kL + 1) ^ kwA ≤ Wmax) :
    ∀ (m i : Nat), i + m ≤ mOut →
      (buildTruthfulOuter G pA cwA kwA ctA ktA Wmax O_yes hNP n m i).length ≤
        m * (G.mach.cQ * (2 * n + mOut + 2) ^ G.mach.kQ * (1 + Wmax))
  | 0, _, _ => by simp [buildTruthfulOuter]
  | m + 1, i, him => by
      dsimp only [buildTruthfulOuter]
      set pkt := pairPacket (List.replicate n true) (List.replicate i true)
      set Q := G.mach.queryCount pkt
      have hL : G.mach.maxQueryLen pkt ≤ G.mach.cL * (2 * n + mOut + 2) ^ G.mach.kL := by
        dsimp [ClockedOracleMachine.maxQueryLen, pkt]
        rw [pairPacket_length, List.length_replicate, List.length_replicate]
        exact Nat.mul_le_mul_left G.mach.cL (Nat.pow_le_pow_left (by omega) _)
      have hQ : Q ≤ G.mach.cQ * (2 * n + mOut + 2) ^ G.mach.kQ := by
        dsimp [Q, ClockedOracleMachine.queryCount, pkt]
        rw [pairPacket_length, List.length_replicate, List.length_replicate]
        exact Nat.mul_le_mul_left G.mach.cQ (Nat.pow_le_pow_left (by omega) _)
      have h1 := buildTruthfulRound_length hNP hL hW Q []
      have h2 := buildTruthfulOuter_length_le hNP hmOut hW m (i + 1) (by omega)
      rw [List.length_append, h1, Nat.succ_mul]
      have hq1 : Q * (1 + Wmax) ≤ G.mach.cQ * (2 * n + mOut + 2) ^ G.mach.kQ * (1 + Wmax) :=
        Nat.mul_le_mul_right _ hQ
      omega

private lemma buildTruthfulOuter_verify {G : ClockedOracleTransducer} {pA : BinaryMachine.Program}
    {cwA kwA ctA ktA Wmax n mOut : Nat} {O_yes : Word → Bool}
    (hNP : ∀ x : Word, O_yes x = true →
      ∃ w : Word, w.length = cwA * (x.length + 1) ^ kwA ∧
        BinaryMachine.evaluate pA (x ++ w) (ctA * (x.length + 1) ^ ktA) = some true)
    (hmOut : mOut = G.outLen (List.replicate n true))
    (hW : cwA * (G.mach.cL * (2 * n + mOut + 2) ^ G.mach.kL + 1) ^ kwA ≤ Wmax) :
    ∀ (m i : Nat), i + m ≤ mOut →
      ∀ tail : Word,
        verifyOuterFn G pA cwA kwA ctA ktA Wmax n m i
          (buildTruthfulOuter G pA cwA kwA ctA ktA Wmax O_yes hNP n m i ++ tail) = some tail := by
  intro m
  induction m with
  | zero =>
      intro i _ tail
      simp [buildTruthfulOuter, verifyOuterFn]
  | succ m ih =>
      intro i him tail
      dsimp only [buildTruthfulOuter, verifyOuterFn]
      set pkt := pairPacket (List.replicate n true) (List.replicate i true)
      set Q := G.mach.queryCount pkt
      have hL : G.mach.maxQueryLen pkt ≤ G.mach.cL * (2 * n + mOut + 2) ^ G.mach.kL := by
        dsimp [ClockedOracleMachine.maxQueryLen, pkt]
        rw [pairPacket_length, List.length_replicate, List.length_replicate]
        exact Nat.mul_le_mul_left G.mach.cL (Nat.pow_le_pow_left (by omega) _)
      have hr := (buildTruthfulRound_spec hNP hL hW Q 0).2
        (buildTruthfulOuter G pA cwA kwA ctA ktA Wmax O_yes hNP n m (i + 1) ++ tail)
      simp only [bmOracleAnswers] at hr
      rw [List.append_assoc, hr]
      dsimp only
      exact ih (i + 1) (by omega) tail

private lemma verifyRoundFn_max_agrees {G : ClockedOracleTransducer} {pA : BinaryMachine.Program}
    {cwA kwA ctA ktA cwOpt kwOpt Wmax n mOut : Nat} {O_yes : Word → Bool}
    (hNP : ∀ x : Word, O_yes x = true ↔
      ∃ w : Word, w.length = cwA * (x.length + 1) ^ kwA ∧
        BinaryMachine.evaluate pA (x ++ w) (ctA * (x.length + 1) ^ ktA) = some true)
    (hmOut : mOut = G.outLen (List.replicate n true))
    (hW : Wmax = cwA * (G.mach.cL * (2 * n + mOut + 2) ^ G.mach.kL + 1) ^ kwA)
    {h remEnd : Word} (hlen : h.length = cwOpt * (n + 1) ^ kwOpt)
    (hmax : ∀ b : Word, b.length = h.length → wordLexLt h b = true →
      optVerifyFn G pA cwA kwA ctA ktA cwOpt kwOpt (List.replicate n true) b = false)
    (hremEnd : remEnd = List.replicate remEnd.length false)
    {i m : Nat} (him : i + (m + 1) = mOut) {pref rem : Word}
    (h_eq : h = pref ++ rem)
    (h_pref : ∀ tail : Word, verifyOuterFn G pA cwA kwA ctA ktA Wmax n i 0 (pref ++ tail) = some tail)
    {ans rem_after : Word}
    (hround : verifyRoundFn G.mach pA cwA kwA ctA ktA Wmax
      (pairPacket (List.replicate n true) (List.replicate i true))
      (G.mach.queryCount (pairPacket (List.replicate n true) (List.replicate i true))) [] rem =
      some (ans, rem_after))
    (hrem_after : verifyOuterFn G pA cwA kwA ctA ktA Wmax n m (i + 1) rem_after = some remEnd) :
    ans = bmOracleAnswers G.mach.p_qcont G.mach.p_qbit G.mach.cq G.mach.kq
      (G.mach.maxQueryLen (pairPacket (List.replicate n true) (List.replicate i true))) O_yes
      (pairPacket (List.replicate n true) (List.replicate i true))
      (G.mach.queryCount (pairPacket (List.replicate n true) (List.replicate i true))) := by
  set pkt := pairPacket (List.replicate n true) (List.replicate i true)
  set Q := G.mach.queryCount pkt
  have hNP_fwd : ∀ x : Word, O_yes x = true →
      ∃ w : Word, w.length = cwA * (x.length + 1) ^ kwA ∧
        BinaryMachine.evaluate pA (x ++ w) (ctA * (x.length + 1) ^ ktA) = some true :=
    fun x hx => (hNP x).1 hx
  have hL : G.mach.maxQueryLen pkt ≤ G.mach.cL * (2 * n + mOut + 2) ^ G.mach.kL := by
    dsimp [ClockedOracleMachine.maxQueryLen, pkt]
    rw [pairPacket_length, List.length_replicate, List.length_replicate]
    exact Nat.mul_le_mul_left G.mach.cL (Nat.pow_le_pow_left (by omega) _)
  have hW_le : cwA * (G.mach.cL * (2 * n + mOut + 2) ^ G.mach.kL + 1) ^ kwA ≤ Wmax := le_of_eq hW.symm
  have aux : ∀ (r₂ r₁ : Nat) (pref_in rem_in : Word),
      r₁ + r₂ = Q → rem = pref_in ++ rem_in → pref_in.length = r₁ * (1 + Wmax) →
      (∀ tail : Word,
        verifyRoundFn G.mach pA cwA kwA ctA ktA Wmax pkt r₁ [] (pref_in ++ tail) =
          some (bmOracleAnswers G.mach.p_qcont G.mach.p_qbit G.mach.cq G.mach.kq
            (G.mach.maxQueryLen pkt) O_yes pkt r₁, tail)) →
      verifyRoundFn G.mach pA cwA kwA ctA ktA Wmax pkt r₂
        (bmOracleAnswers G.mach.p_qcont G.mach.p_qbit G.mach.cq G.mach.kq
          (G.mach.maxQueryLen pkt) O_yes pkt r₁) rem_in = some (ans, rem_after) →
      ans = bmOracleAnswers G.mach.p_qcont G.mach.p_qbit G.mach.cq G.mach.kq
        (G.mach.maxQueryLen pkt) O_yes pkt Q := by
    intro r₂
    induction r₂ with
    | zero =>
        intro r₁ pref_in rem_in hrQ _ _ _ hv
        have hr1 : r₁ = Q := by omega
        subst hr1
        simp only [verifyRoundFn, Option.some.injEq, Prod.mk.injEq] at hv
        exact hv.1.symm
    | succ r₂ ih =>
        intro r₁ pref_in rem_in hrQ hrem_eq hpin_len hpin_fn hv
        dsimp only [verifyRoundFn] at hv
        set ans1 := bmOracleAnswers G.mach.p_qcont G.mach.p_qbit G.mach.cq G.mach.kq
          (G.mach.maxQueryLen pkt) O_yes pkt r₁
        set q := bmBuildQuery G.mach.p_qcont G.mach.p_qbit G.mach.cq G.mach.kq
          (G.mach.maxQueryLen pkt) pkt ans1
        cases hs : verifySlotFn pA cwA kwA ctA ktA Wmax q rem_in with
        | none => rw [hs] at hv; cases hv
        | some res =>
            rcases res with ⟨y, rem_in'⟩
            rw [hs] at hv
            dsimp only at hv
            obtain ⟨rest, hremin_eq, hslot_len, _, _, _, hs_app⟩ := verifySlotFn_split hs
            have hy_eq : y = O_yes q := by
              by_contra hne
              have hq_len : q.length ≤ G.mach.cL * (2 * n + mOut + 2) ^ G.mach.kL :=
                le_trans (UniformOUP.bmBuildQuery_length_le G.mach.p_qcont G.mach.p_qbit
                  G.mach.cq G.mach.kq (G.mach.maxQueryLen pkt) pkt ans1) hL
              have hy_false : y = false := by
                cases y
                · rfl
                · have hO := verifySlotFn_sound_true hNP hW_le hq_len hs
                  exact absurd hO.symm hne
              have hO_true : O_yes q = true := by
                cases hO : O_yes q
                · rw [hy_false, hO] at hne; exact absurd rfl hne
                · rfl
              subst hy_false
              let newSlot := buildTruthfulSlot pA cwA kwA ctA ktA Wmax O_yes hNP_fwd q
              let newRound := buildTruthfulRound G.mach pA cwA kwA ctA ktA Wmax O_yes hNP_fwd
                pkt r₂ (bmOracleAnswers G.mach.p_qcont G.mach.p_qbit G.mach.cq G.mach.kq
                  (G.mach.maxQueryLen pkt) O_yes pkt (r₁ + 1))
              let newOuter := buildTruthfulOuter G pA cwA kwA ctA ktA Wmax O_yes hNP_fwd n m (i + 1)
              let rem_new := newSlot ++ newRound ++ newOuter ++ remEnd
              let b := pref ++ pref_in ++ rem_new
              have hns_len : newSlot.length = 1 + Wmax :=
                (buildTruthfulSlot_spec hNP_fwd hW_le hq_len).1
              have hnr_len : newRound.length = r₂ * (1 + Wmax) :=
                buildTruthfulRound_length hNP_fwd hL hW_le r₂ _
              have h_rin'_len : rem_in'.length = r₂ * (1 + Wmax) + rem_after.length :=
                verifyRoundFn_totalLen hv
              have h_ra_len : rem_after.length = newOuter.length + remEnd.length :=
                buildTruthfulOuter_len_eq hNP_fwd hmOut hW_le m (i + 1) (by omega) hrem_after
              have hrem_new_len : rem_new.length = rem_in.length := by
                have hslot_len' : (false :: rest.take Wmax).length = 1 + Wmax := by
                  simpa using hslot_len
                simp only [rem_new, List.length_append, hns_len, hnr_len]
                rw [hremin_eq, List.length_append, hslot_len', h_rin'_len, h_ra_len]
                omega
              have hb_len : b.length = h.length := by
                rw [h_eq, hrem_eq]
                simp only [b, List.length_append, hrem_new_len, Nat.add_assoc]
              have hnewSlot_cons : ∃ s_rest, newSlot = true :: s_rest := by
                simp only [newSlot, buildTruthfulSlot, hO_true, ↓reduceDIte]
                exact ⟨_, rfl⟩
              rcases hnewSlot_cons with ⟨s_rest, hs_rest⟩
              have hlt : wordLexLt h b = true := by
                have hh_eq : h = (pref ++ pref_in) ++ false :: (rest.take Wmax ++ rem_in') := by
                  rw [h_eq, hrem_eq, hremin_eq]
                  simp [List.append_assoc]
                have hb_eq : b = (pref ++ pref_in) ++ true :: (s_rest ++ newRound ++ newOuter ++ remEnd) := by
                  simp only [b, rem_new, hs_rest, List.append_assoc, List.cons_append]
                rw [hh_eq, hb_eq]
                exact lexLt_append_false_true _ _ _
              have hb_ver : optVerifyFn G pA cwA kwA ctA ktA cwOpt kwOpt (List.replicate n true) b = true := by
                have hb_len_opt : b.length = cwOpt * ((List.replicate n true).length + 1) ^ kwOpt := by
                  rw [hb_len, hlen, List.length_replicate]
                have hb_bne : (b.length != cwOpt * ((List.replicate n true).length + 1) ^ kwOpt) = false := by
                  simp [hb_len_opt]
                have hm_sum : mOut = i + (1 + m) := by omega
                have hvo_b : verifyOuterFn G pA cwA kwA ctA ktA Wmax n mOut 0 b = some remEnd := by
                  rw [hm_sum, verifyOuterFn_add, Nat.zero_add]
                  have hb1 : b = pref ++ (pref_in ++ rem_new) := by simp [b, List.append_assoc]
                  rw [hb1, h_pref]
                  dsimp only [verifyOuterFn]
                  have hQ_sum : Q = (r₁ + 1) + r₂ := by omega
                  have hvr_eq : verifyRoundFn G.mach pA cwA kwA ctA ktA Wmax pkt Q [] (pref_in ++ rem_new) =
                      some (bmOracleAnswers G.mach.p_qcont G.mach.p_qbit G.mach.cq G.mach.kq
                        (G.mach.maxQueryLen pkt) O_yes pkt Q, newOuter ++ remEnd) := by
                    rw [hQ_sum, verifyRoundFn_add, verifyRoundFn_add]
                    rw [hpin_fn rem_new]
                    dsimp only [verifyRoundFn]
                    have hs_fn := (buildTruthfulSlot_spec hNP_fwd hW_le hq_len).2
                      (newRound ++ newOuter ++ remEnd)
                    have hrem_new_assoc : rem_new = newSlot ++ (newRound ++ newOuter ++ remEnd) := by
                      simp [rem_new, List.append_assoc]
                    rw [hrem_new_assoc, hs_fn, hO_true]
                    dsimp only
                    have hans1' : ans1 ++ [true] =
                        bmOracleAnswers G.mach.p_qcont G.mach.p_qbit G.mach.cq G.mach.kq
                          (G.mach.maxQueryLen pkt) O_yes pkt (r₁ + 1) := by
                      simp [bmOracleAnswers, ans1, q, hO_true]
                    rw [hans1']
                    have hnr_fn := (buildTruthfulRound_spec hNP_fwd hL hW_le r₂ (r₁ + 1)).2
                      (newOuter ++ remEnd)
                    have hnr_eq : buildTruthfulRound G.mach pA cwA kwA ctA ktA Wmax O_yes hNP_fwd
                        pkt r₂ (bmOracleAnswers G.mach.p_qcont G.mach.p_qbit G.mach.cq G.mach.kq
                          (G.mach.maxQueryLen pkt) O_yes pkt (r₁ + 1)) = newRound := rfl
                    rw [hnr_eq] at hnr_fn
                    rw [List.append_assoc, hnr_fn, show r₁ + 1 + r₂ = Q by omega]
                  rw [Nat.add_comm 1 m]
                  dsimp only [verifyOuterFn]
                  change (match verifyRoundFn G.mach pA cwA kwA ctA ktA Wmax pkt Q [] (pref_in ++ rem_new) with
                    | none => none
                    | some (_, rem') => verifyOuterFn G pA cwA kwA ctA ktA Wmax n m (i + 1) rem') = some remEnd
                  rw [hvr_eq]
                  dsimp only
                  have hno := buildTruthfulOuter_verify hNP_fwd hmOut hW_le m (i + 1) (by omega) remEnd
                  exact hno
                simp only [optVerifyFn, List.length_replicate] at ⊢
                rw [show (b.length != cwOpt * (n + 1) ^ kwOpt) = false by simpa using hb_bne]
                rw [← hmOut, ← hW]
                rw [hvo_b]
                simp only [Bool.false_eq_true, ↓reduceIte, beq_iff_eq]
                exact hremEnd
              have hbad := hmax b hb_len hlt
              rw [hb_ver] at hbad
              cases hbad
            have hans1' : ans1 ++ [y] =
                bmOracleAnswers G.mach.p_qcont G.mach.p_qbit G.mach.cq G.mach.kq
                  (G.mach.maxQueryLen pkt) O_yes pkt (r₁ + 1) := by
              simp [bmOracleAnswers, ans1, q, hy_eq]
            rw [hans1'] at hv
            have hnext_fn : ∀ tail : Word,
                verifyRoundFn G.mach pA cwA kwA ctA ktA Wmax pkt (r₁ + 1) []
                  ((pref_in ++ (y :: rest.take Wmax)) ++ tail) =
                  some (bmOracleAnswers G.mach.p_qcont G.mach.p_qbit G.mach.cq G.mach.kq
                    (G.mach.maxQueryLen pkt) O_yes pkt (r₁ + 1), tail) := by
              intro tail
              rw [verifyRoundFn_add, List.append_assoc, hpin_fn]
              dsimp only [verifyRoundFn]
              rw [verifySlotFn_append hslot_len hs_app tail]
              simp [bmOracleAnswers, ans1, q, hy_eq]
            exact ih (r₁ + 1) (pref_in ++ (y :: rest.take Wmax)) rem_in' (by omega)
              (by rw [hrem_eq, hremin_eq, List.append_assoc])
              (by rw [List.length_append, hpin_len, hslot_len]; ring)
              hnext_fn hv
  exact aux Q 0 [] rem (by omega) rfl (by simp) (fun tail => by simp [verifyRoundFn, bmOracleAnswers])
    (by simpa [bmOracleAnswers] using hround)

private lemma optVerify_max_agrees_evalWord {G : ClockedOracleTransducer} {pA : BinaryMachine.Program}
    {cwA kwA ctA ktA cwOpt kwOpt Wmax n mOut : Nat} {O_yes : Word → Bool}
    (hNP : ∀ x : Word, O_yes x = true ↔
      ∃ w : Word, w.length = cwA * (x.length + 1) ^ kwA ∧
        BinaryMachine.evaluate pA (x ++ w) (ctA * (x.length + 1) ^ ktA) = some true)
    (hmOut : mOut = G.outLen (List.replicate n true))
    (hW : Wmax = cwA * (G.mach.cL * (2 * n + mOut + 2) ^ G.mach.kL + 1) ^ kwA)
    {h : Word} (hlen : h.length = cwOpt * (n + 1) ^ kwOpt)
    (hver : optVerifyFn G pA cwA kwA ctA ktA cwOpt kwOpt (List.replicate n true) h = true)
    (hmax : ∀ b : Word, b.length = h.length → wordLexLt h b = true →
      optVerifyFn G pA cwA kwA ctA ktA cwOpt kwOpt (List.replicate n true) b = false) :
    decideOuterFn G Wmax n mOut 0 [] h = some (G.evalWord O_yes (List.replicate n true)) := by
  have hvo : ∃ remEnd, verifyOuterFn G pA cwA kwA ctA ktA Wmax n mOut 0 h = some remEnd ∧
      remEnd = List.replicate remEnd.length false := by
    dsimp only [optVerifyFn] at hver
    rw [List.length_replicate, hlen] at hver
    rw [bne_self_eq_false] at hver
    rw [← hmOut, ← hW] at hver
    cases hvo0 : verifyOuterFn G pA cwA kwA ctA ktA Wmax n mOut 0 h with
    | none => rw [hvo0] at hver; cases hver
    | some remEnd =>
        rw [hvo0] at hver
        exact ⟨remEnd, rfl, by simpa [beq_iff_eq] using hver⟩
  rcases hvo with ⟨remEnd, hvo, hremEnd⟩
  have aux : ∀ (m i : Nat) (pref rem : Word),
      i + m = mOut → h = pref ++ rem →
      (∀ tail : Word, verifyOuterFn G pA cwA kwA ctA ktA Wmax n i 0 (pref ++ tail) = some tail) →
      verifyOuterFn G pA cwA kwA ctA ktA Wmax n m i rem = some remEnd →
      decideOuterFn G Wmax n m i ((G.evalWord O_yes (List.replicate n true)).take i) rem =
        some (G.evalWord O_yes (List.replicate n true)) := by
    intro m
    induction m with
    | zero =>
        intro i pref rem him _ _ _
        have hi : i = mOut := by omega
        have hlen_g : (G.evalWord O_yes (List.replicate n true)).length ≤ i := by
          rw [ClockedOracleTransducer.evalWord_length, ← hmOut, hi]
        simp [decideOuterFn, List.take_of_length_le hlen_g]
    | succ m ih =>
        intro i pref rem him heq_h hpref hv
        dsimp only [verifyOuterFn] at hv
        set pkt := pairPacket (List.replicate n true) (List.replicate i true)
        set Q := G.mach.queryCount pkt
        cases hr : verifyRoundFn G.mach pA cwA kwA ctA ktA Wmax pkt Q [] rem with
        | none => rw [hr] at hv; cases hv
        | some res =>
            rcases res with ⟨ans, rem_after⟩
            rw [hr] at hv
            dsimp only at hv
            have hans := verifyRoundFn_max_agrees hNP hmOut hW hlen hmax hremEnd him heq_h hpref hr hv
            have hdec_round := verifyRoundFn_matches_decideRoundFn hr
            rw [hans] at hdec_round
            dsimp only [decideOuterFn]
            rw [hdec_round]
            dsimp only
            have hb_eval : decide (BinaryMachine.evaluate G.mach.p_dec (pairPacket pkt
                (bmOracleAnswers G.mach.p_qcont G.mach.p_qbit G.mach.cq G.mach.kq
                  (G.mach.maxQueryLen pkt) O_yes pkt Q))
                (bmClock G.mach.cd G.mach.kd (pairPacket pkt
                  (bmOracleAnswers G.mach.p_qcont G.mach.p_qbit G.mach.cq G.mach.kq
                    (G.mach.maxQueryLen pkt) O_yes pkt Q))) = some true) =
                decide (G.mach.eval O_yes pkt = some true) := by rfl
            have hi_lt : i < G.outLen (List.replicate n true) := by rw [← hmOut]; omega
            have htake_succ : (G.evalWord O_yes (List.replicate n true)).take i ++
                [decide (G.mach.eval O_yes pkt = some true)] =
                (G.evalWord O_yes (List.replicate n true)).take (i + 1) := by
              rw [List.take_succ_eq_append_getElem (by simp; exact hi_lt)]
              congr 1; simp [ClockedOracleTransducer.evalWord, pkt]
            rw [hb_eval, htake_succ]
            obtain ⟨p1, _, hrem_eq, hr_app⟩ := verifyRoundFn_split hr
            have hpref_next : ∀ tail : Word,
                verifyOuterFn G pA cwA kwA ctA ktA Wmax n (i + 1) 0 ((pref ++ p1) ++ tail) =
                  some tail := by
              intro tail
              rw [verifyOuterFn_add, Nat.zero_add, List.append_assoc, hpref]
              dsimp only [verifyOuterFn]
              rw [hr_app tail]
            exact ih (i + 1) (pref ++ p1) rem_after (by omega)
              (by rw [heq_h, hrem_eq, List.append_assoc]) hpref_next hv
  simpa using aux mOut 0 [] h (by omega) rfl (fun tail => by simp [verifyOuterFn]) hvo

private def lexMaxOfNonempty (dflt : Word) : List Word → Word
  | [] => dflt
  | w :: ws => ws.foldl (fun best x => if wordLexLt best x then x else best) w

private lemma wordLexLt_irrefl (w : Word) : wordLexLt w w = false := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> exact ih

private lemma lexMaxOfNonempty_mem {dflt : Word} {ws : List Word} (hne : ws ≠ []) :
    lexMaxOfNonempty dflt ws ∈ ws := by
  cases ws with
  | nil => exact absurd rfl hne
  | cons w ws =>
      dsimp [lexMaxOfNonempty]
      suffices h : ∀ (acc : Word) (l : List Word), acc ∈ w :: ws → (∀ x ∈ l, x ∈ w :: ws) →
          l.foldl (fun best x => if wordLexLt best x then x else best) acc ∈ w :: ws from
        h w ws (by simp) (fun _ hx => List.mem_cons_of_mem w hx)
      intro acc l
      induction l generalizing acc with
      | nil => intro hacc _; exact hacc
      | cons x xs ih =>
          intro hacc hl
          dsimp only [List.foldl]
          apply ih
          · split_ifs
            · exact hl x (by simp)
            · exact hacc
          · intro y hy; exact hl y (List.mem_cons_of_mem x hy)

private lemma lexMaxOfNonempty_not_lt {dflt : Word} {ws : List Word} {len : Nat}
    (hlen : ∀ w ∈ ws, w.length = len) :
    ∀ x ∈ ws, wordLexLt (lexMaxOfNonempty dflt ws) x = false := by
  cases ws with
  | nil => intro x hx; cases hx
  | cons w ws =>
      dsimp [lexMaxOfNonempty]
      suffices h : ∀ (l : List Word) (acc : Word),
          acc.length = len → (∀ y ∈ l, y.length = len) →
          wordLexLt (l.foldl (fun best y => if wordLexLt best y then y else best) acc) acc = false ∧
          ∀ x ∈ l, wordLexLt (l.foldl (fun best y => if wordLexLt best y then y else best) acc) x = false by
        have hres := h ws w (hlen w (by simp)) (fun y hy => hlen y (List.mem_cons_of_mem w hy))
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx_ws
        · exact hres.1
        · exact hres.2 x hx_ws
      intro l
      induction l with
      | nil =>
          intro acc _ _
          exact ⟨wordLexLt_irrefl acc, fun _ hx => by cases hx⟩
      | cons z zs ih =>
          intro acc hacc hl
          dsimp only [List.foldl]
          let acc' := if wordLexLt acc z then z else acc
          have hz_len : z.length = len := hl z (by simp)
          have hacc'_len : acc'.length = len := by
            dsimp [acc']; split_ifs <;> assumption
          have hacc'_acc : wordLexLt acc' acc = false := by
            dsimp [acc']; split_ifs with hlt
            · cases hz : wordLexLt z acc with
              | false => rfl
              | true =>
                  have hbad := wordLexLt_trans hlt hz
                  rw [wordLexLt_irrefl] at hbad; cases hbad
            · exact wordLexLt_irrefl acc
          have hacc'_z : wordLexLt acc' z = false := by
            dsimp [acc']; split_ifs with hlt
            · exact wordLexLt_irrefl z
            · exact Bool.eq_false_iff.mpr hlt
          obtain ⟨hfold_acc', hfold_zs⟩ := ih acc' hacc'_len (fun y hy => hl y (List.mem_cons_of_mem z hy))
          have hfold_len : (zs.foldl (fun best y => if wordLexLt best y then y else best) acc').length = len := by
            suffices hf : ∀ (l : List Word) (a : Word), a.length = len → (∀ y ∈ l, y.length = len) →
                (l.foldl (fun best y => if wordLexLt best y then y else best) a).length = len from
              hf zs acc' hacc'_len (fun y hy => hl y (List.mem_cons_of_mem z hy))
            intro l
            induction l with
            | nil => intro a ha _; exact ha
            | cons u us ihl =>
                intro a ha hlu
                apply ihl
                · dsimp only
                  split_ifs <;> [exact hlu u (by simp); exact ha]
                · intro y hy; exact hlu y (List.mem_cons_of_mem u hy)
          have hfold_acc : wordLexLt
              (zs.foldl (fun best y => if wordLexLt best y then y else best) acc') acc = false := by
            cases hc : wordLexLt (zs.foldl (fun best y => if wordLexLt best y then y else best) acc') acc with
            | false => rfl
            | true =>
                have hbad := lexLt_lt_of_le_lt (by rw [hacc'_len, hfold_len]) hfold_acc' hc
                rw [hacc'_acc] at hbad; cases hbad
          have hfold_z : wordLexLt (zs.foldl (fun best y => if wordLexLt best y then y else best) acc') z = false := by
            cases hc : wordLexLt (zs.foldl (fun best y => if wordLexLt best y then y else best) acc') z with
            | false => rfl
            | true =>
                have hbad := lexLt_lt_of_le_lt (by rw [hacc'_len, hfold_len]) hfold_acc' hc
                rw [hacc'_z] at hbad; cases hbad
          refine ⟨hfold_acc, fun x hx => ?_⟩
          rcases List.mem_cons.mp hx with rfl | hx_zs
          · exact hfold_z
          · exact hfold_zs x hx_zs

/-- `OGTD[NP] ⊆ P/OptP` (`TR26-352` Lemma 3.1, forward direction). -/
theorem inBM_OGTD_NP_implies_inBM_P_OptP {L : Word → Bool}
    (h : InBM_OGTD_NP L) : InBM_P_OptP L := by
  rcases h with ⟨O_yes, O_no, G, D, hdisj, ⟨hOno, pA, cwA, kwA, ctA, ktA, hNP⟩,
    ⟨pD, ctD, ktD, hpD⟩, hspec⟩
  have hOno_eq : O_no = fun q => !O_yes q := funext hOno
  have hNP_fwd : ∀ x : Word, O_yes x = true →
      ∃ w : Word, w.length = cwA * (x.length + 1) ^ kwA ∧
        BinaryMachine.evaluate pA (x ++ w) (ctA * (x.length + 1) ^ ktA) = some true :=
    fun x hx => (hNP x).1 hx
  let degM := max G.k_out 1
  let cM := G.c_out + 2
  let degQ := degM * G.mach.kQ
  let cQmax := G.mach.cQ * cM ^ G.mach.kQ
  let degL := max (degM * G.mach.kL) 1
  let cL := G.mach.cL * cM ^ G.mach.kL + 1
  let degW := degL * kwA
  let cW := cwA * cL ^ kwA + 1
  let cwOpt := G.c_out * cQmax * cW + 1
  let kwOpt := G.k_out + degQ + degW
  obtain ⟨pVer, ctVer, ktVer, hpVer⟩ := sb_optVerify_compiled G pA cwA kwA ctA ktA cwOpt kwOpt
  obtain ⟨pDec, ctDec, ktDec, hpDec⟩ := sb_optDecide_compiled G pD ctD ktD cwA kwA
  let mOutFn := fun n : Nat => G.outLen (List.replicate n true)
  let LmaxFn := fun n : Nat => G.mach.cL * (2 * n + mOutFn n + 2) ^ G.mach.kL
  let WmaxFn := fun n : Nat => cwA * (LmaxFn n + 1) ^ kwA
  let lenFn := fun n : Nat => cwOpt * (n + 1) ^ kwOpt
  let baseFn := fun n : Nat =>
    buildTruthfulOuter G pA cwA kwA ctA ktA (WmaxFn n) O_yes hNP_fwd n (mOutFn n) 0
  have hbase_le : ∀ n : Nat, (baseFn n).length ≤ lenFn n := by
    intro n
    have hn1 : 1 ≤ n + 1 := Nat.succ_pos n
    have hm_le : mOutFn n ≤ G.c_out * (n + 1) ^ G.k_out := by
      dsimp [mOutFn, ClockedOracleTransducer.outLen]; rw [List.length_replicate]
    have h2n_le : 2 * n + mOutFn n + 2 ≤ cM * (n + 1) ^ degM := by
      have hM_degM : n + 1 ≤ (n + 1) ^ degM := by
        simpa using Nat.pow_le_pow_right hn1 (le_max_right G.k_out 1)
      have h2n : 2 * n + 2 ≤ 2 * (n + 1) ^ degM := by omega
      have hm_degM : mOutFn n ≤ G.c_out * (n + 1) ^ degM :=
        le_trans hm_le (Nat.mul_le_mul_left G.c_out (Nat.pow_le_pow_right hn1 (le_max_left _ _)))
      have hcm : G.c_out * (n + 1) ^ degM + 2 * (n + 1) ^ degM = cM * (n + 1) ^ degM := by
        dsimp [cM]; ring
      omega
    have hQ_le : G.mach.cQ * (2 * n + mOutFn n + 2) ^ G.mach.kQ ≤ cQmax * (n + 1) ^ degQ := by
      have h1 := Nat.pow_le_pow_left h2n_le G.mach.kQ
      rw [Nat.mul_pow, ← Nat.pow_mul] at h1
      calc G.mach.cQ * (2 * n + mOutFn n + 2) ^ G.mach.kQ
          ≤ G.mach.cQ * (cM ^ G.mach.kQ * (n + 1) ^ degQ) := Nat.mul_le_mul_left _ h1
        _ = cQmax * (n + 1) ^ degQ := by dsimp [cQmax]; ring
    have hL1_le : LmaxFn n + 1 ≤ cL * (n + 1) ^ degL := by
      have h1 := Nat.pow_le_pow_left h2n_le G.mach.kL
      rw [Nat.mul_pow, ← Nat.pow_mul] at h1
      have h2 := Nat.pow_le_pow_right hn1 (le_max_left (degM * G.mach.kL) 1)
      have hL_le : LmaxFn n ≤ G.mach.cL * cM ^ G.mach.kL * (n + 1) ^ degL := by
        calc LmaxFn n ≤ G.mach.cL * (cM ^ G.mach.kL * (n + 1) ^ (degM * G.mach.kL)) :=
              Nat.mul_le_mul_left _ h1
          _ = G.mach.cL * cM ^ G.mach.kL * (n + 1) ^ (degM * G.mach.kL) := by ring
          _ ≤ G.mach.cL * cM ^ G.mach.kL * (n + 1) ^ degL := Nat.mul_le_mul_left _ h2
      have h1_le : 1 ≤ (n + 1) ^ degL := Nat.one_le_pow _ _ hn1
      have hcl : G.mach.cL * cM ^ G.mach.kL * (n + 1) ^ degL + 1 * (n + 1) ^ degL =
          cL * (n + 1) ^ degL := by dsimp [cL]; ring
      omega
    have hW1_le : 1 + WmaxFn n ≤ cW * (n + 1) ^ degW := by
      have h1 := Nat.pow_le_pow_left hL1_le kwA
      rw [Nat.mul_pow, ← Nat.pow_mul] at h1
      have hW_le : WmaxFn n ≤ cwA * cL ^ kwA * (n + 1) ^ degW := by
        calc WmaxFn n ≤ cwA * (cL ^ kwA * (n + 1) ^ degW) := Nat.mul_le_mul_left _ h1
          _ = cwA * cL ^ kwA * (n + 1) ^ degW := by ring
      have h1_le : 1 ≤ (n + 1) ^ degW := Nat.one_le_pow _ _ hn1
      have hcw : cwA * cL ^ kwA * (n + 1) ^ degW + 1 * (n + 1) ^ degW = cW * (n + 1) ^ degW := by
        dsimp [cW]; ring
      omega
    have hbo := buildTruthfulOuter_length_le hNP_fwd (rfl : mOutFn n = G.outLen (List.replicate n true))
      (le_refl (WmaxFn n)) (mOutFn n) 0 (by omega)
    have hprod : mOutFn n * (G.mach.cQ * (2 * n + mOutFn n + 2) ^ G.mach.kQ * (1 + WmaxFn n)) ≤
        (G.c_out * (n + 1) ^ G.k_out) * (cQmax * (n + 1) ^ degQ * (cW * (n + 1) ^ degW)) :=
      Nat.mul_le_mul hm_le (Nat.mul_le_mul hQ_le hW1_le)
    have hpow : (G.c_out * (n + 1) ^ G.k_out) * (cQmax * (n + 1) ^ degQ * (cW * (n + 1) ^ degW)) =
        (G.c_out * cQmax * cW) * (n + 1) ^ kwOpt := by
      dsimp [kwOpt]
      rw [Nat.pow_add, Nat.pow_add]
      ring
    have hfin : (G.c_out * cQmax * cW) * (n + 1) ^ kwOpt ≤ cwOpt * (n + 1) ^ kwOpt :=
      Nat.mul_le_mul_right _ (by dsimp [cwOpt]; omega)
    exact le_trans hbo (le_trans hprod (le_trans (le_of_eq hpow) hfin))
  let aTruthFn := fun n : Nat => baseFn n ++ List.replicate (lenFn n - (baseFn n).length) false
  let validFn := fun n : Nat =>
    (wordsOfLen (lenFn n)).filter (fun a => optVerifyFn G pA cwA kwA ctA ktA cwOpt kwOpt (List.replicate n true) a)
  have haTruth_mem : ∀ n : Nat, aTruthFn n ∈ validFn n := by
    intro n
    rw [List.mem_filter, mem_wordsOfLen_iff]
    have ha_len : (aTruthFn n).length = lenFn n := by
      dsimp [aTruthFn]; rw [List.length_append, List.length_replicate]; exact Nat.add_sub_of_le (hbase_le n)
    refine ⟨ha_len, ?_⟩
    have hvo := buildTruthfulOuter_verify hNP_fwd (rfl : mOutFn n = G.outLen (List.replicate n true))
      (le_refl (WmaxFn n)) (mOutFn n) 0 (by omega) (List.replicate (lenFn n - (baseFn n).length) false)
    change optVerifyFn G pA cwA kwA ctA ktA cwOpt kwOpt (List.replicate n true) (aTruthFn n) = true
    simp only [optVerifyFn, List.length_replicate]
    rw [show ((aTruthFn n).length != lenFn n) = false by simp [ha_len]]
    change match verifyOuterFn G pA cwA kwA ctA ktA (WmaxFn n) n (mOutFn n) 0 (aTruthFn n) with
      | none => false
      | some rem => rem == List.replicate rem.length false = true
    rw [show aTruthFn n = baseFn n ++ List.replicate (lenFn n - (baseFn n).length) false from rfl]
    rw [hvo]
    simp
  let hOpt : Nat → Word := fun n => lexMaxOfNonempty (aTruthFn n) (validFn n)
  have hh_mem : ∀ n : Nat, hOpt n ∈ validFn n := fun n =>
    lexMaxOfNonempty_mem (List.ne_nil_of_mem (haTruth_mem n))
  have hh_advice : IsBM_OptP_Advice hOpt := by
    refine ⟨pVer, cwOpt, kwOpt, ctVer, ktVer, fun n => ?_⟩
    have hhm := hh_mem n
    rw [List.mem_filter, mem_wordsOfLen_iff] at hhm
    refine ⟨hhm.1, ?_, fun b hb_len hlt => ?_⟩
    · rw [hpVer, hhm.2]
    · rw [hpVer]
      have h_not : optVerifyFn G pA cwA kwA ctA ktA cwOpt kwOpt (List.replicate n true) b = false := by
        cases hbv : optVerifyFn G pA cwA kwA ctA ktA cwOpt kwOpt (List.replicate n true) b with
        | false => rfl
        | true =>
            have hb_mem : b ∈ validFn n := by
              rw [List.mem_filter, mem_wordsOfLen_iff]; exact ⟨hb_len, hbv⟩
            have hnot_lt := lexMaxOfNonempty_not_lt (dflt := aTruthFn n) (ws := validFn n) (len := lenFn n)
              (fun w hw => (mem_wordsOfLen_iff _ _).1 (List.mem_filter.1 hw).1) b hb_mem
            change wordLexLt (hOpt n) b = false at hnot_lt
            rw [hlt] at hnot_lt
            cases hnot_lt
      rw [h_not]
  let D_opt : Word → Bool := fun pkt =>
    match unpackPairProof pkt with
    | some (x, a) => optDecideFn G pD ctD ktD cwA kwA x a
    | none => false
  have hD_opt : InBM_P_Clocked D_opt := ⟨pDec, ctDec, ktDec, hpDec⟩
  refine ⟨D_opt, hOpt, hD_opt, hh_advice, fun x => ?_⟩
  let n := x.length
  have hhm := hh_mem n
  rw [List.mem_filter, mem_wordsOfLen_iff] at hhm
  have hmax : ∀ b : Word, b.length = (hOpt n).length → wordLexLt (hOpt n) b = true →
      optVerifyFn G pA cwA kwA ctA ktA cwOpt kwOpt (List.replicate n true) b = false := by
    intro b hb hlt
    cases hbv : optVerifyFn G pA cwA kwA ctA ktA cwOpt kwOpt (List.replicate n true) b with
    | false => rfl
    | true =>
        have hb_mem : b ∈ validFn n := by
          rw [List.mem_filter, mem_wordsOfLen_iff]; exact ⟨by rw [hb, hhm.1], hbv⟩
        have hnot_lt := lexMaxOfNonempty_not_lt (dflt := aTruthFn n) (ws := validFn n) (len := lenFn n)
          (fun w hw => (mem_wordsOfLen_iff _ _).1 (List.mem_filter.1 hw).1) b hb_mem
        change wordLexLt (hOpt n) b = false at hnot_lt
        rw [hlt] at hnot_lt
        cases hnot_lt
  have hdec := optVerify_max_agrees_evalWord hNP (rfl : mOutFn n = G.outLen (List.replicate n true))
    (rfl : WmaxFn n = cwA * (G.mach.cL * (2 * n + mOutFn n + 2) ^ G.mach.kL + 1) ^ kwA)
    hhm.1 hhm.2 hmax
  dsimp only [D_opt]
  rw [unpackPairProof_pairProof]
  dsimp only [optDecideFn]
  have hm_eq : decideOuterFn G
      (cwA * (G.mach.cL * (2 * x.length + G.outLen (List.replicate x.length true) + 2) ^ G.mach.kL + 1) ^ kwA)
      x.length (G.outLen (List.replicate x.length true)) 0 [] (hOpt x.length) =
      some (G.evalWord O_yes (List.replicate x.length true)) := hdec
  rw [hm_eq]
  dsimp only
  have heval_D := hpD (pairPacket x (G.evalWord O_yes (List.replicate n true)))
  have hLx := hspec n O_yes (by rw [hOno_eq]; exact promiseValid_self O_yes) x rfl
  rw [hLx] at heval_D
  rw [heval_D]
  simp

end OGTDToOptPSoundness

/-! ## Section 2: `P/OptP ⊆ OUGTD[FP^{ONP}, coONP, P]` via Length-Tagged Prefix Oracle -/

section OptPToOUGTD

private lemma strictMono_packetLen {c k n₁ n₂ : Nat} (h : n₁ < n₂) :
    2 * n₁ + c * (n₁ + 1) ^ k + 1 < 2 * n₂ + c * (n₂ + 1) ^ k + 1 := by
  have h1 := strictMono_polyAdd (c := c) (k := k) h
  omega

private def sbLexLtStep (k : Nat) (rU rV rRes : Fin k) : StackBlock k 2 :=
  sbIfPop rU (sbRet 0)
    (sbIfPop rV (sbRet 0) (sbRet 1) (sbSeq1 (.push rRes true) (sbRet 0)))
    (sbIfPop rV (sbRet 0) (sbRet 0) (sbRet 1))

private def sbLexLt (k : Nat) (rU rV rRes : Fin k) : StackBlock k 2 :=
  sbSeq1 (.loop (sbLexLtStep k rU rV rRes)) (sbIfPop rRes (sbRet 0) (sbRet 0) (sbRet 1))

private lemma sb_lexLt {k : Nat} {rU rV rRes : Fin k}
    (h12 : rU ≠ rV) (h13 : rU ≠ rRes) (h23 : rV ≠ rRes) :
    ∀ (u v : Word) (st : SBState k),
      st rU = u → st rV = v → u.length = v.length → st rRes = [] →
      ∃ st', SB (sbLexLt k rU rV rRes) st (if wordLexLt u v then 1 else 0) st' (4 * u.length + 5) := by
  have hloop : ∀ (u v : Word) (st : SBState k),
      st rU = u → st rV = v → u.length = v.length → st rRes = [] →
      ∃ st', SB (.loop (sbLexLtStep k rU rV rRes)) st 0 st' (3 * u.length + 2) ∧
        st' rRes = if wordLexLt u v then [true] else [] := by
    intro u
    induction u with
    | nil =>
        intro v st hu hv hlen hres
        have hvnil : v = [] := List.length_eq_zero_iff.mp (by simpa using hlen.symm)
        subst hvnil
        refine ⟨st, sb_weaken (sb_loop_exit (sb_ifPop_empty hu (sb_ret 0 st))) (by omega), ?_⟩
        simpa [wordLexLt] using hres
    | cons bu us ih =>
        intro v st hu hv hlen hres
        cases v with
        | nil => simp at hlen
        | cons bv vs =>
            simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
            let s1 := sbUpd st rU us
            have hs1_v : s1 rV = bv :: vs := by
              dsimp [s1]; rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne h12.symm), hv]
            let s2 := sbUpd s1 rV vs
            have hs2_res : s2 rRes = [] := by
              dsimp [s2, s1]
              rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne h23.symm),
                sbUpd_val_ne _ _ (Fin.val_ne_of_ne h13.symm), hres]
            cases bu <;> cases bv
            · have e_step : SB (sbLexLtStep k rU rV rRes) st 1 s2 3 :=
                sb_ifPop_false hu (sb_ifPop_false hs1_v (sb_ret 1 s2))
              obtain ⟨st', hst', hres'⟩ := ih vs s2
                (by dsimp [s2, s1]; rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne h12), sbUpd_self])
                (by dsimp [s2]; rw [sbUpd_self]) hlen hs2_res
              exact ⟨st', sb_weaken (sb_loop_step e_step hst') (by simp only [List.length_cons]; omega),
                by dsimp only [wordLexLt]; exact hres'⟩
            · let s3 := sbUpd s2 rRes [true]
              have e_push : SB (.push rRes true) s2 0 s3 1 := by
                have ep := sb_push rRes true s2
                rwa [hs2_res] at ep
              have e_step : SB (sbLexLtStep k rU rV rRes) st 0 s3 4 :=
                sb_ifPop_false hu (sb_ifPop_true hs1_v (sb_seq1 e_push (sb_ret 0 s3)))
              exact ⟨s3, sb_weaken (sb_loop_exit e_step) (by simp only [List.length_cons]; omega),
                by simp [s3, wordLexLt]⟩
            · have e_step : SB (sbLexLtStep k rU rV rRes) st 0 s2 3 :=
                sb_ifPop_true hu (sb_ifPop_false hs1_v (sb_ret 0 s2))
              exact ⟨s2, sb_weaken (sb_loop_exit e_step) (by simp only [List.length_cons]; omega),
                by dsimp only [wordLexLt]; exact hs2_res⟩
            · have e_step : SB (sbLexLtStep k rU rV rRes) st 1 s2 3 :=
                sb_ifPop_true hu (sb_ifPop_true hs1_v (sb_ret 1 s2))
              obtain ⟨st', hst', hres'⟩ := ih vs s2
                (by dsimp [s2, s1]; rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne h12), sbUpd_self])
                (by dsimp [s2]; rw [sbUpd_self]) hlen hs2_res
              exact ⟨st', sb_weaken (sb_loop_step e_step hst') (by simp only [List.length_cons]; omega),
                by dsimp only [wordLexLt]; exact hres'⟩
  intro u v st hu hv hlen hres
  obtain ⟨st', hl, hr⟩ := hloop u v st hu hv hlen hres
  cases hlt : wordLexLt u v with
  | false =>
      rw [hlt] at hr
      exact ⟨st', sb_weaken (sb_seq1 hl (sb_ifPop_empty hr (sb_ret 0 st'))) (by omega)⟩
  | true =>
      rw [hlt] at hr
      exact ⟨sbUpd st' rRes [], sb_weaken (sb_seq1 hl (sb_ifPop_true hr (sb_ret 1 _))) (by omega)⟩

private def sbGetBit (k : Nat) (rIdx rWord rScr : Fin k) : StackBlock k 2 :=
  sbSeq2 (sbDropBits k rIdx rWord rScr)
    (sbIfPop rWord (sbRet 0) (sbRet 0) (sbRet 1))
    (sbRet 0)

private lemma sb_getBit {k : Nat} {rIdx rWord rScr : Fin k}
    (hnodup : ([rIdx, rWord, rScr].map Fin.val).Nodup)
    (st : SBState k) (hscr : st rScr = []) :
    ∃ st', SB (sbGetBit k rIdx rWord rScr) st
      (if (st rWord).getD (st rIdx).length false then 1 else 0) st'
      (5 * (st rIdx).length + 7) := by
  have edr := sb_dropBits hnodup st hscr
  dsimp only at edr
  let idx := (st rIdx).length
  let w := st rWord
  change SB (sbDropBits k rIdx rWord rScr) st (if idx ≤ w.length then 0 else 1)
    (if idx ≤ w.length then sbUpd (sbUpd st rIdx []) rWord (w.drop idx)
     else sbUpd (sbUpd st rIdx []) rWord []) (5 * idx + 5) at edr
  by_cases hle : idx ≤ w.length
  · simp only [hle, ↓reduceIte] at edr
    set s1 := sbUpd (sbUpd st rIdx []) rWord (w.drop idx)
    have hs1_w : s1 rWord = w.drop idx := by dsimp [s1]; rw [sbUpd_self]
    cases hd : w.drop idx with
    | nil =>
        have hlt_eq : idx = w.length := by
          have := congrArg List.length hd; simp at this; omega
        have hgd : w.getD idx false = false := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
        rw [hd] at hs1_w
        change ∃ st', SB (sbGetBit k rIdx rWord rScr) st
          (if w.getD idx false = true then 1 else 0) st' (5 * idx + 7)
        simp only [hgd, Bool.false_eq_true, ↓reduceIte]
        exact ⟨s1, sb_weaken (sb_seq2_0 edr (sb_ifPop_empty hs1_w (sb_ret 0 s1))) (by omega)⟩
    | cons b bs =>
        have hlt : idx < w.length := by
          have : 0 < (w.drop idx).length := by rw [hd]; simp
          rw [List.length_drop] at this; omega
        have hgd : w.getD idx false = b := by
          have h1 : w[idx]? = some b := by
            have h0 := List.getElem?_drop (xs := w) (i := idx) (j := 0)
            rw [Nat.add_zero, hd] at h0
            simpa using h0.symm
          simp [List.getD_eq_getElem?_getD, h1]
        rw [hd] at hs1_w
        change ∃ st', SB (sbGetBit k rIdx rWord rScr) st
          (if w.getD idx false = true then 1 else 0) st' (5 * idx + 7)
        cases b
        · simp only [hgd, Bool.false_eq_true, ↓reduceIte]
          exact ⟨sbUpd s1 rWord bs, sb_weaken (sb_seq2_0 edr (sb_ifPop_false hs1_w (sb_ret 0 _))) (by omega)⟩
        · simp only [hgd, ↓reduceIte]
          exact ⟨sbUpd s1 rWord bs, sb_weaken (sb_seq2_0 edr (sb_ifPop_true hs1_w (sb_ret 1 _))) (by omega)⟩
  · have hlt : w.length < idx := by omega
    have hgd : w.getD idx false = false := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
    simp only [hle, ↓reduceIte] at edr
    change ∃ st', SB (sbGetBit k rIdx rWord rScr) st
      (if w.getD idx false = true then 1 else 0) st' (5 * idx + 7)
    simp only [hgd, Bool.false_eq_true, ↓reduceIte]
    exact ⟨sbUpd (sbUpd st rIdx []) rWord [], sb_weaken (sb_seq2_1 edr (sb_ret 0 _)) (by omega)⟩

private lemma optP_prefixOracle_inBM_ONP
    (pOpt : BinaryMachine.Program) (cwOpt kwOpt ctOpt ktOpt : Nat) (h : Nat → Word)
    (hh : ∀ n : Nat,
      (h n).length = cwOpt * (n + 1) ^ kwOpt ∧
      BinaryMachine.evaluate pOpt (pairPacket (List.replicate n true) (h n))
        (bmClock ctOpt ktOpt (pairPacket (List.replicate n true) (h n))) = some true ∧
      ∀ b : Word, b.length = cwOpt * (n + 1) ^ kwOpt → wordLexLt (h n) b = true →
        BinaryMachine.evaluate pOpt (pairPacket (List.replicate n true) b)
          (bmClock ctOpt ktOpt (pairPacket (List.replicate n true) b)) = some false) :
    let optQ : Word → Bool := fun q =>
      match unpackPairProof q with
      | none => false
      | some (z, u) =>
          decide (z = List.replicate z.length true ∧
            u.length = cwOpt * (z.length + 1) ^ kwOpt ∧
            wordLexLt (h z.length) u = false)
    InBM_ONP optQ := by
  intro optQ
  let rQ : Fin 30 := ⟨12, by omega⟩
  let rA : Fin 30 := ⟨13, by omega⟩
  let rU : Fin 30 := ⟨14, by omega⟩
  let rZ : Fin 30 := ⟨15, by omega⟩
  let rO1 : Fin 30 := ⟨16, by omega⟩
  let rO2 : Fin 30 := ⟨17, by omega⟩
  let rBa : Fin 30 := ⟨18, by omega⟩
  let rPw : Fin 30 := ⟨19, by omega⟩
  let rS1 : Fin 30 := ⟨20, by omega⟩
  let rS2 : Fin 30 := ⟨21, by omega⟩
  let rArg : Fin 30 := ⟨22, by omega⟩
  let rScr : Fin 30 := ⟨23, by omega⟩
  let V_fn : Word → Word → Bool := fun q a =>
    match unpackPairProof q with
    | none => false
    | some (z, u) =>
        decide (u.length = cwOpt * (z.length + 1) ^ kwOpt ∧
          a.length = cwOpt * (z.length + 1) ^ kwOpt ∧
          BinaryMachine.evaluate pOpt (pairPacket z a)
            (bmClock ctOpt ktOpt (pairPacket z a)) = some true ∧
          z = List.replicate z.length true ∧
          wordLexLt a u = false)
  let B : StackBlock 30 2 :=
    sbSeq2 (sbUnpackPairTotal 30 rQ rZ rU rScr)
      (sbSeq2 (sbCheckPolyLen false 30 cwOpt kwOpt rZ rU rO1 rO2 rBa rPw rS1 rS2)
        (sbSeq2 (sbCheckPolyLen false 30 cwOpt kwOpt rZ rA rO1 rO2 rBa rPw rS1 rS2)
          (sbSeq2 (sbCallPairBM pOpt ctOpt ktOpt 18 rZ rA rArg rScr)
            (sbSeq2 (sbAllTrueDestr 30 rZ rScr)
              (sbSeq2 (sbLexLt 30 rA rU rScr) (sbRet 1) (sbRet 0))
              (sbRet 0))
            (sbRet 0))
          (sbRet 0))
        (sbRet 0))
      (sbRet 0)
  obtain ⟨CU, DU, hCU⟩ := sb_checkPolyLen false 30 cwOpt kwOpt
    (rX := rZ) (rW := rU) (rOut1 := rO1) (rOut2 := rO2)
    (rBase := rBa) (rPow := rPw) (rScr1 := rS1) (rScr2 := rS2) (by decide)
  obtain ⟨CA, DA, hCA⟩ := sb_checkPolyLen false 30 cwOpt kwOpt
    (rX := rZ) (rW := rA) (rOut1 := rO1) (rOut2 := rO2)
    (rBase := rBa) (rPow := rPw) (rScr1 := rS1) (rScr2 := rS2) (by decide)
  obtain ⟨CP, DP, hCP⟩ := sb_callPairBM pOpt ctOpt ktOpt 18
    (rA := rZ) (rB := rA) (rArg := rArg) (rScr := rScr) (by decide) (by decide)
  let Dtot := max (max DU DA) (max DP 1)
  let Ctot := CU + CA + CP + 40
  have hcompiled : ∃ p ct kt, ∀ q a : Word,
      BinaryMachine.evaluate p (pairPacket q a) (bmClock ct kt (pairPacket q a)) = some (V_fn q a) := by
    refine sbCompilePairDecider 15 B V_fn Ctot Dtot (fun q a => ?_)
    let M := q.length + a.length + 2
    have hM1 : 1 ≤ M := by dsimp [M]; omega
    have hM_one : 1 ≤ M ^ Dtot := Nat.one_le_pow _ _ hM1
    have hM_lin : M ≤ M ^ Dtot := by
      have : 1 ≤ Dtot := by dsimp [Dtot]; omega
      simpa using Nat.pow_le_pow_right hM1 this
    let init : SBState 30 := fun i => if i.val = 12 then q else if i.val = 13 then a else []
    have h12 : init rQ = q := by simp [init, rQ]
    have h13 : init rA = a := by simp [init, rA]
    have hne : ∀ r : Fin 30, r.val ≠ 12 → r.val ≠ 13 → init r = [] := fun r h1 h2 => by
      dsimp [init]; simp [h1, h2]
    obtain ⟨st1, eu, hsome, _⟩ := sb_unpackPairTotal (k := 30) (pkt := rQ) (rU := rZ) (rV := rU)
      (rScr := rScr) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      init (hne _ (by decide) (by decide)) (hne _ (by decide) (by decide)) (hne _ (by decide) (by decide))
    rw [h12] at eu hsome
    cases huq : unpackPairProof q with
    | none =>
        rw [huq] at eu
        simp only [V_fn, huq, Bool.false_eq_true, ↓reduceIte]
        have hcost : 20 * q.length + 30 + 1 ≤ Ctot * M ^ Dtot := by
          have : 20 * q.length + 31 ≤ 40 * M := by dsimp [M]; omega
          have h40 : 40 * M ^ Dtot ≤ Ctot * M ^ Dtot := Nat.mul_le_mul_right _ (by dsimp [Ctot]; omega)
          nlinarith only [this, hM_lin, h40]
        exact ⟨st1, sb_weaken (sb_seq2_1 eu (sb_ret 0 st1)) hcost⟩
    | some zu =>
        rcases zu with ⟨z, u⟩
        have hzu_le : z.length + u.length ≤ q.length := unpackPairProof_len_le' huq
        have hst1 := hsome z u huq
        subst hst1
        let s1 := sbUpd (sbUpd (sbUpd init rQ []) rZ z) rU u
        have hs1_z : s1 rZ = z := by dsimp [s1]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_self]
        have hs1_u : s1 rU = u := by dsimp [s1]; rw [sbUpd_self]
        have hs1_a : s1 rA = a := by
          dsimp [s1]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
            sbUpd_val_ne _ _ (by decide), h13]
        have hs1_zero : ∀ r : Fin 30, r ≠ rZ → r ≠ rU → r ≠ rA → s1 r = [] := fun r rz ru ra => by
          dsimp [s1]
          rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne ru), sbUpd_val_ne _ _ (Fin.val_ne_of_ne rz)]
          by_cases h12' : r = rQ
          · rw [h12', sbUpd_self]
          · rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne h12')]
            exact hne r (Fin.val_ne_of_ne h12') (Fin.val_ne_of_ne ra)
        have ecU := hCU s1 (hs1_zero _ (by decide) (by decide) (by decide))
          (hs1_zero _ (by decide) (by decide) (by decide))
          (hs1_zero _ (by decide) (by decide) (by decide))
          (hs1_zero _ (by decide) (by decide) (by decide))
          (hs1_zero _ (by decide) (by decide) (by decide))
          (hs1_zero _ (by decide) (by decide) (by decide))
        rw [hs1_z, hs1_u] at ecU
        have hzu_M : z.length + u.length + 2 ≤ M := by dsimp [M]; omega
        have hza_M : z.length + a.length + 2 ≤ M := by dsimp [M]; omega
        have hcU_bd : CU * (z.length + u.length + 2) ^ DU ≤ CU * M ^ Dtot :=
          Nat.mul_le_mul_left CU (le_trans (Nat.pow_le_pow_left hzu_M DU)
            (Nat.pow_le_pow_right hM1 (by dsimp [Dtot]; omega)))
        have hcA_bd : CA * (z.length + a.length + 2) ^ DA ≤ CA * M ^ Dtot :=
          Nat.mul_le_mul_left CA (le_trans (Nat.pow_le_pow_left hza_M DA)
            (Nat.pow_le_pow_right hM1 (by dsimp [Dtot]; omega)))
        have hcP_bd : CP * (z.length + a.length + 2) ^ DP ≤ CP * M ^ Dtot :=
          Nat.mul_le_mul_left CP (le_trans (Nat.pow_le_pow_left hza_M DP)
            (Nat.pow_le_pow_right hM1 (by dsimp [Dtot]; omega)))
        have hlin_bd : 20 * q.length + 30 + (3 * z.length + 5 + (4 * a.length + 5 + 1)) ≤ 40 * M ^ Dtot := by
          have : 20 * q.length + 3 * z.length + 4 * a.length + 41 ≤ 40 * M := by dsimp [M]; omega
          nlinarith only [this, hM_lin]
        have hsum_all : CU * M ^ Dtot + CA * M ^ Dtot + CP * M ^ Dtot + 40 * M ^ Dtot = Ctot * M ^ Dtot := by
          dsimp [Ctot]; ring
        dsimp [M] at hcU_bd hcA_bd hcP_bd hlin_bd hsum_all
        rw [huq] at eu; dsimp only at eu
        by_cases hu_len : u.length = cwOpt * (z.length + 1) ^ kwOpt
        · simp only [Bool.false_eq_true, decide_eq_true hu_len, ↓reduceIte] at ecU
          have ecA := hCA s1 (hs1_zero _ (by decide) (by decide) (by decide))
            (hs1_zero _ (by decide) (by decide) (by decide))
            (hs1_zero _ (by decide) (by decide) (by decide))
            (hs1_zero _ (by decide) (by decide) (by decide))
            (hs1_zero _ (by decide) (by decide) (by decide))
            (hs1_zero _ (by decide) (by decide) (by decide))
          rw [hs1_z, hs1_a] at ecA
          by_cases ha_len : a.length = cwOpt * (z.length + 1) ^ kwOpt
          · simp only [Bool.false_eq_true, decide_eq_true ha_len, ↓reduceIte] at ecA
            have ep := hCP s1
              (fun r hr => hs1_zero r (by dsimp [rZ]; omega) (by dsimp [rU]; omega) (by dsimp [rA]; omega))
              (hs1_zero _ (by decide) (by decide) (by decide))
              (hs1_zero _ (by decide) (by decide) (by decide))
            rw [hs1_z, hs1_a] at ep
            by_cases hp_ok : BinaryMachine.evaluate pOpt (pairPacket z a)
                (bmClock ctOpt ktOpt (pairPacket z a)) = some true
            · simp only [decide_eq_true hp_ok, ↓reduceIte] at ep
              have e_allT := sb_allTrueDestr (k := 30) (rIn := rZ) (rFlag := rScr) (by decide)
                s1 (hs1_zero _ (by decide) (by decide) (by decide))
              rw [hs1_z] at e_allT
              by_cases hz_all : z = List.replicate z.length true
              · simp only [decide_eq_true hz_all, ↓reduceIte] at e_allT
                let s2 := sbUpd s1 rZ []
                have hs2_a : s2 rA = a := by dsimp [s2]; rw [sbUpd_val_ne _ _ (by decide), hs1_a]
                have hs2_u : s2 rU = u := by dsimp [s2]; rw [sbUpd_val_ne _ _ (by decide), hs1_u]
                have hs2_scr : s2 rScr = [] := by
                  dsimp [s2]; rw [sbUpd_val_ne _ _ (by decide), hs1_zero _ (by decide) (by decide) (by decide)]
                obtain ⟨s3, e_lex⟩ := sb_lexLt (k := 30) (rU := rA) (rV := rU) (rRes := rScr)
                  (by decide) (by decide) (by decide) a u s2 hs2_a hs2_u (by rw [ha_len, hu_len]) hs2_scr
                cases hlex : wordLexLt a u with
                | false =>
                    rw [hlex] at e_lex
                    have hfn : V_fn q a = true := by
                      dsimp only [V_fn]; rw [huq]
                      simp only [hu_len, ha_len, hp_ok, hlex, decide_eq_true_eq, and_true, true_and]
                      exact hz_all
                    simp only [hfn, ↓reduceIte]
                    exact ⟨s3, sb_weaken (sb_seq2_0 eu (sb_seq2_0 ecU (sb_seq2_0 ecA
                      (sb_seq2_0 ep (sb_seq2_0 e_allT (sb_seq2_0 e_lex (sb_ret 1 s3)))))))
                      (by linarith only [hcU_bd, hcA_bd, hcP_bd, hlin_bd, hsum_all])⟩
                | true =>
                    rw [hlex] at e_lex
                    have hfn : V_fn q a = false := by simp [V_fn, huq, hlex]
                    simp only [hfn, Bool.false_eq_true, ↓reduceIte]
                    exact ⟨s3, sb_weaken (sb_seq2_0 eu (sb_seq2_0 ecU (sb_seq2_0 ecA
                      (sb_seq2_0 ep (sb_seq2_0 e_allT (sb_seq2_1 e_lex (sb_ret 0 s3)))))))
                      (by linarith only [hcU_bd, hcA_bd, hcP_bd, hlin_bd, hsum_all])⟩
              · simp only [decide_eq_false hz_all, Bool.false_eq_true, ↓reduceIte] at e_allT
                have hfn : V_fn q a = false := by simp [V_fn, huq, hz_all]
                simp only [hfn, Bool.false_eq_true, ↓reduceIte]
                have h0 : 0 ≤ 4 * a.length + 5 := Nat.zero_le _
                exact ⟨_, sb_weaken (sb_seq2_0 eu (sb_seq2_0 ecU (sb_seq2_0 ecA
                  (sb_seq2_0 ep (sb_seq2_1 e_allT (sb_ret 0 _))))))
                  (by linarith only [hcU_bd, hcA_bd, hcP_bd, hlin_bd, hsum_all, h0])⟩
            · simp only [decide_eq_false hp_ok, Bool.false_eq_true, ↓reduceIte] at ep
              have hfn : V_fn q a = false := by simp [V_fn, huq, hp_ok]
              simp only [hfn, Bool.false_eq_true, ↓reduceIte]
              have hZ0 : 0 ≤ 3 * z.length + 5 := Nat.zero_le _
              have hA0 : 0 ≤ 4 * a.length + 5 := Nat.zero_le _
              exact ⟨_, sb_weaken (sb_seq2_0 eu (sb_seq2_0 ecU (sb_seq2_0 ecA (sb_seq2_1 ep (sb_ret 0 _)))))
                (by linarith only [hcU_bd, hcA_bd, hcP_bd, hlin_bd, hsum_all, hZ0, hA0])⟩
          · simp only [Bool.false_eq_true, decide_eq_false ha_len, ↓reduceIte] at ecA
            have hfn : V_fn q a = false := by simp [V_fn, huq, ha_len]
            simp only [hfn, Bool.false_eq_true, ↓reduceIte]
            have hCP0 : 0 ≤ CP * (q.length + a.length + 2) ^ Dtot := Nat.zero_le _
            have hZ0 : 0 ≤ 3 * z.length + 5 := Nat.zero_le _
            have hA0 : 0 ≤ 4 * a.length + 5 := Nat.zero_le _
            exact ⟨_, sb_weaken (sb_seq2_0 eu (sb_seq2_0 ecU (sb_seq2_1 ecA (sb_ret 0 _))))
              (by linarith only [hcU_bd, hcA_bd, hlin_bd, hsum_all, hCP0, hZ0, hA0])⟩
        · simp only [Bool.false_eq_true, decide_eq_false hu_len, ↓reduceIte] at ecU
          have hfn : V_fn q a = false := by simp [V_fn, huq, hu_len]
          simp only [hfn, Bool.false_eq_true, ↓reduceIte]
          have hCA0 : 0 ≤ CA * (q.length + a.length + 2) ^ Dtot := Nat.zero_le _
          have hCP0 : 0 ≤ CP * (q.length + a.length + 2) ^ Dtot := Nat.zero_le _
          have hZ0 : 0 ≤ 3 * z.length + 5 := Nat.zero_le _
          have hA0 : 0 ≤ 4 * a.length + 5 := Nat.zero_le _
          exact ⟨_, sb_weaken (sb_seq2_0 eu (sb_seq2_1 ecU (sb_ret 0 _)))
            (by linarith only [hcU_bd, hlin_bd, hsum_all, hCA0, hCP0, hZ0, hA0])⟩
  obtain ⟨pV, ctV, ktV, hpV⟩ := hcompiled
  refine ⟨pV, 1, 1, ctV, ktV, fun m => ?_⟩
  by_cases hm : ∃ n : Nat, m = 2 * n + cwOpt * (n + 1) ^ kwOpt + 1
  · let n₀ := Classical.choose hm
    have hn₀ : m = 2 * n₀ + cwOpt * (n₀ + 1) ^ kwOpt + 1 := Classical.choose_spec hm
    have hw_bd : (h n₀).length ≤ 1 * (m + 1) ^ 1 := by
      have hh_len : (h n₀).length = cwOpt * (n₀ + 1) ^ kwOpt := (hh n₀).1
      rw [hh_len]
      have hle_m : cwOpt * (n₀ + 1) ^ kwOpt ≤ m := by rw [hn₀]; omega
      simpa using Nat.le_trans hle_m (Nat.le_succ m)
    refine ⟨h n₀, hw_bd, fun q hqm => ?_⟩
    refine ⟨fun hq => ?_, fun hq a _ => ?_⟩
    · simp only [optQ] at hq
      cases huq : unpackPairProof q with
      | none => simp [huq] at hq
      | some zu =>
          rcases zu with ⟨z, u⟩
          simp only [huq, decide_eq_true_eq] at hq
          rcases hq with ⟨hz, hu_len, hlex⟩
          have hq_len : q.length = 2 * z.length + cwOpt * (z.length + 1) ^ kwOpt + 1 := by
            have heq := unpackPairProof_eq_pair' huq
            rw [heq, pairPacket_length, hu_len]
          have hlen_eq : 2 * z.length + cwOpt * (z.length + 1) ^ kwOpt + 1 =
              2 * n₀ + cwOpt * (n₀ + 1) ^ kwOpt + 1 := by
            rw [← hq_len, hqm, hn₀]
          have hzn : z.length = n₀ := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have := strictMono_packetLen (c := cwOpt) (k := kwOpt) hlt; omega
            · have := strictMono_packetLen (c := cwOpt) (k := kwOpt) hgt; omega
          have hhn := hh z.length
          have heq_p : pairPacket z (h n₀) = pairPacket (List.replicate z.length true) (h z.length) := by
            rw [← hz, hzn]
          have hV_true : V_fn q (h n₀) = true := by
            simp only [V_fn, huq, decide_eq_true_eq]
            refine ⟨hu_len, by rw [← hzn]; exact hhn.1, by rw [heq_p]; exact hhn.2.1, hz, ?_⟩
            rw [← hzn]; exact hlex
          rw [hpV, hV_true]
    · rw [hpV]
      cases hVa : V_fn q a with
      | false => rfl
      | true =>
          simp only [V_fn] at hVa
          cases huq : unpackPairProof q with
          | none => rw [huq] at hVa; cases hVa
          | some zu =>
              rcases zu with ⟨z, u⟩
              simp only [huq, decide_eq_true_eq] at hVa
              rcases hVa with ⟨hu_len, ha_len, hp_a, hz, hlex_au⟩
              have hp_a' : BinaryMachine.evaluate pOpt (pairPacket (List.replicate z.length true) a)
                  (bmClock ctOpt ktOpt (pairPacket (List.replicate z.length true) a)) = some true := by
                rwa [← hz]
              have hle_ha : wordLexLt (h z.length) a = false := by
                cases hlt : wordLexLt (h z.length) a with
                | false => rfl
                | true =>
                    have hf := (hh z.length).2.2 a ha_len hlt
                    rw [hf] at hp_a'; cases hp_a'
              have hle_hu : wordLexLt (h z.length) u = false := by
                cases hlt : wordLexLt (h z.length) u with
                | false => rfl
                | true =>
                    have hbad := lexLt_lt_of_le_lt (by rw [ha_len, (hh z.length).1]) hle_ha hlt
                    rw [hbad] at hlex_au; cases hlex_au
              have hoptQ : optQ q = true := by
                simp only [optQ, huq, decide_eq_true_eq]; exact ⟨hz, hu_len, hle_hu⟩
              rw [hoptQ] at hq; cases hq
  · refine ⟨[], by simp, fun q hqm => ⟨fun hq => ?_, fun _ a _ => ?_⟩⟩
    · exfalso
      simp only [optQ] at hq
      cases huq : unpackPairProof q with
      | none => simp [huq] at hq
      | some zu =>
          rcases zu with ⟨z, u⟩
          simp only [huq, decide_eq_true_eq] at hq
          have hq_len : q.length = 2 * z.length + cwOpt * (z.length + 1) ^ kwOpt + 1 := by
            have heq := unpackPairProof_eq_pair' huq
            rw [heq, pairPacket_length, hq.2.1]
          exact hm ⟨z.length, by rw [← hqm, hq_len]⟩
    · rw [hpV]
      cases hVa : V_fn q a with
      | false => rfl
      | true =>
          exfalso
          simp only [V_fn] at hVa
          cases huq : unpackPairProof q with
          | none => rw [huq] at hVa; cases hVa
          | some zu =>
              rcases zu with ⟨z, u⟩
              simp only [huq, decide_eq_true_eq] at hVa
              have hq_len : q.length = 2 * z.length + cwOpt * (z.length + 1) ^ kwOpt + 1 := by
                have heq := unpackPairProof_eq_pair' huq
                rw [heq, pairPacket_length, hVa.1]
              exact hm ⟨z.length, by rw [← hqm, hq_len]⟩

private lemma optP_coONP_tester_inBM_ONP
    (pOpt : BinaryMachine.Program) (cwOpt kwOpt ctOpt ktOpt : Nat) (h : Nat → Word)
    (hh : ∀ n : Nat,
      (h n).length = cwOpt * (n + 1) ^ kwOpt ∧
      BinaryMachine.evaluate pOpt (pairPacket (List.replicate n true) (h n))
        (bmClock ctOpt ktOpt (pairPacket (List.replicate n true) (h n))) = some true ∧
      ∀ b : Word, b.length = cwOpt * (n + 1) ^ kwOpt → wordLexLt (h n) b = true →
        BinaryMachine.evaluate pOpt (pairPacket (List.replicate n true) b)
          (bmClock ctOpt ktOpt (pairPacket (List.replicate n true) b)) = some false) :
    let T : Word → Bool := fun z =>
      match unpackPairProof z with
      | none => false
      | some (x', a) => decide (x' = List.replicate x'.length true ∧ a = h x'.length)
    InBM_ONP (fun z => !T z) := by
  intro T
  let rZ_pkt : Fin 30 := ⟨12, by omega⟩
  let rB : Fin 30 := ⟨13, by omega⟩
  let rA : Fin 30 := ⟨14, by omega⟩
  let rX' : Fin 30 := ⟨15, by omega⟩
  let rO1 : Fin 30 := ⟨16, by omega⟩
  let rO2 : Fin 30 := ⟨17, by omega⟩
  let rBa : Fin 30 := ⟨18, by omega⟩
  let rPw : Fin 30 := ⟨19, by omega⟩
  let rS1 : Fin 30 := ⟨20, by omega⟩
  let rS2 : Fin 30 := ⟨21, by omega⟩
  let rArg : Fin 30 := ⟨22, by omega⟩
  let rScr : Fin 30 := ⟨23, by omega⟩
  let rTmp : Fin 30 := ⟨24, by omega⟩
  let VT_fn : Word → Word → Bool := fun z b =>
    match unpackPairProof z with
    | none => true
    | some (x', a) =>
        if x' != List.replicate x'.length true then true
        else if a.length != cwOpt * (x'.length + 1) ^ kwOpt then true
        else if BinaryMachine.evaluate pOpt (pairPacket x' a)
            (bmClock ctOpt ktOpt (pairPacket x' a)) != some true then true
        else decide (b.length = cwOpt * (x'.length + 1) ^ kwOpt ∧
          BinaryMachine.evaluate pOpt (pairPacket x' b)
            (bmClock ctOpt ktOpt (pairPacket x' b)) = some true ∧
          wordLexLt a b = true)
  let BT : StackBlock 30 2 :=
    sbSeq2 (sbUnpackPairTotal 30 rZ_pkt rX' rA rScr)
      (sbSeq1 (sbCopyWord 30 rX' rTmp rScr)
        (sbSeq2 (sbAllTrueDestr 30 rTmp rScr)
          (sbSeq2 (sbCheckPolyLen false 30 cwOpt kwOpt rX' rA rO1 rO2 rBa rPw rS1 rS2)
            (sbSeq2 (sbCallPairBM pOpt ctOpt ktOpt 18 rX' rA rArg rScr)
              (sbSeq2 (sbCheckPolyLen false 30 cwOpt kwOpt rX' rB rO1 rO2 rBa rPw rS1 rS2)
                (sbSeq2 (sbCallPairBM pOpt ctOpt ktOpt 18 rX' rB rArg rScr)
                  (sbSeq2 (sbLexLt 30 rA rB rScr) (sbRet 0) (sbRet 1))
                  (sbRet 0))
                (sbRet 0))
              (sbRet 1))
            (sbRet 1))
          (sbRet 1)))
      (sbRet 1)
  obtain ⟨CA, DA, hCA⟩ := sb_checkPolyLen false 30 cwOpt kwOpt
    (rX := rX') (rW := rA) (rOut1 := rO1) (rOut2 := rO2)
    (rBase := rBa) (rPow := rPw) (rScr1 := rS1) (rScr2 := rS2) (by decide)
  obtain ⟨CB, DB, hCB⟩ := sb_checkPolyLen false 30 cwOpt kwOpt
    (rX := rX') (rW := rB) (rOut1 := rO1) (rOut2 := rO2)
    (rBase := rBa) (rPow := rPw) (rScr1 := rS1) (rScr2 := rS2) (by decide)
  obtain ⟨CPA, DPA, hCPA⟩ := sb_callPairBM pOpt ctOpt ktOpt 18
    (rA := rX') (rB := rA) (rArg := rArg) (rScr := rScr) (by decide) (by decide)
  obtain ⟨CPB, DPB, hCPB⟩ := sb_callPairBM pOpt ctOpt ktOpt 18
    (rA := rX') (rB := rB) (rArg := rArg) (rScr := rScr) (by decide) (by decide)
  let Dtot := max (max DA DB) (max (max DPA DPB) 1)
  let Ctot := CA + CB + CPA + CPB + 50
  have hcompiled : ∃ p ct kt, ∀ z b : Word,
      BinaryMachine.evaluate p (pairPacket z b) (bmClock ct kt (pairPacket z b)) = some (VT_fn z b) := by
    refine sbCompilePairDecider 15 BT VT_fn Ctot Dtot (fun z b => ?_)
    let M := z.length + b.length + 2
    have hM1 : 1 ≤ M := by dsimp [M]; omega
    have hM_one : 1 ≤ M ^ Dtot := Nat.one_le_pow _ _ hM1
    have hM_lin : M ≤ M ^ Dtot := by
      have : 1 ≤ Dtot := by dsimp [Dtot]; omega
      simpa using Nat.pow_le_pow_right hM1 this
    let init : SBState 30 := fun i => if i.val = 12 then z else if i.val = 13 then b else []
    have h12 : init rZ_pkt = z := by simp [init, rZ_pkt]
    have h13 : init rB = b := by simp [init, rB]
    have hne : ∀ r : Fin 30, r.val ≠ 12 → r.val ≠ 13 → init r = [] := fun r h1 h2 => by
      dsimp [init]; simp [h1, h2]
    obtain ⟨st1, eu, hsome, _⟩ := sb_unpackPairTotal (k := 30) (pkt := rZ_pkt) (rU := rX') (rV := rA)
      (rScr := rScr) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      init (hne _ (by decide) (by decide)) (hne _ (by decide) (by decide)) (hne _ (by decide) (by decide))
    rw [h12] at eu hsome
    cases huz : unpackPairProof z with
    | none =>
        rw [huz] at eu
        simp only [VT_fn, huz, ↓reduceIte]
        have hcost : 20 * z.length + 30 + 1 ≤ Ctot * M ^ Dtot := by
          have : 20 * z.length + 31 ≤ 50 * M := by dsimp [M]; omega
          have h50 : 50 * M ^ Dtot ≤ Ctot * M ^ Dtot := Nat.mul_le_mul_right _ (by dsimp [Ctot]; omega)
          nlinarith only [this, hM_lin, h50]
        exact ⟨st1, sb_weaken (sb_seq2_1 eu (sb_ret 1 st1)) hcost⟩
    | some xa =>
        rcases xa with ⟨x', a⟩
        have hxa_le : x'.length + a.length ≤ z.length := unpackPairProof_len_le' huz
        have hst1 := hsome x' a huz
        subst hst1
        let s1 := sbUpd (sbUpd (sbUpd init rZ_pkt []) rX' x') rA a
        have hs1_x' : s1 rX' = x' := by dsimp [s1]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_self]
        have hs1_a : s1 rA = a := by dsimp [s1]; rw [sbUpd_self]
        have hs1_b : s1 rB = b := by
          dsimp [s1]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
            sbUpd_val_ne _ _ (by decide), h13]
        have hs1_zero : ∀ r : Fin 30, r ≠ rX' → r ≠ rA → r ≠ rB → s1 r = [] := fun r rx ra rb => by
          dsimp [s1]
          rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne ra), sbUpd_val_ne _ _ (Fin.val_ne_of_ne rx)]
          by_cases h12' : r = rZ_pkt
          · rw [h12', sbUpd_self]
          · rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne h12')]
            exact hne r (Fin.val_ne_of_ne h12') (Fin.val_ne_of_ne rb)
        have ecp := sb_copyWord (by decide : rX' ≠ rTmp) (by decide : rX' ≠ rScr)
          (by decide : rTmp ≠ rScr) s1 (hs1_zero _ (by decide) (by decide) (by decide))
        rw [hs1_x', hs1_zero _ (by decide) (by decide) (by decide), List.append_nil] at ecp
        let s2 := sbUpd s1 rTmp x'
        have hs2_tmp : s2 rTmp = x' := by dsimp [s2]; rw [sbUpd_self]
        have hs2_scr : s2 rScr = [] := by
          dsimp [s2]; rw [sbUpd_val_ne _ _ (by decide), hs1_zero _ (by decide) (by decide) (by decide)]
        have e_allT := sb_allTrueDestr (k := 30) (rIn := rTmp) (rFlag := rScr) (by decide) s2 hs2_scr
        rw [hs2_tmp] at e_allT
        let s3 := sbUpd s2 rTmp []
        have hs3_x' : s3 rX' = x' := by
          dsimp [s3, s2]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), hs1_x']
        have hs3_a : s3 rA = a := by
          dsimp [s3, s2]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), hs1_a]
        have hs3_b : s3 rB = b := by
          dsimp [s3, s2]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), hs1_b]
        have hs3_zero : ∀ r : Fin 30, r ≠ rX' → r ≠ rA → r ≠ rB → s3 r = [] := fun r rx ra rb => by
          dsimp [s3, s2]
          by_cases ht : r = rTmp
          · rw [ht, sbUpd_self]
          · rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne ht), sbUpd_val_ne _ _ (Fin.val_ne_of_ne ht)]
            exact hs1_zero r rx ra rb
        have hxa_M : x'.length + a.length + 2 ≤ M := by dsimp [M]; omega
        have hxb_M : x'.length + b.length + 2 ≤ M := by dsimp [M]; omega
        have hcA_bd : CA * (x'.length + a.length + 2) ^ DA ≤ CA * M ^ Dtot :=
          Nat.mul_le_mul_left CA (le_trans (Nat.pow_le_pow_left hxa_M DA)
            (Nat.pow_le_pow_right hM1 (by dsimp [Dtot]; omega)))
        have hcB_bd : CB * (x'.length + b.length + 2) ^ DB ≤ CB * M ^ Dtot :=
          Nat.mul_le_mul_left CB (le_trans (Nat.pow_le_pow_left hxb_M DB)
            (Nat.pow_le_pow_right hM1 (by dsimp [Dtot]; omega)))
        have hCPA_bd : CPA * (x'.length + a.length + 2) ^ DPA ≤ CPA * M ^ Dtot :=
          Nat.mul_le_mul_left CPA (le_trans (Nat.pow_le_pow_left hxa_M DPA)
            (Nat.pow_le_pow_right hM1 (by dsimp [Dtot]; omega)))
        have hCPB_bd : CPB * (x'.length + b.length + 2) ^ DPB ≤ CPB * M ^ Dtot :=
          Nat.mul_le_mul_left CPB (le_trans (Nat.pow_le_pow_left hxb_M DPB)
            (Nat.pow_le_pow_right hM1 (by dsimp [Dtot]; omega)))
        have hlin_bd : 20 * z.length + 30 + (7 * x'.length + 7 + (3 * x'.length + 5 + (4 * a.length + 5 + 1))) ≤
            50 * M ^ Dtot := by
          have : 20 * z.length + 10 * x'.length + 4 * a.length + 48 ≤ 50 * M := by dsimp [M]; omega
          nlinarith only [this, hM_lin]
        have hsum_all : CA * M ^ Dtot + CB * M ^ Dtot + CPA * M ^ Dtot + CPB * M ^ Dtot + 50 * M ^ Dtot =
            Ctot * M ^ Dtot := by dsimp [Ctot]; ring
        dsimp [M] at hcA_bd hcB_bd hCPA_bd hCPB_bd hlin_bd hsum_all
        have hCA0 := Nat.zero_le (CA * (z.length + b.length + 2) ^ Dtot)
        have hCB0 := Nat.zero_le (CB * (z.length + b.length + 2) ^ Dtot)
        have hPA0 := Nat.zero_le (CPA * (z.length + b.length + 2) ^ Dtot)
        have hPB0 := Nat.zero_le (CPB * (z.length + b.length + 2) ^ Dtot)
        have hA0 := Nat.zero_le (4 * a.length + 5)
        rw [huz] at eu; dsimp only at eu
        by_cases hx_all : x' = List.replicate x'.length true
        · simp only [decide_eq_true hx_all, ↓reduceIte] at e_allT
          have ecA := hCA s3 (hs3_zero _ (by decide) (by decide) (by decide))
            (hs3_zero _ (by decide) (by decide) (by decide))
            (hs3_zero _ (by decide) (by decide) (by decide))
            (hs3_zero _ (by decide) (by decide) (by decide))
            (hs3_zero _ (by decide) (by decide) (by decide))
            (hs3_zero _ (by decide) (by decide) (by decide))
          rw [hs3_x', hs3_a] at ecA
          by_cases ha_len : a.length = cwOpt * (x'.length + 1) ^ kwOpt
          · simp only [Bool.false_eq_true, decide_eq_true ha_len, ↓reduceIte] at ecA
            have epA := hCPA s3
              (fun r hr => hs3_zero r (by dsimp [rX']; omega) (by dsimp [rA]; omega) (by dsimp [rB]; omega))
              (hs3_zero _ (by decide) (by decide) (by decide))
              (hs3_zero _ (by decide) (by decide) (by decide))
            rw [hs3_x', hs3_a] at epA
            by_cases ha_ok : BinaryMachine.evaluate pOpt (pairPacket x' a)
                (bmClock ctOpt ktOpt (pairPacket x' a)) = some true
            · simp only [decide_eq_true ha_ok, ↓reduceIte] at epA
              have ecB := hCB s3 (hs3_zero _ (by decide) (by decide) (by decide))
                (hs3_zero _ (by decide) (by decide) (by decide))
                (hs3_zero _ (by decide) (by decide) (by decide))
                (hs3_zero _ (by decide) (by decide) (by decide))
                (hs3_zero _ (by decide) (by decide) (by decide))
                (hs3_zero _ (by decide) (by decide) (by decide))
              rw [hs3_x', hs3_b] at ecB
              by_cases hb_len : b.length = cwOpt * (x'.length + 1) ^ kwOpt
              · simp only [Bool.false_eq_true, decide_eq_true hb_len, ↓reduceIte] at ecB
                have epB := hCPB s3
                  (fun r hr => hs3_zero r (by dsimp [rX']; omega) (by dsimp [rA]; omega) (by dsimp [rB]; omega))
                  (hs3_zero _ (by decide) (by decide) (by decide))
                  (hs3_zero _ (by decide) (by decide) (by decide))
                rw [hs3_x', hs3_b] at epB
                by_cases hb_ok : BinaryMachine.evaluate pOpt (pairPacket x' b)
                    (bmClock ctOpt ktOpt (pairPacket x' b)) = some true
                · simp only [decide_eq_true hb_ok, ↓reduceIte] at epB
                  obtain ⟨s4, e_lex⟩ := sb_lexLt (k := 30) (rU := rA) (rV := rB) (rRes := rScr)
                    (by decide) (by decide) (by decide) a b s3 hs3_a hs3_b (by rw [ha_len, hb_len])
                    (hs3_zero _ (by decide) (by decide) (by decide))
                  have hx_bne : (x' != List.replicate x'.length true) = false := by
                    rw [bne_eq_false_iff_eq]; exact hx_all
                  have ha_bne : (a.length != cwOpt * (x'.length + 1) ^ kwOpt) = false := by simp [ha_len]
                  have hpa_bne : (BinaryMachine.evaluate pOpt (pairPacket x' a)
                      (bmClock ctOpt ktOpt (pairPacket x' a)) != some true) = false := by simp [ha_ok]
                  cases hlex : wordLexLt a b with
                  | false =>
                      rw [hlex] at e_lex
                      have hfn : VT_fn z b = false := by
                        dsimp only [VT_fn]; rw [huz]; dsimp only
                        rw [hx_bne, ha_bne, hpa_bne]
                        simp [hb_len, hb_ok, hlex]
                      simp only [hfn, Bool.false_eq_true, ↓reduceIte]
                      exact ⟨s4, sb_weaken (sb_seq2_0 eu (sb_seq1 ecp (sb_seq2_0 e_allT
                        (sb_seq2_0 ecA (sb_seq2_0 epA (sb_seq2_0 ecB (sb_seq2_0 epB
                          (sb_seq2_0 e_lex (sb_ret 0 s4)))))))))
                        (by linarith only [hcA_bd, hcB_bd, hCPA_bd, hCPB_bd, hlin_bd, hsum_all])⟩
                  | true =>
                      rw [hlex] at e_lex
                      have hfn : VT_fn z b = true := by
                        dsimp only [VT_fn]; rw [huz]; dsimp only
                        rw [hx_bne, ha_bne, hpa_bne]
                        simp [hb_len, hb_ok, hlex]
                      simp only [hfn, ↓reduceIte]
                      exact ⟨s4, sb_weaken (sb_seq2_0 eu (sb_seq1 ecp (sb_seq2_0 e_allT
                        (sb_seq2_0 ecA (sb_seq2_0 epA (sb_seq2_0 ecB (sb_seq2_0 epB
                          (sb_seq2_1 e_lex (sb_ret 1 s4)))))))))
                        (by linarith only [hcA_bd, hcB_bd, hCPA_bd, hCPB_bd, hlin_bd, hsum_all])⟩
                · simp only [decide_eq_false hb_ok, Bool.false_eq_true, ↓reduceIte] at epB
                  have hx_bne : (x' != List.replicate x'.length true) = false := by
                    rw [bne_eq_false_iff_eq]; exact hx_all
                  have ha_bne : (a.length != cwOpt * (x'.length + 1) ^ kwOpt) = false := by simp [ha_len]
                  have hpa_bne : (BinaryMachine.evaluate pOpt (pairPacket x' a)
                      (bmClock ctOpt ktOpt (pairPacket x' a)) != some true) = false := by simp [ha_ok]
                  have hfn : VT_fn z b = false := by
                    dsimp only [VT_fn]; rw [huz]; dsimp only
                    rw [hx_bne, ha_bne, hpa_bne]; simp [hb_ok]
                  simp only [hfn, Bool.false_eq_true, ↓reduceIte]
                  exact ⟨_, sb_weaken (sb_seq2_0 eu (sb_seq1 ecp (sb_seq2_0 e_allT
                    (sb_seq2_0 ecA (sb_seq2_0 epA (sb_seq2_0 ecB (sb_seq2_1 epB (sb_ret 0 _))))))))
                    (by linarith only [hcA_bd, hcB_bd, hCPA_bd, hCPB_bd, hlin_bd, hsum_all, hA0])⟩
              · simp only [Bool.false_eq_true, decide_eq_false hb_len, ↓reduceIte] at ecB
                have hx_bne : (x' != List.replicate x'.length true) = false := by
                  rw [bne_eq_false_iff_eq]; exact hx_all
                have ha_bne : (a.length != cwOpt * (x'.length + 1) ^ kwOpt) = false := by simp [ha_len]
                have hpa_bne : (BinaryMachine.evaluate pOpt (pairPacket x' a)
                    (bmClock ctOpt ktOpt (pairPacket x' a)) != some true) = false := by simp [ha_ok]
                have hfn : VT_fn z b = false := by
                  dsimp only [VT_fn]; rw [huz]; dsimp only
                  rw [hx_bne, ha_bne, hpa_bne]; simp [hb_len]
                simp only [hfn, Bool.false_eq_true, ↓reduceIte]
                exact ⟨_, sb_weaken (sb_seq2_0 eu (sb_seq1 ecp (sb_seq2_0 e_allT
                  (sb_seq2_0 ecA (sb_seq2_0 epA (sb_seq2_1 ecB (sb_ret 0 _)))))))
                  (by linarith only [hcA_bd, hcB_bd, hCPA_bd, hlin_bd, hsum_all, hPB0, hA0])⟩
            · simp only [decide_eq_false ha_ok, Bool.false_eq_true, ↓reduceIte] at epA
              have hx_bne : (x' != List.replicate x'.length true) = false := by
                rw [bne_eq_false_iff_eq]; exact hx_all
              have ha_bne : (a.length != cwOpt * (x'.length + 1) ^ kwOpt) = false := by simp [ha_len]
              have hpa_bne : (BinaryMachine.evaluate pOpt (pairPacket x' a)
                  (bmClock ctOpt ktOpt (pairPacket x' a)) != some true) = true := by simp [ha_ok]
              have hfn : VT_fn z b = true := by
                dsimp only [VT_fn]; rw [huz]; dsimp only
                rw [hx_bne, ha_bne, hpa_bne]; rfl
              simp only [hfn, ↓reduceIte]
              exact ⟨_, sb_weaken (sb_seq2_0 eu (sb_seq1 ecp (sb_seq2_0 e_allT
                (sb_seq2_0 ecA (sb_seq2_1 epA (sb_ret 1 _))))))
                (by linarith only [hcA_bd, hCPA_bd, hlin_bd, hsum_all, hCB0, hPB0, hA0])⟩
          · simp only [Bool.false_eq_true, decide_eq_false ha_len, ↓reduceIte] at ecA
            have hx_bne : (x' != List.replicate x'.length true) = false := by
              rw [bne_eq_false_iff_eq]; exact hx_all
            have ha_bne : (a.length != cwOpt * (x'.length + 1) ^ kwOpt) = true := by simp [ha_len]
            have hfn : VT_fn z b = true := by
              dsimp only [VT_fn]; rw [huz]; dsimp only
              rw [hx_bne, ha_bne]; rfl
            simp only [hfn, ↓reduceIte]
            exact ⟨_, sb_weaken (sb_seq2_0 eu (sb_seq1 ecp (sb_seq2_0 e_allT (sb_seq2_1 ecA (sb_ret 1 _)))))
              (by linarith only [hcA_bd, hlin_bd, hsum_all, hCB0, hPA0, hPB0, hA0])⟩
        · simp only [decide_eq_false hx_all, Bool.false_eq_true, ↓reduceIte] at e_allT
          have hx_bne : (x' != List.replicate x'.length true) = true := bne_iff_ne.mpr hx_all
          have hfn : VT_fn z b = true := by
            dsimp only [VT_fn]; rw [huz]; dsimp only
            rw [hx_bne]; rfl
          simp only [hfn, ↓reduceIte]
          have hZ0 := Nat.zero_le (3 * x'.length + 5)
          exact ⟨_, sb_weaken (sb_seq2_0 eu (sb_seq1 ecp (sb_seq2_1 e_allT (sb_ret 1 _))))
            (by linarith only [hlin_bd, hsum_all, hCA0, hCB0, hPA0, hPB0, hZ0, hA0])⟩
  obtain ⟨pT, ctT, ktT, hpT⟩ := hcompiled
  refine ⟨pT, 1, 1, ctT, ktT, fun m => ?_⟩
  by_cases hm : ∃ n : Nat, m = 2 * n + cwOpt * (n + 1) ^ kwOpt + 1
  · let n₀ := Classical.choose hm
    have hn₀ : m = 2 * n₀ + cwOpt * (n₀ + 1) ^ kwOpt + 1 := Classical.choose_spec hm
    have hw_bd : (h n₀).length ≤ 1 * (m + 1) ^ 1 := by
      have hh_len : (h n₀).length = cwOpt * (n₀ + 1) ^ kwOpt := (hh n₀).1
      rw [hh_len]
      have hle_m : cwOpt * (n₀ + 1) ^ kwOpt ≤ m := by rw [hn₀]; omega
      simpa using Nat.le_trans hle_m (Nat.le_succ m)
    refine ⟨h n₀, hw_bd, fun z hzm => ?_⟩
    refine ⟨fun hz => ?_, fun hz b _ => ?_⟩
    · simp only [Bool.not_eq_true'] at hz
      rw [hpT]
      cases huz : unpackPairProof z with
      | none => simp [VT_fn, huz]
      | some xa =>
          rcases xa with ⟨x', a⟩
          simp only [T, huz] at hz
          simp only [VT_fn, huz]
          by_cases hx_all : x' = List.replicate x'.length true
          · have hx_bne : (x' != List.replicate x'.length true) = false := by
              rw [bne_eq_false_iff_eq]; exact hx_all
            rw [hx_bne]
            by_cases ha_len : a.length = cwOpt * (x'.length + 1) ^ kwOpt
            · have ha_bne : (a.length != cwOpt * (x'.length + 1) ^ kwOpt) = false := by simp [ha_len]
              rw [ha_bne]
              by_cases ha_ok : BinaryMachine.evaluate pOpt (pairPacket x' a)
                  (bmClock ctOpt ktOpt (pairPacket x' a)) = some true
              · have hpa_bne : (BinaryMachine.evaluate pOpt (pairPacket x' a)
                    (bmClock ctOpt ktOpt (pairPacket x' a)) != some true) = false := by simp [ha_ok]
                rw [hpa_bne]
                have ha_ne : a ≠ h x'.length := by
                  rw [decide_eq_false_iff_not] at hz
                  exact fun heq => hz ⟨hx_all, heq⟩
                have hz_len : z.length = 2 * x'.length + cwOpt * (x'.length + 1) ^ kwOpt + 1 := by
                  have heq := unpackPairProof_eq_pair' huz
                  rw [heq, pairPacket_length, ha_len]
                have hxn : x'.length = n₀ := by
                  by_contra hne
                  have heq_len : 2 * x'.length + cwOpt * (x'.length + 1) ^ kwOpt + 1 =
                      2 * n₀ + cwOpt * (n₀ + 1) ^ kwOpt + 1 := by rw [← hz_len, hzm, hn₀]
                  rcases lt_or_gt_of_ne hne with hlt | hgt
                  · have := strictMono_packetLen (c := cwOpt) (k := kwOpt) hlt; omega
                  · have := strictMono_packetLen (c := cwOpt) (k := kwOpt) hgt; omega
                have hhn := hh x'.length
                have ha_ok' : BinaryMachine.evaluate pOpt (pairPacket (List.replicate x'.length true) a)
                    (bmClock ctOpt ktOpt (pairPacket (List.replicate x'.length true) a)) = some true := by
                  rwa [← hx_all]
                have hle_ha : wordLexLt (h x'.length) a = false := by
                  cases hlt : wordLexLt (h x'.length) a with
                  | false => rfl
                  | true =>
                      have hf := hhn.2.2 a ha_len hlt
                      rw [hf] at ha_ok'; cases ha_ok'
                have hlt_ah : wordLexLt a (h x'.length) = true := by
                  rcases wordLexLt_trichotomy_of_length_eq (by rw [ha_len, hhn.1]) ha_ne with h1 | h2
                  · exact h1
                  · rw [hle_ha] at h2; cases h2
                have heq_p : pairPacket x' (h n₀) =
                    pairPacket (List.replicate x'.length true) (h x'.length) := by
                  rw [← hx_all, hxn]
                simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq, decide_eq_true_eq]
                refine ⟨by rw [← hxn]; exact hhn.1, by rw [heq_p]; exact hhn.2.1, ?_⟩
                rw [← hxn]; exact hlt_ah
              · simp [ha_ok]
            · simp [ha_len]
          · rw [show (x' != List.replicate x'.length true) = true from bne_iff_ne.mpr hx_all]; rfl
    · simp only [Bool.not_eq_false'] at hz
      rw [hpT]
      cases huz : unpackPairProof z with
      | none => simp [T, huz] at hz
      | some xa =>
          rcases xa with ⟨x', a⟩
          simp only [T, huz, decide_eq_true_eq] at hz
          rcases hz with ⟨hx_all, rfl⟩
          have hhn := hh x'.length
          have hp_ok : BinaryMachine.evaluate pOpt (pairPacket x' (h x'.length))
              (bmClock ctOpt ktOpt (pairPacket x' (h x'.length))) = some true := by
            rw [← hx_all] at hhn; exact hhn.2.1
          simp only [VT_fn, huz]
          have hx_bne : (x' != List.replicate x'.length true) = false := by
            rw [bne_eq_false_iff_eq]; exact hx_all
          rw [hx_bne,
            show ((h x'.length).length != cwOpt * (x'.length + 1) ^ kwOpt) = false by simp [hhn.1],
            show (BinaryMachine.evaluate pOpt (pairPacket x' (h x'.length))
              (bmClock ctOpt ktOpt (pairPacket x' (h x'.length))) != some true) = false by simp [hp_ok]]
          cases hdec : decide (b.length = cwOpt * (x'.length + 1) ^ kwOpt ∧
              BinaryMachine.evaluate pOpt (pairPacket x' b)
                (bmClock ctOpt ktOpt (pairPacket x' b)) = some true ∧
              wordLexLt (h x'.length) b = true) with
          | false => rfl
          | true =>
              exfalso
              simp only [decide_eq_true_eq] at hdec
              have hfb := hhn.2.2 b hdec.1 hdec.2.2
              rw [← hx_all] at hfb
              rw [hfb] at hdec
              cases hdec.2.1
  · refine ⟨[], by simp, fun z hzm => ⟨fun hz => ?_, fun hz b _ => ?_⟩⟩
    · simp only [Bool.not_eq_true'] at hz
      rw [hpT]
      cases huz : unpackPairProof z with
      | none => simp [VT_fn, huz]
      | some xa =>
          rcases xa with ⟨x', a⟩
          simp only [T, huz] at hz
          simp only [VT_fn, huz]
          by_cases hx_all : x' = List.replicate x'.length true
          · have hx_bne : (x' != List.replicate x'.length true) = false := by
              rw [bne_eq_false_iff_eq]; exact hx_all
            rw [hx_bne]
            by_cases ha_len : a.length = cwOpt * (x'.length + 1) ^ kwOpt
            · exfalso
              have hz_len : z.length = 2 * x'.length + cwOpt * (x'.length + 1) ^ kwOpt + 1 := by
                have heq := unpackPairProof_eq_pair' huz
                rw [heq, pairPacket_length, ha_len]
              exact hm ⟨x'.length, by rw [← hzm, hz_len]⟩
            · simp [ha_len]
          · rw [show (x' != List.replicate x'.length true) = true from bne_iff_ne.mpr hx_all]; rfl
    · simp only [Bool.not_eq_false'] at hz
      rw [hpT]
      cases huz : unpackPairProof z with
      | none => simp [T, huz] at hz
      | some xa =>
          rcases xa with ⟨x', a⟩
          simp only [T, huz, decide_eq_true_eq] at hz
          rcases hz with ⟨hx_all, rfl⟩
          exfalso
          have hz_len : z.length = 2 * x'.length + cwOpt * (x'.length + 1) ^ kwOpt + 1 := by
            have heq := unpackPairProof_eq_pair' huz
            rw [heq, pairPacket_length, (hh x'.length).1]
          exact hm ⟨x'.length, by rw [← hzm, hz_len]⟩

private def optP_qcontFn (cwOpt kwOpt : Nat) (qpkt : Word) : Bool :=
  match unpackPairProof qpkt with
  | none => false
  | some (pkt, p2) =>
      match unpackPairProof p2 with
      | none => false
      | some (ans, jw) =>
          match unpackPairProof pkt with
          | none => false
          | some (z, _) =>
              let len := cwOpt * (z.length + 1) ^ kwOpt
              decide (ans.length < len ∧ jw.length < 2 * z.length + len + 1)

private lemma optP_qcont_comp (cwOpt kwOpt : Nat) :
    ∃ p ct kt, ∀ x : Word,
      BinaryMachine.evaluate p x (bmClock ct kt x) = some (optP_qcontFn cwOpt kwOpt x) := by
  let rIn : Fin 30 := ⟨12, by omega⟩
  let rPkt : Fin 30 := ⟨13, by omega⟩
  let rP2 : Fin 30 := ⟨14, by omega⟩
  let rAns : Fin 30 := ⟨15, by omega⟩
  let rJ : Fin 30 := ⟨16, by omega⟩
  let rZ : Fin 30 := ⟨17, by omega⟩
  let rI : Fin 30 := ⟨18, by omega⟩
  let rLen : Fin 30 := ⟨19, by omega⟩
  let rBa : Fin 30 := ⟨20, by omega⟩
  let rPw : Fin 30 := ⟨21, by omega⟩
  let rS1 : Fin 30 := ⟨22, by omega⟩
  let rS2 : Fin 30 := ⟨23, by omega⟩
  let rU : Fin 30 := ⟨24, by omega⟩
  let rScr : Fin 30 := ⟨25, by omega⟩
  let rCnt : Fin 30 := ⟨26, by omega⟩
  let qcontFn := optP_qcontFn cwOpt kwOpt
  let B_qcont : StackBlock 30 2 :=
    sbSeq2 (sbUnpackPairTotal 30 rIn rPkt rP2 rScr)
      (sbSeq2 (sbUnpackPairTotal 30 rP2 rAns rJ rScr)
        (sbSeq2 (sbUnpackPairTotal 30 rPkt rZ rI rScr)
          (sbSeq1 (sbClear 30 rI)
            (sbSeq1 (sbPolyP 30 cwOpt kwOpt 1 rZ rLen rBa rPw rS1 rS2)
              (sbSeq1 (sbCopyWord 30 rLen rU rScr)
                (sbSeq1 (sbCopyWord 30 rAns rCnt rScr)
                  (sbSeq1 (.push rCnt true)
                    (sbSeq2 (sbUnaryLeClean 30 rCnt rLen rScr)
                      (sbSeq1 (sbPushLenZeros 30 rZ rU rScr)
                        (sbSeq1 (sbPushLenZeros 30 rZ rU rScr)
                          (sbSeq1 (.push rU true)
                            (sbSeq1 (.push rJ true)
                              (sbSeq2 (sbUnaryLeClean 30 rJ rU rScr) (sbRet 1) (sbRet 0))))))
                      (sbRet 0)))))))
          (sbRet 0))
        (sbRet 0))
      (sbRet 0)
  obtain ⟨CP1, DP1, hP1⟩ := sb_polyP_poly (k := 30) cwOpt kwOpt 1 (by omega)
    (rX := rZ) (rOut := rLen) (rBase := rBa) (rPow := rPw) (rScr1 := rS1) (rScr2 := rS2)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  let degL := max kwOpt 1
  let cL := cwOpt + 4
  let Dtot := max DP1 (max degL 1)
  let Ctot := CP1 + 40 * cL + 180
  refine sbCompileDecider 15 B_qcont qcontFn Ctot Dtot (fun qpkt => ?_)
  let M := qpkt.length + 2
  have hM1 : 1 ≤ M := by dsimp [M]; omega
  have hM_one : 1 ≤ M ^ Dtot := Nat.one_le_pow _ _ hM1
  have hM_lin : M ≤ M ^ Dtot := by
    have : 1 ≤ Dtot := by dsimp [Dtot]; omega
    simpa using Nat.pow_le_pow_right hM1 this
  let init : SBState 30 := fun r => if r.val = 12 then qpkt else []
  have h12 : init rIn = qpkt := by simp [init, rIn]
  have hne : ∀ r : Fin 30, r.val ≠ 12 → init r = [] := fun r h1 => by dsimp [init]; simp [h1]
  obtain ⟨st1, eu1, hsome1, _⟩ := sb_unpackPairTotal (k := 30) (pkt := rIn) (rU := rPkt)
    (rV := rP2) (rScr := rScr) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) init (hne _ (by decide)) (hne _ (by decide)) (hne _ (by decide))
  rw [h12] at eu1 hsome1
  cases hu1 : unpackPairProof qpkt with
  | none =>
      rw [hu1] at eu1
      have hfn : qcontFn qpkt = false := by dsimp only [qcontFn, optP_qcontFn]; rw [hu1]
      rw [hfn]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hcost : 20 * qpkt.length + 30 + 1 ≤ Ctot * M ^ Dtot := by
        have : 20 * qpkt.length + 31 ≤ 120 * M := by dsimp [M]; omega
        have h120 : 120 * M ^ Dtot ≤ Ctot * M ^ Dtot := Nat.mul_le_mul_right _ (by dsimp [Ctot]; omega)
        nlinarith only [this, hM_lin, h120]
      exact ⟨st1, sb_weaken (sb_seq2_1 eu1 (sb_ret 0 st1)) hcost⟩
  | some pp =>
      rcases pp with ⟨pkt, p2⟩
      have hpp_le : pkt.length + p2.length ≤ qpkt.length := unpackPairProof_len_le' hu1
      have hst1 := hsome1 pkt p2 hu1; subst hst1
      let s1 := sbUpd (sbUpd (sbUpd init rIn []) rPkt pkt) rP2 p2
      have hs1_pkt : s1 rPkt = pkt := by dsimp [s1]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_self]
      have hs1_p2 : s1 rP2 = p2 := by dsimp [s1]; rw [sbUpd_self]
      have hs1_zero : ∀ r : Fin 30, r ≠ rPkt → r ≠ rP2 → s1 r = [] := fun r hpk hp2 => by
        dsimp [s1]; rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne hp2), sbUpd_val_ne _ _ (Fin.val_ne_of_ne hpk)]
        by_cases h12' : r = rIn
        · rw [h12', sbUpd_self]
        · rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne h12')]; exact hne r (Fin.val_ne_of_ne h12')
      rw [hu1] at eu1; dsimp only at eu1
      obtain ⟨st2, eu2, hsome2, _⟩ := sb_unpackPairTotal (k := 30) (pkt := rP2) (rU := rAns)
        (rV := rJ) (rScr := rScr) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) s1 (hs1_zero _ (by decide) (by decide)) (hs1_zero _ (by decide) (by decide))
        (hs1_zero _ (by decide) (by decide))
      rw [hs1_p2] at eu2 hsome2
      cases hu2 : unpackPairProof p2 with
      | none =>
          rw [hu2] at eu2
          have hfn : qcontFn qpkt = false := by dsimp only [qcontFn, optP_qcontFn]; rw [hu1]; dsimp only; rw [hu2]
          rw [hfn]; simp only [Bool.false_eq_true, ↓reduceIte]
          have hcost : 20 * qpkt.length + 30 + (20 * p2.length + 30 + 1) ≤ Ctot * M ^ Dtot := by
            have : 20 * qpkt.length + 20 * p2.length + 61 ≤ 120 * M := by dsimp [M]; omega
            have h120 : 120 * M ^ Dtot ≤ Ctot * M ^ Dtot := Nat.mul_le_mul_right _ (by dsimp [Ctot]; omega)
            nlinarith only [this, hM_lin, h120]
          exact ⟨st2, sb_weaken (sb_seq2_0 eu1 (sb_seq2_1 eu2 (sb_ret 0 st2))) hcost⟩
      | some aj =>
          rcases aj with ⟨ans, jw⟩
          have haj_le : ans.length + jw.length ≤ p2.length := unpackPairProof_len_le' hu2
          have hst2 := hsome2 ans jw hu2; subst hst2
          let s2 := sbUpd (sbUpd (sbUpd s1 rP2 []) rAns ans) rJ jw
          have hs2_pkt : s2 rPkt = pkt := by
            dsimp [s2]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
              sbUpd_val_ne _ _ (by decide), hs1_pkt]
          have hs2_ans : s2 rAns = ans := by dsimp [s2]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_self]
          have hs2_j : s2 rJ = jw := by dsimp [s2]; rw [sbUpd_self]
          have hs2_zero : ∀ r : Fin 30, r ≠ rPkt → r ≠ rAns → r ≠ rJ → s2 r = [] := fun r hpk ha hj => by
            dsimp [s2]; rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne hj), sbUpd_val_ne _ _ (Fin.val_ne_of_ne ha)]
            by_cases h14' : r = rP2
            · rw [h14', sbUpd_self]
            · rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne h14')]; exact hs1_zero r hpk h14'
          rw [hu2] at eu2; dsimp only at eu2
          obtain ⟨st3, eu3, hsome3, _⟩ := sb_unpackPairTotal (k := 30) (pkt := rPkt) (rU := rZ)
            (rV := rI) (rScr := rScr) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) s2 (hs2_zero _ (by decide) (by decide) (by decide))
            (hs2_zero _ (by decide) (by decide) (by decide))
            (hs2_zero _ (by decide) (by decide) (by decide))
          rw [hs2_pkt] at eu3 hsome3
          cases hu3 : unpackPairProof pkt with
          | none =>
              rw [hu3] at eu3
              have hfn : qcontFn qpkt = false := by
                dsimp only [qcontFn, optP_qcontFn]; rw [hu1]; dsimp only; rw [hu2]; dsimp only; rw [hu3]
              rw [hfn]; simp only [Bool.false_eq_true, ↓reduceIte]
              have hcost : 20 * qpkt.length + 30 + (20 * p2.length + 30 + (20 * pkt.length + 30 + 1)) ≤
                  Ctot * M ^ Dtot := by
                have : 20 * qpkt.length + 20 * p2.length + 20 * pkt.length + 91 ≤ 120 * M := by dsimp [M]; omega
                have h120 : 120 * M ^ Dtot ≤ Ctot * M ^ Dtot := Nat.mul_le_mul_right _ (by dsimp [Ctot]; omega)
                nlinarith only [this, hM_lin, h120]
              exact ⟨st3, sb_weaken (sb_seq2_0 eu1 (sb_seq2_0 eu2 (sb_seq2_1 eu3 (sb_ret 0 st3)))) hcost⟩
          | some zi =>
              rcases zi with ⟨z, ix⟩
              have hzi_le : z.length + ix.length ≤ pkt.length := unpackPairProof_len_le' hu3
              have hst3 := hsome3 z ix hu3; subst hst3
              let s3 := sbUpd (sbUpd (sbUpd s2 rPkt []) rZ z) rI ix
              have hs3_z : s3 rZ = z := by dsimp [s3]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_self]
              have hs3_i : s3 rI = ix := by dsimp [s3]; rw [sbUpd_self]
              have hs3_ans : s3 rAns = ans := by
                dsimp [s3]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
                  sbUpd_val_ne _ _ (by decide), hs2_ans]
              have hs3_j : s3 rJ = jw := by
                dsimp [s3]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
                  sbUpd_val_ne _ _ (by decide), hs2_j]
              have hs3_zero : ∀ r : Fin 30, r ≠ rZ → r ≠ rI → r ≠ rAns → r ≠ rJ → s3 r = [] :=
                fun r hz hi ha hj => by
                  dsimp [s3]; rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne hi), sbUpd_val_ne _ _ (Fin.val_ne_of_ne hz)]
                  by_cases h13' : r = rPkt
                  · rw [h13', sbUpd_self]
                  · rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne h13')]; exact hs2_zero r h13' ha hj
              rw [hu3] at eu3; dsimp only at eu3
              have eclI := sb_clear rI s3
              rw [hs3_i] at eclI
              let s4 := sbUpd s3 rI []
              have ep := hP1 s4
                (by
                  dsimp [s4]; rw [sbUpd_val_ne _ _ (by decide)]
                  exact hs3_zero _ (by decide) (by decide) (by decide) (by decide))
                (by
                  dsimp [s4]; rw [sbUpd_val_ne _ _ (by decide)]
                  exact hs3_zero _ (by decide) (by decide) (by decide) (by decide))
                (by
                  dsimp [s4]; rw [sbUpd_val_ne _ _ (by decide)]
                  exact hs3_zero _ (by decide) (by decide) (by decide) (by decide))
                (by
                  dsimp [s4]; rw [sbUpd_val_ne _ _ (by decide)]
                  exact hs3_zero _ (by decide) (by decide) (by decide) (by decide))
                (by
                  dsimp [s4]; rw [sbUpd_val_ne _ _ (by decide)]
                  exact hs3_zero _ (by decide) (by decide) (by decide) (by decide))
              have hs4_z : s4 rZ = z := by dsimp [s4]; rw [sbUpd_val_ne _ _ (by decide), hs3_z]
              rw [hs4_z] at ep
              let len := cwOpt * (z.length + 1) ^ kwOpt
              let s5 := sbUpd s4 rLen (List.replicate len true)
              have ecpL := sb_copyWord (by decide : rLen ≠ rU) (by decide : rLen ≠ rScr)
                (by decide : rU ≠ rScr) s5 (by
                  dsimp [s5, s4]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide)]
                  exact hs3_zero _ (by decide) (by decide) (by decide) (by decide))
              have hs5_len : s5 rLen = List.replicate len true := by dsimp [s5]; rw [sbUpd_self]
              have hs5_u : s5 rU = [] := by
                dsimp [s5, s4]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide)]
                exact hs3_zero _ (by decide) (by decide) (by decide) (by decide)
              rw [hs5_len, hs5_u, List.append_nil, List.length_replicate] at ecpL
              let s6 := sbUpd s5 rU (List.replicate len true)
              have ecpA := sb_copyWord (by decide : rAns ≠ rCnt) (by decide : rAns ≠ rScr)
                (by decide : rCnt ≠ rScr) s6 (by
                  dsimp [s6, s5, s4]
                  rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
                    sbUpd_val_ne _ _ (by decide)]
                  exact hs3_zero _ (by decide) (by decide) (by decide) (by decide))
              have hs6_ans : s6 rAns = ans := by
                dsimp [s6, s5, s4]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
                  sbUpd_val_ne _ _ (by decide), hs3_ans]
              have hs6_cnt : s6 rCnt = [] := by
                dsimp [s6, s5, s4]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
                  sbUpd_val_ne _ _ (by decide)]
                exact hs3_zero _ (by decide) (by decide) (by decide) (by decide)
              rw [hs6_ans, hs6_cnt, List.append_nil] at ecpA
              let s7 := sbUpd s6 rCnt ans
              have epCnt := sb_push rCnt true s7
              let s8 := sbUpd s7 rCnt (true :: ans)
              have hs8_eq : sbUpd s7 rCnt (true :: s7 rCnt) = s8 := by simp [s8, s7]
              rw [hs8_eq] at epCnt
              have e_le1 := sb_unaryLeClean (k := 30) (rA := rCnt) (rB := rLen) (rScr := rScr)
                (by decide) (by decide) (by decide) s8 (by
                  dsimp [s8, s7, s6, s5, s4]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
                    sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide)]
                  exact hs3_zero _ (by decide) (by decide) (by decide) (by decide))
              have hs8_cnt : (s8 rCnt).length = ans.length + 1 := by dsimp [s8]; rw [sbUpd_self, List.length_cons]
              have hs8_len : (s8 rLen).length = len := by
                dsimp [s8, s7, s6]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
                  sbUpd_val_ne _ _ (by decide), hs5_len, List.length_replicate]
              rw [hs8_cnt, hs8_len] at e_le1
              let s9 := sbUpd (sbUpd s8 rCnt []) rLen []
              have hlen_bd : len ≤ cwOpt * M ^ Dtot := by
                have h1 := Nat.pow_le_pow_left (by dsimp [M]; omega : z.length + 1 ≤ M) kwOpt
                have h2 := Nat.pow_le_pow_right hM1 (by dsimp [Dtot, degL]; omega : kwOpt ≤ Dtot)
                exact Nat.mul_le_mul_left cwOpt (le_trans h1 h2)
              have hcP1_bd : CP1 * (z.length + 1) ^ DP1 ≤ CP1 * M ^ Dtot :=
                Nat.mul_le_mul_left CP1 (le_trans (Nat.pow_le_pow_left (by dsimp [M]; omega) DP1)
                  (Nat.pow_le_pow_right hM1 (by dsimp [Dtot]; omega)))
              have hM_lin2 : 20 * qpkt.length + 30 + (20 * p2.length + 30 + (20 * pkt.length + 30 +
                  (2 * ix.length + 2 + (7 * len + 7 + (7 * ans.length + 7 + 1 +
                  (6 * (ans.length + 1) + 4 * len + 14 +
                  (7 * z.length + 7 + (7 * z.length + 7 + 1 + 1 + (6 * (jw.length + 1) +
                  4 * (2 * z.length + len + 1) + 15))))))))) ≤ (40 * cL + 180) * M ^ Dtot := by
                have hsum_step : 20 * qpkt.length + 30 + (20 * p2.length + 30 + (20 * pkt.length + 30 +
                    (2 * ix.length + 2 + (7 * len + 7 + (7 * ans.length + 7 + 1 +
                    (6 * (ans.length + 1) + 4 * len + 14 +
                    (7 * z.length + 7 + (7 * z.length + 7 + 1 + 1 + (6 * (jw.length + 1) +
                    4 * (2 * z.length + len + 1) + 15))))))))) ≤
                    20 * qpkt.length + 20 * p2.length + 20 * pkt.length + 13 * ans.length +
                    6 * jw.length + 22 * z.length + 2 * ix.length + 15 * len + 175 := by omega
                have hlin1 : 20 * qpkt.length + 20 * p2.length + 20 * pkt.length + 13 * ans.length +
                    6 * jw.length + 22 * z.length + 2 * ix.length + 175 ≤ 180 * M ^ Dtot := by
                  have : 20 * qpkt.length + 20 * p2.length + 20 * pkt.length + 13 * ans.length +
                      6 * jw.length + 22 * z.length + 2 * ix.length + 175 ≤ 180 * M := by dsimp [M]; omega
                  nlinarith only [this, hM_lin]
                have hlen15 : 15 * len ≤ 40 * cL * M ^ Dtot := by
                  have hcw : cwOpt ≤ cL := by dsimp [cL]; omega
                  have h15 : 15 * cwOpt ≤ 40 * cL := by omega
                  calc 15 * len ≤ 15 * (cwOpt * M ^ Dtot) := Nat.mul_le_mul_left 15 hlen_bd
                    _ = (15 * cwOpt) * M ^ Dtot := by ring
                    _ ≤ (40 * cL) * M ^ Dtot := Nat.mul_le_mul_right _ h15
                    _ = 40 * cL * M ^ Dtot := by ring
                linarith only [hsum_step, hlin1, hlen15]
              have hsum_all : CP1 * M ^ Dtot + (40 * cL + 180) * M ^ Dtot = Ctot * M ^ Dtot := by
                dsimp [Ctot]; ring
              dsimp only [M] at hcP1_bd hM_lin2 hsum_all
              by_cases hlt_a : ans.length + 1 ≤ len
              · simp only [hlt_a, ↓reduceIte] at e_le1
                have ez1 := sb_pushLenZeros (k := 30) (src := rZ) (dst := rU) (scr := rScr)
                  (by decide) (by decide) (by decide) s9 (by
                    dsimp [s9, s8, s7, s6, s5, s4]
                    rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
                      sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
                      sbUpd_val_ne _ _ (by decide)]
                    exact hs3_zero _ (by decide) (by decide) (by decide) (by decide))
                have hs9_z : s9 rZ = z := by
                  dsimp [s9, s8, s7, s6, s5, s4]
                  rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
                    sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
                    sbUpd_val_ne _ _ (by decide), hs3_z]
                have hs9_u : s9 rU = List.replicate len true := by
                  dsimp [s9, s8, s7, s6]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
                    sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), sbUpd_self]
                rw [hs9_z] at ez1
                let s10 := sbUpd s9 rU (List.replicate z.length false ++ s9 rU)
                have ez2 := sb_pushLenZeros (k := 30) (src := rZ) (dst := rU) (scr := rScr)
                  (by decide) (by decide) (by decide) s10 (by
                    dsimp [s10, s9, s8, s7, s6, s5, s4]
                    rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
                      sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
                      sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide)]
                    exact hs3_zero _ (by decide) (by decide) (by decide) (by decide))
                have hs10_z : s10 rZ = z := by dsimp [s10]; rw [sbUpd_val_ne _ _ (by decide), hs9_z]
                rw [hs10_z] at ez2
                let s11 := sbUpd s10 rU (List.replicate z.length false ++ s10 rU)
                have epU := sb_push rU true s11
                let s12 := sbUpd s11 rU (true :: s11 rU)
                have epJ := sb_push rJ true s12
                let s13 := sbUpd s12 rJ (true :: s12 rJ)
                have e_le2 := sb_unaryLeClean (k := 30) (rA := rJ) (rB := rU) (rScr := rScr)
                  (by decide) (by decide) (by decide) s13 (by
                    dsimp [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4]
                    rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
                      sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
                      sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
                      sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide)]
                    exact hs3_zero _ (by decide) (by decide) (by decide) (by decide))
                have hs13_j : (s13 rJ).length = jw.length + 1 := by
                  dsimp [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4]
                  rw [sbUpd_self, sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
                    sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
                    sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
                    sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), hs3_j, List.length_cons]
                have hs13_u : (s13 rU).length = 2 * z.length + len + 1 := by
                  dsimp [s13, s12, s11, s10]
                  rw [sbUpd_val_ne _ _ (by decide), sbUpd_self, List.length_cons, sbUpd_self,
                    List.length_append, List.length_replicate, sbUpd_self,
                    List.length_append, List.length_replicate, hs9_u, List.length_replicate]
                  omega
                rw [hs13_j, hs13_u] at e_le2
                have hqfn : qcontFn qpkt = decide (ans.length < len ∧ jw.length < 2 * z.length + len + 1) := by
                  dsimp only [qcontFn, optP_qcontFn]; rw [hu1]; dsimp only; rw [hu2]; dsimp only; rw [hu3]
                rw [hqfn]
                by_cases hlt_j : jw.length + 1 ≤ 2 * z.length + len + 1
                · simp only [hlt_j, ↓reduceIte] at e_le2
                  have hfn : decide (ans.length < len ∧ jw.length < 2 * z.length + len + 1) = true :=
                    decide_eq_true ⟨by omega, by omega⟩
                  rw [hfn]; simp only [↓reduceIte]
                  exact ⟨_, sb_weaken (sb_seq2_0 eu1 (sb_seq2_0 eu2 (sb_seq2_0 eu3 (sb_seq1 eclI
                    (sb_seq1 ep (sb_seq1 ecpL (sb_seq1 ecpA (sb_seq1 epCnt (sb_seq2_0 e_le1
                      (sb_seq1 ez1 (sb_seq1 ez2 (sb_seq1 epU (sb_seq1 epJ
                        (sb_seq2_0 e_le2 (sb_ret 1 _)))))))))))))))
                    (by linarith only [hcP1_bd, hM_lin2, hsum_all])⟩
                · simp only [hlt_j, ↓reduceIte] at e_le2
                  have hfn : decide (ans.length < len ∧ jw.length < 2 * z.length + len + 1) = false :=
                    decide_eq_false (by omega)
                  rw [hfn]; simp only [Bool.false_eq_true, ↓reduceIte]
                  exact ⟨_, sb_weaken (sb_seq2_0 eu1 (sb_seq2_0 eu2 (sb_seq2_0 eu3 (sb_seq1 eclI
                    (sb_seq1 ep (sb_seq1 ecpL (sb_seq1 ecpA (sb_seq1 epCnt (sb_seq2_0 e_le1
                      (sb_seq1 ez1 (sb_seq1 ez2 (sb_seq1 epU (sb_seq1 epJ
                        (sb_seq2_1 e_le2 (sb_ret 0 _)))))))))))))))
                    (by linarith only [hcP1_bd, hM_lin2, hsum_all])⟩
              · simp only [hlt_a, ↓reduceIte] at e_le1
                have hqfn : qcontFn qpkt = decide (ans.length < len ∧ jw.length < 2 * z.length + len + 1) := by
                  dsimp only [qcontFn, optP_qcontFn]; rw [hu1]; dsimp only; rw [hu2]; dsimp only; rw [hu3]
                rw [hqfn]
                have hfn : decide (ans.length < len ∧ jw.length < 2 * z.length + len + 1) = false :=
                  decide_eq_false (by omega)
                rw [hfn]; simp only [Bool.false_eq_true, ↓reduceIte]
                have h0 : 0 ≤ 7 * z.length + 7 + (7 * z.length + 7 + 1 + 1 +
                    (6 * (jw.length + 1) + 4 * (2 * z.length + len + 1) + 14)) := Nat.zero_le _
                exact ⟨_, sb_weaken (sb_seq2_0 eu1 (sb_seq2_0 eu2 (sb_seq2_0 eu3 (sb_seq1 eclI
                  (sb_seq1 ep (sb_seq1 ecpL (sb_seq1 ecpA (sb_seq1 epCnt
                    (sb_seq2_1 e_le1 (sb_ret 0 _))))))))))
                  (by linarith only [hcP1_bd, hM_lin2, hsum_all, h0])⟩
private def optP_qbitFn (cwOpt kwOpt : Nat) (qpkt : Word) : Bool :=
  match unpackPairProof qpkt with
  | none => false
  | some (pkt, p2) =>
      match unpackPairProof p2 with
      | none => false
      | some (ans, jw) =>
          match unpackPairProof pkt with
          | none => false
          | some (z, _) =>
              let len := cwOpt * (z.length + 1) ^ kwOpt
              if ans.length < len then
                let u := ans ++ [true] ++ List.replicate (len - (ans.length + 1)) false
                (pairPacket z u).getD jw.length false
              else false

private lemma optP_qbit_comp (cwOpt kwOpt : Nat) :
    ∃ p ct kt, ∀ x : Word,
      BinaryMachine.evaluate p x (bmClock ct kt x) = some (optP_qbitFn cwOpt kwOpt x) := by
  let rIn : Fin 30 := ⟨12, by omega⟩
  let rPkt : Fin 30 := ⟨13, by omega⟩
  let rP2 : Fin 30 := ⟨14, by omega⟩
  let rAns : Fin 30 := ⟨15, by omega⟩
  let rJ : Fin 30 := ⟨16, by omega⟩
  let rZ : Fin 30 := ⟨17, by omega⟩
  let rI : Fin 30 := ⟨18, by omega⟩
  let rLen : Fin 30 := ⟨19, by omega⟩
  let rBa : Fin 30 := ⟨20, by omega⟩
  let rPw : Fin 30 := ⟨21, by omega⟩
  let rS1 : Fin 30 := ⟨22, by omega⟩
  let rS2 : Fin 30 := ⟨23, by omega⟩
  let rU : Fin 30 := ⟨24, by omega⟩
  let rScr : Fin 30 := ⟨25, by omega⟩
  let rCnt : Fin 30 := ⟨26, by omega⟩
  let rTmp : Fin 30 := ⟨27, by omega⟩
  let rOut : Fin 30 := ⟨28, by omega⟩
  let qbitFn := optP_qbitFn cwOpt kwOpt
  let B_qbit : StackBlock 30 2 :=
    sbSeq2 (sbUnpackPairTotal 30 rIn rPkt rP2 rScr)
      (sbSeq2 (sbUnpackPairTotal 30 rP2 rAns rJ rScr)
        (sbSeq2 (sbUnpackPairTotal 30 rPkt rZ rI rScr)
          (sbSeq1 (sbClear 30 rI)
            (sbSeq1 (sbPolyP 30 cwOpt kwOpt 1 rZ rLen rBa rPw rS1 rS2)
              (sbSeq1 (sbCopyWord 30 rAns rCnt rScr)
                (sbSeq1 (.push rCnt true)
                  (sbSeq2 (sbDropBits 30 rCnt rLen rScr)
                    (sbSeq1 (sbPushLenZeros 30 rLen rU rScr)
                      (sbSeq1 (.push rU true)
                        (sbSeq1 (sbRevInto 30 rAns rTmp)
                          (sbSeq1 (sbRevInto 30 rTmp rU)
                            (sbSeq1 (sbPackPair 30 rZ rU rOut rScr)
                              (sbGetBit 30 rJ rOut rScr))))))
                    (sbRet 0))))))
          (sbRet 0))
        (sbRet 0))
      (sbRet 0)
  obtain ⟨CP1, DP1, hP1⟩ := sb_polyP_poly (k := 30) cwOpt kwOpt 1 (by omega)
    (rX := rZ) (rOut := rLen) (rBase := rBa) (rPow := rPw) (rScr1 := rS1) (rScr2 := rS2)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  let degL := max kwOpt 1
  let cL := cwOpt + 4
  let Dtot := max DP1 (max degL 1)
  let Ctot := CP1 + 40 * cL + 180
  refine sbCompileDecider 15 B_qbit qbitFn Ctot Dtot (fun qpkt => ?_)
  let M := qpkt.length + 2
  have hM1 : 1 ≤ M := by dsimp [M]; omega
  have hM_lin : M ≤ M ^ Dtot := by
    have : 1 ≤ Dtot := by dsimp [Dtot]; omega
    simpa using Nat.pow_le_pow_right hM1 this
  let init : SBState 30 := fun r => if r.val = 12 then qpkt else []
  have h12 : init rIn = qpkt := by simp [init, rIn]
  have hne : ∀ r : Fin 30, r.val ≠ 12 → init r = [] := fun r h1 => by dsimp [init]; simp [h1]
  obtain ⟨st1, eu1, hsome1, _⟩ := sb_unpackPairTotal (k := 30) (pkt := rIn) (rU := rPkt)
    (rV := rP2) (rScr := rScr) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) init (hne _ (by decide)) (hne _ (by decide)) (hne _ (by decide))
  rw [h12] at eu1 hsome1
  cases hu1 : unpackPairProof qpkt with
  | none =>
      rw [hu1] at eu1
      have hfn : qbitFn qpkt = false := by dsimp only [qbitFn, optP_qbitFn]; rw [hu1]
      rw [hfn]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hcost : 20 * qpkt.length + 30 + 1 ≤ Ctot * M ^ Dtot := by
        have : 20 * qpkt.length + 31 ≤ 120 * M := by dsimp [M]; omega
        have h120 : 120 * M ^ Dtot ≤ Ctot * M ^ Dtot := Nat.mul_le_mul_right _ (by dsimp [Ctot]; omega)
        nlinarith only [this, hM_lin, h120]
      exact ⟨st1, sb_weaken (sb_seq2_1 eu1 (sb_ret 0 st1)) hcost⟩
  | some pp =>
      rcases pp with ⟨pkt, p2⟩
      have hpp_le : pkt.length + p2.length ≤ qpkt.length := unpackPairProof_len_le' hu1
      have hst1 := hsome1 pkt p2 hu1; subst hst1
      let s1 := sbUpd (sbUpd (sbUpd init rIn []) rPkt pkt) rP2 p2
      have hs1_pkt : s1 rPkt = pkt := by dsimp [s1]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_self]
      have hs1_p2 : s1 rP2 = p2 := by dsimp [s1]; rw [sbUpd_self]
      have hs1_zero : ∀ r : Fin 30, r ≠ rPkt → r ≠ rP2 → s1 r = [] := fun r hpk hp2 => by
        dsimp [s1]; rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne hp2), sbUpd_val_ne _ _ (Fin.val_ne_of_ne hpk)]
        by_cases h12' : r = rIn
        · rw [h12', sbUpd_self]
        · rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne h12')]; exact hne r (Fin.val_ne_of_ne h12')
      rw [hu1] at eu1; dsimp only at eu1
      obtain ⟨st2, eu2, hsome2, _⟩ := sb_unpackPairTotal (k := 30) (pkt := rP2) (rU := rAns)
        (rV := rJ) (rScr := rScr) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) s1 (hs1_zero _ (by decide) (by decide)) (hs1_zero _ (by decide) (by decide))
        (hs1_zero _ (by decide) (by decide))
      rw [hs1_p2] at eu2 hsome2
      cases hu2 : unpackPairProof p2 with
      | none =>
          rw [hu2] at eu2
          have hfn : qbitFn qpkt = false := by dsimp only [qbitFn, optP_qbitFn]; rw [hu1]; dsimp only; rw [hu2]
          rw [hfn]; simp only [Bool.false_eq_true, ↓reduceIte]
          have hcost : 20 * qpkt.length + 30 + (20 * p2.length + 30 + 1) ≤ Ctot * M ^ Dtot := by
            have : 20 * qpkt.length + 20 * p2.length + 61 ≤ 120 * M := by dsimp [M]; omega
            have h120 : 120 * M ^ Dtot ≤ Ctot * M ^ Dtot := Nat.mul_le_mul_right _ (by dsimp [Ctot]; omega)
            nlinarith only [this, hM_lin, h120]
          exact ⟨st2, sb_weaken (sb_seq2_0 eu1 (sb_seq2_1 eu2 (sb_ret 0 st2))) hcost⟩
      | some aj =>
          rcases aj with ⟨ans, jw⟩
          have haj_le : ans.length + jw.length ≤ p2.length := unpackPairProof_len_le' hu2
          have hst2 := hsome2 ans jw hu2; subst hst2
          let s2 := sbUpd (sbUpd (sbUpd s1 rP2 []) rAns ans) rJ jw
          have hs2_pkt : s2 rPkt = pkt := by
            dsimp [s2]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
              sbUpd_val_ne _ _ (by decide), hs1_pkt]
          have hs2_ans : s2 rAns = ans := by dsimp [s2]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_self]
          have hs2_j : s2 rJ = jw := by dsimp [s2]; rw [sbUpd_self]
          have hs2_zero : ∀ r : Fin 30, r ≠ rPkt → r ≠ rAns → r ≠ rJ → s2 r = [] := fun r hpk ha hj => by
            dsimp [s2]; rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne hj), sbUpd_val_ne _ _ (Fin.val_ne_of_ne ha)]
            by_cases h14' : r = rP2
            · rw [h14', sbUpd_self]
            · rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne h14')]; exact hs1_zero r hpk h14'
          rw [hu2] at eu2; dsimp only at eu2
          obtain ⟨st3, eu3, hsome3, _⟩ := sb_unpackPairTotal (k := 30) (pkt := rPkt) (rU := rZ)
            (rV := rI) (rScr := rScr) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) s2 (hs2_zero _ (by decide) (by decide) (by decide))
            (hs2_zero _ (by decide) (by decide) (by decide))
            (hs2_zero _ (by decide) (by decide) (by decide))
          rw [hs2_pkt] at eu3 hsome3
          cases hu3 : unpackPairProof pkt with
          | none =>
              rw [hu3] at eu3
              have hfn : qbitFn qpkt = false := by
                dsimp only [qbitFn, optP_qbitFn]; rw [hu1]; dsimp only; rw [hu2]; dsimp only; rw [hu3]
              rw [hfn]; simp only [Bool.false_eq_true, ↓reduceIte]
              have hcost : 20 * qpkt.length + 30 + (20 * p2.length + 30 + (20 * pkt.length + 30 + 1)) ≤
                  Ctot * M ^ Dtot := by
                have : 20 * qpkt.length + 20 * p2.length + 20 * pkt.length + 91 ≤ 120 * M := by dsimp [M]; omega
                have h120 : 120 * M ^ Dtot ≤ Ctot * M ^ Dtot := Nat.mul_le_mul_right _ (by dsimp [Ctot]; omega)
                nlinarith only [this, hM_lin, h120]
              exact ⟨st3, sb_weaken (sb_seq2_0 eu1 (sb_seq2_0 eu2 (sb_seq2_1 eu3 (sb_ret 0 st3)))) hcost⟩
          | some zi =>
              rcases zi with ⟨z, ix⟩
              have hzi_le : z.length + ix.length ≤ pkt.length := unpackPairProof_len_le' hu3
              have hst3 := hsome3 z ix hu3; subst hst3
              let s3 := sbUpd (sbUpd (sbUpd s2 rPkt []) rZ z) rI ix
              have hs3_z : s3 rZ = z := by dsimp [s3]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_self]
              have hs3_i : s3 rI = ix := by dsimp [s3]; rw [sbUpd_self]
              have hs3_ans : s3 rAns = ans := by
                dsimp [s3]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
                  sbUpd_val_ne _ _ (by decide), hs2_ans]
              have hs3_j : s3 rJ = jw := by
                dsimp [s3]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
                  sbUpd_val_ne _ _ (by decide), hs2_j]
              have hs3_zero : ∀ r : Fin 30, r ≠ rZ → r ≠ rI → r ≠ rAns → r ≠ rJ → s3 r = [] :=
                fun r hz hi ha hj => by
                  dsimp [s3]; rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne hi), sbUpd_val_ne _ _ (Fin.val_ne_of_ne hz)]
                  by_cases h13' : r = rPkt
                  · rw [h13', sbUpd_self]
                  · rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne h13')]; exact hs2_zero r h13' ha hj
              rw [hu3] at eu3; dsimp only at eu3
              have eclI := sb_clear rI s3
              rw [hs3_i] at eclI
              let s4 := sbUpd s3 rI []
              have ep := hP1 s4
                (by
                  dsimp [s4]; rw [sbUpd_val_ne _ _ (by decide)]
                  exact hs3_zero _ (by decide) (by decide) (by decide) (by decide))
                (by
                  dsimp [s4]; rw [sbUpd_val_ne _ _ (by decide)]
                  exact hs3_zero _ (by decide) (by decide) (by decide) (by decide))
                (by
                  dsimp [s4]; rw [sbUpd_val_ne _ _ (by decide)]
                  exact hs3_zero _ (by decide) (by decide) (by decide) (by decide))
                (by
                  dsimp [s4]; rw [sbUpd_val_ne _ _ (by decide)]
                  exact hs3_zero _ (by decide) (by decide) (by decide) (by decide))
                (by
                  dsimp [s4]; rw [sbUpd_val_ne _ _ (by decide)]
                  exact hs3_zero _ (by decide) (by decide) (by decide) (by decide))
              have hs4_z : s4 rZ = z := by dsimp [s4]; rw [sbUpd_val_ne _ _ (by decide), hs3_z]
              rw [hs4_z] at ep
              let len := cwOpt * (z.length + 1) ^ kwOpt
              let s5 := sbUpd s4 rLen (List.replicate len true)
              have ecpA := sb_copyWord (by decide : rAns ≠ rCnt) (by decide : rAns ≠ rScr)
                (by decide : rCnt ≠ rScr) s5 (by
                  dsimp [s5, s4]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide)]
                  exact hs3_zero _ (by decide) (by decide) (by decide) (by decide))
              have hs5_ans : s5 rAns = ans := by
                dsimp [s5, s4]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), hs3_ans]
              have hs5_cnt : s5 rCnt = [] := by
                dsimp [s5, s4]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide)]
                exact hs3_zero _ (by decide) (by decide) (by decide) (by decide)
              rw [hs5_ans, hs5_cnt, List.append_nil] at ecpA
              let s6 := sbUpd s5 rCnt ans
              have epCnt := sb_push rCnt true s6
              let s7 := sbUpd s6 rCnt (true :: ans)
              have hs7_eq : sbUpd s6 rCnt (true :: s6 rCnt) = s7 := by simp [s7, s6]
              rw [hs7_eq] at epCnt
              have edr := sb_dropBits (k := 30) (rCnt := rCnt) (rSrc := rLen) (rScr := rScr)
                (by decide) s7 (by
                  dsimp [s7, s6, s5, s4]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
                    sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide)]
                  exact hs3_zero _ (by decide) (by decide) (by decide) (by decide))
              dsimp only at edr
              have hs7_cnt : (s7 rCnt).length = ans.length + 1 := by dsimp [s7]; rw [sbUpd_self, List.length_cons]
              have hs7_len : s7 rLen = List.replicate len true := by
                dsimp [s7, s6, s5]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), sbUpd_self]
              rw [hs7_cnt, hs7_len, List.length_replicate, List.drop_replicate] at edr
              have hlen_bd : len ≤ cwOpt * M ^ Dtot := by
                have h1 := Nat.pow_le_pow_left (by dsimp [M]; omega : z.length + 1 ≤ M) kwOpt
                have h2 := Nat.pow_le_pow_right hM1 (by dsimp [Dtot, degL]; omega : kwOpt ≤ Dtot)
                exact Nat.mul_le_mul_left cwOpt (le_trans h1 h2)
              have hcP1_bd : CP1 * (z.length + 1) ^ DP1 ≤ CP1 * M ^ Dtot :=
                Nat.mul_le_mul_left CP1 (le_trans (Nat.pow_le_pow_left (by dsimp [M]; omega) DP1)
                  (Nat.pow_le_pow_right hM1 (by dsimp [Dtot]; omega)))
              have hM_lin2 : 20 * qpkt.length + 30 + (20 * p2.length + 30 + (20 * pkt.length + 30 +
                  (2 * ix.length + 2 + (7 * ans.length + 7 + 1 + (5 * (ans.length + 1) + 5 +
                  (7 * len + 7 + 1 + (3 * ans.length + 2 + (3 * ans.length + 2 +
                  (14 * z.length + 7 * len + 20 + (5 * jw.length + 7)))))))))) ≤
                  (40 * cL + 120) * M ^ Dtot := by
                have hsum_step : 20 * qpkt.length + 30 + (20 * p2.length + 30 + (20 * pkt.length + 30 +
                    (2 * ix.length + 2 + (7 * ans.length + 7 + 1 + (5 * (ans.length + 1) + 5 +
                    (7 * len + 7 + 1 + (3 * ans.length + 2 + (3 * ans.length + 2 +
                    (14 * z.length + 7 * len + 20 + (5 * jw.length + 7)))))))))) ≤
                    20 * qpkt.length + 20 * p2.length + 20 * pkt.length + 18 * ans.length +
                    5 * jw.length + 14 * z.length + 2 * ix.length + 14 * len + 160 := by omega
                have hlin1 : 20 * qpkt.length + 20 * p2.length + 20 * pkt.length + 18 * ans.length +
                    5 * jw.length + 14 * z.length + 2 * ix.length + 160 ≤ 120 * M ^ Dtot := by
                  have : 20 * qpkt.length + 20 * p2.length + 20 * pkt.length + 18 * ans.length +
                      5 * jw.length + 14 * z.length + 2 * ix.length + 160 ≤ 120 * M := by dsimp [M]; omega
                  nlinarith only [this, hM_lin]
                have hlen14 : 14 * len ≤ 40 * cL * M ^ Dtot := by
                  have hcw : cwOpt ≤ cL := by dsimp [cL]; omega
                  have h14 : 14 * cwOpt ≤ 40 * cL := by omega
                  calc 14 * len ≤ 14 * (cwOpt * M ^ Dtot) := Nat.mul_le_mul_left 14 hlen_bd
                    _ = (14 * cwOpt) * M ^ Dtot := by ring
                    _ ≤ (40 * cL) * M ^ Dtot := Nat.mul_le_mul_right _ h14
                    _ = 40 * cL * M ^ Dtot := by ring
                linarith only [hsum_step, hlin1, hlen14]
              have hsum_all : CP1 * M ^ Dtot + (40 * cL + 120) * M ^ Dtot ≤ Ctot * M ^ Dtot := by
                dsimp [Ctot]; nlinarith [Nat.zero_le (M ^ Dtot)]
              dsimp only [M] at hcP1_bd hM_lin2 hsum_all
              by_cases hlt_a : ans.length + 1 ≤ len
              · simp only [hlt_a, ↓reduceIte] at edr
                let s8 := sbUpd (sbUpd s7 rCnt []) rLen (List.replicate (len - (ans.length + 1)) true)
                have ez := sb_pushLenZeros (k := 30) (src := rLen) (dst := rU) (scr := rScr)
                  (by decide) (by decide) (by decide) s8 (by
                    dsimp [s8, s7, s6, s5, s4]
                    rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
                      sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide)]
                    exact hs3_zero _ (by decide) (by decide) (by decide) (by decide))
                have hs8_len : s8 rLen = List.replicate (len - (ans.length + 1)) true := by
                  dsimp [s8]; rw [sbUpd_self]
                have hs8_u : s8 rU = [] := by
                  dsimp [s8, s7, s6, s5, s4]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
                    sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
                    sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide)]
                  exact hs3_zero _ (by decide) (by decide) (by decide) (by decide)
                rw [hs8_len, hs8_u, List.length_replicate, List.append_nil] at ez
                let s9 := sbUpd s8 rU (List.replicate (len - (ans.length + 1)) false)
                have epU := sb_push rU true s9
                let s10 := sbUpd s9 rU (true :: List.replicate (len - (ans.length + 1)) false)
                have hs10_base : ∀ r : Fin 30, r ≠ rU → r ≠ rLen → r ≠ rCnt → r ≠ rI →
                    s10 r = s3 r := fun r hu hl hc hi => by
                  dsimp [s10, s9, s8, s7, s6, s5, s4]
                  rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne hu), sbUpd_val_ne _ _ (Fin.val_ne_of_ne hu),
                    sbUpd_val_ne _ _ (Fin.val_ne_of_ne hl), sbUpd_val_ne _ _ (Fin.val_ne_of_ne hc),
                    sbUpd_val_ne _ _ (Fin.val_ne_of_ne hc), sbUpd_val_ne _ _ (Fin.val_ne_of_ne hc),
                    sbUpd_val_ne _ _ (Fin.val_ne_of_ne hl), sbUpd_val_ne _ _ (Fin.val_ne_of_ne hi)]
                have er1 := sb_revInto (k := 30) (src := rAns) (dst := rTmp) (by decide) s10
                have hs10_ans : s10 rAns = ans := by
                  rw [hs10_base _ (by decide) (by decide) (by decide) (by decide), hs3_ans]
                have hs10_tmp : s10 rTmp = [] := by
                  rw [hs10_base _ (by decide) (by decide) (by decide) (by decide)]
                  exact hs3_zero _ (by decide) (by decide) (by decide) (by decide)
                rw [hs10_ans, hs10_tmp, List.append_nil] at er1
                let s11 := sbUpd (sbUpd s10 rAns []) rTmp ans.reverse
                have er2 := sb_revInto (k := 30) (src := rTmp) (dst := rU) (by decide) s11
                have hs11_tmp : s11 rTmp = ans.reverse := by dsimp [s11]; rw [sbUpd_self]
                have hs11_u : s11 rU = true :: List.replicate (len - (ans.length + 1)) false := by
                  dsimp [s11, s10]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), sbUpd_self]
                rw [hs11_tmp, hs11_u, List.reverse_reverse, List.length_reverse] at er2
                let u := ans ++ [true] ++ List.replicate (len - (ans.length + 1)) false
                have hu_eq : ans ++ true :: List.replicate (len - (ans.length + 1)) false = u := by
                  simp [u, List.append_assoc]
                rw [hu_eq] at er2
                let s12 := sbUpd (sbUpd s11 rTmp []) rU u
                have hs12_base : ∀ r : Fin 30, r ≠ rU → r ≠ rTmp → r ≠ rAns →
                    r ≠ rLen → r ≠ rCnt → r ≠ rI → s12 r = s3 r := fun r hu ht ha hl hc hi => by
                  dsimp [s12, s11]
                  rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne hu), sbUpd_val_ne _ _ (Fin.val_ne_of_ne ht),
                    sbUpd_val_ne _ _ (Fin.val_ne_of_ne ht), sbUpd_val_ne _ _ (Fin.val_ne_of_ne ha)]
                  exact hs10_base r hu hl hc hi
                have epk := sb_packPair (k := 30) (u := rZ) (r_v := rU) (out := rOut) (scr := rScr)
                  (by decide) (by decide) (by decide) (by decide) (by decide) s12 (by
                    rw [hs12_base _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
                    exact hs3_zero _ (by decide) (by decide) (by decide) (by decide))
                have hs12_z : s12 rZ = z := by
                  rw [hs12_base _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs3_z]
                have hs12_u : s12 rU = u := by dsimp [s12]; rw [sbUpd_self]
                have hs12_out : s12 rOut = [] := by
                  rw [hs12_base _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
                  exact hs3_zero _ (by decide) (by decide) (by decide) (by decide)
                have hu_len : u.length = len := by
                  dsimp [u]; simp only [List.length_append, List.length_singleton, List.length_replicate]; omega
                rw [hs12_z, hs12_u, hs12_out, List.append_nil, hu_len] at epk
                let s13 := sbUpd s12 rOut (pairPacket z u)
                obtain ⟨s14, egb⟩ := sb_getBit (k := 30) (rIdx := rJ) (rWord := rOut) (rScr := rScr)
                  (by decide) s13 (by
                    dsimp [s13]; rw [sbUpd_val_ne _ _ (by decide),
                      hs12_base _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
                    exact hs3_zero _ (by decide) (by decide) (by decide) (by decide))
                have hs13_j : s13 rJ = jw := by
                  dsimp [s13]; rw [sbUpd_val_ne _ _ (by decide),
                    hs12_base _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs3_j]
                have hs13_out : s13 rOut = pairPacket z u := by dsimp [s13]; rw [sbUpd_self]
                rw [hs13_j, hs13_out] at egb
                have hqfn : qbitFn qpkt =
                    if ans.length < len then
                      (pairPacket z (ans ++ [true] ++ List.replicate (len - (ans.length + 1)) false)).getD
                        jw.length false
                    else false := by
                  dsimp only [qbitFn, optP_qbitFn]; rw [hu1]; dsimp only; rw [hu2]; dsimp only; rw [hu3]
                rw [hqfn]
                simp only [show ans.length < len by omega, ↓reduceIte]
                have h_len_sub : len - (ans.length + 1) ≤ len := Nat.sub_le _ _
                have hcost_step : 7 * (len - (ans.length + 1)) + 7 ≤ 7 * len + 7 := by omega
                exact ⟨s14, sb_weaken (sb_seq2_0 eu1 (sb_seq2_0 eu2 (sb_seq2_0 eu3 (sb_seq1 eclI
                  (sb_seq1 ep (sb_seq1 ecpA (sb_seq1 epCnt (sb_seq2_0 edr (sb_seq1 ez
                    (sb_seq1 epU (sb_seq1 er1 (sb_seq1 er2 (sb_seq1 epk egb)))))))))))))
                  (by linarith only [hcP1_bd, hM_lin2, hsum_all, hcost_step])⟩
              · simp only [hlt_a, ↓reduceIte] at edr
                have hqfn : qbitFn qpkt =
                    if ans.length < len then
                      (pairPacket z (ans ++ [true] ++ List.replicate (len - (ans.length + 1)) false)).getD
                        jw.length false
                    else false := by
                  dsimp only [qbitFn, optP_qbitFn]; rw [hu1]; dsimp only; rw [hu2]; dsimp only; rw [hu3]
                rw [hqfn]
                simp only [show ¬ ans.length < len by omega, ↓reduceIte, Bool.false_eq_true]
                have h0 : 0 ≤ 7 * len + 7 + 1 + (2 * ans.length + 2 + (3 * ans.length + 2 +
                    (14 * z.length + 7 * len + 20 + (5 * jw.length + 7)))) := Nat.zero_le _
                exact ⟨_, sb_weaken (sb_seq2_0 eu1 (sb_seq2_0 eu2 (sb_seq2_0 eu3 (sb_seq1 eclI
                  (sb_seq1 ep (sb_seq1 ecpA (sb_seq1 epCnt (sb_seq2_1 edr (sb_ret 0 _)))))))))
                  (by linarith only [hcP1_bd, hM_lin2, hsum_all, h0])⟩
private def optP_decFn (qpkt : Word) : Bool :=
  match unpackPairProof qpkt with
  | none => false
  | some (pkt, ans) =>
      match unpackPairProof pkt with
      | none => false
      | some (_, ix) => ans.getD ix.length false

private lemma optP_dec_comp :
    ∃ p ct kt, ∀ x : Word,
      BinaryMachine.evaluate p x (bmClock ct kt x) = some (optP_decFn x) := by
  let rIn : Fin 30 := ⟨12, by omega⟩
  let rPkt : Fin 30 := ⟨13, by omega⟩
  let rAns : Fin 30 := ⟨15, by omega⟩
  let rZ : Fin 30 := ⟨17, by omega⟩
  let rI : Fin 30 := ⟨18, by omega⟩
  let rScr : Fin 30 := ⟨25, by omega⟩
  let decFn := optP_decFn
  let B_dec : StackBlock 30 2 :=
    sbSeq2 (sbUnpackPairTotal 30 rIn rPkt rAns rScr)
      (sbSeq2 (sbUnpackPairTotal 30 rPkt rZ rI rScr)
        (sbGetBit 30 rI rAns rScr)
        (sbRet 0))
      (sbRet 0)
  refine sbCompileDecider 15 B_dec decFn 80 1 (fun qpkt => ?_)
  let init : SBState 30 := fun r => if r.val = 12 then qpkt else []
  have h12 : init rIn = qpkt := by simp [init, rIn]
  have hne : ∀ r : Fin 30, r.val ≠ 12 → init r = [] := fun r h1 => by dsimp [init]; simp [h1]
  obtain ⟨st1, eu1, hsome1, _⟩ := sb_unpackPairTotal (k := 30) (pkt := rIn) (rU := rPkt)
    (rV := rAns) (rScr := rScr) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) init (hne _ (by decide)) (hne _ (by decide)) (hne _ (by decide))
  rw [h12] at eu1 hsome1
  cases hu1 : unpackPairProof qpkt with
  | none =>
      rw [hu1] at eu1
      have hfn : decFn qpkt = false := by dsimp only [decFn, optP_decFn]; rw [hu1]
      rw [hfn]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨st1, sb_weaken (sb_seq2_1 eu1 (sb_ret 0 st1)) (by simp only [Nat.pow_one]; omega)⟩
  | some pa =>
      rcases pa with ⟨pkt, ans⟩
      have hpa_le : pkt.length + ans.length ≤ qpkt.length := unpackPairProof_len_le' hu1
      have hst1 := hsome1 pkt ans hu1; subst hst1
      let s1 := sbUpd (sbUpd (sbUpd init rIn []) rPkt pkt) rAns ans
      have hs1_pkt : s1 rPkt = pkt := by dsimp [s1]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_self]
      have hs1_ans : s1 rAns = ans := by dsimp [s1]; rw [sbUpd_self]
      have hs1_zero : ∀ r : Fin 30, r ≠ rPkt → r ≠ rAns → s1 r = [] := fun r hp ha => by
        dsimp [s1]; rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne ha), sbUpd_val_ne _ _ (Fin.val_ne_of_ne hp)]
        by_cases h12' : r = rIn
        · rw [h12', sbUpd_self]
        · rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne h12')]; exact hne r (Fin.val_ne_of_ne h12')
      rw [hu1] at eu1; dsimp only at eu1
      obtain ⟨st2, eu2, hsome2, _⟩ := sb_unpackPairTotal (k := 30) (pkt := rPkt) (rU := rZ)
        (rV := rI) (rScr := rScr) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) s1 (hs1_zero _ (by decide) (by decide)) (hs1_zero _ (by decide) (by decide))
        (hs1_zero _ (by decide) (by decide))
      rw [hs1_pkt] at eu2 hsome2
      cases hu2 : unpackPairProof pkt with
      | none =>
          rw [hu2] at eu2
          have hfn : decFn qpkt = false := by dsimp only [decFn, optP_decFn]; rw [hu1]; dsimp only; rw [hu2]
          rw [hfn]; simp only [Bool.false_eq_true, ↓reduceIte]
          exact ⟨st2, sb_weaken (sb_seq2_0 eu1 (sb_seq2_1 eu2 (sb_ret 0 st2)))
            (by simp only [Nat.pow_one]; omega)⟩
      | some zi =>
          rcases zi with ⟨z, ix⟩
          have hzi_le : z.length + ix.length ≤ pkt.length := unpackPairProof_len_le' hu2
          have hst2 := hsome2 z ix hu2; subst hst2
          let s2 := sbUpd (sbUpd (sbUpd s1 rPkt []) rZ z) rI ix
          have hs2_i : s2 rI = ix := by dsimp [s2]; rw [sbUpd_self]
          have hs2_ans : s2 rAns = ans := by
            dsimp [s2]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
              sbUpd_val_ne _ _ (by decide), hs1_ans]
          have hs2_scr : s2 rScr = [] := by
            dsimp [s2]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
              sbUpd_val_ne _ _ (by decide)]; exact hs1_zero _ (by decide) (by decide)
          rw [hu2] at eu2; dsimp only at eu2
          obtain ⟨s3, egb⟩ := sb_getBit (k := 30) (rIdx := rI) (rWord := rAns) (rScr := rScr)
            (by decide) s2 hs2_scr
          rw [hs2_i, hs2_ans] at egb
          have hfn : decFn qpkt = ans.getD ix.length false := by
            dsimp only [decFn, optP_decFn]; rw [hu1]; dsimp only; rw [hu2]
          rw [hfn]
          exact ⟨s3, sb_weaken (sb_seq2_0 eu1 (sb_seq2_0 eu2 egb)) (by simp only [Nat.pow_one]; omega)⟩

private lemma optP_transducer_spec (cwOpt kwOpt : Nat) (h : Nat → Word)
    (hh_len : ∀ n : Nat, (h n).length = cwOpt * (n + 1) ^ kwOpt) :
    let optQ : Word → Bool := fun q =>
      match unpackPairProof q with
      | none => false
      | some (z, u) =>
          decide (z = List.replicate z.length true ∧
            u.length = cwOpt * (z.length + 1) ^ kwOpt ∧
            wordLexLt (h z.length) u = false)
    ∃ G : ClockedOracleTransducer,
      G.c_out = cwOpt ∧ G.k_out = kwOpt ∧
      ∀ n : Nat, G.evalWord optQ (List.replicate n true) = h n := by
  intro optQ
  let qcontFn := optP_qcontFn cwOpt kwOpt
  let qbitFn := optP_qbitFn cwOpt kwOpt
  let decFn := optP_decFn
  obtain ⟨p_qc, ct_qc, kt_qc, hp_qc⟩ := optP_qcont_comp cwOpt kwOpt
  obtain ⟨p_qb, ct_qb, kt_qb, hp_qb⟩ := optP_qbit_comp cwOpt kwOpt
  obtain ⟨p_d, ct_d, kt_d, hp_d⟩ := optP_dec_comp
  let cq := max ct_qc ct_qb
  let kq := max kt_qc kt_qb
  let M : ClockedOracleMachine :=
    { p_qcont := p_qc, p_qbit := p_qb, p_dec := p_d,
      cQ := cwOpt, kQ := kwOpt, cL := cwOpt + 3, kL := max kwOpt 1,
      cq := cq, kq := kq, cd := ct_d, kd := kt_d }
  let G : ClockedOracleTransducer := { mach := M, c_out := cwOpt, k_out := kwOpt }
  refine ⟨G, rfl, rfl, fun n => ?_⟩
  have hqc_eval : ∀ z : Word, BinaryMachine.evaluate p_qc z (bmClock cq kq z) = some (qcontFn z) :=
    fun z => evaluate_mono'
      (Nat.mul_le_mul (le_max_left _ _) (Nat.pow_le_pow_right (by omega) (le_max_left _ _)))
      (hp_qc z)
  have hqb_eval : ∀ z : Word, BinaryMachine.evaluate p_qb z (bmClock cq kq z) = some (qbitFn z) :=
    fun z => evaluate_mono'
      (Nat.mul_le_mul (le_max_right _ _) (Nat.pow_le_pow_right (by omega) (le_max_right _ _)))
      (hp_qb z)
  have hbuild_eq : ∀ (i : Nat) (ans : Word),
      let pkt := pairPacket (List.replicate n true) (List.replicate i true)
      let len := cwOpt * (n + 1) ^ kwOpt
      ans.length < len →
      bmBuildQuery p_qc p_qb cq kq (M.maxQueryLen pkt) pkt ans =
        pairPacket (List.replicate n true) (ans ++ [true] ++ List.replicate (len - (ans.length + 1)) false) := by
    intro i ans pkt len hans_lt
    let q := pairPacket (List.replicate n true) (ans ++ [true] ++ List.replicate (len - (ans.length + 1)) false)
    have hq_len : q.length = 2 * n + len + 1 := by
      dsimp [q]; rw [pairPacket_length, List.length_replicate, List.length_append, List.length_append,
        List.length_singleton, List.length_replicate]; omega
    have hLq : q.length ≤ M.maxQueryLen pkt := by
      dsimp [M, ClockedOracleMachine.maxQueryLen, pkt]
      rw [hq_len, pairPacket_length, List.length_replicate, List.length_replicate]
      have hn_le : n + 1 ≤ 2 * n + i + 2 := by omega
      have hpow1 : (n + 1) ^ kwOpt ≤ (2 * n + i + 2) ^ (max kwOpt 1) :=
        le_trans (Nat.pow_le_pow_left hn_le kwOpt) (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
      have hpow2 : 2 * n + i + 2 ≤ (2 * n + i + 1 + 1) ^ (max kwOpt 1) := by
        simpa [Nat.add_assoc] using Nat.pow_le_pow_right (by omega : 1 ≤ 2 * n + i + 2) (le_max_right kwOpt 1)
      have hcw : cwOpt * (n + 1) ^ kwOpt ≤ cwOpt * (2 * n + i + 1 + 1) ^ (max kwOpt 1) :=
        Nat.mul_le_mul_left cwOpt hpow1
      dsimp only [len]
      nlinarith only [hcw, hpow2]
    have hfm : ∀ j : Nat,
        (if BinaryMachine.evaluate p_qc (triplePacket pkt ans (List.replicate j true))
            (bmClock cq kq (triplePacket pkt ans (List.replicate j true))) = some true then
          some (decide (BinaryMachine.evaluate p_qb (triplePacket pkt ans (List.replicate j true))
            (bmClock cq kq (triplePacket pkt ans (List.replicate j true))) = some true))
        else none) = if j < q.length then some (q.getD j false) else none := by
      intro j
      rw [hqc_eval, hqb_eval]
      have hqc_v : qcontFn (triplePacket pkt ans (List.replicate j true)) = decide (j < q.length) := by
        dsimp only [qcontFn, triplePacket]
        unfold optP_qcontFn
        rw [unpackPairProof_pairProof]; dsimp only; rw [unpackPairProof_pairProof]
        dsimp only [pkt]; rw [unpackPairProof_pairProof]
        simp only [List.length_replicate, hq_len]
        congr 1; exact propext ⟨fun h => h.2, fun h => ⟨hans_lt, h⟩⟩
      rw [hqc_v]
      by_cases hj : j < q.length
      · simp only [hj, decide_true, ↓reduceIte]
        have hans_lt' : ans.length < cwOpt * (n + 1) ^ kwOpt := hans_lt
        have hqb_v : qbitFn (triplePacket pkt ans (List.replicate j true)) =
            (pairPacket (List.replicate n true)
              (ans ++ [true] ++ List.replicate (cwOpt * (n + 1) ^ kwOpt - (ans.length + 1)) false)).getD j false := by
          dsimp only [qbitFn, triplePacket]
          unfold optP_qbitFn
          rw [unpackPairProof_pairProof]; dsimp only; rw [unpackPairProof_pairProof]
          dsimp only [pkt]; rw [unpackPairProof_pairProof]
          simp only [List.length_replicate, hans_lt', ↓reduceIte]
        rw [hqb_v]
        simp only [Option.some.injEq, Bool.decide_eq_true]
        rfl
      · simp [hj]
    unfold bmBuildQuery
    have hlt_map : ∀ (l : List Nat) (f : Nat → Bool), (∀ x ∈ l, x < q.length) →
        l.filterMap (fun j => if j < q.length then some (f j) else none) = l.map f := by
      intro l f hl
      induction l with
      | nil => rfl
      | cons a l ihl =>
          have ha : a < q.length := hl a (by simp)
          simp only [List.filterMap_cons, ha, ↓reduceIte, List.map_cons]
          congr 1
          exact ihl (fun x hx => hl x (List.mem_cons_of_mem a hx))
    have hge_nil : ∀ (l : List Nat) (f : Nat → Bool), (∀ x ∈ l, q.length ≤ x) →
        l.filterMap (fun j => if j < q.length then some (f j) else none) = [] := by
      intro l f hl
      induction l with
      | nil => rfl
      | cons a l ihl =>
          have ha : ¬ a < q.length := by have := hl a (by simp); omega
          simp only [List.filterMap_cons, ha, ↓reduceIte]
          exact ihl (fun x hx => hl x (List.mem_cons_of_mem a hx))
    have hgetD_range : ∀ (w : Word), (List.range w.length).map (fun j => w.getD j false) = w := by
      intro w
      induction w with
      | nil => rfl
      | cons b ws ihw =>
          rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
          exact congrArg (b :: ·) ihw
    have hcongr : (List.range (M.maxQueryLen pkt)).filterMap (fun j =>
        if BinaryMachine.evaluate p_qc (triplePacket pkt ans (List.replicate j true))
            (bmClock cq kq (triplePacket pkt ans (List.replicate j true))) = some true then
          some (decide (BinaryMachine.evaluate p_qb (triplePacket pkt ans (List.replicate j true))
            (bmClock cq kq (triplePacket pkt ans (List.replicate j true))) = some true))
        else none) =
        (List.range (M.maxQueryLen pkt)).filterMap (fun j =>
          if j < q.length then some (q.getD j false) else none) := by
      congr 1; funext j; exact hfm j
    rw [hcongr]
    have hsplit : M.maxQueryLen pkt = q.length + (M.maxQueryLen pkt - q.length) := by omega
    rw [hsplit, List.range_add, List.filterMap_append]
    rw [hlt_map (List.range q.length) (fun j => q.getD j false) (fun _ hx => List.mem_range.1 hx)]
    rw [hge_nil ((List.range (M.maxQueryLen pkt - q.length)).map (q.length + ·))
      (fun j => q.getD j false) (fun x hx => by
        rcases List.mem_map.1 hx with ⟨y, _, rfl⟩; omega)]
    rw [List.append_nil]
    exact hgetD_range q
  have hlex_zeros : ∀ (a p : Word) (k : Nat), a.length = p.length + k → a.take p.length = p →
      wordLexLt a (p ++ List.replicate k false) = false := by
    intro a p k hlen htake
    induction p generalizing a with
    | nil =>
        simp only [List.nil_append]
        clear htake
        induction a generalizing k with
        | nil => simp [wordLexLt]
        | cons ba as iha =>
            cases k with
            | zero => simp at hlen
            | succ k' =>
                simp only [List.length_cons, List.length_nil, Nat.zero_add] at hlen
                cases ba <;> simp [wordLexLt, List.replicate_succ]
                exact iha k' (by simpa using Nat.add_right_cancel hlen)
    | cons bp ps ihp =>
        cases a with
        | nil => simp only [List.length_nil, List.length_cons] at hlen; omega
        | cons ba as =>
            simp only [List.length_cons, Nat.add_assoc] at hlen
            have hbp : ba = bp := by
              have := congrArg List.head? htake
              simpa using this
            subst hbp
            have htake' : as.take ps.length = ps := by
              simpa using congrArg List.tail htake
            cases ba <;> simp only [List.cons_append, wordLexLt]
            · exact ihp as (by omega) htake'
            · exact ihp as (by omega) htake'
  have h_ans_take : ∀ (i r : Nat), r ≤ cwOpt * (n + 1) ^ kwOpt →
      let pkt := pairPacket (List.replicate n true) (List.replicate i true)
      bmOracleAnswers p_qc p_qb cq kq (M.maxQueryLen pkt) optQ pkt r = (h n).take r := by
    intro i r hr pkt
    induction r with
    | zero => simp [bmOracleAnswers]
    | succ r ihr =>
        have hr' : r < cwOpt * (n + 1) ^ kwOpt := by omega
        have hprev := ihr (by omega)
        dsimp only [bmOracleAnswers]
        rw [hprev]
        have htake_len : ((h n).take r).length = r := by rw [List.length_take, hh_len]; omega
        have hq_eq := hbuild_eq i ((h n).take r) (by rw [htake_len]; exact hr')
        rw [hq_eq]
        have hlt_h : r < (h n).length := by rw [hh_len]; exact hr'
        have heq_s := List.take_succ_eq_append_getElem hlt_h
        let hn := h n
        have hbit : optQ (pairPacket (List.replicate n true)
            (hn.take r ++ [true] ++ List.replicate (cwOpt * (n + 1) ^ kwOpt - (r + 1)) false)) =
            hn[r] := by
          dsimp only [optQ]; rw [unpackPairProof_pairProof]
          have hlen_u : (hn.take r ++ [true] ++
              List.replicate (cwOpt * (n + 1) ^ kwOpt - (r + 1)) false).length = cwOpt * (n + 1) ^ kwOpt := by
            simp [hn, htake_len]; omega
          simp only [List.length_replicate, hlen_u]
          cases hb : hn[r]
          · have hh_split : hn = hn.take r ++ false :: hn.drop (r + 1) := by
              have h1 := List.take_append_drop (r + 1) hn
              rw [heq_s, hb, List.append_assoc, List.singleton_append] at h1
              exact h1.symm
            have hlt_true := lexLt_append_false_true (hn.take r) (hn.drop (r + 1))
              (List.replicate (cwOpt * (n + 1) ^ kwOpt - (r + 1)) false)
            rw [← hh_split] at hlt_true
            dsimp only [hn] at hlt_true
            simp only [List.append_assoc, List.singleton_append] at hlt_true ⊢
            rw [hlt_true]; rfl
          · have htake_r1 : hn.take (r + 1) = hn.take r ++ [true] := by rw [heq_s, hb]
            have hhn_len : hn.length = cwOpt * (n + 1) ^ kwOpt := hh_len n
            have hlex_f : wordLexLt hn ((hn.take r ++ [true]) ++
                List.replicate (cwOpt * (n + 1) ^ kwOpt - (r + 1)) false) = false := by
              apply hlex_zeros
              · simp only [List.length_append, List.length_take, List.length_singleton, hhn_len]
                omega
              · rw [← htake_r1, List.length_take, hhn_len]
                have hmin : min (r + 1) (cwOpt * (n + 1) ^ kwOpt) = r + 1 := Nat.min_eq_left (by omega)
                rw [hmin]
            dsimp only [hn] at hlex_f
            simp only [List.append_assoc, List.singleton_append] at hlex_f ⊢
            rw [hlex_f]; rfl
        simp only [htake_len] at hq_eq ⊢
        rw [hbit]
        exact heq_s.symm
  have h_ans_prefix : ∀ (pkt : Word) (R r : Nat), r ≤ R →
      (bmOracleAnswers p_qc p_qb cq kq (M.maxQueryLen pkt) optQ pkt R).take r =
        bmOracleAnswers p_qc p_qb cq kq (M.maxQueryLen pkt) optQ pkt r := by
    intro pkt R r hr
    induction R with
    | zero =>
        have hr0 : r = 0 := by omega
        subst hr0; rfl
    | succ R ihR =>
        by_cases hlt : r ≤ R
        · dsimp only [bmOracleAnswers]
          rw [List.take_append_of_le_length (by rw [bmOracleAnswers_length]; exact hlt)]
          exact ihR hlt
        · have heq : r = R + 1 := by omega
          subst heq
          rw [List.take_of_length_le (by rw [bmOracleAnswers_length])]
  apply List.ext_getElem
  · simp [ClockedOracleTransducer.evalWord_length, ClockedOracleTransducer.outLen, G, hh_len]
  · intro i hi1 hi2
    have hi_len : i < cwOpt * (n + 1) ^ kwOpt := by
      simpa [ClockedOracleTransducer.evalWord_length, ClockedOracleTransducer.outLen, G] using hi1
    simp only [ClockedOracleTransducer.evalWord, List.getElem_map, List.getElem_range]
    set pkt := pairPacket (List.replicate n true) (List.replicate i true)
    set Q := M.queryCount pkt
    have hQ_ge : cwOpt * (n + 1) ^ kwOpt ≤ Q := by
      dsimp [Q, ClockedOracleMachine.queryCount, M, pkt]
      rw [pairPacket_length, List.length_replicate, List.length_replicate]
      exact Nat.mul_le_mul_left cwOpt (Nat.pow_le_pow_left (by omega) kwOpt)
    have hev_M : M.eval optQ pkt =
        some ((bmOracleAnswers p_qc p_qb cq kq (M.maxQueryLen pkt) optQ pkt Q).getD i false) := by
      dsimp only [ClockedOracleMachine.eval, bmOracleEval, M, Q]
      rw [hp_d]
      dsimp only [decFn, optP_decFn]
      rw [unpackPairProof_pairProof]
      dsimp only [pkt]; rw [unpackPairProof_pairProof]
      simp only [List.length_replicate]
    rw [hev_M]
    let hn := h n
    let oa := bmOracleAnswers p_qc p_qb cq kq (M.maxQueryLen pkt) optQ pkt Q
    have hgetD_eq : oa.getD i false = hn[i] := by
      have htake_Q := h_ans_prefix pkt Q (cwOpt * (n + 1) ^ kwOpt) hQ_ge
      rw [h_ans_take i (cwOpt * (n + 1) ^ kwOpt) (le_rfl)] at htake_Q
      let oat := oa.take (cwOpt * (n + 1) ^ kwOpt)
      have hget1 : oa[i]? = oat[i]? := by
        dsimp only [oat]
        rw [List.getElem?_take_of_lt hi_len]
      dsimp only [oat] at hget1
      rw [htake_Q] at hget1
      rw [List.getElem?_take_of_lt hi_len] at hget1
      rw [List.getD_eq_getElem?_getD, hget1, List.getElem?_eq_getElem hi2]
      rfl
    dsimp only [oa] at hgetD_eq
    rw [hgetD_eq]
    cases hn[i] <;> rfl

/-- `P/OptP ⊆ OUGTD[FP^{ONP}, coONP, P]` (`TR26-352` Lemma 3.1). -/
theorem inBM_P_OptP_implies_inBM_OUGTD_ONP_coONP {L : Word → Bool}
    (h : InBM_P_OptP L) : InBM_OUGTD_ONP_coONP L := by
  rcases h with ⟨D, hOpt, hD, ⟨pOpt, cwOpt, kwOpt, ctOpt, ktOpt, hh⟩, hDL⟩
  let optQ : Word → Bool := fun q =>
    match unpackPairProof q with
    | none => false
    | some (z, u) =>
        decide (z = List.replicate z.length true ∧
          u.length = cwOpt * (z.length + 1) ^ kwOpt ∧
          wordLexLt (hOpt z.length) u = false)
  let T : Word → Bool := fun z =>
    match unpackPairProof z with
    | none => false
    | some (x', a) => decide (x' = List.replicate x'.length true ∧ a = hOpt x'.length)
  have hONP : InBM_ONP optQ := optP_prefixOracle_inBM_ONP pOpt cwOpt kwOpt ctOpt ktOpt hOpt hh
  have hcoONP : InBM_ONP (fun z => !T z) := optP_coONP_tester_inBM_ONP pOpt cwOpt kwOpt ctOpt ktOpt hOpt hh
  obtain ⟨G, hc, hk, hG⟩ := optP_transducer_spec cwOpt kwOpt hOpt (fun n => (hh n).1)
  refine ⟨optQ, fun q => !optQ q, G, T, D, fun q hq => by cases hq0 : optQ q <;> simp_all,
    ⟨fun _ => rfl, hONP⟩, hcoONP, hD, fun n => ?_⟩
  refine ⟨⟨hOpt n, ⟨?_, ?_⟩, fun a ⟨_, hTa⟩ => ?_⟩, fun O hO => ?_, fun a ha hTa x hx => ?_⟩
  · dsimp [ClockedOracleTransducer.outLen]; rw [List.length_replicate, hc, hk]; exact (hh n).1
  · simp [T, unpackPairProof_pairProof]
  · simp only [T, decide_eq_true_eq, unpackPairProof_pairProof] at hTa
    rw [List.length_replicate] at hTa; exact hTa.2
  · have hO_eq : O = optQ := by
      funext q
      cases hq : optQ q
      · exact (hO q).2 (by simp [hq])
      · exact (hO q).1 hq
    rw [hO_eq, hG n]
    simp [T, unpackPairProof_pairProof]
  · simp only [T, decide_eq_true_eq, unpackPairProof_pairProof] at hTa
    rw [List.length_replicate] at hTa
    rw [hTa.2, ← hx]; exact hDL x

end OptPToOUGTD

/-! ## Section 3: Canonical `TR26-352` Section 3 Equivalences (`Lemma 3.1` & `Corollary 3.2`) -/

section CanonicalSection3

/-- **Hirsch `TR26-352` Lemma 3.1 (`OGTD[NP] ⊆ OUGTD[FP^{ONP}, coONP, P]`):**
Every language in `OGTD[NP]` belongs to `OUGTD[FP^{ONP}, coONP, P]`. -/
theorem lem_3_1_ogtd_np_canonical {L : Word → Bool}
    (h : InBM_OGTD_NP L) : InBM_OUGTD_ONP_coONP L :=
  inBM_P_OptP_implies_inBM_OUGTD_ONP_coONP (inBM_OGTD_NP_implies_inBM_P_OptP h)

/-- **Hirsch `TR26-352` Lemma 3.1 & Corollary 3.2 (Four-Way Equivalence):**
`OGTD[NP] ↔ P/OptP ↔ OUGTD[FP^{ONP}, coONP, P] ↔ OGTD[ONP]`. -/
theorem cor_3_2_ogtd_np_eq_p_optp (L : Word → Bool) :
    (InBM_OGTD_NP L ↔ InBM_P_OptP L) ∧
    (InBM_P_OptP L ↔ InBM_OUGTD_ONP_coONP L) ∧
    (InBM_OUGTD_ONP_coONP L ↔ InBM_OGTD_ONP L) :=
  ⟨⟨inBM_OGTD_NP_implies_inBM_P_OptP,
      fun h => inBM_OGTD_ONP_implies_inBM_OGTD_NP
        (inBM_OUGTD_ONP_coONP_implies_inBM_OGTD_ONP (inBM_P_OptP_implies_inBM_OUGTD_ONP_coONP h))⟩,
   ⟨inBM_P_OptP_implies_inBM_OUGTD_ONP_coONP,
      fun h => inBM_OGTD_NP_implies_inBM_P_OptP
        (inBM_OGTD_ONP_implies_inBM_OGTD_NP (inBM_OUGTD_ONP_coONP_implies_inBM_OGTD_ONP h))⟩,
   ⟨inBM_OUGTD_ONP_coONP_implies_inBM_OGTD_ONP,
      fun h => inBM_P_OptP_implies_inBM_OUGTD_ONP_coONP
        (inBM_OGTD_NP_implies_inBM_P_OptP (inBM_OGTD_ONP_implies_inBM_OGTD_NP h))⟩⟩

end CanonicalSection3

end PNP.UniformOUHCanonicalEquiv
