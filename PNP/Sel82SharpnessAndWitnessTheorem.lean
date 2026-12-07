/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Sel82PSelectivePosCollapseCore

/-!
# Selman (1982) `E`-Level Separations, Sharpness Boundaries & Concrete Witnesses

Completes the unconditional `E = DTIME(2^{O(n)})` diagonal separations (`diagPosSep` separating
`≤_pos^p ⊊ ≤_T^p`, and `(diagDisjA, diagDisjB)` separating `≤_d^p` / `≤_c^p` from `≤_m^p` and
showing `¬ IsPSelective diagDisjB`), proves three sharp optimality boundaries (`≤_{1-tt}^p` breaking
`NP` downward closure iff `NP ≠ co-NP` and breaking `P`-selective collapse unconditionally, the
empty-query constant boundary, and necessity of `P`-selectivity for disjunctive collapse), and
verifies four executable `decide`-checked finite witnesses.
-/

namespace PNP.Sel82

/-! ## Section 1: Remaining Unconditional `E`-Level Separations (`diagPosSep`, `diagDisjA`, `diagDisjB`) -/

/-! ### Diagonalization 2: `diagPosSep ∈ InE`, `diagPosSepᶜ ≤_T^p diagPosSep`, `diagPosSepᶜ ≰_pos^p diagPosSep` -/

/-- Recursive finite-table construction of `diagPosSep`: at stage `k`, `1^{tower k}` is included iff
the `k`-th machine `decodeProg (fstWord (natToWord k))` accepts `1^{tower k}` in `2 ^ (tower k / 2)`
steps using the prefix table `diagPosTable k`. -/
def diagPosTable : Nat → List Word
  | 0 => []
  | k + 1 =>
      let prev := diagPosTable k
      let arg := List.replicate (tower k) true
      match evalProg (tableOracle (encodeWordList prev))
          (decodeProg (fstWord (natToWord k))) [arg] (2 ^ (tower k / 2)) with
      | some (out, _, _) => if wordToBool out then arg :: prev else prev
      | none => prev

/-- Every member of `diagPosTable k` has the form `List.replicate (tower j) true` for some `j < k`. -/
theorem diagPosTable_mem_spec :
    ∀ {k : Nat} {y : Word}, y ∈ diagPosTable k → ∃ j < k, y = List.replicate (tower j) true
  | 0, _, hy => by simp [diagPosTable] at hy
  | k + 1, y, hy => by
      simp only [diagPosTable] at hy
      cases hSim : evalProg (tableOracle (encodeWordList (diagPosTable k)))
          (decodeProg (fstWord (natToWord k))) [List.replicate (tower k) true] (2 ^ (tower k / 2)) with
      | none =>
          rw [hSim] at hy; obtain ⟨j, hj, rfl⟩ := diagPosTable_mem_spec hy; exact ⟨j, by omega, rfl⟩
      | some r =>
          rcases r with ⟨out, so, qo⟩; rw [hSim] at hy
          cases hb : wordToBool out with
          | true =>
              simp only [hb, ↓reduceIte] at hy; rcases List.mem_cons.mp hy with rfl | hy'
              · exact ⟨k, by omega, rfl⟩
              · obtain ⟨j, hj, rfl⟩ := diagPosTable_mem_spec hy'; exact ⟨j, by omega, rfl⟩
          | false =>
              simp only [hb, Bool.false_eq_true, ↓reduceIte] at hy
              obtain ⟨j, hj, rfl⟩ := diagPosTable_mem_spec hy
              exact ⟨j, by omega, rfl⟩

/-- Monotonicity of `diagPosTable`: once a word enters at stage `j`, it remains in all later stages. -/
theorem diagPosTable_mono {j k : Nat} (hjk : j ≤ k) {y : Word} (hy : y ∈ diagPosTable j) :
    y ∈ diagPosTable k := by
  induction k with
  | zero =>
      obtain rfl : j = 0 := by omega
      exact hy
  | succ m ih =>
      by_cases h : j = m + 1
      · subst h; exact hy
      · have hm := ih (by omega)
        rw [diagPosTable]
        cases evalProg (tableOracle (encodeWordList (diagPosTable m)))
            (decodeProg (fstWord (natToWord m))) [List.replicate (tower m) true] (2 ^ (tower m / 2)) with
        | none => exact hm
        | some r => rcases r with ⟨out, _, _⟩; cases hb : wordToBool out <;> simp [hb, hm]

/-- Linear encoded-length bound on `diagPosTable (k + 1)`: `≤ 4 * tower k`. -/
theorem diagPosTable_encode_len : ∀ k : Nat, (encodeWordList (diagPosTable (k + 1))).length ≤ 4 * tower k
  | 0 => by
      rw [diagPosTable]
      cases evalProg (tableOracle (encodeWordList (diagPosTable 0)))
          (decodeProg (fstWord (natToWord 0))) [List.replicate (tower 0) true] (2 ^ (tower 0 / 2)) with
      | none => simp [diagPosTable]
      | some r =>
          rcases r with ⟨out, _, _⟩
          cases hb : wordToBool out with
          | true => simp [hb, diagPosTable, pairWord_length, tower]
          | false => simp [hb, diagPosTable]
  | k + 1 => by
      have ih := diagPosTable_encode_len k
      have htw := three_mul_add_three_le_pow2 (tower_ge_four k)
      have ht1 : tower (k + 1) = 2 ^ tower k := rfl
      have hmono : tower k ≤ tower (k + 1) := Nat.le_of_lt (tower_strictMono k)
      rw [diagPosTable]
      cases evalProg (tableOracle (encodeWordList (diagPosTable (k + 1))))
          (decodeProg (fstWord (natToWord (k + 1)))) [List.replicate (tower (k + 1)) true]
          (2 ^ (tower (k + 1) / 2)) with
      | none => dsimp only; omega
      | some r =>
          rcases r with ⟨out, _, _⟩
          cases hb : wordToBool out with
          | true =>
              simp only [hb, ↓reduceIte, encodeWordList_cons, pairWord_length, List.length_replicate]
              have h4 : 4 * tower k + 1 ≤ 2 * tower (k + 1) := by rw [ht1]; omega
              omega
          | false => simp only [hb, Bool.false_eq_true, ↓reduceIte]; omega

/-- Concrete diagonal language in `E` separating `≤_pos^p` from `≤_T^p` on its own complement. -/
def diagPosSep (x : Word) : Bool := (diagPosTable (stageCount (x.length + 1))).any (· == x)

/-- Exact stage stability: for any `m` with `x.length < tower m`, `diagPosSep x` agrees with
`tableOracle (encodeWordList (diagPosTable m)) x`. -/
theorem diagPosSep_eq_tableOracle {m : Nat} {x : Word} (hx : x.length < tower m) :
    diagPosSep x = tableOracle (encodeWordList (diagPosTable m)) x := by
  have hm : stageCount (x.length + 1) ≤ m := by
    by_contra hgt
    have hlt := (stageCount_spec (x.length + 1)).1 m (by omega)
    omega
  simp only [diagPosSep, tableOracle, decodeWordList_encodeWordList]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨y, hy, rfl⟩; exact ⟨y, diagPosTable_mono hm hy, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨j, _, rfl⟩ := diagPosTable_mem_spec hy
    have hj : j < stageCount ((List.replicate (tower j) true).length + 1) := by
      by_contra hge
      have h1 := (stageCount_spec ((List.replicate (tower j) true).length + 1)).2
      have h2 : tower (stageCount ((List.replicate (tower j) true).length + 1)) ≤ tower j := by
        have hle : stageCount ((List.replicate (tower j) true).length + 1) ≤ j := by omega
        rcases Nat.eq_or_lt_of_le hle with heq | hlt
        · rw [heq]
        · exact Nat.le_of_lt (tower_lt_of_lt hlt)
      simp only [List.length_replicate] at h1 h2; omega
    have hpull : ∀ n, j < n → List.replicate (tower j) true ∈ diagPosTable n →
        List.replicate (tower j) true ∈ diagPosTable (j + 1) := by
      intro n
      induction n with
      | zero => intro h; omega
      | succ n ih =>
          intro hjn hmem
          by_cases heq : j = n
          · subst heq; exact hmem
          · simp only [diagPosTable] at hmem
            cases hSim : evalProg (tableOracle (encodeWordList (diagPosTable n)))
                (decodeProg (fstWord (natToWord n))) [List.replicate (tower n) true]
                (2 ^ (tower n / 2)) with
            | none => rw [hSim] at hmem; exact ih (by omega) hmem
            | some r =>
                rcases r with ⟨out, _, _⟩; rw [hSim] at hmem
                cases hbo : wordToBool out with
                | true =>
                    simp only [hbo, ↓reduceIte] at hmem
                    rcases List.mem_cons.mp hmem with heqL | hmem'
                    · have hlen := congrArg List.length heqL
                      simp at hlen
                      exact absurd (tower_inj hlen) heq
                    · exact ih (by omega) hmem'
                | false =>
                    simp only [hbo, Bool.false_eq_true, ↓reduceIte] at hmem
                    exact ih (by omega) hmem
    have hjm : j < m := by
      by_contra hgm
      have htm : tower m ≤ tower j := by
        rcases Nat.eq_or_lt_of_le (show m ≤ j by omega) with heq | hlt
        · rw [heq]
        · exact Nat.le_of_lt (tower_lt_of_lt hlt)
      simp at hx; omega
    have hmemJ := hpull m hjm hy
    exact ⟨_, diagPosTable_mono (by omega : j + 1 ≤ stageCount _) hmemJ, rfl⟩

/-- Every prefix table `tableOracle (encodeWordList (diagPosTable k))` is a subset of `diagPosSep`. -/
theorem diagPosTable_oracleLe_diagPosSep (k : Nat) :
    OracleLe (tableOracle (encodeWordList (diagPosTable k))) diagPosSep := by
  intro q hq
  simp only [tableOracle, decodeWordList_encodeWordList, List.any_eq_true, beq_iff_eq] at hq
  rcases hq with ⟨y, hy, rfl⟩
  obtain ⟨j, hjk, rfl⟩ := diagPosTable_mem_spec hy
  have hlt : (List.replicate (tower j) true).length < tower k := by
    simp [List.length_replicate]; exact tower_lt_of_lt hjk
  rw [diagPosSep_eq_tableOracle hlt]
  simp only [tableOracle, decodeWordList_encodeWordList, List.any_eq_true, beq_iff_eq]
  exact ⟨_, hy, rfl⟩

/-- `diagPosSep` belongs to `E = DTIME(2^{O(n)})`. -/
theorem diagPosSep_inE : InE diagPosSep := by
  let initF : Word → Word := fun _ => pairWord (List.replicate 4 false) (pairWord [] [])
  let codeF : Word → Word := fun w => fstWord (fstWord (sndWord (sndWord w)))
  let argF : Word → Word := fun w => onesOfLen (fstWord (sndWord w))
  let tblF : Word → Word := fun w => sndWord (sndWord (sndWord w))
  let budF : Word → Word := fun w =>
    let x := fstWord w; let cur := fstWord (sndWord w)
    if cur.length ≤ x.length then succWord (halfWord cur) else []
  let okCond : Word → Bool := fun w =>
    let x := fstWord w; let acc := sndWord w
    let cur := fstWord acc; let kW := fstWord (sndWord acc); let tbl := sndWord (sndWord acc)
    decide (cur.length ≤ x.length) && decide (kW.length ≤ x.length) &&
      decide (tbl.length ≤ (x ++ x ++ x ++ x).length)
  let postF : Word → Word := fun u =>
    let w := fstWord u; let sum := sndWord u
    let x := fstWord w; let acc := sndWord w
    let cur := fstWord acc; let kW := fstWord (sndWord acc); let tbl := sndWord (sndWord acc)
    if okCond w then
      let accp := wordToBool sum && wordToBool sum.tail
      let nextLen := pow2Capped (zerosOfLen x) cur
      let newTbl := if accp then pairWord (onesOfLen cur) tbl else tbl
      pairWord nextLen (pairWord (succWord kW) newTbl)
    else acc
  let finF : Word → Word := fun w => [tableOracle (sndWord (sndWord (sndWord w))) (fstWord w)]
  have hInit : PolyFn initF := polyFn_const _
  have hCode : PolyFn codeF := polyFn_fst (polyFn_fst (polyFn_snd (polyFn_snd polyFn_id)))
  have hArg : PolyFn argF := polyFn_comp polyFn_onesOfLen (polyFn_fst (polyFn_snd polyFn_id))
  have hTbl : PolyFn tblF := polyFn_snd (polyFn_snd (polyFn_snd polyFn_id))
  have hBud : PolyFn budF := by
    have hX := polyFn_fst polyFn_id; have hCur := polyFn_fst (polyFn_snd polyFn_id)
    have h := polyFn_ite (polyFn_lenLe hCur hX)
      (polyFn_unary .succW (polyFn_comp polyFn_halfWord hCur)) (polyFn_const [])
    exact polyFn_of_eq h (fun _ => by simp [budF, evalUnaryOp])
  have hOk : PolyFn (fun u => [okCond (fstWord u)]) := by
    have hW := polyFn_fst polyFn_id; have hX := polyFn_fst hW; have hAcc := polyFn_snd hW
    have hCur := polyFn_fst hAcc; have hKW := polyFn_fst (polyFn_snd hAcc)
    have hTblW := polyFn_snd (polyFn_snd hAcc)
    have h4X := polyFn_append (polyFn_append (polyFn_append hX hX) hX) hX
    exact polyFn_of_eq (polyFn_andBool (polyFn_andBool (polyFn_lenLe hCur hX) (polyFn_lenLe hKW hX))
      (polyFn_lenLe hTblW h4X)) (fun _ => by simp [okCond])
  have hPost : PolyFn postF := by
    have hW := polyFn_fst polyFn_id; have hSum := polyFn_snd polyFn_id
    have hX := polyFn_fst hW; have hAcc := polyFn_snd hW
    have hCur := polyFn_fst hAcc; have hKW := polyFn_fst (polyFn_snd hAcc)
    have hTblW := polyFn_snd (polyFn_snd hAcc)
    have hSumTail : PolyFn (fun u => (sndWord u).tail) :=
      polyFn_of_eq (polyFn_unary .tailW hSum) (fun _ => rfl)
    have hAccp := polyFn_andBool (polyFn_toBoolWord hSum) (polyFn_toBoolWord hSumTail)
    have hNextLen := polyFn_comp polyFn_pow2Capped (polyFn_pair (polyFn_comp polyFn_zerosOfLen hX) hCur)
    have hNewTbl := polyFn_ite hAccp (polyFn_pair (polyFn_comp polyFn_onesOfLen hCur) hTblW) hTblW
    have hBr := polyFn_pair hNextLen (polyFn_pair (polyFn_unary .succW hKW) hNewTbl)
    exact polyFn_of_eq (polyFn_ite hOk hBr hAcc) (fun _ => by simp [postF, evalUnaryOp])
  have hFin : PolyFn finF :=
    polyFn_of_eq (polyFn_comp polyFn_tableOracle_mem
      (polyFn_pair (polyFn_snd (polyFn_snd (polyFn_snd polyFn_id))) (polyFn_fst polyFn_id)))
      (fun _ => by simp [finF])
  refine inE_of_simLoop (C := 20) (initF := initF) (codeF := codeF) (argF := argF)
    (tblF := tblF) (budF := budF) (q0F := fun _ => []) (q1F := fun _ => [])
    (postF := postF) (finF := finF)
    hInit hCode hArg hTbl hBud (polyFn_const []) (polyFn_const []) hPost hFin ?_ ?_ ?_ ?_
  · intro x; simp [initF, pairWord_length]; omega
  · intro x acc _
    dsimp [budF]; simp only [fstWord_pairWord, sndWord_pairWord]; split_ifs with hle
    · have h1 : wordToNat (succWord (halfWord (fstWord acc))) = 2 ^ ((fstWord acc).length / 2) := by
        simpa [halfWord] using wordToNat_succ_replicate_false ((fstWord acc).length / 2)
      rw [h1]; exact Nat.pow_le_pow_right (by omega) (by omega)
    · simp [wordToNat]
  · intro x acc hacc
    set w := pairWord x acc
    set sW := simSummary (codeF w) (argF w) (tblF w) (budF w) [] []
    change (postF (pairWord w sW)).length ≤ 20 * (x.length + 1)
    dsimp only [postF, okCond, w]; simp only [fstWord_pairWord, sndWord_pairWord]
    by_cases hok : (decide ((fstWord acc).length ≤ x.length) &&
        decide ((fstWord (sndWord acc)).length ≤ x.length) &&
        decide ((sndWord (sndWord acc)).length ≤ (x ++ x ++ x ++ x).length)) = true
    · simp only [hok, ↓reduceIte]
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.length_append] at hok
      have hnl : (pow2Capped (zerosOfLen x) (fstWord acc)).length ≤ x.length + 1 := by
        rw [pow2Capped_length, show (zerosOfLen x).length = x.length by simp [zerosOfLen]]; omega
      have hsk : (succWord (fstWord (sndWord acc))).length ≤ x.length + 1 := by
        have := succWord_length_le (fstWord (sndWord acc)); omega
      have hnt : (if (wordToBool sW && wordToBool sW.tail) = true
          then pairWord (onesOfLen (fstWord acc)) (sndWord (sndWord acc))
          else sndWord (sndWord acc)).length ≤ 6 * x.length + 1 := by
        split_ifs
        · simp only [pairWord_length, onesOfLen, List.length_replicate]; omega
        · omega
      simp only [pairWord_length]; omega
    · simp only [hok, Bool.false_eq_true, ↓reduceIte]; exact hacc
  · intro x
    let stepFn : Word → Word := fun acc =>
      let w := pairWord x acc
      postF (pairWord w (simSummary (codeF w) (argF w) (tblF w) (budF w) [] []))
    let stateAt : Nat → Word
      | 0 => initF x
      | k + 1 =>
          pairWord (List.replicate (min (tower (k + 1)) (x.length + 1)) false)
            (pairWord (natToWord (k + 1)) (encodeWordList (diagPosTable (k + 1))))
    have hStateLt : ∀ k < stageCount (x.length + 1),
        stateAt k = pairWord (List.replicate (tower k) false)
          (pairWord (natToWord k) (encodeWordList (diagPosTable k))) := by
      intro k hk
      have htk : tower k < x.length + 1 := (stageCount_spec (x.length + 1)).1 k hk
      cases k with
      | zero => simp [stateAt, initF, tower, natToWord, diagPosTable]
      | succ k' =>
          have h1 : min (tower (k' + 1)) (x.length + 1) = tower (k' + 1) := by omega
          simp [stateAt, h1]
    have hAdv : ∀ k < stageCount (x.length + 1), stepFn (stateAt k) = stateAt (k + 1) := by
      intro k hk
      have htk : tower k < x.length + 1 := (stageCount_spec (x.length + 1)).1 k hk
      rw [hStateLt k hk]
      have hkLen : (natToWord k).length ≤ x.length := by
        have h1 := word_length_le_wordToNat (natToWord k); rw [wordToNat_natToWord] at h1
        have h2 := tower_ge_add k; omega
      have htblLen : (encodeWordList (diagPosTable k)).length ≤ 4 * x.length := by
        cases k with
        | zero => simp [diagPosTable]
        | succ k' =>
            have h1 := diagPosTable_encode_len k'
            have h2 := tower_strictMono k'; omega
      have hok : okCond (pairWord x (pairWord (List.replicate (tower k) false)
          (pairWord (natToWord k) (encodeWordList (diagPosTable k))))) = true := by
        simp [okCond, hkLen, show tower k ≤ x.length by omega]; omega
      have hbudEq : budF (pairWord x (pairWord (List.replicate (tower k) false)
          (pairWord (natToWord k) (encodeWordList (diagPosTable k))))) =
          succWord (halfWord (List.replicate (tower k) false)) := by
        simp [budF, show tower k ≤ x.length by omega]
      have hbudNat : wordToNat (succWord (halfWord (List.replicate (tower k) false))) = 2 ^ (tower k / 2) := by
        simpa [halfWord] using wordToNat_succ_replicate_false (tower k / 2)
      have hnextLen : pow2Capped (zerosOfLen x) (List.replicate (tower k) false) =
          List.replicate (min (tower (k + 1)) (x.length + 1)) false := by
        rw [pow2Capped_zerosOfLen, List.length_replicate]; rfl
      have hones : onesOfLen (List.replicate (tower k) false) = List.replicate (tower k) true := by
        simp [onesOfLen]
      dsimp only [stepFn, postF, codeF, argF, tblF]
      simp only [fstWord_pairWord, sndWord_pairWord, hok, ↓reduceIte, hbudEq, hnextLen, hones,
        ← natToWord_succ]
      congr 2
      simp only [simSummary, hbudNat]
      rw [diagPosTable]
      cases evalProg (tableOracle (encodeWordList (diagPosTable k)))
          (decodeProg (fstWord (natToWord k))) [List.replicate (tower k) true] (2 ^ (tower k / 2)) with
      | none => simp [wordToBool]
      | some r =>
          rcases r with ⟨out, _, _⟩; dsimp only
          have hwt : ∀ b (w : Word), wordToBool (b :: w) = b := fun b _ => by cases b <;> rfl
          simp only [List.tail_cons, hwt, Bool.true_and]
          split_ifs <;> rfl
    have hFix : stepFn (stateAt (stageCount (x.length + 1))) = stateAt (stageCount (x.length + 1)) := by
      have hge := (stageCount_spec (x.length + 1)).2
      have hokF : okCond (pairWord x (stateAt (stageCount (x.length + 1)))) = false := by
        cases hsc : stageCount (x.length + 1) with
        | zero =>
            rw [hsc] at hge; have : tower 0 = 4 := rfl
            simp [stateAt, initF, okCond, show ¬4 ≤ x.length by omega]
        | succ k' =>
            rw [hsc] at hge
            simp [stateAt, okCond, show ¬min (tower (k' + 1)) (x.length + 1) ≤ x.length by omega]
      dsimp only [stepFn, postF]; simp [hokF]
    have hIter := iterate_tower_stage hAdv hFix x.length
    have hMin : min x.length (stageCount (x.length + 1)) = stageCount (x.length + 1) :=
      Nat.min_eq_right (stageCount_le_of_le_succ (le_refl _))
    change wordToBool (finF (pairWord x (Nat.iterate stepFn x.length (stateAt 0)))) = diagPosSep x
    rw [hIter, hMin]
    have hTblFinal : sndWord (sndWord (stateAt (stageCount (x.length + 1)))) =
        encodeWordList (diagPosTable (stageCount (x.length + 1))) := by
      cases stageCount (x.length + 1) with
      | zero => simp [stateAt, initF, diagPosTable]
      | succ n => simp [stateAt]
    simp [finF, hTblFinal, tableOracle, decodeWordList_encodeWordList, diagPosSep]

/-- `diagPosSepᶜ` is NOT positive-Turing reducible to `diagPosSep` (separating `≤_pos^p ⊊ ≤_T^p` on `E`). -/
theorem diagPosSep_compl_not_posTuring : ¬ PolyPosTuringRed (compLang diagPosSep) diagPosSep := by
  rintro ⟨p, c, hcl, hHalt, hMono, hDec⟩
  obtain ⟨k, hcode, hdom⟩ := exists_stage_for_prog p c
  set arg := List.replicate (tower k) true
  set Tk := tableOracle (encodeWordList (diagPosTable k))
  obtain ⟨out₁, s₁, qs₁, hEv1⟩ := hHalt Tk arg
  obtain ⟨out₂, s₂, qs₂, hEv2⟩ := hHalt diagPosSep arg
  have hfuel : polyBound c arg.length ≤ 2 ^ (tower k / 2) := by
    have h1 : polyBound c arg.length ≤ polyBound c (tower k + 2) := by
      simp only [arg, List.length_replicate]; exact polyBound_mono_n c (by omega)
    omega
  have hEv1' := evalProg_fuel_mono hfuel hEv1
  have hDec2 := hDec arg out₂ s₂ qs₂ hEv2
  have hArgStage : diagPosSep arg = tableOracle (encodeWordList (diagPosTable (k + 1))) arg :=
    diagPosSep_eq_tableOracle (by simp only [arg, List.length_replicate]; exact tower_strictMono k)
  cases hb1 : wordToBool out₁ with
  | true =>
      have hmem : arg ∈ diagPosTable (k + 1) := by
        rw [diagPosTable]
        simp only [hcode, decodeProg_encodeProg]
        change arg ∈ match evalProg Tk p [arg] (2 ^ (tower k / 2)) with
          | some (out, _, _) => if wordToBool out = true then arg :: diagPosTable k else diagPosTable k
          | none => diagPosTable k
        simp only [hEv1', hb1, ↓reduceIte]; exact List.mem_cons_self
      have hIn : diagPosSep arg = true := by
        rw [hArgStage]; simp only [tableOracle, decodeWordList_encodeWordList, List.any_eq_true, beq_iff_eq]
        exact ⟨arg, hmem, rfl⟩
      have hOut2T : wordToBool out₂ = true :=
        hMono Tk diagPosSep arg out₁ out₂ s₁ s₂ qs₁ qs₂ (diagPosTable_oracleLe_diagPosSep k) hEv1 hEv2 hb1
      simp [compLang, hIn, hOut2T] at hDec2
  | false =>
      have hTblEq : diagPosTable (k + 1) = diagPosTable k := by
        rw [diagPosTable]
        simp only [hcode, decodeProg_encodeProg]
        change (match evalProg Tk p [arg] (2 ^ (tower k / 2)) with
          | some (out, _, _) => if wordToBool out = true then arg :: diagPosTable k else diagPosTable k
          | none => diagPosTable k) = diagPosTable k
        simp only [hEv1', hb1, Bool.false_eq_true, ↓reduceIte]
      have hNotIn : diagPosSep arg = false := by
        rw [hArgStage, hTblEq]
        simp only [tableOracle, decodeWordList_encodeWordList]
        apply Bool.eq_false_iff.mpr; intro h
        rw [List.any_eq_true] at h; rcases h with ⟨y, hy, heq⟩
        have hyeq : y = arg := beq_iff_eq.mp heq
        subst hyeq
        obtain ⟨j, hjk, hjEq⟩ := diagPosTable_mem_spec hy
        have hlen := congrArg List.length hjEq; simp [arg] at hlen
        exact absurd (tower_inj hlen) (by omega)
      have hAgree : ∀ q ∈ qs₁, Tk q = diagPosSep q := by
        intro q hq
        have hql := evalProg_query_length_le hEv1 hq
        have hs1 := evalProg_steps_le hEv1
        simp only [envMaxLen_cons, envMaxLen_nil, Nat.max_zero, arg, List.length_replicate] at hql
        have hlt : q.length < tower (k + 1) := by
          have hni := stage_no_interference k; omega
        rw [diagPosSep_eq_tableOracle hlt, hTblEq]
      have hEv1D := evalProg_oracle_ext hEv1 hAgree
      rw [hEv1D] at hEv2
      have houtEq : out₁ = out₂ := (Prod.mk.inj (Option.some.inj hEv2)).1
      subst houtEq; simp [compLang, hNotIn, hb1] at hDec2

/-! ### Diagonalization 3: `diagDisjA, diagDisjB ∈ InE` separating `≤_d^p` / `≤_c^p` from `≤_m^p` -/

/-- Recursive finite-table construction of `diagDisjB`: at stage `k`, tests the `k`-th many-one
candidate on `1^{tower k}` and selectively places at most one of `0 :: 1^{tower k}` or
`1 :: 1^{tower k}` into `diagDisjB` to defeat every `PolyManyOneRed diagDisjA diagDisjB`. -/
def diagDisjTable : Nat → List Word
  | 0 => []
  | k + 1 =>
      let prev := diagDisjTable k
      let arg := List.replicate (tower k) true
      let q0 := false :: arg
      let q1 := true :: arg
      match evalProg (tableOracle (encodeWordList prev))
          (decodeProg (fstWord (natToWord k))) [arg] (2 ^ (tower k / 2)) with
      | some (out, _, _) =>
          if out == q0 then q1 :: prev
          else if out == q1 then q0 :: prev
          else if tableOracle (encodeWordList prev) out then prev
          else q0 :: prev
      | none => prev

/-- Every member of `diagDisjTable k` is `false :: 1^{tower j}` or `true :: 1^{tower j}` for some `j < k`. -/
theorem diagDisjTable_mem_spec :
    ∀ {k : Nat} {y : Word}, y ∈ diagDisjTable k →
      ∃ j < k, y = false :: List.replicate (tower j) true ∨ y = true :: List.replicate (tower j) true
  | 0, _, hy => by simp [diagDisjTable] at hy
  | k + 1, y, hy => by
      simp only [diagDisjTable] at hy
      cases hSim : evalProg (tableOracle (encodeWordList (diagDisjTable k)))
          (decodeProg (fstWord (natToWord k))) [List.replicate (tower k) true] (2 ^ (tower k / 2)) with
      | none =>
          rw [hSim] at hy; obtain ⟨j, hj, h⟩ := diagDisjTable_mem_spec hy; exact ⟨j, by omega, h⟩
      | some r =>
          rcases r with ⟨out, _, _⟩; simp only [hSim] at hy
          split_ifs at hy
          · rcases List.mem_cons.mp hy with rfl | hy'
            · exact ⟨k, by omega, Or.inr rfl⟩
            · obtain ⟨j, hj, h⟩ := diagDisjTable_mem_spec hy'; exact ⟨j, by omega, h⟩
          · rcases List.mem_cons.mp hy with rfl | hy'
            · exact ⟨k, by omega, Or.inl rfl⟩
            · obtain ⟨j, hj, h⟩ := diagDisjTable_mem_spec hy'; exact ⟨j, by omega, h⟩
          · obtain ⟨j, hj, h⟩ := diagDisjTable_mem_spec hy; exact ⟨j, by omega, h⟩
          · rcases List.mem_cons.mp hy with rfl | hy'
            · exact ⟨k, by omega, Or.inl rfl⟩
            · obtain ⟨j, hj, h⟩ := diagDisjTable_mem_spec hy'; exact ⟨j, by omega, h⟩

/-- Monotonicity of `diagDisjTable`. -/
theorem diagDisjTable_mono {j k : Nat} (hjk : j ≤ k) {y : Word} (hy : y ∈ diagDisjTable j) :
    y ∈ diagDisjTable k := by
  induction k with
  | zero =>
      obtain rfl : j = 0 := by omega
      exact hy
  | succ m ih =>
      by_cases h : j = m + 1
      · subst h; exact hy
      · have hm := ih (by omega)
        rw [diagDisjTable]
        cases evalProg (tableOracle (encodeWordList (diagDisjTable m)))
            (decodeProg (fstWord (natToWord m))) [List.replicate (tower m) true] (2 ^ (tower m / 2)) with
        | none => exact hm
        | some r => rcases r with ⟨out, _, _⟩; dsimp only; split_ifs <;> simp [hm]

/-- Linear encoded-length bound on `diagDisjTable (k + 1)`: `≤ 4 * (tower k + 1)`. -/
theorem diagDisjTable_encode_len : ∀ k : Nat, (encodeWordList (diagDisjTable (k + 1))).length ≤ 4 * (tower k + 1)
  | 0 => by
      rw [diagDisjTable]
      cases evalProg (tableOracle (encodeWordList (diagDisjTable 0)))
          (decodeProg (fstWord (natToWord 0))) [List.replicate (tower 0) true] (2 ^ (tower 0 / 2)) with
      | none => simp [diagDisjTable]
      | some r =>
          rcases r with ⟨out, _, _⟩; dsimp only
          split_ifs <;> simp [diagDisjTable, pairWord_length, tower]
  | k + 1 => by
      have ih := diagDisjTable_encode_len k
      have htw := three_mul_add_three_le_pow2 (tower_ge_four k)
      have ht1 : tower (k + 1) = 2 ^ tower k := rfl
      have hmono : tower k ≤ tower (k + 1) := Nat.le_of_lt (tower_strictMono k)
      rw [diagDisjTable]
      cases evalProg (tableOracle (encodeWordList (diagDisjTable (k + 1))))
          (decodeProg (fstWord (natToWord (k + 1)))) [List.replicate (tower (k + 1)) true]
          (2 ^ (tower (k + 1) / 2)) with
      | none => dsimp only; omega
      | some r =>
          rcases r with ⟨out, _, _⟩; dsimp only
          split_ifs
          · simp only [encodeWordList_cons, pairWord_length, List.length_cons, List.length_replicate]
            have : 4 * (tower k + 1) + 1 ≤ 2 * (tower (k + 1) + 1) := by rw [ht1]; omega
            omega
          · simp only [encodeWordList_cons, pairWord_length, List.length_cons, List.length_replicate]
            have : 4 * (tower k + 1) + 1 ≤ 2 * (tower (k + 1) + 1) := by rw [ht1]; omega
            omega
          · omega
          · simp only [encodeWordList_cons, pairWord_length, List.length_cons, List.length_replicate]
            have : 4 * (tower k + 1) + 1 ≤ 2 * (tower (k + 1) + 1) := by rw [ht1]; omega
            omega

/-- Concrete target language `diagDisjB ∈ E` (non-`P`-selective) separating `≤_d^p` from `≤_m^p`. -/
def diagDisjB (x : Word) : Bool := (diagDisjTable (stageCount x.length)).any (· == x)

/-- Concrete source language `diagDisjA ∈ E`: `x ∈ diagDisjA ↔ (false :: x ∈ diagDisjB ∨ true :: x ∈ diagDisjB)`. -/
def diagDisjA (x : Word) : Bool := diagDisjB (false :: x) || diagDisjB (true :: x)

/-- Exact stage stability for `diagDisjB`: for every `m` with `x.length ≤ tower m`,
`diagDisjB x = tableOracle (encodeWordList (diagDisjTable m)) x`. -/
theorem diagDisjB_eq_tableOracle {m : Nat} {x : Word} (hx : x.length ≤ tower m) :
    diagDisjB x = tableOracle (encodeWordList (diagDisjTable m)) x := by
  have hm : stageCount x.length ≤ m := by
    by_contra hgt
    have hlt := (stageCount_spec x.length).1 m (by omega)
    omega
  simp only [diagDisjB, tableOracle, decodeWordList_encodeWordList]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨y, hy, rfl⟩; exact ⟨y, diagDisjTable_mono hm hy, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨j, hjm, hjEq⟩ := diagDisjTable_mem_spec hy
    have hyLen : y.length = tower j + 1 := by rcases hjEq with rfl | rfl <;> simp
    have hj : j < stageCount y.length := by
      by_contra hge
      have h1 := (stageCount_spec y.length).2
      have h2 : tower (stageCount y.length) ≤ tower j := by
        rcases Nat.eq_or_lt_of_le (show stageCount y.length ≤ j by omega) with heq | hlt
        · rw [heq]
        · exact Nat.le_of_lt (tower_lt_of_lt hlt)
      omega
    have hpull : ∀ n, j < n → y ∈ diagDisjTable n → y ∈ diagDisjTable (j + 1) := by
      intro n; induction n with
      | zero => intro h; omega
      | succ n ih =>
          intro hjn hmem
          by_cases heq : j = n
          · subst heq; exact hmem
          · simp only [diagDisjTable] at hmem
            cases hSim : evalProg (tableOracle (encodeWordList (diagDisjTable n)))
                (decodeProg (fstWord (natToWord n))) [List.replicate (tower n) true]
                (2 ^ (tower n / 2)) with
            | none => rw [hSim] at hmem; exact ih (by omega) hmem
            | some r =>
                rcases r with ⟨out, _, _⟩; simp only [hSim] at hmem
                split_ifs at hmem
                · rcases List.mem_cons.mp hmem with heqL | hmem'
                  · have hlen := congrArg List.length heqL; simp [hyLen] at hlen
                    exact absurd (tower_inj hlen) heq
                  · exact ih (by omega) hmem'
                · rcases List.mem_cons.mp hmem with heqL | hmem'
                  · have hlen := congrArg List.length heqL; simp [hyLen] at hlen
                    exact absurd (tower_inj hlen) heq
                  · exact ih (by omega) hmem'
                · exact ih (by omega) hmem
                · rcases List.mem_cons.mp hmem with heqL | hmem'
                  · have hlen := congrArg List.length heqL; simp [hyLen] at hlen
                    exact absurd (tower_inj hlen) heq
                  · exact ih (by omega) hmem'
    exact ⟨y, diagDisjTable_mono (by omega : j + 1 ≤ stageCount y.length) (hpull m hjm hy), rfl⟩

/-- Shared `InE` driver computing `diagDisjTable (stageCount (x.length + shift))` for `shift ∈ {0, 1}`. -/
private theorem inE_diagDisj_core (shift : Bool) {L : Lang} {finF : Word → Word} (hFin : PolyFn finF)
    (hDecFin : ∀ x,
      wordToBool (finF (pairWord x (encodeWordList
        (diagDisjTable (stageCount (x.length + if shift then 1 else 0)))))) = L x) :
    InE L := by
  let initF : Word → Word := fun _ => pairWord (List.replicate 4 false) (pairWord [] [])
  let codeF : Word → Word := fun w => fstWord (fstWord (sndWord (sndWord w)))
  let argF : Word → Word := fun w => onesOfLen (fstWord (sndWord w))
  let tblF : Word → Word := fun w => sndWord (sndWord (sndWord w))
  let q0F : Word → Word := fun w => false :: onesOfLen (fstWord (sndWord w))
  let q1F : Word → Word := fun w => true :: onesOfLen (fstWord (sndWord w))
  let activeW : Word → Word → Bool := fun x cur =>
    if shift then decide (cur.length ≤ x.length) else decide ((false :: cur).length ≤ x.length)
  let budF : Word → Word := fun w =>
    let x := fstWord w; let cur := fstWord (sndWord w)
    if activeW x cur then succWord (halfWord cur) else []
  let okCond : Word → Bool := fun w =>
    let x := fstWord w; let acc := sndWord w
    let cur := fstWord acc; let kW := fstWord (sndWord acc); let tbl := sndWord (sndWord acc)
    activeW x cur && decide (kW.length ≤ x.length) &&
      decide (tbl.length ≤ (x ++ x ++ x ++ x ++ [false, false, false, false]).length)
  let postF : Word → Word := fun u =>
    let w := fstWord u; let sum := sndWord u
    let x := fstWord w; let acc := sndWord w
    let cur := fstWord acc; let kW := fstWord (sndWord acc); let tbl := sndWord (sndWord acc)
    if okCond w then
      let b0 := wordToBool sum
      let eq0 := wordToBool sum.tail.tail
      let eq1 := wordToBool sum.tail.tail.tail
      let inT := wordToBool sum.tail.tail.tail.tail
      let nextLen := pow2Capped (zerosOfLen x) cur
      let q0 := false :: onesOfLen cur
      let q1 := true :: onesOfLen cur
      let newTbl :=
        if b0 then
          if eq0 then pairWord q1 tbl
          else if eq1 then pairWord q0 tbl
          else if inT then tbl
          else pairWord q0 tbl
        else tbl
      pairWord nextLen (pairWord (succWord kW) newTbl)
    else acc
  let finWrap : Word → Word := fun w => finF (pairWord (fstWord w) (sndWord (sndWord (sndWord w))))
  have hInit : PolyFn initF := polyFn_const _
  have hCode : PolyFn codeF := polyFn_fst (polyFn_fst (polyFn_snd (polyFn_snd polyFn_id)))
  have hArg : PolyFn argF := polyFn_comp polyFn_onesOfLen (polyFn_fst (polyFn_snd polyFn_id))
  have hTbl : PolyFn tblF := polyFn_snd (polyFn_snd (polyFn_snd polyFn_id))
  have hQ0 : PolyFn q0F := polyFn_of_eq (polyFn_unary (.consBit false) hArg) (fun _ => rfl)
  have hQ1 : PolyFn q1F := polyFn_of_eq (polyFn_unary (.consBit true) hArg) (fun _ => rfl)
  have hActive : ∀ {fX fC : Word → Word}, PolyFn fX → PolyFn fC → PolyFn (fun u => [activeW (fX u) (fC u)]) := by
    intro fX fC hfX hfC
    cases shift with
    | true => exact polyFn_of_eq (polyFn_lenLe hfC hfX) (fun _ => by simp [activeW])
    | false =>
        have hFC : PolyFn (fun u => false :: fC u) := polyFn_of_eq (polyFn_unary (.consBit false) hfC) (fun _ => rfl)
        exact polyFn_of_eq (polyFn_lenLe hFC hfX) (fun _ => by simp [activeW])
  have hBud : PolyFn budF := by
    have hX := polyFn_fst polyFn_id; have hCur := polyFn_fst (polyFn_snd polyFn_id)
    have h := polyFn_ite (hActive hX hCur)
      (polyFn_unary .succW (polyFn_comp polyFn_halfWord hCur)) (polyFn_const [])
    exact polyFn_of_eq h (fun _ => by simp [budF, evalUnaryOp])
  have hOk : PolyFn (fun u => [okCond (fstWord u)]) := by
    have hW := polyFn_fst polyFn_id; have hX := polyFn_fst hW; have hAcc := polyFn_snd hW
    have hCur := polyFn_fst hAcc; have hKW := polyFn_fst (polyFn_snd hAcc)
    have hTblW := polyFn_snd (polyFn_snd hAcc)
    have h4X := polyFn_append (polyFn_append (polyFn_append (polyFn_append hX hX) hX) hX)
      (polyFn_const [false, false, false, false])
    exact polyFn_of_eq (polyFn_andBool (polyFn_andBool (hActive hX hCur) (polyFn_lenLe hKW hX))
      (polyFn_lenLe hTblW h4X)) (fun _ => by simp [okCond])
  have hPost : PolyFn postF := by
    have hW := polyFn_fst polyFn_id; have hSum := polyFn_snd polyFn_id
    have hX := polyFn_fst hW; have hAcc := polyFn_snd hW
    have hCur := polyFn_fst hAcc; have hKW := polyFn_fst (polyFn_snd hAcc)
    have hTblW := polyFn_snd (polyFn_snd hAcc)
    have hT1 : PolyFn (fun u => (sndWord u).tail) := polyFn_of_eq (polyFn_unary .tailW hSum) (fun _ => rfl)
    have hT2 : PolyFn (fun u => (sndWord u).tail.tail) := polyFn_of_eq (polyFn_unary .tailW hT1) (fun _ => rfl)
    have hT3 : PolyFn (fun u => (sndWord u).tail.tail.tail) := polyFn_of_eq (polyFn_unary .tailW hT2) (fun _ => rfl)
    have hT4 : PolyFn (fun u => (sndWord u).tail.tail.tail.tail) :=
      polyFn_of_eq (polyFn_unary .tailW hT3) (fun _ => rfl)
    have hNextLen := polyFn_comp polyFn_pow2Capped (polyFn_pair (polyFn_comp polyFn_zerosOfLen hX) hCur)
    have hOnes := polyFn_comp polyFn_onesOfLen hCur
    have hQ0' : PolyFn (fun u => false :: onesOfLen (fstWord (sndWord (fstWord u)))) :=
      polyFn_of_eq (polyFn_unary (.consBit false) hOnes) (fun _ => rfl)
    have hQ1' : PolyFn (fun u => true :: onesOfLen (fstWord (sndWord (fstWord u)))) :=
      polyFn_of_eq (polyFn_unary (.consBit true) hOnes) (fun _ => rfl)
    have hP0 := polyFn_pair hQ0' hTblW
    have hP1 := polyFn_pair hQ1' hTblW
    have hNT := polyFn_ite hSum (polyFn_ite hT2 hP1 (polyFn_ite hT3 hP0 (polyFn_ite hT4 hTblW hP0))) hTblW
    have hBr := polyFn_pair hNextLen (polyFn_pair (polyFn_unary .succW hKW) hNT)
    exact polyFn_of_eq (polyFn_ite hOk hBr hAcc) (fun _ => by simp [postF, evalUnaryOp])
  have hFinW : PolyFn finWrap :=
    polyFn_comp hFin (polyFn_pair (polyFn_fst polyFn_id) (polyFn_snd (polyFn_snd (polyFn_snd polyFn_id))))
  refine inE_of_simLoop (C := 24) (initF := initF) (codeF := codeF) (argF := argF)
    (tblF := tblF) (budF := budF) (q0F := q0F) (q1F := q1F) (postF := postF) (finF := finWrap)
    hInit hCode hArg hTbl hBud hQ0 hQ1 hPost hFinW ?_ ?_ ?_ ?_
  · intro x; simp [initF, pairWord_length]; omega
  · intro x acc _
    dsimp [budF]; simp only [fstWord_pairWord, sndWord_pairWord]; split_ifs with hact
    · have hle : (fstWord acc).length ≤ x.length := by
        cases shift <;> simp [activeW] at hact <;> omega
      have h1 : wordToNat (succWord (halfWord (fstWord acc))) = 2 ^ ((fstWord acc).length / 2) := by
        simpa [halfWord] using wordToNat_succ_replicate_false ((fstWord acc).length / 2)
      rw [h1]; exact Nat.pow_le_pow_right (by omega) (by omega)
    · simp [wordToNat]
  · intro x acc hacc
    set w := pairWord x acc
    set sW := simSummary (codeF w) (argF w) (tblF w) (budF w) (q0F w) (q1F w)
    change (postF (pairWord w sW)).length ≤ 24 * (x.length + 1)
    dsimp only [postF, okCond, w]; simp only [fstWord_pairWord, sndWord_pairWord]
    by_cases hok : (activeW x (fstWord acc) && decide ((fstWord (sndWord acc)).length ≤ x.length) &&
        decide ((sndWord (sndWord acc)).length ≤ (x ++ x ++ x ++ x ++ [false, false, false, false]).length)) = true
    · simp only [hok, ↓reduceIte]
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.length_append, List.length_cons,
        List.length_nil] at hok
      have hcurLe : (fstWord acc).length ≤ x.length := by
        have ha := hok.1.1; cases shift <;> simp [activeW] at ha <;> omega
      have hnl : (pow2Capped (zerosOfLen x) (fstWord acc)).length ≤ x.length + 1 := by
        rw [pow2Capped_length, show (zerosOfLen x).length = x.length by simp [zerosOfLen]]; omega
      have hsk : (succWord (fstWord (sndWord acc))).length ≤ x.length + 1 := by
        have := succWord_length_le (fstWord (sndWord acc)); omega
      have hnt : (if wordToBool sW = true then
          if wordToBool sW.tail.tail = true then
            pairWord (true :: onesOfLen (fstWord acc)) (sndWord (sndWord acc))
          else if wordToBool sW.tail.tail.tail = true then
            pairWord (false :: onesOfLen (fstWord acc)) (sndWord (sndWord acc))
          else if wordToBool sW.tail.tail.tail.tail = true then sndWord (sndWord acc)
          else pairWord (false :: onesOfLen (fstWord acc)) (sndWord (sndWord acc))
        else sndWord (sndWord acc)).length ≤ 6 * x.length + 12 := by
        split_ifs
        · simp only [pairWord_length, List.length_cons, onesOfLen, List.length_replicate]; omega
        · simp only [pairWord_length, List.length_cons, onesOfLen, List.length_replicate]; omega
        · omega
        · simp only [pairWord_length, List.length_cons, onesOfLen, List.length_replicate]; omega
        · omega
      simp only [pairWord_length]; omega
    · simp only [hok, Bool.false_eq_true, ↓reduceIte]; exact hacc
  · intro x
    let bound := x.length + if shift then 1 else 0
    let stepFn : Word → Word := fun acc =>
      let w := pairWord x acc
      postF (pairWord w (simSummary (codeF w) (argF w) (tblF w) (budF w) (q0F w) (q1F w)))
    let stateAt : Nat → Word
      | 0 => initF x
      | k + 1 =>
          pairWord (List.replicate (min (tower (k + 1)) (x.length + 1)) false)
            (pairWord (natToWord (k + 1)) (encodeWordList (diagDisjTable (k + 1))))
    have hStateLt : ∀ k < stageCount bound,
        stateAt k = pairWord (List.replicate (tower k) false)
          (pairWord (natToWord k) (encodeWordList (diagDisjTable k))) := by
      intro k hk
      have htk : tower k < bound := (stageCount_spec bound).1 k hk
      cases k with
      | zero => simp [stateAt, initF, tower, natToWord, diagDisjTable]
      | succ k' =>
          have h1 : min (tower (k' + 1)) (x.length + 1) = tower (k' + 1) := by
            dsimp [bound] at htk; cases shift <;> simp at htk <;> omega
          simp [stateAt, h1]
    have hAdv : ∀ k < stageCount bound, stepFn (stateAt k) = stateAt (k + 1) := by
      intro k hk
      have htk : tower k < bound := (stageCount_spec bound).1 k hk
      have htkX : tower k ≤ x.length := by dsimp [bound] at htk; cases shift <;> simp at htk <;> omega
      rw [hStateLt k hk]
      have hkLen : (natToWord k).length ≤ x.length := by
        have h1 := word_length_le_wordToNat (natToWord k); rw [wordToNat_natToWord] at h1
        have h2 := tower_ge_add k; omega
      have htblLen : (encodeWordList (diagDisjTable k)).length ≤ 4 * x.length + 4 := by
        cases k with
        | zero => simp [diagDisjTable]
        | succ k' =>
            have h1 := diagDisjTable_encode_len k'
            have h2 := tower_strictMono k'; omega
      have hactT : activeW x (List.replicate (tower k) false) = true := by
        dsimp [bound] at htk; cases shift <;> simp [activeW] at htk ⊢ <;> omega
      have hok : okCond (pairWord x (pairWord (List.replicate (tower k) false)
          (pairWord (natToWord k) (encodeWordList (diagDisjTable k))))) = true := by
        simp [okCond, hactT, hkLen]; omega
      have hbudEq : budF (pairWord x (pairWord (List.replicate (tower k) false)
          (pairWord (natToWord k) (encodeWordList (diagDisjTable k))))) =
          succWord (halfWord (List.replicate (tower k) false)) := by simp [budF, hactT]
      have hbudNat : wordToNat (succWord (halfWord (List.replicate (tower k) false))) = 2 ^ (tower k / 2) := by
        simpa [halfWord] using wordToNat_succ_replicate_false (tower k / 2)
      have hnextLen : pow2Capped (zerosOfLen x) (List.replicate (tower k) false) =
          List.replicate (min (tower (k + 1)) (x.length + 1)) false := by
        rw [pow2Capped_zerosOfLen, List.length_replicate]; rfl
      have hones : onesOfLen (List.replicate (tower k) false) = List.replicate (tower k) true := by
        simp [onesOfLen]
      dsimp only [stepFn, postF, codeF, argF, tblF, q0F, q1F]
      simp only [fstWord_pairWord, sndWord_pairWord, hok, ↓reduceIte, hbudEq, hnextLen, hones,
        ← natToWord_succ]
      congr 2
      simp only [simSummary, hbudNat]
      rw [diagDisjTable]
      cases evalProg (tableOracle (encodeWordList (diagDisjTable k)))
          (decodeProg (fstWord (natToWord k))) [List.replicate (tower k) true] (2 ^ (tower k / 2)) with
      | none => simp [wordToBool]
      | some r =>
          rcases r with ⟨out, _, _⟩; dsimp only
          have hwt : ∀ b (w : Word), wordToBool (b :: w) = b := fun b _ => by cases b <;> rfl
          simp only [List.tail_cons, hwt, ↓reduceIte]
          split_ifs <;> rfl
    have hFix : stepFn (stateAt (stageCount bound)) = stateAt (stageCount bound) := by
      have hge := (stageCount_spec bound).2
      have hokF : okCond (pairWord x (stateAt (stageCount bound))) = false := by
        cases hsc : stageCount bound with
        | zero =>
            rw [hsc] at hge; have : tower 0 = 4 := rfl
            dsimp [bound] at hge
            cases shift <;> simp [stateAt, initF, okCond, activeW] at hge ⊢ <;> omega
        | succ k' =>
            rw [hsc] at hge; dsimp [bound] at hge
            cases shift <;> simp [stateAt, okCond, activeW] at hge ⊢ <;> omega
      dsimp only [stepFn, postF]; simp [hokF]
    have hIter := iterate_tower_stage hAdv hFix x.length
    have hMin : min x.length (stageCount bound) = stageCount bound :=
      Nat.min_eq_right (stageCount_le_of_le_succ (by dsimp [bound]; cases shift <;> simp))
    change wordToBool (finWrap (pairWord x (Nat.iterate stepFn x.length (stateAt 0)))) = L x
    rw [hIter, hMin]
    have hTblFinal : sndWord (sndWord (stateAt (stageCount bound))) =
        encodeWordList (diagDisjTable (stageCount bound)) := by
      cases stageCount bound with
      | zero => simp [stateAt, initF, diagDisjTable]
      | succ n => simp [stateAt]
    simpa [finWrap, hTblFinal, bound] using hDecFin x

/-- `diagDisjB` belongs to `E = DTIME(2^{O(n)})`. -/
theorem diagDisjB_inE : InE diagDisjB :=
  inE_diagDisj_core false
    (polyFn_comp polyFn_tableOracle_mem (polyFn_pair (polyFn_snd polyFn_id) (polyFn_fst polyFn_id)))
    (fun x => by simp [tableOracle, decodeWordList_encodeWordList, diagDisjB])

/-- `diagDisjA` belongs to `E = DTIME(2^{O(n)})`. -/
theorem diagDisjA_inE : InE diagDisjA := by
  have hQ0 : PolyFn (fun w => false :: fstWord w) :=
    polyFn_of_eq (polyFn_unary (.consBit false) (polyFn_fst polyFn_id)) (fun _ => rfl)
  have hQ1 : PolyFn (fun w => true :: fstWord w) :=
    polyFn_of_eq (polyFn_unary (.consBit true) (polyFn_fst polyFn_id)) (fun _ => rfl)
  have hM0 := polyFn_comp polyFn_tableOracle_mem (polyFn_pair (polyFn_snd polyFn_id) hQ0)
  have hM1 := polyFn_comp polyFn_tableOracle_mem (polyFn_pair (polyFn_snd polyFn_id) hQ1)
  have hFin : PolyFn (fun w => [tableOracle (sndWord w) (false :: fstWord w) ||
      tableOracle (sndWord w) (true :: fstWord w)]) :=
    polyFn_of_eq (polyFn_ite hM0 (polyFn_const [true]) hM1) (fun w => by
      simp only [fstWord_pairWord, sndWord_pairWord, wordToBool_singleton]
      cases tableOracle (sndWord w) (false :: fstWord w) <;> rfl)
  exact inE_diagDisj_core true hFin (fun x => by
    simp [tableOracle, decodeWordList_encodeWordList, diagDisjA, diagDisjB, List.length_cons])

/-- `diagDisjA ≤_d^p diagDisjB` via a nonempty 2-query disjunctive reduction. -/
theorem diagDisjA_polyDisjRed_nonempty :
    ∃ f : Word → Word, PolyFn f ∧ (∀ x, decodeWordList (f x) ≠ []) ∧
      ∀ x, diagDisjA x = (decodeWordList (f x)).any diagDisjB := by
  let f : Word → Word := fun x => encodeWordList [false :: x, true :: x]
  have hf : PolyFn f :=
    polyFn_pair (polyFn_of_eq (polyFn_unary (.consBit false) polyFn_id) (fun _ => rfl))
      (polyFn_pair (polyFn_of_eq (polyFn_unary (.consBit true) polyFn_id) (fun _ => rfl))
        (polyFn_const []))
  refine ⟨f, hf, fun x => by simp only [f, decodeWordList_encodeWordList]; exact List.cons_ne_nil _ _,
    fun x => by simp only [f, decodeWordList_encodeWordList, diagDisjA, List.any_cons, List.any_nil, Bool.or_false]⟩

/-- `diagDisjA` is NOT polynomial-time many-one reducible to `diagDisjB`. -/
theorem diagDisjA_not_polyManyOneRed : ¬ PolyManyOneRed diagDisjA diagDisjB := by
  rintro ⟨f, ⟨p, c, hof, hcl, hev⟩, hred⟩
  obtain ⟨k, hcode, hdom⟩ := exists_stage_for_prog p c
  set arg := List.replicate (tower k) true
  set q0 := false :: arg
  set q1 := true :: arg
  set Tk := tableOracle (encodeWordList (diagDisjTable k))
  obtain ⟨s, hs⟩ := hev arg
  have hfuel : polyBound c arg.length ≤ 2 ^ (tower k / 2) := by
    have h1 : polyBound c arg.length ≤ polyBound c (tower k + 2) := by
      simp only [arg, List.length_replicate]; exact polyBound_mono_n c (by omega)
    omega
  have hEvT : evalProg Tk p [arg] (2 ^ (tower k / 2)) = some (f arg, s, []) :=
    (evalProg_oracleFree hof (evalProg_fuel_mono hfuel hs)).1
  have hOutLen : (f arg).length < tower (k + 1) := by
    have h1 := evalProg_output_length_le hs
    have h2 := evalProg_steps_le hs
    have hargLen : arg.length = tower k := List.length_replicate
    rw [envMaxLen_cons, envMaxLen_nil, Nat.max_zero, hargLen] at h1
    have hni := stage_no_interference k; omega
  have hq0NotK : q0 ∉ diagDisjTable k := by
    intro hm; obtain ⟨j, hjk, h⟩ := diagDisjTable_mem_spec hm
    have hl : q0.length = tower j + 1 := by rcases h with h | h <;> rw [h] <;> simp
    simp [q0, arg] at hl; exact absurd (tower_inj hl) (by omega)
  have hq1NotK : q1 ∉ diagDisjTable k := by
    intro hm; obtain ⟨j, hjk, h⟩ := diagDisjTable_mem_spec hm
    have hl : q1.length = tower j + 1 := by rcases h with h | h <;> rw [h] <;> simp
    simp [q1, arg] at hl; exact absurd (tower_inj hl) (by omega)
  have hq0Le : q0.length ≤ tower (k + 1) := by
    simp only [q0, arg, List.length_cons, List.length_replicate]; have := tower_strictMono k; omega
  have hq1Le : q1.length ≤ tower (k + 1) := by
    simp only [q1, arg, List.length_cons, List.length_replicate]; have := tower_strictMono k; omega
  have hStep : diagDisjTable (k + 1) =
      if f arg == q0 then q1 :: diagDisjTable k
      else if f arg == q1 then q0 :: diagDisjTable k
      else if Tk (f arg) then diagDisjTable k
      else q0 :: diagDisjTable k := by
    rw [diagDisjTable]
    simp only [hcode, decodeProg_encodeProg]
    change (match evalProg Tk p [arg] (2 ^ (tower k / 2)) with
      | some (out, _, _) => if out == q0 then q1 :: diagDisjTable k
          else if out == q1 then q0 :: diagDisjTable k
          else if Tk out then diagDisjTable k else q0 :: diagDisjTable k
      | none => diagDisjTable k) = _
    rw [hEvT]
  have hMemF : ∀ w, w ∉ diagDisjTable k → tableOracle (encodeWordList (diagDisjTable k)) w = false := by
    intro w hw
    apply Bool.eq_false_iff.mpr; intro h
    simp only [tableOracle, decodeWordList_encodeWordList, List.any_eq_true, beq_iff_eq] at h
    rcases h with ⟨y, hy, rfl⟩; exact hw hy
  have hContr := hred arg
  rw [diagDisjA, diagDisjB_eq_tableOracle hq0Le, diagDisjB_eq_tableOracle hq1Le,
      diagDisjB_eq_tableOracle (Nat.le_of_lt hOutLen), hStep] at hContr
  by_cases h0 : f arg = q0
  · rw [h0] at hContr
    have hne : (q1 == q0) = false := beq_false_of_ne (by simp [q0, q1])
    simp only [beq_self_eq_true, ↓reduceIte, tableOracle, decodeWordList_encodeWordList,
      List.any_cons, hne, Bool.false_or] at hContr
    have h0F : (diagDisjTable k).any (· == q0) = false := by
      simpa [tableOracle, decodeWordList_encodeWordList] using hMemF q0 hq0NotK
    simp [h0F] at hContr
  · by_cases h1 : f arg = q1
    · rw [h1] at hContr
      have hb0 : (q1 == q0) = false := beq_false_of_ne (by simp [q0, q1])
      have hne : (q0 == q1) = false := beq_false_of_ne (by simp [q0, q1])
      simp only [hb0, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, tableOracle,
        decodeWordList_encodeWordList, List.any_cons, hne, Bool.false_or] at hContr
      have h1F : (diagDisjTable k).any (· == q1) = false := by
        simpa [tableOracle, decodeWordList_encodeWordList] using hMemF q1 hq1NotK
      simp [h1F] at hContr
    · have hb0 : (f arg == q0) = false := beq_false_of_ne h0
      have hb1 : (f arg == q1) = false := beq_false_of_ne h1
      rw [hb0, hb1] at hContr
      cases hTk : Tk (f arg) with
      | true =>
          simp only [Bool.false_eq_true, ↓reduceIte, hTk] at hContr
          have hF0 := hMemF q0 hq0NotK
          have hF1 := hMemF q1 hq1NotK
          have hTT : tableOracle (encodeWordList (diagDisjTable k)) (f arg) = true := hTk
          simp [hF0, hF1, hTT] at hContr
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, hTk] at hContr
          have hT0 : tableOracle (encodeWordList (q0 :: diagDisjTable k)) q0 = true := by
            simp only [tableOracle, decodeWordList_encodeWordList, List.any_cons, beq_self_eq_true,
              Bool.true_or]
          have hTF : tableOracle (encodeWordList (q0 :: diagDisjTable k)) (f arg) = false := by
            have hne0 : (q0 == f arg) = false := beq_false_of_ne (Ne.symm h0)
            have hTk' : (diagDisjTable k).any (· == f arg) = false := by
              simpa [Tk, tableOracle, decodeWordList_encodeWordList] using hTk
            simp only [tableOracle, decodeWordList_encodeWordList, List.any_cons, hne0, Bool.false_or, hTk']
          change (tableOracle (encodeWordList (q0 :: diagDisjTable k)) q0 ||
              tableOracle (encodeWordList (q0 :: diagDisjTable k)) q1) =
              tableOracle (encodeWordList (q0 :: diagDisjTable k)) (f arg) at hContr
          rw [hT0, hTF] at hContr; simp at hContr

/-- `diagDisjB` is NOT `P`-selective (immediate contrapositive of `sel82_disj_red_pselective_to_m_nonempty`). -/
theorem diagDisjB_not_isPSelective : ¬ IsPSelective diagDisjB := fun hSel =>
  diagDisjA_not_polyManyOneRed (sel82_disj_red_pselective_to_m_nonempty hSel diagDisjA_polyDisjRed_nonempty)

/-- **Flagship Theorem 3 (Selman 1982, Unconditional `E`-Level Reducibility Separations):**
Inside `E = DTIME(2^{O(n)})`, we construct explicit diagonal witnesses separating:
1. `P`-selective `E \ P` (`diagLeftCut`): `diagLeftCut ∈ InE`, `IsPSelective diagLeftCut`,
   `¬ InP diagLeftCut`, `diagLeftCutᶜ ≤_T^p diagLeftCut`, `diagLeftCutᶜ ≰_{pos-formula}^p diagLeftCut`,
   and `diagLeftCutᶜ ≰_m^p diagLeftCut`.
2. Positive Turing vs. Turing (`diagPosSep`): `diagPosSep ∈ InE`, `diagPosSepᶜ ≤_T^p diagPosSep`,
   and `diagPosSepᶜ ≰_pos^p diagPosSep`.
3. Disjunctive & conjunctive vs. many-one (`diagDisjA`, `diagDisjB`): both lie in `InE`,
   `diagDisjA ≤_d^p diagDisjB` and `diagDisjA ≰_m^p diagDisjB`, De Morgan dual
   `diagDisjAᶜ ≤_c^p diagDisjBᶜ` and `diagDisjAᶜ ≰_m^p diagDisjBᶜ`, and `¬ IsPSelective diagDisjB`. -/
theorem sel82_unconditional_e_separations :
    (InE diagLeftCut ∧ IsPSelective diagLeftCut ∧ ¬ InP diagLeftCut ∧
      PolyTuringRed (compLang diagLeftCut) diagLeftCut ∧
      ¬ PolyPosFormulaRed (compLang diagLeftCut) diagLeftCut ∧
      ¬ PolyManyOneRed (compLang diagLeftCut) diagLeftCut) ∧
    (InE diagPosSep ∧ PolyTuringRed (compLang diagPosSep) diagPosSep ∧
      ¬ PolyPosTuringRed (compLang diagPosSep) diagPosSep) ∧
    (InE diagDisjA ∧ InE diagDisjB ∧ ¬ IsPSelective diagDisjB ∧
      PolyDisjRed diagDisjA diagDisjB ∧ ¬ PolyManyOneRed diagDisjA diagDisjB ∧
      PolyConjRed (compLang diagDisjA) (compLang diagDisjB) ∧
      ¬ PolyManyOneRed (compLang diagDisjA) (compLang diagDisjB)) := by
  have hL := diagLeftCut_separates_posFormula_from_turing
  obtain ⟨f, hf, _, hDisj⟩ := diagDisjA_polyDisjRed_nonempty
  have hConj : PolyConjRed (compLang diagDisjA) (compLang diagDisjB) := by
    refine ⟨f, hf, fun x => ?_⟩
    simp only [compLang, hDisj x, List.all_eq_not_any_not]
    have hnot : (decodeWordList (f x)).any (fun y => !(!diagDisjB y)) =
        (decodeWordList (f x)).any diagDisjB := by congr 1; funext y; simp
    rw [hnot]
  have hNotConjM : ¬ PolyManyOneRed (compLang diagDisjA) (compLang diagDisjB) := fun hM =>
    diagDisjA_not_polyManyOneRed (by
      have h1 := polyManyOneRed_compl hM
      simpa [compLang] using h1)
  exact ⟨⟨diagLeftCut_inE, diagLeftCut_isPSelective, diagLeftCut_not_inP, hL.1, hL.2.1, hL.2.2⟩,
    ⟨diagPosSep_inE, compLang_polyTuringRed_self diagPosSep, diagPosSep_compl_not_posTuring⟩,
    ⟨diagDisjA_inE, diagDisjB_inE, diagDisjB_not_isPSelective, ⟨f, hf, hDisj⟩,
      diagDisjA_not_polyManyOneRed, hConj, hNotConjM⟩⟩

/-! ## Section 2: Sharpness Boundaries (`≤_{1-tt}^p`, Empty-Query Constants, Necessity of `P`-Selectivity) -/

/-- Evaluates a 1-query truth table `tbl` (bit `0` for `false`, bit `1` for `true`) on Boolean `b`. -/
def evalOneBitTable (tbl : Word) (b : Bool) : Bool :=
  if b then wordToBool tbl.tail else wordToBool tbl

/-- Polynomial-time `1`-truth-table reducibility (`A ≤_{1-tt}^p B`): computes a single query `qF x`
and a 2-bit truth table `tF x` in `PolyFn` so `A x = evalOneBitTable (tF x) (B (qF x))`. -/
def PolyOneTTRed (A B : Lang) : Prop :=
  ∃ qF tF : Word → Word, PolyFn qF ∧ PolyFn tF ∧
    ∀ x : Word, A x = evalOneBitTable (tF x) (B (qF x))

/-- Every `≤_m^p` reduction is a `≤_{1-tt}^p` reduction (identity truth table `[false, true]`). -/
theorem polyManyOneRed_imp_oneTT {A B : Lang} (h : PolyManyOneRed A B) : PolyOneTTRed A B := by
  rcases h with ⟨f, hf, hred⟩
  refine ⟨f, fun _ => [false, true], hf, polyFn_const [false, true], fun x => ?_⟩
  rw [hred x]; cases B (f x) <;> rfl

/-- Every `≤_{1-tt}^p` reduction is a `≤_tt^p` reduction. -/
theorem polyOneTTRed_imp_tt {A B : Lang} (h : PolyOneTTRed A B) : PolyTTRed A B := by
  rcases h with ⟨qF, tF, hqF, htF, hred⟩
  let qList : Word → Word := fun x => encodeWordList [qF x]
  let evalF : Word → Word := fun w =>
    [evalOneBitTable (tF (fstWord w)) (wordToBool (sndWord w))]
  have hqList : PolyFn qList := polyFn_pair hqF (polyFn_const [])
  have hEvalF : PolyFn evalF := by
    have hT := polyFn_comp htF (polyFn_fst polyFn_id)
    have hTTail : PolyFn (fun w => (tF (fstWord w)).tail) :=
      polyFn_of_eq (polyFn_unary .tailW hT) (fun _ => rfl)
    exact polyFn_of_eq (polyFn_ite (polyFn_snd polyFn_id)
      (polyFn_toBoolWord hTTail) (polyFn_toBoolWord hT))
      (fun w => by cases h : wordToBool (sndWord w) <;> simp [h, evalF, evalOneBitTable])
  refine ⟨qList, evalF, hqList, hEvalF, fun x => ?_⟩
  simp only [qList, evalF, decodeWordList_encodeWordList, List.map_cons, List.map_nil,
    fstWord_pairWord, sndWord_pairWord, wordToBool_singleton]
  exact hred x

/-- Complement is always `1`-truth-table reducible to the language itself (`Aᶜ ≤_{1-tt}^p A`). -/
theorem compLang_polyOneTTRed_self (A : Lang) : PolyOneTTRed (compLang A) A := by
  refine ⟨id, fun _ => [true, false], polyFn_id, polyFn_const [true, false], fun x => ?_⟩
  cases h : A x <;> simp [compLang, evalOneBitTable, h, wordToBool]

/-- **Sharpness 1a:** Downward closure of `NP` under even `≤_{1-tt}^p` (adding a single negation gate)
is equivalent to `NP = co-NP`. Thus positivity is sharp in `sel82_np_closed_downward_under_pos_turing`. -/
theorem sel82_sharpness_one_tt_breaks_np_closure_iff :
    (∀ A B : Lang, PolyOneTTRed A B → InNP B → InNP A) ↔ (∀ L : Lang, InNP L ↔ InCoNP L) := by
  constructor
  · intro hCl L
    constructor
    · intro hL; exact hCl (compLang L) L (compLang_polyOneTTRed_self L) hL
    · intro hCoL
      have h1 := hCl (compLang (compLang L)) (compLang L) (compLang_polyOneTTRed_self (compLang L)) hCoL
      simpa [compLang] using h1
  · intro hEq A B hOne hB
    have hTT := polyOneTTRed_imp_tt hOne
    have hT := polyTTRed_imp_turing hTT
    have hBco : InCoNP B := (hEq B).mp hB
    exact sel82_turing_red_np_inter_conp_in_np hT hB hBco

/-- **Sharpness 1b:** Even `≤_{1-tt}^p` unconditionally breaks the `P`-selective collapse to `≤_m^p`:
`diagLeftCut` is `P`-selective with `diagLeftCutᶜ ≤_{1-tt}^p diagLeftCut`, yet
`diagLeftCutᶜ ≰_m^p diagLeftCut`. -/
theorem sel82_sharpness_one_tt_breaks_pselective_collapse :
    IsPSelective diagLeftCut ∧
    PolyOneTTRed (compLang diagLeftCut) diagLeftCut ∧
    ¬ PolyManyOneRed (compLang diagLeftCut) diagLeftCut :=
  ⟨diagLeftCut_isPSelective, compLang_polyOneTTRed_self diagLeftCut,
    diagLeftCut_separates_posFormula_from_turing.2.2⟩

/-- **Sharpness 2 (Empty-Query / Constant Boundary):**
1. The empty language `emptyOracle` is `P`-selective and `(fun _ => true) ≤_c^p emptyOracle` via the
   empty query list (`[].all = true`), yet `(fun _ => true) ≰_m^p emptyOracle`.
2. The universal language `fun _ => true` is `P`-selective and `emptyOracle ≤_d^p (fun _ => true)` via
   the empty query list (`[].any = false`), yet `emptyOracle ≰_m^p (fun _ => true)`.
Thus the non-triviality / nonempty-query hypotheses in `sel82_disj_red_pselective_to_m` and
`sel82_conj_red_pselective_to_m` are sharp. -/
theorem sel82_sharpness_empty_query_boundaries :
    (IsPSelective emptyOracle ∧
      PolyConjRed (fun _ => true) emptyOracle ∧
      ¬ PolyManyOneRed (fun _ => true) emptyOracle) ∧
    (IsPSelective (fun _ => true) ∧
      PolyDisjRed emptyOracle (fun _ => true) ∧
      ¬ PolyManyOneRed emptyOracle (fun _ => true)) := by
  have hSelEmpty : IsPSelective emptyOracle :=
    ⟨fun x _ => x, polyFn_fst polyFn_id, fun x _ => ⟨Or.inl rfl, fun h => by simp [emptyOracle] at h⟩⟩
  have hSelUniv : IsPSelective (fun _ => true) :=
    ⟨fun x _ => x, polyFn_fst polyFn_id, fun x _ => ⟨Or.inl rfl, fun _ => rfl⟩⟩
  have hConjEmpty : PolyConjRed (fun _ => true) emptyOracle :=
    ⟨fun _ => [], polyFn_const [], fun _ => by simp [decodeWordList, decodeWordListAux]⟩
  have hNotM1 : ¬ PolyManyOneRed (fun _ => true) emptyOracle := by
    rintro ⟨f, _, hred⟩; have := hred []; simp [emptyOracle] at this
  have hDisjUniv : PolyDisjRed emptyOracle (fun _ => true) :=
    ⟨fun _ => [], polyFn_const [], fun _ => by simp [emptyOracle, decodeWordList, decodeWordListAux]⟩
  have hNotM2 : ¬ PolyManyOneRed emptyOracle (fun _ => true) := by
    rintro ⟨f, _, hred⟩; have := hred []; simp [emptyOracle] at this
  exact ⟨⟨hSelEmpty, hConjEmpty, hNotM1⟩, ⟨hSelUniv, hDisjUniv, hNotM2⟩⟩

/-- **Sharpness 3 (Necessity of `P`-Selectivity for `≤_d^p = ≤_m^p` Collapse):**
Without `P`-selectivity on the target language, even nonempty 2-query disjunctive reductions do not
collapse to `≤_m^p` inside `E`: `diagDisjA, diagDisjB ∈ InE`, `¬ IsPSelective diagDisjB`,
`diagDisjA ≤_d^p diagDisjB`, yet `diagDisjA ≰_m^p diagDisjB`. -/
theorem sel82_sharpness_pselective_essential_for_disj_collapse :
    InE diagDisjA ∧ InE diagDisjB ∧ ¬ IsPSelective diagDisjB ∧
    PolyDisjRed diagDisjA diagDisjB ∧ ¬ PolyManyOneRed diagDisjA diagDisjB := by
  have hE := sel82_unconditional_e_separations
  exact ⟨hE.2.2.1, hE.2.2.2.1, hE.2.2.2.2.1, hE.2.2.2.2.2.1, hE.2.2.2.2.2.2.1⟩

/-! ## Section 3: Executable `decide`-Checked Witnesses & Master Theorem -/

/-- Four-word `lexLe`-ordered finite witness domain (`[] < [false] < [false, false] < [true]`). -/
def sel82WitnessDomain : List Word := [[], [false], [false, false], [true]]

/-- Left-cut threshold language on `sel82WitnessDomain` parameterized by cutoff `c ∈ {0, 1, 2, 3, 4}`. -/
def sel82CutLang (c : Nat) (w : Word) : Bool :=
  (sel82WitnessDomain.take c).any (· == w)

/-- **Witness 1 (`decide`):** Exact monotone-formula collapse `(a ∧ b) ∨ (c ∧ d)` via `evalSelectorTree`
across all `5` left-cut thresholds and all `4^4 = 256` query tuples (`1,280` verified instances). -/
theorem sel82_witness_monotone_formula_collapse :
    (List.range 5).all (fun c =>
      sel82WitnessDomain.all fun w0 =>
      sel82WitnessDomain.all fun w1 =>
      sel82WitnessDomain.all fun w2 =>
      sel82WitnessDomain.all fun w3 =>
        let f : PosFormula := .disj (.conj (.query w0) (.query w1)) (.conj (.query w2) (.query w3))
        evalPosFormula (sel82CutLang c) f ==
          sel82CutLang c (evalSelectorTree minLex f)) = true := by
  decide

/-- **Witness 2 (`decide`):** Exact De Morgan dual selector identity
`B (dualSel minLex x y) = (B x && B y)` across all `5` left-cut thresholds and all `16` word pairs. -/
theorem sel82_witness_dualSel_exact_and :
    (List.range 5).all (fun c =>
      sel82WitnessDomain.all fun x =>
      sel82WitnessDomain.all fun y =>
        sel82CutLang c (dualSel minLex x y) == (sel82CutLang c x && sel82CutLang c y)) = true := by
  decide

/-- Concrete 2-query positive `OracleProg` computing `O [false] && O [true]`. -/
def sel82PosAndProg : OracleProg :=
  .ite (.oracleQuery (.const [false])) (.oracleQuery (.const [true])) (.const [false])

/-- Concrete 1-query non-monotone `OracleProg` computing `!O []`. -/
def sel82NegQueryProg : OracleProg :=
  .ite (.oracleQuery (.const [])) (.const [false]) (.const [true])

/-- Structural evaluator for loop-free `OracleProg`s, enabling kernel `decide` witnesses alongside
exact `evalProg` agreement theorems. -/
def evalLoopFree (O : Lang) : OracleProg → List Word → Word
  | .var i, env => env.getD i []
  | .const w, _ => w
  | .unary op e, env => evalUnaryOp op (evalLoopFree O e env)
  | .binary op e₁ e₂, env => evalBinOp op (evalLoopFree O e₁ env) (evalLoopFree O e₂ env)
  | .ite c t f, env =>
      if wordToBool (evalLoopFree O c env) then evalLoopFree O t env else evalLoopFree O f env
  | .oracleQuery q, env => [O (evalLoopFree O q env)]
  | _, _ => []

/-- Finite 2-bit oracle `(b0, b1)` on `{[false], [true]}` for executable witness evaluation. -/
def sel82TwoBitOracle (b0 b1 : Bool) : Lang
  | [false] => b0
  | [true] => b1
  | _ => false

/-- Exact agreement of `evalProg` with `evalLoopFree` on `sel82PosAndProg`. -/
theorem evalProg_sel82PosAndProg (O : Lang) :
    ∃ s qs, evalProg O sel82PosAndProg [[]] 20 = some (evalLoopFree O sel82PosAndProg [[]], s, qs) := by
  unfold sel82PosAndProg
  cases h0 : O [false] <;> simp [evalProg, evalLoopFree, h0, wordToBool]

/-- Exact agreement of `evalProg` with `evalLoopFree` on `sel82NegQueryProg`. -/
theorem evalProg_sel82NegQueryProg (O : Lang) :
    ∃ s qs, evalProg O sel82NegQueryProg [[]] 20 = some (evalLoopFree O sel82NegQueryProg [[]], s, qs) := by
  unfold sel82NegQueryProg
  cases h0 : O [] <;> simp [evalProg, evalLoopFree, h0, wordToBool]

/-- **Witness 3 (`decide`):** Concrete executable verification of `sel82PosAndProg` across all
`16` pairs of 2-bit oracles `(O₁, O₂)`: computes `O₁ [false] && O₁ [true]` and satisfies
monotonicity (`O₁ ⊆ O₂` and `O₁` accepts implies `O₂` accepts). -/
theorem sel82_witness_monotone_oracle_soundness :
    [false, true].all (fun a0 => [false, true].all fun a1 =>
    [false, true].all fun b0 => [false, true].all fun b1 =>
      let o1 := evalLoopFree (sel82TwoBitOracle a0 a1) sel82PosAndProg [[]]
      let o2 := evalLoopFree (sel82TwoBitOracle b0 b1) sel82PosAndProg [[]]
      (wordToBool o1 == (a0 && a1)) &&
      ((!((!a0 || b0) && (!a1 || b1) && wordToBool o1)) || wordToBool o2)) = true := by
  decide

/-- **Witness 4 (`decide`):** Concrete monotonicity counterexample for `sel82NegQueryProg`:
under `emptyOracle ⊆ (fun _ => true)`, `sel82NegQueryProg` accepts (`[true]`) on `emptyOracle` and
rejects (`[false]`) on `fun _ => true`. -/
theorem sel82_witness_nonmonotone_not_failure :
    (wordToBool (evalLoopFree emptyOracle sel82NegQueryProg [[]]) &&
     !wordToBool (evalLoopFree (fun _ => true) sel82NegQueryProg [[]])) = true := by
  decide

/-- **Master Theorem (Selman 1982 — Positive Reducibilities, `P`-Selective Collapse, Unconditional
`E`-Separations & Sharpness):**
Unites:
1. Downward closure of `NP` and `co-NP` under `≤_pos^p`, `P^{NP ∩ co-NP} ⊆ NP`, and the exact
   `NP`-complete characterization `(∀ A, A ≤_T^p K → A ≤_pos^p K) ↔ NP = co-NP`.
2. Collapse of `≤_d^p`, `≤_c^p`, `≤_{pos-formula}^p`, and `≤_{pos-tt}^p` to `≤_m^p` on `P`-selective
   sets, plus `Bᶜ ≤_m^p B → B ∈ P` for `P`-selective `B`.
3. Unconditional `E = DTIME(2^{O(n)})` separations (`diagLeftCut`, `diagPosSep`, `diagDisjA`,
   `diagDisjB`).
4. All three sharp boundary theorems (`≤_{1-tt}^p`, empty-query constants, necessity of
   `P`-selectivity). -/
theorem sel82_positive_reducibilities_and_sharpness_master :
    ((∀ {A B : Lang}, PolyPosTuringRed A B → InNP B → InNP A) ∧
      (∀ {A B : Lang}, PolyPosTuringRed A B → InCoNP B → InCoNP A) ∧
      (∀ {A B : Lang}, PolyTuringRed A B → InNP B → InCoNP B → InNP A) ∧
      (∀ {K : Lang}, IsNPComplete K →
        ((∀ L : Lang, InNP L ↔ InCoNP L) ↔ (∀ A : Lang, PolyTuringRed A K → PolyPosTuringRed A K))) ∧
      ((∀ A B : Lang, InNP B → PolyTuringRed A B → PolyPosTuringRed A B) →
        (∀ L : Lang, InNP L ↔ InCoNP L))) ∧
    ((∀ {A B : Lang}, IsPSelective B → (PolyPosFormulaRed A B ↔ PolyManyOneRed A B)) ∧
      (∀ {B : Lang}, IsPSelective B → PolyManyOneRed (compLang B) B → InP B)) ∧
    ((InE diagLeftCut ∧ IsPSelective diagLeftCut ∧ ¬ InP diagLeftCut ∧
        PolyTuringRed (compLang diagLeftCut) diagLeftCut ∧
        ¬ PolyPosFormulaRed (compLang diagLeftCut) diagLeftCut ∧
        ¬ PolyManyOneRed (compLang diagLeftCut) diagLeftCut) ∧
      (InE diagPosSep ∧ PolyTuringRed (compLang diagPosSep) diagPosSep ∧
        ¬ PolyPosTuringRed (compLang diagPosSep) diagPosSep) ∧
      (InE diagDisjA ∧ InE diagDisjB ∧ ¬ IsPSelective diagDisjB ∧
        PolyDisjRed diagDisjA diagDisjB ∧ ¬ PolyManyOneRed diagDisjA diagDisjB ∧
        PolyConjRed (compLang diagDisjA) (compLang diagDisjB) ∧
        ¬ PolyManyOneRed (compLang diagDisjA) (compLang diagDisjB))) ∧
    (((∀ A B : Lang, PolyOneTTRed A B → InNP B → InNP A) ↔ (∀ L : Lang, InNP L ↔ InCoNP L)) ∧
      (IsPSelective diagLeftCut ∧ PolyOneTTRed (compLang diagLeftCut) diagLeftCut ∧
        ¬ PolyManyOneRed (compLang diagLeftCut) diagLeftCut) ∧
      ((IsPSelective emptyOracle ∧ PolyConjRed (fun _ => true) emptyOracle ∧
          ¬ PolyManyOneRed (fun _ => true) emptyOracle) ∧
        (IsPSelective (fun _ => true) ∧ PolyDisjRed emptyOracle (fun _ => true) ∧
          ¬ PolyManyOneRed emptyOracle (fun _ => true)))) :=
  ⟨⟨fun hRed hB => sel82_np_closed_downward_under_pos_turing hRed hB,
    fun hRed hB => sel82_conp_closed_downward_under_pos_turing hRed hB,
    fun hRed hB hCoB => sel82_turing_red_np_inter_conp_in_np hRed hB hCoB,
    fun hK => (sel82_pos_eq_turing_on_np_iff_np_eq_conp hK).1.trans
      (sel82_pos_eq_turing_on_np_iff_np_eq_conp hK).2.1,
    (sel82_pos_eq_turing_on_np_iff_np_eq_conp universalNP_isNPComplete).2.2.2.2⟩,
   ⟨fun hSel => sel82_pos_formula_pselective_to_m hSel,
    fun hSel hM => sel82_pselective_self_compl_m_imp_inP hSel hM⟩,
   sel82_unconditional_e_separations,
   ⟨sel82_sharpness_one_tt_breaks_np_closure_iff,
    sel82_sharpness_one_tt_breaks_pselective_collapse,
    sel82_sharpness_empty_query_boundaries⟩⟩

end PNP.Sel82
