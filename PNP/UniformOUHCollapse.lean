import PNP.UniformOUHHierarchy

/-!
# Input-Oblivious Unambiguous Hierarchies: Single-Query Promise Reductions & Lookup

This module extends `PNP.UniformOUHHierarchy` with uniform clocked `BinaryMachine` query
compilation, single-query promise reductions (`TR26-352` Lemma 6.4 & Theorem 6.5), and
verified `StackBlock` table lookup (`sbEncListNth`):

1. **Query Compilation (`sbLift`, `compileQueryBuilder`):**
   - Register-lifting across `StackBlock` machines (`sbLift`) and compilation of adaptive
     query-computing `StackBlock`s into polynomial-time `ClockedOracleMachine` query prefixes.
2. **Single-Query Guard & Promise Equivalences (`TR26-352` Lemma 6.4 & Theorem 6.5):**
   - `dependsOnSingleQuery_inBM_P` & `lem_6_4_guarded_single_query` (detecting whether a
     1-query `ClockedOracleMachine` depends on its single query in `P`, forcing promise validity
     whenever the computation is invariant under consistent oracle realizations).
   - `thm_6_5_oup_one_query` (`OUP^{prOUP[1]} = OUP^{OUP[1]}`) and `thm_6_5_up_one_query`
     (`UP^{prUP[1]} = UP^{UP[1]}`) via `tagTotalLen`-tagged single-query language reduction.
3. **Table-Lookup Subroutine (`encListNth`, `sbEncListNth`):**
   - Prefix-free `encList` indexing in polynomial time via `sbEncListNth`, used for `SOUP`
     oracle elimination (`Proposition 6.6`) and tally `NP` oracle simulation (`Theorem 4.1`).
-/

namespace PNP.UniformOUHCollapse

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

/-! ## Section 1: Query Compilation, Single-Query Reductions, and `SOUP` Lowness -/

section SingleQueryAndSOUP

private theorem mkFin_ne'' {k i j : Nat} {hi : i < k} {hj : j < k} (h : i ≠ j) :
    (⟨i, hi⟩ : Fin k) ≠ ⟨j, hj⟩ := fun heq => h (congrArg Fin.val heq)

private def liftReg {k k' : Nat} (hle : k ≤ k') (r : Fin k) : Fin k' :=
  ⟨r.val, Nat.lt_of_lt_of_le r.isLt hle⟩

private theorem liftReg_inj {k k' : Nat} (hle : k ≤ k') {r₁ r₂ : Fin k}
    (h : liftReg hle r₁ = liftReg hle r₂) : r₁ = r₂ :=
  Fin.ext (congrArg (Fin.val : Fin k' → Nat) h)

/-- Embeds a `StackBlock k m` into a larger `k' ≥ k` register machine, leaving upper registers
`≥ k` untouched. -/
def sbLift {k k' m : Nat} (hle : k ≤ k') : StackBlock k m → StackBlock k' m
  | .push r b => .push (liftReg hle r) b
  | .pop r => .pop (liftReg hle r)
  | .nop => .nop
  | .retarget B f => .retarget (sbLift hle B) f
  | .seq A B => .seq (sbLift hle A) (fun q => sbLift hle (B q))
  | .loop B => .loop (sbLift hle B)

private def liftState {k k' : Nat} (_hle : k ≤ k') (st : SBState k) (tail : SBState k') :
    SBState k' :=
  fun i => if h : i.val < k then st ⟨i.val, h⟩ else tail i

private theorem liftState_lt {k k' : Nat} (hle : k ≤ k') (st : SBState k) (tail : SBState k')
    (r : Fin k) : liftState hle st tail (liftReg hle r) = st r := by
  simp [liftState, liftReg, r.isLt]

private theorem liftState_upd {k k' : Nat} (hle : k ≤ k') (st : SBState k) (tail : SBState k')
    (r : Fin k) (w : Word) :
    sbUpd (liftState hle st tail) (liftReg hle r) w = liftState hle (sbUpd st r w) tail := by
  funext i
  by_cases hi : i.val < k
  · by_cases hr : i = liftReg hle r
    · subst hr; simp [sbUpd, liftState, liftReg, r.isLt]
    · have hr' : (⟨i.val, hi⟩ : Fin k) ≠ r := fun h => hr (by rw [← h]; rfl)
      simp [sbUpd, hr, liftState, hi, hr']
  · have hr : i ≠ liftReg hle r := fun h => hi (h ▸ r.isLt)
    simp [sbUpd, hr, liftState, hi]

private theorem stackExec_lift {k k' : Nat} (hle : k ≤ k') :
    ∀ {m : Nat} {B : StackBlock k m} {regs : List Word} {q : Fin m} {regs' : List Word}
      {s pk : Nat},
      StackExec k B regs q regs' s pk →
      ∀ (tail : List Word), tail.length = k' - k →
        ∃ pk', StackExec k' (sbLift hle B) (regs ++ tail) q (regs' ++ tail) s pk' := by
  intro m B regs q regs' s pk hex
  induction hex with
  | nop regs =>
      intro tail _; exact ⟨_, .nop _⟩
  | push r b regs hlen =>
      intro tail ht
      have hlen' : (regs ++ tail).length = k' := by simp [hlen, ht]; omega
      have hr' : r.val < regs.length := by rw [hlen]; exact r.isLt
      have hget : GetElem.getElem (regs ++ tail) r.val (by omega) = GetElem.getElem regs r.val hr' :=
        List.getElem_append_left hr'
      change ∃ pk', StackExec k' (.push (liftReg hle r) b) (regs ++ tail) 0
          (regs.set r.val (b :: regs[r.val]) ++ tail) 1 pk'
      have hex := StackExec.push (liftReg hle r) b (regs ++ tail) hlen'
      have hset : (regs ++ tail).set (liftReg hle r).val
          (b :: GetElem.getElem (regs ++ tail) (liftReg hle r).val (hlen' ▸ (liftReg hle r).isLt)) =
          regs.set r.val (b :: GetElem.getElem regs r.val hr') ++ tail := by
        change (regs ++ tail).set r.val (b :: GetElem.getElem (regs ++ tail) r.val (by omega)) = _
        rw [hget, List.set_append_left _ _ hr']
      rw [hset] at hex
      exact ⟨_, hex⟩
  | pop_empty r regs hlen hempty =>
      intro tail ht
      have hlen' : (regs ++ tail).length = k' := by simp [hlen, ht]; omega
      have hr' : r.val < regs.length := by rw [hlen]; exact r.isLt
      have hget : GetElem.getElem (regs ++ tail) r.val (by omega) = GetElem.getElem regs r.val hr' :=
        List.getElem_append_left hr'
      have he : GetElem.getElem (regs ++ tail) (liftReg hle r).val (hlen' ▸ (liftReg hle r).isLt) = [] := by
        change GetElem.getElem (regs ++ tail) r.val (by omega) = []
        rw [hget]; exact hempty
      exact ⟨_, StackExec.pop_empty (liftReg hle r) (regs ++ tail) hlen' he⟩
  | pop_cons r regs hlen c tl hcons =>
      intro tail ht
      have hlen' : (regs ++ tail).length = k' := by simp [hlen, ht]; omega
      have hr' : r.val < regs.length := by rw [hlen]; exact r.isLt
      have hget : GetElem.getElem (regs ++ tail) r.val (by omega) = GetElem.getElem regs r.val hr' :=
        List.getElem_append_left hr'
      have hc : GetElem.getElem (regs ++ tail) (liftReg hle r).val (hlen' ▸ (liftReg hle r).isLt) = c :: tl := by
        change GetElem.getElem (regs ++ tail) r.val (by omega) = c :: tl
        rw [hget]; exact hcons
      have hex := StackExec.pop_cons (liftReg hle r) (regs ++ tail) hlen' c tl hc
      have hset : (regs ++ tail).set (liftReg hle r).val tl = regs.set r.val tl ++ tail := by
        change (regs ++ tail).set r.val tl = _
        rw [List.set_append_left _ _ hr']
      rw [hset] at hex
      exact ⟨_, hex⟩
  | retarget B f regs q regs' s pk _ ih =>
      intro tail ht
      obtain ⟨pk', hex'⟩ := ih tail ht
      exact ⟨pk', .retarget (sbLift hle B) f (regs ++ tail) q (regs' ++ tail) s pk' hex'⟩
  | seq A B regs q₁ regs₁ q₂ regs' s₁ pk₁ s₂ pk₂ _ _ ihA ihB =>
      intro tail ht
      obtain ⟨p1, hex1⟩ := ihA tail ht
      obtain ⟨p2, hex2⟩ := ihB tail ht
      exact ⟨max p1 p2, .seq (sbLift hle A) (fun q => sbLift hle (B q))
        (regs ++ tail) q₁ (regs₁ ++ tail) q₂ (regs' ++ tail) s₁ p1 s₂ p2 hex1 hex2⟩
  | loop_exit B regs regs' s pk _ ih =>
      intro tail ht
      obtain ⟨pk', hex'⟩ := ih tail ht
      exact ⟨pk', .loop_exit (sbLift hle B) (regs ++ tail) (regs' ++ tail) s pk' hex'⟩
  | loop_step B regs regs₁ regs' s₁ pk₁ s₂ pk₂ _ _ ih1 ih2 =>
      intro tail ht
      obtain ⟨p1, hex1⟩ := ih1 tail ht
      obtain ⟨p2, hex2⟩ := ih2 tail ht
      exact ⟨max p1 p2, .loop_step (sbLift hle B) (regs ++ tail) (regs₁ ++ tail) (regs' ++ tail)
        s₁ p1 s₂ p2 hex1 hex2⟩

private theorem ofFn_liftState {k k' : Nat} (hle : k ≤ k') (st : SBState k) (tail : SBState k') :
    List.ofFn (liftState hle st tail) =
      List.ofFn st ++ List.ofFn (fun i : Fin (k' - k) => tail ⟨k + i.val, by omega⟩) := by
  apply List.ext_getElem (by simp; omega)
  intro i hi1 hi2
  by_cases hik : i < k
  · rw [List.getElem_append_left (by simp; exact hik)]
    simp [liftState, hik]
  · rw [List.getElem_append_right (by simp; omega)]
    simp [liftState, hik, show k + (i - k) = i by omega]

/-- `SB` lifting specification for `sbLift`: running `sbLift hle B` on `liftState hle st tail`
executes `B` on `st` and preserves all registers `≥ k`. -/
theorem sb_lift {k k' m : Nat} (hle : k ≤ k') {B : StackBlock k m} {st st' : SBState k}
    {q : Fin m} {bd : Nat} (hB : SB B st q st' bd) (tail : SBState k') :
    SB (sbLift hle B) (liftState hle st tail) q (liftState hle st' tail) bd := by
  obtain ⟨s, pk, hs, hex⟩ := hB
  obtain ⟨pk', hex'⟩ := stackExec_lift hle hex
    (List.ofFn (fun i : Fin (k' - k) => tail ⟨k + i.val, by omega⟩)) (by simp)
  rw [← ofFn_liftState hle st tail, ← ofFn_liftState hle st' tail] at hex'
  exact ⟨s, pk', hs, hex'⟩

private theorem range_add_split (m d : Nat) :
    List.range (m + d) = List.range m ++ (List.range d).map (fun i => m + i) := by
  induction d with
  | zero => simp
  | succ d ih =>
      rw [← Nat.add_assoc, List.range_succ, ih, List.range_succ, List.map_append,
        List.map_singleton, List.append_assoc]

private theorem filterMap_range_lt_getD (q : Word) :
    ∀ (L : Nat), q.length ≤ L →
      (List.range L).filterMap (fun j =>
        if j < q.length then some (q.getD j false) else none) = q := by
  intro L hL
  have h1 : (List.range L).filterMap (fun j =>
      if h : j < q.length then some q[j] else none) = q := by
    have hsplit : List.range L = List.range q.length ++
        (List.range (L - q.length)).map (fun i => q.length + i) := by
      rw [← range_add_split q.length (L - q.length), Nat.add_sub_of_le hL]
    rw [hsplit, List.filterMap_append]
    have hnil : ((List.range (L - q.length)).map (fun i => q.length + i)).filterMap (fun j =>
        if h : j < q.length then some q[j] else none) = [] := by
      rw [List.filterMap_eq_nil_iff]
      intro a ha
      simp only [List.mem_map, List.mem_range] at ha
      rcases ha with ⟨i, _, rfl⟩
      simp
    rw [hnil, List.append_nil]
    clear hsplit hnil hL
    have heq : (List.range q.length).filterMap (fun j =>
        if h : j < q.length then some q[j] else none) =
        List.ofFn (fun i : Fin q.length => q[i.val]) := by
      clear * -
      induction q with
      | nil => simp
      | cons b t ih =>
          simp only [List.length_cons, List.range_succ_eq_map, List.filterMap_cons,
            Nat.zero_lt_succ, ↓reduceDIte, List.getElem_cons_zero, List.ofFn_succ,
            Fin.val_zero, Fin.val_succ, List.getElem_cons_succ, List.filterMap_map]
          congr 1
          simpa [Function.comp] using ih
    rw [heq]
    apply List.ext_getElem (by simp)
    intro i _ _; simp
  convert h1 using 2
  ext j
  split_ifs with hj
  · simp [List.getD, hj]
  · rfl

private theorem getD_eq_head_drop {q : Word} {j : Nat} :
    q.getD j false = match q.drop j with | true :: _ => true | _ => false := by
  induction q generalizing j with
  | nil => cases j <;> simp [List.getD]
  | cons b t ih =>
      cases j with
      | zero => cases b <;> simp [List.getD]
      | succ j => simpa [List.getD, List.drop_succ_cons] using ih (j := j)

private theorem parseUnary_len_le {w r : Word} {n : Nat}
    (h : SATCertificate.parseUnary w = some (n, r)) : n + r.length + 1 = w.length := by
  induction w generalizing n r with
  | nil => simp [SATCertificate.parseUnary] at h
  | cons b t ih =>
      cases b
      · simp only [SATCertificate.parseUnary, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩; simp
      · simp only [SATCertificate.parseUnary] at h
        cases htl : SATCertificate.parseUnary t with
        | none => simp [htl] at h
        | some pr =>
            rcases pr with ⟨m, r'⟩
            simp only [htl, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            have := ih htl; simp; omega

private theorem unpackPairProof_len_le {pkt a b : Word}
    (h : unpackPairProof pkt = some (a, b)) : a.length + b.length ≤ pkt.length := by
  simp only [unpackPairProof, bind] at h
  cases hpu : SATCertificate.parseUnary pkt with
  | none => simp [hpu] at h
  | some pr =>
      rcases pr with ⟨n, rest⟩
      simp only [hpu, Option.bind_some] at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have hlen := parseUnary_len_le hpu
        simp; omega
      · simp at h

private theorem parseUnary_some_word {w r : Word} {n : Nat}
    (h : SATCertificate.parseUnary w = some (n, r)) :
    w = List.replicate n true ++ false :: r := by
  induction w generalizing n r with
  | nil => simp [SATCertificate.parseUnary] at h
  | cons b t ih =>
      cases b
      · simp only [SATCertificate.parseUnary, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩; rfl
      · simp only [SATCertificate.parseUnary] at h
        cases htl : SATCertificate.parseUnary t with
        | none => simp [htl] at h
        | some pr =>
            rcases pr with ⟨m, r'⟩
            simp only [htl, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            simp [List.replicate_succ, ih htl]

private theorem unpackPairProof_eq_pair {pkt a b : Word}
    (h : unpackPairProof pkt = some (a, b)) : pkt = pairPacket a b := by
  simp only [unpackPairProof, bind] at h
  cases hpu : SATCertificate.parseUnary pkt with
  | none => simp [hpu] at h
  | some pr =>
      rcases pr with ⟨n, rest⟩
      simp only [hpu, Option.bind_some] at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have hpw := parseUnary_some_word hpu
        have hn : (rest.take n).length = n := List.length_take_of_le (by omega)
        simp only [pairPacket, pairProof, SATCertificate.unary, hn]
        rw [hpw]; simp [List.append_assoc, List.take_append_drop]
      · simp at h

private theorem bmClock_mono' {ct₁ kt₁ ct₂ kt₂ : Nat} (h1 : ct₁ ≤ ct₂) (h2 : kt₁ ≤ kt₂)
    (z : Word) : bmClock ct₁ kt₁ z ≤ bmClock ct₂ kt₂ z := by
  simp only [bmClock]
  exact Nat.mul_le_mul h1 (Nat.pow_le_pow_right (by omega) h2)

/-- Compiles any `StackBlock (k + 16) 1` query builder `qFn pkt ans` into
`(p_qcont, p_qbit, cq, kq)` matching `bmBuildQuery p_qcont p_qbit cq kq L_q pkt ans = qFn pkt ans`
whenever `(qFn pkt ans).length ≤ L_q`. -/
theorem compileQueryBuilder (k Cq Dq : Nat) (sbQ : StackBlock (k + 16) 1)
    (qFn : Word → Word → Word)
    (hQLen : ∀ pkt ans : Word, (qFn pkt ans).length ≤ Cq * (pkt.length + ans.length + 2) ^ Dq)
    (hQ : ∀ st : SBState (k + 16),
      (∀ r : Fin (k + 16), r.val < 12 → st r = []) →
      (∀ r : Fin (k + 16), 14 ≤ r.val → st r = []) →
      SB sbQ st 0 (sbUpd st ⟨14, by omega⟩ (qFn (st ⟨12, by omega⟩) (st ⟨13, by omega⟩)))
        (Cq * ((st ⟨12, by omega⟩).length + (st ⟨13, by omega⟩).length + 2) ^ Dq)) :
    ∃ (p_qcont p_qbit : BinaryMachine.Program) (cq kq : Nat),
      ∀ (L_q : Nat) (pkt ans : Word), (qFn pkt ans).length ≤ L_q →
        bmBuildQuery p_qcont p_qbit cq kq L_q pkt ans = qFn pkt ans := by
  let N := k + 20
  let hle : k + 16 ≤ N := by omega
  let rIn : Fin N := ⟨12, by omega⟩
  let rAns : Fin N := ⟨13, by omega⟩
  let rQuery : Fin N := ⟨14, by omega⟩
  let rScr : Fin N := ⟨15, by omega⟩
  let rCopy : Fin N := ⟨k + 16, by omega⟩
  let rTail : Fin N := ⟨k + 17, by omega⟩
  let rJ : Fin N := ⟨k + 18, by omega⟩
  let rQL : Fin N := ⟨k + 19, by omega⟩
  let setup : StackBlock N 2 :=
    sbSeq1 (sbCopyWord N rIn rCopy rScr)
      (sbSeq1 (sbClear N rIn)
        (sbSeq2 (sbUnpackPairTotal N rCopy rIn rTail rScr)
          (sbSeq2 (sbUnpackPairTotal N rTail rAns rJ rScr)
            (sbSeq1 (sbLift hle sbQ) (sbRet 0))
            (sbRet 1))
          (sbRet 1)))
  have hcu1 := sb_unpackPairTotal (k := N) (pkt := rCopy) (rU := rIn) (rV := rTail) (rScr := rScr)
    (mkFin_ne'' (by dsimp [rCopy, rIn]; omega)) (mkFin_ne'' (by dsimp [rCopy, rTail]; omega))
    (mkFin_ne'' (by dsimp [rCopy, rScr]; omega)) (mkFin_ne'' (by dsimp [rIn, rTail]; omega))
    (mkFin_ne'' (by dsimp [rIn, rScr]; omega)) (mkFin_ne'' (by dsimp [rTail, rScr]; omega))
  have hcu2 := sb_unpackPairTotal (k := N) (pkt := rTail) (rU := rAns) (rV := rJ) (rScr := rScr)
    (mkFin_ne'' (by dsimp [rTail, rAns]; omega)) (mkFin_ne'' (by dsimp [rTail, rJ]; omega))
    (mkFin_ne'' (by dsimp [rTail, rScr]; omega)) (mkFin_ne'' (by dsimp [rAns, rJ]; omega))
    (mkFin_ne'' (by dsimp [rAns, rScr]; omega)) (mkFin_ne'' (by dsimp [rJ, rScr]; omega))
  let Dtot := max Dq 2
  let Csetup := Cq + 80
  have hsetup : ∀ x : Word, ∃ st',
      match unpackPairProof x with
      | some (pkt, rest) =>
          match unpackPairProof rest with
          | some (ans, jword) =>
              SB setup (fun i : Fin N => if i.val = 12 then x else []) 0 st'
                (Csetup * (x.length + 2) ^ Dtot) ∧
              st' rQuery = qFn pkt ans ∧ st' rJ = jword ∧
              st' rQL = [] ∧ st' rScr = [] ∧
              (qFn pkt ans).length ≤ Cq * (x.length + 2) ^ Dtot ∧
              jword.length ≤ x.length
          | none =>
              SB setup (fun i : Fin N => if i.val = 12 then x else []) 1 st'
                (Csetup * (x.length + 2) ^ Dtot)
      | none =>
          SB setup (fun i : Fin N => if i.val = 12 then x else []) 1 st'
            (Csetup * (x.length + 2) ^ Dtot) := by
    intro x
    let st0 : SBState N := fun i => if i.val = 12 then x else []
    have ecp := sb_copyWord (src := rIn) (dst := rCopy) (scr := rScr)
      (mkFin_ne'' (show (12 : Nat) ≠ k + 16 by omega))
      (mkFin_ne'' (show (12 : Nat) ≠ 15 by omega))
      (mkFin_ne'' (show k + 16 ≠ 15 by omega)) st0 (by simp [st0, rScr])
    let st1 := sbUpd st0 rCopy (x ++ [])
    have ecl := sb_clear rIn st1
    let st2 := sbUpd st1 rIn []
    have hcp_eq : sbUpd st0 rCopy (st0 rIn ++ st0 rCopy) = st1 := by simp [st1, st0, rIn, rCopy]
    rw [hcp_eq] at ecp
    have hm : 1 ≤ x.length + 2 := by omega
    have hmD : x.length + 2 ≤ (x.length + 2) ^ Dtot := by
      simpa using Nat.pow_le_pow_right hm (show 1 ≤ Dtot by dsimp [Dtot]; omega)
    have h1D : 1 ≤ (x.length + 2) ^ Dtot := Nat.one_le_pow _ _ hm
    have hCeq : Csetup * (x.length + 2) ^ Dtot =
        Cq * (x.length + 2) ^ Dtot + 80 * (x.length + 2) ^ Dtot := by dsimp [Csetup]; ring
    have hst1_in : st1 rIn = x := by
      simp [st1, st0, rIn, rCopy, mkFin_ne'' (show (12 : Nat) ≠ k + 16 by omega)]
    have hst2_eq : ∀ r : Fin N, r ≠ rCopy → r ≠ rIn → st2 r = [] := fun r h1 h2 => by
      simp only [st2, st1, st0, sbUpd, rCopy, rIn] at *
      split_ifs <;> simp only [Fin.ext_iff] at *; try contradiction
    have hst2_cp : st2 rCopy = x := by
      simp [st2, st1, st0, sbUpd, rCopy, rIn, mkFin_ne'' (show (k + 16 : Nat) ≠ 12 by omega)]
    obtain ⟨st3, eu1, hsome1, _⟩ := hcu1 st2 (by simp [st2])
      (hst2_eq rTail (mkFin_ne'' (show k + 17 ≠ k + 16 by omega)) (mkFin_ne'' (show k + 17 ≠ 12 by omega)))
      (hst2_eq rScr (mkFin_ne'' (show 15 ≠ k + 16 by omega)) (mkFin_ne'' (show 15 ≠ 12 by omega)))
    have hst0_in : st0 rIn = x := rfl
    cases hup1 : unpackPairProof x with
    | none =>
        have hup1' : unpackPairProof (st2 rCopy) = none := by rw [hst2_cp, hup1]
        rw [hup1'] at eu1
        refine ⟨st3, ?_⟩
        dsimp only
        exact sb_weaken (sb_seq1 ecp (sb_seq1 ecl (sb_seq2_1 eu1 (sb_ret (1 : Fin 2) st3))))
          (by rw [hCeq, hst2_cp, hst1_in, hst0_in]; omega)
    | some pr1 =>
        rcases pr1 with ⟨pkt, rest⟩
        have hup1' : unpackPairProof (st2 rCopy) = some (pkt, rest) := by rw [hst2_cp, hup1]
        rw [hup1'] at eu1
        have hst3 := hsome1 pkt rest hup1'
        have hlen1 : pkt.length + rest.length ≤ x.length := unpackPairProof_len_le hup1
        have hst3_eq : ∀ r : Fin N, r ≠ rIn → r ≠ rTail → st3 r = [] := fun r h1 h2 => by
          have hr1 : r.val ≠ 12 := fun h => h1 (Fin.ext h)
          have hr2 : r.val ≠ k + 17 := fun h => h2 (Fin.ext h)
          rw [hst3, sbUpd_ne _ (Fin.ne_of_val_ne hr2), sbUpd_ne _ (Fin.ne_of_val_ne hr1)]
          by_cases hr3 : r = rCopy
          · subst hr3; simp [sbUpd]
          · rw [sbUpd_ne _ hr3]
            exact hst2_eq r hr3 (Fin.ne_of_val_ne hr1)
        obtain ⟨st4, eu2, hsome2, _⟩ := hcu2 st3
          (hst3_eq rAns (mkFin_ne'' (show 13 ≠ 12 by omega)) (mkFin_ne'' (show 13 ≠ k + 17 by omega)))
          (hst3_eq rJ (mkFin_ne'' (show k + 18 ≠ 12 by omega)) (mkFin_ne'' (show k + 18 ≠ k + 17 by omega)))
          (hst3_eq rScr (mkFin_ne'' (show 15 ≠ 12 by omega)) (mkFin_ne'' (show 15 ≠ k + 17 by omega)))
        have hst3_t : st3 rTail = rest := by rw [hst3]; simp [sbUpd]
        cases hup2 : unpackPairProof rest with
        | none =>
            have hup2' : unpackPairProof (st3 rTail) = none := by rw [hst3_t, hup2]
            rw [hup2'] at eu2
            refine ⟨st4, ?_⟩
            simp only [hup2]
            exact sb_weaken (sb_seq1 ecp (sb_seq1 ecl (sb_seq2_0 eu1
              (sb_seq2_1 eu2 (sb_ret (1 : Fin 2) st4)))))
              (by rw [hCeq, hst2_cp, hst3_t, hst1_in, hst0_in]; omega)
        | some pr2 =>
            rcases pr2 with ⟨ans, jword⟩
            have hup2' : unpackPairProof (st3 rTail) = some (ans, jword) := by rw [hst3_t, hup2]
            rw [hup2'] at eu2
            have hst4 := hsome2 ans jword hup2'
            have hlen2 : ans.length + jword.length ≤ rest.length := unpackPairProof_len_le hup2
            let stLow : SBState (k + 16) := fun i =>
              if i.val = 12 then pkt else if i.val = 13 then ans else []
            let stTail : SBState N := fun i => if i = rJ then jword else []
            have hst4_lift : st4 = liftState hle stLow stTail := by
              funext i
              simp only [hst4, hst3, st2, st1, st0, liftState, stLow, stTail, sbUpd,
                rIn, rAns, rCopy, rTail, rJ]
              split_ifs <;> simp only [Fin.ext_iff] at * <;> omega
            have eQ := hQ stLow
              (fun r hr => by simp [stLow, show r.val ≠ 12 by omega, show r.val ≠ 13 by omega])
              (fun r hr => by simp [stLow, show r.val ≠ 12 by omega, show r.val ≠ 13 by omega])
            have hL12 : stLow ⟨12, by omega⟩ = pkt := rfl
            have hL13 : stLow ⟨13, by omega⟩ = ans := rfl
            rw [hL12, hL13] at eQ
            have eQ_lift := sb_lift hle eQ stTail
            rw [← hst4_lift] at eQ_lift
            let st5 := liftState hle (sbUpd stLow ⟨14, by omega⟩ (qFn pkt ans)) stTail
            have hpa : pkt.length + ans.length + 2 ≤ x.length + 2 := by omega
            have hDq : Dq ≤ Dtot := le_max_left _ _
            have bQ : Cq * (pkt.length + ans.length + 2) ^ Dq ≤ Cq * (x.length + 2) ^ Dtot :=
              Nat.mul_le_mul_left Cq (le_trans (Nat.pow_le_pow_left hpa Dq)
                (Nat.pow_le_pow_right hm hDq))
            have hqlen_bd : (qFn pkt ans).length ≤ Cq * (x.length + 2) ^ Dtot :=
              le_trans (hQLen pkt ans) bQ
            refine ⟨st5, ?_⟩
            simp only [hup2]
            refine ⟨sb_weaken (sb_seq1 ecp (sb_seq1 ecl (sb_seq2_0 eu1 (sb_seq2_0 eu2
              (sb_seq1 eQ_lift (sb_ret (0 : Fin 2) st5))))))
              (by rw [hCeq, hst2_cp, hst3_t, hst1_in, hst0_in]; omega),
              ?_, ?_, ?_, ?_, hqlen_bd, by omega⟩
            · simp [st5, liftState, sbUpd, rQuery, show (14 : Nat) < k + 16 by omega]
            · simp [st5, liftState, show ¬ rJ.val < k + 16 by dsimp [rJ]; omega, stTail]
            · simp [st5, liftState, show ¬ rQL.val < k + 16 by dsimp [rQL]; omega, stTail,
                rQL, rJ, Fin.ext_iff]
            · simp [st5, liftState, sbUpd, stLow, rScr, show (15 : Nat) < k + 16 by omega,
                Fin.ext_iff]
  let contBody : StackBlock N 2 :=
    sbSeq2 setup
      (sbSeq1 (sbPushLenOnes N rQuery rQL rScr)
        (sbSeq1 (.push rJ true)
          (sbSeq2 (sbUnaryLeClean N rJ rQL rScr) (sbRet 1) (sbRet 0))))
      (sbRet 0)
  let contFn (x : Word) : Bool :=
    match unpackPairProof x with
    | some (pkt, rest) =>
        match unpackPairProof rest with
        | some (ans, jword) => decide (jword.length + 1 ≤ (qFn pkt ans).length)
        | none => false
    | none => false
  let C_cont := 15 * Cq + 120
  have hcont : ∀ x : Word, ∃ st',
      SB contBody (fun i : Fin N => if i.val = 12 then x else [])
        (if contFn x then 1 else 0) st' (C_cont * (x.length + 2) ^ Dtot) := by
    intro x
    obtain ⟨st', hs'⟩ := hsetup x
    have hm : 1 ≤ x.length + 2 := by omega
    have hmD : x.length + 2 ≤ (x.length + 2) ^ Dtot := by
      simpa using Nat.pow_le_pow_right hm (show 1 ≤ Dtot by dsimp [Dtot]; omega)
    have h1D : 1 ≤ (x.length + 2) ^ Dtot := Nat.one_le_pow _ _ hm
    have hCeq : C_cont * (x.length + 2) ^ Dtot =
        Csetup * (x.length + 2) ^ Dtot + 14 * (Cq * (x.length + 2) ^ Dtot) +
        40 * (x.length + 2) ^ Dtot := by dsimp [C_cont, Csetup]; ring
    cases hup1 : unpackPairProof x with
    | none =>
        rw [hup1] at hs'
        have hf : contFn x = false := by simp [contFn, hup1]
        rw [hf]; exact ⟨st', sb_weaken (sb_seq2_1 hs' (sb_ret (0 : Fin 2) st')) (by rw [hCeq]; omega)⟩
    | some pr1 =>
        rcases pr1 with ⟨pkt, rest⟩
        simp only [hup1] at hs'
        cases hup2 : unpackPairProof rest with
        | none =>
            simp only [hup2] at hs'
            have hf : contFn x = false := by simp [contFn, hup1, hup2]
            rw [hf]; exact ⟨st', sb_weaken (sb_seq2_1 hs' (sb_ret (0 : Fin 2) st')) (by rw [hCeq]; omega)⟩
        | some pr2 =>
            rcases pr2 with ⟨ans, jword⟩
            simp only [hup2] at hs'
            rcases hs' with ⟨eset, hq, hj, hql, hscr, hqbd, hjbd⟩
            have epo := sb_pushLenOnes (src := rQuery) (dst := rQL) (scr := rScr)
              (mkFin_ne'' (show (14 : Nat) ≠ k + 19 by omega))
              (mkFin_ne'' (show (14 : Nat) ≠ 15 by omega))
              (mkFin_ne'' (show k + 19 ≠ 15 by omega)) st' hscr
            rw [hq] at epo
            let s1 := sbUpd st' rQL (List.replicate (qFn pkt ans).length true ++ st' rQL)
            have hs1_j : s1 rJ = jword := by
              dsimp [s1]; rw [sbUpd_ne _ (mkFin_ne'' (show k + 18 ≠ k + 19 by omega))]; exact hj
            have hs1_ql : s1 rQL = List.replicate (qFn pkt ans).length true := by
              dsimp [s1]; rw [sbUpd_self, hql, List.append_nil]
            have hs1_scr : s1 rScr = [] := by
              dsimp [s1]; rw [sbUpd_ne _ (mkFin_ne'' (show 15 ≠ k + 19 by omega))]; exact hscr
            have eps := sb_push rJ true s1
            let s2 := sbUpd s1 rJ (true :: jword)
            have hs2_eq : sbUpd s1 rJ (true :: s1 rJ) = s2 := by simp [s2, hs1_j]
            rw [hs2_eq] at eps
            have ele := sb_unaryLeClean (rA := rJ) (rB := rQL) (rScr := rScr)
              (mkFin_ne'' (show k + 18 ≠ k + 19 by omega))
              (mkFin_ne'' (show k + 18 ≠ 15 by omega))
              (mkFin_ne'' (show k + 19 ≠ 15 by omega)) s2
              (by dsimp [s2]; rw [sbUpd_ne _ (mkFin_ne'' (show 15 ≠ k + 18 by omega))]; exact hs1_scr)
            have hs2_j : s2 rJ = true :: jword := by simp [s2]
            have hs2_ql : s2 rQL = List.replicate (qFn pkt ans).length true := by
              dsimp [s2]; rw [sbUpd_ne _ (mkFin_ne'' (show k + 19 ≠ k + 18 by omega))]; exact hs1_ql
            rw [hs2_j, hs2_ql] at ele
            simp only [List.length_cons, List.length_replicate] at ele
            let s3 := sbUpd (sbUpd s2 rJ []) rQL []
            by_cases hdec : jword.length + 1 ≤ (qFn pkt ans).length
            · simp only [hdec, ↓reduceIte] at ele
              have ht : contFn x = true := by simp [contFn, hup1, hup2]; exact hdec
              rw [ht]; exact ⟨s3, sb_weaken (sb_seq2_0 eset (sb_seq1 epo (sb_seq1 eps
                (sb_seq2_0 ele (sb_ret (1 : Fin 2) s3))))) (by rw [hCeq]; omega)⟩
            · simp only [hdec, ↓reduceIte] at ele
              have hf : contFn x = false := by simp [contFn, hup1, hup2]; omega
              rw [hf]; exact ⟨s3, sb_weaken (sb_seq2_0 eset (sb_seq1 epo (sb_seq1 eps
                (sb_seq2_1 ele (sb_ret (0 : Fin 2) s3))))) (by rw [hCeq]; omega)⟩
  obtain ⟨p_qcont, ct_c, kt_c, hspec_c⟩ := sbCompileDecider (k + 5) contBody contFn C_cont Dtot hcont
  let dropStep : StackBlock N 2 :=
    sbIfPop rJ (sbRet 0)
      (sbIfPop rQuery (sbRet 0) (sbRet 1) (sbRet 1))
      (sbIfPop rQuery (sbRet 0) (sbRet 1) (sbRet 1))
  let bitBody : StackBlock N 2 :=
    sbSeq2 setup
      (sbSeq1 (.loop dropStep) (sbIfPop rQuery (sbRet 0) (sbRet 0) (sbRet 1)))
      (sbRet 0)
  let bitFn (x : Word) : Bool :=
    match unpackPairProof x with
    | some (pkt, rest) =>
        match unpackPairProof rest with
        | some (ans, jword) => (qFn pkt ans).getD jword.length false
        | none => false
    | none => false
  let C_bit := Cq + 90
  have hdrop : ∀ (jw q : Word) (sa : SBState N),
      sa rJ = jw → sa rQuery = q →
      ∃ st', SB (.loop dropStep) sa 0 st' (4 * jw.length + 2) ∧ st' rQuery = q.drop jw.length := by
    intro jw
    induction jw with
    | nil =>
        intro q sa hj hq
        exact ⟨sa, sb_weaken (sb_loop_exit (sb_ifPop_empty hj (sb_ret (0 : Fin 2) sa))) (by simp),
          by simpa using hq⟩
    | cons jb jt ih =>
        intro q sa hj hq
        cases q with
        | nil =>
            let s1 := sbUpd sa rJ jt
            have hs1_q : s1 rQuery = [] := by
              dsimp [s1]; rw [sbUpd_ne _ (mkFin_ne'' (show 14 ≠ k + 18 by omega)), hq]
            have hstep : SB dropStep sa 0 s1 3 := by
              cases jb
              · exact sb_ifPop_false hj (sb_ifPop_empty hs1_q (sb_ret (0 : Fin 2) s1))
              · exact sb_ifPop_true hj (sb_ifPop_empty hs1_q (sb_ret (0 : Fin 2) s1))
            exact ⟨s1, sb_weaken (sb_loop_exit hstep) (by simp; omega), by rw [hs1_q, List.drop_nil]⟩
        | cons qb qt =>
            let s1 := sbUpd sa rJ jt
            let s2 := sbUpd s1 rQuery qt
            have hs1_q : s1 rQuery = qb :: qt := by
              dsimp [s1]; rw [sbUpd_ne _ (mkFin_ne'' (show 14 ≠ k + 18 by omega)), hq]
            have hstep : SB dropStep sa 1 s2 3 := by
              cases jb <;> cases qb
              · exact sb_ifPop_false hj (sb_ifPop_false hs1_q (sb_ret (1 : Fin 2) s2))
              · exact sb_ifPop_false hj (sb_ifPop_true hs1_q (sb_ret (1 : Fin 2) s2))
              · exact sb_ifPop_true hj (sb_ifPop_false hs1_q (sb_ret (1 : Fin 2) s2))
              · exact sb_ifPop_true hj (sb_ifPop_true hs1_q (sb_ret (1 : Fin 2) s2))
            obtain ⟨st', est', hq'⟩ := ih qt s2
              (by dsimp [s2, s1, rQuery, rJ]; rw [sbUpd_ne _ (mkFin_ne'' (show k + 18 ≠ 14 by omega)), sbUpd_self])
              (by simp [s2])
            exact ⟨st', sb_weaken (sb_loop_step hstep est') (by simp [List.length_cons]; omega),
              by rw [List.length_cons, List.drop_succ_cons]; exact hq'⟩
  have hbit : ∀ x : Word, ∃ st',
      SB bitBody (fun i : Fin N => if i.val = 12 then x else [])
        (if bitFn x then 1 else 0) st' (C_bit * (x.length + 2) ^ Dtot) := by
    intro x
    obtain ⟨st', hs'⟩ := hsetup x
    have hm : 1 ≤ x.length + 2 := by omega
    have hmD : x.length + 2 ≤ (x.length + 2) ^ Dtot := by
      simpa using Nat.pow_le_pow_right hm (show 1 ≤ Dtot by dsimp [Dtot]; omega)
    have h1D : 1 ≤ (x.length + 2) ^ Dtot := Nat.one_le_pow _ _ hm
    have hCeq : C_bit * (x.length + 2) ^ Dtot =
        Csetup * (x.length + 2) ^ Dtot + 10 * (x.length + 2) ^ Dtot := by dsimp [C_bit, Csetup]; ring
    cases hup1 : unpackPairProof x with
    | none =>
        rw [hup1] at hs'
        have hf : bitFn x = false := by simp [bitFn, hup1]
        rw [hf]; exact ⟨st', sb_weaken (sb_seq2_1 hs' (sb_ret (0 : Fin 2) st')) (by rw [hCeq]; omega)⟩
    | some pr1 =>
        rcases pr1 with ⟨pkt, rest⟩
        simp only [hup1] at hs'
        cases hup2 : unpackPairProof rest with
        | none =>
            simp only [hup2] at hs'
            have hf : bitFn x = false := by simp [bitFn, hup1, hup2]
            rw [hf]; exact ⟨st', sb_weaken (sb_seq2_1 hs' (sb_ret (0 : Fin 2) st')) (by rw [hCeq]; omega)⟩
        | some pr2 =>
            rcases pr2 with ⟨ans, jword⟩
            simp only [hup2] at hs'
            rcases hs' with ⟨eset, hq, hj, _, _, _, hjbd⟩
            obtain ⟨st'', eloop, hqdrop⟩ := hdrop jword (qFn pkt ans) st' hj hq
            have hgd : bitFn x = match (qFn pkt ans).drop jword.length with
                | true :: _ => true | _ => false := by
              simp only [bitFn, hup1, hup2]
              rw [getD_eq_head_drop]
            cases hdrop_eq : (qFn pkt ans).drop jword.length with
            | nil =>
                rw [hdrop_eq] at hqdrop hgd
                have eif := sb_ifPop_empty (B0 := sbRet 0) (Bf := sbRet 0) (Bt := sbRet 1) hqdrop
                  (sb_ret (0 : Fin 2) st'')
                rw [hgd]; exact ⟨st'', sb_weaken (sb_seq2_0 eset (sb_seq1 eloop eif)) (by rw [hCeq]; omega)⟩
            | cons qb qt =>
                rw [hdrop_eq] at hqdrop hgd
                cases qb
                · have eif := sb_ifPop_false (B0 := sbRet 0) (Bf := sbRet 0) (Bt := sbRet 1) hqdrop
                    (sb_ret (0 : Fin 2) (sbUpd st'' rQuery qt))
                  rw [hgd]; exact ⟨_, sb_weaken (sb_seq2_0 eset (sb_seq1 eloop eif)) (by rw [hCeq]; omega)⟩
                · have eif := sb_ifPop_true (B0 := sbRet 0) (Bf := sbRet 0) (Bt := sbRet 1) hqdrop
                    (sb_ret (1 : Fin 2) (sbUpd st'' rQuery qt))
                  rw [hgd]; exact ⟨_, sb_weaken (sb_seq2_0 eset (sb_seq1 eloop eif)) (by rw [hCeq]; omega)⟩
  obtain ⟨p_qbit, ct_b, kt_b, hspec_b⟩ := sbCompileDecider (k + 5) bitBody bitFn C_bit Dtot hbit
  let cq := max ct_c ct_b
  let kq := max kt_c kt_b
  refine ⟨p_qcont, p_qbit, cq, kq, fun L_q pkt ans hlen => ?_⟩
  unfold bmBuildQuery
  have hcf : ∀ j : Nat, BinaryMachine.evaluate p_qcont (triplePacket pkt ans (List.replicate j true))
      (bmClock cq kq (triplePacket pkt ans (List.replicate j true))) =
      some (decide (j + 1 ≤ (qFn pkt ans).length)) := by
    intro j
    have hev := hspec_c (triplePacket pkt ans (List.replicate j true))
    have hmo : bmClock ct_c kt_c (triplePacket pkt ans (List.replicate j true)) ≤
        bmClock cq kq (triplePacket pkt ans (List.replicate j true)) :=
      bmClock_mono' (le_max_left _ _) (le_max_left _ _) _
    have hs := evaluate_mono_fuel hmo hev
    simpa [contFn, triplePacket, unpackPairProof_pairProof] using hs
  have hbf : ∀ j : Nat, BinaryMachine.evaluate p_qbit (triplePacket pkt ans (List.replicate j true))
      (bmClock cq kq (triplePacket pkt ans (List.replicate j true))) =
      some ((qFn pkt ans).getD j false) := by
    intro j
    have hev := hspec_b (triplePacket pkt ans (List.replicate j true))
    have hmo : bmClock ct_b kt_b (triplePacket pkt ans (List.replicate j true)) ≤
        bmClock cq kq (triplePacket pkt ans (List.replicate j true)) :=
      bmClock_mono' (le_max_right _ _) (le_max_right _ _) _
    have hs := evaluate_mono_fuel hmo hev
    simpa [bitFn, triplePacket, unpackPairProof_pairProof] using hs
  rw [← filterMap_range_lt_getD (qFn pkt ans) L_q hlen]
  congr 1; ext j
  dsimp only
  rw [hcf j, hbf j]
  by_cases hj : j < (qFn pkt ans).length <;> simp [hj]

/-! ### Section 1a: Lemma 6.4 — Single-Query Guarding (`TR26-352` Lemma 6.4) -/

/-- The unique query issued by a single-query `ClockedOracleMachine` on packet `pkt`. -/
def singleQueryOf (M : ClockedOracleMachine) (pkt : Word) : Word :=
  bmBuildQuery M.p_qcont M.p_qbit M.cq M.kq (M.maxQueryLen pkt) pkt []

/-- The unique query `singleQueryOf M pkt` satisfies the machine's query-length bound. -/
theorem singleQueryOf_length_le (M : ClockedOracleMachine) (pkt : Word) :
    (singleQueryOf M pkt).length ≤ M.maxQueryLen pkt :=
  bmBuildQuery_length_le M.p_qcont M.p_qbit M.cq M.kq (M.maxQueryLen pkt) pkt []

/-- When `M.cQ = 1` and `M.kQ = 0`, `M.eval O pkt` depends only on `O (singleQueryOf M pkt)`. -/
theorem singleQueryOf_eval_eq (M : ClockedOracleMachine) (hQ : M.cQ = 1 ∧ M.kQ = 0)
    (O : Word → Bool) (pkt : Word) :
    M.eval O pkt =
      BinaryMachine.evaluate M.p_dec (pairPacket pkt [O (singleQueryOf M pkt)])
        (bmClock M.cd M.kd (pairPacket pkt [O (singleQueryOf M pkt)])) := by
  simp [ClockedOracleMachine.eval, ClockedOracleMachine.queryCount, hQ.1, hQ.2,
    bmOracleEval, bmOracleAnswers, singleQueryOf]

/-- Decides whether the decider output of `M` on `pkt` depends on the single oracle answer bit
(`TR26-352` Lemma 6.4 set `T`). -/
def dependsOnSingleQuery (M : ClockedOracleMachine) (pkt : Word) : Bool :=
  decide
    (BinaryMachine.evaluate M.p_dec (pairPacket pkt [false])
        (bmClock M.cd M.kd (pairPacket pkt [false])) ≠
      BinaryMachine.evaluate M.p_dec (pairPacket pkt [true])
        (bmClock M.cd M.kd (pairPacket pkt [true])))

private theorem dependsOnSingleQuery_eval_const (M : ClockedOracleMachine)
    (hQ : M.cQ = 1 ∧ M.kQ = 0) {pkt : Word} (hf : dependsOnSingleQuery M pkt = false)
    (O₁ O₂ : Word → Bool) :
    M.eval O₁ pkt = M.eval O₂ pkt := by
  rw [singleQueryOf_eval_eq M hQ O₁ pkt, singleQueryOf_eval_eq M hQ O₂ pkt]
  have heq :
      BinaryMachine.evaluate M.p_dec (pairPacket pkt [false])
          (bmClock M.cd M.kd (pairPacket pkt [false])) =
        BinaryMachine.evaluate M.p_dec (pairPacket pkt [true])
          (bmClock M.cd M.kd (pairPacket pkt [true])) := by
    simpa [dependsOnSingleQuery] using hf
  cases O₁ (singleQueryOf M pkt) <;> cases O₂ (singleQueryOf M pkt) <;> simp [heq]

/-- `dependsOnSingleQuery M` is decidable in uniform clocked `P` (`TR26-352` Lemma 6.4). -/
theorem dependsOnSingleQuery_inBM_P (M : ClockedOracleMachine) :
    InBM_P_Clocked (dependsOnSingleQuery M) := by
  let rIn : Fin 17 := ⟨12, by omega⟩
  let rB : Fin 17 := ⟨13, by omega⟩
  let rArg : Fin 17 := ⟨14, by omega⟩
  let rScr : Fin 17 := ⟨15, by omega⟩
  let rRes : Fin 17 := ⟨16, by omega⟩
  let decBM : StackBlock 17 3 := sbRunClockedBM M.p_dec M.cd M.kd 5 rArg
  let body : StackBlock 17 2 :=
    sbSeq1 (.push rB false)
      (sbSeq1 (sbPackPair 17 rIn rB rArg rScr)
        (sbSeq1
          (sbSeq3 decBM (sbRet 0)
            (sbSeq1 (.push rRes false) (sbRet 0))
            (sbSeq1 (.push rRes true) (sbRet 0)))
          (sbSeq1 (sbClear 17 rB)
            (sbSeq1 (sbClear 17 rArg)
              (sbSeq1 (.push rB true)
                (sbSeq1 (sbPackPair 17 rIn rB rArg rScr)
                  (sbSeq3 decBM
                    (sbIfPop rRes (sbRet 0) (sbRet 1) (sbRet 1))
                    (sbIfPop rRes (sbRet 1) (sbRet 0) (sbRet 1))
                    (sbIfPop rRes (sbRet 1) (sbRet 1) (sbRet 0)))))))))
  obtain ⟨Cd, Dd, hBM⟩ := sb_runClockedBM_poly M.p_dec M.cd M.kd 5 rArg (by dsimp [rArg]; omega)
  let Ctot := 2 * Cd * 2 ^ max Dd 1 + 100
  let Dtot := max Dd 1
  refine sbCompileDecider 2 body (dependsOnSingleQuery M) Ctot Dtot (fun x => ?_)
  let st0 : SBState 17 := fun i => if i.val = 12 then x else []
  have e1 := sb_push rB false st0
  let st1 := sbUpd st0 rB [false]
  have he1 : sbUpd st0 rB (false :: st0 rB) = st1 := rfl
  rw [he1] at e1
  have e2 := sb_packPair (k := 17) (u := rIn) (r_v := rB) (out := rArg) (scr := rScr)
    (mkFin_ne'' (show (12 : Nat) ≠ 14 by omega))
    (mkFin_ne'' (show (12 : Nat) ≠ 15 by omega))
    (mkFin_ne'' (show (13 : Nat) ≠ 14 by omega))
    (mkFin_ne'' (show (13 : Nat) ≠ 15 by omega))
    (mkFin_ne'' (show (14 : Nat) ≠ 15 by omega)) st1
    (by
      change st1 ⟨15, by omega⟩ = []
      rw [show st1 ⟨15, by omega⟩ = st0 ⟨15, by omega⟩ from
        sbUpd_ne st0 (mkFin_ne'' (show (15 : Nat) ≠ 13 by omega)) [false]]
      rfl)
  let pf := pairPacket x [false]
  let st2 := sbUpd st1 rArg pf
  have he2 : sbUpd st1 rArg (pairProof (st1 rIn) (st1 rB) ++ st1 rArg) = st2 := by
    simp [st2, st1, st0, rIn, rB, rArg, pf, pairPacket]
  rw [he2] at e2
  have hst2_0 : ∀ r : Fin 17, r.val < 12 → st2 r = [] := fun r hr => by
    dsimp only [st2, st1, st0]
    rw [sbUpd_ne _ (mkFin_ne'' (show r.val ≠ 14 by omega)),
      sbUpd_ne _ (mkFin_ne'' (show r.val ≠ 13 by omega))]
    simp [show r.val ≠ 12 by omega]
  have e3 := hBM st2 hst2_0
  have hst2_arg : st2 rArg = pf := by simp [st2]
  rw [hst2_arg] at e3
  let codeOf (o : Option Bool) : Word := match o with
    | some true => [] | some false => [false] | none => [true]
  let evF := BinaryMachine.evaluate M.p_dec pf (bmClock M.cd M.kd pf)
  let st3 := sbUpd st2 rRes (codeOf evF)
  have hst2_res : st2 rRes = [] := by
    dsimp only [st2, st1, st0]
    rw [sbUpd_ne _ (mkFin_ne'' (show 16 ≠ 14 by omega)),
      sbUpd_ne _ (mkFin_ne'' (show 16 ≠ 13 by omega))]
    rfl
  have e3' : SB (sbSeq3 decBM (sbRet (0 : Fin 1)) (sbSeq1 (.push rRes false) (sbRet (0 : Fin 1)))
      (sbSeq1 (.push rRes true) (sbRet (0 : Fin 1)))) st2 0 st3
      (Cd * (pf.length + 2) ^ Dd + 2) := by
    cases hev : evF with
    | none =>
        have hev' : BinaryMachine.evaluate M.p_dec pf (bmClock M.cd M.kd pf) = none := hev
        rw [hev'] at e3
        have hs3 : sbUpd st2 rRes (true :: st2 rRes) = st3 := by simp [st3, hst2_res, evF, hev, codeOf]
        have ep := sb_push rRes true st2
        rw [hs3] at ep
        exact sb_weaken (sb_seq3_2 e3 (sb_seq1 ep (sb_ret (0 : Fin 1) st3))) (by omega)
    | some b =>
        cases b
        · have hev' : BinaryMachine.evaluate M.p_dec pf (bmClock M.cd M.kd pf) = some false := hev
          rw [hev'] at e3
          have hs3 : sbUpd st2 rRes (false :: st2 rRes) = st3 := by simp [st3, hst2_res, evF, hev, codeOf]
          have ep := sb_push rRes false st2
          rw [hs3] at ep
          exact sb_weaken (sb_seq3_1 e3 (sb_seq1 ep (sb_ret (0 : Fin 1) st3))) (by omega)
        · have hev' : BinaryMachine.evaluate M.p_dec pf (bmClock M.cd M.kd pf) = some true := hev
          rw [hev'] at e3
          have hs3 : st3 = st2 := by
            dsimp only [st3, evF, codeOf]
            rw [hev', ← hst2_res, sbUpd_eq_self]
          rw [hs3]
          exact sb_weaken (sb_seq3_0 e3 (sb_ret (0 : Fin 1) st2)) (by omega)
  have e4 := sb_clear rB st3
  let st4 := sbUpd st3 rB []
  have e5 := sb_clear rArg st4
  let st5 := sbUpd st4 rArg []
  have e6 := sb_push rB true st5
  let st6 := sbUpd st5 rB [true]
  have hst5_b : st5 rB = [] := by
    dsimp only [st5, st4]
    rw [sbUpd_ne _ (mkFin_ne'' (show 13 ≠ 14 by omega)), sbUpd_self]
  have he6 : sbUpd st5 rB (true :: st5 rB) = st6 := by simp [st6, hst5_b]
  rw [he6] at e6
  have hst6_scr : st6 rScr = [] := by
    dsimp only [st6, st5, st4, st3, st2, st1, st0]
    rw [sbUpd_ne _ (mkFin_ne'' (show 15 ≠ 13 by omega)),
      sbUpd_ne _ (mkFin_ne'' (show 15 ≠ 14 by omega)),
      sbUpd_ne _ (mkFin_ne'' (show 15 ≠ 13 by omega)),
      sbUpd_ne _ (mkFin_ne'' (show 15 ≠ 16 by omega)),
      sbUpd_ne _ (mkFin_ne'' (show 15 ≠ 14 by omega)),
      sbUpd_ne _ (mkFin_ne'' (show 15 ≠ 13 by omega))]
    rfl
  have e7 := sb_packPair (k := 17) (u := rIn) (r_v := rB) (out := rArg) (scr := rScr)
    (mkFin_ne'' (show (12 : Nat) ≠ 14 by omega))
    (mkFin_ne'' (show (12 : Nat) ≠ 15 by omega))
    (mkFin_ne'' (show (13 : Nat) ≠ 14 by omega))
    (mkFin_ne'' (show (13 : Nat) ≠ 15 by omega))
    (mkFin_ne'' (show (14 : Nat) ≠ 15 by omega)) st6 hst6_scr
  let pt := pairPacket x [true]
  let st7 := sbUpd st6 rArg pt
  have hst6_in : st6 rIn = x := by
    dsimp only [st6, st5, st4, st3, st2, st1, st0]
    rw [sbUpd_ne _ (mkFin_ne'' (show 12 ≠ 13 by omega)),
      sbUpd_ne _ (mkFin_ne'' (show 12 ≠ 14 by omega)),
      sbUpd_ne _ (mkFin_ne'' (show 12 ≠ 13 by omega)),
      sbUpd_ne _ (mkFin_ne'' (show 12 ≠ 16 by omega)),
      sbUpd_ne _ (mkFin_ne'' (show 12 ≠ 14 by omega)),
      sbUpd_ne _ (mkFin_ne'' (show 12 ≠ 13 by omega))]
    rfl
  have hst6_b : st6 rB = [true] := by simp [st6]
  have hst6_arg : st6 rArg = [] := by
    dsimp only [st6, st5]
    rw [sbUpd_ne _ (mkFin_ne'' (show 14 ≠ 13 by omega)), sbUpd_self]
  have he7 : sbUpd st6 rArg (pairProof (st6 rIn) (st6 rB) ++ st6 rArg) = st7 := by
    simp [st7, hst6_in, hst6_b, hst6_arg, pt, pairPacket]
  rw [he7] at e7
  have hst7_0 : ∀ r : Fin 17, r.val < 12 → st7 r = [] := fun r hr => by
    dsimp only [st7, st6, st5, st4, st3, st2, st1, st0]
    rw [sbUpd_ne _ (mkFin_ne'' (show r.val ≠ 14 by omega)),
      sbUpd_ne _ (mkFin_ne'' (show r.val ≠ 13 by omega)),
      sbUpd_ne _ (mkFin_ne'' (show r.val ≠ 14 by omega)),
      sbUpd_ne _ (mkFin_ne'' (show r.val ≠ 13 by omega)),
      sbUpd_ne _ (mkFin_ne'' (show r.val ≠ 16 by omega)),
      sbUpd_ne _ (mkFin_ne'' (show r.val ≠ 14 by omega)),
      sbUpd_ne _ (mkFin_ne'' (show r.val ≠ 13 by omega))]
    simp [show r.val ≠ 12 by omega]
  have e8 := hBM st7 hst7_0
  have hst7_arg : st7 rArg = pt := by simp [st7]
  rw [hst7_arg] at e8
  have hst7_res : st7 rRes = codeOf evF := by
    dsimp only [st7, st6, st5, st4, st3]
    rw [sbUpd_ne _ (mkFin_ne'' (show 16 ≠ 14 by omega)),
      sbUpd_ne _ (mkFin_ne'' (show 16 ≠ 13 by omega)),
      sbUpd_ne _ (mkFin_ne'' (show 16 ≠ 14 by omega)),
      sbUpd_ne _ (mkFin_ne'' (show 16 ≠ 13 by omega)),
      sbUpd_self]
  let evT := BinaryMachine.evaluate M.p_dec pt (bmClock M.cd M.kd pt)
  have hm : 1 ≤ x.length + 2 := by omega
  have hpf_len : pf.length + 2 ≤ 2 * (x.length + 2) := by
    dsimp [pf]; rw [pairPacket_length]; simp; omega
  have hpt_len : pt.length + 2 ≤ 2 * (x.length + 2) := by
    dsimp [pt]; rw [pairPacket_length]; simp; omega
  have hD : 1 ≤ Dtot := le_max_right _ _
  have hm_bd : x.length + 2 ≤ (x.length + 2) ^ Dtot := by
    simpa using Nat.pow_le_pow_right hm hD
  have h1_bd : 1 ≤ (x.length + 2) ^ Dtot := Nat.one_le_pow _ _ hm
  have hcd_pf : Cd * (pf.length + 2) ^ Dd ≤ Cd * 2 ^ Dtot * (x.length + 2) ^ Dtot := by
    have p1 := Nat.pow_le_pow_left hpf_len Dd
    have p2 := Nat.pow_le_pow_right (show 1 ≤ 2 * (x.length + 2) by omega) (le_max_left Dd 1)
    have p3 := le_trans p1 p2
    rw [Nat.mul_pow] at p3
    simpa [Nat.mul_assoc] using Nat.mul_le_mul_left Cd p3
  have hcd_pt : Cd * (pt.length + 2) ^ Dd ≤ Cd * 2 ^ Dtot * (x.length + 2) ^ Dtot := by
    have p1 := Nat.pow_le_pow_left hpt_len Dd
    have p2 := Nat.pow_le_pow_right (show 1 ≤ 2 * (x.length + 2) by omega) (le_max_left Dd 1)
    have p3 := le_trans p1 p2
    rw [Nat.mul_pow] at p3
    simpa [Nat.mul_assoc] using Nat.mul_le_mul_left Cd p3
  have hCtot : Ctot * (x.length + 2) ^ Dtot =
      2 * (Cd * 2 ^ Dtot * (x.length + 2) ^ Dtot) + 100 * (x.length + 2) ^ Dtot := by
    dsimp [Ctot, Dtot]; ring
  have hst3_b : (st3 rB).length ≤ 1 := by
    dsimp only [st3, st2, st1, st0]
    rw [sbUpd_ne _ (mkFin_ne'' (show 13 ≠ 16 by omega)),
      sbUpd_ne _ (mkFin_ne'' (show 13 ≠ 14 by omega)), sbUpd_self]
    simp
  have hst4_arg : (st4 rArg).length = pf.length := by
    dsimp only [st4, st3, st2]
    rw [sbUpd_ne _ (mkFin_ne'' (show 14 ≠ 13 by omega)),
      sbUpd_ne _ (mkFin_ne'' (show 14 ≠ 16 by omega)), sbUpd_self]
  have hsi1 : (st1 rIn).length = x.length := by simp [st1, st0, rIn, rB]
  have hsb1 : (st1 rB).length = 1 := by simp [st1]
  have hsi6 : (st6 rIn).length = x.length := by simp [hst6_in]
  have hsb6 : (st6 rB).length = 1 := by simp [hst6_b]
  let finExit := if dependsOnSingleQuery M x then 1 else 0
  have hstep8 : ∃ st8, SB (sbSeq3 decBM
      (sbIfPop rRes (sbRet (0 : Fin 2)) (sbRet (1 : Fin 2)) (sbRet (1 : Fin 2)))
      (sbIfPop rRes (sbRet (1 : Fin 2)) (sbRet (0 : Fin 2)) (sbRet (1 : Fin 2)))
      (sbIfPop rRes (sbRet (1 : Fin 2)) (sbRet (1 : Fin 2)) (sbRet (0 : Fin 2)))) st7
      (if dependsOnSingleQuery M x then 1 else 0) st8 (Cd * (pt.length + 2) ^ Dd + 2) := by
    have hdep : dependsOnSingleQuery M x = decide (evF ≠ evT) := rfl
    rw [hdep]
    cases hevT : evT <;> cases hevF : evF
    · have hevT' : BinaryMachine.evaluate M.p_dec pt (bmClock M.cd M.kd pt) = none := hevT
      simp only [hevF, codeOf] at hst7_res
      rw [hevT'] at e8
      exact ⟨_, sb_weaken (sb_seq3_2 e8 (sb_ifPop_true hst7_res (sb_ret (0 : Fin 2) _))) (by omega)⟩
    · have hevT' : BinaryMachine.evaluate M.p_dec pt (bmClock M.cd M.kd pt) = none := hevT
      simp only [hevF, codeOf] at hst7_res
      rw [hevT'] at e8
      rename_i b; cases b
      · exact ⟨_, sb_weaken (sb_seq3_2 e8 (sb_ifPop_false hst7_res (sb_ret (1 : Fin 2) _))) (by omega)⟩
      · exact ⟨_, sb_weaken (sb_seq3_2 e8 (sb_ifPop_empty hst7_res (sb_ret (1 : Fin 2) _))) (by omega)⟩
    · have hevT' : BinaryMachine.evaluate M.p_dec pt (bmClock M.cd M.kd pt) = some _ := hevT
      simp only [hevF, codeOf] at hst7_res
      rw [hevT'] at e8
      rename_i b; cases b
      · exact ⟨_, sb_weaken (sb_seq3_1 e8 (sb_ifPop_true hst7_res (sb_ret (1 : Fin 2) _))) (by omega)⟩
      · exact ⟨_, sb_weaken (sb_seq3_0 e8 (sb_ifPop_true hst7_res (sb_ret (1 : Fin 2) _))) (by omega)⟩
    · have hevT' : BinaryMachine.evaluate M.p_dec pt (bmClock M.cd M.kd pt) = some _ := hevT
      simp only [hevF, codeOf] at hst7_res
      rw [hevT'] at e8
      rename_i b1 b2; cases b1 <;> cases b2
      · exact ⟨_, sb_weaken (sb_seq3_1 e8 (sb_ifPop_false hst7_res (sb_ret (0 : Fin 2) _))) (by omega)⟩
      · exact ⟨_, sb_weaken (sb_seq3_1 e8 (sb_ifPop_empty hst7_res (sb_ret (1 : Fin 2) _))) (by omega)⟩
      · exact ⟨_, sb_weaken (sb_seq3_0 e8 (sb_ifPop_false hst7_res (sb_ret (1 : Fin 2) _))) (by omega)⟩
      · exact ⟨_, sb_weaken (sb_seq3_0 e8 (sb_ifPop_empty hst7_res (sb_ret (0 : Fin 2) _))) (by omega)⟩
  rcases hstep8 with ⟨st8, e8'⟩
  refine ⟨st8, sb_weaken (sb_seq1 e1 (sb_seq1 e2 (sb_seq1 e3'
    (sb_seq1 e4 (sb_seq1 e5 (sb_seq1 e6 (sb_seq1 e7 e8'))))))) ?_⟩
  have hpf2 : pf.length ≤ 2 * x.length + 3 := by dsimp [pf]; rw [pairPacket_length]; simp
  rw [hCtot, hsi1, hsb1, hst4_arg, hsi6, hsb6]
  omega

/-- **Hirsch `TR26-352` Lemma 6.4 (Guarded Single-Query Property):** if a single-query
(`M.cQ = 1, M.kQ = 0`) machine `M` has oracle-independent outcome on `pkt` across all valid
realizations of `(O_yes, O_no)`, then whenever `dependsOnSingleQuery M pkt = true`, the unique
query `singleQueryOf M pkt` must lie inside the promise `O_yes ∪ O_no`. -/
theorem lem_6_4_guarded_single_query (M : ClockedOracleMachine) (hQ : M.cQ = 1 ∧ M.kQ = 0)
    (O_yes O_no : Word → Bool) (hDisj : ∀ q : Word, ¬ (O_yes q = true ∧ O_no q = true))
    (pkt : Word)
    (hInv : ∀ O₁ O₂ : Word → Bool,
      PromiseValid O_yes O_no O₁ → PromiseValid O_yes O_no O₂ → M.eval O₁ pkt = M.eval O₂ pkt)
    (hDep : dependsOnSingleQuery M pkt = true) :
    O_yes (singleQueryOf M pkt) = true ∨ O_no (singleQueryOf M pkt) = true := by
  by_contra hOut
  simp only [not_or, Bool.not_eq_true] at hOut
  let q := singleQueryOf M pkt
  let O₁ : Word → Bool := fun q' => if q' = q then true else O_yes q'
  let O₂ : Word → Bool := fun q' => if q' = q then false else O_yes q'
  have hp1 : PromiseValid O_yes O_no O₁ := by
    intro q'; constructor
    · intro hy; dsimp [O₁]; split_ifs with hq
      · rfl
      · exact hy
    · intro hn; dsimp [O₁]; split_ifs with hq
      · exfalso; subst hq; rw [hOut.2] at hn; cases hn
      · by_contra hnt
        have hy : O_yes q' = true := by cases h : O_yes q' <;> simp_all
        exact hDisj q' ⟨hy, hn⟩
  have hp2 : PromiseValid O_yes O_no O₂ := by
    intro q'; constructor
    · intro hy; dsimp [O₂]; split_ifs with hq
      · exfalso; subst hq; rw [hOut.1] at hy; cases hy
      · exact hy
    · intro hn; dsimp [O₂]; split_ifs with hq
      · rfl
      · by_contra hnt
        have hy : O_yes q' = true := by cases h : O_yes q' <;> simp_all
        exact hDisj q' ⟨hy, hn⟩
  have heq := hInv O₁ O₂ hp1 hp2
  rw [singleQueryOf_eval_eq M hQ O₁ pkt, singleQueryOf_eval_eq M hQ O₂ pkt] at heq
  have ho1 : O₁ (singleQueryOf M pkt) = true := by simp [O₁, q]
  have ho2 : O₂ (singleQueryOf M pkt) = false := by simp [O₂, q]
  rw [ho1, ho2] at heq
  have hne : BinaryMachine.evaluate M.p_dec (pairPacket pkt [false])
      (bmClock M.cd M.kd (pairPacket pkt [false])) ≠
      BinaryMachine.evaluate M.p_dec (pairPacket pkt [true])
      (bmClock M.cd M.kd (pairPacket pkt [true])) := by
    simpa [dependsOnSingleQuery] using hDep
  exact hne heq.symm

/-! ### Section 1b: Theorem 6.5 — Single-Query Collapse `OUP^{prOUP[1]} = OUP^{OUP[1]}` (`TR26-352`) -/

/-- Computes `|(st rS)| + 4 * piPair |(st rS)| |(st rL)|` in unary onto `rOut` (which starts `[]`),
preserving `rS`, `rL`, and all registers outside `{rOut, rSL, rSL1, rScr}`, leaving scratch `[]`. -/
def sbTagTailZerosLen (k : Nat) (rS rL rOut rSL rSL1 rScr : Fin k) : StackBlock k 1 :=
  sbSeq1 (sbPushLenOnes k rS rSL rScr)
    (sbSeq1 (sbPushLenOnes k rL rSL rScr)
      (sbSeq1 (sbCopyWord k rSL rSL1 rScr)
        (sbSeq1 (.push rSL1 true)
          (sbSeq1 (sbUnaryMul k rSL rSL1 rOut rScr)
            (sbSeq1 (sbClear k rSL1)
              (sbSeq1 (sbPushLenOnes k rS rOut rScr)
                (sbSeq1 (sbUnaryScaleConst k 4 rOut rSL rScr)
                  (sbSeq1 (sbClear k rOut)
                    (sbSeq1 (sbRevInto k rSL rOut)
                      (sbPushLenOnes k rS rOut rScr))))))))))

/-- `SB` specification for `sbTagTailZerosLen`: places `1^(s + 4 * piPair s l)` into `rOut`. -/
theorem sb_tagTailZerosLen {k : Nat} {rS rL rOut rSL rSL1 rScr : Fin k}
    (hnodup : ([rS, rL, rOut, rSL, rSL1, rScr].map Fin.val).Nodup)
    (st : SBState k) (hOut : st rOut = []) (hSL : st rSL = []) (hSL1 : st rSL1 = [])
    (hScr : st rScr = []) :
    let s := (st rS).length
    let l := (st rL).length
    SB (sbTagTailZerosLen k rS rL rOut rSL rSL1 rScr) st 0
      (sbUpd st rOut (List.replicate (s + 4 * piPair s l) true))
      (120 * (s + l + 2) ^ 3) := by
  simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.mem_nil_iff,
    or_false, not_or, not_false_eq_true, List.nodup_nil, and_true] at hnodup
  rcases hnodup with ⟨⟨hS_L, hS_O, hS_1, hS_2, hS_c⟩,
    ⟨hL_O, hL_1, hL_2, hL_c⟩, ⟨hO_1, hO_2, hO_c⟩, ⟨h1_2, h1_c⟩, h2_c⟩
  have rSL_ne : rS ≠ rL := Fin.ne_of_val_ne hS_L
  have rSO_ne : rS ≠ rOut := Fin.ne_of_val_ne hS_O
  have rS1_ne : rS ≠ rSL := Fin.ne_of_val_ne hS_1
  have rS2_ne : rS ≠ rSL1 := Fin.ne_of_val_ne hS_2
  have rSc_ne : rS ≠ rScr := Fin.ne_of_val_ne hS_c
  have rLO_ne : rL ≠ rOut := Fin.ne_of_val_ne hL_O
  have rL1_ne : rL ≠ rSL := Fin.ne_of_val_ne hL_1
  have rL2_ne : rL ≠ rSL1 := Fin.ne_of_val_ne hL_2
  have rLc_ne : rL ≠ rScr := Fin.ne_of_val_ne hL_c
  have rO1_ne : rOut ≠ rSL := Fin.ne_of_val_ne hO_1
  have rO2_ne : rOut ≠ rSL1 := Fin.ne_of_val_ne hO_2
  have rOc_ne : rOut ≠ rScr := Fin.ne_of_val_ne hO_c
  have r12_ne : rSL ≠ rSL1 := Fin.ne_of_val_ne h1_2
  have r1c_ne : rSL ≠ rScr := Fin.ne_of_val_ne h1_c
  have r2c_ne : rSL1 ≠ rScr := Fin.ne_of_val_ne h2_c
  let s := (st rS).length
  let l := (st rL).length
  let m := s + l + 2
  have e1 := sb_pushLenOnes rS1_ne rSc_ne r1c_ne st hScr
  let s1 := sbUpd st rSL (List.replicate s true)
  have hs1_eq : sbUpd st rSL (List.replicate (st rS).length true ++ st rSL) = s1 := by
    simp [s1, s, hSL]
  rw [hs1_eq] at e1
  have e2 := sb_pushLenOnes rL1_ne rLc_ne r1c_ne s1 (by simp [s1, r1c_ne.symm, hScr])
  let s2 := sbUpd s1 rSL (List.replicate (s + l) true)
  have hs1_l : s1 rL = st rL := by simp [s1, rL1_ne]
  have hs1_sl : s1 rSL = List.replicate s true := by simp [s1]
  have hs2_eq : sbUpd s1 rSL (List.replicate (s1 rL).length true ++ s1 rSL) = s2 := by
    rw [hs1_l, hs1_sl, ← List.replicate_add, Nat.add_comm l s]
  rw [hs2_eq] at e2
  have e3 := sb_copyWord r12_ne r1c_ne r2c_ne s2 (by simp [s2, s1, r1c_ne.symm, hScr])
  let s3 := sbUpd s2 rSL1 (List.replicate (s + l) true)
  have hs2_sl1 : s2 rSL1 = [] := by simp [s2, s1, r12_ne.symm, hSL1]
  have hs3_eq : sbUpd s2 rSL1 (s2 rSL ++ s2 rSL1) = s3 := by
    simp [s3, s2, hs2_sl1]
  rw [hs3_eq] at e3
  have e4 := sb_push rSL1 true s3
  let s4 := sbUpd s3 rSL1 (true :: List.replicate (s + l) true)
  have he4 : sbUpd s3 rSL1 (true :: s3 rSL1) = s4 := by simp [s4, s3]
  rw [he4] at e4
  have e5 := sb_unaryMul r12_ne rO1_ne.symm r1c_ne rO2_ne.symm r2c_ne rOc_ne s4
    (by simp [s4, s3, s2, s1, r2c_ne.symm, r1c_ne.symm, hScr])
  let p0 := (s + l) * (s + l + 1)
  have hs4_sl : s4 rSL = List.replicate (s + l) true := by simp [s4, s3, r12_ne, s2]
  have hs4_sl1 : s4 rSL1 = true :: List.replicate (s + l) true := by simp [s4]
  have hs4_o : s4 rOut = [] := by simp [s4, s3, s2, s1, rO2_ne, rO1_ne, hOut]
  let s5 := sbUpd (sbUpd s4 rSL []) rOut (List.replicate p0 true)
  have hs5_eq : sbUpd (sbUpd s4 rSL []) rOut
      (List.replicate ((s4 rSL).length * (s4 rSL1).length) true ++ s4 rOut) = s5 := by
    simp [s5, hs4_sl, hs4_sl1, hs4_o, p0]
  rw [hs5_eq] at e5
  have e6 := sb_clear rSL1 s5
  let s6 := sbUpd s5 rSL1 []
  have e7 := sb_pushLenOnes rSO_ne rSc_ne rOc_ne s6
    (by simp [s6, s5, s4, s3, s2, s1, r2c_ne.symm, rOc_ne.symm, r1c_ne.symm, hScr])
  have hs6_s : s6 rS = st rS := by
    simp [s6, s5, s4, s3, s2, s1, rS2_ne, rSO_ne, rS1_ne]
  have hs6_o : s6 rOut = List.replicate p0 true := by
    simp [s6, s5, rO2_ne]
  let s7 := sbUpd s6 rOut (List.replicate (piPair s l) true)
  have hs7_eq : sbUpd s6 rOut (List.replicate (s6 rS).length true ++ s6 rOut) = s7 := by
    have hpi : piPair s l = s + p0 := by dsimp [piPair, p0]; omega
    rw [hs6_s, hs6_o, ← List.replicate_add, ← hpi]
  rw [hs7_eq] at e7
  have e8 := sb_unaryScaleConst 4 rO1_ne rOc_ne r1c_ne s7
    (by simp [s7, s6, s5, s4, s3, s2, s1, rOc_ne.symm, r2c_ne.symm, r1c_ne.symm, hScr])
  have hs7_o : s7 rOut = List.replicate (piPair s l) true := by simp [s7]
  have hs7_sl : s7 rSL = [] := by simp [s7, s6, s5, rO1_ne.symm, r12_ne]
  let s8 := sbUpd s7 rSL (List.replicate (4 * piPair s l) true)
  have hs8_eq : sbUpd s7 rSL (List.replicate (4 * (s7 rOut).length) true ++ s7 rSL) = s8 := by
    simp [s8, hs7_o, hs7_sl]
  rw [hs8_eq] at e8
  have e9 := sb_clear rOut s8
  let s9 := sbUpd s8 rOut []
  have e10 := sb_revInto rO1_ne.symm s9
  have hs9_sl : s9 rSL = List.replicate (4 * piPair s l) true := by simp [s9, s8, rO1_ne]
  have hs9_o : s9 rOut = [] := by simp [s9]
  let s10 := sbUpd (sbUpd s9 rSL []) rOut (List.replicate (4 * piPair s l) true)
  have hs10_eq : sbUpd (sbUpd s9 rSL []) rOut ((s9 rSL).reverse ++ s9 rOut) = s10 := by
    simp [s10, hs9_sl, hs9_o, List.reverse_replicate]
  rw [hs10_eq] at e10
  have e11 := sb_pushLenOnes rSO_ne rSc_ne rOc_ne s10
    (by simp [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, rOc_ne.symm, r1c_ne.symm, r2c_ne.symm, hScr])
  have hs10_s : s10 rS = st rS := by
    simp [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, rSO_ne, rS1_ne, rS2_ne]
  have hs10_o : s10 rOut = List.replicate (4 * piPair s l) true := by simp [s10]
  have he_final : sbUpd s10 rOut (List.replicate (s10 rS).length true ++ s10 rOut) =
      sbUpd st rOut (List.replicate (s + 4 * piPair s l) true) := by
    rw [hs10_s, hs10_o, ← List.replicate_add]
    funext i
    by_cases hiO : i = rOut
    · subst hiO; simp [s]
    · by_cases hi1 : i = rSL
      · subst hi1; simp [s10, s9, s8, s7, s6, s5, rO1_ne, hSL]
      · by_cases hi2 : i = rSL1
        · subst hi2; simp [s10, s9, s8, s7, s6, rO2_ne, r12_ne.symm, hSL1]
        · simp [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, hiO, hi1, hi2]
  rw [he_final] at e11
  have hpi_bd : piPair s l ≤ m ^ 2 := by
    have h1 := piPair_le s l
    have h2 : s + l + 1 ≤ m := by dsimp [m]; omega
    exact le_trans h1 (Nat.pow_le_pow_left h2 2)
  have hm1 : 1 ≤ m := by dsimp [m]; omega
  have hm_m2 : m ≤ m ^ 2 := by simpa using Nat.pow_le_pow_right hm1 (show 1 ≤ 2 by omega)
  have hm2_m3 : m ^ 2 ≤ m ^ 3 := Nat.pow_le_pow_right hm1 (show 2 ≤ 3 by omega)
  have hm_m3 : m ≤ m ^ 3 := le_trans hm_m2 hm2_m3
  have h1_m3 : 1 ≤ m ^ 3 := Nat.one_le_pow _ _ hm1
  have hp0_bd : p0 ≤ m ^ 2 := by
    have hp0 : p0 ≤ piPair s l := by dsimp [piPair, p0]; omega
    exact le_trans hp0 hpi_bd
  have hsl_m : s + l ≤ m := by dsimp [m]; omega
  have hcomb := sb_seq1 e1 (sb_seq1 e2 (sb_seq1 e3 (sb_seq1 e4 (sb_seq1 e5
    (sb_seq1 e6 (sb_seq1 e7 (sb_seq1 e8 (sb_seq1 e9 (sb_seq1 e10 e11)))))))))
  refine sb_weaken (by simpa [sbTagTailZerosLen] using hcomb) ?_
  have hs2_sl : (s2 rSL).length = s + l := by simp [s2]
  have hs5_sl1 : (s5 rSL1).length = s + l + 1 := by simp [s5, rO2_ne, r12_ne.symm, hs4_sl1]
  have hs8_o : (s8 rOut).length = piPair s l := by simp [s8, rO1_ne, hs7_o]
  simp only [hs1_l, hs2_sl, hs4_sl, hs4_sl1, hs5_sl1, hs6_s, hs7_o, hs8_o, hs9_sl, hs10_s,
    List.length_cons, List.length_replicate]
  change _ ≤ 120 * m ^ 3
  have hp_mul : (s + l) * (7 * (s + l + 1) + 10) ≤ 17 * m ^ 2 := by
    have hmul : (s + l) * (7 * (s + l + 1) + 10) ≤ m * (17 * m) :=
      Nat.mul_le_mul hsl_m (by dsimp [m]; omega)
    have hr : m * (17 * m) = 17 * m ^ 2 := by ring
    omega
  have hm_d : s + l ≤ m := hsl_m
  have hs_d : s ≤ m := by dsimp [m]; omega
  omega

/-- Polynomial-time precheck for tagged single-query reductions (`TR26-352` Theorem 6.5):
checks that `z` unpads to a witness packet `pkt = (x, w)` with `|w| ≤ cw * (|x| + 1)^kw`,
`dependsOnSingleQuery M pkt = true`, and `|z| = tagTotalLen |pkt| |q|`. -/
def taggedOneQueryPreCheck (cw kw : Nat) (M : ClockedOracleMachine) (z : Word) : Bool :=
  match unpadTail z with
  | none => false
  | some pkt =>
      match unpackPairProof pkt with
      | none => false
      | some (x, w) =>
          let q := singleQueryOf M pkt
          decide (w.length ≤ cw * (x.length + 1) ^ kw) &&
          dependsOnSingleQuery M pkt &&
          decide (z.length = tagTotalLen pkt.length q.length)

private theorem poly_scale_pow {a m C D cB dB : Nat} (ha : a + 2 ≤ cB * m ^ dB) :
    C * (a + 2) ^ D ≤ C * cB ^ D * m ^ (D * dB) := by
  have hp1 := Nat.pow_le_pow_left ha D
  rw [Nat.mul_pow, ← Nat.pow_mul] at hp1
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left C (by simpa [Nat.mul_comm dB D] using hp1)

/-- `taggedOneQueryPreCheck cw kw M` belongs to uniform clocked `P`. -/
theorem taggedOneQueryPreCheck_inBM_P (cw kw : Nat) (M : ClockedOracleMachine) :
    InBM_P_Clocked (taggedOneQueryPreCheck cw kw M) := by
  obtain ⟨p_dep, ct_d, kt_d, hdep_spec⟩ := dependsOnSingleQuery_inBM_P M
  let N : Nat := 41
  let rIn : Fin N := ⟨12, by omega⟩
  let rQuery : Fin N := ⟨14, by omega⟩
  let rScr : Fin N := ⟨15, by omega⟩
  let rArg : Fin N := ⟨23, by omega⟩
  let rZ : Fin N := ⟨24, by omega⟩
  let rPkt : Fin N := ⟨25, by omega⟩
  let rPkt2 : Fin N := ⟨26, by omega⟩
  let rX : Fin N := ⟨27, by omega⟩
  let rW : Fin N := ⟨28, by omega⟩
  let rOut1 : Fin N := ⟨29, by omega⟩
  let rOut2 : Fin N := ⟨30, by omega⟩
  let rBase : Fin N := ⟨31, by omega⟩
  let rPow : Fin N := ⟨32, by omega⟩
  let rScr1 : Fin N := ⟨33, by omega⟩
  let rScr2 : Fin N := ⟨34, by omega⟩
  let tagPhase : StackBlock N 2 :=
    sbSeq1 (sbCopyWord N rPkt rIn rScr)
      (sbSeq1 (sbBuildQuery M 18)
        (sbSeq1 (sbTagTailZerosLen N rPkt rQuery rOut1 rOut2 rBase rScr1)
          (sbSeq1 (sbPushLenOnes N rPkt rOut1 rScr1)
            (sbSeq1 (.push rOut1 true)
              (sbSeq1 (sbPushLenOnes N rZ rOut2 rScr1)
                (sbSeq2 (sbUnaryEqClean N rOut2 rOut1 rScr1) (sbRet 1) (sbRet 0)))))))
  let depCheck : StackBlock N 2 :=
    sbSeq3 (sbRunClockedBM p_dep ct_d kt_d 29 rArg) tagPhase (sbRet 0) (sbRet 0)
  let polyCheck : StackBlock N 2 :=
    sbSeq2 (sbCheckPolyLen true N cw kw rX rW rOut1 rOut2 rBase rPow rScr1 rScr2)
      (sbSeq1 (sbCopyWord N rPkt rArg rScr) depCheck)
      (sbRet 0)
  let body : StackBlock N 2 :=
    sbSeq1 (sbCopyWord N rIn rZ rScr)
      (sbSeq2 (sbUnpadTail N rIn rPkt rScr)
        (sbSeq1 (sbCopyWord N rPkt rPkt2 rScr)
          (sbSeq2 (sbUnpackPairTotal N rPkt2 rX rW rScr) polyCheck (sbRet 0)))
        (sbRet 0))
  obtain ⟨Cp, Dp, hPoly⟩ := sb_checkPolyLen true N cw kw (rX := rX) (rW := rW)
    (rOut1 := rOut1) (rOut2 := rOut2) (rBase := rBase) (rPow := rPow)
    (rScr1 := rScr1) (rScr2 := rScr2) (by decide)
  obtain ⟨Cd, Dd, hDepBM⟩ := sb_runClockedBM_poly p_dep ct_d kt_d 29 rArg (by dsimp [rArg]; omega)
  obtain ⟨Cq, Dq, hBuildQ⟩ := sb_buildQuery M 18
  let cB := M.cL + 2
  let dB := max M.kL 1
  let Dtot := max (max Dp Dd) (max Dq 3) * dB
  let Ctot := Cp + Cd + Cq * cB ^ Dq + 200 * cB ^ 3 + 200
  refine sbCompileDecider 26 body (taggedOneQueryPreCheck cw kw M) Ctot Dtot (fun z => ?_)
  let m := z.length + 2
  have hm : 1 ≤ m := by dsimp [m]; omega
  have hcB : 1 ≤ cB := by dsimp [cB]; omega
  have hm_bd : m ≤ m ^ Dtot := by
    have hD1 : 1 ≤ Dtot := Nat.mul_pos (by omega) (by dsimp [dB]; omega)
    simpa using Nat.pow_le_pow_right hm hD1
  have hzm : z.length ≤ m := by dsimp [m]; omega
  have h1_bd : 1 ≤ m ^ Dtot := Nat.one_le_pow _ _ hm
  have hCtot : Ctot * m ^ Dtot = Cp * m ^ Dtot + Cd * m ^ Dtot +
      Cq * cB ^ Dq * m ^ Dtot + 200 * cB ^ 3 * m ^ Dtot + 200 * m ^ Dtot := by
    dsimp [Ctot]; ring
  let st0 : SBState N := fun i => if i.val = 12 then z else []
  have e1 := sb_copyWord (src := rIn) (dst := rZ) (scr := rScr)
    (mkFin_ne'' (show (12 : Nat) ≠ 24 by omega))
    (mkFin_ne'' (show (12 : Nat) ≠ 15 by omega))
    (mkFin_ne'' (show (24 : Nat) ≠ 15 by omega)) st0 rfl
  let st1 := sbUpd st0 rZ z
  have he1 : sbUpd st0 rZ (st0 rIn ++ st0 rZ) = st1 := by simp [st1, st0, rIn, rZ]
  rw [he1] at e1
  have e2 := sb_unpadTail (rIn := rIn) (rOut := rPkt) (rScr := rScr)
    (mkFin_ne'' (show (12 : Nat) ≠ 25 by omega))
    (mkFin_ne'' (show (12 : Nat) ≠ 15 by omega))
    (mkFin_ne'' (show (25 : Nat) ≠ 15 by omega)) st1
    (by dsimp only [st1, st0, rPkt, rZ]; rw [sbUpd_ne _ (mkFin_ne'' (show 25 ≠ 24 by omega))]; rfl)
    (by dsimp only [st1, st0, rScr, rZ]; rw [sbUpd_ne _ (mkFin_ne'' (show 15 ≠ 24 by omega))]; rfl)
  have hst0_in : st0 rIn = z := rfl
  have hst1_in : st1 rIn = z := by
    dsimp only [st1, st0, rIn, rZ]
    rw [sbUpd_ne _ (mkFin_ne'' (show (12 : Nat) ≠ 24 by omega))]; rfl
  rw [hst1_in] at e2
  cases hu : unpadTail z with
  | none =>
      rw [hu] at e2
      have hfn : taggedOneQueryPreCheck cw kw M z = false := by simp [taggedOneQueryPreCheck, hu]
      rw [hfn]
      exact ⟨_, sb_weaken (sb_seq1 e1 (sb_seq2_1 e2 (sb_ret (0 : Fin 2) _)))
        (by change _ ≤ Ctot * m ^ Dtot; rw [hCtot, hst0_in]; omega)⟩
  | some pkt =>
      rw [hu] at e2
      have hpkt_len : pkt.length ≤ z.length := Nat.le_of_succ_le (unpadTail_length_le hu)
      let st2 := sbUpd (sbUpd st1 rIn []) rPkt pkt
      have e3 := sb_copyWord (src := rPkt) (dst := rPkt2) (scr := rScr)
        (mkFin_ne'' (show (25 : Nat) ≠ 26 by omega))
        (mkFin_ne'' (show (25 : Nat) ≠ 15 by omega))
        (mkFin_ne'' (show (26 : Nat) ≠ 15 by omega)) st2
        (by
          dsimp only [st2, st1, st0, rScr, rPkt, rIn, rZ]
          rw [sbUpd_ne _ (mkFin_ne'' (show 15 ≠ 25 by omega)),
            sbUpd_ne _ (mkFin_ne'' (show (15 : Nat) ≠ 12 by omega)),
            sbUpd_ne _ (mkFin_ne'' (show 15 ≠ 24 by omega))]; rfl)
      let st3 := sbUpd st2 rPkt2 pkt
      have hst2_pkt : st2 rPkt = pkt := by simp [st2]
      have hst2_pkt2 : st2 rPkt2 = [] := by
        dsimp only [st2, st1, st0, rPkt2, rPkt, rIn, rZ]
        rw [sbUpd_ne _ (mkFin_ne'' (show 26 ≠ 25 by omega)),
          sbUpd_ne _ (mkFin_ne'' (show 26 ≠ 12 by omega)),
          sbUpd_ne _ (mkFin_ne'' (show 26 ≠ 24 by omega))]; rfl
      have he3 : sbUpd st2 rPkt2 (st2 rPkt ++ st2 rPkt2) = st3 := by
        rw [hst2_pkt, hst2_pkt2, List.append_nil]
      rw [he3] at e3
      have hcu := sb_unpackPairTotal (k := N) (pkt := rPkt2) (rU := rX) (rV := rW) (rScr := rScr)
        (mkFin_ne'' (show 26 ≠ 27 by omega)) (mkFin_ne'' (show 26 ≠ 28 by omega))
        (mkFin_ne'' (show 26 ≠ 15 by omega)) (mkFin_ne'' (show 27 ≠ 28 by omega))
        (mkFin_ne'' (show 27 ≠ 15 by omega)) (mkFin_ne'' (show 28 ≠ 15 by omega))
      obtain ⟨st4, e4, hsome4, _⟩ := hcu st3
        (by
          dsimp only [st3, st2, st1, st0, rX, rPkt2, rPkt, rIn, rZ]
          rw [sbUpd_ne _ (mkFin_ne'' (show 27 ≠ 26 by omega)),
            sbUpd_ne _ (mkFin_ne'' (show 27 ≠ 25 by omega)),
            sbUpd_ne _ (mkFin_ne'' (show (27 : Nat) ≠ 12 by omega)),
            sbUpd_ne _ (mkFin_ne'' (show 27 ≠ 24 by omega))]; rfl)
        (by
          dsimp only [st3, st2, st1, st0, rW, rPkt2, rPkt, rIn, rZ]
          rw [sbUpd_ne _ (mkFin_ne'' (show 28 ≠ 26 by omega)),
            sbUpd_ne _ (mkFin_ne'' (show 28 ≠ 25 by omega)),
            sbUpd_ne _ (mkFin_ne'' (show (28 : Nat) ≠ 12 by omega)),
            sbUpd_ne _ (mkFin_ne'' (show 28 ≠ 24 by omega))]; rfl)
        (by
          dsimp only [st3, st2, st1, st0, rScr, rPkt2, rPkt, rIn, rZ]
          rw [sbUpd_ne _ (mkFin_ne'' (show 15 ≠ 26 by omega)),
            sbUpd_ne _ (mkFin_ne'' (show 15 ≠ 25 by omega)),
            sbUpd_ne _ (mkFin_ne'' (show (15 : Nat) ≠ 12 by omega)),
            sbUpd_ne _ (mkFin_ne'' (show 15 ≠ 24 by omega))]; rfl)
      have hst3_p2 : st3 rPkt2 = pkt := by simp [st3]
      rw [hst3_p2] at e4
      cases hup : unpackPairProof pkt with
      | none =>
          rw [hup] at e4
          have hfn : taggedOneQueryPreCheck cw kw M z = false := by
            simp [taggedOneQueryPreCheck, hu, hup]
          rw [hfn]
          exact ⟨_, sb_weaken (sb_seq1 e1 (sb_seq2_0 e2 (sb_seq1 e3 (sb_seq2_1 e4 (sb_ret (0 : Fin 2) _)))))
            (by change _ ≤ Ctot * m ^ Dtot; rw [hCtot, hst0_in, hst2_pkt]; omega)⟩
      | some xw =>
          rcases xw with ⟨x, w⟩
          rw [hup] at e4
          have hxwl : x.length + w.length ≤ pkt.length := unpackPairProof_len_le hup
          have hst4 : st4 = sbUpd (sbUpd (sbUpd st3 rPkt2 []) rX x) rW w := by
            apply hsome4 x w; rw [hst3_p2, hup]
          have hst4_clr : ∀ r : Fin N, r ≠ rZ → r ≠ rPkt → r ≠ rX → r ≠ rW → st4 r = [] := by
            intro r hrZ hrP hrX hrW
            rw [hst4]
            dsimp only [st3, st2, st1, st0]
            rw [sbUpd_ne _ hrW, sbUpd_ne _ hrX]
            by_cases h1 : r = rPkt2
            · subst h1; simp [sbUpd]
            · rw [sbUpd_ne _ h1, sbUpd_ne _ h1, sbUpd_ne _ hrP]
              by_cases h2 : r = rIn
              · subst h2; simp [sbUpd]
              · rw [sbUpd_ne _ h2, sbUpd_ne _ hrZ]
                simp [show r.val ≠ 12 by intro h; exact h2 (Fin.ext h)]
          have e5 := hPoly st4
            (hst4_clr rOut1 (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega))
              (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega)))
            (hst4_clr rOut2 (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega))
              (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega)))
            (hst4_clr rBase (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega))
              (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega)))
            (hst4_clr rPow (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega))
              (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega)))
            (hst4_clr rScr1 (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega))
              (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega)))
            (hst4_clr rScr2 (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega))
              (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega)))
          have hst4_x : st4 rX = x := by
            rw [hst4, sbUpd_ne _ (mkFin_ne'' (show 27 ≠ 28 by omega)), sbUpd_self]
          have hst4_w : st4 rW = w := by rw [hst4, sbUpd_self]
          rw [hst4_x, hst4_w] at e5
          have hxw_m : x.length + w.length + 2 ≤ m := by dsimp [m]; omega
          have h5_bd : Cp * (x.length + w.length + 2) ^ Dp ≤ Cp * m ^ Dtot :=
            Nat.mul_le_mul_left Cp (le_trans (Nat.pow_le_pow_left hxw_m Dp)
              (Nat.pow_le_pow_right hm (le_trans (le_max_left _ _)
                (le_trans (le_max_left _ _) (Nat.le_mul_of_pos_right _ (by dsimp [dB]; omega))))))
          by_cases hlenW : w.length ≤ cw * (x.length + 1) ^ kw
          · simp only [hlenW, decide_true, ↓reduceIte] at e5
            have e6 := sb_copyWord (src := rPkt) (dst := rArg) (scr := rScr)
              (mkFin_ne'' (show (25 : Nat) ≠ 23 by omega))
              (mkFin_ne'' (show (25 : Nat) ≠ 15 by omega))
              (mkFin_ne'' (show (23 : Nat) ≠ 15 by omega)) st4
              (hst4_clr rScr (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega))
                (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega)))
            have hst4_pkt : st4 rPkt = pkt := by
              rw [hst4, sbUpd_ne _ (mkFin_ne'' (show 25 ≠ 28 by omega)),
                sbUpd_ne _ (mkFin_ne'' (show 25 ≠ 27 by omega)),
                sbUpd_ne _ (mkFin_ne'' (show 25 ≠ 26 by omega))]
              dsimp only [st3, st2]
              rw [sbUpd_ne _ (mkFin_ne'' (show 25 ≠ 26 by omega)), sbUpd_self]
            have hst4_arg : st4 rArg = [] :=
              hst4_clr rArg (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega))
                (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega))
            let st5 := sbUpd st4 rArg pkt
            have he6 : sbUpd st4 rArg (st4 rPkt ++ st4 rArg) = st5 := by
              rw [hst4_pkt, hst4_arg, List.append_nil]
            rw [he6] at e6
            have hst5_clr : ∀ r : Fin N, r ≠ rArg → r ≠ rZ → r ≠ rPkt → r ≠ rX → r ≠ rW → st5 r = [] := by
              intro r hrA hrZ hrP hrX hrW
              dsimp [st5]; rw [sbUpd_ne _ hrA]
              exact hst4_clr r hrZ hrP hrX hrW
            have e7 := hDepBM st5 (fun r hr => hst5_clr r (mkFin_ne'' (by omega))
              (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega)))
            have hst5_arg : st5 rArg = pkt := by simp [st5]
            rw [hst5_arg, hdep_spec pkt] at e7
            have h7_bd : Cd * (pkt.length + 2) ^ Dd ≤ Cd * m ^ Dtot :=
              Nat.mul_le_mul_left Cd (le_trans (Nat.pow_le_pow_left (show pkt.length + 2 ≤ m by dsimp [m]; omega) Dd)
                (Nat.pow_le_pow_right hm (le_trans (le_max_right _ _)
                  (le_trans (le_max_left _ _) (Nat.le_mul_of_pos_right _ (by dsimp [dB]; omega))))))
            cases hdep : dependsOnSingleQuery M pkt with
            | false =>
                rw [hdep] at e7
                have hfn : taggedOneQueryPreCheck cw kw M z = false := by
                  simp [taggedOneQueryPreCheck, hu, hup, hdep]
                rw [hfn]
                exact ⟨_, sb_weaken (sb_seq1 e1 (sb_seq2_0 e2 (sb_seq1 e3 (sb_seq2_0 e4
                  (sb_seq2_0 e5 (sb_seq1 e6 (sb_seq3_1 e7 (sb_ret (0 : Fin 2) st5))))))))
                  (by change _ ≤ Ctot * m ^ Dtot; rw [hCtot, hst0_in, hst2_pkt, hst4_pkt]; omega)⟩
            | true =>
                rw [hdep] at e7
                have e8 := sb_copyWord (src := rPkt) (dst := rIn) (scr := rScr)
                  (mkFin_ne'' (show (25 : Nat) ≠ 12 by omega))
                  (mkFin_ne'' (show (25 : Nat) ≠ 15 by omega))
                  (mkFin_ne'' (show (12 : Nat) ≠ 15 by omega)) st5
                  (hst5_clr rScr (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega))
                    (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega)))
                have hst5_pkt : st5 rPkt = pkt := by
                  dsimp [st5]; rw [sbUpd_ne _ (mkFin_ne'' (show 25 ≠ 23 by omega))]; exact hst4_pkt
                have hst5_in : st5 rIn = [] := hst5_clr rIn (mkFin_ne'' (by omega))
                  (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega))
                let st6 := sbUpd st5 rIn pkt
                have he8 : sbUpd st5 rIn (st5 rPkt ++ st5 rIn) = st6 := by
                  rw [hst5_pkt, hst5_in, List.append_nil]
                rw [he8] at e8
                have hst6_0 : ∀ r : Fin (18 + 23), r.val < 12 → st6 r = [] := fun r hr => by
                  dsimp [st6]; rw [sbUpd_ne _ (mkFin_ne'' (by omega))]
                  exact hst5_clr r (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega))
                    (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega))
                have hst6_13 : st6 ⟨13, by omega⟩ = [].reverse := by
                  dsimp [st6]; rw [sbUpd_ne _ (mkFin_ne'' (by omega))]
                  exact hst5_clr ⟨13, by omega⟩ (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega))
                    (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega))
                have hst6_high : ∀ r : Fin (18 + 23), 14 ≤ r.val → r.val < 23 → st6 r = [] := fun r h1 h2 => by
                  dsimp [st6]; rw [sbUpd_ne _ (mkFin_ne'' (by omega))]
                  exact hst5_clr r (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega))
                    (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega))
                have e9 := hBuildQ st6 [] hst6_13 hst6_0
                  (hst6_high ⟨14, by omega⟩ (by simp) (by simp))
                  (hst6_high ⟨15, by omega⟩ (by simp) (by simp))
                  (hst6_high ⟨17, by omega⟩ (by simp) (by simp))
                  (hst6_high ⟨18, by omega⟩ (by simp) (by simp))
                  (hst6_high ⟨19, by omega⟩ (by simp) (by simp))
                  (hst6_high ⟨20, by omega⟩ (by simp) (by simp))
                  (hst6_high ⟨21, by omega⟩ (by simp) (by simp))
                have hst6_12 : st6 ⟨12, by omega⟩ = pkt := by simp [st6, rIn]
                rw [hst6_12] at e9
                let q := singleQueryOf M pkt
                let st7 := sbUpd st6 ⟨14, by omega⟩ q
                have hst7_pkt : st7 rPkt = pkt := by
                  dsimp [st7, st6]; rw [sbUpd_ne _ (mkFin_ne'' (by omega)), sbUpd_ne _ (mkFin_ne'' (by omega))]
                  exact hst5_pkt
                have hst7_q : st7 rQuery = q := by simp [st7, rQuery]
                have hst7_clr : ∀ r : Fin N, r ≠ rQuery → r ≠ rIn → r ≠ rArg → r ≠ rZ → r ≠ rPkt → r ≠ rX → r ≠ rW →
                    st7 r = [] := fun r hq1 hi1 ha1 hz1 hp1 hx1 hw1 => by
                  dsimp [st7]; rw [sbUpd_ne _ hq1]
                  dsimp [st6]; rw [sbUpd_ne _ hi1]
                  exact hst5_clr r ha1 hz1 hp1 hx1 hw1
                have e10 := sb_tagTailZerosLen (k := N) (rS := rPkt) (rL := rQuery) (rOut := rOut1)
                  (rSL := rOut2) (rSL1 := rBase) (rScr := rScr1) (by decide) st7
                  (hst7_clr rOut1 (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega))
                    (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega)))
                  (hst7_clr rOut2 (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega))
                    (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega)))
                  (hst7_clr rBase (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega))
                    (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega)))
                  (hst7_clr rScr1 (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega))
                    (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega)))
                rw [hst7_pkt, hst7_q] at e10
                let st8 := sbUpd st7 rOut1 (List.replicate (pkt.length + 4 * piPair pkt.length q.length) true)
                have e11 := sb_pushLenOnes (k := N) (src := rPkt) (dst := rOut1) (scr := rScr1)
                  (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega)) st8
                  (by dsimp [st8]; rw [sbUpd_ne _ (mkFin_ne'' (by omega))]
                      exact hst7_clr rScr1 (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega))
                        (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega)))
                have hst8_pkt : st8 rPkt = pkt := by
                  dsimp [st8]; rw [sbUpd_ne _ (mkFin_ne'' (by omega))]; exact hst7_pkt
                let st9 := sbUpd st8 rOut1 (List.replicate (2 * pkt.length + 4 * piPair pkt.length q.length) true)
                have he11 : sbUpd st8 rOut1 (List.replicate (st8 rPkt).length true ++ st8 rOut1) = st9 := by
                  rw [hst8_pkt]; change sbUpd st8 rOut1 (List.replicate pkt.length true ++
                    List.replicate (pkt.length + 4 * piPair pkt.length q.length) true) = st9
                  rw [← List.replicate_add, show pkt.length + (pkt.length + 4 * piPair pkt.length q.length) =
                    2 * pkt.length + 4 * piPair pkt.length q.length by omega]
                rw [he11] at e11
                have e12 := sb_push rOut1 true st9
                let st10 := sbUpd st9 rOut1 (List.replicate (tagTotalLen pkt.length q.length) true)
                have he12 : sbUpd st9 rOut1 (true :: st9 rOut1) = st10 := by
                  have hrep : true :: List.replicate (2 * pkt.length + 4 * piPair pkt.length q.length) true =
                      List.replicate (tagTotalLen pkt.length q.length) true := by
                    rw [show tagTotalLen pkt.length q.length =
                      (2 * pkt.length + 4 * piPair pkt.length q.length) + 1 by dsimp [tagTotalLen]; omega,
                      List.replicate_succ]
                  change sbUpd st9 rOut1
                    (true :: List.replicate (2 * pkt.length + 4 * piPair pkt.length q.length) true) = st10
                  rw [hrep]
                rw [he12] at e12
                have e13 := sb_pushLenOnes (k := N) (src := rZ) (dst := rOut2) (scr := rScr1)
                  (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega)) st10
                  (by dsimp [st10, st9, st8]
                      rw [sbUpd_ne _ (mkFin_ne'' (by omega)), sbUpd_ne _ (mkFin_ne'' (by omega)),
                        sbUpd_ne _ (mkFin_ne'' (by omega))]
                      exact hst7_clr rScr1 (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega))
                        (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega)))
                have hst10_z : st10 rZ = z := by
                  dsimp only [st10, st9, st8, st7, st6, st5]
                  rw [sbUpd_ne _ (mkFin_ne'' (show 24 ≠ 29 by omega)),
                    sbUpd_ne _ (mkFin_ne'' (show 24 ≠ 29 by omega)),
                    sbUpd_ne _ (mkFin_ne'' (show 24 ≠ 29 by omega)),
                    sbUpd_ne _ (mkFin_ne'' (show 24 ≠ 14 by omega)),
                    sbUpd_ne _ (mkFin_ne'' (show 24 ≠ 12 by omega)),
                    sbUpd_ne _ (mkFin_ne'' (show 24 ≠ 23 by omega)),
                    hst4,
                    sbUpd_ne _ (mkFin_ne'' (show 24 ≠ 28 by omega)),
                    sbUpd_ne _ (mkFin_ne'' (show 24 ≠ 27 by omega)),
                    sbUpd_ne _ (mkFin_ne'' (show 24 ≠ 26 by omega))]
                  dsimp only [st3, st2, st1]
                  rw [sbUpd_ne _ (mkFin_ne'' (show 24 ≠ 26 by omega)),
                    sbUpd_ne _ (mkFin_ne'' (show 24 ≠ 25 by omega)),
                    sbUpd_ne _ (mkFin_ne'' (show 24 ≠ 12 by omega)),
                    sbUpd_self]
                have hst10_o2 : st10 rOut2 = [] := by
                  dsimp [st10, st9, st8]
                  rw [sbUpd_ne _ (mkFin_ne'' (by omega)), sbUpd_ne _ (mkFin_ne'' (by omega)),
                    sbUpd_ne _ (mkFin_ne'' (by omega))]
                  exact hst7_clr rOut2 (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega))
                    (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega))
                let st11 := sbUpd st10 rOut2 (List.replicate z.length true)
                have he13 : sbUpd st10 rOut2 (List.replicate (st10 rZ).length true ++ st10 rOut2) = st11 := by
                  rw [hst10_z, hst10_o2, List.append_nil]
                rw [he13] at e13
                have e14 := sb_unaryEqClean (k := N) (rA := rOut2) (rB := rOut1) (rScr := rScr1)
                  (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega)) st11
                  (by dsimp [st11, st10, st9, st8]
                      rw [sbUpd_ne _ (mkFin_ne'' (by omega)), sbUpd_ne _ (mkFin_ne'' (by omega)),
                        sbUpd_ne _ (mkFin_ne'' (by omega)), sbUpd_ne _ (mkFin_ne'' (by omega))]
                      exact hst7_clr rScr1 (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega))
                        (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega)))
                have hst11_o2 : st11 rOut2 = List.replicate z.length true := by simp [st11]
                have hst11_o1 : st11 rOut1 = List.replicate (tagTotalLen pkt.length q.length) true := by
                  dsimp [st11, st10, rOut1, rOut2]
                  rw [sbUpd_ne _ (mkFin_ne'' (show 29 ≠ 30 by omega)), sbUpd_self]
                rw [hst11_o2, hst11_o1] at e14
                simp only [List.length_replicate] at e14
                have hq_len : q.length ≤ M.cL * (pkt.length + 1) ^ M.kL := singleQueryOf_length_le M pkt
                have hq_poly : q.length + 2 ≤ cB * m ^ dB := by
                  have hp1 : pkt.length + 1 ≤ m := by dsimp [m]; omega
                  have hp2 := Nat.mul_le_mul_left M.cL (le_trans (Nat.pow_le_pow_left hp1 M.kL)
                    (Nat.pow_le_pow_right hm (le_max_left M.kL 1)))
                  have hm_dB : 1 ≤ m ^ dB := Nat.one_le_pow _ _ hm
                  dsimp [cB, dB] at *; rw [Nat.add_mul]; omega
                have hq_bd : Cq * (pkt.length + ([] : Word).length + 2) ^ Dq ≤ Cq * cB ^ Dq * m ^ Dtot := by
                  have h1 : pkt.length + ([] : Word).length + 2 ≤ m := by simp [m]; omega
                  have p1 := Nat.pow_le_pow_left h1 Dq
                  have p2 := Nat.pow_le_pow_right hm (show Dq ≤ Dtot by
                    dsimp [Dtot, dB]
                    exact le_trans (le_trans (le_max_left Dq 3) (le_max_right _ _))
                      (Nat.le_mul_of_pos_right _ (by omega)))
                  have hc1 : 1 ≤ cB ^ Dq := Nat.one_le_pow _ _ hcB
                  calc Cq * (pkt.length + ([] : Word).length + 2) ^ Dq ≤ Cq * m ^ Dtot :=
                        Nat.mul_le_mul_left Cq (le_trans p1 p2)
                    _ ≤ Cq * cB ^ Dq * m ^ Dtot := by
                        rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left Cq (Nat.le_mul_of_pos_left _ hc1)
                have htag_m : pkt.length + q.length + 2 ≤ cB * m ^ dB := by
                  have hmp : pkt.length ≤ m := by dsimp [m]; omega
                  have hm_dB : m ≤ m ^ dB := by
                    simpa using Nat.pow_le_pow_right hm (show 1 ≤ dB by dsimp [dB]; omega)
                  have h2m : 2 ≤ m := by dsimp [m]; omega
                  have hq2 : q.length ≤ M.cL * m ^ dB := by
                    have hp1 : pkt.length + 1 ≤ m := by dsimp [m]; omega
                    exact le_trans hq_len (Nat.mul_le_mul_left M.cL (le_trans (Nat.pow_le_pow_left hp1 M.kL)
                      (Nat.pow_le_pow_right hm (le_max_left M.kL 1))))
                  dsimp [cB]; rw [Nat.add_mul]; omega
                have htag_bd : 120 * (pkt.length + q.length + 2) ^ 3 ≤ 120 * cB ^ 3 * m ^ Dtot := by
                  have hs := poly_scale_pow (C := 120) (D := 3) htag_m
                  have hp3 : 3 * dB ≤ Dtot := by
                    dsimp [Dtot, dB]
                    exact Nat.mul_le_mul_right _ (le_trans (le_max_right Dq 3) (le_max_right _ _))
                  exact le_trans hs (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hm hp3))
                have htagLen_bd : tagTotalLen pkt.length q.length ≤ 10 * cB ^ 3 * m ^ Dtot := by
                  have hpi := piPair_le pkt.length q.length
                  have h1 : pkt.length + q.length + 1 ≤ cB * m ^ dB := by omega
                  have h2 := Nat.pow_le_pow_left h1 2
                  rw [Nat.mul_pow, ← Nat.pow_mul] at h2
                  have hp2 : 2 * dB ≤ Dtot := by
                    dsimp [Dtot, dB]
                    exact Nat.mul_le_mul_right _ (le_trans (le_trans (show 2 ≤ 3 by omega)
                      (le_max_right Dq 3)) (le_max_right _ _))
                  have hpi_bd : piPair pkt.length q.length ≤ cB ^ 3 * m ^ Dtot :=
                    le_trans (le_trans hpi h2) (Nat.mul_le_mul (Nat.pow_le_pow_right hcB (by omega))
                      (Nat.pow_le_pow_right hm (by simpa [Nat.mul_comm] using hp2)))
                  have hpkt_bd : pkt.length ≤ cB ^ 3 * m ^ Dtot := by
                    have hcb1 : 1 ≤ cB ^ 3 := Nat.one_le_pow _ _ hcB
                    exact le_trans (by dsimp [m]; omega) (Nat.le_mul_of_pos_left _ hcb1 |>.trans
                      (Nat.mul_le_mul_left (cB ^ 3) hm_bd) |> fun h => h)
                  have h1c : 1 ≤ cB ^ 3 * m ^ Dtot :=
                    Nat.mul_pos (Nat.one_le_pow _ _ hcB) h1_bd
                  dsimp [tagTotalLen]; rw [Nat.mul_assoc]; omega
                have hcb_ge : 1 ≤ cB ^ 3 * m ^ Dtot :=
                  Nat.mul_pos (Nat.one_le_pow _ _ hcB) h1_bd
                have e_tail : SB tagPhase st5
                    (if decide (z.length = tagTotalLen pkt.length q.length) then 1 else 0)
                    (sbUpd (sbUpd st11 rOut2 []) rOut1 [])
                    (7 * pkt.length + 5 + Cq * (pkt.length + ([] : Word).length + 2) ^ Dq +
                      120 * (pkt.length + q.length + 2) ^ 3 +
                      (7 * pkt.length + 7) + 1 + (7 * z.length + 7) +
                      (6 * z.length + 4 * tagTotalLen pkt.length q.length + 14) + 1) := by
                  by_cases hteq : z.length = tagTotalLen pkt.length q.length
                  · have hbe : (z.length == tagTotalLen pkt.length q.length) = true := by simp [hteq]
                    rw [hbe] at e14; simp only [↓reduceIte] at e14
                    simp only [hteq, decide_true, ↓reduceIte]
                    have e_t0 := sb_seq1 e8 (sb_seq1 e9 (sb_seq1 e10 (sb_seq1 e11 (sb_seq1 e12
                      (sb_seq1 e13 (sb_seq2_0 (B₁ := sbRet (0 : Fin 2)) e14 (sb_ret (1 : Fin 2) _)))))))
                    refine sb_weaken e_t0 ?_
                    rw [hst5_pkt, hst8_pkt, hst10_z]
                    omega
                  · have hbe : (z.length == tagTotalLen pkt.length q.length) = false := by simp [hteq]
                    rw [hbe] at e14; simp only [Bool.false_eq_true, ↓reduceIte] at e14
                    simp only [hteq, decide_false]
                    have e_t0 := sb_seq1 e8 (sb_seq1 e9 (sb_seq1 e10 (sb_seq1 e11 (sb_seq1 e12
                      (sb_seq1 e13 (sb_seq2_1 (B₀ := sbRet (1 : Fin 2)) e14 (sb_ret (0 : Fin 2) _)))))))
                    refine sb_weaken e_t0 ?_
                    rw [hst5_pkt, hst8_pkt, hst10_z]
                    omega
                simp only [Nat.mul_assoc] at hq_bd htag_bd htagLen_bd hCtot
                by_cases hteq : z.length = tagTotalLen pkt.length q.length
                · simp only [hteq, decide_true, ↓reduceIte] at e_tail
                  have hfn : taggedOneQueryPreCheck cw kw M z = true := by
                    simp only [taggedOneQueryPreCheck, hu, hup, hlenW, hdep, decide_true, Bool.true_and]
                    exact decide_eq_true (by simpa [q] using hteq)
                  rw [hfn]
                  have e_pre0 := sb_seq1 e1 (sb_seq2_0 (B₁ := sbRet (0 : Fin 2)) e2
                    (sb_seq1 e3 (sb_seq2_0 (B₁ := sbRet (0 : Fin 2)) e4
                      (sb_seq2_0 (B₁ := sbRet (0 : Fin 2)) e5 (sb_seq1 e6
                        (sb_seq3_0 (B₁ := sbRet (0 : Fin 2)) (B₂ := sbRet (0 : Fin 2)) e7 e_tail))))))
                  refine ⟨_, sb_weaken e_pre0 ?_⟩
                  change _ ≤ Ctot * m ^ Dtot
                  rw [hCtot, hst0_in, hst2_pkt, hst4_pkt]
                  omega
                · simp only [hteq, decide_false] at e_tail
                  have hfn : taggedOneQueryPreCheck cw kw M z = false := by
                    simp only [taggedOneQueryPreCheck, hu, hup, hlenW, hdep, decide_true, Bool.true_and]
                    exact decide_eq_false (by simpa [q] using hteq)
                  rw [hfn]
                  have e_pre0 := sb_seq1 e1 (sb_seq2_0 (B₁ := sbRet (0 : Fin 2)) e2
                    (sb_seq1 e3 (sb_seq2_0 (B₁ := sbRet (0 : Fin 2)) e4
                      (sb_seq2_0 (B₁ := sbRet (0 : Fin 2)) e5 (sb_seq1 e6
                        (sb_seq3_0 (B₁ := sbRet (0 : Fin 2)) (B₂ := sbRet (0 : Fin 2)) e7 e_tail))))))
                  refine ⟨_, sb_weaken e_pre0 ?_⟩
                  change _ ≤ Ctot * m ^ Dtot
                  rw [hCtot, hst0_in, hst2_pkt, hst4_pkt]
                  omega
          · simp only [hlenW, decide_false, ↓reduceIte] at e5
            have hfn : taggedOneQueryPreCheck cw kw M z = false := by
              simp [taggedOneQueryPreCheck, hu, hup, hlenW]
            rw [hfn]
            exact ⟨_, sb_weaken (sb_seq1 e1 (sb_seq2_0 e2 (sb_seq1 e3 (sb_seq2_0 e4
              (sb_seq2_1 e5 (sb_ret (0 : Fin 2) _))))))
              (by change _ ≤ Ctot * m ^ Dtot; rw [hCtot, hst0_in, hst2_pkt]; omega)⟩

/-- Tagged single-query language `A` associated with `(cw, kw, M, O_yes)` (`TR26-352` Theorem 6.5):
accepts `z` iff `z` passes `taggedOneQueryPreCheck cw kw M z` (with decoded packet `pkt`) and
`O_yes (singleQueryOf M pkt) = true`. -/
def taggedOneQueryLang (cw kw : Nat) (M : ClockedOracleMachine)
    (O_yes : Word → Bool) (z : Word) : Bool :=
  taggedOneQueryPreCheck cw kw M z &&
    match unpadTail z with
    | none => false
    | some pkt => O_yes (singleQueryOf M pkt)

private theorem taggedOneQuery_verifier (cw kw : Nat) (M : ClockedOracleMachine)
    (pY : BinaryMachine.Program) (cwO kwO ctO ktO : Nat) :
    ∃ (pA : BinaryMachine.Program) (ctA ktA : Nat),
      ∀ z v : Word,
        BinaryMachine.evaluate pA (pairPacket z v) (bmClock ctA ktA (pairPacket z v)) =
          some
            (if taggedOneQueryPreCheck cw kw M z then
              match unpadTail z with
              | none => false
              | some pkt =>
                  let q := singleQueryOf M pkt
                  decide (v.length ≤ cwO * (q.length + 1) ^ kwO) &&
                    decide (BinaryMachine.evaluate pY (pairPacket q v)
                      (bmClock ctO ktO (pairPacket q v)) = some true)
             else false) := by
  obtain ⟨p_pre, ct_pre, kt_pre, hpre_spec⟩ := taggedOneQueryPreCheck_inBM_P cw kw M
  let N : Nat := 41
  let rZ : Fin N := ⟨12, by omega⟩
  let rV : Fin N := ⟨13, by omega⟩
  let rQuery : Fin N := ⟨14, by omega⟩
  let rScr : Fin N := ⟨15, by omega⟩
  let rArg : Fin N := ⟨23, by omega⟩
  let rPkt : Fin N := ⟨24, by omega⟩
  let rOut1 : Fin N := ⟨25, by omega⟩
  let rOut2 : Fin N := ⟨26, by omega⟩
  let rBase : Fin N := ⟨27, by omega⟩
  let rPow : Fin N := ⟨28, by omega⟩
  let rScr1 : Fin N := ⟨29, by omega⟩
  let rScr2 : Fin N := ⟨30, by omega⟩
  let rVSaved : Fin N := ⟨31, by omega⟩
  let tailBlock : StackBlock N 2 :=
    sbSeq1 (sbBuildQuery M 18)
      (sbSeq2 (sbCheckPolyLen true N cwO kwO rQuery rVSaved rOut1 rOut2 rBase rPow rScr1 rScr2)
        (sbSeq2 (sbCallPairBM pY ctO ktO 29 rQuery rVSaved rArg rScr) (sbRet 1) (sbRet 0))
        (sbRet 0))
  let body : StackBlock N 2 :=
    sbSeq1 (sbCopyWord N rV rVSaved rScr)
      (sbSeq1 (sbClear N rV)
        (sbSeq1 (sbCopyWord N rZ rArg rScr)
          (sbSeq3 (sbRunClockedBM p_pre ct_pre kt_pre 29 rArg)
            (sbSeq1 (sbClear N rArg)
              (sbSeq2 (sbUnpadTail N rZ rPkt rScr)
                (sbSeq1 (sbCopyWord N rPkt rZ rScr) tailBlock)
                (sbRet 0)))
            (sbRet 0) (sbRet 0))))
  obtain ⟨Cp, Dp, hPre⟩ := sb_runClockedBM_poly p_pre ct_pre kt_pre 29 rArg (by dsimp [rArg]; omega)
  obtain ⟨Cq, Dq, hBuildQ⟩ := sb_buildQuery M 18
  obtain ⟨Clen, Dlen, hPoly⟩ := sb_checkPolyLen true N cwO kwO (rX := rQuery) (rW := rVSaved)
    (rOut1 := rOut1) (rOut2 := rOut2) (rBase := rBase) (rPow := rPow)
    (rScr1 := rScr1) (rScr2 := rScr2) (by decide)
  obtain ⟨Cy, Dy, hCall⟩ := sb_callPairBM pY ctO ktO 29 (rA := rQuery) (rB := rVSaved)
    (rArg := rArg) (rScr := rScr) (by dsimp [rArg]; omega) (by decide)
  let cB := M.cL + 2
  let dB := max M.kL 1
  let Dtot := max (max Dp Dq) (max Dlen (max Dy 1)) * dB
  let Ctot := Cp + Cq + Clen * cB ^ Dlen + Cy * cB ^ Dy + 60
  let f : Word → Word → Bool := fun z v =>
    if taggedOneQueryPreCheck cw kw M z then
      match unpadTail z with
      | none => false
      | some pkt =>
          let q := singleQueryOf M pkt
          decide (v.length ≤ cwO * (q.length + 1) ^ kwO) &&
            decide (BinaryMachine.evaluate pY (pairPacket q v)
              (bmClock ctO ktO (pairPacket q v)) = some true)
    else false
  refine sbCompilePairDecider 26 body f Ctot Dtot (fun z v => ?_)
  let m := z.length + v.length + 2
  have hm : 1 ≤ m := by dsimp [m]; omega
  have hcB : 1 ≤ cB := by dsimp [cB]; omega
  have hm_bd : m ≤ m ^ Dtot := by
    have hD1 : 1 ≤ Dtot := Nat.mul_pos (by omega) (by dsimp [dB]; omega)
    simpa using Nat.pow_le_pow_right hm hD1
  have h1_bd : 1 ≤ m ^ Dtot := Nat.one_le_pow _ _ hm
  have hzm : z.length ≤ m := by dsimp [m]; omega
  have hvm : v.length ≤ m := by dsimp [m]; omega
  have hCtot : Ctot * m ^ Dtot = Cp * m ^ Dtot + Cq * m ^ Dtot +
      Clen * cB ^ Dlen * m ^ Dtot + Cy * cB ^ Dy * m ^ Dtot + 60 * m ^ Dtot := by
    dsimp [Ctot]; ring
  let st0 : SBState N := fun i => if i.val = 12 then z else if i.val = 13 then v else []
  have e1 := sb_copyWord (src := rV) (dst := rVSaved) (scr := rScr)
    (mkFin_ne'' (show 13 ≠ 31 by omega)) (mkFin_ne'' (show 13 ≠ 15 by omega))
    (mkFin_ne'' (show 31 ≠ 15 by omega)) st0 rfl
  let st1 := sbUpd st0 rVSaved v
  have he1 : sbUpd st0 rVSaved (st0 rV ++ st0 rVSaved) = st1 := by simp [st1, st0, rV, rVSaved]
  rw [he1] at e1
  have e2 := sb_clear rV st1
  let st2 := sbUpd st1 rV []
  have e3 := sb_copyWord (src := rZ) (dst := rArg) (scr := rScr)
    (mkFin_ne'' (show 12 ≠ 23 by omega)) (mkFin_ne'' (show 12 ≠ 15 by omega))
    (mkFin_ne'' (show 23 ≠ 15 by omega)) st2
    (by dsimp only [st2, st1, st0, rScr, rV, rVSaved]
        rw [sbUpd_ne _ (mkFin_ne'' (show 15 ≠ 13 by omega)),
          sbUpd_ne _ (mkFin_ne'' (show 15 ≠ 31 by omega))]; rfl)
  have hst2_z : st2 rZ = z := by
    dsimp only [st2, st1, st0, rZ, rV, rVSaved]
    rw [sbUpd_ne _ (mkFin_ne'' (show 12 ≠ 13 by omega)),
      sbUpd_ne _ (mkFin_ne'' (show 12 ≠ 31 by omega))]; rfl
  have hst2_arg : st2 rArg = [] := by
    dsimp only [st2, st1, st0, rArg, rV, rVSaved]
    rw [sbUpd_ne _ (mkFin_ne'' (show 23 ≠ 13 by omega)),
      sbUpd_ne _ (mkFin_ne'' (show 23 ≠ 31 by omega))]; rfl
  let st3 := sbUpd st2 rArg z
  have he3 : sbUpd st2 rArg (st2 rZ ++ st2 rArg) = st3 := by
    rw [hst2_z, hst2_arg, List.append_nil]
  rw [he3] at e3
  have hst3_0 : ∀ r : Fin N, r.val < 12 → st3 r = [] := fun r hr => by
    dsimp only [st3, st2, st1, st0]
    rw [sbUpd_ne _ (mkFin_ne'' (show r.val ≠ 23 by omega)),
      sbUpd_ne _ (mkFin_ne'' (show r.val ≠ 13 by omega)),
      sbUpd_ne _ (mkFin_ne'' (show r.val ≠ 31 by omega))]
    simp [show r.val ≠ 12 by omega, show r.val ≠ 13 by omega]
  have e4 := hPre st3 hst3_0
  have hst3_arg : st3 rArg = z := by simp [st3]
  rw [hst3_arg, hpre_spec z] at e4
  have hst0_v : st0 rV = v := rfl
  have hst1_v : st1 rV = v := by
    dsimp only [st1, st0, rV, rVSaved]
    rw [sbUpd_ne _ (mkFin_ne'' (show 13 ≠ 31 by omega))]; rfl
  have h4_bd : Cp * (z.length + 2) ^ Dp ≤ Cp * m ^ Dtot :=
    Nat.mul_le_mul_left Cp (le_trans (Nat.pow_le_pow_left (by dsimp [m]; omega) Dp)
      (Nat.pow_le_pow_right hm (le_trans (le_max_left _ _)
        (le_trans (le_max_left _ _) (Nat.le_mul_of_pos_right _ (by dsimp [dB]; omega))))))
  cases hpre : taggedOneQueryPreCheck cw kw M z with
  | false =>
      rw [hpre] at e4
      have hf : f z v = false := by simp [f, hpre]
      rw [hf]
      exact ⟨_, sb_weaken (sb_seq1 e1 (sb_seq1 e2 (sb_seq1 e3 (sb_seq3_1 e4 (sb_ret (0 : Fin 2) _)))))
        (by change _ ≤ Ctot * m ^ Dtot; rw [hCtot, hst0_v, hst1_v, hst2_z]; omega)⟩
  | true =>
      rw [hpre] at e4
      have e5 := sb_clear rArg st3
      let st4 := sbUpd st3 rArg []
      have e6 := sb_unpadTail (rIn := rZ) (rOut := rPkt) (rScr := rScr)
        (mkFin_ne'' (show 12 ≠ 24 by omega)) (mkFin_ne'' (show 12 ≠ 15 by omega))
        (mkFin_ne'' (show 24 ≠ 15 by omega)) st4
        (by dsimp only [st4, st3, st2, st1, st0, rPkt, rArg, rV, rVSaved]
            rw [sbUpd_ne _ (mkFin_ne'' (show 24 ≠ 23 by omega)),
              sbUpd_ne _ (mkFin_ne'' (show 24 ≠ 23 by omega)),
              sbUpd_ne _ (mkFin_ne'' (show 24 ≠ 13 by omega)),
              sbUpd_ne _ (mkFin_ne'' (show 24 ≠ 31 by omega))]; rfl)
        (by dsimp only [st4, st3, st2, st1, st0, rScr, rArg, rV, rVSaved]
            rw [sbUpd_ne _ (mkFin_ne'' (show 15 ≠ 23 by omega)),
              sbUpd_ne _ (mkFin_ne'' (show 15 ≠ 23 by omega)),
              sbUpd_ne _ (mkFin_ne'' (show 15 ≠ 13 by omega)),
              sbUpd_ne _ (mkFin_ne'' (show 15 ≠ 31 by omega))]; rfl)
      have hst4_z : st4 rZ = z := by
        dsimp only [st4, st3]
        rw [sbUpd_ne _ (mkFin_ne'' (show 12 ≠ 23 by omega)),
          sbUpd_ne _ (mkFin_ne'' (show 12 ≠ 23 by omega))]; exact hst2_z
      rw [hst4_z] at e6
      cases hu : unpadTail z with
      | none =>
          exfalso; simp [taggedOneQueryPreCheck, hu] at hpre
      | some pkt =>
          rw [hu] at e6
          have hpkt_len : pkt.length ≤ z.length := Nat.le_of_succ_le (unpadTail_length_le hu)
          let st5 := sbUpd (sbUpd st4 rZ []) rPkt pkt
          have e7 := sb_copyWord (src := rPkt) (dst := rZ) (scr := rScr)
            (mkFin_ne'' (show 24 ≠ 12 by omega)) (mkFin_ne'' (show 24 ≠ 15 by omega))
            (mkFin_ne'' (show 12 ≠ 15 by omega)) st5
            (by dsimp only [st5, st4, st3, st2, st1, st0, rScr, rPkt, rZ, rArg, rV, rVSaved]
                rw [sbUpd_ne _ (mkFin_ne'' (show 15 ≠ 24 by omega)),
                  sbUpd_ne _ (mkFin_ne'' (show 15 ≠ 12 by omega)),
                  sbUpd_ne _ (mkFin_ne'' (show 15 ≠ 23 by omega)),
                  sbUpd_ne _ (mkFin_ne'' (show 15 ≠ 23 by omega)),
                  sbUpd_ne _ (mkFin_ne'' (show 15 ≠ 13 by omega)),
                  sbUpd_ne _ (mkFin_ne'' (show 15 ≠ 31 by omega))]; rfl)
          have hst5_pkt : st5 rPkt = pkt := by simp [st5]
          have hst5_z : st5 rZ = [] := by
            dsimp only [st5, rZ, rPkt]
            rw [sbUpd_ne _ (mkFin_ne'' (show 12 ≠ 24 by omega)), sbUpd_self]
          let st6 := sbUpd st5 rZ pkt
          have he7 : sbUpd st5 rZ (st5 rPkt ++ st5 rZ) = st6 := by
            rw [hst5_pkt, hst5_z, List.append_nil]
          rw [he7] at e7
          have hst6_clr : ∀ r : Fin N, r ≠ rZ → r ≠ rPkt → r ≠ rVSaved → st6 r = [] := by
            intro r hrZ hrP hrVS
            dsimp only [st6, st5, st4, st3, st2, st1, st0]
            rw [sbUpd_ne _ hrZ, sbUpd_ne _ hrP, sbUpd_ne _ hrZ]
            by_cases h1 : r = rArg
            · subst h1; simp [sbUpd]
            · rw [sbUpd_ne _ h1, sbUpd_ne _ h1]
              by_cases h2 : r = rV
              · subst h2; simp [sbUpd]
              · rw [sbUpd_ne _ h2, sbUpd_ne _ hrVS]
                simp [show r.val ≠ 12 by intro h; exact hrZ (Fin.ext h),
                  show r.val ≠ 13 by intro h; exact h2 (Fin.ext h)]
          have e8 := hBuildQ st6 []
            (hst6_clr rV (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega)))
            (fun r hr => hst6_clr r (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega)))
            (hst6_clr ⟨14, by omega⟩ (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega)))
            (hst6_clr ⟨15, by omega⟩ (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega)))
            (hst6_clr ⟨17, by omega⟩ (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega)))
            (hst6_clr ⟨18, by omega⟩ (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega)))
            (hst6_clr ⟨19, by omega⟩ (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega)))
            (hst6_clr ⟨20, by omega⟩ (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega)))
            (hst6_clr ⟨21, by omega⟩ (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega)))
          have hst6_z : st6 ⟨12, by omega⟩ = pkt := by simp [st6, rZ]
          rw [hst6_z] at e8
          set q := singleQueryOf M pkt
          let st7 := sbUpd st6 ⟨14, by omega⟩ q
          have hst7_clr : ∀ r : Fin N, r ≠ rQuery → r ≠ rZ → r ≠ rPkt → r ≠ rVSaved → st7 r = [] :=
            fun r hq' hz' hp' hv' => by
              dsimp only [st7]; rw [sbUpd_ne _ hq']; exact hst6_clr r hz' hp' hv'
          have e9 := hPoly st7
            (hst7_clr rOut1 (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega))
              (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega)))
            (hst7_clr rOut2 (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega))
              (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega)))
            (hst7_clr rBase (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega))
              (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega)))
            (hst7_clr rPow (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega))
              (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega)))
            (hst7_clr rScr1 (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega))
              (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega)))
            (hst7_clr rScr2 (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega))
              (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega)))
          have hst7_q : st7 rQuery = q := by simp [st7, rQuery]
          have hst7_vs : st7 rVSaved = v := by
            dsimp only [st7, st6, st5, st4, st3, st2, st1]
            rw [sbUpd_ne _ (mkFin_ne'' (show 31 ≠ 14 by omega)),
              sbUpd_ne _ (mkFin_ne'' (show 31 ≠ 12 by omega)),
              sbUpd_ne _ (mkFin_ne'' (show 31 ≠ 24 by omega)),
              sbUpd_ne _ (mkFin_ne'' (show 31 ≠ 12 by omega)),
              sbUpd_ne _ (mkFin_ne'' (show 31 ≠ 23 by omega)),
              sbUpd_ne _ (mkFin_ne'' (show 31 ≠ 23 by omega)),
              sbUpd_ne _ (mkFin_ne'' (show 31 ≠ 13 by omega)),
              sbUpd_self]
          rw [hst7_q, hst7_vs] at e9
          have hq_len : q.length ≤ M.cL * (pkt.length + 1) ^ M.kL := singleQueryOf_length_le M pkt
          have hqv_poly : q.length + v.length + 2 ≤ cB * m ^ dB := by
            have hp1 : pkt.length + 1 ≤ m := by dsimp [m]; omega
            have hq2 : q.length ≤ M.cL * m ^ dB := le_trans hq_len
              (Nat.mul_le_mul_left M.cL (le_trans (Nat.pow_le_pow_left hp1 M.kL)
                (Nat.pow_le_pow_right hm (le_max_left M.kL 1))))
            have hm_dB : m ≤ m ^ dB := by
              simpa using Nat.pow_le_pow_right hm (show 1 ≤ dB by dsimp [dB]; omega)
            have h2m : 2 ≤ m := by dsimp [m]; omega
            dsimp [cB]; rw [Nat.add_mul]; omega
          have h8_bd : Cq * (pkt.length + ([] : Word).length + 2) ^ Dq ≤ Cq * m ^ Dtot :=
            Nat.mul_le_mul_left Cq (le_trans (Nat.pow_le_pow_left (by simp [m]; omega) Dq)
              (Nat.pow_le_pow_right hm (le_trans (le_trans (le_max_right Dp Dq) (le_max_left _ _))
                (Nat.le_mul_of_pos_right _ (by dsimp [dB]; omega)))))
          have h9_bd : Clen * (q.length + v.length + 2) ^ Dlen ≤ Clen * (cB ^ Dlen * m ^ Dtot) := by
            have hs := poly_scale_pow (C := Clen) (D := Dlen) hqv_poly
            have hd : Dlen * dB ≤ Dtot := by
              dsimp [Dtot, dB]
              exact Nat.mul_le_mul_right _ (le_trans (le_max_left _ _) (le_max_right _ _))
            rw [Nat.mul_assoc] at hs
            exact le_trans hs (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hm hd)))
          have h10_bd : Cy * (q.length + v.length + 2) ^ Dy ≤ Cy * (cB ^ Dy * m ^ Dtot) := by
            have hs := poly_scale_pow (C := Cy) (D := Dy) hqv_poly
            have hd : Dy * dB ≤ Dtot := by
              dsimp [Dtot, dB]
              exact Nat.mul_le_mul_right _
                (le_trans (le_trans (le_max_left Dy 1) (le_max_right Dlen _)) (le_max_right _ _))
            rw [Nat.mul_assoc] at hs
            exact le_trans hs (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hm hd)))
          simp only [Nat.mul_assoc] at hCtot
          have hst3_arg_l : (st3 rArg).length = z.length := by simp [hst3_arg]
          by_cases hvb : v.length ≤ cwO * (q.length + 1) ^ kwO
          · simp only [hvb, decide_true, ↓reduceIte] at e9
            have e10 := hCall st7 (fun r hr => hst7_clr r (mkFin_ne'' (by omega))
              (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega)))
              (hst7_clr rArg (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega))
                (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega)))
              (hst7_clr rScr (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega))
                (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega)))
            rw [hst7_q, hst7_vs] at e10
            have e_tail : SB tailBlock st6 (if decide (BinaryMachine.evaluate pY (pairPacket q v)
                (bmClock ctO ktO (pairPacket q v)) = some true) then 1 else 0) st7
                (Cq * (pkt.length + ([] : Word).length + 2) ^ Dq +
                  (Clen * (q.length + v.length + 2) ^ Dlen +
                    (Cy * (q.length + v.length + 2) ^ Dy + 1))) := by
              by_cases hyv : BinaryMachine.evaluate pY (pairPacket q v)
                  (bmClock ctO ktO (pairPacket q v)) = some true
              · simp only [hyv, decide_true, ↓reduceIte] at e10 ⊢
                exact sb_seq1 e8 (sb_seq2_0 (B₁ := sbRet (0 : Fin 2)) e9
                  (sb_seq2_0 (B₁ := sbRet (0 : Fin 2)) e10 (sb_ret (1 : Fin 2) st7)))
              · simp only [hyv, decide_false, Bool.false_eq_true, ↓reduceIte] at e10 ⊢
                exact sb_seq1 e8 (sb_seq2_0 (B₁ := sbRet (0 : Fin 2)) e9
                  (sb_seq2_1 (B₀ := sbRet (1 : Fin 2)) e10 (sb_ret (0 : Fin 2) st7)))
            have hf : f z v = decide (BinaryMachine.evaluate pY (pairPacket q v)
                (bmClock ctO ktO (pairPacket q v)) = some true) := by
              simp [f, hpre, hu, q, hvb]
            rw [hf]
            have e_all := sb_seq1 e1 (sb_seq1 e2 (sb_seq1 e3 (sb_seq3_0
              (B₁ := sbRet (0 : Fin 2)) (B₂ := sbRet (0 : Fin 2)) e4
              (sb_seq1 e5 (sb_seq2_0 (B₁ := sbRet (0 : Fin 2)) e6 (sb_seq1 e7 e_tail))))))
            refine ⟨_, sb_weaken e_all ?_⟩
            change _ ≤ Ctot * m ^ Dtot
            rw [hCtot, hst0_v, hst1_v, hst2_z, hst3_arg_l, hst5_pkt]
            omega
          · simp only [hvb, decide_false, ↓reduceIte] at e9
            have hf : f z v = false := by simp [f, hpre, hu, q, hvb]
            rw [hf]
            have e_tail := sb_seq1 e8 (sb_seq2_1
              (B₀ := sbSeq2 (sbCallPairBM pY ctO ktO 29 rQuery rVSaved rArg rScr)
                (sbRet (1 : Fin 2)) (sbRet (0 : Fin 2)))
              e9 (sb_ret (0 : Fin 2) st7))
            have e_all := sb_seq1 e1 (sb_seq1 e2 (sb_seq1 e3 (sb_seq3_0
              (B₁ := sbRet (0 : Fin 2)) (B₂ := sbRet (0 : Fin 2)) e4
              (sb_seq1 e5 (sb_seq2_0 (B₁ := sbRet (0 : Fin 2)) e6 (sb_seq1 e7 e_tail))))))
            refine ⟨_, sb_weaken e_all ?_⟩
            change _ ≤ Ctot * m ^ Dtot
            rw [hCtot, hst0_v, hst1_v, hst2_z, hst3_arg_l, hst5_pkt]
            omega

private theorem tagTotalLen_ge_l (s l : Nat) : l ≤ tagTotalLen s l := by
  have h0 : l ≤ s + l := by omega
  have h1 : s + l ≤ (s + l) * (s + l + 1) := Nat.le_mul_of_pos_right _ (by omega)
  dsimp [tagTotalLen, piPair]; omega

private theorem taggedOneQuery_inBM_OUP {O_yes O_no L : Word → Bool}
    (hO : InBM_prOUP O_yes O_no)
    {M : ClockedOracleMachine} (hQ : M.cQ = 1 ∧ M.kQ = 0) {cw kw : Nat}
    (hM : ∀ n : Nat, ∃ w : Word, w.length ≤ cw * (n + 1) ^ kw ∧
      ∀ x : Word, x.length = n → ∀ O : Word → Bool, PromiseValid O_yes O_no O →
        (L x = true → M.eval O (pairPacket x w) = some true ∧
          ∀ w' : Word, w'.length ≤ cw * (n + 1) ^ kw → w' ≠ w →
            M.eval O (pairPacket x w') = some false) ∧
        (L x = false → ∀ w' : Word, w'.length ≤ cw * (n + 1) ^ kw →
          M.eval O (pairPacket x w') = some false)) :
    InBM_OUP (taggedOneQueryLang cw kw M O_yes) := by
  rcases hO with ⟨hDisj, pY, cwO, kwO, ctO, ktO, hO_spec⟩
  obtain ⟨pA, ctA, ktA, hpA⟩ := taggedOneQuery_verifier cw kw M pY cwO kwO ctO ktO
  refine ⟨pA, cwO, kwO, ctA, ktA, fun m => ?_⟩
  by_cases hex : ∃ z0 : Word, z0.length = m ∧ taggedOneQueryPreCheck cw kw M z0 = true
  · rcases hex with ⟨z0, hz0_len, hz0_pre⟩
    obtain ⟨pkt0, hu0, x0, w0, hup0, hlen0, hdep0, htag0⟩ :
        ∃ pkt0, unpadTail z0 = some pkt0 ∧ ∃ x0 w0, unpackPairProof pkt0 = some (x0, w0) ∧
          w0.length ≤ cw * (x0.length + 1) ^ kw ∧ dependsOnSingleQuery M pkt0 = true ∧
          z0.length = tagTotalLen pkt0.length (singleQueryOf M pkt0).length := by
      simp only [taggedOneQueryPreCheck] at hz0_pre
      cases hu : unpadTail z0 with
      | none => simp [hu] at hz0_pre
      | some p =>
          rw [hu] at hz0_pre
          cases hup : unpackPairProof p with
          | none => simp [hup] at hz0_pre
          | some xw =>
              rcases xw with ⟨x, w⟩
              simp [hup] at hz0_pre
              exact ⟨p, rfl, x, w, hup, hz0_pre.1.1, hz0_pre.1.2, hz0_pre.2⟩
    let l0 := (singleQueryOf M pkt0).length
    obtain ⟨wO, hwO_len, hwO_spec⟩ := hO_spec l0
    refine ⟨wO, le_trans hwO_len (Nat.mul_le_mul_left cwO (Nat.pow_le_pow_left
      (by have hle := tagTotalLen_ge_l pkt0.length l0; dsimp [l0] at *; omega) kwO)), ?_⟩
    intro z hzm
    by_cases hpre : taggedOneQueryPreCheck cw kw M z = true
    · obtain ⟨pkt, hu, x, w, hup, hlenw, hdep, htag⟩ :
          ∃ pkt, unpadTail z = some pkt ∧ ∃ x w, unpackPairProof pkt = some (x, w) ∧
            w.length ≤ cw * (x.length + 1) ^ kw ∧ dependsOnSingleQuery M pkt = true ∧
            z.length = tagTotalLen pkt.length (singleQueryOf M pkt).length := by
        simp only [taggedOneQueryPreCheck] at hpre
        cases hu' : unpadTail z with
        | none => simp [hu'] at hpre
        | some p =>
            rw [hu'] at hpre
            cases hup' : unpackPairProof p with
            | none => simp [hup'] at hpre
            | some xw =>
                rcases xw with ⟨x', w'⟩
                simp [hup'] at hpre
                exact ⟨p, rfl, x', w', hup', hpre.1.1, hpre.1.2, hpre.2⟩
      have hpinj := tagTotalLen_inj (htag.symm.trans (hzm.trans (hz0_len.symm.trans htag0)))
      have hql : (singleQueryOf M pkt).length = l0 := hpinj.2
      have hpkt_eq : pkt = pairPacket x w := unpackPairProof_eq_pair hup
      have hInv : ∀ O₁ O₂ : Word → Bool, PromiseValid O_yes O_no O₁ → PromiseValid O_yes O_no O₂ →
          M.eval O₁ pkt = M.eval O₂ pkt := by
        intro O₁ O₂ hp1 hp2
        obtain ⟨wn, _, hwn⟩ := hM x.length
        have hx1 := hwn x rfl O₁ hp1
        have hx2 := hwn x rfl O₂ hp2
        rw [hpkt_eq]
        cases hL : L x
        · rw [hx1.2 hL w hlenw, hx2.2 hL w hlenw]
        · by_cases hww : w = wn
          · subst hww; rw [(hx1.1 hL).1, (hx2.1 hL).1]
          · rw [(hx1.1 hL).2 w hlenw hww, (hx2.1 hL).2 w hlenw hww]
      have hprom := lem_6_4_guarded_single_query M hQ O_yes O_no hDisj pkt hInv hdep
      have hOs := hwO_spec (singleQueryOf M pkt) hql
      constructor
      · intro hA
        have hOy : O_yes (singleQueryOf M pkt) = true := by
          simpa [taggedOneQueryLang, hpre, hu] using hA
        have hY := (hOs.1 hOy)
        constructor
        · rw [hpA z wO]
          simp [hpre, hu, hwO_len, hql, hY.1]
        · intro w' hw'_len hw'_ne
          rw [hpA z w']
          by_cases hw'O : w'.length ≤ cwO * (l0 + 1) ^ kwO
          · simp [hpre, hu, hql, hw'O, hY.2 w' hw'O hw'_ne]
          · simp [hpre, hu, hql, hw'O]
      · intro hAn w' _
        have hOn : O_no (singleQueryOf M pkt) = true := by
          have hOyf : O_yes (singleQueryOf M pkt) = false := by
            have hA' : (taggedOneQueryPreCheck cw kw M z && O_yes (singleQueryOf M pkt)) = false := by
              simpa [taggedOneQueryLang, hu] using hAn
            simp [hpre] at hA'
            exact hA'
          rcases hprom with hy | hn
          · rw [hy] at hOyf; cases hOyf
          · exact hn
        rw [hpA z w']
        by_cases hw'O : w'.length ≤ cwO * (l0 + 1) ^ kwO
        · simp [hpre, hu, hql, hw'O, hOs.2 hOn w' hw'O]
        · simp [hpre, hu, hql, hw'O]
    · have hpf : taggedOneQueryPreCheck cw kw M z = false := Bool.eq_false_iff.mpr hpre
      have hAf : taggedOneQueryLang cw kw M O_yes z = false := by
        simp [taggedOneQueryLang, hpf]
      exact ⟨(fun ht => by rw [hAf] at ht; cases ht),
        fun _ w' _ => by rw [hpA z w']; simp [hpf]⟩
  · refine ⟨[], Nat.zero_le _, fun z hzm => ?_⟩
    have hpre : taggedOneQueryPreCheck cw kw M z = false := by
      by_contra ht
      exact hex ⟨z, hzm, Bool.eq_true_of_not_eq_false ht⟩
    have hAf : taggedOneQueryLang cw kw M O_yes z = false := by
      simp [taggedOneQueryLang, hpre]
    constructor
    · intro ht; rw [hAf] at ht; cases ht
    · intro _ w' _; rw [hpA z w']; simp [hpre]

private theorem taggedOneQuery_inBM_UP {O_yes O_no L : Word → Bool}
    (hO : InBM_prUP O_yes O_no)
    {M : ClockedOracleMachine} (hQ : M.cQ = 1 ∧ M.kQ = 0) {cw kw : Nat}
    (hM : ∀ x : Word,
      let B := cw * (x.length + 1) ^ kw
      (L x = true → ∃ w : Word, w.length ≤ B ∧
        ∀ O : Word → Bool, PromiseValid O_yes O_no O →
          M.eval O (pairPacket x w) = some true ∧
          ∀ w' : Word, w'.length ≤ B → w' ≠ w → M.eval O (pairPacket x w') = some false) ∧
      (L x = false → ∀ O : Word → Bool, PromiseValid O_yes O_no O →
        ∀ w' : Word, w'.length ≤ B → M.eval O (pairPacket x w') = some false)) :
    InBM_UP (taggedOneQueryLang cw kw M O_yes) := by
  rcases hO with ⟨hDisj, pY, cwO, kwO, ctO, ktO, hO_spec⟩
  obtain ⟨pA, ctA, ktA, hpA⟩ := taggedOneQuery_verifier cw kw M pY cwO kwO ctO ktO
  refine ⟨pA, cwO, kwO, ctA, ktA, fun z => ?_⟩
  by_cases hpre : taggedOneQueryPreCheck cw kw M z = true
  · obtain ⟨pkt, hu, x, w, hup, hlenw, hdep, htag⟩ :
        ∃ pkt, unpadTail z = some pkt ∧ ∃ x w, unpackPairProof pkt = some (x, w) ∧
          w.length ≤ cw * (x.length + 1) ^ kw ∧ dependsOnSingleQuery M pkt = true ∧
          z.length = tagTotalLen pkt.length (singleQueryOf M pkt).length := by
      simp only [taggedOneQueryPreCheck] at hpre
      cases hu' : unpadTail z with
      | none => simp [hu'] at hpre
      | some p =>
          rw [hu'] at hpre
          cases hup' : unpackPairProof p with
          | none => simp [hup'] at hpre
          | some xw =>
              rcases xw with ⟨x', w'⟩
              simp [hup'] at hpre
              exact ⟨p, rfl, x', w', hup', hpre.1.1, hpre.1.2, hpre.2⟩
    let q := singleQueryOf M pkt
    have hpkt_eq : pkt = pairPacket x w := unpackPairProof_eq_pair hup
    have hInv : ∀ O₁ O₂ : Word → Bool, PromiseValid O_yes O_no O₁ → PromiseValid O_yes O_no O₂ →
        M.eval O₁ pkt = M.eval O₂ pkt := by
      intro O₁ O₂ hp1 hp2
      rw [hpkt_eq]
      cases hL : L x
      · rw [(hM x).2 hL O₁ hp1 w hlenw, (hM x).2 hL O₂ hp2 w hlenw]
      · obtain ⟨wx, _, hwx⟩ := (hM x).1 hL
        by_cases hww : w = wx
        · subst hww; rw [(hwx O₁ hp1).1, (hwx O₂ hp2).1]
        · rw [(hwx O₁ hp1).2 w hlenw hww, (hwx O₂ hp2).2 w hlenw hww]
    have hprom := lem_6_4_guarded_single_query M hQ O_yes O_no hDisj pkt hInv hdep
    have hOs := hO_spec q
    have hql_le : q.length ≤ z.length := by
      rw [htag]; exact tagTotalLen_ge_l pkt.length q.length
    constructor
    · intro hA
      have hOy : O_yes q = true := by simpa [taggedOneQueryLang, hpre, hu, q] using hA
      obtain ⟨wO, hwO_len, hwO_spec⟩ := hOs.1 hOy
      refine ⟨wO, le_trans hwO_len (Nat.mul_le_mul_left cwO (Nat.pow_le_pow_left
        (by omega) kwO)), ?_, ?_⟩
      · rw [hpA z wO]; simp [hpre, hu, q, hwO_len, hwO_spec.1]
      · intro w' _ hw'_ne
        rw [hpA z w']
        by_cases hw'O : w'.length ≤ cwO * (q.length + 1) ^ kwO
        · simp [hpre, hu, q, hw'O, hwO_spec.2 w' hw'O hw'_ne]
        · simp [hpre, hu, q, hw'O]
    · intro hAn w' _
      have hOn : O_no q = true := by
        have hA' : (taggedOneQueryPreCheck cw kw M z && O_yes q) = false := by
          simpa [taggedOneQueryLang, hu, q] using hAn
        simp [hpre] at hA'
        rcases hprom with hy | hn
        · rw [hy] at hA'; cases hA'
        · exact hn
      rw [hpA z w']
      by_cases hw'O : w'.length ≤ cwO * (q.length + 1) ^ kwO
      · simp [hpre, hu, q, hw'O, hOs.2 hOn w' hw'O]
      · simp [hpre, hu, q, hw'O]
  · have hpf : taggedOneQueryPreCheck cw kw M z = false := Bool.eq_false_iff.mpr hpre
    have hAf : taggedOneQueryLang cw kw M O_yes z = false := by
      simp [taggedOneQueryLang, hpf]
    constructor
    · intro ht; rw [hAf] at ht; cases ht
    · intro _ w' _; rw [hpA z w']; simp [hpf]

private theorem taggedOneQuery_machine (cw kw : Nat) (M : ClockedOracleMachine)
    (hQ : M.cQ = 1 ∧ M.kQ = 0) (O_yes O_no : Word → Bool)
    (hDisj : ∀ q : Word, ¬ (O_yes q = true ∧ O_no q = true)) :
    ∃ M' : ClockedOracleMachine, M'.cQ = 1 ∧ M'.kQ = 0 ∧
      ∀ pkt : Word,
        (∀ O₁ O₂ : Word → Bool, PromiseValid O_yes O_no O₁ → PromiseValid O_yes O_no O₂ →
          M.eval O₁ pkt = M.eval O₂ pkt) →
        (∃ x w, unpackPairProof pkt = some (x, w) ∧ w.length ≤ cw * (x.length + 1) ^ kw) →
        (∃ b : Bool, M.eval O_yes pkt = some b) →
        M'.eval (taggedOneQueryLang cw kw M O_yes) pkt = M.eval O_yes pkt := by
  let N : Nat := 39
  let rIn : Fin N := ⟨12, by omega⟩
  let rAns : Fin N := ⟨13, by omega⟩
  let rQuery : Fin N := ⟨14, by omega⟩
  let rScr : Fin N := ⟨15, by omega⟩
  let rZLen : Fin N := ⟨23, by omega⟩
  let rSL : Fin N := ⟨24, by omega⟩
  let rSL1 : Fin N := ⟨25, by omega⟩
  let rTmp : Fin N := ⟨26, by omega⟩
  let rAnsSave : Fin N := ⟨27, by omega⟩
  let sbQ : StackBlock N 1 :=
    sbSeq1 (sbCopyWord N rAns rAnsSave rScr)
      (sbSeq1 (sbClear N rAns)
        (sbSeq1 (sbBuildQuery M 16)
          (sbSeq1 (sbTagTailZerosLen N rIn rQuery rZLen rSL rSL1 rScr)
            (sbSeq1 (sbClear N rQuery)
              (sbSeq1 (sbPushLenZeros N rZLen rQuery rScr)
                (sbSeq1 (sbClear N rZLen)
                  (sbSeq1 (.push rQuery true)
                    (sbSeq1 (sbCopyWord N rIn rTmp rScr)
                      (sbSeq1 (sbRevInto N rTmp rScr)
                        (sbSeq1 (sbRevInto N rScr rQuery)
                          (sbSeq1 (sbCopyWord N rAnsSave rAns rScr)
                            (sbClear N rAnsSave))))))))))))
  let qFn (pkt _ans : Word) : Word :=
    padExactWidth (tagTotalLen pkt.length (singleQueryOf M pkt).length) pkt
  obtain ⟨Cq, Dq, hBuildQ⟩ := sb_buildQuery M 16
  let cB := M.cL + 2
  let dB := max M.kL 1
  let DqTot := max Dq 3 * dB
  let CqTot := Cq + 200 * cB ^ 3 + 80
  have hqFn_len : ∀ pkt ans : Word, (qFn pkt ans).length ≤ CqTot * (pkt.length + ans.length + 2) ^ DqTot := by
    intro pkt ans
    let m := pkt.length + ans.length + 2
    have hm : 1 ≤ m := by dsimp [m]; omega
    have hcB : 1 ≤ cB := by dsimp [cB]; omega
    let q := singleQueryOf M pkt
    have hq_len : q.length ≤ M.cL * (pkt.length + 1) ^ M.kL := singleQueryOf_length_le M pkt
    have h1 : pkt.length + q.length + 1 ≤ cB * m ^ dB := by
      have hp1 : pkt.length + 1 ≤ m := by dsimp [m]; omega
      have hq2 : q.length ≤ M.cL * m ^ dB := le_trans hq_len
        (Nat.mul_le_mul_left M.cL (le_trans (Nat.pow_le_pow_left hp1 M.kL)
          (Nat.pow_le_pow_right hm (le_max_left M.kL 1))))
      have hm_dB : m ≤ m ^ dB := by simpa using Nat.pow_le_pow_right hm (show 1 ≤ dB by dsimp [dB]; omega)
      dsimp [cB]; rw [Nat.add_mul]; omega
    have hpi : piPair pkt.length q.length ≤ cB ^ 2 * m ^ (2 * dB) := by
      have h2 := Nat.pow_le_pow_left h1 2
      rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm dB 2] at h2
      exact le_trans (piPair_le _ _) h2
    have hD2 : 2 * dB ≤ DqTot := by
      dsimp [DqTot, dB]; exact Nat.mul_le_mul_right _ (by omega)
    have h1_bd : 1 ≤ m ^ DqTot := Nat.one_le_pow _ _ hm
    have hm_bd : m ≤ m ^ DqTot := by
      simpa using Nat.pow_le_pow_right hm (Nat.mul_pos (by omega) (by dsimp [dB]; omega))
    have hcb1 : 1 ≤ cB ^ 3 := Nat.one_le_pow _ _ hcB
    have hpi_bd : piPair pkt.length q.length ≤ cB ^ 3 * m ^ DqTot :=
      le_trans hpi (Nat.mul_le_mul (Nat.pow_le_pow_right hcB (by omega))
        (Nat.pow_le_pow_right hm hD2))
    have hpkt_bd : pkt.length ≤ cB ^ 3 * m ^ DqTot :=
      le_trans (by dsimp [m]; omega) (le_trans hm_bd (Nat.le_mul_of_pos_left _ hcb1))
    have hpad : (qFn pkt ans).length = tagTotalLen pkt.length q.length :=
      padExactWidth_length (by dsimp [tagTotalLen]; omega)
    rw [hpad]
    have hq_t : tagTotalLen pkt.length q.length ≤ CqTot * m ^ DqTot := by
      dsimp [tagTotalLen, CqTot]
      have h1c : 1 ≤ cB ^ 3 * m ^ DqTot := Nat.mul_pos hcb1 h1_bd
      simp only [Nat.add_mul, Nat.mul_assoc]
      omega
    exact hq_t
  have hQ_sb : ∀ st : SBState N,
      (∀ r : Fin N, r.val < 12 → st r = []) →
      (∀ r : Fin N, 14 ≤ r.val → st r = []) →
      SB sbQ st 0 (sbUpd st ⟨14, by omega⟩ (qFn (st ⟨12, by omega⟩) (st ⟨13, by omega⟩)))
        (CqTot * ((st ⟨12, by omega⟩).length + (st ⟨13, by omega⟩).length + 2) ^ DqTot) := by
    intro st h0 h14
    let pkt := st rIn
    let ans := st rAns
    let m := pkt.length + ans.length + 2
    have hm : 1 ≤ m := by dsimp [m]; omega
    have hcB : 1 ≤ cB := by dsimp [cB]; omega
    have h1_bd : 1 ≤ m ^ DqTot := Nat.one_le_pow _ _ hm
    have hm_bd : m ≤ m ^ DqTot := by
      simpa using Nat.pow_le_pow_right hm (Nat.mul_pos (by omega) (by dsimp [dB]; omega))
    have hcb1 : 1 ≤ cB ^ 3 := Nat.one_le_pow _ _ hcB
    have e0 := sb_copyWord (src := rAns) (dst := rAnsSave) (scr := rScr)
      (mkFin_ne'' (show 13 ≠ 27 by omega)) (mkFin_ne'' (show 13 ≠ 15 by omega))
      (mkFin_ne'' (show 27 ≠ 15 by omega)) st (h14 rScr (by dsimp [rScr]; omega))
    let st0 := sbUpd st rAnsSave ans
    have he0 : sbUpd st rAnsSave (st rAns ++ st rAnsSave) = st0 := by
      rw [h14 rAnsSave (by dsimp [rAnsSave]; omega), List.append_nil]
    rw [he0] at e0
    have e1 := sb_clear rAns st0
    let st1 := sbUpd st0 rAns []
    have e2 := hBuildQ st1 [] (by dsimp [st1, rAns]; exact sbUpd_self _ _ _)
      (fun r hr => by
        dsimp only [st1, st0]
        rw [sbUpd_ne _ (mkFin_ne'' (show r.val ≠ 13 by omega)),
          sbUpd_ne _ (mkFin_ne'' (show r.val ≠ 27 by omega))]
        exact h0 r hr)
      (by dsimp only [st1, st0]
          rw [sbUpd_ne _ (mkFin_ne'' (show 14 ≠ 13 by omega)),
            sbUpd_ne _ (mkFin_ne'' (show 14 ≠ 27 by omega))]; exact h14 _ (by simp))
      (by dsimp only [st1, st0]
          rw [sbUpd_ne _ (mkFin_ne'' (show 15 ≠ 13 by omega)),
            sbUpd_ne _ (mkFin_ne'' (show 15 ≠ 27 by omega))]; exact h14 _ (by simp))
      (by dsimp only [st1, st0]
          rw [sbUpd_ne _ (mkFin_ne'' (show 17 ≠ 13 by omega)),
            sbUpd_ne _ (mkFin_ne'' (show 17 ≠ 27 by omega))]; exact h14 _ (by simp))
      (by dsimp only [st1, st0]
          rw [sbUpd_ne _ (mkFin_ne'' (show 18 ≠ 13 by omega)),
            sbUpd_ne _ (mkFin_ne'' (show 18 ≠ 27 by omega))]; exact h14 _ (by simp))
      (by dsimp only [st1, st0]
          rw [sbUpd_ne _ (mkFin_ne'' (show 19 ≠ 13 by omega)),
            sbUpd_ne _ (mkFin_ne'' (show 19 ≠ 27 by omega))]; exact h14 _ (by simp))
      (by dsimp only [st1, st0]
          rw [sbUpd_ne _ (mkFin_ne'' (show 20 ≠ 13 by omega)),
            sbUpd_ne _ (mkFin_ne'' (show 20 ≠ 27 by omega))]; exact h14 _ (by simp))
      (by dsimp only [st1, st0]
          rw [sbUpd_ne _ (mkFin_ne'' (show 21 ≠ 13 by omega)),
            sbUpd_ne _ (mkFin_ne'' (show 21 ≠ 27 by omega))]; exact h14 _ (by simp))
    have hst1_in : st1 ⟨12, by omega⟩ = pkt := by
      dsimp only [st1, st0, pkt]
      rw [sbUpd_ne _ (mkFin_ne'' (show 12 ≠ 13 by omega)),
        sbUpd_ne _ (mkFin_ne'' (show 12 ≠ 27 by omega))]
    rw [hst1_in] at e2
    let q := singleQueryOf M pkt
    let st2 := sbUpd st1 ⟨14, by omega⟩ q
    have hst2_clr : ∀ r : Fin N, r ≠ rIn → r ≠ rQuery → r ≠ rAnsSave → st2 r = [] := fun r hr1 hr2 hrS => by
      dsimp only [st2, st1, st0]
      rw [sbUpd_ne _ hr2]
      by_cases h13 : r = rAns
      · subst h13; simp [sbUpd]
      · rw [sbUpd_ne _ h13, sbUpd_ne _ hrS]
        by_cases hlt : r.val < 12
        · exact h0 r hlt
        · exact h14 r (by
            have h12 : r.val ≠ 12 := fun h => hr1 (Fin.ext h)
            have h13' : r.val ≠ 13 := fun h => h13 (Fin.ext h)
            omega)
    have e3 := sb_tagTailZerosLen (k := N) (rS := rIn) (rL := rQuery) (rOut := rZLen)
      (rSL := rSL) (rSL1 := rSL1) (rScr := rScr)
      (show ([12, 14, 23, 24, 25, 15] : List Nat).Nodup by decide) st2
      (hst2_clr rZLen (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega)))
      (hst2_clr rSL (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega)))
      (hst2_clr rSL1 (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega)))
      (hst2_clr rScr (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega)))
    have hst2_in : st2 rIn = pkt := by
      dsimp only [st2]; rw [sbUpd_ne _ (mkFin_ne'' (show 12 ≠ 14 by omega))]; exact hst1_in
    have hst2_q : st2 rQuery = q := by simp [st2, rQuery]
    rw [hst2_in, hst2_q] at e3
    let zLen := pkt.length + 4 * piPair pkt.length q.length
    let st3 := sbUpd st2 rZLen (List.replicate zLen true)
    have e4 := sb_clear rQuery st3
    let st4 := sbUpd st3 rQuery []
    have e5 := sb_pushLenZeros (k := N) (src := rZLen) (dst := rQuery) (scr := rScr)
      (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega)) st4
      (by dsimp only [st4, st3]
          rw [sbUpd_ne _ (mkFin_ne'' (by omega)), sbUpd_ne _ (mkFin_ne'' (by omega))]
          exact hst2_clr rScr (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega)))
    have hst4_zl : st4 rZLen = List.replicate zLen true := by
      dsimp only [st4, st3]; rw [sbUpd_ne _ (mkFin_ne'' (show 23 ≠ 14 by omega)), sbUpd_self]
    have hst4_q : st4 rQuery = [] := by simp [st4]
    let st5 := sbUpd st4 rQuery (List.replicate zLen false)
    have he5 : sbUpd st4 rQuery (List.replicate (st4 rZLen).length false ++ st4 rQuery) = st5 := by
      rw [hst4_zl, hst4_q, List.length_replicate, List.append_nil]
    rw [he5] at e5
    have e6 := sb_clear rZLen st5
    let st6 := sbUpd st5 rZLen []
    have e7 := sb_push rQuery true st6
    have hst6_q : st6 rQuery = List.replicate zLen false := by
      dsimp only [st6, st5]; rw [sbUpd_ne _ (mkFin_ne'' (show 14 ≠ 23 by omega)), sbUpd_self]
    let st7 := sbUpd st6 rQuery (true :: List.replicate zLen false)
    have he7 : sbUpd st6 rQuery (true :: st6 rQuery) = st7 := by rw [hst6_q]
    rw [he7] at e7
    have e8 := sb_copyWord (src := rIn) (dst := rTmp) (scr := rScr)
      (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega)) st7
      (by dsimp only [st7, st6, st5, st4, st3]
          rw [sbUpd_ne _ (mkFin_ne'' (by omega)), sbUpd_ne _ (mkFin_ne'' (by omega)),
            sbUpd_ne _ (mkFin_ne'' (by omega)), sbUpd_ne _ (mkFin_ne'' (by omega)),
            sbUpd_ne _ (mkFin_ne'' (by omega))]
          exact hst2_clr rScr (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega)))
    have hst7_in : st7 rIn = pkt := by
      dsimp only [st7, st6, st5, st4, st3]
      rw [sbUpd_ne _ (mkFin_ne'' (show 12 ≠ 14 by omega)),
        sbUpd_ne _ (mkFin_ne'' (show 12 ≠ 23 by omega)),
        sbUpd_ne _ (mkFin_ne'' (show 12 ≠ 14 by omega)),
        sbUpd_ne _ (mkFin_ne'' (show 12 ≠ 14 by omega)),
        sbUpd_ne _ (mkFin_ne'' (show 12 ≠ 23 by omega))]
      exact hst2_in
    have hst7_tmp : st7 rTmp = [] := by
      dsimp only [st7, st6, st5, st4, st3]
      rw [sbUpd_ne _ (mkFin_ne'' (show 26 ≠ 14 by omega)),
        sbUpd_ne _ (mkFin_ne'' (show 26 ≠ 23 by omega)),
        sbUpd_ne _ (mkFin_ne'' (show 26 ≠ 14 by omega)),
        sbUpd_ne _ (mkFin_ne'' (show 26 ≠ 14 by omega)),
        sbUpd_ne _ (mkFin_ne'' (show 26 ≠ 23 by omega))]
      exact hst2_clr rTmp (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega))
    let st8 := sbUpd st7 rTmp pkt
    have he8 : sbUpd st7 rTmp (st7 rIn ++ st7 rTmp) = st8 := by
      rw [hst7_in, hst7_tmp, List.append_nil]
    rw [he8] at e8
    have e9 := sb_revInto (src := rTmp) (dst := rScr)
      (mkFin_ne'' (show 26 ≠ 15 by omega)) st8
    have hst8_tmp : st8 rTmp = pkt := by simp [st8]
    have hst8_scr : st8 rScr = [] := by
      dsimp only [st8, st7, st6, st5, st4, st3]
      rw [sbUpd_ne _ (mkFin_ne'' (by omega)), sbUpd_ne _ (mkFin_ne'' (by omega)),
        sbUpd_ne _ (mkFin_ne'' (by omega)), sbUpd_ne _ (mkFin_ne'' (by omega)),
        sbUpd_ne _ (mkFin_ne'' (by omega)), sbUpd_ne _ (mkFin_ne'' (by omega))]
      exact hst2_clr rScr (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega))
    let st9 := sbUpd (sbUpd st8 rTmp []) rScr pkt.reverse
    have he9 : sbUpd (sbUpd st8 rTmp []) rScr ((st8 rTmp).reverse ++ st8 rScr) = st9 := by
      rw [hst8_tmp, hst8_scr, List.append_nil]
    rw [he9] at e9
    have e10 := sb_revInto (src := rScr) (dst := rQuery)
      (mkFin_ne'' (show 15 ≠ 14 by omega)) st9
    have hst9_scr : st9 rScr = pkt.reverse := by simp [st9]
    have hst9_q : st9 rQuery = true :: List.replicate zLen false := by
      dsimp only [st9, st8, st7]
      rw [sbUpd_ne _ (mkFin_ne'' (show 14 ≠ 15 by omega)),
        sbUpd_ne _ (mkFin_ne'' (show 14 ≠ 26 by omega)),
        sbUpd_ne _ (mkFin_ne'' (show 14 ≠ 26 by omega)), sbUpd_self]
    let st10 := sbUpd (sbUpd st9 rScr []) rQuery (pkt ++ true :: List.replicate zLen false)
    have he10 : sbUpd (sbUpd st9 rScr []) rQuery ((st9 rScr).reverse ++ st9 rQuery) = st10 := by
      rw [hst9_scr, hst9_q, List.reverse_reverse]
    rw [he10] at e10
    have e11 := sb_copyWord (src := rAnsSave) (dst := rAns) (scr := rScr)
      (mkFin_ne'' (show 27 ≠ 13 by omega)) (mkFin_ne'' (show 27 ≠ 15 by omega))
      (mkFin_ne'' (show 13 ≠ 15 by omega)) st10
      (by dsimp only [st10]
          rw [sbUpd_ne _ (mkFin_ne'' (show 15 ≠ 14 by omega)), sbUpd_self])
    have hst10_as : st10 rAnsSave = ans := by
      dsimp only [st10, st9, st8, st7, st6, st5, st4, st3]
      rw [sbUpd_ne _ (mkFin_ne'' (by omega)), sbUpd_ne _ (mkFin_ne'' (by omega)),
        sbUpd_ne _ (mkFin_ne'' (by omega)), sbUpd_ne _ (mkFin_ne'' (by omega)),
        sbUpd_ne _ (mkFin_ne'' (by omega)), sbUpd_ne _ (mkFin_ne'' (by omega)),
        sbUpd_ne _ (mkFin_ne'' (by omega)), sbUpd_ne _ (mkFin_ne'' (by omega)),
        sbUpd_ne _ (mkFin_ne'' (by omega)), sbUpd_ne _ (mkFin_ne'' (by omega))]
      dsimp only [st2, st1]
      rw [sbUpd_ne _ (mkFin_ne'' (by omega)), sbUpd_ne _ (mkFin_ne'' (by omega))]
      dsimp only [st0]; exact sbUpd_self _ _ _
    have hst10_ans : st10 rAns = [] := by
      dsimp only [st10, st9, st8, st7, st6, st5, st4, st3]
      rw [sbUpd_ne _ (mkFin_ne'' (by omega)), sbUpd_ne _ (mkFin_ne'' (by omega)),
        sbUpd_ne _ (mkFin_ne'' (by omega)), sbUpd_ne _ (mkFin_ne'' (by omega)),
        sbUpd_ne _ (mkFin_ne'' (by omega)), sbUpd_ne _ (mkFin_ne'' (by omega)),
        sbUpd_ne _ (mkFin_ne'' (by omega)), sbUpd_ne _ (mkFin_ne'' (by omega)),
        sbUpd_ne _ (mkFin_ne'' (by omega)), sbUpd_ne _ (mkFin_ne'' (by omega))]
      dsimp only [st2]; rw [sbUpd_ne _ (mkFin_ne'' (show 13 ≠ 14 by omega))]
      dsimp only [st1]; exact sbUpd_self _ _ _
    let st11 := sbUpd st10 rAns ans
    have he11 : sbUpd st10 rAns (st10 rAnsSave ++ st10 rAns) = st11 := by
      rw [hst10_as, hst10_ans, List.append_nil]
    rw [he11] at e11
    have e12 := sb_clear rAnsSave st11
    have he12 : sbUpd st11 rAnsSave [] = sbUpd st ⟨14, by omega⟩ (qFn pkt ans) := by
      have hqf : pkt ++ true :: List.replicate zLen false = qFn pkt ans := by
        dsimp only [qFn, padExactWidth]
        rw [show zLen = tagTotalLen pkt.length (singleQueryOf M pkt).length - pkt.length - 1 by
          dsimp [tagTotalLen, zLen, q]; omega]
        simp [List.append_assoc]
      funext r
      by_cases hrS : r = rAnsSave
      · subst hrS; rw [sbUpd_self, sbUpd_ne _ (mkFin_ne'' (show 27 ≠ 14 by omega))]
        exact (h14 rAnsSave (by dsimp [rAnsSave]; omega)).symm
      · rw [sbUpd_ne _ hrS]
        by_cases hr13 : r = rAns
        · subst hr13; dsimp only [st11]
          rw [sbUpd_self, sbUpd_ne _ (mkFin_ne'' (show 13 ≠ 14 by omega))]
        · dsimp only [st11]; rw [sbUpd_ne _ hr13]
          by_cases hr14 : r = rQuery
          · subst hr14; dsimp only [st10]
            rw [sbUpd_self, sbUpd_self, hqf]
          · rw [sbUpd_ne _ hr14]
            dsimp only [st10]; rw [sbUpd_ne _ hr14]
            by_cases hr15 : r = rScr
            · subst hr15; rw [sbUpd_self]
              exact (h14 rScr (by dsimp [rScr]; omega)).symm
            · rw [sbUpd_ne _ hr15]
              dsimp only [st9, st8]; rw [sbUpd_ne _ hr15]
              by_cases hr26 : r = rTmp
              · subst hr26; rw [sbUpd_self]
                exact (h14 rTmp (by dsimp [rTmp]; omega)).symm
              · rw [sbUpd_ne _ hr26, sbUpd_ne _ hr26]
                dsimp only [st7, st6, st5, st4, st3]; rw [sbUpd_ne _ hr14]
                by_cases hr23 : r = rZLen
                · subst hr23; rw [sbUpd_self]
                  exact (h14 rZLen (by dsimp [rZLen]; omega)).symm
                · rw [sbUpd_ne _ hr23, sbUpd_ne _ hr14, sbUpd_ne _ hr14, sbUpd_ne _ hr23]
                  dsimp only [st2, st1, st0]
                  rw [sbUpd_ne _ hr14, sbUpd_ne _ hr13, sbUpd_ne _ hrS]
    rw [he12] at e12
    have hst11_as : (st11 rAnsSave).length = ans.length := by
      dsimp only [st11]; rw [sbUpd_ne _ (mkFin_ne'' (show 27 ≠ 13 by omega)), hst10_as]
    have hq_len : q.length ≤ M.cL * (pkt.length + 1) ^ M.kL := singleQueryOf_length_le M pkt
    have hq_poly : q.length ≤ M.cL * m ^ dB := le_trans hq_len
      (Nat.mul_le_mul_left M.cL (le_trans (Nat.pow_le_pow_left (by dsimp [m]; omega) M.kL)
        (Nat.pow_le_pow_right hm (le_max_left M.kL 1))))
    have htag_m : pkt.length + q.length + 2 ≤ cB * m ^ dB := by
      have hm_dB : m ≤ m ^ dB := by simpa using Nat.pow_le_pow_right hm (show 1 ≤ dB by dsimp [dB]; omega)
      have h2m : 2 ≤ m := by dsimp [m]; omega
      dsimp [cB]; rw [Nat.add_mul]; omega
    have hpi : piPair pkt.length q.length ≤ cB ^ 3 * m ^ DqTot := by
      have h2 := Nat.pow_le_pow_left (show pkt.length + q.length + 1 ≤ cB * m ^ dB by omega) 2
      rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm dB 2] at h2
      have hD2 : 2 * dB ≤ DqTot := by dsimp [DqTot, dB]; exact Nat.mul_le_mul_right _ (by omega)
      exact le_trans (piPair_le _ _) (le_trans h2 (Nat.mul_le_mul (Nat.pow_le_pow_right hcB (by omega))
        (Nat.pow_le_pow_right hm hD2)))
    have hq_bd : Cq * (pkt.length + ([] : Word).length + 2) ^ Dq ≤ Cq * m ^ DqTot :=
      Nat.mul_le_mul_left Cq (le_trans (Nat.pow_le_pow_left (by simp [m]) Dq)
        (Nat.pow_le_pow_right hm (le_trans (le_max_left Dq 3)
          (Nat.le_mul_of_pos_right _ (by dsimp [dB]; omega)))))
    have htag_bd : 120 * (pkt.length + q.length + 2) ^ 3 ≤ 120 * (cB ^ 3 * m ^ DqTot) := by
      have hs := poly_scale_pow (C := 120) (D := 3) htag_m
      have hd : 3 * dB ≤ DqTot := by dsimp [DqTot, dB]; exact Nat.mul_le_mul_right _ (by omega)
      rw [Nat.mul_assoc] at hs
      exact le_trans hs (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hm hd)))
    have h1c : 1 ≤ cB ^ 3 * m ^ DqTot := Nat.mul_pos hcb1 h1_bd
    have hCeq : CqTot * m ^ DqTot = Cq * m ^ DqTot + 200 * (cB ^ 3 * m ^ DqTot) + 80 * m ^ DqTot := by
      dsimp [CqTot]; ring
    have hst0_ans : (st0 rAns).length = ans.length := by
      dsimp only [st0]; rw [sbUpd_ne _ (mkFin_ne'' (show 13 ≠ 27 by omega))]
    have hst3_q : (st3 rQuery).length = q.length := by
      dsimp only [st3]; rw [sbUpd_ne _ (mkFin_ne'' (show 14 ≠ 23 by omega)), hst2_q]
    have hst5_zl : (st5 rZLen).length = zLen := by
      dsimp only [st5]; rw [sbUpd_ne _ (mkFin_ne'' (show 23 ≠ 14 by omega)), hst4_zl, List.length_replicate]
    have hcomb := sb_seq1 e0 (sb_seq1 e1 (sb_seq1 e2 (sb_seq1 e3 (sb_seq1 e4
      (sb_seq1 e5 (sb_seq1 e6 (sb_seq1 e7 (sb_seq1 e8 (sb_seq1 e9 (sb_seq1 e10
        (sb_seq1 e11 e12)))))))))))
    refine sb_weaken (by simpa [sbQ] using hcomb) ?_
    change _ ≤ CqTot * m ^ DqTot
    rw [hCeq, hst0_ans, hst3_q, hst4_zl, hst5_zl, hst7_in, hst8_tmp, hst9_scr, hst10_as, hst11_as]
    simp only [List.length_replicate, List.length_reverse]
    simp only [List.length_nil, Nat.add_zero] at hq_bd
    have hst_ans : (st rAns).length = ans.length := rfl
    rw [hst_ans]
    have hpkt_m : pkt.length ≤ m := by dsimp [m]; omega
    have hans_m : ans.length ≤ m := by dsimp [m]; omega
    have hqm : q.length ≤ cB ^ 3 * m ^ DqTot := by
      have hqm1 : q.length ≤ cB * m ^ dB := by dsimp [cB]; rw [Nat.add_mul]; omega
      have hcb13 : cB ≤ cB ^ 3 := by simpa using Nat.pow_le_pow_right hcB (show 1 ≤ 3 by omega)
      exact le_trans hqm1 (Nat.mul_le_mul hcb13 (Nat.pow_le_pow_right hm (by
        dsimp [DqTot, dB]; exact Nat.le_mul_of_pos_left _ (by omega))))
    have hzlen_bd : zLen ≤ 5 * (cB ^ 3 * m ^ DqTot) := by
      dsimp [zLen]
      have hpm : pkt.length ≤ cB ^ 3 * m ^ DqTot :=
        le_trans hpkt_m (le_trans hm_bd (Nat.le_mul_of_pos_left _ hcb1))
      omega
    omega
  obtain ⟨p_qcont', p_qbit', cq', kq', hqb_spec⟩ :=
    compileQueryBuilder 23 CqTot DqTot sbQ qFn hqFn_len hQ_sb
  obtain ⟨p_dep, ct_d, kt_d, hdep_spec⟩ := dependsOnSingleQuery_inBM_P M
  let rPkt : Fin 18 := ⟨12, by omega⟩
  let rAns2 : Fin 18 := ⟨13, by omega⟩
  let rArg2 : Fin 18 := ⟨14, by omega⟩
  let rScr2 : Fin 18 := ⟨15, by omega⟩
  let rTmp2 : Fin 18 := ⟨16, by omega⟩
  let decBody : StackBlock 18 2 :=
    sbSeq1 (sbCopyWord 18 rPkt rArg2 rScr2)
      (sbSeq3 (sbRunClockedBM p_dep ct_d kt_d 6 rArg2)
        (sbSeq1 (sbClear 18 rArg2)
          (sbSeq1 (sbPackPair 18 rPkt rAns2 rArg2 rScr2)
            (sbSeq3 (sbRunClockedBM M.p_dec M.cd M.kd 6 rArg2) (sbRet 1) (sbRet 0) (sbRet 0))))
        (sbSeq1 (sbClear 18 rArg2)
          (sbSeq1 (sbClear 18 rAns2)
            (sbSeq1 (.push rAns2 false)
              (sbSeq1 (sbPackPair 18 rPkt rAns2 rArg2 rScr2)
                (sbSeq3 (sbRunClockedBM M.p_dec M.cd M.kd 6 rArg2) (sbRet 1) (sbRet 0) (sbRet 0))))))
        (sbRet 0))
  let decFn (pkt ans : Word) : Bool :=
    if dependsOnSingleQuery M pkt then
      decide (BinaryMachine.evaluate M.p_dec (pairPacket pkt ans)
        (bmClock M.cd M.kd (pairPacket pkt ans)) = some true)
    else
      decide (BinaryMachine.evaluate M.p_dec (pairPacket pkt [false])
        (bmClock M.cd M.kd (pairPacket pkt [false])) = some true)
  obtain ⟨Cp, Dp, hDepBM⟩ := sb_runClockedBM_poly p_dep ct_d kt_d 6 rArg2 (by dsimp [rArg2]; omega)
  obtain ⟨Cd, Dd, hDecBM⟩ := sb_runClockedBM_poly M.p_dec M.cd M.kd 6 rArg2 (by dsimp [rArg2]; omega)
  let Ddec := max (max Dp Dd) 1
  let Cdec := Cp + Cd * 2 ^ Dd + 80
  have hdec_sb : ∀ pkt ans : Word, ∃ st',
      SB decBody (fun i : Fin 18 => if i.val = 12 then pkt else if i.val = 13 then ans else [])
        (if decFn pkt ans then 1 else 0) st' (Cdec * (pkt.length + ans.length + 2) ^ Ddec) := by
    intro pkt ans
    let m := pkt.length + ans.length + 2
    have hm : 1 ≤ m := by dsimp [m]; omega
    have hm_bd : m ≤ m ^ Ddec := by
      simpa using Nat.pow_le_pow_right hm (show 1 ≤ Ddec by dsimp [Ddec]; omega)
    have h1_bd : 1 ≤ m ^ Ddec := Nat.one_le_pow _ _ hm
    have hp_m : pkt.length ≤ m := by dsimp [m]; omega
    have ha_m : ans.length ≤ m := by dsimp [m]; omega
    let st0 : SBState 18 := fun i => if i.val = 12 then pkt else if i.val = 13 then ans else []
    have e1 := sb_copyWord (src := rPkt) (dst := rArg2) (scr := rScr2)
      (mkFin_ne'' (show 12 ≠ 14 by omega)) (mkFin_ne'' (show 12 ≠ 15 by omega))
      (mkFin_ne'' (show 14 ≠ 15 by omega)) st0 rfl
    let st1 := sbUpd st0 rArg2 pkt
    have he1 : sbUpd st0 rArg2 (st0 rPkt ++ st0 rArg2) = st1 := by simp [st1, st0, rPkt, rArg2]
    rw [he1] at e1
    have hst1_0 : ∀ r : Fin 18, r.val < 12 → st1 r = [] := fun r hr => by
      dsimp only [st1, st0]; rw [sbUpd_ne _ (mkFin_ne'' (by omega))]
      simp [show r.val ≠ 12 by omega, show r.val ≠ 13 by omega]
    have e2 := hDepBM st1 hst1_0
    have hst1_arg : st1 rArg2 = pkt := by simp [st1]
    rw [hst1_arg, hdep_spec pkt] at e2
    have e3 := sb_clear rArg2 st1
    let st2 := sbUpd st1 rArg2 []
    have hst2_pkt : st2 rPkt = pkt := by
      dsimp only [st2, st1, st0]; rw [sbUpd_ne _ (mkFin_ne'' (show 12 ≠ 14 by omega)),
        sbUpd_ne _ (mkFin_ne'' (show 12 ≠ 14 by omega))]; rfl
    have hst2_ans : st2 rAns2 = ans := by
      dsimp only [st2, st1, st0]; rw [sbUpd_ne _ (mkFin_ne'' (show 13 ≠ 14 by omega)),
        sbUpd_ne _ (mkFin_ne'' (show 13 ≠ 14 by omega))]; rfl
    have hst2_arg : st2 rArg2 = [] := by simp [st2]
    have hst2_scr : st2 rScr2 = [] := by
      dsimp only [st2, st1, st0]; rw [sbUpd_ne _ (mkFin_ne'' (show 15 ≠ 14 by omega)),
        sbUpd_ne _ (mkFin_ne'' (show 15 ≠ 14 by omega))]; rfl
    have hst0_pkt : st0 rPkt = pkt := rfl
    have hCp_bd : Cp * (pkt.length + 2) ^ Dp ≤ Cp * m ^ Ddec :=
      Nat.mul_le_mul_left Cp (le_trans (Nat.pow_le_pow_left (by dsimp [m]; omega) Dp)
        (Nat.pow_le_pow_right hm (le_trans (le_max_left _ _) (le_max_left _ 1))))
    have hCeq : Cdec * m ^ Ddec = Cp * m ^ Ddec + Cd * 2 ^ Dd * m ^ Ddec + 80 * m ^ Ddec := by
      dsimp [Cdec]; ring
    cases hdep : dependsOnSingleQuery M pkt with
    | true =>
        rw [hdep] at e2
        have e4 := sb_packPair (k := 18) (u := rPkt) (r_v := rAns2) (out := rArg2) (scr := rScr2)
          (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega))
          (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega)) st2 hst2_scr
        let pp := pairPacket pkt ans
        let st3 := sbUpd st2 rArg2 pp
        have he4 : sbUpd st2 rArg2 (pairProof (st2 rPkt) (st2 rAns2) ++ st2 rArg2) = st3 := by
          rw [hst2_pkt, hst2_ans, hst2_arg, List.append_nil]
        rw [he4] at e4
        have hst3_0 : ∀ r : Fin 18, r.val < 12 → st3 r = [] := fun r hr => by
          dsimp only [st3]; rw [sbUpd_ne _ (mkFin_ne'' (by omega))]
          dsimp only [st2, st1, st0]; rw [sbUpd_ne _ (mkFin_ne'' (by omega)), sbUpd_ne _ (mkFin_ne'' (by omega))]
          simp [show r.val ≠ 12 by omega, show r.val ≠ 13 by omega]
        have e5 := hDecBM st3 hst3_0
        have hst3_arg : st3 rArg2 = pp := by simp [st3]
        rw [hst3_arg] at e5
        have hpp_len : pp.length + 2 ≤ 2 * m := by dsimp [pp, m]; rw [pairPacket_length]; omega
        have hCd_bd : Cd * (pp.length + 2) ^ Dd ≤ Cd * 2 ^ Dd * m ^ Ddec := by
          have p1 := Nat.pow_le_pow_left hpp_len Dd
          rw [Nat.mul_pow] at p1
          have hDd : Dd ≤ Ddec := by dsimp [Ddec]; omega
          have p2 := Nat.pow_le_pow_right hm hDd
          simpa [Nat.mul_assoc] using Nat.mul_le_mul_left Cd (le_trans p1 (Nat.mul_le_mul_left _ p2))
        cases hev : BinaryMachine.evaluate M.p_dec pp (bmClock M.cd M.kd pp) with
        | none =>
            rw [hev] at e5
            have hfn : decFn pkt ans = false := by simp [decFn, hdep, pp, hev]
            rw [hfn]
            exact ⟨_, sb_weaken (sb_seq1 e1 (sb_seq3_0 e2 (sb_seq1 e3 (sb_seq1 e4
              (sb_seq3_2 e5 (sb_ret (0 : Fin 2) st3))))))
              (by change _ ≤ Cdec * m ^ Ddec
                  rw [hCeq, hst0_pkt, hst1_arg, hst2_pkt, hst2_ans]; omega)⟩
        | some b =>
            cases b
            · rw [hev] at e5
              have hfn : decFn pkt ans = false := by simp [decFn, hdep, pp, hev]
              rw [hfn]
              exact ⟨_, sb_weaken (sb_seq1 e1 (sb_seq3_0 e2 (sb_seq1 e3 (sb_seq1 e4
                (sb_seq3_1 e5 (sb_ret (0 : Fin 2) st3))))))
                (by change _ ≤ Cdec * m ^ Ddec
                    rw [hCeq, hst0_pkt, hst1_arg, hst2_pkt, hst2_ans]; omega)⟩
            · rw [hev] at e5
              have hfn : decFn pkt ans = true := by simp [decFn, hdep, pp, hev]
              rw [hfn]
              exact ⟨_, sb_weaken (sb_seq1 e1 (sb_seq3_0 e2 (sb_seq1 e3 (sb_seq1 e4
                (sb_seq3_0 e5 (sb_ret (1 : Fin 2) st3))))))
                (by change _ ≤ Cdec * m ^ Ddec
                    rw [hCeq, hst0_pkt, hst1_arg, hst2_pkt, hst2_ans]; omega)⟩
    | false =>
        rw [hdep] at e2
        have e4 := sb_clear rAns2 st2
        let st3 := sbUpd st2 rAns2 []
        have e5 := sb_push rAns2 false st3
        let st4 := sbUpd st3 rAns2 [false]
        have he5 : sbUpd st3 rAns2 (false :: st3 rAns2) = st4 := by simp [st4, st3]
        rw [he5] at e5
        have e6 := sb_packPair (k := 18) (u := rPkt) (r_v := rAns2) (out := rArg2) (scr := rScr2)
          (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega))
          (mkFin_ne'' (by omega)) (mkFin_ne'' (by omega)) st4
          (by dsimp only [st4, st3]; rw [sbUpd_ne _ (mkFin_ne'' (by omega)), sbUpd_ne _ (mkFin_ne'' (by omega))]
              exact hst2_scr)
        let pf := pairPacket pkt [false]
        let st5 := sbUpd st4 rArg2 pf
        have hst4_pkt : st4 rPkt = pkt := by
          dsimp only [st4, st3]; rw [sbUpd_ne _ (mkFin_ne'' (by omega)), sbUpd_ne _ (mkFin_ne'' (by omega))]
          exact hst2_pkt
        have hst4_ans : st4 rAns2 = [false] := by simp [st4]
        have hst4_arg : st4 rArg2 = [] := by
          dsimp only [st4, st3]; rw [sbUpd_ne _ (mkFin_ne'' (by omega)), sbUpd_ne _ (mkFin_ne'' (by omega))]
          exact hst2_arg
        have he6 : sbUpd st4 rArg2 (pairProof (st4 rPkt) (st4 rAns2) ++ st4 rArg2) = st5 := by
          rw [hst4_pkt, hst4_ans, hst4_arg, List.append_nil]
        rw [he6] at e6
        have hst5_0 : ∀ r : Fin 18, r.val < 12 → st5 r = [] := fun r hr => by
          dsimp only [st5, st4, st3, st2, st1, st0]
          rw [sbUpd_ne _ (mkFin_ne'' (by omega)), sbUpd_ne _ (mkFin_ne'' (by omega)),
            sbUpd_ne _ (mkFin_ne'' (by omega)), sbUpd_ne _ (mkFin_ne'' (by omega)),
            sbUpd_ne _ (mkFin_ne'' (by omega))]
          simp [show r.val ≠ 12 by omega, show r.val ≠ 13 by omega]
        have e7 := hDecBM st5 hst5_0
        have hst5_arg : st5 rArg2 = pf := by simp [st5]
        rw [hst5_arg] at e7
        have hpf_len : pf.length + 2 ≤ 2 * m := by
          dsimp [pf, m]; rw [pairPacket_length]; simp; omega
        have hCd_bd : Cd * (pf.length + 2) ^ Dd ≤ Cd * 2 ^ Dd * m ^ Ddec := by
          have p1 := Nat.pow_le_pow_left hpf_len Dd
          rw [Nat.mul_pow] at p1
          have hDd : Dd ≤ Ddec := by dsimp [Ddec]; omega
          have p2 := Nat.pow_le_pow_right hm hDd
          simpa [Nat.mul_assoc] using Nat.mul_le_mul_left Cd (le_trans p1 (Nat.mul_le_mul_left _ p2))
        cases hev : BinaryMachine.evaluate M.p_dec pf (bmClock M.cd M.kd pf) with
        | none =>
            rw [hev] at e7
            have hfn : decFn pkt ans = false := by simp [decFn, hdep, pf, hev]
            rw [hfn]
            exact ⟨_, sb_weaken (sb_seq1 e1 (sb_seq3_1 e2 (sb_seq1 e3 (sb_seq1 e4
              (sb_seq1 e5 (sb_seq1 e6 (sb_seq3_2 e7 (sb_ret (0 : Fin 2) st5))))))))
              (by change _ ≤ Cdec * m ^ Ddec
                  rw [hCeq, hst0_pkt, hst1_arg, hst2_ans, hst4_pkt, hst4_ans]
                  simp only [List.length_cons, List.length_nil]
                  omega)⟩
        | some b =>
            cases b
            · rw [hev] at e7
              have hfn : decFn pkt ans = false := by simp [decFn, hdep, pf, hev]
              rw [hfn]
              exact ⟨_, sb_weaken (sb_seq1 e1 (sb_seq3_1 e2 (sb_seq1 e3 (sb_seq1 e4
                (sb_seq1 e5 (sb_seq1 e6 (sb_seq3_1 e7 (sb_ret (0 : Fin 2) st5))))))))
                (by change _ ≤ Cdec * m ^ Ddec
                    rw [hCeq, hst0_pkt, hst1_arg, hst2_ans, hst4_pkt, hst4_ans]
                    simp only [List.length_cons, List.length_nil]
                    omega)⟩
            · rw [hev] at e7
              have hfn : decFn pkt ans = true := by simp [decFn, hdep, pf, hev]
              rw [hfn]
              exact ⟨_, sb_weaken (sb_seq1 e1 (sb_seq3_1 e2 (sb_seq1 e3 (sb_seq1 e4
                (sb_seq1 e5 (sb_seq1 e6 (sb_seq3_0 e7 (sb_ret (1 : Fin 2) st5))))))))
                (by change _ ≤ Cdec * m ^ Ddec
                    rw [hCeq, hst0_pkt, hst1_arg, hst2_ans, hst4_pkt, hst4_ans]
                    simp only [List.length_cons, List.length_nil]
                    omega)⟩
  obtain ⟨p_dec', cd', kd', hdec'_spec⟩ := sbCompilePairDecider 3 decBody decFn Cdec Ddec hdec_sb
  let M' : ClockedOracleMachine :=
    { p_qcont := p_qcont', p_qbit := p_qbit', p_dec := p_dec',
      cQ := 1, kQ := 0, cL := CqTot * 2 ^ DqTot, kL := DqTot, cq := cq', kq := kq', cd := cd', kd := kd' }
  refine ⟨M', rfl, rfl, fun pkt hInv ⟨x, w, hup, hlenw⟩ ⟨bOut, hbOut⟩ => ?_⟩
  have hQ' : M'.cQ = 1 ∧ M'.kQ = 0 := ⟨rfl, rfl⟩
  rw [singleQueryOf_eval_eq M' hQ']
  have hq'_eq : singleQueryOf M' pkt = qFn pkt [] := by
    dsimp [singleQueryOf, ClockedOracleMachine.maxQueryLen, M']
    apply hqb_spec _ pkt []
    have hle := hqFn_len pkt []
    have h2 : (pkt.length + ([] : Word).length + 2) ≤ 2 * (pkt.length + 1) := by simp; omega
    have hp := Nat.pow_le_pow_left h2 DqTot
    rw [Nat.mul_pow] at hp
    exact le_trans hle (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left CqTot hp)
  rw [hq'_eq, hdec'_spec]
  dsimp [decFn]
  cases hdep : dependsOnSingleQuery M pkt with
  | false =>
      have hev := dependsOnSingleQuery_eval_const M hQ hdep O_yes (fun _ => false)
      rw [singleQueryOf_eval_eq M hQ (fun _ => false) pkt] at hev
      rw [← hev, hbOut]
      cases bOut <;> rfl
  | true =>
      have hprom := lem_6_4_guarded_single_query M hQ O_yes O_no hDisj pkt hInv hdep
      have hA_eq : taggedOneQueryLang cw kw M O_yes (qFn pkt []) = O_yes (singleQueryOf M pkt) := by
        let z := qFn pkt []
        have hz_len : z.length = tagTotalLen pkt.length (singleQueryOf M pkt).length :=
          padExactWidth_length (by dsimp [tagTotalLen]; omega)
        have hu : unpadTail z = some pkt := unpadTail_pad pkt _
        have hpre : taggedOneQueryPreCheck cw kw M z = true := by
          simp [taggedOneQueryPreCheck, hu, hup, hlenw, hdep, hz_len]
        change taggedOneQueryLang cw kw M O_yes z = O_yes (singleQueryOf M pkt)
        simp [taggedOneQueryLang, hpre, hu]
      rw [hA_eq, ← singleQueryOf_eval_eq M hQ O_yes pkt, hbOut]
      cases bOut <;> rfl

/-- **Hirsch `TR26-352` Theorem 6.5 (Single-Query `OUP` Equivalence):** a total language `L`
is in `OUP^{prOUP[1]}` (single loose query to a `prOUP` promise oracle) iff it is in
`OUP^{OUP[1]}` (single query to a total language `A ∈ OUP`). -/
theorem thm_6_5_oup_one_query (L : Word → Bool) :
    (∃ O_yes O_no : Word → Bool, InBM_prOUP O_yes O_no ∧
      InBM_prOUP_OneQuery O_yes O_no L (fun x => !L x)) ↔
    (∃ A : Word → Bool, InBM_OUP A ∧ InBM_OUP_OneQuery A L) := by
  constructor
  · rintro ⟨O_yes, O_no, hO, _, M, cw, kw, hcQ, hkQ, hM⟩
    have hDisj := hO.1
    have hM' : ∀ n : Nat, ∃ w : Word, w.length ≤ cw * (n + 1) ^ kw ∧
        ∀ x : Word, x.length = n → ∀ O : Word → Bool, PromiseValid O_yes O_no O →
          (L x = true → M.eval O (pairPacket x w) = some true ∧
            ∀ w' : Word, w'.length ≤ cw * (n + 1) ^ kw → w' ≠ w →
              M.eval O (pairPacket x w') = some false) ∧
          (L x = false → ∀ w' : Word, w'.length ≤ cw * (n + 1) ^ kw →
            M.eval O (pairPacket x w') = some false) := fun n => by
      obtain ⟨w, hw, hs⟩ := hM n
      exact ⟨w, hw, fun x hx O hO => ⟨(hs x hx O hO).1, fun hlf => (hs x hx O hO).2 (by simp [hlf])⟩⟩
    refine ⟨taggedOneQueryLang cw kw M O_yes, taggedOneQuery_inBM_OUP hO ⟨hcQ, hkQ⟩ hM', ?_⟩
    obtain ⟨M', hcQ', hkQ', hM'_eval⟩ := taggedOneQuery_machine cw kw M ⟨hcQ, hkQ⟩ O_yes O_no hDisj
    have hOy_valid : PromiseValid O_yes O_no O_yes := fun q => ⟨fun h => h, fun hn => by
      by_contra hnt
      have hy : O_yes q = true := by cases h : O_yes q <;> simp_all
      exact hDisj q ⟨hy, hn⟩⟩
    refine ⟨fun q h => by simp at h, M', cw, kw, hcQ', hkQ', fun n => ?_⟩
    obtain ⟨wn, hwn_len, hwn⟩ := hM n
    refine ⟨wn, hwn_len, fun x hxn O hO_valid => ?_⟩
    have hA_valid : O = taggedOneQueryLang cw kw M O_yes := by
      funext q
      have := hO_valid q
      cases hq : taggedOneQueryLang cw kw M O_yes q
      · exact this.2 (by simp [hq])
      · exact this.1 hq
    subst hA_valid
    have hOy_s := hwn x hxn O_yes hOy_valid
    have hev_eq : ∀ w' : Word, w'.length ≤ cw * (n + 1) ^ kw →
        M'.eval (taggedOneQueryLang cw kw M O_yes) (pairPacket x w') =
          M.eval O_yes (pairPacket x w') := by
      intro w' hw'
      apply hM'_eval (pairPacket x w')
      · intro O₁ O₂ hp1 hp2
        have hx1 := hwn x hxn O₁ hp1
        have hx2 := hwn x hxn O₂ hp2
        cases hL : L x
        · rw [hx1.2 (by simp [hL]) w' hw', hx2.2 (by simp [hL]) w' hw']
        · by_cases hww : w' = wn
          · subst hww; rw [(hx1.1 hL).1, (hx2.1 hL).1]
          · rw [(hx1.1 hL).2 w' hw' hww, (hx2.1 hL).2 w' hw' hww]
      · exact ⟨x, w', unpackPairProof_pairProof x w', by simpa [hxn] using hw'⟩
      · cases hL : L x
        · exact ⟨false, hOy_s.2 (by simp [hL]) w' hw'⟩
        · by_cases hww : w' = wn
          · subst hww; exact ⟨true, (hOy_s.1 hL).1⟩
          · exact ⟨false, (hOy_s.1 hL).2 w' hw' hww⟩
    constructor
    · intro hL
      rw [hev_eq wn hwn_len]
      refine ⟨(hOy_s.1 hL).1, fun w' hw' hne => ?_⟩
      rw [hev_eq w' hw']
      exact (hOy_s.1 hL).2 w' hw' hne
    · intro hLn w' hw'
      rw [hev_eq w' hw']
      exact hOy_s.2 hLn w' hw'
  · rintro ⟨A, hA, hOne⟩
    refine ⟨A, fun q => !A q, ?_, hOne⟩
    rcases hA with ⟨p, cw, kw, ct, kt, hp⟩
    refine ⟨fun q => by simp, p, cw, kw, ct, kt, fun m => ?_⟩
    obtain ⟨w, hw_len, hw⟩ := hp m
    exact ⟨w, hw_len, fun q hqm => ⟨(hw q hqm).1, fun hna => (hw q hqm).2 (by simpa using hna)⟩⟩

/-- **Hirsch `TR26-352` Theorem 6.5 (Single-Query `UP` Equivalence):** a total language `L` is
in `UP^{prUP[1]}` iff it is in `UP^{UP[1]}`. -/
theorem thm_6_5_up_one_query (L : Word → Bool) :
    (∃ O_yes O_no : Word → Bool, InBM_prUP O_yes O_no ∧
      InBM_prUP_OneQuery O_yes O_no L (fun x => !L x)) ↔
    (∃ A : Word → Bool, InBM_UP A ∧ InBM_UP_OneQuery A L) := by
  constructor
  · rintro ⟨O_yes, O_no, hO, _, M, cw, kw, hcQ, hkQ, hM⟩
    have hDisj := hO.1
    have hM' : ∀ x : Word,
        let B := cw * (x.length + 1) ^ kw
        (L x = true → ∃ w : Word, w.length ≤ B ∧
          ∀ O : Word → Bool, PromiseValid O_yes O_no O →
            M.eval O (pairPacket x w) = some true ∧
            ∀ w' : Word, w'.length ≤ B → w' ≠ w → M.eval O (pairPacket x w') = some false) ∧
        (L x = false → ∀ O : Word → Bool, PromiseValid O_yes O_no O →
          ∀ w' : Word, w'.length ≤ B → M.eval O (pairPacket x w') = some false) := fun x =>
      ⟨(hM x).1, fun hlf => (hM x).2 (by simp [hlf])⟩
    refine ⟨taggedOneQueryLang cw kw M O_yes, taggedOneQuery_inBM_UP hO ⟨hcQ, hkQ⟩ hM', ?_⟩
    obtain ⟨M', hcQ', hkQ', hM'_eval⟩ := taggedOneQuery_machine cw kw M ⟨hcQ, hkQ⟩ O_yes O_no hDisj
    have hOy_valid : PromiseValid O_yes O_no O_yes := fun q => ⟨fun h => h, fun hn => by
      by_contra hnt
      have hy : O_yes q = true := by cases h : O_yes q <;> simp_all
      exact hDisj q ⟨hy, hn⟩⟩
    refine ⟨fun q h => by simp at h, M', cw, kw, hcQ', hkQ', fun x => ?_⟩
    have hev_eq : ∀ w' : Word, w'.length ≤ cw * (x.length + 1) ^ kw →
        M'.eval (taggedOneQueryLang cw kw M O_yes) (pairPacket x w') =
          M.eval O_yes (pairPacket x w') := by
      intro w' hw'
      apply hM'_eval (pairPacket x w')
      · intro O₁ O₂ hp1 hp2
        cases hL : L x
        · rw [(hM x).2 (by simp [hL]) O₁ hp1 w' hw', (hM x).2 (by simp [hL]) O₂ hp2 w' hw']
        · obtain ⟨wx, _, hwx⟩ := (hM x).1 hL
          by_cases hww : w' = wx
          · subst hww; rw [(hwx O₁ hp1).1, (hwx O₂ hp2).1]
          · rw [(hwx O₁ hp1).2 w' hw' hww, (hwx O₂ hp2).2 w' hw' hww]
      · exact ⟨x, w', unpackPairProof_pairProof x w', hw'⟩
      · cases hL : L x
        · exact ⟨false, (hM x).2 (by simp [hL]) O_yes hOy_valid w' hw'⟩
        · obtain ⟨wx, _, hwx⟩ := (hM x).1 hL
          by_cases hww : w' = wx
          · subst hww; exact ⟨true, (hwx O_yes hOy_valid).1⟩
          · exact ⟨false, (hwx O_yes hOy_valid).2 w' hw' hww⟩
    constructor
    · intro hL
      obtain ⟨wx, hwx_len, hwx⟩ := (hM x).1 hL
      refine ⟨wx, hwx_len, fun O hO_valid => ?_⟩
      have hA_valid : O = taggedOneQueryLang cw kw M O_yes := by
        funext q; have := hO_valid q
        cases hq : taggedOneQueryLang cw kw M O_yes q
        · exact this.2 (by simp [hq])
        · exact this.1 hq
      subst hA_valid
      rw [hev_eq wx hwx_len]
      refine ⟨(hwx O_yes hOy_valid).1, fun w' hw' hne => ?_⟩
      rw [hev_eq w' hw']
      exact (hwx O_yes hOy_valid).2 w' hw' hne
    · intro hLn O hO_valid w' hw'
      have hA_valid : O = taggedOneQueryLang cw kw M O_yes := by
        funext q; have := hO_valid q
        cases hq : taggedOneQueryLang cw kw M O_yes q
        · exact this.2 (by simp [hq])
        · exact this.1 hq
      subst hA_valid
      rw [hev_eq w' hw']
      exact (hM x).2 hLn O_yes hOy_valid w' hw'
  · rintro ⟨A, hA, hOne⟩
    refine ⟨A, fun q => !A q, ?_, hOne⟩
    rcases hA with ⟨p, cw, kw, ct, kt, hp⟩
    refine ⟨fun q => by simp, p, cw, kw, ct, kt, fun q => ?_⟩
    constructor
    · intro hAq
      obtain ⟨w, hw_len, hw⟩ := (hp q).1 hAq
      exact ⟨w, hw_len, hw⟩
    · intro hna w' hw'
      exact (hp q).2 (by simpa using hna) w' hw'

/-- Extracts the `k`-th word from a prefix-free `encList`-encoded byte table, returning `none` if
the table is malformed or shorter than `k + 1` entries. -/
def encListNth (tbl : Word) : Nat → Option Word
  | 0 => (unpackPairProof tbl).map Prod.fst
  | k + 1 => match unpackPairProof tbl with
      | some (_, rest) => encListNth rest k
      | none => none

/-- Correctness of `encListNth` on well-formed `encList ws` tables. -/
theorem encListNth_encList (ws : List Word) (k : Nat) (hk : k < ws.length) :
    encListNth (encList ws) k = some ws[k] := by
  induction ws generalizing k with
  | nil => simp at hk
  | cons w rest ih =>
      cases k with
      | zero =>
          simp only [encListNth, encList, List.getElem_cons_zero]
          change Option.map Prod.fst (unpackPairProof (pairProof w (encList rest))) = some w
          rw [unpackPairProof_pairProof]; rfl
      | succ k' =>
          have hk' : k' < rest.length := by simpa using hk
          simp only [encListNth, encList, List.getElem_cons_succ]
          change (match unpackPairProof (pairProof w (encList rest)) with
            | some (_, r) => encListNth r k' | none => none) = some rest[k']
          rw [unpackPairProof_pairProof]
          exact ih k' hk'

private theorem fin_ne_of_val {k : Nat} {a b : Fin k} (h : a.val ≠ b.val) : a ≠ b :=
  fun heq => h (congrArg Fin.val heq)

/-- Pops `|st rIdx|` pairs from `encList` word `st rCur` and extracts the next entry into `rOut`
(exiting `0` on `some w`, or `1` with `rOut = []` on `none`), clearing `rCur`, `rIdx`, and `rTail`. -/
def sbEncListNth (k : Nat) (rCur rIdx rOut rTail rScr : Fin k) : StackBlock k 2 :=
  let step : StackBlock k 2 :=
    sbSeq2 (sbUnpackPairTotal k rCur rOut rTail rScr)
      (sbSeq1 (sbClear k rOut)
        (sbSeq1 (sbCopyWord k rTail rCur rScr)
          (sbSeq1 (sbClear k rTail) (sbRet (1 : Fin 2)))))
      (sbSeq1 (sbClear k rIdx) (sbRet (0 : Fin 2)))
  sbSeq1 (.loop (sbIfPop rIdx (sbRet 0) step step))
    (sbSeq2 (sbUnpackPairTotal k rCur rOut rTail rScr)
      (sbSeq1 (sbClear k rTail) (sbRet 0))
      (sbRet 1))

/-- Polynomial-time `SB` specification for `sbEncListNth`: extracts `encListNth tbl |idx|`
into `rOut` (returning `0` on `some` and `1` with `rOut = []` on `none`) while clearing
`rCur`, `rIdx`, and `rTail`. -/
theorem sb_encListNth {k : Nat} {rCur rIdx rOut rTail rScr : Fin k}
    (hnodup : ([rCur, rIdx, rOut, rTail, rScr].map Fin.val).Nodup) :
    ∀ (idx tbl : Word) (st : SBState k),
      st rCur = tbl → st rIdx = idx → st rOut = [] → st rTail = [] → st rScr = [] →
      SB (sbEncListNth k rCur rIdx rOut rTail rScr) st
        (if (encListNth tbl idx.length).isSome then 0 else 1)
        (sbUpd (sbUpd (sbUpd st rCur []) rIdx []) rOut ((encListNth tbl idx.length).getD []))
        (40 * (idx.length + 1) * (tbl.length + 2)) := by
  simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.mem_nil_iff,
    or_false, not_or, not_false_eq_true, List.nodup_nil, and_true] at hnodup
  rcases hnodup with ⟨⟨hCI, hCO, hCT, hCS⟩, ⟨hIO, hIT, hIS⟩, ⟨hOT, hOS⟩, hTS⟩
  have rCI' := fin_ne_of_val hCI; have rCO' := fin_ne_of_val hCO
  have rCT' := fin_ne_of_val hCT; have rCS' := fin_ne_of_val hCS
  have rIO' := fin_ne_of_val hIO; have rIT' := fin_ne_of_val hIT; have rIS' := fin_ne_of_val hIS
  have rOT' := fin_ne_of_val hOT; have rOS' := fin_ne_of_val hOS; have rTS' := fin_ne_of_val hTS
  let step : StackBlock k 2 :=
    sbSeq2 (sbUnpackPairTotal k rCur rOut rTail rScr)
      (sbSeq1 (sbClear k rOut)
        (sbSeq1 (sbCopyWord k rTail rCur rScr)
          (sbSeq1 (sbClear k rTail) (sbRet (1 : Fin 2)))))
      (sbSeq1 (sbClear k rIdx) (sbRet (0 : Fin 2)))
  have hloop : ∀ (idx tbl : Word) (st : SBState k),
      st rCur = tbl → st rIdx = idx → st rOut = [] → st rTail = [] → st rScr = [] →
      ∃ cur' : Word, cur'.length ≤ tbl.length ∧
        encListNth tbl idx.length = (unpackPairProof cur').map Prod.fst ∧
        SB (.loop (sbIfPop rIdx (sbRet 0) step step)) st 0
          (sbUpd (sbUpd st rCur cur') rIdx [])
          (40 * idx.length * (tbl.length + 2) + 3) := by
    intro idx
    induction idx with
    | nil =>
        intro tbl st hC hI hO hT hS
        refine ⟨tbl, le_rfl, rfl, ?_⟩
        have he : SB (.loop (sbIfPop rIdx (sbRet 0) step step)) st 0 st (1 + 1) :=
          sb_loop_exit (sb_ifPop_empty hI (sb_ret (0 : Fin 2) st))
        have hst_eq : st = sbUpd (sbUpd st rCur tbl) rIdx [] := by
          funext r
          by_cases hrI : r = rIdx
          · subst hrI; simp [sbUpd, hI]
          · rw [sbUpd_ne _ hrI]
            by_cases hrC : r = rCur
            · subst hrC; simp [sbUpd, hC]
            · rw [sbUpd_ne _ hrC]
        rw [← hst_eq]
        exact sb_weaken he (by simp)
    | cons b idx' ih =>
        intro tbl st hC hI hO hT hS
        obtain ⟨st1, eu, hsome, hnone⟩ := sb_unpackPairTotal rCO' rCT' rCS' rOT' rOS' rTS'
          (sbUpd st rIdx idx')
          (by rw [sbUpd_ne _ rIO'.symm]; exact hO)
          (by rw [sbUpd_ne _ rIT'.symm]; exact hT)
          (by rw [sbUpd_ne _ rIS'.symm]; exact hS)
        have hst1_cur : (sbUpd st rIdx idx') rCur = tbl := by
          rw [sbUpd_ne _ rCI']; exact hC
        rw [hst1_cur] at eu
        cases hup : unpackPairProof tbl with
        | none =>
            rw [hup] at eu
            have hst1_eq : st1 = sbUpd (sbUpd st rIdx idx') rCur [] := hnone (by rw [hst1_cur]; exact hup)
            subst hst1_eq
            have ec := sb_clear rIdx (sbUpd (sbUpd st rIdx idx') rCur [])
            have hec : sbUpd (sbUpd (sbUpd st rIdx idx') rCur []) rIdx [] =
                sbUpd (sbUpd st rCur []) rIdx [] := by
              funext r
              by_cases hrI : r = rIdx
              · subst hrI; simp [sbUpd]
              · rw [sbUpd_ne _ hrI, sbUpd_ne _ hrI]
                by_cases hrC : r = rCur
                · subst hrC; simp [sbUpd]
                · rw [sbUpd_ne _ hrC, sbUpd_ne _ hrC, sbUpd_ne _ hrI]
            rw [hec] at ec
            have hstep : SB step (sbUpd st rIdx idx') 0 (sbUpd (sbUpd st rCur []) rIdx [])
                (20 * tbl.length + 30 + (2 * idx'.length + 2 + 1)) := by
              have hc : ((sbUpd (sbUpd st rIdx idx') rCur []) rIdx).length = idx'.length := by
                rw [sbUpd_ne _ rCI'.symm, sbUpd_self]
              rw [hc] at ec
              exact sb_seq2_1 eu (sb_seq1 ec (sb_ret (0 : Fin 2) _))
            have hif : SB (sbIfPop rIdx (sbRet 0) step step) st 0
                (sbUpd (sbUpd st rCur []) rIdx [])
                (1 + (20 * tbl.length + 30 + (2 * idx'.length + 2 + 1))) := by
              cases b
              · exact sb_ifPop_false hI hstep
              · exact sb_ifPop_true hI hstep
            refine ⟨[], Nat.zero_le _, ?_, ?_⟩
            · simp only [List.length_cons, encListNth, hup]; rfl
            exact sb_weaken (sb_loop_exit hif) (by
              simp only [List.length_cons, Nat.add_mul, Nat.mul_add]
              omega)
        | some pr =>
            rcases pr with ⟨w, rest⟩
            have hlen := unpackPairProof_len_le hup
            rw [hup] at eu
            have hst1_eq := hsome w rest (by rw [hst1_cur]; exact hup)
            subst hst1_eq
            have eclrOut := sb_clear rOut (sbUpd (sbUpd (sbUpd (sbUpd st rIdx idx') rCur []) rOut w) rTail rest)
            let s2 := sbUpd (sbUpd (sbUpd (sbUpd st rIdx idx') rCur []) rOut []) rTail rest
            have hs2_eq : sbUpd (sbUpd (sbUpd (sbUpd (sbUpd st rIdx idx') rCur []) rOut w) rTail rest)
                rOut [] = s2 := by
              funext r
              by_cases hrO : r = rOut
              · subst hrO; rw [sbUpd_self]; dsimp only [s2]; rw [sbUpd_ne _ rOT', sbUpd_self]
              · rw [sbUpd_ne _ hrO]; dsimp only [s2]
                by_cases hrT : r = rTail
                · subst hrT; rw [sbUpd_self, sbUpd_self]
                · rw [sbUpd_ne _ hrT, sbUpd_ne _ hrT, sbUpd_ne _ hrO, sbUpd_ne _ hrO]
            rw [hs2_eq] at eclrOut
            have hs2_out : (sbUpd (sbUpd (sbUpd (sbUpd st rIdx idx') rCur []) rOut w) rTail rest rOut).length =
                w.length := by
              rw [sbUpd_ne _ rOT', sbUpd_self]
            rw [hs2_out] at eclrOut
            have hs2_scr : s2 rScr = [] := by
              dsimp only [s2]
              rw [sbUpd_ne _ rTS'.symm, sbUpd_ne _ rOS'.symm, sbUpd_ne _ rCS'.symm, sbUpd_ne _ rIS'.symm, hS]
            have ecopy := sb_copyWord rCT'.symm rTS' rCS' s2 hs2_scr
            have hs2_tail : s2 rTail = rest := by simp [s2]
            have hs2_cur : s2 rCur = [] := by
              dsimp only [s2]; rw [sbUpd_ne _ rCT', sbUpd_ne _ rCO', sbUpd_self]
            let s3 := sbUpd s2 rCur rest
            have hecopy : sbUpd s2 rCur (s2 rTail ++ s2 rCur) = s3 := by
              rw [hs2_tail, hs2_cur, List.append_nil]
            rw [hecopy, hs2_tail] at ecopy
            have eclrTail := sb_clear rTail s3
            have hs3_tail : (s3 rTail).length = rest.length := by
              dsimp only [s3]; rw [sbUpd_ne _ rCT'.symm, hs2_tail]
            rw [hs3_tail] at eclrTail
            let s4 := sbUpd s3 rTail []
            have hs4_C : s4 rCur = rest := by
              dsimp only [s4, s3]; rw [sbUpd_ne _ rCT', sbUpd_self]
            have hs4_I : s4 rIdx = idx' := by
              dsimp only [s4, s3, s2]
              rw [sbUpd_ne _ rIT', sbUpd_ne _ rCI'.symm, sbUpd_ne _ rIT',
                sbUpd_ne _ rIO', sbUpd_ne _ rCI'.symm, sbUpd_self]
            have hs4_O : s4 rOut = [] := by
              dsimp only [s4, s3, s2]
              rw [sbUpd_ne _ rOT', sbUpd_ne _ rCO'.symm, sbUpd_ne _ rOT', sbUpd_self]
            have hs4_T : s4 rTail = [] := by simp [s4]
            have hs4_S : s4 rScr = [] := by
              dsimp only [s4, s3]; rw [sbUpd_ne _ rTS'.symm, sbUpd_ne _ rCS'.symm, hs2_scr]
            have hstep : SB step (sbUpd st rIdx idx') 1 s4
                (20 * tbl.length + 30 + (2 * w.length + 2 + (7 * rest.length + 5 + (2 * rest.length + 2 + 1)))) :=
              sb_seq2_0 eu (sb_seq1 eclrOut (sb_seq1 ecopy (sb_seq1 eclrTail (sb_ret (1 : Fin 2) s4))))
            have hif : SB (sbIfPop rIdx (sbRet 0) step step) st 1 s4
                (1 + (20 * tbl.length + 30 +
                  (2 * w.length + 2 + (7 * rest.length + 5 + (2 * rest.length + 2 + 1))))) := by
              cases b
              · exact sb_ifPop_false hI hstep
              · exact sb_ifPop_true hI hstep
            obtain ⟨cur', hcur'_le, hnth', eloop'⟩ := ih rest s4 hs4_C hs4_I hs4_O hs4_T hs4_S
            have hs4_eq : sbUpd (sbUpd s4 rCur cur') rIdx [] = sbUpd (sbUpd st rCur cur') rIdx [] := by
              funext r
              by_cases hrI : r = rIdx
              · subst hrI; rw [sbUpd_self, sbUpd_self]
              · rw [sbUpd_ne _ hrI, sbUpd_ne _ hrI]
                by_cases hrC : r = rCur
                · subst hrC; rw [sbUpd_self, sbUpd_self]
                · rw [sbUpd_ne _ hrC, sbUpd_ne _ hrC]
                  by_cases hrT : r = rTail
                  · subst hrT; rw [hs4_T, hT]
                  · by_cases hrO : r = rOut
                    · subst hrO; rw [hs4_O, hO]
                    · dsimp only [s4, s3, s2]
                      rw [sbUpd_ne _ hrT, sbUpd_ne _ hrC, sbUpd_ne _ hrT, sbUpd_ne _ hrO,
                        sbUpd_ne _ hrC, sbUpd_ne _ hrI]
            rw [hs4_eq] at eloop'
            refine ⟨cur', le_trans hcur'_le (by omega), by simpa [encListNth, hup] using hnth', ?_⟩
            refine sb_weaken (sb_loop_step hif eloop') ?_
            have hmul : 40 * idx'.length * (rest.length + 2) ≤ 40 * idx'.length * (tbl.length + 2) :=
              Nat.mul_le_mul_left _ (by omega)
            simp only [List.length_cons]
            nlinarith
  intro idx tbl st hC hI hO hT hS
  obtain ⟨cur', hcur'_le, hnth, eloop⟩ := hloop idx tbl st hC hI hO hT hS
  let sL := sbUpd (sbUpd st rCur cur') rIdx []
  have hsL_O : sL rOut = [] := by
    dsimp only [sL]; rw [sbUpd_ne _ rIO'.symm, sbUpd_ne _ rCO'.symm, hO]
  have hsL_T : sL rTail = [] := by
    dsimp only [sL]; rw [sbUpd_ne _ rIT'.symm, sbUpd_ne _ rCT'.symm, hT]
  have hsL_S : sL rScr = [] := by
    dsimp only [sL]; rw [sbUpd_ne _ rIS'.symm, sbUpd_ne _ rCS'.symm, hS]
  have hsL_C : sL rCur = cur' := by
    dsimp only [sL]; rw [sbUpd_ne _ rCI', sbUpd_self]
  obtain ⟨sEnd, eu, hsome, hnone⟩ := sb_unpackPairTotal rCO' rCT' rCS' rOT' rOS' rTS' sL hsL_O hsL_T hsL_S
  rw [hsL_C] at eu
  cases hup : unpackPairProof cur' with
  | none =>
      rw [hup] at eu
      have hres : encListNth tbl idx.length = none := by rw [hnth, hup]; rfl
      rw [hres]
      have hsEnd := hnone (by rw [hsL_C]; exact hup)
      subst hsEnd
      have hfin : sbUpd sL rCur [] = sbUpd (sbUpd (sbUpd st rCur []) rIdx []) rOut [] := by
        funext r
        by_cases hrO : r = rOut
        · subst hrO; rw [sbUpd_self]; dsimp only [sL]
          rw [sbUpd_ne _ rCO'.symm, sbUpd_ne _ rIO'.symm, sbUpd_ne _ rCO'.symm, hO]
        · rw [sbUpd_ne _ hrO]
          by_cases hrI : r = rIdx
          · subst hrI; rw [sbUpd_ne _ rCI'.symm, sbUpd_self]; dsimp only [sL]; rw [sbUpd_self]
          · rw [sbUpd_ne _ hrI]
            by_cases hrC : r = rCur
            · subst hrC; rw [sbUpd_self, sbUpd_self]
            · rw [sbUpd_ne _ hrC, sbUpd_ne _ hrC]; dsimp only [sL]
              rw [sbUpd_ne _ hrI, sbUpd_ne _ hrC]
      rw [hfin] at eu
      refine sb_weaken (sb_seq1 eloop (sb_seq2_1 eu (sb_ret (1 : Fin 2) _))) ?_
      nlinarith
  | some pr =>
      rcases pr with ⟨w, rest⟩
      have hlen := unpackPairProof_len_le hup
      rw [hup] at eu
      have hres : encListNth tbl idx.length = some w := by rw [hnth, hup]; rfl
      rw [hres]
      have hsEnd := hsome w rest (by rw [hsL_C]; exact hup)
      subst hsEnd
      have eclrT := sb_clear rTail (sbUpd (sbUpd (sbUpd sL rCur []) rOut w) rTail rest)
      have hsE_T : (sbUpd (sbUpd (sbUpd sL rCur []) rOut w) rTail rest rTail).length = rest.length := by
        rw [sbUpd_self]
      rw [hsE_T] at eclrT
      have hfin : sbUpd (sbUpd (sbUpd (sbUpd sL rCur []) rOut w) rTail rest) rTail [] =
          sbUpd (sbUpd (sbUpd st rCur []) rIdx []) rOut w := by
        funext r
        by_cases hrT : r = rTail
        · subst hrT; rw [sbUpd_self, sbUpd_ne _ rOT'.symm, sbUpd_ne _ rIT'.symm, sbUpd_ne _ rCT'.symm, hT]
        · rw [sbUpd_ne _ hrT, sbUpd_ne _ hrT]
          by_cases hrO : r = rOut
          · subst hrO; rw [sbUpd_self, sbUpd_self]
          · rw [sbUpd_ne _ hrO, sbUpd_ne _ hrO]
            by_cases hrI : r = rIdx
            · subst hrI; rw [sbUpd_ne _ rCI'.symm, sbUpd_self]; dsimp only [sL]; rw [sbUpd_self]
            · rw [sbUpd_ne _ hrI]
              by_cases hrC : r = rCur
              · subst hrC; rw [sbUpd_self, sbUpd_self]
              · rw [sbUpd_ne _ hrC, sbUpd_ne _ hrC]; dsimp only [sL]; rw [sbUpd_ne _ hrI, sbUpd_ne _ hrC]
      rw [hfin] at eclrT
      refine sb_weaken (sb_seq1 eloop (sb_seq2_0 eu (sb_seq1 eclrT (sb_ret (0 : Fin 2) _)))) ?_
      nlinarith

end SingleQueryAndSOUP

end PNP.UniformOUHCollapse