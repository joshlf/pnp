import PNP.UniformOUHCanonicalCollapse

/-!
# Compiled `OptP` Transcript Verifier and Decider (`TR26-352` Section 3)

This module formalizes the clocked `BinaryMachine.Program` compiler layer for the canonical
`OGTD[NP] = P/OptP` equivalence of Edward A. Hirsch (*A note on input-oblivious unambiguous
hierarchies*, `ECCC TR26-352`, 2026), extending `PNP.UniformOUHCanonicalCollapse`:

- Pure transcript verification (`verifySlotFn`, `verifyRoundFn`, `verifyOuterFn`, `optVerifyFn`)
  and compiled `StackBlock` realization (`sb_optVerify_compiled`).
- Pure transcript decoding (`decideRoundFn`, `decideOuterFn`, `optDecideFn`) and compiled
  `StackBlock` realization (`sb_optDecide_compiled`).

`PNP.UniformOUHCanonicalEquiv` builds directly on these compiled machines to establish
`lem_3_1_ogtd_np_canonical` and `cor_3_2_ogtd_np_eq_p_optp`.
-/

namespace PNP.UniformOUHCanonicalOptP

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

/-! ## Section 1: Pure Lexicographic & Transcript Helpers and Compiled `OptP` Machines -/

section OGTDToOptP

private lemma nat_ne_of_beq_false {a b : Nat} (h : Nat.beq a b = false) : a ≠ b :=
  fun heq => by subst heq; simp at h

private lemma fin_ne {k : Nat} {a b : Fin k} (h : Nat.beq a.val b.val = false) : a ≠ b :=
  fun heq => nat_ne_of_beq_false h (congrArg Fin.val heq)

private lemma upd_ne {k : Nat} (st : SBState k) {a b : Fin k} (w : Word)
    (h : Nat.beq b.val a.val = false) : sbUpd st a w b = st b :=
  sbUpd_val_ne st w (nat_ne_of_beq_false h)

private lemma upd_lt12 {k : Nat} (st : SBState k) {a b : Fin k} (w : Word)
    (hb : b.val < 12) (ha : Nat.ble 12 a.val = true) : sbUpd st a w b = st b :=
  sbUpd_val_ne st w (Nat.ne_of_lt (Nat.lt_of_lt_of_le hb (Nat.le_of_ble_eq_true ha)))

private lemma beq_false_of_lt12 {r : Fin 40} (hr : r.val < 12) {k : Nat}
    (hk : Nat.ble 12 k = true) : Nat.beq r.val k = false := by
  cases hb : Nat.beq r.val k with
  | false => rfl
  | true =>
      exact absurd (Nat.eq_of_beq_eq_true hb)
        (Nat.ne_of_lt (Nat.lt_of_lt_of_le hr (Nat.le_of_ble_eq_true hk)))

private lemma bmem_lt12 {r : Fin 40} (hr : r.val < 12) {xs : List Nat}
    (hxs : xs.all (Nat.ble 12) = true) : xs.any (Nat.beq r.val) = false := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.all_cons, Bool.and_eq_true] at hxs
      simp only [List.any_cons, Bool.or_eq_false_iff]
      exact ⟨beq_false_of_lt12 hr hxs.1, ih hxs.2⟩

private def nodup6 (a b c d e f : Nat) : Bool :=
  !(Nat.beq a b || Nat.beq a c || Nat.beq a d || Nat.beq a e || Nat.beq a f ||
    Nat.beq b c || Nat.beq b d || Nat.beq b e || Nat.beq b f ||
    Nat.beq c d || Nat.beq c e || Nat.beq c f ||
    Nat.beq d e || Nat.beq d f || Nat.beq e f)

private lemma polyP40 (c d s : Nat) (hs : 1 ≤ s) (rX rOut rBase rPow rScr1 rScr2 : Fin 40)
    (hnd : nodup6 rX.val rOut.val rBase.val rPow.val rScr1.val rScr2.val = true) :
    ∃ C D : Nat, ∀ (st : SBState 40),
      st rOut = [] → st rBase = [] → st rPow = [] → st rScr1 = [] → st rScr2 = [] →
      SB (sbPolyP 40 c d s rX rOut rBase rPow rScr1 rScr2) st 0
        (sbUpd st rOut (List.replicate (c * ((st rX).length + s) ^ d) true))
        (C * ((st rX).length + s) ^ D) := by
  simp only [nodup6, Bool.not_eq_true', Bool.or_eq_false_iff] at hnd
  rcases hnd with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h12, h13⟩, h14⟩, h15⟩, h16⟩, h23⟩, h24⟩, h25⟩, h26⟩,
    h34⟩, h35⟩, h36⟩, h45⟩, h46⟩, h56⟩
  exact sb_polyP_poly (k := 40) c d s hs (rX := rX) (rOut := rOut) (rBase := rBase)
    (rPow := rPow) (rScr1 := rScr1) (rScr2 := rScr2)
    (fin_ne h12) (fin_ne h13) (fin_ne h14) (fin_ne h15) (fin_ne h16)
    (fin_ne h23) (fin_ne h24) (fin_ne h25) (fin_ne h26)
    (fin_ne h34) (fin_ne h35) (fin_ne h36)
    (fin_ne h45) (fin_ne h46) (fin_ne h56)

private lemma mul_pow_scale_le {A c a M k d D : Nat} (h1 : 1 ≤ M)
    (ha : a ≤ c * M ^ d) (hd : d * k ≤ D) : A * a ^ k ≤ A * c ^ k * M ^ D := by
  have h := Nat.pow_le_pow_left ha k
  rw [Nat.mul_pow, ← Nat.pow_mul] at h
  calc A * a ^ k ≤ A * (c ^ k * M ^ (d * k)) := Nat.mul_le_mul_left A h
    _ = A * c ^ k * M ^ (d * k) := by ring
    _ ≤ A * c ^ k * M ^ D := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h1 hd)

private lemma lin_scale_le {a k M D : Nat} (ha : a ≤ k * M) (hlin : M ≤ M ^ D) :
    a ≤ k * M ^ D :=
  le_trans ha (Nat.mul_le_mul_left k hlin)

private lemma opt_transcript_bounds (G : ClockedOracleTransducer) (cwA kwA n : Nat) :
    let mOut := G.outLen (List.replicate n true)
    let Lmax := G.mach.cL * (2 * n + mOut + 2) ^ G.mach.kL
    let Wmax := cwA * (Lmax + 1) ^ kwA
    ∀ M : Nat, n + 2 ≤ M →
      mOut ≤ G.c_out * M ^ max G.k_out 1 ∧
      2 * n + mOut + 2 ≤ (G.c_out + 2) * M ^ max G.k_out 1 ∧
      Lmax + 1 ≤ (G.mach.cL * (G.c_out + 2) ^ G.mach.kL + 1) *
          M ^ max (max G.k_out 1 * G.mach.kL) (max (max G.k_out 1) 1) ∧
      Wmax ≤ (cwA * (G.mach.cL * (G.c_out + 2) ^ G.mach.kL + 1) ^ kwA + 1) *
          M ^ max (max (max G.k_out 1 * G.mach.kL) (max (max G.k_out 1) 1) * kwA)
            (max (max (max G.k_out 1 * G.mach.kL) (max (max G.k_out 1) 1)) 1) := by
  intro mOut Lmax Wmax M hnM
  let degM := max G.k_out 1
  let degL := max (degM * G.mach.kL) (max degM 1)
  let degW := max (degL * kwA) (max degL 1)
  let cM := G.c_out + 2
  let cL := G.mach.cL * cM ^ G.mach.kL + 1
  let cW := cwA * cL ^ kwA + 1
  have hM1 : 1 ≤ M := by omega
  have hM_degM : M ≤ M ^ degM := by simpa using Nat.pow_le_pow_right hM1 (le_max_right G.k_out 1)
  have hmOut : mOut ≤ G.c_out * M ^ degM := by
    have h1 : (n + 1) ^ G.k_out ≤ M ^ degM :=
      le_trans (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_right hM1 (le_max_left _ _))
    have hm_eq : mOut = G.c_out * ((List.replicate n true).length + 1) ^ G.k_out := rfl
    rw [hm_eq, List.length_replicate]; exact Nat.mul_le_mul_left G.c_out h1
  have hl_arg : 2 * n + mOut + 2 ≤ cM * M ^ degM := by
    have h2n : 2 * n + 2 ≤ 2 * M ^ degM := lin_scale_le (by omega) hM_degM
    have hcm : G.c_out * M ^ degM + 2 * M ^ degM = cM * M ^ degM := by dsimp [cM]; ring
    omega
  have hLmax1 : Lmax + 1 ≤ cL * M ^ degL := by
    have hL : Lmax ≤ G.mach.cL * cM ^ G.mach.kL * M ^ degL :=
      mul_pow_scale_le hM1 hl_arg (le_max_left _ _)
    have hMD1 : 1 ≤ M ^ degL := Nat.one_le_pow _ _ hM1
    have hcl1 : G.mach.cL * cM ^ G.mach.kL * M ^ degL + 1 * M ^ degL = cL * M ^ degL := by
      dsimp [cL]; ring
    omega
  have hWmax : Wmax ≤ cW * M ^ degW := by
    have hW1 : Wmax ≤ cwA * cL ^ kwA * M ^ degW :=
      mul_pow_scale_le hM1 hLmax1 (le_max_left _ _)
    have hcw : cwA * cL ^ kwA ≤ cW := by dsimp [cW]; omega
    exact le_trans hW1 (Nat.mul_le_mul_right _ hcw)
  exact ⟨hmOut, hl_arg, hLmax1, hWmax⟩

/-- Appending `false :: u` precedes appending `true :: v` in `wordLexLt`. -/
lemma lexLt_append_false_true (p u v : Word) :
    wordLexLt (p ++ false :: u) (p ++ true :: v) = true := by
  induction p with
  | nil => rfl
  | cons hd tl ih => cases hd <;> simp [wordLexLt, ih]

/-- Transitivity of `≤` and `<` on equal-length words under `wordLexLt`. -/
lemma lexLt_lt_of_le_lt {a b c : Word} (hlab : a.length = b.length)
    (hle : wordLexLt b a = false) (hlt : wordLexLt b c = true) :
    wordLexLt a c = true := by
  by_cases heq : a = b
  · rwa [heq]
  · have htri := wordLexLt_trichotomy_of_length_eq hlab heq
    rcases htri with hlt_ab | hlt_ba
    · exact wordLexLt_trans hlt_ab hlt
    · rw [hle] at hlt_ba; cases hlt_ba

/-- Pointwise agreement on adaptive queries preserves `bmOracleAnswers`. -/
lemma bmOracleAnswers_eq_of_pointwise {p_qcont p_qbit : BinaryMachine.Program}
    {cq kq L_q : Nat} {O₁ O₂ : Word → Bool} {pkt : Word} {R : Nat}
    (hpt : ∀ r < R,
      let ans := bmOracleAnswers p_qcont p_qbit cq kq L_q O₁ pkt r
      let q := bmBuildQuery p_qcont p_qbit cq kq L_q pkt ans
      O₁ q = O₂ q) :
    bmOracleAnswers p_qcont p_qbit cq kq L_q O₁ pkt R =
      bmOracleAnswers p_qcont p_qbit cq kq L_q O₂ pkt R := by
  induction R with
  | zero => rfl
  | succ r ih =>
      have ihr := ih (fun k hk => hpt k (Nat.lt_succ_of_lt hk))
      have hnow := hpt r (Nat.lt_succ_self r)
      simp only [bmOracleAnswers] at ihr hnow ⊢
      rw [← ihr, hnow]

/-- Any adaptive oracle query produced by `bmBuildQuery` has length at most `L_q`. -/
lemma bmBuildQuery_length_le (p_qcont p_qbit : BinaryMachine.Program) (cq kq L_q : Nat)
    (pkt ans : Word) :
    (bmBuildQuery p_qcont p_qbit cq kq L_q pkt ans).length ≤ L_q := by
  unfold bmBuildQuery
  exact le_trans (List.length_filterMap_le _ _) (by simp)

/-- Two-term polynomial bound dominated by a single monomial with `max` degree. -/
lemma poly_sum_le_pow {n c1 k1 c2 k2 : Nat} :
    c1 * (n + 1) ^ k1 + c2 * (n + 1) ^ k2 ≤ (c1 + c2) * (n + 1) ^ (max k1 k2) := by
  have hn : 1 ≤ n + 1 := Nat.succ_pos n
  have h1 : (n + 1) ^ k1 ≤ (n + 1) ^ (max k1 k2) := Nat.pow_le_pow_right hn (le_max_left _ _)
  have h2 : (n + 1) ^ k2 ≤ (n + 1) ^ (max k1 k2) := Nat.pow_le_pow_right hn (le_max_right _ _)
  have hm1 := Nat.mul_le_mul_left c1 h1
  have hm2 := Nat.mul_le_mul_left c2 h2
  rw [Nat.add_mul]
  omega

/-- Pure verifier for a single fixed-width oracle-answer plus witness slot. -/
def verifySlotFn (pA : BinaryMachine.Program) (cwA kwA ctA ktA Wmax : Nat)
    (q rem : Word) : Option (Bool × Word) :=
  match rem with
  | [] => none
  | y :: rest =>
      if rest.length < Wmax then none
      else
        let slot := rest.take Wmax
        let rem' := rest.drop Wmax
        if y = false then
          if slot == List.replicate Wmax false then some (false, rem') else none
        else
          let wLen := cwA * (q.length + 1) ^ kwA
          if slot.length < wLen then none
          else
            let u := slot.take wLen
            let z := slot.drop wLen
            if z == List.replicate z.length false then
              if BinaryMachine.evaluate pA (q ++ u) (ctA * (q.length + 1) ^ ktA) = some true then
                some (true, rem')
              else none
            else none

/-- Pure round verifier scanning `r` query slots of an oracle machine `M`. -/
def verifyRoundFn (M : ClockedOracleMachine) (pA : BinaryMachine.Program)
    (cwA kwA ctA ktA Wmax : Nat) (pkt : Word) :
    Nat → Word → Word → Option (Word × Word)
  | 0, ansFwd, rem => some (ansFwd, rem)
  | r + 1, ansFwd, rem =>
      let q := bmBuildQuery M.p_qcont M.p_qbit M.cq M.kq (M.maxQueryLen pkt) pkt ansFwd
      match verifySlotFn pA cwA kwA ctA ktA Wmax q rem with
      | none => none
      | some (y, rem') =>
          verifyRoundFn M pA cwA kwA ctA ktA Wmax pkt r (ansFwd ++ [y]) rem'

/-- Pure outer verifier iterating across all `m` output-bit queries of `G` on `1^n`. -/
def verifyOuterFn (G : ClockedOracleTransducer) (pA : BinaryMachine.Program)
    (cwA kwA ctA ktA Wmax n : Nat) : Nat → Nat → Word → Option Word
  | 0, _, rem => some rem
  | m + 1, i, rem =>
      let pkt := pairPacket (List.replicate n true) (List.replicate i true)
      let Q := G.mach.queryCount pkt
      match verifyRoundFn G.mach pA cwA kwA ctA ktA Wmax pkt Q [] rem with
      | none => none
      | some (_, rem') => verifyOuterFn G pA cwA kwA ctA ktA Wmax n m (i + 1) rem'

/-- Pure specification of the `OptP` certificate-transcript verifier for `G`. -/
def optVerifyFn (G : ClockedOracleTransducer) (pA : BinaryMachine.Program)
    (cwA kwA ctA ktA cwOpt kwOpt : Nat) (z a : Word) : Bool :=
  let n := z.length
  if a.length != cwOpt * (n + 1) ^ kwOpt then false
  else
    let mOut := G.outLen (List.replicate n true)
    let Lmax := G.mach.cL * (2 * n + mOut + 2) ^ G.mach.kL
    let Wmax := cwA * (Lmax + 1) ^ kwA
    match verifyOuterFn G pA cwA kwA ctA ktA Wmax n mOut 0 a with
    | none => false
    | some rem => rem == List.replicate rem.length false

/-- Pure round decoder extracting the `r` recorded oracle-answer bits without re-verifying. -/
def decideRoundFn (M : ClockedOracleMachine) (Wmax : Nat) (pkt : Word) :
    Nat → Word → Word → Option (Word × Word)
  | 0, ansFwd, rem => some (ansFwd, rem)
  | r + 1, ansFwd, rem =>
      match rem with
      | [] => none
      | y :: rest =>
          if rest.length < Wmax then none
          else decideRoundFn M Wmax pkt r (ansFwd ++ [y]) (rest.drop Wmax)

/-- Pure outer decoder reconstructing `g` from a serialized oracle transcript `rem`. -/
def decideOuterFn (G : ClockedOracleTransducer) (Wmax n : Nat) :
    Nat → Nat → Word → Word → Option Word
  | 0, _, gAcc, _ => some gAcc
  | m + 1, i, gAcc, rem =>
      let pkt := pairPacket (List.replicate n true) (List.replicate i true)
      let Q := G.mach.queryCount pkt
      match decideRoundFn G.mach Wmax pkt Q [] rem with
      | none => none
      | some (ans, rem') =>
          let b := decide (BinaryMachine.evaluate G.mach.p_dec (pairPacket pkt ans)
            (bmClock G.mach.cd G.mach.kd (pairPacket pkt ans)) = some true)
          decideOuterFn G Wmax n m (i + 1) (gAcc ++ [b]) rem'

/-- Pure specification of the clocked `P/OptP` decider combining decoded `g` with `pD`. -/
def optDecideFn (G : ClockedOracleTransducer) (pD : BinaryMachine.Program)
    (ctD ktD cwA kwA : Nat) (x a : Word) : Bool :=
  let n := x.length
  let mOut := G.outLen (List.replicate n true)
  let Lmax := G.mach.cL * (2 * n + mOut + 2) ^ G.mach.kL
  let Wmax := cwA * (Lmax + 1) ^ kwA
  match decideOuterFn G Wmax n mOut 0 [] a with
  | none => false
  | some g =>
      decide (BinaryMachine.evaluate pD (pairPacket x g) (bmClock ctD ktD (pairPacket x g)) =
        some true)

/-! ### Register Layout (`Fin 40`) & Modular `StackBlock` Gadgets -/

private abbrev ocPkt : Fin 40 := ⟨12, by omega⟩
private abbrev ocAns : Fin 40 := ⟨13, by omega⟩
private abbrev ocQuery : Fin 40 := ⟨14, by omega⟩
private abbrev ocArg : Fin 40 := ⟨15, by omega⟩
private abbrev ocSlot : Fin 40 := ⟨17, by omega⟩
private abbrev ocTmpRev : Fin 40 := ⟨18, by omega⟩
private abbrev ocCnt : Fin 40 := ⟨19, by omega⟩
private abbrev ocU : Fin 40 := ⟨20, by omega⟩
private abbrev ocUTmp : Fin 40 := ⟨21, by omega⟩
private abbrev ocX : Fin 40 := ⟨22, by omega⟩
private abbrev ocRem : Fin 40 := ⟨23, by omega⟩
private abbrev ocN : Fin 40 := ⟨24, by omega⟩
private abbrev ocI : Fin 40 := ⟨25, by omega⟩
private abbrev ocMCtr : Fin 40 := ⟨26, by omega⟩
private abbrev ocQCtr : Fin 40 := ⟨27, by omega⟩
private abbrev ocWMax : Fin 40 := ⟨28, by omega⟩
private abbrev ocErr : Fin 40 := ⟨29, by omega⟩
private abbrev ocGRev : Fin 40 := ⟨30, by omega⟩
private abbrev ocFlag : Fin 40 := ⟨31, by omega⟩
private abbrev ocBase : Fin 40 := ⟨32, by omega⟩
private abbrev ocPow : Fin 40 := ⟨33, by omega⟩
private abbrev ocScr1 : Fin 40 := ⟨34, by omega⟩
private abbrev ocScr2 : Fin 40 := ⟨35, by omega⟩
private abbrev ocOut1 : Fin 40 := ⟨36, by omega⟩
private abbrev ocOut2 : Fin 40 := ⟨37, by omega⟩
private abbrev ocAux1 : Fin 40 := ⟨38, by omega⟩
private abbrev ocAux2 : Fin 40 := ⟨39, by omega⟩

private def sbTouchFree {k : ℕ} (r : Fin k) : {m : ℕ} → StackBlock k m → Bool
  | _, .nop => true
  | _, .push r' _ => r != r'
  | _, .pop r' => r != r'
  | _, .retarget B _ => sbTouchFree r B
  | _, .seq A B => sbTouchFree r A && (List.finRange _).all (fun q => sbTouchFree r (B q))
  | _, .loop B => sbTouchFree r B

private lemma stackExec_touchFree {k : ℕ} (r : Fin k) :
    ∀ {m : ℕ} {B : StackBlock k m} {regs regs' : List Word} {q : Fin m} {s pk : ℕ},
      sbTouchFree r B = true → StackExec k B regs q regs' s pk →
      (hr : regs.length = k) →
      ∃ hr' : regs'.length = k, regs'[r.val]'(hr' ▸ r.isLt) = regs[r.val]'(hr ▸ r.isLt) := by
  intro m B regs regs' q s pk htf hex
  induction hex with
  | nop _ => intro hr; exact ⟨hr, rfl⟩
  | push r' b regs hlen =>
      intro hr
      dsimp [sbTouchFree] at htf
      have hne : r.val ≠ r'.val := fun h => by
        have : r = r' := Fin.ext h
        simp [this] at htf
      have hr' : (regs.set r'.val (b :: regs[r'.val])).length = k := by simp [hr]
      exact ⟨hr', by simp [List.getElem_set_ne hne.symm]⟩
  | pop_empty _ _ _ _ => intro hr; exact ⟨hr, rfl⟩
  | pop_cons r' regs hlen c tl _ =>
      intro hr
      dsimp [sbTouchFree] at htf
      have hne : r.val ≠ r'.val := fun h => by
        have : r = r' := Fin.ext h
        simp [this] at htf
      have hr' : (regs.set r'.val tl).length = k := by simp [hr]
      exact ⟨hr', by simp [List.getElem_set_ne hne.symm]⟩
  | retarget B f regs q regs' s pk _ ih => exact ih htf
  | seq A B regs q₁ regs₁ q₂ regs' s₁ pk₁ s₂ pk₂ _ _ ih₁ ih₂ =>
      intro hr
      dsimp [sbTouchFree] at htf
      rw [Bool.and_eq_true, List.all_eq_true] at htf
      rcases ih₁ htf.1 hr with ⟨hr₁, heq₁⟩
      rcases ih₂ (htf.2 q₁ (by simp)) hr₁ with ⟨hr₂, heq₂⟩
      exact ⟨hr₂, heq₂.trans heq₁⟩
  | loop_exit B regs regs' s pk _ ih => exact ih htf
  | loop_step B regs regs₁ regs' s₁ pk₁ s₂ pk₂ _ _ ih₁ ih₂ =>
      intro hr
      rcases ih₁ htf hr with ⟨hr₁, heq₁⟩
      rcases ih₂ htf hr₁ with ⟨hr₂, heq₂⟩
      exact ⟨hr₂, heq₂.trans heq₁⟩

private lemma sb_touchFree {k m : ℕ} {r : Fin k} {B : StackBlock k m}
    {st st' : SBState k} {q : Fin m} {bd : ℕ}
    (htf : sbTouchFree r B = true) (h : SB B st q st' bd) : st' r = st r := by
  rcases h with ⟨s, pk, _, hex⟩
  rcases stackExec_touchFree r htf hex (by simp) with ⟨_, heq⟩
  simpa using heq

private def sbPopSlot (Wmax : Nat) : StackBlock 40 2 :=
  let _ := Wmax
  sbSeq1 (sbCopyWord 40 ocWMax ocCnt ocFlag)
    (sbSeq2 (sbPopBits 40 ocCnt ocRem ocTmpRev ocFlag)
      (sbSeq1 (sbRevInto 40 ocTmpRev ocSlot) (sbRet 0))
      (sbRet 1))

private lemma sb_popSlot (Wmax : Nat) (st : SBState 40)
    (hW : st ocWMax = List.replicate Wmax true)
    (hCnt : st ocCnt = []) (hTmp : st ocTmpRev = []) (hSlot : st ocSlot = [])
    (hFlag : st ocFlag = []) :
    if Wmax ≤ (st ocRem).length then
      SB (sbPopSlot Wmax) st 0
        (sbUpd (sbUpd st ocRem ((st ocRem).drop Wmax)) ocSlot ((st ocRem).take Wmax))
        (16 * Wmax + 15)
    else
      ∃ st', SB (sbPopSlot Wmax) st 1 st' (16 * Wmax + 15) := by
  have e1 := sb_copyWord (k := 40) (src := ocWMax) (dst := ocCnt) (scr := ocFlag)
    (fin_ne rfl) (fin_ne rfl) (fin_ne rfl) st hFlag
  let s1 := sbUpd st ocCnt (st ocWMax ++ st ocCnt)
  have hs1_cnt : s1 ocCnt = List.replicate Wmax true := by
    dsimp [s1]; rw [sbUpd_self, hW, hCnt, List.append_nil]
  have hs1_flag : s1 ocFlag = [] := by
    dsimp [s1]; rw [upd_ne _ _ rfl, hFlag]
  have e2 := sb_popBits (k := 40) (rCnt := ocCnt) (rSrc := ocRem) (rDstRev := ocTmpRev)
    (rScr := ocFlag) (by decide) s1 hs1_flag
  have hlen : (s1 ocCnt).length = Wmax := by rw [hs1_cnt, List.length_replicate]
  have hs1_rem : s1 ocRem = st ocRem := by dsimp [s1]; rw [upd_ne _ _ rfl]
  have hs1_tmp : s1 ocTmpRev = [] := by dsimp [s1]; rw [upd_ne _ _ rfl, hTmp]
  rw [hlen, hs1_rem] at e2
  dsimp only [sbPopSlot]
  by_cases hle : Wmax ≤ (st ocRem).length
  · simp only [hle, ↓reduceIte] at e2 ⊢
    let s2 := sbUpd (sbUpd (sbUpd s1 ocCnt []) ocRem ((st ocRem).drop Wmax)) ocTmpRev
      (((st ocRem).take Wmax).reverse ++ s1 ocTmpRev)
    have e3 := sb_revInto (k := 40) (src := ocTmpRev) (dst := ocSlot) (fin_ne rfl) s2
    have hs3_eq : sbUpd (sbUpd s2 ocTmpRev []) ocSlot ((s2 ocTmpRev).reverse ++ s2 ocSlot) =
        sbUpd (sbUpd st ocRem ((st ocRem).drop Wmax)) ocSlot ((st ocRem).take Wmax) := by
      funext r
      by_cases h17 : r = ocSlot
      · rw [h17, sbUpd_self, sbUpd_self]
        have hs2_tmp : s2 ocTmpRev = ((st ocRem).take Wmax).reverse := by
          dsimp [s2]; rw [sbUpd_self, hs1_tmp, List.append_nil]
        have hs2_slot : s2 ocSlot = [] := by
          dsimp [s2, s1]
          rw [upd_ne _ _ rfl, upd_ne _ _ rfl,
            upd_ne _ _ rfl, upd_ne _ _ rfl, hSlot]
        rw [hs2_tmp, hs2_slot, List.reverse_reverse, List.append_nil]
      by_cases h23 : r = ocRem
      · rw [h23, upd_ne _ _ rfl, upd_ne _ _ rfl]
        dsimp [s2]; rw [upd_ne _ _ rfl, sbUpd_self, upd_ne _ _ rfl, sbUpd_self]
      by_cases h18 : r = ocTmpRev
      · rw [h18, upd_ne _ _ rfl, sbUpd_self, upd_ne _ _ rfl,
          upd_ne _ _ rfl, hTmp]
      by_cases h19 : r = ocCnt
      · rw [h19, upd_ne _ _ rfl, upd_ne _ _ rfl]
        dsimp [s2]; rw [upd_ne _ _ rfl, upd_ne _ _ rfl, sbUpd_self]
        rw [upd_ne _ _ rfl, upd_ne _ _ rfl, hCnt]
      rw [sbUpd_val_ne _ _ (fun h => h17 (Fin.ext h)), sbUpd_val_ne _ _ (fun h => h18 (Fin.ext h)),
        sbUpd_val_ne _ _ (fun h => h17 (Fin.ext h)), sbUpd_val_ne _ _ (fun h => h23 (Fin.ext h))]
      dsimp [s2, s1]
      rw [sbUpd_val_ne _ _ (fun h => h18 (Fin.ext h)), sbUpd_val_ne _ _ (fun h => h23 (Fin.ext h)),
        sbUpd_val_ne _ _ (fun h => h19 (Fin.ext h)), sbUpd_val_ne _ _ (fun h => h19 (Fin.ext h))]
    rw [hs3_eq] at e3
    have hs2_len : (s2 ocTmpRev).length = Wmax := by
      dsimp [s2]; rw [sbUpd_self, hs1_tmp, List.append_nil, List.length_reverse,
        List.length_take_of_le hle]
    rw [hs2_len] at e3
    have hW1 : (st ocWMax).length = Wmax := by rw [hW, List.length_replicate]
    rw [hW1] at e1
    exact sb_weaken (sb_seq1 e1 (sb_seq2_0 e2 (sb_seq1 e3 (sb_ret 0 _)))) (by omega)
  · simp only [hle, ↓reduceIte] at e2 ⊢
    have hW1 : (st ocWMax).length = Wmax := by rw [hW, List.length_replicate]
    rw [hW1] at e1
    exact ⟨_, sb_weaken (sb_seq1 e1 (sb_seq2_1 e2 (sb_ret 1 _))) (by omega)⟩

private def sbVerifyTrueSlot (pA : BinaryMachine.Program) (cwA kwA ctA ktA : Nat) :
    StackBlock 40 2 :=
  sbSeq1 (sbPolyP 40 cwA kwA 1 ocQuery ocCnt ocBase ocPow ocScr1 ocScr2)
    (sbSeq2 (sbPopBits 40 ocCnt ocSlot ocUTmp ocFlag)
      (sbSeq1 (sbRevInto 40 ocUTmp ocU)
        (sbSeq2 (sbAllFalseDestr 40 ocSlot ocFlag)
          (sbSeq1 (sbCopyWord 40 ocU ocArg ocFlag)
            (sbSeq1 (sbCopyWord 40 ocQuery ocArg ocFlag)
              (sbSeq3 (sbRunFuelBM pA ctA ktA 28 ocArg ocQuery)
                (sbSeq1 (sbClear 40 ocArg) (sbSeq1 (sbClear 40 ocU) (sbRet 1)))
                (sbRet 0) (sbRet 0))))
          (sbRet 0)))
      (sbRet 0))

private lemma sb_verifyTrueSlot (pA : BinaryMachine.Program) (cwA kwA ctA ktA : Nat) :
    ∃ C D : Nat, ∀ (Wmax : Nat) (st : SBState 40) (q slot : Word),
      st ocQuery = q → st ocSlot = slot → slot.length = Wmax →
      (∀ r : Fin 40, r.val < 12 → st r = []) →
      st ocArg = [] → st ocCnt = [] → st ocU = [] → st ocUTmp = [] →
      st ocFlag = [] → st ocBase = [] → st ocPow = [] → st ocScr1 = [] → st ocScr2 = [] →
      if cwA * (q.length + 1) ^ kwA ≤ slot.length then
        if slot.drop (cwA * (q.length + 1) ^ kwA) =
            List.replicate (slot.length - cwA * (q.length + 1) ^ kwA) false then
          if BinaryMachine.evaluate pA (q ++ slot.take (cwA * (q.length + 1) ^ kwA))
              (ctA * (q.length + 1) ^ ktA) = some true then
            SB (sbVerifyTrueSlot pA cwA kwA ctA ktA) st 1 (sbUpd st ocSlot [])
              (C * (q.length + Wmax + 2) ^ D)
          else ∃ st', SB (sbVerifyTrueSlot pA cwA kwA ctA ktA) st 0 st'
            (C * (q.length + Wmax + 2) ^ D) ∧ st' ocErr = st ocErr
        else ∃ st', SB (sbVerifyTrueSlot pA cwA kwA ctA ktA) st 0 st'
          (C * (q.length + Wmax + 2) ^ D) ∧ st' ocErr = st ocErr
      else ∃ st', SB (sbVerifyTrueSlot pA cwA kwA ctA ktA) st 0 st'
        (C * (q.length + Wmax + 2) ^ D) ∧ st' ocErr = st ocErr := by
  obtain ⟨Cp, Dp, hPoly⟩ := polyP40 cwA kwA 1 (by omega) ocQuery ocCnt ocBase ocPow ocScr1 ocScr2 rfl
  obtain ⟨Cb, Db, hBM⟩ := sb_runFuelBM_poly pA ctA ktA 28 ocArg ocQuery
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  let K := max (max Dp Db) (max kwA 1)
  let C := Cp + Cb * 2 ^ Db + 5 * cwA + 80
  refine ⟨C, K, fun Wmax st q slot hq hsl hsl_len hc0 h15 h19 h20 h21 h31 h32 h33 h34 h35 => ?_⟩
  let M := q.length + Wmax + 2
  have hM1 : 1 ≤ M := by dsimp [M]; omega
  have hM_lin : M ≤ M ^ K := by
    simpa using Nat.pow_le_pow_right hM1 (show 1 ≤ K by dsimp [K]; omega)
  have hM_one : 1 ≤ M ^ K := Nat.one_le_pow _ _ hM1
  have hM_dp : (q.length + 1) ^ Dp ≤ M ^ K :=
    le_trans (Nat.pow_le_pow_left (by dsimp [M]; omega) Dp)
      (Nat.pow_le_pow_right hM1 (le_trans (le_max_left _ _) (le_max_left _ _)))
  have hM_kw : (q.length + 1) ^ kwA ≤ M ^ K :=
    le_trans (Nat.pow_le_pow_left (by dsimp [M]; omega) kwA)
      (Nat.pow_le_pow_right hM1 (le_trans (le_max_left _ _) (le_max_right _ _)))
  have e1 := hPoly st h19 h32 h33 h34 h35
  rw [hq] at e1
  set wLen := cwA * (q.length + 1) ^ kwA
  let s1 := sbUpd st ocCnt (List.replicate wLen true)
  have hs1_flag : s1 ocFlag = [] := by dsimp [s1]; rw [upd_ne _ _ rfl, h31]
  have e2 := sb_popBits (k := 40) (rCnt := ocCnt) (rSrc := ocSlot) (rDstRev := ocUTmp)
    (rScr := ocFlag) (by decide) s1 hs1_flag
  have hs1_cnt : (s1 ocCnt).length = wLen := by dsimp [s1]; rw [sbUpd_self, List.length_replicate]
  have hs1_slot : s1 ocSlot = slot := by dsimp [s1]; rw [upd_ne _ _ rfl, hsl]
  have hs1_ut : s1 ocUTmp = [] := by dsimp [s1]; rw [upd_ne _ _ rfl, h21]
  rw [hs1_cnt, hs1_slot] at e2
  dsimp only [sbVerifyTrueSlot]
  by_cases hle : wLen ≤ slot.length
  · simp only [hle, ↓reduceIte] at e2 ⊢
    set u := slot.take wLen
    set z := slot.drop wLen
    let s2 := sbUpd (sbUpd (sbUpd s1 ocCnt []) ocSlot z) ocUTmp (u.reverse ++ s1 ocUTmp)
    have e3 := sb_revInto (k := 40) (src := ocUTmp) (dst := ocU) (fin_ne rfl) s2
    let s3 := sbUpd (sbUpd s2 ocUTmp []) ocU ((s2 ocUTmp).reverse ++ s2 ocU)
    have hs3_eq : s3 = sbUpd (sbUpd st ocSlot z) ocU u := by
      funext r
      dsimp [s3]
      by_cases h20' : r = ocU
      · rw [h20', sbUpd_self, sbUpd_self]
        have hu0 : s2 ocU = [] := by
          dsimp [s2, s1]
          rw [upd_ne _ _ rfl, upd_ne _ _ rfl,
            upd_ne _ _ rfl, upd_ne _ _ rfl, h20]
        have hut : s2 ocUTmp = u.reverse := by
          dsimp [s2]; rw [sbUpd_self, hs1_ut, List.append_nil]
        rw [hut, hu0, List.reverse_reverse, List.append_nil]
      by_cases h17' : r = ocSlot
      · rw [h17', upd_ne _ _ rfl, upd_ne _ _ rfl,
          upd_ne _ _ rfl, sbUpd_self]
        dsimp [s2]; rw [upd_ne _ _ rfl, sbUpd_self]
      by_cases h21' : r = ocUTmp
      · rw [h21', upd_ne _ _ rfl, sbUpd_self,
          upd_ne _ _ rfl, upd_ne _ _ rfl, h21]
      by_cases h19' : r = ocCnt
      · rw [h19', upd_ne _ _ rfl, upd_ne _ _ rfl,
          upd_ne _ _ rfl, upd_ne _ _ rfl]
        dsimp [s2, s1]; rw [upd_ne _ _ rfl, upd_ne _ _ rfl,
          sbUpd_self, h19]
      rw [sbUpd_val_ne _ _ (fun h => h20' (Fin.ext h)), sbUpd_val_ne _ _ (fun h => h21' (Fin.ext h)),
        sbUpd_val_ne _ _ (fun h => h20' (Fin.ext h)), sbUpd_val_ne _ _ (fun h => h17' (Fin.ext h))]
      dsimp [s2, s1]
      rw [sbUpd_val_ne _ _ (fun h => h21' (Fin.ext h)), sbUpd_val_ne _ _ (fun h => h17' (Fin.ext h)),
        sbUpd_val_ne _ _ (fun h => h19' (Fin.ext h)), sbUpd_val_ne _ _ (fun h => h19' (Fin.ext h))]
    change SB _ s2 0 s3 _ at e3
    rw [hs3_eq] at e3
    have hs2_len : (s2 ocUTmp).length = wLen := by
      dsimp [s2]; rw [sbUpd_self, hs1_ut, List.append_nil, List.length_reverse,
        List.length_take_of_le hle]
    rw [hs2_len] at e3
    let s4 := sbUpd (sbUpd st ocSlot z) ocU u
    have hs4_flag : s4 ocFlag = [] := by
      dsimp [s4]; rw [upd_ne _ _ rfl, upd_ne _ _ rfl, h31]
    have e4 := sb_allFalseDestr (k := 40) (rIn := ocSlot) (rFlag := ocFlag) (fin_ne rfl) s4 hs4_flag
    have hs4_slot : s4 ocSlot = z := by
      dsimp [s4]; rw [upd_ne _ _ rfl, sbUpd_self]
    have hs4_fin : sbUpd s4 ocSlot [] = sbUpd (sbUpd st ocSlot []) ocU u := by
      funext r
      by_cases h20' : r = ocU
      · rw [h20', sbUpd_self]; dsimp [s4]; rw [upd_ne _ _ rfl, sbUpd_self]
      by_cases h17' : r = ocSlot
      · rw [h17', sbUpd_self, upd_ne _ _ rfl, sbUpd_self]
      rw [sbUpd_val_ne _ _ (fun h => h17' (Fin.ext h)), sbUpd_val_ne _ _ (fun h => h20' (Fin.ext h))]
      dsimp [s4]
      rw [sbUpd_val_ne _ _ (fun h => h20' (Fin.ext h)), sbUpd_val_ne _ _ (fun h => h17' (Fin.ext h)),
        sbUpd_val_ne _ _ (fun h => h17' (Fin.ext h))]
    rw [hs4_slot, hs4_fin] at e4
    have hz_len : z.length = slot.length - wLen := List.length_drop
    rw [hz_len] at e4
    have hw_bd : wLen ≤ Wmax := by omega
    by_cases hz : z = List.replicate (slot.length - wLen) false
    · simp only [hz, decide_true, ↓reduceIte] at e4 ⊢
      let s5 := sbUpd (sbUpd st ocSlot []) ocU u
      have hs5_flag : s5 ocFlag = [] := by
        dsimp [s5]; rw [upd_ne _ _ rfl, upd_ne _ _ rfl, h31]
      have e5 := sb_copyWord (k := 40) (src := ocU) (dst := ocArg) (scr := ocFlag)
        (fin_ne rfl) (fin_ne rfl) (fin_ne rfl) s5 hs5_flag
      have hs5_u : s5 ocU = u := by dsimp [s5]; rw [sbUpd_self]
      have hs5_arg : s5 ocArg = [] := by
        dsimp [s5]; rw [upd_ne _ _ rfl, upd_ne _ _ rfl, h15]
      rw [hs5_u, hs5_arg, List.append_nil] at e5
      let s6 := sbUpd s5 ocArg u
      have hs6_flag : s6 ocFlag = [] := by
        dsimp [s6]; rw [upd_ne _ _ rfl, hs5_flag]
      have e6 := sb_copyWord (k := 40) (src := ocQuery) (dst := ocArg) (scr := ocFlag)
        (fin_ne rfl) (fin_ne rfl) (fin_ne rfl) s6 hs6_flag
      have hs6_q : s6 ocQuery = q := by
        dsimp [s6, s5]; rw [upd_ne _ _ rfl, upd_ne _ _ rfl,
          upd_ne _ _ rfl, hq]
      have hs6_arg : s6 ocArg = u := by dsimp [s6]; rw [sbUpd_self]
      rw [hs6_q, hs6_arg] at e6
      let s7 := sbUpd s6 ocArg (q ++ u)
      have e7 := hBM s7 (fun r hr => by
        dsimp [s7, s6, s5]
        rw [upd_lt12 _ _ ‹_ < 12› rfl, upd_lt12 _ _ ‹_ < 12› rfl,
          upd_lt12 _ _ ‹_ < 12› rfl, upd_lt12 _ _ ‹_ < 12› rfl]
        exact hc0 r hr)
      have hs7_arg : s7 ocArg = q ++ u := by dsimp [s7]; rw [sbUpd_self]
      have hs7_q : s7 ocQuery = q := by dsimp [s7]; rw [upd_ne _ _ rfl, hs6_q]
      rw [hs7_arg, hs7_q] at e7
      have hbm_bd : Cb * ((q ++ u).length + q.length + 2) ^ Db ≤ Cb * 2 ^ Db * M ^ K := by
        have hu_le : u.length ≤ Wmax := by
          have hu_l : u.length = wLen := List.length_take_of_le hle
          omega
        have hlen1 : (q ++ u).length + q.length + 2 ≤ 2 * M ^ 1 := by
          simp only [List.length_append, Nat.pow_one]; dsimp [M]; omega
        exact mul_pow_scale_le hM1 hlen1
          (by simp only [Nat.one_mul]; exact le_trans (le_max_right _ _) (le_max_left _ _))
      have hC_bd : Cp * (q.length + 1) ^ Dp + (5 * wLen + 5 +
          (3 * u.length + 2 + (3 * (slot.length - wLen) + 5 + (7 * u.length + 5 +
          (7 * q.length + 5 + (Cb * ((q ++ u).length + q.length + 2) ^ Db +
          (2 * (q ++ u).length + 2 + (2 * u.length + 2 + 1)))))))) ≤ C * M ^ K := by
        have hcp : Cp * (q.length + 1) ^ Dp ≤ Cp * M ^ K := Nat.mul_le_mul_left Cp hM_dp
        have hu_le : u.length ≤ Wmax := by
          have hu_l : u.length = wLen := List.length_take_of_le hle
          omega
        have hw_M : wLen ≤ M := by dsimp [M]; omega
        have hlin : 5 * wLen + 5 + (3 * u.length + 2 + (3 * (slot.length - wLen) + 5 +
            (7 * u.length + 5 + (7 * q.length + 5 + (2 * (q ++ u).length + 2 + (2 * u.length + 2 + 1)))))) ≤
            80 * M ^ K := by
          have h0 : 5 * wLen + 5 + (3 * u.length + 2 + (3 * (slot.length - wLen) + 5 +
              (7 * u.length + 5 + (7 * q.length + 5 + (2 * (q ++ u).length + 2 + (2 * u.length + 2 + 1)))))) ≤
              80 * M := by
            simp only [List.length_append]; dsimp [M]; omega
          exact lin_scale_le h0 hM_lin
        have hsum : Cp * M ^ K + Cb * 2 ^ Db * M ^ K + 80 * M ^ K ≤ C * M ^ K := by
          have hleC : Cp + Cb * 2 ^ Db + 80 ≤ C := by dsimp [C]; omega
          calc Cp * M ^ K + Cb * 2 ^ Db * M ^ K + 80 * M ^ K
              = (Cp + Cb * 2 ^ Db + 80) * M ^ K := by ring
            _ ≤ C * M ^ K := Nat.mul_le_mul_right _ hleC
        omega
      have hs7_len : (s7 ocArg).length = (q ++ u).length := by rw [hs7_arg]
      have hs7_qlen : (s7 ocQuery).length = q.length := by rw [hs7_q]
      have e_ca := sb_clear ocArg s7
      let s8 := sbUpd s7 ocArg []
      have e_cu := sb_clear ocU s8
      let s9 := sbUpd s8 ocU []
      have hs9_eq : s9 = sbUpd st ocSlot [] := by
        funext r
        dsimp [s9, s8, s7, s6, s5]
        by_cases h17' : r = ocSlot
        · rw [h17', upd_ne _ _ rfl, upd_ne _ _ rfl,
            upd_ne _ _ rfl, upd_ne _ _ rfl,
            upd_ne _ _ rfl, sbUpd_self]
        by_cases h20' : r = ocU
        · rw [h20', sbUpd_self, upd_ne _ _ rfl]; exact h20.symm
        by_cases h15' : r = ocArg
        · rw [h15', upd_ne _ _ rfl, sbUpd_self,
            upd_ne _ _ rfl]; exact h15.symm
        rw [sbUpd_val_ne _ _ (fun h => h20' (Fin.ext h)),
          sbUpd_val_ne _ _ (fun h => h15' (Fin.ext h)),
          sbUpd_val_ne _ _ (fun h => h15' (Fin.ext h)),
          sbUpd_val_ne _ _ (fun h => h15' (Fin.ext h)),
          sbUpd_val_ne _ _ (fun h => h20' (Fin.ext h)),
          sbUpd_val_ne _ _ (fun h => h17' (Fin.ext h))]
      have hs8_u : (s8 ocU).length = u.length := by
        dsimp [s8, s7, s6, s5]; rw [upd_ne _ _ rfl, upd_ne _ _ rfl,
          upd_ne _ _ rfl, sbUpd_self]
      by_cases hev : BinaryMachine.evaluate pA (q ++ u) (ctA * (q.length + 1) ^ ktA) = some true
      · simp only [hev, ↓reduceIte] at e7 ⊢
        have htot : SB (sbVerifyTrueSlot pA cwA kwA ctA ktA) st 1 s9
            (Cp * (q.length + 1) ^ Dp + (5 * wLen + 5 + (3 * wLen + 2 + (3 * (slot.length - wLen) + 5 +
              (7 * u.length + 5 + (7 * q.length + 5 + (Cb * ((q ++ u).length + q.length + 2) ^ Db +
              (2 * (s7 ocArg).length + 2 + (2 * (s8 ocU).length + 2 + 1))))))))) :=
          sb_seq1 e1 (sb_seq2_0 e2 (sb_seq1 e3 (sb_seq2_0 e4 (sb_seq1 e5 (sb_seq1 e6
            (sb_seq3_0 (B₁ := sbRet (0 : Fin 2)) (B₂ := sbRet (0 : Fin 2)) e7
              (sb_seq1 e_ca (sb_seq1 e_cu (sb_ret (1 : Fin 2) _)))))))))
        rw [hs9_eq, hs7_len, hs8_u] at htot
        have hu_w : u.length = wLen := List.length_take_of_le hle
        rw [← hu_w] at hC_bd htot
        dsimp [M] at hC_bd ⊢
        exact sb_weaken htot (by omega)
      · simp only [hev, ↓reduceIte] at ⊢
        cases hev' : BinaryMachine.evaluate pA (q ++ u) (ctA * (q.length + 1) ^ ktA) with
        | none =>
            rw [hev'] at e7; dsimp only at e7
            have htot : SB (sbVerifyTrueSlot pA cwA kwA ctA ktA) st 0 s7
                (Cp * (q.length + 1) ^ Dp + (5 * wLen + 5 + (3 * wLen + 2 + (3 * (slot.length - wLen) + 5 +
                  (7 * u.length + 5 + (7 * q.length + 5 +
                    (Cb * ((q ++ u).length + q.length + 2) ^ Db + 1))))))) :=
              sb_seq1 e1 (sb_seq2_0 e2 (sb_seq1 e3 (sb_seq2_0 e4 (sb_seq1 e5 (sb_seq1 e6
                (sb_seq3_2 e7 (sb_ret (0 : Fin 2) _)))))))
            have hu_w : u.length = wLen := List.length_take_of_le hle
            rw [← hu_w] at hC_bd htot
            dsimp [M] at hC_bd ⊢
            refine ⟨_, sb_weaken htot (by omega), ?_⟩
            dsimp [s7, s6, s5]
            rw [upd_ne _ _ rfl, upd_ne _ _ rfl,
              upd_ne _ _ rfl, upd_ne _ _ rfl]
        | some b =>
            cases b
            · rw [hev'] at e7; dsimp only at e7
              have htot : SB (sbVerifyTrueSlot pA cwA kwA ctA ktA) st 0 s7
                  (Cp * (q.length + 1) ^ Dp + (5 * wLen + 5 + (3 * wLen + 2 + (3 * (slot.length - wLen) + 5 +
                    (7 * u.length + 5 + (7 * q.length + 5 +
                      (Cb * ((q ++ u).length + q.length + 2) ^ Db + 1))))))) :=
                sb_seq1 e1 (sb_seq2_0 e2 (sb_seq1 e3 (sb_seq2_0 e4 (sb_seq1 e5 (sb_seq1 e6
                  (sb_seq3_1 e7 (sb_ret (0 : Fin 2) _)))))))
              have hu_w : u.length = wLen := List.length_take_of_le hle
              rw [← hu_w] at hC_bd htot
              dsimp [M] at hC_bd ⊢
              refine ⟨_, sb_weaken htot (by omega), ?_⟩
              dsimp [s7, s6, s5]
              rw [upd_ne _ _ rfl, upd_ne _ _ rfl,
                upd_ne _ _ rfl, upd_ne _ _ rfl]
            · exact absurd hev' hev
    · simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte] at e4 ⊢
      have hcost : Cp * (q.length + 1) ^ Dp + (5 * wLen + 5 +
          (3 * wLen + 2 + (3 * (slot.length - wLen) + 5 + 1))) ≤ C * M ^ K := by
        have hcp : Cp * (q.length + 1) ^ Dp ≤ Cp * M ^ K := Nat.mul_le_mul_left Cp hM_dp
        have hw_M : wLen ≤ M := by dsimp [M]; omega
        have hslotM : slot.length ≤ M := by dsimp [M]; omega
        have hdiff : slot.length - wLen ≤ M := by omega
        have hlin : 5 * wLen + 5 + (3 * wLen + 2 + (3 * (slot.length - wLen) + 5 + 1)) ≤
            80 * M ^ K :=
          lin_scale_le (by dsimp [M]; omega) hM_lin
        have hsum : Cp * M ^ K + 80 * M ^ K ≤ C * M ^ K := by
          have hleC : Cp + 80 ≤ C := by dsimp [C]; omega
          calc Cp * M ^ K + 80 * M ^ K = (Cp + 80) * M ^ K := by ring
            _ ≤ C * M ^ K := Nat.mul_le_mul_right _ hleC
        omega
      have htot : SB (sbVerifyTrueSlot pA cwA kwA ctA ktA) st 0 _
          (Cp * (q.length + 1) ^ Dp + (5 * wLen + 5 + (3 * wLen + 2 + (3 * (slot.length - wLen) + 5 + 1)))) :=
        sb_seq1 e1 (sb_seq2_0 e2 (sb_seq1 e3 (sb_seq2_1 e4 (sb_ret (0 : Fin 2) _))))
      refine ⟨_, sb_weaken htot hcost, ?_⟩
      rw [upd_ne _ _ rfl, upd_ne _ _ rfl]
  · simp only [hle, ↓reduceIte] at e2 ⊢
    have hcost : Cp * (q.length + 1) ^ Dp + (5 * wLen + 5 + 1) ≤ C * M ^ K := by
      have hcp : Cp * (q.length + 1) ^ Dp ≤ Cp * M ^ K := Nat.mul_le_mul_left Cp hM_dp
      have hw_kw : wLen ≤ cwA * M ^ K := Nat.mul_le_mul_left cwA hM_kw
      have hlin : 5 * wLen + 6 ≤ (5 * cwA + 80) * M ^ K := by
        have hmul : (5 * cwA + 80) * M ^ K = 5 * (cwA * M ^ K) + 80 * M ^ K := by ring
        omega
      have hsum : Cp * M ^ K + (5 * cwA + 80) * M ^ K ≤ C * M ^ K := by
        have hleC : Cp + (5 * cwA + 80) ≤ C := by dsimp [C]; omega
        calc Cp * M ^ K + (5 * cwA + 80) * M ^ K = (Cp + (5 * cwA + 80)) * M ^ K := by ring
          _ ≤ C * M ^ K := Nat.mul_le_mul_right _ hleC
      omega
    have htot : SB (sbVerifyTrueSlot pA cwA kwA ctA ktA) st 0 _
        (Cp * (q.length + 1) ^ Dp + (5 * wLen + 5 + 1)) :=
      sb_seq1 e1 (sb_seq2_1 e2 (sb_ret (0 : Fin 2) _))
    refine ⟨_, sb_weaken htot hcost, ?_⟩
    rw [upd_ne _ _ rfl, upd_ne _ _ rfl,
      upd_ne _ _ rfl]
    dsimp [s1]; rw [upd_ne _ _ rfl]

private def sbVerifySlot (pA : BinaryMachine.Program) (cwA kwA ctA ktA : Nat) :
    StackBlock 40 2 :=
  let onFalse : StackBlock 40 2 :=
    sbSeq2 (sbPopSlot 0)
      (sbSeq2 (sbAllFalseDestr 40 ocSlot ocFlag)
        (sbSeq1 (sbClear 40 ocQuery) (sbSeq1 (.push ocAns false) (sbRet 1)))
        (sbRet 0))
      (sbRet 0)
  let onTrue : StackBlock 40 2 :=
    sbSeq2 (sbPopSlot 0)
      (sbSeq2 (sbVerifyTrueSlot pA cwA kwA ctA ktA)
        (sbRet 0)
        (sbSeq1 (sbClear 40 ocQuery) (sbSeq1 (.push ocAns true) (sbRet 1))))
      (sbRet 0)
  sbIfPop ocRem (sbRet 0) onFalse onTrue

private lemma sb_verifySlot (pA : BinaryMachine.Program) (cwA kwA ctA ktA : Nat) :
    ∃ C D : Nat, ∀ (Wmax : Nat) (st : SBState 40) (q rem : Word),
      st ocQuery = q → st ocRem = rem → st ocWMax = List.replicate Wmax true →
      (∀ r : Fin 40, r.val < 12 → st r = []) →
      st ocArg = [] → st ocSlot = [] → st ocTmpRev = [] → st ocCnt = [] →
      st ocU = [] → st ocUTmp = [] → st ocFlag = [] →
      st ocBase = [] → st ocPow = [] → st ocScr1 = [] → st ocScr2 = [] →
      match verifySlotFn pA cwA kwA ctA ktA Wmax q rem with
      | some (y, rem') =>
          SB (sbVerifySlot pA cwA kwA ctA ktA) st 1
            (sbUpd (sbUpd (sbUpd st ocRem rem') ocQuery []) ocAns (y :: st ocAns))
            (C * (q.length + Wmax + 2) ^ D)
      | none =>
          ∃ st', SB (sbVerifySlot pA cwA kwA ctA ktA) st 0 st'
            (C * (q.length + Wmax + 2) ^ D) ∧ st' ocErr = st ocErr := by
  obtain ⟨Ct, Dt, hTrue⟩ := sb_verifyTrueSlot pA cwA kwA ctA ktA
  let D := max Dt 1
  let C := Ct + 30
  refine ⟨C, D, fun Wmax st q rem hq hrem hW hc0 h15 h17 h18 h19 h20 h21 h31 h32 h33 h34 h35 => ?_⟩
  let M := q.length + Wmax + 2
  have hM1 : 1 ≤ M := by dsimp [M]; omega
  have hM_lin : M ≤ M ^ D := by
    simpa using Nat.pow_le_pow_right hM1 (show 1 ≤ D by dsimp [D]; omega)
  have hM_one : 1 ≤ M ^ D := Nat.one_le_pow _ _ hM1
  have hM_dt : M ^ Dt ≤ M ^ D := Nat.pow_le_pow_right hM1 (le_max_left _ _)
  have hC_t : ∀ n : Nat, n ≤ 28 * M →
      Ct * M ^ Dt + n ≤ C * M ^ D := fun n hn => by
    have h1 : Ct * M ^ Dt ≤ Ct * M ^ D := Nat.mul_le_mul_left Ct hM_dt
    have h2 : n ≤ 30 * M ^ D := lin_scale_le (by omega) hM_lin
    have hsum : Ct * M ^ D + 30 * M ^ D = C * M ^ D := by dsimp [C]; ring
    omega
  have hC_lin : ∀ n : Nat, n ≤ 28 * M → n ≤ C * M ^ D := fun n hn => by
    have := hC_t n hn; omega
  dsimp only [sbVerifySlot]
  cases rem with
  | nil =>
      simp only [verifySlotFn]
      exact ⟨st, sb_weaken (sb_ifPop_empty hrem (sb_ret 0 st)) (hC_lin _ (by dsimp [M]; omega)), rfl⟩
  | cons y rest =>
      let s0 := sbUpd st ocRem rest
      have hs0_W : s0 ocWMax = List.replicate Wmax true := by
        dsimp [s0]; rw [upd_ne _ _ rfl, hW]
      have hs0_19 : s0 ocCnt = [] := by dsimp [s0]; rw [upd_ne _ _ rfl, h19]
      have hs0_18 : s0 ocTmpRev = [] := by dsimp [s0]; rw [upd_ne _ _ rfl, h18]
      have hs0_17 : s0 ocSlot = [] := by dsimp [s0]; rw [upd_ne _ _ rfl, h17]
      have hs0_31 : s0 ocFlag = [] := by dsimp [s0]; rw [upd_ne _ _ rfl, h31]
      have ep := sb_popSlot Wmax s0 hs0_W hs0_19 hs0_18 hs0_17 hs0_31
      have hs0_rem : s0 ocRem = rest := by dsimp [s0]; rw [sbUpd_self]
      rw [hs0_rem] at ep
      dsimp only [verifySlotFn]
      by_cases hlen : rest.length < Wmax
      · have hle : ¬ Wmax ≤ rest.length := by omega
        simp only [hle, ↓reduceIte] at ep
        simp only [hlen, ↓reduceIte]
        rcases ep with ⟨sBad, hsBad⟩
        have hsBad_err : sBad ocErr = s0 ocErr :=
          sb_touchFree (show sbTouchFree ocErr (sbPopSlot Wmax) = true by dsimp [sbPopSlot]; decide) hsBad
        have hs0_err : s0 ocErr = st ocErr := by dsimp [s0]; rw [upd_ne _ _ rfl]
        cases y
        · exact ⟨sBad, sb_weaken (sb_ifPop_false hrem (sb_seq2_1 hsBad (sb_ret 0 _)))
            (hC_lin _ (by dsimp [M]; omega)), hsBad_err.trans hs0_err⟩
        · exact ⟨sBad, sb_weaken (sb_ifPop_true hrem (sb_seq2_1 hsBad (sb_ret 0 _)))
            (hC_lin _ (by dsimp [M]; omega)), hsBad_err.trans hs0_err⟩
      · have hle : Wmax ≤ rest.length := by omega
        simp only [hle, ↓reduceIte] at ep
        rw [ite_eq_right hlen]
        set slot := rest.take Wmax
        set rem' := rest.drop Wmax
        let s1 := sbUpd (sbUpd s0 ocRem rem') ocSlot slot
        have hsl_len : slot.length = Wmax := List.length_take_of_le hle
        have hs1_fin : sbUpd (sbUpd s1 ocSlot []) ocQuery [] =
            sbUpd (sbUpd st ocRem rem') ocQuery [] := by
          funext r
          by_cases h14' : r = ocQuery
          · rw [h14', sbUpd_self, sbUpd_self]
          by_cases h17' : r = ocSlot
          · rw [h17', upd_ne _ _ rfl, sbUpd_self,
              upd_ne _ _ rfl, upd_ne _ _ rfl, h17]
          by_cases h23' : r = ocRem
          · rw [h23', upd_ne _ _ rfl, upd_ne _ _ rfl,
              upd_ne _ _ rfl]
            dsimp [s1]; rw [upd_ne _ _ rfl, sbUpd_self, sbUpd_self]
          rw [sbUpd_val_ne _ _ (fun h => h14' (Fin.ext h)),
            sbUpd_val_ne _ _ (fun h => h17' (Fin.ext h)),
            sbUpd_val_ne _ _ (fun h => h14' (Fin.ext h)),
            sbUpd_val_ne _ _ (fun h => h23' (Fin.ext h))]
          dsimp [s1, s0]
          rw [sbUpd_val_ne _ _ (fun h => h17' (Fin.ext h)),
            sbUpd_val_ne _ _ (fun h => h23' (Fin.ext h)),
            sbUpd_val_ne _ _ (fun h => h23' (Fin.ext h))]
        cases y
        · simp only [↓reduceIte]
          have hs1_flag : s1 ocFlag = [] := by
            dsimp [s1]; rw [upd_ne _ _ rfl, upd_ne _ _ rfl, hs0_31]
          have ef := sb_allFalseDestr (k := 40) (rIn := ocSlot) (rFlag := ocFlag) (fin_ne rfl) s1 hs1_flag
          have hs1_slot : s1 ocSlot = slot := by dsimp [s1]; rw [sbUpd_self]
          rw [hs1_slot, hsl_len] at ef
          by_cases hzf : slot = List.replicate Wmax false
          · simp only [hzf, beq_self_eq_true, decide_true, ↓reduceIte] at ef ⊢
            have ec := sb_clear ocQuery (sbUpd s1 ocSlot [])
            have epush := sb_push ocAns false (sbUpd (sbUpd s1 ocSlot []) ocQuery [])
            have h_ans : sbUpd (sbUpd s1 ocSlot []) ocQuery [] ocAns = st ocAns := by
              dsimp [s1, s0]; rw [upd_ne _ _ rfl, upd_ne _ _ rfl,
                upd_ne _ _ rfl, upd_ne _ _ rfl, upd_ne _ _ rfl]
            have h_qlen : (sbUpd s1 ocSlot [] ocQuery).length = q.length := by
              dsimp [s1, s0]; rw [upd_ne _ _ rfl, upd_ne _ _ rfl,
                upd_ne _ _ rfl, upd_ne _ _ rfl, hq]
            rw [h_ans] at epush
            rw [hs1_fin] at ec epush
            rw [h_qlen] at ec
            exact sb_weaken (sb_ifPop_false hrem (sb_seq2_0 ep (sb_seq2_0 ef
              (sb_seq1 ec (sb_seq1 epush (sb_ret (1 : Fin 2) _)))))) (hC_lin _ (by dsimp [M]; omega))
          · have hbeq : (slot == List.replicate Wmax false) = false := beq_false_of_ne hzf
            simp only [hzf, hbeq, decide_false, Bool.false_eq_true, ↓reduceIte] at ef ⊢
            refine ⟨_, sb_weaken (sb_ifPop_false hrem (sb_seq2_0 ep (sb_seq2_1 ef (sb_ret (0 : Fin 2) _))))
              (hC_lin _ (by dsimp [M]; omega)), ?_⟩
            dsimp [s1, s0]; rw [upd_ne _ _ rfl, upd_ne _ _ rfl,
              upd_ne _ _ rfl, upd_ne _ _ rfl]
        · simp only [Bool.true_eq_false, ↓reduceIte]
          have et := hTrue Wmax s1 q slot
            (by dsimp [s1, s0]; rw [upd_ne _ _ rfl, upd_ne _ _ rfl,
              upd_ne _ _ rfl, hq])
            (by dsimp [s1]; rw [sbUpd_self]) hsl_len
            (fun r hr => by
              dsimp [s1, s0]
              rw [upd_lt12 _ _ ‹_ < 12› rfl,
                upd_lt12 _ _ ‹_ < 12› rfl,
                upd_lt12 _ _ ‹_ < 12› rfl]
              exact hc0 r hr)
            (by dsimp [s1, s0]; rw [upd_ne _ _ rfl, upd_ne _ _ rfl,
              upd_ne _ _ rfl, h15])
            (by dsimp [s1]; rw [upd_ne _ _ rfl, upd_ne _ _ rfl, hs0_19])
            (by dsimp [s1, s0]; rw [upd_ne _ _ rfl, upd_ne _ _ rfl,
              upd_ne _ _ rfl, h20])
            (by dsimp [s1, s0]; rw [upd_ne _ _ rfl, upd_ne _ _ rfl,
              upd_ne _ _ rfl, h21])
            hs0_31
            (by dsimp [s1, s0]; rw [upd_ne _ _ rfl, upd_ne _ _ rfl,
              upd_ne _ _ rfl, h32])
            (by dsimp [s1, s0]; rw [upd_ne _ _ rfl, upd_ne _ _ rfl,
              upd_ne _ _ rfl, h33])
            (by dsimp [s1, s0]; rw [upd_ne _ _ rfl, upd_ne _ _ rfl,
              upd_ne _ _ rfl, h34])
            (by dsimp [s1, s0]; rw [upd_ne _ _ rfl, upd_ne _ _ rfl,
              upd_ne _ _ rfl, h35])
          rw [hsl_len] at et
          have hs1_err : s1 ocErr = st ocErr := by
            dsimp [s1, s0]; rw [upd_ne _ _ rfl, upd_ne _ _ rfl,
              upd_ne _ _ rfl]
          set wLen := cwA * (q.length + 1) ^ kwA
          by_cases hwl : wLen ≤ Wmax
          · have hwl' : ¬ slot.length < wLen := by omega
            simp only [hwl, ↓reduceIte] at et
            simp only [hwl', ↓reduceIte]
            by_cases hz : slot.drop wLen = List.replicate (Wmax - wLen) false
            · have hz_eq : (slot.drop wLen == List.replicate (slot.drop wLen).length false) = true := by
                rw [beq_iff_eq, List.length_drop, hsl_len, hz]
              simp only [hz, ↓reduceIte] at et
              simp only [hz_eq, ↓reduceIte]
              by_cases hev : BinaryMachine.evaluate pA (q ++ slot.take wLen)
                  (ctA * (q.length + 1) ^ ktA) = some true
              · simp only [hev, ↓reduceIte] at et ⊢
                have ec := sb_clear ocQuery (sbUpd s1 ocSlot [])
                have epush := sb_push ocAns true (sbUpd (sbUpd s1 ocSlot []) ocQuery [])
                have h_ans : sbUpd (sbUpd s1 ocSlot []) ocQuery [] ocAns = st ocAns := by
                  dsimp [s1, s0]; rw [upd_ne _ _ rfl, upd_ne _ _ rfl,
                    upd_ne _ _ rfl, upd_ne _ _ rfl,
                    upd_ne _ _ rfl]
                have h_qlen : (sbUpd s1 ocSlot [] ocQuery).length = q.length := by
                  dsimp [s1, s0]; rw [upd_ne _ _ rfl, upd_ne _ _ rfl,
                    upd_ne _ _ rfl, upd_ne _ _ rfl, hq]
                rw [h_ans] at epush
                rw [hs1_fin] at ec epush
                rw [h_qlen] at ec
                refine sb_weaken (sb_ifPop_true hrem (sb_seq2_0 ep (sb_seq2_1 et
                  (sb_seq1 ec (sb_seq1 epush (sb_ret (1 : Fin 2) _)))))) ?_
                have hct := hC_t (16 * Wmax + 2 * q.length + 25) (by dsimp [M]; omega)
                dsimp [M] at hct ⊢; omega
              · simp only [hev, ↓reduceIte] at et
                rw [ite_eq_right hev]
                rcases et with ⟨sBad, hsBad, hsBad_err⟩
                refine ⟨sBad, sb_weaken (sb_ifPop_true hrem (sb_seq2_0 ep
                  (sb_seq2_0 hsBad (sb_ret (0 : Fin 2) _)))) ?_, hsBad_err.trans hs1_err⟩
                have hct := hC_t (16 * Wmax + 18) (by dsimp [M]; omega)
                dsimp [M] at hct ⊢; omega
            · have hz_ne : (slot.drop wLen == List.replicate (slot.drop wLen).length false) = false := by
                rw [beq_false_of_ne]; intro heq
                apply hz; simpa [hsl_len] using heq
              simp only [hz, ↓reduceIte] at et
              rw [ite_eq_right (by intro h; rw [hz_ne] at h; cases h)]
              rcases et with ⟨sBad, hsBad, hsBad_err⟩
              refine ⟨sBad, sb_weaken (sb_ifPop_true hrem (sb_seq2_0 ep
                (sb_seq2_0 hsBad (sb_ret (0 : Fin 2) _)))) ?_, hsBad_err.trans hs1_err⟩
              have hct := hC_t (16 * Wmax + 18) (by dsimp [M]; omega)
              dsimp [M] at hct ⊢; omega
          · have hwl' : slot.length < wLen := by omega
            simp only [hwl, ↓reduceIte] at et
            simp only [hwl', ↓reduceIte]
            rcases et with ⟨sBad, hsBad, hsBad_err⟩
            refine ⟨sBad, sb_weaken (sb_ifPop_true hrem (sb_seq2_0 ep
              (sb_seq2_0 hsBad (sb_ret (0 : Fin 2) _)))) ?_, hsBad_err.trans hs1_err⟩
            have hct := hC_t (16 * Wmax + 18) (by dsimp [M]; omega)
            dsimp [M] at hct ⊢; omega

private lemma verifySlotFn_length_le {pA : BinaryMachine.Program} {cwA kwA ctA ktA Wmax : Nat}
    {q rem : Word} {y : Bool} {rem' : Word}
    (h : verifySlotFn pA cwA kwA ctA ktA Wmax q rem = some (y, rem')) :
    rem'.length ≤ rem.length := by
  cases rem with
  | nil => simp [verifySlotFn] at h
  | cons b rest =>
      dsimp [verifySlotFn] at h
      split_ifs at h <;> simp only [Option.some.injEq, Prod.mk.injEq] at h
      · rcases h with ⟨_, rfl⟩
        rw [List.length_drop, List.length_cons]; omega
      · rcases h with ⟨_, rfl⟩
        rw [List.length_drop, List.length_cons]; omega

private lemma verifyRoundFn_bounds {M : ClockedOracleMachine} {pA : BinaryMachine.Program}
    {cwA kwA ctA ktA Wmax : Nat} {pkt : Word} :
    ∀ {r : Nat} {ansFwd rem ansEnd remEnd : Word},
      verifyRoundFn M pA cwA kwA ctA ktA Wmax pkt r ansFwd rem = some (ansEnd, remEnd) →
      ansEnd.length = ansFwd.length + r ∧ remEnd.length ≤ rem.length
  | 0, ansFwd, rem, ansEnd, remEnd, h => by
      simp only [verifyRoundFn, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨by simp, le_rfl⟩
  | r + 1, ansFwd, rem, ansEnd, remEnd, h => by
      dsimp [verifyRoundFn] at h
      cases hs : verifySlotFn pA cwA kwA ctA ktA Wmax
          (bmBuildQuery M.p_qcont M.p_qbit M.cq M.kq (M.maxQueryLen pkt) pkt ansFwd) rem with
      | none => rw [hs] at h; cases h
      | some yr =>
          rcases yr with ⟨y, rem1⟩
          rw [hs] at h
          rcases verifyRoundFn_bounds h with ⟨ha, hr⟩
          refine ⟨?_, le_trans hr (verifySlotFn_length_le hs)⟩
          simp only [List.length_append, List.length_singleton] at ha
          omega

private def sbVerifyRoundStep (M : ClockedOracleMachine) (pA : BinaryMachine.Program)
    (cwA kwA ctA ktA : Nat) : StackBlock 40 2 :=
  let stepBody : StackBlock 40 2 :=
    sbSeq1 (sbBuildQuery M 17) (sbVerifySlot pA cwA kwA ctA ktA)
  sbIfPop ocQCtr (sbSeq1 (.push ocErr true) (sbRet 0)) stepBody stepBody

private def sbVerifyRound (M : ClockedOracleMachine) (pA : BinaryMachine.Program)
    (cwA kwA ctA ktA : Nat) : StackBlock 40 2 :=
  sbSeq1 (.loop (sbVerifyRoundStep M pA cwA kwA ctA ktA))
    (sbIfPop ocErr (sbRet 0) (sbRet 0) (sbRet 1))

private lemma sb_verifyRound_loop (M : ClockedOracleMachine) (pA : BinaryMachine.Program)
    (cwA kwA ctA ktA : Nat) :
    ∃ C D : Nat, ∀ (Wmax r : Nat) (st : SBState 40) (pkt ansFwd rem : Word) (M0 : Nat),
      st ocPkt = pkt → st ocAns = ansFwd.reverse → st ocRem = rem →
      (st ocQCtr).length = r → st ocWMax = List.replicate Wmax true → st ocErr = [] →
      (∀ i : Fin 40, i.val < 12 → st i = []) →
      st ocQuery = [] → st ocArg = [] → st ocSlot = [] → st ocTmpRev = [] →
      st ocCnt = [] → st ocU = [] → st ocUTmp = [] →
      st ocFlag = [] → st ocBase = [] → st ocPow = [] → st ocScr1 = [] → st ocScr2 = [] →
      M.cL * (pkt.length + 1) ^ M.kL + pkt.length + Wmax + rem.length + ansFwd.length + r + 2 ≤ M0 →
      match verifyRoundFn M pA cwA kwA ctA ktA Wmax pkt r ansFwd rem with
      | some (ansEnd, remEnd) =>
          SB (.loop (sbVerifyRoundStep M pA cwA kwA ctA ktA)) st 0
            (sbUpd (sbUpd (sbUpd (sbUpd st ocQCtr []) ocRem remEnd) ocAns ansEnd.reverse)
              ocErr [true])
            ((r + 1) * (C * M0 ^ D))
      | none =>
          ∃ st', SB (.loop (sbVerifyRoundStep M pA cwA kwA ctA ktA)) st 0 st'
            ((r + 1) * (C * M0 ^ D)) ∧ st' ocErr = [] := by
  obtain ⟨Cq, Dq, hBuild⟩ := sb_buildQuery M 17
  obtain ⟨Cs, Ds, hSlot⟩ := sb_verifySlot pA cwA kwA ctA ktA
  let D := max Dq Ds
  let C := Cq + Cs + 8
  refine ⟨C, D, fun Wmax r => ?_⟩
  induction r with
  | zero =>
      intro st pkt ansFwd rem M0 hpkt hans hrem hr _ herr _ _ _ _ _ _ _ _ _ _ _ _ _ hM0
      simp only [List.length_eq_zero_iff] at hr
      simp only [verifyRoundFn]
      have hcost : 3 ≤ C * M0 ^ D := by
        have hpow : 1 ≤ M0 ^ D := Nat.one_le_pow _ _ (by omega)
        have h8 : 8 * 1 ≤ (Cq + Cs + 8) * M0 ^ D := Nat.mul_le_mul (by omega) hpow
        dsimp [C]; omega
      have e_exit : SB (sbVerifyRoundStep M pA cwA kwA ctA ktA) st 0
          (sbUpd st ocErr (true :: st ocErr)) 3 :=
        sb_ifPop_empty hr (sb_seq1 (sb_push ocErr true st) (sb_ret 0 _))
      have heq : sbUpd (sbUpd (sbUpd (sbUpd st ocQCtr []) ocRem rem) ocAns ansFwd.reverse)
          ocErr [true] = sbUpd st ocErr (true :: st ocErr) := by
        funext i
        by_cases h29 : i = ocErr
        · rw [h29, sbUpd_self, sbUpd_self, herr]
        by_cases h13 : i = ocAns
        · rw [h13, upd_ne _ _ rfl, sbUpd_self, upd_ne _ _ rfl, hans]
        by_cases h23 : i = ocRem
        · rw [h23, upd_ne _ _ rfl, upd_ne _ _ rfl, sbUpd_self,
            upd_ne _ _ rfl, hrem]
        by_cases h27 : i = ocQCtr
        · rw [h27, upd_ne _ _ rfl, upd_ne _ _ rfl,
            upd_ne _ _ rfl, sbUpd_self, upd_ne _ _ rfl, hr]
        rw [sbUpd_val_ne _ _ (fun h => h29 (Fin.ext h)),
          sbUpd_val_ne _ _ (fun h => h13 (Fin.ext h)),
          sbUpd_val_ne _ _ (fun h => h23 (Fin.ext h)),
          sbUpd_val_ne _ _ (fun h => h27 (Fin.ext h)),
          sbUpd_val_ne _ _ (fun h => h29 (Fin.ext h))]
      rw [heq]
      simpa using sb_weaken (sb_loop_exit e_exit) hcost
  | succ r ih =>
      intro st pkt ansFwd rem M0 hpkt hans hrem hr hW herr hc0 h14 h15 h17 h18 h19 h20 h21
        h31 h32 h33 h34 h35 hM0
      cases hqctr : st ocQCtr with
      | nil => rw [hqctr] at hr; simp at hr
      | cons hd tl =>
          have htl : tl.length = r := by rw [hqctr, List.length_cons] at hr; omega
          let s0 := sbUpd st ocQCtr tl
          have hs0_ans : s0 ocAns = ansFwd.reverse := by
            dsimp [s0]; rw [upd_ne _ _ rfl, hans]
          have hs0_pkt : s0 ocPkt = pkt := by
            dsimp [s0]; rw [upd_ne _ _ rfl, hpkt]
          have eb := hBuild s0 ansFwd hs0_ans
            (fun i hi => by
              dsimp [s0]; rw [upd_lt12 _ _ ‹_ < 12› rfl]; exact hc0 i hi)
            (by dsimp [s0]; rw [upd_ne _ _ rfl]; exact h14)
            (by dsimp [s0]; rw [upd_ne _ _ rfl]; exact h15)
            (by dsimp [s0]; rw [upd_ne _ _ rfl]; exact h17)
            (by dsimp [s0]; rw [upd_ne _ _ rfl]; exact h18)
            (by dsimp [s0]; rw [upd_ne _ _ rfl]; exact h19)
            (by dsimp [s0]; rw [upd_ne _ _ rfl]; exact h20)
            (by dsimp [s0]; rw [upd_ne _ _ rfl]; exact h21)
          rw [hs0_pkt] at eb
          set L := M.cL * (pkt.length + 1) ^ M.kL
          set q := bmBuildQuery M.p_qcont M.p_qbit M.cq M.kq L pkt ansFwd
          let s1 := sbUpd s0 ocQuery q
          have es := hSlot Wmax s1 q rem (by dsimp [s1]; rw [sbUpd_self])
            (by dsimp [s1, s0]; rw [upd_ne _ _ rfl, upd_ne _ _ rfl, hrem])
            (by dsimp [s1, s0]; rw [upd_ne _ _ rfl, upd_ne _ _ rfl, hW])
            (fun i hi => by
              dsimp [s1, s0]
              rw [upd_lt12 _ _ ‹_ < 12› rfl,
                upd_lt12 _ _ ‹_ < 12› rfl]
              exact hc0 i hi)
            (by dsimp [s1, s0]; rw [upd_ne _ _ rfl, upd_ne _ _ rfl, h15])
            (by dsimp [s1, s0]; rw [upd_ne _ _ rfl, upd_ne _ _ rfl, h17])
            (by dsimp [s1, s0]; rw [upd_ne _ _ rfl, upd_ne _ _ rfl, h18])
            (by dsimp [s1, s0]; rw [upd_ne _ _ rfl, upd_ne _ _ rfl, h19])
            (by dsimp [s1, s0]; rw [upd_ne _ _ rfl, upd_ne _ _ rfl, h20])
            (by dsimp [s1, s0]; rw [upd_ne _ _ rfl, upd_ne _ _ rfl, h21])
            (by dsimp [s1, s0]; rw [upd_ne _ _ rfl, upd_ne _ _ rfl, h31])
            (by dsimp [s1, s0]; rw [upd_ne _ _ rfl, upd_ne _ _ rfl, h32])
            (by dsimp [s1, s0]; rw [upd_ne _ _ rfl, upd_ne _ _ rfl, h33])
            (by dsimp [s1, s0]; rw [upd_ne _ _ rfl, upd_ne _ _ rfl, h34])
            (by dsimp [s1, s0]; rw [upd_ne _ _ rfl, upd_ne _ _ rfl, h35])
          have hq_le : q.length ≤ L := bmBuildQuery_length_le _ _ _ _ _ _ _
          have h1M : 1 ≤ M0 := by omega
          have hstep_bd : 1 + (Cq * (pkt.length + ansFwd.length + 2) ^ Dq +
              Cs * (q.length + Wmax + 2) ^ Ds) ≤ C * M0 ^ D := by
            have hq1 : Cq * (pkt.length + ansFwd.length + 2) ^ Dq ≤ Cq * M0 ^ D := by
              have hb : pkt.length + ansFwd.length + 2 ≤ M0 := by omega
              exact le_trans (Nat.mul_le_mul_left Cq (Nat.pow_le_pow_left hb Dq))
                (Nat.mul_le_mul_left Cq (Nat.pow_le_pow_right h1M (le_max_left _ _)))
            have hs1 : Cs * (q.length + Wmax + 2) ^ Ds ≤ Cs * M0 ^ D := by
              have hb : q.length + Wmax + 2 ≤ M0 := by omega
              exact le_trans (Nat.mul_le_mul_left Cs (Nat.pow_le_pow_left hb Ds))
                (Nat.mul_le_mul_left Cs (Nat.pow_le_pow_right h1M (le_max_right _ _)))
            have hone : 1 ≤ M0 ^ D := Nat.one_le_pow _ _ h1M
            have hsum : Cq * M0 ^ D + Cs * M0 ^ D + 8 * M0 ^ D = C * M0 ^ D := by dsimp [C]; ring
            omega
          dsimp only [verifyRoundFn]
          have hL_eq : M.maxQueryLen pkt = L := rfl
          rw [hL_eq]
          cases hvs : verifySlotFn pA cwA kwA ctA ktA Wmax q rem with
          | none =>
              rw [hvs] at es; dsimp only at es
              dsimp only
              rcases es with ⟨sBad, hsBad, hsBad_err⟩
              have e_step : SB (sbVerifyRoundStep M pA cwA kwA ctA ktA) st 0 sBad (C * M0 ^ D) := by
                have e_raw : SB (sbVerifyRoundStep M pA cwA kwA ctA ktA) st 0 sBad
                    (1 + (Cq * (pkt.length + ansFwd.length + 2) ^ Dq + Cs * (q.length + Wmax + 2) ^ Ds)) := by
                  cases hd
                  · exact sb_ifPop_false hqctr (sb_seq1 eb hsBad)
                  · exact sb_ifPop_true hqctr (sb_seq1 eb hsBad)
                exact sb_weaken e_raw hstep_bd
              have hmult : C * M0 ^ D ≤ (r + 1 + 1) * (C * M0 ^ D) :=
                Nat.le_mul_of_pos_left _ (by omega)
              refine ⟨sBad, sb_weaken (sb_loop_exit e_step) hmult, ?_⟩
              rw [hsBad_err]
              dsimp [s1, s0]
              rw [upd_ne _ _ rfl, upd_ne _ _ rfl, herr]
          | some yr =>
              rcases yr with ⟨y, rem'⟩
              rw [hvs] at es; dsimp only at es
              dsimp only
              let s2 := sbUpd (sbUpd (sbUpd s1 ocRem rem') ocQuery []) ocAns (y :: s1 ocAns)
              have hs2_ans : s2 ocAns = (ansFwd ++ [y]).reverse := by
                dsimp [s2, s1, s0]
                rw [sbUpd_self, upd_ne _ _ rfl, upd_ne _ _ rfl,
                  hans, List.reverse_append]
                rfl
              have hs2_pkt : s2 ocPkt = pkt := by
                dsimp [s2, s1, s0]
                rw [upd_ne _ _ rfl, upd_ne _ _ rfl,
                  upd_ne _ _ rfl, upd_ne _ _ rfl,
                  upd_ne _ _ rfl, hpkt]
              have hs2_rem : s2 ocRem = rem' := by
                dsimp [s2]; rw [upd_ne _ _ rfl, upd_ne _ _ rfl, sbUpd_self]
              have hs2_qctr : s2 ocQCtr = tl := by
                dsimp [s2, s1, s0]
                rw [upd_ne _ _ rfl, upd_ne _ _ rfl,
                  upd_ne _ _ rfl, upd_ne _ _ rfl, sbUpd_self]
              have hs2_wmax : s2 ocWMax = List.replicate Wmax true := by
                dsimp [s2, s1, s0]
                rw [upd_ne _ _ rfl, upd_ne _ _ rfl,
                  upd_ne _ _ rfl, upd_ne _ _ rfl,
                  upd_ne _ _ rfl, hW]
              have hs2_err : s2 ocErr = [] := by
                dsimp [s2, s1, s0]
                rw [upd_ne _ _ rfl, upd_ne _ _ rfl,
                  upd_ne _ _ rfl, upd_ne _ _ rfl,
                  upd_ne _ _ rfl, herr]
              have hrem'_le : rem'.length ≤ rem.length := verifySlotFn_length_le hvs
              have hM0' : M.cL * (pkt.length + 1) ^ M.kL + pkt.length + Wmax +
                  rem'.length + (ansFwd ++ [y]).length + r + 2 ≤ M0 := by
                simp only [List.length_append, List.length_singleton]; omega
              have hs2_other : ∀ i : Fin 40,
                  [13, 14, 23, 27].any (Nat.beq i.val) = false → s2 i = st i := by
                intro i hi
                simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_false_iff] at hi
                rcases hi with ⟨h13i, h14i, h23i, h27i⟩
                dsimp [s2, s1, s0]
                rw [upd_ne _ _ h13i, upd_ne _ _ h14i, upd_ne _ _ h23i,
                  upd_ne _ _ h14i, upd_ne _ _ h27i]
              have hih := ih s2 pkt (ansFwd ++ [y]) rem' M0 hs2_pkt hs2_ans hs2_rem
                (by rw [hs2_qctr]; exact htl) hs2_wmax hs2_err
                (fun i hi => by rw [hs2_other i (bmem_lt12 hi rfl)]; exact hc0 i hi)
                (by dsimp [s2]; rw [upd_ne _ _ rfl, sbUpd_self])
                ((hs2_other ocArg rfl).trans h15) ((hs2_other ocSlot rfl).trans h17)
                ((hs2_other ocTmpRev rfl).trans h18) ((hs2_other ocCnt rfl).trans h19)
                ((hs2_other ocU rfl).trans h20) ((hs2_other ocUTmp rfl).trans h21)
                ((hs2_other ocFlag rfl).trans h31) ((hs2_other ocBase rfl).trans h32)
                ((hs2_other ocPow rfl).trans h33) ((hs2_other ocScr1 rfl).trans h34)
                ((hs2_other ocScr2 rfl).trans h35) hM0'
              have e_step : SB (sbVerifyRoundStep M pA cwA kwA ctA ktA) st 1 s2 (C * M0 ^ D) := by
                have e_raw : SB (sbVerifyRoundStep M pA cwA kwA ctA ktA) st 1 s2
                    (1 + (Cq * (pkt.length + ansFwd.length + 2) ^ Dq + Cs * (q.length + Wmax + 2) ^ Ds)) := by
                  cases hd
                  · exact sb_ifPop_false hqctr (sb_seq1 eb es)
                  · exact sb_ifPop_true hqctr (sb_seq1 eb es)
                exact sb_weaken e_raw hstep_bd
              cases hvr : verifyRoundFn M pA cwA kwA ctA ktA Wmax pkt r (ansFwd ++ [y]) rem' with
              | none =>
                  rw [hvr] at hih; dsimp only at hih
                  dsimp only
                  rcases hih with ⟨sBad, hsBad, hsBad_err⟩
                  refine ⟨sBad, ?_, hsBad_err⟩
                  have hcomb := sb_loop_step e_step hsBad
                  have hsum : C * M0 ^ D + (r + 1) * (C * M0 ^ D) =
                      (r + 1 + 1) * (C * M0 ^ D) := by ring
                  rwa [hsum] at hcomb
              | some res =>
                  rcases res with ⟨ansEnd, remEnd⟩
                  rw [hvr] at hih; dsimp only at hih
                  dsimp only
                  have hs2_eq : sbUpd (sbUpd (sbUpd (sbUpd s2 ocQCtr []) ocRem remEnd)
                        ocAns ansEnd.reverse) ocErr [true] =
                      sbUpd (sbUpd (sbUpd (sbUpd st ocQCtr []) ocRem remEnd)
                        ocAns ansEnd.reverse) ocErr [true] := by
                    funext i
                    by_cases h29 : i = ocErr
                    · rw [h29, sbUpd_self, sbUpd_self]
                    by_cases h13 : i = ocAns
                    · rw [h13, upd_ne _ _ rfl, sbUpd_self,
                        upd_ne _ _ rfl, sbUpd_self]
                    by_cases h23 : i = ocRem
                    · rw [h23, upd_ne _ _ rfl, upd_ne _ _ rfl, sbUpd_self,
                        upd_ne _ _ rfl, upd_ne _ _ rfl, sbUpd_self]
                    by_cases h27 : i = ocQCtr
                    · rw [h27, upd_ne _ _ rfl, upd_ne _ _ rfl,
                        upd_ne _ _ rfl, sbUpd_self, upd_ne _ _ rfl,
                        upd_ne _ _ rfl, upd_ne _ _ rfl, sbUpd_self]
                    rw [sbUpd_val_ne _ _ (fun h => h29 (Fin.ext h)),
                      sbUpd_val_ne _ _ (fun h => h13 (Fin.ext h)),
                      sbUpd_val_ne _ _ (fun h => h23 (Fin.ext h)),
                      sbUpd_val_ne _ _ (fun h => h27 (Fin.ext h)),
                      sbUpd_val_ne _ _ (fun h => h29 (Fin.ext h)),
                      sbUpd_val_ne _ _ (fun h => h13 (Fin.ext h)),
                      sbUpd_val_ne _ _ (fun h => h23 (Fin.ext h)),
                      sbUpd_val_ne _ _ (fun h => h27 (Fin.ext h))]
                    dsimp [s2, s1, s0]
                    by_cases h14' : i = ocQuery
                    · rw [h14', upd_ne _ _ rfl, sbUpd_self, h14]
                    · rw [sbUpd_val_ne _ _ (fun h => h13 (Fin.ext h)),
                        sbUpd_val_ne _ _ (fun h => h14' (Fin.ext h)),
                        sbUpd_val_ne _ _ (fun h => h23 (Fin.ext h)),
                        sbUpd_val_ne _ _ (fun h => h14' (Fin.ext h)),
                        sbUpd_val_ne _ _ (fun h => h27 (Fin.ext h))]
                  rw [hs2_eq] at hih
                  have hcomb := sb_loop_step e_step hih
                  have hsum : C * M0 ^ D + (r + 1) * (C * M0 ^ D) =
                      (r + 1 + 1) * (C * M0 ^ D) := by ring
                  rwa [hsum] at hcomb

private lemma sb_verifyRound (M : ClockedOracleMachine) (pA : BinaryMachine.Program)
    (cwA kwA ctA ktA : Nat) :
    ∃ C D : Nat, ∀ (Wmax r : Nat) (st : SBState 40) (pkt ansFwd rem : Word),
      st ocPkt = pkt → st ocAns = ansFwd.reverse → st ocRem = rem →
      (st ocQCtr).length = r → st ocWMax = List.replicate Wmax true → st ocErr = [] →
      (∀ i : Fin 40, i.val < 12 → st i = []) →
      st ocQuery = [] → st ocArg = [] → st ocSlot = [] → st ocTmpRev = [] →
      st ocCnt = [] → st ocU = [] → st ocUTmp = [] →
      st ocFlag = [] → st ocBase = [] → st ocPow = [] → st ocScr1 = [] → st ocScr2 = [] →
      match verifyRoundFn M pA cwA kwA ctA ktA Wmax pkt r ansFwd rem with
      | some (ansEnd, remEnd) =>
          SB (sbVerifyRound M pA cwA kwA ctA ktA) st 1
            (sbUpd (sbUpd (sbUpd st ocQCtr []) ocRem remEnd) ocAns ansEnd.reverse)
            (C * (pkt.length + Wmax + rem.length + ansFwd.length + r + 2) ^ D)
      | none =>
          ∃ st', SB (sbVerifyRound M pA cwA kwA ctA ktA) st 0 st'
            (C * (pkt.length + Wmax + rem.length + ansFwd.length + r + 2) ^ D) ∧ st' ocErr = [] := by
  obtain ⟨Cl, Dl, hLoop⟩ := sb_verifyRound_loop M pA cwA kwA ctA ktA
  let D := 1 + max M.kL 1 * Dl + 1
  let C := Cl * (M.cL + 1) ^ Dl + 8
  refine ⟨C, D, fun Wmax r st pkt ansFwd rem hpkt hans hrem hr hW herr hc0
      h14 h15 h17 h18 h19 h20 h21 h31 h32 h33 h34 h35 => ?_⟩
  let B := pkt.length + Wmax + rem.length + ansFwd.length + r + 2
  let M0 := (M.cL + 1) * B ^ (max M.kL 1)
  have hB1 : 1 ≤ B := by dsimp [B]; omega
  have hB_lin : B ≤ B ^ (max M.kL 1) := by
    simpa using Nat.pow_le_pow_right hB1 (le_max_right M.kL 1)
  have hL_bd : M.cL * (pkt.length + 1) ^ M.kL ≤ M.cL * B ^ (max M.kL 1) := by
    have hpB : pkt.length + 1 ≤ B := by dsimp [B]; omega
    exact le_trans (Nat.mul_le_mul_left M.cL (Nat.pow_le_pow_left hpB M.kL))
      (Nat.mul_le_mul_left M.cL (Nat.pow_le_pow_right hB1 (le_max_left M.kL 1)))
  have hM0_bd : M.cL * (pkt.length + 1) ^ M.kL + pkt.length + Wmax +
      rem.length + ansFwd.length + r + 2 ≤ M0 := by
    have h1 : B ≤ B ^ (max M.kL 1) := hB_lin
    have hmul : (M.cL + 1) * B ^ (max M.kL 1) =
        M.cL * B ^ (max M.kL 1) + B ^ (max M.kL 1) := by ring
    dsimp [M0, B] at hL_bd h1 hmul ⊢
    omega
  have hl := hLoop Wmax r st pkt ansFwd rem M0 hpkt hans hrem hr hW herr hc0
    h14 h15 h17 h18 h19 h20 h21 h31 h32 h33 h34 h35 hM0_bd
  have hcost : (r + 1) * (Cl * M0 ^ Dl) + 2 ≤ C * B ^ D := by
    have hM0_pow : M0 ^ Dl ≤ (M.cL + 1) ^ Dl * B ^ (max M.kL 1 * Dl) := by
      dsimp [M0]; rw [Nat.mul_pow, ← Nat.pow_mul]
    have hpow_le : B ^ (max M.kL 1 * Dl) ≤ B ^ (1 + max M.kL 1 * Dl) :=
      Nat.pow_le_pow_right hB1 (by omega)
    have hrB : r + 1 ≤ B := by dsimp [B]; omega
    have h1pow : 1 ≤ B ^ (1 + max M.kL 1 * Dl) := Nat.one_le_pow _ _ hB1
    have hstep1 : Cl * M0 ^ Dl ≤ Cl * (M.cL + 1) ^ Dl * B ^ (1 + max M.kL 1 * Dl) := by
      calc Cl * M0 ^ Dl ≤ Cl * ((M.cL + 1) ^ Dl * B ^ (max M.kL 1 * Dl)) :=
            Nat.mul_le_mul_left Cl hM0_pow
        _ = Cl * (M.cL + 1) ^ Dl * B ^ (max M.kL 1 * Dl) := by ring
        _ ≤ Cl * (M.cL + 1) ^ Dl * B ^ (1 + max M.kL 1 * Dl) :=
            Nat.mul_le_mul_left _ hpow_le
    have hstep2 : (r + 1) * (Cl * M0 ^ Dl) ≤
        B * (Cl * (M.cL + 1) ^ Dl * B ^ (1 + max M.kL 1 * Dl)) :=
      Nat.mul_le_mul hrB hstep1
    have hBexp : B * (Cl * (M.cL + 1) ^ Dl * B ^ (1 + max M.kL 1 * Dl)) =
        Cl * (M.cL + 1) ^ Dl * B ^ D := by
      have hp : B * B ^ (1 + max M.kL 1 * Dl) = B ^ D := by
        dsimp [D]; rw [Nat.pow_succ]; ring
      calc B * (Cl * (M.cL + 1) ^ Dl * B ^ (1 + max M.kL 1 * Dl))
          = Cl * (M.cL + 1) ^ Dl * (B * B ^ (1 + max M.kL 1 * Dl)) := by ring
        _ = Cl * (M.cL + 1) ^ Dl * B ^ D := by rw [hp]
    have hBD : 1 ≤ B ^ D := Nat.one_le_pow _ _ hB1
    have h2 : 2 ≤ 8 * B ^ D := by omega
    have hsum : Cl * (M.cL + 1) ^ Dl * B ^ D + 8 * B ^ D = C * B ^ D := by
      dsimp [C]; ring
    omega
  dsimp only [sbVerifyRound]
  cases hvr : verifyRoundFn M pA cwA kwA ctA ktA Wmax pkt r ansFwd rem with
  | none =>
      rw [hvr] at hl; dsimp only at hl
      rcases hl with ⟨sBad, hsBad, hsBad_err⟩
      refine ⟨sBad, sb_weaken (sb_seq1 hsBad (sb_ifPop_empty hsBad_err (sb_ret 0 sBad)))
        (by omega), hsBad_err⟩
  | some res =>
      rcases res with ⟨ansEnd, remEnd⟩
      rw [hvr] at hl; dsimp only at hl
      let sEnd := sbUpd (sbUpd (sbUpd st ocQCtr []) ocRem remEnd) ocAns ansEnd.reverse
      have hsEnd_err : (sbUpd sEnd ocErr [true]) ocErr = true :: [] := by rw [sbUpd_self]
      have ep := sb_ifPop_true (B0 := sbRet (0 : Fin 2)) (Bf := sbRet (0 : Fin 2))
        hsEnd_err (sb_ret (1 : Fin 2) (sbUpd (sbUpd sEnd ocErr [true]) ocErr []))
      have hclean : sbUpd (sbUpd sEnd ocErr [true]) ocErr [] = sEnd := by
        funext i
        by_cases h29 : i = ocErr
        · rw [h29, sbUpd_self]
          dsimp [sEnd]
          rw [upd_ne _ _ rfl, upd_ne _ _ rfl,
            upd_ne _ _ rfl, herr]
        · rw [sbUpd_val_ne _ _ (fun h => h29 (Fin.ext h)),
            sbUpd_val_ne _ _ (fun h => h29 (Fin.ext h))]
      rw [hclean] at ep
      exact sb_weaken (sb_seq1 hl ep) hcost

private def sbVerifyOuterStep (G : ClockedOracleTransducer) (pA : BinaryMachine.Program)
    (cwA kwA ctA ktA : Nat) : StackBlock 40 2 :=
  let stepBody : StackBlock 40 2 :=
    sbSeq1 (sbPackPair 40 ocN ocI ocPkt ocFlag)
      (sbSeq1 (sbPolyP 40 G.mach.cQ G.mach.kQ 1 ocPkt ocQCtr ocBase ocPow ocScr1 ocScr2)
        (sbSeq2 (sbVerifyRound G.mach pA cwA kwA ctA ktA)
          (sbRet 0)
          (sbSeq1 (sbClear 40 ocAns)
            (sbSeq1 (sbClear 40 ocPkt)
              (sbSeq1 (.push ocI true) (sbRet 1))))))
  sbIfPop ocMCtr (sbSeq1 (.push ocErr true) (sbRet 0)) stepBody stepBody

private def sbVerifyOuter (G : ClockedOracleTransducer) (pA : BinaryMachine.Program)
    (cwA kwA ctA ktA : Nat) : StackBlock 40 2 :=
  sbSeq1 (.loop (sbVerifyOuterStep G pA cwA kwA ctA ktA))
    (sbIfPop ocErr (sbRet 0) (sbRet 0) (sbRet 1))

private lemma sb_verifyOuter_loop (G : ClockedOracleTransducer) (pA : BinaryMachine.Program)
    (cwA kwA ctA ktA : Nat) :
    ∃ C D : Nat, ∀ (Wmax n m i : Nat) (st : SBState 40) (rem : Word) (M0 : Nat),
      st ocN = List.replicate n true → st ocI = List.replicate i true →
      (st ocMCtr).length = m → st ocRem = rem →
      st ocWMax = List.replicate Wmax true → st ocErr = [] →
      (∀ r : Fin 40, r.val < 12 → st r = []) →
      st ocPkt = [] → st ocAns = [] → st ocQuery = [] → st ocArg = [] →
      st ocSlot = [] → st ocTmpRev = [] → st ocCnt = [] → st ocU = [] →
      st ocUTmp = [] → st ocQCtr = [] → st ocFlag = [] →
      st ocBase = [] → st ocPow = [] → st ocScr1 = [] → st ocScr2 = [] →
      n + (i + m) + Wmax + rem.length + 2 ≤ M0 →
      match verifyOuterFn G pA cwA kwA ctA ktA Wmax n m i rem with
      | some remEnd =>
          ∃ st', SB (.loop (sbVerifyOuterStep G pA cwA kwA ctA ktA)) st 0 st'
            ((m + 1) * (C * M0 ^ D)) ∧ st' ocRem = remEnd ∧ st' ocErr = [true] ∧
            st' ocFlag = []
      | none =>
          ∃ st', SB (.loop (sbVerifyOuterStep G pA cwA kwA ctA ktA)) st 0 st'
            ((m + 1) * (C * M0 ^ D)) ∧ st' ocErr = [] := by
  obtain ⟨Cp, Dp, hPoly⟩ := polyP40 G.mach.cQ G.mach.kQ 1 (by omega) ocPkt ocQCtr ocBase ocPow ocScr1 ocScr2 rfl
  obtain ⟨Cr, Dr, hRound⟩ := sb_verifyRound G.mach pA cwA kwA ctA ktA
  let K := max Dp (max (max G.mach.kQ 1 * Dr + Dr) (max G.mach.kQ 1))
  let C := Cp * 4 ^ Dp + Cr * (4 + G.mach.cQ * 4 ^ G.mach.kQ) ^ Dr + 4 * G.mach.cQ * 4 ^ G.mach.kQ + 100
  refine ⟨C, K, fun Wmax n m => ?_⟩
  induction m with
  | zero =>
      intro i st rem M0 _ _ hm hrem _ herr _ _ _ _ _ _ _ _ _ _ _ h31 _ _ _ _ hM0
      simp only [List.length_eq_zero_iff] at hm
      simp only [verifyOuterFn]
      have hcost : 3 ≤ C * M0 ^ K := by
        have h1 : 1 ≤ M0 := by omega
        have hpow : 1 ≤ M0 ^ K := Nat.one_le_pow _ _ h1
        have h100 : 100 ≤ C := by dsimp [C]; omega
        calc 3 ≤ 100 * M0 ^ K := by omega
          _ ≤ C * M0 ^ K := Nat.mul_le_mul_right _ h100
      have e_exit : SB (sbVerifyOuterStep G pA cwA kwA ctA ktA) st 0
          (sbUpd st ocErr (true :: st ocErr)) 3 :=
        sb_ifPop_empty hm (sb_seq1 (sb_push ocErr true st) (sb_ret 0 _))
      exact ⟨_, sb_weaken (sb_loop_exit e_exit) (by simpa using hcost),
        by rw [upd_ne _ _ rfl, hrem],
        by rw [sbUpd_self, herr],
        by rw [upd_ne _ _ rfl, h31]⟩
  | succ m ih =>
      intro i st rem M0 hn hi hm hrem hW herr hc0 h12 h13 h14 h15 h17 h18 h19 h20
        h21 h27 h31 h32 h33 h34 h35 hM0
      cases hmctr : st ocMCtr with
      | nil => rw [hmctr] at hm; simp at hm
      | cons hd tl =>
          have htl : tl.length = m := by rw [hmctr, List.length_cons] at hm; omega
          let s0 := sbUpd st ocMCtr tl
          have hs0_pkt : s0 ocPkt = [] := by dsimp [s0]; rw [upd_ne _ _ rfl, h12]
          have hs0_flag : s0 ocFlag = [] := by dsimp [s0]; rw [upd_ne _ _ rfl, h31]
          have hs0_n : s0 ocN = List.replicate n true := by
            dsimp [s0]; rw [upd_ne _ _ rfl, hn]
          have hs0_i : s0 ocI = List.replicate i true := by
            dsimp [s0]; rw [upd_ne _ _ rfl, hi]
          have e1 := sb_packPair (k := 40) (u := ocN) (r_v := ocI) (out := ocPkt) (scr := ocFlag)
            (fin_ne rfl) (fin_ne rfl) (fin_ne rfl) (fin_ne rfl) (fin_ne rfl) s0 hs0_flag
          let pkt := pairPacket (List.replicate n true) (List.replicate i true)
          have hpkt_def : pairProof (s0 ocN) (s0 ocI) ++ s0 ocPkt = pkt := by
            rw [hs0_n, hs0_i, hs0_pkt, List.append_nil]
          rw [hpkt_def] at e1
          let s1 := sbUpd s0 ocPkt pkt
          have e2 := hPoly s1
            (by dsimp [s1, s0]; rw [upd_ne _ _ rfl, upd_ne _ _ rfl, h27])
            (by dsimp [s1, s0]; rw [upd_ne _ _ rfl, upd_ne _ _ rfl, h32])
            (by dsimp [s1, s0]; rw [upd_ne _ _ rfl, upd_ne _ _ rfl, h33])
            (by dsimp [s1, s0]; rw [upd_ne _ _ rfl, upd_ne _ _ rfl, h34])
            (by dsimp [s1, s0]; rw [upd_ne _ _ rfl, upd_ne _ _ rfl, h35])
          have hs1_pkt : s1 ocPkt = pkt := by dsimp [s1]; rw [sbUpd_self]
          rw [hs1_pkt] at e2
          set Q := G.mach.queryCount pkt
          have hQ_eq : G.mach.cQ * (pkt.length + 1) ^ G.mach.kQ = Q := rfl
          rw [hQ_eq] at e2
          let s2 := sbUpd s1 ocQCtr (List.replicate Q true)
          have hs2_o : ∀ r : Fin 40, [12, 26, 27].any (Nat.beq r.val) = false → s2 r = st r := by
            intro r hr0
            simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_false_iff] at hr0
            rcases hr0 with ⟨h12r, h26r, h27r⟩
            dsimp [s2, s1, s0]; rw [upd_ne _ _ h27r, upd_ne _ _ h12r, upd_ne _ _ h26r]
          have e3 := hRound Wmax Q s2 pkt [] rem
            (by dsimp [s2]; rw [upd_ne _ _ rfl, hs1_pkt])
            (by rw [hs2_o ocAns rfl, h13]; rfl) ((hs2_o ocRem rfl).trans hrem)
            (by dsimp [s2]; rw [sbUpd_self, List.length_replicate])
            ((hs2_o ocWMax rfl).trans hW) ((hs2_o ocErr rfl).trans herr)
            (fun r hr => by rw [hs2_o r (bmem_lt12 hr rfl)]; exact hc0 r hr)
            ((hs2_o ocQuery rfl).trans h14) ((hs2_o ocArg rfl).trans h15)
            ((hs2_o ocSlot rfl).trans h17) ((hs2_o ocTmpRev rfl).trans h18)
            ((hs2_o ocCnt rfl).trans h19) ((hs2_o ocU rfl).trans h20)
            ((hs2_o ocUTmp rfl).trans h21) ((hs2_o ocFlag rfl).trans h31)
            ((hs2_o ocBase rfl).trans h32) ((hs2_o ocPow rfl).trans h33)
            ((hs2_o ocScr1 rfl).trans h34) ((hs2_o ocScr2 rfl).trans h35)
          have hpkt_len : pkt.length = 2 * n + i + 1 := by
            dsimp [pkt, pairPacket]
            rw [pairProof_length, List.length_replicate, List.length_replicate]
          have h1M : 1 ≤ M0 := by omega
          have hpkt_bd : pkt.length + 1 ≤ 4 * M0 := by omega
          have hQ_bd : Q ≤ G.mach.cQ * 4 ^ G.mach.kQ * M0 ^ (max G.mach.kQ 1) := by
            have h1 := Nat.pow_le_pow_left hpkt_bd G.mach.kQ
            rw [Nat.mul_pow] at h1
            have h2 := Nat.pow_le_pow_right h1M (le_max_left G.mach.kQ 1)
            dsimp [Q, ClockedOracleMachine.queryCount]
            calc G.mach.cQ * (pkt.length + 1) ^ G.mach.kQ
                ≤ G.mach.cQ * (4 ^ G.mach.kQ * M0 ^ G.mach.kQ) := Nat.mul_le_mul_left _ h1
              _ = G.mach.cQ * 4 ^ G.mach.kQ * M0 ^ G.mach.kQ := by ring
              _ ≤ G.mach.cQ * 4 ^ G.mach.kQ * M0 ^ (max G.mach.kQ 1) :=
                  Nat.mul_le_mul_left _ h2
          have hr_arg_bd : pkt.length + Wmax + rem.length + ([] : Word).length + Q + 2 ≤
              (4 + G.mach.cQ * 4 ^ G.mach.kQ) * M0 ^ (max G.mach.kQ 1) := by
            have hlin : M0 ≤ M0 ^ (max G.mach.kQ 1) := by
              simpa using Nat.pow_le_pow_right h1M (le_max_right G.mach.kQ 1)
            have h4 : pkt.length + Wmax + rem.length + ([] : Word).length + 2 ≤ 4 * M0 ^ (max G.mach.kQ 1) :=
              lin_scale_le (by simp only [List.length_nil]; omega) hlin
            have hadd : (4 + G.mach.cQ * 4 ^ G.mach.kQ) * M0 ^ (max G.mach.kQ 1) =
                4 * M0 ^ (max G.mach.kQ 1) + G.mach.cQ * 4 ^ G.mach.kQ * M0 ^ (max G.mach.kQ 1) := by ring
            omega
          have hr_cost_bd : Cr * (pkt.length + Wmax + rem.length + ([] : Word).length + Q + 2) ^ Dr ≤
              Cr * (4 + G.mach.cQ * 4 ^ G.mach.kQ) ^ Dr * M0 ^ K := by
            have h1 := Nat.pow_le_pow_left hr_arg_bd Dr
            rw [Nat.mul_pow, ← Nat.pow_mul] at h1
            have h2 : M0 ^ (max G.mach.kQ 1 * Dr) ≤ M0 ^ K :=
              Nat.pow_le_pow_right h1M (le_trans (Nat.le_add_right _ Dr)
                (le_trans (le_max_left _ _) (le_max_right _ _)))
            calc Cr * (pkt.length + Wmax + rem.length + ([] : Word).length + Q + 2) ^ Dr
                ≤ Cr * ((4 + G.mach.cQ * 4 ^ G.mach.kQ) ^ Dr * M0 ^ (max G.mach.kQ 1 * Dr)) :=
                    Nat.mul_le_mul_left Cr h1
              _ = Cr * (4 + G.mach.cQ * 4 ^ G.mach.kQ) ^ Dr * M0 ^ (max G.mach.kQ 1 * Dr) := by ring
              _ ≤ Cr * (4 + G.mach.cQ * 4 ^ G.mach.kQ) ^ Dr * M0 ^ K :=
                  Nat.mul_le_mul_left _ h2
          have hp_cost_bd : Cp * (pkt.length + 1) ^ Dp ≤ Cp * 4 ^ Dp * M0 ^ K := by
            have h1 := Nat.pow_le_pow_left hpkt_bd Dp
            rw [Nat.mul_pow] at h1
            have h2 : M0 ^ Dp ≤ M0 ^ K := Nat.pow_le_pow_right h1M (le_max_left _ _)
            calc Cp * (pkt.length + 1) ^ Dp ≤ Cp * (4 ^ Dp * M0 ^ Dp) := Nat.mul_le_mul_left Cp h1
              _ = Cp * 4 ^ Dp * M0 ^ Dp := by ring
              _ ≤ Cp * 4 ^ Dp * M0 ^ K := Nat.mul_le_mul_left _ h2
          have hM_lin : M0 ≤ M0 ^ K := by
            have h1K : 1 ≤ K := le_trans (le_max_right G.mach.kQ 1) (le_trans (le_max_right _ _) (le_max_right _ _))
            simpa using Nat.pow_le_pow_right h1M h1K
          have hM_one : 1 ≤ M0 ^ K := Nat.one_le_pow _ _ h1M
          have hQ_K : Q ≤ G.mach.cQ * 4 ^ G.mach.kQ * M0 ^ K := by
            have h2 : M0 ^ (max G.mach.kQ 1) ≤ M0 ^ K :=
              Nat.pow_le_pow_right h1M (le_trans (le_max_right _ _) (le_max_right _ _))
            exact le_trans hQ_bd (Nat.mul_le_mul_left _ h2)
          dsimp only [verifyOuterFn]
          have hQ_eq2 : G.mach.queryCount (pairPacket (List.replicate n true) (List.replicate i true)) = Q := rfl
          rw [hQ_eq2]
          cases hvr : verifyRoundFn G.mach pA cwA kwA ctA ktA Wmax pkt Q [] rem with
          | none =>
              rw [hvr] at e3; dsimp only at e3
              dsimp only
              rcases e3 with ⟨sBad, hsBad, hsBad_err⟩
              have e_step : SB (sbVerifyOuterStep G pA cwA kwA ctA ktA) st 0 sBad (C * M0 ^ K) := by
                have e_raw : SB (sbVerifyOuterStep G pA cwA kwA ctA ktA) st 0 sBad
                    (1 + (14 * (s0 ocN).length + 7 * (s0 ocI).length + 20 +
                      (Cp * (pkt.length + 1) ^ Dp +
                        (Cr * (pkt.length + Wmax + rem.length + ([] : Word).length + Q + 2) ^ Dr + 1)))) := by
                  cases hd
                  · exact sb_ifPop_false hmctr (sb_seq1 e1 (sb_seq1 e2 (sb_seq2_0 hsBad (sb_ret 0 _))))
                  · exact sb_ifPop_true hmctr (sb_seq1 e1 (sb_seq1 e2 (sb_seq2_0 hsBad (sb_ret 0 _))))
                rw [hs0_n, hs0_i, List.length_replicate, List.length_replicate] at e_raw
                refine sb_weaken e_raw ?_
                have hlin : 14 * n + 7 * i + 22 ≤ 100 * M0 ^ K :=
                  lin_scale_le (by omega) hM_lin
                have hsum : Cp * 4 ^ Dp * M0 ^ K +
                    Cr * (4 + G.mach.cQ * 4 ^ G.mach.kQ) ^ Dr * M0 ^ K +
                    4 * G.mach.cQ * 4 ^ G.mach.kQ * M0 ^ K + 100 * M0 ^ K = C * M0 ^ K := by
                  dsimp [C]; ring
                omega
              have hmult : C * M0 ^ K ≤ (m + 1 + 1) * (C * M0 ^ K) :=
                Nat.le_mul_of_pos_left _ (by omega)
              exact ⟨sBad, sb_weaken (sb_loop_exit e_step) hmult, hsBad_err⟩
          | some res =>
              rcases res with ⟨ansEnd, rem'⟩
              rw [hvr] at e3; dsimp only at e3
              dsimp only
              let s3 := sbUpd (sbUpd (sbUpd s2 ocQCtr []) ocRem rem') ocAns ansEnd.reverse
              have e4 := sb_clear ocAns s3
              let s4 := sbUpd s3 ocAns []
              have e5 := sb_clear ocPkt s4
              let s5 := sbUpd s4 ocPkt []
              have e6 := sb_push ocI true s5
              let s6 := sbUpd s5 ocI (true :: s5 ocI)
              have hs3_ans : (s3 ocAns).length = Q := by
                dsimp [s3]; rw [sbUpd_self, List.length_reverse]
                simpa using (verifyRoundFn_bounds hvr).1
              have hs4_pkt : (s4 ocPkt).length = pkt.length := by
                dsimp [s4, s3, s2]
                rw [upd_ne _ _ rfl, upd_ne _ _ rfl,
                  upd_ne _ _ rfl, upd_ne _ _ rfl,
                  upd_ne _ _ rfl, hs1_pkt]
              rw [hs3_ans] at e4
              rw [hs4_pkt] at e5
              have e_step : SB (sbVerifyOuterStep G pA cwA kwA ctA ktA) st 1 s6 (C * M0 ^ K) := by
                have e_raw : SB (sbVerifyOuterStep G pA cwA kwA ctA ktA) st 1 s6
                    (1 + (14 * (s0 ocN).length + 7 * (s0 ocI).length + 20 +
                      (Cp * (pkt.length + 1) ^ Dp +
                        (Cr * (pkt.length + Wmax + rem.length + ([] : Word).length + Q + 2) ^ Dr +
                          (2 * Q + 2 + (2 * pkt.length + 2 + (1 + 1))))))) := by
                  cases hd
                  · exact sb_ifPop_false hmctr (sb_seq1 e1 (sb_seq1 e2 (sb_seq2_1 e3
                      (sb_seq1 e4 (sb_seq1 e5 (sb_seq1 e6 (sb_ret 1 _)))))))
                  · exact sb_ifPop_true hmctr (sb_seq1 e1 (sb_seq1 e2 (sb_seq2_1 e3
                      (sb_seq1 e4 (sb_seq1 e5 (sb_seq1 e6 (sb_ret 1 _)))))))
                rw [hs0_n, hs0_i, List.length_replicate, List.length_replicate] at e_raw
                refine sb_weaken e_raw ?_
                have hlin : 14 * n + 7 * i + 2 * pkt.length + 27 ≤ 100 * M0 ^ K :=
                  lin_scale_le (by omega) hM_lin
                have h2Q : 2 * Q ≤ 4 * G.mach.cQ * 4 ^ G.mach.kQ * M0 ^ K := by
                  have hmul1 : 2 * Q ≤ 2 * (G.mach.cQ * 4 ^ G.mach.kQ * M0 ^ K) :=
                    Nat.mul_le_mul_left 2 hQ_K
                  have hmul2 : 2 * (G.mach.cQ * 4 ^ G.mach.kQ * M0 ^ K) +
                      2 * (G.mach.cQ * 4 ^ G.mach.kQ * M0 ^ K) =
                      4 * G.mach.cQ * 4 ^ G.mach.kQ * M0 ^ K := by ring
                  omega
                have hsum : Cp * 4 ^ Dp * M0 ^ K +
                    Cr * (4 + G.mach.cQ * 4 ^ G.mach.kQ) ^ Dr * M0 ^ K +
                    4 * G.mach.cQ * 4 ^ G.mach.kQ * M0 ^ K + 100 * M0 ^ K = C * M0 ^ K := by
                  dsimp [C]; ring
                omega
              have hrem'_le : rem'.length ≤ rem.length := (verifyRoundFn_bounds hvr).2
              have hM0' : n + (i + 1 + m) + Wmax + rem'.length + 2 ≤ M0 := by omega
              have hs6_o : ∀ r : Fin 40,
                  [25, 12, 13, 23, 27, 26].any (Nat.beq r.val) = false → s6 r = st r := by
                intro r hr0
                simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_false_iff] at hr0
                rcases hr0 with ⟨h25r, h12r, h13r, h23r, h27r, h26r⟩
                dsimp [s6, s5, s4, s3, s2, s1, s0]
                rw [upd_ne _ _ h25r, upd_ne _ _ h12r, upd_ne _ _ h13r, upd_ne _ _ h13r,
                  upd_ne _ _ h23r, upd_ne _ _ h27r, upd_ne _ _ h27r,
                  upd_ne _ _ h12r, upd_ne _ _ h26r]
              have hih := ih (i + 1) s6 rem' M0
                ((hs6_o ocN rfl).trans hn)
                (by dsimp [s6, s5, s4, s3, s2, s1, s0]
                    rw [sbUpd_self, upd_ne _ _ rfl, upd_ne _ _ rfl, upd_ne _ _ rfl,
                      upd_ne _ _ rfl, upd_ne _ _ rfl, upd_ne _ _ rfl, upd_ne _ _ rfl,
                      upd_ne _ _ rfl, hi, ← List.replicate_succ])
                (by dsimp [s6, s5, s4, s3, s2, s1, s0]
                    rw [upd_ne _ _ rfl, upd_ne _ _ rfl, upd_ne _ _ rfl, upd_ne _ _ rfl,
                      upd_ne _ _ rfl, upd_ne _ _ rfl, upd_ne _ _ rfl, upd_ne _ _ rfl,
                      sbUpd_self]; exact htl)
                (by dsimp [s6, s5, s4, s3, s2]
                    rw [upd_ne _ _ rfl, upd_ne _ _ rfl, upd_ne _ _ rfl, upd_ne _ _ rfl, sbUpd_self])
                ((hs6_o ocWMax rfl).trans hW) ((hs6_o ocErr rfl).trans herr)
                (fun r hr => by rw [hs6_o r (bmem_lt12 hr rfl)]; exact hc0 r hr)
                (by dsimp [s6, s5]; rw [upd_ne _ _ rfl, sbUpd_self])
                (by dsimp [s6, s5, s4]; rw [upd_ne _ _ rfl, upd_ne _ _ rfl, sbUpd_self])
                ((hs6_o ocQuery rfl).trans h14) ((hs6_o ocArg rfl).trans h15)
                ((hs6_o ocSlot rfl).trans h17) ((hs6_o ocTmpRev rfl).trans h18)
                ((hs6_o ocCnt rfl).trans h19) ((hs6_o ocU rfl).trans h20)
                ((hs6_o ocUTmp rfl).trans h21)
                (by dsimp [s6, s5, s4, s3]
                    rw [upd_ne _ _ rfl, upd_ne _ _ rfl, upd_ne _ _ rfl, upd_ne _ _ rfl,
                      upd_ne _ _ rfl, sbUpd_self])
                ((hs6_o ocFlag rfl).trans h31) ((hs6_o ocBase rfl).trans h32)
                ((hs6_o ocPow rfl).trans h33) ((hs6_o ocScr1 rfl).trans h34)
                ((hs6_o ocScr2 rfl).trans h35) hM0'
              cases hvo : verifyOuterFn G pA cwA kwA ctA ktA Wmax n m (i + 1) rem' with
              | none =>
                  rw [hvo] at hih; dsimp only at hih
                  dsimp only
                  rcases hih with ⟨sBad, hsBad, hsBad_err⟩
                  refine ⟨sBad, ?_, hsBad_err⟩
                  have hcomb := sb_loop_step e_step hsBad
                  have hsum : C * M0 ^ K + (m + 1) * (C * M0 ^ K) =
                      (m + 1 + 1) * (C * M0 ^ K) := by ring
                  rwa [hsum] at hcomb
              | some remEnd =>
                  rw [hvo] at hih; dsimp only at hih
                  dsimp only
                  rcases hih with ⟨sEnd, hsEnd, hsEnd_rem, hsEnd_err, hsEnd_flag⟩
                  refine ⟨sEnd, ?_, hsEnd_rem, hsEnd_err, hsEnd_flag⟩
                  have hcomb := sb_loop_step e_step hsEnd
                  have hsum : C * M0 ^ K + (m + 1) * (C * M0 ^ K) =
                      (m + 1 + 1) * (C * M0 ^ K) := by ring
                  rwa [hsum] at hcomb

private lemma sb_verifyOuter (G : ClockedOracleTransducer) (pA : BinaryMachine.Program)
    (cwA kwA ctA ktA : Nat) :
    ∃ C D : Nat, ∀ (Wmax n m i : Nat) (st : SBState 40) (rem : Word),
      st ocN = List.replicate n true → st ocI = List.replicate i true →
      (st ocMCtr).length = m → st ocRem = rem →
      st ocWMax = List.replicate Wmax true → st ocErr = [] →
      (∀ r : Fin 40, r.val < 12 → st r = []) →
      st ocPkt = [] → st ocAns = [] → st ocQuery = [] → st ocArg = [] →
      st ocSlot = [] → st ocTmpRev = [] → st ocCnt = [] → st ocU = [] →
      st ocUTmp = [] → st ocQCtr = [] → st ocFlag = [] →
      st ocBase = [] → st ocPow = [] → st ocScr1 = [] → st ocScr2 = [] →
      match verifyOuterFn G pA cwA kwA ctA ktA Wmax n m i rem with
      | some remEnd =>
          ∃ st', SB (sbVerifyOuter G pA cwA kwA ctA ktA) st 1 st'
            (C * (n + i + m + Wmax + rem.length + 2) ^ D) ∧ st' ocRem = remEnd ∧
            st' ocFlag = []
      | none =>
          ∃ st', SB (sbVerifyOuter G pA cwA kwA ctA ktA) st 0 st'
            (C * (n + i + m + Wmax + rem.length + 2) ^ D) := by
  obtain ⟨Cl, Dl, hLoop⟩ := sb_verifyOuter_loop G pA cwA kwA ctA ktA
  let D := Dl + 1
  let C := Cl + 4
  refine ⟨C, D, fun Wmax n m i st rem hn hi hm hrem hW herr hc0
      h12 h13 h14 h15 h17 h18 h19 h20 h21 h27 h31 h32 h33 h34 h35 => ?_⟩
  let M0 := n + (i + m) + Wmax + rem.length + 2
  have hl := hLoop Wmax n m i st rem M0 hn hi hm hrem hW herr hc0
    h12 h13 h14 h15 h17 h18 h19 h20 h21 h27 h31 h32 h33 h34 h35 (le_rfl)
  have h1M : 1 ≤ M0 := by dsimp [M0]; omega
  have hcost : (m + 1) * (Cl * M0 ^ Dl) + 2 ≤ C * (n + i + m + Wmax + rem.length + 2) ^ D := by
    have hM_eq : n + i + m + Wmax + rem.length + 2 = M0 := by omega
    rw [hM_eq]
    have hm_le : m + 1 ≤ M0 := by dsimp [M0]; omega
    have h1 : (m + 1) * (Cl * M0 ^ Dl) ≤ M0 * (Cl * M0 ^ Dl) := Nat.mul_le_mul_right _ hm_le
    have h2 : M0 * (Cl * M0 ^ Dl) = Cl * M0 ^ D := by
      dsimp [D]; rw [Nat.pow_succ]; ring
    have hMD : 1 ≤ M0 ^ D := Nat.one_le_pow _ _ h1M
    have h4 : 2 ≤ 4 * M0 ^ D := by omega
    have hsum : Cl * M0 ^ D + 4 * M0 ^ D = C * M0 ^ D := by dsimp [C]; ring
    omega
  dsimp only [sbVerifyOuter]
  cases hvo : verifyOuterFn G pA cwA kwA ctA ktA Wmax n m i rem with
  | none =>
      rw [hvo] at hl; dsimp only at hl
      rcases hl with ⟨sBad, hsBad, hsBad_err⟩
      exact ⟨sBad, sb_weaken (sb_seq1 hsBad (sb_ifPop_empty hsBad_err (sb_ret 0 _))) hcost⟩
  | some remEnd =>
      rw [hvo] at hl; dsimp only at hl
      rcases hl with ⟨sEnd, hsEnd, hsEnd_rem, hsEnd_err, hsEnd_flag⟩
      have ep := sb_ifPop_true (B0 := sbRet (0 : Fin 2)) (Bf := sbRet (0 : Fin 2))
        hsEnd_err (sb_ret (1 : Fin 2) (sbUpd sEnd ocErr []))
      refine ⟨sbUpd sEnd ocErr [], sb_weaken (sb_seq1 hsEnd ep) hcost, ?_, ?_⟩
      · rw [upd_ne _ _ rfl, hsEnd_rem]
      · rw [upd_ne _ _ rfl, hsEnd_flag]

private lemma verifyOuterFn_length_le {G : ClockedOracleTransducer} {pA : BinaryMachine.Program}
    {cwA kwA ctA ktA Wmax n : Nat} :
    ∀ {m i : Nat} {rem remEnd : Word},
      verifyOuterFn G pA cwA kwA ctA ktA Wmax n m i rem = some remEnd →
      remEnd.length ≤ rem.length
  | 0, _, rem, remEnd, h => by
      simp only [verifyOuterFn, Option.some.injEq] at h
      rw [h]
  | m + 1, i, rem, remEnd, h => by
      dsimp only [verifyOuterFn] at h
      cases hr : verifyRoundFn G.mach pA cwA kwA ctA ktA Wmax
          (pairPacket (List.replicate n true) (List.replicate i true))
          (G.mach.queryCount (pairPacket (List.replicate n true) (List.replicate i true))) [] rem with
      | none => rw [hr] at h; cases h
      | some res =>
          rcases res with ⟨ansEnd, rem1⟩
          rw [hr] at h
          exact le_trans (verifyOuterFn_length_le h) (verifyRoundFn_bounds hr).2

private def sbOptSetup1 (G : ClockedOracleTransducer) : StackBlock 40 1 :=
  sbSeq1 (sbPushLenOnes 40 ocX ocN ocFlag)
    (sbSeq1 (sbPolyP 40 G.c_out G.k_out 1 ocN ocMCtr ocBase ocPow ocScr1 ocScr2)
      (sbSeq1 (sbCopyWord 40 ocN ocAux1 ocFlag)
        (sbSeq1 (sbCopyWord 40 ocN ocAux1 ocFlag)
          (sbSeq1 (sbCopyWord 40 ocMCtr ocAux1 ocFlag) (.push ocAux1 true)))))

private def sbOptSetup2 (G : ClockedOracleTransducer) (cwA kwA : Nat) : StackBlock 40 1 :=
  sbSeq1 (sbPolyP 40 G.mach.cL G.mach.kL 1 ocAux1 ocOut1 ocBase ocPow ocScr1 ocScr2)
    (sbSeq1 (sbClear 40 ocAux1)
      (sbSeq1 (sbPolyP 40 cwA kwA 1 ocOut1 ocWMax ocBase ocPow ocScr1 ocScr2)
        (sbClear 40 ocOut1)))

private def sbOptSetup (G : ClockedOracleTransducer) (cwA kwA : Nat) : StackBlock 40 1 :=
  sbSeq1 (sbOptSetup1 G) (sbOptSetup2 G cwA kwA)

private lemma sb_optSetup (G : ClockedOracleTransducer) (cwA kwA : Nat) :
    ∃ C D : Nat, ∀ (st : SBState 40),
      st ocN = [] → st ocMCtr = [] → st ocWMax = [] →
      st ocAux1 = [] → st ocOut1 = [] → st ocFlag = [] →
      st ocBase = [] → st ocPow = [] → st ocScr1 = [] → st ocScr2 = [] →
      let n := (st ocX).length
      let mOut := G.outLen (List.replicate n true)
      let Lmax := G.mach.cL * (2 * n + mOut + 2) ^ G.mach.kL
      let Wmax := cwA * (Lmax + 1) ^ kwA
      SB (sbOptSetup G cwA kwA) st 0
        (sbUpd (sbUpd (sbUpd st ocN (List.replicate n true)) ocMCtr (List.replicate mOut true))
          ocWMax (List.replicate Wmax true))
        (C * (n + 2) ^ D) := by
  obtain ⟨Cm, Dm, hPm⟩ := polyP40 G.c_out G.k_out 1 (by omega) ocN ocMCtr ocBase ocPow ocScr1 ocScr2 rfl
  obtain ⟨Cl, Dl, hPl⟩ := polyP40 G.mach.cL G.mach.kL 1 (by omega) ocAux1 ocOut1 ocBase ocPow ocScr1 ocScr2 rfl
  obtain ⟨Cw, Dw, hPw⟩ := polyP40 cwA kwA 1 (by omega) ocOut1 ocWMax ocBase ocPow ocScr1 ocScr2 rfl
  let degM := max G.k_out 1
  let degL := max (degM * G.mach.kL) (max degM 1)
  let cM := G.c_out + 2
  let cL := G.mach.cL * cM ^ G.mach.kL + 1
  let D := max (max Dm (degM * Dl)) (max (degL * Dw) degL)
  let C := Cm + Cl * cM ^ Dl + Cw * cL ^ Dw + 2 * cL + 50 * cM + 40
  refine ⟨C, D, fun st h24 h26 h28 h38 h36 h31 h32 h33 h34 h35 => ?_⟩
  let n := (st ocX).length
  let mOut := G.outLen (List.replicate n true)
  let Lmax := G.mach.cL * (2 * n + mOut + 2) ^ G.mach.kL
  let Wmax := cwA * (Lmax + 1) ^ kwA
  let M := n + 2
  have hM1 : 1 ≤ M := by dsimp [M]; omega
  have e4 := sb_pushLenOnes (k := 40) (src := ocX) (dst := ocN) (scr := ocFlag)
    (fin_ne rfl) (fin_ne rfl) (fin_ne rfl) st h31
  rw [h24, List.append_nil] at e4
  let s3 := sbUpd st ocN (List.replicate n true)
  have e5 := hPm s3
    (by dsimp [s3]; rw [upd_ne _ _ rfl, h26])
    (by dsimp [s3]; rw [upd_ne _ _ rfl, h32])
    (by dsimp [s3]; rw [upd_ne _ _ rfl, h33])
    (by dsimp [s3]; rw [upd_ne _ _ rfl, h34])
    (by dsimp [s3]; rw [upd_ne _ _ rfl, h35])
  have hs3_n : s3 ocN = List.replicate n true := by dsimp [s3]; rw [sbUpd_self]
  rw [hs3_n, List.length_replicate] at e5
  have hmOut_eq : G.c_out * (n + 1) ^ G.k_out = mOut := by
    dsimp [mOut, ClockedOracleTransducer.outLen]; rw [List.length_replicate]
  rw [hmOut_eq] at e5
  let s4 := sbUpd s3 ocMCtr (List.replicate mOut true)
  have hs4_flag : s4 ocFlag = [] := by
    dsimp [s4, s3]; rw [upd_ne _ _ rfl, upd_ne _ _ rfl, h31]
  have e6 := sb_copyWord (k := 40) (src := ocN) (dst := ocAux1) (scr := ocFlag)
    (fin_ne rfl) (fin_ne rfl) (fin_ne rfl) s4 hs4_flag
  have hs4_n : s4 ocN = List.replicate n true := by dsimp [s4]; rw [upd_ne _ _ rfl, hs3_n]
  have hs4_aux : s4 ocAux1 = [] := by
    dsimp [s4, s3]; rw [upd_ne _ _ rfl, upd_ne _ _ rfl, h38]
  rw [hs4_n, hs4_aux, List.append_nil] at e6
  let s5 := sbUpd s4 ocAux1 (List.replicate n true)
  have hs5_flag : s5 ocFlag = [] := by dsimp [s5]; rw [upd_ne _ _ rfl, hs4_flag]
  have e7 := sb_copyWord (k := 40) (src := ocN) (dst := ocAux1) (scr := ocFlag)
    (fin_ne rfl) (fin_ne rfl) (fin_ne rfl) s5 hs5_flag
  have hs5_n : s5 ocN = List.replicate n true := by dsimp [s5]; rw [upd_ne _ _ rfl, hs4_n]
  have hs5_aux : s5 ocAux1 = List.replicate n true := by dsimp [s5]; rw [sbUpd_self]
  rw [hs5_n, hs5_aux] at e7
  let s6 := sbUpd s5 ocAux1 (List.replicate n true ++ List.replicate n true)
  have hs6_flag : s6 ocFlag = [] := by dsimp [s6]; rw [upd_ne _ _ rfl, hs5_flag]
  have e8 := sb_copyWord (k := 40) (src := ocMCtr) (dst := ocAux1) (scr := ocFlag)
    (fin_ne rfl) (fin_ne rfl) (fin_ne rfl) s6 hs6_flag
  have hs6_m : s6 ocMCtr = List.replicate mOut true := by
    dsimp [s6, s5, s4]; rw [upd_ne _ _ rfl, upd_ne _ _ rfl, sbUpd_self]
  have hs6_aux : s6 ocAux1 = List.replicate n true ++ List.replicate n true := by
    dsimp [s6]; rw [sbUpd_self]
  rw [hs6_m, hs6_aux] at e8
  let s7 := sbUpd s6 ocAux1 (List.replicate mOut true ++ (List.replicate n true ++ List.replicate n true))
  have e9 := sb_push ocAux1 true s7
  let s8 := sbUpd s7 ocAux1 (true :: s7 ocAux1)
  have hs8_len : (s8 ocAux1).length = 2 * n + mOut + 1 := by
    dsimp [s8, s7]; rw [sbUpd_self, sbUpd_self]
    simp only [List.length_cons, List.length_append, List.length_replicate]; omega
  have e_part1 := sb_seq1 e4 (sb_seq1 e5 (sb_seq1 e6 (sb_seq1 e7 (sb_seq1 e8 e9))))
  have e10 := hPl s8
    (by dsimp [s8, s7, s6, s5, s4, s3]; rw [upd_ne _ _ rfl, upd_ne _ _ rfl,
        upd_ne _ _ rfl, upd_ne _ _ rfl, upd_ne _ _ rfl,
        upd_ne _ _ rfl, h36])
    (by dsimp [s8, s7, s6, s5, s4, s3]; rw [upd_ne _ _ rfl, upd_ne _ _ rfl,
        upd_ne _ _ rfl, upd_ne _ _ rfl, upd_ne _ _ rfl,
        upd_ne _ _ rfl, h32])
    (by dsimp [s8, s7, s6, s5, s4, s3]; rw [upd_ne _ _ rfl, upd_ne _ _ rfl,
        upd_ne _ _ rfl, upd_ne _ _ rfl, upd_ne _ _ rfl,
        upd_ne _ _ rfl, h33])
    (by dsimp [s8, s7, s6, s5, s4, s3]; rw [upd_ne _ _ rfl, upd_ne _ _ rfl,
        upd_ne _ _ rfl, upd_ne _ _ rfl, upd_ne _ _ rfl,
        upd_ne _ _ rfl, h34])
    (by dsimp [s8, s7, s6, s5, s4, s3]; rw [upd_ne _ _ rfl, upd_ne _ _ rfl,
        upd_ne _ _ rfl, upd_ne _ _ rfl, upd_ne _ _ rfl,
        upd_ne _ _ rfl, h35])
  rw [hs8_len] at e10
  let s9 := sbUpd s8 ocOut1 (List.replicate Lmax true)
  have e11 := sb_clear ocAux1 s9
  have hs9_aux : (s9 ocAux1).length = 2 * n + mOut + 1 := by
    dsimp [s9]; rw [upd_ne _ _ rfl, hs8_len]
  rw [hs9_aux] at e11
  let s10 := sbUpd s9 ocAux1 []
  have e12 := hPw s10
    (by dsimp [s10, s9, s8, s7, s6, s5, s4, s3]
        rw [upd_ne _ _ rfl, upd_ne _ _ rfl, upd_ne _ _ rfl,
          upd_ne _ _ rfl, upd_ne _ _ rfl, upd_ne _ _ rfl,
          upd_ne _ _ rfl, upd_ne _ _ rfl, h28])
    (by dsimp [s10, s9, s8, s7, s6, s5, s4, s3]
        rw [upd_ne _ _ rfl, upd_ne _ _ rfl, upd_ne _ _ rfl,
          upd_ne _ _ rfl, upd_ne _ _ rfl, upd_ne _ _ rfl,
          upd_ne _ _ rfl, upd_ne _ _ rfl, h32])
    (by dsimp [s10, s9, s8, s7, s6, s5, s4, s3]
        rw [upd_ne _ _ rfl, upd_ne _ _ rfl, upd_ne _ _ rfl,
          upd_ne _ _ rfl, upd_ne _ _ rfl, upd_ne _ _ rfl,
          upd_ne _ _ rfl, upd_ne _ _ rfl, h33])
    (by dsimp [s10, s9, s8, s7, s6, s5, s4, s3]
        rw [upd_ne _ _ rfl, upd_ne _ _ rfl, upd_ne _ _ rfl,
          upd_ne _ _ rfl, upd_ne _ _ rfl, upd_ne _ _ rfl,
          upd_ne _ _ rfl, upd_ne _ _ rfl, h34])
    (by dsimp [s10, s9, s8, s7, s6, s5, s4, s3]
        rw [upd_ne _ _ rfl, upd_ne _ _ rfl, upd_ne _ _ rfl,
          upd_ne _ _ rfl, upd_ne _ _ rfl, upd_ne _ _ rfl,
          upd_ne _ _ rfl, upd_ne _ _ rfl, h35])
  have hs10_out1 : (s10 ocOut1).length = Lmax := by
    dsimp [s10, s9]; rw [upd_ne _ _ rfl, sbUpd_self, List.length_replicate]
  rw [hs10_out1] at e12
  let s11 := sbUpd s10 ocWMax (List.replicate Wmax true)
  have e13 := sb_clear ocOut1 s11
  have hs11_out1 : (s11 ocOut1).length = Lmax := by
    dsimp [s11]; rw [upd_ne _ _ rfl, hs10_out1]
  rw [hs11_out1] at e13
  have e_part2 := sb_seq1 e10 (sb_seq1 e11 (sb_seq1 e12 e13))
  have hs12_eq : sbUpd s11 ocOut1 [] =
      sbUpd (sbUpd (sbUpd st ocN (List.replicate n true)) ocMCtr (List.replicate mOut true))
        ocWMax (List.replicate Wmax true) := by
    funext r
    by_cases h28' : r = ocWMax
    · rw [h28', upd_ne _ _ rfl]; dsimp [s11]; rw [sbUpd_self, sbUpd_self]
    by_cases h26' : r = ocMCtr
    · rw [h26', upd_ne _ _ rfl, upd_ne _ _ rfl]
      dsimp [s11, s10, s9, s8, s7, s6, s5, s4]
      rw [upd_ne _ _ rfl, upd_ne _ _ rfl, upd_ne _ _ rfl,
        upd_ne _ _ rfl, upd_ne _ _ rfl, upd_ne _ _ rfl,
        sbUpd_self, upd_ne _ _ rfl, sbUpd_self]
    by_cases h24' : r = ocN
    · rw [h24', upd_ne _ _ rfl, upd_ne _ _ rfl]
      dsimp [s11, s10, s9, s8, s7, s6, s5, s4, s3]
      rw [upd_ne _ _ rfl, upd_ne _ _ rfl, upd_ne _ _ rfl,
        upd_ne _ _ rfl, upd_ne _ _ rfl, upd_ne _ _ rfl,
        upd_ne _ _ rfl, upd_ne _ _ rfl, sbUpd_self]
    rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne h28'), sbUpd_val_ne _ _ (Fin.val_ne_of_ne h26'),
      sbUpd_val_ne _ _ (Fin.val_ne_of_ne h24')]
    by_cases h36' : r = ocOut1
    · rw [h36', sbUpd_self, h36]
    by_cases h38' : r = ocAux1
    · rw [h38', upd_ne _ _ rfl]
      dsimp [s11]; rw [upd_ne _ _ rfl]
      dsimp [s10]; rw [sbUpd_self, h38]
    rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne h36')]
    dsimp [s11, s10, s9, s8, s7, s6, s5, s4, s3]
    rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne h28'), sbUpd_val_ne _ _ (Fin.val_ne_of_ne h38'),
      sbUpd_val_ne _ _ (Fin.val_ne_of_ne h36'), sbUpd_val_ne _ _ (Fin.val_ne_of_ne h38'),
      sbUpd_val_ne _ _ (Fin.val_ne_of_ne h38'), sbUpd_val_ne _ _ (Fin.val_ne_of_ne h38'),
      sbUpd_val_ne _ _ (Fin.val_ne_of_ne h38'), sbUpd_val_ne _ _ (Fin.val_ne_of_ne h26'),
      sbUpd_val_ne _ _ (Fin.val_ne_of_ne h24')]
  rw [hs12_eq] at e_part2
  obtain ⟨hmOut_bd, h_l_arg, hLmax1_bd, _⟩ := opt_transcript_bounds G cwA kwA n M (by dsimp [M]; omega)
  have hLmax_bd : Lmax ≤ cL * M ^ degL := le_trans (Nat.le_succ _) (by dsimp [cL, cM, degL, degM]; exact hLmax1_bd)
  have hPm_bd : Cm * (n + 1) ^ Dm ≤ Cm * M ^ D :=
    Nat.mul_le_mul_left Cm (le_trans (Nat.pow_le_pow_left (by dsimp [M]; omega) Dm)
      (Nat.pow_le_pow_right hM1 (le_trans (le_max_left _ _) (le_max_left _ _))))
  have hPl_bd : Cl * (2 * n + mOut + 1 + 1) ^ Dl ≤ Cl * cM ^ Dl * M ^ D :=
    mul_pow_scale_le hM1 (by dsimp [cM, degM]; exact le_trans (by omega) h_l_arg)
      (le_trans (le_max_right _ _) (le_max_left _ _))
  have hPw_bd : Cw * (Lmax + 1) ^ Dw ≤ Cw * cL ^ Dw * M ^ D :=
    mul_pow_scale_le hM1 hLmax1_bd (le_trans (le_max_left _ _) (le_max_right _ _))
  have hmOut_D : mOut ≤ cM * M ^ D := by
    have hcm_ge : G.c_out ≤ cM := by dsimp [cM]; omega
    have hdeg : degM ≤ D :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _)))
    exact le_trans hmOut_bd (Nat.mul_le_mul hcm_ge (Nat.pow_le_pow_right hM1 hdeg))
  have hLmax_D : Lmax ≤ cL * M ^ D :=
    le_trans hLmax_bd (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right hM1 (le_trans (le_max_right _ _) (le_max_right _ _))))
  have hM_one : 1 ≤ M ^ D := Nat.one_le_pow _ _ hM1
  have hM_lin : M ≤ M ^ D := by
    have h1D : 1 ≤ D := le_trans (le_max_right _ 1)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    simpa using Nat.pow_le_pow_right hM1 h1D
  have h_lin : 7 * n + 7 + (7 * n + 5 + (7 * n + 5 + (7 * mOut + 5 + 1))) +
      (2 * (2 * n + mOut + 1) + 2 + (2 * Lmax + 2)) ≤ (2 * cL + 50 * cM + 40) * M ^ D := by
    have h1 : 25 * n + 29 ≤ 40 * M ^ D := lin_scale_le (by dsimp [M]; omega) hM_lin
    have h2 : 9 * mOut ≤ 50 * cM * M ^ D := by
      have : 9 * mOut ≤ 9 * (cM * M ^ D) := Nat.mul_le_mul_left 9 hmOut_D
      have h50 : 9 * (cM * M ^ D) ≤ 50 * cM * M ^ D := by
        calc 9 * (cM * M ^ D) ≤ 50 * (cM * M ^ D) := by omega
          _ = 50 * cM * M ^ D := by ring
      omega
    have h3 : 2 * Lmax ≤ 2 * cL * M ^ D := by
      have : 2 * Lmax ≤ 2 * (cL * M ^ D) := Nat.mul_le_mul_left 2 hLmax_D
      have h2' : 2 * (cL * M ^ D) = 2 * cL * M ^ D := by ring
      omega
    have hsum : 2 * cL * M ^ D + 50 * cM * M ^ D + 40 * M ^ D =
        (2 * cL + 50 * cM + 40) * M ^ D := by ring
    omega
  have hsum : Cm * M ^ D + Cl * cM ^ Dl * M ^ D + Cw * cL ^ Dw * M ^ D +
      (2 * cL + 50 * cM + 40) * M ^ D = C * M ^ D := by dsimp [C]; ring
  simp only [List.length_replicate] at e_part1
  change SB (sbOptSetup1 G) st 0 s8
      (7 * n + 7 + (Cm * (n + 1) ^ Dm + (7 * n + 5 + (7 * n + 5 + (7 * mOut + 5 + 1))))) at e_part1
  have hn_eq : (st ocX).length = n := rfl
  rw [hn_eq]
  dsimp [M] at hPm_bd hPl_bd hPw_bd h_lin hsum
  exact sb_weaken (sb_seq1 e_part1 e_part2) (by omega)

private def sbOptVerify (G : ClockedOracleTransducer) (pA : BinaryMachine.Program)
    (cwA kwA ctA ktA cwOpt kwOpt : Nat) : StackBlock 40 2 :=
  sbSeq1 (sbMoveWord 40 ocPkt ocX ocFlag)
    (sbSeq1 (sbMoveWord 40 ocAns ocRem ocFlag)
      (sbSeq2 (sbCheckPolyLen false 40 cwOpt kwOpt ocX ocRem ocOut1 ocOut2 ocBase ocPow ocScr1 ocScr2)
        (sbSeq1 (sbOptSetup G cwA kwA)
          (sbSeq2 (sbVerifyOuter G pA cwA kwA ctA ktA)
            (sbRet 0)
            (sbSeq2 (sbAllFalseDestr 40 ocRem ocFlag) (sbRet 1) (sbRet 0))))
        (sbRet 0)))

/-- Compiled clocked `BinaryMachine.Program` realizing `optVerifyFn` on paired `(z, a)` inputs. -/
lemma sb_optVerify_compiled (G : ClockedOracleTransducer) (pA : BinaryMachine.Program)
    (cwA kwA ctA ktA cwOpt kwOpt : Nat) :
    ∃ p ct kt, ∀ (z a : Word),
      BinaryMachine.evaluate p (pairPacket z a) (bmClock ct kt (pairPacket z a)) =
        some (optVerifyFn G pA cwA kwA ctA ktA cwOpt kwOpt z a) := by
  obtain ⟨Cchk, Dchk, hChk⟩ := sb_checkPolyLen false 40 cwOpt kwOpt
    (rX := ocX) (rW := ocRem) (rOut1 := ocOut1) (rOut2 := ocOut2)
    (rBase := ocBase) (rPow := ocPow) (rScr1 := ocScr1) (rScr2 := ocScr2) (by decide)
  obtain ⟨Cs, Ds, hSetup⟩ := sb_optSetup G cwA kwA
  obtain ⟨Co, Do, hOuter⟩ := sb_verifyOuter G pA cwA kwA ctA ktA
  let degM := max G.k_out 1
  let degL := max (degM * G.mach.kL) (max degM 1)
  let degW := max (degL * kwA) (max degL 1)
  let degA := max kwOpt 1
  let degB := max (max degW degA) 1
  let cM := G.c_out + 2
  let cL := G.mach.cL * cM ^ G.mach.kL + 1
  let cW := cwA * cL ^ kwA + 1
  let cB := cM + cW + cwOpt + 4
  let D := max (max Dchk Ds) (max (degB * Do) 1)
  let C := Cchk + Cs + Co * cB ^ Do + 30
  refine sbCompilePairDecider 25 (sbOptVerify G pA cwA kwA ctA ktA cwOpt kwOpt)
    (optVerifyFn G pA cwA kwA ctA ktA cwOpt kwOpt) C D (fun z a => ?_)
  let n := z.length
  let M := z.length + a.length + 2
  have hM1 : 1 ≤ M := by dsimp [M]; omega
  let init : SBState 40 := fun i => if i.val = 12 then z else if i.val = 13 then a else []
  have h12 : init ocPkt = z := by dsimp [init]
  have h13 : init ocAns = a := by dsimp [init]
  have h_ne1213 : ∀ r : Fin 40, r.val ≠ 12 → r.val ≠ 13 → init r = [] := fun r h1 h2 => by
    dsimp [init]; simp [h1, h2]
  have e1 := sb_moveWord (k := 40) (src := ocPkt) (dst := ocX) (scr := ocFlag)
    (fin_ne rfl) (fin_ne rfl) (fin_ne rfl) init
    (h_ne1213 _ (nat_ne_of_beq_false rfl) (nat_ne_of_beq_false rfl))
    (h_ne1213 _ (nat_ne_of_beq_false rfl) (nat_ne_of_beq_false rfl))
  rw [h12] at e1
  let s1 := sbUpd (sbUpd init ocPkt []) ocX z
  have e2 := sb_moveWord (k := 40) (src := ocAns) (dst := ocRem) (scr := ocFlag)
    (fin_ne rfl) (fin_ne rfl) (fin_ne rfl) s1
    (by dsimp [s1]; rw [upd_ne _ _ rfl, upd_ne _ _ rfl]
        exact h_ne1213 _ (nat_ne_of_beq_false rfl) (nat_ne_of_beq_false rfl))
    (by dsimp [s1]; rw [upd_ne _ _ rfl, upd_ne _ _ rfl]
        exact h_ne1213 _ (nat_ne_of_beq_false rfl) (nat_ne_of_beq_false rfl))
  have hs1_13 : s1 ocAns = a := by
    dsimp [s1]; rw [upd_ne _ _ rfl, upd_ne _ _ rfl, h13]
  rw [hs1_13] at e2
  let s2 := sbUpd (sbUpd s1 ocAns []) ocRem a
  have h_s2_zero : ∀ r : Fin 40, (Nat.beq r.val 22 || Nat.beq r.val 23) = false → s2 r = [] := by
    intro r hne
    simp only [Bool.or_eq_false_iff] at hne
    dsimp [s2, s1]
    rw [upd_ne _ _ hne.2]
    by_cases h13' : r = ocAns
    · rw [h13', sbUpd_self]
    · rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne h13'), upd_ne _ _ hne.1]
      by_cases h12' : r = ocPkt
      · rw [h12', sbUpd_self]
      · rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne h12')]
        exact h_ne1213 r (Fin.val_ne_of_ne h12') (Fin.val_ne_of_ne h13')
  have e3 := hChk s2
    (h_s2_zero _ rfl) (h_s2_zero _ rfl) (h_s2_zero _ rfl)
    (h_s2_zero _ rfl) (h_s2_zero _ rfl) (h_s2_zero _ rfl)
  have hs2_x : s2 ocX = z := by
    dsimp [s2, s1]; rw [upd_ne _ _ rfl, upd_ne _ _ rfl, sbUpd_self]
  have hs2_rem : s2 ocRem = a := by dsimp [s2]; rw [sbUpd_self]
  rw [hs2_x, hs2_rem] at e3
  have hM_one : 1 ≤ M ^ D := Nat.one_le_pow _ _ hM1
  have hM_lin : M ≤ M ^ D := by
    simpa using Nat.pow_le_pow_right hM1 (le_trans (le_max_right _ 1) (le_max_right _ _))
  have hChk_bd : Cchk * (z.length + a.length + 2) ^ Dchk ≤ Cchk * M ^ D :=
    Nat.mul_le_mul_left Cchk (Nat.pow_le_pow_right hM1 (le_trans (le_max_left _ _) (le_max_left _ _)))
  dsimp only [optVerifyFn]
  by_cases ha_len : a.length = cwOpt * (n + 1) ^ kwOpt
  · have h_bne : (a.length != cwOpt * (z.length + 1) ^ kwOpt) = false := by simpa [n] using ha_len
    have h_eqb : decide (a.length = cwOpt * (z.length + 1) ^ kwOpt) = true := by
      simpa [n] using ha_len
    simp only [h_bne, h_eqb, Bool.false_eq_true, ↓reduceIte] at e3 ⊢
    have e_setup := hSetup s2
      (h_s2_zero _ rfl) (h_s2_zero _ rfl) (h_s2_zero _ rfl) (h_s2_zero _ rfl) (h_s2_zero _ rfl)
      (h_s2_zero _ rfl) (h_s2_zero _ rfl) (h_s2_zero _ rfl) (h_s2_zero _ rfl) (h_s2_zero _ rfl)
    rw [hs2_x] at e_setup
    dsimp only at e_setup
    set mOut := G.outLen (List.replicate n true)
    set Lmax := G.mach.cL * (2 * n + mOut + 2) ^ G.mach.kL
    set Wmax := cwA * (Lmax + 1) ^ kwA
    let sMid := sbUpd (sbUpd (sbUpd s2 ocN (List.replicate n true))
      ocMCtr (List.replicate mOut true)) ocWMax (List.replicate Wmax true)
    have hsMid_zero : ∀ r : Fin 40,
        [22, 23, 24, 26, 28].any (Nat.beq r.val) = false → sMid r = [] := by
      intro r hne
      simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_false_iff] at hne
      rcases hne with ⟨h22r, h23r, h24r, h26r, h28r⟩
      dsimp [sMid]; rw [upd_ne _ _ h28r, upd_ne _ _ h26r, upd_ne _ _ h24r]
      exact h_s2_zero r (by simp [h22r, h23r])
    have e_outer := hOuter Wmax n mOut 0 sMid a
      (by dsimp [sMid]; rw [upd_ne _ _ rfl, upd_ne _ _ rfl, sbUpd_self])
      (by simpa using hsMid_zero ocI rfl)
      (by dsimp [sMid]; rw [upd_ne _ _ rfl, sbUpd_self, List.length_replicate])
      (by dsimp [sMid]; rw [upd_ne _ _ rfl, upd_ne _ _ rfl, upd_ne _ _ rfl, hs2_rem])
      (by dsimp [sMid]; rw [sbUpd_self])
      (hsMid_zero _ rfl) (fun r hr => hsMid_zero r (bmem_lt12 hr rfl))
      (hsMid_zero _ rfl) (hsMid_zero _ rfl) (hsMid_zero _ rfl) (hsMid_zero _ rfl)
      (hsMid_zero _ rfl) (hsMid_zero _ rfl) (hsMid_zero _ rfl) (hsMid_zero _ rfl)
      (hsMid_zero _ rfl) (hsMid_zero _ rfl) (hsMid_zero _ rfl) (hsMid_zero _ rfl)
      (hsMid_zero _ rfl) (hsMid_zero _ rfl) (hsMid_zero _ rfl)
    obtain ⟨hmOut_bd, _, _, hWmax_bd⟩ := opt_transcript_bounds G cwA kwA n M (by dsimp [M, n]; omega)
    have hM_degB : M ≤ M ^ degB := by
      simpa using Nat.pow_le_pow_right hM1 (le_max_right _ 1)
    have hmOut_B : mOut ≤ cM * M ^ degB :=
      le_trans hmOut_bd (Nat.mul_le_mul (by dsimp [cM]; omega)
        (Nat.pow_le_pow_right hM1 (by dsimp [degB, degW, degL, degM]; omega)))
    have hWmax_B : Wmax ≤ cW * M ^ degB :=
      le_trans hWmax_bd (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right hM1 (by dsimp [degB, degW, degL, degM]; omega)))
    have ha_B : a.length ≤ cwOpt * M ^ degB := by
      have ha1 : (n + 1) ^ kwOpt ≤ M ^ kwOpt := Nat.pow_le_pow_left (by dsimp [M, n]; omega) kwOpt
      have ha2 : M ^ kwOpt ≤ M ^ degB := Nat.pow_le_pow_right hM1 (by dsimp [degB, degA]; omega)
      rw [ha_len]; exact Nat.mul_le_mul_left cwOpt (le_trans ha1 ha2)
    have hB_out : n + 0 + mOut + Wmax + a.length + 2 ≤ cB * M ^ degB := by
      have hn2 : n + 2 ≤ 4 * M ^ degB := lin_scale_le (by dsimp [M, n]; omega) hM_degB
      have hcb : cM * M ^ degB + cW * M ^ degB + cwOpt * M ^ degB + 4 * M ^ degB = cB * M ^ degB := by
        dsimp [cB]; ring
      omega
    have hOuter_bd : Co * (n + 0 + mOut + Wmax + a.length + 2) ^ Do ≤ Co * cB ^ Do * M ^ D :=
      mul_pow_scale_le hM1 hB_out (le_trans (le_max_left _ 1) (le_max_right _ _))
    have hSetup_bd : Cs * (n + 2) ^ Ds ≤ Cs * M ^ D :=
      Nat.mul_le_mul_left Cs (le_trans (Nat.pow_le_pow_left (by dsimp [M, n]; omega) Ds)
        (Nat.pow_le_pow_right hM1 (le_trans (le_max_right _ _) (le_max_left _ _))))
    have hsum_all : Cchk * M ^ D + Cs * M ^ D + Co * cB ^ Do * M ^ D + 30 * M ^ D =
        C * (z.length + a.length + 2) ^ D := by
      dsimp [C, M]; ring
    cases hvo : verifyOuterFn G pA cwA kwA ctA ktA Wmax n mOut 0 a with
    | none =>
        rw [hvo] at e_outer; dsimp only at e_outer
        rcases e_outer with ⟨sBad, hsBad⟩
        have h_lin : (6 * z.length + 4) + (6 * a.length + 4) + 1 ≤ 30 * M ^ D :=
          lin_scale_le (by dsimp [M]; omega) hM_lin
        have h_bd : (6 * z.length + 4) + ((6 * a.length + 4) +
            (Cchk * (z.length + a.length + 2) ^ Dchk +
              (Cs * (n + 2) ^ Ds + (Co * (n + 0 + mOut + Wmax + a.length + 2) ^ Do + 1)))) ≤
            C * (z.length + a.length + 2) ^ D := by
          rw [← hsum_all]; omega
        exact ⟨sBad, sb_weaken (sb_seq1 e1 (sb_seq1 e2 (sb_seq2_0 e3
          (sb_seq1 e_setup (sb_seq2_0 hsBad (sb_ret 0 _)))))) h_bd⟩
    | some remEnd =>
        rw [hvo] at e_outer; dsimp only at e_outer
        rcases e_outer with ⟨sEnd, hsEnd, hsEnd_rem, hsEnd_flag⟩
        have hrem_len : remEnd.length ≤ a.length := verifyOuterFn_length_le hvo
        have ef := sb_allFalseDestr (k := 40) (rIn := ocRem) (rFlag := ocFlag) (fin_ne rfl) sEnd hsEnd_flag
        rw [hsEnd_rem] at ef
        have h_lin : (6 * z.length + 4) + (6 * a.length + 4) + (3 * remEnd.length + 5 + 1) ≤ 30 * M ^ D :=
          lin_scale_le (by dsimp [M]; omega) hM_lin
        have h_bd : (6 * z.length + 4) + ((6 * a.length + 4) +
            (Cchk * (z.length + a.length + 2) ^ Dchk +
              (Cs * (n + 2) ^ Ds + (Co * (n + 0 + mOut + Wmax + a.length + 2) ^ Do +
                (3 * remEnd.length + 5 + 1))))) ≤
            C * (z.length + a.length + 2) ^ D := by
          rw [← hsum_all]; omega
        by_cases hrf : remEnd = List.replicate remEnd.length false
        · have hbeq : (remEnd == List.replicate remEnd.length false) = true := by
            rw [beq_iff_eq]; exact hrf
          simp only [hbeq, ↓reduceIte] at ⊢
          have hdec : decide (remEnd = List.replicate remEnd.length false) = true :=
            decide_eq_true hrf
          rw [hdec] at ef
          exact ⟨_, sb_weaken (sb_seq1 e1 (sb_seq1 e2 (sb_seq2_0 e3
            (sb_seq1 e_setup (sb_seq2_1 hsEnd (sb_seq2_0 ef (sb_ret (1 : Fin 2) _))))))) h_bd⟩
        · have hbeq : (remEnd == List.replicate remEnd.length false) = false := beq_false_of_ne hrf
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at ⊢
          have hdec : decide (remEnd = List.replicate remEnd.length false) = false :=
            decide_eq_false hrf
          rw [hdec] at ef
          exact ⟨_, sb_weaken (sb_seq1 e1 (sb_seq1 e2 (sb_seq2_0 e3
            (sb_seq1 e_setup (sb_seq2_1 hsEnd (sb_seq2_1 ef (sb_ret (0 : Fin 2) _))))))) h_bd⟩
  · have h_bne : (a.length != cwOpt * (z.length + 1) ^ kwOpt) = true := by simpa [n] using ha_len
    have h_eqb : decide (a.length = cwOpt * (z.length + 1) ^ kwOpt) = false := by
      simpa [n] using ha_len
    simp only [h_bne, h_eqb, Bool.false_eq_true, ↓reduceIte] at e3 ⊢
    have hlin : (6 * z.length + 4) + (6 * a.length + 4) + 1 ≤ 30 * M ^ D :=
      lin_scale_le (by dsimp [M]; omega) hM_lin
    have hsum_all : Cchk * M ^ D + Cs * M ^ D + Co * cB ^ Do * M ^ D + 30 * M ^ D =
        C * (z.length + a.length + 2) ^ D := by dsimp [C, M]; ring
    have h_bd : (6 * z.length + 4) + ((6 * a.length + 4) +
        (Cchk * (z.length + a.length + 2) ^ Dchk + 1)) ≤ C * (z.length + a.length + 2) ^ D := by
      rw [← hsum_all]; omega
    exact ⟨_, sb_weaken (sb_seq1 e1 (sb_seq1 e2 (sb_seq2_1 e3 (sb_ret (0 : Fin 2) _)))) h_bd⟩

private lemma decideRoundFn_bounds {M : ClockedOracleMachine} {Wmax : Nat} {pkt : Word} :
    ∀ {r : Nat} {ansFwd rem ansEnd remEnd : Word},
      decideRoundFn M Wmax pkt r ansFwd rem = some (ansEnd, remEnd) →
      ansEnd.length = ansFwd.length + r ∧ remEnd.length ≤ rem.length
  | 0, ansFwd, rem, ansEnd, remEnd, h => by
      simp only [decideRoundFn, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨by simp, le_rfl⟩
  | r + 1, ansFwd, rem, ansEnd, remEnd, h => by
      cases rem with
      | nil => simp [decideRoundFn] at h
      | cons y rest =>
          dsimp only [decideRoundFn] at h
          split_ifs at h with hlt
          rcases decideRoundFn_bounds h with ⟨ha, hr⟩
          refine ⟨by simp only [List.length_append, List.length_singleton] at ha; omega, ?_⟩
          rw [List.length_drop] at hr; rw [List.length_cons]
          omega

private lemma decideOuterFn_bounds {G : ClockedOracleTransducer} {Wmax n : Nat} :
    ∀ {m i : Nat} {gAcc rem gEnd : Word},
      decideOuterFn G Wmax n m i gAcc rem = some gEnd →
      gEnd.length = gAcc.length + m
  | 0, _, gAcc, _, gEnd, h => by
      simp only [decideOuterFn, Option.some.injEq] at h
      rw [h]; simp
  | m + 1, i, gAcc, rem, gEnd, h => by
      dsimp only [decideOuterFn] at h
      cases hd : decideRoundFn G.mach Wmax
          (pairPacket (List.replicate n true) (List.replicate i true))
          (G.mach.queryCount (pairPacket (List.replicate n true) (List.replicate i true))) [] rem with
      | none => rw [hd] at h; cases h
      | some res =>
          rcases res with ⟨ans, rem'⟩
          rw [hd] at h
          have ih := decideOuterFn_bounds h
          simp only [List.length_append, List.length_singleton] at ih
          omega

private def sbDecideRoundStep : StackBlock 40 2 :=
  let stepBit (y : Bool) : StackBlock 40 2 :=
    sbSeq1 (.push ocAns y)
      (sbSeq1 (sbCopyWord 40 ocWMax ocCnt ocFlag)
        (sbSeq2 (sbDropBits 40 ocCnt ocRem ocFlag) (sbRet 1) (sbRet 0)))
  sbIfPop ocQCtr (sbSeq1 (.push ocErr true) (sbRet 0))
    (sbIfPop ocRem (sbRet 0) (stepBit false) (stepBit true))
    (sbIfPop ocRem (sbRet 0) (stepBit false) (stepBit true))

private def sbDecideRound : StackBlock 40 2 :=
  sbSeq1 (.loop sbDecideRoundStep) (sbIfPop ocErr (sbRet 0) (sbRet 0) (sbRet 1))

private lemma sb_decideRound_loop (M : ClockedOracleMachine) :
    ∀ (Wmax r : Nat) (st : SBState 40) (pkt ansFwd rem : Word) (M0 : Nat),
      st ocAns = ansFwd.reverse → st ocRem = rem →
      (st ocQCtr).length = r → st ocWMax = List.replicate Wmax true → st ocErr = [] →
      st ocCnt = [] → st ocFlag = [] → Wmax + 2 ≤ M0 →
      match decideRoundFn M Wmax pkt r ansFwd rem with
      | some (ansEnd, remEnd) =>
          SB (.loop sbDecideRoundStep) st 0
            (sbUpd (sbUpd (sbUpd (sbUpd st ocQCtr []) ocRem remEnd) ocAns ansEnd.reverse)
              ocErr [true])
            ((r + 1) * (15 * M0 + 20))
      | none =>
          ∃ st', SB (.loop sbDecideRoundStep) st 0 st' ((r + 1) * (15 * M0 + 20)) ∧ st' ocErr = [] := by
  intro Wmax r
  induction r with
  | zero =>
      intro st pkt ansFwd rem M0 hans hrem hr _ herr _ _ hM0
      simp only [List.length_eq_zero_iff] at hr
      simp only [decideRoundFn]
      have hcost : 3 ≤ 15 * M0 + 20 := by omega
      have e_exit : SB sbDecideRoundStep st 0 (sbUpd st ocErr (true :: st ocErr)) 3 :=
        sb_ifPop_empty hr (sb_seq1 (sb_push ocErr true st) (sb_ret 0 _))
      have heq : sbUpd (sbUpd (sbUpd (sbUpd st ocQCtr []) ocRem rem) ocAns ansFwd.reverse)
          ocErr [true] = sbUpd st ocErr (true :: st ocErr) := by
        funext i
        by_cases h29 : i = ocErr
        · rw [h29, sbUpd_self, sbUpd_self, herr]
        by_cases h13 : i = ocAns
        · rw [h13, upd_ne _ _ rfl, sbUpd_self, upd_ne _ _ rfl, hans]
        by_cases h23 : i = ocRem
        · rw [h23, upd_ne _ _ rfl, upd_ne _ _ rfl, sbUpd_self,
            upd_ne _ _ rfl, hrem]
        by_cases h27 : i = ocQCtr
        · rw [h27, upd_ne _ _ rfl, upd_ne _ _ rfl,
            upd_ne _ _ rfl, sbUpd_self, upd_ne _ _ rfl, hr]
        rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne h29), sbUpd_val_ne _ _ (Fin.val_ne_of_ne h13),
          sbUpd_val_ne _ _ (Fin.val_ne_of_ne h23), sbUpd_val_ne _ _ (Fin.val_ne_of_ne h27),
          sbUpd_val_ne _ _ (Fin.val_ne_of_ne h29)]
      rw [heq]
      simpa using sb_weaken (sb_loop_exit e_exit) hcost
  | succ r ih =>
      intro st pkt ansFwd rem M0 hans hrem hr hW herr hcnt hflag hM0
      cases hqctr : st ocQCtr with
      | nil => rw [hqctr] at hr; simp at hr
      | cons hd tl =>
          have htl : tl.length = r := by rw [hqctr, List.length_cons] at hr; omega
          let s0 := sbUpd st ocQCtr tl
          have hs0_rem : s0 ocRem = rem := by dsimp [s0]; rw [upd_ne _ _ rfl, hrem]
          have hs0_err : s0 ocErr = [] := by dsimp [s0]; rw [upd_ne _ _ rfl, herr]
          cases rem with
          | nil =>
              simp only [decideRoundFn]
              have e_raw : SB sbDecideRoundStep st 0 s0 (1 + (1 + 1)) := by
                cases hd
                · exact sb_ifPop_false hqctr (sb_ifPop_empty hs0_rem (sb_ret (0 : Fin 2) s0))
                · exact sb_ifPop_true hqctr (sb_ifPop_empty hs0_rem (sb_ret (0 : Fin 2) s0))
              have hcost : 1 + (1 + 1) ≤ (r + 1 + 1) * (15 * M0 + 20) :=
                le_trans (by omega) (Nat.le_mul_of_pos_left (15 * M0 + 20) (by omega))
              exact ⟨s0, sb_weaken (sb_loop_exit e_raw) hcost, hs0_err⟩
          | cons y rest =>
              let s1 := sbUpd s0 ocRem rest
              let s2 := sbUpd s1 ocAns (y :: s1 ocAns)
              have hs2_flag : s2 ocFlag = [] := by
                dsimp [s2, s1, s0]; rw [upd_ne _ _ rfl, upd_ne _ _ rfl,
                  upd_ne _ _ rfl, hflag]
              have e_cp := sb_copyWord (k := 40) (src := ocWMax) (dst := ocCnt) (scr := ocFlag)
                (fin_ne rfl) (fin_ne rfl) (fin_ne rfl) s2 hs2_flag
              have hs2_W : s2 ocWMax = List.replicate Wmax true := by
                dsimp [s2, s1, s0]; rw [upd_ne _ _ rfl, upd_ne _ _ rfl,
                  upd_ne _ _ rfl, hW]
              have hs2_cnt : s2 ocCnt = [] := by
                dsimp [s2, s1, s0]; rw [upd_ne _ _ rfl, upd_ne _ _ rfl,
                  upd_ne _ _ rfl, hcnt]
              rw [hs2_W, hs2_cnt, List.append_nil, List.length_replicate] at e_cp
              let s3 := sbUpd s2 ocCnt (List.replicate Wmax true)
              have hs3_flag : s3 ocFlag = [] := by
                dsimp [s3]; rw [upd_ne _ _ rfl, hs2_flag]
              have e_dr := sb_dropBits (k := 40) (rCnt := ocCnt) (rSrc := ocRem) (rScr := ocFlag)
                (by decide) s3 hs3_flag
              have hs3_cnt : (s3 ocCnt).length = Wmax := by
                dsimp [s3]; rw [sbUpd_self, List.length_replicate]
              have hs3_rem : s3 ocRem = rest := by
                dsimp [s3, s2, s1]; rw [upd_ne _ _ rfl, upd_ne _ _ rfl, sbUpd_self]
              rw [hs3_cnt, hs3_rem] at e_dr
              have hstep_cost : 1 + (1 + (1 + (7 * Wmax + 5 + (5 * Wmax + 5 + 1)))) ≤ 15 * M0 + 20 := by
                omega
              dsimp only [decideRoundFn]
              by_cases hlen : rest.length < Wmax
              · have hle : ¬ Wmax ≤ rest.length := by omega
                simp only [hlen, ↓reduceIte]
                simp only [hle, ↓reduceIte] at e_dr
                let sBad := sbUpd (sbUpd s3 ocCnt []) ocRem []
                have hsBad_err : sBad ocErr = [] := by
                  dsimp [sBad, s3, s2, s1]
                  rw [upd_ne _ _ rfl, upd_ne _ _ rfl,
                    upd_ne _ _ rfl, upd_ne _ _ rfl,
                    upd_ne _ _ rfl, hs0_err]
                have e_raw : SB sbDecideRoundStep st 0 sBad
                    (1 + (1 + (1 + (7 * Wmax + 5 + (5 * Wmax + 5 + 1))))) := by
                  cases hd <;> cases y
                  · exact sb_ifPop_false hqctr (sb_ifPop_false hs0_rem (sb_seq1 (sb_push ocAns false s1)
                      (sb_seq1 e_cp (sb_seq2_1 e_dr (sb_ret (0 : Fin 2) sBad)))))
                  · exact sb_ifPop_false hqctr (sb_ifPop_true hs0_rem (sb_seq1 (sb_push ocAns true s1)
                      (sb_seq1 e_cp (sb_seq2_1 e_dr (sb_ret (0 : Fin 2) sBad)))))
                  · exact sb_ifPop_true hqctr (sb_ifPop_false hs0_rem (sb_seq1 (sb_push ocAns false s1)
                      (sb_seq1 e_cp (sb_seq2_1 e_dr (sb_ret (0 : Fin 2) sBad)))))
                  · exact sb_ifPop_true hqctr (sb_ifPop_true hs0_rem (sb_seq1 (sb_push ocAns true s1)
                      (sb_seq1 e_cp (sb_seq2_1 e_dr (sb_ret (0 : Fin 2) sBad)))))
                have hmult : 15 * M0 + 20 ≤ (r + 1 + 1) * (15 * M0 + 20) :=
                  Nat.le_mul_of_pos_left _ (by omega)
                exact ⟨sBad, sb_weaken (sb_loop_exit (sb_weaken e_raw hstep_cost)) hmult, hsBad_err⟩
              · have hle : Wmax ≤ rest.length := by omega
                simp only [hlen, ↓reduceIte]
                simp only [hle, ↓reduceIte] at e_dr
                let s4 := sbUpd (sbUpd s3 ocCnt []) ocRem (rest.drop Wmax)
                have e_step : SB sbDecideRoundStep st 1 s4 (15 * M0 + 20) := by
                  have e_raw : SB sbDecideRoundStep st 1 s4
                      (1 + (1 + (1 + (7 * Wmax + 5 + (5 * Wmax + 5 + 1))))) := by
                    cases hd <;> cases y
                    · exact sb_ifPop_false hqctr (sb_ifPop_false hs0_rem (sb_seq1 (sb_push ocAns false s1)
                        (sb_seq1 e_cp (sb_seq2_0 e_dr (sb_ret (1 : Fin 2) s4)))))
                    · exact sb_ifPop_false hqctr (sb_ifPop_true hs0_rem (sb_seq1 (sb_push ocAns true s1)
                        (sb_seq1 e_cp (sb_seq2_0 e_dr (sb_ret (1 : Fin 2) s4)))))
                    · exact sb_ifPop_true hqctr (sb_ifPop_false hs0_rem (sb_seq1 (sb_push ocAns false s1)
                        (sb_seq1 e_cp (sb_seq2_0 e_dr (sb_ret (1 : Fin 2) s4)))))
                    · exact sb_ifPop_true hqctr (sb_ifPop_true hs0_rem (sb_seq1 (sb_push ocAns true s1)
                        (sb_seq1 e_cp (sb_seq2_0 e_dr (sb_ret (1 : Fin 2) s4)))))
                  exact sb_weaken e_raw hstep_cost
                have hs4_ans : s4 ocAns = (ansFwd ++ [y]).reverse := by
                  dsimp [s4, s3, s2, s1, s0]
                  rw [upd_ne _ _ rfl, upd_ne _ _ rfl,
                    upd_ne _ _ rfl, sbUpd_self, upd_ne _ _ rfl,
                    upd_ne _ _ rfl, hans, List.reverse_append]; rfl
                have hih := ih s4 pkt (ansFwd ++ [y]) (rest.drop Wmax) M0 hs4_ans
                  (by dsimp [s4]; rw [sbUpd_self])
                  (by dsimp [s4, s3, s2, s1, s0]
                      rw [upd_ne _ _ rfl, upd_ne _ _ rfl,
                        upd_ne _ _ rfl, upd_ne _ _ rfl,
                        upd_ne _ _ rfl, sbUpd_self]; exact htl)
                  (by dsimp [s4, s3]; rw [upd_ne _ _ rfl, upd_ne _ _ rfl,
                        upd_ne _ _ rfl, hs2_W])
                  (by dsimp [s4, s3, s2, s1]; rw [upd_ne _ _ rfl,
                        upd_ne _ _ rfl, upd_ne _ _ rfl,
                        upd_ne _ _ rfl, upd_ne _ _ rfl, hs0_err])
                  (by dsimp [s4]; rw [upd_ne _ _ rfl, sbUpd_self])
                  (by dsimp [s4]; rw [upd_ne _ _ rfl, upd_ne _ _ rfl, hs3_flag])
                  hM0
                cases hdr : decideRoundFn M Wmax pkt r (ansFwd ++ [y]) (rest.drop Wmax) with
                | none =>
                    rw [hdr] at hih; dsimp only at hih
                    rcases hih with ⟨sBad, hsBad, hsBad_err⟩
                    have hcomb := sb_loop_step e_step hsBad
                    have hsum : 15 * M0 + 20 + (r + 1) * (15 * M0 + 20) =
                        (r + 1 + 1) * (15 * M0 + 20) := by ring
                    exact ⟨sBad, by rwa [hsum] at hcomb, hsBad_err⟩
                | some res =>
                    rcases res with ⟨ansEnd, remEnd⟩
                    rw [hdr] at hih; dsimp only at hih
                    have hs4_eq : sbUpd (sbUpd (sbUpd (sbUpd s4 ocQCtr []) ocRem remEnd)
                          ocAns ansEnd.reverse) ocErr [true] =
                        sbUpd (sbUpd (sbUpd (sbUpd st ocQCtr []) ocRem remEnd)
                          ocAns ansEnd.reverse) ocErr [true] := by
                      funext i
                      by_cases h29 : i = ocErr
                      · rw [h29, sbUpd_self, sbUpd_self]
                      by_cases h13 : i = ocAns
                      · rw [h13, upd_ne _ _ rfl, sbUpd_self,
                          upd_ne _ _ rfl, sbUpd_self]
                      by_cases h23 : i = ocRem
                      · rw [h23, upd_ne _ _ rfl, upd_ne _ _ rfl,
                          sbUpd_self, upd_ne _ _ rfl, upd_ne _ _ rfl,
                          sbUpd_self]
                      by_cases h27 : i = ocQCtr
                      · rw [h27, upd_ne _ _ rfl, upd_ne _ _ rfl,
                          upd_ne _ _ rfl, sbUpd_self, upd_ne _ _ rfl,
                          upd_ne _ _ rfl, upd_ne _ _ rfl, sbUpd_self]
                      rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne h29), sbUpd_val_ne _ _ (Fin.val_ne_of_ne h13),
                        sbUpd_val_ne _ _ (Fin.val_ne_of_ne h23), sbUpd_val_ne _ _ (Fin.val_ne_of_ne h27),
                        sbUpd_val_ne _ _ (Fin.val_ne_of_ne h29), sbUpd_val_ne _ _ (Fin.val_ne_of_ne h13),
                        sbUpd_val_ne _ _ (Fin.val_ne_of_ne h23), sbUpd_val_ne _ _ (Fin.val_ne_of_ne h27)]
                      dsimp [s4, s3, s2, s1, s0]
                      by_cases h19' : i = ocCnt
                      · rw [h19', upd_ne _ _ rfl, sbUpd_self, hcnt]
                      · rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne h23),
                          sbUpd_val_ne _ _ (Fin.val_ne_of_ne h19'),
                          sbUpd_val_ne _ _ (Fin.val_ne_of_ne h19'),
                          sbUpd_val_ne _ _ (Fin.val_ne_of_ne h13),
                          sbUpd_val_ne _ _ (Fin.val_ne_of_ne h23),
                          sbUpd_val_ne _ _ (Fin.val_ne_of_ne h27)]
                    rw [hs4_eq] at hih
                    have hcomb := sb_loop_step e_step hih
                    have hsum : 15 * M0 + 20 + (r + 1) * (15 * M0 + 20) =
                        (r + 1 + 1) * (15 * M0 + 20) := by ring
                    rwa [hsum] at hcomb

private lemma sb_decideRound (M : ClockedOracleMachine) :
    ∀ (Wmax r : Nat) (st : SBState 40) (pkt ansFwd rem : Word),
      st ocAns = ansFwd.reverse → st ocRem = rem →
      (st ocQCtr).length = r → st ocWMax = List.replicate Wmax true → st ocErr = [] →
      st ocCnt = [] → st ocFlag = [] →
      match decideRoundFn M Wmax pkt r ansFwd rem with
      | some (ansEnd, remEnd) =>
          SB sbDecideRound st 1
            (sbUpd (sbUpd (sbUpd st ocQCtr []) ocRem remEnd) ocAns ansEnd.reverse)
            ((r + 1) * (15 * (Wmax + 2) + 20) + 2)
      | none =>
          ∃ st', SB sbDecideRound st 0 st' ((r + 1) * (15 * (Wmax + 2) + 20) + 2) ∧
            st' ocErr = [] := by
  intro Wmax r st pkt ansFwd rem hans hrem hr hW herr hcnt hflag
  have hl := sb_decideRound_loop M Wmax r st pkt ansFwd rem (Wmax + 2) hans hrem hr hW herr hcnt hflag le_rfl
  dsimp only [sbDecideRound]
  cases hdr : decideRoundFn M Wmax pkt r ansFwd rem with
  | none =>
      rw [hdr] at hl; dsimp only at hl
      rcases hl with ⟨sBad, hsBad, hsBad_err⟩
      exact ⟨sBad, sb_seq1 hsBad (sb_ifPop_empty hsBad_err (sb_ret 0 sBad)), hsBad_err⟩
  | some res =>
      rcases res with ⟨ansEnd, remEnd⟩
      rw [hdr] at hl; dsimp only at hl
      let sEnd := sbUpd (sbUpd (sbUpd st ocQCtr []) ocRem remEnd) ocAns ansEnd.reverse
      have hsEnd_err : (sbUpd sEnd ocErr [true]) ocErr = true :: [] := by rw [sbUpd_self]
      have ep := sb_ifPop_true (B0 := sbRet (0 : Fin 2)) (Bf := sbRet (0 : Fin 2))
        hsEnd_err (sb_ret (1 : Fin 2) (sbUpd (sbUpd sEnd ocErr [true]) ocErr []))
      have hclean : sbUpd (sbUpd sEnd ocErr [true]) ocErr [] = sEnd := by
        funext i
        by_cases h29 : i = ocErr
        · rw [h29, sbUpd_self]; dsimp [sEnd]
          rw [upd_ne _ _ rfl, upd_ne _ _ rfl,
            upd_ne _ _ rfl, herr]
        · rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne h29), sbUpd_val_ne _ _ (Fin.val_ne_of_ne h29)]
      rw [hclean] at ep
      exact sb_seq1 hl ep

private def sbDecideOuterEval (G : ClockedOracleTransducer) : StackBlock 40 2 :=
  let onBit (b : Bool) : StackBlock 40 2 :=
    sbSeq1 (sbClear 40 ocArg) (sbSeq1 (.push ocGRev b) (sbSeq1 (.push ocI true) (sbRet 1)))
  sbSeq1 (sbRevInto 40 ocAns ocAux1)
    (sbSeq1 (sbPackPair 40 ocPkt ocAux1 ocArg ocFlag)
      (sbSeq1 (sbClear 40 ocAux1)
        (sbSeq1 (sbClear 40 ocPkt)
          (sbSeq3 (sbRunClockedBM G.mach.p_dec G.mach.cd G.mach.kd 28 ocArg)
            (onBit true) (onBit false) (onBit false)))))

private def sbDecideOuterStep (G : ClockedOracleTransducer) : StackBlock 40 2 :=
  let stepBody : StackBlock 40 2 :=
    sbSeq1 (sbPackPair 40 ocN ocI ocPkt ocFlag)
      (sbSeq1 (sbPolyP 40 G.mach.cQ G.mach.kQ 1 ocPkt ocQCtr ocBase ocPow ocScr1 ocScr2)
        (sbSeq2 sbDecideRound (sbRet 0) (sbDecideOuterEval G)))
  sbIfPop ocMCtr (sbSeq1 (.push ocErr true) (sbRet 0)) stepBody stepBody

private def sbDecideOuter (G : ClockedOracleTransducer) : StackBlock 40 2 :=
  sbSeq1 (.loop (sbDecideOuterStep G)) (sbIfPop ocErr (sbRet 0) (sbRet 0) (sbRet 1))

private lemma sb_decideOuter_loop (G : ClockedOracleTransducer) :
    ∃ C D : Nat, ∀ (Wmax n m i : Nat) (st : SBState 40) (gAcc rem : Word) (M0 : Nat),
      st ocN = List.replicate n true → st ocI = List.replicate i true →
      (st ocMCtr).length = m → st ocGRev = gAcc.reverse → st ocRem = rem →
      st ocWMax = List.replicate Wmax true → st ocErr = [] →
      (∀ r : Fin 40, r.val < 12 → st r = []) →
      st ocPkt = [] → st ocAns = [] → st ocArg = [] → st ocCnt = [] →
      st ocQCtr = [] → st ocFlag = [] → st ocBase = [] → st ocPow = [] →
      st ocScr1 = [] → st ocScr2 = [] → st ocAux1 = [] →
      n + (i + m) + Wmax + 2 ≤ M0 →
      match decideOuterFn G Wmax n m i gAcc rem with
      | some gEnd =>
          ∃ st', SB (.loop (sbDecideOuterStep G)) st 0 st' ((m + 1) * (C * M0 ^ D)) ∧
            st' ocGRev = gEnd.reverse ∧ st' ocErr = [true] ∧
            (∀ r : Fin 40, r.val < 12 → st' r = []) ∧
            st' ocAux1 = [] ∧ st' ocArg = [] ∧ st' ocFlag = [] ∧ st' ocX = st ocX
      | none =>
          ∃ st', SB (.loop (sbDecideOuterStep G)) st 0 st' ((m + 1) * (C * M0 ^ D)) ∧
            st' ocErr = [] := by
  obtain ⟨Cp, Dp, hPoly⟩ := polyP40 G.mach.cQ G.mach.kQ 1 (by omega) ocPkt ocQCtr ocBase ocPow ocScr1 ocScr2 rfl
  obtain ⟨Cd, Dd, hDec⟩ := sb_runClockedBM_poly G.mach.p_dec G.mach.cd G.mach.kd 28 ocArg
    (Nat.le_of_ble_eq_true rfl)
  let cQmax := G.mach.cQ * 4 ^ G.mach.kQ
  let degQ := max G.mach.kQ 1
  let cPkt := cQmax + 4
  let D := max (max Dp (degQ + 1)) (degQ * Dd)
  let C := Cp * 4 ^ Dp + Cd * cPkt ^ Dd + 80 * cQmax + 200
  refine ⟨C, D, fun Wmax n m => ?_⟩
  induction m with
  | zero =>
      intro i st gAcc rem M0 _ _ hm _ hrem _ herr hc0 _ _ h15 _ _ h31 _ _ _ _ h38 hM0
      simp only [List.length_eq_zero_iff] at hm
      simp only [decideOuterFn]
      have hcost : 3 ≤ C * M0 ^ D := by
        have h1 : 1 ≤ M0 := by omega
        have hpow : 1 ≤ M0 ^ D := Nat.one_le_pow _ _ h1
        have hC : 200 ≤ C := by dsimp [C]; omega
        calc 3 ≤ 200 * M0 ^ D := by omega
          _ ≤ C * M0 ^ D := Nat.mul_le_mul_right _ hC
      have e_exit : SB (sbDecideOuterStep G) st 0 (sbUpd st ocErr (true :: st ocErr)) 3 :=
        sb_ifPop_empty hm (sb_seq1 (sb_push ocErr true st) (sb_ret 0 _))
      refine ⟨_, sb_weaken (sb_loop_exit e_exit) (by simpa using hcost), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [upd_ne _ _ rfl]; assumption
      · rw [sbUpd_self, herr]
      · intro r hr; rw [upd_lt12 _ _ ‹_ < 12› rfl]; exact hc0 r hr
      · rw [upd_ne _ _ rfl, h38]
      · rw [upd_ne _ _ rfl, h15]
      · rw [upd_ne _ _ rfl, h31]
      · rw [upd_ne _ _ rfl]
  | succ m ih =>
      intro i st gAcc rem M0 hn hi hm hg hrem hW herr hc0 h12 h13 h15 h19 h27 h31 h32 h33 h34 h35 h38 hM0
      cases hmctr : st ocMCtr with
      | nil => rw [hmctr] at hm; simp at hm
      | cons hd tl =>
          have htl : tl.length = m := by rw [hmctr, List.length_cons] at hm; omega
          let s0 := sbUpd st ocMCtr tl
          have hs0_pkt : s0 ocPkt = [] := by dsimp [s0]; rw [upd_ne _ _ rfl, h12]
          have hs0_flag : s0 ocFlag = [] := by dsimp [s0]; rw [upd_ne _ _ rfl, h31]
          have hs0_n : s0 ocN = List.replicate n true := by dsimp [s0]; rw [upd_ne _ _ rfl, hn]
          have hs0_i : s0 ocI = List.replicate i true := by dsimp [s0]; rw [upd_ne _ _ rfl, hi]
          have e1 := sb_packPair (k := 40) (u := ocN) (r_v := ocI) (out := ocPkt) (scr := ocFlag)
            (fin_ne rfl) (fin_ne rfl) (fin_ne rfl) (fin_ne rfl) (fin_ne rfl) s0 hs0_flag
          let pkt := pairPacket (List.replicate n true) (List.replicate i true)
          have hpkt_def : pairProof (s0 ocN) (s0 ocI) ++ s0 ocPkt = pkt := by
            rw [hs0_n, hs0_i, hs0_pkt, List.append_nil]
          rw [hpkt_def] at e1
          let s1 := sbUpd s0 ocPkt pkt
          have e2 := hPoly s1
            (by dsimp [s1, s0]; rw [upd_ne _ _ rfl, upd_ne _ _ rfl, h27])
            (by dsimp [s1, s0]; rw [upd_ne _ _ rfl, upd_ne _ _ rfl, h32])
            (by dsimp [s1, s0]; rw [upd_ne _ _ rfl, upd_ne _ _ rfl, h33])
            (by dsimp [s1, s0]; rw [upd_ne _ _ rfl, upd_ne _ _ rfl, h34])
            (by dsimp [s1, s0]; rw [upd_ne _ _ rfl, upd_ne _ _ rfl, h35])
          have hs1_pkt : s1 ocPkt = pkt := by dsimp [s1]; rw [sbUpd_self]
          rw [hs1_pkt] at e2
          set Q := G.mach.queryCount pkt
          have hQ_eq : G.mach.cQ * (pkt.length + 1) ^ G.mach.kQ = Q := rfl
          rw [hQ_eq] at e2
          let s2 := sbUpd s1 ocQCtr (List.replicate Q true)
          have e3 := sb_decideRound G.mach Wmax Q s2 pkt [] rem
            (by dsimp [s2, s1, s0]; rw [upd_ne _ _ rfl, upd_ne _ _ rfl,
                upd_ne _ _ rfl, h13])
            (by dsimp [s2, s1, s0]; rw [upd_ne _ _ rfl, upd_ne _ _ rfl,
                upd_ne _ _ rfl, hrem])
            (by dsimp [s2]; rw [sbUpd_self, List.length_replicate])
            (by dsimp [s2, s1, s0]; rw [upd_ne _ _ rfl, upd_ne _ _ rfl,
                upd_ne _ _ rfl, hW])
            (by dsimp [s2, s1, s0]; rw [upd_ne _ _ rfl, upd_ne _ _ rfl,
                upd_ne _ _ rfl, herr])
            (by dsimp [s2, s1, s0]; rw [upd_ne _ _ rfl, upd_ne _ _ rfl,
                upd_ne _ _ rfl, h19])
            (by dsimp [s2, s1, s0]; rw [upd_ne _ _ rfl, upd_ne _ _ rfl,
                upd_ne _ _ rfl, h31])
          have hpkt_len : pkt.length = 2 * n + i + 1 := by
            dsimp [pkt, pairPacket]; rw [pairProof_length, List.length_replicate, List.length_replicate]
          have h1M : 1 ≤ M0 := by omega
          have hpkt_bd : pkt.length + 1 ≤ 4 * M0 := by omega
          have hM_one : 1 ≤ M0 ^ D := Nat.one_le_pow _ _ h1M
          have hM_lin : M0 ≤ M0 ^ D := by
            have h1D : 1 ≤ D := by dsimp [D, degQ]; omega
            simpa using Nat.pow_le_pow_right h1M h1D
          have hQ_bd : Q ≤ cQmax * M0 ^ degQ := by
            have h1 := Nat.pow_le_pow_left hpkt_bd G.mach.kQ
            rw [Nat.mul_pow] at h1
            have h2 := Nat.pow_le_pow_right h1M (le_max_left G.mach.kQ 1)
            calc Q ≤ G.mach.cQ * (4 ^ G.mach.kQ * M0 ^ G.mach.kQ) := Nat.mul_le_mul_left _ h1
              _ = cQmax * M0 ^ G.mach.kQ := by dsimp [cQmax]; ring
              _ ≤ cQmax * M0 ^ degQ := Nat.mul_le_mul_left _ h2
          have hQ_D : Q ≤ cQmax * M0 ^ D :=
            le_trans hQ_bd (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h1M
              (le_trans (Nat.le_add_right _ 1) (le_trans (le_max_right _ _) (le_max_left _ _)))))
          have hPoly_bd : Cp * (pkt.length + 1) ^ Dp ≤ Cp * 4 ^ Dp * M0 ^ D := by
            have h1 := Nat.pow_le_pow_left hpkt_bd Dp
            rw [Nat.mul_pow] at h1
            have h2 : M0 ^ Dp ≤ M0 ^ D := Nat.pow_le_pow_right h1M (by dsimp [D]; omega)
            calc Cp * (pkt.length + 1) ^ Dp ≤ Cp * (4 ^ Dp * M0 ^ Dp) := Nat.mul_le_mul_left _ h1
              _ = Cp * 4 ^ Dp * M0 ^ Dp := by ring
              _ ≤ Cp * 4 ^ Dp * M0 ^ D := Nat.mul_le_mul_left _ h2
          have hRound_bd : (Q + 1) * (15 * (Wmax + 2) + 20) + 2 ≤ 40 * cQmax * M0 ^ D + 80 * M0 ^ D := by
            have hW_bd : 15 * (Wmax + 2) + 20 ≤ 35 * M0 := by omega
            have hM_degQ : M0 ≤ M0 ^ degQ := by simpa using Nat.pow_le_pow_right h1M (le_max_right _ 1)
            have hQ1 : Q + 1 ≤ (cQmax + 1) * M0 ^ degQ := by
              have : 1 ≤ M0 ^ degQ := Nat.one_le_pow _ _ h1M
              have hq : cQmax * M0 ^ degQ + M0 ^ degQ = (cQmax + 1) * M0 ^ degQ := by ring
              omega
            have hprod : (Q + 1) * (15 * (Wmax + 2) + 20) ≤
                ((cQmax + 1) * M0 ^ degQ) * (35 * M0) := Nat.mul_le_mul hQ1 hW_bd
            have hpow : M0 ^ degQ * M0 ≤ M0 ^ D := by
              rw [← Nat.pow_succ]
              exact Nat.pow_le_pow_right h1M (le_trans (le_max_right _ _) (le_max_left _ _))
            have h35 : ((cQmax + 1) * M0 ^ degQ) * (35 * M0) ≤ 35 * (cQmax + 1) * M0 ^ D := by
              calc ((cQmax + 1) * M0 ^ degQ) * (35 * M0) = 35 * (cQmax + 1) * (M0 ^ degQ * M0) := by ring
                _ ≤ 35 * (cQmax + 1) * M0 ^ D := Nat.mul_le_mul_left _ hpow
            have hsum : 35 * (cQmax + 1) * M0 ^ D + 2 ≤ 40 * cQmax * M0 ^ D + 80 * M0 ^ D := by
              have heq : 35 * (cQmax + 1) * M0 ^ D = 35 * (cQmax * M0 ^ D) + 35 * M0 ^ D := by ring
              have h40 : 35 * (cQmax * M0 ^ D) ≤ 40 * cQmax * M0 ^ D := by
                calc 35 * (cQmax * M0 ^ D) ≤ 40 * (cQmax * M0 ^ D) := by omega
                  _ = 40 * cQmax * M0 ^ D := by ring
              omega
            omega
          dsimp only [decideOuterFn]
          have hQ_eq2 : G.mach.queryCount (pairPacket (List.replicate n true) (List.replicate i true)) = Q := rfl
          rw [hQ_eq2]
          cases hdr : decideRoundFn G.mach Wmax pkt Q [] rem with
          | none =>
              rw [hdr] at e3; dsimp only at e3
              dsimp only
              rcases e3 with ⟨sBad, hsBad, hsBad_err⟩
              have e_step : SB (sbDecideOuterStep G) st 0 sBad (C * M0 ^ D) := by
                have e_raw : SB (sbDecideOuterStep G) st 0 sBad
                    (1 + (14 * (s0 ocN).length + 7 * (s0 ocI).length + 20 +
                      (Cp * (pkt.length + 1) ^ Dp +
                        ((Q + 1) * (15 * (Wmax + 2) + 20) + 2 + 1)))) := by
                  cases hd
                  · exact sb_ifPop_false hmctr (sb_seq1 e1 (sb_seq1 e2 (sb_seq2_0 hsBad (sb_ret 0 _))))
                  · exact sb_ifPop_true hmctr (sb_seq1 e1 (sb_seq1 e2 (sb_seq2_0 hsBad (sb_ret 0 _))))
                rw [hs0_n, hs0_i, List.length_replicate, List.length_replicate] at e_raw
                refine sb_weaken e_raw ?_
                have hlin : 14 * n + 7 * i + 22 ≤ 100 * M0 ^ D :=
                  lin_scale_le (by omega) hM_lin
                have hCeq : Cp * 4 ^ Dp * M0 ^ D + (40 * cQmax * M0 ^ D + 80 * M0 ^ D) +
                    100 * M0 ^ D ≤ C * M0 ^ D := by
                  have h40 : 40 * cQmax * M0 ^ D ≤ 80 * cQmax * M0 ^ D :=
                    Nat.mul_le_mul_right _ (by omega)
                  have h180 : 80 * M0 ^ D + 100 * M0 ^ D ≤ 200 * M0 ^ D := by
                    have hlin0 : 180 * M0 ^ D ≤ 200 * M0 ^ D := Nat.mul_le_mul_right _ (by omega)
                    omega
                  have heq : (Cp * 4 ^ Dp + Cd * cPkt ^ Dd + 80 * cQmax + 200) * M0 ^ D =
                      Cp * 4 ^ Dp * M0 ^ D + Cd * cPkt ^ Dd * M0 ^ D +
                        80 * cQmax * M0 ^ D + 200 * M0 ^ D := by ring
                  dsimp [C]; rw [heq]; omega
                omega
              have hmult : C * M0 ^ D ≤ (m + 1 + 1) * (C * M0 ^ D) :=
                Nat.le_mul_of_pos_left _ (by omega)
              exact ⟨sBad, sb_weaken (sb_loop_exit e_step) hmult, hsBad_err⟩
          | some res =>
              rcases res with ⟨ans, rem'⟩
              rw [hdr] at e3; dsimp only at e3
              dsimp only
              let s3 := sbUpd (sbUpd (sbUpd s2 ocQCtr []) ocRem rem') ocAns ans.reverse
              have hans_len : ans.length = Q := by simpa using (decideRoundFn_bounds hdr).1
              have hs3_ans : s3 ocAns = ans.reverse := by dsimp [s3]; rw [sbUpd_self]
              have hs3_aux1 : s3 ocAux1 = [] := by
                dsimp [s3, s2, s1, s0]; rw [upd_ne _ _ rfl, upd_ne _ _ rfl,
                  upd_ne _ _ rfl, upd_ne _ _ rfl, upd_ne _ _ rfl,
                  upd_ne _ _ rfl, h38]
              have hs3_pkt : s3 ocPkt = pkt := by
                dsimp [s3, s2]; rw [upd_ne _ _ rfl, upd_ne _ _ rfl,
                  upd_ne _ _ rfl, upd_ne _ _ rfl, hs1_pkt]
              have hs3_arg : s3 ocArg = [] := by
                dsimp [s3, s2, s1, s0]; rw [upd_ne _ _ rfl, upd_ne _ _ rfl,
                  upd_ne _ _ rfl, upd_ne _ _ rfl, upd_ne _ _ rfl,
                  upd_ne _ _ rfl, h15]
              have hs3_flag : s3 ocFlag = [] := by
                dsimp [s3, s2, s1, s0]; rw [upd_ne _ _ rfl, upd_ne _ _ rfl,
                  upd_ne _ _ rfl, upd_ne _ _ rfl, upd_ne _ _ rfl,
                  upd_ne _ _ rfl, h31]
              have e4 := sb_revInto (k := 40) (src := ocAns) (dst := ocAux1) (fin_ne rfl) s3
              rw [hs3_ans, List.reverse_reverse, hs3_aux1, List.append_nil, List.length_reverse, hans_len] at e4
              let s4 := sbUpd (sbUpd s3 ocAns []) ocAux1 ans
              have hs4_flag : s4 ocFlag = [] := by
                dsimp [s4]; rw [upd_ne _ _ rfl, upd_ne _ _ rfl, hs3_flag]
              have e5 := sb_packPair (k := 40) (u := ocPkt) (r_v := ocAux1) (out := ocArg) (scr := ocFlag)
                (fin_ne rfl) (fin_ne rfl) (fin_ne rfl) (fin_ne rfl) (fin_ne rfl) s4 hs4_flag
              have hs4_pkt : s4 ocPkt = pkt := by
                dsimp [s4]; rw [upd_ne _ _ rfl, upd_ne _ _ rfl, hs3_pkt]
              have hs4_aux1 : s4 ocAux1 = ans := by dsimp [s4]; rw [sbUpd_self]
              have hs4_arg : s4 ocArg = [] := by
                dsimp [s4]; rw [upd_ne _ _ rfl, upd_ne _ _ rfl, hs3_arg]
              rw [hs4_pkt, hs4_aux1, hs4_arg, List.append_nil, hans_len] at e5
              let pa := pairPacket pkt ans
              have hpa_def : pairProof pkt ans = pa := rfl
              rw [hpa_def] at e5
              let s5 := sbUpd s4 ocArg pa
              have e6 := sb_clear ocAux1 s5
              have hs5_aux : (s5 ocAux1).length = Q := by
                dsimp [s5]; rw [upd_ne _ _ rfl, hs4_aux1, hans_len]
              rw [hs5_aux] at e6
              let s6 := sbUpd s5 ocAux1 []
              have e7 := sb_clear ocPkt s6
              have hs6_pkt : (s6 ocPkt).length = pkt.length := by
                dsimp [s6, s5]; rw [upd_ne _ _ rfl, upd_ne _ _ rfl, hs4_pkt]
              rw [hs6_pkt] at e7
              let s7 := sbUpd s6 ocPkt []
              have e8 := hDec s7 (fun r hr => by
                dsimp [s7, s6, s5, s4, s3, s2, s1, s0]
                rw [upd_lt12 _ _ ‹_ < 12› rfl, upd_lt12 _ _ ‹_ < 12› rfl,
                  upd_lt12 _ _ ‹_ < 12› rfl, upd_lt12 _ _ ‹_ < 12› rfl,
                  upd_lt12 _ _ ‹_ < 12› rfl, upd_lt12 _ _ ‹_ < 12› rfl,
                  upd_lt12 _ _ ‹_ < 12› rfl, upd_lt12 _ _ ‹_ < 12› rfl,
                  upd_lt12 _ _ ‹_ < 12› rfl, upd_lt12 _ _ ‹_ < 12› rfl,
                  upd_lt12 _ _ ‹_ < 12› rfl]
                exact hc0 r hr)
              have hs7_arg : s7 ocArg = pa := by
                dsimp [s7, s6, s5]; rw [upd_ne _ _ rfl, upd_ne _ _ rfl, sbUpd_self]
              rw [hs7_arg] at e8
              have hpa_len : pa.length = 2 * pkt.length + Q + 1 := by
                dsimp [pa, pairPacket]; rw [pairProof_length, hans_len]
              have e9 := sb_clear ocArg s7
              rw [hs7_arg, hpa_len] at e9
              let s8 := sbUpd s7 ocArg []
              set b := decide (BinaryMachine.evaluate G.mach.p_dec pa
                (bmClock G.mach.cd G.mach.kd pa) = some true)
              have e10 := sb_push ocGRev b s8
              let s9 := sbUpd s8 ocGRev (b :: s8 ocGRev)
              have e11 := sb_push ocI true s9
              let s10 := sbUpd s9 ocI (true :: s9 ocI)
              have e_tail : SB (sbDecideOuterEval G) s3 1 s10
                  ((3 * Q + 2) + (14 * pkt.length + 7 * Q + 20) + (2 * Q + 2) + (2 * pkt.length + 2) +
                    (Cd * (pa.length + 2) ^ Dd + ((2 * (2 * pkt.length + Q + 1) + 2) + (1 + (1 + 1))))) := by
                have e_clr := sb_seq1 e9 (sb_seq1 e10 (sb_seq1 e11 (sb_ret (1 : Fin 2) s10)))
                have e_dec : SB (sbSeq3 (sbRunClockedBM G.mach.p_dec G.mach.cd G.mach.kd 28 ocArg)
                    (sbSeq1 (sbClear 40 ocArg)
                      (sbSeq1 (.push ocGRev true) (sbSeq1 (.push ocI true) (sbRet (1 : Fin 2)))))
                    (sbSeq1 (sbClear 40 ocArg)
                      (sbSeq1 (.push ocGRev false) (sbSeq1 (.push ocI true) (sbRet (1 : Fin 2)))))
                    (sbSeq1 (sbClear 40 ocArg)
                      (sbSeq1 (.push ocGRev false) (sbSeq1 (.push ocI true) (sbRet (1 : Fin 2))))))
                    s7 (1 : Fin 2) s10
                    (Cd * (pa.length + 2) ^ Dd + ((2 * (2 * pkt.length + Q + 1) + 2) + (1 + (1 + 1)))) := by
                  cases hev : BinaryMachine.evaluate G.mach.p_dec pa (bmClock G.mach.cd G.mach.kd pa) with
                  | none =>
                      have hb : b = false := by simp [b, hev]
                      rw [hev] at e8; dsimp only at e8; rw [hb] at e_clr
                      exact sb_seq3_2 e8 e_clr
                  | some b0 =>
                      cases b0
                      · have hb : b = false := by simp [b, hev]
                        rw [hev] at e8; dsimp only at e8; rw [hb] at e_clr
                        exact sb_seq3_1 e8 e_clr
                      · have hb : b = true := by simp [b, hev]
                        rw [hev] at e8; dsimp only at e8; rw [hb] at e_clr
                        exact sb_seq3_0 e8 e_clr
                have e_pre := sb_seq1 e4 (sb_seq1 e5 (sb_seq1 e6 (sb_seq1 e7 e_dec)))
                simpa [sbDecideOuterEval, Nat.add_assoc] using e_pre
              have hDec_bd : Cd * (pa.length + 2) ^ Dd ≤ Cd * cPkt ^ Dd * M0 ^ D := by
                have hpa2 : pa.length + 2 ≤ cPkt * M0 ^ degQ := by
                  have hM_degQ : M0 ≤ M0 ^ degQ := by simpa using Nat.pow_le_pow_right h1M (le_max_right _ 1)
                  have h2p : 2 * pkt.length + 3 ≤ 4 * M0 ^ degQ := lin_scale_le (by omega) hM_degQ
                  have hc : cQmax * M0 ^ degQ + 4 * M0 ^ degQ = cPkt * M0 ^ degQ := by dsimp [cPkt]; ring
                  omega
                exact mul_pow_scale_le h1M hpa2 (by dsimp [D]; omega)
              have e_step : SB (sbDecideOuterStep G) st 1 s10 (C * M0 ^ D) := by
                have e_raw : SB (sbDecideOuterStep G) st 1 s10
                    (1 + (14 * (s0 ocN).length + 7 * (s0 ocI).length + 20 +
                      (Cp * (pkt.length + 1) ^ Dp +
                        (((Q + 1) * (15 * (Wmax + 2) + 20) + 2) +
                          ((3 * Q + 2) + (14 * pkt.length + 7 * Q + 20) + (2 * Q + 2) +
                            (2 * pkt.length + 2) + (Cd * (pa.length + 2) ^ Dd +
                              ((2 * (2 * pkt.length + Q + 1) + 2) + (1 + (1 + 1))))))))) := by
                  cases hd
                  · exact sb_ifPop_false hmctr (sb_seq1 e1 (sb_seq1 e2 (sb_seq2_1 e3 e_tail)))
                  · exact sb_ifPop_true hmctr (sb_seq1 e1 (sb_seq1 e2 (sb_seq2_1 e3 e_tail)))
                rw [hs0_n, hs0_i, List.length_replicate, List.length_replicate] at e_raw
                refine sb_weaken e_raw ?_
                have hlin : 14 * n + 7 * i + 20 * pkt.length + 60 ≤ 120 * M0 ^ D :=
                  lin_scale_le (by omega) hM_lin
                have h14Q : 14 * Q ≤ 40 * cQmax * M0 ^ D := by
                  have : 14 * Q ≤ 14 * (cQmax * M0 ^ D) := Nat.mul_le_mul_left 14 hQ_D
                  have h40 : 14 * (cQmax * M0 ^ D) ≤ 40 * (cQmax * M0 ^ D) := by omega
                  calc 14 * Q ≤ 40 * (cQmax * M0 ^ D) := le_trans this h40
                    _ = 40 * cQmax * M0 ^ D := by ring
                have hsum : Cp * 4 ^ Dp * M0 ^ D + Cd * cPkt ^ Dd * M0 ^ D +
                    (40 * cQmax * M0 ^ D + 80 * M0 ^ D) + 40 * cQmax * M0 ^ D + 120 * M0 ^ D =
                    C * M0 ^ D := by dsimp [C]; ring
                rw [← hsum]; omega
              have h_s10_base : ∀ r : Fin 40,
                  [26, 12, 27, 23, 13, 38, 15, 30, 25].any (Nat.beq r.val) = false → s10 r = st r := by
                intro r hne
                simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_false_iff] at hne
                rcases hne with ⟨h26r, h12r, h27r, h23r, h13r, h38r, h15r, h30r, h25r⟩
                dsimp [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0]
                rw [upd_ne _ _ h25r, upd_ne _ _ h30r, upd_ne _ _ h15r, upd_ne _ _ h12r,
                  upd_ne _ _ h38r, upd_ne _ _ h15r, upd_ne _ _ h38r, upd_ne _ _ h13r,
                  upd_ne _ _ h13r, upd_ne _ _ h23r, upd_ne _ _ h27r, upd_ne _ _ h27r,
                  upd_ne _ _ h12r, upd_ne _ _ h26r]
              have hs10_x : s10 ocX = st ocX := h_s10_base _ rfl
              have hs10_g : s10 ocGRev = (gAcc ++ [b]).reverse := by
                dsimp [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0]
                rw [upd_ne _ _ rfl, sbUpd_self, upd_ne _ _ rfl, upd_ne _ _ rfl,
                  upd_ne _ _ rfl, upd_ne _ _ rfl, upd_ne _ _ rfl, upd_ne _ _ rfl,
                  upd_ne _ _ rfl, upd_ne _ _ rfl, upd_ne _ _ rfl, upd_ne _ _ rfl,
                  upd_ne _ _ rfl, upd_ne _ _ rfl, hg, List.reverse_append]; rfl
              have hrem'_le : rem'.length ≤ rem.length := (decideRoundFn_bounds hdr).2
              have hM0' : n + (i + 1 + m) + Wmax + 2 ≤ M0 := by omega
              have hih := ih (i + 1) s10 (gAcc ++ [b]) rem' M0
                ((h_s10_base ocN rfl).trans hn)
                (by dsimp [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0]
                    rw [sbUpd_self, upd_ne _ _ rfl, upd_ne _ _ rfl, upd_ne _ _ rfl, upd_ne _ _ rfl,
                      upd_ne _ _ rfl, upd_ne _ _ rfl, upd_ne _ _ rfl, upd_ne _ _ rfl,
                      upd_ne _ _ rfl, upd_ne _ _ rfl, upd_ne _ _ rfl, upd_ne _ _ rfl,
                      upd_ne _ _ rfl, hi, ← List.replicate_succ])
                (by dsimp [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0]
                    rw [upd_ne _ _ rfl, upd_ne _ _ rfl, upd_ne _ _ rfl, upd_ne _ _ rfl,
                      upd_ne _ _ rfl, upd_ne _ _ rfl, upd_ne _ _ rfl, upd_ne _ _ rfl,
                      upd_ne _ _ rfl, upd_ne _ _ rfl, upd_ne _ _ rfl, upd_ne _ _ rfl,
                      upd_ne _ _ rfl, sbUpd_self]; exact htl)
                hs10_g
                (by dsimp [s10, s9, s8, s7, s6, s5, s4, s3]
                    rw [upd_ne _ _ rfl, upd_ne _ _ rfl, upd_ne _ _ rfl, upd_ne _ _ rfl,
                      upd_ne _ _ rfl, upd_ne _ _ rfl, upd_ne _ _ rfl, upd_ne _ _ rfl,
                      upd_ne _ _ rfl, sbUpd_self])
                ((h_s10_base ocWMax rfl).trans hW) ((h_s10_base ocErr rfl).trans herr)
                (fun r hr => by rw [h_s10_base r (bmem_lt12 hr rfl)]; exact hc0 r hr)
                (by dsimp [s10, s9, s8, s7]; rw [upd_ne _ _ rfl, upd_ne _ _ rfl, upd_ne _ _ rfl, sbUpd_self])
                (by dsimp [s10, s9, s8, s7, s6, s5, s4]
                    rw [upd_ne _ _ rfl, upd_ne _ _ rfl, upd_ne _ _ rfl, upd_ne _ _ rfl,
                      upd_ne _ _ rfl, upd_ne _ _ rfl, upd_ne _ _ rfl, sbUpd_self])
                (by dsimp [s10, s9, s8]; rw [upd_ne _ _ rfl, upd_ne _ _ rfl, sbUpd_self])
                ((h_s10_base ocCnt rfl).trans h19)
                (by dsimp [s10, s9, s8, s7, s6, s5, s4, s3]
                    rw [upd_ne _ _ rfl, upd_ne _ _ rfl, upd_ne _ _ rfl, upd_ne _ _ rfl,
                      upd_ne _ _ rfl, upd_ne _ _ rfl, upd_ne _ _ rfl, upd_ne _ _ rfl,
                      upd_ne _ _ rfl, upd_ne _ _ rfl, sbUpd_self])
                ((h_s10_base ocFlag rfl).trans h31) ((h_s10_base ocBase rfl).trans h32)
                ((h_s10_base ocPow rfl).trans h33) ((h_s10_base ocScr1 rfl).trans h34)
                ((h_s10_base ocScr2 rfl).trans h35)
                (by dsimp [s10, s9, s8, s7, s6]
                    rw [upd_ne _ _ rfl, upd_ne _ _ rfl, upd_ne _ _ rfl, upd_ne _ _ rfl, sbUpd_self])
                hM0'
              cases hdo : decideOuterFn G Wmax n m (i + 1) (gAcc ++ [b]) rem' with
              | none =>
                  rw [hdo] at hih; dsimp only at hih
                  rcases hih with ⟨sBad, hsBad, hsBad_err⟩
                  have hcomb := sb_loop_step e_step hsBad
                  have hsum : C * M0 ^ D + (m + 1) * (C * M0 ^ D) = (m + 1 + 1) * (C * M0 ^ D) := by ring
                  exact ⟨sBad, by rwa [hsum] at hcomb, hsBad_err⟩
              | some gEnd =>
                  rw [hdo] at hih; dsimp only at hih
                  rcases hih with ⟨sEnd, hsEnd, hsEnd_g, hsEnd_err, hsEnd_c0,
                    hsEnd_aux, hsEnd_arg, hsEnd_fl, hsEnd_x⟩
                  have hcomb := sb_loop_step e_step hsEnd
                  have hsum : C * M0 ^ D + (m + 1) * (C * M0 ^ D) = (m + 1 + 1) * (C * M0 ^ D) := by ring
                  exact ⟨sEnd, by rwa [hsum] at hcomb, hsEnd_g, hsEnd_err, hsEnd_c0,
                    hsEnd_aux, hsEnd_arg, hsEnd_fl, by rw [hsEnd_x, hs10_x]⟩

private lemma sb_decideOuter (G : ClockedOracleTransducer) :
    ∃ C D : Nat, ∀ (Wmax n m i : Nat) (st : SBState 40) (gAcc rem : Word),
      st ocN = List.replicate n true → st ocI = List.replicate i true →
      (st ocMCtr).length = m → st ocGRev = gAcc.reverse → st ocRem = rem →
      st ocWMax = List.replicate Wmax true → st ocErr = [] →
      (∀ r : Fin 40, r.val < 12 → st r = []) →
      st ocPkt = [] → st ocAns = [] → st ocArg = [] → st ocCnt = [] →
      st ocQCtr = [] → st ocFlag = [] → st ocBase = [] → st ocPow = [] →
      st ocScr1 = [] → st ocScr2 = [] → st ocAux1 = [] →
      match decideOuterFn G Wmax n m i gAcc rem with
      | some gEnd =>
          ∃ st', SB (sbDecideOuter G) st 1 st' (C * (n + i + m + Wmax + 2) ^ D) ∧
            st' ocGRev = gEnd.reverse ∧ (∀ r : Fin 40, r.val < 12 → st' r = []) ∧
            st' ocAux1 = [] ∧ st' ocArg = [] ∧ st' ocFlag = [] ∧ st' ocX = st ocX
      | none =>
          ∃ st', SB (sbDecideOuter G) st 0 st' (C * (n + i + m + Wmax + 2) ^ D) := by
  obtain ⟨Cl, Dl, hLoop⟩ := sb_decideOuter_loop G
  let D := Dl + 1
  let C := Cl + 4
  refine ⟨C, D, fun Wmax n m i st gAcc rem hn hi hm hg hrem hW herr hc0
      h12 h13 h15 h19 h27 h31 h32 h33 h34 h35 h38 => ?_⟩
  let M0 := n + (i + m) + Wmax + 2
  have hl := hLoop Wmax n m i st gAcc rem M0 hn hi hm hg hrem hW herr hc0
    h12 h13 h15 h19 h27 h31 h32 h33 h34 h35 h38 le_rfl
  have h1M : 1 ≤ M0 := by dsimp [M0]; omega
  have hcost : (m + 1) * (Cl * M0 ^ Dl) + 2 ≤ C * (n + i + m + Wmax + 2) ^ D := by
    have hM_eq : n + i + m + Wmax + 2 = M0 := by omega
    rw [hM_eq]
    have hm_le : m + 1 ≤ M0 := by dsimp [M0]; omega
    have h1 : (m + 1) * (Cl * M0 ^ Dl) ≤ M0 * (Cl * M0 ^ Dl) := Nat.mul_le_mul_right _ hm_le
    have h2 : M0 * (Cl * M0 ^ Dl) = Cl * M0 ^ D := by dsimp [D]; rw [Nat.pow_succ]; ring
    have hMD : 1 ≤ M0 ^ D := Nat.one_le_pow _ _ h1M
    have h4 : 2 ≤ 4 * M0 ^ D := by omega
    have hsum : Cl * M0 ^ D + 4 * M0 ^ D = C * M0 ^ D := by dsimp [C]; ring
    omega
  dsimp only [sbDecideOuter]
  cases hdo : decideOuterFn G Wmax n m i gAcc rem with
  | none =>
      rw [hdo] at hl; dsimp only at hl
      rcases hl with ⟨sBad, hsBad, hsBad_err⟩
      exact ⟨sBad, sb_weaken (sb_seq1 hsBad (sb_ifPop_empty hsBad_err (sb_ret 0 _))) hcost⟩
  | some gEnd =>
      rw [hdo] at hl; dsimp only at hl
      rcases hl with ⟨sEnd, hsEnd, hsEnd_g, hsEnd_err, hsEnd_c0,
        hsEnd_aux, hsEnd_arg, hsEnd_fl, hsEnd_x⟩
      have ep := sb_ifPop_true (B0 := sbRet (0 : Fin 2)) (Bf := sbRet (0 : Fin 2))
        hsEnd_err (sb_ret (1 : Fin 2) (sbUpd sEnd ocErr []))
      refine ⟨sbUpd sEnd ocErr [], sb_weaken (sb_seq1 hsEnd ep) hcost, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [upd_ne _ _ rfl, hsEnd_g]
      · intro r hr; rw [upd_lt12 _ _ ‹_ < 12› rfl]; exact hsEnd_c0 r hr
      · rw [upd_ne _ _ rfl, hsEnd_aux]
      · rw [upd_ne _ _ rfl, hsEnd_arg]
      · rw [upd_ne _ _ rfl, hsEnd_fl]
      · rw [upd_ne _ _ rfl, hsEnd_x]

private def sbOptDecide (G : ClockedOracleTransducer) (pD : BinaryMachine.Program)
    (ctD ktD cwA kwA : Nat) : StackBlock 40 2 :=
  sbSeq2 (sbUnpackPairTotal 40 ocPkt ocX ocRem ocFlag)
    (sbSeq1 (sbOptSetup G cwA kwA)
      (sbSeq2 (sbDecideOuter G) (sbRet 0)
        (sbSeq1 (sbRevInto 40 ocGRev ocAux1)
          (sbSeq1 (sbPackPair 40 ocX ocAux1 ocArg ocFlag)
            (sbSeq3 (sbRunClockedBM pD ctD ktD 28 ocArg) (sbRet 1) (sbRet 0) (sbRet 0))))))
    (sbRet 0)

/-- Compiled clocked `BinaryMachine.Program` realizing `optDecideFn` on paired `(x, a)` inputs. -/
lemma sb_optDecide_compiled (G : ClockedOracleTransducer) (pD : BinaryMachine.Program)
    (ctD ktD cwA kwA : Nat) :
    ∃ p ct kt, ∀ pkt : Word,
      BinaryMachine.evaluate p pkt (bmClock ct kt pkt) =
        some (match unpackPairProof pkt with
          | some (x, a) => optDecideFn G pD ctD ktD cwA kwA x a
          | none => false) := by
  obtain ⟨Cs, Ds, hSetup⟩ := sb_optSetup G cwA kwA
  obtain ⟨Co, Do, hOuter⟩ := sb_decideOuter G
  obtain ⟨Cd, Dd, hDec⟩ := sb_runClockedBM_poly pD ctD ktD 28 ocArg
    (Nat.le_of_ble_eq_true rfl)
  let degM := max G.k_out 1
  let degL := max (degM * G.mach.kL) (max degM 1)
  let degW := max (degL * kwA) (max degL 1)
  let degB := max degW 1
  let cM := G.c_out + 2
  let cL := G.mach.cL * cM ^ G.mach.kL + 1
  let cW := cwA * cL ^ kwA + 1
  let cB := cM + cW + 4
  let D := max (max Ds (degB * Do)) (max (degM * Dd) (max Dd degM))
  let C := Cs + Co * cB ^ Do + Cd * (cM + 4) ^ Dd + 20 * cM + 80
  refine sbCompileDecider 25 (sbOptDecide G pD ctD ktD cwA kwA)
    (fun pkt => match unpackPairProof pkt with
      | some (x, a) => optDecideFn G pD ctD ktD cwA kwA x a
      | none => false) C D (fun pkt => ?_)
  let M := pkt.length + 2
  have hM1 : 1 ≤ M := by dsimp [M]; omega
  have hM_one : 1 ≤ M ^ D := Nat.one_le_pow _ _ hM1
  have hM_lin : M ≤ M ^ D := by
    have : 1 ≤ D := by dsimp [D, degM]; omega
    simpa using Nat.pow_le_pow_right hM1 this
  let init : SBState 40 := fun i => if i.val = 12 then pkt else []
  have h12 : init ocPkt = pkt := by dsimp [init]
  have h_ne12 : ∀ r : Fin 40, r.val ≠ 12 → init r = [] := fun r h => by dsimp [init]; simp [h]
  have eu := sb_unpackPairTotal (k := 40) (pkt := ocPkt) (rU := ocX) (rV := ocRem) (rScr := ocFlag)
    (fin_ne rfl) (fin_ne rfl) (fin_ne rfl) (fin_ne rfl) (fin_ne rfl) (fin_ne rfl)
    init (h_ne12 _ (nat_ne_of_beq_false rfl)) (h_ne12 _ (nat_ne_of_beq_false rfl))
    (h_ne12 _ (nat_ne_of_beq_false rfl))
  rw [h12] at eu
  rcases eu with ⟨stU, hstU, hstU_some, hstU_none⟩
  cases hup : unpackPairProof pkt with
  | none =>
      rw [hup] at hstU; dsimp only at hstU ⊢
      have hcost : 20 * pkt.length + 30 + 1 ≤ C * (pkt.length + 2) ^ D := by
        have h1 : 20 * pkt.length + 31 ≤ 80 * M ^ D := lin_scale_le (by dsimp [M]; omega) hM_lin
        have hC : 80 ≤ C := by dsimp [C]; omega
        have h2 : 80 * M ^ D ≤ C * M ^ D := Nat.mul_le_mul_right _ hC
        dsimp [M] at h1 h2 ⊢; omega
      exact ⟨stU, sb_weaken (sb_seq2_1 hstU (sb_ret 0 stU)) hcost⟩
  | some xa =>
      rcases xa with ⟨x, a⟩
      rw [hup] at hstU; dsimp only at hstU ⊢
      have hx_len : x.length + a.length ≤ pkt.length := unpackPairProof_len_le' hup
      have hstU_eq := hstU_some x a hup
      subst hstU_eq
      let sU := sbUpd (sbUpd (sbUpd init ocPkt []) ocX x) ocRem a
      have hsU_zero : ∀ r : Fin 40, (Nat.beq r.val 22 || Nat.beq r.val 23) = false → sU r = [] := by
        intro r hne
        simp only [Bool.or_eq_false_iff] at hne
        dsimp [sU]; rw [upd_ne _ _ hne.2, upd_ne _ _ hne.1]
        by_cases h12' : r = ocPkt
        · rw [h12', sbUpd_self]
        · rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne h12')]
          exact h_ne12 r (Fin.val_ne_of_ne h12')
      have hsU_x : sU ocX = x := by dsimp [sU]; rw [upd_ne _ _ rfl, sbUpd_self]
      have hsU_rem : sU ocRem = a := by dsimp [sU]; rw [sbUpd_self]
      have e_setup := hSetup sU
        (hsU_zero _ rfl) (hsU_zero _ rfl) (hsU_zero _ rfl) (hsU_zero _ rfl) (hsU_zero _ rfl)
        (hsU_zero _ rfl) (hsU_zero _ rfl) (hsU_zero _ rfl) (hsU_zero _ rfl) (hsU_zero _ rfl)
      rw [hsU_x] at e_setup; dsimp only at e_setup
      let n := x.length
      set mOut := G.outLen (List.replicate n true)
      set Lmax := G.mach.cL * (2 * n + mOut + 2) ^ G.mach.kL
      set Wmax := cwA * (Lmax + 1) ^ kwA
      let sMid := sbUpd (sbUpd (sbUpd sU ocN (List.replicate n true))
        ocMCtr (List.replicate mOut true)) ocWMax (List.replicate Wmax true)
      have hsMid_zero : ∀ r : Fin 40,
          [22, 23, 24, 26, 28].any (Nat.beq r.val) = false → sMid r = [] := by
        intro r hne
        simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_false_iff] at hne
        rcases hne with ⟨h22r, h23r, h24r, h26r, h28r⟩
        dsimp [sMid]; rw [upd_ne _ _ h28r, upd_ne _ _ h26r, upd_ne _ _ h24r]
        exact hsU_zero r (by simp [h22r, h23r])
      have e_outer := hOuter Wmax n mOut 0 sMid [] a
        (by dsimp [sMid]; rw [upd_ne _ _ rfl, upd_ne _ _ rfl, sbUpd_self])
        (by simpa using hsMid_zero ocI rfl)
        (by dsimp [sMid]; rw [upd_ne _ _ rfl, sbUpd_self, List.length_replicate])
        (by simpa using hsMid_zero ocGRev rfl)
        (by dsimp [sMid]; rw [upd_ne _ _ rfl, upd_ne _ _ rfl, upd_ne _ _ rfl, hsU_rem])
        (by dsimp [sMid]; rw [sbUpd_self])
        (hsMid_zero _ rfl) (fun r hr => hsMid_zero r (bmem_lt12 hr rfl))
        (hsMid_zero _ rfl) (hsMid_zero _ rfl) (hsMid_zero _ rfl) (hsMid_zero _ rfl)
        (hsMid_zero _ rfl) (hsMid_zero _ rfl) (hsMid_zero _ rfl) (hsMid_zero _ rfl)
        (hsMid_zero _ rfl) (hsMid_zero _ rfl) (hsMid_zero _ rfl)
      obtain ⟨hmOut_bd, _, _, hWmax_bd⟩ := opt_transcript_bounds G cwA kwA n M (by dsimp [M, n]; omega)
      have hM_degB : M ≤ M ^ degB := by simpa using Nat.pow_le_pow_right hM1 (le_max_right _ 1)
      have hmOut_B : mOut ≤ cM * M ^ degB :=
        le_trans hmOut_bd (Nat.mul_le_mul (by dsimp [cM]; omega)
          (Nat.pow_le_pow_right hM1 (by dsimp [degB, degW, degL, degM]; omega)))
      have hWmax_B : Wmax ≤ cW * M ^ degB :=
        le_trans hWmax_bd (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right hM1 (by dsimp [degB, degW, degL, degM]; omega)))
      have hB_out : n + 0 + mOut + Wmax + 2 ≤ cB * M ^ degB := by
        have hn2 : n + 2 ≤ 4 * M ^ degB := lin_scale_le (by dsimp [M, n]; omega) hM_degB
        have hcb : cM * M ^ degB + cW * M ^ degB + 4 * M ^ degB = cB * M ^ degB := by dsimp [cB]; ring
        omega
      have hOuter_bd : Co * (n + 0 + mOut + Wmax + 2) ^ Do ≤ Co * cB ^ Do * M ^ D :=
        mul_pow_scale_le hM1 hB_out (le_trans (le_max_right _ _) (le_max_left _ _))
      have hSetup_bd : Cs * (n + 2) ^ Ds ≤ Cs * M ^ D :=
        Nat.mul_le_mul_left Cs (le_trans (Nat.pow_le_pow_left (by dsimp [M, n]; omega) Ds)
          (Nat.pow_le_pow_right hM1 (le_trans (le_max_left _ _) (le_max_left _ _))))
      have hsum_all : Cs * M ^ D + Co * cB ^ Do * M ^ D + Cd * (cM + 4) ^ Dd * M ^ D +
          20 * cM * M ^ D + 80 * M ^ D = C * (pkt.length + 2) ^ D := by dsimp [C, M]; ring
      have hdo_cases : decideOuterFn G Wmax n mOut 0 [] a = none ∨
          ∃ g, decideOuterFn G Wmax n mOut 0 [] a = some g := by
        cases decideOuterFn G Wmax n mOut 0 [] a with
        | none => exact Or.inl rfl
        | some g => exact Or.inr ⟨g, rfl⟩
      rcases hdo_cases with hdo | ⟨g, hdo⟩
      · have hopt_eq : optDecideFn G pD ctD ktD cwA kwA x a = false := by
          dsimp only [optDecideFn]
          change (match decideOuterFn G Wmax n mOut 0 [] a with | none => false | some _ => _) = false
          rw [hdo]
        simp only [hopt_eq, Bool.false_eq_true, ↓reduceIte]
        rw [hdo] at e_outer; dsimp only at e_outer
        rcases e_outer with ⟨sBad, hsBad⟩
        have hlin : (20 * pkt.length + 30) + 1 ≤ 80 * M ^ D :=
          lin_scale_le (by dsimp [M]; omega) hM_lin
        have h_bd : (20 * pkt.length + 30) + (Cs * (n + 2) ^ Ds +
            (Co * (n + 0 + mOut + Wmax + 2) ^ Do + 1)) ≤ C * (pkt.length + 2) ^ D := by
          rw [← hsum_all]; omega
        exact ⟨sBad, sb_weaken (sb_seq2_0 hstU (sb_seq1 e_setup (sb_seq2_0 hsBad (sb_ret 0 _)))) h_bd⟩
      · have hopt_eq : optDecideFn G pD ctD ktD cwA kwA x a =
            decide (BinaryMachine.evaluate pD (pairPacket x g) (bmClock ctD ktD (pairPacket x g)) = some true) := by
          dsimp only [optDecideFn]
          change (match decideOuterFn G Wmax n mOut 0 [] a with | none => false | some g => _) = _
          rw [hdo]
        simp only [hopt_eq]
        rw [hdo] at e_outer; dsimp only at e_outer
        rcases e_outer with ⟨sEnd, hsEnd, hsEnd_g, hsEnd_c0, hsEnd_aux, hsEnd_arg, hsEnd_fl, hsEnd_x⟩
        have hg_len : g.length = mOut := by simpa using decideOuterFn_bounds hdo
        have hsEnd_x' : sEnd ocX = x := by
          rw [hsEnd_x]; dsimp [sMid]
          rw [upd_ne _ _ rfl, upd_ne _ _ rfl,
            upd_ne _ _ rfl, hsU_x]
        have e_rev := sb_revInto (k := 40) (src := ocGRev) (dst := ocAux1) (fin_ne rfl) sEnd
        rw [hsEnd_g, List.reverse_reverse, hsEnd_aux, List.append_nil, List.length_reverse, hg_len] at e_rev
        let s1 := sbUpd (sbUpd sEnd ocGRev []) ocAux1 g
        have hs1_flag : s1 ocFlag = [] := by
          dsimp [s1]; rw [upd_ne _ _ rfl, upd_ne _ _ rfl, hsEnd_fl]
        have e_pack := sb_packPair (k := 40) (u := ocX) (r_v := ocAux1) (out := ocArg) (scr := ocFlag)
          (fin_ne rfl) (fin_ne rfl) (fin_ne rfl) (fin_ne rfl) (fin_ne rfl) s1 hs1_flag
        have hs1_x : s1 ocX = x := by
          dsimp [s1]; rw [upd_ne _ _ rfl, upd_ne _ _ rfl, hsEnd_x']
        have hs1_aux : s1 ocAux1 = g := by dsimp [s1]; rw [sbUpd_self]
        have hs1_arg : s1 ocArg = [] := by
          dsimp [s1]; rw [upd_ne _ _ rfl, upd_ne _ _ rfl, hsEnd_arg]
        rw [hs1_x, hs1_aux, hs1_arg, List.append_nil, hg_len] at e_pack
        let pa := pairPacket x g
        have hpa_def : pairProof x g = pa := rfl
        rw [hpa_def] at e_pack
        let s2 := sbUpd s1 ocArg pa
        have hs2_arg : s2 ocArg = pa := by dsimp [s2]; rw [sbUpd_self]
        have e_dec := hDec s2 (fun r hr => by
          dsimp [s2, s1]
          rw [upd_lt12 _ _ ‹_ < 12› rfl,
            upd_lt12 _ _ ‹_ < 12› rfl,
            upd_lt12 _ _ ‹_ < 12› rfl]
          exact hsEnd_c0 r hr)
        rw [hs2_arg] at e_dec
        have hpa_len : pa.length = 2 * n + mOut + 1 := by
          dsimp [pa, pairPacket]; rw [pairProof_length, hg_len]
        have hM_degM : M ≤ M ^ degM := by simpa using Nat.pow_le_pow_right hM1 (le_max_right _ 1)
        have hpa2_bd : pa.length + 2 ≤ (cM + 4) * M ^ degM := by
          have h2n3 : 2 * n + 3 ≤ 4 * M ^ degM := lin_scale_le (by dsimp [M, n]; omega) hM_degM
          have hsum : G.c_out * M ^ degM + 4 * M ^ degM + 2 * M ^ degM = (cM + 4) * M ^ degM := by
            dsimp [cM]; ring
          have h1 := Nat.add_le_add hmOut_bd (by dsimp [degM] at h2n3; exact h2n3)
          dsimp [degM] at hsum ⊢; omega
        have hDec_bd : Cd * (pa.length + 2) ^ Dd ≤ Cd * (cM + 4) ^ Dd * M ^ D :=
          mul_pow_scale_le hM1 hpa2_bd (by dsimp [D]; omega)
        have hmOut_lin : 14 * n + 10 * mOut + 25 ≤ 20 * cM * M ^ D := by
          have hn25 : 14 * n + 25 ≤ 20 * M ^ D := lin_scale_le (by dsimp [M, n]; omega) hM_lin
          have hm_D : mOut ≤ cM * M ^ D := le_trans hmOut_bd (Nat.mul_le_mul
            (by dsimp [cM]; omega) (Nat.pow_le_pow_right hM1 (by dsimp [D]; omega)))
          have hcM2 : 2 ≤ cM := by dsimp [cM]; omega
          have h1 : 20 + 10 * cM ≤ 20 * cM := by omega
          have h20c : 20 * M ^ D + 10 * (cM * M ^ D) ≤ 20 * cM * M ^ D := by
            calc 20 * M ^ D + 10 * (cM * M ^ D) = (20 + 10 * cM) * M ^ D := by ring
              _ ≤ 20 * cM * M ^ D := Nat.mul_le_mul_right _ h1
          have hsum1 := Nat.add_le_add hn25 (Nat.mul_le_mul_left 10 hm_D)
          have hreord : 14 * n + 10 * mOut + 25 = (14 * n + 25) + 10 * mOut := by omega
          rw [hreord]; exact le_trans hsum1 h20c
        have hlin : (20 * pkt.length + 30) ≤ 80 * M ^ D :=
          lin_scale_le (by dsimp [M]; omega) hM_lin
        have h_bd : (20 * pkt.length + 30) + (Cs * (n + 2) ^ Ds +
            (Co * (n + 0 + mOut + Wmax + 2) ^ Do +
              ((3 * mOut + 2) + ((14 * n + 7 * mOut + 20) + (Cd * (pa.length + 2) ^ Dd + 1))))) ≤
            C * (pkt.length + 2) ^ D := by
          rw [← hsum_all]; omega
        cases hev : BinaryMachine.evaluate pD pa (bmClock ctD ktD pa) with
        | none =>
            rw [hev] at e_dec; dsimp only at e_dec
            simp only [decide_eq_true_eq, reduceCtorEq, ↓reduceIte]
            exact ⟨_, sb_weaken (sb_seq2_0 hstU (sb_seq1 e_setup (sb_seq2_1 hsEnd
              (sb_seq1 e_rev (sb_seq1 e_pack (sb_seq3_2 e_dec (sb_ret 0 _))))))) h_bd⟩
        | some b0 =>
            cases b0
            · rw [hev] at e_dec; dsimp only at e_dec
              simp only [decide_eq_true_eq, Option.some.injEq, Bool.false_eq_true, ↓reduceIte]
              exact ⟨_, sb_weaken (sb_seq2_0 hstU (sb_seq1 e_setup (sb_seq2_1 hsEnd
                (sb_seq1 e_rev (sb_seq1 e_pack (sb_seq3_1 e_dec (sb_ret 0 _))))))) h_bd⟩
            · rw [hev] at e_dec; dsimp only at e_dec
              simp only [decide_eq_true_eq, ↓reduceIte]
              exact ⟨_, sb_weaken (sb_seq2_0 hstU (sb_seq1 e_setup (sb_seq2_1 hsEnd
                (sb_seq1 e_rev (sb_seq1 e_pack (sb_seq3_0 e_dec (sb_ret 1 _))))))) h_bd⟩

end OGTDToOptP

end PNP.UniformOUHCanonicalOptP

