import PNP.ClockedAlternationCookLevin

/-!
# Clocked BinaryMachine Cook–Levin Slice Emitters

This module provides the register-shifting combinator (`sbShiftBlock`, `sb_shift`) and the
streaming 16-register `StackBlock` slice emitters for the Cook–Levin tableau formula
`bmTableauWord p x m T`:

- `sbEmitInitSlice` / `emits_initSlice`: emits `encInitSliceWord p x m T` for time `t = 0`.
- `sbEmitStepSlice` / `emits_stepSlice`: emits `encStepSliceWord p x.length m T t` for `t < T`,
  combining head-symbol decoding, action uniqueness, transition table compilation, next-state
  uniqueness, and tape frame preservation.
- `sbEmitAcceptSlice` / `emits_acceptSlice`: emits `encAcceptSliceWord p x.length m T` for `t = T`.

The top-level `sbCompileTableau` driver, word-level formula restriction and self-reduction checker,
and the clocked Kannan, Karp–Lipton, and Santhanam lower bounds are assembled in
`PNP.ClockedAlternationKannan`.

All constructions operate directly on stack registers and bitstrings without `Classical.choice`.
-/

namespace PNP.ClockedAlternationCookLevinCompiler

open PNP.ClockedAlternationCore
open PNP.ClockedAlternationHierarchy
open PNP.ClockedAlternationEvaluators
open PNP.ClockedAlternationPureTables
open PNP.ClockedAlternationCookLevin
open BinaryMachine (Program Symbol)

/-! ## Section 4C.3A: Register-Shifted Lifting & Formula-Emission Combinators -/

/-- Shifts every register index in a `StackBlock k m` by fixed offset `off`, embedding it into a
larger register file `Fin K` (`off + k ≤ K`) while leaving all registers outside `[off, off + k)`
untouched. -/
def sbShiftBlock {k K m : Nat} (off : Nat) (hk : off + k ≤ K) :
    StackBlock k m → StackBlock K m
  | .push r b => .push ⟨off + r.val, by omega⟩ b
  | .pop r => .pop ⟨off + r.val, by omega⟩
  | .nop => .nop
  | .retarget B f => .retarget (sbShiftBlock off hk B) f
  | .seq A B => .seq (sbShiftBlock off hk A) (fun q => sbShiftBlock off hk (B q))
  | .loop B => .loop (sbShiftBlock off hk B)

/-- Extracts the `k`-register window `[off, off + k)` from a `K`-register state `ST`. -/
def sbWindowState {k K : Nat} (off : Nat) (hk : off + k ≤ K) (ST : SBState K) : SBState k :=
  fun i => ST ⟨off + i.val, by omega⟩

/-- Writes a `k`-register post-state `st'` back into window `[off, off + k)` of `ST`, leaving all
other registers of `ST` unchanged. -/
def sbPatchState {k K : Nat} (off : Nat) (_hk : off + k ≤ K)
    (ST : SBState K) (st' : SBState k) : SBState K :=
  fun j => if h : off ≤ j.val ∧ j.val < off + k then st' ⟨j.val - off, by omega⟩ else ST j

@[simp] private theorem sbPatchState_window {k K : Nat} (off : Nat) (hk : off + k ≤ K)
    (ST : SBState K) (st' : SBState k) :
    sbWindowState off hk (sbPatchState off hk ST st') = st' := by
  funext i
  dsimp only [sbWindowState, sbPatchState]
  have hi := i.isLt
  have h1 : off ≤ off + i.val ∧ off + i.val < off + k := by omega
  simp only [h1]
  ext; simp

@[simp] private theorem sbPatchState_id {k K : Nat} (off : Nat) (hk : off + k ≤ K)
    (ST : SBState K) (st' : SBState k) :
    sbPatchState off hk (sbPatchState off hk ST st') = sbPatchState off hk ST := by
  funext st'' j
  dsimp only [sbPatchState]
  split_ifs <;> rfl

private theorem sbPatchState_upd {k K : Nat} (off : Nat) (hk : off + k ≤ K)
    (ST : SBState K) (st' : SBState k) (r : Fin k) (w : Word) :
    sbUpd (sbPatchState off hk ST st') ⟨off + r.val, by omega⟩ w =
      sbPatchState off hk ST (sbUpd st' r w) := by
  funext j
  have hr := r.isLt
  have hjlt := j.isLt
  dsimp only [sbUpd, sbPatchState]
  by_cases hj : off ≤ j.val ∧ j.val < off + k
  · simp only [hj]
    by_cases hjeq : j = ⟨off + r.val, by omega⟩
    · have hsub : (⟨j.val - off, by omega⟩ : Fin k) = r := by
        ext; have := congrArg Fin.val hjeq; dsimp at this ⊢; omega
      simp [hjeq]
    · have hsub : (⟨j.val - off, by omega⟩ : Fin k) ≠ r := by
        intro h; apply hjeq; ext; have := congrArg Fin.val h; dsimp at this ⊢; omega
      simp [hjeq, hsub]
  · have hne : j ≠ ⟨off + r.val, by omega⟩ := by
      intro h; apply hj; have := congrArg Fin.val h; dsimp at this; omega
    simp [hj, hne]

private theorem sbShift_exec_aux {k K : Nat} (off : Nat) (hk : off + k ≤ K) :
    ∀ {m : Nat} {B : StackBlock k m} {regs : List Word} {q : Fin m} {regs' : List Word}
      {s pk : Nat},
      StackExec k B regs q regs' s pk → regs.length = k →
      ∀ (ST : SBState K), regs = List.ofFn (sbWindowState off hk ST) →
      ∃ st' pk', StackExec K (sbShiftBlock off hk B) (List.ofFn ST) q (List.ofFn st') s pk' ∧
        regs' = List.ofFn (sbWindowState off hk st') ∧
        (∀ j : Fin K, ¬ (off ≤ j.val ∧ j.val < off + k) → st' j = ST j) := by
  intro m B regs q regs' s pk hex
  induction hex with
  | nop regs =>
      intro _ ST hreg
      exact ⟨ST, _, StackExec.nop (List.ofFn ST), hreg, fun _ _ => rfl⟩
  | push r b regs hlen =>
      intro _ ST hreg
      have hr := r.isLt
      let rK : Fin K := ⟨off + r.val, by omega⟩
      let regsK := List.ofFn ST
      have hlenK : regsK.length = K := by simp [regsK]
      have hk_elem : regsK[off + r.val]'(by omega) = ST rK := by
        simp [regsK, rK]
      have hset : regsK.set (off + r.val) (b :: regsK[off + r.val]'(by omega)) =
          List.ofFn (sbUpd ST rK (b :: ST rK)) := by
        rw [hk_elem]
        apply List.ext_getElem (by simp [regsK])
        intro i hi1 _
        by_cases hir : off + r.val = i
        · subst hir; simp [regsK, sbUpd, rK]
        · have hne : (⟨i, by simpa [regsK] using hi1⟩ : Fin K) ≠ rK := by
            intro h; apply hir; have := congrArg Fin.val h; dsimp [rK] at this; omega
          simp [regsK, List.getElem_set_ne hir, sbUpd, hne]
      have hw : List.set regs r.val (b :: regs[r.val]'(hlen.symm ▸ hr)) =
          List.ofFn (sbWindowState off hk (sbUpd ST rK (b :: ST rK))) := by
        subst hreg
        apply List.ext_getElem (by simp)
        intro i hi1 _
        simp only [List.length_set, List.length_ofFn] at hi1
        by_cases hir : r.val = i
        · subst hir; simp [sbWindowState, sbUpd, rK]
        · have hne : (⟨off + i, by omega⟩ : Fin K) ≠ rK := by
            intro h; apply hir; have := congrArg Fin.val h; dsimp [rK] at this; omega
          simp [List.getElem_set_ne hir, sbWindowState, sbUpd, hne]
      refine ⟨sbUpd ST rK (b :: ST rK), regsTotalLen regsK + 1, ?_, hw, fun j hj => ?_⟩
      · have hp := StackExec.push (k := K) rK b regsK hlenK
        rw [hset] at hp
        simpa [sbShiftBlock, regsK, rK] using hp
      · have hne : j ≠ rK := by
          intro h; apply hj; have := congrArg Fin.val h; dsimp [rK] at this; omega
        simp [sbUpd, hne]
  | pop_empty r regs hlen hempty =>
      intro _ ST hreg
      have hr := r.isLt
      let rK : Fin K := ⟨off + r.val, by omega⟩
      let regsK := List.ofFn ST
      have hlenK : regsK.length = K := by simp [regsK]
      have hemptyK : regsK[off + r.val]'(by omega) = [] := by
        have h1 : regs[r.val]'(hlen.symm ▸ hr) = ST rK := by
          subst hreg; simp [sbWindowState, rK]
        rw [h1] at hempty
        simpa [regsK] using hempty
      exact ⟨ST, _, StackExec.pop_empty (k := K) rK regsK hlenK hemptyK,
        hreg, fun _ _ => rfl⟩
  | pop_cons r regs hlen c tl hcons =>
      intro _ ST hreg
      have hr := r.isLt
      let rK : Fin K := ⟨off + r.val, by omega⟩
      let regsK := List.ofFn ST
      have hlenK : regsK.length = K := by simp [regsK]
      have hconsK : regsK[off + r.val]'(by omega) = c :: tl := by
        have h1 : regs[r.val]'(hlen.symm ▸ hr) = ST rK := by
          subst hreg; simp [sbWindowState, rK]
        rw [h1] at hcons
        simpa [regsK] using hcons
      have hset : regsK.set (off + r.val) tl =
          List.ofFn (sbUpd ST rK tl) := by
        apply List.ext_getElem (by simp [regsK])
        intro i hi1 _
        by_cases hir : off + r.val = i
        · subst hir; simp [regsK, sbUpd, rK]
        · have hne : (⟨i, by simpa [regsK] using hi1⟩ : Fin K) ≠ rK := by
            intro h; apply hir; have := congrArg Fin.val h; dsimp [rK] at this; omega
          simp [regsK, List.getElem_set_ne hir, sbUpd, hne]
      have hw : List.set regs r.val tl =
          List.ofFn (sbWindowState off hk (sbUpd ST rK tl)) := by
        subst hreg
        apply List.ext_getElem (by simp)
        intro i hi1 _
        simp only [List.length_set, List.length_ofFn] at hi1
        by_cases hir : r.val = i
        · subst hir; simp [sbWindowState, sbUpd, rK]
        · have hne : (⟨off + i, by omega⟩ : Fin K) ≠ rK := by
            intro h; apply hir; have := congrArg Fin.val h; dsimp [rK] at this; omega
          simp [List.getElem_set_ne hir, sbWindowState, sbUpd, hne]
      refine ⟨sbUpd ST rK tl, regsTotalLen regsK, ?_, hw, fun j hj => ?_⟩
      · simpa [sbShiftBlock, hset, regsK, rK] using StackExec.pop_cons (k := K) rK
          regsK hlenK c tl hconsK
      · have hne : j ≠ rK := by
          intro h; apply hj; have := congrArg Fin.val h; dsimp [rK] at this; omega
        simp [sbUpd, hne]
  | retarget B f regs q regs' s pk hex ih =>
      intro hlen ST hreg
      obtain ⟨st', pk', hexK, hreg', hout⟩ := ih hlen ST hreg
      exact ⟨st', pk', StackExec.retarget _ f _ q _ s pk' hexK, hreg', hout⟩
  | seq A B regs q₁ regs₁ q₂ regs' s₁ pk₁ s₂ pk₂ hA hB ihA ihB =>
      intro hlen ST hreg
      obtain ⟨st₁, pk₁', hAK, hreg₁, hout₁⟩ := ihA hlen ST hreg
      have hlen₁ : regs₁.length = k := by rw [hreg₁]; simp
      obtain ⟨st', pk₂', hBK, hreg', hout₂⟩ := ihB hlen₁ st₁ hreg₁
      exact ⟨st', max pk₁' pk₂', StackExec.seq _ _ _ q₁ _ q₂ _ s₁ pk₁' s₂ pk₂' hAK hBK,
        hreg', fun j hj => (hout₂ j hj).trans (hout₁ j hj)⟩
  | loop_exit B regs regs' s pk hex ih =>
      intro hlen ST hreg
      obtain ⟨st', pk', hexK, hreg', hout⟩ := ih hlen ST hreg
      exact ⟨st', pk', StackExec.loop_exit _ _ _ s pk' hexK, hreg', hout⟩
  | loop_step B regs regs₁ regs' s₁ pk₁ s₂ pk₂ h1 h2 ih1 ih2 =>
      intro hlen ST hreg
      obtain ⟨st₁, pk₁', h1K, hreg₁, hout₁⟩ := ih1 hlen ST hreg
      have hlen₁ : regs₁.length = k := by rw [hreg₁]; simp
      obtain ⟨st', pk₂', h2K, hreg', hout₂⟩ := ih2 hlen₁ st₁ hreg₁
      exact ⟨st', max pk₁' pk₂', StackExec.loop_step _ _ _ _ s₁ pk₁' s₂ pk₂' h1K h2K,
        hreg', fun j hj => (hout₂ j hj).trans (hout₁ j hj)⟩

/-- Correctness of `sbShiftBlock`: any `SB` execution on `[off, off + k)` lifts to an `SB`
execution on `K` registers within the same step bound, patching only `[off, off + k)`. -/
theorem sb_shift {k K m : Nat} (off : Nat) (hk : off + k ≤ K) {B : StackBlock k m}
    {ST : SBState K} {q : Fin m} {st' : SBState k} {bd : Nat}
    (hB : SB B (sbWindowState off hk ST) q st' bd) :
    SB (sbShiftBlock off hk B) ST q (sbPatchState off hk ST st') bd := by
  obtain ⟨s, pk, hs, hex⟩ := hB
  obtain ⟨stK, pk', hexK, hreg', hout⟩ :=
    sbShift_exec_aux off hk hex List.length_ofFn ST rfl
  have hstK : stK = sbPatchState off hk ST st' := by
    funext j
    by_cases hj : off ≤ j.val ∧ j.val < off + k
    · let l1 := List.ofFn (sbWindowState off hk stK)
      let l2 := List.ofFn st'
      have h1 : l1[j.val - off]'(by simp [l1]; omega) = l2[j.val - off]'(by simp [l2]; omega) := by
        dsimp only [l1, l2]; simp only [hreg']
      simp only [l1, l2, List.getElem_ofFn, sbWindowState] at h1
      have hjv : off + (j.val - off) = j.val := by omega
      have hjfin : (⟨off + (j.val - off), by omega⟩ : Fin K) = j := Fin.ext hjv
      rw [hjfin] at h1
      simpa [sbPatchState, hj] using h1
    · simpa [sbPatchState, hj] using hout j hj
  rw [hstK] at hexK
  exact ⟨s, pk', hs, hexK⟩

/-! ### 16-Register Tableau Compiler Layout & Generic Emitters -/

/-- Input word register (`0`) of the 16-register Cook–Levin compiler. -/
def rX : Fin 16 := ⟨0, by decide⟩
/-- Unary witness-length register (`1`) of the 16-register Cook–Levin compiler. -/
def rM : Fin 16 := ⟨1, by decide⟩
/-- Unary clock-bound register (`2`) of the 16-register Cook–Levin compiler. -/
def rT : Fin 16 := ⟨2, by decide⟩
/-- Unary tape-window width register (`3`) of the 16-register Cook–Levin compiler. -/
def rW : Fin 16 := ⟨3, by decide⟩
/-- Unary per-slice frame-size register (`4`) of the 16-register Cook–Levin compiler. -/
def rF : Fin 16 := ⟨4, by decide⟩
/-- Unary current-slice base-offset register (`5`) of the 16-register Cook–Levin compiler. -/
def rBase : Fin 16 := ⟨5, by decide⟩
/-- Unary remaining-time-steps counter register (`6`) of the 16-register Cook–Levin compiler. -/
def rRem : Fin 16 := ⟨6, by decide⟩
/-- Unary outer loop-countdown register (`7`) of the 16-register Cook–Levin compiler. -/
def rDown : Fin 16 := ⟨7, by decide⟩
/-- Unary outer loop-index register (`8`) of the 16-register Cook–Levin compiler. -/
def rIdx : Fin 16 := ⟨8, by decide⟩
/-- Unary inner loop-countdown register (`9`) of the 16-register Cook–Levin compiler. -/
def rSubDn : Fin 16 := ⟨9, by decide⟩
/-- Unary inner loop-index register (`10`) of the 16-register Cook–Levin compiler. -/
def rSubIx : Fin 16 := ⟨10, by decide⟩
/-- Scratch/table register (`11`) of the 16-register Cook–Levin compiler. -/
def rTbl : Fin 16 := ⟨11, by decide⟩
/-- Auxiliary working register (`12`) of the 16-register Cook–Levin compiler. -/
def rAux : Fin 16 := ⟨12, by decide⟩
/-- Auxiliary symbol/bit register (`13`) of the 16-register Cook–Levin compiler. -/
def rSBit : Fin 16 := ⟨13, by decide⟩
/-- Copy/transfer scratch register (`14`) of the 16-register Cook–Levin compiler. -/
def rScr : Fin 16 := ⟨14, by decide⟩
/-- Reversed-output accumulator register (`15`) of the 16-register Cook–Levin compiler. -/
def rAcc : Fin 16 := ⟨15, by decide⟩

/-- Reverses concatenation into an accumulator stack: `v.reverse ++ (u.reverse ++ acc)`. -/
theorem rev_concat_acc (u v acc : Word) :
    v.reverse ++ (u.reverse ++ acc) = (u ++ v).reverse ++ acc := by
  simp [List.reverse_append, List.append_assoc]

/-- `Emits B st u bd` holds when `B` preserves every register outside `rAcc` and prepends
`u.reverse` onto `rAcc` uniformly for any initial accumulator `acc` within `bd` steps. -/
def Emits (B : StackBlock 16 1) (st : SBState 16) (u : Word) (bd : Nat) : Prop :=
  ∀ acc : Word, SB B (sbUpd st rAcc acc) 0 (sbUpd st rAcc (u.reverse ++ acc)) bd

private theorem emits_weaken {B : StackBlock 16 1} {st : SBState 16} {u : Word} {b₁ b₂ : Nat}
    (h : Emits B st u b₁) (hle : b₁ ≤ b₂) : Emits B st u b₂ :=
  fun acc => sb_weaken (h acc) hle

private theorem emits_run {B : StackBlock 16 1} {st : SBState 16} {u : Word} {bd : Nat}
    (h : Emits B st u bd) :
    SB B st 0 (sbUpd st rAcc (u.reverse ++ st rAcc)) bd := by
  simpa [sbUpd_eq_self] using h (st rAcc)

private theorem emits_seq {A B : StackBlock 16 1} {st : SBState 16} {u v : Word}
    {bdA bdB : Nat} (hA : Emits A st u bdA) (hB : Emits B st v bdB) :
    Emits (sbSeq1 A B) st (u ++ v) (bdA + bdB) := by
  intro acc
  have eA := hA acc
  have eB := hB (u.reverse ++ acc)
  rw [rev_concat_acc] at eB
  exact sb_seq1 eA eB

/-- Emits a fixed literal bitstring `w` onto the reversed accumulator `rAcc`. -/
def sbEmitConst (w : Word) : StackBlock 16 1 :=
  sbPushWord 16 rAcc w.reverse

/-- `sbEmitConst w` emits `w` onto `rAcc` in `|w| + 1` steps. -/
theorem emits_const (w : Word) (st : SBState 16) :
    Emits (sbEmitConst w) st w (w.length + 1) := by
  intro acc
  have h := sb_pushWord rAcc w.reverse (sbUpd st rAcc acc)
  rw [sbUpd_override, sbUpd_self, List.length_reverse] at h
  exact h

private def sbEmitNeg (A : StackBlock 16 1) : StackBlock 16 1 :=
  sbSeq1 (sbEmitConst [false, true]) A

private theorem emits_neg {A : StackBlock 16 1} {st : SBState 16} {u : Word} {bdA : Nat}
    (hA : Emits A st u bdA) : Emits (sbEmitNeg A) st (SATCertificate.encNegBody u) (bdA + 3) :=
  emits_weaken (emits_seq (emits_const [false, true] st) hA) (by simp; omega)

private def sbEmitConj (A B : StackBlock 16 1) : StackBlock 16 1 :=
  sbSeq1 (sbEmitConst [true, false]) (sbSeq1 A B)

private theorem emits_conj {A B : StackBlock 16 1} {st : SBState 16} {u v : Word}
    {bdA bdB : Nat} (hA : Emits A st u bdA) (hB : Emits B st v bdB) :
    Emits (sbEmitConj A B) st (SATCertificate.encConjBody u v) (bdA + bdB + 3) := by
  have h := emits_seq (emits_const [true, false] st) (emits_seq hA hB)
  simpa [sbEmitConj, SATCertificate.encConjBody, List.append_assoc] using emits_weaken h (by simp; omega)

private def sbEmitDisj (A B : StackBlock 16 1) : StackBlock 16 1 :=
  sbEmitNeg (sbEmitConj (sbEmitNeg A) (sbEmitNeg B))

private theorem emits_disj {A B : StackBlock 16 1} {st : SBState 16} {u v : Word}
    {bdA bdB : Nat} (hA : Emits A st u bdA) (hB : Emits B st v bdB) :
    Emits (sbEmitDisj A B) st (encDisjWord u v) (bdA + bdB + 15) :=
  emits_weaken (emits_neg (emits_conj (emits_neg hA) (emits_neg hB))) (by omega)

private def sbEmitImp (A B : StackBlock 16 1) : StackBlock 16 1 :=
  sbEmitNeg (sbEmitConj A (sbEmitNeg B))

private theorem emits_imp {A B : StackBlock 16 1} {st : SBState 16} {u v : Word}
    {bdA bdB : Nat} (hA : Emits A st u bdA) (hB : Emits B st v bdB) :
    Emits (sbEmitImp A B) st (encImpWord u v) (bdA + bdB + 9) :=
  emits_weaken (emits_neg (emits_conj hA (emits_neg hB))) (by omega)

private def sbEmitIff (A B : StackBlock 16 1) : StackBlock 16 1 :=
  sbEmitNeg (sbEmitConj (sbEmitNeg (sbEmitConj A B))
    (sbEmitNeg (sbEmitConj (sbEmitNeg A) (sbEmitNeg B))))

private theorem emits_iff {A B : StackBlock 16 1} {st : SBState 16} {u v : Word}
    {bdA bdB : Nat} (hA : Emits A st u bdA) (hB : Emits B st v bdB) :
    Emits (sbEmitIff A B) st (SATCertificate.encIffBody u v) (2 * bdA + 2 * bdB + 24) :=
  emits_weaken
    (emits_neg (emits_conj (emits_neg (emits_conj hA hB))
      (emits_neg (emits_conj (emits_neg hA) (emits_neg hB)))))
    (by omega)

private def sbEmitBoolLit (b : Bool) : StackBlock 16 1 :=
  sbEmitConst (encBoolLitWord b)

private theorem emits_boolLit (b : Bool) (st : SBState 16) :
    Emits (sbEmitBoolLit b) st (encBoolLitWord b) 5 :=
  emits_weaken (emits_const (encBoolLitWord b) st) (by cases b <;> simp [encBoolLitWord])

private theorem emits_pushOnes {r : Fin 16} (hrA : r ≠ rAcc) (hrS : r ≠ rScr)
    (st : SBState 16) (hscr : st rScr = []) :
    Emits (sbPushLenOnes 16 r rAcc rScr) st (List.replicate (st r).length true)
      (7 * (st r).length + 7) := by
  intro acc
  have h1 := sb_pushLenOnes hrA hrS (by decide : rAcc ≠ rScr) (sbUpd st rAcc acc)
    (by rw [sbUpd_ne _ (by decide : rScr ≠ rAcc) acc]; exact hscr)
  rw [sbUpd_ne _ hrA acc, sbUpd_override, sbUpd_self] at h1
  simpa [List.reverse_replicate] using h1

/-- Non-destructively runs `Body` iff register `r` is non-empty. -/
private def sbIfNonEmpty (r : Fin 16) (Body : StackBlock 16 1) : StackBlock 16 1 :=
  sbIfPop r .nop (sbSeq1 (.push r false) Body) (sbSeq1 (.push r true) Body)

private theorem sb_ifNonEmpty_nil {r : Fin 16} (Body : StackBlock 16 1)
    (st : SBState 16) (hr : st r = []) :
    SB (sbIfNonEmpty r Body) st 0 st 2 :=
  sb_ifPop_empty hr (sb_nop st)

private theorem sb_ifNonEmpty_cons {r : Fin 16} {Body : StackBlock 16 1}
    {st st' : SBState 16} {b : Bool} {tl : Word} {bd : Nat}
    (hr : st r = b :: tl) (hB : SB Body st 0 st' bd) :
    SB (sbIfNonEmpty r Body) st 0 st' (bd + 2) := by
  have heq : sbUpd (sbUpd st r tl) r (b :: sbUpd st r tl r) = st := by
    rw [sbUpd_override, sbUpd_self, ← hr, sbUpd_eq_self]
  have hrun : SB (sbSeq1 (.push r b) Body) (sbUpd st r tl) 0 st' (1 + bd) := by
    have hp := sb_push r b (sbUpd st r tl)
    rw [heq] at hp
    exact sb_seq1 hp hB
  cases b
  · exact sb_weaken (sb_ifPop_false hr hrun) (by omega)
  · exact sb_weaken (sb_ifPop_true hr hrun) (by omega)

/-! ### Uniform Variable Emitter (`sbEmitOffsetVar`) -/

private inductive IdxMode where
  | none
  | idx
  | idxSucc
  | idxPred
  | subIdx
  | aux
  | sbit

private structure OffsetVarCfg where
  useBase : Bool
  addFrame : Bool
  constOff : Nat
  wMult : Nat
  idxMode : IdxMode

private def sbEmitPushWMult : Nat → StackBlock 16 1
  | 0 => .nop
  | k + 1 => sbSeq1 (sbPushLenOnes 16 rW rAcc rScr) (sbEmitPushWMult k)

private def sbEmitIdxOnes : IdxMode → StackBlock 16 1
  | .none => .nop
  | .idx => sbPushLenOnes 16 rIdx rAcc rScr
  | .idxSucc => sbSeq1 (sbPushLenOnes 16 rIdx rAcc rScr) (sbEmitConst [true])
  | .idxPred =>
      sbIfPop rIdx .nop
        (sbSeq1 (sbPushLenOnes 16 rIdx rAcc rScr) (.push rIdx false))
        (sbSeq1 (sbPushLenOnes 16 rIdx rAcc rScr) (.push rIdx true))
  | .subIdx => sbPushLenOnes 16 rSubIx rAcc rScr
  | .aux => sbPushLenOnes 16 rAux rAcc rScr
  | .sbit => sbPushLenOnes 16 rSBit rAcc rScr

private def sbEmitOffsetVar (cfg : OffsetVarCfg) : StackBlock 16 1 :=
  let b1 := if cfg.useBase then sbPushLenOnes 16 rBase rAcc rScr else .nop
  let b2 := if cfg.addFrame then sbPushLenOnes 16 rF rAcc rScr else .nop
  let b3 := sbEmitConst (List.replicate cfg.constOff true)
  let b4 := sbEmitPushWMult cfg.wMult
  let b5 := sbEmitIdxOnes cfg.idxMode
  sbSeq1 (sbEmitConst [true, true, true])
    (sbSeq1 b1 (sbSeq1 b2 (sbSeq1 b3 (sbSeq1 b4 (sbSeq1 b5 (sbEmitConst [false]))))))

private def idxModeVal (st : SBState 16) : IdxMode → Nat
  | .none => 0
  | .idx => (st rIdx).length
  | .idxSucc => (st rIdx).length + 1
  | .idxPred => (st rIdx).length - 1
  | .subIdx => (st rSubIx).length
  | .aux => (st rAux).length
  | .sbit => (st rSBit).length

private def offsetVal (st : SBState 16) (cfg : OffsetVarCfg) : Nat :=
  (if cfg.useBase then (st rBase).length else 0) +
  (if cfg.addFrame then (st rF).length else 0) +
  cfg.constOff +
  cfg.wMult * (st rW).length +
  idxModeVal st cfg.idxMode

private theorem emits_nop (st : SBState 16) :
    Emits .nop st [] 1 := by
  intro acc
  simpa using sb_nop (sbUpd st rAcc acc)

private theorem emits_pushWMult (m : Nat) (st : SBState 16) (hscr : st rScr = []) :
    Emits (sbEmitPushWMult m) st (List.replicate (m * (st rW).length) true)
      (m * (7 * (st rW).length + 7) + 1) := by
  induction m with
  | zero =>
      simpa [sbEmitPushWMult] using emits_nop st
  | succ k ih =>
      have h1 := emits_seq (emits_pushOnes (by decide : rW ≠ rAcc) (by decide : rW ≠ rScr) st hscr) ih
      have heq : List.replicate (st rW).length true ++ List.replicate (k * (st rW).length) true =
          List.replicate ((k + 1) * (st rW).length) true := by
        rw [← List.replicate_add, Nat.succ_mul, Nat.add_comm]
      rw [heq] at h1
      exact emits_weaken h1 (by simp only [Nat.succ_mul]; omega)

private theorem emits_idxOnes (mode : IdxMode) (st : SBState 16) (hscr : st rScr = []) :
    Emits (sbEmitIdxOnes mode) st (List.replicate (idxModeVal st mode) true)
      (7 * idxModeVal st mode + 10) := by
  cases mode with
  | none => exact emits_weaken (emits_nop st) (by simp)
  | idx => exact emits_weaken (emits_pushOnes (by decide) (by decide) st hscr) (by simp [idxModeVal])
  | idxSucc =>
      have h := emits_seq (emits_pushOnes (by decide : rIdx ≠ rAcc) (by decide : rIdx ≠ rScr) st hscr)
        (emits_const [true] st)
      have heq : List.replicate (st rIdx).length true ++ [true] =
          List.replicate ((st rIdx).length + 1) true := by
        rw [List.replicate_succ']
      rw [heq] at h
      exact emits_weaken h (by simp [idxModeVal]; omega)
  | idxPred =>
      intro acc
      cases hidx : st rIdx with
      | nil =>
          have h0 : (sbUpd st rAcc acc) rIdx = [] := by
            rw [sbUpd_ne _ (by decide : rIdx ≠ rAcc) acc, hidx]
          have hs := sb_ifPop_empty (B0 := .nop)
            (Bf := sbSeq1 (sbPushLenOnes 16 rIdx rAcc rScr) (.push rIdx false))
            (Bt := sbSeq1 (sbPushLenOnes 16 rIdx rAcc rScr) (.push rIdx true))
            h0 (sb_nop (sbUpd st rAcc acc))
          have heq0 : sbUpd st rAcc ((List.replicate (idxModeVal st .idxPred) true).reverse ++ acc) =
              sbUpd st rAcc acc := by
            simp [idxModeVal, hidx]
          rw [heq0]
          exact sb_weaken hs (by simp [idxModeVal, hidx])
      | cons b tl =>
          have h0 : (sbUpd st rAcc acc) rIdx = b :: tl := by
            rw [sbUpd_ne _ (by decide : rIdx ≠ rAcc) acc, hidx]
          have hne : rAcc ≠ rIdx := by decide
          let s1 := sbUpd (sbUpd st rAcc acc) rIdx tl
          have hs1_idx : s1 rIdx = tl := sbUpd_self _ _ _
          have hs1_scr : s1 rScr = [] := by
            dsimp only [s1]
            rw [sbUpd_ne _ (by decide : rScr ≠ rIdx), sbUpd_ne _ (by decide : rScr ≠ rAcc)]
            exact hscr
          have hp := sb_pushLenOnes (by decide : rIdx ≠ rAcc) (by decide : rIdx ≠ rScr)
            (by decide : rAcc ≠ rScr) s1 hs1_scr
          rw [hs1_idx] at hp
          have heq1 : sbUpd s1 rAcc (List.replicate tl.length true ++ s1 rAcc) =
              sbUpd (sbUpd st rIdx tl) rAcc (List.replicate tl.length true ++ acc) := by
            funext i; by_cases ha : i = rAcc <;> by_cases hi : i = rIdx <;>
              simp [s1, sbUpd, ha, hi, hne, hne.symm]
          rw [heq1] at hp
          have hpush := sb_push rIdx b
            (sbUpd (sbUpd st rIdx tl) rAcc (List.replicate tl.length true ++ acc))
          have heq2 : sbUpd (sbUpd (sbUpd st rIdx tl) rAcc (List.replicate tl.length true ++ acc)) rIdx
              (b :: sbUpd (sbUpd st rIdx tl) rAcc (List.replicate tl.length true ++ acc) rIdx) =
              sbUpd st rAcc (List.replicate tl.length true ++ acc) := by
            funext i; by_cases ha : i = rAcc <;> by_cases hi : i = rIdx <;>
              simp [sbUpd, ha, hi, ← hidx, hne, hne.symm]
          rw [heq2] at hpush
          have hseq := sb_seq1 hp hpush
          have hrev : (List.replicate (idxModeVal st .idxPred) true).reverse ++ acc =
              List.replicate tl.length true ++ acc := by
            simp [idxModeVal, hidx, List.reverse_replicate]
          rw [← hrev] at hseq
          cases b
          · exact sb_weaken (sb_ifPop_false h0 hseq) (by simp [idxModeVal, hidx]; omega)
          · exact sb_weaken (sb_ifPop_true h0 hseq) (by simp [idxModeVal, hidx]; omega)
  | subIdx =>
      exact emits_weaken (emits_pushOnes (by decide) (by decide) st hscr) (by simp [idxModeVal])
  | aux =>
      exact emits_weaken (emits_pushOnes (by decide) (by decide) st hscr) (by simp [idxModeVal])
  | sbit =>
      exact emits_weaken (emits_pushOnes (by decide) (by decide) st hscr) (by simp [idxModeVal])

private theorem emits_offsetVar (cfg : OffsetVarCfg) (hw : cfg.wMult ≤ 3)
    (st : SBState 16) (hscr : st rScr = []) :
    Emits (sbEmitOffsetVar cfg) st (encVarIdxWord (offsetVal st cfg))
      (8 * offsetVal st cfg + 60) := by
  have hb0 := emits_const [true, true, true] st
  have hb1 : Emits (if cfg.useBase then sbPushLenOnes 16 rBase rAcc rScr else .nop) st
      (List.replicate (if cfg.useBase then (st rBase).length else 0) true)
      (7 * (if cfg.useBase then (st rBase).length else 0) + 7) := by
    cases cfg.useBase
    · simpa using emits_weaken (emits_nop st) (by omega)
    · simpa using emits_pushOnes (by decide : rBase ≠ rAcc) (by decide : rBase ≠ rScr) st hscr
  have hb2 : Emits (if cfg.addFrame then sbPushLenOnes 16 rF rAcc rScr else .nop) st
      (List.replicate (if cfg.addFrame then (st rF).length else 0) true)
      (7 * (if cfg.addFrame then (st rF).length else 0) + 7) := by
    cases cfg.addFrame
    · simpa using emits_weaken (emits_nop st) (by omega)
    · simpa using emits_pushOnes (by decide : rF ≠ rAcc) (by decide : rF ≠ rScr) st hscr
  have hb3 := emits_const (List.replicate cfg.constOff true) st
  have hb4 := emits_pushWMult cfg.wMult st hscr
  have hb5 := emits_idxOnes cfg.idxMode st hscr
  have hb6 := emits_const [false] st
  have hall := emits_seq hb0 (emits_seq hb1 (emits_seq hb2
    (emits_seq hb3 (emits_seq hb4 (emits_seq hb5 hb6)))))
  have heq : [true, true, true] ++
      (List.replicate (if cfg.useBase then (st rBase).length else 0) true ++
       (List.replicate (if cfg.addFrame then (st rF).length else 0) true ++
        (List.replicate cfg.constOff true ++
         (List.replicate (cfg.wMult * (st rW).length) true ++
          (List.replicate (idxModeVal st cfg.idxMode) true ++ [false]))))) =
      encVarIdxWord (offsetVal st cfg) := by
    simp only [← List.append_assoc, ← List.replicate_add]
    simp [encVarIdxWord, SATCertificate.unary, offsetVal, Nat.add_assoc]
  rw [heq] at hall
  have hwbd : cfg.wMult * (7 * (st rW).length + 7) + 1 ≤
      7 * (cfg.wMult * (st rW).length) + 22 := by
    match cfg.wMult, hw with
    | 0, _ => simp
    | 1, _ => simp
    | 2, _ => rw [Nat.mul_add]; omega
    | 3, _ => rw [Nat.mul_add]; omega
    | _ + 4, h => exfalso; omega
  dsimp only [sbEmitOffsetVar]
  refine emits_weaken hall ?_
  dsimp only [offsetVal]
  simp only [List.length_replicate, List.length_cons, List.length_nil]
  omega

/-! ### Prefix-Loop Emitter Combinators (`sbEmitAndLoop`, `sbEmitOrLoop`, `sbEmitDataLoop`) -/

private theorem sbUpd_loop3_nil (rD rI : Fin 16) (hDA : rD ≠ rAcc) (hIA : rI ≠ rAcc)
    (hDI : rD ≠ rI) (st : SBState 16) (wI : Word) (hd : st rD = []) (hi : st rI = wI) :
    sbUpd (sbUpd (sbUpd st rD []) rI wI) rAcc ([] ++ st rAcc) = st := by
  funext i; dsimp only [sbUpd]
  by_cases ha : i = rAcc
  · subst ha; simp
  · by_cases hii : i = rI
    · subst hii; simp [hIA, hi]
    · by_cases hdi : i = rD
      · subst hdi; simp [hDA, hDI, hd]
      · simp [ha, hii, hdi]

private theorem sbUpd_loop3_eq (rD rI : Fin 16) (hDA : rD ≠ rAcc) (hIA : rI ≠ rAcc)
    (hDI : rD ≠ rI) (st : SBState 16) (u wA1 wI1 wA2 wI2 wA3 wI3 : Word)
    (hA : wA2 = wA3) (hI : wI2 = wI3) :
    sbUpd (sbUpd (sbUpd (sbUpd (sbUpd (sbUpd st rD u) rAcc wA1) rI wI1) rD []) rI wI2) rAcc wA2 =
      sbUpd (sbUpd (sbUpd st rD []) rI wI3) rAcc wA3 := by
  subst hA hI
  funext i; dsimp only [sbUpd]
  by_cases ha : i = rAcc
  · subst ha; simp
  · by_cases hi : i = rI
    · subst hi; simp [hIA]
    · by_cases hd : i = rD
      · subst hd; simp [hDA, hDI]
      · simp [ha, hi, hd]

private theorem range_map_shift (f : Nat → Word) (off n : Nat) :
    (List.range (n + 1)).map (fun k => f (off + k)) =
      f off :: (List.range n).map (fun k => f (off + 1 + k)) := by
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  refine congrArg (f off :: ·) (List.map_congr_left fun k _ => by
    simp only [Function.comp_apply, Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm 1 k])

private theorem zipIdx_map_shift (f : Nat → Bool → Word) (off : Nat) (b : Bool) (tl : Word) :
    ((b :: tl).zipIdx.map fun p => f (off + p.2) p.1) =
      f off b :: (tl.zipIdx.map fun p => f (off + 1 + p.2) p.1) := by
  rw [List.zipIdx_cons', List.map_cons, List.map_map]
  refine congrArg (f off b :: ·) (List.map_congr_left fun p _ => by
    simp only [Function.comp_apply, Prod.map, id_eq, Nat.add_assoc, Nat.add_comm 1 p.2])

private def sbEmitAndLoop (rD rI : Fin 16) (Body : StackBlock 16 1) : StackBlock 16 1 :=
  .loop (sbIfPop rD (sbRet 0) (sbRet 0)
    (sbSeq1 (sbEmitConst [true, false]) (sbSeq1 Body (sbSeq1 (.push rI true) (sbRet 1)))))

private theorem sb_emitAndLoop {rD rI : Fin 16} (hDA : rD ≠ rAcc) (hIA : rI ≠ rAcc)
    (hDI : rD ≠ rI) (Body : StackBlock 16 1) (f : Nat → Word) (bd : Nat) :
    ∀ (n off : Nat) (st : SBState 16),
      st rD = List.replicate n true → st rI = List.replicate off true →
      (∀ (m rem : Nat) (s : SBState 16), rem + m + 1 = off + n → off ≤ m → m < off + n →
        s rD = List.replicate rem true → s rI = List.replicate m true →
        (∀ i : Fin 16, i ≠ rD → i ≠ rI → i ≠ rAcc → s i = st i) →
        Emits Body s (f m) bd) →
      SB (sbEmitAndLoop rD rI Body) st 0
        (sbUpd (sbUpd (sbUpd st rD []) rI (List.replicate (off + n) true)) rAcc
          ((encAndPrefixWord ((List.range n).map (fun k => f (off + k)))).reverse ++ st rAcc))
        (n * (bd + 6) + 2) := by
  intro n
  induction n with
  | zero =>
      intro off st hd hi _
      have heq : sbUpd (sbUpd (sbUpd st rD []) rI (List.replicate (off + 0) true)) rAcc
          ((encAndPrefixWord ((List.range 0).map (fun k => f (off + k)))).reverse ++ st rAcc) = st := by
        simpa [encAndPrefixWord] using
          sbUpd_loop3_nil rD rI hDA hIA hDI st (List.replicate off true) hd hi
      rw [heq]
      exact sb_weaken (sb_loop_exit (sb_ifPop_empty hd (sb_ret (0 : Fin 2) st))) (by simp)
  | succ n ih =>
      intro off st hd hi hbody
      let s1 := sbUpd st rD (List.replicate n true)
      have hs1_d : s1 rD = List.replicate n true := sbUpd_self _ _ _
      have hs1_i : s1 rI = List.replicate off true := by
        dsimp only [s1]; rw [sbUpd_ne _ hDI.symm, hi]
      have hs1_other : ∀ i : Fin 16, i ≠ rD → i ≠ rI → i ≠ rAcc → s1 i = st i := fun i h1 _ _ =>
        sbUpd_ne st h1 _
      have hB : Emits Body s1 (f off) bd :=
        hbody off n s1 (by omega) (Nat.le_refl _) (by omega) hs1_d hs1_i hs1_other
      have hs1_acc : s1 rAcc = st rAcc := sbUpd_ne st hDA.symm _
      have eC1 := emits_run (emits_const [true, false] s1)
      rw [hs1_acc] at eC1
      have eB := hB ([true, false].reverse ++ st rAcc)
      rw [rev_concat_acc] at eB
      let s2 := sbUpd s1 rAcc (([true, false] ++ f off).reverse ++ st rAcc)
      let s3 := sbUpd s2 rI (List.replicate (off + 1) true)
      have hpush := sb_push rI true s2
      have hpush_eq : sbUpd s2 rI (true :: s2 rI) = s3 := by
        dsimp only [s3, s2]
        rw [sbUpd_ne _ hIA (([true, false] ++ f off).reverse ++ st rAcc), hs1_i,
          List.replicate_succ]
      rw [hpush_eq] at hpush
      have hiter := sb_seq1 eC1 (sb_seq1 eB (sb_seq1 hpush (sb_ret (1 : Fin 2) s3)))
      have hs3_d : s3 rD = List.replicate n true := by
        dsimp only [s3, s2]; rw [sbUpd_ne _ hDI, sbUpd_ne _ hDA, hs1_d]
      have hs3_i : s3 rI = List.replicate (off + 1) true := sbUpd_self _ _ _
      have hrec := ih (off + 1) s3 hs3_d hs3_i fun m rem s hsum hm1 hm2 hsd hsi hsoth => by
        refine hbody m rem s (by omega) (by omega) (by omega) hsd hsi fun i h1 h2 h3 => ?_
        rw [hsoth i h1 h2 h3]
        dsimp only [s3, s2, s1]
        rw [sbUpd_ne _ h2, sbUpd_ne _ h3, sbUpd_ne _ h1]
      have heq_fin : sbUpd (sbUpd (sbUpd s3 rD []) rI (List.replicate (off + 1 + n) true)) rAcc
          ((encAndPrefixWord ((List.range n).map (fun k => f (off + 1 + k)))).reverse ++ s3 rAcc) =
          sbUpd (sbUpd (sbUpd st rD []) rI (List.replicate (off + (n + 1)) true)) rAcc
          ((encAndPrefixWord ((List.range (n + 1)).map (fun k => f (off + k)))).reverse ++ st rAcc) := by
        have hs3_acc : s3 rAcc = ([true, false] ++ f off).reverse ++ st rAcc := by
          dsimp only [s3, s2]; rw [sbUpd_ne _ hIA.symm, sbUpd_self]
        rw [hs3_acc]
        dsimp only [s3, s2, s1]
        refine sbUpd_loop3_eq rD rI hDA hIA hDI st (List.replicate n true) _ _ _ _ _ _ ?_ ?_
        · rw [rev_concat_acc, range_map_shift f off n]
          simp only [encAndPrefixWord, List.append_assoc]
        · rw [show off + 1 + n = off + (n + 1) by omega]
      rw [heq_fin] at hrec
      exact sb_weaken
        (sb_loop_step (sb_ifPop_true (by simpa [List.replicate_succ] using hd) hiter) hrec)
        (by simp [Nat.succ_mul]; omega)

private def sbEmitOrLoop (rD rI : Fin 16) (Body : StackBlock 16 1) : StackBlock 16 1 :=
  .loop (sbIfPop rD (sbRet 0) (sbRet 0)
    (sbSeq1 (sbEmitConst [false, true, true, false, false, true])
      (sbSeq1 Body (sbSeq1 (sbEmitConst [false, true]) (sbSeq1 (.push rI true) (sbRet 1))))))

private theorem sb_emitOrLoop {rD rI : Fin 16} (hDA : rD ≠ rAcc) (hIA : rI ≠ rAcc)
    (hDI : rD ≠ rI) (Body : StackBlock 16 1) (f : Nat → Word) (bd : Nat) :
    ∀ (n off : Nat) (st : SBState 16),
      st rD = List.replicate n true → st rI = List.replicate off true →
      (∀ (m rem : Nat) (s : SBState 16), rem + m + 1 = off + n → off ≤ m → m < off + n →
        s rD = List.replicate rem true → s rI = List.replicate m true →
        (∀ i : Fin 16, i ≠ rD → i ≠ rI → i ≠ rAcc → s i = st i) →
        Emits Body s (f m) bd) →
      SB (sbEmitOrLoop rD rI Body) st 0
        (sbUpd (sbUpd (sbUpd st rD []) rI (List.replicate (off + n) true)) rAcc
          ((encOrPrefixWord ((List.range n).map (fun k => f (off + k)))).reverse ++ st rAcc))
        (n * (bd + 13) + 2) := by
  intro n
  induction n with
  | zero =>
      intro off st hd hi _
      have heq : sbUpd (sbUpd (sbUpd st rD []) rI (List.replicate (off + 0) true)) rAcc
          ((encOrPrefixWord ((List.range 0).map (fun k => f (off + k)))).reverse ++ st rAcc) = st := by
        simpa [encOrPrefixWord] using
          sbUpd_loop3_nil rD rI hDA hIA hDI st (List.replicate off true) hd hi
      rw [heq]
      exact sb_weaken (sb_loop_exit (sb_ifPop_empty hd (sb_ret (0 : Fin 2) st))) (by simp)
  | succ n ih =>
      intro off st hd hi hbody
      let s1 := sbUpd st rD (List.replicate n true)
      have hs1_d : s1 rD = List.replicate n true := sbUpd_self _ _ _
      have hs1_i : s1 rI = List.replicate off true := by
        dsimp only [s1]; rw [sbUpd_ne _ hDI.symm, hi]
      have hs1_other : ∀ i : Fin 16, i ≠ rD → i ≠ rI → i ≠ rAcc → s1 i = st i := fun i h1 _ _ =>
        sbUpd_ne st h1 _
      have hB : Emits Body s1 (f off) bd :=
        hbody off n s1 (by omega) (Nat.le_refl _) (by omega) hs1_d hs1_i hs1_other
      have hs1_acc : s1 rAcc = st rAcc := sbUpd_ne st hDA.symm _
      have eC1 := emits_run (emits_const [false, true, true, false, false, true] s1)
      rw [hs1_acc] at eC1
      have eB := hB ([false, true, true, false, false, true].reverse ++ st rAcc)
      rw [rev_concat_acc] at eB
      have eC2 := emits_const [false, true] s1
        (([false, true, true, false, false, true] ++ f off).reverse ++ st rAcc)
      rw [rev_concat_acc] at eC2
      let chunk := [false, true, true, false, false, true] ++ f off ++ [false, true]
      let s2 := sbUpd s1 rAcc (chunk.reverse ++ st rAcc)
      let s3 := sbUpd s2 rI (List.replicate (off + 1) true)
      have hpush := sb_push rI true s2
      have hpush_eq : sbUpd s2 rI (true :: s2 rI) = s3 := by
        dsimp only [s3, s2]
        rw [sbUpd_ne _ hIA (chunk.reverse ++ st rAcc), hs1_i, List.replicate_succ]
      rw [hpush_eq] at hpush
      have hiter := sb_seq1 eC1 (sb_seq1 eB (sb_seq1 eC2 (sb_seq1 hpush (sb_ret (1 : Fin 2) s3))))
      have hs3_d : s3 rD = List.replicate n true := by
        dsimp only [s3, s2]; rw [sbUpd_ne _ hDI, sbUpd_ne _ hDA, hs1_d]
      have hs3_i : s3 rI = List.replicate (off + 1) true := sbUpd_self _ _ _
      have hrec := ih (off + 1) s3 hs3_d hs3_i fun m rem s hsum hm1 hm2 hsd hsi hsoth => by
        refine hbody m rem s (by omega) (by omega) (by omega) hsd hsi fun i h1 h2 h3 => ?_
        rw [hsoth i h1 h2 h3]
        dsimp only [s3, s2, s1]
        rw [sbUpd_ne _ h2, sbUpd_ne _ h3, sbUpd_ne _ h1]
      have heq_fin : sbUpd (sbUpd (sbUpd s3 rD []) rI (List.replicate (off + 1 + n) true)) rAcc
          ((encOrPrefixWord ((List.range n).map (fun k => f (off + 1 + k)))).reverse ++ s3 rAcc) =
          sbUpd (sbUpd (sbUpd st rD []) rI (List.replicate (off + (n + 1)) true)) rAcc
          ((encOrPrefixWord ((List.range (n + 1)).map (fun k => f (off + k)))).reverse ++ st rAcc) := by
        have hs3_acc : s3 rAcc = chunk.reverse ++ st rAcc := by
          dsimp only [s3, s2]; rw [sbUpd_ne _ hIA.symm, sbUpd_self]
        rw [hs3_acc]
        dsimp only [s3, s2, s1]
        refine sbUpd_loop3_eq rD rI hDA hIA hDI st (List.replicate n true) _ _ _ _ _ _ ?_ ?_
        · rw [rev_concat_acc, range_map_shift f off n]
          simp only [chunk, encOrPrefixWord, List.append_assoc]
        · rw [show off + 1 + n = off + (n + 1) by omega]
      rw [heq_fin] at hrec
      exact sb_weaken
        (sb_loop_step (sb_ifPop_true (by simpa [List.replicate_succ] using hd) hiter) hrec)
        (by simp [Nat.succ_mul]; omega)

private def sbEmitAndDataLoop (rSrc rI : Fin 16) (BodyF BodyT : StackBlock 16 1) :
    StackBlock 16 1 :=
  .loop (sbIfPop rSrc (sbRet 0)
    (sbSeq1 (sbEmitConst [true, false]) (sbSeq1 BodyF (sbSeq1 (.push rI true) (sbRet 1))))
    (sbSeq1 (sbEmitConst [true, false]) (sbSeq1 BodyT (sbSeq1 (.push rI true) (sbRet 1)))))

private theorem sb_emitAndDataLoop {rSrc rI : Fin 16} (hSA : rSrc ≠ rAcc) (hIA : rI ≠ rAcc)
    (hSI : rSrc ≠ rI) (BodyF BodyT : StackBlock 16 1) (f : Nat → Bool → Word) (bd : Nat) :
    ∀ (bs : Word) (off : Nat) (st : SBState 16),
      st rSrc = bs → st rI = List.replicate off true →
      (∀ (b : Bool) (m : Nat) (tl : Word) (s : SBState 16), off ≤ m → m < off + bs.length →
        s rSrc = tl → s rI = List.replicate m true →
        (∀ i : Fin 16, i ≠ rSrc → i ≠ rI → i ≠ rAcc → s i = st i) →
        Emits (if b then BodyT else BodyF) s (f m b) bd) →
      SB (sbEmitAndDataLoop rSrc rI BodyF BodyT) st 0
        (sbUpd (sbUpd (sbUpd st rSrc []) rI (List.replicate (off + bs.length) true)) rAcc
          ((encAndPrefixWord (bs.zipIdx.map fun p => f (off + p.2) p.1)).reverse ++ st rAcc))
        (bs.length * (bd + 6) + 2) := by
  intro bs
  induction bs with
  | nil =>
      intro off st hs hi _
      have heq : sbUpd (sbUpd (sbUpd st rSrc []) rI (List.replicate (off + ([] : Word).length) true))
          rAcc ((encAndPrefixWord (([] : Word).zipIdx.map fun p =>
            f (off + p.2) p.1)).reverse ++ st rAcc) = st := by
        simpa [encAndPrefixWord] using
          sbUpd_loop3_nil rSrc rI hSA hIA hSI st (List.replicate off true) hs hi
      rw [heq]
      exact sb_weaken (sb_loop_exit (sb_ifPop_empty hs (sb_ret (0 : Fin 2) st))) (by simp)
  | cons b tl ih =>
      intro off st hs hi hbody
      let s1 := sbUpd st rSrc tl
      have hs1_s : s1 rSrc = tl := sbUpd_self _ _ _
      have hs1_i : s1 rI = List.replicate off true := by
        dsimp only [s1]; rw [sbUpd_ne _ hSI.symm, hi]
      have hs1_other : ∀ i : Fin 16, i ≠ rSrc → i ≠ rI → i ≠ rAcc → s1 i = st i := fun i h1 _ _ =>
        sbUpd_ne st h1 _
      have hB : Emits (if b then BodyT else BodyF) s1 (f off b) bd :=
        hbody b off tl s1 (Nat.le_refl _) (by simp) hs1_s hs1_i hs1_other
      have hs1_acc : s1 rAcc = st rAcc := sbUpd_ne st hSA.symm _
      have eC1 := emits_run (emits_const [true, false] s1)
      rw [hs1_acc] at eC1
      have eB := hB ([true, false].reverse ++ st rAcc)
      rw [rev_concat_acc] at eB
      let s2 := sbUpd s1 rAcc (([true, false] ++ f off b).reverse ++ st rAcc)
      let s3 := sbUpd s2 rI (List.replicate (off + 1) true)
      have hpush := sb_push rI true s2
      have hpush_eq : sbUpd s2 rI (true :: s2 rI) = s3 := by
        dsimp only [s3, s2]
        rw [sbUpd_ne _ hIA (([true, false] ++ f off b).reverse ++ st rAcc), hs1_i,
          List.replicate_succ]
      rw [hpush_eq] at hpush
      have hiter : SB (sbSeq1 (sbEmitConst [true, false])
          (sbSeq1 (if b then BodyT else BodyF) (sbSeq1 (.push rI true) (sbRet 1)))) s1 1 s3
          (bd + 5) :=
        sb_weaken (sb_seq1 eC1 (sb_seq1 eB (sb_seq1 hpush (sb_ret (1 : Fin 2) s3))))
          (by simp; omega)
      have hs3_s : s3 rSrc = tl := by
        dsimp only [s3, s2]; rw [sbUpd_ne _ hSI, sbUpd_ne _ hSA, hs1_s]
      have hs3_i : s3 rI = List.replicate (off + 1) true := sbUpd_self _ _ _
      have hrec := ih (off + 1) s3 hs3_s hs3_i fun b' m tl' s hm1 hm2 hss hsi hsoth => by
        refine hbody b' m tl' s (by omega) (by simp at hm2 ⊢; omega) hss hsi fun i h1 h2 h3 => ?_
        rw [hsoth i h1 h2 h3]
        dsimp only [s3, s2, s1]
        rw [sbUpd_ne _ h2, sbUpd_ne _ h3, sbUpd_ne _ h1]
      have heq_fin : sbUpd (sbUpd (sbUpd s3 rSrc []) rI (List.replicate (off + 1 + tl.length) true))
          rAcc ((encAndPrefixWord (tl.zipIdx.map fun p => f (off + 1 + p.2) p.1)).reverse ++ s3 rAcc) =
          sbUpd (sbUpd (sbUpd st rSrc []) rI (List.replicate (off + (b :: tl).length) true)) rAcc
          ((encAndPrefixWord ((b :: tl).zipIdx.map fun p => f (off + p.2) p.1)).reverse ++ st rAcc) := by
        have hs3_acc : s3 rAcc = ([true, false] ++ f off b).reverse ++ st rAcc := by
          dsimp only [s3, s2]; rw [sbUpd_ne _ hIA.symm, sbUpd_self]
        rw [hs3_acc]
        dsimp only [s3, s2, s1]
        refine sbUpd_loop3_eq rSrc rI hSA hIA hSI st tl _ _ _ _ _ _ ?_ ?_
        · rw [rev_concat_acc, zipIdx_map_shift f off b tl]
          simp only [encAndPrefixWord, List.append_assoc]
        · rw [show off + 1 + tl.length = off + (b :: tl).length by simp; omega]
      rw [heq_fin] at hrec
      cases b
      · exact sb_weaken (sb_loop_step (sb_ifPop_false hs (by simpa using hiter)) hrec)
          (by simp only [List.length_cons, Nat.succ_mul]; omega)
      · exact sb_weaken (sb_loop_step (sb_ifPop_true hs (by simpa using hiter)) hrec)
          (by simp only [List.length_cons, Nat.succ_mul]; omega)

private def sbEmitOrDataLoop (rSrc rI : Fin 16) (BodyF BodyT : StackBlock 16 1) :
    StackBlock 16 1 :=
  .loop (sbIfPop rSrc (sbRet 0)
    (sbSeq1 (sbEmitConst [false, true, true, false, false, true])
      (sbSeq1 BodyF (sbSeq1 (sbEmitConst [false, true]) (sbSeq1 (.push rI true) (sbRet 1)))))
    (sbSeq1 (sbEmitConst [false, true, true, false, false, true])
      (sbSeq1 BodyT (sbSeq1 (sbEmitConst [false, true]) (sbSeq1 (.push rI true) (sbRet 1))))))

private theorem sb_emitOrDataLoop {rSrc rI : Fin 16} (hSA : rSrc ≠ rAcc) (hIA : rI ≠ rAcc)
    (hSI : rSrc ≠ rI) (BodyF BodyT : StackBlock 16 1) (f : Nat → Bool → Word) (bd : Nat) :
    ∀ (bs : Word) (off : Nat) (st : SBState 16),
      st rSrc = bs → st rI = List.replicate off true →
      (∀ (b : Bool) (m : Nat) (tl : Word) (s : SBState 16), off ≤ m → m < off + bs.length →
        s rSrc = tl → s rI = List.replicate m true →
        (∀ i : Fin 16, i ≠ rSrc → i ≠ rI → i ≠ rAcc → s i = st i) →
        Emits (if b then BodyT else BodyF) s (f m b) bd) →
      SB (sbEmitOrDataLoop rSrc rI BodyF BodyT) st 0
        (sbUpd (sbUpd (sbUpd st rSrc []) rI (List.replicate (off + bs.length) true)) rAcc
          ((encOrPrefixWord (bs.zipIdx.map fun p => f (off + p.2) p.1)).reverse ++ st rAcc))
        (bs.length * (bd + 13) + 2) := by
  intro bs
  induction bs with
  | nil =>
      intro off st hs hi _
      have heq : sbUpd (sbUpd (sbUpd st rSrc []) rI (List.replicate (off + ([] : Word).length) true))
          rAcc ((encOrPrefixWord (([] : Word).zipIdx.map fun p =>
            f (off + p.2) p.1)).reverse ++ st rAcc) = st := by
        simpa [encOrPrefixWord] using
          sbUpd_loop3_nil rSrc rI hSA hIA hSI st (List.replicate off true) hs hi
      rw [heq]
      exact sb_weaken (sb_loop_exit (sb_ifPop_empty hs (sb_ret (0 : Fin 2) st))) (by simp)
  | cons b tl ih =>
      intro off st hs hi hbody
      let s1 := sbUpd st rSrc tl
      have hs1_s : s1 rSrc = tl := sbUpd_self _ _ _
      have hs1_i : s1 rI = List.replicate off true := by
        dsimp only [s1]; rw [sbUpd_ne _ hSI.symm, hi]
      have hs1_other : ∀ i : Fin 16, i ≠ rSrc → i ≠ rI → i ≠ rAcc → s1 i = st i := fun i h1 _ _ =>
        sbUpd_ne st h1 _
      have hB : Emits (if b then BodyT else BodyF) s1 (f off b) bd :=
        hbody b off tl s1 (Nat.le_refl _) (by simp) hs1_s hs1_i hs1_other
      have hs1_acc : s1 rAcc = st rAcc := sbUpd_ne st hSA.symm _
      have eC1 := emits_run (emits_const [false, true, true, false, false, true] s1)
      rw [hs1_acc] at eC1
      have eB := hB ([false, true, true, false, false, true].reverse ++ st rAcc)
      rw [rev_concat_acc] at eB
      have eC2 := emits_const [false, true] s1
        (([false, true, true, false, false, true] ++ f off b).reverse ++ st rAcc)
      rw [rev_concat_acc] at eC2
      let chunk := [false, true, true, false, false, true] ++ f off b ++ [false, true]
      let s2 := sbUpd s1 rAcc (chunk.reverse ++ st rAcc)
      let s3 := sbUpd s2 rI (List.replicate (off + 1) true)
      have hpush := sb_push rI true s2
      have hpush_eq : sbUpd s2 rI (true :: s2 rI) = s3 := by
        dsimp only [s3, s2]
        rw [sbUpd_ne _ hIA (chunk.reverse ++ st rAcc), hs1_i, List.replicate_succ]
      rw [hpush_eq] at hpush
      have hiter : SB (sbSeq1 (sbEmitConst [false, true, true, false, false, true])
          (sbSeq1 (if b then BodyT else BodyF)
            (sbSeq1 (sbEmitConst [false, true]) (sbSeq1 (.push rI true) (sbRet 1))))) s1 1 s3
          (bd + 12) :=
        sb_weaken (sb_seq1 eC1 (sb_seq1 eB (sb_seq1 eC2 (sb_seq1 hpush (sb_ret (1 : Fin 2) s3)))))
          (by simp; omega)
      have hs3_s : s3 rSrc = tl := by
        dsimp only [s3, s2]; rw [sbUpd_ne _ hSI, sbUpd_ne _ hSA, hs1_s]
      have hs3_i : s3 rI = List.replicate (off + 1) true := sbUpd_self _ _ _
      have hrec := ih (off + 1) s3 hs3_s hs3_i fun b' m tl' s hm1 hm2 hss hsi hsoth => by
        refine hbody b' m tl' s (by omega) (by simp at hm2 ⊢; omega) hss hsi fun i h1 h2 h3 => ?_
        rw [hsoth i h1 h2 h3]
        dsimp only [s3, s2, s1]
        rw [sbUpd_ne _ h2, sbUpd_ne _ h3, sbUpd_ne _ h1]
      have heq_fin : sbUpd (sbUpd (sbUpd s3 rSrc []) rI (List.replicate (off + 1 + tl.length) true))
          rAcc ((encOrPrefixWord (tl.zipIdx.map fun p => f (off + 1 + p.2) p.1)).reverse ++ s3 rAcc) =
          sbUpd (sbUpd (sbUpd st rSrc []) rI (List.replicate (off + (b :: tl).length) true)) rAcc
          ((encOrPrefixWord ((b :: tl).zipIdx.map fun p => f (off + p.2) p.1)).reverse ++ st rAcc) := by
        have hs3_acc : s3 rAcc = chunk.reverse ++ st rAcc := by
          dsimp only [s3, s2]; rw [sbUpd_ne _ hIA.symm, sbUpd_self]
        rw [hs3_acc]
        dsimp only [s3, s2, s1]
        refine sbUpd_loop3_eq rSrc rI hSA hIA hSI st tl _ _ _ _ _ _ ?_ ?_
        · rw [rev_concat_acc, zipIdx_map_shift f off b tl]
          simp only [chunk, encOrPrefixWord, List.append_assoc]
        · rw [show off + 1 + tl.length = off + (b :: tl).length by simp; omega]
      rw [heq_fin] at hrec
      cases b
      · exact sb_weaken (sb_loop_step (sb_ifPop_false hs (by simpa using hiter)) hrec)
          (by simp only [List.length_cons, Nat.succ_mul]; omega)
      · exact sb_weaken (sb_loop_step (sb_ifPop_true hs (by simpa using hiter)) hrec)
          (by simp only [List.length_cons, Nat.succ_mul]; omega)

/-! ### Tableau Slice Emitters & `sbCompileTableau` -/

/-- `encAndListWord ws` equals `encAndPrefixWord ws` followed by the `⊤` terminator. -/
theorem encAndListWord_eq_prefix (ws : List Word) :
    encAndListWord ws = encAndPrefixWord ws ++ [false, true, false, false] := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [encAndListWord, encAndPrefixWord, ih, List.append_assoc]

private theorem sb_andLoop_finish (ws : List Word) (sPre : SBState 16) (m : Nat) (acc : Word)
    (hd : sPre rDown = []) (hi : sPre rIdx = []) :
    SB (sbSeq1 (sbEmitConst [false, true, false, false]) (sbClear 16 rIdx))
      (sbUpd (sbUpd (sbUpd sPre rDown []) rIdx (List.replicate m true)) rAcc
        ((encAndPrefixWord ws).reverse ++ acc)) 0
      (sbUpd sPre rAcc ((encAndListWord ws).reverse ++ acc))
      (5 + (2 * m + 2)) := by
  let sMid := sbUpd (sbUpd sPre rDown []) rIdx (List.replicate m true)
  have eEnd := emits_const [false, true, false, false] sMid ((encAndPrefixWord ws).reverse ++ acc)
  rw [rev_concat_acc, ← encAndListWord_eq_prefix] at eEnd
  let s3 := sbUpd sMid rAcc ((encAndListWord ws).reverse ++ acc)
  have eClr := sb_clear rIdx s3
  have hs3_i : s3 rIdx = List.replicate m true := by
    dsimp only [s3, sMid]; rw [sbUpd_ne _ (by decide), sbUpd_self]
  rw [hs3_i, List.length_replicate] at eClr
  have hAI : rAcc ≠ rIdx := by decide
  have heq_fin : sbUpd s3 rIdx [] = sbUpd sPre rAcc ((encAndListWord ws).reverse ++ acc) := by
    funext i; dsimp only [s3, sMid, sbUpd]
    by_cases ha : i = rAcc
    · subst ha; simp [hAI]
    · by_cases hi' : i = rIdx
      · subst hi'; simp [hAI.symm, hi]
      · by_cases hd' : i = rDown
        · subst hd'; simp [(by decide : rDown ≠ rAcc), (by decide : rDown ≠ rIdx), hd]
        · simp [ha, hi', hd']
  rw [heq_fin] at eClr
  exact sb_weaken (sb_seq1 eEnd eClr) (by simp)

private theorem sb_orLoop_finish (ws : List Word) (sPre : SBState 16) (m : Nat) (acc : Word)
    (hd : sPre rDown = []) (hi : sPre rIdx = []) :
    SB (sbSeq1 (sbEmitConst [false, false]) (sbClear 16 rIdx))
      (sbUpd (sbUpd (sbUpd sPre rDown []) rIdx (List.replicate m true)) rAcc
        ((encOrPrefixWord ws).reverse ++ acc)) 0
      (sbUpd sPre rAcc ((encOrListWord ws).reverse ++ acc))
      (3 + (2 * m + 2)) := by
  let sMid := sbUpd (sbUpd sPre rDown []) rIdx (List.replicate m true)
  have eEnd := emits_const [false, false] sMid ((encOrPrefixWord ws).reverse ++ acc)
  rw [rev_concat_acc, ← encOrListWord_eq_prefix] at eEnd
  let s3 := sbUpd sMid rAcc ((encOrListWord ws).reverse ++ acc)
  have eClr := sb_clear rIdx s3
  have hs3_i : s3 rIdx = List.replicate m true := by
    dsimp only [s3, sMid]; rw [sbUpd_ne _ (by decide), sbUpd_self]
  rw [hs3_i, List.length_replicate] at eClr
  have hAI : rAcc ≠ rIdx := by decide
  have heq_fin : sbUpd s3 rIdx [] = sbUpd sPre rAcc ((encOrListWord ws).reverse ++ acc) := by
    funext i; dsimp only [s3, sMid, sbUpd]
    by_cases ha : i = rAcc
    · subst ha; simp [hAI]
    · by_cases hi' : i = rIdx
      · subst hi'; simp [hAI.symm, hi]
      · by_cases hd' : i = rDown
        · subst hd'; simp [(by decide : rDown ≠ rAcc), (by decide : rDown ≠ rIdx), hd]
        · simp [ha, hi', hd']
  rw [heq_fin] at eClr
  exact sb_weaken (sb_seq1 eEnd eClr) (by simp)

private def sbWrapAndFromReg (rSrc : Fin 16) (Body : StackBlock 16 1) : StackBlock 16 1 :=
  sbSeq1 (sbCopyWord 16 rSrc rDown rScr)
    (sbSeq1 (sbEmitAndLoop rDown rIdx Body)
      (sbSeq1 (sbEmitConst [false, true, false, false]) (sbClear 16 rIdx)))

private theorem emits_wrapAndFromReg {rSrc : Fin 16} (h1 : rSrc ≠ rDown) (h2 : rSrc ≠ rScr)
    (hSA : rSrc ≠ rAcc) (_hSI : rSrc ≠ rIdx)
    (Body : StackBlock 16 1) (f : Nat → Word) (bd n : Nat)
    (st : SBState 16) (hsrc : st rSrc = List.replicate n true)
    (hd : st rDown = []) (hi : st rIdx = []) (hscr : st rScr = [])
    (hbody : ∀ (m rem : Nat) (s : SBState 16), rem + m + 1 = n → m < n →
      s rDown = List.replicate rem true → s rIdx = List.replicate m true →
      (∀ i : Fin 16, i ≠ rDown → i ≠ rIdx → i ≠ rAcc → s i = st i) →
      Emits Body s (f m) bd) :
    Emits (sbWrapAndFromReg rSrc Body) st (encAndListWord ((List.range n).map f))
      (7 * n + 5 + (n * (bd + 6) + 2) + 5 + (2 * n + 2)) := by
  intro acc
  let s0 := sbUpd st rAcc acc
  have hs0_src : s0 rSrc = List.replicate n true := by dsimp only [s0]; rw [sbUpd_ne _ hSA, hsrc]
  have hs0_scr : s0 rScr = [] := by dsimp only [s0]; rw [sbUpd_ne _ (by decide), hscr]
  have hs0_d : s0 rDown = [] := by dsimp only [s0]; rw [sbUpd_ne _ (by decide), hd]
  have eCopy := sb_copyWord h1 h2 (by decide : rDown ≠ rScr) s0 hs0_scr
  rw [hs0_src, hs0_d, List.length_replicate, List.append_nil] at eCopy
  let s1 := sbUpd s0 rDown (List.replicate n true)
  have hs1_d : s1 rDown = List.replicate n true := sbUpd_self _ _ _
  have hs1_i : s1 rIdx = List.replicate 0 true := by
    dsimp only [s1, s0]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), hi]; rfl
  have hs1_acc : s1 rAcc = acc := by
    dsimp only [s1, s0]; rw [sbUpd_ne _ (by decide), sbUpd_self]
  have eLoop := sb_emitAndLoop (by decide : rDown ≠ rAcc) (by decide : rIdx ≠ rAcc)
    (by decide : rDown ≠ rIdx) Body f bd n 0 s1 hs1_d hs1_i fun m rem s hsum _ hm2 hsd hsi hsoth =>
      hbody m rem s (by omega) (by omega) hsd hsi fun i hi1 hi2 hi3 => by
        rw [hsoth i hi1 hi2 hi3]
        dsimp only [s1, s0]
        rw [sbUpd_ne _ hi1, sbUpd_ne _ hi3]
  rw [hs1_acc] at eLoop
  have hs0_i : s0 rIdx = [] := by dsimp only [s0]; rw [sbUpd_ne _ (by decide), hi]
  have eFin := sb_andLoop_finish ((List.range n).map f) s0 n acc hs0_d hs0_i
  have heq_in : sbUpd (sbUpd (sbUpd s1 rDown []) rIdx (List.replicate (0 + n) true)) rAcc
      ((encAndPrefixWord ((List.range n).map (fun k => f (0 + k)))).reverse ++ acc) =
      sbUpd (sbUpd (sbUpd s0 rDown []) rIdx (List.replicate n true)) rAcc
        ((encAndPrefixWord ((List.range n).map f)).reverse ++ acc) := by
    simp [s1, sbUpd_override]
  have heq_out : sbUpd s0 rAcc ((encAndListWord ((List.range n).map f)).reverse ++ acc) =
      sbUpd st rAcc ((encAndListWord ((List.range n).map f)).reverse ++ acc) := by
    simp [s0, sbUpd_override]
  rw [heq_in] at eLoop
  rw [heq_out] at eFin
  simpa [sbWrapAndFromReg] using
    sb_weaken (sb_seq1 eCopy (sb_seq1 eLoop eFin)) (by omega)

private def sbWrapOrFromW (Body : StackBlock 16 1) : StackBlock 16 1 :=
  sbSeq1 (sbCopyWord 16 rW rDown rScr)
    (sbSeq1 (sbEmitOrLoop rDown rIdx Body)
      (sbSeq1 (sbEmitConst [false, false]) (sbClear 16 rIdx)))

private theorem emits_wrapOrFromW (Body : StackBlock 16 1) (f : Nat → Word) (bd n : Nat)
    (st : SBState 16) (hw : st rW = List.replicate n true)
    (hd : st rDown = []) (hi : st rIdx = []) (hscr : st rScr = [])
    (hbody : ∀ (m rem : Nat) (s : SBState 16), rem + m + 1 = n → m < n →
      s rDown = List.replicate rem true → s rIdx = List.replicate m true →
      (∀ i : Fin 16, i ≠ rDown → i ≠ rIdx → i ≠ rAcc → s i = st i) →
      Emits Body s (f m) bd) :
    Emits (sbWrapOrFromW Body) st (encOrListWord ((List.range n).map f))
      (7 * n + 5 + (n * (bd + 13) + 2) + 3 + (2 * n + 2)) := by
  intro acc
  let s0 := sbUpd st rAcc acc
  have hs0_w : s0 rW = List.replicate n true := by dsimp only [s0]; rw [sbUpd_ne _ (by decide), hw]
  have hs0_scr : s0 rScr = [] := by dsimp only [s0]; rw [sbUpd_ne _ (by decide), hscr]
  have hs0_d : s0 rDown = [] := by dsimp only [s0]; rw [sbUpd_ne _ (by decide), hd]
  have eCopy := sb_copyWord (by decide : rW ≠ rDown) (by decide : rW ≠ rScr)
    (by decide : rDown ≠ rScr) s0 hs0_scr
  rw [hs0_w, hs0_d, List.length_replicate, List.append_nil] at eCopy
  let s1 := sbUpd s0 rDown (List.replicate n true)
  have hs1_d : s1 rDown = List.replicate n true := sbUpd_self _ _ _
  have hs1_i : s1 rIdx = List.replicate 0 true := by
    dsimp only [s1, s0]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), hi]; rfl
  have hs1_acc : s1 rAcc = acc := by
    dsimp only [s1, s0]; rw [sbUpd_ne _ (by decide), sbUpd_self]
  have eLoop := sb_emitOrLoop (by decide : rDown ≠ rAcc) (by decide : rIdx ≠ rAcc)
    (by decide : rDown ≠ rIdx) Body f bd n 0 s1 hs1_d hs1_i fun m rem s hsum _ hm2 hsd hsi hsoth =>
      hbody m rem s (by omega) (by omega) hsd hsi fun i hi1 hi2 hi3 => by
        rw [hsoth i hi1 hi2 hi3]
        dsimp only [s1, s0]
        rw [sbUpd_ne _ hi1, sbUpd_ne _ hi3]
  rw [hs1_acc] at eLoop
  have hs0_i : s0 rIdx = [] := by dsimp only [s0]; rw [sbUpd_ne _ (by decide), hi]
  have eFin := sb_orLoop_finish ((List.range n).map f) s0 n acc hs0_d hs0_i
  have heq_in : sbUpd (sbUpd (sbUpd s1 rDown []) rIdx (List.replicate (0 + n) true)) rAcc
      ((encOrPrefixWord ((List.range n).map (fun k => f (0 + k)))).reverse ++ acc) =
      sbUpd (sbUpd (sbUpd s0 rDown []) rIdx (List.replicate n true)) rAcc
        ((encOrPrefixWord ((List.range n).map f)).reverse ++ acc) := by
    simp [s1, sbUpd_override]
  have heq_out : sbUpd s0 rAcc ((encOrListWord ((List.range n).map f)).reverse ++ acc) =
      sbUpd st rAcc ((encOrListWord ((List.range n).map f)).reverse ++ acc) := by
    simp [s0, sbUpd_override]
  rw [heq_in] at eLoop
  rw [heq_out] at eFin
  simpa [sbWrapOrFromW] using
    sb_weaken (sb_seq1 eCopy (sb_seq1 eLoop eFin)) (by omega)

private def sbWrapAndConst (n off : Nat) (Body : StackBlock 16 1) : StackBlock 16 1 :=
  sbSeq1 (sbPushWord 16 rDown (List.replicate n true))
    (sbSeq1 (sbPushWord 16 rIdx (List.replicate off true))
      (sbSeq1 (sbEmitAndLoop rDown rIdx Body)
        (sbSeq1 (sbEmitConst [false, true, false, false]) (sbClear 16 rIdx))))

private theorem emits_wrapAndConst (n off : Nat) (Body : StackBlock 16 1) (f : Nat → Word)
    (bd : Nat) (st : SBState 16) (hd : st rDown = []) (hi : st rIdx = [])
    (hbody : ∀ (m rem : Nat) (s : SBState 16), rem + m + 1 = off + n → off ≤ m → m < off + n →
      s rDown = List.replicate rem true → s rIdx = List.replicate m true →
      (∀ i : Fin 16, i ≠ rDown → i ≠ rIdx → i ≠ rAcc → s i = st i) →
      Emits Body s (f m) bd) :
    Emits (sbWrapAndConst n off Body) st
      (encAndListWord ((List.range n).map (fun k => f (off + k))))
      (n + 1 + (off + 1) + (n * (bd + 6) + 2) + 5 + (2 * (off + n) + 2)) := by
  intro acc
  let s0 := sbUpd st rAcc acc
  have hs0_d : s0 rDown = [] := by dsimp only [s0]; rw [sbUpd_ne _ (by decide), hd]
  have eD := sb_pushWord rDown (List.replicate n true) s0
  rw [hs0_d, List.append_nil, List.length_replicate] at eD
  let s1 := sbUpd s0 rDown (List.replicate n true)
  have eI := sb_pushWord rIdx (List.replicate off true) s1
  have hs1_i : s1 rIdx = [] := by
    dsimp only [s1, s0]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), hi]
  rw [hs1_i, List.append_nil, List.length_replicate] at eI
  let s2 := sbUpd s1 rIdx (List.replicate off true)
  have hs2_d : s2 rDown = List.replicate n true := by
    dsimp only [s2]; rw [sbUpd_ne _ (by decide)]; simp [s1]
  have hs2_i : s2 rIdx = List.replicate off true := sbUpd_self _ _ _
  have hs2_acc : s2 rAcc = acc := by
    dsimp only [s2, s1, s0]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_self]
  have eLoop := sb_emitAndLoop (by decide : rDown ≠ rAcc) (by decide : rIdx ≠ rAcc)
    (by decide : rDown ≠ rIdx) Body f bd n off s2 hs2_d hs2_i fun m rem s hsum hm1 hm2 hsd hsi hsoth =>
      hbody m rem s hsum hm1 hm2 hsd hsi fun i hi1 hi2 hi3 => by
        rw [hsoth i hi1 hi2 hi3]
        dsimp only [s2, s1, s0]
        rw [sbUpd_ne _ hi2, sbUpd_ne _ hi1, sbUpd_ne _ hi3]
  rw [hs2_acc] at eLoop
  let sBase := sbUpd s0 rAcc acc
  have hs2_r : sbUpd (sbUpd (sbUpd s2 rDown []) rIdx (List.replicate (off + n) true)) rAcc
      ((encAndPrefixWord ((List.range n).map (fun k => f (off + k)))).reverse ++ acc) =
      sbUpd (sbUpd (sbUpd st rDown []) rIdx (List.replicate (off + n) true)) rAcc
        ((encAndPrefixWord ((List.range n).map (fun k => f (off + k)))).reverse ++ acc) := by
    funext i; dsimp only [s2, s1, s0, sbUpd]
    by_cases ha : i = rAcc
    · subst ha; simp
    · by_cases hii : i = rIdx
      · subst hii; simp [(by decide : rIdx ≠ rAcc)]
      · by_cases hdi : i = rDown
        · subst hdi; simp [(by decide : rDown ≠ rAcc), (by decide : rDown ≠ rIdx)]
        · simp [ha, hii, hdi]
  have eFin := sb_andLoop_finish ((List.range n).map (fun k => f (off + k))) st (off + n) acc hd hi
  rw [← hs2_r] at eFin
  simpa [sbWrapAndConst] using
    sb_weaken (sb_seq1 eD (sb_seq1 eI (sb_seq1 eLoop eFin))) (by omega)

/-! #### Tableau Variable Configurations & Steady-State Environment -/

/-- Total tableau variable count `m + (T + 1) * bmTabFrame p nx m T`. -/
def bmTabN (p : Program) (nx m T : Nat) : Nat :=
  m + (T + 1) * bmTabFrame p nx m T

/-- Register invariant for emitting tableau time slice `t` of `p` on `(x, m, T)`. -/
structure TabSliceEnv (p : Program) (x : Word) (m T t : Nat) (st : SBState 16) : Prop where
  hm : st rM = List.replicate m true
  ht : st rT = List.replicate T true
  hw : st rW = List.replicate (bmTabW x.length m T) true
  hf : st rF = List.replicate (bmTabFrame p x.length m T) true
  hbase : st rBase = List.replicate (sliceBase m (bmTabFrame p x.length m T) t) true
  hdown : st rDown = []
  hidx : st rIdx = []
  hsubdn : st rSubDn = []
  hsubix : st rSubIx = []
  htbl : st rTbl = []
  haux : st rAux = []
  hsbit : st rSBit = []
  hscr : st rScr = []

private def qVarCfg (nextT : Bool) (cQ : Nat) (mode : IdxMode) : OffsetVarCfg :=
  { useBase := true, addFrame := nextT, constOff := cQ, wMult := 0, idxMode := mode }

private def pVarCfg (p : Program) (nextT : Bool) (cQ : Nat) (mode : IdxMode) : OffsetVarCfg :=
  { useBase := true, addFrame := nextT, constOff := bmTabQ p + cQ, wMult := 0, idxMode := mode }

private def hVarCfg (p : Program) (nextT : Bool) (cI : Nat) (mode : IdxMode) : OffsetVarCfg :=
  { useBase := true, addFrame := nextT, constOff := 2 * bmTabQ p + cI, wMult := 0, idxMode := mode }

private def isVarCfg (p : Program) (nextT : Bool) (mode : IdxMode) : OffsetVarCfg :=
  { useBase := true, addFrame := nextT, constOff := 2 * bmTabQ p, wMult := 1, idxMode := mode }

private def bVarCfg (p : Program) (nextT : Bool) (mode : IdxMode) : OffsetVarCfg :=
  { useBase := true, addFrame := nextT, constOff := 2 * bmTabQ p, wMult := 2, idxMode := mode }

private def hsymVarCfg (p : Program) (s : Nat) : OffsetVarCfg :=
  { useBase := true, addFrame := false, constOff := 2 * bmTabQ p + s, wMult := 3, idxMode := .none }

private def actVarCfg (p : Program) (op : Nat) (mode : IdxMode) : OffsetVarCfg :=
  { useBase := true, addFrame := false, constOff := 2 * bmTabQ p + 3 + op, wMult := 3, idxMode := mode }

private def witVarCfg : OffsetVarCfg :=
  { useBase := false, addFrame := false, constOff := 0, wMult := 0, idxMode := .subIdx }

/-- Advancing the slice index `t` by one shifts `sliceBase` by one frame `F`. -/
theorem sliceBase_succ (m F t : Nat) : sliceBase m F (t + 1) = sliceBase m F t + F := by
  simp [sliceBase, Nat.succ_mul, Nat.add_assoc]

private theorem sliceBase_add_frame_le (p : Program) (x : Word) (m T t : Nat) (ht : t ≤ T) :
    sliceBase m (bmTabFrame p x.length m T) t + bmTabFrame p x.length m T ≤
      bmTabN p x.length m T := by
  have hm : t * bmTabFrame p x.length m T + bmTabFrame p x.length m T ≤
      (T + 1) * bmTabFrame p x.length m T := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (Nat.succ_le_succ ht)
  dsimp only [sliceBase, bmTabN]
  omega

private theorem classifyTrans_bounds' (p : Program) (q : Nat) (sym : Symbol) (hq : q < bmTabQ p) :
    (SATCertificate.classifyTrans p q sym).1 < bmTabQ p ∧
      (SATCertificate.classifyTrans p q sym).2 < 6 := by
  dsimp only [SATCertificate.classifyTrans]
  cases BinaryMachine.lookup p q sym with
  | none => dsimp only [bmTabQ] at hq ⊢; exact ⟨hq, by decide⟩
  | some ins =>
      rcases ins with ⟨q', op⟩
      dsimp only
      by_cases hvalid : (decide (q' < p.length) && SATCertificate.validActionOp op) = true
      · simp only [hvalid, ↓reduceIte]
        rw [Bool.and_eq_true, decide_eq_true_eq] at hvalid
        have hop : op < 6 := by
          rcases op with _ | _ | _ | _ | _ | _ | k
          · simp [SATCertificate.validActionOp] at hvalid
          · omega
          · omega
          · omega
          · omega
          · omega
          · simp [SATCertificate.validActionOp] at hvalid
        dsimp only [bmTabQ]; exact ⟨by omega, hop⟩
      · simp only [hvalid, Bool.false_eq_true, ↓reduceIte]
        dsimp only [bmTabQ] at hq ⊢; exact ⟨hq, by decide⟩

private def sbEmitSymCond (p : Program) (s : Nat) : StackBlock 16 1 :=
  match s with
  | 0 => sbEmitNeg (sbEmitOffsetVar (isVarCfg p false .idx))
  | 1 => sbEmitConj (sbEmitOffsetVar (isVarCfg p false .idx))
      (sbEmitNeg (sbEmitOffsetVar (bVarCfg p false .idx)))
  | _ => sbEmitConj (sbEmitOffsetVar (isVarCfg p false .idx))
      (sbEmitOffsetVar (bVarCfg p false .idx))

private def sbEmitHeadSymOne (p : Program) (s : Nat) : StackBlock 16 1 :=
  sbEmitIff (sbEmitOffsetVar (hsymVarCfg p s))
    (sbWrapOrFromW (sbEmitConj (sbEmitOffsetVar (hVarCfg p false 0 .idx)) (sbEmitSymCond p s)))

private theorem emits_headSymOne (p : Program) (x : Word) (m T t s : Nat) (ht : t ≤ T)
    (_hs : s < 3) (st : SBState 16) (env : TabSliceEnv p x m T t st) :
    Emits (sbEmitHeadSymOne p s) st
      (SATCertificate.encIffBody (encHsymVar p x.length m T t s)
        (encOrListWord ((List.range (bmTabW x.length m T)).map fun i =>
          SATCertificate.encConjBody (encHVar p x.length m T t i) (encSymCondWord p x.length m T t i s))))
      (60 * bmTabW x.length m T * (8 * bmTabN p x.length m T + 100) +
        16 * bmTabN p x.length m T + 200) := by
  let V := 8 * bmTabN p x.length m T + 60
  have hsbd := sliceBase_add_frame_le p x m T t ht
  have hL : Emits (sbEmitOffsetVar (hsymVarCfg p s)) st (encHsymVar p x.length m T t s) V := by
    have h := emits_offsetVar (hsymVarCfg p s) (by dsimp [hsymVarCfg]; decide) st env.hscr
    have hval : offsetVal st (hsymVarCfg p s) =
        sliceBase m (bmTabFrame p x.length m T) t + 2 * bmTabQ p + 3 * bmTabW x.length m T + s := by
      simp [offsetVal, hsymVarCfg, idxModeVal, env.hbase, env.hw]; omega
    have hle : offsetVal st (hsymVarCfg p s) ≤ bmTabN p x.length m T := by
      rw [hval]; dsimp only [bmTabFrame] at hsbd ⊢; omega
    simpa [encHsymVar, hval, Nat.add_assoc] using emits_weaken h (by dsimp only [V]; omega)
  let body := sbEmitConj (sbEmitOffsetVar (hVarCfg p false 0 .idx)) (sbEmitSymCond p s)
  have hR : Emits (sbWrapOrFromW body) st
      (encOrListWord ((List.range (bmTabW x.length m T)).map fun i =>
        SATCertificate.encConjBody (encHVar p x.length m T t i) (encSymCondWord p x.length m T t i s)))
      (7 * bmTabW x.length m T + 5 + (bmTabW x.length m T * (3 * V + 22) + 2) + 3 +
        (2 * bmTabW x.length m T + 2)) := by
    refine emits_wrapOrFromW body _ (3 * V + 9) (bmTabW x.length m T) st env.hw env.hdown env.hidx
      env.hscr ?_
    intro i rem st' hsum hi hdn hix hoth
    have hscr' : st' rScr = [] := by rw [hoth rScr (by decide) (by decide) (by decide), env.hscr]
    have hbase' : st' rBase = List.replicate (sliceBase m (bmTabFrame p x.length m T) t) true := by
      rw [hoth rBase (by decide) (by decide) (by decide), env.hbase]
    have hw' : st' rW = List.replicate (bmTabW x.length m T) true := by
      rw [hoth rW (by decide) (by decide) (by decide), env.hw]
    have hh : Emits (sbEmitOffsetVar (hVarCfg p false 0 .idx)) st' (encHVar p x.length m T t i) V := by
      have h := emits_offsetVar (hVarCfg p false 0 .idx) (by dsimp [hVarCfg]; decide) st' hscr'
      have hval : offsetVal st' (hVarCfg p false 0 .idx) =
          sliceBase m (bmTabFrame p x.length m T) t + 2 * bmTabQ p + i := by
        simp [offsetVal, hVarCfg, idxModeVal, hbase', hix]
      have hle : offsetVal st' (hVarCfg p false 0 .idx) ≤ bmTabN p x.length m T := by
        rw [hval]; dsimp only [bmTabFrame] at hsbd ⊢; omega
      simpa [encHVar, hval, Nat.add_assoc] using emits_weaken h (by dsimp only [V]; omega)
    have his : Emits (sbEmitOffsetVar (isVarCfg p false .idx)) st'
        (encIsVar p x.length m T t i) V := by
      have h := emits_offsetVar (isVarCfg p false .idx) (by dsimp [isVarCfg]; decide) st' hscr'
      have hval : offsetVal st' (isVarCfg p false .idx) =
          sliceBase m (bmTabFrame p x.length m T) t + 2 * bmTabQ p + bmTabW x.length m T + i := by
        simp [offsetVal, isVarCfg, idxModeVal, hbase', hw', hix]
      have hle : offsetVal st' (isVarCfg p false .idx) ≤ bmTabN p x.length m T := by
        rw [hval]; dsimp only [bmTabFrame] at hsbd ⊢; omega
      simpa [encIsVar, hval, Nat.add_assoc] using emits_weaken h (by dsimp only [V]; omega)
    have hb : Emits (sbEmitOffsetVar (bVarCfg p false .idx)) st' (encBVar p x.length m T t i) V := by
      have h := emits_offsetVar (bVarCfg p false .idx) (by dsimp [bVarCfg]; decide) st' hscr'
      have hval : offsetVal st' (bVarCfg p false .idx) =
          sliceBase m (bmTabFrame p x.length m T) t + 2 * bmTabQ p + 2 * bmTabW x.length m T + i := by
        simp [offsetVal, bVarCfg, idxModeVal, hbase', hw', hix]
      have hle : offsetVal st' (bVarCfg p false .idx) ≤ bmTabN p x.length m T := by
        rw [hval]; dsimp only [bmTabFrame] at hsbd ⊢; omega
      simpa [encBVar, hval, Nat.add_assoc] using emits_weaken h (by dsimp only [V]; omega)
    have hsym : Emits (sbEmitSymCond p s) st' (encSymCondWord p x.length m T t i s) (2 * V + 6) := by
      rcases s with _ | _ | k
      · simpa [sbEmitSymCond, encSymCondWord] using emits_weaken (emits_neg his) (by omega)
      · simpa [sbEmitSymCond, encSymCondWord] using emits_weaken (emits_conj his (emits_neg hb)) (by omega)
      · simpa [sbEmitSymCond, encSymCondWord] using emits_weaken (emits_conj his hb) (by omega)
    exact emits_weaken (emits_conj hh hsym) (by omega)
  have hIff := emits_iff hL hR
  have hmul : 2 * (bmTabW x.length m T * (3 * V + 22)) + 18 * bmTabW x.length m T ≤
      60 * bmTabW x.length m T * (8 * bmTabN p x.length m T + 100) := by
    have h1 : 2 * (3 * V + 22) + 18 ≤ 60 * (8 * bmTabN p x.length m T + 100) := by
      dsimp only [V]; omega
    calc 2 * (bmTabW x.length m T * (3 * V + 22)) + 18 * bmTabW x.length m T
        = bmTabW x.length m T * (2 * (3 * V + 22) + 18) := by ring
      _ ≤ bmTabW x.length m T * (60 * (8 * bmTabN p x.length m T + 100)) :=
          Nat.mul_le_mul_left _ h1
      _ = 60 * bmTabW x.length m T * (8 * bmTabN p x.length m T + 100) := by ring
  dsimp only [sbEmitHeadSymOne]
  refine emits_weaken hIff ?_
  dsimp only [V] at hmul ⊢
  omega

private def sbEmitHeadSym (p : Program) : StackBlock 16 1 :=
  sbSeq1 (sbEmitConst [true, false])
    (sbSeq1 (sbEmitHeadSymOne p 0)
      (sbSeq1 (sbEmitConst [true, false])
        (sbSeq1 (sbEmitHeadSymOne p 1)
          (sbSeq1 (sbEmitConst [true, false])
            (sbSeq1 (sbEmitHeadSymOne p 2) (sbEmitConst [false, true, false, false]))))))

private theorem emits_headSym (p : Program) (x : Word) (m T t : Nat) (ht : t ≤ T)
    (st : SBState 16) (env : TabSliceEnv p x m T t st) :
    Emits (sbEmitHeadSym p) st (encHeadSymWord p x.length m T t)
      (200 * bmTabW x.length m T * (8 * bmTabN p x.length m T + 100) +
        50 * bmTabN p x.length m T + 700) := by
  have e0 := emits_headSymOne p x m T t 0 ht (by decide) st env
  have e1 := emits_headSymOne p x m T t 1 ht (by decide) st env
  have e2 := emits_headSymOne p x m T t 2 ht (by decide) st env
  have hall := emits_seq (emits_const [true, false] st)
    (emits_seq e0 (emits_seq (emits_const [true, false] st)
      (emits_seq e1 (emits_seq (emits_const [true, false] st)
        (emits_seq e2 (emits_const [false, true, false, false] st))))))
  have hr3 : List.range 3 = [0, 1, 2] := by decide
  have henc : [true, false] ++ (SATCertificate.encIffBody (encHsymVar p x.length m T t 0)
        (encOrListWord ((List.range (bmTabW x.length m T)).map fun i =>
          SATCertificate.encConjBody (encHVar p x.length m T t i) (encSymCondWord p x.length m T t i 0))) ++
      ([true, false] ++ (SATCertificate.encIffBody (encHsymVar p x.length m T t 1)
        (encOrListWord ((List.range (bmTabW x.length m T)).map fun i =>
          SATCertificate.encConjBody (encHVar p x.length m T t i) (encSymCondWord p x.length m T t i 1))) ++
       ([true, false] ++ (SATCertificate.encIffBody (encHsymVar p x.length m T t 2)
        (encOrListWord ((List.range (bmTabW x.length m T)).map fun i =>
          SATCertificate.encConjBody (encHVar p x.length m T t i) (encSymCondWord p x.length m T t i 2))) ++
        [false, true, false, false]))))) =
      encHeadSymWord p x.length m T t := by
    simp only [encHeadSymWord, hr3, List.map_cons, List.map_nil, encAndListWord, List.append_assoc]
  rw [henc] at hall
  have h180 : 3 * (60 * bmTabW x.length m T * (8 * bmTabN p x.length m T + 100)) ≤
      200 * bmTabW x.length m T * (8 * bmTabN p x.length m T + 100) := by
    calc 3 * (60 * bmTabW x.length m T * (8 * bmTabN p x.length m T + 100))
        = 180 * (bmTabW x.length m T * (8 * bmTabN p x.length m T + 100)) := by ring
      _ ≤ 200 * (bmTabW x.length m T * (8 * bmTabN p x.length m T + 100)) :=
          Nat.mul_le_mul_right _ (by omega)
      _ = 200 * bmTabW x.length m T * (8 * bmTabN p x.length m T + 100) := by ring
  refine emits_weaken hall ?_
  simp only [List.length_cons, List.length_nil]
  omega

private def sbEmitAndListConst : List (StackBlock 16 1) → StackBlock 16 1
  | [] => sbEmitConst [false, true, false, false]
  | B :: Bs => sbSeq1 (sbEmitConst [true, false]) (sbSeq1 B (sbEmitAndListConst Bs))

private theorem emits_andListConst_aux :
    ∀ (bs : List (StackBlock 16 1)) (ws : List Word) (st : SBState 16) (bd : Nat),
      List.Forall₂ (fun B w => Emits B st w bd) bs ws →
      Emits (sbEmitAndListConst bs) st (encAndListWord ws) (bs.length * (bd + 3) + 5) := by
  intro bs ws st bd h
  induction h with
  | nil =>
      simpa [sbEmitAndListConst, encAndListWord] using emits_const [false, true, false, false] st
  | @cons B w bs ws hB _ ih =>
      have hseq := emits_seq (emits_const [true, false] st) (emits_seq hB ih)
      simpa [sbEmitAndListConst, encAndListWord, List.append_assoc] using
        emits_weaken hseq (by simp [List.length_cons, Nat.succ_mul]; omega)

private theorem forall₂_map_both {α : Type} (xs : List α) (fB : α → StackBlock 16 1)
    (fw : α → Word) (st : SBState 16) (bd : Nat)
    (h : ∀ a ∈ xs, Emits (fB a) st (fw a) bd) :
    List.Forall₂ (fun B w => Emits B st w bd) (xs.map fB) (xs.map fw) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
      exact List.Forall₂.cons (h a (by simp)) (ih fun y hy => h y (by simp [hy]))

private def sbEmitActAtMostOne (p : Program) : StackBlock 16 1 :=
  sbEmitAndListConst ((List.range 6).map fun a =>
    sbEmitAndListConst ((List.range a).map fun b =>
      sbEmitNeg (sbEmitConj (sbEmitOffsetVar (actVarCfg p b .none))
        (sbEmitOffsetVar (actVarCfg p a .none)))))

private theorem emits_actAtMostOne (p : Program) (x : Word) (m T t : Nat) (ht : t ≤ T)
    (st : SBState 16) (env : TabSliceEnv p x m T t st) :
    Emits (sbEmitActAtMostOne p) st (encActAtMostOneWord p x.length m T t)
      (600 * bmTabN p x.length m T + 5000) := by
  let V := 8 * bmTabN p x.length m T + 60
  have hsbd := sliceBase_add_frame_le p x m T t ht
  have hact : ∀ op, op < 6 → Emits (sbEmitOffsetVar (actVarCfg p op .none)) st
      (encActVar p x.length m T t op) V := by
    intro op hop
    have h := emits_offsetVar (actVarCfg p op .none) (by dsimp [actVarCfg]; decide) st env.hscr
    have hval : offsetVal st (actVarCfg p op .none) =
        sliceBase m (bmTabFrame p x.length m T) t + 2 * bmTabQ p +
          3 * bmTabW x.length m T + 3 + op := by
      simp [offsetVal, actVarCfg, idxModeVal, env.hbase, env.hw]; omega
    have hle : offsetVal st (actVarCfg p op .none) ≤ bmTabN p x.length m T := by
      rw [hval]; dsimp only [bmTabFrame] at hsbd ⊢; omega
    simpa [encActVar, hval, Nat.add_assoc] using emits_weaken h (by dsimp only [V]; omega)
  have houter := emits_andListConst_aux _ _ st (6 * (2 * V + 9) + 5)
    (forall₂_map_both (List.range 6)
      (fun a => sbEmitAndListConst ((List.range a).map fun b =>
        sbEmitNeg (sbEmitConj (sbEmitOffsetVar (actVarCfg p b .none))
          (sbEmitOffsetVar (actVarCfg p a .none)))))
      (fun a => encAndListWord ((List.range a).map fun b =>
        SATCertificate.encNegBody (SATCertificate.encConjBody
          (encActVar p x.length m T t b) (encActVar p x.length m T t a))))
      st (6 * (2 * V + 9) + 5) fun a ha => by
        rw [List.mem_range] at ha
        have hinner := emits_andListConst_aux _ _ st (2 * V + 6)
          (forall₂_map_both (List.range a)
            (fun b => sbEmitNeg (sbEmitConj (sbEmitOffsetVar (actVarCfg p b .none))
              (sbEmitOffsetVar (actVarCfg p a .none))))
            (fun b => SATCertificate.encNegBody (SATCertificate.encConjBody
              (encActVar p x.length m T t b) (encActVar p x.length m T t a)))
            st (2 * V + 6) fun b hb => by
              rw [List.mem_range] at hb
              exact emits_weaken (emits_neg (emits_conj (hact b (by omega)) (hact a ha))) (by omega))
        simp only [List.length_map, List.length_range] at hinner
        exact emits_weaken hinner (by nlinarith))
  simp only [List.length_map, List.length_range] at houter
  simpa [sbEmitActAtMostOne, encActAtMostOneWord] using
    emits_weaken houter (by dsimp only [V]; omega)

private def sbEmitStateAtMostOne (p : Program) (nextT : Bool) : StackBlock 16 1 :=
  let c0 := sbEmitIff (sbEmitOffsetVar (pVarCfg p nextT 0 .none))
    (sbEmitOffsetVar (qVarCfg nextT 0 .none))
  let body := sbEmitConj
    (sbEmitIff (sbEmitOffsetVar (pVarCfg p nextT 1 .idx))
      (sbEmitDisj (sbEmitOffsetVar (pVarCfg p nextT 0 .idx))
        (sbEmitOffsetVar (qVarCfg nextT 1 .idx))))
    (sbEmitNeg (sbEmitConj (sbEmitOffsetVar (pVarCfg p nextT 0 .idx))
      (sbEmitOffsetVar (qVarCfg nextT 1 .idx))))
  sbEmitConj c0 (sbWrapAndConst p.length 0 body)

private theorem emits_stateAtMostOne (p : Program) (x : Word) (m T t : Nat) (ht : t < T)
    (st : SBState 16) (env : TabSliceEnv p x m T t st) :
    Emits (sbEmitStateAtMostOne p true) st (encStateAtMostOneWord p x.length m T (t + 1))
      (100 * bmTabQ p * (8 * bmTabN p x.length m T + 100) +
        10 * bmTabN p x.length m T + 500) := by
  let V := 8 * bmTabN p x.length m T + 60
  have hsbd := sliceBase_add_frame_le p x m T (t + 1) (by omega)
  have hpv : ∀ (s : SBState 16) (q offQ : Nat), s rScr = [] →
      s rF = List.replicate (bmTabFrame p x.length m T) true →
      s rBase = List.replicate (sliceBase m (bmTabFrame p x.length m T) t) true →
      q < bmTabQ p → offQ ≤ q →
      s rIdx = List.replicate offQ true →
      Emits (sbEmitOffsetVar (pVarCfg p true (q - offQ) (if offQ = 0 then .none else .idx)))
        s (encPVar p x.length m T (t + 1) q) V := by
    intro s q offQ hscr' hf' hbase' hq hle hix'
    have h := emits_offsetVar (pVarCfg p true (q - offQ) (if offQ = 0 then .none else .idx))
      (by dsimp [pVarCfg]; decide) s hscr'
    have hval : offsetVal s (pVarCfg p true (q - offQ) (if offQ = 0 then .none else .idx)) =
        sliceBase m (bmTabFrame p x.length m T) (t + 1) + bmTabQ p + q := by
      rw [sliceBase_succ]
      rcases offQ with _ | ok <;>
        simp [offsetVal, pVarCfg, idxModeVal, hbase', hf', hix'] <;> omega
    have hleN : offsetVal s (pVarCfg p true (q - offQ) (if offQ = 0 then .none else .idx)) ≤
        bmTabN p x.length m T := by
      rw [hval]; dsimp only [bmTabFrame] at hsbd ⊢; omega
    simpa [encPVar, hval, Nat.add_assoc] using emits_weaken h (by dsimp only [V]; omega)
  have hQ1 : 0 < bmTabQ p := by dsimp [bmTabQ]; omega
  have hqp0 : Emits (sbEmitOffsetVar (pVarCfg p true 0 .none)) st
      (encPVar p x.length m T (t + 1) 0) V :=
    hpv st 0 0 env.hscr env.hf env.hbase hQ1 (Nat.zero_le _) env.hidx
  have hqq0 : Emits (sbEmitOffsetVar (qVarCfg true 0 .none)) st
      (encQVar p x.length m T (t + 1) 0) V := by
    have h := emits_offsetVar (qVarCfg true 0 .none) (by dsimp [qVarCfg]; decide) st env.hscr
    have hval : offsetVal st (qVarCfg true 0 .none) =
        sliceBase m (bmTabFrame p x.length m T) (t + 1) + 0 := by
      rw [sliceBase_succ]; simp [offsetVal, qVarCfg, idxModeVal, env.hbase, env.hf]
    have hleN : offsetVal st (qVarCfg true 0 .none) ≤ bmTabN p x.length m T := by
      rw [hval]; dsimp only [bmTabFrame] at hsbd ⊢; omega
    simpa [encQVar, hval, Nat.add_assoc] using emits_weaken h (by dsimp only [V]; omega)
  have hc0 := emits_iff hqp0 hqq0
  let body := sbEmitConj
    (sbEmitIff (sbEmitOffsetVar (pVarCfg p true 1 .idx))
      (sbEmitDisj (sbEmitOffsetVar (pVarCfg p true 0 .idx))
        (sbEmitOffsetVar (qVarCfg true 1 .idx))))
    (sbEmitNeg (sbEmitConj (sbEmitOffsetVar (pVarCfg p true 0 .idx))
      (sbEmitOffsetVar (qVarCfg true 1 .idx))))
  have hcStep := emits_wrapAndConst p.length 0 body
    (fun q => SATCertificate.encConjBody
      (SATCertificate.encIffBody (encPVar p x.length m T (t + 1) (q + 1))
        (encDisjWord (encPVar p x.length m T (t + 1) q)
          (encQVar p x.length m T (t + 1) (q + 1))))
      (SATCertificate.encNegBody (SATCertificate.encConjBody
        (encPVar p x.length m T (t + 1) q) (encQVar p x.length m T (t + 1) (q + 1)))))
    (8 * V + 80) st env.hdown env.hidx fun q rem st' hsum _ hq _ hix' hoth => by
      have hscr' : st' rScr = [] := by rw [hoth rScr (by decide) (by decide) (by decide), env.hscr]
      have hf' : st' rF = List.replicate (bmTabFrame p x.length m T) true := by
        rw [hoth rF (by decide) (by decide) (by decide), env.hf]
      have hbase' : st' rBase = List.replicate (sliceBase m (bmTabFrame p x.length m T) t) true := by
        rw [hoth rBase (by decide) (by decide) (by decide), env.hbase]
      have hq1_lt : q + 1 < bmTabQ p := by dsimp [bmTabQ] at hq ⊢; omega
      have hq0_lt : q < bmTabQ p := by omega
      have hpa : Emits (sbEmitOffsetVar (pVarCfg p true 1 .idx)) st'
          (encPVar p x.length m T (t + 1) (q + 1)) V := by
        have h := emits_offsetVar (pVarCfg p true 1 .idx) (by dsimp [pVarCfg]; decide) st' hscr'
        have hval : offsetVal st' (pVarCfg p true 1 .idx) =
            sliceBase m (bmTabFrame p x.length m T) (t + 1) + bmTabQ p + (q + 1) := by
          rw [sliceBase_succ]; simp [offsetVal, pVarCfg, idxModeVal, hbase', hf', hix']; omega
        have hleN : offsetVal st' (pVarCfg p true 1 .idx) ≤ bmTabN p x.length m T := by
          rw [hval]; dsimp only [bmTabFrame] at hsbd ⊢; omega
        simpa [encPVar, hval, Nat.add_assoc] using emits_weaken h (by dsimp only [V]; omega)
      have hpb : Emits (sbEmitOffsetVar (pVarCfg p true 0 .idx)) st'
          (encPVar p x.length m T (t + 1) q) V := by
        have h := emits_offsetVar (pVarCfg p true 0 .idx) (by dsimp [pVarCfg]; decide) st' hscr'
        have hval : offsetVal st' (pVarCfg p true 0 .idx) =
            sliceBase m (bmTabFrame p x.length m T) (t + 1) + bmTabQ p + q := by
          rw [sliceBase_succ]; simp [offsetVal, pVarCfg, idxModeVal, hbase', hf', hix']
        have hleN : offsetVal st' (pVarCfg p true 0 .idx) ≤ bmTabN p x.length m T := by
          rw [hval]; dsimp only [bmTabFrame] at hsbd ⊢; omega
        simpa [encPVar, hval, Nat.add_assoc] using emits_weaken h (by dsimp only [V]; omega)
      have hqa : Emits (sbEmitOffsetVar (qVarCfg true 1 .idx)) st'
          (encQVar p x.length m T (t + 1) (q + 1)) V := by
        have h := emits_offsetVar (qVarCfg true 1 .idx) (by dsimp [qVarCfg]; decide) st' hscr'
        have hval : offsetVal st' (qVarCfg true 1 .idx) =
            sliceBase m (bmTabFrame p x.length m T) (t + 1) + (q + 1) := by
          rw [sliceBase_succ]; simp [offsetVal, qVarCfg, idxModeVal, hbase', hf', hix']; omega
        have hleN : offsetVal st' (qVarCfg true 1 .idx) ≤ bmTabN p x.length m T := by
          rw [hval]; dsimp only [bmTabFrame] at hsbd ⊢; omega
        simpa [encQVar, hval, Nat.add_assoc] using emits_weaken h (by dsimp only [V]; omega)
      exact emits_weaken (emits_conj (emits_iff hpa (emits_disj hpb hqa))
        (emits_neg (emits_conj hpb hqa))) (by omega)
  simp only [Nat.zero_add] at hcStep
  have hQ : p.length ≤ bmTabQ p := by dsimp [bmTabQ]; omega
  have hmul : p.length * (8 * V + 80 + 6) ≤ bmTabQ p * (8 * bmTabN p x.length m T + 100) * 10 := by
    have h1 : 8 * V + 86 ≤ 10 * (8 * bmTabN p x.length m T + 100) := by dsimp only [V]; omega
    calc p.length * (8 * V + 80 + 6)
        ≤ bmTabQ p * (10 * (8 * bmTabN p x.length m T + 100)) := Nat.mul_le_mul hQ h1
      _ = bmTabQ p * (8 * bmTabN p x.length m T + 100) * 10 := by ring
  have hplenN : p.length ≤ bmTabN p x.length m T := by
    have h1 : bmTabQ p ≤ bmTabFrame p x.length m T := by dsimp [bmTabFrame]; omega
    have h2 : bmTabFrame p x.length m T ≤ bmTabN p x.length m T := by
      dsimp only [bmTabN]; rw [Nat.succ_mul]; omega
    omega
  have hN1 : bmTabN p x.length m T ≤ bmTabQ p * (8 * bmTabN p x.length m T + 100) := by
    have hQ1' : 1 ≤ bmTabQ p := by dsimp [bmTabQ]; omega
    calc bmTabN p x.length m T
        = 1 * bmTabN p x.length m T := (Nat.one_mul _).symm
      _ ≤ bmTabQ p * (8 * bmTabN p x.length m T + 100) := Nat.mul_le_mul hQ1' (by omega)
  have hqj : 100 * (bmTabQ p * (8 * bmTabN p x.length m T + 100)) =
      100 * bmTabQ p * (8 * bmTabN p x.length m T + 100) := by ring
  exact emits_weaken (emits_conj hc0 hcStep) (by dsimp only [V] at hmul hN1 hqj ⊢; omega)

/-! #### Step-Transition, Tape, and Slice Emitters -/

private def tabTransRowWord (p : Program) (q : Nat) : Word :=
  (List.range 3).flatMap fun s =>
    let qo := SATCertificate.classifyTrans p q (bmSymOfIdx s)
    SATCertificate.unary qo.1 ++ SATCertificate.unary qo.2

private def tabTransTailWord (p : Program) (q0 : Nat) : Word :=
  (List.range (bmTabQ p - q0)).flatMap fun d => tabTransRowWord p (q0 + d)

/-- Bit-packed transition-table word encoding all `(q, sym)` instructions of `p`. -/
def tabTransWord (p : Program) : Word :=
  tabTransTailWord p 0

private theorem tabTransTailWord_split (p : Program) {q0 : Nat} (hq : q0 < bmTabQ p) :
    tabTransTailWord p q0 = tabTransRowWord p q0 ++ tabTransTailWord p (q0 + 1) := by
  have hk : bmTabQ p - q0 = (bmTabQ p - (q0 + 1)) + 1 := by omega
  dsimp only [tabTransTailWord]
  rw [hk, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
  simp only [Nat.add_zero]
  congr 1
  congr 1
  funext k
  simp only [Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm k 1]

private def sbEmitTransOneSym (p : Program) (s : Nat) : StackBlock 16 1 :=
  let imp := sbEmitImp
    (sbEmitConj (sbEmitOffsetVar (qVarCfg false 0 .idx)) (sbEmitOffsetVar (hsymVarCfg p s)))
    (sbEmitConj (sbEmitOffsetVar (qVarCfg true 0 .aux)) (sbEmitOffsetVar (actVarCfg p 0 .sbit)))
  sbSeq1 (sbSeq2 (sbParseUnary 16 rTbl rAux rScr) (sbRet 0) .nop)
    (sbSeq1 (sbSeq2 (sbParseUnary 16 rTbl rSBit rScr) (sbRet 0) .nop)
      (sbSeq1 imp (sbSeq1 (sbClear 16 rAux) (sbClear 16 rSBit))))

private theorem sb_emitTransOneSym (p : Program) (x : Word) (m T t q s : Nat) (ht : t < T)
    (hq : q < bmTabQ p) (hs : s < 3) (rest acc : Word) (st : SBState 16)
    (hscr : st rScr = []) (haux : st rAux = []) (hsbit : st rSBit = [])
    (hf : st rF = List.replicate (bmTabFrame p x.length m T) true)
    (hw : st rW = List.replicate (bmTabW x.length m T) true)
    (hbase : st rBase = List.replicate (sliceBase m (bmTabFrame p x.length m T) t) true)
    (hix : st rIdx = List.replicate q true)
    (htbl : st rTbl = SATCertificate.unary (SATCertificate.classifyTrans p q (bmSymOfIdx s)).1 ++
      SATCertificate.unary (SATCertificate.classifyTrans p q (bmSymOfIdx s)).2 ++ rest)
    (hacc : st rAcc = acc) :
    let qo := SATCertificate.classifyTrans p q (bmSymOfIdx s)
    let w := encImpWord
      (SATCertificate.encConjBody (encQVar p x.length m T t q) (encHsymVar p x.length m T t s))
      (SATCertificate.encConjBody (encQVar p x.length m T (t + 1) qo.1)
        (encActVar p x.length m T t qo.2))
    SB (sbEmitTransOneSym p s) st 0 (sbUpd (sbUpd st rTbl rest) rAcc (w.reverse ++ acc))
      (40 * bmTabN p x.length m T + 400) := by
  let qo := SATCertificate.classifyTrans p q (bmSymOfIdx s)
  have hqb := classifyTrans_bounds' p q (bmSymOfIdx s) hq
  have hqb1 : qo.1 < bmTabQ p := hqb.1
  have hqb2 : qo.2 < 6 := hqb.2
  have hbd_t := sliceBase_add_frame_le p x m T t (by omega)
  have hbd_t1 := sliceBase_add_frame_le p x m T (t + 1) ht
  have htbl' : st rTbl = SATCertificate.unary qo.1 ++ (SATCertificate.unary qo.2 ++ rest) := by
    simpa [qo, List.append_assoc] using htbl
  have eP1 := sb_parseUnary_some (by decide : rTbl ≠ rAux) (by decide : rTbl ≠ rScr)
    (by decide : rAux ≠ rScr) st htbl' hscr
  let s1 := sbUpd (sbUpd st rTbl (SATCertificate.unary qo.2 ++ rest)) rAux
    (List.replicate qo.1 true ++ st rAux)
  have hs1_tbl : s1 rTbl = SATCertificate.unary qo.2 ++ rest := by
    dsimp only [s1]; rw [sbUpd_ne _ (by decide), sbUpd_self]
  have hs1_scr : s1 rScr = [] := by
    dsimp only [s1]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), hscr]
  have eP2 := sb_parseUnary_some (by decide : rTbl ≠ rSBit) (by decide : rTbl ≠ rScr)
    (by decide : rSBit ≠ rScr) s1 hs1_tbl hs1_scr
  let s2 := sbUpd (sbUpd s1 rTbl rest) rSBit (List.replicate qo.2 true ++ s1 rSBit)
  have hs2_scr : s2 rScr = [] := by
    dsimp only [s2, s1]
    rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_ne _ (by decide),
      sbUpd_ne _ (by decide), hscr]
  have hs2_base : s2 rBase = List.replicate (sliceBase m (bmTabFrame p x.length m T) t) true := by
    dsimp only [s2, s1]
    rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_ne _ (by decide),
      sbUpd_ne _ (by decide), hbase]
  have hs2_f : s2 rF = List.replicate (bmTabFrame p x.length m T) true := by
    dsimp only [s2, s1]
    rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_ne _ (by decide),
      sbUpd_ne _ (by decide), hf]
  have hs2_w : s2 rW = List.replicate (bmTabW x.length m T) true := by
    dsimp only [s2, s1]
    rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_ne _ (by decide),
      sbUpd_ne _ (by decide), hw]
  have hs2_ix : s2 rIdx = List.replicate q true := by
    dsimp only [s2, s1]
    rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_ne _ (by decide),
      sbUpd_ne _ (by decide), hix]
  have hs2_aux : s2 rAux = List.replicate qo.1 true := by
    dsimp only [s2, s1]
    rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_self, haux, List.append_nil]
  have hs2_sbit : s2 rSBit = List.replicate qo.2 true := by
    dsimp only [s2, s1]
    rw [sbUpd_self, sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), hsbit, List.append_nil]
  have hs2_acc : s2 rAcc = acc := by
    dsimp only [s2, s1]
    rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_ne _ (by decide),
      sbUpd_ne _ (by decide), hacc]
  let V := 8 * bmTabN p x.length m T + 60
  have hqf : bmTabQ p ≤ bmTabFrame p x.length m T := by dsimp only [bmTabFrame]; omega
  have h3w : 2 * bmTabQ p + 3 * bmTabW x.length m T + 9 ≤ bmTabFrame p x.length m T := by
    dsimp only [bmTabFrame]; omega
  have hqv0 : Emits (sbEmitOffsetVar (qVarCfg false 0 .idx)) s2 (encQVar p x.length m T t q) V := by
    have h := emits_offsetVar (qVarCfg false 0 .idx) (by dsimp [qVarCfg]; decide) s2 hs2_scr
    have hval : offsetVal s2 (qVarCfg false 0 .idx) =
        sliceBase m (bmTabFrame p x.length m T) t + q := by
      simp [offsetVal, qVarCfg, idxModeVal, hs2_base, hs2_ix]
    have hle : offsetVal s2 (qVarCfg false 0 .idx) ≤ bmTabN p x.length m T := by
      rw [hval]; omega
    simpa [encQVar, hval, Nat.add_assoc] using emits_weaken h (by dsimp only [V]; omega)
  have hhs0 : Emits (sbEmitOffsetVar (hsymVarCfg p s)) s2 (encHsymVar p x.length m T t s) V := by
    have h := emits_offsetVar (hsymVarCfg p s) (by dsimp [hsymVarCfg]; decide) s2 hs2_scr
    have hval : offsetVal s2 (hsymVarCfg p s) =
        sliceBase m (bmTabFrame p x.length m T) t + 2 * bmTabQ p + 3 * bmTabW x.length m T + s := by
      simp [offsetVal, hsymVarCfg, idxModeVal, hs2_base, hs2_w]; omega
    have hle : offsetVal s2 (hsymVarCfg p s) ≤ bmTabN p x.length m T := by
      rw [hval]; omega
    simpa [encHsymVar, hval, Nat.add_assoc] using emits_weaken h (by dsimp only [V]; omega)
  have hqv1 : Emits (sbEmitOffsetVar (qVarCfg true 0 .aux)) s2
      (encQVar p x.length m T (t + 1) qo.1) V := by
    have h := emits_offsetVar (qVarCfg true 0 .aux) (by dsimp [qVarCfg]; decide) s2 hs2_scr
    have hval : offsetVal s2 (qVarCfg true 0 .aux) =
        sliceBase m (bmTabFrame p x.length m T) (t + 1) + qo.1 := by
      rw [sliceBase_succ]; simp [offsetVal, qVarCfg, idxModeVal, hs2_base, hs2_f, hs2_aux]
    rw [hval] at h
    have hle : sliceBase m (bmTabFrame p x.length m T) (t + 1) + qo.1 ≤ bmTabN p x.length m T := by omega
    simpa [encQVar, hval, Nat.add_assoc] using emits_weaken h (by dsimp only [V]; omega)
  have hact0 : Emits (sbEmitOffsetVar (actVarCfg p 0 .sbit)) s2
      (encActVar p x.length m T t qo.2) V := by
    have h := emits_offsetVar (actVarCfg p 0 .sbit) (by dsimp [actVarCfg]; decide) s2 hs2_scr
    have hval : offsetVal s2 (actVarCfg p 0 .sbit) =
        sliceBase m (bmTabFrame p x.length m T) t + 2 * bmTabQ p +
          3 * bmTabW x.length m T + 3 + qo.2 := by
      simp [offsetVal, actVarCfg, idxModeVal, hs2_base, hs2_w, hs2_sbit]; omega
    rw [hval] at h
    have hle : sliceBase m (bmTabFrame p x.length m T) t + 2 * bmTabQ p +
        3 * bmTabW x.length m T + 3 + qo.2 ≤ bmTabN p x.length m T := by omega
    simpa [encActVar, hval, Nat.add_assoc] using emits_weaken h (by dsimp only [V]; omega)
  have himp := emits_run (emits_imp (emits_conj hqv0 hhs0) (emits_conj hqv1 hact0))
  rw [hs2_acc] at himp
  let w := encImpWord
    (SATCertificate.encConjBody (encQVar p x.length m T t q) (encHsymVar p x.length m T t s))
    (SATCertificate.encConjBody (encQVar p x.length m T (t + 1) qo.1)
      (encActVar p x.length m T t qo.2))
  let s3 := sbUpd s2 rAcc (w.reverse ++ acc)
  have eCA := sb_clear rAux s3
  have hs3_aux : (s3 rAux).length = qo.1 := by
    dsimp only [s3]; rw [sbUpd_ne _ (by decide), hs2_aux, List.length_replicate]
  rw [hs3_aux] at eCA
  let s4 := sbUpd s3 rAux []
  have eCS := sb_clear rSBit s4
  have hs4_sbit : (s4 rSBit).length = qo.2 := by
    dsimp only [s4, s3]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), hs2_sbit, List.length_replicate]
  rw [hs4_sbit] at eCS
  have heq_fin : sbUpd s4 rSBit [] = sbUpd (sbUpd st rTbl rest) rAcc (w.reverse ++ acc) := by
    funext i; dsimp only [s4, s3, s2, s1, sbUpd]
    by_cases ha : i = rAcc
    · subst ha; simp [(by decide : rAcc ≠ rSBit), (by decide : rAcc ≠ rAux)]
    · by_cases hsbi : i = rSBit
      · subst hsbi; simp [(by decide : rSBit ≠ rAcc), (by decide : rSBit ≠ rTbl), hsbit]
      · by_cases hax : i = rAux
        · subst hax; simp [(by decide : rAux ≠ rAcc), (by decide : rAux ≠ rSBit), (by decide : rAux ≠ rTbl), haux]
        · by_cases htb : i = rTbl
          · subst htb; simp [ha, hsbi, hax]
          · simp [ha, hsbi, hax, htb]
  rw [heq_fin] at eCS
  have hq1_le : qo.1 ≤ bmTabN p x.length m T := by
    have h1 : 1 * bmTabFrame p x.length m T ≤ (T + 1) * bmTabFrame p x.length m T :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.one_mul] at h1
    have h2 : bmTabFrame p x.length m T ≤ bmTabN p x.length m T := by
      dsimp only [bmTabN]; exact le_trans h1 (Nat.le_add_left _ _)
    omega
  have h1 := sb_seq2_0 (B₁ := .nop) eP1 (sb_ret (0 : Fin 1) _)
  have h2 := sb_seq2_0 (B₁ := .nop) eP2 (sb_ret (0 : Fin 1) _)
  have hseq := sb_seq1 h1 (sb_seq1 h2 (sb_seq1 himp (sb_seq1 eCA eCS)))
  exact sb_weaken hseq (by dsimp only [V]; omega)

private def sbEmitTransOneQ (p : Program) : StackBlock 16 1 :=
  sbSeq1 (sbEmitConst [true, false])
    (sbSeq1 (sbEmitTransOneSym p 0)
      (sbSeq1 (sbEmitConst [true, false])
        (sbSeq1 (sbEmitTransOneSym p 1)
          (sbSeq1 (sbEmitConst [true, false])
            (sbSeq1 (sbEmitTransOneSym p 2) (sbEmitConst [false, true, false, false]))))))

private theorem sb_emitTransOneQ (p : Program) (x : Word) (m T t q : Nat) (ht : t < T)
    (hq : q < bmTabQ p) (rest acc : Word) (st : SBState 16)
    (hscr : st rScr = []) (haux : st rAux = []) (hsbit : st rSBit = [])
    (hf : st rF = List.replicate (bmTabFrame p x.length m T) true)
    (hw : st rW = List.replicate (bmTabW x.length m T) true)
    (hbase : st rBase = List.replicate (sliceBase m (bmTabFrame p x.length m T) t) true)
    (hix : st rIdx = List.replicate q true)
    (htbl : st rTbl = tabTransRowWord p q ++ rest) (hacc : st rAcc = acc) :
    let wQ := encAndListWord ((List.range 3).map fun s =>
      let qo := SATCertificate.classifyTrans p q (bmSymOfIdx s)
      encImpWord
        (SATCertificate.encConjBody (encQVar p x.length m T t q) (encHsymVar p x.length m T t s))
        (SATCertificate.encConjBody (encQVar p x.length m T (t + 1) qo.1)
          (encActVar p x.length m T t qo.2)))
    SB (sbEmitTransOneQ p) st 0 (sbUpd (sbUpd st rTbl rest) rAcc (wQ.reverse ++ acc))
      (130 * bmTabN p x.length m T + 1300) := by
  have hr3 : List.range 3 = [0, 1, 2] := by decide
  have hrow : tabTransRowWord p q =
      (SATCertificate.unary (SATCertificate.classifyTrans p q (bmSymOfIdx 0)).1 ++
        SATCertificate.unary (SATCertificate.classifyTrans p q (bmSymOfIdx 0)).2) ++
      ((SATCertificate.unary (SATCertificate.classifyTrans p q (bmSymOfIdx 1)).1 ++
        SATCertificate.unary (SATCertificate.classifyTrans p q (bmSymOfIdx 1)).2) ++
       (SATCertificate.unary (SATCertificate.classifyTrans p q (bmSymOfIdx 2)).1 ++
        SATCertificate.unary (SATCertificate.classifyTrans p q (bmSymOfIdx 2)).2)) := by
    simp [tabTransRowWord, hr3, List.append_assoc]
  rw [hrow, List.append_assoc] at htbl
  let r1 := (SATCertificate.unary (SATCertificate.classifyTrans p q (bmSymOfIdx 1)).1 ++
      SATCertificate.unary (SATCertificate.classifyTrans p q (bmSymOfIdx 1)).2) ++
    (SATCertificate.unary (SATCertificate.classifyTrans p q (bmSymOfIdx 2)).1 ++
      SATCertificate.unary (SATCertificate.classifyTrans p q (bmSymOfIdx 2)).2 ++ rest)
  let r2 := SATCertificate.unary (SATCertificate.classifyTrans p q (bmSymOfIdx 2)).1 ++
    SATCertificate.unary (SATCertificate.classifyTrans p q (bmSymOfIdx 2)).2 ++ rest
  have ec0_raw := emits_const [true, false] st (st rAcc)
  rw [sbUpd_eq_self] at ec0_raw
  have ec0 : SB (sbEmitConst [true, false]) st 0 (sbUpd st rAcc ([true, false].reverse ++ acc))
      ([true, false].length + 1) := by simpa [hacc] using ec0_raw
  let s0a := sbUpd st rAcc ([true, false].reverse ++ acc)
  have htbl0 : s0a rTbl =
      SATCertificate.unary (SATCertificate.classifyTrans p q (bmSymOfIdx 0)).1 ++
        SATCertificate.unary (SATCertificate.classifyTrans p q (bmSymOfIdx 0)).2 ++ r1 := by
    dsimp only [s0a]; rw [sbUpd_ne _ (by decide), htbl]; simp [r1, List.append_assoc]
  have e0 := sb_emitTransOneSym p x m T t q 0 ht hq (by decide) r1 ([true, false].reverse ++ acc)
    s0a (by dsimp only [s0a]; rw [sbUpd_ne _ (by decide), hscr])
    (by dsimp only [s0a]; rw [sbUpd_ne _ (by decide), haux])
    (by dsimp only [s0a]; rw [sbUpd_ne _ (by decide), hsbit])
    (by dsimp only [s0a]; rw [sbUpd_ne _ (by decide), hf])
    (by dsimp only [s0a]; rw [sbUpd_ne _ (by decide), hw])
    (by dsimp only [s0a]; rw [sbUpd_ne _ (by decide), hbase])
    (by dsimp only [s0a]; rw [sbUpd_ne _ (by decide), hix])
    htbl0 (sbUpd_self _ _ _)
  let c0 := encImpWord
    (SATCertificate.encConjBody (encQVar p x.length m T t q) (encHsymVar p x.length m T t 0))
    (SATCertificate.encConjBody
      (encQVar p x.length m T (t + 1) (SATCertificate.classifyTrans p q (bmSymOfIdx 0)).1)
      (encActVar p x.length m T t (SATCertificate.classifyTrans p q (bmSymOfIdx 0)).2))
  have e0' : SB (sbEmitTransOneSym p 0) s0a 0
      (sbUpd (sbUpd s0a rTbl r1) rAcc (c0.reverse ++ ([true, false].reverse ++ acc)))
      (40 * bmTabN p x.length m T + 400) := e0
  rw [rev_concat_acc] at e0'
  have hs1_eq : sbUpd (sbUpd s0a rTbl r1) rAcc (([true, false] ++ c0).reverse ++ acc) =
      sbUpd (sbUpd st rTbl r1) rAcc (([true, false] ++ c0).reverse ++ acc) := by
    funext i; dsimp only [s0a, sbUpd]
    by_cases ha : i = rAcc
    · subst ha; simp
    · by_cases htb : i = rTbl
      · subst htb; simp [(by decide : rTbl ≠ rAcc)]
      · simp [ha, htb]
  rw [hs1_eq] at e0'
  let s1d := sbUpd (sbUpd st rTbl r1) rAcc (([true, false] ++ c0).reverse ++ acc)
  have ec1 := emits_const [true, false] (sbUpd st rTbl r1) (([true, false] ++ c0).reverse ++ acc)
  rw [rev_concat_acc] at ec1
  let acc1 := (([true, false] ++ c0) ++ [true, false]).reverse ++ acc
  let s1a := sbUpd (sbUpd st rTbl r1) rAcc acc1
  have htbl1 : s1a rTbl =
      SATCertificate.unary (SATCertificate.classifyTrans p q (bmSymOfIdx 1)).1 ++
        SATCertificate.unary (SATCertificate.classifyTrans p q (bmSymOfIdx 1)).2 ++ r2 := by
    dsimp only [s1a]; rw [sbUpd_ne _ (by decide), sbUpd_self]
  have e1 := sb_emitTransOneSym p x m T t q 1 ht hq (by decide) r2 acc1 s1a
    (by dsimp only [s1a]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), hscr])
    (by dsimp only [s1a]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), haux])
    (by dsimp only [s1a]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), hsbit])
    (by dsimp only [s1a]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), hf])
    (by dsimp only [s1a]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), hw])
    (by dsimp only [s1a]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), hbase])
    (by dsimp only [s1a]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), hix])
    htbl1 (sbUpd_self _ _ _)
  let c1 := encImpWord
    (SATCertificate.encConjBody (encQVar p x.length m T t q) (encHsymVar p x.length m T t 1))
    (SATCertificate.encConjBody
      (encQVar p x.length m T (t + 1) (SATCertificate.classifyTrans p q (bmSymOfIdx 1)).1)
      (encActVar p x.length m T t (SATCertificate.classifyTrans p q (bmSymOfIdx 1)).2))
  have e1' : SB (sbEmitTransOneSym p 1) s1a 0
      (sbUpd (sbUpd s1a rTbl r2) rAcc (c1.reverse ++ acc1))
      (40 * bmTabN p x.length m T + 400) := e1
  have hs1a_eq : sbUpd (sbUpd s1a rTbl r2) rAcc (c1.reverse ++ acc1) =
      sbUpd (sbUpd st rTbl r2) rAcc ((([true, false] ++ c0) ++ [true, false] ++ c1).reverse ++ acc) := by
    dsimp only [acc1]; rw [rev_concat_acc]
    funext i; dsimp only [s1a, sbUpd]
    by_cases ha : i = rAcc
    · subst ha; simp [List.append_assoc]
    · by_cases htb : i = rTbl
      · subst htb; simp [(by decide : rTbl ≠ rAcc)]
      · simp [ha, htb]
  rw [hs1a_eq] at e1'
  let acc2p := (([true, false] ++ c0) ++ [true, false] ++ c1).reverse ++ acc
  have ec2 := emits_const [true, false] (sbUpd st rTbl r2) acc2p
  rw [rev_concat_acc] at ec2
  let acc2 := ((([true, false] ++ c0) ++ [true, false] ++ c1) ++ [true, false]).reverse ++ acc
  let s2a := sbUpd (sbUpd st rTbl r2) rAcc acc2
  have htbl2 : s2a rTbl =
      SATCertificate.unary (SATCertificate.classifyTrans p q (bmSymOfIdx 2)).1 ++
        SATCertificate.unary (SATCertificate.classifyTrans p q (bmSymOfIdx 2)).2 ++ rest := by
    dsimp only [s2a]; rw [sbUpd_ne _ (by decide), sbUpd_self]
  have e2 := sb_emitTransOneSym p x m T t q 2 ht hq (by decide) rest acc2 s2a
    (by dsimp only [s2a]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), hscr])
    (by dsimp only [s2a]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), haux])
    (by dsimp only [s2a]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), hsbit])
    (by dsimp only [s2a]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), hf])
    (by dsimp only [s2a]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), hw])
    (by dsimp only [s2a]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), hbase])
    (by dsimp only [s2a]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), hix])
    htbl2 (sbUpd_self _ _ _)
  let c2 := encImpWord
    (SATCertificate.encConjBody (encQVar p x.length m T t q) (encHsymVar p x.length m T t 2))
    (SATCertificate.encConjBody
      (encQVar p x.length m T (t + 1) (SATCertificate.classifyTrans p q (bmSymOfIdx 2)).1)
      (encActVar p x.length m T t (SATCertificate.classifyTrans p q (bmSymOfIdx 2)).2))
  have e2' : SB (sbEmitTransOneSym p 2) s2a 0
      (sbUpd (sbUpd s2a rTbl rest) rAcc (c2.reverse ++ acc2))
      (40 * bmTabN p x.length m T + 400) := e2
  let wPre := (([true, false] ++ c0) ++ [true, false] ++ c1) ++ [true, false] ++ c2
  have hs2a_eq : sbUpd (sbUpd s2a rTbl rest) rAcc (c2.reverse ++ acc2) =
      sbUpd (sbUpd st rTbl rest) rAcc (wPre.reverse ++ acc) := by
    dsimp only [acc2]; rw [rev_concat_acc]
    funext i; dsimp only [s2a, sbUpd]
    by_cases ha : i = rAcc
    · subst ha; simp [wPre, List.append_assoc]
    · by_cases htb : i = rTbl
      · subst htb; simp [(by decide : rTbl ≠ rAcc)]
      · simp [ha, htb]
  rw [hs2a_eq] at e2'
  have ed := emits_const [false, true, false, false] (sbUpd st rTbl rest) (wPre.reverse ++ acc)
  rw [rev_concat_acc] at ed
  have hwQ : wPre ++ [false, true, false, false] =
      encAndListWord ((List.range 3).map fun s =>
        let qo := SATCertificate.classifyTrans p q (bmSymOfIdx s)
        encImpWord
          (SATCertificate.encConjBody (encQVar p x.length m T t q) (encHsymVar p x.length m T t s))
          (SATCertificate.encConjBody (encQVar p x.length m T (t + 1) qo.1)
            (encActVar p x.length m T t qo.2))) := by
    simp [wPre, c0, c1, c2, hr3, encAndListWord, List.append_assoc]
  rw [hwQ] at ed
  exact sb_weaken
    (sb_seq1 ec0 (sb_seq1 e0' (sb_seq1 ec1 (sb_seq1 e1' (sb_seq1 ec2 (sb_seq1 e2' ed))))))
    (by simp; omega)

private def sbEmitStepTrans (p : Program) : StackBlock 16 1 :=
  sbSeq1 (sbPushWord 16 rTbl (tabTransWord p))
    (sbSeq1 (sbPushWord 16 rDown (List.replicate (bmTabQ p) true))
      (sbSeq1
        (.loop (sbIfPop rDown (sbRet 0) (sbRet 0)
          (sbSeq1 (sbEmitConst [true, false])
            (sbSeq1 (sbEmitTransOneQ p) (sbSeq1 (.push rIdx true) (sbRet 1))))))
        (sbSeq1 (sbEmitConst [false, true, false, false]) (sbClear 16 rIdx))))

private theorem emits_stepTrans (p : Program) (x : Word) (m T t : Nat) (ht : t < T)
    (st : SBState 16) (env : TabSliceEnv p x m T t st) :
    Emits (sbEmitStepTrans p) st (encStepTransWord p x.length m T t)
      (tabTransWord p |>.length |> fun L =>
        L + 1 + (bmTabQ p + 1) + (bmTabQ p * (130 * bmTabN p x.length m T + 1310) + 2) +
          (2 * bmTabQ p + 10)) := by
  let f : Nat → Word := fun q =>
    encAndListWord ((List.range 3).map fun s =>
      let qo := SATCertificate.classifyTrans p q (bmSymOfIdx s)
      encImpWord
        (SATCertificate.encConjBody (encQVar p x.length m T t q) (encHsymVar p x.length m T t s))
        (SATCertificate.encConjBody (encQVar p x.length m T (t + 1) qo.1)
          (encActVar p x.length m T t qo.2)))
  let bd := 130 * bmTabN p x.length m T + 1300
  have hloop : ∀ (n off : Nat) (s0 : SBState 16), n + off = bmTabQ p →
      s0 rDown = List.replicate n true → s0 rIdx = List.replicate off true →
      s0 rTbl = tabTransTailWord p off →
      s0 rScr = [] → s0 rAux = [] → s0 rSBit = [] →
      s0 rF = List.replicate (bmTabFrame p x.length m T) true →
      s0 rW = List.replicate (bmTabW x.length m T) true →
      s0 rBase = List.replicate (sliceBase m (bmTabFrame p x.length m T) t) true →
      SB (.loop (sbIfPop rDown (sbRet 0) (sbRet 0)
          (sbSeq1 (sbEmitConst [true, false])
            (sbSeq1 (sbEmitTransOneQ p) (sbSeq1 (.push rIdx true) (sbRet 1)))))) s0 0
        (sbUpd (sbUpd (sbUpd (sbUpd s0 rTbl []) rDown []) rIdx (List.replicate (bmTabQ p) true))
          rAcc ((encAndPrefixWord ((List.range n).map (fun k => f (off + k)))).reverse ++ s0 rAcc))
        (n * (bd + 10) + 2) := by
    intro n
    induction n with
    | zero =>
        intro off s0 hsum hd hix htb _ _ _ _ _ _
        have htb0 : tabTransTailWord p off = [] := by
          dsimp only [tabTransTailWord]; rw [show bmTabQ p - off = 0 by omega]; rfl
        have heq : sbUpd (sbUpd (sbUpd (sbUpd s0 rTbl []) rDown []) rIdx (List.replicate (bmTabQ p) true))
            rAcc ((encAndPrefixWord ((List.range 0).map (fun k => f (off + k)))).reverse ++ s0 rAcc) = s0 := by
          funext i; dsimp only [sbUpd]
          by_cases ha : i = rAcc; · subst ha; simp [encAndPrefixWord]
          by_cases hii : i = rIdx; · subst hii; simp [(by decide : rIdx ≠ rAcc), hix, show off = bmTabQ p by omega]
          by_cases hdi : i = rDown; · subst hdi; simp [(by decide : rDown ≠ rAcc), (by decide : rDown ≠ rIdx), hd]
          by_cases hti : i = rTbl
          · subst hti; simp [(by decide : rTbl ≠ rAcc), (by decide : rTbl ≠ rIdx), (by decide : rTbl ≠ rDown),
            htb, htb0]
          simp [ha, hii, hdi, hti]
        rw [heq]
        exact sb_weaken (sb_loop_exit (sb_ifPop_empty hd (sb_ret (0 : Fin 2) s0))) (by simp)
    | succ n ih =>
        intro off s0 hsum hd hix htb hscr haux hsbit hf hw hbase
        let s1 := sbUpd s0 rDown (List.replicate n true)
        have ec := emits_const [true, false] s1 (s0 rAcc)
        have hs1_acc : s1 rAcc = s0 rAcc := sbUpd_ne _ (by decide) _
        rw [← hs1_acc, sbUpd_eq_self] at ec
        let s2 := sbUpd s1 rAcc ([true, false].reverse ++ s0 rAcc)
        have htbl' : s2 rTbl = tabTransRowWord p off ++ tabTransTailWord p (off + 1) := by
          dsimp only [s2, s1]
          rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), htb, tabTransTailWord_split p (by omega)]
        have eQ := sb_emitTransOneQ p x m T t off ht (by omega)
          (tabTransTailWord p (off + 1)) ([true, false].reverse ++ s0 rAcc) s2
          (by dsimp only [s2, s1]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), hscr])
          (by dsimp only [s2, s1]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), haux])
          (by dsimp only [s2, s1]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), hsbit])
          (by dsimp only [s2, s1]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), hf])
          (by dsimp only [s2, s1]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), hw])
          (by dsimp only [s2, s1]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), hbase])
          (by dsimp only [s2, s1]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), hix])
          htbl' (sbUpd_self _ _ _)
        have eQ' : SB (sbEmitTransOneQ p) s2 0
            (sbUpd (sbUpd s2 rTbl (tabTransTailWord p (off + 1))) rAcc
              ((f off).reverse ++ ([true, false].reverse ++ s0 rAcc)))
            (130 * bmTabN p x.length m T + 1300) := eQ
        rw [rev_concat_acc] at eQ'
        let s3 := sbUpd (sbUpd s2 rTbl (tabTransTailWord p (off + 1))) rAcc
          (([true, false] ++ f off).reverse ++ s0 rAcc)
        let s4 := sbUpd s3 rIdx (List.replicate (off + 1) true)
        have hp := sb_push rIdx true s3
        have hp_eq : sbUpd s3 rIdx (true :: s3 rIdx) = s4 := by
          dsimp only [s4, s3, s2, s1]
          rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_ne _ (by decide),
            sbUpd_ne _ (by decide), hix, List.replicate_succ]
        rw [hp_eq] at hp
        have hiter := sb_seq1 ec (sb_seq1 eQ' (sb_seq1 hp (sb_ret (1 : Fin 2) s4)))
        have hrec := ih (off + 1) s4 (by omega)
          (by dsimp only [s4, s3, s2, s1]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide),
            sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_self])
          (sbUpd_self _ _ _)
          (by dsimp only [s4, s3]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_self])
          (by dsimp only [s4, s3, s2, s1]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide),
            sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), hscr])
          (by dsimp only [s4, s3, s2, s1]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide),
            sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), haux])
          (by dsimp only [s4, s3, s2, s1]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide),
            sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), hsbit])
          (by dsimp only [s4, s3, s2, s1]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide),
            sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), hf])
          (by dsimp only [s4, s3, s2, s1]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide),
            sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), hw])
          (by dsimp only [s4, s3, s2, s1]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide),
            sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), hbase])
        have heq_fin : sbUpd (sbUpd (sbUpd (sbUpd s4 rTbl []) rDown []) rIdx (List.replicate (bmTabQ p) true)) rAcc
            ((encAndPrefixWord ((List.range n).map (fun k => f (off + 1 + k)))).reverse ++ s4 rAcc) =
            sbUpd (sbUpd (sbUpd (sbUpd s0 rTbl []) rDown []) rIdx (List.replicate (bmTabQ p) true)) rAcc
            ((encAndPrefixWord ((List.range (n + 1)).map (fun k => f (off + k)))).reverse ++ s0 rAcc) := by
          have hs4_acc : s4 rAcc = ([true, false] ++ f off).reverse ++ s0 rAcc := by
            dsimp only [s4, s3]; rw [sbUpd_ne _ (by decide), sbUpd_self]
          rw [hs4_acc, rev_concat_acc, range_map_shift f off n]
          simp only [encAndPrefixWord, List.append_assoc]
          funext i; dsimp only [s4, s3, s2, s1, sbUpd]
          by_cases ha : i = rAcc; · subst ha; simp
          by_cases hii : i = rIdx; · subst hii; simp [(by decide : rIdx ≠ rAcc)]
          by_cases hdi : i = rDown; · subst hdi; simp [(by decide : rDown ≠ rAcc), (by decide : rDown ≠ rIdx)]
          by_cases hti : i = rTbl; · subst hti; simp [(by decide : rTbl ≠ rAcc), (by decide : rTbl ≠ rIdx),
            (by decide : rTbl ≠ rDown)]
          simp [ha, hii, hdi, hti]
        rw [heq_fin] at hrec
        exact sb_weaken
          (sb_loop_step (sb_ifPop_true (by simpa [List.replicate_succ] using hd) hiter) hrec)
          (by simp only [Nat.succ_mul, List.length_cons, List.length_nil]; dsimp only [bd]; omega)
  intro acc
  let s0 := sbUpd st rAcc acc
  have eT := sb_pushWord rTbl (tabTransWord p) s0
  have hs0_tb : s0 rTbl = [] := by dsimp only [s0]; rw [sbUpd_ne _ (by decide), env.htbl]
  rw [hs0_tb, List.append_nil] at eT
  let s1 := sbUpd s0 rTbl (tabTransWord p)
  have eD := sb_pushWord rDown (List.replicate (bmTabQ p) true) s1
  have hs1_d : s1 rDown = [] := by dsimp only [s1, s0]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), env.hdown]
  rw [hs1_d, List.append_nil, List.length_replicate] at eD
  let s2 := sbUpd s1 rDown (List.replicate (bmTabQ p) true)
  have hl := hloop (bmTabQ p) 0 s2 (by omega) (sbUpd_self _ _ _)
    (by dsimp only [s2, s1, s0]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_ne _ (by decide),
      env.hidx]; rfl)
    (by dsimp only [s2, s1]; rw [sbUpd_ne _ (by decide), sbUpd_self]; rfl)
    (by dsimp only [s2, s1, s0]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_ne _ (by decide),
      env.hscr])
    (by dsimp only [s2, s1, s0]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_ne _ (by decide),
      env.haux])
    (by dsimp only [s2, s1, s0]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_ne _ (by decide),
      env.hsbit])
    (by dsimp only [s2, s1, s0]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), env.hf])
    (by dsimp only [s2, s1, s0]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), env.hw])
    (by dsimp only [s2, s1, s0]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_ne _ (by decide),
      env.hbase])
  have hs2_acc : s2 rAcc = acc := by
    dsimp only [s2, s1, s0]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_self]
  rw [hs2_acc] at hl
  have heq_in : sbUpd (sbUpd (sbUpd (sbUpd s2 rTbl []) rDown []) rIdx (List.replicate (bmTabQ p) true)) rAcc
      ((encAndPrefixWord ((List.range (bmTabQ p)).map (fun k => f (0 + k)))).reverse ++ acc) =
      sbUpd (sbUpd (sbUpd s0 rDown []) rIdx (List.replicate (bmTabQ p) true)) rAcc
        ((encAndPrefixWord ((List.range (bmTabQ p)).map f)).reverse ++ acc) := by
    simp only [Nat.zero_add]
    funext i; dsimp only [s2, s1, s0, sbUpd]
    by_cases ha : i = rAcc; · subst ha; simp
    by_cases hii : i = rIdx; · subst hii; simp [(by decide : rIdx ≠ rAcc)]
    by_cases hdi : i = rDown; · subst hdi; simp [(by decide : rDown ≠ rAcc), (by decide : rDown ≠ rIdx)]
    by_cases htb : i = rTbl; · subst htb; simp [(by decide : rTbl ≠ rAcc), (by decide : rTbl ≠ rIdx),
      (by decide : rTbl ≠ rDown), env.htbl]
    simp [ha, hii, hdi, htb]
  rw [heq_in] at hl
  have eFin := sb_andLoop_finish ((List.range (bmTabQ p)).map f) s0 (bmTabQ p) acc
    (by dsimp only [s0]; rw [sbUpd_ne _ (by decide), env.hdown])
    (by dsimp only [s0]; rw [sbUpd_ne _ (by decide), env.hidx])
  have heq_out : sbUpd s0 rAcc ((encAndListWord ((List.range (bmTabQ p)).map f)).reverse ++ acc) =
      sbUpd st rAcc ((encStepTransWord p x.length m T t).reverse ++ acc) := by
    simp [s0, sbUpd_override, encStepTransWord, f]
  rw [heq_out] at eFin
  have hbd_arith : bmTabQ p * (bd + 10) = bmTabQ p * (130 * bmTabN p x.length m T + 1310) := rfl
  exact sb_weaken (sb_seq1 eT (sb_seq1 eD (sb_seq1 hl eFin))) (by rw [hbd_arith]; simp; omega)

/-! #### Disjunction List Combinators, Tape Constraints, Step Slice & Accept Slice -/

private def sbEmitOrListConst : List (StackBlock 16 1) → StackBlock 16 1
  | [] => sbEmitConst [false, false]
  | B :: Bs => sbEmitDisj B (sbEmitOrListConst Bs)

private theorem emits_orListConst_aux :
    ∀ (Bs : List (StackBlock 16 1)) (ws : List Word) (st : SBState 16) (V : Nat),
      List.Forall₂ (fun B w => Emits B st w V) Bs ws →
      Emits (sbEmitOrListConst Bs) st (encOrListWord ws) (Bs.length * (V + 16) + 3)
  | [], [], st, _, .nil =>
      emits_weaken (emits_const [false, false] st) (by simp)
  | B :: Bs, w :: ws, st, V, .cons hB hBs => by
      have ih := emits_orListConst_aux Bs ws st V hBs
      simpa [sbEmitOrListConst, encOrListWord, Nat.succ_mul] using
        emits_weaken (emits_disj hB ih) (by omega)

private def sbIfElseNonEmpty (r : Fin 16) (BNil BCons : StackBlock 16 1) : StackBlock 16 1 :=
  sbIfPop r BNil (sbSeq1 (.push r false) BCons) (sbSeq1 (.push r true) BCons)

private theorem emits_ifElseNonEmpty_nil {r : Fin 16} (hrA : r ≠ rAcc)
    (BNil BCons : StackBlock 16 1) (st : SBState 16) (w : Word) (bd : Nat)
    (hr : st r = []) (h : Emits BNil st w bd) :
    Emits (sbIfElseNonEmpty r BNil BCons) st w (bd + 2) := by
  intro acc
  have hr' : (sbUpd st rAcc acc) r = [] := by rw [sbUpd_ne _ hrA, hr]
  exact sb_weaken (sb_ifPop_empty hr' (h acc)) (by omega)

private theorem emits_ifElseNonEmpty_cons {r : Fin 16} (hrA : r ≠ rAcc)
    (BNil BCons : StackBlock 16 1) (st : SBState 16) (b : Bool) (tl w : Word) (bd : Nat)
    (hr : st r = b :: tl) (h : Emits BCons st w bd) :
    Emits (sbIfElseNonEmpty r BNil BCons) st w (bd + 3) := by
  intro acc
  let s0 := sbUpd st rAcc acc
  have hr0 : s0 r = b :: tl := by dsimp only [s0]; rw [sbUpd_ne _ hrA, hr]
  have hs_back : sbUpd (sbUpd s0 r tl) r (b :: tl) = s0 := by
    funext i; dsimp only [sbUpd]
    by_cases hi : i = r
    · subst hi; simp [hr0]
    · simp [hi]
  cases b
  · have e1 := sb_push r false (sbUpd s0 r tl)
    rw [sbUpd_self, hs_back] at e1
    exact sb_weaken (sb_ifPop_false hr0 (sb_seq1 e1 (h acc))) (by omega)
  · have e1 := sb_push r true (sbUpd s0 r tl)
    rw [sbUpd_self, hs_back] at e1
    exact sb_weaken (sb_ifPop_true hr0 (sb_seq1 e1 (h acc))) (by omega)

private def sbActVar (p : Program) (op : Nat) : StackBlock 16 1 :=
  sbEmitOffsetVar (actVarCfg p op .none)

private def sbStayOrWrite (p : Program) : StackBlock 16 1 :=
  sbEmitOrListConst [sbActVar p 0, sbActVar p 3, sbActVar p 4, sbActVar p 5]

private def sbWriteSome (p : Program) : StackBlock 16 1 :=
  sbEmitDisj (sbActVar p 4) (sbActVar p 5)

private def sbWriteKeep (p : Program) : StackBlock 16 1 :=
  sbEmitOrListConst [sbActVar p 0, sbActVar p 1, sbActVar p 2]

private def sbHNextBody (p : Program) : StackBlock 16 1 :=
  let t0 := sbEmitConj (sbEmitOffsetVar (hVarCfg p false 0 .idx)) (sbStayOrWrite p)
  let t1 := sbEmitConj (sbEmitOffsetVar (hVarCfg p false 0 .idxSucc)) (sbActVar p 1)
  let t2 := sbEmitConj (sbEmitOffsetVar (hVarCfg p false 0 .idxPred)) (sbActVar p 2)
  let tail2 := sbIfElseNonEmpty rIdx (sbEmitConst [false, false]) (sbEmitDisj t2 (sbEmitConst [false, false]))
  let tail12 := sbIfElseNonEmpty rDown tail2 (sbEmitDisj t1 tail2)
  sbEmitIff (sbEmitOffsetVar (hVarCfg p true 0 .idx)) (sbEmitDisj t0 tail12)

private def sbIsNextBody (p : Program) : StackBlock 16 1 :=
  sbEmitIff (sbEmitOffsetVar (isVarCfg p true .idx))
    (sbEmitDisj (sbEmitConj (sbEmitOffsetVar (hVarCfg p false 0 .idx)) (sbWriteSome p))
      (sbEmitConj
        (sbEmitDisj (sbEmitNeg (sbEmitOffsetVar (hVarCfg p false 0 .idx))) (sbWriteKeep p))
        (sbEmitOffsetVar (isVarCfg p false .idx))))

private def sbBNextBody (p : Program) : StackBlock 16 1 :=
  sbEmitIff (sbEmitOffsetVar (bVarCfg p true .idx))
    (sbEmitDisj (sbEmitConj (sbEmitOffsetVar (hVarCfg p false 0 .idx)) (sbActVar p 5))
      (sbEmitConj
        (sbEmitDisj (sbEmitNeg (sbEmitOffsetVar (hVarCfg p false 0 .idx))) (sbWriteKeep p))
        (sbEmitOffsetVar (bVarCfg p false .idx))))

private def sbEmitStepTape (p : Program) : StackBlock 16 1 :=
  sbEmitConj (sbWrapAndFromReg rW (sbHNextBody p))
    (sbEmitConj (sbWrapAndFromReg rW (sbIsNextBody p))
      (sbWrapAndFromReg rW (sbBNextBody p)))

private theorem emits_stepTape (p : Program) (x : Word) (m T t : Nat) (ht : t < T)
    (st : SBState 16) (env : TabSliceEnv p x m T t st) :
    Emits (sbEmitStepTape p) st (encStepTapeWord p x.length m T t)
      (450 * bmTabN p x.length m T * (8 * bmTabN p x.length m T + 60) +
        6000 * bmTabN p x.length m T + 200) := by
  let V := 8 * bmTabN p x.length m T + 60
  let W := bmTabW x.length m T
  let F := bmTabFrame p x.length m T
  let N := bmTabN p x.length m T
  have hsbd_t := sliceBase_add_frame_le p x m T t (by omega)
  have hsbd_t1 := sliceBase_add_frame_le p x m T (t + 1) ht
  have hW_le_F : W ≤ F := by dsimp only [W, F, bmTabFrame]; omega
  have hF_le_N : F ≤ N := by
    have h1 : 1 * F ≤ (T + 1) * F := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.one_mul] at h1
    dsimp only [N, bmTabN]; exact le_trans h1 (Nat.le_add_left _ _)
  have hW_le_N : W ≤ N := le_trans hW_le_F hF_le_N
  have hact_s : ∀ s : SBState 16, s rScr = [] → s rW = List.replicate W true →
      s rBase = List.replicate (sliceBase m F t) true →
      ∀ op, op < 6 → Emits (sbActVar p op) s (encActVar p x.length m T t op) V := by
    intro s hscr hw hbase op hop
    have h := emits_offsetVar (actVarCfg p op .none) (by dsimp [actVarCfg]; decide) s hscr
    have hval : offsetVal s (actVarCfg p op .none) =
        sliceBase m F t + 2 * bmTabQ p + 3 * W + 3 + op := by
      simp [offsetVal, actVarCfg, idxModeVal, hbase, hw]; omega
    rw [hval] at h
    have hle : sliceBase m F t + 2 * bmTabQ p + 3 * W + 3 + op ≤ N := by
      dsimp only [F, W, bmTabFrame] at hsbd_t ⊢; omega
    simpa [sbActVar, encActVar, hval, Nat.add_assoc, W] using emits_weaken h (by dsimp only [V]; omega)
  have hsow_s : ∀ s : SBState 16, s rScr = [] → s rW = List.replicate W true →
      s rBase = List.replicate (sliceBase m F t) true →
      Emits (sbStayOrWrite p) s
        (encOrListWord [encActVar p x.length m T t 0, encActVar p x.length m T t 3,
          encActVar p x.length m T t 4, encActVar p x.length m T t 5])
        (4 * (V + 16) + 3) := by
    intro s hscr hw hbase
    have ha := hact_s s hscr hw hbase
    exact emits_orListConst_aux _ _ s V
      (.cons (ha 0 (by decide)) (.cons (ha 3 (by decide))
        (.cons (ha 4 (by decide)) (.cons (ha 5 (by decide)) .nil))))
  have hws_s : ∀ s : SBState 16, s rScr = [] → s rW = List.replicate W true →
      s rBase = List.replicate (sliceBase m F t) true →
      Emits (sbWriteSome p) s (encDisjWord (encActVar p x.length m T t 4) (encActVar p x.length m T t 5))
        (2 * V + 15) := fun s hscr hw hbase =>
    emits_weaken (emits_disj (hact_s s hscr hw hbase 4 (by decide)) (hact_s s hscr hw hbase 5 (by decide)))
      (by omega)
  have hwk_s : ∀ s : SBState 16, s rScr = [] → s rW = List.replicate W true →
      s rBase = List.replicate (sliceBase m F t) true →
      Emits (sbWriteKeep p) s
        (encOrListWord [encActVar p x.length m T t 0, encActVar p x.length m T t 1,
          encActVar p x.length m T t 2])
        (3 * (V + 16) + 3) := by
    intro s hscr hw hbase
    have ha := hact_s s hscr hw hbase
    exact emits_orListConst_aux _ _ s V
      (.cons (ha 0 (by decide)) (.cons (ha 1 (by decide)) (.cons (ha 2 (by decide)) .nil)))
  have hH_s : ∀ (nextT : Bool) (s : SBState 16), s rScr = [] →
      s rF = List.replicate F true → s rBase = List.replicate (sliceBase m F t) true →
      ∀ (i : Nat), i < W → s rIdx = List.replicate i true →
      Emits (sbEmitOffsetVar (hVarCfg p nextT 0 .idx)) s
        (encHVar p x.length m T (if nextT then t + 1 else t) i) V := by
    intro nextT s hscr hf hbase i hi hix
    have h := emits_offsetVar (hVarCfg p nextT 0 .idx) (by dsimp [hVarCfg]; decide) s hscr
    cases nextT
    · have hval : offsetVal s (hVarCfg p false 0 .idx) = sliceBase m F t + 2 * bmTabQ p + i := by
        simp [offsetVal, hVarCfg, idxModeVal, hbase, hix]
      rw [hval] at h
      have hle : sliceBase m F t + 2 * bmTabQ p + i ≤ N := by
        dsimp only [F, W, N, bmTabFrame] at hsbd_t ⊢; omega
      simpa [encHVar, hval, Nat.add_assoc] using emits_weaken h (by dsimp only [V]; omega)
    · have hval : offsetVal s (hVarCfg p true 0 .idx) = sliceBase m F (t + 1) + 2 * bmTabQ p + i := by
        rw [sliceBase_succ]; simp [offsetVal, hVarCfg, idxModeVal, hbase, hf, hix]
      rw [hval] at h
      have hle : sliceBase m F (t + 1) + 2 * bmTabQ p + i ≤ N := by
        dsimp only [F, W, N, bmTabFrame] at hsbd_t1 ⊢; omega
      simpa [encHVar, hval, Nat.add_assoc] using emits_weaken h (by dsimp only [V]; omega)
  let bdy := 130 * V + 1600
  have hhNext : Emits (sbWrapAndFromReg rW (sbHNextBody p)) st
      (encAndListWord ((List.range W).map fun i =>
        let stayOrWrite := encOrListWord [encActVar p x.length m T t 0, encActVar p x.length m T t 3,
          encActVar p x.length m T t 4, encActVar p x.length m T t 5]
        let mvL := encActVar p x.length m T t 1
        let mvR := encActVar p x.length m T t 2
        let terms := [SATCertificate.encConjBody (encHVar p x.length m T t i) stayOrWrite] ++
          (if i + 1 < W then [SATCertificate.encConjBody (encHVar p x.length m T t (i + 1)) mvL] else []) ++
          (if 0 < i then [SATCertificate.encConjBody (encHVar p x.length m T t (i - 1)) mvR] else [])
        SATCertificate.encIffBody (encHVar p x.length m T (t + 1) i) (encOrListWord terms)))
      (7 * W + 5 + (W * (bdy + 6) + 2) + 5 + (2 * W + 2)) := by
    refine emits_wrapAndFromReg (by decide) (by decide) (by decide) (by decide)
      (sbHNextBody p) _ bdy W st env.hw env.hdown env.hidx env.hscr ?_
    intro i rem s hsum hiW hsd hsi hsoth
    have hscr := hsoth rScr (by decide) (by decide) (by decide) |>.trans env.hscr
    have hw' := hsoth rW (by decide) (by decide) (by decide) |>.trans env.hw
    have hf' := hsoth rF (by decide) (by decide) (by decide) |>.trans env.hf
    have hbase' := hsoth rBase (by decide) (by decide) (by decide) |>.trans env.hbase
    have h0H : Emits (sbEmitOffsetVar (hVarCfg p false 0 .idx)) s
        (encHVar p x.length m T t i) V := by
      simpa using hH_s false s hscr hf' hbase' i hiW hsi
    have et0 := emits_conj h0H (hsow_s s hscr hw' hbase')
    have et2 : 0 < i → Emits (sbEmitConj (sbEmitOffsetVar (hVarCfg p false 0 .idxPred)) (sbActVar p 2)) s
        (SATCertificate.encConjBody (encHVar p x.length m T t (i - 1)) (encActVar p x.length m T t 2))
        (2 * V + 3) := by
      intro hip
      have h := emits_offsetVar (hVarCfg p false 0 .idxPred) (by dsimp [hVarCfg]; decide) s hscr
      have hval : offsetVal s (hVarCfg p false 0 .idxPred) =
          sliceBase m F t + 2 * bmTabQ p + (i - 1) := by
        simp [offsetVal, hVarCfg, idxModeVal, hbase', hsi, F]
      rw [hval] at h
      have hle : sliceBase m F t + 2 * bmTabQ p + (i - 1) ≤ N := by
        dsimp only [F, W, N, bmTabFrame] at hsbd_t ⊢; omega
      have hV : Emits (sbEmitOffsetVar (hVarCfg p false 0 .idxPred)) s
          (encHVar p x.length m T t (i - 1)) V := by
        simpa [encHVar, Nat.add_assoc] using emits_weaken h (by dsimp only [V]; omega)
      exact emits_weaken (emits_conj hV (hact_s s hscr hw' hbase' 2 (by decide))) (by omega)
    have et1 : i + 1 < W → Emits (sbEmitConj (sbEmitOffsetVar (hVarCfg p false 0 .idxSucc)) (sbActVar p 1)) s
        (SATCertificate.encConjBody (encHVar p x.length m T t (i + 1)) (encActVar p x.length m T t 1))
        (2 * V + 3) := by
      intro hi1W
      have h := emits_offsetVar (hVarCfg p false 0 .idxSucc) (by dsimp [hVarCfg]; decide) s hscr
      have hval : offsetVal s (hVarCfg p false 0 .idxSucc) =
          sliceBase m F t + 2 * bmTabQ p + (i + 1) := by
        simp [offsetVal, hVarCfg, idxModeVal, hbase', hsi, F]
      rw [hval] at h
      have hle : sliceBase m F t + 2 * bmTabQ p + (i + 1) ≤ N := by
        dsimp only [F, W, N, bmTabFrame] at hsbd_t ⊢; omega
      have hV : Emits (sbEmitOffsetVar (hVarCfg p false 0 .idxSucc)) s
          (encHVar p x.length m T t (i + 1)) V := by
        simpa [encHVar, Nat.add_assoc] using emits_weaken h (by dsimp only [V]; omega)
      exact emits_weaken (emits_conj hV (hact_s s hscr hw' hbase' 1 (by decide))) (by omega)
    let opt2 := if 0 < i then [SATCertificate.encConjBody (encHVar p x.length m T t (i - 1))
      (encActVar p x.length m T t 2)] else []
    let opt1 := if i + 1 < W then [SATCertificate.encConjBody (encHVar p x.length m T t (i + 1))
      (encActVar p x.length m T t 1)] else []
    have etail2 : Emits (sbIfElseNonEmpty rIdx (sbEmitConst [false, false])
        (sbEmitDisj (sbEmitConj (sbEmitOffsetVar (hVarCfg p false 0 .idxPred)) (sbActVar p 2))
          (sbEmitConst [false, false]))) s (encOrListWord opt2) (2 * V + 25) := by
      cases i with
      | zero =>
          simpa [opt2, encOrListWord] using emits_weaken
            (emits_ifElseNonEmpty_nil (by decide : rIdx ≠ rAcc)
              _ _ s [false, false] 3 (by simpa using hsi) (emits_const [false, false] s))
            (by omega)
      | succ i' =>
          have ed := emits_disj (et2 (by omega)) (emits_const [false, false] s)
          simpa [opt2, encOrListWord] using emits_ifElseNonEmpty_cons (by decide : rIdx ≠ rAcc)
            _ _ s true (List.replicate i' true) _ _ (by simpa [List.replicate_succ] using hsi)
            (emits_weaken ed (by simp))
    have etail12 : Emits (sbIfElseNonEmpty rDown
        (sbIfElseNonEmpty rIdx (sbEmitConst [false, false])
          (sbEmitDisj (sbEmitConj (sbEmitOffsetVar (hVarCfg p false 0 .idxPred)) (sbActVar p 2))
            (sbEmitConst [false, false])))
        (sbEmitDisj (sbEmitConj (sbEmitOffsetVar (hVarCfg p false 0 .idxSucc)) (sbActVar p 1))
          (sbIfElseNonEmpty rIdx (sbEmitConst [false, false])
            (sbEmitDisj (sbEmitConj (sbEmitOffsetVar (hVarCfg p false 0 .idxPred)) (sbActVar p 2))
              (sbEmitConst [false, false])))))
        s (encOrListWord (opt1 ++ opt2)) (4 * V + 50) := by
      cases rem with
      | zero =>
          have hni : ¬ i + 1 < W := by omega
          simpa [opt1, hni] using emits_weaken
            (emits_ifElseNonEmpty_nil (by decide : rDown ≠ rAcc)
              _ _ s (encOrListWord opt2) (2 * V + 25) (by simpa using hsd) etail2)
            (by omega)
      | succ r' =>
          have hi1 : i + 1 < W := by omega
          have ed := emits_disj (et1 hi1) etail2
          simpa [opt1, hi1, encOrListWord] using emits_ifElseNonEmpty_cons (by decide : rDown ≠ rAcc)
            _ _ s true (List.replicate r' true) _ _ (by simpa [List.replicate_succ] using hsd)
            (emits_weaken ed (by omega))
    have eRhs := emits_disj et0 etail12
    have hterms : encDisjWord
        (SATCertificate.encConjBody (encHVar p x.length m T t i)
          (encOrListWord [encActVar p x.length m T t 0, encActVar p x.length m T t 3,
            encActVar p x.length m T t 4, encActVar p x.length m T t 5]))
        (encOrListWord (opt1 ++ opt2)) =
        encOrListWord
          ([SATCertificate.encConjBody (encHVar p x.length m T t i)
            (encOrListWord [encActVar p x.length m T t 0, encActVar p x.length m T t 3,
              encActVar p x.length m T t 4, encActVar p x.length m T t 5])] ++ opt1 ++ opt2) := by
      simp [encOrListWord]
    rw [hterms] at eRhs
    exact emits_weaken (emits_iff (hH_s true s hscr hf' hbase' i hiW hsi) eRhs) (by dsimp only [bdy]; omega)
  have hisNext : Emits (sbWrapAndFromReg rW (sbIsNextBody p)) st
      (encAndListWord ((List.range W).map fun i =>
        SATCertificate.encIffBody (encIsVar p x.length m T (t + 1) i)
          (encDisjWord (SATCertificate.encConjBody (encHVar p x.length m T t i)
              (encDisjWord (encActVar p x.length m T t 4) (encActVar p x.length m T t 5)))
            (SATCertificate.encConjBody
              (encDisjWord (SATCertificate.encNegBody (encHVar p x.length m T t i))
                (encOrListWord [encActVar p x.length m T t 0, encActVar p x.length m T t 1,
                  encActVar p x.length m T t 2]))
              (encIsVar p x.length m T t i)))))
      (7 * W + 5 + (W * (bdy + 6) + 2) + 5 + (2 * W + 2)) := by
    refine emits_wrapAndFromReg (by decide) (by decide) (by decide) (by decide)
      (sbIsNextBody p) _ bdy W st env.hw env.hdown env.hidx env.hscr ?_
    intro i rem s hsum hiW hsd hsi hsoth
    have hscr := hsoth rScr (by decide) (by decide) (by decide) |>.trans env.hscr
    have hw' := hsoth rW (by decide) (by decide) (by decide) |>.trans env.hw
    have hf' := hsoth rF (by decide) (by decide) (by decide) |>.trans env.hf
    have hbase' := hsoth rBase (by decide) (by decide) (by decide) |>.trans env.hbase
    have hisVar : ∀ (nextT : Bool),
        Emits (sbEmitOffsetVar (isVarCfg p nextT .idx)) s
          (encIsVar p x.length m T (if nextT then t + 1 else t) i) V := by
      intro nextT
      have h := emits_offsetVar (isVarCfg p nextT .idx) (by dsimp [isVarCfg]; decide) s hscr
      cases nextT
      · have hval : offsetVal s (isVarCfg p false .idx) =
            sliceBase m F t + 2 * bmTabQ p + W + i := by
          simp [offsetVal, isVarCfg, idxModeVal, hbase', hw', hsi, F]; omega
        rw [hval] at h
        have hle : sliceBase m F t + 2 * bmTabQ p + W + i ≤ N := by
          dsimp only [F, W, N, bmTabFrame] at hsbd_t ⊢; omega
        simpa [encIsVar, hval, Nat.add_assoc, W] using emits_weaken h (by dsimp only [V]; omega)
      · have hval : offsetVal s (isVarCfg p true .idx) =
            sliceBase m F (t + 1) + 2 * bmTabQ p + W + i := by
          rw [sliceBase_succ]; simp [offsetVal, isVarCfg, idxModeVal, hbase', hf', hw', hsi, F]; omega
        rw [hval] at h
        have hle : sliceBase m F (t + 1) + 2 * bmTabQ p + W + i ≤ N := by
          dsimp only [F, W, N, bmTabFrame] at hsbd_t1 ⊢; omega
        simpa [encIsVar, hval, Nat.add_assoc, W] using emits_weaken h (by dsimp only [V]; omega)
    have hH0 := hH_s false s hscr hf' hbase' i hiW hsi
    exact emits_weaken
      (emits_iff (hisVar true)
        (emits_disj (emits_conj hH0 (hws_s s hscr hw' hbase'))
          (emits_conj (emits_disj (emits_neg hH0) (hwk_s s hscr hw' hbase')) (hisVar false))))
      (by dsimp only [bdy]; omega)
  have hbNext : Emits (sbWrapAndFromReg rW (sbBNextBody p)) st
      (encAndListWord ((List.range W).map fun i =>
        SATCertificate.encIffBody (encBVar p x.length m T (t + 1) i)
          (encDisjWord (SATCertificate.encConjBody (encHVar p x.length m T t i) (encActVar p x.length m T t 5))
            (SATCertificate.encConjBody
              (encDisjWord (SATCertificate.encNegBody (encHVar p x.length m T t i))
                (encOrListWord [encActVar p x.length m T t 0, encActVar p x.length m T t 1,
                  encActVar p x.length m T t 2]))
              (encBVar p x.length m T t i)))))
      (7 * W + 5 + (W * (bdy + 6) + 2) + 5 + (2 * W + 2)) := by
    refine emits_wrapAndFromReg (by decide) (by decide) (by decide) (by decide)
      (sbBNextBody p) _ bdy W st env.hw env.hdown env.hidx env.hscr ?_
    intro i rem s hsum hiW hsd hsi hsoth
    have hscr := hsoth rScr (by decide) (by decide) (by decide) |>.trans env.hscr
    have hw' := hsoth rW (by decide) (by decide) (by decide) |>.trans env.hw
    have hf' := hsoth rF (by decide) (by decide) (by decide) |>.trans env.hf
    have hbase' := hsoth rBase (by decide) (by decide) (by decide) |>.trans env.hbase
    have hbVar : ∀ (nextT : Bool),
        Emits (sbEmitOffsetVar (bVarCfg p nextT .idx)) s
          (encBVar p x.length m T (if nextT then t + 1 else t) i) V := by
      intro nextT
      have h := emits_offsetVar (bVarCfg p nextT .idx) (by dsimp [bVarCfg]; decide) s hscr
      cases nextT
      · have hval : offsetVal s (bVarCfg p false .idx) =
            sliceBase m F t + 2 * bmTabQ p + 2 * W + i := by
          simp [offsetVal, bVarCfg, idxModeVal, hbase', hw', hsi, F]; omega
        rw [hval] at h
        have hle : sliceBase m F t + 2 * bmTabQ p + 2 * W + i ≤ N := by
          dsimp only [F, W, N, bmTabFrame] at hsbd_t ⊢; omega
        simpa [encBVar, hval, Nat.add_assoc, W] using emits_weaken h (by dsimp only [V]; omega)
      · have hval : offsetVal s (bVarCfg p true .idx) =
            sliceBase m F (t + 1) + 2 * bmTabQ p + 2 * W + i := by
          rw [sliceBase_succ]; simp [offsetVal, bVarCfg, idxModeVal, hbase', hf', hw', hsi, F]; omega
        rw [hval] at h
        have hle : sliceBase m F (t + 1) + 2 * bmTabQ p + 2 * W + i ≤ N := by
          dsimp only [F, W, N, bmTabFrame] at hsbd_t1 ⊢; omega
        simpa [encBVar, hval, Nat.add_assoc, W] using emits_weaken h (by dsimp only [V]; omega)
    have hH0 := hH_s false s hscr hf' hbase' i hiW hsi
    exact emits_weaken
      (emits_iff (hbVar true)
        (emits_disj (emits_conj hH0 (hact_s s hscr hw' hbase' 5 (by decide)))
          (emits_conj (emits_disj (emits_neg hH0) (hwk_s s hscr hw' hbase')) (hbVar false))))
      (by dsimp only [bdy]; omega)
  have hmul : W * (bdy + 6) ≤ N * (130 * V + 1606) := by
    have : bdy + 6 = 130 * V + 1606 := rfl
    rw [this]; exact Nat.mul_le_mul_right _ hW_le_N
  have hall := emits_conj hhNext (emits_conj hisNext hbNext)
  simpa [sbEmitStepTape, encStepTapeWord, W] using
    emits_weaken hall (by dsimp only [N, V, bdy] at hmul hW_le_N ⊢; nlinarith)

/-- Emits the complete step-transition slice formula for time step `t`. -/
def sbEmitStepSlice (p : Program) : StackBlock 16 1 :=
  sbEmitConj (sbEmitConj (sbEmitHeadSym p) (sbEmitActAtMostOne p))
    (sbEmitConj (sbEmitConj (sbEmitStepTrans p) (sbEmitStateAtMostOne p true))
      (sbEmitStepTape p))

/-- Uniform quadratic step bound covering each tableau slice emitter. -/
def bmStepSliceBound (p : Program) (nx m T : Nat) : Nat :=
  (1200 * bmTabQ p + 6000) * (bmTabN p nx m T) ^ 2 +
    (tabTransWord p).length + 70000 * bmTabN p nx m T + 20000

/-- The total Cook–Levin tableau variable count is strictly positive. -/
theorem bmTabN_pos (p : Program) (nx m T : Nat) : 1 ≤ bmTabN p nx m T := by
  dsimp only [bmTabN, bmTabFrame, bmTabQ, bmTabW]
  have h1 : 1 ≤ (T + 1) * (2 * (p.length + 1) + 3 * (2 * T + nx + m + 2) + 9) :=
    Nat.mul_pos (by omega) (by omega)
  omega

/-- `sbEmitStepSlice p` emits `encStepSliceWord p x.length m T t` within `bmStepSliceBound`. -/
theorem emits_stepSlice (p : Program) (x : Word) (m T t : Nat) (ht : t < T)
    (st : SBState 16) (env : TabSliceEnv p x m T t st) :
    Emits (sbEmitStepSlice p) st (encStepSliceWord p x.length m T t)
      (bmStepSliceBound p x.length m T) := by
  let N := bmTabN p x.length m T
  let Q := bmTabQ p
  have hNpos : 1 ≤ N := bmTabN_pos p x.length m T
  have hN_sq : N ≤ N ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right N hNpos
  have hQ_le_N : Q ≤ N := by
    have h1 : Q ≤ bmTabFrame p x.length m T := by dsimp only [Q, bmTabFrame]; omega
    have h2 : bmTabFrame p x.length m T ≤ N := by
      have h3 : 1 * bmTabFrame p x.length m T ≤ (T + 1) * bmTabFrame p x.length m T :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.one_mul] at h3
      dsimp only [N, bmTabN]; exact le_trans h3 (Nat.le_add_left _ _)
    exact le_trans h1 h2
  have hW_le_N : bmTabW x.length m T ≤ N := by
    have h1 : bmTabW x.length m T ≤ bmTabFrame p x.length m T := by
      dsimp only [bmTabFrame]; omega
    have h2 : bmTabFrame p x.length m T ≤ N := by
      have h3 : 1 * bmTabFrame p x.length m T ≤ (T + 1) * bmTabFrame p x.length m T :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.one_mul] at h3
      dsimp only [N, bmTabN]; exact le_trans h3 (Nat.le_add_left _ _)
    exact le_trans h1 h2
  have eHS := emits_headSym p x m T t (by omega) st env
  have eAO := emits_actAtMostOne p x m T t (by omega) st env
  have eST := emits_stepTrans p x m T t ht st env
  have eSO := emits_stateAtMostOne p x m T t ht st env
  have eTP := emits_stepTape p x m T t ht st env
  have hall := emits_conj (emits_conj eHS eAO) (emits_conj (emits_conj eST eSO) eTP)
  have h1 : 200 * bmTabW x.length m T * (8 * N + 100) ≤ 1600 * N ^ 2 + 20000 * N := by
    nlinarith [hW_le_N, hN_sq]
  have h2 : Q * (130 * N + 1310) ≤ 130 * Q * N ^ 2 + 1310 * N := by
    have : Q * (130 * N + 1310) = 130 * Q * N + 1310 * Q := by ring
    rw [this]; nlinarith [hQ_le_N, hN_sq]
  have h3 : 100 * Q * (8 * N + 100) ≤ 800 * Q * N ^ 2 + 10000 * Q := by
    nlinarith [hN_sq]
  have h4 : 450 * N * (8 * N + 60) = 3600 * N ^ 2 + 27000 * N := by ring
  simpa [sbEmitStepSlice, encStepSliceWord] using
    emits_weaken hall (by dsimp only [bmStepSliceBound, N, Q] at h1 h2 h3 h4 ⊢; nlinarith [hQ_le_N, hN_sq])

/-- Emits the final-slice acceptance formula for time `T`. -/
def sbEmitAcceptSlice (p : Program) : StackBlock 16 1 :=
  let accStates := sbEmitOrListConst ((List.range (bmTabQ p)).map fun q =>
    if SATCertificate.acceptsState p q then sbEmitOffsetVar (qVarCfg false q .none)
    else sbEmitConst [false, false])
  sbEmitConj (sbEmitHeadSym p) (sbEmitConj (sbEmitOffsetVar (hsymVarCfg p 2)) accStates)

/-- `sbEmitAcceptSlice p` emits `encAcceptSliceWord p x.length m T` within `bmStepSliceBound`. -/
theorem emits_acceptSlice (p : Program) (x : Word) (m T : Nat)
    (st : SBState 16) (env : TabSliceEnv p x m T T st) :
    Emits (sbEmitAcceptSlice p) st (encAcceptSliceWord p x.length m T)
      (bmStepSliceBound p x.length m T) := by
  let V := 8 * bmTabN p x.length m T + 60
  let N := bmTabN p x.length m T
  let F := bmTabFrame p x.length m T
  let Q := bmTabQ p
  have hsbd := sliceBase_add_frame_le p x m T T (le_refl T)
  have hNpos : 1 ≤ N := bmTabN_pos p x.length m T
  have hN_sq : N ≤ N ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right N hNpos
  have hW_le_N : bmTabW x.length m T ≤ N := by
    have h1 : bmTabW x.length m T ≤ F := by dsimp only [F, bmTabFrame]; omega
    have h2 : F ≤ N := by
      have h3 : 1 * F ≤ (T + 1) * F := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.one_mul] at h3; dsimp only [N, bmTabN]; exact le_trans h3 (Nat.le_add_left _ _)
    exact le_trans h1 h2
  have haccSt : Emits (sbEmitOrListConst ((List.range Q).map fun q =>
      if SATCertificate.acceptsState p q then sbEmitOffsetVar (qVarCfg false q .none)
      else sbEmitConst [false, false])) st
      (encOrListWord ((List.range Q).map fun q =>
        if SATCertificate.acceptsState p q then encQVar p x.length m T T q else [false, false]))
      (Q * (V + 16) + 3) := by
    have hf2 := forall₂_map_both (List.range Q)
      (fun q => if SATCertificate.acceptsState p q then sbEmitOffsetVar (qVarCfg false q .none)
        else sbEmitConst [false, false])
      (fun q => if SATCertificate.acceptsState p q then encQVar p x.length m T T q else [false, false])
      st V fun q hq => by
        rw [List.mem_range] at hq
        split
        · have h := emits_offsetVar (qVarCfg false q .none) (by dsimp [qVarCfg]; decide) st env.hscr
          have hval : offsetVal st (qVarCfg false q .none) = sliceBase m F T + q := by
            simp [offsetVal, qVarCfg, idxModeVal, env.hbase, F]
          rw [hval] at h
          have hle : sliceBase m F T + q ≤ N := by
            dsimp only [F, Q, N, bmTabFrame] at hsbd ⊢; omega
          simpa [encQVar, hval, Nat.add_assoc] using emits_weaken h (by dsimp only [V]; omega)
        · exact emits_weaken (emits_const [false, false] st) (by dsimp only [V]; simp)
    simpa [List.length_map, List.length_range] using emits_orListConst_aux _ _ st V hf2
  have hhs2 : Emits (sbEmitOffsetVar (hsymVarCfg p 2)) st (encHsymVar p x.length m T T 2) V := by
    have h := emits_offsetVar (hsymVarCfg p 2) (by dsimp [hsymVarCfg]; decide) st env.hscr
    have hval : offsetVal st (hsymVarCfg p 2) =
        sliceBase m F T + 2 * Q + 3 * bmTabW x.length m T + 2 := by
      simp [offsetVal, hsymVarCfg, idxModeVal, env.hbase, env.hw, Q, F]; omega
    rw [hval] at h
    have hle : sliceBase m F T + 2 * Q + 3 * bmTabW x.length m T + 2 ≤ N := by
      dsimp only [F, Q, N, bmTabFrame] at hsbd ⊢; omega
    simpa [encHsymVar, hval, Nat.add_assoc, Q] using emits_weaken h (by dsimp only [V]; omega)
  have eHS := emits_headSym p x m T T (le_refl T) st env
  have hall := emits_conj eHS (emits_conj hhs2 haccSt)
  have h1 : 200 * bmTabW x.length m T * (8 * N + 100) ≤ 1600 * N ^ 2 + 20000 * N := by
    nlinarith [hW_le_N, hN_sq]
  have h2 : Q * (V + 16) ≤ 8 * Q * N ^ 2 + 76 * Q := by
    dsimp only [V]; nlinarith [hN_sq]
  simpa [sbEmitAcceptSlice, encAcceptSliceWord] using
    emits_weaken hall (by dsimp only [bmStepSliceBound, N, Q, V] at h1 h2 ⊢; nlinarith [hNpos, hN_sq])

/-! #### Initial Slice & Stateful Cursor-Loop Emitters -/

private theorem sb_emitAndStepLoop (Body : StackBlock 16 1) (f : Nat → Word) (bd Ntot : Nat)
    (Inv : Nat → SBState 16 → Prop)
    (hInv_upd : ∀ k s r w, (r = rDown ∨ r = rIdx ∨ r = rAcc) → Inv k s → Inv k (sbUpd s r w))
    (hStep : ∀ (k rem : Nat) (s : SBState 16) (acc : Word),
      rem + k + 1 = Ntot → k < Ntot →
      Inv k s → s rDown = List.replicate rem true → s rIdx = List.replicate k true →
      ∃ s', SB Body (sbUpd s rAcc acc) 0 (sbUpd s' rAcc ((f k).reverse ++ acc)) bd ∧
        s' rDown = List.replicate rem true ∧ s' rIdx = List.replicate k true ∧ Inv (k + 1) s') :
    ∀ (n off : Nat) (st : SBState 16), off + n = Ntot →
      st rDown = List.replicate n true → st rIdx = List.replicate off true → Inv off st →
      ∃ sFin, SB (sbEmitAndLoop rDown rIdx Body) st 0
        (sbUpd (sbUpd (sbUpd sFin rDown []) rIdx (List.replicate (off + n) true)) rAcc
          ((encAndPrefixWord ((List.range n).map (fun k => f (off + k)))).reverse ++ st rAcc))
        (n * (bd + 6) + 2) ∧ Inv (off + n) sFin := by
  intro n
  induction n with
  | zero =>
      intro off st _ hd hi hInv
      refine ⟨st, ?_, by simpa using hInv⟩
      have heq : sbUpd (sbUpd (sbUpd st rDown []) rIdx (List.replicate (off + 0) true)) rAcc
          ((encAndPrefixWord ((List.range 0).map (fun k => f (off + k)))).reverse ++ st rAcc) = st := by
        simpa [encAndPrefixWord] using
          sbUpd_loop3_nil rDown rIdx (by decide) (by decide) (by decide) st
            (List.replicate off true) hd hi
      rw [heq]
      exact sb_weaken (sb_loop_exit (sb_ifPop_empty hd (sb_ret (0 : Fin 2) st))) (by simp)
  | succ n ih =>
      intro off st hNtot hd hi hInv
      let s1 := sbUpd st rDown (List.replicate n true)
      have hs1_inv : Inv off s1 := hInv_upd off st rDown _ (Or.inl rfl) hInv
      have hs1_d : s1 rDown = List.replicate n true := sbUpd_self _ _ _
      have hs1_i : s1 rIdx = List.replicate off true := by
        dsimp only [s1]; rw [sbUpd_ne _ (by decide), hi]
      have hs1_acc : s1 rAcc = st rAcc := sbUpd_ne st (by decide) _
      have eC1 := emits_run (emits_const [true, false] s1)
      rw [hs1_acc] at eC1
      obtain ⟨s', hB, hs'_d, hs'_i, hInv'⟩ :=
        hStep off n s1 ([true, false].reverse ++ st rAcc)
          (by omega) (by omega) hs1_inv hs1_d hs1_i
      rw [rev_concat_acc] at hB
      let s2 := sbUpd s' rAcc (([true, false] ++ f off).reverse ++ st rAcc)
      let s3 := sbUpd s2 rIdx (List.replicate (off + 1) true)
      have hpush := sb_push rIdx true s2
      have hpush_eq : sbUpd s2 rIdx (true :: s2 rIdx) = s3 := by
        dsimp only [s3, s2]
        rw [sbUpd_ne _ (by decide) (([true, false] ++ f off).reverse ++ st rAcc), hs'_i,
          List.replicate_succ]
      rw [hpush_eq] at hpush
      have hiter := sb_seq1 eC1 (sb_seq1 hB (sb_seq1 hpush (sb_ret (1 : Fin 2) s3)))
      have hs3_d : s3 rDown = List.replicate n true := by
        dsimp only [s3, s2]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), hs'_d]
      have hs3_i : s3 rIdx = List.replicate (off + 1) true := sbUpd_self _ _ _
      have hs3_inv : Inv (off + 1) s3 :=
        hInv_upd (off + 1) s2 rIdx _ (Or.inr (Or.inl rfl))
          (hInv_upd (off + 1) s' rAcc _ (Or.inr (Or.inr rfl)) hInv')
      obtain ⟨sFin, hrec, hInvFin⟩ := ih (off + 1) s3 (by omega) hs3_d hs3_i hs3_inv
      have hs3_acc : s3 rAcc = ([true, false] ++ f off).reverse ++ st rAcc := by
        dsimp only [s3, s2]; rw [sbUpd_ne _ (by decide), sbUpd_self]
      rw [hs3_acc, rev_concat_acc] at hrec
      have heq_rhs : sbUpd (sbUpd (sbUpd sFin rDown []) rIdx (List.replicate (off + 1 + n) true)) rAcc
          ((([true, false] ++ f off ++ encAndPrefixWord ((List.range n).map fun k => f (off + 1 + k)))).reverse ++
            st rAcc) =
          sbUpd (sbUpd (sbUpd sFin rDown []) rIdx (List.replicate (off + (n + 1)) true)) rAcc
          ((encAndPrefixWord ((List.range (n + 1)).map fun k => f (off + k))).reverse ++ st rAcc) := by
        rw [show off + 1 + n = off + (n + 1) by omega]
        simp only [encAndPrefixWord, range_map_shift, List.append_assoc]
      rw [heq_rhs] at hrec
      refine ⟨sFin, sb_weaken
        (sb_loop_step (sb_ifPop_true (by simpa [List.replicate_succ] using hd) hiter) hrec)
        (by simp [Nat.succ_mul]; omega), ?_⟩
      rw [show off + (n + 1) = off + 1 + n by omega]; exact hInvFin

/-- Distinct register updates commute on any `SBState`. -/
theorem sbUpd_comm {k : Nat} (s : SBState k) {a b : Fin k} (h : a ≠ b) (u v : Word) :
    sbUpd (sbUpd s a u) b v = sbUpd (sbUpd s b v) a u := by
  funext i
  by_cases ha : i = a
  · subst ha; simp [sbUpd, h]
  · by_cases hb : i = b
    · subst hb; simp [sbUpd, h.symm]
    · simp [sbUpd, ha, hb]

private theorem emits_wrapAndFromRegInv (Body : StackBlock 16 1) (f : Nat → Word) (bd n : Nat)
    (Inv : Nat → SBState 16 → Prop)
    (hInv_upd : ∀ k s r w, (r = rDown ∨ r = rIdx ∨ r = rAcc) → Inv k s → Inv k (sbUpd s r w))
    (hStep : ∀ (k rem : Nat) (s : SBState 16) (acc : Word),
      rem + k + 1 = n → k < n →
      Inv k s → s rDown = List.replicate rem true → s rIdx = List.replicate k true →
      ∃ s', SB Body (sbUpd s rAcc acc) 0 (sbUpd s' rAcc ((f k).reverse ++ acc)) bd ∧
        s' rDown = List.replicate rem true ∧ s' rIdx = List.replicate k true ∧ Inv (k + 1) s')
    (st : SBState 16) (hw : st rW = List.replicate n true) (hd : st rDown = [])
    (hi : st rIdx = []) (hscr : st rScr = []) (hInv0 : Inv 0 st) (acc : Word) :
    ∃ sFin, SB (sbWrapAndFromReg rW Body) (sbUpd st rAcc acc) 0
      (sbUpd (sbUpd (sbUpd sFin rDown []) rIdx []) rAcc
        ((encAndListWord ((List.range n).map f)).reverse ++ acc))
      (7 * n + 5 + (n * (bd + 6) + 2) + 5 + (2 * n + 2)) ∧ Inv n sFin := by
  let s0 := sbUpd st rAcc acc
  have hs0_inv : Inv 0 s0 := hInv_upd 0 st rAcc acc (Or.inr (Or.inr rfl)) hInv0
  have hs0_w : s0 rW = List.replicate n true := by dsimp only [s0]; rw [sbUpd_ne _ (by decide), hw]
  have hs0_scr : s0 rScr = [] := by dsimp only [s0]; rw [sbUpd_ne _ (by decide), hscr]
  have hs0_d : s0 rDown = [] := by dsimp only [s0]; rw [sbUpd_ne _ (by decide), hd]
  have eCopy := sb_copyWord (by decide : rW ≠ rDown) (by decide : rW ≠ rScr)
    (by decide : rDown ≠ rScr) s0 hs0_scr
  rw [hs0_w, hs0_d, List.length_replicate, List.append_nil] at eCopy
  let s1 := sbUpd s0 rDown (List.replicate n true)
  have hs1_inv : Inv 0 s1 := hInv_upd 0 s0 rDown _ (Or.inl rfl) hs0_inv
  have hs1_d : s1 rDown = List.replicate n true := sbUpd_self _ _ _
  have hs1_i : s1 rIdx = List.replicate 0 true := by
    dsimp only [s1, s0]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), hi]; rfl
  have hs1_acc : s1 rAcc = acc := by
    dsimp only [s1, s0]; rw [sbUpd_ne _ (by decide), sbUpd_self]
  obtain ⟨sFin, eLoop, hInvFin⟩ := sb_emitAndStepLoop Body f bd n Inv hInv_upd
    hStep n 0 s1 (Nat.zero_add n) hs1_d hs1_i hs1_inv
  rw [hs1_acc] at eLoop
  have hmap0 : (List.range n).map (fun k => f (0 + k)) = (List.range n).map f := by simp
  rw [hmap0, Nat.zero_add] at eLoop
  let ws := (List.range n).map f
  let s2 := sbUpd (sbUpd (sbUpd sFin rDown []) rIdx (List.replicate n true)) rAcc
    ((encAndPrefixWord ws).reverse ++ acc)
  have ec0 := emits_const [false, true, false, false] s2 ((encAndPrefixWord ws).reverse ++ acc)
  have hs2_acc : s2 rAcc = (encAndPrefixWord ws).reverse ++ acc := sbUpd_self _ _ _
  have ec : SB (sbEmitConst [false, true, false, false]) s2 0
      (sbUpd s2 rAcc ((encAndPrefixWord ws ++ [false, true, false, false]).reverse ++ acc))
      ([false, true, false, false].length + 1) := by
    have ec1 : SB (sbEmitConst [false, true, false, false]) s2 0
        (sbUpd s2 rAcc ([false, true, false, false].reverse ++ ((encAndPrefixWord ws).reverse ++ acc)))
        ([false, true, false, false].length + 1) := by
      rw [← hs2_acc, sbUpd_eq_self] at ec0
      simpa [hs2_acc] using ec0
    rw [rev_concat_acc] at ec1
    exact ec1
  have hs2_fin : encAndPrefixWord ws ++ [false, true, false, false] = encAndListWord ws :=
    (encAndListWord_eq_prefix ws).symm
  rw [hs2_fin] at ec
  let s3 := sbUpd s2 rAcc ((encAndListWord ws).reverse ++ acc)
  have eClr := sb_clear rIdx s3
  have hs3_ix : (s3 rIdx).length = n := by
    dsimp only [s3, s2]
    rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_self, List.length_replicate]
  rw [hs3_ix] at eClr
  have heq_clr : sbUpd s3 rIdx [] = sbUpd (sbUpd (sbUpd sFin rDown []) rIdx []) rAcc
      ((encAndListWord ws).reverse ++ acc) := by
    funext r; dsimp only [s3, s2, sbUpd]
    by_cases ha : r = rAcc; · subst ha; simp [(by decide : rAcc ≠ rIdx)]
    by_cases hi : r = rIdx; · subst hi; simp [ha]
    simp [ha, hi]
  rw [heq_clr] at eClr
  refine ⟨sFin, ?_, by simpa using hInvFin⟩
  have hseq := sb_seq1 eCopy (sb_seq1 eLoop (sb_seq1 ec eClr))
  exact sb_weaken hseq (by simp; omega)

private theorem word_drop_getD_cons (x : Word) : ∀ j : Nat, j < x.length →
    x.drop j = x[j]?.getD false :: x.drop (j + 1) := by
  induction x with
  | nil => intro j hj; simp at hj
  | cons b xs ih =>
      intro j hj
      cases j with
      | zero => simp
      | succ j' => simpa using ih j' (by simp at hj; omega)

private def sbQInitBody : StackBlock 16 1 :=
  sbEmitIff (sbEmitOffsetVar (qVarCfg false 0 .idx))
    (sbIfElseNonEmpty rIdx (sbEmitBoolLit true) (sbEmitBoolLit false))

private def sbHInitBody (p : Program) : StackBlock 16 1 :=
  sbEmitIff (sbEmitOffsetVar (hVarCfg p false 0 .idx))
    (sbSeq1 (sbCopyWord 16 rIdx rAux rScr)
      (sbSeq1 (sbCopyWord 16 rT rSBit rScr)
        (sbSeq2 (sbEqLen 16 rAux rSBit rScr) (sbEmitBoolLit true) (sbEmitBoolLit false))))

private def sbIsInitBody (p : Program) : StackBlock 16 1 :=
  let lhs := sbEmitOffsetVar (isVarCfg p false .idx)
  sbIfPop rTbl
    (sbIfPop rAux
      (sbEmitIff lhs (sbEmitBoolLit false))
      (sbEmitIff lhs (sbEmitBoolLit true))
      (sbEmitIff lhs (sbEmitBoolLit true)))
    (sbEmitIff lhs (sbEmitBoolLit false))
    (sbEmitIff lhs (sbEmitBoolLit false))

private def sbBInitBody (p : Program) : StackBlock 16 1 :=
  let lhs := sbEmitOffsetVar (bVarCfg p false .idx)
  sbIfPop rTbl
    (sbIfPop rAux
      (sbIfPop rSBit
        (sbEmitIff lhs (sbEmitConst [false, false]))
        (sbSeq1 (sbEmitIff lhs (sbEmitOffsetVar witVarCfg)) (.push rSubIx true))
        (sbSeq1 (sbEmitIff lhs (sbEmitOffsetVar witVarCfg)) (.push rSubIx true)))
      (sbEmitIff lhs (sbEmitBoolLit false))
      (sbEmitIff lhs (sbEmitBoolLit true)))
    (sbEmitIff lhs (sbEmitConst [false, false]))
    (sbEmitIff lhs (sbEmitConst [false, false]))

private def sbEmitIsInit (p : Program) : StackBlock 16 1 :=
  sbSeq1 (sbCopyWord 16 rT rTbl rScr)
    (sbSeq1 (sbPushLenOnes 16 rX rAux rScr)
      (sbSeq1 (sbCopyWord 16 rM rAux rScr)
        (sbWrapAndFromReg rW (sbIsInitBody p))))

private def sbEmitBInit (p : Program) : StackBlock 16 1 :=
  sbSeq1 (sbCopyWord 16 rT rTbl rScr)
    (sbSeq1 (sbCopyWord 16 rX rAux rScr)
      (sbSeq1 (sbCopyWord 16 rM rSBit rScr)
        (sbSeq1 (sbWrapAndFromReg rW (sbBInitBody p)) (sbClear 16 rSubIx))))

/-- Emits the initial-configuration slice formula for time `t = 0`. -/
def sbEmitInitSlice (p : Program) : StackBlock 16 1 :=
  sbEmitConj
    (sbEmitConj (sbWrapAndConst (bmTabQ p) 0 sbQInitBody) (sbWrapAndFromReg rW (sbHInitBody p)))
    (sbEmitConj (sbEmitIsInit p) (sbEmitBInit p))

/-- `sbEmitInitSlice p` emits `encInitSliceWord p x m T` within `bmStepSliceBound`. -/
theorem emits_initSlice (p : Program) (x : Word) (m T : Nat)
    (st : SBState 16) (hx : st rX = x) (env : TabSliceEnv p x m T 0 st) :
    Emits (sbEmitInitSlice p) st (encInitSliceWord p x m T) (bmStepSliceBound p x.length m T) := by
  let V := 8 * bmTabN p x.length m T + 60
  let W := bmTabW x.length m T
  let F := bmTabFrame p x.length m T
  let N := bmTabN p x.length m T
  let Q := bmTabQ p
  have hsbd := sliceBase_add_frame_le p x m T 0 (Nat.zero_le T)
  have hNpos : 1 ≤ N := bmTabN_pos p x.length m T
  have hN_sq : N ≤ N ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right N hNpos
  have hQ_le_N : Q ≤ N := by
    have h1 : Q ≤ F := by dsimp only [Q, F, bmTabFrame]; omega
    have h2 : F ≤ N := by
      have h3 : 1 * F ≤ (T + 1) * F := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.one_mul] at h3; dsimp only [N, bmTabN]; exact le_trans h3 (Nat.le_add_left _ _)
    exact le_trans h1 h2
  have hW_le_N : W ≤ N := by
    have h1 : W ≤ F := by dsimp only [W, F, bmTabFrame]; omega
    have h2 : F ≤ N := by
      have h3 : 1 * F ≤ (T + 1) * F := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.one_mul] at h3; dsimp only [N, bmTabN]; exact le_trans h3 (Nat.le_add_left _ _)
    exact le_trans h1 h2
  have eqInit : Emits (sbWrapAndConst Q 0 sbQInitBody) st
      (encAndListWord ((List.range Q).map fun q =>
        SATCertificate.encIffBody (encQVar p x.length m T 0 q)
          (encBoolLitWord (decide (q = 0)))))
      (Q + 1 + (0 + 1) + (Q * (2 * V + 40 + 6) + 2) + 5 + (2 * (0 + Q) + 2)) := by
    let fq : Nat → Word := fun q =>
      SATCertificate.encIffBody (encQVar p x.length m T 0 q) (encBoolLitWord (decide (q = 0)))
    have hf0 : (List.range Q).map (fun k => fq (0 + k)) = (List.range Q).map fq := by simp
    rw [← hf0]
    refine emits_wrapAndConst Q 0 sbQInitBody fq (2 * V + 40) st env.hdown env.hidx ?_
    intro q rem s hsum _ hq _ hsi hsoth
    have hscr := hsoth rScr (by decide) (by decide) (by decide) |>.trans env.hscr
    have hbase' := hsoth rBase (by decide) (by decide) (by decide) |>.trans env.hbase
    have h := emits_offsetVar (qVarCfg false 0 .idx) (by dsimp [qVarCfg]; decide) s hscr
    have hval : offsetVal s (qVarCfg false 0 .idx) = sliceBase m F 0 + q := by
      simp [offsetVal, qVarCfg, idxModeVal, hbase', hsi, F]
    rw [hval] at h
    have hle : sliceBase m F 0 + q ≤ N := by
      dsimp only [F, Q, N, bmTabFrame] at hsbd ⊢; omega
    have hqv : Emits (sbEmitOffsetVar (qVarCfg false 0 .idx)) s (encQVar p x.length m T 0 q) V := by
      simpa [encQVar, hval, Nat.add_assoc] using emits_weaken h (by dsimp only [V]; omega)
    have hdec : Emits (sbIfElseNonEmpty rIdx (sbEmitBoolLit true) (sbEmitBoolLit false)) s
        (encBoolLitWord (decide (q = 0))) 8 := by
      cases q with
      | zero =>
          simpa using emits_weaken (emits_ifElseNonEmpty_nil (by decide : rIdx ≠ rAcc) _ _ s _ 5
            (by simpa using hsi) (emits_boolLit true s)) (by omega)
      | succ q' =>
          simpa using emits_ifElseNonEmpty_cons (by decide : rIdx ≠ rAcc) _ _ s true
            (List.replicate q' true) _ 5 (by simpa [List.replicate_succ] using hsi)
            (emits_boolLit false s)
    simpa only [fq, sbQInitBody] using emits_weaken (emits_iff hqv hdec) (by omega)
  have ehInit : Emits (sbWrapAndFromReg rW (sbHInitBody p)) st
      (encAndListWord ((List.range W).map fun i =>
        SATCertificate.encIffBody (encHVar p x.length m T 0 i)
          (encBoolLitWord (decide (i = T)))))
      (7 * W + 5 + (W * (2 * V + 40 * N + 90 + 6) + 2) + 5 + (2 * W + 2)) := by
    refine emits_wrapAndFromReg (by decide) (by decide) (by decide) (by decide)
      (sbHInitBody p) _ (2 * V + 40 * N + 90) W st env.hw env.hdown env.hidx env.hscr ?_
    intro i rem s _ hiW _ hsi hsoth
    have hscr := hsoth rScr (by decide) (by decide) (by decide) |>.trans env.hscr
    have haux := hsoth rAux (by decide) (by decide) (by decide) |>.trans env.haux
    have hsbit := hsoth rSBit (by decide) (by decide) (by decide) |>.trans env.hsbit
    have ht' := hsoth rT (by decide) (by decide) (by decide) |>.trans env.ht
    have hbase' := hsoth rBase (by decide) (by decide) (by decide) |>.trans env.hbase
    have h := emits_offsetVar (hVarCfg p false 0 .idx) (by dsimp [hVarCfg]; decide) s hscr
    have hval : offsetVal s (hVarCfg p false 0 .idx) = sliceBase m F 0 + 2 * Q + i := by
      simp [offsetVal, hVarCfg, idxModeVal, hbase', hsi, F, Q]
    rw [hval] at h
    have hle : sliceBase m F 0 + 2 * Q + i ≤ N := by
      dsimp only [F, W, Q, N, bmTabFrame] at hsbd ⊢; omega
    have hhv : Emits (sbEmitOffsetVar (hVarCfg p false 0 .idx)) s (encHVar p x.length m T 0 i) V := by
      simpa [encHVar, hval, Nat.add_assoc] using emits_weaken h (by dsimp only [V]; omega)
    have hcmp : Emits (sbSeq1 (sbCopyWord 16 rIdx rAux rScr) (sbSeq1 (sbCopyWord 16 rT rSBit rScr)
        (sbSeq2 (sbEqLen 16 rAux rSBit rScr) (sbEmitBoolLit true) (sbEmitBoolLit false)))) s
        (encBoolLitWord (decide (i = T))) (20 * N + 30) := by
      intro acc
      let s0 := sbUpd s rAcc acc
      have hs0_scr : s0 rScr = [] := by dsimp only [s0]; rw [sbUpd_ne _ (by decide), hscr]
      have hs0_ix : s0 rIdx = List.replicate i true := by dsimp only [s0]; rw [sbUpd_ne _ (by decide), hsi]
      have hs0_aux : s0 rAux = [] := by dsimp only [s0]; rw [sbUpd_ne _ (by decide), haux]
      have eC1 := sb_copyWord (by decide : rIdx ≠ rAux) (by decide : rIdx ≠ rScr)
        (by decide : rAux ≠ rScr) s0 hs0_scr
      rw [hs0_ix, hs0_aux, List.length_replicate, List.append_nil] at eC1
      let s1 := sbUpd s0 rAux (List.replicate i true)
      have hs1_scr : s1 rScr = [] := by dsimp only [s1, s0]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), hscr]
      have hs1_t : s1 rT = List.replicate T true := by dsimp only [s1, s0]; rw [sbUpd_ne _ (by decide),
        sbUpd_ne _ (by decide), ht']
      have hs1_sb : s1 rSBit = [] := by dsimp only [s1, s0]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide),
        hsbit]
      have eC2 := sb_copyWord (by decide : rT ≠ rSBit) (by decide : rT ≠ rScr)
        (by decide : rSBit ≠ rScr) s1 hs1_scr
      rw [hs1_t, hs1_sb, List.length_replicate, List.append_nil] at eC2
      let s2 := sbUpd s1 rSBit (List.replicate T true)
      have hs2_aux : s2 rAux = List.replicate i true := by dsimp only [s2]; rw [sbUpd_ne _ (by decide)]; simp [s1]
      have hs2_sb : s2 rSBit = List.replicate T true := sbUpd_self _ _ _
      have hs2_scr : s2 rScr = [] := by dsimp only [s2, s1, s0]; rw [sbUpd_ne _ (by decide),
        sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), hscr]
      have eEq := sb_eqLen (by decide : rAux ≠ rSBit) (by decide : rAux ≠ rScr)
        (by decide : rSBit ≠ rScr) s2 hs2_scr
      rw [hs2_aux, hs2_sb, List.length_replicate, List.length_replicate] at eEq
      have hs2_rst : sbUpd (sbUpd (sbUpd s2 rAux []) rSBit []) rScr [] = s0 := by
        funext r; dsimp only [s2, s1, s0, sbUpd]
        by_cases hrc : r = rScr; · subst hrc; simp [(by decide : rScr ≠ rAcc), hscr]
        by_cases hrs : r = rSBit; · subst hrs; simp [hrc, (by decide : rSBit ≠ rAcc), hsbit]
        by_cases hra : r = rAux; · subst hra; simp [hrc, hrs, (by decide : rAux ≠ rAcc), haux]
        simp [hrc, hrs, hra]
      rw [hs2_rst] at eEq
      have hT_le_N : T ≤ N := by dsimp only [N, W, bmTabW] at hW_le_N ⊢; omega
      by_cases hiT : i = T
      · simp only [hiT, ↓reduceIte] at eEq
        have eb := emits_boolLit true s acc
        simpa [hiT] using sb_weaken (sb_seq1 eC1 (sb_seq1 eC2 (sb_seq2_0 eEq eb))) (by omega)
      · have hne : (i = T) ↔ False := iff_false_intro hiT
        simp only [hiT, ↓reduceIte] at eEq
        have eb := emits_boolLit false s acc
        simpa [hiT] using sb_weaken (sb_seq1 eC1 (sb_seq1 eC2 (sb_seq2_1 eEq eb))) (by omega)
    exact emits_weaken (emits_iff hhv hcmp) (by dsimp only [V]; omega)
  let StaticInv : SBState 16 → Prop := fun s =>
    ∀ r : Fin 16, r ≠ rDown → r ≠ rIdx → r ≠ rAcc → r ≠ rTbl → r ≠ rAux →
      r ≠ rSBit → r ≠ rSubIx → s r = st r
  have hStatic_upd : ∀ s r w, StaticInv s →
      (r = rDown ∨ r = rIdx ∨ r = rAcc ∨ r = rTbl ∨ r = rAux ∨ r = rSBit ∨ r = rSubIx) →
      StaticInv (sbUpd s r w) := by
    intro s r w hS hr r' h1 h2 h3 h4 h5 h6 h7
    have hne : r' ≠ r := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
    rw [sbUpd_ne _ hne]; exact hS r' h1 h2 h3 h4 h5 h6 h7
  have eisInit : Emits (sbEmitIsInit p) st
      (encAndListWord ((List.range W).map fun i =>
        SATCertificate.encIffBody (encIsVar p x.length m T 0 i)
          (encBoolLitWord (decide (T ≤ i ∧ i < T + x.length + m)))))
      (30 * N + W * (2 * V + 60) + 100) := by
    intro acc
    let s0 := sbUpd st rAcc acc
    have eCT := sb_copyWord (by decide : rT ≠ rTbl) (by decide : rT ≠ rScr)
      (by decide : rTbl ≠ rScr) s0 (by dsimp only [s0]; rw [sbUpd_ne _ (by decide), env.hscr])
    rw [show s0 rT = List.replicate T true by dsimp only [s0]; rw [sbUpd_ne _ (by decide), env.ht],
      show s0 rTbl = [] by dsimp only [s0]; rw [sbUpd_ne _ (by decide), env.htbl],
      List.length_replicate, List.append_nil] at eCT
    let s1 := sbUpd s0 rTbl (List.replicate T true)
    have ePX := sb_pushLenOnes (by decide : rX ≠ rAux) (by decide : rX ≠ rScr)
      (by decide : rAux ≠ rScr) s1
      (by dsimp only [s1, s0]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), env.hscr])
    rw [show s1 rX = x by dsimp only [s1, s0]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), hx],
      show s1 rAux = [] by dsimp only [s1, s0]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), env.haux],
      List.append_nil] at ePX
    let s2 := sbUpd s1 rAux (List.replicate x.length true)
    have hs2_aux : s2 rAux = List.replicate x.length true := by
      dsimp only [s2]; rw [sbUpd_self]
    have eCM := sb_copyWord (by decide : rM ≠ rAux) (by decide : rM ≠ rScr)
      (by decide : rAux ≠ rScr) s2
      (by dsimp only [s2, s1, s0]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_ne _ (by decide),
        env.hscr])
    rw [show s2 rM = List.replicate m true by dsimp only [s2, s1, s0]; rw [sbUpd_ne _ (by decide),
      sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), env.hm],
      hs2_aux, List.length_replicate, ← List.replicate_add, show m + x.length = x.length + m by omega] at eCM
    let s3 := sbUpd s2 rAux (List.replicate (x.length + m) true)
    let Inv : Nat → SBState 16 → Prop := fun k s =>
      s rTbl = List.replicate (T - k) true ∧
      s rAux = List.replicate (x.length + m - (k - T)) true ∧
      s rSBit = [] ∧ s rSubIx = [] ∧ StaticInv s
    have hStatic_s3 : StaticInv s3 := by
      intro r h1 h2 h3 h4 h5 _ _; dsimp only [s3, s2, s1, s0]
      rw [sbUpd_ne _ h5, sbUpd_ne _ h5, sbUpd_ne _ h4, sbUpd_ne _ h3]
    have hInv3 : Inv 0 s3 := by
      refine ⟨?_, ?_, ?_, ?_, hStatic_s3⟩
      · dsimp only [s3, s2, s1]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_self]; simp
      · dsimp only [s3]; rw [sbUpd_self]; simp
      · dsimp only [s3, s2, s1, s0]
        rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), env.hsbit]
      · dsimp only [s3, s2, s1, s0]
        rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_ne _ (by decide),
          env.hsubix]
    have hs3_w : s3 rW = List.replicate W true :=
      (hStatic_s3 rW (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans env.hw
    have hs3_d : s3 rDown = [] := by
      dsimp only [s3, s2, s1, s0]
      rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), env.hdown]
    have hs3_i : s3 rIdx = [] := by
      dsimp only [s3, s2, s1, s0]
      rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), env.hidx]
    have hs3_scr : s3 rScr = [] :=
      (hStatic_s3 rScr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        env.hscr
    let bdI := 2 * V + 50
    obtain ⟨sFin, eLoop, hInvFin⟩ := emits_wrapAndFromRegInv (sbIsInitBody p)
      (fun i => SATCertificate.encIffBody (encIsVar p x.length m T 0 i)
        (encBoolLitWord (decide (T ≤ i ∧ i < T + x.length + m))))
      bdI W Inv
      (fun k s r w hr h => by
        refine ⟨?_, ?_, ?_, ?_, hStatic_upd s r w h.2.2.2.2 (by rcases hr with rfl|rfl|rfl <;> simp)⟩
        · rcases hr with rfl|rfl|rfl <;> rw [sbUpd_ne _ (by decide), h.1]
        · rcases hr with rfl|rfl|rfl <;> rw [sbUpd_ne _ (by decide), h.2.1]
        · rcases hr with rfl|rfl|rfl <;> rw [sbUpd_ne _ (by decide), h.2.2.1]
        · rcases hr with rfl|rfl|rfl <;> rw [sbUpd_ne _ (by decide), h.2.2.2.1])
      (fun k rem s acc' hsum hkW hk hsd hsi => by
        obtain ⟨htbl', haux', hsbit', hsubix', hS⟩ := hk
        have mkIff : ∀ (s1 : SBState 16) (b : Bool),
            s1 rBase = List.replicate (sliceBase m F 0) true → s1 rW = List.replicate W true →
            s1 rIdx = List.replicate k true → s1 rScr = [] →
            SB (sbEmitIff (sbEmitOffsetVar (isVarCfg p false .idx)) (sbEmitBoolLit b))
              (sbUpd s1 rAcc acc') 0
              (sbUpd s1 rAcc ((SATCertificate.encIffBody (encIsVar p x.length m T 0 k)
                (encBoolLitWord b)).reverse ++ acc')) (2 * V + 40) := by
          intro s1 b hb' hw' hi' hs'
          have h := emits_offsetVar (isVarCfg p false .idx) (by dsimp [isVarCfg]; decide) s1 hs'
          have hval : offsetVal s1 (isVarCfg p false .idx) = sliceBase m F 0 + 2 * Q + W + k := by
            simp [offsetVal, isVarCfg, idxModeVal, hb', hw', hi', F, Q]
          rw [hval] at h
          have hle : sliceBase m F 0 + 2 * Q + W + k ≤ N := by
            dsimp only [F, W, Q, N, bmTabFrame] at hsbd ⊢; omega
          have he : Emits (sbEmitOffsetVar (isVarCfg p false .idx)) s1 (encIsVar p x.length m T 0 k) V :=
            emits_weaken (by simpa [encIsVar, Nat.add_assoc, W] using h) (by dsimp only [V]; omega)
          exact sb_weaken (emits_iff he (emits_boolLit b s1) acc') (by omega)
        by_cases hkT : k < T
        · have hpop : (sbUpd s rAcc acc') rTbl = true :: List.replicate (T - (k + 1)) true := by
            rw [sbUpd_ne _ (by decide), htbl', show T - k = (T - (k + 1)) + 1 by omega, List.replicate_succ]
          let s' := sbUpd s rTbl (List.replicate (T - (k + 1)) true)
          have hdec : decide (T ≤ k ∧ k < T + x.length + m) = false := decide_eq_false (by omega)
          have hb := mkIff s' false
            (by
              dsimp only [s']; rw [sbUpd_ne _ (by decide)]
              exact (hS rBase (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) 
                (by decide)).trans env.hbase)
            (by
              dsimp only [s']; rw [sbUpd_ne _ (by decide)]
              exact (hS rW (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) 
                (by decide)).trans env.hw)
            (by dsimp only [s']; rw [sbUpd_ne _ (by decide), hsi])
            (by
              dsimp only [s']; rw [sbUpd_ne _ (by decide)]
              exact (hS rScr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) 
                (by decide)).trans env.hscr)
          dsimp only [s'] at hb
          rw [sbUpd_comm s (by decide : rTbl ≠ rAcc) _ acc'] at hb
          rw [show encBoolLitWord false = encBoolLitWord (decide (T ≤ k ∧ k < T + x.length + m)) by
            rw [hdec]] at hb
          refine ⟨s', sb_weaken (sb_ifPop_true hpop hb) (by dsimp only [bdI]; omega),
            by dsimp only [s']; rw [sbUpd_ne _ (by decide), hsd],
            by dsimp only [s']; rw [sbUpd_ne _ (by decide), hsi],
            sbUpd_self _ _ _, ?_, ?_, ?_, hStatic_upd s rTbl _ hS (by simp)⟩
          · dsimp only [s']; rw [sbUpd_ne _ (by decide), haux', show k - T = 0 by omega, show k + 1 - T = 0 by omega]
          · dsimp only [s']; rw [sbUpd_ne _ (by decide), hsbit']
          · dsimp only [s']; rw [sbUpd_ne _ (by decide), hsubix']
        · have hpopT : (sbUpd s rAcc acc') rTbl = [] := by
            rw [sbUpd_ne _ (by decide), htbl', show T - k = 0 by omega]; rfl
          by_cases hkM : k < T + x.length + m
          · have hpopA : (sbUpd s rAcc acc') rAux =
                true :: List.replicate (x.length + m - (k + 1 - T)) true := by
              rw [sbUpd_ne _ (by decide), haux',
                show x.length + m - (k - T) = (x.length + m - (k + 1 - T)) + 1 by omega,
                List.replicate_succ]
            let s' := sbUpd s rAux (List.replicate (x.length + m - (k + 1 - T)) true)
            have hdec : decide (T ≤ k ∧ k < T + x.length + m) = true := decide_eq_true ⟨by omega, hkM⟩
            have hb := mkIff s' true
              (by
                dsimp only [s']; rw [sbUpd_ne _ (by decide)]
                exact (hS rBase (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) 
                  (by decide)).trans env.hbase)
              (by
                dsimp only [s']; rw [sbUpd_ne _ (by decide)]
                exact (hS rW (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) 
                  (by decide)).trans env.hw)
              (by dsimp only [s']; rw [sbUpd_ne _ (by decide), hsi])
              (by
                dsimp only [s']; rw [sbUpd_ne _ (by decide)]
                exact (hS rScr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) 
                  (by decide)).trans env.hscr)
            dsimp only [s'] at hb
            rw [sbUpd_comm s (by decide : rAux ≠ rAcc) _ acc'] at hb
            rw [show encBoolLitWord true = encBoolLitWord (decide (T ≤ k ∧ k < T + x.length + m)) by
              rw [hdec]] at hb
            refine ⟨s', sb_weaken (sb_ifPop_empty hpopT (sb_ifPop_true hpopA hb))
                (by dsimp only [bdI]; omega),
              by dsimp only [s']; rw [sbUpd_ne _ (by decide), hsd],
              by dsimp only [s']; rw [sbUpd_ne _ (by decide), hsi],
              ?_, sbUpd_self _ _ _, ?_, ?_, hStatic_upd s rAux _ hS (by simp)⟩
            · dsimp only [s']; rw [sbUpd_ne _ (by decide), htbl', show T - k = 0 by omega, show T - (k + 1) = 0 by
              omega]
            · dsimp only [s']; rw [sbUpd_ne _ (by decide), hsbit']
            · dsimp only [s']; rw [sbUpd_ne _ (by decide), hsubix']
          · have hpopA : (sbUpd s rAcc acc') rAux = [] := by
              rw [sbUpd_ne _ (by decide), haux', show x.length + m - (k - T) = 0 by omega]; rfl
            have hdec : decide (T ≤ k ∧ k < T + x.length + m) = false := decide_eq_false (by omega)
            have hb := mkIff s false
              ((hS rBase (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) 
                  (by decide)).trans env.hbase)
              ((hS rW (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
                env.hw)
              hsi
              ((hS rScr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
                env.hscr)
            rw [show encBoolLitWord false = encBoolLitWord (decide (T ≤ k ∧ k < T + x.length + m)) by
              rw [hdec]] at hb
            refine ⟨s, sb_weaken (sb_ifPop_empty hpopT (sb_ifPop_empty hpopA hb))
                (by dsimp only [bdI]; omega),
              hsd, hsi, ?_, ?_, hsbit', hsubix', hS⟩
            · rw [htbl', show T - k = 0 by omega, show T - (k + 1) = 0 by omega]
            · rw [haux', show x.length + m - (k - T) = 0 by omega, show x.length + m - (k + 1 - T) = 0 by omega]
      ) s3 hs3_w hs3_d hs3_i hs3_scr hInv3 acc
    have heq_fin : sbUpd (sbUpd (sbUpd sFin rDown []) rIdx []) rAcc
        ((encAndListWord ((List.range W).map fun i => SATCertificate.encIffBody (encIsVar p x.length m T 0 i)
          (encBoolLitWord (decide (T ≤ i ∧ i < T + x.length + m))))).reverse ++ acc) =
        sbUpd st rAcc
          ((encAndListWord ((List.range W).map fun i => SATCertificate.encIffBody (encIsVar p x.length m T 0 i)
            (encBoolLitWord (decide (T ≤ i ∧ i < T + x.length + m))))).reverse ++ acc) := by
      obtain ⟨htF, haF, hsbF, hsiF, hSF⟩ := hInvFin
      have hT0 : T - W = 0 := by dsimp only [W, bmTabW]; omega
      have hA0 : x.length + m - (W - T) = 0 := by dsimp only [W, bmTabW]; omega
      funext r; dsimp only [sbUpd]
      by_cases ha : r = rAcc; · subst ha; simp
      by_cases hi : r = rIdx; · subst hi; simp [ha, env.hidx]
      by_cases hd : r = rDown; · subst hd; simp [ha, hi, env.hdown]
      by_cases ht : r = rTbl; · subst ht; simp [ha, hi, hd, htF, hT0, env.htbl]
      by_cases hx' : r = rAux; · subst hx'; simp [ha, hi, hd, haF, hA0, env.haux]
      by_cases hs' : r = rSBit; · subst hs'; simp [ha, hi, hd, hsbF, env.hsbit]
      by_cases hsu : r = rSubIx; · subst hsu; simp [ha, hi, hd, hsiF, env.hsubix]
      simp [ha, hi, hd, hSF r hd hi ha ht hx' hs' hsu]
    rw [heq_fin] at eLoop
    have hsum_le : T + x.length + m ≤ W := by dsimp only [W, bmTabW]; omega
    have hmul : W * (bdI + 6) ≤ W * (2 * V + 60) :=
      Nat.mul_le_mul_left _ (by dsimp only [bdI]; omega)
    exact sb_weaken (sb_seq1 eCT (sb_seq1 ePX (sb_seq1 eCM eLoop)))
      (by omega)
  have ebInit : Emits (sbEmitBInit p) st
      (encAndListWord ((List.range W).map fun i =>
        SATCertificate.encIffBody (encBVar p x.length m T 0 i) (encInitBitWord x m T i)))
      (30 * N + W * (4 * V + 90) + 120) := by
    intro acc
    let s0 := sbUpd st rAcc acc
    have eCT := sb_copyWord (by decide : rT ≠ rTbl) (by decide : rT ≠ rScr)
      (by decide : rTbl ≠ rScr) s0 (by dsimp only [s0]; rw [sbUpd_ne _ (by decide), env.hscr])
    rw [show s0 rT = List.replicate T true by dsimp only [s0]; rw [sbUpd_ne _ (by decide), env.ht],
      show s0 rTbl = [] by dsimp only [s0]; rw [sbUpd_ne _ (by decide), env.htbl],
      List.length_replicate, List.append_nil] at eCT
    let s1 := sbUpd s0 rTbl (List.replicate T true)
    have eCX := sb_copyWord (by decide : rX ≠ rAux) (by decide : rX ≠ rScr)
      (by decide : rAux ≠ rScr) s1
      (by dsimp only [s1, s0]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), env.hscr])
    rw [show s1 rX = x by dsimp only [s1, s0]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), hx],
      show s1 rAux = [] by dsimp only [s1, s0]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), env.haux],
      List.append_nil] at eCX
    let s2 := sbUpd s1 rAux x
    have eCM := sb_copyWord (by decide : rM ≠ rSBit) (by decide : rM ≠ rScr)
      (by decide : rSBit ≠ rScr) s2
      (by dsimp only [s2, s1, s0]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_ne _ (by decide),
        env.hscr])
    rw [show s2 rM = List.replicate m true by dsimp only [s2, s1, s0]; rw [sbUpd_ne _ (by decide),
      sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), env.hm],
      show s2 rSBit = [] by dsimp only [s2, s1, s0]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide),
        sbUpd_ne _ (by decide), env.hsbit],
      List.length_replicate, List.append_nil] at eCM
    let s3 := sbUpd s2 rSBit (List.replicate m true)
    let BInv : Nat → SBState 16 → Prop := fun k s =>
      s rTbl = List.replicate (T - k) true ∧
      s rAux = x.drop (k - T) ∧
      s rSBit = List.replicate (m - (k - (T + x.length))) true ∧
      s rSubIx = List.replicate (min (k - (T + x.length)) m) true ∧
      StaticInv s
    have hStatic_s3 : StaticInv s3 := by
      intro r h1 h2 h3 h4 h5 h6 _; dsimp only [s3, s2, s1, s0]
      rw [sbUpd_ne _ h6, sbUpd_ne _ h5, sbUpd_ne _ h4, sbUpd_ne _ h3]
    have hBInv3 : BInv 0 s3 := by
      refine ⟨?_, ?_, ?_, ?_, hStatic_s3⟩
      · dsimp only [s3, s2, s1]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_self]; simp
      · dsimp only [s3, s2]; rw [sbUpd_ne _ (by decide), sbUpd_self]; simp
      · dsimp only [s3]; rw [sbUpd_self]; simp
      · dsimp only [s3, s2, s1, s0]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_ne _ (by decide),
        sbUpd_ne _ (by decide), env.hsubix]; simp
    have hs3_w : s3 rW = List.replicate W true :=
      (hStatic_s3 rW (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans env.hw
    have hs3_d : s3 rDown = [] := by
      dsimp only [s3, s2, s1, s0]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_ne _ (by decide),
        sbUpd_ne _ (by decide), env.hdown]
    have hs3_i : s3 rIdx = [] := by
      dsimp only [s3, s2, s1, s0]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_ne _ (by decide),
        sbUpd_ne _ (by decide), env.hidx]
    have hs3_scr : s3 rScr = [] :=
      (hStatic_s3 rScr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        env.hscr
    let bdB := 4 * V + 70
    obtain ⟨sFin, eLoop, hBInvFin⟩ := emits_wrapAndFromRegInv (sbBInitBody p)
      (fun i => SATCertificate.encIffBody (encBVar p x.length m T 0 i) (encInitBitWord x m T i))
      bdB W BInv
      (fun k s r w hr h => by
        refine ⟨?_, ?_, ?_, ?_, hStatic_upd s r w h.2.2.2.2 (by rcases hr with rfl|rfl|rfl <;> simp)⟩
        · rcases hr with rfl|rfl|rfl <;> rw [sbUpd_ne _ (by decide), h.1]
        · rcases hr with rfl|rfl|rfl <;> rw [sbUpd_ne _ (by decide), h.2.1]
        · rcases hr with rfl|rfl|rfl <;> rw [sbUpd_ne _ (by decide), h.2.2.1]
        · rcases hr with rfl|rfl|rfl <;> rw [sbUpd_ne _ (by decide), h.2.2.2.1])
      (fun k rem s acc' hsum hkW hk hsd hsi => by
        obtain ⟨htbl', haux', hsbit', hsubix', hS⟩ := hk
        have mkB : ∀ (s1 : SBState 16), s1 rBase = List.replicate (sliceBase m F 0) true →
            s1 rW = List.replicate W true → s1 rIdx = List.replicate k true → s1 rScr = [] →
            Emits (sbEmitOffsetVar (bVarCfg p false .idx)) s1 (encBVar p x.length m T 0 k) V := by
          intro s1 hb' hw' hi' hs'
          have h := emits_offsetVar (bVarCfg p false .idx) (by dsimp [bVarCfg]; decide) s1 hs'
          have hval : offsetVal s1 (bVarCfg p false .idx) = sliceBase m F 0 + 2 * Q + 2 * W + k := by
            simp [offsetVal, bVarCfg, idxModeVal, hb', hw', hi', F, Q]
          rw [hval] at h
          have hle : sliceBase m F 0 + 2 * Q + 2 * W + k ≤ N := by
            dsimp only [F, W, Q, N, bmTabFrame] at hsbd ⊢; omega
          exact emits_weaken (by simpa [encBVar, hval, Nat.add_assoc, W] using h) (by dsimp only [V]; omega)
        by_cases hkT : k < T
        · have hpop : (sbUpd s rAcc acc') rTbl = true :: List.replicate (T - (k + 1)) true := by
            rw [sbUpd_ne _ (by decide), htbl', show T - k = (T - (k + 1)) + 1 by omega, List.replicate_succ]
          let s' := sbUpd s rTbl (List.replicate (T - (k + 1)) true)
          have hb := emits_iff
            (mkB s' (by
              dsimp only [s']; rw [sbUpd_ne _ (by decide)]
              exact (hS rBase (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) 
                (by decide)).trans env.hbase)
              (by
                dsimp only [s']; rw [sbUpd_ne _ (by decide)]
                exact (hS rW (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) 
                  (by decide)).trans env.hw)
              (by dsimp only [s']; rw [sbUpd_ne _ (by decide), hsi])
              (by
                dsimp only [s']; rw [sbUpd_ne _ (by decide)]
                exact (hS rScr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) 
                  (by decide)).trans env.hscr))
            (emits_const [false, false] s') acc'
          dsimp only [s'] at hb
          rw [sbUpd_comm s (by decide : rTbl ≠ rAcc) _ acc'] at hb
          have hbit : encInitBitWord x m T k = [false, false] := by simp [encInitBitWord, hkT]
          rw [show SATCertificate.encIffBody (encBVar p x.length m T 0 k) [false, false] =
              SATCertificate.encIffBody (encBVar p x.length m T 0 k) (encInitBitWord x m T k) by
                rw [hbit]] at hb
          refine ⟨s', sb_weaken (sb_ifPop_true hpop hb)
              (by dsimp only [bdB]; simp only [List.length_cons, List.length_nil]; omega),
            by dsimp only [s']; rw [sbUpd_ne _ (by decide), hsd],
            by dsimp only [s']; rw [sbUpd_ne _ (by decide), hsi],
            sbUpd_self _ _ _,
            by dsimp only [s']; rw [sbUpd_ne _ (by decide), haux', show k - T = 0 by omega, show k + 1 - T = 0 by
              omega],
            by dsimp only [s']; rw [sbUpd_ne _ (by decide), hsbit', show k - (T + x.length) = 0 by omega,
              show k + 1 - (T + x.length) = 0 by omega],
            by dsimp only [s']; rw [sbUpd_ne _ (by decide), hsubix', show k - (T + x.length) = 0 by omega,
              show k + 1 - (T + x.length) = 0 by omega],
            hStatic_upd s rTbl _ hS (by simp)⟩
        · have hpopT : (sbUpd s rAcc acc') rTbl = [] := by
            rw [sbUpd_ne _ (by decide), htbl', show T - k = 0 by omega]; rfl
          by_cases hkX : k < T + x.length
          · have hdrop := word_drop_getD_cons x (k - T) (by omega)
            have hpopA : (sbUpd s rAcc acc') rAux = x[k - T]?.getD false :: x.drop (k + 1 - T) := by
              rw [sbUpd_ne _ (by decide), haux', hdrop, show k - T + 1 = k + 1 - T by omega]
            let s' := sbUpd s rAux (x.drop (k + 1 - T))
            have hbit : encInitBitWord x m T k = encBoolLitWord (x[k - T]?.getD false) := by
              simp [encInitBitWord, hkT, hkX]
            have hBV := mkB s'
              (by
                dsimp only [s']; rw [sbUpd_ne _ (by decide)]
                exact (hS rBase (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) 
                  (by decide)).trans env.hbase)
              (by
                dsimp only [s']; rw [sbUpd_ne _ (by decide)]
                exact (hS rW (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) 
                  (by decide)).trans env.hw)
              (by dsimp only [s']; rw [sbUpd_ne _ (by decide), hsi])
              (by
                dsimp only [s']; rw [sbUpd_ne _ (by decide)]
                exact (hS rScr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) 
                  (by decide)).trans env.hscr)
            have hstep' : SB (sbIfPop rAux (sbIfPop rSBit (sbEmitIff (sbEmitOffsetVar (bVarCfg p false .idx))
                (sbEmitConst [false, false]))
                (sbSeq1 (sbEmitIff (sbEmitOffsetVar (bVarCfg p false .idx)) (sbEmitOffsetVar witVarCfg)) (.push
                  rSubIx true))
                (sbSeq1 (sbEmitIff (sbEmitOffsetVar (bVarCfg p false .idx)) (sbEmitOffsetVar witVarCfg)) (.push
                  rSubIx true)))
                (sbEmitIff (sbEmitOffsetVar (bVarCfg p false .idx)) (sbEmitBoolLit false))
                (sbEmitIff (sbEmitOffsetVar (bVarCfg p false .idx)) (sbEmitBoolLit true)))
                (sbUpd s rAcc acc') 0
                (sbUpd s' rAcc ((SATCertificate.encIffBody (encBVar p x.length m T 0 k) (encInitBitWord x m T
                  k)).reverse ++ acc'))
                (2 * V + 45) := by
              cases hbval : x[k - T]?.getD false
              · have hb := emits_iff hBV (emits_boolLit false s') acc'
                dsimp only [s'] at hb
                rw [sbUpd_comm s (by decide : rAux ≠ rAcc) _ acc'] at hb
                rw [hbval] at hpopA
                exact sb_weaken (sb_ifPop_false hpopA (by simpa [hbit, hbval] using hb)) (by omega)
              · have hb := emits_iff hBV (emits_boolLit true s') acc'
                dsimp only [s'] at hb
                rw [sbUpd_comm s (by decide : rAux ≠ rAcc) _ acc'] at hb
                rw [hbval] at hpopA
                exact sb_weaken (sb_ifPop_true hpopA (by simpa [hbit, hbval] using hb)) (by omega)
            refine ⟨s', sb_weaken (sb_ifPop_empty hpopT hstep') (by dsimp only [bdB]; omega),
              by dsimp only [s']; rw [sbUpd_ne _ (by decide), hsd],
              by dsimp only [s']; rw [sbUpd_ne _ (by decide), hsi],
              by dsimp only [s']; rw [sbUpd_ne _ (by decide), htbl', show T - k = 0 by omega,
                show T - (k + 1) = 0 by omega],
              sbUpd_self _ _ _,
              by dsimp only [s']; rw [sbUpd_ne _ (by decide), hsbit', show k - (T + x.length) = 0 by omega,
                show k + 1 - (T + x.length) = 0 by omega],
              by dsimp only [s']; rw [sbUpd_ne _ (by decide), hsubix', show k - (T + x.length) = 0 by omega,
                show k + 1 - (T + x.length) = 0 by omega],
              hStatic_upd s rAux _ hS (by simp)⟩
          · have hpopA : (sbUpd s rAcc acc') rAux = [] := by
              rw [sbUpd_ne _ (by decide), haux', List.drop_eq_nil_of_le (by omega)]
            by_cases hkM : k < T + x.length + m
            · have hpopS : (sbUpd s rAcc acc') rSBit =
                  true :: List.replicate (m - (k + 1 - (T + x.length))) true := by
                rw [sbUpd_ne _ (by decide), hsbit',
                  show m - (k - (T + x.length)) = (m - (k + 1 - (T + x.length))) + 1 by omega,
                  List.replicate_succ]
              let s1' := sbUpd s rSBit (List.replicate (m - (k + 1 - (T + x.length))) true)
              let s' := sbUpd s1' rSubIx (List.replicate (min (k + 1 - (T + x.length)) m) true)
              have hmin_k : min (k - (T + x.length)) m = k - (T + x.length) := Nat.min_eq_left (by omega)
              have hmin_k1 : min (k + 1 - (T + x.length)) m = k + 1 - (T + x.length) := Nat.min_eq_left (by omega)
              have hs1'_sub : s1' rSubIx = List.replicate (k - (T + x.length)) true := by
                dsimp only [s1']; rw [sbUpd_ne _ (by decide : rSubIx ≠ rSBit), hsubix', hmin_k]
              have hwit : Emits (sbEmitOffsetVar witVarCfg) s1' (encVarIdxWord (k - (T + x.length))) V := by
                have h := emits_offsetVar witVarCfg (by dsimp [witVarCfg]; decide) s1'
                  (by
                    dsimp only [s1']; rw [sbUpd_ne _ (by decide)]
                    exact (hS rScr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) 
                      (by decide)).trans env.hscr)
                have hval : offsetVal s1' witVarCfg = k - (T + x.length) := by
                  simp [offsetVal, witVarCfg, idxModeVal, hs1'_sub]
                rw [hval] at h
                have hle : k - (T + x.length) ≤ N := by
                  dsimp only [N, W, bmTabW] at hW_le_N ⊢; omega
                exact emits_weaken (by simpa [encVarIdxWord, hval] using h) (by dsimp only [V]; omega)
              have hBV := mkB s1'
                (by
                  dsimp only [s1']; rw [sbUpd_ne _ (by decide)]
                  exact (hS rBase (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) 
                    (by decide)).trans env.hbase)
                (by
                  dsimp only [s1']; rw [sbUpd_ne _ (by decide)]
                  exact (hS rW (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) 
                    (by decide)).trans env.hw)
                (by dsimp only [s1']; rw [sbUpd_ne _ (by decide), hsi])
                (by
                  dsimp only [s1']; rw [sbUpd_ne _ (by decide)]
                  exact (hS rScr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) 
                    (by decide)).trans env.hscr)
              have hbit : encInitBitWord x m T k = encVarIdxWord (k - (T + x.length)) := by
                simp [encInitBitWord, hkT, hkX, hkM]
              have eIff := emits_iff hBV hwit acc'
              rw [← hbit] at eIff
              have ep := sb_push rSubIx true (sbUpd s1' rAcc
                ((SATCertificate.encIffBody (encBVar p x.length m T 0 k) (encInitBitWord x m T k)).reverse ++ acc'))
              have hep_eq : sbUpd (sbUpd s1' rAcc
                    ((SATCertificate.encIffBody (encBVar p x.length m T 0 k) (encInitBitWord x m T k)).reverse ++
                      acc'))
                  rSubIx (true :: (sbUpd s1' rAcc
                    ((SATCertificate.encIffBody (encBVar p x.length m T 0 k) (encInitBitWord x m T k)).reverse ++
                      acc')) rSubIx) =
                  sbUpd s' rAcc
                    ((SATCertificate.encIffBody (encBVar p x.length m T 0 k) (encInitBitWord x m T k)).reverse ++
                      acc') := by
                funext r; dsimp only [s', sbUpd]
                by_cases hr : r = rSubIx
                · subst hr
                  simp only [ite_true, (by decide : rSubIx ≠ rAcc), ite_false, hs1'_sub, hmin_k1]
                  rw [show k + 1 - (T + x.length) = (k - (T + x.length)) + 1 by omega, List.replicate_succ]
                · by_cases ha : r = rAcc; · subst ha; simp [hr]
                  simp [hr, ha]
              rw [hep_eq] at ep
              dsimp only [s1'] at eIff
              rw [sbUpd_comm s (by decide : rSBit ≠ rAcc) _ acc'] at eIff
              refine ⟨s', sb_weaken (sb_ifPop_empty hpopT (sb_ifPop_empty hpopA (sb_ifPop_true hpopS
                (sb_seq1 eIff ep)))) (by dsimp only [bdB]; omega),
                by dsimp only [s', s1']; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), hsd],
                by dsimp only [s', s1']; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), hsi],
                by dsimp only [s', s1']; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), htbl',
                  show T - k = 0 by omega, show T - (k + 1) = 0 by omega],
                by dsimp only [s', s1']; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), haux',
                  List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega)],
                by dsimp only [s', s1']; rw [sbUpd_ne _ (by decide), sbUpd_self],
                sbUpd_self _ _ _,
                hStatic_upd s1' rSubIx _ (hStatic_upd s rSBit _ hS (by simp)) (by simp)⟩
            · have hpopS : (sbUpd s rAcc acc') rSBit = [] := by
                rw [sbUpd_ne _ (by decide), hsbit', show m - (k - (T + x.length)) = 0 by omega]; rfl
              have hbit : encInitBitWord x m T k = [false, false] := by simp [encInitBitWord, hkT, hkX, hkM]
              have hBV := mkB s
                ((hS rBase (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) 
                    (by decide)).trans env.hbase)
                ((hS rW (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
                  env.hw)
                hsi
                ((hS rScr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) 
                    (by decide)).trans env.hscr)
              have hb := emits_iff hBV (emits_const [false, false] s) acc'
              rw [show SATCertificate.encIffBody (encBVar p x.length m T 0 k) [false, false] =
                  SATCertificate.encIffBody (encBVar p x.length m T 0 k) (encInitBitWord x m T k) by
                    rw [hbit]] at hb
              refine ⟨s, sb_weaken (sb_ifPop_empty hpopT (sb_ifPop_empty hpopA (sb_ifPop_empty hpopS hb)))
                  (by dsimp only [bdB]; simp only [List.length_cons, List.length_nil]; omega),
                hsd, hsi,
                by rw [htbl', show T - k = 0 by omega, show T - (k + 1) = 0 by omega],
                by rw [haux', List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega)],
                by rw [hsbit', show m - (k - (T + x.length)) = 0 by omega,
                  show m - (k + 1 - (T + x.length)) = 0 by omega],
                by rw [hsubix', show min (k - (T + x.length)) m = m by omega,
                  show min (k + 1 - (T + x.length)) m = m by omega],
                hS⟩
      ) s3 hs3_w hs3_d hs3_i hs3_scr hBInv3 acc
    obtain ⟨htF, haF, hsF, hsiF, hSF⟩ := hBInvFin
    have hT0 : T - W = 0 := by dsimp only [W, bmTabW]; omega
    have hA0 : x.drop (W - T) = [] := List.drop_eq_nil_of_le (by dsimp only [W, bmTabW]; omega)
    have hS0 : m - (W - (T + x.length)) = 0 := by dsimp only [W, bmTabW]; omega
    have hSiM : min (W - (T + x.length)) m = m := Nat.min_eq_right (by dsimp only [W, bmTabW]; omega)
    let wB := encAndListWord ((List.range W).map fun i =>
      SATCertificate.encIffBody (encBVar p x.length m T 0 i) (encInitBitWord x m T i))
    let sFinPre := sbUpd (sbUpd (sbUpd sFin rDown []) rIdx []) rAcc (wB.reverse ++ acc)
    have eClrS := sb_clear rSubIx sFinPre
    have hsf_ix : (sFinPre rSubIx).length = m := by
      dsimp only [sFinPre]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_ne _ (by decide),
        hsiF, hSiM, List.length_replicate]
    rw [hsf_ix] at eClrS
    have heq_fin : sbUpd sFinPre rSubIx [] = sbUpd st rAcc (wB.reverse ++ acc) := by
      funext r; dsimp only [sFinPre, sbUpd]
      by_cases hsu : r = rSubIx; · subst hsu; simp [(by decide : rSubIx ≠ rAcc), env.hsubix]
      by_cases ha : r = rAcc; · subst ha; simp [hsu]
      by_cases hi : r = rIdx; · subst hi; simp [hsu, ha, env.hidx]
      by_cases hd : r = rDown; · subst hd; simp [hsu, ha, hi, env.hdown]
      by_cases ht : r = rTbl; · subst ht; simp [hsu, ha, hi, hd, htF, hT0, env.htbl]
      by_cases hx' : r = rAux; · subst hx'; simp [hsu, ha, hi, hd, haF, hA0, env.haux]
      by_cases hs' : r = rSBit; · subst hs'; simp [hsu, ha, hi, hd, hsF, hS0, env.hsbit]
      simp [hsu, ha, hi, hd, hSF r hd hi ha ht hx' hs' hsu]
    rw [heq_fin] at eClrS
    have hsum_le : T + x.length + m ≤ W := by dsimp only [W, bmTabW]; omega
    have hmul : W * (bdB + 6) ≤ W * (4 * V + 90) :=
      Nat.mul_le_mul_left _ (by dsimp only [bdB]; omega)
    exact sb_weaken (sb_seq1 eCT (sb_seq1 eCX (sb_seq1 eCM (sb_seq1 eLoop eClrS))))
      (by omega)
  have hall := emits_conj (emits_conj eqInit ehInit) (emits_conj eisInit ebInit)
  have h1 : Q * (2 * V + 46) ≤ 16 * Q * N ^ 2 + 166 * Q := by
    dsimp only [V]; nlinarith [hN_sq]
  have h2 : W * (2 * V + 40 * N + 96) ≤ 56 * N ^ 2 + 216 * N := by
    dsimp only [V]; nlinarith [hW_le_N, hN_sq]
  have h3 : W * (2 * V + 60) ≤ 16 * N ^ 2 + 180 * N := by
    dsimp only [V]; nlinarith [hW_le_N, hN_sq]
  have h4 : W * (4 * V + 90) ≤ 32 * N ^ 2 + 330 * N := by
    dsimp only [V]; nlinarith [hW_le_N, hN_sq]
  simpa [sbEmitInitSlice, encInitSliceWord] using
    emits_weaken hall (by
      dsimp only [bmStepSliceBound, N, Q, V] at h1 h2 h3 h4 hQ_le_N hW_le_N hN_sq hNpos ⊢
      nlinarith)


end PNP.ClockedAlternationCookLevinCompiler
