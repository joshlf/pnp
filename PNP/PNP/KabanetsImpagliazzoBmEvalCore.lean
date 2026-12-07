import PNP.UniformEPrMANearMaxBounds
import PNP.WilliamsBinaryInstantiation
import PNP.BinaryMachine

/-!
# Bounded `BinaryMachine` Evaluation and Delimited Unpairing in `ValPolyComp`

This module embeds fixed clocked `BinaryMachine.Program` simulation and `bmPairWord` delimited
unpairing into `ValPolyComp`:

* `valBmEvaluate` / `valRunBM` (`vp_valBmEvaluate`, `vp_valRunBM`): bounded `BinaryMachine`
  simulation for polynomial time `cp * (|w| + 2) ^ kp` inside `ValPolyComp`.
* `valUnaryMul` / `valUnaryPow` / `valUnaryMulConst`: unary spine arithmetic inside `ValPolyComp`.
* `valUnpairDelim` (`valUnpairDelim_bmPairWord`, `vp_valUnpairDelim`): unpairs `bmPairWord x y`
  into `.cons (wordToVal x) (wordToVal y)` inside `ValPolyComp`.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.KabanetsImpagliazzoBmEvalCore

open PNP.UniformEPrMANearMaxVM
open PNP.UniformEPrMANearMaxCore
open PNP.UniformEPrMANearMaxShamir
open PNP.UniformEPrMANearMaxCheck
open PNP.UniformEPrMANearMaxBounds

section BmInVal

private theorem valSpineLen_valAppend (xs ys : Val) :
    valSpineLen (valAppend xs ys) = valSpineLen xs + valSpineLen ys := by
  have hrev_app : ∀ a b : Val,
      valSpineLen (valRevAppend a b) = valSpineLen a + valSpineLen b := by
    intro a; induction a with
    | nil => intro b; simp [valRevAppend, valFoldAux, valSpineLen]
    | cons h t _ iht =>
        intro b
        have := iht (.cons h b)
        simp only [valRevAppend, valFoldAux, valFst, valSnd, valSpineLen] at this ⊢
        omega
  have h0 := hrev_app (valRev xs) ys
  have h1 := hrev_app xs .nil
  dsimp only [valRev, valAppend, valSpineLen] at h0 h1 ⊢
  omega

private theorem encSize_valAppend_le (xs ys : Val) :
    encSize (valAppend xs ys) ≤ encSize xs + encSize ys + 2 := by
  have hrev_app : ∀ a b : Val, encSize (valRevAppend a b) ≤ encSize a + encSize b := by
    intro a; induction a with
    | nil => intro b; simp [valRevAppend, valFoldAux, encSize]
    | cons h t _ iht =>
        intro b
        have := iht (.cons h b)
        simp only [valRevAppend, valFoldAux, valFst, valSnd, encSize] at this ⊢
        omega
  have h0 := hrev_app (valRev xs) ys
  have h1 := hrev_app xs .nil
  dsimp only [valRev, valAppend] at h0 h1 ⊢
  simp only [encSize] at h1
  omega

private theorem encSize_valListGetDN_le (xs idx d : Val) :
    encSize (valListGetDN xs idx d) ≤ max (encSize xs) (encSize d) := by
  have hgen : ∀ (zs cur res : Val),
      encSize (valSnd (valFoldAux (fun a =>
        let h := valFst a; let ac := valFst (valSnd a); let tIdx := valSnd (valSnd a)
        .cons (valNatSucc (valFst ac))
          (match valNatEq (.cons (valFst ac) tIdx) with | .nil => valSnd ac | .cons _ _ => h))
        zs (.cons cur res) idx)) ≤ max (encSize zs) (encSize res) := by
    intro zs; induction zs with
    | nil => intro cur res; simp [valFoldAux, valSnd]
    | cons z zs _ ihz =>
        intro cur res
        change encSize (valSnd (valFoldAux _ zs
          (.cons (valNatSucc cur)
            (match valNatEq (.cons cur idx) with | .nil => res | .cons _ _ => z)) idx)) ≤ _
        have h1 := ihz (valNatSucc cur)
          (match valNatEq (.cons cur idx) with | .nil => res | .cons _ _ => z)
        have hm : encSize (match valNatEq (.cons cur idx) with | .nil => res | .cons _ _ => z) ≤
            max (encSize z) (encSize res) := by
          cases valNatEq (.cons cur idx) <;> simp
        have hsz : encSize zs ≤ encSize (.cons z zs) ∧ encSize z ≤ encSize (.cons z zs) := by
          simp [encSize]; omega
        omega
  exact hgen xs .nil d

/-- Canonical `Val` encoding of a `BinaryMachine.Symbol`: `none ↦ .nil`, `some b ↦ .cons .nil (boolToVal b)`. -/
def symToVal : BinaryMachine.Symbol → Val
  | none => .nil
  | some b => .cons .nil (boolToVal b)

/-- Canonical `Val` encoding of an `Option BinaryMachine.Instruction`. -/
def optInsToVal : Option BinaryMachine.Instruction → Val
  | none => .nil
  | some (q', op) => .cons .nil (.cons (natToVal q') (natToVal op))

/-- Canonical `Val` encoding of one transition row `(none, some false, some true)`. -/
def rowToVal (row : List BinaryMachine.Instruction) : Val :=
  .cons (optInsToVal row[0]?) (.cons (optInsToVal row[1]?) (optInsToVal row[2]?))

/-- Canonical `Val` encoding of a fixed `BinaryMachine.Program`. -/
def progToVal (p : BinaryMachine.Program) : Val :=
  listToVal rowToVal p

private def wordToSymsStep (a : Val) : Val :=
  .cons (.cons .nil (valFst a)) (valFst (valSnd a))

private def valWordToSymsRev (w : Val) : Val :=
  valFoldAux wordToSymsStep w .nil .nil

/-- Map a `Word` bit list in `Val` (`wordToVal w`) to `listToVal symToVal (w.map some)`. -/
def valWordToSyms (w : Val) : Val :=
  valRev (valWordToSymsRev w)

private theorem valWordToSymsRev_word (w : Word) (acc : List BinaryMachine.Symbol) :
    valFoldAux wordToSymsStep (wordToVal w) (listToVal symToVal acc) .nil =
      listToVal symToVal ((w.map some).reverse ++ acc) := by
  induction w generalizing acc with
  | nil => simp [wordToVal, valFoldAux]
  | cons b bs ih =>
      change valFoldAux wordToSymsStep (wordToVal bs)
        (listToVal symToVal (some b :: acc)) .nil = _
      rw [ih (some b :: acc)]
      simp only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append]

/-- `valWordToSyms` agrees with `List.map some` on `wordToVal w`. -/
theorem valWordToSyms_word (w : Word) :
    valWordToSyms (wordToVal w) = listToVal symToVal (w.map some) := by
  dsimp only [valWordToSyms, valWordToSymsRev]
  change valRev (valFoldAux wordToSymsStep (wordToVal w) (listToVal symToVal []) .nil) = _
  rw [valWordToSymsRev_word w [], List.append_nil, valRev_list, List.reverse_reverse]

private theorem vp_valWordToSyms : ValPolyComp valWordToSyms := by
  unfold valWordToSyms valWordToSymsRev
  have hstep : ValPolyComp wordToSymsStep :=
    vp_pair (vp_pair (vp_const .nil) vp_fst) (vp_fstOf vp_snd)
  exact vp_comp vp_valRev
    (vp_fold_add hstep 4 1
      (fun h acc ctx => by
        dsimp only [wordToSymsStep, valFst, valSnd]
        have hh := encSize_pos h
        have hc := encSize_pos ctx
        have hm : 4 * (encSize h + encSize ctx) ≥ encSize h + 3 := by omega
        simp only [encSize, Nat.pow_one]
        omega)
      vp_id (vp_const .nil) (vp_const .nil))

/-- Build initial `BinaryMachine.Config` `(0, [], head?, tail)` in `Val` from `wordToVal w`. -/
def valBmInitial (w : Val) : Val :=
  match w with
  | .nil => .cons .nil (.cons .nil (.cons .nil .nil))
  | .cons _ _ => .cons .nil (.cons .nil (.cons (.cons .nil (valFst w)) (valWordToSyms (valSnd w))))

private theorem valBmInitial_word (w : Word) :
    valBmInitial (wordToVal w) =
      let c := BinaryMachine.initial w
      .cons (natToVal c.1) (.cons (listToVal symToVal c.2.1)
        (.cons (symToVal c.2.2.1) (listToVal symToVal c.2.2.2))) := by
  dsimp only [BinaryMachine.initial]
  cases w with
  | nil => rw [natToVal_zero]; rfl
  | cons b bs =>
      change Val.cons .nil (.cons .nil (.cons (.cons .nil (boolToVal b)) (valWordToSyms (wordToVal bs)))) = _
      rw [valWordToSyms_word, natToVal_zero]; rfl

private theorem vp_valBmInitial : ValPolyComp valBmInitial :=
  vp_ite vp_id
    (vp_pair (vp_const .nil)
      (vp_pair (vp_const .nil)
        (vp_pair (vp_pair (vp_const .nil) vp_fst) (vp_comp vp_valWordToSyms vp_snd))))
    (vp_const (.cons .nil (.cons .nil (.cons .nil .nil))))

/-- Look up instruction `(q', op)` inside `progVal` at state `q` and symbol `s`. -/
def valBmLookup (progVal q s : Val) : Val :=
  let row := valListGetDN progVal q (.cons .nil (.cons .nil .nil))
  match s with
  | .nil => valFst row
  | .cons _ _ =>
      match valSnd s with
      | .nil => valFst (valSnd row)
      | .cons _ _ => valSnd (valSnd row)

private theorem valBmLookup_eq (p : BinaryMachine.Program) (q : Nat) (s : BinaryMachine.Symbol) :
    valBmLookup (progToVal p) (natToVal q) (symToVal s) = optInsToVal (BinaryMachine.lookup p q s) := by
  dsimp only [valBmLookup, progToVal]
  rw [show (.cons .nil (.cons .nil .nil) : Val) = rowToVal [] from rfl, valListGetDN_list rowToVal p q []]
  dsimp only [BinaryMachine.lookup]
  cases hq : p[q]? with
  | none =>
      have hqd : p.getD q [] = [] := by simp [List.getD_eq_getElem?_getD, hq]
      rw [hqd]
      cases s with
      | none => rfl
      | some b => cases b <;> rfl
  | some row =>
      have hqd : p.getD q [] = row := by simp [List.getD_eq_getElem?_getD, hq]
      rw [hqd]
      cases s with
      | none => rfl
      | some b => cases b <;> rfl

private theorem encSize_valBmLookup_le (progVal q s : Val) :
    encSize (valBmLookup progVal q s) ≤ max (encSize progVal) 5 := by
  have hdn := encSize_valListGetDN_le progVal q (.cons .nil (.cons .nil .nil))
  have h5 : encSize (Val.cons .nil (.cons .nil .nil)) = 5 := rfl
  rw [h5] at hdn
  dsimp only [valBmLookup]
  set row := valListGetDN progVal q (.cons .nil (.cons .nil .nil))
  have h1 : encSize (valFst row) ≤ encSize row := by
    cases row with | nil => simp [valFst, encSize] | cons _ _ => simp [valFst, encSize]; omega
  have h2 : encSize (valFst (valSnd row)) ≤ encSize row := by
    cases row with
    | nil => simp [valFst, valSnd, encSize]
    | cons _ tl =>
        cases tl with
        | nil => simp [valFst, valSnd, encSize]
        | cons _ _ => simp [valFst, valSnd, encSize]; omega
  have h3 : encSize (valSnd (valSnd row)) ≤ encSize row := by
    cases row with
    | nil => simp [valSnd, encSize]
    | cons _ tl => cases tl with | nil => simp [valSnd, encSize] | cons _ _ => simp [valSnd, encSize]; omega
  cases s with
  | nil => exact le_trans h1 hdn
  | cons _ b =>
      change encSize (match b with | .nil => valFst (valSnd row) | .cons _ _ => valSnd (valSnd row)) ≤ _
      cases b with
      | nil => exact le_trans h2 hdn
      | cons _ _ => exact le_trans h3 hdn

private theorem vp_valBmLookup :
    ValPolyComp (fun a => valBmLookup (valFst a) (valFst (valSnd a)) (valSnd (valSnd a))) :=
  vp_let (vp_map3 vp_valListGetDN vp_fst vp_p2 (vp_const (.cons .nil (.cons .nil .nil))))
    (vp_ite (vp_sndOf (vp_sndOf (vp_sndOf vp_id)))
      (vp_ite (vp_sndOf (vp_sndOf (vp_sndOf (vp_sndOf vp_id))))
        (vp_sndOf (vp_sndOf vp_fst))
        (vp_fstOf (vp_sndOf vp_fst)))
      (vp_fstOf vp_fst))

/-- Execute a single opcode `op` (`1..5`) on tape `(.cons L (.cons h R))`, returning `.cons .nil t'` or `.nil`. -/
def valBmAction (op tape : Val) : Val :=
  let L := valFst tape
  let h := valFst (valSnd tape)
  let R := valSnd (valSnd tape)
  match valNatEq (.cons op (natToVal 1)) with
  | .nil =>
      match valNatEq (.cons op (natToVal 2)) with
      | .nil =>
          match valNatEq (.cons op (natToVal 3)) with
          | .nil =>
              match valNatEq (.cons op (natToVal 4)) with
              | .nil =>
                  match valNatEq (.cons op (natToVal 5)) with
                  | .nil => .nil
                  | .cons _ _ => .cons .nil (.cons L (.cons (symToVal (some true)) R))
              | .cons _ _ => .cons .nil (.cons L (.cons (symToVal (some false)) R))
          | .cons _ _ => .cons .nil (.cons L (.cons .nil R))
      | .cons _ _ => .cons .nil (.cons (.cons h L) (.cons (valFst R) (valSnd R)))
  | .cons _ _ => .cons .nil (.cons (valSnd L) (.cons (valFst L) (.cons h R)))

private def tapeToVal (t : BinaryMachine.TapeData) : Val :=
  .cons (listToVal symToVal t.1) (.cons (symToVal t.2.1) (listToVal symToVal t.2.2))

private theorem valBmAction_eq (op : Nat) (t : BinaryMachine.TapeData) :
    valBmAction (natToVal op) (tapeToVal t) = optToVal tapeToVal (BinaryMachine.action op t) := by
  have hf_sym : ∀ (xs : List BinaryMachine.Symbol),
      valFst (listToVal symToVal xs) = symToVal (xs.head?.getD none) := fun xs => by
    cases xs <;> rfl
  have hs_sym : ∀ (xs : List BinaryMachine.Symbol),
      valSnd (listToVal symToVal xs) = listToVal symToVal xs.tail := fun xs => by
    cases xs <;> rfl
  have hL : valFst (tapeToVal t) = listToVal symToVal t.1 := rfl
  have hH : valFst (valSnd (tapeToVal t)) = symToVal t.2.1 := rfl
  have hR : valSnd (valSnd (tapeToVal t)) = listToVal symToVal t.2.2 := rfl
  unfold valBmAction
  rw [hL, hH, hR, valNatEq_nat]
  by_cases h1 : op = 1
  · subst h1
    simp only [decide_true, boolToVal, BinaryMachine.action, BinaryMachine.left, ↓reduceIte,
      optToVal, tapeToVal]
    rw [hf_sym, hs_sym]; rfl
  · simp only [h1, decide_false, boolToVal, valNatEq_nat]
    by_cases h2 : op = 2
    · subst h2
      simp only [decide_true, boolToVal, BinaryMachine.action, BinaryMachine.right, ↓reduceIte,
        optToVal, tapeToVal]
      rw [hf_sym, hs_sym]; rfl
    · simp only [h2, decide_false, boolToVal, valNatEq_nat]
      by_cases h3 : op = 3
      · subst h3; simp [BinaryMachine.action, BinaryMachine.write, optToVal, tapeToVal, symToVal]
      · simp only [h3, decide_false, boolToVal, valNatEq_nat]
        by_cases h4 : op = 4
        · subst h4; simp [BinaryMachine.action, BinaryMachine.write, optToVal, tapeToVal]
        · simp only [h4, decide_false, boolToVal, valNatEq_nat]
          by_cases h5 : op = 5
          · subst h5; simp [BinaryMachine.action, BinaryMachine.write, optToVal, tapeToVal]
          · simp [BinaryMachine.action, h1, h2, h3, h4, h5, boolToVal, optToVal]

private theorem vp_valBmAction :
    ValPolyComp (fun a => valBmAction (valFst a) (valSnd a)) :=
  vp_ite (vp_map2 vp_valNatEq vp_fst (vp_const (natToVal 1)))
    (vp_pair (vp_const .nil)
      (vp_pair (vp_sndOf (vp_fstOf vp_snd))
        (vp_pair (vp_fstOf (vp_fstOf vp_snd))
          (vp_pair (vp_fstOf (vp_sndOf vp_snd)) (vp_sndOf (vp_sndOf vp_snd))))))
    (vp_ite (vp_map2 vp_valNatEq vp_fst (vp_const (natToVal 2)))
      (vp_pair (vp_const .nil)
        (vp_pair (vp_pair (vp_fstOf (vp_sndOf vp_snd)) (vp_fstOf vp_snd))
          (vp_pair (vp_fstOf (vp_sndOf (vp_sndOf vp_snd))) (vp_sndOf (vp_sndOf (vp_sndOf vp_snd))))))
      (vp_ite (vp_map2 vp_valNatEq vp_fst (vp_const (natToVal 3)))
        (vp_pair (vp_const .nil) (vp_pair (vp_fstOf vp_snd) (vp_pair (vp_const .nil) (vp_sndOf (vp_sndOf vp_snd)))))
        (vp_ite (vp_map2 vp_valNatEq vp_fst (vp_const (natToVal 4)))
          (vp_pair (vp_const .nil)
            (vp_pair (vp_fstOf vp_snd) (vp_pair (vp_const (symToVal (some false))) (vp_sndOf (vp_sndOf vp_snd)))))
          (vp_ite (vp_map2 vp_valNatEq vp_fst (vp_const (natToVal 5)))
            (vp_pair (vp_const .nil)
              (vp_pair (vp_fstOf vp_snd) (vp_pair (vp_const (symToVal (some true))) (vp_sndOf (vp_sndOf vp_snd)))))
            (vp_const .nil)))))

private theorem encSize_valBmAction_le (op tape hd t' : Val)
    (h : valBmAction op tape = .cons hd t') :
    encSize t' ≤ encSize tape + 8 := by
  dsimp only [valBmAction] at h
  have h1 : encSize (valFst tape) ≤ encSize tape := by
    cases tape with | nil => simp [valFst, encSize] | cons _ _ => simp [valFst, encSize]; omega
  have h2 : encSize (valFst (valSnd tape)) ≤ encSize tape := by
    cases tape with
    | nil => simp [valFst, valSnd, encSize]
    | cons _ tl =>
        cases tl with
        | nil => simp [valFst, valSnd, encSize]
        | cons _ _ => simp [valFst, valSnd, encSize]; omega
  have h3 : encSize (valSnd (valSnd tape)) ≤ encSize tape := by
    cases tape with
    | nil => simp [valSnd, encSize]
    | cons _ tl => cases tl with | nil => simp [valSnd, encSize] | cons _ _ => simp [valSnd, encSize]; omega
  have hL : encSize (valFst (valFst tape)) + encSize (valSnd (valFst tape)) ≤ encSize (valFst tape) + 1 := by
    cases valFst tape with | nil => simp [valFst, valSnd, encSize] | cons _ _ => simp [valFst, valSnd, encSize]; omega
  have hR : encSize (valFst (valSnd (valSnd tape))) + encSize (valSnd (valSnd (valSnd tape))) ≤
      encSize (valSnd (valSnd tape)) + 1 := by
    cases valSnd (valSnd tape) with
    | nil => simp [valFst, valSnd, encSize]
    | cons _ _ => simp [valFst, valSnd, encSize]; omega
  have ht_sum : encSize (valFst tape) + encSize (valFst (valSnd tape)) + encSize (valSnd (valSnd tape)) ≤
      encSize tape + 2 := by
    cases tape with
    | nil => simp [valFst, valSnd, encSize]
    | cons a b =>
        cases b with
        | nil => simp [valFst, valSnd, encSize]; omega
        | cons _ _ => simp [valFst, valSnd, encSize]; omega
  have ht_LR : encSize (valFst tape) + encSize (valSnd (valSnd tape)) ≤ encSize tape + 1 := by
    cases tape with
    | nil => simp [valFst, valSnd, encSize]
    | cons a b =>
        cases b with
        | nil => simp [valFst, valSnd, encSize]; omega
        | cons _ _ => simp [valFst, valSnd, encSize]; omega
  cases heq1 : valNatEq (.cons op (natToVal 1)) with
  | cons _ _ =>
      simp only [heq1] at h; cases h; simp only [encSize]; omega
  | nil =>
      simp only [heq1] at h
      cases heq2 : valNatEq (.cons op (natToVal 2)) with
      | cons _ _ =>
          simp only [heq2] at h; cases h; simp only [encSize]; omega
      | nil =>
          simp only [heq2] at h
          cases heq3 : valNatEq (.cons op (natToVal 3)) with
          | cons _ _ =>
              simp only [heq3] at h; cases h; simp only [encSize]; omega
          | nil =>
              simp only [heq3] at h
              cases heq4 : valNatEq (.cons op (natToVal 4)) with
              | cons _ _ =>
                  simp only [heq4] at h; cases h; simp only [encSize, symToVal, boolToVal]; omega
              | nil =>
                  simp only [heq4] at h
                  cases heq5 : valNatEq (.cons op (natToVal 5)) with
                  | cons _ _ =>
                      simp only [heq5] at h; cases h; simp only [encSize, symToVal, boolToVal, valTrue]; omega
                  | nil => simp only [heq5] at h; cases h

/-- Single `BinaryMachine.step` transition step in `Val`, leaving `cfg` unchanged when halted. -/
def valBmStep (pLenProg cfg : Val) : Val :=
  let pLen := valFst pLenProg
  let progVal := valSnd pLenProg
  let q := valFst cfg
  let tape := valSnd cfg
  let h := valFst (valSnd tape)
  let lu := valBmLookup progVal q h
  match lu with
  | .nil => cfg
  | .cons _ _ =>
      let ins := valSnd lu
      let q' := valFst ins
      let op := valSnd ins
      match valNatLt (.cons q' pLen) with
      | .nil => cfg
      | .cons _ _ =>
          let act := valBmAction op tape
          match act with
          | .nil => cfg
          | .cons _ _ => .cons q' (valSnd act)

private def cfgToVal (c : BinaryMachine.Config) : Val :=
  .cons (natToVal c.1) (tapeToVal c.2)

private theorem valBmStep_eq (p : BinaryMachine.Program) (c : BinaryMachine.Config) :
    valBmStep (.cons (natToVal p.length) (progToVal p)) (cfgToVal c) =
      cfgToVal (match BinaryMachine.step p c with | none => c | some c' => c') := by
  have h1 : valFst (Val.cons (natToVal p.length) (progToVal p)) = natToVal p.length := rfl
  have h2 : valSnd (Val.cons (natToVal p.length) (progToVal p)) = progToVal p := rfl
  have h3 : valFst (cfgToVal c) = natToVal c.1 := rfl
  have h4 : valSnd (cfgToVal c) = tapeToVal c.2 := rfl
  have h5 : valFst (valSnd (tapeToVal c.2)) = symToVal c.2.2.1 := rfl
  dsimp only [valBmStep]
  rw [h1, h2, h3, h4, h5, valBmLookup_eq p c.1 c.2.2.1]
  dsimp only [BinaryMachine.step]
  cases BinaryMachine.lookup p c.1 c.2.2.1 with
  | none => rfl
  | some ins =>
      dsimp only [optInsToVal, Option.bind_some, valFst, valSnd]
      rw [valNatLt_nat]
      by_cases hlt : ins.1 < p.length
      · simp only [hlt, decide_true, boolToVal, ↓reduceIte]
        rw [valBmAction_eq ins.2 c.2]
        cases BinaryMachine.action ins.2 c.2 with
        | none => rfl
        | some t' => rfl
      · simp [hlt, boolToVal]

private theorem vp_valBmStep :
    ValPolyComp (fun a => valBmStep (valFst a) (valSnd a)) := by
  have hlu : ValPolyComp (fun a =>
      valBmLookup (valSnd (valFst a)) (valFst (valSnd a)) (valFst (valSnd (valSnd (valSnd a))))) :=
    vp_map3 vp_valBmLookup (vp_sndOf vp_fst) (vp_fstOf vp_snd) (vp_fstOf (vp_sndOf (vp_sndOf vp_snd)))
  exact vp_let hlu
    (vp_ite vp_fst
      (vp_ite (vp_map2 vp_valNatLt (vp_fstOf (vp_sndOf vp_fst)) (vp_fstOf (vp_fstOf vp_snd)))
        (vp_let (vp_map2 vp_valBmAction (vp_sndOf (vp_sndOf vp_fst)) (vp_sndOf (vp_sndOf vp_snd)))
          (vp_ite vp_fst
            (vp_pair (vp_fstOf (vp_sndOf (vp_fstOf vp_snd))) (vp_sndOf vp_fst))
            (vp_sndOf (vp_sndOf vp_snd))))
        (vp_sndOf vp_snd))
      (vp_sndOf vp_snd))

/-- Evaluate fixed `BinaryMachine.Program` `p` for `valSpineLen fuelU` steps on `wordToVal w`,
returning `boolToVal (BinaryMachine.evaluate p w (valSpineLen fuelU) == some true)`. -/
def valBmEvaluate (p : BinaryMachine.Program) (fuelU w : Val) : Val :=
  let ctx := .cons (natToVal p.length) (progToVal p)
  let fin := valFoldAux (fun a => valBmStep (valSnd (valSnd a)) (valFst (valSnd a)))
    fuelU (valBmInitial w) ctx
  let q := valFst fin
  let tape := valSnd fin
  let h := valFst (valSnd tape)
  let lu := valBmLookup (progToVal p) q h
  match lu with
  | .nil => .nil
  | .cons _ _ =>
      match valNot (valSnd (valSnd lu)) with
      | .nil => .nil
      | .cons _ _ =>
          match h with
          | .nil => .nil
          | .cons _ _ => match valSnd h with | .nil => .nil | .cons _ _ => valTrue

/-- `valBmEvaluate p` matches `BinaryMachine.evaluate p w fuel == some true`. -/
theorem valBmEvaluate_eq (p : BinaryMachine.Program) (fuel : Nat) (w : Word) :
    valBmEvaluate p (unaryVal fuel) (wordToVal w) =
      boolToVal (BinaryMachine.evaluate p w fuel == some true) := by
  have hrun : ∀ (f : Nat) (c : BinaryMachine.Config),
      valFoldAux (fun a => valBmStep (valSnd (valSnd a)) (valFst (valSnd a)))
        (unaryVal f) (cfgToVal c) (.cons (natToVal p.length) (progToVal p)) =
      cfgToVal (BinaryMachine.boundedRun p f c).1 := by
    intro f; induction f with
    | zero => intro c; simp [unaryVal, valFoldAux, BinaryMachine.boundedRun_eq, ClockedSearch.run]
    | succ f ih =>
        intro c
        change valFoldAux _ (unaryVal f)
          (valBmStep (.cons (natToVal p.length) (progToVal p)) (cfgToVal c)) _ = _
        rw [valBmStep_eq]
        rw [ih]
        congr 1
        rw [BinaryMachine.boundedRun_eq]
        cases hs : BinaryMachine.step p c with
        | none =>
            have hb : ∀ g, (ClockedSearch.run (BinaryMachine.step p) g c).1 = c := fun g => by
              cases g with
              | zero => rfl
              | succ g' => rw [ClockedSearch.run]; simp [hs]
            rw [BinaryMachine.boundedRun_eq, hb (f + 1), hb f]
        | some c' =>
            rw [BinaryMachine.boundedRun_eq, ClockedSearch.run]; simp [hs]
  have hinit : valBmInitial (wordToVal w) = cfgToVal (BinaryMachine.initial w) := by
    simpa only [cfgToVal, tapeToVal] using valBmInitial_word w
  unfold valBmEvaluate BinaryMachine.evaluate
  dsimp only
  rw [hinit, hrun]
  set c := (BinaryMachine.boundedRun p fuel (BinaryMachine.initial w)).1
  have hq : valFst (cfgToVal c) = natToVal c.1 := rfl
  have hh : valFst (valSnd (valSnd (cfgToVal c))) = symToVal c.2.2.1 := rfl
  rw [hq, hh, valBmLookup_eq p c.1 c.2.2.1]
  dsimp only [BinaryMachine.haltOutput]
  cases BinaryMachine.lookup p c.1 c.2.2.1 with
  | none => rfl
  | some ins =>
      dsimp only [optInsToVal, Option.bind_some, valFst, valSnd]
      have hnot : valNot (natToVal ins.2) = boolToVal (decide (ins.2 = 0)) := by
        cases ins.2 with
        | zero => simp [natToVal_zero, valNot, valTrue, boolToVal]
        | succ k => rw [natToVal, natBits_pos (Nat.succ_pos k)]; rfl
      rw [hnot]
      by_cases hop : ins.2 = 0
      · simp only [hop, decide_true, boolToVal, ↓reduceIte]
        cases hs : c.2.2.1 with
        | none => rfl
        | some b => cases b <;> rfl
      · simp [hop, boolToVal]

/-- `valBmEvaluate p` is `ValPolyComp` on pairs `.cons fuelU w`. -/
theorem vp_valBmEvaluate (p : BinaryMachine.Program) :
    ValPolyComp (fun a => valBmEvaluate p (valFst a) (valSnd a)) := by
  have hstep : ValPolyComp (fun a => valBmStep (valSnd (valSnd a)) (valFst (valSnd a))) :=
    vp_map2 vp_valBmStep (vp_sndOf vp_snd) (vp_fstOf vp_snd)
  have hsz : ∀ h acc ctx : Val,
      encSize (valBmStep ctx acc) ≤
        encSize acc + 16 * (encSize h + encSize ctx) ^ 1 := by
    intro h acc ctx
    rw [Nat.pow_one]
    have hl := encSize_valBmLookup_le (valSnd ctx) (valFst acc) (valFst (valSnd (valSnd acc)))
    have hctx : encSize (valSnd ctx) ≤ encSize ctx := by
      cases ctx with | nil => simp [valSnd, encSize] | cons _ _ => simp [valSnd, encSize]
    have hacc_snd : encSize (valSnd acc) ≤ encSize acc := by
      cases acc with | nil => simp [valSnd, encSize] | cons _ _ => simp [valSnd, encSize]
    have hhh := encSize_pos h
    have hcc := encSize_pos ctx
    dsimp only [valBmStep]
    cases hlu : valBmLookup (valSnd ctx) (valFst acc) (valFst (valSnd (valSnd acc))) with
    | nil => simp only; omega
    | cons hlu0 ins =>
        change encSize (match valNatLt (.cons (valFst ins) (valFst ctx)) with
          | .nil => acc
          | .cons _ _ =>
              let act := valBmAction (valSnd ins) (valSnd acc)
              match act with
              | .nil => acc
              | .cons _ _ => .cons (valFst ins) (valSnd act)) ≤
          encSize acc + 16 * (encSize h + encSize ctx)
        have hins : encSize (valFst ins) ≤ max (encSize ctx) 5 := by
          have h1 : encSize (hlu0.cons ins) ≤ max (encSize (valSnd ctx)) 5 := hlu ▸ hl
          have h2 : encSize hlu0 ≥ 1 := encSize_pos hlu0
          have hfi : encSize (valFst ins) ≤ encSize ins := by
            cases ins with | nil => simp [valFst, encSize] | cons _ _ => simp [valFst, encSize]; omega
          simp only [encSize] at h1; omega
        cases hlt : valNatLt (.cons (valFst ins) (valFst ctx)) with
        | nil => simp only; omega
        | cons _ _ =>
            dsimp only
            cases hact : valBmAction (valSnd ins) (valSnd acc) with
            | nil => simp only; omega
            | cons hd t' =>
                have ha := encSize_valBmAction_le _ _ hd t' hact
                simp only [valSnd, encSize] at *
                omega
  have hfold : ValPolyComp (fun a =>
      valFoldAux (fun x => valBmStep (valSnd (valSnd x)) (valFst (valSnd x)))
        (valFst a) (valBmInitial (valSnd a)) (.cons (natToVal p.length) (progToVal p))) :=
    vp_fold_add hstep 16 1 hsz vp_fst (vp_comp vp_valBmInitial vp_snd)
      (vp_const (.cons (natToVal p.length) (progToVal p)))
  exact vp_let hfold
    (vp_let (vp_map3 vp_valBmLookup (vp_const (progToVal p)) (vp_fstOf vp_fst)
        (vp_fstOf (vp_sndOf (vp_sndOf vp_fst))))
      (vp_ite vp_fst
        (vp_ite (vp_comp vp_valNot (vp_sndOf (vp_sndOf vp_fst)))
          (vp_ite (vp_fstOf (vp_sndOf (vp_sndOf (vp_fstOf vp_snd))))
            (vp_ite (vp_sndOf (vp_fstOf (vp_sndOf (vp_sndOf (vp_fstOf vp_snd)))))
              (vp_const valTrue)
              (vp_const .nil))
            (vp_const .nil))
          (vp_const .nil))
        (vp_const .nil)))

/-- Unary spine multiplication: `valSpineLen (valUnaryMul u v) = valSpineLen u * valSpineLen v`. -/
def valUnaryMul (u v : Val) : Val :=
  valFoldAux (fun a => valAppend (valFst (valSnd a)) (valSnd (valSnd a))) u .nil v

/-- `valUnaryMul` produces spine length `valSpineLen u * valSpineLen v`. -/
theorem valUnaryMul_spine (u v : Val) :
    valSpineLen (valUnaryMul u v) = valSpineLen u * valSpineLen v := by
  have hgen : ∀ (xs acc : Val),
      valSpineLen (valFoldAux (fun a => valAppend (valFst (valSnd a)) (valSnd (valSnd a))) xs acc v) =
        valSpineLen acc + valSpineLen xs * valSpineLen v := by
    intro xs; induction xs with
    | nil => intro acc; simp [valFoldAux, valSpineLen]
    | cons _ t _ iht =>
        intro acc
        change valSpineLen (valFoldAux _ t (valAppend acc v) v) = _
        rw [iht, valSpineLen_valAppend, valSpineLen, Nat.add_comm 1 (valSpineLen t),
          Nat.succ_mul]
        omega
  simpa [valUnaryMul, valSpineLen] using hgen u .nil

/-- `valUnaryMul` is `ValPolyComp` on pairs `.cons u v`. -/
theorem vp_valUnaryMul : ValPolyComp (fun a => valUnaryMul (valFst a) (valSnd a)) :=
  vp_fold_add (vp_map2 vp_valAppend (vp_fstOf vp_snd) (vp_sndOf vp_snd)) 3 1
    (fun h acc ctx => by
      dsimp only [valFst, valSnd]
      have ha := encSize_valAppend_le acc ctx
      have hh := encSize_pos h; have hc := encSize_pos ctx
      rw [Nat.pow_one]
      omega)
    vp_fst (vp_const .nil) vp_snd

/-- Compute unary spine of length `(valSpineLen nU) ^ k` (`k : Nat` fixed). -/
def valUnaryPow (k : Nat) (nU : Val) : Val :=
  match k with
  | 0 => valTrue
  | k + 1 => valUnaryMul nU (valUnaryPow k nU)

/-- Repeat `u` `c` times in unary (`valSpineLen = c * valSpineLen u`). -/
def valUnaryMulConst (c : Nat) (u : Val) : Val :=
  match c with
  | 0 => .nil
  | c + 1 => valAppend u (valUnaryMulConst c u)

/-- `valUnaryMulConst c (valUnaryPow k nU)` has spine length `c * (valSpineLen nU) ^ k`. -/
theorem valUnaryPowScale_spine (c k : Nat) (nU : Val) :
    valSpineLen (valUnaryMulConst c (valUnaryPow k nU)) = c * (valSpineLen nU) ^ k := by
  have hpow : valSpineLen (valUnaryPow k nU) = (valSpineLen nU) ^ k := by
    induction k with
    | zero => simp [valUnaryPow, valTrue, boolToVal, valSpineLen]
    | succ k ih =>
        dsimp only [valUnaryPow]
        rw [valUnaryMul_spine, ih, Nat.pow_succ, Nat.mul_comm]
  have hmul : ∀ u : Val, valSpineLen (valUnaryMulConst c u) = c * valSpineLen u := by
    intro u; induction c with
    | zero => simp [valUnaryMulConst, valSpineLen]
    | succ c ih =>
        dsimp only [valUnaryMulConst]
        rw [valSpineLen_valAppend, ih, Nat.succ_mul]; omega
  rw [hmul, hpow]

/-- `fun w => valUnaryMulConst c (valUnaryPow k (.cons .nil (.cons .nil w)))` is `ValPolyComp`. -/
theorem vp_valUnaryPowScale (c k : Nat) :
    ValPolyComp (fun w => valUnaryMulConst c (valUnaryPow k (.cons .nil (.cons .nil w)))) := by
  have hp : ValPolyComp (fun nU => valUnaryPow k nU) := by
    induction k with
    | zero => exact vp_const valTrue
    | succ k ih => exact vp_map2 vp_valUnaryMul vp_id ih
  have hm : ValPolyComp (fun u => valUnaryMulConst c u) := by
    induction c with
    | zero => exact vp_const .nil
    | succ c ih => exact vp_map2 vp_valAppend vp_id ih
  exact vp_comp hm (vp_comp hp (vp_pair (vp_const .nil) (vp_pair (vp_const .nil) vp_id)))

/-- Run a clocked `BinaryMachine.Program` `(p, cp, kp)` inside `ValPolyComp` on `wordToVal w`. -/
def valRunBM (p : BinaryMachine.Program) (cp kp : Nat) (w : Val) : Val :=
  valBmEvaluate p (valUnaryMulConst cp (valUnaryPow kp (.cons .nil (.cons .nil w)))) w

/-- `valRunBM` agrees with `BinaryMachine.evaluate p w (cp * (w.length + 2) ^ kp) == some true`. -/
theorem valRunBM_eq (p : BinaryMachine.Program) (cp kp : Nat) (w : Word) :
    valRunBM p cp kp (wordToVal w) =
      boolToVal (BinaryMachine.evaluate p w (cp * (w.length + 2) ^ kp) == some true) := by
  have hsp : valSpineLen (valUnaryMulConst cp (valUnaryPow kp (.cons .nil (.cons .nil (wordToVal w))))) =
      cp * (w.length + 2) ^ kp := by
    rw [valUnaryPowScale_spine]
    simp only [valSpineLen, valSpineLen_wordToVal]
    have hlen : 1 + (1 + w.length) = w.length + 2 := by omega
    rw [hlen]
  have hfold : ∀ (v acc ctx : Val),
      valFoldAux (fun a => valBmStep (valSnd (valSnd a)) (valFst (valSnd a))) v acc ctx =
      valFoldAux (fun a => valBmStep (valSnd (valSnd a)) (valFst (valSnd a)))
        (unaryVal (valSpineLen v)) acc ctx := by
    intro v; induction v with
    | nil => intro _ _; simp [valSpineLen, unaryVal, valFoldAux]
    | cons _ t _ iht =>
        intro acc ctx
        simp only [valSpineLen, Nat.add_comm 1 (valSpineLen t), unaryVal, List.replicate_succ,
          valFoldAux]
        exact iht _ ctx
  dsimp only [valRunBM]
  rw [show valBmEvaluate p (valUnaryMulConst cp (valUnaryPow kp (.cons .nil (.cons .nil (wordToVal w)))))
      (wordToVal w) = valBmEvaluate p (unaryVal (cp * (w.length + 2) ^ kp)) (wordToVal w) from by
    dsimp only [valBmEvaluate]; rw [hfold, hsp]]
  exact valBmEvaluate_eq p (cp * (w.length + 2) ^ kp) w

/-- `valRunBM p cp kp` is `ValPolyComp`. -/
theorem vp_valRunBM (p : BinaryMachine.Program) (cp kp : Nat) :
    ValPolyComp (valRunBM p cp kp) :=
  vp_map2 (vp_valBmEvaluate p) (vp_valUnaryPowScale cp kp) vp_id

private def unpairDelimStep (a : Val) : Val :=
  let h := valFst a
  let acc := valFst (valSnd a)
  let mode := valFst acc
  let xRev := valFst (valSnd acc)
  let yRev := valSnd (valSnd acc)
  match mode with
  | .nil =>
      match h with
      | .nil => .cons (.cons .nil (.cons .nil .nil)) (.cons xRev yRev)
      | .cons _ _ => .cons (.cons .nil .nil) (.cons xRev yRev)
  | .cons _ _ =>
      match valSnd mode with
      | .nil => .cons .nil (.cons (.cons h xRev) yRev)
      | .cons _ _ =>
          match valSnd (valSnd mode) with
          | .nil =>
              match h with
              | .nil => .cons (.cons .nil (.cons .nil (.cons .nil .nil))) (.cons xRev yRev)
              | .cons _ _ => .cons (.cons .nil (.cons .nil (.cons .nil (.cons .nil .nil)))) (.cons xRev yRev)
          | .cons _ _ =>
              match valSnd (valSnd (valSnd mode)) with
              | .nil => .cons (.cons .nil (.cons .nil (.cons .nil .nil))) (.cons xRev (.cons h yRev))
              | .cons _ _ => acc

/-- Unpair `wordToVal (WilliamsBinaryInstantiation.bmPairWord x y)` into `.cons (wordToVal x) (wordToVal y)`. -/
def valUnpairDelim (u : Val) : Val :=
  let st := valFoldAux unpairDelimStep u (.cons .nil (.cons .nil .nil)) .nil
  .cons (valRev (valFst (valSnd st))) (valRev (valSnd (valSnd st)))

private theorem vp_unpairDelimStep : ValPolyComp unpairDelimStep := by
  let xR := vp_fstOf (vp_sndOf (vp_fstOf vp_snd))
  let yR := vp_sndOf (vp_sndOf (vp_fstOf vp_snd))
  let md := vp_fstOf (vp_fstOf vp_snd)
  let bNil := vp_ite vp_fst
    (vp_pair (vp_const (.cons .nil .nil)) (vp_pair xR yR))
    (vp_pair (vp_const (.cons .nil (.cons .nil .nil))) (vp_pair xR yR))
  let b1 := vp_pair (vp_const .nil) (vp_pair (vp_pair vp_fst xR) yR)
  let b2 := vp_ite vp_fst
    (vp_pair (vp_const (.cons .nil (.cons .nil (.cons .nil (.cons .nil .nil))))) (vp_pair xR yR))
    (vp_pair (vp_const (.cons .nil (.cons .nil (.cons .nil .nil)))) (vp_pair xR yR))
  let b3 := vp_pair (vp_const (.cons .nil (.cons .nil (.cons .nil .nil))))
    (vp_pair xR (vp_pair vp_fst yR))
  exact vp_ite md
    (vp_ite (vp_sndOf md)
      (vp_ite (vp_sndOf (vp_sndOf md))
        (vp_ite (vp_sndOf (vp_sndOf (vp_sndOf md))) (vp_fstOf vp_snd) b3)
        b2)
      b1)
    bNil

/-- `valUnpairDelim` agrees with `WilliamsBinaryInstantiation.bmPairWord x y`. -/
theorem valUnpairDelim_bmPairWord (x y : Word) :
    valUnpairDelim (wordToVal (WilliamsBinaryInstantiation.bmPairWord x y)) =
      .cons (wordToVal x) (wordToVal y) := by
  let m3 : Val := .cons .nil (.cons .nil (.cons .nil .nil))
  have hy : ∀ (z xAcc yAcc : List Bool),
      valFoldAux unpairDelimStep (wordToVal z)
        (.cons m3 (.cons (wordToVal xAcc) (wordToVal yAcc))) .nil =
      .cons m3 (.cons (wordToVal xAcc) (wordToVal (z.reverse ++ yAcc))) := by
    intro z; induction z with
    | nil => intro xAcc yAcc; simp [wordToVal, valFoldAux]
    | cons b bs ih =>
        intro xAcc yAcc
        have hstep : valFoldAux unpairDelimStep (wordToVal (b :: bs))
            (.cons m3 (.cons (wordToVal xAcc) (wordToVal yAcc))) .nil =
          valFoldAux unpairDelimStep (wordToVal bs)
            (.cons m3 (.cons (wordToVal xAcc) (wordToVal (b :: yAcc)))) .nil := by
          cases b <;> rfl
        rw [hstep, ih xAcc (b :: yAcc)]
        simp [List.reverse_cons, List.append_assoc]
  have hx : ∀ (xs xAcc : List Bool),
      valFoldAux unpairDelimStep
        (wordToVal (WilliamsBinaryInstantiation.encodeDelimX xs ++ y))
        (.cons .nil (.cons (wordToVal xAcc) .nil)) .nil =
      .cons m3 (.cons (wordToVal (xs.reverse ++ xAcc)) (wordToVal y.reverse)) := by
    intro xs; induction xs with
    | nil =>
        intro xAcc
        have h0 : valFoldAux unpairDelimStep
            (wordToVal (WilliamsBinaryInstantiation.encodeDelimX [] ++ y))
            (.cons .nil (.cons (wordToVal xAcc) .nil)) .nil =
          valFoldAux unpairDelimStep (wordToVal y)
            (.cons m3 (.cons (wordToVal xAcc) (wordToVal []))) .nil := rfl
        rw [h0, hy y xAcc []]
        simp
    | cons b bs ih =>
        intro xAcc
        have h0 : valFoldAux unpairDelimStep
            (wordToVal (WilliamsBinaryInstantiation.encodeDelimX (b :: bs) ++ y))
            (.cons .nil (.cons (wordToVal xAcc) .nil)) .nil =
          valFoldAux unpairDelimStep
            (wordToVal (WilliamsBinaryInstantiation.encodeDelimX bs ++ y))
            (.cons .nil (.cons (wordToVal (b :: xAcc)) .nil)) .nil := by
          cases b <;> rfl
        rw [h0, ih (b :: xAcc)]
        simp [List.reverse_cons, List.append_assoc]
  have h0 : valFoldAux unpairDelimStep
      (wordToVal (WilliamsBinaryInstantiation.encodeDelimX x ++ y))
      (.cons .nil (.cons .nil .nil)) .nil =
    .cons m3 (.cons (wordToVal x.reverse) (wordToVal y.reverse)) := by
    simpa only [wordToVal, List.append_nil] using hx x []
  dsimp only [valUnpairDelim, WilliamsBinaryInstantiation.bmPairWord]
  rw [h0]
  simp only [valFst, valSnd, wordToVal_eq_listToVal, valRev_list, List.reverse_reverse]

/-- `valUnpairDelim` is `ValPolyComp`. -/
theorem vp_valUnpairDelim : ValPolyComp valUnpairDelim := by
  have hsz : ∀ h acc ctx : Val,
      encSize (unpairDelimStep (.cons h (.cons acc ctx))) ≤
        encSize acc + 32 * (encSize h + encSize ctx) ^ 1 := by
    intro h acc ctx
    rw [Nat.pow_one]
    have hhh := encSize_pos h
    have hcc := encSize_pos ctx
    cases acc with
    | nil =>
        cases h <;> simp [unpairDelimStep, valFst, valSnd, encSize] <;> omega
    | cons m xy =>
        cases xy with
        | nil =>
            cases m with
            | nil => cases h <;> simp [unpairDelimStep, valFst, valSnd, encSize] <;> omega
            | cons _ m1 =>
                cases m1 with
                | nil => cases h <;> simp [unpairDelimStep, valFst, valSnd, encSize] <;> omega
                | cons _ m2 =>
                    cases m2 with
                    | nil => cases h <;> simp [unpairDelimStep, valFst, valSnd, encSize] <;> omega
                    | cons _ m3 =>
                        cases m3 with
                        | nil => simp [unpairDelimStep, valFst, valSnd, encSize]; omega
                        | cons _ _ => simp [unpairDelimStep, valFst, valSnd, encSize]
        | cons xR yR =>
            cases m with
            | nil => cases h <;> simp [unpairDelimStep, valFst, valSnd, encSize] <;> omega
            | cons _ m1 =>
                cases m1 with
                | nil => cases h <;> simp [unpairDelimStep, valFst, valSnd, encSize] <;> omega
                | cons _ m2 =>
                    cases m2 with
                    | nil => cases h <;> simp [unpairDelimStep, valFst, valSnd, encSize] <;> omega
                    | cons _ m3 =>
                        cases m3 with
                        | nil => simp [unpairDelimStep, valFst, valSnd, encSize]; omega
                        | cons _ _ => simp [unpairDelimStep, valFst, valSnd, encSize]
  have hfold := vp_fold_add vp_unpairDelimStep 32 1 hsz vp_id
    (vp_const (.cons .nil (.cons .nil .nil))) (vp_const .nil)
  exact vp_let hfold
    (vp_pair (vp_comp vp_valRev (vp_fstOf (vp_sndOf vp_fst)))
      (vp_comp vp_valRev (vp_sndOf (vp_sndOf vp_fst))))

end BmInVal


end PNP.KabanetsImpagliazzoBmEvalCore
