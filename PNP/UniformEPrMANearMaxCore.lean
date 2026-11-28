import PNP.UniformEPrMANearMaxVM

/-!
# Verified First-Order Functional Compiler (`Val` and `Expr` to `BinaryMachine` / `OracleTapeMachine`)

This module builds a verified first-order recursive functional language (`Expr`) over
self-delimiting binary trees (`Val`) on top of the `k`-stack virtual machine compiler in
`PNP.UniformEPrMANearMaxVM`.

## Main Components
- `Val`, `encVal`, `encSize`, `boolToVal`, `wordToVal`: prefix-free binary tree values where
  pairing (`cons`) and pattern matching (`matchCons`) execute in constant virtual stack steps.
- `Expr` and `EvalExpr`: A-normal-form first-order recursive expressions with frame-independent
  big-step cost semantics combining time and peak space into a single budget `B`.
- `compileExprProgBM` / `compileExprProgBM_eval`: sound compilation of Boolean-valued `Expr`
  programs to `BinaryMachine.Program` with explicit polynomial step overhead.
- `compileExprProgOTM` / `compileExprProgOTM_eval`: sound compilation of word-valued `Expr`
  query producers to `OracleTapeMachine.Program` querying an oracle `O`.
- `ValPolyComp` / `ValExpComp`: compositional polynomial- and single-exponential-time closure
  combinators (`id`, `const`, `fst`, `snd`, `pair`, `comp`, `match`, `ite`, `fold`, `fold_add`,
  `treeRec`) with bridges to `BinaryMachine.evaluate` and `OracleTapeMachine.evalCode`.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.UniformEPrMANearMaxCore

open PNP.UniformEPrMANearMaxVM

/-! ## Section 2: Verified First-Order Functional Compiler (`Val` & `Expr` → `KProg 6`) -/

section ExprCompiler

/-- Binary tree values manipulated by the verified first-order language `Expr`. -/
inductive Val where
  | nil : Val
  | cons : Val → Val → Val
  deriving DecidableEq, Repr

/-- Self-delimiting prefix-free binary encoding of a `Val` (`false` for `nil`, `true` for `cons`). -/
def encVal : Val → Word
  | .nil => [false]
  | .cons a b => true :: encVal a ++ encVal b

/-- Bit length of `encVal v` (exact node count of the binary tree `v`). -/
def encSize : Val → Nat
  | .nil => 1
  | .cons a b => 1 + encSize a + encSize b

/-- The bit length of `encVal v` equals `encSize v`. -/
theorem encVal_length (v : Val) : (encVal v).length = encSize v := by
  induction v with
  | nil => rfl
  | cons a b iha ihb => simp [encVal, encSize, iha, ihb]; omega

/-- Every binary-tree value has positive encoded bit length `1 ≤ encSize v`. -/
theorem encSize_pos (v : Val) : 1 ≤ encSize v := by
  cases v with
  | nil => decide
  | cons _ _ => simp only [encSize]; omega

/-- Concatenated encoding of a value stack environment (top-of-stack first). -/
def encEnv : List Val → Word
  | [] => []
  | v :: vs => encVal v ++ encEnv vs

/-- Total bit length of an encoded environment `encEnv env`. -/
def encEnvLen : List Val → Nat
  | [] => 0
  | v :: vs => encSize v + encEnvLen vs

/-- The bit length of `encEnv env` equals `encEnvLen env`. -/
theorem encEnv_length (env : List Val) : (encEnv env).length = encEnvLen env := by
  induction env with
  | nil => rfl
  | cons v vs ih => simp [encEnv, encEnvLen, encVal_length, ih]

/-- Encoded environment lengths add across list concatenation. -/
theorem encEnvLen_append (xs ys : List Val) :
    encEnvLen (xs ++ ys) = encEnvLen xs + encEnvLen ys := by
  induction xs with
  | nil => simp [encEnvLen]
  | cons x xs ih => simp [encEnvLen, ih, Nat.add_assoc]

/-- Encoded environments concatenate across list append. -/
theorem encEnv_append (xs ys : List Val) :
    encEnv (xs ++ ys) = encEnv xs ++ encEnv ys := by
  induction xs with
  | nil => simp [encEnv]
  | cons x xs ih => simp [encEnv, ih, List.append_assoc]

/-- Canonical `Val` encoding of a Boolean (`false ↦ nil`, `true ↦ cons nil nil`). -/
def boolToVal : Bool → Val
  | false => .nil
  | true => .cons .nil .nil

/-- Canonical `Val` encoding of a binary `Word` as a right-nested list of `boolToVal` entries. -/
def wordToVal : Word → Val
  | [] => .nil
  | b :: bs => .cons (boolToVal b) (wordToVal bs)

/-- Every encoded Boolean occupies at most `3` bits. -/
theorem encSize_boolToVal (b : Bool) : encSize (boolToVal b) ≤ 3 := by
  cases b <;> decide

/-- An encoded binary word `w` occupies at most `4 * w.length + 1` bits. -/
theorem encSize_wordToVal (w : Word) : encSize (wordToVal w) ≤ 4 * w.length + 1 := by
  induction w with
  | nil => decide
  | cons b bs ih =>
      have hb := encSize_boolToVal b
      simp only [wordToVal, encSize, List.length_cons]
      omega

/-- Fixed 6-stack indices used by the `Expr` compiler. -/
private abbrev sV : Fin 6 := ⟨0, by decide⟩
private abbrev sA1 : Fin 6 := ⟨1, by decide⟩
private abbrev sA2 : Fin 6 := ⟨2, by decide⟩
private abbrev sD : Fin 6 := ⟨3, by decide⟩
private abbrev sC : Fin 6 := ⟨4, by decide⟩
private abbrev sR : Fin 6 := ⟨5, by decide⟩

/-- Multi-step bounded-space reachability inside a `k`-stack program `KProg k`. -/
private inductive KReach {k : Nat} (prog : KProg k) :
    Nat → List Word → Nat → List Word → Nat → Nat → Prop where
  | refl {pc ws M} : KReach prog pc ws pc ws 0 M
  | push {pc ws pc' ws' T M i b next}
      (hins : prog[pc]? = some (.push i b next))
      (hM : totalBits ws ≤ M)
      (hrest : KReach prog next (ws.set i.1 (b :: ws.getD i.1 [])) pc' ws' T M) :
      KReach prog pc ws pc' ws' (T + 1) M
  | popEmpty {pc ws pc' ws' T M i e f t}
      (hins : prog[pc]? = some (.pop i e f t))
      (hM : totalBits ws ≤ M) (hempty : ws.getD i.1 [] = [])
      (hrest : KReach prog e ws pc' ws' T M) :
      KReach prog pc ws pc' ws' (T + 1) M
  | popBit {pc ws pc' ws' T M i e f t b rest}
      (hins : prog[pc]? = some (.pop i e f t))
      (hM : totalBits ws ≤ M) (hbit : ws.getD i.1 [] = b :: rest)
      (hrest : KReach prog (if b then t else f) (ws.set i.1 rest) pc' ws' T M) :
      KReach prog pc ws pc' ws' (T + 1) M

private theorem KReach.mono {k : Nat} {prog : KProg k} {pc₁ pc₂ T M₁ M₂ : Nat} {ws₁ ws₂ : List Word}
    (hle : M₁ ≤ M₂) (h : KReach prog pc₁ ws₁ pc₂ ws₂ T M₁) :
    KReach prog pc₁ ws₁ pc₂ ws₂ T M₂ := by
  induction h with
  | refl => exact .refl
  | push hins hM _ ih => exact .push hins (Nat.le_trans hM hle) (ih hle)
  | popEmpty hins hM he _ ih => exact .popEmpty hins (Nat.le_trans hM hle) he (ih hle)
  | popBit hins hM hb _ ih => exact .popBit hins (Nat.le_trans hM hle) hb (ih hle)

private theorem KReach.trans {k : Nat} {prog : KProg k} {pc₁ pc₂ pc₃ T₁ T₂ M₁ M₂ : Nat}
    {ws₁ ws₂ ws₃ : List Word}
    (h1 : KReach prog pc₁ ws₁ pc₂ ws₂ T₁ M₁)
    (h2 : KReach prog pc₂ ws₂ pc₃ ws₃ T₂ M₂) :
    KReach prog pc₁ ws₁ pc₃ ws₃ (T₁ + T₂) (max M₁ M₂) := by
  induction h1 with
  | refl => simpa only [Nat.zero_add] using h2.mono (Nat.le_max_right _ M₂)
  | push hins hM _ ih =>
      rw [Nat.succ_add]
      exact .push hins (Nat.le_trans hM (Nat.le_max_left _ _)) (ih h2)
  | popEmpty hins hM he _ ih =>
      rw [Nat.succ_add]
      exact .popEmpty hins (Nat.le_trans hM (Nat.le_max_left _ _)) he (ih h2)
  | popBit hins hM hb _ ih =>
      rw [Nat.succ_add]
      exact .popBit hins (Nat.le_trans hM (Nat.le_max_left _ _)) hb (ih h2)

private theorem KReach.transEq {k : Nat} {prog : KProg k} {pc₁ pc₂ pc₃ T₁ T₂ M : Nat}
    {ws₁ ws₂ ws₃ : List Word}
    (h1 : KReach prog pc₁ ws₁ pc₂ ws₂ T₁ M)
    (h2 : KReach prog pc₂ ws₂ pc₃ ws₃ T₂ M) :
    KReach prog pc₁ ws₁ pc₃ ws₃ (T₁ + T₂) M := by
  simpa only [Nat.max_self] using h1.trans h2

private theorem KReach.toExec {k : Nat} {prog : KProg k} {pc₁ pc₂ T₁ T₂ M₁ M₂ : Nat}
    {ws₁ ws₂ : List Word} {res : Sum Bool Word}
    (h1 : KReach prog pc₁ ws₁ pc₂ ws₂ T₁ M₁)
    (h2 : KExec prog pc₂ ws₂ T₂ M₂ res) :
    KExec prog pc₁ ws₁ (T₁ + T₂) (max M₁ M₂) res := by
  have hmono : ∀ {pc T M' M'' ws r}, M' ≤ M'' → KExec prog pc ws T M' r → KExec prog pc ws T M'' r := by
    intro pc T M' M'' ws r hle hex
    induction hex with
    | haltBool hi hM => exact .haltBool hi (Nat.le_trans hM hle)
    | haltWord hi hM => exact .haltWord hi (Nat.le_trans hM hle)
    | push hi hM _ ih => exact .push hi (Nat.le_trans hM hle) (ih hle)
    | popEmpty hi hM he _ ih => exact .popEmpty hi (Nat.le_trans hM hle) he (ih hle)
    | popBit hi hM hb _ ih => exact .popBit hi (Nat.le_trans hM hle) hb (ih hle)
  induction h1 with
  | refl => simpa only [Nat.zero_add] using hmono (Nat.le_max_right _ M₂) h2
  | push hins hM _ ih =>
      rw [Nat.succ_add]
      exact .push hins (Nat.le_trans hM (Nat.le_max_left _ _)) (ih h2)
  | popEmpty hins hM he _ ih =>
      rw [Nat.succ_add]
      exact .popEmpty hins (Nat.le_trans hM (Nat.le_max_left _ _)) he (ih h2)
  | popBit hins hM hb _ ih =>
      rw [Nat.succ_add]
      exact .popBit hins (Nat.le_trans hM (Nat.le_max_left _ _)) hb (ih h2)

/-- Predicate stating that `seg` is installed verbatim in `prog` starting at instruction index `base`. -/
private def KSlice {k : Nat} (prog : KProg k) (base : Nat) (seg : KProg k) : Prop :=
  ∀ j < seg.length, prog[base + j]? = seg[j]?

private theorem KSlice.get {k : Nat} {prog : KProg k} {base : Nat} {seg : KProg k}
    (hs : KSlice prog base seg) {j : Nat} {ins : KInstr k} (hj : seg[j]? = some ins) :
    prog[base + j]? = some ins := by
  have hlt : j < seg.length := (List.getElem?_eq_some_iff.mp hj).1
  rw [hs j hlt, hj]

private theorem KSlice.left {k : Nat} {prog : KProg k} {base : Nat} {s₁ s₂ : KProg k}
    (hs : KSlice prog base (s₁ ++ s₂)) : KSlice prog base s₁ := fun j hj => by
  have h := hs j (by simp only [List.length_append]; omega)
  rwa [List.getElem?_append_left hj] at h

private theorem KSlice.right {k : Nat} {prog : KProg k} {base : Nat} {s₁ s₂ : KProg k}
    (hs : KSlice prog base (s₁ ++ s₂)) : KSlice prog (base + s₁.length) s₂ := fun j hj => by
  have h := hs (s₁.length + j) (by simp only [List.length_append]; omega)
  rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at h
  rwa [Nat.add_assoc]

private theorem KSlice.self {k : Nat} (prog : KProg k) : KSlice prog 0 prog := fun j _ => by
  simp only [Nat.zero_add]

/-- Functional 6-stack state embedded as a 6-element `List Word`. -/
private def stList (f : Fin 6 → Word) : List Word := [f 0, f 1, f 2, f 3, f 4, f 5]

private theorem stList_getD (f : Fin 6 → Word) (i : Fin 6) : (stList f).getD i.1 [] = f i := by
  fin_cases i <;> rfl

private theorem stList_set (f : Fin 6 → Word) (i : Fin 6) (w : Word) :
    (stList f).set i.1 w = stList (Function.update f i w) := by
  fin_cases i <;> rfl

private theorem totalBits_stUpd (f : Fin 6 → Word) (i : Fin 6) (w : Word) :
    totalBits (stList (Function.update f i w)) + (f i).length =
      totalBits (stList f) + w.length := by
  fin_cases i <;> simp [stList, totalBits, Function.update] <;> omega

private theorem totalBits_stUpd_cons (f : Fin 6 → Word) (i : Fin 6) (b : Bool) :
    totalBits (stList (Function.update f i (b :: f i))) = totalBits (stList f) + 1 := by
  have h := totalBits_stUpd f i (b :: f i); simp only [List.length_cons] at h; omega

private theorem totalBits_stUpd_pop (f : Fin 6 → Word) (i : Fin 6) (b : Bool) (rest : Word)
    (h : f i = b :: rest) :
    totalBits (stList (Function.update f i rest)) + 1 = totalBits (stList f) := by
  have h1 := totalBits_stUpd f i rest; rw [h, List.length_cons] at h1; omega

private theorem stList_upd_self (f : Fin 6 → Word) (i : Fin 6) :
    Function.update f i (f i) = f := Function.update_eq_self i f

private theorem stList_push {prog : KProg 6} {pc next T M : Nat} {i : Fin 6} {b : Bool}
    {f : Fin 6 → Word} {pc' : Nat} {ws' : List Word}
    (hins : prog[pc]? = some (.push i b next)) (hM : totalBits (stList f) ≤ M)
    (hrest : KReach prog next (stList (Function.update f i (b :: f i))) pc' ws' T M) :
    KReach prog pc (stList f) pc' ws' (T + 1) M :=
  .push hins hM (by simpa only [stList_getD, stList_set] using hrest)

private theorem stList_popEmpty {prog : KProg 6} {pc e f0 t T M : Nat} {i : Fin 6}
    {st : Fin 6 → Word} {pc' : Nat} {ws' : List Word}
    (hins : prog[pc]? = some (.pop i e f0 t)) (hM : totalBits (stList st) ≤ M)
    (he : st i = []) (hrest : KReach prog e (stList st) pc' ws' T M) :
    KReach prog pc (stList st) pc' ws' (T + 1) M :=
  .popEmpty hins hM (by rw [stList_getD, he]) hrest

private theorem stList_popBit {prog : KProg 6} {pc e f0 t T M : Nat} {i : Fin 6} {b : Bool}
    {rest : Word} {st : Fin 6 → Word} {pc' : Nat} {ws' : List Word}
    (hins : prog[pc]? = some (.pop i e f0 t)) (hM : totalBits (stList st) ≤ M)
    (hb : st i = b :: rest)
    (hrest : KReach prog (if b then t else f0) (stList (Function.update st i rest)) pc' ws' T M) :
    KReach prog pc (stList st) pc' ws' (T + 1) M :=
  .popBit hins hM (by rw [stList_getD, hb]) (by simpa only [stList_set] using hrest)

private theorem stList_popBitF {prog : KProg 6} {pc e f0 t T M : Nat} {i : Fin 6}
    {rest : Word} {st : Fin 6 → Word} {pc' : Nat} {ws' : List Word}
    (hins : prog[pc]? = some (.pop i e f0 t)) (hM : totalBits (stList st) ≤ M)
    (hb : st i = false :: rest)
    (hrest : KReach prog f0 (stList (Function.update st i rest)) pc' ws' T M) :
    KReach prog pc (stList st) pc' ws' (T + 1) M :=
  stList_popBit hins hM hb hrest

private theorem stList_popBitT {prog : KProg 6} {pc e f0 t T M : Nat} {i : Fin 6}
    {rest : Word} {st : Fin 6 → Word} {pc' : Nat} {ws' : List Word}
    (hins : prog[pc]? = some (.pop i e f0 t)) (hM : totalBits (stList st) ≤ M)
    (hb : st i = true :: rest)
    (hrest : KReach prog t (stList (Function.update st i rest)) pc' ws' T M) :
    KReach prog pc (stList st) pc' ws' (T + 1) M :=
  stList_popBit hins hM hb hrest

private def stOf6 (v a1 a2 d c r : Word) : Fin 6 → Word
  | ⟨0, _⟩ => v
  | ⟨1, _⟩ => a1
  | ⟨2, _⟩ => a2
  | ⟨3, _⟩ => d
  | ⟨4, _⟩ => c
  | ⟨5, _⟩ => r

private theorem stList_stOf6 (v a1 a2 d c r : Word) :
    stList (stOf6 v a1 a2 d c r) = [v, a1, a2, d, c, r] := rfl

/-- Drain stack `src` reversed onto stack `dst` (`3` instructions). -/
private def kDrainCode (src dst : Fin 6) (base next : Nat) : KProg 6 :=
  [ .pop src next (base + 1) (base + 2),
    .push dst false base,
    .push dst true base ]

@[simp] private theorem kDrainCode_len (src dst : Fin 6) (base next : Nat) :
    (kDrainCode src dst base next).length = 3 := rfl

private theorem kDrain_reach {prog : KProg 6} {src dst : Fin 6} (hne : src ≠ dst)
    {base next : Nat} (hs : KSlice prog base (kDrainCode src dst base next)) (xs : Word) :
    ∀ (f : Fin 6 → Word), f src = xs →
      KReach prog base (stList f) next
        (stList (Function.update (Function.update f src []) dst (xs.reverse ++ f dst)))
        (2 * xs.length + 1) (totalBits (stList f)) := by
  have h0 : prog[base]? = some (.pop src next (base + 1) (base + 2)) := by
    simpa only [Nat.add_zero] using hs.get (j := 0) rfl
  have h1 : prog[base + 1]? = some (.push dst false base) := hs.get (j := 1) rfl
  have h2 : prog[base + 2]? = some (.push dst true base) := hs.get (j := 2) rfl
  induction xs with
  | nil =>
      intro f hsrc
      have heq : Function.update (Function.update f src []) dst (([] : Word).reverse ++ f dst) = f := by
        funext j; by_cases h1' : j = dst
        · subst h1'; simp [Function.update, hne.symm]
        · by_cases h2' : j = src
          · subst h2'; simp [Function.update, hne, hsrc]
          · simp [Function.update, h1', h2']
      rw [heq]; exact stList_popEmpty h0 (Nat.le_refl _) hsrc .refl
  | cons b bs ih =>
      intro f hsrc
      set f1 := Function.update f src bs
      set f2 := Function.update f1 dst (b :: f1 dst)
      have htb1 : totalBits (stList f1) + 1 = totalBits (stList f) := totalBits_stUpd_pop f src b bs hsrc
      have htb2 : totalBits (stList f2) = totalBits (stList f) := by
        have h : totalBits (stList f2) = totalBits (stList f1) + 1 := totalBits_stUpd_cons f1 dst b
        omega
      have hstep : KReach prog (if b then base + 2 else base + 1) (stList f1) base (stList f2) 1
          (totalBits (stList f)) := by
        cases b
        · exact stList_push h1 (by omega) .refl
        · exact stList_push h2 (by omega) .refl
      have hih := ih f2 (by simp [f2, f1, Function.update, hne])
      rw [htb2] at hih
      have hfin : Function.update (Function.update f2 src []) dst (bs.reverse ++ f2 dst) =
          Function.update (Function.update f src []) dst ((b :: bs).reverse ++ f dst) := by
        funext j; by_cases hd : j = dst
        · subst hd
          simp [f2, f1, Function.update, hne.symm, List.reverse_cons, List.append_assoc]
        · by_cases hs' : j = src
          · subst hs'; simp [f2, f1, Function.update, hne]
          · simp [f2, f1, Function.update, hd, hs']
      rw [hfin] at hih
      have hfull := stList_popBit h0 (Nat.le_refl _) hsrc (hstep.transEq hih)
      simpa only [List.length_cons,
        show 1 + (2 * bs.length + 1) + 1 = 2 * (bs.length + 1) + 1 by omega] using hfull

/-- Drop one encoded `Val` from stack `src` using `sD` as tree-depth counter (`3` instructions). -/
private def kDropValCode (src : Fin 6) (base next : Nat) : KProg 6 :=
  [ .pop src next (base + 2) (base + 1),
    .push sD true base,
    .pop sD next base base ]

@[simp] private theorem kDropValCode_len (src : Fin 6) (base next : Nat) :
    (kDropValCode src base next).length = 3 := rfl

private theorem kDropVal_reach_aux {prog : KProg 6} {src : Fin 6} (hne : src ≠ sD)
    {base next : Nat} (hs : KSlice prog base (kDropValCode src base next)) (v : Val) :
    ∀ (d : Nat) (rest : Word) (f : Fin 6 → Word),
      f src = encVal v ++ rest → f sD = List.replicate d true →
      KReach prog base (stList f) (match d with | 0 => next | _ + 1 => base)
        (stList (Function.update (Function.update f src rest) sD
          (match d with | 0 => [] | d' + 1 => List.replicate d' true)))
        (2 * encSize v) (totalBits (stList f)) := by
  have h0 : prog[base]? = some (.pop src next (base + 2) (base + 1)) := by
    simpa only [Nat.add_zero] using hs.get (j := 0) rfl
  have h1 : prog[base + 1]? = some (.push sD true base) := hs.get (j := 1) rfl
  have h2 : prog[base + 2]? = some (.pop sD next base base) := hs.get (j := 2) rfl
  induction v with
  | nil =>
      intro d rest f hsrc hd
      have htb1 := totalBits_stUpd_pop f src false rest (by simpa [encVal] using hsrc)
      have hd1 : Function.update f src rest sD = List.replicate d true := by
        simp [Function.update, hne.symm, hd]
      cases d with
      | zero =>
          simp only [List.replicate_zero] at hd1
          have heq : Function.update (Function.update f src rest) sD [] = Function.update f src rest := by
            rw [← hd1, stList_upd_self]
          rw [heq]
          exact stList_popBitF h0 (Nat.le_refl _) (by simpa [encVal] using hsrc)
            (stList_popEmpty h2 (by omega) hd1 .refl)
      | succ d' =>
          exact stList_popBitF h0 (Nat.le_refl _) (by simpa [encVal] using hsrc)
            (stList_popBitT h2 (by omega) (by simpa [List.replicate_succ] using hd1) .refl)
  | cons a b iha ihb =>
      intro d rest f hsrc hd
      have hsrc' : f src = true :: (encVal a ++ encVal b ++ rest) := by
        simpa only [encVal, List.cons_append, List.append_assoc] using hsrc
      let f1 := Function.update f src (encVal a ++ encVal b ++ rest)
      let f2 := Function.update f1 sD (true :: f1 sD)
      have htb1 : totalBits (stList f1) + 1 = totalBits (stList f) := totalBits_stUpd_pop f src true _ hsrc'
      have htb2 : totalBits (stList f2) = totalBits (stList f) := by
        have h := totalBits_stUpd_cons f1 sD true; change totalBits (stList f2) = _ at h; omega
      have hstep : KReach prog base (stList f) base (stList f2) 2 (totalBits (stList f)) :=
        stList_popBitT h0 (Nat.le_refl _) hsrc'
          (stList_push h1 (by change totalBits (stList f1) ≤ _; omega) .refl)
      have ha := iha (d + 1) (encVal b ++ rest) f2
        (by simp [f2, f1, Function.update, hne, List.append_assoc])
        (by simp [f2, f1, Function.update, hne.symm, hd, List.replicate_succ])
      rw [htb2] at ha
      let f3 := Function.update (Function.update f2 src (encVal b ++ rest)) sD (List.replicate d true)
      have htb3 : totalBits (stList f3) ≤ totalBits (stList f) := by
        have hA := totalBits_stUpd f2 src (encVal b ++ rest)
        have hfs : f2 src = encVal a ++ (encVal b ++ rest) := by
          simp [f2, f1, Function.update, hne, List.append_assoc]
        rw [hfs, List.length_append, encVal_length] at hA
        have hB := totalBits_stUpd_pop (Function.update f2 src (encVal b ++ rest)) sD true
          (List.replicate d true) (by simp [f2, f1, Function.update, hne.symm, hd])
        change totalBits (stList f3) + 1 = _ at hB
        omega
      have hb := (ihb d rest f3 (by simp [f3, Function.update, hne]) (by simp [f3])).mono htb3
      have hfin : ∀ rD : Word,
          Function.update (Function.update f3 src rest) sD rD =
          Function.update (Function.update f src rest) sD rD := by
        intro rD; funext j; by_cases h1' : j = sD
        · subst h1'; simp [f3, f2, f1]
        · by_cases h2' : j = src
          · subst h2'; simp [f3, f2, f1, Function.update, hne]
          · simp [f3, f2, f1, Function.update, h1', h2']
      rw [hfin] at hb
      simpa only [encSize,
        show 2 + 2 * encSize a + 2 * encSize b = 2 * (1 + encSize a + encSize b) by omega] using
        (hstep.transEq ha).transEq hb

private theorem kDropVal_reach {prog : KProg 6} {src : Fin 6} (hne : src ≠ sD)
    {base next : Nat} (hs : KSlice prog base (kDropValCode src base next))
    (v : Val) (rest : Word) {f : Fin 6 → Word} (hsrc : f src = encVal v ++ rest) (hd : f sD = []) :
    KReach prog base (stList f) next (stList (Function.update f src rest))
      (2 * encSize v) (totalBits (stList f)) := by
  have h := kDropVal_reach_aux hne hs v 0 rest f hsrc hd
  have heq : Function.update (Function.update f src rest) sD [] = Function.update f src rest := by
    have hfd : Function.update f src rest sD = [] := by simp [Function.update, hne.symm, hd]
    rw [← hfd, stList_upd_self]
  simpa only [heq] using h

/-- Phase 1 shared by `kMoveVal` and `kCopyVal` (`7` instructions). -/
private def kRevMoveCountCode (src tmp : Fin 6) (base next : Nat) : KProg 6 :=
  [ .pop src next (base + 1) (base + 3),
    .push tmp false (base + 2),
    .push sC true (base + 6),
    .push tmp true (base + 4),
    .push sC true (base + 5),
    .push sD true base,
    .pop sD next base base ]

@[simp] private theorem kRevMoveCountCode_len (src tmp : Fin 6) (base next : Nat) :
    (kRevMoveCountCode src tmp base next).length = 7 := rfl

private theorem kRevMoveCount_reach_aux {prog : KProg 6} {src tmp : Fin 6}
    (h1 : src ≠ tmp) (h2 : src ≠ sD) (h3 : src ≠ sC) (h4 : tmp ≠ sD) (h5 : tmp ≠ sC)
    {base next : Nat} (hs : KSlice prog base (kRevMoveCountCode src tmp base next)) (v : Val) :
    ∀ (d : Nat) (rest : Word) (f : Fin 6 → Word),
      f src = encVal v ++ rest → f sD = List.replicate d true →
      KReach prog base (stList f) (match d with | 0 => next | _ + 1 => base)
        (stList (Function.update (Function.update (Function.update (Function.update f src rest)
          tmp ((encVal v).reverse ++ f tmp)) sC (List.replicate (encSize v) true ++ f sC)) sD
          (match d with | 0 => [] | d' + 1 => List.replicate d' true)))
        (4 * encSize v) (totalBits (stList f) + 2 * encSize v) := by
  have hDC : sD ≠ sC := by decide
  have hi0 : prog[base]? = some (.pop src next (base + 1) (base + 3)) := by
    simpa only [Nat.add_zero] using hs.get (j := 0) rfl
  have hi1 : prog[base + 1]? = some (.push tmp false (base + 2)) := hs.get (j := 1) rfl
  have hi2 : prog[base + 2]? = some (.push sC true (base + 6)) := hs.get (j := 2) rfl
  have hi3 : prog[base + 3]? = some (.push tmp true (base + 4)) := hs.get (j := 3) rfl
  have hi4 : prog[base + 4]? = some (.push sC true (base + 5)) := hs.get (j := 4) rfl
  have hi5 : prog[base + 5]? = some (.push sD true base) := hs.get (j := 5) rfl
  have hi6 : prog[base + 6]? = some (.pop sD next base base) := hs.get (j := 6) rfl
  induction v with
  | nil =>
      intro d rest f hsrc hd
      let f1 := Function.update f src rest
      let f2 := Function.update f1 tmp (false :: f1 tmp)
      let f3 := Function.update f2 sC (true :: f2 sC)
      have htb1 : totalBits (stList f1) + 1 = totalBits (stList f) :=
        totalBits_stUpd_pop f src false rest (by simpa [encVal] using hsrc)
      have htb2 : totalBits (stList f2) = totalBits (stList f) := by
        have h := totalBits_stUpd_cons f1 tmp false; change totalBits (stList f2) = _ at h; omega
      have htb3 : totalBits (stList f3) = totalBits (stList f) + 1 := by
        have h := totalBits_stUpd_cons f2 sC true; change totalBits (stList f3) = _ at h; omega
      have hf3_eq : f3 = Function.update (Function.update (Function.update f src rest)
          tmp ((encVal .nil).reverse ++ f tmp)) sC (List.replicate (encSize .nil) true ++ f sC) := by
        funext j; by_cases hc : j = sC
        · subst hc; simp [f3, f2, f1, Function.update, h5.symm, h3.symm, encSize]
        · by_cases ht : j = tmp
          · subst ht; simp [f3, f2, f1, Function.update, h1.symm, h5, encVal]
          · by_cases hs' : j = src
            · subst hs'; simp [f3, f2, f1, Function.update, h1, h3]
            · simp [f3, f2, f1, Function.update, hc, ht, hs']
      have hd3 : f3 sD = List.replicate d true := by
        simp [f3, f2, f1, Function.update, hDC, h4.symm, h2.symm, hd]
      have hM1 : totalBits (stList f1) ≤ totalBits (stList f) + 2 * encSize .nil := by omega
      have hM2 : totalBits (stList f2) ≤ totalBits (stList f) + 2 * encSize .nil := by omega
      have hM3 : totalBits (stList f3) ≤ totalBits (stList f) + 2 * encSize .nil := by
        simp only [encSize]; omega
      cases d with
      | zero =>
          simp only [List.replicate_zero] at hd3
          have heq : Function.update f3 sD [] = f3 := by rw [← hd3, stList_upd_self]
          rw [← hf3_eq, heq]
          exact stList_popBitF hi0 (by omega) (by simpa [encVal] using hsrc)
            (stList_push hi1 hM1 (stList_push hi2 hM2 (stList_popEmpty hi6 hM3 hd3 .refl)))
      | succ d' =>
          rw [← hf3_eq]
          exact stList_popBitF hi0 (by omega) (by simpa [encVal] using hsrc)
            (stList_push hi1 hM1 (stList_push hi2 hM2
              (stList_popBitT hi6 hM3
                (by dsimp only [f3, f2, f1] at hd3; simpa [List.replicate_succ] using hd3) .refl)))
  | cons a b iha ihb =>
      intro d rest f hsrc hd
      have hsrc' : f src = true :: (encVal a ++ encVal b ++ rest) := by
        simpa only [encVal, List.cons_append, List.append_assoc] using hsrc
      let f1 := Function.update f src (encVal a ++ encVal b ++ rest)
      let f2 := Function.update f1 tmp (true :: f1 tmp)
      let f3 := Function.update f2 sC (true :: f2 sC)
      let f4 := Function.update f3 sD (true :: f3 sD)
      have htb1 : totalBits (stList f1) + 1 = totalBits (stList f) := totalBits_stUpd_pop f src true _ hsrc'
      have htb2 : totalBits (stList f2) = totalBits (stList f) := by
        have h := totalBits_stUpd_cons f1 tmp true; change totalBits (stList f2) = _ at h; omega
      have htb3 : totalBits (stList f3) = totalBits (stList f) + 1 := by
        have h := totalBits_stUpd_cons f2 sC true; change totalBits (stList f3) = _ at h; omega
      have htb4 : totalBits (stList f4) = totalBits (stList f) + 2 := by
        have h := totalBits_stUpd_cons f3 sD true; change totalBits (stList f4) = _ at h; omega
      have hstep : KReach prog base (stList f) base (stList f4) 4
          (totalBits (stList f) + 2 * encSize (.cons a b)) := by
        have hpos : 2 ≤ 2 * encSize (.cons a b) := by simp [encSize]; omega
        exact stList_popBitT hi0 (by omega) hsrc'
          (stList_push hi3 (by change totalBits (stList f1) ≤ _; omega)
            (stList_push hi4 (by change totalBits (stList f2) ≤ _; omega)
              (stList_push hi5 (by change totalBits (stList f3) ≤ _; omega) .refl)))
      have ha := iha (d + 1) (encVal b ++ rest) f4
        (by simp [f4, f3, f2, f1, Function.update, h2, h3, h1, List.append_assoc])
        (by simp [f4, f3, f2, f1, Function.update, hDC, h4.symm, h2.symm, hd, List.replicate_succ])
      rw [htb4] at ha
      let fA := Function.update (Function.update (Function.update (Function.update f4 src (encVal b ++ rest))
        tmp ((encVal a).reverse ++ f4 tmp)) sC (List.replicate (encSize a) true ++ f4 sC)) sD
        (List.replicate d true)
      have htbA : totalBits (stList fA) = totalBits (stList f) + encSize a + 1 := by
        have he1 := totalBits_stUpd f4 src (encVal b ++ rest)
        have h4s : f4 src = encVal a ++ (encVal b ++ rest) := by
          simp [f4, f3, f2, f1, Function.update, h2, h3, h1, List.append_assoc]
        rw [h4s, List.length_append, encVal_length] at he1
        have he2 := totalBits_stUpd (Function.update f4 src (encVal b ++ rest)) tmp
          ((encVal a).reverse ++ f4 tmp)
        simp only [Function.update, h1.symm, ↓reduceDIte, List.length_append, List.length_reverse,
          encVal_length] at he2
        have he3 := totalBits_stUpd (Function.update (Function.update f4 src (encVal b ++ rest))
          tmp ((encVal a).reverse ++ f4 tmp)) sC (List.replicate (encSize a) true ++ f4 sC)
        simp only [Function.update, h5.symm, h3.symm, ↓reduceDIte, List.length_append,
          List.length_replicate] at he3
        have he4 := totalBits_stUpd_pop (Function.update (Function.update
            (Function.update f4 src (encVal b ++ rest)) tmp ((encVal a).reverse ++ f4 tmp))
            sC (List.replicate (encSize a) true ++ f4 sC)) sD true (List.replicate d true)
            (by simp [f4, f3, f2, f1, Function.update, hDC, h4.symm, h2.symm, hd])
        change totalBits (stList fA) + 1 = _ at he4
        omega
      have hb := ihb d rest fA (by simp [fA, Function.update, h2, h3, h1]) (by simp [fA])
      rw [htbA] at hb
      have hfin : ∀ rD : Word,
          Function.update (Function.update (Function.update (Function.update fA src rest)
            tmp ((encVal b).reverse ++ fA tmp)) sC (List.replicate (encSize b) true ++ fA sC)) sD rD =
          Function.update (Function.update (Function.update (Function.update f src rest)
            tmp ((encVal (.cons a b)).reverse ++ f tmp)) sC
            (List.replicate (encSize (.cons a b)) true ++ f sC)) sD rD := by
        intro rD; funext j; by_cases hd' : j = sD
        · subst hd'; simp
        · by_cases hc' : j = sC
          · subst hc'
            simp only [Function.update, hd', ↓reduceDIte, fA, f4, f3, f2, f1, hDC.symm, h5.symm, h3.symm]
            rw [← List.append_assoc, ← List.replicate_add, show true :: f sC =
              List.replicate 1 true ++ f sC from rfl, ← List.append_assoc, ← List.replicate_add]
            congr 1; simp only [encSize]; congr 1; omega
          · by_cases ht' : j = tmp
            · subst ht'
              simp only [Function.update, hd', hc', ↓reduceDIte, fA, f4, f3, f2, f1, h4, h5, h1.symm,
                encVal, List.reverse_cons, List.reverse_append, List.append_assoc, List.singleton_append]
            · by_cases hs' : j = src
              · subst hs'; simp [Function.update, h2, h3, h1, fA, f4, f3, f2, f1]
              · simp [Function.update, hd', hc', ht', hs', fA, f4, f3, f2, f1]
      rw [hfin] at hb
      have hM1 : totalBits (stList f) + 2 + 2 * encSize a ≤ totalBits (stList f) + 2 * encSize (.cons a b) := by
        simp [encSize]; omega
      have hM2 : totalBits (stList f) + encSize a + 1 + 2 * encSize b ≤
          totalBits (stList f) + 2 * encSize (.cons a b) := by simp [encSize]; omega
      simpa only [encSize,
        show 4 + 4 * encSize a + 4 * encSize b = 4 * (1 + encSize a + encSize b) by omega] using
        (hstep.transEq (ha.mono hM1)).transEq (hb.mono hM2)

private theorem kRevMoveCount_reach {prog : KProg 6} {src tmp : Fin 6}
    (h1 : src ≠ tmp) (h2 : src ≠ sD) (h3 : src ≠ sC) (h4 : tmp ≠ sD) (h5 : tmp ≠ sC)
    {base next : Nat} (hs : KSlice prog base (kRevMoveCountCode src tmp base next))
    (v : Val) (rest : Word) {f : Fin 6 → Word}
    (hsrc : f src = encVal v ++ rest) (hd : f sD = []) (hc : f sC = []) :
    KReach prog base (stList f) next
      (stList (Function.update (Function.update (Function.update f src rest)
        tmp ((encVal v).reverse ++ f tmp)) sC (List.replicate (encSize v) true)))
      (4 * encSize v) (totalBits (stList f) + 2 * encSize v) := by
  have h := kRevMoveCount_reach_aux h1 h2 h3 h4 h5 hs v 0 rest f hsrc hd
  have hDC : sD ≠ sC := by decide
  have heq : Function.update (Function.update (Function.update (Function.update f src rest)
        tmp ((encVal v).reverse ++ f tmp)) sC (List.replicate (encSize v) true ++ f sC)) sD [] =
      Function.update (Function.update (Function.update f src rest)
        tmp ((encVal v).reverse ++ f tmp)) sC (List.replicate (encSize v) true) := by
    funext j; by_cases hd' : j = sD
    · subst hd'; simp [Function.update, hDC, h4.symm, h2.symm, hd]
    · by_cases hc' : j = sC
      · subst hc'; simp [Function.update, hd', hc]
      · simp [Function.update, hd', hc']
  simpa only [heq] using h

/-- Phase 2 for `kMoveVal` (`4` instructions). -/
private def kCountMoveCode (tmp dst : Fin 6) (base next : Nat) : KProg 6 :=
  [ .pop sC next (base + 1) (base + 1),
    .pop tmp next (base + 2) (base + 3),
    .push dst false base,
    .push dst true base ]

@[simp] private theorem kCountMoveCode_len (tmp dst : Fin 6) (base next : Nat) :
    (kCountMoveCode tmp dst base next).length = 4 := rfl

private theorem kCountMove_reach {prog : KProg 6} {tmp dst : Fin 6}
    (h1 : tmp ≠ dst) (h2 : tmp ≠ sC) (h3 : dst ≠ sC)
    {base next : Nat} (hs : KSlice prog base (kCountMoveCode tmp dst base next)) (bits : Word) :
    ∀ (restTmp : Word) (f : Fin 6 → Word),
      f tmp = bits ++ restTmp → f sC = List.replicate bits.length true →
      KReach prog base (stList f) next
        (stList (Function.update (Function.update (Function.update f sC []) tmp restTmp)
          dst (bits.reverse ++ f dst)))
        (3 * bits.length + 1) (totalBits (stList f)) := by
  have hi0 : prog[base]? = some (.pop sC next (base + 1) (base + 1)) := by
    simpa only [Nat.add_zero] using hs.get (j := 0) rfl
  have hi1 : prog[base + 1]? = some (.pop tmp next (base + 2) (base + 3)) := hs.get (j := 1) rfl
  have hi2 : prog[base + 2]? = some (.push dst false base) := hs.get (j := 2) rfl
  have hi3 : prog[base + 3]? = some (.push dst true base) := hs.get (j := 3) rfl
  induction bits with
  | nil =>
      intro restTmp f htmp hc
      simp only [List.nil_append, List.length_nil, List.replicate_zero, List.reverse_nil] at htmp hc ⊢
      have heq : Function.update (Function.update (Function.update f sC []) tmp restTmp) dst (f dst) = f := by
        funext j; by_cases h1' : j = dst
        · subst h1'; simp
        · by_cases h2' : j = tmp
          · subst h2'; simp [Function.update, h1, htmp]
          · by_cases h3' : j = sC
            · subst h3'; simp [Function.update, h3.symm, h2.symm, hc]
            · simp [Function.update, h1', h2', h3']
      rw [heq]; exact stList_popEmpty hi0 (Nat.le_refl _) hc .refl
  | cons b bs ih =>
      intro restTmp f htmp hc
      let f1 := Function.update f sC (List.replicate bs.length true)
      let f2 := Function.update f1 tmp (bs ++ restTmp)
      let f3 := Function.update f2 dst (b :: f2 dst)
      have htb1 : totalBits (stList f1) + 1 = totalBits (stList f) :=
        totalBits_stUpd_pop f sC true (List.replicate bs.length true) (by simpa [List.replicate_succ] using hc)
      have htmp1 : f1 tmp = b :: (bs ++ restTmp) := by simp [f1, Function.update, h2, htmp]
      have htb2 : totalBits (stList f2) + 1 = totalBits (stList f1) := totalBits_stUpd_pop f1 tmp b _ htmp1
      have htb3 : totalBits (stList f3) + 1 = totalBits (stList f) := by
        have h := totalBits_stUpd_cons f2 dst b; change totalBits (stList f3) = _ at h; omega
      have hstep : KReach prog base (stList f) base (stList f3) 3 (totalBits (stList f)) := by
        have hp : KReach prog (if b then base + 3 else base + 2) (stList f2) base (stList f3) 1
            (totalBits (stList f)) := by
          cases b
          · exact stList_push hi2 (by omega) .refl
          · exact stList_push hi3 (by omega) .refl
        exact stList_popBitT hi0 (Nat.le_refl _) (by simpa [List.replicate_succ] using hc)
          (stList_popBit hi1 (by change totalBits (stList f1) ≤ _; omega) htmp1 hp)
      have hih := (ih restTmp f3 (by simp [f3, f2, Function.update, h1])
        (by simp [f3, f2, f1, Function.update, h3.symm, h2.symm])).mono
        (M₂ := totalBits (stList f)) (by omega)
      have hfin : Function.update (Function.update (Function.update f3 sC []) tmp restTmp) dst
            (bs.reverse ++ f3 dst) =
          Function.update (Function.update (Function.update f sC []) tmp restTmp) dst
            ((b :: bs).reverse ++ f dst) := by
        funext j; by_cases hd' : j = dst
        · subst hd'; simp [f3, f2, f1, Function.update, h1.symm, h3, List.reverse_cons, List.append_assoc]
        · by_cases ht' : j = tmp
          · subst ht'; simp [Function.update, h1]
          · by_cases hc' : j = sC
            · subst hc'; simp [f3, f2, f1, Function.update, h3.symm, h2.symm]
            · simp [f3, f2, f1, Function.update, hd', ht', hc']
      rw [hfin] at hih
      simpa only [List.length_cons,
        show 3 + (3 * bs.length + 1) = 3 * (bs.length + 1) + 1 by omega] using hstep.transEq hih

/-- Move one `Val` order-preservingly from `src` to `dst` using `tmp` (`11` instructions). -/
private def kMoveValCode (src tmp dst : Fin 6) (base next : Nat) : KProg 6 :=
  kRevMoveCountCode src tmp base (base + 7) ++ kCountMoveCode tmp dst (base + 7) next

@[simp] private theorem kMoveValCode_len (src tmp dst : Fin 6) (base next : Nat) :
    (kMoveValCode src tmp dst base next).length = 11 := rfl

private theorem kMoveVal_reach {prog : KProg 6} {src tmp dst : Fin 6}
    (hst : src ≠ tmp) (hsd : src ≠ dst) (htd : tmp ≠ dst)
    (hsD : src ≠ sD) (hsC : src ≠ sC) (htD : tmp ≠ sD) (htC : tmp ≠ sC) (hdC : dst ≠ sC)
    {base next : Nat} (hs : KSlice prog base (kMoveValCode src tmp dst base next))
    (v : Val) (rest : Word) {f : Fin 6 → Word}
    (hsrc : f src = encVal v ++ rest) (hd : f sD = []) (hc : f sC = []) :
    KReach prog base (stList f) next
      (stList (Function.update (Function.update f src rest) dst (encVal v ++ f dst)))
      (7 * encSize v + 1) (totalBits (stList f) + 2 * encSize v) := by
  have h1 := kRevMoveCount_reach hst hsD hsC htD htC hs.left v rest hsrc hd hc
  set f1 := Function.update (Function.update (Function.update f src rest)
    tmp ((encVal v).reverse ++ f tmp)) sC (List.replicate (encSize v) true)
  have htb1 : totalBits (stList f1) = totalBits (stList f) + encSize v := by
    have he1 := totalBits_stUpd f src rest; rw [hsrc, List.length_append, encVal_length] at he1
    have he2 := totalBits_stUpd (Function.update f src rest) tmp ((encVal v).reverse ++ f tmp)
    simp only [Function.update, hst.symm, ↓reduceDIte, List.length_append, List.length_reverse,
      encVal_length] at he2
    have he3 : totalBits (stList f1) +
        (Function.update (Function.update f src rest) tmp ((encVal v).reverse ++ f tmp) sC).length =
        totalBits (stList (Function.update (Function.update f src rest) tmp ((encVal v).reverse ++ f tmp))) +
          (List.replicate (encSize v) true).length :=
      totalBits_stUpd _ sC (List.replicate (encSize v) true)
    simp only [Function.update, htC.symm, hsC.symm, ↓reduceDIte, hc, List.length_nil,
      List.length_replicate] at he3
    omega
  have h2 := (kCountMove_reach htd htC hdC hs.right (encVal v).reverse (f tmp) f1
    (by simp [f1, Function.update, htC]) (by simp [f1, encVal_length])).mono
    (M₂ := totalBits (stList f) + 2 * encSize v) (by omega)
  have hfin : Function.update (Function.update (Function.update f1 sC []) tmp (f tmp)) dst
        ((encVal v).reverse.reverse ++ f1 dst) =
      Function.update (Function.update f src rest) dst (encVal v ++ f dst) := by
    funext j; by_cases hd' : j = dst
    · subst hd'; simp [f1, Function.update, hdC, htd.symm, hsd.symm]
    · by_cases ht' : j = tmp
      · subst ht'; simp [Function.update, htd, hst.symm]
      · by_cases hc' : j = sC
        · subst hc'; simp [Function.update, hdC.symm, htC.symm, hsC.symm, hc]
        · by_cases hs' : j = src
          · subst hs'; simp [f1, Function.update, hsd, hst, hsC]
          · simp [f1, Function.update, hd', ht', hc', hs']
  rw [hfin] at h2
  simpa only [List.length_reverse, encVal_length,
    show 4 * encSize v + (3 * encSize v + 1) = 7 * encSize v + 1 by omega] using h1.transEq h2

/-- Phase 2 for `kCopyVal` (`6` instructions). -/
private def kCountCopyCode (tmp src dst : Fin 6) (base next : Nat) : KProg 6 :=
  [ .pop sC next (base + 1) (base + 1),
    .pop tmp next (base + 2) (base + 4),
    .push src false (base + 3),
    .push dst false base,
    .push src true (base + 5),
    .push dst true base ]

@[simp] private theorem kCountCopyCode_len (tmp src dst : Fin 6) (base next : Nat) :
    (kCountCopyCode tmp src dst base next).length = 6 := rfl

private theorem kCountCopy_reach {prog : KProg 6} {tmp src dst : Fin 6}
    (hts : tmp ≠ src) (htd : tmp ≠ dst) (hsd : src ≠ dst)
    (htC : tmp ≠ sC) (hsC : src ≠ sC) (hdC : dst ≠ sC)
    {base next : Nat} (hs : KSlice prog base (kCountCopyCode tmp src dst base next)) (bits : Word) :
    ∀ (restTmp : Word) (f : Fin 6 → Word),
      f tmp = bits ++ restTmp → f sC = List.replicate bits.length true →
      KReach prog base (stList f) next
        (stList (Function.update (Function.update (Function.update (Function.update f sC [])
          tmp restTmp) src (bits.reverse ++ f src)) dst (bits.reverse ++ f dst)))
        (4 * bits.length + 1) (totalBits (stList f)) := by
  have hi0 : prog[base]? = some (.pop sC next (base + 1) (base + 1)) := by
    simpa only [Nat.add_zero] using hs.get (j := 0) rfl
  have hi1 : prog[base + 1]? = some (.pop tmp next (base + 2) (base + 4)) := hs.get (j := 1) rfl
  have hi2 : prog[base + 2]? = some (.push src false (base + 3)) := hs.get (j := 2) rfl
  have hi3 : prog[base + 3]? = some (.push dst false base) := hs.get (j := 3) rfl
  have hi4 : prog[base + 4]? = some (.push src true (base + 5)) := hs.get (j := 4) rfl
  have hi5 : prog[base + 5]? = some (.push dst true base) := hs.get (j := 5) rfl
  induction bits with
  | nil =>
      intro restTmp f htmp hc
      simp only [List.nil_append, List.length_nil, List.replicate_zero, List.reverse_nil] at htmp hc ⊢
      have heq : Function.update (Function.update (Function.update (Function.update f sC [])
          tmp restTmp) src (f src)) dst (f dst) = f := by
        funext j; by_cases h1 : j = dst
        · subst h1; simp
        · by_cases h2 : j = src
          · subst h2; simp [Function.update, hsd]
          · by_cases h3 : j = tmp
            · subst h3; simp [Function.update, htd, hts, htmp]
            · by_cases h4 : j = sC
              · subst h4; simp [Function.update, hdC.symm, hsC.symm, htC.symm, hc]
              · simp [Function.update, h1, h2, h3, h4]
      rw [heq]; exact stList_popEmpty hi0 (Nat.le_refl _) hc .refl
  | cons b bs ih =>
      intro restTmp f htmp hc
      let f1 := Function.update f sC (List.replicate bs.length true)
      let f2 := Function.update f1 tmp (bs ++ restTmp)
      let f3 := Function.update f2 src (b :: f2 src)
      let f4 := Function.update f3 dst (b :: f3 dst)
      have htb1 : totalBits (stList f1) + 1 = totalBits (stList f) :=
        totalBits_stUpd_pop f sC true (List.replicate bs.length true) (by simpa [List.replicate_succ] using hc)
      have htmp1 : f1 tmp = b :: (bs ++ restTmp) := by simp [f1, Function.update, htC, htmp]
      have htb2 : totalBits (stList f2) + 1 = totalBits (stList f1) := totalBits_stUpd_pop f1 tmp b _ htmp1
      have htb3 : totalBits (stList f3) + 1 = totalBits (stList f) := by
        have h := totalBits_stUpd_cons f2 src b; change totalBits (stList f3) = _ at h; omega
      have htb4 : totalBits (stList f4) = totalBits (stList f) := by
        have h := totalBits_stUpd_cons f3 dst b; change totalBits (stList f4) = _ at h; omega
      have hstep : KReach prog base (stList f) base (stList f4) 4 (totalBits (stList f)) := by
        have hp : KReach prog (if b then base + 4 else base + 2) (stList f2) base (stList f4) 2
            (totalBits (stList f)) := by
          cases b
          · exact stList_push hi2 (by omega) (stList_push hi3 (by change totalBits (stList f3) ≤ _; omega) .refl)
          · exact stList_push hi4 (by omega) (stList_push hi5 (by change totalBits (stList f3) ≤ _; omega) .refl)
        exact stList_popBitT hi0 (Nat.le_refl _) (by simpa [List.replicate_succ] using hc)
          (stList_popBit hi1 (by change totalBits (stList f1) ≤ _; omega) htmp1 hp)
      have hih := ih restTmp f4 (by simp [f4, f3, f2, Function.update, htd, hts])
        (by simp [f4, f3, f2, f1, Function.update, hdC.symm, hsC.symm, htC.symm])
      rw [htb4] at hih
      have hfin : Function.update (Function.update (Function.update (Function.update f4 sC [])
            tmp restTmp) src (bs.reverse ++ f4 src)) dst (bs.reverse ++ f4 dst) =
          Function.update (Function.update (Function.update (Function.update f sC [])
            tmp restTmp) src ((b :: bs).reverse ++ f src)) dst ((b :: bs).reverse ++ f dst) := by
        funext j; by_cases hd' : j = dst
        · subst hd'
          simp [f4, f3, f2, f1, Function.update, hsd.symm, htd.symm, hdC,
            List.reverse_cons, List.append_assoc]
        · by_cases hs' : j = src
          · subst hs'
            simp [f4, f3, f2, f1, Function.update, hsd, hts.symm, hsC,
              List.reverse_cons, List.append_assoc]
          · by_cases ht' : j = tmp
            · subst ht'; simp [Function.update, htd, hts]
            · by_cases hc' : j = sC
              · subst hc'; simp [f4, f3, f2, f1, Function.update, hdC.symm, hsC.symm, htC.symm]
              · simp [f4, f3, f2, f1, Function.update, hd', hs', ht', hc']
      rw [hfin] at hih
      simpa only [List.length_cons,
        show 4 + (4 * bs.length + 1) = 4 * (bs.length + 1) + 1 by omega] using hstep.transEq hih

/-- Copy one `Val` from `src` to `dst` using `tmp`, leaving `src` and `tmp` unchanged (`13` instructions). -/
private def kCopyValCode (src tmp dst : Fin 6) (base next : Nat) : KProg 6 :=
  kRevMoveCountCode src tmp base (base + 7) ++ kCountCopyCode tmp src dst (base + 7) next

@[simp] private theorem kCopyValCode_len (src tmp dst : Fin 6) (base next : Nat) :
    (kCopyValCode src tmp dst base next).length = 13 := rfl

private theorem kCopyVal_reach {prog : KProg 6} {src tmp dst : Fin 6}
    (hst : src ≠ tmp) (hsd : src ≠ dst) (htd : tmp ≠ dst)
    (hsD : src ≠ sD) (hsC : src ≠ sC) (htD : tmp ≠ sD) (htC : tmp ≠ sC) (hdC : dst ≠ sC)
    {base next : Nat} (hs : KSlice prog base (kCopyValCode src tmp dst base next))
    (v : Val) (rest : Word) {f : Fin 6 → Word}
    (hsrc : f src = encVal v ++ rest) (hd : f sD = []) (hc : f sC = []) :
    KReach prog base (stList f) next
      (stList (Function.update f dst (encVal v ++ f dst)))
      (8 * encSize v + 1) (totalBits (stList f) + 2 * encSize v) := by
  have h1 := kRevMoveCount_reach hst hsD hsC htD htC hs.left v rest hsrc hd hc
  set f1 := Function.update (Function.update (Function.update f src rest)
    tmp ((encVal v).reverse ++ f tmp)) sC (List.replicate (encSize v) true)
  have htb1 : totalBits (stList f1) = totalBits (stList f) + encSize v := by
    have he1 := totalBits_stUpd f src rest; rw [hsrc, List.length_append, encVal_length] at he1
    have he2 := totalBits_stUpd (Function.update f src rest) tmp ((encVal v).reverse ++ f tmp)
    simp only [Function.update, hst.symm, ↓reduceDIte, List.length_append, List.length_reverse,
      encVal_length] at he2
    have he3 : totalBits (stList f1) +
        (Function.update (Function.update f src rest) tmp ((encVal v).reverse ++ f tmp) sC).length =
        totalBits (stList (Function.update (Function.update f src rest) tmp ((encVal v).reverse ++ f tmp))) +
          (List.replicate (encSize v) true).length :=
      totalBits_stUpd _ sC (List.replicate (encSize v) true)
    simp only [Function.update, htC.symm, hsC.symm, ↓reduceDIte, hc, List.length_nil,
      List.length_replicate] at he3
    omega
  have h2 := (kCountCopy_reach hst.symm htd hsd htC hsC hdC hs.right (encVal v).reverse (f tmp) f1
    (by simp [f1, Function.update, htC]) (by simp [f1, encVal_length])).mono
    (M₂ := totalBits (stList f) + 2 * encSize v) (by omega)
  have hfin : Function.update (Function.update (Function.update (Function.update f1 sC [])
        tmp (f tmp)) src ((encVal v).reverse.reverse ++ f1 src)) dst
        ((encVal v).reverse.reverse ++ f1 dst) =
      Function.update f dst (encVal v ++ f dst) := by
    funext j; by_cases hd' : j = dst
    · subst hd'; simp [f1, Function.update, hdC, htd.symm, hsd.symm]
    · by_cases hs' : j = src
      · subst hs'; simp [f1, Function.update, hsd, hsC, hst, hsrc]
      · by_cases ht' : j = tmp
        · subst ht'; simp [Function.update, htd, hst.symm]
        · by_cases hc' : j = sC
          · subst hc'; simp [Function.update, hdC.symm, hsC.symm, htC.symm, hc]
          · simp [f1, Function.update, hd', hs', ht', hc']
  rw [hfin] at h2
  simpa only [List.length_reverse, encVal_length,
    show 4 * encSize v + (4 * encSize v + 1) = 8 * encSize v + 1 by omega] using h1.transEq h2

/-- Repeat `kMoveValCode` `n` times sequentially (`11 * n` instructions). -/
private def kMoveNCode (src tmp dst : Fin 6) : Nat → Nat → Nat → KProg 6
  | 0, _, _ => []
  | n + 1, base, next =>
      kMoveValCode src tmp dst base (base + 11) ++
        kMoveNCode src tmp dst n (base + 11) next

@[simp] private theorem kMoveNCode_len (src tmp dst : Fin 6) (n base next : Nat) :
    (kMoveNCode src tmp dst n base next).length = 11 * n := by
  induction n generalizing base with
  | zero => simp [kMoveNCode]
  | succ n ih => simp [kMoveNCode, ih]; omega

private theorem kMoveN_sV_sA2 {prog : KProg 6} {n base : Nat}
    (hs : KSlice prog base (kMoveNCode sV sA1 sA2 n base (base + 11 * n))) :
    ∀ (pre : List Val) (_ : pre.length = n) (restV a2 rs : Word),
      ∃ T, T ≤ 8 * encEnvLen pre ∧
        KReach prog base [encEnv pre ++ restV, [], a2, [], [], rs]
          (base + 11 * n) [restV, [], encEnv pre.reverse ++ a2, [], [], rs]
          T (restV.length + a2.length + rs.length + 3 * encEnvLen pre) := by
  induction n generalizing base with
  | zero =>
      intro pre hlen restV a2 rs
      cases pre with
      | nil => exact ⟨0, by omega, by simpa [encEnv] using KReach.refl⟩
      | cons _ _ => simp at hlen
  | succ n ih =>
      intro pre hlen restV a2 rs
      cases pre with
      | nil => simp at hlen
      | cons v vs =>
          simp only [List.length_cons, Nat.succ.injEq] at hlen
          have hmv := kMoveVal_reach (src := sV) (tmp := sA1) (dst := sA2)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            hs.left v (encEnv vs ++ restV) (f := stOf6 (encEnv (v :: vs) ++ restV) [] a2 [] [] rs)
            (by simp [stOf6, encEnv, List.append_assoc]) rfl rfl
          have hsub : KSlice prog (base + 11)
              (kMoveNCode sV sA1 sA2 n (base + 11) ((base + 11) + 11 * n)) := by
            simpa only [kMoveValCode_len, show base + 11 * (n + 1) = (base + 11) + 11 * n by omega] using hs.right
          obtain ⟨T2, hT2, hr2⟩ := ih hsub vs hlen restV (encVal v ++ a2) rs
          have hvpos := encSize_pos v
          have hmv' : KReach prog base [encEnv (v :: vs) ++ restV, [], a2, [], [], rs]
              (base + 11) [encEnv vs ++ restV, [], encVal v ++ a2, [], [], rs]
              (7 * encSize v + 1) (restV.length + a2.length + rs.length + 3 * encEnvLen (v :: vs)) := by
            have hmv0 : KReach prog base [encEnv (v :: vs) ++ restV, [], a2, [], [], rs]
                (base + 11) [encEnv vs ++ restV, [], encVal v ++ a2, [], [], rs]
                (7 * encSize v + 1) (totalBits [encEnv (v :: vs) ++ restV, [], a2, [], [], rs] + 2 * encSize v) := by
              simpa [stList, stOf6, Function.update, sV, sA1, sA2, sD, sC, sR] using hmv
            exact hmv0.mono (by simp only [totalBits, List.length_append, List.length_nil,
              encEnv_length, encEnvLen]; omega)
          have htot := hmv'.trans (hr2.mono
            (M₂ := restV.length + a2.length + rs.length + 3 * encEnvLen (v :: vs))
            (by simp only [List.length_append, encVal_length, encEnvLen]; omega))
          refine ⟨(7 * encSize v + 1) + T2, by simp only [encEnvLen]; omega, ?_⟩
          simpa only [Nat.max_self, show base + 11 + 11 * n = base + 11 * (n + 1) by omega,
            List.reverse_cons, encEnv_append, encEnv, List.append_nil, List.append_assoc] using htot

private theorem kMoveN_sA2_sV {prog : KProg 6} {n base : Nat}
    (hs : KSlice prog base (kMoveNCode sA2 sA1 sV n base (base + 11 * n))) :
    ∀ (pre : List Val) (_ : pre.length = n) (v a1 restA2 rs : Word),
      ∃ T, T ≤ 8 * encEnvLen pre ∧
        KReach prog base [v, a1, encEnv pre ++ restA2, [], [], rs]
          (base + 11 * n) [encEnv pre.reverse ++ v, a1, restA2, [], [], rs]
          T (v.length + a1.length + restA2.length + rs.length + 3 * encEnvLen pre) := by
  induction n generalizing base with
  | zero =>
      intro pre hlen v a1 restA2 rs
      cases pre with
      | nil => exact ⟨0, by omega, by simpa [encEnv] using KReach.refl⟩
      | cons _ _ => simp at hlen
  | succ n ih =>
      intro pre hlen v a1 restA2 rs
      cases pre with
      | nil => simp at hlen
      | cons u us =>
          simp only [List.length_cons, Nat.succ.injEq] at hlen
          have hmv := kMoveVal_reach (src := sA2) (tmp := sA1) (dst := sV)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            hs.left u (encEnv us ++ restA2) (f := stOf6 v a1 (encEnv (u :: us) ++ restA2) [] [] rs)
            (by simp [stOf6, encEnv, List.append_assoc]) rfl rfl
          have hsub : KSlice prog (base + 11)
              (kMoveNCode sA2 sA1 sV n (base + 11) ((base + 11) + 11 * n)) := by
            simpa only [kMoveValCode_len, show base + 11 * (n + 1) = (base + 11) + 11 * n by omega] using hs.right
          obtain ⟨T2, hT2, hr2⟩ := ih hsub us hlen (encVal u ++ v) a1 restA2 rs
          have hupos := encSize_pos u
          have hmv' : KReach prog base [v, a1, encEnv (u :: us) ++ restA2, [], [], rs]
              (base + 11) [encVal u ++ v, a1, encEnv us ++ restA2, [], [], rs]
              (7 * encSize u + 1) (v.length + a1.length + restA2.length + rs.length + 3 * encEnvLen (u :: us)) := by
            have hmv0 : KReach prog base [v, a1, encEnv (u :: us) ++ restA2, [], [], rs]
                (base + 11) [encVal u ++ v, a1, encEnv us ++ restA2, [], [], rs]
                (7 * encSize u + 1) (totalBits [v, a1, encEnv (u :: us) ++ restA2, [], [], rs] + 2 * encSize u) := by
              simpa [stList, stOf6, Function.update, sV, sA1, sA2, sD, sC, sR] using hmv
            exact hmv0.mono (by simp only [totalBits, List.length_append, List.length_nil,
              encEnv_length, encEnvLen]; omega)
          have htot := hmv'.trans (hr2.mono
            (M₂ := v.length + a1.length + restA2.length + rs.length + 3 * encEnvLen (u :: us))
            (by simp only [List.length_append, encVal_length, encEnvLen]; omega))
          refine ⟨(7 * encSize u + 1) + T2, by simp only [encEnvLen]; omega, ?_⟩
          simpa only [Nat.max_self, show base + 11 + 11 * n = base + 11 * (n + 1) by omega,
            List.reverse_cons, encEnv_append, encEnv, List.append_nil, List.append_assoc] using htot

/-- Copy the `idx`-th `Val` down on `sV` onto the top of `sV` (`22 * idx + 24` instructions). -/
private def kPickCode (idx base next : Nat) : KProg 6 :=
  let p1 := base + 11 * idx
  let p2 := p1 + 13
  let p3 := p2 + 11 * idx
  kMoveNCode sV sA1 sA2 idx base p1 ++
    kCopyValCode sV sA2 sA1 p1 p2 ++
    kMoveNCode sA2 sA1 sV idx p2 p3 ++
    kMoveValCode sA1 sA2 sV p3 next

private def kPickLen (idx : Nat) : Nat := 22 * idx + 24

@[simp] private theorem kPickCode_len (idx base next : Nat) :
    (kPickCode idx base next).length = kPickLen idx := by
  simp [kPickCode, kPickLen]; omega

private theorem kPick_reach {prog : KProg 6} {idx base next : Nat}
    (hs : KSlice prog base (kPickCode idx base next))
    {env : List Val} {v : Val} (hget : env[idx]? = some v) (bot rs : Word) :
    ∃ T, T ≤ 16 * encEnvLen env + 2 ∧
      KReach prog base [encEnv env ++ bot, [], [], [], [], rs]
        next [encVal v ++ encEnv env ++ bot, [], [], [], [], rs]
        T (bot.length + rs.length + 4 * encEnvLen env) := by
  have hlt : idx < env.length := (List.getElem?_eq_some_iff.mp hget).1
  let pre := env.take idx
  let suf := env.drop (idx + 1)
  have hsplit : env = pre ++ v :: suf := by
    have h1 := List.take_append_drop idx env
    have h2 : env.drop idx = v :: suf := by
      rw [List.drop_eq_getElem_cons hlt]
      have hv : env[idx] = v := Option.some.inj (by rw [← List.getElem?_eq_getElem hlt, hget])
      rw [hv]
    rw [h2] at h1; exact h1.symm
  have hpre_len : pre.length = idx := List.length_take_of_le (Nat.le_of_lt hlt)
  have hpre_rev_len : pre.reverse.length = idx := by rw [List.length_reverse, hpre_len]
  have hlen_sum : encEnvLen env = encEnvLen pre + encSize v + encEnvLen suf := by
    conv_lhs => rw [hsplit]
    simp only [encEnvLen_append, encEnvLen]; omega
  have hrev_envLen : encEnvLen pre.reverse = encEnvLen pre := by
    have : ∀ xs : List Val, encEnvLen xs.reverse = encEnvLen xs := fun xs => by
      induction xs with
      | nil => rfl
      | cons a as ih => simp [encEnvLen_append, encEnvLen, ih]; omega
    exact this pre
  have h_enc : encEnv env ++ bot = encEnv pre ++ (encVal v ++ (encEnv suf ++ bot)) := by
    conv_lhs => rw [hsplit]
    simp only [encEnv_append, encEnv, List.append_assoc]
  have hs1 := hs.left.left.left
  have hs2 : KSlice prog (base + 11 * idx)
      (kCopyValCode sV sA2 sA1 (base + 11 * idx) (base + 11 * idx + 13)) := by
    simpa only [kMoveNCode_len] using hs.left.left.right
  have hs3 : KSlice prog (base + 11 * idx + 13)
      (kMoveNCode sA2 sA1 sV idx (base + 11 * idx + 13) (base + 11 * idx + 13 + 11 * idx)) := by
    simpa only [List.length_append, kMoveNCode_len, kCopyValCode_len, ← Nat.add_assoc] using hs.left.right
  have hs4 : KSlice prog (base + 11 * idx + 13 + 11 * idx)
      (kMoveValCode sA1 sA2 sV (base + 11 * idx + 13 + 11 * idx) next) := by
    simpa only [List.length_append, kMoveNCode_len, kCopyValCode_len, ← Nat.add_assoc] using hs.right
  obtain ⟨T1, hT1, hr1⟩ := kMoveN_sV_sA2 hs1 pre hpre_len (encVal v ++ (encEnv suf ++ bot)) [] rs
  have hr2 := kCopyVal_reach (src := sV) (tmp := sA2) (dst := sA1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hs2 v (encEnv suf ++ bot)
    (f := stOf6 (encVal v ++ (encEnv suf ++ bot)) [] (encEnv pre.reverse ++ []) [] [] rs)
    rfl rfl rfl
  obtain ⟨T3, hT3, hr3⟩ := kMoveN_sA2_sV hs3 pre.reverse hpre_rev_len
    (encVal v ++ (encEnv suf ++ bot)) (encVal v ++ []) [] rs
  have hr4 := kMoveVal_reach (src := sA1) (tmp := sA2) (dst := sV)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hs4 v []
    (f := stOf6 (encEnv pre.reverse.reverse ++ (encVal v ++ (encEnv suf ++ bot))) (encVal v ++ []) [] [] [] rs)
    rfl rfl rfl
  set M := bot.length + rs.length + 4 * encEnvLen env
  have hr2' : KReach prog (base + 11 * idx)
      [encVal v ++ (encEnv suf ++ bot), [], encEnv pre.reverse ++ [], [], [], rs]
      (base + 11 * idx + 13)
      [encVal v ++ (encEnv suf ++ bot), encVal v ++ [], encEnv pre.reverse ++ [], [], [], rs]
      (8 * encSize v + 1) M := by
    have hr2_0 : KReach prog (base + 11 * idx)
        [encVal v ++ (encEnv suf ++ bot), [], encEnv pre.reverse ++ [], [], [], rs]
        (base + 11 * idx + 13)
        [encVal v ++ (encEnv suf ++ bot), encVal v ++ [], encEnv pre.reverse ++ [], [], [], rs]
        (8 * encSize v + 1)
        (totalBits [encVal v ++ (encEnv suf ++ bot), [], encEnv pre.reverse ++ [], [], [], rs] +
          2 * encSize v) := by
      simpa [stList, stOf6, Function.update, sV, sA1, sA2, sD, sC, sR] using hr2
    exact hr2_0.mono (by simp only [M, totalBits, List.length_append, List.length_nil, encVal_length,
      encEnv_length, hrev_envLen]; omega)
  have hr4' : KReach prog (base + 11 * idx + 13 + 11 * idx)
      [encEnv pre.reverse.reverse ++ (encVal v ++ (encEnv suf ++ bot)), encVal v ++ [], [], [], [], rs]
      next [encVal v ++ (encEnv pre.reverse.reverse ++ (encVal v ++ (encEnv suf ++ bot))), [], [], [], [], rs]
      (7 * encSize v + 1) M := by
    have hr4_0 : KReach prog (base + 11 * idx + 13 + 11 * idx)
        [encEnv pre.reverse.reverse ++ (encVal v ++ (encEnv suf ++ bot)), encVal v ++ [], [], [], [], rs]
        next [encVal v ++ (encEnv pre.reverse.reverse ++ (encVal v ++ (encEnv suf ++ bot))), [], [], [], [], rs]
        (7 * encSize v + 1)
        (totalBits [encEnv pre.reverse.reverse ++ (encVal v ++ (encEnv suf ++ bot)), encVal v ++ [], [], [], [], rs] +
          2 * encSize v) := by
      simpa [stList, stOf6, Function.update, sV, sA1, sA2, sD, sC, sR] using hr4
    exact hr4_0.mono (by simp only [M, totalBits, List.length_append, List.length_nil, List.reverse_reverse,
      encVal_length, encEnv_length]; omega)
  have hM1 : (encVal v ++ (encEnv suf ++ bot)).length + ([] : Word).length + rs.length +
      3 * encEnvLen pre ≤ M := by
    simp only [M, List.length_append, List.length_nil, encVal_length, encEnv_length]; omega
  have hM3 : (encVal v ++ (encEnv suf ++ bot)).length + (encVal v ++ []).length + ([] : Word).length +
      rs.length + 3 * encEnvLen pre.reverse ≤ M := by
    simp only [M, List.length_append, List.length_nil, encVal_length, encEnv_length,
      hrev_envLen]; omega
  have htot := (((hr1.mono hM1).trans hr2').trans (hr3.mono hM3)).trans hr4'
  refine ⟨T1 + (8 * encSize v + 1) + T3 + (7 * encSize v + 1), by omega, ?_⟩
  rw [h_enc]
  simpa only [List.append_nil, List.reverse_reverse, Nat.max_self, h_enc, List.append_assoc] using htot

/-- Replace `v :: a :: rest` on `sV` with `v :: rest` (`25` instructions). -/
private def kUnderDropCode (base next : Nat) : KProg 6 :=
  kMoveValCode sV sA1 sA2 base (base + 11) ++
    kDropValCode sV (base + 11) (base + 14) ++
    kMoveValCode sA2 sA1 sV (base + 14) next

@[simp] private theorem kUnderDropCode_len (base next : Nat) :
    (kUnderDropCode base next).length = 25 := rfl

private theorem kUnderDrop_reach {prog : KProg 6} {base next : Nat}
    (hs : KSlice prog base (kUnderDropCode base next))
    (v a : Val) (rest rs : Word) :
    KReach prog base [encVal v ++ encVal a ++ rest, [], [], [], [], rs]
      next [encVal v ++ rest, [], [], [], [], rs]
      (14 * encSize v + 2 * encSize a + 2)
      (rest.length + rs.length + 3 * encSize v + encSize a) := by
  have hs1 := hs.left.left
  have hs2 : KSlice prog (base + 11) (kDropValCode sV (base + 11) (base + 14)) := by
    simpa only [kMoveValCode_len] using hs.left.right
  have hs3 : KSlice prog (base + 14) (kMoveValCode sA2 sA1 sV (base + 14) next) := by
    simpa only [List.length_append, kMoveValCode_len, kDropValCode_len] using hs.right
  have hr1 := kMoveVal_reach (src := sV) (tmp := sA1) (dst := sA2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hs1 v (encVal a ++ rest) (f := stOf6 (encVal v ++ (encVal a ++ rest)) [] [] [] [] rs) rfl rfl rfl
  have hr2 := kDropVal_reach (src := sV) (by decide) hs2 a rest
    (f := stOf6 (encVal a ++ rest) [] (encVal v ++ []) [] [] rs) rfl rfl
  have hr3 := kMoveVal_reach (src := sA2) (tmp := sA1) (dst := sV)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hs3 v [] (f := stOf6 rest [] (encVal v ++ []) [] [] rs) rfl rfl rfl
  set M := rest.length + rs.length + 3 * encSize v + encSize a
  have hr1' : KReach prog base [encVal v ++ (encVal a ++ rest), [], [], [], [], rs]
      (base + 11) [encVal a ++ rest, [], encVal v ++ [], [], [], rs] (7 * encSize v + 1) M := by
    have hr1_0 : KReach prog base [encVal v ++ (encVal a ++ rest), [], [], [], [], rs]
        (base + 11) [encVal a ++ rest, [], encVal v ++ [], [], [], rs] (7 * encSize v + 1)
        (totalBits [encVal v ++ (encVal a ++ rest), [], [], [], [], rs] + 2 * encSize v) := by
      simpa [stList, stOf6, Function.update, sV, sA1, sA2, sD, sC, sR] using hr1
    exact hr1_0.mono (by simp only [M, totalBits, List.length_append, List.length_nil, encVal_length]; omega)
  have hr2' : KReach prog (base + 11) [encVal a ++ rest, [], encVal v ++ [], [], [], rs]
      (base + 14) [rest, [], encVal v ++ [], [], [], rs] (2 * encSize a) M := by
    have hr2_0 : KReach prog (base + 11) [encVal a ++ rest, [], encVal v ++ [], [], [], rs]
        (base + 14) [rest, [], encVal v ++ [], [], [], rs] (2 * encSize a)
        (totalBits [encVal a ++ rest, [], encVal v ++ [], [], [], rs]) := by
      simpa [stList, stOf6, Function.update, sV, sA1, sA2, sD, sC, sR] using hr2
    exact hr2_0.mono (by simp only [M, totalBits, List.length_append, List.length_nil, encVal_length]; omega)
  have hr3' : KReach prog (base + 14) [rest, [], encVal v ++ [], [], [], rs]
      next [encVal v ++ rest, [], [], [], [], rs] (7 * encSize v + 1) M := by
    have hr3_0 : KReach prog (base + 14) [rest, [], encVal v ++ [], [], [], rs]
        next [encVal v ++ rest, [], [], [], [], rs] (7 * encSize v + 1)
        (totalBits [rest, [], encVal v ++ [], [], [], rs] + 2 * encSize v) := by
      simpa [stList, stOf6, Function.update, sV, sA1, sA2, sD, sC, sR] using hr3
    exact hr3_0.mono (by simp only [M, totalBits, List.length_append, List.length_nil, encVal_length]; omega)
  simpa only [List.append_assoc, Nat.max_self,
    show 7 * encSize v + 1 + 2 * encSize a + (7 * encSize v + 1) =
      14 * encSize v + 2 * encSize a + 2 by omega] using (hr1'.trans hr2').trans hr3'

/-! ### Return-Address Dispatch, Input/Output Wrappers, and `Expr` Compiler -/

/-- LSB-first `w`-bit encoding of return-site index `rid`. -/
private def addrBits : Nat → Nat → Word
  | 0, _ => []
  | w + 1, rid => decide (rid % 2 = 1) :: addrBits w (rid / 2)

@[simp] private theorem addrBits_len (w rid : Nat) : (addrBits w rid).length = w := by
  induction w generalizing rid with
  | zero => rfl
  | succ w ih => simp [addrBits, ih]

/-- Push `addrBits w rid` onto `sR` (`w` instructions; when `w = 0`, empty). -/
private def kPushAddrCode : Nat → Nat → Nat → Nat → KProg 6
  | 0, _, _, _ => []
  | w + 1, rid, base, next =>
      kPushAddrCode w (rid / 2) base (base + w) ++ [.push sR (decide (rid % 2 = 1)) next]

@[simp] private theorem kPushAddrCode_len (w rid base next : Nat) :
    (kPushAddrCode w rid base next).length = w := by
  induction w generalizing rid next with
  | zero => rfl
  | succ w ih => simp [kPushAddrCode, ih]

private theorem kPushAddr_reach {prog : KProg 6} (w rid base next : Nat) :
    KSlice prog base (kPushAddrCode w rid base next) →
    (w = 0 → base = next) →
    ∀ (v rs : Word),
      KReach prog base [v, [], [], [], [], rs] next [v, [], [], [], [], addrBits w rid ++ rs]
        w (v.length + rs.length + w) := by
  induction w generalizing rid next with
  | zero =>
      intro _ h0 v rs
      rw [h0 rfl]; exact .refl
  | succ w ih =>
      intro hs _ v rs
      have h1 := ih (rid / 2) (base + w) hs.left (fun hw => by rw [hw, Nat.add_zero]) v rs
      have hlast : prog[base + w]? = some (.push sR (decide (rid % 2 = 1)) next) := by
        have h := hs.right.get (j := 0) rfl
        simpa only [kPushAddrCode_len, Nat.add_zero] using h
      have h2 : KReach prog (base + w) [v, [], [], [], [], addrBits w (rid / 2) ++ rs]
          next [v, [], [], [], [], addrBits (w + 1) rid ++ rs] 1 (v.length + rs.length + (w + 1)) :=
        .push hlast (by simp only [totalBits, List.length_append, List.length_nil, addrBits_len]; omega)
          .refl
      have htot := (h1.mono (by omega : v.length + rs.length + w ≤ v.length + rs.length + (w + 1))).trans h2
      simpa only [Nat.max_self] using htot

/-- Partition a list into even-indexed and odd-indexed entries. -/
private def splitParity {α : Type} : List α → List α × List α
  | [] => ([], [])
  | [a] => ([a], [])
  | a :: b :: rest =>
      let p := splitParity rest
      (a :: p.1, b :: p.2)

private theorem splitParity_getElem? {α : Type} : ∀ (xs : List α) (i : Nat),
    (if i % 2 = 0 then (splitParity xs).1[i / 2]? else (splitParity xs).2[i / 2]?) = xs[i]?
  | [], i => by cases i <;> simp [splitParity]
  | [a], i => by
      cases i with
      | zero => simp [splitParity]
      | succ i =>
          cases i with
          | zero => simp [splitParity]
          | succ i => split_ifs <;> simp [splitParity]
  | a :: b :: rest, i => by
      cases i with
      | zero => simp [splitParity]
      | succ i =>
          cases i with
          | zero => simp [splitParity]
          | succ i =>
              have hmod : (i + 2) % 2 = i % 2 := by omega
              have hdiv : (i + 2) / 2 = i / 2 + 1 := by omega
              have hih := splitParity_getElem? rest i
              simp only [splitParity, hmod, hdiv] at hih ⊢
              split_ifs at hih ⊢ <;> simpa using hih

/-- Binary decision-tree return dispatcher popping `w` bits from `sR` (`2^(w+1) - 1` instructions). -/
private def kRetDispatchCode : Nat → List Nat → Nat → Nat → KProg 6
  | 0, targets, fb, _ => [.pop sD (targets.getD 0 fb) fb fb]
  | w + 1, targets, fb, base =>
      let p := splitParity targets
      let c0 := kRetDispatchCode w p.1 fb (base + 1)
      let c1 := kRetDispatchCode w p.2 fb (base + 1 + c0.length)
      [.pop sR fb (base + 1) (base + 1 + c0.length)] ++ c0 ++ c1

private theorem kRetDispatch_reach {prog : KProg 6} (w : Nat) :
    ∀ (targets : List Nat) (fb base rid tgt : Nat) (v rs : Word),
      KSlice prog base (kRetDispatchCode w targets fb base) →
      targets[rid]? = some tgt → rid < 2 ^ w →
      KReach prog base [v, [], [], [], [], addrBits w rid ++ rs]
        tgt [v, [], [], [], [], rs] (w + 1) (v.length + rs.length + w) := by
  induction w with
  | zero =>
      intro targets fb base rid tgt v rs hs hget hlt
      have hrid : rid = 0 := by simp at hlt; omega
      subst hrid
      have h0 : prog[base]? = some (.pop sD (targets.getD 0 fb) fb fb) := by
        simpa only [Nat.add_zero] using hs.get (j := 0) rfl
      have hgd : targets.getD 0 fb = tgt := by
        simp only [List.getD_eq_getElem?_getD, hget, Option.getD_some]
      rw [hgd] at h0
      exact .popEmpty h0 (by simp [totalBits, addrBits]) rfl .refl
  | succ w ih =>
      intro targets fb base rid tgt v rs hs hget hlt
      let p := splitParity targets
      let c0 := kRetDispatchCode w p.1 fb (base + 1)
      let c1 := kRetDispatchCode w p.2 fb (base + 1 + c0.length)
      have h0 : prog[base]? = some (.pop sR fb (base + 1) (base + 1 + c0.length)) := by
        simpa only [Nat.add_zero] using hs.left.left.get (j := 0) rfl
      have hs0 : KSlice prog (base + 1) c0 := by
        simpa only [List.length_singleton] using hs.left.right
      have hs1 : KSlice prog (base + 1 + c0.length) c1 := by
        simpa only [List.length_append, List.length_singleton, ← Nat.add_assoc] using hs.right
      have hsp := splitParity_getElem? targets rid
      have hdiv_lt : rid / 2 < 2 ^ w := by rw [Nat.pow_succ] at hlt; omega
      have hbit : [v, [], [], [], [], addrBits (w + 1) rid ++ rs].getD sR.1 [] =
          decide (rid % 2 = 1) :: (addrBits w (rid / 2) ++ rs) := rfl
      have hM : totalBits [v, [], [], [], [], addrBits (w + 1) rid ++ rs] ≤
          v.length + rs.length + (w + 1) := by
        simp only [totalBits, List.length_append, List.length_nil, addrBits_len]; omega
      by_cases hpar : rid % 2 = 0
      · have hdec : decide (rid % 2 = 1) = false := by simp; omega
        have hget0 : p.1[rid / 2]? = some tgt := by
          simp only [hpar, ↓reduceIte] at hsp; exact hsp.trans hget
        have hih := (ih p.1 fb (base + 1) (rid / 2) tgt v rs hs0 hget0 hdiv_lt).mono
          (M₂ := v.length + rs.length + (w + 1)) (by omega)
        have hstep := KReach.popBit h0 hM hbit
          (by simpa only [hdec, Bool.false_eq_true, ↓reduceIte, sR, List.set_cons_succ,
            List.set_cons_zero] using hih)
        simpa only [show w + 1 + 1 = w + 1 + 1 from rfl] using hstep
      · have hdec : decide (rid % 2 = 1) = true := by simp; omega
        have hget1 : p.2[rid / 2]? = some tgt := by
          simp only [hpar, ↓reduceIte] at hsp; exact hsp.trans hget
        have hih := (ih p.2 fb (base + 1 + c0.length) (rid / 2) tgt v rs hs1 hget1 hdiv_lt).mono
          (M₂ := v.length + rs.length + (w + 1)) (by omega)
        have hstep := KReach.popBit h0 hM hbit
          (by simpa only [hdec, ↓reduceIte, sR, List.set_cons_succ, List.set_cons_zero] using hih)
        exact hstep

/-- Entry prologue converting raw input word `x` on `sV` to `encVal (wordToVal x)` (`11` instructions). -/
private def kWordToValCode (base next : Nat) : KProg 6 :=
  kDrainCode sV sA1 base (base + 3) ++
    [ .push sV false (base + 4),
      .pop sA1 next (base + 5) (base + 7),
      .push sV false (base + 6),
      .push sV true (base + 4),
      .push sV false (base + 8),
      .push sV false (base + 9),
      .push sV true (base + 10),
      .push sV true (base + 4) ]

@[simp] private theorem kWordToValCode_len (base next : Nat) :
    (kWordToValCode base next).length = 11 := rfl

private theorem kWordToVal_reach {prog : KProg 6} {base next : Nat}
    (hs : KSlice prog base (kWordToValCode base next)) (x : Word) :
    ∃ T, T ≤ 7 * x.length + 3 ∧
      KReach prog base [x, [], [], [], [], []] next [encVal (wordToVal x), [], [], [], [], []]
        T (5 * x.length + 1) := by
  have hd := kDrain_reach (src := sV) (dst := sA1) (by decide) hs.left x
    (stOf6 x [] [] [] [] []) rfl
  rw [stList_stOf6] at hd
  have hd' : KReach prog base [x, [], [], [], [], []] (base + 3) [[], x.reverse, [], [], [], []]
      (2 * x.length + 1) (5 * x.length + 1) := by
    have hd0 : KReach prog base [x, [], [], [], [], []] (base + 3) [[], x.reverse, [], [], [], []]
        (2 * x.length + 1) (totalBits [x, [], [], [], [], []]) := by
      simpa [stList, stOf6, Function.update, sV, sA1, sA2, sD, sC, sR] using hd
    exact hd0.mono (by simp [totalBits]; omega)
  have hsR := hs.right
  have hi3 : prog[base + 3]? = some (.push sV false (base + 4)) := by
    simpa only [kDrainCode_len, Nat.add_zero] using hsR.get (j := 0) rfl
  have hi4 : prog[base + 4]? = some (.pop sA1 next (base + 5) (base + 7)) := by
    simpa only [kDrainCode_len] using hsR.get (j := 1) rfl
  have hi5 : prog[base + 5]? = some (.push sV false (base + 6)) := by
    simpa only [kDrainCode_len] using hsR.get (j := 2) rfl
  have hi6 : prog[base + 6]? = some (.push sV true (base + 4)) := by
    simpa only [kDrainCode_len] using hsR.get (j := 3) rfl
  have hi7 : prog[base + 7]? = some (.push sV false (base + 8)) := by
    simpa only [kDrainCode_len] using hsR.get (j := 4) rfl
  have hi8 : prog[base + 8]? = some (.push sV false (base + 9)) := by
    simpa only [kDrainCode_len] using hsR.get (j := 5) rfl
  have hi9 : prog[base + 9]? = some (.push sV true (base + 10)) := by
    simpa only [kDrainCode_len] using hsR.get (j := 6) rfl
  have hi10 : prog[base + 10]? = some (.push sV true (base + 4)) := by
    simpa only [kDrainCode_len] using hsR.get (j := 7) rfl
  have hloop : ∀ (rev acc : Word),
      ∃ T, T ≤ 5 * rev.length + 1 ∧
        KReach prog (base + 4) [encVal (wordToVal acc), rev, [], [], [], []]
          next [encVal (wordToVal (rev.reverse ++ acc)), [], [], [], [], []]
          T (5 * (rev.length + acc.length) + 1) := by
    intro rev
    induction rev with
    | nil =>
        intro acc
        refine ⟨1, by omega, .popEmpty hi4 ?_ rfl .refl⟩
        have := encSize_wordToVal acc
        simp only [totalBits, List.length_nil, encVal_length]; omega
    | cons b rev ih =>
        intro acc
        obtain ⟨T2, hT2, hr2⟩ := ih (b :: acc)
        have hacc_sz := encSize_wordToVal acc
        have hstep : ∃ T1, T1 ≤ 5 ∧
            KReach prog (base + 4) [encVal (wordToVal acc), b :: rev, [], [], [], []]
              (base + 4) [encVal (wordToVal (b :: acc)), rev, [], [], [], []]
              T1 (5 * (rev.length + 1 + acc.length) + 1) := by
          cases b
          · refine ⟨3, by omega, .popBit hi4 ?_ rfl (.push hi5 ?_ (.push hi6 ?_ .refl))⟩ <;>
              (simp [totalBits, sV, sA1, encVal_length]; omega)
          · refine ⟨5, by omega, .popBit hi4 ?_ rfl (.push hi7 ?_ (.push hi8 ?_
              (.push hi9 ?_ (.push hi10 ?_ .refl))))⟩ <;>
              (simp [totalBits, sV, sA1, encVal_length]; omega)
        obtain ⟨T1, hT1, hr1⟩ := hstep
        have htot := hr1.trans (hr2.mono
          (M₂ := 5 * (rev.length + 1 + acc.length) + 1) (by simp only [List.length_cons]; omega))
        refine ⟨T1 + T2, by simp only [List.length_cons]; omega, ?_⟩
        simpa only [List.length_cons, Nat.max_self, List.reverse_cons, List.append_assoc,
          List.singleton_append] using htot
  obtain ⟨Tl, hTl, hrl⟩ := hloop x.reverse []
  have hpush0 : KReach prog (base + 3) [[], x.reverse, [], [], [], []]
      (base + 4) [encVal (wordToVal []), x.reverse, [], [], [], []] 1 (5 * x.length + 1) :=
    .push hi3 (by simp [totalBits]; omega) .refl
  have htot := (hd'.trans hpush0).trans
    (hrl.mono (M₂ := 5 * x.length + 1) (by simp only [List.length_reverse, List.length_nil]; omega))
  refine ⟨(2 * x.length + 1) + 1 + Tl, by simp only [List.length_reverse] at hTl; omega, ?_⟩
  simpa only [Nat.max_self, List.reverse_reverse, List.append_nil] using htot

/-- Exit epilogue halting a `BinaryMachine` with `b` from `encVal (boolToVal b)` (`3` instructions). -/
private def kHaltValBoolCode (base : Nat) : KProg 6 :=
  [ .pop sV (base + 1) (base + 1) (base + 2),
    .haltBool false,
    .haltBool true ]

@[simp] private theorem kHaltValBoolCode_len (base : Nat) : (kHaltValBoolCode base).length = 3 := rfl

private theorem kHaltValBool_exec {prog : KProg 6} {base : Nat}
    (hs : KSlice prog base (kHaltValBoolCode base)) (b : Bool) :
    KExec prog base [encVal (boolToVal b), [], [], [], [], []] 1 3 (Sum.inl b) := by
  have hi0 : prog[base]? = some (.pop sV (base + 1) (base + 1) (base + 2)) := by
    simpa only [Nat.add_zero] using hs.get (j := 0) rfl
  have hi1 : prog[base + 1]? = some (.haltBool false) := hs.get (j := 1) rfl
  have hi2 : prog[base + 2]? = some (.haltBool true) := hs.get (j := 2) rfl
  cases b
  · exact .popBit hi0 (by decide) rfl (.haltBool hi1 (by decide))
  · exact .popBit hi0 (by decide) rfl (.haltBool hi2 (by decide))

/-- Exit epilogue decoding `encVal (wordToVal q)` on `sV` to raw `q` and executing `.haltWord` (`10` instructions). -/
private def kHaltValWordCode (base : Nat) : KProg 6 :=
  [ .pop sV (base + 6) (base + 6) (base + 1),
    .pop sV (base + 6) (base + 2) (base + 3),
    .push sA1 false base,
    .pop sV (base + 6) (base + 4) (base + 4),
    .pop sV (base + 6) (base + 5) (base + 5),
    .push sA1 true base ] ++
    kDrainCode sA1 sV (base + 6) (base + 9) ++
    [ .haltWord ]

@[simp] private theorem kHaltValWordCode_len (base : Nat) : (kHaltValWordCode base).length = 10 := rfl

private theorem kHaltValWord_exec {prog : KProg 6} {base : Nat}
    (hs : KSlice prog base (kHaltValWordCode base)) (q : Word) :
    ∃ T, T ≤ 7 * q.length + 2 ∧
      KExec prog base [encVal (wordToVal q), [], [], [], [], []] T (4 * q.length + 1) (Sum.inr q) := by
  have hsPre := hs.left.left
  have hsDr : KSlice prog (base + 6) (kDrainCode sA1 sV (base + 6) (base + 9)) := hs.left.right
  have hi9 : prog[base + 9]? = some .haltWord := by
    simpa only [List.length_append, List.length_cons, List.length_nil, kDrainCode_len, Nat.add_zero] using
      hs.right.get (j := 0) rfl
  have hi0 : prog[base]? = some (.pop sV (base + 6) (base + 6) (base + 1)) := by
    simpa only [Nat.add_zero] using hsPre.get (j := 0) rfl
  have hi1 : prog[base + 1]? = some (.pop sV (base + 6) (base + 2) (base + 3)) := hsPre.get (j := 1) rfl
  have hi2 : prog[base + 2]? = some (.push sA1 false base) := hsPre.get (j := 2) rfl
  have hi3 : prog[base + 3]? = some (.pop sV (base + 6) (base + 4) (base + 4)) := hsPre.get (j := 3) rfl
  have hi4 : prog[base + 4]? = some (.pop sV (base + 6) (base + 5) (base + 5)) := hsPre.get (j := 4) rfl
  have hi5 : prog[base + 5]? = some (.push sA1 true base) := hsPre.get (j := 5) rfl
  have hdec : ∀ (xs acc : Word),
      ∃ T, T ≤ 5 * xs.length + 1 ∧
        KReach prog base [encVal (wordToVal xs), acc, [], [], [], []]
          (base + 6) [[], xs.reverse ++ acc, [], [], [], []]
          T (4 * xs.length + acc.length + 1) := by
    intro xs
    induction xs with
    | nil =>
        intro acc
        exact ⟨1, by omega, .popBit (b := false) (rest := []) hi0
          (by simp [totalBits, wordToVal, encVal]; omega) rfl .refl⟩
    | cons b xs ih =>
        intro acc
        obtain ⟨T2, hT2, hr2⟩ := ih (b :: acc)
        have hxs_sz := encSize_wordToVal xs
        have hstep : ∃ T1, T1 ≤ 5 ∧
            KReach prog base [encVal (wordToVal (b :: xs)), acc, [], [], [], []]
              base [encVal (wordToVal xs), b :: acc, [], [], [], []]
              T1 (4 * (xs.length + 1) + acc.length + 1) := by
          cases b
          · refine ⟨3, by omega, .popBit hi0 ?_ rfl (.popBit hi1 ?_ rfl (.push hi2 ?_ .refl))⟩ <;>
              (simp [totalBits, wordToVal, boolToVal, encVal, sV, sA1, encVal_length]; omega)
          · refine ⟨5, by omega, .popBit hi0 ?_ rfl (.popBit hi1 ?_ rfl (.popBit hi3 ?_ rfl
              (.popBit hi4 ?_ rfl (.push hi5 ?_ .refl))))⟩ <;>
              (simp [totalBits, wordToVal, boolToVal, encVal, sV, sA1, encVal_length]; omega)
        obtain ⟨T1, hT1, hr1⟩ := hstep
        have htot := hr1.trans (hr2.mono
          (M₂ := 4 * (xs.length + 1) + acc.length + 1) (by simp only [List.length_cons]; omega))
        refine ⟨T1 + T2, by simp only [List.length_cons]; omega, ?_⟩
        simpa only [List.length_cons, Nat.max_self, List.reverse_cons, List.append_assoc,
          List.singleton_append] using htot
  obtain ⟨Td, hTd, hrd⟩ := hdec q []
  have hdr := kDrain_reach (src := sA1) (dst := sV) (by decide) hsDr q.reverse
    (stOf6 [] q.reverse [] [] [] []) rfl
  have hdr' : KReach prog (base + 6) [[], q.reverse, [], [], [], []] (base + 9)
      [q, [], [], [], [], []] (2 * q.length + 1) (4 * q.length + 1) := by
    have hdr0 : KReach prog (base + 6) [[], q.reverse, [], [], [], []] (base + 9)
        [q, [], [], [], [], []] (2 * q.length + 1) (totalBits [[], q.reverse, [], [], [], []]) := by
      simpa [stList, stOf6, Function.update, sV, sA1, sA2, sD, sC, sR] using hdr
    exact hdr0.mono (by simp [totalBits]; omega)
  have hh : KExec prog (base + 9) [q, [], [], [], [], []] 0 (4 * q.length + 1) (Sum.inr q) :=
    .haltWord hi9 (by simp [totalBits]; omega)
  have h1 : KReach prog base [encVal (wordToVal q), [], [], [], [], []]
      (base + 9) [q, [], [], [], [], []] (Td + (2 * q.length + 1)) (4 * q.length + 1) := by
    have h := (hrd.mono (M₂ := 4 * q.length + 1) (by simp only [List.length_nil]; omega)).trans
      (by simpa only [List.append_nil] using hdr')
    simpa only [List.append_nil, Nat.max_self] using h
  refine ⟨Td + (2 * q.length + 1), by omega, ?_⟩
  simpa only [Nat.add_zero, Nat.max_self] using h1.toExec hh

/-- First-order A-normal-form recursive expressions over `Val`. -/
inductive Expr where
  | var (idx : Nat) : Expr
  | nil : Expr
  | cons (i j : Nat) : Expr
  | letIn (e1 e2 : Expr) : Expr
  | matchCons (idx : Nat) (onNil onCons : Expr) : Expr
  | call (fn argIdx : Nat) : Expr
  deriving DecidableEq, Repr

/-- Frame-independent big-step operational semantics for `Expr` with a single combined step/space bound `B`. -/
inductive EvalExpr (fns : List Expr) : List Val → Expr → Val → Nat → Prop where
  | var {env idx v} (h : env[idx]? = some v) :
      EvalExpr fns env (.var idx) v (16 * encEnvLen env + 2)
  | nil {env} :
      EvalExpr fns env .nil .nil (encEnvLen env + 1)
  | cons {env i j a b} (hi : env[i]? = some a) (hj : env[j]? = some b) :
      EvalExpr fns env (.cons i j) (.cons a b) (48 * encEnvLen env + 5)
  | letIn {env e1 e2 v1 v2 B1 B2}
      (h1 : EvalExpr fns env e1 v1 B1)
      (h2 : EvalExpr fns (v1 :: env) e2 v2 B2) :
      EvalExpr fns env (.letIn e1 e2) v2
        (B1 + B2 + 16 * (encSize v1 + encSize v2) + encEnvLen env + 2)
  | matchNil {env idx onNil onCons v B}
      (hget : env[idx]? = some .nil)
      (h1 : EvalExpr fns env onNil v B) :
      EvalExpr fns env (.matchCons idx onNil onCons) v (B + 16 * encEnvLen env + 3)
  | matchCons {env idx onNil onCons a b v B}
      (hget : env[idx]? = some (.cons a b))
      (h1 : EvalExpr fns (a :: b :: env) onCons v B) :
      EvalExpr fns env (.matchCons idx onNil onCons) v
        (B + 16 * encEnvLen env + 32 * (encSize v + encSize a + encSize b) + 7)
  | call {env fn argIdx body a v B}
      (hfn : fns[fn]? = some body)
      (harg : env[argIdx]? = some a)
      (hbody : EvalExpr fns [a] body v B) :
      EvalExpr fns env (.call fn argIdx) v
        (B + 16 * encEnvLen env + 16 * (encSize v + encSize a) + 6)
  | mono {env e v B1 B2} (hle : B1 ≤ B2) (h : EvalExpr fns env e v B1) :
      EvalExpr fns env e v B2

/-- Count the number of `.call` nodes inside an `Expr`. -/
private def countCalls : Expr → Nat
  | .var _ | .nil | .cons _ _ => 0
  | .letIn e1 e2 => countCalls e1 + countCalls e2
  | .matchCons _ e1 e2 => countCalls e1 + countCalls e2
  | .call _ _ => 1

/-- Exact `KProg 6` instruction length of a compiled `Expr` at return-address width `W`. -/
private def exprCodeLen (W : Nat) : Expr → Nat
  | .var idx => kPickLen idx
  | .nil => 1
  | .cons i j => kPickLen j + kPickLen (i + 1) + 1
  | .letIn e1 e2 => exprCodeLen W e1 + exprCodeLen W e2 + 25
  | .matchCons idx e1 e2 => kPickLen idx + 1 + exprCodeLen W e1 + exprCodeLen W e2 + 50
  | .call _ argIdx => kPickLen argIdx + W + 1

/-- Compile an `Expr` at `(base, next)` with return-site counter `retStart`, returning `(code, retTargets)`. -/
private def compileExprAt (fnEntries : List Nat) (W fb : Nat) :
    Nat → Nat → Nat → Expr → KProg 6 × List Nat
  | base, next, _, .var idx => (kPickCode idx base next, [])
  | _, next, _, .nil => ([.push sV false next], [])
  | base, next, _, .cons i j =>
      let p1 := base + kPickLen j
      let p2 := p1 + kPickLen (i + 1)
      (kPickCode j base p1 ++ kPickCode (i + 1) p1 p2 ++ [.push sV true next], [])
  | base, next, retStart, .letIn e1 e2 =>
      let p1 := base + exprCodeLen W e1
      let p2 := p1 + exprCodeLen W e2
      let r1 := compileExprAt fnEntries W fb base p1 retStart e1
      let r2 := compileExprAt fnEntries W fb p1 p2 (retStart + countCalls e1) e2
      (r1.1 ++ r2.1 ++ kUnderDropCode p2 next, r1.2 ++ r2.2)
  | base, next, retStart, .matchCons idx e1 e2 =>
      let pPop := base + kPickLen idx
      let pNil := pPop + 1
      let pCons := pNil + exprCodeLen W e1
      let pUd1 := pCons + exprCodeLen W e2
      let pUd2 := pUd1 + 25
      let r1 := compileExprAt fnEntries W fb pNil next retStart e1
      let r2 := compileExprAt fnEntries W fb pCons pUd1 (retStart + countCalls e1) e2
      (kPickCode idx base pPop ++ [.pop sV fb pNil pCons] ++ r1.1 ++ r2.1 ++
        kUnderDropCode pUd1 pUd2 ++ kUnderDropCode pUd2 next, r1.2 ++ r2.2)
  | base, next, retStart, .call fn argIdx =>
      let p1 := base + kPickLen argIdx
      let p2 := p1 + W
      (kPickCode argIdx base p1 ++ kPushAddrCode W retStart p1 p2 ++
        [.pop sD (fnEntries.getD fn fb) fb fb], [next])

private theorem compileExprAt_lens (fnEntries : List Nat) (W fb : Nat) (e : Expr) :
    ∀ base next retStart,
      (compileExprAt fnEntries W fb base next retStart e).1.length = exprCodeLen W e ∧
      (compileExprAt fnEntries W fb base next retStart e).2.length = countCalls e := by
  induction e with
  | var idx => intro _ _ _; simp [compileExprAt, exprCodeLen, countCalls]
  | nil => intro _ _ _; simp [compileExprAt, exprCodeLen, countCalls]
  | cons i j => intro _ _ _; simp [compileExprAt, exprCodeLen, countCalls]; omega
  | letIn e1 e2 ih1 ih2 =>
      intro base next retStart
      have h1 := ih1 base (base + exprCodeLen W e1) retStart
      have h2 := ih2 (base + exprCodeLen W e1) (base + exprCodeLen W e1 + exprCodeLen W e2)
        (retStart + countCalls e1)
      simp only [compileExprAt, exprCodeLen, countCalls, List.length_append, kUnderDropCode_len,
        h1.1, h1.2, h2.1, h2.2, and_self]
  | matchCons idx e1 e2 ih1 ih2 =>
      intro base next retStart
      have h1 := ih1 (base + kPickLen idx + 1) next retStart
      have h2 := ih2 (base + kPickLen idx + 1 + exprCodeLen W e1)
        (base + kPickLen idx + 1 + exprCodeLen W e1 + exprCodeLen W e2) (retStart + countCalls e1)
      constructor
      · dsimp only [compileExprAt, exprCodeLen]
        simp only [List.length_append, kPickCode_len, List.length_singleton, kUnderDropCode_len,
          h1.1, h2.1]
      · dsimp only [compileExprAt, countCalls]
        rw [List.length_append, h1.2, h2.2]
  | call fn argIdx =>
      intro _ _ _; simp [compileExprAt, exprCodeLen, countCalls]; omega

/-- Total static call sites in a list of function bodies. -/
private def countCallsFns : List Expr → Nat
  | [] => 0
  | e :: es => countCalls e + countCallsFns es

/-- Compiled `KProg 6` length of one function (`body` + `kUnderDrop` + return jump). -/
private def fnCodeLen (W : Nat) (e : Expr) : Nat := exprCodeLen W e + 26

/-- Total `KProg 6` length of all compiled functions in `fns`. -/
private def fnsTotalLen (W : Nat) : List Expr → Nat
  | [] => 0
  | e :: es => fnCodeLen W e + fnsTotalLen W es

/-- Entry PCs of each function starting at `base`. -/
private def fnEntriesFrom (W : Nat) : Nat → List Expr → List Nat
  | _, [] => []
  | cur, e :: es => cur :: fnEntriesFrom W (cur + fnCodeLen W e) es

/-- Compile all function bodies sequentially, returning `(code, allRetTargets)`. -/
private def compileFnsAux (fnEntries : List Nat) (W retDisp fb : Nat) :
    Nat → Nat → List Expr → KProg 6 × List Nat
  | _, _, [] => ([], [])
  | cur, retStart, e :: es =>
      let pUd := cur + exprCodeLen W e
      let pRet := pUd + 25
      let r1 := compileExprAt fnEntries W fb cur pUd retStart e
      let fnCode := r1.1 ++ kUnderDropCode pUd pRet ++ [.pop sD retDisp fb fb]
      let rRest := compileFnsAux fnEntries W retDisp fb (cur + fnCodeLen W e)
        (retStart + countCalls e) es
      (fnCode ++ rRest.1, r1.2 ++ rRest.2)

private theorem compileFnsAux_lens (fnEntries : List Nat) (W retDisp fb : Nat) (es : List Expr) :
    ∀ cur retStart,
      (compileFnsAux fnEntries W retDisp fb cur retStart es).1.length = fnsTotalLen W es ∧
      (compileFnsAux fnEntries W retDisp fb cur retStart es).2.length = countCallsFns es := by
  induction es with
  | nil => intro _ _; simp [compileFnsAux, fnsTotalLen, countCallsFns]
  | cons e es ih =>
      intro cur retStart
      have h1 := compileExprAt_lens fnEntries W fb e cur (cur + exprCodeLen W e) retStart
      have h2 := ih (cur + fnCodeLen W e) (retStart + countCalls e)
      constructor
      · dsimp only [compileFnsAux, fnsTotalLen]
        simp only [List.length_append, List.length_singleton, kUnderDropCode_len, h1.1, h2.1]
        dsimp only [fnCodeLen]
      · dsimp only [compileFnsAux, countCallsFns]
        rw [List.length_append, h1.2, h2.2]

/-- Layout and compilation of a full `Expr` function table with an arbitrary exit epilogue `exitCode`. -/
private def compileExprProgCore (fns : List Expr) (exitCode : Nat → KProg 6) (exitLen : Nat) :
    KProg 6 :=
  let W := SanthanamMA1LowerBound.bitLen (countCallsFns fns + 1)
  let callMainPc := 11
  let exitPc := callMainPc + W + 1
  let fnsBase := exitPc + exitLen
  let retDispPc := fnsBase + fnsTotalLen W fns
  let entries := fnEntriesFrom W fnsBase fns
  let fb := retDispPc
  let compiled := compileFnsAux entries W retDispPc fb fnsBase 1 fns
  let allTargets := exitPc :: compiled.2
  kWordToValCode 0 callMainPc ++
    kPushAddrCode W 0 callMainPc (callMainPc + W) ++
    [.pop sD (entries.getD 0 fb) fb fb] ++
    exitCode exitPc ++
    compiled.1 ++
    kRetDispatchCode W allTargets fb retDispPc

/-- Compile a `Bool`-returning `Expr` program table into a `BinaryMachine.Program`. -/
def compileExprProgBM (fns : List Expr) : BinaryMachine.Program :=
  compileKProg 6 (compileExprProgCore fns kHaltValBoolCode 3)

/-- Compile a `Word`-returning `Expr` program table into an `OracleTapeMachine.Program` querying `O`. -/
def compileExprProgOTM (fns : List Expr) : OracleTapeMachine.Program :=
  compileKProgOTM 6 (compileExprProgCore fns kHaltValWordCode 10)

private theorem fnEntriesFrom_getElem? (W : Nat) (es : List Expr) :
    ∀ (cur fn : Nat) (body : Expr), es[fn]? = some body →
      ∃ off retOff,
        retOff + countCalls body ≤ countCallsFns es ∧
        GetElem?.getElem? (fnEntriesFrom W cur es) fn = some (cur + off) ∧
        (∀ fnEntries retDisp fb retStart,
          let r := compileFnsAux fnEntries W retDisp fb cur retStart es
          let bodyPair := compileExprAt fnEntries W fb (cur + off) (cur + off + exprCodeLen W body)
            (retStart + retOff) body
          (∀ j < bodyPair.1.length, r.1[off + j]? = bodyPair.1[j]?) ∧
          (∀ j < 25, r.1[off + exprCodeLen W body + j]? =
            GetElem?.getElem? (kUnderDropCode (cur + off + exprCodeLen W body)
              (cur + off + exprCodeLen W body + 25)) j) ∧
          r.1[off + exprCodeLen W body + 25]? = some (.pop sD retDisp fb fb) ∧
          (∀ j < bodyPair.2.length, r.2[retOff + j]? = bodyPair.2[j]?)) := by
  induction es with
  | nil => intro _ _ _ h; simp at h
  | cons e es ih =>
      intro cur fn body h
      cases fn with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at h
          subst h
          refine ⟨0, 0, by simp [countCallsFns], by simp [fnEntriesFrom],
            fun fnEntries retDisp fb retStart => ?_⟩
          have hlens := compileExprAt_lens fnEntries W fb e cur (cur + exprCodeLen W e) retStart
          simp only [Nat.add_zero, Nat.zero_add, compileFnsAux]
          refine ⟨fun j hj => ?_, fun j hj => ?_, ?_, fun j hj => ?_⟩
          · rw [List.append_assoc, List.append_assoc, List.getElem?_append_left hj]
          · rw [List.append_assoc, List.append_assoc,
              List.getElem?_append_right (by rw [hlens.1]; omega), hlens.1,
              Nat.add_sub_cancel_left, List.getElem?_append_left (by simp [hj])]
          · rw [List.append_assoc, List.append_assoc,
              List.getElem?_append_right (by rw [hlens.1]; omega), hlens.1,
              Nat.add_sub_cancel_left, List.getElem?_append_right (by simp), kUnderDropCode_len,
              Nat.sub_self, List.getElem?_append_left (by simp), List.getElem?_cons_zero]
          · rw [List.getElem?_append_left hj]
      | succ fn =>
          simp only [List.getElem?_cons_succ] at h
          obtain ⟨off, retOff, hrc, hent, hspec⟩ := ih (cur + fnCodeLen W e) fn body h
          refine ⟨fnCodeLen W e + off, countCalls e + retOff, by simp [countCallsFns]; omega, ?_,
            fun fnEntries retDisp fb retStart => ?_⟩
          · simpa only [fnEntriesFrom, List.getElem?_cons_succ, Nat.add_assoc] using hent
          · have h1 := compileExprAt_lens fnEntries W fb e cur (cur + exprCodeLen W e) retStart
            have hfn_len : ((compileExprAt fnEntries W fb cur (cur + exprCodeLen W e) retStart e).1 ++
                kUnderDropCode (cur + exprCodeLen W e) (cur + exprCodeLen W e + 25) ++
                [KInstr.pop sD retDisp fb fb]).length = fnCodeLen W e := by
              simp only [List.length_append, h1.1, kUnderDropCode_len, List.length_singleton, fnCodeLen]
            obtain ⟨hb, hud, hret, hrt⟩ := hspec fnEntries retDisp fb (retStart + countCalls e)
            simp only [compileFnsAux]
            refine ⟨fun j hj => ?_, fun j hj => ?_, ?_, fun j hj => ?_⟩
            · have hidx : fnCodeLen W e + off + j = fnCodeLen W e + (off + j) := by omega
              rw [hidx, List.getElem?_append_right (by rw [hfn_len]; omega), hfn_len,
                Nat.add_sub_cancel_left]
              simpa only [Nat.add_assoc] using hb j (by simpa only [Nat.add_assoc] using hj)
            · have hidx : fnCodeLen W e + off + exprCodeLen W body + j =
                  fnCodeLen W e + (off + exprCodeLen W body + j) := by omega
              rw [hidx, List.getElem?_append_right (by rw [hfn_len]; omega), hfn_len,
                Nat.add_sub_cancel_left]
              simpa only [Nat.add_assoc] using hud j hj
            · have hidx : fnCodeLen W e + off + exprCodeLen W body + 25 =
                  fnCodeLen W e + (off + exprCodeLen W body + 25) := by omega
              rw [hidx, List.getElem?_append_right (by rw [hfn_len]; omega), hfn_len,
                Nat.add_sub_cancel_left]
              simpa only [Nat.add_assoc] using hret
            · have hidx : countCalls e + retOff + j = countCalls e + (retOff + j) := by omega
              rw [hidx, List.getElem?_append_right (by rw [h1.2]; omega), h1.2,
                Nat.add_sub_cancel_left]
              simpa only [Nat.add_assoc] using hrt j (by simpa only [Nat.add_assoc] using hj)

private theorem compileExprAt_reach {prog : KProg 6} {fns : List Expr} {fnEntries allTargets : List Nat}
    {W retDisp fb : Nat}
    (hret : ∀ rid tgt v rs, allTargets[rid]? = some tgt → rid < 2 ^ W →
      KReach prog retDisp [v, [], [], [], [], addrBits W rid ++ rs]
        tgt [v, [], [], [], [], rs] (W + 1) (v.length + rs.length + W))
    (hfn_inst : ∀ fn body, fns[fn]? = some body →
      ∃ entry retOff,
        fnEntries.getD fn fb = entry ∧
        retOff + countCalls body ≤ allTargets.length ∧
        allTargets.length < 2 ^ W ∧
        KSlice prog entry (compileExprAt fnEntries W fb entry (entry + exprCodeLen W body) retOff body).1 ∧
        KSlice prog (entry + exprCodeLen W body)
          (kUnderDropCode (entry + exprCodeLen W body) (entry + exprCodeLen W body + 25)) ∧
        prog[entry + exprCodeLen W body + 25]? = some (.pop sD retDisp fb fb) ∧
        (∀ j < countCalls body, allTargets[retOff + j]? =
          (compileExprAt fnEntries W fb entry (entry + exprCodeLen W body) retOff body).2[j]?))
    {env : List Val} {e : Expr} {v : Val} {B : Nat} (hev : EvalExpr fns env e v B) :
    ∀ (base next retStart : Nat) (bot rs : Word),
      retStart + countCalls e ≤ allTargets.length →
      allTargets.length < 2 ^ W →
      KSlice prog base (compileExprAt fnEntries W fb base next retStart e).1 →
      (∀ j < countCalls e, allTargets[retStart + j]? =
        (compileExprAt fnEntries W fb base next retStart e).2[j]?) →
      ∃ T, T ≤ (2 * W + 1) * B ∧
        KReach prog base [encEnv env ++ bot, [], [], [], [], rs]
          next [encVal v ++ encEnv env ++ bot, [], [], [], [], rs]
          T (bot.length + rs.length + (W + 1) * B) := by
  induction hev with
  | @var env idx v hget =>
      intro base next retStart bot rs _ _ hs _
      obtain ⟨T, hT, hr⟩ := kPick_reach hs hget bot rs
      refine ⟨T, ?_, hr.mono ?_⟩
      · have h1 : 1 * (16 * encEnvLen env + 2) ≤ (2 * W + 1) * (16 * encEnvLen env + 2) :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      · have h1 : 1 * (16 * encEnvLen env + 2) ≤ (W + 1) * (16 * encEnvLen env + 2) :=
          Nat.mul_le_mul_right _ (by omega)
        omega
  | @nil env =>
      intro base next retStart bot rs _ _ hs _
      have hi0 : prog[base]? = some (.push sV false next) := by
        simpa only [Nat.add_zero] using hs.get (j := 0) rfl
      have h1 : 1 * (encEnvLen env + 1) ≤ (2 * W + 1) * (encEnvLen env + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      have h2 : 1 * (encEnvLen env + 1) ≤ (W + 1) * (encEnvLen env + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      refine ⟨1, by omega, .push hi0 ?_ .refl⟩
      simp only [totalBits, List.length_append, List.length_nil, encEnv_length]; omega
  | @cons env i j a b hi hj =>
      intro base next retStart bot rs _ _ hs _
      have hs1 : KSlice prog base (kPickCode j base (base + kPickLen j)) := hs.left.left
      have hs2 : KSlice prog (base + kPickLen j)
          (kPickCode (i + 1) (base + kPickLen j) (base + kPickLen j + kPickLen (i + 1))) := by
        simpa only [kPickCode_len] using hs.left.right
      have hi3 : prog[base + kPickLen j + kPickLen (i + 1)]? = some (.push sV true next) := by
        simpa only [List.length_append, kPickCode_len, Nat.add_zero, ← Nat.add_assoc] using
          hs.right.get (j := 0) rfl
      obtain ⟨T1, hT1, hr1⟩ := kPick_reach hs1 hj bot rs
      obtain ⟨T2, hT2, hr2⟩ := kPick_reach hs2 (env := b :: env)
        (by simpa only [List.getElem?_cons_succ] using hi) bot rs
      have hb_le : encSize b ≤ encEnvLen env := by
        have hlt := (List.getElem?_eq_some_iff.mp hj).1
        have hmem : b ∈ env := List.mem_of_getElem? hj
        clear * - hmem
        induction env with
        | nil => cases hmem
        | cons x xs ih =>
            rcases List.mem_cons.mp hmem with rfl | hx
            · simp [encEnvLen]
            · have := ih hx; simp [encEnvLen]; omega
      have ha_le : encSize a ≤ encEnvLen env := by
        have hmem : a ∈ env := List.mem_of_getElem? hi
        clear * - hmem
        induction env with
        | nil => cases hmem
        | cons x xs ih =>
            rcases List.mem_cons.mp hmem with rfl | hx
            · simp [encEnvLen]
            · have := ih hx; simp [encEnvLen]; omega
      have hB1 : 1 * (48 * encEnvLen env + 5) ≤ (2 * W + 1) * (48 * encEnvLen env + 5) :=
        Nat.mul_le_mul_right _ (by omega)
      have hB2 : 1 * (48 * encEnvLen env + 5) ≤ (W + 1) * (48 * encEnvLen env + 5) :=
        Nat.mul_le_mul_right _ (by omega)
      set M := bot.length + rs.length + (W + 1) * (48 * encEnvLen env + 5)
      have h3 : KReach prog (base + kPickLen j + kPickLen (i + 1))
          [encVal a ++ encVal b ++ encEnv env ++ bot, [], [], [], [], rs]
          next [encVal (.cons a b) ++ encEnv env ++ bot, [], [], [], [], rs] 1 M :=
        .push hi3 (by simp only [M, totalBits, List.length_append, List.length_nil,
          encVal_length, encEnv_length]; omega)
          (by simpa only [List.set_cons_zero, List.getD_cons_zero, encVal, List.cons_append,
            List.append_assoc] using KReach.refl)
      have hM1 : bot.length + rs.length + 4 * encEnvLen env ≤ M := by omega
      have hM2 : bot.length + rs.length + 4 * encEnvLen (b :: env) ≤ M := by
        simp only [M, encEnvLen]; omega
      have htot := ((hr1.mono hM1).trans
        (by simpa only [encEnv, List.append_assoc] using hr2.mono hM2)).trans
        (by simpa only [List.append_assoc] using h3)
      refine ⟨T1 + T2 + 1, ?_, ?_⟩
      · simp only [encEnvLen] at hT2; omega
      · simpa only [Nat.max_self, List.append_assoc] using htot
  | @letIn env e1 e2 v1 v2 B1 B2 _ _ ih1 ih2 =>
      intro base next retStart bot rs hrc hlt hs hrt
      let p1 := base + exprCodeLen W e1
      let p2 := p1 + exprCodeLen W e2
      let r1 := compileExprAt fnEntries W fb base p1 retStart e1
      let r2 := compileExprAt fnEntries W fb p1 p2 (retStart + countCalls e1) e2
      have hlen1 := compileExprAt_lens fnEntries W fb e1 base p1 retStart
      have hlen2 := compileExprAt_lens fnEntries W fb e2 p1 p2 (retStart + countCalls e1)
      have hs0 : KSlice prog base ((r1.1 ++ r2.1) ++ kUnderDropCode p2 next) := hs
      have hs12 : KSlice prog base (r1.1 ++ r2.1) := KSlice.left hs0
      have hs1 : KSlice prog base r1.1 := KSlice.left hs12
      have hs2 : KSlice prog p1 r2.1 := by
        simpa only [p1, r1, hlen1.1] using KSlice.right hs12
      have hs3 : KSlice prog p2 (kUnderDropCode p2 next) := by
        simpa only [p2, p1, r1, r2, List.length_append, hlen1.1, hlen2.1, ← Nat.add_assoc] using
          KSlice.right hs0
      have hrt1 : ∀ j < countCalls e1, allTargets[retStart + j]? = r1.2[j]? := by
        intro j hj
        have h := hrt j (by simp only [countCalls]; omega)
        dsimp only [compileExprAt] at h
        rw [List.getElem?_append_left (by rw [hlen1.2]; exact hj)] at h
        exact h
      have hrt2 : ∀ j < countCalls e2, allTargets[retStart + countCalls e1 + j]? = r2.2[j]? := by
        intro j hj
        have h := hrt (countCalls e1 + j) (by simp only [countCalls]; omega)
        rw [← Nat.add_assoc] at h
        dsimp only [compileExprAt] at h
        rw [List.getElem?_append_right (by rw [hlen1.2]; omega), hlen1.2, Nat.add_sub_cancel_left] at h
        exact h
      obtain ⟨T1, hT1, hr1⟩ := ih1 base p1 retStart bot rs
        (by simp only [countCalls] at hrc; omega) hlt hs1 hrt1
      obtain ⟨T2, hT2, hr2⟩ := ih2 p1 p2 (retStart + countCalls e1) bot rs
        (by simp only [countCalls] at hrc; omega) hlt hs2 hrt2
      have hr3 := kUnderDrop_reach hs3 v2 v1 (encEnv env ++ bot) rs
      let Btot := B1 + B2 + 16 * (encSize v1 + encSize v2) + encEnvLen env + 2
      let M := bot.length + rs.length + (W + 1) * Btot
      have hmulW : (2 * W + 1) * B1 + (2 * W + 1) * B2 + (14 * encSize v2 + 2 * encSize v1 + 2) ≤
          (2 * W + 1) * Btot := by
        have h1 : (2 * W + 1) * B1 + (2 * W + 1) * B2 = (2 * W + 1) * (B1 + B2) := (Nat.mul_add _ _ _).symm
        have h2 : 1 * (16 * (encSize v1 + encSize v2) + encEnvLen env + 2) ≤
            (2 * W + 1) * (16 * (encSize v1 + encSize v2) + encEnvLen env + 2) :=
          Nat.mul_le_mul_right _ (by omega)
        have h3 : (2 * W + 1) * Btot = (2 * W + 1) * (B1 + B2) +
            (2 * W + 1) * (16 * (encSize v1 + encSize v2) + encEnvLen env + 2) := by
          dsimp only [Btot]; rw [← Nat.mul_add]; congr 1; omega
        omega
      have hM1 : bot.length + rs.length + (W + 1) * B1 ≤ M :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ (by dsimp only [Btot]; omega)) _
      have hM2 : bot.length + rs.length + (W + 1) * B2 ≤ M :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ (by dsimp only [Btot]; omega)) _
      have hM3 : (encEnv env ++ bot).length + rs.length + 3 * encSize v2 + encSize v1 ≤ M := by
        have h1 : 1 * Btot ≤ (W + 1) * Btot := Nat.mul_le_mul_right _ (by omega)
        simp only [M, List.length_append, encEnv_length]; dsimp only [Btot] at h1 ⊢; omega
      have hr2' : KReach prog p1 [encVal v1 ++ encEnv env ++ bot, [], [], [], [], rs]
          p2 [encVal v2 ++ encVal v1 ++ encEnv env ++ bot, [], [], [], [], rs] T2 M := by
        simpa only [encEnv, List.append_assoc] using hr2.mono hM2
      have hr3' : KReach prog p2 [encVal v2 ++ encVal v1 ++ encEnv env ++ bot, [], [], [], [], rs]
          next [encVal v2 ++ encEnv env ++ bot, [], [], [], [], rs]
          (14 * encSize v2 + 2 * encSize v1 + 2) M := by
        simpa only [List.append_assoc] using hr3.mono hM3
      exact ⟨T1 + T2 + (14 * encSize v2 + 2 * encSize v1 + 2),
        by dsimp only [Btot] at hmulW; clear * - hT1 hT2 hmulW; omega,
        ((hr1.mono hM1).transEq hr2').transEq hr3'⟩
  | @matchNil env idx onNil onCons v B hget _ ih =>
      intro base next retStart bot rs hrc hlt hs hrt
      let pPop := base + kPickLen idx
      let pNil := pPop + 1
      let pCons := pNil + exprCodeLen W onNil
      let pUd1 := pCons + exprCodeLen W onCons
      let pUd2 := pUd1 + 25
      let r1 := compileExprAt fnEntries W fb pNil next retStart onNil
      let r2 := compileExprAt fnEntries W fb pCons pUd1 (retStart + countCalls onNil) onCons
      have hlen1 := compileExprAt_lens fnEntries W fb onNil pNil next retStart
      have hs0 : KSlice prog base
          (((((kPickCode idx base pPop ++ [.pop sV fb pNil pCons]) ++ r1.1) ++ r2.1) ++
            kUnderDropCode pUd1 pUd2) ++ kUnderDropCode pUd2 next) := hs
      have hs_a := KSlice.left (KSlice.left (KSlice.left hs0))
      have hs_b := KSlice.left hs_a
      have hsPick : KSlice prog base (kPickCode idx base pPop) := KSlice.left hs_b
      have hiPop : prog[pPop]? = some (.pop sV fb pNil pCons) := by
        simpa only [pPop, kPickCode_len, Nat.add_zero] using (KSlice.right hs_b).get (j := 0) rfl
      have hsNil : KSlice prog pNil r1.1 := by
        simpa only [pNil, pPop, List.length_append, kPickCode_len, List.length_singleton,
          ← Nat.add_assoc] using KSlice.right hs_a
      have hrt1 : ∀ j < countCalls onNil, allTargets[retStart + j]? = r1.2[j]? := by
        intro j hj
        have h := hrt j (by simp only [countCalls]; omega)
        dsimp only [compileExprAt] at h
        rw [List.getElem?_append_left (by rw [hlen1.2]; exact hj)] at h
        exact h
      obtain ⟨T1, hT1, hr1⟩ := kPick_reach hsPick hget bot rs
      obtain ⟨T2, hT2, hr2⟩ := ih pNil next retStart bot rs
        (by simp only [countCalls] at hrc; omega) hlt hsNil hrt1
      let Btot := B + 16 * encEnvLen env + 3
      let M := bot.length + rs.length + (W + 1) * Btot
      have hBW : 1 * Btot ≤ (W + 1) * Btot := Nat.mul_le_mul_right _ (by omega)
      have hM1 : bot.length + rs.length + 4 * encEnvLen env ≤ M := by
        dsimp only [M, Btot] at hBW ⊢; omega
      have hM2 : bot.length + rs.length + (W + 1) * B ≤ M :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ (by dsimp only [Btot]; omega)) _
      have hpop : KReach prog pPop [encVal .nil ++ encEnv env ++ bot, [], [], [], [], rs]
          pNil [encEnv env ++ bot, [], [], [], [], rs] 1 M :=
        .popBit (b := false) (rest := encEnv env ++ bot) hiPop (by
          simp only [M, totalBits, List.length_append, List.length_nil, encVal, encEnv_length,
            List.length_singleton]; dsimp only [Btot] at hBW ⊢; omega)
          (by simp [encVal])
          (by simpa only [Bool.false_eq_true, ↓reduceIte, List.set_cons_zero] using KReach.refl)
      have hmulW : (16 * encEnvLen env + 2) + 1 + (2 * W + 1) * B ≤ (2 * W + 1) * Btot := by
        have h1 : 1 * (16 * encEnvLen env + 3) ≤ (2 * W + 1) * (16 * encEnvLen env + 3) :=
          Nat.mul_le_mul_right _ (by omega)
        have h2 : (2 * W + 1) * Btot = (2 * W + 1) * B + (2 * W + 1) * (16 * encEnvLen env + 3) := by
          dsimp only [Btot]; rw [← Nat.mul_add, Nat.add_assoc]
        omega
      exact ⟨T1 + 1 + T2, by dsimp only [Btot] at hmulW; clear * - hT1 hT2 hmulW; omega,
        ((hr1.mono hM1).transEq hpop).transEq (hr2.mono hM2)⟩
  | @matchCons env idx onNil onCons a b v B hget _ ih =>
      intro base next retStart bot rs hrc hlt hs hrt
      let pPop := base + kPickLen idx
      let pNil := pPop + 1
      let pCons := pNil + exprCodeLen W onNil
      let pUd1 := pCons + exprCodeLen W onCons
      let pUd2 := pUd1 + 25
      let r1 := compileExprAt fnEntries W fb pNil next retStart onNil
      let r2 := compileExprAt fnEntries W fb pCons pUd1 (retStart + countCalls onNil) onCons
      have hlen1 := compileExprAt_lens fnEntries W fb onNil pNil next retStart
      have hlen2 := compileExprAt_lens fnEntries W fb onCons pCons pUd1 (retStart + countCalls onNil)
      have hs0 : KSlice prog base
          (((((kPickCode idx base pPop ++ [.pop sV fb pNil pCons]) ++ r1.1) ++ r2.1) ++
            kUnderDropCode pUd1 pUd2) ++ kUnderDropCode pUd2 next) := hs
      have hs_u1 := KSlice.left hs0
      have hs_r2 := KSlice.left hs_u1
      have hs_r1 := KSlice.left hs_r2
      have hs_b := KSlice.left hs_r1
      have hsPick : KSlice prog base (kPickCode idx base pPop) := KSlice.left hs_b
      have hiPop : prog[pPop]? = some (.pop sV fb pNil pCons) := by
        simpa only [pPop, kPickCode_len, Nat.add_zero] using (KSlice.right hs_b).get (j := 0) rfl
      have hsCons : KSlice prog pCons r2.1 := by
        simpa only [pCons, pNil, pPop, r1, List.length_append, kPickCode_len, List.length_singleton,
          hlen1.1, ← Nat.add_assoc] using KSlice.right hs_r2
      have hsUd1 : KSlice prog pUd1 (kUnderDropCode pUd1 pUd2) := by
        simpa only [pUd1, pCons, pNil, pPop, r1, r2, List.length_append, kPickCode_len,
          List.length_singleton, hlen1.1, hlen2.1, ← Nat.add_assoc] using KSlice.right hs_u1
      have hsUd2 : KSlice prog pUd2 (kUnderDropCode pUd2 next) := by
        simpa only [pUd2, pUd1, pCons, pNil, pPop, r1, r2, List.length_append, kPickCode_len,
          List.length_singleton, hlen1.1, hlen2.1, kUnderDropCode_len, ← Nat.add_assoc] using
          KSlice.right hs0
      have hrt2 : ∀ j < countCalls onCons, allTargets[retStart + countCalls onNil + j]? = r2.2[j]? := by
        intro j hj
        have h := hrt (countCalls onNil + j) (by simp only [countCalls]; omega)
        rw [← Nat.add_assoc] at h
        dsimp only [compileExprAt] at h
        rw [List.getElem?_append_right (by rw [hlen1.2]; omega), hlen1.2, Nat.add_sub_cancel_left] at h
        exact h
      obtain ⟨T1, hT1, hr1⟩ := kPick_reach hsPick hget bot rs
      obtain ⟨T2, hT2, hr2⟩ := ih pCons pUd1 (retStart + countCalls onNil) bot rs
        (by simp only [countCalls] at hrc; omega) hlt hsCons hrt2
      have hrUd1 := kUnderDrop_reach hsUd1 v a (encVal b ++ encEnv env ++ bot) rs
      have hrUd2 := kUnderDrop_reach hsUd2 v b (encEnv env ++ bot) rs
      let Btot := B + 16 * encEnvLen env + 32 * (encSize v + encSize a + encSize b) + 7
      let M := bot.length + rs.length + (W + 1) * Btot
      have hBW : 1 * Btot ≤ (W + 1) * Btot := Nat.mul_le_mul_right _ (by omega)
      have hM1 : bot.length + rs.length + 4 * encEnvLen env ≤ M := by
        dsimp only [M, Btot] at hBW ⊢; omega
      have hM2 : bot.length + rs.length + (W + 1) * B ≤ M :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ (by dsimp only [Btot]; omega)) _
      have hM3 : (encVal b ++ encEnv env ++ bot).length + rs.length + 3 * encSize v + encSize a ≤ M := by
        simp only [M, List.length_append, encVal_length, encEnv_length]; dsimp only [Btot] at hBW ⊢; omega
      have hM4 : (encEnv env ++ bot).length + rs.length + 3 * encSize v + encSize b ≤ M := by
        simp only [M, List.length_append, encEnv_length]; dsimp only [Btot] at hBW ⊢; omega
      have hpop : KReach prog pPop [encVal (.cons a b) ++ encEnv env ++ bot, [], [], [], [], rs]
          pCons [encEnv (a :: b :: env) ++ bot, [], [], [], [], rs] 1 M :=
        .popBit (b := true) (rest := encVal a ++ encVal b ++ encEnv env ++ bot) hiPop (by
          simp only [M, totalBits, List.length_append, List.length_nil, encVal_length, encEnv_length,
            encSize]; dsimp only [Btot] at hBW ⊢; omega)
          (by simp only [List.getD_cons_zero, encVal, List.cons_append, List.append_assoc])
          (by simpa only [↓reduceIte, List.set_cons_zero, encEnv, List.append_assoc] using KReach.refl)
      have hr2' : KReach prog pCons [encEnv (a :: b :: env) ++ bot, [], [], [], [], rs]
          pUd1 [encVal v ++ encVal a ++ encVal b ++ encEnv env ++ bot, [], [], [], [], rs] T2 M := by
        simpa only [encEnv, List.append_assoc] using hr2.mono hM2
      have hrUd1' : KReach prog pUd1 [encVal v ++ encVal a ++ encVal b ++ encEnv env ++ bot, [], [], [], [], rs]
          pUd2 [encVal v ++ encVal b ++ encEnv env ++ bot, [], [], [], [], rs]
          (14 * encSize v + 2 * encSize a + 2) M := by
        simpa only [List.append_assoc] using hrUd1.mono hM3
      have hrUd2' : KReach prog pUd2 [encVal v ++ encVal b ++ encEnv env ++ bot, [], [], [], [], rs]
          next [encVal v ++ encEnv env ++ bot, [], [], [], [], rs]
          (14 * encSize v + 2 * encSize b + 2) M := by
        simpa only [List.append_assoc] using hrUd2.mono hM4
      have hmulW : (16 * encEnvLen env + 2) + 1 + (2 * W + 1) * B +
          (14 * encSize v + 2 * encSize a + 2) + (14 * encSize v + 2 * encSize b + 2) ≤
          (2 * W + 1) * Btot := by
        have h1 : 1 * (16 * encEnvLen env + 32 * (encSize v + encSize a + encSize b) + 7) ≤
            (2 * W + 1) * (16 * encEnvLen env + 32 * (encSize v + encSize a + encSize b) + 7) :=
          Nat.mul_le_mul_right _ (by omega)
        have h2 : (2 * W + 1) * Btot = (2 * W + 1) * B +
            (2 * W + 1) * (16 * encEnvLen env + 32 * (encSize v + encSize a + encSize b) + 7) := by
          dsimp only [Btot]; rw [← Nat.mul_add]; congr 1; omega
        omega
      exact ⟨T1 + 1 + T2 + ((14 * encSize v + 2 * encSize a + 2) + (14 * encSize v + 2 * encSize b + 2)),
        by dsimp only [Btot] at hmulW; clear * - hT1 hT2 hmulW; omega,
        (((hr1.mono hM1).transEq hpop).transEq hr2').transEq (hrUd1'.transEq hrUd2')⟩
  | @call env fn argIdx body a v B hfn harg _ ih =>
      intro base next retStart bot rs hrc hlt hs hrt
      obtain ⟨entry, retOff, hent, hro_le, halt_lt, hsBody, hsUd, hiRet, hrtBody⟩ := hfn_inst fn body hfn
      let p1 := base + kPickLen argIdx
      let p2 := p1 + W
      have hs0 : KSlice prog base
          ((kPickCode argIdx base p1 ++ kPushAddrCode W retStart p1 p2) ++
            [.pop sD (fnEntries.getD fn fb) fb fb]) := hs
      have hs12 := KSlice.left hs0
      have hsPick : KSlice prog base (kPickCode argIdx base p1) := KSlice.left hs12
      have hsAddr : KSlice prog p1 (kPushAddrCode W retStart p1 p2) := by
        simpa only [p1, kPickCode_len] using KSlice.right hs12
      have hiJmp : prog[p2]? = some (.pop sD entry fb fb) := by
        have h := (KSlice.right hs0).get (j := 0) rfl
        simpa only [p2, p1, List.length_append, kPickCode_len, kPushAddrCode_len, Nat.add_zero,
          hent, ← Nat.add_assoc] using h
      obtain ⟨T1, hT1, hr1⟩ := kPick_reach hsPick harg bot rs
      have hrAddr := kPushAddr_reach W retStart p1 p2
        hsAddr (fun hW => by dsimp only [p2]; rw [hW, Nat.add_zero]) (encVal a ++ encEnv env ++ bot) rs
      obtain ⟨Tbody, hTbody, hrBody⟩ := ih entry (entry + exprCodeLen W body) retOff
        (encEnv env ++ bot) (addrBits W retStart ++ rs) hro_le halt_lt hsBody hrtBody
      have hrUd := kUnderDrop_reach hsUd v a (encEnv env ++ bot) (addrBits W retStart ++ rs)
      have hrt_next : allTargets[retStart]? = some next := by
        simpa only [Nat.add_zero, compileExprAt, List.getElem?_cons_zero] using
          hrt 0 (by simp [countCalls])
      have hret_lt : retStart < 2 ^ W := by
        simp only [countCalls] at hrc; omega
      have hrDisp := hret retStart next (encVal v ++ encEnv env ++ bot) rs hrt_next hret_lt
      let Btot := B + 16 * encEnvLen env + 16 * (encSize v + encSize a) + 6
      let M := bot.length + rs.length + (W + 1) * Btot
      have ha_le : encSize a ≤ encEnvLen env := by
        have hmem : a ∈ env := List.mem_of_getElem? harg
        clear * - hmem
        induction env with
        | nil => cases hmem
        | cons x xs ih =>
            rcases List.mem_cons.mp hmem with rfl | hx
            · simp [encEnvLen]
            · have := ih hx; simp [encEnvLen]; omega
      have hBW : 1 * Btot ≤ (W + 1) * Btot := Nat.mul_le_mul_right _ (by omega)
      have hM1 : bot.length + rs.length + 4 * encEnvLen env ≤ M := by
        dsimp only [M, Btot] at hBW ⊢; omega
      have hMAddr : (encVal a ++ encEnv env ++ bot).length + rs.length + W ≤ M := by
        have hW : W * 1 ≤ W * Btot := Nat.mul_le_mul_left W (by dsimp only [Btot]; omega)
        simp only [M, List.length_append, encVal_length, encEnv_length]
        have hmul : (W + 1) * Btot = W * Btot + Btot := Nat.succ_mul _ _
        dsimp only [Btot] at hmul hW ⊢; omega
      have hMBody : (encEnv env ++ bot).length + (addrBits W retStart ++ rs).length + (W + 1) * B ≤ M := by
        have hW : W * 1 ≤ W * (16 * encEnvLen env + 16 * (encSize v + encSize a) + 6) :=
          Nat.mul_le_mul_left W (by omega)
        have hmul : (W + 1) * Btot = (W + 1) * B +
            (W + 1) * (16 * encEnvLen env + 16 * (encSize v + encSize a) + 6) := by
          dsimp only [Btot]; rw [← Nat.mul_add]; congr 1; omega
        have hmul2 : (W + 1) * (16 * encEnvLen env + 16 * (encSize v + encSize a) + 6) =
            W * (16 * encEnvLen env + 16 * (encSize v + encSize a) + 6) +
              (16 * encEnvLen env + 16 * (encSize v + encSize a) + 6) := Nat.succ_mul _ _
        simp only [M, List.length_append, encEnv_length, addrBits_len]; omega
      have hMUd : (encEnv env ++ bot).length + (addrBits W retStart ++ rs).length +
          3 * encSize v + encSize a ≤ M := by
        have hW : W * 1 ≤ W * Btot := Nat.mul_le_mul_left W (by dsimp only [Btot]; omega)
        have hmul : (W + 1) * Btot = W * Btot + Btot := Nat.succ_mul _ _
        simp only [M, List.length_append, encEnv_length, addrBits_len]; dsimp only [Btot] at hmul hW ⊢; omega
      have hMDisp : (encVal v ++ encEnv env ++ bot).length + rs.length + W ≤ M := by
        have hW : W * 1 ≤ W * Btot := Nat.mul_le_mul_left W (by dsimp only [Btot]; omega)
        have hmul : (W + 1) * Btot = W * Btot + Btot := Nat.succ_mul _ _
        simp only [M, List.length_append, encVal_length, encEnv_length]; dsimp only [Btot] at hmul hW ⊢; omega
      have hJmp : KReach prog p2
          [encVal a ++ encEnv env ++ bot, [], [], [], [], addrBits W retStart ++ rs]
          entry [encEnv [a] ++ (encEnv env ++ bot), [], [], [], [], addrBits W retStart ++ rs] 1 M :=
        .popEmpty hiJmp (by
          simp only [totalBits, List.length_append, List.length_nil, addrBits_len]
          exact Nat.le_trans (by simp [List.length_append]; omega) hMAddr) rfl
          (by simpa only [encEnv, List.append_nil, List.append_assoc] using KReach.refl)
      have hRetJmp : KReach prog (entry + exprCodeLen W body + 25)
          [encVal v ++ encEnv env ++ bot, [], [], [], [], addrBits W retStart ++ rs]
          retDisp [encVal v ++ encEnv env ++ bot, [], [], [], [], addrBits W retStart ++ rs] 1 M :=
        .popEmpty hiRet (by
          simp only [totalBits, List.length_append, List.length_nil, addrBits_len]
          exact Nat.le_trans (by simp [List.length_append]; omega) hMDisp) rfl .refl
      have hrBody' : KReach prog entry
          [encEnv [a] ++ (encEnv env ++ bot), [], [], [], [], addrBits W retStart ++ rs]
          (entry + exprCodeLen W body)
          [encVal v ++ encVal a ++ encEnv env ++ bot, [], [], [], [], addrBits W retStart ++ rs] Tbody M := by
        simpa only [encEnv, List.append_nil, List.append_assoc] using hrBody.mono hMBody
      have hrUd' : KReach prog (entry + exprCodeLen W body)
          [encVal v ++ encVal a ++ encEnv env ++ bot, [], [], [], [], addrBits W retStart ++ rs]
          (entry + exprCodeLen W body + 25)
          [encVal v ++ encEnv env ++ bot, [], [], [], [], addrBits W retStart ++ rs]
          (14 * encSize v + 2 * encSize a + 2) M := by
        simpa only [List.append_assoc] using hrUd.mono hMUd
      have htot := (((((hr1.mono hM1).transEq (hrAddr.mono hMAddr)).transEq hJmp).transEq
        hrBody').transEq hrUd').transEq (hRetJmp.transEq (hrDisp.mono hMDisp))
      have hmulW : (16 * encEnvLen env + 2) + W + 1 + (2 * W + 1) * B +
          (14 * encSize v + 2 * encSize a + 2) + 1 + (W + 1) ≤ (2 * W + 1) * Btot := by
        have h1 : (2 * W + 1) * Btot = (2 * W + 1) * B +
            (2 * W + 1) * (16 * encEnvLen env + 16 * (encSize v + encSize a) + 6) := by
          dsimp only [Btot]; rw [← Nat.mul_add]; congr 1; omega
        have h2 : (2 * W + 1) * (16 * encEnvLen env + 16 * (encSize v + encSize a) + 6) =
            2 * W * (16 * encEnvLen env + 16 * (encSize v + encSize a) + 6) +
              (16 * encEnvLen env + 16 * (encSize v + encSize a) + 6) := by
          rw [Nat.add_mul, Nat.one_mul]
        have h3 : 2 * W ≤ 2 * W * (16 * encEnvLen env + 16 * (encSize v + encSize a) + 6) :=
          Nat.le_mul_of_pos_right (2 * W) (by omega)
        have hv_pos := encSize_pos v
        have ha_pos := encSize_pos a
        omega
      exact ⟨T1 + W + 1 + Tbody + (14 * encSize v + 2 * encSize a + 2) + (1 + (W + 1)),
        by dsimp only [Btot] at hmulW; clear * - hT1 hTbody hmulW; omega, htot⟩
  | mono hle _ ih =>
      intro base next retStart bot rs hrc hlt hs hrt
      obtain ⟨T, hT, hr⟩ := ih base next retStart bot rs hrc hlt hs hrt
      exact ⟨T, Nat.le_trans hT (Nat.mul_le_mul_left _ hle),
        hr.mono (Nat.add_le_add_left (Nat.mul_le_mul_left _ hle) _)⟩

private theorem compileExprProgCore_reach (fns : List Expr) (exitCode : Nat → KProg 6) (exitLen : Nat)
    (hexit : ∀ pc, (exitCode pc).length = exitLen)
    {body : Expr} (h0 : fns[0]? = some body) (x : Word) {v : Val} {B : Nat}
    (hev : EvalExpr fns [wordToVal x] body v B) :
    let W := SanthanamMA1LowerBound.bitLen (countCallsFns fns + 1)
    let exitPc := 11 + W + 1
    let prog := compileExprProgCore fns exitCode exitLen
    ∃ T, T ≤ 7 * x.length + 14 * encSize v + 8 * x.length + (2 * W + 1) * B + 2 * W + 10 ∧
      KReach prog 0 [x, [], [], [], [], []] exitPc [encVal v, [], [], [], [], []]
        T (5 * x.length + 3 * encSize v + (W + 1) * B + 2 * W + 5) := by
  intro W exitPc prog
  let callMainPc := 11
  let fnsBase := exitPc + exitLen
  let retDispPc := fnsBase + fnsTotalLen W fns
  let entries := fnEntriesFrom W fnsBase fns
  let compiled := compileFnsAux entries W retDispPc retDispPc fnsBase 1 fns
  let allTargets := exitPc :: compiled.2
  have hclens := compileFnsAux_lens entries W retDispPc retDispPc fns fnsBase 1
  have hall_len : allTargets.length = countCallsFns fns + 1 := by
    simp [allTargets, compiled, hclens.2]
  have hall_lt : allTargets.length < 2 ^ W := by
    rw [hall_len]; exact SanthanamMA1LowerBound.lt_two_pow_bitLen _
  have hself : KSlice prog 0
      (((((kWordToValCode 0 callMainPc ++ kPushAddrCode W 0 callMainPc (callMainPc + W)) ++
        [.pop sD (entries.getD 0 retDispPc) retDispPc retDispPc]) ++
        exitCode exitPc) ++ compiled.1) ++ kRetDispatchCode W allTargets retDispPc retDispPc) :=
    KSlice.self prog
  have hs_f := KSlice.left hself
  have hs_e := KSlice.left hs_f
  have hs_j := KSlice.left hs_e
  have hs_p := KSlice.left hs_j
  have hsW2V : KSlice prog 0 (kWordToValCode 0 callMainPc) := KSlice.left hs_p
  have hsPush : KSlice prog callMainPc (kPushAddrCode W 0 callMainPc (callMainPc + W)) := by
    simpa only [Nat.zero_add, kWordToValCode_len, callMainPc] using KSlice.right hs_p
  have hiCall0 : prog[callMainPc + W]? = some (.pop sD (entries.getD 0 retDispPc) retDispPc retDispPc) := by
    have h := (KSlice.right hs_j).get (j := 0) rfl
    simpa only [Nat.zero_add, List.length_append, kWordToValCode_len, kPushAddrCode_len,
      Nat.add_zero, callMainPc] using h
  have hsFns : KSlice prog fnsBase compiled.1 := by
    simpa only [Nat.zero_add, List.length_append, kWordToValCode_len, kPushAddrCode_len,
      List.length_singleton, hexit, callMainPc, exitPc, fnsBase] using KSlice.right hs_f
  have hsDisp : KSlice prog retDispPc (kRetDispatchCode W allTargets retDispPc retDispPc) := by
    have h := KSlice.right hself
    simp only [Nat.zero_add, List.length_append, kWordToValCode_len, kPushAddrCode_len,
      List.length_singleton, hexit, compiled, hclens.1] at h
    exact h
  have hret_fn : ∀ rid tgt vv rs, allTargets[rid]? = some tgt → rid < 2 ^ W →
      KReach prog retDispPc [vv, [], [], [], [], addrBits W rid ++ rs]
        tgt [vv, [], [], [], [], rs] (W + 1) (vv.length + rs.length + W) :=
    fun rid tgt vv rs hg hlt => kRetDispatch_reach W allTargets retDispPc retDispPc rid tgt vv rs hsDisp hg hlt
  have hfn_inst : ∀ fn bdy, fns[fn]? = some bdy →
      ∃ entry retOff,
        entries.getD fn retDispPc = entry ∧
        retOff + countCalls bdy ≤ allTargets.length ∧
        allTargets.length < 2 ^ W ∧
        KSlice prog entry (compileExprAt entries W retDispPc entry (entry + exprCodeLen W bdy) retOff bdy).1 ∧
        KSlice prog (entry + exprCodeLen W bdy)
          (kUnderDropCode (entry + exprCodeLen W bdy) (entry + exprCodeLen W bdy + 25)) ∧
        prog[entry + exprCodeLen W bdy + 25]? = some (.pop sD retDispPc retDispPc retDispPc) ∧
        (∀ j < countCalls bdy, allTargets[retOff + j]? =
          (compileExprAt entries W retDispPc entry (entry + exprCodeLen W bdy) retOff bdy).2[j]?) := by
    intro fn bdy hfn
    obtain ⟨off, retOff, hrc_fn, hent, hspec⟩ := fnEntriesFrom_getElem? W fns fnsBase fn bdy hfn
    obtain ⟨hb, hud, hret, hrt⟩ := hspec entries retDispPc retDispPc 1
    have hblens := compileExprAt_lens entries W retDispPc bdy (fnsBase + off)
      (fnsBase + off + exprCodeLen W bdy) (1 + retOff)
    have hro_le : (1 + retOff) + countCalls bdy ≤ allTargets.length := by
      rw [hall_len]; omega
    refine ⟨fnsBase + off, 1 + retOff, ?_, hro_le, hall_lt, ?_, ?_, ?_, ?_⟩
    · simp only [entries, List.getD_eq_getElem?_getD, hent, Option.getD_some]
    · intro j hj
      have h1 := hb j hj
      have hlt_f : off + j < compiled.1.length := by
        have := (List.getElem?_eq_some_iff.mp (h1.trans (List.getElem?_eq_getElem hj))).1
        exact this
      have h2 := hsFns (off + j) hlt_f
      simpa only [Nat.add_assoc] using h2.trans h1
    · intro j hj
      rw [kUnderDropCode_len] at hj
      have h1 := hud j hj
      have hlt_f : off + exprCodeLen W bdy + j < compiled.1.length :=
        (List.getElem?_eq_some_iff.mp (h1.trans (List.getElem?_eq_getElem (by simpa [kUnderDropCode_len] using hj)))).1
      have h2 := hsFns (off + exprCodeLen W bdy + j) hlt_f
      simpa only [Nat.add_assoc] using h2.trans h1
    · have hlt_f : off + exprCodeLen W bdy + 25 < compiled.1.length :=
        (List.getElem?_eq_some_iff.mp hret).1
      have h2 := hsFns (off + exprCodeLen W bdy + 25) hlt_f
      simpa only [Nat.add_assoc] using h2.trans hret
    · intro j hj
      have h1 := hrt j (by rw [hblens.2]; exact hj)
      have hidx : 1 + retOff + j = (retOff + j) + 1 := by omega
      rw [hidx]; exact h1
  obtain ⟨entry0, retOff0, hent0, hro0, _, hsBody0, hsUd0, hiRet0, hrtBody0⟩ := hfn_inst 0 body h0
  obtain ⟨Tw, hTw, hrw⟩ := kWordToVal_reach hsW2V x
  have hrAddr := kPushAddr_reach W 0 callMainPc (callMainPc + W) hsPush
    (fun hW => by rw [hW, Nat.add_zero]) (encVal (wordToVal x)) []
  obtain ⟨Tb, hTb, hrb⟩ := compileExprAt_reach hret_fn hfn_inst hev
    entry0 (entry0 + exprCodeLen W body) retOff0 [] (addrBits W 0) hro0 hall_lt hsBody0 hrtBody0
  have hrUd := kUnderDrop_reach hsUd0 v (wordToVal x) [] (addrBits W 0)
  have hrDisp := hret_fn 0 exitPc (encVal v) [] rfl (Nat.pow_pos (by decide))
  set M := 5 * x.length + 3 * encSize v + (W + 1) * B + 2 * W + 5
  have hxw := encSize_wordToVal x
  have hJmp : KReach prog (callMainPc + W)
      [encVal (wordToVal x), [], [], [], [], addrBits W 0]
      entry0 [encEnv [wordToVal x] ++ [], [], [], [], [], addrBits W 0] 1 M :=
    .popEmpty (by simpa only [hent0] using hiCall0)
      (by simp only [M, totalBits, List.length_nil, encVal_length, addrBits_len]; omega) rfl
      (by simpa only [encEnv, List.append_nil] using KReach.refl)
  have hRetJmp : KReach prog (entry0 + exprCodeLen W body + 25)
      [encVal v, [], [], [], [], addrBits W 0]
      retDispPc [encVal v, [], [], [], [], addrBits W 0] 1 M :=
    .popEmpty hiRet0 (by simp only [M, totalBits, List.length_nil, encVal_length, addrBits_len]; omega)
      rfl .refl
  have hrw' : KReach prog 0 [x, [], [], [], [], []] callMainPc
      [encVal (wordToVal x), [], [], [], [], []] Tw M :=
    hrw.mono (by dsimp [M]; omega)
  have hrAddr' : KReach prog callMainPc [encVal (wordToVal x), [], [], [], [], []] (callMainPc + W)
      [encVal (wordToVal x), [], [], [], [], addrBits W 0] W M := by
    simpa only [List.append_nil] using hrAddr.mono (M₂ := M) (by simp [M, encVal_length]; omega)
  have hrb' : KReach prog entry0 [encEnv [wordToVal x] ++ [], [], [], [], [], addrBits W 0]
      (entry0 + exprCodeLen W body) [encVal v ++ encVal (wordToVal x), [], [], [], [], addrBits W 0] Tb M := by
    simpa only [encEnv, List.append_nil] using hrb.mono (M₂ := M) (by simp [M, addrBits_len]; omega)
  have hrUd' : KReach prog (entry0 + exprCodeLen W body)
      [encVal v ++ encVal (wordToVal x), [], [], [], [], addrBits W 0]
      (entry0 + exprCodeLen W body + 25) [encVal v, [], [], [], [], addrBits W 0]
      (14 * encSize v + 2 * encSize (wordToVal x) + 2) M := by
    simpa only [List.append_nil] using hrUd.mono (M₂ := M) (by simp [M, addrBits_len]; omega)
  have hrDisp' : KReach prog retDispPc [encVal v, [], [], [], [], addrBits W 0]
      exitPc [encVal v, [], [], [], [], []] (W + 1) M := by
    simpa only [List.append_nil] using hrDisp.mono (M₂ := M) (by simp [M, encVal_length]; omega)
  have htot := (((((hrw'.transEq hrAddr').transEq hJmp).transEq hrb').transEq hrUd').transEq hRetJmp).transEq hrDisp'
  exact ⟨Tw + W + 1 + Tb + (14 * encSize v + 2 * encSize (wordToVal x) + 2) + 1 + (W + 1),
    by omega, htot⟩

private theorem compileExprProgCore_exitSlice (fns : List Expr) (exitCode : Nat → KProg 6) (exitLen : Nat) :
    let W := SanthanamMA1LowerBound.bitLen (countCallsFns fns + 1)
    let exitPc := 11 + W + 1
    KSlice (compileExprProgCore fns exitCode exitLen) exitPc (exitCode exitPc) := by
  intro W exitPc
  let callMainPc := 11
  let fnsBase := exitPc + exitLen
  let retDispPc := fnsBase + fnsTotalLen W fns
  let entries := fnEntriesFrom W fnsBase fns
  let compiled := compileFnsAux entries W retDispPc retDispPc fnsBase 1 fns
  let allTargets := exitPc :: compiled.2
  have hself : KSlice (compileExprProgCore fns exitCode exitLen) 0
      (((((kWordToValCode 0 callMainPc ++ kPushAddrCode W 0 callMainPc (callMainPc + W)) ++
        [.pop sD (entries.getD 0 retDispPc) retDispPc retDispPc]) ++
        exitCode exitPc) ++ compiled.1) ++ kRetDispatchCode W allTargets retDispPc retDispPc) :=
    KSlice.self _
  have hs := KSlice.right (KSlice.left (KSlice.left hself))
  simpa only [Nat.zero_add, List.length_append, kWordToValCode_len, kPushAddrCode_len,
    List.length_singleton, callMainPc, exitPc] using hs

/-- Master soundness and exact step-bound theorem for `compileExprProgBM`: if function `0` of `fns`
evaluates on `[wordToVal x]` to `boolToVal b` within combined cost `B`, then `compileExprProgBM fns`
halts with `some b` within an explicit quadratic-in-`(B + |x|)` step budget. -/
theorem compileExprProgBM_eval (fns : List Expr) {body : Expr} (h0 : fns[0]? = some body)
    (x : Word) {b : Bool} {B fuel : Nat}
    (hev : EvalExpr fns [wordToVal x] body (boolToVal b) B)
    (hfuel : let W := SanthanamMA1LowerBound.bitLen (countCallsFns fns + 1)
      let T := 15 * x.length + (2 * W + 1) * B + 2 * W + 53
      let M := 5 * x.length + (W + 1) * B + 2 * W + 14
      2 * x.length + 47 + T * (6 * M + 108) ≤ fuel) :
    BinaryMachine.evaluate (compileExprProgBM fns) x fuel = some b := by
  obtain ⟨Tr, hTr, hr⟩ := compileExprProgCore_reach fns kHaltValBoolCode 3 (fun _ => rfl) h0 x hev
  have hsExit := compileExprProgCore_exitSlice fns kHaltValBoolCode 3
  have he := hr.toExec (kHaltValBool_exec hsExit b)
  have hb_sz := encSize_boolToVal b
  dsimp only [compileExprProgBM]
  refine compileKProg_eval (k := 6) (by decide) (compileExprProgCore fns kHaltValBoolCode 3) x he ?_
  dsimp only at hfuel hTr ⊢
  generalize SanthanamMA1LowerBound.bitLen (countCallsFns fns + 1) = W at hfuel hTr ⊢
  have hT_le : Tr + 1 ≤ 15 * x.length + (2 * W + 1) * B + 2 * W + 53 := by
    clear * - hTr hb_sz; omega
  have hM_le : max (5 * x.length + 3 * encSize (boolToVal b) + (W + 1) * B + 2 * W + 5) 3 ≤
      5 * x.length + (W + 1) * B + 2 * W + 14 := by clear * - hb_sz; omega
  have hmul :
      (Tr + 1) * (6 * max (5 * x.length + 3 * encSize (boolToVal b) + (W + 1) * B + 2 * W + 5) 3 +
          16 * 6 + 12) ≤
      (15 * x.length + (2 * W + 1) * B + 2 * W + 53) *
        (6 * (5 * x.length + (W + 1) * B + 2 * W + 14) + 108) :=
    Nat.mul_le_mul hT_le (by clear * - hM_le; omega)
  exact Nat.le_trans (Nat.add_le_add (show 2 * x.length + 6 * 6 + 11 ≤ 2 * x.length + 47 by omega) hmul) hfuel

/-- Master soundness and exact step-bound theorem for `compileExprProgOTM`: if function `0` of `fns`
evaluates on `[wordToVal x]` to `wordToVal q` within combined cost `B`, then `compileExprProgOTM fns`
queries oracle `O` on `q` and halts with `some (O q)` within an explicit quadratic step budget. -/
theorem compileExprProgOTM_eval (fns : List Expr) {body : Expr} (h0 : fns[0]? = some body)
    (O : Word → Bool) (x q : Word) {B fuel : Nat}
    (hev : EvalExpr fns [wordToVal x] body (wordToVal q) B)
    (hfuel : let W := SanthanamMA1LowerBound.bitLen (countCallsFns fns + 1)
      let T := 15 * x.length + 63 * q.length + (2 * W + 1) * B + 2 * W + 26
      let M := 5 * x.length + 12 * q.length + (W + 1) * B + 2 * W + 8
      2 * x.length + 57 + T * (6 * M + 108) + 4 * q.length ≤ fuel) :
    OracleTapeMachine.evaluate (compileExprProgOTM fns) O x fuel = some (O q) := by
  obtain ⟨Tr, hTr, hr⟩ := compileExprProgCore_reach fns kHaltValWordCode 10 (fun _ => rfl) h0 x hev
  have hsExit := compileExprProgCore_exitSlice fns kHaltValWordCode 10
  obtain ⟨Te, hTe, heExit⟩ := kHaltValWord_exec hsExit q
  have he := hr.toExec heExit
  have hq_sz := encSize_wordToVal q
  dsimp only [compileExprProgOTM]
  refine compileKProgOTM_eval (k := 6) (by decide) (compileExprProgCore fns kHaltValWordCode 10) O x he ?_
  dsimp only at hfuel hTr ⊢
  generalize SanthanamMA1LowerBound.bitLen (countCallsFns fns + 1) = W at hfuel hTr ⊢
  have hT_le : Tr + Te ≤ 15 * x.length + 63 * q.length + (2 * W + 1) * B + 2 * W + 26 := by
    clear * - hTr hTe hq_sz; omega
  have hM_le : max (5 * x.length + 3 * encSize (wordToVal q) + (W + 1) * B + 2 * W + 5) (4 * q.length + 1) ≤
      5 * x.length + 12 * q.length + (W + 1) * B + 2 * W + 8 := by clear * - hq_sz; omega
  have hmul : (Tr + Te) * (6 * max (5 * x.length + 3 * encSize (wordToVal q) + (W + 1) * B + 2 * W + 5)
        (4 * q.length + 1) + 16 * 6 + 12) ≤
      (15 * x.length + 63 * q.length + (2 * W + 1) * B + 2 * W + 26) *
        (6 * (5 * x.length + 12 * q.length + (W + 1) * B + 2 * W + 8) + 108) :=
    Nat.mul_le_mul hT_le (by clear * - hM_le; omega)
  exact Nat.le_trans
    (Nat.add_le_add_right
      (Nat.add_le_add (show 2 * x.length + 6 * 6 + 21 ≤ 2 * x.length + 57 by omega) hmul)
      (4 * q.length))
    hfuel

end ExprCompiler

/-! ## Section 3: Compositional `ValPolyComp` and `ValExpComp` Algebra -/

section ValCompAlgebra

/-- Relocate every `.call fn argIdx` target inside an `Expr` by adding `off`. -/
def shiftCalls (off : Nat) : Expr → Expr
  | .var idx => .var idx
  | .nil => .nil
  | .cons i j => .cons i j
  | .letIn e1 e2 => .letIn (shiftCalls off e1) (shiftCalls off e2)
  | .matchCons idx e1 e2 => .matchCons idx (shiftCalls off e1) (shiftCalls off e2)
  | .call fn argIdx => .call (off + fn) argIdx

private theorem getElem?_mid (pre fns suf : List Expr) {fn : Nat} {body : Expr}
    (h : fns[fn]? = some body) :
    let L := pre ++ fns.map (shiftCalls pre.length) ++ suf
    L[pre.length + fn]? = some (shiftCalls pre.length body) := by
  have hlt : fn < fns.length := (List.getElem?_eq_some_iff.mp h).1
  dsimp only
  rw [List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left,
    List.getElem?_append_left (by simp only [List.length_map]; exact hlt),
    List.getElem?_map, h, Option.map_some]

private theorem getElem?_mid0 (pre fns suf : List Expr) {body : Expr}
    (h0 : fns[0]? = some body) :
    let L := pre ++ fns.map (shiftCalls pre.length) ++ suf
    L[pre.length]? = some (shiftCalls pre.length body) := by
  simpa only [Nat.add_zero] using getElem?_mid pre fns suf h0

/-- Shifting call indices preserves `EvalExpr` inside any enclosing function table
`pre ++ fns.map (shiftCalls pre.length) ++ suf`. -/
theorem shiftCalls_eval {fns pre suf : List Expr} {env : List Val} {e : Expr} {v : Val} {B : Nat}
    (hev : EvalExpr fns env e v B) :
    EvalExpr (pre ++ fns.map (shiftCalls pre.length) ++ suf) env (shiftCalls pre.length e) v B := by
  induction hev with
  | var h => exact .var h
  | nil => exact .nil
  | cons hi hj => exact .cons hi hj
  | letIn _ _ ih1 ih2 => exact .letIn ih1 ih2
  | matchNil hget _ ih => exact .matchNil hget ih
  | matchCons hget _ ih => exact .matchCons hget ih
  | @call env fn argIdx body a v B hfn harg _ ih =>
      exact .call (getElem?_mid pre fns suf hfn) harg ih
  | mono hle _ ih => exact .mono hle ih

/-- Every `EvalExpr` derivation's cost bound `B` dominates the bit size `encSize v` of its output. -/
theorem evalExpr_encSize_le {fns : List Expr} {env : List Val} {e : Expr} {v : Val} {B : Nat}
    (hev : EvalExpr fns env e v B) : encSize v ≤ B := by
  have hmem_le : ∀ {xs : List Val} {x : Val} {i : Nat},
      xs[i]? = some x → encSize x ≤ encEnvLen xs := by
    intro xs x i hg
    have hm : x ∈ xs := List.mem_of_getElem? hg
    clear * - hm
    induction xs with
    | nil => cases hm
    | cons a as ih =>
        rcases List.mem_cons.mp hm with rfl | h
        · simp [encEnvLen]
        · have := ih h; simp [encEnvLen]; omega
  induction hev with
  | var h => have := hmem_le h; omega
  | nil => simp [encSize]
  | cons hi hj => have := hmem_le hi; have := hmem_le hj; simp [encSize]; omega
  | letIn _ _ _ _ => omega
  | matchNil _ _ _ => omega
  | matchCons _ _ _ => omega
  | call _ _ _ _ => omega
  | mono _ _ _ => omega

/-- First projection on binary-tree values (`nil` maps to `nil`). -/
def valFst : Val → Val
  | .nil => .nil
  | .cons a _ => a

/-- Second projection on binary-tree values (`nil` maps to `nil`). -/
def valSnd : Val → Val
  | .nil => .nil
  | .cons _ b => b

/-- `ValPolyComp f` asserts that `f : Val → Val` is computed by an `Expr` function table (at entry
`0`) with combined step/space `EvalExpr` cost bounded by a polynomial `c * (encSize a) ^ k`. -/
def ValPolyComp (f : Val → Val) : Prop :=
  ∃ (fns : List Expr) (body : Expr) (c k : Nat),
    1 ≤ c ∧ fns[0]? = some body ∧
    ∀ a : Val, EvalExpr fns [a] body (f a) (c * (encSize a) ^ k)

/-- `ValExpComp f` asserts that `f : Val → Val` is computed on encoded binary words `wordToVal x`
by an `Expr` function table (at entry `0`) with single-exponential `EvalExpr` cost `c * 2 ^ (k * |x|)`. -/
def ValExpComp (f : Val → Val) : Prop :=
  ∃ (fns : List Expr) (body : Expr) (c k : Nat),
    1 ≤ c ∧ fns[0]? = some body ∧
    ∀ x : Word, EvalExpr fns [wordToVal x] body (f (wordToVal x)) (c * 2 ^ (k * x.length))

/-- Pointwise extensionality for `ValPolyComp`. -/
theorem valPolyComp_congr {f g : Val → Val} (h : ∀ a, f a = g a) (hf : ValPolyComp f) :
    ValPolyComp g := by
  rcases hf with ⟨fns, body, c, k, hc, h0, hev⟩
  exact ⟨fns, body, c, k, hc, h0, fun a => h a ▸ hev a⟩

/-- Pointwise extensionality for `ValExpComp` on encoded words. -/
theorem valExpComp_congr {f g : Val → Val} (h : ∀ x : Word, f (wordToVal x) = g (wordToVal x))
    (hf : ValExpComp f) : ValExpComp g := by
  rcases hf with ⟨fns, body, c, k, hc, h0, hev⟩
  exact ⟨fns, body, c, k, hc, h0, fun x => h x ▸ hev x⟩

/-- Any `ValPolyComp` function has polynomially bounded output `encSize`. -/
theorem valPolyComp_size_le {f : Val → Val} (hf : ValPolyComp f) :
    ∃ c k : Nat, 1 ≤ c ∧ ∀ a : Val, encSize (f a) ≤ c * (encSize a) ^ k := by
  rcases hf with ⟨_, _, c, k, hc, _, hev⟩
  exact ⟨c, k, hc, fun a => evalExpr_encSize_le (hev a)⟩

private theorem pow_ge_one {b : Nat} (hb : 1 ≤ b) (k : Nat) : 1 ≤ b ^ k :=
  Nat.one_le_pow k b hb

private theorem linear_le_pow_two (n : Nat) : n + 1 ≤ 2 ^ (n + 1) := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ]; omega

private theorem sum4_le_mul {a b c d A B C D E : Nat}
    (ha : a ≤ A * E) (hb : b ≤ B * E) (hc : c ≤ C * E) (hd : d ≤ D * E) :
    a + b + c + d ≤ (A + B + C + D) * E := by
  have h := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ha hb) hc) hd
  simpa only [Nat.add_mul] using h

private theorem sum5_le_mul {a b c d e A B C D F E : Nat}
    (ha : a ≤ A * E) (hb : b ≤ B * E) (hc : c ≤ C * E) (hd : d ≤ D * E) (he : e ≤ F * E) :
    a + b + c + d + e ≤ (A + B + C + D + F) * E := by
  have h := Nat.add_le_add (sum4_le_mul ha hb hc hd) he
  simpa only [Nat.add_mul] using h

private theorem bm_quad_finish {L T M C0 C1 C2 E : Nat}
    (hL : L ≤ C0 * (E * E)) (hT : T ≤ C1 * E) (hM : M ≤ C2 * E) :
    L + T * M ≤ (C0 + C1 * C2) * (E * E) := by
  have hTM : T * M ≤ (C1 * C2) * (E * E) := by
    calc T * M ≤ (C1 * E) * (C2 * E) := Nat.mul_le_mul hT hM
      _ = (C1 * C2) * (E * E) := by rw [Nat.mul_mul_mul_comm]
  simpa only [Nat.add_mul] using Nat.add_le_add hL hTM

private theorem poly_nest_le {N cM kM cMax kMax a b : Nat} (hN1 : 1 ≤ N)
    (ha : a ≤ (4 * cM + 6) * N ^ max 1 kM) (hb : b ≤ (4 * cM + 7) * N ^ max 1 kM) (m : Nat) :
    let K := max 1 kM * max 1 kMax
    cMax * a ^ kMax + m * b ≤
      (cMax * (4 * cM + 6) ^ kMax + m * (4 * cM + 7)) * N ^ K := by
  intro K
  have hKm : N ^ max 1 kM ≤ N ^ K :=
    Nat.pow_le_pow_right hN1 (Nat.le_mul_of_pos_right _ (Nat.le_max_left 1 kMax))
  have hKms : N ^ (max 1 kM * kMax) ≤ N ^ K :=
    Nat.pow_le_pow_right hN1 (Nat.mul_le_mul_left _ (Nat.le_max_right 1 kMax))
  have h1 : cMax * a ^ kMax ≤ (cMax * (4 * cM + 6) ^ kMax) * N ^ K := by
    calc cMax * a ^ kMax
        ≤ cMax * ((4 * cM + 6) * N ^ max 1 kM) ^ kMax :=
          Nat.mul_le_mul_left cMax (Nat.pow_le_pow_left ha kMax)
      _ = (cMax * (4 * cM + 6) ^ kMax) * N ^ (max 1 kM * kMax) := by
          rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.mul_assoc]
      _ ≤ (cMax * (4 * cM + 6) ^ kMax) * N ^ K := Nat.mul_le_mul_left _ hKms
  have h2 : m * b ≤ (m * (4 * cM + 7)) * N ^ K := by
    calc m * b ≤ (m * (4 * cM + 7)) * N ^ max 1 kM := by
          rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left m hb
      _ ≤ (m * (4 * cM + 7)) * N ^ K := Nat.mul_le_mul_left _ hKm
  simpa only [Nat.add_mul] using Nat.add_le_add h1 h2

private theorem poly_nest_2m {N cM kM cMax kMax d1 d2 m : Nat}
    (hN1 : 1 ≤ N) (hcM : 1 ≤ cM) (hd1 : d1 ≤ 4) (hd2 : d2 ≤ 5) :
    let M := cM * N ^ kM
    let K := max 1 kM * max 1 kMax
    cMax * (N + 2 * M + N + d1) ^ kMax + m * (N + 2 * M + N + d2) ≤
      (cMax * (4 * cM + 6) ^ kMax + m * (4 * cM + 7)) * N ^ K := by
  intro M K
  have hNM : N ≤ cM * N ^ max 1 kM :=
    Nat.le_trans (by simpa only [Nat.pow_one] using Nat.pow_le_pow_right hN1 (Nat.le_max_left 1 kM))
      (Nat.le_mul_of_pos_left _ hcM)
  have hM : M ≤ cM * N ^ max 1 kM :=
    Nat.mul_le_mul_left cM (Nat.pow_le_pow_right hN1 (Nat.le_max_right 1 kM))
  have h1 : 1 ≤ N ^ max 1 kM := pow_ge_one hN1 _
  exact poly_nest_le hN1
    (by rw [Nat.add_mul, Nat.mul_assoc]; omega)
    (by rw [Nat.add_mul, Nat.mul_assoc]; omega) m

private theorem mul6_add108_le {x A E : Nat} (hx : x ≤ A * E) (hE1 : 1 ≤ E) :
    6 * x + 108 ≤ (6 * A + 108) * E := by
  have h1 : 6 * x ≤ (6 * A) * E := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 6 hx
  have h2 : 108 ≤ 108 * E := Nat.le_mul_of_pos_right 108 hE1
  simpa only [Nat.add_mul] using Nat.add_le_add h1 h2

private theorem fns2_table (body : Expr) (fns1 fns2 : List Expr)
    {b1 b2 : Expr} (h01 : fns1[0]? = some b1) (h02 : fns2[0]? = some b2) :
    let off2 := 1 + fns1.length
    let fns := ([body] ++ fns1.map (shiftCalls 1)) ++ fns2.map (shiftCalls off2)
    fns[1]? = some (shiftCalls 1 b1) ∧ fns[off2]? = some (shiftCalls off2 b2) ∧
    (∀ {env e v B}, EvalExpr fns1 env e v B → EvalExpr fns env (shiftCalls 1 e) v B) ∧
    (∀ {env e v B}, EvalExpr fns2 env e v B → EvalExpr fns env (shiftCalls off2 e) v B) := by
  intro off2 fns
  have hlen : ([body] ++ fns1.map (shiftCalls 1)).length = off2 := by simp [off2]; omega
  refine ⟨getElem?_mid0 [body] fns1 (fns2.map (shiftCalls off2)) h01, ?_,
    fun h => shiftCalls_eval (pre := [body]) (suf := fns2.map (shiftCalls off2)) h, ?_⟩
  · simpa only [fns, List.append_nil, hlen] using
      getElem?_mid0 ([body] ++ fns1.map (shiftCalls 1)) fns2 [] h02
  · intro env e v B h
    simpa only [fns, List.append_nil, hlen] using
      shiftCalls_eval (pre := [body] ++ fns1.map (shiftCalls 1)) (suf := []) h

private theorem fns3_table (body : Expr) (fns1 fns2 fns3 : List Expr)
    {b1 b2 b3 : Expr} (h01 : fns1[0]? = some b1) (h02 : fns2[0]? = some b2)
    (h03 : fns3[0]? = some b3) :
    let off2 := 1 + fns1.length
    let off3 := off2 + fns2.length
    let fns := (([body] ++ fns1.map (shiftCalls 1)) ++ fns2.map (shiftCalls off2)) ++
      fns3.map (shiftCalls off3)
    fns[1]? = some (shiftCalls 1 b1) ∧ fns[off2]? = some (shiftCalls off2 b2) ∧
    fns[off3]? = some (shiftCalls off3 b3) ∧
    (∀ {env e v B}, EvalExpr fns1 env e v B → EvalExpr fns env (shiftCalls 1 e) v B) ∧
    (∀ {env e v B}, EvalExpr fns2 env e v B → EvalExpr fns env (shiftCalls off2 e) v B) ∧
    (∀ {env e v B}, EvalExpr fns3 env e v B → EvalExpr fns env (shiftCalls off3 e) v B) := by
  intro off2 off3 fns
  let p2 := [body] ++ fns1.map (shiftCalls 1)
  let p3 := p2 ++ fns2.map (shiftCalls off2)
  have hl2 : p2.length = off2 := by simp [p2, off2]; omega
  have hl3 : p3.length = off3 := by simp [p3, p2, off3, off2]; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [fns, p3, p2, List.append_assoc, List.length_singleton] using
      getElem?_mid0 [body] fns1 (fns2.map (shiftCalls off2) ++ fns3.map (shiftCalls off3)) h01
  · simpa only [fns, p3, hl2] using getElem?_mid0 p2 fns2 (fns3.map (shiftCalls off3)) h02
  · simpa only [fns, List.append_nil, hl3] using getElem?_mid0 p3 fns3 [] h03
  · intro env e v B h
    simpa only [fns, p3, p2, List.append_assoc, List.length_singleton] using
      shiftCalls_eval (pre := [body]) (suf := fns2.map (shiftCalls off2) ++ fns3.map (shiftCalls off3)) h
  · intro env e v B h
    simpa only [fns, p3, hl2] using shiftCalls_eval (pre := p2) (suf := fns3.map (shiftCalls off3)) h
  · intro env e v B h
    simpa only [fns, List.append_nil, hl3] using shiftCalls_eval (pre := p3) (suf := []) h

/-- Bridge from `ValPolyComp` Boolean predicates to clocked polynomial-time `BinaryMachine.Program`. -/
theorem valPolyComp_to_bm {f : Val → Val} {P : Word → Bool}
    (hf : ValPolyComp f) (hP : ∀ x : Word, f (wordToVal x) = boolToVal (P x)) :
    ∃ (p : BinaryMachine.Program) (c k : Nat),
      ∀ x : Word, BinaryMachine.evaluate p x (c * (x.length + 1) ^ k) = some (P x) := by
  rcases hf with ⟨fns, body, c, k, _, h0, hev⟩
  let W := SanthanamMA1LowerBound.bitLen (countCallsFns fns + 1)
  let C1 := 15 + (2 * W + 1) * (c * 4 ^ k) + 2 * W + 53
  let C2 := 6 * (5 + (W + 1) * (c * 4 ^ k) + 2 * W + 14) + 108
  refine ⟨compileExprProgBM fns, 49 + C1 * C2, 2 * k + 2, fun x => ?_⟩
  refine compileExprProgBM_eval fns h0 x (hP x ▸ hev (wordToVal x)) ?_
  dsimp only
  let N := (x.length + 1) ^ (k + 1)
  have hN1 : 1 ≤ N := pow_ge_one (Nat.succ_pos _) _
  have hNx : x.length ≤ N := by
    have : x.length + 1 ≤ N := Nat.le_self_pow (show k + 1 ≠ 0 by omega) (x.length + 1); omega
  have hB : c * (encSize (wordToVal x)) ^ k ≤ c * 4 ^ k * N := by
    have hxw : encSize (wordToVal x) ≤ 4 * (x.length + 1) := by have := encSize_wordToVal x; omega
    calc c * (encSize (wordToVal x)) ^ k
        ≤ c * (4 * (x.length + 1)) ^ k := Nat.mul_le_mul_left c (Nat.pow_le_pow_left hxw k)
      _ = c * 4 ^ k * (x.length + 1) ^ k := by rw [Nat.mul_pow, ← Nat.mul_assoc]
      _ ≤ c * 4 ^ k * N := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ k))
  have hT : 15 * x.length + (2 * W + 1) * (c * (encSize (wordToVal x)) ^ k) + 2 * W + 53 ≤ C1 * N :=
    sum4_le_mul (Nat.mul_le_mul_left 15 hNx)
      (Nat.le_trans (Nat.mul_le_mul_left (2 * W + 1) hB) (Nat.le_of_eq (Nat.mul_assoc _ _ _).symm))
      (Nat.le_mul_of_pos_right (2 * W) hN1) (Nat.le_mul_of_pos_right 53 hN1)
  have hM : 6 * (5 * x.length + (W + 1) * (c * (encSize (wordToVal x)) ^ k) + 2 * W + 14) + 108 ≤
      C2 * N :=
    mul6_add108_le (sum4_le_mul (Nat.mul_le_mul_left 5 hNx)
      (Nat.le_trans (Nat.mul_le_mul_left (W + 1) hB) (Nat.le_of_eq (Nat.mul_assoc _ _ _).symm))
      (Nat.le_mul_of_pos_right (2 * W) hN1) (Nat.le_mul_of_pos_right 14 hN1)) hN1
  have hNN : N * N = (x.length + 1) ^ (2 * k + 2) := by
    dsimp only [N]; rw [← Nat.pow_add, show k + 1 + (k + 1) = 2 * k + 2 by omega]
  have hL : 2 * x.length + 47 ≤ 49 * (N * N) := by
    have h1 := Nat.le_trans hNx (Nat.le_mul_of_pos_right N hN1)
    have h2 := Nat.mul_pos hN1 hN1; omega
  rw [← hNN]; exact bm_quad_finish hL hT hM

private theorem exp_scale_bounds (c k n : Nat) :
    let E := 2 ^ ((k + 1) * n)
    1 ≤ E ∧ n ≤ 2 * E ∧ c * 2 ^ (k * n) ≤ c * E ∧ E * E = 2 ^ (2 * (k + 1) * n) := by
  intro E
  have hE1 : 1 ≤ E := pow_ge_one (by decide) _
  have h1 := linear_le_pow_two n; rw [Nat.pow_succ] at h1
  have h2 : 2 ^ n ≤ E :=
    Nat.pow_le_pow_right (by decide) (by rw [Nat.add_mul, Nat.one_mul]; omega)
  refine ⟨hE1, by omega,
    Nat.mul_le_mul_left c (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (Nat.le_succ k))),
    by dsimp only [E]; rw [← Nat.pow_add, show (k + 1) * n + (k + 1) * n =
      2 * (k + 1) * n by rw [Nat.mul_assoc, Nat.two_mul]]⟩

/-- Bridge from `ValExpComp` Boolean predicates to single-exponential `BinaryMachine.Program`. -/
theorem valExpComp_to_bm {f : Val → Val} {P : Word → Bool}
    (hf : ValExpComp f) (hP : ∀ x : Word, f (wordToVal x) = boolToVal (P x)) :
    ∃ (p : BinaryMachine.Program) (c k : Nat),
      ∀ x : Word, BinaryMachine.evaluate p x (c * 2 ^ (k * x.length)) = some (P x) := by
  rcases hf with ⟨fns, body, c, k, _, h0, hev⟩
  let W := SanthanamMA1LowerBound.bitLen (countCallsFns fns + 1)
  let C1 := 30 + (2 * W + 1) * c + 2 * W + 53
  let C2 := 6 * (10 + (W + 1) * c + 2 * W + 14) + 108
  refine ⟨compileExprProgBM fns, 51 + C1 * C2, 2 * (k + 1), fun x => ?_⟩
  refine compileExprProgBM_eval fns h0 x (hP x ▸ hev x) ?_
  dsimp only
  let E := 2 ^ ((k + 1) * x.length)
  rcases exp_scale_bounds c k x.length with ⟨hE1, hxE, hB, hEE⟩
  have hT : 15 * x.length + (2 * W + 1) * (c * 2 ^ (k * x.length)) + 2 * W + 53 ≤ C1 * E :=
    sum4_le_mul (show 15 * x.length ≤ 30 * E by omega)
      (Nat.le_trans (Nat.mul_le_mul_left (2 * W + 1) hB) (Nat.le_of_eq (Nat.mul_assoc _ _ _).symm))
      (Nat.le_mul_of_pos_right (2 * W) hE1) (Nat.le_mul_of_pos_right 53 hE1)
  have hM : 6 * (5 * x.length + (W + 1) * (c * 2 ^ (k * x.length)) + 2 * W + 14) + 108 ≤ C2 * E :=
    mul6_add108_le (sum4_le_mul (show 5 * x.length ≤ 10 * E by omega)
      (Nat.le_trans (Nat.mul_le_mul_left (W + 1) hB) (Nat.le_of_eq (Nat.mul_assoc _ _ _).symm))
      (Nat.le_mul_of_pos_right (2 * W) hE1) (Nat.le_mul_of_pos_right 14 hE1)) hE1
  have hL : 2 * x.length + 47 ≤ 51 * (E * E) := by
    have h1 : x.length ≤ 2 * (E * E) := Nat.le_trans hxE (Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_right E hE1))
    have h2 : 1 ≤ E * E := Nat.mul_pos hE1 hE1; omega
  rw [← hEE]; exact bm_quad_finish hL hT hM

/-- Bridge from `ValExpComp` word query producers to single-exponential `OracleTapeMachine.evalCode`. -/
theorem valExpComp_to_otm {f : Val → Val} {Q : Word → Word}
    (hf : ValExpComp f) (hQ : ∀ x : Word, f (wordToVal x) = wordToVal (Q x)) :
    ∃ (e c k : Nat),
      ∀ (O : Word → Bool) (x : Word),
        OracleTapeMachine.evalCode e O x (c * 2 ^ (k * x.length)) = some (O (Q x)) := by
  rcases hf with ⟨fns, body, c, k, _, h0, hev⟩
  let W := SanthanamMA1LowerBound.bitLen (countCallsFns fns + 1)
  let C1 := 30 + 63 * c + (2 * W + 1) * c + 2 * W + 26
  let C2 := 6 * (10 + 12 * c + (W + 1) * c + 2 * W + 8) + 108
  refine ⟨Encodable.encode (compileExprProgOTM fns), 61 + 4 * c + C1 * C2, 2 * (k + 1), fun O x => ?_⟩
  dsimp only [OracleTapeMachine.evalCode]; rw [OracleTapeMachine.decodeProgram_encode]
  have hev' : EvalExpr fns [wordToVal x] body (wordToVal (Q x)) (c * 2 ^ (k * x.length)) := hQ x ▸ hev x
  have hq_le : (Q x).length ≤ c * 2 ^ (k * x.length) := by
    have h1 : (Q x).length ≤ encSize (wordToVal (Q x)) := by
      clear * -; induction Q x with
      | nil => simp [wordToVal, encSize]
      | cons _ _ ih => simp [wordToVal, encSize]; omega
    exact Nat.le_trans h1 (evalExpr_encSize_le hev')
  refine compileExprProgOTM_eval fns h0 O x (Q x) hev' ?_; dsimp only
  let E := 2 ^ ((k + 1) * x.length)
  rcases exp_scale_bounds c k x.length with ⟨hE1, hxE, hB, hEE⟩
  have hqE : (Q x).length ≤ c * E := Nat.le_trans hq_le hB
  have hT : 15 * x.length + 63 * (Q x).length + (2 * W + 1) * (c * 2 ^ (k * x.length)) + 2 * W + 26 ≤
      C1 * E :=
    sum5_le_mul (show 15 * x.length ≤ 30 * E by omega)
      (Nat.le_trans (Nat.mul_le_mul_left 63 hqE) (Nat.le_of_eq (Nat.mul_assoc _ _ _).symm))
      (Nat.le_trans (Nat.mul_le_mul_left (2 * W + 1) hB) (Nat.le_of_eq (Nat.mul_assoc _ _ _).symm))
      (Nat.le_mul_of_pos_right (2 * W) hE1) (Nat.le_mul_of_pos_right 26 hE1)
  have hM : 6 * (5 * x.length + 12 * (Q x).length + (W + 1) * (c * 2 ^ (k * x.length)) + 2 * W + 8) + 108 ≤
      C2 * E :=
    mul6_add108_le (sum5_le_mul (show 5 * x.length ≤ 10 * E by omega)
      (Nat.le_trans (Nat.mul_le_mul_left 12 hqE) (Nat.le_of_eq (Nat.mul_assoc _ _ _).symm))
      (Nat.le_trans (Nat.mul_le_mul_left (W + 1) hB) (Nat.le_of_eq (Nat.mul_assoc _ _ _).symm))
      (Nat.le_mul_of_pos_right (2 * W) hE1) (Nat.le_mul_of_pos_right 8 hE1)) hE1
  have hL : 2 * x.length + 57 + 4 * (Q x).length ≤ (61 + 4 * c) * (E * E) := by
    have h1 : x.length ≤ 2 * (E * E) := Nat.le_trans hxE (Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_right E hE1))
    have h2 : 4 * (Q x).length ≤ 4 * c * (E * E) := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left 4 (Nat.le_trans hqE (Nat.mul_le_mul_left c (Nat.le_mul_of_pos_right E hE1)))
    have h3 : 1 ≤ E * E := Nat.mul_pos hE1 hE1; rw [Nat.add_mul]; omega
  rw [← hEE, Nat.add_right_comm]; exact bm_quad_finish hL hT hM

/-- Identity function is `ValPolyComp`. -/
theorem valPolyComp_id : ValPolyComp (fun a => a) := by
  refine ⟨[.var 0], .var 0, 18, 1, by decide, rfl, fun a => ?_⟩
  refine (EvalExpr.var (env := [a]) (idx := 0) rfl).mono ?_
  have := encSize_pos a; simp only [encEnvLen, Nat.add_zero, Nat.pow_one]; omega

/-- First projection `valFst` is `ValPolyComp`. -/
theorem valPolyComp_fst : ValPolyComp valFst := by
  let body : Expr := .matchCons 0 .nil (.var 0)
  refine ⟨[body], body, 128, 1, by decide, rfl, fun a => ?_⟩
  cases a with
  | nil => refine (EvalExpr.matchNil (env := [.nil]) (idx := 0) rfl .nil).mono ?_; simp [encEnvLen, encSize]
  | cons x y =>
      refine (EvalExpr.matchCons (env := [.cons x y]) (idx := 0) rfl (.var (idx := 0) rfl)).mono ?_
      simp [encEnvLen, encSize]; omega

/-- Second projection `valSnd` is `ValPolyComp`. -/
theorem valPolyComp_snd : ValPolyComp valSnd := by
  let body : Expr := .matchCons 0 .nil (.var 1)
  refine ⟨[body], body, 128, 1, by decide, rfl, fun a => ?_⟩
  cases a with
  | nil => refine (EvalExpr.matchNil (env := [.nil]) (idx := 0) rfl .nil).mono ?_; simp [encEnvLen, encSize]
  | cons x y =>
      refine (EvalExpr.matchCons (env := [.cons x y]) (idx := 0) rfl (.var (idx := 1) rfl)).mono ?_
      simp [encEnvLen, encSize]; omega

/-- Pairing `(f a, g a)` of two `ValPolyComp` functions is `ValPolyComp`. -/
theorem valPolyComp_pair {f g : Val → Val} (hf : ValPolyComp f) (hg : ValPolyComp g) :
    ValPolyComp (fun a => .cons (f a) (g a)) := by
  rcases hf with ⟨fns1, b1, c1, k1, _, h01, hev1⟩
  rcases hg with ⟨fns2, b2, c2, k2, _, h02, hev2⟩
  let off2 := 1 + fns1.length
  let body : Expr := .letIn (.call 1 0) (.letIn (.call off2 1) (.cons 1 0))
  let fns : List Expr := ([body] ++ fns1.map (shiftCalls 1)) ++ fns2.map (shiftCalls off2)
  rcases fns2_table body fns1 fns2 h01 h02 with ⟨hf1, hf2, hl1, hl2⟩
  let k := max 1 (max k1 k2)
  let C := 200 * (c1 + c2 + 1)
  refine ⟨fns, body, C, k, by omega, rfl, fun a => ?_⟩
  have hs1 := evalExpr_encSize_le (hev1 a); have hs2 := evalExpr_encSize_le (hev2 a)
  refine (EvalExpr.letIn (EvalExpr.call hf1 (env := [a]) (argIdx := 0) rfl (hl1 (hev1 a)))
    (EvalExpr.letIn (EvalExpr.call hf2 (env := [f a, a]) (argIdx := 1) rfl (hl2 (hev2 a)))
      (EvalExpr.cons (env := [g a, f a, a]) (i := 1) (j := 0) rfl rfl))).mono ?_
  have ha1 := encSize_pos a; have hp0 := pow_ge_one ha1 k
  have hpa : encSize a ≤ (encSize a) ^ k := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right ha1 (show 1 ≤ k by omega)
  have hc1p := Nat.mul_le_mul_left c1 (Nat.pow_le_pow_right ha1 (show k1 ≤ k by omega))
  have hc2p := Nat.mul_le_mul_left c2 (Nat.pow_le_pow_right ha1 (show k2 ≤ k by omega))
  dsimp only [encEnvLen, encSize, C]; rw [Nat.mul_assoc 200, Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega

/-- Constant `Val` function is `ValPolyComp`. -/
theorem valPolyComp_const (v : Val) : ValPolyComp (fun _ => v) := by
  induction v with
  | nil =>
      refine ⟨[.nil], .nil, 2, 1, by decide, rfl, fun a => ?_⟩
      refine (EvalExpr.nil (env := [a])).mono ?_; have := encSize_pos a; simp [encEnvLen]; omega
  | cons _ _ ihx ihy => exact valPolyComp_pair ihx ihy

/-- Composition `f ∘ g` of two `ValPolyComp` functions is `ValPolyComp`. -/
theorem valPolyComp_comp {f g : Val → Val} (hf : ValPolyComp f) (hg : ValPolyComp g) :
    ValPolyComp (fun a => f (g a)) := by
  rcases hg with ⟨fns1, b1, c1, k1, _, h01, hev1⟩
  rcases hf with ⟨fns2, b2, c2, k2, _, h02, hev2⟩
  let off2 := 1 + fns1.length
  let body : Expr := .letIn (.call 1 0) (.call off2 0)
  let fns : List Expr := ([body] ++ fns1.map (shiftCalls 1)) ++ fns2.map (shiftCalls off2)
  rcases fns2_table body fns1 fns2 h01 h02 with ⟨hf1, hf2, hl1, hl2⟩
  let k := max 1 (max k1 (k1 * k2))
  let C := 100 * (c1 + c2 * c1 ^ k2 + 1)
  refine ⟨fns, body, C, k, by omega, rfl, fun a => ?_⟩
  have hsg := evalExpr_encSize_le (hev1 a); have hsf := evalExpr_encSize_le (hev2 (g a))
  refine (EvalExpr.letIn (EvalExpr.call hf1 (env := [a]) (argIdx := 0) rfl (hl1 (hev1 a)))
    (EvalExpr.call hf2 (env := [g a, a]) (argIdx := 0) rfl (hl2 (hev2 (g a))))).mono ?_
  have ha1 := encSize_pos a; have hp0 := pow_ge_one ha1 k
  have hpa : encSize a ≤ (encSize a) ^ k := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right ha1 (show 1 ≤ k by omega)
  have hB1 := Nat.mul_le_mul_left c1 (Nat.pow_le_pow_right ha1 (show k1 ≤ k by omega))
  have hB2 : c2 * (encSize (g a)) ^ k2 ≤ c2 * c1 ^ k2 * (encSize a) ^ k := by
    calc c2 * (encSize (g a)) ^ k2
        ≤ c2 * (c1 * (encSize a) ^ k1) ^ k2 := Nat.mul_le_mul_left c2 (Nat.pow_le_pow_left hsg k2)
      _ = c2 * c1 ^ k2 * (encSize a) ^ (k1 * k2) := by rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.mul_assoc]
      _ ≤ c2 * c1 ^ k2 * (encSize a) ^ k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right ha1 (by omega))
  dsimp only [encEnvLen, C]; rw [Nat.mul_assoc 100, Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega

/-- Composition `g ∘ h` of a `ValPolyComp` function after a `ValExpComp` function is `ValExpComp`. -/
theorem valPolyComp_comp_valExpComp {g h : Val → Val}
    (hg : ValPolyComp g) (hh : ValExpComp h) : ValExpComp (fun a => g (h a)) := by
  rcases hh with ⟨fns1, b1, c1, k1, _, h01, hev1⟩
  rcases hg with ⟨fns2, b2, c2, k2, _, h02, hev2⟩
  let off2 := 1 + fns1.length
  let body : Expr := .letIn (.call 1 0) (.call off2 0)
  let fns : List Expr := ([body] ++ fns1.map (shiftCalls 1)) ++ fns2.map (shiftCalls off2)
  rcases fns2_table body fns1 fns2 h01 h02 with ⟨hf1, hf2, hl1, hl2⟩
  let k := max 1 (max k1 (k1 * k2))
  let C := 100 * (c1 + c2 * c1 ^ k2 + 10)
  refine ⟨fns, body, C, k, by omega, rfl, fun x => ?_⟩
  have hsh := evalExpr_encSize_le (hev1 x); have hsg := evalExpr_encSize_le (hev2 (h (wordToVal x)))
  refine (EvalExpr.letIn (EvalExpr.call hf1 (env := [wordToVal x]) (argIdx := 0) rfl (hl1 (hev1 x)))
    (EvalExpr.call hf2 (env := [h (wordToVal x), wordToVal x]) (argIdx := 0) rfl
      (hl2 (hev2 (h (wordToVal x)))))).mono ?_
  let E := 2 ^ (k * x.length)
  have hE1 : 1 ≤ E := pow_ge_one (by decide) _
  have hxE : encSize (wordToVal x) ≤ 9 * E := by
    have h1 := encSize_wordToVal x; have h2 := linear_le_pow_two x.length; rw [Nat.pow_succ] at h2
    have h3 : 2 ^ x.length ≤ E := Nat.pow_le_pow_right (by decide)
      (by simpa only [Nat.one_mul] using Nat.mul_le_mul_right x.length (show 1 ≤ k by omega))
    omega
  have hB1 : c1 * 2 ^ (k1 * x.length) ≤ c1 * E :=
    Nat.mul_le_mul_left c1 (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega)))
  have hB2 : c2 * (encSize (h (wordToVal x))) ^ k2 ≤ c2 * c1 ^ k2 * E := by
    calc c2 * (encSize (h (wordToVal x))) ^ k2
        ≤ c2 * (c1 * 2 ^ (k1 * x.length)) ^ k2 := Nat.mul_le_mul_left c2 (Nat.pow_le_pow_left hsh k2)
      _ = c2 * c1 ^ k2 * 2 ^ (k1 * k2 * x.length) := by
          rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.mul_assoc, Nat.mul_right_comm k1 x.length k2]
      _ ≤ c2 * c1 ^ k2 * E :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega)))
  dsimp only [encEnvLen, C, E] at hB1 hB2 hxE ⊢
  rw [Nat.mul_assoc 100, Nat.add_mul, Nat.add_mul, Nat.mul_add 100, Nat.mul_add 100, ← Nat.mul_assoc 100 10]
  omega

/-- Every `ValPolyComp` function is automatically `ValExpComp`. -/
theorem valPolyComp_to_valExpComp {f : Val → Val} (hf : ValPolyComp f) : ValExpComp f := by
  have hid : ValExpComp (fun a => a) := by
    refine ⟨[.var 0], .var 0, 160, 1, by decide, rfl, fun x => ?_⟩
    refine (EvalExpr.var (env := [wordToVal x]) (idx := 0) rfl).mono ?_
    have h1 := encSize_wordToVal x; have h2 := linear_le_pow_two x.length; rw [Nat.pow_succ] at h2
    simp only [encEnvLen, Nat.add_zero, Nat.one_mul]; omega
  exact valPolyComp_comp_valExpComp hf hid

/-- Pattern-matching branch combinator: `ValPolyComp` is closed under
`match s a with | .nil => onNil a | .cons x y => onCons (.cons x (.cons y a))`. -/
theorem valPolyComp_match {s onNil onCons : Val → Val}
    (hs : ValPolyComp s) (hn : ValPolyComp onNil) (hc : ValPolyComp onCons) :
    ValPolyComp (fun a => match s a with
      | .nil => onNil a
      | .cons x y => onCons (.cons x (.cons y a))) := by
  rcases hs with ⟨fnsS, bS, cS, kS, _, h0S, hevS⟩
  rcases hn with ⟨fnsN, bN, cN, kN, _, h0N, hevN⟩
  rcases hc with ⟨fnsC, bC, cC, kC, _, h0C, hevC⟩
  let offN := 1 + fnsS.length
  let offC := offN + fnsN.length
  let body : Expr :=
    .letIn (.call 1 0)
      (.matchCons 0 (.call offN 1)
        (.letIn (.cons 1 3) (.letIn (.cons 1 0) (.call offC 0))))
  let fns : List Expr :=
    (([body] ++ fnsS.map (shiftCalls 1)) ++ fnsN.map (shiftCalls offN)) ++ fnsC.map (shiftCalls offC)
  rcases fns3_table body fnsS fnsN fnsC h0S h0N h0C with ⟨hfS, hfN, hfC, hlS, hlN, hlC⟩
  let k := max 1 (max kS (max kN (kS * kC + kC)))
  let C := 600 * (cS + cN + cC * (2 * cS + 4) ^ kC + 2)
  refine ⟨fns, body, C, k, by omega, rfl, fun a => ?_⟩
  have hsS := evalExpr_encSize_le (hevS a); have ha1 := encSize_pos a; have hp0 := pow_ge_one ha1 k
  have hpa : encSize a ≤ (encSize a) ^ k := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right ha1 (show 1 ≤ k by omega)
  have hBS := Nat.mul_le_mul_left cS (Nat.pow_le_pow_right ha1 (show kS ≤ k by omega))
  dsimp only
  cases hseq : s a with
  | nil =>
      have hsN := evalExpr_encSize_le (hevN a)
      have hBN := Nat.mul_le_mul_left cN (Nat.pow_le_pow_right ha1 (show kN ≤ k by omega))
      refine (EvalExpr.letIn (EvalExpr.call hfS (env := [a]) (argIdx := 0) rfl (hseq ▸ hlS (hevS a)))
        (EvalExpr.matchNil (idx := 0) rfl (EvalExpr.call hfN (env := [.nil, a]) (argIdx := 1) rfl
          (hlN (hevN a))))).mono ?_
      dsimp only [encEnvLen, encSize, C]; rw [Nat.mul_assoc 600, Nat.add_mul, Nat.add_mul, Nat.add_mul]; omega
  | cons x y =>
      let argC : Val := .cons x (.cons y a)
      have hsC_arg : encSize argC ≤ (2 * cS + 4) * (encSize a) ^ (kS + 1) := by
        have hxy : encSize x + encSize y ≤ encSize (s a) := by rw [hseq]; simp [encSize]
        have hcs : cS * (encSize a) ^ kS ≤ cS * (encSize a) ^ (kS + 1) :=
          Nat.mul_le_mul_left cS (Nat.pow_le_pow_right ha1 (Nat.le_succ kS))
        have hpa1 : encSize a ≤ (encSize a) ^ (kS + 1) := by
          simpa only [Nat.pow_one] using Nat.pow_le_pow_right ha1 (Nat.succ_pos kS)
        have h1 := pow_ge_one ha1 (kS + 1)
        dsimp only [argC, encSize]; rw [Nat.add_mul, Nat.mul_assoc]; omega
      have hBC : cC * (encSize argC) ^ kC ≤ cC * (2 * cS + 4) ^ kC * (encSize a) ^ k := by
        calc cC * (encSize argC) ^ kC
            ≤ cC * ((2 * cS + 4) * (encSize a) ^ (kS + 1)) ^ kC :=
              Nat.mul_le_mul_left cC (Nat.pow_le_pow_left hsC_arg kC)
          _ = cC * (2 * cS + 4) ^ kC * (encSize a) ^ (kS * kC + kC) := by
              rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.mul_assoc, Nat.add_mul, Nat.one_mul]
          _ ≤ cC * (2 * cS + 4) ^ kC * (encSize a) ^ k :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_right ha1 (by omega))
      have hsc_out := evalExpr_encSize_le (hevC argC)
      have hxy_le : encSize x + encSize y ≤ cS * (encSize a) ^ k := by
        have : encSize x + encSize y ≤ encSize (s a) := by rw [hseq]; simp [encSize]
        omega
      refine (EvalExpr.letIn (EvalExpr.call hfS (env := [a]) (argIdx := 0) rfl (hseq ▸ hlS (hevS a)))
        (EvalExpr.matchCons (idx := 0) rfl
          (EvalExpr.letIn (EvalExpr.cons (env := [x, y, .cons x y, a]) (i := 1) (j := 3) rfl rfl)
            (EvalExpr.letIn (EvalExpr.cons (env := [.cons y a, x, y, .cons x y, a]) (i := 1) (j := 0) rfl rfl)
              (EvalExpr.call hfC (env := [argC, .cons y a, x, y, .cons x y, a]) (argIdx := 0) rfl
                (hlC (hevC argC))))))).mono ?_
      dsimp only [argC, encEnvLen, encSize, C] at hsc_out hBC ⊢
      rw [Nat.mul_assoc 600, Nat.add_mul, Nat.add_mul, Nat.add_mul]; omega

/-- Boolean conditional combinator on `boolToVal`-encoded predicates (`false ↦ .nil`, `true ↦ .cons .nil .nil`). -/
theorem valPolyComp_ite {p t e : Val → Val}
    (hp : ValPolyComp p) (ht : ValPolyComp t) (he : ValPolyComp e) :
    ValPolyComp (fun a => match p a with | .nil => e a | .cons _ _ => t a) :=
  valPolyComp_congr (fun a => by cases p a <;> rfl)
    (valPolyComp_match hp he (valPolyComp_comp ht (valPolyComp_comp valPolyComp_snd valPolyComp_snd)))

/-- Right-spine fold over a `Val`-encoded list with step function `step (.cons h (.cons acc ctx))`. -/
def valFoldAux (step : Val → Val) : Val → Val → Val → Val
  | .nil, acc, _ => acc
  | .cons h t, acc, ctx => valFoldAux step t (step (.cons h (.cons acc ctx))) ctx

/-- Uniform intermediate accumulator size bound `M` along every step of `valFoldAux`. -/
def valFoldBound (step : Val → Val) : Val → Val → Val → Nat → Prop
  | .nil, acc, _, M => encSize acc ≤ M
  | .cons h t, acc, ctx, M =>
      encSize acc ≤ M ∧ valFoldBound step t (step (.cons h (.cons acc ctx))) ctx M

private theorem valFoldAux_encSize_le {step : Val → Val} {xs acc ctx : Val} {M : Nat}
    (hb : valFoldBound step xs acc ctx M) : encSize (valFoldAux step xs acc ctx) ≤ M := by
  induction xs generalizing acc with
  | nil => exact hb
  | cons _ _ _ ih => exact ih hb.2

/-- Spine-length measure on `Val` (number of right-spine `.cons` nodes). -/
def valSpineLen : Val → Nat
  | .nil => 0
  | .cons _ t => 1 + valSpineLen t

/-- The spine length of a `Val` never exceeds its total encoded bit size. -/
theorem valSpineLen_le_encSize (xs : Val) : valSpineLen xs ≤ encSize xs := by
  induction xs with
  | nil => simp [valSpineLen, encSize]
  | cons _ _ _ iht => simp [valSpineLen, encSize]; omega

/-- Polynomial-time closure of `ValPolyComp` under bounded-accumulator list folding (`valFoldAux`). -/
theorem valPolyComp_fold {step : Val → Val} (hstep : ValPolyComp step)
    (hbound : ∃ cM kM : Nat, 1 ≤ cM ∧ ∀ xs acc ctx : Val,
      valFoldBound step xs acc ctx (cM * (encSize (.cons xs (.cons acc ctx))) ^ kM)) :
    ValPolyComp (fun a => match a with
      | .cons xs (.cons acc ctx) => valFoldAux step xs acc ctx
      | _ => .nil) := by
  rcases hstep with ⟨fnsS, bS, cS, kS, _, h0S, hevS⟩
  rcases hbound with ⟨cM, kM, hcM, hM⟩
  let foldBody : Expr :=
    .matchCons 0 .nil
      (.matchCons 1 .nil
        (.matchCons 2 (.var 0)
          (.letIn (.cons 0 5)
            (.letIn (.call 1 0)
              (.letIn (.cons 0 5)
                (.letIn (.cons 4 0) (.call 0 0)))))))
  let fns : List Expr := foldBody :: fnsS.map (shiftCalls 1)
  have hf0 : fns[0]? = some foldBody := rfl
  have hf1 : fns[1]? = some (shiftCalls 1 bS) := by
    simp only [fns, List.getElem?_cons_succ, List.getElem?_map, h0S, Option.map_some]
  have haux : ∀ (M Sx Sc : Nat) (xs acc ctx : Val),
      encSize xs ≤ Sx → encSize ctx ≤ Sc → valFoldBound step xs acc ctx M →
      let stepCost := cS * (Sx + M + Sc + 3) ^ kS + 2400 * (Sx + M + Sc + 4)
      EvalExpr fns [.cons xs (.cons acc ctx)] foldBody
        (valFoldAux step xs acc ctx) ((valSpineLen xs + 1) * stepCost) := by
    intro M Sx Sc xs
    induction xs with
    | nil =>
        intro acc ctx hxs hctx hbd stepCost
        have hacc : encSize acc ≤ M := hbd
        refine (EvalExpr.matchCons (fns := fns) (env := [.cons .nil (.cons acc ctx)]) (idx := 0) rfl
          (EvalExpr.matchCons (idx := 1) rfl
            (EvalExpr.matchNil (idx := 2) rfl (EvalExpr.var (idx := 0) rfl)))).mono ?_
        dsimp only [valSpineLen, stepCost, encEnvLen, encSize]; omega
    | cons h t _ iht =>
        intro acc ctx hxs hctx hbd stepCost
        rcases hbd with ⟨hacc, hbd'⟩
        let stepArg : Val := .cons h (.cons acc ctx)
        let acc' : Val := step stepArg
        have ht_le : encSize t ≤ Sx := by simp only [encSize] at hxs; omega
        have hh_le : encSize h ≤ Sx := by simp only [encSize] at hxs; omega
        have hacc'_le : encSize acc' ≤ M := by
          cases t with | nil => exact hbd' | cons _ _ => exact hbd'.1
        have hStep : EvalExpr fns [stepArg] (shiftCalls 1 bS) acc' (cS * (encSize stepArg) ^ kS) := by
          have hr := shiftCalls_eval (pre := [foldBody]) (suf := []) (hevS stepArg)
          simpa only [fns, List.singleton_append, List.append_nil, List.length_singleton] using hr
        have hRec := iht acc' ctx ht_le hctx hbd'
        have hres_le : encSize (valFoldAux step t acc' ctx) ≤ M := valFoldAux_encSize_le hbd'
        refine (EvalExpr.matchCons (fns := fns) (env := [.cons (.cons h t) (.cons acc ctx)]) (idx := 0) rfl
          (EvalExpr.matchCons (idx := 1) rfl
            (EvalExpr.matchCons (idx := 2) rfl
              (EvalExpr.letIn (EvalExpr.cons (i := 0) (j := 5) rfl rfl)
                (EvalExpr.letIn (EvalExpr.call hf1 (argIdx := 0) rfl hStep)
                  (EvalExpr.letIn (EvalExpr.cons (i := 0) (j := 5) rfl rfl)
                    (EvalExpr.letIn (EvalExpr.cons (i := 4) (j := 0) rfl rfl)
                      (EvalExpr.call hf0 (argIdx := 0) rfl hRec)))))))).mono ?_
        have harg_sz : encSize stepArg ≤ Sx + M + Sc + 3 := by dsimp only [stepArg, encSize]; omega
        have hScost : cS * (encSize stepArg) ^ kS ≤ cS * (Sx + M + Sc + 3) ^ kS :=
          Nat.mul_le_mul_left cS (Nat.pow_le_pow_left harg_sz kS)
        have hmul_sp : (valSpineLen (.cons h t) + 1) * stepCost =
            (valSpineLen t + 1) * stepCost + stepCost := by
          dsimp only [valSpineLen]
          rw [Nat.add_comm 1 (valSpineLen t), Nat.add_mul, Nat.one_mul]
        clear * - hxs hctx hacc hacc'_le hres_le hScost hmul_sp
        rw [hmul_sp]; generalize (valSpineLen t + 1) * stepCost = Prev
        dsimp only [stepCost]; generalize cS * (Sx + M + Sc + 3) ^ kS = CS at hScost ⊢
        dsimp only [stepArg, encEnvLen, encSize] at hxs hScost ⊢; omega
  let K := max 1 kM * max 1 kS; let k := K + 1
  let A := cS * (4 * cM + 6) ^ kS + 2400 * (4 * cM + 7); let C := 2 * A + 160
  refine ⟨fns, foldBody, C, k, by omega, hf0, fun a => ?_⟩
  cases a with
  | nil =>
      refine (EvalExpr.matchNil (fns := fns) (env := [.nil]) (idx := 0) rfl .nil).mono ?_
      dsimp only [encEnvLen, encSize, C]; rw [Nat.one_pow]; omega
  | cons xs ac =>
      cases ac with
      | nil =>
          refine (EvalExpr.matchCons (fns := fns) (env := [.cons xs .nil]) (idx := 0) rfl
            (EvalExpr.matchNil (idx := 1) rfl .nil)).mono ?_
          have hN1 := encSize_pos (.cons xs .nil); have h1 := pow_ge_one hN1 k
          have hNk : encSize (.cons xs .nil) ≤ (encSize (.cons xs .nil)) ^ k := by
            simpa only [Nat.pow_one] using Nat.pow_le_pow_right hN1 (Nat.succ_pos K)
          dsimp only [encEnvLen, encSize, C] at hNk h1 ⊢; rw [Nat.add_mul]; omega
      | cons acc ctx =>
          let N := encSize (.cons xs (.cons acc ctx)); let M := cM * N ^ kM
          have hN1 := encSize_pos (.cons xs (.cons acc ctx))
          have hxs : encSize xs ≤ N := by dsimp only [N, encSize]; omega
          have hctx : encSize ctx ≤ N := by dsimp only [N, encSize]; omega
          refine (haux M N N xs acc ctx hxs hctx (hM xs acc ctx)).mono ?_
          have hsc : cS * (N + M + N + 3) ^ kS + 2400 * (N + M + N + 4) ≤ A * N ^ K :=
            Nat.le_trans
              (Nat.add_le_add (Nat.mul_le_mul_left cS (Nat.pow_le_pow_left (by clear * -; omega) kS))
                (Nat.mul_le_mul_left 2400 (by clear * -; omega)))
              (poly_nest_2m (N := N) (cM := cM) (kM := kM) (cMax := cS) (kMax := kS)
                (d1 := 3) (d2 := 4) (m := 2400) hN1 hcM (by decide) (by decide))
          calc (valSpineLen xs + 1) * (cS * (N + M + N + 3) ^ kS + 2400 * (N + M + N + 4))
              ≤ (2 * N) * (A * N ^ K) := Nat.mul_le_mul (by have := valSpineLen_le_encSize xs; omega) hsc
            _ = (2 * A) * N ^ k := by rw [Nat.mul_mul_mul_comm, Nat.mul_comm N (N ^ K), ← Nat.pow_succ]
            _ ≤ C * N ^ k := Nat.mul_le_mul_right _ (Nat.le_add_right (2 * A) 160)

private theorem valFoldBound_mono {step : Val → Val} {xs acc ctx : Val} {M₁ M₂ : Nat}
    (hle : M₁ ≤ M₂) (hb : valFoldBound step xs acc ctx M₁) :
    valFoldBound step xs acc ctx M₂ := by
  induction xs generalizing acc with
  | nil => exact Nat.le_trans hb hle
  | cons _ _ _ ih => exact ⟨Nat.le_trans hb.1 hle, ih hb.2⟩

private theorem valFoldBound_of_add {step : Val → Val} {cD kD Sx Sc : Nat}
    (hstep_sz : ∀ h acc ctx : Val,
      encSize (step (.cons h (.cons acc ctx))) ≤ encSize acc + cD * (encSize h + encSize ctx) ^ kD)
    (xs acc ctx : Val) (hxs : encSize xs ≤ Sx) (hctx : encSize ctx ≤ Sc) :
    valFoldBound step xs acc ctx (encSize acc + valSpineLen xs * (cD * (Sx + Sc) ^ kD)) := by
  induction xs generalizing acc with
  | nil => simp [valFoldBound, valSpineLen]
  | cons h t _ iht =>
      refine ⟨Nat.le_add_right _ _, ?_⟩
      have hh : encSize h ≤ Sx := by simp only [encSize] at hxs; omega
      have ht : encSize t ≤ Sx := by simp only [encSize] at hxs; omega
      have h1 : encSize (step (.cons h (.cons acc ctx))) ≤ encSize acc + cD * (Sx + Sc) ^ kD :=
        Nat.le_trans (hstep_sz h acc ctx)
          (Nat.add_le_add_left (Nat.mul_le_mul_left cD (Nat.pow_le_pow_left (by omega) kD)) _)
      refine valFoldBound_mono ?_ (iht _ ht)
      dsimp only [valSpineLen]; rw [Nat.add_comm 1, Nat.succ_mul]; omega

/-- Additive-growth corollary of `valPolyComp_fold`: any fold whose step increases `encSize acc` by at
most `cD * (encSize h + encSize ctx) ^ kD` is `ValPolyComp`. -/
theorem valPolyComp_fold_add {step : Val → Val} (hstep : ValPolyComp step) (cD kD : Nat)
    (hstep_sz : ∀ h acc ctx : Val,
      encSize (step (.cons h (.cons acc ctx))) ≤ encSize acc + cD * (encSize h + encSize ctx) ^ kD) :
    ValPolyComp (fun a => match a with
      | .cons xs (.cons acc ctx) => valFoldAux step xs acc ctx
      | _ => .nil) := by
  refine valPolyComp_fold hstep ⟨cD * 2 ^ kD + 1, kD + 1, by omega, fun xs acc ctx => ?_⟩
  let N := encSize (.cons xs (.cons acc ctx))
  have hxs : encSize xs ≤ N := by dsimp only [N, encSize]; omega
  have hctx : encSize ctx ≤ N := by dsimp only [N, encSize]; omega
  have hacc : encSize acc ≤ N := by dsimp only [N, encSize]; omega
  have hN1 : 1 ≤ N := encSize_pos _
  refine valFoldBound_mono ?_ (valFoldBound_of_add hstep_sz xs acc ctx hxs hctx)
  have hsp : valSpineLen xs ≤ N := Nat.le_trans (valSpineLen_le_encSize xs) hxs
  have h2N : (N + N) ^ kD = 2 ^ kD * N ^ kD := by rw [← Nat.two_mul, Nat.mul_pow]
  have hterm : valSpineLen xs * (cD * (N + N) ^ kD) ≤ (cD * 2 ^ kD) * N ^ (kD + 1) := by
    rw [h2N]
    calc valSpineLen xs * (cD * (2 ^ kD * N ^ kD))
        ≤ N * (cD * (2 ^ kD * N ^ kD)) := Nat.mul_le_mul_right _ hsp
      _ = (cD * 2 ^ kD) * (N ^ kD * N) := by
          rw [Nat.mul_comm N, Nat.mul_assoc cD, Nat.mul_assoc (2 ^ kD), ← Nat.mul_assoc cD (2 ^ kD)]
      _ = (cD * 2 ^ kD) * N ^ (kD + 1) := by rw [← Nat.pow_succ]
  have hN_pow : encSize acc ≤ 1 * N ^ (kD + 1) := by
    rw [Nat.one_mul]
    exact Nat.le_trans hacc (by simpa only [Nat.pow_one] using Nat.pow_le_pow_right hN1 (Nat.succ_pos kD))
  simpa only [Nat.add_mul, Nat.add_comm] using Nat.add_le_add hterm hN_pow

/-- Tagged binary-tree recursion over `Val`:
`.nil ↦ onNil ctx`, `.cons .nil p ↦ onLeaf (.cons p ctx)`,
`.cons (.cons tag l) r ↦ onBranch (.cons tag (.cons (rec l) (.cons (rec r) ctx)))`. -/
def valTreeRec (onNil onLeaf onBranch : Val → Val) : Val → Val → Val
  | .nil, ctx => onNil ctx
  | .cons .nil p, ctx => onLeaf (.cons p ctx)
  | .cons (.cons tag l) r, ctx =>
      onBranch (.cons tag (.cons (valTreeRec onNil onLeaf onBranch l ctx)
        (.cons (valTreeRec onNil onLeaf onBranch r ctx) ctx)))

/-- Uniform output-size bound `M` across every subtree of `valTreeRec`. -/
def valTreeBound (onNil onLeaf onBranch : Val → Val) : Val → Val → Nat → Prop
  | .nil, ctx, M => encSize (onNil ctx) ≤ M
  | .cons .nil p, ctx, M => encSize (onLeaf (.cons p ctx)) ≤ M
  | .cons (.cons tag l) r, ctx, M =>
      encSize (valTreeRec onNil onLeaf onBranch (.cons (.cons tag l) r) ctx) ≤ M ∧
      valTreeBound onNil onLeaf onBranch l ctx M ∧
      valTreeBound onNil onLeaf onBranch r ctx M

private def valTreeNodes : Val → Nat
  | .nil => 1
  | .cons .nil _ => 1
  | .cons (.cons _ l) r => 1 + valTreeNodes l + valTreeNodes r

private theorem valTreeNodes_le_encSize (t : Val) : valTreeNodes t ≤ encSize t := by
  match t with
  | .nil => simp [valTreeNodes, encSize]
  | .cons .nil _ => simp [valTreeNodes, encSize]; omega
  | .cons (.cons _ l) r =>
      have hl := valTreeNodes_le_encSize l; have hr := valTreeNodes_le_encSize r
      simp only [valTreeNodes, encSize]; omega

/-- Polynomial-time closure of `ValPolyComp` under bounded-output tagged binary-tree recursion. -/
theorem valPolyComp_treeRec {onNil onLeaf onBranch : Val → Val}
    (hNil : ValPolyComp onNil) (hLeaf : ValPolyComp onLeaf) (hBr : ValPolyComp onBranch)
    (hbound : ∃ cM kM : Nat, 1 ≤ cM ∧ ∀ t ctx : Val,
      valTreeBound onNil onLeaf onBranch t ctx (cM * (encSize (.cons t ctx)) ^ kM)) :
    ValPolyComp (fun a => match a with
      | .cons t ctx => valTreeRec onNil onLeaf onBranch t ctx
      | .nil => .nil) := by
  rcases hNil with ⟨fnsN, bN, cN, kN, _, h0N, hevN⟩
  rcases hLeaf with ⟨fnsL, bL, cL, kL, _, h0L, hevL⟩
  rcases hBr with ⟨fnsB, bB, cB, kB, _, h0B, hevB⟩
  rcases hbound with ⟨cM, kM, hcM, hM⟩
  let offN := 1
  let offL := offN + fnsN.length
  let offB := offL + fnsL.length
  let recBody : Expr :=
    .matchCons 0 .nil
      (.matchCons 0 (.call offN 1)
        (.matchCons 0
          (.letIn (.cons 1 3) (.call offL 0))
          (.letIn (.cons 1 5)
            (.letIn (.call 0 0)
              (.letIn (.cons 5 7)
                (.letIn (.call 0 0)
                  (.letIn (.cons 0 9)
                    (.letIn (.cons 3 0)
                      (.letIn (.cons 6 0) (.call offB 0))))))))))
  let fns : List Expr :=
    (([recBody] ++ fnsN.map (shiftCalls offN)) ++ fnsL.map (shiftCalls offL)) ++
      fnsB.map (shiftCalls offB)
  have hf0 : fns[0]? = some recBody := rfl
  rcases fns3_table recBody fnsN fnsL fnsB h0N h0L h0B with ⟨hfN, hfL, hfB, hlN, hlL, hlB⟩
  let kMax := max kN (max kL kB)
  let cMax := cN + cL + cB + 1
  have haux : ∀ (M St Sc : Nat) (t ctx : Val),
      encSize t ≤ St → encSize ctx ≤ Sc → valTreeBound onNil onLeaf onBranch t ctx M →
      let S := St + 2 * M + Sc + 4
      let nodeCost := cMax * S ^ kMax + 8000 * S
      EvalExpr fns [.cons t ctx] recBody (valTreeRec onNil onLeaf onBranch t ctx)
        (valTreeNodes t * nodeCost) := by
    intro M St Sc t ctx hSt hSc hbd S nodeCost
    have hcost_le : ∀ {c0 k0 sz : Nat}, c0 ≤ cMax → k0 ≤ kMax → sz ≤ S →
        c0 * sz ^ k0 ≤ cMax * S ^ kMax := fun {c0 k0 sz} hc hk hsz =>
      Nat.mul_le_mul hc (Nat.le_trans (Nat.pow_le_pow_left hsz k0)
        (Nat.pow_le_pow_right (by dsimp only [S]; omega) hk))
    suffices ∀ (n : Nat) (t : Val), encSize t ≤ n → encSize t ≤ St →
        valTreeBound onNil onLeaf onBranch t ctx M →
        EvalExpr fns [.cons t ctx] recBody (valTreeRec onNil onLeaf onBranch t ctx)
          (valTreeNodes t * nodeCost) from this (encSize t) t (Nat.le_refl _) hSt hbd
    intro n
    induction n with
    | zero => intro t h0; have := encSize_pos t; omega
    | succ n ih =>
        intro t hn hSt hbd
        match t with
        | .nil =>
            refine (EvalExpr.matchCons (fns := fns) (env := [.cons .nil ctx]) (idx := 0) rfl
              (EvalExpr.matchNil (idx := 0) rfl (EvalExpr.call hfN (argIdx := 1) rfl
                (hlN (hevN ctx))))).mono ?_
            have h1 := hcost_le (c0 := cN) (k0 := kN) (sz := encSize ctx)
              (by omega) (by omega) (by dsimp only [S]; omega)
            rw [show valTreeNodes .nil * nodeCost = nodeCost from Nat.one_mul _]
            dsimp only [valTreeBound] at hbd
            dsimp only [nodeCost, S, encEnvLen, encSize] at h1 ⊢
            clear * - hSc hbd h1; omega
        | .cons .nil p =>
            refine (EvalExpr.matchCons (fns := fns) (env := [.cons (.cons .nil p) ctx]) (idx := 0) rfl
              (EvalExpr.matchCons (idx := 0) rfl
                (EvalExpr.matchNil (idx := 0) rfl
                  (EvalExpr.letIn (EvalExpr.cons (i := 1) (j := 3) rfl rfl)
                    (EvalExpr.call hfL (argIdx := 0) rfl (hlL (hevL (.cons p ctx)))))))).mono ?_
            have h1 := hcost_le (c0 := cL) (k0 := kL) (sz := encSize (.cons p ctx))
              (by omega) (by omega) (by dsimp only [S, encSize] at hSt ⊢; omega)
            rw [show valTreeNodes (.cons .nil p) * nodeCost = nodeCost from Nat.one_mul _]
            dsimp only [valTreeBound] at hbd
            dsimp only [nodeCost, S, encEnvLen, encSize] at hSt h1 ⊢
            clear * - hSt hSc hbd h1; omega
        | .cons (.cons tag l) r =>
            rcases hbd with ⟨hres, hbdL, hbdR⟩
            have hlSt : encSize l ≤ St := by simp only [encSize] at hSt; omega
            have hrSt : encSize r ≤ St := by simp only [encSize] at hSt; omega
            have hRecL := ih l (by simp only [encSize] at hn; omega) hlSt hbdL
            have hRecR := ih r (by simp only [encSize] at hn; omega) hrSt hbdR
            let vl := valTreeRec onNil onLeaf onBranch l ctx
            let vr := valTreeRec onNil onLeaf onBranch r ctx
            have hvlM : encSize vl ≤ M := by
              cases l with
              | nil => exact hbdL
              | cons a _ => cases a with | nil => exact hbdL | cons _ _ => exact hbdL.1
            have hvrM : encSize vr ≤ M := by
              cases r with
              | nil => exact hbdR
              | cons a _ => cases a with | nil => exact hbdR | cons _ _ => exact hbdR.1
            let bArg : Val := .cons tag (.cons vl (.cons vr ctx))
            refine (EvalExpr.matchCons (fns := fns) (env := [.cons (.cons (.cons tag l) r) ctx])
              (idx := 0) rfl
              (EvalExpr.matchCons (idx := 0) rfl
                (EvalExpr.matchCons (idx := 0) rfl
                  (EvalExpr.letIn (EvalExpr.cons (i := 1) (j := 5) rfl rfl)
                    (EvalExpr.letIn (EvalExpr.call hf0 (argIdx := 0) rfl hRecL)
                      (EvalExpr.letIn (EvalExpr.cons (i := 5) (j := 7) rfl rfl)
                        (EvalExpr.letIn (EvalExpr.call hf0 (argIdx := 0) rfl hRecR)
                          (EvalExpr.letIn (EvalExpr.cons (i := 0) (j := 9) rfl rfl)
                            (EvalExpr.letIn (EvalExpr.cons (i := 3) (j := 0) rfl rfl)
                              (EvalExpr.letIn (EvalExpr.cons (i := 6) (j := 0) rfl rfl)
                                (EvalExpr.call hfB (argIdx := 0) rfl
                                  (hlB (hevB bArg))))))))))))).mono ?_
            have h1 := hcost_le (c0 := cB) (k0 := kB) (sz := encSize bArg)
              (by omega) (by omega) (by dsimp only [bArg, S, encSize] at hSt ⊢; omega)
            have hnd : valTreeNodes (.cons (.cons tag l) r) * nodeCost =
                nodeCost + valTreeNodes l * nodeCost + valTreeNodes r * nodeCost := by
              dsimp only [valTreeNodes]; simp only [Nat.add_mul, Nat.one_mul]
            clear * - hSt hSc hres hvlM hvrM h1 hnd
            rw [hnd]
            have hnc : nodeCost = cMax * S ^ kMax + 8000 * S := rfl
            have hS : S = St + 2 * M + Sc + 4 := rfl
            dsimp only [bArg, vl, vr, valTreeRec, encEnvLen, encSize] at hSt hres hvlM hvrM h1 ⊢; omega
  let K := max 1 kM * max 1 kMax; let k := K + 1
  let A := cMax * (4 * cM + 6) ^ kMax + 8000 * (4 * cM + 7); let C := A + 120
  refine ⟨fns, recBody, C, k, by omega, hf0, fun a => ?_⟩
  cases a with
  | nil =>
      refine (EvalExpr.matchNil (fns := fns) (env := [.nil]) (idx := 0) rfl .nil).mono ?_
      dsimp only [encEnvLen, encSize, C]; rw [Nat.one_pow]; omega
  | cons t ctx =>
      let N := encSize (.cons t ctx); let M := cM * N ^ kM; have hN1 := encSize_pos (.cons t ctx)
      have ht : encSize t ≤ N := by dsimp only [N, encSize]; omega
      have hctx : encSize ctx ≤ N := by dsimp only [N, encSize]; omega
      refine (haux M N N t ctx ht hctx (hM t ctx)).mono ?_
      have hnode : cMax * (N + 2 * M + N + 4) ^ kMax + 8000 * (N + 2 * M + N + 4) ≤ A * N ^ K :=
        poly_nest_2m (d1 := 4) (d2 := 4) (m := 8000) hN1 hcM (by decide) (by decide)
      calc valTreeNodes t * (cMax * (N + 2 * M + N + 4) ^ kMax + 8000 * (N + 2 * M + N + 4))
          ≤ N * (A * N ^ K) := Nat.mul_le_mul (Nat.le_trans (valTreeNodes_le_encSize t) ht) hnode
        _ = A * N ^ k := by rw [Nat.mul_left_comm, Nat.mul_comm N (N ^ K), ← Nat.pow_succ]
        _ ≤ C * N ^ k := Nat.mul_le_mul_right _ (Nat.le_add_right A 120)

end ValCompAlgebra

end PNP.UniformEPrMANearMaxCore

