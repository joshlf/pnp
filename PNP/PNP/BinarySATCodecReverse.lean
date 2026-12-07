import PNP.BinarySATCodecForward

/-!
# Binary-Indexed CNF SAT Reverse Compiler (`satWord` Validation and Unary-to-Binary Lexer)

This module compiles the validation and tokenization phases needed for the reverse polynomial-time
reduction `SATCertificate.satWord ≤_p satWordBin`:

1. **Unary Formula Validation (`isWellFormedUnaryBlock`):** Validates `SATCertificate.decodeFormula xs`
   for arbitrary left-stack tape context `L` using deterministic two-state stream transducers
   (`uSplitHeaderStep`, `uSplitBodyStep`) and `SATUniversalSearch.verifyFormulaBlock`.
2. **Unary-to-Binary RPN Lexer (`uLexBlock`):** Tokenizes a validated formula body left-to-right into
   a packed reversed RPN token stream (`(bodyTokens f).reverse.map tokWord`) whose variable tokens
   carry binary indices computed directly via `incBinAppendBlock`.

3. **Tseitin Subroutines (`binClausesPref`, `TState`, Gate Arms):** Defines `binClausesPref` and
   compiles the primitive field/literal appenders (`tseitinZeroArm`, `tseitinVarArm`,
   `tseitinNotValidArm`) consumed by `PNP.BinarySATCodecBridge` for `tseitinBodyBlock`.

`PNP.BinarySATCodecBridge` imports this module to assemble `tseitinStepBlock`,
`tseitinBodyBlock`, and `polyTimeReduces_satWord_satWordBin`, and to prove the
bidirectional `InP`/`InPPoly` equivalences, crossing lower bounds, and eight-way barrier theorem.
-/

namespace PNP.BinarySATCodecBridge

open BinaryMachine ClockedSearch BinaryBlock FramedCallLayout SATUniversalSearch OptimalProofSystems

/-! ## Section 1: Reverse Transducer Subroutines (`isWellFormedUnaryBlock` and `uLexBlock`) -/

/-- Monotone scaling bound for `C * B ^ d` under `B ≤ S`. -/
theorem mul_pow_le {t C B S d : Nat} (ht : t ≤ C * B ^ d) (hB : B ≤ S) :
    t ≤ C * S ^ d :=
  Nat.le_trans ht (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hB d))

/-- Monotone scaling bound for linear-plus-quadratic bounds `C1 * fc1 + C2 * fc2 ^ 2`. -/
theorem scale_add_sq_le {t fc1 fc2 B1 B2 C1 C2 : Nat}
    (ht : t ≤ C1 * fc1 + C2 * fc2 ^ 2) (h1 : fc1 ≤ B1) (h2 : fc2 ≤ B2) :
    t ≤ C1 * B1 + C2 * B2 ^ 2 :=
  Nat.le_trans ht (Nat.add_le_add (Nat.mul_le_mul_left C1 h1)
    (Nat.mul_le_mul_left C2 (Nat.pow_le_pow_left h2 2)))

/-- Simplification lemma for single-exit block exit maps at index `0`. -/
theorem exits1_app (a : Nat) : exits1 a 0 = a := rfl
/-- Simplification lemma for two-exit block exit maps at index `0`. -/
theorem exits2_zero (a b : Nat) : exits2 a b 0 = a := rfl
/-- Simplification lemma for two-exit block exit maps at index `1`. -/
theorem exits2_one (a b : Nat) : exits2 a b 1 = b := rfl
/-- Simplification lemma for three-exit block exit maps at index `0`. -/
theorem exits3_zero (a b c : Nat) : exits3 a b c 0 = a := rfl
/-- Simplification lemma for three-exit block exit maps at index `1`. -/
theorem exits3_one (a b c : Nat) : exits3 a b c 1 = b := rfl
/-- Simplification lemma for three-exit block exit maps at index `2`. -/
theorem exits3_two (a b c : Nat) : exits3 a b c 2 = c := rfl

/-- Canonical empty word rejected by `satWordBin`. -/
def badBin : Word := []

/-- `satWordBin` rejects `badBin`. -/
theorem satWordBin_badBin : satWordBin badBin = false :=
  satWordBin_malformed (by rfl)

/-- Deterministic 2-state stream transducer step splitting a unary header prefix `1^n` before
the first `false` bit. -/
private def uSplitHeaderStep : Fin 2 → Bool → Fin 2 × Word
  | ⟨0, _⟩, true => (0, [true])
  | _, _ => (1, [])

/-- Deterministic 2-state stream transducer step copying all bits strictly after the first
`false` bit. -/
private def uSplitBodyStep : Fin 2 → Bool → Fin 2 × Word
  | ⟨0, _⟩, true => (0, [])
  | ⟨0, _⟩, false => (1, [])
  | ⟨_ + 1, _⟩, b => (1, [b])

private theorem foldl_uSplitHeaderStep_eq (xs acc : Word) :
    xs.foldl (streamFoldStep uSplitHeaderStep) (0, acc) =
      match SATCertificate.parseUnary xs with
      | none => (0, acc ++ List.replicate xs.length true)
      | some (n, _) => (1, acc ++ List.replicate n true) := by
  have h1 : ∀ (w a : Word), w.foldl (streamFoldStep uSplitHeaderStep) (1, a) = (1, a) := by
    intro w
    induction w with
    | nil => intro a; rfl
    | cons b' t' ih' =>
        intro a
        have hs : uSplitHeaderStep 1 b' = (1, []) := by cases b' <;> rfl
        simp only [List.foldl_cons, streamFoldStep, hs, List.append_nil]
        exact ih' a
  induction xs generalizing acc with
  | nil => simp [SATCertificate.parseUnary]
  | cons b t ih =>
      cases b
      · have hs : uSplitHeaderStep 0 false = (1, []) := rfl
        simp only [List.foldl_cons, streamFoldStep, hs, List.append_nil, h1,
          SATCertificate.parseUnary, List.replicate_zero]
      · have hs : uSplitHeaderStep 0 true = (0, [true]) := rfl
        simp only [List.foldl_cons, streamFoldStep, hs, SATCertificate.parseUnary]
        rw [ih (acc ++ [true])]
        rcases SATCertificate.parseUnary t with _ | ⟨n, rest⟩
        · simp [List.replicate_succ, List.append_assoc]
        · simp [List.replicate_succ, List.append_assoc]

private theorem foldl_uSplitBodyStep_eq (xs acc : Word) :
    xs.foldl (streamFoldStep uSplitBodyStep) (0, acc) =
      match SATCertificate.parseUnary xs with
      | none => (0, acc)
      | some (_, body) => (1, acc ++ body) := by
  have h1 : ∀ (w a : Word), w.foldl (streamFoldStep uSplitBodyStep) (1, a) = (1, a ++ w) := by
    intro w
    induction w with
    | nil => intro a; simp
    | cons b' t' ih' =>
        intro a
        have hs : uSplitBodyStep 1 b' = (1, [b']) := by cases b' <;> rfl
        simp only [List.foldl_cons, streamFoldStep, hs, ih', List.append_assoc,
          List.singleton_append]
  induction xs generalizing acc with
  | nil => simp [SATCertificate.parseUnary]
  | cons b t ih =>
      cases b
      · have hs : uSplitBodyStep 0 false = (1, []) := rfl
        simp only [List.foldl_cons, streamFoldStep, hs, List.append_nil, h1,
          SATCertificate.parseUnary]
      · have hs : uSplitBodyStep 0 true = (0, []) := rfl
        simp only [List.foldl_cons, streamFoldStep, hs, List.append_nil,
          SATCertificate.parseUnary]
        rw [ih acc]
        cases SATCertificate.parseUnary t <;> rfl

/-- Arbitrary-left-stack unary formula validator and body extractor: on `[xs]`, exits `0` with
`[xs]` when `SATCertificate.decodeFormula xs = none`, and exits `1` with
`[xs, encodeBody f]` when `SATCertificate.decodeFormula xs = some ⟨n, f⟩`. -/
def isWellFormedUnaryBlock : Block 2 :=
  let vfy : Block 2 := (verifyFormulaBlock 0).retarget
    (fun e : Fin 3 => if e.val = 0 then (0 : Fin 2) else 1)
  (pushFieldIrred 1).seq
    ((streamTransduceWord uSplitHeaderStep 0).seq2
      ((wipeFieldsIrred 1 1).retarget (fun _ => 0))
      (vfy.seq2
        ((wipeFieldsIrred 1 1).retarget (fun _ => 0))
        ((wipeFieldsIrred 1 1).seq
          ((pushTrans1 uSplitBodyStep 0 0).retarget (fun _ => 1)))))

/-- `isWellFormedUnaryBlock` has strictly positive state count. -/
theorem isWellFormedUnaryBlock_len_pos : 0 < isWellFormedUnaryBlock.len := by
  simp only [isWellFormedUnaryBlock, Block.seq_len]
  exact Nat.add_pos_left (pushFieldIrred_len_pos 1) _

private theorem parseUnary_eq_none_decode_none {xs : Word}
    (h : SATCertificate.parseUnary xs = none) :
    SATCertificate.decodeFormula xs = none := by
  simp [SATCertificate.decodeFormula, h]

private theorem streamTransduceWord_len_pos {K : Nat} (stepFn : Fin K → Bool → Fin K × Word)
    (k_mid : Nat) : 0 < (streamTransduceWord stepFn k_mid).len := by
  unfold streamTransduceWord; simp [Block.seq_len, Block.atom_len]

/-- Execution specification for `isWellFormedUnaryBlock` preserving arbitrary left stack `L`. -/
theorem isWellFormedUnaryBlock_exec {p : Program} {base : Nat} {exits : Fin 2 → Nat}
    (h : Installed isWellFormedUnaryBlock p base exits) (xs : Word) (L : List Symbol) (M : Nat) :
    let S := xs.length + 14
    ∃ t M', t ≤ 100000 * S ^ 3 ∧
      match SATCertificate.decodeFormula xs with
      | none =>
          Executes (step p) (base, L, none, encodeFields [xs] ++ blanks M)
            t (exits 0, L, none, encodeFields [xs] ++ blanks M')
      | some ⟨_, f⟩ =>
          Executes (step p) (base, L, none, encodeFields [xs] ++ blanks M)
            t (exits 1, L, none, encodeFields [xs, SATCertificate.encodeBody f] ++ blanks M') := by
  dsimp only
  set S := xs.length + 14
  have hS1 : 1 ≤ S := by dsimp only [S]; omega
  have hS2 : S ≤ S ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) S
  have hS3 : S ^ 2 ≤ S ^ 3 := Nat.pow_le_pow_right hS1 (by decide)
  unfold isWellFormedUnaryBlock at h
  have i1 := sl h
  obtain ⟨iTr, iBad0, iVfy⟩ := s2p h.seq_right
  obtain ⟨t1, M1, ht1, e1⟩ := pushFieldIrred_exec [xs] rfl i1 L M
  have htr_pos : 0 < (streamTransduceWord uSplitHeaderStep 0).len :=
    streamTransduceWord_len_pos uSplitHeaderStep 0
  have hseq2_pos : 0 < ((streamTransduceWord uSplitHeaderStep 0).seq2
      ((wipeFieldsIrred 1 1).retarget fun _ => (0 : Fin 2))
      (((verifyFormulaBlock 0).retarget fun e => if e.val = 0 then (0 : Fin 2) else 1).seq2
        ((wipeFieldsIrred 1 1).retarget fun _ => (0 : Fin 2))
        ((wipeFieldsIrred 1 1).seq
          ((pushTrans1 uSplitBodyStep 0 0).retarget fun _ => (1 : Fin 2))))).len := by
    simp only [Block.seq2_len]
    exact Nat.add_pos_left (Nat.add_pos_left htr_pos _) _
  rw [exits1_app, entry_of_pos hseq2_pos] at e1
  have hmH : ∀ (s : Fin 2) (b : Bool), (uSplitHeaderStep s b).2.length ≤ 1 := by
    intro s b; fin_cases s <;> cases b <;> decide
  obtain ⟨t2, M2, ht2, e2⟩ :=
    streamTransduceWord_exec (by decide : 0 < 2) uSplitHeaderStep [] hmH iTr xs [] L M1
  rw [show (⟨0, by decide⟩ : Fin 2) = 0 from rfl, foldl_uSplitHeaderStep_eq,
    List.nil_append] at e2
  have ht1_b : t1 ≤ 2 * S ^ 3 := by
    have : t1 ≤ 2 * S := by simp [fieldsCost] at ht1; dsimp only [S]; omega
    exact Nat.le_trans this (Nat.mul_le_mul_left 2 (Nat.le_trans hS2 hS3))
  have ht2_b : t2 ≤ 20 * S ^ 3 := by
    simp only [fieldsCost, List.length_nil] at ht2
    have hmul : (xs.length + 1) * (2 * xs.length + 2 * 0 + 2 * (0 + xs.length * (1 + 1)) +
        3 * (1 + 1) + 16) ≤ S * (20 * S) :=
      Nat.mul_le_mul (by dsimp only [S]; omega) (by dsimp only [S]; omega)
    rw [Nat.mul_left_comm, ← Nat.pow_two] at hmul
    exact Nat.le_trans ht2 (Nat.le_trans hmul (Nat.mul_le_mul_left 20 hS3))
  rcases hp : SATCertificate.parseUnary xs with _ | ⟨n, body⟩
  · have hdec : SATCertificate.decodeFormula xs = none := parseUnary_eq_none_decode_none hp
    simp only [hp, hdec, exits2_zero] at e2 ⊢
    rw [entry_of_pos (by simp [wipeFieldsIrred_len_pos])] at e2
    obtain ⟨t3, M3, ht3, e3⟩ :=
      wipeFieldsIrred_exec [xs] [List.replicate xs.length true] rfl rfl iBad0.retarget L M2
    have ht3_b : t3 ≤ 10 * S ^ 3 := by
      have : t3 ≤ 10 * S := by simp [fieldsCost] at ht3; dsimp only [S]; omega
      exact Nat.le_trans this (Nat.mul_le_mul_left 10 (Nat.le_trans hS2 hS3))
    exact ⟨t1 + (t2 + t3), M3, by omega, execComp e1 (execComp e2 e3)⟩
  · have hxs_eq : xs = List.replicate n true ++ false :: body := by
      simpa [SATCertificate.unary] using SATCertificate.parseUnary_sound hp
    have hn_le : n ≤ xs.length := by
      have := congrArg List.length hxs_eq; simp at this; omega
    simp only [hp, exits2_one] at e2
    have hvfy_pos : 0 < ((verifyFormulaBlock 0).retarget
        (fun e : Fin 3 => if e.val = 0 then (0 : Fin 2) else 1)).len := by
      simp [Block.retarget_len, verifyFormulaBlock_len_pos]
    have hvfy_seq_pos : 0 < (((verifyFormulaBlock 0).retarget
        (fun e : Fin 3 => if e.val = 0 then (0 : Fin 2) else 1)).seq2
        ((wipeFieldsIrred 1 1).retarget fun _ => (0 : Fin 2))
        ((wipeFieldsIrred 1 1).seq ((pushTrans1 uSplitBodyStep 0 0).retarget fun _ => 1))).len := by
      simp only [Block.seq2_len]
      exact Nat.add_pos_left (Nat.add_pos_left hvfy_pos _) _
    rw [entry_of_pos hvfy_seq_pos] at e2
    obtain ⟨iV, iBad1, iGood⟩ := s2p iVfy
    obtain ⟨t3, M3, ht3, e3⟩ :=
      verifyFormulaBlock_exec [] iV.retarget body (List.replicate n true) L M2
    have heq_xs : List.replicate (List.replicate n true).length true ++ false :: body = xs := by
      simpa [List.length_replicate] using hxs_eq.symm
    rw [heq_xs] at e3 ht3
    have ht3_b : t3 ≤ 13500 * S ^ 3 := by
      have hs3 : xs.length + fieldsCost ([] : List Word) + (List.replicate n true).length + 10 ≤
          3 * S := by
        simp [fieldsCost]; dsimp only [S]; omega
      have h3 := mul_pow_le ht3 hs3
      rwa [show 500 * (3 * S) ^ 3 = 13500 * S ^ 3 by rw [Nat.mul_pow, ← Nat.mul_assoc]] at h3
    rcases hdec : SATCertificate.decodeFormula xs with _ | ⟨n', f⟩
    · simp only [hdec, optBoolExit] at e3
      change Executes (step p) _ t3
        (exits2 _ _ (0 : Fin 2), L, none, encodeFields [xs, List.replicate n true] ++ blanks M3)
        at e3
      rw [exits2_zero, entry_of_pos (by simp [wipeFieldsIrred_len_pos])] at e3
      obtain ⟨t4, M4, ht4, e4⟩ :=
        wipeFieldsIrred_exec [xs] [List.replicate n true] rfl rfl iBad1.retarget L M3
      have ht4_b : t4 ≤ 10 * S ^ 3 := by
        have : t4 ≤ 10 * S := by simp [fieldsCost] at ht4; dsimp only [S]; omega
        exact Nat.le_trans this (Nat.mul_le_mul_left 10 (Nat.le_trans hS2 hS3))
      exact ⟨t1 + (t2 + (t3 + t4)), M4, by omega, execComp e1 (execComp e2 (execComp e3 e4))⟩
    · have hxs_f : xs = SATCertificate.encodeFormula f :=
        SATCertificate.decodeFormula_sound hdec
      have hbody_eq : body = SATCertificate.encodeBody f := by
        have h_un : ∀ (a b : Nat) (x y : Word),
            List.replicate a true ++ false :: x = List.replicate b true ++ false :: y → x = y := by
          intro a
          induction a with
          | zero =>
              intro b x y heq
              cases b with
              | zero => simpa using heq
              | succ b' =>
                  simp only [List.replicate_zero, List.replicate_succ, List.nil_append,
                    List.cons_append, List.cons.injEq] at heq
                  exact absurd heq.1 (by decide)
          | succ a ih =>
              intro b x y heq; cases b with
              | zero =>
                  simp only [List.replicate_zero, List.replicate_succ, List.nil_append,
                    List.cons_append, List.cons.injEq] at heq
                  exact absurd heq.1 (by decide)
              | succ b' =>
                  simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at heq
                  exact ih _ _ _ heq.2
        have hxs_f' : xs = List.replicate n' true ++ false :: SATCertificate.encodeBody f := by
          simpa [SATCertificate.encodeFormula, SATCertificate.unary] using hxs_f
        exact h_un n n' body (SATCertificate.encodeBody f) (hxs_eq.symm.trans hxs_f')
      simp only [hdec] at e3
      have hret_one : (if (optBoolExit (some (f.eval fun i =>
            (BinaryCounter.value (List.replicate n true)).testBit ↑i))).val = 0
          then (0 : Fin 2) else 1) = 1 := by
        cases f.eval (fun i => (BinaryCounter.value (List.replicate n true)).testBit ↑i) <;>
          rfl
      rw [hret_one, exits2_one, entry_of_pos (by simp [wipeFieldsIrred_len_pos])] at e3
      have iW1 := sl iGood
      have iB1 := iGood.seq_right
      obtain ⟨t4, M4, ht4, e4⟩ :=
        wipeFieldsIrred_exec [xs] [List.replicate n true] rfl rfl iW1 L M3
      rw [exits1_app, entry_of_pos (by simp [Block.retarget_len, pushTrans1_len_pos])] at e4
      have hmB : ∀ (s : Fin 2) (b : Bool), (uSplitBodyStep s b).2.length ≤ 1 := by
        intro s b; fin_cases s <;> cases b <;> decide
      obtain ⟨t5, M5, ht5, e5⟩ :=
        pushTrans1_exec (by decide : 0 < 2) uSplitBodyStep hmB [] [] xs iB1.retarget L M4
      rw [show (⟨0, (by decide : 0 < 2)⟩ : Fin 2) = 0 from rfl, List.nil_append,
        foldl_uSplitBodyStep_eq, hp] at e5
      simp only [List.nil_append] at e5
      rw [hbody_eq] at e5
      have ht4_b : t4 ≤ 10 * S ^ 3 := by
        have : t4 ≤ 10 * S := by simp [fieldsCost] at ht4; dsimp only [S]; omega
        exact Nat.le_trans this (Nat.mul_le_mul_left 10 (Nat.le_trans hS2 hS3))
      have ht5_b : t5 ≤ 20 * S ^ 3 := by
        have h1 : xs.length + 1 ≤ S := by dsimp only [S]; omega
        have h2 : fieldsCost [xs] + (1 + 1) + 10 ≤ S := by
          simp [fieldsCost]; dsimp only [S]; omega
        have hm := Nat.mul_le_mul h1 h2
        rw [← Nat.pow_two] at hm
        rw [List.nil_append, Nat.mul_right_comm 10 (xs.length + 1) (1 + 1),
          show (10 : Nat) * (1 + 1) = 20 from rfl, Nat.mul_assoc 20] at ht5
        have hm2 : t5 ≤ 20 * S ^ 2 := Nat.le_trans ht5 (Nat.mul_le_mul_left 20 hm)
        exact Nat.le_trans hm2 (Nat.mul_le_mul_left 20 hS3)
      exact ⟨t1 + (t2 + (t3 + (t4 + t5))), M5, by omega,
        execComp e1 (execComp e2 (execComp e3 (execComp e4 e5)))⟩

attribute [irreducible] isWellFormedUnaryBlock

/-- Generalization of `SATUniversalSearch.runWheelAt_exec` at field `0` supporting arbitrary
left-stack context `L : List Symbol`. -/
theorem runWheel0_anyL_exec {p : Program} {inner : Block 1} (hw_pos : 0 < inner.len)
    (L : List Symbol) (U : Nat) (Rel : Nat → List Symbol → Prop) (Bnd : Nat)
    (hinner : ∀ (idx : Nat) {bI eI : _}, idx < U → Installed inner p bI eI →
      ∀ (w_st : Word) (R_in : List Symbol), w_st.length = U → Rel idx R_in →
        ∃ t_i R_out, t_i ≤ Bnd ∧ Rel (idx + 1) R_out ∧
          Executes (step p) (bI, L, none, w_st.map some ++ none :: R_in) t_i
            (eI 0, L, none, w_st.map some ++ none :: R_out))
    {base : Nat} {exits : Fin 1 → Nat} (h : Installed (runWheelAt 0 inner) p base exits)
    (R₀ : List Symbol) (hR₀ : Rel 0 R₀) :
    let stepCap := (3 * U + 4) + 1 + Bnd
    ∃ t R_f, t ≤ (U + 1) * stepCap ∧ Rel U R_f ∧
      Executes (step p) (base, L, none, encodeFields [List.replicate U true] ++ R₀)
        t (exits 0, L, none, encodeFields [List.replicate U true] ++ R_f) := by
  dsimp only
  set stepCap := (3 * U + 4) + 1 + Bnd
  unfold runWheelAt at h
  have hbd_pos : 0 < ((acrossFields2 0 unaryWheel).seq2
      (Block.nop.retarget (fun _ => (0 : Fin 2)))
      (inner.retarget (fun _ => 1))).len := by
    simp only [Block.seq2_len, Block.retarget_len]
    exact Nat.add_pos_right _ hw_pos
  obtain ⟨iAc, _, iIn⟩ := s2p (h.loop hbd_pos)
  have hac_pos : 0 < (acrossFields2 0 unaryWheel).len := by decide
  have hloop : ∀ (k j : Nat) (R_cur : List Symbol), j + k = U → Rel j R_cur →
      ∃ t R_f, t ≤ k * stepCap + (3 * U + 5) ∧ Rel U R_f ∧
        Executes (step p)
          (base, L, none, (List.replicate j false ++ List.replicate k true).map some ++ none :: R_cur)
          t (exits 0, L, none, (List.replicate U true).map some ++ none :: R_f) := by
    intro k
    induction k with
    | zero =>
        intro j R_cur hjk hRj
        have hj : j = U := by omega
        subst j
        have s0 := acrossFields2_exec ([] : List Word) iAc (L := L)
          (R := (List.replicate U false).map some ++ none :: R_cur)
          (R' := (List.replicate U true).map some ++ none :: R_cur)
          (t := 3 * U + 4) (ei := 0)
          (fun hiW => (unaryWheel_exec hiW U 0 (leftStack [] L) R_cur).1 rfl)
        simp only [List.length_nil] at s0
        rw [entry_of_pos hac_pos] at s0
        have he0 : exits2 (entry (Block.nop.retarget (fun _ => (0 : Fin 2)))
            (base + (acrossFields2 0 unaryWheel).len) (exits2 (exits 0) base))
            (entry (inner.retarget (fun _ => 1))
              (base + (acrossFields2 0 unaryWheel).len +
                (Block.nop.retarget (fun _ => (0 : Fin 2))).len) (exits2 (exits 0) base)) 0 =
            exits 0 := rfl
        rw [he0] at s0
        simp only [encodeFields_nil, List.nil_append, fieldsCost, Nat.mul_zero, Nat.zero_add] at s0
        exact ⟨3 * U + 5, R_cur, by omega, hRj,
          by simpa only [List.replicate_zero, List.append_nil] using s0⟩
    | succ k' ih =>
        intro j R_cur hjk hRj
        set w_in := List.replicate j false ++ List.replicate (k' + 1) true
        set w_nx := List.replicate (j + 1) false ++ List.replicate k' true
        have s1 := acrossFields2_exec ([] : List Word) iAc (L := L)
          (R := w_in.map some ++ none :: R_cur)
          (R' := w_nx.map some ++ none :: R_cur)
          (t := 2 * j + 5) (ei := 1)
          (fun hiW => (unaryWheel_exec hiW j (k' + 1) (leftStack [] L) R_cur).2 k' rfl)
        simp only [List.length_nil] at s1
        rw [entry_of_pos hac_pos, exits2_one,
          entry_of_pos (by simp [Block.retarget_len, hw_pos])] at s1
        have hnop_len : (Block.nop.retarget (fun _ => (0 : Fin 2))).len = 0 := rfl
        simp only [encodeFields_nil, List.nil_append, fieldsCost, Nat.mul_zero, Nat.zero_add,
          hnop_len, Nat.add_zero] at s1
        obtain ⟨ti, R_nx, hti, hRnx, s2⟩ :=
          hinner j (by omega) iIn.retarget w_nx R_cur (by simp [w_nx]; omega) hRj
        dsimp only [exits2_one] at s2
        rw [hnop_len, Nat.add_zero] at s2
        obtain ⟨t_rem, R_f, ht_rem, hRf, s_rem⟩ := ih (j + 1) R_nx (by omega) hRnx
        have hstep : (2 * j + 5 + 1) + ti ≤ stepCap := by
          dsimp only [stepCap]; omega
        refine ⟨((2 * j + 5 + 1) + ti) + t_rem, R_f, ?_,
          hRf, execComp (execComp s1 s2) s_rem⟩
        calc ((2 * j + 5 + 1) + ti) + t_rem
            ≤ stepCap + (k' * stepCap + (3 * U + 5)) := Nat.add_le_add hstep ht_rem
          _ = (k' + 1) * stepCap + (3 * U + 5) := by
              rw [← Nat.add_assoc, Nat.add_comm stepCap (k' * stepCap), ← Nat.succ_mul]
  obtain ⟨t, R_f, ht, hRf, hex⟩ := hloop U 0 R₀ (by omega) hR₀
  refine ⟨t, R_f, ?_, hRf, by simpa only [List.replicate_zero, List.nil_append, encodeFields_cons,
    encodeFields_nil, List.append_nil, List.cons_append, List.append_assoc] using hex⟩
  have h0 : 3 * U + 5 ≤ stepCap := by dsimp only [stepCap]; omega
  calc t ≤ U * stepCap + stepCap := by omega
    _ = (U + 1) * stepCap := (Nat.succ_mul U stepCap).symm

/-- Encoded RPN token word used by the unary-to-binary lexer: `0 ↦ []` (falsum),
`1 ↦ [false, false]` (negation), `2 ↦ [false, true]` (conjunction),
`i + 3 ↦ true :: natToBits i` (variable `i` directly in binary). -/
def tokWord : Nat → Word
  | 0 => []
  | 1 => [false, false]
  | 2 => [false, true]
  | i + 3 => true :: natToBits i

/-- Each encoded RPN token occupies at most `3` times the unary token encoding length. -/
theorem encField_tokWord_length_le : ∀ (tok : Nat),
    (encField (tokWord tok)).length ≤ 3 * (SATCertificate.encodeToken tok).length
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | i + 3 => by
      have hn : (natToBits i).length ≤ i + 1 :=
        Nat.le_trans (natToBits_length_le i) (Nat.succ_le_succ (Nat.log2_le_self i))
      simp [tokWord, SATCertificate.encodeToken, SATCertificate.unary, encField_length]
      omega

private structure UState where
  rem : Word
  mode : Fin 5
  acc : Nat
  revToks : Word

private def uModeWord : Fin 5 → Word
  | ⟨0, _⟩ => []
  | ⟨1, _⟩ => [false]
  | ⟨2, _⟩ => [true]
  | ⟨3, _⟩ => [false, false]
  | ⟨4, _⟩ => [false, true]

private def uLexStep (st : UState) : UState :=
  match st.mode with
  | ⟨0, _⟩ =>
      match st.rem with
      | [] => st
      | false :: r => ⟨r, 1, st.acc, st.revToks⟩
      | true :: r => ⟨r, 2, st.acc, st.revToks⟩
  | ⟨1, _⟩ =>
      match st.rem with
      | [] => st
      | false :: r => ⟨r, 0, st.acc, encField (tokWord 0) ++ st.revToks⟩
      | true :: r => ⟨r, 0, st.acc, encField (tokWord 1) ++ st.revToks⟩
  | ⟨2, _⟩ =>
      match st.rem with
      | [] => st
      | false :: r => ⟨r, 0, st.acc, encField (tokWord 2) ++ st.revToks⟩
      | true :: r => ⟨r, 3, st.acc, st.revToks⟩
  | ⟨3, _⟩ =>
      match st.rem with
      | true :: r => ⟨r, 4, 0, st.revToks⟩
      | _ => st
  | ⟨4, _⟩ =>
      match st.rem with
      | [] => st
      | false :: r => ⟨r, 0, 0, encField (tokWord (st.acc + 3)) ++ st.revToks⟩
      | true :: r => ⟨r, 4, st.acc + 1, st.revToks⟩
  | ⟨_ + 5, hlt⟩ => nomatch hlt

/-- Canonical binary representation of `2 * n + 1` prepends `true` to `natToBits n`. -/
theorem natToBits_succ_double (n : Nat) : natToBits (2 * n + 1) = true :: natToBits n := by
  have hcan : isCanonicalBits (true :: natToBits n) = true := by
    have hc := isCanonicalBits_natToBits n
    cases h : natToBits n with
    | nil => rfl
    | cons c t => simpa [h, isCanonicalBits] using hc
  have hval : bitsToNat (true :: natToBits n) = 2 * n + 1 := by
    simp [bitsToNat, bitsToNat_natToBits]; omega
  rw [← hval]
  exact natToBits_bitsToNat hcan

/-- Canonical binary representation of `2 * n` prepends `false` whenever `n ≠ 0`. -/
theorem natToBits_double (n : Nat) :
    natToBits (2 * n) = if n = 0 then [] else false :: natToBits n := by
  cases n with
  | zero => simp
  | succ m =>
      have hne : natToBits (m + 1) ≠ [] := by
        intro h0
        have := congrArg bitsToNat h0
        simp [bitsToNat] at this
      have hcan : isCanonicalBits (false :: natToBits (m + 1)) = true := by
        have hc := isCanonicalBits_natToBits (m + 1)
        cases h : natToBits (m + 1) with
        | nil => exact absurd h hne
        | cons c t => simpa [h, isCanonicalBits] using hc
      have hval : bitsToNat (false :: natToBits (m + 1)) = 2 * (m + 1) := by
        simp [bitsToNat, bitsToNat_natToBits]
      simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte]
      rw [← hval]
      exact natToBits_bitsToNat hcan

private theorem encField_nil : encField [] = [false] := rfl
private theorem encField_cons_false (w : Word) : encField (false :: w) = [true, false] ++ encField w := rfl
/-- Self-delimiting `encField` recurrence for a leading `true` bit. -/
theorem encField_cons_true (w : Word) : encField (true :: w) = [true, true] ++ encField w := rfl

/-- Concatenating encoded tokens equals `encodeBody` for every unary-indexed formula `f`. -/
theorem flatMap_bodyTokens {n : Nat} (f : FiniteSearch.Formula n) :
    (SATCertificate.bodyTokens f).flatMap SATCertificate.encodeToken = SATCertificate.encodeBody f := by
  induction f with
  | falsum => rfl
  | neg g ih => simpa [SATCertificate.bodyTokens, SATCertificate.encodeToken, SATCertificate.encodeBody] using ih
  | conj g₁ g₂ ih₁ ih₂ =>
      simp [SATCertificate.bodyTokens, SATCertificate.encodeToken, SATCertificate.encodeBody,
        List.flatMap_append, ih₁, ih₂]
  | var i => simp [SATCertificate.bodyTokens, SATCertificate.encodeToken, SATCertificate.encodeBody]

/-- Packed length of `ts.map tokWord` is at most `3` times the unary token stream length. -/
theorem packFields_tokWord_length_le (ts : List Nat) :
    (packFields (ts.map tokWord)).length ≤ 3 * (ts.flatMap SATCertificate.encodeToken).length := by
  induction ts with
  | nil => simp [packFields_nil]
  | cons t ts ih =>
      simp only [List.map_cons, packFields_cons, List.flatMap_cons, List.length_append]
      have ht := encField_tokWord_length_le t
      omega

private theorem iterate_add {α : Type} (f : α → α) (a b : Nat) (x : α) :
    Nat.iterate f (a + b) x = Nat.iterate f a (Nat.iterate f b x) := by
  induction a generalizing x with
  | zero => simp
  | succ a ih => simp [Nat.succ_add, Function.iterate_succ_apply', ih]

private def ULexInv (B : Nat) (st : UState) : Prop :=
  st.rem.length ≤ B ∧ st.acc ≤ B ∧ st.revToks.length ≤ 3 * B ∧
    (st.mode ≠ 4 → st.acc = 0) ∧ (st.mode = 3 → ∃ r, st.rem = true :: r)

private theorem uLexStep_unary_iter (k cur : Nat) (suf acc : Word) (B : Nat)
    (hB_rem : k + 1 + suf.length ≤ B) (hB_acc : cur + k ≤ B)
    (hB_tok : (encField (tokWord (cur + k + 3))).length + acc.length ≤ 3 * B) :
    Nat.iterate uLexStep (k + 1) ⟨List.replicate k true ++ false :: suf, 4, cur, acc⟩ =
      ⟨suf, 0, 0, encField (tokWord (cur + k + 3)) ++ acc⟩ ∧
    ∀ t ≤ k + 1, ULexInv B (Nat.iterate uLexStep t ⟨List.replicate k true ++ false :: suf, 4, cur, acc⟩) := by
  induction k generalizing cur with
  | zero =>
      refine ⟨rfl, fun t ht => ?_⟩
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ht with rfl | rfl
      · change ULexInv B ⟨false :: suf, 4, cur, acc⟩; dsimp only [ULexInv]
        refine ⟨by simp; omega, by omega, by omega, fun h => absurd rfl h, fun h => by cases h⟩
      · change ULexInv B ⟨suf, 0, 0, encField (tokWord (cur + 3)) ++ acc⟩; dsimp only [ULexInv]
        refine ⟨by omega, by omega, ?_, fun _ => rfl, fun h => by cases h⟩
        simp only [List.length_append, Nat.add_zero] at hB_tok ⊢; omega
  | succ k' ih =>
      have h1 : uLexStep ⟨List.replicate (k' + 1) true ++ false :: suf, 4, cur, acc⟩ =
          ⟨List.replicate k' true ++ false :: suf, 4, cur + 1, acc⟩ := rfl
      have hih := ih (cur + 1) (by omega) (by omega)
        (by rwa [show cur + 1 + k' + 3 = cur + (k' + 1) + 3 by omega])
      refine ⟨?_, fun t ht => ?_⟩
      · rw [Function.iterate_succ_apply, h1, hih.1, show cur + 1 + k' + 3 = cur + (k' + 1) + 3 by omega]
      · cases t with
        | zero =>
            change ULexInv B ⟨List.replicate (k' + 1) true ++ false :: suf, 4, cur, acc⟩
            dsimp only [ULexInv]
            refine ⟨by simp; omega, by omega, by omega, fun h => absurd rfl h, fun h => by cases h⟩
        | succ t' =>
            rw [Function.iterate_succ_apply, h1]
            exact hih.2 t' (by omega)

private theorem uLexStep_encodeBody {n : Nat} (f : FiniteSearch.Formula n) :
    ∀ (suf acc : Word) (B : Nat),
      (SATCertificate.encodeBody f ++ suf).length ≤ B →
      3 * (SATCertificate.encodeBody f).length + acc.length ≤ 3 * B →
      Nat.iterate uLexStep (SATCertificate.encodeBody f).length
          ⟨SATCertificate.encodeBody f ++ suf, 0, 0, acc⟩ =
        ⟨suf, 0, 0, packFields ((SATCertificate.bodyTokens f).reverse.map tokWord) ++ acc⟩ ∧
      ∀ t ≤ (SATCertificate.encodeBody f).length,
        ULexInv B (Nat.iterate uLexStep t ⟨SATCertificate.encodeBody f ++ suf, 0, 0, acc⟩) := by
  induction f with
  | falsum =>
      intro suf acc B hrem htok
      simp only [SATCertificate.encodeBody, SATCertificate.bodyTokens, List.reverse_singleton,
        List.map_singleton, packFields_cons, packFields_nil, List.append_nil, List.length_cons,
        List.length_nil] at hrem htok ⊢
      refine ⟨rfl, fun t ht => ?_⟩
      rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2) with rfl | rfl | rfl
      · change ULexInv B ⟨false :: false :: suf, 0, 0, acc⟩; dsimp only [ULexInv]
        exact ⟨by simp at hrem ⊢; omega, by omega, by omega, fun _ => rfl, fun h => by cases h⟩
      · change ULexInv B ⟨false :: suf, 1, 0, acc⟩; dsimp only [ULexInv]
        exact ⟨by simp at hrem ⊢; omega, by omega, by omega, fun _ => rfl, fun h => by cases h⟩
      · change ULexInv B ⟨suf, 0, 0, encField (tokWord 0) ++ acc⟩; dsimp only [ULexInv]
        refine ⟨by simp at hrem ⊢; omega, by omega, ?_, fun _ => rfl, fun h => by cases h⟩
        have ht0 : (encField (tokWord 0)).length ≤ 6 := by decide
        simp only [List.length_append]; omega
  | neg g ih =>
      intro suf acc B hrem htok
      have hlen : (SATCertificate.encodeBody (.neg g)).length =
          (SATCertificate.encodeBody g).length + 2 := by
        simp [SATCertificate.encodeBody]
      have hstep2 : Nat.iterate uLexStep 2 ⟨SATCertificate.encodeBody (.neg g) ++ suf, 0, 0, acc⟩ =
          ⟨SATCertificate.encodeBody g ++ suf, 0, 0, encField (tokWord 1) ++ acc⟩ := rfl
      have htok1 : (encField (tokWord 1)).length = 5 := by decide
      have ihg := ih suf (encField (tokWord 1) ++ acc) B
        (by simp [SATCertificate.encodeBody] at hrem; simp; omega)
        (by simp [SATCertificate.encodeBody] at htok; simp [htok1]; omega)
      refine ⟨?_, fun t ht => ?_⟩
      · rw [hlen, iterate_add, hstep2, ihg.1]
        simp [SATCertificate.bodyTokens, packFields_append, packFields_cons, packFields_nil,
          List.append_assoc]
      · by_cases ht2 : t ≤ 2
        · rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2) with rfl | rfl | rfl
          · change ULexInv B ⟨SATCertificate.encodeBody (.neg g) ++ suf, 0, 0, acc⟩
            dsimp only [ULexInv]
            exact ⟨by simpa using hrem, by omega, by omega, fun _ => rfl, fun h => by cases h⟩
          · rw [show SATCertificate.encodeBody (.neg g) ++ suf =
                false :: true :: (SATCertificate.encodeBody g ++ suf) from rfl]
            change ULexInv B ⟨true :: (SATCertificate.encodeBody g ++ suf), 1, 0, acc⟩
            dsimp only [ULexInv]
            refine ⟨?_, by omega, by omega, fun _ => rfl, fun h => by cases h⟩
            simp [SATCertificate.encodeBody] at hrem ⊢; omega
          · rw [hstep2]; exact ihg.2 0 (Nat.zero_le _)
        · rw [show t = (t - 2) + 2 by omega, iterate_add, hstep2]
          exact ihg.2 (t - 2) (by rw [hlen] at ht; omega)
  | conj g₁ g₂ ih₁ ih₂ =>
      intro suf acc B hrem htok
      have hlen : (SATCertificate.encodeBody (.conj g₁ g₂)).length =
          (SATCertificate.encodeBody g₂).length + ((SATCertificate.encodeBody g₁).length + 2) := by
        simp [SATCertificate.encodeBody]; omega
      have hstep2 : Nat.iterate uLexStep 2 ⟨SATCertificate.encodeBody (.conj g₁ g₂) ++ suf, 0, 0, acc⟩ =
          ⟨SATCertificate.encodeBody g₁ ++ SATCertificate.encodeBody g₂ ++ suf, 0, 0,
            encField (tokWord 2) ++ acc⟩ := by
        simp [SATCertificate.encodeBody, List.append_assoc]; rfl
      have htok2 : (encField (tokWord 2)).length = 5 := by decide
      have ih1 := ih₁ (SATCertificate.encodeBody g₂ ++ suf) (encField (tokWord 2) ++ acc) B
        (by simp [SATCertificate.encodeBody, List.append_assoc] at hrem ⊢; omega)
        (by simp [SATCertificate.encodeBody] at htok; simp [htok2]; omega)
      have hlen_p1 : (packFields ((SATCertificate.bodyTokens g₁).reverse.map tokWord)).length ≤
          3 * (SATCertificate.encodeBody g₁).length := by
        have h := packFields_tokWord_length_le (SATCertificate.bodyTokens g₁).reverse
        have hflat : ((SATCertificate.bodyTokens g₁).reverse.flatMap SATCertificate.encodeToken).length =
            (SATCertificate.encodeBody g₁).length := by
          rw [← flatMap_bodyTokens g₁]
          induction SATCertificate.bodyTokens g₁ with
          | nil => rfl
          | cons x xs ihx => simp [List.reverse_cons, List.flatMap_append, ihx]; omega
        simpa [hflat] using h
      have ih2 := ih₂ suf (packFields ((SATCertificate.bodyTokens g₁).reverse.map tokWord) ++
          encField (tokWord 2) ++ acc) B
        (by simp [SATCertificate.encodeBody, List.append_assoc] at hrem ⊢; omega)
        (by simp [SATCertificate.encodeBody] at htok
            simp only [List.length_append, htok2, List.append_assoc] at htok ⊢; omega)
      refine ⟨?_, fun t ht => ?_⟩
      · rw [hlen, iterate_add, iterate_add, hstep2, show SATCertificate.encodeBody g₁ ++
          SATCertificate.encodeBody g₂ ++ suf =
          SATCertificate.encodeBody g₁ ++ (SATCertificate.encodeBody g₂ ++ suf) by
            simp [List.append_assoc], ih1.1]
        simpa [List.append_assoc, SATCertificate.bodyTokens, packFields_append, packFields_cons,
          packFields_nil] using ih2.1
      · by_cases ht2 : t ≤ 2
        · rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2) with rfl | rfl | rfl
          · change ULexInv B ⟨SATCertificate.encodeBody (.conj g₁ g₂) ++ suf, 0, 0, acc⟩
            dsimp only [ULexInv]
            exact ⟨by simpa using hrem, by omega, by omega, fun _ => rfl, fun h => by cases h⟩
          · rw [show SATCertificate.encodeBody (.conj g₁ g₂) ++ suf =
                true :: false :: (SATCertificate.encodeBody g₁ ++ SATCertificate.encodeBody g₂ ++ suf) by
                  simp [SATCertificate.encodeBody, List.append_assoc]]
            change ULexInv B ⟨false :: (SATCertificate.encodeBody g₁ ++ SATCertificate.encodeBody g₂ ++ suf),
              2, 0, acc⟩
            dsimp only [ULexInv]
            refine ⟨?_, by omega, by omega, fun _ => rfl, fun h => by cases h⟩
            simp [SATCertificate.encodeBody] at hrem ⊢; omega
          · rw [hstep2]
            simpa [List.append_assoc] using ih1.2 0 (Nat.zero_le _)
        · by_cases htg1 : t ≤ (SATCertificate.encodeBody g₁).length + 2
          · rw [show t = (t - 2) + 2 by omega, iterate_add, hstep2,
              show SATCertificate.encodeBody g₁ ++ SATCertificate.encodeBody g₂ ++ suf =
                SATCertificate.encodeBody g₁ ++ (SATCertificate.encodeBody g₂ ++ suf) by
                  simp [List.append_assoc]]
            exact ih1.2 (t - 2) (by omega)
          · rw [show t = (t - ((SATCertificate.encodeBody g₁).length + 2)) +
                ((SATCertificate.encodeBody g₁).length + 2) by omega,
              iterate_add, iterate_add, hstep2,
              show SATCertificate.encodeBody g₁ ++ SATCertificate.encodeBody g₂ ++ suf =
                SATCertificate.encodeBody g₁ ++ (SATCertificate.encodeBody g₂ ++ suf) by
                  simp [List.append_assoc], ih1.1]
            simpa [List.append_assoc] using
              ih2.2 (t - ((SATCertificate.encodeBody g₁).length + 2)) (by rw [hlen] at ht; omega)
  | var i =>
      intro suf acc B hrem htok
      have hlen : (SATCertificate.encodeBody (.var i)).length = i.val + 4 := by
        simp [SATCertificate.encodeBody, SATCertificate.unary]
      have hbody : SATCertificate.encodeBody (.var i) ++ suf =
          [true, true, true] ++ (List.replicate i.val true ++ false :: suf) := by
        simp [SATCertificate.encodeBody, SATCertificate.unary, List.append_assoc]
      have hstep3 : Nat.iterate uLexStep 3 ⟨SATCertificate.encodeBody (.var i) ++ suf, 0, 0, acc⟩ =
          ⟨List.replicate i.val true ++ false :: suf, 4, 0, acc⟩ := by
        rw [hbody]; rfl
      have htok_i := encField_tokWord_length_le (i.val + 3)
      have htok_e3 : (SATCertificate.encodeToken (i.val + 3)).length = i.val + 4 := by
        simp [SATCertificate.encodeToken, SATCertificate.unary]
      have hu := uLexStep_unary_iter i.val 0 suf acc B
        (by simp [hlen] at hrem; omega) (by simp [hlen] at hrem; omega)
        (by rw [htok_e3] at htok_i; rw [hlen] at htok; simp only [Nat.zero_add]; omega)
      refine ⟨?_, fun t ht => ?_⟩
      · rw [hlen, show i.val + 4 = (i.val + 1) + 3 by omega, iterate_add, hstep3]
        simpa [SATCertificate.bodyTokens, packFields_cons, packFields_nil, Nat.zero_add] using hu.1
      · by_cases ht3 : t ≤ 3
        · rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3) with rfl | rfl | rfl | rfl
          · change ULexInv B ⟨SATCertificate.encodeBody (.var i) ++ suf, 0, 0, acc⟩
            dsimp only [ULexInv]
            exact ⟨by simpa using hrem, by omega, by omega, fun _ => rfl, fun h => by cases h⟩
          · rw [hbody]
            change ULexInv B ⟨true :: true :: (List.replicate i.val true ++ false :: suf), 2, 0, acc⟩
            dsimp only [ULexInv]
            refine ⟨?_, by omega, by omega, fun _ => rfl, fun h => by cases h⟩
            simp [SATCertificate.encodeBody, SATCertificate.unary] at hrem ⊢; omega
          · rw [hbody]
            change ULexInv B ⟨true :: (List.replicate i.val true ++ false :: suf), 3, 0, acc⟩
            dsimp only [ULexInv]
            refine ⟨?_, by omega, by omega, fun _ => rfl, fun _ => ?_⟩
            · simp [SATCertificate.encodeBody, SATCertificate.unary] at hrem ⊢; omega
            · exact ⟨List.replicate i.val true ++ false :: suf, rfl⟩
          · rw [hbody]
            change ULexInv B ⟨List.replicate i.val true ++ false :: suf, 4, 0, acc⟩
            dsimp only [ULexInv]
            refine ⟨?_, by omega, by omega, fun h => absurd rfl h, fun h => by cases h⟩
            simp [SATCertificate.encodeBody, SATCertificate.unary] at hrem ⊢; omega
        · rw [show t = (t - 3) + 3 by omega, iterate_add, hstep3]
          exact hu.2 (t - 3) (by rw [hlen] at ht; omega)

/-- Sub-block updating the lexer mode to `newMode` while preserving `r`, `accBits`, and `revToks`. -/
private def uLexSetModeArm (k_pre : Nat) (newMode : Word) : Block 1 :=
  (pushFieldIrred (k_pre + 1)).seq
    ((appendConstIrred (k_pre + 1) newMode).seq
      ((copyFieldEnd 5 (k_pre - 4)).seq
        ((copyFieldEnd 7 (k_pre - 5)).seq
          (pack4FromEndBlock k_pre))))

private theorem uLexSetModeArm_len_pos (k_pre : Nat) (newMode : Word) :
    0 < (uLexSetModeArm k_pre newMode).len := by
  simp [uLexSetModeArm, pushFieldIrred_len_pos]

private theorem uLexSetModeArm_exec {p : Program} (S k_pre : Nat) (hk : 8 ≤ k_pre)
    (newMode : Word) (hm_le : newMode.length ≤ 2)
    (pre5 : List Word) (hpre5 : pre5.length = 5) (accBits p3 revToks : Word)
    (midB : List Word) (hmidB : midB.length = k_pre - 8) (r : Word)
    (hfc : fieldsCost (pre5 ++ accBits :: p3 :: revToks :: midB ++ [r]) + 10 ≤ S)
    {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (uLexSetModeArm k_pre newMode) p base exits) (L : List Symbol) (M : Nat) :
    let ws := pre5 ++ accBits :: p3 :: revToks :: midB ++ [r]
    ∃ t M', t ≤ 1000000 * S ^ 3 ∧
      Executes (step p) (base, L, none, encodeFields ws ++ blanks M)
        t (exits 0, L, none, encodeFields [packFields [r, newMode, accBits, revToks]] ++ blanks M') := by
  dsimp only
  set ws := pre5 ++ accBits :: p3 :: revToks :: midB ++ [r]
  set preK := pre5 ++ accBits :: p3 :: revToks :: midB
  have hpreK : preK.length = k_pre := by simp [preK, hpre5, hmidB]; omega
  have hws_len : ws.length = k_pre + 1 := by
    rw [show ws = preK ++ [r] from rfl, List.length_append, hpreK]; rfl
  have hS1 : 1 ≤ S := by omega
  have hS2 : S ≤ S ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) S
  have hS3 : S ^ 2 ≤ S ^ 3 := Nat.pow_le_pow_right hS1 (by decide)
  have hws_le : fieldsCost ws ≤ S := by omega
  have hacc_le : accBits.length + 12 ≤ S := by
    have h := hfc
    rw [show ws = pre5 ++ [accBits] ++ (p3 :: revToks :: midB ++ [r]) by
      simp [ws, List.append_assoc], fc_app, fc_app] at h
    simp [fieldsCost] at h; omega
  have hrev_le : revToks.length + 12 ≤ S := by
    have h := hfc
    rw [show ws = (pre5 ++ [accBits, p3]) ++ [revToks] ++ (midB ++ [r]) by
      simp [ws, List.append_assoc], fc_app, fc_app] at h
    simp [fieldsCost] at h; omega
  have hr_le : r.length + 12 ≤ S := by
    rw [show ws = preK ++ [r] from rfl, fc_app] at hfc
    simp [fieldsCost] at hfc; omega
  unfold uLexSetModeArm at h
  have i1 := sl h; have i2 := sl h.seq_right; have i3 := sl h.seq_right.seq_right
  have i4 := sl h.seq_right.seq_right.seq_right; have i5 := h.seq_right.seq_right.seq_right.seq_right
  obtain ⟨t1, M1, ht1, e1⟩ := pushFieldIrred_exec ws hws_len i1 L M
  rw [exits1_app, entry_seq, entry_of_pos (appendConstIrred_len_pos (k_pre + 1) newMode)] at e1
  obtain ⟨t2, M2, ht2, e2⟩ := appendConstIrred_exec ws [] newMode hws_len i2 L M1
  rw [exits1_app, entry_seq, entry_of_pos (copyFieldEnd_len_pos 5 (k_pre - 4))] at e2
  have hmid3 : ([p3, revToks] ++ midB ++ [r, newMode]).length = k_pre - 4 := by
    simp [hmidB]; omega
  obtain ⟨t3, M3, ht3, e3⟩ := copyFieldEnd_exec pre5 accBits ([p3, revToks] ++ midB ++ [r, newMode])
    (by rw [hpre5, hmid3]; exact i3) L M2
  rw [exits1_app, entry_seq, entry_of_pos (copyFieldEnd_len_pos 7 (k_pre - 5))] at e3
  have hpre7 : (pre5 ++ [accBits, p3]).length = 7 := by simp [hpre5]
  have hmid4 : (midB ++ [r, newMode, accBits]).length = k_pre - 5 := by simp [hmidB]; omega
  obtain ⟨t4, M4, ht4, e4⟩ := copyFieldEnd_exec (pre5 ++ [accBits, p3]) revToks
    (midB ++ [r, newMode, accBits]) (by rw [hpre7, hmid4]; exact i4) L M3
  rw [exits1_app, entry_of_pos (pack4FromEndBlock_len_pos k_pre)] at e4
  obtain ⟨t5, M5, ht5, e5⟩ := pack4FromEndBlock_exec preK r newMode accBits revToks
    (by rw [hpreK]; exact i5) L M4
  have he2e : ws ++ [[] ++ newMode] = pre5 ++ accBits :: ([p3, revToks] ++ midB ++ [r, newMode]) := by
    simp [ws, List.append_assoc]
  have he3e : pre5 ++ accBits :: ([p3, revToks] ++ midB ++ [r, newMode]) ++ [accBits] =
      (pre5 ++ [accBits, p3]) ++ revToks :: (midB ++ [r, newMode, accBits]) := by
    simp [List.append_assoc]
  have he4e : (pre5 ++ [accBits, p3]) ++ revToks :: (midB ++ [r, newMode, accBits]) ++ [revToks] =
      preK ++ [r, newMode, accBits, revToks] := by
    simp [preK, List.append_assoc]
  rw [he2e] at e2; rw [he3e] at e3; rw [he4e] at e4
  have ht1_b : t1 ≤ 2 * S + 2 := by clear * - ht1 hws_le; omega
  have ht2_b : t2 ≤ 2 * S + 20 := by
    simp only [List.length_nil, Nat.mul_zero, Nat.add_zero] at ht2; clear * - ht2 hws_le hm_le; omega
  have ht3_b : t3 ≤ 4 * S + 80 * S ^ 2 := by
    have hpre_le : fieldsCost pre5 ≤ S := by
      have h := hfc; rw [show ws = pre5 ++ accBits :: p3 :: revToks :: midB ++ [r] from rfl] at h
      simp only [List.append_assoc] at h; rw [fc_app] at h; omega
    have hmid_le : fieldsCost pre5 + accBits.length +
        fieldsCost ([p3, revToks] ++ midB ++ [r, newMode]) + 10 ≤ 2 * S := by
      have h1 : fieldsCost (pre5 ++ accBits :: ([p3, revToks] ++ midB ++ [r])) =
          fieldsCost pre5 + accBits.length + 2 + fieldsCost ([p3, revToks] ++ midB ++ [r]) := by
        rw [fc_app]; simp [fieldsCost]; omega
      have h2 : fieldsCost ([p3, revToks] ++ midB ++ [r, newMode]) =
          fieldsCost ([p3, revToks] ++ midB ++ [r]) + (newMode.length + 2) := by
        rw [show [p3, revToks] ++ midB ++ [r, newMode] =
          ([p3, revToks] ++ midB ++ [r]) ++ [newMode] by simp [List.append_assoc], fc_app]
        simp [fieldsCost]
      have h3 : pre5 ++ accBits :: ([p3, revToks] ++ midB ++ [r]) = ws := by
        simp [ws, List.append_assoc]
      rw [h3] at h1; clear * - h1 h2 hfc hm_le hS1; omega
    have h := scale_add_sq_le ht3 hpre_le hmid_le
    rwa [show 20 * (2 * S) ^ 2 = 80 * S ^ 2 by rw [Nat.mul_pow, ← Nat.mul_assoc]] at h
  have ht4_b : t4 ≤ 8 * S + 180 * S ^ 2 := by
    have hpre_le : fieldsCost (pre5 ++ [accBits, p3]) ≤ 2 * S := by
      have h := hfc
      rw [show ws = (pre5 ++ [accBits, p3]) ++ revToks :: (midB ++ [r]) by
        simp [ws, List.append_assoc], fc_app] at h; omega
    have hmid_le : fieldsCost (pre5 ++ [accBits, p3]) + revToks.length +
        fieldsCost (midB ++ [r, newMode, accBits]) + 10 ≤ 3 * S := by
      have h1 : fieldsCost ws = fieldsCost (pre5 ++ [accBits, p3]) + revToks.length + 2 +
          fieldsCost (midB ++ [r]) := by
        rw [show ws = (pre5 ++ [accBits, p3]) ++ revToks :: (midB ++ [r]) by
          simp [ws, List.append_assoc], fc_app]; simp [fieldsCost]; omega
      have h2 : fieldsCost (midB ++ [r, newMode, accBits]) =
          fieldsCost (midB ++ [r]) + (newMode.length + 2) + (accBits.length + 2) := by
        rw [show midB ++ [r, newMode, accBits] = (midB ++ [r]) ++ [newMode, accBits] by
          simp [List.append_assoc], fc_app]; simp [fieldsCost]; omega
      clear * - h1 h2 hfc hacc_le hm_le hS1; omega
    have h := scale_add_sq_le ht4 hpre_le hmid_le
    rw [show 20 * (3 * S) ^ 2 = 180 * S ^ 2 by rw [Nat.mul_pow, ← Nat.mul_assoc]] at h
    clear * - h; omega
  have ht5_b : t5 ≤ 625000 * S ^ 3 := by
    have hpK_le : fieldsCost preK ≤ S := by
      rw [show ws = preK ++ [r] from rfl, fc_app] at hfc; omega
    have h5 : fieldsCost preK + fieldsCost [r, newMode, accBits, revToks] + 10 ≤ 5 * S := by
      simp [fieldsCost]; clear * - hpK_le hr_le hm_le hacc_le hrev_le hS1; omega
    exact (show 5000 * (5 * S) ^ 3 = 625000 * S ^ 3 by rw [Nat.mul_pow, ← Nat.mul_assoc]) ▸
      mul_pow_le ht5 h5
  exact ⟨t1 + (t2 + (t3 + (t4 + t5))), M5,
    by clear * - hS1 hS2 hS3 ht1_b ht2_b ht3_b ht4_b ht5_b; omega,
    execComp e1 (execComp e2 (execComp e3 (execComp e4 e5)))⟩

attribute [irreducible] uLexSetModeArm

/-- Sub-block emitting constant token `encField tokW ++ revToks` and resetting mode to `[]`. -/
private def uLexEmitConstArm (tokW : Word) : Block 1 :=
  (pushFieldIrred 11).seq
    ((copyFieldEnd 5 6).seq
      ((pushFieldIrred 13).seq
        ((appendConstIrred 13 (encField tokW)).seq
          ((mapScanIrred 7 5 (fun b => [b])).seq
            (pack4FromEndBlock 10)))))

private theorem uLexEmitConstArm_len_pos (tokW : Word) : 0 < (uLexEmitConstArm tokW).len := by
  simp [uLexEmitConstArm, pushFieldIrred_len_pos]

private theorem uLexEmitConstArm_exec {p : Program} (S : Nat) (tokW : Word) (htok : tokW.length ≤ 2)
    (pre5 : List Word) (hpre5 : pre5.length = 5) (accBits p3 revToks f8 f9 r : Word)
    (hfc : fieldsCost (pre5 ++ [accBits, p3, revToks, f8, f9, r]) + 10 ≤ S)
    {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (uLexEmitConstArm tokW) p base exits) (L : List Symbol) (M : Nat) :
    let ws := pre5 ++ [accBits, p3, revToks, f8, f9, r]
    ∃ t M', t ≤ 1500000 * S ^ 3 ∧
      Executes (step p) (base, L, none, encodeFields ws ++ blanks M)
        t (exits 0, L, none,
          encodeFields [packFields [r, [], accBits, encField tokW ++ revToks]] ++ blanks M') := by
  dsimp only
  set ws := pre5 ++ [accBits, p3, revToks, f8, f9, r]
  set pre10 := pre5 ++ [accBits, p3, revToks, f8, f9]
  have hpre10 : pre10.length = 10 := by simp [pre10, hpre5]
  have hws_len : ws.length = 11 := by simp [ws, hpre5]
  have hS1 : 1 ≤ S := by omega
  have hS2 : S ≤ S ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) S
  have hS3 : S ^ 2 ≤ S ^ 3 := Nat.pow_le_pow_right hS1 (by decide)
  have hws_le : fieldsCost ws ≤ S := by omega
  have he_len : (encField tokW).length ≤ 5 := by rw [encField_length]; omega
  have hacc_le : accBits.length + 12 ≤ S := by
    have h := hfc; rw [show ws = pre5 ++ [accBits] ++ [p3, revToks, f8, f9, r] by
      simp [ws, List.append_assoc], fc_app, fc_app] at h; simp [fieldsCost] at h; omega
  have hrev_le : revToks.length + 12 ≤ S := by
    have h := hfc; rw [show ws = (pre5 ++ [accBits, p3]) ++ [revToks] ++ [f8, f9, r] by
      simp [ws, List.append_assoc], fc_app, fc_app] at h; simp [fieldsCost] at h; omega
  have hr_le : r.length + 12 ≤ S := by
    rw [show ws = pre10 ++ [r] by simp [ws, pre10, List.append_assoc], fc_app] at hfc
    simp [fieldsCost] at hfc; omega
  unfold uLexEmitConstArm at h
  have i1 := sl h; have i2 := sl h.seq_right; have i3 := sl h.seq_right.seq_right
  have i4 := sl h.seq_right.seq_right.seq_right; have i5 := sl h.seq_right.seq_right.seq_right.seq_right
  have i6 := h.seq_right.seq_right.seq_right.seq_right.seq_right
  obtain ⟨t1, M1, ht1, e1⟩ := pushFieldIrred_exec ws hws_len i1 L M
  rw [exits1_app, entry_seq, entry_of_pos (copyFieldEnd_len_pos 5 6)] at e1
  obtain ⟨t2, M2, ht2, e2⟩ := copyFieldEnd_exec pre5 accBits [p3, revToks, f8, f9, r, []]
    (by rw [hpre5, show ([p3, revToks, f8, f9, r, []] : List Word).length = 6 from rfl]; exact i2) L M1
  rw [exits1_app, entry_seq, entry_of_pos (pushFieldIrred_len_pos 13)] at e2
  obtain ⟨t3, M3, ht3, e3⟩ := pushFieldIrred_exec (ws ++ [[], accBits]) (by simp [hws_len]) i3 L M2
  rw [exits1_app, entry_seq, entry_of_pos (appendConstIrred_len_pos 13 (encField tokW))] at e3
  obtain ⟨t4, M4, ht4, e4⟩ :=
    appendConstIrred_exec (ws ++ [[], accBits]) [] (encField tokW) (by simp [hws_len]) i4 L M3
  rw [exits1_app, entry_seq, entry_of_pos (mapScanIrred_len_pos 7 5 _)] at e4
  have hpre7 : (pre5 ++ [accBits, p3]).length = 7 := by simp [hpre5]
  obtain ⟨t5, M5, ht5, e5⟩ := mapScanIrred_exec (pre5 ++ [accBits, p3])
    [f8, f9, r, [], accBits] (fun b => [b]) revToks (encField tokW) hpre7 rfl i5 L M4
  rw [hflat_id, exits1_app, entry_of_pos (pack4FromEndBlock_len_pos 10)] at e5
  obtain ⟨t6, M6, ht6, e6⟩ := pack4FromEndBlock_exec pre10 r [] accBits (encField tokW ++ revToks)
    (by rw [hpre10]; exact i6) L M5
  have he1e : ws ++ [[]] = pre5 ++ accBits :: [p3, revToks, f8, f9, r, []] := by
    simp [ws, List.append_assoc]
  have he2e : pre5 ++ accBits :: [p3, revToks, f8, f9, r, []] ++ [accBits] =
      ws ++ [[], accBits] := by simp [ws, List.append_assoc]
  have he4e : ws ++ [[], accBits] ++ [[] ++ encField tokW] =
      (pre5 ++ [accBits, p3]) ++ revToks :: ([f8, f9, r, [], accBits] ++ [encField tokW]) := by
    simp [ws, List.append_assoc]
  have he5e : (pre5 ++ [accBits, p3]) ++
      revToks :: ([f8, f9, r, [], accBits] ++ [encField tokW ++ revToks]) =
      pre10 ++ [r, [], accBits, encField tokW ++ revToks] := by
    simp [pre10, List.append_assoc]
  rw [he1e] at e1; rw [he2e] at e2; rw [he4e] at e4; rw [he5e] at e5
  have ht1_b : t1 ≤ 2 * S + 2 := by clear * - ht1 hws_le; omega
  have ht2_b : t2 ≤ 4 * S + 80 * S ^ 2 := by
    have hpre_le : fieldsCost pre5 ≤ S := by
      have h := hfc; rw [show ws = pre5 ++ [accBits, p3, revToks, f8, f9, r] from rfl, fc_app] at h; omega
    have hmid_le : fieldsCost pre5 + accBits.length +
        fieldsCost [p3, revToks, f8, f9, r, []] + 10 ≤ 2 * S := by
      have h1 : fieldsCost ws = fieldsCost pre5 + accBits.length + 2 +
          fieldsCost [p3, revToks, f8, f9, r] := by
        rw [show ws = pre5 ++ accBits :: [p3, revToks, f8, f9, r] by simp [ws], fc_app]
        simp [fieldsCost]; omega
      have h2 : fieldsCost [p3, revToks, f8, f9, r, []] =
          fieldsCost [p3, revToks, f8, f9, r] + 2 := by
        rw [show [p3, revToks, f8, f9, r, []] = [p3, revToks, f8, f9, r] ++ [[]] from rfl, fc_app]
        simp [fieldsCost]
      clear * - h1 h2 hfc hS1; omega
    exact (show 20 * (2 * S) ^ 2 = 80 * S ^ 2 by rw [Nat.mul_pow, ← Nat.mul_assoc]) ▸
      scale_add_sq_le ht2 hpre_le hmid_le
  have ht3_b : t3 ≤ 4 * S + 2 := by
    rw [fc_app] at ht3; simp [fieldsCost] at ht3; clear * - ht3 hws_le hacc_le; omega
  have ht4_b : t4 ≤ 4 * S + 20 := by
    rw [fc_app] at ht4; simp [fieldsCost] at ht4; clear * - ht4 hws_le hacc_le htok; omega
  have ht5_b : t5 ≤ 4 * S + 500 * S ^ 2 := by
    have hpre_le : fieldsCost (pre5 ++ [accBits, p3]) ≤ 2 * S := by
      have h := hfc; rw [show ws = (pre5 ++ [accBits, p3]) ++ [revToks, f8, f9, r] by
        simp [ws, List.append_assoc], fc_app] at h; omega
    have hmid_le : fieldsCost [f8, f9, r, [], accBits] ≤ 2 * S := by
      have h1 : fieldsCost ws = fieldsCost (pre5 ++ [accBits, p3]) + (revToks.length + 2) +
          fieldsCost [f8, f9, r] := by
        rw [show ws = (pre5 ++ [accBits, p3]) ++ revToks :: [f8, f9, r] by
          simp [ws, List.append_assoc], fc_app]; simp [fieldsCost]; omega
      have h2 : fieldsCost [f8, f9, r, [], accBits] =
          fieldsCost [f8, f9, r] + 2 + (accBits.length + 2) := by
        rw [show [f8, f9, r, [], accBits] = [f8, f9, r] ++ [[], accBits] from rfl, fc_app]
        simp [fieldsCost]; omega
      clear * - h1 h2 hfc hacc_le hS1; omega
    have hmax : max ([false] : Word).length ([true] : Word).length + 1 = 2 := rfl
    rw [hmax] at ht5
    have hp := Nat.mul_le_mul (show revToks.length + 1 ≤ 5 * S by clear * - hrev_le hS1; omega)
      (show 2 * revToks.length + 2 * fieldsCost [f8, f9, r, [], accBits] +
          2 * ((encField tokW).length + revToks.length * 2) + 3 * 2 + 16 ≤ 20 * (5 * S) by
        clear * - hrev_le hmid_le he_len hS1; omega)
    rw [Nat.mul_left_comm (5 * S) 20 (5 * S), ← Nat.pow_two,
      show 20 * (5 * S) ^ 2 = 500 * S ^ 2 by rw [Nat.mul_pow, ← Nat.mul_assoc]] at hp
    clear * - ht5 hpre_le hp; omega
  have ht6_b : t6 ≤ 1080000 * S ^ 3 := by
    have hp10_le : fieldsCost pre10 ≤ S := by
      rw [show ws = pre10 ++ [r] by simp [ws, pre10, List.append_assoc], fc_app] at hfc; omega
    have h6 : fieldsCost pre10 + fieldsCost [r, [], accBits, encField tokW ++ revToks] + 10 ≤
        6 * S := by
      simp [fieldsCost]; clear * - hp10_le hr_le hacc_le he_len htok hrev_le hS1; omega
    exact (show 5000 * (6 * S) ^ 3 = 1080000 * S ^ 3 by rw [Nat.mul_pow, ← Nat.mul_assoc]) ▸
      mul_pow_le ht6 h6
  exact ⟨t1 + (t2 + (t3 + (t4 + (t5 + t6)))), M6,
    by clear * - hS1 hS2 hS3 ht1_b ht2_b ht3_b ht4_b ht5_b ht6_b; omega,
    execComp e1 (execComp e2 (execComp e3 (execComp e4 (execComp e5 e6))))⟩

attribute [irreducible] uLexEmitConstArm

/-- Sub-block emitting a variable token `encField (true :: accBits) ++ revToks` and resetting
mode and accumulator bits to `[]`. -/
private def uLexEmitVarArm : Block 1 :=
  (copyFieldEnd 10 0).seq
    ((pushFieldIrred 12).seq
      ((pushFieldIrred 13).seq
        ((pushFieldIrred 14).seq
          ((appendConstIrred 14 [true, true]).seq
            ((appendEncFieldEnd 5 8).seq
              ((mapScanIrred 7 6 (fun b => [b])).seq
                (pack4FromEndBlock 11)))))))

private theorem uLexEmitVarArm_len_pos : 0 < uLexEmitVarArm.len := by
  simp [uLexEmitVarArm, copyFieldEnd_len_pos]

private theorem uLexEmitVarArm_exec {p : Program} (S : Nat)
    (pre5 : List Word) (hpre5 : pre5.length = 5) (accBits p3 revToks f8 f9 r : Word)
    (hfc : fieldsCost (pre5 ++ [accBits, p3, revToks, f8, f9, r]) + 10 ≤ S)
    {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed uLexEmitVarArm p base exits) (L : List Symbol) (M : Nat) :
    let ws := pre5 ++ [accBits, p3, revToks, f8, f9, r]
    ∃ t M', t ≤ 1000000 * S ^ 3 ∧
      Executes (step p) (base, L, none, encodeFields ws ++ blanks M)
        t (exits 0, L, none,
          encodeFields [packFields [r, [], [], encField (true :: accBits) ++ revToks]] ++ blanks M') := by
  dsimp only
  set ws := pre5 ++ [accBits, p3, revToks, f8, f9, r]
  set pre10 := pre5 ++ [accBits, p3, revToks, f8, f9]
  have hpre10 : pre10.length = 10 := by simp [pre10, hpre5]
  have hws_len : ws.length = 11 := by simp [ws, hpre5]
  have hS1 : 1 ≤ S := by omega
  have hS10 : 10 ≤ S := by omega
  have hS2 : S ≤ S ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) S
  have hS3 : S ^ 2 ≤ S ^ 3 := Nat.pow_le_pow_right hS1 (by decide)
  have hws_le : fieldsCost ws ≤ S := by omega
  have hacc_le : accBits.length + 12 ≤ S := by
    have h := hfc; rw [show ws = pre5 ++ [accBits] ++ [p3, revToks, f8, f9, r] by
      simp [ws, List.append_assoc], fc_app, fc_app] at h; simp [fieldsCost] at h; omega
  have hrev_le : revToks.length + 12 ≤ S := by
    have h := hfc; rw [show ws = (pre5 ++ [accBits, p3]) ++ [revToks] ++ [f8, f9, r] by
      simp [ws, List.append_assoc], fc_app, fc_app] at h; simp [fieldsCost] at h; omega
  have hr_le : r.length + 12 ≤ S := by
    rw [show ws = pre10 ++ [r] by simp [ws, pre10, List.append_assoc], fc_app] at hfc
    simp [fieldsCost] at hfc; omega
  unfold uLexEmitVarArm at h
  have i1 := sl h; have i2 := sl h.seq_right; have i3 := sl h.seq_right.seq_right
  have i4 := sl h.seq_right.seq_right.seq_right
  have i5 := sl h.seq_right.seq_right.seq_right.seq_right
  have i6 := sl h.seq_right.seq_right.seq_right.seq_right.seq_right
  have i7 := sl h.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right
  have i8 := h.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right
  obtain ⟨t1, M1, ht1, e1⟩ := copyFieldEnd_exec pre10 r [] (by rw [hpre10]; exact i1) L M
  rw [exits1_app, entry_seq, entry_of_pos (pushFieldIrred_len_pos 12)] at e1
  rw [show pre10 ++ [r] = ws by simp [ws, pre10, List.append_assoc]] at e1
  obtain ⟨t2, M2, ht2, e2⟩ := pushFieldIrred_exec (ws ++ [r]) (by simp [hws_len]) i2 L M1
  rw [exits1_app, entry_seq, entry_of_pos (pushFieldIrred_len_pos 13)] at e2
  rw [show (ws ++ [r]) ++ [[]] = ws ++ [r, []] by simp [List.append_assoc]] at e2
  obtain ⟨t3, M3, ht3, e3⟩ := pushFieldIrred_exec (ws ++ [r, []]) (by simp [hws_len]) i3 L M2
  rw [exits1_app, entry_seq, entry_of_pos (pushFieldIrred_len_pos 14)] at e3
  rw [show ws ++ [r, []] ++ [[]] = ws ++ [r, [], []] by simp [List.append_assoc]] at e3
  obtain ⟨t4, M4, ht4, e4⟩ := pushFieldIrred_exec (ws ++ [r, [], []]) (by simp [hws_len]) i4 L M3
  rw [exits1_app, entry_seq, entry_of_pos (appendConstIrred_len_pos 14 [true, true])] at e4
  obtain ⟨t5, M5, ht5, e5⟩ := appendConstIrred_exec (ws ++ [r, [], []]) [] [true, true]
    (by simp [hws_len]) i5 L M4
  rw [exits1_app, entry_seq, entry_of_pos (appendEncFieldEnd_len_pos 5 8)] at e5
  have he5e : ws ++ [r, [], []] ++ [[] ++ [true, true]] =
      pre5 ++ accBits :: [p3, revToks, f8, f9, r, r, [], []] ++ [[true, true]] := by
    simp [ws, List.append_assoc]
  rw [he5e] at e5
  have hmid6 : ([p3, revToks, f8, f9, r, r, [], []] : List Word).length = 8 := rfl
  obtain ⟨t6, M6, ht6, e6⟩ := appendEncFieldEnd_exec pre5 accBits [p3, revToks, f8, f9, r, r, [], []]
    [true, true] (by rw [hpre5, hmid6]; exact i6) L M5
  rw [exits1_app, entry_seq, entry_of_pos (mapScanIrred_len_pos 7 6 _)] at e6
  have he6e : pre5 ++ accBits :: [p3, revToks, f8, f9, r, r, [], []] ++ [[true, true] ++ encField accBits] =
      (pre5 ++ [accBits, p3]) ++ revToks :: ([f8, f9, r, r, [], []] ++ [[true, true] ++ encField accBits]) := by
    simp [List.append_assoc]
  rw [he6e] at e6
  have hpre7 : (pre5 ++ [accBits, p3]).length = 7 := by simp [hpre5]
  obtain ⟨t7, M7, ht7, e7⟩ := mapScanIrred_exec (pre5 ++ [accBits, p3]) [f8, f9, r, r, [], []]
    (fun b => [b]) revToks ([true, true] ++ encField accBits) hpre7 rfl i7 L M6
  rw [hflat_id, exits1_app, entry_of_pos (pack4FromEndBlock_len_pos 11)] at e7
  have he7e : (pre5 ++ [accBits, p3]) ++ revToks ::
      ([f8, f9, r, r, [], []] ++ [[true, true] ++ encField accBits ++ revToks]) =
      ws ++ [r, [], [], [true, true] ++ encField accBits ++ revToks] := by
    simp [ws, List.append_assoc]
  rw [he7e] at e7
  obtain ⟨t8, M8, ht8, e8⟩ := pack4FromEndBlock_exec ws r [] [] ([true, true] ++ encField accBits ++ revToks)
    (by rw [hws_len]; exact i8) L M7
  rw [show [true, true] ++ encField accBits ++ revToks = encField (true :: accBits) ++ revToks by
    rw [encField_cons_true, List.append_assoc]] at e8
  have ht1_b : t1 ≤ 4 * S + 80 * S ^ 2 := by
    have hp10_le : fieldsCost pre10 ≤ S := by
      rw [show ws = pre10 ++ [r] by simp [ws, pre10, List.append_assoc], fc_app] at hfc; omega
    have hm1 : fieldsCost pre10 + r.length + fieldsCost [] + 10 ≤ 2 * S := by
      rw [show ws = pre10 ++ [r] by simp [ws, pre10, List.append_assoc], fc_app] at hfc
      simp [fieldsCost] at hfc ⊢; omega
    exact (show 20 * (2 * S) ^ 2 = 80 * S ^ 2 by rw [Nat.mul_pow, ← Nat.mul_assoc]) ▸
      scale_add_sq_le ht1 hp10_le hm1
  have ht2_b : t2 ≤ 4 * S + 2 := by
    rw [fc_app] at ht2; simp [fieldsCost] at ht2; clear * - ht2 hws_le hr_le; omega
  have ht3_b : t3 ≤ 4 * S + 2 := by
    rw [fc_app] at ht3; simp [fieldsCost] at ht3; clear * - ht3 hws_le hr_le; omega
  have ht4_b : t4 ≤ 4 * S + 2 := by
    rw [fc_app] at ht4; simp [fieldsCost] at ht4; clear * - ht4 hws_le hr_le; omega
  have ht5_b : t5 ≤ 4 * S + 20 := by
    rw [fc_app] at ht5; simp [fieldsCost] at ht5; clear * - ht5 hws_le hr_le; omega
  have ht6_b : t6 ≤ 4 * S + 180 * S ^ 2 := by
    have hpre_le : fieldsCost pre5 ≤ S := by
      rw [show ws = pre5 ++ [accBits, p3, revToks, f8, f9, r] from rfl, fc_app] at hfc; omega
    have hmid_le : fieldsCost pre5 + accBits.length +
        fieldsCost [p3, revToks, f8, f9, r, r, [], []] + 2 + 10 ≤ 3 * S := by
      have h1 : fieldsCost ws = fieldsCost pre5 + accBits.length + 2 +
          fieldsCost [p3, revToks, f8, f9, r] := by
        rw [show ws = pre5 ++ accBits :: [p3, revToks, f8, f9, r] from rfl, fc_app]
        simp [fieldsCost]; omega
      have h2 : fieldsCost [p3, revToks, f8, f9, r, r, [], []] =
          fieldsCost [p3, revToks, f8, f9, r] + (r.length + 2) + 4 := by
        rw [show [p3, revToks, f8, f9, r, r, [], []] =
          [p3, revToks, f8, f9, r] ++ [r, [], []] from rfl, fc_app]
        simp [fieldsCost]; omega
      clear * - h1 h2 hfc hr_le hS10
      omega
    have h := scale_add_sq_le ht6 hpre_le
      (by simpa [show ([true, true] : Word).length = 2 from rfl] using hmid_le)
    rwa [show 20 * (3 * S) ^ 2 = 180 * S ^ 2 by rw [Nat.mul_pow, ← Nat.mul_assoc]] at h
  have ht7_b : t7 ≤ 4 * S + 500 * S ^ 2 := by
    have hpre_le : fieldsCost (pre5 ++ [accBits, p3]) ≤ 2 * S := by
      rw [show ws = (pre5 ++ [accBits, p3]) ++ [revToks, f8, f9, r] by
        simp [ws, List.append_assoc], fc_app] at hfc; omega
    have hmid_le : fieldsCost [f8, f9, r, r, [], []] ≤ 2 * S := by
      have h1 : fieldsCost ws = fieldsCost (pre5 ++ [accBits, p3]) + (revToks.length + 2) +
          fieldsCost [f8, f9, r] := by
        rw [show ws = (pre5 ++ [accBits, p3]) ++ revToks :: [f8, f9, r] by
          simp [ws, List.append_assoc], fc_app]; simp [fieldsCost]; omega
      have h2 : fieldsCost [f8, f9, r, r, [], []] = fieldsCost [f8, f9, r] + (r.length + 2) + 4 := by
        rw [show [f8, f9, r, r, [], []] = [f8, f9, r] ++ [r, [], []] from rfl, fc_app]
        simp [fieldsCost]; omega
      clear * - h1 h2 hfc hr_le hS10
      omega
    have hmax : max ([false] : Word).length ([true] : Word).length + 1 = 2 := rfl
    rw [hmax] at ht7
    have hd_le : ([true, true] ++ encField accBits).length ≤ 2 * S := by
      simp [encField_length]; clear * - hacc_le hS10; omega
    have hp := Nat.mul_le_mul (show revToks.length + 1 ≤ 5 * S by clear * - hrev_le hS1; omega)
      (show 2 * revToks.length + 2 * fieldsCost [f8, f9, r, r, [], []] +
          2 * (([true, true] ++ encField accBits).length + revToks.length * 2) + 3 * 2 + 16 ≤
          20 * (5 * S) by
        clear * - hrev_le hmid_le hd_le hS10; omega)
    rw [Nat.mul_left_comm (5 * S) 20 (5 * S), ← Nat.pow_two,
      show 20 * (5 * S) ^ 2 = 500 * S ^ 2 by rw [Nat.mul_pow, ← Nat.mul_assoc]] at hp
    clear * - ht7 hpre_le hp; omega
  have ht8_b : t8 ≤ 625000 * S ^ 3 := by
    have h8 : fieldsCost ws +
        fieldsCost [r, [], [], [true, true] ++ encField accBits ++ revToks] + 10 ≤ 5 * S := by
      simp [fieldsCost, encField_length]
      clear * - hfc hr_le hacc_le hrev_le hS10; omega
    exact (show 5000 * (5 * S) ^ 3 = 625000 * S ^ 3 by rw [Nat.mul_pow, ← Nat.mul_assoc]) ▸
      mul_pow_le ht8 h8
  exact ⟨t1 + (t2 + (t3 + (t4 + (t5 + (t6 + (t7 + t8)))))), M8,
    by clear * - hS1 hS2 hS3 ht1_b ht2_b ht3_b ht4_b ht5_b ht6_b ht7_b ht8_b; omega,
    execComp e1 (execComp e2 (execComp e3 (execComp e4
      (execComp e5 (execComp e6 (execComp e7 e8))))))⟩

attribute [irreducible] uLexEmitVarArm

/-- Sub-block incrementing `accBits = natToBits acc` to `natToBits (acc + 1)` via
`incBinAppendBlock` while advancing the remaining input `r` and preserving `mode = 4` and `revToks`. -/
private def uLexIncVarArm : Block 1 :=
  (copyFieldEnd 10 0).seq
    ((pushFieldIrred 12).seq
      ((appendConstIrred 12 (uModeWord 4)).seq
        ((pushFieldIrred 13).seq
          ((incBinAppendBlock 5 7).seq
            ((copyFieldEnd 7 6).seq
              (pack4FromEndBlock 11))))))

private theorem uLexIncVarArm_len_pos : 0 < uLexIncVarArm.len := by
  simp [uLexIncVarArm, copyFieldEnd_len_pos]

private theorem uLexIncVarArm_exec {p : Program} (S acc : Nat)
    (pre5 : List Word) (hpre5 : pre5.length = 5) (p3 revToks f8 f9 r : Word)
    (hfc : fieldsCost (pre5 ++ [natToBits acc, p3, revToks, f8, f9, r]) + 10 ≤ S)
    (hacc1 : (natToBits (acc + 1)).length + 12 ≤ S)
    {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed uLexIncVarArm p base exits) (L : List Symbol) (M : Nat) :
    let ws := pre5 ++ [natToBits acc, p3, revToks, f8, f9, r]
    ∃ t M', t ≤ 1000000 * S ^ 3 ∧
      Executes (step p) (base, L, none, encodeFields ws ++ blanks M)
        t (exits 0, L, none,
          encodeFields [packFields [r, uModeWord 4, natToBits (acc + 1), revToks]] ++ blanks M') := by
  dsimp only
  set ws := pre5 ++ [natToBits acc, p3, revToks, f8, f9, r]
  set pre10 := pre5 ++ [natToBits acc, p3, revToks, f8, f9]
  have hpre10 : pre10.length = 10 := by simp [pre10, hpre5]
  have hws_len : ws.length = 11 := by simp [ws, hpre5]
  have hS1 : 1 ≤ S := by omega
  have hS10 : 10 ≤ S := by omega
  have hS2 : S ≤ S ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) S
  have hS3 : S ^ 2 ≤ S ^ 3 := Nat.pow_le_pow_right hS1 (by decide)
  have hws_le : fieldsCost ws ≤ S := by omega
  have hacc_le : (natToBits acc).length + 12 ≤ S := by
    have h := hfc; rw [show ws = pre5 ++ [natToBits acc] ++ [p3, revToks, f8, f9, r] by
      simp [ws, List.append_assoc], fc_app, fc_app] at h; simp [fieldsCost] at h; omega
  have hrev_le : revToks.length + 12 ≤ S := by
    have h := hfc; rw [show ws = (pre5 ++ [natToBits acc, p3]) ++ [revToks] ++ [f8, f9, r] by
      simp [ws, List.append_assoc], fc_app, fc_app] at h; simp [fieldsCost] at h; omega
  have hr_le : r.length + 12 ≤ S := by
    rw [show ws = pre10 ++ [r] by simp [ws, pre10, List.append_assoc], fc_app] at hfc
    simp [fieldsCost] at hfc; omega
  unfold uLexIncVarArm at h
  have i1 := sl h; have i2 := sl h.seq_right; have i3 := sl h.seq_right.seq_right
  have i4 := sl h.seq_right.seq_right.seq_right
  have i5 := sl h.seq_right.seq_right.seq_right.seq_right
  have i6 := sl h.seq_right.seq_right.seq_right.seq_right.seq_right
  have i7 := h.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right
  obtain ⟨t1, M1, ht1, e1⟩ := copyFieldEnd_exec pre10 r [] (by rw [hpre10]; exact i1) L M
  rw [exits1_app, entry_seq, entry_of_pos (pushFieldIrred_len_pos 12)] at e1
  rw [show pre10 ++ [r] = ws by simp [ws, pre10, List.append_assoc]] at e1
  obtain ⟨t2, M2, ht2, e2⟩ := pushFieldIrred_exec (ws ++ [r]) (by simp [hws_len]) i2 L M1
  rw [exits1_app, entry_seq, entry_of_pos (appendConstIrred_len_pos 12 (uModeWord 4))] at e2
  rw [show (ws ++ [r]) ++ [[]] = ws ++ [r] ++ [[]] by simp [List.append_assoc]] at e2
  obtain ⟨t3, M3, ht3, e3⟩ := appendConstIrred_exec (ws ++ [r]) [] (uModeWord 4)
    (by simp [hws_len]) i3 L M2
  rw [exits1_app, entry_seq, entry_of_pos (pushFieldIrred_len_pos 13)] at e3
  rw [show ws ++ [r] ++ [[] ++ uModeWord 4] = ws ++ [r, uModeWord 4] by simp [List.append_assoc]] at e3
  obtain ⟨t4, M4, ht4, e4⟩ := pushFieldIrred_exec (ws ++ [r, uModeWord 4]) (by simp [hws_len]) i4 L M3
  rw [exits1_app, entry_seq, entry_of_pos (incBinAppendBlock_len_pos 5 7)] at e4
  have he4e : ws ++ [r, uModeWord 4] ++ [[]] =
      pre5 ++ natToBits acc :: [p3, revToks, f8, f9, r, r, uModeWord 4] ++ [[]] := by
    simp [ws, List.append_assoc]
  rw [he4e] at e4
  have hmid5 : ([p3, revToks, f8, f9, r, r, uModeWord 4] : List Word).length = 7 := rfl
  obtain ⟨t5, M5, ht5, e5⟩ := incBinAppendBlock_exec pre5 [p3, revToks, f8, f9, r, r, uModeWord 4]
    acc [] (by rw [hpre5, hmid5]; exact i5) L M4
  rw [exits1_app, entry_seq, entry_of_pos (copyFieldEnd_len_pos 7 6)] at e5
  have he5e : pre5 ++ natToBits acc :: [p3, revToks, f8, f9, r, r, uModeWord 4] ++
        [[] ++ natToBits (acc + 1)] =
      (pre5 ++ [natToBits acc, p3]) ++ revToks :: [f8, f9, r, r, uModeWord 4, natToBits (acc + 1)] := by
    simp [List.append_assoc]
  rw [he5e] at e5
  have hpre7 : (pre5 ++ [natToBits acc, p3]).length = 7 := by simp [hpre5]
  have hmid6 : ([f8, f9, r, r, uModeWord 4, natToBits (acc + 1)] : List Word).length = 6 := rfl
  obtain ⟨t6, M6, ht6, e6⟩ := copyFieldEnd_exec (pre5 ++ [natToBits acc, p3]) revToks
    [f8, f9, r, r, uModeWord 4, natToBits (acc + 1)] (by rw [hpre7, hmid6]; exact i6) L M5
  rw [exits1_app, entry_of_pos (pack4FromEndBlock_len_pos 11)] at e6
  have he6e : (pre5 ++ [natToBits acc, p3]) ++ revToks ::
      [f8, f9, r, r, uModeWord 4, natToBits (acc + 1)] ++ [revToks] =
      ws ++ [r, uModeWord 4, natToBits (acc + 1), revToks] := by
    simp [ws, List.append_assoc]
  rw [he6e] at e6
  obtain ⟨t7, M7, ht7, e7⟩ := pack4FromEndBlock_exec ws r (uModeWord 4) (natToBits (acc + 1)) revToks
    (by rw [hws_len]; exact i7) L M6
  have ht1_b : t1 ≤ 4 * S + 80 * S ^ 2 := by
    have hp10_le : fieldsCost pre10 ≤ S := by
      rw [show ws = pre10 ++ [r] by simp [ws, pre10, List.append_assoc], fc_app] at hfc; omega
    have hm1 : fieldsCost pre10 + r.length + fieldsCost [] + 10 ≤ 2 * S := by
      rw [show ws = pre10 ++ [r] by simp [ws, pre10, List.append_assoc], fc_app] at hfc
      simp [fieldsCost] at hfc ⊢; omega
    exact (show 20 * (2 * S) ^ 2 = 80 * S ^ 2 by rw [Nat.mul_pow, ← Nat.mul_assoc]) ▸
      scale_add_sq_le ht1 hp10_le hm1
  have ht2_b : t2 ≤ 4 * S + 2 := by
    rw [fc_app] at ht2; simp [fieldsCost] at ht2; clear * - ht2 hws_le hr_le; omega
  have ht3_b : t3 ≤ 4 * S + 20 := by
    rw [fc_app] at ht3; simp [fieldsCost, uModeWord] at ht3
    clear * - ht3 hws_le hr_le; omega
  have ht4_b : t4 ≤ 4 * S + 2 := by
    rw [fc_app] at ht4; simp [fieldsCost, uModeWord] at ht4
    clear * - ht4 hws_le hr_le; omega
  have ht5_b : t5 ≤ 2 * S + 270 * S ^ 2 := by
    have hpre_le : fieldsCost pre5 ≤ S := by
      rw [show ws = pre5 ++ [natToBits acc, p3, revToks, f8, f9, r] from rfl, fc_app] at hfc; omega
    have hmid_le : fieldsCost pre5 + fieldsCost [p3, revToks, f8, f9, r, r, uModeWord 4] +
        (natToBits acc).length + ([] : Word).length + 10 ≤ 3 * S := by
      have h1 : fieldsCost ws = fieldsCost pre5 + (natToBits acc).length + 2 +
          fieldsCost [p3, revToks, f8, f9, r] := by
        rw [show ws = pre5 ++ natToBits acc :: [p3, revToks, f8, f9, r] from rfl, fc_app]
        simp [fieldsCost]; omega
      have h2 : fieldsCost [p3, revToks, f8, f9, r, r, uModeWord 4] =
          fieldsCost [p3, revToks, f8, f9, r] + (r.length + 2) + 4 := by
        rw [show [p3, revToks, f8, f9, r, r, uModeWord 4] =
          [p3, revToks, f8, f9, r] ++ [r, uModeWord 4] from rfl, fc_app]
        simp [fieldsCost, uModeWord]; omega
      clear * - h1 h2 hfc hr_le hS10
      simp only [List.length_nil] at *; omega
    exact (show 30 * (3 * S) ^ 2 = 270 * S ^ 2 by rw [Nat.mul_pow, ← Nat.mul_assoc]) ▸
      Nat.le_trans ht5 (Nat.add_le_add (Nat.mul_le_mul_left 2 hpre_le)
        (Nat.mul_le_mul_left 30 (Nat.pow_le_pow_left hmid_le 2)))
  have ht6_b : t6 ≤ 8 * S + 320 * S ^ 2 := by
    have hpre_le : fieldsCost (pre5 ++ [natToBits acc, p3]) ≤ 2 * S := by
      rw [show ws = (pre5 ++ [natToBits acc, p3]) ++ [revToks, f8, f9, r] by
        simp [ws, List.append_assoc], fc_app] at hfc; omega
    have hmid_le : fieldsCost (pre5 ++ [natToBits acc, p3]) + revToks.length +
        fieldsCost [f8, f9, r, r, uModeWord 4, natToBits (acc + 1)] + 10 ≤ 4 * S := by
      have h1 : fieldsCost ws = fieldsCost (pre5 ++ [natToBits acc, p3]) + (revToks.length + 2) +
          fieldsCost [f8, f9, r] := by
        rw [show ws = (pre5 ++ [natToBits acc, p3]) ++ revToks :: [f8, f9, r] by
          simp [ws, List.append_assoc], fc_app]; simp [fieldsCost]; omega
      have h2 : fieldsCost [f8, f9, r, r, uModeWord 4, natToBits (acc + 1)] =
          fieldsCost [f8, f9, r] + (r.length + 2) + 4 + ((natToBits (acc + 1)).length + 2) := by
        rw [show [f8, f9, r, r, uModeWord 4, natToBits (acc + 1)] =
          [f8, f9, r] ++ [r, uModeWord 4, natToBits (acc + 1)] from rfl, fc_app]
        simp [fieldsCost, uModeWord]; omega
      clear * - h1 h2 hfc hr_le hacc1 hS10; omega
    have h := scale_add_sq_le ht6 hpre_le hmid_le
    rw [show 20 * (4 * S) ^ 2 = 320 * S ^ 2 by rw [Nat.mul_pow, ← Nat.mul_assoc]] at h
    clear * - h; omega
  have ht7_b : t7 ≤ 625000 * S ^ 3 := by
    have h7 : fieldsCost ws +
        fieldsCost [r, uModeWord 4, natToBits (acc + 1), revToks] + 10 ≤ 5 * S := by
      simp [fieldsCost, uModeWord]
      clear * - hfc hr_le hacc1 hrev_le hS10; omega
    exact (show 5000 * (5 * S) ^ 3 = 625000 * S ^ 3 by rw [Nat.mul_pow, ← Nat.mul_assoc]) ▸
      mul_pow_le ht7 h7
  exact ⟨t1 + (t2 + (t3 + (t4 + (t5 + (t6 + t7))))), M7,
    by clear * - hS1 hS2 hS3 ht1_b ht2_b ht3_b ht4_b ht5_b ht6_b ht7_b; omega,
    execComp e1 (execComp e2 (execComp e3 (execComp e4 (execComp e5 (execComp e6 e7)))))⟩

attribute [irreducible] uLexIncVarArm

/-- Mode-indexed character transition sub-block of `uLexStepBlock`. -/
private def uLexCharArm (m : Fin 5) : Block 1 :=
  (pushFieldIrred 10).seq
    (seq3 (popHeadBranchBlock 1 8)
      (doneNopBlock 10)
      (match m with
        | ⟨0, _⟩ => uLexSetModeArm 10 (uModeWord 1)
        | ⟨1, _⟩ => uLexEmitConstArm (tokWord 0)
        | ⟨2, _⟩ => uLexEmitConstArm (tokWord 2)
        | ⟨3, _⟩ => doneNopBlock 10
        | ⟨4, _⟩ => uLexEmitVarArm
        | ⟨_ + 5, hlt⟩ => nomatch hlt)
      (match m with
        | ⟨0, _⟩ => uLexSetModeArm 10 (uModeWord 2)
        | ⟨1, _⟩ => uLexEmitConstArm (tokWord 1)
        | ⟨2, _⟩ => uLexSetModeArm 10 (uModeWord 3)
        | ⟨3, _⟩ => uLexSetModeArm 10 (uModeWord 4)
        | ⟨4, _⟩ => uLexIncVarArm
        | ⟨_ + 5, hlt⟩ => nomatch hlt))

private theorem uLexCharArm_len_pos (m : Fin 5) : 0 < (uLexCharArm m).len := by
  simp [uLexCharArm, pushFieldIrred_len_pos]

private theorem uModeWord_length_le (m : Fin 5) : (uModeWord m).length ≤ 2 := by
  rcases m with ⟨mv, hmv⟩
  (rcases mv with _ | _ | _ | _ | _ | mv <;> simp [uModeWord]); omega

private theorem executes_ext_final {p : Program}
    {s₀ : Nat × List Symbol × Option Bool × List Symbol} {t : Nat}
    {pc₁ pc₂ : Nat} {L : List Symbol} {c : Option Bool} {tp₁ tp₂ : List Symbol}
    (hex : Executes (step p) s₀ t (pc₁, L, c, tp₁))
    (hpc : pc₁ = pc₂) (htp : tp₁ = tp₂) :
    Executes (step p) s₀ t (pc₂, L, c, tp₂) := by
  subst hpc; subst htp; exact hex

private theorem uLexStep_nil (st : UState) (h : st.rem = []) : uLexStep st = st := by
  cases st with
  | mk r m a rv =>
      dsimp only at h; subst h
      rcases m with ⟨mv, hmv⟩
      rcases mv with _ | _ | _ | _ | _ | mv <;> simp [uLexStep]
      omega

private theorem uLexCharArm_exec {p : Program} (B S : Nat) (st : UState) (hinv : ULexInv B st)
    (hm_nz : st.mode ≠ 4 → st.acc = 0)
    (f8 f9 : Word) (hf8 : f8.length ≤ 1) (hf9 : f9.length = 0)
    (hB_S : 100 * (B + 10) ≤ S)
    {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (uLexCharArm st.mode) p base exits) (L : List Symbol) (M : Nat) :
    let p3 := encField st.revToks
    let p2 := packFields [natToBits st.acc, st.revToks]
    let p1 := packFields [uModeWord st.mode, natToBits st.acc, st.revToks]
    let p0 := packFields [st.rem, uModeWord st.mode, natToBits st.acc, st.revToks]
    let ws := [p0, st.rem, p1, uModeWord st.mode, p2, natToBits st.acc, p3, st.revToks, f8, f9]
    ∃ t M', t ≤ 2100000 * S ^ 3 ∧
      Executes (step p) (base, L, none, encodeFields ws ++ blanks M) t
        (exits 0, L, none,
          encodeFields [packFields [(uLexStep st).rem, uModeWord (uLexStep st).mode,
            natToBits (uLexStep st).acc, (uLexStep st).revToks]] ++ blanks M') := by
  dsimp only
  set p3 := encField st.revToks
  set p2 := packFields [natToBits st.acc, st.revToks]
  set p1 := packFields [uModeWord st.mode, natToBits st.acc, st.revToks]
  set p0 := packFields [st.rem, uModeWord st.mode, natToBits st.acc, st.revToks]
  set ws := [p0, st.rem, p1, uModeWord st.mode, p2, natToBits st.acc, p3, st.revToks, f8, f9]
  rcases hinv with ⟨hrem_B, hacc_B, hrev_B, _, h3_B⟩
  have hn_acc : (natToBits st.acc).length ≤ B + 1 :=
    Nat.le_trans (natToBits_length_le st.acc)
      (Nat.succ_le_succ (Nat.le_trans (Nat.log2_le_self st.acc) hacc_B))
  have hn_acc1 : (natToBits (st.acc + 1)).length ≤ B + 2 :=
    Nat.le_trans (natToBits_length_le (st.acc + 1))
      (Nat.succ_le_succ (Nat.le_trans (Nat.log2_le_self (st.acc + 1)) (by omega)))
  have hm_le : (uModeWord st.mode).length ≤ 2 := uModeWord_length_le st.mode
  have hp3_le : p3.length ≤ 6 * B + 1 := by simp [p3, encField_length]; omega
  have hp2_le : p2.length ≤ 8 * B + 12 := by
    have hc := packFields_cost_le [natToBits st.acc, st.revToks]
    simp [fieldsCost] at hc; change p2.length ≤ _ at hc; omega
  have hp1_le : p1.length ≤ 8 * B + 20 := by
    have hc := packFields_cost_le [uModeWord st.mode, natToBits st.acc, st.revToks]
    simp [fieldsCost] at hc; change p1.length ≤ _ at hc; omega
  have hp0_le : p0.length ≤ 10 * B + 28 := by
    have hc := packFields_cost_le [st.rem, uModeWord st.mode, natToBits st.acc, st.revToks]
    simp [fieldsCost] at hc; change p0.length ≤ _ at hc; omega
  have hfc_ws : fieldsCost ws + st.rem.length + 20 ≤ S := by
    simp [ws, fieldsCost]; omega
  have hS1 : 1 ≤ S := by omega
  have hS10 : 10 ≤ S := by omega
  have hS2 : S ≤ S ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) S
  have hS3 : S ^ 2 ≤ S ^ 3 := Nat.pow_le_pow_right hS1 (by decide)
  unfold uLexCharArm at h
  have i1 := sl h
  have hbranch := h.seq_right
  have hc0 : 0 < (doneNopBlock 10).len := doneNopBlock_len_pos 10
  have hc1 : 0 < (match st.mode with
      | ⟨0, _⟩ => uLexSetModeArm 10 (uModeWord 1)
      | ⟨1, _⟩ => uLexEmitConstArm (tokWord 0)
      | ⟨2, _⟩ => uLexEmitConstArm (tokWord 2)
      | ⟨3, _⟩ => doneNopBlock 10
      | ⟨4, _⟩ => uLexEmitVarArm
      | ⟨_ + 5, hlt⟩ => nomatch hlt).len := by
    rcases st.mode with ⟨mv, hmv⟩
    rcases mv with _ | _ | _ | _ | _ | mv
    · exact uLexSetModeArm_len_pos _ _
    · exact uLexEmitConstArm_len_pos _
    · exact uLexEmitConstArm_len_pos _
    · exact doneNopBlock_len_pos _
    · exact uLexEmitVarArm_len_pos
    · omega
  have hc2 : 0 < (match st.mode with
      | ⟨0, _⟩ => uLexSetModeArm 10 (uModeWord 2)
      | ⟨1, _⟩ => uLexEmitConstArm (tokWord 1)
      | ⟨2, _⟩ => uLexSetModeArm 10 (uModeWord 3)
      | ⟨3, _⟩ => uLexSetModeArm 10 (uModeWord 4)
      | ⟨4, _⟩ => uLexIncVarArm
      | ⟨_ + 5, hlt⟩ => nomatch hlt).len := by
    rcases st.mode with ⟨mv, hmv⟩
    rcases mv with _ | _ | _ | _ | _ | mv
    · exact uLexSetModeArm_len_pos _ _
    · exact uLexEmitConstArm_len_pos _
    · exact uLexSetModeArm_len_pos _ _
    · exact uLexSetModeArm_len_pos _ _
    · exact uLexIncVarArm_len_pos
    · omega
  obtain ⟨iPop, iArm0, iArm1, iArm2⟩ := s3p hbranch
  obtain ⟨t1, M1, ht1, e1⟩ := pushFieldIrred_exec ws (by simp [ws]) i1 L M
  rw [exits1_app, entry_of_pos (by simp [seq3_len, popHeadBranchBlock_len_pos])] at e1
  have he1w : ws ++ [[]] =
      [p0] ++ st.rem :: [p1, uModeWord st.mode, p2, natToBits st.acc, p3, st.revToks, f8, f9] ++ [[]] := by
    simp [ws]
  rw [he1w] at e1
  have hmidP : ([p1, uModeWord st.mode, p2, natToBits st.acc, p3, st.revToks, f8, f9] : List Word).length = 8 :=
    rfl
  obtain ⟨t2, M2, ht2, e2⟩ := popHeadBranchBlock_exec [p0]
    [p1, uModeWord st.mode, p2, natToBits st.acc, p3, st.revToks, f8, f9] st.rem []
    (by simp only [List.length_singleton, hmidP] at *; exact iPop) L M1
  have ht1_b : t1 ≤ 2 * S + 2 := by
    have : fieldsCost ws ≤ S := by omega
    omega
  have ht2_b : t2 ≤ 2 * S + 20 * S ^ 2 := by
    have hp0c : fieldsCost [p0] ≤ S := by simp [fieldsCost]; omega
    have hms : fieldsCost [p0] + fieldsCost [p1, uModeWord st.mode, p2, natToBits st.acc, p3, st.revToks,
        f8, f9] + st.rem.length + ([] : Word).length + 10 ≤ S := by
      simp [fieldsCost] at hfc_ws ⊢; omega
    exact scale_add_sq_le ht2 hp0c hms
  cases hrem : st.rem with
  | nil =>
      have hmidD : ([st.rem, p1, uModeWord st.mode, p2, natToBits st.acc, p3, st.revToks,
          f8, f9, []] : List Word).length = 10 := rfl
      rw [show [p0] ++ st.rem :: [p1, uModeWord st.mode, p2, natToBits st.acc, p3, st.revToks, f8, f9] ++ [[]] =
        p0 :: [st.rem, p1, uModeWord st.mode, p2, natToBits st.acc, p3, st.revToks, f8, f9, []] from rfl] at e1
      have e2' : Executes (step p) (base + (pushFieldIrred 10).len, L, none,
          encodeFields (p0 :: [st.rem, p1, uModeWord st.mode, p2, natToBits st.acc, p3,
            st.revToks, f8, f9, []]) ++ blanks M1) t2
          (base + (pushFieldIrred 10).len + (popHeadBranchBlock 1 8).len, L, none,
            encodeFields (p0 :: [st.rem, p1, uModeWord st.mode, p2, natToBits st.acc, p3,
              st.revToks, f8, f9, []]) ++ blanks M2) := by
        refine executes_ext_final e2 ?_ ?_
        · rw [hrem]; exact entry_of_pos hc0 _ exits
        · rw [hrem]; rfl
      obtain ⟨t3, M3, ht3, e3⟩ := doneNopBlock_exec p0
        [st.rem, p1, uModeWord st.mode, p2, natToBits st.acc, p3, st.revToks, f8, f9, []]
        (by rw [hmidD]; exact iArm0) L M2
      have hst : uLexStep st = st := uLexStep_nil st hrem
      rw [hst]
      have ht3_b : t3 ≤ 400 * S ^ 3 := by
        have hs : fieldsCost (p0 :: [st.rem, p1, uModeWord st.mode, p2, natToBits st.acc, p3,
            st.revToks, f8, f9, []]) + 10 ≤ S := by
          simp [fieldsCost] at hfc_ws ⊢; omega
        exact mul_pow_le ht3 hs
      exact ⟨t1 + (t2 + t3), M3, by clear * - hS1 hS2 hS3 ht1_b ht2_b ht3_b; omega,
        execComp e1 (execComp e2' e3)⟩
  | cons hd tl =>
      set pre5 := [p0, st.rem, p1, uModeWord st.mode, p2]
      have hpre5 : pre5.length = 5 := rfl
      have hpre10_w : [p0] ++ st.rem :: [p1, uModeWord st.mode, p2, natToBits st.acc, p3,
          st.revToks, f8, f9] ++ [tl] = pre5 ++ [natToBits st.acc, p3, st.revToks, f8, f9, tl] := rfl
      have hfc_arm : fieldsCost (pre5 ++ [natToBits st.acc, p3, st.revToks, f8, f9, tl]) + 10 ≤ S := by
        simp [pre5, fieldsCost] at hfc_ws ⊢
        have : tl.length ≤ st.rem.length := by rw [hrem]; simp
        omega
      have e2_f : hd = false → Executes (step p) (base + (pushFieldIrred 10).len, L, none,
          encodeFields ([p0] ++ [st.rem, p1, uModeWord st.mode, p2, natToBits st.acc, p3,
            st.revToks, f8, f9] ++ [[]]) ++ blanks M1) t2
          (base + (pushFieldIrred 10).len + (popHeadBranchBlock 1 8).len + (doneNopBlock 10).len,
            L, none,
            encodeFields (pre5 ++ [natToBits st.acc, p3, st.revToks, f8, f9, tl]) ++ blanks M2) := by
        intro hhd
        refine executes_ext_final e2 ?_ ?_
        · rw [hrem, hhd]; exact entry_of_pos hc1 _ exits
        · dsimp only [pre5]; rw [hrem, hhd]; rfl
      have e2_t : ∀ (arm1 : Block 1),
          (match st.mode with
            | ⟨0, _⟩ => uLexSetModeArm 10 (uModeWord 1)
            | ⟨1, _⟩ => uLexEmitConstArm (tokWord 0)
            | ⟨2, _⟩ => uLexEmitConstArm (tokWord 2)
            | ⟨3, _⟩ => doneNopBlock 10
            | ⟨4, _⟩ => uLexEmitVarArm
            | ⟨_ + 5, hlt⟩ => nomatch hlt) = arm1 →
          hd = true → Executes (step p) (base + (pushFieldIrred 10).len, L, none,
            encodeFields ([p0] ++ [st.rem, p1, uModeWord st.mode, p2, natToBits st.acc, p3,
              st.revToks, f8, f9] ++ [[]]) ++ blanks M1) t2
            (base + (pushFieldIrred 10).len + (popHeadBranchBlock 1 8).len + (doneNopBlock 10).len +
                arm1.len,
              L, none,
              encodeFields (pre5 ++ [natToBits st.acc, p3, st.revToks, f8, f9, tl]) ++ blanks M2) := by
        intro arm1 harm1 hhd
        refine executes_ext_final e2 ?_ ?_
        · rw [hrem, hhd]; dsimp only [exits3_two]; rw [entry_of_pos hc2, harm1]
        · dsimp only [pre5]; rw [hrem, hhd]; rfl
      match hm_eq : st.mode with
      | ⟨0, _⟩ =>
          have hacc0 : st.acc = 0 := hm_nz (by rw [hm_eq]; simp [Fin.ext_iff])
          cases hd
          · obtain ⟨t3, M3, ht3, e3⟩ := uLexSetModeArm_exec S 10 (by omega) (uModeWord 1) (by decide)
              pre5 hpre5 (natToBits st.acc) p3 st.revToks [f8, f9] rfl tl hfc_arm
              (by rw [hm_eq] at iArm1; exact iArm1) L M2
            have hst : uLexStep st = ⟨tl, 1, 0, st.revToks⟩ := by
              cases st; dsimp only at hrem hm_eq hacc0; rw [hrem, hm_eq]; simp [uLexStep, hacc0]
            rw [hst, show natToBits 0 = natToBits st.acc by rw [hacc0]]
            exact ⟨t1 + (t2 + t3), M3, by clear * - hS1 hS2 hS3 ht1_b ht2_b ht3; omega,
              execComp e1 (execComp (e2_f rfl) e3)⟩
          · have e2' := e2_t _ (by rw [hm_eq]) rfl
            obtain ⟨t3, M3, ht3, e3⟩ := uLexSetModeArm_exec S 10 (by omega) (uModeWord 2) (by decide)
              pre5 hpre5 (natToBits st.acc) p3 st.revToks [f8, f9] rfl tl hfc_arm
              (by rw [hm_eq] at iArm2; exact iArm2) L M2
            have hst : uLexStep st = ⟨tl, 2, 0, st.revToks⟩ := by
              cases st; dsimp only at hrem hm_eq hacc0; rw [hrem, hm_eq]; simp [uLexStep, hacc0]
            rw [hst, show natToBits 0 = natToBits st.acc by rw [hacc0]]
            exact ⟨t1 + (t2 + t3), M3, by clear * - hS1 hS2 hS3 ht1_b ht2_b ht3; omega,
              execComp e1 (execComp e2' e3)⟩
      | ⟨1, _⟩ =>
          have hacc0 : st.acc = 0 := hm_nz (by rw [hm_eq]; simp [Fin.ext_iff])
          cases hd
          · obtain ⟨t3, M3, ht3, e3⟩ := uLexEmitConstArm_exec S (tokWord 0) (by decide)
              pre5 hpre5 (natToBits st.acc) p3 st.revToks f8 f9 tl hfc_arm
              (by rw [hm_eq] at iArm1; exact iArm1) L M2
            have hst : uLexStep st = ⟨tl, 0, 0, encField (tokWord 0) ++ st.revToks⟩ := by
              cases st; dsimp only at hrem hm_eq hacc0; rw [hrem, hm_eq]; simp [uLexStep, hacc0]
            rw [hst, show uModeWord 0 = [] from rfl, show natToBits 0 = natToBits st.acc by rw [hacc0]]
            exact ⟨t1 + (t2 + t3), M3, by clear * - hS1 hS2 hS3 ht1_b ht2_b ht3; omega,
              execComp e1 (execComp (e2_f rfl) e3)⟩
          · have e2' := e2_t _ (by rw [hm_eq]) rfl
            obtain ⟨t3, M3, ht3, e3⟩ := uLexEmitConstArm_exec S (tokWord 1) (by decide)
              pre5 hpre5 (natToBits st.acc) p3 st.revToks f8 f9 tl hfc_arm
              (by rw [hm_eq] at iArm2; exact iArm2) L M2
            have hst : uLexStep st = ⟨tl, 0, 0, encField (tokWord 1) ++ st.revToks⟩ := by
              cases st; dsimp only at hrem hm_eq hacc0; rw [hrem, hm_eq]; simp [uLexStep, hacc0]
            rw [hst, show uModeWord 0 = [] from rfl, show natToBits 0 = natToBits st.acc by rw [hacc0]]
            exact ⟨t1 + (t2 + t3), M3, by clear * - hS1 hS2 hS3 ht1_b ht2_b ht3; omega,
              execComp e1 (execComp e2' e3)⟩
      | ⟨2, _⟩ =>
          have hacc0 : st.acc = 0 := hm_nz (by rw [hm_eq]; simp [Fin.ext_iff])
          cases hd
          · obtain ⟨t3, M3, ht3, e3⟩ := uLexEmitConstArm_exec S (tokWord 2) (by decide)
              pre5 hpre5 (natToBits st.acc) p3 st.revToks f8 f9 tl hfc_arm
              (by rw [hm_eq] at iArm1; exact iArm1) L M2
            have hst : uLexStep st = ⟨tl, 0, 0, encField (tokWord 2) ++ st.revToks⟩ := by
              cases st; dsimp only at hrem hm_eq hacc0; rw [hrem, hm_eq]; simp [uLexStep, hacc0]
            rw [hst, show uModeWord 0 = [] from rfl, show natToBits 0 = natToBits st.acc by rw [hacc0]]
            exact ⟨t1 + (t2 + t3), M3, by clear * - hS1 hS2 hS3 ht1_b ht2_b ht3; omega,
              execComp e1 (execComp (e2_f rfl) e3)⟩
          · have e2' := e2_t _ (by rw [hm_eq]) rfl
            obtain ⟨t3, M3, ht3, e3⟩ := uLexSetModeArm_exec S 10 (by omega) (uModeWord 3) (by decide)
              pre5 hpre5 (natToBits st.acc) p3 st.revToks [f8, f9] rfl tl hfc_arm
              (by rw [hm_eq] at iArm2; exact iArm2) L M2
            have hst : uLexStep st = ⟨tl, 3, 0, st.revToks⟩ := by
              cases st; dsimp only at hrem hm_eq hacc0; rw [hrem, hm_eq]; simp [uLexStep, hacc0]
            rw [hst, show natToBits 0 = natToBits st.acc by rw [hacc0]]
            exact ⟨t1 + (t2 + t3), M3, by clear * - hS1 hS2 hS3 ht1_b ht2_b ht3; omega,
              execComp e1 (execComp e2' e3)⟩
      | ⟨3, _⟩ =>
          have hacc0 : st.acc = 0 := hm_nz (by rw [hm_eq]; simp [Fin.ext_iff])
          cases hd
          · obtain ⟨r_t, hrt⟩ := h3_B hm_eq
            rw [hrt] at hrem; cases hrem
          · have e2' := e2_t _ (by rw [hm_eq]) rfl
            obtain ⟨t3, M3, ht3, e3⟩ := uLexSetModeArm_exec S 10 (by omega) (uModeWord 4) (by decide)
              pre5 hpre5 (natToBits st.acc) p3 st.revToks [f8, f9] rfl tl hfc_arm
              (by rw [hm_eq] at iArm2; exact iArm2) L M2
            have hst : uLexStep st = ⟨tl, 4, 0, st.revToks⟩ := by
              cases st; dsimp only at hrem hm_eq; rw [hrem, hm_eq]; simp [uLexStep]
            rw [hst, show natToBits 0 = natToBits st.acc by rw [hacc0]]
            exact ⟨t1 + (t2 + t3), M3, by clear * - hS1 hS2 hS3 ht1_b ht2_b ht3; omega,
              execComp e1 (execComp e2' e3)⟩
      | ⟨4, _⟩ =>
          cases hd
          · obtain ⟨t3, M3, ht3, e3⟩ := uLexEmitVarArm_exec S pre5 hpre5 (natToBits st.acc) p3
              st.revToks f8 f9 tl hfc_arm (by rw [hm_eq] at iArm1; exact iArm1) L M2
            have hst : uLexStep st = ⟨tl, 0, 0, encField (tokWord (st.acc + 3)) ++ st.revToks⟩ := by
              cases st; dsimp only at hrem hm_eq; rw [hrem, hm_eq]; simp [uLexStep]
            rw [hst, show uModeWord 0 = [] from rfl, natToBits_zero,
              show tokWord (st.acc + 3) = true :: natToBits st.acc from rfl]
            exact ⟨t1 + (t2 + t3), M3, by clear * - hS1 hS2 hS3 ht1_b ht2_b ht3; omega,
              execComp e1 (execComp (e2_f rfl) e3)⟩
          · have e2' := e2_t _ (by rw [hm_eq]) rfl
            have hacc1_S : (natToBits (st.acc + 1)).length + 12 ≤ S := by omega
            obtain ⟨t3, M3, ht3, e3⟩ := uLexIncVarArm_exec S st.acc pre5 hpre5 p3
              st.revToks f8 f9 tl hfc_arm hacc1_S (by rw [hm_eq] at iArm2; exact iArm2) L M2
            have hst : uLexStep st = ⟨tl, 4, st.acc + 1, st.revToks⟩ := by
              cases st; dsimp only at hrem hm_eq; rw [hrem, hm_eq]; simp [uLexStep]
            rw [hst]
            exact ⟨t1 + (t2 + t3), M3, by clear * - hS1 hS2 hS3 ht1_b ht2_b ht3; omega,
              execComp e1 (execComp e2' e3)⟩
      | ⟨_ + 5, hlt⟩ => nomatch hlt

attribute [irreducible] uLexCharArm

/-- Single transition step block for the unary-to-binary lexer, updating the packed state
`[packFields [rem, uModeWord mode, natToBits acc, revToks]]`. -/
private def uLexStepBlock : Block 1 :=
  lookupUnpack4.seq
    ((pushFieldIrred 8).seq
      (seq3 (popHeadBranchBlock 3 4)
        ((pushFieldIrred 9).seq (uLexCharArm 0))
        ((pushFieldIrred 9).seq
          (seq3 (popHeadBranchBlock 8 0)
            (uLexCharArm 1)
            (uLexCharArm 3)
            (uLexCharArm 4)))
        ((pushFieldIrred 9).seq (uLexCharArm 2))))

private theorem uLexStepBlock_len_pos : 0 < uLexStepBlock.len := by
  simp [uLexStepBlock, lookupUnpack4_len_pos]

private theorem uLexStepBlock_exec {p : Program} (B S : Nat) (st : UState) (hinv : ULexInv B st)
    (hB_S : 100 * (B + 10) ≤ S)
    {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed uLexStepBlock p base exits) (L : List Symbol) (M : Nat) :
    let p0 := packFields [st.rem, uModeWord st.mode, natToBits st.acc, st.revToks]
    let p' := packFields [(uLexStep st).rem, uModeWord (uLexStep st).mode,
      natToBits (uLexStep st).acc, (uLexStep st).revToks]
    ∃ t M', t ≤ 2500000 * S ^ 3 ∧
      Executes (step p) (base, L, none, encodeFields [p0] ++ blanks M) t
        (exits 0, L, none, encodeFields [p'] ++ blanks M') := by
  dsimp only
  set p3 := encField st.revToks
  set p2 := packFields [natToBits st.acc, st.revToks]
  set p1 := packFields [uModeWord st.mode, natToBits st.acc, st.revToks]
  set p0 := packFields [st.rem, uModeWord st.mode, natToBits st.acc, st.revToks]
  have hinv_c := hinv
  rcases hinv with ⟨hrem_B, hacc_B, hrev_B, hm_nz, _⟩
  have hn_acc : (natToBits st.acc).length ≤ B + 1 :=
    Nat.le_trans (natToBits_length_le st.acc)
      (Nat.succ_le_succ (Nat.le_trans (Nat.log2_le_self st.acc) hacc_B))
  have hm_le : (uModeWord st.mode).length ≤ 2 := uModeWord_length_le st.mode
  have hp3_le : p3.length ≤ 6 * B + 1 := by simp [p3, encField_length]; omega
  have hp2_le : p2.length ≤ 8 * B + 12 := by
    have hc := packFields_cost_le [natToBits st.acc, st.revToks]
    simp [fieldsCost] at hc; change p2.length ≤ _ at hc; omega
  have hp1_le : p1.length ≤ 8 * B + 20 := by
    have hc := packFields_cost_le [uModeWord st.mode, natToBits st.acc, st.revToks]
    simp [fieldsCost] at hc; change p1.length ≤ _ at hc; omega
  have hp0_le : p0.length ≤ 10 * B + 28 := by
    have hc := packFields_cost_le [st.rem, uModeWord st.mode, natToBits st.acc, st.revToks]
    simp [fieldsCost] at hc; change p0.length ≤ _ at hc; omega
  have hS1 : 1 ≤ S := by omega
  have hS10 : 10 ≤ S := by omega
  have hS2 : S ≤ S ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) S
  have hS3 : S ^ 2 ≤ S ^ 3 := Nat.pow_le_pow_right hS1 (by decide)
  unfold uLexStepBlock at h
  have i1 := sl h; have i2 := sl h.seq_right
  have hb1 := h.seq_right.seq_right
  have ha0 : 0 < ((pushFieldIrred 9).seq (uLexCharArm 0)).len := by
    simp [pushFieldIrred_len_pos]
  have ha1 : 0 < ((pushFieldIrred 9).seq
      (seq3 (popHeadBranchBlock 8 0) (uLexCharArm 1) (uLexCharArm 3) (uLexCharArm 4))).len := by
    simp [pushFieldIrred_len_pos]
  have ha2 : 0 < ((pushFieldIrred 9).seq (uLexCharArm 2)).len := by
    simp [pushFieldIrred_len_pos]
  obtain ⟨iP1, iArm0, iArm134, iArm2⟩ := s3p hb1
  obtain ⟨t1, M1, ht1, e1⟩ := lookupUnpack4_exec st.rem (uModeWord st.mode)
    (natToBits st.acc) st.revToks i1 L M
  rw [exits1_app, entry_seq, entry_of_pos (pushFieldIrred_len_pos 8)] at e1
  set ws8 := [p0, st.rem, p1, uModeWord st.mode, p2, natToBits st.acc, p3, st.revToks]
  have hws8_len : ws8.length = 8 := rfl
  obtain ⟨t2, M2, ht2, e2⟩ := pushFieldIrred_exec ws8 hws8_len i2 L M1
  rw [exits1_app, entry_of_pos (by simp [seq3_len, popHeadBranchBlock_len_pos])] at e2
  have he2w : ws8 ++ [[]] =
      [p0, st.rem, p1] ++ uModeWord st.mode :: [p2, natToBits st.acc, p3, st.revToks] ++ [[]] := rfl
  rw [he2w] at e2
  obtain ⟨t3, M3, ht3, e3⟩ := popHeadBranchBlock_exec [p0, st.rem, p1]
    [p2, natToBits st.acc, p3, st.revToks] (uModeWord st.mode) [] iP1 L M2
  have ht1_b : t1 ≤ 30000 * S ^ 2 := by
    have hs : fieldsCost [st.rem, uModeWord st.mode, natToBits st.acc, st.revToks] + 10 ≤ S := by
      simp [fieldsCost]; omega
    exact mul_pow_le ht1 hs
  have ht2_b : t2 ≤ 2 * S + 2 := by
    have : fieldsCost ws8 ≤ S := by simp [ws8, fieldsCost]; omega
    omega
  have ht3_b : t3 ≤ 2 * S + 20 * S ^ 2 := by
    have hp3c : fieldsCost [p0, st.rem, p1] ≤ S := by simp [fieldsCost]; omega
    have hms : fieldsCost [p0, st.rem, p1] + fieldsCost [p2, natToBits st.acc, p3, st.revToks] +
        (uModeWord st.mode).length + ([] : Word).length + 10 ≤ S := by
      simp [fieldsCost]; omega
    exact scale_add_sq_le ht3 hp3c hms
  match hm_eq : st.mode with
  | ⟨0, _⟩ =>
      have e3' : Executes (step p)
          (base + lookupUnpack4.len + (pushFieldIrred 8).len, L, none,
            encodeFields ([p0, st.rem, p1] ++ uModeWord st.mode ::
              [p2, natToBits st.acc, p3, st.revToks] ++ [[]]) ++ blanks M2)
          t3
          (base + lookupUnpack4.len + (pushFieldIrred 8).len + (popHeadBranchBlock 3 4).len, L, none,
            encodeFields [p0, st.rem, p1, uModeWord st.mode, p2, natToBits st.acc, p3, st.revToks, []] ++
              blanks M3) := by
        refine executes_ext_final e3 ?_ ?_
        · rw [hm_eq]; dsimp only [uModeWord, exits3_zero]; exact entry_of_pos ha0 _ exits
        · rw [hm_eq]; rfl
      have iP0 := sl iArm0
      have iC0 := iArm0.seq_right
      obtain ⟨t4, M4, ht4, e4⟩ := pushFieldIrred_exec
        [p0, st.rem, p1, uModeWord st.mode, p2, natToBits st.acc, p3, st.revToks, []] rfl iP0 L M3
      rw [exits1_app, entry_of_pos (uLexCharArm_len_pos 0)] at e4
      have ht4_b : t4 ≤ 2 * S + 2 := by
        have : fieldsCost [p0, st.rem, p1, uModeWord st.mode, p2, natToBits st.acc, p3, st.revToks, []] ≤ S := by
          simp [fieldsCost]; omega
        omega
      obtain ⟨t5, M5, ht5, e5⟩ := uLexCharArm_exec B S st hinv_c hm_nz [] [] (by decide) rfl hB_S
        (by rw [hm_eq]; exact iC0) L M4
      exact ⟨t1 + (t2 + (t3 + (t4 + t5))), M5,
        by clear * - hS1 hS2 hS3 ht1_b ht2_b ht3_b ht4_b ht5; omega,
        execComp e1 (execComp e2 (execComp e3' (execComp e4 e5)))⟩
  | ⟨2, _⟩ =>
      have e3' : Executes (step p)
          (base + lookupUnpack4.len + (pushFieldIrred 8).len, L, none,
            encodeFields ([p0, st.rem, p1] ++ uModeWord st.mode ::
              [p2, natToBits st.acc, p3, st.revToks] ++ [[]]) ++ blanks M2)
          t3
          (base + lookupUnpack4.len + (pushFieldIrred 8).len + (popHeadBranchBlock 3 4).len +
              ((pushFieldIrred 9).seq (uLexCharArm 0)).len +
              ((pushFieldIrred 9).seq
                (seq3 (popHeadBranchBlock 8 0) (uLexCharArm 1) (uLexCharArm 3) (uLexCharArm 4))).len,
            L, none,
            encodeFields [p0, st.rem, p1, uModeWord st.mode, p2, natToBits st.acc, p3, st.revToks, []] ++
              blanks M3) := by
        refine executes_ext_final e3 ?_ ?_
        · rw [hm_eq]; dsimp only [uModeWord, exits3_two]; exact entry_of_pos ha2 _ exits
        · rw [hm_eq]; rfl
      have iP2 := sl iArm2
      have iC2 := iArm2.seq_right
      obtain ⟨t4, M4, ht4, e4⟩ := pushFieldIrred_exec
        [p0, st.rem, p1, uModeWord st.mode, p2, natToBits st.acc, p3, st.revToks, []] rfl iP2 L M3
      rw [exits1_app, entry_of_pos (uLexCharArm_len_pos 2)] at e4
      have ht4_b : t4 ≤ 2 * S + 2 := by
        have : fieldsCost [p0, st.rem, p1, uModeWord st.mode, p2, natToBits st.acc, p3, st.revToks, []] ≤ S := by
          simp [fieldsCost]; omega
        omega
      obtain ⟨t5, M5, ht5, e5⟩ := uLexCharArm_exec B S st hinv_c hm_nz [] [] (by decide) rfl hB_S
        (by rw [hm_eq]; exact iC2) L M4
      exact ⟨t1 + (t2 + (t3 + (t4 + t5))), M5,
        by clear * - hS1 hS2 hS3 ht1_b ht2_b ht3_b ht4_b ht5; omega,
        execComp e1 (execComp e2 (execComp e3' (execComp e4 e5)))⟩
  | ⟨1, _⟩ =>
      have e3' : Executes (step p)
          (base + lookupUnpack4.len + (pushFieldIrred 8).len, L, none,
            encodeFields ([p0, st.rem, p1] ++ uModeWord st.mode ::
              [p2, natToBits st.acc, p3, st.revToks] ++ [[]]) ++ blanks M2)
          t3
          (base + lookupUnpack4.len + (pushFieldIrred 8).len + (popHeadBranchBlock 3 4).len +
              ((pushFieldIrred 9).seq (uLexCharArm 0)).len,
            L, none,
            encodeFields [p0, st.rem, p1, uModeWord st.mode, p2, natToBits st.acc, p3, st.revToks, []] ++
              blanks M3) := by
        refine executes_ext_final e3 ?_ ?_
        · rw [hm_eq]; dsimp only [uModeWord, exits3_one]; exact entry_of_pos ha1 _ exits
        · rw [hm_eq]; rfl
      have iP9 := sl iArm134
      have iB2 := iArm134.seq_right
      obtain ⟨iPop2, iC1, _, _⟩ := s3p iB2
      obtain ⟨t4, M4, ht4, e4⟩ := pushFieldIrred_exec
        [p0, st.rem, p1, uModeWord st.mode, p2, natToBits st.acc, p3, st.revToks, []] rfl iP9 L M3
      rw [exits1_app, entry_of_pos (by simp [seq3_len, popHeadBranchBlock_len_pos])] at e4
      have ht4_b : t4 ≤ 2 * S + 2 := by
        have : fieldsCost [p0, st.rem, p1, uModeWord st.mode, p2, natToBits st.acc, p3, st.revToks, []] ≤ S := by
          simp [fieldsCost]; omega
        omega
      rw [show [p0, st.rem, p1, uModeWord st.mode, p2, natToBits st.acc, p3, st.revToks, []] ++ [[]] =
          [p0, st.rem, p1, uModeWord st.mode, p2, natToBits st.acc, p3, st.revToks] ++ [] :: [] ++ [[]]
        from rfl] at e4
      obtain ⟨t5, M5, ht5, e5⟩ := popHeadBranchBlock_exec
        [p0, st.rem, p1, uModeWord st.mode, p2, natToBits st.acc, p3, st.revToks] [] [] [] iPop2 L M4
      simp only [exits3_zero, entry_of_pos (uLexCharArm_len_pos 1), List.tail_nil, List.append_nil] at e5
      have ht5_b : t5 ≤ 2 * S + 20 * S ^ 2 := by
        have hpc : fieldsCost [p0, st.rem, p1, uModeWord st.mode, p2, natToBits st.acc, p3, st.revToks] ≤ S := by
          simp [fieldsCost]; omega
        have hms : fieldsCost [p0, st.rem, p1, uModeWord st.mode, p2, natToBits st.acc, p3, st.revToks] +
            fieldsCost [] + ([] : Word).length + ([] : Word).length + 10 ≤ S := by
          simp [fieldsCost]; omega
        exact scale_add_sq_le ht5 hpc hms
      obtain ⟨t6, M6, ht6, e6⟩ := uLexCharArm_exec B S st hinv_c hm_nz [] [] (by decide) rfl hB_S
        (by rw [hm_eq]; exact iC1) L M5
      exact ⟨t1 + (t2 + (t3 + (t4 + (t5 + t6)))), M6,
        by clear * - hS1 hS2 hS3 ht1_b ht2_b ht3_b ht4_b ht5_b ht6; omega,
        execComp e1 (execComp e2 (execComp e3' (execComp e4 (execComp e5 e6))))⟩
  | ⟨3, _⟩ =>
      have e3' : Executes (step p)
          (base + lookupUnpack4.len + (pushFieldIrred 8).len, L, none,
            encodeFields ([p0, st.rem, p1] ++ uModeWord st.mode ::
              [p2, natToBits st.acc, p3, st.revToks] ++ [[]]) ++ blanks M2)
          t3
          (base + lookupUnpack4.len + (pushFieldIrred 8).len + (popHeadBranchBlock 3 4).len +
              ((pushFieldIrred 9).seq (uLexCharArm 0)).len,
            L, none,
            encodeFields [p0, st.rem, p1, uModeWord st.mode, p2, natToBits st.acc, p3, st.revToks, [false]] ++
              blanks M3) := by
        refine executes_ext_final e3 ?_ ?_
        · rw [hm_eq]; dsimp only [uModeWord, exits3_one]; exact entry_of_pos ha1 _ exits
        · rw [hm_eq]; rfl
      have iP9 := sl iArm134
      have iB2 := iArm134.seq_right
      obtain ⟨iPop2, _, iC3, _⟩ := s3p iB2
      obtain ⟨t4, M4, ht4, e4⟩ := pushFieldIrred_exec
        [p0, st.rem, p1, uModeWord st.mode, p2, natToBits st.acc, p3, st.revToks, [false]] rfl iP9 L M3
      rw [exits1_app, entry_of_pos (by simp [seq3_len, popHeadBranchBlock_len_pos])] at e4
      have ht4_b : t4 ≤ 2 * S + 2 := by
        have : fieldsCost
            [p0, st.rem, p1, uModeWord st.mode, p2, natToBits st.acc, p3, st.revToks, [false]] ≤ S := by
          simp [fieldsCost]; omega
        omega
      rw [show [p0, st.rem, p1, uModeWord st.mode, p2, natToBits st.acc, p3, st.revToks, [false]] ++ [[]] =
          [p0, st.rem, p1, uModeWord st.mode, p2, natToBits st.acc, p3, st.revToks] ++
            [false] :: [] ++ [[]] from rfl] at e4
      obtain ⟨t5, M5, ht5, e5⟩ := popHeadBranchBlock_exec
        [p0, st.rem, p1, uModeWord st.mode, p2, natToBits st.acc, p3, st.revToks] [] [false] [] iPop2 L M4
      simp only [exits3_one, entry_of_pos (uLexCharArm_len_pos 3), List.tail_cons, List.nil_append] at e5
      have ht5_b : t5 ≤ 2 * S + 20 * S ^ 2 := by
        have hpc : fieldsCost [p0, st.rem, p1, uModeWord st.mode, p2, natToBits st.acc, p3, st.revToks] ≤ S := by
          simp [fieldsCost]; omega
        have hms : fieldsCost [p0, st.rem, p1, uModeWord st.mode, p2, natToBits st.acc, p3, st.revToks] +
            fieldsCost [] + ([false] : Word).length + ([] : Word).length + 10 ≤ S := by
          simp [fieldsCost]; omega
        exact scale_add_sq_le ht5 hpc hms
      obtain ⟨t6, M6, ht6, e6⟩ := uLexCharArm_exec B S st hinv_c hm_nz [false] [] (by decide) rfl hB_S
        (by rw [hm_eq]; exact iC3) L M5
      exact ⟨t1 + (t2 + (t3 + (t4 + (t5 + t6)))), M6,
        by clear * - hS1 hS2 hS3 ht1_b ht2_b ht3_b ht4_b ht5_b ht6; omega,
        execComp e1 (execComp e2 (execComp e3' (execComp e4 (execComp e5 e6))))⟩
  | ⟨4, _⟩ =>
      have e3' : Executes (step p)
          (base + lookupUnpack4.len + (pushFieldIrred 8).len, L, none,
            encodeFields ([p0, st.rem, p1] ++ uModeWord st.mode ::
              [p2, natToBits st.acc, p3, st.revToks] ++ [[]]) ++ blanks M2)
          t3
          (base + lookupUnpack4.len + (pushFieldIrred 8).len + (popHeadBranchBlock 3 4).len +
              ((pushFieldIrred 9).seq (uLexCharArm 0)).len,
            L, none,
            encodeFields [p0, st.rem, p1, uModeWord st.mode, p2, natToBits st.acc, p3, st.revToks, [true]] ++
              blanks M3) := by
        refine executes_ext_final e3 ?_ ?_
        · rw [hm_eq]; dsimp only [uModeWord, exits3_one]; exact entry_of_pos ha1 _ exits
        · rw [hm_eq]; rfl
      have iP9 := sl iArm134
      have iB2 := iArm134.seq_right
      obtain ⟨iPop2, _, _, iC4⟩ := s3p iB2
      obtain ⟨t4, M4, ht4, e4⟩ := pushFieldIrred_exec
        [p0, st.rem, p1, uModeWord st.mode, p2, natToBits st.acc, p3, st.revToks, [true]] rfl iP9 L M3
      rw [exits1_app, entry_of_pos (by simp [seq3_len, popHeadBranchBlock_len_pos])] at e4
      have ht4_b : t4 ≤ 2 * S + 2 := by
        have : fieldsCost
            [p0, st.rem, p1, uModeWord st.mode, p2, natToBits st.acc, p3, st.revToks, [true]] ≤ S := by
          simp [fieldsCost]; omega
        omega
      rw [show [p0, st.rem, p1, uModeWord st.mode, p2, natToBits st.acc, p3, st.revToks, [true]] ++ [[]] =
          [p0, st.rem, p1, uModeWord st.mode, p2, natToBits st.acc, p3, st.revToks] ++
            [true] :: [] ++ [[]] from rfl] at e4
      obtain ⟨t5, M5, ht5, e5⟩ := popHeadBranchBlock_exec
        [p0, st.rem, p1, uModeWord st.mode, p2, natToBits st.acc, p3, st.revToks] [] [true] [] iPop2 L M4
      simp only [exits3_two, entry_of_pos (uLexCharArm_len_pos 4), List.tail_cons, List.nil_append] at e5
      have ht5_b : t5 ≤ 2 * S + 20 * S ^ 2 := by
        have hpc : fieldsCost [p0, st.rem, p1, uModeWord st.mode, p2, natToBits st.acc, p3, st.revToks] ≤ S := by
          simp [fieldsCost]; omega
        have hms : fieldsCost [p0, st.rem, p1, uModeWord st.mode, p2, natToBits st.acc, p3, st.revToks] +
            fieldsCost [] + ([true] : Word).length + ([] : Word).length + 10 ≤ S := by
          simp [fieldsCost]; omega
        exact scale_add_sq_le ht5 hpc hms
      obtain ⟨t6, M6, ht6, e6⟩ := uLexCharArm_exec B S st hinv_c hm_nz [true] [] (by decide) rfl hB_S
        (by rw [hm_eq]; exact iC4) L M5
      exact ⟨t1 + (t2 + (t3 + (t4 + (t5 + t6)))), M6,
        by clear * - hS1 hS2 hS3 ht1_b ht2_b ht3_b ht4_b ht5_b ht6; omega,
        execComp e1 (execComp e2 (execComp e3' (execComp e4 (execComp e5 e6))))⟩
  | ⟨_ + 5, hlt⟩ => nomatch hlt

attribute [irreducible] uLexStepBlock

/-- Inner body block of `uLexBlock`: converts `[body]` (`SATCertificate.encodeBody f`) into
`[packFields ((SATCertificate.bodyTokens f).reverse.map tokWord)]` for arbitrary left-stack `L`. -/
private def uLexBodyBlock : Block 1 :=
  (pushFieldIrred 1).seq
    ((mapScanIrred 0 0 (fun _ => [true])).seq
      ((copyFieldEnd 0 1).seq
        ((acrossFields1_irred 2 ((pushFieldIrred 1).seq ((pushFieldIrred 2).seq
            ((pushFieldIrred 3).seq (pack4FromEndBlock 0))))).seq
          ((acrossFields1_irred 1 (runWheelAt 0 (acrossFields1_irred 1 uLexStepBlock))).seq
            ((acrossFields1_irred 2 lookupUnpack4).seq
              (dropPrefixFields 9))))))

private theorem uLexBodyBlock_len_pos : 0 < uLexBodyBlock.len := by
  simp [uLexBodyBlock, pushFieldIrred_len_pos]

private theorem encodeFields_singleton_append (w : Word) (R : List Symbol) :
    encodeFields [w] ++ R = List.map some w ++ none :: R := by
  simp [encodeFields_cons, encodeFields_nil]

private theorem thousand_mul_sq_le_cube {S : Nat} (hS : 1000 ≤ S) : 1000 * S ^ 2 ≤ S ^ 3 := by
  calc
    1000 * S ^ 2 = S ^ 2 * 1000 := Nat.mul_comm 1000 (S ^ 2)
    _ ≤ S ^ 2 * S := Nat.mul_le_mul_left (S ^ 2) hS
    _ = S ^ 3 := (Nat.pow_succ S 2).symm

private theorem two_mul_add_one_le_cube {S : Nat} (hS : 10 ≤ S) : 2 * S + 1 ≤ S ^ 3 := by
  have h1 : 10 * S ≤ S ^ 2 := by
    calc
      10 * S ≤ S * S := Nat.mul_le_mul_right S hS
      _ = S ^ 2 := (Nat.pow_two S).symm
  have h3 : S ^ 2 ≤ S ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
  omega

private theorem uLexBodyBlock_exec {p : Program} {n : Nat} (f : FiniteSearch.Formula n)
    {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed uLexBodyBlock p base exits) (L : List Symbol) (M : Nat) :
    let body := SATCertificate.encodeBody f
    let S := 100 * (body.length + 10)
    ∃ t M', t ≤ 3000000 * (body.length + 1) * S ^ 3 + 100000 * S ^ 3 ∧
      Executes (step p) (base, L, none, encodeFields [body] ++ blanks M) t
        (exits 0, L, none,
          encodeFields [packFields ((SATCertificate.bodyTokens f).reverse.map tokWord)] ++ blanks M') := by
  dsimp only
  set body := SATCertificate.encodeBody f
  set U := body.length
  set S := 100 * (U + 10)
  have hS1 : 1 ≤ S := by omega
  have hS10 : 10 ≤ S := by omega
  have hS2 : S ≤ S ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) S
  have hS3 : S ^ 2 ≤ S ^ 3 := Nat.pow_le_pow_right hS1 (by decide)
  have hU_S : U + 10 ≤ S := by omega
  have hflat_rep : body.flatMap (fun _ => [true]) = List.replicate U true := by
    change body.flatMap (fun _ => [true]) = List.replicate body.length true
    induction body with
    | nil => rfl
    | cons _ _ ih => simp [List.flatMap_cons, List.replicate_succ, ih]
  unfold uLexBodyBlock at h
  have i1 := sl h; have i2 := sl h.seq_right; have i3 := sl h.seq_right.seq_right
  have i4 := sl h.seq_right.seq_right.seq_right
  have i5 := sl h.seq_right.seq_right.seq_right.seq_right
  have i6 := sl h.seq_right.seq_right.seq_right.seq_right.seq_right
  have i7 := h.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right
  obtain ⟨t1, M1, ht1, e1⟩ := pushFieldIrred_exec [body] rfl i1 L M
  rw [exits1_app, entry_seq, entry_of_pos (mapScanIrred_len_pos 0 0 _)] at e1
  rw [show ([body] : List Word) ++ [[]] = [] ++ body :: ([] ++ [[]]) from rfl] at e1
  obtain ⟨t2, M2, ht2, e2⟩ := mapScanIrred_exec [] [] (fun _ => [true]) body [] rfl rfl i2 L M1
  rw [hflat_rep, exits1_app, entry_seq, entry_of_pos (copyFieldEnd_len_pos 0 1)] at e2
  set wheel := List.replicate U true
  have hwh_len : wheel.length = U := List.length_replicate
  rw [show ([] : List Word) ++ body :: ([] ++ [[] ++ wheel]) = [] ++ body :: [wheel] from rfl] at e2
  rw [show ([] : List Word) ++ [body, wheel] = [body, wheel] from rfl] at e2
  obtain ⟨t3, M3, ht3, e3⟩ := copyFieldEnd_exec [] body [wheel] i3 L M2
  rw [exits1_app, entry_seq, entry_of_pos (acrossFields1_irred_len_pos 2 _)] at e3
  rw [show ([] : List Word) ++ body :: [wheel] = [body, wheel] from rfl] at e3
  have ha4 : Installed (acrossFields1_irred ([body, wheel] : List Word).length _) p _ _ := i4
  obtain ⟨t4, R4, ht4, ⟨M4, rfl⟩, e4⟩ :=
    acrossFields1_irred_exec [body, wheel] ha4 (L := L)
      (R := encodeFields [body] ++ blanks M3)
      (P := fun R => ∃ M', R = encodeFields [packFields [body, [], [], []]] ++ blanks M')
      (Bnd := 6000 * S ^ 3)
      (fun {b4 e4'} h4 => by
        have j1 := sl h4
        have j2 := sl h4.seq_right
        have j3 := sl h4.seq_right.seq_right
        have j4 := h4.seq_right.seq_right.seq_right
        obtain ⟨s1, K1, hs1, a1⟩ := pushFieldIrred_exec [body] rfl j1 (leftStack [body, wheel] L) M3
        rw [exits1_app, entry_seq, entry_of_pos (pushFieldIrred_len_pos 2)] at a1
        obtain ⟨s2, K2, hs2, a2⟩ := pushFieldIrred_exec [body, []] rfl j2 (leftStack [body, wheel] L) K1
        rw [exits1_app, entry_seq, entry_of_pos (pushFieldIrred_len_pos 3)] at a2
        obtain ⟨s3, K3, hs3, a3⟩ := pushFieldIrred_exec [body, [], []] rfl j3
          (leftStack [body, wheel] L) K2
        rw [exits1_app, entry_of_pos (pack4FromEndBlock_len_pos 0)] at a3
        obtain ⟨s4, K4, hs4, a4⟩ := pack4FromEndBlock_exec [] body [] [] [] j4
          (leftStack [body, wheel] L) K3
        have hs1b : s1 ≤ 2 * S + 2 := by simp [fieldsCost] at hs1; omega
        have hs2b : s2 ≤ 2 * S + 2 := by simp [fieldsCost] at hs2; omega
        have hs3b : s3 ≤ 2 * S + 2 := by simp [fieldsCost] at hs3; omega
        have hs4b : s4 ≤ 5000 * S ^ 3 := by
          have hs : fieldsCost ([] : List Word) + fieldsCost [body, [], [], []] + 10 ≤ S := by
            simp [fieldsCost]; omega
          exact mul_pow_le hs4 hs
        exact ⟨s1 + (s2 + (s3 + s4)), _,
          by clear * - hS1 hS2 hS3 hs1b hs2b hs3b hs4b; omega,
          ⟨K4, rfl⟩,
          by rw [entry_of_pos (by simp [pushFieldIrred_len_pos])]
             exact execComp a1 (execComp a2 (execComp a3 a4))⟩)
  simp only [← List.append_assoc, ← encodeFields_append] at e4
  have he4w : [body, wheel] ++ [packFields [body, [], [], []]] =
      [body] ++ [wheel, packFields [body, [], [], []]] := rfl
  rw [exits1_app, entry_seq, entry_of_pos (acrossFields1_irred_len_pos 1 _)] at e4
  rw [he4w] at e4
  have hLex := uLexStep_encodeBody f [] [] U (by simp [U, body]) (by simp [U, body])
  set st_fin : UState := ⟨[], 0, 0, packFields ((SATCertificate.bodyTokens f).reverse.map tokWord)⟩
  set p0 := packFields [body, [], [], []]
  set pf := packFields [st_fin.rem, uModeWord st_fin.mode, natToBits st_fin.acc, st_fin.revToks]
  have ha5 : Installed (acrossFields1_irred ([body] : List Word).length _) p _ _ := i5
  obtain ⟨t5, R5, ht5, ⟨M5, rfl⟩, e5⟩ :=
    acrossFields1_irred_exec [body] ha5 (L := L)
      (R := encodeFields [wheel, p0] ++ blanks M4)
      (P := fun R => ∃ M', R = encodeFields [wheel, pf] ++ blanks M')
      (Bnd := (U + 1) * ((3 * U + 4) + 1 + (2 * (U + 2) + 2500000 * S ^ 3 + 1)))
      (fun {b5 e5'} h5 => by
        let Rel : Nat → List Symbol → Prop := fun idx R =>
          ∃ M', R = encodeFields [packFields [(Nat.iterate uLexStep idx ⟨body, 0, 0, []⟩).rem,
            uModeWord (Nat.iterate uLexStep idx ⟨body, 0, 0, []⟩).mode,
            natToBits (Nat.iterate uLexStep idx ⟨body, 0, 0, []⟩).acc,
            (Nat.iterate uLexStep idx ⟨body, 0, 0, []⟩).revToks]] ++ blanks M'
        have hR0 : Rel 0 (encodeFields [p0] ++ blanks M4) :=
          ⟨M4, by simp only [p0, Function.iterate_zero, id_eq, uModeWord, natToBits_zero]⟩
        have hw_pos : 0 < (acrossFields1_irred 1 uLexStepBlock).len :=
          acrossFields1_irred_len_pos 1 uLexStepBlock
        have hrun := runWheel0_anyL_exec hw_pos (leftStack [body] L) U Rel
          (2 * (U + 2) + 2500000 * S ^ 3 + 1)
          (fun idx {bI eI} hidx hI w_st R_in hwlen hRel => by
            obtain ⟨Mk, rfl⟩ := hRel
            have hinv_k : ULexInv U (Nat.iterate uLexStep idx ⟨body, 0, 0, []⟩) := by
              simpa [body] using hLex.2 idx (Nat.le_of_lt hidx)
            have hI' : Installed (acrossFields1_irred ([w_st] : List Word).length uLexStepBlock) p bI eI :=
              hI
            obtain ⟨ts, Rs, hts, ⟨M_nx, hRs⟩, es⟩ :=
              acrossFields1_irred_exec [w_st] hI' (L := leftStack [body] L)
                (R := encodeFields [packFields [(Nat.iterate uLexStep idx ⟨body, 0, 0, []⟩).rem,
                  uModeWord (Nat.iterate uLexStep idx ⟨body, 0, 0, []⟩).mode,
                  natToBits (Nat.iterate uLexStep idx ⟨body, 0, 0, []⟩).acc,
                  (Nat.iterate uLexStep idx ⟨body, 0, 0, []⟩).revToks]] ++ blanks Mk)
                (P := fun R => ∃ M', R = encodeFields [packFields [
                  (uLexStep (Nat.iterate uLexStep idx ⟨body, 0, 0, []⟩)).rem,
                  uModeWord (uLexStep (Nat.iterate uLexStep idx ⟨body, 0, 0, []⟩)).mode,
                  natToBits (uLexStep (Nat.iterate uLexStep idx ⟨body, 0, 0, []⟩)).acc,
                  (uLexStep (Nat.iterate uLexStep idx ⟨body, 0, 0, []⟩)).revToks]] ++ blanks M')
                (Bnd := 2500000 * S ^ 3)
                (fun {bS eS} hS => by
                  obtain ⟨tu, Mu, htu, eu⟩ := uLexStepBlock_exec U S
                    (Nat.iterate uLexStep idx ⟨body, 0, 0, []⟩) hinv_k (le_refl _)
                    hS (leftStack [w_st] (leftStack [body] L)) Mk
                  exact ⟨tu, _, htu, ⟨Mu, rfl⟩, by rw [entry_of_pos uLexStepBlock_len_pos]; exact eu⟩)
            have hfc_w : fieldsCost [w_st] ≤ U + 2 := by simp [fieldsCost, hwlen]
            have hts' : ts ≤ 2 * (U + 2) + 2500000 * S ^ 3 + 1 := by omega
            refine ⟨ts, Rs, hts', ?_, ?_⟩
            · simp only [Rel, Function.iterate_succ_apply']; exact ⟨M_nx, hRs⟩
            · rw [encodeFields_singleton_append w_st, encodeFields_singleton_append w_st] at es; exact es)
          h5 (encodeFields [p0] ++ blanks M4) hR0
        obtain ⟨tw, Rw, htw, ⟨Mf, hRw⟩, ew⟩ := hrun
        have hst_eq : Nat.iterate uLexStep U ⟨body, 0, 0, []⟩ = st_fin := by
          simpa [st_fin, body, U] using hLex.1
        rw [hst_eq] at hRw
        refine ⟨tw, encodeFields [wheel] ++ Rw, htw,
          ⟨Mf, by rw [hRw, ← List.append_assoc, ← encodeFields_append]; rfl⟩, ?_⟩
        rw [entry_of_pos (runWheelAt_len_pos 0 (acrossFields1_irred 1 uLexStepBlock))]
        dsimp only [wheel]
        rwa [← List.append_assoc, ← encodeFields_append, List.singleton_append] at ew)
  simp only [← List.append_assoc, ← encodeFields_append] at e5
  rw [exits1_app, entry_seq, entry_of_pos (acrossFields1_irred_len_pos 2 _)] at e5
  rw [show ([body] ++ [wheel, pf] : List Word) = [body, wheel] ++ [pf] from rfl] at e5
  set toksP := packFields ((SATCertificate.bodyTokens f).reverse.map tokWord)
  have htoks_len : toksP.length ≤ 3 * U := by
    have h := packFields_tokWord_length_le (SATCertificate.bodyTokens f).reverse
    have hf : ((SATCertificate.bodyTokens f).reverse.flatMap SATCertificate.encodeToken).length =
        U := by
      dsimp only [U, body]
      rw [← flatMap_bodyTokens f]
      induction SATCertificate.bodyTokens f with
      | nil => rfl
      | cons x xs ihx => simp [List.reverse_cons, List.flatMap_append, ihx]; omega
    simpa [toksP, body, U, hf] using h
  have hpf_eq : packFields [[], [], [], toksP] = pf := by
    simp only [pf, st_fin, toksP, uModeWord, natToBits_zero]
  have ha6 : Installed (acrossFields1_irred ([body, wheel] : List Word).length lookupUnpack4) p _ _ := i6
  obtain ⟨t6, R6, ht6, ⟨M6, rfl⟩, e6⟩ :=
    acrossFields1_irred_exec [body, wheel] ha6 (L := L)
      (R := encodeFields [pf] ++ blanks M5)
      (P := fun R => ∃ M', R = encodeFields [pf, [], packFields [[], [], toksP], [],
        packFields [[], toksP], [], encField toksP, toksP] ++ blanks M')
      (Bnd := 30000 * S ^ 2)
      (fun {b6 e6'} h6 => by
        obtain ⟨tu, Mu, htu, eu⟩ := lookupUnpack4_exec ([] : Word) [] [] toksP
          h6 (leftStack [body, wheel] L) M5
        have hs : fieldsCost ([[] , [], [], toksP] : List Word) + 10 ≤ S := by
          simp [fieldsCost]; omega
        rw [hpf_eq] at eu
        refine ⟨tu, encodeFields [pf, [], packFields [[], [], toksP], [],
            packFields [[], toksP], [], encField toksP, toksP] ++ blanks Mu,
          mul_pow_le htu hs, ⟨Mu, rfl⟩, ?_⟩
        rw [entry_of_pos lookupUnpack4_len_pos]
        exact eu)
  simp only [← List.append_assoc, ← encodeFields_append] at e6
  rw [exits1_app, entry_of_pos (dropPrefixFields_len_pos 9)] at e6
  set dropPre := [body, wheel, pf, [], packFields [[], [], toksP], [],
    packFields [[], toksP], [], encField toksP]
  have hdp_len : dropPre.length = 9 := rfl
  rw [show ([body, wheel] ++ [pf, [], packFields [[], [], toksP], [], packFields [[], toksP],
      [], encField toksP, toksP] : List Word) = dropPre ++ [toksP] from rfl] at e6
  obtain ⟨t7, M7, ht7, e7⟩ := dropPrefixFields_anyL_exec 9 dropPre hdp_len toksP i7 L M6
  have hS_S3 : S ≤ S ^ 3 := Nat.le_trans hS2 hS3
  have h1000S2 : 1000 * S ^ 2 ≤ S ^ 3 := thousand_mul_sq_le_cube (by omega)
  have h2S1 : 2 * S + 1 ≤ S ^ 3 := two_mul_add_one_le_cube hS10
  have hfc0 : fieldsCost ([] : List Word) = 0 := rfl
  have ht1_b : t1 ≤ 2 * S + 2 := by simp [fieldsCost] at ht1; omega
  have ht2_b : t2 ≤ 10 * S ^ 2 := by
    have hmax : max ([true] : Word).length ([true] : Word).length + 1 = 2 := rfl
    rw [hmax, List.length_nil, Nat.zero_add] at ht2
    have hm := Nat.mul_le_mul (show U + 1 ≤ S by omega)
      (show 2 * U + 2 * fieldsCost [] + 2 * (U * 2) + 3 * 2 + 16 ≤ 10 * S by
        simp [fieldsCost]; omega)
    rw [Nat.mul_left_comm S 10 S, ← Nat.pow_two] at hm
    dsimp only [U] at hm
    clear * - ht2 hm hfc0; omega
  have ht3_b : t3 ≤ 20 * S ^ 2 := by
    have hs : fieldsCost ([] : List Word) + body.length + fieldsCost [wheel] + 10 ≤ S := by
      simp [fieldsCost, hwh_len]; omega
    have hsq := Nat.mul_le_mul_left 20 (Nat.pow_le_pow_left hs 2)
    clear * - ht3 hsq hfc0; omega
  have ht4_b : t4 ≤ 6001 * S ^ 3 := by
    have : fieldsCost [body, wheel] ≤ S := by simp [fieldsCost, hwh_len]; omega
    clear * - ht4 this h2S1; omega
  have ht5_b : t5 ≤ 3000000 * (U + 1) * S ^ 3 + 2 * S := by
    have hfc_b : 2 * fieldsCost [body] + 1 ≤ 2 * S := by simp [fieldsCost]; omega
    have h5u : 5 * U + 10 ≤ 500000 * S ^ 3 := by omega
    have hstep : (3 * U + 4) + 1 + (2 * (U + 2) + 2500000 * S ^ 3 + 1) ≤ 3000000 * S ^ 3 := by
      clear * - h5u; omega
    have hm := Nat.mul_le_mul_left (U + 1) hstep
    dsimp only [U] at ht5 hm
    rw [Nat.mul_left_comm (body.length + 1) 3000000 (S ^ 3), ← Nat.mul_assoc] at hm
    change t5 ≤ 3000000 * (body.length + 1) * S ^ 3 + 2 * S
    clear * - ht5 hfc_b hm; omega
  have ht6_b : t6 ≤ 30000 * S ^ 2 + 2 * S + 1 := by
    have : fieldsCost [body, wheel] ≤ S := by simp [fieldsCost, hwh_len]; omega
    clear * - ht6 this; omega
  have ht7_b : t7 ≤ 40 * S ^ 3 := by
    have hpf_le : pf.length ≤ 6 * U + 20 := by
      have hc := packFields_cost_le [[], [], [], toksP]
      rw [hpf_eq] at hc
      simp [fieldsCost] at hc; omega
    have hp2_le : (packFields [[], [], toksP]).length ≤ 6 * U + 12 := by
      have hc := packFields_cost_le [[], [], toksP]
      simp [fieldsCost] at hc; omega
    have hp1_le : (packFields [[], toksP]).length ≤ 6 * U + 8 := by
      have hc := packFields_cost_le [[], toksP]
      simp [fieldsCost] at hc; omega
    have hen_le : (encField toksP).length ≤ 6 * U + 1 := by simp [encField_length]; omega
    have hs : fieldsCost dropPre + toksP.length + 10 ≤ S := by
      simp [dropPre, fieldsCost, hwh_len]; omega
    exact mul_pow_le ht7 hs
  exact ⟨t1 + (t2 + (t3 + (t4 + (t5 + (t6 + t7))))), M7,
    by clear * - hS1 hS2 hS3 hS_S3 h1000S2 h2S1 ht1_b ht2_b ht3_b ht4_b ht5_b ht6_b ht7_b; omega,
    execComp e1 (execComp e2 (execComp e3 (execComp e4 (execComp e5 (execComp e6 e7)))))⟩

attribute [irreducible] uLexBodyBlock

/-- Tokenization block converting `[xs, SATCertificate.encodeBody f]` into
`[xs, packFields ((SATCertificate.bodyTokens f).reverse.map tokWord)]` for arbitrary left-stack `L`. -/
def uLexBlock : Block 1 :=
  acrossFields1_irred 1 uLexBodyBlock

/-- `uLexBlock` has strictly positive instruction block length. -/
theorem uLexBlock_len_pos : 0 < uLexBlock.len :=
  acrossFields1_irred_len_pos 1 uLexBodyBlock

/-- Execution specification for `uLexBlock` producing the packed reversed RPN token stream in quartic time. -/
theorem uLexBlock_exec {p : Program} {n : Nat} (f : FiniteSearch.Formula n)
    (xs : Word) (hxs_le : (SATCertificate.encodeBody f).length ≤ xs.length)
    {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed uLexBlock p base exits) (L : List Symbol) (M : Nat) :
    let S := xs.length + 14
    ∃ t M', t ≤ 4000000000000 * S ^ 4 ∧
      Executes (step p) (base, L, none,
        encodeFields [xs, SATCertificate.encodeBody f] ++ blanks M) t
        (exits 0, L, none,
          encodeFields [xs, packFields ((SATCertificate.bodyTokens f).reverse.map tokWord)] ++
            blanks M') := by
  dsimp only
  set S := xs.length + 14
  set Sb := 100 * ((SATCertificate.encodeBody f).length + 10)
  have hSb_le : Sb ≤ 100 * S := by omega
  have hxs_S : (SATCertificate.encodeBody f).length + 1 ≤ S := by omega
  have hS1 : 1 ≤ S := by omega
  have hS2 : S ≤ S ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) S
  have hS3 : S ^ 2 ≤ S ^ 3 := Nat.pow_le_pow_right hS1 (by decide)
  have hS4 : S ^ 3 ≤ S ^ 4 := Nat.pow_le_pow_right hS1 (by decide)
  have hSb3 : Sb ^ 3 ≤ 1000000 * S ^ 3 := by
    have h2 : Sb * Sb ≤ (100 * S) * (100 * S) := Nat.mul_le_mul hSb_le hSb_le
    have h3 : Sb * Sb * Sb ≤ (100 * S) * (100 * S) * (100 * S) := Nat.mul_le_mul h2 hSb_le
    have hL : Sb ^ 3 = Sb * Sb * Sb := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    have hC : (100 * S) * (100 * S) * (100 * S) = 1000000 * S ^ 3 := by
      rw [show (100 * S) * (100 * S) * (100 * S) = (100 * (100 * 100)) * (S * S * S) by ac_rfl,
        show 100 * (100 * 100) = 1000000 from rfl,
        show S ^ 3 = S * S * S by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]]
    omega
  have ha : Installed (acrossFields1_irred ([xs] : List Word).length uLexBodyBlock) p base exits := h
  obtain ⟨t, R', ht, ⟨M', hR'⟩, hex⟩ :=
    acrossFields1_irred_exec [xs] ha (L := L)
      (R := encodeFields [SATCertificate.encodeBody f] ++ blanks M)
      (P := fun R => ∃ M', R =
        encodeFields [packFields ((SATCertificate.bodyTokens f).reverse.map tokWord)] ++ blanks M')
      (Bnd := 3000000 * ((SATCertificate.encodeBody f).length + 1) * Sb ^ 3 + 100000 * Sb ^ 3)
      (fun {bB eB} hB => by
        obtain ⟨t0, M0, ht0, e0⟩ := uLexBodyBlock_exec f hB (leftStack [xs] L) M
        exact ⟨t0, _, ht0, ⟨M0, rfl⟩, by rw [entry_of_pos uLexBodyBlock_len_pos]; exact e0⟩)
  refine ⟨t, M', ?_, ?_⟩
  · have hm : ((SATCertificate.encodeBody f).length + 1) * Sb ^ 3 ≤ 1000000 * S ^ 4 := by
      have h1 := Nat.mul_le_mul hxs_S hSb3
      rwa [Nat.mul_left_comm S 1000000 (S ^ 3), ← Nat.pow_succ'] at h1
    have hfc : fieldsCost [xs] ≤ S := by simp [fieldsCost]; omega
    rw [Nat.mul_assoc 3000000] at ht
    clear * - ht hm hSb3 hfc hS1 hS2 hS3 hS4; omega
  · rw [hR'] at hex
    simp only [← List.append_assoc, ← encodeFields_append, List.singleton_append] at hex
    exact hex

attribute [irreducible] uLexBlock


/-! ## Section 2: Tseitin Clause Prefix, `TState`, and Elementary Gate-Arm Subroutines -/

/-! ### Section 1C: Clocked Tseitin CNF Fold (`tseitinFoldBlock`) -/

/-- Clause-stream prefix encoding `binClausesPref F` without the trailing formula terminator bit. -/
def binClausesPref : BinCNF → Word
  | [] => []
  | c :: cs => true :: encodeClauseBin c ++ binClausesPref cs

/-- Base identity `binClausesPref [] = []`. -/
@[simp] theorem binClausesPref_nil : binClausesPref [] = [] := rfl

/-- `binClausesPref` distributes cleanly over clause-list concatenation. -/
theorem binClausesPref_append (F G : BinCNF) :
    binClausesPref (F ++ G) = binClausesPref F ++ binClausesPref G := by
  induction F with
  | nil => rfl
  | cons c cs ih => simp [binClausesPref, ih, List.append_assoc]

/-- Exact relationship between `encodeFormulaBin F` and `binClausesPref F`: adding the final `false` terminator. -/
theorem encodeFormulaBin_eq_pref (F : BinCNF) :
    encodeFormulaBin F = binClausesPref F ++ [false] := by
  induction F with
  | nil => rfl
  | cons c cs ih => simp [encodeFormulaBin, binClausesPref, ih, List.append_assoc]

/-- Definitional unfolding of `natBinPrefix n` as `encField (natToBits n)`. -/
theorem natBinPrefix_eq_encField (n : Nat) :
    natBinPrefix n = encField (natToBits n) := rfl

private theorem flatMap_singleton_id (w : Word) : List.flatMap (fun b => [b]) w = w := by
  induction w with
  | nil => rfl
  | cons b bs ih => simp [ih]

/-- Exact clause-prefix expansion produced by `tseitinStep` on token `0` (constant `false`). -/
theorem tseitinStep_cls_0 (nv : Nat) (cls : BinCNF) :
    binClausesPref (cls ++ [[⟨2 * nv + 1, false⟩]]) =
      binClausesPref cls ++ [true, true, false, true, true] ++
        encField (natToBits nv) ++ [false] := by
  rw [binClausesPref_append]
  simp only [binClausesPref, encodeClauseBin, encodeLiteralBin, natBinPrefix_eq_encField,
    natToBits_succ_double, encField_cons_true, List.append_nil, List.cons_append,
    List.append_assoc]

/-- Exact clause-prefix expansion produced by `tseitinStep` on token `1` (negation). -/
theorem tseitinStep_cls_1 (a nv : Nat) (cls : BinCNF) :
    let t := 2 * nv + 1
    binClausesPref (cls ++ [[⟨t, true⟩, ⟨a, true⟩], [⟨t, false⟩, ⟨a, false⟩]]) =
      binClausesPref cls ++
        ([true, true, true, true, true] ++ encField (natToBits nv) ++
          [true, true] ++ encField (natToBits a) ++ [false]) ++
        ([true, true, false, true, true] ++ encField (natToBits nv) ++
          [true, false] ++ encField (natToBits a) ++ [false]) := by
  dsimp only
  rw [binClausesPref_append]
  simp only [binClausesPref, encodeClauseBin, encodeLiteralBin, natBinPrefix_eq_encField,
    natToBits_succ_double, encField_cons_true, List.append_nil, List.nil_append, List.cons_append,
    List.append_assoc]

/-- Exact clause-prefix expansion produced by `tseitinStep` on token `2` (conjunction). -/
theorem tseitinStep_cls_2 (a b nv : Nat) (cls : BinCNF) :
    let t := 2 * nv + 1
    binClausesPref (cls ++ [[⟨t, false⟩, ⟨a, true⟩], [⟨t, false⟩, ⟨b, true⟩],
        [⟨t, true⟩, ⟨a, false⟩, ⟨b, false⟩]]) =
      binClausesPref cls ++
        ([true, true, false, true, true] ++ encField (natToBits nv) ++
          [true, true] ++ encField (natToBits a) ++ [false]) ++
        ([true, true, false, true, true] ++ encField (natToBits nv) ++
          [true, true] ++ encField (natToBits b) ++ [false]) ++
        ([true, true, true, true, true] ++ encField (natToBits nv) ++
          [true, false] ++ encField (natToBits a) ++
          [true, false] ++ encField (natToBits b) ++ [false]) := by
  dsimp only
  rw [binClausesPref_append]
  simp only [binClausesPref, encodeClauseBin, encodeLiteralBin, natBinPrefix_eq_encField,
    natToBits_succ_double, encField_cons_true, List.append_nil, List.nil_append, List.cons_append,
    List.append_assoc]

/-- Subroutine appending field `k_pre` onto the end of the final field (`k_pre + 1 + k_mid`). -/
def rawAppendField (k_pre k_mid : Nat) : Block 1 :=
  mapScanIrred k_pre k_mid (fun b => [b])

/-- `rawAppendField` has strictly positive instruction length. -/
theorem rawAppendField_len_pos (k_pre k_mid : Nat) :
    0 < (rawAppendField k_pre k_mid).len :=
  mapScanIrred_len_pos k_pre k_mid (fun b => [b])

/-- Execution specification for `rawAppendField` in quadratic steps. -/
theorem rawAppendField_exec {p : Program} (pre mid : List Word) (w dst : Word)
    {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (rawAppendField pre.length mid.length) p base exits)
    (L : List Symbol) (M : Nat) :
    let S := fieldsCost pre + fieldsCost mid + w.length + dst.length + 10
    ∃ t M', t ≤ 2 * fieldsCost pre + 20 * S ^ 2 ∧
      Executes (step p) (base, L, none,
          encodeFields (pre ++ w :: (mid ++ [dst])) ++ blanks M) t
        (exits 0, L, none,
          encodeFields (pre ++ w :: (mid ++ [dst ++ w])) ++ blanks M') := by
  dsimp only
  set S := fieldsCost pre + fieldsCost mid + w.length + dst.length + 10
  unfold rawAppendField at h
  obtain ⟨t, M', ht, ex⟩ := mapScanIrred_exec pre mid (fun b => [b]) w dst rfl rfl h L M
  rw [flatMap_singleton_id] at ex
  have hmax : max ([false] : Word).length ([true] : Word).length + 1 = 2 := rfl
  rw [hmax] at ht
  have hS10 : 10 ≤ S := by omega
  have hm := Nat.mul_le_mul (show w.length + 1 ≤ S by omega)
    (show 2 * w.length + 2 * fieldsCost mid + 2 * (dst.length + w.length * 2) + 3 * 2 + 16 ≤
      20 * S by omega)
  rw [Nat.mul_left_comm S 20 S, ← Nat.pow_two] at hm
  exact ⟨t, M', by clear * - ht hm; omega, ex⟩

attribute [irreducible] rawAppendField

/-- Subroutine appending a Tseitin literal referencing `nv` onto the clause accumulator field. -/
def appendNewLit (k_nv k_mid : Nat) (pos : Bool) : Block 1 :=
  (appendConstIrred (k_nv + 1 + k_mid) [true, pos, true, true]).seq
    (appendEncFieldEnd k_nv k_mid)

/-- `appendNewLit` has strictly positive instruction length. -/
theorem appendNewLit_len_pos (k_nv k_mid : Nat) (pos : Bool) :
    0 < (appendNewLit k_nv k_mid pos).len := by
  simp [appendNewLit, appendConstIrred_len_pos]

/-- Execution specification for `appendNewLit` in quadratic steps. -/
theorem appendNewLit_exec {p : Program} (pre : List Word) (nvW : Word) (mid : List Word)
    (acc : Word) (pos : Bool) {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (appendNewLit pre.length mid.length pos) p base exits)
    (L : List Symbol) (M : Nat) :
    let S := fieldsCost pre + nvW.length + fieldsCost mid + acc.length + 14
    ∃ t M', t ≤ 4 * fieldsCost pre + 25 * S ^ 2 ∧
      Executes (step p) (base, L, none,
          encodeFields (pre ++ nvW :: mid ++ [acc]) ++ blanks M) t
        (exits 0, L, none, encodeFields (pre ++ nvW :: mid ++
          [acc ++ [true, pos, true, true] ++ encField nvW]) ++ blanks M') := by
  dsimp only
  set S := fieldsCost pre + nvW.length + fieldsCost mid + acc.length + 14
  unfold appendNewLit at h
  have i1 := sl h; have i2 := h.seq_right
  have hk : (pre ++ nvW :: mid).length = pre.length + 1 + mid.length := by
    simp [List.length_append]; omega
  obtain ⟨t1, M1, ht1, e1⟩ := appendConstIrred_exec (pre ++ nvW :: mid) acc
    [true, pos, true, true] hk i1 L M
  rw [exits1_app, entry_of_pos (appendEncFieldEnd_len_pos pre.length mid.length)] at e1
  rw [show (pre ++ nvW :: mid) ++ [acc ++ [true, pos, true, true]] =
    pre ++ nvW :: mid ++ [acc ++ [true, pos, true, true]] from rfl] at e1
  obtain ⟨t2, M2, ht2, e2⟩ := appendEncFieldEnd_exec pre nvW mid (acc ++ [true, pos, true, true]) i2 L M1
  have hfc1 : fieldsCost (pre ++ nvW :: mid) = fieldsCost pre + nvW.length + 2 + fieldsCost mid := by
    rw [fc_app]; simp [fieldsCost]; omega
  have hS1 : 1 ≤ S := by omega
  have hS2 : S ≤ S ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) S
  have ht1_b : t1 ≤ 3 * S := by rw [hfc1] at ht1; simp at ht1; omega
  have ht2_b : t2 ≤ 4 * fieldsCost pre + 20 * S ^ 2 := by
    have hpre_le : fieldsCost pre ≤ fieldsCost pre := le_refl _
    have hms : fieldsCost pre + nvW.length + fieldsCost mid +
        (acc ++ [true, pos, true, true]).length + 10 ≤ S := by simp; omega
    exact scale_add_sq_le ht2 hpre_le hms
  exact ⟨t1 + t2, M2, by clear * - ht1_b ht2_b hS2; omega,
    by simpa [List.append_assoc] using execComp e1 e2⟩

attribute [irreducible] appendNewLit

/-- Subroutine appending an existing-variable literal onto the clause accumulator field. -/
def appendOldLit (k_v k_mid : Nat) (pos : Bool) : Block 1 :=
  (appendConstIrred (k_v + 1 + k_mid) [true, pos]).seq (appendEncFieldEnd k_v k_mid)

/-- `appendOldLit` has strictly positive instruction length. -/
theorem appendOldLit_len_pos (k_v k_mid : Nat) (pos : Bool) :
    0 < (appendOldLit k_v k_mid pos).len := by
  simp [appendOldLit, appendConstIrred_len_pos]

/-- Execution specification for `appendOldLit` in quadratic steps. -/
theorem appendOldLit_exec {p : Program} (pre : List Word) (vW : Word) (mid : List Word)
    (acc : Word) (pos : Bool) {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (appendOldLit pre.length mid.length pos) p base exits)
    (L : List Symbol) (M : Nat) :
    let S := fieldsCost pre + vW.length + fieldsCost mid + acc.length + 12
    ∃ t M', t ≤ 4 * fieldsCost pre + 25 * S ^ 2 ∧
      Executes (step p) (base, L, none,
          encodeFields (pre ++ vW :: mid ++ [acc]) ++ blanks M) t
        (exits 0, L, none, encodeFields (pre ++ vW :: mid ++
          [acc ++ [true, pos] ++ encField vW]) ++ blanks M') := by
  dsimp only
  set S := fieldsCost pre + vW.length + fieldsCost mid + acc.length + 12
  unfold appendOldLit at h
  have i1 := sl h; have i2 := h.seq_right
  have hk : (pre ++ vW :: mid).length = pre.length + 1 + mid.length := by
    simp [List.length_append]; omega
  obtain ⟨t1, M1, ht1, e1⟩ := appendConstIrred_exec (pre ++ vW :: mid) acc
    [true, pos] hk i1 L M
  rw [exits1_app, entry_of_pos (appendEncFieldEnd_len_pos pre.length mid.length)] at e1
  rw [show (pre ++ vW :: mid) ++ [acc ++ [true, pos]] =
    pre ++ vW :: mid ++ [acc ++ [true, pos]] from rfl] at e1
  obtain ⟨t2, M2, ht2, e2⟩ := appendEncFieldEnd_exec pre vW mid (acc ++ [true, pos]) i2 L M1
  have hfc1 : fieldsCost (pre ++ vW :: mid) = fieldsCost pre + vW.length + 2 + fieldsCost mid := by
    rw [fc_app]; simp [fieldsCost]; omega
  have hS1 : 1 ≤ S := by omega
  have hS2 : S ≤ S ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) S
  have ht1_b : t1 ≤ 3 * S := by rw [hfc1] at ht1; simp at ht1; omega
  have ht2_b : t2 ≤ 4 * fieldsCost pre + 20 * S ^ 2 := by
    have hpre_le : fieldsCost pre ≤ fieldsCost pre := le_refl _
    have hms : fieldsCost pre + vW.length + fieldsCost mid +
        (acc ++ [true, pos]).length + 10 ≤ S := by simp; omega
    exact scale_add_sq_le ht2 hpre_le hms
  exact ⟨t1 + t2, M2, by clear * - ht1_b ht2_b hS2; omega,
    by simpa [List.append_assoc] using execComp e1 e2⟩

attribute [irreducible] appendOldLit

/-- Sequential two-way branch composition preserves strictly positive block length. -/
theorem seq2_len_pos {m : Nat} {A : Block 2} {B C : Block m} (hA : 0 < A.len) :
    0 < (A.seq2 B C).len := by
  simp only [Block.seq2_len]
  exact Nat.add_pos_left (Nat.add_pos_left hA _) _

/-- Linear-plus-quadratic time bound rescaling lemma with explicit constant factor check. -/
theorem scale_sq_mul (c R : Nat) {t fc B B_fc S K M : Nat}
    (ht : t ≤ K * fc + M * B ^ 2) (h1 : fc ≤ B_fc) (h2 : B ≤ c * S)
    (hR : M * c ^ 2 ≤ R) : t ≤ K * B_fc + R * S ^ 2 := by
  have hs := scale_add_sq_le ht h1 h2
  have h3 : M * (c * S) ^ 2 = (M * c ^ 2) * S ^ 2 := by rw [Nat.mul_pow, ← Nat.mul_assoc]
  have h4 := Nat.mul_le_mul_right (S ^ 2) hR
  omega

private theorem scale_sq_one (R : Nat) {t fc B B_fc S K M : Nat}
    (ht : t ≤ K * fc + M * B ^ 2) (h1 : fc ≤ B_fc) (h2 : B ≤ S)
    (hR : M ≤ R) : t ≤ K * B_fc + R * S ^ 2 := by
  have hs := scale_add_sq_le ht h1 h2
  have h4 := Nat.mul_le_mul_right (S ^ 2) hR
  omega

/-- Cubic time bound rescaling lemma with explicit constant factor check. -/
theorem scale_cube_mul (c R : Nat) {t B S M : Nat}
    (ht : t ≤ M * B ^ 3) (h2 : B ≤ c * S) (hR : M * c ^ 3 ≤ R) :
    t ≤ R * S ^ 3 := by
  have hc := mul_pow_le ht h2
  have h3 : M * (c * S) ^ 3 = (M * c ^ 3) * S ^ 3 := by rw [Nat.mul_pow, ← Nat.mul_assoc]
  have h4 := Nat.mul_le_mul_right (S ^ 3) hR
  omega

/-- Any member word length is bounded by `fieldsCost` of the containing list. -/
theorem fc_mem_le {w : Word} {ws : List Word} (hw : w ∈ ws) :
    w.length ≤ fieldsCost ws := by
  induction ws with
  | nil => cases hw
  | cons x xs ih =>
      simp only [fieldsCost, List.mem_cons] at hw ⊢
      rcases hw with rfl | hx
      · omega
      · have := ih hx; omega

/-- `fieldsCost` is monotone with respect to list prefixing. -/
theorem fc_left_le (a b : List Word) : fieldsCost a ≤ fieldsCost (a ++ b) := by
  rw [fc_app]; omega

/-- `fieldsCost` is monotone with respect to list suffixing. -/
theorem fc_right_le (a b : List Word) : fieldsCost b ≤ fieldsCost (a ++ b) := by
  rw [fc_app]; omega

private theorem fc_mid_le (a b c : List Word) : fieldsCost b ≤ fieldsCost (a ++ b ++ c) := by
  rw [fc_app, fc_app]; omega

private theorem fc_cons (a : Word) (bs : List Word) :
    fieldsCost (a :: bs) = a.length + 2 + fieldsCost bs := rfl

/-- Closed form for `fieldsCost` of a one-element word list. -/
theorem fc_1 (a : Word) : fieldsCost [a] = a.length + 2 := rfl

/-- Closed form for `fieldsCost` of a two-element word list. -/
theorem fc_2 (a b : Word) : fieldsCost [a, b] = a.length + b.length + 4 := by
  simp [fieldsCost]; omega

/-- Closed form for `fieldsCost` of a three-element word list. -/
theorem fc_3 (a b c : Word) :
    fieldsCost [a, b, c] = a.length + b.length + c.length + 6 := by
  simp [fieldsCost]; omega

/-- Closed form for `fieldsCost` of a four-element word list. -/
theorem fc_4 (a b c d : Word) :
    fieldsCost [a, b, c, d] = a.length + b.length + c.length + d.length + 8 := by
  simp [fieldsCost]; omega

/-- Binary representation length grows by at most `1` under successor. -/
theorem natToBits_succ_length_le (n : Nat) :
    (natToBits (n + 1)).length ≤ (natToBits n).length + 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have h2k : k + k = 2 * k := by omega
        rw [h2k, natToBits_succ_double, natToBits_double]
        cases k <;> simp
      · have h1 : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
        rw [h1, natToBits_double, natToBits_succ_double]
        simp only [Nat.succ_ne_zero, ↓reduceIte, List.length_cons]
        have hk : k < 2 * k + 1 := by omega
        have ih' := ih k hk
        omega

/-- No-op branch normalizing the working stack for underflowing unary/binary operators. -/
def tseitinNoopArm (k_tail : Nat) : Block 1 :=
  (copyFieldEnd 10 k_tail).seq
    ((pushFieldIrred (12 + k_tail)).seq
      ((copyFieldEnd 5 (7 + k_tail)).seq
        ((copyFieldEnd 7 (6 + k_tail)).seq (pack4FromEndBlock (11 + k_tail)))))

/-- `tseitinNoopArm` has strictly positive instruction length. -/
theorem tseitinNoopArm_len_pos (k_tail : Nat) : 0 < (tseitinNoopArm k_tail).len := by
  simp [tseitinNoopArm, copyFieldEnd_len_pos]

/-- Execution specification for `tseitinNoopArm` repackaging unchanged `TState` fields. -/
theorem tseitinNoopArm_exec {p : Program} (S : Nat) (pre5 : List Word) (hpre5 : pre5.length = 5)
    (nvW p3 clsP : Word) (mid2 : List Word) (hmid2 : mid2.length = 2) (remTail : Word)
    (tailPre : List Word) (hS : fieldsCost (pre5 ++ nvW :: p3 :: clsP :: mid2 ++
      remTail :: tailPre) + 20 ≤ S)
    {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (tseitinNoopArm tailPre.length) p base exits) (L : List Symbol) (M : Nat) :
    let pre := pre5 ++ nvW :: p3 :: clsP :: mid2 ++ remTail :: tailPre
    ∃ t M', t ≤ 700000 * S ^ 3 ∧
      Executes (step p) (base, L, none, encodeFields pre ++ blanks M) t
        (exits 0, L, none, encodeFields [packFields [remTail, [], nvW, clsP]] ++ blanks M') := by
  dsimp only
  set pre := pre5 ++ nvW :: p3 :: clsP :: mid2 ++ remTail :: tailPre
  have hpre_len : pre.length = 11 + tailPre.length := by
    simp [pre, hpre5, hmid2, List.length_append]; omega
  have hS20 : 20 ≤ S := by clear * - hS; omega
  have hS1 : 1 ≤ S := by clear * - hS20; omega
  have hS2 : S ≤ S ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) S
  have hS3 : S ^ 2 ≤ S ^ 3 := Nat.pow_le_pow_right hS1 (by decide)
  have hfc_pre : fieldsCost pre ≤ S := by clear * - hS; omega
  have h_rem : remTail.length ≤ S := Nat.le_trans (fc_mem_le (by simp [pre])) hfc_pre
  have h_nv : nvW.length ≤ S := Nat.le_trans (fc_mem_le (by simp [pre])) hfc_pre
  have h_cls : clsP.length ≤ S := Nat.le_trans (fc_mem_le (by simp [pre])) hfc_pre
  have h_p3 : p3.length ≤ S := Nat.le_trans (fc_mem_le (by simp [pre])) hfc_pre
  have h_mid2 : fieldsCost mid2 ≤ S := by
    have h1 := fc_mid_le (pre5 ++ [nvW, p3, clsP]) mid2 (remTail :: tailPre)
    have h2 : pre = (pre5 ++ [nvW, p3, clsP]) ++ mid2 ++ (remTail :: tailPre) := by
      simp [pre, List.append_assoc]
    rw [← h2] at h1; exact Nat.le_trans h1 hfc_pre
  have h_tail : fieldsCost tailPre ≤ S := by
    have h1 := fc_right_le (pre5 ++ nvW :: p3 :: clsP :: mid2 ++ [remTail]) tailPre
    have h2 : pre = (pre5 ++ nvW :: p3 :: clsP :: mid2 ++ [remTail]) ++ tailPre := by
      simp [pre, List.append_assoc]
    rw [← h2] at h1; exact Nat.le_trans h1 hfc_pre
  have h_fc10 : fieldsCost (pre5 ++ nvW :: p3 :: clsP :: mid2) ≤ S := by
    have h1 := fc_left_le (pre5 ++ nvW :: p3 :: clsP :: mid2) (remTail :: tailPre)
    have h2 : pre = (pre5 ++ nvW :: p3 :: clsP :: mid2) ++ (remTail :: tailPre) := by
      simp [pre, List.append_assoc]
    rw [← h2] at h1; exact Nat.le_trans h1 hfc_pre
  have h_fc5 : fieldsCost pre5 ≤ S := by
    have h1 := fc_left_le pre5 (nvW :: p3 :: clsP :: mid2 ++ remTail :: tailPre)
    have h2 : pre = pre5 ++ (nvW :: p3 :: clsP :: mid2 ++ remTail :: tailPre) := by
      simp [pre, List.append_assoc]
    rw [← h2] at h1; exact Nat.le_trans h1 hfc_pre
  have h_fc7 : fieldsCost (pre5 ++ [nvW, p3]) ≤ S := by
    have h1 := fc_left_le (pre5 ++ [nvW, p3]) (clsP :: mid2 ++ remTail :: tailPre)
    have h2 : pre = (pre5 ++ [nvW, p3]) ++ (clsP :: mid2 ++ remTail :: tailPre) := by
      simp [pre, List.append_assoc]
    rw [← h2] at h1; exact Nat.le_trans h1 hfc_pre
  unfold tseitinNoopArm at h
  have i1 := sl h; have i2 := sl h.seq_right; have i3 := sl h.seq_right.seq_right
  have i4 := sl h.seq_right.seq_right.seq_right
  have i5 := h.seq_right.seq_right.seq_right.seq_right
  have hc10 : (pre5 ++ nvW :: p3 :: clsP :: mid2).length = 10 := by simp [hpre5, hmid2]
  rw [show pre = (pre5 ++ nvW :: p3 :: clsP :: mid2) ++ remTail :: tailPre by
    simp [pre, List.append_assoc]]
  obtain ⟨t1, M1, ht1, e1⟩ := copyFieldEnd_exec (pre5 ++ nvW :: p3 :: clsP :: mid2) remTail
    tailPre (by rw [hc10]; exact i1) L M
  rw [exits1_app, entry_seq, entry_of_pos (pushFieldIrred_len_pos (12 + tailPre.length))] at e1
  rw [show (pre5 ++ nvW :: p3 :: clsP :: mid2) ++ remTail :: tailPre ++ [remTail] =
    pre ++ [remTail] by simp [pre, List.append_assoc]] at e1
  obtain ⟨t2, M2, ht2, e2⟩ := pushFieldIrred_exec (pre ++ [remTail])
    (by simp [hpre_len]; omega) i2 L M1
  rw [exits1_app, entry_seq, entry_of_pos (copyFieldEnd_len_pos 5 (7 + tailPre.length))] at e2
  have hm5 : ([p3, clsP] ++ mid2 ++ remTail :: tailPre ++ [remTail, []] : List Word).length =
      7 + tailPre.length := by simp [hmid2]; omega
  rw [show (pre ++ [remTail]) ++ [[]] =
    pre5 ++ nvW :: ([p3, clsP] ++ mid2 ++ remTail :: tailPre ++ [remTail, []]) by
    simp [pre, List.append_assoc]] at e2
  obtain ⟨t3, M3, ht3, e3⟩ := copyFieldEnd_exec pre5 nvW
    ([p3, clsP] ++ mid2 ++ remTail :: tailPre ++ [remTail, []])
    (by rw [hpre5, hm5]; exact i3) L M2
  rw [exits1_app, entry_seq, entry_of_pos (copyFieldEnd_len_pos 7 (6 + tailPre.length))] at e3
  have hc7 : (pre5 ++ [nvW, p3]).length = 7 := by simp [hpre5]
  have hm7 : (mid2 ++ remTail :: tailPre ++ [remTail, [], nvW] : List Word).length =
      6 + tailPre.length := by simp [hmid2]; omega
  rw [show pre5 ++ nvW :: ([p3, clsP] ++ mid2 ++ remTail :: tailPre ++ [remTail, []]) ++ [nvW] =
    (pre5 ++ [nvW, p3]) ++ clsP :: (mid2 ++ remTail :: tailPre ++ [remTail, [], nvW]) by
    simp [List.append_assoc]] at e3
  obtain ⟨t4, M4, ht4, e4⟩ := copyFieldEnd_exec (pre5 ++ [nvW, p3]) clsP
    (mid2 ++ remTail :: tailPre ++ [remTail, [], nvW]) (by rw [hc7, hm7]; exact i4) L M3
  rw [exits1_app, entry_of_pos (pack4FromEndBlock_len_pos (11 + tailPre.length))] at e4
  rw [show (pre5 ++ [nvW, p3]) ++ clsP :: (mid2 ++ remTail :: tailPre ++ [remTail, [], nvW]) ++ [clsP] =
    pre ++ [remTail, [], nvW, clsP] by simp [pre, List.append_assoc]] at e4
  obtain ⟨t5, M5, ht5, e5⟩ := pack4FromEndBlock_exec pre remTail [] nvW clsP
    (by rw [hpre_len]; exact i5) L M4
  have ht1_b : t1 ≤ 4 * S + 80 * S ^ 2 := by
    have hm : fieldsCost (pre5 ++ nvW :: p3 :: clsP :: mid2) + remTail.length + fieldsCost tailPre + 10 ≤
        2 * S := by
      have h1 : fieldsCost ((pre5 ++ nvW :: p3 :: clsP :: mid2) ++ remTail :: tailPre) ≤ S := by
        simpa [pre, List.append_assoc] using hfc_pre
      rw [fc_app, fc_cons] at h1; clear * - h1 hS20; omega
    exact scale_sq_mul 2 80 ht1 h_fc10 hm (by decide)
  have ht2_b : t2 ≤ 5 * S := by
    rw [fc_app, fc_1] at ht2; clear * - ht2 hfc_pre h_rem hS20; omega
  have ht3_b : t3 ≤ 4 * S + 1620 * S ^ 2 := by
    have hm3 : fieldsCost pre5 + nvW.length +
        fieldsCost ([p3, clsP] ++ mid2 ++ remTail :: tailPre ++ [remTail, []]) + 10 ≤ 9 * S := by
      rw [fc_app, fc_app, fc_app, fc_2 p3 clsP, fc_cons, fc_2 remTail [], List.length_nil]
      clear * - h_fc5 h_nv h_p3 h_cls h_mid2 h_rem h_tail hS20; omega
    exact scale_sq_mul 9 1620 ht3 h_fc5 hm3 (by decide)
  have ht4_b : t4 ≤ 4 * S + 1280 * S ^ 2 := by
    have h_tail_fc : fieldsCost (mid2 ++ remTail :: tailPre ++ [remTail, [], nvW]) =
        fieldsCost mid2 + remTail.length + 2 + fieldsCost tailPre +
          (remTail.length + ([] : Word).length + nvW.length + 6) := by
      rw [fc_app, fc_app, fc_cons, fc_3 remTail [] nvW]; omega
    have hm4 : fieldsCost (pre5 ++ [nvW, p3]) + clsP.length +
        fieldsCost (mid2 ++ remTail :: tailPre ++ [remTail, [], nvW]) + 10 ≤ 8 * S := by
      rw [h_tail_fc, List.length_nil]; clear * - h_fc7 h_cls h_mid2 h_rem h_tail h_nv hS20; omega
    exact scale_sq_mul 8 1280 ht4 h_fc7 hm4 (by decide)
  have ht5_b : t5 ≤ 625000 * S ^ 3 := by
    have h4 : fieldsCost pre + fieldsCost [remTail, [], nvW, clsP] + 10 ≤ 5 * S := by
      rw [fc_4, List.length_nil]; clear * - hfc_pre h_rem h_nv h_cls hS20; omega
    exact scale_cube_mul 5 625000 ht5 h4 (by decide)
  exact ⟨t1 + (t2 + (t3 + (t4 + t5))), M5,
    by clear * - hS1 hS2 hS3 ht1_b ht2_b ht3_b ht4_b ht5_b; omega,
    execComp e1 (execComp e2 (execComp e3 (execComp e4 e5)))⟩

attribute [irreducible] tseitinNoopArm

/-- Subroutine pushing a fresh Tseitin wire index `2 * nv + 1` onto the Tseitin stack. -/
def pushNewTseitinStk (k_nv k_mid_nv k_stk k_mid_stk k_end : Nat) : Block 1 :=
  (pushFieldIrred k_end).seq
    ((appendConstIrred k_end [true, true]).seq
      ((appendEncFieldEnd k_nv k_mid_nv).seq (rawAppendField k_stk k_mid_stk)))

/-- `pushNewTseitinStk` has strictly positive instruction length. -/
theorem pushNewTseitinStk_len_pos (k1 k2 k3 k4 k5 : Nat) :
    0 < (pushNewTseitinStk k1 k2 k3 k4 k5).len := by
  simp [pushNewTseitinStk, pushFieldIrred_len_pos]

/-- Execution specification for `pushNewTseitinStk`. -/
theorem pushNewTseitinStk_exec {p : Program} (nv : Nat)
    (pre1 mid1 pre2 : List Word) (stk : Word) (mid2 all : List Word)
    (hall1 : all = pre1 ++ natToBits nv :: mid1) (hall2 : all = pre2 ++ stk :: mid2)
    {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (pushNewTseitinStk pre1.length mid1.length pre2.length mid2.length all.length)
      p base exits) (L : List Symbol) (M : Nat) :
    let S := fieldsCost all + 2 * (natToBits nv).length + stk.length + 16
    ∃ t M', t ≤ 4 * fieldsCost all + 170 * S ^ 2 ∧
      Executes (step p) (base, L, none, encodeFields all ++ blanks M) t
        (exits 0, L, none, encodeFields (all ++
          [encField (natToBits (2 * nv + 1)) ++ stk]) ++ blanks M') := by
  dsimp only
  set nvW := natToBits nv
  set S := fieldsCost all + 2 * nvW.length + stk.length + 16
  have hS1 : 1 ≤ S := by clear * -; omega
  have hS2 : S ≤ S ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) S
  have hfc1 : fieldsCost pre1 + nvW.length + fieldsCost mid1 ≤ fieldsCost all := by
    have h1 := fc_app pre1 (nvW :: mid1); rw [← hall1] at h1; simp [fieldsCost] at h1
    clear * - h1; omega
  have hfc2 : fieldsCost pre2 + stk.length + fieldsCost mid2 ≤ fieldsCost all := by
    have h1 := fc_app pre2 (stk :: mid2); rw [← hall2] at h1; simp [fieldsCost] at h1
    clear * - h1; omega
  unfold pushNewTseitinStk at h
  have i1 := sl h; have i2 := sl h.seq_right; have i3 := sl h.seq_right.seq_right
  have i4 := h.seq_right.seq_right.seq_right
  obtain ⟨t1, M1, ht1, e1⟩ := pushFieldIrred_exec all rfl i1 L M
  rw [exits1_app, entry_seq, entry_of_pos (appendConstIrred_len_pos all.length [true, true])] at e1
  obtain ⟨t2, M2, ht2, e2⟩ := appendConstIrred_exec all [] [true, true] rfl i2 L M1
  rw [exits1_app, entry_seq, entry_of_pos (appendEncFieldEnd_len_pos pre1.length mid1.length)] at e2
  rw [show all ++ [[] ++ [true, true]] = pre1 ++ nvW :: mid1 ++ [[true, true]] by
    rw [hall1]; simp [List.append_assoc]] at e2
  obtain ⟨t3, M3, ht3, e3⟩ := appendEncFieldEnd_exec pre1 nvW mid1 [true, true] i3 L M2
  rw [exits1_app, entry_of_pos (rawAppendField_len_pos pre2.length mid2.length)] at e3
  rw [show pre1 ++ nvW :: mid1 ++ [[true, true] ++ encField nvW] =
    pre2 ++ stk :: (mid2 ++ [[true, true] ++ encField nvW]) by
    rw [← hall1, hall2]; simp [List.append_assoc]] at e3
  obtain ⟨t4, M4, ht4, e4⟩ := rawAppendField_exec pre2 mid2 stk ([true, true] ++ encField nvW) i4 L M3
  have ht1_b : t1 ≤ 2 * S := by clear * - ht1; omega
  have ht2_b : t2 ≤ 2 * S := by
    simp only [List.length_nil, List.length_cons] at ht2; clear * - ht2; omega
  have ht3_b : t3 ≤ 4 * fieldsCost all + 20 * S ^ 2 := by
    have hm : fieldsCost pre1 + nvW.length + fieldsCost mid1 + ([true, true] : Word).length + 10 ≤ S := by
      simp only [List.length_cons, List.length_nil]; clear * - hfc1; omega
    exact scale_sq_one 20 ht3 (by clear * - hfc1; omega) hm (by decide)
  have ht4_b : t4 ≤ 2 * fieldsCost all + 80 * S ^ 2 := by
    have hm : fieldsCost pre2 + fieldsCost mid2 + stk.length +
        ([true, true] ++ encField nvW).length + 10 ≤ 2 * S := by
      simp only [List.length_append, List.length_cons, List.length_nil, encField_length]
      clear * - hfc2; omega
    exact scale_sq_mul 2 80 ht4 (by clear * - hfc2; omega) hm (by decide)
  refine ⟨t1 + (t2 + (t3 + t4)), M4, by clear * - hS1 hS2 ht1_b ht2_b ht3_b ht4_b; omega, ?_⟩
  have heq : [true, true] ++ encField nvW = encField (natToBits (2 * nv + 1)) := by
    simp [nvW, natToBits_succ_double, encField_cons_true]
  rw [show pre2 ++ stk :: (mid2 ++ [([true, true] ++ encField nvW) ++ stk]) =
    all ++ [encField (natToBits (2 * nv + 1)) ++ stk] by
    rw [← heq, hall2]; simp [List.append_assoc]] at e4
  exact execComp e1 (execComp e2 (execComp e3 e4))

attribute [irreducible] pushNewTseitinStk

/-- Subroutine appending a two-literal Tseitin clause `[⟨2 * nv + 1, p1⟩, ⟨v, p2⟩]` to `cls`. -/
def appendNewOldClause (k_nv k_mid_nv k_old k_mid_old k_end : Nat) (p1 p2 : Bool) : Block 1 :=
  (appendConstIrred k_end [true]).seq
    ((appendNewLit k_nv k_mid_nv p1).seq
      ((appendOldLit k_old k_mid_old p2).seq (appendConstIrred k_end [false])))

/-- `appendNewOldClause` has strictly positive instruction length. -/
theorem appendNewOldClause_len_pos (k1 k2 k3 k4 k5 : Nat) (p1 p2 : Bool) :
    0 < (appendNewOldClause k1 k2 k3 k4 k5 p1 p2).len := by
  simp [appendNewOldClause, appendConstIrred_len_pos]

/-- Execution specification for `appendNewOldClause`. -/
theorem appendNewOldClause_exec {p : Program}
    (pre1 : List Word) (nvW : Word) (mid1 : List Word)
    (pre2 : List Word) (oldW : Word) (mid2 all : List Word) (acc : Word) (p1 p2 : Bool)
    (hall1 : all = pre1 ++ nvW :: mid1) (hall2 : all = pre2 ++ oldW :: mid2)
    {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (appendNewOldClause pre1.length mid1.length pre2.length mid2.length all.length p1 p2)
      p base exits) (L : List Symbol) (M : Nat) :
    let S := fieldsCost all + nvW.length + oldW.length + acc.length + 20
    ∃ t M', t ≤ 8 * fieldsCost all + 210 * S ^ 2 ∧
      Executes (step p) (base, L, none, encodeFields (all ++ [acc]) ++ blanks M) t
        (exits 0, L, none, encodeFields (all ++
          [acc ++ [true, true, p1, true, true] ++ encField nvW ++ [true, p2] ++ encField oldW ++
            [false]]) ++ blanks M') := by
  dsimp only
  set S := fieldsCost all + nvW.length + oldW.length + acc.length + 20
  have hS1 : 1 ≤ S := by clear * -; omega
  have hS2 : S ≤ S ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) S
  have hfc1 : fieldsCost pre1 + nvW.length + fieldsCost mid1 ≤ fieldsCost all := by
    have h1 := fc_app pre1 (nvW :: mid1); rw [← hall1] at h1; simp [fieldsCost] at h1
    clear * - h1; omega
  have hfc2 : fieldsCost pre2 + oldW.length + fieldsCost mid2 ≤ fieldsCost all := by
    have h1 := fc_app pre2 (oldW :: mid2); rw [← hall2] at h1; simp [fieldsCost] at h1
    clear * - h1; omega
  unfold appendNewOldClause at h
  have i1 := sl h; have i2 := sl h.seq_right; have i3 := sl h.seq_right.seq_right
  have i4 := h.seq_right.seq_right.seq_right
  obtain ⟨t1, M1, ht1, e1⟩ := appendConstIrred_exec all acc [true] rfl i1 L M
  rw [exits1_app, entry_seq, entry_of_pos (appendNewLit_len_pos pre1.length mid1.length p1)] at e1
  rw [show all ++ [acc ++ [true]] = pre1 ++ nvW :: mid1 ++ [acc ++ [true]] by rw [hall1]] at e1
  obtain ⟨t2, M2, ht2, e2⟩ := appendNewLit_exec pre1 nvW mid1 (acc ++ [true]) p1 i2 L M1
  rw [exits1_app, entry_seq, entry_of_pos (appendOldLit_len_pos pre2.length mid2.length p2)] at e2
  set acc2 := (acc ++ [true]) ++ [true, p1, true, true] ++ encField nvW
  rw [show pre1 ++ nvW :: mid1 ++ [acc2] = pre2 ++ oldW :: mid2 ++ [acc2] by
    rw [← hall1, hall2]] at e2
  obtain ⟨t3, M3, ht3, e3⟩ := appendOldLit_exec pre2 oldW mid2 acc2 p2 i3 L M2
  rw [exits1_app, entry_of_pos (appendConstIrred_len_pos all.length [false])] at e3
  set acc3 := acc2 ++ [true, p2] ++ encField oldW
  rw [show pre2 ++ oldW :: mid2 ++ [acc3] = all ++ [acc3] by rw [← hall2]] at e3
  obtain ⟨t4, M4, ht4, e4⟩ := appendConstIrred_exec all acc3 [false] rfl i4 L M3
  have hacc2 : acc2.length ≤ acc.length + 2 * nvW.length + 6 := by
    simp [acc2, encField_length]; clear * -; omega
  have hacc3 : acc3.length ≤ acc.length + 2 * nvW.length + 2 * oldW.length + 9 := by
    simp [acc3, encField_length]; clear * - hacc2; omega
  have ht1_b : t1 ≤ 2 * S := by
    simp only [List.length_cons, List.length_nil] at ht1; clear * - ht1; omega
  have ht2_b : t2 ≤ 4 * fieldsCost all + 25 * S ^ 2 := by
    have hm : fieldsCost pre1 + nvW.length + fieldsCost mid1 + (acc ++ [true]).length + 14 ≤ S := by
      simp only [List.length_append, List.length_cons, List.length_nil]; clear * - hfc1; omega
    exact scale_sq_one 25 ht2 (by clear * - hfc1; omega) hm (by decide)
  have ht3_b : t3 ≤ 4 * fieldsCost all + 100 * S ^ 2 := by
    have hm : fieldsCost pre2 + oldW.length + fieldsCost mid2 + acc2.length + 12 ≤ 2 * S := by
      clear * - hfc2 hacc2; omega
    exact scale_sq_mul 2 100 ht3 (by clear * - hfc2; omega) hm (by decide)
  have ht4_b : t4 ≤ 8 * S := by
    simp only [List.length_cons, List.length_nil] at ht4; clear * - ht4 hacc3; omega
  refine ⟨t1 + (t2 + (t3 + t4)), M4, by clear * - hS1 hS2 ht1_b ht2_b ht3_b ht4_b; omega, ?_⟩
  simpa [acc3, acc2, List.append_assoc] using execComp e1 (execComp e2 (execComp e3 e4))

attribute [irreducible] appendNewOldClause

/-- Compiled Tseitin fold arm handling constant `false` token (`0`). -/
def tseitinZeroArm : Block 1 :=
  (copyFieldEnd 10 1).seq
    ((pushNewTseitinStk 5 7 3 9 13).seq
      ((pushFieldIrred 14).seq
        ((incBinAppendBlock 5 8).seq
          ((copyFieldEnd 7 7).seq
            ((appendConstIrred 15 [true]).seq
              ((appendNewLit 5 9 false).seq
                ((appendConstIrred 15 [false]).seq (pack4FromEndBlock 12))))))))

/-- `tseitinZeroArm` has strictly positive instruction length. -/
theorem tseitinZeroArm_len_pos : 0 < tseitinZeroArm.len := by
  simp [tseitinZeroArm, copyFieldEnd_len_pos]

/-- Execution specification for `tseitinZeroArm`. -/
theorem tseitinZeroArm_exec {p : Program} (S nv : Nat) (p0 remP p1 stkP p2 p3 clsP : Word)
    (remP' tokW remTail tl : Word)
    (hS : fieldsCost [p0, remP, p1, stkP, p2, natToBits nv, p3, clsP, remP', tokW, remTail, tl] +
      2 * (natToBits nv).length + 30 ≤ S)
    {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed tseitinZeroArm p base exits) (L : List Symbol) (M : Nat) :
    let pre := [p0, remP, p1, stkP, p2, natToBits nv, p3, clsP, remP', tokW, remTail, tl]
    ∃ t M', t ≤ 7000000 * S ^ 3 ∧
      Executes (step p) (base, L, none, encodeFields pre ++ blanks M) t
        (exits 0, L, none,
          encodeFields [packFields [remTail, encField (natToBits (2 * nv + 1)) ++ stkP,
            natToBits (nv + 1), clsP ++ [true, true, false, true, true] ++
              encField (natToBits nv) ++ [false]]] ++ blanks M') := by
  dsimp only
  set nvW := natToBits nv
  set pre := [p0, remP, p1, stkP, p2, nvW, p3, clsP, remP', tokW, remTail, tl]
  have hS30 : 30 ≤ S := by clear * - hS; omega
  have hS1 : 1 ≤ S := by clear * - hS30; omega
  have hS2 : S ≤ S ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) S
  have hS3 : S ^ 2 ≤ S ^ 3 := Nat.pow_le_pow_right hS1 (by decide)
  have hfc_pre : fieldsCost pre ≤ S := by clear * - hS; omega
  have h_rem : remTail.length ≤ S := Nat.le_trans (fc_mem_le (by simp [pre])) hfc_pre
  have h_stk : stkP.length ≤ S := Nat.le_trans (fc_mem_le (by simp [pre])) hfc_pre
  have h_nv : nvW.length ≤ S := Nat.le_trans (fc_mem_le (by simp [pre])) hfc_pre
  have h_cls : clsP.length ≤ S := Nat.le_trans (fc_mem_le (by simp [pre])) hfc_pre
  have h_tl : tl.length ≤ S := Nat.le_trans (fc_mem_le (by simp [pre])) hfc_pre
  have h_nv_len : (natToBits nv).length = nvW.length := rfl
  have h_nvw_2 : 2 * nvW.length + 30 ≤ S := by clear * - hS; omega
  have h_nv1 : (natToBits (nv + 1)).length ≤ S := by
    have := natToBits_succ_length_le nv; rw [h_nv_len] at this
    clear * - this h_nvw_2; omega
  have h_fc10 : fieldsCost [p0, remP, p1, stkP, p2, nvW, p3, clsP, remP', tokW] ≤ S :=
    Nat.le_trans (fc_left_le [p0, remP, p1, stkP, p2, nvW, p3, clsP, remP', tokW] [remTail, tl]) hfc_pre
  have h_fc5 : fieldsCost [p0, remP, p1, stkP, p2] ≤ S :=
    Nat.le_trans (fc_left_le [p0, remP, p1, stkP, p2] [nvW, p3, clsP, remP', tokW, remTail, tl]) hfc_pre
  have h_fc7 : fieldsCost [p0, remP, p1, stkP, p2, nvW, p3] ≤ S :=
    Nat.le_trans (fc_left_le [p0, remP, p1, stkP, p2, nvW, p3] [clsP, remP', tokW, remTail, tl]) hfc_pre
  have h_tail7 : fieldsCost [p3, clsP, remP', tokW, remTail, tl] ≤ S :=
    Nat.le_trans (fc_right_le [p0, remP, p1, stkP, p2, nvW] [p3, clsP, remP', tokW, remTail, tl]) hfc_pre
  have h_tail4 : fieldsCost [remP', tokW, remTail, tl] ≤ S :=
    Nat.le_trans (fc_right_le [p0, remP, p1, stkP, p2, nvW, p3, clsP] [remP', tokW, remTail, tl]) hfc_pre
  unfold tseitinZeroArm at h
  have i1 := sl h; have i2 := sl h.seq_right; have i3 := sl h.seq_right.seq_right
  have i4 := sl h.seq_right.seq_right.seq_right
  have i5 := sl h.seq_right.seq_right.seq_right.seq_right
  have i6 := sl h.seq_right.seq_right.seq_right.seq_right.seq_right
  have i7 := sl h.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right
  have i8 := sl h.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right
  have i9 := h.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right
  obtain ⟨t1, M1, ht1, e1⟩ := copyFieldEnd_exec
    [p0, remP, p1, stkP, p2, nvW, p3, clsP, remP', tokW] remTail [tl] i1 L M
  rw [exits1_app, entry_seq, entry_of_pos (pushNewTseitinStk_len_pos 5 7 3 9 13)] at e1
  rw [show ([p0, remP, p1, stkP, p2, nvW, p3, clsP, remP', tokW] ++ [remTail, tl] ++ [remTail]) =
    pre ++ [remTail] from rfl] at e1
  obtain ⟨t2, M2, ht2, e2⟩ := pushNewTseitinStk_exec nv [p0, remP, p1, stkP, p2]
    [p3, clsP, remP', tokW, remTail, tl, remTail] [p0, remP, p1] stkP
    [p2, nvW, p3, clsP, remP', tokW, remTail, tl, remTail] (pre ++ [remTail]) rfl rfl i2 L M1
  rw [exits1_app, entry_seq, entry_of_pos (pushFieldIrred_len_pos 14)] at e2
  set stk' := encField (natToBits (2 * nv + 1)) ++ stkP
  have hstk'_len : stk'.length ≤ 4 * S := by
    have h1 := natToBits_succ_double nv
    dsimp only [stk']
    rw [h1, encField_cons_true, List.length_append, List.length_append, List.length_cons,
      List.length_cons, List.length_nil, encField_length, h_nv_len]
    clear * - h_nv h_stk hS30; omega
  obtain ⟨t3, M3, ht3, e3⟩ := pushFieldIrred_exec ((pre ++ [remTail]) ++ [stk']) rfl i3 L M2
  rw [exits1_app, entry_seq, entry_of_pos (incBinAppendBlock_len_pos 5 8)] at e3
  rw [show ((pre ++ [remTail]) ++ [stk']) ++ [[]] =
    [p0, remP, p1, stkP, p2] ++ natToBits nv :: [p3, clsP, remP', tokW, remTail, tl, remTail, stk'] ++ [[]]
    from rfl] at e3
  obtain ⟨t4, M4, ht4, e4⟩ := incBinAppendBlock_exec [p0, remP, p1, stkP, p2]
    [p3, clsP, remP', tokW, remTail, tl, remTail, stk'] nv [] i4 L M3
  rw [exits1_app, entry_seq, entry_of_pos (copyFieldEnd_len_pos 7 7)] at e4
  set nv' := natToBits (nv + 1)
  rw [show [p0, remP, p1, stkP, p2] ++ natToBits nv :: [p3, clsP, remP', tokW, remTail, tl, remTail, stk'] ++
      [[] ++ nv'] =
    [p0, remP, p1, stkP, p2, nvW, p3] ++ clsP :: [remP', tokW, remTail, tl, remTail, stk', nv']
    from rfl] at e4
  obtain ⟨t5, M5, ht5, e5⟩ := copyFieldEnd_exec [p0, remP, p1, stkP, p2, nvW, p3] clsP
    [remP', tokW, remTail, tl, remTail, stk', nv'] i5 L M4
  rw [exits1_app, entry_seq, entry_of_pos (appendConstIrred_len_pos 15 [true])] at e5
  rw [show [p0, remP, p1, stkP, p2, nvW, p3] ++ clsP :: [remP', tokW, remTail, tl, remTail, stk', nv'] ++
      [clsP] = (pre ++ [remTail, stk', nv']) ++ [clsP] from rfl] at e5
  obtain ⟨t6, M6, ht6, e6⟩ := appendConstIrred_exec (pre ++ [remTail, stk', nv']) clsP [true] rfl i6 L M5
  rw [exits1_app, entry_seq, entry_of_pos (appendNewLit_len_pos 5 9 false)] at e6
  rw [show (pre ++ [remTail, stk', nv']) ++ [clsP ++ [true]] =
    [p0, remP, p1, stkP, p2] ++ nvW :: [p3, clsP, remP', tokW, remTail, tl, remTail, stk', nv'] ++
      [clsP ++ [true]] from rfl] at e6
  obtain ⟨t7, M7, ht7, e7⟩ := appendNewLit_exec [p0, remP, p1, stkP, p2] nvW
    [p3, clsP, remP', tokW, remTail, tl, remTail, stk', nv'] (clsP ++ [true]) false i7 L M6
  rw [exits1_app, entry_seq, entry_of_pos (appendConstIrred_len_pos 15 [false])] at e7
  set cls1 := clsP ++ [true] ++ [true, false, true, true] ++ encField nvW
  rw [show [p0, remP, p1, stkP, p2] ++ nvW :: [p3, clsP, remP', tokW, remTail, tl, remTail, stk', nv'] ++
      [cls1] = (pre ++ [remTail, stk', nv']) ++ [cls1] from rfl] at e7
  obtain ⟨t8, M8, ht8, e8⟩ := appendConstIrred_exec (pre ++ [remTail, stk', nv']) cls1 [false] rfl i8 L M7
  rw [exits1_app, entry_of_pos (pack4FromEndBlock_len_pos 12)] at e8
  rw [show (pre ++ [remTail, stk', nv']) ++ [cls1 ++ [false]] =
    pre ++ [remTail, stk', nv', cls1 ++ [false]] from rfl] at e8
  obtain ⟨t9, M9, ht9, e9⟩ := pack4FromEndBlock_exec pre remTail stk' nv' (cls1 ++ [false]) i9 L M8
  have hcls1_len : cls1.length ≤ clsP.length + 2 * nvW.length + 6 := by
    simp only [cls1, List.length_append, List.length_cons, List.length_nil, encField_length]
    clear * -; omega
  have hfc_pre1 : fieldsCost (pre ++ [remTail]) ≤ 3 * S := by
    rw [fc_app, fc_1]; clear * - hfc_pre h_rem hS30; omega
  have ht1_b : t1 ≤ 4 * S + 320 * S ^ 2 := by
    have hm : fieldsCost [p0, remP, p1, stkP, p2, nvW, p3, clsP, remP', tokW] +
        remTail.length + fieldsCost [tl] + 10 ≤ 4 * S := by
      rw [fc_1]; clear * - h_fc10 h_rem h_tl hS30; omega
    exact scale_sq_mul 4 320 ht1 h_fc10 hm (by decide)
  have ht2_b : t2 ≤ 4 * (3 * S) + 8330 * S ^ 2 := by
    have hm : fieldsCost (pre ++ [remTail]) + 2 * (natToBits nv).length + stkP.length + 16 ≤
        7 * S := by
      rw [h_nv_len]; clear * - hfc_pre1 h_nv h_stk hS30; omega
    exact scale_sq_mul 7 8330 ht2 hfc_pre1 hm (by decide)
  have ht3_b : t3 ≤ 15 * S := by
    rw [fc_app, fc_1] at ht3; clear * - ht3 hfc_pre1 hstk'_len hS30; omega
  have ht4_b : t4 ≤ 2 * S + 2430 * S ^ 2 := by
    have hm : fieldsCost [p0, remP, p1, stkP, p2] +
        fieldsCost [p3, clsP, remP', tokW, remTail, tl, remTail, stk'] + (natToBits nv).length +
        ([] : Word).length + 10 ≤ 9 * S := by
      rw [show [p3, clsP, remP', tokW, remTail, tl, remTail, stk'] =
        [p3, clsP, remP', tokW, remTail, tl] ++ [remTail, stk'] from rfl, fc_app, fc_2,
        List.length_nil, h_nv_len]
      clear * - h_fc5 h_tail7 h_rem hstk'_len h_nv hS30; omega
    exact scale_sq_mul 9 2430 ht4 h_fc5 hm (by decide)
  have ht5_b : t5 ≤ 4 * S + 2000 * S ^ 2 := by
    have hm : fieldsCost [p0, remP, p1, stkP, p2, nvW, p3] + clsP.length +
        fieldsCost [remP', tokW, remTail, tl, remTail, stk', nv'] + 10 ≤ 10 * S := by
      rw [show [remP', tokW, remTail, tl, remTail, stk', nv'] =
        [remP', tokW, remTail, tl] ++ [remTail, stk', nv'] from rfl, fc_app, fc_3]
      clear * - h_fc7 h_cls h_tail4 h_rem hstk'_len h_nv1 hS30; omega
    exact scale_sq_mul 10 2000 ht5 h_fc7 hm (by decide)
  have ht6_b : t6 ≤ 18 * S := by
    rw [fc_app, fc_3] at ht6; simp only [List.length_cons, List.length_nil] at ht6
    clear * - ht6 hfc_pre h_rem hstk'_len h_nv1 h_cls hS30; omega
  have ht7_b : t7 ≤ 4 * S + 3025 * S ^ 2 := by
    have hm : fieldsCost [p0, remP, p1, stkP, p2] + nvW.length +
        fieldsCost [p3, clsP, remP', tokW, remTail, tl, remTail, stk', nv'] +
        (clsP ++ [true]).length + 14 ≤ 11 * S := by
      rw [show [p3, clsP, remP', tokW, remTail, tl, remTail, stk', nv'] =
        [p3, clsP, remP', tokW, remTail, tl] ++ [remTail, stk', nv'] from rfl, fc_app, fc_3]
      simp only [List.length_append, List.length_cons, List.length_nil]
      clear * - h_fc5 h_nv h_tail7 h_rem hstk'_len h_nv1 h_cls hS30; omega
    exact scale_sq_mul 11 3025 ht7 h_fc5 hm (by decide)
  have ht8_b : t8 ≤ 24 * S := by
    rw [fc_app, fc_3] at ht8; simp only [List.length_cons, List.length_nil] at ht8
    clear * - ht8 hfc_pre h_rem hstk'_len h_nv1 hcls1_len h_cls h_nv hS30; omega
  have ht9_b : t9 ≤ 6655000 * S ^ 3 := by
    have h4 : fieldsCost pre + fieldsCost [remTail, stk', nv', cls1 ++ [false]] + 10 ≤ 11 * S := by
      rw [fc_4]; simp only [List.length_append, List.length_cons, List.length_nil]
      clear * - hfc_pre h_rem hstk'_len h_nv1 hcls1_len h_cls h_nv hS30; omega
    exact scale_cube_mul 11 6655000 ht9 h4 (by decide)
  refine ⟨t1 + (t2 + (t3 + (t4 + (t5 + (t6 + (t7 + (t8 + t9))))))), M9,
    by clear * - hS1 hS2 hS3 ht1_b ht2_b ht3_b ht4_b ht5_b ht6_b ht7_b ht8_b ht9_b; omega, ?_⟩
  have hpre_rw : [p0, remP, p1, stkP, p2, nvW, p3, clsP, remP', tokW] ++ [remTail, tl] = pre := rfl
  have hcls_eq : cls1 ++ [false] =
      clsP ++ [true, true, false, true, true] ++ encField nvW ++ [false] := by
    simp [cls1]
  rw [hpre_rw] at e1
  rw [hcls_eq] at e8 e9
  exact execComp e1 (execComp e2 (execComp e3 (execComp e4
    (execComp e5 (execComp e6 (execComp e7 (execComp e8 e9)))))))

attribute [irreducible] tseitinZeroArm

/-- Compiled Tseitin fold arm handling variable token (`v + 3`). -/
def tseitinVarArm : Block 1 :=
  (copyFieldEnd 10 1).seq
    ((pushFieldIrred 13).seq
      (((nonemptyBranchBlock 11 2).seq2
          (appendConstIrred 13 [false])
          ((appendConstIrred 13 [true, false]).seq (appendEncFieldEnd 11 1))).seq
        ((rawAppendField 3 9).seq
          ((copyFieldEnd 5 8).seq
            ((copyFieldEnd 7 7).seq (pack4FromEndBlock 12))))))

/-- `tseitinVarArm` has strictly positive instruction length. -/
theorem tseitinVarArm_len_pos : 0 < tseitinVarArm.len := by
  simp [tseitinVarArm, copyFieldEnd_len_pos]

/-- Execution specification for `tseitinVarArm`. -/
theorem tseitinVarArm_exec {p : Program} (S v : Nat) (p0 remP p1 stkP p2 nvW p3 clsP : Word)
    (remP' tokW remTail : Word)
    (hS : fieldsCost [p0, remP, p1, stkP, p2, nvW, p3, clsP, remP', tokW, remTail, natToBits v] +
      2 * (natToBits v).length + 30 ≤ S)
    {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed tseitinVarArm p base exits) (L : List Symbol) (M : Nat) :
    let pre := [p0, remP, p1, stkP, p2, nvW, p3, clsP, remP', tokW, remTail, natToBits v]
    ∃ t M', t ≤ 4000000 * S ^ 3 ∧
      Executes (step p) (base, L, none, encodeFields pre ++ blanks M) t
        (exits 0, L, none,
          encodeFields [packFields [remTail, encField (natToBits (2 * v)) ++ stkP, nvW, clsP]] ++
            blanks M') := by
  dsimp only
  set iW := natToBits v
  set pre := [p0, remP, p1, stkP, p2, nvW, p3, clsP, remP', tokW, remTail, iW]
  have hS30 : 30 ≤ S := by clear * - hS; omega
  have hS1 : 1 ≤ S := by clear * - hS30; omega
  have hS2 : S ≤ S ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) S
  have hS3 : S ^ 2 ≤ S ^ 3 := Nat.pow_le_pow_right hS1 (by decide)
  have hfc_pre : fieldsCost pre ≤ S := by clear * - hS; omega
  have h_rem : remTail.length ≤ S := Nat.le_trans (fc_mem_le (by simp [pre])) hfc_pre
  have h_stk : stkP.length ≤ S := Nat.le_trans (fc_mem_le (by simp [pre])) hfc_pre
  have h_nv : nvW.length ≤ S := Nat.le_trans (fc_mem_le (by simp [pre])) hfc_pre
  have h_cls : clsP.length ≤ S := Nat.le_trans (fc_mem_le (by simp [pre])) hfc_pre
  have h_iW : iW.length ≤ S := Nat.le_trans (fc_mem_le (by simp [pre])) hfc_pre
  have h_fc10 : fieldsCost [p0, remP, p1, stkP, p2, nvW, p3, clsP, remP', tokW] ≤ S :=
    Nat.le_trans (fc_left_le [p0, remP, p1, stkP, p2, nvW, p3, clsP, remP', tokW] [remTail, iW]) hfc_pre
  have h_fc11 : fieldsCost [p0, remP, p1, stkP, p2, nvW, p3, clsP, remP', tokW, remTail] ≤ S :=
    Nat.le_trans (fc_left_le [p0, remP, p1, stkP, p2, nvW, p3, clsP, remP', tokW, remTail] [iW]) hfc_pre
  have h_fc3 : fieldsCost [p0, remP, p1] ≤ S :=
    Nat.le_trans (fc_left_le [p0, remP, p1] [stkP, p2, nvW, p3, clsP, remP', tokW, remTail, iW]) hfc_pre
  have h_fc5 : fieldsCost [p0, remP, p1, stkP, p2] ≤ S :=
    Nat.le_trans (fc_left_le [p0, remP, p1, stkP, p2] [nvW, p3, clsP, remP', tokW, remTail, iW]) hfc_pre
  have h_fc7 : fieldsCost [p0, remP, p1, stkP, p2, nvW, p3] ≤ S :=
    Nat.le_trans (fc_left_le [p0, remP, p1, stkP, p2, nvW, p3] [clsP, remP', tokW, remTail, iW]) hfc_pre
  have h_tail4 : fieldsCost [p2, nvW, p3, clsP, remP', tokW, remTail, iW] ≤ S :=
    Nat.le_trans (fc_right_le [p0, remP, p1, stkP] [p2, nvW, p3, clsP, remP', tokW, remTail, iW]) hfc_pre
  have h_tail6 : fieldsCost [p3, clsP, remP', tokW, remTail, iW] ≤ S :=
    Nat.le_trans (fc_right_le [p0, remP, p1, stkP, p2, nvW] [p3, clsP, remP', tokW, remTail, iW]) hfc_pre
  have h_tail8 : fieldsCost [remP', tokW, remTail, iW] ≤ S :=
    Nat.le_trans (fc_right_le [p0, remP, p1, stkP, p2, nvW, p3, clsP] [remP', tokW, remTail, iW]) hfc_pre
  unfold tseitinVarArm at h
  have i1 := sl h; have i2 := sl h.seq_right
  have i3 := sl h.seq_right.seq_right; obtain ⟨iBr, iZ, iNZ⟩ := s2p i3
  have i4 := sl h.seq_right.seq_right.seq_right
  have i5 := sl h.seq_right.seq_right.seq_right.seq_right
  have i6 := sl h.seq_right.seq_right.seq_right.seq_right.seq_right
  have i7 := h.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right
  obtain ⟨t1, M1, ht1, e1⟩ := copyFieldEnd_exec
    [p0, remP, p1, stkP, p2, nvW, p3, clsP, remP', tokW] remTail [iW] i1 L M
  rw [exits1_app, entry_seq, entry_of_pos (pushFieldIrred_len_pos 13)] at e1
  obtain ⟨t2, M2, ht2, e2⟩ := pushFieldIrred_exec (pre ++ [remTail]) rfl i2 L M1
  rw [exits1_app, entry_seq,
    entry_of_pos (seq2_len_pos (nonemptyBranchBlock_len_pos 11 2))] at e2
  rw [show (pre ++ [remTail]) ++ [[]] =
    [p0, remP, p1, stkP, p2, nvW, p3, clsP, remP', tokW, remTail] ++ iW :: [remTail, []] from rfl] at e2
  set dst2 := encField (natToBits (2 * v))
  have ⟨t3, M3, ht3, e3⟩ : ∃ t3 M3, t3 ≤ 15 * S + 720 * S ^ 2 ∧
      Executes (step p)
        (base + (copyFieldEnd 10 1).len + (pushFieldIrred 13).len, L, none,
          encodeFields ([p0, remP, p1, stkP, p2, nvW, p3, clsP, remP', tokW, remTail] ++
            iW :: [remTail, []]) ++ blanks M2)
        t3
        (base + (copyFieldEnd 10 1).len + (pushFieldIrred 13).len +
          ((nonemptyBranchBlock 11 2).seq2 (appendConstIrred 13 [false])
            ((appendConstIrred 13 [true, false]).seq (appendEncFieldEnd 11 1))).len, L, none,
          encodeFields (pre ++ [remTail, dst2]) ++ blanks M3) := by
    obtain ⟨t3a, M3a, ht3a, e3a⟩ := nonemptyBranchBlock_exec
      [p0, remP, p1, stkP, p2, nvW, p3, clsP, remP', tokW, remTail] iW [remTail, []] iBr L M2
    have ht3a_b : t3a ≤ 6 * S + 400 * S ^ 2 := by
      have hm : fieldsCost [p0, remP, p1, stkP, p2, nvW, p3, clsP, remP', tokW, remTail] + iW.length +
          fieldsCost [remTail, []] + 10 ≤ 4 * S := by
        rw [fc_2, List.length_nil]; clear * - h_fc11 h_iW h_rem hS30; omega
      exact scale_sq_mul 4 400 ht3a h_fc11 hm (by decide)
    by_cases hv : v = 0
    · subst hv
      have hne : iW.isEmpty = true := by simp [iW]
      have hdst : dst2 = [false] := by simp [dst2, encField]
      rw [hne] at e3a
      simp only [ite_true, exits2_zero, entry_of_pos (appendConstIrred_len_pos 13 [false])] at e3a
      obtain ⟨tb, Mb, htb, eb⟩ := appendConstIrred_exec (pre ++ [remTail]) [] [false] rfl iZ L M3a
      rw [exits1_app, entry_seq, entry_of_pos (rawAppendField_len_pos 3 9)] at eb
      rw [show (pre ++ [remTail]) ++ [[] ++ [false]] = pre ++ [remTail, dst2] by
        simp [hdst]] at eb
      have htb_b : tb ≤ 5 * S := by
        rw [fc_app, fc_1] at htb
        simp only [List.length_cons, List.length_nil] at htb
        clear * - htb hfc_pre h_rem hS30; omega
      refine ⟨t3a + tb, Mb, by clear * - ht3a_b htb_b; omega, execComp e3a eb⟩
    · have hiW_ne : iW ≠ [] := by
        dsimp only [iW]; rw [natToBits_pos hv]; exact List.cons_ne_nil _ _
      have hne : iW.isEmpty = false := by
        cases h_eq : iW with | nil => exact absurd h_eq hiW_ne | cons _ _ => rfl
      have hdst : dst2 = [true, false] ++ encField iW := by
        dsimp only [dst2, iW]; rw [natToBits_double]; simp [hv, encField_cons_false]
      rw [hne] at e3a
      simp only [Bool.false_eq_true, ite_false, exits2_one,
        entry_seq, entry_of_pos (appendConstIrred_len_pos 13 [true, false])] at e3a
      have j1 := sl iNZ; have j2 := iNZ.seq_right
      obtain ⟨tb1, Mb1, htb1, eb1⟩ := appendConstIrred_exec (pre ++ [remTail]) [] [true, false] rfl
        j1 L M3a
      rw [exits1_app, entry_of_pos (appendEncFieldEnd_len_pos 11 1)] at eb1
      rw [show (pre ++ [remTail]) ++ [[] ++ [true, false]] =
        [p0, remP, p1, stkP, p2, nvW, p3, clsP, remP', tokW, remTail] ++
          iW :: [remTail] ++ [[true, false]] from rfl] at eb1
      obtain ⟨tb2, Mb2, htb2, eb2⟩ := appendEncFieldEnd_exec
        [p0, remP, p1, stkP, p2, nvW, p3, clsP, remP', tokW, remTail] iW
        [remTail] [true, false] j2 L Mb1
      rw [exits1_app, entry_seq, entry_of_pos (rawAppendField_len_pos 3 9)] at eb2
      rw [show [p0, remP, p1, stkP, p2, nvW, p3, clsP, remP', tokW, remTail] ++
          iW :: [remTail] ++ [[true, false] ++ encField iW] = pre ++ [remTail, dst2] by
        simp [pre, hdst]] at eb2
      have htb1_b : tb1 ≤ 5 * S := by
        rw [fc_app, fc_1] at htb1
        simp only [List.length_cons, List.length_nil] at htb1
        clear * - htb1 hfc_pre h_rem hS30; omega
      have htb2_b : tb2 ≤ 4 * S + 320 * S ^ 2 := by
        have hm : fieldsCost [p0, remP, p1, stkP, p2, nvW, p3, clsP, remP', tokW, remTail] +
            iW.length + fieldsCost [remTail] + ([true, false] : Word).length + 10 ≤
            4 * S := by
          rw [fc_1]; simp only [List.length_cons, List.length_nil]
          clear * - h_fc11 h_iW h_rem hS30; omega
        exact scale_sq_mul 4 320 htb2 h_fc11 hm (by decide)
      refine ⟨t3a + (tb1 + tb2), Mb2, by clear * - ht3a_b htb1_b htb2_b; omega,
        execComp e3a (execComp eb1 eb2)⟩
  rw [show pre ++ [remTail, dst2] =
    [p0, remP, p1] ++ stkP :: ([p2, nvW, p3, clsP, remP', tokW, remTail, iW, remTail] ++ [dst2])
    from rfl] at e3
  obtain ⟨t4, M4, ht4, e4⟩ := rawAppendField_exec [p0, remP, p1]
    [p2, nvW, p3, clsP, remP', tokW, remTail, iW, remTail] stkP dst2 i4 L M3
  rw [exits1_app, entry_seq, entry_of_pos (copyFieldEnd_len_pos 5 8)] at e4
  set stk' := dst2 ++ stkP
  rw [show [p0, remP, p1] ++ stkP :: ([p2, nvW, p3, clsP, remP', tokW, remTail, iW, remTail] ++
      [stk']) =
    [p0, remP, p1, stkP, p2] ++ nvW :: [p3, clsP, remP', tokW, remTail, iW, remTail, stk']
    from rfl] at e4
  obtain ⟨t5, M5, ht5, e5⟩ := copyFieldEnd_exec [p0, remP, p1, stkP, p2] nvW
    [p3, clsP, remP', tokW, remTail, iW, remTail, stk'] i5 L M4
  rw [exits1_app, entry_seq, entry_of_pos (copyFieldEnd_len_pos 7 7)] at e5
  rw [show [p0, remP, p1, stkP, p2] ++ nvW :: [p3, clsP, remP', tokW, remTail, iW, remTail, stk'] ++
      [nvW] =
    [p0, remP, p1, stkP, p2, nvW, p3] ++ clsP :: [remP', tokW, remTail, iW, remTail, stk', nvW]
    from rfl] at e5
  obtain ⟨t6, M6, ht6, e6⟩ := copyFieldEnd_exec [p0, remP, p1, stkP, p2, nvW, p3] clsP
    [remP', tokW, remTail, iW, remTail, stk', nvW] i6 L M5
  rw [exits1_app, entry_of_pos (pack4FromEndBlock_len_pos 12)] at e6
  rw [show [p0, remP, p1, stkP, p2, nvW, p3] ++ clsP :: [remP', tokW, remTail, iW, remTail, stk', nvW] ++
      [clsP] = pre ++ [remTail, stk', nvW, clsP] from rfl] at e6
  obtain ⟨t7, M7, ht7, e7⟩ := pack4FromEndBlock_exec pre remTail stk' nvW clsP i7 L M6
  have hdst2_len : dst2.length ≤ 2 * iW.length + 3 := by
    dsimp only [dst2, iW]
    rw [natToBits_double]
    split_ifs
    · have h0 : (encField ([] : Word)).length = 1 := rfl
      rw [h0]; omega
    · simp only [encField_cons_false, List.length_append, List.length_cons, List.length_nil,
        encField_length]
      omega
  have hstk'_len : stk'.length ≤ 2 * iW.length + 3 + stkP.length := by
    dsimp only [stk']; rw [List.length_append]; clear * - hdst2_len; omega
  have ht1_b : t1 ≤ 4 * S + 320 * S ^ 2 := by
    have hm : fieldsCost [p0, remP, p1, stkP, p2, nvW, p3, clsP, remP', tokW] +
        remTail.length + fieldsCost [iW] + 10 ≤ 4 * S := by
      rw [fc_1]; clear * - h_fc10 h_rem h_iW hS30; omega
    exact scale_sq_mul 4 320 ht1 h_fc10 hm (by decide)
  have ht2_b : t2 ≤ 6 * S := by
    rw [fc_app, fc_1] at ht2; clear * - ht2 hfc_pre h_rem hS30; omega
  have ht4_b : t4 ≤ 2 * S + 980 * S ^ 2 := by
    have hm : fieldsCost [p0, remP, p1] +
        fieldsCost [p2, nvW, p3, clsP, remP', tokW, remTail, iW, remTail] + stkP.length +
        dst2.length + 10 ≤ 7 * S := by
      rw [show [p2, nvW, p3, clsP, remP', tokW, remTail, iW, remTail] =
        [p2, nvW, p3, clsP, remP', tokW, remTail, iW] ++ [remTail] from rfl, fc_app, fc_1]
      clear * - h_fc3 h_tail4 h_rem h_stk hdst2_len h_iW hS30; omega
    exact scale_sq_mul 7 980 ht4 h_fc3 hm (by decide)
  have ht5_b : t5 ≤ 4 * S + 1280 * S ^ 2 := by
    have hm : fieldsCost [p0, remP, p1, stkP, p2] + nvW.length +
        fieldsCost [p3, clsP, remP', tokW, remTail, iW, remTail, stk'] + 10 ≤ 8 * S := by
      rw [show [p3, clsP, remP', tokW, remTail, iW, remTail, stk'] =
        [p3, clsP, remP', tokW, remTail, iW] ++ [remTail, stk'] from rfl, fc_app, fc_2]
      clear * - h_fc5 h_nv h_tail6 h_rem hstk'_len h_iW h_stk hS30; omega
    exact scale_sq_mul 8 1280 ht5 h_fc5 hm (by decide)
  have ht6_b : t6 ≤ 4 * S + 1620 * S ^ 2 := by
    have hm : fieldsCost [p0, remP, p1, stkP, p2, nvW, p3] + clsP.length +
        fieldsCost [remP', tokW, remTail, iW, remTail, stk', nvW] + 10 ≤ 9 * S := by
      rw [show [remP', tokW, remTail, iW, remTail, stk', nvW] =
        [remP', tokW, remTail, iW] ++ [remTail, stk', nvW] from rfl, fc_app, fc_3]
      clear * - h_fc7 h_cls h_tail8 h_rem hstk'_len h_nv h_iW h_stk hS30; omega
    exact scale_sq_mul 9 1620 ht6 h_fc7 hm (by decide)
  have ht7_b : t7 ≤ 3645000 * S ^ 3 := by
    have h4 : fieldsCost pre + fieldsCost [remTail, stk', nvW, clsP] + 10 ≤ 9 * S := by
      rw [fc_4]; clear * - hfc_pre h_rem hstk'_len h_nv h_cls h_iW h_stk hS30; omega
    exact scale_cube_mul 9 3645000 ht7 h4 (by decide)
  refine ⟨t1 + (t2 + (t3 + (t4 + (t5 + (t6 + t7))))), M7,
    by clear * - hS1 hS2 hS3 ht1_b ht2_b ht3 ht4_b ht5_b ht6_b ht7_b; omega, ?_⟩
  have hpre_rw : [p0, remP, p1, stkP, p2, nvW, p3, clsP, remP', tokW] ++ remTail :: [iW] = pre := rfl
  rw [hpre_rw] at e1
  dsimp only [stk', dst2] at e7
  exact execComp e1 (execComp e2 (execComp e3 (execComp e4 (execComp e5 (execComp e6 e7)))))

attribute [irreducible] tseitinVarArm

/-- Compiled Tseitin fold arm handling well-typed negation token (`1`). -/
def tseitinNotValidArm : Block 1 :=
  (copyFieldEnd 10 5).seq
    ((pushNewTseitinStk 5 11 15 1 17).seq
      ((pushFieldIrred 18).seq
        ((incBinAppendBlock 5 12).seq
          ((copyFieldEnd 7 11).seq
            ((appendNewOldClause 5 13 14 4 19 true true).seq
              ((appendNewOldClause 5 13 14 4 19 false false).seq
                (pack4FromEndBlock 16)))))))

/-- `tseitinNotValidArm` has strictly positive instruction length. -/
theorem tseitinNotValidArm_len_pos : 0 < tseitinNotValidArm.len := by
  simp [tseitinNotValidArm, copyFieldEnd_len_pos]

/-- Execution specification for `tseitinNotValidArm`. -/
theorem tseitinNotValidArm_exec {p : Program} (S nv a : Nat)
    (p0 remP p1 stkP p2 p3 clsP remP' tokW remTail tl1 tl2 stkP' stkTl : Word)
    (hS : fieldsCost [p0, remP, p1, stkP, p2, natToBits nv, p3, clsP,
      remP', tokW, remTail, tl1, tl2, stkP', natToBits a, stkTl] +
      2 * (natToBits nv).length + 2 * (natToBits a).length + 40 ≤ S)
    {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed tseitinNotValidArm p base exits) (L : List Symbol) (M : Nat) :
    let pre := [p0, remP, p1, stkP, p2, natToBits nv, p3, clsP,
      remP', tokW, remTail, tl1, tl2, stkP', natToBits a, stkTl]
    ∃ t M', t ≤ 7000000 * S ^ 3 ∧
      Executes (step p) (base, L, none, encodeFields pre ++ blanks M) t
        (exits 0, L, none,
          encodeFields [packFields [remTail, encField (natToBits (2 * nv + 1)) ++ stkTl,
            natToBits (nv + 1),
            clsP ++
              ([true, true, true, true, true] ++ encField (natToBits nv) ++
                [true, true] ++ encField (natToBits a) ++ [false]) ++
              ([true, true, false, true, true] ++ encField (natToBits nv) ++
                [true, false] ++ encField (natToBits a) ++ [false])]] ++ blanks M') := by
  dsimp only
  set nvW := natToBits nv; set aW := natToBits a
  set pre := [p0, remP, p1, stkP, p2, nvW, p3, clsP, remP', tokW, remTail, tl1, tl2, stkP', aW, stkTl]
  have hS40 : 40 ≤ S := by clear * - hS; omega
  have hS1 : 1 ≤ S := by clear * - hS40; omega
  have hS2 : S ≤ S ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) S
  have hS3 : S ^ 2 ≤ S ^ 3 := Nat.pow_le_pow_right hS1 (by decide)
  have hfc_pre : fieldsCost pre ≤ S := by clear * - hS; omega
  have h_rem : remTail.length ≤ S := Nat.le_trans (fc_mem_le (by simp [pre])) hfc_pre
  have h_nv : nvW.length ≤ S := Nat.le_trans (fc_mem_le (by simp [pre])) hfc_pre
  have h_aW : aW.length ≤ S := Nat.le_trans (fc_mem_le (by simp [pre])) hfc_pre
  have h_cls : clsP.length ≤ S := Nat.le_trans (fc_mem_le (by simp [pre])) hfc_pre
  have h_stkTl : stkTl.length ≤ S := Nat.le_trans (fc_mem_le (by simp [pre])) hfc_pre
  have h_nv_len : (natToBits nv).length = nvW.length := rfl
  have h_a_len : (natToBits a).length = aW.length := rfl
  have h_extra : 2 * nvW.length + 2 * aW.length + 40 ≤ S := by clear * - hS; omega
  have h_nv1 : (natToBits (nv + 1)).length ≤ S := by
    have := natToBits_succ_length_le nv; rw [h_nv_len] at this; clear * - this h_extra; omega
  have h_fc10 : fieldsCost [p0, remP, p1, stkP, p2, nvW, p3, clsP, remP', tokW] ≤ S :=
    Nat.le_trans (fc_left_le [p0, remP, p1, stkP, p2, nvW, p3, clsP, remP', tokW]
      [remTail, tl1, tl2, stkP', aW, stkTl]) hfc_pre
  have h_mid5 : fieldsCost [tl1, tl2, stkP', aW, stkTl] ≤ S :=
    Nat.le_trans (fc_right_le [p0, remP, p1, stkP, p2, nvW, p3, clsP, remP', tokW, remTail]
      [tl1, tl2, stkP', aW, stkTl]) hfc_pre
  have h_fc5 : fieldsCost [p0, remP, p1, stkP, p2] ≤ S :=
    Nat.le_trans (fc_left_le [p0, remP, p1, stkP, p2]
      [nvW, p3, clsP, remP', tokW, remTail, tl1, tl2, stkP', aW, stkTl]) hfc_pre
  have h_tail6 : fieldsCost [p3, clsP, remP', tokW, remTail, tl1, tl2, stkP', aW, stkTl] ≤ S :=
    Nat.le_trans (fc_right_le [p0, remP, p1, stkP, p2, nvW]
      [p3, clsP, remP', tokW, remTail, tl1, tl2, stkP', aW, stkTl]) hfc_pre
  have h_fc7 : fieldsCost [p0, remP, p1, stkP, p2, nvW, p3] ≤ S :=
    Nat.le_trans (fc_left_le [p0, remP, p1, stkP, p2, nvW, p3]
      [clsP, remP', tokW, remTail, tl1, tl2, stkP', aW, stkTl]) hfc_pre
  have h_tail8 : fieldsCost [remP', tokW, remTail, tl1, tl2, stkP', aW, stkTl] ≤ S :=
    Nat.le_trans (fc_right_le [p0, remP, p1, stkP, p2, nvW, p3, clsP]
      [remP', tokW, remTail, tl1, tl2, stkP', aW, stkTl]) hfc_pre
  unfold tseitinNotValidArm at h
  have i1 := sl h; have i2 := sl h.seq_right; have i3 := sl h.seq_right.seq_right
  have i4 := sl h.seq_right.seq_right.seq_right
  have i5 := sl h.seq_right.seq_right.seq_right.seq_right
  have i6 := sl h.seq_right.seq_right.seq_right.seq_right.seq_right
  have i7 := sl h.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right
  have i8 := h.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right
  obtain ⟨t1, M1, ht1, e1⟩ := copyFieldEnd_exec [p0, remP, p1, stkP, p2, nvW, p3, clsP, remP', tokW]
    remTail [tl1, tl2, stkP', aW, stkTl] i1 L M
  rw [exits1_app, entry_seq, entry_of_pos (pushNewTseitinStk_len_pos 5 11 15 1 17)] at e1
  rw [show [p0, remP, p1, stkP, p2, nvW, p3, clsP, remP', tokW] ++
      remTail :: [tl1, tl2, stkP', aW, stkTl] ++ [remTail] = pre ++ [remTail] from rfl] at e1
  obtain ⟨t2, M2, ht2, e2⟩ := pushNewTseitinStk_exec nv [p0, remP, p1, stkP, p2]
    [p3, clsP, remP', tokW, remTail, tl1, tl2, stkP', aW, stkTl, remTail]
    [p0, remP, p1, stkP, p2, nvW, p3, clsP, remP', tokW, remTail, tl1, tl2, stkP', aW] stkTl
    [remTail] (pre ++ [remTail]) rfl rfl i2 L M1
  rw [exits1_app, entry_seq, entry_of_pos (pushFieldIrred_len_pos 18)] at e2
  set stk' := encField (natToBits (2 * nv + 1)) ++ stkTl
  have hstk'_len : stk'.length ≤ 4 * S := by
    dsimp only [stk']; rw [natToBits_succ_double, encField_cons_true, List.length_append,
      List.length_append, List.length_cons, List.length_cons, List.length_nil, encField_length,
      h_nv_len]
    clear * - h_nv h_stkTl hS40; omega
  obtain ⟨t3, M3, ht3, e3⟩ := pushFieldIrred_exec ((pre ++ [remTail]) ++ [stk']) rfl i3 L M2
  rw [exits1_app, entry_seq, entry_of_pos (incBinAppendBlock_len_pos 5 12)] at e3
  rw [show ((pre ++ [remTail]) ++ [stk']) ++ [[]] =
    [p0, remP, p1, stkP, p2] ++ natToBits nv ::
      [p3, clsP, remP', tokW, remTail, tl1, tl2, stkP', aW, stkTl, remTail, stk'] ++ [[]]
    from rfl] at e3
  obtain ⟨t4, M4, ht4, e4⟩ := incBinAppendBlock_exec [p0, remP, p1, stkP, p2]
    [p3, clsP, remP', tokW, remTail, tl1, tl2, stkP', aW, stkTl, remTail, stk'] nv [] i4 L M3
  rw [exits1_app, entry_seq, entry_of_pos (copyFieldEnd_len_pos 7 11)] at e4
  set nv' := natToBits (nv + 1)
  rw [show [p0, remP, p1, stkP, p2] ++ natToBits nv ::
      [p3, clsP, remP', tokW, remTail, tl1, tl2, stkP', aW, stkTl, remTail, stk'] ++ [[] ++ nv'] =
    [p0, remP, p1, stkP, p2, nvW, p3] ++
      clsP :: [remP', tokW, remTail, tl1, tl2, stkP', aW, stkTl, remTail, stk', nv'] from rfl] at e4
  obtain ⟨t5, M5, ht5, e5⟩ := copyFieldEnd_exec [p0, remP, p1, stkP, p2, nvW, p3] clsP
    [remP', tokW, remTail, tl1, tl2, stkP', aW, stkTl, remTail, stk', nv'] i5 L M4
  rw [exits1_app, entry_seq, entry_of_pos (appendNewOldClause_len_pos 5 13 14 4 19 true true)] at e5
  set all19 := pre ++ [remTail, stk', nv']
  rw [show [p0, remP, p1, stkP, p2, nvW, p3] ++
      clsP :: [remP', tokW, remTail, tl1, tl2, stkP', aW, stkTl, remTail, stk', nv'] ++ [clsP] =
    all19 ++ [clsP] from rfl] at e5
  obtain ⟨t6, M6, ht6, e6⟩ := appendNewOldClause_exec [p0, remP, p1, stkP, p2] nvW
    [p3, clsP, remP', tokW, remTail, tl1, tl2, stkP', aW, stkTl, remTail, stk', nv']
    [p0, remP, p1, stkP, p2, nvW, p3, clsP, remP', tokW, remTail, tl1, tl2, stkP'] aW
    [stkTl, remTail, stk', nv'] all19 clsP true true rfl rfl i6 L M5
  rw [exits1_app, entry_seq, entry_of_pos (appendNewOldClause_len_pos 5 13 14 4 19 false false)] at e6
  set cls1 := clsP ++ [true, true, true, true, true] ++ encField nvW ++ [true, true] ++ encField aW ++ [false]
  obtain ⟨t7, M7, ht7, e7⟩ := appendNewOldClause_exec [p0, remP, p1, stkP, p2] nvW
    [p3, clsP, remP', tokW, remTail, tl1, tl2, stkP', aW, stkTl, remTail, stk', nv']
    [p0, remP, p1, stkP, p2, nvW, p3, clsP, remP', tokW, remTail, tl1, tl2, stkP'] aW
    [stkTl, remTail, stk', nv'] all19 cls1 false false rfl rfl i7 L M6
  rw [exits1_app, entry_of_pos (pack4FromEndBlock_len_pos 16)] at e7
  set cls2 := cls1 ++ [true, true, false, true, true] ++ encField nvW ++ [true, false] ++ encField aW ++ [false]
  rw [show all19 ++ [cls2] = pre ++ [remTail, stk', nv', cls2] from rfl] at e7
  obtain ⟨t8, M8, ht8, e8⟩ := pack4FromEndBlock_exec pre remTail stk' nv' cls2 i8 L M7
  have hcls1_len : cls1.length ≤ clsP.length + S := by
    simp only [cls1, List.length_append, List.length_cons, List.length_nil, encField_length]
    clear * - h_extra; omega
  have hcls2_len : cls2.length ≤ clsP.length + 2 * S := by
    simp only [cls2, List.length_append, List.length_cons, List.length_nil, encField_length]
    clear * - hcls1_len h_extra; omega
  have hall17_le : fieldsCost (pre ++ [remTail]) ≤ 3 * S := by
    rw [fc_app, fc_1]; clear * - hfc_pre h_rem hS40; omega
  have hall19_le : fieldsCost all19 ≤ 8 * S := by
    dsimp only [all19]; rw [fc_app, fc_3]; clear * - hfc_pre h_rem hstk'_len h_nv1 hS40; omega
  have ht1_b : t1 ≤ 4 * S + 320 * S ^ 2 := by
    have hm : fieldsCost [p0, remP, p1, stkP, p2, nvW, p3, clsP, remP', tokW] + remTail.length +
        fieldsCost [tl1, tl2, stkP', aW, stkTl] + 10 ≤ 4 * S := by
      clear * - h_fc10 h_rem h_mid5 hS40; omega
    exact scale_sq_mul 4 320 ht1 h_fc10 hm (by decide)
  have ht2_b : t2 ≤ 4 * (3 * S) + 8330 * S ^ 2 := by
    have hm : fieldsCost (pre ++ [remTail]) + 2 * (natToBits nv).length + stkTl.length + 16 ≤ 7 * S := by
      rw [h_nv_len]; clear * - hall17_le h_nv h_stkTl hS40; omega
    exact scale_sq_mul 7 8330 ht2 hall17_le hm (by decide)
  have ht3_b : t3 ≤ 15 * S := by
    rw [fc_app, fc_1] at ht3; clear * - ht3 hall17_le hstk'_len hS40; omega
  have ht4_b : t4 ≤ 2 * S + 2430 * S ^ 2 := by
    have hm : fieldsCost [p0, remP, p1, stkP, p2] +
        fieldsCost [p3, clsP, remP', tokW, remTail, tl1, tl2, stkP', aW, stkTl, remTail, stk'] +
        (natToBits nv).length + ([] : Word).length + 10 ≤ 9 * S := by
      rw [show [p3, clsP, remP', tokW, remTail, tl1, tl2, stkP', aW, stkTl, remTail, stk'] =
        [p3, clsP, remP', tokW, remTail, tl1, tl2, stkP', aW, stkTl] ++ [remTail, stk'] from rfl,
        fc_app, fc_2, List.length_nil, h_nv_len]
      clear * - h_fc5 h_tail6 h_rem hstk'_len h_nv hS40; omega
    exact scale_sq_mul 9 2430 ht4 h_fc5 hm (by decide)
  have ht5_b : t5 ≤ 4 * S + 2000 * S ^ 2 := by
    have hm : fieldsCost [p0, remP, p1, stkP, p2, nvW, p3] + clsP.length +
        fieldsCost [remP', tokW, remTail, tl1, tl2, stkP', aW, stkTl, remTail, stk', nv'] + 10 ≤
        10 * S := by
      rw [show [remP', tokW, remTail, tl1, tl2, stkP', aW, stkTl, remTail, stk', nv'] =
        [remP', tokW, remTail, tl1, tl2, stkP', aW, stkTl] ++ [remTail, stk', nv'] from rfl,
        fc_app, fc_3]
      clear * - h_fc7 h_cls h_tail8 h_rem hstk'_len h_nv1 hS40; omega
    exact scale_sq_mul 10 2000 ht5 h_fc7 hm (by decide)
  have ht6_b : t6 ≤ 8 * (8 * S) + 30240 * S ^ 2 := by
    have hm : fieldsCost all19 + nvW.length + aW.length + clsP.length + 20 ≤ 12 * S := by
      clear * - hall19_le h_nv h_aW h_cls hS40; omega
    exact scale_sq_mul 12 30240 ht6 hall19_le hm (by decide)
  have ht7_b : t7 ≤ 8 * (8 * S) + 35490 * S ^ 2 := by
    have hm : fieldsCost all19 + nvW.length + aW.length + cls1.length + 20 ≤ 13 * S := by
      clear * - hall19_le h_nv h_aW hcls1_len h_cls hS40; omega
    exact scale_sq_mul 13 35490 ht7 hall19_le hm (by decide)
  have ht8_b : t8 ≤ 6655000 * S ^ 3 := by
    have h4 : fieldsCost pre + fieldsCost [remTail, stk', nv', cls2] + 10 ≤ 11 * S := by
      rw [fc_4]; clear * - hfc_pre h_rem hstk'_len h_nv1 hcls2_len h_cls hS40; omega
    exact scale_cube_mul 11 6655000 ht8 h4 (by decide)
  refine ⟨t1 + (t2 + (t3 + (t4 + (t5 + (t6 + (t7 + t8)))))), M8,
    by clear * - hS1 hS2 hS3 ht1_b ht2_b ht3_b ht4_b ht5_b ht6_b ht7_b ht8_b; omega, ?_⟩
  have hpre_rw : [p0, remP, p1, stkP, p2, nvW, p3, clsP, remP', tokW] ++
      remTail :: [tl1, tl2, stkP', aW, stkTl] = pre := rfl
  have hcls_eq : cls2 =
      clsP ++
        ([true, true, true, true, true] ++ encField nvW ++ [true, true] ++ encField aW ++ [false]) ++
        ([true, true, false, true, true] ++ encField nvW ++ [true, false] ++ encField aW ++ [false]) := by
    simp only [cls2, cls1, List.append_assoc]
  rw [hpre_rw] at e1
  rw [hcls_eq] at e7 e8
  exact execComp e1 (execComp e2 (execComp e3 (execComp e4
    (execComp e5 (execComp e6 (execComp e7 e8))))))

attribute [irreducible] tseitinNotValidArm


/-- Tape state for the single-tape clocked Tseitin fold (`remToks`, `stk`, `nv`, `cls`). -/
structure TState where
  remToks : List Nat
  stk : List Nat
  nv : Nat
  cls : BinCNF

/-- Encoded packed-field representation of remaining RPN tokens `st.remToks`. -/
def tRem (st : TState) : Word := packFields (st.remToks.map tokWord)
/-- Encoded packed-field representation of Tseitin operand stack `st.stk`. -/
def tStk (st : TState) : Word := packFields (st.stk.map natToBits)
/-- Binary bit representation of the next fresh Tseitin variable index `st.nv`. -/
def tNv (st : TState) : Word := natToBits st.nv
/-- Binary CNF clause-prefix encoding of accumulated clauses `st.cls`. -/
def tCls (st : TState) : Word := binClausesPref st.cls
/-- Canonical four-field packed tape encoding of `TState`. -/
def encodeTState (st : TState) : Word :=
  packFields [tRem st, tStk st, tNv st, tCls st]

/-- One deterministic step of the Tseitin fold over `TState`. -/
def tseitinFoldStep (st : TState) : TState :=
  match st.remToks with
  | [] => st
  | tok :: rem =>
      let res := tseitinStep (st.stk, st.nv, st.cls) tok
      ⟨rem, res.1, res.2.1, res.2.2⟩

/-- Any encoded field followed by arbitrary trailing bits is nonempty. -/
theorem encField_append_nonempty (w rest : Word) : (encField w ++ rest).isEmpty = false := by
  simp only [encField, List.append_assoc, List.cons_append]
  cases w.flatMap (fun b => [true, b]) <;> rfl

/-- Upper bound on packed length of mapped bounded-length bit fields. -/
theorem packFields_map_length_le {α : Type} (f : α → Word) (M : Nat)
    (xs : List α) (hM : ∀ x ∈ xs, (f x).length ≤ M) :
    (packFields (xs.map f)).length ≤ xs.length * (2 * M + 1) := by
  induction xs with
  | nil => simp [packFields_nil]
  | cons x xs ih =>
      have hx := hM x List.mem_cons_self
      have hxs := ih fun y hy => hM y (List.mem_cons_of_mem x hy)
      have hmul : (xs.length + 1) * (2 * M + 1) = xs.length * (2 * M + 1) + (2 * M + 1) :=
        Nat.add_one_mul xs.length (2 * M + 1)
      rw [List.map_cons, packFields_cons, List.length_append, encField_length, List.length_cons]
      clear * - hx hxs hmul; omega


end PNP.BinarySATCodecBridge
