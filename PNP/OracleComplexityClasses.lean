import PNP.CircuitClosureOracle
import PNP.ArithmeticOracleCore
import PNP.OracleCircuitBounds

/-! Relativized polynomial-time oracle classes `InPA` and `InNPA` over physical
`OracleTapeMachine.evalCode`, self-delimiting witness pairing `pairWord`, and the
`Primrec` polynomial-size tableau-to-circuit compiler `compileOracleVerifier`
with dynamic-length oracle-gate multiplexing (`#72` Part 1). -/
namespace PNP.OracleComplexityClasses
open PNP.OracleCircuit PNP.OracleTapeMachine PNP.CircuitClosureOracle
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

/-! ### Section 1: Self-Delimiting Witness Pairing & Oracle Complexity Classes -/

def pairWord (x w : Word) : Word := OracleCircuit.unary x.length ++ x ++ w

def unpairWord (xs : Word) : Option (Word × Word) :=
  (OracleCircuit.parseUnary xs).bind fun p =>
    if p.1 ≤ p.2.length then some (p.2.take p.1, p.2.drop p.1) else none

@[simp] theorem pairWord_length (x w : Word) :
    (pairWord x w).length = 2 * x.length + w.length + 1 := by simp [pairWord]; omega

@[simp] theorem unpairWord_pairWord (x w : Word) :
    unpairWord (pairWord x w) = some (x, w) := by simp [unpairWord, pairWord, List.append_assoc]

theorem unpairWord_sound {xs x w : Word} (h : unpairWord xs = some (x, w)) :
    xs = pairWord x w := by
  unfold unpairWord at h
  obtain ⟨⟨n, rest⟩, hp, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hle
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
  rw [OracleCircuit.parseUnary_sound xs n rest hp, pairWord,
    show (rest.take n).length = n by simp [Nat.min_eq_left hle], List.append_assoc, List.take_append_drop]

theorem unpairWord_eq_some_iff (xs x w : Word) :
    unpairWord xs = some (x, w) ↔ xs = pairWord x w :=
  ⟨unpairWord_sound, fun h => h ▸ unpairWord_pairWord x w⟩

theorem pairWord_injective {x₁ w₁ x₂ w₂ : Word}
    (h : pairWord x₁ w₁ = pairWord x₂ w₂) : x₁ = x₂ ∧ w₁ = w₂ := by
  simpa using congrArg unpairWord h

theorem pairWord_primrec : Primrec₂ pairWord :=
  Primrec.list_append.comp
    (Primrec.list_append.comp (OracleCircuit.unary_primrec.comp (Primrec.list_length.comp Primrec.fst)) Primrec.fst)
    Primrec.snd

theorem unpairWord_primrec : Primrec unpairWord :=
  Primrec.option_bind BoundedAcceptance.parseUnary_primrec
    (Primrec.ite (Primrec.nat_le.comp (Primrec.fst.comp Primrec.snd) (Primrec.list_length.comp (Primrec.snd.comp Primrec.snd)))
      (Primrec.option_some.comp
        ((Primrec.list_take.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).pair
         (Primrec.list_drop.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))))
      (Primrec.const none)).to₂

def InPA (A : Word → Bool) (L : Word → Bool) : Prop :=
  ∃ e c k : Nat, ∀ x : Word, ∃ b : Bool,
    evalCode e A x (c * (x.length + 1) ^ k) = some b ∧ b = L x

theorem inPA_iff_evalCode_eq (A : Word → Bool) (L : Word → Bool) :
    InPA A L ↔ ∃ e c k : Nat, ∀ x : Word, evalCode e A x (c * (x.length + 1) ^ k) = some (L x) := by
  simp [InPA]

def InNPA (A : Word → Bool) (L : Word → Bool) : Prop :=
  ∃ e_V c_V k_V c_w k_w : Nat, ∀ x : Word,
    L x = true ↔ ∃ w : Word,
      w.length ≤ c_w * (x.length + 1) ^ k_w ∧
      evalCode e_V A (pairWord x w) (c_V * ((pairWord x w).length + 1) ^ k_V) = some true

def PolyCircuitReduces (A : Word → Bool) (L : Word → Bool) : Prop :=
  ∃ (f : Word → Word) (C K : Nat),
    Primrec f ∧ (∀ x : Word, (f x).length ≤ C * (x.length + 1) ^ K) ∧
    (∀ x : Word, L x = true ↔ OracleCircuit.Sat A (f x))

def BlankEq (xs ys : List Symbol) : Prop :=
  ∃ (u : List Symbol) (m n : Nat),
    xs = u ++ List.replicate m none ∧ ys = u ++ List.replicate n none

theorem BlankEq.refl (xs : List Symbol) : BlankEq xs xs := ⟨xs, 0, 0, by simp, by simp⟩

theorem BlankEq.symm {xs ys : List Symbol} : BlankEq xs ys → BlankEq ys xs
  | ⟨u, m, n, h1, h2⟩ => ⟨u, n, m, h2, h1⟩

private theorem eq_append_replicate_of_append_eq {u₁ u₂ : List Symbol} {m₁ m₂ : Nat}
    (hle : u₁.length ≤ u₂.length)
    (heq : u₁ ++ List.replicate m₁ none = u₂ ++ List.replicate m₂ none) :
    ∃ d, u₂ = u₁ ++ List.replicate d none := by
  have hlen := congrArg List.length heq; simp at hlen
  have htake := congrArg (List.take u₂.length) heq
  rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length,
    List.take_append, List.take_of_length_le hle, List.take_replicate,
    Nat.min_eq_left (by omega)] at htake
  exact ⟨u₂.length - u₁.length, htake.symm⟩

theorem BlankEq.trans {xs ys zs : List Symbol} :
    BlankEq xs ys → BlankEq ys zs → BlankEq xs zs
  | ⟨u₁, m₁, _, hx, hy₁⟩, ⟨u₂, _, n₂, hy₂, hz⟩ => by
    have hy := hy₁.symm.trans hy₂
    rcases Nat.le_total u₁.length u₂.length with hle | hle
    · obtain ⟨d, rfl⟩ := eq_append_replicate_of_append_eq hle hy
      exact ⟨u₁, m₁, d + n₂, hx, by rw [hz, List.replicate_add, List.append_assoc]⟩
    · obtain ⟨d, rfl⟩ := eq_append_replicate_of_append_eq hle hy.symm
      exact ⟨u₂, d + m₁, n₂, by rw [hx, List.replicate_add, List.append_assoc], hz⟩

theorem BlankEq.head_eq {xs ys : List Symbol} (h : BlankEq xs ys) :
    xs.head?.getD none = ys.head?.getD none := by
  obtain ⟨u, m, n, rfl, rfl⟩ := h; cases u <;> cases m <;> cases n <;> rfl

theorem BlankEq.tail {xs ys : List Symbol} (h : BlankEq xs ys) : BlankEq xs.tail ys.tail := by
  obtain ⟨_ | ⟨_, u⟩, m, n, rfl, rfl⟩ := h
  · exact ⟨[], m - 1, n - 1, by cases m <;> rfl, by cases n <;> rfl⟩
  · exact ⟨u, m, n, rfl, rfl⟩

theorem BlankEq.cons (a : Symbol) {xs ys : List Symbol} (h : BlankEq xs ys) :
    BlankEq (a :: xs) (a :: ys) := by
  obtain ⟨u, m, n, rfl, rfl⟩ := h; exact ⟨a :: u, m, n, rfl, rfl⟩

private theorem readQuery_append_replicate_none : ∀ (u : List Symbol) (m : Nat),
    readQuery (u ++ List.replicate m none) = readQuery u
  | [], m => by cases m <;> rfl
  | none :: _, _ => rfl
  | some _ :: u, m => by simpa [readQuery] using readQuery_append_replicate_none u m

theorem BlankEq.readQuery_eq {xs ys : List Symbol} (h : BlankEq xs ys) :
    readQuery xs = readQuery ys := by
  obtain ⟨u, m, n, rfl, rfl⟩ := h; rw [readQuery_append_replicate_none, readQuery_append_replicate_none]

def TapeEquiv (t₁ t₂ : Tape) : Prop :=
  BlankEq t₁.1 t₂.1 ∧ t₁.2.1 = t₂.2.1 ∧ BlankEq t₁.2.2 t₂.2.2

theorem TapeEquiv.refl (t : Tape) : TapeEquiv t t := ⟨BlankEq.refl _, rfl, BlankEq.refl _⟩
theorem TapeEquiv.symm {t₁ t₂ : Tape} (h : TapeEquiv t₁ t₂) : TapeEquiv t₂ t₁ :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩
theorem TapeEquiv.trans {t₁ t₂ t₃ : Tape} (h₁ : TapeEquiv t₁ t₂) (h₂ : TapeEquiv t₂ t₃) : TapeEquiv t₁ t₃ :=
  ⟨h₁.1.trans h₂.1, h₁.2.1.trans h₂.2.1, h₁.2.2.trans h₂.2.2⟩

theorem TapeEquiv.left {t₁ t₂ : Tape} (h : TapeEquiv t₁ t₂) :
    TapeEquiv (BinaryMachine.left t₁) (BinaryMachine.left t₂) :=
  ⟨h.1.tail, h.1.head_eq, by dsimp only [BinaryMachine.left]; rw [h.2.1]; exact h.2.2.cons t₂.2.1⟩

theorem TapeEquiv.right {t₁ t₂ : Tape} (h : TapeEquiv t₁ t₂) :
    TapeEquiv (BinaryMachine.right t₁) (BinaryMachine.right t₂) :=
  ⟨by dsimp only [BinaryMachine.right]; rw [h.2.1]; exact h.1.cons t₂.2.1, h.2.2.head_eq, h.2.2.tail⟩

theorem TapeEquiv.write (s : Symbol) {t₁ t₂ : Tape} (h : TapeEquiv t₁ t₂) :
    TapeEquiv (BinaryMachine.write s t₁) (BinaryMachine.write s t₂) := ⟨h.1, rfl, h.2.2⟩

theorem TapeEquiv.queryWord_eq {t₁ t₂ : Tape} (h : TapeEquiv t₁ t₂) :
    queryWord t₁ = queryWord t₂ := by
  unfold queryWord; rw [h.2.1]; exact (h.2.2.cons t₂.2.1).readQuery_eq

def ConfigEquiv (c₁ c₂ : Config) : Prop :=
  c₁.1 = c₂.1 ∧ TapeEquiv c₁.2.1 c₂.2.1 ∧ TapeEquiv c₁.2.2 c₂.2.2

theorem ConfigEquiv.refl (c : Config) : ConfigEquiv c c := ⟨rfl, TapeEquiv.refl _, TapeEquiv.refl _⟩

theorem lookup_congr (p : Program) {c₁ c₂ : Config} (h : ConfigEquiv c₁ c₂) :
    OracleTapeMachine.lookup p c₁ = OracleTapeMachine.lookup p c₂ := by
  simp [OracleTapeMachine.lookup, h.1, h.2.1.2.1, h.2.2.2.1]

theorem ordinary_congr (op : Nat) {t₁ t₂ : Tapes}
    (hw : TapeEquiv t₁.1 t₂.1) (hq : TapeEquiv t₁.2 t₂.2) :
    match ordinary op t₁, ordinary op t₂ with
    | none, none => True
    | some u₁, some u₂ => TapeEquiv u₁.1 u₂.1 ∧ TapeEquiv u₁.2 u₂.2
    | _, _ => False := by
  match op with
  | 0 => simp [ordinary, BinaryMachine.action]
  | 1 => exact ⟨hw.left, hq⟩
  | 2 => exact ⟨hw.right, hq⟩
  | 3 => exact ⟨hw.write none, hq⟩
  | 4 => exact ⟨hw.write (some false), hq⟩
  | 5 => exact ⟨hw.write (some true), hq⟩
  | 6 => exact ⟨hw, hq.left⟩
  | 7 => exact ⟨hw, hq.right⟩
  | 8 => exact ⟨hw, hq.write none⟩
  | 9 => exact ⟨hw, hq.write (some false)⟩
  | 10 => exact ⟨hw, hq.write (some true)⟩
  | k + 11 =>
    simp [ordinary, BinaryMachine.action, show ¬(k + 11 ≤ 5) by omega,
      show ∀ m : Nat, m ≤ 5 → k + 6 ≠ m by omega]

theorem output_congr (p : Program) {c₁ c₂ : Config} (h : ConfigEquiv c₁ c₂) :
    OracleFuel.output (machine p) c₁ = OracleFuel.output (machine p) c₂ := by
  unfold OracleFuel.output machine; rw [lookup_congr p h]
  rcases OracleTapeMachine.lookup p c₂ with _ | ⟨qF, qT, op⟩
  · rfl
  · dsimp only
    by_cases h0 : op = 0
    · simp [h0, h.2.1.2.1]
    · simp only [h0, ↓reduceIte]
      by_cases h11 : op = 11
      · simp only [h11, ↓reduceIte]; split_ifs <;> rfl
      · simp only [h11, ↓reduceIte]; split_ifs
        · have ho := ordinary_congr op h.2.1 h.2.2
          cases ordinary op c₁.2 <;> cases ordinary op c₂.2 <;> simp at ho ⊢
        · rfl

theorem run_congr (p : Program) (A : Word → Bool) :
    ∀ (t : Nat) {c₁ c₂ : Config}, ConfigEquiv c₁ c₂ →
      ConfigEquiv (run p A t c₁) (run p A t c₂)
  | 0, _, _, h => h
  | t + 1, c₁, c₂, h => by
      unfold run; dsimp only [machine]; rw [lookup_congr p h]
      rcases OracleTapeMachine.lookup p c₂ with _ | ⟨qF, qT, op⟩
      · exact h
      · dsimp only
        by_cases h0 : op = 0
        · simp [h0]; exact h
        · simp only [h0, ↓reduceIte]
          by_cases h11 : op = 11
          · simp only [h11, ↓reduceIte]
            split_ifs with hv
            · rw [h.2.2.queryWord_eq]; exact run_congr p A t ⟨rfl, h.2.1, h.2.2⟩
            · exact h
          · simp only [h11, ↓reduceIte]
            split_ifs with hv
            · have ho := ordinary_congr op h.2.1 h.2.2
              cases ho1 : ordinary op c₁.2 <;> cases ho2 : ordinary op c₂.2 <;> rw [ho1, ho2] at ho
              · exact h
              · exact ho.elim
              · exact ho.elim
              · exact run_congr p A t ⟨rfl, ho.1, ho.2⟩
            · exact h

def relocateProg (off : Nat) (p : Program) : Program :=
  p.map fun row => row.map fun ins => (off + ins.1, off + ins.2.1, ins.2.2)

@[simp] theorem relocateProg_length (off : Nat) (p : Program) :
    (relocateProg off p).length = p.length := by simp [relocateProg]

theorem machine_append_relocate (pre p : Program) (q : Nat) (tapes : Tapes) :
    machine (pre ++ relocateProg pre.length p) (pre.length + q, tapes) =
      match machine p (q, tapes) with
      | .halt ob => .halt ob
      | .step (q', tapes') => .step (pre.length + q', tapes')
      | .query w next => .query w fun b => (pre.length + (next b).1, (next b).2) := by
  let full := pre ++ relocateProg pre.length p
  have hget : full[pre.length + q]? =
      (p[q]?).map (List.map fun ins => (pre.length + ins.1, pre.length + ins.2.1, ins.2.2)) := by
    dsimp [full]; rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]; simp [relocateProg]
  have hlk : OracleTapeMachine.lookup full (pre.length + q, tapes) =
      (OracleTapeMachine.lookup p (q, tapes)).map
        fun ins => (pre.length + ins.1, pre.length + ins.2.1, ins.2.2) := by
    unfold OracleTapeMachine.lookup; dsimp only; rw [hget]; cases p[q]? <;> simp [List.getElem?_map]
  change machine full (pre.length + q, tapes) = _
  unfold machine; rw [hlk]
  rcases OracleTapeMachine.lookup p (q, tapes) with _ | ⟨qF, qT, op⟩
  · rfl
  · simp only [full, Option.map_some, List.length_append, relocateProg_length, Nat.add_lt_add_iff_left]
    by_cases h0 : op = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      by_cases h11 : op = 11
      · simp only [h11, ↓reduceIte]
        by_cases hv : qF < p.length ∧ qT < p.length
        · simp only [hv, and_self, ↓reduceIte]; congr 1; funext b; cases b <;> rfl
        · simp [hv]
      · simp only [h11, ↓reduceIte]
        by_cases hv : qF < p.length
        · simp only [hv, ↓reduceIte]; cases ordinary op tapes <;> rfl
        · simp [hv]

theorem run_append_relocate (pre p : Program) (A : Word → Bool) :
    ∀ (t q : Nat) (tapes : Tapes),
      let r := run p A t (q, tapes)
      run (pre ++ relocateProg pre.length p) A t (pre.length + q, tapes) =
        (pre.length + r.1, r.2)
  | 0, _, _ => rfl
  | t + 1, q, tapes => by
      simp only [run, machine_append_relocate]
      cases machine p (q, tapes) with
      | halt _ => rfl
      | step d => exact run_append_relocate pre p A t d.1 d.2
      | query w next => exact run_append_relocate pre p A t (next (A w)).1 (next (A w)).2

theorem output_append_relocate (pre p : Program) (q : Nat) (tapes : Tapes) :
    OracleFuel.output (machine (pre ++ relocateProg pre.length p)) (pre.length + q, tapes) =
      OracleFuel.output (machine p) (q, tapes) := by
  unfold OracleFuel.output; rw [machine_append_relocate]; cases machine p (q, tapes) <;> rfl

private def stripUnaryPrefix : Program :=
  [ [ (0, 0, 0), (0, 0, 0), (0, 0, 0),
      (2, 2, 3), (2, 2, 3), (2, 2, 3),
      (1, 1, 3), (1, 1, 3), (1, 1, 3) ],
    List.replicate 9 (0, 0, 2),
    List.replicate 9 (3, 3, 2) ]

private theorem stripUnary_steps {p : Program} (hp : 0 < p.length) (A : Word → Bool) :
    ∀ (n : Nat) (l r : List Symbol),
      let full := stripUnaryPrefix ++ relocateProg 3 p
      let rest := List.replicate n (some true) ++ some false :: r
      run full A (2 * n + 2) (0, ((l, rest.head?.getD none, rest.tail), blank)) =
        (3, ((List.replicate (n + 1) none ++ l, r.head?.getD none, r.tail), blank))
  | 0, l, r => by
      let full := stripUnaryPrefix ++ relocateProg 3 p
      have hlen3 : 3 < full.length := by simp [full, stripUnaryPrefix]; omega
      change run full A 2 (0, ((l, some false, r), blank)) = _
      simp [run, machine, OracleTapeMachine.lookup, full, stripUnaryPrefix, hlen3, hp, ordinary,
        BinaryMachine.action, BinaryMachine.write, BinaryMachine.right, blank,
        List.ne_nil_of_length_pos hp]
  | n + 1, l, r => by
      let full := stripUnaryPrefix ++ relocateProg 3 p
      let rest' := List.replicate n (some true) ++ some false :: r
      rw [List.replicate_succ, List.cons_append]
      dsimp only [List.head?_cons, Option.getD_some, List.tail_cons]
      rw [show 2 * (n + 1) + 2 = 2 + (2 * n + 2) by omega, run_add]
      have htwo : run full A 2 (0, ((l, some true, rest'), blank)) =
          (0, ((none :: l, rest'.head?.getD none, rest'.tail), blank)) := by
        simp [run, machine, OracleTapeMachine.lookup, full, stripUnaryPrefix, ordinary,
          BinaryMachine.action, BinaryMachine.write, BinaryMachine.right, blank]
      change run full A (2 * n + 2) (run full A 2 _) = _
      rw [htwo]
      simpa [full, rest', List.replicate_succ', List.append_assoc] using
        stripUnary_steps hp A n (none :: l) r

theorem inPA_imp_inNPA {A : Word → Bool} {L : Word → Bool} (h : InPA A L) : InNPA A L := by
  obtain ⟨e, c, k, he⟩ := (inPA_iff_evalCode_eq A L).mp h
  set p := decodeProgram e
  have hp : 0 < p.length := by
    have h0 := he []
    cases hp0 : p <;> simp [evalCode, OracleTapeMachine.evaluate, OracleFuel.output, machine,
      OracleTapeMachine.lookup, p, hp0] at h0 ⊢
  let full := stripUnaryPrefix ++ relocateProg 3 p
  refine ⟨Encodable.encode full, c + 2, k + 1, 0, 0, fun x => ?_⟩
  have hrun (x : Word) :
      evalCode (Encodable.encode full) A (pairWord x []) ((c + 2) * ((pairWord x []).length + 1) ^ (k + 1)) =
        some (L x) := by
    have hbudget : (2 * x.length + 2) + c * (x.length + 1) ^ k ≤
        (c + 2) * ((pairWord x []).length + 1) ^ (k + 1) := by
      rw [pairWord_length, List.length_nil]
      set B := 2 * x.length + 0 + 1 + 1
      have hpow : (x.length + 1) ^ k ≤ B ^ k := Nat.pow_le_pow_left (by omega) k
      have hpow1 : 1 ≤ B ^ k := Nat.one_le_pow k B (by omega)
      have h1 : B ≤ B ^ k * B := by simpa [Nat.one_mul] using Nat.mul_le_mul_right B hpow1
      have h2 : c * (x.length + 1) ^ k ≤ c * (B ^ k * B) :=
        Nat.mul_le_mul_left c (le_trans hpow (Nat.le_mul_of_pos_right _ (by omega)))
      have hB2 : B ≤ 2 * (B ^ k * B) := by omega
      rw [Nat.pow_succ, Nat.add_mul, Nat.add_comm (c * _)]; exact Nat.add_le_add hB2 h2
    apply evalCode_mono hbudget
    unfold evalCode OracleTapeMachine.evaluate
    rw [decodeProgram_encode, run_add, show initial (pairWord x []) =
      (0, (([], (List.replicate x.length (some true) ++ some false :: x.map some).head?.getD none,
        (List.replicate x.length (some true) ++ some false :: x.map some).tail), blank)) by
      simp [initial, BinaryMachine.initial, pairWord, OracleCircuit.unary, List.map_append, List.append_assoc]]
    dsimp only [full]
    rw [stripUnary_steps hp A x.length [] (x.map some), List.append_nil]
    let t0 : Tapes := ((List.replicate (x.length + 1) none, (x.map some).head?.getD none, (x.map some).tail), blank)
    have hpre : stripUnaryPrefix.length = 3 := rfl
    have hrel := run_append_relocate stripUnaryPrefix p A (c * (x.length + 1) ^ k) 0 t0
    simp only [hpre, Nat.add_zero] at hrel
    rw [hrel]
    have hout := output_append_relocate stripUnaryPrefix p
      (run p A (c * (x.length + 1) ^ k) (0, t0)).1 (run p A (c * (x.length + 1) ^ k) (0, t0)).2
    simp only [hpre] at hout
    have heq_cfg : ConfigEquiv (0, t0) (initial x) :=
      ⟨rfl, ⟨⟨[], x.length + 1, 0, by simp [t0], rfl⟩, rfl, BlankEq.refl _⟩, TapeEquiv.refl _⟩
    rw [hout, output_congr p (run_congr p A _ heq_cfg)]
    exact he x
  exact ⟨fun hL => ⟨[], by simp, by rw [hrun x, hL]⟩,
    fun ⟨w, hw, hev⟩ => by
      obtain rfl := List.eq_nil_of_length_eq_zero (by simpa using hw)
      exact Option.some.inj ((hrun x).symm.trans hev)⟩

/-! ### Section 3: Fixed-Width Zipper Tableau & `compileOracleVerifier` (`#72` Part 1) -/

private abbrev Sym2 := Bool × Bool
private abbrev SimTape := List Sym2 × (Sym2 × List Sym2)

private def blankSym2 : Sym2 := (false, false)
private def toSym (s : Sym2) : Symbol := if s.1 then some s.2 else none
private def ofSym : Symbol → Sym2 | none => (false, false) | some b => (true, b)

@[simp] private theorem toSym_ofSym (s : Symbol) : toSym (ofSym s) = s := by cases s <;> rfl

private def symCodeMatch (s : Sym2) : Nat → Bool
  | 0 => !s.1 | 1 => s.1 && !s.2 | 2 => s.1 && s.2 | _ => false

private theorem symCodeMatch_eq_decide (s : Sym2) (c : Nat) :
    symCodeMatch s c = decide (Encodable.encode (toSym s) = c) := by
  rcases s with ⟨_ | _, _ | _⟩ <;> rcases c with _ | _ | _ | c
  all_goals simp [symCodeMatch, toSym]

private def toActualTape (st : SimTape) : Tape :=
  (st.1.map toSym, toSym st.2.1, st.2.2.map toSym)

private def simLeft (st : SimTape) : SimTape :=
  (st.1.tail ++ [blankSym2], st.1.head?.getD blankSym2, st.2.1 :: st.2.2.take (st.2.2.length - 1))

private def simRight (st : SimTape) : SimTape :=
  (st.2.1 :: st.1.take (st.1.length - 1), st.2.2.head?.getD blankSym2, st.2.2.tail ++ [blankSym2])

private def simWrite (s : Sym2) (st : SimTape) : SimTape := (st.1, (s, st.2.2))

private def applyTapeOps (st : SimTape) (fL fR fWN fWF fWT : Bool) : SimTape :=
  if fL then simLeft st
  else if fR then simRight st
  else if fWN then simWrite (false, false) st
  else if fWF then simWrite (true, false) st
  else if fWT then simWrite (true, true) st
  else st

private def SimTapeInv (M rem : Nat) (actual : Tape) (st : SimTape) : Prop :=
  rem < M ∧ st.1.length = M ∧ st.2.2.length = M ∧ TapeEquiv actual (toActualTape st) ∧
    ∀ i, M - rem ≤ i → i < M →
      toSym (st.1.getD i blankSym2) = none ∧ toSym (st.2.2.getD i blankSym2) = none

private theorem take_pred_blankEq_of_last_none :
    ∀ (xs : List Sym2), 0 < xs.length → toSym (xs.getD (xs.length - 1) blankSym2) = none →
      BlankEq (xs.map toSym) ((xs.take (xs.length - 1)).map toSym)
  | [], h, _ => by simp at h
  | [s], _, hlast => ⟨[], 1, 0, by simpa using hlast, rfl⟩
  | s :: b :: xs, _, hlast => by
      have ih := take_pred_blankEq_of_last_none (b :: xs) (by simp) (by simpa using hlast)
      simpa using ih.cons (toSym s)

private theorem simLeft_inv {M r : Nat} {actual : Tape} {st : SimTape}
    (h : SimTapeInv M (r + 1) actual st) :
    SimTapeInv M r (BinaryMachine.left actual) (simLeft st) := by
  obtain ⟨hrem, hl1, hl2, heq, hbl⟩ := h
  have hpos : 0 < M := by omega
  have hlastR := (hbl (M - 1) (by omega) (by omega)).2
  refine ⟨by omega, by simp [simLeft, hl1]; omega, by simp [simLeft, hl2]; omega, ?_, ?_⟩
  · apply heq.left.trans
    refine ⟨?_, ?_, ?_⟩
    · dsimp [BinaryMachine.left, toActualTape, simLeft]
      rw [List.map_append, List.map_tail]
      exact ⟨(st.1.map toSym).tail, 0, 1, by simp, rfl⟩
    · dsimp [BinaryMachine.left, toActualTape, simLeft]; cases st.1 <;> rfl
    · dsimp [BinaryMachine.left, toActualTape, simLeft]
      exact (take_pred_blankEq_of_last_none st.2.2 (hl2 ▸ hpos) (hl2 ▸ hlastR)).cons (toSym st.2.1)
  · intro i hlo hhi
    simp only [List.getD_eq_getElem?_getD] at hbl ⊢
    constructor
    · dsimp [simLeft]
      by_cases hlast : i = M - 1
      · subst hlast
        have hge : st.1.tail.length ≤ M - 1 := by simp [hl1]
        rw [List.getElem?_append_right hge]
        have hsub : M - 1 - (M - 1) = 0 := by omega
        simp [hl1, hsub, blankSym2, toSym]
      · have hlt : i < st.1.tail.length := by simp [hl1]; omega
        rw [List.getElem?_append_left hlt]
        cases hst1 : st.1 with
        | nil => simp [hst1] at hl1; omega
        | cons _ tl =>
            have hget : tl[i]? = st.1[i + 1]? := by simp [hst1]
            simpa [List.tail_cons, hget] using (hbl (i + 1) (by omega) (by omega)).1
    · dsimp [simLeft]
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      have hj : j < (st.2.2.take (st.2.2.length - 1)).length := by simp [hl2]; omega
      have hj' : j < st.2.2.length := by omega
      rw [List.getElem?_cons_succ, List.getElem?_eq_getElem hj, List.getElem_take]
      simpa [List.getElem?_eq_getElem hj'] using (hbl j (by omega) (by omega)).2

private theorem simRight_inv {M r : Nat} {actual : Tape} {st : SimTape}
    (h : SimTapeInv M (r + 1) actual st) :
    SimTapeInv M r (BinaryMachine.right actual) (simRight st) := by
  obtain ⟨hrem, hl1, hl2, heq, hbl⟩ := h
  have hpos : 0 < M := by omega
  have hlastL := (hbl (M - 1) (by omega) (by omega)).1
  refine ⟨by omega, by simp [simRight, hl1]; omega, by simp [simRight, hl2]; omega, ?_, ?_⟩
  · apply heq.right.trans
    refine ⟨?_, ?_, ?_⟩
    · dsimp [BinaryMachine.right, toActualTape, simRight]
      exact (take_pred_blankEq_of_last_none st.1 (hl1 ▸ hpos) (hl1 ▸ hlastL)).cons (toSym st.2.1)
    · dsimp [BinaryMachine.right, toActualTape, simRight]; cases st.2.2 <;> rfl
    · dsimp [BinaryMachine.right, toActualTape, simRight]
      rw [List.map_append, List.map_tail]
      exact ⟨(st.2.2.map toSym).tail, 0, 1, by simp, rfl⟩
  · intro i hlo hhi
    simp only [List.getD_eq_getElem?_getD] at hbl ⊢
    constructor
    · dsimp [simRight]
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      have hj : j < (st.1.take (st.1.length - 1)).length := by simp [hl1]; omega
      have hj' : j < st.1.length := by omega
      rw [List.getElem?_cons_succ, List.getElem?_eq_getElem hj, List.getElem_take]
      simpa [List.getElem?_eq_getElem hj'] using (hbl j (by omega) (by omega)).1
    · dsimp [simRight]
      by_cases hlast : i = M - 1
      · subst hlast
        have hge : st.2.2.tail.length ≤ M - 1 := by simp [hl2]
        rw [List.getElem?_append_right hge]
        have hsub : M - 1 - (M - 1) = 0 := by omega
        simp [hl2, hsub, blankSym2, toSym]
      · have hlt : i < st.2.2.tail.length := by simp [hl2]; omega
        rw [List.getElem?_append_left hlt]
        cases hst2 : st.2.2 with
        | nil => simp [hst2] at hl2; omega
        | cons _ tl =>
            have hget : tl[i]? = st.2.2[i + 1]? := by simp [hst2]
            simpa [List.tail_cons, hget] using (hbl (i + 1) (by omega) (by omega)).2

private theorem simWrite_inv {M r : Nat} (s : Sym2) {actual : Tape} {st : SimTape}
    (h : SimTapeInv M (r + 1) actual st) :
    SimTapeInv M r (BinaryMachine.write (toSym s) actual) (simWrite s st) :=
  ⟨Nat.lt_of_succ_lt h.1, h.2.1, h.2.2.1, h.2.2.2.1.write (toSym s), fun i hlo hhi => h.2.2.2.2 i (by omega) hhi⟩

private theorem simStay_inv {M r : Nat} {actual : Tape} {st : SimTape}
    (h : SimTapeInv M (r + 1) actual st) : SimTapeInv M r actual st :=
  ⟨Nat.lt_of_succ_lt h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun i hlo hhi => h.2.2.2.2 i (by omega) hhi⟩

private def countPres : List Sym2 → Nat
  | [] => 0
  | s :: xs => (if s.1 then 1 else 0) + countPres xs

private theorem countPres_append_blank (xs : List Sym2) :
    countPres (xs ++ [blankSym2]) = countPres xs := by
  induction xs with | nil => rfl | cons s xs ih => simp [countPres, ih]

private theorem countPres_take_le : ∀ (n : Nat) (xs : List Sym2), countPres (xs.take n) ≤ countPres xs
  | 0, _ => Nat.zero_le _
  | _ + 1, [] => Nat.le_refl _
  | n + 1, _ :: xs => by
      have ih := countPres_take_le n xs
      simp only [List.take_succ_cons, countPres]; omega

private def tapePresWeight (st : SimTape) : Nat :=
  countPres st.1 + (if st.2.1.1 then 1 else 0) + countPres st.2.2

private theorem tapePresWeight_applyTapeOps (st : SimTape) (fL fR fWN fWF fWT : Bool) :
    tapePresWeight (applyTapeOps st fL fR fWN fWF fWT) ≤ tapePresWeight st + 1 := by
  unfold applyTapeOps
  split_ifs
  · dsimp [tapePresWeight, simLeft]; rw [countPres_append_blank]
    have h1 : countPres st.1.tail + (if (st.1.head?.getD blankSym2).1 then 1 else 0) = countPres st.1 := by
      rcases st.1 with _ | ⟨⟨_ | _, _⟩, tl⟩ <;> simp [countPres, blankSym2, Nat.add_comm]
    have h2 := countPres_take_le (st.2.2.length - 1) st.2.2
    rcases st.2.1 with ⟨_ | _, _⟩ <;> simp only [countPres] at * <;> omega
  · dsimp [tapePresWeight, simRight]; rw [countPres_append_blank]
    have h1 := countPres_take_le (st.1.length - 1) st.1
    have h2 : (if (st.2.2.head?.getD blankSym2).1 then 1 else 0) + countPres st.2.2.tail = countPres st.2.2 := by
      rcases st.2.2 with _ | ⟨⟨_ | _, _⟩, tl⟩ <;> simp [countPres, blankSym2]
    rcases st.2.1 with ⟨_ | _, _⟩ <;> simp only [countPres] at * <;> omega
  all_goals dsimp [tapePresWeight, simWrite]; rcases st.2.1 with ⟨_ | _, _⟩ <;> omega

private theorem readQuery_take_of_countPres_lt :
    ∀ (xs : List Sym2) (rest : List Symbol), countPres xs < xs.length →
      readQuery (xs.map toSym ++ rest) = readQuery (xs.map toSym) ∧
      (readQuery (xs.map toSym)).length < xs.length
  | [], _, h => by simp [countPres] at h
  | s :: xs, rest, h => by
      cases hs : s.1 with
      | false => simp [toSym, hs, readQuery]
      | true =>
          simp only [countPres, hs, ↓reduceIte, List.length_cons] at h
          obtain ⟨heq, hlt⟩ := readQuery_take_of_countPres_lt xs rest (by omega)
          simp [toSym, hs, readQuery, heq, hlt]

private def firstBlankAt (qSeq : List Sym2) (m : Nat) : Bool :=
  ((List.range m).all fun j => (qSeq.getD j blankSym2).1) && !(qSeq.getD m blankSym2).1

private theorem firstBlankAt_eq_decide {qSeq : List Sym2} (hcnt : countPres qSeq < qSeq.length) :
    ∀ m < qSeq.length,
      firstBlankAt qSeq m = decide (m = (readQuery (qSeq.map toSym)).length) ∧
      (m = (readQuery (qSeq.map toSym)).length →
        (List.range m).map (fun j => (qSeq.getD j blankSym2).2) = readQuery (qSeq.map toSym)) := by
  induction qSeq with
  | nil => simp [countPres] at hcnt
  | cons s xs ih =>
      intro m hm
      cases hs : s.1 with
      | false =>
          cases m with
          | zero => simp [firstBlankAt, toSym, hs, readQuery]
          | succ k =>
              have h0 : ((List.range (k + 1)).all fun j => ((s :: xs).getD j blankSym2).1) = false := by
                rw [List.range_succ_eq_map, List.all_cons]; simp [hs]
              unfold firstBlankAt; rw [h0]; simp [toSym, hs, readQuery]
      | true =>
          simp only [countPres, hs, ↓reduceIte, List.length_cons] at hcnt hm
          cases m with
          | zero => simp [firstBlankAt, toSym, hs, readQuery]
          | succ k =>
              obtain ⟨hfb, hword⟩ := ih (by omega) k (by omega)
              have hall_step : ((List.range (k + 1)).all fun j => ((s :: xs).getD j blankSym2).1) =
                  ((List.range k).all fun j => (xs.getD j blankSym2).1) := by
                rw [List.range_succ_eq_map, List.all_cons]; simp [hs, List.all_map]; rfl
              have hfb_step : firstBlankAt (s :: xs) (k + 1) = firstBlankAt xs k := by
                unfold firstBlankAt; rw [hall_step]; rfl
              rw [hfb_step, hfb]
              refine ⟨by simp [toSym, hs, readQuery], fun hk => ?_⟩
              have hk' : k = (readQuery (xs.map toSym)).length := by simpa [toSym, hs, readQuery] using hk
              rw [List.range_succ_eq_map, List.map_cons, List.map_map]
              change s.2 :: (List.range k).map (fun j => (xs.getD j blankSym2).2) = _
              rw [hword hk']; simp [toSym, hs, readQuery]

private theorem mux_oracle_eq (A : Word → Bool) {M T : Nat} {actualQt : Tape} {qTape : SimTape}
    (hl2 : qTape.2.2.length = M) (heq : TapeEquiv actualQt (toActualTape qTape))
    (hMT : T ≤ M) (hw : tapePresWeight qTape < T) :
    let qSeq := (qTape.2.1 :: qTape.2.2).take T
    ((List.range T).any fun m =>
      firstBlankAt qSeq m && A ((List.range m).map fun j => (qSeq.getD j blankSym2).2)) =
      A (queryWord actualQt) := by
  dsimp only
  set qSeq := (qTape.2.1 :: qTape.2.2).take T
  have hlen : qSeq.length = T := by simp [qSeq, hl2]; omega
  have hcnt : countPres qSeq < qSeq.length := by
    rw [hlen]
    have h1 := countPres_take_le T (qTape.2.1 :: qTape.2.2)
    dsimp only [qSeq, tapePresWeight, countPres] at h1 hw ⊢; omega
  have hsplit : (qTape.2.1 :: qTape.2.2).map toSym =
      qSeq.map toSym ++ ((qTape.2.1 :: qTape.2.2).drop T).map toSym := by
    rw [← List.map_append, List.take_append_drop]
  obtain ⟨hrq_eq, hrq_lt⟩ := readQuery_take_of_countPres_lt qSeq
    (((qTape.2.1 :: qTape.2.2).drop T).map toSym) hcnt
  have hqw : queryWord actualQt = readQuery (qSeq.map toSym) := by
    rw [heq.queryWord_eq]; unfold queryWord toActualTape
    simpa only [← List.map_cons, hsplit] using hrq_eq
  rw [hqw]
  set m₀ := (readQuery (qSeq.map toSym)).length
  have hm₀ : m₀ < T := hlen ▸ hrq_lt
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true]
  constructor
  · rintro ⟨m, hm, hfb, hA⟩
    obtain ⟨heq_m, hword⟩ := firstBlankAt_eq_decide hcnt m (hlen ▸ hm)
    rw [heq_m, decide_eq_true_eq] at hfb; rwa [← hword hfb]
  · intro hA
    obtain ⟨heq_m, hword⟩ := firstBlankAt_eq_decide hcnt m₀ (hlen ▸ hm₀)
    exact ⟨m₀, hm₀, by rw [heq_m]; exact decide_eq_true rfl, by rwa [hword rfl]⟩

private def simAcceptNow (p : Program) (curQ : Nat) (wH qH : Sym2) : Bool :=
  let idx := 3 * Encodable.encode (toSym wH) + Encodable.encode (toSym qH)
  match (p[curQ]?).bind fun row => row[idx]? with
  | some (_, _, 0) => wH.1 && wH.2
  | _ => false

private theorem simAcceptNow_eq_output (p : Program) {actual : Config} {wH qH : Sym2}
    (hw : actual.2.1.2.1 = toSym wH) (hq : actual.2.2.2.1 = toSym qH) :
    simAcceptNow p actual.1 wH qH = decide (OracleFuel.output (machine p) actual = some true) := by
  unfold simAcceptNow OracleFuel.output machine OracleTapeMachine.lookup
  dsimp only
  rw [← hw, ← hq]
  rcases (p[actual.1]?).bind (fun row => row[3 * Encodable.encode actual.2.1.2.1 + Encodable.encode actual.2.2.2.1]?) with _ | ⟨qF, qT, _ | op⟩
  · simp
  · rcases wH with ⟨_ | _, _ | _⟩ <;> simp [hw, toSym]
  · dsimp only
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    by_cases h11 : op + 1 = 11
    · simp only [h11, ↓reduceIte]; split_ifs <;> simp
    · simp only [h11, ↓reduceIte]; split_ifs
      · cases ordinary (op + 1) actual.2 <;> simp
      · simp

private def cellLeadsToState (p : Program) (q wc qc target : Nat) : Nat :=
  let Q := p.length
  if q < Q then
    match (p[q]?).bind fun row => row[3 * wc + qc]? with
    | none => if target = q then 1 else 0
    | some (qF, qT, op) =>
        if op = 0 then if target = q then 1 else 0
        else if op = 11 then
          if qF < Q ∧ qT < Q then
            if qF = target ∧ qT = target then 1
            else if qF = target then 2
            else if qT = target then 3
            else 0
          else if target = q then 1 else 0
        else if qF < Q ∧ (1 ≤ op ∧ op ≤ 10) then if qF = target then 1 else 0
        else if target = q then 1 else 0
  else if target = q then 1 else 0

private def cellHasOp (p : Program) (q wc qc targetOp : Nat) : Bool :=
  let Q := p.length
  if q < Q then
    match (p[q]?).bind fun row => row[3 * wc + qc]? with
    | some (qF, _, op) => decide (qF < Q ∧ op = targetOp)
    | none => false
  else false

private def simNextState (p : Program) (curQ : Nat) (wH qH : Sym2) (oAns : Bool) : Nat :=
  let Q := p.length
  let wc := Encodable.encode (toSym wH); let qc := Encodable.encode (toSym qH)
  if curQ < Q then
    match (p[curQ]?).bind fun row => row[3 * wc + qc]? with
    | none => curQ
    | some (qF, qT, op) =>
        if op = 0 then curQ
        else if op = 11 then if qF < Q ∧ qT < Q then if oAns then qT else qF else curQ
        else if qF < Q ∧ (1 ≤ op ∧ op ≤ 10) then qF
        else curQ
  else curQ

private def simHasOp (p : Program) (curQ : Nat) (wH qH : Sym2) (targetOp : Nat) : Bool :=
  cellHasOp p curQ (Encodable.encode (toSym wH)) (Encodable.encode (toSym qH)) targetOp

private def simStep (p : Program) (curQ : Nat) (wTape qTape : SimTape) (oAns : Bool) :
    Nat × (SimTape × SimTape) :=
  let wH := wTape.2.1; let qH := qTape.2.1
  (simNextState p curQ wH qH oAns,
   (applyTapeOps wTape (simHasOp p curQ wH qH 1) (simHasOp p curQ wH qH 2)
      (simHasOp p curQ wH qH 3) (simHasOp p curQ wH qH 4) (simHasOp p curQ wH qH 5),
    applyTapeOps qTape (simHasOp p curQ wH qH 6) (simHasOp p curQ wH qH 7)
      (simHasOp p curQ wH qH 8) (simHasOp p curQ wH qH 9) (simHasOp p curQ wH qH 10)))

private theorem simStep_matches_run (p : Program) (A : Word → Bool) {M r : Nat}
    {actual : Config} {curQ : Nat} {wTape qTape : SimTape}
    (hq_eq : actual.1 = curQ) (hcur : curQ ≤ p.length)
    (hw_inv : SimTapeInv M (r + 1) actual.2.1 wTape)
    (hq_inv : SimTapeInv M (r + 1) actual.2.2 qTape) :
    let nextActual := run p A 1 actual
    let res := simStep p curQ wTape qTape (A (queryWord actual.2.2))
    nextActual.1 = res.1 ∧ res.1 ≤ p.length ∧
      SimTapeInv M r nextActual.2.1 res.2.1 ∧
      SimTapeInv M r nextActual.2.2 res.2.2 ∧
      tapePresWeight res.2.2 ≤ tapePresWeight qTape + 1 := by
  dsimp only [simStep]
  have hwH : actual.2.1.2.1 = toSym wTape.2.1 := hw_inv.2.2.2.1.2.1
  have hqH : actual.2.2.2.1 = toSym qTape.2.1 := hq_inv.2.2.2.1.2.1
  have hw_wt := tapePresWeight_applyTapeOps qTape
    (simHasOp p curQ wTape.2.1 qTape.2.1 6) (simHasOp p curQ wTape.2.1 qTape.2.1 7)
    (simHasOp p curQ wTape.2.1 qTape.2.1 8) (simHasOp p curQ wTape.2.1 qTape.2.1 9)
    (simHasOp p curQ wTape.2.1 qTape.2.1 10)
  have hord_none (op : Nat) (h0 : op ≠ 0) (hop : ¬(1 ≤ op ∧ op ≤ 10)) : ordinary op actual.2 = none := by
    unfold ordinary; have h5 : ¬op ≤ 5 := by omega
    have hbad : op - 5 ≠ 1 ∧ op - 5 ≠ 2 ∧ op - 5 ≠ 3 ∧ op - 5 ≠ 4 ∧ op - 5 ≠ 5 := by omega
    simp [h5, BinaryMachine.action, hbad.1, hbad.2.1, hbad.2.2.1, hbad.2.2.2.1, hbad.2.2.2.2]
  refine ⟨?_, ?_, ?_, ?_, hw_wt⟩
  all_goals
    try unfold run
    try unfold machine
    try unfold OracleTapeMachine.lookup
    try unfold simNextState
    try unfold simHasOp
    try unfold cellHasOp
    dsimp only
    try rw [hq_eq]
    try rw [hwH]
    try rw [hqH]
  · by_cases hlt : curQ < p.length
    · simp only [hlt, ↓reduceIte]
      rcases (p[curQ]?).bind (fun row => row[3 * Encodable.encode (toSym wTape.2.1) + Encodable.encode (toSym qTape.2.1)]?) with _ | ⟨qF, qT, op⟩
      · exact hq_eq
      · dsimp only
        by_cases h0 : op = 0; · simp [h0, hq_eq]
        simp only [h0, ↓reduceIte]
        by_cases h11 : op = 11
        · simp only [h11, ↓reduceIte]
          by_cases hv : qF < p.length ∧ qT < p.length <;> simp [hv, run, hq_eq]
        simp only [h11, ↓reduceIte]
        by_cases hv : qF < p.length
        · simp only [hv, true_and, ↓reduceIte]
          by_cases hop : 1 ≤ op ∧ op ≤ 10
          · simp only [hop, and_self, ↓reduceIte]
            have hc : op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 4 ∨ op = 5 ∨ op = 6 ∨ op = 7 ∨ op = 8 ∨ op = 9 ∨ op = 10 := by omega
            rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              simp [run, ordinary, BinaryMachine.action]
          · simp [hop, hord_none op h0 hop, hq_eq]
        · simp [hv, hq_eq]
    · simp [hlt, List.getElem?_eq_none (by omega : p.length ≤ curQ), hq_eq]
  · by_cases hlt : curQ < p.length
    · simp only [hlt, ↓reduceIte]
      rcases (p[curQ]?).bind (fun row => row[3 * Encodable.encode (toSym wTape.2.1) + Encodable.encode (toSym qTape.2.1)]?) with _ | ⟨qF, qT, op⟩
      · exact hcur
      · dsimp only; split_ifs <;> omega
    · simp only [hlt, ↓reduceIte]; exact hcur
  · by_cases hlt : curQ < p.length
    · simp only [hlt, ↓reduceIte]
      rcases (p[curQ]?).bind (fun row => row[3 * Encodable.encode (toSym wTape.2.1) + Encodable.encode (toSym qTape.2.1)]?) with _ | ⟨qF, qT, op⟩
      · simpa [applyTapeOps] using simStay_inv hw_inv
      · dsimp only
        by_cases h0 : op = 0; · subst h0; simpa [applyTapeOps] using simStay_inv hw_inv
        simp only [h0, ↓reduceIte]
        by_cases h11 : op = 11
        · simp only [h11, ↓reduceIte]
          by_cases hv : qF < p.length ∧ qT < p.length <;> simpa [hv, run, applyTapeOps] using simStay_inv hw_inv
        simp only [h11, ↓reduceIte]
        by_cases hv : qF < p.length
        · simp only [hv, true_and, ↓reduceIte]
          by_cases hop : 1 ≤ op ∧ op ≤ 10
          · have hc : op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 4 ∨ op = 5 ∨ op = 6 ∨ op = 7 ∨ op = 8 ∨ op = 9 ∨ op = 10 := by omega
            rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · simpa [run, ordinary, BinaryMachine.action, applyTapeOps] using simLeft_inv hw_inv
            · simpa [run, ordinary, BinaryMachine.action, applyTapeOps] using simRight_inv hw_inv
            · simpa [run, ordinary, BinaryMachine.action, applyTapeOps, toSym] using simWrite_inv (false, false) hw_inv
            · simpa [run, ordinary, BinaryMachine.action, applyTapeOps, toSym] using simWrite_inv (true, false) hw_inv
            · simpa [run, ordinary, BinaryMachine.action, applyTapeOps, toSym] using simWrite_inv (true, true) hw_inv
            all_goals simpa [run, ordinary, BinaryMachine.action, applyTapeOps] using simStay_inv hw_inv
          · have hno : op ≠ 1 ∧ op ≠ 2 ∧ op ≠ 3 ∧ op ≠ 4 ∧ op ≠ 5 := by omega
            simpa [hord_none op h0 hop, applyTapeOps, hno.1, hno.2.1, hno.2.2.1, hno.2.2.2.1, hno.2.2.2.2] using simStay_inv hw_inv
        · simpa [hv, applyTapeOps] using simStay_inv hw_inv
    · simpa [hlt, List.getElem?_eq_none (by omega : p.length ≤ curQ), applyTapeOps] using simStay_inv hw_inv
  · by_cases hlt : curQ < p.length
    · simp only [hlt, ↓reduceIte]
      rcases (p[curQ]?).bind (fun row => row[3 * Encodable.encode (toSym wTape.2.1) + Encodable.encode (toSym qTape.2.1)]?) with _ | ⟨qF, qT, op⟩
      · simpa [applyTapeOps] using simStay_inv hq_inv
      · dsimp only
        by_cases h0 : op = 0; · subst h0; simpa [applyTapeOps] using simStay_inv hq_inv
        simp only [h0, ↓reduceIte]
        by_cases h11 : op = 11
        · simp only [h11, ↓reduceIte]
          by_cases hv : qF < p.length ∧ qT < p.length <;> simpa [hv, run, applyTapeOps] using simStay_inv hq_inv
        simp only [h11, ↓reduceIte]
        by_cases hv : qF < p.length
        · simp only [hv, true_and, ↓reduceIte]
          by_cases hop : 1 ≤ op ∧ op ≤ 10
          · have hc : op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 4 ∨ op = 5 ∨ op = 6 ∨ op = 7 ∨ op = 8 ∨ op = 9 ∨ op = 10 := by omega
            rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · simpa [run, ordinary, BinaryMachine.action, applyTapeOps] using simStay_inv hq_inv
            · simpa [run, ordinary, BinaryMachine.action, applyTapeOps] using simStay_inv hq_inv
            · simpa [run, ordinary, BinaryMachine.action, applyTapeOps] using simStay_inv hq_inv
            · simpa [run, ordinary, BinaryMachine.action, applyTapeOps] using simStay_inv hq_inv
            · simpa [run, ordinary, BinaryMachine.action, applyTapeOps] using simStay_inv hq_inv
            · simpa [run, ordinary, BinaryMachine.action, applyTapeOps] using simLeft_inv hq_inv
            · simpa [run, ordinary, BinaryMachine.action, applyTapeOps] using simRight_inv hq_inv
            · simpa [run, ordinary, BinaryMachine.action, applyTapeOps, toSym] using simWrite_inv (false, false) hq_inv
            · simpa [run, ordinary, BinaryMachine.action, applyTapeOps, toSym] using simWrite_inv (true, false) hq_inv
            · simpa [run, ordinary, BinaryMachine.action, applyTapeOps, toSym] using simWrite_inv (true, true) hq_inv
          · have hno : op ≠ 6 ∧ op ≠ 7 ∧ op ≠ 8 ∧ op ≠ 9 ∧ op ≠ 10 := by omega
            simpa [hord_none op h0 hop, applyTapeOps, hno.1, hno.2.1, hno.2.2.1, hno.2.2.2.1, hno.2.2.2.2] using simStay_inv hq_inv
        · simpa [hv, applyTapeOps] using simStay_inv hq_inv
    · simpa [hlt, List.getElem?_eq_none (by omega : p.length ≤ curQ), applyTapeOps] using simStay_inv hq_inv

/-! ### Section 3.2: Functional `evalWire` Gate Builder & Generic `emitList` -/

private abbrev GateT := Nat × (Nat × (Nat × List Nat))

private def toGate (g : GateT) : Gate :=
  if g.1 = 0 then .falsum else if g.1 = 1 then .verum else if g.1 = 2 then .input g.2.1
  else if g.1 = 3 then .neg g.2.1 else if g.1 = 4 then .conj g.2.1 g.2.2.1
  else if g.1 = 5 then .oracle g.2.2.2 else .falsum

private def encodeGateT (g : GateT) : Word :=
  if g.1 = 0 then [false, false, false]
  else if g.1 = 1 then [false, false, true]
  else if g.1 = 2 then [false, true, false] ++ unary g.2.1
  else if g.1 = 3 then [false, true, true] ++ unary g.2.1
  else if g.1 = 4 then [true, false, false] ++ unary g.2.1 ++ unary g.2.2.1
  else if g.1 = 5 then [true, false, true] ++ unary g.2.2.2.length ++ fields g.2.2.2
  else [false, false, false]

private theorem encodeGateT_eq (g : GateT) : encodeGateT g = encodeGate (toGate g) := by
  unfold encodeGateT toGate
  rcases g with ⟨_ | _ | _ | _ | _ | _ | _, i, j, us⟩ <;> simp [encodeGate]

private def clampIdx (n u : Nat) : Nat := if u < n then u else 0

private def emitInput (vc : Nat) (gs : List GateT) (i : Nat) : List GateT × Nat :=
  if i < vc then (gs ++ [(2, i, 0, [])], gs.length) else (gs ++ [(0, 0, 0, [])], gs.length)

private def emitNot (gs : List GateT) (u : Nat) : List GateT × Nat :=
  (gs ++ [(3, clampIdx gs.length u, 0, [])], gs.length)

private def emitAnd (gs : List GateT) (u v : Nat) : List GateT × Nat :=
  (gs ++ [(4, clampIdx gs.length u, clampIdx gs.length v, [])], gs.length)

private def emitOr (gs : List GateT) (u v : Nat) : List GateT × Nat :=
  let r1 := emitNot gs u
  let r2 := emitNot r1.1 v
  let r3 := emitAnd r2.1 r1.2 r2.2
  emitNot r3.1 r3.2

private def emitMux (gs : List GateT) (c wt wf : Nat) : List GateT × Nat :=
  let r1 := emitAnd gs c wt
  let r2 := emitNot r1.1 c
  let r3 := emitAnd r2.1 r2.2 wf
  emitOr r3.1 r1.2 r3.2

private def emitOracle (gs : List GateT) (us : List Nat) : List GateT × Nat :=
  (gs ++ [(5, 0, 0, us.map (clampIdx gs.length))], gs.length)

private def emitAll (gs : List GateT) (us : List Nat) : List GateT × Nat :=
  us.foldl (fun acc u => emitAnd acc.1 acc.2 u) (gs, 1)

private def emitAny (gs : List GateT) (us : List Nat) : List GateT × Nat :=
  us.foldl (fun acc u => emitOr acc.1 acc.2 u) (gs, 0)

private def emitList {α β : Type*} (gs : List GateT) (xs : List α)
    (step : List GateT → α → List GateT × β) : List GateT × List β :=
  xs.foldl (fun acc x => let r := step acc.1 x; (r.1, acc.2 ++ [r.2])) (gs, [])

private def baseGates : List GateT := [(0, 0, 0, []), (1, 0, 0, [])]

private def ValidGates (vc : Nat) (gs : List Gate) : Prop :=
  ∀ i : Nat, (hi : i < gs.length) → (gs[i]).valid vc i = true

private def Extends (gs gs' : List GateT) : Prop := ∃ ext, gs' = gs ++ ext

private theorem Extends.refl (gs : List GateT) : Extends gs gs := ⟨[], by simp⟩
private theorem Extends.trans {a b c : List GateT} (h1 : Extends a b) (h2 : Extends b c) : Extends a c := by
  rcases h1 with ⟨e1, rfl⟩; rcases h2 with ⟨e2, rfl⟩; exact ⟨e1 ++ e2, by simp [List.append_assoc]⟩
private theorem Extends.length_le {a b : List GateT} (h : Extends a b) : a.length ≤ b.length := by
  rcases h with ⟨_, rfl⟩; simp

private def GoodBuilder (vc R : Nat) (gs : List GateT) : Prop :=
  Extends baseGates gs ∧ ValidGates vc (gs.map toGate) ∧
    ∀ g ∈ gs, g.1 = 5 → g.2.2.2.length ≤ R

private theorem GoodBuilder.pos {vc R : Nat} {gs : List GateT} (h : GoodBuilder vc R gs) :
    2 ≤ gs.length := by
  simpa [baseGates] using h.1.length_le

private def evalWire (A : Word → Bool) (z : Word) (gs : List GateT) (w : Nat) : Bool :=
  OracleCircuit.lookup (evalGates A z (gs.map toGate) []) w

private theorem evalGates_suffix (A : Word → Bool) (z : Word) :
    ∀ (ext : List Gate) (vs : Word), ∃ sfx, evalGates A z ext vs = vs ++ sfx
  | [], vs => ⟨[], by simp [evalGates]⟩
  | g :: gs, vs => by
      obtain ⟨sfx, hsfx⟩ := evalGates_suffix A z gs (vs ++ [g.eval A z vs])
      exact ⟨g.eval A z vs :: sfx, by simpa [evalGates, List.append_assoc] using hsfx⟩

private theorem evalGates_length (A : Word → Bool) (z : Word) :
    ∀ (gs : List Gate) (vs : Word), (evalGates A z gs vs).length = vs.length + gs.length
  | [], vs => by simp [evalGates]
  | g :: gs, vs => by simp [evalGates, evalGates_length A z gs]; omega

private theorem evalWire_mono {A : Word → Bool} {z : Word} {gs gs' : List GateT}
    (he : Extends gs gs') {w : Nat} (hw : w < gs.length) :
    evalWire A z gs' w = evalWire A z gs w := by
  obtain ⟨ext, rfl⟩ := he
  unfold evalWire OracleCircuit.lookup
  rw [List.map_append, evalGates_append]
  obtain ⟨sfx, hsfx⟩ := evalGates_suffix A z (ext.map toGate) (evalGates A z (gs.map toGate) [])
  have hvlen : (evalGates A z (gs.map toGate) []).length = gs.length := by
    simpa using evalGates_length A z (gs.map toGate) []
  rw [hsfx, List.getElem?_append_left (hvlen ▸ hw)]

private theorem baseGates_good (vc R : Nat) : GoodBuilder vc R baseGates := by
  refine ⟨Extends.refl _, ?_, ?_⟩
  · intro i hi
    have : i = 0 ∨ i = 1 := by simp [baseGates] at hi; omega
    rcases this with rfl | rfl <;> rfl
  · intro g hg h5; simp [baseGates] at hg; rcases hg with rfl | rfl <;> simp at h5

private theorem evalWire_zero {vc R : Nat} {gs : List GateT} (hg : GoodBuilder vc R gs)
    (A : Word → Bool) (z : Word) : evalWire A z gs 0 = false := by
  rw [evalWire_mono hg.1 (by simp [baseGates] : 0 < baseGates.length)]; rfl

private theorem evalWire_one {vc R : Nat} {gs : List GateT} (hg : GoodBuilder vc R gs)
    (A : Word → Bool) (z : Word) : evalWire A z gs 1 = true := by
  rw [evalWire_mono hg.1 (by simp [baseGates] : 1 < baseGates.length)]; rfl

private theorem validGates_snoc {vc : Nat} {gs : List Gate} {g : Gate}
    (hgs : ValidGates vc gs) (hg : g.valid vc gs.length = true) : ValidGates vc (gs ++ [g]) := by
  intro i hi
  by_cases hlt : i < gs.length
  · simpa [List.getElem_append_left hlt] using hgs i hlt
  · obtain rfl : i = gs.length := by simp at hi; omega
    simpa using hg

private theorem evalGates_snoc_lookup (A : Word → Bool) (z : Word) (gs : List Gate) (g : Gate) :
    OracleCircuit.lookup (evalGates A z (gs ++ [g]) []) gs.length =
      g.eval A z (evalGates A z gs []) := by
  rw [evalGates_append]; dsimp [evalGates, OracleCircuit.lookup]
  have hvlen : (evalGates A z gs []).length = gs.length := by simpa using evalGates_length A z gs []
  rw [List.getElem?_append_right (hvlen ▸ Nat.le_refl _), hvlen, Nat.sub_self]; rfl

private theorem clampIdx_lt {n : Nat} (hn : 2 ≤ n) (u : Nat) : clampIdx n u < n := by
  unfold clampIdx; split <;> omega

private theorem emitInput_spec {vc R : Nat} {gs : List GateT} (hg : GoodBuilder vc R gs) (i : Nat) :
    let r := emitInput vc gs i
    GoodBuilder vc R r.1 ∧ Extends gs r.1 ∧ r.1.length = gs.length + 1 ∧ r.2 < r.1.length ∧
      (i < vc → ∀ A z, evalWire A z r.1 r.2 = OracleCircuit.lookup z i) := by
  dsimp only [emitInput]
  split_ifs with hi
  · refine ⟨⟨hg.1.trans ⟨[_], rfl⟩, ?_, ?_⟩, ⟨[_], rfl⟩, by simp, by simp, fun _ A z => ?_⟩
    · rw [List.map_append]; apply validGates_snoc hg.2.1; simp [toGate, Gate.valid, hi]
    · intro g hm h5; rcases List.mem_append.mp hm with h | h; exact hg.2.2 g h h5; simp at h; subst h; simp at h5
    · unfold evalWire; rw [List.map_append]; simpa [toGate, Gate.eval] using evalGates_snoc_lookup A z (gs.map toGate) (.input i)
  · refine ⟨⟨hg.1.trans ⟨[_], rfl⟩, ?_, ?_⟩, ⟨[_], rfl⟩, by simp, by simp, fun h => False.elim (hi h)⟩
    · rw [List.map_append]; apply validGates_snoc hg.2.1; rfl
    · intro g hm h5; rcases List.mem_append.mp hm with h | h; exact hg.2.2 g h h5; simp at h; subst h; simp at h5

private theorem emitNot_spec {vc R : Nat} {gs : List GateT} (hg : GoodBuilder vc R gs) (u : Nat) :
    let r := emitNot gs u
    GoodBuilder vc R r.1 ∧ Extends gs r.1 ∧ r.1.length = gs.length + 1 ∧ r.2 < r.1.length ∧
      (u < gs.length → ∀ A z, evalWire A z r.1 r.2 = !evalWire A z gs u) := by
  dsimp [emitNot]
  refine ⟨⟨hg.1.trans ⟨[_], rfl⟩, ?_, ?_⟩, ⟨[_], rfl⟩, by simp, by simp, fun hu A z => ?_⟩
  · rw [List.map_append]; apply validGates_snoc hg.2.1; simp [toGate, Gate.valid, clampIdx_lt hg.pos]
  · intro g hm h5; rcases List.mem_append.mp hm with h | h; exact hg.2.2 g h h5; simp at h; subst h; simp at h5
  · unfold evalWire; rw [List.map_append]
    have hcl : clampIdx gs.length u = u := by unfold clampIdx; simp [hu]
    simpa [toGate, hcl, Gate.eval] using evalGates_snoc_lookup A z (gs.map toGate) (.neg u)

private theorem emitAnd_spec {vc R : Nat} {gs : List GateT} (hg : GoodBuilder vc R gs) (u v : Nat) :
    let r := emitAnd gs u v
    GoodBuilder vc R r.1 ∧ Extends gs r.1 ∧ r.1.length = gs.length + 1 ∧ r.2 < r.1.length ∧
      (u < gs.length → v < gs.length → ∀ A z, evalWire A z r.1 r.2 = (evalWire A z gs u && evalWire A z gs v)) := by
  dsimp [emitAnd]
  refine ⟨⟨hg.1.trans ⟨[_], rfl⟩, ?_, ?_⟩, ⟨[_], rfl⟩, by simp, by simp, fun hu hv A z => ?_⟩
  · rw [List.map_append]; apply validGates_snoc hg.2.1; simp [toGate, Gate.valid, clampIdx_lt hg.pos]
  · intro g hm h5; rcases List.mem_append.mp hm with h | h; exact hg.2.2 g h h5; simp at h; subst h; simp at h5
  · unfold evalWire; rw [List.map_append]
    have hcl1 : clampIdx gs.length u = u := by unfold clampIdx; simp [hu]
    have hcl2 : clampIdx gs.length v = v := by unfold clampIdx; simp [hv]
    simpa [toGate, hcl1, hcl2, Gate.eval] using evalGates_snoc_lookup A z (gs.map toGate) (.conj u v)

section SpecIrred
attribute [local irreducible] clampIdx emitInput emitNot emitAnd

private theorem emitOr_spec {vc R : Nat} {gs : List GateT} (hg : GoodBuilder vc R gs) (u v : Nat) :
    let r := emitOr gs u v
    GoodBuilder vc R r.1 ∧ Extends gs r.1 ∧ r.1.length = gs.length + 4 ∧ r.2 < r.1.length ∧
      (u < gs.length → v < gs.length → ∀ A z, evalWire A z r.1 r.2 = (evalWire A z gs u || evalWire A z gs v)) := by
  unfold emitOr; dsimp only
  obtain ⟨hg1, he1, hl1, hw1, hv1⟩ := emitNot_spec hg u
  set r1 := emitNot gs u
  obtain ⟨hg2, he2, hl2, hw2, hv2⟩ := emitNot_spec hg1 v
  set r2 := emitNot r1.1 v
  obtain ⟨hg3, he3, hl3, hw3, hv3⟩ := emitAnd_spec hg2 r1.2 r2.2
  set r3 := emitAnd r2.1 r1.2 r2.2
  obtain ⟨hg4, he4, hl4, hw4, hv4⟩ := emitNot_spec hg3 r3.2
  refine ⟨hg4, he1.trans (he2.trans (he3.trans he4)), by omega, hw4, fun hu hv A z => ?_⟩
  rw [hv4 hw3 A z, hv3 (Nat.lt_of_lt_of_le hw1 he2.length_le) hw2 A z,
    evalWire_mono he2 hw1, hv1 hu A z, hv2 (Nat.lt_of_lt_of_le hv he1.length_le) A z,
    evalWire_mono he1 hv]
  simp only [Bool.not_and, Bool.not_not]

attribute [local irreducible] emitOr

private theorem emitMux_spec {vc R : Nat} {gs : List GateT} (hg : GoodBuilder vc R gs) (c wt wf : Nat) :
    let r := emitMux gs c wt wf
    GoodBuilder vc R r.1 ∧ Extends gs r.1 ∧ r.1.length = gs.length + 7 ∧ r.2 < r.1.length ∧
      (c < gs.length → wt < gs.length → wf < gs.length →
        ∀ A z, evalWire A z r.1 r.2 = if evalWire A z gs c then evalWire A z gs wt else evalWire A z gs wf) := by
  unfold emitMux; dsimp only
  obtain ⟨hg1, he1, hl1, hw1, hv1⟩ := emitAnd_spec hg c wt
  set r1 := emitAnd gs c wt
  obtain ⟨hg2, he2, hl2, hw2, hv2⟩ := emitNot_spec hg1 c
  set r2 := emitNot r1.1 c
  obtain ⟨hg3, he3, hl3, hw3, hv3⟩ := emitAnd_spec hg2 r2.2 wf
  set r3 := emitAnd r2.1 r2.2 wf
  obtain ⟨hg4, he4, hl4, hw4, hv4⟩ := emitOr_spec hg3 r1.2 r3.2
  refine ⟨hg4, he1.trans (he2.trans (he3.trans he4)), by omega, hw4, fun hc hwt hwf A z => ?_⟩
  rw [hv4 (Nat.lt_of_lt_of_le hw1 (he2.trans he3).length_le) hw3 A z,
    evalWire_mono (he2.trans he3) hw1, hv1 hc hwt A z,
    hv3 hw2 (Nat.lt_of_lt_of_le hwf (he1.trans he2).length_le) A z,
    hv2 (Nat.lt_of_lt_of_le hc he1.length_le) A z,
    evalWire_mono he1 hc, evalWire_mono (he1.trans he2) hwf]
  cases evalWire A z gs c <;> simp

private theorem emitOracle_spec {vc R : Nat} {gs : List GateT} (hg : GoodBuilder vc R gs)
    (us : List Nat) (hus : us.length ≤ R) :
    let r := emitOracle gs us
    GoodBuilder vc R r.1 ∧ Extends gs r.1 ∧ r.1.length = gs.length + 1 ∧ r.2 < r.1.length ∧
      ((∀ u ∈ us, u < gs.length) → ∀ A z, evalWire A z r.1 r.2 = A (us.map (evalWire A z gs))) := by
  dsimp [emitOracle]
  refine ⟨⟨hg.1.trans ⟨[_], rfl⟩, ?_, ?_⟩, ⟨[_], rfl⟩, by simp, by simp, fun hall A z => ?_⟩
  · rw [List.map_append]; apply validGates_snoc hg.2.1; simp [toGate, Gate.valid, List.all_eq_true]
    intro u _; exact clampIdx_lt hg.pos u
  · intro g hm h5; rcases List.mem_append.mp hm with h | h; exact hg.2.2 g h h5; simp at h; subst h; simpa using hus
  · unfold evalWire; rw [List.map_append]
    have hmap : (us.map (clampIdx gs.length)).map (OracleCircuit.lookup (evalGates A z (gs.map toGate) [])) =
        us.map (evalWire A z gs) := by
      rw [List.map_map]
      refine List.map_congr_left fun u hu => ?_
      have hcl : clampIdx gs.length u = u := by unfold clampIdx; simp [hall u hu]
      simp [hcl, evalWire]
    have hsnoc := evalGates_snoc_lookup A z (gs.map toGate) (.oracle (us.map (clampIdx gs.length)))
    simp only [List.length_map] at hsnoc
    simp only [List.map_cons, List.map_nil]
    rw [show toGate (5, 0, 0, us.map (clampIdx gs.length)) = .oracle (us.map (clampIdx gs.length)) from rfl]
    rw [hsnoc]; dsimp [Gate.eval]; rw [hmap]; rfl

private theorem emitAll_spec {vc R : Nat} {gs : List GateT} (hg : GoodBuilder vc R gs) (us : List Nat) :
    let r := emitAll gs us
    GoodBuilder vc R r.1 ∧ Extends gs r.1 ∧ r.1.length = gs.length + us.length ∧ r.2 < r.1.length ∧
      ((∀ u ∈ us, u < gs.length) → ∀ A z, evalWire A z r.1 r.2 = (us.map (evalWire A z gs)).all id) := by
  unfold emitAll
  induction us using List.reverseRecOn with
  | nil =>
      exact ⟨hg, Extends.refl _, by simp, by simp; have := hg.pos; omega,
        fun _ A z => by simp [evalWire_one hg]⟩
  | append_singleton us u ih =>
      obtain ⟨hg1, he1, hl1, hw1, hv1⟩ := ih
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      set prev := us.foldl (fun acc v => emitAnd acc.1 acc.2 v) (gs, 1)
      obtain ⟨hg2, he2, hl2, hw2, hv2⟩ := emitAnd_spec hg1 prev.2 u
      refine ⟨hg2, he1.trans he2, by simp; omega, hw2, fun hall A z => ?_⟩
      have hu : u < gs.length := hall u (by simp)
      rw [hv2 hw1 (Nat.lt_of_lt_of_le hu he1.length_le) A z,
        hv1 (fun x hx => hall x (List.mem_append_left _ hx)) A z,
        evalWire_mono he1 hu, List.map_append, List.all_append, List.map_singleton, List.all_cons,
        List.all_nil, Bool.and_true, id_eq]

private theorem emitAny_spec {vc R : Nat} {gs : List GateT} (hg : GoodBuilder vc R gs) (us : List Nat) :
    let r := emitAny gs us
    GoodBuilder vc R r.1 ∧ Extends gs r.1 ∧ r.1.length = gs.length + 4 * us.length ∧ r.2 < r.1.length ∧
      ((∀ u ∈ us, u < gs.length) → ∀ A z, evalWire A z r.1 r.2 = (us.map (evalWire A z gs)).any id) := by
  unfold emitAny
  induction us using List.reverseRecOn with
  | nil =>
      exact ⟨hg, Extends.refl _, by simp, by simp; have := hg.pos; omega,
        fun _ A z => by simp [evalWire_zero hg]⟩
  | append_singleton us u ih =>
      obtain ⟨hg1, he1, hl1, hw1, hv1⟩ := ih
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      set prev := us.foldl (fun acc v => emitOr acc.1 acc.2 v) (gs, 0)
      obtain ⟨hg2, he2, hl2, hw2, hv2⟩ := emitOr_spec hg1 prev.2 u
      refine ⟨hg2, he1.trans he2, by simp; omega, hw2, fun hall A z => ?_⟩
      have hu : u < gs.length := hall u (by simp)
      rw [hv2 hw1 (Nat.lt_of_lt_of_le hu he1.length_le) A z,
        hv1 (fun x hx => hall x (List.mem_append_left _ hx)) A z,
        evalWire_mono he1 hu, List.map_append, List.any_append, List.map_singleton, List.any_cons,
        List.any_nil, Bool.or_false, id_eq]

private theorem emitList_spec {α β γ : Type*} {vc R B : Nat} {gs₀ : List GateT}
    (hg₀ : GoodBuilder vc R gs₀) (xs : List α)
    (step : List GateT → α → List GateT × β)
    (Well : Nat → β → Prop) (WellMono : ∀ {n m y}, n ≤ m → Well n y → Well m y)
    (EvalB : (Word → Bool) → Word → List GateT → β → γ)
    (EvalMono : ∀ {A z g1 g2 y}, Extends g1 g2 → Well g1.length y → EvalB A z g2 y = EvalB A z g1 y)
    (target : (Word → Bool) → Word → α → γ)
    (hstep : ∀ {g : List GateT} (x : α), x ∈ xs → GoodBuilder vc R g → Extends gs₀ g →
      let r := step g x
      GoodBuilder vc R r.1 ∧ Extends g r.1 ∧ r.1.length ≤ g.length + B ∧
        Well r.1.length r.2 ∧ ∀ A z, EvalB A z r.1 r.2 = target A z x) :
    let r := emitList gs₀ xs step
    GoodBuilder vc R r.1 ∧ Extends gs₀ r.1 ∧ r.1.length ≤ gs₀.length + B * xs.length ∧
      r.2.length = xs.length ∧ (∀ y ∈ r.2, Well r.1.length y) ∧
      ∀ A z, r.2.map (EvalB A z r.1) = xs.map (target A z) := by
  unfold emitList
  suffices ∀ (pfx : List α), (∀ x ∈ pfx, x ∈ xs) →
      let r := pfx.foldl (fun acc x => let s := step acc.1 x; (s.1, acc.2 ++ [s.2])) (gs₀, [])
      GoodBuilder vc R r.1 ∧ Extends gs₀ r.1 ∧ r.1.length ≤ gs₀.length + B * pfx.length ∧
        r.2.length = pfx.length ∧ (∀ y ∈ r.2, Well r.1.length y) ∧
        ∀ A z, r.2.map (EvalB A z r.1) = pfx.map (target A z) by
    exact this xs (fun _ h => h)
  intro pfx
  induction pfx using List.reverseRecOn with
  | nil =>
      intro _; exact ⟨hg₀, Extends.refl _, by simp, rfl, by simp, fun _ _ => rfl⟩
  | append_singleton pfx x ih =>
      intro hsub
      obtain ⟨hg1, he1, hl1, hlen1, hw1, hv1⟩ := ih (fun u hu => hsub u (List.mem_append_left _ hu))
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      set prev := pfx.foldl (fun acc u => let s := step acc.1 u; (s.1, acc.2 ++ [s.2])) (gs₀, [])
      obtain ⟨hg2, he2, hl2, hw2, hv2⟩ := hstep x (hsub x (by simp)) hg1 he1
      refine ⟨hg2, he1.trans he2, by simp; rw [Nat.mul_add, Nat.mul_one]; omega, by simp [hlen1], ?_, fun A z => ?_⟩
      · intro y hy; rcases List.mem_append.mp hy with hm | hm
        · exact WellMono he2.length_le (hw1 y hm)
        · simp at hm; subst hm; exact hw2
      · rw [List.map_append, List.map_singleton, hv2 A z, List.map_append, List.map_singleton]
        congr 1
        exact (List.map_congr_left fun y hy => EvalMono he2 (hw1 y hy)).trans (hv1 A z)

/-! ### Section 3.3: Tape & Tableau Step Wiring -/

private abbrev WireSym := Nat × Nat
private abbrev WireTape := List WireSym × (WireSym × List WireSym)
private abbrev WireState := List Nat × (WireTape × WireTape)

private def SymLt (n : Nat) (ws : WireSym) : Prop := ws.1 < n ∧ ws.2 < n
private def TapeLt (n M : Nat) (wt : WireTape) : Prop :=
  wt.1.length = M ∧ wt.2.2.length = M ∧
    (∀ s ∈ wt.1, SymLt n s) ∧ SymLt n wt.2.1 ∧ (∀ s ∈ wt.2.2, SymLt n s)

private theorem SymLt.mono {n m : Nat} {ws : WireSym} (hle : n ≤ m) (h : SymLt n ws) : SymLt m ws :=
  ⟨Nat.lt_of_lt_of_le h.1 hle, Nat.lt_of_lt_of_le h.2 hle⟩

private theorem TapeLt.mono {n m M : Nat} {wt : WireTape} (hle : n ≤ m) (h : TapeLt n M wt) : TapeLt m M wt :=
  ⟨h.1, h.2.1, fun s hs => (h.2.2.1 s hs).mono hle, h.2.2.2.1.mono hle, fun s hs => (h.2.2.2.2 s hs).mono hle⟩

private def evalSym (A : Word → Bool) (z : Word) (gs : List GateT) (ws : WireSym) : Sym2 :=
  (evalWire A z gs ws.1, evalWire A z gs ws.2)

private def evalTape (A : Word → Bool) (z : Word) (gs : List GateT) (wt : WireTape) : SimTape :=
  (wt.1.map (evalSym A z gs), (evalSym A z gs wt.2.1, wt.2.2.map (evalSym A z gs)))

private theorem evalSym_mono {A : Word → Bool} {z : Word} {gs gs' : List GateT}
    (he : Extends gs gs') {ws : WireSym} (hw : SymLt gs.length ws) :
    evalSym A z gs' ws = evalSym A z gs ws :=
  Prod.ext (evalWire_mono he hw.1) (evalWire_mono he hw.2)

private theorem evalTape_mono {A : Word → Bool} {z : Word} {gs gs' : List GateT}
    (he : Extends gs gs') {M : Nat} {wt : WireTape} (hw : TapeLt gs.length M wt) :
    evalTape A z gs' wt = evalTape A z gs wt := by
  unfold evalTape
  refine Prod.ext (List.map_congr_left fun s hs => evalSym_mono he (hw.2.2.1 s hs))
    (Prod.ext (evalSym_mono he hw.2.2.2.1)
      (List.map_congr_left fun s hs => evalSym_mono he (hw.2.2.2.2 s hs)))

private def emitSymMux (gs : List GateT) (c : Nat) (wt wf : WireSym) : List GateT × WireSym :=
  let r1 := emitMux gs c wt.1 wf.1
  let r2 := emitMux r1.1 c wt.2 wf.2
  (r2.1, (r1.2, r2.2))

private theorem emitSymMux_spec {vc R : Nat} {gs : List GateT} (hg : GoodBuilder vc R gs)
    (c : Nat) (wt wf : WireSym) :
    let r := emitSymMux gs c wt wf
    GoodBuilder vc R r.1 ∧ Extends gs r.1 ∧ r.1.length ≤ gs.length + 14 ∧ SymLt r.1.length r.2 ∧
      (c < gs.length → SymLt gs.length wt → SymLt gs.length wf →
        ∀ A z, evalSym A z r.1 r.2 = if evalWire A z gs c then evalSym A z gs wt else evalSym A z gs wf) := by
  unfold emitSymMux; dsimp only
  obtain ⟨hg1, he1, hl1, hw1, hv1⟩ := emitMux_spec hg c wt.1 wf.1
  set r1 := emitMux gs c wt.1 wf.1
  obtain ⟨hg2, he2, hl2, hw2, hv2⟩ := emitMux_spec hg1 c wt.2 wf.2
  refine ⟨hg2, he1.trans he2, by omega, ⟨Nat.lt_of_lt_of_le hw1 he2.length_le, hw2⟩,
    fun hc hwt hwf A z => ?_⟩
  unfold evalSym
  rw [evalWire_mono he2 hw1, hv1 hc hwt.1 hwf.1 A z,
    hv2 (Nat.lt_of_lt_of_le hc he1.length_le) (Nat.lt_of_lt_of_le hwt.2 he1.length_le)
      (Nat.lt_of_lt_of_le hwf.2 he1.length_le) A z,
    evalWire_mono he1 hc, evalWire_mono he1 hwt.2, evalWire_mono he1 hwf.2]
  cases evalWire A z gs c <;> rfl

private def emitSymListMux (gs : List GateT) (c : Nat) (ts fs : List WireSym) :
    List GateT × List WireSym :=
  emitList gs (List.range ts.length) fun g i =>
    emitSymMux g c (ts.getD i (0, 0)) (fs.getD i (0, 0))

private theorem emitSymListMux_spec {vc R M : Nat} {gs : List GateT} (hg : GoodBuilder vc R gs)
    (c : Nat) (ts fs : List WireSym) (hts : ts.length = M ∧ ∀ s ∈ ts, SymLt gs.length s)
    (hfs : fs.length = M ∧ ∀ s ∈ fs, SymLt gs.length s) (hc : c < gs.length) :
    let r := emitSymListMux gs c ts fs
    GoodBuilder vc R r.1 ∧ Extends gs r.1 ∧ r.1.length ≤ gs.length + 14 * M ∧
      r.2.length = M ∧ (∀ s ∈ r.2, SymLt r.1.length s) ∧
      ∀ A z, r.2.map (evalSym A z r.1) =
        if evalWire A z gs c then ts.map (evalSym A z gs) else fs.map (evalSym A z gs) := by
  unfold emitSymListMux
  have hget_lt {xs : List WireSym} (hx : xs.length = M ∧ ∀ s ∈ xs, SymLt gs.length s)
      {i : Nat} (hi : i < M) : SymLt gs.length (xs.getD i (0, 0)) := by
    have hi' : i < xs.length := hx.1 ▸ hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
    exact hx.2 xs[i] (List.getElem_mem hi')
  obtain ⟨hgF, heF, hlF, hlenF, hwF, hvF⟩ := emitList_spec (B := 14) hg (List.range ts.length)
    (fun g i => emitSymMux g c (ts.getD i (0, 0)) (fs.getD i (0, 0)))
    SymLt (fun hle hs => hs.mono hle) evalSym (fun he hs => evalSym_mono he hs)
    (fun A z i => if evalWire A z gs c then evalSym A z gs (ts.getD i (0, 0)) else evalSym A z gs (fs.getD i (0, 0)))
    (fun i hi hgG heG => by
      have hiM : i < M := hts.1 ▸ List.mem_range.mp hi
      obtain ⟨hg', he', hl', hw', hv'⟩ := emitSymMux_spec hgG c (ts.getD i (0, 0)) (fs.getD i (0, 0))
      refine ⟨hg', he', hl', hw', fun A z => ?_⟩
      have hct := hget_lt hts hiM
      have hcf := hget_lt hfs hiM
      rw [hv' (Nat.lt_of_lt_of_le hc heG.length_le) (hct.mono heG.length_le) (hcf.mono heG.length_le) A z,
        evalWire_mono heG hc, evalSym_mono heG hct, evalSym_mono heG hcf])
  refine ⟨hgF, heF, le_trans hlF (by simp [hts.1]), by simpa [hts.1] using hlenF, hwF, fun A z => ?_⟩
  rw [hvF A z, hts.1]
  cases evalWire A z gs c
  · simp only [Bool.false_eq_true, ↓reduceIte]
    apply List.ext_getElem (by simp [hfs.1])
    intro i _ hi2
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hi2 : i < fs.length)]
  · simp only [↓reduceIte]
    apply List.ext_getElem (by simp [hts.1])
    intro i _ hi2
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hi2 : i < ts.length)]

private def emitTapeMux (gs : List GateT) (c : Nat) (wt wf : WireTape) : List GateT × WireTape :=
  let r1 := emitSymListMux gs c wt.1 wf.1
  let r2 := emitSymMux r1.1 c wt.2.1 wf.2.1
  let r3 := emitSymListMux r2.1 c wt.2.2 wf.2.2
  (r3.1, (r1.2, (r2.2, r3.2)))

private theorem emitTapeMux_spec {vc R M : Nat} {gs : List GateT} (hg : GoodBuilder vc R gs)
    (c : Nat) (hc : c < gs.length) (wt wf : WireTape)
    (hwt : TapeLt gs.length M wt) (hwf : TapeLt gs.length M wf) :
    let r := emitTapeMux gs c wt wf
    GoodBuilder vc R r.1 ∧ Extends gs r.1 ∧ r.1.length ≤ gs.length + 28 * M + 14 ∧
      TapeLt r.1.length M r.2 ∧
      ∀ A z, evalTape A z r.1 r.2 =
        if evalWire A z gs c then evalTape A z gs wt else evalTape A z gs wf := by
  unfold emitTapeMux; dsimp only
  obtain ⟨hg1, he1, hl1, hlen1, hw1, hv1⟩ := emitSymListMux_spec hg c wt.1 wf.1
    ⟨hwt.1, hwt.2.2.1⟩ ⟨hwf.1, hwf.2.2.1⟩ hc
  set r1 := emitSymListMux gs c wt.1 wf.1
  obtain ⟨hg2, he2, hl2, hw2, hv2⟩ := emitSymMux_spec hg1 c wt.2.1 wf.2.1
  set r2 := emitSymMux r1.1 c wt.2.1 wf.2.1
  obtain ⟨hg3, he3, hl3, hlen3, hw3, hv3⟩ := emitSymListMux_spec hg2 c wt.2.2 wf.2.2
    ⟨hwt.2.1, fun s hs => (hwt.2.2.2.2 s hs).mono (he1.trans he2).length_le⟩
    ⟨hwf.2.1, fun s hs => (hwf.2.2.2.2 s hs).mono (he1.trans he2).length_le⟩
    (Nat.lt_of_lt_of_le hc (he1.trans he2).length_le)
  refine ⟨hg3, he1.trans (he2.trans he3), by omega,
    ⟨hlen1, hlen3, fun s hs => (hw1 s hs).mono (he2.trans he3).length_le,
      hw2.mono he3.length_le, hw3⟩, fun A z => ?_⟩
  unfold evalTape
  have p1 := (List.map_congr_left fun s hs => evalSym_mono (he2.trans he3) (hw1 s hs)).trans (hv1 A z)
  have p2 := (evalSym_mono he3 hw2).trans
    (hv2 (Nat.lt_of_lt_of_le hc he1.length_le) (hwt.2.2.2.1.mono he1.length_le) (hwf.2.2.2.1.mono he1.length_le) A z)
  rw [evalWire_mono he1 hc, evalSym_mono he1 hwt.2.2.2.1, evalSym_mono he1 hwf.2.2.2.1] at p2
  have p3 := hv3 A z
  rw [evalWire_mono (he1.trans he2) hc,
    List.map_congr_left fun s hs => evalSym_mono (he1.trans he2) (hwt.2.2.2.2 s hs),
    List.map_congr_left fun s hs => evalSym_mono (he1.trans he2) (hwf.2.2.2.2 s hs)] at p3
  rw [p1, p2, p3]
  cases evalWire A z gs c <;> rfl

private def wireTapeLeft (wt : WireTape) : WireTape :=
  (wt.1.tail ++ [(0, 0)], (wt.1.head?.getD (0, 0), wt.2.1 :: wt.2.2.take (wt.2.2.length - 1)))

private def wireTapeRight (wt : WireTape) : WireTape :=
  (wt.2.1 :: wt.1.take (wt.1.length - 1), (wt.2.2.head?.getD (0, 0), wt.2.2.tail ++ [(0, 0)]))

private def wireTapeWrite (ws : WireSym) (wt : WireTape) : WireTape :=
  (wt.1, (ws, wt.2.2))

private def emitApplyTapeOps (gs : List GateT) (wt : WireTape) (fL fR fWN fWF fWT : Nat) :
    List GateT × WireTape :=
  let r1 := emitTapeMux gs fWT (wireTapeWrite (1, 1) wt) wt
  let r2 := emitTapeMux r1.1 fWF (wireTapeWrite (1, 0) wt) r1.2
  let r3 := emitTapeMux r2.1 fWN (wireTapeWrite (0, 0) wt) r2.2
  let r4 := emitTapeMux r3.1 fR (wireTapeRight wt) r3.2
  emitTapeMux r4.1 fL (wireTapeLeft wt) r4.2

private theorem emitApplyTapeOps_spec {vc R M : Nat} (hM : 0 < M)
    {gs : List GateT} (hg : GoodBuilder vc R gs) (wt : WireTape) (hwt : TapeLt gs.length M wt)
    {fL fR fWN fWF fWT : Nat}
    (hfL : fL < gs.length) (hfR : fR < gs.length) (hfWN : fWN < gs.length)
    (hfWF : fWF < gs.length) (hfWT : fWT < gs.length) :
    let r := emitApplyTapeOps gs wt fL fR fWN fWF fWT
    GoodBuilder vc R r.1 ∧ Extends gs r.1 ∧ r.1.length ≤ gs.length + 140 * M + 70 ∧
      TapeLt r.1.length M r.2 ∧
      ∀ A z, evalTape A z r.1 r.2 = applyTapeOps (evalTape A z gs wt)
        (evalWire A z gs fL) (evalWire A z gs fR) (evalWire A z gs fWN)
        (evalWire A z gs fWF) (evalWire A z gs fWT) := by
  unfold emitApplyTapeOps; dsimp only
  have h01 : SymLt gs.length (0, 0) ∧ SymLt gs.length (1, 0) ∧ SymLt gs.length (1, 1) := by
    have := hg.pos; exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  have hwW (ws : WireSym) (hws : SymLt gs.length ws) : TapeLt gs.length M (wireTapeWrite ws wt) :=
    ⟨hwt.1, hwt.2.1, hwt.2.2.1, hws, hwt.2.2.2.2⟩
  have hwL : TapeLt gs.length M (wireTapeLeft wt) := by
    refine ⟨by simp [wireTapeLeft, hwt.1]; omega, by simp [wireTapeLeft, hwt.2.1]; omega, ?_, ?_, ?_⟩
    · intro s hs; rcases List.mem_append.mp hs with hm | hm
      · exact hwt.2.2.1 s (List.mem_of_mem_tail hm)
      · simp at hm; subst hm; exact h01.1
    · dsimp [wireTapeLeft]; cases h1 : wt.1 with
      | nil => exact h01.1
      | cons hd _ => exact hwt.2.2.1 hd (by simp [h1])
    · intro s hs; rcases List.mem_cons.mp hs with rfl | hm
      · exact hwt.2.2.2.1
      · exact hwt.2.2.2.2 s (List.mem_of_mem_take hm)
  have hwR : TapeLt gs.length M (wireTapeRight wt) := by
    refine ⟨by simp [wireTapeRight, hwt.1]; omega, by simp [wireTapeRight, hwt.2.1]; omega, ?_, ?_, ?_⟩
    · intro s hs; rcases List.mem_cons.mp hs with rfl | hm
      · exact hwt.2.2.2.1
      · exact hwt.2.2.1 s (List.mem_of_mem_take hm)
    · dsimp [wireTapeRight]; cases h2 : wt.2.2 with
      | nil => exact h01.1
      | cons hd _ => exact hwt.2.2.2.2 hd (by simp [h2])
    · intro s hs; rcases List.mem_append.mp hs with hm | hm
      · exact hwt.2.2.2.2 s (List.mem_of_mem_tail hm)
      · simp at hm; subst hm; exact h01.1
  obtain ⟨hg1, he1, hl1, ht1, hv1⟩ := emitTapeMux_spec hg fWT hfWT (wireTapeWrite (1, 1) wt) wt (hwW _ h01.2.2) hwt
  set r1 := emitTapeMux gs fWT (wireTapeWrite (1, 1) wt) wt
  obtain ⟨hg2, he2, hl2, ht2, hv2⟩ := emitTapeMux_spec hg1 fWF (Nat.lt_of_lt_of_le hfWF he1.length_le)
    (wireTapeWrite (1, 0) wt) r1.2 ((hwW _ h01.2.1).mono he1.length_le) ht1
  set r2 := emitTapeMux r1.1 fWF (wireTapeWrite (1, 0) wt) r1.2
  have he12 := he1.trans he2
  obtain ⟨hg3, he3, hl3, ht3, hv3⟩ := emitTapeMux_spec hg2 fWN (Nat.lt_of_lt_of_le hfWN he12.length_le)
    (wireTapeWrite (0, 0) wt) r2.2 ((hwW _ h01.1).mono he12.length_le) ht2
  set r3 := emitTapeMux r2.1 fWN (wireTapeWrite (0, 0) wt) r2.2
  have he123 := he12.trans he3
  obtain ⟨hg4, he4, hl4, ht4, hv4⟩ := emitTapeMux_spec hg3 fR (Nat.lt_of_lt_of_le hfR he123.length_le)
    (wireTapeRight wt) r3.2 (hwR.mono he123.length_le) ht3
  set r4 := emitTapeMux r3.1 fR (wireTapeRight wt) r3.2
  have he1234 := he123.trans he4
  obtain ⟨hg5, he5, hl5, ht5, hv5⟩ := emitTapeMux_spec hg4 fL (Nat.lt_of_lt_of_le hfL he1234.length_le)
    (wireTapeLeft wt) r4.2 (hwL.mono he1234.length_le) ht4
  refine ⟨hg5, he1234.trans he5, by omega, ht5, fun A z => ?_⟩
  have hevL : evalTape A z gs (wireTapeLeft wt) = simLeft (evalTape A z gs wt) := by
    unfold evalTape wireTapeLeft simLeft
    simp only [List.map_append, List.map_tail, List.map_singleton, List.map_cons, ← List.map_take, List.length_map]
    refine Prod.ext (by simp [evalSym, evalWire_zero hg, blankSym2]) (Prod.ext ?_ rfl)
    cases wt.1 <;> simp [evalSym, evalWire_zero hg, blankSym2]
  have hevR : evalTape A z gs (wireTapeRight wt) = simRight (evalTape A z gs wt) := by
    unfold evalTape wireTapeRight simRight
    simp only [List.map_append, List.map_tail, List.map_singleton, List.map_cons, ← List.map_take, List.length_map]
    refine Prod.ext rfl (Prod.ext ?_ (by simp [evalSym, evalWire_zero hg, blankSym2]))
    cases wt.2.2 <;> simp [evalSym, evalWire_zero hg, blankSym2]
  rw [hv5 A z, evalWire_mono he1234 hfL, evalTape_mono he1234 hwL, hevL,
    hv4 A z, evalWire_mono he123 hfR, evalTape_mono he123 hwR, hevR,
    hv3 A z, evalWire_mono he12 hfWN, evalTape_mono he12 (hwW _ h01.1),
    hv2 A z, evalWire_mono he1 hfWF, evalTape_mono he1 (hwW _ h01.2.1),
    hv1 A z]
  have hw00 : evalTape A z gs (wireTapeWrite (0, 0) wt) = simWrite (false, false) (evalTape A z gs wt) := by
    simp [evalTape, wireTapeWrite, simWrite, evalSym, evalWire_zero hg]
  have hw10 : evalTape A z gs (wireTapeWrite (1, 0) wt) = simWrite (true, false) (evalTape A z gs wt) := by
    simp [evalTape, wireTapeWrite, simWrite, evalSym, evalWire_zero hg, evalWire_one hg]
  have hw11 : evalTape A z gs (wireTapeWrite (1, 1) wt) = simWrite (true, true) (evalTape A z gs wt) := by
    simp [evalTape, wireTapeWrite, simWrite, evalSym, evalWire_one hg]
  rw [hw00, hw10, hw11]; rfl

private def emitSymCodeMatches (gs : List GateT) (ws : WireSym) : List GateT × List Nat :=
  let r1 := emitNot gs ws.1
  let r2 := emitNot r1.1 ws.2
  let r3 := emitAnd r2.1 ws.1 r2.2
  let r4 := emitAnd r3.1 ws.1 ws.2
  (r4.1, [r1.2, r3.2, r4.2])

attribute [local irreducible] emitMux emitOracle emitAll emitAny

private theorem emitSymCodeMatches_spec {vc R : Nat} {gs : List GateT} (hg : GoodBuilder vc R gs)
    (ws : WireSym) (hws : SymLt gs.length ws) :
    let r := emitSymCodeMatches gs ws
    GoodBuilder vc R r.1 ∧ Extends gs r.1 ∧ r.1.length = gs.length + 4 ∧
      r.2.length = 3 ∧ (∀ c ∈ r.2, c < r.1.length) ∧
      ∀ A z, r.2.map (evalWire A z r.1) =
        [symCodeMatch (evalSym A z gs ws) 0, symCodeMatch (evalSym A z gs ws) 1, symCodeMatch (evalSym A z gs ws) 2] := by
  unfold emitSymCodeMatches; dsimp only
  obtain ⟨hg1, he1, hl1, hw1, hv1⟩ := emitNot_spec hg ws.1
  set r1 := emitNot gs ws.1
  obtain ⟨hg2, he2, hl2, hw2, hv2⟩ := emitNot_spec hg1 ws.2
  set r2 := emitNot r1.1 ws.2
  obtain ⟨hg3, he3, hl3, hw3, hv3⟩ := emitAnd_spec hg2 ws.1 r2.2
  set r3 := emitAnd r2.1 ws.1 r2.2
  obtain ⟨hg4, he4, hl4, hw4, hv4⟩ := emitAnd_spec hg3 ws.1 ws.2
  have he1234 := he1.trans (he2.trans (he3.trans he4))
  refine ⟨hg4, he1234, by omega, rfl, ?_, fun A z => ?_⟩
  · intro c hc; simp at hc; rcases hc with rfl | rfl | rfl
    · exact Nat.lt_of_lt_of_le hw1 (he2.trans (he3.trans he4)).length_le
    · exact Nat.lt_of_lt_of_le hw3 he4.length_le
    · exact hw4
  · simp only [List.map_cons, List.map_nil]
    rw [evalWire_mono (he2.trans (he3.trans he4)) hw1, hv1 hws.1 A z,
      evalWire_mono he4 hw3, hv3 (Nat.lt_of_lt_of_le hws.1 (he1.trans he2).length_le) hw2 A z,
      evalWire_mono (he1.trans he2) hws.1, hv2 (Nat.lt_of_lt_of_le hws.2 he1.length_le) A z,
      evalWire_mono he1 hws.2,
      hv4 (Nat.lt_of_lt_of_le hws.1 (he1.trans (he2.trans he3)).length_le)
        (Nat.lt_of_lt_of_le hws.2 (he1.trans (he2.trans he3)).length_le) A z,
      evalWire_mono (he1.trans (he2.trans he3)) hws.1, evalWire_mono (he1.trans (he2.trans he3)) hws.2]
    rfl

private def emitCellGrid (Q : Nat) (gs : List GateT) (stateHot wCodes qCodes : List Nat) :
    List GateT × List Nat :=
  emitList gs (List.range ((Q + 1) * 9)) fun g idx =>
    let r1 := emitAnd g (stateHot.getD (idx / 9) 0) (wCodes.getD ((idx % 9) / 3) 0)
    emitAnd r1.1 r1.2 (qCodes.getD (idx % 3) 0)

attribute [local irreducible] emitSymCodeMatches

private theorem emitCellGrid_spec {vc R : Nat} (Q : Nat) {gs : List GateT} (hg : GoodBuilder vc R gs)
    (stateHot wCodes qCodes : List Nat)
    (hst : stateHot.length = Q + 1 ∧ ∀ u ∈ stateHot, u < gs.length)
    (hwc : wCodes.length = 3 ∧ ∀ u ∈ wCodes, u < gs.length)
    (hqc : qCodes.length = 3 ∧ ∀ u ∈ qCodes, u < gs.length) :
    let r := emitCellGrid Q gs stateHot wCodes qCodes
    GoodBuilder vc R r.1 ∧ Extends gs r.1 ∧ r.1.length ≤ gs.length + 18 * (Q + 1) ∧
      r.2.length = (Q + 1) * 9 ∧ (∀ u ∈ r.2, u < r.1.length) ∧
      ∀ A z, r.2.map (evalWire A z r.1) =
        (List.range ((Q + 1) * 9)).map fun idx =>
          evalWire A z gs (stateHot.getD (idx / 9) 0) &&
          evalWire A z gs (wCodes.getD ((idx % 9) / 3) 0) &&
          evalWire A z gs (qCodes.getD (idx % 3) 0) := by
  unfold emitCellGrid
  have hget {xs : List Nat} {len : Nat} (hx : xs.length = len ∧ ∀ u ∈ xs, u < gs.length)
      {i : Nat} (hi : i < len) : xs.getD i 0 < gs.length := by
    have hi' : i < xs.length := hx.1 ▸ hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
    exact hx.2 xs[i] (List.getElem_mem hi')
  obtain ⟨hgF, heF, hlF, hlenF, hwF, hvF⟩ := emitList_spec (B := 2) hg (List.range ((Q + 1) * 9))
    (fun g idx =>
      let r1 := emitAnd g (stateHot.getD (idx / 9) 0) (wCodes.getD ((idx % 9) / 3) 0)
      emitAnd r1.1 r1.2 (qCodes.getD (idx % 3) 0))
    (fun n w => w < n) (fun hle hw => Nat.lt_of_lt_of_le hw hle)
    evalWire (fun he hw => evalWire_mono he hw)
    (fun A z idx =>
      evalWire A z gs (stateHot.getD (idx / 9) 0) &&
      evalWire A z gs (wCodes.getD ((idx % 9) / 3) 0) &&
      evalWire A z gs (qCodes.getD (idx % 3) 0))
    (fun {g} idx hidx hgG heG => by
      dsimp only
      have hi : idx < (Q + 1) * 9 := List.mem_range.mp hidx
      have us1 := hget hst (by omega : idx / 9 < Q + 1)
      have us2 := hget hwc (by omega : (idx % 9) / 3 < 3)
      have us3 := hget hqc (by omega : idx % 3 < 3)
      obtain ⟨hg1, he1, hl1, hw1, hv1⟩ := emitAnd_spec hgG (stateHot.getD (idx / 9) 0) (wCodes.getD ((idx % 9) / 3) 0)
      set r1 := emitAnd g (stateHot.getD (idx / 9) 0) (wCodes.getD ((idx % 9) / 3) 0)
      obtain ⟨hg2, he2, hl2, hw2, hv2⟩ := emitAnd_spec hg1 r1.2 (qCodes.getD (idx % 3) 0)
      refine ⟨hg2, he1.trans he2, by omega, hw2, fun A z => ?_⟩
      rw [hv2 hw1 (Nat.lt_of_lt_of_le us3 (heG.trans he1).length_le) A z,
        hv1 (Nat.lt_of_lt_of_le us1 heG.length_le) (Nat.lt_of_lt_of_le us2 heG.length_le) A z,
        evalWire_mono heG us1, evalWire_mono heG us2, evalWire_mono (heG.trans he1) us3])
  exact ⟨hgF, heF, le_trans hlF (by simp; omega), by simpa using hlenF, hwF, hvF⟩

private def isAcceptCell (p : Program) (idx : Nat) : Bool :=
  let q := idx / 9
  if q < p.length then
    match (p[q]?).bind fun row => row[idx % 9]? with
    | some (_, _, 0) => true
    | _ => false
  else false

private def emitAcceptFromTable (Q : Nat) (accTable : List Bool) (gs : List GateT)
    (stateHot : List Nat) (wH qH : WireSym) : List GateT × Nat :=
  let nCells := (Q + 1) * 9
  let r1 := emitSymCodeMatches gs wH
  let r2 := emitSymCodeMatches r1.1 qH
  let r3 := emitCellGrid Q r2.1 stateHot r1.2 r2.2
  let r4 := emitList r3.1 (List.range nCells) fun g idx =>
    emitMux g (if accTable.getD idx false then 1 else 0) (r3.2.getD idx 0) 0
  let r5 := emitAny r4.1 r4.2
  let r6 := emitAnd r5.1 wH.1 wH.2
  emitAnd r6.1 r5.2 r6.2

private theorem grid_active_at (Q : Nat) {curQ : Nat} (hcur : curQ ≤ Q) (sw sq : Sym2) (idx : Nat)
    (hidx : idx < (Q + 1) * 9) :
    (((idx / 9) == curQ) && symCodeMatch sw ((idx % 9) / 3) && symCodeMatch sq (idx % 3)) =
      decide (idx = curQ * 9 + 3 * Encodable.encode (toSym sw) + Encodable.encode (toSym sq)) := by
  set wc₀ := Encodable.encode (toSym sw)
  set qc₀ := Encodable.encode (toSym sq)
  have hwc₀ : wc₀ < 3 := by dsimp [wc₀]; cases toSym sw with | none => decide | some b => cases b <;> decide
  have hqc₀ : qc₀ < 3 := by dsimp [qc₀]; cases toSym sq with | none => decide | some b => cases b <;> decide
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, beq_iff_eq, symCodeMatch_eq_decide, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨rfl, h1⟩, h2⟩; omega
  · intro rfl; exact ⟨⟨by omega, by omega⟩, by omega⟩

attribute [local irreducible] emitCellGrid

private theorem emitAcceptFromTable_spec {vc R : Nat} (p : Program)
    {gs : List GateT} (hg : GoodBuilder vc R gs)
    (stateHot : List Nat) (hst : stateHot.length = p.length + 1 ∧ ∀ u ∈ stateHot, u < gs.length)
    (wH qH : WireSym) (hwH : SymLt gs.length wH) (hqH : SymLt gs.length qH) :
    let accTable := (List.range ((p.length + 1) * 9)).map (isAcceptCell p)
    let r := emitAcceptFromTable p.length accTable gs stateHot wH qH
    GoodBuilder vc R r.1 ∧ Extends gs r.1 ∧ r.1.length ≤ gs.length + 12 + 126 * (p.length + 1) ∧
      r.2 < r.1.length ∧
      ∀ A z curQ, curQ ≤ p.length →
        stateHot.map (evalWire A z gs) = (List.range (p.length + 1)).map (· == curQ) →
        evalWire A z r.1 r.2 = simAcceptNow p curQ (evalSym A z gs wH) (evalSym A z gs qH) := by
  dsimp only
  set Q := p.length
  set accTable := (List.range ((Q + 1) * 9)).map (isAcceptCell p)
  unfold emitAcceptFromTable; dsimp only
  obtain ⟨hg1, he1, hl1, hwc_len, hwc_lt, hvwc⟩ := emitSymCodeMatches_spec hg wH hwH
  set r1 := emitSymCodeMatches gs wH
  obtain ⟨hg2, he2, hl2, hqc_len, hqc_lt, hvqc⟩ := emitSymCodeMatches_spec hg1 qH (hqH.mono he1.length_le)
  set r2 := emitSymCodeMatches r1.1 qH
  have he12 := he1.trans he2
  obtain ⟨hg3, he3, hl3, hgr_len, hgr_lt, hvgr⟩ := emitCellGrid_spec Q hg2 stateHot r1.2 r2.2
    ⟨hst.1, fun u hu => Nat.lt_of_lt_of_le (hst.2 u hu) he12.length_le⟩
    ⟨hwc_len, fun u hu => Nat.lt_of_lt_of_le (hwc_lt u hu) he2.length_le⟩
    ⟨hqc_len, hqc_lt⟩
  set r3 := emitCellGrid Q r2.1 stateHot r1.2 r2.2
  have he123 := he12.trans he3
  have hgr_get (idx : Nat) (hidx : idx < (Q + 1) * 9) : r3.2.getD idx 0 < r3.1.length := by
    have hlt : idx < r3.2.length := hgr_len ▸ hidx
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    exact hgr_lt r3.2[idx] (List.getElem_mem hlt)
  obtain ⟨hg4, he4, hl4, htm_len, htm_lt, hvtm⟩ := emitList_spec (B := 7) hg3 (List.range ((Q + 1) * 9))
    (fun g idx => emitMux g (if accTable.getD idx false then 1 else 0) (r3.2.getD idx 0) 0)
    (fun n w => w < n) (fun hle hw => Nat.lt_of_lt_of_le hw hle)
    evalWire (fun he hw => evalWire_mono he hw)
    (fun A z idx => if accTable.getD idx false then evalWire A z r3.1 (r3.2.getD idx 0) else false)
    (fun {g} idx hidx hgG heG => by
      have hi : idx < (Q + 1) * 9 := List.mem_range.mp hidx
      have hc_lt : (if accTable.getD idx false then 1 else 0) < g.length := by
        have := hgG.pos; split <;> omega
      obtain ⟨hg', he', hl', hw', hv'⟩ := emitMux_spec hgG (if accTable.getD idx false then 1 else 0) (r3.2.getD idx 0) 0
      refine ⟨hg', he', by omega, hw', fun A z => ?_⟩
      rw [hv' hc_lt (Nat.lt_of_lt_of_le (hgr_get idx hi) heG.length_le) (by have := hgG.pos; omega) A z,
        evalWire_mono heG (hgr_get idx hi), evalWire_zero hgG]
      cases hacc : accTable.getD idx false
      · simp only [Bool.false_eq_true, ↓reduceIte, evalWire_zero hgG]
      · simp only [↓reduceIte, evalWire_one hgG])
  set r4 := emitList r3.1 (List.range ((Q + 1) * 9)) fun g idx =>
    emitMux g (if accTable.getD idx false then 1 else 0) (r3.2.getD idx 0) 0
  obtain ⟨hg5, he5, hl5, hw5, hv5⟩ := emitAny_spec hg4 r4.2
  set r5 := emitAny r4.1 r4.2
  obtain ⟨hg6, he6, hl6, hw6, hv6⟩ := emitAnd_spec hg5 wH.1 wH.2
  set r6 := emitAnd r5.1 wH.1 wH.2
  obtain ⟨hg7, he7, hl7, hw7, hv7⟩ := emitAnd_spec hg6 r5.2 r6.2
  have heAll := he123.trans (he4.trans (he5.trans (he6.trans he7)))
  refine ⟨hg7, heAll, by simp at hl4 htm_len; omega, hw7, fun A z curQ hcur hst_ev => ?_⟩
  set sw := evalSym A z gs wH
  set sq := evalSym A z gs qH
  have hgrid_vals : ∀ idx < (Q + 1) * 9,
      evalWire A z r3.1 (r3.2.getD idx 0) =
        (((idx / 9) == curQ) && symCodeMatch sw ((idx % 9) / 3) && symCodeMatch sq (idx % 3)) := by
    intro idx hidx
    have hlt_gr : idx < r3.2.length := hgr_len ▸ hidx
    have hmap_idx := congrArg (fun l => l.getD idx false) (hvgr A z)
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlt_gr,
      Option.map_some, Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hidx,
      Option.map_some, Option.getD_some] at hmap_idx
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_gr, Option.getD_some, hmap_idx]
    have h1 : evalWire A z r2.1 (stateHot.getD (idx / 9) 0) = ((idx / 9) == curQ) := by
      have hq_lt : idx / 9 < stateHot.length := by omega
      rw [evalWire_mono he12 (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq_lt]; exact hst.2 _ (List.getElem_mem hq_lt))]
      have hm := congrArg (fun l => l.getD (idx / 9) false) hst_ev
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq_lt,
        List.getElem?_range (by omega : idx / 9 < Q + 1)] using hm
    have h2 : evalWire A z r2.1 (r1.2.getD ((idx % 9) / 3) 0) = symCodeMatch sw ((idx % 9) / 3) := by
      have hc_lt : (idx % 9) / 3 < r1.2.length := by omega
      rw [evalWire_mono he2 (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc_lt]; exact hwc_lt _ (List.getElem_mem hc_lt))]
      have hm := congrArg (fun l => l.getD ((idx % 9) / 3) false) (hvwc A z)
      have hc3 : (idx % 9) / 3 = 0 ∨ (idx % 9) / 3 = 1 ∨ (idx % 9) / 3 = 2 := by omega
      rcases hc3 with h0 | h0 | h0 <;> simp only [h0] at hm hc_lt ⊢ <;>
        simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc_lt, sw] using hm
    have h3 : evalWire A z r2.1 (r2.2.getD (idx % 3) 0) = symCodeMatch sq (idx % 3) := by
      have hc_lt : idx % 3 < r2.2.length := by omega
      have hm := congrArg (fun l => l.getD (idx % 3) false) (hvqc A z)
      rw [evalSym_mono he1 hqH] at hm
      have hc3 : idx % 3 = 0 ∨ idx % 3 = 1 ∨ idx % 3 = 2 := by omega
      rcases hc3 with h0 | h0 | h0 <;> simp only [h0] at hm hc_lt ⊢ <;>
        simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc_lt, sq] using hm
    rw [h1, h2, h3]
  have he12345 := he123.trans (he4.trans he5)
  rw [hv7 (Nat.lt_of_lt_of_le hw5 he6.length_le) hw6 A z,
    evalWire_mono he6 hw5, hv5 htm_lt A z, hvtm A z,
    hv6 (Nat.lt_of_lt_of_le hwH.1 he12345.length_le) (Nat.lt_of_lt_of_le hwH.2 he12345.length_le) A z,
    evalWire_mono he12345 hwH.1, evalWire_mono he12345 hwH.2]
  set wc₀ := Encodable.encode (toSym sw)
  set qc₀ := Encodable.encode (toSym sq)
  have hwc₀ : wc₀ < 3 := by dsimp [wc₀]; cases toSym sw with | none => decide | some b => cases b <;> decide
  have hqc₀ : qc₀ < 3 := by dsimp [qc₀]; cases toSym sq with | none => decide | some b => cases b <;> decide
  set idx₀ := curQ * 9 + 3 * wc₀ + qc₀
  have hidx₀ : idx₀ < (Q + 1) * 9 := by omega
  have hany_eq : (((List.range ((Q + 1) * 9)).map fun idx =>
      if accTable.getD idx false then evalWire A z r3.1 (r3.2.getD idx 0) else false).any id) =
      isAcceptCell p idx₀ := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_map, List.any_eq_true, List.mem_range, Function.comp_apply, id_eq]
    constructor
    · rintro ⟨idx, hidx, h⟩
      rw [hgrid_vals idx hidx, grid_active_at Q hcur sw sq idx hidx] at h
      change (if accTable.getD idx false then decide (idx = idx₀) else false) = true at h
      by_cases heq : idx = idx₀
      · subst heq
        have hacc : accTable.getD idx₀ false = isAcceptCell p idx₀ := by
          simp [accTable, List.getD_eq_getElem?_getD, List.getElem?_range hidx₀]
        rw [hacc] at h
        simpa using h
      · simp only [heq, decide_false, ite_self, Bool.false_eq_true] at h
    · intro his
      refine ⟨idx₀, hidx₀, ?_⟩
      have hacc : accTable.getD idx₀ false = true := by
        simpa [accTable, List.getD_eq_getElem?_getD, List.getElem?_range hidx₀] using his
      rw [hacc]; simp only [↓reduceIte]
      rw [hgrid_vals idx₀ hidx₀, grid_active_at Q hcur sw sq idx₀ hidx₀]
      exact decide_eq_true rfl
  rw [hany_eq]
  unfold isAcceptCell simAcceptNow
  have hdiv : idx₀ / 9 = curQ := by omega
  have hmod : idx₀ % 9 = 3 * wc₀ + qc₀ := by omega
  rw [hdiv, hmod]
  by_cases hlt : curQ < p.length
  · simp only [hlt, ↓reduceIte]
    rcases (p[curQ]?).bind (fun row => row[3 * wc₀ + qc₀]?) with _ | ⟨qF, qT, _ | op⟩ <;> simp [sw, evalSym]
  · simp [hlt, List.getElem?_eq_none (by omega : p.length ≤ curQ)]

private def emitOracleMux (T : Nat) (gs : List GateT) (qTape : WireTape) : List GateT × Nat :=
  let qSeq := (qTape.2.1 :: qTape.2.2).take T
  let r1 := emitList gs (List.range T) fun g m =>
    let s1 := emitAll g ((List.range m).map fun j => (qSeq.getD j (0, 0)).1)
    let s2 := emitNot s1.1 (qSeq.getD m (0, 0)).1
    let s3 := emitAnd s2.1 s1.2 s2.2
    let s4 := emitOracle s3.1 ((List.range m).map fun j => (qSeq.getD j (0, 0)).2)
    emitAnd s4.1 s3.2 s4.2
  emitAny r1.1 r1.2

private theorem emitOracleMux_spec {vc R M T : Nat} (hTR : T ≤ R) (hMT : T ≤ M)
    {gs : List GateT} (hg : GoodBuilder vc R gs)
    (qTape : WireTape) (hqt : TapeLt gs.length M qTape) :
    let r := emitOracleMux T gs qTape
    GoodBuilder vc R r.1 ∧ Extends gs r.1 ∧ r.1.length ≤ gs.length + (T + 5) * T + 4 * T ∧
      r.2 < r.1.length ∧
      ∀ A z actualQt,
        TapeEquiv actualQt (toActualTape (evalTape A z gs qTape)) →
        tapePresWeight (evalTape A z gs qTape) < T →
          evalWire A z r.1 r.2 = A (queryWord actualQt) := by
  unfold emitOracleMux; dsimp only
  set wSeq := (qTape.2.1 :: qTape.2.2).take T
  have hwSeq_len : wSeq.length = T := by simp [wSeq, hqt.2.1]; omega
  have hwSeq_lt : ∀ j < T, SymLt gs.length (wSeq.getD j (0, 0)) := by
    intro j hj
    have hj' : j < wSeq.length := hwSeq_len ▸ hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']
    have hmem : wSeq[j] ∈ qTape.2.1 :: qTape.2.2 := List.mem_of_mem_take (List.getElem_mem hj')
    rcases List.mem_cons.mp hmem with heq | hm
    · rw [heq]; exact hqt.2.2.2.1
    · exact hqt.2.2.2.2 _ hm
  obtain ⟨hg1, he1, hl1, htm_len, htm_lt, hvtm⟩ := emitList_spec (B := T + 5) hg (List.range T)
    (fun g m =>
      let s1 := emitAll g ((List.range m).map fun j => (wSeq.getD j (0, 0)).1)
      let s2 := emitNot s1.1 (wSeq.getD m (0, 0)).1
      let s3 := emitAnd s2.1 s1.2 s2.2
      let s4 := emitOracle s3.1 ((List.range m).map fun j => (wSeq.getD j (0, 0)).2)
      emitAnd s4.1 s3.2 s4.2)
    (fun n w => w < n) (fun hle hw => Nat.lt_of_lt_of_le hw hle)
    evalWire (fun he hw => evalWire_mono he hw)
    (fun A z m =>
      let sSeq := ((evalTape A z gs qTape).2.1 :: (evalTape A z gs qTape).2.2).take T
      firstBlankAt sSeq m && A ((List.range m).map fun j => (sSeq.getD j blankSym2).2))
    (fun {g} m hm_mem hgG heG => by
      dsimp only
      have hm : m < T := List.mem_range.mp hm_mem
      obtain ⟨hgA, heA, hlA, hwA, hvA⟩ := emitAll_spec hgG ((List.range m).map fun j => (wSeq.getD j (0, 0)).1)
      set s1 := emitAll g ((List.range m).map fun j => (wSeq.getD j (0, 0)).1)
      obtain ⟨hgN, heN, hlN, hwN, hvN⟩ := emitNot_spec hgA (wSeq.getD m (0, 0)).1
      set s2 := emitNot s1.1 (wSeq.getD m (0, 0)).1
      obtain ⟨hgF, heF, hlF, hwF, hvF⟩ := emitAnd_spec hgN s1.2 s2.2
      set s3 := emitAnd s2.1 s1.2 s2.2
      obtain ⟨hgO, heO, hlO, hwO, hvO⟩ := emitOracle_spec hgF
        ((List.range m).map fun j => (wSeq.getD j (0, 0)).2) (by simp; omega)
      set s4 := emitOracle s3.1 ((List.range m).map fun j => (wSeq.getD j (0, 0)).2)
      obtain ⟨hgT, heT, hlT, hwT, hvT⟩ := emitAnd_spec hgO s3.2 s4.2
      have heANF := heA.trans (heN.trans heF)
      refine ⟨hgT, heANF.trans (heO.trans heT), by simp at hlA; omega, hwT, fun A z => ?_⟩
      have hsSeq_eq : ∀ j < T,
          (evalWire A z gs (wSeq.getD j (0, 0)).1, evalWire A z gs (wSeq.getD j (0, 0)).2) =
          (((evalTape A z gs qTape).2.1 :: (evalTape A z gs qTape).2.2).take T).getD j blankSym2 := by
        intro j hj
        have hjw : j < wSeq.length := hwSeq_len ▸ hj
        have hmap_take : (((evalTape A z gs qTape).2.1 :: (evalTape A z gs qTape).2.2).take T) =
            wSeq.map (evalSym A z gs) := by
          simp [wSeq, evalTape, List.map_take]
        conv_rhs =>
          rw [hmap_take, List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_eq_getElem hjw, Option.map_some, Option.getD_some]
        conv_lhs =>
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjw, Option.getD_some]
        rfl
      have hall1 : ∀ u ∈ ((List.range m).map fun j => (wSeq.getD j (0, 0)).1), u < g.length := by
        intro u hu; obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hu
        exact Nat.lt_of_lt_of_le (hwSeq_lt j (by simp at hj; omega)).1 heG.length_le
      have hall2 : ∀ u ∈ ((List.range m).map fun j => (wSeq.getD j (0, 0)).2), u < s3.1.length := by
        intro u hu; obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hu
        exact Nat.lt_of_lt_of_le (hwSeq_lt j (by simp at hj; omega)).2 (heG.trans heANF).length_le
      rw [hvT (Nat.lt_of_lt_of_le hwF heO.length_le) hwO A z, evalWire_mono heO hwF,
        hvF (Nat.lt_of_lt_of_le hwA heN.length_le) hwN A z, evalWire_mono heN hwA,
        hvA hall1 A z,
        hvN (Nat.lt_of_lt_of_le (hwSeq_lt m hm).1 (heG.trans heA).length_le) A z,
        evalWire_mono (heG.trans heA) (hwSeq_lt m hm).1,
        hvO hall2 A z]
      congr 1
      · simp only [firstBlankAt, List.map_map, List.all_map]
        congr 1
        · apply Bool.eq_iff_iff.mpr
          simp only [List.all_eq_true, List.mem_range, Function.comp_apply, id_eq]
          refine forall_congr' fun j => imp_congr_right fun hj => ?_
          have hjT : j < T := by omega
          rw [evalWire_mono heG (hwSeq_lt j hjT).1, ← (hsSeq_eq j hjT)]
        · rw [← (hsSeq_eq m hm)]
      · congr 1
        rw [List.map_map]
        refine List.map_congr_left fun j hj => ?_
        have hjT : j < T := by simp at hj; omega
        rw [Function.comp_apply, evalWire_mono (heG.trans heANF) (hwSeq_lt j hjT).2, ← (hsSeq_eq j hjT)])
  set r1 := emitList gs (List.range T) fun g m =>
    let s1 := emitAll g ((List.range m).map fun j => (wSeq.getD j (0, 0)).1)
    let s2 := emitNot s1.1 (wSeq.getD m (0, 0)).1
    let s3 := emitAnd s2.1 s1.2 s2.2
    let s4 := emitOracle s3.1 ((List.range m).map fun j => (wSeq.getD j (0, 0)).2)
    emitAnd s4.1 s3.2 s4.2
  obtain ⟨hg2, he2, hl2, hw2, hv2⟩ := emitAny_spec hg1 r1.2
  refine ⟨hg2, he1.trans he2, by simp [htm_len] at hl1 hl2; rw [Nat.add_mul] at hl1 ⊢; omega, hw2, fun A z actualQt heq hw => ?_⟩
  rw [hv2 htm_lt A z, hvtm A z, List.any_map]
  exact mux_oracle_eq A (by simp [evalTape, hqt.2.1]) heq hMT hw

private def emitTableauStepFromTables (Q : Nat) (leadsTable : List (List Nat)) (opTable : List (List Bool))
    (T : Nat) (gs : List GateT) (wst : WireState) : List GateT × WireState :=
  let nCells := (Q + 1) * 9
  let stateHot := wst.1; let wTape := wst.2.1; let qTape := wst.2.2
  let r1 := emitSymCodeMatches gs wTape.2.1
  let r2 := emitSymCodeMatches r1.1 qTape.2.1
  let r3 := emitCellGrid Q r2.1 stateHot r1.2 r2.2
  let r4 := emitOracleMux T r3.1 qTape
  let r5 := emitNot r4.1 r4.2
  let r6 := emitList r5.1 (List.range (Q + 1)) fun g target =>
    let rowModes := leadsTable.getD target []
    let rt := emitList g (List.range nCells) fun gC idx =>
      let cellW := r3.2.getD idx 0
      let mode := rowModes.getD idx 0
      if mode = 1 then emitAnd gC cellW 1
      else if mode = 2 then emitAnd gC cellW r5.2
      else if mode = 3 then emitAnd gC cellW r4.2
      else emitAnd gC 0 0
    emitAny rt.1 rt.2
  let r7 := emitList r6.1 (List.range 10) fun g opIdx =>
    let rowOps := opTable.getD opIdx []
    let rt := emitList g (List.range nCells) fun gC idx =>
      if rowOps.getD idx false then emitAnd gC (r3.2.getD idx 0) 1 else emitAnd gC 0 0
    emitAny rt.1 rt.2
  let r8 := emitApplyTapeOps r7.1 wTape
    (r7.2.getD 0 0) (r7.2.getD 1 0) (r7.2.getD 2 0) (r7.2.getD 3 0) (r7.2.getD 4 0)
  let r9 := emitApplyTapeOps r8.1 qTape
    (r7.2.getD 5 0) (r7.2.getD 6 0) (r7.2.getD 7 0) (r7.2.getD 8 0) (r7.2.getD 9 0)
  (r9.1, (r6.2, (r8.2, r9.2)))

private def WireStateLt (n Q M : Nat) (wst : WireState) : Prop :=
  wst.1.length = Q + 1 ∧ (∀ u ∈ wst.1, u < n) ∧
    TapeLt n M wst.2.1 ∧ TapeLt n M wst.2.2

private theorem WireStateLt.mono {n m Q M : Nat} {wst : WireState} (hle : n ≤ m)
    (h : WireStateLt n Q M wst) : WireStateLt m Q M wst :=
  ⟨h.1, fun u hu => Nat.lt_of_lt_of_le (h.2.1 u hu) hle, h.2.2.1.mono hle, h.2.2.2.mono hle⟩

private theorem cellLeadsToState_spec (p : Program) (curQ : Nat) (sw sq : Sym2) (bO : Bool) (target : Nat) :
    (let mode := cellLeadsToState p curQ (Encodable.encode (toSym sw)) (Encodable.encode (toSym sq)) target
     if mode = 1 then true else if mode = 2 then !bO else if mode = 3 then bO else false) =
      (target == simNextState p curQ sw sq bO) := by
  dsimp only [cellLeadsToState, simNextState]
  by_cases hlt : curQ < p.length
  · simp only [hlt, ↓reduceIte]
    rcases (p[curQ]?).bind (fun row => row[3 * Encodable.encode (toSym sw) + Encodable.encode (toSym sq)]?) with _ | ⟨qF, qT, op⟩
    · by_cases ht : target = curQ <;> simp [ht]
    · dsimp only
      by_cases h0 : op = 0; · simp only [h0, ↓reduceIte]; by_cases ht : target = curQ <;> simp [ht]
      simp only [h0, ↓reduceIte]
      by_cases h11 : op = 11
      · simp only [h11, ↓reduceIte]
        by_cases hv : qF < p.length ∧ qT < p.length
        · simp only [hv, and_self, ↓reduceIte]
          by_cases hF : qF = target
          · subst hF
            by_cases hT : qT = qF <;> cases bO <;> simp [hT, Ne.symm]
          · by_cases hT : qT = target
            · subst hT; cases bO <;> simp [hF, Ne.symm hF]
            · cases bO <;> simp [hF, hT, Ne.symm hF, Ne.symm hT]
        · simp only [hv, ↓reduceIte]; by_cases ht : target = curQ <;> simp [ht]
      · simp only [h11, ↓reduceIte]
        by_cases hv : qF < p.length ∧ (1 ≤ op ∧ op ≤ 10)
        · simp only [hv, and_self, ↓reduceIte]
          by_cases hF : qF = target
          · subst hF; simp
          · simp [hF, Ne.symm hF]
        · simp only [hv, ↓reduceIte]; by_cases ht : target = curQ <;> simp [ht]
  · simp only [hlt, ↓reduceIte]; by_cases ht : target = curQ <;> simp [ht]

attribute [local irreducible] emitSymMux emitSymListMux emitTapeMux wireTapeLeft wireTapeRight wireTapeWrite emitApplyTapeOps emitAcceptFromTable emitOracleMux

private theorem emitTableauStepFromTables_spec {vc R M T : Nat} (p : Program)
    (hTR : T ≤ R) (hMT : T ≤ M) (hM : 0 < M)
    {gs : List GateT} (hg : GoodBuilder vc R gs)
    (wst : WireState) (hwst : WireStateLt gs.length p.length M wst) :
    let Q := p.length
    let leadsTable := (List.range (Q + 1)).map fun target =>
      (List.range ((Q + 1) * 9)).map fun idx => cellLeadsToState p (idx / 9) ((idx % 9) / 3) (idx % 3) target
    let opTable := (List.range 10).map fun opIdx =>
      (List.range ((Q + 1) * 9)).map fun idx => cellHasOp p (idx / 9) ((idx % 9) / 3) (idx % 3) (opIdx + 1)
    let r := emitTableauStepFromTables Q leadsTable opTable T gs wst
    GoodBuilder vc R r.1 ∧ Extends gs r.1 ∧
      r.1.length ≤ gs.length + 60 * (Q + 1) ^ 2 + 500 * (Q + 1) + 280 * M + (T + 9) * T + 200 ∧
      WireStateLt r.1.length Q M r.2 ∧
      ∀ A z (actual : Config) (curQ rem : Nat),
        actual.1 = curQ → curQ ≤ Q →
        wst.1.map (evalWire A z gs) = (List.range (Q + 1)).map (· == curQ) →
        SimTapeInv M (rem + 1) actual.2.1 (evalTape A z gs wst.2.1) →
        SimTapeInv M (rem + 1) actual.2.2 (evalTape A z gs wst.2.2) →
        tapePresWeight (evalTape A z gs wst.2.2) < T →
          let nextActual := run p A 1 actual
          let nextQ := nextActual.1
          nextQ ≤ Q ∧
          r.2.1.map (evalWire A z r.1) = (List.range (Q + 1)).map (· == nextQ) ∧
          SimTapeInv M rem nextActual.2.1 (evalTape A z r.1 r.2.2.1) ∧
          SimTapeInv M rem nextActual.2.2 (evalTape A z r.1 r.2.2.2) ∧
          tapePresWeight (evalTape A z r.1 r.2.2.2) ≤ tapePresWeight (evalTape A z gs wst.2.2) + 1 := by
  dsimp only
  set Q := p.length
  set leadsTable := (List.range (Q + 1)).map fun target =>
    (List.range ((Q + 1) * 9)).map fun idx => cellLeadsToState p (idx / 9) ((idx % 9) / 3) (idx % 3) target
  set opTable := (List.range 10).map fun opIdx =>
    (List.range ((Q + 1) * 9)).map fun idx => cellHasOp p (idx / 9) ((idx % 9) / 3) (idx % 3) (opIdx + 1)
  unfold emitTableauStepFromTables; dsimp only
  obtain ⟨hg1, he1, hl1, hwc_len, hwc_lt, hvwc⟩ := emitSymCodeMatches_spec hg wst.2.1.2.1 hwst.2.2.1.2.2.2.1
  set r1 := emitSymCodeMatches gs wst.2.1.2.1
  obtain ⟨hg2, he2, hl2, hqc_len, hqc_lt, hvqc⟩ := emitSymCodeMatches_spec hg1 wst.2.2.2.1
    (hwst.2.2.2.2.2.2.1.mono he1.length_le)
  set r2 := emitSymCodeMatches r1.1 wst.2.2.2.1
  have he12 := he1.trans he2
  obtain ⟨hg3, he3, hl3, hgr_len, hgr_lt, hvgr⟩ := emitCellGrid_spec Q hg2 wst.1 r1.2 r2.2
    ⟨hwst.1, fun u hu => Nat.lt_of_lt_of_le (hwst.2.1 u hu) he12.length_le⟩
    ⟨hwc_len, fun u hu => Nat.lt_of_lt_of_le (hwc_lt u hu) he2.length_le⟩
    ⟨hqc_len, hqc_lt⟩
  set r3 := emitCellGrid Q r2.1 wst.1 r1.2 r2.2
  have he123 := he12.trans he3
  obtain ⟨hg4, he4, hl4, hw_oAns, hv_oAns⟩ := emitOracleMux_spec hTR hMT hg3 wst.2.2
    (hwst.2.2.2.mono he123.length_le)
  set r4 := emitOracleMux T r3.1 wst.2.2
  obtain ⟨hg5, he5, hl5, hw_noAns, hv_noAns⟩ := emitNot_spec hg4 r4.2
  set r5 := emitNot r4.1 r4.2
  have he45 := he4.trans he5
  have hgr_get5 (idx : Nat) (hidx : idx < (Q + 1) * 9) : r3.2.getD idx 0 < r5.1.length := by
    have hlt : idx < r3.2.length := hgr_len ▸ hidx
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    exact Nat.lt_of_lt_of_le (hgr_lt r3.2[idx] (List.getElem_mem hlt)) he45.length_le
  have hoAns5 : r4.2 < r5.1.length := Nat.lt_of_lt_of_le hw_oAns he5.length_le
  let cellGate := fun (rowModes : List Nat) (gC : List GateT) (idx : Nat) =>
    let cellW := r3.2.getD idx 0
    let mode := rowModes.getD idx 0
    if mode = 1 then emitAnd gC cellW 1
    else if mode = 2 then emitAnd gC cellW r5.2
    else if mode = 3 then emitAnd gC cellW r4.2
    else emitAnd gC 0 0
  let step6 := fun (g : List GateT) (target : Nat) =>
    let rt := emitList g (List.range ((Q + 1) * 9)) (cellGate (leadsTable.getD target []))
    emitAny rt.1 rt.2
  obtain ⟨hg6, he6, hl6, hns_len, hns_lt, hvns⟩ := emitList_spec (B := 5 * ((Q + 1) * 9)) hg5 (List.range (Q + 1))
    step6
    (fun n w => w < n) (fun hle hw => Nat.lt_of_lt_of_le hw hle)
    evalWire (fun he hw => evalWire_mono he hw)
    (fun A z target =>
      ((List.range ((Q + 1) * 9)).map fun idx =>
        let cellB := evalWire A z r5.1 (r3.2.getD idx 0)
        let mode := (leadsTable.getD target []).getD idx 0
        if mode = 1 then cellB
        else if mode = 2 then cellB && !evalWire A z r5.1 r4.2
        else if mode = 3 then cellB && evalWire A z r5.1 r4.2
        else false).any id)
    (fun {g} target _ hgG heG => by
      dsimp only [step6]
      obtain ⟨hgT, heT, hlT, ht_len, ht_lt, hvt⟩ := emitList_spec (B := 1) hgG (List.range ((Q + 1) * 9))
        (cellGate (leadsTable.getD target []))
        (fun n w => w < n) (fun hle hw => Nat.lt_of_lt_of_le hw hle)
        evalWire (fun he hw => evalWire_mono he hw)
        (fun A z idx =>
          let cellB := evalWire A z r5.1 (r3.2.getD idx 0)
          let mode := (leadsTable.getD target []).getD idx 0
          if mode = 1 then cellB
          else if mode = 2 then cellB && !evalWire A z r5.1 r4.2
          else if mode = 3 then cellB && evalWire A z r5.1 r4.2
          else false)
        (fun {gC} idx hidx hgC heC => by
          dsimp only [cellGate]
          have hi : idx < (Q + 1) * 9 := List.mem_range.mp hidx
          have hcellC := Nat.lt_of_lt_of_le (hgr_get5 idx hi) (heG.trans heC).length_le
          have hoC := Nat.lt_of_lt_of_le hoAns5 (heG.trans heC).length_le
          have hnoC := Nat.lt_of_lt_of_le hw_noAns (heG.trans heC).length_le
          set mode := (leadsTable.getD target []).getD idx 0
          by_cases m1 : mode = 1
          · simp only [m1, ↓reduceIte]
            obtain ⟨hg', he', hl', hw', hv'⟩ := emitAnd_spec hgC (r3.2.getD idx 0) 1
            refine ⟨hg', he', by omega, hw', fun A z => ?_⟩
            rw [hv' hcellC (by have := hgC.pos; omega) A z, evalWire_one hgC, Bool.and_true,
              evalWire_mono (heG.trans heC) (hgr_get5 idx hi)]
          · simp only [m1, ↓reduceIte]
            by_cases m2 : mode = 2
            · simp only [m2, ↓reduceIte]
              obtain ⟨hg', he', hl', hw', hv'⟩ := emitAnd_spec hgC (r3.2.getD idx 0) r5.2
              refine ⟨hg', he', by omega, hw', fun A z => ?_⟩
              rw [hv' hcellC hnoC A z, evalWire_mono (heG.trans heC) (hgr_get5 idx hi),
                evalWire_mono (heG.trans heC) hw_noAns, hv_noAns hw_oAns A z, evalWire_mono he5 hw_oAns]
            · simp only [m2, ↓reduceIte]
              by_cases m3 : mode = 3
              · simp only [m3, ↓reduceIte]
                obtain ⟨hg', he', hl', hw', hv'⟩ := emitAnd_spec hgC (r3.2.getD idx 0) r4.2
                refine ⟨hg', he', by omega, hw', fun A z => ?_⟩
                rw [hv' hcellC hoC A z, evalWire_mono (heG.trans heC) (hgr_get5 idx hi),
                  evalWire_mono (heG.trans heC) hoAns5]
              · simp only [m3, ↓reduceIte]
                obtain ⟨hg', he', hl', hw', hv'⟩ := emitAnd_spec hgC 0 0
                refine ⟨hg', he', by omega, hw', fun A z => ?_⟩
                rw [hv' (by have := hgC.pos; omega) (by have := hgC.pos; omega) A z, evalWire_zero hgC]; rfl)
      set rt := emitList g (List.range ((Q + 1) * 9)) (cellGate (leadsTable.getD target []))
      obtain ⟨hgA, heA, hlA, hwA, hvA⟩ := emitAny_spec hgT rt.2
      refine ⟨hgA, heT.trans heA, by simp [ht_len] at hlT hlA; omega, hwA, fun A z => ?_⟩
      rw [hvA ht_lt A z, hvt A z])
  set r6 := emitList r5.1 (List.range (Q + 1)) step6
  let opGate := fun (rowOps : List Bool) (gC : List GateT) (idx : Nat) =>
    if rowOps.getD idx false then emitAnd gC (r3.2.getD idx 0) 1 else emitAnd gC 0 0
  let step7 := fun (g : List GateT) (opIdx : Nat) =>
    let rt := emitList g (List.range ((Q + 1) * 9)) (opGate (opTable.getD opIdx []))
    emitAny rt.1 rt.2
  obtain ⟨hg7, he7, hl7, hop_len, hop_lt, hvop⟩ := emitList_spec (B := 5 * ((Q + 1) * 9)) hg6 (List.range 10)
    step7
    (fun n w => w < n) (fun hle hw => Nat.lt_of_lt_of_le hw hle)
    evalWire (fun he hw => evalWire_mono he hw)
    (fun A z opIdx =>
      ((List.range ((Q + 1) * 9)).map fun idx =>
        if (opTable.getD opIdx []).getD idx false then
          evalWire A z r5.1 (r3.2.getD idx 0)
        else false).any id)
    (fun {g} opIdx _ hgG heG => by
      dsimp only [step7]
      obtain ⟨hgT, heT, hlT, ht_len, ht_lt, hvt⟩ := emitList_spec (B := 1) hgG (List.range ((Q + 1) * 9))
        (opGate (opTable.getD opIdx []))
        (fun n w => w < n) (fun hle hw => Nat.lt_of_lt_of_le hw hle)
        evalWire (fun he hw => evalWire_mono he hw)
        (fun A z idx =>
          if (opTable.getD opIdx []).getD idx false then
            evalWire A z r5.1 (r3.2.getD idx 0)
          else false)
        (fun {gC} idx hidx hgC heC => by
          dsimp only [opGate]
          have hi : idx < (Q + 1) * 9 := List.mem_range.mp hidx
          have hcellC := Nat.lt_of_lt_of_le (hgr_get5 idx hi) (he6.trans (heG.trans heC)).length_le
          by_cases hb : (opTable.getD opIdx []).getD idx false
          · simp only [hb, ↓reduceIte]
            obtain ⟨hg', he', hl', hw', hv'⟩ := emitAnd_spec hgC (r3.2.getD idx 0) 1
            refine ⟨hg', he', by omega, hw', fun A z => ?_⟩
            rw [hv' hcellC (by have := hgC.pos; omega) A z, evalWire_one hgC, Bool.and_true,
              evalWire_mono (he6.trans (heG.trans heC)) (hgr_get5 idx hi)]
          · simp only [hb, Bool.false_eq_true, ↓reduceIte]
            obtain ⟨hg', he', hl', hw', hv'⟩ := emitAnd_spec hgC 0 0
            refine ⟨hg', he', by omega, hw', fun A z => ?_⟩
            rw [hv' (by have := hgC.pos; omega) (by have := hgC.pos; omega) A z, evalWire_zero hgC]; rfl)
      set rt := emitList g (List.range ((Q + 1) * 9)) (opGate (opTable.getD opIdx []))
      obtain ⟨hgA, heA, hlA, hwA, hvA⟩ := emitAny_spec hgT rt.2
      refine ⟨hgA, heT.trans heA, by simp [ht_len] at hlT hlA; omega, hwA, fun A z => ?_⟩
      rw [hvA ht_lt A z, hvt A z])
  set r7 := emitList r6.1 (List.range 10) step7
  have hop_get (k : Nat) (hk : k < 10) : r7.2.getD k 0 < r7.1.length := by
    have hlt : k < r7.2.length := by simp at hop_len; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    exact hop_lt _ (List.getElem_mem hlt)
  have heTo7 := he123.trans (he45.trans (he6.trans he7))
  obtain ⟨hg8, he8, hl8, hwt8, hv8⟩ := emitApplyTapeOps_spec hM hg7 wst.2.1
    (hwst.2.2.1.mono heTo7.length_le)
    (hop_get 0 (by decide)) (hop_get 1 (by decide)) (hop_get 2 (by decide))
    (hop_get 3 (by decide)) (hop_get 4 (by decide))
  set r8 := emitApplyTapeOps r7.1 wst.2.1
    (r7.2.getD 0 0) (r7.2.getD 1 0) (r7.2.getD 2 0) (r7.2.getD 3 0) (r7.2.getD 4 0)
  have heTo8 := heTo7.trans he8
  obtain ⟨hg9, he9, hl9, hqt9, hv9⟩ := emitApplyTapeOps_spec hM hg8 wst.2.2
    (hwst.2.2.2.mono heTo8.length_le)
    (Nat.lt_of_lt_of_le (hop_get 5 (by decide)) he8.length_le)
    (Nat.lt_of_lt_of_le (hop_get 6 (by decide)) he8.length_le)
    (Nat.lt_of_lt_of_le (hop_get 7 (by decide)) he8.length_le)
    (Nat.lt_of_lt_of_le (hop_get 8 (by decide)) he8.length_le)
    (Nat.lt_of_lt_of_le (hop_get 9 (by decide)) he8.length_le)
  set r9 := emitApplyTapeOps r8.1 wst.2.2
    (r7.2.getD 5 0) (r7.2.getD 6 0) (r7.2.getD 7 0) (r7.2.getD 8 0) (r7.2.getD 9 0)
  have heAll := heTo8.trans he9
  refine ⟨hg9, heAll, ?_, ?_, ?_⟩
  · simp only [List.length_range] at hl6 hl7
    have hp6 : 5 * ((Q + 1) * 9) * (Q + 1) = 45 * (Q + 1) ^ 2 := by
      rw [Nat.pow_two]; simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    have hp7 : 5 * ((Q + 1) * 9) * 10 = 450 * (Q + 1) := by
      simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    have hp4 : (T + 5) * T + 4 * T = (T + 9) * T := by rw [← Nat.add_mul, Nat.add_assoc]
    rw [hp6] at hl6; rw [hp7] at hl7
    omega
  · exact ⟨by simp at hns_len; exact hns_len,
      fun u hu => Nat.lt_of_lt_of_le (hns_lt u hu) (he7.trans (he8.trans he9)).length_le,
      hwt8.mono he9.length_le, hqt9⟩
  · intro A z actual curQ rem hq_eq hcur hst_ev hw_inv hq_inv hweight
    set wT0 := evalTape A z gs wst.2.1
    set qT0 := evalTape A z gs wst.2.2
    set sw := wT0.2.1; set sq := qT0.2.1
    have hsim := simStep_matches_run p A hq_eq hcur hw_inv hq_inv
    have hgrid_ev : ∀ idx < (Q + 1) * 9,
        evalWire A z r5.1 (r3.2.getD idx 0) =
          decide (idx = curQ * 9 + 3 * Encodable.encode (toSym sw) + Encodable.encode (toSym sq)) := by
      intro idx hidx
      have hlt_gr : idx < r3.2.length := hgr_len ▸ hidx
      rw [evalWire_mono he45 (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_gr]; exact hgr_lt _ (List.getElem_mem hlt_gr))]
      have hmap_idx := congrArg (fun l => l.getD idx false) (hvgr A z)
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlt_gr,
        Option.map_some, Option.getD_some,
        List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hidx,
        Option.map_some, Option.getD_some] at hmap_idx
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_gr, Option.getD_some, hmap_idx,
        ← grid_active_at Q hcur sw sq idx hidx]
      have h1 : evalWire A z r2.1 (wst.1.getD (idx / 9) 0) = ((idx / 9) == curQ) := by
        have hq_lt : idx / 9 < wst.1.length := by have := hwst.1; omega
        rw [evalWire_mono he12 (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq_lt]; exact hwst.2.1 _ (List.getElem_mem hq_lt))]
        have hm := congrArg (fun l => l.getD (idx / 9) false) hst_ev
        simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq_lt,
          List.getElem?_range (by omega : idx / 9 < Q + 1)] using hm
      have h2 : evalWire A z r2.1 (r1.2.getD ((idx % 9) / 3) 0) = symCodeMatch sw ((idx % 9) / 3) := by
        have hc_lt : (idx % 9) / 3 < r1.2.length := by omega
        rw [evalWire_mono he2 (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc_lt]; exact hwc_lt _ (List.getElem_mem hc_lt))]
        have hm := congrArg (fun l => l.getD ((idx % 9) / 3) false) (hvwc A z)
        have hc3 : (idx % 9) / 3 = 0 ∨ (idx % 9) / 3 = 1 ∨ (idx % 9) / 3 = 2 := by omega
        rcases hc3 with h0 | h0 | h0 <;> simp only [h0] at hm hc_lt ⊢ <;>
          simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc_lt, sw, wT0, evalTape] using hm
      have h3 : evalWire A z r2.1 (r2.2.getD (idx % 3) 0) = symCodeMatch sq (idx % 3) := by
        have hc_lt : idx % 3 < r2.2.length := by omega
        have hm := congrArg (fun l => l.getD (idx % 3) false) (hvqc A z)
        rw [evalSym_mono he1 hwst.2.2.2.2.2.2.1] at hm
        have hc3 : idx % 3 = 0 ∨ idx % 3 = 1 ∨ idx % 3 = 2 := by omega
        rcases hc3 with h0 | h0 | h0 <;> simp only [h0] at hm hc_lt ⊢ <;>
          simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc_lt, sq, qT0, evalTape] using hm
      rw [h1, h2, h3]
    have hoAns_ev : evalWire A z r5.1 r4.2 = A (queryWord actual.2.2) := by
      rw [evalWire_mono he5 hw_oAns]
      have hqt_eq := evalTape_mono (A := A) (z := z) he123 hwst.2.2.2
      exact hv_oAns A z actual.2.2 (hqt_eq ▸ hq_inv.2.2.2.1) (hqt_eq.symm ▸ hweight)
    set wc₀ := Encodable.encode (toSym sw)
    set qc₀ := Encodable.encode (toSym sq)
    have hwc₀ : wc₀ < 3 := by dsimp [wc₀]; cases toSym sw with | none => simp | some b => cases b <;> simp
    have hqc₀ : qc₀ < 3 := by dsimp [qc₀]; cases toSym sq with | none => simp | some b => cases b <;> simp
    set idx₀ := curQ * 9 + 3 * wc₀ + qc₀
    have hidx₀ : idx₀ < (Q + 1) * 9 := by omega
    have hdiv0 : idx₀ / 9 = curQ := by omega
    have hwc0 : (idx₀ % 9) / 3 = wc₀ := by omega
    have hqc0 : idx₀ % 3 = qc₀ := by omega
    have hgrid_any (f : Nat → Bool → Bool) (hf : ∀ idx, f idx false = false) :
        (((List.range ((Q + 1) * 9)).map fun idx => f idx (evalWire A z r5.1 (r3.2.getD idx 0))).any id) = f idx₀ true := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_map, List.any_eq_true, List.mem_range, Function.comp_apply, id_eq]
      constructor
      · rintro ⟨idx, hidx, h⟩
        rw [hgrid_ev idx hidx] at h
        by_cases heq : idx = idx₀
        · subst heq; simpa using h
        · simp [heq, hf] at h
      · intro h
        refine ⟨idx₀, hidx₀, ?_⟩
        rw [hgrid_ev idx₀ hidx₀]; simpa using h
    have hns_ev : r6.2.map (evalWire A z r9.1) =
        (List.range (Q + 1)).map (· == (simStep p curQ wT0 qT0 (A (queryWord actual.2.2))).1) := by
      rw [List.map_congr_left fun u hu => evalWire_mono (he7.trans (he8.trans he9)) (hns_lt u hu), hvns A z]
      refine List.map_congr_left fun target htarget => ?_
      have ht_lt : target < Q + 1 := List.mem_range.mp htarget
      have hleads_row : leadsTable.getD target [] =
          (List.range ((Q + 1) * 9)).map fun idx => cellLeadsToState p (idx / 9) ((idx % 9) / 3) (idx % 3) target := by
        simp [leadsTable, List.getD_eq_getElem?_getD, List.getElem?_range ht_lt]
      rw [hleads_row, hoAns_ev]
      set bO := A (queryWord actual.2.2)
      rw [hgrid_any (fun idx b =>
        let mode := ((List.range ((Q + 1) * 9)).map fun i => cellLeadsToState p (i / 9) ((i % 9) / 3) (i % 3) target).getD idx 0
        if mode = 1 then b else if mode = 2 then b && !bO else if mode = 3 then b && bO else false)
        (fun idx => by dsimp only; split_ifs <;> simp)]
      dsimp only [simStep]
      simpa [List.getD_eq_getElem?_getD, List.getElem?_range hidx₀, hdiv0, hwc0, hqc0, wc₀, qc₀] using
        cellLeadsToState_spec p curQ sw sq bO target
    have hop_ev (k : Nat) (hk : k < 10) :
        evalWire A z r7.1 (r7.2.getD k 0) = simHasOp p curQ sw sq (k + 1) := by
      have hmap_k := congrArg (fun l => l.getD k false) (hvop A z)
      have hlt_op : k < r7.2.length := by simp at hop_len; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlt_op,
        Option.map_some, Option.getD_some,
        List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk,
        Option.map_some, Option.getD_some] at hmap_k
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_op, Option.getD_some, hmap_k]
      have hrow : opTable.getD k [] =
          (List.range ((Q + 1) * 9)).map fun idx => cellHasOp p (idx / 9) ((idx % 9) / 3) (idx % 3) (k + 1) := by
        simp [opTable, List.getD_eq_getElem?_getD, List.getElem?_range hk]
      rw [hrow, hgrid_any (fun idx b =>
        if ((List.range ((Q + 1) * 9)).map fun i => cellHasOp p (i / 9) ((i % 9) / 3) (i % 3) (k + 1)).getD idx false = true
        then b else false) (fun idx => by split_ifs <;> rfl)]
      simp [List.getD_eq_getElem?_getD, List.getElem?_range hidx₀, hdiv0, hwc0, hqc0, wc₀, qc₀, simHasOp]
    have hwT'_ev : evalTape A z r9.1 r8.2 =
        (simStep p curQ wT0 qT0 (A (queryWord actual.2.2))).2.1 := by
      rw [evalTape_mono he9 hwt8, hv8 A z, evalTape_mono heTo7 hwst.2.2.1,
        hop_ev 0 (by decide), hop_ev 1 (by decide), hop_ev 2 (by decide),
        hop_ev 3 (by decide), hop_ev 4 (by decide)]
      rfl
    have hqT'_ev : evalTape A z r9.1 r9.2 =
        (simStep p curQ wT0 qT0 (A (queryWord actual.2.2))).2.2 := by
      rw [hv9 A z, evalTape_mono heTo8 hwst.2.2.2,
        evalWire_mono he8 (hop_get 5 (by decide)), evalWire_mono he8 (hop_get 6 (by decide)),
        evalWire_mono he8 (hop_get 7 (by decide)), evalWire_mono he8 (hop_get 8 (by decide)),
        evalWire_mono he8 (hop_get 9 (by decide)),
        hop_ev 5 (by decide), hop_ev 6 (by decide), hop_ev 7 (by decide),
        hop_ev 8 (by decide), hop_ev 9 (by decide)]
      rfl
    rw [← hsim.1] at hns_ev
    rw [hwT'_ev, hqT'_ev]
    exact ⟨hsim.1.symm ▸ hsim.2.1, hns_ev, hsim.2.2.1, hsim.2.2.2.1, hsim.2.2.2.2⟩

/-! ### Section 3.4: Full `compileOracleVerifier` Definition & Theorems -/

private def tableauIterStep (Q : Nat) (accTable : List Bool)
    (leadsTable : List (List Nat)) (opTable : List (List Bool)) (T : Nat)
    (st : List GateT × (WireState × List Nat)) : List GateT × (WireState × List Nat) :=
  let rAcc := emitAcceptFromTable Q accTable st.1 st.2.1.1 st.2.1.2.1.2.1 st.2.1.2.2.2.1
  let rNext := emitTableauStepFromTables Q leadsTable opTable T rAcc.1 st.2.1
  (rNext.1, (rNext.2, st.2.2 ++ [rAcc.2]))

private def compileVerifierTuple (Q : Nat) (accTable : List Bool)
    (leadsTable : List (List Nat)) (opTable : List (List Bool))
    (c_V k_V c_w k_w : Nat) (x : Word) : Nat × (List GateT × Nat) :=
  let W := c_w * (x.length + 1) ^ k_w
  let pre := OracleCircuit.unary x.length ++ x
  let P := pre.length
  let T := c_V * (P + W + 1) ^ k_V
  let M := P + W + T + 1
  let vc := 2 * W
  let r1 := emitList baseGates (List.range W) (emitInput vc)
  let r2 := emitList r1.1 (List.range W) fun g i => emitInput vc g (W + i)
  let r3 := emitList r2.1 (List.range (W - 1)) fun g i =>
    let s1 := emitNot g (r2.2.getD i 0)
    let s2 := emitAnd s1.1 (r2.2.getD (i + 1) 0) s1.2
    emitNot s2.1 s2.2
  let r4 := emitAll r3.1 r3.2
  let initSyms : List WireSym :=
    (pre.map fun b => (1, if b then 1 else 0)) ++
    ((List.range W).map fun i => (r2.2.getD i 0, r1.2.getD i 0)) ++
    List.replicate (T + 2) (0, 0)
  let wTape₀ : WireTape := (List.replicate M (0, 0), (initSyms.head?.getD (0, 0), initSyms.tail))
  let qTape₀ : WireTape := (List.replicate M (0, 0), ((0, 0), List.replicate M (0, 0)))
  let stateHot₀ : List Nat := 1 :: List.replicate Q 0
  let wst₀ : WireState := (stateHot₀, (wTape₀, qTape₀))
  let r5 := ((tableauIterStep Q accTable leadsTable opTable T)^[T]) (r4.1, (wst₀, []))
  let r6 := emitAcceptFromTable Q accTable r5.1 r5.2.1.1 r5.2.1.2.1.2.1 r5.2.1.2.2.2.1
  let accWires := r5.2.2 ++ [r6.2]
  let r7 := emitList r6.1 (List.range (W + 1)) fun g L =>
    let rSel :=
      if W = 0 then emitAnd g 1 1
      else if L = 0 then emitNot g (r2.2.getD 0 0)
      else if L < W then
        let gn := emitNot g (r2.2.getD L 0)
        emitAnd gn.1 (r2.2.getD (L - 1) 0) gn.2
      else emitAnd g (r2.2.getD (W - 1) 0) 1
    let tL := c_V * (P + L + 1) ^ k_V
    emitAnd rSel.1 rSel.2 (accWires.getD tL 0)
  let r8 := emitAny r7.1 r7.2
  let r9 := emitAnd r8.1 r4.2 r8.2
  (vc, (r9.1, r9.2))

/-- Tableau-to-circuit compiler translating an `NP^A` `OracleTapeMachine` verifier
`(e_V, c_V, k_V, c_w, k_w)` on input `x` into a polynomial-size `OracleCircuit.Circuit`. -/
def compileOracleVerifier (e_V c_V k_V c_w k_w : Nat) (x : Word) : Circuit :=
  let p := decodeProgram e_V
  let Q := p.length
  let accTable := (List.range ((Q + 1) * 9)).map (isAcceptCell p)
  let leadsTable := (List.range (Q + 1)).map fun target =>
    (List.range ((Q + 1) * 9)).map fun idx => cellLeadsToState p (idx / 9) ((idx % 9) / 3) (idx % 3) target
  let opTable := (List.range 10).map fun opIdx =>
    (List.range ((Q + 1) * 9)).map fun idx => cellHasOp p (idx / 9) ((idx % 9) / 3) (idx % 3) (opIdx + 1)
  let t := compileVerifierTuple Q accTable leadsTable opTable c_V k_V c_w k_w x
  ⟨t.1, t.2.1.map toGate, t.2.2⟩

private theorem mono_act_characterization (actVals : List Bool)
    (hmono : ∀ i < actVals.length - 1, !(actVals.getD (i + 1) false && !actVals.getD i false) = true) :
    (actVals.filter (· == true)).length ≤ actVals.length ∧
      ∀ i < actVals.length, actVals.getD i false = decide (i < (actVals.filter (· == true)).length) := by
  induction actVals with
  | nil => simp
  | cons b bs ih =>
      have hsub : ∀ i < bs.length - 1, !(bs.getD (i + 1) false && !bs.getD i false) = true := by
        intro i hi
        have hm := hmono (i + 1) (by simp; omega)
        simpa only [List.getD_cons_succ] using hm
      obtain ⟨hL, hget⟩ := ih hsub
      cases b with
      | false =>
          have hall_false : ∀ j < bs.length, bs.getD j false = false := by
            intro j
            induction j with
            | zero =>
                intro hj
                have h0 := hmono 0 (by simp; omega)
                simp only [List.getD_cons_succ, List.getD_cons_zero] at h0
                simpa using h0
            | succ j ihj =>
                intro hj
                have hprev := ihj (by omega)
                have hm := hsub j (by omega)
                rw [hprev] at hm
                simpa using hm
          have hfilt : (bs.filter (· == true)).length = 0 := by
            rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
            intro a ha; obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ha
            have := hall_false j hj
            simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] using this
          have hL0 : ((false :: bs).filter (· == true)).length = 0 := by simpa using hfilt
          rw [hL0]
          refine ⟨Nat.zero_le _, fun i hi => ?_⟩
          cases i with
          | zero => rfl
          | succ j =>
              simp only [List.getD_cons_succ, Nat.not_lt_zero, decide_false]
              exact hall_false j (by simp at hi; omega)
      | true =>
          rw [List.filter_cons_of_pos (by simp), List.length_cons]
          refine ⟨Nat.succ_le_succ hL, fun i hi => ?_⟩
          cases i with
          | zero => simp
          | succ j =>
              simp only [List.getD_cons_succ, Nat.succ_lt_succ_iff]
              exact hget j (by simp at hi; omega)

private theorem fields_length_le {us : List Nat} {N : Nat} (hall : ∀ u ∈ us, u < N) :
    (fields us).length ≤ us.length * N := by
  induction us with
  | nil => simp [fields]
  | cons u us ih =>
      have hu : u + 1 ≤ N := hall u List.mem_cons_self
      have hus := ih (fun v hv => hall v (List.mem_cons_of_mem _ hv))
      rw [show fields (u :: us) = unary u ++ fields us from rfl, List.length_append,
        unary_length, List.length_cons, Nat.succ_mul]
      omega

private theorem encodeGates_goodBuilder_le {vc R : Nat} {gs : List GateT}
    (hg : GoodBuilder vc R gs) :
    (encodeGates (gs.map toGate)).length ≤ gs.length * (vc + (R + 2) * (gs.length + 1) + 4) := by
  have hvalid := hg.2.1
  have horacle := hg.2.2
  have hsum : ∀ k ≤ gs.length,
      (encodeGates ((gs.take k).map toGate)).length ≤ k * (vc + (R + 2) * (gs.length + 1) + 4) := by
    intro k
    induction k with
    | zero => intro _; simp [encodeGates]
    | succ k ih =>
        intro hk
        have hk_lt : k < gs.length := by omega
        rw [List.take_succ_eq_append_getElem hk_lt, List.map_append, List.map_singleton,
          encodeGates, List.flatMap_append, List.flatMap_singleton, List.length_append]
        have hprev := ih (by omega)
        have hval_k : (toGate gs[k]).valid vc k = true := by
          have h := hvalid k (by simp [hk_lt])
          rwa [List.getElem_map] at h
        have hgate_le : (encodeGate (toGate gs[k])).length ≤ vc + (R + 2) * (gs.length + 1) + 4 := by
          rcases hgk : gs[k] with ⟨tag, i, j, us⟩
          rw [hgk] at hval_k
          have h2 : 2 * (gs.length + 1) ≤ (R + 2) * (gs.length + 1) := Nat.mul_le_mul_right _ (by omega)
          by_cases t0 : tag = 0; · subst t0; simp [toGate, encodeGate]
          by_cases t1 : tag = 1; · subst t1; simp [toGate, encodeGate]
          by_cases t2 : tag = 2
          · subst t2; simp [toGate, Gate.valid] at hval_k
            simp [toGate, encodeGate]; omega
          by_cases t3 : tag = 3
          · subst t3; simp [toGate, Gate.valid] at hval_k
            simp [toGate, encodeGate]; omega
          by_cases t4 : tag = 4
          · subst t4; simp [toGate, Gate.valid] at hval_k
            simp [toGate, encodeGate]; omega
          · by_cases t5 : tag = 5
            · subst t5
              have h5 : us.length ≤ R := horacle (5, i, j, us) (hgk ▸ List.getElem_mem hk_lt) rfl
              simp [toGate, Gate.valid] at hval_k
              have hf := fields_length_le (N := gs.length) fun u hu => by have := hval_k u hu; omega
              have hmul : us.length * (gs.length + 1) ≤ (R + 2) * (gs.length + 1) :=
                Nat.mul_le_mul_right _ (by omega)
              have hcomb : us.length + (fields us).length ≤ us.length * (gs.length + 1) := by
                rw [Nat.mul_add, Nat.mul_one, Nat.add_comm (us.length * gs.length)]; omega
              simp [toGate, encodeGate]; omega
            · simp [toGate, t0, t1, t2, t3, t4, t5, encodeGate]
        rw [Nat.succ_mul]
        exact Nat.add_le_add hprev hgate_le
  have hfin := hsum gs.length (Nat.le_refl _)
  rwa [List.take_length] at hfin

private def tableauStepCost (Q M T : Nat) : Nat :=
  60 * (Q + 1) ^ 2 + 626 * (Q + 1) + 280 * M + (T + 9) * T + 212

private theorem tableauIter_spec {vc R M T : Nat} (p : Program)
    (hTR : T ≤ R) (hMT : T ≤ M) (hM : 0 < M)
    {gs₀ : List GateT} (hg₀ : GoodBuilder vc R gs₀)
    (wst₀ : WireState) (hwst₀ : WireStateLt gs₀.length p.length M wst₀) :
    let Q := p.length
    let accTable := (List.range ((Q + 1) * 9)).map (isAcceptCell p)
    let leadsTable := (List.range (Q + 1)).map fun target =>
      (List.range ((Q + 1) * 9)).map fun idx => cellLeadsToState p (idx / 9) ((idx % 9) / 3) (idx % 3) target
    let opTable := (List.range 10).map fun opIdx =>
      (List.range ((Q + 1) * 9)).map fun idx => cellHasOp p (idx / 9) ((idx % 9) / 3) (idx % 3) (opIdx + 1)
    ∀ k ≤ T,
      let st := ((tableauIterStep Q accTable leadsTable opTable T)^[k]) (gs₀, (wst₀, []))
      GoodBuilder vc R st.1 ∧ Extends gs₀ st.1 ∧
        st.1.length ≤ gs₀.length + k * tableauStepCost Q M T ∧
        WireStateLt st.1.length Q M st.2.1 ∧
        st.2.2.length = k ∧ (∀ u ∈ st.2.2, u < st.1.length) ∧
        ∀ A z (actual₀ : Config),
          actual₀.1 = 0 →
          wst₀.1.map (evalWire A z gs₀) = (List.range (Q + 1)).map (· == 0) →
          SimTapeInv M T actual₀.2.1 (evalTape A z gs₀ wst₀.2.1) →
          SimTapeInv M T actual₀.2.2 (evalTape A z gs₀ wst₀.2.2) →
          tapePresWeight (evalTape A z gs₀ wst₀.2.2) = 0 →
            (run p A k actual₀).1 ≤ Q ∧
            st.2.1.1.map (evalWire A z st.1) = (List.range (Q + 1)).map (· == (run p A k actual₀).1) ∧
            SimTapeInv M (T - k) (run p A k actual₀).2.1 (evalTape A z st.1 st.2.1.2.1) ∧
            SimTapeInv M (T - k) (run p A k actual₀).2.2 (evalTape A z st.1 st.2.1.2.2) ∧
            tapePresWeight (evalTape A z st.1 st.2.1.2.2) ≤ k ∧
            (∀ t < k, evalWire A z st.1 (st.2.2.getD t 0) =
              decide (OracleFuel.output (machine p) (run p A t actual₀) = some true)) := by
  dsimp only
  set Q := p.length
  set accTable := (List.range ((Q + 1) * 9)).map (isAcceptCell p)
  set leadsTable := (List.range (Q + 1)).map fun target =>
    (List.range ((Q + 1) * 9)).map fun idx => cellLeadsToState p (idx / 9) ((idx % 9) / 3) (idx % 3) target
  set opTable := (List.range 10).map fun opIdx =>
    (List.range ((Q + 1) * 9)).map fun idx => cellHasOp p (idx / 9) ((idx % 9) / 3) (idx % 3) (opIdx + 1)
  intro k
  induction k with
  | zero =>
      intro _
      refine ⟨hg₀, Extends.refl _, by simp, hwst₀, rfl, by simp, ?_⟩
      intro A z actual₀ hq₀ hst₀ hw₀ hq_inv₀ hwt₀
      refine ⟨by simp [run, hq₀], by simpa [run, hq₀] using hst₀, by simpa [run] using hw₀,
        by simpa [run] using hq_inv₀, by simp [hwt₀], fun t ht => by omega⟩
  | succ k ih =>
      intro hk
      have hk_lt : k < T := by omega
      rw [Function.iterate_succ_apply']
      obtain ⟨hg_s, he_s, hl_s, hwst_s, hlen_s, hlt_s, hsem_s⟩ := ih (by omega)
      set st := ((tableauIterStep Q accTable leadsTable opTable T)^[k]) (gs₀, (wst₀, []))
      unfold tableauIterStep; dsimp only
      obtain ⟨hgA, heA, hlA, hwA, hvA⟩ := emitAcceptFromTable_spec p hg_s st.2.1.1
        ⟨hwst_s.1, hwst_s.2.1⟩ st.2.1.2.1.2.1 st.2.1.2.2.2.1
        hwst_s.2.2.1.2.2.2.1 hwst_s.2.2.2.2.2.2.1
      set rAcc := emitAcceptFromTable Q accTable st.1 st.2.1.1 st.2.1.2.1.2.1 st.2.1.2.2.2.1
      obtain ⟨hgN, heN, hlN, hwstN, hvN⟩ := emitTableauStepFromTables_spec p hTR hMT hM hgA st.2.1
        (hwst_s.mono heA.length_le)
      set rNext := emitTableauStepFromTables Q leadsTable opTable T rAcc.1 st.2.1
      have heAN := heA.trans heN
      refine ⟨hgN, he_s.trans heAN, ?_, hwstN, by simp [hlen_s], ?_, ?_⟩
      · rw [Nat.succ_mul]; dsimp only [Q, tableauStepCost] at hl_s hlA hlN ⊢; omega
      · intro u hu; rcases List.mem_append.mp hu with hm | hm
        · exact Nat.lt_of_lt_of_le (hlt_s u hm) heAN.length_le
        · simp at hm; subst hm; exact Nat.lt_of_lt_of_le hwA heN.length_le
      · intro A z actual₀ hq₀ hst₀ hw₀ hq_inv₀ hwt₀
        obtain ⟨hq_k, hst_k, hw_k, hq_inv_k, hwt_k, hprev⟩ := hsem_s A z actual₀ hq₀ hst₀ hw₀ hq_inv₀ hwt₀
        set cfg_k := run p A k actual₀
        have hrem_eq : T - k = (T - (k + 1)) + 1 := by omega
        have hst_A : st.2.1.1.map (evalWire A z rAcc.1) = (List.range (Q + 1)).map (· == cfg_k.1) :=
          (List.map_congr_left fun u hu => evalWire_mono heA (hwst_s.2.1 u hu)).trans hst_k
        have hwT_A := evalTape_mono (A := A) (z := z) heA hwst_s.2.2.1
        have hqT_A := evalTape_mono (A := A) (z := z) heA hwst_s.2.2.2
        obtain ⟨hq_next, hst_next, hw_next, hq_next_inv, hwt_next⟩ :=
          hvN A z cfg_k cfg_k.1 (T - (k + 1)) rfl hq_k hst_A
            (hwT_A ▸ hrem_eq ▸ hw_k) (hqT_A ▸ hrem_eq ▸ hq_inv_k)
            (hqT_A.symm ▸ Nat.lt_of_le_of_lt hwt_k hk_lt)
        have hrun_succ : run p A (k + 1) actual₀ = run p A 1 cfg_k :=
          CircuitClosureOracle.run_add p A k 1 actual₀
        rw [hrun_succ]
        refine ⟨hq_next, hst_next, hw_next, hq_next_inv, by rw [hqT_A] at hwt_next; omega, ?_⟩
        intro t ht
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp ht) with hlt | rfl
        · have hlt' : t < st.2.2.length := hlen_s ▸ hlt
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt',
            List.getElem?_eq_getElem hlt', Option.getD_some,
            evalWire_mono heAN (hlt_s _ (List.getElem_mem hlt'))]
          simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt'] using hprev t hlt
        · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (hlen_s ▸ Nat.le_refl _),
            hlen_s, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some,
            evalWire_mono heN hwA, hvA A z cfg_k.1 hq_k hst_k]
          exact simAcceptNow_eq_output p hw_k.2.2.2.1.2.1 hq_inv_k.2.2.2.1.2.1

private theorem selVal_eq_decide (W L L₀ : Nat) (hL : L ≤ W) (hL₀ : L₀ ≤ W) :
    (if W = 0 then true
     else if L = 0 then !decide (0 < L₀)
     else if L < W then decide (L - 1 < L₀) && !decide (L < L₀)
     else decide (W - 1 < L₀)) = decide (L = L₀) := by
  by_cases hW : W = 0
  · subst hW; simp only [↓reduceIte]; apply Bool.eq_iff_iff.mpr; simp; omega
  · simp only [hW, ↓reduceIte]
    by_cases h0 : L = 0
    · subst h0; simp only [↓reduceIte]; apply Bool.eq_iff_iff.mpr; simp; omega
    · simp only [h0, ↓reduceIte]
      by_cases hlt : L < W
      · simp only [hlt, ↓reduceIte]; apply Bool.eq_iff_iff.mpr; simp; omega
      · simp only [hlt, ↓reduceIte]; apply Bool.eq_iff_iff.mpr; simp; omega

attribute [local irreducible] emitTableauStepFromTables tableauIterStep

private theorem compileVerifierTuple_spec (e_V c_V k_V c_w k_w : Nat) (x : Word) :
    let p := decodeProgram e_V
    let Q := p.length
    let accTable := (List.range ((Q + 1) * 9)).map (isAcceptCell p)
    let leadsTable := (List.range (Q + 1)).map fun target =>
      (List.range ((Q + 1) * 9)).map fun idx => cellLeadsToState p (idx / 9) ((idx % 9) / 3) (idx % 3) target
    let opTable := (List.range 10).map fun opIdx =>
      (List.range ((Q + 1) * 9)).map fun idx => cellHasOp p (idx / 9) ((idx % 9) / 3) (idx % 3) (opIdx + 1)
    let W := c_w * (x.length + 1) ^ k_w
    let P := (OracleCircuit.unary x.length ++ x).length
    let T := c_V * (P + W + 1) ^ k_V
    let M := P + W + T + 1
    let t := compileVerifierTuple Q accTable leadsTable opTable c_V k_V c_w k_w x
    t.1 = 2 * W ∧ GoodBuilder (2 * W) T t.2.1 ∧ t.2.2 < t.2.1.length ∧
      t.2.1.length ≤ 13 * W + T * tableauStepCost Q M T + 126 * (Q + 1) + 25 ∧
      ∀ A z, z.length = 2 * W →
        (evalWire A z t.2.1 t.2.2 = true ↔
          ∃ w : Word, w.length ≤ W ∧ z.take w.length = w ∧
            (∀ i < W, OracleCircuit.lookup z (W + i) = decide (i < w.length)) ∧
            evalCode e_V A (pairWord x w) (c_V * ((pairWord x w).length + 1) ^ k_V) = some true) := by
  dsimp only
  set p := decodeProgram e_V
  set Q := p.length
  set accTable := (List.range ((Q + 1) * 9)).map (isAcceptCell p)
  set leadsTable := (List.range (Q + 1)).map fun target =>
    (List.range ((Q + 1) * 9)).map fun idx => cellLeadsToState p (idx / 9) ((idx % 9) / 3) (idx % 3) target
  set opTable := (List.range 10).map fun opIdx =>
    (List.range ((Q + 1) * 9)).map fun idx => cellHasOp p (idx / 9) ((idx % 9) / 3) (idx % 3) (opIdx + 1)
  unfold compileVerifierTuple; dsimp only
  set W := c_w * (x.length + 1) ^ k_w
  set pre := OracleCircuit.unary x.length ++ x
  have hP_eq : pre.length = 2 * x.length + 1 := by simp [pre]; omega
  set P := pre.length
  set T := c_V * (P + W + 1) ^ k_V
  set M := P + W + T + 1
  set vc := 2 * W
  have hg0 := baseGates_good vc T
  obtain ⟨hg1, he1, hl1, hlen1, hlt1, hv1⟩ := emitList_spec (B := 1) hg0 (List.range W)
    (emitInput vc) (fun n w => w < n) (fun hle hw => Nat.lt_of_lt_of_le hw hle)
    evalWire (fun he hw => evalWire_mono he hw)
    (fun _ z i => OracleCircuit.lookup z i)
    (fun {g} i hi hgG _ => by
      have hiW : i < W := List.mem_range.mp hi
      obtain ⟨hg', he', hl', hw', hv'⟩ := emitInput_spec hgG i
      exact ⟨hg', he', by omega, hw', hv' (by omega)⟩)
  set r1 := emitList baseGates (List.range W) (emitInput vc)
  obtain ⟨hg2, he2, hl2, hlen2, hlt2, hv2⟩ := emitList_spec (B := 1) hg1 (List.range W)
    (fun g i => emitInput vc g (W + i)) (fun n w => w < n) (fun hle hw => Nat.lt_of_lt_of_le hw hle)
    evalWire (fun he hw => evalWire_mono he hw)
    (fun _ z i => OracleCircuit.lookup z (W + i))
    (fun {g} i hi hgG _ => by
      have hiW : i < W := List.mem_range.mp hi
      obtain ⟨hg', he', hl', hw', hv'⟩ := emitInput_spec hgG (W + i)
      exact ⟨hg', he', by omega, hw', hv' (by omega)⟩)
  set r2 := emitList r1.1 (List.range W) fun g i => emitInput vc g (W + i)
  have hr1_get (i : Nat) (hi : i < W) : r1.2.getD i 0 < r2.1.length := by
    have hi' : i < r1.2.length := by simp at hlen1; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
    exact Nat.lt_of_lt_of_le (hlt1 _ (List.getElem_mem hi')) he2.length_le
  have hr2_get (i : Nat) (hi : i < W) : r2.2.getD i 0 < r2.1.length := by
    have hi' : i < r2.2.length := by simp at hlen2; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
    exact hlt2 _ (List.getElem_mem hi')
  let step3 := fun (g : List GateT) (i : Nat) =>
    let s1 := emitNot g (r2.2.getD i 0)
    let s2 := emitAnd s1.1 (r2.2.getD (i + 1) 0) s1.2
    emitNot s2.1 s2.2
  obtain ⟨hg3, he3, hl3, hlen3, hlt3, hv3⟩ := emitList_spec (B := 3) hg2 (List.range (W - 1))
    step3
    (fun n w => w < n) (fun hle hw => Nat.lt_of_lt_of_le hw hle)
    evalWire (fun he hw => evalWire_mono he hw)
    (fun A z i => !(evalWire A z r2.1 (r2.2.getD (i + 1) 0) && !evalWire A z r2.1 (r2.2.getD i 0)))
    (fun {g} i hi hgG heG => by
      dsimp only [step3]
      have hiW : i + 1 < W := by have := List.mem_range.mp hi; omega
      obtain ⟨hgS1, heS1, hlS1, hwS1, hvS1⟩ := emitNot_spec hgG (r2.2.getD i 0)
      set s1 := emitNot g (r2.2.getD i 0)
      obtain ⟨hgS2, heS2, hlS2, hwS2, hvS2⟩ := emitAnd_spec hgS1 (r2.2.getD (i + 1) 0) s1.2
      set s2 := emitAnd s1.1 (r2.2.getD (i + 1) 0) s1.2
      obtain ⟨hgS3, heS3, hlS3, hwS3, hvS3⟩ := emitNot_spec hgS2 s2.2
      refine ⟨hgS3, heS1.trans (heS2.trans heS3), by omega, hwS3, fun A z => ?_⟩
      have u0 := hr2_get i (by omega)
      have u1 := hr2_get (i + 1) hiW
      rw [hvS3 hwS2 A z, hvS2 (Nat.lt_of_lt_of_le u1 (heG.trans heS1).length_le) hwS1 A z,
        evalWire_mono (heG.trans heS1) u1, hvS1 (Nat.lt_of_lt_of_le u0 heG.length_le) A z,
        evalWire_mono heG u0])
  set r3 := emitList r2.1 (List.range (W - 1)) step3
  obtain ⟨hg4, he4, hl4, hw4, hv4⟩ := emitAll_spec hg3 r3.2
  set r4 := emitAll r3.1 r3.2
  have he24 := he3.trans he4
  set initSyms : List WireSym :=
    (pre.map fun b => (1, if b then 1 else 0)) ++
    ((List.range W).map fun i => (r2.2.getD i 0, r1.2.getD i 0)) ++
    List.replicate (T + 2) (0, 0)
  set wTape₀ : WireTape := (List.replicate M (0, 0), (initSyms.head?.getD (0, 0), initSyms.tail))
  set qTape₀ : WireTape := (List.replicate M (0, 0), ((0, 0), List.replicate M (0, 0)))
  set stateHot₀ : List Nat := 1 :: List.replicate Q 0
  set wst₀ : WireState := (stateHot₀, (wTape₀, qTape₀))
  have hinit_len : initSyms.length = M + 1 := by simp [initSyms, M, P]; omega
  have h01_r4 : SymLt r4.1.length (0, 0) ∧ SymLt r4.1.length (1, 0) ∧ SymLt r4.1.length (1, 1) := by
    have := hg4.pos; exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  have hinit_lt : ∀ s ∈ initSyms, SymLt r4.1.length s := by
    intro s hs
    rcases List.mem_append.mp hs with h12 | hrep
    · rcases List.mem_append.mp h12 with hpre | hwit
      · obtain ⟨b, _, rfl⟩ := List.mem_map.mp hpre
        cases b <;> [exact h01_r4.2.1; exact h01_r4.2.2]
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hwit
        have hiW : i < W := List.mem_range.mp hi
        exact ⟨Nat.lt_of_lt_of_le (hr2_get i hiW) he24.length_le,
          Nat.lt_of_lt_of_le (hr1_get i hiW) he24.length_le⟩
    · obtain ⟨_, rfl⟩ := List.mem_replicate.mp hrep
      exact h01_r4.1
  have hwst₀ : WireStateLt r4.1.length Q M wst₀ := by
    refine ⟨by simp [wst₀, stateHot₀], ?_, ?_, ?_⟩
    · intro u hu; simp [wst₀, stateHot₀] at hu
      have := hg4.pos; rcases hu with rfl | ⟨_, rfl⟩ <;> omega
    · refine ⟨by simp [wst₀, wTape₀], by simp [wst₀, wTape₀, hinit_len], ?_, ?_, ?_⟩
      · intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; exact h01_r4.1
      · dsimp [wst₀, wTape₀]; cases hhd : initSyms with
        | nil => exact h01_r4.1
        | cons hd _ => exact hinit_lt hd (by simp [hhd])
      · intro s hs; exact hinit_lt s (List.mem_of_mem_tail hs)
    · refine ⟨by simp [wst₀, qTape₀], by simp [wst₀, qTape₀], ?_, h01_r4.1, ?_⟩
      · intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; exact h01_r4.1
      · intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; exact h01_r4.1
  obtain ⟨hg5, he5, hl5, hwst5, hlen5, hlt5, hsem5⟩ :=
    tableauIter_spec p (Nat.le_refl T) (by simp [M]; omega) (by simp [M]) hg4 wst₀ hwst₀ T (Nat.le_refl T)
  set r5 := ((tableauIterStep Q accTable leadsTable opTable T)^[T]) (r4.1, (wst₀, []))
  obtain ⟨hg6, he6, hl6, hw6, hv6⟩ := emitAcceptFromTable_spec p hg5 r5.2.1.1
    ⟨hwst5.1, hwst5.2.1⟩ r5.2.1.2.1.2.1 r5.2.1.2.2.2.1
    hwst5.2.2.1.2.2.2.1 hwst5.2.2.2.2.2.2.1
  set r6 := emitAcceptFromTable Q accTable r5.1 r5.2.1.1 r5.2.1.2.1.2.1 r5.2.1.2.2.2.1
  set accWires := r5.2.2 ++ [r6.2]
  have he26 := he24.trans (he5.trans he6)
  have hacc_get (t : Nat) (ht : t ≤ T) : accWires.getD t 0 < r6.1.length := by
    have ht' : t < accWires.length := by simp [accWires, hlen5]; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht', Option.getD_some]
    have hm := List.getElem_mem ht'
    rcases List.mem_append.mp hm with h1 | h2
    · exact Nat.lt_of_lt_of_le (hlt5 _ h1) he6.length_le
    · simp at h2; rw [h2]; exact hw6
  let selGate := fun (g : List GateT) (L : Nat) =>
    if W = 0 then emitAnd g 1 1
    else if L = 0 then emitNot g (r2.2.getD 0 0)
    else if L < W then
      let gn := emitNot g (r2.2.getD L 0)
      emitAnd gn.1 (r2.2.getD (L - 1) 0) gn.2
    else emitAnd g (r2.2.getD (W - 1) 0) 1
  let step7 := fun (g : List GateT) (L : Nat) =>
    let rSel := selGate g L
    let tL := c_V * (P + L + 1) ^ k_V
    emitAnd rSel.1 rSel.2 (accWires.getD tL 0)
  obtain ⟨hg7, he7, hl7, hlen7, hlt7, hv7⟩ := emitList_spec (B := 3) hg6 (List.range (W + 1))
    step7
    (fun n w => w < n) (fun hle hw => Nat.lt_of_lt_of_le hw hle)
    evalWire (fun he hw => evalWire_mono he hw)
    (fun A z L =>
      (if W = 0 then true
       else if L = 0 then !evalWire A z r6.1 (r2.2.getD 0 0)
       else if L < W then evalWire A z r6.1 (r2.2.getD (L - 1) 0) && !evalWire A z r6.1 (r2.2.getD L 0)
       else evalWire A z r6.1 (r2.2.getD (W - 1) 0)) &&
      evalWire A z r6.1 (accWires.getD (c_V * (P + L + 1) ^ k_V) 0))
    (fun {g} L hL_mem hgG heG => by
      dsimp only [step7]
      have hLW : L ≤ W := by have := List.mem_range.mp hL_mem; omega
      have htL : c_V * (P + L + 1) ^ k_V ≤ T :=
        Nat.mul_le_mul_left c_V (Nat.pow_le_pow_left (by omega) k_V)
      have hacc_lt := hacc_get (c_V * (P + L + 1) ^ k_V) htL
      have hSel :
          let rSel := selGate g L
          GoodBuilder vc T rSel.1 ∧ Extends g rSel.1 ∧ rSel.1.length ≤ g.length + 2 ∧ rSel.2 < rSel.1.length ∧
            ∀ A z, evalWire A z rSel.1 rSel.2 =
              (if W = 0 then true
               else if L = 0 then !evalWire A z r6.1 (r2.2.getD 0 0)
               else if L < W then evalWire A z r6.1 (r2.2.getD (L - 1) 0) && !evalWire A z r6.1 (r2.2.getD L 0)
               else evalWire A z r6.1 (r2.2.getD (W - 1) 0)) := by
        dsimp only [selGate]
        by_cases hW : W = 0
        · simp only [hW, ↓reduceIte]
          obtain ⟨hgS, heS, hlS, hwS, hvS⟩ := emitAnd_spec hgG 1 1
          refine ⟨hgS, heS, by omega, hwS, fun A z => ?_⟩
          rw [hvS (by have := hgG.pos; omega) (by have := hgG.pos; omega) A z, evalWire_one hgG]; rfl
        · simp only [hW, ↓reduceIte]
          by_cases h0 : L = 0
          · simp only [h0, ↓reduceIte]
            obtain ⟨hgS, heS, hlS, hwS, hvS⟩ := emitNot_spec hgG (r2.2.getD 0 0)
            have hu0 := Nat.lt_of_lt_of_le (hr2_get 0 (by omega)) he26.length_le
            refine ⟨hgS, heS, by omega, hwS, fun A z => ?_⟩
            rw [hvS (Nat.lt_of_lt_of_le hu0 heG.length_le) A z, evalWire_mono heG hu0]
          · simp only [h0, ↓reduceIte]
            by_cases hlt : L < W
            · simp only [hlt, ↓reduceIte]
              obtain ⟨hgN1, heN1, hlN1, hwN1, hvN1⟩ := emitNot_spec hgG (r2.2.getD L 0)
              set gn := emitNot g (r2.2.getD L 0)
              obtain ⟨hgA2, heA2, hlA2, hwA2, hvA2⟩ := emitAnd_spec hgN1 (r2.2.getD (L - 1) 0) gn.2
              have huL := Nat.lt_of_lt_of_le (hr2_get L hlt) he26.length_le
              have huLm := Nat.lt_of_lt_of_le (hr2_get (L - 1) (by omega)) he26.length_le
              refine ⟨hgA2, heN1.trans heA2, by omega, hwA2, fun A z => ?_⟩
              rw [hvA2 (Nat.lt_of_lt_of_le huLm (heG.trans heN1).length_le) hwN1 A z,
                evalWire_mono (heG.trans heN1) huLm,
                hvN1 (Nat.lt_of_lt_of_le huL heG.length_le) A z, evalWire_mono heG huL]
            · simp only [hlt, ↓reduceIte]
              obtain ⟨hgS, heS, hlS, hwS, hvS⟩ := emitAnd_spec hgG (r2.2.getD (W - 1) 0) 1
              have huW := Nat.lt_of_lt_of_le (hr2_get (W - 1) (by omega)) he26.length_le
              refine ⟨hgS, heS, by omega, hwS, fun A z => ?_⟩
              rw [hvS (Nat.lt_of_lt_of_le huW heG.length_le) (by have := hgG.pos; omega) A z,
                evalWire_one hgG, Bool.and_true, evalWire_mono heG huW]
      obtain ⟨hgS, heS, hlS, hwS, hvS⟩ := hSel
      set rSel := selGate g L
      obtain ⟨hgF, heF, hlF, hwF, hvF⟩ := emitAnd_spec hgS rSel.2 (accWires.getD (c_V * (P + L + 1) ^ k_V) 0)
      refine ⟨hgF, heS.trans heF, by omega, hwF, fun A z => ?_⟩
      rw [hvF hwS (Nat.lt_of_lt_of_le hacc_lt (heG.trans heS).length_le) A z,
        hvS A z, evalWire_mono (heG.trans heS) hacc_lt])
  set r7 := emitList r6.1 (List.range (W + 1)) step7
  obtain ⟨hg8, he8, hl8, hw8, hv8⟩ := emitAny_spec hg7 r7.2
  set r8 := emitAny r7.1 r7.2
  obtain ⟨hg9, he9, hl9, hw9, hv9⟩ := emitAnd_spec hg8 r4.2 r8.2
  have he48 := he5.trans (he6.trans (he7.trans he8))
  refine ⟨rfl, hg9, hw9, ?_, ?_⟩
  · simp only [baseGates, List.length_cons, List.length_nil, List.length_range] at hl1 hl2 hl3 hl4 hl7 hl8 hlen3 hlen7
    dsimp only [Q] at hl5 hl6 ⊢
    omega
  · intro A z hz_len
    have hr1_val (i : Nat) (hi : i < W) :
        evalWire A z r4.1 (r1.2.getD i 0) = OracleCircuit.lookup z i := by
      have hi' : i < r1.2.length := by simp at hlen1; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some,
        evalWire_mono (he2.trans he24) (hlt1 _ (List.getElem_mem hi'))]
      have hm := congrArg (fun l => l.getD i false) (hv1 A z)
      simpa [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi',
        List.getElem?_range hi] using hm
    have hr2_val (i : Nat) (hi : i < W) :
        evalWire A z r2.1 (r2.2.getD i 0) = OracleCircuit.lookup z (W + i) := by
      have hi' : i < r2.2.length := by simp at hlen2; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
      have hm := congrArg (fun l => l.getD i false) (hv2 A z)
      simpa [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi',
        List.getElem?_range hi] using hm
    have hr2_val6 (i : Nat) (hi : i < W) :
        evalWire A z r6.1 (r2.2.getD i 0) = OracleCircuit.lookup z (W + i) := by
      rw [evalWire_mono he26 (hr2_get i hi), hr2_val i hi]
    have hr4_ev : evalWire A z r8.1 r4.2 =
        ((List.range (W - 1)).map fun i =>
          !(OracleCircuit.lookup z (W + (i + 1)) && !OracleCircuit.lookup z (W + i))).all id := by
      rw [evalWire_mono he48 hw4, hv4 hlt3 A z, hv3 A z]
      congr 1; refine List.map_congr_left fun i hi => ?_
      have hiW : i + 1 < W := by have := List.mem_range.mp hi; omega
      rw [hr2_val (i + 1) hiW, hr2_val i (by omega)]
    rw [hv9 (Nat.lt_of_lt_of_le hw4 he48.length_le) hw8 A z, hr4_ev, hv8 hlt7 A z, hv7 A z]
    have hsim_run : ∀ (w : Word), w.length ≤ W → z.take w.length = w →
        (∀ i < W, OracleCircuit.lookup z (W + i) = decide (i < w.length)) →
        ∀ t ≤ T, evalWire A z r6.1 (accWires.getD t 0) =
          decide (evalCode e_V A (pairWord x w) t = some true) := by
      intro w hw_le hzw hact
      set L₀ := w.length
      have hst0_ev : wst₀.1.map (evalWire A z r4.1) = (List.range (Q + 1)).map (· == 0) := by
        dsimp [wst₀, stateHot₀]
        rw [List.range_succ_eq_map, List.map_cons, evalWire_one hg4]
        congr 1
        apply List.ext_getElem (by simp)
        intro j hj1 hj2
        simp [evalWire_zero hg4]
      have hq_inv0 : SimTapeInv M T blank (evalTape A z r4.1 wst₀.2.2) := by
        refine ⟨by simp [M], by simp [wst₀, qTape₀, evalTape], by simp [wst₀, qTape₀, evalTape], ?_, ?_⟩
        · refine ⟨⟨[], 0, M, rfl, by simp [toActualTape, wst₀, qTape₀, evalTape, evalSym, evalWire_zero hg4, toSym]⟩,
            by simp [toActualTape, wst₀, qTape₀, evalTape, evalSym, evalWire_zero hg4, toSym, blank],
            ⟨[], 0, M, rfl, by simp [toActualTape, wst₀, qTape₀, evalTape, evalSym, evalWire_zero hg4, toSym]⟩⟩
        · intro i _ hiM
          simp [wst₀, qTape₀, evalTape, List.getD_eq_getElem?_getD, hiM, evalSym, evalWire_zero hg4, toSym]
      have hinit_syms_ev : (initSyms.map (evalSym A z r4.1)).map toSym =
          (pairWord x w).map some ++ List.replicate (W - L₀ + (T + 2)) none := by
        have hp1 : (((pre.map fun b : Bool => ((1 : Nat), if b then (1 : Nat) else 0)).map
            (evalSym A z r4.1)).map toSym) = pre.map some := by
          rw [List.map_map, List.map_map]
          refine List.map_congr_left fun b _ => ?_
          cases b <;> simp [evalSym, evalWire_zero hg4, evalWire_one hg4, toSym]
        have hp2 : ((((List.range W).map fun i => (r2.2.getD i 0, r1.2.getD i 0)).map
            (evalSym A z r4.1)).map toSym) = w.map some ++ List.replicate (W - L₀) none := by
          apply List.ext_getElem (by simp [L₀, hw_le])
          intro i hi1 hi2
          have hiW : i < W := by simp at hi1; omega
          simp only [List.getElem_map, List.getElem_range]
          have he1_i : evalWire A z r4.1 (r1.2.getD i 0) = OracleCircuit.lookup z i := hr1_val i hiW
          have he2_i : evalWire A z r4.1 (r2.2.getD i 0) = decide (i < L₀) := by
            rw [evalWire_mono he24 (hr2_get i hiW), hr2_val i hiW, hact i hiW]
          by_cases hiL : i < L₀
          · have hzi : OracleCircuit.lookup z i = w[i] := by
              let ztk := z.take L₀
              have htk : ztk[i]? = w[i]? := congrArg (·[i]?) hzw
              have hiz : i < z.length := by omega
              dsimp [ztk] at htk
              rw [List.getElem?_take_of_lt hiL, List.getElem?_eq_getElem hiz,
                List.getElem?_eq_getElem hiL] at htk
              simpa [OracleCircuit.lookup, List.getElem?_eq_getElem hiz] using Option.some.inj htk
            rw [List.getElem_append_left (by simpa [L₀] using hiL)]
            simp [evalSym, ← List.getD_eq_getElem?_getD, he1_i, he2_i, hiL, hzi, toSym]
          · rw [List.getElem_append_right (by simp [L₀]; omega)]
            simp [evalSym, ← List.getD_eq_getElem?_getD, he1_i, he2_i, hiL, toSym]
        have hp3 : (((List.replicate (T + 2) ((0 : Nat), (0 : Nat))).map
            (evalSym A z r4.1)).map toSym) = List.replicate (T + 2) none := by
          simp [evalSym, evalWire_zero hg4, toSym]
        dsimp only [initSyms]
        rw [List.map_append, List.map_append, List.map_append, List.map_append, hp1, hp2, hp3]
        dsimp only [pre]
        simp only [pairWord, List.map_append, List.replicate_add, List.append_assoc]
      have hw_inv0 : SimTapeInv M T (BinaryMachine.initial (pairWord x w)).2 (evalTape A z r4.1 wst₀.2.1) := by
        refine ⟨by simp [M], by simp [wst₀, wTape₀, evalTape],
          by simp [wst₀, wTape₀, evalTape, hinit_len], ?_, ?_⟩
        · have hne : (pairWord x w).map some ≠ [] := by simp [pairWord, OracleCircuit.unary]
          rcases hpw : (pairWord x w).map some with _ | ⟨hd, tl⟩
          · exact False.elim (hne hpw)
          · have his : (initSyms.map (evalSym A z r4.1)).map toSym =
                hd :: (tl ++ List.replicate (W - L₀ + (T + 2)) none) := by
              simpa [hpw] using hinit_syms_ev
            refine ⟨⟨[], 0, M, rfl, by simp [toActualTape, wst₀, wTape₀, evalTape, evalSym, evalWire_zero hg4, toSym]⟩, ?_, ?_⟩
            · dsimp [BinaryMachine.initial, toActualTape, wst₀, wTape₀]
              rw [hpw]; dsimp only [List.head?_cons, Option.getD_some]
              cases his_raw : (initSyms : List WireSym) with
              | nil => rw [his_raw] at hinit_len; simp at hinit_len
              | cons s0 ss =>
                  rw [his_raw] at his
                  simp only [List.map_cons] at his
                  exact (List.cons.inj his).1.symm
            · dsimp [BinaryMachine.initial, toActualTape, wst₀, wTape₀]
              rw [hpw]; dsimp only [List.tail_cons]
              cases his_raw : (initSyms : List WireSym) with
              | nil => rw [his_raw] at hinit_len; simp at hinit_len
              | cons s0 ss =>
                  rw [his_raw] at his
                  simp only [List.map_cons] at his
                  dsimp [evalTape]
                  simp only [List.tail_cons, List.map_map, ← List.map_map (g := toSym) (f := evalSym A z r4.1),
                    (List.cons.inj his).2]
                  exact ⟨tl, 0, W - L₀ + (T + 2), by simp, rfl⟩
        · intro i hlo hiM
          constructor
          · simp [wst₀, wTape₀, evalTape, List.getD_eq_getElem?_getD, hiM, evalSym, evalWire_zero hg4, toSym]
          · dsimp [wst₀, wTape₀, evalTape]
            have hi1 : i + 1 < initSyms.length := by rw [hinit_len]; omega
            have htail_get : ∀ (xs : List WireSym) (h : i + 1 < xs.length),
                (xs.tail.map (evalSym A z r4.1)).getD i blankSym2 = evalSym A z r4.1 (xs[i + 1]'h) := by
              rintro (_ | ⟨s0, ss⟩) h
              · simp at h
              · have hss : i < ss.length := by simp at h; omega
                simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hss]
            rw [htail_get initSyms hi1]
            have hge : ((pre.map fun b : Bool => ((1 : Nat), if b then (1 : Nat) else 0)) ++
                (List.range W).map (fun j => (r2.2.getD j 0, r1.2.getD j 0))).length ≤ i + 1 := by
              simp [M] at hlo ⊢; omega
            have hget_rep : initSyms[i + 1] = (0, 0) := by
              dsimp only [initSyms]
              rw [List.getElem_append_right hge]
              simp
            rw [hget_rep]
            simp [evalSym, evalWire_zero hg4, toSym]
      have hwt0 : tapePresWeight (evalTape A z r4.1 wst₀.2.2) = 0 := by
        have hcp : ∀ n, countPres (List.replicate n blankSym2) = 0 := by
          intro n; induction n with
          | zero => rfl
          | succ n ih =>
              rw [List.replicate_succ]
              change 0 + countPres (List.replicate n blankSym2) = 0
              rw [Nat.zero_add, ih]
        have hrep : List.map (evalSym A z r4.1) (List.replicate M (0, 0)) = List.replicate M blankSym2 := by
          simp [evalSym, evalWire_zero hg4, blankSym2]
        simp [wst₀, qTape₀, evalTape, tapePresWeight, hrep, hcp, evalSym, evalWire_zero hg4]
      obtain ⟨hq_T, hst_T, hw_T, hq_inv_T, _, hprev_T⟩ :=
        hsem5 A z (initial (pairWord x w)) rfl hst0_ev hw_inv0 hq_inv0 hwt0
      intro t ht
      rcases Nat.lt_or_eq_of_le ht with hlt | rfl
      · have hlt' : t < r5.2.2.length := hlen5 ▸ hlt
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt',
          List.getElem?_eq_getElem hlt', Option.getD_some,
          evalWire_mono he6 (hlt5 _ (List.getElem_mem hlt'))]
        have hp := hprev_T t hlt
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt', Option.getD_some] at hp
        exact hp.trans rfl
      · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (hlen5 ▸ Nat.le_refl _),
          hlen5, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some,
          hv6 A z (run p A T (initial (pairWord x w))).1 hq_T hst_T]
        exact (simAcceptNow_eq_output p hw_T.2.2.2.1.2.1 hq_inv_T.2.2.2.1.2.1).trans rfl
    simp only [Bool.and_eq_true, List.all_map, List.all_eq_true, List.mem_range,
      List.any_map, List.any_eq_true, Function.comp_apply, id_eq]
    have hsel_eval (L L₀ : Nat) (hLW : L ≤ W) (hL0 : L₀ ≤ W)
        (hact_z : ∀ i < W, OracleCircuit.lookup z (W + i) = decide (i < L₀)) :
        (if W = 0 then true
         else if L = 0 then !evalWire A z r6.1 (r2.2.getD 0 0)
         else if L < W then evalWire A z r6.1 (r2.2.getD (L - 1) 0) && !evalWire A z r6.1 (r2.2.getD L 0)
         else evalWire A z r6.1 (r2.2.getD (W - 1) 0)) = decide (L = L₀) := by
      by_cases hW : W = 0
      · simpa [hW] using selVal_eq_decide W L L₀ hLW hL0
      · simp only [hW, ↓reduceIte]
        by_cases h0 : L = 0
        · simp only [h0, ↓reduceIte]
          rw [hr2_val6 0 (by omega), hact_z 0 (by omega), ← h0]
          simpa [hW, h0] using selVal_eq_decide W L L₀ hLW hL0
        · simp only [h0, ↓reduceIte]
          by_cases hlt : L < W
          · simp only [hlt, ↓reduceIte]
            rw [hr2_val6 (L - 1) (by omega), hr2_val6 L hlt,
              hact_z (L - 1) (by omega), hact_z L hlt]
            simpa [hW, h0, hlt] using selVal_eq_decide W L L₀ hLW hL0
          · simp only [hlt, ↓reduceIte]
            rw [hr2_val6 (W - 1) (by omega), hact_z (W - 1) (by omega)]
            simpa [hW, h0, hlt] using selVal_eq_decide W L L₀ hLW hL0
    constructor
    · rintro ⟨hmono, L, hLW_lt, hsel, hacc_t⟩
      set actVals := (List.range W).map fun i => OracleCircuit.lookup z (W + i)
      have hact_mono : ∀ i < actVals.length - 1, !(actVals.getD (i + 1) false && !actVals.getD i false) = true := by
        intro i hi
        have hiW : i < W - 1 := by simpa [actVals] using hi
        have hi1 : i + 1 < W := by omega
        have hi0 : i < W := by omega
        simpa [actVals, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_range hi1, List.getElem?_range hi0] using hmono i hiW
      obtain ⟨hL0_le_len, hact_char⟩ := mono_act_characterization actVals hact_mono
      set L₀ := (actVals.filter (· == true)).length
      have hL0_le : L₀ ≤ W := by simpa [actVals] using hL0_le_len
      have hact_z : ∀ i < W, OracleCircuit.lookup z (W + i) = decide (i < L₀) := by
        intro i hi
        have hc := hact_char i (by simpa [actVals] using hi)
        simpa [actVals, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi] using hc
      rw [hsel_eval L L₀ (by omega) hL0_le hact_z, decide_eq_true_eq] at hsel
      subst hsel
      set w := z.take L₀
      have hw_len : w.length = L₀ := by simp [w, hz_len]; omega
      have htL0 : c_V * (P + L₀ + 1) ^ k_V ≤ T :=
        Nat.mul_le_mul_left c_V (Nat.pow_le_pow_left (by omega) k_V)
      have hev := hsim_run w (hw_len ▸ hL0_le) (by simp [w, hw_len]) (hw_len ▸ hact_z)
        (c_V * (P + L₀ + 1) ^ k_V) htL0
      rw [hev, decide_eq_true_eq] at hacc_t
      have hpw_len : (pairWord x w).length + 1 = P + L₀ + 1 := by
        rw [pairWord_length, hw_len, hP_eq]; omega
      exact ⟨w, hw_len ▸ hL0_le, by simp [w, hw_len], hw_len ▸ hact_z, hpw_len ▸ hacc_t⟩
    · rintro ⟨w, hw_le, hzw, hact_z, heval_true⟩
      set L₀ := w.length
      refine ⟨?_, L₀, by omega, ?_, ?_⟩
      · intro i hi
        rw [hact_z (i + 1) (by omega), hact_z i (by omega)]
        by_cases h1 : i + 1 < L₀
        · have h0 : i < L₀ := by omega
          simp [h1, h0]
        · simp [h1]
      · rw [hsel_eval L₀ L₀ hw_le hw_le hact_z]; exact decide_eq_true rfl
      · have htL0 : c_V * (P + L₀ + 1) ^ k_V ≤ T :=
          Nat.mul_le_mul_left c_V (Nat.pow_le_pow_left (by omega) k_V)
        rw [hsim_run w hw_le hzw hact_z (c_V * (P + L₀ + 1) ^ k_V) htL0]
        have hpw_len : (pairWord x w).length + 1 = P + L₀ + 1 := by
          rw [pairWord_length, hP_eq]; omega
        rw [← hpw_len]
        exact decide_eq_true heval_true

theorem compileOracleVerifier_wellFormed (e_V c_V k_V c_w k_w : Nat) (x : Word) :
    (compileOracleVerifier e_V c_V k_V c_w k_w x).WellFormed := by
  obtain ⟨hvc, hg, hout, _, _⟩ := compileVerifierTuple_spec e_V c_V k_V c_w k_w x
  unfold compileOracleVerifier Circuit.WellFormed
  dsimp only
  refine ⟨by simp [hout], fun i => ?_⟩
  rw [hvc]
  exact hg.2.1 i.val i.isLt

theorem compileOracleVerifier_sat_iff (e_V c_V k_V c_w k_w : Nat) (A : Word → Bool) (x : Word) :
    OracleCircuit.Sat A (OracleCircuit.encode (compileOracleVerifier e_V c_V k_V c_w k_w x)) ↔
      ∃ w : Word, w.length ≤ c_w * (x.length + 1) ^ k_w ∧
        evalCode e_V A (pairWord x w) (c_V * ((pairWord x w).length + 1) ^ k_V) = some true := by
  have hwf := compileOracleVerifier_wellFormed e_V c_V k_V c_w k_w x
  obtain ⟨hvc, _, _, _, hsem⟩ := compileVerifierTuple_spec e_V c_V k_V c_w k_w x
  unfold OracleCircuit.Sat OracleCircuit.Satisfiable
  rw [OracleCircuit.parse_encode _ hwf]
  simp only [Option.some.injEq, exists_eq_left']
  set W := c_w * (x.length + 1) ^ k_w
  constructor
  · rintro ⟨z, hz, hev⟩
    have hz' : z.length = 2 * W := by simpa [compileOracleVerifier, hvc, W] using hz
    have hev' : evalWire A z (compileVerifierTuple (decodeProgram e_V).length
        ((List.range (((decodeProgram e_V).length + 1) * 9)).map (isAcceptCell (decodeProgram e_V)))
        ((List.range ((decodeProgram e_V).length + 1)).map fun target =>
          (List.range (((decodeProgram e_V).length + 1) * 9)).map fun idx =>
            cellLeadsToState (decodeProgram e_V) (idx / 9) ((idx % 9) / 3) (idx % 3) target)
        ((List.range 10).map fun opIdx =>
          (List.range (((decodeProgram e_V).length + 1) * 9)).map fun idx =>
            cellHasOp (decodeProgram e_V) (idx / 9) ((idx % 9) / 3) (idx % 3) (opIdx + 1))
        c_V k_V c_w k_w x).2.1
        (compileVerifierTuple (decodeProgram e_V).length
        ((List.range (((decodeProgram e_V).length + 1) * 9)).map (isAcceptCell (decodeProgram e_V)))
        ((List.range ((decodeProgram e_V).length + 1)).map fun target =>
          (List.range (((decodeProgram e_V).length + 1) * 9)).map fun idx =>
            cellLeadsToState (decodeProgram e_V) (idx / 9) ((idx % 9) / 3) (idx % 3) target)
        ((List.range 10).map fun opIdx =>
          (List.range (((decodeProgram e_V).length + 1) * 9)).map fun idx =>
            cellHasOp (decodeProgram e_V) (idx / 9) ((idx % 9) / 3) (idx % 3) (opIdx + 1))
        c_V k_V c_w k_w x).2.2 = true := hev
    obtain ⟨w, hw_le, _, _, heval_true⟩ := (hsem A z hz').mp hev'
    exact ⟨w, hw_le, heval_true⟩
  · rintro ⟨w, hw_le, heval_true⟩
    set L₀ := w.length
    let z : Word :=
      w ++ List.replicate (W - L₀) false ++
      List.replicate L₀ true ++ List.replicate (W - L₀) false
    have hz_len : z.length = 2 * W := by simp [z, L₀]; omega
    have hzw : z.take L₀ = w := by
      dsimp [z]
      rw [List.append_assoc, List.append_assoc, List.take_append_of_le_length (Nat.le_refl _), List.take_length]
    have hact_z : ∀ i < W, OracleCircuit.lookup z (W + i) = decide (i < L₀) := by
      intro i hi
      have hleft_len : (w ++ List.replicate (W - L₀) false).length = W := by simp [L₀]; omega
      let mid := List.replicate L₀ true ++ List.replicate (W - L₀) false
      have hget : z[W + i]? = mid[i]? := by
        dsimp [z, mid]
        rw [List.append_assoc (w ++ List.replicate (W - L₀) false),
          List.getElem?_append_right (by omega), hleft_len, Nat.add_sub_cancel_left]
      unfold OracleCircuit.lookup
      rw [hget]
      dsimp [mid]
      by_cases hiL : i < L₀
      · rw [List.getElem?_append_left (by simpa using hiL)]; simp [hiL]
      · rw [List.getElem?_append_right (by simp; omega)]
        have hi2 : i - L₀ < W - L₀ := by omega
        simp [hiL, hi2]
    refine ⟨z, by rw [compileOracleVerifier]; dsimp only; rw [hvc]; exact hz_len, ?_⟩
    exact (hsem A z hz_len).mpr ⟨w, hw_le, hzw, hact_z, heval_true⟩

/-! ### Section 3.5: Polynomial Size Bound, `Primrec`, and `InNPA → PolyCircuitReduces` -/

private theorem poly_const (c : Nat) : ∀ n, c ≤ c * (n + 1) ^ 0 := fun _ => by simp

private theorem poly_add {f g : Nat → Nat} {c₁ k₁ c₂ k₂ : Nat}
    (hf : ∀ n, f n ≤ c₁ * (n + 1) ^ k₁) (hg : ∀ n, g n ≤ c₂ * (n + 1) ^ k₂) :
    ∀ n, f n + g n ≤ (c₁ + c₂) * (n + 1) ^ (k₁ + k₂) := fun n => by
  have h1 : (n + 1) ^ k₁ ≤ (n + 1) ^ (k₁ + k₂) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : (n + 1) ^ k₂ ≤ (n + 1) ^ (k₁ + k₂) := Nat.pow_le_pow_right (by omega) (by omega)
  calc f n + g n ≤ c₁ * (n + 1) ^ k₁ + c₂ * (n + 1) ^ k₂ := Nat.add_le_add (hf n) (hg n)
    _ ≤ c₁ * (n + 1) ^ (k₁ + k₂) + c₂ * (n + 1) ^ (k₁ + k₂) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h2)
    _ = (c₁ + c₂) * (n + 1) ^ (k₁ + k₂) := (Nat.add_mul _ _ _).symm

private theorem poly_mul {f g : Nat → Nat} {c₁ k₁ c₂ k₂ : Nat}
    (hf : ∀ n, f n ≤ c₁ * (n + 1) ^ k₁) (hg : ∀ n, g n ≤ c₂ * (n + 1) ^ k₂) :
    ∀ n, f n * g n ≤ (c₁ * c₂) * (n + 1) ^ (k₁ + k₂) := fun n => by
  calc f n * g n ≤ (c₁ * (n + 1) ^ k₁) * (c₂ * (n + 1) ^ k₂) := Nat.mul_le_mul (hf n) (hg n)
    _ = (c₁ * c₂) * ((n + 1) ^ k₁ * (n + 1) ^ k₂) := by ring
    _ = (c₁ * c₂) * (n + 1) ^ (k₁ + k₂) := by rw [← Nat.pow_add]

private theorem poly_pow {f : Nat → Nat} {c k d : Nat}
    (hf : ∀ n, f n ≤ c * (n + 1) ^ k) :
    ∀ n, (f n) ^ d ≤ (c ^ d) * (n + 1) ^ (k * d) := fun n => by
  calc (f n) ^ d ≤ (c * (n + 1) ^ k) ^ d := Nat.pow_le_pow_left (hf n) d
    _ = c ^ d * ((n + 1) ^ k) ^ d := Nat.mul_pow _ _ _
    _ = c ^ d * (n + 1) ^ (k * d) := by rw [← Nat.pow_mul]

/-- Explicit polynomial size bound on `OracleCircuit.encode (compileOracleVerifier ...)`. -/
theorem compileOracleVerifier_size_bound (e_V c_V k_V c_w k_w : Nat) :
    ∃ C K : Nat, ∀ x : Word,
      (OracleCircuit.encode (compileOracleVerifier e_V c_V k_V c_w k_w x)).length ≤
        C * (x.length + 1) ^ K := by
  let Q := (decodeProgram e_V).length
  let fW (n : Nat) := c_w * (n + 1) ^ k_w
  let fP (n : Nat) := 2 * n + 1
  let fPW1 (n : Nat) := fP n + fW n + 1
  let fT (n : Nat) := c_V * (fPW1 n) ^ k_V
  let fM (n : Nat) := fP n + fW n + fT n + 1
  let fStep (n : Nat) := tableauStepCost Q (fM n) (fT n)
  let fG (n : Nat) := 13 * fW n + fT n * fStep n + (126 * (Q + 1) + 25)
  let fEnc (n : Nat) :=
    (2 * fW n + 1) + (fG n + 1) + (fG n + 1) +
    fG n * (2 * fW n + (fT n + 2) * (fG n + 1) + 4)
  have hW : ∀ n, fW n ≤ c_w * (n + 1) ^ k_w := fun _ => Nat.le_refl _
  have hP : ∀ n, fP n ≤ 2 * (n + 1) ^ 1 := fun n => by simp [fP]
  have hPW1 := poly_add (poly_add hP hW) (poly_const 1)
  have hT := poly_mul (poly_const c_V) (poly_pow (d := k_V) hPW1)
  have hM := poly_add (poly_add (poly_add hP hW) hT) (poly_const 1)
  have hStep_le := poly_add
    (poly_add
      (poly_add
        (poly_const (60 * (Q + 1) ^ 2 + 626 * (Q + 1)))
        (poly_mul (poly_const 280) hM))
      (poly_mul (poly_add hT (poly_const 9)) hT))
    (poly_const 212)
  have hG := poly_add
    (poly_add (poly_mul (poly_const 13) hW) (poly_mul hT hStep_le))
    (poly_const (126 * (Q + 1) + 25))
  have h2W := poly_mul (poly_const 2) hW
  have hG1 := poly_add hG (poly_const 1)
  have hEnc := poly_add
    (poly_add (poly_add (poly_add h2W (poly_const 1)) hG1) hG1)
    (poly_mul hG
      (poly_add
        (poly_add h2W (poly_mul (poly_add hT (poly_const 2)) hG1))
        (poly_const 4)))
  refine ⟨_, _, fun x => le_trans ?_ (hEnc x.length)⟩
  obtain ⟨hvc, hg, hout, hglen, _⟩ := compileVerifierTuple_spec e_V c_V k_V c_w k_w x
  have hP_eq : (OracleCircuit.unary x.length ++ x).length = fP x.length := by simp [fP]; omega
  have hG_le : (compileOracleVerifier e_V c_V k_V c_w k_w x).gates.length ≤ fG x.length := by
    rw [compileOracleVerifier]; dsimp only
    rw [List.length_map]
    simpa only [fG, fStep, fM, fT, fPW1, fW, Q, hP_eq, Nat.add_assoc] using hglen
  have hout_le : (compileOracleVerifier e_V c_V k_V c_w k_w x).output ≤ fG x.length := by
    have hlt : (compileOracleVerifier e_V c_V k_V c_w k_w x).output <
        (compileOracleVerifier e_V c_V k_V c_w k_w x).gates.length := by
      rw [compileOracleVerifier]; dsimp only; rw [List.length_map]; exact hout
    omega
  have hvc_eq : (compileOracleVerifier e_V c_V k_V c_w k_w x).varCount = 2 * fW x.length := by
    rw [compileOracleVerifier]; dsimp only; exact hvc
  have henc_gates : (encodeGates (compileOracleVerifier e_V c_V k_V c_w k_w x).gates).length ≤
      fG x.length * (2 * fW x.length + (fT x.length + 2) * (fG x.length + 1) + 4) := by
    let rawGs := (compileVerifierTuple (decodeProgram e_V).length
      ((List.range (((decodeProgram e_V).length + 1) * 9)).map (isAcceptCell (decodeProgram e_V)))
      ((List.range ((decodeProgram e_V).length + 1)).map fun target =>
        (List.range (((decodeProgram e_V).length + 1) * 9)).map fun idx =>
          cellLeadsToState (decodeProgram e_V) (idx / 9) ((idx % 9) / 3) (idx % 3) target)
      ((List.range 10).map fun opIdx =>
        (List.range (((decodeProgram e_V).length + 1) * 9)).map fun idx =>
          cellHasOp (decodeProgram e_V) (idx / 9) ((idx % 9) / 3) (idx % 3) (opIdx + 1))
      c_V k_V c_w k_w x).2.1
    have hG_raw : rawGs.length ≤ fG x.length := by simpa [compileOracleVerifier, rawGs] using hG_le
    have hg' : GoodBuilder (2 * fW x.length) (fT x.length) rawGs := by
      simpa only [fT, fPW1, fW, hP_eq] using hg
    change (encodeGates (rawGs.map toGate)).length ≤ _
    refine le_trans (encodeGates_goodBuilder_le hg') (Nat.mul_le_mul hG_raw ?_)
    have hm : (fT x.length + 2) * (rawGs.length + 1) ≤ (fT x.length + 2) * (fG x.length + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  dsimp only [OracleCircuit.encode, fEnc]
  rw [List.length_append, List.length_append, List.length_append,
    unary_length, unary_length, unary_length, hvc_eq]
  exact Nat.add_le_add
    (Nat.add_le_add
      (Nat.add_le_add (Nat.le_refl _) (Nat.add_le_add_right hG_le 1))
      (Nat.add_le_add_right hout_le 1))
    henc_gates

end SpecIrred

private theorem map_range_const {β : Type*} (m : Nat) (b : β) :
    (List.range m).map (fun _ => b) = List.replicate m b := by
  apply List.ext_getElem (by simp)
  intro i _ _; simp

private theorem list_replicate_primrec {α β : Type*} [Primcodable α] [Primcodable β]
    {n : α → Nat} {v : α → β} (hn : Primrec n) (hv : Primrec v) :
    Primrec (fun a => List.replicate (n a) (v a)) :=
  (Primrec.list_map (Primrec.list_range.comp hn) (hv.comp Primrec.fst).to₂).of_eq
    fun a => map_range_const (n a) (v a)

private theorem snoc_primrec {α β : Type*} [Primcodable α] [Primcodable β]
    {xs : α → List β} {y : α → β} (hxs : Primrec xs) (hy : Primrec y) :
    Primrec (fun a => xs a ++ [y a]) :=
  Primrec.list_append.comp hxs (Primrec.list_cons.comp hy (Primrec.const []))

private theorem mkGateT_primrec :
    Primrec (fun t : (Nat × Nat) × (Nat × List Nat) => ((t.1.1, t.1.2, t.2.1, t.2.2) : GateT)) :=
  (Primrec.fst.comp Primrec.fst).pair
    ((Primrec.snd.comp Primrec.fst).pair
      ((Primrec.fst.comp Primrec.snd).pair (Primrec.snd.comp Primrec.snd)))

private theorem clampIdx_primrec : Primrec₂ clampIdx :=
  Primrec.ite (Primrec.nat_lt.comp Primrec.snd Primrec.fst) Primrec.snd (Primrec.const 0)

private theorem emitInput_primrec :
    Primrec (fun p : Nat × (List GateT × Nat) => emitInput p.1 p.2.1 p.2.2) := by
  have hgs : Primrec (fun p : Nat × (List GateT × Nat) => p.2.1) := Primrec.fst.comp Primrec.snd
  have hi : Primrec (fun p : Nat × (List GateT × Nat) => p.2.2) := Primrec.snd.comp Primrec.snd
  have hlen := Primrec.list_length.comp hgs
  exact Primrec.ite (Primrec.nat_lt.comp hi Primrec.fst)
    ((snoc_primrec hgs (mkGateT_primrec.comp (((Primrec.const 2).pair hi).pair (Primrec.const (0, ([] : List Nat)))))).pair hlen)
    ((snoc_primrec hgs (Primrec.const ((0 : Nat), (0 : Nat), (0 : Nat), ([] : List Nat)))).pair hlen)

private theorem emitNot_primrec : Primrec₂ emitNot := by
  have hlen : Primrec (fun p : List GateT × Nat => p.1.length) := Primrec.list_length.comp Primrec.fst
  have hcl := clampIdx_primrec.comp hlen Primrec.snd
  exact (snoc_primrec Primrec.fst
    (mkGateT_primrec.comp (((Primrec.const 3).pair hcl).pair (Primrec.const (0, ([] : List Nat)))))).pair hlen

private theorem emitAnd_primrec :
    Primrec (fun p : List GateT × (Nat × Nat) => emitAnd p.1 p.2.1 p.2.2) := by
  have hlen : Primrec (fun p : List GateT × (Nat × Nat) => p.1.length) := Primrec.list_length.comp Primrec.fst
  have hcl1 := clampIdx_primrec.comp hlen (Primrec.fst.comp Primrec.snd)
  have hcl2 := clampIdx_primrec.comp hlen (Primrec.snd.comp Primrec.snd)
  exact (snoc_primrec Primrec.fst
    (mkGateT_primrec.comp (((Primrec.const 4).pair hcl1).pair (hcl2.pair (Primrec.const ([] : List Nat)))))).pair hlen

section PrimrecIrred
attribute [local irreducible] clampIdx emitInput emitNot emitAnd

private theorem emitOr_primrec :
    Primrec (fun p : List GateT × (Nat × Nat) => emitOr p.1 p.2.1 p.2.2) := by
  have r1 : Primrec (fun p : List GateT × (Nat × Nat) => emitNot p.1 p.2.1) :=
    emitNot_primrec.comp Primrec.fst (Primrec.fst.comp Primrec.snd)
  have r2 := emitNot_primrec.comp (Primrec.fst.comp r1) (Primrec.snd.comp Primrec.snd)
  have r3 := emitAnd_primrec.comp ((Primrec.fst.comp r2).pair ((Primrec.snd.comp r1).pair (Primrec.snd.comp r2)))
  exact emitNot_primrec.comp (Primrec.fst.comp r3) (Primrec.snd.comp r3)

attribute [local irreducible] emitOr

private theorem emitMux_primrec :
    Primrec (fun p : List GateT × (Nat × (Nat × Nat)) => emitMux p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  dsimp only [emitMux]
  let Dom := List GateT × (Nat × (Nat × Nat))
  have hc : Primrec (fun p : Dom => p.2.1) := Primrec.fst.comp Primrec.snd
  have hwt : Primrec (fun p : Dom => p.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hwf : Primrec (fun p : Dom => p.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have r1 := emitAnd_primrec.comp (Primrec.fst.pair (hc.pair hwt))
  have r2 := emitNot_primrec.comp (Primrec.fst.comp r1) hc
  have r3 := emitAnd_primrec.comp ((Primrec.fst.comp r2).pair ((Primrec.snd.comp r2).pair hwf))
  exact emitOr_primrec.comp ((Primrec.fst.comp r3).pair ((Primrec.snd.comp r1).pair (Primrec.snd.comp r3)))

attribute [local irreducible] emitMux

private theorem emitOracle_primrec : Primrec₂ emitOracle := by
  have hlen : Primrec (fun p : List GateT × List Nat => p.1.length) := Primrec.list_length.comp Primrec.fst
  have hmap := Primrec.list_map Primrec.snd
    (clampIdx_primrec.comp (hlen.comp Primrec.fst) Primrec.snd).to₂
  exact (snoc_primrec Primrec.fst
    (mkGateT_primrec.comp ((Primrec.const (5, 0)).pair ((Primrec.const 0).pair hmap)))).pair hlen

private theorem emitAll_primrec : Primrec₂ emitAll :=
  Primrec.list_foldl Primrec.snd (Primrec.fst.pair (Primrec.const 1)) <| Primrec.to₂ <|
    emitAnd_primrec.comp
      ((Primrec.fst.comp (Primrec.fst.comp Primrec.snd)).pair
        ((Primrec.snd.comp (Primrec.fst.comp Primrec.snd)).pair (Primrec.snd.comp Primrec.snd)))

private theorem emitAny_primrec : Primrec₂ emitAny :=
  Primrec.list_foldl Primrec.snd (Primrec.fst.pair (Primrec.const 0)) <| Primrec.to₂ <|
    emitOr_primrec.comp
      ((Primrec.fst.comp (Primrec.fst.comp Primrec.snd)).pair
        ((Primrec.snd.comp (Primrec.fst.comp Primrec.snd)).pair (Primrec.snd.comp Primrec.snd)))

attribute [local irreducible] emitOracle emitAll emitAny

private theorem emitList_primrec {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
    {gs : α → List GateT} {xs : α → List β} {step : α → List GateT → β → List GateT × γ}
    (hgs : Primrec gs) (hxs : Primrec xs)
    (hstep : Primrec (fun p : α × (List GateT × β) => step p.1 p.2.1 p.2.2)) :
    Primrec (fun a => emitList (gs a) (xs a) (step a)) :=
  (Primrec.list_foldl hxs (hgs.pair (Primrec.const [])) <| Primrec.to₂ <| by
    have r : Primrec (fun q : α × ((List GateT × List γ) × β) => step q.1 q.2.1.1 q.2.2) :=
      hstep.comp
        (Primrec.fst.pair
          ((Primrec.fst.comp (Primrec.fst.comp Primrec.snd)).pair (Primrec.snd.comp Primrec.snd)))
    exact (Primrec.fst.comp r).pair
      (snoc_primrec (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp r))).of_eq
    fun _ => rfl

private theorem emitSymMux_primrec :
    Primrec (fun p : List GateT × (Nat × (WireSym × WireSym)) => emitSymMux p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let Dom := List GateT × (Nat × (WireSym × WireSym))
  have hc : Primrec (fun p : Dom => p.2.1) := Primrec.fst.comp Primrec.snd
  have hwt : Primrec (fun p : Dom => p.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hwf : Primrec (fun p : Dom => p.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have r1 := emitMux_primrec.comp (Primrec.fst.pair (hc.pair ((Primrec.fst.comp hwt).pair (Primrec.fst.comp hwf))))
  have r2 := emitMux_primrec.comp ((Primrec.fst.comp r1).pair (hc.pair ((Primrec.snd.comp hwt).pair (Primrec.snd.comp hwf))))
  exact (Primrec.fst.comp r2).pair ((Primrec.snd.comp r1).pair (Primrec.snd.comp r2))

attribute [local irreducible] emitSymMux

private theorem emitSymListMux_primrec :
    Primrec (fun p : List GateT × (Nat × (List WireSym × List WireSym)) =>
      emitSymListMux p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let Dom := List GateT × (Nat × (List WireSym × List WireSym))
  have hts : Primrec (fun p : Dom => p.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hfs : Primrec (fun p : Dom => p.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  refine emitList_primrec
    (step := fun (p : Dom) (g : List GateT) (i : Nat) =>
      emitSymMux g p.2.1 (p.2.2.1.getD i (0, 0)) (p.2.2.2.getD i (0, 0)))
    Primrec.fst (Primrec.list_range.comp (Primrec.list_length.comp hts)) ?_
  let SDom := Dom × (List GateT × Nat)
  have hfst : Primrec (fun q : SDom => q.1) := Primrec.fst
  have hc : Primrec (fun q : SDom => q.1.2.1) := Primrec.fst.comp (Primrec.snd.comp hfst)
  have hti := (Primrec.list_getD ((0 : Nat), (0 : Nat))).comp (hts.comp hfst) (Primrec.snd.comp Primrec.snd)
  have hfi := (Primrec.list_getD ((0 : Nat), (0 : Nat))).comp (hfs.comp hfst) (Primrec.snd.comp Primrec.snd)
  exact (emitSymMux_primrec.comp ((Primrec.fst.comp Primrec.snd).pair (hc.pair (hti.pair hfi)))).of_eq fun _ => rfl

attribute [local irreducible] emitSymListMux

private theorem emitTapeMux_primrec :
    Primrec (fun p : List GateT × (Nat × (WireTape × WireTape)) =>
      emitTapeMux p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let Dom := List GateT × (Nat × (WireTape × WireTape))
  have hc : Primrec (fun p : Dom => p.2.1) := Primrec.fst.comp Primrec.snd
  have hwt : Primrec (fun p : Dom => p.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hwf : Primrec (fun p : Dom => p.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  let s1 (p : Dom) := emitSymListMux p.1 p.2.1 p.2.2.1.1 p.2.2.2.1
  have hr1 : Primrec s1 := (emitSymListMux_primrec.comp
    (Primrec.fst.pair (hc.pair ((Primrec.fst.comp hwt).pair (Primrec.fst.comp hwf))))).of_eq fun _ => rfl
  let s2 (p : Dom) := emitSymMux (s1 p).1 p.2.1 p.2.2.1.2.1 p.2.2.2.2.1
  have hr2 : Primrec s2 := (emitSymMux_primrec.comp ((Primrec.fst.comp hr1).pair (hc.pair
    ((Primrec.fst.comp (Primrec.snd.comp hwt)).pair (Primrec.fst.comp (Primrec.snd.comp hwf)))))).of_eq fun _ => rfl
  let s3 (p : Dom) := emitSymListMux (s2 p).1 p.2.1 p.2.2.1.2.2 p.2.2.2.2.2
  have hr3 : Primrec s3 := (emitSymListMux_primrec.comp ((Primrec.fst.comp hr2).pair (hc.pair
    ((Primrec.snd.comp (Primrec.snd.comp hwt)).pair (Primrec.snd.comp (Primrec.snd.comp hwf)))))).of_eq fun _ => rfl
  exact ((Primrec.fst.comp hr3).pair ((Primrec.snd.comp hr1).pair ((Primrec.snd.comp hr2).pair (Primrec.snd.comp hr3)))).of_eq
    fun _ => rfl

private theorem wireTapeLeft_primrec : Primrec wireTapeLeft := by
  have hl : Primrec (fun t : WireTape => t.1.tail ++ [(0, 0)]) :=
    snoc_primrec (Primrec.list_tail.comp Primrec.fst) (Primrec.const ((0 : Nat), (0 : Nat)))
  have hh : Primrec (fun t : WireTape => t.1.head?.getD (0, 0)) :=
    Primrec.option_getD.comp (Primrec.list_head?.comp Primrec.fst) (Primrec.const ((0 : Nat), (0 : Nat)))
  have hr2 : Primrec (fun t : WireTape => t.2.2) := Primrec.snd.comp Primrec.snd
  have hr := Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
    (Primrec.list_take.comp (Primrec.nat_sub.comp (Primrec.list_length.comp hr2) (Primrec.const 1)) hr2)
  exact hl.pair (hh.pair hr)

private theorem wireTapeRight_primrec : Primrec wireTapeRight := by
  have hr2 : Primrec (fun t : WireTape => t.2.2) := Primrec.snd.comp Primrec.snd
  have hl : Primrec (fun t : WireTape => t.2.1 :: t.1.take (t.1.length - 1)) :=
    Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.list_take.comp (Primrec.nat_sub.comp (Primrec.list_length.comp Primrec.fst) (Primrec.const 1)) Primrec.fst)
  have hh := Primrec.option_getD.comp (Primrec.list_head?.comp hr2) (Primrec.const ((0 : Nat), (0 : Nat)))
  have hr := snoc_primrec (Primrec.list_tail.comp hr2) (Primrec.const ((0 : Nat), (0 : Nat)))
  exact hl.pair (hh.pair hr)

private theorem wireTapeWrite_primrec (ws : WireSym) : Primrec (wireTapeWrite ws) :=
  Primrec.fst.pair ((Primrec.const ws).pair (Primrec.snd.comp Primrec.snd))

attribute [local irreducible] emitTapeMux

private theorem emitApplyTapeOps_primrec :
    Primrec (fun p : List GateT × (WireTape × (Nat × (Nat × (Nat × (Nat × Nat))))) =>
      emitApplyTapeOps p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2) := by
  let Dom := List GateT × (WireTape × (Nat × (Nat × (Nat × (Nat × Nat)))))
  have hwt : Primrec (fun p : Dom => p.2.1) := Primrec.fst.comp Primrec.snd
  have hops : Primrec (fun p : Dom => p.2.2) := Primrec.snd.comp Primrec.snd
  have hfL := Primrec.fst.comp hops
  have hfR := Primrec.fst.comp (Primrec.snd.comp hops)
  have hfWN := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hops))
  have hfWF := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hops)))
  have hfWT := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hops)))
  let s1 (p : Dom) := emitTapeMux p.1 p.2.2.2.2.2.2 (wireTapeWrite (1, 1) p.2.1) p.2.1
  have hr1 : Primrec s1 :=
    (emitTapeMux_primrec.comp (Primrec.fst.pair (hfWT.pair (((wireTapeWrite_primrec (1, 1)).comp hwt).pair hwt)))).of_eq fun _ => rfl
  let s2 (p : Dom) := emitTapeMux (s1 p).1 p.2.2.2.2.2.1 (wireTapeWrite (1, 0) p.2.1) (s1 p).2
  have hr2 : Primrec s2 :=
    (emitTapeMux_primrec.comp ((Primrec.fst.comp hr1).pair (hfWF.pair (((wireTapeWrite_primrec (1, 0)).comp hwt).pair (Primrec.snd.comp hr1))))).of_eq fun _ => rfl
  let s3 (p : Dom) := emitTapeMux (s2 p).1 p.2.2.2.2.1 (wireTapeWrite (0, 0) p.2.1) (s2 p).2
  have hr3 : Primrec s3 :=
    (emitTapeMux_primrec.comp ((Primrec.fst.comp hr2).pair (hfWN.pair (((wireTapeWrite_primrec (0, 0)).comp hwt).pair (Primrec.snd.comp hr2))))).of_eq fun _ => rfl
  let s4 (p : Dom) := emitTapeMux (s3 p).1 p.2.2.2.1 (wireTapeRight p.2.1) (s3 p).2
  have hr4 : Primrec s4 :=
    (emitTapeMux_primrec.comp ((Primrec.fst.comp hr3).pair (hfR.pair ((wireTapeRight_primrec.comp hwt).pair (Primrec.snd.comp hr3))))).of_eq fun _ => rfl
  exact (emitTapeMux_primrec.comp ((Primrec.fst.comp hr4).pair (hfL.pair ((wireTapeLeft_primrec.comp hwt).pair (Primrec.snd.comp hr4))))).of_eq fun _ => rfl

attribute [local irreducible] wireTapeLeft wireTapeRight wireTapeWrite emitApplyTapeOps

private theorem emitSymCodeMatches_primrec : Primrec₂ emitSymCodeMatches := by
  have ws1 : Primrec (fun p : List GateT × WireSym => p.2.1) := Primrec.fst.comp Primrec.snd
  have ws2 : Primrec (fun p : List GateT × WireSym => p.2.2) := Primrec.snd.comp Primrec.snd
  have r1 := emitNot_primrec.comp Primrec.fst ws1
  have r2 := emitNot_primrec.comp (Primrec.fst.comp r1) ws2
  have r3 := emitAnd_primrec.comp ((Primrec.fst.comp r2).pair (ws1.pair (Primrec.snd.comp r2)))
  have r4 := emitAnd_primrec.comp ((Primrec.fst.comp r3).pair (ws1.pair ws2))
  exact (Primrec.fst.comp r4).pair
    (Primrec.list_cons.comp (Primrec.snd.comp r1)
      (Primrec.list_cons.comp (Primrec.snd.comp r3)
        (Primrec.list_cons.comp (Primrec.snd.comp r4) (Primrec.const []))))

attribute [local irreducible] emitSymCodeMatches

private theorem emitCellGrid_primrec (Q : Nat) :
    Primrec (fun p : List GateT × (List Nat × (List Nat × List Nat)) =>
      emitCellGrid Q p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let Dom := List GateT × (List Nat × (List Nat × List Nat))
  refine emitList_primrec
    (step := fun (p : Dom) (g : List GateT) (idx : Nat) =>
      let r1 := emitAnd g (p.2.1.getD (idx / 9) 0) (p.2.2.1.getD ((idx % 9) / 3) 0)
      emitAnd r1.1 r1.2 (p.2.2.2.getD (idx % 3) 0))
    Primrec.fst (Primrec.const (List.range ((Q + 1) * 9))) ?_
  let SDom := Dom × (List GateT × Nat)
  have hst : Primrec (fun q : SDom => q.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hwc : Primrec (fun q : SDom => q.1.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hqc : Primrec (fun q : SDom => q.1.2.2.2) := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hidx : Primrec (fun q : SDom => q.2.2) := Primrec.snd.comp Primrec.snd
  have u1 := (Primrec.list_getD 0).comp hst (Primrec.nat_div.comp hidx (Primrec.const 9))
  have u2 := (Primrec.list_getD 0).comp hwc (Primrec.nat_div.comp (Primrec.nat_mod.comp hidx (Primrec.const 9)) (Primrec.const 3))
  have u3 := (Primrec.list_getD 0).comp hqc (Primrec.nat_mod.comp hidx (Primrec.const 3))
  have r1 := emitAnd_primrec.comp ((Primrec.fst.comp Primrec.snd).pair (u1.pair u2))
  exact (emitAnd_primrec.comp ((Primrec.fst.comp r1).pair ((Primrec.snd.comp r1).pair u3))).of_eq fun _ => rfl

attribute [local irreducible] emitCellGrid

private theorem emitAcceptFromTable_primrec (Q : Nat) (accTable : List Bool) :
    Primrec (fun p : List GateT × (List Nat × (WireSym × WireSym)) =>
      emitAcceptFromTable Q accTable p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let Dom := List GateT × (List Nat × (WireSym × WireSym))
  have hst : Primrec (fun p : Dom => p.2.1) := Primrec.fst.comp Primrec.snd
  have hwH : Primrec (fun p : Dom => p.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hqH : Primrec (fun p : Dom => p.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have r1 := emitSymCodeMatches_primrec.comp Primrec.fst hwH
  have r2 := emitSymCodeMatches_primrec.comp (Primrec.fst.comp r1) hqH
  let f3 (p : Dom) :=
    let a1 := emitSymCodeMatches p.1 p.2.2.1
    let a2 := emitSymCodeMatches a1.1 p.2.2.2
    emitCellGrid Q a2.1 p.2.1 a1.2 a2.2
  have hr3 : Primrec f3 := ((emitCellGrid_primrec Q).comp
    ((Primrec.fst.comp r2).pair (hst.pair ((Primrec.snd.comp r1).pair (Primrec.snd.comp r2))))).of_eq fun _ => rfl
  have hr4 := emitList_primrec
    (step := fun (p : Dom) (g : List GateT) (idx : Nat) =>
      emitMux g (if accTable.getD idx false then 1 else 0) ((f3 p).2.getD idx 0) 0)
    (Primrec.fst.comp hr3) (Primrec.const (List.range ((Q + 1) * 9))) <| by
    let SDom := Dom × (List GateT × Nat)
    have hidx : Primrec (fun q : SDom => q.2.2) := Primrec.snd.comp Primrec.snd
    have hc : Primrec (fun q : SDom => if accTable.getD q.2.2 false then (1 : Nat) else 0) :=
      Primrec.ite (Primrec.eq.comp ((Primrec.list_getD false).comp (Primrec.const accTable) hidx) (Primrec.const true))
        (Primrec.const 1) (Primrec.const 0)
    have hcell := (Primrec.list_getD 0).comp (Primrec.snd.comp (hr3.comp Primrec.fst)) hidx
    exact (emitMux_primrec.comp
      ((Primrec.fst.comp Primrec.snd).pair (hc.pair (hcell.pair (Primrec.const 0))))).of_eq fun _ => rfl
  have r5 := emitAny_primrec.comp (Primrec.fst.comp hr4) (Primrec.snd.comp hr4)
  have r6 := emitAnd_primrec.comp ((Primrec.fst.comp r5).pair ((Primrec.fst.comp hwH).pair (Primrec.snd.comp hwH)))
  exact (emitAnd_primrec.comp ((Primrec.fst.comp r6).pair ((Primrec.snd.comp r5).pair (Primrec.snd.comp r6)))).of_eq fun _ => rfl

attribute [local irreducible] emitAcceptFromTable

private theorem emitOracleMux_primrec :
    Primrec (fun p : Nat × (List GateT × WireTape) => emitOracleMux p.1 p.2.1 p.2.2) := by
  let Dom := Nat × (List GateT × WireTape)
  have hqt : Primrec (fun p : Dom => p.2.2) := Primrec.snd.comp Primrec.snd
  let fqSeq (p : Dom) := (p.2.2.2.1 :: p.2.2.2.2).take p.1
  have hqSeq : Primrec fqSeq := Primrec.list_take.comp Primrec.fst
    (Primrec.list_cons.comp (Primrec.fst.comp (Primrec.snd.comp hqt)) (Primrec.snd.comp (Primrec.snd.comp hqt)))
  have r1 := emitList_primrec
    (step := fun (p : Dom) (g : List GateT) (m : Nat) =>
      let s1 := emitAll g ((List.range m).map fun j => ((fqSeq p).getD j (0, 0)).1)
      let s2 := emitNot s1.1 ((fqSeq p).getD m (0, 0)).1
      let s3 := emitAnd s2.1 s1.2 s2.2
      let s4 := emitOracle s3.1 ((List.range m).map fun j => ((fqSeq p).getD j (0, 0)).2)
      emitAnd s4.1 s3.2 s4.2)
    (Primrec.fst.comp Primrec.snd) (Primrec.list_range.comp Primrec.fst) <| by
    let SDom := Dom × (List GateT × Nat)
    have hm : Primrec (fun q : SDom => q.2.2) := Primrec.snd.comp Primrec.snd
    have hqs : Primrec (fun q : SDom => fqSeq q.1) := hqSeq.comp Primrec.fst
    have hqs2 : Primrec (fun r : SDom × Nat => fqSeq r.1.1) := hqs.comp Primrec.fst
    have h1_list := Primrec.list_map (Primrec.list_range.comp hm)
      (Primrec.fst.comp ((Primrec.list_getD ((0 : Nat), (0 : Nat))).comp hqs2 Primrec.snd)).to₂
    have h2_list := Primrec.list_map (Primrec.list_range.comp hm)
      (Primrec.snd.comp ((Primrec.list_getD ((0 : Nat), (0 : Nat))).comp hqs2 Primrec.snd)).to₂
    have hm_sym1 := Primrec.fst.comp ((Primrec.list_getD ((0 : Nat), (0 : Nat))).comp hqs hm)
    have s1 := emitAll_primrec.comp (Primrec.fst.comp Primrec.snd) h1_list
    have s2 := emitNot_primrec.comp (Primrec.fst.comp s1) hm_sym1
    have s3 := emitAnd_primrec.comp ((Primrec.fst.comp s2).pair ((Primrec.snd.comp s1).pair (Primrec.snd.comp s2)))
    have s4 := emitOracle_primrec.comp (Primrec.fst.comp s3) h2_list
    exact (emitAnd_primrec.comp ((Primrec.fst.comp s4).pair ((Primrec.snd.comp s3).pair (Primrec.snd.comp s4)))).of_eq fun _ => rfl
  exact (emitAny_primrec.comp (Primrec.fst.comp r1) (Primrec.snd.comp r1)).of_eq fun _ => rfl

attribute [local irreducible] emitOracleMux

private theorem emitTableauStepFromTables_primrec (Q : Nat)
    (leadsTable : List (List Nat)) (opTable : List (List Bool)) :
    Primrec (fun p : Nat × (List GateT × WireState) =>
      emitTableauStepFromTables Q leadsTable opTable p.1 p.2.1 p.2.2) := by
  let Dom := Nat × (List GateT × WireState)
  have hgs : Primrec (fun p : Dom => p.2.1) := Primrec.fst.comp Primrec.snd
  have hwst : Primrec (fun p : Dom => p.2.2) := Primrec.snd.comp Primrec.snd
  have hst := Primrec.fst.comp hwst
  have hwT := Primrec.fst.comp (Primrec.snd.comp hwst)
  have hqT := Primrec.snd.comp (Primrec.snd.comp hwst)
  have r1 := emitSymCodeMatches_primrec.comp hgs (Primrec.fst.comp (Primrec.snd.comp hwT))
  have r2 := emitSymCodeMatches_primrec.comp (Primrec.fst.comp r1) (Primrec.fst.comp (Primrec.snd.comp hqT))
  let f3 (p : Dom) :=
    let a1 := emitSymCodeMatches p.2.1 p.2.2.2.1.2.1
    let a2 := emitSymCodeMatches a1.1 p.2.2.2.2.2.1
    emitCellGrid Q a2.1 p.2.2.1 a1.2 a2.2
  have hr3 : Primrec f3 := ((emitCellGrid_primrec Q).comp
    ((Primrec.fst.comp r2).pair (hst.pair ((Primrec.snd.comp r1).pair (Primrec.snd.comp r2))))).of_eq fun _ => rfl
  let f4 (p : Dom) := emitOracleMux p.1 (f3 p).1 p.2.2.2.2
  have hr4 : Primrec f4 := (emitOracleMux_primrec.comp (Primrec.fst.pair ((Primrec.fst.comp hr3).pair hqT))).of_eq fun _ => rfl
  let f5 (p : Dom) := emitNot (f4 p).1 (f4 p).2
  have hr5 : Primrec f5 := (emitNot_primrec.comp (Primrec.fst.comp hr4) (Primrec.snd.comp hr4)).of_eq fun _ => rfl
  let f6 (p : Dom) := emitList (f5 p).1 (List.range (Q + 1)) fun g target =>
    let rowModes := leadsTable.getD target []
    let rt := emitList g (List.range ((Q + 1) * 9)) fun gC idx =>
      let cellW := (f3 p).2.getD idx 0
      let mode := rowModes.getD idx 0
      if mode = 1 then emitAnd gC cellW 1
      else if mode = 2 then emitAnd gC cellW (f5 p).2
      else if mode = 3 then emitAnd gC cellW (f4 p).2
      else emitAnd gC 0 0
    emitAny rt.1 rt.2
  have hr6 : Primrec f6 := emitList_primrec
    (step := fun (p : Dom) (g : List GateT) (target : Nat) =>
      let rowModes := leadsTable.getD target []
      let rt := emitList g (List.range ((Q + 1) * 9)) fun gC idx =>
        let cellW := (f3 p).2.getD idx 0
        let mode := rowModes.getD idx 0
        if mode = 1 then emitAnd gC cellW 1
        else if mode = 2 then emitAnd gC cellW (f5 p).2
        else if mode = 3 then emitAnd gC cellW (f4 p).2
        else emitAnd gC 0 0
      emitAny rt.1 rt.2)
    (Primrec.fst.comp hr5) (Primrec.const (List.range (Q + 1))) <| by
    let SDom := Dom × (List GateT × Nat)
    have hrt := emitList_primrec
      (step := fun (q : SDom) (gC : List GateT) (idx : Nat) =>
        let cellW := (f3 q.1).2.getD idx 0
        let mode := (leadsTable.getD q.2.2 []).getD idx 0
        if mode = 1 then emitAnd gC cellW 1
        else if mode = 2 then emitAnd gC cellW (f5 q.1).2
        else if mode = 3 then emitAnd gC cellW (f4 q.1).2
        else emitAnd gC 0 0)
      (Primrec.fst.comp Primrec.snd) (Primrec.const (List.range ((Q + 1) * 9))) <| by
      let IDom := SDom × (List GateT × Nat)
      have houter : Primrec (fun u : IDom => u.1.1) := Primrec.fst.comp Primrec.fst
      have htarget : Primrec (fun u : IDom => u.1.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
      have hidx : Primrec (fun u : IDom => u.2.2) := Primrec.snd.comp Primrec.snd
      have hgC : Primrec (fun u : IDom => u.2.1) := Primrec.fst.comp Primrec.snd
      have hcellW := (Primrec.list_getD 0).comp (Primrec.snd.comp (hr3.comp houter)) hidx
      have hmode := (Primrec.list_getD 0).comp
        ((Primrec.list_getD ([] : List Nat)).comp (Primrec.const leadsTable) htarget) hidx
      have hoAns := Primrec.snd.comp (hr4.comp houter)
      have hnoAns := Primrec.snd.comp (hr5.comp houter)
      exact (Primrec.ite (Primrec.eq.comp hmode (Primrec.const 1))
        (emitAnd_primrec.comp (hgC.pair (hcellW.pair (Primrec.const 1))))
        (Primrec.ite (Primrec.eq.comp hmode (Primrec.const 2))
          (emitAnd_primrec.comp (hgC.pair (hcellW.pair hnoAns)))
          (Primrec.ite (Primrec.eq.comp hmode (Primrec.const 3))
            (emitAnd_primrec.comp (hgC.pair (hcellW.pair hoAns)))
            (emitAnd_primrec.comp (hgC.pair (Primrec.const (0, 0))))))).of_eq fun _ => rfl
    exact (emitAny_primrec.comp (Primrec.fst.comp hrt) (Primrec.snd.comp hrt)).of_eq fun _ => rfl
  let f7 (p : Dom) := emitList (f6 p).1 (List.range 10) fun g opIdx =>
    let rowOps := opTable.getD opIdx []
    let rt := emitList g (List.range ((Q + 1) * 9)) fun gC idx =>
      if rowOps.getD idx false then emitAnd gC ((f3 p).2.getD idx 0) 1 else emitAnd gC 0 0
    emitAny rt.1 rt.2
  have hr7 : Primrec f7 := emitList_primrec
    (step := fun (p : Dom) (g : List GateT) (opIdx : Nat) =>
      let rowOps := opTable.getD opIdx []
      let rt := emitList g (List.range ((Q + 1) * 9)) fun gC idx =>
        if rowOps.getD idx false then emitAnd gC ((f3 p).2.getD idx 0) 1 else emitAnd gC 0 0
      emitAny rt.1 rt.2)
    (Primrec.fst.comp hr6) (Primrec.const (List.range 10)) <| by
    let SDom := Dom × (List GateT × Nat)
    have hrt := emitList_primrec
      (step := fun (q : SDom) (gC : List GateT) (idx : Nat) =>
        if (opTable.getD q.2.2 []).getD idx false then emitAnd gC ((f3 q.1).2.getD idx 0) 1 else emitAnd gC 0 0)
      (Primrec.fst.comp Primrec.snd) (Primrec.const (List.range ((Q + 1) * 9))) <| by
      let IDom := SDom × (List GateT × Nat)
      have houter : Primrec (fun u : IDom => u.1.1) := Primrec.fst.comp Primrec.fst
      have hopIdx : Primrec (fun u : IDom => u.1.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
      have hidx : Primrec (fun u : IDom => u.2.2) := Primrec.snd.comp Primrec.snd
      have hgC : Primrec (fun u : IDom => u.2.1) := Primrec.fst.comp Primrec.snd
      have hcellW := (Primrec.list_getD 0).comp (Primrec.snd.comp (hr3.comp houter)) hidx
      have hhas := (Primrec.list_getD false).comp
        ((Primrec.list_getD ([] : List Bool)).comp (Primrec.const opTable) hopIdx) hidx
      exact (Primrec.ite (Primrec.eq.comp hhas (Primrec.const true))
        (emitAnd_primrec.comp (hgC.pair (hcellW.pair (Primrec.const 1))))
        (emitAnd_primrec.comp (hgC.pair (Primrec.const (0, 0))))).of_eq fun _ => rfl
    exact (emitAny_primrec.comp (Primrec.fst.comp hrt) (Primrec.snd.comp hrt)).of_eq fun _ => rfl
  have hopGet (k : Nat) := (Primrec.list_getD 0).comp (Primrec.snd.comp hr7) (Primrec.const k)
  have r8 := emitApplyTapeOps_primrec.comp
    ((Primrec.fst.comp hr7).pair (hwT.pair
      ((hopGet 0).pair ((hopGet 1).pair ((hopGet 2).pair ((hopGet 3).pair (hopGet 4)))))))
  have r9 := emitApplyTapeOps_primrec.comp
    ((Primrec.fst.comp r8).pair (hqT.pair
      ((hopGet 5).pair ((hopGet 6).pair ((hopGet 7).pair ((hopGet 8).pair (hopGet 9)))))))
  exact ((Primrec.fst.comp r9).pair ((Primrec.snd.comp hr6).pair ((Primrec.snd.comp r8).pair (Primrec.snd.comp r9)))).of_eq fun _ => rfl

attribute [local irreducible] emitTableauStepFromTables

private theorem tableauIterStep_primrec (Q : Nat) (accTable : List Bool)
    (leadsTable : List (List Nat)) (opTable : List (List Bool)) :
    Primrec (fun p : Nat × (List GateT × (WireState × List Nat)) =>
      tableauIterStep Q accTable leadsTable opTable p.1 p.2) := by
  have hst : Primrec (fun p : Nat × (List GateT × (WireState × List Nat)) => p.2) := Primrec.snd
  have hwst := Primrec.fst.comp (Primrec.snd.comp hst)
  have rAcc := (emitAcceptFromTable_primrec Q accTable).comp
    ((Primrec.fst.comp hst).pair
      ((Primrec.fst.comp hwst).pair
        ((Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp hwst)))).pair
          (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hwst)))))))
  have rNext := (emitTableauStepFromTables_primrec Q leadsTable opTable).comp
    (Primrec.fst.pair ((Primrec.fst.comp rAcc).pair hwst))
  exact (Primrec.fst.comp rNext).pair
    ((Primrec.snd.comp rNext).pair
      (snoc_primrec (Primrec.snd.comp (Primrec.snd.comp hst)) (Primrec.snd.comp rAcc)))

attribute [local irreducible] tableauIterStep

private theorem fields_primrec : Primrec fields :=
  (Primrec.list_foldl Primrec.id (Primrec.const []) <| Primrec.to₂ <|
    Primrec.list_append.comp (Primrec.fst.comp Primrec.snd)
      (OracleCircuit.unary_primrec.comp (Primrec.snd.comp Primrec.snd))).of_eq
    fun us => by
      suffices ∀ pfx : Word, us.foldl (fun acc u => acc ++ unary u) pfx = pfx ++ fields us by
        simpa using this []
      induction us with
      | nil => intro pfx; simp [fields]
      | cons u us ih =>
          intro pfx
          simp only [List.foldl_cons, fields, List.flatMap_cons, ih, List.append_assoc]

private theorem encodeGateT_primrec : Primrec encodeGateT := by
  have htag : Primrec (fun g : GateT => g.1) := Primrec.fst
  have hi : Primrec (fun g : GateT => g.2.1) := Primrec.fst.comp Primrec.snd
  have hj : Primrec (fun g : GateT => g.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hus : Primrec (fun g : GateT => g.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  exact Primrec.ite (Primrec.eq.comp htag (Primrec.const 0)) (Primrec.const [false, false, false])
    (Primrec.ite (Primrec.eq.comp htag (Primrec.const 1)) (Primrec.const [false, false, true])
    (Primrec.ite (Primrec.eq.comp htag (Primrec.const 2))
      (Primrec.list_append.comp (Primrec.const [false, true, false]) (OracleCircuit.unary_primrec.comp hi))
    (Primrec.ite (Primrec.eq.comp htag (Primrec.const 3))
      (Primrec.list_append.comp (Primrec.const [false, true, true]) (OracleCircuit.unary_primrec.comp hi))
    (Primrec.ite (Primrec.eq.comp htag (Primrec.const 4))
      (Primrec.list_append.comp
        (Primrec.list_append.comp (Primrec.const [true, false, false]) (OracleCircuit.unary_primrec.comp hi))
        (OracleCircuit.unary_primrec.comp hj))
    (Primrec.ite (Primrec.eq.comp htag (Primrec.const 5))
      (Primrec.list_append.comp
        (Primrec.list_append.comp (Primrec.const [true, false, true])
          (OracleCircuit.unary_primrec.comp (Primrec.list_length.comp hus)))
        (fields_primrec.comp hus))
      (Primrec.const [false, false, false]))))))

private theorem encodeGatesT_primrec : Primrec (fun gs : List GateT => encodeGates (gs.map toGate)) :=
  (Primrec.list_foldl Primrec.id (Primrec.const []) <| Primrec.to₂ <|
    Primrec.list_append.comp (Primrec.fst.comp Primrec.snd)
      (encodeGateT_primrec.comp (Primrec.snd.comp Primrec.snd))).of_eq
    fun gs => by
      suffices ∀ pfx : Word, gs.foldl (fun acc g => acc ++ encodeGateT g) pfx = pfx ++ encodeGates (gs.map toGate) by
        simpa using this []
      induction gs with
      | nil => intro pfx; simp [encodeGates]
      | cons g gs ih =>
          intro pfx
          rw [List.foldl_cons, ih (pfx ++ encodeGateT g), encodeGateT_eq]
          simp [encodeGates, List.append_assoc]

/-- The circuit encoding emitted by `compileOracleVerifier` is primitive recursive in `x`. -/
theorem compileOracleVerifier_encode_primrec (e_V c_V k_V c_w k_w : Nat) :
    Primrec (fun x : Word => OracleCircuit.encode (compileOracleVerifier e_V c_V k_V c_w k_w x)) := by
  let p := decodeProgram e_V
  let Q := p.length
  let accTable := (List.range ((Q + 1) * 9)).map (isAcceptCell p)
  let leadsTable := (List.range (Q + 1)).map fun target =>
    (List.range ((Q + 1) * 9)).map fun idx => cellLeadsToState p (idx / 9) ((idx % 9) / 3) (idx % 3) target
  let opTable := (List.range 10).map fun opIdx =>
    (List.range ((Q + 1) * 9)).map fun idx => cellHasOp p (idx / 9) ((idx % 9) / 3) (idx % 3) (opIdx + 1)
  let fW (x : Word) := c_w * (x.length + 1) ^ k_w
  let fpre (x : Word) := OracleCircuit.unary x.length ++ x
  let fP (x : Word) := (fpre x).length
  let fT (x : Word) := c_V * (fP x + fW x + 1) ^ k_V
  let fM (x : Word) := fP x + fW x + fT x + 1
  let fvc (x : Word) := 2 * fW x
  have hW : Primrec fW :=
    Primrec.nat_mul.comp (Primrec.const c_w)
      (ClockedDiagonal.pow_primrec.comp (Primrec.succ.comp Primrec.list_length) (Primrec.const k_w))
  have hpre : Primrec fpre :=
    Primrec.list_append.comp (OracleCircuit.unary_primrec.comp Primrec.list_length) Primrec.id
  have hP : Primrec fP := Primrec.list_length.comp hpre
  have hT : Primrec fT :=
    Primrec.nat_mul.comp (Primrec.const c_V)
      (ClockedDiagonal.pow_primrec.comp (Primrec.succ.comp (Primrec.nat_add.comp hP hW)) (Primrec.const k_V))
  have hM : Primrec fM :=
    Primrec.succ.comp (Primrec.nat_add.comp (Primrec.nat_add.comp hP hW) hT)
  have hvc : Primrec fvc := Primrec.nat_mul.comp (Primrec.const 2) hW
  let f1 (x : Word) := emitList baseGates (List.range (fW x)) (emitInput (fvc x))
  have hr1 : Primrec f1 := emitList_primrec
    (step := fun (x : Word) (g : List GateT) (i : Nat) => emitInput (fvc x) g i)
    (Primrec.const baseGates) (Primrec.list_range.comp hW) <|
    (emitInput_primrec.comp ((hvc.comp Primrec.fst).pair Primrec.snd)).of_eq fun _ => rfl
  let f2 (x : Word) := emitList (f1 x).1 (List.range (fW x)) fun g i => emitInput (fvc x) g (fW x + i)
  have hr2 : Primrec f2 := emitList_primrec
    (step := fun (x : Word) (g : List GateT) (i : Nat) => emitInput (fvc x) g (fW x + i))
    (Primrec.fst.comp hr1) (Primrec.list_range.comp hW) <|
    (emitInput_primrec.comp
      ((hvc.comp Primrec.fst).pair
        ((Primrec.fst.comp Primrec.snd).pair
          (Primrec.nat_add.comp (hW.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))))).of_eq fun _ => rfl
  let f3 (x : Word) := emitList (f2 x).1 (List.range (fW x - 1)) fun g i =>
    let s1 := emitNot g ((f2 x).2.getD i 0)
    let s2 := emitAnd s1.1 ((f2 x).2.getD (i + 1) 0) s1.2
    emitNot s2.1 s2.2
  have hr3 : Primrec f3 := emitList_primrec
    (step := fun (x : Word) (g : List GateT) (i : Nat) =>
      let s1 := emitNot g ((f2 x).2.getD i 0)
      let s2 := emitAnd s1.1 ((f2 x).2.getD (i + 1) 0) s1.2
      emitNot s2.1 s2.2)
    (Primrec.fst.comp hr2)
    (Primrec.list_range.comp (Primrec.nat_sub.comp hW (Primrec.const 1))) <| by
    let SDom := Word × (List GateT × Nat)
    have hr2_w : Primrec (fun q : SDom => (f2 q.1).2) := Primrec.snd.comp (hr2.comp Primrec.fst)
    have hi : Primrec (fun q : SDom => q.2.2) := Primrec.snd.comp Primrec.snd
    have u0 := (Primrec.list_getD 0).comp hr2_w hi
    have u1 := (Primrec.list_getD 0).comp hr2_w (Primrec.succ.comp hi)
    have s1 := emitNot_primrec.comp (Primrec.fst.comp Primrec.snd) u0
    have s2 := emitAnd_primrec.comp ((Primrec.fst.comp s1).pair (u1.pair (Primrec.snd.comp s1)))
    exact (emitNot_primrec.comp (Primrec.fst.comp s2) (Primrec.snd.comp s2)).of_eq fun _ => rfl
  let f4 (x : Word) := emitAll (f3 x).1 (f3 x).2
  have hr4 : Primrec f4 := emitAll_primrec.comp (Primrec.fst.comp hr3) (Primrec.snd.comp hr3)
  let fInit (x : Word) : List WireSym :=
    ((fpre x).map fun b => ((1 : Nat), if b then (1 : Nat) else 0)) ++
    ((List.range (fW x)).map fun i => ((f2 x).2.getD i 0, (f1 x).2.getD i 0)) ++
    List.replicate (fT x + 2) ((0 : Nat), (0 : Nat))
  have hinitSyms : Primrec fInit := by
    have hib : Primrec (fun q : Word × Bool => if q.2 then (1 : Nat) else 0) :=
      Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const true)) (Primrec.const 1) (Primrec.const 0)
    have p1 := Primrec.list_map hpre ((Primrec.const (1 : Nat)).pair hib).to₂
    have p2 := Primrec.list_map (Primrec.list_range.comp hW)
      ((((Primrec.list_getD 0).comp (Primrec.snd.comp (hr2.comp Primrec.fst)) Primrec.snd).pair
        ((Primrec.list_getD 0).comp (Primrec.snd.comp (hr1.comp Primrec.fst)) Primrec.snd))).to₂
    have p3 := list_replicate_primrec (Primrec.nat_add.comp hT (Primrec.const 2)) (Primrec.const ((0 : Nat), (0 : Nat)))
    exact Primrec.list_append.comp (Primrec.list_append.comp p1 p2) p3
  have hrepM := list_replicate_primrec hM (Primrec.const ((0 : Nat), (0 : Nat)))
  have hwTape0 := hrepM.pair
    ((Primrec.option_getD.comp (Primrec.list_head?.comp hinitSyms) (Primrec.const ((0 : Nat), (0 : Nat)))).pair
      (Primrec.list_tail.comp hinitSyms))
  have hqTape0 := hrepM.pair ((Primrec.const ((0 : Nat), (0 : Nat))).pair hrepM)
  let fwst0 (x : Word) : WireState :=
    (1 :: List.replicate Q 0,
      ((List.replicate (fM x) (0, 0), ((fInit x).head?.getD (0, 0), (fInit x).tail)),
       (List.replicate (fM x) (0, 0), ((0, 0), List.replicate (fM x) (0, 0)))))
  have hwst0 : Primrec fwst0 := (Primrec.const (1 :: List.replicate Q 0)).pair (hwTape0.pair hqTape0)
  let f5 (x : Word) := ((tableauIterStep Q accTable leadsTable opTable (fT x))^[fT x]) ((f4 x).1, (fwst0 x, []))
  have hr5 : Primrec f5 := Primrec.nat_iterate hT
    ((Primrec.fst.comp hr4).pair (hwst0.pair (Primrec.const ([] : List Nat))))
    ((tableauIterStep_primrec Q accTable leadsTable opTable).comp
      ((hT.comp Primrec.fst).pair Primrec.snd)).to₂
  have hwst5 := Primrec.fst.comp (Primrec.snd.comp hr5)
  let f6 (x : Word) := emitAcceptFromTable Q accTable (f5 x).1 (f5 x).2.1.1 (f5 x).2.1.2.1.2.1 (f5 x).2.1.2.2.2.1
  have hr6 : Primrec f6 := ((emitAcceptFromTable_primrec Q accTable).comp
    ((Primrec.fst.comp hr5).pair
      ((Primrec.fst.comp hwst5).pair
        ((Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp hwst5)))).pair
          (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hwst5)))))))).of_eq fun _ => rfl
  let faccW (x : Word) := (f5 x).2.2 ++ [(f6 x).2]
  have haccW : Primrec faccW := snoc_primrec (Primrec.snd.comp (Primrec.snd.comp hr5)) (Primrec.snd.comp hr6)
  let f7 (x : Word) := emitList (f6 x).1 (List.range (fW x + 1)) fun g L =>
    let rSel :=
      if fW x = 0 then emitAnd g 1 1
      else if L = 0 then emitNot g ((f2 x).2.getD 0 0)
      else if L < fW x then
        let gn := emitNot g ((f2 x).2.getD L 0)
        emitAnd gn.1 ((f2 x).2.getD (L - 1) 0) gn.2
      else emitAnd g ((f2 x).2.getD (fW x - 1) 0) 1
    let tL := c_V * (fP x + L + 1) ^ k_V
    emitAnd rSel.1 rSel.2 ((faccW x).getD tL 0)
  have hr7 : Primrec f7 := emitList_primrec
    (step := fun (x : Word) (g : List GateT) (L : Nat) =>
      let rSel :=
        if fW x = 0 then emitAnd g 1 1
        else if L = 0 then emitNot g ((f2 x).2.getD 0 0)
        else if L < fW x then
          let gn := emitNot g ((f2 x).2.getD L 0)
          emitAnd gn.1 ((f2 x).2.getD (L - 1) 0) gn.2
        else emitAnd g ((f2 x).2.getD (fW x - 1) 0) 1
      let tL := c_V * (fP x + L + 1) ^ k_V
      emitAnd rSel.1 rSel.2 ((faccW x).getD tL 0))
    (Primrec.fst.comp hr6) (Primrec.list_range.comp (Primrec.succ.comp hW)) <| by
    let SDom := Word × (List GateT × Nat)
    have hWx : Primrec (fun q : SDom => fW q.1) := hW.comp Primrec.fst
    have hPx : Primrec (fun q : SDom => fP q.1) := hP.comp Primrec.fst
    have hr2_w : Primrec (fun q : SDom => (f2 q.1).2) := Primrec.snd.comp (hr2.comp Primrec.fst)
    have hL : Primrec (fun q : SDom => q.2.2) := Primrec.snd.comp Primrec.snd
    have hg : Primrec (fun q : SDom => q.2.1) := Primrec.fst.comp Primrec.snd
    have bW0 := emitAnd_primrec.comp (hg.pair (Primrec.const (1, 1)))
    have bL0 := emitNot_primrec.comp hg ((Primrec.list_getD 0).comp hr2_w (Primrec.const 0))
    have gn := emitNot_primrec.comp hg ((Primrec.list_getD 0).comp hr2_w hL)
    have bLt := emitAnd_primrec.comp
      ((Primrec.fst.comp gn).pair
        (((Primrec.list_getD 0).comp hr2_w (Primrec.nat_sub.comp hL (Primrec.const 1))).pair
          (Primrec.snd.comp gn)))
    have bEq := emitAnd_primrec.comp
      (hg.pair (((Primrec.list_getD 0).comp hr2_w (Primrec.nat_sub.comp hWx (Primrec.const 1))).pair (Primrec.const 1)))
    have rSel := Primrec.ite (Primrec.eq.comp hWx (Primrec.const 0)) bW0
      (Primrec.ite (Primrec.eq.comp hL (Primrec.const 0)) bL0
        (Primrec.ite (Primrec.nat_lt.comp hL hWx) bLt bEq))
    have htL := Primrec.nat_mul.comp (Primrec.const c_V)
      (ClockedDiagonal.pow_primrec.comp (Primrec.succ.comp (Primrec.nat_add.comp hPx hL)) (Primrec.const k_V))
    have hacc_t := (Primrec.list_getD 0).comp (haccW.comp Primrec.fst) htL
    exact (emitAnd_primrec.comp ((Primrec.fst.comp rSel).pair ((Primrec.snd.comp rSel).pair hacc_t))).of_eq
      fun _ => rfl
  have hr8 := emitAny_primrec.comp (Primrec.fst.comp hr7) (Primrec.snd.comp hr7)
  have hr9 := emitAnd_primrec.comp ((Primrec.fst.comp hr8).pair ((Primrec.snd.comp hr4).pair (Primrec.snd.comp hr8)))
  have hTuple : Primrec (compileVerifierTuple Q accTable leadsTable opTable c_V k_V c_w k_w) :=
    (hvc.pair hr9).of_eq fun _ => rfl
  have hEncTuple : Primrec (fun t : Nat × (List GateT × Nat) =>
      OracleCircuit.unary t.1 ++ OracleCircuit.unary t.2.1.length ++ OracleCircuit.unary t.2.2 ++
        encodeGates (t.2.1.map toGate)) :=
    Primrec.list_append.comp
      (Primrec.list_append.comp
        (Primrec.list_append.comp
          (OracleCircuit.unary_primrec.comp Primrec.fst)
          (OracleCircuit.unary_primrec.comp (Primrec.list_length.comp (Primrec.fst.comp Primrec.snd))))
        (OracleCircuit.unary_primrec.comp (Primrec.snd.comp Primrec.snd)))
      (encodeGatesT_primrec.comp (Primrec.fst.comp Primrec.snd))
  exact (hEncTuple.comp hTuple).of_eq fun x => by
    simp [compileOracleVerifier, OracleCircuit.encode, p, Q, accTable, leadsTable, opTable]

end PrimrecIrred

/-- Every language in `NP^A` reduces to `OracleCircuit.Sat A` via a primitive-recursive
polynomial-size circuit compiler (`compileOracleVerifier`). -/
theorem inNPA_imp_polyCircuitReduces {A L : Word → Bool} (h : InNPA A L) :
    PolyCircuitReduces A L := by
  obtain ⟨e_V, c_V, k_V, c_w, k_w, hV⟩ := h
  obtain ⟨C, K, hsz⟩ := compileOracleVerifier_size_bound e_V c_V k_V c_w k_w
  exact ⟨fun x => OracleCircuit.encode (compileOracleVerifier e_V c_V k_V c_w k_w x),
    C, K,
    compileOracleVerifier_encode_primrec e_V c_V k_V c_w k_w,
    hsz,
    fun x => (hV x).trans (compileOracleVerifier_sat_iff e_V c_V k_V c_w k_w A x).symm⟩

end PNP.OracleComplexityClasses
