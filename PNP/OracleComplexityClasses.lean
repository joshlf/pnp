import PNP.CircuitClosureOracle
import PNP.ArithmeticOracleCore
import PNP.OracleCircuitBounds

/-! Relativized polynomial-time oracle classes `InPA` and `InNPA` over physical
`OracleTapeMachine.evalCode`, self-delimiting witness pairing `pairWord`, and the
`Primrec` polynomial-size tableau-to-circuit compiler `compileOracleVerifier`
with dynamic-length oracle-gate multiplexing (Part 1). -/
namespace PNP.OracleComplexityClasses
open PNP.OracleCircuit PNP.OracleTapeMachine PNP.CircuitClosureOracle

/-! ### Section 1: Self-Delimiting Witness Pairing & Oracle Complexity Classes -/

/-- Self-delimiting pairing of input word `x` and witness `w` as `unary x.length ++ x ++ w`. -/
def pairWord (x w : Word) : Word := OracleCircuit.unary x.length ++ x ++ w

/-- Parses a self-delimiting pair `pairWord x w` back into `some (x, w)`, returning `none` if malformed or truncated. -/
def unpairWord (xs : Word) : Option (Word × Word) :=
  (OracleCircuit.parseUnary xs).bind fun p =>
    if p.1 ≤ p.2.length then some (p.2.take p.1, p.2.drop p.1) else none

/-- `pairWord x w` has exact bit-length `2 * x.length + w.length + 1`. -/
@[simp] theorem pairWord_length (x w : Word) :
    (pairWord x w).length = 2 * x.length + w.length + 1 := by simp [pairWord]; omega

/-- Round-trip law: `unpairWord` is a left inverse to `pairWord`. -/
@[simp] theorem unpairWord_pairWord (x w : Word) :
    unpairWord (pairWord x w) = some (x, w) := by simp [unpairWord, pairWord, List.append_assoc]

/-- Any word `xs` decoding via `unpairWord` to `some (x, w)` is identically `pairWord x w`. -/
theorem unpairWord_sound {xs x w : Word} (h : unpairWord xs = some (x, w)) :
    xs = pairWord x w := by
  unfold unpairWord at h
  obtain ⟨⟨n, rest⟩, hp, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hle
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
  rw [OracleCircuit.parseUnary_sound xs n rest hp, pairWord,
    show (rest.take n).length = n by simp [Nat.min_eq_left hle], List.append_assoc, List.take_append_drop]

/-- Characterization of `unpairWord`: `unpairWord xs = some (x, w) ↔ xs = pairWord x w`. -/
theorem unpairWord_eq_some_iff (xs x w : Word) :
    unpairWord xs = some (x, w) ↔ xs = pairWord x w :=
  ⟨unpairWord_sound, fun h => h ▸ unpairWord_pairWord x w⟩

/-- `pairWord` is injective in both coordinates. -/
theorem pairWord_injective {x₁ w₁ x₂ w₂ : Word}
    (h : pairWord x₁ w₁ = pairWord x₂ w₂) : x₁ = x₂ ∧ w₁ = w₂ := by
  simpa using congrArg unpairWord h

/-- Self-delimiting word pairing `pairWord` is primitive recursive. -/
theorem pairWord_primrec : Primrec₂ pairWord :=
  Primrec.list_append.comp
    (Primrec.list_append.comp (OracleCircuit.unary_primrec.comp (Primrec.list_length.comp Primrec.fst)) Primrec.fst)
    Primrec.snd

/-- Self-delimiting word unpairing `unpairWord` is primitive recursive. -/
theorem unpairWord_primrec : Primrec unpairWord :=
  Primrec.option_bind BoundedAcceptance.parseUnary_primrec
    (Primrec.ite (Primrec.nat_le.comp (Primrec.fst.comp Primrec.snd) (Primrec.list_length.comp (Primrec.snd.comp Primrec.snd)))
      (Primrec.option_some.comp
        ((Primrec.list_take.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).pair
         (Primrec.list_drop.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))))
      (Primrec.const none)).to₂

/-- Relativized polynomial time ($\mathrm{P}^A$): `L` is decided by some physical `OracleTapeMachine` `e` with oracle `A` within `c * (|x| + 1) ^ k` steps. -/
def InPA (A : Word → Bool) (L : Word → Bool) : Prop :=
  ∃ e c k : Nat, ∀ x : Word, ∃ b : Bool,
    evalCode e A x (c * (x.length + 1) ^ k) = some b ∧ b = L x

/-- Equivalent direct form of `InPA A L`: `evalCode e A x (c * (|x| + 1) ^ k) = some (L x)` for all `x`. -/
theorem inPA_iff_evalCode_eq (A : Word → Bool) (L : Word → Bool) :
    InPA A L ↔ ∃ e c k : Nat, ∀ x : Word, evalCode e A x (c * (x.length + 1) ^ k) = some (L x) := by
  simp [InPA]

/-- Relativized nondeterministic polynomial time ($\mathrm{NP}^A$): `L x = true` iff some polynomial-length witness `w` is accepted by clocked oracle verifier `e_V` on `pairWord x w`. -/
def InNPA (A : Word → Bool) (L : Word → Bool) : Prop :=
  ∃ e_V c_V k_V c_w k_w : Nat, ∀ x : Word,
    L x = true ↔ ∃ w : Word,
      w.length ≤ c_w * (x.length + 1) ^ k_w ∧
      evalCode e_V A (pairWord x w) (c_V * ((pairWord x w).length + 1) ^ k_V) = some true

/-- Primitive-recursive polynomial-size many-one reduction from `L` to oracle-circuit satisfiability `OracleCircuit.Sat A`. -/
def PolyCircuitReduces (A : Word → Bool) (L : Word → Bool) : Prop :=
  ∃ (f : Word → Word) (C K : Nat),
    Primrec f ∧ (∀ x : Word, (f x).length ≤ C * (x.length + 1) ^ K) ∧
    (∀ x : Word, L x = true ↔ OracleCircuit.Sat A (f x))

/-- Equivalence of half-tapes up to trailing blank (`none`) padding cells. -/
def BlankEq (xs ys : List Symbol) : Prop :=
  ∃ (u : List Symbol) (m n : Nat),
    xs = u ++ List.replicate m none ∧ ys = u ++ List.replicate n none

/-- Reflexivity of trailing-blank equivalence `BlankEq`. -/
theorem BlankEq.refl (xs : List Symbol) : BlankEq xs xs := ⟨xs, 0, 0, by simp, by simp⟩

/-- Symmetry of trailing-blank equivalence `BlankEq`. -/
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

/-- Transitivity of trailing-blank equivalence `BlankEq`. -/
theorem BlankEq.trans {xs ys zs : List Symbol} :
    BlankEq xs ys → BlankEq ys zs → BlankEq xs zs := by
  rintro ⟨u₁, m₁, _, hx, hy₁⟩ ⟨u₂, _, n₂, hy₂, hz⟩
  have hy := hy₁.symm.trans hy₂
  rcases Nat.le_total u₁.length u₂.length with hle | hle
  · obtain ⟨d, rfl⟩ := eq_append_replicate_of_append_eq hle hy
    exact ⟨u₁, m₁, d + n₂, hx, by rw [hz, List.replicate_add, List.append_assoc]⟩
  · obtain ⟨d, rfl⟩ := eq_append_replicate_of_append_eq hle hy.symm
    exact ⟨u₂, d + m₁, n₂, by rw [hx, List.replicate_add, List.append_assoc], hz⟩

/-- Blank-equivalent half-tapes expose the same symbol (`head?.getD none`) at the adjacent cell. -/
theorem BlankEq.head_eq {xs ys : List Symbol} (h : BlankEq xs ys) :
    xs.head?.getD none = ys.head?.getD none := by
  obtain ⟨u, m, n, rfl, rfl⟩ := h; cases u <;> cases m <;> cases n <;> rfl

/-- `BlankEq` is preserved by dropping the head cell (`List.tail`). -/
theorem BlankEq.tail {xs ys : List Symbol} (h : BlankEq xs ys) : BlankEq xs.tail ys.tail := by
  obtain ⟨_ | ⟨_, u⟩, m, n, rfl, rfl⟩ := h
  · exact ⟨[], m - 1, n - 1, by cases m <;> rfl, by cases n <;> rfl⟩
  · exact ⟨u, m, n, rfl, rfl⟩

/-- `BlankEq` is preserved by prepending the same symbol `a`. -/
theorem BlankEq.cons (a : Symbol) {xs ys : List Symbol} (h : BlankEq xs ys) :
    BlankEq (a :: xs) (a :: ys) := by
  obtain ⟨u, m, n, rfl, rfl⟩ := h; exact ⟨a :: u, m, n, rfl, rfl⟩

private theorem readQuery_append_replicate_none (u : List Symbol) (m : Nat) :
    readQuery (u ++ List.replicate m none) = readQuery u := by
  induction u with
  | nil => cases m <;> rfl
  | cons s u ih => cases s <;> simp only [List.cons_append, readQuery, ih]

/-- Trailing blank cells do not affect the binary query word extracted by `readQuery`. -/
theorem BlankEq.readQuery_eq {xs ys : List Symbol} (h : BlankEq xs ys) :
    readQuery xs = readQuery ys := by
  obtain ⟨u, m, n, rfl, rfl⟩ := h; rw [readQuery_append_replicate_none, readQuery_append_replicate_none]

/-- Equivalence of two `OracleTapeMachine` tapes: identical head symbol and `BlankEq` left and right half-tapes. -/
def TapeEquiv (t₁ t₂ : Tape) : Prop :=
  BlankEq t₁.1 t₂.1 ∧ t₁.2.1 = t₂.2.1 ∧ BlankEq t₁.2.2 t₂.2.2

/-- Reflexivity of `TapeEquiv`. -/
theorem TapeEquiv.refl (t : Tape) : TapeEquiv t t := ⟨BlankEq.refl _, rfl, BlankEq.refl _⟩
/-- Symmetry of `TapeEquiv`. -/
theorem TapeEquiv.symm {t₁ t₂ : Tape} (h : TapeEquiv t₁ t₂) : TapeEquiv t₂ t₁ :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩
/-- Transitivity of `TapeEquiv`. -/
theorem TapeEquiv.trans {t₁ t₂ t₃ : Tape} (h₁ : TapeEquiv t₁ t₂) (h₂ : TapeEquiv t₂ t₃) : TapeEquiv t₁ t₃ :=
  ⟨h₁.1.trans h₂.1, h₁.2.1.trans h₂.2.1, h₁.2.2.trans h₂.2.2⟩

/-- Shifting the head left preserves `TapeEquiv`. -/
theorem TapeEquiv.left {t₁ t₂ : Tape} (h : TapeEquiv t₁ t₂) :
    TapeEquiv (BinaryMachine.left t₁) (BinaryMachine.left t₂) :=
  ⟨h.1.tail, h.1.head_eq, by dsimp only [BinaryMachine.left]; rw [h.2.1]; exact h.2.2.cons t₂.2.1⟩

/-- Shifting the head right preserves `TapeEquiv`. -/
theorem TapeEquiv.right {t₁ t₂ : Tape} (h : TapeEquiv t₁ t₂) :
    TapeEquiv (BinaryMachine.right t₁) (BinaryMachine.right t₂) :=
  ⟨by dsimp only [BinaryMachine.right]; rw [h.2.1]; exact h.1.cons t₂.2.1, h.2.2.head_eq, h.2.2.tail⟩

/-- Writing symbol `s` under the tape head preserves `TapeEquiv`. -/
theorem TapeEquiv.write (s : Symbol) {t₁ t₂ : Tape} (h : TapeEquiv t₁ t₂) :
    TapeEquiv (BinaryMachine.write s t₁) (BinaryMachine.write s t₂) := ⟨h.1, rfl, h.2.2⟩

/-- Equivalent query tapes yield the exact same oracle query word `queryWord`. -/
theorem TapeEquiv.queryWord_eq {t₁ t₂ : Tape} (h : TapeEquiv t₁ t₂) :
    queryWord t₁ = queryWord t₂ := by
  unfold queryWord; rw [h.2.1]; exact (h.2.2.cons t₂.2.1).readQuery_eq

/-- Equivalence of two `OracleTapeMachine` configurations: equal control state and `TapeEquiv` work and query tapes. -/
def ConfigEquiv (c₁ c₂ : Config) : Prop :=
  c₁.1 = c₂.1 ∧ TapeEquiv c₁.2.1 c₂.2.1 ∧ TapeEquiv c₁.2.2 c₂.2.2

/-- Reflexivity of `ConfigEquiv`. -/
theorem ConfigEquiv.refl (c : Config) : ConfigEquiv c c := ⟨rfl, TapeEquiv.refl _, TapeEquiv.refl _⟩

/-- Instruction lookup depends only on the `ConfigEquiv` class of a configuration. -/
theorem lookup_congr (p : Program) {c₁ c₂ : Config} (h : ConfigEquiv c₁ c₂) :
    OracleTapeMachine.lookup p c₁ = OracleTapeMachine.lookup p c₂ := by
  simp [OracleTapeMachine.lookup, h.1, h.2.1.2.1, h.2.2.2.1]

/-- Executing any ordinary (non-oracle) tape opcode `op` respects `TapeEquiv` on both tapes. -/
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

/-- Equivalent configurations produce the exact same `OracleFuel.output`. -/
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

/-- Multi-step execution `run p A t` preserves `ConfigEquiv` for every step count `t`. -/
theorem run_congr (p : Program) (A : Word → Bool) (t : Nat) {c₁ c₂ : Config}
    (h : ConfigEquiv c₁ c₂) : ConfigEquiv (run p A t c₁) (run p A t c₂) := by
  induction t generalizing c₁ c₂ with
  | zero => exact h
  | succ t ih =>
      unfold run; dsimp only [machine]; rw [lookup_congr p h]
      rcases OracleTapeMachine.lookup p c₂ with _ | ⟨qF, qT, op⟩
      · exact h
      · dsimp only
        by_cases h0 : op = 0
        · simp only [h0, ↓reduceIte]; exact h
        · simp only [h0, ↓reduceIte]
          by_cases h11 : op = 11
          · simp only [h11, ↓reduceIte]
            split_ifs with hv
            · rw [h.2.2.queryWord_eq]; exact ih ⟨rfl, h.2.1, h.2.2⟩
            · exact h
          · simp only [h11, ↓reduceIte]
            split_ifs with hv
            · have ho := ordinary_congr op h.2.1 h.2.2
              cases ho1 : ordinary op c₁.2 <;> cases ho2 : ordinary op c₂.2 <;> rw [ho1, ho2] at ho
              · exact h
              · exact ho.elim
              · exact ho.elim
              · exact ih ⟨rfl, ho.1, ho.2⟩
            · exact h

/-- Shifts both next-state targets of every instruction in `p` upward by `off` so `p` can be appended after a prefix of length `off`. -/
def relocateProg (off : Nat) (p : Program) : Program :=
  p.map fun row => row.map fun ins => (off + ins.1, off + ins.2.1, ins.2.2)

/-- Relocating a program preserves its number of states. -/
@[simp] theorem relocateProg_length (off : Nat) (p : Program) :
    (relocateProg off p).length = p.length := by simp [relocateProg]

/-- Single-step semantics of `pre ++ relocateProg pre.length p` from shifted state `pre.length + q` mirrors `machine p (q, tapes)`. -/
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

/-- Multi-step execution of `pre ++ relocateProg pre.length p` from `pre.length + q` tracks `run p A t (q, tapes)` with state shifted by `pre.length`. -/
theorem run_append_relocate (pre p : Program) (A : Word → Bool) (t q : Nat) (tapes : Tapes) :
    let r := run p A t (q, tapes)
    run (pre ++ relocateProg pre.length p) A t (pre.length + q, tapes) = (pre.length + r.1, r.2) := by
  induction t generalizing q tapes with
  | zero => rfl
  | succ t ih =>
      simp only [run, machine_append_relocate]
      cases machine p (q, tapes) with
      | halt _ => rfl
      | step d => exact ih d.1 d.2
      | query w next => exact ih (next (A w)).1 (next (A w)).2

/-- Halting output of `pre ++ relocateProg pre.length p` at shifted state `pre.length + q` matches `machine p (q, tapes)`. -/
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

private theorem stripUnary_steps {p : Program} (hp : 0 < p.length) (A : Word → Bool)
    (n : Nat) (l r : List Symbol) :
    let full := stripUnaryPrefix ++ relocateProg 3 p
    let rest := List.replicate n (some true) ++ some false :: r
    run full A (2 * n + 2) (0, ((l, rest.head?.getD none, rest.tail), blank)) =
      (3, ((List.replicate (n + 1) none ++ l, r.head?.getD none, r.tail), blank)) := by
  let full := stripUnaryPrefix ++ relocateProg 3 p
  induction n generalizing l with
  | zero =>
      change run full A 2 (0, ((l, some false, r), blank)) = _
      simp [run, machine, OracleTapeMachine.lookup, full, stripUnaryPrefix, hp, ordinary,
        BinaryMachine.action, BinaryMachine.write, BinaryMachine.right, blank]
  | succ n ih =>
      let rest' := List.replicate n (some true) ++ some false :: r
      rw [List.replicate_succ, List.cons_append]
      dsimp only [List.head?_cons, Option.getD_some, List.tail_cons]
      rw [show 2 * (n + 1) + 2 = 2 + (2 * n + 2) by rw [Nat.mul_succ, Nat.add_right_comm, Nat.add_comm 2], run_add]
      have htwo : run full A 2 (0, ((l, some true, rest'), blank)) =
          (0, ((none :: l, rest'.head?.getD none, rest'.tail), blank)) := by
        simp [run, machine, OracleTapeMachine.lookup, full, stripUnaryPrefix, ordinary,
          BinaryMachine.action, BinaryMachine.write, BinaryMachine.right, blank]
      change run full A (2 * n + 2) (run full A 2 _) = _
      rw [htwo]; simpa [full, rest', List.replicate_succ', List.append_assoc] using ih (none :: l)

/-- Relativized inclusion $\mathrm{P}^A \subseteq \mathrm{NP}^A$: prepends a unary-pair unwrapping prefix to an `InPA` decider so it accepts `pairWord x []` iff `L x = true`. -/
theorem inPA_imp_inNPA {A : Word → Bool} {L : Word → Bool} (h : InPA A L) : InNPA A L := by
  obtain ⟨e, c, k, he⟩ := (inPA_iff_evalCode_eq A L).mp h
  set p := decodeProgram e
  have hp : 0 < p.length := by
    by_contra hp0
    have hnil : p = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_not_pos hp0)
    have h0 := he []
    simp [evalCode, OracleTapeMachine.evaluate, OracleFuel.output, machine, OracleTapeMachine.lookup, p, hnil] at h0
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

/-! ### Section 3: Fixed-Width Zipper Tableau & `compileOracleVerifier` (Part 1) -/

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

private theorem take_pred_blankEq_of_last_none (xs : List Sym2) (hlen : 0 < xs.length)
    (hlast : toSym (xs.getD (xs.length - 1) blankSym2) = none) :
    BlankEq (xs.map toSym) ((xs.take (xs.length - 1)).map toSym) := by
  induction xs with
  | nil => cases hlen
  | cons s xs ih => cases xs with
    | nil => exact ⟨[], 1, 0, by simpa using hlast, rfl⟩
    | cons b bs => simpa using (ih (List.length_pos_iff.mpr (List.cons_ne_nil b bs)) (by simpa using hlast)).cons (toSym s)

private theorem tail_append_blank_none {M r i : Nat} {xs : List Sym2}
    (hlen : xs.length = M) (hbl : ∀ j, M - (r + 1) ≤ j → j < M → toSym (xs.getD j blankSym2) = none)
    (hlo : M - r ≤ i) (hhi : i < M) :
    toSym ((xs.tail ++ [blankSym2]).getD i blankSym2) = none := by
  rw [List.getD_eq_getElem?_getD]
  by_cases hlast : i = M - 1
  · subst hlast
    rw [List.getElem?_append_right (by rw [List.length_tail, hlen]), List.length_tail, hlen, Nat.sub_self]; rfl
  · rw [List.getElem?_append_left (by rw [List.length_tail, hlen]; omega)]
    rcases xs with _ | ⟨_, tl⟩
    · simp at hlen; omega
    · simpa only [List.tail_cons, List.getD_eq_getElem?_getD, List.getElem?_cons_succ] using
        hbl (i + 1) (by omega) (by omega)

private theorem cons_take_pred_none {M r i : Nat} {h0 : Sym2} {xs : List Sym2}
    (hrem : r + 1 < M) (hlen : xs.length = M)
    (hbl : ∀ j, M - (r + 1) ≤ j → j < M → toSym (xs.getD j blankSym2) = none)
    (hlo : M - r ≤ i) (hhi : i < M) :
    toSym ((h0 :: xs.take (xs.length - 1)).getD i blankSym2) = none := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have hj : j < (xs.take (xs.length - 1)).length := by rw [List.length_take, hlen]; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_eq_getElem hj, List.getElem_take]
  have hj' : j < xs.length := by omega
  simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj'] using hbl j (by omega) (by omega)

private theorem simLeft_inv {M r : Nat} {actual : Tape} {st : SimTape}
    (h : SimTapeInv M (r + 1) actual st) :
    SimTapeInv M r (BinaryMachine.left actual) (simLeft st) := by
  obtain ⟨hrem, hl1, hl2, heq, hbl⟩ := h
  have hpos : 0 < M := by omega
  refine ⟨by omega, by simp only [simLeft, List.length_append, List.length_tail, List.length_singleton, hl1]; omega,
    by simp only [simLeft, List.length_cons, List.length_take, hl2]; omega, heq.left.trans ?_,
    fun i hlo hhi => ⟨tail_append_blank_none hl1 (fun j a b => (hbl j a b).1) hlo hhi,
      cons_take_pred_none hrem hl2 (fun j a b => (hbl j a b).2) hlo hhi⟩⟩
  refine ⟨?_, by dsimp only [BinaryMachine.left, toActualTape, simLeft]; cases st.1 <;> rfl,
    (take_pred_blankEq_of_last_none st.2.2 (hl2 ▸ hpos) (hl2 ▸ (hbl (M - 1) (by omega) (by omega)).2)).cons (toSym st.2.1)⟩
  dsimp only [BinaryMachine.left, toActualTape, simLeft]
  rw [List.map_append, List.map_tail]
  exact ⟨(st.1.map toSym).tail, 0, 1, by simp only [List.replicate_zero, List.append_nil], rfl⟩

private theorem simRight_inv {M r : Nat} {actual : Tape} {st : SimTape}
    (h : SimTapeInv M (r + 1) actual st) :
    SimTapeInv M r (BinaryMachine.right actual) (simRight st) := by
  obtain ⟨hrem, hl1, hl2, heq, hbl⟩ := h
  have hpos : 0 < M := by omega
  refine ⟨by omega, by simp only [simRight, List.length_cons, List.length_take, hl1]; omega,
    by simp only [simRight, List.length_append, List.length_tail, List.length_singleton, hl2]; omega, heq.right.trans ?_,
    fun i hlo hhi => ⟨cons_take_pred_none hrem hl1 (fun j a b => (hbl j a b).1) hlo hhi,
      tail_append_blank_none hl2 (fun j a b => (hbl j a b).2) hlo hhi⟩⟩
  refine ⟨(take_pred_blankEq_of_last_none st.1 (hl1 ▸ hpos) (hl1 ▸ (hbl (M - 1) (by omega) (by omega)).1)).cons (toSym st.2.1),
    by dsimp only [BinaryMachine.right, toActualTape, simRight]; cases st.2.2 <;> rfl, ?_⟩
  dsimp only [BinaryMachine.right, toActualTape, simRight]
  rw [List.map_append, List.map_tail]
  exact ⟨(st.2.2.map toSym).tail, 0, 1, by simp only [List.replicate_zero, List.append_nil], rfl⟩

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
  have hhd (xs : List Sym2) : (if (xs.head?.getD blankSym2).1 then 1 else 0) + countPres xs.tail = countPres xs := by
    rcases xs with _ | ⟨⟨_ | _, _⟩, _⟩ <;> rfl
  unfold applyTapeOps
  cases fL
  · cases fR
    · rcases st with ⟨l, ⟨_ | _, _⟩, r⟩ <;> cases fWN <;> cases fWF <;> cases fWT <;>
        simp only [Bool.false_eq_true, ↓reduceIte, tapePresWeight, simWrite] <;> omega
    · simp only [Bool.false_eq_true, ↓reduceIte, tapePresWeight, simRight, countPres_append_blank]
      have h1 := countPres_take_le (st.1.length - 1) st.1
      have h2 := hhd st.2.2
      rcases st.2.1 with ⟨_ | _, _⟩ <;> simp only [countPres, Bool.false_eq_true, ↓reduceIte] at * <;> omega
  · simp only [↓reduceIte, tapePresWeight, simLeft, countPres_append_blank]
    have h1 := hhd st.1
    have h2 := countPres_take_le (st.2.2.length - 1) st.2.2
    rcases st.2.1 with ⟨_ | _, _⟩ <;> simp only [countPres, Bool.false_eq_true, ↓reduceIte] at * <;> omega

private theorem readQuery_take_of_countPres_lt (xs : List Sym2) (rest : List Symbol)
    (h : countPres xs < xs.length) :
    readQuery (xs.map toSym ++ rest) = readQuery (xs.map toSym) ∧
    (readQuery (xs.map toSym)).length < xs.length := by
  induction xs with
  | nil => simp only [countPres, List.length_nil, Nat.lt_irrefl] at h
  | cons s xs ih => cases hs : s.1 with
    | false => simp only [List.map_cons, List.cons_append, toSym, hs, Bool.false_eq_true, ↓reduceIte,
        readQuery, List.length_nil, List.length_cons, Nat.zero_lt_succ, and_self]
    | true =>
        simp only [countPres, hs, ↓reduceIte, List.length_cons] at h
        obtain ⟨heq, hlt⟩ := ih (Nat.lt_of_add_lt_add_left (Nat.add_comm xs.length 1 ▸ h))
        simp only [List.map_cons, List.cons_append, toSym, hs, ↓reduceIte, readQuery, heq,
          List.length_cons, Nat.add_lt_add_iff_right, hlt, and_self]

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
          have hrq : readQuery ((s :: xs).map toSym) = [] := by
            simp only [List.map_cons, toSym, hs, Bool.false_eq_true, ↓reduceIte, readQuery]
          cases m with
          | zero =>
              refine ⟨by simp only [firstBlankAt, List.range_zero, List.all_nil, List.getD_cons_zero, hs,
                Bool.not_false, Bool.true_and, hrq, List.length_nil, decide_true], fun _ => by rw [hrq]; rfl⟩
          | succ k =>
              have h0 : ((List.range (k + 1)).all fun j => ((s :: xs).getD j blankSym2).1) = false := by
                rw [List.range_succ_eq_map, List.all_cons]; simp only [List.getD_cons_zero, hs, Bool.false_and]
              rw [hrq]; exact ⟨by unfold firstBlankAt; rw [h0]; rfl, fun h => by cases h⟩
      | true =>
          have hrq : readQuery ((s :: xs).map toSym) = s.2 :: readQuery (xs.map toSym) := by
            simp only [List.map_cons, toSym, hs, ↓reduceIte, readQuery]
          simp only [countPres, hs, ↓reduceIte, List.length_cons] at hcnt hm
          cases m with
          | zero =>
              rw [hrq]; exact ⟨by simp only [firstBlankAt, List.getD_cons_zero, hs, Bool.not_true, Bool.and_false, List.length_cons]; rfl, fun h => by cases h⟩
          | succ k =>
              obtain ⟨hfb, hword⟩ := ih (by omega) k (by omega)
              have hall_step : ((List.range (k + 1)).all fun j => ((s :: xs).getD j blankSym2).1) =
                  ((List.range k).all fun j => (xs.getD j blankSym2).1) := by
                rw [List.range_succ_eq_map, List.all_cons, List.all_map]; simp only [List.getD_cons_zero, hs, Bool.true_and]; rfl
              have hfb_step : firstBlankAt (s :: xs) (k + 1) = firstBlankAt xs k := by
                unfold firstBlankAt; rw [hall_step]; rfl
              rw [hfb_step, hfb, hrq, List.length_cons]
              refine ⟨by simp only [Nat.succ.injEq], fun hk => ?_⟩
              rw [List.range_succ_eq_map, List.map_cons, List.map_map]
              change s.2 :: (List.range k).map (fun j => (xs.getD j blankSym2).2) = _
              rw [hword (Nat.succ.inj hk)]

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
  suffices (run p A 1 actual).1 = simNextState p curQ wTape.2.1 qTape.2.1 (A (queryWord actual.2.2)) ∧
      simNextState p curQ wTape.2.1 qTape.2.1 (A (queryWord actual.2.2)) ≤ p.length ∧
      SimTapeInv M r (run p A 1 actual).2.1 (applyTapeOps wTape
        (simHasOp p curQ wTape.2.1 qTape.2.1 1) (simHasOp p curQ wTape.2.1 qTape.2.1 2)
        (simHasOp p curQ wTape.2.1 qTape.2.1 3) (simHasOp p curQ wTape.2.1 qTape.2.1 4)
        (simHasOp p curQ wTape.2.1 qTape.2.1 5)) ∧
      SimTapeInv M r (run p A 1 actual).2.2 (applyTapeOps qTape
        (simHasOp p curQ wTape.2.1 qTape.2.1 6) (simHasOp p curQ wTape.2.1 qTape.2.1 7)
        (simHasOp p curQ wTape.2.1 qTape.2.1 8) (simHasOp p curQ wTape.2.1 qTape.2.1 9)
        (simHasOp p curQ wTape.2.1 qTape.2.1 10)) from
    ⟨this.1, this.2.1, this.2.2.1, this.2.2.2, hw_wt⟩
  simp only [run, machine, OracleTapeMachine.lookup, simNextState, simHasOp, cellHasOp, hq_eq, hwH, hqH]
  by_cases hlt : curQ < p.length
  · simp only [hlt, ↓reduceIte]
    rcases (p[curQ]?).bind (fun row => row[3 * Encodable.encode (toSym wTape.2.1) + Encodable.encode (toSym qTape.2.1)]?) with _ | ⟨qF, qT, op⟩
    · simp only [applyTapeOps, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hq_eq, hcur, simStay_inv hw_inv, simStay_inv hq_inv⟩
    · dsimp only
      by_cases h0 : op = 0
      · subst h0; simp only [↓reduceIte, Nat.reduceEqDiff, and_false, decide_false, applyTapeOps, Bool.false_eq_true]
        exact ⟨hq_eq, hcur, simStay_inv hw_inv, simStay_inv hq_inv⟩
      simp only [h0, ↓reduceIte]
      by_cases h11 : op = 11
      · subst h11; simp only [↓reduceIte, Nat.reduceEqDiff, and_false, decide_false, applyTapeOps, Bool.false_eq_true]
        by_cases hv : qF < p.length ∧ qT < p.length
        · rcases hv with ⟨hF, hT⟩
          simp only [hF, hT, and_self, ↓reduceIte]
          cases A (queryWord actual.2.2) <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
            exact ⟨trivial, by omega, simStay_inv hw_inv, simStay_inv hq_inv⟩
        · simp only [hv, ↓reduceIte]
          exact ⟨hq_eq, hcur, simStay_inv hw_inv, simStay_inv hq_inv⟩
      simp only [h11, ↓reduceIte]
      by_cases hv : qF < p.length
      · simp only [hv, true_and, ↓reduceIte]
        by_cases hop : 1 ≤ op ∧ op ≤ 10
        · simp only [hop, and_self, ↓reduceIte]
          have hqF : qF ≤ p.length := Nat.le_of_lt hv
          have hc : op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 4 ∨ op = 5 ∨ op = 6 ∨ op = 7 ∨ op = 8 ∨ op = 9 ∨ op = 10 := by omega
          rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp only [ordinary, BinaryMachine.action, applyTapeOps, Option.map_some, Nat.reduceLeDiff,
              Nat.reduceSub, Nat.reduceEqDiff, decide_true, decide_false,
              Bool.false_eq_true, ↓reduceIte]
          · exact ⟨trivial, hqF, simLeft_inv hw_inv, simStay_inv hq_inv⟩
          · exact ⟨trivial, hqF, simRight_inv hw_inv, simStay_inv hq_inv⟩
          · exact ⟨trivial, hqF, simWrite_inv (false, false) hw_inv, simStay_inv hq_inv⟩
          · exact ⟨trivial, hqF, simWrite_inv (true, false) hw_inv, simStay_inv hq_inv⟩
          · exact ⟨trivial, hqF, simWrite_inv (true, true) hw_inv, simStay_inv hq_inv⟩
          · exact ⟨trivial, hqF, simStay_inv hw_inv, simLeft_inv hq_inv⟩
          · exact ⟨trivial, hqF, simStay_inv hw_inv, simRight_inv hq_inv⟩
          · exact ⟨trivial, hqF, simStay_inv hw_inv, simWrite_inv (false, false) hq_inv⟩
          · exact ⟨trivial, hqF, simStay_inv hw_inv, simWrite_inv (true, false) hq_inv⟩
          · exact ⟨trivial, hqF, simStay_inv hw_inv, simWrite_inv (true, true) hq_inv⟩
        · have hno : op ≠ 1 ∧ op ≠ 2 ∧ op ≠ 3 ∧ op ≠ 4 ∧ op ≠ 5 ∧ op ≠ 6 ∧ op ≠ 7 ∧ op ≠ 8 ∧ op ≠ 9 ∧ op ≠ 10 := by omega
          simp only [hop, hord_none op h0 hop, hno.1, hno.2.1, hno.2.2.1, hno.2.2.2.1, hno.2.2.2.2.1,
            hno.2.2.2.2.2.1, hno.2.2.2.2.2.2.1, hno.2.2.2.2.2.2.2.1, hno.2.2.2.2.2.2.2.2.1, hno.2.2.2.2.2.2.2.2.2,
            decide_false, ↓reduceIte, applyTapeOps, Bool.false_eq_true]
          exact ⟨hq_eq, hcur, simStay_inv hw_inv, simStay_inv hq_inv⟩
      · simp only [hv, false_and, ↓reduceIte, applyTapeOps]
        exact ⟨hq_eq, hcur, simStay_inv hw_inv, simStay_inv hq_inv⟩
  · simp only [hlt, List.getElem?_eq_none (by omega : p.length ≤ curQ), Option.bind_none, ↓reduceIte,
      applyTapeOps, Bool.false_eq_true]
    exact ⟨hq_eq, hcur, simStay_inv hw_inv, simStay_inv hq_inv⟩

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

private theorem evalGates_suffix (A : Word → Bool) (z : Word) (ext : List Gate) (vs : Word) :
    ∃ sfx, evalGates A z ext vs = vs ++ sfx := by
  induction ext generalizing vs with
  | nil => exact ⟨[], by simp [evalGates]⟩
  | cons g gs ih =>
      obtain ⟨sfx, hsfx⟩ := ih (vs ++ [g.eval A z vs])
      exact ⟨g.eval A z vs :: sfx, by simpa [evalGates, List.append_assoc] using hsfx⟩

private theorem evalGates_length (A : Word → Bool) (z : Word) (gs : List Gate) (vs : Word) :
    (evalGates A z gs vs).length = vs.length + gs.length := by
  induction gs generalizing vs with
  | nil => simp [evalGates]
  | cons g gs ih => simp [evalGates, ih, Nat.add_left_comm, Nat.add_comm]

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

attribute [local irreducible] emitMux emitOracle emitAll emitAny emitList

private theorem getD_lt {α : Type*} {l : List α} {i : Nat} {d : α} (h : i < l.length) :
    l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

private theorem evalWire_getD_range {A : Word → Bool} {z : Word} {gs : List GateT}
    {ws : List Nat} {n : Nat} {f : Nat → Bool}
    (hv : ws.map (evalWire A z gs) = (List.range n).map f) {i : Nat} (hi : i < n) :
    evalWire A z gs (ws.getD i 0) = f i := by
  have hi' : i < ws.length := by have h := congrArg List.length hv; simp only [List.length_map, List.length_range] at h; omega
  rw [getD_lt hi']
  simpa only [List.getElem?_map, List.getElem?_eq_getElem hi', List.getElem?_range hi,
    Option.map_some, Option.some.injEq] using congrArg (·[i]?) hv

private theorem emitList_wire_spec {α : Type*} {vc R B : Nat} {gs₀ : List GateT}
    (hg₀ : GoodBuilder vc R gs₀) (xs : List α)
    (step : List GateT → α → List GateT × Nat)
    {r : List GateT × List Nat} (hr : r = emitList gs₀ xs step)
    (target : (Word → Bool) → Word → α → Bool)
    (hstep : ∀ {g : List GateT} (x : α), x ∈ xs → GoodBuilder vc R g → Extends gs₀ g →
      let r := step g x
      GoodBuilder vc R r.1 ∧ Extends g r.1 ∧ r.1.length ≤ g.length + B ∧
        r.2 < r.1.length ∧ ∀ A z, evalWire A z r.1 r.2 = target A z x) :
    GoodBuilder vc R r.1 ∧ Extends gs₀ r.1 ∧ r.1.length ≤ gs₀.length + B * xs.length ∧
      r.2.length = xs.length ∧ (∀ y ∈ r.2, y < r.1.length) ∧
      ∀ A z, r.2.map (evalWire A z r.1) = xs.map (target A z) :=
  hr ▸ emitList_spec hg₀ xs step (fun n w => w < n) (fun hle hw => Nat.lt_of_lt_of_le hw hle)
    evalWire (fun he hw => evalWire_mono he hw) target hstep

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

attribute [local irreducible] emitSymMux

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

attribute [local irreducible] emitSymListMux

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

attribute [local irreducible] emitTapeMux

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

private theorem symLt_01_of_two_le {n : Nat} (hn : 2 ≤ n) :
    SymLt n (0, 0) ∧ SymLt n (1, 0) ∧ SymLt n (1, 1) :=
  ⟨⟨Nat.lt_of_lt_of_le (by decide) hn, Nat.lt_of_lt_of_le (by decide) hn⟩,
   ⟨hn, Nat.lt_of_lt_of_le (by decide) hn⟩, ⟨hn, hn⟩⟩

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
  have h01 := symLt_01_of_two_le hg.pos
  have hwW (ws : WireSym) (hws : SymLt gs.length ws) : TapeLt gs.length M (wireTapeWrite ws wt) :=
    ⟨hwt.1, hwt.2.1, hwt.2.2.1, hws, hwt.2.2.2.2⟩
  have hts (xs : List WireSym) (hx : xs.length = M) : (xs.tail ++ [(0, 0)]).length = M := by
    rw [List.length_append, List.length_tail, List.length_singleton, hx, Nat.sub_add_cancel hM]
  have hct (s : WireSym) (xs : List WireSym) (hx : xs.length = M) : (s :: xs.take (M - 1)).length = M := by
    rw [List.length_cons, List.length_take, hx, Nat.min_eq_left (Nat.sub_le M 1), Nat.sub_add_cancel hM]
  have hwL : TapeLt gs.length M (wireTapeLeft wt) := by
    dsimp only [wireTapeLeft]; rw [hwt.2.1]
    refine ⟨hts wt.1 hwt.1, hct wt.2.1 wt.2.2 hwt.2.1,
      fun s hs => (List.mem_append.mp hs).elim (fun hm => hwt.2.2.1 s (List.mem_of_mem_tail hm)) fun hm => List.mem_singleton.mp hm ▸ h01.1,
      (by cases h1 : wt.1 with | nil => exact h01.1 | cons hd _ => exact hwt.2.2.1 hd (h1 ▸ List.mem_cons_self)),
      fun s hs => (List.mem_cons.mp hs).elim (· ▸ hwt.2.2.2.1) fun hm => hwt.2.2.2.2 s (List.mem_of_mem_take hm)⟩
  have hwR : TapeLt gs.length M (wireTapeRight wt) := by
    dsimp only [wireTapeRight]; rw [hwt.1]
    refine ⟨hct wt.2.1 wt.1 hwt.1, hts wt.2.2 hwt.2.1,
      fun s hs => (List.mem_cons.mp hs).elim (· ▸ hwt.2.2.2.1) fun hm => hwt.2.2.1 s (List.mem_of_mem_take hm),
      (by cases h2 : wt.2.2 with | nil => exact h01.1 | cons hd _ => exact hwt.2.2.2.2 hd (h2 ▸ List.mem_cons_self)),
      fun s hs => (List.mem_append.mp hs).elim (fun hm => hwt.2.2.2.2 s (List.mem_of_mem_tail hm)) fun hm => List.mem_singleton.mp hm ▸ h01.1⟩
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
    simp only [List.map_append, List.map_tail, List.map_cons, ← List.map_take, List.length_map]
    refine Prod.ext (by simp only [List.map_nil, evalSym, evalWire_zero hg, blankSym2]) (Prod.ext ?_ rfl)
    cases wt.1
    · simp only [List.head?_nil, Option.getD_none, evalSym, evalWire_zero hg]; rfl
    · simp only [List.map_cons, List.head?_cons, Option.getD_some]
  have hevR : evalTape A z gs (wireTapeRight wt) = simRight (evalTape A z gs wt) := by
    unfold evalTape wireTapeRight simRight
    simp only [List.map_append, List.map_tail, List.map_cons, ← List.map_take, List.length_map]
    refine Prod.ext rfl (Prod.ext ?_ (by simp only [List.map_nil, evalSym, evalWire_zero hg, blankSym2]))
    cases wt.2.2
    · simp only [List.head?_nil, Option.getD_none, evalSym, evalWire_zero hg]; rfl
    · simp only [List.map_cons, List.head?_cons, Option.getD_some]
  rw [hv5 A z, evalWire_mono he1234 hfL, evalTape_mono he1234 hwL, hevL,
    hv4 A z, evalWire_mono he123 hfR, evalTape_mono he123 hwR, hevR,
    hv3 A z, evalWire_mono he12 hfWN, evalTape_mono he12 (hwW _ h01.1),
    hv2 A z, evalWire_mono he1 hfWF, evalTape_mono he1 (hwW _ h01.2.1), hv1 A z]
  have hwW_ev (ws : WireSym) : evalTape A z gs (wireTapeWrite ws wt) = simWrite (evalSym A z gs ws) (evalTape A z gs wt) := rfl
  simp only [hwW_ev, evalSym, evalWire_zero hg, evalWire_one hg]; rfl

attribute [local irreducible] wireTapeLeft wireTapeRight wireTapeWrite emitApplyTapeOps

private def emitSymCodeMatches (gs : List GateT) (ws : WireSym) : List GateT × List Nat :=
  let r1 := emitNot gs ws.1
  let r2 := emitNot r1.1 ws.2
  let r3 := emitAnd r2.1 ws.1 r2.2
  let r4 := emitAnd r3.1 ws.1 ws.2
  (r4.1, [r1.2, r3.2, r4.2])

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
    rw [getD_lt (hx.1 ▸ hi)]; exact hx.2 _ (List.getElem_mem _)
  obtain ⟨hgF, heF, hlF, hlenF, hwF, hvF⟩ := emitList_wire_spec (B := 2) hg (List.range ((Q + 1) * 9))
    (fun g idx =>
      let r1 := emitAnd g (stateHot.getD (idx / 9) 0) (wCodes.getD ((idx % 9) / 3) 0)
      emitAnd r1.1 r1.2 (qCodes.getD (idx % 3) 0)) rfl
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

private theorem emitCellGridFromSyms_spec {vc R : Nat} (Q : Nat) {gs : List GateT} (hg : GoodBuilder vc R gs)
    (stateHot : List Nat) (hst : stateHot.length = Q + 1 ∧ ∀ u ∈ stateHot, u < gs.length)
    (wH qH : WireSym) (hwH : SymLt gs.length wH) (hqH : SymLt gs.length qH)
    {r3 : List GateT × List Nat}
    (hr3 : r3 = let r1 := emitSymCodeMatches gs wH; let r2 := emitSymCodeMatches r1.1 qH
      emitCellGrid Q r2.1 stateHot r1.2 r2.2) :
    GoodBuilder vc R r3.1 ∧ Extends gs r3.1 ∧ r3.1.length ≤ gs.length + 18 * (Q + 1) + 8 ∧
      r3.2.length = (Q + 1) * 9 ∧ (∀ u ∈ r3.2, u < r3.1.length) ∧
      ∀ A z curQ, curQ ≤ Q →
        stateHot.map (evalWire A z gs) = (List.range (Q + 1)).map (· == curQ) →
        ∀ idx < (Q + 1) * 9,
          evalWire A z r3.1 (r3.2.getD idx 0) =
            decide (idx = curQ * 9 + 3 * Encodable.encode (toSym (evalSym A z gs wH)) +
              Encodable.encode (toSym (evalSym A z gs qH))) := by
  subst hr3; dsimp only
  obtain ⟨hg1, he1, hl1, hwc_len, hwc_lt, hvwc⟩ := emitSymCodeMatches_spec hg wH hwH
  set r1 := emitSymCodeMatches gs wH
  obtain ⟨hg2, he2, hl2, hqc_len, hqc_lt, hvqc⟩ := emitSymCodeMatches_spec hg1 qH (hqH.mono he1.length_le)
  set r2 := emitSymCodeMatches r1.1 qH
  have he12 := he1.trans he2
  obtain ⟨hg3, he3, hl3, hgr_len, hgr_lt, hvgr⟩ := emitCellGrid_spec Q hg2 stateHot r1.2 r2.2
    ⟨hst.1, fun u hu => Nat.lt_of_lt_of_le (hst.2 u hu) he12.length_le⟩
    ⟨hwc_len, fun u hu => Nat.lt_of_lt_of_le (hwc_lt u hu) he2.length_le⟩ ⟨hqc_len, hqc_lt⟩
  refine ⟨hg3, he12.trans he3, by omega, hgr_len, hgr_lt, fun A z curQ hcur hst_ev idx hidx => ?_⟩
  rw [evalWire_getD_range (hvgr A z) hidx, ← grid_active_at Q hcur _ _ idx hidx]
  have h1 : evalWire A z r2.1 (stateHot.getD (idx / 9) 0) = ((idx / 9) == curQ) := by
    have hq_lt : idx / 9 < stateHot.length := by omega
    rw [evalWire_mono he12 (by rw [getD_lt hq_lt]; exact hst.2 _ (List.getElem_mem hq_lt))]
    exact evalWire_getD_range hst_ev (by omega)
  have h3_get (ws : List Nat) (hws : ws.length = 3) (s : Sym2) (g' : List GateT)
      (hv : ws.map (evalWire A z g') = [symCodeMatch s 0, symCodeMatch s 1, symCodeMatch s 2])
      {c : Nat} (hc : c < 3) : evalWire A z g' (ws.getD c 0) = symCodeMatch s c := by
    rw [getD_lt (hws ▸ hc)]
    have hm := congrArg (·[c]?) hv
    rcases c with _ | _ | _ | c <;> try omega
    all_goals simpa only [List.getElem?_map, List.getElem?_eq_getElem (hws ▸ hc), Option.map_some,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] using hm
  have h2 : evalWire A z r2.1 (r1.2.getD ((idx % 9) / 3) 0) = symCodeMatch (evalSym A z gs wH) ((idx % 9) / 3) := by
    have hc : (idx % 9) / 3 < r1.2.length := by omega
    rw [evalWire_mono he2 (by rw [getD_lt hc]; exact hwc_lt _ (List.getElem_mem hc))]
    exact h3_get r1.2 hwc_len _ r1.1 (hvwc A z) (by omega)
  have h3 : evalWire A z r2.1 (r2.2.getD (idx % 3) 0) = symCodeMatch (evalSym A z gs qH) (idx % 3) := by
    have hm := hvqc A z; rw [evalSym_mono he1 hqH] at hm
    exact h3_get r2.2 hqc_len _ r2.1 hm (by omega)
  rw [h1, h2, h3]

private theorem grid_any_single {n idx₀ : Nat} (hidx₀ : idx₀ < n) {v : Nat → Bool}
    (hv : ∀ idx < n, v idx = decide (idx = idx₀))
    (f : Nat → Bool → Bool) (hf : ∀ idx, f idx false = false) :
    ((List.range n).map fun idx => f idx (v idx)).any id = f idx₀ true := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_map, List.any_eq_true, List.mem_range, Function.comp_apply, id_eq]
  refine ⟨fun ⟨idx, hidx, h⟩ => ?_, fun h => ⟨idx₀, hidx₀, by rw [hv idx₀ hidx₀, decide_eq_true rfl]; exact h⟩⟩
  rw [hv idx hidx] at h
  by_cases heq : idx = idx₀
  · subst heq; rwa [decide_eq_true rfl] at h
  · rw [decide_eq_false heq, hf] at h; cases h

private theorem cellIndex_props (Q curQ wc qc : Nat) (hcur : curQ ≤ Q) (hwc : wc < 3) (hqc : qc < 3) :
    curQ * 9 + 3 * wc + qc < (Q + 1) * 9 ∧ (curQ * 9 + 3 * wc + qc) / 9 = curQ ∧
      (curQ * 9 + 3 * wc + qc) % 9 = 3 * wc + qc ∧
      ((curQ * 9 + 3 * wc + qc) % 9) / 3 = wc ∧ (curQ * 9 + 3 * wc + qc) % 3 = qc := by omega

private theorem emitAcceptFromTable_bound (a0 a3 a4 a5 a6 a7 Q : Nat)
    (h3 : a3 ≤ a0 + 18 * (Q + 1) + 8) (h4 : a4 ≤ a3 + 7 * ((Q + 1) * 9))
    (h5 : a5 = a4 + 4 * ((Q + 1) * 9)) (h6 : a6 = a5 + 1) (h7 : a7 = a6 + 1) :
    a7 ≤ a0 + 12 + 126 * (Q + 1) := by omega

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
  unfold emitAcceptFromTable
  extract_lets accTable nCells r1 r2 r3 r4 r5 r6 r
  dsimp only [r]
  set Q := p.length
  obtain ⟨hg3, he123, hl3, hgr_len, hgr_lt, hgrid⟩ := emitCellGridFromSyms_spec Q hg stateHot hst wH qH hwH hqH (r3 := r3) rfl
  have hgr_get (idx : Nat) (hidx : idx < nCells) : r3.2.getD idx 0 < r3.1.length := by
    rw [getD_lt (hgr_len ▸ hidx)]; exact hgr_lt _ (List.getElem_mem _)
  obtain ⟨hg4, he4, hl4, htm_len, htm_lt, hvtm⟩ := emitList_wire_spec (B := 7) hg3 (List.range nCells)
    (fun g idx => emitMux g (if accTable.getD idx false then 1 else 0) (r3.2.getD idx 0) 0) (r := r4) rfl
    (fun A z idx => if accTable.getD idx false then evalWire A z r3.1 (r3.2.getD idx 0) else false)
    (fun {g} idx hidx hgG heG => by
      have hi : idx < nCells := List.mem_range.mp hidx
      obtain ⟨hg', he', hl', hw', hv'⟩ := emitMux_spec hgG (if accTable.getD idx false then 1 else 0) (r3.2.getD idx 0) 0
      have hc_lt : (if accTable.getD idx false then 1 else 0) < g.length := by
        cases accTable.getD idx false <;> exact Nat.lt_of_lt_of_le (by decide) hgG.pos
      refine ⟨hg', he', Nat.le_of_eq hl', hw', fun A z => ?_⟩
      rw [hv' hc_lt (Nat.lt_of_lt_of_le (hgr_get idx hi) heG.length_le) (Nat.lt_of_lt_of_le (by decide) hgG.pos) A z,
        evalWire_mono heG (hgr_get idx hi), evalWire_zero hgG]
      cases accTable.getD idx false
      · simp only [Bool.false_eq_true, ↓reduceIte, evalWire_zero hgG]
      · simp only [↓reduceIte, evalWire_one hgG])
  obtain ⟨hg5, he5, hl5, hw5, hv5⟩ := emitAny_spec hg4 r4.2
  obtain ⟨hg6, he6, hl6, hw6, hv6⟩ := emitAnd_spec hg5 wH.1 wH.2
  obtain ⟨hg7, he7, hl7, hw7, hv7⟩ := emitAnd_spec hg6 r5.2 r6.2
  have he12345 := he123.trans (he4.trans he5)
  rw [List.length_range] at hl4 htm_len
  dsimp only [nCells] at htm_len
  refine ⟨hg7, he12345.trans (he6.trans he7),
    emitAcceptFromTable_bound gs.length r3.1.length r4.1.length r5.1.length r6.1.length
      (emitAnd r6.1 r5.2 r6.2).1.length Q hl3 hl4 (htm_len ▸ hl5) hl6 hl7,
    hw7, fun A z curQ hcur hst_ev => ?_⟩
  rw [hv7 (Nat.lt_of_lt_of_le hw5 he6.length_le) hw6 A z,
    evalWire_mono he6 hw5, hv5 htm_lt A z, hvtm A z,
    hv6 (Nat.lt_of_lt_of_le hwH.1 he12345.length_le) (Nat.lt_of_lt_of_le hwH.2 he12345.length_le) A z,
    evalWire_mono he12345 hwH.1, evalWire_mono he12345 hwH.2]
  set sw := evalSym A z gs wH; set sq := evalSym A z gs qH
  set wc₀ := Encodable.encode (toSym sw); set qc₀ := Encodable.encode (toSym sq)
  have hwc₀ : wc₀ < 3 := by dsimp [wc₀]; cases toSym sw with | none => decide | some b => cases b <;> decide
  have hqc₀ : qc₀ < 3 := by dsimp [qc₀]; cases toSym sq with | none => decide | some b => cases b <;> decide
  set idx₀ := curQ * 9 + 3 * wc₀ + qc₀
  obtain ⟨hidx₀, hdiv, hmod, _, _⟩ := cellIndex_props Q curQ wc₀ qc₀ hcur hwc₀ hqc₀
  dsimp only [nCells]
  rw [grid_any_single hidx₀ (hgrid A z curQ hcur hst_ev)
    (fun idx b => if accTable.getD idx false then b else false) (fun idx => by split <;> rfl)]
  have hacc : (if accTable.getD idx₀ false = true then true else false) = isAcceptCell p idx₀ := by
    have hidx₀' : idx₀ < (p.length + 1) * 9 := hidx₀
    have h : accTable.getD idx₀ false = isAcceptCell p idx₀ := by
      simp only [accTable, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hidx₀', Option.map_some, Option.getD_some]
    rw [h]; cases isAcceptCell p idx₀ <;> rfl
  rw [hacc]
  unfold isAcceptCell simAcceptNow
  rw [hdiv, hmod]
  by_cases hlt : curQ < p.length
  · simp only [hlt, ↓reduceIte]
    rcases (p[curQ]?).bind (fun row => row[3 * wc₀ + qc₀]?) with _ | ⟨qF, qT, _ | op⟩ <;>
      simp only [evalSym, Bool.false_and, Bool.true_and, sw]
  · simp only [hlt, List.getElem?_eq_none (Nat.not_lt.mp hlt), Option.bind_none, ↓reduceIte, Bool.false_and]

attribute [local irreducible] emitAcceptFromTable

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
  have hwSeq_lt : ∀ j < T, SymLt gs.length (wSeq.getD j (0, 0)) := fun j hj => by
    have hj' : j < wSeq.length := hwSeq_len ▸ hj
    rw [getD_lt hj']
    rcases List.mem_cons.mp (List.mem_of_mem_take (List.getElem_mem hj')) with heq | hm
    · exact heq ▸ hqt.2.2.2.1
    · exact hqt.2.2.2.2 _ hm
  obtain ⟨hg1, he1, hl1, htm_len, htm_lt, hvtm⟩ := emitList_wire_spec (B := T + 5) hg (List.range T)
    (fun g m =>
      let s1 := emitAll g ((List.range m).map fun j => (wSeq.getD j (0, 0)).1)
      let s2 := emitNot s1.1 (wSeq.getD m (0, 0)).1
      let s3 := emitAnd s2.1 s1.2 s2.2
      let s4 := emitOracle s3.1 ((List.range m).map fun j => (wSeq.getD j (0, 0)).2)
      emitAnd s4.1 s3.2 s4.2) rfl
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

attribute [local irreducible] emitOracleMux

private theorem emitLeadsLoop_spec {vc R : Nat} (Q : Nat) (leadsTable : List (List Nat))
    {gs : List GateT} (hg : GoodBuilder vc R gs) (gridW : List Nat) (oAns noAns : Nat)
    (hgr : ∀ idx < (Q + 1) * 9, gridW.getD idx 0 < gs.length)
    (ho : oAns < gs.length) (hno : noAns < gs.length)
    (hno_ev : ∀ A z, evalWire A z gs noAns = !evalWire A z gs oAns)
    {r : List GateT × List Nat} :
    let step := fun (g : List GateT) (target : Nat) =>
      let rt := emitList g (List.range ((Q + 1) * 9)) fun gC idx =>
        let mode := (leadsTable.getD target []).getD idx 0
        if mode = 1 then emitAnd gC (gridW.getD idx 0) 1
        else if mode = 2 then emitAnd gC (gridW.getD idx 0) noAns
        else if mode = 3 then emitAnd gC (gridW.getD idx 0) oAns
        else emitAnd gC 0 0
      emitAny rt.1 rt.2
    r = emitList gs (List.range (Q + 1)) step →
    let tgt := fun (A : Word → Bool) (z : Word) (target : Nat) =>
      ((List.range ((Q + 1) * 9)).map fun idx =>
        let cellB := evalWire A z gs (gridW.getD idx 0)
        let mode := (leadsTable.getD target []).getD idx 0
        if mode = 1 then cellB
        else if mode = 2 then cellB && !evalWire A z gs oAns
        else if mode = 3 then cellB && evalWire A z gs oAns
        else false).any id
    GoodBuilder vc R r.1 ∧ Extends gs r.1 ∧ r.1.length ≤ gs.length + 45 * (Q + 1) ^ 2 ∧
      r.2.length = Q + 1 ∧ (∀ u ∈ r.2, u < r.1.length) ∧
      ∀ A z, r.2.map (evalWire A z r.1) = (List.range (Q + 1)).map (tgt A z) := by
  extract_lets step tgt; intro hr; subst hr
  obtain ⟨hg6, he6, hl6, hlen6, hlt6, hv6⟩ := emitList_wire_spec (B := 5 * ((Q + 1) * 9)) hg (List.range (Q + 1))
    step rfl tgt (fun {g} target _ hgG heG => by
      dsimp only [step, tgt]
      let inner := fun (gC : List GateT) (idx : Nat) =>
        let mode := (leadsTable.getD target []).getD idx 0
        if mode = 1 then emitAnd gC (gridW.getD idx 0) 1 else if mode = 2 then emitAnd gC (gridW.getD idx 0) noAns
        else if mode = 3 then emitAnd gC (gridW.getD idx 0) oAns else emitAnd gC 0 0
      let iTgt := fun (A : Word → Bool) (z : Word) (idx : Nat) =>
        let cellB := evalWire A z gs (gridW.getD idx 0); let mode := (leadsTable.getD target []).getD idx 0
        if mode = 1 then cellB else if mode = 2 then cellB && !evalWire A z gs oAns
        else if mode = 3 then cellB && evalWire A z gs oAns else false
      obtain ⟨hgT, heT, hlT, ht_len, ht_lt, hvt⟩ := emitList_wire_spec (B := 1) hgG (List.range ((Q + 1) * 9))
        inner rfl iTgt (fun {gC} idx hidx hgC heC => by
          dsimp only [inner, iTgt]
          have hi : idx < (Q + 1) * 9 := List.mem_range.mp hidx
          have heGC := heG.trans heC
          have hcC := Nat.lt_of_lt_of_le (hgr idx hi) heGC.length_le
          set mode := (leadsTable.getD target []).getD idx 0
          by_cases m1 : mode = 1
          · simp only [m1, ↓reduceIte]
            obtain ⟨hg', he', hl', hw', hv'⟩ := emitAnd_spec hgC (gridW.getD idx 0) 1
            exact ⟨hg', he', by omega, hw', fun A z => by
              rw [hv' hcC (by have := hgC.pos; omega) A z, evalWire_one hgC, Bool.and_true, evalWire_mono heGC (hgr idx hi)]⟩
          · simp only [m1, ↓reduceIte]
            by_cases m2 : mode = 2
            · simp only [m2, ↓reduceIte]
              obtain ⟨hg', he', hl', hw', hv'⟩ := emitAnd_spec hgC (gridW.getD idx 0) noAns
              exact ⟨hg', he', by omega, hw', fun A z => by
                rw [hv' hcC (Nat.lt_of_lt_of_le hno heGC.length_le) A z, evalWire_mono heGC (hgr idx hi),
                  evalWire_mono heGC hno, hno_ev A z]⟩
            · simp only [m2, ↓reduceIte]
              by_cases m3 : mode = 3
              · simp only [m3, ↓reduceIte]
                obtain ⟨hg', he', hl', hw', hv'⟩ := emitAnd_spec hgC (gridW.getD idx 0) oAns
                exact ⟨hg', he', by omega, hw', fun A z => by
                  rw [hv' hcC (Nat.lt_of_lt_of_le ho heGC.length_le) A z, evalWire_mono heGC (hgr idx hi),
                    evalWire_mono heGC ho]⟩
              · simp only [m3, ↓reduceIte]
                obtain ⟨hg', he', hl', hw', hv'⟩ := emitAnd_spec hgC 0 0
                exact ⟨hg', he', by omega, hw', fun A z => by
                  rw [hv' (by have := hgC.pos; omega) (by have := hgC.pos; omega) A z, evalWire_zero hgC]; rfl⟩)
      set rt := emitList g (List.range ((Q + 1) * 9)) inner
      obtain ⟨hgA, heA, hlA, hwA, hvA⟩ := emitAny_spec hgT rt.2
      rw [ht_len, List.length_range] at hlA; rw [List.length_range] at hlT
      exact ⟨hgA, heT.trans heA, by omega, hwA, fun A z => by rw [hvA ht_lt A z, hvt A z]⟩)
  have hmul : 5 * ((Q + 1) * 9) * (Q + 1) = 45 * (Q + 1) ^ 2 := by
    rw [Nat.pow_two]; simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  rw [List.length_range, hmul] at hl6
  exact ⟨hg6, he6, hl6, by simpa only [List.length_range] using hlen6, hlt6, hv6⟩

private theorem emitOpsLoop_spec {vc R : Nat} (Q : Nat) (opTable : List (List Bool))
    {gs₀ gs : List GateT} (he0 : Extends gs₀ gs) (hg : GoodBuilder vc R gs) (gridW : List Nat)
    (hgr : ∀ idx < (Q + 1) * 9, gridW.getD idx 0 < gs₀.length) {r : List GateT × List Nat} :
    let step := fun (g : List GateT) (opIdx : Nat) =>
      let rt := emitList g (List.range ((Q + 1) * 9)) fun gC idx =>
        if (opTable.getD opIdx []).getD idx false then emitAnd gC (gridW.getD idx 0) 1 else emitAnd gC 0 0
      emitAny rt.1 rt.2
    r = emitList gs (List.range 10) step →
    let tgt := fun (A : Word → Bool) (z : Word) (opIdx : Nat) =>
      ((List.range ((Q + 1) * 9)).map fun idx =>
        if (opTable.getD opIdx []).getD idx false then evalWire A z gs₀ (gridW.getD idx 0) else false).any id
    GoodBuilder vc R r.1 ∧ Extends gs r.1 ∧ r.1.length ≤ gs.length + 450 * (Q + 1) ∧
      r.2.length = 10 ∧ (∀ u ∈ r.2, u < r.1.length) ∧
      ∀ A z, r.2.map (evalWire A z r.1) = (List.range 10).map (tgt A z) := by
  extract_lets step tgt; intro hr; subst hr
  obtain ⟨hg7, he7, hl7, hlen7, hlt7, hv7⟩ := emitList_wire_spec (B := 5 * ((Q + 1) * 9)) hg (List.range 10)
    step rfl tgt (fun {g} opIdx _ hgG heG => by
      dsimp only [step, tgt]
      let inner := fun (gC : List GateT) (idx : Nat) =>
        if (opTable.getD opIdx []).getD idx false then emitAnd gC (gridW.getD idx 0) 1 else emitAnd gC 0 0
      let iTgt := fun (A : Word → Bool) (z : Word) (idx : Nat) =>
        if (opTable.getD opIdx []).getD idx false then evalWire A z gs₀ (gridW.getD idx 0) else false
      obtain ⟨hgT, heT, hlT, ht_len, ht_lt, hvt⟩ := emitList_wire_spec (B := 1) hgG (List.range ((Q + 1) * 9))
        inner rfl iTgt (fun {gC} idx hidx hgC heC => by
          dsimp only [inner, iTgt]
          have hi : idx < (Q + 1) * 9 := List.mem_range.mp hidx
          have heAll := he0.trans (heG.trans heC)
          by_cases hb : (opTable.getD opIdx []).getD idx false
          · simp only [hb, ↓reduceIte]
            obtain ⟨hg', he', hl', hw', hv'⟩ := emitAnd_spec hgC (gridW.getD idx 0) 1
            exact ⟨hg', he', by omega, hw', fun A z => by
              rw [hv' (Nat.lt_of_lt_of_le (hgr idx hi) heAll.length_le) (by have := hgC.pos; omega) A z,
                evalWire_one hgC, Bool.and_true, evalWire_mono heAll (hgr idx hi)]⟩
          · simp only [hb, Bool.false_eq_true, ↓reduceIte]
            obtain ⟨hg', he', hl', hw', hv'⟩ := emitAnd_spec hgC 0 0
            exact ⟨hg', he', by omega, hw', fun A z => by
              rw [hv' (by have := hgC.pos; omega) (by have := hgC.pos; omega) A z, evalWire_zero hgC]; rfl⟩)
      set rt := emitList g (List.range ((Q + 1) * 9)) inner
      obtain ⟨hgA, heA, hlA, hwA, hvA⟩ := emitAny_spec hgT rt.2
      rw [ht_len, List.length_range] at hlA; rw [List.length_range] at hlT
      exact ⟨hgA, heT.trans heA, by omega, hwA, fun A z => by rw [hvA ht_lt A z, hvt A z]⟩)
  have hmul : 5 * ((Q + 1) * 9) * 10 = 450 * (Q + 1) := by
    simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  rw [List.length_range, hmul] at hl7
  exact ⟨hg7, he7, hl7, by simpa only [List.length_range] using hlen7, hlt7, hv7⟩

private theorem emitTableauStep_bound (a0 a3 a4 a5 a6 a7 a8 a9 Q M T : Nat)
    (h3 : a3 ≤ a0 + 18 * (Q + 1) + 8) (h4 : a4 ≤ a3 + (T + 5) * T + 4 * T)
    (h5 : a5 = a4 + 1) (h6 : a6 ≤ a5 + 45 * (Q + 1) ^ 2)
    (h7 : a7 ≤ a6 + 450 * (Q + 1)) (h8 : a8 ≤ a7 + 140 * M + 70) (h9 : a9 ≤ a8 + 140 * M + 70) :
    a9 ≤ a0 + 60 * (Q + 1) ^ 2 + 500 * (Q + 1) + 280 * M + (T + 9) * T + 200 := by
  have hmul : (T + 5) * T + 4 * T = (T + 9) * T := by rw [← Nat.add_mul, Nat.add_assoc]
  omega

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
  unfold emitTableauStepFromTables
  extract_lets Q leadsTable opTable nCells stateHot wTape qTape r1 r2 r3 r4 r5 r6 r7 r8 r9 r
  dsimp only [r]
  obtain ⟨hg3, he123, hl3, hgr_len, hgr_lt, hgrid⟩ := emitCellGridFromSyms_spec Q hg wst.1 ⟨hwst.1, hwst.2.1⟩
    wst.2.1.2.1 wst.2.2.2.1 hwst.2.2.1.2.2.2.1 hwst.2.2.2.2.2.2.1 (r3 := r3) rfl
  obtain ⟨hg4, he4, hl4, hw_oAns, hv_oAns⟩ := emitOracleMux_spec hTR hMT hg3 wst.2.2 (hwst.2.2.2.mono he123.length_le)
  obtain ⟨hg5, he5, hl5, hw_noAns, hv_noAns⟩ := emitNot_spec hg4 r4.2
  have he45 := he4.trans he5
  have hgr_get5 (idx : Nat) (hidx : idx < nCells) : r3.2.getD idx 0 < r5.1.length := by
    rw [getD_lt (hgr_len ▸ hidx)]; exact Nat.lt_of_lt_of_le (hgr_lt _ (List.getElem_mem _)) he45.length_le
  have hoAns5 : r4.2 < r5.1.length := Nat.lt_of_lt_of_le hw_oAns he5.length_le
  obtain ⟨hg6, he6, hl6, hns_len, hns_lt, hvns⟩ := emitLeadsLoop_spec Q leadsTable hg5 r3.2 r4.2 r5.2
    hgr_get5 hoAns5 hw_noAns (fun A z => by rw [hv_noAns hw_oAns A z, evalWire_mono he5 hw_oAns]) (r := r6) rfl
  obtain ⟨hg7, he7, hl7, hop_len, hop_lt, hvop⟩ := emitOpsLoop_spec Q opTable he6 hg6 r3.2 hgr_get5 (r := r7) rfl
  have hop_get (k : Nat) (hk : k < 10) : r7.2.getD k 0 < r7.1.length := by
    rw [getD_lt (hop_len ▸ hk)]; exact hop_lt _ (List.getElem_mem _)
  have heTo7 := he123.trans (he45.trans (he6.trans he7))
  obtain ⟨hg8, he8, hl8, hwt8, hv8⟩ := emitApplyTapeOps_spec hM hg7 wst.2.1 (hwst.2.2.1.mono heTo7.length_le)
    (hop_get 0 (by decide)) (hop_get 1 (by decide)) (hop_get 2 (by decide))
    (hop_get 3 (by decide)) (hop_get 4 (by decide))
  have heTo8 := heTo7.trans he8
  obtain ⟨hg9, he9, hl9, hqt9, hv9⟩ := emitApplyTapeOps_spec hM hg8 wst.2.2 (hwst.2.2.2.mono heTo8.length_le)
    (Nat.lt_of_lt_of_le (hop_get 5 (by decide)) he8.length_le)
    (Nat.lt_of_lt_of_le (hop_get 6 (by decide)) he8.length_le)
    (Nat.lt_of_lt_of_le (hop_get 7 (by decide)) he8.length_le)
    (Nat.lt_of_lt_of_le (hop_get 8 (by decide)) he8.length_le)
    (Nat.lt_of_lt_of_le (hop_get 9 (by decide)) he8.length_le)
  refine ⟨hg9, heTo8.trans he9,
    emitTableauStep_bound gs.length r3.1.length r4.1.length r5.1.length r6.1.length r7.1.length r8.1.length r9.1.length
      Q M T hl3 hl4 hl5 hl6 hl7 hl8 hl9,
    ⟨hns_len, fun u hu => Nat.lt_of_lt_of_le (hns_lt u hu) (he7.trans (he8.trans he9)).length_le,
      hwt8.mono he9.length_le, hqt9⟩, ?_⟩
  · intro A z actual curQ rem hq_eq hcur hst_ev hw_inv hq_inv hweight
    set wT0 := evalTape A z gs wst.2.1; set qT0 := evalTape A z gs wst.2.2
    set sw := wT0.2.1; set sq := qT0.2.1
    have hsim := simStep_matches_run p A hq_eq hcur hw_inv hq_inv
    have hgrid_ev : ∀ idx < nCells,
        evalWire A z r5.1 (r3.2.getD idx 0) =
          decide (idx = curQ * 9 + 3 * Encodable.encode (toSym sw) + Encodable.encode (toSym sq)) := fun idx hidx => by
      rw [evalWire_mono he45 (by rw [getD_lt (hgr_len ▸ hidx)]; exact hgr_lt _ (List.getElem_mem _))]
      exact hgrid A z curQ hcur hst_ev idx hidx
    have hoAns_ev : evalWire A z r5.1 r4.2 = A (queryWord actual.2.2) := by
      rw [evalWire_mono he5 hw_oAns]
      have hqt_eq := evalTape_mono (A := A) (z := z) he123 hwst.2.2.2
      exact hv_oAns A z actual.2.2 (hqt_eq ▸ hq_inv.2.2.2.1) (hqt_eq.symm ▸ hweight)
    set wc₀ := Encodable.encode (toSym sw); set qc₀ := Encodable.encode (toSym sq)
    have hwc₀ : wc₀ < 3 := by dsimp [wc₀]; cases toSym sw with | none => decide | some b => cases b <;> decide
    have hqc₀ : qc₀ < 3 := by dsimp [qc₀]; cases toSym sq with | none => decide | some b => cases b <;> decide
    set idx₀ := curQ * 9 + 3 * wc₀ + qc₀
    obtain ⟨hidx₀, hdiv0, _, hwc0, hqc0⟩ := cellIndex_props Q curQ wc₀ qc₀ hcur hwc₀ hqc₀
    have hns_ev : r6.2.map (evalWire A z r9.1) =
        (List.range (Q + 1)).map (· == (simStep p curQ wT0 qT0 (A (queryWord actual.2.2))).1) := by
      rw [List.map_congr_left fun u hu => evalWire_mono (he7.trans (he8.trans he9)) (hns_lt u hu), hvns A z]
      refine List.map_congr_left fun target htarget => ?_
      dsimp only
      have ht_lt : target < Q + 1 := List.mem_range.mp htarget
      have hleads_row : leadsTable.getD target [] =
          (List.range nCells).map fun idx => cellLeadsToState p (idx / 9) ((idx % 9) / 3) (idx % 3) target := by
        simp only [leadsTable, nCells, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ht_lt, Option.map_some, Option.getD_some]
      rw [hleads_row, hoAns_ev]
      set bO := A (queryWord actual.2.2)
      rw [grid_any_single hidx₀ hgrid_ev (fun idx b =>
        let mode := ((List.range nCells).map fun i => cellLeadsToState p (i / 9) ((i % 9) / 3) (i % 3) target).getD idx 0
        if mode = 1 then b else if mode = 2 then b && !bO else if mode = 3 then b && bO else false)
        (fun idx => by dsimp only; split_ifs <;> rfl)]
      dsimp only [simStep]
      have hmd : ((List.range nCells).map fun i => cellLeadsToState p (i / 9) ((i % 9) / 3) (i % 3) target).getD
            (curQ * 9 + 3 * wc₀ + qc₀) 0 =
          cellLeadsToState p curQ wc₀ qc₀ target := by
        simp only [nCells, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hidx₀,
          Option.map_some, Option.getD_some, hdiv0, hwc0, hqc0]
      simp only [hmd, Bool.true_and]
      exact cellLeadsToState_spec p curQ sw sq bO target
    have hop_ev (k : Nat) (hk : k < 10) : evalWire A z r7.1 (r7.2.getD k 0) = simHasOp p curQ sw sq (k + 1) := by
      rw [evalWire_getD_range (hvop A z) hk]; dsimp only
      have hrow : opTable.getD k [] =
          (List.range nCells).map fun idx => cellHasOp p (idx / 9) ((idx % 9) / 3) (idx % 3) (k + 1) := by
        simp only [opTable, nCells, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk, Option.map_some, Option.getD_some]
      rw [hrow, grid_any_single hidx₀ hgrid_ev (fun idx b =>
        if ((List.range nCells).map fun i => cellHasOp p (i / 9) ((i % 9) / 3) (i % 3) (k + 1)).getD idx false = true
        then b else false) (fun idx => by split_ifs <;> rfl)]
      have hco : ((List.range nCells).map fun i => cellHasOp p (i / 9) ((i % 9) / 3) (i % 3) (k + 1)).getD idx₀ false =
          simHasOp p curQ sw sq (k + 1) := by
        simp only [idx₀, nCells, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hidx₀,
          Option.map_some, Option.getD_some, hdiv0, hwc0, hqc0, simHasOp, wc₀, qc₀]
      rw [hco]; cases simHasOp p curQ sw sq (k + 1) <;> rfl
    have hwT'_ev : evalTape A z r9.1 r8.2 = (simStep p curQ wT0 qT0 (A (queryWord actual.2.2))).2.1 := by
      rw [evalTape_mono he9 hwt8, hv8 A z, evalTape_mono heTo7 hwst.2.2.1,
        hop_ev 0 (by decide), hop_ev 1 (by decide), hop_ev 2 (by decide), hop_ev 3 (by decide), hop_ev 4 (by decide)]; rfl
    have hqT'_ev : evalTape A z r9.1 r9.2 = (simStep p curQ wT0 qT0 (A (queryWord actual.2.2))).2.2 := by
      rw [hv9 A z, evalTape_mono heTo8 hwst.2.2.2,
        evalWire_mono he8 (hop_get 5 (by decide)), evalWire_mono he8 (hop_get 6 (by decide)),
        evalWire_mono he8 (hop_get 7 (by decide)), evalWire_mono he8 (hop_get 8 (by decide)),
        evalWire_mono he8 (hop_get 9 (by decide)),
        hop_ev 5 (by decide), hop_ev 6 (by decide), hop_ev 7 (by decide), hop_ev 8 (by decide), hop_ev 9 (by decide)]; rfl
    rw [← hsim.1] at hns_ev
    rw [hwT'_ev, hqT'_ev]
    exact ⟨hsim.1.symm ▸ hsim.2.1, hns_ev, hsim.2.2.1, hsim.2.2.2.1, hsim.2.2.2.2⟩

attribute [local irreducible] emitTableauStepFromTables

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
          rcases tag with _ | _ | _ | _ | _ | _ | tag
          · change 3 ≤ _; omega
          · change 3 ≤ _; omega
          · have hi : i < vc := of_decide_eq_true hval_k
            change (unary i).length + 3 ≤ _; rw [unary_length]; omega
          · have hi : i < k := of_decide_eq_true hval_k
            change (unary i).length + 3 ≤ _; rw [unary_length]; omega
          · have h4 : i < k ∧ j < k := of_decide_eq_true hval_k
            change (unary i ++ unary j).length + 3 ≤ _; rw [List.length_append, unary_length, unary_length]; omega
          · have h5 : us.length ≤ R := horacle (5, i, j, us) (hgk ▸ List.getElem_mem hk_lt) rfl
            rw [show (toGate (5, i, j, us)).valid vc k = us.all (fun u => decide (u < k)) from rfl, List.all_eq_true] at hval_k
            have hf := fields_length_le (N := gs.length) fun u hu => by have := of_decide_eq_true (hval_k u hu); omega
            have hmul := Nat.mul_le_mul_right (gs.length + 1) (show us.length ≤ R + 2 by omega)
            have hcomb : us.length + (fields us).length ≤ us.length * (gs.length + 1) := by
              rw [Nat.mul_add, Nat.mul_one, Nat.add_comm (us.length * gs.length)]; omega
            change (unary us.length ++ fields us).length + 3 ≤ _; rw [List.length_append, unary_length]; omega
          · have hfal : toGate (tag + 6, i, j, us) = .falsum := by
              simp only [toGate, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
                show tag + 6 ≠ 1 by omega, show tag + 6 ≠ 2 by omega, show tag + 6 ≠ 3 by omega,
                show tag + 6 ≠ 4 by omega, show tag + 6 ≠ 5 by omega]
            rw [hfal]; change 3 ≤ _; omega
        rw [Nat.succ_mul]
        exact Nat.add_le_add hprev hgate_le
  have hfin := hsum gs.length (Nat.le_refl _)
  rwa [List.take_length] at hfin

private def tableauStepCost (Q M T : Nat) : Nat :=
  60 * (Q + 1) ^ 2 + 626 * (Q + 1) + 280 * M + (T + 9) * T + 212

private theorem tableauIter_step_len (a0 a1 a2 a3 k Q M T : Nat)
    (h1 : a1 ≤ a0 + k * tableauStepCost Q M T) (h2 : a2 ≤ a1 + 12 + 126 * (Q + 1))
    (h3 : a3 ≤ a2 + 60 * (Q + 1) ^ 2 + 500 * (Q + 1) + 280 * M + (T + 9) * T + 200) :
    a3 ≤ a0 + (k + 1) * tableauStepCost Q M T := by
  dsimp only [tableauStepCost] at h1 ⊢; rw [Nat.succ_mul]; omega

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
      have hk_lt : k < T := hk
      rw [Function.iterate_succ_apply']
      obtain ⟨hg_s, he_s, hl_s, hwst_s, hlen_s, hlt_s, hsem_s⟩ := ih (Nat.le_of_lt hk)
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
      refine ⟨hgN, he_s.trans heAN,
        tableauIter_step_len gs₀.length st.1.length rAcc.1.length rNext.1.length k Q M T hl_s hlA hlN,
        hwstN, by simp [hlen_s], ?_, ?_⟩
      · intro u hu; rcases List.mem_append.mp hu with hm | hm
        · exact Nat.lt_of_lt_of_le (hlt_s u hm) heAN.length_le
        · simp at hm; subst hm; exact Nat.lt_of_lt_of_le hwA heN.length_le
      · intro A z actual₀ hq₀ hst₀ hw₀ hq_inv₀ hwt₀
        obtain ⟨hq_k, hst_k, hw_k, hq_inv_k, hwt_k, hprev⟩ := hsem_s A z actual₀ hq₀ hst₀ hw₀ hq_inv₀ hwt₀
        set cfg_k := run p A k actual₀
        have hrem_eq : T - k = (T - (k + 1)) + 1 := by
          rw [Nat.sub_succ]; exact (Nat.sub_add_cancel (Nat.sub_pos_of_lt hk_lt)).symm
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
        refine ⟨hq_next, hst_next, hw_next, hq_next_inv,
          Nat.le_trans (hqT_A ▸ hwt_next) (Nat.succ_le_succ hwt_k), ?_⟩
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

attribute [local irreducible] tableauIterStep

private theorem emitSelLoop_spec {vc W P T c_V k_V : Nat} {gs : List GateT}
    (hg : GoodBuilder vc T gs) (hT : T = c_V * (P + W + 1) ^ k_V)
    (r2w accWires : List Nat)
    (hr2 : ∀ i < W, r2w.getD i 0 < gs.length)
    (hacc : ∀ t ≤ T, accWires.getD t 0 < gs.length) {r : List GateT × List Nat} :
    let step := fun (g : List GateT) (L : Nat) =>
      let rSel :=
        if W = 0 then emitAnd g 1 1
        else if L = 0 then emitNot g (r2w.getD 0 0)
        else if L < W then let gn := emitNot g (r2w.getD L 0); emitAnd gn.1 (r2w.getD (L - 1) 0) gn.2
        else emitAnd g (r2w.getD (W - 1) 0) 1
      emitAnd rSel.1 rSel.2 (accWires.getD (c_V * (P + L + 1) ^ k_V) 0)
    r = emitList gs (List.range (W + 1)) step →
    let tgt := fun (A : Word → Bool) (z : Word) (L : Nat) =>
      (if W = 0 then true
       else if L = 0 then !evalWire A z gs (r2w.getD 0 0)
       else if L < W then evalWire A z gs (r2w.getD (L - 1) 0) && !evalWire A z gs (r2w.getD L 0)
       else evalWire A z gs (r2w.getD (W - 1) 0)) &&
      evalWire A z gs (accWires.getD (c_V * (P + L + 1) ^ k_V) 0)
    GoodBuilder vc T r.1 ∧ Extends gs r.1 ∧ r.1.length ≤ gs.length + 3 * (W + 1) ∧
      r.2.length = W + 1 ∧ (∀ u ∈ r.2, u < r.1.length) ∧
      ∀ A z, r.2.map (evalWire A z r.1) = (List.range (W + 1)).map (tgt A z) := by
  extract_lets step tgt; intro hr; subst hr
  obtain ⟨hg7, he7, hl7, hlen7, hlt7, hv7⟩ := emitList_wire_spec (B := 3) hg (List.range (W + 1))
    step rfl tgt (fun {g} L hL_mem hgG heG => by
      dsimp only [step, tgt]
      have hLW : L ≤ W := Nat.le_of_lt_succ (List.mem_range.mp hL_mem)
      have hacc_lt := hacc (c_V * (P + L + 1) ^ k_V)
        (hT ▸ Nat.mul_le_mul_left c_V (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add_left hLW P) 1) k_V))
      have hLt (i : Nat) (hi : i < W) : r2w.getD i 0 < g.length := Nat.lt_of_lt_of_le (hr2 i hi) heG.length_le
      set selG :=
        if W = 0 then emitAnd g 1 1 else if L = 0 then emitNot g (r2w.getD 0 0)
        else if L < W then let gn := emitNot g (r2w.getD L 0); emitAnd gn.1 (r2w.getD (L - 1) 0) gn.2
        else emitAnd g (r2w.getD (W - 1) 0) 1
      have hSel :
          GoodBuilder vc T selG.1 ∧ Extends g selG.1 ∧ selG.1.length ≤ g.length + 2 ∧ selG.2 < selG.1.length ∧
            ∀ A z, evalWire A z selG.1 selG.2 =
              (if W = 0 then true else if L = 0 then !evalWire A z gs (r2w.getD 0 0)
               else if L < W then evalWire A z gs (r2w.getD (L - 1) 0) && !evalWire A z gs (r2w.getD L 0)
               else evalWire A z gs (r2w.getD (W - 1) 0)) := by
        dsimp only [selG]
        by_cases hW : W = 0
        · simp only [hW, ↓reduceIte]
          obtain ⟨hgS, heS, hlS, hwS, hvS⟩ := emitAnd_spec hgG 1 1
          have h1 : 1 < g.length := Nat.lt_of_lt_of_le (by decide) hgG.pos
          exact ⟨hgS, heS, hlS ▸ Nat.add_le_add_left (by decide : 1 ≤ 2) _, hwS, fun A z => by rw [hvS h1 h1 A z, evalWire_one hgG]; rfl⟩
        · simp only [hW, ↓reduceIte]
          have hWpos : 0 < W := Nat.pos_of_ne_zero hW
          by_cases h0 : L = 0
          · simp only [h0, ↓reduceIte]
            obtain ⟨hgS, heS, hlS, hwS, hvS⟩ := emitNot_spec hgG (r2w.getD 0 0)
            exact ⟨hgS, heS, hlS ▸ Nat.add_le_add_left (by decide : 1 ≤ 2) _, hwS,
              fun A z => by rw [hvS (hLt 0 hWpos) A z, evalWire_mono heG (hr2 0 hWpos)]⟩
          · simp only [h0, ↓reduceIte]
            by_cases hlt : L < W
            · simp only [hlt, ↓reduceIte]
              obtain ⟨hgN1, heN1, hlN1, hwN1, hvN1⟩ := emitNot_spec hgG (r2w.getD L 0)
              obtain ⟨hgA2, heA2, hlA2, hwA2, hvA2⟩ := emitAnd_spec hgN1 (r2w.getD (L - 1) 0) (emitNot g (r2w.getD L 0)).2
              have hL1 : L - 1 < W := Nat.lt_of_le_of_lt (Nat.sub_le L 1) hlt
              exact ⟨hgA2, heN1.trans heA2, Nat.le_of_eq (by rw [hlA2, hlN1, Nat.add_assoc]), hwA2, fun A z => by
                rw [hvA2 (Nat.lt_of_lt_of_le (hLt (L - 1) hL1) heN1.length_le) hwN1 A z,
                  evalWire_mono (heG.trans heN1) (hr2 (L - 1) hL1), hvN1 (hLt L hlt) A z, evalWire_mono heG (hr2 L hlt)]⟩
            · simp only [hlt, ↓reduceIte]
              obtain ⟨hgS, heS, hlS, hwS, hvS⟩ := emitAnd_spec hgG (r2w.getD (W - 1) 0) 1
              have hW1 : W - 1 < W := Nat.sub_lt hWpos Nat.one_pos
              exact ⟨hgS, heS, hlS ▸ Nat.add_le_add_left (by decide : 1 ≤ 2) _, hwS, fun A z => by
                rw [hvS (hLt (W - 1) hW1) (Nat.lt_of_lt_of_le (by decide) hgG.pos) A z,
                  evalWire_one hgG, Bool.and_true, evalWire_mono heG (hr2 (W - 1) hW1)]⟩
      obtain ⟨hgS, heS, hlS, hwS, hvS⟩ := hSel
      obtain ⟨hgF, heF, hlF, hwF, hvF⟩ := emitAnd_spec hgS selG.2 (accWires.getD (c_V * (P + L + 1) ^ k_V) 0)
      exact ⟨hgF, heS.trans heF, hlF ▸ Nat.add_le_add_right hlS 1, hwF, fun A z => by
        rw [hvF hwS (Nat.lt_of_lt_of_le hacc_lt (heG.trans heS).length_le) A z, hvS A z, evalWire_mono (heG.trans heS) hacc_lt]⟩)
  exact ⟨hg7, he7, by simpa only [List.length_range] using hl7, by simpa only [List.length_range] using hlen7, hlt7, hv7⟩

private theorem initSimInv_of_wires {vc R Q W T M : Nat} (x : Word)
    (hM : M = (OracleCircuit.unary x.length ++ x).length + W + T + 1)
    {gs : List GateT} (hg : GoodBuilder vc R gs) (r1w r2w : List Nat)
    (A : Word → Bool) (z w : Word) (hz_len : z.length = 2 * W) (hw_le : w.length ≤ W)
    (hzw : z.take w.length = w)
    (hr1_val : ∀ i < W, evalWire A z gs (r1w.getD i 0) = OracleCircuit.lookup z i)
    (hr2_val : ∀ i < W, evalWire A z gs (r2w.getD i 0) = decide (i < w.length)) :
    let pre := OracleCircuit.unary x.length ++ x
    let initSyms : List WireSym :=
      (pre.map fun b => (1, if b then 1 else 0)) ++
      ((List.range W).map fun i => (r2w.getD i 0, r1w.getD i 0)) ++
      List.replicate (T + 2) (0, 0)
    let wst₀ : WireState := (1 :: List.replicate Q 0,
      ((List.replicate M (0, 0), (initSyms.head?.getD (0, 0), initSyms.tail)),
       (List.replicate M (0, 0), ((0, 0), List.replicate M (0, 0)))))
    wst₀.1.map (evalWire A z gs) = (List.range (Q + 1)).map (· == 0) ∧
    SimTapeInv M T (BinaryMachine.initial (pairWord x w)).2 (evalTape A z gs wst₀.2.1) ∧
    SimTapeInv M T blank (evalTape A z gs wst₀.2.2) ∧
    tapePresWeight (evalTape A z gs wst₀.2.2) = 0 := by
  extract_lets pre initSyms wst₀
  set L₀ := w.length
  have hpre_len : pre.length = (OracleCircuit.unary x.length ++ x).length := rfl
  have hinit_len : initSyms.length = M + 1 := by simp only [initSyms, List.length_append, List.length_map, List.length_range, List.length_replicate]; omega
  have hrep0 : (List.replicate M ((0 : Nat), (0 : Nat))).map (evalSym A z gs) = List.replicate M blankSym2 := by
    simp only [List.map_replicate, evalSym, evalWire_zero hg, blankSym2]
  have hrep0_sym : ((List.replicate M ((0 : Nat), (0 : Nat))).map (evalSym A z gs)).map toSym = List.replicate M none := by
    rw [hrep0, List.map_replicate]; rfl
  have hrep0_get (i : Nat) (hi : i < M) : toSym (((List.replicate M ((0 : Nat), (0 : Nat))).map (evalSym A z gs)).getD i blankSym2) = none := by
    rw [hrep0, getD_lt (by rw [List.length_replicate]; exact hi), List.getElem_replicate]; rfl
  have hcp0 : ∀ n, countPres (List.replicate n blankSym2) = 0 := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ]; change 0 + countPres _ = 0; rw [Nat.zero_add, ih]
  have hst0_ev : wst₀.1.map (evalWire A z gs) = (List.range (Q + 1)).map (· == 0) := by
    dsimp only [wst₀]; rw [List.range_succ_eq_map, List.map_cons, List.map_cons, evalWire_one hg]
    congr 1; apply List.ext_getElem (by simp only [List.length_map, List.length_replicate, List.length_range])
    intro j _ _; simp only [List.getElem_map, List.getElem_replicate, List.getElem_range, evalWire_zero hg]; rfl
  have hq_inv0 : SimTapeInv M T blank (evalTape A z gs wst₀.2.2) :=
    ⟨by omega, by simp only [wst₀, evalTape, hrep0, List.length_replicate], by simp only [wst₀, evalTape, hrep0, List.length_replicate],
      ⟨⟨[], 0, M, rfl, by simp only [toActualTape, wst₀, evalTape, hrep0_sym, List.nil_append]⟩,
        by simp only [toActualTape, wst₀, evalTape, evalSym, evalWire_zero hg, toSym, blank, Bool.false_eq_true, ↓reduceIte],
        ⟨[], 0, M, rfl, by simp only [toActualTape, wst₀, evalTape, hrep0_sym, List.nil_append]⟩⟩,
      fun i _ hiM => ⟨hrep0_get i hiM, hrep0_get i hiM⟩⟩
  have hinit_syms_ev : (initSyms.map (evalSym A z gs)).map toSym =
      (pairWord x w).map some ++ List.replicate (W - L₀ + (T + 2)) none := by
    have hp1 : (((pre.map fun b : Bool => ((1 : Nat), if b then (1 : Nat) else 0)).map (evalSym A z gs)).map toSym) = pre.map some := by
      rw [List.map_map, List.map_map]
      exact List.map_congr_left fun b _ => by cases b <;> simp only [Function.comp_apply, evalSym, evalWire_zero hg, evalWire_one hg, toSym, Bool.false_eq_true, ↓reduceIte]
    have hp2 : ((((List.range W).map fun i => (r2w.getD i 0, r1w.getD i 0)).map (evalSym A z gs)).map toSym) =
        w.map some ++ List.replicate (W - L₀) none := by
      apply List.ext_getElem (by simp only [List.length_map, List.length_range, List.length_append, List.length_replicate]; omega)
      intro i hi1 _
      have hiW : i < W := by simp only [List.length_map, List.length_range] at hi1; exact hi1
      simp only [List.getElem_map, List.getElem_range]
      by_cases hiL : i < L₀
      · have hiz : i < z.length := by omega
        let ztk := z.take L₀
        have htk : ztk[i]? = w[i]? := congrArg (·[i]?) hzw
        dsimp only [ztk] at htk
        rw [List.getElem?_take_of_lt hiL, List.getElem?_eq_getElem hiz, List.getElem?_eq_getElem hiL] at htk
        have hzi : OracleCircuit.lookup z i = w[i] := by
          simp only [OracleCircuit.lookup, List.getElem?_eq_getElem hiz, Option.getD_some, Option.some.inj htk]
        rw [List.getElem_append_left (by simp only [List.length_map]; exact hiL), List.getElem_map]
        simp only [evalSym, hr1_val i hiW, hr2_val i hiW, hiL, decide_true, hzi, toSym, ↓reduceIte]
      · rw [List.getElem_append_right (by simp only [List.length_map]; omega), List.getElem_replicate]
        simp only [evalSym, hr2_val i hiW, hiL, decide_false, toSym, Bool.false_eq_true, ↓reduceIte]
    have hp3 : (((List.replicate (T + 2) ((0 : Nat), (0 : Nat))).map (evalSym A z gs)).map toSym) = List.replicate (T + 2) none := by
      simp only [List.map_replicate, evalSym, evalWire_zero hg, toSym, Bool.false_eq_true, ↓reduceIte]
    dsimp only [initSyms]
    rw [List.map_append, List.map_append, List.map_append, List.map_append, hp1, hp2, hp3]
    simp only [pre, pairWord, List.map_append, List.replicate_add, List.append_assoc]
  have hw_inv0 : SimTapeInv M T (BinaryMachine.initial (pairWord x w)).2 (evalTape A z gs wst₀.2.1) := by
    refine ⟨by omega, by simp only [wst₀, evalTape, hrep0, List.length_replicate],
      by simp only [wst₀, evalTape, List.length_map, List.length_tail, hinit_len, Nat.add_sub_cancel], ?_, ?_⟩
    · rcases hpw : (pairWord x w).map some with _ | ⟨hd, tl⟩
      · simp [pairWord, OracleCircuit.unary] at hpw
      · have his : (initSyms.map (evalSym A z gs)).map toSym = hd :: (tl ++ List.replicate (W - L₀ + (T + 2)) none) := by
          simpa only [hpw, List.cons_append] using hinit_syms_ev
        rcases his_raw : (initSyms : List WireSym) with _ | ⟨s0, ss⟩
        · rw [his_raw] at hinit_len; simp at hinit_len
        · rw [his_raw, List.map_cons, List.map_cons] at his
          refine ⟨⟨[], 0, M, rfl, by simp only [toActualTape, wst₀, evalTape, hrep0_sym, List.nil_append]⟩, ?_, ?_⟩
          · dsimp only [BinaryMachine.initial, toActualTape, wst₀, evalTape]; rw [hpw, his_raw]; exact (List.cons.inj his).1.symm
          · dsimp only [BinaryMachine.initial, toActualTape, wst₀, evalTape]
            rw [hpw, his_raw, List.tail_cons, List.tail_cons, (List.cons.inj his).2]
            exact ⟨tl, 0, W - L₀ + (T + 2), by simp only [List.replicate_zero, List.append_nil], rfl⟩
    · intro i hlo hiM
      refine ⟨hrep0_get i hiM, ?_⟩
      rcases his_raw : (initSyms : List WireSym) with _ | ⟨s0, ss⟩
      · rw [his_raw] at hinit_len; simp at hinit_len
      · have hss : i < ss.length := by rw [his_raw, List.length_cons] at hinit_len; omega
        have hss_map : i < (ss.map (evalSym A z gs)).length := by rw [List.length_map]; exact hss
        have hge : ((pre.map fun b : Bool => ((1 : Nat), if b then (1 : Nat) else 0)) ++
            (List.range W).map fun j => (r2w.getD j 0, r1w.getD j 0)).length ≤ i + 1 := by
          simp only [List.length_append, List.length_map, List.length_range]; omega
        have h00 : ss[i] = (0, 0) := by
          have h1 : ss[i] = initSyms[i + 1] := by simp only [his_raw, List.getElem_cons_succ]
          rw [h1]; dsimp only [initSyms]; rw [List.getElem_append_right hge, List.getElem_replicate]
        dsimp only [wst₀, evalTape]
        rw [his_raw, List.tail_cons, getD_lt hss_map, List.getElem_map, h00]
        simp only [evalSym, evalWire_zero hg, toSym, Bool.false_eq_true, ↓reduceIte]
  exact ⟨hst0_ev, hw_inv0, hq_inv0, by simp only [wst₀, evalTape, tapePresWeight, hrep0, hcp0, evalSym, evalWire_zero hg, Bool.false_eq_true, ↓reduceIte]⟩

private theorem compileVerifierTuple_bound (a1 a2 a3 a4 a5 a6 a7 a8 a9 W Q M T : Nat)
    (h1 : a1 ≤ 2 + 1 * W) (h2 : a2 ≤ a1 + 1 * W) (h3 : a3 ≤ a2 + 3 * (W - 1))
    (h4 : a4 = a3 + (W - 1)) (h5 : a5 ≤ a4 + T * tableauStepCost Q M T)
    (h6 : a6 ≤ a5 + 12 + 126 * (Q + 1)) (h7 : a7 ≤ a6 + 3 * (W + 1))
    (h8 : a8 = a7 + 4 * (W + 1)) (h9 : a9 = a8 + 1) :
    a9 ≤ 13 * W + T * tableauStepCost Q M T + 126 * (Q + 1) + 25 := by omega

private theorem compileVerifierTuple_selEval {W : Nat} (A : Word → Bool) (z : Word)
    (gs : List GateT) (r2w : List Nat) (L L₀ : Nat) (hLW : L ≤ W) (hL0 : L₀ ≤ W)
    (hr2 : ∀ i < W, evalWire A z gs (r2w.getD i 0) = OracleCircuit.lookup z (W + i))
    (hact_z : ∀ i < W, OracleCircuit.lookup z (W + i) = decide (i < L₀)) :
    (if W = 0 then true else if L = 0 then !evalWire A z gs (r2w.getD 0 0)
     else if L < W then evalWire A z gs (r2w.getD (L - 1) 0) && !evalWire A z gs (r2w.getD L 0)
     else evalWire A z gs (r2w.getD (W - 1) 0)) = decide (L = L₀) := by
  rw [← selVal_eq_decide W L L₀ hLW hL0]
  split_ifs with hW h0 hlt
  · rfl
  · rw [hr2 0 (by omega), hact_z 0 (by omega)]
  · rw [hr2 (L - 1) (by omega), hr2 L hlt, hact_z (L - 1) (by omega), hact_z L hlt]
  · rw [hr2 (W - 1) (by omega), hact_z (W - 1) (by omega)]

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
  unfold compileVerifierTuple
  extract_lets p Q accTable leadsTable opTable W P T M pre P' T' M' vc r1 r2 r3 r4 initSyms wTape₀ qTape₀ stateHot₀ wst₀ r5 r6 accWires r7 r8 r9 t
  dsimp only [t]
  have hP_eq : P = 2 * x.length + 1 := by
    simp only [P, List.length_append, unary_length]; rw [Nat.add_right_comm, ← Nat.two_mul]
  obtain ⟨hg1, he1, hl1, hlen1, hlt1, hv1⟩ := emitList_wire_spec (B := 1) (baseGates_good vc T) (List.range W)
    (emitInput vc) (r := r1) rfl (fun _ z i => OracleCircuit.lookup z i)
    (fun {g} i hi hgG _ => by
      obtain ⟨hg', he', hl', hw', hv'⟩ := emitInput_spec hgG i
      exact ⟨hg', he', Nat.le_of_eq hl', hw', hv' (Nat.lt_of_lt_of_le (List.mem_range.mp hi) (Nat.le_mul_of_pos_left _ (by decide)))⟩)
  obtain ⟨hg2, he2, hl2, hlen2, hlt2, hv2⟩ := emitList_wire_spec (B := 1) hg1 (List.range W)
    (fun g i => emitInput vc g (W + i)) (r := r2) rfl (fun _ z i => OracleCircuit.lookup z (W + i))
    (fun {g} i hi hgG _ => by
      obtain ⟨hg', he', hl', hw', hv'⟩ := emitInput_spec hgG (W + i)
      exact ⟨hg', he', Nat.le_of_eq hl', hw', hv' (show W + i < 2 * W from (Nat.two_mul W).symm ▸ Nat.add_lt_add_left (List.mem_range.mp hi) W)⟩)
  have hr1_get (i : Nat) (hi : i < W) : r1.2.getD i 0 < r2.1.length := by
    have hi' : i < r1.2.length := by rw [hlen1, List.length_range]; exact hi
    rw [getD_lt hi']; exact Nat.lt_of_lt_of_le (hlt1 _ (List.getElem_mem hi')) he2.length_le
  have hr2_get (i : Nat) (hi : i < W) : r2.2.getD i 0 < r2.1.length := by
    have hi' : i < r2.2.length := by rw [hlen2, List.length_range]; exact hi
    rw [getD_lt hi']; exact hlt2 _ (List.getElem_mem hi')
  obtain ⟨hg3, he3, hl3, hlen3, hlt3, hv3⟩ := emitList_wire_spec (B := 3) hg2 (List.range (W - 1))
    (fun g i => let s1 := emitNot g (r2.2.getD i 0); let s2 := emitAnd s1.1 (r2.2.getD (i + 1) 0) s1.2; emitNot s2.1 s2.2)
    (r := r3) rfl (fun A z i => !(evalWire A z r2.1 (r2.2.getD (i + 1) 0) && !evalWire A z r2.1 (r2.2.getD i 0)))
    (fun {g} i hi hgG heG => by
      dsimp only
      have hi1 : i + 1 < W := Nat.add_lt_of_lt_sub (List.mem_range.mp hi)
      obtain ⟨hgS1, heS1, hlS1, hwS1, hvS1⟩ := emitNot_spec hgG (r2.2.getD i 0)
      obtain ⟨hgS2, heS2, hlS2, hwS2, hvS2⟩ := emitAnd_spec hgS1 (r2.2.getD (i + 1) 0) (emitNot g (r2.2.getD i 0)).2
      obtain ⟨hgS3, heS3, hlS3, hwS3, hvS3⟩ := emitNot_spec hgS2 _
      have u0 := hr2_get i (Nat.lt_of_succ_lt hi1); have u1 := hr2_get (i + 1) hi1
      refine ⟨hgS3, heS1.trans (heS2.trans heS3), Nat.le_of_eq (by rw [hlS3, hlS2, hlS1, Nat.add_assoc, Nat.add_assoc]), hwS3, fun A z => ?_⟩
      rw [hvS3 hwS2 A z, hvS2 (Nat.lt_of_lt_of_le u1 (heG.trans heS1).length_le) hwS1 A z,
        evalWire_mono (heG.trans heS1) u1, hvS1 (Nat.lt_of_lt_of_le u0 heG.length_le) A z, evalWire_mono heG u0])
  obtain ⟨hg4, he4, hl4, hw4, hv4⟩ := emitAll_spec hg3 r3.2
  have hr4_pos : 2 ≤ r4.1.length := hg4.pos
  have he24 := he3.trans he4
  have hinit_len : initSyms.length = M + 1 := by
    simp only [initSyms, pre, P', T', M, P, T, List.length_append, List.length_map, List.length_range, List.length_replicate, Nat.add_assoc]
  have h01_r4 := symLt_01_of_two_le hr4_pos
  have hinit_lt : ∀ s ∈ initSyms, SymLt r4.1.length s := fun s hs => by
    rcases List.mem_append.mp hs with h12 | hrep
    · rcases List.mem_append.mp h12 with hpre | hwit
      · obtain ⟨b, _, rfl⟩ := List.mem_map.mp hpre; cases b <;> [exact h01_r4.2.1; exact h01_r4.2.2]
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hwit; have hiW := List.mem_range.mp hi
        exact ⟨Nat.lt_of_lt_of_le (hr2_get i hiW) he24.length_le, Nat.lt_of_lt_of_le (hr1_get i hiW) he24.length_le⟩
    · exact (List.mem_replicate.mp hrep).2 ▸ h01_r4.1
  have hzero_r4 : 0 < r4.1.length := Nat.lt_of_lt_of_le (by decide) hr4_pos
  have hwst₀ : WireStateLt r4.1.length Q M wst₀ :=
    ⟨by simp only [wst₀, stateHot₀, List.length_cons, List.length_replicate],
      fun u hu => by
        rcases List.mem_cons.mp hu with rfl | h'
        · exact Nat.lt_of_lt_of_le (by decide) hr4_pos
        · exact (List.mem_replicate.mp h').2 ▸ hzero_r4,
      ⟨List.length_replicate, by simp only [wst₀, wTape₀, List.length_tail, hinit_len, Nat.add_sub_cancel],
        fun _ hs => (List.mem_replicate.mp hs).2 ▸ h01_r4.1,
        by dsimp only [wst₀, wTape₀]; cases hhd : (initSyms : List WireSym) with | nil => exact h01_r4.1 | cons hd _ => exact hinit_lt hd (hhd ▸ List.mem_cons_self),
        fun s hs => hinit_lt s (List.mem_of_mem_tail hs)⟩,
      ⟨List.length_replicate, List.length_replicate,
        fun _ hs => (List.mem_replicate.mp hs).2 ▸ h01_r4.1, h01_r4.1, fun _ hs => (List.mem_replicate.mp hs).2 ▸ h01_r4.1⟩⟩
  have hTM : T ≤ M := Nat.le_trans (Nat.le_add_left T (P + W)) (Nat.le_succ _)
  obtain ⟨hg5, he5, hl5, hwst5, hlen5, hlt5, hsem5⟩ :=
    tableauIter_spec p (Nat.le_refl T) hTM (Nat.succ_pos _) hg4 wst₀ hwst₀ T (Nat.le_refl T)
  change r5.2.2.length = T at hlen5
  obtain ⟨hg6, he6, hl6, hw6, hv6⟩ := emitAcceptFromTable_spec p hg5 r5.2.1.1
    ⟨hwst5.1, hwst5.2.1⟩ r5.2.1.2.1.2.1 r5.2.1.2.2.2.1 hwst5.2.2.1.2.2.2.1 hwst5.2.2.2.2.2.2.1
  have he26 := he24.trans (he5.trans he6)
  have hacc_get (t : Nat) (ht : t ≤ T) : accWires.getD t 0 < r6.1.length := by
    have ht' : t < accWires.length := by
      simp only [accWires, List.length_append, List.length_singleton, hlen5]; exact Nat.lt_succ_of_le ht
    rw [getD_lt ht']
    rcases List.mem_append.mp (List.getElem_mem ht') with h1 | h2
    · exact Nat.lt_of_lt_of_le (hlt5 _ h1) he6.length_le
    · exact (List.mem_singleton.mp h2) ▸ hw6
  obtain ⟨hg7, he7, hl7, hlen7, hlt7, hv7⟩ := emitSelLoop_spec hg6 rfl r2.2 accWires
    (fun i hi => Nat.lt_of_lt_of_le (hr2_get i hi) he26.length_le) hacc_get (r := r7) rfl
  obtain ⟨hg8, he8, hl8, hw8, hv8⟩ := emitAny_spec hg7 r7.2
  obtain ⟨hg9, he9, hl9, hw9, hv9⟩ := emitAnd_spec hg8 r4.2 r8.2
  have he48 := he5.trans (he6.trans (he7.trans he8))
  refine ⟨rfl, hg9, hw9, ?_, ?_⟩
  · simp only [baseGates, List.length_cons, List.length_nil, List.length_range] at hl1 hl2 hl3 hlen3
    rw [hlen3] at hl4; rw [hlen7] at hl8
    exact compileVerifierTuple_bound r1.1.length r2.1.length r3.1.length r4.1.length r5.1.length
      r6.1.length r7.1.length r8.1.length r9.1.length W Q M T hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9
  · intro A z hz_len
    have hr1_val (i : Nat) (hi : i < W) : evalWire A z r4.1 (r1.2.getD i 0) = OracleCircuit.lookup z i := by
      have hi' : i < r1.2.length := by rw [hlen1, List.length_range]; exact hi
      rw [evalWire_mono (he2.trans he24) (by rw [getD_lt hi']; exact hlt1 _ (List.getElem_mem hi'))]
      exact evalWire_getD_range (hv1 A z) hi
    have hr2_val (i : Nat) (hi : i < W) : evalWire A z r2.1 (r2.2.getD i 0) = OracleCircuit.lookup z (W + i) :=
      evalWire_getD_range (hv2 A z) hi
    have hr2_val6 (i : Nat) (hi : i < W) : evalWire A z r6.1 (r2.2.getD i 0) = OracleCircuit.lookup z (W + i) := by
      rw [evalWire_mono he26 (hr2_get i hi), hr2_val i hi]
    have hr4_ev : evalWire A z r8.1 r4.2 =
        ((List.range (W - 1)).map fun i => !(OracleCircuit.lookup z (W + (i + 1)) && !OracleCircuit.lookup z (W + i))).all id := by
      rw [evalWire_mono he48 hw4, hv4 hlt3 A z, hv3 A z]
      congr 1; exact List.map_congr_left fun i hi => by
        have hi1 : i + 1 < W := Nat.add_lt_of_lt_sub (List.mem_range.mp hi)
        rw [hr2_val (i + 1) hi1, hr2_val i (Nat.lt_of_succ_lt hi1)]
    rw [hv9 (Nat.lt_of_lt_of_le hw4 he48.length_le) hw8 A z, hr4_ev, hv8 hlt7 A z, hv7 A z]
    have hsim_run : ∀ (w : Word), w.length ≤ W → z.take w.length = w →
        (∀ i < W, OracleCircuit.lookup z (W + i) = decide (i < w.length)) →
        ∀ t ≤ T, evalWire A z r6.1 (accWires.getD t 0) =
          decide (evalCode e_V A (pairWord x w) t = some true) := fun w hw_le hzw hact => by
      obtain ⟨hst0_ev, hw_inv0, hq_inv0, hwt0⟩ := initSimInv_of_wires (Q := Q) (W := W) (T := T) (M := M) x rfl hg4 r1.2 r2.2 A z w
        hz_len hw_le hzw hr1_val fun i hi => by rw [evalWire_mono he24 (hr2_get i hi), hr2_val i hi, hact i hi]
      obtain ⟨hq_T, hst_T, hw_T, hq_inv_T, _, hprev_T⟩ := hsem5 A z (initial (pairWord x w)) rfl hst0_ev hw_inv0 hq_inv0 hwt0
      intro t ht
      rcases Nat.lt_or_eq_of_le ht with hlt | rfl
      · have hlt' : t < r5.2.2.length := hlen5 ▸ hlt
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt', List.getElem?_eq_getElem hlt', Option.getD_some,
          evalWire_mono he6 (hlt5 _ (List.getElem_mem hlt'))]
        have hp := hprev_T t hlt; rw [getD_lt hlt'] at hp; exact hp
      · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (hlen5 ▸ Nat.le_refl _), hlen5, Nat.sub_self,
          List.getElem?_cons_zero, Option.getD_some, hv6 A z (run p A T (initial (pairWord x w))).1 hq_T hst_T]
        exact simAcceptNow_eq_output p hw_T.2.2.2.1.2.1 hq_inv_T.2.2.2.1.2.1
    simp only [Bool.and_eq_true, List.all_map, List.all_eq_true, List.mem_range,
      List.any_map, List.any_eq_true, Function.comp_apply, id_eq]
    constructor
    · rintro ⟨hmono, L, hLW_lt, hsel, hacc_t⟩
      set actVals := (List.range W).map fun i => OracleCircuit.lookup z (W + i)
      obtain ⟨hL0_le_len, hact_char⟩ := mono_act_characterization actVals fun i hi => by
        have hiW : i < W - 1 := by simp only [actVals, List.length_map, List.length_range] at hi; exact hi
        have hi1 : i + 1 < W := Nat.add_lt_of_lt_sub hiW
        have hi0 : i < W := Nat.lt_of_succ_lt hi1
        have hm := hmono i hiW
        simp only [actVals, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_range hi1, List.getElem?_range hi0, Option.map_some, Option.getD_some]
        simpa only [Bool.decide_eq_true] using hm
      set L₀ := (actVals.filter (· == true)).length
      have hL0_le : L₀ ≤ W := by simpa only [actVals, List.length_map, List.length_range] using hL0_le_len
      have hact_z : ∀ i < W, OracleCircuit.lookup z (W + i) = decide (i < L₀) := fun i hi => by
        simpa only [actVals, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
          Option.map_some, Option.getD_some] using hact_char i (by simp only [actVals, List.length_map, List.length_range]; exact hi)
      rw [compileVerifierTuple_selEval A z r6.1 r2.2 L L₀ (Nat.le_of_lt_succ hLW_lt) hL0_le hr2_val6 hact_z,
        decide_eq_true_eq] at hsel; subst hsel
      set w := z.take L₀
      have hw_len : w.length = L₀ := by
        simp only [w, List.length_take, hz_len]
        exact Nat.min_eq_left (Nat.le_trans hL0_le (Nat.le_mul_of_pos_left _ (by decide)))
      have hpw_len : (pairWord x w).length + 1 = P + L₀ + 1 := by
        rw [pairWord_length, hw_len, hP_eq, Nat.add_assoc (2 * x.length), Nat.add_comm L₀ 1, ← Nat.add_assoc]
      have hT_le : c_V * (P + L₀ + 1) ^ k_V ≤ T :=
        Nat.mul_le_mul_left c_V (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add_left hL0_le P) 1) k_V)
      have hev := hsim_run w (hw_len ▸ hL0_le) (hw_len.symm ▸ rfl) (hw_len ▸ hact_z) (c_V * (P + L₀ + 1) ^ k_V) hT_le
      rw [hev, decide_eq_true_eq] at hacc_t
      exact ⟨w, hw_len ▸ hL0_le, hw_len.symm ▸ rfl, hw_len ▸ hact_z, hpw_len ▸ hacc_t⟩
    · rintro ⟨w, hw_le, hzw, hact_z, heval_true⟩
      set L₀ := w.length
      have hpw_len : (pairWord x w).length + 1 = P + L₀ + 1 := by
        rw [pairWord_length, hP_eq, Nat.add_assoc (2 * x.length), Nat.add_comm L₀ 1, ← Nat.add_assoc]
      have hT_le : c_V * (P + L₀ + 1) ^ k_V ≤ T :=
        Nat.mul_le_mul_left c_V (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add_left hw_le P) 1) k_V)
      refine ⟨fun i hi => ?_, L₀, Nat.lt_succ_of_le hw_le,
        by rw [compileVerifierTuple_selEval A z r6.1 r2.2 L₀ L₀ hw_le hw_le hr2_val6 hact_z, decide_eq_true rfl], ?_⟩
      · have hi1 : i + 1 < W := Nat.add_lt_of_lt_sub hi
        rw [hact_z (i + 1) hi1, hact_z i (Nat.lt_of_succ_lt hi1)]
        by_cases h1 : i + 1 < L₀
        · simp only [h1, Nat.lt_of_succ_lt h1, decide_true, Bool.not_true, Bool.and_false, Bool.not_false]
        · simp only [h1, decide_false, Bool.false_and, Bool.not_false]
      · rw [hsim_run w hw_le hzw hact_z (c_V * (P + L₀ + 1) ^ k_V) hT_le, ← hpw_len]
        exact decide_eq_true heval_true

attribute [local irreducible] compileVerifierTuple

/-- The oracle circuit emitted by `compileOracleVerifier e_V c_V k_V c_w k_w x` is always well-formed. -/
theorem compileOracleVerifier_wellFormed (e_V c_V k_V c_w k_w : Nat) (x : Word) :
    (compileOracleVerifier e_V c_V k_V c_w k_w x).WellFormed := by
  obtain ⟨hvc, hg, hout, _, _⟩ := compileVerifierTuple_spec e_V c_V k_V c_w k_w x
  unfold compileOracleVerifier Circuit.WellFormed
  dsimp only
  refine ⟨by simp [hout], fun i => ?_⟩
  rw [hvc]
  exact hg.2.1 i.val i.isLt

/-- Cook–Levin equivalence for `compileOracleVerifier`: the compiled oracle circuit is satisfiable under oracle `A` iff some witness `w` of length `≤ c_w * (|x| + 1) ^ k_w` causes verifier `e_V` to accept `pairWord x w` within its polynomial clock. -/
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
    obtain ⟨w, hw_le, _, _, heval_true⟩ := (hsem A z (by simpa only [compileOracleVerifier, hvc, W] using hz)).mp hev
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
    _ = (c₁ * c₂) * ((n + 1) ^ k₁ * (n + 1) ^ k₂) := Nat.mul_mul_mul_comm _ _ _ _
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
  have hStep_le := poly_add (poly_add (poly_add (poly_const (60 * (Q + 1) ^ 2 + 626 * (Q + 1)))
    (poly_mul (poly_const 280) hM)) (poly_mul (poly_add hT (poly_const 9)) hT)) (poly_const 212)
  have hG := poly_add (poly_add (poly_mul (poly_const 13) hW) (poly_mul hT hStep_le)) (poly_const (126 * (Q + 1) + 25))
  have h2W := poly_mul (poly_const 2) hW; have hG1 := poly_add hG (poly_const 1)
  have hEnc := poly_add (poly_add (poly_add (poly_add h2W (poly_const 1)) hG1) hG1)
    (poly_mul hG (poly_add (poly_add h2W (poly_mul (poly_add hT (poly_const 2)) hG1)) (poly_const 4)))
  refine ⟨_, _, fun x => le_trans ?_ (hEnc x.length)⟩
  obtain ⟨hvc, hg, hout, hglen, _⟩ := compileVerifierTuple_spec e_V c_V k_V c_w k_w x
  have hP_eq : (OracleCircuit.unary x.length ++ x).length = fP x.length := by
    simp only [fP, List.length_append, unary_length]; rw [Nat.add_right_comm, ← Nat.two_mul]
  have hG_le : (compileOracleVerifier e_V c_V k_V c_w k_w x).gates.length ≤ fG x.length := by
    rw [compileOracleVerifier]; dsimp only; rw [List.length_map]
    simpa only [fG, fStep, fM, fT, fPW1, fW, Q, hP_eq, Nat.add_assoc] using hglen
  have hout_le : (compileOracleVerifier e_V c_V k_V c_w k_w x).output ≤ fG x.length :=
    Nat.le_of_lt (Nat.lt_of_lt_of_le (by rw [compileOracleVerifier]; dsimp only; rw [List.length_map]; exact hout) hG_le)
  have hvc_eq : (compileOracleVerifier e_V c_V k_V c_w k_w x).varCount = 2 * fW x.length := hvc
  have henc_gates : (encodeGates (compileOracleVerifier e_V c_V k_V c_w k_w x).gates).length ≤
      fG x.length * (2 * fW x.length + (fT x.length + 2) * (fG x.length + 1) + 4) := by
    have hG_raw := hG_le; dsimp only [compileOracleVerifier] at hG_raw ⊢; rw [List.length_map] at hG_raw
    exact le_trans (encodeGates_goodBuilder_le (vc := 2 * fW x.length) (R := fT x.length)
      (by simpa only [fT, fPW1, fW, hP_eq] using hg))
      (Nat.mul_le_mul hG_raw (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left (fT x.length + 2) (Nat.add_le_add_right hG_raw 1)) _) 4))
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
  (Primrec.fst.comp Primrec.fst).pair ((Primrec.snd.comp Primrec.fst).pair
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

private theorem emitNot_primrec : Primrec₂ emitNot :=
  let hlen : Primrec (fun p : List GateT × Nat => p.1.length) := Primrec.list_length.comp Primrec.fst
  (snoc_primrec Primrec.fst (mkGateT_primrec.comp (((Primrec.const 3).pair (clampIdx_primrec.comp hlen Primrec.snd)).pair
    (Primrec.const (0, ([] : List Nat)))))).pair hlen

private theorem emitAnd_primrec :
    Primrec (fun p : List GateT × (Nat × Nat) => emitAnd p.1 p.2.1 p.2.2) :=
  let hlen : Primrec (fun p : List GateT × (Nat × Nat) => p.1.length) := Primrec.list_length.comp Primrec.fst
  (snoc_primrec Primrec.fst (mkGateT_primrec.comp (((Primrec.const 4).pair (clampIdx_primrec.comp hlen (Primrec.fst.comp Primrec.snd))).pair
    ((clampIdx_primrec.comp hlen (Primrec.snd.comp Primrec.snd)).pair (Primrec.const ([] : List Nat)))))).pair hlen

section PrimrecIrred
open Primrec
attribute [local irreducible] clampIdx emitInput emitNot emitAnd

private theorem emitOr_primrec :
    Primrec (fun p : List GateT × (Nat × Nat) => emitOr p.1 p.2.1 p.2.2) :=
  let r1 : Primrec (fun p : List GateT × (Nat × Nat) => emitNot p.1 p.2.1) := emitNot_primrec.comp fst (fst.comp snd)
  let r2 := emitNot_primrec.comp (fst.comp r1) (snd.comp snd)
  let r3 := emitAnd_primrec.comp ((fst.comp r2).pair ((snd.comp r1).pair (snd.comp r2)))
  emitNot_primrec.comp (fst.comp r3) (snd.comp r3)

attribute [local irreducible] emitOr

private theorem emitMux_primrec :
    Primrec (fun p : List GateT × (Nat × (Nat × Nat)) => emitMux p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  dsimp only [emitMux]
  let Dom := List GateT × (Nat × (Nat × Nat))
  have hc : Primrec (fun p : Dom => p.2.1) := fst.comp snd
  have r1 := emitAnd_primrec.comp (fst.pair (hc.pair (fst.comp (snd.comp snd))))
  have r2 := emitNot_primrec.comp (fst.comp r1) hc
  have r3 := emitAnd_primrec.comp ((fst.comp r2).pair ((snd.comp r2).pair (snd.comp (snd.comp snd))))
  exact emitOr_primrec.comp ((fst.comp r3).pair ((snd.comp r1).pair (snd.comp r3)))

attribute [local irreducible] emitMux

private theorem emitOracle_primrec : Primrec₂ emitOracle :=
  let hlen : Primrec (fun p : List GateT × List Nat => p.1.length) := list_length.comp fst
  (snoc_primrec fst (mkGateT_primrec.comp ((const (5, 0)).pair ((const 0).pair
    (list_map snd (clampIdx_primrec.comp (hlen.comp fst) snd).to₂))))).pair hlen

private theorem emitAll_primrec : Primrec₂ emitAll :=
  list_foldl snd (fst.pair (const 1)) <| to₂ <|
    emitAnd_primrec.comp ((fst.comp (fst.comp snd)).pair
      ((snd.comp (fst.comp snd)).pair (snd.comp snd)))

private theorem emitAny_primrec : Primrec₂ emitAny :=
  list_foldl snd (fst.pair (const 0)) <| to₂ <|
    emitOr_primrec.comp ((fst.comp (fst.comp snd)).pair
      ((snd.comp (fst.comp snd)).pair (snd.comp snd)))

attribute [local irreducible] emitOracle emitAll emitAny

private theorem emitList_primrec {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
    {gs : α → List GateT} {xs : α → List β} {step : α → List GateT → β → List GateT × γ}
    (hgs : Primrec gs) (hxs : Primrec xs)
    (hstep : Primrec (fun p : α × (List GateT × β) => step p.1 p.2.1 p.2.2)) :
    Primrec (fun a => emitList (gs a) (xs a) (step a)) :=
  (list_foldl hxs (hgs.pair (const [])) <| to₂ <|
    let r : Primrec (fun q : α × ((List GateT × List γ) × β) => step q.1 q.2.1.1 q.2.2) :=
      hstep.comp (fst.pair ((fst.comp (fst.comp snd)).pair (snd.comp snd)))
    (fst.comp r).pair (snoc_primrec (snd.comp (fst.comp snd)) (snd.comp r))).of_eq
    fun _ => rfl

attribute [local irreducible] emitList

private theorem emitSymMux_primrec :
    Primrec (fun p : List GateT × (Nat × (WireSym × WireSym)) => emitSymMux p.1 p.2.1 p.2.2.1 p.2.2.2) :=
  let Dom := List GateT × (Nat × (WireSym × WireSym))
  let hc : Primrec (fun p : Dom => p.2.1) := fst.comp snd
  let hwt : Primrec (fun p : Dom => p.2.2.1) := fst.comp (snd.comp snd)
  let hwf : Primrec (fun p : Dom => p.2.2.2) := snd.comp (snd.comp snd)
  let r1 := emitMux_primrec.comp (fst.pair (hc.pair ((fst.comp hwt).pair (fst.comp hwf))))
  let r2 := emitMux_primrec.comp ((fst.comp r1).pair (hc.pair ((snd.comp hwt).pair (snd.comp hwf))))
  (fst.comp r2).pair ((snd.comp r1).pair (snd.comp r2))

attribute [local irreducible] emitSymMux

private theorem emitSymListMux_primrec :
    Primrec (fun p : List GateT × (Nat × (List WireSym × List WireSym)) => emitSymListMux p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let Dom := List GateT × (Nat × (List WireSym × List WireSym))
  have hts : Primrec (fun p : Dom => p.2.2.1) := fst.comp (snd.comp snd)
  have hfs : Primrec (fun p : Dom => p.2.2.2) := snd.comp (snd.comp snd)
  refine emitList_primrec (step := fun (p : Dom) (g : List GateT) (i : Nat) =>
      emitSymMux g p.2.1 (p.2.2.1.getD i (0, 0)) (p.2.2.2.getD i (0, 0)))
    fst (list_range.comp (list_length.comp hts)) ?_
  let SDom := Dom × (List GateT × Nat)
  have hfst : Primrec (fun q : SDom => q.1) := fst
  have hc : Primrec (fun q : SDom => q.1.2.1) := fst.comp (snd.comp hfst)
  exact (emitSymMux_primrec.comp ((fst.comp snd).pair (hc.pair
    (((list_getD ((0 : Nat), (0 : Nat))).comp (hts.comp hfst) (snd.comp snd)).pair
     ((list_getD ((0 : Nat), (0 : Nat))).comp (hfs.comp hfst) (snd.comp snd)))))).of_eq fun _ => rfl

attribute [local irreducible] emitSymListMux

private theorem emitTapeMux_primrec :
    Primrec (fun p : List GateT × (Nat × (WireTape × WireTape)) => emitTapeMux p.1 p.2.1 p.2.2.1 p.2.2.2) :=
  let Dom := List GateT × (Nat × (WireTape × WireTape))
  let hc : Primrec (fun p : Dom => p.2.1) := fst.comp snd
  let hwt : Primrec (fun p : Dom => p.2.2.1) := fst.comp (snd.comp snd)
  let hwf : Primrec (fun p : Dom => p.2.2.2) := snd.comp (snd.comp snd)
  let hr1 := emitSymListMux_primrec.comp (fst.pair (hc.pair ((fst.comp hwt).pair (fst.comp hwf))))
  let hr2 := emitSymMux_primrec.comp ((fst.comp hr1).pair (hc.pair ((fst.comp (snd.comp hwt)).pair (fst.comp (snd.comp hwf)))))
  let hr3 := emitSymListMux_primrec.comp ((fst.comp hr2).pair (hc.pair ((snd.comp (snd.comp hwt)).pair (snd.comp (snd.comp hwf)))))
  (fst.comp hr3).pair ((snd.comp hr1).pair ((snd.comp hr2).pair (snd.comp hr3)))

private theorem wireTapeLeft_primrec : Primrec wireTapeLeft :=
  let hr2 : Primrec (fun t : WireTape => t.2.2) := snd.comp snd
  (snoc_primrec (list_tail.comp fst) (const ((0 : Nat), (0 : Nat)))).pair
    ((option_getD.comp (list_head?.comp fst) (const ((0 : Nat), (0 : Nat)))).pair
      (list_cons.comp (fst.comp snd) (list_take.comp (nat_sub.comp (list_length.comp hr2) (const 1)) hr2)))

private theorem wireTapeRight_primrec : Primrec wireTapeRight :=
  let hr2 : Primrec (fun t : WireTape => t.2.2) := snd.comp snd
  (list_cons.comp (fst.comp snd) (list_take.comp (nat_sub.comp (list_length.comp fst) (const 1)) fst)).pair
    ((option_getD.comp (list_head?.comp hr2) (const ((0 : Nat), (0 : Nat)))).pair
      (snoc_primrec (list_tail.comp hr2) (const ((0 : Nat), (0 : Nat)))))

private theorem wireTapeWrite_primrec (ws : WireSym) : Primrec (wireTapeWrite ws) :=
  fst.pair ((const ws).pair (snd.comp snd))

attribute [local irreducible] emitTapeMux

private theorem emitApplyTapeOps_primrec :
    Primrec (fun p : List GateT × (WireTape × (Nat × (Nat × (Nat × (Nat × Nat))))) =>
      emitApplyTapeOps p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2) :=
  let Dom := List GateT × (WireTape × (Nat × (Nat × (Nat × (Nat × Nat)))))
  let hwt : Primrec (fun p : Dom => p.2.1) := fst.comp snd
  let hops : Primrec (fun p : Dom => p.2.2) := snd.comp snd
  let hfL := fst.comp hops; let hfR := fst.comp (snd.comp hops)
  let hfWN := fst.comp (snd.comp (snd.comp hops))
  let hfWF := fst.comp (snd.comp (snd.comp (snd.comp hops)))
  let hfWT := snd.comp (snd.comp (snd.comp (snd.comp hops)))
  let hr1 := emitTapeMux_primrec.comp (fst.pair (hfWT.pair (((wireTapeWrite_primrec (1, 1)).comp hwt).pair hwt)))
  let hr2 := emitTapeMux_primrec.comp ((fst.comp hr1).pair (hfWF.pair (((wireTapeWrite_primrec (1, 0)).comp hwt).pair (snd.comp hr1))))
  let hr3 := emitTapeMux_primrec.comp ((fst.comp hr2).pair (hfWN.pair (((wireTapeWrite_primrec (0, 0)).comp hwt).pair (snd.comp hr2))))
  let hr4 := emitTapeMux_primrec.comp ((fst.comp hr3).pair (hfR.pair ((wireTapeRight_primrec.comp hwt).pair (snd.comp hr3))))
  emitTapeMux_primrec.comp ((fst.comp hr4).pair (hfL.pair ((wireTapeLeft_primrec.comp hwt).pair (snd.comp hr4))))

attribute [local irreducible] wireTapeLeft wireTapeRight wireTapeWrite emitApplyTapeOps

private theorem emitSymCodeMatches_primrec : Primrec₂ emitSymCodeMatches := by
  have ws1 : Primrec (fun p : List GateT × WireSym => p.2.1) := fst.comp snd
  have ws2 : Primrec (fun p : List GateT × WireSym => p.2.2) := snd.comp snd
  have r1 := emitNot_primrec.comp fst ws1
  have r2 := emitNot_primrec.comp (fst.comp r1) ws2
  have r3 := emitAnd_primrec.comp ((fst.comp r2).pair (ws1.pair (snd.comp r2)))
  have r4 := emitAnd_primrec.comp ((fst.comp r3).pair (ws1.pair ws2))
  exact (fst.comp r4).pair
    (list_cons.comp (snd.comp r1)
      (list_cons.comp (snd.comp r3)
        (list_cons.comp (snd.comp r4) (const []))))

attribute [local irreducible] emitSymCodeMatches

private theorem emitCellGrid_primrec (Q : Nat) :
    Primrec (fun p : List GateT × (List Nat × (List Nat × List Nat)) => emitCellGrid Q p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let Dom := List GateT × (List Nat × (List Nat × List Nat))
  refine emitList_primrec (step := fun (p : Dom) (g : List GateT) (idx : Nat) =>
      let r1 := emitAnd g (p.2.1.getD (idx / 9) 0) (p.2.2.1.getD ((idx % 9) / 3) 0)
      emitAnd r1.1 r1.2 (p.2.2.2.getD (idx % 3) 0))
    fst (const (List.range ((Q + 1) * 9))) ?_
  let SDom := Dom × (List GateT × Nat)
  have hst : Primrec (fun q : SDom => q.1.2.1) := fst.comp (snd.comp fst)
  have hwc : Primrec (fun q : SDom => q.1.2.2.1) := fst.comp (snd.comp (snd.comp fst))
  have hqc : Primrec (fun q : SDom => q.1.2.2.2) := snd.comp (snd.comp (snd.comp fst))
  have hidx : Primrec (fun q : SDom => q.2.2) := snd.comp snd
  have r1 := emitAnd_primrec.comp ((fst.comp snd).pair
    (((list_getD 0).comp hst (nat_div.comp hidx (const 9))).pair
     ((list_getD 0).comp hwc (nat_div.comp (nat_mod.comp hidx (const 9)) (const 3)))))
  exact (emitAnd_primrec.comp ((fst.comp r1).pair ((snd.comp r1).pair ((list_getD 0).comp hqc (nat_mod.comp hidx (const 3)))))).of_eq fun _ => rfl

attribute [local irreducible] emitCellGrid

private theorem emitAcceptFromTable_primrec (Q : Nat) (accTable : List Bool) :
    Primrec (fun p : List GateT × (List Nat × (WireSym × WireSym)) => emitAcceptFromTable Q accTable p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let Dom := List GateT × (List Nat × (WireSym × WireSym))
  have hst : Primrec (fun p : Dom => p.2.1) := fst.comp snd
  have hwH : Primrec (fun p : Dom => p.2.2.1) := fst.comp (snd.comp snd)
  have hqH : Primrec (fun p : Dom => p.2.2.2) := snd.comp (snd.comp snd)
  have r1 := emitSymCodeMatches_primrec.comp fst hwH
  have r2 := emitSymCodeMatches_primrec.comp (fst.comp r1) hqH
  let f3 (p : Dom) := let a1 := emitSymCodeMatches p.1 p.2.2.1; let a2 := emitSymCodeMatches a1.1 p.2.2.2; emitCellGrid Q a2.1 p.2.1 a1.2 a2.2
  have hr3 : Primrec f3 := ((emitCellGrid_primrec Q).comp ((fst.comp r2).pair (hst.pair ((snd.comp r1).pair (snd.comp r2))))).of_eq fun _ => rfl
  have hr4 := emitList_primrec (step := fun (p : Dom) (g : List GateT) (idx : Nat) =>
      emitMux g (if accTable.getD idx false then 1 else 0) ((f3 p).2.getD idx 0) 0)
    (fst.comp hr3) (const (List.range ((Q + 1) * 9))) <| by
    have hidx : Primrec (fun q : Dom × (List GateT × Nat) => q.2.2) := snd.comp snd
    have hc := ite (Primrec.eq.comp ((list_getD false).comp (const accTable) hidx) (const true)) (const 1) (const 0)
    exact (emitMux_primrec.comp ((fst.comp snd).pair (hc.pair (((list_getD 0).comp (snd.comp (hr3.comp fst)) hidx).pair (const 0))))).of_eq fun _ => rfl
  have r5 := emitAny_primrec.comp (fst.comp hr4) (snd.comp hr4)
  have r6 := emitAnd_primrec.comp ((fst.comp r5).pair ((fst.comp hwH).pair (snd.comp hwH)))
  exact (emitAnd_primrec.comp ((fst.comp r6).pair ((snd.comp r5).pair (snd.comp r6)))).of_eq fun _ => rfl

attribute [local irreducible] emitAcceptFromTable

private theorem emitOracleMux_primrec :
    Primrec (fun p : Nat × (List GateT × WireTape) => emitOracleMux p.1 p.2.1 p.2.2) := by
  let Dom := Nat × (List GateT × WireTape)
  have hqt : Primrec (fun p : Dom => p.2.2) := snd.comp snd
  let fqSeq (p : Dom) := (p.2.2.2.1 :: p.2.2.2.2).take p.1
  have hqSeq : Primrec fqSeq := list_take.comp fst (list_cons.comp (fst.comp (snd.comp hqt)) (snd.comp (snd.comp hqt)))
  have r1 := emitList_primrec (step := fun (p : Dom) (g : List GateT) (m : Nat) =>
      let s1 := emitAll g ((List.range m).map fun j => ((fqSeq p).getD j (0, 0)).1)
      let s2 := emitNot s1.1 ((fqSeq p).getD m (0, 0)).1; let s3 := emitAnd s2.1 s1.2 s2.2
      emitAnd (emitOracle s3.1 ((List.range m).map fun j => ((fqSeq p).getD j (0, 0)).2)).1 s3.2
        (emitOracle s3.1 ((List.range m).map fun j => ((fqSeq p).getD j (0, 0)).2)).2)
    (fst.comp snd) (list_range.comp fst) <| by
    have hm : Primrec (fun q : Dom × (List GateT × Nat) => q.2.2) := snd.comp snd
    have hqs := hqSeq.comp (fst (α := Dom) (β := List GateT × Nat))
    have hqs2 := hqs.comp (fst (α := Dom × (List GateT × Nat)) (β := Nat))
    have s1 := emitAll_primrec.comp (fst.comp snd)
      (list_map (list_range.comp hm) (fst.comp ((list_getD ((0 : Nat), (0 : Nat))).comp hqs2 snd)).to₂)
    have s2 := emitNot_primrec.comp (fst.comp s1) (fst.comp ((list_getD ((0 : Nat), (0 : Nat))).comp hqs hm))
    have s3 := emitAnd_primrec.comp ((fst.comp s2).pair ((snd.comp s1).pair (snd.comp s2)))
    have s4 := emitOracle_primrec.comp (fst.comp s3)
      (list_map (list_range.comp hm) (snd.comp ((list_getD ((0 : Nat), (0 : Nat))).comp hqs2 snd)).to₂)
    exact (emitAnd_primrec.comp ((fst.comp s4).pair ((snd.comp s3).pair (snd.comp s4)))).of_eq fun _ => rfl
  exact (emitAny_primrec.comp (fst.comp r1) (snd.comp r1)).of_eq fun _ => rfl

attribute [local irreducible] emitOracleMux

private theorem emitTableauStepFromTables_primrec (Q : Nat)
    (leadsTable : List (List Nat)) (opTable : List (List Bool)) :
    Primrec (fun p : Nat × (List GateT × WireState) =>
      emitTableauStepFromTables Q leadsTable opTable p.1 p.2.1 p.2.2) := by
  let LDom := (List GateT × List Nat) × (Nat × Nat)
  have hleads : Primrec (fun u : LDom =>
      emitList u.1.1 (List.range (Q + 1)) fun g target =>
        let rowModes := leadsTable.getD target []
        let rt := emitList g (List.range ((Q + 1) * 9)) fun gC idx =>
          let cellW := u.1.2.getD idx 0; let mode := rowModes.getD idx 0
          if mode = 1 then emitAnd gC cellW 1 else if mode = 2 then emitAnd gC cellW u.2.2
          else if mode = 3 then emitAnd gC cellW u.2.1 else emitAnd gC 0 0
        emitAny rt.1 rt.2) :=
    emitList_primrec (fst.comp fst) (const (List.range (Q + 1))) <| by
      let SDom := LDom × (List GateT × Nat)
      have hrt := emitList_primrec
        (step := fun (q : SDom) (gC : List GateT) (idx : Nat) =>
          let cellW := q.1.1.2.getD idx 0; let mode := (leadsTable.getD q.2.2 []).getD idx 0
          if mode = 1 then emitAnd gC cellW 1 else if mode = 2 then emitAnd gC cellW q.1.2.2
          else if mode = 3 then emitAnd gC cellW q.1.2.1 else emitAnd gC 0 0)
        (fst.comp snd) (const (List.range ((Q + 1) * 9))) <| by
        let IDom := SDom × (List GateT × Nat)
        have hu : Primrec (fun v : IDom => v.1.1) := fst.comp fst
        have ht : Primrec (fun v : IDom => v.1.2.2) := snd.comp (snd.comp fst)
        have hi : Primrec (fun v : IDom => v.2.2) := snd.comp snd
        have hg : Primrec (fun v : IDom => v.2.1) := fst.comp snd
        have hcw := (list_getD 0).comp (snd.comp (fst.comp hu)) hi
        have hmd := (list_getD 0).comp ((list_getD ([] : List Nat)).comp (const leadsTable) ht) hi
        have ho := fst.comp (snd.comp hu); have hno := snd.comp (snd.comp hu)
        exact (ite (Primrec.eq.comp hmd (const 1)) (emitAnd_primrec.comp (hg.pair (hcw.pair (const 1))))
          (ite (Primrec.eq.comp hmd (const 2)) (emitAnd_primrec.comp (hg.pair (hcw.pair hno)))
            (ite (Primrec.eq.comp hmd (const 3)) (emitAnd_primrec.comp (hg.pair (hcw.pair ho)))
              (emitAnd_primrec.comp (hg.pair (const (0, 0))))))).of_eq fun _ => rfl
      exact (emitAny_primrec.comp (fst.comp hrt) (snd.comp hrt)).of_eq fun _ => rfl
  let ODom := List GateT × List Nat
  have hops : Primrec (fun u : ODom =>
      emitList u.1 (List.range 10) fun g opIdx =>
        let rowOps := opTable.getD opIdx []
        let rt := emitList g (List.range ((Q + 1) * 9)) fun gC idx =>
          if rowOps.getD idx false then emitAnd gC (u.2.getD idx 0) 1 else emitAnd gC 0 0
        emitAny rt.1 rt.2) :=
    emitList_primrec fst (const (List.range 10)) <| by
      let SDom := ODom × (List GateT × Nat)
      have hrt := emitList_primrec
        (step := fun (q : SDom) (gC : List GateT) (idx : Nat) =>
          if (opTable.getD q.2.2 []).getD idx false then emitAnd gC (q.1.2.getD idx 0) 1 else emitAnd gC 0 0)
        (fst.comp snd) (const (List.range ((Q + 1) * 9))) <| by
        let IDom := SDom × (List GateT × Nat)
        have hcw := (list_getD 0).comp (snd.comp (fst.comp (fst (α := SDom) (β := List GateT × Nat)))) (snd.comp snd)
        have ht : Primrec (fun v : IDom => v.1.2.2) := snd.comp (snd.comp fst)
        have hhas := (list_getD false).comp ((list_getD ([] : List Bool)).comp (const opTable) ht) (snd.comp snd)
        have hg : Primrec (fun v : IDom => v.2.1) := fst.comp snd
        exact (ite (Primrec.eq.comp hhas (const true))
          (emitAnd_primrec.comp (hg.pair (hcw.pair (const 1))))
          (emitAnd_primrec.comp (hg.pair (const (0, 0))))).of_eq fun _ => rfl
      exact (emitAny_primrec.comp (fst.comp hrt) (snd.comp hrt)).of_eq fun _ => rfl
  let PDom := (List GateT × List Nat) × (List Nat × (WireTape × WireTape))
  have hpair : Primrec (fun u : PDom =>
      let r8 := emitApplyTapeOps u.1.1 u.2.2.1
        (u.1.2.getD 0 0) (u.1.2.getD 1 0) (u.1.2.getD 2 0) (u.1.2.getD 3 0) (u.1.2.getD 4 0)
      let r9 := emitApplyTapeOps r8.1 u.2.2.2
        (u.1.2.getD 5 0) (u.1.2.getD 6 0) (u.1.2.getD 7 0) (u.1.2.getD 8 0) (u.1.2.getD 9 0)
      (r9.1, (u.2.1, (r8.2, r9.2)))) := by
    have hop (k : Nat) := (list_getD 0).comp (snd.comp (fst (α := List GateT × List Nat) (β := List Nat × (WireTape × WireTape)))) (const k)
    have hr8 := emitApplyTapeOps_primrec.comp ((fst.comp fst).pair ((fst.comp (snd.comp snd)).pair
      ((hop 0).pair ((hop 1).pair ((hop 2).pair ((hop 3).pair (hop 4)))))))
    have hr9 := emitApplyTapeOps_primrec.comp ((fst.comp hr8).pair ((snd.comp (snd.comp snd)).pair
      ((hop 5).pair ((hop 6).pair ((hop 7).pair ((hop 8).pair (hop 9)))))))
    exact ((fst.comp hr9).pair ((fst.comp snd).pair ((snd.comp hr8).pair (snd.comp hr9)))).of_eq fun _ => rfl
  let Dom := Nat × (List GateT × WireState)
  have hgs : Primrec (fun p : Dom => p.2.1) := fst.comp snd
  have hwst : Primrec (fun p : Dom => p.2.2) := snd.comp snd
  have hst := fst.comp hwst; have hwT := fst.comp (snd.comp hwst); have hqT := snd.comp (snd.comp hwst)
  have r1 := emitSymCodeMatches_primrec.comp hgs (fst.comp (snd.comp hwT))
  have r2 := emitSymCodeMatches_primrec.comp (fst.comp r1) (fst.comp (snd.comp hqT))
  have hr3 := (emitCellGrid_primrec Q).comp ((fst.comp r2).pair (hst.pair ((snd.comp r1).pair (snd.comp r2))))
  have hr4 := emitOracleMux_primrec.comp (fst.pair ((fst.comp hr3).pair hqT))
  have hr5 := emitNot_primrec.comp (fst.comp hr4) (snd.comp hr4)
  have hr6 := hleads.comp (((fst.comp hr5).pair (snd.comp hr3)).pair ((snd.comp hr4).pair (snd.comp hr5)))
  have hr7 := hops.comp ((fst.comp hr6).pair (snd.comp hr3))
  exact (hpair.comp (hr7.pair ((snd.comp hr6).pair (hwT.pair hqT)))).of_eq fun _ => rfl

attribute [local irreducible] emitTableauStepFromTables

private theorem tableauIterStep_primrec (Q : Nat) (accTable : List Bool)
    (leadsTable : List (List Nat)) (opTable : List (List Bool)) :
    Primrec (fun p : Nat × (List GateT × (WireState × List Nat)) =>
      tableauIterStep Q accTable leadsTable opTable p.1 p.2) := by
  have hst : Primrec (fun p : Nat × (List GateT × (WireState × List Nat)) => p.2) := snd
  have hwst := fst.comp (snd.comp hst)
  have rAcc := (emitAcceptFromTable_primrec Q accTable).comp
    ((fst.comp hst).pair
      ((fst.comp hwst).pair
        ((fst.comp (snd.comp (fst.comp (snd.comp hwst)))).pair
          (fst.comp (snd.comp (snd.comp (snd.comp hwst)))))))
  have rNext := (emitTableauStepFromTables_primrec Q leadsTable opTable).comp
    (fst.pair ((fst.comp rAcc).pair hwst))
  exact (fst.comp rNext).pair
    ((snd.comp rNext).pair
      (snoc_primrec (snd.comp (snd.comp hst)) (snd.comp rAcc)))

attribute [local irreducible] tableauIterStep

private theorem fields_primrec : Primrec fields :=
  (list_foldl Primrec.id (const []) <| to₂ <|
    list_append.comp (fst.comp snd) (OracleCircuit.unary_primrec.comp (snd.comp snd))).of_eq
    fun us => by
      suffices ∀ pfx : Word, us.foldl (fun acc u => acc ++ unary u) pfx = pfx ++ fields us by simpa using this []
      induction us with | nil => intro pfx; simp [fields] | cons u us ih => intro pfx; simp only [List.foldl_cons, fields, List.flatMap_cons, ih, List.append_assoc]

private theorem encodeGateT_primrec : Primrec encodeGateT :=
  let htag : Primrec (fun g : GateT => g.1) := fst
  let hi : Primrec (fun g : GateT => g.2.1) := fst.comp snd
  let hj : Primrec (fun g : GateT => g.2.2.1) := fst.comp (snd.comp snd)
  let hus : Primrec (fun g : GateT => g.2.2.2) := snd.comp (snd.comp snd)
  ite (Primrec.eq.comp htag (const 0)) (const [false, false, false])
    (ite (Primrec.eq.comp htag (const 1)) (const [false, false, true])
    (ite (Primrec.eq.comp htag (const 2)) (list_append.comp (const [false, true, false]) (OracleCircuit.unary_primrec.comp hi))
    (ite (Primrec.eq.comp htag (const 3)) (list_append.comp (const [false, true, true]) (OracleCircuit.unary_primrec.comp hi))
    (ite (Primrec.eq.comp htag (const 4)) (list_append.comp (list_append.comp (const [true, false, false])
      (OracleCircuit.unary_primrec.comp hi)) (OracleCircuit.unary_primrec.comp hj))
    (ite (Primrec.eq.comp htag (const 5)) (list_append.comp (list_append.comp (const [true, false, true])
      (OracleCircuit.unary_primrec.comp (list_length.comp hus))) (fields_primrec.comp hus))
      (const [false, false, false]))))))

private theorem encodeGatesT_primrec : Primrec (fun gs : List GateT => encodeGates (gs.map toGate)) :=
  (list_foldl Primrec.id (const []) <| to₂ <|
    list_append.comp (fst.comp snd) (encodeGateT_primrec.comp (snd.comp snd))).of_eq
    fun gs => by
      suffices ∀ pfx : Word, gs.foldl (fun acc g => acc ++ encodeGateT g) pfx = pfx ++ encodeGates (gs.map toGate) by simpa using this []
      induction gs with
      | nil => intro pfx; simp [encodeGates]
      | cons g gs ih => intro pfx; rw [List.foldl_cons, ih (pfx ++ encodeGateT g), encodeGateT_eq]; simp [encodeGates, List.append_assoc]

/-- The circuit encoding emitted by `compileOracleVerifier` is primitive recursive in `x`. -/
theorem compileOracleVerifier_encode_primrec (e_V c_V k_V c_w k_w : Nat) :
    Primrec (fun x : Word => OracleCircuit.encode (compileOracleVerifier e_V c_V k_V c_w k_w x)) := by
  let p := decodeProgram e_V; let Q := p.length
  let accTable := (List.range ((Q + 1) * 9)).map (isAcceptCell p)
  let leadsTable := (List.range (Q + 1)).map fun target =>
    (List.range ((Q + 1) * 9)).map fun idx => cellLeadsToState p (idx / 9) ((idx % 9) / 3) (idx % 3) target
  let opTable := (List.range 10).map fun opIdx =>
    (List.range ((Q + 1) * 9)).map fun idx => cellHasOp p (idx / 9) ((idx % 9) / 3) (idx % 3) (opIdx + 1)
  have hW := nat_mul.comp (const c_w) (ClockedDiagonal.pow_primrec.comp (succ.comp (list_length (α := Bool))) (const k_w))
  have hpre := list_append.comp (OracleCircuit.unary_primrec.comp (list_length (α := Bool))) Primrec.id
  have hP := list_length.comp hpre
  have hT := nat_mul.comp (const c_V) (ClockedDiagonal.pow_primrec.comp (succ.comp (nat_add.comp hP hW)) (const k_V))
  have hM := succ.comp (nat_add.comp (nat_add.comp hP hW) hT)
  have hvc := nat_mul.comp (const 2) hW
  have hr1 := emitList_primrec (step := fun (x : Word) (g : List GateT) (i : Nat) => emitInput (2 * (c_w * (x.length + 1) ^ k_w)) g i)
    (const baseGates) (list_range.comp hW) ((emitInput_primrec.comp ((hvc.comp fst).pair snd)).of_eq fun _ => rfl)
  have hr2 := emitList_primrec (step := fun (x : Word) (g : List GateT) (i : Nat) => emitInput (2 * (c_w * (x.length + 1) ^ k_w)) g (c_w * (x.length + 1) ^ k_w + i))
    (fst.comp hr1) (list_range.comp hW)
    ((emitInput_primrec.comp ((hvc.comp fst).pair ((fst.comp snd).pair (nat_add.comp (hW.comp fst) (snd.comp snd))))).of_eq fun _ => rfl)
  let M3Dom := (List GateT × List Nat) × Nat
  have hmono3 : Primrec (fun u : M3Dom => emitList u.1.1 (List.range (u.2 - 1)) fun g i =>
      let s1 := emitNot g (u.1.2.getD i 0); let s2 := emitAnd s1.1 (u.1.2.getD (i + 1) 0) s1.2; emitNot s2.1 s2.2) :=
    emitList_primrec (fst.comp fst) (list_range.comp (nat_sub.comp snd (const 1))) <| by
      have hw := snd.comp (fst.comp (fst (α := M3Dom) (β := List GateT × Nat)))
      have hi : Primrec (fun q : M3Dom × (List GateT × Nat) => q.2.2) := snd.comp snd
      have s1 := emitNot_primrec.comp (fst.comp snd) ((list_getD 0).comp hw hi)
      have s2 := emitAnd_primrec.comp ((fst.comp s1).pair (((list_getD 0).comp hw (succ.comp hi)).pair (snd.comp s1)))
      exact (emitNot_primrec.comp (fst.comp s2) (snd.comp s2)).of_eq fun _ => rfl
  have hr3 := hmono3.comp (hr2.pair hW)
  have hr4 := emitAll_primrec.comp (fst.comp hr3) (snd.comp hr3)
  have hinitSyms :=
    let hib := ite (Primrec.eq.comp (snd (α := Word) (β := Bool)) (const true)) (const 1) (const 0)
    list_append.comp (list_append.comp (list_map hpre ((const (1 : Nat)).pair hib).to₂)
      (list_map (list_range.comp hW) (((list_getD 0).comp (snd.comp (hr2.comp fst)) snd).pair ((list_getD 0).comp (snd.comp (hr1.comp fst)) snd)).to₂))
      (list_replicate_primrec (nat_add.comp hT (const 2)) (const ((0 : Nat), (0 : Nat))))
  have hrepM := list_replicate_primrec hM (const ((0 : Nat), (0 : Nat)))
  have hwst0 := (const (1 :: List.replicate Q 0)).pair
    ((hrepM.pair ((option_getD.comp (list_head?.comp hinitSyms) (const ((0 : Nat), (0 : Nat)))).pair (list_tail.comp hinitSyms))).pair
      (hrepM.pair ((const ((0 : Nat), (0 : Nat))).pair hrepM)))
  have hr5 := nat_iterate hT ((fst.comp hr4).pair (hwst0.pair (const ([] : List Nat))))
    ((tableauIterStep_primrec Q accTable leadsTable opTable).comp ((hT.comp fst).pair snd)).to₂
  have hwst5 := fst.comp (snd.comp hr5)
  have hr6 := (emitAcceptFromTable_primrec Q accTable).comp ((fst.comp hr5).pair ((fst.comp hwst5).pair
    ((fst.comp (snd.comp (fst.comp (snd.comp hwst5)))).pair (fst.comp (snd.comp (snd.comp (snd.comp hwst5)))))))
  have haccW := snoc_primrec (snd.comp (snd.comp hr5)) (snd.comp hr6)
  let S7Dom := (List GateT × (List Nat × List Nat)) × (Nat × Nat)
  have hsel7 : Primrec (fun u : S7Dom => emitList u.1.1 (List.range (u.2.1 + 1)) fun g L =>
      let rSel :=
        if u.2.1 = 0 then emitAnd g 1 1 else if L = 0 then emitNot g (u.1.2.1.getD 0 0)
        else if L < u.2.1 then let gn := emitNot g (u.1.2.1.getD L 0); emitAnd gn.1 (u.1.2.1.getD (L - 1) 0) gn.2
        else emitAnd g (u.1.2.1.getD (u.2.1 - 1) 0) 1
      emitAnd rSel.1 rSel.2 (u.1.2.2.getD (c_V * (u.2.2 + L + 1) ^ k_V) 0)) :=
    emitList_primrec (fst.comp fst) (list_range.comp (succ.comp (fst.comp snd))) <| by
      let IDom := S7Dom × (List GateT × Nat)
      have hWx : Primrec (fun q : IDom => q.1.2.1) := fst.comp (snd.comp fst)
      have hPx : Primrec (fun q : IDom => q.1.2.2) := snd.comp (snd.comp fst)
      have hr2w : Primrec (fun q : IDom => q.1.1.2.1) := fst.comp (snd.comp (fst.comp fst))
      have hacc : Primrec (fun q : IDom => q.1.1.2.2) := snd.comp (snd.comp (fst.comp fst))
      have hL : Primrec (fun q : IDom => q.2.2) := snd.comp snd
      have hg : Primrec (fun q : IDom => q.2.1) := fst.comp snd
      have gn := emitNot_primrec.comp hg ((list_getD 0).comp hr2w hL)
      have rSel := ite (Primrec.eq.comp hWx (const 0)) (emitAnd_primrec.comp (hg.pair (const (1, 1))))
        (ite (Primrec.eq.comp hL (const 0)) (emitNot_primrec.comp hg ((list_getD 0).comp hr2w (const 0)))
          (ite (nat_lt.comp hL hWx)
            (emitAnd_primrec.comp ((fst.comp gn).pair (((list_getD 0).comp hr2w (nat_sub.comp hL (const 1))).pair (snd.comp gn))))
            (emitAnd_primrec.comp (hg.pair (((list_getD 0).comp hr2w (nat_sub.comp hWx (const 1))).pair (const 1))))))
      have htL := nat_mul.comp (const c_V) (ClockedDiagonal.pow_primrec.comp (succ.comp (nat_add.comp hPx hL)) (const k_V))
      exact (emitAnd_primrec.comp ((fst.comp rSel).pair ((snd.comp rSel).pair ((list_getD 0).comp hacc htL)))).of_eq fun _ => rfl
  have hr7 := hsel7.comp (((fst.comp hr6).pair ((snd.comp hr2).pair haccW)).pair (hW.pair hP))
  have hr8 := emitAny_primrec.comp (fst.comp hr7) (snd.comp hr7)
  have hr9 := emitAnd_primrec.comp ((fst.comp hr8).pair ((snd.comp hr4).pair (snd.comp hr8)))
  have hTuple : Primrec (compileVerifierTuple Q accTable leadsTable opTable c_V k_V c_w k_w) :=
    (hvc.pair hr9).of_eq fun _ => rfl
  have hEncTuple := list_append.comp (list_append.comp (list_append.comp
      (OracleCircuit.unary_primrec.comp (fst (α := Nat) (β := List GateT × Nat)))
      (OracleCircuit.unary_primrec.comp (list_length.comp (fst.comp snd))))
      (OracleCircuit.unary_primrec.comp (snd.comp snd))) (encodeGatesT_primrec.comp (fst.comp snd))
  exact (hEncTuple.comp hTuple).of_eq fun x => by
    simp only [compileOracleVerifier, OracleCircuit.encode, List.length_map, p, Q, accTable, leadsTable, opTable]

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
