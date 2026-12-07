import PNP.ClockedGSTRefuterCore

/-!
# Polynomial-Time `BinaryMachine` Cook–Levin Tableau Emitter

Constructs the register-indexed `BinaryMachine` control combinators and direct
Cook–Levin CNF/formula emitter used by `PNP.ClockedGSTRefuter`:

1. **Multi-Register Control Combinators (`seqList`, `forLoopBlock`, `forResetBlock`,
   `dropMiddleFields`):** Provides polynomial-time register-indexed loops, unary
   register bit scans (`emitLen8`, `emitNot8`), and field deletion over the 8-register
   tape layout.
2. **Setup Stage (`clSetupBlock`):** Materializes all `8` unary/witness coordinate
   registers `[xs, 1^m, 1^T, 1^(T+m+1), 1^(T+2), 1^(2T+m), 1^W, 1^R]` from `[xs]`
   (`m = xs.length`, `T = Tc * (m + 1) ^ Tk`) in explicit polynomial time.
3. **Tableau Stream Body Emitter (`clEmitBodyBlock`):** Evaluates `clInitConstraints`,
   the `T`-round `clRowStepConstraints`, and `clAcceptExpr` onto the trailing output
   field in `clEmitBodyCost p * (F + OutMax + 10) ^ 5` transitions, writing
   `SATCertificate.encodeFormula (clFormula p m T)` bit-for-bit.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.ClockedGSTTableauEmitter

open PNP.BinaryMachine PNP.BinarySubroutineComposition PNP.BinaryBlock
open PNP.ClockedSearch PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.SATUniversalSearch
open PNP.OptimalProofSystems
open PNP.UniformSATRefuter hiding Word
open PNP.WindowCollapseAndMetaComplexity hiding Word
open PNP.FramedCallLayout (blanks)
open PNP.ClockedGSTRefuter hiding Word

/-- Decompose `Installed (B₁.seq B₂)` into its left sub-block `Installed B₁`. -/
theorem sl {m : Nat} {B₁ : Block 1} {B₂ : Block (m + 1)} {p : Program}
    {base : Nat} {exits : Fin (m + 1) → Nat} (h : Installed (B₁.seq B₂) p base exits) :
    Installed B₁ p base (exits1 (entry B₂ (base + B₁.len) exits)) :=
  h.seq_left (Or.inl (Nat.succ_pos m))

/-- Decompose `Installed (B.seq2 C₀ C₁)` into `B`, `C₀`, and `C₁`. -/
theorem s2p {m : Nat} {B : Block 2} {C₀ C₁ : Block (m + 1)} {p : Program}
    {base : Nat} {exits : Fin (m + 1) → Nat} (h : Installed (B.seq2 C₀ C₁) p base exits) :
    Installed B p base
      (exits2 (entry C₀ (base + B.len) exits) (entry C₁ (base + B.len + C₀.len) exits)) ∧
    Installed C₀ p (base + B.len) exits ∧ Installed C₁ p (base + B.len + C₀.len) exits :=
  h.seq2_parts (Or.inl (Nat.succ_pos m)) (Or.inl (Nat.succ_pos m))

/-- Merge adjacent `encodeFields` tape segments into one appended field list. -/
theorem ef_app (a b : List Word) (M : Nat) :
    encodeFields a ++ (encodeFields b ++ blanks M) = encodeFields (a ++ b) ++ blanks M := by
  rw [← List.append_assoc, ← encodeFields_append]

/-- Additivity of `fieldsCost` under list concatenation. -/
theorem fc_app (a b : List Word) : fieldsCost (a ++ b) = fieldsCost a + fieldsCost b := by
  induction a with
  | nil => simp [fieldsCost]
  | cons _ _ ih => simp [fieldsCost, ih, Nat.add_assoc]

/-- Unfold `fieldsCost` on a non-empty list `(w :: ws)`. -/
theorem fc_cons (w : Word) (ws : List Word) :
    fieldsCost (w :: ws) = w.length + 2 + fieldsCost ws := by
  simp only [fieldsCost, List.foldr_cons]

/-- `fieldsCost` of the empty list is `0`. -/
theorem fc_nil : fieldsCost [] = 0 := rfl

/-! ## Section 3: Direct Cook–Levin Formula Compiler and `BinaryMachine` Emitter

Constructs a direct, stack-free tableau satisfiability compiler `clFormula p m T`
for any fixed `BinaryMachine.Program` `p`, input bit-length `m`, and step bound `T`,
using flat prefix-conjunction and prefix-disjunction streams (`conjStream`,
`disjStream`), together with an explicit polynomial-time `BinaryMachine` emitter
`clEmitBlock p Tc Tk` that writes `encodeFormula (clFormula p m (Tc * (m + 1) ^ Tk))`
onto tape from `[xs]` (`|xs| = m`). -/

private theorem countP_id_append_word (a b : Word) :
    (a ++ b).countP id = a.countP id + b.countP id := by
  induction a with
  | nil => simp only [List.nil_append, List.countP_nil, Nat.zero_add]
  | cons x a ih =>
      cases x
      · simp only [List.cons_append, List.countP_cons, id_eq, Bool.false_eq_true, ↓reduceIte,
          Nat.add_zero, ih]
      · simp only [List.cons_append, List.countP_cons, id_eq, ↓reduceIte, ih]; omega

private theorem countP_id_add_not (w : Word) :
    w.countP id + w.countP not = w.length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
      cases b <;> simp only [List.countP_cons, id_eq, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega

private theorem countP_id_replicate_true_word (n : Nat) :
    (List.replicate n true).countP id = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, List.countP_cons, id_eq, ↓reduceIte, ih]

private theorem flatMap_if_not_true (w : Word) :
    w.flatMap (fun b => if b then [] else [true]) = List.replicate (w.countP not) true := by
  induction w with
  | nil => rfl
  | cons b w ih =>
      cases b
      · simp only [List.flatMap_cons, Bool.false_eq_true, ↓reduceIte, List.singleton_append,
          List.countP_cons, Bool.not_false, List.replicate_succ, ih]
      · simp only [List.flatMap_cons, ↓reduceIte, List.nil_append, List.countP_cons,
          Bool.not_true, Bool.false_eq_true, Nat.add_zero, ih]

private theorem skipFieldLeft_anyHead_exec_local {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed SATUniversalSearch.skipFieldLeft p base exits)
    (w : Word) (L : List Symbol) (s : Symbol) (R : List Symbol) :
    Executes (step p) (base, w.reverse.map some ++ none :: L, s, R) (w.length + 2)
      (exits 0, L, none, w.map some ++ s :: R) := by
  have ha := sl h; have hl := h.seq_right.loop (by decide)
  have hloop : ∀ (u : Word) (R' : List Symbol),
      Executes (step p)
        (base + 1, (u.map some ++ none :: L).tail, (u.map some ++ none :: L).head?.getD none, R')
        (u.length + 1) (exits 0, L, none, u.reverse.map some ++ R') := by
    intro u; induction u with
    | nil => intro R'; simpa [action, write] using Block.branch3_exec hl (t := (L, none, R')) rfl
    | cons b u ih =>
        intro R'
        have hs : Executes (step p) (base + 1, u.map some ++ none :: L, some b, R') 1
            (base + 1, left (u.map some ++ none :: L, some b, R')) := by
          cases b <;> exact Block.branch3_exec hl (t := (u.map some ++ none :: L, _, R'))
            (t' := left (u.map some ++ none :: L, _, R')) (by simp [action])
        simpa [left, List.length_cons, Nat.add_comm 1, List.reverse_cons, List.append_assoc] using
          execComp hs (ih (some b :: R'))
  have h1 := Block.atom_exec ha (t := (w.reverse.map some ++ none :: L, s, R))
    (t' := left (w.reverse.map some ++ none :: L, s, R)) (by simp [action])
  have h2 := hloop w.reverse (s :: R); rw [List.reverse_reverse] at h2
  simpa [left, entry, List.map_reverse, Nat.add_comm 1] using execComp h1 h2

/-- Sequence a list of 1-exit `BinaryMachine` blocks sequentially, using a 1-step no-op
(`Block.atom 3`, write blank) when the list is empty. -/
def seqList : List (Block 1) → Block 1
  | [] => Block.atom 3
  | [b] => b
  | b :: c :: cs => b.seq (seqList (c :: cs))

/-- `seqList bs` has strictly positive state count when every block in `bs` does. -/
@[simp] theorem seqList_len_pos (bs : List (Block 1))
    (hbs : ∀ b ∈ bs, 0 < b.len) : 0 < (seqList bs).len := by
  match bs with
  | [] => simp [seqList, Block.atom]
  | [b] => exact hbs b (by simp)
  | b :: c :: cs =>
      simp only [seqList, Block.seq_len]
      exact Nat.add_pos_left (hbs b (by simp)) _

/-- Non-destructively test whether a field `bits` contains at least one `true` bit:
exits `0` if `bits.countP id = 0`, exits `1` if `0 < bits.countP id`, leaving the tape
completely unchanged. -/
def hasTrueBlock : Block 2 :=
  (Block.atom 2).seq
    ((Block.loop (Block.branch3 (0, 3) (1, 2) (0, 5))).seq
      ((Block.branch3 (0, 3) (1, 5) (1, 5)).seq2
        (SATUniversalSearch.skipFieldLeft.retarget (fun _ => 0))
        (SATUniversalSearch.skipFieldLeft.retarget (fun _ => 1))))

/-- `hasTrueBlock` has strictly positive state count. -/
@[simp] theorem hasTrueBlock_len_pos : 0 < hasTrueBlock.len := by
  unfold hasTrueBlock; decide

/-- Execution specification for `hasTrueBlock`: preserves `(L, none, bits.map some ++ none :: r)`
and routes to exit `0` iff `bits.countP id = 0` within `2 * bits.length + 6` steps. -/
theorem hasTrueBlock_exec {p : Program} {base : Nat} {exits : Fin 2 → Nat}
    (h : Installed hasTrueBlock p base exits) (bits : Word) (L r : List Symbol) :
    (bits.countP id = 0 → ∃ t ≤ 2 * bits.length + 6,
      Executes (step p) (base, L, none, bits.map some ++ none :: r) t
        (exits 0, L, none, bits.map some ++ none :: r)) ∧
    (0 < bits.countP id → ∃ t ≤ 2 * bits.length + 6,
      Executes (step p) (base, L, none, bits.map some ++ none :: r) t
        (exits 1, L, none, bits.map some ++ none :: r)) := by
  have iA := sl h; have iL := sl h.seq_right; have hl := iL.loop (by decide)
  obtain ⟨iB, iS0, iS1⟩ := s2p h.seq_right.seq_right
  have hentB' : entry ((Block.branch3 (0, 3) (1, 5) (1, 5)).seq2
      (SATUniversalSearch.skipFieldLeft.retarget (fun _ => 0))
      (SATUniversalSearch.skipFieldLeft.retarget (fun _ => 1)))
      (base + 1 + 1) exits = base + 2 := by rw [entry_of_pos (by decide)]
  have h1 := Block.atom_exec iA (t := (L, none, bits.map some ++ none :: r))
    (t' := right (L, none, bits.map some ++ none :: r)) (by simp [action])
  rw [exits1_app, entry_of_pos (by decide)] at h1
  have h1' : Executes (step p) (base, L, none, bits.map some ++ none :: r) 1
      (base + 1, none :: L, (bits.map some ++ none :: r).head?.getD none,
        (bits.map some ++ none :: r).tail) := by simpa only [right, Block.atom] using h1
  have hstepF : ∀ (pre' post' : Word), Executes (step p)
      (base + 1, pre'.reverse.map some ++ none :: L, some false, post'.map some ++ none :: r) 1
      (base + 1, some false :: (pre'.reverse.map some ++ none :: L),
        (post'.map some ++ none :: r).head?.getD none, (post'.map some ++ none :: r).tail) :=
    fun pre' post' => by
      simpa only [exits2_one, right, Block.atom, Block.loop] using Block.branch3_exec hl
        (t := (pre'.reverse.map some ++ none :: L, some false, post'.map some ++ none :: r))
        (t' := right (pre'.reverse.map some ++ none :: L, some false, post'.map some ++ none :: r))
        (by simp [action])
  have hloop_zero : ∀ (post pre : Word), post.countP id = 0 →
      Executes (step p) (base + 1, pre.reverse.map some ++ none :: L,
        (post.map some ++ none :: r).head?.getD none, (post.map some ++ none :: r).tail)
        (post.length + 1) (base + 2, (pre ++ post).reverse.map some ++ none :: L, none, r) := by
    intro post; induction post with
    | nil => intro pre _; simpa [hentB', exits2_zero, action, write, Block.atom, Block.loop] using
        Block.branch3_exec hl (t := (pre.reverse.map some ++ none :: L, none, r)) rfl
    | cons b post ih =>
        intro pre hpost; cases b
        · have hrest := ih (pre ++ [false]) (by simpa [List.countP_cons] using hpost)
          rw [show (pre ++ [false]).reverse.map some ++ none :: L =
            some false :: (pre.reverse.map some ++ none :: L) by simp] at hrest
          simpa [List.length_cons, Nat.add_comm 1, List.append_assoc] using
            execComp (hstepF pre post) hrest
        · simp [List.countP_cons] at hpost
  have hloop_pos : ∀ (post pre : Word), 0 < post.countP id →
      ∃ p₁ p₂ : Word, post = p₁ ++ true :: p₂ ∧
        Executes (step p) (base + 1, pre.reverse.map some ++ none :: L,
          (post.map some ++ none :: r).head?.getD none, (post.map some ++ none :: r).tail)
          (p₁.length + 1)
          (base + 2, (pre ++ p₁).reverse.map some ++ none :: L, some true, p₂.map some ++ none :: r) := by
    intro post; induction post with
    | nil => intro pre hp; simp at hp
    | cons b post ih =>
        intro pre hp; cases b
        · obtain ⟨p₁, p₂, hpeq, hrest⟩ := ih (pre ++ [false]) (by simpa [List.countP_cons] using hp)
          rw [show (pre ++ [false]).reverse.map some ++ none :: L =
            some false :: (pre.reverse.map some ++ none :: L) by simp] at hrest
          refine ⟨false :: p₁, p₂, by simp [hpeq], ?_⟩
          simpa [List.length_cons, Nat.add_comm 1, List.append_assoc] using
            execComp (hstepF pre post) hrest
        · have hs := Block.branch3_exec hl
            (t := (pre.reverse.map some ++ none :: L, some true, post.map some ++ none :: r))
            (t' := write (some true)
              (pre.reverse.map some ++ none :: L, some true, post.map some ++ none :: r))
            (by simp [action])
          exact ⟨[], post, rfl, by simpa [hentB', exits2_zero, write, Block.atom, Block.loop] using hs⟩
  refine ⟨fun hzero => ?_, fun hpos => ?_⟩
  · have h2 := hloop_zero bits [] hzero
    simp only [List.reverse_nil, List.map_nil, List.nil_append] at h2
    have h3 := Block.branch3_exec iB (t := (bits.reverse.map some ++ none :: L, none, r)) rfl
    simp only [exits2_zero, entry_of_pos (by simp [SATUniversalSearch.skipFieldLeft] :
      0 < (SATUniversalSearch.skipFieldLeft.retarget (fun _ => 0)).len), action, write] at h3
    exact ⟨1 + ((bits.length + 1) + (1 + (bits.length + 2))), by omega,
      execComp h1' (execComp h2 (execComp h3 (SATUniversalSearch.skipFieldLeft_exec iS0.retarget bits L r)))⟩
  · obtain ⟨p₁, p₂, hbeq, h2⟩ := hloop_pos bits [] hpos
    simp only [List.reverse_nil, List.map_nil, List.nil_append] at h2
    have h3 := Block.branch3_exec iB
      (t := (p₁.reverse.map some ++ none :: L, some true, p₂.map some ++ none :: r)) rfl
    simp only [exits2_one, entry_of_pos (by simp [SATUniversalSearch.skipFieldLeft] :
      0 < (SATUniversalSearch.skipFieldLeft.retarget (fun _ => 1)).len), action, write] at h3
    have h4 := skipFieldLeft_anyHead_exec_local iS1.retarget p₁ L (some true) (p₂.map some ++ none :: r)
    rw [show p₁.map some ++ some true :: (p₂.map some ++ none :: r) = bits.map some ++ none :: r by
      rw [hbeq]; simp [List.map_append, List.append_assoc]] at h4
    have hp1 : p₁.length < bits.length := by rw [hbeq]; simp
    exact ⟨1 + ((p₁.length + 1) + (1 + (p₁.length + 2))), by omega,
      execComp h1' (execComp h2 (execComp h3 h4))⟩

attribute [irreducible] hasTrueBlock

/-- Overwrite every bit of a field `w` in place with `true`, preserving field length
`w.length` and returning to the field's leading blank separator. -/
def fillTrueBlock : Block 1 :=
  (Block.atom 2).seq
    ((Block.loop
      ((Block.branch3 (0, 3) (1, 5) (1, 5)).seq2
        ((SATUniversalSearch.passJump (0 : Fin 1)).retarget (fun _ => 0))
        ((Block.atom 2).retarget (fun _ => 1)))).seq
      SATUniversalSearch.skipFieldLeft)

/-- `fillTrueBlock` has strictly positive state count. -/
@[simp] theorem fillTrueBlock_len_pos : 0 < fillTrueBlock.len := by
  unfold fillTrueBlock; decide

/-- Execution specification for `fillTrueBlock`: overwrites `w` with `List.replicate w.length true`
and returns to `(exits 0, L, none, ...)` in at most `3 * w.length + 5` steps. -/
theorem fillTrueBlock_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed fillTrueBlock p base exits) (w : Word) (L r : List Symbol) :
    ∃ t ≤ 3 * w.length + 5,
      Executes (step p) (base, L, none, w.map some ++ none :: r) t
        (exits 0, L, none, (List.replicate w.length true).map some ++ none :: r) := by
  unfold fillTrueBlock at h
  let lbody : Block 2 := (Block.branch3 (0, 3) (1, 5) (1, 5)).seq2
    ((SATUniversalSearch.passJump (0 : Fin 1)).retarget (fun _ => 0))
    ((Block.atom 2).retarget (fun _ => 1))
  change Installed ((Block.atom 2).seq ((Block.loop lbody).seq SATUniversalSearch.skipFieldLeft))
    p base exits at h
  have iA := sl h; have iL := sl h.seq_right; have hl := iL.loop (by decide)
  have iSk := h.seq_right.seq_right; obtain ⟨iBr, iJ0, iA2⟩ := s2p hl
  have h1 := Block.atom_exec iA (t := (L, none, w.map some ++ none :: r))
    (t' := right (L, none, w.map some ++ none :: r)) (by simp [action])
  rw [exits1_app, entry_of_pos (by decide)] at h1
  have hentSk : entry SATUniversalSearch.skipFieldLeft (base + 1 + lbody.len) exits = base + 4 := by
    rw [entry_of_pos (by simp)]
    simp [lbody, Block.seq2_len, Block.branch3_len, Block.retarget_len,
      Block.atom_len, SATUniversalSearch.passJump_len]
  have hloop : ∀ (post pre : Word), Executes (step p)
      (base + 1, (List.replicate pre.length true).reverse.map some ++ none :: L,
        (post.map some ++ none :: r).head?.getD none, (post.map some ++ none :: r).tail)
      (2 * post.length + 2)
      (base + 4, (List.replicate (pre.length + post.length) true).reverse.map some ++
        none :: L, none, r) := by
    intro post; induction post with
    | nil =>
        intro pre
        have s1 := Block.branch3_exec iBr
          (t := ((List.replicate pre.length true).reverse.map some ++ none :: L, none, r)) rfl
        simp only [exits2_zero, action, write] at s1; rw [entry_of_pos (by simp)] at s1
        simpa [hentSk, Block.loop_len, Block.atom_len] using execComp s1
          (SATUniversalSearch.passJump_exec iJ0.retarget
            ((List.replicate pre.length true).reverse.map some ++ none :: L, none, r))
    | cons b post ih =>
        intro pre
        have hb := Block.branch3_exec iBr
          (t := ((List.replicate pre.length true).reverse.map some ++ none :: L, some b,
            post.map some ++ none :: r))
          (t' := write (some true) ((List.replicate pre.length true).reverse.map some ++
            none :: L, some b, post.map some ++ none :: r)) (by cases b <;> rfl)
        have hstep1 : Executes (step p)
            (base + 1, (List.replicate pre.length true).map some ++ none :: L,
              some b, post.map some ++ none :: r) 1
            (base + 3, (List.replicate pre.length true).map some ++ none :: L,
              some true, post.map some ++ none :: r) := by
          cases b <;>
          · simp only [exits2_one, write] at hb; rw [entry_of_pos (by simp)] at hb
            simpa [lbody, Block.branch3_len, Block.retarget_len, SATUniversalSearch.passJump_len,
              List.reverse_replicate] using hb
        have hstep2 := Block.atom_exec iA2.retarget
          (t := ((List.replicate pre.length true).map some ++ none :: L,
            some true, post.map some ++ none :: r))
          (t' := right ((List.replicate pre.length true).map some ++ none :: L,
            some true, post.map some ++ none :: r)) (by simp [action])
        simp only [right, Block.atom_len, Block.branch3_len, Block.retarget_len,
          SATUniversalSearch.passJump_len, exits2_one] at hstep2
        rw [show base + 1 + 1 + 1 = base + 3 from rfl] at hstep2
        have ih' := ih (pre ++ [true])
        rw [show (pre ++ [true]).length = pre.length + 1 by simp,
          List.reverse_replicate, List.replicate_succ, List.map_cons] at ih'
        have hjoin := execComp hstep1 (execComp hstep2 ih')
        rw [show pre.length + 1 + post.length = pre.length + (post.length + 1) by omega,
          show 1 + (1 + (2 * post.length + 2)) = 2 * (post.length + 1) + 2 by omega] at hjoin
        simpa [List.reverse_replicate] using hjoin
  have h2 := hloop w []; simp only [List.length_nil, List.replicate_zero, List.reverse_nil,
    List.map_nil, List.nil_append, Nat.zero_add] at h2
  have h3 := SATUniversalSearch.skipFieldLeft_exec iSk (List.replicate w.length true) L r
  rw [List.reverse_replicate] at h2 h3; rw [← hentSk] at h2
  have h1' : Executes (step p) (base, L, none, w.map some ++ none :: r) 1
      (base + 1, none :: L, (w.map some ++ none :: r).head?.getD none,
        (w.map some ++ none :: r).tail) := by simpa only [right, Block.atom] using h1
  refine ⟨1 + ((2 * w.length + 2) + ((List.replicate w.length true).length + 2)),
    by simp only [List.length_replicate]; omega, execComp h1' (execComp h2 h3)⟩

attribute [irreducible] fillTrueBlock

/-- Execute `body` once for each `true` bit remaining in field `k` (with `(regs[k]).countP not`
tracking the `0`-based iteration index during `body`), flipping one `true` to `false` after
each call until field `k` holds zero `true` bits. -/
def forLoopBlock (k : Nat) (body : Block 1) : Block 1 :=
  Block.loop
    ((acrossFields2 k hasTrueBlock).seq2
      ((SATUniversalSearch.passJump (0 : Fin 1)).retarget (fun _ => 0))
      ((body.seq
        (SATUniversalSearch.acrossFields1 k
          (OptimalProofSystems.unaryDecInPlaceBlock.retarget (fun _ => 0)))).retarget
        (fun _ => 1)))

/-- `forLoopBlock k body` always has strictly positive state count. -/
@[simp] theorem forLoopBlock_len_pos (k : Nat) (body : Block 1) :
    0 < (forLoopBlock k body).len := by
  unfold forLoopBlock
  simp only [Block.loop_len, Block.seq2_len]
  exact Nat.add_pos_left (Nat.add_pos_left (by simp only [acrossFields2_len]; omega) _) _

/-- Execute `forLoopBlock k body`, then reset counter field `k` back to all `true` bits. -/
def forResetBlock (k : Nat) (body : Block 1) : Block 1 :=
  (forLoopBlock k body).seq (SATUniversalSearch.acrossFields1 k fillTrueBlock)

/-- `forResetBlock k body` always has strictly positive state count. -/
@[simp] theorem forResetBlock_len_pos (k : Nat) (body : Block 1) :
    0 < (forResetBlock k body).len := by
  unfold forResetBlock
  simp only [Block.seq_len]
  exact Nat.add_pos_left (forLoopBlock_len_pos k body) _

private theorem list_eq_take_cons_drop {xs : List Word} {k : Nat} (hk : k < xs.length) :
    xs = xs.take k ++ [xs[k]'hk] ++ xs.drop (k + 1) := by
  conv_lhs => rw [← List.take_append_drop k xs, List.drop_eq_getElem_cons hk]
  simp

private theorem list_set_eq_take_cons_drop {xs : List Word} {k : Nat} (hk : k < xs.length)
    (x : Word) : xs.set k x = xs.take k ++ [x] ++ xs.drop (k + 1) := by
  induction xs generalizing k with
  | nil => simp at hk
  | cons a xs ih =>
      cases k with
      | zero => simp
      | succ k => simp at hk; simp [ih hk]

private theorem pre_ctr_fc_le {regs : List Word} {k F : Nat} (hk : k < regs.length)
    (hF : fieldsCost regs ≤ F) : fieldsCost (regs.take k) + (regs[k]'hk).length ≤ F := by
  have := hF; conv_lhs at this => rw [list_eq_take_cons_drop hk]
  rw [fc_app, fc_app, fc_cons] at this; omega

private theorem forLoopBlock_exec_aux {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (k : Nat) {body : Block 1} (hbody_pos : 0 < body.len)
    (h : Installed (forLoopBlock k body) p base exits)
    (P : List Word → Word → Prop) (F OutMax StepBnd : Nat)
    (hstep : ∀ (regs : List Word) (out : Word) (M b_sub : Nat) (ex_sub : Fin 1 → Nat)
      (hk : k < regs.length),
      P regs out → fieldsCost regs ≤ F → out.length ≤ OutMax →
      0 < (regs[k]'hk).countP id → Installed body p b_sub ex_sub →
      ∃ t M' regs' out', ∃ hlen' : regs'.length = regs.length,
        t ≤ StepBnd ∧ regs'[k]'(hlen' ▸ hk) = regs[k]'hk ∧
        fieldsCost regs' ≤ F ∧ out'.length ≤ OutMax ∧
        (∀ ctr' : Word, ctr'.length = (regs[k]'hk).length →
          ctr'.countP id + 1 = (regs[k]'hk).countP id → P (regs'.set k ctr') out') ∧
        Executes (step p) (b_sub, [], none, encodeFields (regs ++ [out]) ++ blanks M) t
          (ex_sub 0, [], none, encodeFields (regs' ++ [out']) ++ blanks M')) :
    ∀ (n : Nat) (regs : List Word) (out : Word) (M : Nat) (hk : k < regs.length),
      P regs out → fieldsCost regs ≤ F → out.length ≤ OutMax → (regs[k]'hk).countP id = n →
      ∃ t M' regs' out', ∃ hlen' : regs'.length = regs.length,
        t ≤ (n + 1) * (4 * F + StepBnd + 24) ∧
        (regs'[k]'(hlen' ▸ hk)).length = (regs[k]'hk).length ∧
        (regs'[k]'(hlen' ▸ hk)).countP id = 0 ∧
        fieldsCost regs' ≤ F ∧ out'.length ≤ OutMax ∧ P regs' out' ∧
        Executes (step p) (base, [], none, encodeFields (regs ++ [out]) ++ blanks M) t
          (exits 0, [], none, encodeFields (regs' ++ [out']) ++ blanks M') := by
  have hl := h.loop (by
    simp only [Block.seq2_len]
    exact Nat.add_pos_left (Nat.add_pos_left (by simp only [acrossFields2_len]; omega) _) _)
  obtain ⟨iHas, iExit, iBodyAll⟩ := s2p hl
  have iBody := sl iBodyAll.retarget; have iDec := iBodyAll.retarget.seq_right
  have hac_pos : ∀ n : Nat, 0 < (SATUniversalSearch.acrossFields2 n hasTrueBlock).len := fun n => by
    rw [acrossFields2_len]
    exact Nat.add_pos_right _ (Nat.add_pos_left (Nat.add_pos_left hasTrueBlock_len_pos _) _)
  intro n; induction n with
  | zero =>
      intro regs out M hk hP hF hOut hcnt
      set pre := regs.take k; set ctr := regs[k]'hk; set suf := regs.drop (k + 1)
      have hpre_len : pre.length = k := List.length_take_of_le (Nat.le_of_lt hk)
      have hregs_eq : regs = pre ++ [ctr] ++ suf := list_eq_take_cons_drop hk
      have hfc_s := pre_ctr_fc_le hk hF
      obtain ⟨t1, _, ht1, rfl, e1⟩ := acrossFields2_exists pre (by simpa [hpre_len] using iHas)
        (L := []) (R := encodeFields (ctr :: suf ++ [out]) ++ blanks M)
        (P := fun R' => R' = encodeFields (ctr :: suf ++ [out]) ++ blanks M)
        (Bnd := 2 * ctr.length + 6) (ei := 0) (fun hi => by
          obtain ⟨t0, ht0, ex0⟩ := (hasTrueBlock_exec hi ctr (leftStack pre [])
            (encodeFields (suf ++ [out]) ++ blanks M)).1 hcnt
          exact ⟨t0, _, ht0, rfl, by simpa [encodeFields, List.append_assoc] using ex0⟩)
      rw [entry_of_pos (hac_pos pre.length)] at e1
      have e1' : Executes (step p) (base, [], none, encodeFields (regs ++ [out]) ++ blanks M) t1
          (base + (acrossFields2 k hasTrueBlock).len, [], none,
            encodeFields (regs ++ [out]) ++ blanks M) := by
        simpa [hregs_eq, ← ef_app, List.append_assoc, exits2_zero, entry_of_pos (by simp :
          0 < ((SATUniversalSearch.passJump (0 : Fin 1)).retarget (fun _ : Fin 1 => (0 : Fin 2))).len)]
          using e1
      have e2 := SATUniversalSearch.passJump_exec iExit.retarget
        ([], none, encodeFields (regs ++ [out]) ++ blanks M)
      dsimp only [pre, ctr] at ht1
      exact ⟨t1 + 1, M, regs, out, rfl, by clear * - ht1 hfc_s; omega, rfl, hcnt, hF, hOut, hP,
        execComp e1' e2⟩
  | succ n ih =>
      intro regs out M hk hP hF hOut hcnt
      set pre := regs.take k; set ctr := regs[k]'hk; set suf := regs.drop (k + 1)
      have hpre_len : pre.length = k := List.length_take_of_le (Nat.le_of_lt hk)
      have hregs_eq : regs = pre ++ [ctr] ++ suf := list_eq_take_cons_drop hk
      have hpre_fc := pre_ctr_fc_le hk hF; have hpos_ctr : 0 < ctr.countP id := by omega
      obtain ⟨t1, _, ht1, rfl, e1⟩ := acrossFields2_exists pre (by simpa [hpre_len] using iHas)
        (L := []) (R := encodeFields (ctr :: suf ++ [out]) ++ blanks M)
        (P := fun R' => R' = encodeFields (ctr :: suf ++ [out]) ++ blanks M)
        (Bnd := 2 * ctr.length + 6) (ei := 1) (fun hi => by
          obtain ⟨t0, ht0, ex0⟩ := (hasTrueBlock_exec hi ctr (leftStack pre [])
            (encodeFields (suf ++ [out]) ++ blanks M)).2 hpos_ctr
          exact ⟨t0, _, ht0, rfl, by simpa [encodeFields, List.append_assoc] using ex0⟩)
      rw [entry_of_pos (hac_pos pre.length), exits2_one, entry_of_pos (by
        simp only [Block.retarget_len, Block.seq_len]; exact Nat.add_pos_left hbody_pos _)] at e1
      have e1' : Executes (step p) (base, [], none, encodeFields (regs ++ [out]) ++ blanks M) t1
          (base + (acrossFields2 k hasTrueBlock).len +
            ((SATUniversalSearch.passJump (0 : Fin 1)).retarget (fun _ : Fin 1 => (0 : Fin 2))).len,
            [], none, encodeFields (regs ++ [out]) ++ blanks M) := by
        simpa [hregs_eq, ← ef_app, List.append_assoc, hpre_len] using e1
      obtain ⟨t2, M2, regs', out', hlen', ht2, hkept, hF', hOut', hPnext, e2⟩ :=
        hstep regs out M _ _ hk hP hF hOut hpos_ctr iBody
      have hk' : k < regs'.length := hlen' ▸ hk
      set pre' := regs'.take k; set suf' := regs'.drop (k + 1)
      have hpre'_len : pre'.length = k := List.length_take_of_le (Nat.le_of_lt hk')
      have hregs'_eq : regs' = pre' ++ [ctr] ++ suf' := by
        simpa [pre', suf', hkept] using list_eq_take_cons_drop hk'
      have hpre'_fc := pre_ctr_fc_le hk' hF'
      obtain ⟨t3, R3, ht3, ⟨ctr', hctr'_len, hctr'_cnt, hR3⟩, e3⟩ := acrossFields1_exists pre'
        (by simpa [hpre'_len] using iDec)
        (L := []) (R := encodeFields (ctr :: suf' ++ [out']) ++ blanks M2)
        (P := fun R' => ∃ ctr' : Word, ctr'.length = ctr.length ∧
          ctr'.countP id + 1 = ctr.countP id ∧ R' = encodeFields (ctr' :: suf' ++ [out']) ++ blanks M2)
        (Bnd := 2 * ctr.length + 6) (fun hi => by
          obtain ⟨od, td, htd, hld, hcd, exd⟩ := (OptimalProofSystems.unaryDecInPlaceBlock_exec
            hi.retarget ctr (leftStack pre' []) (encodeFields (suf' ++ [out']) ++ blanks M2)).2 hpos_ctr
          refine ⟨td, _, htd, ⟨od, hld, hcd, rfl⟩, ?_⟩
          rw [entry_of_pos (by simp [OptimalProofSystems.unaryDecInPlaceBlock_len_pos])]
          simpa [encodeFields, List.append_assoc] using exd)
      have hdec_pos : 0 < (SATUniversalSearch.acrossFields1 k
          (OptimalProofSystems.unaryDecInPlaceBlock.retarget (fun _ => 0))).len := by
        rw [acrossFields1_len]
        exact Nat.add_pos_right _ (by simp [OptimalProofSystems.unaryDecInPlaceBlock_len_pos])
      rw [entry_of_pos (hpre'_len ▸ hdec_pos)] at e3
      have hset_eq : regs'.set k ctr' = pre' ++ [ctr'] ++ suf' := by
        simp [pre', suf', list_set_eq_take_cons_drop hk']
      rw [ef_app, show pre' ++ (ctr :: suf' ++ [out']) = regs' ++ [out'] by
        rw [hregs'_eq]; simp [List.append_assoc]] at e3
      rw [hR3, ef_app, show pre' ++ (ctr' :: suf' ++ [out']) = regs'.set k ctr' ++ [out'] by
        rw [hset_eq]; simp [List.append_assoc]] at e3
      have hpc3 : base + (acrossFields2 k hasTrueBlock).len +
          ((SATUniversalSearch.passJump (0 : Fin 1)).retarget (fun _ : Fin 1 => (0 : Fin 2))).len +
          body.len = base + (k * 2 + (hasTrueBlock.len + (1 + k * 2) + (1 + k * 2))) + 1 + body.len := by
        simp [acrossFields2_len, Block.retarget_len, SATUniversalSearch.passJump_len]
      rw [← hpc3] at e3; rw [exits1_app, entry_of_pos hdec_pos] at e2
      have hset_F : fieldsCost (regs'.set k ctr') ≤ F := by
        have hf1 : fieldsCost (regs'.set k ctr') = fieldsCost regs' := by
          conv_lhs => rw [hset_eq]
          conv_rhs => rw [hregs'_eq]
          rw [fc_app, fc_app, fc_app, fc_app]; simp [fieldsCost, hctr'_len]
        omega
      obtain ⟨t_rest, Mf, regsf, outf, hlen_f, ht_rest, hkl_f, hkc_f, hF_f, hOut_f, hPf, e_rest⟩ :=
        ih (regs'.set k ctr') out' M2 (by simpa using hk') (hPnext ctr' hctr'_len hctr'_cnt)
          hset_F hOut' (by simpa [List.getElem_set_self] using (by omega : ctr'.countP id = n))
      have htot_b : t1 + t2 + t3 + t_rest ≤ (n + 1 + 1) * (4 * F + StepBnd + 24) := by
        dsimp only [pre, ctr, pre'] at ht1 ht3
        have h1' : t1 ≤ 2 * F + 12 := by clear * - ht1 hpre_fc; omega
        have h3' : t3 ≤ 2 * F + 12 := by rw [← hkept] at ht3; clear * - ht3 hpre'_fc; omega
        have hstep_b : t1 + t2 + t3 ≤ 4 * F + StepBnd + 24 := by clear * - h1' ht2 h3'; omega
        rw [Nat.succ_mul]; clear * - hstep_b ht_rest; omega
      exact ⟨t1 + t2 + t3 + t_rest, Mf, regsf, outf, by rw [hlen_f, List.length_set, hlen'], htot_b,
        by simpa [hctr'_len] using hkl_f, hkc_f, hF_f, hOut_f, hPf,
        execComp (execComp (execComp e1' e2) e3) e_rest⟩

/-- Execution and polynomial step-bound lemma for `forResetBlock k body`: iterates `body`
across the `n` active `true` bits of register field `k`, then restores field `k` to
`List.replicate len true`. -/
theorem forResetBlock_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (k : Nat) {body : Block 1} (hbody_pos : 0 < body.len)
    (h : Installed (forResetBlock k body) p base exits)
    (P : List Word → Word → Prop) (F OutMax StepBnd : Nat)
    (hstep : ∀ (regs : List Word) (out : Word) (M b_sub : Nat) (ex_sub : Fin 1 → Nat)
      (hk : k < regs.length),
      P regs out → fieldsCost regs ≤ F → out.length ≤ OutMax →
      0 < (regs[k]'hk).countP id → Installed body p b_sub ex_sub →
      ∃ t M' regs' out', ∃ hlen' : regs'.length = regs.length,
        t ≤ StepBnd ∧ regs'[k]'(hlen' ▸ hk) = regs[k]'hk ∧
        fieldsCost regs' ≤ F ∧ out'.length ≤ OutMax ∧
        (∀ ctr' : Word, ctr'.length = (regs[k]'hk).length →
          ctr'.countP id + 1 = (regs[k]'hk).countP id → P (regs'.set k ctr') out') ∧
        Executes (step p) (b_sub, [], none, encodeFields (regs ++ [out]) ++ blanks M) t
          (ex_sub 0, [], none, encodeFields (regs' ++ [out']) ++ blanks M')) :
    ∀ (n : Nat) (regs : List Word) (out : Word) (M : Nat) (hk : k < regs.length),
      P regs out → fieldsCost regs ≤ F → out.length ≤ OutMax → (regs[k]'hk).countP id = n →
      ∃ t M' r_mid regs' out',
        t ≤ (n + 1) * (4 * F + StepBnd + 24) + 5 * F + 6 ∧ r_mid.length = regs.length ∧
        (∀ hkm : k < r_mid.length, (r_mid[k]'hkm).countP id = 0) ∧ P r_mid out' ∧
        regs' = r_mid.set k (List.replicate (regs[k]'hk).length true) ∧
        fieldsCost regs' ≤ F ∧ out'.length ≤ OutMax ∧
        Executes (step p) (base, [], none, encodeFields (regs ++ [out]) ++ blanks M) t
          (exits 0, [], none, encodeFields (regs' ++ [out']) ++ blanks M') := by
  intro n regs out M hk hP hF hOut hcnt
  obtain ⟨t1, M1, r1, o1, hlen1, ht1, hkl1, hcz1, hF1, hOut1, hP1, e1⟩ :=
    forLoopBlock_exec_aux k hbody_pos (sl h) P F OutMax StepBnd hstep n regs out M hk hP hF hOut hcnt
  have hk1 : k < r1.length := hlen1 ▸ hk
  set pre1 := r1.take k; set ctr1 := r1[k]'hk1; set suf1 := r1.drop (k + 1)
  have hpre1_len : pre1.length = k := List.length_take_of_le (Nat.le_of_lt hk1)
  have hr1_eq : r1 = pre1 ++ [ctr1] ++ suf1 := list_eq_take_cons_drop hk1
  have hfc1 : fieldsCost pre1 ≤ F ∧ ctr1.length ≤ F := by
    have := hF1; rw [hr1_eq, fc_app, fc_app] at this; simp only [fieldsCost, List.length_nil] at this; omega
  obtain ⟨t2, R2, ht2, hR2, e2⟩ := acrossFields1_exists pre1 (by simpa [hpre1_len] using h.seq_right)
    (L := []) (R := encodeFields (ctr1 :: suf1 ++ [o1]) ++ blanks M1)
    (P := fun R' => R' = encodeFields ((List.replicate ctr1.length true) :: suf1 ++ [o1]) ++ blanks M1)
    (Bnd := 3 * ctr1.length + 5) (fun hi => by
      obtain ⟨tf, htf, exf⟩ := fillTrueBlock_exec hi ctr1 (leftStack pre1 [])
        (encodeFields (suf1 ++ [o1]) ++ blanks M1)
      exact ⟨tf, _, htf, rfl, by simpa [encodeFields, List.append_assoc] using exf⟩)
  have hposR : 0 < (acrossFields1 pre1.length fillTrueBlock).len := by
    rw [acrossFields1_len]; exact Nat.add_pos_right _ (Nat.add_pos_left fillTrueBlock_len_pos _)
  rw [entry_of_pos hposR] at e2; rw [exits1_app, entry_of_pos (hpre1_len ▸ hposR)] at e1
  set r2 := r1.set k (List.replicate (regs[k]'hk).length true)
  have hr2_eq : r2 = pre1 ++ [List.replicate (regs[k]'hk).length true] ++ suf1 := by
    simp [r2, pre1, suf1, list_set_eq_take_cons_drop hk1]
  have e2' : Executes (step p)
      (base + (forLoopBlock k body).len, [], none, encodeFields (r1 ++ [o1]) ++ blanks M1)
      t2 (exits 0, [], none, encodeFields (r2 ++ [o1]) ++ blanks M1) := by
    simpa [hr1_eq, hr2_eq, hkl1, hR2, ← ef_app, List.append_assoc] using e2
  have hF2 : fieldsCost r2 ≤ F := by
    have hfe : fieldsCost r2 = fieldsCost r1 := by
      rw [hr1_eq, hr2_eq, fc_app, fc_app, fc_app, fc_app]; simp [fieldsCost, hkl1]
    omega
  exact ⟨t1 + t2, M1, r1, r2, o1, by clear * - ht1 ht2 hfc1; omega, hlen1, fun _ => hcz1, hP1, rfl,
    hF2, hOut1, execComp e1 e2'⟩

/-! ### Section 3C: Polynomial-Time `BinaryMachine` Cook–Levin Emitter (`clEmitBlock`) -/

private theorem flatMap_const_true (w : Word) :
    w.flatMap (fun _ => [true]) = List.replicate w.length true := by
  induction w with
  | nil => rfl
  | cons b w ih => simp only [List.flatMap_cons, List.singleton_append, List.length_cons,
      List.replicate_succ, ih]

private theorem flatMap_const_four_true (w : Word) :
    w.flatMap (fun _ => [true, true, true, true]) = List.replicate (4 * w.length) true := by
  induction w with
  | nil => rfl
  | cons b w ih =>
      simp only [List.flatMap_cons, List.length_cons, Nat.mul_succ,
        Nat.add_comm (4 * w.length) 4, List.replicate_add]
      rw [ih]; rfl

private theorem replicate_true_append (a b : Nat) :
    List.replicate a true ++ List.replicate b true = List.replicate (a + b) true :=
  (List.replicate_add a b true).symm

/-- Predicate asserting that an 8-register `BinaryMachine` emitter preserves `regs` and
appends a deterministic `delta` suffix to the trailing output field `out`. -/
abbrev EmitAppends (B : Block 1) (StepBnd : Nat) (F OutMax : Nat)
    (delta : List Word → Word) (Inv : List Word → Prop) : Prop :=
  ∀ (p : Program) (base : Nat) (exits : Fin 1 → Nat)
    (regs : List Word) (out : Word) (M : Nat),
    Inv regs → fieldsCost regs ≤ F → out.length + (delta regs).length ≤ OutMax →
    Installed B p base exits →
    ∃ t M', t ≤ StepBnd ∧
      Executes (step p) (base, [], none, encodeFields (regs ++ [out]) ++ blanks M)
        t (exits 0, [], none, encodeFields (regs ++ [out ++ delta regs]) ++ blanks M')

/-- Monotonicity of `EmitAppends` in the step bound `StepBnd`. -/
theorem emitAppends_mono {B : Block 1} {S₁ S₂ F OutMax : Nat}
    {delta : List Word → Word} {Inv : List Word → Prop}
    (h : EmitAppends B S₁ F OutMax delta Inv) (hS : S₁ ≤ S₂) :
    EmitAppends B S₂ F OutMax delta Inv := by
  intro p base exits regs out M hInv hF hOut hi
  obtain ⟨t, M', ht, hex⟩ := h p base exits regs out M hInv hF hOut hi
  exact ⟨t, M', Nat.le_trans ht hS, hex⟩

/-- Sequential composition of two `EmitAppends` blocks sharing register invariant `Inv`. -/
theorem emitAppends_seq {A B : Block 1} {S₁ S₂ F OutMax : Nat}
    {d₁ d₂ : List Word → Word} {Inv : List Word → Prop}
    (_hA_pos : 0 < A.len) (hB_pos : 0 < B.len)
    (hA : EmitAppends A S₁ F OutMax d₁ Inv) (hB : EmitAppends B S₂ F OutMax d₂ Inv) :
    EmitAppends (A.seq B) (S₁ + S₂) F OutMax (fun r => d₁ r ++ d₂ r) Inv := by
  intro p base exits regs out M hInv hF hOut h
  have h1 : out.length + (d₁ regs).length ≤ OutMax := by
    simp only [List.length_append] at hOut; omega
  have h2 : (out ++ d₁ regs).length + (d₂ regs).length ≤ OutMax := by
    simp only [List.length_append] at hOut ⊢; omega
  obtain ⟨t1, M1, ht1, e1⟩ := hA p base (exits1 (entry B (base + A.len) exits)) regs out M hInv hF h1 (sl h)
  obtain ⟨t2, M2, ht2, e2⟩ := hB p (base + A.len) exits regs (out ++ d₁ regs) M1 hInv hF h2 h.seq_right
  rw [exits1_app, entry_of_pos hB_pos] at e1
  exact ⟨t1 + t2, M2, Nat.add_le_add ht1 ht2,
    by simpa only [List.append_assoc] using execComp e1 e2⟩

/-- Identity `EmitAppends` instance for a 1-step `passJump 0` no-op. -/
theorem emitAppends_nop (F OutMax : Nat) (Inv : List Word → Prop) :
    EmitAppends (passJump (0 : Fin 1)) 1 F OutMax (fun _ => []) Inv := by
  intro p base exits regs out M _ _ _ h
  have e := passJump_exec h ([], none, encodeFields (regs ++ [out]) ++ blanks M)
  exact ⟨1, M, Nat.le_refl _, by simpa only [List.append_nil] using e⟩

/-- Append constant bits `cs` to the trailing output field (`out`, index `8`) while
preserving all `8` preceding register fields. -/
def appendOut8 (cs : Word) : Block 1 := appendConstIrred 8 cs

/-- `appendOut8 cs` has strictly positive state count. -/
@[simp] theorem appendOut8_len_pos (cs : Word) : 0 < (appendOut8 cs).len := by
  unfold appendOut8; exact appendConstIrred_len_pos 8 cs

/-- Execution specification for `appendOut8 cs` within `2 * F + 2 * OutMax + 3 * cs.length + 5`
steps. -/
theorem appendOut8_exec (cs : Word) (F OutMax : Nat)
    {Inv : List Word → Prop} (hInvLen : ∀ r, Inv r → r.length = 8) :
    EmitAppends (appendOut8 cs) (2 * F + 2 * OutMax + 3 * cs.length + 5) F OutMax
      (fun _ => cs) Inv := by
  intro p base exits regs out M hInv hF hOut h
  have h8 : regs.length = 8 := hInvLen regs hInv
  unfold appendOut8 at h
  obtain ⟨t, M', ht, hex⟩ := appendConstIrred_exec regs out cs h8 h [] M
  have hlen : out.length ≤ OutMax := by simp only [List.length_append] at hOut; omega
  refine ⟨t, M', by clear * - ht hF hlen; omega, hex⟩

private theorem emitMapScan1_exec {k : Nat} (hk : k < 8) (f : Bool → Word)
    (hf : ∀ b, (f b).length ≤ 1) (F OutMax : Nat)
    {Inv : List Word → Prop} (hInvLen : ∀ r, Inv r → r.length = 8) :
    EmitAppends (mapScanIrred k (7 - k) f) (20 * (F + OutMax + 10) ^ 2) F OutMax
      (fun r => (r.getD k []).flatMap f) Inv := by
  intro p base exits regs out M hInv hF hOut h
  have h8 : regs.length = 8 := hInvLen regs hInv
  set pre := regs.take k; set w := regs[k]'(h8 ▸ hk); set mid := regs.drop (k + 1)
  have hpre : pre.length = k := List.length_take_of_le (by omega)
  have hmid : mid.length = 7 - k := by simp only [mid, List.length_drop, h8]; omega
  have hregs : regs = pre ++ (w :: mid) := by
    have := list_eq_take_cons_drop (h8 ▸ hk)
    simp only [pre, w, mid, List.append_assoc, List.cons_append, List.nil_append] at this ⊢; exact this
  have hfc_pre : fieldsCost pre ≤ F := by have := hF; rw [hregs, fc_app, fc_cons] at this; omega
  have hw_len : w.length ≤ F := by have := hF; rw [hregs, fc_app, fc_cons] at this; omega
  have hfc_mid : fieldsCost mid ≤ F := by have := hF; rw [hregs, fc_app, fc_cons] at this; omega
  have hout_len : out.length ≤ OutMax := by simp only [List.length_append] at hOut; omega
  obtain ⟨t, M', ht, hex⟩ := mapScanIrred_exec pre mid f w out hpre hmid h [] M
  have hmb : max (f false).length (f true).length + 1 ≤ 2 := by have := hf false; have := hf true; omega
  let S := F + OutMax + 10
  have hS10 : 10 ≤ S := by dsimp only [S]; omega
  have hsub : 2 * w.length + 2 * fieldsCost mid +
      2 * (out.length + w.length * (max (f false).length (f true).length + 1)) +
      3 * (max (f false).length (f true).length + 1) + 16 ≤ 13 * S := by
    have hwm : w.length * (max (f false).length (f true).length + 1) ≤ w.length * 2 :=
      Nat.mul_le_mul_left _ hmb
    have : 3 * (max (f false).length (f true).length + 1) ≤ 6 := by omega
    dsimp only [S]; clear * - hw_len hfc_mid hout_len hwm this; omega
  have hmul := Nat.mul_le_mul (show w.length + 1 ≤ S by dsimp only [S]; omega) hsub
  have heq : S * (13 * S) = 13 * (S * S) := by rw [Nat.mul_left_comm]
  have hsq : S ^ 2 = S * S := Nat.pow_two S
  have hS_sq : S ≤ S * S := Nat.le_mul_of_pos_left S (by omega)
  rw [heq] at hmul
  have h1 : t ≤ 20 * S ^ 2 := by
    rw [hsq]; clear * - ht hfc_pre hmul hS_sq; omega
  have hgd : regs.getD k [] = w := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (h8 ▸ hk), w]
  refine ⟨t, M', h1, ?_⟩
  dsimp only; rw [hgd]; simpa only [hregs, List.append_assoc, List.cons_append] using hex

/-- Emit `regs[k].length` copies of `true` into the trailing output field `out`
(`regs.length = 8`, `k < 8`), leaving all registers untouched even if bits in `regs[k]` were
flipped to `false`. -/
def emitLen8 (k : Nat) : Block 1 := mapScanIrred k (7 - k) (fun _ => [true])

/-- `emitLen8 k` has strictly positive state count. -/
@[simp] theorem emitLen8_len_pos (k : Nat) : 0 < (emitLen8 k).len := by
  unfold emitLen8; exact mapScanIrred_len_pos k (7 - k) _

/-- Emit `regs[k].countP not` copies of `true` into the trailing output field `out`
(`regs.length = 8`, `k < 8`), reading the current `forResetBlock` iteration index without
modifying any register. -/
def emitNot8 (k : Nat) : Block 1 := mapScanIrred k (7 - k) (fun b => if b then [] else [true])

/-- `emitNot8 k` has strictly positive state count. -/
@[simp] theorem emitNot8_len_pos (k : Nat) : 0 < (emitNot8 k).len := by
  unfold emitNot8; exact mapScanIrred_len_pos k (7 - k) _

private theorem forResetEmit_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (k K F OutMax StepBnd : Nat) (hk : k < 8) {body : Block 1} (hbody_pos : 0 < body.len)
    (h : Installed (forResetBlock k body) p base exits)
    (regs₀ : List Word) (h8 : regs₀.length = 8)
    (hrep : regs₀[k]'(h8 ▸ hk) = List.replicate K true)
    (f : Nat → Word) (preOut : Word) (M : Nat) (hF : fieldsCost regs₀ ≤ F)
    (hOut : preOut.length + ((List.range K).flatMap f).length ≤ OutMax)
    (hbody : ∀ (regs : List Word) (out : Word) (Mb b_sub : Nat) (ex_sub : Fin 1 → Nat)
      (hkr : k < regs.length) (i : Nat),
      regs.length = 8 →
      (∀ j : Nat, j ≠ k → regs.getD j [] = regs₀.getD j []) →
      (regs[k]'hkr).length = K → (regs[k]'hkr).countP not = i → i < K →
      fieldsCost regs ≤ F → out.length + (f i).length ≤ OutMax →
      Installed body p b_sub ex_sub →
      ∃ t M', t ≤ StepBnd ∧
        Executes (step p) (b_sub, [], none, encodeFields (regs ++ [out]) ++ blanks Mb) t
          (ex_sub 0, [], none, encodeFields (regs ++ [out ++ f i]) ++ blanks M')) :
    ∃ t M', t ≤ (K + 1) * (4 * F + StepBnd + 24) + 5 * F + 6 ∧
      Executes (step p) (base, [], none, encodeFields (regs₀ ++ [preOut]) ++ blanks M) t
        (exits 0, [], none, encodeFields (regs₀ ++ [preOut ++ (List.range K).flatMap f]) ++ blanks M') := by
  let P : List Word → Word → Prop := fun regs out =>
    regs.length = 8 ∧ (∀ j, j ≠ k → regs.getD j [] = regs₀.getD j []) ∧
    ∀ hkr : k < regs.length, (regs[k]'hkr).length = K ∧
      out = preOut ++ (List.range ((regs[k]'hkr).countP not)).flatMap f
  have hP0 : P regs₀ preOut := by
    refine ⟨h8, fun _ _ => rfl, fun hkr => ?_⟩
    have hcnt := countP_id_add_not (regs₀[k]'hkr)
    have hlen : (regs₀[k]'hkr).length = K := by rw [hrep, List.length_replicate]
    have hid : (regs₀[k]'hkr).countP id = K := by rw [hrep, countP_id_replicate_true_word]
    exact ⟨hlen, by rw [show (regs₀[k]'hkr).countP not = 0 by omega]; simp⟩
  obtain ⟨t, M', r_mid, regs', out', ht, hlen_m, hcz, hPm, hset, _, _, hex⟩ :=
    forResetBlock_exec k hbody_pos h P F OutMax StepBnd
      (fun regs out Mb b_sub ex_sub hkr ⟨hr8, hother, hmain⟩ hFr _ hpos hi => by
      obtain ⟨hkl, hout_eq⟩ := hmain hkr
      set i := (regs[k]'hkr).countP not
      have hadd := countP_id_add_not (regs[k]'hkr)
      have hrg : (List.range K).flatMap f = (List.range (i + 1)).flatMap f ++
          ((List.range (K - (i + 1))).map ((i + 1) + ·)).flatMap f := by
        rw [← List.flatMap_append, ← List.range_add]; congr 2; omega
      have hlen_i1 : (List.range (i + 1)).flatMap f = (List.range i).flatMap f ++ f i := by
        simp [List.range_succ]
      have hout_bnd : out.length + (f i).length ≤ OutMax := by
        rw [hrg, hlen_i1, List.length_append, List.length_append] at hOut
        rw [hout_eq, List.length_append]; omega
      obtain ⟨tb, Mb', htb, eb⟩ := hbody regs out Mb b_sub ex_sub hkr i hr8 hother hkl
        rfl (by dsimp [i]; omega) hFr hout_bnd hi
      refine ⟨tb, Mb', regs, out ++ f i, rfl, htb, rfl, hFr, by simp only [List.length_append]; omega, ?_, eb⟩
      intro ctr' hctr'_len hctr'_cnt
      refine ⟨by simpa [List.length_set] using hr8, fun j hjk => by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hjk)]; exact hother j hjk,
        fun hks => ?_⟩
      have hadd' := countP_id_add_not ctr'
      refine ⟨by simpa [List.getElem_set_self] using hctr'_len.trans hkl, ?_⟩
      rw [List.getElem_set_self, show ctr'.countP not = i + 1 by dsimp [i]; omega,
        List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, ← List.append_assoc, hout_eq])
      K regs₀ preOut M (h8 ▸ hk) hP0 hF (by clear * - hOut; omega)
      (by rw [hrep]; exact countP_id_replicate_true_word K)
  obtain ⟨hm8, hother_m, hmain_m⟩ := hPm
  have hkm : k < r_mid.length := hm8 ▸ hk
  obtain ⟨_, hout_m⟩ := hmain_m hkm
  have hm_not : (r_mid[k]'hkm).countP not = K := by
    have := countP_id_add_not (r_mid[k]'hkm); have := hcz hkm; omega
  have hregs'_eq : regs' = regs₀ := by
    rw [hset]
    refine List.ext_getElem (by simpa [List.length_set, hm8] using h8.symm) fun j hj1 hj2 => ?_
    by_cases hjk : j = k
    · subst hjk; simp [List.getElem_set_self, hrep]
    · rw [List.getElem_set_ne (Ne.symm hjk)]
      simpa [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simpa [List.length_set] using hj1 : j < r_mid.length),
        List.getElem?_eq_getElem hj2] using hother_m j hjk
  rw [hm_not] at hout_m; rw [hregs'_eq, hout_m] at hex; exact ⟨t, M', ht, hex⟩

/-- Deletes `d` intermediate register fields immediately preceding the trailing output field
`out` after `k_base` prefix fields (`pre ++ dropList ++ [out] ↦ pre ++ [out]`). -/
def dropMiddleFields (k_base : Nat) : Nat → Block 1
  | 0 => passJump 0
  | d + 1 => (acrossFields1_irred (k_base + d) dropFirstField).seq (dropMiddleFields k_base d)

/-- `dropMiddleFields k_base d` has strictly positive state count. -/
@[simp] theorem dropMiddleFields_len_pos (k_base : Nat) : ∀ d, 0 < (dropMiddleFields k_base d).len
  | 0 => passJump_len_pos 0
  | d + 1 => by unfold dropMiddleFields; exact Nat.add_pos_left (acrossFields1_irred_len_pos _ _) _

/-- Execution specification for `dropMiddleFields`: erases `d` register fields immediately
before trailing `[out]` while preserving `pre` and `out`. -/
theorem dropMiddleFields_exec {p : Program} (pre : List Word) {k_base : Nat}
    (hpre : pre.length = k_base) (out : Word) :
    ∀ (d : Nat) (dropList : List Word), dropList.length = d →
      ∀ {base : Nat} {exits : Fin 1 → Nat} (M : Nat),
      Installed (dropMiddleFields k_base d) p base exits →
      let F := fieldsCost pre + fieldsCost dropList
      ∃ t M', t ≤ (d + 1) * (2 * F + (F + 2) * (8 * F + 6 * out.length + 24) + 1) ∧
        Executes (step p) (base, [], none, encodeFields (pre ++ dropList ++ [out]) ++ blanks M)
          t (exits 0, [], none, encodeFields (pre ++ [out]) ++ blanks M') := by
  intro d; induction d with
  | zero =>
      intro dropList hlen base exits M h
      cases dropList with
      | nil =>
          change Installed (passJump (0 : Fin 1)) p base exits at h
          have e0 := SATUniversalSearch.passJump_exec h ([], none, encodeFields (pre ++ [out]) ++ blanks M)
          exact ⟨1, M, by omega, by simpa only [List.append_nil] using e0⟩
      | cons _ _ => simp at hlen
  | succ d ih =>
      intro dropList hlen base exits M h
      have hne : dropList ≠ [] := fun heq => by simp [heq] at hlen
      let dInit := dropList.dropLast; let u := dropList.getLast hne
      have hsplit : dropList = dInit ++ [u] := (List.dropLast_concat_getLast hne).symm
      have hinit_len : dInit.length = d := by rw [hsplit, List.length_append] at hlen; simp at hlen; exact hlen
      rw [hsplit]; unfold dropMiddleFields at h; set pre_d := pre ++ dInit
      have hpd_len : pre_d.length = k_base + d := by simp [pre_d, hpre, hinit_len]
      obtain ⟨t1, _, ht1, ⟨M1, rfl⟩, e1⟩ := acrossFields1_irred_exec pre_d (hpd_len.symm ▸ sl h)
        (L := []) (R := encodeFields [u, out] ++ blanks M)
        (P := fun R1 => ∃ M1, R1 = encodeFields [out] ++ blanks M1)
        (Bnd := (u.length + 2) * (8 * u.length + 6 * out.length + 24)) (fun hiDf => by
          obtain ⟨td, M1, htd, hexd⟩ := dropFirstField_exec hiDf u out _ M
          rw [entry_of_pos (by unfold dropFirstField; simp)]; exact ⟨td, _, htd, ⟨M1, rfl⟩, hexd⟩)
      rw [hpd_len, exits1_app, entry_of_pos (dropMiddleFields_len_pos k_base d)] at e1
      obtain ⟨t2, M2, ht2, e2⟩ := ih dInit hinit_len M1 h.seq_right
      have hFu : fieldsCost pre + fieldsCost (dInit ++ [u]) =
          fieldsCost pre + fieldsCost dInit + (u.length + 2) := by
        simp only [fc_app, fc_cons, fc_nil, List.length_nil]; omega
      let F := fieldsCost pre + fieldsCost (dInit ++ [u]); let F' := fieldsCost pre + fieldsCost dInit
      have h1_bnd : t1 ≤ 2 * F + (F + 2) * (8 * F + 6 * out.length + 24) + 1 := by
        have hm := Nat.mul_le_mul (by dsimp [F]; omega : u.length + 2 ≤ F + 2)
          (by dsimp [F]; omega : 8 * u.length + 6 * out.length + 24 ≤ 8 * F + 6 * out.length + 24)
        have hpd : fieldsCost pre_d ≤ F := by simp only [pre_d, fc_app, F, hFu]; omega
        dsimp only [F] at hm ⊢; clear * - ht1 hpd hm; omega
      have h2_bnd : t2 ≤ (d + 1) * (2 * F + (F + 2) * (8 * F + 6 * out.length + 24) + 1) := by
        have hm := Nat.mul_le_mul (by dsimp [F, F']; omega : F' + 2 ≤ F + 2)
          (by dsimp [F, F']; omega : 8 * F' + 6 * out.length + 24 ≤ 8 * F + 6 * out.length + 24)
        exact Nat.le_trans ht2 (Nat.mul_le_mul_left _ (by dsimp [F, F'] at hm ⊢; omega))
      rw [ef_app, show pre_d ++ [u, out] = pre ++ (dInit ++ [u]) ++ [out] by simp [pre_d, List.append_assoc],
        ef_app, show pre_d ++ [out] = pre ++ dInit ++ [out] by simp [pre_d, List.append_assoc]] at e1
      dsimp only [F] at h1_bnd h2_bnd ⊢; rw [Nat.succ_mul, Nat.add_comm ((d + 1) * _)]
      exact ⟨t1 + t2, M2, Nat.add_le_add h1_bnd h2_bnd, execComp e1 e2⟩

/-- Eight-register working state vector built by `clSetupBlock p Tc Tk` from input `xs`
(`m = xs.length`, `T = Tc * (m + 1)^Tk`): `[xs, 1^m, 1^T, 1^(T+m+1), 1^(T+2), 1^(2T+m), 1^W, 1^R]`. -/
def clSetupRegs (p : Program) (T : Nat) (xs : Word) : List Word :=
  let m := xs.length
  let W := clW m T
  let R := clStride p m T
  [xs,
   List.replicate m true,
   List.replicate T true,
   List.replicate (T + m + 1) true,
   List.replicate (T + 2) true,
   List.replicate (2 * T + m) true,
   List.replicate W true,
   List.replicate R true]

/-- `clSetupRegs p T xs` always has length `8`. -/
@[simp] theorem clSetupRegs_length (p : Program) (T : Nat) (xs : Word) :
    (clSetupRegs p T xs).length = 8 := rfl

private theorem setup_push_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (ws : List Word) {k S : Nat} (hk : ws.length = k) (hF : fieldsCost ws ≤ S)
    (h : Installed (pushFieldIrred k) p base exits) (M : Nat) :
    ∃ t M', t ≤ 3 * S + 2 ∧
      Executes (step p) (base, [], none, encodeFields ws ++ blanks M) t
        (exits 0, [], none, encodeFields (ws ++ [[]]) ++ blanks M') := by
  obtain ⟨t, M', ht, hex⟩ := pushFieldIrred_exec ws hk h [] M
  exact ⟨t, M', by clear * - ht hF; omega, hex⟩

private theorem setup_const_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (ws : List Word) (w cs out : Word) {k S : Nat} (hk : ws.length = k)
    (hF : fieldsCost (ws ++ [w]) ≤ S) (hcs : cs.length ≤ S) (hout : w ++ cs = out)
    (h : Installed (appendConstIrred k cs) p base exits) (M : Nat) :
    ∃ t M', t ≤ 7 * S + 5 ∧
      Executes (step p) (base, [], none, encodeFields (ws ++ [w]) ++ blanks M) t
        (exits 0, [], none, encodeFields (ws ++ [out]) ++ blanks M') := by
  subst hout; obtain ⟨t, M', ht, hex⟩ := appendConstIrred_exec ws w cs hk h [] M
  have h1 : fieldsCost ws ≤ S := by rw [fc_app] at hF; omega
  have h2 : w.length ≤ S := by rw [fc_app, fc_cons] at hF; omega
  exact ⟨t, M', by clear * - ht h1 h2 hcs; omega, hex⟩

private theorem setup_scan_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (pre mid : List Word) (f : Bool → Word) (w dst out : Word)
    {k_pre k_mid S : Nat} (hp : pre.length = k_pre) (hm : mid.length = k_mid)
    (hmb : max (f false).length (f true).length + 1 ≤ 5) (hS : 12 ≤ S)
    (hF : fieldsCost (pre ++ (w :: (mid ++ [dst]))) ≤ S) (hout : dst ++ w.flatMap f = out)
    (h : Installed (mapScanIrred k_pre k_mid f) p base exits) (M : Nat) :
    ∃ t M', t ≤ 25 * S ^ 2 ∧
      Executes (step p) (base, [], none, encodeFields (pre ++ (w :: (mid ++ [dst]))) ++ blanks M) t
        (exits 0, [], none, encodeFields (pre ++ (w :: (mid ++ [out]))) ++ blanks M') := by
  subst hout; obtain ⟨t, M', ht, hex⟩ := mapScanIrred_exec pre mid f w dst hp hm h [] M
  have h1 : fieldsCost pre ≤ S := by simp only [fc_app] at hF; omega
  have h2 : w.length ≤ S := by simp only [fc_app, fc_cons] at hF; omega
  have h3 : fieldsCost mid ≤ S := by simp only [fc_app, fc_cons] at hF; omega
  have h4 : dst.length ≤ S := by simp only [fc_app, fc_cons, fieldsCost] at hF; omega
  set mb := max (f false).length (f true).length + 1
  change t ≤ 2 * fieldsCost pre + (w.length + 1) *
      (2 * w.length + 2 * fieldsCost mid + 2 * (dst.length + w.length * mb) + 3 * mb + 16) at ht
  have hinner : 2 * w.length + 2 * fieldsCost mid + 2 * (dst.length + w.length * mb) + 3 * mb + 16 ≤
      16 * S + 31 := by
    have hwm := Nat.mul_le_mul h2 hmb; clear * - h2 h3 h4 hmb hwm; omega
  have hmul := Nat.mul_le_mul (Nat.add_le_add_right h2 1) hinner
  have hsq : 2 * S + (S + 1) * (16 * S + 31) ≤ 25 * S ^ 2 := by
    have hss : 12 * S ≤ S * S := Nat.mul_le_mul_right S hS
    have heq : 2 * S + (S + 1) * (16 * S + 31) = 16 * (S * S) + 49 * S + 31 := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_left_comm S 16 S]; omega
    rw [heq, Nat.pow_two]; omega
  exact ⟨t, M', by clear * - ht h1 hmul hsq; omega, hex⟩

/-- First setup stage: `[xs] ↦ [xs, 1^m, 1^T]`. -/
def clSetupStage1 (Tc Tk : Nat) : Block 1 :=
  (pushFieldIrred 1).seq
    ((mapScanIrred 0 0 (fun _ => [true])).seq (pushPolyUnaryBlock Tc Tk 0 1))

/-- Second setup stage: appends `1^(T+m+1)` and `1^(T+2)` and `1^(2T+m)`. -/
def clSetupStage2 : Block 1 :=
  (pushFieldIrred 3).seq
    ((mapScanIrred 2 0 (fun _ => [true])).seq
      ((mapScanIrred 1 1 (fun _ => [true])).seq
        ((appendConstIrred 3 [true]).seq
          ((pushFieldIrred 4).seq
            ((mapScanIrred 2 1 (fun _ => [true])).seq
              ((appendConstIrred 4 [true, true]).seq
                ((pushFieldIrred 5).seq
                  ((mapScanIrred 2 2 (fun _ => [true])).seq
                    ((mapScanIrred 2 2 (fun _ => [true])).seq
                      (mapScanIrred 1 3 (fun _ => [true])))))))))))

/-- Third setup stage: appends `1^W`, `1^R`, and empty `out = []`. -/
def clSetupStage3 (p : Program) : Block 1 :=
  (pushFieldIrred 6).seq
    ((mapScanIrred 5 0 (fun _ => [true])).seq
      ((appendConstIrred 6 [true, true]).seq
        ((pushFieldIrred 7).seq
          ((appendConstIrred 7 (List.replicate (clQ p + 9) true)).seq
            ((mapScanIrred 6 0 (fun _ => [true, true, true, true])).seq
              (pushFieldIrred 8))))))

/-- Builds `clSetupRegs p T xs ++ [[]]` on tape from `[xs]`, preserving `xs` untouched in
field `0` and computing `T = Tc * (|xs| + 1)^Tk` via `pushPolyUnaryBlock Tc Tk 0 1`. -/
def clSetupBlock (p : Program) (Tc Tk : Nat) : Block 1 :=
  (clSetupStage1 Tc Tk).seq (clSetupStage2.seq (clSetupStage3 p))

/-- `clSetupBlock p Tc Tk` has strictly positive state count. -/
@[simp] theorem clSetupBlock_len_pos (p : Program) (Tc Tk : Nat) :
    0 < (clSetupBlock p Tc Tk).len := by
  unfold clSetupBlock clSetupStage1
  exact Nat.add_pos_left (Nat.add_pos_left (pushFieldIrred_len_pos 1) _) _

/-- Total field encoding cost of `clSetupRegs p T xs`. -/
theorem clSetupRegs_fc (p : Program) (T : Nat) (xs : Word) :
    fieldsCost (clSetupRegs p T xs) =
      xs.length + xs.length + T + (T + xs.length + 1) + (T + 2) +
        (2 * T + xs.length) + clW xs.length T + clStride p xs.length T + 16 := by
  simp only [clSetupRegs, fc_cons, fc_nil, List.length_replicate]
  omega

/-- Sequential composition of two `BinaryMachine` field-list transitions with explicit
intermediate layout `ws₁`. -/
theorem step_fs_seq {p : Program} {A B : Block 1} {base : Nat} {exits : Fin 1 → Nat}
    (hB_pos : 0 < B.len) (h : Installed (A.seq B) p base exits)
    (ws₀ ws₁ ws₂ : List Word) (M₀ B₁ B₂ : Nat)
    (hA : ∀ {eA : Fin 1 → Nat}, Installed A p base eA →
      ∃ t₁ M₁, t₁ ≤ B₁ ∧ Executes (step p) (base, [], none, encodeFields ws₀ ++ blanks M₀) t₁
        (eA 0, [], none, encodeFields ws₁ ++ blanks M₁))
    (hB : ∀ M₁, Installed B p (base + A.len) exits →
      ∃ t₂ M₂, t₂ ≤ B₂ ∧ Executes (step p) (base + A.len, [], none, encodeFields ws₁ ++ blanks M₁) t₂
        (exits 0, [], none, encodeFields ws₂ ++ blanks M₂)) :
    ∃ t M₂, t ≤ B₁ + B₂ ∧ Executes (step p) (base, [], none, encodeFields ws₀ ++ blanks M₀) t
      (exits 0, [], none, encodeFields ws₂ ++ blanks M₂) := by
  obtain ⟨t₁, M₁, ht₁, e₁⟩ := hA (sl h)
  obtain ⟨t₂, M₂, ht₂, e₂⟩ := hB M₁ h.seq_right
  rw [exits1_app, entry_of_pos hB_pos] at e₁
  exact ⟨t₁ + t₂, M₂, Nat.add_le_add ht₁ ht₂, execComp e₁ e₂⟩

/-- Step-bound monotonicity for field-list `BinaryMachine` execution guarantees. -/
theorem step_fs_mono {p : Program} {base next : Nat} {ws₀ ws₁ : List Word} {M B₁ B₂ : Nat}
    (hB : B₁ ≤ B₂)
    (h : ∃ t M', t ≤ B₁ ∧ Executes (step p) (base, [], none, encodeFields ws₀ ++ blanks M) t
      (next, [], none, encodeFields ws₁ ++ blanks M')) :
    ∃ t M', t ≤ B₂ ∧ Executes (step p) (base, [], none, encodeFields ws₀ ++ blanks M) t
      (next, [], none, encodeFields ws₁ ++ blanks M') := by
  obtain ⟨t, M', ht, e⟩ := h
  exact ⟨t, M', Nat.le_trans ht hB, e⟩

private theorem clSetupStage1_exec {p : Program} (Tc Tk F_full : Nat)
    {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (clSetupStage1 Tc Tk) p base exits) (xs : Word) (M : Nat)
    (hm_fc : fieldsCost [xs, List.replicate xs.length true,
      List.replicate (Tc * (xs.length + 1) ^ Tk) true] ≤ F_full) :
    let m := xs.length; let T := Tc * (m + 1) ^ Tk; let S_s := F_full + m + 12
    ∃ t M', t ≤ (OptimalProofSystems.pushPolyUnaryCost Tc Tk + 30) * S_s ^ (2 * Tk + 4) ∧
      Executes (step p) (base, [], none, encodeFields [xs] ++ blanks M) t
        (exits 0, [], none, encodeFields [xs, List.replicate m true, List.replicate T true] ++ blanks M') := by
  dsimp only; set m := xs.length; set T := Tc * (m + 1) ^ Tk; set S_s := F_full + m + 12
  have hS12 : 12 ≤ S_s := by dsimp [S_s]; omega
  have hF_le : m + m + T + 6 ≤ F_full := by
    have := hm_fc; dsimp only [m, T] at this ⊢
    simp only [fc_cons, fc_nil, List.length_replicate] at this; omega
  have hF0 : fieldsCost [xs] ≤ S_s := by simp only [fc_cons, fc_nil, S_s, m]; omega
  have hF0' : fieldsCost [xs, []] ≤ S_s := by
    simp only [fc_cons, fc_nil, List.length_nil, S_s, m]; omega
  unfold clSetupStage1 at h
  refine step_fs_mono ?_ (step_fs_seq (Nat.add_pos_left (mapScanIrred_len_pos 0 0 _) _) h
    [xs] [xs, []] [xs, List.replicate m true, List.replicate T true] M (3 * S_s + 2)
    (25 * S_s ^ 2 + OptimalProofSystems.pushPolyUnaryCost Tc Tk * S_s ^ (2 * Tk + 4))
    (fun hi => setup_push_exec [xs] rfl hF0 hi M)
    fun M₁ h1 => step_fs_seq (OptimalProofSystems.pushPolyUnaryBlock_len_pos Tc Tk 0 1) h1
      [xs, []] [xs, List.replicate m true] [xs, List.replicate m true, List.replicate T true] M₁
      (25 * S_s ^ 2) (OptimalProofSystems.pushPolyUnaryCost Tc Tk * S_s ^ (2 * Tk + 4))
      (fun hi => by
        obtain ⟨t, M', ht, e⟩ := setup_scan_exec [] [] (fun _ => [true]) xs [] _ rfl rfl (by decide)
          hS12 (by simpa only [List.nil_append, List.cons_append] using hF0') rfl hi M₁
        simp only [List.nil_append, List.cons_append, flatMap_const_true] at e; exact ⟨t, M', ht, e⟩)
      fun M₂ hi => by
        obtain ⟨t, M', ht, e⟩ := OptimalProofSystems.pushPolyUnaryBlock_exec Tc Tk []
          [List.replicate m true] xs rfl rfl hi M₂
        have hS3 : fieldsCost ([] ++ [xs, List.replicate m true]) + (m + 1) + 10 ≤ S_s := by
          simp only [List.nil_append, fc_cons, fc_nil, List.length_replicate, S_s, m]; omega
        simp only [List.nil_append, List.cons_append] at e
        exact ⟨t, M', Nat.le_trans ht (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hS3 _)), e⟩)
  have hpow2 := Nat.mul_le_mul_left 30 (Nat.pow_le_pow_right (by omega : 1 ≤ S_s) (by omega : 2 ≤ 2 * Tk + 4))
  have h1S : S_s ≤ S_s ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left S_s (by omega)
  have h12_sq : 12 ≤ S_s ^ 2 := by have := Nat.pow_le_pow_left hS12 2; omega
  rw [Nat.add_mul (OptimalProofSystems.pushPolyUnaryCost Tc Tk) 30]; clear * - h1S h12_sq hpow2; omega

private theorem seq_push_s {p : Program} {B : Block 1} {base : Nat} {exits : Fin 1 → Nat}
    {k S B₂ : Nat} (ws ws₂ : List Word) {M : Nat} (hk : ws.length = k)
    (hF : fieldsCost ws ≤ S) (hB_pos : 0 < B.len)
    (h : Installed ((pushFieldIrred k).seq B) p base exits)
    (hB : ∀ M₁, Installed B p (base + (pushFieldIrred k).len) exits →
      ∃ t₂ M₂, t₂ ≤ B₂ ∧ Executes (step p) (base + (pushFieldIrred k).len, [], none,
        encodeFields (ws ++ [[]]) ++ blanks M₁) t₂
        (exits 0, [], none, encodeFields ws₂ ++ blanks M₂)) :
    ∃ t M₂, t ≤ (3 * S + 2) + B₂ ∧
      Executes (step p) (base, [], none, encodeFields ws ++ blanks M) t
        (exits 0, [], none, encodeFields ws₂ ++ blanks M₂) :=
  step_fs_seq hB_pos h ws (ws ++ [[]]) ws₂ M (3 * S + 2) B₂
    (fun hi => setup_push_exec ws hk hF hi M) hB

private theorem seq_const_s {p : Program} {B : Block 1} {base : Nat} {exits : Fin 1 → Nat}
    {k S B₂ : Nat} (ws : List Word) (w cs out : Word) (ws₂ : List Word) {M : Nat}
    (hk : ws.length = k) (hF : fieldsCost (ws ++ [w]) ≤ S) (hcs : cs.length ≤ S)
    (hout : w ++ cs = out) (hB_pos : 0 < B.len)
    (h : Installed ((appendConstIrred k cs).seq B) p base exits)
    (hB : ∀ M₁, Installed B p (base + (appendConstIrred k cs).len) exits →
      ∃ t₂ M₂, t₂ ≤ B₂ ∧ Executes (step p) (base + (appendConstIrred k cs).len, [], none,
        encodeFields (ws ++ [out]) ++ blanks M₁) t₂
        (exits 0, [], none, encodeFields ws₂ ++ blanks M₂)) :
    ∃ t M₂, t ≤ (7 * S + 5) + B₂ ∧
      Executes (step p) (base, [], none, encodeFields (ws ++ [w]) ++ blanks M) t
        (exits 0, [], none, encodeFields ws₂ ++ blanks M₂) :=
  step_fs_seq hB_pos h (ws ++ [w]) (ws ++ [out]) ws₂ M (7 * S + 5) B₂
    (fun hi => setup_const_exec ws w cs out hk hF hcs hout hi M) hB

private theorem seq_scan_s {p : Program} {B : Block 1} {base : Nat} {exits : Fin 1 → Nat}
    {k_pre k_mid S B₂ : Nat} (pre mid : List Word) (f : Bool → Word) (src acc out : Word)
    (ws₂ : List Word) {M : Nat} (hp : pre.length = k_pre) (hm : mid.length = k_mid)
    (hfb : max (f false).length (f true).length + 1 ≤ 5) (hS : 12 ≤ S)
    (hF : fieldsCost (pre ++ (src :: (mid ++ [acc]))) ≤ S) (hout : acc ++ src.flatMap f = out)
    (hB_pos : 0 < B.len) (h : Installed ((mapScanIrred k_pre k_mid f).seq B) p base exits)
    (hB : ∀ M₁, Installed B p (base + (mapScanIrred k_pre k_mid f).len) exits →
      ∃ t₂ M₂, t₂ ≤ B₂ ∧ Executes (step p) (base + (mapScanIrred k_pre k_mid f).len, [], none,
        encodeFields (pre ++ (src :: (mid ++ [out]))) ++ blanks M₁) t₂
        (exits 0, [], none, encodeFields ws₂ ++ blanks M₂)) :
    ∃ t M₂, t ≤ 25 * S ^ 2 + B₂ ∧
      Executes (step p) (base, [], none,
        encodeFields (pre ++ (src :: (mid ++ [acc]))) ++ blanks M) t
        (exits 0, [], none, encodeFields ws₂ ++ blanks M₂) :=
  step_fs_seq hB_pos h (pre ++ (src :: (mid ++ [acc])))
    (pre ++ (src :: (mid ++ [out]))) ws₂ M (25 * S ^ 2) B₂
    (fun hi => setup_scan_exec pre mid f src acc out hp hm hfb hS hF hout hi M) hB

private theorem clSetupStage2_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed clSetupStage2 p base exits) (xs : Word) (T S_s : Nat) (hS12 : 12 ≤ S_s)
    (hF_s : fieldsCost [xs, List.replicate xs.length true, List.replicate T true,
      List.replicate (T + xs.length + 1) true, List.replicate (T + 2) true,
      List.replicate (2 * T + xs.length) true] ≤ S_s) (M : Nat) :
    let m := xs.length
    ∃ t M', t ≤ 250 * S_s ^ 2 ∧
      Executes (step p) (base, [], none,
        encodeFields [xs, List.replicate m true, List.replicate T true] ++ blanks M) t
        (exits 0, [], none,
          encodeFields [xs, List.replicate m true, List.replicate T true,
            List.replicate (T + m + 1) true, List.replicate (T + 2) true,
            List.replicate (2 * T + m) true] ++ blanks M') := by
  let m := xs.length; let rm := List.replicate m true; let rT := List.replicate T true
  let r3 := List.replicate (T + m + 1) true; let r4 := List.replicate (T + 2) true
  let r5 := List.replicate (2 * T + m) true
  have hF_base : xs.length + m + T + (T + m + 1) + (T + 2) + (2 * T + m) + 12 ≤ S_s := by
    have := hF_s; simp only [fc_cons, fc_nil, List.length_replicate] at this; omega
  have hfc_s : ∀ ws, fieldsCost ws ≤ xs.length + m + T + (T + m + 1) + (T + 2) +
      (2 * T + m) + 12 → fieldsCost ws ≤ S_s := fun _ hw => le_trans hw hF_base
  have hT_eq : [] ++ rT.flatMap (fun _ => [true]) = rT := by
    rw [List.nil_append, flatMap_const_true, List.length_replicate]
  unfold clSetupStage2 at h
  let B₂ := (3 * S_s + 2) + (25 * S_s ^ 2 + (25 * S_s ^ 2 + ((7 * S_s + 5) +
    ((3 * S_s + 2) + (25 * S_s ^ 2 + ((7 * S_s + 5) + ((3 * S_s + 2) +
      (25 * S_s ^ 2 + (25 * S_s ^ 2 + 25 * S_s ^ 2)))))))))
  have hrun : ∃ t M', t ≤ B₂ ∧ Executes (step p) (base, [], none, encodeFields [xs, rm, rT] ++ blanks M) t
      (exits 0, [], none, encodeFields [xs, rm, rT, r3, r4, r5] ++ blanks M') :=
    seq_push_s [xs, rm, rT] _ rfl
      (hfc_s _ (by simp only [rm, rT, fc_cons, fc_nil, List.length_replicate]; omega))
      (Nat.add_pos_left (mapScanIrred_len_pos 2 0 _) _) h fun M1 h1 =>
    seq_scan_s [xs, rm] [] _ rT [] rT _ rfl rfl (by decide) hS12
      (hfc_s _ (by simp only [rm, rT, fc_app, fc_cons, fc_nil, List.length_replicate, List.length_nil]; omega))
      hT_eq (Nat.add_pos_left (mapScanIrred_len_pos 1 1 _) _) h1 fun M2 h2 =>
    seq_scan_s [xs] [rT] _ rm rT _ _ rfl rfl (by decide) hS12
      (hfc_s _ (by simp only [rm, rT, fc_app, fc_cons, fc_nil, List.length_replicate]; omega))
      (by rw [flatMap_const_true, List.length_replicate, replicate_true_append])
      (Nat.add_pos_left (appendConstIrred_len_pos 3 _) _) h2 fun M3 h3 =>
    seq_const_s [xs, rm, rT] _ [true] r3 _ rfl
      (hfc_s _ (by simp only [rm, rT, fc_app, fc_cons, fc_nil, List.length_replicate]; omega))
      (by simp only [List.length_cons, List.length_nil]; omega) (List.replicate_add (T + m) 1 true).symm
      (Nat.add_pos_left (pushFieldIrred_len_pos 4) _) h3 fun M4 h4 =>
    seq_push_s [xs, rm, rT, r3] _ rfl
      (hfc_s _ (by simp only [rm, rT, r3, fc_cons, fc_nil, List.length_replicate]; omega))
      (Nat.add_pos_left (mapScanIrred_len_pos 2 1 _) _) h4 fun M5 h5 =>
    seq_scan_s [xs, rm] [r3] _ rT [] rT _ rfl rfl (by decide) hS12
      (hfc_s _ (by simp only [rm, rT, r3, fc_app, fc_cons, fc_nil, List.length_replicate,
        List.length_nil]; omega))
      hT_eq (Nat.add_pos_left (appendConstIrred_len_pos 4 _) _) h5 fun M6 h6 =>
    seq_const_s [xs, rm, rT, r3] rT [true, true] r4 _ rfl
      (hfc_s _ (by simp only [rm, rT, r3, fc_app, fc_cons, fc_nil, List.length_replicate]; omega))
      (by simp only [List.length_cons, List.length_nil]; omega) (List.replicate_add T 2 true).symm
      (Nat.add_pos_left (pushFieldIrred_len_pos 5) _) h6 fun M7 h7 =>
    seq_push_s [xs, rm, rT, r3, r4] _ rfl
      (hfc_s _ (by simp only [rm, rT, r3, r4, fc_cons, fc_nil, List.length_replicate]; omega))
      (Nat.add_pos_left (mapScanIrred_len_pos 2 2 _) _) h7 fun M8 h8 =>
    seq_scan_s [xs, rm] [r3, r4] _ rT [] rT _ rfl rfl (by decide) hS12
      (hfc_s _ (by simp only [rm, rT, r3, r4, fc_app, fc_cons, fc_nil, List.length_replicate,
        List.length_nil]; omega))
      hT_eq (Nat.add_pos_left (mapScanIrred_len_pos 2 2 _) _) h8 fun M9 h9 =>
    seq_scan_s [xs, rm] [r3, r4] _ rT rT (List.replicate (T + T) true) _ rfl rfl (by decide) hS12
      (hfc_s _ (by simp only [rm, rT, r3, r4, fc_app, fc_cons, fc_nil, List.length_replicate]; omega))
      (by rw [flatMap_const_true, List.length_replicate, replicate_true_append])
      (mapScanIrred_len_pos 1 3 _) h9 fun M10 h10 =>
    setup_scan_exec [xs] [rT, r3, r4] _ rm (List.replicate (T + T) true) r5 rfl rfl (by decide) hS12
      (hfc_s _ (by simp only [rm, rT, r3, r4, fc_app, fc_cons, fc_nil, List.length_replicate]; omega))
      (by dsimp only [r5]; rw [flatMap_const_true, List.length_replicate, replicate_true_append, ← Nat.two_mul])
      h10 M10
  have h1S : S_s ≤ S_s ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left S_s (by omega)
  have h12_sq : 12 ≤ S_s ^ 2 := by have := Nat.pow_le_pow_left hS12 2; omega
  exact step_fs_mono (by dsimp only [B₂]; omega) hrun

private theorem clSetupStage3_exec (pTarget : Program) {p : Program} {base : Nat}
    {exits : Fin 1 → Nat} (h : Installed (clSetupStage3 pTarget) p base exits) (xs : Word)
    (T S_s : Nat) (hS12 : 12 ≤ S_s) (hF_full : fieldsCost (clSetupRegs pTarget T xs) ≤ S_s)
    (M : Nat) :
    let m := xs.length
    ∃ t M', t ≤ 100 * S_s ^ 2 ∧
      Executes (step p) (base, [], none,
        encodeFields [xs, List.replicate m true, List.replicate T true,
          List.replicate (T + m + 1) true, List.replicate (T + 2) true,
          List.replicate (2 * T + m) true] ++ blanks M) t
        (exits 0, [], none, encodeFields (clSetupRegs pTarget T xs ++ [[]]) ++ blanks M') := by
  let m := xs.length; let rm := List.replicate m true; let rT := List.replicate T true
  let r3 := List.replicate (T + m + 1) true; let r4 := List.replicate (T + 2) true
  let r5 := List.replicate (2 * T + m) true; let rW := List.replicate (clW m T) true
  let rR := List.replicate (clStride pTarget m T) true
  have hF_eq : xs.length + m + T + (T + m + 1) + (T + 2) + (2 * T + m) +
      (2 * T + m + 2) + (clQ pTarget + 9 + 4 * (2 * T + m + 2)) + 16 ≤ S_s := by
    have := hF_full; simp only [clSetupRegs_fc, clStride, clW] at this; exact this
  have hfc_s : ∀ ws, fieldsCost ws ≤ xs.length + m + T + (T + m + 1) + (T + 2) +
      (2 * T + m) + (2 * T + m + 2) + (clQ pTarget + 9 + 4 * (2 * T + m + 2)) + 16 →
      fieldsCost ws ≤ S_s := fun _ hw => le_trans hw hF_eq
  have hrR_eq : List.replicate (clQ pTarget + 9) true ++
      rW.flatMap (fun _ => [true, true, true, true]) = rR := by
    rw [flatMap_const_four_true, List.length_replicate]
    exact (List.replicate_add (clQ pTarget + 9) (4 * clW m T) true).symm
  have hfc_6 : fieldsCost [xs, rm, rT, r3, r4, r5, rW] ≤ S_s :=
    hfc_s _ (by simp only [rm, rT, r3, r4, r5, rW, fc_cons, fc_nil, List.length_replicate, clW]; omega)
  have hfc_6b : fieldsCost ([xs, rm, rT, r3, r4, r5, rW] ++ [[]]) ≤ S_s :=
    hfc_s _ (by simp only [rm, rT, r3, r4, r5, rW, fc_app, fc_cons, fc_nil, List.length_replicate,
      List.length_nil, clW]; omega)
  have hfc_6c : fieldsCost ([xs, rm, rT, r3, r4, r5] ++ (rW :: ([] ++
      [List.replicate (clQ pTarget + 9) true]))) ≤ S_s :=
    hfc_s _ (by simp only [rm, rT, r3, r4, r5, rW, fc_app, fc_cons, fc_nil,
      List.length_replicate, clW]; omega)
  unfold clSetupStage3 at h
  let B₃ := (3 * S_s + 2) + (25 * S_s ^ 2 + ((7 * S_s + 5) + ((3 * S_s + 2) +
    ((7 * S_s + 5) + (25 * S_s ^ 2 + (3 * S_s + 2))))))
  have h1S : S_s ≤ S_s ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left S_s (by omega)
  have h12_sq : 12 ≤ S_s ^ 2 := by have := Nat.pow_le_pow_left hS12 2; omega
  exact step_fs_mono (B₁ := B₃) (by dsimp only [B₃]; omega) (by
    refine seq_push_s [xs, rm, rT, r3, r4, r5] _ rfl
      (hfc_s _ (by simp only [rm, rT, r3, r4, r5, fc_cons, fc_nil, List.length_replicate]; omega))
      (Nat.add_pos_left (mapScanIrred_len_pos 5 0 _) _) h fun M1 h1 =>
    seq_scan_s [xs, rm, rT, r3, r4] [] _ r5 [] _ _ rfl rfl (by decide) hS12
      (hfc_s _ (by simp only [rm, rT, r3, r4, r5, fc_app, fc_cons, fc_nil, List.length_replicate,
        List.length_nil]; omega)) (by rw [List.nil_append, flatMap_const_true, List.length_replicate])
      (Nat.add_pos_left (appendConstIrred_len_pos 6 _) _) h1 fun M2 h2 =>
    seq_const_s [xs, rm, rT, r3, r4, r5] _ [true, true] rW _ rfl
      (hfc_s _ (by simp only [rm, rT, r3, r4, r5, fc_app, fc_cons, fc_nil, List.length_replicate]; omega))
      (by simp only [List.length_cons, List.length_nil]; omega) (List.replicate_add (2 * T + m) 2 true).symm
      (Nat.add_pos_left (pushFieldIrred_len_pos 7) _) h2 fun M3 h3 =>
    seq_push_s [xs, rm, rT, r3, r4, r5, rW] _ rfl hfc_6
      (Nat.add_pos_left (appendConstIrred_len_pos 7 _) _) h3 fun M4 h4 =>
    seq_const_s [xs, rm, rT, r3, r4, r5, rW] [] _ (List.replicate (clQ pTarget + 9) true) _ rfl hfc_6b
      (by simp only [List.length_replicate]; omega) (List.nil_append _)
      (Nat.add_pos_left (mapScanIrred_len_pos 6 0 _) _) h4 fun M5 h5 =>
    seq_scan_s [xs, rm, rT, r3, r4, r5] [] _ rW _ rR _ rfl rfl (by decide) hS12 hfc_6c
      hrR_eq (pushFieldIrred_len_pos 8) h5 fun M6 h6 => by
        simpa only [show [xs, rm, rT, r3, r4, r5, rW, rR] = clSetupRegs pTarget T xs from rfl,
          List.cons_append, List.nil_append] using setup_push_exec (clSetupRegs pTarget T xs) rfl hF_full h6 M6)

/-- Execution specification for `clSetupBlock pTarget Tc Tk`: materializes
`clSetupRegs pTarget T xs ++ [[]]` on tape from `[xs]`. -/
theorem clSetupBlock_exec (pTarget : Program) (Tc Tk : Nat) {p : Program} {base : Nat}
    {exits : Fin 1 → Nat} (h : Installed (clSetupBlock pTarget Tc Tk) p base exits) (xs : Word) (M : Nat) :
    let m := xs.length; let T := Tc * (m + 1) ^ Tk; let S_s := fieldsCost (clSetupRegs pTarget T xs) + m + 12
    ∃ t M', t ≤ (OptimalProofSystems.pushPolyUnaryCost Tc Tk + 500) * S_s ^ (2 * Tk + 4) ∧
      Executes (step p) (base, [], none, encodeFields [xs] ++ blanks M) t
        (exits 0, [], none, encodeFields (clSetupRegs pTarget T xs ++ [[]]) ++ blanks M') := by
  dsimp only; set m := xs.length; set T := Tc * (m + 1) ^ Tk
  set F := fieldsCost (clSetupRegs pTarget T xs); set S_s := F + m + 12
  have hS12 : 12 ≤ S_s := by dsimp [S_s]; omega
  have h350 := Nat.mul_le_mul_left 350 (Nat.pow_le_pow_right (by omega : 1 ≤ S_s) (by omega : 2 ≤ 2 * Tk + 4))
  unfold clSetupBlock at h
  refine step_fs_mono (by
    rw [Nat.add_mul (OptimalProofSystems.pushPolyUnaryCost Tc Tk) 30,
      Nat.add_mul (OptimalProofSystems.pushPolyUnaryCost Tc Tk) 500]
    clear * - h350; omega) (step_fs_seq
    (Nat.add_pos_left (by unfold clSetupStage2; exact Nat.add_pos_left (pushFieldIrred_len_pos 3) _) _) h
    [xs] [xs, List.replicate m true, List.replicate T true] (clSetupRegs pTarget T xs ++ [[]]) M
    ((OptimalProofSystems.pushPolyUnaryCost Tc Tk + 30) * S_s ^ (2 * Tk + 4)) (250 * S_s ^ 2 + 100 * S_s ^ 2)
    (fun hi => clSetupStage1_exec Tc Tk F hi xs M (by
      simp only [F, clSetupRegs_fc, fc_cons, fc_nil, List.length_replicate, m, T]
      omega))
    fun M1 h1 => step_fs_seq (by unfold clSetupStage3; exact Nat.add_pos_left (pushFieldIrred_len_pos 6) _) h1
      _ [xs, List.replicate m true, List.replicate T true,
        List.replicate (T + m + 1) true, List.replicate (T + 2) true, List.replicate (2 * T + m) true]
      _ M1 (250 * S_s ^ 2) (100 * S_s ^ 2)
      (fun hi => clSetupStage2_exec hi xs T S_s hS12 (by
        simp only [S_s, F, clSetupRegs_fc, fc_cons, fc_nil, List.length_replicate]; omega) M1)
      (fun M2 hi => clSetupStage3_exec pTarget hi xs T S_s hS12 (by dsimp [S_s]; omega) M2))

private theorem appendOut8_exec_S (cs : Word) (F OutMax : Nat)
    {Inv : List Word → Prop} (hInvLen : ∀ r, Inv r → r.length = 8) :
    EmitAppends (appendOut8 cs) ((3 * cs.length + 4) * (F + OutMax + 10)) F OutMax
      (fun _ => cs) Inv := by
  refine emitAppends_mono (appendOut8_exec cs F OutMax hInvLen) ?_
  have h2 : 2 * F + 2 * OutMax + 5 ≤ 4 * (F + OutMax + 10) := by omega
  have hmul : 3 * cs.length ≤ 3 * cs.length * (F + OutMax + 10) :=
    Nat.le_mul_of_pos_right _ (by omega)
  rw [Nat.add_mul]
  clear * - h2 hmul; omega

/-- Linear-to-quadratic scaling inequality `S ≤ S ^ 2` for `10 ≤ S`. -/
theorem s_le_sq {S : Nat} (hS : 10 ≤ S) : S ≤ S ^ 2 := by
  rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left S (by omega)

/-- Quadratic-to-cubic scaling inequality `S ^ 2 ≤ S ^ 3` for `10 ≤ S`. -/
theorem s_sq_le_cube {S : Nat} (hS : 10 ≤ S) : S ^ 2 ≤ S ^ 3 :=
  Nat.pow_le_pow_right (by omega) (by omega)

private theorem s_cube_le_four {S : Nat} (hS : 10 ≤ S) : S ^ 3 ≤ S ^ 4 :=
  Nat.pow_le_pow_right (by omega) (by omega)

private theorem h340_s_sq_le_cube {S : Nat} (h10 : 10 ≤ S) : 340 * S ^ 2 ≤ 34 * S ^ 3 := by
  have hten : 10 * S ^ 2 ≤ S ^ 3 :=
    calc 10 * S ^ 2 ≤ S * S ^ 2 := Nat.mul_le_mul_right _ h10
      _ = S ^ 2 * S := Nat.mul_comm S (S ^ 2)
      _ = S ^ 3 := rfl
  have h := Nat.mul_le_mul_left 34 hten; rw [← Nat.mul_assoc] at h; exact h

private theorem emitLen8_exec_S {k : Nat} (hk : k < 8) (F OutMax : Nat)
    {Inv : List Word → Prop} (hInvLen : ∀ r, Inv r → r.length = 8) :
    EmitAppends (emitLen8 k) (20 * (F + OutMax + 10) ^ 2) F OutMax
      (fun r => List.replicate (r.getD k []).length true) Inv := by
  have hm := emitMapScan1_exec hk (fun _ => [true]) (fun _ => le_refl 1) F OutMax hInvLen
  unfold emitLen8; simpa only [flatMap_const_true] using hm

private theorem emitNot8_exec_S {k : Nat} (hk : k < 8) (F OutMax : Nat)
    {Inv : List Word → Prop} (hInvLen : ∀ r, Inv r → r.length = 8) :
    EmitAppends (emitNot8 k) (20 * (F + OutMax + 10) ^ 2) F OutMax
      (fun r => List.replicate ((r.getD k []).countP not) true) Inv := by
  have hm := emitMapScan1_exec hk (fun b => if b then [] else [true])
    (fun b => by cases b <;> decide) F OutMax hInvLen
  unfold emitNot8; simpa only [flatMap_if_not_true] using hm

/-- Compiled Polish-prefix body of `e : RelExpr` at concrete coordinates `(rowBase, R, i, j)`
assuming every variable occurrence is in range. -/
def relExprBody (rowBase R i j : Nat) : RelExpr → Word
  | .falsum => [false, false]
  | .neg e => [false, true] ++ relExprBody rowBase R i j e
  | .conj e₁ e₂ => [true, false] ++ relExprBody rowBase R i j e₁ ++ relExprBody rowBase R i j e₂
  | .var b off => [true, true, true] ++ SATCertificate.unary (b.idx rowBase R i j + off)

/-- Syntactic in-bounds predicate ensuring every `.var b off` in `e` maps below `N`. -/
def _root_.PNP.ClockedGSTRefuter.RelExpr.InBounds (N rowBase R i j : Nat) : RelExpr → Prop
  | .falsum => True
  | .neg e => e.InBounds N rowBase R i j
  | .conj e₁ e₂ => e₁.InBounds N rowBase R i j ∧ e₂.InBounds N rowBase R i j
  | .var b off => b.idx rowBase R i j + off < N

/-- When every variable in `e : RelExpr` is in bounds below `N`,
`encodeBody (e.toFormula ...)` equals `relExprBody ... e`. -/
theorem encodeBody_toFormula_of_inBounds {N rowBase R i j : Nat} {e : RelExpr}
    (hb : e.InBounds N rowBase R i j) :
    SATCertificate.encodeBody (e.toFormula N rowBase R i j) = relExprBody rowBase R i j e := by
  induction e with
  | falsum => rfl
  | neg e ih =>
      simp only [RelExpr.toFormula, SATCertificate.encodeBody, relExprBody, ih hb]
  | conj e₁ e₂ ih₁ ih₂ =>
      simp only [RelExpr.toFormula, SATCertificate.encodeBody, relExprBody,
        ih₁ hb.1, ih₂ hb.2, List.append_assoc]
  | var b off =>
      dsimp only [RelExpr.InBounds] at hb
      simp only [RelExpr.toFormula, mkVar, dite_eq_left_of_eq_true (eq_true hb),
        SATCertificate.encodeBody, relExprBody]

/-- Syntactic size of a `RelExpr`, used to bound emitted bit-lengths and step counts. -/
def _root_.PNP.ClockedGSTRefuter.RelExpr.size : RelExpr → Nat
  | .falsum => 1
  | .neg e => 1 + e.size
  | .conj e₁ e₂ => 1 + e₁.size + e₂.size
  | .var _ _ => 1

/-- Bit-length bound on `relExprBody` for an in-bounds `RelExpr`. -/
theorem relExprBody_length_le {N rowBase R i j : Nat} {e : RelExpr}
    (hb : e.InBounds N rowBase R i j) :
    (relExprBody rowBase R i j e).length ≤ e.size * (N + 4) := by
  induction e with
  | falsum => simp only [relExprBody, RelExpr.size, List.length_cons, List.length_nil, Nat.one_mul]; omega
  | neg e ih =>
      have := ih hb
      simp only [relExprBody, RelExpr.size, List.length_append, List.length_cons, List.length_nil,
        Nat.add_mul, Nat.one_mul]
      omega
  | conj e₁ e₂ ih₁ ih₂ =>
      have h1 := ih₁ hb.1
      have h2 := ih₂ hb.2
      simp only [relExprBody, RelExpr.size, List.length_append, List.length_cons, List.length_nil,
        Nat.add_mul, Nat.one_mul]
      omega
  | var b off =>
      dsimp only [RelExpr.InBounds] at hb
      simp only [relExprBody, RelExpr.size, SATCertificate.unary, List.length_append,
        List.length_cons, List.length_nil, List.length_replicate, Nat.one_mul]
      omega

/-- Compile a `RelExpr` into an 8-register `Block 1` emitter parameterized by a `VarBase`
emitter callback `bEmit`. -/
def emitRelExprBlock (bEmit : VarBase → Block 1) : RelExpr → Block 1
  | .falsum => appendOut8 [false, false]
  | .neg e => (appendOut8 [false, true]).seq (emitRelExprBlock bEmit e)
  | .conj e₁ e₂ =>
      ((appendOut8 [true, false]).seq (emitRelExprBlock bEmit e₁)).seq (emitRelExprBlock bEmit e₂)
  | .var b off =>
      ((appendOut8 [true, true, true]).seq (bEmit b)).seq
        (appendOut8 (List.replicate off true ++ [false]))

/-- `emitRelExprBlock bEmit e` has positive state count whenever every `bEmit b` does. -/
theorem emitRelExprBlock_len_pos {bEmit : VarBase → Block 1}
    (_hb : ∀ b, 0 < (bEmit b).len) : ∀ e : RelExpr, 0 < (emitRelExprBlock bEmit e).len
  | .falsum => appendOut8_len_pos _
  | .neg _ => Nat.add_pos_left (appendOut8_len_pos _) _
  | .conj _ _ => Nat.add_pos_left (Nat.add_pos_left (appendOut8_len_pos _) _) _
  | .var _ _ => Nat.add_pos_left (Nat.add_pos_left (appendOut8_len_pos _) _) _

/-- Syntactic step bound for `emitRelExprBlock` under base variable-emitter budget `StepBase`
and uniform tape scale `S`. -/
def emitRelExprCost (StepBase S : Nat) : RelExpr → Nat
  | .falsum => 10 * S
  | .neg e => 10 * S + emitRelExprCost StepBase S e
  | .conj e₁ e₂ => 10 * S + emitRelExprCost StepBase S e₁ + emitRelExprCost StepBase S e₂
  | .var _ off => 13 * S + StepBase + (3 * (off + 1) + 4) * S

/-- Predicate asserting that `bEmit` emits `b.idx rowBase R i j` unary `true` bits within
`StepBase` transitions while preserving all `8` registers satisfying `Inv`. -/
def VarEmitterOk (bEmit : VarBase → Block 1) (StepBase F OutMax rowBase R i j : Nat)
    (Inv : List Word → Prop) : Prop :=
  ∀ b : VarBase,
    0 < (bEmit b).len ∧
    EmitAppends (bEmit b) StepBase F OutMax
      (fun _ => List.replicate (b.idx rowBase R i j) true) Inv

private theorem emitRelExprBlock_exec {bEmit : VarBase → Block 1}
    {StepBase F OutMax rowBase R i j : Nat} {Inv : List Word → Prop}
    (hInvLen : ∀ r, Inv r → r.length = 8)
    (hb : VarEmitterOk bEmit StepBase F OutMax rowBase R i j Inv) :
    ∀ e : RelExpr,
      EmitAppends (emitRelExprBlock bEmit e) (emitRelExprCost StepBase (F + OutMax + 10) e)
        F OutMax (fun _ => relExprBody rowBase R i j e) Inv
  | .falsum => by
      dsimp only [emitRelExprBlock, relExprBody]
      refine emitAppends_mono (appendOut8_exec_S [false, false] F OutMax hInvLen) ?_
      dsimp only [emitRelExprCost, List.length_cons, List.length_nil]
      omega
  | .neg e => by
      have ih := emitRelExprBlock_exec hInvLen hb e
      have h1 := appendOut8_exec_S [false, true] F OutMax hInvLen
      have hseq := emitAppends_seq (appendOut8_len_pos _)
        (emitRelExprBlock_len_pos (fun b => (hb b).1) e) h1 ih
      dsimp only [emitRelExprBlock, relExprBody]
      refine emitAppends_mono hseq ?_
      dsimp only [emitRelExprCost, List.length_cons, List.length_nil]; omega
  | .conj e₁ e₂ => by
      have ih₁ := emitRelExprBlock_exec hInvLen hb e₁
      have ih₂ := emitRelExprBlock_exec hInvLen hb e₂
      have h1 := appendOut8_exec_S [true, false] F OutMax hInvLen
      have hp1 := emitAppends_seq (appendOut8_len_pos _)
        (emitRelExprBlock_len_pos (fun b => (hb b).1) e₁) h1 ih₁
      have hseq := emitAppends_seq
        (Nat.add_pos_left (appendOut8_len_pos _) _)
        (emitRelExprBlock_len_pos (fun b => (hb b).1) e₂) hp1 ih₂
      dsimp only [emitRelExprBlock, relExprBody]
      refine emitAppends_mono (by simpa only [List.append_assoc] using hseq) ?_
      dsimp only [emitRelExprCost, List.length_cons, List.length_nil]; omega
  | .var b off => by
      have hpre := appendOut8_exec_S [true, true, true] F OutMax hInvLen
      have hv := (hb b).2
      have hp1 := emitAppends_seq (appendOut8_len_pos _) (hb b).1 hpre hv
      have hsuf := appendOut8_exec_S (List.replicate off true ++ [false]) F OutMax hInvLen
      have hseq := emitAppends_seq (Nat.add_pos_left (appendOut8_len_pos _) _)
        (appendOut8_len_pos _) hp1 hsuf
      have hrep : List.replicate (b.idx rowBase R i j) true ++
            (List.replicate off true ++ [false]) =
            SATCertificate.unary (b.idx rowBase R i j + off) := by
          simp only [SATCertificate.unary, List.append_assoc, List.replicate_add]
      dsimp only [emitRelExprBlock, relExprBody]
      refine emitAppends_mono (by simpa only [List.append_assoc, hrep] using hseq) ?_
      simp only [emitRelExprCost, List.length_append, List.length_replicate,
        List.length_cons, List.length_nil, Nat.zero_add]
      omega

/-- Emit a `conjStream` over a static list of `RelExpr`s onto the trailing output field `out`. -/
def emitRelListBlock (bEmit : VarBase → Block 1) : List RelExpr → Block 1
  | [] => passJump 0
  | e :: es => ((appendOut8 [true, false]).seq (emitRelExprBlock bEmit e)).seq
      (emitRelListBlock bEmit es)

/-- `emitRelListBlock bEmit es` has strictly positive state count. -/
theorem emitRelListBlock_len_pos (bEmit : VarBase → Block 1) :
    ∀ es : List RelExpr, 0 < (emitRelListBlock bEmit es).len
  | [] => passJump_len_pos 0
  | _ :: _ => Nat.add_pos_left (Nat.add_pos_left (appendOut8_len_pos _) _) _

/-- Syntactic step bound for `emitRelListBlock bEmit es`. -/
def emitRelListCost (StepBase S : Nat) : List RelExpr → Nat
  | [] => 1
  | e :: es => 10 * S + emitRelExprCost StepBase S e + emitRelListCost StepBase S es

private theorem emitRelListBlock_exec {bEmit : VarBase → Block 1}
    {StepBase F OutMax N rowBase R i j : Nat} {Inv : List Word → Prop}
    (hInvLen : ∀ r, Inv r → r.length = 8)
    (hb : VarEmitterOk bEmit StepBase F OutMax rowBase R i j Inv) :
    ∀ es : List RelExpr, (∀ e ∈ es, e.InBounds N rowBase R i j) →
      EmitAppends (emitRelListBlock bEmit es) (emitRelListCost StepBase (F + OutMax + 10) es)
        F OutMax (fun _ => conjStream (es.map (RelExpr.toFormula N rowBase R i j))) Inv
  | [], _ => by
      simpa only [emitRelListBlock, emitRelListCost, List.map_nil, conjStream, List.flatMap_nil] using
        emitAppends_nop F OutMax Inv
  | e :: es, hbes => by
      have he : e.InBounds N rowBase R i j := hbes e (List.mem_cons_self)
      have hes : ∀ e' ∈ es, e'.InBounds N rowBase R i j :=
        fun e' hm => hbes e' (List.mem_cons_of_mem e hm)
      have h1 := appendOut8_exec_S [true, false] F OutMax hInvLen
      have h2 := emitRelExprBlock_exec hInvLen hb e
      have h12 := emitAppends_seq (appendOut8_len_pos _)
        (emitRelExprBlock_len_pos (fun b => (hb b).1) e) h1 h2
      have h3 := emitRelListBlock_exec hInvLen hb es hes
      have h123 := emitAppends_seq (Nat.add_pos_left (appendOut8_len_pos _) _)
        (emitRelListBlock_len_pos bEmit es) h12 h3
      have heb := encodeBody_toFormula_of_inBounds he
      dsimp only [emitRelListBlock]
      refine emitAppends_mono
        (by simpa only [List.map_cons, conjStream, List.flatMap_cons, List.append_assoc, heb] using h123) ?_
      dsimp only [emitRelListCost, List.length_cons, List.length_nil]; omega

/-- Construct a `VarBase` emitter callback from emitters for `rowBase`, `zeroJ`, and `j`. -/
def bEmitOf (emitRB emitI emitJ : Block 1) : VarBase → Block 1
  | .zeroJ => emitI
  | .row => emitRB
  | .next => emitRB.seq (emitLen8 7)
  | .rowJ4 => emitRB.seq (emitJ.seq (emitJ.seq (emitJ.seq emitJ)))
  | .nextJ4 => (emitRB.seq (emitLen8 7)).seq (emitJ.seq (emitJ.seq (emitJ.seq emitJ)))

private theorem bEmitOf_ok {emitRB emitI emitJ : Block 1}
    {C_rb F OutMax rowBase R i j : Nat} {Inv : List Word → Prop}
    (hInvLen : ∀ r, Inv r → r.length = 8) (hR : ∀ r, Inv r → r.getD 7 [] = List.replicate R true)
    (hRB_pos : 0 < emitRB.len) (hI_pos : 0 < emitI.len) (hJ_pos : 0 < emitJ.len)
    (hRB : EmitAppends emitRB C_rb F OutMax (fun _ => List.replicate rowBase true) Inv)
    (hI : EmitAppends emitI (80 * (F + OutMax + 10) ^ 2) F OutMax (fun _ => List.replicate i true) Inv)
    (hJ : EmitAppends emitJ (80 * (F + OutMax + 10) ^ 2) F OutMax (fun _ => List.replicate j true) Inv) :
    VarEmitterOk (bEmitOf emitRB emitI emitJ) (C_rb + 340 * (F + OutMax + 10) ^ 2)
      F OutMax rowBase R i j Inv := by
  let S := F + OutMax + 10
  have hL7 : EmitAppends (emitLen8 7) (20 * S ^ 2) F OutMax (fun _ => List.replicate R true) Inv := by
    intro p base exits regs out M hi hF hOut hinst
    have h7eq : (regs.getD 7 []).length = R := by rw [hR regs hi, List.length_replicate]
    obtain ⟨t, M', ht, hex⟩ := emitLen8_exec_S (k := 7) (by decide) F OutMax hInvLen
      p base exits regs out M hi hF (by dsimp only; rw [h7eq]; exact hOut) hinst
    dsimp only at hex; rw [h7eq] at hex; exact ⟨t, M', ht, hex⟩
  have hJ4 : EmitAppends (emitJ.seq (emitJ.seq (emitJ.seq emitJ))) (320 * S ^ 2) F OutMax
      (fun _ => List.replicate (4 * j) true) Inv := by
    have h4 := emitAppends_seq hJ_pos (Nat.add_pos_left hJ_pos _) hJ
      (emitAppends_seq hJ_pos (Nat.add_pos_left hJ_pos _) hJ (emitAppends_seq hJ_pos hJ_pos hJ hJ))
    refine emitAppends_mono
      (by simpa only [replicate_true_append, show j + (j + (j + j)) = 4 * j by omega] using h4)
      (by dsimp [S]; omega)
  have hJ4_pos : 0 < (emitJ.seq (emitJ.seq (emitJ.seq emitJ))).len := Nat.add_pos_left hJ_pos _
  intro b; cases b with
  | zeroJ => exact ⟨hI_pos, emitAppends_mono hI (by omega)⟩
  | row => exact ⟨hRB_pos, emitAppends_mono hRB (by omega)⟩
  | next =>
      dsimp only [bEmitOf, VarBase.idx]
      exact ⟨Nat.add_pos_left hRB_pos _, emitAppends_mono
        (by simpa only [replicate_true_append] using emitAppends_seq hRB_pos (emitLen8_len_pos 7) hRB hL7)
        (by dsimp [S]; omega)⟩
  | rowJ4 =>
      dsimp only [bEmitOf, VarBase.idx]
      exact ⟨Nat.add_pos_left hRB_pos _, emitAppends_mono
        (by simpa only [replicate_true_append] using emitAppends_seq hRB_pos hJ4_pos hRB hJ4)
        (by dsimp [S]; omega)⟩
  | nextJ4 =>
      dsimp only [bEmitOf, VarBase.idx]
      have hRN := emitAppends_seq hRB_pos (emitLen8_len_pos 7) hRB hL7
      exact ⟨Nat.add_pos_left (Nat.add_pos_left hRB_pos _) _, emitAppends_mono
        (by simpa only [replicate_true_append, Nat.add_assoc] using
          emitAppends_seq (Nat.add_pos_left hRB_pos _) hJ4_pos hRN hJ4) (by dsimp [S]; omega)⟩

private theorem reg_rep_le_F {regs : List Word} {k K F : Nat} (hk : k < 8)
    (h8 : regs.length = 8) (hrep : regs.getD k [] = List.replicate K true) (hF : fieldsCost regs ≤ F) :
    K ≤ F := by
  have hk' : k < regs.length := by omega
  have hge : regs[k]'hk' = List.replicate K true := by
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some] using hrep
  have hsp := list_eq_take_cons_drop hk'
  have hfc := hF; rw [hsp, fc_app, fc_app, fc_cons, hge, List.length_replicate] at hfc; omega

private theorem flatMap_replicate_const (R c : Nat) :
    (List.range R).flatMap (fun _ => List.replicate c true) = List.replicate (c * R) true := by
  induction R with
  | zero => simp
  | succ n ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, ih, Nat.mul_succ, replicate_true_append]

private theorem emitRowBaseAux_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (b2 : Block 1) (hb2 : 0 < b2.len) (c : Nat)
    (h : Installed ((emitLen8 1).seq (forResetBlock 7 b2)) p base exits)
    (regs : List Word) (out : Word) (M F OutMax m R : Nat)
    (h8 : regs.length = 8) (h1 : regs.getD 1 [] = List.replicate m true)
    (h7 : regs.getD 7 [] = List.replicate R true)
    (hF : fieldsCost regs ≤ F) (hOut : out.length + (m + c * R) ≤ OutMax)
    (hb2_exec : ∀ (r' : List Word) (curOut : Word) (Mb b_sub : Nat) (ex_sub : Fin 1 → Nat),
      r'.length = 8 → (∀ j, j ≠ 7 → r'.getD j [] = regs.getD j []) →
      fieldsCost r' ≤ F → curOut.length + c ≤ OutMax → Installed b2 p b_sub ex_sub →
      ∃ tb Mb', tb ≤ 20 * (F + OutMax + 10) ^ 2 ∧
        Executes (step p) (b_sub, [], none, encodeFields (r' ++ [curOut]) ++ blanks Mb) tb
          (ex_sub 0, [], none, encodeFields (r' ++ [curOut ++ List.replicate c true]) ++ blanks Mb')) :
    ∃ tf M', tf ≤ 80 * (F + OutMax + 10) ^ 3 ∧
      Executes (step p) (base, [], none, encodeFields (regs ++ [out]) ++ blanks M) tf
        (exits 0, [], none,
          encodeFields (regs ++ [out ++ List.replicate (m + c * R) true]) ++ blanks M') := by
  let S := F + OutMax + 10; have h10 : 10 ≤ S := by dsimp [S]; omega
  have hR_le : R ≤ F := reg_rep_le_F (by decide) h8 h7 hF
  have hflat := flatMap_replicate_const R c
  have htr_out : (out ++ List.replicate m true).length +
      ((List.range R).flatMap fun _ => List.replicate c true).length ≤ OutMax := by
    rw [hflat, List.length_append, List.length_replicate, List.length_replicate]; omega
  rw [← replicate_true_append m (c * R), ← List.append_assoc]
  refine step_fs_mono ?_ (step_fs_seq (forResetBlock_len_pos 7 _) h (regs ++ [out])
    (regs ++ [out ++ List.replicate m true])
    (regs ++ [out ++ List.replicate m true ++ List.replicate (c * R) true])
    M (20 * S ^ 2) ((R + 1) * (4 * F + 20 * S ^ 2 + 24) + 5 * F + 6)
    (fun {eA} hi => by
      have h1len : (regs.getD 1 []).length = m := by rw [h1, List.length_replicate]
      obtain ⟨t1, M1, ht1, e1⟩ := emitLen8_exec_S (k := 1) (by decide) F OutMax
        (Inv := fun r => r = regs) (fun _ hr => hr ▸ h8) p base eA
        regs out M rfl hF (by dsimp only; rw [h1len, List.length_replicate]; omega) hi
      dsimp only at e1; rw [h1len] at e1; exact ⟨t1, M1, ht1, e1⟩)
    (fun M1 hi => by
      have hrep7 : regs[7]'(by omega) = List.replicate R true := by
        simpa only [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (show 7 < regs.length by omega), Option.getD_some] using h7
      obtain ⟨t2, M2, ht2, e2⟩ := forResetEmit_exec 7 R F OutMax (20 * S ^ 2) (by decide)
        hb2 hi regs h8 (by simpa only [h8] using hrep7) (fun _ => List.replicate c true)
        (out ++ List.replicate m true) M1 hF htr_out
        (fun r' curOut Mb b_sub ex_sub _ _ hr8 hother _ _ _ hFr hOutr hi_b =>
          hb2_exec r' curOut Mb b_sub ex_sub hr8 hother hFr
            (by simpa only [List.length_replicate] using hOutr) hi_b)
      rw [hflat] at e2; exact ⟨t2, M2, ht2, e2⟩))
  have hFS : F ≤ S := by dsimp [S]; omega
  have hS2 := s_le_sq h10; have h23 := s_sq_le_cube h10
  have hmul := Nat.mul_le_mul (show R + 1 ≤ 2 * S by clear * - hR_le hFS h10; omega)
    (by clear * - hFS hS2 h10; omega : 4 * F + 20 * S ^ 2 + 24 ≤ 27 * S ^ 2)
  rw [show 2 * S * (27 * S ^ 2) = 54 * S ^ 3 by
    rw [Nat.mul_assoc, Nat.mul_left_comm S 27, Nat.mul_comm S (S ^ 2), show S ^ 2 * S = S ^ 3 from rfl,
      ← Nat.mul_assoc]] at hmul
  dsimp [S] at hmul h23 hFS hS2 ⊢; clear * - hmul h23 hFS hS2; omega

private theorem emitRowBaseT_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed ((emitLen8 1).seq (forResetBlock 7 (emitNot8 2))) p base exits)
    (regs : List Word) (out : Word) (M F OutMax m t R : Nat)
    (h8 : regs.length = 8) (h1 : regs.getD 1 [] = List.replicate m true)
    (h2t : (regs.getD 2 []).countP not = t) (h7 : regs.getD 7 [] = List.replicate R true)
    (hF : fieldsCost regs ≤ F) (hOut : out.length + (m + t * R) ≤ OutMax) :
    ∃ tf M', tf ≤ 80 * (F + OutMax + 10) ^ 3 ∧
      Executes (step p) (base, [], none, encodeFields (regs ++ [out]) ++ blanks M) tf
        (exits 0, [], none,
          encodeFields (regs ++ [out ++ List.replicate (m + t * R) true]) ++ blanks M') := by
  refine emitRowBaseAux_exec (emitNot8 2) (emitNot8_len_pos 2) t h regs out M F OutMax m R
    h8 h1 h7 hF hOut fun r' curOut Mb b_sub ex_sub hr8 hother hFr hOutr hi_b => ?_
  have hr2_eq : (r'.getD 2 []).countP not = t := by rw [hother 2 (by decide), h2t]
  obtain ⟨tb, Mb', htb, eb⟩ := emitNot8_exec_S (k := 2) (by decide) F OutMax
    (Inv := fun z => z = r') (fun _ hz => hz ▸ hr8) p b_sub ex_sub
    r' curOut Mb rfl hFr (by dsimp only; rw [hr2_eq, List.length_replicate]; exact hOutr) hi_b
  dsimp only at eb; rw [hr2_eq] at eb; exact ⟨tb, Mb', htb, eb⟩

private theorem emitRowBaseEnd_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed ((emitLen8 1).seq (forResetBlock 7 (emitLen8 2))) p base exits)
    (regs : List Word) (out : Word) (M F OutMax m T R : Nat)
    (h8 : regs.length = 8) (h1 : regs.getD 1 [] = List.replicate m true)
    (h2 : regs.getD 2 [] = List.replicate T true) (h7 : regs.getD 7 [] = List.replicate R true)
    (hF : fieldsCost regs ≤ F) (hOut : out.length + (m + T * R) ≤ OutMax) :
    ∃ tf M', tf ≤ 80 * (F + OutMax + 10) ^ 3 ∧
      Executes (step p) (base, [], none, encodeFields (regs ++ [out]) ++ blanks M) tf
        (exits 0, [], none,
          encodeFields (regs ++ [out ++ List.replicate (m + T * R) true]) ++ blanks M') := by
  refine emitRowBaseAux_exec (emitLen8 2) (emitLen8_len_pos 2) T h regs out M F OutMax m R
    h8 h1 h7 hF hOut fun r' curOut Mb b_sub ex_sub hr8 hother hFr hOutr hi_b => ?_
  have hr2_eq : (r'.getD 2 []).length = T := by rw [hother 2 (by decide), h2, List.length_replicate]
  obtain ⟨tb, Mb', htb, eb⟩ := emitLen8_exec_S (k := 2) (by decide) F OutMax
    (Inv := fun z => z = r') (fun _ hz => hz ▸ hr8) p b_sub ex_sub
    r' curOut Mb rfl hFr (by dsimp only; rw [hr2_eq, List.length_replicate]; exact hOutr) hi_b
  dsimp only at eb; rw [hr2_eq] at eb; exact ⟨tb, Mb', htb, eb⟩

/-- Emit the `disjStream` component of `clCurSymConstraint p m T rb s` by looping over
tape cell index `j` (`0 ≤ j < W`) via `forResetBlock 6`. -/
def emitDisjCellStreamBlock (emitRB : Block 1) (p : Program) (s : Nat) : Block 1 :=
  forResetBlock 6
    ((appendOut8 [false, true, true, false, false, true, true, false]).seq
      ((emitRelExprBlock (bEmitOf emitRB (passJump 0) (emitNot8 6)) (.var .rowJ4 (clQ p + 9))).seq
        ((emitRelExprBlock (bEmitOf emitRB (passJump 0) (emitNot8 6))
          (.var .rowJ4 (clQ p + 10 + s))).seq
          (appendOut8 [false, true]))))

/-- `emitDisjCellStreamBlock` has strictly positive state count. -/
@[simp] theorem emitDisjCellStreamBlock_len_pos (emitRB : Block 1) (p : Program) (s : Nat) :
    0 < (emitDisjCellStreamBlock emitRB p s).len :=
  forResetBlock_len_pos 6 _

/-- Emit `conjStream [clCurSymConstraint p m T rb s]` onto the trailing output field `out`. -/
def emitCurSymBlock (emitRB : Block 1) (p : Program) (s : Nat) : Block 1 :=
  (appendOut8 [true, false, true, false, false, true, true, false, false, true, false, true]).seq
    ((emitRelExprBlock (bEmitOf emitRB (passJump 0) (passJump 0)) (.var .row (clQ p + s))).seq
      ((appendOut8 [false, true]).seq
        ((emitDisjCellStreamBlock emitRB p s).seq
          ((appendOut8 [false, false, false, true, true, false, false, true, false, true]).seq
            ((emitDisjCellStreamBlock emitRB p s).seq
              ((appendOut8 [false, false, false, true]).seq
                (emitRelExprBlock (bEmitOf emitRB (passJump 0) (passJump 0))
                  (.var .row (clQ p + s)))))))))

/-- `emitCurSymBlock` has strictly positive state count. -/
@[simp] theorem emitCurSymBlock_len_pos (emitRB : Block 1) (p : Program) (s : Nat) :
    0 < (emitCurSymBlock emitRB p s).len := by
  unfold emitCurSymBlock; exact Nat.add_pos_left (appendOut8_len_pos _) _

private theorem cl_stride_ge_17 (p : Program) (m T : Nat) : 17 ≤ clStride p m T := by
  simp only [clStride, clW]; omega

private theorem cl_row_lt_N {p : Program} {m T t off : Nat} (ht : t ≤ T)
    (hoff : off < clStride p m T) : m + t * clStride p m T + off < clVarCount p m T := by
  have hmul : t * clStride p m T ≤ T * clStride p m T := Nat.mul_le_mul_right _ ht
  have h1 : (T + 1) * clStride p m T = T * clStride p m T + clStride p m T := by
    rw [Nat.add_mul, Nat.one_mul]
  dsimp only [clVarCount]; omega

private theorem cl_rowJ4_ib {p : Program} {m T t j o : Nat} (ht : t ≤ T)
    (ho : 4 * j + o < clStride p m T) :
    (RelExpr.var .rowJ4 o).InBounds (clVarCount p m T) (m + t * clStride p m T)
      (clStride p m T) 0 j := by
  have h := cl_row_lt_N ht ho
  dsimp only [RelExpr.InBounds, VarBase.idx]; clear * - h; omega

private theorem cl_nextJ4_ib {p : Program} {m T t j o : Nat} (ht : t < T)
    (ho : 4 * j + o < clStride p m T) :
    (RelExpr.var .nextJ4 o).InBounds (clVarCount p m T) (m + t * clStride p m T)
      (clStride p m T) 0 j := by
  have h := cl_row_lt_N (t := t + 1) ht ho
  rw [Nat.succ_mul] at h
  dsimp only [RelExpr.InBounds, VarBase.idx]; clear * - h; omega

private theorem cl_row0_ib {p : Program} {m T t j o : Nat} (ht : t ≤ T)
    (ho : o < clStride p m T) :
    (RelExpr.var .row o).InBounds (clVarCount p m T) (m + t * clStride p m T)
      (clStride p m T) 0 j := by
  have h := cl_row_lt_N ht ho
  dsimp only [RelExpr.InBounds, VarBase.idx]; clear * - h; omega

private theorem cl_next0_ib {p : Program} {m T t o : Nat} (ht : t < T)
    (ho : o < clStride p m T) :
    (RelExpr.var .next o).InBounds (clVarCount p m T) (m + t * clStride p m T)
      (clStride p m T) 0 0 := by
  have h := cl_row_lt_N (t := t + 1) ht ho
  rw [Nat.succ_mul] at h
  dsimp only [RelExpr.InBounds, VarBase.idx]; clear * - h; omega

private theorem disjR_inBounds {N rb R i j : Nat} {a b : RelExpr} :
    a.InBounds N rb R i j → b.InBounds N rb R i j → (disjR a b).InBounds N rb R i j :=
  fun ha hb => ⟨ha, hb⟩

private theorem iffR_inBounds {N rb R i j : Nat} {a b : RelExpr} :
    a.InBounds N rb R i j → b.InBounds N rb R i j → (iffR a b).InBounds N rb R i j :=
  fun ha hb => ⟨⟨ha, hb⟩, ⟨hb, ha⟩⟩

private theorem bigDisjR_inBounds {N rb R i j : Nat} {es : List RelExpr}
    (h : ∀ e ∈ es, e.InBounds N rb R i j) : (bigDisjR es).InBounds N rb R i j := by
  induction es with
  | nil => trivial
  | cons e es ih =>
      exact disjR_inBounds (h e List.mem_cons_self)
        (ih fun e' hm => h e' (List.mem_cons_of_mem e hm))

private theorem cl_transDisj_inBounds (p : Program) (m : Nat) {T t : Nat} (ht : t < T)
    (pred : Nat × Nat → Bool) :
    (clTransDisj p pred).InBounds (clVarCount p m T) (m + t * clStride p m T) (clStride p m T) 0 0 := by
  refine bigDisjR_inBounds fun e he => ?_
  simp only [List.mem_flatMap, List.mem_range, List.mem_filterMap, List.mem_cons,
    List.not_mem_nil, or_false] at he
  rcases he with ⟨q, hq, s, hs, he⟩
  split at he
  · cases he
    have hs_lt : s < 3 := by rcases hs with rfl | rfl | rfl <;> omega
    exact ⟨cl_row0_ib (Nat.le_of_lt ht) (by simp only [clStride, clW]; omega),
      cl_row0_ib (Nat.le_of_lt ht) (by simp only [clStride, clW]; omega)⟩
  · cases he

/-- Every `RelExpr` in `clInitStateExprs p` is in bounds for `clVarCount p m T`. -/
theorem cl_initState_inBounds (p : Program) (m T : Nat) :
    ∀ e ∈ clInitStateExprs p, e.InBounds (clVarCount p m T) m (clStride p m T) 0 0 := by
  intro e he
  simp only [clInitStateExprs, List.mem_map, List.mem_range] at he
  rcases he with ⟨q, hq, rfl⟩
  have hlt := cl_row0_ib (p := p) (m := m) (T := T) (t := 0) (j := 0) (o := q)
    (Nat.zero_le T) (by simp only [clStride, clW]; omega)
  simp only [Nat.zero_mul, Nat.add_zero] at hlt
  split <;> exact hlt

/-- Both initial head-position expressions are in bounds whenever `j < clW m T`. -/
theorem cl_initHead_inBounds (p : Program) {m T j : Nat} (hj : j < clW m T) :
    (clInitHeadFalseExpr p).InBounds (clVarCount p m T) m (clStride p m T) 0 j ∧
    (clInitHeadTrueExpr p).InBounds (clVarCount p m T) m (clStride p m T) 0 j := by
  have hlt := cl_rowJ4_ib (p := p) (m := m) (T := T) (t := 0) (j := j) (o := clQ p + 9)
    (Nat.zero_le T) (by simp only [clStride]; omega)
  simp only [Nat.zero_mul, Nat.add_zero] at hlt
  exact ⟨hlt, hlt⟩

/-- Every `clInitSymNoneExprs p` expression is in bounds whenever `j < clW m T`. -/
theorem cl_initSymNone_inBounds (p : Program) {m T j : Nat} (hj : j < clW m T) :
    ∀ e ∈ clInitSymNoneExprs p, e.InBounds (clVarCount p m T) m (clStride p m T) 0 j := by
  intro e he
  have hob : ∀ o ≤ 12, (RelExpr.var .rowJ4 (clQ p + o)).InBounds
      (clVarCount p m T) m (clStride p m T) 0 j := fun o ho => by
    have h := cl_rowJ4_ib (p := p) (m := m) (T := T) (t := 0) (j := j) (o := clQ p + o)
      (Nat.zero_le T) (by simp only [clStride]; omega)
    simpa only [Nat.zero_mul, Nat.add_zero] using h
  simp only [clInitSymNoneExprs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl <;> exact hob _ (by omega)

/-- Every `clInitSymVarExprs p` expression is in bounds for input index `i < m`. -/
theorem cl_initSymVar_inBounds (p : Program) {m T i : Nat} (hi : i < m) :
    ∀ e ∈ clInitSymVarExprs p, e.InBounds (clVarCount p m T) m (clStride p m T) i (T + i) := by
  intro e he
  have hW : T + i < clW m T := by simp only [clW]; omega
  have hob : ∀ o ≤ 12, (RelExpr.var .rowJ4 (clQ p + o)).InBounds
      (clVarCount p m T) m (clStride p m T) i (T + i) := fun o ho => by
    have h := cl_rowJ4_ib (p := p) (m := m) (T := T) (t := 0) (j := T + i) (o := clQ p + o)
      (Nat.zero_le T) (by simp only [clStride]; omega)
    simpa only [RelExpr.InBounds, VarBase.idx, Nat.zero_mul, Nat.add_zero] using h
  have hiN : (RelExpr.var .zeroJ 0).InBounds (clVarCount p m T) m (clStride p m T) i (T + i) := by
    have := cl_stride_ge_17 p m T; dsimp only [RelExpr.InBounds, VarBase.idx, clVarCount]; omega
  simp only [clInitSymVarExprs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · exact hob _ (by omega)
  · exact iffR_inBounds (hob _ (by omega)) hiN
  · exact iffR_inBounds (hob _ (by omega)) hiN

/-- Every state-transition `RelExpr` in `clStepTransExprs p` is in bounds for `t < T`. -/
theorem cl_stepTrans_inBounds (p : Program) {m T t : Nat} (ht : t < T) :
    ∀ e ∈ clStepTransExprs p,
      e.InBounds (clVarCount p m T) (m + t * clStride p m T) (clStride p m T) 0 0 := by
  intro e he
  simp only [clStepTransExprs, List.mem_append, List.mem_map, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨q', hq', rfl⟩ | he
  · exact iffR_inBounds (cl_next0_ib ht (by simp only [clStride, clW]; omega))
      (cl_transDisj_inBounds p m ht _)
  · rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact iffR_inBounds (cl_row0_ib (Nat.le_of_lt ht) (by simp only [clStride, clW]; omega))
        (cl_transDisj_inBounds p m ht _)

/-- The row-step head transition expressions (`zero`, `mid`, `last`) are in bounds
for `t < T` and `k < 2 * T + m`. -/
theorem cl_headStep_inBounds (p : Program) {m T t k : Nat} (ht : t < T) (hk : k < 2 * T + m) :
    (clHeadZeroExpr p).InBounds (clVarCount p m T) (m + t * clStride p m T) (clStride p m T) 0 0 ∧
    (clHeadMidExpr p).InBounds (clVarCount p m T) (m + t * clStride p m T) (clStride p m T) 0 k ∧
    (clHeadLastExpr p).InBounds (clVarCount p m T) (m + t * clStride p m T) (clStride p m T) 0 (2 * T + m) := by
  have hkW : k < clW m T := by simp only [clW]; omega
  have hLW : 2 * T + m < clW m T := by simp only [clW]; omega
  have r0 : ∀ {j o : Nat}, o < clStride p m T →
      (RelExpr.var .row o).InBounds (clVarCount p m T) (m + t * clStride p m T) (clStride p m T) 0 j :=
    fun ho => cl_row0_ib (Nat.le_of_lt ht) ho
  have rj : ∀ {j o : Nat}, 4 * j + o < clStride p m T →
      (RelExpr.var .rowJ4 o).InBounds (clVarCount p m T) (m + t * clStride p m T) (clStride p m T) 0 j :=
    fun ho => cl_rowJ4_ib (Nat.le_of_lt ht) ho
  have nj : ∀ {j o : Nat}, 4 * j + o < clStride p m T →
      (RelExpr.var .nextJ4 o).InBounds (clVarCount p m T) (m + t * clStride p m T) (clStride p m T) 0 j :=
    fun ho => cl_nextJ4_ib ht ho
  have hs : ∀ j o, 4 * j + o < 4 * clW m T + 9 → 4 * j + (clQ p + o) < clStride p m T :=
    fun _ _ _ => by simp only [clStride]; omega
  have hq : ∀ c < clQ p + 9, c < clStride p m T := fun _ _ => by simp only [clStride, clW]; omega
  refine ⟨iffR_inBounds (nj (hs 0 9 (by simp only [clW]; omega)))
      (disjR_inBounds ⟨rj (hs 0 9 (by simp only [clW]; omega)), r0 (hq _ (by omega))⟩
        ⟨rj (hs 0 13 (by simp only [clW]; omega)), r0 (hq _ (by omega))⟩),
    iffR_inBounds (nj (hs k 13 (by simp only [clW]; omega)))
      (disjR_inBounds ⟨rj (hs k 13 (by simp only [clW]; omega)), r0 (hq _ (by omega))⟩
        (disjR_inBounds ⟨rj (hs k 17 (by simp only [clW]; omega)), r0 (hq _ (by omega))⟩
          ⟨rj (hs k 9 (by simp only [clW]; omega)), r0 (hq _ (by omega))⟩)),
    iffR_inBounds (nj (hs (2 * T + m) 13 (by simp only [clW]; omega)))
      (disjR_inBounds ⟨rj (hs (2 * T + m) 13 (by simp only [clW]; omega)), r0 (hq _ (by omega))⟩
        ⟨rj (hs (2 * T + m) 9 (by simp only [clW]; omega)), r0 (hq _ (by omega))⟩)⟩

/-- Every `clSymCellExprs p` expression is in bounds for `t < T` and `j < clW m T`. -/
theorem cl_symCell_inBounds (p : Program) {m T t j : Nat} (ht : t < T) (hj : j < clW m T) :
    ∀ e ∈ clSymCellExprs p,
      e.InBounds (clVarCount p m T) (m + t * clStride p m T) (clStride p m T) 0 j := by
  intro e he
  simp only [clSymCellExprs, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨s, hs, rfl⟩
  have hs2 : s ≤ 2 := by rcases hs with rfl | rfl | rfl <;> omega
  have r0 : ∀ {o : Nat}, o < clStride p m T →
      (RelExpr.var .row o).InBounds (clVarCount p m T) (m + t * clStride p m T) (clStride p m T) 0 j :=
    fun ho => cl_row0_ib (Nat.le_of_lt ht) ho
  have rj : ∀ {o : Nat}, 4 * j + o < clStride p m T →
      (RelExpr.var .rowJ4 o).InBounds (clVarCount p m T) (m + t * clStride p m T) (clStride p m T) 0 j :=
    fun ho => cl_rowJ4_ib (Nat.le_of_lt ht) ho
  have nj : ∀ {o : Nat}, 4 * j + o < clStride p m T →
      (RelExpr.var .nextJ4 o).InBounds (clVarCount p m T) (m + t * clStride p m T) (clStride p m T) 0 j :=
    fun ho => cl_nextJ4_ib ht ho
  exact iffR_inBounds (nj (by simp only [clStride]; omega)) (disjR_inBounds
    ⟨rj (by simp only [clStride]; omega), r0 (by simp only [clStride, clW]; omega)⟩
    ⟨rj (by simp only [clStride]; omega), disjR_inBounds (rj (by simp only [clStride]; omega))
      (disjR_inBounds (r0 (by simp only [clStride, clW]; omega))
        (disjR_inBounds (r0 (by simp only [clStride, clW]; omega))
          (r0 (by simp only [clStride, clW]; omega))))⟩)

/-- The accepting-state expression `clAcceptExpr p` is in bounds at row `T`. -/
theorem cl_accept_inBounds (p : Program) (m T : Nat) :
    (clAcceptExpr p).InBounds (clVarCount p m T) (m + T * clStride p m T) (clStride p m T) 0 0 := by
  refine ⟨cl_row0_ib (Nat.le_refl T) (by simp only [clStride, clW]; omega),
    bigDisjR_inBounds fun e he => ?_⟩
  simp only [List.mem_map, List.mem_filter, List.mem_range] at he
  rcases he with ⟨q, ⟨hq, _⟩, rfl⟩
  exact cl_row0_ib (Nat.le_refl T) (by simp only [clStride, clW]; omega)

private theorem eq_len8 {regs : List Word} (h8 : regs.length = 8) :
    ∀ r, r = regs → r.length = 8 := fun _ hr => hr ▸ h8

private theorem eq_rep {regs : List Word} {k K : Nat}
    (hk : regs.getD k [] = List.replicate K true) :
    ∀ r, r = regs → r.getD k [] = List.replicate K true := fun _ hr => hr ▸ hk

private theorem nopEmit_8 {F OutMax : Nat} {r' : List Word} :
    EmitAppends (passJump (0 : Fin 1)) (80 * (F + OutMax + 10) ^ 2) F OutMax
      (fun _ => List.replicate 0 true) (fun z => z = r') :=
  emitAppends_mono (emitAppends_nop F OutMax _)
    (Nat.mul_pos (by decide) (Nat.pow_pos (by omega)))

private theorem notEmit_8 {k : Nat} (hk : k < 8) {F OutMax : Nat} {r' : List Word}
    (hr8 : r'.length = 8) {c : Nat} (hc : (r'.getD k []).countP not = c) :
    EmitAppends (emitNot8 k) (20 * (F + OutMax + 10) ^ 2) F OutMax
      (fun _ => List.replicate c true) (fun z => z = r') := by
  intro p b ex r'' o M hr'' hF hOut h; cases hr''
  obtain ⟨t', M', ht', ex'⟩ := emitNot8_exec_S hk F OutMax (Inv := fun z => z = r')
    (fun _ hz => hz ▸ hr8) p b ex r' o M rfl hF (by dsimp only; rw [hc]; exact hOut) h
  dsimp only at ex'; rw [hc] at ex'; exact ⟨t', M', ht', ex'⟩

private theorem lenEmit_8 {k : Nat} (hk : k < 8) {F OutMax : Nat} {r' : List Word}
    (hr8 : r'.length = 8) {K : Nat} (hkl : (r'.getD k []).length = K) :
    EmitAppends (emitLen8 k) (20 * (F + OutMax + 10) ^ 2) F OutMax
      (fun _ => List.replicate K true) (fun z => z = r') := by
  intro p b ex r'' o M hr'' hF hOut h; cases hr''
  obtain ⟨t', M', ht', ex'⟩ := emitLen8_exec_S hk F OutMax (Inv := fun z => z = r')
    (eq_len8 hr8) p b ex r' o M rfl hF (by dsimp only; rw [hkl]; exact hOut) h
  dsimp only at ex'; rw [hkl] at ex'; exact ⟨t', M', ht', ex'⟩

private theorem nopEmit_8_K {regs : List Word} {F OutMax : Nat} {k K : Nat}
    (r' : List Word) (c : Nat) (_ : r'.length = 8)
    (_ : ∀ j, j ≠ k → r'.getD j [] = regs.getD j [])
    (_ : (r'.getD k []).length = K) (_ : (r'.getD k []).countP not = c) (_ : c < K) :
    EmitAppends (passJump (0 : Fin 1)) (80 * (F + OutMax + 10) ^ 2) F OutMax
      (fun _ => List.replicate 0 true) (fun z => z = r') := nopEmit_8

private theorem notEmit_8_K {regs : List Word} {F OutMax : Nat} (k : Nat) (hk : k < 8) {K : Nat}
    (r' : List Word) (c : Nat) (hr8 : r'.length = 8)
    (_ : ∀ j, j ≠ k → r'.getD j [] = regs.getD j [])
    (_ : (r'.getD k []).length = K) (hnot : (r'.getD k []).countP not = c) (_ : c < K) :
    EmitAppends (emitNot8 k) (80 * (F + OutMax + 10) ^ 2) F OutMax
      (fun _ => List.replicate c true) (fun z => z = r') :=
  emitAppends_mono (notEmit_8 hk hr8 hnot)
    (Nat.mul_le_mul_right ((F + OutMax + 10) ^ 2) (by decide : 20 ≤ 80))

/-- Syntactic step bound for one cell term inside `emitCurSymBlock`. -/
def clCurSymCellCost (p : Program) (S : Nat) : Nat :=
  (400 + 6 * (clQ p + 15)) * S ^ 3

private theorem emitDisjCellStreamBlock_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (pTarget : Program) (s m T rb R F OutMax : Nat) (hs : s ≤ 2)
    (hrb_lt : rb + clStride pTarget m T ≤ clVarCount pTarget m T)
    (emitRB : Block 1) (hRB_pos : 0 < emitRB.len)
    (h : Installed (emitDisjCellStreamBlock emitRB pTarget s) p base exits)
    (regs : List Word) (h8 : regs.length = 8)
    (h6 : regs.getD 6 [] = List.replicate (clW m T) true)
    (h7 : regs.getD 7 [] = List.replicate R true)
    (hF : fieldsCost regs ≤ F) (preOut : Word) (M : Nat)
    (hRB : ∀ r', r'.length = 8 → (∀ j, j ≠ 6 → r'.getD j [] = regs.getD j []) →
      EmitAppends emitRB (80 * (F + OutMax + 10) ^ 3) F OutMax
        (fun _ => List.replicate rb true) (fun z => z = r'))
    (hOut : preOut.length + (disjStream ((List.range (clW m T)).map fun j =>
      Formula.conj (mkVar (N := clVarCount pTarget m T) (rb + clQ pTarget + 9 + 4 * j))
        (mkVar (rb + clQ pTarget + 10 + 4 * j + s)))).length ≤ OutMax) :
    let S := F + OutMax + 10
    ∃ t M', t ≤ (clW m T + 1) * (4 * F + clCurSymCellCost pTarget S + 24) + 5 * F + 6 ∧
      Executes (step p) (base, [], none, encodeFields (regs ++ [preOut]) ++ blanks M) t
        (exits 0, [], none, encodeFields (regs ++ [preOut ++ disjStream ((List.range (clW m T)).map
          fun j => Formula.conj
            (mkVar (N := clVarCount pTarget m T) (rb + clQ pTarget + 9 + 4 * j))
            (mkVar (rb + clQ pTarget + 10 + 4 * j + s)))]) ++ blanks M') := by
  dsimp only; let S := F + OutMax + 10; let W := clW m T; let N := clVarCount pTarget m T
  let e1 : RelExpr := .var .rowJ4 (clQ pTarget + 9)
  let e2 : RelExpr := .var .rowJ4 (clQ pTarget + 10 + s)
  let cellFn : Nat → Word := fun j =>
    [false, true, true, false, false, true, true, false] ++
      relExprBody rb R 0 j e1 ++ relExprBody rb R 0 j e2 ++ [false, true]
  have hstream_eq : (List.range W).flatMap cellFn = disjStream ((List.range W).map fun j =>
      Formula.conj (mkVar (N := N) (rb + clQ pTarget + 9 + 4 * j))
        (mkVar (rb + clQ pTarget + 10 + 4 * j + s))) := by
    simp only [disjStream, List.flatMap_map]; refine List.flatMap_congr fun j hj => ?_
    have hjW : j < W := List.mem_range.mp hj
    have hb1 : e1.InBounds N rb R 0 j := by
      dsimp only [e1, RelExpr.InBounds, VarBase.idx]
      have : 4 * j + (clQ pTarget + 9) < clStride pTarget m T := by simp only [clStride, W]; omega
      omega
    have hb2 : e2.InBounds N rb R 0 j := by
      dsimp only [e2, RelExpr.InBounds, VarBase.idx]
      have : 4 * j + (clQ pTarget + 10 + s) < clStride pTarget m T := by simp only [clStride, W]; omega
      omega
    have he1 : mkVar (rb + clQ pTarget + 9 + 4 * j) = e1.toFormula N rb R 0 j := by
      dsimp only [e1, RelExpr.toFormula, VarBase.idx]; congr 1; omega
    have he2 : mkVar (rb + clQ pTarget + 10 + 4 * j + s) = e2.toFormula N rb R 0 j := by
      dsimp only [e2, RelExpr.toFormula, VarBase.idx]; congr 1; omega
    rw [he1, he2, SATCertificate.encodeBody, encodeBody_toFormula_of_inBounds hb1,
      encodeBody_toFormula_of_inBounds hb2]
    simp only [cellFn, List.cons_append, List.nil_append, List.append_assoc]
  rw [← hstream_eq] at hOut ⊢
  have h6rep : regs[6]'(by omega) = List.replicate W true := by
    simpa only [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show 6 < regs.length by omega), Option.getD_some] using h6
  unfold emitDisjCellStreamBlock at h
  refine forResetEmit_exec 6 W F OutMax (clCurSymCellCost pTarget S) (by decide)
    (Nat.add_pos_left (appendOut8_len_pos _) _) h regs h8 (by simpa only [h8] using h6rep)
    cellFn preOut M hF hOut fun r' curOut Mb b_sub ex_sub hkr i hr8 hother _ hnot _ hFr hOutr hi_b => ?_
  have h7' : r'.getD 7 [] = List.replicate R true := by rw [hother 7 (by decide), h7]
  have hnot_i : (r'.getD 6 []).countP not = i := by
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkr, Option.getD_some] using hnot
  have hV := bEmitOf_ok (eq_len8 hr8) (eq_rep h7') hRB_pos (passJump_len_pos 0) (emitNot8_len_pos 6)
    (hRB r' hr8 hother) nopEmit_8
    (emitAppends_mono (notEmit_8 (by decide) hr8 hnot_i)
      (Nat.mul_le_mul_right ((F + OutMax + 10) ^ 2) (by decide : 20 ≤ 80)))
  have h1234 := emitAppends_seq (appendOut8_len_pos _)
    (Nat.add_pos_left (emitRelExprBlock_len_pos (fun b => (hV b).1) e1) _)
    (appendOut8_exec_S [false, true, true, false, false, true, true, false] F OutMax (eq_len8 hr8))
    (emitAppends_seq (emitRelExprBlock_len_pos (fun b => (hV b).1) e1)
      (Nat.add_pos_left (emitRelExprBlock_len_pos (fun b => (hV b).1) e2) _)
      (emitRelExprBlock_exec (eq_len8 hr8) hV e1)
      (emitAppends_seq (emitRelExprBlock_len_pos (fun b => (hV b).1) e2) (appendOut8_len_pos _)
        (emitRelExprBlock_exec (eq_len8 hr8) hV e2) (appendOut8_exec_S [false, true] F OutMax (eq_len8 hr8))))
  have h10 : 10 ≤ S := by dsimp [S]; omega
  have hS1 : S ≤ S ^ 3 := Nat.le_trans (s_le_sq h10) (s_sq_le_cube h10)
  have h340 : 340 * S ^ 2 ≤ 34 * S ^ 3 := h340_s_sq_le_cube h10
  have hmul_q : ∀ c : Nat, c * S ≤ c * S ^ 3 := fun c => Nat.mul_le_mul_left c hS1
  have hsum_bnd : (3 * ([false, true, true, false, false, true, true, false] : Word).length + 4) * S +
      (emitRelExprCost (80 * S ^ 3 + 340 * S ^ 2) S e1 +
        (emitRelExprCost (80 * S ^ 3 + 340 * S ^ 2) S e2 + (3 * ([false, true] : Word).length + 4) * S)) ≤
      clCurSymCellCost pTarget S := by
    simp only [e1, e2, emitRelExprCost, clCurSymCellCost, List.length_cons, List.length_nil]
    have hq1 := hmul_q (3 * (clQ pTarget + 9 + 1) + 4)
    have hq2 := hmul_q (3 * (clQ pTarget + 10 + s + 1) + 4)
    have h13 := hmul_q 13; have h28 := hmul_q 28; have h10s := hmul_q 10
    have hmul_tot : (3 * (clQ pTarget + 9 + 1) + 4) * S +
        (3 * (clQ pTarget + 10 + s + 1) + 4) * S ≤ 6 * (clQ pTarget + 15) * S ^ 3 := by
      rw [← Nat.add_mul]; exact Nat.le_trans (Nat.mul_le_mul_right S (by clear * - hs; omega)) (hmul_q _)
    rw [Nat.add_mul 400 (6 * (clQ pTarget + 15))]; clear * - hS1 h340 h13 h28 h10s hmul_tot hs; omega
  rw [show (fun _ : List Word => [false, true, true, false, false, true, true, false] ++
      (relExprBody rb R 0 i e1 ++ (relExprBody rb R 0 i e2 ++ [false, true]))) = fun _ => cellFn i by
    funext _; simp only [cellFn, List.append_assoc]] at h1234
  exact emitAppends_mono h1234 hsum_bnd p b_sub ex_sub r' curOut Mb rfl hFr hOutr hi_b

/-- Uniform `S^4`-polynomial constant for `emitCurSymBlock`. -/
def clCurSymCost (p : Program) : Nat :=
  2500 + 35 * clQ p

private theorem clCurSymCost_bnd (q S : Nat) (h10 : 10 ≤ S) :
    40 * S + ((140 + 3 * q) * S ^ 3 + (40 * S + ((1010 + 14 * q) * S ^ 4 +
      (40 * S + ((1010 + 14 * q) * S ^ 4 + (40 * S + (140 + 3 * q) * S ^ 3)))))) ≤
    (2500 + 35 * q) * S ^ 4 := by
  have hS1 : S ≤ S ^ 3 := Nat.le_trans (s_le_sq h10) (s_sq_le_cube h10)
  have hS3 : S ^ 3 ≤ S ^ 4 := s_cube_le_four h10
  have h40 := Nat.add_le_add_right (Nat.mul_le_mul_left 40 (Nat.le_trans hS1 hS3)) ((140 + 3 * q) * S ^ 3)
  have hV4 : (140 + 3 * q) * S ^ 3 ≤ 140 * S ^ 4 + 3 * q * S ^ 4 :=
    Nat.le_trans (Nat.mul_le_mul_left (140 + 3 * q) hS3) (by rw [Nat.add_mul])
  have hD4 : (1010 + 14 * q) * S ^ 4 = 1010 * S ^ 4 + 14 * q * S ^ 4 := Nat.add_mul 1010 _ _
  have hq_sum := Nat.mul_le_mul_right (S ^ 4)
    (Nat.mul_le_mul_right q (by decide : 3 + (14 + (14 + 3)) ≤ 35))
  simp only [Nat.add_mul] at hq_sum; rw [Nat.add_mul 2500, hD4]; clear * - h40 hV4 hq_sum; omega

private theorem emitCurSymBlock_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (pTarget : Program) (s m T rb R F OutMax : Nat) (hs : s ≤ 2)
    (hrb_lt : rb + clStride pTarget m T ≤ clVarCount pTarget m T)
    (emitRB : Block 1) (hRB_pos : 0 < emitRB.len)
    (h : Installed (emitCurSymBlock emitRB pTarget s) p base exits)
    (regs : List Word) (h8 : regs.length = 8)
    (h6 : regs.getD 6 [] = List.replicate (clW m T) true)
    (h7 : regs.getD 7 [] = List.replicate R true)
    (hF : fieldsCost regs ≤ F) (preOut : Word) (M : Nat)
    (hRB : ∀ r', r'.length = 8 → (∀ j, j ≠ 6 → r'.getD j [] = regs.getD j []) →
      EmitAppends emitRB (80 * (F + OutMax + 10) ^ 3) F OutMax
        (fun _ => List.replicate rb true) (fun z => z = r'))
    (hOut : preOut.length + (conjStream [clCurSymConstraint pTarget m T rb s]).length ≤ OutMax) :
    let S := F + OutMax + 10
    ∃ t M', t ≤ clCurSymCost pTarget * S ^ 4 ∧
      Executes (step p) (base, [], none, encodeFields (regs ++ [preOut]) ++ blanks M) t
        (exits 0, [], none, encodeFields (regs ++ [preOut ++
          conjStream [clCurSymConstraint pTarget m T rb s]]) ++ blanks M') := by
  dsimp only; let S := F + OutMax + 10; let N := clVarCount pTarget m T; let W := clW m T
  let ds : List (Formula N) := (List.range W).map fun j =>
    Formula.conj (mkVar (rb + clQ pTarget + 9 + 4 * j)) (mkVar (rb + clQ pTarget + 10 + 4 * j + s))
  let c1 : Word := [true, false, true, false, false, true, true, false, false, true, false, true]
  let ea : Word := relExprBody rb R 0 0 (.var .row (clQ pTarget + s))
  let c2 : Word := [false, true]; let dsW : Word := disjStream ds
  let c3 : Word := [false, false, false, true, true, false, false, true, false, true]
  let c4 : Word := [false, false, false, true]
  have ha_ib : (RelExpr.var .row (clQ pTarget + s)).InBounds N rb R 0 0 := by
    dsimp only [RelExpr.InBounds, VarBase.idx, clStride, clW] at *; omega
  have hcur_eq : c1 ++ ea ++ c2 ++ dsW ++ c3 ++ dsW ++ c4 ++ ea =
      conjStream [clCurSymConstraint pTarget m T rb s] := by
    have hA : SATCertificate.encodeBody (mkVar (rb + clQ pTarget + s) : Formula N) = ea := by
      have : (mkVar (rb + clQ pTarget + s) : Formula N) =
          (RelExpr.var .row (clQ pTarget + s)).toFormula N rb R 0 0 := by
        dsimp only [RelExpr.toFormula, VarBase.idx]; congr 1; omega
      rw [this, encodeBody_toFormula_of_inBounds ha_ib]
    simp only [conjStream, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      clCurSymConstraint, iffF, disjF, SATCertificate.encodeBody, encodeBody_bigDisj, hA,
      c1, c2, c3, c4, dsW, ds, W, List.cons_append, List.nil_append, List.append_assoc]
  rw [← hcur_eq] at hOut ⊢
  have hW_le := reg_rep_le_F (by decide : 6 < 8) h8 h6 hF
  have h10 : 10 ≤ S := by dsimp [S]; omega
  have hFS : F ≤ S := by dsimp [S]; omega
  have hS1 := Nat.le_trans (s_le_sq h10) (s_sq_le_cube h10); have hS3 := s_cube_le_four h10
  have hConst : ∀ cs : Word, cs.length ≤ 12 →
      EmitAppends (appendOut8 cs) (40 * S) F OutMax (fun _ => cs) (fun z => z = regs) := fun cs hcs =>
    emitAppends_mono (appendOut8_exec_S cs F OutMax (eq_len8 h8)) (Nat.mul_le_mul_right S (by omega))
  have hV := bEmitOf_ok (eq_len8 h8) (eq_rep h7) hRB_pos (passJump_len_pos 0) (passJump_len_pos 0)
    (hRB regs h8 (fun _ _ => rfl)) nopEmit_8 nopEmit_8
  have hq_mul := Nat.le_trans (Nat.mul_le_mul_right S (by clear * - hs; omega :
    3 * (clQ pTarget + s + 1) + 4 ≤ 3 * clQ pTarget + 13)) (Nat.mul_le_mul_left _ hS1)
  have h13 := Nat.mul_le_mul_left 13 hS1; have h340 := h340_s_sq_le_cube h10
  have hVar : EmitAppends (emitRelExprBlock (bEmitOf emitRB (passJump 0) (passJump 0))
      (.var .row (clQ pTarget + s))) ((140 + 3 * clQ pTarget) * S ^ 3) F OutMax
      (fun _ => ea) (fun z => z = regs) := by
    refine emitAppends_mono (emitRelExprBlock_exec (eq_len8 h8) hV (.var .row (clQ pTarget + s))) ?_
    dsimp only [emitRelExprCost, S] at hq_mul h13 h340 ⊢
    rw [Nat.add_mul (3 * clQ pTarget) 13] at hq_mul; rw [Nat.add_mul 140 (3 * clQ pTarget)]
    clear * - h13 h340 hq_mul; omega
  have hDisj : EmitAppends (emitDisjCellStreamBlock emitRB pTarget s)
      ((1010 + 14 * clQ pTarget) * S ^ 4) F OutMax (fun _ => dsW) (fun z => z = regs) := by
    intro p' b' ex' r'' cur Mb hr'' hFr'' hOutd hid; cases hr''
    obtain ⟨t, M', ht, ex⟩ := emitDisjCellStreamBlock_exec pTarget s m T rb R F OutMax hs
      hrb_lt emitRB hRB_pos hid regs h8 h6 h7 hFr'' cur Mb hRB hOutd
    have hcell : clCurSymCellCost pTarget S ≤ (490 + 6 * clQ pTarget) * S ^ 3 :=
      Nat.mul_le_mul_right (S ^ 3) (by omega)
    have h4F := Nat.le_trans (by clear * - hFS h10; omega : 4 * F + 24 ≤ 7 * S) (Nat.mul_le_mul_left 7 hS1)
    rw [Nat.add_mul 490] at hcell
    have hmul := Nat.mul_le_mul (by clear * - hW_le hFS h10; omega : W + 1 ≤ 2 * S)
      (by rw [Nat.add_mul 497]; clear * - hcell h4F; omega :
        4 * F + clCurSymCellCost pTarget S + 24 ≤ (497 + 6 * clQ pTarget) * S ^ 3)
    rw [show 2 * S * ((497 + 6 * clQ pTarget) * S ^ 3) = (994 + 12 * clQ pTarget) * S ^ 4 by
      rw [Nat.mul_assoc 2 S, Nat.mul_left_comm S (497 + 6 * clQ pTarget), ← Nat.mul_assoc 2,
        Nat.mul_add 2 497, ← Nat.mul_assoc 2 6, Nat.mul_comm S (S ^ 3)]; rfl] at hmul
    have h5F := Nat.le_trans (by clear * - hFS h10; omega : 5 * F + 6 ≤ 6 * S)
      (Nat.mul_le_mul_left 6 (Nat.le_trans hS1 hS3))
    have hq_le := Nat.mul_le_mul_right (S ^ 4) (Nat.mul_le_mul_right (clQ pTarget) (by decide : 12 ≤ 14))
    refine ⟨t, M', Nat.le_trans ht ?_, ex⟩
    dsimp only [W, S] at hmul h5F hq_le ⊢
    rw [Nat.add_mul 994] at hmul; rw [Nat.add_mul 1010]; clear * - hmul h5F hq_le; omega
  have hps : ∀ b : VarBase, 0 < (bEmitOf emitRB (passJump 0) (passJump 0) b).len
    | .zeroJ => passJump_len_pos 0 | .row => hRB_pos
    | .next | .rowJ4 => Nat.add_pos_left hRB_pos _
    | .nextJ4 => Nat.add_pos_left (Nat.add_pos_left hRB_pos _) _
  have hv_p := emitRelExprBlock_len_pos hps (.var .row (clQ pTarget + s))
  have hAll := emitAppends_seq (appendOut8_len_pos c1) (Nat.add_pos_left hv_p _) (hConst c1 (by decide))
    (emitAppends_seq hv_p (Nat.add_pos_left (appendOut8_len_pos c2) _) hVar
      (emitAppends_seq (appendOut8_len_pos c2) (Nat.add_pos_left (emitDisjCellStreamBlock_len_pos _ _ _) _)
        (hConst c2 (by decide))
        (emitAppends_seq (emitDisjCellStreamBlock_len_pos _ _ _) (Nat.add_pos_left (appendOut8_len_pos c3) _)
          hDisj (emitAppends_seq (appendOut8_len_pos c3)
            (Nat.add_pos_left (emitDisjCellStreamBlock_len_pos _ _ _) _) (hConst c3 (by decide))
            (emitAppends_seq (emitDisjCellStreamBlock_len_pos _ _ _) (Nat.add_pos_left (appendOut8_len_pos c4) _)
              hDisj (emitAppends_seq (appendOut8_len_pos c4) hv_p (hConst c4 (by decide)) hVar))))))
  have hFin := emitAppends_mono hAll (clCurSymCost_bnd (clQ pTarget) S h10)
    p base exits regs preOut M rfl hF (by simpa only [List.append_assoc] using hOut)
    (by unfold emitCurSymBlock at h; exact h)
  simpa only [List.append_assoc, S, clCurSymCost] using hFin

private def _root_.PNP.ClockedGSTRefuter.RelExpr.maxOff : RelExpr → Nat
  | .falsum => 0
  | .neg e => e.maxOff
  | .conj a b => max a.maxOff b.maxOff
  | .var _ o => o

/-- Sum of syntactic `RelExpr.size` across a list of expressions. -/
def relListSize : List RelExpr → Nat
  | [] => 0
  | e :: es => e.size + relListSize es

private theorem maxOff_bigDisjR {Q0 : Nat} {es : List RelExpr}
    (h : ∀ e ∈ es, e.maxOff ≤ Q0) : (bigDisjR es).maxOff ≤ Q0 := by
  induction es with
  | nil => simp [bigDisjR, RelExpr.maxOff]
  | cons e es ih =>
      dsimp only [bigDisjR, List.foldr_cons, disjR, RelExpr.maxOff] at ih ⊢
      exact max_le (h e List.mem_cons_self) (ih fun e' hm => h e' (List.mem_cons_of_mem e hm))

private theorem cl_transDisj_maxOff (p : Program) (pred : Nat × Nat → Bool) :
    (clTransDisj p pred).maxOff ≤ clQ p + 17 := by
  refine maxOff_bigDisjR fun e he => ?_
  simp only [List.mem_flatMap, List.mem_range, List.mem_filterMap, List.mem_cons,
    List.not_mem_nil, or_false] at he
  rcases he with ⟨q, hq, s, hs, he⟩
  split at he
  · cases he; have : s < 3 := by rcases hs with rfl | rfl | rfl <;> omega
    dsimp only [RelExpr.maxOff]; exact max_le (by omega) (by omega)
  · cases he

private theorem cl_initState_maxOff (p : Program) :
    ∀ e ∈ clInitStateExprs p, e.maxOff ≤ clQ p + 17 := by
  intro e he
  simp only [clInitStateExprs, List.mem_map, List.mem_range] at he
  rcases he with ⟨q, hq, rfl⟩
  split <;> dsimp only [RelExpr.maxOff] <;> omega

private theorem cl_stepTrans_maxOff (p : Program) :
    ∀ e ∈ clStepTransExprs p, e.maxOff ≤ clQ p + 17 := by
  intro e he
  simp only [clStepTransExprs, List.mem_append, List.mem_map, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false] at he
  have ht := cl_transDisj_maxOff p
  rcases he with ⟨q', hq', rfl⟩ | he
  · have h1 := ht (fun qo => qo.1 == q')
    dsimp only [RelExpr.maxOff, iffR, disjR]; omega
  · rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := ht (fun qo => qo.2 == 1); dsimp only [RelExpr.maxOff, iffR, disjR]; omega
    · have h1 := ht (fun qo => qo.2 == 2); dsimp only [RelExpr.maxOff, iffR, disjR]; omega
    · have h1 := ht (fun qo => qo.2 != 1 && qo.2 != 2); dsimp only [RelExpr.maxOff, iffR, disjR]; omega
    · have h1 := ht (fun qo => qo.2 == 3); dsimp only [RelExpr.maxOff, iffR, disjR]; omega
    · have h1 := ht (fun qo => qo.2 == 4); dsimp only [RelExpr.maxOff, iffR, disjR]; omega
    · have h1 := ht (fun qo => qo.2 == 5); dsimp only [RelExpr.maxOff, iffR, disjR]; omega

private theorem cl_accept_maxOff (p : Program) : (clAcceptExpr p).maxOff ≤ clQ p + 17 := by
  refine max_le (by dsimp only [RelExpr.maxOff]; omega) (maxOff_bigDisjR fun e he => ?_)
  simp only [List.mem_map, List.mem_filter, List.mem_range] at he
  rcases he with ⟨q, ⟨hq, _⟩, rfl⟩
  dsimp only [RelExpr.maxOff]; omega

private theorem emitRelExprCost_le_cube {StepB C0 Q0 S : Nat} {e : RelExpr}
    (h10 : 10 ≤ S) (hSt : StepB ≤ C0 * S ^ 3) (hQ : e.maxOff ≤ Q0) :
    emitRelExprCost StepB S e ≤ e.size * ((C0 + 3 * Q0 + 30) * S ^ 3) := by
  have hS1 : S ≤ S ^ 3 := Nat.le_trans (s_le_sq h10) (s_sq_le_cube h10)
  have h10s : 10 * S ≤ (C0 + 3 * Q0 + 30) * S ^ 3 := by
    rw [Nat.add_mul (C0 + 3 * Q0) 30]; have := Nat.mul_le_mul_left 10 hS1; omega
  induction e with
  | falsum =>
      dsimp only [emitRelExprCost, RelExpr.size]; rw [Nat.one_mul, Nat.add_mul]
      have : 10 * S ≤ 30 * S ^ 3 :=
        Nat.le_trans (Nat.mul_le_mul_left 10 hS1) (Nat.mul_le_mul_right _ (by decide))
      omega
  | neg e ih =>
      have h1 := ih hQ
      dsimp only [emitRelExprCost, RelExpr.size]; rw [Nat.add_mul 1, Nat.one_mul]; omega
  | conj a b iha ihb =>
      dsimp only [RelExpr.maxOff] at hQ
      have ha := iha (le_trans (Nat.le_max_left _ _) hQ)
      have hb := ihb (le_trans (Nat.le_max_right _ _) hQ)
      dsimp only [emitRelExprCost, RelExpr.size]; rw [Nat.add_mul (1 + a.size), Nat.add_mul 1, Nat.one_mul]
      omega
  | var b o =>
      dsimp only [RelExpr.maxOff] at hQ
      dsimp only [emitRelExprCost, RelExpr.size]; rw [Nat.one_mul]
      have hlin : (13 + (3 * (o + 1) + 4)) * S ≤ (3 * Q0 + 30) * S ^ 3 :=
        Nat.le_trans (Nat.mul_le_mul_right S (by omega)) (Nat.mul_le_mul_left _ hS1)
      rw [Nat.add_mul 13] at hlin
      rw [Nat.add_assoc C0, Nat.add_mul C0 (3 * Q0 + 30)]
      clear * - hSt hlin; omega

private theorem emitRelListCost_le_cube {StepB C0 Q0 S : Nat} {es : List RelExpr}
    (h10 : 10 ≤ S) (hSt : StepB ≤ C0 * S ^ 3) (hQ : ∀ e ∈ es, e.maxOff ≤ Q0) (hne : es ≠ []) :
    emitRelListCost StepB S es ≤ (relListSize es + es.length) * ((C0 + 3 * Q0 + 30) * S ^ 3) := by
  have hS1 : S ≤ S ^ 3 := Nat.le_trans (s_le_sq h10) (s_sq_le_cube h10)
  have h10s : 10 * S ≤ (C0 + 3 * Q0 + 30) * S ^ 3 := by
    rw [Nat.add_mul (C0 + 3 * Q0) 30]; have := Nat.mul_le_mul_left 10 hS1; omega
  induction es with
  | nil => contradiction
  | cons e es ih =>
      have h1 := emitRelExprCost_le_cube h10 hSt (hQ e List.mem_cons_self)
      dsimp only [emitRelListCost, relListSize, List.length_cons]
      have heq : e.size + relListSize es + (es.length + 1) =
          e.size + 1 + (relListSize es + es.length) := by omega
      rw [heq, Nat.add_mul (e.size + 1), Nat.add_mul e.size 1, Nat.one_mul]
      cases es with
      | nil =>
          dsimp only [emitRelListCost, relListSize, List.length_nil]
          have h11s : 10 * S + 1 ≤ (C0 + 3 * Q0 + 30) * S ^ 3 := by
            rw [Nat.add_mul (C0 + 3 * Q0) 30]; have := Nat.mul_le_mul_left 11 hS1; omega
          clear * - h1 h11s; omega
      | cons e' es' =>
          have h2 := ih (fun e'' hm => hQ e'' (List.mem_cons_of_mem e hm)) (List.cons_ne_nil e' es')
          dsimp only [relListSize, List.length_cons] at h2 ⊢
          clear * - h1 h2 h10s; omega

private theorem singleRel_exec {e : RelExpr} {emitRB emitI emitJ : Block 1}
    {F OutMax N rb R i j : Nat} {Inv : List Word → Prop} (hInvLen : ∀ r, Inv r → r.length = 8)
    (hV : VarEmitterOk (bEmitOf emitRB emitI emitJ)
      (80 * (F + OutMax + 10) ^ 3 + 340 * (F + OutMax + 10) ^ 2) F OutMax rb R i j Inv)
    (hbnd : e.InBounds N rb R i j) :
    EmitAppends ((appendOut8 [true, false]).seq (emitRelExprBlock (bEmitOf emitRB emitI emitJ) e))
      (10 * (F + OutMax + 10) +
        emitRelExprCost (80 * (F + OutMax + 10) ^ 3 + 340 * (F + OutMax + 10) ^ 2)
          (F + OutMax + 10) e)
      F OutMax (fun _ => conjStream [e.toFormula N rb R i j]) Inv := by
  have he := emitAppends_seq (appendOut8_len_pos _)
    (emitRelExprBlock_len_pos (fun b => (hV b).1) e)
    (appendOut8_exec_S [true, false] F OutMax hInvLen)
    (emitRelExprBlock_exec hInvLen hV e)
  have hmono : EmitAppends ((appendOut8 [true, false]).seq (emitRelExprBlock (bEmitOf emitRB emitI emitJ) e))
      (10 * (F + OutMax + 10) +
        emitRelExprCost (80 * (F + OutMax + 10) ^ 3 + 340 * (F + OutMax + 10) ^ 2)
          (F + OutMax + 10) e)
      F OutMax (fun _ => [true, false] ++ relExprBody rb R i j e) Inv :=
    emitAppends_mono he (by simp only [List.length_cons, List.length_nil]; omega)
  have hstr : (fun _ : List Word => [true, false] ++ relExprBody rb R i j e) =
      (fun _ => conjStream [e.toFormula N rb R i j]) := by
    funext _
    simp only [conjStream, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      encodeBody_toFormula_of_inBounds hbnd]
  simpa only [hstr] using hmono

private theorem forResetBound_le_pow {K F S bodyStep C deg : Nat} (hdeg : 3 ≤ deg)
    (h10 : 10 ≤ S) (hFS : F ≤ S) (hKF : K ≤ F) (hb : bodyStep ≤ C * S ^ deg) :
    (K + 1) * (4 * F + bodyStep + 24) + 5 * F + 6 ≤ (2 * C + 30) * S ^ (deg + 1) := by
  have hSd : S ≤ S ^ deg := Nat.le_self_pow (by omega) S
  have hSd1 : S ^ deg ≤ S ^ (deg + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ deg)
  have h4F : 4 * F + 24 ≤ 7 * S ^ deg := Nat.le_trans (by omega) (Nat.mul_le_mul_left 7 hSd)
  have hinner : 4 * F + bodyStep + 24 ≤ (C + 7) * S ^ deg := by rw [Nat.add_mul C 7]; omega
  have hmul := Nat.mul_le_mul (show K + 1 ≤ 2 * S by omega) hinner
  have hSdeg : S * S ^ deg = S ^ (deg + 1) := by rw [Nat.mul_comm, ← Nat.pow_succ]
  have heq : 2 * S * ((C + 7) * S ^ deg) = 2 * C * S ^ (deg + 1) + 14 * S ^ (deg + 1) := by
    rw [Nat.mul_assoc 2 S, Nat.mul_left_comm S (C + 7), hSdeg, Nat.add_mul C 7, Nat.mul_add 2,
      ← Nat.mul_assoc 2 C, ← Nat.mul_assoc 2 7, show 2 * 7 = 14 by decide]
  rw [heq] at hmul
  have h5F : 5 * F + 6 ≤ 6 * S ^ (deg + 1) :=
    Nat.le_trans (by omega) (Nat.mul_le_mul_left 6 (Nat.le_trans hSd hSd1))
  rw [Nat.add_mul (2 * C) 30]; clear * - hmul h5F; omega

/-- Distributivity of `conjStream` across `List.flatMap`. -/
theorem conjStream_flatMap {N : Nat} {α : Type*} (l : List α) (g : α → List (Formula N)) :
    conjStream (l.flatMap g) = l.flatMap fun x => conjStream (g x) := by
  induction l with
  | nil => simp [conjStream]
  | cons x l ih => simp only [List.flatMap_cons, conjStream_append, ih]

private theorem stepB_le_cube {S : Nat} (h10 : 10 ≤ S) : 80 * S ^ 3 + 340 * S ^ 2 ≤ 120 * S ^ 3 := by
  have := h340_s_sq_le_cube h10
  omega

private theorem singleRelCost_le_cube {pTarget : Program} {M S : Nat} {e : RelExpr}
    (h10 : 10 ≤ S) (hm : e.maxOff ≤ clQ pTarget + 17) (he_pos : 1 ≤ e.size) (hsz : e.size ≤ M) :
    10 * S + emitRelExprCost (80 * S ^ 3 + 340 * S ^ 2) S e ≤
      M * (3 * clQ pTarget + 210) * S ^ 3 := by
  have hc := emitRelExprCost_le_cube h10 (stepB_le_cube h10) hm
  have hsz_b := Nat.mul_le_mul_left e.size
    (Nat.mul_le_mul_right (S ^ 3) (by omega : 120 + 3 * (clQ pTarget + 17) + 30 ≤ 3 * clQ pTarget + 201))
  have h10s : 10 * S ≤ e.size * (9 * S ^ 3) :=
    Nat.le_trans (Nat.le_trans (Nat.mul_le_mul_right S h10)
        (by rw [← Nat.pow_two]; exact s_sq_le_cube h10))
      (Nat.le_trans (Nat.le_mul_of_pos_left (S ^ 3) he_pos)
        (Nat.mul_le_mul_left e.size (Nat.le_mul_of_pos_left (S ^ 3) (by decide : 0 < 9))))
  have hsum : e.size * ((3 * clQ pTarget + 201) * S ^ 3) + e.size * (9 * S ^ 3) =
      e.size * ((3 * clQ pTarget + 210) * S ^ 3) := by
    rw [← Nat.mul_add e.size, ← Nat.add_mul _ 9 (S ^ 3),
      show (3 * clQ pTarget + 201) + 9 = 3 * clQ pTarget + 210 by omega]
  calc 10 * S + emitRelExprCost (80 * S ^ 3 + 340 * S ^ 2) S e
    _ ≤ e.size * (9 * S ^ 3) + e.size * ((3 * clQ pTarget + 201) * S ^ 3) :=
        Nat.add_le_add h10s (le_trans hc hsz_b)
    _ = e.size * ((3 * clQ pTarget + 210) * S ^ 3) := by rw [Nat.add_comm, hsum]
    _ ≤ M * ((3 * clQ pTarget + 210) * S ^ 3) := Nat.mul_le_mul_right _ hsz
    _ = M * (3 * clQ pTarget + 210) * S ^ 3 := (Nat.mul_assoc M _ _).symm

private theorem singleRel_Q_emit {pTarget : Program} {M F OutMax N rb R i j : Nat}
    {e : RelExpr} {emitRB emitI emitJ : Block 1} {Inv : List Word → Prop}
    (hInvLen : ∀ r, Inv r → r.length = 8)
    (hV : VarEmitterOk (bEmitOf emitRB emitI emitJ)
      (80 * (F + OutMax + 10) ^ 3 + 340 * (F + OutMax + 10) ^ 2) F OutMax rb R i j Inv)
    (hbnd : e.InBounds N rb R i j)
    (hm : e.maxOff ≤ clQ pTarget + 17) (he_pos : 1 ≤ e.size) (hsz : e.size ≤ M) :
    EmitAppends ((appendOut8 [true, false]).seq (emitRelExprBlock (bEmitOf emitRB emitI emitJ) e))
      (M * (3 * clQ pTarget + 210) * (F + OutMax + 10) ^ 4) F OutMax
      (fun _ => conjStream [e.toFormula N rb R i j]) Inv := by
  let S := F + OutMax + 10
  have h10 : 10 ≤ S := by dsimp only [S]; omega
  exact emitAppends_mono (singleRel_exec hInvLen hV hbnd)
    (le_trans (singleRelCost_le_cube h10 hm he_pos hsz)
      (Nat.mul_le_mul_left (M * (3 * clQ pTarget + 210)) (s_cube_le_four h10)))

private theorem relList_Q_emit {pTarget : Program} {F OutMax N rb R i j : Nat}
    {es : List RelExpr} {emitRB emitI emitJ : Block 1} {Inv : List Word → Prop}
    (hInvLen : ∀ r, Inv r → r.length = 8)
    (hV : VarEmitterOk (bEmitOf emitRB emitI emitJ)
      (80 * (F + OutMax + 10) ^ 3 + 340 * (F + OutMax + 10) ^ 2) F OutMax rb R i j Inv)
    (hbnd : ∀ e ∈ es, e.InBounds N rb R i j)
    (hm : ∀ e ∈ es, e.maxOff ≤ clQ pTarget + 17) (hne : es ≠ []) :
    EmitAppends (emitRelListBlock (bEmitOf emitRB emitI emitJ) es)
      ((relListSize es + es.length) * (3 * clQ pTarget + 210) * (F + OutMax + 10) ^ 4)
      F OutMax (fun _ => conjStream (es.map (RelExpr.toFormula N rb R i j))) Inv := by
  let S := F + OutMax + 10
  have h10 : 10 ≤ S := by dsimp only [S]; omega
  have hlc := emitRelListCost_le_cube h10 (stepB_le_cube h10) hm hne
  have hq : (relListSize es + es.length) * ((120 + 3 * (clQ pTarget + 17) + 30) * S ^ 3) ≤
      (relListSize es + es.length) * (3 * clQ pTarget + 210) * S ^ 4 := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (s_cube_le_four h10))
  exact emitAppends_mono (emitRelListBlock_exec hInvLen hV es hbnd) (le_trans hlc hq)

private theorem bEmitOf_step {k K F OutMax rb R : Nat} (hk7 : k ≠ 7)
    (fI fJ : Nat → Nat) {emitRB emitI emitJ : Block 1}
    (hRB_pos : 0 < emitRB.len) (hI_pos : 0 < emitI.len) (hJ_pos : 0 < emitJ.len)
    (regs : List Word) (h7 : regs.getD 7 [] = List.replicate R true)
    (hRB : ∀ r', r'.length = 8 → (∀ j, j ≠ k → r'.getD j [] = regs.getD j []) →
      (r'.getD k []).length = K → EmitAppends emitRB (80 * (F + OutMax + 10) ^ 3) F OutMax
        (fun _ => List.replicate rb true) (fun z => z = r'))
    (hI : ∀ r' c, r'.length = 8 → (∀ j, j ≠ k → r'.getD j [] = regs.getD j []) →
      (r'.getD k []).length = K → (r'.getD k []).countP not = c → c < K →
      EmitAppends emitI (80 * (F + OutMax + 10) ^ 2) F OutMax
        (fun _ => List.replicate (fI c) true) (fun z => z = r'))
    (hJ : ∀ r' c, r'.length = 8 → (∀ j, j ≠ k → r'.getD j [] = regs.getD j []) →
      (r'.getD k []).length = K → (r'.getD k []).countP not = c → c < K →
      EmitAppends emitJ (80 * (F + OutMax + 10) ^ 2) F OutMax
        (fun _ => List.replicate (fJ c) true) (fun z => z = r'))
    (r' : List Word) (hkr : k < r'.length) (i : Nat) (hr8 : r'.length = 8)
    (hother : ∀ j, j ≠ k → r'.getD j [] = regs.getD j [])
    (hkl : (r'[k]'hkr).length = K) (hnot : (r'[k]'hkr).countP not = i) (hi_lt : i < K) :
    VarEmitterOk (bEmitOf emitRB emitI emitJ)
      (80 * (F + OutMax + 10) ^ 3 + 340 * (F + OutMax + 10) ^ 2) F OutMax rb R (fI i) (fJ i)
      (fun z => z = r') := by
  have h7' : r'.getD 7 [] = List.replicate R true := by rw [hother 7 hk7.symm, h7]
  have hrk_len : (r'.getD k []).length = K := by
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkr, Option.getD_some] using hkl
  have hrk_not : (r'.getD k []).countP not = i := by
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkr, Option.getD_some] using hnot
  exact bEmitOf_ok (Inv := fun z => z = r') (fun _ hz => hz ▸ hr8) (fun _ hz => hz ▸ h7')
    hRB_pos hI_pos hJ_pos (hRB r' hr8 hother hrk_len) (hI r' i hr8 hother hrk_len hrk_not hi_lt)
    (hJ r' i hr8 hother hrk_len hrk_not hi_lt)

private theorem forResetRel_Q_emit {pTarget : Program} {k K F OutMax N rb R M : Nat}
    (hk : k < 8) (hk7 : k ≠ 7) (e : RelExpr) {emitRB emitI emitJ : Block 1}
    (hRB_pos : 0 < emitRB.len) (hI_pos : 0 < emitI.len) (hJ_pos : 0 < emitJ.len)
    (fI fJ : Nat → Nat) (regs : List Word) (h8 : regs.length = 8)
    (hrep : regs.getD k [] = List.replicate K true) (h7 : regs.getD 7 [] = List.replicate R true)
    (hbnd : ∀ c < K, e.InBounds N rb R (fI c) (fJ c))
    (hRB : ∀ r', r'.length = 8 → (∀ j, j ≠ k → r'.getD j [] = regs.getD j []) →
      (r'.getD k []).length = K → EmitAppends emitRB (80 * (F + OutMax + 10) ^ 3) F OutMax
        (fun _ => List.replicate rb true) (fun z => z = r'))
    (hI : ∀ r' c, r'.length = 8 → (∀ j, j ≠ k → r'.getD j [] = regs.getD j []) →
      (r'.getD k []).length = K → (r'.getD k []).countP not = c → c < K →
      EmitAppends emitI (80 * (F + OutMax + 10) ^ 2) F OutMax
        (fun _ => List.replicate (fI c) true) (fun z => z = r'))
    (hJ : ∀ r' c, r'.length = 8 → (∀ j, j ≠ k → r'.getD j [] = regs.getD j []) →
      (r'.getD k []).length = K → (r'.getD k []).countP not = c → c < K →
      EmitAppends emitJ (80 * (F + OutMax + 10) ^ 2) F OutMax
        (fun _ => List.replicate (fJ c) true) (fun z => z = r'))
    (hm : e.maxOff ≤ clQ pTarget + 17) (he_pos : 1 ≤ e.size) (hsz : e.size ≤ M) :
    EmitAppends (forResetBlock k ((appendOut8 [true, false]).seq
        (emitRelExprBlock (bEmitOf emitRB emitI emitJ) e)))
      ((2 * (M * (3 * clQ pTarget + 210)) + 30) * (F + OutMax + 10) ^ 4) F OutMax
      (fun _ => conjStream ((List.range K).map fun c => e.toFormula N rb R (fI c) (fJ c)))
      (fun z => z = regs) := by
  intro p base exits r' out M0 hr' hF hOut h; cases hr'
  let S := F + OutMax + 10; let StepB := 80 * S ^ 3 + 340 * S ^ 2
  have h10 : 10 ≤ S := by dsimp only [S]; omega
  have hC := singleRelCost_le_cube h10 hm he_pos hsz
  have hrep' : regs[k]'(by omega) = List.replicate K true := by
    simpa only [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show k < regs.length by omega), Option.getD_some] using hrep
  have hflat_eq :
      (List.range K).flatMap (fun c => [true, false] ++ relExprBody rb R (fI c) (fJ c) e) =
      conjStream ((List.range K).map fun c => e.toFormula N rb R (fI c) (fJ c)) := by
    simp only [conjStream, List.flatMap_map]
    exact List.flatMap_congr fun c hcm =>
      by rw [encodeBody_toFormula_of_inBounds (hbnd c (List.mem_range.mp hcm))]
  rw [← hflat_eq] at hOut ⊢
  obtain ⟨t', M', ht', ex'⟩ := forResetEmit_exec k K F OutMax (10 * S + emitRelExprCost StepB S e) hk
    (Nat.add_pos_left (appendOut8_len_pos _) _) h regs h8 hrep'
    (fun c => [true, false] ++ relExprBody rb R (fI c) (fJ c) e) out M0 hF hOut
    (fun r' curOut Mb b_sub ex_sub hkr i hr8 hother hkl hnot hi_lt hFr hOutr hi_b => by
      have hV := bEmitOf_step hk7 fI fJ hRB_pos hI_pos hJ_pos regs h7 hRB hI hJ r' hkr i hr8
        hother hkl hnot hi_lt
      exact emitAppends_mono (emitAppends_seq (appendOut8_len_pos _)
        (emitRelExprBlock_len_pos (fun b => (hV b).1) e)
        (appendOut8_exec_S [true, false] F OutMax (eq_len8 hr8))
        (emitRelExprBlock_exec (eq_len8 hr8) hV e))
        (by simp only [List.length_cons, List.length_nil]; dsimp only [S, StepB]; omega)
        p b_sub ex_sub r' curOut Mb rfl hFr hOutr hi_b)
  exact ⟨t', M', Nat.le_trans ht'
    (forResetBound_le_pow (le_refl 3) h10 (by omega : F ≤ F + OutMax + 10) (reg_rep_le_F hk h8 hrep hF) hC), ex'⟩

private theorem forResetRelList_Q_emit {pTarget : Program} {k K F OutMax N rb R : Nat}
    (hk : k < 8) (hk7 : k ≠ 7) (es : List RelExpr) {emitRB emitI emitJ : Block 1}
    (hRB_pos : 0 < emitRB.len) (hI_pos : 0 < emitI.len) (hJ_pos : 0 < emitJ.len)
    (fI fJ : Nat → Nat) (regs : List Word) (h8 : regs.length = 8)
    (hrep : regs.getD k [] = List.replicate K true) (h7 : regs.getD 7 [] = List.replicate R true)
    (hbnd : ∀ c < K, ∀ e ∈ es, e.InBounds N rb R (fI c) (fJ c))
    (hRB : ∀ r', r'.length = 8 → (∀ j, j ≠ k → r'.getD j [] = regs.getD j []) →
      (r'.getD k []).length = K → EmitAppends emitRB (80 * (F + OutMax + 10) ^ 3) F OutMax
        (fun _ => List.replicate rb true) (fun z => z = r'))
    (hI : ∀ r' c, r'.length = 8 → (∀ j, j ≠ k → r'.getD j [] = regs.getD j []) →
      (r'.getD k []).length = K → (r'.getD k []).countP not = c → c < K →
      EmitAppends emitI (80 * (F + OutMax + 10) ^ 2) F OutMax
        (fun _ => List.replicate (fI c) true) (fun z => z = r'))
    (hJ : ∀ r' c, r'.length = 8 → (∀ j, j ≠ k → r'.getD j [] = regs.getD j []) →
      (r'.getD k []).length = K → (r'.getD k []).countP not = c → c < K →
      EmitAppends emitJ (80 * (F + OutMax + 10) ^ 2) F OutMax
        (fun _ => List.replicate (fJ c) true) (fun z => z = r'))
    (hm : ∀ e ∈ es, e.maxOff ≤ clQ pTarget + 17) (hne : es ≠ []) :
    EmitAppends (forResetBlock k (emitRelListBlock (bEmitOf emitRB emitI emitJ) es))
      ((2 * ((relListSize es + es.length) * (3 * clQ pTarget + 210)) + 30) * (F + OutMax + 10) ^ 4)
      F OutMax
      (fun _ => conjStream ((List.range K).flatMap fun c =>
        es.map (RelExpr.toFormula N rb R (fI c) (fJ c))))
      (fun z => z = regs) := by
  intro p base exits r' out M0 hr' hF hOut h; cases hr'
  let S := F + OutMax + 10; let StepB := 80 * S ^ 3 + 340 * S ^ 2
  have h10 : 10 ≤ S := by dsimp only [S]; omega
  have hC : emitRelListCost StepB S es ≤
      (relListSize es + es.length) * (3 * clQ pTarget + 210) * S ^ 3 := by
    have hlc := emitRelListCost_le_cube h10 (stepB_le_cube h10) hm hne
    rw [Nat.mul_assoc]; exact Nat.le_trans hlc (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
      (by omega : 120 + 3 * (clQ pTarget + 17) + 30 ≤ 3 * clQ pTarget + 210)))
  have hrep' : regs[k]'(by omega) = List.replicate K true := by
    simpa only [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show k < regs.length by omega), Option.getD_some] using hrep
  rw [conjStream_flatMap] at hOut ⊢
  obtain ⟨t', M', ht', ex'⟩ := forResetEmit_exec k K F OutMax (emitRelListCost StepB S es) hk
    (emitRelListBlock_len_pos _ es) h regs h8 hrep'
    (fun c => conjStream (es.map (RelExpr.toFormula N rb R (fI c) (fJ c)))) out M0 hF hOut
    (fun r' curOut Mb b_sub ex_sub hkr i hr8 hother hkl hnot hi_lt hFr hOutr hi_b =>
      emitRelListBlock_exec (eq_len8 hr8)
        (bEmitOf_step hk7 fI fJ hRB_pos hI_pos hJ_pos regs h7 hRB hI hJ r' hkr i hr8 hother
          hkl hnot hi_lt) es (hbnd i hi_lt) p b_sub ex_sub r' curOut Mb rfl hFr hOutr hi_b)
  exact ⟨t', M', Nat.le_trans ht'
    (forResetBound_le_pow (le_refl 3) h10 (by omega : F ≤ F + OutMax + 10) (reg_rep_le_F hk h8 hrep hF) hC), ex'⟩

/-- Emit the unary length header `unary (clVarCount p m T)` into `out` from the `8`
setup registers. -/
def emitUnaryNBlock : Block 1 :=
  (emitLen8 1).seq ((emitLen8 7).seq ((forResetBlock 2 (emitLen8 7)).seq (appendOut8 [false])))

/-- `emitUnaryNBlock` has strictly positive state count. -/
@[simp] theorem emitUnaryNBlock_len_pos : 0 < emitUnaryNBlock.len := by
  unfold emitUnaryNBlock; exact Nat.add_pos_left (emitLen8_len_pos 1) _

private theorem emitUnaryNBlock_exec {pTarget : Program} {m T R F OutMax : Nat}
    (regs : List Word) (h8 : regs.length = 8)
    (h1 : regs.getD 1 [] = List.replicate m true)
    (h2 : regs.getD 2 [] = List.replicate T true)
    (h7 : regs.getD 7 [] = List.replicate R true) (hR_eq : R = clStride pTarget m T) :
    EmitAppends emitUnaryNBlock (200 * (F + OutMax + 10) ^ 3) F OutMax
      (fun _ => SATCertificate.unary (clVarCount pTarget m T)) (fun z => z = regs) := by
  intro p base exits r' out M hr' hF hOut h; cases hr'
  let S := F + OutMax + 10; have h10 : 10 ≤ S := by dsimp only [S]; omega
  have hS2 := s_sq_le_cube h10; have hS1 := Nat.le_trans (s_le_sq h10) hS2
  have hLoop : EmitAppends (forResetBlock 2 (emitLen8 7)) (80 * S ^ 3) F OutMax
      (fun _ => List.replicate (T * R) true) (fun z => z = regs) := by
    intro p' b' ex' r'' o' M' hr'' hF'' hOut'' hi'; cases hr''
    have hrep2 : regs[2]'(by omega) = List.replicate T true := by
      simpa only [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (show 2 < regs.length by omega), Option.getD_some] using h2
    have hflat : (List.range T).flatMap (fun _ => List.replicate R true) =
        List.replicate (T * R) true := by rw [flatMap_replicate_const T R, Nat.mul_comm]
    obtain ⟨t', M'', ht', ex'⟩ := forResetEmit_exec 2 T F OutMax (20 * S ^ 2) (by decide)
      (emitLen8_len_pos 7) hi' regs h8 (by simpa only [h8] using hrep2)
      (fun _ => List.replicate R true) o' M' hF''
      (by rw [hflat, List.length_replicate]; simpa only [List.length_replicate] using hOut'')
      fun r3 cOut Mb bs exs _ _ hr3 hother _ _ _ hFr3 hOutr3 hib =>
        lenEmit_8 (by decide) hr3 (by rw [hother 7 (by decide), h7, List.length_replicate])
          p' bs exs r3 cOut Mb rfl hFr3 hOutr3 hib
    rw [hflat] at ex'
    have hF2 := Nat.le_trans (by dsimp [S]; omega : F ≤ S) (s_le_sq h10)
    have h24 : 24 ≤ 3 * S ^ 2 := by have := Nat.pow_le_pow_left h10 2; omega
    have hmul := Nat.mul_le_mul
      (show T + 1 ≤ 2 * S by have := reg_rep_le_F (by decide) h8 h2 hF''; dsimp [S]; omega)
      (by clear * - hF2 h24; omega : 4 * F + 20 * S ^ 2 + 24 ≤ 27 * S ^ 2)
    rw [Nat.mul_assoc 2 S, Nat.mul_left_comm S 27, ← Nat.mul_assoc 2 27, show 2 * 27 = 54 by decide,
      Nat.mul_comm S (S ^ 2), show S ^ 2 * S = S ^ 3 from rfl] at hmul
    have h5F := Nat.le_trans (by dsimp [S]; omega : 5 * F + 6 ≤ 6 * S) (Nat.mul_le_mul_left 6 hS1)
    exact ⟨t', M'', by clear * - ht' hmul h5F; omega, ex'⟩
  have h1234 := emitAppends_seq (emitLen8_len_pos 1) (Nat.add_pos_left (emitLen8_len_pos 7) _)
    (lenEmit_8 (by decide) h8 (by rw [h1, List.length_replicate]))
    (emitAppends_seq (emitLen8_len_pos 7) (Nat.add_pos_left (forResetBlock_len_pos 2 _) _)
      (lenEmit_8 (by decide) h8 (by rw [h7, List.length_replicate]))
      (emitAppends_seq (forResetBlock_len_pos 2 _) (appendOut8_len_pos _) hLoop
        (appendOut8_exec_S [false] F OutMax (eq_len8 h8))))
  have hun : List.replicate m true ++
      (List.replicate R true ++ (List.replicate (T * R) true ++ [false])) =
      SATCertificate.unary (clVarCount pTarget m T) := by
    rw [← List.append_assoc, ← List.append_assoc, replicate_true_append, replicate_true_append,
      SATCertificate.unary, clVarCount]; congr 2; rw [hR_eq, Nat.add_mul, Nat.one_mul]; omega
  have hbnd : 20 * S ^ 2 + (20 * S ^ 2 + (80 * S ^ 3 + (3 * ([false] : Word).length + 4) * S)) ≤
      200 * S ^ 3 := by
    simp only [List.length_cons, List.length_nil]; have h7s := Nat.mul_le_mul_left 7 hS1; clear * - hS2 h7s; omega
  have he := emitAppends_mono h1234 hbnd p base exits regs out M rfl hF (by simpa only [hun] using hOut) h
  simpa only [hun] using he

/-- Emit the entire initial row-0 constraint stream `conjStream (clInitConstraints p m T)`
from the `8` setup registers. -/
def emitInitBlock (p : Program) : Block 1 :=
  (emitRelListBlock (bEmitOf (emitLen8 1) (passJump 0) (passJump 0)) (clInitStateExprs p)).seq
    ((forResetBlock 2 ((appendOut8 [true, false]).seq
      (emitRelExprBlock (bEmitOf (emitLen8 1) (passJump 0) (emitNot8 2)) (clInitHeadFalseExpr p)))).seq
      (((appendOut8 [true, false]).seq
        (emitRelExprBlock (bEmitOf (emitLen8 1) (passJump 0) (emitLen8 2)) (clInitHeadTrueExpr p))).seq
        ((forResetBlock 3 ((appendOut8 [true, false]).seq
          (emitRelExprBlock (bEmitOf (emitLen8 1) (passJump 0)
            ((emitLen8 2).seq ((appendOut8 [true]).seq (emitNot8 3)))) (clInitHeadFalseExpr p)))).seq
          ((forResetBlock 2 (emitRelListBlock (bEmitOf (emitLen8 1) (passJump 0) (emitNot8 2))
            (clInitSymNoneExprs p))).seq
            ((forResetBlock 1 (emitRelListBlock (bEmitOf (emitLen8 1) (emitNot8 1)
              ((emitLen8 2).seq (emitNot8 1))) (clInitSymVarExprs p))).seq
              (forResetBlock 4 (emitRelListBlock (bEmitOf (emitLen8 1) (passJump 0)
                ((emitLen8 2).seq ((emitLen8 1).seq (emitNot8 4)))) (clInitSymNoneExprs p))))))))

/-- `emitInitBlock p` has strictly positive state count. -/
@[simp] theorem emitInitBlock_len_pos (p : Program) : 0 < (emitInitBlock p).len := by
  unfold emitInitBlock; exact Nat.add_pos_left (emitRelListBlock_len_pos _ _) _

/-- Uniform `S^4` constant bounding `emitInitBlock p`. -/
def clInitCost (p : Program) : Nat :=
  (relListSize (clInitStateExprs p) + (clInitStateExprs p).length) * (3 * clQ p + 210) +
    (relListSize (clInitSymNoneExprs p) + (clInitSymNoneExprs p).length +
      relListSize (clInitSymVarExprs p) + (clInitSymVarExprs p).length + 20) * (12 * clQ p + 900)

private theorem clInitCost_bnd_aux (P R s0 a b S4 : Nat)
    (hPR : 2 * P + 30 ≤ R) (h4PR : 2 * (2 * P) + 30 ≤ R) (ha : a ≤ 14) :
    s0 * P * S4 + ((2 * (2 * P) + 30) * S4 +
      (P * S4 + ((2 * (2 * P) + 30) * S4 +
      ((2 * (a * P) + 30) * S4 + ((2 * (b * P) + 30) * S4 +
      (2 * (a * P) + 30) * S4))))) ≤
    (s0 * P + (a + b + 20) * R) * S4 := by
  have hmul : ∀ k, 2 * (k * P) + 30 ≤ k * R + R := by
    intro k
    have h1 : k * (2 * P) ≤ k * R := Nat.mul_le_mul_left k (by clear * - hPR; omega)
    rw [Nat.mul_left_comm k 2 P] at h1
    clear * - h1 hPR; omega
  have ha1 := hmul a; have hb1 := hmul b
  have h2a : (2 * a + b + 6) * R = 2 * (a * R) + b * R + 6 * R := by
    rw [Nat.add_mul (2 * a + b) 6 R, Nat.add_mul (2 * a) b R, Nat.mul_assoc 2 a R]
  let t1 := 2 * (2 * P) + 30
  let t2 := P
  let t3 := 2 * (a * P) + 30
  let t4 := 2 * (b * P) + 30
  have hsum : t1 + (t2 + (t1 + (t3 + (t4 + t3)))) ≤ (a + b + 20) * R := by
    have hlin : t1 + (t2 + (t1 + (t3 + (t4 + t3)))) ≤ 2 * (a * R) + b * R + 6 * R := by
      dsimp only [t1, t2, t3, t4]
      clear * - hPR h4PR ha1 hb1; omega
    have hmono : (2 * a + b + 6) * R ≤ (a + b + 20) * R :=
      Nat.mul_le_mul_right R (by clear * - ha; omega)
    rw [h2a] at hmono
    exact Nat.le_trans hlin hmono
  have hm := Nat.mul_le_mul_right S4 hsum
  rw [Nat.add_mul t1 _ S4, Nat.add_mul t2 _ S4, Nat.add_mul t1 _ S4,
    Nat.add_mul t3 _ S4, Nat.add_mul t4 t3 S4] at hm
  dsimp only [t1, t2, t3, t4] at hm
  rw [Nat.add_mul (s0 * P) ((a + b + 20) * R) S4]
  clear * - hm; omega

private theorem clInitCost_bnd (q s0 a b S4 : Nat) (ha : a ≤ 14) :
    s0 * (3 * q + 210) * S4 + ((2 * (2 * (3 * q + 210)) + 30) * S4 +
      ((3 * q + 210) * S4 + ((2 * (2 * (3 * q + 210)) + 30) * S4 +
      ((2 * (a * (3 * q + 210)) + 30) * S4 + ((2 * (b * (3 * q + 210)) + 30) * S4 +
      (2 * (a * (3 * q + 210)) + 30) * S4))))) ≤
    (s0 * (3 * q + 210) + (a + b + 20) * (12 * q + 900)) * S4 :=
  clInitCost_bnd_aux (3 * q + 210) (12 * q + 900) s0 a b S4 (by omega) (by omega) ha

private theorem emitLen21Not4_exec {m T F OutMax : Nat} (regs : List Word)
    (h1 : regs.getD 1 [] = List.replicate m true) (h2 : regs.getD 2 [] = List.replicate T true)
    (r' : List Word) (c : Nat) (hr8 : r'.length = 8)
    (hoth : ∀ j, j ≠ 4 → r'.getD j [] = regs.getD j [])
    (hnot : (r'.getD 4 []).countP not = c) :
    EmitAppends ((emitLen8 2).seq ((emitLen8 1).seq (emitNot8 4)))
      (80 * (F + OutMax + 10) ^ 2) F OutMax
      (fun _ => List.replicate (T + m + c) true) (fun z => z = r') := by
  have h12 := emitAppends_seq (emitLen8_len_pos 1) (emitNot8_len_pos 4)
    (lenEmit_8 (by decide) (F := F) (OutMax := OutMax) hr8
      (by rw [hoth 1 (by decide), h1, List.length_replicate]))
    (notEmit_8 (by decide) (F := F) (OutMax := OutMax) hr8 hnot)
  have hseq := emitAppends_seq (emitLen8_len_pos 2) (Nat.add_pos_left (emitLen8_len_pos 1) _)
    (lenEmit_8 (by decide) (F := F) (OutMax := OutMax) hr8
      (by rw [hoth 2 (by decide), h2, List.length_replicate])) h12
  have hfn : (fun _ : List Word =>
      List.replicate T true ++ (List.replicate m true ++ List.replicate c true)) =
      (fun _ => List.replicate (T + m + c) true) := by
    funext _; simp only [replicate_true_append, Nat.add_assoc]
  rw [hfn] at hseq
  exact emitAppends_mono hseq
    (by let X := (F + OutMax + 10) ^ 2; change 20 * X + (20 * X + 20 * X) ≤ 80 * X; omega)

private theorem emitInitBlock_exec (pTarget : Program) (m T F OutMax : Nat)
    (regs : List Word) (h8 : regs.length = 8)
    (h1 : regs.getD 1 [] = List.replicate m true)
    (h2 : regs.getD 2 [] = List.replicate T true)
    (h3 : regs.getD 3 [] = List.replicate (T + m + 1) true)
    (h4 : regs.getD 4 [] = List.replicate (T + 2) true)
    (h7 : regs.getD 7 [] = List.replicate (clStride pTarget m T) true) :
    EmitAppends (emitInitBlock pTarget) (clInitCost pTarget * (F + OutMax + 10) ^ 4) F OutMax
      (fun _ => conjStream (clInitConstraints pTarget m T)) (fun z => z = regs) := by
  intro p base exits r' out M hr' hF hOut h; cases hr'
  let S := F + OutMax + 10; let N := clVarCount pTarget m T; let R := clStride pTarget m T
  have h10 : 10 ≤ S := by dsimp only [S]; omega
  have hRB1_of : ∀ (r' : List Word), r'.length = 8 → (r'.getD 1 []).length = m →
      EmitAppends (emitLen8 1) (80 * S ^ 3) F OutMax (fun _ => List.replicate m true) (fun z => z = r') :=
    fun r' hr8 h1l => emitAppends_mono (lenEmit_8 (by decide) hr8 h1l)
      (Nat.le_trans (Nat.mul_le_mul_left 20 (s_sq_le_cube h10))
        (Nat.mul_le_mul_right (S ^ 3) (by decide : 20 ≤ 80)))
  have hRB_any : ∀ {je : Nat} (r' : List Word), r'.length = 8 →
      (∀ j, j ≠ je → r'.getD j [] = regs.getD j []) → je ≠ 1 →
      EmitAppends (emitLen8 1) (80 * S ^ 3) F OutMax (fun _ => List.replicate m true) (fun z => z = r') :=
    fun r' hr8 hoth hne => hRB1_of r' hr8 (by rw [hoth 1 hne.symm, h1, List.length_replicate])
  have hmaxSN : ∀ e ∈ clInitSymNoneExprs pTarget, e.maxOff ≤ clQ pTarget + 17 := fun e he => by
    simp only [clInitSymNoneExprs, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> dsimp only [RelExpr.maxOff] <;> omega
  have hC1 := relList_Q_emit (pTarget := pTarget) (eq_len8 h8)
    (bEmitOf_ok (eq_len8 h8) (eq_rep h7) (emitLen8_len_pos 1) (passJump_len_pos 0)
      (passJump_len_pos 0) (hRB_any (je := 0) regs h8 (fun _ _ => rfl) (by decide)) nopEmit_8 nopEmit_8)
    (cl_initState_inBounds pTarget m T) (cl_initState_maxOff pTarget) (by simp [clInitStateExprs, clQ])
  let rbA : ∀ {je K : Nat}, je ≠ 1 → ∀ r', r'.length = 8 →
      (∀ j, j ≠ je → r'.getD j [] = regs.getD j []) → (r'.getD je []).length = K →
      EmitAppends (emitLen8 1) (80 * S ^ 3) F OutMax (fun _ => List.replicate m true) (fun z => z = r') :=
    fun hne r' hr8 hoth _ => hRB_any r' hr8 hoth hne
  have hihf_m : (clInitHeadFalseExpr pTarget).maxOff ≤ clQ pTarget + 17 := by
    dsimp only [clInitHeadFalseExpr, RelExpr.maxOff]; omega
  have hihf_1 : 1 ≤ (clInitHeadFalseExpr pTarget).size := by dsimp only [clInitHeadFalseExpr, RelExpr.size]; omega
  have hihf_2 : (clInitHeadFalseExpr pTarget).size ≤ 2 := by dsimp only [clInitHeadFalseExpr, RelExpr.size]; omega
  have hC2 := forResetRel_Q_emit (pTarget := pTarget) (k := 2) (K := T) (M := 2) (by decide) (by decide)
    (clInitHeadFalseExpr pTarget) (emitLen8_len_pos 1) (passJump_len_pos 0) (emitNot8_len_pos 2)
    (fun _ => 0) (fun c => c) regs h8 h2 h7
    (fun _ _ => (cl_initHead_inBounds pTarget (by simp only [clW]; omega)).1)
    (rbA (by decide)) nopEmit_8_K (notEmit_8_K 2 (by decide)) hihf_m hihf_1 hihf_2
  have hC3 : EmitAppends ((appendOut8 [true, false]).seq
      (emitRelExprBlock (bEmitOf (emitLen8 1) (passJump 0) (emitLen8 2)) (clInitHeadTrueExpr pTarget)))
      ((3 * clQ pTarget + 210) * S ^ 4) F OutMax
      (fun _ => conjStream [(clInitHeadTrueExpr pTarget).toFormula N m R 0 T]) (fun z => z = regs) := by
    have hV := bEmitOf_ok (eq_len8 h8) (eq_rep h7) (emitLen8_len_pos 1) (passJump_len_pos 0)
      (emitLen8_len_pos 2) (hRB_any (je := 0) regs h8 (fun _ _ => rfl) (by decide)) nopEmit_8
      (emitAppends_mono (lenEmit_8 (by decide) h8 (by rw [h2, List.length_replicate])) (by omega))
    simpa only [Nat.one_mul] using singleRel_Q_emit (pTarget := pTarget) (M := 1) (eq_len8 h8) hV
      (cl_initHead_inBounds pTarget (by simp only [clW]; omega)).2
      (by dsimp only [clInitHeadTrueExpr, RelExpr.maxOff]; omega)
      (by dsimp only [clInitHeadTrueExpr, RelExpr.size]; omega)
      (by dsimp only [clInitHeadTrueExpr, RelExpr.size]; omega)
  have hC4 := forResetRel_Q_emit (pTarget := pTarget) (k := 3) (K := T + m + 1) (M := 2) (by decide) (by decide)
    (clInitHeadFalseExpr pTarget) (emitLen8_len_pos 1) (passJump_len_pos 0)
    (Nat.add_pos_left (emitLen8_len_pos 2) _) (fun _ => 0) (fun k => T + 1 + k) regs h8 h3 h7
    (fun _ _ => (cl_initHead_inBounds pTarget (by simp only [clW]; omega)).1) (rbA (by decide)) nopEmit_8_K
    (fun r' c hr8 hoth _ hnot _ => by
      have hseq := emitAppends_seq (emitLen8_len_pos 2) (Nat.add_pos_left (appendOut8_len_pos _) _)
        (lenEmit_8 (by decide) hr8 (by rw [hoth 2 (by decide), h2, List.length_replicate]))
        (emitAppends_seq (appendOut8_len_pos _) (emitNot8_len_pos 3)
          (appendOut8_exec_S [true] F OutMax (eq_len8 hr8)) (notEmit_8 (by decide) hr8 hnot))
      rw [show (fun _ : List Word => List.replicate T true ++ ([true] ++ List.replicate c true)) =
        (fun _ => List.replicate (T + 1 + c) true) by
          funext _; rw [show ([true] : Word) = List.replicate 1 true from rfl, replicate_true_append,
            replicate_true_append, show T + (1 + c) = T + 1 + c by omega]] at hseq
      have h7s := Nat.le_trans (Nat.mul_le_mul_left 7 (s_le_sq h10)) (Nat.mul_le_mul_right _ (by decide : 7 ≤ 10))
      refine emitAppends_mono hseq ?_; simp only [List.length_cons, List.length_nil]
      dsimp only [S] at h7s ⊢; clear * - h7s; omega)
    hihf_m hihf_1 hihf_2
  have hC5 := forResetRelList_Q_emit (pTarget := pTarget) (k := 2) (K := T) (by decide) (by decide)
    (clInitSymNoneExprs pTarget) (emitLen8_len_pos 1) (passJump_len_pos 0) (emitNot8_len_pos 2)
    (fun _ => 0) (fun c => c) regs h8 h2 h7
    (fun _ _ => cl_initSymNone_inBounds pTarget (by simp only [clW]; omega))
    (rbA (by decide)) nopEmit_8_K (notEmit_8_K 2 (by decide)) hmaxSN (List.cons_ne_nil _ _)
  have hC6 := forResetRelList_Q_emit (pTarget := pTarget) (k := 1) (K := m)
    (emitJ := (emitLen8 2).seq (emitNot8 1)) (by decide) (by decide) (clInitSymVarExprs pTarget)
    (emitLen8_len_pos 1) (emitNot8_len_pos 1) (Nat.add_pos_left (emitLen8_len_pos 2) (emitNot8 1).len)
    (fun i => i) (fun i => T + i) regs h8 h1 h7 (fun _ hc => cl_initSymVar_inBounds pTarget hc)
    (fun r' hr8 _ hlen => hRB1_of r' hr8 hlen) (notEmit_8_K 1 (by decide))
    (fun r' c hr8 hoth _ hnot _ => by
      have hseq := emitAppends_seq (emitLen8_len_pos 2) (emitNot8_len_pos 1)
        (lenEmit_8 (by decide) (F := F) (OutMax := OutMax) hr8
          (by rw [hoth 2 (by decide), h2, List.length_replicate]))
        (notEmit_8 (by decide) (F := F) (OutMax := OutMax) hr8 hnot)
      rw [show (fun _ : List Word => List.replicate T true ++ List.replicate c true) =
        (fun _ => List.replicate (T + c) true) by funext _; exact replicate_true_append T c] at hseq
      exact emitAppends_mono hseq (by omega))
    (fun e he => by
      simp only [clInitSymVarExprs, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl <;> dsimp only [RelExpr.maxOff, iffR, disjR] <;> omega)
    (List.cons_ne_nil _ _)
  have hC7 := forResetRelList_Q_emit (pTarget := pTarget) (k := 4) (K := T + 2)
    (emitJ := (emitLen8 2).seq ((emitLen8 1).seq (emitNot8 4))) (by decide) (by decide)
    (clInitSymNoneExprs pTarget) (emitLen8_len_pos 1) (passJump_len_pos 0)
    (Nat.add_pos_left (emitLen8_len_pos 2) _) (fun _ => 0) (fun k => T + m + k) regs h8 h4 h7
    (fun _ _ => cl_initSymNone_inBounds pTarget (by simp only [clW]; omega)) (rbA (by decide)) nopEmit_8_K
    (fun r' c hr8 hoth _ hnot _ => emitLen21Not4_exec regs h1 h2 r' c hr8 hoth hnot)
    hmaxSN (List.cons_ne_nil _ _)
  have h17 := emitAppends_seq (emitRelListBlock_len_pos _ _) (Nat.add_pos_left (forResetBlock_len_pos 2 _) _)
    hC1 (emitAppends_seq (forResetBlock_len_pos 2 _)
      (Nat.add_pos_left (Nat.add_pos_left (appendOut8_len_pos _) _) _) hC2
      (emitAppends_seq (Nat.add_pos_left (appendOut8_len_pos _) _)
        (Nat.add_pos_left (forResetBlock_len_pos 3 _) _) hC3
        (emitAppends_seq (forResetBlock_len_pos 3 _) (Nat.add_pos_left (forResetBlock_len_pos 2 _) _) hC4
          (emitAppends_seq (forResetBlock_len_pos 2 _) (Nat.add_pos_left (forResetBlock_len_pos 1 _) _) hC5
            (emitAppends_seq (forResetBlock_len_pos 1 _) (forResetBlock_len_pos 4 _) hC6 hC7)))))
  obtain ⟨t, M', ht, ex⟩ := h17 p base exits regs out M rfl hF
    (by simpa only [clInitConstraints, conjStream_append, List.append_assoc] using hOut)
    (by unfold emitInitBlock at h; exact h)
  have hsn_le : relListSize (clInitSymNoneExprs pTarget) + (clInitSymNoneExprs pTarget).length ≤ 14 := by
    simp only [clInitSymNoneExprs, relListSize, RelExpr.size, iffR, disjR,
      List.length_cons, List.length_nil]; omega
  have hbnd := clInitCost_bnd (clQ pTarget)
    (relListSize (clInitStateExprs pTarget) + (clInitStateExprs pTarget).length)
    (relListSize (clInitSymNoneExprs pTarget) + (clInitSymNoneExprs pTarget).length)
    (relListSize (clInitSymVarExprs pTarget) + (clInitSymVarExprs pTarget).length) (S ^ 4) hsn_le
  have hcl : (relListSize (clInitStateExprs pTarget) + (clInitStateExprs pTarget).length) *
      (3 * clQ pTarget + 210) + ((relListSize (clInitSymNoneExprs pTarget) +
      (clInitSymNoneExprs pTarget).length) + (relListSize (clInitSymVarExprs pTarget) +
      (clInitSymVarExprs pTarget).length) + 20) * (12 * clQ pTarget + 900) = clInitCost pTarget := by
    dsimp only [clInitCost]; congr 2
  rw [hcl] at hbnd
  exact ⟨t, M', Nat.le_trans ht hbnd,
    by simpa only [clInitConstraints, conjStream_append, List.append_assoc] using ex⟩

/-- Emit the single-row transition stream `conjStream (clRowStepConstraints p m T t)` inside
`forResetBlock 2`. -/
def emitRowStepBodyBlock (p : Program) : Block 1 :=
  let emitRB := (emitLen8 1).seq (forResetBlock 7 (emitNot8 2))
  (emitCurSymBlock emitRB p 0).seq ((emitCurSymBlock emitRB p 1).seq ((emitCurSymBlock emitRB p 2).seq
    ((emitRelListBlock (bEmitOf emitRB (passJump 0) (passJump 0)) (clStepTransExprs p)).seq
      (((appendOut8 [true, false]).seq
        (emitRelExprBlock (bEmitOf emitRB (passJump 0) (passJump 0)) (clHeadZeroExpr p))).seq
        ((forResetBlock 5 ((appendOut8 [true, false]).seq
          (emitRelExprBlock (bEmitOf emitRB (passJump 0) (emitNot8 5)) (clHeadMidExpr p)))).seq
          (((appendOut8 [true, false]).seq
            (emitRelExprBlock (bEmitOf emitRB (passJump 0) (emitLen8 5)) (clHeadLastExpr p))).seq
            (forResetBlock 6 (emitRelListBlock (bEmitOf emitRB (passJump 0) (emitNot8 6))
              (clSymCellExprs p)))))))))

/-- `emitRowStepBodyBlock p` has strictly positive state count. -/
@[simp] theorem emitRowStepBodyBlock_len_pos (p : Program) : 0 < (emitRowStepBodyBlock p).len := by
  unfold emitRowStepBodyBlock; exact Nat.add_pos_left (emitCurSymBlock_len_pos _ _ _) _

/-- Uniform `S^4` constant bounding `emitRowStepBodyBlock p`. -/
def clRowStepCost (p : Program) : Nat :=
  3 * clCurSymCost p +
    (relListSize (clStepTransExprs p) + (clStepTransExprs p).length +
      2 * (relListSize (clSymCellExprs p) + (clSymCellExprs p).length) + 200) * (3 * clQ p + 210) + 120

private theorem clRowStepCost_bnd (q c st sc S4 : Nat) :
    c * S4 + (c * S4 + (c * S4 + (st * (3 * q + 210) * S4 +
      (34 * (3 * q + 210) * S4 + ((2 * (49 * (3 * q + 210)) + 30) * S4 +
      (34 * (3 * q + 210) * S4 + (2 * (sc * (3 * q + 210)) + 30) * S4)))))) ≤
    (3 * c + (st + 2 * sc + 200) * (3 * q + 210) + 120) * S4 := by
  let Q := 3 * q + 210
  have hsum : 34 * Q + (2 * (49 * Q) + 30) + 34 * Q + 30 ≤ 200 * Q + 120 := by
    dsimp only [Q]; omega
  have hmul := Nat.mul_le_mul_right S4 hsum
  have h3c : 3 * c * S4 = c * S4 + (c * S4 + c * S4) := by
    rw [show (3 : Nat) = 1 + (1 + 1) by decide, Nat.add_mul 1, Nat.add_mul 1, Nat.one_mul,
      Nat.add_mul, Nat.add_mul]
  have h2sc : 2 * sc * Q * S4 = 2 * (sc * Q) * S4 := by rw [Nat.mul_assoc 2 sc Q]
  change c * S4 + (c * S4 + (c * S4 + (st * Q * S4 + (34 * Q * S4 + ((2 * (49 * Q) + 30) * S4 +
    (34 * Q * S4 + (2 * (sc * Q) + 30) * S4)))))) ≤ (3 * c + (st + 2 * sc + 200) * Q + 120) * S4
  repeat rw [Nat.add_mul] at hmul
  repeat rw [Nat.add_mul]
  rw [h3c, h2sc]
  clear * - hmul; omega

private theorem emitRowStepBodyBlock_exec (pTarget : Program) (m T t F OutMax : Nat) (ht : t < T)
    (regs : List Word) (h8 : regs.length = 8)
    (h1 : regs.getD 1 [] = List.replicate m true)
    (h2t : (regs.getD 2 []).countP not = t)
    (h5 : regs.getD 5 [] = List.replicate (2 * T + m) true)
    (h6 : regs.getD 6 [] = List.replicate (clW m T) true)
    (h7 : regs.getD 7 [] = List.replicate (clStride pTarget m T) true) :
    EmitAppends (emitRowStepBodyBlock pTarget) (clRowStepCost pTarget * (F + OutMax + 10) ^ 4)
      F OutMax (fun _ => conjStream (clRowStepConstraints pTarget m T t)) (fun z => z = regs) := by
  intro p base exits r' out M hr' hF hOut h; cases hr'
  let S := F + OutMax + 10; let N := clVarCount pTarget m T
  let R := clStride pTarget m T; let rb := m + t * R
  let emitRB := (emitLen8 1).seq (forResetBlock 7 (emitNot8 2))
  have h10 : 10 ≤ S := by dsimp only [S]; omega
  have hrb_lt : rb + R ≤ N := by
    have := Nat.mul_le_mul_right R (show t + 1 ≤ T + 1 by omega)
    rw [Nat.succ_mul] at this; dsimp only [rb, R, N, clVarCount] at this ⊢; omega
  have hRB_pos : 0 < emitRB.len := Nat.add_pos_left (emitLen8_len_pos 1) _
  have hRB_of : ∀ {je : Nat} (r' : List Word), r'.length = 8 →
      (∀ j, j ≠ je → r'.getD j [] = regs.getD j []) → je ≠ 1 → je ≠ 2 → je ≠ 7 →
      EmitAppends emitRB (80 * S ^ 3) F OutMax (fun _ => List.replicate rb true) (fun z => z = r') :=
    fun r' hr8 hoth hn1 hn2 hn7 p' b' ex' r'' o' M' hr'' hF'' hOut'' hi' => by
      cases hr''
      exact emitRowBaseT_exec hi' r' o' M' F OutMax m t R hr8 (by rw [hoth 1 hn1.symm, h1])
        (by rw [hoth 2 hn2.symm, h2t]) (by rw [hoth 7 hn7.symm, h7]) hF''
        (by simpa only [List.length_replicate] using hOut'')
  have hRB0 := hRB_of (je := 0) regs h8 (fun _ _ => rfl) (by decide) (by decide) (by decide)
  have hCS : ∀ (s : Nat), s ≤ 2 → EmitAppends (emitCurSymBlock emitRB pTarget s)
      (clCurSymCost pTarget * S ^ 4) F OutMax
      (fun _ => conjStream [clCurSymConstraint pTarget m T rb s]) (fun z => z = regs) :=
    fun s hs p' b' ex' r'' o' M' hr'' hF'' hOut'' hi' => by
      cases hr''
      exact emitCurSymBlock_exec pTarget s m T rb R F OutMax hs hrb_lt emitRB hRB_pos hi' regs h8
        h6 h7 hF'' o' M' (fun r' hr8 hoth => hRB_of r' hr8 hoth (by decide) (by decide) (by decide)) hOut''
  have hV0 := bEmitOf_ok (eq_len8 h8) (eq_rep h7)
    hRB_pos (passJump_len_pos 0) (passJump_len_pos 0) hRB0 nopEmit_8 nopEmit_8
  have hST := relList_Q_emit (pTarget := pTarget) (eq_len8 h8) hV0
    (cl_stepTrans_inBounds pTarget ht) (cl_stepTrans_maxOff pTarget)
    (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
  have hHZ := singleRel_Q_emit (pTarget := pTarget) (M := 34) (eq_len8 h8) hV0
    (cl_headStep_inBounds pTarget (k := 0) ht (by omega)).1
    (by dsimp only [clHeadZeroExpr, RelExpr.maxOff, iffR, disjR]; omega)
    (by dsimp only [clHeadZeroExpr, RelExpr.size, iffR, disjR]; omega)
    (by rw [show (clHeadZeroExpr pTarget).size = 33 from rfl]; decide)
  let rbAny : ∀ {je K : Nat}, je ≠ 1 → je ≠ 2 → je ≠ 7 → ∀ r', r'.length = 8 →
      (∀ j, j ≠ je → r'.getD j [] = regs.getD j []) → (r'.getD je []).length = K →
      EmitAppends emitRB (80 * S ^ 3) F OutMax (fun _ => List.replicate rb true) (fun z => z = r') :=
    fun hn1 hn2 hn7 r' hr8 hoth _ => hRB_of r' hr8 hoth hn1 hn2 hn7
  have hHM := forResetRel_Q_emit (pTarget := pTarget) (k := 5) (K := 2 * T + m) (M := 49)
    (by decide) (by decide) (clHeadMidExpr pTarget) hRB_pos (passJump_len_pos 0) (emitNot8_len_pos 5)
    (fun _ => 0) (fun k => k) regs h8 h5 h7 (fun _ hk => (cl_headStep_inBounds pTarget ht hk).2.1)
    (rbAny (by decide) (by decide) (by decide)) nopEmit_8_K (notEmit_8_K 5 (by decide))
    (by dsimp only [clHeadMidExpr, RelExpr.maxOff, iffR, disjR]; omega)
    (by dsimp only [clHeadMidExpr, RelExpr.size, iffR, disjR]; omega)
    (by rw [show (clHeadMidExpr pTarget).size = 47 from rfl]; decide)
  have hV5 := bEmitOf_ok (eq_len8 h8) (eq_rep h7) hRB_pos (passJump_len_pos 0) (emitLen8_len_pos 5)
    hRB0 nopEmit_8 (emitAppends_mono (lenEmit_8 (by decide) h8 (by rw [h5, List.length_replicate])) (by omega))
  have hHL := singleRel_Q_emit (pTarget := pTarget) (M := 34) (eq_len8 h8) hV5
    (cl_headStep_inBounds pTarget (k := 0) ht (by omega)).2.2
    (by dsimp only [clHeadLastExpr, RelExpr.maxOff, iffR, disjR]; omega)
    (by dsimp only [clHeadLastExpr, RelExpr.size, iffR, disjR]; omega)
    (by rw [show (clHeadLastExpr pTarget).size = 33 from rfl]; decide)
  have hSC := forResetRelList_Q_emit (pTarget := pTarget) (k := 6) (K := clW m T) (by decide) (by decide)
    (clSymCellExprs pTarget) hRB_pos (passJump_len_pos 0) (emitNot8_len_pos 6) (fun _ => 0) (fun j => j)
    regs h8 h6 h7 (fun _ hc => cl_symCell_inBounds pTarget ht hc)
    (rbAny (by decide) (by decide) (by decide)) nopEmit_8_K (notEmit_8_K 6 (by decide))
    (fun e he => by
      simp only [clSymCellExprs, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with ⟨s, hs, rfl⟩; have : s ≤ 2 := by rcases hs with rfl | rfl | rfl <;> omega
      dsimp only [RelExpr.maxOff, iffR, disjR]; omega) (List.cons_ne_nil _ _)
  have hAll := emitAppends_seq (emitCurSymBlock_len_pos _ _ _) (Nat.add_pos_left (emitCurSymBlock_len_pos _ _ _) _)
    (hCS 0 (by decide)) (emitAppends_seq (emitCurSymBlock_len_pos _ _ _)
      (Nat.add_pos_left (emitCurSymBlock_len_pos _ _ _) _) (hCS 1 (by decide))
      (emitAppends_seq (emitCurSymBlock_len_pos _ _ _) (Nat.add_pos_left (emitRelListBlock_len_pos _ _) _)
        (hCS 2 (by decide)) (emitAppends_seq (emitRelListBlock_len_pos _ _)
          (Nat.add_pos_left (Nat.add_pos_left (appendOut8_len_pos _) _) _) hST
          (emitAppends_seq (Nat.add_pos_left (appendOut8_len_pos _) _)
            (Nat.add_pos_left (forResetBlock_len_pos 5 _) _) hHZ
            (emitAppends_seq (forResetBlock_len_pos 5 _)
              (Nat.add_pos_left (Nat.add_pos_left (appendOut8_len_pos _) _) _) hHM
              (emitAppends_seq (Nat.add_pos_left (appendOut8_len_pos _) _)
                (forResetBlock_len_pos 6 _) hHL hSC))))))
  have hstr : (fun _ : List Word => conjStream [clCurSymConstraint pTarget m T rb 0] ++
      (conjStream [clCurSymConstraint pTarget m T rb 1] ++
        (conjStream [clCurSymConstraint pTarget m T rb 2] ++
          (conjStream ((clStepTransExprs pTarget).map (RelExpr.toFormula N rb R 0 0)) ++
            (conjStream [(clHeadZeroExpr pTarget).toFormula N rb R 0 0] ++
              (conjStream ((List.range (2 * T + m)).map fun c =>
                (clHeadMidExpr pTarget).toFormula N rb R 0 c) ++
                (conjStream [(clHeadLastExpr pTarget).toFormula N rb R 0 (2 * T + m)] ++
                  conjStream ((List.range (clW m T)).flatMap fun c =>
                    (clSymCellExprs pTarget).map (RelExpr.toFormula N rb R 0 c))))))))) =
      fun _ => conjStream (clRowStepConstraints pTarget m T t) := by
    funext _; dsimp only [N, R, rb]
    repeat rw [← conjStream_append]
    simp only [clRowStepConstraints, List.cons_append, List.nil_append, List.append_assoc]
  rw [hstr] at hAll
  obtain ⟨t', M', ht', ex⟩ := hAll p base exits regs out M rfl hF hOut
    (by unfold emitRowStepBodyBlock at h; exact h)
  have hBnd := clRowStepCost_bnd (clQ pTarget) (clCurSymCost pTarget)
    (relListSize (clStepTransExprs pTarget) + (clStepTransExprs pTarget).length)
    (relListSize (clSymCellExprs pTarget) + (clSymCellExprs pTarget).length) (S ^ 4)
  exact ⟨t', M', Nat.le_trans ht' hBnd, ex⟩

/-- Emit the final row-`T` `curSym(T, 2)` constraint, accepting-state constraint, and closing
`truthF` bits `[false, true, false, false]`. -/
def emitFinalBlock (p : Program) : Block 1 :=
  let emitRB := (emitLen8 1).seq (forResetBlock 7 (emitLen8 2))
  (emitCurSymBlock emitRB p 2).seq
    (((appendOut8 [true, false]).seq
      (emitRelExprBlock (bEmitOf emitRB (passJump 0) (passJump 0)) (clAcceptExpr p))).seq
      (appendOut8 [false, true, false, false]))

/-- `emitFinalBlock p` has strictly positive state count. -/
@[simp] theorem emitFinalBlock_len_pos (p : Program) : 0 < (emitFinalBlock p).len := by
  unfold emitFinalBlock; exact Nat.add_pos_left (emitCurSymBlock_len_pos _ _ _) _

/-- Uniform `S^4` constant bounding `emitFinalBlock p`. -/
def clFinalCost (p : Program) : Nat :=
  clCurSymCost p + ((clAcceptExpr p).size + 2) * (3 * clQ p + 210) + 60

private theorem emitFinalBlock_exec (pTarget : Program) (m T F OutMax : Nat)
    (regs : List Word) (h8 : regs.length = 8)
    (h1 : regs.getD 1 [] = List.replicate m true)
    (h2 : regs.getD 2 [] = List.replicate T true)
    (h6 : regs.getD 6 [] = List.replicate (clW m T) true)
    (h7 : regs.getD 7 [] = List.replicate (clStride pTarget m T) true) :
    EmitAppends (emitFinalBlock pTarget) (clFinalCost pTarget * (F + OutMax + 10) ^ 4) F OutMax
      (fun _ => conjStream [clCurSymConstraint pTarget m T (m + T * clStride pTarget m T) 2,
        (clAcceptExpr pTarget).toFormula (clVarCount pTarget m T)
          (m + T * clStride pTarget m T) (clStride pTarget m T) 0 0] ++ [false, true, false, false])
      (fun z => z = regs) := by
  intro p base exits r' out M hr' hF hOut h; cases hr'
  let S := F + OutMax + 10; let N := clVarCount pTarget m T
  let R := clStride pTarget m T; let rb := m + T * R
  let emitRB := (emitLen8 1).seq (forResetBlock 7 (emitLen8 2))
  have h10 : 10 ≤ S := by dsimp only [S]; omega
  have hS1 : S ≤ S ^ 3 := Nat.le_trans (s_le_sq h10) (s_sq_le_cube h10)
  have hS3 : S ^ 3 ≤ S ^ 4 := s_cube_le_four h10
  have hRB_pos : 0 < emitRB.len := Nat.add_pos_left (emitLen8_len_pos 1) _
  have hrb_lt : rb + R ≤ N := by
    dsimp only [rb, R, N, clVarCount]; rw [Nat.add_mul, Nat.one_mul]; omega
  have hRB_of : ∀ {je : Nat} (r' : List Word), r'.length = 8 →
      (∀ j, j ≠ je → r'.getD j [] = regs.getD j []) → je ≠ 1 → je ≠ 2 → je ≠ 7 →
      EmitAppends emitRB (80 * S ^ 3) F OutMax (fun _ => List.replicate rb true) (fun z => z = r') :=
    fun r' hr8 hoth hn1 hn2 hn7 p' b' ex' r'' o' M' hr'' hF'' hOut'' hi' => by
      cases hr''
      exact emitRowBaseEnd_exec hi' r' o' M' F OutMax m T R hr8 (by rw [hoth 1 hn1.symm, h1])
        (by rw [hoth 2 hn2.symm, h2]) (by rw [hoth 7 hn7.symm, h7]) hF''
        (by simpa only [List.length_replicate] using hOut'')
  have hCS : EmitAppends (emitCurSymBlock emitRB pTarget 2) (clCurSymCost pTarget * S ^ 4)
      F OutMax (fun _ => conjStream [clCurSymConstraint pTarget m T rb 2]) (fun z => z = regs) :=
    fun p' b' ex' r'' o' M' hr'' hF'' hOut'' hi' => by
      cases hr''
      exact emitCurSymBlock_exec pTarget 2 m T rb R F OutMax (le_refl 2) hrb_lt emitRB hRB_pos hi'
        regs h8 h6 h7 hF'' o' M' (fun r' hr8 hoth => hRB_of r' hr8 hoth (by decide) (by decide) (by decide))
        hOut''
  have hV := bEmitOf_ok (eq_len8 h8) (eq_rep h7) hRB_pos (passJump_len_pos 0) (passJump_len_pos 0)
    (hRB_of (je := 0) regs h8 (fun _ _ => rfl) (by decide) (by decide) (by decide)) nopEmit_8 nopEmit_8
  have hAcc := singleRel_Q_emit (pTarget := pTarget) (M := (clAcceptExpr pTarget).size + 2)
    (eq_len8 h8) hV (cl_accept_inBounds pTarget m T) (cl_accept_maxOff pTarget)
    (by dsimp only [clAcceptExpr, RelExpr.size]; omega) (by omega)
  have hTail := emitAppends_mono (appendOut8_exec_S [false, true, false, false] F OutMax (eq_len8 h8))
    (Nat.le_trans (Nat.mul_le_mul_right S (by decide))
      (Nat.mul_le_mul (by decide : 16 ≤ 60) (Nat.le_trans hS1 hS3)))
  have hAll := emitAppends_seq (emitCurSymBlock_len_pos _ _ _)
    (Nat.add_pos_left (Nat.add_pos_left (appendOut8_len_pos _) _) _) hCS
    (emitAppends_seq (Nat.add_pos_left (appendOut8_len_pos _) _) (appendOut8_len_pos _) hAcc hTail)
  obtain ⟨t, M', ht, ex⟩ := hAll p base exits regs out M rfl hF
    (by simpa only [conjStream, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.append_assoc] using hOut) (by unfold emitFinalBlock at h; exact h)
  have hBnd : clCurSymCost pTarget * S ^ 4 +
      (((clAcceptExpr pTarget).size + 2) * (3 * clQ pTarget + 210) * S ^ 4 + 60 * S ^ 4) =
      clFinalCost pTarget * S ^ 4 := by
    dsimp only [clFinalCost]
    rw [Nat.add_mul (clCurSymCost pTarget + ((clAcceptExpr pTarget).size + 2) * (3 * clQ pTarget + 210)) 60,
      Nat.add_mul (clCurSymCost pTarget), Nat.add_assoc]
  exact ⟨t, M', hBnd ▸ ht, by simpa only [conjStream, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.append_assoc] using ex⟩

/-- Complete 8-register Cook–Levin emitter transforming `clSetupRegs p T xs ++ [[]]` into
`clSetupRegs p T xs ++ [encodeFormula (clFormula p m T)]`. -/
def clEmitBodyBlock (p : Program) : Block 1 :=
  emitUnaryNBlock.seq ((emitInitBlock p).seq ((forResetBlock 2 (emitRowStepBodyBlock p)).seq (emitFinalBlock p)))

/-- `clEmitBodyBlock p` has strictly positive state count. -/
@[simp] theorem clEmitBodyBlock_len_pos (p : Program) : 0 < (clEmitBodyBlock p).len := by
  unfold clEmitBodyBlock; exact Nat.add_pos_left emitUnaryNBlock_len_pos _

/-- Uniform `S^5` constant bounding `clEmitBodyBlock p`. -/
def clEmitBodyCost (p : Program) : Nat :=
  200 + clInitCost p + (2 * clRowStepCost p + 30) + clFinalCost p

/-- Step-bounded execution specification for `clEmitBodyBlock pTarget`: appends
`encodeFormula (clFormula pTarget m T)` to `out` while preserving the `8` registers. -/
theorem clEmitBodyBlock_exec (pTarget : Program) (m T F OutMax : Nat)
    (regs : List Word) (h8 : regs.length = 8)
    (h1 : regs.getD 1 [] = List.replicate m true) (h2 : regs.getD 2 [] = List.replicate T true)
    (h3 : regs.getD 3 [] = List.replicate (T + m + 1) true) (h4 : regs.getD 4 [] = List.replicate (T + 2) true)
    (h5 : regs.getD 5 [] = List.replicate (2 * T + m) true) (h6 : regs.getD 6 [] = List.replicate (clW m T) true)
    (h7 : regs.getD 7 [] = List.replicate (clStride pTarget m T) true) :
    EmitAppends (clEmitBodyBlock pTarget) (clEmitBodyCost pTarget * (F + OutMax + 10) ^ 5) F OutMax
      (fun _ => SATCertificate.encodeFormula (clFormula pTarget m T)) (fun z => z = regs) := by
  intro p base exits r' out M hr' hF hOut h; cases hr'
  let S := F + OutMax + 10
  have h10 : 10 ≤ S := by dsimp only [S]; omega
  have hS35 : S ^ 3 ≤ S ^ 5 := Nat.pow_le_pow_right (by omega) (by decide)
  have hS45 : S ^ 4 ≤ S ^ 5 := Nat.pow_le_pow_right (by omega) (by decide)
  have hU := emitAppends_mono (emitUnaryNBlock_exec regs h8 h1 h2 h7 rfl) (Nat.mul_le_mul_left 200 hS35)
  have hI := emitAppends_mono (emitInitBlock_exec pTarget m T F OutMax regs h8 h1 h2 h3 h4 h7)
    (Nat.mul_le_mul_left _ hS45)
  have hF_b := emitAppends_mono (emitFinalBlock_exec pTarget m T F OutMax regs h8 h1 h2 h6 h7)
    (Nat.mul_le_mul_left _ hS45)
  have hRows : EmitAppends (forResetBlock 2 (emitRowStepBodyBlock pTarget))
      ((2 * clRowStepCost pTarget + 30) * S ^ 5) F OutMax
      (fun _ => conjStream ((List.range T).flatMap (clRowStepConstraints pTarget m T))) (fun z => z = regs) := by
    intro p' b' ex' r'' o' M' hr'' hF'' hOut'' hi'; cases hr''
    have hrep2 : regs[2]'(by omega) = List.replicate T true := by
      simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show 2 < regs.length by omega),
        Option.getD_some] using h2
    obtain ⟨t', M'', ht', ex'⟩ := forResetEmit_exec 2 T F OutMax (clRowStepCost pTarget * S ^ 4)
      (by decide) (emitRowStepBodyBlock_len_pos pTarget) hi' regs h8 (by simpa only [h8] using hrep2)
      (fun t => conjStream (clRowStepConstraints pTarget m T t)) o' M' hF''
      (by rw [← conjStream_flatMap]; exact hOut'')
      (fun r3 cOut Mb bs exs hkr t hr3 hother _ hnot ht hFr3 hOutr3 hib => by
        have hnot' : (r3.getD 2 []).countP not = t := by
          simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkr, Option.getD_some] using hnot
        exact emitRowStepBodyBlock_exec pTarget m T t F OutMax ht r3 hr3
          (by rw [hother 1 (by decide), h1]) hnot' (by rw [hother 5 (by decide), h5])
          (by rw [hother 6 (by decide), h6]) (by rw [hother 7 (by decide), h7])
          p' bs exs r3 cOut Mb rfl hFr3 hOutr3 hib)
    rw [← conjStream_flatMap] at ex'
    exact ⟨t', M'', Nat.le_trans ht' (forResetBound_le_pow (by decide : 3 ≤ 4) h10
      (by dsimp only [S]; omega) (reg_rep_le_F (by decide) h8 h2 hF'') le_rfl), ex'⟩
  have hAll := emitAppends_seq emitUnaryNBlock_len_pos (Nat.add_pos_left (emitInitBlock_len_pos pTarget) _) hU
    (emitAppends_seq (emitInitBlock_len_pos pTarget) (Nat.add_pos_left (forResetBlock_len_pos 2 _) _) hI
      (emitAppends_seq (forResetBlock_len_pos 2 _) (emitFinalBlock_len_pos pTarget) hRows hF_b))
  obtain ⟨t, M', ht, ex⟩ := hAll p base exits regs out M rfl hF (by
    simpa only [SATCertificate.encodeFormula, clFormula, encodeBody_bigConj, clConstraints,
      conjStream_append, List.append_assoc] using hOut) (by unfold clEmitBodyBlock at h; exact h)
  have hBnd : 200 * S ^ 5 + (clInitCost pTarget * S ^ 5 +
      ((2 * clRowStepCost pTarget + 30) * S ^ 5 + clFinalCost pTarget * S ^ 5)) =
      clEmitBodyCost pTarget * S ^ 5 := by
    dsimp only [clEmitBodyCost]
    rw [Nat.add_mul _ (clFinalCost pTarget), Nat.add_mul _ (2 * clRowStepCost pTarget + 30),
      Nat.add_mul 200, Nat.add_assoc, Nat.add_assoc]
  exact ⟨t, M', hBnd ▸ ht, by simpa only [SATCertificate.encodeFormula, clFormula, encodeBody_bigConj,
    clConstraints, conjStream_append, List.append_assoc] using ex⟩

end PNP.ClockedGSTTableauEmitter
