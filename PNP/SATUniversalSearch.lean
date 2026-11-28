import PNP.BinaryBlock
import PNP.BinaryCounter
import PNP.BinaryAssignmentEnumeration
import PNP.MovingPacketSimulator
import PNP.BinaryFramedCall
import PNP.IndexedBoolReader
import PNP.SATCertificate
import PNP.SATQuestions
import PNP.ComputableTableCompiler

/-!
# Verified Universal SAT Witness Search and Conditional Timeout Bounds

This module compiles the finite dovetailed verified-search and self-reduction
algorithm of `PNP.FiniteSearch` into an explicit physical `BinaryMachine.Program`
(`universalWitnessSearchProgram`, code `universalSearchCode`) over the unchanged
numerical machine enumeration, together with the parameterized polynomial-stage
cutoff family (`timeoutSearchProgram`, code `timeoutSearchCode`).

**Modeling boundaries:** Ordinary `P = NP`, `P ≠ NP`, and the arithmetic provability
questions `OrdinaryQ1`–`OrdinaryQ4` of `PNP.SATQuestions` remain open; none is assumed
or claimed unconditionally here. External positive-instance runtime bounds derived from
a supplied `satCert` witness (`universalSearch_poly_positive_of_satCert`) and total
correctness under an explicit dominating cutoff `(c_bound, k_bound)`
(`timeoutSearch_total_correct_of_dominates`) are kept explicitly separate from the
parameterless object-level `Peano` implication
`Peano ⊢ satExists 🡒 satPolytime/[↑universalSearchCode]` (`UniversalSearchConditionalPolyPA`).
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.SATUniversalSearch

open PNP.BinaryMachine PNP.BinarySubroutineComposition PNP.BinaryBlock
open PNP.ClockedSearch PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.SATQuestions
open PNP.ComputableTableCompiler PNP.MovingPacketSimulator

private theorem mul_const_pow_succ (c x k : Nat) : x * (c * x ^ k) = c * x ^ (k + 1) := by
  rw [Nat.pow_succ]; ring
private theorem mul_const_sq (c x : Nat) : x * (c * x) = c * x ^ 2 := by ring
private theorem mul_lin_sq (a b x : Nat) : (a * x) * (b * x) = (a * b) * x ^ 2 := by ring
private theorem mul_const_sq_mul (c x y : Nat) : x * (c * (x * y)) = c * (x ^ 2 * y) := by ring
private theorem step_mul_add (c k d : Nat) : c + (k * c + d) = (k + 1) * c + d := by ring
private theorem step_mul_zero (c k : Nat) : c + k * c = (k + 1) * c := by ring
private theorem le_sq {x : Nat} : x ≤ x ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_self x
private theorem mul_le_sq {c x : Nat} (h : c ≤ x) : c * x ≤ x ^ 2 := by
  rw [Nat.pow_two]; exact Nat.mul_le_mul_right x h
private theorem le_pow_of_pos {x k : Nat} (hx : 1 ≤ x) (hk : 1 ≤ k) : x ≤ x ^ k := by
  simpa only [Nat.pow_one] using Nat.pow_le_pow_right hx hk
private theorem olp {n x : Nat} (h : 1 ≤ x) : 1 ≤ x ^ n := Nat.one_le_pow n x h
private theorem mul_le_c_sq {a b c S : Nat} (ha : a ≤ S) (hb : b ≤ c * S) : a * b ≤ c * S ^ 2 := by
  rw [← mul_const_sq c S]; exact Nat.mul_le_mul ha hb
private theorem mul_le_ab_sq {a b c d S : Nat} (ha : a ≤ c * S) (hb : b ≤ d * S) :
    a * b ≤ (c * d) * S ^ 2 := by
  rw [← mul_lin_sq c d S]; exact Nat.mul_le_mul ha hb
private theorem sq_le_mul_sq {a c S : Nat} (h : a ≤ c * S) : a ^ 2 ≤ c ^ 2 * S ^ 2 := by
  rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left h 2
private theorem sl {m : Nat} {B₁ : Block 1} {B₂ : Block (m + 1)} {p : Program}
    {base : Nat} {exits : Fin (m + 1) → Nat} (h : Installed (B₁.seq B₂) p base exits) :
    Installed B₁ p base (exits1 (entry B₂ (base + B₁.len) exits)) :=
  h.seq_left (Or.inl (Nat.succ_pos m))
private theorem s2p {m : Nat} {B : Block 2} {C₀ C₁ : Block (m + 1)} {p : Program}
    {base : Nat} {exits : Fin (m + 1) → Nat} (h : Installed (B.seq2 C₀ C₁) p base exits) :
    Installed B p base (exits2 (entry C₀ (base + B.len) exits) (entry C₁ (base + B.len + C₀.len) exits)) ∧
    Installed C₀ p (base + B.len) exits ∧ Installed C₁ p (base + B.len + C₀.len) exits :=
  h.seq2_parts (Or.inl (Nat.succ_pos m)) (Or.inl (Nat.succ_pos m))
private theorem seq_len_pos {k} {A : Block 1} {B : Block k} (h : 0 < A.len) :
    0 < (A.seq B).len := Nat.add_pos_left h _
private theorem seq_len_pos_r {k} {A : Block 1} {B : Block k} (h : 0 < B.len) :
    0 < (A.seq B).len := Nat.add_pos_right _ h
private theorem seq2_len_pos {k} {B : Block 2} {C₀ C₁ : Block k} (h : 0 < B.len) :
    0 < (B.seq2 C₀ C₁).len := Nat.add_pos_left (Nat.add_pos_left h _) _
private theorem retarget_len_pos {k m} {B : Block k} {f : Fin k → Fin m} (h : 0 < B.len) :
    0 < (B.retarget f).len := h
private theorem loop_len_pos {B : Block 2} (h : 0 < B.len) :
    0 < (Block.loop B).len := h
private theorem atom_len_pos (op : Nat) : 0 < (Block.atom op).len := Nat.zero_lt_one
private theorem branch3_len_pos (r0 r1 r2 : Fin 3 × Nat) :
    0 < (Block.branch3 r0 r1 r2).len := Nat.zero_lt_one
private theorem haltBool_len_pos (b : Bool) : 0 < (Block.haltBool b).len := Nat.zero_lt_two
private theorem mk_len_pos {k n : Nat} {r hr} (h : 0 < n) : 0 < (Block.mk (k := k) n r hr).len := h
private theorem len_pos_of_eq {k} {A B : Block k} (h : A = B) (hp : 0 < B.len) : 0 < A.len := h ▸ hp
private theorem entry_nop_retarget {m} (f : Fin 1 → Fin (m + 1)) (b : Nat) (e : Fin (m + 1) → Nat) :
    entry (Block.nop.retarget f) b e = e 0 := by
  simp only [entry, Block.retarget_len, Block.nop_len, ↓reduceIte, Nat.succ_pos]; rfl
open Lean Meta Elab Tactic in
private partial def runLenPos (g : MVarId) (fuel : Nat := 40) : MetaM Unit := do
  if fuel == 0 then throwError "len_pos"
  if (← withReducible <| g.assumptionCore) then return
  let ty := (← instantiateMVars (← g.getType)).consumeMData
  let some (_, _, rhs) := ty.lt? | throwError "len_pos"
  let rhs := rhs.consumeMData
  if !rhs.isAppOfArity ``Block.len 2 then
    if (← try let _ ← g.applyConst ``Nat.zero_lt_succ; pure true catch _ => pure false) then return
    throwError "len_pos: {rhs}"
  let k := rhs.getAppArgs[0]!
  let b := rhs.appArg!.consumeMData
  let fn := b.getAppFn.consumeMData
  let lookup (nm : Name) : MetaM (Option Name) := do
    let env ← getEnv
    return if env.contains nm then some nm else let p := mkPrivateName env nm; if env.contains p then some p else none
  let stepTo (b0 : Expr) : MetaM Unit := do
    let mut b' := b0.consumeMData
    while b'.isLet do b' := (b'.letBody!.instantiate1 b'.letValue!).consumeMData
    let some lpe ← lookup `PNP.SATUniversalSearch.len_pos_of_eq | throwError "len_pos"
    let ty' := mkAppN ty.getAppFn (ty.getAppArgs.set! 3 (mkApp2 rhs.getAppFn k b'))
    let g' ← g.withContext <| mkFreshExprSyntheticOpaqueMVar ty'
    let eqPf := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkApp (mkConst ``Block) k) b
    g.assign (mkApp5 (mkConst lpe) k b b' eqPf g')
    runLenPos g'.mvarId! (fuel - 1)
  let tryC (c : Name) : MetaM Bool := do
    let some r ← lookup c | return false
    let s ← saveState
    try
      for g' in (← withReducible <| g.applyConst r) do
        unless (← withReducible <| g'.assumptionCore) do runLenPos g' (fuel - 1)
      return true
    catch _ => restoreState s; return false
  if b.isLet then stepTo b; return
  if fn.isFVar then
    let some val ← g.withContext <| fn.fvarId!.getValue? | throwError "len_pos"
    stepTo (mkAppN val b.getAppArgs); return
  let some cnm := fn.constName? | throwError "len_pos"
  let direct : List Name := match cnm with
    | ``Block.seq => [`PNP.SATUniversalSearch.seq_len_pos, `PNP.SATUniversalSearch.seq_len_pos_r]
    | ``Block.seq2 => [`PNP.SATUniversalSearch.seq2_len_pos]
    | ``Block.retarget => [`PNP.SATUniversalSearch.retarget_len_pos]
    | ``Block.loop => [`PNP.SATUniversalSearch.loop_len_pos]
    | ``Block.atom => [`PNP.SATUniversalSearch.atom_len_pos]
    | ``Block.branch3 => [`PNP.SATUniversalSearch.branch3_len_pos]
    | ``Block.haltBool => [`PNP.SATUniversalSearch.haltBool_len_pos]
    | ``Block.mk => [`PNP.SATUniversalSearch.mk_len_pos]
    | `PNP.SATUniversalSearch.repSeq => [`PNP.SATUniversalSearch.repSeq_len_pos]
    | _ => [cnm.appendAfter "_len_pos"]
  for d in direct do if ← tryC d then return
  if cnm.toString.endsWith ".match_1" then
    if let .reduced b' ← g.withContext <| Meta.reduceMatcher? b then stepTo b'; return
    throwError "len_pos: {cnm}"
  if cnm == ``Block.nop || cnm == `PNP.SATUniversalSearch.repSeq || cnm == ``ite || cnm == ``dite then
    throwError "len_pos: {cnm}"
  let some b' ← g.withContext <| Meta.unfoldDefinition? b | throwError "len_pos: {cnm}"
  stepTo b'
local elab "len_pos" : tactic => Lean.Elab.Tactic.liftMetaFinishingTactic fun g => runLenPos g
local elab "oring" : tactic => do
  try Lean.Meta.withConfig ({ · with zetaDelta := false }) (Lean.Elab.Tactic.evalTactic (← `(tactic| ring1)))
  catch _ => Lean.Elab.Tactic.evalTactic (← `(tactic| ring))

/-! ## Section 1: Streaming Formula Restriction, Dovetail Schedule, and Simulator Overhead -/

/-- Streaming finite-state transducer states for `restrictBody b`:
`0` = start of token,
`1` = saw `0` (`false`),
`2` = saw `1` (`true`),
`3` = saw `11`,
`4` = saw `111` (first bit of variable unary index),
`5` = copying remaining unary bits of `.var (j + 1)`,
`6` = dead error state. -/
def restrictStep (b : Bool) (ph : Nat) (bit : Bool) : Nat × Word :=
  match ph with
  | 0 => if bit then (2, []) else (1, [])
  | 1 => if bit then (0, [false, true]) else (0, [false, false])
  | 2 => if bit then (3, []) else (0, [true, false])
  | 3 => if bit then (4, []) else (6, [])
  | 4 =>
      if bit then (5, [true, true, true])
      else if b then (0, [false, true, false, false]) else (0, [false, false])
  | 5 => if bit then (5, [true]) else (0, [false])
  | _ => (6, [])

/-- Fold step for `restrictBody b`: advances the transducer phase via `restrictStep b`
and appends the emitted bits to the output accumulator. -/
def restrictFoldStep (b : Bool) (acc : Nat × Word) (bit : Bool) : Nat × Word :=
  let r := restrictStep b acc.1 bit
  (r.1, acc.2 ++ r.2)

/-- Streams `restrictStep b` across an encoded Polish formula body from initial phase `0`,
returning `(finalPhase, restrictedBody)`. -/
def restrictBody (b : Bool) (body : Word) : Nat × Word :=
  body.foldl (restrictFoldStep b) (0, [])

/-- Copies remaining unary `true` bits of the variable-count header until the `false`
delimiter, then replaces the trailing formula body with `(restrictBody b body).2`. -/
def restrictHeader (b : Bool) : Word → Word
  | [] => []
  | false :: body => false :: (restrictBody b body).2
  | true :: more => true :: restrictHeader b more

/-- Bit-level restriction of an encoded formula `unary (n + 1) ++ body`:
drops one leading `true` from the arity header and streams `restrictBody b`
across the Polish body after the header's `false` delimiter. -/
def restrictWord (b : Bool) : Word → Word
  | [] => []
  | false :: rest => false :: (restrictBody b rest).2
  | true :: rest => restrictHeader b rest

private theorem foldl_restrictStep_phase5 (b : Bool) (j : Nat) (acc rest : Word) :
    (List.replicate j true ++ false :: rest).foldl (restrictFoldStep b) (5, acc) =
      rest.foldl (restrictFoldStep b) (0, acc ++ unary j) := by
  induction j generalizing acc with
  | zero => simp [restrictFoldStep, restrictStep, unary]
  | succ j ih =>
      simpa [List.replicate_succ, restrictFoldStep, restrictStep, unary, List.append_assoc] using
        ih (acc ++ [true])

private theorem foldl_restrictStep_encodeBody {m : Nat} (f : Formula (m + 1)) (b : Bool) :
    ∀ (acc rest : Word),
      (encodeBody f ++ rest).foldl (restrictFoldStep b) (0, acc) =
        rest.foldl (restrictFoldStep b) (0, acc ++ encodeBody (f.restrict b)) := by
  induction f with
  | falsum =>
      intro acc rest
      simp [encodeBody, Formula.restrict, restrictFoldStep, restrictStep, List.append_assoc]
  | neg g ih =>
      intro acc rest
      simpa [encodeBody, Formula.restrict, restrictFoldStep, restrictStep, List.append_assoc] using
        ih (acc ++ [false, true]) rest
  | conj g₁ g₂ ih₁ ih₂ =>
      intro acc rest
      simp only [encodeBody, Formula.restrict, List.cons_append, List.nil_append,
        List.append_assoc, List.foldl_cons, restrictFoldStep, restrictStep, ↓reduceIte,
        Bool.false_eq_true]
      rw [ih₁ (acc ++ [true, false]) (encodeBody g₂ ++ rest), ih₂ _ rest]
      simp [List.append_assoc]
  | var i =>
      refine Fin.cases ?_ (fun j => ?_) i
      · intro acc rest
        cases b <;>
          simp [encodeBody, unary, Formula.restrict, restrictFoldStep, restrictStep, List.append_assoc]
      · intro acc rest
        simpa [encodeBody, unary, Formula.restrict, List.replicate_succ, restrictFoldStep,
          restrictStep, List.append_assoc] using
          foldl_restrictStep_phase5 b j.val (acc ++ [true, true, true]) rest

/-- Streaming `restrictBody b` over `encodeBody f` returns to phase `0` and produces
exactly `encodeBody (f.restrict b)`. -/
theorem restrictBody_encodeBody {m : Nat} (f : Formula (m + 1)) (b : Bool) :
    restrictBody b (encodeBody f) = (0, encodeBody (f.restrict b)) := by
  have h := foldl_restrictStep_encodeBody f b [] []
  simpa [restrictBody] using h

/-- Bit-level restriction `restrictWord b` commutes with `encodeFormula` on every
formula `f : Formula (m + 1)`. -/
theorem restrictWord_encodeFormula {m : Nat} (f : Formula (m + 1)) (b : Bool) :
    restrictWord b (encodeFormula f) = encodeFormula (f.restrict b) := by
  have hsplit : ∀ (k : Nat) (body : Word),
      restrictHeader b (List.replicate k true ++ false :: body) =
        List.replicate k true ++ false :: (restrictBody b body).2 := by
    intro k body
    induction k with
    | zero => rfl
    | succ k ih => simp [restrictHeader, List.replicate_succ, ih]
  simp only [encodeFormula, unary, List.replicate_succ, List.cons_append, List.append_assoc,
     List.singleton_append, List.nil_append, restrictWord]
  rw [hsplit m (encodeBody f), restrictBody_encodeBody]

private def restrictPhaseSlack : Nat → Nat
  | 0 => 0
  | 1 | 2 => 1
  | 3 => 2
  | 4 => 3
  | _ => 0

/-- Restricting any word `xs` increases its bit-length by at most `2` (accounting for
a variable token rewritten to a constant token). -/
theorem restrictWord_length_le (b : Bool) (xs : Word) :
    (restrictWord b xs).length ≤ xs.length + 2 := by
  have hbody : ∀ (bs : Word) (ph : Nat) (acc : Word),
      (bs.foldl (restrictFoldStep b) (ph, acc)).2.length ≤
        acc.length + bs.length + restrictPhaseSlack ph := by
    intro bs
    induction bs with
    | nil => intro ph acc; simp
    | cons bit bs ih =>
        intro ph acc
        simp only [List.foldl_cons, restrictFoldStep, List.length_cons]
        have hstep := ih (restrictStep b ph bit).1 (acc ++ (restrictStep b ph bit).2)
        match ph with
        | 0 | 1 | 2 | 3 | 5 =>
            cases bit <;> simp [restrictStep, restrictPhaseSlack] at hstep ⊢ <;> omega
        | 4 =>
            cases bit <;> cases b <;> simp [restrictStep, restrictPhaseSlack] at hstep ⊢ <;> omega
        | k + 6 =>
            simp [restrictStep, restrictPhaseSlack] at hstep ⊢; omega
  cases xs with
  | nil => simp [restrictWord]
  | cons bit rest =>
      cases bit with
      | false =>
          have hb := hbody rest 0 []
          simp [restrictWord, restrictBody, restrictPhaseSlack] at hb ⊢
          omega
      | true =>
          have hsh : ∀ u : Word, (restrictHeader b u).length ≤ u.length + 1 := by
            intro u
            induction u with
            | nil => simp [restrictHeader]
            | cons x u ih =>
                cases x with
                | false =>
                    have hb := hbody u 0 []
                    simp [restrictHeader, restrictBody, restrictPhaseSlack] at hb ⊢
                    omega
                | true => simp [restrictHeader]; omega
          have := hsh rest
          simp [restrictWord]; omega

/-- Clocked Boolean candidate induced by program code `e` at step budget `s`. -/
def simCandidate (e s : Nat) : Candidate :=
  fun _ g => decide (BinaryMachine.evalCode e (encodeFormula g) s = some true)

/-- Search stream mapping `(e, n, f, s)` to the `n`-step self-reduced assignment
extracted from `simCandidate e s`. -/
def simStream (e : Nat) : SearchStream :=
  fun _ f s => some (FiniteSearch.extract (simCandidate e s) f)

/-- Unfolding of `FiniteSearch.verifiedAt (simStream e) f s` as direct evaluation of
`f` on the self-reduced assignment extracted from `simCandidate e s`. -/
@[simp] theorem verifiedAt_simStream {n : Nat} (e s : Nat) (f : Formula n) :
    FiniteSearch.verifiedAt (simStream e) f s =
      f.eval (FiniteSearch.extract (simCandidate e s) f) := rfl

/-- Soundness of dovetailed self-reduction: if `FiniteSearch.dovetail simStream stage f`
returns `true`, then `f` is genuinely satisfiable. -/
theorem dovetail_simStream_sound {n : Nat} (stage : Nat) (f : Formula n)
    (h : FiniteSearch.dovetail simStream stage f = true) :
    FiniteSearch.Satisfiable f :=
  FiniteSearch.dovetail_sound simStream stage f h

/-- Every query formula visited during `FiniteSearch.extract` has strictly smaller
or equal encoded bit-length than the root formula `f`. -/
theorem extract_complete_of_bounded_correct {n : Nat} (d : Candidate)
    (f : Formula n)
    (hcorr : ∀ (m : Nat) (g : Formula m),
      (encodeFormula g).length ≤ (encodeFormula f).length → d m g = FiniteSearch.sat g)
    (hf : FiniteSearch.sat f = true) :
    f.eval (FiniteSearch.extract d f) = true := by
  induction n with
  | zero => exact hf
  | succ n ih =>
      have hlenF : (encodeFormula (f.restrict false)).length < (encodeFormula f).length :=
        encodeFormula_restrict_length_lt f false
      have hlenT : (encodeFormula (f.restrict true)).length < (encodeFormula f).length :=
        encodeFormula_restrict_length_lt f true
      have hd0 : d n (f.restrict false) = FiniteSearch.sat (f.restrict false) :=
        hcorr n (f.restrict false) (Nat.le_of_lt hlenF)
      by_cases h : d n (f.restrict false) = true
      · simp only [FiniteSearch.extract, h, ↓reduceIte, ← Formula.eval_restrict]
        exact ih (f.restrict false)
          (fun m g hg => hcorr m g (Nat.le_trans hg (Nat.le_of_lt hlenF)))
          (hd0 ▸ h)
      · have hfalse : FiniteSearch.sat (f.restrict false) = false := by
          cases hb : FiniteSearch.sat (f.restrict false) with
          | false => rfl
          | true => exact False.elim (h (hd0.trans hb))
        have htrue : FiniteSearch.sat (f.restrict true) = true := by
          simpa [FiniteSearch.sat, hfalse] using hf
        simp only [FiniteSearch.extract, h, Bool.false_eq_true, ite_false, ← Formula.eval_restrict]
        exact ih (f.restrict true)
          (fun m g hg => hcorr m g (Nat.le_trans hg (Nat.le_of_lt hlenT)))
          htrue

/-- Fuel monotonicity for `BinaryMachine.evalCode`: once program `e` halts with `some b`
within `t₁` steps, it yields the same `some b` at every larger budget `t₂ ≥ t₁`. -/
theorem evalCode_mono {e : Nat} {x : Word} {t₁ t₂ : Nat} {b : Bool}
    (hle : t₁ ≤ t₂) (h : BinaryMachine.evalCode e x t₁ = some b) :
    BinaryMachine.evalCode e x t₂ = some b := by
  obtain ⟨t, ht, final, hex, ho⟩ := (BinaryMachine.evaluate_spec (decodeProgram e) x t₁ b).mp h
  exact (BinaryMachine.evaluate_spec (decodeProgram e) x t₂ b).mpr ⟨t, Nat.le_trans ht hle, final, hex, ho⟩

/-- If `(e, c, k)` satisfies `satCert` on `Nat`, then for every satisfiable `f`
and every step budget `s ≥ c * ((encodeFormula f).length + 1) ^ k`, self-reduction
with `simCandidate e s` extracts a genuine satisfying assignment. -/
theorem simStream_verified_of_satCert {n : Nat} {e c k s : Nat} (f : Formula n)
    (hcert : satCert.Evalb (M := Nat) ![PNP.CodedClockedFamily.index e c k])
    (hs : c * ((encodeFormula f).length + 1) ^ k ≤ s)
    (hf : FiniteSearch.sat f = true) :
    FiniteSearch.verifiedAt (simStream e) f s = true := by
  rw [verifiedAt_simStream]
  apply extract_complete_of_bounded_correct (simCandidate e s) f _ hf
  intro m g hlen
  have hg_cert := (satCert_pack_nat_iff e c k).mp hcert (encodeFormula g)
  rw [satWord_encodeFormula] at hg_cert
  have hbudget : c * ((encodeFormula g).length + 1) ^ k ≤ s :=
    Nat.le_trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) k)) hs
  have heval : BinaryMachine.evalCode e (encodeFormula g) s = some (FiniteSearch.sat g) :=
    evalCode_mono hbudget hg_cert
  simp [simCandidate, heval]

/-- Instantiation of `FiniteSearch.timeout_correct` to `dovetail`: any stage limit
strictly dominating `max e (c * (|encodeFormula f| + 1) ^ k)` for a valid SAT
certificate `(e, c, k)` decides `sat f` accurately on both positive and negative inputs. -/
theorem dovetail_timeout_correct_of_satCert {n : Nat} {e c k limit : Nat} (f : Formula n)
    (hcert : satCert.Evalb (M := Nat) ![PNP.CodedClockedFamily.index e c k])
    (hdom : max e (c * ((encodeFormula f).length + 1) ^ k) < limit) :
    FiniteSearch.dovetail simStream limit f = FiniteSearch.sat f := by
  cases hsat : FiniteSearch.sat f with
  | false =>
      cases hd : FiniteSearch.dovetail simStream limit f with
      | false => rfl
      | true =>
          have := (FiniteSearch.sat_iff_satisfiable f).mpr (dovetail_simStream_sound limit f hd)
          simp [hsat] at this
  | true =>
      let t₀ := c * ((encodeFormula f).length + 1) ^ k
      have he : e < limit := Nat.lt_of_le_of_lt (Nat.le_max_left ..) hdom
      have ht : t₀ < limit := Nat.lt_of_le_of_lt (Nat.le_max_right ..) hdom
      exact FiniteSearch.dovetail_complete simStream e t₀ limit f he ht
        (simStream_verified_of_satCert f hcert (Nat.le_refl _) hsat)

/-- Uniform degree-5 polynomial step budget dominating `MovingPacketCandidate.budget`
for every program `e ≤ s` simulated for `s` steps with binary counter width `s + 1`. -/
def simStepBudget (s : Nat) : Nat := 66000 * (s + 1) ^ 5

/-- Whenever `e ≤ s` and `t ≤ s`, `MovingPacketCandidate.budget e (4 * e + 2) (s + 1) t`
is dominated by the uniform degree-5 bound `simStepBudget s`. -/
theorem movingPacket_budget_raw_le_simStepBudget {e t s : Nat} (he : e ≤ s) (ht : t ≤ s) :
    PNP.MovingPacketCandidate.budget e (4 * e + 2) (s + 1) t ≤ simStepBudget s := by
  dsimp only [PNP.MovingPacketCandidate.budget, simStepBudget]
  set N := s + 1
  have hN1 : 1 ≤ N := Nat.succ_pos s
  have hpow4 : (2 * e + 4) ^ 4 ≤ 256 * N ^ 4 := by
    simpa [Nat.mul_pow] using Nat.pow_le_pow_left (show 2 * e + 4 ≤ 4 * N by omega) 4
  have hN4 : N ≤ N ^ 4 := by simpa using Nat.pow_le_pow_right hN1 (by decide : 1 ≤ 4)
  have h1N4 : 1 ≤ N ^ 4 := Nat.pow_pos hN1
  have hinner : 256 * (2 * e + 4) ^ 4 + 7 * (e + (4 * e + 2) + 6) + 9 * N + 31 ≤ 66000 * N ^ 4 := by omega
  calc (t + 1) * (256 * (2 * e + 4) ^ 4 + 7 * (e + (4 * e + 2) + 6) + 9 * N + 31)
      ≤ N * (66000 * N ^ 4) := Nat.mul_le_mul (by omega) hinner
    _ = 66000 * N ^ 5 := mul_const_pow_succ 66000 N 4

/-- Specialization of `movingPacket_budget_raw_le_simStepBudget` when `fuel` is an
`(s + 1)`-bit counter representing `s`. -/
theorem movingPacket_budget_le_simStepBudget {e s : Nat} {fuel : Word}
    (he : e ≤ s) (hw : fuel.length = s + 1) (hv : PNP.BinaryCounter.value fuel = s) :
    PNP.MovingPacketCandidate.budget e (4 * e + 2) fuel.length (PNP.BinaryCounter.value fuel) ≤
      simStepBudget s := by
  rw [hw, hv]; exact movingPacket_budget_raw_le_simStepBudget he le_rfl

/-- Specialization of `movingPacket_budget_raw_le_simStepBudget` when `fuel` is an
`(s + 1)`-bit counter representing any `t ≤ s`. -/
theorem movingPacket_budget_le_simStepBudget_le {e t s : Nat} {fuel : Word}
    (he : e ≤ s) (ht : t ≤ s) (hw : fuel.length = s + 1) (hv : PNP.BinaryCounter.value fuel = t) :
    PNP.MovingPacketCandidate.budget e (4 * e + 2) fuel.length (PNP.BinaryCounter.value fuel) ≤
      simStepBudget s := by
  rw [hw, hv]
  exact movingPacket_budget_raw_le_simStepBudget he ht

/-! ## Section 2: Relocatable Guarded Packet Simulation and Counted Tape-Field Blocks -/

open PNP.FramedCallLayout (blanks pairs width)

/-- Moving right onto `blanks M` shifts `a` onto the left stack, places `none` under
the head, and leaves `blanks (M - 1)` to the right. -/
@[simp] theorem right_blanks (L : List Symbol) (a : Symbol) (M : Nat) :
    right (L, a, blanks M) = (a :: L, none, blanks (M - 1)) := by
  cases M <;> rfl

/-- Prepending `none` to `blanks M` equals `blanks (M + 1)`. -/
@[simp] theorem cons_blanks (M : Nat) : none :: blanks M = blanks (M + 1) := rfl

/-- Patch empty exit rows of a standalone subroutine into `Block k`. -/
def patchPort {k : Nat} :
    List (Nat × Fin k × Nat) → (Fin k → Nat) → Nat → Option (List Instruction)
  | [], _, _ => none
  | (r, ei, op) :: rest, exits, idx =>
      if r = idx then some (constRow (exits ei) op) else patchPort rest exits idx

/-- Lifts a standalone `BinaryMachine.Program` with empty exit rows into a relocatable
`Block k` by relocating internal state targets and patching the listed exit ports. -/
def liftSub {k : Nat} (sub : Program) (ports : List (Nat × Fin k × Nat)) : Block k :=
  ⟨sub.length,
   fun base exits => (List.range sub.length).map fun idx =>
     (patchPort ports exits idx).getD ((sub[idx]?.getD []).map (relocateInstruction base)),
   fun _ _ => by simp⟩

/-- The lifted block `liftSub sub ports` has the same row count as `sub`. -/
@[simp] theorem liftSub_len {k : Nat} (sub : Program) (ports : List (Nat × Fin k × Nat)) :
    (liftSub sub ports).len = sub.length := rfl

private theorem patchPort_eq_none {k : Nat} (ports : List (Nat × Fin k × Nat))
    (exits : Fin k → Nat) (idx : Nat) (h : ∀ pt ∈ ports, pt.1 ≠ idx) :
    patchPort ports exits idx = none := by
  induction ports with
  | nil => rfl
  | cons pt rest ih =>
      rcases pt with ⟨r, ei, op⟩
      have hne : r ≠ idx := h (r, ei, op) List.mem_cons_self
      simp [patchPort, hne, ih (fun p hp => h p (List.mem_cons_of_mem _ hp))]

/-- Trace-relocation lemma for `liftSub`: any execution of `sub` that avoids the empty
exit rows translates step-for-step into an execution of the host program `p` shifted by `base`. -/
theorem liftSub_trace {k : Nat} {sub p : Program} {ports : List (Nat × Fin k × Nat)}
    {base : Nat} {exits : Fin k → Nat} {c d : Config} {t : Nat}
    (hports : ∀ pt ∈ ports, sub[pt.1]? = some [])
    (hinst : Installed (liftSub sub ports) p base exits)
    (hex : Executes (step sub) c t d) :
    Executes (step p) (shiftConfig base c) t (shiftConfig base d) := by
  induction hex with
  | refl _ => exact Executes.refl _
  | @next c c' _ _ hs _ ih =>
      obtain ⟨q', op, td', hl, hq', ha, rfl⟩ := (PNP.BinaryObservation.step_some_iff sub c c').mp hs
      have hc_lt : c.1 < sub.length := lookup_label_lt hl
      obtain ⟨row, hrow, hcell⟩ := Option.bind_eq_some_iff.mp hl
      have hpatch : patchPort ports exits c.1 = none := by
        apply patchPort_eq_none
        intro pt hmem heq
        have hemp := hports pt hmem
        rw [heq, hrow] at hemp
        injection hemp with hnil
        subst hnil
        simp at hcell
      have hsub_eq : sub[c.1] = row :=
        Option.some.inj ((List.getElem?_eq_getElem hc_lt).symm.trans hrow)
      have hp_row : p[base + c.1]? = some (row.map (relocateInstruction base)) := by
        have hr := hinst.2.2 c.1 hc_lt
        simpa [liftSub, hpatch, hc_lt, hsub_eq] using hr
      have hq_p : base + q' < p.length := by
        have := hinst.2.1; simp [liftSub] at this; omega
      have hstep_p : step p (shiftConfig base c) = some (shiftConfig base (q', td')) := by
        simp [step, shiftConfig, lookup, hp_row, hcell, relocateInstruction, hq_p, ha]
      exact Executes.next hstep_p ih

/-- Single-step exit-port lemma for `liftSub`: at a patched port row `rIdx`, the host
program performs `op` and jumps directly to `exits ei`. -/
theorem liftSub_exit {k : Nat} {sub p : Program} {ports : List (Nat × Fin k × Nat)}
    {base rIdx op : Nat} {ei : Fin k} {exits : Fin k → Nat} {td td' : TapeData}
    (hinst : Installed (liftSub sub ports) p base exits)
    (hr : rIdx < sub.length)
    (hpatch : patchPort ports exits rIdx = some (constRow (exits ei) op))
    (ha : action op td = some td') :
    Executes (step p) (base + rIdx, td) 1 (exits ei, td') := by
  have hp_row : p[base + rIdx]? = some (constRow (exits ei) op) := by
    have h := hinst.2.2 rIdx hr
    simpa [liftSub, hpatch, hr] using h
  exact Executes.next (by simp [step, lookup, hp_row, hinst.1 ei, ha]) (Executes.refl _)

/-- Relocatable `BinaryCounter` block: Exit `0` = zero (`bits = 0^w`), Exit `1` = decremented. -/
def binaryDecBlock : Block 2 :=
  liftSub (PNP.BinaryCounter.programWithExits [] []) [(7, 0, 3), (6, 1, 3)]

/-- `binaryDecBlock` occupies `8` states. -/
@[simp] theorem binaryDecBlock_len : binaryDecBlock.len = 8 := rfl
private theorem binaryDecBlock_len_pos : 0 < binaryDecBlock.len := by rw [binaryDecBlock_len]; decide

/-- Execution specification of `binaryDecBlock` on a little-endian counter field `bits`:
exits `0` unchanged if `value bits = 0`, otherwise decrements `bits` in place by `1` (preserving
length) and exits `1`, both within `4 * bits.length + 4` steps. -/
theorem binaryDecBlock_exec {p : Program} {base : Nat} {exits : Fin 2 → Nat}
    (hinst : Installed binaryDecBlock p base exits) (bits : Word) (l r : List Symbol) :
    (PNP.BinaryCounter.value bits = 0 →
      ∃ t ≤ 4 * bits.length + 4,
        Executes (step p) (base, l, none, bits.map some ++ none :: r) t
          (exits 0, l, none, bits.map some ++ none :: r)) ∧
    (0 < PNP.BinaryCounter.value bits →
      ∃ out t, t ≤ 4 * bits.length + 4 ∧ out.length = bits.length ∧
        PNP.BinaryCounter.value out + 1 = PNP.BinaryCounter.value bits ∧
        Executes (step p) (base, l, none, bits.map some ++ none :: r) t
          (exits 1, l, none, out.map some ++ none :: r)) := by
  let sub := PNP.BinaryCounter.programWithExits [] []
  have hports : ∀ pt ∈ ([(7, (0 : Fin 2), 3), (6, (1 : Fin 2), 3)] : List _),
      sub[pt.1]? = some [] := by
    rintro pt hmem
    rcases List.mem_cons.mp hmem with rfl | hmem
    · rfl
    · rcases List.mem_singleton.mp hmem with rfl; rfl
  obtain ⟨q_out, out, t, hex, ht, hw, hcases⟩ := PNP.BinaryCounter.call_spec [] [] bits l r
  have htr := liftSub_trace hports hinst hex
  simp only [PNP.BinaryCounter.field, PNP.BinaryCounter.enter, shiftConfig, Nat.add_zero] at htr
  constructor
  · intro hz
    rcases hcases with ⟨_, hpos, _⟩ | ⟨rfl, _, rfl⟩
    · omega
    · set td0 : TapeData := (l, none, out.map some ++ none :: r)
      have hexit := liftSub_exit hinst (rIdx := 7) (ei := 0) (op := 3)
        (td := td0) (td' := td0) (by decide) rfl (by simp [action, write, td0])
      exact ⟨t + 1, by omega, execComp htr hexit⟩
  · intro hpos
    rcases hcases with ⟨rfl, _, hval⟩ | ⟨_, hz, _⟩
    · set td1 : TapeData := (l, none, out.map some ++ none :: r)
      have hexit := liftSub_exit hinst (rIdx := 6) (ei := 1) (op := 3)
        (td := td1) (td' := td1) (by decide) rfl (by simp [action, write, td1])
      exact ⟨out, t + 1, by omega, hw, hval, execComp htr hexit⟩
    · omega

/-- Relocatable `IndexedBoolReader`: Exit `0` = out of range (`none`),
Exit `1` = `some false`, Exit `2` = `some true`. -/
def indexedReadBlock : Block 3 :=
  liftSub (PNP.IndexedBoolReaderCandidate.programWithExits [] [] [])
    [(27, 0, 3), (39, 1, 3), (51, 2, 3)]

/-- `indexedReadBlock` occupies `53` states. -/
@[simp] theorem indexedReadBlock_len : indexedReadBlock.len = 53 := rfl
private theorem indexedReadBlock_len_pos : 0 < indexedReadBlock.len := by rw [indexedReadBlock_len]; decide

/-- Maps an `Option Bool` outcome to a 3-way exit index: `none ↦ 0`, `some false ↦ 1`,
`some true ↦ 2`. -/
def optBoolExit : Option Bool → Fin 3
  | none => 0
  | some false => 1
  | some true => 2

/-- Execution specification of `indexedReadBlock`: reads bit `xs[i]?` using unary
index `1^i` without disturbing `L`, `1^i`, `xs`, or `R`, exiting via `optBoolExit xs[i]?` in
at most `8 * (i + 2) ^ 2 + 1` steps. -/
theorem indexedReadBlock_exec {p : Program} {base : Nat} {exits : Fin 3 → Nat}
    (hinst : Installed indexedReadBlock p base exits)
    (i : Nat) (xs : Word) (L R : List Symbol) :
    ∃ t ≤ 8 * (i + 2) ^ 2 + 1,
      Executes (step p)
        (base, L, none, List.replicate i (some true) ++ [none, none] ++ xs.map some ++ [none] ++ R)
        t
        (exits (optBoolExit xs[i]?), L, none,
          List.replicate i (some true) ++ [none, none] ++ xs.map some ++ [none] ++ R) := by
  let sub := PNP.IndexedBoolReaderCandidate.programWithExits [] [] []
  have hports : ∀ pt ∈ ([(27, (0 : Fin 3), 3), (39, (1 : Fin 3), 3), (51, (2 : Fin 3), 3)] : List _),
      sub[pt.1]? = some [] := by
    rintro pt hmem
    rcases List.mem_cons.mp hmem with rfl | hmem
    · rfl
    · rcases List.mem_cons.mp hmem with rfl | hmem
      · rfl
      · rcases List.mem_singleton.mp hmem with rfl; rfl
  have hex := PNP.IndexedBoolReader.intended_read [] [] [] i xs L R
  have hbnd := PNP.IndexedBoolReader.intended_bound i xs
  have htr := liftSub_trace hports hinst hex
  simp only [PNP.IndexedBoolReaderCandidate.initial, PNP.IndexedBoolReaderCandidate.final,
    PNP.IndexedBoolReaderCandidate.tapeData, shiftConfig, Nat.add_zero] at htr
  set td : TapeData := (L, none, List.replicate i (some true) ++ [none, none] ++ xs.map some ++ [none] ++ R)
  have hexit : Executes (step p) (base + PNP.IndexedBoolReaderCandidate.exit xs[i]?, td) 1
      (exits (optBoolExit xs[i]?), td) := by
    rcases xs[i]? with _ | false | true
    · exact liftSub_exit hinst (td := td) (td' := td) (by decide) rfl (by simp [action, write, td])
    · exact liftSub_exit hinst (td := td) (td' := td) (by decide) rfl (by simp [action, write, td])
    · exact liftSub_exit hinst (td := td) (td' := td) (by decide) rfl (by simp [action, write, td])
  exact ⟨PNP.IndexedBoolReaderCandidate.cost i xs.length + 1, by omega, execComp htr hexit⟩

private theorem compile_exit_row_empty (sub : Program) (b : Bool) :
    let cp := PNP.FramedCallCandidate.compile sub [] []
    cp[PNP.FramedCallCandidate.exit sub b]? = some [] := by
  dsimp only
  rw [PNP.FramedCallTableFacts.compile_eq]
  have h1 : 4 ≤ PNP.FramedCallCandidate.exit sub b := by
    simp [PNP.FramedCallCandidate.exit, PNP.FramedCallCandidate.cleanup]
  rw [List.getElem?_append_right (by simpa [PNP.FramedCallTableFacts.prefix_length] using h1),
    PNP.FramedCallTableFacts.prefix_length]
  have h2 : sub.length ≤ PNP.FramedCallCandidate.exit sub b - 4 := by
    simp [PNP.FramedCallCandidate.exit, PNP.FramedCallCandidate.cleanup]; omega
  rw [List.getElem?_append_right (by simpa [PNP.FramedCallTableFacts.sources_length] using h2),
    PNP.FramedCallTableFacts.sources_length]
  have h3 : 4 * sub.length ≤ PNP.FramedCallCandidate.exit sub b - 4 - sub.length := by
    simp [PNP.FramedCallCandidate.exit, PNP.FramedCallCandidate.cleanup]; omega
  rw [List.getElem?_append_right (by rw [PNP.FramedCallTableFacts.helpers_length]; exact h3),
    PNP.FramedCallTableFacts.helpers_length]
  cases b with
  | false =>
      have hidx : PNP.FramedCallCandidate.exit sub false - 4 - sub.length - 4 * sub.length = 12 := by
        simp [PNP.FramedCallCandidate.exit, PNP.FramedCallCandidate.cleanup]; omega
      rw [hidx, List.getElem?_append_left (by simp [PNP.FramedCallTableFacts.cleanupRows_length])]
      rfl
  | true =>
      have hidx : PNP.FramedCallCandidate.exit sub true - 4 - sub.length - 4 * sub.length = 25 := by
        simp [PNP.FramedCallCandidate.exit, PNP.FramedCallCandidate.cleanup]; omega
      rw [hidx, List.getElem?_append_right (by simp [PNP.FramedCallTableFacts.cleanupRows_length]),
        PNP.FramedCallTableFacts.cleanupRows_length]
      rfl

/-- Relocatable paired-cell guarded `MovingPacketSimulator` block:
runs `MovingPacketCandidate.program` on any prepared `embed` inside blank guards,
wipes the entire arena back to `blanks`, leaves `L` untouched, and branches to
`exits 1` (`evalCode = some true`) or `exits 0` (`≠ some true`). -/
def simFramedBlock : Block 2 :=
  let mp := PNP.MovingPacketCandidate.program
  liftSub (PNP.FramedCallCandidate.compile mp [] [])
    [(PNP.FramedCallCandidate.exit mp false, 0, 4),
     (PNP.FramedCallCandidate.exit mp true, 1, 5)]

/-- `simFramedBlock` has strictly positive length. -/
theorem simFramedBlock_len_pos : 0 < simFramedBlock.len := by
  dsimp only [simFramedBlock, liftSub]
  rw [PNP.FramedCallTableFacts.compile_length]
  omega

/-- Execution specification of `simFramedBlock`: given a prepared `MovingPacketCandidate.embed`
arena flanked by `H` guard-blank pairs with `H` dominating the simulator budget, runs the
simulator, wipes the arena back to blanks, preserves `L` and `R`, and exits `1` iff
`evalCode e q (value fuel) = some true` (else `0`). -/
theorem simFramedBlock_exec {p : Program} {base : Nat} {exits : Fin 2 → Nat}
    (hinst : Installed simFramedBlock p base exits)
    (e H : Nat) (fuel q : Word) (L R : List Symbol)
    (hH : PNP.MovingPacketCandidate.budget e (4 * e + 2) fuel.length (PNP.BinaryCounter.value fuel) ≤ H) :
    let c₀ := PNP.MovingPacketCandidate.embed 0 e (4 * e + 2) fuel (initial q)
    let ans := decide (BinaryMachine.evalCode e q (PNP.BinaryCounter.value fuel) = some true)
    ∃ t_run ≤ 20 * (H + width c₀ + 1),
      Executes (step p)
        (base, L, none,
          some true :: blanks (2 * H) ++ pairs (c₀.2.2.1 :: c₀.2.2.2) ++ blanks (2 * (H + 1)) ++ R)
        t_run
        (exits (if ans then 1 else 0), L, some ans,
          some true :: blanks (2 * (width c₀ + 2 * H + 1)) ++ R) := by
  dsimp only
  unfold simFramedBlock at hinst
  dsimp only at hinst
  let mp := PNP.MovingPacketCandidate.program
  let sub := PNP.FramedCallCandidate.compile mp [] []
  let c₀ := PNP.MovingPacketCandidate.embed 0 e (4 * e + 2) fuel (initial q)
  have hmp_pos : 0 < mp.length := by rw [PNP.MovingPacketTableFacts.program_length]; decide
  obtain ⟨t_sim, fin, ht_sim, he_sim, hs_sim, ho_sim⟩ :=
    PNP.MovingPacketSimulator.intended_output e (4 * e + 2) fuel (initial q) (Nat.zero_le _) le_rfl
  have htH : t_sim ≤ H := Nat.le_trans ht_sim hH
  have hports : ∀ pt ∈ ([(PNP.FramedCallCandidate.exit mp false, (0 : Fin 2), 4),
      (PNP.FramedCallCandidate.exit mp true, (1 : Fin 2), 5)] : List _), sub[pt.1]? = some [] := by
    rintro pt hmem
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact compile_exit_row_empty mp false
    · rcases List.mem_singleton.mp hmem with rfl
      exact compile_exit_row_empty mp true
  -- 1. Prefix seek across `2 * H` blank guard pairs:
  let rest0 := blanks (2 * H) ++ pairs (c₀.2.2.1 :: c₀.2.2.2) ++ blanks (2 * (H + 1)) ++ R
  have hp1 := PNP.BinaryFramedEntry.prefix_step mp [] [] 0 1 2
    (L, none, some true :: rest0) (none :: L, some true, rest0) (by decide) (by decide) rfl rfl
  have hp2 := PNP.BinaryFramedEntry.prefix_step mp [] [] 1 2 2
    (none :: L, some true, rest0) (some true :: none :: L, rest0.head?.getD none, rest0.tail)
    (by decide) (by decide) rfl rfl
  have hseek := PNP.BinaryFramedEntry.seek mp [] [] H c₀.2.2.1 (some true :: none :: L)
    (pairs c₀.2.2.2 ++ blanks (2 * (H + 1)) ++ R)
  have hrest0 : rest0 = blanks (2 * H) ++ c₀.2.2.1 :: some false ::
      (pairs c₀.2.2.2 ++ blanks (2 * (H + 1)) ++ R) := by
    simp [rest0, List.append_assoc]
  rw [← hrest0] at hseek
  have henter : Executes (step sub) (0, L, none, some true :: rest0) (2 * H + 4)
      (PNP.FramedCallLayout.embed c₀ H (H + 1) none L R) := by
    simpa [PNP.BinaryUnaryRecord.cursor, PNP.FramedCallLayout.embed, c₀,
      PNP.MovingPacketCandidate.embed, initial, PNP.FramedCallLayout.exterior] using
      Executes.next hp1 (Executes.next hp2 hseek)
  -- 2. Paired simulation + terminal step + scratch cleanup:
  obtain ⟨k_sim, lg', rg', hk_sim, hlg', _, _, hrg', hw_fin, hsize, hrun⟩ :=
    PNP.BinaryFramedSimulation.simulates mp [] [] he_sim H (H + 1) none L R htH (by omega)
  have hq_fin : fin.1 < mp.length := PNP.BinaryBooleanize.final_label_lt mp he_sim hmp_pos
  have hterm := PNP.BinaryFramedCall.terminal_entry mp [] [] fin lg' rg' none L R hq_fin hs_sim
  set ans := decide (haltOutput mp fin = some true)
  have hclean := PNP.BinaryFramedReturn.cleans mp [] [] ans fin lg' rg' none L R (by omega)
  have hsub_all := execComp henter (execComp hrun (Executes.next hterm hclean))
  have hsize_eq : width fin + lg' + rg' = width c₀ + 2 * H + 1 :=
    hsize.trans (by dsimp only [c₀]; omega)
  rw [hsize_eq] at hclean hsub_all
  have htr := liftSub_trace hports hinst hsub_all
  simp only [shiftConfig, Nat.add_zero] at htr
  -- 3. Patched exit row step:
  have hex_lt (b : Bool) : PNP.FramedCallCandidate.exit mp b < sub.length := by
    rw [PNP.FramedCallTableFacts.compile_length]
    simp [PNP.FramedCallCandidate.exit, PNP.FramedCallCandidate.cleanup]; split_ifs <;> omega
  have hneq_ex : PNP.FramedCallCandidate.exit mp false ≠ PNP.FramedCallCandidate.exit mp true := by
    simp [PNP.FramedCallCandidate.exit, PNP.FramedCallCandidate.cleanup]
  set td_end : TapeData := (L, some ans, some true :: (blanks (2 * (width c₀ + 2 * H + 1)) ++ R))
  have hexit : Executes (step p) (base + PNP.FramedCallCandidate.exit mp ans, td_end) 1
      (exits (if ans then 1 else 0), td_end) := by
    cases hb : ans with
    | false =>
        exact liftSub_exit hinst (ei := 0) (op := 4) (td := td_end) (td' := td_end)
          (hex_lt false) (by simp [patchPort, mp]) (by simp [action, write, td_end, hb])
    | true =>
        exact liftSub_exit hinst (ei := 1) (op := 5) (td := td_end) (td' := td_end)
          (hex_lt true) (by simp [patchPort, mp, hneq_ex]) (by simp [action, write, td_end, hb])
  have hans_eq : ans = decide (BinaryMachine.evalCode e q (PNP.BinaryCounter.value fuel) = some true) := by
    change decide (haltOutput mp fin = some true) =
      decide (haltOutput (decodeProgram e) (boundedRun (decodeProgram e)
        (PNP.BinaryCounter.value fuel) (initial q)).1 = some true)
    rw [ho_sim]
  have hfin_l : fin.2.1.length < width fin := by unfold width; omega
  have hw_fin' : width fin ≤ width c₀ + t_sim := hw_fin
  refine ⟨(2 * H + 4) + (k_sim + ((2 * fin.2.1.length + 8 * width fin + 2 * lg' + 8) + 1)) + 1,
    by omega, ?_⟩
  simpa only [td_end, rest0, List.cons_append, List.append_assoc, hans_eq] using execComp htr hexit

attribute [irreducible] simFramedBlock

/-! ### Compositional Non-Blank Tape-Field Gadgets -/

/-- Sequential `n`-fold repetition of a 1-exit block `B` (`Block.nop` for `n = 0`). -/
def repSeq : Nat → Block 1 → Block 1
  | 0, _ => Block.nop
  | n + 1, B => B.seq (repSeq n B)

/-- Length of `repSeq n B` is `n * B.len`. -/
@[simp] theorem repSeq_len (n : Nat) (B : Block 1) : (repSeq n B).len = n * B.len := by
  induction n with
  | zero => simp [repSeq]
  | succ n ih => simp [repSeq, ih, Nat.succ_mul]; omega
private theorem repSeq_len_pos {n : Nat} {B : Block 1} (hn : 0 < n) (hB : 0 < B.len) : 0 < (repSeq n B).len := by rw [repSeq_len]; exact Nat.mul_pos hn hB

/-- Encode a list of `Word`s as `none`-terminated fields. -/
def encodeFields : List Word → List Symbol
  | [] => []
  | w :: ws => w.map some ++ none :: encodeFields ws

/-- Push crossed `Word` fields onto the reversed left tape `L`. -/
def leftStack : List Word → List Symbol → List Symbol
  | [], L => L
  | w :: ws, L => leftStack ws (w.reverse.map some ++ none :: L)

/-- Encoding an empty list of fields produces `[]`. -/
@[simp] theorem encodeFields_nil : encodeFields [] = [] := rfl
/-- Encoding `w :: ws` places `w.map some`, a `none` delimiter, and `encodeFields ws`. -/
@[simp] theorem encodeFields_cons (w : Word) (ws : List Word) :
    encodeFields (w :: ws) = w.map some ++ none :: encodeFields ws := rfl
/-- `encodeFields` distributes over list concatenation `xs ++ ys`. -/
@[simp] theorem encodeFields_append (xs ys : List Word) :
    encodeFields (xs ++ ys) = encodeFields xs ++ encodeFields ys := by
  induction xs with
  | nil => rfl
  | cons w xs ih => simp [encodeFields, ih, List.append_assoc]

/-- Crossing zero fields leaves the left tape stack `L` unchanged. -/
@[simp] theorem leftStack_nil (L : List Symbol) : leftStack [] L = L := rfl
/-- Crossing `w :: ws` pushes `w.reverse.map some ++ [none]` onto `L` before crossing `ws`. -/
@[simp] theorem leftStack_cons (w : Word) (ws : List Word) (L : List Symbol) :
    leftStack (w :: ws) L = leftStack ws (w.reverse.map some ++ none :: L) := rfl
/-- `leftStack (xs ++ ys) L` crosses `xs` and then `ys`. -/
@[simp] theorem leftStack_append (xs ys : List Word) (L : List Symbol) :
    leftStack (xs ++ ys) L = leftStack ys (leftStack xs L) := by
  induction xs generalizing L with
  | nil => rfl
  | cons w xs ih => simp [leftStack, ih]

/-- Total step cost to cross a list of `none`-delimited tape fields (`w.length + 2` per field). -/
def fieldsCost : List Word → Nat
  | [] => 0
  | w :: ws => (w.length + 2) + fieldsCost ws

/-- 2-state block advancing right from a leading `none` across one non-blank field onto
its trailing `none` delimiter. -/
def skipFieldRight : Block 1 :=
  (Block.atom 2).seq (Block.loop (Block.branch3 (0, 3) (1, 2) (1, 2)))

/-- 2-state block moving left from a trailing `none` across one non-blank field onto
its leading `none` delimiter. -/
def skipFieldLeft : Block 1 :=
  (Block.atom 1).seq (Block.loop (Block.branch3 (0, 3) (1, 1) (1, 1)))

/-- `skipFieldRight` occupies `2` states. -/
@[simp] theorem skipFieldRight_len : skipFieldRight.len = 2 := rfl
/-- `skipFieldLeft` occupies `2` states. -/
@[simp] theorem skipFieldLeft_len : skipFieldLeft.len = 2 := rfl

/-- `skipFieldRight` crosses field `w` rightward onto its trailing `none` in exactly
`w.length + 2` steps, pushing `w.reverse.map some ++ [none]` onto `L`. -/
theorem skipFieldRight_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed skipFieldRight p base exits) (w : Word) (L R : List Symbol) :
    Executes (step p) (base, L, none, w.map some ++ none :: R) (w.length + 2)
      (exits 0, w.reverse.map some ++ none :: L, none, R) := by
  have ha := sl h
  have hl := h.seq_right.loop (by decide)
  have h1 := Block.atom_exec ha (t := (L, none, w.map some ++ none :: R))
    (t' := right (L, none, w.map some ++ none :: R)) rfl
  have hloop : ∀ (u : Word) (L' : List Symbol),
      Executes (step p)
        (base + 1, L', (u.map some ++ none :: R).head?.getD none, (u.map some ++ none :: R).tail)
        (u.length + 1)
        (exits 0, u.reverse.map some ++ L', none, R) := by
    intro u
    induction u with
    | nil =>
        intro L'
        simpa [action, write] using Block.branch3_exec hl (t := (L', none, R)) rfl
    | cons b u ih =>
        intro L'
        have hs : Executes (step p)
            (base + 1, L', some b, u.map some ++ none :: R) 1
            (base + 1, right (L', some b, u.map some ++ none :: R)) := by
          cases b <;> exact Block.branch3_exec hl
            (t := (L', _, u.map some ++ none :: R))
            (t' := right (L', _, u.map some ++ none :: R)) rfl
        have hs' : Executes (step p)
            (base + 1, L', some b, u.map some ++ none :: R) 1
            (base + 1, some b :: L', (u.map some ++ none :: R).head?.getD none,
              (u.map some ++ none :: R).tail) := by
          simpa only [right] using hs
        simpa [List.length_cons, Nat.add_comm 1, List.reverse_cons, List.append_assoc] using
          execComp hs' (ih (some b :: L'))
  simpa [right, entry, Nat.add_comm 1] using execComp h1 (hloop w (none :: L))

/-- `skipFieldLeft` crosses field `w` leftward onto its leading `none` in exactly
`w.length + 2` steps, restoring `w.map some ++ none :: R` on the right. -/
theorem skipFieldLeft_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed skipFieldLeft p base exits) (w : Word) (L R : List Symbol) :
    Executes (step p) (base, w.reverse.map some ++ none :: L, none, R) (w.length + 2)
      (exits 0, L, none, w.map some ++ none :: R) := by
  have ha := sl h
  have hl := h.seq_right.loop (by decide)
  have hloop : ∀ (u : Word) (R' : List Symbol),
      Executes (step p)
        (base + 1, (u.map some ++ none :: L).tail, (u.map some ++ none :: L).head?.getD none, R')
        (u.length + 1)
        (exits 0, L, none, u.reverse.map some ++ R') := by
    intro u
    induction u with
    | nil =>
        intro L'
        simpa [action, write] using Block.branch3_exec hl (t := (L, none, L')) rfl
    | cons b u ih =>
        intro R'
        have hs : Executes (step p)
            (base + 1, u.map some ++ none :: L, some b, R') 1
            (base + 1, left (u.map some ++ none :: L, some b, R')) := by
          cases b <;> exact Block.branch3_exec hl
            (t := (u.map some ++ none :: L, _, R'))
            (t' := left (u.map some ++ none :: L, _, R')) rfl
        have hs' : Executes (step p)
            (base + 1, u.map some ++ none :: L, some b, R') 1
            (base + 1, (u.map some ++ none :: L).tail,
              (u.map some ++ none :: L).head?.getD none, some b :: R') := by
          simpa only [left] using hs
        simpa [List.length_cons, Nat.add_comm 1, List.reverse_cons, List.append_assoc] using
          execComp hs' (ih (some b :: R'))
  have h1 := Block.atom_exec ha (t := (w.reverse.map some ++ none :: L, none, R))
    (t' := left (w.reverse.map some ++ none :: L, none, R)) rfl
  have h2 := hloop w.reverse (none :: R)
  rw [List.reverse_reverse] at h2
  simpa [left, entry, List.map_reverse, Nat.add_comm 1] using execComp h1 h2

/-- `repSeq ws.length skipFieldRight` crosses all fields in `ws` rightward in exactly
`fieldsCost ws` steps, accumulating `leftStack ws L` on the left. -/
theorem skipFieldsRight_exec {p : Program} :
    ∀ (ws : List Word) {base : Nat} {exits : Fin 1 → Nat}
      (_h : Installed (repSeq ws.length skipFieldRight) p base exits) (L R : List Symbol),
      Executes (step p)
        (entry (repSeq ws.length skipFieldRight) base exits, L, none, encodeFields ws ++ R)
        (fieldsCost ws)
        (exits 0, leftStack ws L, none, R)
  | [], _, _, _, L, R => by simpa [repSeq, fieldsCost] using Executes.refl _
  | w :: ws, base, exits, h, L, R => by
      have h1 := skipFieldRight_exec (sl h) w L (encodeFields ws ++ R)
      have h2 := skipFieldsRight_exec ws h.seq_right (w.reverse.map some ++ none :: L) R
      have hent : entry (repSeq (w :: ws).length skipFieldRight) base exits = base := by
        simp [repSeq, entry]
      rw [hent]
      simpa [encodeFields, leftStack, fieldsCost, Nat.add_assoc] using execComp h1 h2

private theorem skipFieldsLeft_rev {p : Program} :
    ∀ (revWs : List Word) {base : Nat} {exits : Fin 1 → Nat}
      (_h : Installed (repSeq revWs.length skipFieldLeft) p base exits) (L R : List Symbol),
      Executes (step p)
        (entry (repSeq revWs.length skipFieldLeft) base exits, leftStack revWs.reverse L, none, R)
        (fieldsCost revWs.reverse)
        (exits 0, L, none, encodeFields revWs.reverse ++ R)
  | [], _, _, _, L, R => by simpa [repSeq, fieldsCost] using Executes.refl _
  | w :: rws, base, exits, h, L, R => by
      have h1 := skipFieldLeft_exec (sl h) w (leftStack rws.reverse L) R
      have h2 := skipFieldsLeft_rev rws h.seq_right L (w.map some ++ none :: R)
      have hent : entry (repSeq (w :: rws).length skipFieldLeft) base exits = base := by
        simp [repSeq, entry]
      have hcost : fieldsCost (rws.reverse ++ [w]) = (w.length + 2) + fieldsCost rws.reverse := by
        induction rws.reverse with
        | nil => simp [fieldsCost]
        | cons u us ih => simp [fieldsCost, ih]; omega
      rw [hent, List.reverse_cons, leftStack_append, leftStack_cons, leftStack_nil,
        encodeFields_append, encodeFields_cons, encodeFields_nil, hcost]
      simpa [List.append_assoc] using execComp h1 h2

/-- `repSeq ws.length skipFieldLeft` crosses all fields in `ws` leftward in exactly
`fieldsCost ws` steps, restoring `encodeFields ws ++ R` on the right. -/
theorem skipFieldsLeft_exec {p : Program} (ws : List Word) {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (repSeq ws.length skipFieldLeft) p base exits) (L R : List Symbol) :
    Executes (step p)
      (entry (repSeq ws.length skipFieldLeft) base exits, leftStack ws L, none, R)
      (fieldsCost ws)
      (exits 0, L, none, encodeFields ws ++ R) := by
  have hr := skipFieldsLeft_rev ws.reverse (by simpa using h) L R
  simpa using hr

/-- Exit table `Fin 3 → Nat` routing exits `0`, `1`, and `2` to `e0`, `e1`, and `e2`. -/
def exits3 (e0 e1 e2 : Nat) : Fin 3 → Nat
  | ⟨0, _⟩ => e0
  | ⟨1, _⟩ => e1
  | ⟨_ + 2, _⟩ => e2

/-- `exits3 e0 e1 e2 0 = e0`. -/
@[simp] theorem exits3_zero (e0 e1 e2 : Nat) : exits3 e0 e1 e2 0 = e0 := rfl
/-- `exits3 e0 e1 e2 1 = e1`. -/
@[simp] theorem exits3_one (e0 e1 e2 : Nat) : exits3 e0 e1 e2 1 = e1 := rfl
/-- `exits3 e0 e1 e2 2 = e2`. -/
@[simp] theorem exits3_two (e0 e1 e2 : Nat) : exits3 e0 e1 e2 2 = e2 := rfl

/-- Three-way sequential composition: connects the 3 exits of `B : Block 3` to
continuations `C₀`, `C₁`, `C₂ : Block k`. -/
def seq3 {k : Nat} (B : Block 3) (C₀ C₁ C₂ : Block k) : Block k :=
  ⟨B.len + C₀.len + C₁.len + C₂.len, fun base exits =>
    let b0 := base + B.len
    let b1 := b0 + C₀.len
    let b2 := b1 + C₁.len
    B.rows base (exits3 (entry C₀ b0 exits) (entry C₁ b1 exits) (entry C₂ b2 exits)) ++
      C₀.rows b0 exits ++ C₁.rows b1 exits ++ C₂.rows b2 exits,
   fun _ _ => by simp [B.rows_length, C₀.rows_length, C₁.rows_length, C₂.rows_length, Nat.add_assoc]⟩

/-- The length of `seq3 B C₀ C₁ C₂` is `B.len + C₀.len + C₁.len + C₂.len`. -/
@[simp] theorem seq3_len {k : Nat} (B : Block 3) (C₀ C₁ C₂ : Block k) :
    (seq3 B C₀ C₁ C₂).len = B.len + C₀.len + C₁.len + C₂.len := rfl
private theorem seq3_len_pos {k} {B : Block 3} {C₀ C₁ C₂ : Block k} (h : 0 < B.len) :
    0 < (seq3 B C₀ C₁ C₂).len := Nat.add_pos_left (Nat.add_pos_left (Nat.add_pos_left h _) _) _

/-- Decomposes an `Installed (seq3 B C₀ C₁ C₂)` hypothesis into `Installed` witnesses
for `B`, `C₀`, `C₁`, and `C₂` at their respective offsets. -/
theorem seq3_parts {k : Nat} {B : Block 3} {C₀ C₁ C₂ : Block k} {p : Program}
    {base : Nat} {exits : Fin k → Nat} (h : Installed (seq3 B C₀ C₁ C₂) p base exits)
    (h0 : 0 < k ∨ 0 < C₀.len) (h1 : 0 < k ∨ 0 < C₁.len) (h2 : 0 < k ∨ 0 < C₂.len) :
    let b0 := base + B.len
    let b1 := b0 + C₀.len
    let b2 := b1 + C₁.len
    Installed B p base (exits3 (entry C₀ b0 exits) (entry C₁ b1 exits) (entry C₂ b2 exits)) ∧
    Installed C₀ p b0 exits ∧ Installed C₁ p b1 exits ∧ Installed C₂ p b2 exits := by
  dsimp only
  obtain ⟨he, hb, hg⟩ := h
  simp only [seq3] at hb hg
  set b0 := base + B.len
  set b1 := b0 + C₀.len
  set b2 := b1 + C₁.len
  have hc0 : Installed C₀ p b0 exits := ⟨he, by omega, fun j hj => by
    have hr := hg (B.len + j) (by omega)
    rw [show base + (B.len + j) = b0 + j by omega] at hr
    rw [hr, List.append_assoc, List.append_assoc,
      List.getElem?_append_right (by rw [B.rows_length]; omega),
      List.getElem?_append_left (by rw [B.rows_length, C₀.rows_length]; omega)]
    simp [B.rows_length]⟩
  have hc1 : Installed C₁ p b1 exits := ⟨he, by omega, fun j hj => by
    have hr := hg (B.len + C₀.len + j) (by omega)
    rw [show base + (B.len + C₀.len + j) = b1 + j by omega] at hr
    rw [hr, List.append_assoc,
      List.getElem?_append_right (by simp [B.rows_length, C₀.rows_length]),
      List.getElem?_append_left (by simp [B.rows_length, C₀.rows_length, C₁.rows_length]; omega)]
    simp [B.rows_length, C₀.rows_length]⟩
  have hc2 : Installed C₂ p b2 exits := ⟨he, by omega, fun j hj => by
    have hr := hg (B.len + C₀.len + C₁.len + j) (by omega)
    rw [show base + (B.len + C₀.len + C₁.len + j) = b2 + j by omega] at hr
    rw [hr, List.getElem?_append_right (by simp [B.rows_length, C₀.rows_length, C₁.rows_length]; omega)]
    simp only [List.length_append, B.rows_length, C₀.rows_length, C₁.rows_length]
    congr 1; omega⟩
  refine ⟨⟨fun | ⟨0, _⟩ => hc0.entry_lt h0 | ⟨1, _⟩ => hc1.entry_lt h1 | ⟨_ + 2, _⟩ => hc2.entry_lt h2,
    by omega, fun j hj => ?_⟩, hc0, hc1, hc2⟩
  rw [hg j (by omega), List.append_assoc, List.append_assoc,
    List.getElem?_append_left (by rw [B.rows_length]; exact hj)]

private theorem s3p {m : Nat} {B : Block 3} {C₀ C₁ C₂ : Block (m + 1)} {p : Program}
    {base : Nat} {exits : Fin (m + 1) → Nat} (h : Installed (seq3 B C₀ C₁ C₂) p base exits) :
    Installed B p base (exits3 (entry C₀ (base + B.len) exits) (entry C₁ (base + B.len + C₀.len) exits)
      (entry C₂ (base + B.len + C₀.len + C₁.len) exits)) ∧
    Installed C₀ p (base + B.len) exits ∧ Installed C₁ p (base + B.len + C₀.len) exits ∧
    Installed C₂ p (base + B.len + C₀.len + C₁.len) exits :=
  seq3_parts h (Or.inl (Nat.succ_pos m)) (Or.inl (Nat.succ_pos m)) (Or.inl (Nat.succ_pos m))

/-- Skips `k` fields rightward, executes 1-exit block `B`, and returns across the `k`
fields leftward. -/
def acrossFields1 (k : Nat) (B : Block 1) : Block 1 :=
  (repSeq k skipFieldRight).seq (B.seq (repSeq k skipFieldLeft))

/-- Skips `k` fields rightward, executes 2-exit block `B`, and returns across the `k`
fields leftward along whichever exit `B` took. -/
def acrossFields2 (k : Nat) (B : Block 2) : Block 2 :=
  (repSeq k skipFieldRight).seq (B.seq2
    (((Block.atom 3).seq (repSeq k skipFieldLeft)).retarget (fun _ => 0))
    (((Block.atom 3).seq (repSeq k skipFieldLeft)).retarget (fun _ => 1)))

/-- Skips `k` fields rightward, executes 3-exit block `B`, and returns across the `k`
fields leftward along whichever exit `B` took. -/
def acrossFields3 (k : Nat) (B : Block 3) : Block 3 :=
  (repSeq k skipFieldRight).seq (seq3 B
    (((Block.atom 3).seq (repSeq k skipFieldLeft)).retarget (fun _ => 0))
    (((Block.atom 3).seq (repSeq k skipFieldLeft)).retarget (fun _ => 1))
    (((Block.atom 3).seq (repSeq k skipFieldLeft)).retarget (fun _ => 2)))

/-- State-count formula for `acrossFields1 k B`. -/
@[simp] theorem acrossFields1_len (k : Nat) (B : Block 1) :
    (acrossFields1 k B).len = k * 2 + (B.len + k * 2) := by simp [acrossFields1]
/-- State-count formula for `acrossFields2 k B`. -/
@[simp] theorem acrossFields2_len (k : Nat) (B : Block 2) :
    (acrossFields2 k B).len = k * 2 + (B.len + (1 + k * 2) + (1 + k * 2)) := by simp [acrossFields2]
/-- State-count formula for `acrossFields3 k B`. -/
@[simp] theorem acrossFields3_len (k : Nat) (B : Block 3) :
    (acrossFields3 k B).len = k * 2 + (B.len + (1 + k * 2) + (1 + k * 2) + (1 + k * 2)) := by
  simp [acrossFields3]
private theorem acrossFields1_len_pos {k : Nat} {B : Block 1} (h : 0 < B.len) : 0 < (acrossFields1 k B).len := by
  rw [acrossFields1_len]; omega
private theorem acrossFields2_len_pos (k : Nat) (B : Block 2) : 0 < (acrossFields2 k B).len := by
  rw [acrossFields2_len]; omega
private theorem acrossFields3_len_pos (k : Nat) (B : Block 3) : 0 < (acrossFields3 k B).len := by
  rw [acrossFields3_len]; omega

/-- Execution bound for `acrossFields1 ws.length B` when `B` transforms `R` into a
fixed `R'` within `Bnd` steps, adding `2 * fieldsCost ws` travel overhead. -/
theorem acrossFields1_bound {p : Program} {B : Block 1} (ws : List Word)
    {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (acrossFields1 ws.length B) p base exits)
    {L R R' : List Symbol} {Bnd : Nat}
    (hB : ∀ {bB eB}, Installed B p bB eB →
      ∃ t ≤ Bnd, Executes (step p) (entry B bB eB, leftStack ws L, none, R) t
        (eB 0, leftStack ws L, none, R')) :
    ∃ t ≤ 2 * fieldsCost ws + Bnd,
      Executes (step p) (entry (acrossFields1 ws.length B) base exits, L, none, encodeFields ws ++ R)
        t (exits 0, L, none, encodeFields ws ++ R') := by
  have hL := sl h
  have hM := sl h.seq_right
  have hR := h.seq_right.seq_right
  have e1 := skipFieldsRight_exec ws hL L R
  obtain ⟨tB, htB, e2⟩ := hB hM
  have e3 := skipFieldsLeft_exec ws hR L R'
  rw [exits1_app, entry_seq] at e1
  refine ⟨fieldsCost ws + (tB + fieldsCost ws), by omega, ?_⟩
  rw [acrossFields1, entry_seq, entry_seq]
  simpa [Nat.add_assoc] using execComp e1 (execComp e2 e3)

/-- Exact execution lemma for `acrossFields2 ws.length B`: preserves the `ws` prefix
and routes exit `ei` in `2 * fieldsCost ws + t + 1` steps. -/
theorem acrossFields2_exec {p : Program} {B : Block 2} (ws : List Word)
    {base : Nat} {exits : Fin 2 → Nat}
    (h : Installed (acrossFields2 ws.length B) p base exits)
    {L R R' : List Symbol} {t : Nat} {ei : Fin 2}
    (hB : ∀ {bB eB}, Installed B p bB eB →
      Executes (step p) (bB, leftStack ws L, none, R) t (eB ei, leftStack ws L, none, R')) :
    Executes (step p) (entry (acrossFields2 ws.length B) base exits, L, none, encodeFields ws ++ R)
      (2 * fieldsCost ws + t + 1) (exits ei, L, none, encodeFields ws ++ R') := by
  have hL := sl h
  obtain ⟨hM, hC0, hC1⟩ := s2p h.seq_right
  have e1 := skipFieldsRight_exec ws hL L R
  have e2 := hB hM
  have hentM : entry (B.seq2 (((Block.atom 3).seq (repSeq ws.length skipFieldLeft)).retarget (fun _ => 0))
      (((Block.atom 3).seq (repSeq ws.length skipFieldLeft)).retarget (fun _ => 1)))
      (base + (repSeq ws.length skipFieldRight).len) exits =
      base + (repSeq ws.length skipFieldRight).len := by
    apply entry_of_pos; simp
  rw [exits1_app, hentM] at e1
  rw [acrossFields2, entry_seq, hentM]
  rcases ei with ⟨_ | _, hlt⟩
  · have ea := Block.atom_exec (sl hC0.retarget)
      (t := (leftStack ws L, none, R')) (t' := (leftStack ws L, none, R')) rfl
    have e3 := skipFieldsLeft_exec ws hC0.retarget.seq_right L R'
    have he0 : (⟨0, hlt⟩ : Fin 2) = 0 := rfl
    rw [he0, exits2_zero, entry_of_pos (by len_pos)] at e2
    rw [he0]
    have hall := execComp e1 (execComp e2 (execComp ea e3))
    have hc : fieldsCost ws + (t + (1 + fieldsCost ws)) = 2 * fieldsCost ws + t + 1 := by omega
    rw [← hc]
    simpa [entry, Nat.add_assoc] using hall
  · have ea := Block.atom_exec (sl hC1.retarget)
      (t := (leftStack ws L, none, R')) (t' := (leftStack ws L, none, R')) rfl
    have e3 := skipFieldsLeft_exec ws hC1.retarget.seq_right L R'
    have he1 : (⟨_ + 1, hlt⟩ : Fin 2) = 1 := by ext; simp; omega
    rw [he1, exits2_one, entry_of_pos (by len_pos)] at e2
    rw [he1]
    have hall := execComp e1 (execComp e2 (execComp ea e3))
    have hc : fieldsCost ws + (t + (1 + fieldsCost ws)) = 2 * fieldsCost ws + t + 1 := by omega
    rw [← hc]
    simpa [entry, Nat.add_assoc] using hall

/-- Erase a field `w` from its right delimiter back to its left delimiter (`blanks` on right). -/
def wipeFieldLeft : Block 1 :=
  (Block.atom 1).seq (Block.loop ((Block.branch3 (0, 3) (1, 3) (1, 3)).seq2
    (Block.nop.retarget (fun _ => 0)) ((Block.atom 1).retarget (fun _ => 1))))

/-- `wipeFieldLeft` occupies `3` states. -/
@[simp] theorem wipeFieldLeft_len : wipeFieldLeft.len = 3 := rfl

/-- `wipeFieldLeft` erases field `w` from right to left in `2 * w.length + 2` steps,
turning `w` and trailing `blanks M` into `blanks (M + w.length + 1)`. -/
theorem wipeFieldLeft_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed wipeFieldLeft p base exits) (w : Word) (L : List Symbol) (M : Nat) :
    Executes (step p) (base, w.reverse.map some ++ none :: L, none, blanks M)
      (2 * w.length + 2) (exits 0, L, none, blanks (w.length + 1 + M)) := by
  have ha := sl h
  obtain ⟨hb, _, hc1⟩ := (h.seq_right.loop (by decide)).seq2_parts
    (Or.inl (by decide)) (Or.inl (by decide))
  have h1 := Block.atom_exec ha (t := (w.reverse.map some ++ none :: L, none, blanks M))
    (t' := left (w.reverse.map some ++ none :: L, none, blanks M)) rfl
  have hloop : ∀ (u : Word) (K : Nat),
      Executes (step p)
        (base + 1, (u.map some ++ none :: L).tail, (u.map some ++ none :: L).head?.getD none, blanks K)
        (2 * u.length + 1)
        (exits 0, L, none, blanks (u.length + K)) := by
    intro u
    induction u with
    | nil =>
        intro K
        have hs := Block.branch3_exec hb (t := (L, none, blanks K)) (t' := (L, none, blanks K)) rfl
        dsimp only at hs
        simpa [entry] using hs
    | cons b u ih =>
        intro K
        have hs1 : Executes (step p) (base + 1, u.map some ++ none :: L, some b, blanks K) 1
            (base + 2, u.map some ++ none :: L, none, blanks K) := by
          cases b
          · have hs := Block.branch3_exec hb (t := (u.map some ++ none :: L, some false, blanks K))
              (t' := (u.map some ++ none :: L, none, blanks K)) rfl
            dsimp only at hs; simpa [entry, Nat.add_assoc] using hs
          · have hs := Block.branch3_exec hb (t := (u.map some ++ none :: L, some true, blanks K))
              (t' := (u.map some ++ none :: L, none, blanks K)) rfl
            dsimp only at hs; simpa [entry, Nat.add_assoc] using hs
        have hs2 := Block.atom_exec hc1.retarget
          (t := (u.map some ++ none :: L, none, blanks K))
          (t' := left (u.map some ++ none :: L, none, blanks K)) rfl
        have hs2' : Executes (step p) (base + 2, u.map some ++ none :: L, none, blanks K) 1
            (base + 1, (u.map some ++ none :: L).tail,
              (u.map some ++ none :: L).head?.getD none, blanks (K + 1)) := by
          simpa [left, Nat.add_assoc] using hs2
        have h3 := ih (K + 1)
        rw [show u.length + (K + 1) = (b :: u).length + K by simp; omega] at h3
        simpa [List.length_cons, Nat.mul_succ, Nat.add_assoc, Nat.add_comm 2] using
          execComp (execComp hs1 hs2') h3
  have h2 := hloop w.reverse (M + 1)
  simp only [List.length_reverse] at h2
  rw [show w.length + (M + 1) = w.length + 1 + M by omega] at h2
  simpa [left, entry, List.map_reverse, Nat.add_comm 1] using execComp h1 h2

/-- Erases the field immediately to the right of the head by crossing it rightward and
then wiping it leftward back to the starting `none`. -/
def wipeFieldRight : Block 1 := skipFieldRight.seq wipeFieldLeft

/-- `wipeFieldRight` occupies `5` states. -/
@[simp] theorem wipeFieldRight_len : wipeFieldRight.len = 5 := rfl

/-- `wipeFieldRight` wipes `encodeFields [w] ++ blanks M` to `blanks (M + w.length + 1)`
in `3 * w.length + 4` steps. -/
theorem wipeFieldRight_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed wipeFieldRight p base exits) (w : Word) (L : List Symbol) (M : Nat) :
    Executes (step p) (base, L, none, encodeFields [w] ++ blanks M)
      (3 * w.length + 4) (exits 0, L, none, blanks (w.length + 1 + M)) := by
  have h1 := skipFieldRight_exec (sl h) w L (blanks M)
  have h2 := wipeFieldLeft_exec h.seq_right w L M
  have hc : (w.length + 2) + (2 * w.length + 2) = 3 * w.length + 4 := by omega
  rw [← hc]
  simpa [wipeFieldRight, encodeFields, entry] using execComp h1 h2

/-- Materialize an empty `none`-delimited field `encodeFields [[]]` at the right end of the tape. -/
def pushEmptyField : Block 1 := (Block.atom 2).seq (Block.atom 1)

/-- `pushEmptyField` occupies `2` states. -/
@[simp] theorem pushEmptyField_len : pushEmptyField.len = 2 := rfl

/-- `pushEmptyField` turns `blanks M` into `encodeFields [[]] ++ blanks (M - 1)` in `2`
steps. -/
theorem pushEmptyField_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed pushEmptyField p base exits) (L : List Symbol) (M : Nat) :
    Executes (step p) (base, L, none, blanks M) 2
      (exits 0, L, none, encodeFields [[]] ++ blanks (M - 1)) := by
  have h1 := Block.atom_exec (sl h) (t := (L, none, blanks M))
    (t' := right (L, none, blanks M)) rfl
  have h2 := Block.atom_exec h.seq_right (t := (none :: L, none, blanks (M - 1)))
    (t' := left (none :: L, none, blanks (M - 1))) rfl
  rw [right_blanks] at h1
  simpa [pushEmptyField, left, encodeFields, entry] using execComp h1 h2

/-- Write raw symbols at head and advance right into `blanks`. -/
def writeBitsRight : Word → Block 1
  | [] => Block.nop
  | b :: bs => (Block.atom (if b then 5 else 4)).seq ((Block.atom 2).seq (writeBitsRight bs))

/-- `writeBitsRight bs` occupies `2 * bs.length` states. -/
@[simp] theorem writeBitsRight_len (bs : Word) : (writeBitsRight bs).len = 2 * bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [writeBitsRight, ih]; omega

private theorem writeBitsRight_exec {p : Program} :
    ∀ (bs : Word) {base : Nat} {exits : Fin 1 → Nat}
      (_h : Installed (writeBitsRight bs) p base exits) (L : List Symbol) (M : Nat),
      Executes (step p) (entry (writeBitsRight bs) base exits, L, none, blanks M)
        (2 * bs.length) (exits 0, bs.reverse.map some ++ L, none, blanks (M - bs.length))
  | [], _, _, _, L, M => by simpa [writeBitsRight] using Executes.refl _
  | b :: bs, base, exits, h, L, M => by
      have ha1 := sl h
      have ha2 := sl h.seq_right
      have hrest := h.seq_right.seq_right
      have s1 := Block.atom_exec ha1 (t := (L, none, blanks M))
        (t' := write (some b) (L, none, blanks M)) (by cases b <;> simp [action])
      rw [exits1_app, entry_seq, entry_of_pos (by len_pos), write] at s1
      have s2 := Block.atom_exec ha2 (t := (L, some b, blanks M))
        (t' := right (L, some b, blanks M)) rfl
      rw [right_blanks, exits1_app] at s2
      have s3 := writeBitsRight_exec bs hrest (some b :: L) (M - 1)
      have hent : entry (writeBitsRight (b :: bs)) base exits = base := by
        simp [writeBitsRight, entry]
      have hsub : M - 1 - bs.length = M - (b :: bs).length := by simp; omega
      rw [hsub] at s3
      rw [hent]
      simpa [List.reverse_cons, List.append_assoc, Nat.mul_succ,
        Nat.add_assoc, Nat.add_comm 2] using execComp (execComp s1 s2) s3

/-- Append fixed bits `bs` to the rightmost field `acc` at the end of the tape. -/
def appendConst (bs : Word) : Block 1 :=
  if bs.isEmpty then Block.nop
  else skipFieldRight.seq ((writeBitsRight bs).seq skipFieldLeft)

/-- `appendConst bs` appends `bs` to the rightmost field `acc` in at most
`2 * acc.length + 3 * bs.length + 4` steps. -/
theorem appendConst_exec {p : Program} (bs : Word) {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (appendConst bs) p base exits) (acc : Word) (L : List Symbol) (M : Nat) :
    ∃ t ≤ 2 * acc.length + 3 * bs.length + 4,
      Executes (step p) (entry (appendConst bs) base exits, L, none, encodeFields [acc] ++ blanks M)
        t (exits 0, L, none, encodeFields [acc ++ bs] ++ blanks (M - bs.length)) := by
  by_cases hbs : bs = []
  · subst hbs
    exact ⟨0, by omega, by simpa [appendConst] using Executes.refl _⟩
  · have hne : bs.isEmpty = false := List.isEmpty_eq_false_iff.mpr hbs
    have hlen_pos : 0 < (appendConst bs).len := by simp [appendConst, hne]
    rw [entry_of_pos hlen_pos]
    unfold appendConst at h; simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
    have h1_inst := sl h
    have h2_inst := sl h.seq_right
    have h3_inst := h.seq_right.seq_right
    have hbs_pos : 0 < (writeBitsRight bs).len := by
      have := List.length_pos_iff.mpr hbs; simp; omega
    have s1 := skipFieldRight_exec h1_inst acc L (blanks M)
    rw [exits1_app, entry_seq, entry_of_pos hbs_pos] at s1
    have s2 := writeBitsRight_exec bs h2_inst (acc.reverse.map some ++ none :: L) M
    have hrw : bs.reverse.map some ++ (acc.reverse.map some ++ none :: L) =
        (acc ++ bs).reverse.map some ++ none :: L := by
      simp [List.reverse_append, List.append_assoc]
    rw [entry_of_pos hbs_pos, hrw, exits1_app, entry_of_pos (by len_pos)] at s2
    have s3 := skipFieldLeft_exec h3_inst (acc ++ bs) L (blanks (M - bs.length))
    refine ⟨(acc.length + 2) + (2 * bs.length + ((acc ++ bs).length + 2)),
      by simp; omega, ?_⟩
    simpa [encodeFields, List.append_assoc] using execComp s1 (execComp s2 s3)

/-- Erase current scanned bit `b`, cross remaining suffix `v` to its right `none`, run `work`,
return across `v`, restore `some b`, and advance cursor one cell right. -/
def shuttleBit1 (b : Bool) (work : Block 1) : Block 1 :=
  (Block.atom 3).seq (skipFieldRight.seq (work.seq
    (skipFieldLeft.seq ((Block.atom (if b then 5 else 4)).seq (Block.atom 2)))))

/-- State-count formula for `shuttleBit1 b work`. -/
@[simp] theorem shuttleBit1_len (b : Bool) (work : Block 1) :
    (shuttleBit1 b work).len = 1 + (2 + (work.len + (2 + (1 + 1)))) := rfl
private theorem shuttleBit1_len_pos (b : Bool) (work : Block 1) : 0 < (shuttleBit1 b work).len := by
  rw [shuttleBit1_len]; exact Nat.succ_pos _

/-- Execution bound for `shuttleBit1 b work`: temporarily blanks the scanned bit `b`,
runs `work` across the remaining suffix `v` within `Bnd` steps, restores `some b`, and steps
right in at most `2 * v.length + Bnd + 7` steps. -/
theorem shuttleBit1_bound {p : Program} (b : Bool) {work : Block 1}
    {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (shuttleBit1 b work) p base exits)
    (u_rev : List Symbol) (v : Word) {R R' : List Symbol} {Bnd : Nat}
    (hw : ∀ {bW eW}, Installed work p bW eW →
      ∃ t ≤ Bnd, Executes (step p)
        (entry work bW eW, v.reverse.map some ++ none :: u_rev, none, R)
        t (eW 0, v.reverse.map some ++ none :: u_rev, none, R')) :
    ∃ t ≤ 2 * v.length + Bnd + 7,
      Executes (step p) (base, u_rev, some b, v.map some ++ none :: R)
        t
        (exits 0, some b :: u_rev,
          (v.map some ++ none :: R').head?.getD none, (v.map some ++ none :: R').tail) := by
  have i1 := sl h
  have i2 := sl h.seq_right
  have i3 := sl h.seq_right.seq_right
  have i4 := sl h.seq_right.seq_right.seq_right
  have i5 := sl h.seq_right.seq_right.seq_right.seq_right
  have i6 := h.seq_right.seq_right.seq_right.seq_right.seq_right
  have s1 := Block.atom_exec i1 (t := (u_rev, some b, v.map some ++ none :: R))
    (t' := write none (u_rev, some b, v.map some ++ none :: R)) rfl
  rw [exits1_app, entry_seq, entry_of_pos (by len_pos), write] at s1
  have s2 := skipFieldRight_exec i2 v u_rev R
  rw [exits1_app, entry_seq] at s2
  obtain ⟨tw, htw, s3⟩ := hw i3
  rw [exits1_app, entry_seq, entry_of_pos (B := skipFieldLeft) (by decide)] at s3
  have s4 := skipFieldLeft_exec i4 v u_rev R'
  rw [exits1_app, entry_seq, entry_of_pos (B := Block.atom _) (by simp)] at s4
  have s5 := Block.atom_exec i5 (t := (u_rev, none, v.map some ++ none :: R'))
    (t' := write (some b) (u_rev, none, v.map some ++ none :: R')) (by cases b <;> simp [action])
  rw [exits1_app, entry_of_pos (by len_pos), write] at s5
  have s6 := Block.atom_exec i6 (t := (u_rev, some b, v.map some ++ none :: R'))
    (t' := right (u_rev, some b, v.map some ++ none :: R')) rfl
  have hall := execComp s1 (execComp s2 (execComp s3 (execComp s4 (execComp s5 s6))))
  refine ⟨1 + ((v.length + 2) + (tw + ((v.length + 2) + (1 + 1)))), by omega, ?_⟩
  simpa [right] using hall

/-- Stream over `src`, appending `f bit` to `acc` across `k_mid` middle fields while preserving `src` and `mid`. -/
def mapScanWord (k_mid : Nat) (f : Bool → Word) : Block 1 :=
  (Block.atom 2).seq
    ((Block.loop (seq3 (Block.branch3 (0, 3) (1, 4) (2, 5))
      (Block.nop.retarget (fun _ => 0))
      ((shuttleBit1 false (acrossFields1 k_mid (appendConst (f false)))).retarget (fun _ => 1))
      ((shuttleBit1 true (acrossFields1 k_mid (appendConst (f true)))).retarget (fun _ => 1)))).seq
      skipFieldLeft)

/-- Execution bound for `mapScanWord mid.length f`: scans `src` without modifying `src`
or `mid`, appending `src.flatMap f` to the rightmost accumulator field `acc`. -/
theorem mapScanWord_exec {p : Program} (mid : List Word) (f : Bool → Word)
    {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (mapScanWord mid.length f) p base exits)
    (src acc : Word) (L : List Symbol) (M : Nat) :
    let mBound := max (f false).length (f true).length + 1
    ∃ t M', t ≤ (src.length + 1) *
        (2 * src.length + 2 * fieldsCost mid + 2 * (acc.length + src.length * mBound) + 3 * mBound + 16) ∧
      Executes (step p)
        (base, L, none, encodeFields (src :: (mid ++ [acc])) ++ blanks M)
        t
        (exits 0, L, none, encodeFields (src :: (mid ++ [acc ++ src.flatMap f])) ++ blanks M') := by
  dsimp only
  set mBound := max (f false).length (f true).length + 1
  set stepCap := 2 * src.length + 2 * fieldsCost mid +
    2 * (acc.length + src.length * mBound) + 3 * mBound + 16
  have ha := sl h
  set loopBlk := Block.loop (seq3 (Block.branch3 (0, 3) (1, 4) (2, 5))
    (Block.nop.retarget (fun _ => 0))
    ((shuttleBit1 false (acrossFields1 mid.length (appendConst (f false)))).retarget (fun _ => 1))
    ((shuttleBit1 true (acrossFields1 mid.length (appendConst (f true)))).retarget (fun _ => 1)))
  have hloop_inst := (sl h.seq_right).loop (by len_pos)
  have hfin := h.seq_right.seq_right
  obtain ⟨hb, _, hcF, hcT⟩ := s3p hloop_inst
  have s_enter := Block.atom_exec ha
    (t := (L, none, encodeFields (src :: (mid ++ [acc])) ++ blanks M))
    (t' := right (L, none, encodeFields (src :: (mid ++ [acc])) ++ blanks M)) rfl
  rw [exits1_app, entry_seq, entry_of_pos (by len_pos)] at s_enter
  have hloop : ∀ (v u : Word) (curAcc : Word) (Mc : Nat),
      u.length + v.length = src.length →
      curAcc.length ≤ acc.length + u.length * mBound →
      ∃ t_l M', t_l ≤ v.length * stepCap + 1 ∧
        Executes (step p)
          (base + 1, u.reverse.map some ++ none :: L,
            (v.map some ++ none :: (encodeFields (mid ++ [curAcc]) ++ blanks Mc)).head?.getD none,
            (v.map some ++ none :: (encodeFields (mid ++ [curAcc]) ++ blanks Mc)).tail)
          t_l
          (base + 1 + loopBlk.len,
            (u ++ v).reverse.map some ++ none :: L, none,
            encodeFields (mid ++ [curAcc ++ v.flatMap f]) ++ blanks M') := by
    intro v
    induction v with
    | nil =>
        intro u curAcc Mc _ _
        set td0 : TapeData := (u.reverse.map some ++ none :: L, none,
          encodeFields (mid ++ [curAcc]) ++ blanks Mc)
        have hs := Block.branch3_exec hb (t := td0) (t' := td0) rfl
        rw [exits3_zero, entry_nop_retarget, exits2_zero, exits1_app, entry_of_pos (by len_pos)] at hs
        exact ⟨1, Mc, by omega, by
          simpa only [td0, Block.atom_len, List.map_nil, List.nil_append, List.head?_cons,
            Option.getD_some, List.tail_cons, List.append_nil, List.flatMap_nil, Nat.add_assoc] using hs⟩
    | cons b v ih =>
        intro u curAcc Mc huv hacc_le
        have hfb_le : (f b).length ≤ mBound := by cases b <;> omega
        set shF := shuttleBit1 false (acrossFields1 mid.length (appendConst (f false)))
        have hs1 : Executes (step p)
            (base + 1, u.reverse.map some ++ none :: L, some b,
              v.map some ++ none :: (encodeFields (mid ++ [curAcc]) ++ blanks Mc)) 1
            (if b then base + 2 + shF.len else base + 2,
              u.reverse.map some ++ none :: L, some b,
              v.map some ++ none :: (encodeFields (mid ++ [curAcc]) ++ blanks Mc)) := by
          cases b
          · set tdf : TapeData := (u.reverse.map some ++ none :: L, some false,
              v.map some ++ none :: (encodeFields (mid ++ [curAcc]) ++ blanks Mc))
            have hs := Block.branch3_exec hb (t := tdf) (t' := tdf) rfl
            rw [exits3_one, entry_of_pos (by len_pos)] at hs
            simpa only [tdf, Bool.false_eq_true, ↓reduceIte, Block.branch3_len, Block.retarget_len,
              Block.nop_len, Block.atom_len, Nat.add_zero, Nat.add_assoc] using hs
          · set tdt : TapeData := (u.reverse.map some ++ none :: L, some true,
              v.map some ++ none :: (encodeFields (mid ++ [curAcc]) ++ blanks Mc))
            have hs := Block.branch3_exec hb (t := tdt) (t' := tdt) rfl
            rw [exits3_two, entry_of_pos (by len_pos)] at hs
            simpa only [tdt, ↓reduceIte, Block.branch3_len, Block.retarget_len,
              Block.nop_len, Block.atom_len, Nat.add_zero, Nat.add_assoc] using hs
        have hsh : ∃ t_s ≤ 2 * v.length + (2 * fieldsCost mid + (2 * curAcc.length + 3 * (f b).length + 4)) + 7,
            Executes (step p)
              (if b then base + 2 + shF.len else base + 2,
                u.reverse.map some ++ none :: L, some b,
                v.map some ++ none :: (encodeFields (mid ++ [curAcc]) ++ blanks Mc))
              t_s
              (base + 1, (u ++ [b]).reverse.map some ++ none :: L,
                (v.map some ++ none :: (encodeFields (mid ++ [curAcc ++ f b]) ++ blanks (Mc - (f b).length))).head?.getD none,
                (v.map some ++ none :: (encodeFields (mid ++ [curAcc ++ f b]) ++ blanks (Mc - (f b).length))).tail) := by
          cases b
          · obtain ⟨ts, hts, hexs⟩ := shuttleBit1_bound false hcF.retarget
              (u.reverse.map some ++ none :: L) v
              (R := encodeFields (mid ++ [curAcc]) ++ blanks Mc)
              (R' := encodeFields (mid ++ [curAcc ++ f false]) ++ blanks (Mc - (f false).length))
              (fun hi => by
                simpa only [encodeFields_append, List.append_assoc] using
                  acrossFields1_bound mid hi (R := encodeFields [curAcc] ++ blanks Mc)
                    (R' := encodeFields [curAcc ++ f false] ++ blanks (Mc - (f false).length))
                    (fun hi2 => appendConst_exec (f false) hi2 curAcc _ Mc))
            exact ⟨ts, hts, by simpa [List.reverse_append, List.append_assoc] using hexs⟩
          · obtain ⟨ts, hts, hexs⟩ := shuttleBit1_bound true hcT.retarget
              (u.reverse.map some ++ none :: L) v
              (R := encodeFields (mid ++ [curAcc]) ++ blanks Mc)
              (R' := encodeFields (mid ++ [curAcc ++ f true]) ++ blanks (Mc - (f true).length))
              (fun hi => by
                simpa only [encodeFields_append, List.append_assoc] using
                  acrossFields1_bound mid hi (R := encodeFields [curAcc] ++ blanks Mc)
                    (R' := encodeFields [curAcc ++ f true] ++ blanks (Mc - (f true).length))
                    (fun hi2 => appendConst_exec (f true) hi2 curAcc _ Mc))
            exact ⟨ts, hts, by
              simpa only [↓reduceIte, exits2_one, Block.branch3_len, Block.retarget_len, Block.nop_len,
                Block.atom_len, Nat.add_zero, Nat.add_assoc, List.reverse_append, List.reverse_cons,
                List.reverse_nil, List.map_append, List.map_cons, List.map_nil,
                List.cons_append, List.nil_append, List.append_assoc] using hexs⟩
        obtain ⟨t_s, hts_le, hex_s⟩ := hsh
        have hcur_next : (curAcc ++ f b).length ≤ acc.length + (u ++ [b]).length * mBound := by
          simp [Nat.add_mul]; omega
        obtain ⟨t_rem, M', ht_rem, hex_rem⟩ :=
          ih (u ++ [b]) (curAcc ++ f b) (Mc - (f b).length) (by simp at huv ⊢; omega) hcur_next
        have hstep_le : 1 + t_s ≤ stepCap := by
          have hv : v.length < src.length := by simp at huv; omega
          have hmul : u.length * mBound ≤ src.length * mBound :=
            Nat.mul_le_mul_right mBound (by simp at huv; omega)
          dsimp only [stepCap]
          omega
        refine ⟨1 + t_s + t_rem, M', ?_, ?_⟩
        · calc 1 + t_s + t_rem ≤ stepCap + (v.length * stepCap + 1) := by omega
            _ = (b :: v).length * stepCap + 1 := by simp [Nat.succ_mul]; omega
        · simpa [List.append_assoc, Nat.add_assoc] using execComp (execComp hs1 hex_s) hex_rem
  obtain ⟨t_l, M', htl_le, hex_l⟩ := hloop src [] acc M (by simp) (by simp)
  simp only [List.reverse_nil, List.map_nil, List.nil_append, List.append_nil] at hex_l s_enter ⊢
  rw [encodeFields_cons, List.append_assoc, List.cons_append] at s_enter
  dsimp only [Block.atom_len, right] at s_enter
  have s_fin := skipFieldLeft_exec hfin src L (encodeFields (mid ++ [acc ++ src.flatMap f]) ++ blanks M')
  refine ⟨1 + (t_l + (src.length + 2)), M', ?_, ?_⟩
  · have : 1 + (src.length + 2) + 1 ≤ stepCap := by dsimp only [stepCap, mBound]; omega
    calc 1 + (t_l + (src.length + 2))
        ≤ src.length * stepCap + (1 + (src.length + 2) + 1) := by omega
      _ ≤ src.length * stepCap + stepCap := by omega
      _ = (src.length + 1) * stepCap := by rw [Nat.succ_mul]
  · simpa only [encodeFields_cons, List.cons_append, List.append_assoc, Block.atom_len,
        Nat.add_assoc] using execComp s_enter (execComp hex_l s_fin)

/-- Shift `z` left by 1 cell across a single leading `none`:
`none :: z.map some ++ none :: R` becomes `z.map some ++ none :: none :: R`. -/
def shiftAcrossBlank : Block 1 :=
  (Block.atom 2).seq ((Block.atom 2).seq
    ((Block.loop (seq3 (Block.branch3 (0, 3) (1, 3) (2, 3))
      (Block.nop.retarget (fun _ => 0))
      (((Block.atom 1).seq ((Block.atom 4).seq ((Block.atom 2).seq (Block.atom 2)))).retarget (fun _ => 1))
      (((Block.atom 1).seq ((Block.atom 5).seq ((Block.atom 2).seq (Block.atom 2)))).retarget (fun _ => 1)))).seq
      ((Block.atom 1).seq skipFieldLeft)))

/-- `shiftAcrossBlank` occupies `14` states. -/
@[simp] theorem shiftAcrossBlank_len : shiftAcrossBlank.len = 14 := rfl

/-- `shiftAcrossBlank` shifts field `z` left by `1` cell across a leading `none` in
exactly `6 * z.length + 6` steps. -/
theorem shiftAcrossBlank_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed shiftAcrossBlank p base exits) (z : Word) (L R : List Symbol) :
    Executes (step p) (base, L, none, none :: (z.map some ++ none :: R))
      (6 * z.length + 6)
      (exits 0, L, none, z.map some ++ none :: none :: R) := by
  have i1 := sl h
  have i2 := sl h.seq_right
  set lBlk := Block.loop (seq3 (Block.branch3 (0, 3) (1, 3) (2, 3))
    (Block.nop.retarget (fun _ => 0))
    (((Block.atom 1).seq ((Block.atom 4).seq ((Block.atom 2).seq (Block.atom 2)))).retarget (fun _ => 1))
    (((Block.atom 1).seq ((Block.atom 5).seq ((Block.atom 2).seq (Block.atom 2)))).retarget (fun _ => 1)))
  have iL := (sl h.seq_right.seq_right).loop (by decide)
  have iBack := sl h.seq_right.seq_right.seq_right
  have iFin := h.seq_right.seq_right.seq_right.seq_right
  obtain ⟨hb, _, hcF, hcT⟩ := s3p iL
  have s1 := Block.atom_exec i1 (t := (L, none, none :: (z.map some ++ none :: R)))
    (t' := right (L, none, none :: (z.map some ++ none :: R))) rfl
  have s2 := Block.atom_exec i2 (t := (none :: L, none, z.map some ++ none :: R))
    (t' := right (none :: L, none, z.map some ++ none :: R)) rfl
  have hloop : ∀ (v u : Word),
      Executes (step p)
        (base + 2, none :: (u.reverse.map some ++ none :: L),
          (v.map some ++ none :: R).head?.getD none, (v.map some ++ none :: R).tail)
        (5 * v.length + 1)
        (base + 2 + lBlk.len, none :: ((u ++ v).reverse.map some ++ none :: L), none, R) := by
    intro v
    induction v with
    | nil =>
        intro u
        set td0 : TapeData := (none :: (u.reverse.map some ++ none :: L), none, R)
        have hs := Block.branch3_exec hb (t := td0) (t' := td0) rfl
        dsimp only at hs
        simpa [td0, entry, lBlk, Block.loop, Nat.add_assoc] using hs
    | cons b v ih =>
        intro u
        set tailR := v.map some ++ none :: R
        set Lprev := u.reverse.map some ++ none :: L
        have hstep5 : Executes (step p)
            (base + 2, none :: Lprev, some b, tailR) 5
            (base + 2, none :: (some b :: Lprev), tailR.head?.getD none, tailR.tail) := by
          cases b
          · have b0 := Block.branch3_exec hb (t := (none :: Lprev, some false, tailR))
              (t' := (none :: Lprev, none, tailR)) rfl
            dsimp only at b0
            have c1 := Block.atom_exec (sl hcF.retarget)
              (t := (none :: Lprev, none, tailR)) (t' := left (none :: Lprev, none, tailR)) rfl
            have c2 := Block.atom_exec (sl hcF.retarget.seq_right)
              (t := (Lprev, none, none :: tailR)) (t' := write (some false) (Lprev, none, none :: tailR)) rfl
            have c3 := Block.atom_exec (sl hcF.retarget.seq_right.seq_right)
              (t := (Lprev, some false, none :: tailR)) (t' := right (Lprev, some false, none :: tailR)) rfl
            have c4 := Block.atom_exec hcF.retarget.seq_right.seq_right.seq_right
              (t := (some false :: Lprev, none, tailR)) (t' := right (some false :: Lprev, none, tailR)) rfl
            simpa [entry, write, left, right, Nat.add_assoc] using
              execComp b0 (execComp c1 (execComp c2 (execComp c3 c4)))
          · have b0 := Block.branch3_exec hb (t := (none :: Lprev, some true, tailR))
              (t' := (none :: Lprev, none, tailR)) rfl
            dsimp only at b0
            have c1 := Block.atom_exec (sl hcT.retarget)
              (t := (none :: Lprev, none, tailR)) (t' := left (none :: Lprev, none, tailR)) rfl
            have c2 := Block.atom_exec (sl hcT.retarget.seq_right)
              (t := (Lprev, none, none :: tailR)) (t' := write (some true) (Lprev, none, none :: tailR)) rfl
            have c3 := Block.atom_exec (sl hcT.retarget.seq_right.seq_right)
              (t := (Lprev, some true, none :: tailR)) (t' := right (Lprev, some true, none :: tailR)) rfl
            have c4 := Block.atom_exec hcT.retarget.seq_right.seq_right.seq_right
              (t := (some true :: Lprev, none, tailR)) (t' := right (some true :: Lprev, none, tailR)) rfl
            simpa [entry, write, left, right, Nat.add_assoc] using
              execComp b0 (execComp c1 (execComp c2 (execComp c3 c4)))
        have hrem := ih (u ++ [b])
        have hrev : (u ++ [b]).reverse.map some ++ none :: L = some b :: Lprev := by
          simp [Lprev]
        rw [hrev] at hrem
        simpa [Lprev, tailR, List.append_assoc,
          Nat.mul_succ, Nat.add_assoc, Nat.add_comm 5] using execComp hstep5 hrem
  have s3 := hloop z []
  simp only [List.nil_append] at s3
  have s4 := Block.atom_exec iBack
    (t := (none :: (z.reverse.map some ++ none :: L), none, R))
    (t' := left (none :: (z.reverse.map some ++ none :: L), none, R)) rfl
  have s5 := skipFieldLeft_exec iFin z L (none :: R)
  have hc : 1 + (1 + ((5 * z.length + 1) + (1 + (z.length + 2)))) = 6 * z.length + 6 := by omega
  rw [← hc]
  simpa [shiftAcrossBlank, lBlk, right, left, entry, Nat.add_assoc] using
    execComp s1 (execComp s2 (execComp s3 (execComp s4 s5)))

/-- Replace `encodeFields [u, w] ++ blanks M` with `encodeFields [w] ++ blanks M'`. -/
def dropFirstField : Block 1 :=
  (Block.loop
    (((Block.atom 2).seq (Block.branch3 (0, 1) (1, 3) (1, 3))).seq2
      (Block.nop.retarget (fun _ => 0))
      (((Block.atom 1).seq (shiftAcrossBlank.seq
        (acrossFields1 1 shiftAcrossBlank))).retarget (fun _ => 1)))).seq
    shiftAcrossBlank

/-- `dropFirstField` deletes `u` and slides `w` leftward over it, turning
`encodeFields [u, w] ++ blanks M` into `encodeFields [w] ++ blanks M'` within quadratic steps. -/
theorem dropFirstField_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed dropFirstField p base exits) (u w : Word) (L : List Symbol) (M : Nat) :
    ∃ t M', t ≤ (u.length + 2) * (8 * u.length + 6 * w.length + 24) ∧
      Executes (step p) (base, L, none, encodeFields [u, w] ++ blanks M)
        t (exits 0, L, none, encodeFields [w] ++ blanks M') := by
  set body : Block 2 := ((Block.atom 2).seq (Block.branch3 (0, 1) (1, 3) (1, 3))).seq2
    (Block.nop.retarget (fun _ => 0))
    (((Block.atom 1).seq (shiftAcrossBlank.seq
      (acrossFields1 1 shiftAcrossBlank))).retarget (fun _ => 1))
  have iL := (sl h).loop (by decide)
  have iFin := h.seq_right
  obtain ⟨hHead, _, hStep⟩ := s2p iL
  have ha_peek := sl hHead
  have hb_peek := hHead.seq_right
  set stepCap := 8 * u.length + 6 * w.length + 24
  have hloop : ∀ (u_cur : Word) (Mc : Nat), u_cur.length ≤ u.length →
      ∃ tl M', tl ≤ u_cur.length * stepCap + 2 ∧
        Executes (step p) (base, L, none, encodeFields [u_cur, w] ++ blanks Mc)
          tl (base + body.len, L, none, none :: (w.map some ++ none :: blanks M')) := by
    intro u_cur
    induction u_cur with
    | nil =>
        intro Mc _
        have s1 := Block.atom_exec ha_peek
          (t := (L, none, none :: (w.map some ++ none :: blanks Mc)))
          (t' := right (L, none, none :: (w.map some ++ none :: blanks Mc))) rfl
        have s2 := Block.branch3_exec hb_peek
          (t := (none :: L, none, w.map some ++ none :: blanks Mc))
          (t' := (L, none, none :: (w.map some ++ none :: blanks Mc))) rfl
        dsimp only at s2
        exact ⟨2, Mc, by omega,
          by simpa [encodeFields, right, left, entry, body, Block.loop, Nat.add_assoc] using execComp s1 s2⟩
    | cons c u' ih =>
        intro Mc hlen
        have s1 := Block.atom_exec ha_peek
          (t := (L, none, some c :: (u'.map some ++ none :: (w.map some ++ none :: blanks Mc))))
          (t' := right (L, none, some c :: (u'.map some ++ none :: (w.map some ++ none :: blanks Mc))))
          rfl
        have s2 : Executes (step p)
            (base + 1, none :: L, some c, u'.map some ++ none :: (w.map some ++ none :: blanks Mc)) 1
            (base + 2, none :: L, none, u'.map some ++ none :: (w.map some ++ none :: blanks Mc)) := by
          cases c
          · have hs := Block.branch3_exec hb_peek
              (t := (none :: L, some false, u'.map some ++ none :: (w.map some ++ none :: blanks Mc)))
              (t' := (none :: L, none, u'.map some ++ none :: (w.map some ++ none :: blanks Mc))) rfl
            dsimp only at hs; simpa [entry, Nat.add_assoc] using hs
          · have hs := Block.branch3_exec hb_peek
              (t := (none :: L, some true, u'.map some ++ none :: (w.map some ++ none :: blanks Mc)))
              (t' := (none :: L, none, u'.map some ++ none :: (w.map some ++ none :: blanks Mc))) rfl
            dsimp only at hs; simpa [entry, Nat.add_assoc] using hs
        have iBack := sl hStep.retarget
        have iSh1 := sl hStep.retarget.seq_right
        have iSh2 := hStep.retarget.seq_right.seq_right
        have s3 := Block.atom_exec iBack
          (t := (none :: L, none, u'.map some ++ none :: (w.map some ++ none :: blanks Mc)))
          (t' := left (none :: L, none, u'.map some ++ none :: (w.map some ++ none :: blanks Mc)))
          rfl
        rw [exits1_app, entry_seq, entry_of_pos (by len_pos), left] at s3
        have s4 := shiftAcrossBlank_exec iSh1 u' L (w.map some ++ none :: blanks Mc)
        rw [exits1_app] at s4
        obtain ⟨t5, ht5, s5⟩ := acrossFields1_bound [u'] iSh2
          (L := L) (R := none :: (w.map some ++ none :: blanks Mc))
          (R' := w.map some ++ none :: blanks (Mc + 1))
          (Bnd := 6 * w.length + 6)
          (fun hi => ⟨6 * w.length + 6, le_rfl,
            by simpa [shiftAcrossBlank, entry] using shiftAcrossBlank_exec hi w _ (blanks Mc)⟩)
        obtain ⟨t_rem, M', ht_rem, s_rem⟩ := ih (Mc + 1) (by simp at hlen; omega)
        have hstep_le : 1 + (1 + (1 + ((6 * u'.length + 6) + t5))) ≤ stepCap := by
          have : fieldsCost [u'] = u'.length + 2 := by simp [fieldsCost]
          have : u'.length < u.length := by simp at hlen; omega
          dsimp only [stepCap]; omega
        refine ⟨(1 + (1 + (1 + ((6 * u'.length + 6) + t5)))) + t_rem, M', ?_, ?_⟩
        · calc _ ≤ stepCap + (u'.length * stepCap + 2) := by omega
            _ = (c :: u').length * stepCap + 2 := by simp [Nat.succ_mul]; omega
        · have h15 := execComp s1 (execComp s2 (execComp s3 (execComp s4 (by simpa [encodeFields] using s5))))
          have h15' : Executes (step p) (base, L, none, encodeFields [c :: u', w] ++ blanks Mc)
              (1 + (1 + (1 + ((6 * u'.length + 6) + t5))))
              (base, L, none, encodeFields [u', w] ++ blanks (Mc + 1)) := by
            simpa [encodeFields, right, entry, Nat.add_assoc] using h15
          exact execComp h15' s_rem
  obtain ⟨tl, M', htl, sl⟩ := hloop u M le_rfl
  have sfin := shiftAcrossBlank_exec iFin w L (blanks M')
  refine ⟨tl + (6 * w.length + 6), M' + 1, ?_, ?_⟩
  · have : 2 + (6 * w.length + 6) ≤ 2 * stepCap := by dsimp only [stepCap]; omega
    calc tl + (6 * w.length + 6)
        ≤ u.length * stepCap + 2 * stepCap := by omega
      _ = (u.length + 2) * stepCap := by rw [Nat.add_mul]
  · simpa [dropFirstField, body, encodeFields] using execComp sl sfin

/-! ### Unary Odometer Wheels, Binary Fuel Construction, and Guarded Simulator Call -/

/-- 2-state loop walking left across `false` cells and overwriting each with `true`
until reaching the delimiting `none`. -/
def resetFalseLeft : Block 1 :=
  Block.loop ((Block.branch3 (0, 3) (1, 5) (1, 5)).seq2
    (Block.nop.retarget (fun _ => 0)) ((Block.atom 1).retarget (fun _ => 1)))

/-- 1-state loop walking left across non-blank cells back onto the preceding `none`. -/
def scanBackLeft : Block 1 :=
  Block.loop (Block.branch3 (0, 3) (1, 1) (1, 1))

/-- `resetFalseLeft` occupies `2` states. -/
@[simp] theorem resetFalseLeft_len : resetFalseLeft.len = 2 := rfl
/-- `scanBackLeft` occupies `1` state. -/
@[simp] theorem scanBackLeft_len : scanBackLeft.len = 1 := rfl

private theorem resetFalseLeft_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed resetFalseLeft p base exits) (L : List Symbol) :
    ∀ (j : Nat) (R : List Symbol),
      Executes (step p)
        (base, (List.replicate j (some false) ++ none :: L).tail,
          (List.replicate j (some false) ++ none :: L).head?.getD none, R)
        (2 * j + 1)
        (exits 0, L, none, List.replicate j (some true) ++ R) := by
  obtain ⟨hb, _, hc1⟩ := (h.loop (by decide)).seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
  intro j
  induction j with
  | zero =>
      intro R
      have hs := Block.branch3_exec hb (t := (L, none, R)) (t' := (L, none, R)) rfl
      dsimp only at hs
      simpa [entry] using hs
  | succ j ih =>
      intro R
      set remL := List.replicate j (some false) ++ none :: L
      have s1 := Block.branch3_exec hb (t := (remL, some false, R)) (t' := (remL, some true, R)) rfl
      dsimp only at s1
      have s2 := Block.atom_exec hc1.retarget (t := (remL, some true, R))
        (t' := left (remL, some true, R)) rfl
      have s12 : Executes (step p) (base, remL, some false, R) 2
          (base, remL.tail, remL.head?.getD none, some true :: R) := by
        simpa [entry, left, Nat.add_assoc] using execComp s1 s2
      have s3 := ih (some true :: R)
      have hrep : List.replicate j (some true) ++ some true :: R =
          List.replicate (j + 1) (some true) ++ R := by simp [List.replicate_succ']
      rw [hrep] at s3
      simpa [remL, List.replicate_succ, Nat.mul_succ, Nat.add_assoc, Nat.add_comm 2] using
        execComp s12 s3

private theorem scanBackLeft_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed scanBackLeft p base exits) (L : List Symbol) :
    ∀ (u : Word) (R : List Symbol),
      Executes (step p)
        (base, (u.map some ++ none :: L).tail, (u.map some ++ none :: L).head?.getD none, R)
        (u.length + 1)
        (exits 0, L, none, u.reverse.map some ++ R) := by
  have hb := h.loop (by decide)
  intro u
  induction u with
  | nil =>
      intro R
      have hs := Block.branch3_exec hb (t := (L, none, R)) (t' := (L, none, R)) rfl
      simpa using hs
  | cons b u ih =>
      intro R
      have hs : Executes (step p) (base, u.map some ++ none :: L, some b, R) 1
          (base, (u.map some ++ none :: L).tail, (u.map some ++ none :: L).head?.getD none,
            some b :: R) := by
        cases b <;> exact Block.branch3_exec hb
          (t := (u.map some ++ none :: L, _, R))
          (t' := left (u.map some ++ none :: L, _, R)) (by simp [action, left])
      simpa [List.length_cons, Nat.add_comm 1, List.reverse_cons, List.append_assoc] using
        execComp hs (ih (some b :: R))

/-- Self-resetting unary odometer wheel on `(replicate j false ++ replicate k true)`:
Exit `0` when `k = 0` (resetting field to `replicate j true`),
Exit `1` when `k = k' + 1` (advancing to `replicate (j + 1) false ++ replicate k' true`). -/
def unaryWheel : Block 2 :=
  (Block.atom 2).seq
    ((Block.loop (Block.branch3 (0, 3) (1, 2) (0, 5))).seq
      ((Block.branch3 (0, 1) (0, 1) (1, 4)).seq2
        (resetFalseLeft.retarget (fun _ => 0))
        (scanBackLeft.retarget (fun _ => 1))))

/-- `unaryWheel` occupies `6` states. -/
@[simp] theorem unaryWheel_len : unaryWheel.len = 6 := rfl

/-- Execution specification of `unaryWheel`: when `k = 0` resets `false^j` to `true^j`
and exits `0` in `3 * j + 3` steps; when `k = k' + 1` flips the first `true` to `false` and
exits `1` in `2 * j + 4` steps. -/
theorem unaryWheel_exec {p : Program} {base : Nat} {exits : Fin 2 → Nat}
    (h : Installed unaryWheel p base exits) (j k : Nat) (L R : List Symbol) :
    (k = 0 →
      Executes (step p)
        (base, L, none, (List.replicate j false).map some ++ none :: R)
        (3 * j + 4)
        (exits 0, L, none, (List.replicate j true).map some ++ none :: R)) ∧
    (∀ k', k = k' + 1 →
      Executes (step p)
        (base, L, none, (List.replicate j false ++ List.replicate (k' + 1) true).map some ++ none :: R)
        (2 * j + 5)
        (exits 1, L, none, (List.replicate (j + 1) false ++ List.replicate k' true).map some ++ none :: R)) := by
  have i1 := sl h
  have iSkip := (sl h.seq_right).loop (by decide)
  obtain ⟨iBr, iC0, iC1⟩ := s2p h.seq_right.seq_right
  have hskip : ∀ (m : Nat) (L' tailS : List Symbol),
      (tailS.head?.getD none ≠ some false) →
      Executes (step p)
        (base + 1, L', (List.replicate m (some false) ++ tailS).head?.getD none,
          (List.replicate m (some false) ++ tailS).tail)
        (m + 1)
        (base + 2, List.replicate m (some false) ++ L', tailS.head?.getD none, tailS.tail) := by
    intro m
    induction m with
    | zero =>
        intro L' tailS hnf
        rcases hhd : tailS.head?.getD none with _ | false | true
        · have hs := Block.branch3_exec iSkip (t := (L', none, tailS.tail))
            (t' := (L', none, tailS.tail)) rfl
          dsimp only at hs; simpa [hhd, entry] using hs
        · exact False.elim (hnf hhd)
        · have hs := Block.branch3_exec iSkip (t := (L', some true, tailS.tail))
            (t' := (L', some true, tailS.tail)) rfl
          dsimp only at hs; simpa [hhd, entry] using hs
    | succ m ih =>
        intro L' tailS hnf
        set remS := List.replicate m (some false) ++ tailS
        have hs := Block.branch3_exec iSkip (t := (L', some false, remS))
          (t' := right (L', some false, remS)) rfl
        dsimp only at hs
        have hs' : Executes (step p) (base + 1, L', some false, remS) 1
            (base + 1, some false :: L', remS.head?.getD none, remS.tail) := by
          simpa only [exits2_one, Block.atom_len, right] using hs
        have h2 := ih (some false :: L') tailS hnf
        have hrep : List.replicate m (some false) ++ some false :: L' =
            List.replicate (m + 1) (some false) ++ L' := by simp [List.replicate_succ']
        rw [hrep] at h2
        simpa [remS, List.replicate_succ, Nat.add_comm 1] using execComp hs' h2
  constructor
  · intro _
    set r0 := (List.replicate j false).map some ++ none :: R
    have s1 := Block.atom_exec i1 (t := (L, none, r0)) (t' := right (L, none, r0)) rfl
    rw [exits1_app, entry_seq, entry_of_pos (by len_pos)] at s1
    have s2 := hskip j (none :: L) (none :: R) (by simp)
    have hr0 : List.replicate j (some false) ++ (none :: R) = r0 := by simp [r0]
    rw [hr0] at s2
    have s3 := Block.branch3_exec iBr
      (t := (List.replicate j (some false) ++ none :: L, none, R))
      (t' := left (List.replicate j (some false) ++ none :: L, none, R)) rfl
    dsimp only at s3
    have s4 := resetFalseLeft_exec iC0.retarget L j (none :: R)
    have hc : 1 + ((j + 1) + (1 + (2 * j + 1))) = 3 * j + 4 := by omega
    rw [← hc]
    simpa [r0, right, left, entry, List.map_replicate, Nat.add_assoc] using
      execComp s1 (execComp s2 (execComp s3 s4))
  · intro k' _
    set tailT := some true :: (List.replicate k' (some true) ++ none :: R)
    set r1 := List.replicate j (some false) ++ tailT
    have s1 := Block.atom_exec i1 (t := (L, none, r1)) (t' := right (L, none, r1)) rfl
    rw [exits1_app, entry_seq, entry_of_pos (by len_pos)] at s1
    have s2 := hskip j (none :: L) tailT (by simp [tailT])
    change Executes _ _ _ _ at s2
    have s3 := Block.branch3_exec iBr
      (t := (List.replicate j (some false) ++ none :: L, some true, List.replicate k' (some true) ++ none :: R))
      (t' := (List.replicate j (some false) ++ none :: L, some false, List.replicate k' (some true) ++ none :: R))
      rfl
    dsimp only at s3
    have s4 := scanBackLeft_exec iC1.retarget L (List.replicate (j + 1) false)
      (List.replicate k' (some true) ++ none :: R)
    simp only [List.replicate_succ, List.map_cons, List.map_replicate, List.cons_append,
      List.head?_cons, Option.getD_some, List.tail_cons, List.length_cons,
      List.length_replicate, List.reverse_cons, List.reverse_replicate] at s4
    have hrepF : List.replicate j (some false) ++ some false :: (List.replicate k' (some true) ++ none :: R) =
        some false :: (List.replicate j (some false) ++ (List.replicate k' (some true) ++ none :: R)) := by
      rw [← List.singleton_append, ← List.append_assoc, ← List.replicate_succ', List.replicate_succ]
      rfl
    have hc : 1 + ((j + 1) + (1 + (j + 1 + 1))) = 2 * j + 5 := by omega
    rw [← hc]
    have hall := execComp s1 (execComp s2 (execComp s3 (by simpa [entry, Nat.add_assoc] using s4)))
    simpa [r1, tailT, right, entry, List.replicate_succ, List.map_append, List.map_replicate,
      hrepF, List.append_assoc, Nat.add_assoc] using hall

/-- Loops `inner` (behind the wheel field) `U` times driven by a `unaryWheel` of width
`U`, resetting the wheel to `1^U` upon completion. -/
def runWheel (inner : Block 1) : Block 1 :=
  Block.loop (unaryWheel.seq2
    (Block.nop.retarget (fun _ => 0))
    ((acrossFields1 1 inner).retarget (fun _ => 1)))

/-- State-count formula for `runWheel inner`. -/
@[simp] theorem runWheel_len (inner : Block 1) : (runWheel inner).len = 6 + (2 + (inner.len + 2)) := by
  simp [runWheel]

/-- Execution bound for `runWheel inner`: advances invariant `Rel 0` to `Rel U` in at
most `(U + 1) * (Bnd + 4 * U + 12)` steps while preserving the wheel field `1^U`. -/
theorem runWheel_exec {p : Program} {inner : Block 1} (U : Nat) (Rel : Nat → List Symbol → Prop)
    (Bnd : Nat)
    (hinner : ∀ (idx : Nat) {bI eI : _}, idx < U → Installed inner p bI eI →
      ∀ (L' R_in : List Symbol), Rel idx R_in →
        ∃ t_i R_out, t_i ≤ Bnd ∧ Rel (idx + 1) R_out ∧
          Executes (step p) (entry inner bI eI, L', none, R_in) t_i (eI 0, L', none, R_out))
    {base : Nat} {exits : Fin 1 → Nat} (h : Installed (runWheel inner) p base exits)
    (L R₀ : List Symbol) (hR₀ : Rel 0 R₀) :
    ∃ t R_f, t ≤ (U + 1) * (Bnd + 4 * U + 12) ∧ Rel U R_f ∧
      Executes (step p) (base, L, none, encodeFields [List.replicate U true] ++ R₀)
        t (exits 0, L, none, encodeFields [List.replicate U true] ++ R_f) := by
  obtain ⟨iW, _, iStep⟩ := (h.loop (by simp)).seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
  set stepCap := Bnd + 4 * U + 12
  have hloop : ∀ (k j : Nat) (R_cur : List Symbol), j + k = U → Rel j R_cur →
      ∃ t R_f, t ≤ k * stepCap + (3 * U + 4) ∧ Rel U R_f ∧
        Executes (step p)
          (base, L, none, (List.replicate j false ++ List.replicate k true).map some ++ none :: R_cur)
          t (exits 0, L, none, (List.replicate U true).map some ++ none :: R_f) := by
    intro k
    induction k with
    | zero =>
        intro j R_cur hjk hRj
        have hj : j = U := by omega
        subst j
        have s0 := (unaryWheel_exec iW U 0 L R_cur).1 rfl
        exact ⟨3 * U + 4, R_cur, by omega, hRj, by simpa [entry] using s0⟩
    | succ k' ih =>
        intro j R_cur hjk hRj
        have s1 := (unaryWheel_exec iW j (k' + 1) L R_cur).2 k' rfl
        set w' := List.replicate (j + 1) false ++ List.replicate k' true
        have hw'_len : w'.length = U := by simp [w']; omega
        have iAc := iStep.retarget
        have hL_inst := sl iAc
        have hM_inst := sl iAc.seq_right
        have hR_inst := iAc.seq_right.seq_right
        have e1 := skipFieldsRight_exec [w'] hL_inst L R_cur
        rw [entry_of_pos (by len_pos), exits1_app, entry_seq] at e1
        obtain ⟨ti, R_next, hti, hRnext, hex_in⟩ :=
          hinner j (by omega) hM_inst (leftStack [w'] L) R_cur hRj
        have e3 := skipFieldsLeft_exec [w'] hR_inst L R_next
        have s2 := execComp e1 (execComp hex_in e3)
        have hfc : fieldsCost [w'] = U + 2 := by simp [fieldsCost, hw'_len]
        let t2 := fieldsCost [w'] + (ti + fieldsCost [w'])
        obtain ⟨t_rem, R_f, ht_rem, hRf, s_rem⟩ := ih (j + 1) R_next (by omega) hRnext
        have hstep_le : (2 * j + 5) + t2 ≤ stepCap := by dsimp only [t2, stepCap]; rw [hfc]; omega
        refine ⟨((2 * j + 5) + t2) + t_rem, R_f, ?_, hRf, ?_⟩
        · calc ((2 * j + 5) + t2) + t_rem
              ≤ stepCap + (k' * stepCap + (3 * U + 4)) := Nat.add_le_add hstep_le ht_rem
            _ = (k' + 1) * stepCap + (3 * U + 4) := step_mul_add stepCap k' (3 * U + 4)
        · rw [exits2_one, entry_of_pos (by len_pos)] at s1
          simp only [encodeFields, List.cons_append, List.nil_append, List.append_assoc,
            List.singleton_append, exits2_one] at s2
          have h12 : Executes (step p)
              (base, L, none, (List.replicate j false ++ List.replicate (k' + 1) true).map some ++ none :: R_cur)
              ((2 * j + 5) + t2)
              (base, L, none, w'.map some ++ none :: R_next) := by
            simpa [w', t2, Nat.add_assoc] using execComp s1 s2
          exact execComp h12 s_rem
  obtain ⟨t, R_f, ht, hRf, hex⟩ := hloop U 0 R₀ (by omega) hR₀
  refine ⟨t, R_f, ?_, hRf, by simpa [encodeFields] using hex⟩
  have : 3 * U + 4 ≤ stepCap := by dsimp only [stepCap]; omega
  calc t ≤ U * stepCap + stepCap := by omega
    _ = (U + 1) * stepCap := by rw [Nat.succ_mul]

/-- `d`-fold nested odometer loop (`d = 0` is `inner`; `d + 1` wraps `nestWheel d inner`
in `runWheel`), executing `inner` `U ^ d` times. -/
def nestWheel : Nat → Block 1 → Block 1
  | 0, inner => inner
  | d + 1, inner => runWheel (nestWheel d inner)

/-- `nestWheel d inner` has length `inner.len + 10 * d`. -/
@[simp] theorem nestWheel_len (d : Nat) (inner : Block 1) :
    (nestWheel d inner).len = inner.len + 10 * d := by
  induction d with
  | zero => simp [nestWheel]
  | succ d ih => simp [nestWheel, ih]; omega

/-- Execution bound for `nestWheel d inner` over `d` wheels of width `U`: advances
`Rel 0` to `Rel (U ^ d)` in at most `(U + 1) ^ d * (Bnd + d * (4 * U + 12))` steps and restores
all `d` wheels to `1^U`. -/
theorem nestWheel_exec {p : Program} :
    ∀ (d U : Nat) {inner : Block 1} (Rel : Nat → List Symbol → Prop) (Bnd : Nat),
      (∀ (idx : Nat) {bI eI : _}, idx < U ^ d → Installed inner p bI eI →
        ∀ (L' R_in : List Symbol), Rel idx R_in →
          ∃ t_i R_out, t_i ≤ Bnd ∧ Rel (idx + 1) R_out ∧
            Executes (step p) (entry inner bI eI, L', none, R_in) t_i (eI 0, L', none, R_out)) →
      ∀ {base : Nat} {exits : Fin 1 → Nat},
        Installed (nestWheel d inner) p base exits →
        ∀ (L R₀ : List Symbol), Rel 0 R₀ →
          ∃ t R_f, t ≤ (U + 1) ^ d * (Bnd + d * (4 * U + 12)) ∧ Rel (U ^ d) R_f ∧
            Executes (step p)
              (entry (nestWheel d inner) base exits, L, none,
                encodeFields (List.replicate d (List.replicate U true)) ++ R₀)
              t
              (exits 0, L, none,
                encodeFields (List.replicate d (List.replicate U true)) ++ R_f)
  | 0, U, inner, Rel, Bnd, hinner, base, exits, h, L, R₀, hR₀ => by
      obtain ⟨ti, R_f, hti, hRf, hex⟩ := hinner 0 (by simp) h L R₀ hR₀
      exact ⟨ti, R_f, by simpa using hti, by simpa using hRf, by simpa [nestWheel] using hex⟩
  | d + 1, U, inner, Rel, Bnd, hinner, base, exits, h, L, R₀, hR₀ => by
      let SubRel (m : Nat) (R_m : List Symbol) : Prop :=
        ∃ R_inner, R_m = encodeFields (List.replicate d (List.replicate U true)) ++ R_inner ∧
          Rel (m * U ^ d) R_inner
      let subBnd := (U + 1) ^ d * (Bnd + d * (4 * U + 12))
      have hsub : ∀ (m : Nat) {bS eS : _}, m < U → Installed (nestWheel d inner) p bS eS →
          ∀ (L' R_in : List Symbol), SubRel m R_in →
            ∃ t_s R_out, t_s ≤ subBnd ∧ SubRel (m + 1) R_out ∧
              Executes (step p) (entry (nestWheel d inner) bS eS, L', none, R_in) t_s
                (eS 0, L', none, R_out) := by
        intro m bS eS hm hiS L' R_in ⟨R_inner, hRin, hRm⟩
        subst hRin
        obtain ⟨ts, R_out_in, hts, hRout, hexs⟩ :=
          nestWheel_exec d U (fun k Rk => Rel (m * U ^ d + k) Rk) Bnd
            (fun k _ _ hk hiI L'' Rin' hRk => by
              have hlt : m * U ^ d + k < U ^ (d + 1) := by
                rw [Nat.pow_succ, Nat.mul_comm (U ^ d) U]
                calc m * U ^ d + k < m * U ^ d + U ^ d := by omega
                  _ = (m + 1) * U ^ d := by rw [Nat.succ_mul]
                  _ ≤ U * U ^ d := Nat.mul_le_mul_right _ (by omega)
              obtain ⟨ti, Ro, hti, hRo, hexi⟩ := hinner (m * U ^ d + k) hlt hiI L'' Rin' hRk
              exact ⟨ti, Ro, hti, by simpa [Nat.add_assoc] using hRo, hexi⟩)
            hiS L' R_inner (by simpa using hRm)
        refine ⟨ts, encodeFields (List.replicate d (List.replicate U true)) ++ R_out_in, hts, ?_, hexs⟩
        exact ⟨R_out_in, rfl, by simpa [Nat.succ_mul] using hRout⟩
      have hent : entry (nestWheel (d + 1) inner) base exits = base := by
        apply entry_of_pos; simp [nestWheel]
      rw [hent]
      obtain ⟨t, R_f_all, ht, ⟨R_f, hRfall, hRf⟩, hex⟩ :=
        runWheel_exec U SubRel subBnd hsub h L
          (encodeFields (List.replicate d (List.replicate U true)) ++ R₀)
          ⟨R₀, rfl, by simpa using hR₀⟩
      subst hRfall
      rw [Nat.mul_comm U (U ^ d), ← Nat.pow_succ] at hRf
      refine ⟨t, R_f, ?_, hRf, by simpa [List.replicate_succ, encodeFields, List.append_assoc] using hex⟩
      have h1 : 1 ≤ (U + 1) ^ d := Nat.one_le_pow d (U + 1) (by omega)
      have h4 : 4 * U + 12 ≤ (U + 1) ^ d * (4 * U + 12) := by
        simpa using Nat.mul_le_mul_right (4 * U + 12) h1
      have hsum : subBnd + 4 * U + 12 ≤ (U + 1) ^ d * (Bnd + (d + 1) * (4 * U + 12)) := by
        calc subBnd + 4 * U + 12
            ≤ subBnd + (U + 1) ^ d * (4 * U + 12) := Nat.add_le_add_left h4 _
          _ = (U + 1) ^ d * (Bnd + (d + 1) * (4 * U + 12)) := by dsimp only [subBnd]; oring
      calc t ≤ (U + 1) * (subBnd + 4 * U + 12) := ht
        _ ≤ (U + 1) * ((U + 1) ^ d * (Bnd + (d + 1) * (4 * U + 12))) := Nat.mul_le_mul_left _ hsum
        _ = (U + 1) ^ (d + 1) * (Bnd + (d + 1) * (4 * U + 12)) := by
            rw [Nat.pow_succ, Nat.mul_comm ((U + 1) ^ d) (U + 1), Nat.mul_assoc]

/-- Little-endian in-place binary increment (`replicate j true ++ false :: u` -> `replicate j false ++ true :: u`). -/
def binaryIncField : Block 1 :=
  (Block.atom 2).seq
    ((Block.loop ((Block.branch3 (0, 1) (0, 5) (1, 4)).seq2
      (Block.nop.retarget (fun _ => 0)) ((Block.atom 2).retarget (fun _ => 1)))).seq
      scanBackLeft)

/-- `binaryIncField` occupies `4` states. -/
@[simp] theorem binaryIncField_len : binaryIncField.len = 4 := rfl

/-- The little-endian value of any bit word `bits` is strictly less than
`2 ^ bits.length`. -/
theorem value_lt_two_pow (bits : Word) :
    PNP.BinaryCounter.value bits < 2 ^ bits.length := by
  induction bits with
  | nil => simp [PNP.BinaryCounter.value]
  | cons b bs ih =>
      cases b <;> simp [PNP.BinaryCounter.value, Nat.pow_succ] <;> omega

/-- The all-ones word of length `n` has value `2 ^ n - 1` (`value + 1 = 2 ^ n`). -/
theorem value_all_ones_eq (n : Nat) :
    PNP.BinaryCounter.value (List.replicate n true) + 1 = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [List.replicate_succ, PNP.BinaryCounter.value, ↓reduceIte, Nat.pow_succ]
      omega

/-- Any bit word whose value is strictly below `2 ^ bits.length - 1` decomposes as
`true^j ++ false :: u` at its lowest zero bit. -/
theorem exists_zero_bit_of_value_lt {bits : Word}
    (hlt : PNP.BinaryCounter.value bits + 1 < 2 ^ bits.length) :
    ∃ j u, bits = List.replicate j true ++ false :: u := by
  induction bits with
  | nil => simp [PNP.BinaryCounter.value] at hlt
  | cons b bs ih =>
      cases b with
      | false => exact ⟨0, bs, rfl⟩
      | true =>
          simp only [PNP.BinaryCounter.value, ↓reduceIte, List.length_cons, Nat.pow_succ] at hlt
          obtain ⟨j, u, rfl⟩ := ih (by omega)
          exact ⟨j + 1, u, by simp [List.replicate_succ]⟩

/-- Execution specification of `binaryIncField`: provided `value bits + 1 < 2 ^ bits.length`,
increments `bits` in place without changing its width in at most `2 * bits.length + 5` steps. -/
theorem binaryIncField_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed binaryIncField p base exits) (bits : Word) (L R : List Symbol)
    (hlt : PNP.BinaryCounter.value bits + 1 < 2 ^ bits.length) :
    ∃ out t, t ≤ 3 * bits.length + 4 ∧ out.length = bits.length ∧
      PNP.BinaryCounter.value out = PNP.BinaryCounter.value bits + 1 ∧
      Executes (step p) (base, L, none, bits.map some ++ none :: R)
        t (exits 0, L, none, out.map some ++ none :: R) := by
  obtain ⟨j, u, rfl⟩ := exists_zero_bit_of_value_lt hlt
  have i1 := sl h
  obtain ⟨iBr, _, iAdv⟩ := (sl h.seq_right).loop (by decide)
    |>.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
  have iRet := h.seq_right.seq_right
  have hflip : ∀ (m : Nat) (L' : List Symbol),
      Executes (step p)
        (base + 1, L', (List.replicate m (some true) ++ some false :: (u.map some ++ none :: R)).head?.getD none,
          (List.replicate m (some true) ++ some false :: (u.map some ++ none :: R)).tail)
        (2 * m + 1)
        (base + 3, List.replicate m (some false) ++ L', some true, u.map some ++ none :: R) := by
    intro m
    induction m with
    | zero =>
        intro L'
        have hs := Block.branch3_exec iBr (t := (L', some false, u.map some ++ none :: R))
          (t' := (L', some true, u.map some ++ none :: R)) rfl
        dsimp only at hs; simpa [entry, Nat.add_assoc] using hs
    | succ m ih =>
        intro L'
        set rem := List.replicate m (some true) ++ some false :: (u.map some ++ none :: R)
        have hs1 := Block.branch3_exec iBr (t := (L', some true, rem))
          (t' := (L', some false, rem)) rfl
        dsimp only at hs1
        have hs2 := Block.atom_exec iAdv.retarget (t := (L', some false, rem))
          (t' := right (L', some false, rem)) rfl
        have h12 : Executes (step p) (base + 1, L', some true, rem) 2
            (base + 1, some false :: L', rem.head?.getD none, rem.tail) := by
          simpa [entry, right, Nat.add_assoc] using execComp hs1 hs2
        have h3 := ih (some false :: L')
        have hrep : List.replicate m (some false) ++ some false :: L' =
            List.replicate (m + 1) (some false) ++ L' := by simp [List.replicate_succ']
        rw [hrep] at h3
        simpa [rem, List.replicate_succ, Nat.mul_succ, Nat.add_assoc, Nat.add_comm 2] using
          execComp h12 h3
  set r_in := (List.replicate j true ++ false :: u).map some ++ none :: R
  have s1 := Block.atom_exec i1 (t := (L, none, r_in)) (t' := right (L, none, r_in)) rfl
  rw [exits1_app, entry_seq, entry_of_pos (by len_pos)] at s1
  dsimp only [Block.atom_len, right, r_in] at s1
  simp only [List.map_append, List.map_replicate, List.map_cons, List.cons_append, List.append_assoc] at s1
  have s2 := hflip j (none :: L)
  have s3 := scanBackLeft_exec iRet L (true :: List.replicate j false) (u.map some ++ none :: R)
  simp only [List.map_cons, List.map_replicate, List.cons_append, List.head?_cons,
    Option.getD_some, List.tail_cons, List.length_cons, List.length_replicate,
    List.reverse_cons, List.reverse_replicate, List.append_assoc, List.singleton_append] at s3
  change Executes (step p) (base + 3, _, _, _) _ _ at s3
  refine ⟨List.replicate j false ++ true :: u, 1 + ((2 * j + 1) + (j + 1 + 1)),
    by simp; omega, by simp, (PNP.BinaryCounter.positive_value j u).symm, ?_⟩
  simpa [r_in, List.map_append, List.map_replicate, List.append_assoc, Nat.add_assoc] using
    execComp s1 (execComp s2 s3)

/-- Non-blank pair encoding of arena symbols and guards. -/
def encSymPair : Symbol → Word
  | none => [false, true]
  | some false => [false, false]
  | some true => [true, false]

/-- Decodes a 2-bit pair from the non-blank arena representation back into two tape
symbols (`(true, true)` decodes to a guard blank pair `[none, none]`). -/
def decBitPair : Bool → Bool → List Symbol
  | false, false => [some false, some false]
  | true, false => [some true, some false]
  | false, true => [none, some false]
  | true, true => [none, none]

/-- Flattens a list of Boolean pairs `(b₁, b₂)` into a bit word of twice the length. -/
def flatPairs (ps : List (Bool × Bool)) : Word :=
  ps.flatMap fun p => [p.1, p.2]

/-- Decodes a list of Boolean pairs via `decBitPair` into the paired-cell tape layout. -/
def decPairs (ps : List (Bool × Bool)) : List Symbol :=
  ps.flatMap fun p => decBitPair p.1 p.2

/-- `flatPairs [] = []`. -/
@[simp] theorem flatPairs_nil : flatPairs [] = [] := rfl
/-- `flatPairs` distributes over list concatenation. -/
@[simp] theorem flatPairs_append (xs ys : List (Bool × Bool)) :
    flatPairs (xs ++ ys) = flatPairs xs ++ flatPairs ys := List.flatMap_append
/-- `decPairs [] = []`. -/
@[simp] theorem decPairs_nil : decPairs [] = [] := rfl
/-- `decPairs` distributes over list concatenation. -/
@[simp] theorem decPairs_append (xs ys : List (Bool × Bool)) :
    decPairs (xs ++ ys) = decPairs xs ++ decPairs ys := List.flatMap_append

/-- Relating symbol-to-pair encoding with `encSymPair` and `MovingPacketSimulator.pairs`:
`flatPairs ps = xs.flatMap encSymPair` and `decPairs ps = pairs xs`. -/
theorem symToPair_spec (xs : List Symbol) :
    let ps := xs.map fun s => match s with
      | none => (false, true)
      | some false => (false, false)
      | some true => (true, false)
    flatPairs ps = xs.flatMap encSymPair ∧ decPairs ps = pairs xs := by
  induction xs with
  | nil => exact ⟨rfl, rfl⟩
  | cons s xs ih =>
      rcases s with _ | false | true <;>
        simpa [flatPairs, decPairs, encSymPair, decBitPair, pairs] using ih

/-- `K` guard pairs `(true, true)` flatten to `true^(2*K)` and decode to `blanks (2*K)`. -/
theorem guardPairs_spec (K : Nat) :
    let ps := List.replicate K (true, true)
    flatPairs ps = List.replicate (2 * K) true ∧ decPairs ps = blanks (2 * K) := by
  induction K with
  | zero => exact ⟨rfl, rfl⟩
  | succ K ih =>
      have h1 : flatPairs (List.replicate (K + 1) (true, true)) =
          true :: true :: flatPairs (List.replicate K (true, true)) := rfl
      have h2 : decPairs (List.replicate (K + 1) (true, true)) =
          none :: none :: decPairs (List.replicate K (true, true)) := rfl
      have hr1 : List.replicate (2 * (K + 1)) true = true :: true :: List.replicate (2 * K) true := by
        rw [show 2 * (K + 1) = 2 + 2 * K by omega, List.replicate_add]; rfl
      have hr2 : blanks (2 * (K + 1)) = none :: none :: blanks (2 * K) :=
        PNP.FramedCallLayout.blanks_two K
      exact ⟨by rw [h1, ih.1, hr1], by rw [h2, ih.2, hr2]⟩

private def writePairStep (op1 op2 : Nat) : Block 1 :=
  (Block.atom op1).seq ((Block.atom 2).seq ((Block.atom op2).seq ((Block.atom 1).seq (Block.atom 1))))

/-- `writePairStep op1 op2` occupies `5` states. -/
@[simp] theorem writePairStep_len (op1 op2 : Nat) : (writePairStep op1 op2).len = 5 := rfl

private theorem writePairStep_exec {p : Program} {op1 op2 : Nat} {s1 s2 : Symbol}
    (ha1 : ∀ td, action op1 td = some (write s1 td))
    (ha2 : ∀ td, action op2 td = some (write s2 td))
    {base : Nat} {exits : Fin 1 → Nat} (h : Installed (writePairStep op1 op2) p base exits)
    (b1 b2 : Bool) (L_rest R_dec : List Symbol) :
    Executes (step p) (base, L_rest, some b1, some b2 :: R_dec) 5
      (exits 0, L_rest.tail, L_rest.head?.getD none, s1 :: s2 :: R_dec) := by
  have i1 := sl h
  have i2 := sl h.seq_right
  have i3 := sl h.seq_right.seq_right
  have i4 := sl h.seq_right.seq_right.seq_right
  have i5 := h.seq_right.seq_right.seq_right.seq_right
  have e1 := Block.atom_exec i1 (t := (L_rest, some b1, some b2 :: R_dec)) (ha1 _)
  rw [exits1_app, entry_seq, entry_of_pos (by len_pos), write] at e1
  have e2 := Block.atom_exec i2 (t := (L_rest, s1, some b2 :: R_dec))
    (t' := right (L_rest, s1, some b2 :: R_dec)) rfl
  rw [exits1_app, entry_seq, entry_of_pos (by len_pos)] at e2
  dsimp only [right, List.head?_cons, Option.getD_some, List.tail_cons] at e2
  have e3 := Block.atom_exec i3 (t := (s1 :: L_rest, some b2, R_dec)) (ha2 _)
  rw [exits1_app, entry_seq, entry_of_pos (by len_pos), write] at e3
  have e4 := Block.atom_exec i4 (t := (s1 :: L_rest, s2, R_dec))
    (t' := left (s1 :: L_rest, s2, R_dec)) rfl
  rw [exits1_app, entry_of_pos (by len_pos)] at e4
  dsimp only [left, List.head?_cons, Option.getD_some, List.tail_cons] at e4
  have e5 := Block.atom_exec i5 (t := (L_rest, s1, s2 :: R_dec))
    (t' := left (L_rest, s1, s2 :: R_dec)) rfl
  simpa [left] using execComp e1 (execComp e2 (execComp e3 (execComp e4 e5)))

/-- Decode `encodeFields [true :: flatPairs ps] ++ blanks M` in-place from right to left into
`some true :: decPairs ps ++ blanks (M + 1)`. -/
def decodeArenaPairs : Block 1 :=
  skipFieldRight.seq ((Block.atom 1).seq
    (Block.loop (seq3 (Block.branch3 (0, 3) (1, 4) (2, 5))
      (Block.nop.retarget (fun _ => 0))
      (((Block.atom 1).seq (seq3 (Block.branch3 (0, 3) (1, 4) (2, 5))
        (Block.nop.retarget (fun _ => 0))
        ((writePairStep 4 4).retarget (fun _ => 1))
        ((writePairStep 5 4).retarget (fun _ => 1)))) )
      (((Block.atom 1).seq (seq3 (Block.branch3 (0, 3) (1, 4) (2, 5))
        (Block.nop.retarget (fun _ => 0))
        ((writePairStep 3 4).retarget (fun _ => 1))
        ((writePairStep 3 3).retarget (fun _ => 1))))))))

/-- `decodeArenaPairs` decodes `true :: flatPairs ps` in place from right to left into
`some true :: decPairs ps ++ blanks (M + 1)` in `9 * ps.length + 5` steps. -/
theorem decodeArenaPairs_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed decodeArenaPairs p base exits) (ps : List (Bool × Bool))
    (L : List Symbol) (M : Nat) :
    Executes (step p) (base, L, none, encodeFields [true :: flatPairs ps] ++ blanks M)
      (10 * ps.length + 7)
      (exits 0, L, none, some true :: (decPairs ps ++ blanks (M + 1))) := by
  have iSkip := sl h
  have iLeft := sl h.seq_right
  have iLoop := h.seq_right.seq_right.loop (by simp)
  obtain ⟨hbOut, _, hcB2F, hcB2T⟩ := s3p iLoop
  have hF_left := sl hcB2F
  obtain ⟨hbF, _, hwFF, hwTF⟩ := s3p hcB2F.seq_right
  have hT_left := sl hcB2T
  obtain ⟨hbT, _, hwFT, hwTT⟩ := s3p hcB2T.seq_right
  have hrev_loop : ∀ (rps : List (Bool × Bool)) (R_dec : List Symbol),
      let w_rem := true :: flatPairs rps.reverse
      Executes (step p)
        (base + 3, (w_rem.reverse.map some ++ none :: L).tail,
          (w_rem.reverse.map some ++ none :: L).head?.getD none, R_dec)
        (8 * rps.length + 3)
        (exits 0, L, none, some true :: (decPairs rps.reverse ++ R_dec)) := by
    intro rps
    induction rps with
    | nil =>
        intro R_dec
        dsimp only [List.reverse_nil, flatPairs_nil, decPairs_nil, List.reverse_singleton,
          List.map_singleton, List.singleton_append, List.tail_cons, List.head?_cons, Option.getD_some]
        have s1 := Block.branch3_exec hbOut (t := (none :: L, some true, R_dec))
          (t' := (none :: L, some true, R_dec)) rfl
        dsimp only at s1
        rw [exits3_two, entry_of_pos (by len_pos)] at s1
        have s2 := Block.atom_exec hT_left (t := (none :: L, some true, R_dec))
          (t' := left (none :: L, some true, R_dec)) rfl
        rw [exits1_app, entry_of_pos (by len_pos)] at s2
        dsimp only [left, List.head?_cons, Option.getD_some, List.tail_cons] at s2
        have s3 := Block.branch3_exec hbT (t := (L, none, some true :: R_dec))
          (t' := (L, none, some true :: R_dec)) rfl
        dsimp only at s3
        simpa [entry, Nat.add_assoc] using execComp s1 (execComp s2 s3)
    | cons pr rps ih =>
        intro R_dec
        rcases pr with ⟨b1, b2⟩
        let w_sub := true :: flatPairs rps.reverse
        let L_sub := w_sub.reverse.map some ++ none :: L
        have hhead : ((true :: flatPairs ((b1, b2) :: rps).reverse).reverse.map some ++ none :: L) =
            some b2 :: some b1 :: L_sub := by
          simp [w_sub, L_sub, flatPairs_append, flatPairs, List.reverse_append, List.append_assoc]
        have hstep8 : Executes (step p)
            (base + 3, some b1 :: L_sub, some b2, R_dec) 8
            (base + 3, L_sub.tail, L_sub.head?.getD none, decBitPair b1 b2 ++ R_dec) := by
          cases b2
          · have s1 := Block.branch3_exec hbOut (t := (some b1 :: L_sub, some false, R_dec))
              (t' := (some b1 :: L_sub, some false, R_dec)) rfl
            dsimp only at s1; rw [exits3_one, entry_of_pos (by len_pos)] at s1
            have s2 := Block.atom_exec hF_left (t := (some b1 :: L_sub, some false, R_dec))
              (t' := left (some b1 :: L_sub, some false, R_dec)) rfl
            rw [exits1_app, entry_of_pos (by len_pos)] at s2
            dsimp only [left, List.head?_cons, Option.getD_some, List.tail_cons] at s2
            cases b1
            · have s3 := Block.branch3_exec hbF (t := (L_sub, some false, some false :: R_dec))
                (t' := (L_sub, some false, some false :: R_dec)) rfl
              dsimp only at s3
              have s4 := writePairStep_exec (s1 := some false) (s2 := some false)
                (fun _ => rfl) (fun _ => rfl) hwFF.retarget false false L_sub R_dec
              simpa [decBitPair, entry, Nat.add_assoc] using execComp s1 (execComp s2 (execComp s3 s4))
            · have s3 := Block.branch3_exec hbF (t := (L_sub, some true, some false :: R_dec))
                (t' := (L_sub, some true, some false :: R_dec)) rfl
              dsimp only at s3
              have s4 := writePairStep_exec (s1 := some true) (s2 := some false)
                (fun _ => rfl) (fun _ => rfl) hwTF.retarget true false L_sub R_dec
              simpa [decBitPair, entry, Nat.add_assoc] using execComp s1 (execComp s2 (execComp s3 s4))
          · have s1 := Block.branch3_exec hbOut (t := (some b1 :: L_sub, some true, R_dec))
              (t' := (some b1 :: L_sub, some true, R_dec)) rfl
            dsimp only at s1; rw [exits3_two, entry_of_pos (by len_pos)] at s1
            have s2 := Block.atom_exec hT_left (t := (some b1 :: L_sub, some true, R_dec))
              (t' := left (some b1 :: L_sub, some true, R_dec)) rfl
            rw [exits1_app, entry_of_pos (by len_pos)] at s2
            dsimp only [left, List.head?_cons, Option.getD_some, List.tail_cons] at s2
            cases b1
            · have s3 := Block.branch3_exec hbT (t := (L_sub, some false, some true :: R_dec))
                (t' := (L_sub, some false, some true :: R_dec)) rfl
              dsimp only at s3
              have s4 := writePairStep_exec (s1 := none) (s2 := some false)
                (fun _ => rfl) (fun _ => rfl) hwFT.retarget false true L_sub R_dec
              simpa [decBitPair, entry, Nat.add_assoc] using execComp s1 (execComp s2 (execComp s3 s4))
            · have s3 := Block.branch3_exec hbT (t := (L_sub, some true, some true :: R_dec))
                (t' := (L_sub, some true, some true :: R_dec)) rfl
              dsimp only at s3
              have s4 := writePairStep_exec (s1 := none) (s2 := none)
                (fun _ => rfl) (fun _ => rfl) hwTT.retarget true true L_sub R_dec
              simpa [decBitPair, entry, Nat.add_assoc] using execComp s1 (execComp s2 (execComp s3 s4))
        have s_rem := ih (decBitPair b1 b2 ++ R_dec)
        dsimp only at s_rem ⊢
        rw [hhead, List.head?_cons, Option.getD_some, List.tail_cons]
        have hdec : decPairs ((b1, b2) :: rps).reverse ++ R_dec =
            decPairs rps.reverse ++ (decBitPair b1 b2 ++ R_dec) := by
          simp [List.reverse_cons, decPairs_append, decPairs, List.append_assoc]
        rw [hdec]
        simpa [w_sub, L_sub, List.length_cons, Nat.mul_succ, Nat.add_assoc, Nat.add_comm 8] using
          execComp hstep8 s_rem
  set w_all := true :: flatPairs ps
  have s_skip := skipFieldRight_exec iSkip w_all L (blanks M)
  rw [exits1_app, entry_seq, entry_of_pos (by len_pos)] at s_skip
  have s_left := Block.atom_exec iLeft (t := (w_all.reverse.map some ++ none :: L, none, blanks M))
    (t' := left (w_all.reverse.map some ++ none :: L, none, blanks M)) rfl
  rw [exits1_app, entry_of_pos (by len_pos)] at s_left
  have s_loop := hrev_loop ps.reverse (blanks (M + 1))
  simp only [List.reverse_reverse, List.length_reverse] at s_loop
  have hw_len : w_all.length = 2 * ps.length + 1 := by
    dsimp only [w_all, List.length_cons]
    induction ps with
    | nil => rfl
    | cons _ ps' ih => simp [flatPairs, ih]; omega
  have hc : (w_all.length + 2) + (1 + (8 * ps.length + 3)) = 10 * ps.length + 7 := by omega
  rw [← hc]
  simpa [w_all, encodeFields, left, Nat.add_assoc] using execComp s_skip (execComp s_left s_loop)

/-- `fieldsCost` is additive over list concatenation `xs ++ ys`. -/
@[simp] theorem fieldsCost_append (xs ys : List Word) :
    fieldsCost (xs ++ ys) = fieldsCost xs + fieldsCost ys := by
  induction xs with
  | nil => simp [fieldsCost]
  | cons x xs ih => simp [fieldsCost, ih]; omega

/-- Existential postcondition variant of `acrossFields1_bound`: lifts a `P R'`
execution guarantee of `B` across `ws` with `2 * fieldsCost ws` travel overhead. -/
theorem acrossFields1_exists {p : Program} {B : Block 1} (ws : List Word)
    {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (acrossFields1 ws.length B) p base exits)
    {L R : List Symbol} {P : List Symbol → Prop} {Bnd : Nat}
    (hB : ∀ {bB eB}, Installed B p bB eB →
      ∃ t R', t ≤ Bnd ∧ P R' ∧
        Executes (step p) (entry B bB eB, leftStack ws L, none, R) t (eB 0, leftStack ws L, none, R')) :
    ∃ t R', t ≤ 2 * fieldsCost ws + Bnd ∧ P R' ∧
      Executes (step p) (entry (acrossFields1 ws.length B) base exits, L, none, encodeFields ws ++ R)
        t (exits 0, L, none, encodeFields ws ++ R') := by
  have hL := sl h
  have hM := sl h.seq_right
  have hR := h.seq_right.seq_right
  have e1 := skipFieldsRight_exec ws hL L R
  obtain ⟨tB, R', htB, hP, e2⟩ := hB hM
  have e3 := skipFieldsLeft_exec ws hR L R'
  rw [exits1_app, entry_seq] at e1
  refine ⟨fieldsCost ws + (tB + fieldsCost ws), R', by omega, hP, ?_⟩
  rw [acrossFields1, entry_seq, entry_seq]
  simpa [Nat.add_assoc] using execComp e1 (execComp e2 e3)

/-- Exact execution lemma for `acrossFields3 ws.length B`, routing any 3-way exit `ei`
back across `ws` in `2 * fieldsCost ws + t + 1` steps. -/
theorem acrossFields3_exec {p : Program} {B : Block 3} (ws : List Word)
    {base : Nat} {exits : Fin 3 → Nat}
    (h : Installed (acrossFields3 ws.length B) p base exits)
    {L R R' : List Symbol} {t : Nat} {ei : Fin 3}
    (hB : ∀ {bB eB}, Installed B p bB eB →
      Executes (step p) (bB, leftStack ws L, none, R) t (eB ei, leftStack ws L, none, R')) :
    Executes (step p) (entry (acrossFields3 ws.length B) base exits, L, none, encodeFields ws ++ R)
      (2 * fieldsCost ws + t + 1) (exits ei, L, none, encodeFields ws ++ R') := by
  have hL := sl h
  obtain ⟨hM, hC0, hC1, hC2⟩ := s3p h.seq_right
  have e1 := skipFieldsRight_exec ws hL L R
  have e2 := hB hM
  have hentM : entry (seq3 B
      (((Block.atom 3).seq (repSeq ws.length skipFieldLeft)).retarget (fun _ => 0))
      (((Block.atom 3).seq (repSeq ws.length skipFieldLeft)).retarget (fun _ => 1))
      (((Block.atom 3).seq (repSeq ws.length skipFieldLeft)).retarget (fun _ => 2)))
      (base + (repSeq ws.length skipFieldRight).len) exits =
      base + (repSeq ws.length skipFieldRight).len := by
    apply entry_of_pos; simp
  rw [exits1_app, hentM] at e1
  rw [acrossFields3, entry_seq, hentM]
  have hc : fieldsCost ws + (t + (1 + fieldsCost ws)) = 2 * fieldsCost ws + t + 1 := by omega
  rcases ei with ⟨_ | _ | _, hlt⟩
  · have ea := Block.atom_exec (sl hC0.retarget)
      (t := (leftStack ws L, none, R')) (t' := (leftStack ws L, none, R')) rfl
    have e3 := skipFieldsLeft_exec ws hC0.retarget.seq_right L R'
    have he0 : (⟨0, hlt⟩ : Fin 3) = 0 := rfl
    rw [he0, exits3_zero, entry_of_pos (by len_pos)] at e2
    rw [he0, ← hc]
    simpa [entry, Nat.add_assoc] using execComp e1 (execComp e2 (execComp ea e3))
  · have ea := Block.atom_exec (sl hC1.retarget)
      (t := (leftStack ws L, none, R')) (t' := (leftStack ws L, none, R')) rfl
    have e3 := skipFieldsLeft_exec ws hC1.retarget.seq_right L R'
    have he1 : (⟨1, hlt⟩ : Fin 3) = 1 := rfl
    rw [he1, exits3_one, entry_of_pos (by len_pos)] at e2
    rw [he1, ← hc]
    simpa [entry, Nat.add_assoc] using execComp e1 (execComp e2 (execComp ea e3))
  · have ea := Block.atom_exec (sl hC2.retarget)
      (t := (leftStack ws L, none, R')) (t' := (leftStack ws L, none, R')) rfl
    have e3 := skipFieldsLeft_exec ws hC2.retarget.seq_right L R'
    have he2 : (⟨_ + 2, hlt⟩ : Fin 3) = 2 := by ext; simp; omega
    rw [he2, exits3_two, entry_of_pos (by len_pos)] at e2
    rw [he2, ← hc]
    simpa [entry, Nat.add_assoc] using execComp e1 (execComp e2 (execComp ea e3))

private theorem wipeFieldsLeft_rev {p : Program} :
    ∀ (rws : List Word) {base : Nat} {exits : Fin 1 → Nat}
      (_h : Installed (repSeq rws.length wipeFieldLeft) p base exits) (L : List Symbol) (M : Nat),
      ∃ t M', t ≤ 2 * fieldsCost rws.reverse ∧
        Executes (step p)
          (entry (repSeq rws.length wipeFieldLeft) base exits, leftStack rws.reverse L, none, blanks M)
          t (exits 0, L, none, blanks M')
  | [], _, _, _, L, M => ⟨0, M, by simp [fieldsCost], by simpa [repSeq] using Executes.refl _⟩
  | w :: rws, base, exits, h, L, M => by
      have hw1 := sl h
      have hw2 := h.seq_right
      have s1 := wipeFieldLeft_exec hw1 w (leftStack rws.reverse L) M
      rw [exits1_app] at s1
      obtain ⟨t2, M', ht2, s2⟩ := wipeFieldsLeft_rev rws hw2 L (w.length + 1 + M)
      refine ⟨(2 * w.length + 2) + t2, M', ?_, ?_⟩
      · simp only [List.reverse_cons, fieldsCost_append, fieldsCost]; omega
      · have hent : entry (repSeq (w :: rws).length wipeFieldLeft) base exits = base := by
          apply entry_of_pos; simp [repSeq]
        rw [hent]
        simpa [List.reverse_cons, leftStack_append, leftStack] using execComp s1 s2

/-- `repSeq ws.length wipeFieldLeft` erases all fields in `ws` from right to left back
to `blanks` within `2 * fieldsCost ws` steps. -/
theorem wipeFieldsLeft_exec {p : Program} (ws : List Word) {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (repSeq ws.length wipeFieldLeft) p base exits) (L : List Symbol) (M : Nat) :
    ∃ t M', t ≤ 2 * fieldsCost ws ∧
      Executes (step p) (entry (repSeq ws.length wipeFieldLeft) base exits, leftStack ws L, none, blanks M)
        t (exits 0, L, none, blanks M') := by
  have hr : ws.reverse.length = ws.length := List.length_reverse
  have h' : Installed (repSeq ws.reverse.length wipeFieldLeft) p base exits := hr ▸ h
  simpa [hr, List.reverse_reverse] using wipeFieldsLeft_rev ws.reverse h' L M

/-- Tape invariant asserting the head sits on `none` between left stack `L` and
`encodeFields ws ++ blanks M` for some blank tail length `M`. -/
def FieldState (L : List Symbol) (ws : List Word) (td : TapeData) : Prop :=
  ∃ M, td = (L, none, encodeFields ws ++ blanks M)

/-- Right-associated sequential composition of a list of 1-exit blocks (`Block.nop`
for `[]`). -/
def seqList : List (Block 1) → Block 1
  | [] => Block.nop
  | B :: Bs => B.seq (seqList Bs)

/-- `seqList [] = Block.nop`. -/
@[simp] theorem seqList_nil : seqList [] = Block.nop := rfl
/-- `seqList (B :: Bs) = B.seq (seqList Bs)`. -/
@[simp] theorem seqList_cons (B : Block 1) (Bs : List (Block 1)) :
    seqList (B :: Bs) = B.seq (seqList Bs) := rfl

/-- Compositional step-bound rule for `A.seq B` chaining intermediate tape predicate
`P₁` to final predicate `P₂` with step budget `B₁ + B₂`. -/
theorem seq_bound {p : Program} {A B : Block 1} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (A.seq B) p base exits) {c₀ : TapeData} {P₁ P₂ : TapeData → Prop} {B₁ B₂ : Nat}
    (hA : ∀ {bA eA}, Installed A p bA eA →
      ∃ t₁ c₁, t₁ ≤ B₁ ∧ P₁ c₁ ∧ Executes (step p) (entry A bA eA, c₀) t₁ (eA 0, c₁))
    (hB : ∀ c₁, P₁ c₁ → ∀ {bB eB}, Installed B p bB eB →
      ∃ t₂ c₂, t₂ ≤ B₂ ∧ P₂ c₂ ∧ Executes (step p) (entry B bB eB, c₁) t₂ (eB 0, c₂)) :
    ∃ t c₂, t ≤ B₁ + B₂ ∧ P₂ c₂ ∧ Executes (step p) (entry (A.seq B) base exits, c₀) t (exits 0, c₂) := by
  obtain ⟨t₁, c₁, ht₁, hP₁, e₁⟩ := hA (sl h)
  obtain ⟨t₂, c₂, ht₂, hP₂, e₂⟩ := hB c₁ hP₁ h.seq_right
  rw [exits1_app] at e₁
  exact ⟨t₁ + t₂, c₂, Nat.add_le_add ht₁ ht₂, hP₂, by rw [entry_seq]; exact execComp e₁ e₂⟩

/-- Base case for `FieldState` sequencing: `seqList []` preserves `FieldState L ws` in
`0` steps. -/
theorem fs_nil {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    {L : List Symbol} {ws : List Word} {c₀ : TapeData} (hc : FieldState L ws c₀) :
    ∃ t c₁, t ≤ 0 ∧ FieldState L ws c₁ ∧
      Executes (step p) (entry (seqList []) base exits, c₀) t (exits 0, c₁) :=
  ⟨0, c₀, le_rfl, hc, Executes.refl _⟩

/-- Cons rule for `FieldState` sequencing over `seqList (A :: Bs)`. -/
theorem fs_cons {p : Program} {A : Block 1} {Bs : List (Block 1)}
    {base : Nat} {exits : Fin 1 → Nat} (h : Installed (seqList (A :: Bs)) p base exits)
    {L : List Symbol} {ws₀ ws₁ ws₂ : List Word} {c₀ : TapeData} {B₁ B₂ : Nat}
    (hc₀ : FieldState L ws₀ c₀)
    (hA : ∀ M {bA eA}, Installed A p bA eA →
      ∃ t₁ M₁, t₁ ≤ B₁ ∧
        Executes (step p) (entry A bA eA, L, none, encodeFields ws₀ ++ blanks M) t₁
          (eA 0, L, none, encodeFields ws₁ ++ blanks M₁))
    (hBs : ∀ c₁, FieldState L ws₁ c₁ → ∀ {bB eB}, Installed (seqList Bs) p bB eB →
      ∃ t₂ c₂, t₂ ≤ B₂ ∧ FieldState L ws₂ c₂ ∧
        Executes (step p) (entry (seqList Bs) bB eB, c₁) t₂ (eB 0, c₂)) :
    ∃ t c₂, t ≤ B₁ + B₂ ∧ FieldState L ws₂ c₂ ∧
      Executes (step p) (entry (seqList (A :: Bs)) base exits, c₀) t (exits 0, c₂) := by
  refine seq_bound h (fun hi => ?_) hBs
  obtain ⟨M, rfl⟩ := hc₀
  obtain ⟨t₁, M₁, ht₁, e₁⟩ := hA M hi
  exact ⟨t₁, _, ht₁, ⟨M₁, rfl⟩, e₁⟩

/-- Field-level step lemma for `acrossFields1 ws.length pushEmptyField`: appends an
empty field `[]` after `ws` within `2 * fieldsCost ws + 2` steps. -/
theorem pushField_step {p : Program} (ws : List Word) {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (acrossFields1 ws.length pushEmptyField) p base exits)
    (L : List Symbol) (M : Nat) :
    ∃ t M', t ≤ 2 * fieldsCost ws + 2 ∧
      Executes (step p) (entry (acrossFields1 ws.length pushEmptyField) base exits,
        L, none, encodeFields ws ++ blanks M)
        t (exits 0, L, none, encodeFields (ws ++ [[]]) ++ blanks M') := by
  obtain ⟨t, ht, hex⟩ := acrossFields1_bound ws h (L := L) (R := blanks M)
    (R' := encodeFields [[]] ++ blanks (M - 1)) (Bnd := 2)
    (fun hi => ⟨2, le_rfl, by simpa [pushEmptyField, entry] using pushEmptyField_exec hi _ M⟩)
  exact ⟨t, M - 1, ht, by simpa only [encodeFields_append, List.append_assoc] using hex⟩

/-- Field-level step lemma for `acrossFields1 ws.length (appendConst bs)`: appends `bs`
to the final field `acc` after prefix `ws`. -/
theorem appendConst_step {p : Program} (ws : List Word) (acc bs : Word)
    {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (acrossFields1 ws.length (appendConst bs)) p base exits)
    (L : List Symbol) (M : Nat) :
    ∃ t M', t ≤ 2 * fieldsCost ws + (2 * acc.length + 3 * bs.length + 4) ∧
      Executes (step p) (entry (acrossFields1 ws.length (appendConst bs)) base exits,
        L, none, encodeFields (ws ++ [acc]) ++ blanks M)
        t (exits 0, L, none, encodeFields (ws ++ [acc ++ bs]) ++ blanks M') := by
  simp only [encodeFields_append, List.append_assoc]
  obtain ⟨t, ht, hex⟩ := acrossFields1_bound ws h (L := L)
    (R := encodeFields [acc] ++ blanks M)
    (R' := encodeFields [acc ++ bs] ++ blanks (M - bs.length))
    (Bnd := 2 * acc.length + 3 * bs.length + 4)
    (fun hi => appendConst_exec bs hi acc _ M)
  exact ⟨t, M - bs.length, ht, hex⟩

/-- Field-level step lemma for `acrossFields1 pre.length (mapScanWord mid.length f)`:
maps `f` over `src` and appends the result to `acc` across `mid`. -/
theorem mapScan_step {p : Program} (pre mid : List Word) (f : Bool → Word) (src acc : Word)
    {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (acrossFields1 pre.length (mapScanWord mid.length f)) p base exits)
    (L : List Symbol) (M : Nat) :
    let mBound := max (f false).length (f true).length + 1
    ∃ t M', t ≤ 2 * fieldsCost pre + (src.length + 1) *
        (2 * src.length + 2 * fieldsCost mid + 2 * (acc.length + src.length * mBound) + 3 * mBound + 16) ∧
      Executes (step p) (entry (acrossFields1 pre.length (mapScanWord mid.length f)) base exits,
        L, none, encodeFields (pre ++ (src :: (mid ++ [acc]))) ++ blanks M)
        t (exits 0, L, none, encodeFields (pre ++ (src :: (mid ++ [acc ++ src.flatMap f]))) ++ blanks M') := by
  dsimp only
  simp only [encodeFields_append, List.append_assoc]
  obtain ⟨t, R', ht, ⟨M', rfl⟩, hex⟩ := acrossFields1_exists pre h
    (L := L) (R := encodeFields (src :: (mid ++ [acc])) ++ blanks M)
    (P := fun R' => ∃ M', R' = encodeFields (src :: (mid ++ [acc ++ src.flatMap f])) ++ blanks M')
    (fun hi => by
      have hpos : 0 < (mapScanWord mid.length f).len := by simp [mapScanWord]
      obtain ⟨ts, M', hts, hexs⟩ := mapScanWord_exec mid f hi src acc _ M
      exact ⟨ts, _, hts, ⟨M', rfl⟩, by rwa [entry_of_pos hpos]⟩)
  exact ⟨t, M', ht, by simpa only [encodeFields_append, List.append_assoc] using hex⟩

/-- Peek head of `src` and append `fNone` (if `src = []`) or `fBit b` (if `src = b :: _`) to `acc`. -/
def mapHeadWord (k_mid : Nat) (fNone : Word) (fBit : Bool → Word) : Block 1 :=
  (Block.atom 2).seq
    (seq3 (Block.branch3 (0, 1) (1, 1) (2, 1))
      ((acrossFields1 (k_mid + 1) (appendConst fNone)).retarget (fun _ => 0))
      ((acrossFields1 (k_mid + 1) (appendConst (fBit false))).retarget (fun _ => 0))
      ((acrossFields1 (k_mid + 1) (appendConst (fBit true))).retarget (fun _ => 0)))

/-- Execution bound for `mapHeadWord mid.length fNone fBit`: inspects the head of `src`
without modifying `src` or `mid`, appending `fNone` (if `src = []`) or `fBit b` (if
`src = b :: _`) to `acc`. -/
theorem mapHeadWord_exec {p : Program} (mid : List Word) (fNone : Word) (fBit : Bool → Word)
    {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (mapHeadWord mid.length fNone fBit) p base exits)
    (src acc : Word) (L : List Symbol) (M : Nat) :
    let out := match src.head? with | none => fNone | some b => fBit b
    let mB := max fNone.length (max (fBit false).length (fBit true).length)
    ∃ t M', t ≤ 2 * fieldsCost (src :: mid) + 2 * acc.length + 3 * mB + 6 ∧
      Executes (step p) (base, L, none, encodeFields (src :: (mid ++ [acc])) ++ blanks M)
        t (exits 0, L, none, encodeFields (src :: (mid ++ [acc ++ out])) ++ blanks M') := by
  dsimp only
  set mB := max fNone.length (max (fBit false).length (fBit true).length)
  have i1 := sl h
  obtain ⟨iBr, iN, iF, iT⟩ := s3p h.seq_right
  set r0 := encodeFields (src :: (mid ++ [acc])) ++ blanks M
  have s1 := Block.atom_exec i1 (t := (L, none, r0)) (t' := right (L, none, r0)) rfl
  rw [exits1_app, entry_of_pos (by len_pos)] at s1
  rcases src with _ | ⟨b, qt⟩
  · dsimp only [r0, encodeFields_cons, List.map_nil, List.nil_append, right,
      List.head?_cons, Option.getD_some, List.tail_cons] at s1
    have s2 := Block.branch3_exec iBr
      (t := (none :: L, none, encodeFields (mid ++ [acc]) ++ blanks M))
      (t' := left (none :: L, none, encodeFields (mid ++ [acc]) ++ blanks M)) rfl
    dsimp only [exits3_zero, left, List.head?_cons, Option.getD_some, List.tail_cons] at s2
    obtain ⟨t3, M', ht3, s3⟩ := appendConst_step ([] :: mid) acc fNone iN.retarget L M
    simp only [encodeFields_cons, List.map_nil, List.nil_append, List.cons_append,
      List.append_assoc, Block.retarget, entry] at s2 s3
    refine ⟨1 + (1 + t3), M', by omega, ?_⟩
    simpa [r0, encodeFields, List.head?, Nat.add_assoc] using execComp s1 (execComp s2 s3)
  · simp only [r0, encodeFields_cons, List.map_cons, List.cons_append, List.append_assoc,
        right, List.head?_cons, Option.getD_some, List.tail_cons] at s1
    have s2 := Block.branch3_exec iBr
      (t := (none :: L, some b, qt.map some ++ none :: (encodeFields (mid ++ [acc]) ++ blanks M)))
      (t' := left (none :: L, some b, qt.map some ++ none :: (encodeFields (mid ++ [acc]) ++ blanks M)))
      (by cases b <;> rfl)
    cases b
    · dsimp only [exits3_one, left, List.head?_cons, Option.getD_some, List.tail_cons] at s2
      obtain ⟨t3, M', ht3, s3⟩ := appendConst_step ((false :: qt) :: mid) acc (fBit false) iF.retarget L M
      rw [entry_of_pos (by len_pos)] at s2 s3
      simp only [encodeFields_cons, List.map_cons, List.cons_append, List.append_assoc] at s2 s3
      exact ⟨1 + (1 + t3), M', by omega, by simpa [r0, encodeFields, List.head?, Nat.add_assoc] using execComp s1 (execComp s2 s3)⟩
    · dsimp only [exits3_two, left, List.head?_cons, Option.getD_some, List.tail_cons] at s2
      obtain ⟨t3, M', ht3, s3⟩ := appendConst_step ((true :: qt) :: mid) acc (fBit true) iT.retarget L M
      rw [entry_of_pos (by len_pos)] at s2 s3
      simp only [encodeFields_cons, List.map_cons, List.cons_append, List.append_assoc] at s2 s3
      exact ⟨1 + (1 + t3), M', by omega, by simpa [r0, encodeFields, List.head?, Nat.add_assoc] using execComp s1 (execComp s2 s3)⟩

/-- Stream over `src.tail`, appending `f bit` to `acc` across `k_mid` middle fields while preserving `src` and `mid`. -/
def mapTailWord (k_mid : Nat) (f : Bool → Word) : Block 1 :=
  (Block.atom 2).seq
    (seq3 (Block.branch3 (0, 1) (1, 3) (2, 3))
      (Block.nop.retarget (fun _ => 0))
      (((mapScanWord k_mid f).seq ((Block.atom 4).seq (Block.atom 1))).retarget (fun _ => 0))
      (((mapScanWord k_mid f).seq ((Block.atom 5).seq (Block.atom 1))).retarget (fun _ => 0)))

/-- Execution bound for `mapTailWord mid.length f`: skips the head of `src` (if any)
and appends `src.tail.flatMap f` to `acc` across `mid`, preserving `src` and `mid`. -/
theorem mapTailWord_exec {p : Program} (mid : List Word) (f : Bool → Word)
    {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (mapTailWord mid.length f) p base exits)
    (src acc : Word) (L : List Symbol) (M : Nat) :
    let mBound := max (f false).length (f true).length + 1
    ∃ t M', t ≤ (src.length + 1) *
        (2 * src.length + 2 * fieldsCost mid + 2 * (acc.length + src.length * mBound) + 3 * mBound + 16) + 4 ∧
      Executes (step p) (base, L, none, encodeFields (src :: (mid ++ [acc])) ++ blanks M)
        t (exits 0, L, none, encodeFields (src :: (mid ++ [acc ++ src.tail.flatMap f])) ++ blanks M') := by
  dsimp only
  set mBound := max (f false).length (f true).length + 1
  have i1 := sl h
  obtain ⟨iBr, _, iF, iT⟩ := s3p h.seq_right
  set r0 := encodeFields (src :: (mid ++ [acc])) ++ blanks M
  have s1 := Block.atom_exec i1 (t := (L, none, r0)) (t' := right (L, none, r0)) rfl
  rw [exits1_app, entry_of_pos (by len_pos)] at s1
  rcases src with _ | ⟨b, qt⟩
  · dsimp only [r0, encodeFields_cons, List.map_nil, List.nil_append, right,
      List.head?_cons, Option.getD_some, List.tail_cons] at s1
    have s2 := Block.branch3_exec iBr
      (t := (none :: L, none, encodeFields (mid ++ [acc]) ++ blanks M))
      (t' := left (none :: L, none, encodeFields (mid ++ [acc]) ++ blanks M)) rfl
    dsimp only [exits3_zero, left, List.head?_cons, Option.getD_some, List.tail_cons] at s2
    exact ⟨2, M, by omega, by simpa [r0, encodeFields, entry, Block.retarget, Block.nop] using execComp s1 s2⟩
  · simp only [r0, encodeFields_cons, List.map_cons, List.cons_append, List.append_assoc,
        right, List.head?_cons, Option.getD_some, List.tail_cons] at s1
    have hbranch : ∀ {bB : Nat},
        Installed ((mapScanWord mid.length f).seq ((Block.atom (if b then 5 else 4)).seq (Block.atom 1))) p bB (fun _ => exits 0) →
        Executes (step p)
          (base + 1, none :: L, some b, qt.map some ++ none :: (encodeFields (mid ++ [acc]) ++ blanks M)) 1
          (bB, none :: L, none, qt.map some ++ none :: (encodeFields (mid ++ [acc]) ++ blanks M)) →
        ∃ t M', t ≤ ((b :: qt).length + 1) *
            (2 * (b :: qt).length + 2 * fieldsCost mid +
              2 * (acc.length + (b :: qt).length * mBound) + 3 * mBound + 16) + 4 ∧
          Executes (step p) (base, L, none, r0) t
            (exits 0, L, none, encodeFields ((b :: qt) :: (mid ++ [acc ++ qt.flatMap f])) ++ blanks M') := by
      intro bB iSub s2
      obtain ⟨tm, M', htm, sm⟩ := mapScanWord_exec mid f (sl iSub) qt acc (none :: L) M
      rw [exits1_app, entry_seq, entry_of_pos (by len_pos)] at sm
      set r1 := qt.map some ++ none :: (encodeFields (mid ++ [acc ++ qt.flatMap f]) ++ blanks M')
      have sw := Block.atom_exec (sl iSub.seq_right) (t := (none :: L, none, r1))
        (t' := write (some b) (none :: L, none, r1)) (by cases b <;> simp [action])
      rw [exits1_app, entry_of_pos (by len_pos), write] at sw
      have sl1 := Block.atom_exec iSub.seq_right.seq_right (t := (none :: L, some b, r1))
        (t' := left (none :: L, some b, r1)) rfl
      have hcap : tm ≤ ((b :: qt).length + 1) *
          (2 * (b :: qt).length + 2 * fieldsCost mid +
            2 * (acc.length + (b :: qt).length * mBound) + 3 * mBound + 16) := by
        refine Nat.le_trans htm (Nat.mul_le_mul (by simp) ?_)
        have := Nat.mul_le_mul_right mBound (show qt.length ≤ qt.length + 1 by omega)
        simp only [List.length_cons]
        change 2 * qt.length + 2 * fieldsCost mid + 2 * (acc.length + qt.length * mBound) + 3 * mBound + 16 ≤ _
        omega
      refine ⟨1 + (1 + (tm + (1 + 1))), M', by omega, ?_⟩
      simp only [r1, encodeFields_cons, List.cons_append, List.append_assoc] at s2 sm sw sl1
      simpa [r0, encodeFields, left, List.tail, Nat.add_assoc] using
        execComp s1 (execComp s2 (execComp sm (execComp sw sl1)))
    have s2 := Block.branch3_exec iBr
      (t := (none :: L, some b, qt.map some ++ none :: (encodeFields (mid ++ [acc]) ++ blanks M)))
      (t' := (none :: L, none, qt.map some ++ none :: (encodeFields (mid ++ [acc]) ++ blanks M)))
      (by cases b <;> rfl)
    cases b
    · dsimp only [exits3_one] at s2; rw [entry_of_pos (by len_pos)] at s2
      exact hbranch iF.retarget s2
    · dsimp only [exits3_two] at s2; rw [entry_of_pos (by len_pos)] at s2
      exact hbranch iT.retarget s2


/-- Chaining helper for `A.seq B` on explicit `encodeFields ws ++ blanks M` tapes,
adding the step bounds `B₁ + B₂`. -/
theorem bind_fs {p : Program} {A B : Block 1} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (A.seq B) p base exits) (L : List Symbol) (ws₀ ws₁ ws₂ : List Word)
    (M₀ : Nat) {B₁ B₂ : Nat}
    (hA : ∀ {eA}, Installed A p base eA →
      ∃ t₁ M₁, t₁ ≤ B₁ ∧ Executes (step p) (entry A base eA, L, none, encodeFields ws₀ ++ blanks M₀)
        t₁ (eA 0, L, none, encodeFields ws₁ ++ blanks M₁))
    (hB : ∀ M₁, Installed B p (base + A.len) exits →
      ∃ t₂ M₂, t₂ ≤ B₂ ∧ Executes (step p) (entry B (base + A.len) exits, L, none, encodeFields ws₁ ++ blanks M₁)
        t₂ (exits 0, L, none, encodeFields ws₂ ++ blanks M₂)) :
    ∃ t M₂, t ≤ B₁ + B₂ ∧
      Executes (step p) (entry (A.seq B) base exits, L, none, encodeFields ws₀ ++ blanks M₀)
        t (exits 0, L, none, encodeFields ws₂ ++ blanks M₂) := by
  obtain ⟨t₁, M₁, ht₁, e₁⟩ := hA (sl h)
  obtain ⟨t₂, M₂, ht₂, e₂⟩ := hB M₁ h.seq_right
  rw [exits1_app] at e₁
  exact ⟨t₁ + t₂, M₂, Nat.add_le_add ht₁ ht₂, by rw [entry_seq]; exact execComp e₁ e₂⟩

/-- Field-level step lemma wrapping `mapHeadWord_exec` across prefix fields `pre`. -/
theorem mapHead_step {p : Program} (pre mid : List Word) (fNone : Word) (fBit : Bool → Word)
    (src acc : Word) {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (acrossFields1 pre.length (mapHeadWord mid.length fNone fBit)) p base exits)
    (L : List Symbol) (M : Nat) :
    let out := match src.head? with | none => fNone | some b => fBit b
    let mB := max fNone.length (max (fBit false).length (fBit true).length)
    ∃ t M', t ≤ 2 * fieldsCost pre + (2 * fieldsCost (src :: mid) + 2 * acc.length + 3 * mB + 6) ∧
      Executes (step p) (entry (acrossFields1 pre.length (mapHeadWord mid.length fNone fBit)) base exits,
        L, none, encodeFields (pre ++ (src :: (mid ++ [acc]))) ++ blanks M)
        t (exits 0, L, none, encodeFields (pre ++ (src :: (mid ++ [acc ++ out]))) ++ blanks M') := by
  dsimp only
  simp only [encodeFields_append, List.append_assoc]
  obtain ⟨t, R', ht, ⟨M', rfl⟩, hex⟩ := acrossFields1_exists pre h
    (L := L) (R := encodeFields (src :: (mid ++ [acc])) ++ blanks M)
    (P := fun R' => ∃ M', R' = encodeFields (src :: (mid ++ [acc ++
      match src.head? with | none => fNone | some b => fBit b])) ++ blanks M')
    (fun hi => by
      have hpos : 0 < (mapHeadWord mid.length fNone fBit).len := by len_pos
      obtain ⟨ts, M', hts, hexs⟩ := mapHeadWord_exec mid fNone fBit hi src acc _ M
      exact ⟨ts, _, hts, ⟨M', rfl⟩, by rwa [entry_of_pos hpos]⟩)
  exact ⟨t, M', ht, by simpa only [encodeFields_append, List.append_assoc] using hex⟩

/-- Field-level step lemma wrapping `mapTailWord_exec` across prefix fields `pre`. -/
theorem mapTail_step {p : Program} (pre mid : List Word) (f : Bool → Word)
    (src acc : Word) {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (acrossFields1 pre.length (mapTailWord mid.length f)) p base exits)
    (L : List Symbol) (M : Nat) :
    let mBound := max (f false).length (f true).length + 1
    ∃ t M', t ≤ 2 * fieldsCost pre + ((src.length + 1) *
        (2 * src.length + 2 * fieldsCost mid + 2 * (acc.length + src.length * mBound) + 3 * mBound + 16) + 4) ∧
      Executes (step p) (entry (acrossFields1 pre.length (mapTailWord mid.length f)) base exits,
        L, none, encodeFields (pre ++ (src :: (mid ++ [acc]))) ++ blanks M)
        t (exits 0, L, none, encodeFields (pre ++ (src :: (mid ++ [acc ++ src.tail.flatMap f]))) ++ blanks M') := by
  dsimp only
  simp only [encodeFields_append, List.append_assoc]
  obtain ⟨t, R', ht, ⟨M', rfl⟩, hex⟩ := acrossFields1_exists pre h
    (L := L) (R := encodeFields (src :: (mid ++ [acc])) ++ blanks M)
    (P := fun R' => ∃ M', R' = encodeFields (src :: (mid ++ [acc ++ src.tail.flatMap f])) ++ blanks M')
    (fun hi => by
      have hpos : 0 < (mapTailWord mid.length f).len := by len_pos
      obtain ⟨ts, M', hts, hexs⟩ := mapTailWord_exec mid f hi src acc _ M
      exact ⟨ts, _, hts, ⟨M', rfl⟩, by rwa [entry_of_pos hpos]⟩)
  exact ⟨t, M', ht, by simpa only [encodeFields_append, List.append_assoc] using hex⟩

/-- Flattening singleton lists `[b]` over `w` yields `w`. -/
@[simp] theorem flatMap_singleton_id (w : Word) : w.flatMap (fun b => [b]) = w := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [ih]

/-- Duplicates the rightmost field `w` (after `k_pre` preceding fields) by pushing an
empty field and copying `w` bit-by-bit into it. -/
def copyLastField (k_pre : Nat) : Block 1 :=
  (acrossFields1 (k_pre + 1) pushEmptyField).seq
    (acrossFields1 k_pre (mapScanWord 0 (fun b => [b])))

/-- Execution bound for `copyLastField ws.length`: turns `ws ++ [w]` into
`ws ++ [w, w]` within quadratic steps in `w.length`. -/
theorem copyLastField_exec {p : Program} (ws : List Word) (w : Word)
    {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (copyLastField ws.length) p base exits) (L : List Symbol) (M : Nat) :
    ∃ t M', t ≤ 4 * fieldsCost ws + (w.length + 3) * (6 * w.length + 28) ∧
      Executes (step p) (entry (copyLastField ws.length) base exits,
        L, none, encodeFields (ws ++ [w]) ++ blanks M)
        t (exits 0, L, none, encodeFields (ws ++ [w, w]) ++ blanks M') := by
  have hlen1 : (ws ++ [w]).length = ws.length + 1 := by simp
  obtain ⟨t, M', ht, hex⟩ := bind_fs h L (ws ++ [w]) ((ws ++ [w]) ++ [[]]) (ws ++ [w, w]) M
    (fun hi => by
      have hi' : Installed (acrossFields1 (ws ++ [w]).length pushEmptyField) p _ _ := hlen1 ▸ hi
      obtain ⟨t1, M1, ht1, e1⟩ := pushField_step (ws ++ [w]) hi' L M
      rw [hlen1] at e1
      exact ⟨t1, M1, ht1, e1⟩)
    (fun M₁ hi => by
      obtain ⟨t2, M2, ht2, e2⟩ := mapScan_step ws [] (fun b => [b]) w [] hi L M₁
      simp only [List.nil_append, flatMap_singleton_id, List.append_assoc] at e2 ⊢
      exact ⟨t2, M2, ht2, e2⟩)
  refine ⟨t, M', ?_, hex⟩
  simp only [fieldsCost_append, fieldsCost, List.length_nil, List.length_singleton, max_self] at ht
  have hmul : w.length * (6 * w.length + 22) ≤ w.length * (6 * w.length + 28) :=
    Nat.mul_le_mul_left _ (by omega)
  have h1 : (w.length + 1) * (2 * w.length + 2 * 0 + 2 * (0 + w.length * (1 + 1)) + 3 * (1 + 1) + 16) =
      w.length * (6 * w.length + 22) + (6 * w.length + 22) := by oring
  have h2 : (w.length + 3) * (6 * w.length + 28) = w.length * (6 * w.length + 28) + 3 * (6 * w.length + 28) := by oring
  omega

/-- Pushes `d` additional copies of the rightmost field (starting after `k_pre` prefix
fields). -/
def pushCopies : Nat → Nat → Block 1
  | 0, _ => Block.nop
  | d + 1, k_pre => (copyLastField k_pre).seq (pushCopies d (k_pre + 1))

/-- `fieldsCost` of `d` identical copies of `w` is `d * (w.length + 2)`. -/
@[simp] theorem fieldsCost_replicate (d : Nat) (w : Word) :
    fieldsCost (List.replicate d w) = d * (w.length + 2) := by
  induction d with
  | zero => simp [fieldsCost]
  | succ d ih => simp [List.replicate_succ, fieldsCost, ih, Nat.succ_mul]; omega

/-- Execution bound for `pushCopies d ws.length`: transforms `ws ++ [w]` into
`ws ++ List.replicate (d + 1) w`. -/
theorem pushCopies_exec {p : Program} :
    ∀ (d : Nat) (ws : List Word) (w : Word) {base : Nat} {exits : Fin 1 → Nat}
      (_h : Installed (pushCopies d ws.length) p base exits) (L : List Symbol) (M : Nat),
      ∃ t M', t ≤ d * (4 * fieldsCost ws + 4 * d * (w.length + 2) + (w.length + 3) * (6 * w.length + 28)) ∧
        Executes (step p) (entry (pushCopies d ws.length) base exits,
          L, none, encodeFields (ws ++ [w]) ++ blanks M)
          t (exits 0, L, none, encodeFields (ws ++ List.replicate (d + 1) w) ++ blanks M')
  | 0, ws, w, base, exits, _, L, M =>
      ⟨0, M, by simp, by simp only [pushCopies, List.replicate_succ, List.replicate_zero,
        Block.nop_exec]⟩
  | d + 1, ws, w, base, exits, h, L, M => by
      obtain ⟨t, M', ht, hex⟩ := bind_fs h L (ws ++ [w]) ((ws ++ [w]) ++ [w])
        (ws ++ List.replicate (d + 2) w) M
        (fun hi => by
          obtain ⟨t1, M1, ht1, e1⟩ := copyLastField_exec ws w hi L M
          simp only [List.append_assoc] at e1 ⊢
          exact ⟨t1, M1, ht1, e1⟩)
        (fun M₁ hi => by
          have hlen : (ws ++ [w]).length = ws.length + 1 := by simp
          have hi' : Installed (pushCopies d (ws ++ [w]).length) p _ _ := hlen ▸ hi
          obtain ⟨t2, M2, ht2, e2⟩ := pushCopies_exec d (ws ++ [w]) w hi' L M₁
          rw [hlen] at e2
          have hrep : (ws ++ [w]) ++ List.replicate (d + 1) w = ws ++ List.replicate (d + 2) w := by
            simp [List.replicate_succ, List.append_assoc]
          rw [hrep] at e2
          exact ⟨t2, M2, ht2, e2⟩)
      refine ⟨t, M', ?_, hex⟩
      simp only [fieldsCost_append, fieldsCost] at ht
      have h1 : 4 * (fieldsCost ws + (w.length + 2 + 0)) + 4 * d * (w.length + 2) + (w.length + 3) * (6 * w.length + 28) =
          4 * fieldsCost ws + 4 * (d + 1) * (w.length + 2) + (w.length + 3) * (6 * w.length + 28) := by oring
      rw [h1] at ht; rw [Nat.succ_mul]; omega

/-- Uses `d` nested odometer wheels of width `U` (starting at field `k_pre`) to append
`bs` to the accumulator field `acc` (after `k_mid` middle fields) `U ^ d` times. -/
def wheelAppendConst (d k_pre k_mid : Nat) (bs : Word) : Block 1 :=
  acrossFields1 k_pre (nestWheel d (acrossFields1 k_mid (appendConst bs)))

/-- Execution bound for `wheelAppendConst d pre.length mid.length bs`: appends
`(List.replicate (U ^ d) bs).flatten` to `acc` while restoring all `d` wheels to `1^U`. -/
theorem wheelAppendConst_exec {p : Program} (d U : Nat) (pre mid : List Word) (acc bs : Word)
    {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (wheelAppendConst d pre.length mid.length bs) p base exits)
    (L : List Symbol) (M : Nat) :
    let innerBnd := 2 * fieldsCost mid + (2 * (acc.length + U ^ d * bs.length) + 3 * bs.length + 4)
    ∃ t M', t ≤ 2 * fieldsCost pre + (U + 1) ^ d * (innerBnd + d * (4 * U + 12)) ∧
      Executes (step p) (entry (wheelAppendConst d pre.length mid.length bs) base exits,
        L, none,
        encodeFields (pre ++ List.replicate d (List.replicate U true) ++ mid ++ [acc]) ++ blanks M)
        t (exits 0, L, none,
          encodeFields (pre ++ List.replicate d (List.replicate U true) ++ mid ++
            [acc ++ (List.replicate (U ^ d) bs).flatten]) ++ blanks M') := by
  dsimp only
  set innerBnd := 2 * fieldsCost mid + (2 * (acc.length + U ^ d * bs.length) + 3 * bs.length + 4)
  let Rel (idx : Nat) (R_cur : List Symbol) : Prop :=
    ∃ M_c, R_cur = encodeFields (mid ++ [acc ++ (List.replicate idx bs).flatten]) ++ blanks M_c
  have hlen_fl : ∀ k, ((List.replicate k bs).flatten).length = k * bs.length := by
    intro k; induction k with
    | zero => simp
    | succ k ih => simp [List.replicate_succ, ih, Nat.succ_mul]; omega
  simp only [wheelAppendConst, encodeFields_append, List.append_assoc]
  obtain ⟨t, R', ht, ⟨R_f, rfl, ⟨M', rfl⟩⟩, hex⟩ := acrossFields1_exists pre h
    (L := L)
    (R := encodeFields (List.replicate d (List.replicate U true)) ++
      (encodeFields mid ++ (encodeFields [acc] ++ blanks M)))
    (P := fun R' => ∃ R_f, R' = encodeFields (List.replicate d (List.replicate U true)) ++ R_f ∧
      Rel (U ^ d) R_f)
    (fun hi => by
      obtain ⟨tw, R_f, htw, hRf, hexw⟩ := nestWheel_exec d U Rel innerBnd
        (fun idx _ _ hidx hiI L' R_in ⟨Mc, hRin⟩ => by
          subst hRin
          obtain ⟨ti, Mi, hti, hexi⟩ := appendConst_step mid
            (acc ++ (List.replicate idx bs).flatten) bs hiI L' Mc
          have hrep : (acc ++ (List.replicate idx bs).flatten) ++ bs =
              acc ++ (List.replicate (idx + 1) bs).flatten := by
            simp [List.replicate_succ', List.flatten_append, List.append_assoc]
          rw [hrep] at hexi
          have hle : idx * bs.length ≤ U ^ d * bs.length :=
            Nat.mul_le_mul_right bs.length (Nat.le_of_lt hidx)
          have hti' : ti ≤ innerBnd := by
            dsimp only [innerBnd] at *; simp only [List.length_append, hlen_fl] at hti; omega
          exact ⟨ti, _, hti', ⟨Mi, rfl⟩, hexi⟩)
        hi (leftStack pre L) (encodeFields mid ++ (encodeFields [acc] ++ blanks M))
        ⟨M, by simp only [encodeFields_append, List.append_assoc, List.replicate_zero,
          List.flatten_nil, List.append_nil]⟩
      exact ⟨tw, _, htw, ⟨R_f, rfl, hRf⟩, hexw⟩)
  simp only [encodeFields_append, List.append_assoc] at hex
  exact ⟨t, M', ht, hex⟩

/-- Flat-mapping a constant word `c` over `List.replicate n b` equals
`(List.replicate n c).flatten`. -/
theorem replicate_flatMap_const (n : Nat) (b : Bool) (c : Word) :
    (List.replicate n b).flatMap (fun _ => c) = (List.replicate n c).flatten := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

/-- Flattening `n` singleton lists `[b]` yields `List.replicate n b`. -/
theorem replicate_flatten_singleton (n : Nat) (b : Bool) :
    (List.replicate n [b]).flatten = List.replicate n b := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

/-- Flattening `n` copies of `List.replicate k b` yields `List.replicate (n * k) b`. -/
theorem replicate_flatten_replicate (n k : Nat) (b : Bool) :
    (List.replicate n (List.replicate k b)).flatten = List.replicate (n * k) b := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.replicate_succ, List.flatten_cons, ih, ← List.replicate_add, Nat.succ_mul, Nat.add_comm]

/-- Elementary inequality `s < 2 ^ (s + 1)` ensuring `t ≤ s` fits in an `(s + 1)`-bit
binary fuel counter. -/
theorem two_lt_pow_succ (s : Nat) : s < 2 ^ (s + 1) := by
  induction s with
  | zero => decide
  | succ s ih => rw [Nat.pow_succ]; omega

/-- Index-parameterized wrapper around `pushField_step` accepting an explicit proof
`ws.length = k`. -/
theorem pushField_k {p : Program} (ws : List Word) {k : Nat} (hk : ws.length = k)
    {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (acrossFields1 k pushEmptyField) p base exits) (L : List Symbol) (M : Nat) :
    ∃ t M', t ≤ 2 * fieldsCost ws + 2 ∧
      Executes (step p) (entry (acrossFields1 k pushEmptyField) base exits,
        L, none, encodeFields ws ++ blanks M)
        t (exits 0, L, none, encodeFields (ws ++ [[]]) ++ blanks M') := by
  subst hk; exact pushField_step ws h L M

/-- Index-parameterized wrapper around `appendConst_step` accepting `ws.length = k`. -/
theorem appendConst_k {p : Program} (ws : List Word) (acc bs : Word) {k : Nat} (hk : ws.length = k)
    {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (acrossFields1 k (appendConst bs)) p base exits) (L : List Symbol) (M : Nat) :
    ∃ t M', t ≤ 2 * fieldsCost ws + (2 * acc.length + 3 * bs.length + 4) ∧
      Executes (step p) (entry (acrossFields1 k (appendConst bs)) base exits,
        L, none, encodeFields (ws ++ [acc]) ++ blanks M)
        t (exits 0, L, none, encodeFields (ws ++ [acc ++ bs]) ++ blanks M') := by
  subst hk; exact appendConst_step ws acc bs h L M

/-- Index-parameterized wrapper around `mapScan_step` accepting `pre.length = kp` and
`mid.length = km`. -/
theorem mapScan_k {p : Program} (pre mid : List Word) (f : Bool → Word) (src acc : Word)
    {kp km : Nat} (hkp : pre.length = kp) (hkm : mid.length = km)
    {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (acrossFields1 kp (mapScanWord km f)) p base exits) (L : List Symbol) (M : Nat) :
    let mBound := max (f false).length (f true).length + 1
    ∃ t M', t ≤ 2 * fieldsCost pre + (src.length + 1) *
        (2 * src.length + 2 * fieldsCost mid + 2 * (acc.length + src.length * mBound) + 3 * mBound + 16) ∧
      Executes (step p) (entry (acrossFields1 kp (mapScanWord km f)) base exits,
        L, none, encodeFields (pre ++ (src :: (mid ++ [acc]))) ++ blanks M)
        t (exits 0, L, none, encodeFields (pre ++ (src :: (mid ++ [acc ++ src.flatMap f]))) ++ blanks M') := by
  subst hkp; subst hkm; exact mapScan_step pre mid f src acc h L M

/-- Index-parameterized wrapper around `mapHead_step` accepting `pre.length = kp` and
`mid.length = km`. -/
theorem mapHead_k {p : Program} (pre mid : List Word) (fNone : Word) (fBit : Bool → Word)
    (src acc : Word) {kp km : Nat} (hkp : pre.length = kp) (hkm : mid.length = km)
    {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (acrossFields1 kp (mapHeadWord km fNone fBit)) p base exits)
    (L : List Symbol) (M : Nat) :
    let out := match src.head? with | none => fNone | some b => fBit b
    let mB := max fNone.length (max (fBit false).length (fBit true).length)
    ∃ t M', t ≤ 2 * fieldsCost pre + (2 * fieldsCost (src :: mid) + 2 * acc.length + 3 * mB + 6) ∧
      Executes (step p) (entry (acrossFields1 kp (mapHeadWord km fNone fBit)) base exits,
        L, none, encodeFields (pre ++ (src :: (mid ++ [acc]))) ++ blanks M)
        t (exits 0, L, none, encodeFields (pre ++ (src :: (mid ++ [acc ++ out]))) ++ blanks M') := by
  subst hkp; subst hkm; exact mapHead_step pre mid fNone fBit src acc h L M

/-- Index-parameterized wrapper around `mapTail_step` accepting `pre.length = kp` and
`mid.length = km`. -/
theorem mapTail_k {p : Program} (pre mid : List Word) (f : Bool → Word)
    (src acc : Word) {kp km : Nat} (hkp : pre.length = kp) (hkm : mid.length = km)
    {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (acrossFields1 kp (mapTailWord km f)) p base exits) (L : List Symbol) (M : Nat) :
    let mBound := max (f false).length (f true).length + 1
    ∃ t M', t ≤ 2 * fieldsCost pre + ((src.length + 1) *
        (2 * src.length + 2 * fieldsCost mid + 2 * (acc.length + src.length * mBound) + 3 * mBound + 16) + 4) ∧
      Executes (step p) (entry (acrossFields1 kp (mapTailWord km f)) base exits,
        L, none, encodeFields (pre ++ (src :: (mid ++ [acc]))) ++ blanks M)
        t (exits 0, L, none, encodeFields (pre ++ (src :: (mid ++ [acc ++ src.tail.flatMap f]))) ++ blanks M') := by
  subst hkp; subst hkm; exact mapTail_step pre mid f src acc h L M

/-- Index-parameterized wrapper around `pushCopies_exec` accepting `ws.length = k`. -/
theorem pushCopies_k {p : Program} (d : Nat) (ws : List Word) (w : Word) {k : Nat} (hk : ws.length = k)
    {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (pushCopies d k) p base exits) (L : List Symbol) (M : Nat) :
    ∃ t M', t ≤ d * (4 * fieldsCost ws + 4 * d * (w.length + 2) + (w.length + 3) * (6 * w.length + 28)) ∧
      Executes (step p) (entry (pushCopies d k) base exits,
        L, none, encodeFields (ws ++ [w]) ++ blanks M)
        t (exits 0, L, none, encodeFields (ws ++ List.replicate (d + 1) w) ++ blanks M') := by
  subst hk; exact pushCopies_exec d ws w h L M

/-- Index-parameterized wrapper around `wheelAppendConst_exec` accepting
`pre.length = kp` and `mid.length = km`. -/
theorem wheelAppend_k {p : Program} (d U : Nat) (pre mid : List Word) (acc bs : Word)
    {kp km : Nat} (hkp : pre.length = kp) (hkm : mid.length = km)
    {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (wheelAppendConst d kp km bs) p base exits) (L : List Symbol) (M : Nat) :
    let innerBnd := 2 * fieldsCost mid + (2 * (acc.length + U ^ d * bs.length) + 3 * bs.length + 4)
    ∃ t M', t ≤ 2 * fieldsCost pre + (U + 1) ^ d * (innerBnd + d * (4 * U + 12)) ∧
      Executes (step p) (entry (wheelAppendConst d kp km bs) base exits,
        L, none,
        encodeFields (pre ++ List.replicate d (List.replicate U true) ++ mid ++ [acc]) ++ blanks M)
        t (exits 0, L, none,
          encodeFields (pre ++ List.replicate d (List.replicate U true) ++ mid ++
            [acc ++ (List.replicate (U ^ d) bs).flatten]) ++ blanks M') := by
  subst hkp; subst hkm; exact wheelAppendConst_exec d U pre mid acc bs h L M

private def pushTWheel (g_se g_et g_tq : Nat) : Block 1 :=
  (acrossFields1 (g_se + g_et + g_tq + 4) pushEmptyField).seq
    (acrossFields1 (g_se + g_et + 2) (mapScanWord (g_tq + 1) (fun b => [b])))

private theorem pushTWheel_exec {p : Program} (s e t : Nat) (ws_se ws_et ws_tq : List Word) (q : Word)
    (ht_le : t ≤ s) {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (pushTWheel ws_se.length ws_et.length ws_tq.length) p base exits)
    (L : List Symbol) (M : Nat) :
    let baseWs := [List.replicate s true] ++ ws_se ++ [List.replicate e true] ++
      ws_et ++ [List.replicate t true] ++ ws_tq ++ [q]
    let S := fieldsCost baseWs + s + 20
    ∃ t_out M', t_out ≤ 30 * S ^ 2 ∧
      Executes (step p) (entry (pushTWheel ws_se.length ws_et.length ws_tq.length) base exits,
        L, none, encodeFields baseWs ++ blanks M)
        t_out (exits 0, L, none, encodeFields (baseWs ++ [List.replicate t true]) ++ blanks M') := by
  dsimp only
  set ws_s := List.replicate s true
  set ws_e := List.replicate e true
  set ws_t := List.replicate t true
  set baseWs := [ws_s] ++ ws_se ++ [ws_e] ++ ws_et ++ [ws_t] ++ ws_tq ++ [q]
  set S := fieldsCost baseWs + s + 20
  have hS20 : 20 ≤ S := by dsimp only [S]; omega
  obtain ⟨t_out, M', ht, hex⟩ := bind_fs h L baseWs (baseWs ++ [[]]) (baseWs ++ [ws_t]) M
    (B₁ := 3 * S ^ 2) (B₂ := 27 * S ^ 2)
    (fun hi => by
      obtain ⟨t1, M1, ht1, e1⟩ := pushField_k baseWs (by simp [baseWs]; omega) hi L M
      have : fieldsCost baseWs ≤ S := by dsimp only [S]; omega
      exact ⟨t1, M1, by have := le_sq (x := S); omega, e1⟩)
    (fun M1 hi => by
      let pre := [ws_s] ++ ws_se ++ [ws_e] ++ ws_et
      let mid := ws_tq ++ [q]
      obtain ⟨t2, M2, ht2, e2⟩ := mapScan_k pre mid (fun b => [b]) ws_t []
        (by simp [pre]; omega) (by simp [mid]) hi L M1
      have hsp1 : pre ++ (ws_t :: (mid ++ [[]])) = baseWs ++ [[]] := by
        simp [pre, mid, baseWs, List.append_assoc]
      have hsp2 : pre ++ (ws_t :: (mid ++ [[] ++ ws_t.flatMap (fun b => [b])])) = baseWs ++ [ws_t] := by
        simp [pre, mid, baseWs, List.append_assoc]
      rw [hsp1, hsp2] at e2
      have hfc : fieldsCost pre + fieldsCost mid ≤ S := by
        dsimp only [S]; simp [pre, mid, baseWs, fieldsCost_append, fieldsCost]; omega
      have hwt : ws_t.length = t := by simp [ws_t]
      have htS : t ≤ S := by dsimp only [S]; omega
      simp only [hwt, List.length_nil, List.length_singleton, max_self] at ht2
      exact ⟨t2, M2, by
        have := mul_le_ab_sq (a := t + 1)
          (b := 2 * t + 2 * fieldsCost mid + 2 * (0 + t * (1 + 1)) + 3 * (1 + 1) + 16)
          (c := 2) (d := 12) (S := S) (by omega) (by omega)
        have := le_sq (x := S); omega, e2⟩)
  exact ⟨t_out, M', by omega, hex⟩

private def pushBinaryFuel (K0 : Nat) : Block 1 :=
  (acrossFields1 (K0 + 1) pushEmptyField).seq
    ((acrossFields1 (K0 + 1) (appendConst [false])).seq
      ((acrossFields1 0 (mapScanWord K0 (fun _ => [false]))).seq
        (acrossFields1 K0 (runWheel binaryIncField))))

private theorem pushBinaryFuel_exec {p : Program} (s t : Nat) (tailWs : List Word)
    (ht_le : t ≤ s) {K0 : Nat} (hK0 : (List.replicate s true :: tailWs).length = K0)
    {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (pushBinaryFuel K0) p base exits) (L : List Symbol) (M : Nat) :
    let baseWs := List.replicate s true :: tailWs
    let S := fieldsCost baseWs + s + 20
    ∃ fuel t_out M', fuel.length = s + 1 ∧ PNP.BinaryCounter.value fuel = t ∧
      t_out ≤ 80 * S ^ 2 ∧
      Executes (step p) (entry (pushBinaryFuel K0) base exits,
        L, none, encodeFields (baseWs ++ [List.replicate t true]) ++ blanks M)
        t_out (exits 0, L, none, encodeFields (baseWs ++ [List.replicate t true, fuel]) ++ blanks M') := by
  dsimp only
  set ws_s := List.replicate s true
  set ws_t := List.replicate t true
  set baseWs := ws_s :: tailWs
  set bt := baseWs ++ [ws_t]
  set fuel₀ := List.replicate (s + 1) false
  set S := fieldsCost baseWs + s + 20
  have hS20 : 20 ≤ S := by dsimp only [S]; omega
  have htS : t ≤ S := by dsimp only [S]; omega
  have hsS : s ≤ S := by dsimp only [S]; omega
  have hfc_bt : fieldsCost bt ≤ 2 * S := by
    dsimp only [S, bt]; simp [fieldsCost_append, fieldsCost, ws_t]; omega
  unfold pushBinaryFuel at h
  have i1 := sl h
  have i2 := sl h.seq_right
  have i3 := sl h.seq_right.seq_right
  have i4 := h.seq_right.seq_right.seq_right
  obtain ⟨t1, M1, ht1, e1⟩ := pushField_k bt (by simp [bt, ← hK0]) i1 L M
  obtain ⟨t2, M2, ht2, e2⟩ := appendConst_k bt [] [false] (by simp [bt, ← hK0]) i2 L M1
  simp only [List.nil_append] at e2
  let mid3 := tailWs ++ [ws_t]
  obtain ⟨t3, M3, ht3, e3⟩ := mapScan_k [] mid3 (fun _ => [false]) ws_s [false]
    rfl (by simp [mid3, baseWs] at hK0 ⊢; omega) i3 L M2
  have hfl3 : [false] ++ ws_s.flatMap (fun _ => [false]) = fuel₀ := by
    rw [replicate_flatMap_const, replicate_flatten_singleton]
    simp [fuel₀, List.replicate_succ]
  have hsp1 : [] ++ (ws_s :: (mid3 ++ [[false]])) = bt ++ [[false]] := by
    simp [mid3, bt, baseWs, List.append_assoc]
  have hsp2 : [] ++ (ws_s :: (mid3 ++ [[false] ++ ws_s.flatMap (fun _ => [false])])) = bt ++ [fuel₀] := by
    rw [hfl3]; simp [mid3, bt, baseWs, List.append_assoc]
  rw [hsp1, hsp2] at e3
  let Rel4 (idx : Nat) (R_cur : List Symbol) : Prop :=
    ∃ f_c M_c, f_c.length = s + 1 ∧ PNP.BinaryCounter.value f_c = idx ∧
      R_cur = encodeFields [f_c] ++ blanks M_c
  have hval0 : PNP.BinaryCounter.value fuel₀ = 0 := by
    dsimp only [fuel₀]
    induction (s + 1) with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, PNP.BinaryCounter.value, ih]
  have i4' := i4
  rw [← hK0] at i4'
  obtain ⟨t4, R_out, ht4, ⟨R_f, rfl, ⟨fuel, M4, hfl, hfv, rfl⟩⟩, e4⟩ :=
    acrossFields1_exists baseWs i4' (L := L)
      (R := encodeFields [ws_t] ++ (encodeFields [fuel₀] ++ blanks M3))
      (P := fun R' => ∃ R_f, R' = encodeFields [ws_t] ++ R_f ∧ Rel4 t R_f)
      (Bnd := (t + 1) * ((3 * (s + 1) + 4) + 4 * t + 12))
      (fun hiW => by
        have hposW : 0 < (runWheel binaryIncField).len := by len_pos
        obtain ⟨tw, R_f, htw, hRf, hexw⟩ :=
          runWheel_exec t Rel4 (3 * (s + 1) + 4)
            (fun idx _ _ hidx hiI L' R_in ⟨fc, Mc, hfc_l, hfc_v, hRin⟩ => by
              subst hRin
              have hlt : PNP.BinaryCounter.value fc + 1 < 2 ^ fc.length := by
                rw [hfc_v, hfc_l]; have := two_lt_pow_succ s; omega
              have hposI : 0 < binaryIncField.len := by decide
              obtain ⟨fc', ti, hti, hfl', hfv', hexi⟩ := binaryIncField_exec hiI fc L' (blanks Mc) hlt
              rw [hfc_l] at hti hfl'
              rw [hfc_v] at hfv'
              exact ⟨ti, encodeFields [fc'] ++ blanks Mc, hti, ⟨fc', Mc, hfl', hfv', rfl⟩,
                by rw [entry_of_pos hposI]; simpa only [encodeFields_cons, encodeFields_nil,
                  List.append_nil, List.nil_append, List.cons_append, List.append_assoc] using hexi⟩)
            hiW (leftStack baseWs L) (encodeFields [fuel₀] ++ blanks M3)
            ⟨fuel₀, M3, by simp [fuel₀], hval0, rfl⟩
        exact ⟨tw, _, htw, ⟨R_f, rfl, hRf⟩, by rw [entry_of_pos hposW]; exact hexw⟩)
  rw [hK0] at e4
  simp only [bt, encodeFields_append, List.append_assoc] at e1 e2 e3 e4 ⊢
  rw [exits1_app] at e1 e2 e3
  have hp1 : 0 < (acrossFields1 (K0 + 1) pushEmptyField).len := by len_pos
  have hp2 : 0 < (acrossFields1 (K0 + 1) (appendConst [false])).len := by len_pos
  have hp3 : 0 < (acrossFields1 0 (mapScanWord K0 (fun _ => [false]))).len := by len_pos
  have hp4 : 0 < (acrossFields1 K0 (runWheel binaryIncField)).len := by len_pos
  dsimp only [List.length_nil] at e3
  rw [entry_of_pos hp1, entry_seq, entry_of_pos hp2] at e1
  rw [entry_of_pos hp2, entry_seq, entry_of_pos hp3] at e2
  rw [entry_of_pos hp3, entry_of_pos hp4] at e3
  rw [entry_of_pos hp4] at e4
  have hall := execComp e1 (execComp e2 (execComp e3 e4))
  have hfc3 : fieldsCost mid3 ≤ 2 * S := by
    simp [mid3, bt, baseWs, fieldsCost_append, fieldsCost] at hfc_bt ⊢; omega
  have hfc_base : fieldsCost baseWs ≤ S := by dsimp only [S]; omega
  have hws : ws_s.length = s := by simp [ws_s]
  simp only [List.length_nil, List.length_singleton] at ht2
  simp only [fieldsCost, hws, List.length_singleton, max_self] at ht3
  have ht3m := mul_le_ab_sq (a := s + 1)
    (b := 2 * s + 2 * fieldsCost mid3 + 2 * (1 + s * (1 + 1)) + 3 * (1 + 1) + 16)
    (c := 2) (d := 12) (S := S) (by omega) (by omega)
  have ht4m := mul_le_ab_sq (a := t + 1) (b := 3 * (s + 1) + 4 + 4 * t + 12)
    (c := 2) (d := 9) (S := S) (by omega) (by omega)
  refine ⟨fuel, t1 + (t2 + (t3 + t4)), M4, hfl, hfv, by have := le_sq (x := S); omega, ?_⟩
  rw [entry_of_pos (by len_pos)]
  simpa only [encodeFields_cons, encodeFields_nil, List.append_nil, List.nil_append,
    List.cons_append, List.append_assoc] using hall

private def pushFiveUWheels (K0 : Nat) : Block 1 :=
  (acrossFields1 (K0 + 2) pushEmptyField).seq
    ((acrossFields1 (K0 + 2) (appendConst (List.replicate 10 true))).seq
      ((acrossFields1 0 (mapScanWord (K0 + 1) (fun _ => List.replicate 10 true))).seq
        (pushCopies 4 (K0 + 2))))

private theorem pushFiveUWheels_exec {p : Program} (s : Nat) (midWs : List Word)
    {K0 : Nat} (hmid : midWs.length = K0 + 1)
    {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (pushFiveUWheels K0) p base exits) (L : List Symbol) (M : Nat) :
    let ws6 := List.replicate s true :: midWs
    let wU := List.replicate (10 * (s + 1)) true
    let S := fieldsCost ws6 + s + 20
    ∃ t_out M', t_out ≤ 4000 * S ^ 2 ∧
      Executes (step p) (entry (pushFiveUWheels K0) base exits,
        L, none, encodeFields ws6 ++ blanks M)
        t_out (exits 0, L, none, encodeFields (ws6 ++ List.replicate 5 wU) ++ blanks M') := by
  dsimp only
  set ws_s := List.replicate s true
  set ws6 := ws_s :: midWs
  set wU := List.replicate (10 * (s + 1)) true
  set S := fieldsCost ws6 + s + 20
  have hS20 : 20 ≤ S := by dsimp only [S]; omega
  have hsS : s ≤ S := by dsimp only [S]; omega
  have hfc6 : fieldsCost ws6 ≤ S := by dsimp only [S]; omega
  have hws6 : ws6.length = K0 + 2 := by simp [ws6, hmid]
  unfold pushFiveUWheels at h
  have i1 := sl h
  have i2 := sl h.seq_right
  have i3 := sl h.seq_right.seq_right
  have i4 := h.seq_right.seq_right.seq_right
  obtain ⟨t1, M1, ht1, e1⟩ := pushField_k ws6 hws6 i1 L M
  obtain ⟨t2, M2, ht2, e2⟩ := appendConst_k ws6 [] (List.replicate 10 true) hws6 i2 L M1
  simp only [List.nil_append] at e2
  obtain ⟨t3, M3, ht3, e3⟩ := mapScan_k [] midWs (fun _ => List.replicate 10 true)
    ws_s (List.replicate 10 true) rfl hmid i3 L M2
  have hfl3 : List.replicate 10 true ++ ws_s.flatMap (fun _ => List.replicate 10 true) = wU := by
    rw [replicate_flatMap_const, replicate_flatten_replicate]
    rw [← List.replicate_add, show 10 + s * 10 = 10 * (s + 1) by omega]
  have hsp1 : [] ++ (ws_s :: (midWs ++ [List.replicate 10 true])) = ws6 ++ [List.replicate 10 true] := by
    simp [ws6]
  have hsp2 : [] ++ (ws_s :: (midWs ++ [List.replicate 10 true ++ ws_s.flatMap (fun _ => List.replicate 10 true)])) =
      ws6 ++ [wU] := by
    rw [hfl3]; simp [ws6]
  rw [hsp1, hsp2] at e3
  obtain ⟨t4, M4, ht4, e4⟩ := pushCopies_k 4 ws6 wU hws6 i4 L M3
  rw [exits1_app] at e1 e2 e3
  have hp1 : 0 < (acrossFields1 (K0 + 2) pushEmptyField).len := by len_pos
  have hp2 : 0 < (acrossFields1 (K0 + 2) (appendConst (List.replicate 10 true))).len := by len_pos
  have hp3 : 0 < (acrossFields1 0 (mapScanWord (K0 + 1) (fun _ => List.replicate 10 true))).len := by len_pos
  have hp4 : 0 < (pushCopies 4 (K0 + 2)).len := by len_pos
  dsimp only [List.length_nil] at e3
  rw [entry_of_pos hp1, entry_seq, entry_of_pos hp2] at e1
  rw [entry_of_pos hp2, entry_seq, entry_of_pos hp3] at e2
  rw [entry_of_pos hp3, entry_of_pos hp4] at e3
  rw [entry_of_pos hp4] at e4
  have hall := execComp e1 (execComp e2 (execComp e3 e4))
  have hfc_mid : fieldsCost midWs ≤ S := by
    dsimp only [S]; simp only [ws6, fieldsCost]; omega
  have hws : ws_s.length = s := by simp [ws_s]
  have hwU : wU.length = 10 * (s + 1) := by simp [wU]
  simp only [List.length_nil, List.length_replicate] at ht2
  simp only [fieldsCost, hws, List.length_replicate, max_self] at ht3
  rw [hwU] at ht4
  have ht3m := mul_le_ab_sq (a := s + 1)
    (b := 2 * s + 2 * fieldsCost midWs + 2 * (10 + s * (10 + 1)) + 3 * (10 + 1) + 16)
    (c := 2) (d := 30) (S := S) (by omega) (by omega)
  have ht4m := mul_le_ab_sq (a := 10 * (s + 1) + 3) (b := 6 * (10 * (s + 1)) + 28)
    (c := 11) (d := 65) (S := S) (by omega) (by omega)
  refine ⟨t1 + (t2 + (t3 + t4)), M4, by have := le_sq (x := S); omega, ?_⟩
  rw [entry_of_pos (by len_pos)]
  exact hall

/-- Materializes the scratch fields needed before building a simulator arena: a copy of
the unary fuel wheel `1^t`, the `(s + 1)`-bit little-endian binary fuel word `fuel` with
`value fuel = t`, and five guard-width wheels `1^(10*(s+1))`. -/
def prepFuelWheels (g_se g_et g_tq : Nat) : Block 1 :=
  let K0 := g_se + g_et + g_tq + 4
  (pushTWheel g_se g_et g_tq).seq ((pushBinaryFuel K0).seq (pushFiveUWheels K0))

/-- Execution bound for `prepFuelWheels`: given `t ≤ s`, appends
`[1^t, fuel] ++ replicate 5 (1^(10*(s+1)))` with `fuel.length = s + 1` and `value fuel = t`
within `40000 * S ^ 2` steps. -/
theorem prepFuelWheels_exec {p : Program} (s e t : Nat) (ws_se ws_et ws_tq : List Word) (q : Word)
    (ht_le : t ≤ s) {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (prepFuelWheels ws_se.length ws_et.length ws_tq.length) p base exits)
    (L : List Symbol) (M : Nat) :
    let baseWs := [List.replicate s true] ++ ws_se ++ [List.replicate e true] ++
      ws_et ++ [List.replicate t true] ++ ws_tq ++ [q]
    let wU := List.replicate (10 * (s + 1)) true
    let S := fieldsCost baseWs + s + 20
    ∃ fuel t_fw M', fuel.length = s + 1 ∧ PNP.BinaryCounter.value fuel = t ∧
      t_fw ≤ 40000 * S ^ 2 ∧
      Executes (step p) (entry (prepFuelWheels ws_se.length ws_et.length ws_tq.length) base exits,
        L, none, encodeFields baseWs ++ blanks M)
        t_fw (exits 0, L, none,
          encodeFields (baseWs ++ [List.replicate t true, fuel] ++ List.replicate 5 wU) ++ blanks M') := by
  dsimp only
  set ws_s := List.replicate s true
  set ws_e := List.replicate e true
  set ws_t := List.replicate t true
  set tailWs := ws_se ++ [ws_e] ++ ws_et ++ [ws_t] ++ ws_tq ++ [q]
  set baseWs := ws_s :: tailWs
  set K0 := ws_se.length + ws_et.length + ws_tq.length + 4
  set S := fieldsCost baseWs + s + 20
  unfold prepFuelWheels at h; dsimp only at h
  have i1 := sl h
  have i2 := sl h.seq_right
  have i3 := h.seq_right.seq_right
  obtain ⟨t1, M1, ht1, e1⟩ := pushTWheel_exec s e t ws_se ws_et ws_tq q ht_le i1 L M
  obtain ⟨fuel, t2, M2, hfl, hfv, ht2, e2⟩ :=
    pushBinaryFuel_exec s t tailWs ht_le (by simp [tailWs, K0]; omega) i2 L M1
  let midWs := tailWs ++ [ws_t, fuel]
  obtain ⟨t3, M3, ht3, e3⟩ :=
    pushFiveUWheels_exec s midWs (by simp [midWs, tailWs, K0]; omega) i3 L M2
  have hws6 : ws_s :: midWs = baseWs ++ [ws_t, fuel] := by simp [midWs, baseWs, List.append_assoc]
  rw [hws6] at e3
  rw [exits1_app] at e1 e2
  have hp1 : 0 < (pushTWheel ws_se.length ws_et.length ws_tq.length).len := by len_pos
  have hp2 : 0 < (pushBinaryFuel K0).len := by len_pos
  have hp3 : 0 < (pushFiveUWheels K0).len := by len_pos
  rw [entry_of_pos hp1, entry_seq, entry_of_pos hp2] at e1
  rw [entry_of_pos hp2, entry_of_pos hp3] at e2
  rw [entry_of_pos hp3] at e3
  have hS3 : fieldsCost (ws_s :: midWs) + s + 20 ≤ 3 * S := by
    dsimp only [S]; simp [midWs, baseWs, fieldsCost_append, fieldsCost, ws_t, hfl]; omega
  have hS3_sq : (fieldsCost (ws_s :: midWs) + s + 20) ^ 2 ≤ 9 * S ^ 2 := by
    calc (fieldsCost (ws_s :: midWs) + s + 20) ^ 2
        ≤ (3 * S) ^ 2 := Nat.pow_le_pow_left hS3 2
      _ = 9 * S ^ 2 := by rw [Nat.mul_pow]
  refine ⟨fuel, t1 + (t2 + t3), M3, hfl, hfv, ?_, ?_⟩
  · have hbase_eq : [ws_s] ++ ws_se ++ [ws_e] ++ ws_et ++ [ws_t] ++ ws_tq ++ [q] = baseWs := by
      simp [baseWs, tailWs, List.append_assoc]
    rw [hbase_eq] at ht1 ⊢
    change t1 ≤ 30 * S ^ 2 at ht1
    change t2 ≤ 80 * S ^ 2 at ht2
    change t3 ≤ 4000 * (fieldsCost (ws_s :: midWs) + s + 20) ^ 2 at ht3
    change t1 + (t2 + t3) ≤ 40000 * S ^ 2
    omega
  · rw [entry_of_pos (by len_pos)]
    have hbase_eq : [ws_s] ++ ws_se ++ [ws_e] ++ ws_et ++ [ws_t] ++ ws_tq ++ [q] = baseWs := by
      simp [baseWs, tailWs, List.append_assoc]
    rw [hbase_eq] at e1 ⊢
    simpa only [List.append_assoc] using execComp e1 (execComp e2 e3)

private theorem prepFuelWheels_len_pos (g_se g_et g_tq : Nat) :
    0 < (prepFuelWheels g_se g_et g_tq).len := by len_pos

attribute [irreducible] prepFuelWheels

private def symPairOf : Symbol → Bool × Bool
  | none => (false, true)
  | some false => (false, false)
  | some true => (true, false)

private def constPktMid : Word :=
  (List.replicate 7 (none : Symbol) ++ [some false, none]).flatMap encSymPair

private def constPktEnd : Word :=
  ([none, some false] : List Symbol).flatMap encSymPair

private def fourBlankPairs : Word :=
  (List.replicate 4 (none : Symbol)).flatMap encSymPair

private theorem embed_pkt_flatMap (e : Nat) (fuel q : Word) :
    let c₀ := PNP.MovingPacketCandidate.embed 0 e (4 * e + 2) fuel (initial q)
    (c₀.2.2.1 :: c₀.2.2.2).flatMap encSymPair =
      (match q.head? with | none => encSymPair none | some b => encSymPair (some b)) ++
      encSymPair none ++
      (List.replicate e true).flatMap (fun _ => encSymPair (some true)) ++
      (List.replicate e true).flatMap (fun _ => fourBlankPairs) ++
      constPktMid ++
      fuel.flatMap (fun b => encSymPair (some b)) ++
      constPktEnd ++
      q.tail.flatMap (fun b => encSymPair (some b)) := by
  dsimp only [PNP.MovingPacketCandidate.embed, initial]
  rw [PNP.MovingPacketLayout.payload_packet, PNP.MovingPacketLayout.dataTail]
  have hhd : encSymPair ((q.map some).head?.getD none) =
      (match q.head? with | none => encSymPair none | some b => encSymPair (some b)) := by
    cases q <;> rfl
  have htl : ((q.map some).tail).flatMap encSymPair =
      q.tail.flatMap (fun b => encSymPair (some b)) := by
    cases q <;> simp [List.flatMap_map]
  have he1 : ∀ n, (List.replicate n (some true)).flatMap encSymPair =
      (List.replicate n true).flatMap (fun _ => encSymPair (some true)) := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, ih]
  have he4 : ∀ n, (List.replicate (4 * n) (none : Symbol)).flatMap encSymPair =
      (List.replicate n true).flatMap (fun _ => fourBlankPairs) := by
    intro n; induction n with
    | zero => rfl
    | succ n ih =>
        rw [show 4 * (n + 1) = 4 + 4 * n by omega, List.replicate_add, List.flatMap_append,
          List.replicate_succ, List.flatMap_cons, ih]
        rfl
  have h47 : (none : Symbol) :: List.replicate (4 * e + 2 - 0 + 4) none =
      List.replicate (4 * e) none ++ List.replicate 7 none := by
    rw [show 4 * e + 2 - 0 + 4 = 4 * e + 6 by omega, ← List.replicate_succ,
      show 4 * e + 6 + 1 = 4 * e + 7 by omega, List.replicate_add]
  simp only [PNP.MovingPacketLayout.packet, List.replicate_zero, List.nil_append, h47]
  simp only [constPktMid, constPktEnd, List.cons_append, List.nil_append, List.append_assoc,
    List.flatMap_cons, List.flatMap_nil, List.flatMap_append, List.flatMap_map, hhd, htl, he1 e, he4 e]

private def simExitCleanup (K0 : Nat) : Block 1 :=
  (Block.atom 3).seq ((Block.atom 2).seq ((Block.atom 3).seq ((Block.atom 1).seq
    ((repSeq 7 wipeFieldLeft).seq (repSeq K0 skipFieldLeft)))))

private theorem simExitCleanup_exec {p : Program} (baseWs scratch7 : List Word)
    {K0 : Nat} (hK0 : baseWs.length = K0) (h7 : scratch7.length = 7)
    {base : Nat} {exits : Fin 1 → Nat} (h : Installed (simExitCleanup K0) p base exits)
    (ans : Bool) (L : List Symbol) (K : Nat) :
    ∃ t_cl M', t_cl ≤ 3 * fieldsCost baseWs + 2 * fieldsCost scratch7 + 4 ∧
      Executes (step p)
        (base, leftStack (baseWs ++ scratch7) L, some ans, some true :: blanks K)
        t_cl (exits 0, L, none, encodeFields baseWs ++ blanks M') := by
  unfold simExitCleanup at h
  have i1 := sl h
  have i2 := sl h.seq_right
  have i3 := sl h.seq_right.seq_right
  have i4 := sl h.seq_right.seq_right.seq_right
  have iW := sl h.seq_right.seq_right.seq_right.seq_right
  have iS := h.seq_right.seq_right.seq_right.seq_right.seq_right
  set Ls := leftStack (baseWs ++ scratch7) L
  have s1 := Block.atom_exec i1 (t := (Ls, some ans, some true :: blanks K))
    (t' := write none (Ls, some ans, some true :: blanks K)) rfl
  rw [exits1_app, entry_seq, entry_of_pos (by len_pos), write] at s1
  have s2 := Block.atom_exec i2 (t := (Ls, none, some true :: blanks K))
    (t' := right (Ls, none, some true :: blanks K)) rfl
  rw [exits1_app, entry_seq, entry_of_pos (by len_pos)] at s2
  dsimp only [right, List.head?_cons, Option.getD_some, List.tail_cons] at s2
  have s3 := Block.atom_exec i3 (t := (none :: Ls, some true, blanks K))
    (t' := write none (none :: Ls, some true, blanks K)) rfl
  rw [exits1_app, entry_seq, entry_of_pos (by len_pos), write] at s3
  have s4 := Block.atom_exec i4 (t := (none :: Ls, none, blanks K))
    (t' := left (none :: Ls, none, blanks K)) rfl
  rw [exits1_app, entry_seq, entry_of_pos (by simp [repSeq])] at s4
  dsimp only [left, List.head?_cons, Option.getD_some, List.tail_cons] at s4
  have hbk : none :: blanks K = blanks (K + 1) := rfl
  rw [hbk] at s4
  have hLs : Ls = leftStack scratch7 (leftStack baseWs L) := leftStack_append baseWs scratch7 L
  have iW' := iW; rw [← h7] at iW'
  obtain ⟨tw, Mw, htw, sw⟩ := wipeFieldsLeft_exec scratch7 iW' (leftStack baseWs L) (K + 1)
  rw [h7, entry_of_pos (by simp [repSeq]), exits1_app] at sw
  rw [← hLs] at sw
  have iS' := iS; rw [← hK0] at iS'
  have ss := skipFieldsLeft_exec baseWs iS' L (blanks Mw)
  rw [hK0] at ss
  refine ⟨1 + (1 + (1 + (1 + (tw + fieldsCost baseWs)))), Mw, by omega, ?_⟩
  simpa only [Nat.add_assoc] using execComp s1 (execComp s2 (execComp s3 (execComp s4 (execComp sw ss))))

private def runAndCleanSim (K0 : Nat) : Block 2 :=
  (repSeq (K0 + 7) skipFieldRight).seq
    (decodeArenaPairs.seq
      (simFramedBlock.seq2
        ((simExitCleanup K0).retarget (fun _ => 0))
        ((simExitCleanup K0).retarget (fun _ => 1))))

private theorem runAndCleanSim_exec {p : Program} (s e t : Nat) (baseWs : List Word)
    (fuel q : Word) {K0 : Nat} (hK0 : baseWs.length = K0)
    (he_le : e ≤ s) (ht_le : t ≤ s)
    (hfl : fuel.length = s + 1) (hfv : PNP.BinaryCounter.value fuel = t)
    (hq_le : q.length ≤ fieldsCost baseWs)
    {base : Nat} {exits : Fin 2 → Nat} (h : Installed (runAndCleanSim K0) p base exits)
    (L : List Symbol) (M : Nat) :
    let U := 10 * (s + 1)
    let H := U ^ 5
    let wU := List.replicate U true
    let scratch7 := [List.replicate t true, fuel] ++ List.replicate 5 wU
    let c₀ := PNP.MovingPacketCandidate.embed 0 e (4 * e + 2) fuel (initial q)
    let ps_all := List.replicate H (true, true) ++ (c₀.2.2.1 :: c₀.2.2.2).map symPairOf ++
      List.replicate (H + 1) (true, true)
    let ans := decide (BinaryMachine.evalCode e q t = some true)
    let S := fieldsCost baseWs + s + 20
    ∃ t_rc M', t_rc ≤ 10 ^ 8 * S ^ 6 ∧
      Executes (step p)
        (base, L, none, encodeFields ((baseWs ++ scratch7) ++ [true :: flatPairs ps_all]) ++ blanks M)
        t_rc (exits (if ans then 1 else 0), L, none, encodeFields baseWs ++ blanks M') := by
  dsimp only
  set U := 10 * (s + 1)
  set H := U ^ 5
  set wU := List.replicate U true
  set scratch7 := [List.replicate t true, fuel] ++ List.replicate 5 wU
  set ws7 := baseWs ++ scratch7
  set c₀ := PNP.MovingPacketCandidate.embed 0 e (4 * e + 2) fuel (initial q)
  set ps_all := List.replicate H (true, true) ++ (c₀.2.2.1 :: c₀.2.2.2).map symPairOf ++
    List.replicate (H + 1) (true, true)
  set ans := decide (BinaryMachine.evalCode e q t = some true)
  set S := fieldsCost baseWs + s + 20
  unfold runAndCleanSim at h
  have iSkip := sl h
  have iDec := sl h.seq_right
  obtain ⟨iSim, iC0, iC1⟩ := s2p h.seq_right.seq_right
  have h7 : scratch7.length = 7 := by simp [scratch7]
  have hws7 : ws7.length = K0 + 7 := by simp [ws7, hK0, h7]
  have iSkip' := iSkip; rw [← hws7] at iSkip'
  have s1 := skipFieldsRight_exec ws7 iSkip' L (encodeFields [true :: flatPairs ps_all] ++ blanks M)
  rw [hws7, entry_of_pos (by simp [repSeq]), exits1_app, entry_seq,
    entry_of_pos (by len_pos)] at s1
  have s2 := decodeArenaPairs_exec iDec ps_all (leftStack ws7 L) M
  rw [exits1_app, entry_of_pos (by len_pos)] at s2
  have hfn : symPairOf = (fun s => match s with
      | none => (false, true) | some false => (false, false) | some true => (true, false)) := by
    funext a; cases a <;> rfl
  have hdec_eq : decPairs ps_all = blanks (2 * H) ++ pairs (c₀.2.2.1 :: c₀.2.2.2) ++ blanks (2 * (H + 1)) := by
    simp only [ps_all, hfn, decPairs_append, (guardPairs_spec H).2, (guardPairs_spec (H + 1)).2,
      (symToPair_spec (c₀.2.2.1 :: c₀.2.2.2)).2, List.append_assoc]
  rw [hdec_eq] at s2
  have hH_bud : PNP.MovingPacketCandidate.budget e (4 * e + 2) fuel.length
      (PNP.BinaryCounter.value fuel) ≤ H := by
    refine Nat.le_trans (movingPacket_budget_le_simStepBudget_le he_le ht_le hfl hfv) ?_
    dsimp only [simStepBudget, H, U]
    rw [Nat.mul_pow]
    have : 66000 ≤ 10 ^ 5 := by norm_num
    exact Nat.mul_le_mul_right _ this
  obtain ⟨t_sim, ht_sim, s3⟩ := simFramedBlock_exec iSim e H fuel q (leftStack ws7 L) (blanks (M + 1)) hH_bud
  rw [hfv] at s3
  set K_end := 2 * (width c₀ + 2 * H + 1) + (M + 1)
  have hblk_end : some true :: blanks (2 * (width c₀ + 2 * H + 1)) ++ blanks (M + 1) =
      some true :: blanks K_end := by
    rw [List.cons_append, ← PNP.FramedCallLayout.blanks_add]
  change Executes (step p) _ _
    (exits2 _ _ (if ans then 1 else 0), leftStack ws7 L, some ans,
      some true :: blanks (2 * (width c₀ + 2 * H + 1)) ++ blanks (M + 1)) at s3
  rw [hblk_end] at s3
  have hS1 : 1 ≤ S := by dsimp only [S]; omega
  have hS20 : 20 ≤ S := by dsimp only [S]; omega
  have hU_le : U ≤ 10 * S := by dsimp only [U, S]; omega
  have hH_le : H ≤ 100000 * S ^ 5 := by
    dsimp only [H]
    calc U ^ 5 ≤ (10 * S) ^ 5 := Nat.pow_le_pow_left hU_le 5
      _ = 100000 * S ^ 5 := by rw [Nat.mul_pow]
  have hwc0 : width c₀ ≤ 8 * S := by
    dsimp only [c₀, PNP.MovingPacketCandidate.embed, width, initial]
    simp only [List.length_nil, List.length_append]
    rw [PNP.MovingPacketLayout.payload_length e 0 (4 * e + 2) fuel (Nat.zero_le _), hfl]
    have hqt : (q.map some).tail.length ≤ q.length := by cases q <;> simp
    dsimp only [S]; omega
  have hc0_len : (c₀.2.2.1 :: c₀.2.2.2).length = width c₀ := by
    dsimp only [c₀, PNP.MovingPacketCandidate.embed, width, initial]; simp
  have hps_len : ps_all.length = 2 * H + width c₀ + 1 := by
    simp only [ps_all, List.length_append, List.length_replicate, List.length_map, hc0_len]; omega
  have hfc_scr : fieldsCost scratch7 ≤ 54 * S := by
    dsimp only [scratch7, wU]
    simp only [fieldsCost_append, fieldsCost, fieldsCost_replicate, List.length_replicate, hfl]
    dsimp only [U, S]; omega
  have hfc_ws7 : fieldsCost ws7 ≤ 55 * S := by
    dsimp only [ws7]; rw [fieldsCost_append]; dsimp only [S] at hfc_scr ⊢; omega
  have hS5_le : S ^ 5 ≤ S ^ 6 := Nat.pow_le_pow_right hS1 (by decide)
  have hS_le6 : S ≤ S ^ 6 := le_pow_of_pos hS1 (by decide)
  let bC0 := base + (repSeq (K0 + 7) skipFieldRight).len + decodeArenaPairs.len + simFramedBlock.len
  let bC1 := bC0 + ((simExitCleanup K0).retarget (fun _ => (0 : Fin 2))).len
  have hcl : ∃ t_cl M', t_cl ≤ 200 * S ∧
      Executes (step p)
        (exits2 (entry ((simExitCleanup K0).retarget (fun _ => (0 : Fin 2))) bC0 exits)
          (entry ((simExitCleanup K0).retarget (fun _ => (1 : Fin 2))) bC1 exits)
          (if ans then 1 else 0),
          leftStack ws7 L, some ans, some true :: blanks K_end)
        t_cl (exits (if ans then 1 else 0), L, none, encodeFields baseWs ++ blanks M') := by
    cases hb : ans
    · obtain ⟨tcl, M', htcl, ecl⟩ := simExitCleanup_exec baseWs scratch7 hK0 h7 iC0.retarget false L K_end
      have hpos_cl : 0 < (simExitCleanup K0).len := by simp [simExitCleanup]
      have hfc_b : fieldsCost baseWs ≤ S := by dsimp only [S]; omega
      exact ⟨tcl, M', by omega, by
        simp only [Bool.false_eq_true, ↓reduceIte, exits2_zero]
        rw [entry_of_pos (by len_pos)]; exact ecl⟩
    · obtain ⟨tcl, M', htcl, ecl⟩ := simExitCleanup_exec baseWs scratch7 hK0 h7 iC1.retarget true L K_end
      have hpos_cl : 0 < (simExitCleanup K0).len := by simp [simExitCleanup]
      have hfc_b : fieldsCost baseWs ≤ S := by dsimp only [S]; omega
      exact ⟨tcl, M', by omega, by
        simp only [↓reduceIte, exits2_one]
        rw [entry_of_pos (by len_pos)]; exact ecl⟩
  obtain ⟨t_cl, M', ht_cl, s4⟩ := hcl
  change t_sim ≤ 20 * (H + width c₀ + 1) at ht_sim
  have hall := execComp s1 (execComp (by simpa only [List.cons_append, List.append_assoc] using s2)
    (execComp s3 s4))
  refine ⟨fieldsCost ws7 + ((10 * ps_all.length + 7) + (t_sim + t_cl)), M', ?_, ?_⟩
  · rw [hps_len]
    calc fieldsCost ws7 + ((10 * (2 * H + width c₀ + 1) + 7) + (t_sim + t_cl))
        ≤ 55 * S + ((20 * H + 80 * S + 17) + ((20 * H + 160 * S + 20) + 200 * S)) := by omega
      _ = 40 * H + 495 * S + 37 := by omega
      _ ≤ 40 * (100000 * S ^ 5) + 495 * S ^ 6 + 37 * S ^ 6 := by
          have := Nat.one_le_pow 6 S hS1; omega
      _ ≤ 10 ^ 8 * S ^ 6 := by omega
  · simpa only [ws7, encodeFields_append, List.append_assoc, Nat.add_assoc] using hall

private theorem runAndCleanSim_len_pos (K0 : Nat) : 0 < (runAndCleanSim K0).len := by len_pos

attribute [irreducible] runAndCleanSim

private theorem wheel5_guard_bound {U S accLen preCost : Nat}
    (hS20 : 20 ≤ S) (hU : U ≤ 10 * S) (hpre : preCost ≤ 55 * S) (hacc : accLen ≤ 300000 * S ^ 5) :
    2 * preCost + (U + 1) ^ 5 * ((2 * 0 + (2 * (accLen + U ^ 5 * 2) + 3 * 2 + 4)) + 5 * (4 * U + 12)) ≤
      3 * 10 ^ 11 * S ^ 10 := by
  have hS1 : 1 ≤ S := by omega
  have hU1 : U + 1 ≤ 11 * S := by omega
  have hp1 : (U + 1) ^ 5 ≤ 11 ^ 5 * S ^ 5 := by
    calc (U + 1) ^ 5 ≤ (11 * S) ^ 5 := Nat.pow_le_pow_left hU1 5
      _ = 11 ^ 5 * S ^ 5 := by rw [Nat.mul_pow]
  have hpU : U ^ 5 ≤ 100000 * S ^ 5 := by
    calc U ^ 5 ≤ (10 * S) ^ 5 := Nat.pow_le_pow_left hU 5
      _ = 100000 * S ^ 5 := by rw [Nat.mul_pow]
  have hS5 : S ≤ S ^ 5 := le_pow_of_pos hS1 (by decide)
  have h1S5 : 1 ≤ S ^ 5 := olp hS1
  have hin : (2 * 0 + (2 * (accLen + U ^ 5 * 2) + 3 * 2 + 4)) + 5 * (4 * U + 12) ≤ 1100000 * S ^ 5 := by
    omega
  have hmul : (U + 1) ^ 5 * ((2 * 0 + (2 * (accLen + U ^ 5 * 2) + 3 * 2 + 4)) + 5 * (4 * U + 12)) ≤
      (11 ^ 5 * S ^ 5) * (1100000 * S ^ 5) := Nat.mul_le_mul hp1 hin
  have hpow10 : (11 ^ 5 * S ^ 5) * (1100000 * S ^ 5) = (11 ^ 5 * 1100000) * S ^ 10 := by
    rw [show (10 : Nat) = 5 + 5 from rfl, Nat.pow_add S 5 5]
    exact (fun a b x : Nat => show a * x * (b * x) = a * b * (x * x) by ring) (11 ^ 5) 1100000 (S ^ 5)
  rw [hpow10] at hmul
  have h10 : S ≤ S ^ 10 := le_pow_of_pos hS1 (by decide)
  have hc : 11 ^ 5 * 1100000 ≤ 2 * 10 ^ 11 := by decide
  have := Nat.mul_le_mul_right (S ^ 10) hc; omega

private theorem arena_scan_bound {S preCost midCost srcLen accLen mB : Nat}
    (hS20 : 20 ≤ S) (hpre : preCost ≤ 55 * S) (hmid : midCost ≤ 55 * S)
    (hsrc : srcLen ≤ 2 * S) (hacc : accLen ≤ 300000 * S ^ 5) (hmB : mB ≤ 20) :
    2 * preCost + ((srcLen + 1) *
      (2 * srcLen + 2 * midCost + 2 * (accLen + srcLen * mB) + 3 * mB + 16) + 4) ≤
      10 ^ 7 * S ^ 10 := by
  have hS1 : 1 ≤ S := by omega
  have h1S5 : 1 ≤ S ^ 5 := olp hS1
  have hS5 : S ≤ S ^ 5 := le_pow_of_pos hS1 (by decide)
  have hsm : srcLen * mB ≤ 40 * S := by have := Nat.mul_le_mul hsrc hmB; omega
  have hin : 2 * srcLen + 2 * midCost + 2 * (accLen + srcLen * mB) + 3 * mB + 16 ≤ 700000 * S ^ 5 := by
    omega
  have hs1 : srcLen + 1 ≤ 3 * S := by omega
  have hmul : (srcLen + 1) * (2 * srcLen + 2 * midCost + 2 * (accLen + srcLen * mB) + 3 * mB + 16) ≤
      (3 * S) * (700000 * S ^ 5) := Nat.mul_le_mul hs1 hin
  have h6 : (3 * S) * (700000 * S ^ 5) = 2100000 * S ^ 6 := by
    rw [Nat.mul_assoc 3, mul_const_pow_succ 700000 S 5, ← Nat.mul_assoc]
  rw [h6] at hmul
  have h6_10 : S ^ 6 ≤ S ^ 10 := Nat.pow_le_pow_right hS1 (by decide)
  have h1_10 : 1 ≤ S ^ 10 := olp hS1
  have hS_10 : S ≤ S ^ 10 := le_pow_of_pos hS1 (by decide)
  omega

private def prepArenaGuardL (K0 : Nat) : Block 1 :=
  (acrossFields1 (K0 + 7) pushEmptyField).seq
    ((acrossFields1 (K0 + 7) (appendConst [true])).seq
      ((wheelAppendConst 5 (K0 + 2) 0 [true, true]).seq
        (acrossFields1 (K0 - 1) (mapHeadWord 7 (encSymPair none) (fun b => encSymPair (some b))))))

private def prepArenaBody1 (g_se g_et g_tq : Nat) : Block 1 :=
  let K0 := g_se + g_et + g_tq + 4
  (acrossFields1 (K0 + 7) (appendConst (encSymPair none))).seq
    ((acrossFields1 (g_se + 1) (mapScanWord (g_et + g_tq + 9) (fun _ => encSymPair (some true)))).seq
      ((acrossFields1 (g_se + 1) (mapScanWord (g_et + g_tq + 9) (fun _ => fourBlankPairs))).seq
        (acrossFields1 (K0 + 7) (appendConst constPktMid))))

private def prepArenaBody2 (K0 : Nat) : Block 1 :=
  (acrossFields1 (K0 + 1) (mapScanWord 5 (fun b => encSymPair (some b)))).seq
    ((acrossFields1 (K0 + 7) (appendConst constPktEnd)).seq
      ((acrossFields1 (K0 - 1) (mapTailWord 7 (fun b => encSymPair (some b)))).seq
        ((wheelAppendConst 5 (K0 + 2) 0 [true, true]).seq
          (acrossFields1 (K0 + 7) (appendConst [true, true])))))

private def prepArena (g_se g_et g_tq : Nat) : Block 1 :=
  let K0 := g_se + g_et + g_tq + 4
  (prepArenaGuardL K0).seq ((prepArenaBody1 g_se g_et g_tq).seq (prepArenaBody2 K0))

private theorem fieldsCost_sub_le {xs ys zs : List Word} :
    fieldsCost ys ≤ fieldsCost (xs ++ ys ++ zs) := by
  simp [fieldsCost_append]; omega

private theorem prepArenaGuardL_exec {p : Program} (s t : Nat) (preQ : List Word) (fuel q : Word)
    {K0 : Nat} (hpreQ : preQ.length = K0 - 1) (hK0_ge : 1 ≤ K0)
    (ht_le : t ≤ s) (hfl : fuel.length = s + 1)
    {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (prepArenaGuardL K0) p base exits) (L : List Symbol) (M : Nat) :
    let U := 10 * (s + 1)
    let H := U ^ 5
    let wU := List.replicate U true
    let baseWs := preQ ++ [q]
    let ws7 := baseWs ++ [List.replicate t true, fuel] ++ List.replicate 5 wU
    let a4 := [true] ++ List.replicate (2 * H) true ++
      (match q.head? with | none => encSymPair none | some b => encSymPair (some b))
    let S := fieldsCost baseWs + s + 20
    ∃ t_out M', t_out ≤ 4 * 10 ^ 11 * S ^ 10 ∧
      Executes (step p) (entry (prepArenaGuardL K0) base exits, L, none, encodeFields ws7 ++ blanks M)
        t_out (exits 0, L, none, encodeFields (ws7 ++ [a4]) ++ blanks M') := by
  dsimp only
  set U := 10 * (s + 1)
  set H := U ^ 5
  set wU := List.replicate U true
  set baseWs := preQ ++ [q]
  set bt := baseWs ++ [List.replicate t true, fuel]
  set ws7 := bt ++ List.replicate 5 wU
  set S := fieldsCost baseWs + s + 20
  have hS20 : 20 ≤ S := by dsimp only [S]; omega
  have hS1 : 1 ≤ S := by omega
  have h1S10 : 1 ≤ S ^ 10 := olp hS1
  have hS10 : S ≤ S ^ 10 := le_pow_of_pos hS1 (by decide)
  have hU : U ≤ 10 * S := by dsimp only [U, S]; omega
  have hpU : H ≤ 100000 * S ^ 5 := by
    dsimp only [H]
    calc U ^ 5 ≤ (10 * S) ^ 5 := Nat.pow_le_pow_left hU 5
      _ = 100000 * S ^ 5 := by rw [Nat.mul_pow]
  have hbt_len : bt.length = K0 + 2 := by simp [bt, baseWs, hpreQ]; omega
  have hws7_len : ws7.length = K0 + 7 := by simp [ws7, hbt_len]
  have hfc7 : fieldsCost ws7 ≤ 55 * S := by
    dsimp only [ws7, bt, wU, U, S]
    simp only [fieldsCost_append, fieldsCost, fieldsCost_replicate, List.length_replicate, hfl]
    omega
  unfold prepArenaGuardL at h
  have i1 := sl h
  have i2 := sl h.seq_right
  have i3 := sl h.seq_right.seq_right
  have i4 := h.seq_right.seq_right.seq_right
  obtain ⟨t1, M1, ht1, e1⟩ := pushField_k ws7 hws7_len i1 L M
  obtain ⟨t2, M2, ht2, e2⟩ := appendConst_k ws7 [] [true] hws7_len i2 L M1
  simp only [List.nil_append] at e2
  obtain ⟨t3, M3, ht3, e3⟩ := wheelAppend_k 5 U bt [] [true] [true, true] hbt_len rfl i3 L M2
  have hfl3 : (List.replicate H [true, true]).flatten = List.replicate (2 * H) true := by
    rw [show ([true, true] : Word) = List.replicate 2 true by rfl,
      replicate_flatten_replicate, Nat.mul_comm]
  simp only [List.append_nil] at e3
  change Executes _ _ _ (_, L, none,
    encodeFields (ws7 ++ [[true] ++ (List.replicate H [true, true]).flatten]) ++ blanks M3) at e3
  rw [hfl3] at e3
  let mid4 := [List.replicate t true, fuel] ++ List.replicate 5 wU
  obtain ⟨t4, M4, ht4, e4⟩ := mapHead_k preQ mid4 (encSymPair none) (fun b => encSymPair (some b))
    q ([true] ++ List.replicate (2 * H) true) hpreQ (by simp [mid4]) i4 L M3
  have hsp4a : preQ ++ (q :: (mid4 ++ [[true] ++ List.replicate (2 * H) true])) =
      ws7 ++ [[true] ++ List.replicate (2 * H) true] := by
    simp [ws7, bt, baseWs, mid4, List.append_assoc]
  have hsp4b : preQ ++ (q :: (mid4 ++ [([true] ++ List.replicate (2 * H) true) ++
      match q.head? with | none => encSymPair none | some b => encSymPair (some b)])) =
      ws7 ++ [[true] ++ List.replicate (2 * H) true ++
        match q.head? with | none => encSymPair none | some b => encSymPair (some b)] := by
    simp [ws7, bt, baseWs, mid4, List.append_assoc]
  rw [hsp4a, hsp4b] at e4
  rw [exits1_app] at e1 e2 e3
  have hp1 : 0 < (acrossFields1 (K0 + 7) pushEmptyField).len := by
    simp only [acrossFields1_len]; omega
  have hp2 : 0 < (acrossFields1 (K0 + 7) (appendConst [true])).len := by
    simp only [acrossFields1_len]; omega
  have hp3 : 0 < (wheelAppendConst 5 (K0 + 2) 0 [true, true]).len := by
    simp only [wheelAppendConst, acrossFields1_len]; omega
  have hp4 : 0 < (acrossFields1 (K0 - 1) (mapHeadWord 7 (encSymPair none) (fun b => encSymPair (some b)))).len := by
    simp only [acrossFields1_len, mapHeadWord, Block.seq_len, Block.atom_len]; omega
  dsimp only [List.length_nil] at e3
  rw [entry_of_pos hp1, entry_seq, entry_of_pos hp2] at e1
  rw [entry_of_pos hp2, entry_seq, entry_of_pos hp3] at e2
  rw [entry_of_pos hp3, entry_of_pos hp4] at e3
  rw [entry_of_pos hp4] at e4
  have hall := execComp e1 (execComp e2 (execComp e3 e4))
  -- Bounds:
  have hfc_bt : fieldsCost bt ≤ 55 * S := by
    dsimp only [ws7] at hfc7; rw [fieldsCost_append] at hfc7; omega
  have ht3_b : t3 ≤ 3 * 10 ^ 11 * S ^ 10 := by
    refine Nat.le_trans ht3 (wheel5_guard_bound hS20 hU hfc_bt ?_)
    have := Nat.one_le_pow 5 S hS1; simp; omega
  have hfc_preQ : fieldsCost preQ + fieldsCost (q :: mid4) ≤ 55 * S := by
    have : ws7 = preQ ++ (q :: mid4) := by simp [ws7, bt, baseWs, mid4, List.append_assoc]
    rw [this, fieldsCost_append] at hfc7; exact hfc7
  have hS5_10 : S ^ 5 ≤ S ^ 10 := Nat.pow_le_pow_right hS1 (by decide)
  simp only [List.length_nil, List.length_singleton] at ht2
  simp only [encSymPair, List.length_cons, List.length_nil, max_self] at ht4
  have ht4_b : t4 ≤ 10 ^ 7 * S ^ 10 := by
    simp only [List.length_append, List.length_singleton, List.length_replicate] at ht4
    omega
  refine ⟨t1 + (t2 + (t3 + t4)), M4, by omega, ?_⟩
  rw [entry_of_pos (by len_pos)]
  have hws_eq : ws7 ++ [[true] ++ List.replicate (2 * H) true ++
      match q.head? with | none => encSymPair none | some b => encSymPair (some b)] =
      baseWs ++ [List.replicate t true, fuel] ++ List.replicate 5 wU ++
        [[true] ++ List.replicate (2 * H) true ++
          match q.head? with | none => encSymPair none | some b => encSymPair (some b)] := by
    dsimp only [ws7, bt]
  exact hall

private theorem prepArenaGuardL_len_pos (K0 : Nat) : 0 < (prepArenaGuardL K0).len := by len_pos

attribute [irreducible] prepArenaGuardL

private theorem prepArenaBody1_exec {p : Program} (s e t : Nat)
    (ws_se ws_et ws_tq : List Word) (fuel q acc : Word)
    (he_le : e ≤ s) (ht_le : t ≤ s) (hfl : fuel.length = s + 1)
    {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (prepArenaBody1 ws_se.length ws_et.length ws_tq.length) p base exits)
    (L : List Symbol) (M : Nat)
    (hacc : acc.length ≤ 250000 * (fieldsCost ([List.replicate s true] ++ ws_se ++
      [List.replicate e true] ++ ws_et ++ [List.replicate t true] ++ ws_tq ++ [q]) + s + 20) ^ 5) :
    let baseWs := [List.replicate s true] ++ ws_se ++ [List.replicate e true] ++
      ws_et ++ [List.replicate t true] ++ ws_tq ++ [q]
    let wU := List.replicate (10 * (s + 1)) true
    let ws7 := baseWs ++ [List.replicate t true, fuel] ++ List.replicate 5 wU
    let out := acc ++ encSymPair none ++
      (List.replicate e true).flatMap (fun _ => encSymPair (some true)) ++
      (List.replicate e true).flatMap (fun _ => fourBlankPairs) ++ constPktMid
    let S := fieldsCost baseWs + s + 20
    ∃ t_out M', t_out ≤ 5 * 10 ^ 7 * S ^ 10 ∧
      Executes (step p)
        (entry (prepArenaBody1 ws_se.length ws_et.length ws_tq.length) base exits,
          L, none, encodeFields (ws7 ++ [acc]) ++ blanks M)
        t_out (exits 0, L, none, encodeFields (ws7 ++ [out]) ++ blanks M') := by
  dsimp only
  set u_s := List.replicate s true
  set u_e := List.replicate e true
  set u_t := List.replicate t true
  set baseWs := [u_s] ++ ws_se ++ [u_e] ++ ws_et ++ [u_t] ++ ws_tq ++ [q]
  set wU := List.replicate (10 * (s + 1)) true
  set ws7 := baseWs ++ [u_t, fuel] ++ List.replicate 5 wU
  set K0 := ws_se.length + ws_et.length + ws_tq.length + 4
  set S := fieldsCost baseWs + s + 20
  have hS20 : 20 ≤ S := by dsimp only [S]; omega
  have hS1 : 1 ≤ S := by omega
  have hS5_10 : S ^ 5 ≤ S ^ 10 := Nat.pow_le_pow_right hS1 (by decide)
  have h1S5 : 1 ≤ S ^ 5 := olp hS1
  have hS_5 : S ≤ S ^ 5 := le_pow_of_pos hS1 (by decide)
  have hK0 : baseWs.length = K0 := by simp [baseWs, K0]; omega
  have hws7_len : ws7.length = K0 + 7 := by simp [ws7, hK0]
  have hfc7 : fieldsCost ws7 ≤ 55 * S := by
    have : fieldsCost ws7 ≤ 55 * (fieldsCost baseWs + s + 20) := by
      dsimp only [ws7, u_t, wU]
      simp only [fieldsCost_append, fieldsCost, fieldsCost_replicate, List.length_replicate, hfl]
      omega
    exact this
  unfold prepArenaBody1 at h; dsimp only at h
  have i1 := sl h
  have i2 := sl h.seq_right
  have i3 := sl h.seq_right.seq_right
  have i4 := h.seq_right.seq_right.seq_right
  obtain ⟨t1, M1, ht1, e1⟩ := appendConst_k ws7 acc (encSymPair none) hws7_len i1 L M
  let a1 := acc ++ encSymPair none
  let preE := [u_s] ++ ws_se
  let midE := ws_et ++ [u_t] ++ ws_tq ++ [q, u_t, fuel] ++ List.replicate 5 wU
  have hpreE : preE.length = ws_se.length + 1 := by simp [preE]
  have hmidE : midE.length = ws_et.length + ws_tq.length + 9 := by
    simp only [midE, List.length_append, List.length_cons, List.length_nil, List.length_replicate]
    omega
  have hspE (w : Word) : preE ++ (u_e :: (midE ++ [w])) = ws7 ++ [w] := by
    simp [preE, midE, ws7, baseWs, List.append_assoc]
  obtain ⟨t2, M2, ht2, e2⟩ :=
    mapScan_k preE midE (fun _ => encSymPair (some true)) u_e a1 hpreE hmidE i2 L M1
  let a2 := a1 ++ u_e.flatMap (fun _ => encSymPair (some true))
  rw [hspE a1, hspE a2] at e2
  obtain ⟨t3, M3, ht3, e3⟩ :=
    mapScan_k preE midE (fun _ => fourBlankPairs) u_e a2 hpreE hmidE i3 L M2
  let a3 := a2 ++ u_e.flatMap (fun _ => fourBlankPairs)
  rw [hspE a2, hspE a3] at e3
  obtain ⟨t4, M4, ht4, e4⟩ := appendConst_k ws7 a3 constPktMid hws7_len i4 L M3
  rw [exits1_app] at e1 e2 e3
  have hp1 : 0 < (acrossFields1 (K0 + 7) (appendConst (encSymPair none))).len := by
    simp only [acrossFields1_len]; omega
  have hp2 : 0 < (acrossFields1 (ws_se.length + 1)
      (mapScanWord (ws_et.length + ws_tq.length + 9) (fun _ => encSymPair (some true)))).len := by
    simp only [acrossFields1_len]; omega
  have hp3 : 0 < (acrossFields1 (ws_se.length + 1)
      (mapScanWord (ws_et.length + ws_tq.length + 9) (fun _ => fourBlankPairs))).len := by
    simp only [acrossFields1_len]; omega
  have hp4 : 0 < (acrossFields1 (K0 + 7) (appendConst constPktMid)).len := by
    simp only [acrossFields1_len]; omega
  rw [entry_of_pos hp1, entry_seq, entry_of_pos hp2] at e1
  rw [entry_of_pos hp2, entry_seq, entry_of_pos hp3] at e2
  rw [entry_of_pos hp3, entry_of_pos hp4] at e3
  rw [entry_of_pos hp4] at e4
  have hall := execComp e1 (execComp e2 (execComp e3 e4))
  -- Bounds:
  have hfc_split : fieldsCost preE + fieldsCost midE ≤ 55 * S := by
    have : ws7 = preE ++ (u_e :: midE) := by simp [preE, midE, ws7, baseWs, List.append_assoc]
    rw [this, fieldsCost_append, fieldsCost] at hfc7; omega
  have hue_len : u_e.length = e := by simp [u_e]
  have ha1_len : a1.length ≤ 260000 * S ^ 5 := by
    dsimp only [a1, encSymPair]; simp only [List.length_append, List.length_cons, List.length_nil]
    change acc.length ≤ 250000 * S ^ 5 at hacc; omega
  have ha2_len : a2.length ≤ 270000 * S ^ 5 := by
    dsimp only [a2]; rw [List.length_append, replicate_flatMap_const,
      show encSymPair (some true) = [true, false] from rfl]
    have : ((List.replicate e [true, false]).flatten).length = 2 * e := by
      induction e with | zero => rfl | succ k ih => simp [List.replicate_succ, ih]; omega
    rw [this]; have heS : e ≤ S := by dsimp only [S]; omega
    omega
  have ha3_len : a3.length ≤ 280000 * S ^ 5 := by
    dsimp only [a3]; rw [List.length_append, replicate_flatMap_const]
    have : ((List.replicate e fourBlankPairs).flatten).length = 8 * e := by
      induction e with
      | zero => rfl
      | succ k ih => simp [List.replicate_succ, ih, fourBlankPairs, encSymPair]; omega
    rw [this]; have heS : e ≤ S := by dsimp only [S]; omega
    omega
  have ht2_b : t2 ≤ 10 ^ 7 * S ^ 10 := by
    have hel : (encSymPair (some true)).length = 2 := rfl
    simp only [hel, max_self] at ht2
    rw [show (2 + 1 : Nat) = 3 from rfl] at ht2
    have h2' : t2 ≤ 2 * fieldsCost preE + ((u_e.length + 1) *
        (2 * u_e.length + 2 * fieldsCost midE + 2 * (a1.length + u_e.length * 3) + 3 * 3 + 16) + 4) :=
      Nat.le_trans ht2 (by omega)
    refine Nat.le_trans h2' (arena_scan_bound hS20 (by omega) (by omega) ?_ (by omega) (by decide))
    rw [hue_len]; dsimp only [S]; omega
  have ht3_b : t3 ≤ 10 ^ 7 * S ^ 10 := by
    have hfb : fourBlankPairs.length = 8 := rfl
    simp only [hfb, max_self] at ht3
    rw [show (8 + 1 : Nat) = 9 from rfl] at ht3
    have h3' : t3 ≤ 2 * fieldsCost preE + ((u_e.length + 1) *
        (2 * u_e.length + 2 * fieldsCost midE + 2 * (a2.length + u_e.length * 9) + 3 * 9 + 16) + 4) :=
      Nat.le_trans ht3 (by omega)
    refine Nat.le_trans h3' (arena_scan_bound hS20 (by omega) (by omega) ?_ (by omega) (by decide))
    rw [hue_len]; dsimp only [S]; omega
  have hcm : constPktMid.length = 18 := rfl
  have hen : (encSymPair none).length = 2 := rfl
  rw [hen] at ht1; rw [hcm] at ht4
  change acc.length ≤ 250000 * S ^ 5 at hacc
  refine ⟨t1 + (t2 + (t3 + t4)), M4, by omega, ?_⟩
  rw [entry_of_pos (by len_pos)]
  have hout_eq : a3 ++ constPktMid = acc ++ encSymPair none ++
      u_e.flatMap (fun _ => encSymPair (some true)) ++
      u_e.flatMap (fun _ => fourBlankPairs) ++ constPktMid := by
    simp only [a3, a2, a1, List.append_assoc]
  rw [hout_eq] at hall
  exact hall

private theorem prepArenaBody1_len_pos (g_se g_et g_tq : Nat) :
    0 < (prepArenaBody1 g_se g_et g_tq).len := by len_pos

attribute [irreducible] prepArenaBody1

private theorem prepArenaBody2_exec {p : Program} (s t : Nat) (preQ : List Word)
    (fuel q acc : Word) {K0 : Nat} (hpreQ : preQ.length = K0 - 1) (hK0_ge : 1 ≤ K0)
    (ht_le : t ≤ s) (hfl : fuel.length = s + 1)
    {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (prepArenaBody2 K0) p base exits) (L : List Symbol) (M : Nat)
    (hacc : acc.length ≤ 280000 * (fieldsCost (preQ ++ [q]) + s + 20) ^ 5) :
    let U := 10 * (s + 1)
    let H := U ^ 5
    let wU := List.replicate U true
    let baseWs := preQ ++ [q]
    let ws7 := baseWs ++ [List.replicate t true, fuel] ++ List.replicate 5 wU
    let out := acc ++ fuel.flatMap (fun b => encSymPair (some b)) ++ constPktEnd ++
      q.tail.flatMap (fun b => encSymPair (some b)) ++ List.replicate (2 * H) true ++ [true, true]
    let S := fieldsCost baseWs + s + 20
    ∃ t_out M', t_out ≤ 4 * 10 ^ 11 * S ^ 10 ∧
      Executes (step p) (entry (prepArenaBody2 K0) base exits,
        L, none, encodeFields (ws7 ++ [acc]) ++ blanks M)
        t_out (exits 0, L, none, encodeFields (ws7 ++ [out]) ++ blanks M') := by
  dsimp only
  set U := 10 * (s + 1)
  set H := U ^ 5
  set wU := List.replicate U true
  set u_t := List.replicate t true
  set baseWs := preQ ++ [q]
  set bt := baseWs ++ [u_t, fuel]
  set ws7 := bt ++ List.replicate 5 wU
  set S := fieldsCost baseWs + s + 20
  have hS20 : 20 ≤ S := by dsimp only [S]; omega
  have hS1 : 1 ≤ S := by omega
  have hS5_10 : S ^ 5 ≤ S ^ 10 := Nat.pow_le_pow_right hS1 (by decide)
  have h1S5 : 1 ≤ S ^ 5 := olp hS1
  have hS_5 : S ≤ S ^ 5 := le_pow_of_pos hS1 (by decide)
  have hU : U ≤ 10 * S := by dsimp only [U, S]; omega
  have hpU : H ≤ 100000 * S ^ 5 := by
    dsimp only [H]
    calc U ^ 5 ≤ (10 * S) ^ 5 := Nat.pow_le_pow_left hU 5
      _ = 100000 * S ^ 5 := by rw [Nat.mul_pow]
  have hK0 : baseWs.length = K0 := by simp [baseWs, hpreQ]; omega
  have hbt_len : bt.length = K0 + 2 := by simp [bt, hK0]
  have hws7_len : ws7.length = K0 + 7 := by simp [ws7, hbt_len]
  have hfc7 : fieldsCost ws7 ≤ 55 * S := by
    dsimp only [ws7, bt, u_t, wU, U, S]
    simp only [fieldsCost_append, fieldsCost, fieldsCost_replicate, List.length_replicate, hfl]
    omega
  unfold prepArenaBody2 at h
  have i1 := sl h
  have i2 := sl h.seq_right
  have i3 := sl h.seq_right.seq_right
  have i4 := sl h.seq_right.seq_right.seq_right
  have i5 := h.seq_right.seq_right.seq_right.seq_right
  -- Step 1: scan `fuel`
  let pre1 := baseWs ++ [u_t]
  let mid1 := List.replicate 5 wU
  obtain ⟨t1, M1, ht1, e1⟩ := mapScan_k pre1 mid1 (fun b => encSymPair (some b)) fuel acc
    (by simp [pre1, hK0]) (by simp [mid1]) i1 L M
  let a1 := acc ++ fuel.flatMap (fun b => encSymPair (some b))
  have hsp1 (w : Word) : pre1 ++ (fuel :: (mid1 ++ [w])) = ws7 ++ [w] := by
    simp [pre1, mid1, ws7, bt, List.append_assoc]
  rw [hsp1 acc, hsp1 a1] at e1
  -- Step 2: append `constPktEnd`
  obtain ⟨t2, M2, ht2, e2⟩ := appendConst_k ws7 a1 constPktEnd hws7_len i2 L M1
  let a2 := a1 ++ constPktEnd
  -- Step 3: `mapTail_k` on `q`
  let mid3 := [u_t, fuel] ++ List.replicate 5 wU
  obtain ⟨t3, M3, ht3, e3⟩ := mapTail_k preQ mid3 (fun b => encSymPair (some b)) q a2
    hpreQ (by simp [mid3]) i3 L M2
  let a3 := a2 ++ q.tail.flatMap (fun b => encSymPair (some b))
  have hsp3 (w : Word) : preQ ++ (q :: (mid3 ++ [w])) = ws7 ++ [w] := by
    simp [mid3, ws7, bt, baseWs, List.append_assoc]
  rw [hsp3 a2, hsp3 a3] at e3
  -- Step 4: right guards (`H` pairs)
  obtain ⟨t4, M4, ht4, e4⟩ := wheelAppend_k 5 U bt [] a3 [true, true] hbt_len rfl i4 L M3
  have hfl4 : (List.replicate H [true, true]).flatten = List.replicate (2 * H) true := by
    rw [show ([true, true] : Word) = List.replicate 2 true by rfl,
      replicate_flatten_replicate, Nat.mul_comm]
  simp only [List.append_nil] at e4
  let a4 := a3 ++ List.replicate (2 * H) true
  change Executes _ _ _ (_, L, none,
    encodeFields (ws7 ++ [a3 ++ (List.replicate H [true, true]).flatten]) ++ blanks M4) at e4
  rw [hfl4] at e4
  -- Step 5: final `[true, true]`
  obtain ⟨t5, M5, ht5, e5⟩ := appendConst_k ws7 a4 [true, true] hws7_len i5 L M4
  rw [exits1_app] at e1 e2 e3 e4
  have hp1 : 0 < (acrossFields1 (K0 + 1) (mapScanWord 5 (fun b => encSymPair (some b)))).len := by
    simp only [acrossFields1_len]; omega
  have hp2 : 0 < (acrossFields1 (K0 + 7) (appendConst constPktEnd)).len := by
    simp only [acrossFields1_len]; omega
  have hp3 : 0 < (acrossFields1 (K0 - 1) (mapTailWord 7 (fun b => encSymPair (some b)))).len := by
    simp only [acrossFields1_len, mapTailWord, Block.seq_len, Block.atom_len]; omega
  have hp4 : 0 < (wheelAppendConst 5 (K0 + 2) 0 [true, true]).len := by
    simp only [wheelAppendConst, acrossFields1_len]; omega
  have hp5 : 0 < (acrossFields1 (K0 + 7) (appendConst [true, true])).len := by
    simp only [acrossFields1_len]; omega
  dsimp only [List.length_nil] at e4
  rw [entry_of_pos hp1, entry_seq, entry_of_pos hp2] at e1
  rw [entry_of_pos hp2, entry_seq, entry_of_pos hp3] at e2
  rw [entry_of_pos hp3, entry_seq, entry_of_pos hp4] at e3
  rw [entry_of_pos hp4, entry_of_pos hp5] at e4
  rw [entry_of_pos hp5] at e5
  have hall := execComp e1 (execComp e2 (execComp e3 (execComp e4 e5)))
  -- Bounds:
  have hpair_fl : ∀ w : Word, (w.flatMap (fun b => encSymPair (some b))).length = 2 * w.length := by
    intro w; induction w with
    | nil => rfl
    | cons b w ih =>
        rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
        have : (encSymPair (some b)).length = 2 := by cases b <;> rfl
        omega
  change acc.length ≤ 280000 * S ^ 5 at hacc
  have ha1_len : a1.length ≤ 285000 * S ^ 5 := by
    dsimp only [a1]; rw [List.length_append, hpair_fl, hfl]
    have hsS : s ≤ S := by dsimp only [S]; omega
    omega
  have hce : constPktEnd.length = 4 := rfl
  have ha2_len : a2.length ≤ 290000 * S ^ 5 := by
    dsimp only [a2]; rw [List.length_append, hce]; omega
  have hq_le : q.length ≤ S := by
    dsimp only [S, baseWs]; simp [fieldsCost_append, fieldsCost]; omega
  have ha3_len : a3.length ≤ 300000 * S ^ 5 := by
    dsimp only [a3]; rw [List.length_append, hpair_fl]
    have : q.tail.length ≤ q.length := by cases q <;> simp
    omega
  have ha4_len : a4.length ≤ 500000 * S ^ 5 := by
    dsimp only [a4]; rw [List.length_append, List.length_replicate]; omega
  have hfc_1 : fieldsCost pre1 + fieldsCost mid1 ≤ 55 * S := by
    have : ws7 = pre1 ++ (fuel :: mid1) := by simp [pre1, mid1, ws7, bt, List.append_assoc]
    rw [this, fieldsCost_append, fieldsCost] at hfc7; omega
  have ht1_b : t1 ≤ 10 ^ 7 * S ^ 10 := by
    have hef : (encSymPair (some false)).length = 2 := rfl
    have het : (encSymPair (some true)).length = 2 := rfl
    simp only [hef, het, max_self] at ht1
    rw [show (2 + 1 : Nat) = 3 from rfl] at ht1
    have h1' : t1 ≤ 2 * fieldsCost pre1 + ((fuel.length + 1) *
        (2 * fuel.length + 2 * fieldsCost mid1 + 2 * (acc.length + fuel.length * 3) + 3 * 3 + 16) + 4) :=
      Nat.le_trans ht1 (by omega)
    refine Nat.le_trans h1' (arena_scan_bound hS20 (by omega) (by omega) ?_ (by omega) (by decide))
    rw [hfl]; dsimp only [S]; omega
  have hfc_3 : fieldsCost preQ + fieldsCost mid3 ≤ 55 * S := by
    have : ws7 = preQ ++ (q :: mid3) := by simp [mid3, ws7, bt, baseWs, List.append_assoc]
    rw [this, fieldsCost_append, fieldsCost] at hfc7; omega
  have ht3_b : t3 ≤ 10 ^ 7 * S ^ 10 := by
    have hef : (encSymPair (some false)).length = 2 := rfl
    have het : (encSymPair (some true)).length = 2 := rfl
    simp only [hef, het, max_self] at ht3
    rw [show (2 + 1 : Nat) = 3 from rfl] at ht3
    exact Nat.le_trans ht3 (arena_scan_bound hS20 (by omega) (by omega) (by omega) (by omega) (by decide))
  have hfc_bt : fieldsCost bt ≤ 55 * S := by
    dsimp only [ws7] at hfc7; rw [fieldsCost_append] at hfc7; omega
  have ht4_b : t4 ≤ 3 * 10 ^ 11 * S ^ 10 := by
    simp only [fieldsCost, List.length_cons, List.length_nil] at ht4
    exact Nat.le_trans ht4 (wheel5_guard_bound hS20 hU hfc_bt ha3_len)
  rw [hce] at ht2
  simp only [List.length_cons, List.length_nil] at ht5
  refine ⟨t1 + (t2 + (t3 + (t4 + t5))), M5, by omega, ?_⟩
  rw [entry_of_pos (by len_pos)]
  have hout_eq : a4 ++ [true, true] = acc ++ fuel.flatMap (fun b => encSymPair (some b)) ++
      constPktEnd ++ q.tail.flatMap (fun b => encSymPair (some b)) ++
      List.replicate (2 * H) true ++ [true, true] := by
    simp only [a4, a3, a2, a1, List.append_assoc]
  rw [hout_eq] at hall
  exact hall

private theorem prepArenaBody2_len_pos (K0 : Nat) : 0 < (prepArenaBody2 K0).len := by len_pos

attribute [irreducible] prepArenaBody2

/-- Relocatable guarded `MovingPacketSimulator` call block:
given `encodeFields ([1^s] ++ ws_se ++ [1^e] ++ ws_et ++ [1^t] ++ ws_tq ++ [q]) ++ blanks M`
with `e ≤ s` and `t ≤ s`, constructs the `MovingPacketCandidate.embed` arena with `H = (10*(s+1))^5`
blank guard pairs, runs `simFramedBlock`, wipes all scratch fields back to `blanks`, preserves all
caller fields, and exits `1` iff `evalCode e q t = some true` (else `0`) in `≤ 10^12 * S^10` steps. -/
def simCallBlock (g_se g_et g_tq : Nat) : Block 2 :=
  let K0 := g_se + g_et + g_tq + 4
  (prepFuelWheels g_se g_et g_tq).seq
    ((prepArena g_se g_et g_tq).seq (runAndCleanSim K0))

/-- `simCallBlock g_se g_et g_tq` has strictly positive length. -/
theorem simCallBlock_len_pos (g_se g_et g_tq : Nat) :
    0 < (simCallBlock g_se g_et g_tq).len := by len_pos

/-- End-to-end execution specification of `simCallBlock`: given `e ≤ s` and `t ≤ s`,
simulates `evalCode e q t` inside a guarded `MovingPacketSimulator` arena, wipes all scratch
fields back to `blanks`, preserves all caller fields, and exits `1` iff `evalCode e q t = some true`
(else `0`) within `10 ^ 12 * S ^ 10` steps. -/
theorem simCallBlock_exec {p : Program} (s e t : Nat) (ws_se ws_et ws_tq : List Word) (q : Word)
    (he_le : e ≤ s) (ht_le : t ≤ s) {base : Nat} {exits : Fin 2 → Nat}
    (h : Installed (simCallBlock ws_se.length ws_et.length ws_tq.length) p base exits)
    (L : List Symbol) (M : Nat) :
    let baseWs := [List.replicate s true] ++ ws_se ++ [List.replicate e true] ++
      ws_et ++ [List.replicate t true] ++ ws_tq ++ [q]
    let ans := decide (BinaryMachine.evalCode e q t = some true)
    let S := fieldsCost baseWs + s + 20
    ∃ t_call M', t_call ≤ 10 ^ 12 * S ^ 10 ∧
      Executes (step p) (base, L, none, encodeFields baseWs ++ blanks M)
        t_call (exits (if ans then 1 else 0), L, none, encodeFields baseWs ++ blanks M') := by
  dsimp only
  set u_s := List.replicate s true
  set u_e := List.replicate e true
  set u_t := List.replicate t true
  set preQ := [u_s] ++ ws_se ++ [u_e] ++ ws_et ++ [u_t] ++ ws_tq
  set baseWs := preQ ++ [q]
  set K0 := ws_se.length + ws_et.length + ws_tq.length + 4
  set S := fieldsCost baseWs + s + 20
  set U := 10 * (s + 1)
  set H := U ^ 5
  have hS20 : 20 ≤ S := by dsimp only [S]; omega
  have hS1 : 1 ≤ S := by omega
  have hU : U ≤ 10 * S := by dsimp only [U, S]; omega
  have hpU : H ≤ 100000 * S ^ 5 := by
    dsimp only [H]
    calc U ^ 5 ≤ (10 * S) ^ 5 := Nat.pow_le_pow_left hU 5
      _ = 100000 * S ^ 5 := by rw [Nat.mul_pow]
  have hpreQ : preQ.length = K0 - 1 := by simp [preQ, K0]; omega
  have hK0 : baseWs.length = K0 := by simp [baseWs, preQ, K0]; omega
  unfold simCallBlock at h; dsimp only at h
  have iFW := sl h
  have iAr := sl h.seq_right
  have iRC := h.seq_right.seq_right
  have hb_eq : [u_s] ++ ws_se ++ [u_e] ++ ws_et ++ [u_t] ++ ws_tq ++ [q] = baseWs := by
    simp [baseWs, preQ, List.append_assoc]
  obtain ⟨fuel, t_fw, M1, hfl, hfv, htfw, e_fw⟩ :=
    prepFuelWheels_exec s e t ws_se ws_et ws_tq q ht_le iFW L M
  rw [hb_eq] at e_fw
  -- Unpack `prepArena`:
  unfold prepArena at iAr; dsimp only at iAr
  have iA1 := sl iAr
  have iA2 := sl iAr.seq_right
  have iA3 := iAr.seq_right.seq_right
  obtain ⟨ta1, M2, hta1, ea1⟩ :=
    prepArenaGuardL_exec s t preQ fuel q hpreQ (by omega) ht_le hfl iA1 L M1
  let acc1 := [true] ++ List.replicate (2 * H) true ++
    (match q.head? with | none => encSymPair none | some b => encSymPair (some b))
  have h1S5 : 1 ≤ S ^ 5 := olp hS1
  have hacc1 : acc1.length ≤ 250000 * S ^ 5 := by
    dsimp only [acc1]
    have : (match q.head? with | none => encSymPair none | some b => encSymPair (some b)).length = 2 := by
      cases q with | nil => rfl | cons b _ => cases b <;> rfl
    simp only [List.length_append, List.length_singleton, List.length_replicate, this]; omega
  obtain ⟨ta2, M3, hta2, ea2⟩ :=
    prepArenaBody1_exec s e t ws_se ws_et ws_tq fuel q acc1 he_le ht_le hfl iA2 L M2
      (by simpa only [hb_eq] using hacc1)
  rw [hb_eq] at ea2
  let acc2 := acc1 ++ encSymPair none ++
    u_e.flatMap (fun _ => encSymPair (some true)) ++
    u_e.flatMap (fun _ => fourBlankPairs) ++ constPktMid
  have hacc2 : acc2.length ≤ 280000 * S ^ 5 := by
    dsimp only [acc2]
    rw [List.length_append, List.length_append, List.length_append, List.length_append]
    have h1 : (encSymPair none).length = 2 := rfl
    have h2 : (u_e.flatMap (fun _ => encSymPair (some true))).length = 2 * e := by
      dsimp only [u_e]; induction e with
      | zero => rfl | succ k ih => simp [List.replicate_succ, encSymPair, ih]; omega
    have h3 : (u_e.flatMap (fun _ => fourBlankPairs)).length = 8 * e := by
      dsimp only [u_e]; induction e with
      | zero => rfl | succ k ih => simp [List.replicate_succ, fourBlankPairs, encSymPair, ih]; omega
    have h4 : constPktMid.length = 18 := rfl
    have heS : e ≤ S := by dsimp only [S]; omega
    have hS5 : S ≤ S ^ 5 := le_pow_of_pos hS1 (by decide)
    omega
  obtain ⟨ta3, M4, hta3, ea3⟩ :=
    prepArenaBody2_exec s t preQ fuel q acc2 hpreQ (by omega) ht_le hfl iA3 L M3 hacc2
  -- Show final arena word equals `true :: flatPairs ps_all`:
  let c₀ := PNP.MovingPacketCandidate.embed 0 e (4 * e + 2) fuel (initial q)
  let ps_all := List.replicate H (true, true) ++ (c₀.2.2.1 :: c₀.2.2.2).map symPairOf ++
    List.replicate (H + 1) (true, true)
  have hfn : symPairOf = (fun s => match s with
      | none => (false, true) | some false => (false, false) | some true => (true, false)) := by
    funext a; cases a <;> rfl
  have har_eq : acc2 ++ fuel.flatMap (fun b => encSymPair (some b)) ++ constPktEnd ++
      q.tail.flatMap (fun b => encSymPair (some b)) ++ List.replicate (2 * H) true ++ [true, true] =
      true :: flatPairs ps_all := by
    have hrg : List.replicate (2 * H) true ++ [true, true] = List.replicate (2 * (H + 1)) true := by
      rw [show 2 * (H + 1) = 2 * H + 2 by omega, List.replicate_add]; rfl
    have hfp : flatPairs ps_all = List.replicate (2 * H) true ++
        (c₀.2.2.1 :: c₀.2.2.2).flatMap encSymPair ++ List.replicate (2 * (H + 1)) true := by
      simp only [ps_all, hfn, flatPairs_append, (guardPairs_spec H).1, (guardPairs_spec (H + 1)).1,
        (symToPair_spec (c₀.2.2.1 :: c₀.2.2.2)).1, List.append_assoc]
    rw [hfp, embed_pkt_flatMap]
    simp only [acc2, acc1, u_e, hrg, List.cons_append, List.nil_append, List.append_assoc]
  rw [har_eq] at ea3
  -- Run `runAndCleanSim`:
  have hq_fc : q.length ≤ fieldsCost baseWs := by
    dsimp only [baseWs]; simp [fieldsCost_append, fieldsCost]; omega
  obtain ⟨t_rc, M5, ht_rc, e_rc⟩ :=
    runAndCleanSim_exec s e t baseWs fuel q hK0 he_le ht_le hfl hfv hq_fc iRC L M4
  -- Compose `e_fw`, `ea1`, `ea2`, `ea3`, `e_rc`:
  rw [exits1_app] at e_fw ea1 ea2 ea3
  have hp_fw := prepFuelWheels_len_pos ws_se.length ws_et.length ws_tq.length
  have hp_a1 := prepArenaGuardL_len_pos K0
  have hp_a2 := prepArenaBody1_len_pos ws_se.length ws_et.length ws_tq.length
  have hp_a3 := prepArenaBody2_len_pos K0
  have hp_rc := runAndCleanSim_len_pos K0
  rw [entry_of_pos hp_fw, entry_seq, entry_of_pos (by len_pos)] at e_fw
  rw [entry_of_pos hp_a1, entry_seq, entry_of_pos hp_a2] at ea1
  rw [entry_of_pos hp_a2, entry_of_pos hp_a3] at ea2
  rw [entry_of_pos hp_a3, entry_of_pos hp_rc] at ea3
  simp only [baseWs, acc2, acc1, u_e, u_t, ps_all, c₀, H, U, List.append_assoc] at e_fw ea1 ea2 ea3 e_rc
  have hall := execComp e_fw (execComp ea1 (execComp ea2 (execComp ea3 e_rc)))
  -- Bound total steps:
  have hS2_10 : S ^ 2 ≤ S ^ 10 := Nat.pow_le_pow_right hS1 (by decide)
  have hS6_10 : S ^ 6 ≤ S ^ 10 := Nat.pow_le_pow_right hS1 (by decide)
  rw [hb_eq] at htfw hta2
  change t_fw ≤ 40000 * S ^ 2 at htfw
  change ta1 ≤ 4 * 10 ^ 11 * S ^ 10 at hta1
  change ta2 ≤ 5 * 10 ^ 7 * S ^ 10 at hta2
  change ta3 ≤ 4 * 10 ^ 11 * S ^ 10 at hta3
  change t_rc ≤ 10 ^ 8 * S ^ 6 at ht_rc
  refine ⟨t_fw + (ta1 + (ta2 + (ta3 + t_rc))), M5, ?_, ?_⟩
  · omega
  · simpa only [baseWs, List.append_assoc] using hall

attribute [irreducible] simCallBlock

/-! ## Section 3: Physical Formula Verifier, Streaming Restriction, and Universal/Timeout Search -/

/-! ### Generic Relocatable Finite-State Control Combinator (`dfaMachine`) -/

/-- Cumulative state offset of state `i` inside `dfaMachine B` (sum of lengths of
blocks `B 0 .. B (i - 1)`). -/
def dfaOffset {K : Nat} (B : Fin K → Block (K + 1)) : Nat → Nat
  | 0 => 0
  | i + 1 => dfaOffset B i + (if h : i < K then (B ⟨i, h⟩).len else 0)

/-- Exit wiring for state block `B s` inside `dfaMachine B`: exits `0 .. K - 1` jump
to the corresponding internal state offsets, while exit `K` leaves via `exits s`. -/
def dfaExits {K : Nat} (B : Fin K → Block (K + 1)) (base : Nat) (exits : Fin K → Nat)
    (s : Fin K) : Fin (K + 1) → Nat :=
  fun j => if j.val < K then base + dfaOffset B j.val else exits s

/-- Concatenated instruction rows of states `0 .. m - 1` of `dfaMachine B`. -/
def dfaRows {K : Nat} (B : Fin K → Block (K + 1)) (base : Nat) (exits : Fin K → Nat) : Nat → Program
  | 0 => []
  | i + 1 => dfaRows B base exits i ++
      (if h : i < K then (B ⟨i, h⟩).rows (base + dfaOffset B i) (dfaExits B base exits ⟨i, h⟩) else [])

/-- The length of `dfaRows B base exits m` equals `dfaOffset B m`. -/
theorem dfaRows_length {K : Nat} (B : Fin K → Block (K + 1)) (base : Nat) (exits : Fin K → Nat) :
    ∀ m, (dfaRows B base exits m).length = dfaOffset B m
  | 0 => rfl
  | m + 1 => by
      simp only [dfaRows, dfaOffset, List.length_append, dfaRows_length B base exits m]
      split_ifs with h
      · rw [(B ⟨m, h⟩).rows_length]
      · rfl

/-- `dfaOffset B` is monotone in the state index. -/
theorem dfaOffset_mono {K : Nat} (B : Fin K → Block (K + 1)) {i j : Nat} (hij : i ≤ j) :
    dfaOffset B i ≤ dfaOffset B j := by
  induction hij with
  | refl => exact le_rfl
  | step _ ih => dsimp only [dfaOffset]; omega

/-- Relocatable `K`-state finite-state control combinator: compiles a family
`B : Fin K → Block (K + 1)` into a `Block K` where each state `s` transitions to any state
`j : Fin K` via exit `j` or exits the machine on exit `K` (mapped to outer exit `s`). -/
def dfaMachine {K : Nat} (B : Fin K → Block (K + 1)) : Block K :=
  ⟨dfaOffset B K, fun base exits => dfaRows B base exits K, fun base exits => dfaRows_length B base exits K⟩

/-- `(dfaMachine B).len = dfaOffset B K`. -/
@[simp] theorem dfaMachine_len {K : Nat} (B : Fin K → Block (K + 1)) :
    (dfaMachine B).len = dfaOffset B K := rfl

/-- `dfaMachine B` has positive length whenever `0 < K` and `0 < (B 0).len`. -/
theorem dfaMachine_len_pos {K : Nat} (B : Fin K → Block (K + 1)) (hK : 0 < K)
    (hpos : 0 < (B ⟨0, hK⟩).len) : 0 < (dfaMachine B).len := by
  have h1 : dfaOffset B 1 = (B ⟨0, hK⟩).len := by simp [dfaOffset, hK]
  have hle : dfaOffset B 1 ≤ dfaOffset B K := dfaOffset_mono B hK
  dsimp only [dfaMachine]; omega

/-- Extracts an `Installed` witness for state block `B s` at offset `base + dfaOffset B s`
from `Installed (dfaMachine B) p base exits`. -/
theorem dfaMachine_part {K : Nat} {B : Fin K → Block (K + 1)} {p : Program}
    {base : Nat} {exits : Fin K → Nat}
    (hpos : ∀ s : Fin K, 0 < (B s).len)
    (h : Installed (dfaMachine B) p base exits) (s : Fin K) :
    Installed (B s) p (base + dfaOffset B s.val) (dfaExits B base exits s) := by
  have hslice : ∀ m ≤ K, ∀ (u : Fin K), u.val < m → ∀ r, r < (B u).len →
      let rowsM := dfaRows B base exits m
      let rowsU := (B u).rows (base + dfaOffset B u.val) (dfaExits B base exits u)
      rowsM[dfaOffset B u.val + r]? = rowsU[r]? := by
    intro m
    induction m with
    | zero => intro _ u hu; omega
    | succ m ih =>
        intro hmK u hum r hr
        have hm_lt : m < K := by omega
        simp only [dfaRows, hm_lt, ↓reduceDIte]
        by_cases hu_lt : u.val < m
        · have hle : dfaOffset B (u.val + 1) ≤ dfaOffset B m := dfaOffset_mono B (by omega)
          have hstep : dfaOffset B (u.val + 1) = dfaOffset B u.val + (B u).len := by
            simp [dfaOffset, u.isLt]
          rw [List.getElem?_append_left (by rw [dfaRows_length]; omega)]
          exact ih (by omega) u hu_lt r hr
        · have hum_eq : u.val = m := by omega
          have hu_eq : (⟨m, hm_lt⟩ : Fin K) = u := Fin.ext hum_eq.symm
          subst hum_eq
          rw [hu_eq, List.getElem?_append_right (by rw [dfaRows_length]; omega)]
          simp [dfaRows_length]
  obtain ⟨hex, hlen, hget⟩ := h
  dsimp only [dfaMachine] at hlen hget
  have hs_end : dfaOffset B s.val + (B s).len ≤ dfaOffset B K := by
    have hstep : dfaOffset B (s.val + 1) = dfaOffset B s.val + (B s).len := by
      simp [dfaOffset, s.isLt]
    rw [← hstep]; exact dfaOffset_mono B s.isLt
  refine ⟨fun j => ?_, by omega, fun r hr => ?_⟩
  · dsimp only [dfaExits]
    split_ifs with hj
    · have hj_pos := hpos ⟨j.val, hj⟩
      have hstep : dfaOffset B (j.val + 1) = dfaOffset B j.val + (B ⟨j.val, hj⟩).len := by
        simp [dfaOffset, hj]
      have hle := dfaOffset_mono B (show j.val + 1 ≤ K by omega)
      omega
    · exact hex s
  · have hgr := hget (dfaOffset B s.val + r) (by omega)
    rw [← Nat.add_assoc] at hgr
    exact hgr.trans (hslice K le_rfl s s.isLt r hr)

/-! ### Streaming Word Transducer & `restrictQueryBlock` -/

/-- Pure fold step of a `K`-state streaming word transducer `stepFn`: updates state
and appends emitted bits to the output accumulator. -/
def streamFoldStep {K : Nat} (stepFn : Fin K → Bool → Fin K × Word)
    (st : Fin K × Word) (bit : Bool) : Fin K × Word :=
  let r := stepFn st.1 bit
  (r.1, st.2 ++ r.2)

/-- Single DFA state block `s : Fin K` of `streamTransduceWord`: on `none` rewinds
left across `src` and exits `K`; on `false`/`true` shuttles across `mid` to append the emitted
bits to `acc` and jumps to the next state. -/
def streamTransStep {K : Nat} (stepFn : Fin K → Bool → Fin K × Word) (k_mid : Nat)
    (s : Fin K) : Block (K + 1) :=
  let rF := stepFn s false
  let rT := stepFn s true
  seq3 (Block.branch3 (0, 3) (1, 4) (2, 5))
    (skipFieldLeft.retarget (fun _ => ⟨K, Nat.lt_succ_self K⟩))
    ((shuttleBit1 false (acrossFields1 k_mid (appendConst rF.2))).retarget
      (fun _ => ⟨rF.1.val, Nat.lt_trans rF.1.isLt (Nat.lt_succ_self K)⟩))
    ((shuttleBit1 true (acrossFields1 k_mid (appendConst rT.2))).retarget
      (fun _ => ⟨rT.1.val, Nat.lt_trans rT.1.isLt (Nat.lt_succ_self K)⟩))

/-- `streamTransStep stepFn k_mid s` has strictly positive length. -/
theorem streamTransStep_len_pos {K : Nat} (stepFn : Fin K → Bool → Fin K × Word)
    (k_mid : Nat) (s : Fin K) : 0 < (streamTransStep stepFn k_mid s).len := by len_pos

/-- Relocatable `K`-state streaming word transducer: scans `src` left-to-right from
state `0`, appending `stepFn`'s output bits to `acc` across `k_mid` middle fields, preserving
`src` and `mid`, and exiting via the final DFA state. -/
def streamTransduceWord {K : Nat} (stepFn : Fin K → Bool → Fin K × Word) (k_mid : Nat) : Block K :=
  (Block.atom 2).seq (dfaMachine (streamTransStep stepFn k_mid))

/-- Execution specification and quadratic step bound for `streamTransduceWord`: produces
`res := src.foldl (streamFoldStep stepFn) (0, acc)` in the rightmost field and exits `res.1`. -/
theorem streamTransduceWord_exec {p : Program} {K : Nat} (hK : 0 < K)
    (stepFn : Fin K → Bool → Fin K × Word) (mid : List Word)
    {mB : Nat} (hmB : ∀ (s : Fin K) (b : Bool), (stepFn s b).2.length ≤ mB)
    {base : Nat} {exits : Fin K → Nat}
    (h : Installed (streamTransduceWord stepFn mid.length) p base exits)
    (src acc : Word) (L : List Symbol) (M : Nat) :
    let res := src.foldl (streamFoldStep stepFn) (⟨0, hK⟩, acc)
    let mCap := mB + 1
    ∃ t M', t ≤ (src.length + 1) *
        (2 * src.length + 2 * fieldsCost mid + 2 * (acc.length + src.length * mCap) + 3 * mCap + 16) ∧
      Executes (step p)
        (base, L, none, encodeFields (src :: (mid ++ [acc])) ++ blanks M)
        t (exits res.1, L, none, encodeFields (src :: (mid ++ [res.2])) ++ blanks M') := by
  dsimp only
  set mCap := mB + 1
  set stepCap := 2 * src.length + 2 * fieldsCost mid +
    2 * (acc.length + src.length * mCap) + 3 * mCap + 16
  unfold streamTransduceWord at h
  have iEnter := h.seq_left (Or.inl hK)
  have iDfa := h.seq_right
  have hd_pos := dfaMachine_len_pos (streamTransStep stepFn mid.length) hK
    (streamTransStep_len_pos stepFn mid.length ⟨0, hK⟩)
  set bDfa := base + (Block.atom 2).len
  have s_enter := Block.atom_exec iEnter
    (t := (L, none, encodeFields (src :: (mid ++ [acc])) ++ blanks M))
    (t' := right (L, none, encodeFields (src :: (mid ++ [acc])) ++ blanks M)) rfl
  rw [exits1_app, entry_of_pos hd_pos] at s_enter
  have hloop : ∀ (v u : Word) (s : Fin K) (curAcc : Word) (Mc : Nat),
      u.length + v.length = src.length →
      curAcc.length ≤ acc.length + u.length * mCap →
      let res_v := v.foldl (streamFoldStep stepFn) (s, curAcc)
      ∃ t_l M', t_l ≤ v.length * stepCap + ((u ++ v).length + 3) ∧
        Executes (step p)
          (bDfa + dfaOffset (streamTransStep stepFn mid.length) s.val,
            u.reverse.map some ++ none :: L,
            (v.map some ++ none :: (encodeFields (mid ++ [curAcc]) ++ blanks Mc)).head?.getD none,
            (v.map some ++ none :: (encodeFields (mid ++ [curAcc]) ++ blanks Mc)).tail)
          t_l
          (exits res_v.1, L, none, encodeFields ((u ++ v) :: (mid ++ [res_v.2])) ++ blanks M') := by
    intro v
    induction v with
    | nil =>
        intro u s curAcc Mc huv _
        dsimp only
        simp only [List.foldl_nil, List.append_nil, List.map_nil, List.nil_append,
          List.head?_cons, Option.getD_some, List.tail_cons, List.length_nil, Nat.zero_mul, Nat.zero_add]
        have iSt := dfaMachine_part (streamTransStep_len_pos stepFn mid.length) iDfa s
        obtain ⟨hb, hc0, _, _⟩ := s3p iSt
        set td0 : TapeData := (u.reverse.map some ++ none :: L, none,
          encodeFields (mid ++ [curAcc]) ++ blanks Mc)
        have sb := Block.branch3_exec hb (t := td0) (t' := td0) rfl
        dsimp only [exits3_zero] at sb
        rw [entry_of_pos (by len_pos)] at sb
        have s_back := skipFieldLeft_exec hc0.retarget u L (encodeFields (mid ++ [curAcc]) ++ blanks Mc)
        have hex_end : dfaExits (streamTransStep stepFn mid.length) bDfa exits s ⟨K, Nat.lt_succ_self K⟩ =
            exits s := by simp [dfaExits]
        rw [hex_end] at s_back
        refine ⟨1 + (u.length + 2), Mc, by omega, ?_⟩
        simp only [encodeFields_cons, List.cons_append, List.append_assoc]
        exact execComp sb s_back
    | cons b v ih =>
        intro u s curAcc Mc huv hacc_le
        dsimp only
        have iSt := dfaMachine_part (streamTransStep_len_pos stepFn mid.length) iDfa s
        obtain ⟨hb, _, hcF, hcT⟩ := s3p iSt
        let r := stepFn s b
        have hrb_le : r.2.length ≤ mCap := by have := hmB s b; dsimp only [r, mCap]; omega
        have hstep1 : ∃ t_s ≤ 1 + (2 * v.length + (2 * fieldsCost mid + (2 * curAcc.length + 3 * r.2.length + 4)) + 7),
            Executes (step p)
              (bDfa + dfaOffset (streamTransStep stepFn mid.length) s.val,
                u.reverse.map some ++ none :: L, some b,
                v.map some ++ none :: (encodeFields (mid ++ [curAcc]) ++ blanks Mc))
              t_s
              (bDfa + dfaOffset (streamTransStep stepFn mid.length) r.1.val,
                (u ++ [b]).reverse.map some ++ none :: L,
                (v.map some ++ none :: (encodeFields (mid ++ [curAcc ++ r.2]) ++ blanks (Mc - r.2.length))).head?.getD none,
                (v.map some ++ none :: (encodeFields (mid ++ [curAcc ++ r.2]) ++ blanks (Mc - r.2.length))).tail) := by
          cases b
          · dsimp only [r] at *
            set tdf : TapeData := (u.reverse.map some ++ none :: L, some false,
              v.map some ++ none :: (encodeFields (mid ++ [curAcc]) ++ blanks Mc))
            have sb := Block.branch3_exec hb (t := tdf) (t' := tdf) rfl
            dsimp only [exits3_one] at sb
            rw [entry_of_pos (by len_pos)] at sb
            obtain ⟨ts, hts, hexs⟩ := shuttleBit1_bound false hcF.retarget
              (u.reverse.map some ++ none :: L) v
              (R := encodeFields (mid ++ [curAcc]) ++ blanks Mc)
              (R' := encodeFields (mid ++ [curAcc ++ (stepFn s false).2]) ++ blanks (Mc - (stepFn s false).2.length))
              (fun hi => by
                simpa only [encodeFields_append, List.append_assoc] using
                  acrossFields1_bound mid hi (R := encodeFields [curAcc] ++ blanks Mc)
                    (R' := encodeFields [curAcc ++ (stepFn s false).2] ++ blanks (Mc - (stepFn s false).2.length))
                    (fun hi2 => appendConst_exec (stepFn s false).2 hi2 curAcc _ Mc))
            have hex_f : dfaExits (streamTransStep stepFn mid.length) bDfa exits s
                ⟨(stepFn s false).1.val, Nat.lt_trans (stepFn s false).1.isLt (Nat.lt_succ_self K)⟩ =
                bDfa + dfaOffset (streamTransStep stepFn mid.length) (stepFn s false).1.val := by
              simp [dfaExits, (stepFn s false).1.isLt]
            rw [hex_f] at hexs
            exact ⟨1 + ts, by omega,
              by simpa only [r, tdf, List.reverse_append, List.reverse_singleton, List.map_cons,
                List.map_nil, List.cons_append, List.singleton_append, List.append_assoc] using! execComp sb hexs⟩
          · dsimp only [r] at *
            set tdt : TapeData := (u.reverse.map some ++ none :: L, some true,
              v.map some ++ none :: (encodeFields (mid ++ [curAcc]) ++ blanks Mc))
            have sb := Block.branch3_exec hb (t := tdt) (t' := tdt) rfl
            dsimp only [exits3_two] at sb
            rw [entry_of_pos (by len_pos)] at sb
            obtain ⟨ts, hts, hexs⟩ := shuttleBit1_bound true hcT.retarget
              (u.reverse.map some ++ none :: L) v
              (R := encodeFields (mid ++ [curAcc]) ++ blanks Mc)
              (R' := encodeFields (mid ++ [curAcc ++ (stepFn s true).2]) ++ blanks (Mc - (stepFn s true).2.length))
              (fun hi => by
                simpa only [encodeFields_append, List.append_assoc] using
                  acrossFields1_bound mid hi (R := encodeFields [curAcc] ++ blanks Mc)
                    (R' := encodeFields [curAcc ++ (stepFn s true).2] ++ blanks (Mc - (stepFn s true).2.length))
                    (fun hi2 => appendConst_exec (stepFn s true).2 hi2 curAcc _ Mc))
            have hex_t : dfaExits (streamTransStep stepFn mid.length) bDfa exits s
                ⟨(stepFn s true).1.val, Nat.lt_trans (stepFn s true).1.isLt (Nat.lt_succ_self K)⟩ =
                bDfa + dfaOffset (streamTransStep stepFn mid.length) (stepFn s true).1.val := by
              simp [dfaExits, (stepFn s true).1.isLt]
            rw [hex_t] at hexs
            exact ⟨1 + ts, by omega,
              by simpa only [r, tdt, List.reverse_append, List.reverse_singleton, List.map_cons,
                List.map_nil, List.cons_append, List.singleton_append, List.append_assoc] using! execComp sb hexs⟩
        obtain ⟨t_s, hts_le, hex_s⟩ := hstep1
        have hcur_next : (curAcc ++ r.2).length ≤ acc.length + (u ++ [b]).length * mCap := by
          simp [Nat.add_mul]; omega
        obtain ⟨t_rem, M', ht_rem, hex_rem⟩ :=
          ih (u ++ [b]) r.1 (curAcc ++ r.2) (Mc - r.2.length) (by simp at huv ⊢; omega) hcur_next
        have hts_cap : t_s ≤ stepCap := by
          have hv : v.length < src.length := by simp at huv; omega
          have hmul : u.length * mCap ≤ src.length * mCap :=
            Nat.mul_le_mul_right mCap (by simp at huv; omega)
          dsimp only [stepCap]; omega
        refine ⟨t_s + t_rem, M', ?_, ?_⟩
        · simp only [List.append_assoc, List.singleton_append] at ht_rem ⊢
          calc t_s + t_rem ≤ stepCap + (v.length * stepCap + ((u ++ b :: v).length + 3)) :=
                Nat.add_le_add hts_cap ht_rem
            _ = (b :: v).length * stepCap + ((u ++ b :: v).length + 3) := by
                simp [Nat.succ_mul]; omega
        · simp only [List.map_cons, List.cons_append, List.head?_cons, Option.getD_some, List.tail_cons,
            List.foldl_cons, streamFoldStep, r]
          simp only [List.append_assoc, List.singleton_append] at hex_rem ⊢
          exact execComp hex_s hex_rem
  obtain ⟨t_l, M', htl_le, hex_l⟩ := hloop src [] ⟨0, hK⟩ acc M (by simp) (by simp)
  dsimp only at hex_l
  simp only [List.nil_append] at htl_le
  simp only [dfaOffset, Nat.add_zero, List.reverse_nil, List.map_nil, List.nil_append,
    encodeFields_cons, List.cons_append, List.append_assoc] at hex_l
  simp only [encodeFields_cons, List.append_assoc, List.cons_append, right] at s_enter
  refine ⟨1 + t_l, M', ?_, ?_⟩
  · have : 1 + (src.length + 3) ≤ stepCap := by dsimp only [stepCap, mCap]; omega
    calc 1 + t_l ≤ src.length * stepCap + (1 + (src.length + 3)) := by omega
      _ ≤ src.length * stepCap + stepCap := by omega
      _ = (src.length + 1) * stepCap := by rw [Nat.succ_mul]
  · simp only [encodeFields_cons, List.cons_append, List.append_assoc]
    exact execComp s_enter hex_l

/-- 9-state streaming transducer for `restrictWord b`:
state `0` = first symbol of input, state `1` = `restrictHeader`, states `2..8` = `2 + ph` (`restrictStep b ph`). -/
def restrictDfaStep (b : Bool) (s : Fin 9) (bit : Bool) : Fin 9 × Word :=
  match s.val with
  | 0 => if bit then (⟨1, by decide⟩, []) else (⟨2, by decide⟩, [false])
  | 1 => if bit then (⟨1, by decide⟩, [true]) else (⟨2, by decide⟩, [false])
  | ph + 2 =>
      let r := restrictStep b ph bit
      (⟨min (r.1 + 2) 8, by omega⟩, r.2)

private theorem restrictStep_fst_le (b : Bool) (ph : Nat) (bit : Bool) :
    (restrictStep b ph bit).1 ≤ 6 := by
  unfold restrictStep
  rcases ph with _ | _ | _ | _ | _ | _ | _ <;> cases bit <;> try cases b <;> simp

private theorem foldl_restrictDfaStep_body (b : Bool) :
    ∀ (body : Word) (ph : Nat) (hph : ph ≤ 6) (acc : Word),
      (body.foldl (streamFoldStep (restrictDfaStep b)) (⟨ph + 2, by omega⟩, acc)).2 =
        acc ++ (body.foldl (restrictFoldStep b) (ph, [])).2 := by
  intro body
  induction body with
  | nil => intro ph _ acc; simp
  | cons bit rest ih =>
      intro ph hph acc
      let r := restrictStep b ph bit
      have hr1 : r.1 ≤ 6 := restrictStep_fst_le b ph bit
      have hmin : min (r.1 + 2) 8 = r.1 + 2 := by omega
      have hst : streamFoldStep (restrictDfaStep b) (⟨ph + 2, by omega⟩, acc) bit =
          (⟨r.1 + 2, by omega⟩, acc ++ r.2) :=
        Prod.ext (Fin.ext (by simp [streamFoldStep, restrictDfaStep, r, hmin]))
          (by simp [streamFoldStep, restrictDfaStep, r])
      have hbody_eq : ∀ (w₀ : Word) (p₀ : Nat) (bs : Word),
          (bs.foldl (restrictFoldStep b) (p₀, w₀)).2 = w₀ ++ (bs.foldl (restrictFoldStep b) (p₀, [])).2 := by
        intro w₀ p₀ bs
        induction bs generalizing w₀ p₀ with
        | nil => simp
        | cons c cs ihc =>
            simp only [List.foldl_cons, restrictFoldStep, List.nil_append]
            rw [ihc (w₀ ++ (restrictStep b p₀ c).2), ihc (restrictStep b p₀ c).2, List.append_assoc]
      simp only [List.foldl_cons, hst, restrictFoldStep, List.nil_append]
      rw [ih r.1 hr1 (acc ++ r.2), hbody_eq r.2 r.1 rest, List.append_assoc]

/-- Equivalence between the 9-state transducer `restrictDfaStep b` and the pure
bit-level restriction `restrictWord b` on every word `q`. -/
theorem foldl_restrictDfaStep_eq (b : Bool) (q : Word) :
    (q.foldl (streamFoldStep (restrictDfaStep b)) (⟨0, by decide⟩, [])).2 = restrictWord b q := by
  rcases q with _ | ⟨c, rest⟩
  · rfl
  · cases c
    · change (rest.foldl (streamFoldStep (restrictDfaStep b)) (⟨0 + 2, by decide⟩, [false])).2 =
        false :: (restrictBody b rest).2
      rw [foldl_restrictDfaStep_body b rest 0 (by decide) [false]]; rfl
    · change (rest.foldl (streamFoldStep (restrictDfaStep b)) (⟨1, by decide⟩, [])).2 =
        restrictHeader b rest
      suffices ∀ (xs : Word) (acc : Word),
          (xs.foldl (streamFoldStep (restrictDfaStep b)) (⟨1, by decide⟩, acc)).2 =
            acc ++ restrictHeader b xs by simpa using this rest []
      intro xs
      induction xs with
      | nil => intro acc; simp [restrictHeader]
      | cons d ds ih =>
          intro acc
          cases d
          · change (ds.foldl (streamFoldStep (restrictDfaStep b)) (⟨0 + 2, by decide⟩, acc ++ [false])).2 =
              acc ++ (false :: (restrictBody b ds).2)
            rw [foldl_restrictDfaStep_body b ds 0 (by decide) (acc ++ [false])]
            simp [restrictBody, List.append_assoc]
          · change (ds.foldl (streamFoldStep (restrictDfaStep b)) (⟨1, by decide⟩, acc ++ [true])).2 =
              acc ++ (true :: restrictHeader b ds)
            rw [ih (acc ++ [true])]; simp [List.append_assoc]

/-- Replace rightmost field `q` (`encodeFields [q] ++ blanks M`) with `encodeFields [restrictWord b q] ++ blanks M'`. -/
def restrictQueryBlock (b : Bool) : Block 1 :=
  (acrossFields1 1 pushEmptyField).seq
    ((((streamTransduceWord (restrictDfaStep b) 0).retarget (fun _ => 0)).seq dropFirstField))

/-- `restrictQueryBlock b` has strictly positive length. -/
theorem restrictQueryBlock_len_pos (b : Bool) : 0 < (restrictQueryBlock b).len := by len_pos

/-- Execution bound for `restrictQueryBlock b`: replaces the rightmost field `q` with
`restrictWord b q` within `80 * (q.length + 5) ^ 2` steps. -/
theorem restrictQueryBlock_exec {p : Program} (b : Bool) {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (restrictQueryBlock b) p base exits) (q : Word) (L : List Symbol) (M : Nat) :
    ∃ t M', t ≤ 80 * (q.length + 5) ^ 2 ∧
      Executes (step p) (base, L, none, encodeFields [q] ++ blanks M)
        t (exits 0, L, none, encodeFields [restrictWord b q] ++ blanks M') := by
  unfold restrictQueryBlock at h
  have i1 := sl h
  have i2 := sl h.seq_right
  have i3 := h.seq_right.seq_right
  obtain ⟨t1, M1, ht1, e1⟩ := pushField_k [q] rfl i1 L M
  have hmB : ∀ (s : Fin 9) (bit : Bool), (restrictDfaStep b s bit).2.length ≤ 4 := by
    intro s bit
    unfold restrictDfaStep
    rcases hs : s.val with _ | _ | ph
    · cases bit <;> simp
    · cases bit <;> simp
    · dsimp only
      unfold restrictStep
      rcases ph with _ | _ | _ | _ | _ | _ | _ <;> cases bit <;> try cases b <;> simp
  obtain ⟨t2, M2, ht2, e2⟩ :=
    streamTransduceWord_exec (by decide) (restrictDfaStep b) [] hmB i2.retarget q [] L M1
  rw [foldl_restrictDfaStep_eq] at e2
  obtain ⟨t3, M3, ht3, e3⟩ := dropFirstField_exec i3 q (restrictWord b q) L M2
  have hp1 : 0 < (acrossFields1 1 pushEmptyField).len := by simp
  have hp2 : 0 < ((streamTransduceWord (restrictDfaStep b) 0).retarget (fun _ => (0 : Fin 1))).len := by
    simp only [Block.retarget_len, streamTransduceWord, Block.seq_len, Block.atom_len]; omega
  have hp3 : 0 < dropFirstField.len := by simp [dropFirstField, shiftAcrossBlank]
  dsimp only [List.length_cons, List.length_nil] at e1 e2
  rw [entry_of_pos hp1, exits1_app, entry_seq, entry_of_pos hp2] at e1
  rw [exits1_app, entry_of_pos hp3] at e2
  have hrl : (restrictWord b q).length ≤ q.length + 2 := restrictWord_length_le b q
  simp only [fieldsCost, List.length_nil] at ht1 ht2
  have ht2m := mul_le_c_sq (a := q.length + 1)
    (b := 2 * q.length + 2 * 0 + 2 * (0 + q.length * (4 + 1)) + 3 * (4 + 1) + 16)
    (c := 20) (S := q.length + 5) (by omega) (by omega)
  have ht3m := mul_le_ab_sq (a := q.length + 2) (b := 8 * q.length + 6 * (restrictWord b q).length + 24)
    (c := 2) (d := 20) (S := q.length + 5) (by omega) (by omega)
  refine ⟨t1 + (t2 + t3), M3, by have := mul_le_sq (show 5 ≤ q.length + 5 by omega); omega, ?_⟩
  simpa only [List.cons_append, List.nil_append] using execComp e1 (execComp e2 e3)

attribute [irreducible] restrictQueryBlock

/-! ### RPN Stack Evaluator & `verifyFormulaBlock` -/

/-- For every `k < a_word.length`, bit `k` of `BinaryCounter.value a_word` equals
`a_word[k]`. -/
theorem value_testBit_eq_getElem (a_word : Word) :
    ∀ k (hk : k < a_word.length), (PNP.BinaryCounter.value a_word).testBit k = a_word[k]
  | 0, hk => by
      rcases a_word with _ | ⟨b, bs⟩
      · simp at hk
      · rw [Nat.testBit_zero]; cases b <;> simp [PNP.BinaryCounter.value, Nat.add_mod]
  | k + 1, hk => by
      rcases a_word with _ | ⟨b, bs⟩
      · simp at hk
      · rw [Nat.testBit_succ]
        have hdiv : ((if b then 1 else 0) + 2 * PNP.BinaryCounter.value bs) / 2 =
            PNP.BinaryCounter.value bs := by
          cases b
          · change (0 + 2 * PNP.BinaryCounter.value bs) / 2 = _; omega
          · change (1 + 2 * PNP.BinaryCounter.value bs) / 2 = _; omega
        simp only [PNP.BinaryCounter.value, hdiv]
        exact value_testBit_eq_getElem bs k (by simp at hk; omega)

/-- Encodes a Polish-body token under assignment bitmask `a` as a 2-bit RPN operation:
`0 ↦ (false, false)` (push `false`), `1 ↦ (false, true)` (negate), `2 ↦ (true, true)` (and),
`k + 3 ↦ (a.testBit k, false)` (push variable `k`'s bit). -/
def tokToOp (a : Nat) : Nat → Bool × Bool
  | 0 => (false, false)
  | 1 => (false, true)
  | 2 => (true, true)
  | k + 3 => (a.testBit k, false)

/-- Single-step evaluator for a 2-bit RPN operation on `(ok, stack)`, transitioning to
`(false, [])` on stack underflow or prior error. -/
def evalRpnOp (st : Bool × List Bool) (op : Bool × Bool) : Bool × List Bool :=
  if !st.1 then (false, [])
  else match op with
  | (b, false) => (true, b :: st.2)
  | (false, true) =>
      match st.2 with
      | b :: tl => (true, (!b) :: tl)
      | [] => (false, [])
  | (true, true) =>
      match st.2 with
      | b₁ :: b₂ :: tl => (true, (b₁ && b₂) :: tl)
      | _ => (false, [])

/-- Evaluating `tokToOp a tok` via `evalRpnOp` agrees with `rpnStep a st tok`. -/
theorem evalRpnOp_tokToOp (a : Nat) (st : Bool × List Bool) (tok : Nat) :
    evalRpnOp st (tokToOp a tok) = rpnStep a st tok := by
  rcases st with ⟨_ | _, stk⟩
  · rfl
  · match tok with
    | 0 => rfl
    | 1 => cases stk <;> rfl
    | 2 => rcases stk with _ | ⟨_, _ | _⟩ <;> rfl
    | k + 3 => cases a.testBit k <;> rfl

/-- Folding `evalRpnOp` over `rev.map (tokToOp a)` agrees with folding `rpnStep a`
over `rev`. -/
theorem foldl_evalRpnOp_map (a : Nat) (rev : List Nat) (st : Bool × List Bool) :
    (rev.map (tokToOp a)).foldl evalRpnOp st = rev.foldl (rpnStep a) st := by
  induction rev generalizing st with
  | nil => rfl
  | cons tok rev ih => simp only [List.map_cons, List.foldl_cons, evalRpnOp_tokToOp, ih]

/-- The error state `(false, [])` is absorbing under `evalRpnOp`. -/
theorem evalRpnOp_false_absorbing (ops : List (Bool × Bool)) :
    ops.foldl evalRpnOp (false, []) = (false, []) := by
  induction ops with
  | nil => rfl
  | cons op ops ih => simpa [evalRpnOp] using ih

/-- Shifts a field `z` left by two cells across `none :: none` by applying
`shiftAcrossBlank` twice. -/
def shiftAcrossTwoBlanks : Block 1 :=
  (Block.atom 2).seq (shiftAcrossBlank.seq ((Block.atom 1).seq shiftAcrossBlank))

/-- `shiftAcrossTwoBlanks` has strictly positive length. -/
theorem shiftAcrossTwoBlanks_len_pos : 0 < shiftAcrossTwoBlanks.len := by len_pos

/-- `shiftAcrossTwoBlanks` shifts `z` left across `none :: none` in exactly
`12 * z.length + 14` steps. -/
theorem shiftAcrossTwoBlanks_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed shiftAcrossTwoBlanks p base exits) (z : Word) (L : List Symbol) (M : Nat) :
    Executes (step p) (base, L, none, none :: none :: (z.map some ++ none :: blanks M))
      (12 * z.length + 14)
      (exits 0, L, none, encodeFields [z] ++ blanks (M + 2)) := by
  unfold shiftAcrossTwoBlanks at h
  have i1 := sl h
  have i2 := sl h.seq_right
  have i3 := sl h.seq_right.seq_right
  have i4 := h.seq_right.seq_right.seq_right
  set r0 := none :: none :: (z.map some ++ none :: blanks M)
  have s1 := Block.atom_exec i1 (t := (L, none, r0)) (t' := right (L, none, r0)) rfl
  rw [exits1_app, entry_seq, entry_of_pos (by len_pos)] at s1
  dsimp only [right, r0, List.head?_cons, Option.getD_some, List.tail_cons] at s1
  have s2 := shiftAcrossBlank_exec i2 z (none :: L) (blanks M)
  rw [exits1_app, entry_seq, entry_of_pos (by len_pos)] at s2
  have hb1 : none :: blanks M = blanks (M + 1) := rfl
  rw [hb1] at s2
  set r2 := z.map some ++ none :: blanks (M + 1)
  have s3 := Block.atom_exec i3 (t := (none :: L, none, r2))
    (t' := left (none :: L, none, r2)) rfl
  rw [exits1_app, entry_of_pos (by len_pos)] at s3
  dsimp only [left, List.head?_cons, Option.getD_some, List.tail_cons] at s3
  have s4 := shiftAcrossBlank_exec i4 z L (blanks (M + 1))
  have hb2 : none :: blanks (M + 1) = blanks (M + 2) := rfl
  rw [hb2] at s4
  have hc : 1 + ((6 * z.length + 6) + (1 + (6 * z.length + 6))) = 12 * z.length + 14 := by omega
  rw [← hc]
  simpa only [r0, r2, encodeFields_cons, encodeFields_nil, List.append_nil, List.nil_append,
    List.cons_append, List.append_assoc, Nat.add_assoc] using
    execComp s1 (execComp s2 (execComp s3 s4))

attribute [irreducible] shiftAcrossTwoBlanks

/-- Exit table `Fin 4 → Nat` routing exits `0..3` to `e0..e3`. -/
def exits4 (e0 e1 e2 e3 : Nat) : Fin 4 → Nat
  | ⟨0, _⟩ => e0
  | ⟨1, _⟩ => e1
  | ⟨2, _⟩ => e2
  | ⟨_ + 3, _⟩ => e3

/-- `exits4 e0 e1 e2 e3 0 = e0`. -/
@[simp] theorem exits4_zero (e0 e1 e2 e3 : Nat) : exits4 e0 e1 e2 e3 0 = e0 := rfl
/-- `exits4 e0 e1 e2 e3 1 = e1`. -/
@[simp] theorem exits4_one (e0 e1 e2 e3 : Nat) : exits4 e0 e1 e2 e3 1 = e1 := rfl
/-- `exits4 e0 e1 e2 e3 2 = e2`. -/
@[simp] theorem exits4_two (e0 e1 e2 e3 : Nat) : exits4 e0 e1 e2 e3 2 = e2 := rfl
/-- `exits4 e0 e1 e2 e3 3 = e3`. -/
@[simp] theorem exits4_three (e0 e1 e2 e3 : Nat) : exits4 e0 e1 e2 e3 ⟨3, by decide⟩ = e3 := rfl

/-- Loop combinator turning a 4-exit block `body` into a 3-exit block by wiring exit
`3` back to `base`. -/
def loop3 (body : Block 4) : Block 3 :=
  ⟨body.len, fun base exits => body.rows base (exits4 (exits 0) (exits 1) (exits 2) base),
    fun _ _ => body.rows_length _ _⟩
private theorem loop3_len_pos {body : Block 4} (h : 0 < body.len) : 0 < (loop3 body).len := h

/-- Extracts an `Installed` witness for `body` with exit `3` looped to `base` from
`Installed (loop3 body) p base exits`. -/
theorem loop3_body {body : Block 4} {p : Program} {base : Nat} {exits : Fin 3 → Nat}
    (hpos : 0 < body.len) (h : Installed (loop3 body) p base exits) :
    Installed body p base (exits4 (exits 0) (exits 1) (exits 2) base) :=
  ⟨fun
    | ⟨0, _⟩ => h.1 0
    | ⟨1, _⟩ => h.1 1
    | ⟨2, _⟩ => h.1 2
    | ⟨_ + 3, _⟩ => by simp only [exits4]; have := h.2.1; simp [loop3] at this; omega,
    h.2.1, h.2.2⟩

private def rpnCheckFinal (ans : Bool) : Block 3 :=
  (Block.atom 1).seq
    (seq3 (Block.branch3 (0, 3) (1, 2) (2, 2))
      ((Block.atom 3).retarget (fun _ => if ans then 2 else 1))
      (wipeFieldLeft.retarget (fun _ => 0))
      (wipeFieldLeft.retarget (fun _ => 0)))

private def rpnFinishStack : Block 3 :=
  skipFieldRight.seq
    ((Block.atom 1).seq
      (seq3 (Block.branch3 (0, 3) (1, 3) (2, 3))
        (Block.nop.retarget (fun _ => 0))
        (rpnCheckFinal false)
        (rpnCheckFinal true)))

private theorem rpnFinishStack_exec {p : Program} {base : Nat} {exits : Fin 3 → Nat}
    (h : Installed rpnFinishStack p base exits) (stk : List Bool) (L : List Symbol) (M : Nat) :
    let outOpt : Option Bool := match stk with | [b] => some b | _ => none
    ∃ t M', t ≤ 3 * stk.length + 10 ∧
      Executes (step p) (base, L, none, encodeFields [stk.reverse] ++ blanks M)
        t (exits (optBoolExit outOpt), L, none, blanks M') := by
  dsimp only
  unfold rpnFinishStack at h
  have iSk := sl h
  have iL1 := sl h.seq_right
  obtain ⟨iBr, _, iCF, iCT⟩ := s3p h.seq_right.seq_right
  have s1 := skipFieldRight_exec iSk stk.reverse L (blanks M)
  rw [List.reverse_reverse, List.length_reverse, exits1_app, entry_seq, entry_of_pos (by len_pos)] at s1
  have s2 := Block.atom_exec iL1 (t := (stk.map some ++ none :: L, none, blanks M))
    (t' := left (stk.map some ++ none :: L, none, blanks M)) rfl
  rw [exits1_app, entry_of_pos (by len_pos)] at s2
  rcases stk with _ | ⟨b, tl⟩
  · dsimp only [List.map_nil, List.nil_append, left, List.head?_cons, Option.getD_some, List.tail_cons] at s2
    have s3 := Block.branch3_exec iBr (t := (L, none, blanks (M + 1)))
      (t' := (L, none, blanks (M + 1))) rfl
    have hent0 : entry (Block.nop.retarget (fun _ => (0 : Fin 3)))
        (base + skipFieldRight.len + (Block.atom 1).len +
          (Block.branch3 ((0 : Fin 3), 3) (1, 3) (2, 3)).len)
        exits = exits 0 := by simp [entry, Block.retarget]
    dsimp only [exits3_zero] at s3
    rw [hent0] at s3
    exact ⟨2 + (1 + 1), M + 1, by simp,
      by simpa only [encodeFields_cons, encodeFields_nil, List.reverse_nil, List.map_nil,
        List.length_nil, Nat.zero_add, List.nil_append, List.append_nil, List.singleton_append,
        optBoolExit, Nat.add_assoc] using execComp s1 (execComp s2 s3)⟩
  · have hcheck : ∀ (ans : Bool) {bC : Nat},
        Installed (rpnCheckFinal ans) p bC exits →
        ∃ tc M', tc ≤ 2 * tl.length + 4 ∧
          Executes (step p) (bC, tl.map some ++ none :: L, none, blanks (M + 1))
            tc (exits (optBoolExit (match ans :: tl with | [x] => some x | _ => none)),
              L, none, blanks M') := by
      intro ans bC hC
      unfold rpnCheckFinal at hC
      have ic1 := sl hC
      obtain ⟨icBr, icA, icWF, icWT⟩ := s3p hC.seq_right
      have sc1 := Block.atom_exec ic1 (t := (tl.map some ++ none :: L, none, blanks (M + 1)))
        (t' := left (tl.map some ++ none :: L, none, blanks (M + 1))) rfl
      rw [exits1_app, entry_of_pos (by len_pos)] at sc1
      rcases tl with _ | ⟨c, tl'⟩
      · dsimp only [List.map_nil, List.nil_append, left, List.head?_cons, Option.getD_some, List.tail_cons] at sc1
        have sc2 := Block.branch3_exec icBr (t := (L, none, blanks (M + 2)))
          (t' := (L, none, blanks (M + 2))) rfl
        dsimp only [exits3_zero] at sc2
        rw [entry_of_pos (by len_pos)] at sc2
        have sc3 := Block.atom_exec icA.retarget (t := (L, none, blanks (M + 2)))
          (t' := (L, none, blanks (M + 2))) rfl
        have hopt : (if ans then (2 : Fin 3) else 1) = optBoolExit (some ans) := by
          cases ans <;> rfl
        rw [hopt] at sc3
        exact ⟨1 + (1 + 1), M + 2, by simp, execComp sc1 (execComp sc2 sc3)⟩
      · dsimp only [List.map_cons, List.cons_append, left, List.head?_cons, Option.getD_some, List.tail_cons] at sc1
        cases c
        · have sc2 := Block.branch3_exec icBr (t := (tl'.map some ++ none :: L, some false, blanks (M + 2)))
            (t' := right (tl'.map some ++ none :: L, some false, blanks (M + 2))) rfl
          dsimp only [exits3_one, right_blanks] at sc2
          rw [entry_of_pos (by len_pos)] at sc2
          have sc3 := wipeFieldLeft_exec icWF.retarget (false :: tl').reverse L (M + 1)
          simp only [List.reverse_reverse, List.length_reverse, List.map_cons, List.cons_append] at sc3
          exact ⟨1 + (1 + (2 * (false :: tl').length + 2)), _, by simp; omega,
            by simpa only [optBoolExit, Nat.add_assoc] using execComp sc1 (execComp sc2 sc3)⟩
        · have sc2 := Block.branch3_exec icBr (t := (tl'.map some ++ none :: L, some true, blanks (M + 2)))
            (t' := right (tl'.map some ++ none :: L, some true, blanks (M + 2))) rfl
          dsimp only [exits3_two, right_blanks] at sc2
          rw [entry_of_pos (by len_pos)] at sc2
          have sc3 := wipeFieldLeft_exec icWT.retarget (true :: tl').reverse L (M + 1)
          simp only [List.reverse_reverse, List.length_reverse, List.map_cons, List.cons_append] at sc3
          exact ⟨1 + (1 + (2 * (true :: tl').length + 2)), _, by simp; omega,
            by simpa only [optBoolExit, Nat.add_assoc] using execComp sc1 (execComp sc2 sc3)⟩
    dsimp only [List.map_cons, List.cons_append, left, List.head?_cons, Option.getD_some, List.tail_cons] at s2
    cases b
    · have s3 := Block.branch3_exec iBr (t := (tl.map some ++ none :: L, some false, blanks (M + 1)))
        (t' := (tl.map some ++ none :: L, none, blanks (M + 1))) rfl
      dsimp only [exits3_one] at s3
      rw [entry_of_pos (by len_pos)] at s3
      obtain ⟨tc, M', htc, sc⟩ := hcheck false iCF
      refine ⟨((false :: tl).length + 2) + (1 + (1 + tc)), M', by simp; omega, ?_⟩
      simpa only [encodeFields_cons, encodeFields_nil, List.append_nil, List.nil_append,
        List.cons_append, List.append_assoc, Nat.add_assoc] using execComp s1 (execComp s2 (execComp s3 sc))
    · have s3 := Block.branch3_exec iBr (t := (tl.map some ++ none :: L, some true, blanks (M + 1)))
        (t' := (tl.map some ++ none :: L, none, blanks (M + 1))) rfl
      dsimp only [exits3_two] at s3
      rw [entry_of_pos (by len_pos)] at s3
      obtain ⟨tc, M', htc, sc⟩ := hcheck true iCT
      refine ⟨((true :: tl).length + 2) + (1 + (1 + tc)), M', by simp; omega, ?_⟩
      simpa only [encodeFields_cons, encodeFields_nil, List.append_nil, List.nil_append,
        List.cons_append, List.append_assoc, Nat.add_assoc] using execComp s1 (execComp s2 (execComp s3 sc))

private theorem rpnFinishStack_len_pos : 0 < rpnFinishStack.len := by len_pos

attribute [irreducible] rpnFinishStack

private def rpnWriteFinish (b : Bool) : Block 4 :=
  ((Block.atom (if b then 5 else 4)).seq
    ((Block.atom 2).seq (skipFieldLeft.seq skipFieldLeft))).retarget (fun _ => ⟨3, by decide⟩)

private def rpnNegOp : Block 4 :=
  skipFieldRight.seq
    ((Block.atom 1).seq
      (seq3 (Block.branch3 (0, 3) (1, 3) (2, 3))
        (wipeFieldLeft.retarget (fun _ => 0))
        (rpnWriteFinish true)
        (rpnWriteFinish false)))

private def rpnConjSecond (b₁ : Bool) : Block 4 :=
  (Block.atom 1).seq
    (seq3 (Block.branch3 (0, 3) (1, 3) (2, 3))
      (wipeFieldLeft.retarget (fun _ => 0))
      (rpnWriteFinish false)
      (rpnWriteFinish b₁))

private def rpnConjOp : Block 4 :=
  skipFieldRight.seq
    ((Block.atom 1).seq
      (seq3 (Block.branch3 (0, 3) (1, 3) (2, 3))
        (wipeFieldLeft.retarget (fun _ => 0))
        (rpnConjSecond false)
        (rpnConjSecond true)))

private theorem rpnWriteFinish_exec {p : Program} (b : Bool) {base : Nat} {exits : Fin 4 → Nat}
    (h : Installed (rpnWriteFinish b) p base exits) (w' : Word) (tl : List Bool)
    (L : List Symbol) (K : Nat) :
    Executes (step p)
      (base, tl.map some ++ none :: (w'.reverse.map some ++ none :: L), none, blanks (K + 1))
      (tl.length + w'.length + 7)
      (exits ⟨3, by decide⟩, L, none, encodeFields [w', (b :: tl).reverse] ++ blanks K) := by
  unfold rpnWriteFinish at h
  have hr := h.retarget
  have i1 := sl hr
  have i2 := sl hr.seq_right
  have i3 := sl hr.seq_right.seq_right
  have i4 := hr.seq_right.seq_right.seq_right
  set Lw := w'.reverse.map some ++ none :: L
  have s1 := Block.atom_exec i1 (t := (tl.map some ++ none :: Lw, none, blanks (K + 1)))
    (t' := write (some b) (tl.map some ++ none :: Lw, none, blanks (K + 1)))
    (by cases b <;> simp [action])
  rw [exits1_app, entry_seq, entry_of_pos (by len_pos), write] at s1
  have s2 := Block.atom_exec i2 (t := (tl.map some ++ none :: Lw, some b, blanks (K + 1)))
    (t' := right (tl.map some ++ none :: Lw, some b, blanks (K + 1))) rfl
  rw [right_blanks, Nat.add_sub_cancel, exits1_app, entry_seq, entry_of_pos (by len_pos)] at s2
  have s3 := skipFieldLeft_exec i3 (b :: tl).reverse Lw (blanks K)
  rw [List.reverse_reverse, List.length_reverse, List.length_cons,
    exits1_app, entry_of_pos (B := skipFieldLeft) (by decide)] at s3
  simp only [List.map_cons, List.cons_append] at s3
  have s4 := skipFieldLeft_exec i4 w' L ((b :: tl).reverse.map some ++ none :: blanks K)
  have hc : 1 + (1 + ((tl.length + 1 + 2) + (w'.length + 2))) = tl.length + w'.length + 7 := by omega
  rw [← hc]
  simpa only [Lw, encodeFields_cons, encodeFields_nil, List.append_nil, List.nil_append,
    List.cons_append, List.append_assoc, Nat.add_assoc] using execComp s1 (execComp s2 (execComp s3 s4))

private theorem rpnNegOp_exec {p : Program} {base : Nat} {exits : Fin 4 → Nat}
    (h : Installed rpnNegOp p base exits) (w' : Word) (stk : List Bool)
    (L : List Symbol) (K : Nat) :
    match stk with
    | [] =>
        ∃ t M', t ≤ 2 * stk.length + 2 * w'.length + 10 ∧
          Executes (step p)
            (base, w'.reverse.map some ++ none :: L, none, encodeFields [stk.reverse] ++ blanks (K + 1))
            t (exits 0, L, none, blanks M')
    | b :: tl =>
        ∃ t ≤ 2 * stk.length + w'.length + 12,
          Executes (step p)
            (base, w'.reverse.map some ++ none :: L, none, encodeFields [stk.reverse] ++ blanks (K + 1))
            t (exits ⟨3, by decide⟩, L, none, encodeFields [w', ((!b) :: tl).reverse] ++ blanks (K + 1)) := by
  unfold rpnNegOp at h
  have iSk := sl h
  have iL := sl h.seq_right
  obtain ⟨iBr, iW0, iFT, iFF⟩ := s3p h.seq_right.seq_right
  set Lw := w'.reverse.map some ++ none :: L
  have s1 := skipFieldRight_exec iSk stk.reverse Lw (blanks (K + 1))
  rw [List.reverse_reverse, List.length_reverse, exits1_app, entry_seq, entry_of_pos (by len_pos)] at s1
  have s2 := Block.atom_exec iL (t := (stk.map some ++ none :: Lw, none, blanks (K + 1)))
    (t' := left (stk.map some ++ none :: Lw, none, blanks (K + 1))) rfl
  rw [exits1_app, entry_of_pos (by len_pos)] at s2
  rcases stk with _ | ⟨b, tl⟩
  · dsimp only [List.map_nil, List.nil_append, left, List.head?_cons, Option.getD_some, List.tail_cons] at s2
    have s3 := Block.branch3_exec iBr (t := (Lw, none, blanks (K + 2)))
      (t' := (Lw, none, blanks (K + 2))) rfl
    dsimp only [exits3_zero] at s3
    rw [entry_of_pos (by len_pos)] at s3
    have s4 := wipeFieldLeft_exec iW0.retarget w' L (K + 2)
    refine ⟨2 + (1 + (1 + (2 * w'.length + 2))), w'.length + 1 + (K + 2), by simp; omega, ?_⟩
    simpa only [Lw, encodeFields_cons, encodeFields_nil, List.reverse_nil, List.map_nil,
      List.length_nil, Nat.zero_add, List.nil_append, List.append_nil, List.singleton_append,
      Nat.add_assoc] using execComp s1 (execComp s2 (execComp s3 s4))
  · dsimp only [List.map_cons, List.cons_append, left, List.head?_cons, Option.getD_some, List.tail_cons] at s2
    cases b
    · have s3 := Block.branch3_exec iBr (t := (tl.map some ++ none :: Lw, some false, blanks (K + 2)))
        (t' := (tl.map some ++ none :: Lw, none, blanks (K + 2))) rfl
      dsimp only [exits3_one] at s3
      rw [entry_of_pos (by len_pos)] at s3
      have s4 := rpnWriteFinish_exec true iFT w' tl L (K + 1)
      refine ⟨((false :: tl).length + 2) + (1 + (1 + (tl.length + w'.length + 7))), by simp; omega, ?_⟩
      simpa only [Lw, encodeFields_cons, encodeFields_nil, List.append_nil, List.nil_append,
        List.cons_append, List.append_assoc, Bool.not_false, Nat.add_assoc] using
        execComp s1 (execComp s2 (execComp s3 s4))
    · have s3 := Block.branch3_exec iBr (t := (tl.map some ++ none :: Lw, some true, blanks (K + 2)))
        (t' := (tl.map some ++ none :: Lw, none, blanks (K + 2))) rfl
      dsimp only [exits3_two] at s3
      rw [entry_of_pos (by len_pos)] at s3
      have s4 := rpnWriteFinish_exec false iFF w' tl L (K + 1)
      refine ⟨((true :: tl).length + 2) + (1 + (1 + (tl.length + w'.length + 7))), by simp; omega, ?_⟩
      simpa only [Lw, encodeFields_cons, encodeFields_nil, List.append_nil, List.nil_append,
        List.cons_append, List.append_assoc, Bool.not_true, Nat.add_assoc] using
        execComp s1 (execComp s2 (execComp s3 s4))

private theorem rpnNegOp_len_pos : 0 < rpnNegOp.len := by len_pos

attribute [irreducible] rpnNegOp

private theorem rpnConjOp_exec {p : Program} {base : Nat} {exits : Fin 4 → Nat}
    (h : Installed rpnConjOp p base exits) (w' : Word) (stk : List Bool)
    (L : List Symbol) (K : Nat) :
    match stk with
    | b₁ :: b₂ :: tl =>
        ∃ t ≤ 2 * stk.length + w'.length + 14,
          Executes (step p)
            (base, w'.reverse.map some ++ none :: L, none, encodeFields [stk.reverse] ++ blanks (K + 1))
            t (exits ⟨3, by decide⟩, L, none, encodeFields [w', ((b₁ && b₂) :: tl).reverse] ++ blanks (K + 2))
    | _ =>
        ∃ t M', t ≤ 2 * stk.length + 2 * w'.length + 12 ∧
          Executes (step p)
            (base, w'.reverse.map some ++ none :: L, none, encodeFields [stk.reverse] ++ blanks (K + 1))
            t (exits 0, L, none, blanks M') := by
  unfold rpnConjOp at h
  have iSk := sl h
  have iL := sl h.seq_right
  obtain ⟨iBr, iW0, iCF, iCT⟩ := s3p h.seq_right.seq_right
  set Lw := w'.reverse.map some ++ none :: L
  have s1 := skipFieldRight_exec iSk stk.reverse Lw (blanks (K + 1))
  rw [List.reverse_reverse, List.length_reverse, exits1_app, entry_seq, entry_of_pos (by len_pos)] at s1
  have s2 := Block.atom_exec iL (t := (stk.map some ++ none :: Lw, none, blanks (K + 1)))
    (t' := left (stk.map some ++ none :: Lw, none, blanks (K + 1))) rfl
  rw [exits1_app, entry_of_pos (by len_pos)] at s2
  have hsec : ∀ (b₁ : Bool) (rem : List Bool) {bS : Nat},
      Installed (rpnConjSecond b₁) p bS exits →
      match rem with
      | [] =>
          ∃ ts M', ts ≤ 2 * w'.length + 4 ∧
            Executes (step p) (bS, rem.map some ++ none :: Lw, none, blanks (K + 2))
              ts (exits 0, L, none, blanks M')
      | b₂ :: tl =>
          ∃ ts ≤ tl.length + w'.length + 9,
            Executes (step p) (bS, rem.map some ++ none :: Lw, none, blanks (K + 2))
              ts (exits ⟨3, by decide⟩, L, none,
                encodeFields [w', ((b₁ && b₂) :: tl).reverse] ++ blanks (K + 2)) := by
    intro b₁ rem bS hS
    unfold rpnConjSecond at hS
    have jL := sl hS
    obtain ⟨jBr, jW0, jWF, jWT⟩ := s3p hS.seq_right
    have e1 := Block.atom_exec jL (t := (rem.map some ++ none :: Lw, none, blanks (K + 2)))
      (t' := left (rem.map some ++ none :: Lw, none, blanks (K + 2))) rfl
    rw [exits1_app, entry_of_pos (by len_pos)] at e1
    rcases rem with _ | ⟨b₂, tl⟩
    · dsimp only [List.map_nil, List.nil_append, left, List.head?_cons, Option.getD_some, List.tail_cons] at e1
      have e2 := Block.branch3_exec jBr (t := (Lw, none, blanks (K + 3)))
        (t' := (Lw, none, blanks (K + 3))) rfl
      dsimp only [exits3_zero] at e2; rw [entry_of_pos (by len_pos)] at e2
      have e3 := wipeFieldLeft_exec jW0.retarget w' L (K + 3)
      exact ⟨1 + (1 + (2 * w'.length + 2)), _, by omega,
        by simpa only [Lw, Nat.add_assoc] using execComp e1 (execComp e2 e3)⟩
    · dsimp only [List.map_cons, List.cons_append, left, List.head?_cons, Option.getD_some, List.tail_cons] at e1
      cases b₂
      · have e2 := Block.branch3_exec jBr (t := (tl.map some ++ none :: Lw, some false, blanks (K + 3)))
          (t' := (tl.map some ++ none :: Lw, none, blanks (K + 3))) rfl
        dsimp only [exits3_one] at e2; rw [entry_of_pos (by len_pos)] at e2
        have e3 := rpnWriteFinish_exec false jWF w' tl L (K + 2)
        exact ⟨1 + (1 + (tl.length + w'.length + 7)), by omega,
          by simpa only [Bool.and_false, Nat.add_assoc] using execComp e1 (execComp e2 e3)⟩
      · have e2 := Block.branch3_exec jBr (t := (tl.map some ++ none :: Lw, some true, blanks (K + 3)))
          (t' := (tl.map some ++ none :: Lw, none, blanks (K + 3))) rfl
        dsimp only [exits3_two] at e2; rw [entry_of_pos (by len_pos)] at e2
        have e3 := rpnWriteFinish_exec b₁ jWT w' tl L (K + 2)
        exact ⟨1 + (1 + (tl.length + w'.length + 7)), by omega,
          by simpa only [Bool.and_true, Nat.add_assoc] using execComp e1 (execComp e2 e3)⟩
  rcases stk with _ | ⟨b₁, rem⟩
  · dsimp only [List.map_nil, List.nil_append, left, List.head?_cons, Option.getD_some, List.tail_cons] at s2
    have s3 := Block.branch3_exec iBr (t := (Lw, none, blanks (K + 2)))
      (t' := (Lw, none, blanks (K + 2))) rfl
    dsimp only [exits3_zero] at s3; rw [entry_of_pos (by len_pos)] at s3
    have s4 := wipeFieldLeft_exec iW0.retarget w' L (K + 2)
    exact ⟨2 + (1 + (1 + (2 * w'.length + 2))), w'.length + 1 + (K + 2), by simp; omega,
      by simpa only [Lw, encodeFields_cons, encodeFields_nil, List.reverse_nil, List.map_nil,
        List.length_nil, Nat.zero_add, List.nil_append, List.append_nil, List.singleton_append,
        Nat.add_assoc] using execComp s1 (execComp s2 (execComp s3 s4))⟩
  · dsimp only [List.map_cons, List.cons_append, left, List.head?_cons, Option.getD_some, List.tail_cons] at s2
    cases b₁
    · have s3 := Block.branch3_exec iBr (t := (rem.map some ++ none :: Lw, some false, blanks (K + 2)))
        (t' := (rem.map some ++ none :: Lw, none, blanks (K + 2))) rfl
      dsimp only [exits3_one] at s3; rw [entry_of_pos (by len_pos)] at s3
      have hs_rem := hsec false rem iCF
      rcases rem with _ | ⟨b₂, tl⟩
      · obtain ⟨ts, M', hts, sc⟩ := hs_rem
        exact ⟨((false :: []).length + 2) + (1 + (1 + ts)), M', by simp; omega,
          by simpa only [encodeFields_cons, encodeFields_nil, List.append_nil, List.nil_append,
            List.cons_append, List.append_assoc, Nat.add_assoc] using execComp s1 (execComp s2 (execComp s3 sc))⟩
      · obtain ⟨ts, hts, sc⟩ := hs_rem
        exact ⟨((false :: b₂ :: tl).length + 2) + (1 + (1 + ts)), by simp; omega,
          by simpa only [encodeFields_cons, encodeFields_nil, List.append_nil, List.nil_append,
            List.cons_append, List.append_assoc, Nat.add_assoc] using execComp s1 (execComp s2 (execComp s3 sc))⟩
    · have s3 := Block.branch3_exec iBr (t := (rem.map some ++ none :: Lw, some true, blanks (K + 2)))
        (t' := (rem.map some ++ none :: Lw, none, blanks (K + 2))) rfl
      dsimp only [exits3_two] at s3; rw [entry_of_pos (by len_pos)] at s3
      have hs_rem := hsec true rem iCT
      rcases rem with _ | ⟨b₂, tl⟩
      · obtain ⟨ts, M', hts, sc⟩ := hs_rem
        exact ⟨((true :: []).length + 2) + (1 + (1 + ts)), M', by simp; omega,
          by simpa only [encodeFields_cons, encodeFields_nil, List.append_nil, List.nil_append,
            List.cons_append, List.append_assoc, Nat.add_assoc] using execComp s1 (execComp s2 (execComp s3 sc))⟩
      · obtain ⟨ts, hts, sc⟩ := hs_rem
        exact ⟨((true :: b₂ :: tl).length + 2) + (1 + (1 + ts)), by simp; omega,
          by simpa only [encodeFields_cons, encodeFields_nil, List.append_nil, List.nil_append,
            List.cons_append, List.append_assoc, Nat.add_assoc] using execComp s1 (execComp s2 (execComp s3 sc))⟩

private theorem rpnConjOp_len_pos : 0 < rpnConjOp.len := by len_pos

attribute [irreducible] rpnConjOp

private def rpnEvalBody : Block 4 :=
  skipFieldRight.seq
    ((Block.atom 1).seq
      (seq3 (Block.branch3 (0, 3) (1, 3) (2, 3))
        (Block.nop.retarget (fun _ => 0))
        ((Block.atom 1).seq
          (seq3 (Block.branch3 (0, 3) (1, 3) (2, 3))
            (Block.nop.retarget (fun _ => 0))
            ((shiftAcrossTwoBlanks.seq (skipFieldLeft.seq (acrossFields1 1 (appendConst [false])))).retarget
              (fun _ => ⟨3, by decide⟩))
            ((shiftAcrossTwoBlanks.seq (skipFieldLeft.seq (acrossFields1 1 (appendConst [true])))).retarget
              (fun _ => ⟨3, by decide⟩))))
        ((Block.atom 1).seq
          (seq3 (Block.branch3 (0, 3) (1, 3) (2, 3))
            ((shiftAcrossTwoBlanks.seq rpnFinishStack).retarget
              (fun i => ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self 3)⟩))
            (shiftAcrossTwoBlanks.seq rpnNegOp)
            (shiftAcrossTwoBlanks.seq rpnConjOp)))))

/-- 3-exit RPN stack evaluator block: consumes a reversed 2-bit-pair operation tape
and evaluates it against the stack field, wiping both fields to `blanks` and exiting via
`optBoolExit` (`0` = malformed/underflow/non-singleton final stack, `1` = `false`, `2` = `true`). -/
def rpnEvalBlock : Block 3 := loop3 rpnEvalBody

/-- `rpnEvalBlock` has strictly positive length. -/
theorem rpnEvalBlock_len_pos : 0 < rpnEvalBlock.len := by len_pos

/-- Execution specification and quadratic step bound for `rpnEvalBlock`: evaluates
`rps.foldl evalRpnOp (true, stk₀)`, wipes the operation and stack fields to `blanks`, and exits
according to `optBoolExit` of the singleton-stack result. -/
theorem rpnEvalBlock_exec {p : Program} {base : Nat} {exits : Fin 3 → Nat}
    (h : Installed rpnEvalBlock p base exits) :
    ∀ (rps : List (Bool × Bool)) (stk₀ : List Bool) (L : List Symbol) (M : Nat),
      let r := rps.foldl evalRpnOp (true, stk₀)
      let outOpt : Option Bool := if r.1 then (match r.2 with | [b] => some b | _ => none) else none
      ∃ t M', t ≤ (rps.length + 1) * (40 * (rps.length + stk₀.length + 2)) ∧
        Executes (step p)
          (base, L, none, encodeFields [true :: flatPairs rps.reverse, stk₀.reverse] ++ blanks M)
          t (exits (optBoolExit outOpt), L, none, blanks M') := by
  have hbody := loop3_body (by len_pos) h
  unfold rpnEvalBody at hbody
  have iSk := sl hbody
  have iL1 := sl hbody.seq_right
  obtain ⟨iBrOut, _, iC2F, iC2T⟩ := s3p hbody.seq_right.seq_right
  have iF_L := sl iC2F
  obtain ⟨iBrF, _, iPushF, iPushT⟩ := s3p iC2F.seq_right
  have iT_L := sl iC2T
  obtain ⟨iBrT, iFinBr, iNegBr, iConjBr⟩ := s3p iC2T.seq_right
  have hfp_len : ∀ xs : List (Bool × Bool), (flatPairs xs).length = 2 * xs.length := by
    intro xs; induction xs with
    | nil => rfl
    | cons _ xs ih => simp [flatPairs, ih]; omega
  intro rps
  induction rps with
  | nil =>
      intro stk₀ L M
      dsimp only [List.foldl_nil, ↓reduceIte, List.reverse_nil, flatPairs_nil]
      set R_stk := stk₀.reverse.map some ++ none :: blanks M
      have s1 := skipFieldRight_exec iSk [true] L R_stk
      rw [exits1_app, entry_seq, entry_of_pos (by len_pos)] at s1
      dsimp only [List.reverse_singleton, List.map_singleton, List.singleton_append, List.length_singleton] at s1
      have s2 := Block.atom_exec iL1 (t := (some true :: none :: L, none, R_stk))
        (t' := left (some true :: none :: L, none, R_stk)) rfl
      rw [exits1_app, entry_of_pos (by len_pos)] at s2
      dsimp only [left, List.head?_cons, Option.getD_some, List.tail_cons] at s2
      have s3 := Block.branch3_exec iBrOut (t := (none :: L, some true, none :: R_stk))
        (t' := (none :: L, none, none :: R_stk)) rfl
      dsimp only [exits3_two] at s3
      rw [entry_of_pos (by len_pos)] at s3
      have s4 := Block.atom_exec iT_L (t := (none :: L, none, none :: R_stk))
        (t' := left (none :: L, none, none :: R_stk)) rfl
      rw [exits1_app, entry_of_pos (by len_pos)] at s4
      dsimp only [left, List.head?_cons, Option.getD_some, List.tail_cons] at s4
      have s5 := Block.branch3_exec iBrT (t := (L, none, none :: none :: R_stk))
        (t' := (L, none, none :: none :: R_stk)) rfl
      dsimp only [exits3_zero] at s5
      rw [entry_of_pos (by len_pos)] at s5
      have iSh := sl iFinBr.retarget
      have iFn := iFinBr.retarget.seq_right
      have s6 := shiftAcrossTwoBlanks_exec iSh stk₀.reverse L M
      rw [List.length_reverse, exits1_app, entry_of_pos rpnFinishStack_len_pos] at s6
      obtain ⟨t7, M', ht7, s7⟩ := rpnFinishStack_exec iFn stk₀ L (M + 2)
      have hex_map : ∀ j : Fin 3,
          exits4 (exits 0) (exits 1) (exits 2) base ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self 3)⟩ =
            exits j := by
        rintro ⟨_ | _ | _ | _, hlt⟩
        · rfl
        · rfl
        · rfl
        · omega
      rw [hex_map] at s7
      refine ⟨(1 + 2) + (1 + (1 + (1 + (1 + ((12 * stk₀.length + 14) + t7))))), M', by simp; omega, ?_⟩
      simpa only [R_stk, encodeFields_cons, encodeFields_nil, List.map_singleton, List.singleton_append,
        List.append_nil, List.nil_append, List.cons_append, List.append_assoc, ite_true, Nat.add_assoc] using
        execComp s1 (execComp s2 (execComp s3 (execComp s4 (execComp s5 (execComp s6 s7)))))
  | cons op rps ih =>
      intro stk₀ L M
      rcases op with ⟨c₁, c₂⟩
      set w' := true :: flatPairs rps.reverse
      have hw'_eq : true :: flatPairs ((c₁, c₂) :: rps).reverse = w' ++ [c₁, c₂] := by
        simp [w', List.reverse_cons, flatPairs_append, flatPairs, List.append_assoc]
      have hw'_len : w'.length = 2 * rps.length + 1 := by
        simp [w', hfp_len, List.length_reverse]
      set Lw := w'.reverse.map some ++ none :: L
      set R_stk := stk₀.reverse.map some ++ none :: blanks M
      have hrev_w : (w' ++ [c₁, c₂]).reverse.map some ++ none :: L = some c₂ :: some c₁ :: Lw := by
        simp [Lw, List.reverse_append, List.append_assoc]
      have s1 := skipFieldRight_exec iSk (w' ++ [c₁, c₂]) L R_stk
      rw [hrev_w, exits1_app, entry_seq, entry_of_pos (by len_pos)] at s1
      have s2 := Block.atom_exec iL1 (t := (some c₂ :: some c₁ :: Lw, none, R_stk))
        (t' := left (some c₂ :: some c₁ :: Lw, none, R_stk)) rfl
      rw [exits1_app, entry_of_pos (by len_pos)] at s2
      dsimp only [left, List.head?_cons, Option.getD_some, List.tail_cons] at s2
      set N := ((c₁, c₂) :: rps).length + stk₀.length + 2
      have hN_rps : rps.length + stk₀.length + 2 < N := by simp [N]
      cases c₂
      · -- Push `c₁`:
        have s3 := Block.branch3_exec iBrOut (t := (some c₁ :: Lw, some false, none :: R_stk))
          (t' := (some c₁ :: Lw, none, none :: R_stk)) rfl
        dsimp only [exits3_one] at s3; rw [entry_of_pos (by len_pos)] at s3
        have s4 := Block.atom_exec iF_L (t := (some c₁ :: Lw, none, none :: R_stk))
          (t' := left (some c₁ :: Lw, none, none :: R_stk)) rfl
        rw [exits1_app, entry_of_pos (by len_pos)] at s4
        dsimp only [left, List.head?_cons, Option.getD_some, List.tail_cons] at s4
        have hpush_branch : ∃ tp Mp, tp ≤ 4 * w'.length + 14 * stk₀.length + 30 ∧
            Executes (step p) (base + skipFieldRight.len + (Block.atom 1).len +
                (Block.branch3 ((0 : Fin 3), 3) (1, 3) (2, 3)).len +
                (Block.nop.retarget (fun _ => (0 : Fin 4))).len +
                (Block.atom 1).len,
              Lw, some c₁, none :: none :: R_stk)
              tp (base, L, none, encodeFields [w', (c₁ :: stk₀).reverse] ++ blanks Mp) := by
          have hpc : ∀ {bP : Nat},
              Installed (shiftAcrossTwoBlanks.seq (skipFieldLeft.seq (acrossFields1 1 (appendConst [c₁]))))
                p bP (fun _ => exits4 (exits 0) (exits 1) (exits 2) base ⟨3, by decide⟩) →
              Executes (step p) (base + skipFieldRight.len + (Block.atom 1).len +
                  (Block.branch3 ((0 : Fin 3), 3) (1, 3) (2, 3)).len +
                  (Block.nop.retarget (fun _ => (0 : Fin 4))).len + (Block.atom 1).len,
                Lw, some c₁, none :: none :: R_stk) 1 (bP, Lw, none, none :: none :: R_stk) →
              ∃ tp Mp, tp ≤ 4 * w'.length + 14 * stk₀.length + 30 ∧
                Executes (step p) (base + skipFieldRight.len + (Block.atom 1).len +
                    (Block.branch3 ((0 : Fin 3), 3) (1, 3) (2, 3)).len +
                    (Block.nop.retarget (fun _ => (0 : Fin 4))).len + (Block.atom 1).len,
                  Lw, some c₁, none :: none :: R_stk)
                  tp (base, L, none, encodeFields [w', (c₁ :: stk₀).reverse] ++ blanks Mp) := by
            intro bP iP s5
            have s6 := shiftAcrossTwoBlanks_exec (sl iP) stk₀.reverse Lw M
            rw [List.length_reverse, exits1_app, entry_seq, entry_of_pos (by len_pos)] at s6
            have s7 := skipFieldLeft_exec (sl iP.seq_right) w' L (encodeFields [stk₀.reverse] ++ blanks (M + 2))
            rw [exits1_app, entry_of_pos (by len_pos)] at s7
            obtain ⟨t8, Mp, ht8, s8⟩ := appendConst_k [w'] stk₀.reverse [c₁] rfl iP.seq_right.seq_right L (M + 2)
            dsimp only [List.length_singleton] at s8
            rw [entry_of_pos (by len_pos), exits4_three] at s8
            simp only [List.singleton_append, List.cons_append, encodeFields_cons, encodeFields_nil,
              List.nil_append, List.append_assoc, Nat.add_assoc] at s5 s6 s7 s8
            simp only [fieldsCost, List.length_reverse, List.length_singleton] at ht8
            refine ⟨1 + ((12 * stk₀.length + 14) + ((w'.length + 2) + t8)), Mp, by omega, ?_⟩
            simpa only [Lw, R_stk, List.reverse_cons, encodeFields_cons, encodeFields_nil,
              List.append_nil, List.nil_append, List.cons_append, List.append_assoc, Nat.add_assoc] using
              execComp s5 (execComp s6 (execComp s7 s8))
          have s5 := Block.branch3_exec iBrF (t := (Lw, some c₁, none :: none :: R_stk))
            (t' := (Lw, none, none :: none :: R_stk)) (by cases c₁ <;> rfl)
          cases c₁
          · dsimp only [exits3_one] at s5; rw [entry_of_pos (by len_pos)] at s5
            exact hpc iPushF.retarget s5
          · dsimp only [exits3_two] at s5; rw [entry_of_pos (by len_pos)] at s5
            exact hpc iPushT.retarget s5
        obtain ⟨tp, Mp, htp, sp⟩ := hpush_branch
        obtain ⟨t_rem, M', ht_rem, s_rem⟩ := ih (c₁ :: stk₀) L Mp
        have hN_eq : rps.length + (c₁ :: stk₀).length + 2 = N := by simp [N]; omega
        rw [hN_eq] at ht_rem
        have hstep_le : ((w' ++ [c₁, false]).length + 2) + (1 + (1 + (1 + tp))) ≤ 40 * N := by
          simp only [List.length_append, List.length_cons, List.length_nil, hw'_len, N]; omega
        refine ⟨(((w' ++ [c₁, false]).length + 2) + (1 + (1 + (1 + tp)))) + t_rem, M', ?_, ?_⟩
        · calc _ ≤ 40 * N + (rps.length + 1) * (40 * N) := Nat.add_le_add hstep_le ht_rem
            _ = (((c₁, false) :: rps).length + 1) * (40 * N) := by simp [Nat.succ_mul]; omega
        · rw [hw'_eq]
          simpa only [R_stk, List.foldl_cons, evalRpnOp, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            encodeFields_cons, encodeFields_nil, List.append_nil, List.nil_append, List.cons_append,
            List.append_assoc, Nat.add_assoc] using
            execComp (execComp s1 (execComp s2 (execComp s3 (execComp s4 sp)))) s_rem
      · -- `c₂ = true`: `neg` (`c₁ = false`) or `conj` (`c₁ = true`)
        have s3 := Block.branch3_exec iBrOut (t := (some c₁ :: Lw, some true, none :: R_stk))
          (t' := (some c₁ :: Lw, none, none :: R_stk)) rfl
        dsimp only [exits3_two] at s3; rw [entry_of_pos (by len_pos)] at s3
        have s4 := Block.atom_exec iT_L (t := (some c₁ :: Lw, none, none :: R_stk))
          (t' := left (some c₁ :: Lw, none, none :: R_stk)) rfl
        rw [exits1_app, entry_of_pos (by len_pos)] at s4
        dsimp only [left, List.head?_cons, Option.getD_some, List.tail_cons] at s4
        cases c₁
        · -- `neg` (`(false, true)`)
          have s5 := Block.branch3_exec iBrT (t := (Lw, some false, none :: none :: R_stk))
            (t' := (Lw, none, none :: none :: R_stk)) rfl
          dsimp only [exits3_one] at s5
          rw [entry_of_pos (by len_pos)] at s5
          have in1 := sl iNegBr
          have in2 := iNegBr.seq_right
          have s6 := shiftAcrossTwoBlanks_exec in1 stk₀.reverse Lw M
          rw [List.length_reverse, exits1_app, entry_of_pos rpnNegOp_len_pos] at s6
          have hneg := rpnNegOp_exec in2 w' stk₀ L (M + 1)
          rcases stk₀ with _ | ⟨b₀, tl⟩
          · obtain ⟨tn, M', htn, s7⟩ := hneg
            rw [exits4_zero] at s7
            have habs : rps.foldl evalRpnOp (false, []) = (false, []) := evalRpnOp_false_absorbing rps
            refine ⟨((w' ++ [false, true]).length + 2) + (1 + (1 + (1 + (1 + (14 + tn))))), M', ?_, ?_⟩
            · have h1 : ((w' ++ [false, true]).length + 2) + (1 + (1 + (1 + (1 + (14 + tn))))) ≤ 40 * N := by
                simp only [List.length_append, List.length_cons, List.length_nil, hw'_len, N] at htn ⊢; omega
              calc _ ≤ 1 * (40 * N) := by omega
                _ ≤ (((false, true) :: rps).length + 1) * (40 * N) := Nat.mul_le_mul_right _ (by simp)
            · rw [hw'_eq]
              simpa only [R_stk, List.foldl_cons, evalRpnOp, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                habs, optBoolExit, List.length_nil, Nat.mul_zero, Nat.zero_add,
                encodeFields_cons, encodeFields_nil, List.append_nil, List.nil_append,
                List.singleton_append, List.cons_append, List.append_assoc, Nat.add_assoc] using
                execComp s1 (execComp s2 (execComp s3 (execComp s4 (execComp s5 (execComp s6 s7)))))
          · obtain ⟨tn, htn, s7⟩ := hneg
            rw [exits4_three] at s7
            obtain ⟨t_rem, M', ht_rem, s_rem⟩ := ih ((!b₀) :: tl) L (M + 2)
            have hN_le : rps.length + ((!b₀) :: tl).length + 2 ≤ N := by simp [N]
            have ht_rem' : t_rem ≤ (rps.length + 1) * (40 * N) :=
              Nat.le_trans ht_rem (Nat.mul_le_mul_left _ (by omega))
            have hstep_le : ((w' ++ [false, true]).length + 2) +
                (1 + (1 + (1 + (1 + ((12 * (b₀ :: tl).length + 14) + tn))))) ≤ 40 * N := by
              simp only [List.length_append, List.length_cons, List.length_nil, hw'_len, N] at htn ⊢; omega
            refine ⟨(((w' ++ [false, true]).length + 2) +
                (1 + (1 + (1 + (1 + ((12 * (b₀ :: tl).length + 14) + tn)))))) + t_rem, M', ?_, ?_⟩
            · calc _ ≤ 40 * N + (rps.length + 1) * (40 * N) := Nat.add_le_add hstep_le ht_rem'
                _ = (((false, true) :: rps).length + 1) * (40 * N) := by simp [Nat.succ_mul]; omega
            · rw [hw'_eq]
              simpa only [R_stk, List.foldl_cons, evalRpnOp, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                encodeFields_cons, encodeFields_nil, List.append_nil, List.nil_append, List.cons_append,
                List.append_assoc, Nat.add_assoc] using
                execComp (execComp s1 (execComp s2 (execComp s3 (execComp s4 (execComp s5 (execComp s6 s7)))))) s_rem
        · -- `conj` (`(true, true)`)
          have s5 := Block.branch3_exec iBrT (t := (Lw, some true, none :: none :: R_stk))
            (t' := (Lw, none, none :: none :: R_stk)) rfl
          dsimp only [exits3_two] at s5
          rw [entry_of_pos (by len_pos)] at s5
          have ic1 := sl iConjBr
          have ic2 := iConjBr.seq_right
          have s6 := shiftAcrossTwoBlanks_exec ic1 stk₀.reverse Lw M
          rw [List.length_reverse, exits1_app, entry_of_pos rpnConjOp_len_pos] at s6
          have hconj := rpnConjOp_exec ic2 w' stk₀ L (M + 1)
          rcases stk₀ with _ | ⟨b₁, _ | ⟨b₂, tl⟩⟩
          · obtain ⟨tn, M', htn, s7⟩ := hconj
            rw [exits4_zero] at s7
            have habs : rps.foldl evalRpnOp (false, []) = (false, []) := evalRpnOp_false_absorbing rps
            refine ⟨((w' ++ [true, true]).length + 2) + (1 + (1 + (1 + (1 + (14 + tn))))), M', ?_, ?_⟩
            · have h1 : ((w' ++ [true, true]).length + 2) + (1 + (1 + (1 + (1 + (14 + tn))))) ≤ 40 * N := by
                simp only [List.length_append, List.length_cons, List.length_nil, hw'_len, N] at htn ⊢; omega
              calc _ ≤ 1 * (40 * N) := by omega
                _ ≤ (((true, true) :: rps).length + 1) * (40 * N) := Nat.mul_le_mul_right _ (by simp)
            · rw [hw'_eq]
              simpa only [R_stk, List.foldl_cons, evalRpnOp, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                habs, optBoolExit, List.length_nil, Nat.mul_zero, Nat.zero_add,
                encodeFields_cons, encodeFields_nil, List.append_nil, List.nil_append,
                List.singleton_append, List.cons_append, List.append_assoc, Nat.add_assoc] using
                execComp s1 (execComp s2 (execComp s3 (execComp s4 (execComp s5 (execComp s6 s7)))))
          · obtain ⟨tn, M', htn, s7⟩ := hconj
            rw [exits4_zero] at s7
            have habs : rps.foldl evalRpnOp (false, []) = (false, []) := evalRpnOp_false_absorbing rps
            refine ⟨((w' ++ [true, true]).length + 2) + (1 + (1 + (1 + (1 + ((12 * 1 + 14) + tn))))), M', ?_, ?_⟩
            · have h1 : ((w' ++ [true, true]).length + 2) + (1 + (1 + (1 + (1 + (26 + tn))))) ≤ 40 * N := by
                simp only [List.length_append, List.length_cons, List.length_nil, hw'_len, N] at htn ⊢; omega
              calc _ ≤ 1 * (40 * N) := by omega
                _ ≤ (((true, true) :: rps).length + 1) * (40 * N) := Nat.mul_le_mul_right _ (by simp)
            · rw [hw'_eq]
              simpa only [R_stk, List.foldl_cons, evalRpnOp, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                habs, optBoolExit, List.length_singleton,
                encodeFields_cons, encodeFields_nil, List.append_nil, List.nil_append,
                List.singleton_append, List.cons_append, List.append_assoc, Nat.add_assoc] using
                execComp s1 (execComp s2 (execComp s3 (execComp s4 (execComp s5 (execComp s6 s7)))))
          · obtain ⟨tn, htn, s7⟩ := hconj
            rw [exits4_three] at s7
            obtain ⟨t_rem, M', ht_rem, s_rem⟩ := ih ((b₁ && b₂) :: tl) L (M + 3)
            have hN_le : rps.length + ((b₁ && b₂) :: tl).length + 2 ≤ N := by simp [N]; omega
            have ht_rem' : t_rem ≤ (rps.length + 1) * (40 * N) :=
              Nat.le_trans ht_rem (Nat.mul_le_mul_left _ (by omega))
            have hstep_le : ((w' ++ [true, true]).length + 2) +
                (1 + (1 + (1 + (1 + ((12 * (b₁ :: b₂ :: tl).length + 14) + tn))))) ≤ 40 * N := by
              simp only [List.length_append, List.length_cons, List.length_nil, hw'_len, N] at htn ⊢; omega
            refine ⟨(((w' ++ [true, true]).length + 2) +
                (1 + (1 + (1 + (1 + ((12 * (b₁ :: b₂ :: tl).length + 14) + tn)))))) + t_rem, M', ?_, ?_⟩
            · calc _ ≤ 40 * N + (rps.length + 1) * (40 * N) := Nat.add_le_add hstep_le ht_rem'
                _ = (((true, true) :: rps).length + 1) * (40 * N) := by simp [Nat.succ_mul]; omega
            · rw [hw'_eq]
              simpa only [R_stk, List.foldl_cons, evalRpnOp, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                encodeFields_cons, encodeFields_nil, List.append_nil, List.nil_append, List.cons_append,
                List.append_assoc, Nat.add_assoc] using
                execComp (execComp s1 (execComp s2 (execComp s3 (execComp s4 (execComp s5 (execComp s6 s7)))))) s_rem

attribute [irreducible] rpnEvalBlock

/-! ### Formula Tokenizer, Variable Lookup, and `verifyFormulaBlock` -/

/-- Existential postcondition variant of `acrossFields2_exec` lifting a `P R'`
guarantee of `B : Block 2` across `ws`. -/
theorem acrossFields2_exists {p : Program} {B : Block 2} (ws : List Word)
    {base : Nat} {exits : Fin 2 → Nat}
    (h : Installed (acrossFields2 ws.length B) p base exits)
    {L R : List Symbol} {P : List Symbol → Prop} {Bnd : Nat} {ei : Fin 2}
    (hB : ∀ {bB eB}, Installed B p bB eB →
      ∃ t R', t ≤ Bnd ∧ P R' ∧
        Executes (step p) (bB, leftStack ws L, none, R) t (eB ei, leftStack ws L, none, R')) :
    ∃ t R', t ≤ 2 * fieldsCost ws + Bnd + 1 ∧ P R' ∧
      Executes (step p) (entry (acrossFields2 ws.length B) base exits, L, none, encodeFields ws ++ R)
        t (exits ei, L, none, encodeFields ws ++ R') := by
  have hL := sl h
  obtain ⟨hM, hC0, hC1⟩ := s2p h.seq_right
  obtain ⟨tB, R', htB, hP, e2⟩ := hB hM
  have e1 := skipFieldsRight_exec ws hL L R
  have hentM : entry (B.seq2 (((Block.atom 3).seq (repSeq ws.length skipFieldLeft)).retarget (fun _ => 0))
      (((Block.atom 3).seq (repSeq ws.length skipFieldLeft)).retarget (fun _ => 1)))
      (base + (repSeq ws.length skipFieldRight).len) exits =
      base + (repSeq ws.length skipFieldRight).len := by
    apply entry_of_pos; simp
  rw [exits1_app, hentM] at e1
  rw [acrossFields2, entry_seq, hentM]
  rcases ei with ⟨_ | _, hlt⟩
  · have ea := Block.atom_exec (sl hC0.retarget)
      (t := (leftStack ws L, none, R')) (t' := (leftStack ws L, none, R')) rfl
    have e3 := skipFieldsLeft_exec ws hC0.retarget.seq_right L R'
    have he0 : (⟨0, hlt⟩ : Fin 2) = 0 := rfl
    rw [he0, exits2_zero, entry_of_pos (by len_pos)] at e2
    rw [he0]
    exact ⟨fieldsCost ws + (tB + (1 + fieldsCost ws)), R', by omega, hP,
      by simpa [entry, Nat.add_assoc] using execComp e1 (execComp e2 (execComp ea e3))⟩
  · have ea := Block.atom_exec (sl hC1.retarget)
      (t := (leftStack ws L, none, R')) (t' := (leftStack ws L, none, R')) rfl
    have e3 := skipFieldsLeft_exec ws hC1.retarget.seq_right L R'
    have he1 : (⟨_ + 1, hlt⟩ : Fin 2) = 1 := by ext; simp; omega
    rw [he1, exits2_one, entry_of_pos (by len_pos)] at e2
    rw [he1]
    exact ⟨fieldsCost ws + (tB + (1 + fieldsCost ws)), R', by omega, hP,
      by simpa [entry, Nat.add_assoc] using execComp e1 (execComp e2 (execComp ea e3))⟩

/-- Step-bounded variant of `acrossFields3_exec` lifting a `t ≤ Bnd` execution of
`B : Block 3` across `ws`. -/
theorem acrossFields3_exists {p : Program} {B : Block 3} (ws : List Word)
    {base : Nat} {exits : Fin 3 → Nat}
    (h : Installed (acrossFields3 ws.length B) p base exits)
    {L R R' : List Symbol} {Bnd : Nat} {ei : Fin 3}
    (hB : ∀ {bB eB}, Installed B p bB eB →
      ∃ t ≤ Bnd, Executes (step p) (bB, leftStack ws L, none, R) t (eB ei, leftStack ws L, none, R')) :
    ∃ t ≤ 2 * fieldsCost ws + Bnd + 1,
      Executes (step p) (entry (acrossFields3 ws.length B) base exits, L, none, encodeFields ws ++ R)
        t (exits ei, L, none, encodeFields ws ++ R') := by
  have hL := sl h
  obtain ⟨hM, hC0, hC1, hC2⟩ := s3p h.seq_right
  have e1 := skipFieldsRight_exec ws hL L R
  obtain ⟨tB, htB, e2⟩ := hB hM
  have hentM : entry (seq3 B
      (((Block.atom 3).seq (repSeq ws.length skipFieldLeft)).retarget (fun _ => 0))
      (((Block.atom 3).seq (repSeq ws.length skipFieldLeft)).retarget (fun _ => 1))
      (((Block.atom 3).seq (repSeq ws.length skipFieldLeft)).retarget (fun _ => 2)))
      (base + (repSeq ws.length skipFieldRight).len) exits =
      base + (repSeq ws.length skipFieldRight).len := by
    apply entry_of_pos; simp
  rw [exits1_app, hentM] at e1
  rw [acrossFields3, entry_seq, hentM]
  rcases ei with ⟨_ | _ | _, hlt⟩
  · have ea := Block.atom_exec (sl hC0.retarget)
      (t := (leftStack ws L, none, R')) (t' := (leftStack ws L, none, R')) rfl
    have e3 := skipFieldsLeft_exec ws hC0.retarget.seq_right L R'
    have he0 : (⟨0, hlt⟩ : Fin 3) = 0 := rfl
    rw [he0, exits3_zero, entry_of_pos (by len_pos)] at e2
    rw [he0]
    exact ⟨fieldsCost ws + (tB + (1 + fieldsCost ws)), by omega,
      by simpa [entry, Nat.add_assoc] using execComp e1 (execComp e2 (execComp ea e3))⟩
  · have ea := Block.atom_exec (sl hC1.retarget)
      (t := (leftStack ws L, none, R')) (t' := (leftStack ws L, none, R')) rfl
    have e3 := skipFieldsLeft_exec ws hC1.retarget.seq_right L R'
    have he1 : (⟨1, hlt⟩ : Fin 3) = 1 := rfl
    rw [he1, exits3_one, entry_of_pos (by len_pos)] at e2
    rw [he1]
    exact ⟨fieldsCost ws + (tB + (1 + fieldsCost ws)), by omega,
      by simpa [entry, Nat.add_assoc] using execComp e1 (execComp e2 (execComp ea e3))⟩
  · have ea := Block.atom_exec (sl hC2.retarget)
      (t := (leftStack ws L, none, R')) (t' := (leftStack ws L, none, R')) rfl
    have e3 := skipFieldsLeft_exec ws hC2.retarget.seq_right L R'
    have he2 : (⟨_ + 2, hlt⟩ : Fin 3) = 2 := by ext; simp; omega
    rw [he2, exits3_two, entry_of_pos (by len_pos)] at e2
    rw [he2]
    exact ⟨fieldsCost ws + (tB + (1 + fieldsCost ws)), by omega,
      by simpa [entry, Nat.add_assoc] using execComp e1 (execComp e2 (execComp ea e3))⟩

/-- Erases `d` consecutive fields immediately to the right of the head by skipping
across them rightward and wiping them leftward back to `blanks`. -/
def wipeFieldsRight (d : Nat) : Block 1 :=
  (repSeq d skipFieldRight).seq (repSeq d wipeFieldLeft)

/-- Execution bound for `wipeFieldsRight ws.length`: wipes `encodeFields ws ++ blanks M`
to `blanks M'` within `3 * fieldsCost ws` steps. -/
theorem wipeFieldsRight_exec {p : Program} (ws : List Word) {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (wipeFieldsRight ws.length) p base exits) (L : List Symbol) (M : Nat) :
    ∃ t M', t ≤ 3 * fieldsCost ws ∧
      Executes (step p) (entry (wipeFieldsRight ws.length) base exits, L, none, encodeFields ws ++ blanks M)
        t (exits 0, L, none, blanks M') := by
  unfold wipeFieldsRight at h
  have i1 := sl h
  have i2 := h.seq_right
  have e1 := skipFieldsRight_exec ws i1 L (blanks M)
  rw [exits1_app] at e1
  obtain ⟨t2, M', ht2, e2⟩ := wipeFieldsLeft_exec ws i2 L M
  refine ⟨fieldsCost ws + t2, M', by omega, ?_⟩
  rw [wipeFieldsRight, entry_seq]
  exact execComp e1 e2

/-- Existential postcondition variant of `shuttleBit1_bound` for `shuttleBit1 b work`. -/
theorem shuttleBit1_exists {p : Program} (b : Bool) {work : Block 1}
    {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (shuttleBit1 b work) p base exits)
    (u_rev : List Symbol) (v : Word) {R : List Symbol} {P : List Symbol → Prop} {Bnd : Nat}
    (hw : ∀ {bW eW}, Installed work p bW eW →
      ∃ t R', t ≤ Bnd ∧ P R' ∧ Executes (step p)
        (entry work bW eW, v.reverse.map some ++ none :: u_rev, none, R)
        t (eW 0, v.reverse.map some ++ none :: u_rev, none, R')) :
    ∃ t R', t ≤ 2 * v.length + Bnd + 7 ∧ P R' ∧
      Executes (step p) (base, u_rev, some b, v.map some ++ none :: R)
        t
        (exits 0, some b :: u_rev,
          (v.map some ++ none :: R').head?.getD none, (v.map some ++ none :: R').tail) := by
  have i1 := sl h
  have i2 := sl h.seq_right
  have i3 := sl h.seq_right.seq_right
  have i4 := sl h.seq_right.seq_right.seq_right
  have i5 := sl h.seq_right.seq_right.seq_right.seq_right
  have i6 := h.seq_right.seq_right.seq_right.seq_right.seq_right
  have s1 := Block.atom_exec i1 (t := (u_rev, some b, v.map some ++ none :: R))
    (t' := write none (u_rev, some b, v.map some ++ none :: R)) rfl
  rw [exits1_app, entry_seq, entry_of_pos (by len_pos), write] at s1
  have s2 := skipFieldRight_exec i2 v u_rev R
  rw [exits1_app, entry_seq] at s2
  obtain ⟨tw, R', htw, hP, s3⟩ := hw i3
  rw [exits1_app, entry_seq, entry_of_pos (B := skipFieldLeft) (by decide)] at s3
  have s4 := skipFieldLeft_exec i4 v u_rev R'
  rw [exits1_app, entry_seq, entry_of_pos (B := Block.atom _) (by simp)] at s4
  have s5 := Block.atom_exec i5 (t := (u_rev, none, v.map some ++ none :: R'))
    (t' := write (some b) (u_rev, none, v.map some ++ none :: R')) (by cases b <;> simp [action])
  rw [exits1_app, entry_of_pos (by len_pos), write] at s5
  have s6 := Block.atom_exec i6 (t := (u_rev, some b, v.map some ++ none :: R'))
    (t' := right (u_rev, some b, v.map some ++ none :: R')) rfl
  exact ⟨1 + ((v.length + 2) + (tw + ((v.length + 2) + (1 + 1)))), R', by omega, hP,
    by simpa [right] using execComp s1 (execComp s2 (execComp s3 (execComp s4 (execComp s5 s6))))⟩

/-- Two-exit analogue of `shuttleBit1`: blanks the scanned bit `b`, runs 2-exit
`work` across suffix `v`, restores `some b`, advances right, and preserves `work`'s exit. -/
def shuttleBit2 (b : Bool) (work : Block 2) : Block 2 :=
  (Block.atom 3).seq (skipFieldRight.seq (work.seq2
    ((skipFieldLeft.seq ((Block.atom (if b then 5 else 4)).seq (Block.atom 2))).retarget (fun _ => 0))
    ((skipFieldLeft.seq ((Block.atom (if b then 5 else 4)).seq (Block.atom 2))).retarget (fun _ => 1))))

/-- `shuttleBit2 b work` has strictly positive length. -/
@[simp] theorem shuttleBit2_len_pos (b : Bool) (work : Block 2) : 0 < (shuttleBit2 b work).len := by len_pos

/-- Execution bound for `shuttleBit2 b work`, preserving exit `ei` within
`2 * v.length + Bnd + 7` steps. -/
theorem shuttleBit2_bound {p : Program} (b : Bool) {work : Block 2} (_hw_pos : 0 < work.len)
    {base : Nat} {exits : Fin 2 → Nat}
    (h : Installed (shuttleBit2 b work) p base exits)
    (u_rev : List Symbol) (v : Word) {R : List Symbol} {P : List Symbol → Prop} {Bnd : Nat} {ei : Fin 2}
    (hw : ∀ {bW eW}, Installed work p bW eW →
      ∃ t R', t ≤ Bnd ∧ P R' ∧ Executes (step p)
        (bW, v.reverse.map some ++ none :: u_rev, none, R)
        t (eW ei, v.reverse.map some ++ none :: u_rev, none, R')) :
    ∃ t R', t ≤ 2 * v.length + Bnd + 7 ∧ P R' ∧
      Executes (step p) (base, u_rev, some b, v.map some ++ none :: R)
        t
        (exits ei, some b :: u_rev,
          (v.map some ++ none :: R').head?.getD none, (v.map some ++ none :: R').tail) := by
  unfold shuttleBit2 at h
  have i1 := sl h
  have i2 := sl h.seq_right
  obtain ⟨iW, iC0, iC1⟩ := s2p h.seq_right.seq_right
  have s1 := Block.atom_exec i1 (t := (u_rev, some b, v.map some ++ none :: R))
    (t' := write none (u_rev, some b, v.map some ++ none :: R)) rfl
  rw [exits1_app, entry_seq, entry_of_pos (by len_pos), write] at s1
  have s2 := skipFieldRight_exec i2 v u_rev R
  rw [exits1_app, entry_of_pos (by len_pos)] at s2
  obtain ⟨tw, R', htw, hP, s3⟩ := hw iW
  have hret : ∀ (ei' : Fin 2) {bC : Nat},
      Installed ((skipFieldLeft.seq ((Block.atom (if b then 5 else 4)).seq (Block.atom 2))).retarget (fun _ => ei'))
        p bC exits →
      Executes (step p) (bC, v.reverse.map some ++ none :: u_rev, none, R')
        ((v.length + 2) + (1 + 1))
        (exits ei', some b :: u_rev,
          (v.map some ++ none :: R').head?.getD none, (v.map some ++ none :: R').tail) := by
    intro ei' bC hC
    have j1 := sl hC.retarget
    have j2 := sl hC.retarget.seq_right
    have j3 := hC.retarget.seq_right.seq_right
    have c1 := skipFieldLeft_exec j1 v u_rev R'
    rw [exits1_app, entry_seq, entry_of_pos (by len_pos)] at c1
    have c2 := Block.atom_exec j2 (t := (u_rev, none, v.map some ++ none :: R'))
      (t' := write (some b) (u_rev, none, v.map some ++ none :: R')) (by cases b <;> simp [action])
    rw [exits1_app, entry_of_pos (by len_pos), write] at c2
    have c3 := Block.atom_exec j3 (t := (u_rev, some b, v.map some ++ none :: R'))
      (t' := right (u_rev, some b, v.map some ++ none :: R')) rfl
    simpa only [right, Nat.add_assoc] using execComp c1 (execComp c2 c3)
  rcases ei with ⟨_ | _, hlt⟩
  · have he0 : (⟨0, hlt⟩ : Fin 2) = 0 := rfl
    rw [he0, exits2_zero, entry_of_pos (by len_pos)] at s3
    rw [he0]
    have s4 := hret 0 iC0
    exact ⟨1 + ((v.length + 2) + (tw + ((v.length + 2) + (1 + 1)))), R', by omega, hP,
      execComp s1 (execComp s2 (execComp s3 s4))⟩
  · have he1 : (⟨_ + 1, hlt⟩ : Fin 2) = 1 := by ext; simp; omega
    rw [he1, exits2_one, entry_of_pos (by len_pos)] at s3
    rw [he1]
    have s4 := hret 1 iC1
    exact ⟨1 + ((v.length + 2) + (tw + ((v.length + 2) + (1 + 1)))), R', by omega, hP,
      execComp s1 (execComp s2 (execComp s3 s4))⟩

private def emitTokWork (pair : Word) : Block 1 :=
  (acrossFields1 1 wipeFieldRight).seq
    ((appendConst pair).seq (acrossFields1 1 pushEmptyField))

private theorem emitTokWork_len_pos (pair : Word) : 0 < (emitTokWork pair).len := by len_pos

private theorem emitTokWork_exec {p : Program} (pair : Word) (hp : pair.length = 2)
    {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (emitTokWork pair) p base exits) (toks : Word) (L : List Symbol) (M : Nat) :
    ∃ t M', t ≤ 6 * toks.length + 30 ∧
      Executes (step p) (base, L, none, encodeFields [toks, []] ++ blanks M)
        t (exits 0, L, none, encodeFields [toks ++ pair, []] ++ blanks M') := by
  unfold emitTokWork at h
  have i1 := sl h
  have i2 := sl h.seq_right
  have i3 := h.seq_right.seq_right
  obtain ⟨t1, ht1, e1⟩ := acrossFields1_bound [toks] i1
    (L := L) (R := encodeFields [[]] ++ blanks M) (R' := blanks (0 + 1 + M)) (Bnd := 4)
    (fun hi => ⟨4, le_rfl, by simpa [wipeFieldRight, entry] using wipeFieldRight_exec hi [] _ M⟩)
  dsimp only [List.length_singleton] at e1
  have hp_pos : 0 < (appendConst pair).len := by
    have hne : pair.isEmpty = false := by cases pair with | nil => simp at hp | cons _ _ => rfl
    simp [appendConst, hne]
  rw [entry_of_pos (by len_pos), exits1_app, entry_seq, entry_of_pos hp_pos] at e1
  obtain ⟨t2, ht2, e2⟩ := appendConst_exec pair i2 toks L (0 + 1 + M)
  rw [entry_of_pos hp_pos, exits1_app, entry_of_pos (by len_pos)] at e2
  obtain ⟨t3, M', ht3, e3⟩ := pushField_k [toks ++ pair] rfl i3 L (0 + 1 + M - pair.length)
  dsimp only [List.length_singleton] at e3
  rw [entry_of_pos (by len_pos)] at e3
  simp only [fieldsCost, List.length_append, hp] at ht1 ht2 ht3
  refine ⟨t1 + (t2 + t3), M', by omega, ?_⟩
  simp only [encodeFields_cons, encodeFields_nil, List.map_nil, List.singleton_append,
    List.nil_append, List.cons_append, List.append_assoc] at e1 e2 e3 ⊢
  simpa only [Nat.add_assoc] using execComp e1 (execComp e2 e3)

attribute [irreducible] emitTokWork

private def lookupVarFinish (optPair : Option Word) : Block 1 :=
  match optPair with
  | none =>
      (acrossFields1 2 (wipeFieldsRight 3)).seq (acrossFields1 2 pushEmptyField)
  | some pair =>
      (acrossFields1 2 (wipeFieldsRight 3)).seq
        ((acrossFields1 1 (appendConst pair)).seq (acrossFields1 2 pushEmptyField))

private theorem lookupVarFinish_len_pos (optPair : Option Word) : 0 < (lookupVarFinish optPair).len := by
  cases optPair <;> dsimp only [lookupVarFinish] <;> len_pos

private theorem lookupVarFinish_exec {p : Program} (optPair : Option Word)
    (hp : ∀ pr, optPair = some pr → pr.length = 2)
    {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (lookupVarFinish optPair) p base exits)
    (a_word toks : Word) (k : Nat) (L : List Symbol) (M : Nat) :
    let toks' := match optPair with | none => toks | some pr => toks ++ pr
    ∃ t M', t ≤ 14 * a_word.length + 12 * toks.length + 6 * k + 60 ∧
      Executes (step p)
        (base, L, none, encodeFields [a_word, toks, List.replicate k true, [], a_word] ++ blanks M)
        t (exits 0, L, none, encodeFields [a_word, toks', []] ++ blanks M') := by
  dsimp only
  set w3 : List Word := [List.replicate k true, [], a_word]
  have hw_step : ∀ {bW eW}, Installed (acrossFields1 2 (wipeFieldsRight 3)) p bW eW →
      ∃ tw Mw, tw ≤ 5 * a_word.length + 2 * toks.length + 3 * k + 26 ∧
        Executes (step p)
          (bW, L, none, encodeFields [a_word, toks, List.replicate k true, [], a_word] ++ blanks M)
          tw (eW 0, L, none, encodeFields [a_word, toks] ++ blanks Mw) := by
    intro bW eW hiW
    obtain ⟨tw, R', htw, ⟨Mw, rfl⟩, hex⟩ := acrossFields1_exists [a_word, toks] hiW
      (L := L) (R := encodeFields w3 ++ blanks M)
      (P := fun R' => ∃ Mw, R' = blanks Mw)
      (Bnd := 3 * fieldsCost w3)
      (fun hi2 => by
        obtain ⟨t', Mw, ht', hex'⟩ := wipeFieldsRight_exec w3 hi2 _ M
        exact ⟨t', blanks Mw, ht', ⟨Mw, rfl⟩, hex'⟩)
    dsimp only [List.length_cons, List.length_nil] at hex
    rw [entry_of_pos (by len_pos)] at hex
    simp only [w3, fieldsCost, List.length_replicate, List.length_nil] at htw
    simp only [w3, encodeFields_cons, encodeFields_nil, List.map_nil, List.nil_append,
      List.singleton_append, List.cons_append, List.append_assoc] at hex ⊢
    exact ⟨tw, Mw, by omega, hex⟩
  cases optPair with
  | none =>
      unfold lookupVarFinish at h
      have i1 := sl h
      have i2 := h.seq_right
      obtain ⟨t1, M1, ht1, e1⟩ := hw_step i1
      obtain ⟨t2, M2, ht2, e2⟩ := pushField_k [a_word, toks] rfl i2 L M1
      dsimp only [List.length_cons, List.length_nil] at e2
      rw [exits1_app, entry_of_pos (by len_pos)] at e1
      rw [entry_of_pos (by len_pos)] at e2
      simp only [fieldsCost] at ht2
      exact ⟨t1 + t2, M2, by omega, by simpa only [List.cons_append, List.nil_append] using execComp e1 e2⟩
  | some pr =>
      have hpr := hp pr rfl
      unfold lookupVarFinish at h
      have i1 := sl h
      have i2 := sl h.seq_right
      have i3 := h.seq_right.seq_right
      obtain ⟨t1, M1, ht1, e1⟩ := hw_step i1
      obtain ⟨t2, M2, ht2, e2⟩ := appendConst_k [a_word] toks pr rfl i2 L M1
      obtain ⟨t3, M3, ht3, e3⟩ := pushField_k [a_word, toks ++ pr] rfl i3 L M2
      dsimp only [List.length_cons, List.length_nil] at e2 e3
      have hpr_pos : 0 < (appendConst pr).len := by
        have hne : pr.isEmpty = false := by cases pr with | nil => simp at hpr | cons _ _ => rfl
        simp [appendConst, hne]
      rw [exits1_app, entry_seq, entry_of_pos (by len_pos)] at e1
      rw [entry_of_pos (by len_pos), exits1_app, entry_of_pos (by len_pos)] at e2
      rw [entry_of_pos (by len_pos)] at e3
      simp only [fieldsCost, List.length_append, hpr] at ht2 ht3
      refine ⟨t1 + (t2 + t3), M3, by omega, ?_⟩
      simp only [w3, List.singleton_append, List.cons_append, List.nil_append, encodeFields_cons,
        encodeFields_nil, List.map_nil, List.append_assoc] at e1 e2 e3 ⊢
      simpa only [Nat.add_assoc] using execComp e1 (execComp e2 e3)

attribute [irreducible] lookupVarFinish

private def lookupVarWork : Block 2 :=
  (acrossFields1 3 pushEmptyField).seq
    ((acrossFields1 4 pushEmptyField).seq
      ((acrossFields1 0 (mapScanWord 3 (fun c => [c]))).seq
        (seq3 (acrossFields3 2 indexedReadBlock)
          ((lookupVarFinish none).retarget (fun _ => 0))
          ((lookupVarFinish (some [false, false])).retarget (fun _ => 1))
          ((lookupVarFinish (some [true, false])).retarget (fun _ => 1)))))

private theorem lookupVarWork_len_pos : 0 < lookupVarWork.len := by len_pos

private theorem lookupVarWork_exec {p : Program} {base : Nat} {exits : Fin 2 → Nat}
    (h : Installed lookupVarWork p base exits)
    (a_word toks : Word) (k : Nat) (L : List Symbol) (M : Nat) :
    let N := a_word.length + toks.length + k + 5
    ∃ t M', t ≤ 30 * N ^ 2 ∧
      if k < a_word.length then
        Executes (step p)
          (base, L, none, encodeFields [a_word, toks, List.replicate k true] ++ blanks M)
          t
          (exits 1, L, none,
            encodeFields [a_word, toks ++ [(PNP.BinaryCounter.value a_word).testBit k, false], []] ++ blanks M')
      else
        Executes (step p)
          (base, L, none, encodeFields [a_word, toks, List.replicate k true] ++ blanks M)
          t
          (exits 0, L, none, encodeFields [a_word, toks, []] ++ blanks M') := by
  dsimp only
  set N := a_word.length + toks.length + k + 5
  unfold lookupVarWork at h
  have i1 := sl h
  have i2 := sl h.seq_right
  have i3 := sl h.seq_right.seq_right
  obtain ⟨iRd, iF0, iF1, iF2⟩ := s3p h.seq_right.seq_right.seq_right
  set uk := List.replicate k true
  obtain ⟨t1, M1, ht1, e1⟩ := pushField_k [a_word, toks, uk] rfl i1 L M
  obtain ⟨t2, M2, ht2, e2⟩ := pushField_k [a_word, toks, uk, []] rfl i2 L M1
  obtain ⟨t3, M3, ht3, e3⟩ := mapScan_k [] [toks, uk, []] (fun c => [c]) a_word [] rfl rfl i3 L M2
  dsimp only [List.length_cons, List.length_nil] at e1 e2 e3
  simp only [List.nil_append, flatMap_singleton_id, List.cons_append] at e1 e2 e3
  rw [entry_of_pos (by len_pos), exits1_app, entry_seq, entry_of_pos (by len_pos)] at e1
  rw [entry_of_pos (by len_pos), exits1_app, entry_seq, entry_of_pos (by len_pos)] at e2
  rw [entry_of_pos (by len_pos), exits1_app, entry_of_pos (by len_pos)] at e3
  have ht123 : t1 + (t2 + t3) ≤ 14 * N ^ 2 := by
    simp only [fieldsCost, uk, List.length_replicate, List.length_nil, List.length_singleton, max_self] at ht1 ht2 ht3
    have hN5 : 5 ≤ N := by dsimp only [N]; omega
    have ht3m := mul_le_c_sq (a := a_word.length + 1)
      (b := 2 * a_word.length + 2 * (toks.length + 2 + (k + 2 + (0 + 2 + 0))) +
        2 * (0 + a_word.length * (1 + 1)) + 3 * (1 + 1) + 16)
      (c := 10) (S := N) (by dsimp only [N]; omega) (by dsimp only [N]; omega)
    have := mul_le_sq hN5; dsimp only [N] at *; omega
  set r_mid := uk.map some ++ none :: (none :: (a_word.map some ++ none :: blanks M3))
  have hr_eq : List.replicate k (some true) ++ [none, none] ++ a_word.map some ++ [none] ++ blanks M3 = r_mid := by
    simp [r_mid, uk, List.map_replicate, List.append_assoc]
  obtain ⟨tr, htr, e_rd⟩ := acrossFields3_exists [a_word, toks] iRd
    (L := L) (R := r_mid) (R' := r_mid) (Bnd := 8 * (k + 2) ^ 2 + 1) (ei := optBoolExit a_word[k]?)
    (fun hiB => by
      obtain ⟨ti, hti, hexi⟩ := indexedReadBlock_exec hiB k a_word
        (leftStack [a_word, toks] L) (blanks M3)
      rw [hr_eq] at hexi
      exact ⟨ti, hti, hexi⟩)
  dsimp only [List.length_cons, List.length_nil] at e_rd
  rw [entry_of_pos (by len_pos)] at e_rd
  simp only [r_mid, encodeFields_cons, encodeFields_nil, List.map_nil, List.nil_append,
    List.append_nil, List.cons_append, List.append_assoc, Nat.add_assoc] at e1 e2 e3 e_rd
  have htr_le : tr ≤ 10 * N ^ 2 := by
    have hkN : (k + 2) ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left (by dsimp only [N]; omega) 2
    have hfcN : fieldsCost [a_word, toks] ≤ N := by simp only [fieldsCost]; dsimp only [N]; omega
    have hN5 : 5 ≤ N := by dsimp only [N]; omega
    have := mul_le_sq hN5; omega
  by_cases hk : k < a_word.length
  · simp only [hk, ↓reduceIte]
    have hget : a_word[k]? = some ((PNP.BinaryCounter.value a_word).testBit k) := by
      rw [List.getElem?_eq_getElem hk, value_testBit_eq_getElem a_word k hk]
    rw [hget] at e_rd
    cases hb : (PNP.BinaryCounter.value a_word).testBit k
    · rw [hb] at e_rd
      dsimp only [optBoolExit, exits3_one] at e_rd
      rw [entry_of_pos (by len_pos)] at e_rd
      obtain ⟨tf, Mf, htf, ef⟩ :=
        lookupVarFinish_exec (some [false, false]) (by rintro _ ⟨⟩; rfl) iF1.retarget a_word toks k L M3
      simp only [uk, Block.retarget_len, encodeFields_cons, encodeFields_nil, List.map_nil, List.nil_append,
        List.append_nil, List.cons_append, List.append_assoc, Nat.add_assoc] at e_rd ef ⊢
      have htf_le : tf ≤ 6 * N ^ 2 := by
        have hlin : a_word.length + toks.length + k + 5 = N := rfl
        have hN5 : 5 ≤ N := by omega
        have := mul_le_sq hN5; omega
      exact ⟨t1 + (t2 + (t3 + (tr + tf))), Mf, by omega,
        by simpa only [Nat.add_assoc] using execComp e1 (execComp e2 (execComp e3 (execComp e_rd ef)))⟩
    · rw [hb] at e_rd
      dsimp only [optBoolExit, exits3_two] at e_rd
      rw [entry_of_pos (by len_pos)] at e_rd
      obtain ⟨tf, Mf, htf, ef⟩ :=
        lookupVarFinish_exec (some [true, false]) (by rintro _ ⟨⟩; rfl) iF2.retarget a_word toks k L M3
      simp only [uk, Block.retarget_len, encodeFields_cons, encodeFields_nil, List.map_nil, List.nil_append,
        List.append_nil, List.cons_append, List.append_assoc, Nat.add_assoc] at e_rd ef ⊢
      have htf_le : tf ≤ 6 * N ^ 2 := by
        have hlin : a_word.length + toks.length + k + 5 = N := rfl
        have hN5 : 5 ≤ N := by omega
        have := mul_le_sq hN5; omega
      exact ⟨t1 + (t2 + (t3 + (tr + tf))), Mf, by omega,
        by simpa only [Nat.add_assoc] using execComp e1 (execComp e2 (execComp e3 (execComp e_rd ef)))⟩
  · simp only [hk, ↓reduceIte]
    have hget : a_word[k]? = none := List.getElem?_eq_none (by omega)
    rw [hget] at e_rd
    dsimp only [optBoolExit, exits3_zero] at e_rd
    rw [entry_of_pos (by len_pos)] at e_rd
    obtain ⟨tf, Mf, htf, ef⟩ :=
      lookupVarFinish_exec none (by intro _ h; cases h) iF0.retarget a_word toks k L M3
    simp only [uk, Block.retarget_len, encodeFields_cons, encodeFields_nil, List.map_nil, List.nil_append,
      List.append_nil, List.cons_append, List.append_assoc, Nat.add_assoc] at e_rd ef ⊢
    have htf_le : tf ≤ 6 * N ^ 2 := by
      have hlin : a_word.length + toks.length + k + 5 = N := rfl
      have hN5 : 5 ≤ N := by omega
      have := mul_le_sq hN5; omega
    exact ⟨t1 + (t2 + (t3 + (tr + tf))), Mf, by omega,
      by simpa only [Nat.add_assoc] using execComp e1 (execComp e2 (execComp e3 (execComp e_rd ef)))⟩

attribute [irreducible] lookupVarWork

private def tokDfaStep (k_mid : Nat) (s : Fin 7) : Block 8 :=
  let endBr : Block 8 := skipFieldLeft.retarget (fun _ => ⟨7, by decide⟩)
  let brF : Block 8 :=
    match s.val with
    | 0 => (shuttleBit1 false Block.nop).retarget (fun _ => ⟨1, by decide⟩)
    | 1 => (shuttleBit1 false Block.nop).retarget (fun _ => ⟨2, by decide⟩)
    | 2 => (shuttleBit1 false (acrossFields1 (k_mid + 1) (emitTokWork [false, false]))).retarget
        (fun _ => ⟨1, by decide⟩)
    | 3 => (shuttleBit1 false (acrossFields1 (k_mid + 1) (emitTokWork [true, true]))).retarget
        (fun _ => ⟨1, by decide⟩)
    | 4 => (shuttleBit1 false Block.nop).retarget (fun _ => ⟨6, by decide⟩)
    | 5 => (shuttleBit2 false (acrossFields2 k_mid lookupVarWork)).retarget
        (fun | ⟨0, _⟩ => ⟨6, by decide⟩ | ⟨_ + 1, _⟩ => ⟨1, by decide⟩)
    | _ => (shuttleBit1 false Block.nop).retarget (fun _ => ⟨6, by decide⟩)
  let brT : Block 8 :=
    match s.val with
    | 0 => (shuttleBit1 true Block.nop).retarget (fun _ => ⟨0, by decide⟩)
    | 1 => (shuttleBit1 true Block.nop).retarget (fun _ => ⟨3, by decide⟩)
    | 2 => (shuttleBit1 true (acrossFields1 (k_mid + 1) (emitTokWork [false, true]))).retarget
        (fun _ => ⟨1, by decide⟩)
    | 3 => (shuttleBit1 true Block.nop).retarget (fun _ => ⟨4, by decide⟩)
    | 4 => (shuttleBit1 true Block.nop).retarget (fun _ => ⟨5, by decide⟩)
    | 5 => (shuttleBit1 true (acrossFields1 (k_mid + 2) (appendConst [true]))).retarget
        (fun _ => ⟨5, by decide⟩)
    | _ => (shuttleBit1 true Block.nop).retarget (fun _ => ⟨6, by decide⟩)
  seq3 (Block.branch3 (0, 3) (1, 4) (2, 5)) endBr brF brT

private theorem tokDfaStep_len_pos (k_mid : Nat) (s : Fin 7) : 0 < (tokDfaStep k_mid s).len := by len_pos

private def TokRel (n a : Nat) (st : TokState) (s : Fin 7) (toks cur : Word) : Prop :=
  (st.1 = 6 ∧ s.val = 6) ∨
  (1 ≤ st.1 ∧ st.1 ≤ 5 ∧ s.val = st.1 ∧ st.2.1 = n ∧
    cur = List.replicate st.2.2.1 true ∧
    toks = true :: flatPairs (st.2.2.2.map (tokToOp a)).reverse ∧
    (st.1 ≠ 5 → st.2.2.1 = 0))

private theorem tokDfaStep_none_exec {p : Program} (k_mid : Nat) (s : Fin 7)
    {base : Nat} {exits : Fin 8 → Nat}
    (h : Installed (tokDfaStep k_mid s) p base exits)
    (xs : Word) (L R : List Symbol) :
    Executes (step p) (base, xs.reverse.map some ++ none :: L, none, R)
      (xs.length + 3)
      (exits ⟨7, by decide⟩, L, none, xs.map some ++ none :: R) := by
  unfold tokDfaStep at h
  obtain ⟨iBr, iEnd, _, _⟩ := s3p h
  have s1 := Block.branch3_exec iBr (t := (xs.reverse.map some ++ none :: L, none, R))
    (t' := (xs.reverse.map some ++ none :: L, none, R)) rfl
  dsimp only [exits3_zero] at s1
  rw [entry_of_pos (by len_pos)] at s1
  have s2 := skipFieldLeft_exec iEnd.retarget xs L R
  have hc : 1 + (xs.length + 2) = xs.length + 3 := by omega
  rw [← hc]
  exact execComp s1 s2

private theorem tokDfaStep_zero_exec {p : Program} (k_mid : Nat)
    {base : Nat} {exits : Fin 8 → Nat}
    (h : Installed (tokDfaStep k_mid ⟨0, by decide⟩) p base exits)
    (bit : Bool) (u_rev : List Symbol) (v : Word) (R : List Symbol) :
    ∃ t ≤ 2 * v.length + 8,
      Executes (step p) (base, u_rev, some bit, v.map some ++ none :: R)
        t
        (exits (if bit then ⟨0, by decide⟩ else ⟨1, by decide⟩),
          some bit :: u_rev,
          (v.map some ++ none :: R).head?.getD none,
          (v.map some ++ none :: R).tail) := by
  unfold tokDfaStep at h; dsimp only at h
  obtain ⟨iBr, _, iF, iT⟩ := s3p h
  cases bit
  · have s1 := Block.branch3_exec iBr (t := (u_rev, some false, v.map some ++ none :: R))
      (t' := (u_rev, some false, v.map some ++ none :: R)) rfl
    dsimp only [exits3_one] at s1
    rw [entry_of_pos (by len_pos)] at s1
    obtain ⟨ts, hts, s2⟩ := shuttleBit1_bound false iF.retarget u_rev v (R := R) (R' := R) (Bnd := 0)
      (fun _ => ⟨0, le_rfl, Block.nop_exec _⟩)
    exact ⟨1 + ts, by omega, execComp s1 s2⟩
  · have s1 := Block.branch3_exec iBr (t := (u_rev, some true, v.map some ++ none :: R))
      (t' := (u_rev, some true, v.map some ++ none :: R)) rfl
    dsimp only [exits3_two] at s1
    rw [entry_of_pos (by len_pos)] at s1
    obtain ⟨ts, hts, s2⟩ := shuttleBit1_bound true iT.retarget u_rev v (R := R) (R' := R) (Bnd := 0)
      (fun _ => ⟨0, le_rfl, Block.nop_exec _⟩)
    exact ⟨1 + ts, by omega, execComp s1 s2⟩

private theorem tokDfaStep_body_exec {p : Program} (mid : List Word) (a_word toks cur : Word)
    (st : TokState) (s : Fin 7)
    (hrel : TokRel a_word.length (PNP.BinaryCounter.value a_word) st s toks cur)
    {base : Nat} {exits : Fin 8 → Nat}
    (h : Installed (tokDfaStep mid.length s) p base exits)
    (bit : Bool) (u_rev : List Symbol) (v : Word) (M N_b : Nat)
    (hv_le : v.length ≤ N_b) (hcur_le : cur.length ≤ N_b) (htoks_le : toks.length ≤ 2 * N_b + 1) :
    let S := N_b + fieldsCost mid + a_word.length + 10
    ∃ (s' : Fin 7) (toks' cur' : Word) (t : Nat) (M' : Nat),
      t ≤ 300 * S ^ 2 ∧
      TokRel a_word.length (PNP.BinaryCounter.value a_word) (tokStep st bit) s' toks' cur' ∧
      cur'.length ≤ cur.length + 1 ∧
      toks'.length ≤ toks.length + 2 ∧
      Executes (step p)
        (base, u_rev, some bit,
          v.map some ++ none :: (encodeFields (mid ++ [a_word, toks, cur]) ++ blanks M))
        t
        (exits ⟨s'.val, Nat.lt_trans s'.isLt (by decide)⟩,
          some bit :: u_rev,
          (v.map some ++ none :: (encodeFields (mid ++ [a_word, toks', cur']) ++ blanks M')).head?.getD none,
          (v.map some ++ none :: (encodeFields (mid ++ [a_word, toks', cur']) ++ blanks M')).tail) := by
  dsimp only
  set n := a_word.length
  set a := PNP.BinaryCounter.value a_word
  set S := N_b + fieldsCost mid + n + 10
  have hS10 : 10 ≤ S := by dsimp only [S]; omega
  set R_in := encodeFields (mid ++ [a_word, toks, cur]) ++ blanks M
  unfold tokDfaStep at h
  obtain ⟨iBr, _, iBrF, iBrT⟩ := s3p h
  have hposF : 0 < (match s.val with
      | 0 => (shuttleBit1 false Block.nop).retarget (fun _ => (⟨1, by decide⟩ : Fin 8))
      | 1 => (shuttleBit1 false Block.nop).retarget (fun _ => ⟨2, by decide⟩)
      | 2 => (shuttleBit1 false (acrossFields1 (mid.length + 1) (emitTokWork [false, false]))).retarget
          (fun _ => ⟨1, by decide⟩)
      | 3 => (shuttleBit1 false (acrossFields1 (mid.length + 1) (emitTokWork [true, true]))).retarget
          (fun _ => ⟨1, by decide⟩)
      | 4 => (shuttleBit1 false Block.nop).retarget (fun _ => ⟨6, by decide⟩)
      | 5 => (shuttleBit2 false (acrossFields2 mid.length lookupVarWork)).retarget
          (fun | ⟨0, _⟩ => ⟨6, by decide⟩ | ⟨_ + 1, _⟩ => ⟨1, by decide⟩)
      | _ => (shuttleBit1 false Block.nop).retarget (fun _ => ⟨6, by decide⟩)).len := by
    rcases s with ⟨_ | _ | _ | _ | _ | _ | _, _⟩ <;> len_pos
  have hposT : 0 < (match s.val with
      | 0 => (shuttleBit1 true Block.nop).retarget (fun _ => (⟨0, by decide⟩ : Fin 8))
      | 1 => (shuttleBit1 true Block.nop).retarget (fun _ => ⟨3, by decide⟩)
      | 2 => (shuttleBit1 true (acrossFields1 (mid.length + 1) (emitTokWork [false, true]))).retarget
          (fun _ => ⟨1, by decide⟩)
      | 3 => (shuttleBit1 true Block.nop).retarget (fun _ => ⟨4, by decide⟩)
      | 4 => (shuttleBit1 true Block.nop).retarget (fun _ => ⟨5, by decide⟩)
      | 5 => (shuttleBit1 true (acrossFields1 (mid.length + 2) (appendConst [true]))).retarget
          (fun _ => ⟨5, by decide⟩)
      | _ => (shuttleBit1 true Block.nop).retarget (fun _ => ⟨6, by decide⟩)).len := by
    rcases s with ⟨_ | _ | _ | _ | _ | _ | _, _⟩ <;> len_pos
  have hnop : ∀ (b : Bool) (nextIdx : Fin 7) {bE : Nat},
      Installed ((shuttleBit1 b Block.nop).retarget
        (fun _ => ⟨nextIdx.val, Nat.lt_trans nextIdx.isLt (by decide)⟩)) p bE exits →
      Executes (step p) (base, u_rev, some b, v.map some ++ none :: R_in) 1
        (bE, u_rev, some b, v.map some ++ none :: R_in) →
      ∃ t ≤ 300 * S ^ 2,
        Executes (step p) (base, u_rev, some b, v.map some ++ none :: R_in) t
          (exits ⟨nextIdx.val, Nat.lt_trans nextIdx.isLt (by decide)⟩,
            some b :: u_rev,
            (v.map some ++ none :: R_in).head?.getD none,
            (v.map some ++ none :: R_in).tail) := by
    intro b nextIdx bE hiSub s1
    obtain ⟨ts, hts, s2⟩ := shuttleBit1_bound b hiSub.retarget u_rev v (R := R_in) (R' := R_in) (Bnd := 0)
      (fun _ => ⟨0, le_rfl, Block.nop_exec _⟩)
    exact ⟨1 + ts, by have := le_sq (x := S); dsimp only [S] at *; omega, execComp s1 s2⟩
  have hemit_step : ∀ (pair : Word), pair.length = 2 → cur = [] →
      ∀ {bE : Nat},
        Installed ((shuttleBit1 bit (acrossFields1 (mid.length + 1) (emitTokWork pair))).retarget
          (fun _ => (⟨1, by decide⟩ : Fin 8))) p bE exits →
        Executes (step p) (base, u_rev, some bit, v.map some ++ none :: R_in) 1
          (bE, u_rev, some bit, v.map some ++ none :: R_in) →
        ∃ t M', t ≤ 300 * S ^ 2 ∧
          Executes (step p) (base, u_rev, some bit, v.map some ++ none :: R_in) t
            (exits ⟨1, by decide⟩, some bit :: u_rev,
              (v.map some ++ none :: (encodeFields (mid ++ [a_word, toks ++ pair, []]) ++ blanks M')).head?.getD none,
              (v.map some ++ none :: (encodeFields (mid ++ [a_word, toks ++ pair, []]) ++ blanks M')).tail) := by
    intro pair hplen hcur_nil bE hiE s1
    subst hcur_nil
    have hma_len : (mid ++ [a_word]).length = mid.length + 1 := by simp
    have hR1 : encodeFields (mid ++ [a_word]) ++ (encodeFields [toks, []] ++ blanks M) = R_in := by
      simp [R_in, encodeFields_append, List.append_assoc]
    obtain ⟨ts, R_out, hts, ⟨M', rfl⟩, s2⟩ := shuttleBit1_exists bit hiE.retarget u_rev v
      (R := R_in)
      (P := fun R_out => ∃ M', R_out = encodeFields (mid ++ [a_word, toks ++ pair, []]) ++ blanks M')
      (Bnd := 2 * fieldsCost (mid ++ [a_word]) + (6 * toks.length + 30))
      (fun hiW => by
        rw [← hR1]
        have hiW' : Installed (acrossFields1 (mid ++ [a_word]).length (emitTokWork pair)) p _ _ := hma_len ▸ hiW
        obtain ⟨tw, R_f, htw, ⟨M_f, rfl⟩, hex_w⟩ := acrossFields1_exists (mid ++ [a_word]) hiW'
          (L := v.reverse.map some ++ none :: u_rev)
          (R := encodeFields [toks, []] ++ blanks M)
          (P := fun R_f => ∃ M_f, R_f = encodeFields [toks ++ pair, []] ++ blanks M_f)
          (Bnd := 6 * toks.length + 30)
          (fun hiEm => by
            obtain ⟨te, Me, hte, hexe⟩ := emitTokWork_exec pair hplen hiEm toks _ M
            exact ⟨te, _, hte, ⟨Me, rfl⟩, by rw [entry_of_pos (emitTokWork_len_pos pair)]; exact hexe⟩)
        rw [hma_len] at hex_w
        exact ⟨tw, _, htw, ⟨M_f, by simp [encodeFields_append, List.append_assoc]⟩, hex_w⟩)
    refine ⟨1 + ts, M', ?_, execComp s1 s2⟩
    simp only [fieldsCost_append, fieldsCost] at hts
    have := le_sq (x := S); dsimp only [S, n] at *; omega
  rcases hrel with ⟨hst6, hs6⟩ | ⟨h1, h5, hs_eq, hn_eq, hcur_eq, htoks_eq, hcur_zero⟩
  · -- Case A: error state `6`
    have hs_fin : s = ⟨6, by decide⟩ := Fin.ext hs6
    subst hs_fin
    have hts_eq : (tokStep st bit).1 = 6 := by simp [tokStep, hst6]
    cases bit
    · have s1 := Block.branch3_exec iBr (t := (u_rev, some false, v.map some ++ none :: R_in))
        (t' := (u_rev, some false, v.map some ++ none :: R_in)) rfl
      dsimp only [exits3_one] at s1; rw [entry_of_pos hposF] at s1
      obtain ⟨t, ht, hex⟩ := hnop false ⟨6, by decide⟩ iBrF s1
      exact ⟨⟨6, by decide⟩, toks, cur, t, M, ht, Or.inl ⟨hts_eq, rfl⟩, by omega, by omega, hex⟩
    · have s1 := Block.branch3_exec iBr (t := (u_rev, some true, v.map some ++ none :: R_in))
        (t' := (u_rev, some true, v.map some ++ none :: R_in)) rfl
      dsimp only [exits3_two] at s1; rw [entry_of_pos hposT] at s1
      obtain ⟨t, ht, hex⟩ := hnop true ⟨6, by decide⟩ iBrT s1
      exact ⟨⟨6, by decide⟩, toks, cur, t, M, ht, Or.inl ⟨hts_eq, rfl⟩, by omega, by omega, hex⟩
  · -- Case B: `1 ≤ st.1 ≤ 5`
    rcases st with ⟨ph, n', c_len, rev⟩
    dsimp only at h1 h5 hs_eq hn_eq hcur_eq htoks_eq hcur_zero
    subst hn_eq
    have hph_cases : ph = 1 ∨ ph = 2 ∨ ph = 3 ∨ ph = 4 ∨ ph = 5 := by omega
    rcases hph_cases with rfl | rfl | rfl | rfl | rfl
    · -- `ph = 1`
      have hs_fin : s = ⟨1, by decide⟩ := Fin.ext hs_eq
      subst hs_fin
      have hc0 : c_len = 0 := hcur_zero (by decide)
      subst hc0
      cases bit
      · have s1 := Block.branch3_exec iBr (t := (u_rev, some false, v.map some ++ none :: R_in))
          (t' := (u_rev, some false, v.map some ++ none :: R_in)) rfl
        dsimp only [exits3_one] at s1; rw [entry_of_pos hposF] at s1
        obtain ⟨t, ht, hex⟩ := hnop false ⟨2, by decide⟩ iBrF s1
        exact ⟨⟨2, by decide⟩, toks, cur, t, M, ht,
          Or.inr ⟨by simp [tokStep], by simp [tokStep], rfl, rfl, hcur_eq, htoks_eq, fun _ => rfl⟩,
          by omega, by omega, hex⟩
      · have s1 := Block.branch3_exec iBr (t := (u_rev, some true, v.map some ++ none :: R_in))
          (t' := (u_rev, some true, v.map some ++ none :: R_in)) rfl
        dsimp only [exits3_two] at s1; rw [entry_of_pos hposT] at s1
        obtain ⟨t, ht, hex⟩ := hnop true ⟨3, by decide⟩ iBrT s1
        exact ⟨⟨3, by decide⟩, toks, cur, t, M, ht,
          Or.inr ⟨by simp [tokStep], by simp [tokStep], rfl, rfl, hcur_eq, htoks_eq, fun _ => rfl⟩,
          by omega, by omega, hex⟩
    · -- `ph = 2`
      have hs_fin : s = ⟨2, by decide⟩ := Fin.ext hs_eq
      subst hs_fin
      have hc0 : c_len = 0 := hcur_zero (by decide)
      subst hc0
      have hcur_nil : cur = [] := by simpa using hcur_eq
      cases bit
      · have s1 := Block.branch3_exec iBr (t := (u_rev, some false, v.map some ++ none :: R_in))
          (t' := (u_rev, some false, v.map some ++ none :: R_in)) rfl
        dsimp only [exits3_one] at s1; rw [entry_of_pos hposF] at s1
        obtain ⟨t, M', ht, hex⟩ := hemit_step [false, false] rfl hcur_nil iBrF s1
        have htoks' : toks ++ [false, false] = true :: flatPairs (((0 :: rev).map (tokToOp a)).reverse) := by
          simp [htoks_eq, tokToOp, List.reverse_cons, flatPairs_append, flatPairs, List.append_assoc]
        exact ⟨⟨1, by decide⟩, toks ++ [false, false], [], t, M', ht,
          Or.inr ⟨by simp [tokStep], by simp [tokStep], rfl, rfl, rfl, htoks', fun _ => rfl⟩,
          by simp, by simp, hex⟩
      · have s1 := Block.branch3_exec iBr (t := (u_rev, some true, v.map some ++ none :: R_in))
          (t' := (u_rev, some true, v.map some ++ none :: R_in)) rfl
        dsimp only [exits3_two] at s1; rw [entry_of_pos hposT] at s1
        obtain ⟨t, M', ht, hex⟩ := hemit_step [false, true] rfl hcur_nil iBrT s1
        have htoks' : toks ++ [false, true] = true :: flatPairs (((1 :: rev).map (tokToOp a)).reverse) := by
          simp [htoks_eq, tokToOp, List.reverse_cons, flatPairs_append, flatPairs, List.append_assoc]
        exact ⟨⟨1, by decide⟩, toks ++ [false, true], [], t, M', ht,
          Or.inr ⟨by simp [tokStep], by simp [tokStep], rfl, rfl, rfl, htoks', fun _ => rfl⟩,
          by simp, by simp, hex⟩
    · -- `ph = 3`
      have hs_fin : s = ⟨3, by decide⟩ := Fin.ext hs_eq
      subst hs_fin
      have hc0 : c_len = 0 := hcur_zero (by decide)
      subst hc0
      cases bit
      · have hcur_nil : cur = [] := by simpa using hcur_eq
        have s1 := Block.branch3_exec iBr (t := (u_rev, some false, v.map some ++ none :: R_in))
          (t' := (u_rev, some false, v.map some ++ none :: R_in)) rfl
        dsimp only [exits3_one] at s1; rw [entry_of_pos hposF] at s1
        obtain ⟨t, M', ht, hex⟩ := hemit_step [true, true] rfl hcur_nil iBrF s1
        have htoks' : toks ++ [true, true] = true :: flatPairs (((2 :: rev).map (tokToOp a)).reverse) := by
          simp [htoks_eq, tokToOp, List.reverse_cons, flatPairs_append, flatPairs, List.append_assoc]
        exact ⟨⟨1, by decide⟩, toks ++ [true, true], [], t, M', ht,
          Or.inr ⟨by simp [tokStep], by simp [tokStep], rfl, rfl, rfl, htoks', fun _ => rfl⟩,
          by simp, by simp, hex⟩
      · have s1 := Block.branch3_exec iBr (t := (u_rev, some true, v.map some ++ none :: R_in))
          (t' := (u_rev, some true, v.map some ++ none :: R_in)) rfl
        dsimp only [exits3_two] at s1; rw [entry_of_pos hposT] at s1
        obtain ⟨t, ht, hex⟩ := hnop true ⟨4, by decide⟩ iBrT s1
        exact ⟨⟨4, by decide⟩, toks, cur, t, M, ht,
          Or.inr ⟨by simp [tokStep], by simp [tokStep], rfl, rfl, hcur_eq, htoks_eq, fun _ => rfl⟩,
          by omega, by omega, hex⟩
    · -- `ph = 4`
      have hs_fin : s = ⟨4, by decide⟩ := Fin.ext hs_eq
      subst hs_fin
      have hc0 : c_len = 0 := hcur_zero (by decide)
      subst hc0
      cases bit
      · have s1 := Block.branch3_exec iBr (t := (u_rev, some false, v.map some ++ none :: R_in))
          (t' := (u_rev, some false, v.map some ++ none :: R_in)) rfl
        dsimp only [exits3_one] at s1; rw [entry_of_pos hposF] at s1
        obtain ⟨t, ht, hex⟩ := hnop false ⟨6, by decide⟩ iBrF s1
        exact ⟨⟨6, by decide⟩, toks, cur, t, M, ht,
          Or.inl ⟨by simp [tokStep], rfl⟩, by omega, by omega, hex⟩
      · have s1 := Block.branch3_exec iBr (t := (u_rev, some true, v.map some ++ none :: R_in))
          (t' := (u_rev, some true, v.map some ++ none :: R_in)) rfl
        dsimp only [exits3_two] at s1; rw [entry_of_pos hposT] at s1
        obtain ⟨t, ht, hex⟩ := hnop true ⟨5, by decide⟩ iBrT s1
        exact ⟨⟨5, by decide⟩, toks, cur, t, M, ht,
          Or.inr ⟨by simp [tokStep], by simp [tokStep], rfl, rfl, hcur_eq, htoks_eq,
            fun hne => False.elim (hne rfl)⟩,
          by omega, by omega, hex⟩
    · -- `ph = 5`
      have hs_fin : s = ⟨5, by decide⟩ := Fin.ext hs_eq
      subst hs_fin
      subst hcur_eq
      cases bit
      · -- `bit = false`: variable lookup via `lookupVarWork`
        have s1 := Block.branch3_exec iBr (t := (u_rev, some false, v.map some ++ none :: R_in))
          (t' := (u_rev, some false, v.map some ++ none :: R_in)) rfl
        dsimp only [exits3_one] at s1
        rw [entry_of_pos hposF] at s1
        have hc_le : c_len ≤ N_b := by simpa using hcur_le
        have hN_lw : a_word.length + toks.length + c_len + 5 ≤ 3 * S := by
          dsimp only [S, n] at *; omega
        have hR1 : encodeFields mid ++ (encodeFields [a_word, toks, List.replicate c_len true] ++ blanks M) = R_in := by
          simp [R_in, encodeFields_append, List.append_assoc]
        by_cases hlt : c_len < a_word.length
        · obtain ⟨ts, R_out, hts, ⟨M', rfl⟩, s2⟩ := shuttleBit2_bound false (by simp) iBrF.retarget u_rev v
            (R := R_in)
            (P := fun R_out => ∃ M', R_out =
              encodeFields (mid ++ [a_word, toks ++ [a.testBit c_len, false], []]) ++ blanks M')
            (Bnd := 2 * fieldsCost mid + (270 * S ^ 2) + 1)
            (ei := 1)
            (fun hiA2 => by
              rw [← hR1]
              obtain ⟨ta2, R_f, hta2, ⟨M_f, rfl⟩, hexa2⟩ := acrossFields2_exists mid hiA2
                (L := v.reverse.map some ++ none :: u_rev)
                (R := encodeFields [a_word, toks, List.replicate c_len true] ++ blanks M)
                (P := fun R_f => ∃ M_f, R_f =
                  encodeFields [a_word, toks ++ [a.testBit c_len, false], []] ++ blanks M_f)
                (Bnd := 270 * S ^ 2)
                (ei := 1)
                (fun hiLw => by
                  obtain ⟨tlw, M_f, htlw, hexlw⟩ := lookupVarWork_exec hiLw a_word toks c_len _ M
                  simp only [hlt, ↓reduceIte] at hexlw
                  exact ⟨tlw, _, by have := sq_le_mul_sq hN_lw; omega, ⟨M_f, rfl⟩, hexlw⟩)
              rw [entry_of_pos (by len_pos)] at hexa2
              exact ⟨ta2, _, hta2, ⟨M_f, by simp [encodeFields_append, List.append_assoc]⟩, hexa2⟩)
          have htoks' : toks ++ [a.testBit c_len, false] =
              true :: flatPairs ((((c_len + 3) :: rev).map (tokToOp a)).reverse) := by
            simp [htoks_eq, tokToOp, List.reverse_cons, flatPairs_append, flatPairs, List.append_assoc]
          have hstep_le : 1 + ts ≤ 300 * S ^ 2 := by have := le_sq (x := S); dsimp only [S] at *; omega
          exact ⟨⟨1, by decide⟩, toks ++ [a.testBit c_len, false], [], 1 + ts, M', hstep_le,
            Or.inr ⟨by simp [tokStep, hlt, n], by simp [tokStep, hlt, n], by simp [tokStep, hlt, n],
              by simp [tokStep, hlt, n], by simp [tokStep, hlt, n], by simpa [tokStep, hlt, n] using htoks',
              fun _ => by simp [tokStep, hlt, n]⟩,
            by simp, by simp, execComp s1 s2⟩
        · obtain ⟨ts, R_out, hts, ⟨M', rfl⟩, s2⟩ := shuttleBit2_bound false (by simp) iBrF.retarget u_rev v
            (R := R_in)
            (P := fun R_out => ∃ M', R_out = encodeFields (mid ++ [a_word, toks, []]) ++ blanks M')
            (Bnd := 2 * fieldsCost mid + (270 * S ^ 2) + 1)
            (ei := 0)
            (fun hiA2 => by
              rw [← hR1]
              obtain ⟨ta2, R_f, hta2, ⟨M_f, rfl⟩, hexa2⟩ := acrossFields2_exists mid hiA2
                (L := v.reverse.map some ++ none :: u_rev)
                (R := encodeFields [a_word, toks, List.replicate c_len true] ++ blanks M)
                (P := fun R_f => ∃ M_f, R_f = encodeFields [a_word, toks, []] ++ blanks M_f)
                (Bnd := 270 * S ^ 2)
                (ei := 0)
                (fun hiLw => by
                  obtain ⟨tlw, M_f, htlw, hexlw⟩ := lookupVarWork_exec hiLw a_word toks c_len _ M
                  simp only [hlt, ↓reduceIte] at hexlw
                  exact ⟨tlw, _, by have := sq_le_mul_sq hN_lw; omega, ⟨M_f, rfl⟩, hexlw⟩)
              rw [entry_of_pos (by len_pos)] at hexa2
              exact ⟨ta2, _, hta2, ⟨M_f, by simp [encodeFields_append, List.append_assoc]⟩, hexa2⟩)
          have hstep_le : 1 + ts ≤ 300 * S ^ 2 := by have := le_sq (x := S); dsimp only [S] at *; omega
          exact ⟨⟨6, by decide⟩, toks, [], 1 + ts, M', hstep_le,
            Or.inl ⟨by simp [tokStep, hlt, n], rfl⟩,
            by simp, by omega, execComp s1 s2⟩
      · -- `bit = true`: append `[true]` to `cur`
        have s1 := Block.branch3_exec iBr (t := (u_rev, some true, v.map some ++ none :: R_in))
          (t' := (u_rev, some true, v.map some ++ none :: R_in)) rfl
        dsimp only [exits3_two] at s1
        rw [entry_of_pos hposT] at s1
        have hpre_c : (mid ++ [a_word, toks]).length = mid.length + 2 := by simp
        obtain ⟨ts, hts, s2⟩ := shuttleBit1_bound true iBrT.retarget u_rev v
          (R := R_in)
          (R' := encodeFields (mid ++ [a_word, toks, List.replicate (c_len + 1) true]) ++ blanks (M - 1))
          (Bnd := 2 * fieldsCost (mid ++ [a_word, toks]) + (2 * c_len + 7))
          (fun hiW => by
            have hiW' : Installed (acrossFields1 (mid ++ [a_word, toks]).length (appendConst [true])) p _ _ :=
              hpre_c ▸ hiW
            obtain ⟨tw, ht_w, hex_w⟩ := acrossFields1_bound (mid ++ [a_word, toks]) hiW'
              (L := v.reverse.map some ++ none :: u_rev)
              (R := encodeFields [List.replicate c_len true] ++ blanks M)
              (R' := encodeFields [List.replicate c_len true ++ [true]] ++ blanks (M - 1))
              (Bnd := 2 * c_len + 7)
              (fun hiAp => by
                obtain ⟨ta, hta, hexa⟩ := appendConst_exec [true] hiAp (List.replicate c_len true) _ M
                simp only [List.length_replicate, List.length_singleton] at hta hexa
                exact ⟨ta, by omega, hexa⟩)
            rw [hpre_c] at hex_w
            have hrep1 : List.replicate c_len true ++ [true] = List.replicate (c_len + 1) true := by
              rw [List.replicate_succ']
            rw [hrep1] at hex_w
            have hR1 : encodeFields (mid ++ [a_word, toks]) ++ (encodeFields [List.replicate c_len true] ++ blanks M) = R_in := by
              simp [R_in, encodeFields_append, List.append_assoc]
            have hR2 : encodeFields (mid ++ [a_word, toks]) ++
                (encodeFields [List.replicate (c_len + 1) true] ++ blanks (M - 1)) =
                encodeFields (mid ++ [a_word, toks, List.replicate (c_len + 1) true]) ++ blanks (M - 1) := by
              simp [encodeFields_append, List.append_assoc]
            rw [hR1, hR2] at hex_w
            exact ⟨tw, ht_w, hex_w⟩)
        have hstep_le : 1 + ts ≤ 300 * S ^ 2 := by
          have hc_le : c_len ≤ N_b := by simpa using hcur_le
          simp only [fieldsCost_append, fieldsCost] at hts
          have := le_sq (x := S); dsimp only [S, n] at *; omega
        exact ⟨⟨5, by decide⟩, toks, List.replicate (c_len + 1) true, 1 + ts, M - 1, hstep_le,
          Or.inr ⟨by simp [tokStep], by simp [tokStep], rfl, rfl, rfl, htoks_eq,
            fun hne => False.elim (hne rfl)⟩,
          by simp, by omega, execComp s1 s2⟩

attribute [irreducible] tokDfaStep

private theorem foldl_tokStep_phase0_loc (k m : Nat) (rest : Word) :
    (List.replicate k true ++ false :: rest).foldl tokStep (0, (m, (0, []))) =
      rest.foldl tokStep (1, (m + k, (0, []))) := by
  induction k generalizing m with
  | zero => simp [tokStep]
  | succ k ih => simpa [List.replicate_succ, tokStep, Nat.add_assoc, Nat.add_comm 1 k] using ih (m + 1)

private def tokScanBlock (k_mid : Nat) : Block 2 :=
  (Block.atom 2).seq
    ((dfaMachine (tokDfaStep k_mid)).retarget
      (fun s : Fin 7 => if s.val = 1 then (1 : Fin 2) else 0))

private theorem tokScanBlock_len_pos (k_mid : Nat) : 0 < (tokScanBlock k_mid).len := by len_pos

private theorem tokScanBlock_exec {p : Program} (mid : List Word)
    {base : Nat} {exits : Fin 2 → Nat}
    (h : Installed (tokScanBlock mid.length) p base exits)
    (body a_word : Word) (L : List Symbol) (M : Nat) :
    let xs := List.replicate a_word.length true ++ false :: body
    let a := PNP.BinaryCounter.value a_word
    let st_fin := tokenize xs
    let S := xs.length + fieldsCost mid + a_word.length + 10
    ∃ (toks_f cur_f : Word) (t : Nat) (M' : Nat),
      t ≤ 320 * S ^ 3 ∧
      cur_f.length ≤ xs.length ∧
      toks_f.length ≤ 2 * xs.length + 1 ∧
      (st_fin.1 = 1 →
        cur_f = [] ∧ toks_f = true :: flatPairs (st_fin.2.2.2.map (tokToOp a)).reverse) ∧
      Executes (step p)
        (base, L, none, encodeFields (xs :: (mid ++ [a_word, [true], []])) ++ blanks M)
        t
        (exits (if st_fin.1 = 1 then 1 else 0),
          L, none, encodeFields (xs :: (mid ++ [a_word, toks_f, cur_f])) ++ blanks M') := by
  dsimp only
  set n := a_word.length
  set xs := List.replicate n true ++ false :: body
  set a := PNP.BinaryCounter.value a_word
  set S := xs.length + fieldsCost mid + n + 10
  have hS10 : 10 ≤ S := by dsimp only [S]; omega
  unfold tokScanBlock at h
  have iEnt := sl h
  have iDfa := h.seq_right.retarget
  have hd_pos : 0 < (dfaMachine (tokDfaStep mid.length)).len :=
    dfaMachine_len_pos (tokDfaStep mid.length) (by decide) (tokDfaStep_len_pos _ _)
  set R_init := encodeFields (mid ++ [a_word, [true], []]) ++ blanks M
  set r0 := xs.map some ++ none :: R_init
  have e_ent := Block.atom_exec iEnt (t := (L, none, r0)) (t' := right (L, none, r0)) rfl
  have hret_pos : 0 < ((dfaMachine (tokDfaStep mid.length)).retarget
      (fun s : Fin 7 => if s.val = 1 then (1 : Fin 2) else 0)).len := hd_pos
  rw [exits1_app, entry_of_pos hret_pos] at e_ent
  dsimp only [Block.atom_len] at e_ent iDfa
  set bDfa := base + 1
  have iS0 := dfaMachine_part (tokDfaStep_len_pos mid.length) iDfa ⟨0, by decide⟩
  have hph0 : ∀ (k : Nat) (u_k : Word),
      k + body.length < xs.length →
      let v_rem := List.replicate k true ++ false :: body
      ∃ t0 ≤ (k + 1) * (2 * xs.length + 8),
        Executes (step p)
          (bDfa + dfaOffset (tokDfaStep mid.length) 0,
            u_k.reverse.map some ++ none :: L,
            (v_rem.map some ++ none :: R_init).head?.getD none,
            (v_rem.map some ++ none :: R_init).tail)
          t0
          (bDfa + dfaOffset (tokDfaStep mid.length) 1,
            (u_k ++ List.replicate k true ++ [false]).reverse.map some ++ none :: L,
            (body.map some ++ none :: R_init).head?.getD none,
            (body.map some ++ none :: R_init).tail) := by
    intro k
    induction k with
    | zero =>
        intro u_k hk
        dsimp only
        dsimp only [List.replicate_zero, List.nil_append, List.append_nil, List.map_cons,
          List.cons_append, List.head?_cons, Option.getD_some, List.tail_cons]
        obtain ⟨t0, ht0, s0⟩ := tokDfaStep_zero_exec mid.length iS0 false
          (u_k.reverse.map some ++ none :: L) body R_init
        have he1 : dfaExits (tokDfaStep mid.length) bDfa
            (fun i : Fin 7 => exits (if i.val = 1 then 1 else 0)) ⟨0, by decide⟩
            (if false then ⟨0, by decide⟩ else ⟨1, by decide⟩) =
            bDfa + dfaOffset (tokDfaStep mid.length) 1 := rfl
        rw [he1] at s0
        refine ⟨t0, by omega, ?_⟩
        simpa only [List.replicate_zero, List.append_nil, List.reverse_append, List.reverse_cons,
          List.reverse_nil, List.map_append, List.map_cons, List.map_nil, List.cons_append,
          List.nil_append, List.append_assoc, List.head?_cons, Option.getD_some, List.tail_cons] using s0
    | succ k ih =>
        intro u_k hk
        dsimp only
        set v_k := List.replicate k true ++ false :: body
        have hhd : ((List.replicate (k + 1) true ++ false :: body).map some ++ none :: R_init) =
            some true :: (v_k.map some ++ none :: R_init) := by
          simp [v_k, List.replicate_succ]
        rw [hhd]
        dsimp only [List.head?_cons, Option.getD_some, List.tail_cons]
        obtain ⟨t1, ht1, s1⟩ := tokDfaStep_zero_exec mid.length iS0 true
          (u_k.reverse.map some ++ none :: L) v_k R_init
        have he0 : dfaExits (tokDfaStep mid.length) bDfa
            (fun i : Fin 7 => exits (if i.val = 1 then 1 else 0)) ⟨0, by decide⟩
            (if true then ⟨0, by decide⟩ else ⟨1, by decide⟩) =
            bDfa + dfaOffset (tokDfaStep mid.length) 0 := rfl
        rw [he0] at s1
        have hul : (u_k ++ [true]).reverse.map some ++ none :: L =
            some true :: (u_k.reverse.map some ++ none :: L) := by simp
        rw [← hul] at s1
        obtain ⟨t2, ht2, s2⟩ := ih (u_k ++ [true]) (by omega)
        have hvk_len : v_k.length ≤ xs.length := by simp [v_k]; omega
        have ht1' : t1 ≤ 2 * xs.length + 8 := by omega
        refine ⟨t1 + t2, ?_, ?_⟩
        · calc t1 + t2 ≤ (2 * xs.length + 8) + (k + 1) * (2 * xs.length + 8) := Nat.add_le_add ht1' ht2
            _ = (k + 1 + 1) * (2 * xs.length + 8) := step_mul_zero (2 * xs.length + 8) (k + 1)
        · have hrep : u_k ++ [true] ++ List.replicate k true ++ [false] =
              u_k ++ List.replicate (k + 1) true ++ [false] := by
            simp [List.replicate_succ, List.append_assoc]
          rw [hrep] at s2
          exact execComp s1 s2
  obtain ⟨t_ph0, ht_ph0, e_ph0⟩ := hph0 n [] (by simp [xs])
  simp only [List.nil_append] at e_ph0
  have hbody : ∀ (v u : Word) (st : TokState) (s : Fin 7) (toks cur : Word) (Mc : Nat),
      u ++ v = xs →
      TokRel n a st s toks cur →
      cur.length ≤ u.length →
      toks.length ≤ 2 * u.length + 1 →
      let st_end := v.foldl tokStep st
      ∃ (s_end : Fin 7) (toks_f cur_f : Word) (tb : Nat) (Mf : Nat),
        tb ≤ (v.length + 1) * (300 * S ^ 2) ∧
        TokRel n a st_end s_end toks_f cur_f ∧
        cur_f.length ≤ xs.length ∧
        toks_f.length ≤ 2 * xs.length + 1 ∧
        Executes (step p)
          (bDfa + dfaOffset (tokDfaStep mid.length) s.val,
            u.reverse.map some ++ none :: L,
            (v.map some ++ none :: (encodeFields (mid ++ [a_word, toks, cur]) ++ blanks Mc)).head?.getD none,
            (v.map some ++ none :: (encodeFields (mid ++ [a_word, toks, cur]) ++ blanks Mc)).tail)
          tb
          (exits (if s_end.val = 1 then 1 else 0),
            L, none, encodeFields (xs :: (mid ++ [a_word, toks_f, cur_f])) ++ blanks Mf) := by
    intro v
    induction v with
    | nil =>
        intro u st s toks cur Mc huv hrel hcur htoks
        simp only [List.append_nil] at huv
        rw [huv] at hcur htoks ⊢
        dsimp only [List.foldl_nil, List.map_nil, List.nil_append, List.head?_cons,
          Option.getD_some, List.tail_cons]
        have iSs := dfaMachine_part (tokDfaStep_len_pos mid.length) iDfa s
        have sn := tokDfaStep_none_exec mid.length s iSs xs L
          (encodeFields (mid ++ [a_word, toks, cur]) ++ blanks Mc)
        have he7 : dfaExits (tokDfaStep mid.length) bDfa
            (fun i : Fin 7 => exits (if i.val = 1 then 1 else 0)) s ⟨7, by decide⟩ =
            exits (if s.val = 1 then 1 else 0) := rfl
        rw [he7] at sn
        have hlen_le : xs.length + 3 ≤ 1 * (300 * S ^ 2) := by
          have : xs.length ≤ S := by dsimp only [S]; omega
          have := le_sq (x := S); omega
        exact ⟨s, toks, cur, xs.length + 3, Mc, hlen_le, hrel, hcur, htoks,
          by simpa only [encodeFields_cons, List.map_nil, List.nil_append, List.cons_append,
            List.append_assoc, List.head?_cons, Option.getD_some, List.tail_cons] using sn⟩
    | cons bit v' ih =>
        intro u st s toks cur Mc huv hrel hcur htoks
        have hul_le : u.length + (bit :: v').length = xs.length := by
          rw [← huv, List.length_append]
        have iSs := dfaMachine_part (tokDfaStep_len_pos mid.length) iDfa s
        dsimp only [List.map_cons, List.cons_append, List.head?_cons, Option.getD_some, List.tail_cons]
        obtain ⟨s', toks', cur', t_step, M', ht_step, hrel', hcur', htoks', s_step⟩ :=
          tokDfaStep_body_exec mid a_word toks cur st s hrel iSs bit
            (u.reverse.map some ++ none :: L) v' Mc xs.length
            (by simp at hul_le; omega) (by omega) (by omega)
        dsimp only [dfaExits] at s_step
        simp only [s'.isLt, ↓reduceIte] at s_step
        have hul_rev : (u ++ [bit]).reverse.map some ++ none :: L =
            some bit :: (u.reverse.map some ++ none :: L) := by simp
        rw [← hul_rev] at s_step
        obtain ⟨s_end, toks_f, cur_f, t_rem, Mf, ht_rem, hrel_f, hcur_f, htoks_f, s_rem⟩ :=
          ih (u ++ [bit]) (tokStep st bit) s' toks' cur' M'
            (by simp [← huv, List.append_assoc])
            hrel'
            (by simp; omega)
            (by simp; omega)
        refine ⟨s_end, toks_f, cur_f, t_step + t_rem, Mf, ?_, hrel_f, hcur_f, htoks_f,
          execComp s_step s_rem⟩
        dsimp only [List.length_cons]
        calc t_step + t_rem
            ≤ 300 * S ^ 2 + (v'.length + 1) * (300 * S ^ 2) := Nat.add_le_add ht_step ht_rem
          _ = (v'.length + 1 + 1) * (300 * S ^ 2) := step_mul_zero (300 * S ^ 2) (v'.length + 1)
  have hrel_init : TokRel n a (1, (n, (0, []))) ⟨1, by decide⟩ [true] [] :=
    Or.inr ⟨by simp, by simp, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  obtain ⟨s_end, toks_f, cur_f, t_body, Mf, ht_body, hrel_f, hcur_f, htoks_f, e_body⟩ :=
    hbody body (List.replicate n true ++ [false]) (1, (n, (0, []))) ⟨1, by decide⟩ [true] [] M
      (by simp [xs, List.append_assoc])
      hrel_init
      (by simp)
      (by simp)
  have htok_xs : tokenize xs = body.foldl tokStep (1, (n, (0, []))) := by
    have h0 := foldl_tokStep_phase0_loc n 0 body
    simp only [Nat.zero_add] at h0
    exact h0
  rw [← htok_xs] at hrel_f
  have hs_iff : (s_end.val = 1) ↔ ((tokenize xs).1 = 1) := by
    rcases hrel_f with ⟨h6a, h6b⟩ | ⟨_, _, hs_eq, _, _, _, _⟩ <;> omega
  have hex_eq : (if s_end.val = 1 then (1 : Fin 2) else 0) =
      (if (tokenize xs).1 = 1 then 1 else 0) := by
    by_cases h1 : (tokenize xs).1 = 1
    · simp [h1, hs_iff.mpr h1]
    · have : s_end.val ≠ 1 := fun hs1 => h1 (hs_iff.mp hs1)
      simp [h1, this]
  rw [hex_eq] at e_body
  have hgood : (tokenize xs).1 = 1 →
      cur_f = [] ∧ toks_f = true :: flatPairs (((tokenize xs).2.2.2).map (tokToOp a)).reverse := by
    intro h1
    rcases hrel_f with ⟨h6, _⟩ | ⟨_, _, _, _, hcur_eq, htoks_eq, hcz⟩
    · omega
    · have hc0 : (tokenize xs).2.2.1 = 0 := hcz (by omega)
      exact ⟨by simpa [hc0] using hcur_eq, htoks_eq⟩
  have hd0 : bDfa + dfaOffset (tokDfaStep mid.length) 0 = bDfa := by simp [dfaOffset]
  rw [hd0] at e_ph0
  have hr0_eq : right (L, none, r0) =
      (([] : Word).reverse.map some ++ none :: L,
        ((List.replicate n true ++ false :: body).map some ++ none :: R_init).head?.getD none,
        ((List.replicate n true ++ false :: body).map some ++ none :: R_init).tail) := by
    simp [r0, xs, right]
  rw [hr0_eq] at e_ent
  have ht_tot : 1 + (t_ph0 + t_body) ≤ 320 * S ^ 3 := by
    have hnS : n ≤ S := by dsimp only [S]; omega
    have hxS : xs.length ≤ S := by dsimp only [S]; omega
    have hbS : body.length + 1 ≤ S := by dsimp only [S]; simp [xs]; omega
    have hph0_S : t_ph0 ≤ 4 * S ^ 2 := by
      have := mul_le_c_sq (a := n + 1) (b := 2 * xs.length + 8) (c := 4) (S := S) (by omega) (by omega)
      omega
    have hbody_S : t_body ≤ S * (300 * S ^ 2) := Nat.le_trans ht_body (Nat.mul_le_mul_right _ hbS)
    rw [mul_const_pow_succ 300 S 2] at hbody_S
    change t_body ≤ 300 * S ^ 3 at hbody_S
    have : S ^ 2 ≤ S ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
    have : 1 ≤ S ^ 3 := olp (by omega)
    omega
  refine ⟨toks_f, cur_f, 1 + (t_ph0 + t_body), Mf, ht_tot, hcur_f, htoks_f, hgood, ?_⟩
  simpa only [r0, R_init, encodeFields_cons, List.cons_append, List.append_assoc] using
    execComp e_ent (execComp e_ph0 e_body)

attribute [irreducible] tokScanBlock

private theorem acrossFields3_prop {p : Program} {B : Block 3} (ws : List Word)
    {base : Nat} {exits : Fin 3 → Nat}
    (h : Installed (acrossFields3 ws.length B) p base exits)
    {L R : List Symbol} {P : List Symbol → Prop} {Bnd : Nat} {ei : Fin 3}
    (hB : ∀ {bB eB}, Installed B p bB eB →
      ∃ t R', t ≤ Bnd ∧ P R' ∧
        Executes (step p) (bB, leftStack ws L, none, R) t (eB ei, leftStack ws L, none, R')) :
    ∃ t R', t ≤ 2 * fieldsCost ws + Bnd + 1 ∧ P R' ∧
      Executes (step p) (entry (acrossFields3 ws.length B) base exits, L, none, encodeFields ws ++ R)
        t (exits ei, L, none, encodeFields ws ++ R') := by
  have hL := sl h
  obtain ⟨hM, hC0, hC1, hC2⟩ := s3p h.seq_right
  have e1 := skipFieldsRight_exec ws hL L R
  obtain ⟨tB, R', htB, hP, e2⟩ := hB hM
  have hentM : entry (seq3 B
      (((Block.atom 3).seq (repSeq ws.length skipFieldLeft)).retarget (fun _ => 0))
      (((Block.atom 3).seq (repSeq ws.length skipFieldLeft)).retarget (fun _ => 1))
      (((Block.atom 3).seq (repSeq ws.length skipFieldLeft)).retarget (fun _ => 2)))
      (base + (repSeq ws.length skipFieldRight).len) exits =
      base + (repSeq ws.length skipFieldRight).len := by
    apply entry_of_pos; simp
  rw [exits1_app, hentM] at e1
  rw [acrossFields3, entry_seq, hentM]
  rcases ei with ⟨_ | _ | _, hlt⟩
  · have ea := Block.atom_exec (sl hC0.retarget)
      (t := (leftStack ws L, none, R')) (t' := (leftStack ws L, none, R')) rfl
    have e3 := skipFieldsLeft_exec ws hC0.retarget.seq_right L R'
    have he0 : (⟨0, hlt⟩ : Fin 3) = 0 := rfl
    rw [he0, exits3_zero, entry_of_pos (by len_pos)] at e2
    rw [he0]
    exact ⟨fieldsCost ws + (tB + (1 + fieldsCost ws)), R', by omega, hP,
      by simpa [entry, Nat.add_assoc] using execComp e1 (execComp e2 (execComp ea e3))⟩
  · have ea := Block.atom_exec (sl hC1.retarget)
      (t := (leftStack ws L, none, R')) (t' := (leftStack ws L, none, R')) rfl
    have e3 := skipFieldsLeft_exec ws hC1.retarget.seq_right L R'
    have he1 : (⟨1, hlt⟩ : Fin 3) = 1 := rfl
    rw [he1, exits3_one, entry_of_pos (by len_pos)] at e2
    rw [he1]
    exact ⟨fieldsCost ws + (tB + (1 + fieldsCost ws)), R', by omega, hP,
      by simpa [entry, Nat.add_assoc] using execComp e1 (execComp e2 (execComp ea e3))⟩
  · have ea := Block.atom_exec (sl hC2.retarget)
      (t := (leftStack ws L, none, R')) (t' := (leftStack ws L, none, R')) rfl
    have e3 := skipFieldsLeft_exec ws hC2.retarget.seq_right L R'
    have he2 : (⟨_ + 2, hlt⟩ : Fin 3) = 2 := by ext; simp; omega
    rw [he2, exits3_two, entry_of_pos (by len_pos)] at e2
    rw [he2]
    exact ⟨fieldsCost ws + (tB + (1 + fieldsCost ws)), R', by omega, hP,
      by simpa [entry, Nat.add_assoc] using execComp e1 (execComp e2 (execComp ea e3))⟩

/-- Verify whether `decodeFormula xs = some ⟨n, f⟩` and `f.eval a = true`
(under `xs = List.replicate a_word.length true ++ false :: body`, `a := value a_word`)
across `k_mid` intermediate tape fields `[xs] ++ mid ++ [a_word]`, preserving all fields
and wiping scratch to `blanks`:
- Exit `0`: malformed formula (`decodeFormula xs = none`),
- Exit `1`: well-formed formula evaluating to `false`,
- Exit `2`: well-formed formula evaluating to `true`. -/
def verifyFormulaBlock (k_mid : Nat) : Block 3 :=
  (acrossFields1 (k_mid + 2) pushEmptyField).seq
    ((acrossFields1 (k_mid + 2) (appendConst [true])).seq
      ((acrossFields1 (k_mid + 3) pushEmptyField).seq
        ((tokScanBlock k_mid).seq2
          ((acrossFields1 (k_mid + 2) (wipeFieldsRight 2)).retarget (fun _ => 0))
          (acrossFields3 (k_mid + 2) rpnEvalBlock))))

/-- `verifyFormulaBlock k_mid` has strictly positive length. -/
theorem verifyFormulaBlock_len_pos (k_mid : Nat) : 0 < (verifyFormulaBlock k_mid).len := by len_pos

/-- End-to-end execution specification of `verifyFormulaBlock mid.length`: parses and
evaluates `xs = 1^|a_word| ++ false :: body` under assignment `value a_word` across `mid`,
preserving all caller fields and wiping scratch to `blanks`, exiting via `optBoolExit`
(`0` = malformed, `1` = evaluates to `false`, `2` = evaluates to `true`) within cubic steps. -/
theorem verifyFormulaBlock_exec {p : Program} (mid : List Word)
    {base : Nat} {exits : Fin 3 → Nat}
    (h : Installed (verifyFormulaBlock mid.length) p base exits)
    (body a_word : Word) (L : List Symbol) (M : Nat) :
    let xs := List.replicate a_word.length true ++ false :: body
    let a := PNP.BinaryCounter.value a_word
    let outOpt : Option Bool :=
      match decodeFormula xs with
      | none => none
      | some ⟨_, f⟩ => some (f.eval (fun i => a.testBit i.val))
    let S := xs.length + fieldsCost mid + a_word.length + 10
    ∃ t M', t ≤ 500 * S ^ 3 ∧
      Executes (step p) (base, L, none, encodeFields (xs :: (mid ++ [a_word])) ++ blanks M)
        t (exits (optBoolExit outOpt), L, none, encodeFields (xs :: (mid ++ [a_word])) ++ blanks M') := by
  dsimp only
  set n := a_word.length
  set xs := List.replicate n true ++ false :: body
  set a := PNP.BinaryCounter.value a_word
  set S := xs.length + fieldsCost mid + n + 10
  have hS10 : 10 ≤ S := by dsimp only [S]; omega
  unfold verifyFormulaBlock at h
  have iP1 := sl h
  have iP2 := sl h.seq_right
  have iP3 := sl h.seq_right.seq_right
  obtain ⟨iScan, iBad, iRpn⟩ :=
    s2p h.seq_right.seq_right.seq_right
  set pre0 : List Word := xs :: (mid ++ [a_word])
  have hpre0_len : pre0.length = mid.length + 2 := by simp [pre0]
  obtain ⟨t1, M1, ht1, e1⟩ := pushField_k pre0 hpre0_len iP1 L M
  obtain ⟨t2, M2, ht2, e2⟩ := appendConst_k pre0 [] [true] hpre0_len iP2 L M1
  simp only [List.nil_append] at e2
  obtain ⟨t3, M3, ht3, e3⟩ := pushField_k (pre0 ++ [[true]]) (by simp [hpre0_len]) iP3 L M2
  rw [entry_of_pos (by len_pos), exits1_app, entry_seq, entry_of_pos (by len_pos)] at e1
  rw [entry_of_pos (by len_pos), exits1_app, entry_seq, entry_of_pos (by len_pos)] at e2
  rw [entry_of_pos (by len_pos), exits1_app, entry_of_pos (by len_pos)] at e3
  have hr3_eq : encodeFields ((pre0 ++ [[true]]) ++ [[]]) ++ blanks M3 =
      encodeFields (xs :: (mid ++ [a_word, [true], []])) ++ blanks M3 := by
    simp [pre0, List.append_assoc]
  rw [hr3_eq] at e3
  obtain ⟨toks_f, cur_f, t4, M4, ht4, hcur_f, htoks_f, hgood, e4⟩ :=
    tokScanBlock_exec mid iScan body a_word L M3
  have hxs_def : List.replicate a_word.length true ++ false :: body = xs := rfl
  rw [hxs_def] at ht4 hcur_f htoks_f e4 hgood
  have hS_def : xs.length + fieldsCost mid + a_word.length + 10 = S := rfl
  rw [hS_def] at ht4
  have hS3 : S ≤ S ^ 3 := le_pow_of_pos (by omega) (by decide)
  have hS2_3 : S ^ 2 ≤ S ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
  have ht123 : t1 + (t2 + t3) ≤ 20 * S := by
    simp only [pre0, fieldsCost_append, fieldsCost, List.length_nil, List.length_singleton] at ht1 ht2 ht3
    have : xs.length + fieldsCost mid + n + 10 = S := rfl
    omega
  have heval_eq := evalFormulaNat_eq xs a
  by_cases h1 : (tokenize xs).1 = 1
  · simp only [h1, ↓reduceIte, exits2_one] at e4
    rw [entry_of_pos (by len_pos)] at e4
    obtain ⟨rfl, htoks_eq⟩ := hgood h1
    set rps := ((tokenize xs).2.2.2).map (tokToOp a)
    have hrps_len : rps.length ≤ S := by
      have hfp : ∀ l : List (Bool × Bool), (flatPairs l).length = 2 * l.length := by
        intro l; induction l with | nil => rfl | cons _ l ih => simp [flatPairs, ih]; omega
      have htl : toks_f.length = 2 * rps.length + 1 := by
        simp [htoks_eq, rps, hfp]
      have : xs.length ≤ S := by dsimp only [S]; omega
      omega
    let r_rpn := rps.foldl evalRpnOp (true, [])
    let outRpn : Option Bool := if r_rpn.1 then (match r_rpn.2 with | [b] => some b | _ => none) else none
    have hiRpn' : Installed (acrossFields3 pre0.length rpnEvalBlock) p _ _ := hpre0_len ▸ iRpn
    obtain ⟨t5, R_out, ht5, ⟨M5, rfl⟩, e5⟩ := acrossFields3_prop pre0 hiRpn'
      (L := L)
      (R := encodeFields [true :: flatPairs rps.reverse, ([] : List Bool).reverse] ++ blanks M4)
      (P := fun R_out => ∃ M5, R_out = blanks M5)
      (Bnd := (rps.length + 1) * (40 * (rps.length + 0 + 2)))
      (ei := optBoolExit outRpn)
      (fun hiEv => by
        obtain ⟨tr, Mr, htr, hexr⟩ := rpnEvalBlock_exec hiEv rps [] (leftStack pre0 L) M4
        exact ⟨tr, blanks Mr, htr, ⟨Mr, rfl⟩, hexr⟩)
    rw [hpre0_len, entry_of_pos (by len_pos)] at e5
    have he4_eq : encodeFields (xs :: (mid ++ [a_word, toks_f, []])) ++ blanks M4 =
        encodeFields pre0 ++ (encodeFields [true :: flatPairs rps.reverse, ([] : List Bool).reverse] ++ blanks M4) := by
      simp [pre0, htoks_eq, rps, encodeFields_append, List.append_assoc]
    rw [he4_eq] at e4
    have hout_eq : outRpn = evalFormulaNat xs a := by
      have hr_eq : r_rpn = ((tokenize xs).2.2.2).foldl (rpnStep a) (true, []) :=
        foldl_evalRpnOp_map a _ _
      change (if r_rpn.1 then match r_rpn.2 with | [b] => some b | _ => none else none) =
        evalFormulaNat xs a
      unfold evalFormulaNat
      simp only [h1, ↓reduceIte]
      rw [← hr_eq]; rfl
    rw [hout_eq, heval_eq] at e5
    have ht5_le : t5 ≤ 150 * S ^ 2 := by
      have hfc_pre : fieldsCost pre0 ≤ 2 * S := by
        simp only [pre0, fieldsCost_append, fieldsCost]
        have : xs.length + fieldsCost mid + n + 10 = S := rfl
        omega
      have ht5m := mul_le_ab_sq (a := rps.length + 1) (b := 40 * (rps.length + 0 + 2))
        (c := 2) (d := 48) (S := S) (by omega) (by omega)
      have := le_sq (x := S); omega
    refine ⟨t1 + (t2 + (t3 + (t4 + t5))), M5, by omega, ?_⟩
    exact execComp e1 (execComp e2 (execComp e3 (execComp e4 e5)))
  · simp only [h1, ↓reduceIte, exits2_zero] at e4
    rw [entry_of_pos (by len_pos)] at e4
    have hiBad' : Installed (acrossFields1 pre0.length (wipeFieldsRight 2)) p _ _ :=
      hpre0_len ▸ iBad.retarget
    obtain ⟨t5, R_out, ht5, ⟨M5, rfl⟩, e5⟩ := acrossFields1_exists pre0 hiBad'
      (L := L)
      (R := encodeFields [toks_f, cur_f] ++ blanks M4)
      (P := fun R_out => ∃ M5, R_out = blanks M5)
      (Bnd := 3 * fieldsCost [toks_f, cur_f])
      (fun hiWf => by
        obtain ⟨tw, Mw, htw, hexw⟩ := wipeFieldsRight_exec [toks_f, cur_f] hiWf (leftStack pre0 L) M4
        exact ⟨tw, blanks Mw, htw, ⟨Mw, rfl⟩, hexw⟩)
    rw [hpre0_len, entry_of_pos (by len_pos)] at e5
    have he4_eq : encodeFields (xs :: (mid ++ [a_word, toks_f, cur_f])) ++ blanks M4 =
        encodeFields pre0 ++ (encodeFields [toks_f, cur_f] ++ blanks M4) := by
      simp [pre0, encodeFields_append, List.append_assoc]
    rw [he4_eq] at e4
    have hex0 : (0 : Fin 3) = optBoolExit (evalFormulaNat xs a) := by
      simp [evalFormulaNat, h1, optBoolExit]
    rw [hex0, heval_eq] at e5
    have ht5_le : t5 ≤ 30 * S := by
      simp only [pre0, fieldsCost_append, fieldsCost] at ht5
      have : xs.length + fieldsCost mid + n + 10 = S := rfl
      omega
    refine ⟨t1 + (t2 + (t3 + (t4 + t5))), M5, by omega, ?_⟩
    exact execComp e1 (execComp e2 (execComp e3 (execComp e4 e5)))

attribute [irreducible] verifyFormulaBlock

/-! ### Self-Reduction Trial, Bit-Supplier Trial, Stage Dovetailing, and Search Machines -/

/-- Reading bit `i` of `BinaryCounter.value (List.ofFn g)` recovers `g i` for every
assignment `g : Assignment n`. -/
theorem list_ofFn_testBit_eq {n : Nat} (g : Assignment n) :
    (fun i : Fin n => (PNP.BinaryCounter.value (List.ofFn g)).testBit i.val) = g := by
  funext i
  have hlen : (List.ofFn g).length = n := List.length_ofFn
  rw [value_testBit_eq_getElem (List.ofFn g) i.val (by rw [hlen]; exact i.isLt)]
  simp

/-- Loop combinator turning a 3-exit block `body` into a 2-exit block by wiring exit
`2` back to `base`. -/
def loop2 (body : Block 3) : Block 2 :=
  ⟨body.len, fun base exits => body.rows base (exits3 (exits 0) (exits 1) base),
    fun _ _ => body.rows_length _ _⟩

/-- `(loop2 body).len = body.len`. -/
@[simp] theorem loop2_len (body : Block 3) : (loop2 body).len = body.len := rfl
private theorem loop2_len_pos {body : Block 3} (h : 0 < body.len) : 0 < (loop2 body).len := h

/-- Extracts an `Installed` witness for `body` with exit `2` looped to `base` from
`Installed (loop2 body) p base exits`. -/
theorem loop2_body {body : Block 3} {p : Program} {base : Nat} {exits : Fin 2 → Nat}
    (_hpos : 0 < body.len) (h : Installed (loop2 body) p base exits) :
    Installed body p base (exits3 (exits 0) (exits 1) base) :=
  ⟨fun
    | ⟨0, _⟩ => h.1 0
    | ⟨1, _⟩ => h.1 1
    | ⟨_ + 2, _⟩ => by simp only [exits3]; have := h.2.1; simp [loop2] at this; omega,
    h.2.1, h.2.2⟩

/-- Run `inner : Block 1` (starting at field `0`) `U` times using a `unaryWheel` of width `U`
located at field index `pre.length`. -/
def runWheelAt (k_pre : Nat) (inner : Block 1) : Block 1 :=
  Block.loop ((acrossFields2 k_pre unaryWheel).seq2
    (Block.nop.retarget (fun _ => 0))
    (inner.retarget (fun _ => 1)))

/-- `runWheelAt k_pre inner` has strictly positive length. -/
@[simp] theorem runWheelAt_len_pos (k_pre : Nat) (inner : Block 1) : 0 < (runWheelAt k_pre inner).len := by len_pos

/-- Execution bound for `runWheelAt pre.length inner`: iterates `inner` `U` times
driven by the wheel at field `pre.length`, advancing `Rel 0` to `Rel U` and restoring the wheel
to `1^U`. -/
theorem runWheelAt_exec {p : Program} {inner : Block 1} (hw_pos : 0 < inner.len)
    (pre : List Word) (U : Nat) (Rel : Nat → List Symbol → Prop) (Bnd : Nat)
    (hinner : ∀ (idx : Nat) {bI eI : _}, idx < U → Installed inner p bI eI →
      ∀ (w_st : Word) (R_in : List Symbol), w_st.length = U → Rel idx R_in →
        ∃ t_i R_out, t_i ≤ Bnd ∧ Rel (idx + 1) R_out ∧
          Executes (step p)
            (bI, [], none, encodeFields pre ++ (w_st.map some ++ none :: R_in))
            t_i
            (eI 0, [], none, encodeFields pre ++ (w_st.map some ++ none :: R_out)))
    {base : Nat} {exits : Fin 1 → Nat} (h : Installed (runWheelAt pre.length inner) p base exits)
    (R₀ : List Symbol) (hR₀ : Rel 0 R₀) :
    let stepCap := 2 * fieldsCost pre + (3 * U + 4) + 1 + Bnd
    ∃ t R_f, t ≤ (U + 1) * stepCap ∧ Rel U R_f ∧
      Executes (step p) (base, [], none, encodeFields pre ++ (encodeFields [List.replicate U true] ++ R₀))
        t (exits 0, [], none, encodeFields pre ++ (encodeFields [List.replicate U true] ++ R_f)) := by
  dsimp only
  set stepCap := 2 * fieldsCost pre + (3 * U + 4) + 1 + Bnd
  obtain ⟨iAc, _, iIn⟩ := (h.loop (by simp [runWheelAt])).seq2_parts
    (Or.inl (by decide)) (Or.inl (by decide))
  have hloop : ∀ (k j : Nat) (R_cur : List Symbol), j + k = U → Rel j R_cur →
      ∃ t R_f, t ≤ k * stepCap + (2 * fieldsCost pre + (3 * U + 4) + 1) ∧ Rel U R_f ∧
        Executes (step p)
          (base, [], none,
            encodeFields pre ++ ((List.replicate j false ++ List.replicate k true).map some ++ none :: R_cur))
          t
          (exits 0, [], none,
            encodeFields pre ++ ((List.replicate U true).map some ++ none :: R_f)) := by
    intro k
    induction k with
    | zero =>
        intro j R_cur hjk hRj
        have hj : j = U := by omega
        subst j
        have s0 := acrossFields2_exec pre iAc (L := [])
          (R := (List.replicate U false).map some ++ none :: R_cur)
          (R' := (List.replicate U true).map some ++ none :: R_cur)
          (t := 3 * U + 4) (ei := 0)
          (fun hiW => (unaryWheel_exec hiW U 0 (leftStack pre []) R_cur).1 rfl)
        rw [entry_of_pos (by len_pos)] at s0
        have he0 : exits2 (entry (Block.nop.retarget (fun _ => (0 : Fin 2)))
            (base + (acrossFields2 pre.length unaryWheel).len) (exits2 (exits 0) base))
            (entry (inner.retarget (fun _ => 1))
              (base + (acrossFields2 pre.length unaryWheel).len +
                (Block.nop.retarget (fun _ => (0 : Fin 2))).len) (exits2 (exits 0) base)) 0 =
            exits 0 := rfl
        rw [he0] at s0
        exact ⟨2 * fieldsCost pre + (3 * U + 4) + 1, R_cur, by omega, hRj,
          by simpa only [List.replicate_zero, List.append_nil] using s0⟩
    | succ k' ih =>
        intro j R_cur hjk hRj
        set w_in := List.replicate j false ++ List.replicate (k' + 1) true
        set w_nx := List.replicate (j + 1) false ++ List.replicate k' true
        have s1 := acrossFields2_exec pre iAc (L := [])
          (R := w_in.map some ++ none :: R_cur)
          (R' := w_nx.map some ++ none :: R_cur)
          (t := 2 * j + 5) (ei := 1)
          (fun hiW => (unaryWheel_exec hiW j (k' + 1) (leftStack pre []) R_cur).2 k' rfl)
        rw [entry_of_pos (by len_pos), exits2_one, entry_of_pos (by len_pos)] at s1
        obtain ⟨ti, R_nx, hti, hRnx, s2⟩ :=
          hinner j (by omega) iIn.retarget w_nx R_cur (by simp [w_nx]; omega) hRj
        dsimp only [exits2_one] at s2
        obtain ⟨t_rem, R_f, ht_rem, hRf, s_rem⟩ := ih (j + 1) R_nx (by omega) hRnx
        have hstep : (2 * fieldsCost pre + (2 * j + 5) + 1) + ti ≤ stepCap := by
          dsimp only [stepCap]; omega
        refine ⟨((2 * fieldsCost pre + (2 * j + 5) + 1) + ti) + t_rem, R_f, ?_, hRf,
          execComp (execComp s1 s2) s_rem⟩
        calc ((2 * fieldsCost pre + (2 * j + 5) + 1) + ti) + t_rem
            ≤ stepCap + (k' * stepCap + (2 * fieldsCost pre + (3 * U + 4) + 1)) :=
              Nat.add_le_add hstep ht_rem
          _ = (k' + 1) * stepCap + (2 * fieldsCost pre + (3 * U + 4) + 1) := step_mul_add stepCap k' _
  obtain ⟨t, R_f, ht, hRf, hex⟩ := hloop U 0 R₀ (by omega) hR₀
  refine ⟨t, R_f, ?_, hRf, by simpa only [List.replicate_zero, List.nil_append, encodeFields_cons,
    encodeFields_nil, List.append_nil, List.cons_append, List.append_assoc] using hex⟩
  have h0 : 2 * fieldsCost pre + (3 * U + 4) + 1 ≤ stepCap := by dsimp only [stepCap]; omega
  calc t ≤ U * stepCap + stepCap := by omega
    _ = (U + 1) * stepCap := (Nat.succ_mul U stepCap).symm

/-- Early-exiting wheel loop (`Block 2`): runs `inner : Block 2` for `idx = 0 .. U - 1`.
- If `inner` exits `1` at any `idx < U`, `runWheelAt2` immediately exits `1` (preserving the post-`inner` tape `td`).
- If `inner` exits `0` for all `idx < U`, `runWheelAt2` resets the wheel to `1^U` and exits `0`. -/
def runWheelAt2 (k_pre : Nat) (inner : Block 2) : Block 2 :=
  loop2 ((acrossFields2 k_pre unaryWheel).seq2
    (Block.nop.retarget (fun _ => 0))
    (inner.retarget (fun | ⟨0, _⟩ => ⟨2, by decide⟩ | ⟨_ + 1, _⟩ => 1)))

/-- `runWheelAt2 k_pre inner` has strictly positive length. -/
@[simp] theorem runWheelAt2_len_pos (k_pre : Nat) (inner : Block 2) : 0 < (runWheelAt2 k_pre inner).len := by len_pos

/-- All-zero branch lemma for `runWheelAt2`: if `inner` takes exit `0` at every
`idx < U`, advancing `Rel idx` to `Rel (idx + 1)`, then `runWheelAt2` resets the wheel to `1^U`
and exits `0` with `Rel U`. -/
theorem runWheelAt2_all_zero {p : Program} {inner : Block 2} (hw_pos : 0 < inner.len)
    (pre : List Word) (U : Nat) (Rel : Nat → List Symbol → Prop) (Bnd : Nat)
    (hinner : ∀ (idx : Nat) {bI eI : _}, idx < U → Installed inner p bI eI →
      ∀ (w_st : Word) (R_in : List Symbol), w_st.length = U → Rel idx R_in →
        ∃ t_i R_out, t_i ≤ Bnd ∧ Rel (idx + 1) R_out ∧
          Executes (step p)
            (bI, [], none, encodeFields pre ++ (w_st.map some ++ none :: R_in))
            t_i
            (eI 0, [], none, encodeFields pre ++ (w_st.map some ++ none :: R_out)))
    {base : Nat} {exits : Fin 2 → Nat} (h : Installed (runWheelAt2 pre.length inner) p base exits)
    (R₀ : List Symbol) (hR₀ : Rel 0 R₀) :
    let stepCap := 2 * fieldsCost pre + (3 * U + 4) + 1 + Bnd
    ∃ t R_f, t ≤ (U + 1) * stepCap ∧ Rel U R_f ∧
      Executes (step p) (base, [], none, encodeFields pre ++ (encodeFields [List.replicate U true] ++ R₀))
        t (exits 0, [], none, encodeFields pre ++ (encodeFields [List.replicate U true] ++ R_f)) := by
  dsimp only
  set stepCap := 2 * fieldsCost pre + (3 * U + 4) + 1 + Bnd
  have hbody := loop2_body (by simp) h
  obtain ⟨iAc, _, iIn⟩ := s2p hbody
  have hloop : ∀ (k j : Nat) (R_cur : List Symbol), j + k = U → Rel j R_cur →
      ∃ t R_f, t ≤ k * stepCap + (2 * fieldsCost pre + (3 * U + 4) + 1) ∧ Rel U R_f ∧
        Executes (step p)
          (base, [], none,
            encodeFields pre ++ ((List.replicate j false ++ List.replicate k true).map some ++ none :: R_cur))
          t
          (exits 0, [], none,
            encodeFields pre ++ ((List.replicate U true).map some ++ none :: R_f)) := by
    intro k
    induction k with
    | zero =>
        intro j R_cur hjk hRj
        have hj : j = U := by omega
        subst j
        have s0 := acrossFields2_exec pre iAc (L := [])
          (R := (List.replicate U false).map some ++ none :: R_cur)
          (R' := (List.replicate U true).map some ++ none :: R_cur)
          (t := 3 * U + 4) (ei := 0)
          (fun hiW => (unaryWheel_exec hiW U 0 (leftStack pre []) R_cur).1 rfl)
        rw [entry_of_pos (by len_pos)] at s0
        have he0 : exits2 (entry (Block.nop.retarget (fun _ => (0 : Fin 3)))
            (base + (acrossFields2 pre.length unaryWheel).len) (exits3 (exits 0) (exits 1) base))
            (entry (inner.retarget (fun | ⟨0, _⟩ => ⟨2, by decide⟩ | ⟨_ + 1, _⟩ => 1))
              (base + (acrossFields2 pre.length unaryWheel).len +
                (Block.nop.retarget (fun _ => (0 : Fin 3))).len) (exits3 (exits 0) (exits 1) base)) 0 =
            exits 0 := rfl
        rw [he0] at s0
        exact ⟨2 * fieldsCost pre + (3 * U + 4) + 1, R_cur, by omega, hRj,
          by simpa only [List.replicate_zero, List.append_nil] using s0⟩
    | succ k' ih =>
        intro j R_cur hjk hRj
        set w_in := List.replicate j false ++ List.replicate (k' + 1) true
        set w_nx := List.replicate (j + 1) false ++ List.replicate k' true
        have s1 := acrossFields2_exec pre iAc (L := [])
          (R := w_in.map some ++ none :: R_cur)
          (R' := w_nx.map some ++ none :: R_cur)
          (t := 2 * j + 5) (ei := 1)
          (fun hiW => (unaryWheel_exec hiW j (k' + 1) (leftStack pre []) R_cur).2 k' rfl)
        rw [entry_of_pos (by len_pos), exits2_one, entry_of_pos (by len_pos)] at s1
        obtain ⟨ti, R_nx, hti, hRnx, s2⟩ :=
          hinner j (by omega) iIn.retarget w_nx R_cur (by simp [w_nx]; omega) hRj
        dsimp only [exits3_two] at s2
        obtain ⟨t_rem, R_f, ht_rem, hRf, s_rem⟩ := ih (j + 1) R_nx (by omega) hRnx
        have hstep : (2 * fieldsCost pre + (2 * j + 5) + 1) + ti ≤ stepCap := by
          dsimp only [stepCap]; omega
        refine ⟨((2 * fieldsCost pre + (2 * j + 5) + 1) + ti) + t_rem, R_f, ?_, hRf,
          execComp (execComp s1 s2) s_rem⟩
        calc ((2 * fieldsCost pre + (2 * j + 5) + 1) + ti) + t_rem
            ≤ stepCap + (k' * stepCap + (2 * fieldsCost pre + (3 * U + 4) + 1)) :=
              Nat.add_le_add hstep ht_rem
          _ = (k' + 1) * stepCap + (2 * fieldsCost pre + (3 * U + 4) + 1) := step_mul_add stepCap k' _
  obtain ⟨t, R_f, ht, hRf, hex⟩ := hloop U 0 R₀ (by omega) hR₀
  refine ⟨t, R_f, ?_, hRf, by simpa only [List.replicate_zero, List.nil_append, encodeFields_cons,
    encodeFields_nil, List.append_nil, List.cons_append, List.append_assoc] using hex⟩
  have h0 : 2 * fieldsCost pre + (3 * U + 4) + 1 ≤ stepCap := by dsimp only [stepCap]; omega
  calc t ≤ U * stepCap + stepCap := by omega
    _ = (U + 1) * stepCap := (Nat.succ_mul U stepCap).symm

/-- Dichotomy execution lemma for `runWheelAt2`: given that at every `idx < U`, `inner` EITHER
exits `1` (satisfying `Good`) OR exits `0` advancing `Rel idx` to `Rel (idx + 1)`, AND if `Target idx`
holds for some `target < U` then `inner` MUST exit `1` at `target`, then `runWheelAt2` either exits `1`
satisfying `Good` within `(U + 1) * stepCap` steps, OR (only when no `target < U` triggers!) exits `0`
satisfying `Rel U`. -/
theorem runWheelAt2_dichotomy {p : Program} {inner : Block 2} (hw_pos : 0 < inner.len)
    (pre : List Word) (U : Nat) (Rel : Nat → List Symbol → Prop) (Good : TapeData → Prop) (Bnd : Nat)
    (hinner : ∀ (idx : Nat) {bI eI : _}, idx < U → Installed inner p bI eI →
      ∀ (w_st : Word) (R_in : List Symbol), w_st.length = U → Rel idx R_in →
        (∃ t_i td_ok, t_i ≤ Bnd ∧ Good td_ok ∧
          Executes (step p) (bI, [], none, encodeFields pre ++ (w_st.map some ++ none :: R_in))
            t_i (eI 1, td_ok)) ∨
        (∃ t_i R_out, t_i ≤ Bnd ∧ Rel (idx + 1) R_out ∧
          Executes (step p) (bI, [], none, encodeFields pre ++ (w_st.map some ++ none :: R_in))
            t_i (eI 0, [], none, encodeFields pre ++ (w_st.map some ++ none :: R_out))))
    {base : Nat} {exits : Fin 2 → Nat} (h : Installed (runWheelAt2 pre.length inner) p base exits)
    (R₀ : List Symbol) (hR₀ : Rel 0 R₀) :
    let stepCap := 2 * fieldsCost pre + (3 * U + 4) + 1 + Bnd
    (∃ t td_ok, t ≤ (U + 1) * stepCap ∧ Good td_ok ∧
      Executes (step p) (base, [], none, encodeFields pre ++ (encodeFields [List.replicate U true] ++ R₀))
        t (exits 1, td_ok)) ∨
    (∃ t R_f, t ≤ (U + 1) * stepCap ∧ Rel U R_f ∧
      Executes (step p) (base, [], none, encodeFields pre ++ (encodeFields [List.replicate U true] ++ R₀))
        t (exits 0, [], none, encodeFields pre ++ (encodeFields [List.replicate U true] ++ R_f))) := by
  dsimp only
  set stepCap := 2 * fieldsCost pre + (3 * U + 4) + 1 + Bnd
  have hbody := loop2_body (by simp) h
  obtain ⟨iAc, _, iIn⟩ := s2p hbody
  have hloop : ∀ (k j : Nat) (R_cur : List Symbol), j + k = U → Rel j R_cur →
      (∃ t td_ok, t ≤ k * stepCap + (2 * fieldsCost pre + (3 * U + 4) + 1) ∧ Good td_ok ∧
        Executes (step p)
          (base, [], none,
            encodeFields pre ++ ((List.replicate j false ++ List.replicate k true).map some ++ none :: R_cur))
          t (exits 1, td_ok)) ∨
      (∃ t R_f, t ≤ k * stepCap + (2 * fieldsCost pre + (3 * U + 4) + 1) ∧ Rel U R_f ∧
        Executes (step p)
          (base, [], none,
            encodeFields pre ++ ((List.replicate j false ++ List.replicate k true).map some ++ none :: R_cur))
          t
          (exits 0, [], none,
            encodeFields pre ++ ((List.replicate U true).map some ++ none :: R_f))) := by
    intro k
    induction k with
    | zero =>
        intro j R_cur hjk hRj
        have hj : j = U := by omega
        subst j
        right
        have s0 := acrossFields2_exec pre iAc (L := [])
          (R := (List.replicate U false).map some ++ none :: R_cur)
          (R' := (List.replicate U true).map some ++ none :: R_cur)
          (t := 3 * U + 4) (ei := 0)
          (fun hiW => (unaryWheel_exec hiW U 0 (leftStack pre []) R_cur).1 rfl)
        rw [entry_of_pos (by len_pos)] at s0
        have he0 : exits2 (entry (Block.nop.retarget (fun _ => (0 : Fin 3)))
            (base + (acrossFields2 pre.length unaryWheel).len) (exits3 (exits 0) (exits 1) base))
            (entry (inner.retarget (fun | ⟨0, _⟩ => ⟨2, by decide⟩ | ⟨_ + 1, _⟩ => 1))
              (base + (acrossFields2 pre.length unaryWheel).len +
                (Block.nop.retarget (fun _ => (0 : Fin 3))).len) (exits3 (exits 0) (exits 1) base)) 0 =
            exits 0 := rfl
        rw [he0] at s0
        exact ⟨2 * fieldsCost pre + (3 * U + 4) + 1, R_cur, by omega, hRj,
          by simpa only [List.replicate_zero, List.append_nil] using s0⟩
    | succ k' ih =>
        intro j R_cur hjk hRj
        set w_in := List.replicate j false ++ List.replicate (k' + 1) true
        set w_nx := List.replicate (j + 1) false ++ List.replicate k' true
        have s1 := acrossFields2_exec pre iAc (L := [])
          (R := w_in.map some ++ none :: R_cur)
          (R' := w_nx.map some ++ none :: R_cur)
          (t := 2 * j + 5) (ei := 1)
          (fun hiW => (unaryWheel_exec hiW j (k' + 1) (leftStack pre []) R_cur).2 k' rfl)
        rw [entry_of_pos (by len_pos), exits2_one, entry_of_pos (by len_pos)] at s1
        rcases hinner j (by omega) iIn.retarget w_nx R_cur (by simp [w_nx]; omega) hRj with
          ⟨ti, td_ok, hti, hok, s2⟩ | ⟨ti, R_nx, hti, hRnx, s2⟩
        · left
          dsimp only [exits3_one] at s2
          have hstep : (2 * fieldsCost pre + (2 * j + 5) + 1) + ti ≤ stepCap := by
            dsimp only [stepCap]; omega
          refine ⟨(2 * fieldsCost pre + (2 * j + 5) + 1) + ti, td_ok, ?_, hok, execComp s1 s2⟩
          calc (2 * fieldsCost pre + (2 * j + 5) + 1) + ti
              ≤ stepCap := hstep
            _ ≤ (k' + 1) * stepCap + (2 * fieldsCost pre + (3 * U + 4) + 1) := by
              rw [Nat.succ_mul]; omega
        · dsimp only [exits3_two] at s2
          have hstep : (2 * fieldsCost pre + (2 * j + 5) + 1) + ti ≤ stepCap := by
            dsimp only [stepCap]; omega
          rcases ih (j + 1) R_nx (by omega) hRnx with
            ⟨t_rem, td_ok, ht_rem, hok, s_rem⟩ | ⟨t_rem, R_f, ht_rem, hRf, s_rem⟩
          · left
            refine ⟨((2 * fieldsCost pre + (2 * j + 5) + 1) + ti) + t_rem, td_ok, ?_, hok,
              execComp (execComp s1 s2) s_rem⟩
            calc ((2 * fieldsCost pre + (2 * j + 5) + 1) + ti) + t_rem
                ≤ stepCap + (k' * stepCap + (2 * fieldsCost pre + (3 * U + 4) + 1)) :=
                  Nat.add_le_add hstep ht_rem
              _ = (k' + 1) * stepCap + (2 * fieldsCost pre + (3 * U + 4) + 1) := step_mul_add stepCap k' _
          · right
            refine ⟨((2 * fieldsCost pre + (2 * j + 5) + 1) + ti) + t_rem, R_f, ?_, hRf,
              execComp (execComp s1 s2) s_rem⟩
            calc ((2 * fieldsCost pre + (2 * j + 5) + 1) + ti) + t_rem
                ≤ stepCap + (k' * stepCap + (2 * fieldsCost pre + (3 * U + 4) + 1)) :=
                  Nat.add_le_add hstep ht_rem
              _ = (k' + 1) * stepCap + (2 * fieldsCost pre + (3 * U + 4) + 1) := step_mul_add stepCap k' _
  have h0 : 2 * fieldsCost pre + (3 * U + 4) + 1 ≤ stepCap := by dsimp only [stepCap]; omega
  rcases hloop U 0 R₀ (by omega) hR₀ with ⟨t, td_ok, ht, hok, hex⟩ | ⟨t, R_f, ht, hRf, hex⟩
  · left
    refine ⟨t, td_ok, by calc t ≤ U * stepCap + stepCap := by omega
      _ = (U + 1) * stepCap := (Nat.succ_mul U stepCap).symm, hok,
      by simpa only [List.replicate_zero, List.nil_append, encodeFields_cons,
        encodeFields_nil, List.append_nil, List.cons_append, List.append_assoc] using hex⟩
  · right
    refine ⟨t, R_f, by calc t ≤ U * stepCap + stepCap := by omega
      _ = (U + 1) * stepCap := (Nat.succ_mul U stepCap).symm, hRf,
      by simpa only [List.replicate_zero, List.nil_append, encodeFields_cons,
        encodeFields_nil, List.append_nil, List.cons_append, List.append_assoc] using hex⟩

/-- Scan `bs` left-to-right and transform `encodeFields [bs, q] ++ blanks M` into
`encodeFields [bs, bs.foldl (fun u b => restrictWord b u) q] ++ blanks M'`. -/
def applyRestrictListBlock : Block 1 :=
  (Block.atom 2).seq
    ((Block.loop (seq3 (Block.branch3 (0, 3) (1, 4) (2, 5))
      (Block.nop.retarget (fun _ => 0))
      ((shuttleBit1 false (restrictQueryBlock false)).retarget (fun _ => 1))
      ((shuttleBit1 true (restrictQueryBlock true)).retarget (fun _ => 1)))).seq
      skipFieldLeft)

/-- `applyRestrictListBlock` has strictly positive length. -/
theorem applyRestrictListBlock_len_pos : 0 < applyRestrictListBlock.len := by len_pos

/-- Applying a sequence `bs` of restrictions increases `q.length` by at most
`2 * bs.length`. -/
theorem foldl_restrictWord_length_le (bs : Word) (q : Word) :
    (bs.foldl (fun u b => restrictWord b u) q).length ≤ q.length + 2 * bs.length := by
  induction bs generalizing q with
  | nil => simp
  | cons b bs ih =>
      dsimp only [List.foldl_cons]
      have h1 := ih (restrictWord b q)
      have h2 := restrictWord_length_le b q
      simp only [List.length_cons]; omega

/-- Execution bound for `applyRestrictListBlock`: transforms `[bs, q]` into
`[bs, bs.foldl (fun u b => restrictWord b u) q]` within cubic steps in `bs.length + q.length`. -/
theorem applyRestrictListBlock_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed applyRestrictListBlock p base exits)
    (bs q : Word) (L : List Symbol) (M : Nat) :
    let q_out := bs.foldl (fun u b => restrictWord b u) q
    let S := bs.length + q.length + 10
    ∃ t M', t ≤ 800 * S ^ 3 ∧
      Executes (step p) (base, L, none, encodeFields [bs, q] ++ blanks M)
        t (exits 0, L, none, encodeFields [bs, q_out] ++ blanks M') := by
  dsimp only
  set S := bs.length + q.length + 10
  have hS10 : 10 ≤ S := by dsimp only [S]; omega
  unfold applyRestrictListBlock at h
  have iEnt := sl h
  set loopBlk := Block.loop (seq3 (Block.branch3 ((0 : Fin 3), 3) (1, 4) (2, 5))
    (Block.nop.retarget (fun _ => (0 : Fin 2)))
    ((shuttleBit1 false (restrictQueryBlock false)).retarget (fun _ => 1))
    ((shuttleBit1 true (restrictQueryBlock true)).retarget (fun _ => 1)))
  have iLoop := (sl h.seq_right).loop (by simp)
  have iFin := h.seq_right.seq_right
  obtain ⟨iBr, _, iF, iT⟩ := s3p iLoop
  set stepCap := 750 * S ^ 2
  have hloop : ∀ (v u : Word) (q_cur : Word) (Mc : Nat),
      u ++ v = bs →
      q_cur.length ≤ q.length + 2 * u.length →
      let q_end := v.foldl (fun w b => restrictWord b w) q_cur
      ∃ tl Mf, tl ≤ v.length * stepCap + 1 ∧
        Executes (step p)
          (base + 1, u.reverse.map some ++ none :: L,
            (v.map some ++ none :: (encodeFields [q_cur] ++ blanks Mc)).head?.getD none,
            (v.map some ++ none :: (encodeFields [q_cur] ++ blanks Mc)).tail)
          tl
          (base + 1 + loopBlk.len, bs.reverse.map some ++ none :: L, none,
            encodeFields [q_end] ++ blanks Mf) := by
    intro v
    induction v with
    | nil =>
        intro u q_cur Mc huv _
        simp only [List.append_nil] at huv; rw [huv]
        dsimp only [List.foldl_nil, List.map_nil, List.nil_append, List.head?_cons,
          Option.getD_some, List.tail_cons]
        set td0 : TapeData := (bs.reverse.map some ++ none :: L, none, encodeFields [q_cur] ++ blanks Mc)
        have s0 := Block.branch3_exec iBr (t := td0) (t' := td0) rfl
        dsimp only [exits3_zero] at s0
        exact ⟨1, Mc, by omega, by
          rw [entry_nop_retarget, exits2_zero, exits1_app, entry_of_pos (by len_pos)] at s0
          simpa only [exits3_zero, td0, Block.atom_len, List.map_nil, List.nil_append, List.head?_cons,
            Option.getD_some, List.tail_cons, Nat.add_assoc] using s0⟩
    | cons b v' ih =>
        intro u q_cur Mc huv hq_le
        have hul : u.length + (b :: v').length = bs.length := by rw [← huv, List.length_append]
        have hqc_S : q_cur.length + 5 ≤ 3 * S := by dsimp only [S] at *; simp at hul; omega
        dsimp only [List.foldl_cons, List.map_cons, List.cons_append, List.head?_cons,
          Option.getD_some, List.tail_cons]
        set R_qc := encodeFields [q_cur] ++ blanks Mc
        have hstep_b : ∃ t1 M1, t1 ≤ stepCap ∧
            Executes (step p)
              (base + 1, u.reverse.map some ++ none :: L, some b, v'.map some ++ none :: R_qc)
              t1
              (base + 1, (u ++ [b]).reverse.map some ++ none :: L,
                (v'.map some ++ none :: (encodeFields [restrictWord b q_cur] ++ blanks M1)).head?.getD none,
                (v'.map some ++ none :: (encodeFields [restrictWord b q_cur] ++ blanks M1)).tail) := by
          have hsh : ∀ {bB : Nat},
              Installed (shuttleBit1 b (restrictQueryBlock b)) p bB (fun _ => exits2 (base + 1 + loopBlk.len) (base + 1) 1) →
              Executes (step p) (base + 1, u.reverse.map some ++ none :: L, some b, v'.map some ++ none :: R_qc) 1
                (bB, u.reverse.map some ++ none :: L, some b, v'.map some ++ none :: R_qc) →
              ∃ t1 M1, t1 ≤ stepCap ∧
                Executes (step p)
                  (base + 1, u.reverse.map some ++ none :: L, some b, v'.map some ++ none :: R_qc) t1
                  (base + 1, (u ++ [b]).reverse.map some ++ none :: L,
                    (v'.map some ++ none :: (encodeFields [restrictWord b q_cur] ++ blanks M1)).head?.getD none,
                    (v'.map some ++ none :: (encodeFields [restrictWord b q_cur] ++ blanks M1)).tail) := by
            intro bB iSub s1
            obtain ⟨ts, R_o, hts, ⟨M1, rfl⟩, s2⟩ := shuttleBit1_exists b iSub
              (u.reverse.map some ++ none :: L) v' (R := R_qc)
              (P := fun R_o => ∃ M1, R_o = encodeFields [restrictWord b q_cur] ++ blanks M1)
              (Bnd := 80 * (q_cur.length + 5) ^ 2)
              (fun hiRq => by
                obtain ⟨tr, M1, htr, hexr⟩ := restrictQueryBlock_exec b hiRq q_cur _ Mc
                rw [entry_of_pos (restrictQueryBlock_len_pos b)]
                exact ⟨tr, _, htr, ⟨M1, rfl⟩, hexr⟩)
            dsimp only [exits2_one] at s2
            have hv_S : v'.length ≤ S := by dsimp only [S] at *; simp at hul; omega
            have ht1 : 1 + ts ≤ stepCap := by
              have hsq := sq_le_mul_sq hqc_S
              have := le_sq (x := S); dsimp only [stepCap]; omega
            exact ⟨1 + ts, M1, ht1, by simpa only [Block.atom_len, List.reverse_append, List.reverse_cons,
              List.reverse_nil, List.map_append, List.map_cons, List.map_nil, List.cons_append,
              List.nil_append, List.append_assoc] using execComp s1 s2⟩
          have s1 := Block.branch3_exec iBr
            (t := (u.reverse.map some ++ none :: L, some b, v'.map some ++ none :: R_qc))
            (t' := (u.reverse.map some ++ none :: L, some b, v'.map some ++ none :: R_qc)) (by cases b <;> rfl)
          cases b
          · dsimp only [exits3_one] at s1; rw [entry_of_pos (by len_pos)] at s1
            exact hsh iF.retarget s1
          · dsimp only [exits3_two] at s1; rw [entry_of_pos (by len_pos)] at s1
            exact hsh iT.retarget s1
        obtain ⟨t1, M1, ht1, e1⟩ := hstep_b
        have hq_nx : (restrictWord b q_cur).length ≤ q.length + 2 * (u ++ [b]).length := by
          have := restrictWord_length_le b q_cur; simp; omega
        obtain ⟨t2, Mf, ht2, e2⟩ := ih (u ++ [b]) (restrictWord b q_cur) M1
          (by simp [← huv, List.append_assoc]) hq_nx
        refine ⟨t1 + t2, Mf, ?_, execComp e1 e2⟩
        dsimp only [List.length_cons]
        calc t1 + t2 ≤ stepCap + (v'.length * stepCap + 1) := Nat.add_le_add ht1 ht2
          _ = (v'.length + 1) * stepCap + 1 := step_mul_add stepCap v'.length 1
  set r0 := encodeFields [bs, q] ++ blanks M
  have e_ent := Block.atom_exec iEnt (t := (L, none, r0)) (t' := right (L, none, r0)) rfl
  rw [exits1_app, entry_seq, entry_of_pos (by len_pos)] at e_ent
  dsimp only [Block.atom_len] at e_ent
  obtain ⟨tl, Mf, htl, e_lp⟩ := hloop bs [] q M (by simp) (by simp)
  have e_fin := skipFieldLeft_exec iFin bs L
    (encodeFields [bs.foldl (fun w b => restrictWord b w) q] ++ blanks Mf)
  have hr0_eq : right (L, none, r0) =
      (([] : Word).reverse.map some ++ none :: L,
        (bs.map some ++ none :: (encodeFields [q] ++ blanks M)).head?.getD none,
        (bs.map some ++ none :: (encodeFields [q] ++ blanks M)).tail) := by
    simp [r0, right]
  rw [hr0_eq] at e_ent
  have ht_tot : 1 + (tl + (bs.length + 2)) ≤ 800 * S ^ 3 := by
    have hbsS : bs.length ≤ S := by dsimp only [S]; omega
    have hmul : bs.length * stepCap ≤ 750 * S ^ 3 := by
      rw [← mul_const_pow_succ 750 S 2]; exact Nat.mul_le_mul hbsS le_rfl
    have := le_pow_of_pos (k := 3) (show 1 ≤ S by omega) (by decide)
    omega
  refine ⟨1 + (tl + (bs.length + 2)), Mf, ht_tot, ?_⟩
  simpa only [r0, loopBlk, Block.loop_len, encodeFields_cons, List.cons_append,
    List.append_assoc, Nat.add_assoc] using execComp e_ent (execComp e_lp e_fin)

attribute [irreducible] applyRestrictListBlock

/-- Single self-reduction bit choice: given partial assignment `acc` on encoded formula
`xs`, queries program `e` at fuel `t` on the `false`-restricted residual formula and chooses
`false` iff it returns `some true` (otherwise `true`). -/
def srNextBit (e t : Nat) (xs acc : Word) : Bool :=
  !decide (BinaryMachine.evalCode e
    (restrictWord false (acc.foldl (fun u b => restrictWord b u) xs)) t = some true)

/-- `j`-bit prefix produced by iterating `srNextBit e t xs` from `[]`. -/
def srSeq (e t : Nat) (xs : Word) : Nat → Word
  | 0 => []
  | j + 1 =>
      let acc := srSeq e t xs j
      acc ++ [srNextBit e t xs acc]

/-- `(srSeq e t xs j).length = j`. -/
@[simp] theorem srSeq_length (e t : Nat) (xs : Word) : ∀ j, (srSeq e t xs j).length = j
  | 0 => rfl
  | j + 1 => by simp [srSeq, srSeq_length e t xs j]

private theorem srSeq_iter_eq (e t : Nat) (q₀ : Word) :
    ∀ (m : Nat) (f_rem : Formula m) (acc : Word),
      acc.foldl (fun u b => restrictWord b u) q₀ = encodeFormula f_rem →
      Nat.iterate (fun w => w ++ [srNextBit e t q₀ w]) m acc =
        acc ++ List.ofFn (FiniteSearch.extract (simCandidate e t) f_rem)
  | 0, f_rem, acc, _ => by simp [FiniteSearch.extract]
  | m + 1, f_rem, acc, hfold => by
      rw [Function.iterate_succ_apply]
      set b := srNextBit e t q₀ acc
      have hrf : restrictWord false (acc.foldl (fun u c => restrictWord c u) q₀) =
          encodeFormula (f_rem.restrict false) := by
        rw [hfold, restrictWord_encodeFormula]
      have hb_eq : b = !(simCandidate e t m (f_rem.restrict false)) := by
        simp [b, srNextBit, hrf, simCandidate]
      have hfold_nx : (acc ++ [b]).foldl (fun u c => restrictWord c u) q₀ =
          encodeFormula (f_rem.restrict b) := by
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil, hfold, restrictWord_encodeFormula]
      have ih := srSeq_iter_eq e t q₀ m (f_rem.restrict b) (acc ++ [b]) hfold_nx
      rw [ih, List.append_assoc, List.singleton_append]
      congr 1
      have hofFn_ext : ∀ (bit : Bool) (g : Assignment m),
          bit :: List.ofFn g = List.ofFn (FiniteSearch.extend bit g) := by
        intro bit g
        apply List.ext_getElem (by simp)
        intro i h1 h2
        rcases i with _ | i'
        · simp [FiniteSearch.extend]
        · simp [FiniteSearch.extend]
      by_cases hcand : simCandidate e t m (f_rem.restrict false) = true
      · have hb_f : b = false := by simp [hb_eq, hcand]
        rw [hb_f]
        simpa only [FiniteSearch.extract, hcand, ↓reduceIte] using
          hofFn_ext false (FiniteSearch.extract (simCandidate e t) (f_rem.restrict false))
      · have hcand_f : simCandidate e t m (f_rem.restrict false) = false :=
          Bool.eq_false_iff.mpr hcand
        have hb_t : b = true := by simp [hb_eq, hcand_f]
        rw [hb_t]
        simpa only [FiniteSearch.extract, hcand_f, Bool.false_eq_true, ite_false] using
          hofFn_ext true (FiniteSearch.extract (simCandidate e t) (f_rem.restrict true))

/-- Bit-level self-reduction `srSeq e t (encodeFormula f) n` matches
`List.ofFn (FiniteSearch.extract (simCandidate e t) f)` exactly. -/
theorem srSeq_eq_ofFn_extract {n : Nat} (e t : Nat) (f : Formula n) :
    srSeq e t (encodeFormula f) n = List.ofFn (FiniteSearch.extract (simCandidate e t) f) := by
  have hiter : ∀ j, srSeq e t (encodeFormula f) j =
      Nat.iterate (fun w => w ++ [srNextBit e t (encodeFormula f) w]) j [] := by
    intro j; induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', ← ih]; rfl
  rw [hiter n]
  simpa using srSeq_iter_eq e t (encodeFormula f) n f [] rfl

/-- Bit-supplier query for coordinate `j`: returns `true` iff
`BinaryMachine.evalCode e (unary j ++ xs) t = some true`. -/
def bsNextBit (e t : Nat) (xs : Word) (j : Nat) : Bool :=
  decide (BinaryMachine.evalCode e (unary j ++ xs) t = some true)

/-- `j`-bit assignment prefix built by querying `bsNextBit e t xs` at indices
`0 .. j - 1`. -/
def bsSeq (e t : Nat) (xs : Word) : Nat → Word
  | 0 => []
  | j + 1 => bsSeq e t xs j ++ [bsNextBit e t xs j]

/-- `(bsSeq e t xs j).length = j`. -/
@[simp] theorem bsSeq_length (e t : Nat) (xs : Word) : ∀ j, (bsSeq e t xs j).length = j
  | 0 => rfl
  | j + 1 => by simp [bsSeq, bsSeq_length e t xs j]

/-- `bsSeq e t xs n` equals `List.ofFn (fun i : Fin n => bsNextBit e t xs i.val)`. -/
theorem bsSeq_eq_ofFn (e t : Nat) (xs : Word) :
    ∀ n, bsSeq e t xs n = List.ofFn (fun i : Fin n => bsNextBit e t xs i.val)
  | 0 => rfl
  | n + 1 => by
      rw [bsSeq, bsSeq_eq_ofFn e t xs n]
      apply List.ext_getElem (by simp)
      intro i h1 h2
      by_cases hi : i < n
      · rw [List.getElem_append_left (by simpa using hi), List.getElem_ofFn, List.getElem_ofFn]
      · have hieq : i = n := by simp at h1; omega
        subst hieq
        rw [List.getElem_append_right (by simp), List.getElem_ofFn]
        simp

/-- 1-state no-op jump block that preserves the head symbol and transfers control
unconditionally to exit `dst`. -/
def passJump {k : Nat} (dst : Fin k) : Block k :=
  Block.branch3 (dst, 3) (dst, 4) (dst, 5)

/-- `(passJump dst).len = 1`. -/
@[simp] theorem passJump_len {k : Nat} (dst : Fin k) : (passJump dst).len = 1 := rfl
/-- `passJump dst` has strictly positive length. -/
@[simp] theorem passJump_len_pos {k : Nat} (dst : Fin k) : 0 < (passJump dst).len := by len_pos

/-- `passJump dst` leaves the tape `td` unchanged and jumps to `exits dst` in `1` step. -/
theorem passJump_exec {k : Nat} {dst : Fin k} {p : Program} {base : Nat} {exits : Fin k → Nat}
    (h : Installed (passJump dst) p base exits) (td : TapeData) :
    Executes (step p) (base, td) 1 (exits dst, td) := by
  unfold passJump at h
  rcases td with ⟨l, none | false | true, r⟩ <;>
    exact Block.branch3_exec h (t' := (l, _, r)) rfl

private theorem entry_seq_passJump0 (M : Block 1) (base : Nat) (exits : Fin 1 → Nat) :
    entry M base (exits1 (entry (passJump 0) (base + M.len) exits)) = base := by
  rw [entry_of_pos (passJump_len_pos 0)]
  unfold entry
  split
  · rename_i h0; simp [h0, exits1]
  · rfl

/-- Irreducible (positive-length) wrapper around `acrossFields1 k B`, padding with a
trailing `passJump 0` so its entry state is always `base`. -/
def acrossFields1_irred (k : Nat) (B : Block 1) : Block 1 := (acrossFields1 k B).seq (passJump 0)
/-- `acrossFields1_irred k B` has strictly positive length. -/
theorem acrossFields1_irred_len_pos (k : Nat) (B : Block 1) : 0 < (acrossFields1_irred k B).len := by len_pos
/-- Execution bound for `acrossFields1_irred ws.length B` (adding `1` step for the
trailing `passJump 0`). -/
theorem acrossFields1_irred_exec {p : Program} {B : Block 1} (ws : List Word)
    {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (acrossFields1_irred ws.length B) p base exits)
    {L R : List Symbol} {P : List Symbol → Prop} {Bnd : Nat}
    (hB : ∀ {bB eB}, Installed B p bB eB →
      ∃ t R', t ≤ Bnd ∧ P R' ∧
        Executes (step p) (entry B bB eB, leftStack ws L, none, R) t (eB 0, leftStack ws L, none, R')) :
    ∃ t R', t ≤ 2 * fieldsCost ws + Bnd + 1 ∧ P R' ∧
      Executes (step p) (base, L, none, encodeFields ws ++ R)
        t (exits 0, L, none, encodeFields ws ++ R') := by
  unfold acrossFields1_irred at h
  have i1 := sl h
  have i2 := h.seq_right
  obtain ⟨t, R', ht, hP, hex⟩ := acrossFields1_exists ws i1 hB
  rw [entry_seq_passJump0, exits1_app, entry_of_pos (passJump_len_pos 0)] at hex
  have hex2 := passJump_exec i2 (L, none, encodeFields ws ++ R')
  exact ⟨t + 1, R', Nat.add_le_add_right ht 1, hP, execComp hex hex2⟩

/-- Irreducible wrapper around `acrossFields2 k B` to keep elaborator unfolding bounded
in outer proofs. -/
def acrossFields2_irred (k : Nat) (B : Block 2) : Block 2 := acrossFields2 k B
/-- `acrossFields2_irred k B` has strictly positive length. -/
theorem acrossFields2_irred_len_pos (k : Nat) (B : Block 2) : 0 < (acrossFields2_irred k B).len := by len_pos
/-- Execution bound for `acrossFields2_irred ws.length B`. -/
theorem acrossFields2_irred_exec {p : Program} {B : Block 2} (ws : List Word)
    {base : Nat} {exits : Fin 2 → Nat}
    (h : Installed (acrossFields2_irred ws.length B) p base exits)
    {L R : List Symbol} {P : List Symbol → Prop} {Bnd : Nat} {ei : Fin 2}
    (hB : ∀ {bB eB}, Installed B p bB eB →
      ∃ t R', t ≤ Bnd ∧ P R' ∧
        Executes (step p) (bB, leftStack ws L, none, R) t (eB ei, leftStack ws L, none, R')) :
    ∃ t R', t ≤ 2 * fieldsCost ws + Bnd + 1 ∧ P R' ∧
      Executes (step p) (base, L, none, encodeFields ws ++ R)
        t (exits ei, L, none, encodeFields ws ++ R') := by
  unfold acrossFields2_irred at h
  obtain ⟨t, R', ht, hP, hex⟩ := acrossFields2_exists ws h hB
  rw [entry_of_pos (by len_pos)] at hex
  exact ⟨t, R', ht, hP, hex⟩

/-- Irreducible wrapper around `acrossFields1 k pushEmptyField`. -/
def pushFieldIrred (k : Nat) : Block 1 := acrossFields1 k pushEmptyField
/-- `pushFieldIrred k` has strictly positive length. -/
theorem pushFieldIrred_len_pos (k : Nat) : 0 < (pushFieldIrred k).len := by len_pos
/-- Execution bound for `pushFieldIrred k`: appends an empty field after `ws` (of
length `k`) within `2 * fieldsCost ws + 2` steps. -/
theorem pushFieldIrred_exec {p : Program} (ws : List Word) {k : Nat} (hk : ws.length = k)
    {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (pushFieldIrred k) p base exits) (L : List Symbol) (M : Nat) :
    ∃ t M', t ≤ 2 * fieldsCost ws + 2 ∧
      Executes (step p) (base, L, none, encodeFields ws ++ blanks M)
        t (exits 0, L, none, encodeFields (ws ++ [[]]) ++ blanks M') := by
  unfold pushFieldIrred at h
  obtain ⟨t, M', ht, hex⟩ := pushField_k ws hk h L M
  rw [entry_of_pos (by len_pos)] at hex
  exact ⟨t, M', ht, hex⟩

/-- Irreducible wrapper around `acrossFields1 k (appendConst cs)` with trailing
`passJump 0`. -/
def appendConstIrred (k : Nat) (cs : Word) : Block 1 :=
  (acrossFields1 k (appendConst cs)).seq (passJump 0)
/-- `appendConstIrred k cs` has strictly positive length. -/
theorem appendConstIrred_len_pos (k : Nat) (cs : Word) : 0 < (appendConstIrred k cs).len := by len_pos
/-- Execution bound for `appendConstIrred k cs`: appends `cs` to the field immediately
following `ws` (of length `k`). -/
theorem appendConstIrred_exec {p : Program} (ws : List Word) (w cs : Word) {k : Nat}
    (hk : ws.length = k) {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (appendConstIrred k cs) p base exits) (L : List Symbol) (M : Nat) :
    ∃ t M', t ≤ 2 * fieldsCost ws + 2 * w.length + 3 * cs.length + 5 ∧
      Executes (step p) (base, L, none, encodeFields (ws ++ [w]) ++ blanks M)
        t (exits 0, L, none, encodeFields (ws ++ [w ++ cs]) ++ blanks M') := by
  unfold appendConstIrred at h
  have i1 := sl h
  have i2 := h.seq_right
  obtain ⟨t, M', ht, hex⟩ := appendConst_k ws w cs hk i1 L M
  rw [entry_seq_passJump0, exits1_app, entry_of_pos (passJump_len_pos 0)] at hex
  have hex2 := passJump_exec i2 (L, none, encodeFields (ws ++ [w ++ cs]) ++ blanks M')
  exact ⟨t + 1, M', by omega, execComp hex hex2⟩

/-- Irreducible wrapper around `acrossFields1 k_pre (mapScanWord k_mid f)`. -/
def mapScanIrred (k_pre k_mid : Nat) (f : Bool → Word) : Block 1 :=
  acrossFields1 k_pre (mapScanWord k_mid f)
/-- `mapScanIrred k_pre k_mid f` has strictly positive length. -/
theorem mapScanIrred_len_pos (k_pre k_mid : Nat) (f : Bool → Word) :
    0 < (mapScanIrred k_pre k_mid f).len := by len_pos
/-- Execution bound for `mapScanIrred k_pre k_mid f`: appends `w.flatMap f` to `dst`
across `mid` while preserving `pre`, `w`, and `mid`. -/
theorem mapScanIrred_exec {p : Program} (pre mid : List Word) (f : Bool → Word) (w dst : Word)
    {k_pre k_mid : Nat} (hpre : pre.length = k_pre) (hmid : mid.length = k_mid)
    {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (mapScanIrred k_pre k_mid f) p base exits) (L : List Symbol) (M : Nat) :
    let mBound := max (f false).length (f true).length + 1
    ∃ t M',
      t ≤ 2 * fieldsCost pre +
        (w.length + 1) * (2 * w.length + 2 * fieldsCost mid + 2 * (dst.length + w.length * mBound) + 3 * mBound + 16) ∧
      Executes (step p) (base, L, none, encodeFields (pre ++ (w :: (mid ++ [dst]))) ++ blanks M)
        t (exits 0, L, none, encodeFields (pre ++ (w :: (mid ++ [dst ++ w.flatMap f]))) ++ blanks M') := by
  dsimp only
  unfold mapScanIrred at h
  obtain ⟨t, M', ht, hex⟩ := mapScan_k pre mid f w dst hpre hmid h L M
  rw [entry_of_pos (by len_pos)] at hex
  exact ⟨t, M', ht, hex⟩

/-- Irreducible wrapper around `acrossFields1 k (wipeFieldsRight n_f)` with trailing
`passJump 0`. -/
def wipeFieldsIrred (k n_f : Nat) : Block 1 :=
  (acrossFields1 k (wipeFieldsRight n_f)).seq (passJump 0)
/-- `wipeFieldsIrred k n_f` has strictly positive length. -/
theorem wipeFieldsIrred_len_pos (k n_f : Nat) : 0 < (wipeFieldsIrred k n_f).len := by len_pos
/-- Execution bound for `wipeFieldsIrred k n_f`: wipes the trailing `n_f` fields `suf`
after prefix `pre` back to `blanks`. -/
theorem wipeFieldsIrred_exec {p : Program} (pre suf : List Word) {k n_f : Nat}
    (hpre : pre.length = k) (hsuf : suf.length = n_f)
    {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (wipeFieldsIrred k n_f) p base exits) (L : List Symbol) (M : Nat) :
    ∃ t M', t ≤ 2 * fieldsCost pre + 3 * fieldsCost suf + 1 ∧
      Executes (step p) (base, L, none, encodeFields (pre ++ suf) ++ blanks M)
        t (exits 0, L, none, encodeFields pre ++ blanks M') := by
  unfold wipeFieldsIrred at h
  subst hpre; subst hsuf
  have i1 := sl h
  have i2 := h.seq_right
  obtain ⟨t, R', ht, ⟨M', rfl⟩, hex⟩ := acrossFields1_exists pre i1
    (L := L) (R := encodeFields suf ++ blanks M)
    (P := fun R' => ∃ M', R' = blanks M')
    (Bnd := 3 * fieldsCost suf)
    (fun hiWf => by
      obtain ⟨tw, Mw, htw, hexw⟩ := wipeFieldsRight_exec suf hiWf (leftStack pre L) M
      exact ⟨tw, blanks Mw, htw, ⟨Mw, rfl⟩, hexw⟩)
  rw [entry_seq_passJump0, exits1_app, entry_of_pos (passJump_len_pos 0),
    ← List.append_assoc, ← encodeFields_append] at hex
  exact ⟨t + 1, M', Nat.add_le_add_right ht 1,
    execComp hex (passJump_exec i2 (L, none, encodeFields pre ++ blanks M'))⟩

attribute [irreducible] acrossFields1_irred acrossFields2_irred pushFieldIrred
  appendConstIrred mapScanIrred wipeFieldsIrred passJump runWheelAt runWheelAt2

private def finishQueryCall (b0 b1 : Bool) : Block 1 :=
  (acrossFields2_irred 4 (simCallBlock 1 1 2)).seq2
    ((wipeFieldsIrred 11 1).seq (appendConstIrred 10 [b0]))
    ((wipeFieldsIrred 11 1).seq (appendConstIrred 10 [b1]))

private theorem finishQueryCall_len_pos (b0 b1 : Bool) : 0 < (finishQueryCall b0 b1).len := by len_pos

private theorem finishQueryCall_exec {p : Program} (b0 b1 : Bool)
    (P4 : List Word) (hP4 : P4.length = 4)
    (s e t : Nat) (w_e w_t w_n acc q_call : Word)
    (he_le : e ≤ s) (ht_le : t ≤ s)
    {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (finishQueryCall b0 b1) p base exits) (M : Nat) :
    let P9 := P4 ++ [List.replicate s true, w_e, List.replicate e true, w_t, List.replicate t true]
    let ans := decide (BinaryMachine.evalCode e q_call t = some true)
    let b_out := if ans then b1 else b0
    let S := fieldsCost P9 + w_n.length + acc.length + q_call.length + s + 30
    ∃ tf M', tf ≤ 2 * 10 ^ 12 * S ^ 10 ∧
      Executes (step p) (base, [], none, encodeFields (P9 ++ [w_n, acc, q_call]) ++ blanks M)
        tf (exits 0, [], none, encodeFields (P9 ++ [w_n, acc ++ [b_out]]) ++ blanks M') := by
  dsimp only
  set u_s := List.replicate s true
  set u_e := List.replicate e true
  set u_t := List.replicate t true
  set P9 := P4 ++ [u_s, w_e, u_e, w_t, u_t]
  set S := fieldsCost P9 + w_n.length + acc.length + q_call.length + s + 30
  have hS30 : 30 ≤ S := by dsimp only [S]; omega
  have hS1 : 1 ≤ S := by omega
  have hS10 : S ≤ S ^ 10 := le_pow_of_pos hS1 (by decide)
  have h1S10 : 1 ≤ S ^ 10 := olp hS1
  set ans := decide (BinaryMachine.evalCode e q_call t = some true)
  unfold finishQueryCall at h
  obtain ⟨iAc, iBr0, iBr1⟩ := s2p h
  set simWs := [u_s, w_e, u_e, w_t, u_t, w_n, acc, q_call]
  have hP_split : encodeFields (P9 ++ [w_n, acc, q_call]) ++ blanks M =
      encodeFields P4 ++ (encodeFields simWs ++ blanks M) := by
    simp [P9, simWs, encodeFields_append, List.append_assoc]
  have hS_sim : fieldsCost simWs + s + 20 ≤ S := by
    dsimp only [S]
    simp only [simWs, P9, u_s, u_e, u_t, fieldsCost_append, fieldsCost, List.length_replicate]
    omega
  have hiAc' : Installed (acrossFields2_irred P4.length (simCallBlock 1 1 2)) p _ _ := hP4.symm ▸ iAc
  obtain ⟨t_sim, R_sim, ht_sim, ⟨M1, rfl⟩, e_sim⟩ := acrossFields2_irred_exec P4 hiAc'
    (L := [])
    (R := encodeFields simWs ++ blanks M)
    (P := fun R_sim => ∃ M1, R_sim = encodeFields simWs ++ blanks M1)
    (Bnd := 10 ^ 12 * S ^ 10)
    (ei := if ans then 1 else 0)
    (fun hiSc => by
      obtain ⟨tc, M1, htc, hexc⟩ :=
        simCallBlock_exec s e t [w_e] [w_t] [w_n, acc] q_call he_le ht_le hiSc (leftStack P4 []) M
      have htc' : tc ≤ 10 ^ 12 * S ^ 10 :=
        Nat.le_trans htc (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hS_sim 10))
      exact ⟨tc, _, htc', ⟨M1, rfl⟩,
        by simpa only [simWs, List.singleton_append, List.cons_append, List.nil_append] using hexc⟩)
  rw [hP4, ← hP_split] at e_sim
  have hpost : ∀ (b_ch : Bool) {bC : Nat},
      Installed ((wipeFieldsIrred 11 1).seq (appendConstIrred 10 [b_ch])) p bC exits →
      ∃ tp Mp, tp ≤ 20 * S ∧
        Executes (step p) (bC, [], none, encodeFields P4 ++ (encodeFields simWs ++ blanks M1))
          tp (exits 0, [], none, encodeFields (P9 ++ [w_n, acc ++ [b_ch]]) ++ blanks Mp) := by
    intro b_ch bC hiC
    have j1 := sl hiC
    have j2 := hiC.seq_right
    set pre11 := P9 ++ [w_n, acc]
    obtain ⟨tw, M2, htw, ew⟩ :=
      wipeFieldsIrred_exec pre11 [q_call] (by simp [pre11, P9, hP4]) rfl j1 [] M1
    rw [exits1_app, entry_of_pos (appendConstIrred_len_pos 10 [b_ch])] at ew
    obtain ⟨ta, M3, hta, ea⟩ :=
      appendConstIrred_exec (P9 ++ [w_n]) acc [b_ch] (by simp [P9, hP4]) j2 [] M2
    have hew_in : encodeFields (pre11 ++ [q_call]) ++ blanks M1 =
        encodeFields P4 ++ (encodeFields simWs ++ blanks M1) := by
      simp [pre11, P9, simWs, encodeFields_append, List.append_assoc]
    have hea_in : encodeFields ((P9 ++ [w_n]) ++ [acc]) ++ blanks M2 =
        encodeFields pre11 ++ blanks M2 := by
      simp [pre11, List.append_assoc]
    have hea_out : encodeFields ((P9 ++ [w_n]) ++ [acc ++ [b_ch]]) ++ blanks M3 =
        encodeFields (P9 ++ [w_n, acc ++ [b_ch]]) ++ blanks M3 := by
      simp [List.append_assoc]
    rw [hew_in] at ew
    rw [hea_in, hea_out] at ea
    have htp : tw + ta ≤ 20 * S := by
      dsimp only [S]
      simp only [pre11, fieldsCost_append, fieldsCost, List.length_singleton] at htw hta ⊢
      omega
    exact ⟨tw + ta, M3, htp, execComp ew ea⟩
  have hfcP4 : fieldsCost P4 ≤ S := by
    dsimp only [S]
    have : fieldsCost P4 ≤ fieldsCost P9 := by simp [P9, fieldsCost_append]
    omega
  cases hans : ans
  · simp only [hans, Bool.false_eq_true, ↓reduceIte, exits2_zero] at e_sim ⊢
    rw [entry_of_pos (by len_pos)] at e_sim
    obtain ⟨tp, Mp, htp, ep⟩ := hpost b0 iBr0
    exact ⟨t_sim + tp, Mp, by omega, execComp e_sim ep⟩
  · simp only [hans, ↓reduceIte, exits2_one] at e_sim ⊢
    rw [entry_of_pos (by len_pos)] at e_sim
    obtain ⟨tp, Mp, htp, ep⟩ := hpost b1 iBr1
    exact ⟨t_sim + tp, Mp, by omega, execComp e_sim ep⟩

attribute [irreducible] finishQueryCall

/-- Single bit-extraction step of the self-reduction trial: copies `xs`, applies the
accumulated bit restrictions `acc` followed by `restrictQueryBlock false`, simulates candidate
`(e, t)`, wipes the query field, and appends `srNextBit e t xs acc` to `acc`. -/
def selfRedStepBlock : Block 1 :=
  (pushFieldIrred 11).seq
    ((mapScanIrred 0 10 (fun c => [c])).seq
      ((acrossFields1_irred 10 applyRestrictListBlock).seq
        ((acrossFields1_irred 11 (restrictQueryBlock false)).seq
          (finishQueryCall true false))))

/-- `selfRedStepBlock` has strictly positive length. -/
theorem selfRedStepBlock_len_pos : 0 < selfRedStepBlock.len := by len_pos

/-- Execution specification and degree-10 step bound for `selfRedStepBlock` when
`e ≤ s` and `t ≤ s`. -/
theorem selfRedStepBlock_exec {p : Program}
    (xs u_n bf w_lim w_e w_t w_n acc : Word) (s e t : Nat)
    (he_le : e ≤ s) (ht_le : t ≤ s)
    {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed selfRedStepBlock p base exits) (M : Nat) :
    let P9 := [xs, u_n, bf, w_lim, List.replicate s true, w_e, List.replicate e true, w_t, List.replicate t true]
    let B_p := fieldsCost P9 + w_n.length + acc.length + xs.length + s + 30
    ∃ ts M', ts ≤ 10 ^ 20 * B_p ^ 10 ∧
      Executes (step p) (base, [], none, encodeFields (P9 ++ [w_n, acc]) ++ blanks M)
        ts (exits 0, [], none, encodeFields (P9 ++ [w_n, acc ++ [srNextBit e t xs acc]]) ++ blanks M') := by
  dsimp only
  set P4 := [xs, u_n, bf, w_lim]
  set P9 := P4 ++ [List.replicate s true, w_e, List.replicate e true, w_t, List.replicate t true]
  set B_p := fieldsCost P9 + w_n.length + acc.length + xs.length + s + 30
  have hBp30 : 30 ≤ B_p := by dsimp only [B_p]; omega
  have hBp1 : 1 ≤ B_p := by omega
  unfold selfRedStepBlock at h
  have i1 := sl h
  have i2 := sl h.seq_right
  have i3 := sl h.seq_right.seq_right
  have i4 := sl h.seq_right.seq_right.seq_right
  have i5 := h.seq_right.seq_right.seq_right.seq_right
  set pre11 := P9 ++ [w_n, acc]
  obtain ⟨t1, M1, ht1, e1⟩ := pushFieldIrred_exec pre11 (by simp [pre11, P9, P4]) i1 [] M
  let mid10 := [u_n, bf, w_lim, List.replicate s true, w_e, List.replicate e true, w_t,
    List.replicate t true, w_n, acc]
  obtain ⟨t2, M2, ht2, e2⟩ := mapScanIrred_exec [] mid10 (fun c => [c]) xs [] rfl (by simp [mid10]) i2 [] M1
  simp only [List.nil_append, flatMap_singleton_id] at e2
  have he12_eq : encodeFields (xs :: (mid10 ++ [[]])) ++ blanks M1 =
      encodeFields (pre11 ++ [[]]) ++ blanks M1 := rfl
  rw [he12_eq] at e2
  set pre10 := P9 ++ [w_n]
  have hpre10 : pre10.length = 10 := by simp [pre10, P9, P4]
  set q_cur := acc.foldl (fun u b => restrictWord b u) xs
  have hi3' : Installed (acrossFields1_irred pre10.length applyRestrictListBlock) p _ _ := hpre10.symm ▸ i3
  obtain ⟨t3, R3, ht3, ⟨M3, rfl⟩, e3⟩ := acrossFields1_irred_exec pre10 hi3'
    (L := []) (R := encodeFields [acc, xs] ++ blanks M2)
    (P := fun R3 => ∃ M3, R3 = encodeFields [acc, q_cur] ++ blanks M3)
    (Bnd := 800 * (acc.length + xs.length + 10) ^ 3)
    (fun {bB eB} hiAp => by
      obtain ⟨ta, M3, hta, hexa⟩ := applyRestrictListBlock_exec hiAp acc xs _ M2
      rw [entry_of_pos applyRestrictListBlock_len_pos]
      exact ⟨ta, _, hta, ⟨M3, rfl⟩, hexa⟩)
  set q_f := restrictWord false q_cur
  have hpre11_len : pre11.length = 11 := by simp [pre11, P9, P4]
  have hi4' : Installed (acrossFields1_irred pre11.length (restrictQueryBlock false)) p _ _ := hpre11_len.symm ▸ i4
  obtain ⟨t4, R4, ht4, ⟨M4, rfl⟩, e4⟩ := acrossFields1_irred_exec pre11 hi4'
    (L := []) (R := encodeFields [q_cur] ++ blanks M3)
    (P := fun R4 => ∃ M4, R4 = encodeFields [q_f] ++ blanks M4)
    (Bnd := 80 * (q_cur.length + 5) ^ 2)
    (fun {bB eB} hiRq => by
      obtain ⟨tr, M4, htr, hexr⟩ := restrictQueryBlock_exec false hiRq q_cur _ M3
      rw [entry_of_pos (restrictQueryBlock_len_pos false)]
      exact ⟨tr, _, htr, ⟨M4, rfl⟩, hexr⟩)
  obtain ⟨t5, M5, ht5, e5⟩ :=
    finishQueryCall_exec true false P4 rfl s e t w_e w_t w_n acc q_f he_le ht_le i5 M4
  rw [exits1_app, entry_seq, entry_of_pos (mapScanIrred_len_pos _ _ _)] at e1
  rw [exits1_app, entry_seq, entry_of_pos (acrossFields1_irred_len_pos _ _)] at e2
  rw [exits1_app, entry_seq, entry_of_pos (acrossFields1_irred_len_pos _ _)] at e3
  rw [exits1_app, entry_of_pos (finishQueryCall_len_pos true false)] at e4
  have he23_eq : encodeFields (xs :: (mid10 ++ [xs])) ++ blanks M2 =
      encodeFields pre10 ++ (encodeFields [acc, xs] ++ blanks M2) := by
    rw [← List.append_assoc, ← encodeFields_append]; rfl
  have he34_eq : encodeFields pre10 ++ (encodeFields [acc, q_cur] ++ blanks M3) =
      encodeFields pre11 ++ (encodeFields [q_cur] ++ blanks M3) := by
    rw [← List.append_assoc, ← encodeFields_append, ← List.append_assoc, ← encodeFields_append]; rfl
  have he45_eq : encodeFields pre11 ++ (encodeFields [q_f] ++ blanks M4) =
      encodeFields (P9 ++ [w_n, acc, q_f]) ++ blanks M4 := by
    rw [← List.append_assoc, ← encodeFields_append]; simp only [pre11, List.cons_append, List.nil_append, List.append_assoc]
  rw [he23_eq] at e2
  rw [he34_eq] at e3
  rw [he45_eq] at e4
  have hb_eq : (if decide (BinaryMachine.evalCode e q_f t = some true) then false else true) =
      srNextBit e t xs acc := by
    simp [srNextBit, q_f, q_cur]
  rw [hb_eq] at e5
  have hqc_le : q_cur.length ≤ xs.length + 2 * acc.length := foldl_restrictWord_length_le acc xs
  have hqf_le : q_f.length ≤ q_cur.length + 2 := restrictWord_length_le false q_cur
  have hS5_le : fieldsCost P9 + w_n.length + acc.length + q_f.length + s + 30 ≤ 4 * B_p := by
    dsimp only [B_p]; omega
  have ht5' : t5 ≤ 2 * 10 ^ 12 * (4 * B_p) ^ 10 :=
    Nat.le_trans ht5 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hS5_le 10))
  have hpow4 : (4 * B_p) ^ 10 = 1048576 * B_p ^ 10 := by rw [Nat.mul_pow]
  rw [hpow4] at ht5'
  have hB3_10 : B_p ^ 3 ≤ B_p ^ 10 := Nat.pow_le_pow_right hBp1 (by decide)
  have hB2_10 : B_p ^ 2 ≤ B_p ^ 10 := Nat.pow_le_pow_right hBp1 (by decide)
  have hB1_10 : B_p ≤ B_p ^ 10 := le_pow_of_pos hBp1 (by decide)
  have h1_B10 : 1 ≤ B_p ^ 10 := olp hBp1
  have ht12 : t1 + t2 ≤ 50 * B_p ^ 2 := by
    have hfc_mid : fieldsCost mid10 ≤ B_p := by
      have : fieldsCost P9 = (xs.length + 2) + fieldsCost [u_n, bf, w_lim, List.replicate s true,
          w_e, List.replicate e true, w_t, List.replicate t true] := by
        simp only [P9, P4, fieldsCost_append, fieldsCost, List.cons_append, List.nil_append, Nat.add_assoc]
      simp only [mid10, fieldsCost_append, fieldsCost] at *
      dsimp only [B_p]; omega
    simp only [pre11, fieldsCost_append, fieldsCost, List.length_nil, List.length_singleton, max_self] at ht1 ht2
    have hx1 : xs.length + 1 ≤ B_p := by dsimp only [B_p]; omega
    have hwB : w_n.length + acc.length + fieldsCost P9 ≤ B_p := by dsimp only [B_p]; omega
    have ht2_mul : (xs.length + 1) *
        (2 * xs.length + 2 * fieldsCost mid10 + 2 * (0 + xs.length * (1 + 1)) + 3 * (1 + 1) + 16) ≤
        B_p * (10 * B_p) := Nat.mul_le_mul hx1 (by omega)
    have hB2_eq : B_p * (10 * B_p) = 10 * B_p ^ 2 := mul_const_sq 10 B_p
    rw [hB2_eq] at ht2_mul
    have : B_p ≤ B_p ^ 2 := le_pow_of_pos hBp1 (by decide)
    have : 1 ≤ B_p ^ 2 := olp hBp1
    omega
  have ht3' : t3 ≤ 900 * B_p ^ 3 := by
    have hax : (acc.length + xs.length + 10) ^ 3 ≤ B_p ^ 3 :=
      Nat.pow_le_pow_left (by dsimp only [B_p]; omega) 3
    have hfc10 : fieldsCost pre10 ≤ B_p := by
      simp only [pre10, fieldsCost_append, fieldsCost]; dsimp only [B_p]; omega
    have : B_p ≤ B_p ^ 3 := le_pow_of_pos hBp1 (by decide)
    have : 1 ≤ B_p ^ 3 := olp hBp1
    omega
  have ht4' : t4 ≤ 900 * B_p ^ 2 := by
    have hqcB : (q_cur.length + 5) ^ 2 ≤ 9 * B_p ^ 2 := by
      calc (q_cur.length + 5) ^ 2 ≤ (3 * B_p) ^ 2 :=
            Nat.pow_le_pow_left (by dsimp only [B_p] at *; omega) 2
        _ = 9 * B_p ^ 2 := by rw [Nat.mul_pow]
    have hfc11 : fieldsCost pre11 ≤ 2 * B_p := by
      simp only [pre11, fieldsCost_append, fieldsCost]; dsimp only [B_p]; omega
    have : B_p ≤ B_p ^ 2 := le_pow_of_pos hBp1 (by decide)
    have : 1 ≤ B_p ^ 2 := olp hBp1
    omega
  have htot : t1 + (t2 + (t3 + (t4 + t5))) ≤ 10 ^ 20 * B_p ^ 10 := by omega
  refine ⟨t1 + (t2 + (t3 + (t4 + t5))), M5, by dsimp only [B_p, P9, P4] at htot ⊢; exact htot, ?_⟩
  simpa only [pre11, P9, P4, List.cons_append, List.nil_append, List.append_assoc, Nat.add_assoc] using
    execComp e1 (execComp e2 (execComp e3 (execComp e4 e5)))

attribute [irreducible] selfRedStepBlock

/-- Single bit-extraction step of the bit-supplier trial: constructs
`unary acc.length ++ xs`, simulates candidate `(e, t)`, wipes the query field, and appends
`bsNextBit e t xs acc.length` to `acc`. -/
def bitSupplierStepBlock : Block 1 :=
  (pushFieldIrred 11).seq
    ((mapScanIrred 10 0 (fun _ => [true])).seq
      ((appendConstIrred 11 [false]).seq
        ((mapScanIrred 0 10 (fun c => [c])).seq
          (finishQueryCall false true))))

/-- `bitSupplierStepBlock` has strictly positive length. -/
theorem bitSupplierStepBlock_len_pos : 0 < bitSupplierStepBlock.len := by len_pos

/-- Execution specification and degree-10 step bound for `bitSupplierStepBlock` when
`e ≤ s` and `t ≤ s`. -/
theorem bitSupplierStepBlock_exec {p : Program}
    (xs u_n bf w_lim w_e w_t w_n acc : Word) (s e t : Nat)
    (he_le : e ≤ s) (ht_le : t ≤ s)
    {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed bitSupplierStepBlock p base exits) (M : Nat) :
    let P9 := [xs, u_n, bf, w_lim, List.replicate s true, w_e, List.replicate e true, w_t, List.replicate t true]
    let B_p := fieldsCost P9 + w_n.length + acc.length + xs.length + s + 30
    ∃ ts M', ts ≤ 10 ^ 20 * B_p ^ 10 ∧
      Executes (step p) (base, [], none, encodeFields (P9 ++ [w_n, acc]) ++ blanks M)
        ts (exits 0, [], none, encodeFields (P9 ++ [w_n, acc ++ [bsNextBit e t xs acc.length]]) ++ blanks M') := by
  dsimp only
  set P4 := [xs, u_n, bf, w_lim]
  set P9 := P4 ++ [List.replicate s true, w_e, List.replicate e true, w_t, List.replicate t true]
  set B_p := fieldsCost P9 + w_n.length + acc.length + xs.length + s + 30
  have hBp30 : 30 ≤ B_p := by dsimp only [B_p]; omega
  have hBp1 : 1 ≤ B_p := by omega
  unfold bitSupplierStepBlock at h
  have i1 := sl h
  have i2 := sl h.seq_right
  have i3 := sl h.seq_right.seq_right
  have i4 := sl h.seq_right.seq_right.seq_right
  have i5 := h.seq_right.seq_right.seq_right.seq_right
  set pre11 := P9 ++ [w_n, acc]
  obtain ⟨t1, M1, ht1, e1⟩ := pushFieldIrred_exec pre11 (by simp [pre11, P9, P4]) i1 [] M
  obtain ⟨t2, M2, ht2, e2⟩ := mapScanIrred_exec (P9 ++ [w_n]) [] (fun _ => [true]) acc []
    (by simp [P9, P4]) rfl i2 [] M1
  have hu_acc : [] ++ acc.flatMap (fun _ => [true]) = List.replicate acc.length true := by
    have h : ∀ l : Word, l.flatMap (fun _ => [true]) = List.replicate l.length true := by
      intro l; induction l with | nil => rfl | cons _ l ih => simp [ih, List.replicate_succ]
    simp [h]
  rw [hu_acc] at e2
  obtain ⟨t3, M3, ht3, e3⟩ := appendConstIrred_exec pre11 (List.replicate acc.length true) [false]
    (by simp [pre11, P9, P4]) i3 [] M2
  have hun_eq : List.replicate acc.length true ++ [false] = unary acc.length := rfl
  rw [hun_eq] at e3
  let mid10 := [u_n, bf, w_lim, List.replicate s true, w_e, List.replicate e true, w_t,
    List.replicate t true, w_n, acc]
  obtain ⟨t4, M4, ht4, e4⟩ := mapScanIrred_exec [] mid10 (fun c => [c]) xs (unary acc.length)
    rfl (by simp [mid10]) i4 [] M3
  simp only [flatMap_singleton_id] at e4
  set q_j := unary acc.length ++ xs
  obtain ⟨t5, M5, ht5, e5⟩ :=
    finishQueryCall_exec false true P4 rfl s e t w_e w_t w_n acc q_j he_le ht_le i5 M4
  rw [exits1_app, entry_seq, entry_of_pos (mapScanIrred_len_pos _ _ _)] at e1
  rw [exits1_app, entry_seq, entry_of_pos (appendConstIrred_len_pos _ _)] at e2
  rw [exits1_app, entry_seq, entry_of_pos (mapScanIrred_len_pos _ _ _)] at e3
  rw [exits1_app, entry_of_pos (finishQueryCall_len_pos false true)] at e4
  have he12_eq : encodeFields ((P9 ++ [w_n]) ++ (acc :: ([] ++ [[]]))) ++ blanks M1 =
      encodeFields (pre11 ++ [[]]) ++ blanks M1 := by
    simp [pre11, List.append_assoc]
  have he23_eq : encodeFields ((P9 ++ [w_n]) ++ (acc :: ([] ++ [List.replicate acc.length true]))) ++ blanks M2 =
      encodeFields (pre11 ++ [List.replicate acc.length true]) ++ blanks M2 := by
    simp [pre11, List.append_assoc]
  have he34_eq : encodeFields ([] ++ (xs :: (mid10 ++ [unary acc.length]))) ++ blanks M3 =
      encodeFields (pre11 ++ [unary acc.length]) ++ blanks M3 := rfl
  have he45_eq : encodeFields ([] ++ (xs :: (mid10 ++ [q_j]))) ++ blanks M4 =
      encodeFields (P9 ++ [w_n, acc, q_j]) ++ blanks M4 := rfl
  rw [he12_eq] at e2
  rw [he23_eq] at e2
  rw [he34_eq] at e4
  rw [he45_eq] at e4
  have hb_eq : (if decide (BinaryMachine.evalCode e q_j t = some true) then true else false) =
      bsNextBit e t xs acc.length := by
    simp [bsNextBit, q_j]
  rw [hb_eq] at e5
  have hqj_le : q_j.length = acc.length + 1 + xs.length := by simp [q_j, unary]; omega
  have hS5_le : fieldsCost P9 + w_n.length + acc.length + q_j.length + s + 30 ≤ 3 * B_p := by
    dsimp only [B_p]; omega
  have ht5' : t5 ≤ 2 * 10 ^ 12 * (3 * B_p) ^ 10 :=
    Nat.le_trans ht5 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hS5_le 10))
  have hpow3 : (3 * B_p) ^ 10 = 59049 * B_p ^ 10 := by rw [Nat.mul_pow]
  rw [hpow3] at ht5'
  have hB2_10 : B_p ^ 2 ≤ B_p ^ 10 := Nat.pow_le_pow_right hBp1 (by decide)
  have ht14 : t1 + (t2 + (t3 + t4)) ≤ 100 * B_p ^ 2 := by
    have hfc_mid : fieldsCost mid10 ≤ B_p := by
      have : fieldsCost P9 = (xs.length + 2) + fieldsCost [u_n, bf, w_lim, List.replicate s true,
          w_e, List.replicate e true, w_t, List.replicate t true] := by
        simp only [P9, P4, fieldsCost_append, fieldsCost, List.cons_append, List.nil_append, Nat.add_assoc]
      simp only [mid10, fieldsCost_append, fieldsCost] at *
      dsimp only [B_p]; omega
    simp only [pre11, fieldsCost_append, fieldsCost, List.length_nil, List.length_singleton,
      List.length_replicate, unary_length, max_self] at ht1 ht2 ht3 ht4
    have hx1 : xs.length + 1 ≤ B_p := by dsimp only [B_p]; omega
    have ha1 : acc.length + 1 ≤ B_p := by dsimp only [B_p]; omega
    have hwB : w_n.length + acc.length + fieldsCost P9 ≤ B_p := by dsimp only [B_p]; omega
    have ht2_mul : (acc.length + 1) *
        (2 * acc.length + 2 * 0 + 2 * (0 + acc.length * (1 + 1)) + 3 * (1 + 1) + 16) ≤
        B_p * (10 * B_p) := Nat.mul_le_mul ha1 (by omega)
    have ht4_mul : (xs.length + 1) *
        (2 * xs.length + 2 * fieldsCost mid10 + 2 * (acc.length + 1 + xs.length * (1 + 1)) + 3 * (1 + 1) + 16) ≤
        B_p * (12 * B_p) := Nat.mul_le_mul hx1 (by omega)
    have h10B : B_p * (10 * B_p) = 10 * B_p ^ 2 := mul_const_sq 10 B_p
    have h12B : B_p * (12 * B_p) = 12 * B_p ^ 2 := mul_const_sq 12 B_p
    rw [h10B] at ht2_mul
    rw [h12B] at ht4_mul
    have : B_p ≤ B_p ^ 2 := le_pow_of_pos hBp1 (by decide)
    have : 1 ≤ B_p ^ 2 := olp hBp1
    omega
  have h1_B10 : 1 ≤ B_p ^ 10 := olp hBp1
  have htot : t1 + (t2 + (t3 + (t4 + t5))) ≤ 10 ^ 20 * B_p ^ 10 := by omega
  refine ⟨t1 + (t2 + (t3 + (t4 + t5))), M5, by dsimp only [B_p, P9, P4] at htot ⊢; exact htot, ?_⟩
  simpa only [pre11, P9, P4, List.cons_append, List.nil_append, List.append_assoc, Nat.add_assoc] using
    execComp e1 (execComp e2 (execComp e3 (execComp e4 e5)))

attribute [irreducible] bitSupplierStepBlock

/-- Runs `stepBlk` `n` times (driven by a copy of `1^n`) to build a candidate `n`-bit
assignment, verifies it on `xs` via `verifyFormulaBlock 9`, and either exits `1` on acceptance
or wipes the two scratch fields and exits `0`. -/
def runExtractAndVerify (stepBlk : Block 1) : Block 2 :=
  (pushFieldIrred 9).seq
    ((mapScanIrred 1 7 (fun c => [c])).seq
      ((pushFieldIrred 10).seq
        ((runWheelAt 9 stepBlk).seq
          (seq3 (verifyFormulaBlock 9)
            ((wipeFieldsIrred 9 2).retarget (fun _ => 0))
            ((wipeFieldsIrred 9 2).retarget (fun _ => 0))
            (passJump 1)))))

/-- `runExtractAndVerify stepBlk` has strictly positive length. -/
theorem runExtractAndVerify_len_pos (stepBlk : Block 1) :
    0 < (runExtractAndVerify stepBlk).len := by len_pos

/-- Execution specification for `runExtractAndVerify stepBlk`: extracts `seqFn n`,
evaluates `f` on that assignment, and exits `1` if `f` evaluates to `true` or restores `P9` and
exits `0` otherwise. -/
theorem runExtractAndVerify_exec {p : Program} {n : Nat} (f : Formula n)
    (stepBlk : Block 1) (hpos : 0 < stepBlk.len)
    (seqFn : Nat → Word) (hseq0 : seqFn 0 = []) (hseq_len : ∀ j, (seqFn j).length = j)
    (bf w_lim w_e w_t : Word) (s e t : Nat)
    (hstep : ∀ (j : Nat) {bI eI : _}, j < n → Installed stepBlk p bI eI →
      ∀ (w_st : Word) (M_c : Nat), w_st.length = n →
        let P9 := [encodeFormula f, List.replicate n true, bf, w_lim, List.replicate s true,
          w_e, List.replicate e true, w_t, List.replicate t true]
        let B_p := fieldsCost P9 + n + j + (encodeFormula f).length + s + 30
        ∃ t_s M_n, t_s ≤ 10 ^ 20 * B_p ^ 10 ∧
          Executes (step p) (bI, [], none, encodeFields (P9 ++ [w_st, seqFn j]) ++ blanks M_c)
            t_s (eI 0, [], none, encodeFields (P9 ++ [w_st, seqFn (j + 1)]) ++ blanks M_n))
    {base : Nat} {exits : Fin 2 → Nat}
    (h : Installed (runExtractAndVerify stepBlk) p base exits) (M : Nat) :
    let xs := encodeFormula f
    let P9 := [xs, List.replicate n true, bf, w_lim, List.replicate s true,
      w_e, List.replicate e true, w_t, List.replicate t true]
    let B_g := fieldsCost P9 + xs.length + s + 30
    let a_cand : Assignment n := fun i => (PNP.BinaryCounter.value (seqFn n)).testBit i.val
    if f.eval a_cand = true then
      ∃ tf td_ok, tf ≤ 10 ^ 26 * B_g ^ 11 ∧
        Executes (step p) (base, [], none, encodeFields P9 ++ blanks M) tf (exits 1, td_ok)
    else
      ∃ tf M', tf ≤ 10 ^ 26 * B_g ^ 11 ∧
        Executes (step p) (base, [], none, encodeFields P9 ++ blanks M)
          tf (exits 0, [], none, encodeFields P9 ++ blanks M') := by
  dsimp only
  set xs := encodeFormula f
  set u_n := List.replicate n true
  set P9 := [xs, u_n, bf, w_lim, List.replicate s true, w_e, List.replicate e true, w_t, List.replicate t true]
  set B_g := fieldsCost P9 + xs.length + s + 30
  have hBg30 : 30 ≤ B_g := by dsimp only [B_g]; omega
  have hBg1 : 1 ≤ B_g := by omega
  have hn_xs : n < xs.length := by simp [xs, encodeFormula, unary]
  unfold runExtractAndVerify at h
  have i1 := sl h
  have i2 := sl h.seq_right
  have i3 := sl h.seq_right.seq_right
  have iWh := sl h.seq_right.seq_right.seq_right
  obtain ⟨iVf, iW0, iW1, iOk⟩ := s3p h.seq_right.seq_right.seq_right.seq_right
  obtain ⟨t1, M1, ht1, e1⟩ := pushFieldIrred_exec P9 (by simp [P9]) i1 [] M
  let mid7 := [bf, w_lim, List.replicate s true, w_e, List.replicate e true, w_t, List.replicate t true]
  obtain ⟨t2, M2, ht2, e2⟩ := mapScanIrred_exec [xs] mid7 (fun c => [c]) u_n [] rfl (by simp [mid7]) i2 [] M1
  simp only [List.nil_append, flatMap_singleton_id] at e2
  obtain ⟨t3, M3, ht3, e3⟩ := pushFieldIrred_exec (P9 ++ [u_n]) (by simp [P9]) i3 [] M2
  let Rel (j : Nat) (R_c : List Symbol) : Prop := ∃ M_c, R_c = encodeFields [seqFn j] ++ blanks M_c
  set stepBnd := 10 ^ 20 * (3 * B_g) ^ 10
  obtain ⟨t4, R_f, ht4, ⟨M4, rfl⟩, e4⟩ :=
    runWheelAt_exec hpos P9 n Rel stepBnd
      (fun j _ _ hj hiSt w_st R_in hw_len ⟨Mc, hRin⟩ => by
        subst hRin
        obtain ⟨ts, Mn, hts, hexs⟩ := hstep j hj hiSt w_st Mc hw_len
        have hBp_le : fieldsCost P9 + n + j + xs.length + s + 30 ≤ 3 * B_g := by
          dsimp only [B_g]; omega
        have hts' : ts ≤ stepBnd :=
          Nat.le_trans hts (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hBp_le 10))
        have h1 : encodeFields (P9 ++ [w_st, seqFn j]) ++ blanks Mc =
            encodeFields P9 ++ (w_st.map some ++ none :: (encodeFields [seqFn j] ++ blanks Mc)) := by
          simp [encodeFields_append, List.append_assoc]
        have h2 : encodeFields (P9 ++ [w_st, seqFn (j + 1)]) ++ blanks Mn =
            encodeFields P9 ++ (w_st.map some ++ none :: (encodeFields [seqFn (j + 1)] ++ blanks Mn)) := by
          simp [encodeFields_append, List.append_assoc]
        rw [h1, h2] at hexs
        exact ⟨ts, _, hts', ⟨Mn, rfl⟩, hexs⟩)
      iWh (encodeFields [[]] ++ blanks M3) ⟨M3, by simp [hseq0]⟩
  let mid9 := [u_n, bf, w_lim, List.replicate s true, w_e, List.replicate e true, w_t,
    List.replicate t true, u_n]
  have hvf := verifyFormulaBlock_exec mid9 iVf (encodeBody f) (seqFn n) [] M4
  dsimp only at hvf
  obtain ⟨t5, M5, ht5, e5⟩ := hvf
  have hxs_form : List.replicate (seqFn n).length true ++ false :: encodeBody f = xs := by
    rw [hseq_len n]; simp [xs, encodeFormula, unary]
  simp only [hxs_form] at e5 ht5
  have hdec_xs : decodeFormula xs = some ⟨n, f⟩ := by simp [xs, decodeFormula_encodeFormula]
  simp only [hdec_xs] at e5
  rw [exits1_app, entry_seq, entry_of_pos (mapScanIrred_len_pos _ _ _)] at e1
  rw [exits1_app, entry_seq, entry_of_pos (pushFieldIrred_len_pos _)] at e2
  rw [exits1_app, entry_seq, entry_of_pos (runWheelAt_len_pos _ _)] at e3
  rw [exits1_app, entry_of_pos (by len_pos)] at e4
  have he12_eq : encodeFields ([xs] ++ (u_n :: (mid7 ++ [[]]))) ++ blanks M1 =
      encodeFields (P9 ++ [[]]) ++ blanks M1 := rfl
  have he23_eq : encodeFields ([xs] ++ (u_n :: (mid7 ++ [u_n]))) ++ blanks M2 =
      encodeFields (P9 ++ [u_n]) ++ blanks M2 := rfl
  have he34_eq : encodeFields ((P9 ++ [u_n]) ++ [[]]) ++ blanks M3 =
      encodeFields P9 ++ (encodeFields [u_n] ++ (encodeFields [[]] ++ blanks M3)) := by
    simp [u_n, encodeFields_append, List.append_assoc]
  have he45_eq : encodeFields P9 ++ (encodeFields [u_n] ++ (encodeFields [seqFn n] ++ blanks M4)) =
      encodeFields (xs :: (mid9 ++ [seqFn n])) ++ blanks M4 := by
    rw [← List.append_assoc, ← encodeFields_append, ← List.append_assoc, ← encodeFields_append]; rfl
  rw [he12_eq] at e2
  rw [he23_eq] at e2
  rw [he34_eq] at e3
  rw [he45_eq] at e4
  have he15 := execComp e1 (execComp e2 (execComp e3 (execComp e4 e5)))
  have hBg1_10 : B_g ≤ B_g ^ 10 := le_pow_of_pos hBg1 (by decide)
  have h1_Bg10 : 1 ≤ B_g ^ 10 := olp hBg1
  have hBg2_11 : B_g ^ 2 ≤ B_g ^ 11 := Nat.pow_le_pow_right hBg1 (by decide)
  have hBg3_11 : B_g ^ 3 ≤ B_g ^ 11 := Nat.pow_le_pow_right hBg1 (by decide)
  have hBg1_11 : B_g ≤ B_g ^ 11 := le_pow_of_pos hBg1 (by decide)
  have h1_Bg11 : 1 ≤ B_g ^ 11 := olp hBg1
  have ht123 : t1 + (t2 + t3) ≤ 100 * B_g ^ 2 := by
    have hfc_m7 : fieldsCost mid7 ≤ B_g := by
      dsimp only [B_g]
      simp only [P9, mid7, fieldsCost_append, fieldsCost]
      omega
    simp only [P9, fieldsCost_append, fieldsCost, List.length_nil, List.length_singleton,
      u_n, List.length_replicate, max_self] at ht1 ht2 ht3
    have hn1 : n + 1 ≤ B_g := by dsimp only [B_g]; omega
    have hx_le : xs.length ≤ B_g := by dsimp only [B_g]; omega
    have hfp9_le : fieldsCost P9 ≤ B_g := by dsimp only [B_g]; omega
    simp only [P9, fieldsCost_append, fieldsCost, u_n, List.length_replicate] at hfp9_le
    have ht2_mul : (n + 1) *
        (2 * n + 2 * fieldsCost mid7 + 2 * (0 + n * (1 + 1)) + 3 * (1 + 1) + 16) ≤
        B_g * (10 * B_g) := Nat.mul_le_mul hn1 (by omega)
    rw [mul_const_sq 10 B_g] at ht2_mul
    have : B_g ≤ B_g ^ 2 := le_pow_of_pos hBg1 (by decide)
    have : 1 ≤ B_g ^ 2 := olp hBg1
    omega
  have ht4' : t4 ≤ 7 * 10 ^ 24 * B_g ^ 11 := by
    have hpow3 : (3 * B_g) ^ 10 = 59049 * B_g ^ 10 := by rw [Nat.mul_pow]
    have hcap_le : 2 * fieldsCost P9 + (3 * n + 4) + 1 + stepBnd ≤ 7 * 10 ^ 24 * B_g ^ 10 := by
      have hlin : 2 * fieldsCost P9 + (3 * n + 4) + 1 ≤ 6 * B_g := by dsimp only [B_g]; omega
      dsimp only [stepBnd]
      rw [hpow3]
      omega
    have hn1_le : n + 1 ≤ B_g := by dsimp only [B_g]; omega
    calc t4 ≤ (n + 1) * (2 * fieldsCost P9 + (3 * n + 4) + 1 + stepBnd) := ht4
      _ ≤ B_g * (7 * 10 ^ 24 * B_g ^ 10) := Nat.mul_le_mul hn1_le hcap_le
      _ = 7 * 10 ^ 24 * B_g ^ 11 := mul_const_pow_succ (7 * 10 ^ 24) B_g 10
  have ht5' : t5 ≤ 13500 * B_g ^ 11 := by
    have hxs_fp9 : xs.length ≤ fieldsCost P9 := by simp only [P9, fieldsCost]; omega
    have hfc_m9 : fieldsCost mid9 ≤ 2 * B_g := by
      dsimp only [B_g]
      simp only [P9, mid9, u_n, fieldsCost_append, fieldsCost, List.length_replicate]
      omega
    have hS5_le : xs.length + fieldsCost mid9 + (seqFn n).length + 10 ≤ 3 * B_g := by
      rw [hseq_len n]; dsimp only [B_g]; omega
    have ht5a : t5 ≤ 500 * (3 * B_g) ^ 3 :=
      Nat.le_trans ht5 (Nat.mul_le_mul_left 500 (Nat.pow_le_pow_left hS5_le 3))
    have hpow3_3 : (3 * B_g) ^ 3 = 27 * B_g ^ 3 := by rw [Nat.mul_pow]
    rw [hpow3_3] at ht5a
    omega
  set a_cand : Assignment n := fun i => (PNP.BinaryCounter.value (seqFn n)).testBit i.val
  cases h_ev : f.eval a_cand
  · simp only [h_ev, Bool.false_eq_true, ↓reduceIte, optBoolExit, exits3_one] at he15 ⊢
    rw [entry_of_pos (by len_pos)] at he15
    obtain ⟨t6, M6, ht6, e6⟩ :=
      wipeFieldsIrred_exec P9 [u_n, seqFn n] (by simp [P9]) rfl iW1.retarget [] M5
    have he56_eq : encodeFields (xs :: (mid9 ++ [seqFn n])) ++ blanks M5 =
        encodeFields (P9 ++ [u_n, seqFn n]) ++ blanks M5 := rfl
    rw [he56_eq] at he15
    have ht6' : t6 ≤ 20 * B_g := by
      dsimp only [B_g]
      simp only [fieldsCost, u_n, List.length_replicate, hseq_len] at ht6 ⊢
      omega
    have htot : t1 + (t2 + (t3 + (t4 + t5))) + t6 ≤ 10 ^ 26 * B_g ^ 11 := by omega
    exact ⟨_, M6, by dsimp only [B_g, P9, u_n, xs] at htot ⊢; exact htot, execComp he15 e6⟩
  · simp only [h_ev, ↓reduceIte, optBoolExit, exits3_two] at he15 ⊢
    rw [entry_of_pos (passJump_len_pos 1)] at he15
    have e6 := passJump_exec iOk ([], none, encodeFields (xs :: (mid9 ++ [seqFn n])) ++ blanks M5)
    have htot : t1 + (t2 + (t3 + (t4 + t5))) + 1 ≤ 10 ^ 26 * B_g ^ 11 := by omega
    exact ⟨_, _, by dsimp only [B_g, P9, u_n, xs] at htot ⊢; exact htot, execComp he15 e6⟩

attribute [irreducible] runExtractAndVerify

/-- Extracts an `n`-bit assignment via `selfRedStepBlock` (self-reduction) and verifies
it against `f`. -/
def selfRedTrialBlock : Block 2 := runExtractAndVerify selfRedStepBlock
/-- Extracts an `n`-bit assignment via `bitSupplierStepBlock` (direct bit queries) and
verifies it against `f`. -/
def bitSupplierTrialBlock : Block 2 := runExtractAndVerify bitSupplierStepBlock

/-- Attempts `selfRedTrialBlock` first and, if it fails, falls back to
`bitSupplierTrialBlock`; exits `1` iff either trial finds a verified satisfying assignment. -/
def bothTrialsBlock : Block 2 :=
  selfRedTrialBlock.seq2 bitSupplierTrialBlock (passJump 1)

/-- `bothTrialsBlock` has strictly positive length. -/
theorem bothTrialsBlock_len_pos : 0 < bothTrialsBlock.len := by len_pos

/-- Execution specification of `bothTrialsBlock`: exits `1` iff
`FiniteSearch.verifiedAt (simStream e) f t || f.eval (fun i => bsNextBit e t xs i.val)` is
`true`, otherwise preserves `P9` and exits `0` within `3 * 10 ^ 26 * B_g ^ 11` steps. -/
theorem bothTrialsBlock_exec {p : Program} {n : Nat} (f : Formula n)
    (bf w_lim w_e w_t : Word) (s e t : Nat) (he_le : e ≤ s) (ht_le : t ≤ s)
    {base : Nat} {exits : Fin 2 → Nat}
    (h : Installed bothTrialsBlock p base exits) (M : Nat) :
    let xs := encodeFormula f
    let P9 := [xs, List.replicate n true, bf, w_lim, List.replicate s true,
      w_e, List.replicate e true, w_t, List.replicate t true]
    let B_g := fieldsCost P9 + xs.length + s + 30
    let ok : Bool :=
      FiniteSearch.verifiedAt (simStream e) f t ||
        f.eval (fun i => bsNextBit e t xs i.val)
    if ok = true then
      ∃ tf td_ok, tf ≤ 3 * 10 ^ 26 * B_g ^ 11 ∧
        Executes (step p) (base, [], none, encodeFields P9 ++ blanks M) tf (exits 1, td_ok)
    else
      ∃ tf M', tf ≤ 3 * 10 ^ 26 * B_g ^ 11 ∧
        Executes (step p) (base, [], none, encodeFields P9 ++ blanks M)
          tf (exits 0, [], none, encodeFields P9 ++ blanks M') := by
  dsimp only
  set xs := encodeFormula f
  set P9 := [xs, List.replicate n true, bf, w_lim, List.replicate s true,
    w_e, List.replicate e true, w_t, List.replicate t true]
  set B_g := fieldsCost P9 + xs.length + s + 30
  have hBg1 : 1 ≤ B_g := by dsimp only [B_g]; omega
  have h1_Bg11 : 1 ≤ B_g ^ 11 := olp hBg1
  unfold bothTrialsBlock selfRedTrialBlock bitSupplierTrialBlock at h
  obtain ⟨iSr, iBs, iOk⟩ := s2p h
  have hsr := runExtractAndVerify_exec f selfRedStepBlock selfRedStepBlock_len_pos
    (srSeq e t xs) rfl (srSeq_length e t xs) bf w_lim w_e w_t s e t
    (fun j _ _ _ hiSt w_st Mc hw_len => by
      obtain ⟨ts, Mn, hts, hexs⟩ :=
        selfRedStepBlock_exec xs (List.replicate n true) bf w_lim w_e w_t w_st (srSeq e t xs j) s e t
          he_le ht_le hiSt Mc
      rw [hw_len, srSeq_length] at hts
      exact ⟨ts, Mn, hts, hexs⟩)
    iSr M
  have hsr_a : (fun i : Fin n => (PNP.BinaryCounter.value (srSeq e t xs n)).testBit i.val) =
      FiniteSearch.extract (simCandidate e t) f := by
    rw [srSeq_eq_ofFn_extract]
    exact list_ofFn_testBit_eq _
  simp only [hsr_a] at hsr
  cases h1 : f.eval (FiniteSearch.extract (simCandidate e t) f)
  · simp only [h1, Bool.false_eq_true, ↓reduceIte, verifiedAt_simStream, Bool.false_or,
      exits2_zero] at hsr ⊢
    obtain ⟨t1, M1, ht1, e1⟩ := hsr
    rw [entry_of_pos (runExtractAndVerify_len_pos _)] at e1
    have hbs := runExtractAndVerify_exec f bitSupplierStepBlock bitSupplierStepBlock_len_pos
      (bsSeq e t xs) rfl (bsSeq_length e t xs) bf w_lim w_e w_t s e t
      (fun j _ _ _ hiSt w_st Mc hw_len => by
        obtain ⟨ts, Mn, hts, hexs⟩ :=
          bitSupplierStepBlock_exec xs (List.replicate n true) bf w_lim w_e w_t w_st (bsSeq e t xs j) s e t
            he_le ht_le hiSt Mc
        rw [hw_len, bsSeq_length] at hts
        rw [bsSeq_length] at hexs
        exact ⟨ts, Mn, hts, hexs⟩)
      iBs M1
    have hbs_a : (fun i : Fin n => (PNP.BinaryCounter.value (bsSeq e t xs n)).testBit i.val) =
        (fun i : Fin n => bsNextBit e t xs i.val) := by
      rw [bsSeq_eq_ofFn]
      exact list_ofFn_testBit_eq _
    simp only [hbs_a] at hbs
    cases h2 : f.eval (fun i => bsNextBit e t xs i.val)
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hbs ⊢
      obtain ⟨t2, M2, ht2, e2⟩ := hbs
      have htot : t1 + t2 ≤ 3 * 10 ^ 26 * B_g ^ 11 := by
        change t1 ≤ 10 ^ 26 * B_g ^ 11 at ht1
        change t2 ≤ 10 ^ 26 * B_g ^ 11 at ht2
        omega
      exact ⟨t1 + t2, M2, htot, execComp e1 e2⟩
    · simp only [h2, ↓reduceIte] at hbs ⊢
      obtain ⟨t2, td_ok, ht2, e2⟩ := hbs
      have htot : t1 + t2 ≤ 3 * 10 ^ 26 * B_g ^ 11 := by
        change t1 ≤ 10 ^ 26 * B_g ^ 11 at ht1
        change t2 ≤ 10 ^ 26 * B_g ^ 11 at ht2
        omega
      exact ⟨t1 + t2, td_ok, htot, execComp e1 e2⟩
  · simp only [h1, ↓reduceIte, verifiedAt_simStream, Bool.true_or, exits2_one] at hsr ⊢
    obtain ⟨t1, td_ok, ht1, e1⟩ := hsr
    rw [entry_of_pos (passJump_len_pos 1)] at e1
    have e2 := passJump_exec iOk td_ok
    have htot : t1 + 1 ≤ 3 * 10 ^ 26 * B_g ^ 11 := by
      change t1 ≤ 10 ^ 26 * B_g ^ 11 at ht1
      omega
    exact ⟨t1 + 1, td_ok, htot, execComp e1 e2⟩

attribute [irreducible] selfRedTrialBlock bitSupplierTrialBlock bothTrialsBlock

/-- Pure predicate capturing whether candidate `(e, t)` yields a verified satisfying
assignment for `f` via either self-reduction (`simStream e`) or bit-supplier queries
(`bsNextBit`). -/
def trialOk {n : Nat} (f : Formula n) (e t : Nat) : Bool :=
  FiniteSearch.verifiedAt (simStream e) f t ||
    f.eval (fun i => bsNextBit e t (encodeFormula f) i.val)

/-- Soundness of `trialOk`: if `trialOk f e t = true`, then `f` is satisfiable. -/
theorem satisfiable_of_trialOk {n : Nat} {f : Formula n} {e t : Nat}
    (h : trialOk f e t = true) : FiniteSearch.Satisfiable f := by
  unfold trialOk at h
  rcases Bool.or_eq_true_iff.mp h with h1 | h2
  · rw [verifiedAt_simStream] at h1
    exact ⟨_, h1⟩
  · exact ⟨_, h2⟩

/-- One iteration of the inner fuel loop (`t = 0 .. s`): runs `bothTrialsBlock`,
exiting `1` on a verified witness or incrementing the unary fuel field `1^t ↦ 1^(t + 1)` and
exiting `0`. -/
def innerTStepBlock : Block 2 :=
  bothTrialsBlock.seq2 ((appendConstIrred 8 [true]).retarget (fun _ => 0)) (passJump 1)

/-- `innerTStepBlock` has strictly positive length. -/
theorem innerTStepBlock_len_pos : 0 < innerTStepBlock.len := by len_pos

/-- Execution specification of `innerTStepBlock`: exits `1` iff `trialOk f e t = true`,
otherwise advances `1^t` to `1^(t + 1)` and exits `0` within `2 * 10 ^ 34 * B_s ^ 11` steps. -/
theorem innerTStepBlock_exec {p : Program} {n : Nat} (f : Formula n)
    (bf w_lim w_e w_t : Word) (s e t : Nat)
    (he_le : e ≤ s) (ht_le : t ≤ s) (hwe : w_e.length = s + 1) (hwt : w_t.length = s + 1)
    {base : Nat} {exits : Fin 2 → Nat}
    (h : Installed innerTStepBlock p base exits) (M : Nat) :
    let xs := encodeFormula f
    let P5 := [xs, List.replicate n true, bf, w_lim, List.replicate s true]
    let P8 := P5 ++ [w_e, List.replicate e true, w_t]
    let B_s := fieldsCost P5 + xs.length + s + 30
    if trialOk f e t = true then
      ∃ tf td_ok, tf ≤ 2 * 10 ^ 34 * B_s ^ 11 ∧
        Executes (step p) (base, [], none, encodeFields (P8 ++ [List.replicate t true]) ++ blanks M)
          tf (exits 1, td_ok)
    else
      ∃ tf M', tf ≤ 2 * 10 ^ 34 * B_s ^ 11 ∧
        Executes (step p) (base, [], none, encodeFields (P8 ++ [List.replicate t true]) ++ blanks M)
          tf (exits 0, [], none, encodeFields (P8 ++ [List.replicate (t + 1) true]) ++ blanks M') := by
  dsimp only
  set xs := encodeFormula f
  set P5 := [xs, List.replicate n true, bf, w_lim, List.replicate s true]
  set P8 := P5 ++ [w_e, List.replicate e true, w_t]
  set B_s := fieldsCost P5 + xs.length + s + 30
  have hBs30 : 30 ≤ B_s := by dsimp only [B_s]; omega
  have hBs1 : 1 ≤ B_s := by omega
  have hBs1_11 : B_s ≤ B_s ^ 11 := le_pow_of_pos hBs1 (by decide)
  have h1_Bs11 : 1 ≤ B_s ^ 11 := olp hBs1
  unfold innerTStepBlock at h
  obtain ⟨iBt, iInc, iOk⟩ := s2p h
  have hbt := bothTrialsBlock_exec f bf w_lim w_e w_t s e t he_le ht_le iBt M
  dsimp only at hbt
  have hP9_eq : [xs, List.replicate n true, bf, w_lim, List.replicate s true,
      w_e, List.replicate e true, w_t, List.replicate t true] = P8 ++ [List.replicate t true] := by
    simp [P8, P5, List.append_assoc]
  set B_g := fieldsCost [xs, List.replicate n true, bf, w_lim, List.replicate s true,
      w_e, List.replicate e true, w_t, List.replicate t true] + xs.length + s + 30
  have hBg_le : B_g ≤ 5 * B_s := by
    dsimp only [B_g, B_s]
    rw [hP9_eq]
    simp only [P8, fieldsCost_append, fieldsCost, hwe, hwt, List.length_replicate]
    omega
  have hBg11 : 3 * 10 ^ 26 * B_g ^ 11 ≤ 15 * 10 ^ 33 * B_s ^ 11 := by
    have hp5 : B_g ^ 11 ≤ 48828125 * B_s ^ 11 := by
      calc B_g ^ 11 ≤ (5 * B_s) ^ 11 := Nat.pow_le_pow_left hBg_le 11
        _ = 48828125 * B_s ^ 11 := by rw [Nat.mul_pow]
    omega
  have hok_eq : (FiniteSearch.verifiedAt (simStream e) f t || f.eval (fun i => bsNextBit e t xs i.val)) =
      trialOk f e t := rfl
  rw [hok_eq] at hbt
  cases hok : trialOk f e t
  · simp only [hok, Bool.false_eq_true, ↓reduceIte, exits2_zero] at hbt ⊢
    obtain ⟨t1, M1, ht1, e1⟩ := hbt
    change t1 ≤ 3 * 10 ^ 26 * B_g ^ 11 at ht1
    rw [hP9_eq, entry_of_pos (by len_pos)] at e1
    obtain ⟨t2, M2, ht2, e2⟩ :=
      appendConstIrred_exec P8 (List.replicate t true) [true] (by simp [P8, P5]) iInc.retarget [] M1
    have hrep_t : List.replicate t true ++ [true] = List.replicate (t + 1) true := by
      simp [List.replicate_succ']
    rw [hrep_t] at e2
    have ht2' : t2 ≤ 20 * B_s := by
      dsimp only [B_s]
      simp only [P8, fieldsCost_append, fieldsCost, hwe, hwt, List.length_replicate,
        List.length_singleton] at ht2 ⊢
      omega
    exact ⟨t1 + t2, M2, by omega, execComp e1 e2⟩
  · simp only [hok, ↓reduceIte, exits2_one] at hbt ⊢
    obtain ⟨t1, td_ok, ht1, e1⟩ := hbt
    change t1 ≤ 3 * 10 ^ 26 * B_g ^ 11 at ht1
    rw [hP9_eq, entry_of_pos (passJump_len_pos 1)] at e1
    have e2 := passJump_exec iOk td_ok
    exact ⟨t1 + 1, td_ok, by omega, execComp e1 e2⟩

attribute [irreducible] innerTStepBlock

/-- One iteration of the outer candidate-program loop (`e = 0 .. s`): sweeps
`innerTStepBlock` over `t = 0 .. s`, exiting `1` as soon as a witness is verified or wiping the
fuel wheel/counter, incrementing `1^e ↦ 1^(e + 1)`, and exiting `0`. -/
def outerEStepBlock : Block 2 :=
  (pushFieldIrred 7).seq
    ((appendConstIrred 7 [true]).seq
      ((mapScanIrred 4 2 (fun _ => [true])).seq
        ((pushFieldIrred 8).seq
          ((runWheelAt2 7 innerTStepBlock).seq2
            (((wipeFieldsIrred 7 2).seq (appendConstIrred 6 [true])).retarget (fun _ => 0))
            (passJump 1)))))

/-- `outerEStepBlock` has strictly positive length. -/
theorem outerEStepBlock_len_pos : 0 < outerEStepBlock.len := by len_pos

/-- Dichotomy execution lemma for `outerEStepBlock`: either exits `1` with a verified
satisfiability witness (`Satisfiable f`), or verifies `∀ t ≤ s, trialOk f e t = false`,
advances `1^e` to `1^(e + 1)`, and exits `0`. -/
theorem outerEStepBlock_exec {p : Program} {n : Nat} (f : Formula n)
    (bf w_lim w_e : Word) (s e : Nat) (he_le : e ≤ s) (hwe : w_e.length = s + 1)
    {base : Nat} {exits : Fin 2 → Nat}
    (h : Installed outerEStepBlock p base exits) (M : Nat) :
    let xs := encodeFormula f
    let P5 := [xs, List.replicate n true, bf, w_lim, List.replicate s true]
    let B_s := fieldsCost P5 + xs.length + s + 30
    (∃ tf td_ok, tf ≤ 4 * 10 ^ 34 * B_s ^ 12 ∧ FiniteSearch.Satisfiable f ∧
      Executes (step p) (base, [], none, encodeFields (P5 ++ [w_e, List.replicate e true]) ++ blanks M)
        tf (exits 1, td_ok)) ∨
    (∃ tf M', tf ≤ 4 * 10 ^ 34 * B_s ^ 12 ∧ (∀ t ≤ s, trialOk f e t = false) ∧
      Executes (step p) (base, [], none, encodeFields (P5 ++ [w_e, List.replicate e true]) ++ blanks M)
        tf (exits 0, [], none, encodeFields (P5 ++ [w_e, List.replicate (e + 1) true]) ++ blanks M')) := by
  dsimp only
  set xs := encodeFormula f
  set P4 := [xs, List.replicate n true, bf, w_lim]
  set P5 := P4 ++ [List.replicate s true]
  set pre7 := P5 ++ [w_e, List.replicate e true]
  set B_s := fieldsCost P5 + xs.length + s + 30
  have hBs30 : 30 ≤ B_s := by dsimp only [B_s]; omega
  have hBs1 : 1 ≤ B_s := by omega
  have hBs1_11 : B_s ≤ B_s ^ 11 := le_pow_of_pos hBs1 (by decide)
  have h1_Bs11 : 1 ≤ B_s ^ 11 := olp hBs1
  have hBs2_12 : B_s ^ 2 ≤ B_s ^ 12 := Nat.pow_le_pow_right hBs1 (by decide)
  have hBs1_12 : B_s ≤ B_s ^ 12 := le_pow_of_pos hBs1 (by decide)
  have h1_Bs12 : 1 ≤ B_s ^ 12 := olp hBs1
  unfold outerEStepBlock at h
  have i1 := sl h
  have i2 := sl h.seq_right
  have i3 := sl h.seq_right.seq_right
  have i4 := sl h.seq_right.seq_right.seq_right
  obtain ⟨iWh, iC0, iC1⟩ := s2p h.seq_right.seq_right.seq_right.seq_right
  obtain ⟨t1, M1, ht1, e1⟩ := pushFieldIrred_exec pre7 (by simp [pre7, P5, P4]) i1 [] M
  obtain ⟨t2, M2, ht2, e2⟩ := appendConstIrred_exec pre7 [] [true] (by simp [pre7, P5, P4]) i2 [] M1
  simp only [List.nil_append] at e2
  obtain ⟨t3, M3, ht3, e3⟩ :=
    mapScanIrred_exec P4 [w_e, List.replicate e true] (fun _ => [true]) (List.replicate s true) [true]
      (by simp [P4]) rfl i3 [] M2
  have hfl_s : [true] ++ (List.replicate s true).flatMap (fun _ => [true]) = List.replicate (s + 1) true := by
    rw [replicate_flatMap_const, replicate_flatten_singleton]
    simp [List.replicate_succ]
  rw [hfl_s] at e3
  obtain ⟨t4, M4, ht4, e4⟩ :=
    pushFieldIrred_exec (pre7 ++ [List.replicate (s + 1) true]) (by simp [pre7, P5, P4]) i4 [] M3
  rw [exits1_app, entry_seq, entry_of_pos (appendConstIrred_len_pos _ _)] at e1
  rw [exits1_app, entry_seq, entry_of_pos (mapScanIrred_len_pos _ _ _)] at e2
  rw [exits1_app, entry_seq, entry_of_pos (pushFieldIrred_len_pos _)] at e3
  rw [exits1_app, entry_of_pos (by len_pos)] at e4
  have he23_eq : encodeFields (P4 ++ (List.replicate s true :: ([w_e, List.replicate e true] ++ [[true]]))) ++ blanks M2 =
      encodeFields (pre7 ++ [[true]]) ++ blanks M2 := by
    simp [pre7, P5, List.append_assoc]
  have he34_eq : encodeFields (P4 ++ (List.replicate s true :: ([w_e, List.replicate e true] ++ [List.replicate (s + 1) true]))) ++ blanks M3 =
      encodeFields (pre7 ++ [List.replicate (s + 1) true]) ++ blanks M3 := by
    simp [pre7, P5, List.append_assoc]
  have he45_eq : encodeFields ((pre7 ++ [List.replicate (s + 1) true]) ++ [[]]) ++ blanks M4 =
      encodeFields pre7 ++ (encodeFields [List.replicate (s + 1) true] ++ (encodeFields [[]] ++ blanks M4)) := by
    simp [encodeFields_append, List.append_assoc]
  rw [he23_eq] at e3
  rw [he34_eq] at e3
  rw [he45_eq] at e4
  have he14 := execComp e1 (execComp e2 (execComp e3 e4))
  have ht14 : t1 + (t2 + (t3 + t4)) ≤ 100 * B_s ^ 2 := by
    have hfp7 : fieldsCost pre7 ≤ 3 * B_s := by
      dsimp only [B_s]; simp only [pre7, P5, fieldsCost_append, fieldsCost, hwe, List.length_replicate]; omega
    have hfp4 : fieldsCost P4 ≤ B_s := by
      dsimp only [B_s]; simp only [P5, fieldsCost_append]; omega
    simp only [fieldsCost_append, fieldsCost, hwe, List.length_nil, List.length_singleton,
      List.length_replicate, max_self] at ht1 ht2 ht3 ht4
    have hs1 : s + 1 ≤ B_s := by dsimp only [B_s]; omega
    have he_Bs : e ≤ B_s := by dsimp only [B_s]; omega
    have ht3_mul : (s + 1) *
        (2 * s + 2 * (s + 1 + 2 + (e + 2 + 0)) + 2 * (1 + s * (1 + 1)) + 3 * (1 + 1) + 16) ≤
        B_s * (12 * B_s) := Nat.mul_le_mul hs1 (by omega)
    rw [mul_const_sq 12 B_s] at ht3_mul
    have : B_s ≤ B_s ^ 2 := le_pow_of_pos hBs1 (by decide)
    have : 1 ≤ B_s ^ 2 := olp hBs1
    omega
  -- Run `runWheelAt2 7 innerTStepBlock`:
  let RelT (t : Nat) (R_c : List Symbol) : Prop :=
    (∃ Mc, R_c = encodeFields [List.replicate t true] ++ blanks Mc) ∧
      (∀ t' < t, trialOk f e t' = false)
  let GoodT (_ : TapeData) : Prop := FiniteSearch.Satisfiable f
  set inBnd := 2 * 10 ^ 34 * B_s ^ 11
  have hpre7_len : pre7.length = 7 := by simp [pre7, P5, P4]
  have hiWh' : Installed (runWheelAt2 pre7.length innerTStepBlock) p _ _ := hpre7_len.symm ▸ iWh
  have hdich := runWheelAt2_dichotomy innerTStepBlock_len_pos pre7 (s + 1) RelT GoodT inBnd
    (fun t _ _ ht_lt hiIn w_t R_in hwt_len ⟨⟨Mc, hRin⟩, hprev⟩ => by
      subst hRin
      have ht_le : t ≤ s := by omega
      have hin := innerTStepBlock_exec f bf w_lim w_e w_t s e t he_le ht_le hwe hwt_len hiIn Mc
      dsimp only at hin
      have h_in_eq : encodeFields (([xs, List.replicate n true, bf, w_lim, List.replicate s true] ++
          [w_e, List.replicate e true, w_t]) ++ [List.replicate t true]) ++ blanks Mc =
          encodeFields pre7 ++ (w_t.map some ++ none :: (encodeFields [List.replicate t true] ++ blanks Mc)) := by
        simp [pre7, P5, P4, encodeFields_append, List.append_assoc]
      have h_out_eq (Mn : Nat) : encodeFields (([xs, List.replicate n true, bf, w_lim, List.replicate s true] ++
          [w_e, List.replicate e true, w_t]) ++ [List.replicate (t + 1) true]) ++ blanks Mn =
          encodeFields pre7 ++ (w_t.map some ++ none :: (encodeFields [List.replicate (t + 1) true] ++ blanks Mn)) := by
        simp [pre7, P5, P4, encodeFields_append, List.append_assoc]
      cases hok : trialOk f e t
      · simp only [hok, Bool.false_eq_true, ↓reduceIte] at hin
        obtain ⟨ti, Mn, hti, hexi⟩ := hin
        have hti' : ti ≤ inBnd := by dsimp only [inBnd, B_s, P5, P4] at hti ⊢; exact hti
        rw [h_in_eq, h_out_eq Mn] at hexi
        refine Or.inr ⟨ti, _, hti', ⟨⟨Mn, rfl⟩, ?_⟩, hexi⟩
        intro t' ht'
        rcases Nat.lt_succ_iff_lt_or_eq.mp ht' with hlt | rfl
        · exact hprev t' hlt
        · exact hok
      · simp only [hok, ↓reduceIte] at hin
        obtain ⟨ti, td_ok, hti, hexi⟩ := hin
        have hti' : ti ≤ inBnd := by dsimp only [inBnd, B_s, P5, P4] at hti ⊢; exact hti
        rw [h_in_eq] at hexi
        exact Or.inl ⟨ti, td_ok, hti', satisfiable_of_trialOk hok, hexi⟩)
    hiWh' (encodeFields [[]] ++ blanks M4) ⟨⟨M4, by simp⟩, fun _ ht => by omega⟩
  dsimp only at hdich
  have hwh_bnd : (s + 1 + 1) * (2 * fieldsCost pre7 + (3 * (s + 1) + 4) + 1 + inBnd) ≤
      3 * 10 ^ 34 * B_s ^ 12 := by
    have hfp7 : fieldsCost pre7 ≤ 3 * B_s := by
      dsimp only [B_s]; simp only [pre7, P5, fieldsCost_append, fieldsCost, hwe, List.length_replicate]; omega
    have hcap : 2 * fieldsCost pre7 + (3 * (s + 1) + 4) + 1 + inBnd ≤ 3 * 10 ^ 34 * B_s ^ 11 := by
      dsimp only [inBnd]
      have : 2 * fieldsCost pre7 + (3 * (s + 1) + 4) + 1 ≤ 10 * B_s := by dsimp only [B_s]; omega
      omega
    have hs2 : s + 1 + 1 ≤ B_s := by dsimp only [B_s]; omega
    calc (s + 1 + 1) * (2 * fieldsCost pre7 + (3 * (s + 1) + 4) + 1 + inBnd)
        ≤ B_s * (3 * 10 ^ 34 * B_s ^ 11) := Nat.mul_le_mul hs2 hcap
      _ = 3 * 10 ^ 34 * B_s ^ 12 := mul_const_pow_succ (3 * 10 ^ 34) B_s 11
  rcases hdich with ⟨t5, td_ok, ht5, hsat, e5⟩ | ⟨t5, R_f, ht5, ⟨⟨M5, rfl⟩, hall⟩, e5⟩
  · left
    dsimp only [exits2_one] at e5
    rw [entry_of_pos (passJump_len_pos 1)] at e5
    have e6 := passJump_exec iC1 td_ok
    have ht5' := Nat.le_trans ht5 hwh_bnd
    have htot : (t1 + (t2 + (t3 + t4))) + (t5 + 1) ≤ 4 * 10 ^ 34 * B_s ^ 12 := by omega
    exact ⟨_, td_ok, by dsimp only [B_s, P5, P4] at htot ⊢; exact htot, hsat,
      by simpa only [pre7, P5, P4, List.cons_append, List.nil_append, List.append_assoc] using
        execComp he14 (execComp e5 e6)⟩
  · right
    dsimp only [exits2_zero] at e5
    rw [entry_of_pos (by len_pos)] at e5
    have j1 := sl iC0.retarget
    have j2 := iC0.retarget.seq_right
    obtain ⟨t6, M6, ht6, e6⟩ :=
      wipeFieldsIrred_exec pre7 [List.replicate (s + 1) true, List.replicate (s + 1) true]
        hpre7_len rfl j1 [] M5
    rw [exits1_app, entry_of_pos (appendConstIrred_len_pos 6 [true])] at e6
    obtain ⟨t7, M7, ht7, e7⟩ :=
      appendConstIrred_exec (P5 ++ [w_e]) (List.replicate e true) [true] (by simp [P5, P4]) j2 [] M6
    have hrep_e : List.replicate e true ++ [true] = List.replicate (e + 1) true := by
      simp [List.replicate_succ']
    rw [hrep_e] at e7
    have he56_eq : encodeFields pre7 ++ (encodeFields [List.replicate (s + 1) true] ++
        (encodeFields [List.replicate (s + 1) true] ++ blanks M5)) =
        encodeFields (pre7 ++ [List.replicate (s + 1) true, List.replicate (s + 1) true]) ++ blanks M5 := by
      simp [encodeFields_append, List.append_assoc]
    have he67_eq : encodeFields pre7 ++ blanks M6 =
        encodeFields ((P5 ++ [w_e]) ++ [List.replicate e true]) ++ blanks M6 := by
      simp [pre7, List.append_assoc]
    rw [he56_eq] at e5
    rw [he67_eq] at e6
    have ht5' := Nat.le_trans ht5 hwh_bnd
    have ht67 : t6 + t7 ≤ 40 * B_s := by
      dsimp only [B_s]
      simp only [pre7, P5, fieldsCost_append, fieldsCost, hwe, List.length_replicate,
        List.length_singleton] at ht6 ht7 ⊢
      omega
    have htot : (t1 + (t2 + (t3 + t4))) + (t5 + (t6 + t7)) ≤ 4 * 10 ^ 34 * B_s ^ 12 := by omega
    refine ⟨_, M7, by dsimp only [B_s, P5, P4] at htot ⊢; exact htot, fun t ht => hall t (by omega), ?_⟩
    simpa only [pre7, P5, P4, List.cons_append, List.nil_append, List.append_assoc] using
      execComp he14 (execComp e5 (execComp e6 e7))

attribute [irreducible] outerEStepBlock

/-- Executes stage `s` of dovetailed candidate search by sweeping `outerEStepBlock`
over all `e = 0 .. s` (and inner `t = 0 .. s`), exiting `1` on any verified witness or restoring
the 5-field state `P5` and exiting `0`. -/
def stageDovetailBlock : Block 2 :=
  (pushFieldIrred 5).seq
    ((appendConstIrred 5 [true]).seq
      ((mapScanIrred 4 0 (fun _ => [true])).seq
        ((pushFieldIrred 6).seq
          ((runWheelAt2 5 outerEStepBlock).seq2
            ((wipeFieldsIrred 5 2).retarget (fun _ => 0))
            (passJump 1)))))

/-- `stageDovetailBlock` has strictly positive length. -/
theorem stageDovetailBlock_len_pos : 0 < stageDovetailBlock.len := by len_pos

/-- Dichotomy execution lemma for `stageDovetailBlock`: either exits `1` with
`Satisfiable f`, or proves `∀ e ≤ s, ∀ t ≤ s, trialOk f e t = false` and restores `P5` on exit
`0` within `10 ^ 35 * B_s ^ 13` steps. -/
theorem stageDovetailBlock_exec {p : Program} {n : Nat} (f : Formula n)
    (bf w_lim : Word) (s : Nat)
    {base : Nat} {exits : Fin 2 → Nat}
    (h : Installed stageDovetailBlock p base exits) (M : Nat) :
    let xs := encodeFormula f
    let P5 := [xs, List.replicate n true, bf, w_lim, List.replicate s true]
    let B_s := fieldsCost P5 + xs.length + s + 30
    (∃ tf td_ok, tf ≤ 10 ^ 35 * B_s ^ 13 ∧ FiniteSearch.Satisfiable f ∧
      Executes (step p) (base, [], none, encodeFields P5 ++ blanks M) tf (exits 1, td_ok)) ∨
    (∃ tf M', tf ≤ 10 ^ 35 * B_s ^ 13 ∧ (∀ e ≤ s, ∀ t ≤ s, trialOk f e t = false) ∧
      Executes (step p) (base, [], none, encodeFields P5 ++ blanks M)
        tf (exits 0, [], none, encodeFields P5 ++ blanks M')) := by
  dsimp only
  set xs := encodeFormula f
  set P4 := [xs, List.replicate n true, bf, w_lim]
  set P5 := P4 ++ [List.replicate s true]
  set B_s := fieldsCost P5 + xs.length + s + 30
  have hBs30 : 30 ≤ B_s := by dsimp only [B_s]; omega
  have hBs1 : 1 ≤ B_s := by omega
  have hBs1_12 : B_s ≤ B_s ^ 12 := le_pow_of_pos hBs1 (by decide)
  have h1_Bs12 : 1 ≤ B_s ^ 12 := olp hBs1
  have hBs2_13 : B_s ^ 2 ≤ B_s ^ 13 := Nat.pow_le_pow_right hBs1 (by decide)
  have hBs1_13 : B_s ≤ B_s ^ 13 := le_pow_of_pos hBs1 (by decide)
  have h1_Bs13 : 1 ≤ B_s ^ 13 := olp hBs1
  unfold stageDovetailBlock at h
  have i1 := sl h
  have i2 := sl h.seq_right
  have i3 := sl h.seq_right.seq_right
  have i4 := sl h.seq_right.seq_right.seq_right
  obtain ⟨iWh, iW0, iOk⟩ := s2p h.seq_right.seq_right.seq_right.seq_right
  obtain ⟨t1, M1, ht1, e1⟩ := pushFieldIrred_exec P5 (by simp [P5, P4]) i1 [] M
  obtain ⟨t2, M2, ht2, e2⟩ := appendConstIrred_exec P5 [] [true] (by simp [P5, P4]) i2 [] M1
  simp only [List.nil_append] at e2
  obtain ⟨t3, M3, ht3, e3⟩ :=
    mapScanIrred_exec P4 [] (fun _ => [true]) (List.replicate s true) [true]
      (by simp [P4]) rfl i3 [] M2
  have hfl_s : [true] ++ (List.replicate s true).flatMap (fun _ => [true]) = List.replicate (s + 1) true := by
    rw [replicate_flatMap_const, replicate_flatten_singleton]
    simp [List.replicate_succ]
  rw [hfl_s] at e3
  obtain ⟨t4, M4, ht4, e4⟩ :=
    pushFieldIrred_exec (P5 ++ [List.replicate (s + 1) true]) (by simp [P5, P4]) i4 [] M3
  rw [exits1_app, entry_seq, entry_of_pos (appendConstIrred_len_pos _ _)] at e1
  rw [exits1_app, entry_seq, entry_of_pos (mapScanIrred_len_pos _ _ _)] at e2
  rw [exits1_app, entry_seq, entry_of_pos (pushFieldIrred_len_pos _)] at e3
  rw [exits1_app, entry_of_pos (by len_pos)] at e4
  have he23_eq : encodeFields (P4 ++ (List.replicate s true :: ([] ++ [[true]]))) ++ blanks M2 =
      encodeFields (P5 ++ [[true]]) ++ blanks M2 := by
    simp [P5, List.append_assoc]
  have he34_eq : encodeFields (P4 ++ (List.replicate s true :: ([] ++ [List.replicate (s + 1) true]))) ++ blanks M3 =
      encodeFields (P5 ++ [List.replicate (s + 1) true]) ++ blanks M3 := by
    simp [P5, List.append_assoc]
  have he45_eq : encodeFields ((P5 ++ [List.replicate (s + 1) true]) ++ [[]]) ++ blanks M4 =
      encodeFields P5 ++ (encodeFields [List.replicate (s + 1) true] ++ (encodeFields [[]] ++ blanks M4)) := by
    simp [encodeFields_append, List.append_assoc]
  rw [he23_eq] at e3
  rw [he34_eq] at e3
  rw [he45_eq] at e4
  have he14 := execComp e1 (execComp e2 (execComp e3 e4))
  have ht14 : t1 + (t2 + (t3 + t4)) ≤ 100 * B_s ^ 2 := by
    have hfp5 : fieldsCost P5 ≤ B_s := by dsimp only [B_s]; omega
    have hfp4 : fieldsCost P4 ≤ B_s := by dsimp only [B_s]; simp only [P5, fieldsCost_append]; omega
    simp only [fieldsCost_append, fieldsCost, List.length_nil, List.length_singleton,
      List.length_replicate, max_self] at ht1 ht2 ht3 ht4
    have hs1 : s + 1 ≤ B_s := by dsimp only [B_s]; omega
    have ht3_mul : (s + 1) * (2 * s + 2 * 0 + 2 * (1 + s * (1 + 1)) + 3 * (1 + 1) + 16) ≤
        B_s * (10 * B_s) := Nat.mul_le_mul hs1 (by omega)
    rw [mul_const_sq 10 B_s] at ht3_mul
    have : B_s ≤ B_s ^ 2 := le_pow_of_pos hBs1 (by decide)
    have : 1 ≤ B_s ^ 2 := olp hBs1
    omega
  -- Run `runWheelAt2 5 outerEStepBlock`:
  let RelE (e : Nat) (R_c : List Symbol) : Prop :=
    (∃ Mc, R_c = encodeFields [List.replicate e true] ++ blanks Mc) ∧
      (∀ e' < e, ∀ t ≤ s, trialOk f e' t = false)
  let GoodE (_ : TapeData) : Prop := FiniteSearch.Satisfiable f
  set outBnd := 4 * 10 ^ 34 * B_s ^ 12
  have hP5_len : P5.length = 5 := by simp [P5, P4]
  have hiWh' : Installed (runWheelAt2 P5.length outerEStepBlock) p _ _ := hP5_len.symm ▸ iWh
  have hdich := runWheelAt2_dichotomy outerEStepBlock_len_pos P5 (s + 1) RelE GoodE outBnd
    (fun e _ _ he_lt hiOut w_e R_in hwe_len ⟨⟨Mc, hRin⟩, hprev⟩ => by
      subst hRin
      have he_le : e ≤ s := by omega
      have hout := outerEStepBlock_exec f bf w_lim w_e s e he_le hwe_len hiOut Mc
      dsimp only at hout
      have h_in_eq : encodeFields ([xs, List.replicate n true, bf, w_lim, List.replicate s true] ++
          [w_e, List.replicate e true]) ++ blanks Mc =
          encodeFields P5 ++ (w_e.map some ++ none :: (encodeFields [List.replicate e true] ++ blanks Mc)) := by
        simp [P5, P4, encodeFields_append, List.append_assoc]
      rcases hout with ⟨ti, td_ok, hti, hsat, hexi⟩ | ⟨ti, Mn, hti, hall_t, hexi⟩
      · have hti' : ti ≤ outBnd := by dsimp only [outBnd, B_s, P5, P4] at hti ⊢; exact hti
        rw [h_in_eq] at hexi
        exact Or.inl ⟨ti, td_ok, hti', hsat, hexi⟩
      · have hti' : ti ≤ outBnd := by dsimp only [outBnd, B_s, P5, P4] at hti ⊢; exact hti
        have h_out_eq : encodeFields ([xs, List.replicate n true, bf, w_lim, List.replicate s true] ++
            [w_e, List.replicate (e + 1) true]) ++ blanks Mn =
            encodeFields P5 ++ (w_e.map some ++ none :: (encodeFields [List.replicate (e + 1) true] ++ blanks Mn)) := by
          simp [P5, P4, encodeFields_append, List.append_assoc]
        rw [h_in_eq, h_out_eq] at hexi
        refine Or.inr ⟨ti, _, hti', ⟨⟨Mn, rfl⟩, ?_⟩, hexi⟩
        intro e' he' t ht
        rcases Nat.lt_succ_iff_lt_or_eq.mp he' with hlt | rfl
        · exact hprev e' hlt t ht
        · exact hall_t t ht)
    hiWh' (encodeFields [[]] ++ blanks M4) ⟨⟨M4, by simp⟩, fun _ he => by omega⟩
  dsimp only at hdich
  have hwh_bnd : (s + 1 + 1) * (2 * fieldsCost P5 + (3 * (s + 1) + 4) + 1 + outBnd) ≤
      5 * 10 ^ 34 * B_s ^ 13 := by
    have hcap : 2 * fieldsCost P5 + (3 * (s + 1) + 4) + 1 + outBnd ≤ 5 * 10 ^ 34 * B_s ^ 12 := by
      dsimp only [outBnd]
      have : 2 * fieldsCost P5 + (3 * (s + 1) + 4) + 1 ≤ 6 * B_s := by dsimp only [B_s]; omega
      omega
    have hs2 : s + 1 + 1 ≤ B_s := by dsimp only [B_s]; omega
    calc (s + 1 + 1) * (2 * fieldsCost P5 + (3 * (s + 1) + 4) + 1 + outBnd)
        ≤ B_s * (5 * 10 ^ 34 * B_s ^ 12) := Nat.mul_le_mul hs2 hcap
      _ = 5 * 10 ^ 34 * B_s ^ 13 := mul_const_pow_succ (5 * 10 ^ 34) B_s 12
  rcases hdich with ⟨t5, td_ok, ht5, hsat, e5⟩ | ⟨t5, R_f, ht5, ⟨⟨M5, rfl⟩, hall⟩, e5⟩
  · left
    dsimp only [exits2_one] at e5
    rw [entry_of_pos (passJump_len_pos 1)] at e5
    have e6 := passJump_exec iOk td_ok
    have ht5' := Nat.le_trans ht5 hwh_bnd
    have htot : (t1 + (t2 + (t3 + t4))) + (t5 + 1) ≤ 10 ^ 35 * B_s ^ 13 := by omega
    exact ⟨_, td_ok, by dsimp only [B_s, P5, P4] at htot ⊢; exact htot, hsat,
      by simpa only [P5, P4, List.cons_append, List.nil_append] using execComp he14 (execComp e5 e6)⟩
  · right
    dsimp only [exits2_zero] at e5
    rw [entry_of_pos (by len_pos)] at e5
    obtain ⟨t6, M6, ht6, e6⟩ :=
      wipeFieldsIrred_exec P5 [List.replicate (s + 1) true, List.replicate (s + 1) true]
        hP5_len rfl iW0.retarget [] M5
    have he56_eq : encodeFields P5 ++ (encodeFields [List.replicate (s + 1) true] ++
        (encodeFields [List.replicate (s + 1) true] ++ blanks M5)) =
        encodeFields (P5 ++ [List.replicate (s + 1) true, List.replicate (s + 1) true]) ++ blanks M5 := by
      simp [encodeFields_append, List.append_assoc]
    rw [he56_eq] at e5
    have ht5' := Nat.le_trans ht5 hwh_bnd
    have ht6' : t6 ≤ 20 * B_s := by
      dsimp only [B_s]; simp only [fieldsCost, List.length_replicate] at ht6 ⊢; omega
    have htot : (t1 + (t2 + (t3 + t4))) + (t5 + t6) ≤ 10 ^ 35 * B_s ^ 13 := by omega
    refine ⟨_, M6, by dsimp only [B_s, P5, P4] at htot ⊢; exact htot,
      fun e he t ht => hall e (by omega) t ht, ?_⟩
    simpa only [P5, P4, List.cons_append, List.nil_append] using execComp he14 (execComp e5 e6)

attribute [irreducible] stageDovetailBlock

/-- Brute-force fallback and stage-advance block (4 exits): tests the current counter
assignment `bf` on `f` (`exit 2` = satisfied), checks whether `bf = 0` (`exit 1` = exhausted
all `2 ^ n` assignments), or decrements `bf`, increments stage `1^s ↦ 1^(s + 1)`, and takes
`exit 3` (with `exit 0` reserved for malformed input). -/
def stageBfAndIncBlock : Block 4 :=
  (pushFieldIrred 5).seq
    ((mapScanIrred 2 2 (fun c => [c])).seq
      (seq3 (verifyFormulaBlock 4)
        ((wipeFieldsIrred 5 1).retarget (fun _ => 0))
        ((wipeFieldsIrred 5 1).seq
          ((acrossFields2_irred 2 binaryDecBlock).seq2
            (passJump 1)
            ((appendConstIrred 4 [true]).retarget (fun _ => ⟨3, by decide⟩))))
        (passJump 2)))

/-- `stageBfAndIncBlock` has strictly positive length. -/
theorem stageBfAndIncBlock_len_pos : 0 < stageBfAndIncBlock.len := by len_pos

/-- Execution specification of `stageBfAndIncBlock` on a valid encoded formula `f` and
`n`-bit brute-force counter `bf` within `5000 * B_s ^ 3` steps. -/
theorem stageBfAndIncBlock_exec {p : Program} {n : Nat} (f : Formula n)
    (bf w_lim : Word) (s : Nat) (hbf : bf.length = n)
    {base : Nat} {exits : Fin 4 → Nat}
    (h : Installed stageBfAndIncBlock p base exits) (M : Nat) :
    let xs := encodeFormula f
    let P5 := [xs, List.replicate n true, bf, w_lim, List.replicate s true]
    let B_s := fieldsCost P5 + xs.length + s + 30
    let a_bf : Assignment n := fun i => (PNP.BinaryCounter.value bf).testBit i.val
    if f.eval a_bf = true then
      ∃ tf td_ok, tf ≤ 5000 * B_s ^ 3 ∧ FiniteSearch.Satisfiable f ∧
        Executes (step p) (base, [], none, encodeFields P5 ++ blanks M) tf (exits 2, td_ok)
    else if PNP.BinaryCounter.value bf = 0 then
      ∃ tf td_f, tf ≤ 5000 * B_s ^ 3 ∧
        (∀ g : Assignment n, PNP.BinaryCounter.value (List.ofFn g) = 0 → f.eval g = false) ∧
        Executes (step p) (base, [], none, encodeFields P5 ++ blanks M) tf (exits 1, td_f)
    else
      ∃ tf bf' M', tf ≤ 5000 * B_s ^ 3 ∧ bf'.length = n ∧
        PNP.BinaryCounter.value bf' + 1 = PNP.BinaryCounter.value bf ∧
        (∀ g : Assignment n, PNP.BinaryCounter.value (List.ofFn g) = PNP.BinaryCounter.value bf →
          f.eval g = false) ∧
        Executes (step p) (base, [], none, encodeFields P5 ++ blanks M)
          tf (exits ⟨3, by decide⟩, [], none,
            encodeFields [xs, List.replicate n true, bf', w_lim, List.replicate (s + 1) true] ++ blanks M') := by
  dsimp only
  set xs := encodeFormula f
  set u_n := List.replicate n true
  set P5 := [xs, u_n, bf, w_lim, List.replicate s true]
  set B_s := fieldsCost P5 + xs.length + s + 30
  have hBs30 : 30 ≤ B_s := by dsimp only [B_s]; omega
  have hBs1 : 1 ≤ B_s := by omega
  have hBs1_2 : B_s ≤ B_s ^ 2 := le_pow_of_pos hBs1 (by decide)
  have h1_Bs2 : 1 ≤ B_s ^ 2 := olp hBs1
  have hBs2_3 : B_s ^ 2 ≤ B_s ^ 3 := Nat.pow_le_pow_right hBs1 (by decide)
  have hBs1_3 : B_s ≤ B_s ^ 3 := le_pow_of_pos hBs1 (by decide)
  have h1_Bs3 : 1 ≤ B_s ^ 3 := olp hBs1
  have hn_xs : n < xs.length := by simp [xs, encodeFormula, unary]
  unfold stageBfAndIncBlock at h
  have i1 := sl h
  have i2 := sl h.seq_right
  obtain ⟨iVf, _, iF, iT⟩ := s3p h.seq_right.seq_right
  obtain ⟨t1, M1, ht1, e1⟩ := pushFieldIrred_exec P5 (by simp [P5]) i1 [] M
  obtain ⟨t2, M2, ht2, e2⟩ :=
    mapScanIrred_exec [xs, u_n] [w_lim, List.replicate s true] (fun c => [c]) bf []
      rfl rfl i2 [] M1
  simp only [List.nil_append, flatMap_singleton_id] at e2
  let mid4 := [u_n, bf, w_lim, List.replicate s true]
  have hvf := verifyFormulaBlock_exec mid4 iVf (encodeBody f) bf [] M2
  dsimp only at hvf
  obtain ⟨t3, M3, ht3, e3⟩ := hvf
  have hxs_form : List.replicate bf.length true ++ false :: encodeBody f = xs := by
    rw [hbf]; simp [xs, encodeFormula, unary]
  have hdec_xs : decodeFormula xs = some ⟨n, f⟩ := by simp [xs, decodeFormula_encodeFormula]
  simp only [hxs_form] at e3 ht3
  simp only [hdec_xs] at e3
  rw [exits1_app, entry_seq, entry_of_pos (mapScanIrred_len_pos _ _ _)] at e1
  rw [exits1_app, entry_of_pos (by len_pos)] at e2
  have he12_eq : encodeFields ([xs, u_n] ++ (bf :: ([w_lim, List.replicate s true] ++ [[]]))) ++ blanks M1 =
      encodeFields (P5 ++ [[]]) ++ blanks M1 := by simp [P5]
  have he23_eq : encodeFields ([xs, u_n] ++ (bf :: ([w_lim, List.replicate s true] ++ [bf]))) ++ blanks M2 =
      encodeFields (xs :: (mid4 ++ [bf])) ++ blanks M2 := by simp [mid4]
  rw [he12_eq] at e2
  rw [he23_eq] at e2
  have he13 := execComp e1 (execComp e2 e3)
  have ht13 : t1 + (t2 + t3) ≤ 4500 * B_s ^ 3 := by
    have hfp5 : fieldsCost P5 ≤ B_s := by dsimp only [B_s]; omega
    have hfm4 : fieldsCost mid4 ≤ B_s := by
      dsimp only [B_s]; simp only [P5, mid4, fieldsCost]; omega
    have hxs_fp5 : xs.length ≤ fieldsCost P5 := by simp only [P5, fieldsCost]; omega
    have hS3_le : xs.length + fieldsCost mid4 + bf.length + 10 ≤ 2 * B_s := by
      rw [hbf]; dsimp only [B_s]; omega
    have ht3a : t3 ≤ 500 * (2 * B_s) ^ 3 :=
      Nat.le_trans ht3 (Nat.mul_le_mul_left 500 (Nat.pow_le_pow_left hS3_le 3))
    have hp2_3 : (2 * B_s) ^ 3 = 8 * B_s ^ 3 := by rw [Nat.mul_pow]
    rw [hp2_3] at ht3a
    simp only [fieldsCost, u_n, List.length_replicate, List.length_nil, List.length_singleton,
      hbf, max_self] at ht1 ht2
    have hn1 : n + 1 ≤ B_s := by dsimp only [B_s]; omega
    have hfm2 : fieldsCost [w_lim, List.replicate s true] ≤ B_s := by
      dsimp only [B_s]; simp only [P5, fieldsCost, List.length_replicate]; omega
    have ht2_mul : (n + 1) *
        (2 * n + 2 * (w_lim.length + 2 + (s + 2 + 0)) + 2 * (0 + n * (1 + 1)) + 3 * (1 + 1) + 16) ≤
        B_s * (10 * B_s) := Nat.mul_le_mul hn1 (by simp only [fieldsCost, List.length_replicate] at hfm2; omega)
    rw [mul_const_sq 10 B_s] at ht2_mul
    omega
  set a_bf : Assignment n := fun i => (PNP.BinaryCounter.value bf).testBit i.val
  cases h_ev : f.eval a_bf
  · simp only [h_ev, Bool.false_eq_true, ↓reduceIte, optBoolExit, exits3_one] at he13 ⊢
    have hval_false : ∀ g : Assignment n,
        PNP.BinaryCounter.value (List.ofFn g) = PNP.BinaryCounter.value bf → f.eval g = false := by
      intro g hvg
      have hg_eq_bf : List.ofFn g = bf :=
        PNP.BinaryAssignmentEnumeration.value_injective_of_length_eq (by simp [hbf]) hvg
      have ha_eq_g : a_bf = g := by
        dsimp only [a_bf]
        rw [← hg_eq_bf]
        exact list_ofFn_testBit_eq g
      rw [← ha_eq_g, h_ev]
    rw [entry_of_pos (by len_pos)] at he13
    have jW := sl iF
    obtain ⟨jDec, jZero, jPos⟩ := s2p iF.seq_right
    obtain ⟨t4, M4, ht4, e4⟩ := wipeFieldsIrred_exec P5 [bf] (by simp [P5]) rfl jW [] M3
    rw [exits1_app, entry_of_pos (by len_pos)] at e4
    have he34_eq : encodeFields (xs :: (mid4 ++ [bf])) ++ blanks M3 =
        encodeFields (P5 ++ [bf]) ++ blanks M3 := by simp [P5, mid4]
    rw [he34_eq] at he13
    have ht4' : t4 ≤ 10 * B_s := by
      dsimp only [B_s]; simp only [fieldsCost, hbf] at ht4 ⊢; omega
    by_cases hvz : PNP.BinaryCounter.value bf = 0
    · simp only [hvz, ↓reduceIte]
      obtain ⟨t5, R5, ht5, rfl, e5⟩ := acrossFields2_irred_exec [xs, u_n] jDec
        (L := [])
        (R := encodeFields [bf, w_lim, List.replicate s true] ++ blanks M4)
        (P := fun R5 => R5 = encodeFields [bf, w_lim, List.replicate s true] ++ blanks M4)
        (Bnd := 4 * n + 4) (ei := 0)
        (fun hiBd => by
          obtain ⟨td, htd, hexd⟩ := (binaryDecBlock_exec hiBd bf _
            (encodeFields [w_lim, List.replicate s true] ++ blanks M4)).1 hvz
          rw [hbf] at htd
          exact ⟨td, _, htd, rfl,
            by simpa only [encodeFields_cons, List.cons_append, List.append_assoc] using hexd⟩)
      have he45_eq : encodeFields P5 ++ blanks M4 =
          encodeFields [xs, u_n] ++ (encodeFields [bf, w_lim, List.replicate s true] ++ blanks M4) := by
        simp [P5, encodeFields_append, List.append_assoc]
      rw [he45_eq] at e4
      dsimp only [exits2_zero] at e5
      rw [entry_of_pos (passJump_len_pos 1)] at e5
      have e6 := passJump_exec jZero
        ([], none, encodeFields [xs, u_n] ++ (encodeFields [bf, w_lim, List.replicate s true] ++ blanks M4))
      have ht5' : t5 ≤ 10 * B_s := by
        dsimp only [B_s]; simp only [P5, fieldsCost] at ht5 ⊢; omega
      have htot : (t1 + (t2 + t3)) + (t4 + (t5 + 1)) ≤ 5000 * B_s ^ 3 := by omega
      exact ⟨_, _, by dsimp only [B_s, P5, u_n, xs] at htot ⊢; exact htot,
        fun g hg => hval_false g (hg.trans hvz.symm),
        execComp he13 (execComp e4 (execComp e5 e6))⟩
    · simp only [hvz, ↓reduceIte]
      have hvpos : 0 < PNP.BinaryCounter.value bf := Nat.pos_of_ne_zero hvz
      obtain ⟨t5, R5, ht5, ⟨bf', hbf'_len, hbf'_val, rfl⟩, e5⟩ := acrossFields2_irred_exec [xs, u_n] jDec
        (L := [])
        (R := encodeFields [bf, w_lim, List.replicate s true] ++ blanks M4)
        (P := fun R5 => ∃ bf', bf'.length = n ∧
          PNP.BinaryCounter.value bf' + 1 = PNP.BinaryCounter.value bf ∧
          R5 = encodeFields [bf', w_lim, List.replicate s true] ++ blanks M4)
        (Bnd := 4 * n + 4) (ei := 1)
        (fun hiBd => by
          obtain ⟨bf', td, htd, hlen', hval', hexd⟩ := (binaryDecBlock_exec hiBd bf _
            (encodeFields [w_lim, List.replicate s true] ++ blanks M4)).2 hvpos
          rw [hbf] at htd hlen'
          exact ⟨td, _, htd, ⟨bf', hlen', hval', rfl⟩,
            by simpa only [encodeFields_cons, List.cons_append, List.append_assoc] using hexd⟩)
      have he45_eq : encodeFields P5 ++ blanks M4 =
          encodeFields [xs, u_n] ++ (encodeFields [bf, w_lim, List.replicate s true] ++ blanks M4) := by
        simp [P5, encodeFields_append, List.append_assoc]
      rw [he45_eq] at e4
      dsimp only [exits2_one] at e5
      rw [entry_of_pos (by len_pos)] at e5
      obtain ⟨t6, M6, ht6, e6⟩ :=
        appendConstIrred_exec [xs, u_n, bf', w_lim] (List.replicate s true) [true]
          rfl jPos.retarget [] M4
      have hrep_s : List.replicate s true ++ [true] = List.replicate (s + 1) true := by
        simp [List.replicate_succ']
      rw [hrep_s] at e6
      have he56_eq : encodeFields [xs, u_n] ++ (encodeFields [bf', w_lim, List.replicate s true] ++ blanks M4) =
          encodeFields ([xs, u_n, bf', w_lim] ++ [List.replicate s true]) ++ blanks M4 := by
        simp [encodeFields_append, List.append_assoc]
      rw [he56_eq] at e5
      have ht56 : t5 + t6 ≤ 25 * B_s := by
        dsimp only [B_s]
        simp only [P5, fieldsCost, List.length_replicate, List.length_singleton, hbf'_len] at ht5 ht6 ⊢
        omega
      have htot : (t1 + (t2 + t3)) + (t4 + (t5 + t6)) ≤ 5000 * B_s ^ 3 := by omega
      exact ⟨_, bf', M6, by dsimp only [B_s, P5, u_n, xs] at htot ⊢; exact htot,
        hbf'_len, hbf'_val, hval_false,
        by simpa only [List.cons_append, List.nil_append] using execComp he13 (execComp e4 (execComp e5 e6))⟩
  · simp only [h_ev, ↓reduceIte, optBoolExit, exits3_two] at he13 ⊢
    rw [entry_of_pos (passJump_len_pos 2)] at he13
    have e4 := passJump_exec iT ([], none, encodeFields (xs :: (mid4 ++ [bf])) ++ blanks M3)
    have htot : (t1 + (t2 + t3)) + 1 ≤ 5000 * B_s ^ 3 := by omega
    exact ⟨_, _, by dsimp only [B_s, P5, u_n, xs] at htot ⊢; exact htot, ⟨a_bf, h_ev⟩, execComp he13 e4⟩

attribute [irreducible] stageBfAndIncBlock

/-- Combines one dovetailed search stage (`stageDovetailBlock`) with one brute-force
assignment check and stage increment (`stageBfAndIncBlock`). -/
def stageCoreBlock : Block 4 :=
  stageDovetailBlock.seq2 stageBfAndIncBlock (passJump 2)

/-- `stageCoreBlock` has strictly positive length. -/
theorem stageCoreBlock_len_pos : 0 < stageCoreBlock.len := by len_pos

/-- Three-way execution specification of `stageCoreBlock`: exits `2` on a verified
satisfying assignment, exits `1` when `bf = 0` and all trials at stage `s` fail, or exits `3`
with decremented `bf'` and incremented stage `s + 1`. -/
theorem stageCoreBlock_exec {p : Program} {n : Nat} (f : Formula n)
    (bf w_lim : Word) (s : Nat) (hbf : bf.length = n)
    {base : Nat} {exits : Fin 4 → Nat}
    (h : Installed stageCoreBlock p base exits) (M : Nat) :
    let xs := encodeFormula f
    let P5 := [xs, List.replicate n true, bf, w_lim, List.replicate s true]
    let B_s := fieldsCost P5 + xs.length + s + 30
    (∃ tf td_ok, tf ≤ 2 * 10 ^ 35 * B_s ^ 13 ∧ FiniteSearch.Satisfiable f ∧
      Executes (step p) (base, [], none, encodeFields P5 ++ blanks M) tf (exits 2, td_ok)) ∨
    (∃ tf td_f, tf ≤ 2 * 10 ^ 35 * B_s ^ 13 ∧
      (∀ e ≤ s, ∀ t ≤ s, trialOk f e t = false) ∧
      PNP.BinaryCounter.value bf = 0 ∧
      (∀ g : Assignment n, PNP.BinaryCounter.value (List.ofFn g) = 0 → f.eval g = false) ∧
      Executes (step p) (base, [], none, encodeFields P5 ++ blanks M) tf (exits 1, td_f)) ∨
    (∃ tf bf' M', tf ≤ 2 * 10 ^ 35 * B_s ^ 13 ∧
      (∀ e ≤ s, ∀ t ≤ s, trialOk f e t = false) ∧
      bf'.length = n ∧
      PNP.BinaryCounter.value bf' + 1 = PNP.BinaryCounter.value bf ∧
      (∀ g : Assignment n, PNP.BinaryCounter.value (List.ofFn g) = PNP.BinaryCounter.value bf →
        f.eval g = false) ∧
      Executes (step p) (base, [], none, encodeFields P5 ++ blanks M)
        tf (exits ⟨3, by decide⟩, [], none,
          encodeFields [xs, List.replicate n true, bf', w_lim, List.replicate (s + 1) true] ++ blanks M')) := by
  dsimp only
  set xs := encodeFormula f
  set P5 := [xs, List.replicate n true, bf, w_lim, List.replicate s true]
  set B_s := fieldsCost P5 + xs.length + s + 30
  have hBs1 : 1 ≤ B_s := by dsimp only [B_s]; omega
  have hBs3_13 : B_s ^ 3 ≤ B_s ^ 13 := Nat.pow_le_pow_right hBs1 (by decide)
  have h1_Bs13 : 1 ≤ B_s ^ 13 := olp hBs1
  unfold stageCoreBlock at h
  obtain ⟨iDov, iBf, iOk⟩ := s2p h
  rcases stageDovetailBlock_exec f bf w_lim s iDov M with
    ⟨t1, td_ok, ht1, hsat, e1⟩ | ⟨t1, M1, ht1, hdov, e1⟩
  · left
    change t1 ≤ 10 ^ 35 * B_s ^ 13 at ht1
    dsimp only [exits2_one] at e1
    rw [entry_of_pos (passJump_len_pos 2)] at e1
    have e2 := passJump_exec iOk td_ok
    exact ⟨t1 + 1, td_ok, by omega, hsat, execComp e1 e2⟩
  · change t1 ≤ 10 ^ 35 * B_s ^ 13 at ht1
    dsimp only [exits2_zero] at e1
    rw [entry_of_pos stageBfAndIncBlock_len_pos] at e1
    have hbf_res := stageBfAndIncBlock_exec f bf w_lim s hbf iBf M1
    dsimp only at hbf_res
    set a_bf : Assignment n := fun i => (PNP.BinaryCounter.value bf).testBit i.val
    cases hev : f.eval a_bf
    · simp only [hev, Bool.false_eq_true, ↓reduceIte] at hbf_res
      by_cases hvz : PNP.BinaryCounter.value bf = 0
      · simp only [hvz, ↓reduceIte] at hbf_res
        obtain ⟨t2, td_f, ht2, hzero, e2⟩ := hbf_res
        change t2 ≤ 5000 * B_s ^ 3 at ht2
        exact Or.inr (Or.inl ⟨t1 + t2, td_f, by omega, hdov, hvz, hzero, execComp e1 e2⟩)
      · simp only [hvz, ↓reduceIte] at hbf_res
        obtain ⟨t2, bf', M2, ht2, hlen', hval', hfalse, e2⟩ := hbf_res
        change t2 ≤ 5000 * B_s ^ 3 at ht2
        exact Or.inr (Or.inr ⟨t1 + t2, bf', M2, by omega, hdov, hlen', hval', hfalse, execComp e1 e2⟩)
    · simp only [hev, ↓reduceIte] at hbf_res
      obtain ⟨t2, td_ok, ht2, hsat, e2⟩ := hbf_res
      change t2 ≤ 5000 * B_s ^ 3 at ht2
      exact Or.inl ⟨t1 + t2, td_ok, by omega, hsat, execComp e1 e2⟩

attribute [irreducible] stageCoreBlock

/-- Stage loop body parameterized by `hasTimeout`: when `true`, first ticks the
stage-limit wheel `w_lim` (exiting `1` on timeout) before running `stageCoreBlock`; when
`false`, runs `stageCoreBlock` directly. -/
def stageBodyBlock (hasTimeout : Bool) : Block 4 :=
  if hasTimeout then
    (acrossFields2_irred 3 unaryWheel).seq2 (passJump 1) stageCoreBlock
  else
    stageCoreBlock

/-- `stageBodyBlock hasTimeout` has strictly positive length. -/
theorem stageBodyBlock_len_pos (hasTimeout : Bool) : 0 < (stageBodyBlock hasTimeout).len := by
  cases hasTimeout <;> simp only [stageBodyBlock, Bool.false_eq_true, ↓reduceIte] <;> len_pos

/-- Main halting loop (`Block 0`) iterating `stageBodyBlock hasTimeout`: halts with
`false` on exits `0`/`1` (malformed, exhausted, or timed out) and halts with `true` on exit `2`
(verified satisfying assignment). -/
def stageLoopBlock (hasTimeout : Bool) : Block 0 :=
  seq3 (loop3 (stageBodyBlock hasTimeout))
    (Block.haltBool false)
    (Block.haltBool false)
    (Block.haltBool true)

/-- `stageLoopBlock hasTimeout` has strictly positive length. -/
theorem stageLoopBlock_len_pos (hasTimeout : Bool) : 0 < (stageLoopBlock hasTimeout).len := by len_pos

private theorem not_satisfiable_of_bf_zero {n : Nat} {f : Formula n} {bf : Word}
    (hvz : PNP.BinaryCounter.value bf = 0)
    (hzero : ∀ g : Assignment n, PNP.BinaryCounter.value (List.ofFn g) = 0 → f.eval g = false)
    (hinv : ∀ g : Assignment n, PNP.BinaryCounter.value bf < PNP.BinaryCounter.value (List.ofFn g) →
      f.eval g = false) :
    ¬ FiniteSearch.Satisfiable f := by
  rintro ⟨g, hg⟩
  by_cases hvg : PNP.BinaryCounter.value (List.ofFn g) = 0
  · have := hzero g hvg; simp [hg] at this
  · have := hinv g (by omega); simp [hg] at this

/-- Total termination and exact correctness of the unbounded stage loop
(`stageLoopBlock false`): starting from any counter value `v` above which no assignment
satisfies `f`, the loop halts with `some (FiniteSearch.sat f)`. -/
theorem stageLoopBlock_unbounded_total {p : Program} {n : Nat} (f : Formula n)
    {base : Nat} {exits : Fin 0 → Nat}
    (h : Installed (stageLoopBlock false) p base exits) :
    ∀ (v s : Nat) (bf : Word) (M : Nat),
      PNP.BinaryCounter.value bf = v →
      bf.length = n →
      (∀ g : Assignment n, v < PNP.BinaryCounter.value (List.ofFn g) → f.eval g = false) →
      ∃ tf fin,
        Executes (step p)
          (base, [], none, encodeFields [encodeFormula f, List.replicate n true, bf, [], List.replicate s true] ++ blanks M)
          tf fin ∧
        haltOutput p fin = some (FiniteSearch.sat f) := by
  unfold stageLoopBlock at h
  obtain ⟨iLp, _, iHf, iHt⟩ := seq3_parts h
    (Or.inr (by simp)) (Or.inr (by simp)) (Or.inr (by simp))
  have iBody := loop3_body (stageBodyBlock_len_pos false) iLp
  simp only [stageBodyBlock, Bool.false_eq_true, ↓reduceIte] at iBody
  intro v
  induction v with
  | zero =>
      intro s bf M hv hbf hinv
      rcases stageCoreBlock_exec f bf [] s hbf iBody M with
        ⟨t1, td_ok, _, hsat, e1⟩ | ⟨t1, td_f, _, _, hvz, hzero, e1⟩ | ⟨_, _, _, _, _, _, hval', _, _⟩
      · dsimp only [exits4_two] at e1
        rw [entry_of_pos (by len_pos)] at e1
        obtain ⟨eh, ho⟩ := Block.haltBool_exec true iHt td_ok
        have hsat_eq : FiniteSearch.sat f = true := (FiniteSearch.sat_iff_satisfiable f).mpr hsat
        rw [hsat_eq]
        exact ⟨t1 + 1, _, execComp e1 eh, ho⟩
      · dsimp only [exits4_one] at e1
        rw [entry_of_pos (by len_pos)] at e1
        obtain ⟨eh, ho⟩ := Block.haltBool_exec false iHf td_f
        have hnsat := not_satisfiable_of_bf_zero hvz hzero (hv.symm ▸ hinv)
        have hsat_eq : FiniteSearch.sat f = false := by
          cases hs : FiniteSearch.sat f with
          | false => rfl
          | true => exact False.elim (hnsat ((FiniteSearch.sat_iff_satisfiable f).mp hs))
        rw [hsat_eq]
        exact ⟨t1 + 1, _, execComp e1 eh, ho⟩
      · omega
  | succ v' ih =>
      intro s bf M hv hbf hinv
      rcases stageCoreBlock_exec f bf [] s hbf iBody M with
        ⟨t1, td_ok, _, hsat, e1⟩ | ⟨_, _, _, _, hvz, _, _⟩ | ⟨t1, bf', M1, _, _, hlen', hval', hfalse, e1⟩
      · dsimp only [exits4_two] at e1
        rw [entry_of_pos (by len_pos)] at e1
        obtain ⟨eh, ho⟩ := Block.haltBool_exec true iHt td_ok
        have hsat_eq : FiniteSearch.sat f = true := (FiniteSearch.sat_iff_satisfiable f).mpr hsat
        rw [hsat_eq]
        exact ⟨t1 + 1, _, execComp e1 eh, ho⟩
      · omega
      · dsimp only [exits4_three] at e1
        have hv' : PNP.BinaryCounter.value bf' = v' := by omega
        have hinv' : ∀ g : Assignment n, v' < PNP.BinaryCounter.value (List.ofFn g) → f.eval g = false := by
          intro g hg
          by_cases hvg : PNP.BinaryCounter.value (List.ofFn g) = v' + 1
          · exact hfalse g (hvg.trans hv.symm)
          · exact hinv g (by omega)
        obtain ⟨t2, fin, e2, ho⟩ := ih (s + 1) bf' M1 hv' hlen' hinv'
        exact ⟨t1 + t2, fin, execComp e1 e2, ho⟩

/-- Polynomial-in-`s_star` acceptance bound for `stageLoopBlock false`: if some pair
`(e_wit, t_wit)` with `e_wit, t_wit ≤ s_star` satisfies `trialOk f e_wit t_wit = true`, the
unbounded loop halts with `some true` within `(k_rem + 1) * stageCap + 2` steps. -/
theorem stageLoopBlock_unbounded_target {p : Program} {n : Nat} (f : Formula n)
    {base : Nat} {exits : Fin 0 → Nat}
    (h : Installed (stageLoopBlock false) p base exits)
    (s_star : Nat) {e_wit t_wit : Nat} (he_w : e_wit ≤ s_star) (ht_w : t_wit ≤ s_star)
    (hok_w : trialOk f e_wit t_wit = true) :
    let xs := encodeFormula f
    let stageCap := 2 * 10 ^ 35 * (4 * (xs.length + s_star + 10)) ^ 13
    ∀ (k_rem s : Nat) (bf : Word) (M : Nat),
      s + k_rem = s_star →
      bf.length = n →
      (∀ g : Assignment n, PNP.BinaryCounter.value bf < PNP.BinaryCounter.value (List.ofFn g) →
        f.eval g = false) →
      ∃ tf fin, tf ≤ (k_rem + 1) * stageCap + 2 ∧
        Executes (step p)
          (base, [], none, encodeFields [xs, List.replicate n true, bf, [], List.replicate s true] ++ blanks M)
          tf fin ∧
        haltOutput p fin = some true := by
  dsimp only
  set xs := encodeFormula f
  set stageCap := 2 * 10 ^ 35 * (4 * (xs.length + s_star + 10)) ^ 13
  have hn_xs : n < xs.length := by simp [xs, encodeFormula, unary]
  have hsat_w : FiniteSearch.Satisfiable f := satisfiable_of_trialOk hok_w
  unfold stageLoopBlock at h
  obtain ⟨iLp, _, _, iHt⟩ := seq3_parts h
    (Or.inr (by simp)) (Or.inr (by simp)) (Or.inr (by simp))
  have iBody := loop3_body (stageBodyBlock_len_pos false) iLp
  simp only [stageBodyBlock, Bool.false_eq_true, ↓reduceIte] at iBody
  intro k_rem
  induction k_rem with
  | zero =>
      intro s bf M hsk hbf _
      have hs_eq : s = s_star := by omega
      subst hs_eq
      have hBs_le : fieldsCost [xs, List.replicate n true, bf, [], List.replicate s true] + xs.length + s + 30 ≤
          4 * (xs.length + s + 10) := by
        simp only [fieldsCost, List.length_replicate, List.length_nil, hbf]; omega
      rcases stageCoreBlock_exec f bf [] s hbf iBody M with
        ⟨t1, td_ok, ht1, _, e1⟩ | ⟨_, _, _, hdov, _, _, _⟩ | ⟨_, _, _, _, hdov, _, _, _, _⟩
      · have ht1' : t1 ≤ stageCap :=
          Nat.le_trans ht1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hBs_le 13))
        dsimp only [exits4_two] at e1
        rw [entry_of_pos (by len_pos)] at e1
        obtain ⟨eh, ho⟩ := Block.haltBool_exec true iHt td_ok
        exact ⟨t1 + 1, _, by omega, execComp e1 eh, ho⟩
      · have := hdov e_wit he_w t_wit ht_w; simp [hok_w] at this
      · have := hdov e_wit he_w t_wit ht_w; simp [hok_w] at this
  | succ k' ih =>
      intro s bf M hsk hbf hinv
      have hBs_le : fieldsCost [xs, List.replicate n true, bf, [], List.replicate s true] + xs.length + s + 30 ≤
          4 * (xs.length + s_star + 10) := by
        simp only [fieldsCost, List.length_replicate, List.length_nil, hbf]; omega
      rcases stageCoreBlock_exec f bf [] s hbf iBody M with
        ⟨t1, td_ok, ht1, _, e1⟩ | ⟨_, _, _, _, hvz, hzero, _⟩ |
        ⟨t1, bf', M1, ht1, _, hlen', hval', hfalse, e1⟩
      · have ht1' : t1 ≤ stageCap :=
          Nat.le_trans ht1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hBs_le 13))
        dsimp only [exits4_two] at e1
        rw [entry_of_pos (by len_pos)] at e1
        obtain ⟨eh, ho⟩ := Block.haltBool_exec true iHt td_ok
        refine ⟨t1 + 1, _, ?_, execComp e1 eh, ho⟩
        calc t1 + 1 ≤ stageCap + 2 := by omega
          _ ≤ (k' + 1 + 1) * stageCap + 2 := by
              have : stageCap ≤ (k' + 1 + 1) * stageCap :=
                Nat.le_mul_of_pos_left _ (by omega)
              omega
      · exact False.elim (not_satisfiable_of_bf_zero hvz hzero hinv hsat_w)
      · have ht1' : t1 ≤ stageCap :=
          Nat.le_trans ht1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hBs_le 13))
        dsimp only [exits4_three] at e1
        have hinv' : ∀ g : Assignment n,
            PNP.BinaryCounter.value bf' < PNP.BinaryCounter.value (List.ofFn g) → f.eval g = false := by
          intro g hg
          by_cases hvg : PNP.BinaryCounter.value (List.ofFn g) = PNP.BinaryCounter.value bf
          · exact hfalse g hvg
          · exact hinv g (by omega)
        obtain ⟨t2, fin, ht2, e2, ho⟩ := ih (s + 1) bf' M1 (by omega) hlen' hinv'
        refine ⟨t1 + t2, fin, ?_, execComp e1 e2, ho⟩
        calc t1 + t2 ≤ stageCap + ((k' + 1) * stageCap + 2) := Nat.add_le_add ht1' ht2
          _ = (k' + 1 + 1) * stageCap + 2 := step_mul_add stageCap (k' + 1) 2

/-- Execution specification of the timeout stage loop (`stageLoopBlock true`) with
cutoff `S_lim`: always halts within `(k_rem + 1) * stageCap + 2` steps, never falsely accepts
(`b = true → Satisfiable f`), and is guaranteed to accept if any `e, t < S_lim` satisfies
`trialOk f e t = true`. -/
theorem stageLoopBlock_timeout_exec {p : Program} {n : Nat} (f : Formula n)
    {base : Nat} {exits : Fin 0 → Nat}
    (h : Installed (stageLoopBlock true) p base exits) (S_lim : Nat) :
    let xs := encodeFormula f
    let stageCap := 3 * 10 ^ 35 * (4 * (xs.length + S_lim + 10)) ^ 13
    ∀ (k_rem s : Nat) (bf : Word) (M : Nat),
      s + k_rem = S_lim →
      bf.length = n →
      (∀ g : Assignment n, PNP.BinaryCounter.value bf < PNP.BinaryCounter.value (List.ofFn g) →
        f.eval g = false) →
      ∃ tf fin b,
        tf ≤ (k_rem + 1) * stageCap + 2 ∧
        Executes (step p)
          (base, [], none,
            encodeFields [xs, List.replicate n true, bf,
              List.replicate s false ++ List.replicate k_rem true, List.replicate s true] ++ blanks M)
          tf fin ∧
        haltOutput p fin = some b ∧
        (b = true → FiniteSearch.Satisfiable f) ∧
        ((∀ s' < s, ∀ e' ≤ s', ∀ t' ≤ s', trialOk f e' t' = false) →
          (∃ e < S_lim, ∃ t < S_lim, trialOk f e t = true) → b = true) := by
  dsimp only
  set xs := encodeFormula f
  set N_s := 4 * (xs.length + S_lim + 10)
  set stageCap := 3 * 10 ^ 35 * N_s ^ 13
  have hn_xs : n < xs.length := by simp [xs, encodeFormula, unary]
  have hNs1 : 1 ≤ N_s := by dsimp only [N_s]; omega
  have hNs1_13 : N_s ≤ N_s ^ 13 := le_pow_of_pos hNs1 (by decide)
  have h1_Ns13 : 1 ≤ N_s ^ 13 := olp hNs1
  unfold stageLoopBlock at h
  obtain ⟨iLp, _, iHf, iHt⟩ := seq3_parts h
    (Or.inr (by simp)) (Or.inr (by simp)) (Or.inr (by simp))
  have iBody := loop3_body (stageBodyBlock_len_pos true) iLp
  simp only [stageBodyBlock, ↓reduceIte] at iBody
  obtain ⟨iWh, iTo, iCore⟩ := s2p iBody
  intro k_rem
  induction k_rem with
  | zero =>
      intro s bf M hsk hbf _
      have hs_le : s ≤ S_lim := by omega
      simp only [List.replicate_zero, List.append_nil]
      obtain ⟨t0, R0, ht0, rfl, e0⟩ := acrossFields2_irred_exec [xs, List.replicate n true, bf] iWh
        (L := [])
        (R := encodeFields [List.replicate s false, List.replicate s true] ++ blanks M)
        (P := fun R0 => R0 = encodeFields [List.replicate s true, List.replicate s true] ++ blanks M)
        (Bnd := 3 * s + 4) (ei := 0)
        (fun hiUw => by
          have hexu := (unaryWheel_exec hiUw s 0 (leftStack [xs, List.replicate n true, bf] [])
            (encodeFields [List.replicate s true] ++ blanks M)).1 rfl
          exact ⟨3 * s + 4, _, le_rfl, rfl,
            by simpa only [encodeFields_cons, List.cons_append, List.append_assoc] using hexu⟩)
      have he0_in : encodeFields [xs, List.replicate n true, bf] ++
          (encodeFields [List.replicate s false, List.replicate s true] ++ blanks M) =
          encodeFields [xs, List.replicate n true, bf, List.replicate s false, List.replicate s true] ++ blanks M := by
        simp [encodeFields_append, List.append_assoc]
      rw [he0_in] at e0
      dsimp only [exits2_zero] at e0
      rw [entry_of_pos (passJump_len_pos 1)] at e0
      have e1 := passJump_exec iTo
        ([], none, encodeFields [xs, List.replicate n true, bf] ++
          (encodeFields [List.replicate s true, List.replicate s true] ++ blanks M))
      dsimp only [exits4_one] at e1
      rw [entry_of_pos (by len_pos)] at e1
      obtain ⟨eh, ho⟩ := Block.haltBool_exec false iHf _
      have ht0_le : t0 + 1 + 1 ≤ stageCap + 2 := by
        have ht0_N : t0 ≤ 10 * N_s := by
          dsimp only [N_s]
          simp only [fieldsCost, List.length_replicate, hbf] at ht0
          omega
        dsimp only [stageCap]; omega
      refine ⟨(t0 + 1) + 1, _, false, ?_, execComp (execComp e0 e1) eh, ho,
        fun hb => Bool.noConfusion hb, ?_⟩
      · simpa only [Nat.zero_add, Nat.one_mul] using ht0_le
      · intro hprev ⟨e, he, t, ht, hok⟩
        have hs_eq : s = S_lim := by omega
        have hmx : max e t < s := by rw [hs_eq]; exact Nat.max_lt.mpr ⟨he, ht⟩
        have := hprev (max e t) hmx e (Nat.le_max_left e t) t (Nat.le_max_right e t)
        simp [hok] at this
  | succ k' ih =>
      intro s bf M hsk hbf hinv
      set w_in := List.replicate s false ++ List.replicate (k' + 1) true
      set w_nx := List.replicate (s + 1) false ++ List.replicate k' true
      obtain ⟨t0, R0, ht0, rfl, e0⟩ := acrossFields2_irred_exec [xs, List.replicate n true, bf] iWh
        (L := [])
        (R := encodeFields [w_in, List.replicate s true] ++ blanks M)
        (P := fun R0 => R0 = encodeFields [w_nx, List.replicate s true] ++ blanks M)
        (Bnd := 2 * s + 5) (ei := 1)
        (fun hiUw => by
          have hexu := (unaryWheel_exec hiUw s (k' + 1) (leftStack [xs, List.replicate n true, bf] [])
            (encodeFields [List.replicate s true] ++ blanks M)).2 k' rfl
          exact ⟨2 * s + 5, _, le_rfl, rfl,
            by simpa only [w_in, w_nx, encodeFields_cons, List.cons_append, List.append_assoc] using hexu⟩)
      have he0_in : encodeFields [xs, List.replicate n true, bf] ++
          (encodeFields [w_in, List.replicate s true] ++ blanks M) =
          encodeFields [xs, List.replicate n true, bf, w_in, List.replicate s true] ++ blanks M := by
        simp [encodeFields_append, List.append_assoc]
      have he0_out : encodeFields [xs, List.replicate n true, bf] ++
          (encodeFields [w_nx, List.replicate s true] ++ blanks M) =
          encodeFields [xs, List.replicate n true, bf, w_nx, List.replicate s true] ++ blanks M := by
        simp [encodeFields_append, List.append_assoc]
      rw [he0_in, he0_out] at e0
      dsimp only [exits2_one] at e0
      rw [entry_of_pos stageCoreBlock_len_pos] at e0
      have ht0_le : t0 ≤ 10 * N_s := by
        dsimp only [N_s]; simp only [fieldsCost, List.length_replicate, hbf] at ht0; omega
      have hBs_le : fieldsCost [xs, List.replicate n true, bf, w_nx, List.replicate s true] + xs.length + s + 30 ≤ N_s := by
        dsimp only [N_s]
        simp only [fieldsCost, List.length_replicate, w_nx, List.length_append, hbf]
        omega
      rcases stageCoreBlock_exec f bf w_nx s hbf iCore M with
        ⟨t1, td_ok, ht1, hsat, e1⟩ | ⟨t1, td_f, ht1, hdov, hvz, hzero, e1⟩ |
        ⟨t1, bf', M1, ht1, hdov, hlen', hval', hfalse, e1⟩
      · have ht1' : t1 ≤ 2 * 10 ^ 35 * N_s ^ 13 :=
          Nat.le_trans ht1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hBs_le 13))
        dsimp only [exits4_two] at e1
        rw [entry_of_pos (by len_pos)] at e1
        obtain ⟨eh, ho⟩ := Block.haltBool_exec true iHt td_ok
        have hstep_le : t0 + t1 + 1 ≤ stageCap + 2 := by dsimp only [stageCap]; omega
        have hmul_le : stageCap ≤ (k' + 1 + 1) * stageCap := Nat.le_mul_of_pos_left _ (by omega)
        exact ⟨(t0 + t1) + 1, _, true, by omega, execComp (execComp e0 e1) eh, ho,
          fun _ => hsat, fun _ _ => rfl⟩
      · have ht1' : t1 ≤ 2 * 10 ^ 35 * N_s ^ 13 :=
          Nat.le_trans ht1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hBs_le 13))
        dsimp only [exits4_one] at e1
        rw [entry_of_pos (by len_pos)] at e1
        obtain ⟨eh, ho⟩ := Block.haltBool_exec false iHf td_f
        have hstep_le : t0 + t1 + 1 ≤ stageCap + 2 := by dsimp only [stageCap]; omega
        have hmul_le : stageCap ≤ (k' + 1 + 1) * stageCap := Nat.le_mul_of_pos_left _ (by omega)
        refine ⟨(t0 + t1) + 1, _, false, by omega, execComp (execComp e0 e1) eh, ho,
          fun hb => Bool.noConfusion hb, ?_⟩
        intro _ ⟨e, _, t, _, hok⟩
        exact False.elim (not_satisfiable_of_bf_zero hvz hzero hinv (satisfiable_of_trialOk hok))
      · have ht1' : t1 ≤ 2 * 10 ^ 35 * N_s ^ 13 :=
          Nat.le_trans ht1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hBs_le 13))
        dsimp only [exits4_three] at e1
        have hinv' : ∀ g : Assignment n,
            PNP.BinaryCounter.value bf' < PNP.BinaryCounter.value (List.ofFn g) → f.eval g = false := by
          intro g hg
          by_cases hvg : PNP.BinaryCounter.value (List.ofFn g) = PNP.BinaryCounter.value bf
          · exact hfalse g hvg
          · exact hinv g (by omega)
        obtain ⟨t2, fin, b, ht2, e2, ho, hb_sat, hb_dom⟩ :=
          ih (s + 1) bf' M1 (by omega) hlen' hinv'
        have hstep_le : t0 + t1 ≤ stageCap := by dsimp only [stageCap]; omega
        refine ⟨(t0 + t1) + t2, fin, b, ?_, execComp (execComp e0 e1) e2, ho, hb_sat, ?_⟩
        · calc (t0 + t1) + t2 ≤ stageCap + ((k' + 1) * stageCap + 2) := Nat.add_le_add hstep_le ht2
            _ = (k' + 1 + 1) * stageCap + 2 := step_mul_add stageCap (k' + 1) 2
        · intro hprev hdom
          apply hb_dom _ hdom
          intro s' hs' e' he' t' ht'
          rcases Nat.lt_succ_iff_lt_or_eq.mp hs' with hlt | rfl
          · exact hprev s' hlt e' he' t' ht'
          · exact hdov e' he' t' ht'

attribute [irreducible] stageBodyBlock stageLoopBlock

/-- Irreducible wrapper around `copyLastField k_pre` with trailing `passJump 0`. -/
def copyLastFieldIrred (k_pre : Nat) : Block 1 := (copyLastField k_pre).seq (passJump 0)
/-- `copyLastFieldIrred k_pre` has strictly positive length. -/
theorem copyLastFieldIrred_len_pos (k_pre : Nat) : 0 < (copyLastFieldIrred k_pre).len := by len_pos
/-- Execution bound for `copyLastFieldIrred k_pre`. -/
theorem copyLastFieldIrred_exec {p : Program} (ws : List Word) (w : Word) {k_pre : Nat}
    (hk : ws.length = k_pre) {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (copyLastFieldIrred k_pre) p base exits) (L : List Symbol) (M : Nat) :
    ∃ t M', t ≤ 4 * fieldsCost ws + (w.length + 3) * (6 * w.length + 28) + 1 ∧
      Executes (step p) (base, L, none, encodeFields (ws ++ [w]) ++ blanks M)
        t (exits 0, L, none, encodeFields (ws ++ [w, w]) ++ blanks M') := by
  subst hk
  unfold copyLastFieldIrred at h
  have i1 := sl h
  have i2 := h.seq_right
  obtain ⟨t, M', ht, e1⟩ := copyLastField_exec ws w i1 L M
  rw [entry_seq_passJump0, exits1_app, entry_of_pos (passJump_len_pos 0)] at e1
  have e2 := passJump_exec i2 (L, none, encodeFields (ws ++ [w, w]) ++ blanks M')
  exact ⟨t + 1, M', Nat.add_le_add_right ht 1, execComp e1 e2⟩

/-- Irreducible wrapper around `pushCopies d k_pre` with trailing `passJump 0`. -/
def pushCopiesIrred (d k_pre : Nat) : Block 1 := (pushCopies d k_pre).seq (passJump 0)
/-- `pushCopiesIrred d k_pre` has strictly positive length. -/
theorem pushCopiesIrred_len_pos (d k_pre : Nat) : 0 < (pushCopiesIrred d k_pre).len := by len_pos
/-- Execution bound for `pushCopiesIrred d k_pre`. -/
theorem pushCopiesIrred_exec {p : Program} (d : Nat) (ws : List Word) (w : Word) {k_pre : Nat}
    (hk : ws.length = k_pre) {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (pushCopiesIrred d k_pre) p base exits) (L : List Symbol) (M : Nat) :
    ∃ t M', t ≤ d * (4 * fieldsCost ws + 4 * d * (w.length + 2) + (w.length + 3) * (6 * w.length + 28)) + 1 ∧
      Executes (step p) (base, L, none, encodeFields (ws ++ [w]) ++ blanks M)
        t (exits 0, L, none, encodeFields (ws ++ List.replicate (d + 1) w) ++ blanks M') := by
  subst hk
  unfold pushCopiesIrred at h
  have i1 := sl h
  have i2 := h.seq_right
  obtain ⟨t, M', ht, e1⟩ := pushCopies_exec d ws w i1 L M
  rw [entry_seq_passJump0, exits1_app, entry_of_pos (passJump_len_pos 0)] at e1
  have e2 := passJump_exec i2 (L, none, encodeFields (ws ++ List.replicate (d + 1) w) ++ blanks M')
  exact ⟨t + 1, M', Nat.add_le_add_right ht 1, execComp e1 e2⟩

/-- Irreducible wrapper around `wheelAppendConst d k_pre k_mid bs` with trailing
`passJump 0`. -/
def wheelAppendConstIrred (d k_pre k_mid : Nat) (bs : Word) : Block 1 :=
  (wheelAppendConst d k_pre k_mid bs).seq (passJump 0)
/-- `wheelAppendConstIrred d k_pre k_mid bs` has strictly positive length. -/
theorem wheelAppendConstIrred_len_pos (d k_pre k_mid : Nat) (bs : Word) :
    0 < (wheelAppendConstIrred d k_pre k_mid bs).len := by len_pos
/-- Execution bound for `wheelAppendConstIrred d k_pre k_mid bs`. -/
theorem wheelAppendConstIrred_exec {p : Program} (d U : Nat) (pre mid : List Word) (acc bs : Word)
    {k_pre k_mid : Nat} (hpre : pre.length = k_pre) (hmid : mid.length = k_mid)
    {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (wheelAppendConstIrred d k_pre k_mid bs) p base exits) (L : List Symbol) (M : Nat) :
    let innerBnd := 2 * fieldsCost mid + (2 * (acc.length + U ^ d * bs.length) + 3 * bs.length + 4)
    ∃ t M', t ≤ 2 * fieldsCost pre + (U + 1) ^ d * (innerBnd + d * (4 * U + 12)) + 1 ∧
      Executes (step p) (base, L, none,
        encodeFields (pre ++ List.replicate d (List.replicate U true) ++ mid ++ [acc]) ++ blanks M)
        t (exits 0, L, none,
          encodeFields (pre ++ List.replicate d (List.replicate U true) ++ mid ++
            [acc ++ (List.replicate (U ^ d) bs).flatten]) ++ blanks M') := by
  dsimp only
  subst hpre; subst hmid
  unfold wheelAppendConstIrred at h
  have i1 := sl h
  have i2 := h.seq_right
  obtain ⟨t, M', ht, e1⟩ := wheelAppendConst_exec d U pre mid acc bs i1 L M
  rw [entry_seq_passJump0, exits1_app, entry_of_pos (passJump_len_pos 0)] at e1
  have e2 := passJump_exec i2 (L, none,
    encodeFields (pre ++ List.replicate d (List.replicate U true) ++ mid ++
      [acc ++ (List.replicate (U ^ d) bs).flatten]) ++ blanks M')
  exact ⟨t + 1, M', Nat.add_le_add_right ht 1, execComp e1 e2⟩

attribute [irreducible] copyLastFieldIrred pushCopiesIrred wheelAppendConstIrred

/-- Deletes `m` consecutive wheel fields immediately preceding the rightmost field `w`
(after `k_base` prefix fields) by repeatedly applying `dropFirstField`. -/
def dropWheelsRight (k_base : Nat) : Nat → Block 1
  | 0 => passJump 0
  | m + 1 => (acrossFields1_irred (k_base + m) dropFirstField).seq (dropWheelsRight k_base m)

/-- `dropWheelsRight k_base m` has strictly positive length. -/
theorem dropWheelsRight_len_pos (k_base : Nat) : ∀ m, 0 < (dropWheelsRight k_base m).len
  | 0 => passJump_len_pos 0
  | m + 1 => by len_pos

/-- Execution bound for `dropWheelsRight k_base m`: transforms
`pre ++ replicate m u ++ [w]` into `pre ++ [w]`. -/
theorem dropWheelsRight_exec {p : Program} (pre : List Word) (u w : Word) {k_base : Nat}
    (hpre : pre.length = k_base) :
    ∀ (m : Nat) {base : Nat} {exits : Fin 1 → Nat}
      (_h : Installed (dropWheelsRight k_base m) p base exits) (M : Nat),
      let dropCap := 2 * fieldsCost pre + 2 * m * (u.length + 2) +
        (u.length + 2) * (8 * u.length + 6 * w.length + 24) + 1
      ∃ t M', t ≤ m * dropCap + 1 ∧
        Executes (step p) (base, [], none, encodeFields (pre ++ List.replicate m u ++ [w]) ++ blanks M)
          t (exits 0, [], none, encodeFields (pre ++ [w]) ++ blanks M')
  | 0, base, exits, h, M => by
      dsimp only [dropWheelsRight] at h
      have e1 := passJump_exec h ([], none, encodeFields (pre ++ [w]) ++ blanks M)
      exact ⟨1, M, by simp, by simpa only [List.replicate_zero, List.append_nil] using e1⟩
  | m + 1, base, exits, h, M => by
      dsimp only
      set dropCap := 2 * fieldsCost pre + 2 * (m + 1) * (u.length + 2) +
        (u.length + 2) * (8 * u.length + 6 * w.length + 24) + 1
      unfold dropWheelsRight at h
      have i1 := sl h
      have i2 := h.seq_right
      set pre_m := pre ++ List.replicate m u
      have hprem_len : pre_m.length = k_base + m := by simp [pre_m, hpre]
      have hi1' : Installed (acrossFields1_irred pre_m.length dropFirstField) p _ _ := hprem_len.symm ▸ i1
      obtain ⟨t1, R1, ht1, ⟨M1, rfl⟩, e1⟩ := acrossFields1_irred_exec pre_m hi1'
        (L := []) (R := encodeFields [u, w] ++ blanks M)
        (P := fun R1 => ∃ M1, R1 = encodeFields [w] ++ blanks M1)
        (Bnd := (u.length + 2) * (8 * u.length + 6 * w.length + 24))
        (fun {bB eB} hiDf => by
          obtain ⟨td, M1, htd, hexd⟩ := dropFirstField_exec hiDf u w _ M
          rw [entry_of_pos (by len_pos)]
          exact ⟨td, _, htd, ⟨M1, rfl⟩, hexd⟩)
      rw [hprem_len, exits1_app, entry_of_pos (dropWheelsRight_len_pos k_base m)] at e1
      obtain ⟨t2, M2, ht2, e2⟩ := dropWheelsRight_exec pre u w hpre m i2 M1
      have he1_in : encodeFields pre_m ++ (encodeFields [u, w] ++ blanks M) =
          encodeFields (pre ++ List.replicate (m + 1) u ++ [w]) ++ blanks M := by
        simp [pre_m, List.replicate_succ', encodeFields_append, List.append_assoc]
      have he1_out : encodeFields pre_m ++ (encodeFields [w] ++ blanks M1) =
          encodeFields (pre ++ List.replicate m u ++ [w]) ++ blanks M1 := by
        simp [pre_m, encodeFields_append, List.append_assoc]
      rw [he1_in, he1_out] at e1
      have ht1_cap : t1 ≤ dropCap := by
        dsimp only [dropCap]
        simp only [pre_m, fieldsCost_append, fieldsCost_replicate] at ht1
        have h2m : 2 * (m * (u.length + 2)) ≤ 2 * (m + 1) * (u.length + 2) := by
          rw [Nat.mul_assoc 2 (m + 1)]
          exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ (by omega))
        omega
      have hcap_mono : 2 * fieldsCost pre + 2 * m * (u.length + 2) +
          (u.length + 2) * (8 * u.length + 6 * w.length + 24) + 1 ≤ dropCap := by
        dsimp only [dropCap]
        have h2m : 2 * m * (u.length + 2) ≤ 2 * (m + 1) * (u.length + 2) :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      have ht2_cap : t2 ≤ m * dropCap + 1 :=
        Nat.le_trans ht2 (Nat.add_le_add_right (Nat.mul_le_mul_left m hcap_mono) 1)
      refine ⟨t1 + t2, M2, ?_, execComp e1 e2⟩
      calc t1 + t2 ≤ dropCap + (m * dropCap + 1) := Nat.add_le_add ht1_cap ht2_cap
        _ = (m + 1) * dropCap + 1 := step_mul_add dropCap m 1

attribute [irreducible] dropWheelsRight

/-- Constant factor bounding the step cost of `initTimeoutFields (some (c_bound, k_bound))`. -/
def initTimeoutCost (c_bound k_bound : Nat) : Nat :=
  2000 * 2 ^ k_bound * (c_bound + k_bound + 1) ^ 2

/-- Appends the stage-limit wheel `w_lim` and initial stage counter `[]` (`s = 0`)
after `[xs, u_n, bf]`: for `none` pushes `[]`; for `some (c_bound, k_bound)` constructs
`1^(c_bound * (|xs| + 1) ^ k_bound)` using nested wheels and drops the helper wheels. -/
def initTimeoutFields : Option (Nat × Nat) → Block 1
  | none => (pushFieldIrred 3).seq (pushFieldIrred 4)
  | some (c_bound, 0) =>
      (pushFieldIrred 3).seq
        ((appendConstIrred 3 (List.replicate c_bound true)).seq (pushFieldIrred 4))
  | some (c_bound, d + 1) =>
      (pushFieldIrred 3).seq
        ((appendConstIrred 3 [true]).seq
          ((mapScanIrred 0 2 (fun _ => [true])).seq
            ((pushCopiesIrred d 3).seq
              ((pushFieldIrred (d + 4)).seq
                ((wheelAppendConstIrred (d + 1) 3 0 (List.replicate c_bound true)).seq
                  ((dropWheelsRight 3 (d + 1)).seq (pushFieldIrred 4)))))))

/-- `initTimeoutFields optBound` has strictly positive length. -/
theorem initTimeoutFields_len_pos (optBound : Option (Nat × Nat)) :
    0 < (initTimeoutFields optBound).len := by
  rcases optBound with _ | ⟨c_bound, _ | d⟩ <;> len_pos

/-- Execution bound for `initTimeoutFields none`: appends `[ [], [] ]` within
`40 * (xs.length + 5)` steps. -/
theorem initTimeoutFields_none_exec {p : Program} (xs u_n bf : Word)
    (hun : u_n.length ≤ xs.length) (hbf : bf.length ≤ xs.length)
    {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (initTimeoutFields none) p base exits) (M : Nat) :
    ∃ tf M', tf ≤ 40 * (xs.length + 5) ∧
      Executes (step p) (base, [], none, encodeFields [xs, u_n, bf] ++ blanks M)
        tf (exits 0, [], none, encodeFields [xs, u_n, bf, [], []] ++ blanks M') := by
  unfold initTimeoutFields at h
  have i1 := sl h
  have i2 := h.seq_right
  obtain ⟨t1, M1, ht1, e1⟩ := pushFieldIrred_exec [xs, u_n, bf] rfl i1 [] M
  rw [exits1_app, entry_of_pos (pushFieldIrred_len_pos 4)] at e1
  obtain ⟨t2, M2, ht2, e2⟩ := pushFieldIrred_exec [xs, u_n, bf, []] rfl i2 [] M1
  simp only [fieldsCost, List.length_nil] at ht1 ht2
  exact ⟨t1 + t2, M2, by omega,
    by simpa only [List.cons_append, List.nil_append] using execComp e1 e2⟩

/-- Execution bound for `initTimeoutFields (some (c_bound, k_bound))`: constructs
`w_lim = 1^(c_bound * (|xs| + 1) ^ k_bound)` and empty stage `[]` within
`initTimeoutCost c_bound k_bound * (|xs| + 1) ^ (2 * k_bound + 4)` steps. -/
theorem initTimeoutFields_some_exec {p : Program} (c_bound k_bound : Nat) (xs u_n bf : Word)
    (hun : u_n.length ≤ xs.length) (hbf : bf.length ≤ xs.length)
    {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (initTimeoutFields (some (c_bound, k_bound))) p base exits) (M : Nat) :
    let N := xs.length + 1
    let S_lim := c_bound * N ^ k_bound
    ∃ tf M', tf ≤ initTimeoutCost c_bound k_bound * N ^ (2 * k_bound + 4) ∧
      Executes (step p) (base, [], none, encodeFields [xs, u_n, bf] ++ blanks M)
        tf (exits 0, [], none, encodeFields [xs, u_n, bf, List.replicate S_lim true, []] ++ blanks M') := by
  dsimp only
  set N := xs.length + 1
  have hN1 : 1 ≤ N := by dsimp only [N]; omega
  set P3 := [xs, u_n, bf]
  have hfp3 : fieldsCost P3 ≤ 9 * N := by
    dsimp only [N]; simp only [P3, fieldsCost]; omega
  cases k_bound with
  | zero =>
      simp only [Nat.pow_zero, Nat.mul_one, Nat.mul_zero, Nat.zero_add]
      unfold initTimeoutFields at h
      have i1 := sl h
      have i2 := sl h.seq_right
      have i3 := h.seq_right.seq_right
      obtain ⟨t1, M1, ht1, e1⟩ := pushFieldIrred_exec P3 rfl i1 [] M
      obtain ⟨t2, M2, ht2, e2⟩ := appendConstIrred_exec P3 [] (List.replicate c_bound true) rfl i2 [] M1
      simp only [List.nil_append] at e2
      obtain ⟨t3, M3, ht3, e3⟩ :=
        pushFieldIrred_exec (P3 ++ [List.replicate c_bound true]) (by simp [P3]) i3 [] M2
      rw [exits1_app, entry_seq, entry_of_pos (appendConstIrred_len_pos _ _)] at e1
      rw [exits1_app, entry_of_pos (pushFieldIrred_len_pos 4)] at e2
      simp only [fieldsCost_append, fieldsCost, List.length_nil, List.length_replicate] at ht1 ht2 ht3
      have hN1_4 : N ≤ N ^ 4 := le_pow_of_pos hN1 (by decide)
      have h1_N4 : 1 ≤ N ^ 4 := olp hN1
      have hc_le : c_bound + 1 ≤ (c_bound + 0 + 1) ^ 2 := by
        have : 1 ≤ c_bound + 0 + 1 := by omega
        calc c_bound + 1 = (c_bound + 0 + 1) ^ 1 := by simp
          _ ≤ (c_bound + 0 + 1) ^ 2 := Nat.pow_le_pow_right this (by decide)
      have ht_sum : t1 + (t2 + t3) ≤ 100 * ((c_bound + 1) * N) := by
        have h1 : (c_bound + 1) * N = c_bound * N + N := by oring
        have hcN : c_bound ≤ c_bound * N := Nat.le_mul_of_pos_right c_bound hN1
        omega
      have ht_tot : t1 + (t2 + t3) ≤ initTimeoutCost c_bound 0 * N ^ 4 := by
        dsimp only [initTimeoutCost, Nat.pow_zero, Nat.mul_one]
        calc t1 + (t2 + t3) ≤ (100 * (c_bound + 1)) * N := by
              simpa only [Nat.mul_assoc] using ht_sum
          _ ≤ (2000 * (c_bound + 0 + 1) ^ 2) * N ^ 4 :=
              Nat.mul_le_mul (by omega) hN1_4
      exact ⟨t1 + (t2 + t3), M3, ht_tot,
        by simpa only [P3, List.cons_append, List.nil_append] using execComp e1 (execComp e2 e3)⟩
  | succ d =>
      set K_i := 2 * (d + 1) + 4
      set CK := c_bound + (d + 1) + 1
      have hCK1 : 1 ≤ CK := by dsimp only [CK]; omega
      have hCK_sq : CK ≤ CK ^ 2 := le_pow_of_pos hCK1 (by decide)
      have h1_CK2 : 1 ≤ CK ^ 2 := olp hCK1
      have h1_pow2 : 1 ≤ 2 ^ (d + 1) := olp (by decide)
      have hNK1 : N ≤ N ^ K_i := le_pow_of_pos hN1 (by dsimp only [K_i]; omega)
      have hNK2 : N ^ 2 ≤ N ^ K_i := Nat.pow_le_pow_right hN1 (by dsimp only [K_i]; omega)
      have hNK_d1 : N ^ (d + 1) ≤ N ^ K_i := Nat.pow_le_pow_right hN1 (by dsimp only [K_i]; omega)
      have hNK_d2 : N ^ (d + 2) ≤ N ^ K_i := Nat.pow_le_pow_right hN1 (by dsimp only [K_i]; omega)
      have hNK_2d2 : N ^ (2 * (d + 1)) ≤ N ^ K_i := Nat.pow_le_pow_right hN1 (by dsimp only [K_i]; omega)
      have h1_NKi : 1 ≤ N ^ K_i := olp hN1
      have h1_Nd1 : 1 ≤ N ^ (d + 1) := olp hN1
      have hN_Nd1 : N ≤ N ^ (d + 1) := by
        calc N = N ^ 1 := (Nat.pow_one N).symm
          _ ≤ N ^ (d + 1) := Nat.pow_le_pow_right hN1 (by omega)
      have hN_Nd2 : N ≤ N ^ (d + 2) := by
        calc N = N ^ 1 := (Nat.pow_one N).symm
          _ ≤ N ^ (d + 2) := Nat.pow_le_pow_right hN1 (by omega)
      have h1_Nd2 : 1 ≤ N ^ (d + 2) := olp hN1
      unfold initTimeoutFields at h
      have i1 := sl h
      have i2 := sl h.seq_right
      have i3 := sl h.seq_right.seq_right
      have i4 := sl h.seq_right.seq_right.seq_right
      have i5 := sl h.seq_right.seq_right.seq_right.seq_right
      have i6 := sl h.seq_right.seq_right.seq_right.seq_right.seq_right
      have i7 := sl h.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right
      have i8 := h.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right
      set u_N := List.replicate N true
      set w_lim := List.replicate (c_bound * N ^ (d + 1)) true
      obtain ⟨t1, M1, ht1, e1⟩ := pushFieldIrred_exec P3 rfl i1 [] M
      obtain ⟨t2, M2, ht2, e2⟩ := appendConstIrred_exec P3 [] [true] rfl i2 [] M1
      simp only [List.nil_append] at e2
      obtain ⟨t3, M3, ht3, e3⟩ :=
        mapScanIrred_exec [] [u_n, bf] (fun _ => [true]) xs [true] rfl rfl i3 [] M2
      have hfl_x : [true] ++ xs.flatMap (fun _ => [true]) = u_N := by
        have h : ∀ l : Word, l.flatMap (fun _ => [true]) = List.replicate l.length true := by
          intro l; induction l with | nil => rfl | cons _ l ih => simp [ih, List.replicate_succ]
        rw [h]; simp [u_N, N, List.replicate_succ]
      rw [hfl_x] at e3
      obtain ⟨t4, M4, ht4, e4⟩ := pushCopiesIrred_exec d P3 u_N rfl i4 [] M3
      obtain ⟨t5, M5, ht5, e5⟩ :=
        pushFieldIrred_exec (P3 ++ List.replicate (d + 1) u_N) (by simp [P3]) i5 [] M4
      obtain ⟨t6, M6, ht6, e6⟩ :=
        wheelAppendConstIrred_exec (d + 1) N P3 [] [] (List.replicate c_bound true) rfl rfl i6 [] M5
      have hfl_w : [] ++ (List.replicate (N ^ (d + 1)) (List.replicate c_bound true)).flatten = w_lim := by
        rw [List.nil_append, replicate_flatten_replicate, Nat.mul_comm]
      rw [hfl_w] at e6
      obtain ⟨t7, M7, ht7, e7⟩ := dropWheelsRight_exec P3 u_N w_lim rfl (d + 1) i7 M6
      obtain ⟨t8, M8, ht8, e8⟩ := pushFieldIrred_exec (P3 ++ [w_lim]) (by simp [P3]) i8 [] M7
      -- Align `e1..e8`:
      rw [exits1_app, entry_seq, entry_of_pos (appendConstIrred_len_pos _ _)] at e1
      rw [exits1_app, entry_seq, entry_of_pos (mapScanIrred_len_pos _ _ _)] at e2
      rw [exits1_app, entry_seq, entry_of_pos (pushCopiesIrred_len_pos _ _)] at e3
      rw [exits1_app, entry_seq, entry_of_pos (pushFieldIrred_len_pos _)] at e4
      rw [exits1_app, entry_seq, entry_of_pos (wheelAppendConstIrred_len_pos _ _ _ _)] at e5
      rw [exits1_app, entry_seq, entry_of_pos (dropWheelsRight_len_pos _ _)] at e6
      rw [exits1_app, entry_of_pos (pushFieldIrred_len_pos 4)] at e7
      have he23_eq : encodeFields ([] ++ (xs :: ([u_n, bf] ++ [[true]]))) ++ blanks M2 =
          encodeFields (P3 ++ [[true]]) ++ blanks M2 := by simp [P3]
      have he34_eq : encodeFields ([] ++ (xs :: ([u_n, bf] ++ [u_N]))) ++ blanks M3 =
          encodeFields (P3 ++ [u_N]) ++ blanks M3 := by simp [P3]
      have he56_eq : encodeFields (P3 ++ List.replicate (d + 1) (List.replicate N true) ++ [] ++ [[]]) ++ blanks M5 =
          encodeFields ((P3 ++ List.replicate (d + 1) u_N) ++ [[]]) ++ blanks M5 := by
        simp [u_N, List.append_assoc]
      have he67_eq : encodeFields (P3 ++ List.replicate (d + 1) (List.replicate N true) ++ [] ++ [w_lim]) ++ blanks M6 =
          encodeFields (P3 ++ List.replicate (d + 1) u_N ++ [w_lim]) ++ blanks M6 := by
        simp [u_N, List.append_assoc]
      rw [he23_eq] at e3
      rw [he34_eq] at e3
      rw [he56_eq] at e6
      rw [he67_eq] at e6
      have he_all := execComp e1 (execComp e2 (execComp e3 (execComp e4 (execComp e5 (execComp e6 (execComp e7 e8))))))
      -- Step bounds (right-associate nonlinear atoms so `omega` closes in O(1)):
      set Z := CK ^ 2 * N ^ K_i
      have hZ1 : 1 ≤ Z := Nat.mul_pos h1_CK2 h1_NKi
      have ht123 : t1 + (t2 + t3) ≤ 100 * Z := by
        simp only [fieldsCost, List.length_nil, List.length_singleton, max_self] at ht1 ht2 ht3
        have ht3_m : (xs.length + 1) *
            (2 * xs.length + 2 * (u_n.length + 2 + (bf.length + 2 + 0)) + 2 * (1 + xs.length * (1 + 1)) + 3 * (1 + 1) + 16) ≤
            N * (34 * N) := Nat.mul_le_mul (by dsimp only [N]; omega) (by dsimp only [N]; omega)
        rw [mul_const_sq 34 N] at ht3_m
        have hN_N2 : N ≤ N ^ 2 := le_pow_of_pos hN1 (by decide)
        have h1_N2 : 1 ≤ N ^ 2 := olp hN1
        have ht123_N2 : t1 + (t2 + t3) ≤ 100 * N ^ 2 := by omega
        calc t1 + (t2 + t3) ≤ 100 * (1 * N ^ 2) := by simpa using ht123_N2
          _ ≤ 100 * Z := Nat.mul_le_mul_left 100 (Nat.mul_le_mul h1_CK2 hNK2)
      have ht4' : t4 ≤ 200 * Z := by
        simp only [u_N, List.length_replicate] at ht4
        have h_in4 : 4 * fieldsCost P3 + 4 * d * (N + 2) + (N + 3) * (6 * N + 28) ≤ 190 * (CK * N ^ 2) := by
          have hp1 : (N + 3) * (6 * N + 28) ≤ 136 * (CK * N ^ 2) := by
            calc (N + 3) * (6 * N + 28) ≤ (4 * N) * (34 * N) := Nat.mul_le_mul (by omega) (by omega)
              _ = 136 * (1 * N ^ 2) := by rw [mul_lin_sq 4 34 N, Nat.one_mul]
              _ ≤ 136 * (CK * N ^ 2) := Nat.mul_le_mul_left 136 (Nat.mul_le_mul_right _ hCK1)
          have hp2 : 4 * fieldsCost P3 + 4 * d * (N + 2) ≤ 50 * (CK * N ^ 2) := by
            have h4f : 4 * fieldsCost P3 ≤ 36 * N := by omega
            have h4d : 4 * d * (N + 2) ≤ d * (12 * N) := by
              rw [show 4 * d * (N + 2) = d * (4 * N + 8) by oring]
              exact Nat.mul_le_mul_left d (by omega)
            have hsum : 36 * N + d * (12 * N) ≤ (d + 1) * (36 * N) := by
              have : d * (12 * N) ≤ d * (36 * N) := Nat.mul_le_mul_left d (by omega)
              calc 36 * N + d * (12 * N) ≤ 36 * N + d * (36 * N) := by omega
                _ = (d + 1) * (36 * N) := by oring
            have hN_N2 : N ≤ N ^ 2 := le_pow_of_pos hN1 (by decide)
            calc 4 * fieldsCost P3 + 4 * d * (N + 2) ≤ (d + 1) * (36 * N) := by omega
              _ ≤ CK * (50 * N ^ 2) := Nat.mul_le_mul (by dsimp only [CK]; omega) (by omega)
              _ = 50 * (CK * N ^ 2) := Nat.mul_left_comm CK 50 (N ^ 2)
          omega
        have hm := Nat.mul_le_mul (show d ≤ CK by dsimp only [CK]; omega) h_in4
        rw [mul_const_sq_mul 190 CK (N ^ 2)] at hm
        have hmZ : CK ^ 2 * N ^ 2 ≤ Z := Nat.mul_le_mul_left (CK ^ 2) hNK2
        have hm' : d * (4 * fieldsCost P3 + 4 * d * (N + 2) + (N + 3) * (6 * N + 28)) ≤ 190 * Z :=
          Nat.le_trans hm (Nat.mul_le_mul_left 190 hmZ)
        omega
      have ht5' : t5 ≤ 40 * Z := by
        simp only [fieldsCost_append, fieldsCost_replicate, u_N, List.length_replicate] at ht5
        have h1 : (d + 1) * (N + 2) ≤ 3 * (CK * N) := by
          calc (d + 1) * (N + 2) ≤ CK * (3 * N) := Nat.mul_le_mul (by dsimp only [CK]; omega) (by omega)
            _ = 3 * (CK * N) := Nat.mul_left_comm CK 3 N
        have h2 : fieldsCost P3 ≤ 9 * (CK * N) := by
          calc fieldsCost P3 ≤ 9 * (1 * N) := by simpa using hfp3
            _ ≤ 9 * (CK * N) := Nat.mul_le_mul_left 9 (Nat.mul_le_mul_right N hCK1)
        have h3 : 1 ≤ CK * N := Nat.mul_pos hCK1 hN1
        have h4 : t5 ≤ 30 * (CK * N) := by omega
        have hCKN_Z : CK * N ≤ Z := Nat.mul_le_mul hCK_sq hNK1
        exact Nat.le_trans h4 (Nat.le_trans (Nat.mul_le_mul_left 30 hCKN_Z) (by omega))
      have ht6' : t6 ≤ 50 * (2 ^ (d + 1) * Z) := by
        simp only [fieldsCost, List.length_nil, List.length_replicate] at ht6
        have hN1_pow : (N + 1) ^ (d + 1) ≤ 2 ^ (d + 1) * N ^ (d + 1) := by
          calc (N + 1) ^ (d + 1) ≤ (2 * N) ^ (d + 1) := Nat.pow_le_pow_left (by omega) (d + 1)
            _ = 2 ^ (d + 1) * N ^ (d + 1) := by rw [Nat.mul_pow]
        have hin6 : 2 * 0 + (2 * (0 + N ^ (d + 1) * c_bound) + 3 * c_bound + 4) + (d + 1) * (4 * N + 12) ≤
            25 * (CK * N ^ (d + 1)) := by
          have hc1 : 3 * c_bound + 4 ≤ 7 * (CK * N ^ (d + 1)) := by
            calc 3 * c_bound + 4 ≤ 7 * (CK * 1) := by dsimp only [CK]; omega
              _ ≤ 7 * (CK * N ^ (d + 1)) := Nat.mul_le_mul_left 7 (Nat.mul_le_mul_left CK h1_Nd1)
          have hc2 : N ^ (d + 1) * c_bound ≤ CK * N ^ (d + 1) := by
            rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (by dsimp only [CK]; omega)
          have hc3 : (d + 1) * (4 * N + 12) ≤ 16 * (CK * N ^ (d + 1)) := by
            calc (d + 1) * (4 * N + 12) ≤ CK * (16 * N) :=
                  Nat.mul_le_mul (by dsimp only [CK]; omega) (by omega)
              _ ≤ CK * (16 * N ^ (d + 1)) := Nat.mul_le_mul_left CK (Nat.mul_le_mul_left 16 hN_Nd1)
              _ = 16 * (CK * N ^ (d + 1)) := Nat.mul_left_comm CK 16 (N ^ (d + 1))
          omega
        have hmul6 := Nat.mul_le_mul hN1_pow hin6
        have hring6 : (2 ^ (d + 1) * N ^ (d + 1)) * (25 * (CK * N ^ (d + 1))) =
            25 * (2 ^ (d + 1) * (CK * N ^ (2 * (d + 1)))) := by
          rw [show 2 * (d + 1) = (d + 1) + (d + 1) by omega, Nat.pow_add N (d + 1) (d + 1)]
          exact (fun p n c : Nat => show (p * n) * (25 * (c * n)) = 25 * (p * (c * (n * n))) by ring)
            (2 ^ (d + 1)) (N ^ (d + 1)) CK
        rw [hring6] at hmul6
        have hsubZ : 2 ^ (d + 1) * (CK * N ^ (2 * (d + 1))) ≤ 2 ^ (d + 1) * Z :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hCK_sq hNK_2d2)
        have hmul6' : (N + 1) ^ (d + 1) *
            (2 * 0 + (2 * (0 + N ^ (d + 1) * c_bound) + 3 * c_bound + 4) + (d + 1) * (4 * N + 12)) ≤
            25 * (2 ^ (d + 1) * Z) :=
          Nat.le_trans hmul6 (Nat.mul_le_mul_left 25 hsubZ)
        have hpre6 : 2 * fieldsCost P3 + 1 ≤ 20 * (2 ^ (d + 1) * Z) := by
          calc 2 * fieldsCost P3 + 1 ≤ 20 * (1 * (1 * N)) := by simp; omega
            _ ≤ 20 * (2 ^ (d + 1) * Z) :=
                Nat.mul_le_mul_left 20 (Nat.mul_le_mul h1_pow2 (Nat.mul_le_mul h1_CK2 hNK1))
        omega
      have ht7' : t7 ≤ 200 * Z := by
        simp only [u_N, w_lim, List.length_replicate] at ht7
        have hd_cap : 2 * fieldsCost P3 + 2 * (d + 1) * (N + 2) +
            (N + 2) * (8 * N + 6 * (c_bound * N ^ (d + 1)) + 24) + 1 ≤ 150 * (CK * N ^ (d + 2)) := by
          have hp1 : 2 * fieldsCost P3 + 2 * (d + 1) * (N + 2) + 1 ≤ 30 * (CK * N ^ (d + 2)) := by
            have h1 : 2 * (d + 1) * (N + 2) ≤ 6 * (CK * N) := by
              calc 2 * (d + 1) * (N + 2) = (d + 1) * (2 * N + 4) := by oring
                _ ≤ CK * (6 * N) := Nat.mul_le_mul (by dsimp only [CK]; omega) (by omega)
                _ = 6 * (CK * N) := Nat.mul_left_comm CK 6 N
            have h2 : 2 * fieldsCost P3 + 1 ≤ 20 * (CK * N) := by
              calc 2 * fieldsCost P3 + 1 ≤ 20 * (1 * N) := by simp; omega
                _ ≤ 20 * (CK * N) := Nat.mul_le_mul_left 20 (Nat.mul_le_mul_right N hCK1)
            calc 2 * fieldsCost P3 + 2 * (d + 1) * (N + 2) + 1 ≤ 30 * (CK * N) := by omega
              _ ≤ 30 * (CK * N ^ (d + 2)) := Nat.mul_le_mul_left 30 (Nat.mul_le_mul_left CK hN_Nd2)
          have hp2 : (N + 2) * (8 * N + 6 * (c_bound * N ^ (d + 1)) + 24) ≤ 120 * (CK * N ^ (d + 2)) := by
            have hb_in : 8 * N + 6 * (c_bound * N ^ (d + 1)) + 24 ≤ 40 * (CK * N ^ (d + 1)) := by
              have hcb : c_bound * N ^ (d + 1) ≤ CK * N ^ (d + 1) :=
                Nat.mul_le_mul_right _ (by dsimp only [CK]; omega)
              have h8N : 8 * N + 24 ≤ 32 * (CK * N ^ (d + 1)) := by
                calc 8 * N + 24 ≤ 32 * (1 * N) := by simp; omega
                  _ ≤ 32 * (CK * N ^ (d + 1)) := Nat.mul_le_mul_left 32 (Nat.mul_le_mul hCK1 hN_Nd1)
              omega
            calc (N + 2) * (8 * N + 6 * (c_bound * N ^ (d + 1)) + 24)
                ≤ (3 * N) * (40 * (CK * N ^ (d + 1))) := Nat.mul_le_mul (by omega) hb_in
              _ = 120 * (CK * N ^ (d + 2)) := by
                  rw [show d + 2 = (d + 1) + 1 from rfl, Nat.pow_succ]
                  exact (fun n c p : Nat => show (3 * n) * (40 * (c * p)) = 120 * (c * (p * n)) by ring)
                    N CK (N ^ (d + 1))
          omega
        have hmul7 := Nat.mul_le_mul (show d + 1 ≤ CK by dsimp only [CK]; omega) hd_cap
        rw [mul_const_sq_mul 150 CK (N ^ (d + 2))] at hmul7
        have hmul7Z : CK ^ 2 * N ^ (d + 2) ≤ Z := Nat.mul_le_mul_left (CK ^ 2) hNK_d2
        have hmul7' : (d + 1) * (2 * fieldsCost P3 + 2 * (d + 1) * (N + 2) +
            (N + 2) * (8 * N + 6 * (c_bound * N ^ (d + 1)) + 24) + 1) ≤ 150 * Z :=
          Nat.le_trans hmul7 (Nat.mul_le_mul_left 150 hmul7Z)
        omega
      have ht8' : t8 ≤ 40 * Z := by
        simp only [fieldsCost_append, fieldsCost, w_lim, List.length_replicate] at ht8
        have hcb : c_bound * N ^ (d + 1) ≤ Z :=
          Nat.mul_le_mul (by calc c_bound ≤ CK := by dsimp only [CK]; omega
            _ ≤ CK ^ 2 := hCK_sq) hNK_d1
        have hfp : fieldsCost P3 ≤ 9 * Z := by
          calc fieldsCost P3 ≤ 9 * (1 * N) := by simpa using hfp3
            _ ≤ 9 * Z := Nat.mul_le_mul_left 9 (Nat.mul_le_mul h1_CK2 hNK1)
        omega
      have htot : t1 + (t2 + (t3 + (t4 + (t5 + (t6 + (t7 + t8)))))) ≤
          initTimeoutCost c_bound (d + 1) * N ^ K_i := by
        have hpow_ge : Z ≤ 2 ^ (d + 1) * Z := Nat.le_mul_of_pos_left Z h1_pow2
        have hsum_Z : t1 + (t2 + (t3 + (t4 + (t5 + (t6 + (t7 + t8)))))) ≤ 2000 * (2 ^ (d + 1) * Z) := by
          omega
        calc t1 + (t2 + (t3 + (t4 + (t5 + (t6 + (t7 + t8))))))
            ≤ 2000 * (2 ^ (d + 1) * Z) := hsum_Z
          _ = initTimeoutCost c_bound (d + 1) * N ^ K_i := by
              dsimp only [initTimeoutCost, Z, CK]; simp only [Nat.mul_assoc]
      exact ⟨_, M8, htot, by simpa only [P3, w_lim, List.cons_append, List.nil_append] using he_all⟩

attribute [irreducible] initTimeoutFields

/-- 2-state streaming transducer copying the leading unary `true` run of `xs` up to the
first `false` delimiter (state `0` = reading unary header, state `1` = delimiter seen). -/
def headerStep (s : Fin 2) (b : Bool) : Fin 2 × Word :=
  if s.val = 0 then
    if b then (0, [true]) else (1, [])
  else
    (1, [])

private theorem foldl_headerStep_state1 (xs acc : Word) :
    xs.foldl (streamFoldStep headerStep) (1, acc) = (1, acc) := by
  induction xs with
  | nil => rfl
  | cons b xs ih => simpa [streamFoldStep, headerStep] using ih

private theorem foldl_headerStep_spec (xs : Word) :
    ∀ acc : Word,
      match parseUnary xs with
      | none => (xs.foldl (streamFoldStep headerStep) (0, acc)).1 = 0
      | some (n, body) =>
          xs = List.replicate n true ++ false :: body ∧
          xs.foldl (streamFoldStep headerStep) (0, acc) = (1, acc ++ List.replicate n true) := by
  induction xs with
  | nil => intro acc; simp [parseUnary]
  | cons b xs ih =>
      intro acc
      cases b with
      | false =>
          dsimp only [parseUnary, List.replicate_zero, List.nil_append,
            List.foldl_cons, streamFoldStep, headerStep]
          simp only [Fin.val_zero, ↓reduceIte, Bool.false_eq_true, List.append_nil]
          exact ⟨trivial, foldl_headerStep_state1 xs acc⟩
      | true =>
          have hstep : (true :: xs).foldl (streamFoldStep headerStep) (0, acc) =
              xs.foldl (streamFoldStep headerStep) (0, acc ++ [true]) := rfl
          rw [hstep]
          have h_ih := ih (acc ++ [true])
          rcases hp : parseUnary xs with _ | ⟨n, body⟩
          · simp [parseUnary, hp] at h_ih ⊢; exact h_ih
          · simp only [hp] at h_ih
            simp only [parseUnary, hp, Option.map_some, List.replicate_succ, List.cons_append]
            exact ⟨congrArg (List.cons true) h_ih.1,
              by simpa [List.replicate_succ, List.append_assoc] using h_ih.2⟩

/-- Pushes an empty field after `xs` and streams `headerStep` over `xs`: exits `0` if
`xs` contains no `false` delimiter (malformed), or exits `1` with `1^n` materialized as the
second field when `parseUnary xs = some (n, body)`. -/
def headerBlock : Block 2 :=
  (pushFieldIrred 1).seq (streamTransduceWord headerStep 0)

/-- `headerBlock` has strictly positive length. -/
theorem headerBlock_len_pos : 0 < headerBlock.len := by len_pos

/-- Execution specification and quadratic step bound (`40 * (xs.length + 1) ^ 2`) for
`headerBlock`. -/
theorem headerBlock_exec {p : Program} {base : Nat} {exits : Fin 2 → Nat}
    (h : Installed headerBlock p base exits) (xs : Word) (M : Nat) :
    match parseUnary xs with
    | none =>
        decodeFormula xs = none ∧
        ∃ tf M', tf ≤ 40 * (xs.length + 1) ^ 2 ∧
          Executes (step p) (base, [], none, encodeFields [xs] ++ blanks M)
            tf (exits 0, [], none, encodeFields [xs, (xs.foldl (streamFoldStep headerStep) (0, [])).2] ++ blanks M')
    | some (n, body) =>
        xs = List.replicate n true ++ false :: body ∧
        ∃ tf M', tf ≤ 40 * (xs.length + 1) ^ 2 ∧
          Executes (step p) (base, [], none, encodeFields [xs] ++ blanks M)
            tf (exits 1, [], none, encodeFields [xs, List.replicate n true] ++ blanks M') := by
  unfold headerBlock at h
  have i1 := sl h
  have i2 := h.seq_right
  obtain ⟨t1, M1, ht1, e1⟩ := pushFieldIrred_exec [xs] rfl i1 [] M
  rw [exits1_app, entry_of_pos (by len_pos)] at e1
  have hmB : ∀ (s : Fin 2) (b : Bool), (headerStep s b).2.length ≤ 1 := by
    intro s b; unfold headerStep; split <;> try cases b <;> simp
  obtain ⟨t2, M2, ht2, e2⟩ := streamTransduceWord_exec (by decide) headerStep [] hmB i2 xs [] [] M1
  have hspec := foldl_headerStep_spec xs []
  simp only [List.nil_append] at hspec
  have ht_tot : t1 + t2 ≤ 40 * (xs.length + 1) ^ 2 := by
    simp only [fieldsCost, List.length_nil] at ht1 ht2
    set N := xs.length + 1
    have hN1 : 1 ≤ N := by dsimp only [N]; omega
    have h2 : t2 ≤ N * (30 * N) :=
      Nat.le_trans ht2 (Nat.mul_le_mul_left N (by dsimp only [N]; omega))
    rw [mul_const_sq 30 N] at h2
    have hN_N2 : N ≤ N ^ 2 := le_pow_of_pos hN1 (by decide)
    have h1_N2 : 1 ≤ N ^ 2 := olp hN1
    have : t1 ≤ 4 * N + 4 := by dsimp only [N]; omega
    omega
  rcases hp : parseUnary xs with _ | ⟨n, body⟩
  · simp only [hp] at hspec ⊢
    refine ⟨by simp [decodeFormula, hp], t1 + t2, M2, ht_tot, ?_⟩
    have hex0 : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
    rw [hex0, hspec] at e2
    simpa only [List.cons_append, List.nil_append] using execComp e1 e2
  · simp only [hp] at hspec ⊢
    refine ⟨hspec.1, t1 + t2, M2, ht_tot, ?_⟩
    have hex0 : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
    rw [hex0, hspec.2] at e2
    simpa only [List.cons_append, List.nil_append] using execComp e1 e2

attribute [irreducible] headerBlock


/-- Full search block for non-empty input words: extracts the arity `1^n` via
`headerBlock`, initializes the all-ones assignment `bf = 1^n`, tests `bf` immediately via
`verifyFormulaBlock 1` (rejecting malformed inputs or accepting if all-ones satisfies `f`),
then runs `initTimeoutFields optBound` followed by `stageLoopBlock optBound.isSome`. -/
def nonEmptySearchBlock (optBound : Option (Nat × Nat)) : Block 0 :=
  headerBlock.seq2
    (Block.haltBool false)
    ((copyLastFieldIrred 1).seq
      (seq3 (verifyFormulaBlock 1)
        (Block.haltBool false)
        ((initTimeoutFields optBound).seq (stageLoopBlock optBound.isSome))
        (Block.haltBool true)))

/-- Top-level `Block 0` search machine parameterized by `optBound`: immediately rejects
the empty input `[]`, and otherwise shifts left onto the leading blank delimiter and enters
`nonEmptySearchBlock optBound`. -/
def searchBlock (optBound : Option (Nat × Nat)) : Block 0 :=
  (Block.branch3 (0, 3) (1, 1) (1, 1)).seq2
    (Block.haltBool false)
    (nonEmptySearchBlock optBound)

/-- `nonEmptySearchBlock optBound` has strictly positive length. -/
theorem nonEmptySearchBlock_len_pos (optBound : Option (Nat × Nat)) :
    0 < (nonEmptySearchBlock optBound).len := by len_pos

private theorem nonEmptyFront_exec {p : Program} (optBound : Option (Nat × Nat))
    {base : Nat} {exits : Fin 0 → Nat}
    (h : Installed (nonEmptySearchBlock optBound) p base exits) (xs : Word) :
    let N := xs.length + 1
    (decodeFormula xs = none ∧
      ∃ tf fin, tf ≤ 2 * 10 ^ 6 * N ^ 3 ∧
        Executes (step p) (base, [], none, encodeFields [xs] ++ blanks 0) tf fin ∧
        haltOutput p fin = some false) ∨
    (∃ (n : Nat) (f : Formula n), xs = encodeFormula f ∧
      ((FiniteSearch.Satisfiable f ∧
          ∃ tf fin, tf ≤ 2 * 10 ^ 6 * N ^ 3 ∧
            Executes (step p) (base, [], none, encodeFields [xs] ++ blanks 0) tf fin ∧
            haltOutput p fin = some true) ∨
        ((∀ g : Assignment n,
            PNP.BinaryCounter.value (List.replicate n true) < PNP.BinaryCounter.value (List.ofFn g) →
              f.eval g = false) ∧
          ∃ b_mid tf M_mid, tf ≤ 2 * 10 ^ 6 * N ^ 3 ∧
            Installed ((initTimeoutFields optBound).seq (stageLoopBlock optBound.isSome)) p b_mid exits ∧
            Executes (step p) (base, [], none, encodeFields [xs] ++ blanks 0)
              tf (b_mid, [], none,
                encodeFields [encodeFormula f, List.replicate n true, List.replicate n true] ++ blanks M_mid)))) := by
  dsimp only; set N := xs.length + 1
  have hN1 : 1 ≤ N := by dsimp only [N]; omega
  unfold nonEmptySearchBlock at h
  obtain ⟨iHdr, iHf0, iRest⟩ := h.seq2_parts (Or.inr (by len_pos)) (Or.inr (by len_pos))
  have iCp := iRest.seq_left (Or.inr (by len_pos))
  obtain ⟨iVf, iHf1, iMid, iHt⟩ := seq3_parts iRest.seq_right
    (Or.inr (by len_pos)) (Or.inr (by len_pos)) (Or.inr (by len_pos))
  have hhdr := headerBlock_exec iHdr xs 0
  rcases hp : parseUnary xs with _ | ⟨n, body⟩
  · simp only [hp] at hhdr; obtain ⟨hdec, t1, M1, ht1, e1⟩ := hhdr
    dsimp only [exits2_zero] at e1; rw [entry_of_pos (by len_pos)] at e1
    obtain ⟨eh, ho⟩ := Block.haltBool_exec false iHf0 _
    have h1_N3 : 1 ≤ N ^ 3 := olp hN1
    have hN2_3 : N ^ 2 ≤ N ^ 3 := Nat.pow_le_pow_right hN1 (by decide)
    change t1 ≤ 40 * N ^ 2 at ht1
    exact Or.inl ⟨hdec, t1 + 1, _, by omega, execComp e1 eh, ho⟩
  · simp only [hp] at hhdr; obtain ⟨hxs_eq, t1, M1, ht1, e1⟩ := hhdr
    change t1 ≤ 40 * N ^ 2 at ht1
    dsimp only [exits2_one] at e1; rw [entry_of_pos (by len_pos)] at e1
    obtain ⟨t2, M2, ht2, e2⟩ := copyLastFieldIrred_exec [xs] (List.replicate n true) rfl iCp [] M1
    rw [exits1_app, entry_of_pos (by len_pos)] at e2; simp only [List.singleton_append] at e2
    obtain ⟨t3, M3, ht3, e3⟩ := verifyFormulaBlock_exec [List.replicate n true] iVf body (List.replicate n true) [] M2
    simp only [List.length_replicate, ← hxs_eq, List.singleton_append] at e3 ht3
    have hn_xs : n < xs.length := by rw [hxs_eq]; simp
    have hN2_3 : N ^ 2 ≤ N ^ 3 := Nat.pow_le_pow_right hN1 (by decide)
    have h1_N3 : 1 ≤ N ^ 3 := olp hN1
    have ht2_le : t2 ≤ 100 * N ^ 2 := by
      simp only [fieldsCost, List.length_replicate] at ht2
      have hm : (n + 3) * (6 * n + 28) ≤ 90 * N ^ 2 := by
        simpa only [mul_lin_sq 3 30 N] using
          Nat.mul_le_mul (show n + 3 ≤ 3 * N by dsimp only [N]; omega) (show 6 * n + 28 ≤ 30 * N by dsimp only [N]; omega)
      have hN_N2 : N ≤ N ^ 2 := by simpa using Nat.pow_le_pow_right hN1 (by decide : 1 ≤ 2)
      have h1_N2 : 1 ≤ N ^ 2 := olp hN1
      have : 4 * (xs.length + 2 + 0) + 1 ≤ 8 * N + 1 := by dsimp only [N]; omega
      omega
    have ht3_le : t3 ≤ 10 ^ 6 * N ^ 3 := by
      have hS_le : xs.length + fieldsCost [List.replicate n true] + n + 10 ≤ 12 * N := by
        simp only [fieldsCost, List.length_replicate]; dsimp only [N]; omega
      have h3a := Nat.le_trans ht3 (Nat.mul_le_mul_left 500 (Nat.pow_le_pow_left hS_le 3))
      rw [Nat.mul_pow] at h3a; omega
    have he13 := execComp e1 (execComp e2 e3)
    rcases hdec : decodeFormula xs with _ | ⟨n', f⟩
    · simp only [hdec, optBoolExit, exits3_zero] at he13; rw [entry_of_pos (by len_pos)] at he13
      obtain ⟨eh, ho⟩ := Block.haltBool_exec false iHf1 _
      exact Or.inl ⟨rfl, (t1 + (t2 + t3)) + 1, _, by omega, execComp he13 eh, ho⟩
    · have hxs_enc : xs = encodeFormula f := decodeFormula_sound hdec
      have hp_enc : parseUnary xs = some (n', encodeBody f) := hxs_enc ▸ parseUnary_append n' (encodeBody f)
      rw [hp] at hp_enc; obtain rfl : n = n' := congrArg Prod.fst (Option.some.inj hp_enc)
      refine Or.inr ⟨n, f, hxs_enc, ?_⟩
      set a_ones : Assignment n := fun i => (PNP.BinaryCounter.value (List.replicate n true)).testBit i.val
      simp only [hdec] at he13
      cases hev : f.eval a_ones
      · simp only [a_ones] at hev; simp only [hev, optBoolExit, exits3_one] at he13
        rw [entry_of_pos (by len_pos)] at he13
        refine Or.inr ⟨fun g hg => ?_, _, t1 + (t2 + t3), M3, by omega, iMid, by simpa only [← hxs_enc] using he13⟩
        have hv_le := PNP.BinaryAssignmentEnumeration.value_le_all_ones (List.ofFn g)
        rw [List.length_ofFn] at hv_le; omega
      · simp only [a_ones] at hev; simp only [hev, optBoolExit, exits3_two] at he13
        rw [entry_of_pos (by len_pos)] at he13
        obtain ⟨eh, ho⟩ := Block.haltBool_exec true iHt _
        exact Or.inl ⟨⟨a_ones, hev⟩, (t1 + (t2 + t3)) + 1, _, by omega, execComp he13 eh, ho⟩

private theorem searchBlock_lift_exec (optBound : Option (Nat × Nat)) :
    let p := (searchBlock optBound).toProgram
    (∃ fin, Executes (step p) (initial []) 2 fin ∧ haltOutput p fin = some false) ∧
    (∀ (xs : Word), xs ≠ [] →
      ∃ b_ne, Installed (nonEmptySearchBlock optBound) p b_ne Fin.elim0 ∧
        ∀ {t_ne : Nat} {fin_ne : Config} {ans : Bool},
          Executes (step p) (b_ne, [], none, encodeFields [xs] ++ blanks 0) t_ne fin_ne →
          haltOutput p fin_ne = some ans →
          ∃ fin, Executes (step p) (initial xs) (1 + t_ne) fin ∧ haltOutput p fin = some ans) := by
  dsimp only; set p := (searchBlock optBound).toProgram
  obtain ⟨iBr, iHf, iNe⟩ := (Installed.toProgram (searchBlock optBound)).seq2_parts
    (Or.inr (by simp)) (Or.inr (nonEmptySearchBlock_len_pos optBound))
  refine ⟨?_, fun xs hxs => ?_⟩
  · have s1 := Block.branch3_exec iBr (t := ([], none, [])) (t' := ([], none, [])) rfl
    dsimp only [exits2_zero] at s1; rw [entry_of_pos (by len_pos)] at s1
    obtain ⟨s2, ho⟩ := Block.haltBool_exec false iHf ([], none, [])
    exact ⟨_, by simpa [initial] using execComp s1 s2, ho⟩
  · rcases xs with _ | ⟨b₀, tl⟩
    · exact (hxs rfl).elim
    · refine ⟨0 + (Block.branch3 ((0 : Fin 2), 3) (1, 1) (1, 1)).len + (Block.haltBool false).len, iNe, ?_⟩
      intro t_ne fin_ne ans hex_ne ho_ne
      set b_ne := 0 + (Block.branch3 ((0 : Fin 2), 3) (1, 1) (1, 1)).len + (Block.haltBool false).len
      have s1 : Executes (step p) (initial (b₀ :: tl)) 1 (b_ne, [], none, (b₀ :: tl).map some) := by
        have hs := Block.branch3_exec iBr (t := ([], some b₀, tl.map some))
          (t' := left ([], some b₀, tl.map some)) (by cases b₀ <;> simp [action])
        cases b₀ <;> (
          dsimp only [exits2_one, left, List.head?_nil, Option.getD_none, List.tail_nil] at hs
          rw [entry_of_pos (nonEmptySearchBlock_len_pos optBound)] at hs
          simpa [initial, b_ne] using hs)
      obtain ⟨fin', hex', hcfg⟩ := PNP.BinaryTapeCongruence.executes p hex_ne
        (by simpa [encodeFields, blanks] using PNP.BinaryTapeCongruence.padding b_ne [] ((b₀ :: tl).map some) none 0 1)
      exact ⟨fin', execComp s1 hex', (PNP.BinaryTapeCongruence.observation p hcfg).symm.trans ho_ne⟩

/-- Concrete physical `BinaryMachine.Program` for unbounded verified universal SAT
witness search (`(searchBlock none).toProgram`). -/
def universalWitnessSearchProgram : Program := (searchBlock none).toProgram
/-- Numerical machine code `Encodable.encode universalWitnessSearchProgram` in the
standard `BinaryMachine` enumeration. -/
def universalSearchCode : Nat := Encodable.encode universalWitnessSearchProgram
/-- Concrete physical `BinaryMachine.Program` for verified SAT witness search with
polynomial stage cutoff `c_bound * (|xs| + 1) ^ k_bound`. -/
def timeoutSearchProgram (c_bound k_bound : Nat) : Program := (searchBlock (some (c_bound, k_bound))).toProgram
/-- Numerical machine code `Encodable.encode (timeoutSearchProgram c_bound k_bound)`. -/
def timeoutSearchCode (c_bound k_bound : Nat) : Nat := Encodable.encode (timeoutSearchProgram c_bound k_bound)
attribute [irreducible] universalSearchCode timeoutSearchCode

private theorem evalCode_universalSearch_eq (xs : Word) (B : Nat) :
    BinaryMachine.evalCode universalSearchCode xs B = BinaryMachine.evaluate universalWitnessSearchProgram xs B := by
  unfold universalSearchCode; exact evalCode_encode_eq_evaluate universalWitnessSearchProgram xs B

private theorem evalCode_timeoutSearch_eq (c_bound k_bound : Nat) (xs : Word) (B : Nat) :
    BinaryMachine.evalCode (timeoutSearchCode c_bound k_bound) xs B =
      BinaryMachine.evaluate (timeoutSearchProgram c_bound k_bound) xs B := by
  unfold timeoutSearchCode; exact evalCode_encode_eq_evaluate (timeoutSearchProgram c_bound k_bound) xs B

/-- Unconditional total execution correctness of `universalWitnessSearchProgram`: on
every word `xs`, the machine halts and outputs `some (satWord xs)`. -/
theorem universalSearch_total_exec (xs : Word) :
    ∃ tf fin,
      Executes (step universalWitnessSearchProgram) (initial xs) tf fin ∧
      haltOutput universalWitnessSearchProgram fin = some (satWord xs) := by
  have hlift := searchBlock_lift_exec none
  by_cases hxs : xs = []
  · subst hxs; obtain ⟨fin, hex, ho⟩ := hlift.1
    exact ⟨2, fin, hex, ho⟩
  · obtain ⟨b_ne, iNe, htr⟩ := hlift.2 xs hxs
    rcases nonEmptyFront_exec none iNe xs with
      ⟨hdec, tf, fin_ne, _, hex_ne, ho_ne⟩ |
      ⟨n, f, hxs_enc, ⟨hsat, tf, fin_ne, _, hex_ne, ho_ne⟩ | ⟨hinv, b_mid, t_fr, M_mid, _, iMid, e_fr⟩⟩
    · obtain ⟨fin, hex, ho⟩ := htr hex_ne ho_ne
      rw [satWord_malformed hdec]; exact ⟨1 + tf, fin, hex, ho⟩
    · obtain ⟨fin, hex, ho⟩ := htr hex_ne ho_ne
      have hsw : satWord xs = true := by
        rw [hxs_enc, satWord_encodeFormula]; exact (FiniteSearch.sat_iff_satisfiable f).mpr hsat
      rw [hsw]; exact ⟨1 + tf, fin, hex, ho⟩
    · have hn_le : n ≤ xs.length := by rw [hxs_enc]; simp [encodeFormula, unary]
      obtain ⟨t_in, M_in, _, e_in⟩ :=
        initTimeoutFields_none_exec (encodeFormula f) (List.replicate n true) (List.replicate n true)
          (by simpa [← hxs_enc] using hn_le) (by simpa [← hxs_enc] using hn_le)
          (iMid.seq_left (Or.inr (stageLoopBlock_len_pos false))) M_mid
      rw [exits1_app, entry_of_pos (stageLoopBlock_len_pos _)] at e_in
      obtain ⟨t_lp, fin_ne, e_lp, ho_ne⟩ :=
        stageLoopBlock_unbounded_total f iMid.seq_right
          (PNP.BinaryCounter.value (List.replicate n true)) 0 (List.replicate n true) M_in rfl (by simp) hinv
      simp only [List.replicate_zero] at e_lp
      obtain ⟨fin, hex, ho⟩ := htr (execComp e_fr (execComp e_in e_lp)) ho_ne
      rw [hxs_enc, satWord_encodeFormula]
      exact ⟨1 + (t_fr + (t_in + t_lp)), fin, by rwa [← hxs_enc], ho⟩

/-- Unconditional total correctness of `universalSearchCode`: for every word `xs`,
there exists a finite step budget `t` with `evalCode universalSearchCode xs t = some (satWord xs)`. -/
theorem universalSearch_total_correct (xs : Word) :
    ∃ t : Nat, BinaryMachine.evalCode universalSearchCode xs t = some (satWord xs) := by
  obtain ⟨t, fin, hex, ho⟩ := universalSearch_total_exec xs
  exact ⟨t, (evalCode_universalSearch_eq xs t).trans (evaluate_of_executes_halt le_rfl hex ho)⟩

/-- Soundness at any fuel: whenever `evalCode universalSearchCode xs fuel = some b`,
`b` must equal `satWord xs`. -/
theorem universalSearch_sound {xs : Word} {fuel : Nat} {b : Bool}
    (h : BinaryMachine.evalCode universalSearchCode xs fuel = some b) :
    b = satWord xs := by
  obtain ⟨t_tot, htot⟩ := universalSearch_total_correct xs
  exact Option.some.inj ((evalCode_mono (Nat.le_max_left fuel t_tot) h).symm.trans
    (evalCode_mono (Nat.le_max_right fuel t_tot) htot))

/-- `universalSearchCode` never accepts any word with `satWord xs = false` at any
fuel bound. -/
theorem universalSearch_no_false_accept {xs : Word} (hunsat : satWord xs = false) (fuel : Nat) :
    BinaryMachine.evalCode universalSearchCode xs fuel ≠ some true := fun hacc => by
  have hb := universalSearch_sound hacc; simp [hunsat] at hb

/-- `universalSearchCode` never accepts the encoding of an unsatisfiable formula `f`
at any fuel bound. -/
theorem universalSearch_no_accept_unsat_formula {n : Nat} (f : Formula n)
    (hunsat : ¬ FiniteSearch.Satisfiable f) (fuel : Nat) :
    BinaryMachine.evalCode universalSearchCode (encodeFormula f) fuel ≠ some true := by
  apply universalSearch_no_false_accept; rw [satWord_encodeFormula]
  cases hs : FiniteSearch.sat f
  · rfl
  · exact (hunsat ((FiniteSearch.sat_iff_satisfiable f).mp hs)).elim

/-- Quantitative positive-instance acceptance bound: if any `(e, t₀)` satisfies
`trialOk f e t₀ = true`, then `universalSearchCode` accepts `encodeFormula f` within
`10 ^ 45 * (|encodeFormula f| + max e t₀ + 10) ^ 14` steps. -/
theorem universalSearch_accepts_of_trialOk {n : Nat} (f : Formula n) {e t₀ : Nat}
    (hok : trialOk f e t₀ = true) :
    let xs := encodeFormula f
    let Q := xs.length + max e t₀ + 10
    BinaryMachine.evalCode universalSearchCode xs (10 ^ 45 * Q ^ 14) = some true := by
  dsimp only; set xs := encodeFormula f; set s_star := max e t₀; set Q := xs.length + s_star + 10
  have hQ10 : 10 ≤ Q := by dsimp only [Q]; omega
  have hQ1 : 1 ≤ Q := by omega
  have hN_Q : xs.length + 1 ≤ Q := by dsimp only [Q]; omega
  have h1_Q14 : 1 ≤ Q ^ 14 := olp hQ1
  have hN3_Q14 : (xs.length + 1) ^ 3 ≤ Q ^ 14 :=
    Nat.le_trans (Nat.pow_le_pow_left hN_Q 3) (Nat.pow_le_pow_right hQ1 (by decide))
  obtain ⟨b_ne, iNe, htr⟩ := (searchBlock_lift_exec none).2 xs (by simp [xs, encodeFormula, unary])
  rcases nonEmptyFront_exec none iNe xs with
    ⟨hdec, _, _, _, _, _⟩ |
    ⟨n', f', hxs_enc, ⟨_, tf, fin_ne, htf, hex_ne, ho_ne⟩ | ⟨hinv, b_mid, t_fr, M_mid, ht_fr, iMid, e_fr⟩⟩
  · simp [xs, decodeFormula_encodeFormula] at hdec
  · obtain ⟨fin, hex, ho⟩ := htr hex_ne ho_ne
    rw [evalCode_universalSearch_eq]
    exact evaluate_of_executes_halt (by omega) hex ho
  · cases encodeFormula_injective hxs_enc
    have hn_le : n ≤ xs.length := by simp [xs, encodeFormula, unary]
    obtain ⟨t_in, M_in, ht_in, e_in⟩ :=
      initTimeoutFields_none_exec xs (List.replicate n true) (List.replicate n true)
        (by simpa) (by simpa) (iMid.seq_left (Or.inr (stageLoopBlock_len_pos false))) M_mid
    rw [exits1_app, entry_of_pos (stageLoopBlock_len_pos _)] at e_in
    obtain ⟨t_lp, fin_ne, ht_lp, e_lp, ho_ne⟩ :=
      stageLoopBlock_unbounded_target f iMid.seq_right s_star
        (Nat.le_max_left e t₀) (Nat.le_max_right e t₀) hok
        s_star 0 (List.replicate n true) M_in (by omega) (by simp) hinv
    simp only [List.replicate_zero] at e_lp
    obtain ⟨fin, hex, ho⟩ := htr (execComp e_fr (execComp e_in e_lp)) ho_ne
    have htot_Q : 1 + (t_fr + (t_in + t_lp)) ≤ 10 ^ 45 * Q ^ 14 := by
      have hQ1_14 : Q ≤ Q ^ 14 := by simpa using Nat.pow_le_pow_right hQ1 (by decide : 1 ≤ 14)
      have hp4 : (4 * Q) ^ 13 = 67108864 * Q ^ 13 := by rw [Nat.mul_pow]
      change t_lp ≤ (s_star + 1) * (2 * 10 ^ 35 * (4 * Q) ^ 13) + 2 at ht_lp
      rw [hp4] at ht_lp
      have hm := Nat.mul_le_mul (show s_star + 1 ≤ Q by dsimp only [Q]; omega)
        (show 2 * 10 ^ 35 * (67108864 * Q ^ 13) ≤ 14 * 10 ^ 42 * Q ^ 13 by omega)
      rw [show Q * (14 * 10 ^ 42 * Q ^ 13) = 14 * 10 ^ 42 * Q ^ 14 from mul_const_pow_succ (14 * 10 ^ 42) Q 13] at hm
      have hin_Q : t_in ≤ 40 * Q := by dsimp only [Q]; omega
      change t_fr ≤ 2 * 10 ^ 6 * (xs.length + 1) ^ 3 at ht_fr
      omega
    rw [evalCode_universalSearch_eq]
    exact evaluate_of_executes_halt htot_Q hex ho

/-- Specialization of `universalSearch_accepts_of_trialOk` to a self-reduction
witness `FiniteSearch.verifiedAt (simStream e) f t₀ = true`. -/
theorem universalSearch_accepts_of_verified_simStream {n : Nat} (f : Formula n) {e t₀ : Nat}
    (hv : FiniteSearch.verifiedAt (simStream e) f t₀ = true) :
    let xs := encodeFormula f
    BinaryMachine.evalCode universalSearchCode xs
      (10 ^ 45 * (xs.length + max e t₀ + 10) ^ 14) = some true :=
  universalSearch_accepts_of_trialOk f (by simp [trialOk, hv])

/-- Specialization of `universalSearch_accepts_of_trialOk` to a bit-supplier program
`e` that outputs a satisfying assignment `a` bit-by-bit within `t₀` steps per coordinate. -/
theorem universalSearch_accepts_of_bitSupplier {n : Nat} (f : Formula n) {e t₀ : Nat}
    {a : Assignment n} (ha : f.eval a = true)
    (hbits : ∀ i : Fin n, BinaryMachine.evalCode e (unary i.val ++ encodeFormula f) t₀ = some (a i)) :
    let xs := encodeFormula f
    BinaryMachine.evalCode universalSearchCode xs
      (10 ^ 45 * (xs.length + max e t₀ + 10) ^ 14) = some true := by
  apply universalSearch_accepts_of_trialOk f
  have hbs_eq : (fun i : Fin n => bsNextBit e t₀ (encodeFormula f) i.val) = a := by funext i; simp [bsNextBit, hbits i]
  simp [trialOk, hbs_eq, ha]

/-- Direct `Turing.TM0` transition-level corollary of `universalSearch_accepts_of_trialOk`
exhibiting an actual halting `TM0` trace ending with `some true` under the head. -/
theorem universalSearch_tm0_accepts_of_trialOk {n : Nat} (f : Formula n) {e t₀ : Nat}
    (hok : trialOk f e t₀ = true) :
    let xs := encodeFormula f
    let B := 10 ^ 45 * (xs.length + max e t₀ + 10) ^ 14
    ∃ t ≤ B, ∃ final,
      Executes (Turing.TM0.step (machine universalWitnessSearchProgram))
        (Turing.TM0.init (xs.map some)) t final ∧
      Turing.TM0.step (machine universalWitnessSearchProgram) final = none ∧
      final.Tape.head = some true := by
  have hev := universalSearch_accepts_of_trialOk f hok; dsimp only at hev
  rw [evalCode_universalSearch_eq] at hev
  exact evaluate_actual_transitions universalWitnessSearchProgram (encodeFormula f) _ hev

/-- Leading constant `10 ^ 45 * (e + c + 12) ^ 14` for the positive-instance
polynomial runtime bound of `universalSearchCode` induced by a `satCert` witness `(e, c, k)`. -/
def universalPosConst (e c : Nat) : Nat := 10 ^ 45 * (e + c + 12) ^ 14
/-- Polynomial degree `14 * max k 1` for the positive-instance runtime bound of
`universalSearchCode` induced by a `satCert` witness of degree `k`. -/
def universalPosDeg (k : Nat) : Nat := 14 * max k 1

/-- External positive-instance polynomial runtime theorem: given a standard `Nat`
`satCert` witness `(e, c, k)`, `universalSearchCode` accepts every satisfiable word `xs` within
`universalPosConst e c * (xs.length + 1) ^ universalPosDeg k` steps (bounds positive instances
only; does not bound rejection time on unsatisfiable inputs). -/
theorem universalSearch_poly_positive_of_satCert {e c k : Nat}
    (hcert : satCert.Evalb (M := Nat) ![PNP.CodedClockedFamily.index e c k]) :
    ∀ xs : Word, satWord xs = true →
      BinaryMachine.evalCode universalSearchCode xs
        (universalPosConst e c * (xs.length + 1) ^ universalPosDeg k) = some true := by
  intro xs hsat_w; unfold satWord at hsat_w
  rcases hdec : decodeFormula xs with _ | ⟨n, f⟩
  · simp [hdec] at hsat_w
  · simp only [hdec] at hsat_w
    obtain rfl : xs = encodeFormula f := decodeFormula_sound hdec
    set xs := encodeFormula f; set N := xs.length + 1; set K₀ := max k 1; set t₀ := c * N ^ k
    have hacc := universalSearch_accepts_of_verified_simStream f
      (simStream_verified_of_satCert f hcert (Nat.le_refl t₀) hsat_w)
    dsimp only at hacc; refine evalCode_mono ?_ hacc
    have hN1 : 1 ≤ N := by dsimp only [N]; omega
    have h1_NK0 : 1 ≤ N ^ K₀ := Nat.one_le_pow K₀ N hN1
    have hN1_K0 : N ≤ N ^ K₀ := by simpa using Nat.pow_le_pow_right hN1 (Nat.le_max_right k 1)
    have ht0_le : t₀ ≤ c * N ^ K₀ := Nat.mul_le_mul_left c (Nat.pow_le_pow_right hN1 (Nat.le_max_left k 1))
    have he_le : e ≤ e * N ^ K₀ := Nat.le_mul_of_pos_right e h1_NK0
    have hx_le : xs.length + 10 ≤ 12 * N ^ K₀ :=
      Nat.le_trans (show xs.length + 10 ≤ 12 * N by dsimp only [N]; omega) (Nat.mul_le_mul_left 12 hN1_K0)
    have hring : e * N ^ K₀ + c * N ^ K₀ + 12 * N ^ K₀ = (e + c + 12) * N ^ K₀ := by simp only [Nat.add_mul]
    have hQ_le : xs.length + max e t₀ + 10 ≤ (e + c + 12) * N ^ K₀ := by omega
    calc 10 ^ 45 * (xs.length + max e t₀ + 10) ^ 14
        ≤ 10 ^ 45 * ((e + c + 12) * N ^ K₀) ^ 14 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hQ_le 14)
      _ = 10 ^ 45 * ((e + c + 12) ^ 14 * (N ^ K₀) ^ 14) := by rw [Nat.mul_pow]
      _ = universalPosConst e c * N ^ universalPosDeg k := by
          rw [← Nat.pow_mul, Nat.mul_comm K₀ 14]; dsimp only [universalPosConst, universalPosDeg, K₀]; rw [← Nat.mul_assoc]

/-- Leading polynomial constant for `timeoutSearchCode c_bound k_bound`. -/
def timeoutPolyConst (c_bound k_bound : Nat) : Nat :=
  initTimeoutCost c_bound k_bound + 10 ^ 45 * (c_bound + 12) ^ 14

/-- Polynomial degree `14 * max k_bound 1 + 2 * k_bound + 4` for
`timeoutSearchCode c_bound k_bound`. -/
def timeoutPolyDeg (k_bound : Nat) : Nat :=
  14 * max k_bound 1 + 2 * k_bound + 4

/-- Master execution theorem for `timeoutSearchCode c_bound k_bound`: on every word
`xs`, halts within `timeoutPolyConst c_bound k_bound * (|xs| + 1) ^ timeoutPolyDeg k_bound`
steps with a Boolean `b` that is sound (`b = true → satWord xs = true`) and complete whenever
some `(e, t)` below the cutoff `c_bound * (|xs| + 1) ^ k_bound` satisfies `trialOk f e t = true`. -/
theorem timeoutSearch_master_spec (c_bound k_bound : Nat) (xs : Word) :
    let N := xs.length + 1
    let S_lim := c_bound * N ^ k_bound
    let B := timeoutPolyConst c_bound k_bound * N ^ timeoutPolyDeg k_bound
    ∃ b : Bool,
      BinaryMachine.evalCode (timeoutSearchCode c_bound k_bound) xs B = some b ∧
      (b = true → satWord xs = true) ∧
      (∀ {n : Nat} (f : Formula n), xs = encodeFormula f →
        (∃ e < S_lim, ∃ t < S_lim, trialOk f e t = true) → b = true) := by
  dsimp only
  set N := xs.length + 1; set S_lim := c_bound * N ^ k_bound; set K₀ := max k_bound 1
  set D := timeoutPolyDeg k_bound; set B := timeoutPolyConst c_bound k_bound * N ^ D
  have hN1 : 1 ≤ N := by dsimp only [N]; omega
  have h1_ND : 1 ≤ N ^ D := olp hN1
  have hN3_ND : N ^ 3 ≤ N ^ D := Nat.pow_le_pow_right hN1 (by dsimp only [D, timeoutPolyDeg]; omega)
  have hNi_ND : N ^ (2 * k_bound + 4) ≤ N ^ D := Nat.pow_le_pow_right hN1 (by dsimp only [D, timeoutPolyDeg]; omega)
  have hN14K_ND : N ^ (14 * K₀) ≤ N ^ D := Nat.pow_le_pow_right hN1 (by dsimp only [D, timeoutPolyDeg, K₀]; omega)
  have h1_C : 10 ^ 45 ≤ timeoutPolyConst c_bound k_bound := by
    have hpow : 1 ≤ (c_bound + 12) ^ 14 := Nat.one_le_pow 14 (c_bound + 12) (by omega)
    have hmul : 10 ^ 45 ≤ 10 ^ 45 * (c_bound + 12) ^ 14 := Nat.le_mul_of_pos_right _ hpow
    dsimp only [timeoutPolyConst]; omega
  have hB_ge_N3 : 2 * 10 ^ 6 * N ^ 3 + 2 ≤ B := by
    have h1 : 10 ^ 45 * N ^ 3 ≤ B := Nat.mul_le_mul h1_C hN3_ND
    have h2 : 1 ≤ N ^ 3 := olp hN1
    omega
  have hlift := searchBlock_lift_exec (some (c_bound, k_bound))
  by_cases hxs : xs = []
  · subst hxs; obtain ⟨fin, hex, ho⟩ := hlift.1
    refine ⟨false, (evalCode_timeoutSearch_eq c_bound k_bound [] B).trans
      (evaluate_of_executes_halt (by omega) hex ho), fun hb => Bool.noConfusion hb,
      fun f hnil => by simp [encodeFormula, unary] at hnil⟩
  · obtain ⟨b_ne, iNe, htr⟩ := hlift.2 xs hxs
    rcases nonEmptyFront_exec (some (c_bound, k_bound)) iNe xs with
      ⟨hdec, tf, fin_ne, htf, hex_ne, ho_ne⟩ |
      ⟨n, f, hxs_enc, ⟨hsat, tf, fin_ne, htf, hex_ne, ho_ne⟩ | ⟨hinv, b_mid, t_fr, M_mid, ht_fr, iMid, e_fr⟩⟩
    · obtain ⟨fin, hex, ho⟩ := htr hex_ne ho_ne; change tf ≤ 2 * 10 ^ 6 * N ^ 3 at htf
      refine ⟨false, (evalCode_timeoutSearch_eq c_bound k_bound xs B).trans
        (evaluate_of_executes_halt (by omega) hex ho), fun hb => Bool.noConfusion hb,
        fun f' henc => by rw [henc, decodeFormula_encodeFormula] at hdec; cases hdec⟩
    · obtain ⟨fin, hex, ho⟩ := htr hex_ne ho_ne; change tf ≤ 2 * 10 ^ 6 * N ^ 3 at htf
      refine ⟨true, (evalCode_timeoutSearch_eq c_bound k_bound xs B).trans
        (evaluate_of_executes_halt (by omega) hex ho),
        fun _ => by rw [hxs_enc, satWord_encodeFormula]; exact (FiniteSearch.sat_iff_satisfiable f).mpr hsat,
        fun _ _ _ => rfl⟩
    · change t_fr ≤ 2 * 10 ^ 6 * N ^ 3 at ht_fr
      have hn_le : n ≤ xs.length := by rw [hxs_enc]; simp [encodeFormula, unary]
      obtain ⟨t_in, M_in, ht_in, e_in⟩ :=
        initTimeoutFields_some_exec c_bound k_bound (encodeFormula f)
          (List.replicate n true) (List.replicate n true)
          (by simpa [← hxs_enc] using hn_le) (by simpa [← hxs_enc] using hn_le)
          (iMid.seq_left (Or.inr (stageLoopBlock_len_pos true))) M_mid
      have hlen_enc : (encodeFormula f).length + 1 = N := by rw [← hxs_enc]
      rw [hlen_enc] at ht_in e_in; rw [exits1_app, entry_of_pos (stageLoopBlock_len_pos _)] at e_in
      obtain ⟨t_lp, fin_ne, b, ht_lp, e_lp, ho_ne, hb_sat, hb_dom⟩ :=
        stageLoopBlock_timeout_exec f iMid.seq_right S_lim S_lim 0 (List.replicate n true) M_in
          (by omega) (by simp) hinv
      simp only [List.replicate_zero, List.nil_append] at e_lp
      simp only [← hxs_enc] at ht_lp
      obtain ⟨fin, hex, ho⟩ := htr (execComp e_fr (execComp e_in e_lp)) ho_ne
      have htot_le : 1 + (t_fr + (t_in + t_lp)) ≤ B := by
        set Q_lim := xs.length + S_lim + 10
        have hN_K0 : N ≤ N ^ K₀ := by simpa using Nat.pow_le_pow_right hN1 (Nat.le_max_right k_bound 1)
        have hS_le : S_lim ≤ c_bound * N ^ K₀ :=
          Nat.mul_le_mul_left c_bound (Nat.pow_le_pow_right hN1 (Nat.le_max_left k_bound 1))
        have hx_le : xs.length + 10 ≤ 12 * N ^ K₀ :=
          Nat.le_trans (show xs.length + 10 ≤ 12 * N by dsimp only [N]; omega) (Nat.mul_le_mul_left 12 hN_K0)
        have hring : c_bound * N ^ K₀ + 12 * N ^ K₀ = (c_bound + 12) * N ^ K₀ := (Nat.add_mul c_bound 12 (N ^ K₀)).symm
        have hQ_le : Q_lim ≤ (c_bound + 12) * N ^ K₀ := by dsimp only [Q_lim]; omega
        have hQ14_le : Q_lim ^ 14 ≤ (c_bound + 12) ^ 14 * N ^ D :=
          Nat.le_trans (by simpa [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm K₀ 14] using Nat.pow_le_pow_left hQ_le 14)
            (Nat.mul_le_mul_left _ hN14K_ND)
        have hp4 : (4 * Q_lim) ^ 13 = 67108864 * Q_lim ^ 13 := by rw [Nat.mul_pow]
        rw [hp4] at ht_lp
        have hm := Nat.mul_le_mul (show S_lim + 1 ≤ Q_lim by dsimp only [Q_lim]; omega)
          (show 3 * 10 ^ 35 * (67108864 * Q_lim ^ 13) ≤ 21 * 10 ^ 42 * Q_lim ^ 13 by omega)
        rw [show Q_lim * (21 * 10 ^ 42 * Q_lim ^ 13) = 21 * 10 ^ 42 * Q_lim ^ 14 from mul_const_pow_succ (21 * 10 ^ 42) Q_lim 13] at hm
        have hlp_D : t_lp ≤ 21 * 10 ^ 42 * ((c_bound + 12) ^ 14 * N ^ D) + 2 :=
          Nat.le_trans (by omega) (Nat.add_le_add_right (Nat.mul_le_mul_left _ hQ14_le) 2)
        have h1_c14 : 1 ≤ (c_bound + 12) ^ 14 := Nat.one_le_pow 14 (c_bound + 12) (by omega)
        have hfr_D' : t_fr ≤ 2 * 10 ^ 6 * ((c_bound + 12) ^ 14 * N ^ D) :=
          Nat.le_trans ht_fr (Nat.mul_le_mul_left _ (Nat.le_trans (by simpa using hN3_ND)
            (by simpa using Nat.mul_le_mul_right (N ^ D) h1_c14)))
        have h1_CD : 1 ≤ (c_bound + 12) ^ 14 * N ^ D := Nat.mul_pos h1_c14 h1_ND
        have hin_D : t_in ≤ initTimeoutCost c_bound k_bound * N ^ D :=
          Nat.le_trans ht_in (Nat.mul_le_mul_left _ hNi_ND)
        have hsum1 : 1 + (t_fr + t_lp) ≤ 10 ^ 45 * ((c_bound + 12) ^ 14 * N ^ D) := by omega
        calc 1 + (t_fr + (t_in + t_lp)) = t_in + (1 + (t_fr + t_lp)) := by omega
          _ ≤ initTimeoutCost c_bound k_bound * N ^ D + 10 ^ 45 * ((c_bound + 12) ^ 14 * N ^ D) := Nat.add_le_add hin_D hsum1
          _ = B := by dsimp only [B, timeoutPolyConst]; rw [Nat.add_mul, Nat.mul_assoc]
      refine ⟨b, (evalCode_timeoutSearch_eq c_bound k_bound xs B).trans
        (evaluate_of_executes_halt htot_le hex ho),
        fun hb => by rw [hxs_enc, satWord_encodeFormula]; exact (FiniteSearch.sat_iff_satisfiable f).mpr (hb_sat hb),
        fun f' henc hdom => by
          cases encodeFormula_injective (hxs_enc.symm.trans henc)
          exact hb_dom (fun _ hs => (Nat.not_lt_zero _ hs).elim) hdom⟩

/-- Unconditional polynomial-time halting of `timeoutSearchCode c_bound k_bound` on
every word `xs`. -/
theorem timeoutSearch_halts_poly (c_bound k_bound : Nat) (xs : Word) :
    ∃ b : Bool,
      BinaryMachine.evalCode (timeoutSearchCode c_bound k_bound) xs
        (timeoutPolyConst c_bound k_bound * (xs.length + 1) ^ timeoutPolyDeg k_bound) = some b := by
  obtain ⟨b, hev, _, _⟩ := timeoutSearch_master_spec c_bound k_bound xs; exact ⟨b, hev⟩

/-- Soundness of `timeoutSearchCode c_bound k_bound`: accepting at any fuel implies
`satWord xs = true`. -/
theorem timeoutSearch_sound {c_bound k_bound : Nat} {xs : Word} {fuel : Nat}
    (h : BinaryMachine.evalCode (timeoutSearchCode c_bound k_bound) xs fuel = some true) :
    satWord xs = true := by
  obtain ⟨b, hev, hb_sat, _⟩ := timeoutSearch_master_spec c_bound k_bound xs
  let B := timeoutPolyConst c_bound k_bound * (xs.length + 1) ^ timeoutPolyDeg k_bound
  exact hb_sat (Option.some.inj ((evalCode_mono (Nat.le_max_right fuel B) hev).symm.trans
    (evalCode_mono (Nat.le_max_left fuel B) h)))

/-- Total correctness of `timeoutSearchCode c_bound k_bound` on both positive and
negative instances whenever `(c_bound, k_bound)` strictly dominates a valid `satCert` witness
`(e, c, k)` at every input length. -/
theorem timeoutSearch_total_correct_of_dominates {e c k c_bound k_bound : Nat}
    (hcert : satCert.Evalb (M := Nat) ![PNP.CodedClockedFamily.index e c k])
    (hdom : ∀ m : Nat, max e (c * (m + 1) ^ k) < c_bound * (m + 1) ^ k_bound) :
    ∀ xs : Word,
      BinaryMachine.evalCode (timeoutSearchCode c_bound k_bound) xs
        (timeoutPolyConst c_bound k_bound * (xs.length + 1) ^ timeoutPolyDeg k_bound) =
        some (satWord xs) := fun xs => by
  obtain ⟨b, hev, hb_sat, hb_dom⟩ := timeoutSearch_master_spec c_bound k_bound xs
  suffices b = satWord xs by rwa [← this]
  cases hsw : satWord xs
  · cases b
    · rfl
    · have := hb_sat rfl; simp [hsw] at this
  · unfold satWord at hsw
    rcases hdec : decodeFormula xs with _ | ⟨n, f⟩
    · simp [hdec] at hsw
    · simp only [hdec] at hsw
      have hxs_enc : xs = encodeFormula f := decodeFormula_sound hdec
      let t₀ := c * (xs.length + 1) ^ k
      have hv : FiniteSearch.verifiedAt (simStream e) f t₀ = true :=
        simStream_verified_of_satCert f hcert (by simp [t₀, hxs_enc]) hsw
      have hd := hdom xs.length
      exact hb_dom f hxs_enc ⟨e, Nat.lt_of_le_of_lt (Nat.le_max_left ..) hd,
        t₀, Nat.lt_of_le_of_lt (Nat.le_max_right ..) hd, by simp [trialOk, hv]⟩

/-- Packages `timeoutSearch_total_correct_of_dominates` as a `Nat` witness to
`satCert` at `CodedClockedFamily.index (timeoutSearchCode c_bound k_bound) ...`. -/
theorem timeoutSearch_satCert_of_dominates {e c k c_bound k_bound : Nat}
    (hcert : satCert.Evalb (M := Nat) ![PNP.CodedClockedFamily.index e c k])
    (hdom : ∀ m : Nat, max e (c * (m + 1) ^ k) < c_bound * (m + 1) ^ k_bound) :
    satCert.Evalb (M := Nat)
      ![PNP.CodedClockedFamily.index (timeoutSearchCode c_bound k_bound)
          (timeoutPolyConst c_bound k_bound) (timeoutPolyDeg k_bound)] :=
  (satCert_pack_nat_iff _ _ _).mpr (timeoutSearch_total_correct_of_dominates hcert hdom)

/-- Explicit dominating cutoff `(e + c + 1, k)`: any `satCert` witness `(e, c, k)`
yields a `satCert` witness for `timeoutSearchCode (e + c + 1) k`. -/
theorem timeoutSearch_justified_of_satCert {e c k : Nat}
    (hcert : satCert.Evalb (M := Nat) ![PNP.CodedClockedFamily.index e c k]) :
    satCert.Evalb (M := Nat)
      ![PNP.CodedClockedFamily.index (timeoutSearchCode (e + c + 1) k)
          (timeoutPolyConst (e + c + 1) k) (timeoutPolyDeg k)] := by
  refine timeoutSearch_satCert_of_dominates hcert fun m => ?_
  have h1 : 1 ≤ (m + 1) ^ k := Nat.one_le_pow k (m + 1) (Nat.succ_pos m)
  have he_le : e ≤ e * (m + 1) ^ k := Nat.le_mul_of_pos_right e h1
  have hring : (e + c + 1) * (m + 1) ^ k = e * (m + 1) ^ k + c * (m + 1) ^ k + (m + 1) ^ k := by simp only [Nat.add_mul, Nat.one_mul]
  omega

/-- `satExists` holds in `Nat` if and only if some `timeoutSearchCode c_bound k_bound`
satisfies `satCert` in `Nat` with some polynomial clock `(C, K)`. -/
theorem satExists_nat_iff_exists_timeoutSearch_satCert :
    satExists.Evalb (M := Nat) ![] ↔
      ∃ c_bound k_bound C K : Nat,
        satCert.Evalb (M := Nat)
          ![PNP.CodedClockedFamily.index (timeoutSearchCode c_bound k_bound) C K] := by
  rw [satExists_nat_iff]
  exact ⟨fun ⟨e, c, k, h⟩ => ⟨e + c + 1, k, _, _, timeoutSearch_justified_of_satCert ((satCert_pack_nat_iff e c k).mpr h)⟩,
    fun ⟨cb, kb, C, K, hcert⟩ => ⟨timeoutSearchCode cb kb, C, K, (satCert_pack_nat_iff _ _ _).mp hcert⟩⟩

/-- `InP satWord` holds if and only if some member of the `timeoutSearchCode` family
satisfies `satCert` in `Nat`. -/
theorem inP_satWord_iff_exists_timeoutSearch_satCert :
    InP satWord ↔
      ∃ c_bound k_bound C K : Nat,
        satCert.Evalb (M := Nat)
          ![PNP.CodedClockedFamily.index (timeoutSearchCode c_bound k_bound) C K] :=
  inP_satWord_iff_satExists.trans satExists_nat_iff_exists_timeoutSearch_satCert

section PeanoSeparation

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic
open PNP.StandardRoot PNP.LJPropositional PNP.BoundedTranslation

/-- `Peano`-provable unconditional correctness of the fixed program
`universalSearchCode` (`Peano ⊢ satCorrect/[↑universalSearchCode]`). -/
def UniversalSearchCorrectPA : Prop :=
  Peano ⊢ satCorrect/[(↑universalSearchCode : ClosedTerm ℒₒᵣ)]

/-- `Peano`-provable conditional polynomial-time halting of `universalSearchCode`
assuming `satExists` (`Peano ⊢ satExists 🡒 satPolytime/[↑universalSearchCode]`). -/
def UniversalSearchConditionalPolyPA : Prop :=
  Peano ⊢ (satExists 🡒 satPolytime/[(↑universalSearchCode : ClosedTerm ℒₒᵣ)])

/-- `Peano`-provable conditional `satPsi` certificate for `universalSearchCode`
assuming `satExists` (`Peano ⊢ satExists 🡒 satPsi/[↑universalSearchCode]`). -/
def UniversalSearchConditionalPsiPA : Prop :=
  Peano ⊢ (satExists 🡒 satPsi/[(↑universalSearchCode : ClosedTerm ℒₒᵣ)])

/-- Witnessing `UniversalSearchCorrectPA` and `UniversalSearchConditionalPolyPA`
discharges `PNP.SATQuestions.OrdinaryQ4` with `U := universalSearchCode`. -/
theorem ordinaryQ4_of_universalSearch_pa
    (hcorr : UniversalSearchCorrectPA) (hpoly : UniversalSearchConditionalPolyPA) :
    OrdinaryQ4 := ⟨universalSearchCode, hcorr, hpoly⟩

/-- Given `UniversalSearchCorrectPA`, `UniversalSearchConditionalPolyPA` is equivalent
to `UniversalSearchConditionalPsiPA` (by `pa_correct_and_polytime_iff_satPsi`). -/
theorem universalSearch_pa_poly_iff_psi (hcorr : UniversalSearchCorrectPA) :
    UniversalSearchConditionalPolyPA ↔ UniversalSearchConditionalPsiPA := by
  unfold UniversalSearchCorrectPA at hcorr
  unfold UniversalSearchConditionalPolyPA UniversalSearchConditionalPsiPA
  have aux : ∀ u : Nat, Peano ⊢ ((satCorrect/[(↑u : ClosedTerm ℒₒᵣ)] ⋏
      satPolytime/[(↑u : ClosedTerm ℒₒᵣ)]) 🡘 satPsi/[(↑u : ClosedTerm ℒₒᵣ)]) := fun u => by
    apply complete.{0} Peano _; intro M _ _
    have h := Theory.Proof.sound pa_correct_and_polytime_iff_satPsi (inferInstance : M↓[ℒₒᵣ] ⊧* Peano)
    simp [models_iff] at h
    simpa [models_iff, Semiformula.eval_substs, Matrix.constant_eq_singleton] using h (ORingStructure.numeral u)
  have heq := aux universalSearchCode
  exact ⟨fun hpoly => Entailment.C_trans
      (Entailment.CK_of_C_of_C (Entailment.implyK ⨀ hcorr) hpoly) (Entailment.C_of_E_mp heq),
    fun hpsi => Entailment.C_trans hpsi (Entailment.C_trans (Entailment.C_of_E_mpr heq) Entailment.and₂)⟩

/-- Combining `UniversalSearchCorrectPA`, `UniversalSearchConditionalPolyPA`, and
`Peano ⊢ satExists` yields both `Peano ⊢ satPsi/[↑universalSearchCode]` and
`StandardRoot.Heyting ⊢ ∼∼(intuitionisticReading (satPsi/[↑universalSearchCode]))`. -/
theorem universalSearch_pa_and_pa_exists_imp_heyting_doubleNeg
    (hcorr : UniversalSearchCorrectPA) (hpoly : UniversalSearchConditionalPolyPA)
    (hpa : Peano ⊢ satExists) :
    (Peano ⊢ satPsi/[(↑universalSearchCode : ClosedTerm ℒₒᵣ)]) ∧
    (StandardRoot.Heyting ⊢
      ∼∼(intuitionisticReading (satPsi/[(↑universalSearchCode : ClosedTerm ℒₒᵣ)]))) := by
  have hpsi := Entailment.mdp ((universalSearch_pa_poly_iff_psi hcorr).mp hpoly) hpa
  exact ⟨hpsi, (pa_satPsi_instance_iff_heyting_doubleNeg universalSearchCode).mp hpsi⟩

/-- If `Peano` proves `satCert` for any specific `timeoutSearchCode c_bound k_bound`
with its polynomial clock, then all four questions `OrdinaryQ1`–`OrdinaryQ4` of
`PNP.SATQuestions` follow. -/
theorem timeoutSearch_pa_cert_imp_all_ordinaryQuestions (c_bound k_bound : Nat)
    (hw : Peano ⊢
      satCert/[(↑(PNP.CodedClockedFamily.index (timeoutSearchCode c_bound k_bound)
        (timeoutPolyConst c_bound k_bound) (timeoutPolyDeg k_bound)) : ClosedTerm ℒₒᵣ)]) :
    OrdinaryQ1 ∧ OrdinaryQ2 ∧ OrdinaryQ3 ∧ OrdinaryQ4 :=
  pa_cert_imp_all_ordinaryQuestions hw

end PeanoSeparation

end PNP.SATUniversalSearch
