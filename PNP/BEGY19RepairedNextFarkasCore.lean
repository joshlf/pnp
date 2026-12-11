/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

/-!
# Pure-Lean Dyadic-Trie Farkas Reflection Core for Repaired `Next'` (BEGY '19 §4)

Provides zero-Mathlib `rfl`-decidable linear-programming infeasibility verification via dyadic
tries (`FarkasPos.checkCert`, `FarkasPos.checkCert_sound`).

Reference: Mark Braverman, Klim Efremenko, Ran Gelles, and Michael A. Yitayew, *Optimal Short-Circuit
Resilient Formulas* (*CCC 2019*, LIPIcs Vol. 137, pp. 10:1–10:22,
`https://doi.org/10.4230/LIPIcs.CCC.2019.10`; full version `arXiv:1807.05014v2`,
`https://doi.org/10.48550/arXiv.1807.05014`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace FarkasPos

/-- Binary path into a `LinTrie` variable table (`H` = leaf `0`, `O` = even branch,
`I` = odd branch). -/
inductive Pos where
  | H
  | O (p : Pos)
  | I (p : Pos)

/-- Dyadic trie representing a sparse nonnegative linear combination over variable indices. -/
inductive LinTrie where
  | zero
  | one (c : Nat)
  | node (l r : LinTrie)

/-- Decode a dyadic `Pos` path from `(base, step)` into its variable index `Nat`. -/
def posIndex (base step : Nat) : Pos → Nat
  | .H => base
  | .O p => posIndex base (2 * step) p
  | .I p => posIndex (base + step) (2 * step) p

/-- Evaluate a `LinTrie` over assignment `env : Nat → Nat`. -/
def evalTrie (env : Nat → Nat) (base step : Nat) : LinTrie → Nat
  | .zero => 0
  | .one c => c * env base
  | .node l r => evalTrie env base (2 * step) l + evalTrie env (base + step) (2 * step) r

/-- Add coefficient `c` at index `0` (`Pos.H`) in a `LinTrie`. -/
def addZero (c : Nat) : LinTrie → LinTrie
  | .zero => .one c
  | .one a => .one (a + c)
  | .node l r => .node (addZero c l) r

/-- Add coefficient `c` at dyadic path `p` in a `LinTrie`. -/
def addTrieAt : Pos → Nat → LinTrie → LinTrie
  | .H, c, t => addZero c t
  | .O p, c, .zero => .node (addTrieAt p c .zero) .zero
  | .O p, c, .one a => .node (addTrieAt p c (.one a)) .zero
  | .O p, c, .node l r => .node (addTrieAt p c l) r
  | .I p, c, .zero => .node .zero (addTrieAt p c .zero)
  | .I p, c, .one a => .node (.one a) (addTrieAt p c .zero)
  | .I p, c, .node l r => .node l (addTrieAt p c r)

/-- Accumulate `k` times a sparse term list into a `LinTrie`. -/
def addScaledTrie : Nat → List (Pos × Nat) → LinTrie → LinTrie
  | _, [], t => t
  | k, (p, c) :: rest, t => addScaledTrie k rest (addTrieAt p (k * c) t)

/-- Merge constant coefficient `a` at `Pos.H` into a `LinTrie`. -/
def mergeOne (a : Nat) : LinTrie → LinTrie
  | .zero => .one a
  | .one b => .one (a + b)
  | .node l r => .node (mergeOne a l) r

/-- Pointwise sum of two `LinTrie` coefficient maps. -/
def mergeTrie : LinTrie → LinTrie → LinTrie
  | .zero, t => t
  | .one a, t => mergeOne a t
  | .node l1 r1, .zero => .node l1 r1
  | .node l1 r1, .one b => .node (mergeTrie l1 (.one b)) r1
  | .node l1 r1, .node l2 r2 => .node (mergeTrie l1 l2) (mergeTrie r1 r2)

/-- Check `cr ≤ coeff 0` against a `LinTrie` `l`. -/
def trieLeOne (cr : Nat) : LinTrie → Bool
  | .zero => Nat.beq cr 0
  | .one cl => Nat.ble cr cl
  | .node l _ => trieLeOne cr l

/-- Pointwise dominance check `r ≤ l` across all variable positions in two `LinTrie`s. -/
def trieLe : LinTrie → LinTrie → Bool
  | .zero, _ => true
  | .one cr, l => trieLeOne cr l
  | .node rl rr, .zero => trieLe rl .zero && trieLe rr .zero
  | .node rl rr, .one cl => trieLe rl (.one cl) && trieLe rr .zero
  | .node rl rr, .node ll lr => trieLe rl ll && trieLe rr lr

/-- Affine `Nat` linear form `(constOffset, sparseTerms)` indexed by dyadic `Pos`. -/
abbrev LinForm := Nat × List (Pos × Nat)

/-- Evaluate a sparse term list `(pos, coeff)` under variable assignment `env`. -/
def evalTermsPos (env : Nat → Nat) (base step : Nat) : List (Pos × Nat) → Nat
  | [] => 0
  | (p, c) :: rest => c * env (posIndex base step p) + evalTermsPos env base step rest

/-- Evaluate a `LinForm` under variable assignment `env`. -/
def evalLinPos (env : Nat → Nat) (f : LinForm) : Nat :=
  f.1 + evalTermsPos env 0 1 f.2

/-- Combine two accumulated Farkas states `(lhsConst, lhsTrie, rhsConst, rhsTrie)`. -/
def combineState (a b : (Nat × LinTrie) × (Nat × LinTrie)) :
    (Nat × LinTrie) × (Nat × LinTrie) :=
  ((a.1.1 + b.1.1, mergeTrie a.1.2 b.1.2), (a.2.1 + b.2.1, mergeTrie a.2.2 b.2.2))

/-- Fold a small chunk (`≤ 15` entries) of nonnegative Farkas multipliers `(k, rev, hypId)`. -/
def foldCertChunk (tbl : Nat → Bool × LinForm × LinForm) (en : Nat → Bool) :
    List (Nat × Bool × Nat) → Bool × (Nat × LinTrie) × (Nat × LinTrie) →
    Bool × (Nat × LinTrie) × (Nat × LinTrie)
  | [], st => st
  | (k, rev, hid) :: rest, (ok, (cL, tL), (cR, tR)) =>
      let entry := tbl hid
      let ok1 := ok && en hid && (if rev then entry.1 else true)
      let fL := if rev then entry.2.2 else entry.2.1
      let fR := if rev then entry.2.1 else entry.2.2
      foldCertChunk tbl en rest
        (ok1, (cL + k * fL.1, addScaledTrie k fL.2 tL),
              (cR + k * fR.1, addScaledTrie k fR.2 tR))

/-- Fold a chunked Farkas certificate across multiple `≤ 15`-entry sublists. -/
def foldCertChunks (tbl : Nat → Bool × LinForm × LinForm) (en : Nat → Bool) :
    List (List (Nat × Bool × Nat)) → Bool × (Nat × LinTrie) × (Nat × LinTrie) →
    Bool × (Nat × LinTrie) × (Nat × LinTrie)
  | [], st => st
  | ch :: rest, (ok, acc) =>
      let sub := foldCertChunk tbl en ch (true, (0, .zero), (0, .zero))
      foldCertChunks tbl en rest (ok && sub.1, combineState acc sub.2)

/-- Decidable Boolean verifier checking that a chunked Farkas certificate proves `1 ≤ 0`. -/
def checkCert (tbl : Nat → Bool × LinForm × LinForm) (en : Nat → Bool)
    (chunks : List (List (Nat × Bool × Nat))) : Bool :=
  let res := foldCertChunks tbl en chunks (true, (0, .zero), (0, .zero))
  res.1 && Nat.blt res.2.2.1 res.2.1.1 && trieLe res.2.2.2 res.2.1.2

private theorem evalTrie_addZero (env : Nat → Nat) (c : Nat) (t : LinTrie) :
    ∀ base step, evalTrie env base step (addZero c t) =
      c * env base + evalTrie env base step t := by
  induction t with
  | zero => intro b s; simp [addZero, evalTrie]
  | one a => intro b s; simp [addZero, evalTrie, Nat.add_mul, Nat.add_comm]
  | node l r ihl ihr => intro b s; simp [addZero, evalTrie, ihl]; omega

private theorem evalTrie_addTrieAt (env : Nat → Nat) (c : Nat) (p : Pos) :
    ∀ t base step, evalTrie env base step (addTrieAt p c t) =
      c * env (posIndex base step p) + evalTrie env base step t := by
  induction p with
  | H => intro t b s; simp [addTrieAt, posIndex, evalTrie_addZero]
  | O p ih =>
      intro t b s
      cases t with
      | zero => simp [addTrieAt, evalTrie, posIndex, ih]
      | one a => simp [addTrieAt, evalTrie, posIndex, ih]
      | node l r => simp [addTrieAt, evalTrie, posIndex, ih]; omega
  | I p ih =>
      intro t b s
      cases t with
      | zero => simp [addTrieAt, evalTrie, posIndex, ih]
      | one a => simp [addTrieAt, evalTrie, posIndex, ih]; omega
      | node l r => simp [addTrieAt, evalTrie, posIndex, ih]; omega

private theorem evalTrie_addScaledTrie (env : Nat → Nat) (k : Nat)
    (xs : List (Pos × Nat)) :
    ∀ t base step, evalTrie env base step (addScaledTrie k xs t) =
      evalTrie env base step t + k * evalTermsPos env base step xs := by
  induction xs with
  | nil => intro t b s; simp [addScaledTrie, evalTermsPos]
  | cons p rest ih =>
      rcases p with ⟨pos, c⟩
      intro t b s
      simp only [addScaledTrie, evalTermsPos, ih, evalTrie_addTrieAt, Nat.mul_add, Nat.mul_assoc]
      omega

private theorem evalTrie_mergeOne (env : Nat → Nat) (a : Nat) (t : LinTrie) :
    ∀ base step, evalTrie env base step (mergeOne a t) =
      a * env base + evalTrie env base step t := by
  induction t with
  | zero => intro b s; simp [mergeOne, evalTrie]
  | one c => intro b s; simp [mergeOne, evalTrie, Nat.add_mul]
  | node l r ihl _ => intro b s; simp [mergeOne, evalTrie, ihl]; omega

private theorem evalTrie_mergeTrie (env : Nat → Nat) (t1 : LinTrie) :
    ∀ t2 base step, evalTrie env base step (mergeTrie t1 t2) =
      evalTrie env base step t1 + evalTrie env base step t2 := by
  induction t1 with
  | zero => intro t2 b s; simp [mergeTrie, evalTrie]
  | one a => intro t2 b s; simp [mergeTrie, evalTrie, evalTrie_mergeOne]
  | node l1 r1 ihl ihr =>
      intro t2 b s
      cases t2 with
      | zero => simp [mergeTrie, evalTrie]
      | one b => simp [mergeTrie, evalTrie, ihl]; omega
      | node l2 r2 => simp [mergeTrie, evalTrie, ihl, ihr]; omega

private theorem nat_beq_eq_zero {n : Nat} (h : Nat.beq n 0 = true) : n = 0 := by
  rw [Nat.beq_eq] at h; exact h

private theorem nat_ble_le {a b : Nat} (h : Nat.ble a b = true) : a ≤ b := by
  simpa using Nat.le_of_ble_eq_true h

/-- Core helper: eliminate `a = b` on `Bool` when `(a == b) = false` holds by `rfl`. -/
theorem boolContra {P : Prop} {a b : Bool} (h : a = b) (hd : (a == b) = false := by rfl) : P := by
  subst h; simp at hd

/-- Core helper: eliminate `a = b` on `Nat` when `Nat.beq a b = false` holds by `rfl`. -/
theorem natContra {P : Prop} {a b : Nat} (h : a = b)
    (hd : Nat.beq a b = false := by rfl) : P := by
  subst h; simp at hd

/-- Core helper: extract `b = false` from `(!b) = true`. -/
theorem boolNot {b : Bool} (h : (!b) = true) : b = false := by
  cases b <;> cases h; rfl

/-- Core helper: extract `a = b` from `(a == b) = true` on `Nat`. -/
theorem natBeq {a b : Nat} (h : (a == b) = true) : a = b :=
  beq_iff_eq.mp h

/-- Core helper: derive `L = 1` from `1 ≤ L` and `¬ 2 ≤ L`. -/
theorem eqOneOfNotGeTwo {L : Nat} (hL : 1 ≤ L) (hnot : ¬ 2 ≤ L) : L = 1 := by
  omega

private theorem evalTrie_trieLeOne (env : Nat → Nat) (cr : Nat) (l : LinTrie) :
    ∀ base step, trieLeOne cr l = true → cr * env base ≤ evalTrie env base step l := by
  induction l with
  | zero =>
      intro b s h
      have hc : cr = 0 := nat_beq_eq_zero h
      simp [hc, evalTrie]
  | one cl =>
      intro b s h
      exact Nat.mul_le_mul_right _ (nat_ble_le h)
  | node l r ih _ =>
      intro b s h
      exact Nat.le_trans (ih b (2 * s) h) (Nat.le_add_right _ _)

private theorem evalTrie_trieLe (env : Nat → Nat) (r : LinTrie) :
    ∀ l base step, trieLe r l = true →
      evalTrie env base step r ≤ evalTrie env base step l := by
  induction r with
  | zero => intro l b s _; simp [evalTrie]
  | one cr => intro l b s h; exact evalTrie_trieLeOne env cr l b s h
  | node rl rr ihl ihr =>
      intro l b s h
      cases l with
      | zero =>
          dsimp only [trieLe] at h
          rcases Bool.and_eq_true_iff.mp h with ⟨h1, h2⟩
          have hl := ihl .zero b (2 * s) h1
          have hr := ihr .zero (b + s) (2 * s) h2
          simp only [evalTrie] at hl hr ⊢
          omega
      | one cl =>
          dsimp only [trieLe] at h
          rcases Bool.and_eq_true_iff.mp h with ⟨h1, h2⟩
          have hl := ihl (.one cl) b (2 * s) h1
          have hr := ihr .zero (b + s) (2 * s) h2
          simp only [evalTrie] at hl hr ⊢
          omega
      | node ll lr =>
          dsimp only [trieLe] at h
          rcases Bool.and_eq_true_iff.mp h with ⟨h1, h2⟩
          have hl := ihl ll b (2 * s) h1
          have hr := ihr lr (b + s) (2 * s) h2
          simp only [evalTrie] at hl hr ⊢
          omega

private theorem foldCertChunk_ok_mono (tbl : Nat → Bool × LinForm × LinForm) (en : Nat → Bool) :
    ∀ ch st, (foldCertChunk tbl en ch (false, st)).1 = false
  | [], _ => rfl
  | _ :: rest, _ => by
      dsimp only [foldCertChunk]
      simp only [Bool.false_and]
      exact foldCertChunk_ok_mono tbl en rest _

private theorem foldCertChunk_sound (env : Nat → Nat)
    (tbl : Nat → Bool × LinForm × LinForm) (en : Nat → Bool)
    (hen : ∀ id, en id = true →
      if (tbl id).1 then evalLinPos env (tbl id).2.1 = evalLinPos env (tbl id).2.2
      else evalLinPos env (tbl id).2.1 ≤ evalLinPos env (tbl id).2.2) :
    ∀ ch cL tL cR tR,
      (foldCertChunk tbl en ch (true, (cL, tL), (cR, tR))).1 = true →
      cL + evalTrie env 0 1 tL ≤ cR + evalTrie env 0 1 tR →
      (foldCertChunk tbl en ch (true, (cL, tL), (cR, tR))).2.1.1 +
          evalTrie env 0 1 (foldCertChunk tbl en ch (true, (cL, tL), (cR, tR))).2.1.2 ≤
        (foldCertChunk tbl en ch (true, (cL, tL), (cR, tR))).2.2.1 +
          evalTrie env 0 1 (foldCertChunk tbl en ch (true, (cL, tL), (cR, tR))).2.2.2 := by
  intro ch
  induction ch with
  | nil => intro cL tL cR tR _ h; exact h
  | cons it rest ih =>
      rcases it with ⟨k, rev, hid⟩
      intro cL tL cR tR hres hle
      dsimp only [foldCertChunk] at hres ⊢
      have hok1 : (true && en hid && (if rev then (tbl hid).1 else true)) = true := by
        cases h : (true && en hid && (if rev then (tbl hid).1 else true)) with
        | true => rfl
        | false =>
            have hbot := foldCertChunk_ok_mono tbl en rest
              ((cL + k * (if rev then (tbl hid).2.2 else (tbl hid).2.1).1,
                addScaledTrie k (if rev then (tbl hid).2.2 else (tbl hid).2.1).2 tL),
               (cR + k * (if rev then (tbl hid).2.1 else (tbl hid).2.2).1,
                addScaledTrie k (if rev then (tbl hid).2.1 else (tbl hid).2.2).2 tR))
            rw [h] at hres
            rw [hbot] at hres
            cases hres
      have hok2 := Bool.and_eq_true_iff.mp hok1
      have hen_id : en hid = true := by simpa using hok2.1
      have h_id := hen hid hen_id
      have hpair : evalLinPos env (if rev then (tbl hid).2.2 else (tbl hid).2.1) ≤
          evalLinPos env (if rev then (tbl hid).2.1 else (tbl hid).2.2) := by
        cases rev
        · simp only [Bool.false_eq_true, ↓reduceIte] at *
          cases heq : (tbl hid).1 <;> rw [heq] at h_id
          · exact h_id
          · exact Nat.le_of_eq h_id
        · simp only [↓reduceIte] at hok2 ⊢
          have ht : (tbl hid).1 = true := hok2.2
          rw [ht] at h_id
          exact Nat.le_of_eq h_id.symm
      rw [hok1] at hres ⊢
      refine ih
        (cL + k * (if rev then (tbl hid).2.2 else (tbl hid).2.1).1)
        (addScaledTrie k (if rev then (tbl hid).2.2 else (tbl hid).2.1).2 tL)
        (cR + k * (if rev then (tbl hid).2.1 else (tbl hid).2.2).1)
        (addScaledTrie k (if rev then (tbl hid).2.1 else (tbl hid).2.2).2 tR)
        hres ?_
      rw [evalTrie_addScaledTrie, evalTrie_addScaledTrie]
      dsimp only [evalLinPos] at hpair
      have hmul := Nat.mul_le_mul_left k hpair
      simp only [Nat.mul_add] at hmul
      omega

private theorem foldCertChunks_ok_mono (tbl : Nat → Bool × LinForm × LinForm) (en : Nat → Bool) :
    ∀ chunks acc, (foldCertChunks tbl en chunks (false, acc)).1 = false
  | [], _ => rfl
  | _ :: rest, _ => by
      dsimp only [foldCertChunks]
      simp only [Bool.false_and]
      exact foldCertChunks_ok_mono tbl en rest _

private theorem foldCertChunks_sound (env : Nat → Nat)
    (tbl : Nat → Bool × LinForm × LinForm) (en : Nat → Bool)
    (hen : ∀ id, en id = true →
      if (tbl id).1 then evalLinPos env (tbl id).2.1 = evalLinPos env (tbl id).2.2
      else evalLinPos env (tbl id).2.1 ≤ evalLinPos env (tbl id).2.2) :
    ∀ chunks cL tL cR tR,
      (foldCertChunks tbl en chunks (true, (cL, tL), (cR, tR))).1 = true →
      cL + evalTrie env 0 1 tL ≤ cR + evalTrie env 0 1 tR →
      (foldCertChunks tbl en chunks (true, (cL, tL), (cR, tR))).2.1.1 +
          evalTrie env 0 1 (foldCertChunks tbl en chunks (true, (cL, tL), (cR, tR))).2.1.2 ≤
        (foldCertChunks tbl en chunks (true, (cL, tL), (cR, tR))).2.2.1 +
          evalTrie env 0 1 (foldCertChunks tbl en chunks (true, (cL, tL), (cR, tR))).2.2.2 := by
  intro chunks
  induction chunks with
  | nil => intro cL tL cR tR _ h; exact h
  | cons ch rest ih =>
      intro cL tL cR tR hres hle
      dsimp only [foldCertChunks] at hres ⊢
      have hsub_ok : (foldCertChunk tbl en ch (true, (0, .zero), (0, .zero))).1 = true := by
        cases hs : (foldCertChunk tbl en ch (true, (0, .zero), (0, .zero))).1 with
        | true => rfl
        | false =>
            have hbot := foldCertChunks_ok_mono tbl en rest
              (combineState ((cL, tL), (cR, tR))
                (foldCertChunk tbl en ch (true, (0, .zero), (0, .zero))).2)
            simp only [hs, Bool.true_and] at hres
            rw [hbot] at hres
            cases hres
      have hsub := foldCertChunk_sound env tbl en hen ch 0 .zero 0 .zero hsub_ok
        (by simp [evalTrie])
      dsimp only [combineState]
      simp only [hsub_ok, Bool.true_and] at hres ⊢
      refine ih
        (cL + (foldCertChunk tbl en ch (true, (0, .zero), (0, .zero))).2.1.1)
        (mergeTrie tL (foldCertChunk tbl en ch (true, (0, .zero), (0, .zero))).2.1.2)
        (cR + (foldCertChunk tbl en ch (true, (0, .zero), (0, .zero))).2.2.1)
        (mergeTrie tR (foldCertChunk tbl en ch (true, (0, .zero), (0, .zero))).2.2.2)
        hres ?_
      rw [evalTrie_mergeTrie, evalTrie_mergeTrie]
      omega

/-- Soundness theorem for `checkCert`: any hypothesis table whose enabled entries hold under `env`
and which satisfies a verified Farkas certificate (`checkCert tbl en chunks = true`) yields `False`. -/
theorem checkCert_sound (env : Nat → Nat)
    (tbl : Nat → Bool × LinForm × LinForm) (en : Nat → Bool)
    (hen : ∀ id, en id = true →
      if (tbl id).1 then evalLinPos env (tbl id).2.1 = evalLinPos env (tbl id).2.2
      else evalLinPos env (tbl id).2.1 ≤ evalLinPos env (tbl id).2.2)
    (chunks : List (List (Nat × Bool × Nat)))
    (hchk : checkCert tbl en chunks = true) : False := by
  dsimp only [checkCert] at hchk
  rcases Bool.and_eq_true_iff.mp hchk with ⟨h12, hle_t⟩
  rcases Bool.and_eq_true_iff.mp h12 with ⟨hok, hlt_c⟩
  have hsum := foldCertChunks_sound env tbl en hen chunks 0 .zero 0 .zero hok
    (by simp [evalTrie])
  have h_trie := evalTrie_trieLe env _ _ 0 1 hle_t
  have h_const : (foldCertChunks tbl en chunks (true, (0, .zero), (0, .zero))).2.2.1 <
      (foldCertChunks tbl en chunks (true, (0, .zero), (0, .zero))).2.1.1 :=
    nat_ble_le hlt_c
  omega

end FarkasPos
