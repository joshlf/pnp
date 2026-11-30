/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.MonotoneKWAndRazborovBarrier
import PNP.SpiraFormulaBalancing
import PNP.SecondOrderBoundedArithWitnessing

/-!
# Karchmer–Raz–Wigderson Block Composition Core and Non-Monotone KW Duality

This module builds the foundational infrastructure for the Karchmer–Raz–Wigderson (`KRW`)
direct-sum program for circuit depth (`P` vs. `NC¹`) in Lean 4:

1. **Non-Monotone De Morgan Formulas (`DeMorganFormula`):**
   - Defines fan-in-2 De Morgan formulas over literals `x_v`, `¬x_v` (`atom v true` / `atom v false`)
     and constants, together with tree depth, leaf size `leafSize`, node size `nodeSize`,
     De Morgan dual negation `negate`, and choice-free computable optimal measures
     `minDeMorganDepth` and `minDeMorganLeafSize`.
2. **Deterministic Communication Protocols & Non-Monotone `KW` Duality:**
   - Defines general deterministic communication protocols `CommProtocol X Y Out` with `depth`
     and `leafCount`, and the non-monotone Karchmer–Wigderson search relation `kwRel`.
   - Proves choice-free isomorphism/duality between `DeMorganFormula` and protocols solving
     `kwRel` (`kw_nonmonotone_depth_iff`, `kw_nonmonotone_leafCount_iff`,
     `kw_min_depth_eq_deMorganDepth`, `kw_min_leafCount_eq_deMorganLeafSize`).
3. **`NC¹` and Spira Balancing Bridges:**
   - Translates between `NC1Formula`, `FregeTreeAndDepth.BForm`, and `DeMorganFormula`, deriving
     `spira_deMorgan_balance`, `deMorganDepth_le_spira_log_leafSize`,
     `inNC1_implies_deMorgan_log_depth`, `polyLeafSizeFn_implies_inNC1`, and
     `polyLeafSize_implies_inNC1`.
4. **Block Composition & Relation Composition Upper Bounds:**
   - Defines `blockComp f g`, formula substitution `DeMorganFormula.compose`, iterated tree
     composition `iterTreeComp`, and relation composition `relComp`, proving
     `deMorganDepth_blockComp_le_add`, `deMorganLeafSize_blockComp_le_mul`,
     `relComp_protocol_compose`, and `kw_blockComp_reduces_to_relComp`.

## Literature Attribution & Prior Art

- Karchmer & Wigderson (*STOC 1988* / *SIAM J. Discrete Math.* 3(2):255–265, 1990)
  introduced the communication-complexity characterization of formula depth (`D(f) = CC(KW(f))`).
- Karchmer, Raz, & Wigderson (*Comput. Complex.* 5(3–4):191–204, 1995) introduced block
  composition `f ⋄ g` and the direct-sum program for `P ⊄ NC¹`.
- Spira (1971) and Bonet & Buss (*Inform. Process. Lett.* 49:151–155, 1994) established the
  `O(log L)` formula-balancing theorem leveraged via `PNP.SpiraFormulaBalancing`.
- Note on independent Lean prior art: `cslib-frontier`
  (`Computability/Circuit/Boolean/KarchmerWigderson.lean`) independently formalizes basic
  Karchmer–Wigderson depth duality.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.KRWBlockCompositionCore

open PNP.FiniteSearch (Assignment)
open PNP.MonotoneKWAndRazborovBarrier (allAssignments MonoFormula)
open PNP.FregeTreeAndDepth (BForm)
open PNP.SpiraFormulaBalancing (spiraBalance bEval_spiraBalance
  bDepth_spiraBalance_le bSize_spiraBalance_le)
open PNP.SecondOrderBoundedArith (NC1Formula InNC1)
open PNP.ConstructiveKarpLipton (Word wordsOfLen mem_wordsOfLen_iff wordAssignment)

/-! ## Section 1: Non-Monotone De Morgan Formulas, Duals, & Computable Optima -/

/-- Fan-in-2 non-monotone De Morgan formula over `n` Boolean inputs, with negations pushed
to literal leaves (`atom v true` denotes `x_v`, `atom v false` denotes `¬x_v`). -/
inductive DeMorganFormula (n : Nat) where
  | const (b : Bool)
  | atom (v : Fin n) (pos : Bool)
  | and (l r : DeMorganFormula n)
  | or (l r : DeMorganFormula n)
  deriving DecidableEq, Repr

/-- Evaluate a `DeMorganFormula n` on Boolean assignment `x`. -/
def DeMorganFormula.eval {n : Nat} : DeMorganFormula n → Assignment n → Bool
  | .const b, _ => b
  | .atom v pos, x => x v == pos
  | .and l r, x => l.eval x && r.eval x
  | .or l r, x => l.eval x || r.eval x

/-- Gate depth of a `DeMorganFormula n` (leaves have depth `0`). -/
def DeMorganFormula.depth {n : Nat} : DeMorganFormula n → Nat
  | .const _ => 0
  | .atom _ _ => 0
  | .and l r => max l.depth r.depth + 1
  | .or l r => max l.depth r.depth + 1

/-- Formula leaf size `L(φ)` (number of literal/constant leaves). -/
def DeMorganFormula.leafSize {n : Nat} : DeMorganFormula n → Nat
  | .const _ => 1
  | .atom _ _ => 1
  | .and l r => l.leafSize + r.leafSize
  | .or l r => l.leafSize + r.leafSize

/-- Total AST node count of a `DeMorganFormula n`. -/
def DeMorganFormula.nodeSize {n : Nat} : DeMorganFormula n → Nat
  | .const _ => 1
  | .atom _ _ => 1
  | .and l r => l.nodeSize + r.nodeSize + 1
  | .or l r => l.nodeSize + r.nodeSize + 1

/-- Every `DeMorganFormula n` has positive `leafSize` (`1 ≤ φ.leafSize`). -/
theorem DeMorganFormula.leafSize_pos {n : Nat} : ∀ φ : DeMorganFormula n, 1 ≤ φ.leafSize
  | .const _ => le_rfl
  | .atom _ _ => le_rfl
  | .and l r => by
      have hl := l.leafSize_pos
      have hr := r.leafSize_pos
      dsimp only [DeMorganFormula.leafSize]
      omega
  | .or l r => by
      have hl := l.leafSize_pos
      have hr := r.leafSize_pos
      dsimp only [DeMorganFormula.leafSize]
      omega

/-- Exact identity relating `nodeSize` and `leafSize`: `nodeSize + 1 = 2 * leafSize`. -/
theorem DeMorganFormula.nodeSize_add_one_eq_two_mul_leafSize {n : Nat} :
    ∀ φ : DeMorganFormula n, φ.nodeSize + 1 = 2 * φ.leafSize
  | .const _ => rfl
  | .atom _ _ => rfl
  | .and l r => by
      have hl := l.nodeSize_add_one_eq_two_mul_leafSize
      have hr := r.nodeSize_add_one_eq_two_mul_leafSize
      dsimp only [DeMorganFormula.nodeSize, DeMorganFormula.leafSize]
      omega
  | .or l r => by
      have hl := l.nodeSize_add_one_eq_two_mul_leafSize
      have hr := r.nodeSize_add_one_eq_two_mul_leafSize
      dsimp only [DeMorganFormula.nodeSize, DeMorganFormula.leafSize]
      omega

/-- A `DeMorganFormula n` of depth `d` has at most `2 ^ d` leaves. -/
theorem DeMorganFormula.leafSize_le_two_pow_depth {n : Nat} :
    ∀ φ : DeMorganFormula n, φ.leafSize ≤ 2 ^ φ.depth
  | .const _ => Nat.le_refl 1
  | .atom _ _ => Nat.le_refl 1
  | .and l r => by
      have hl := l.leafSize_le_two_pow_depth
      have hr := r.leafSize_le_two_pow_depth
      have h1 : 2 ^ l.depth ≤ 2 ^ max l.depth r.depth :=
        Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
      have h2 : 2 ^ r.depth ≤ 2 ^ max l.depth r.depth :=
        Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
      dsimp only [DeMorganFormula.leafSize, DeMorganFormula.depth]
      rw [Nat.pow_succ, Nat.mul_two]
      omega
  | .or l r => by
      have hl := l.leafSize_le_two_pow_depth
      have hr := r.leafSize_le_two_pow_depth
      have h1 : 2 ^ l.depth ≤ 2 ^ max l.depth r.depth :=
        Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
      have h2 : 2 ^ r.depth ≤ 2 ^ max l.depth r.depth :=
        Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
      dsimp only [DeMorganFormula.leafSize, DeMorganFormula.depth]
      rw [Nat.pow_succ, Nat.mul_two]
      omega

/-- De Morgan dual negation of a `DeMorganFormula n` preserving depth and leaf size. -/
def DeMorganFormula.negate {n : Nat} : DeMorganFormula n → DeMorganFormula n
  | .const b => .const (!b)
  | .atom v pos => .atom v (!pos)
  | .and l r => .or l.negate r.negate
  | .or l r => .and l.negate r.negate

/-- Semantic correctness of `DeMorganFormula.negate`. -/
@[simp] theorem DeMorganFormula.eval_negate {n : Nat} (φ : DeMorganFormula n)
    (x : Assignment n) : φ.negate.eval x = !(φ.eval x) := by
  induction φ with
  | const _ => rfl
  | atom v pos =>
      dsimp only [negate, eval]
      cases x v <;> cases pos <;> rfl
  | and l r ihl ihr => simp [negate, eval, ihl, ihr, Bool.not_and]
  | or l r ihl ihr => simp [negate, eval, ihl, ihr, Bool.not_or]

/-- `DeMorganFormula.negate` preserves depth exactly. -/
@[simp] theorem DeMorganFormula.depth_negate {n : Nat} (φ : DeMorganFormula n) :
    φ.negate.depth = φ.depth := by
  induction φ with
  | const _ => rfl
  | atom _ _ => rfl
  | and l r ihl ihr => simp [negate, depth, ihl, ihr]
  | or l r ihl ihr => simp [negate, depth, ihl, ihr]

/-- `DeMorganFormula.negate` preserves `leafSize` exactly. -/
@[simp] theorem DeMorganFormula.leafSize_negate {n : Nat} (φ : DeMorganFormula n) :
    φ.negate.leafSize = φ.leafSize := by
  induction φ with
  | const _ => rfl
  | atom _ _ => rfl
  | and l r ihl ihr => simp [negate, leafSize, ihl, ihr]
  | or l r ihl ihr => simp [negate, leafSize, ihl, ihr]

/-- Embed a monotone `MonoFormula n` into `DeMorganFormula n` with positive literals. -/
def DeMorganFormula.ofMono {n : Nat} : MonoFormula n → DeMorganFormula n
  | .const b => .const b
  | .var v => .atom v true
  | .and l r => .and (ofMono l) (ofMono r)
  | .or l r => .or (ofMono l) (ofMono r)

/-- Evaluation preservation for `DeMorganFormula.ofMono`. -/
@[simp] theorem DeMorganFormula.eval_ofMono {n : Nat} (φ : MonoFormula n)
    (x : Assignment n) : (DeMorganFormula.ofMono φ).eval x = φ.eval x := by
  induction φ with
  | const _ => rfl
  | var v => cases hxv : x v <;> simp [ofMono, eval, MonoFormula.eval, hxv]
  | and l r ihl ihr => simp [ofMono, eval, MonoFormula.eval, ihl, ihr]
  | or l r ihl ihr => simp [ofMono, eval, MonoFormula.eval, ihl, ihr]

/-- Depth preservation for `DeMorganFormula.ofMono`. -/
@[simp] theorem DeMorganFormula.depth_ofMono {n : Nat} (φ : MonoFormula n) :
    (DeMorganFormula.ofMono φ).depth = φ.depth := by
  induction φ with
  | const _ => rfl
  | var _ => rfl
  | and l r ihl ihr => simp [ofMono, depth, MonoFormula.depth, ihl, ihr]
  | or l r ihl ihr => simp [ofMono, depth, MonoFormula.depth, ihl, ihr]

/-- Substitute each variable `v : Fin m` in a `DeMorganFormula m` with a subformula
`σ v : DeMorganFormula n`, pushing negations into `(σ v).negate`. -/
def DeMorganFormula.substVars {m n : Nat} (σ : Fin m → DeMorganFormula n) :
    DeMorganFormula m → DeMorganFormula n
  | .const b => .const b
  | .atom v pos => if pos then σ v else (σ v).negate
  | .and l r => .and (l.substVars σ) (r.substVars σ)
  | .or l r => .or (l.substVars σ) (r.substVars σ)

/-- Evaluation of `DeMorganFormula.substVars`. -/
theorem DeMorganFormula.eval_substVars {m n : Nat} (σ : Fin m → DeMorganFormula n)
    (φ : DeMorganFormula m) (x : Assignment n) :
    (φ.substVars σ).eval x = φ.eval (fun v => (σ v).eval x) := by
  induction φ with
  | const _ => rfl
  | atom v pos =>
      dsimp only [substVars, eval]
      cases pos
      · simp [eval_negate]
      · simp
  | and l r ihl ihr => simp [substVars, eval, ihl, ihr]
  | or l r ihl ihr => simp [substVars, eval, ihl, ihr]

/-- Depth bound for `DeMorganFormula.substVars`. -/
theorem DeMorganFormula.depth_substVars_le {m n : Nat} (σ : Fin m → DeMorganFormula n)
    (d : Nat) (hd : ∀ v : Fin m, (σ v).depth ≤ d) (φ : DeMorganFormula m) :
    (φ.substVars σ).depth ≤ φ.depth + d := by
  induction φ with
  | const _ => exact Nat.zero_le _
  | atom v pos =>
      dsimp only [substVars, depth]
      cases pos
      · simp only [Bool.false_eq_true, ↓reduceIte, depth_negate, Nat.zero_add]
        exact hd v
      · simp only [↓reduceIte, Nat.zero_add]
        exact hd v
  | and l r ihl ihr =>
      dsimp only [substVars, depth]
      omega
  | or l r ihl ihr =>
      dsimp only [substVars, depth]
      omega

/-- Leaf-size bound for `DeMorganFormula.substVars`. -/
theorem DeMorganFormula.leafSize_substVars_le {m n : Nat} (σ : Fin m → DeMorganFormula n)
    (s : Nat) (hs1 : 1 ≤ s) (hs : ∀ v : Fin m, (σ v).leafSize ≤ s)
    (φ : DeMorganFormula m) :
    (φ.substVars σ).leafSize ≤ φ.leafSize * s := by
  induction φ with
  | const _ =>
      dsimp only [substVars, leafSize]
      simpa using hs1
  | atom v pos =>
      dsimp only [substVars, leafSize]
      cases pos
      · simp only [Bool.false_eq_true, ↓reduceIte, leafSize_negate, Nat.one_mul]
        exact hs v
      · simp only [↓reduceIte, Nat.one_mul]
        exact hs v
  | and l r ihl ihr =>
      dsimp only [substVars, leafSize]
      rw [Nat.add_mul]
      exact Nat.add_le_add ihl ihr
  | or l r ihl ihr =>
      dsimp only [substVars, leafSize]
      rw [Nat.add_mul]
      exact Nat.add_le_add ihl ihr

/-- Every Boolean assignment `x : Assignment n` appears in `allAssignments n`. -/
theorem mem_allAssignments : ∀ {n : Nat} (x : Assignment n), x ∈ allAssignments n
  | 0, x => by
      have hx : x = fun i => Fin.elim0 i := funext fun i => Fin.elim0 i
      rw [hx]
      exact List.mem_cons_self
  | n + 1, x => by
      dsimp only [allAssignments]
      let f : Assignment n := fun j => x j.succ
      have hf : f ∈ allAssignments n := mem_allAssignments f
      have hre : x = fun i => Fin.cases (x 0) f i := by
        funext i
        refine Fin.cases rfl (fun _ => rfl) i
      cases hx0 : x 0 with
      | false =>
          apply List.mem_append_left
          exact List.mem_map.mpr ⟨f, hf, by rw [← hx0]; exact hre.symm⟩
      | true =>
          apply List.mem_append_right
          exact List.mem_map.mpr ⟨f, hf, by rw [← hx0]; exact hre.symm⟩

/-- Canonical Shannon decision-tree `DeMorganFormula n` for any `f : Assignment n → Bool`. -/
def canonicalDeMorganFormula : {n : Nat} → (Assignment n → Bool) → DeMorganFormula n
  | 0, f => .const (f Fin.elim0)
  | _ + 1, f =>
      let φ0 := (canonicalDeMorganFormula (fun x => f (Fin.cases false x))).substVars
        (fun i => .atom i.succ true)
      let φ1 := (canonicalDeMorganFormula (fun x => f (Fin.cases true x))).substVars
        (fun i => .atom i.succ true)
      .or (.and (.atom 0 false) φ0) (.and (.atom 0 true) φ1)

/-- `canonicalDeMorganFormula f` computes `f` on every assignment. -/
theorem canonicalDeMorganFormula_eval :
    ∀ {n : Nat} (f : Assignment n → Bool) (x : Assignment n),
      (canonicalDeMorganFormula f).eval x = f x
  | 0, f, x => by
      have hx : x = Fin.elim0 := funext fun i => Fin.elim0 i
      rw [hx]
      rfl
  | n + 1, f, x => by
      dsimp only [canonicalDeMorganFormula, DeMorganFormula.eval]
      have hev0 := DeMorganFormula.eval_substVars (m := n) (n := n + 1)
        (fun i => .atom i.succ true)
        (canonicalDeMorganFormula (fun y => f (Fin.cases false y))) x
      have hev1 := DeMorganFormula.eval_substVars (m := n) (n := n + 1)
        (fun i => .atom i.succ true)
        (canonicalDeMorganFormula (fun y => f (Fin.cases true y))) x
      have hsub : (fun v : Fin n => (@DeMorganFormula.atom (n + 1) v.succ true).eval x) =
          fun v => x v.succ := by
        funext v
        dsimp only [DeMorganFormula.eval]
        cases x v.succ <;> rfl
      rw [hev0, hev1, hsub, canonicalDeMorganFormula_eval, canonicalDeMorganFormula_eval]
      have hre : x = Fin.cases (x 0) (fun v => x v.succ) := by
        funext i
        refine Fin.cases rfl (fun _ => rfl) i
      cases hx0 : x 0 with
      | false =>
          have h0 : (false == false) = true := rfl
          have h1 : (false == true) = false := rfl
          rw [h0, h1, Bool.true_and, Bool.false_and, Bool.or_false]
          congr 1
          funext i
          refine Fin.cases ?_ (fun _ => rfl) i
          exact hx0.symm
      | true =>
          have h0 : (true == false) = false := rfl
          have h1 : (true == true) = true := rfl
          rw [h0, h1, Bool.false_and, Bool.true_and, Bool.false_or]
          congr 1
          funext i
          refine Fin.cases ?_ (fun _ => rfl) i
          exact hx0.symm

/-- `canonicalDeMorganFormula f` has depth at most `2 * n`. -/
theorem canonicalDeMorganFormula_depth_le :
    ∀ {n : Nat} (f : Assignment n → Bool), (canonicalDeMorganFormula f).depth ≤ 2 * n
  | 0, _ => Nat.le_refl 0
  | n + 1, f => by
      dsimp only [canonicalDeMorganFormula, DeMorganFormula.depth]
      have hd0 := DeMorganFormula.depth_substVars_le (m := n) (n := n + 1)
        (fun i => .atom i.succ true) 0 (fun _ => Nat.le_refl 0)
        (canonicalDeMorganFormula (fun y => f (Fin.cases false y)))
      have hd1 := DeMorganFormula.depth_substVars_le (m := n) (n := n + 1)
        (fun i => .atom i.succ true) 0 (fun _ => Nat.le_refl 0)
        (canonicalDeMorganFormula (fun y => f (Fin.cases true y)))
      have ih0 := canonicalDeMorganFormula_depth_le (fun y => f (Fin.cases false y))
      have ih1 := canonicalDeMorganFormula_depth_le (fun y => f (Fin.cases true y))
      omega

/-- `canonicalDeMorganFormula f` has leaf size at most `4 ^ n`. -/
theorem canonicalDeMorganFormula_leafSize_le :
    ∀ {n : Nat} (f : Assignment n → Bool), (canonicalDeMorganFormula f).leafSize ≤ 4 ^ n
  | 0, _ => Nat.le_refl 1
  | n + 1, f => by
      dsimp only [canonicalDeMorganFormula, DeMorganFormula.leafSize]
      have hs0 := DeMorganFormula.leafSize_substVars_le (m := n) (n := n + 1)
        (fun i => .atom i.succ true) 1 le_rfl (fun _ => le_rfl)
        (canonicalDeMorganFormula (fun y => f (Fin.cases false y)))
      have hs1 := DeMorganFormula.leafSize_substVars_le (m := n) (n := n + 1)
        (fun i => .atom i.succ true) 1 le_rfl (fun _ => le_rfl)
        (canonicalDeMorganFormula (fun y => f (Fin.cases true y)))
      have ih0 := canonicalDeMorganFormula_leafSize_le (fun y => f (Fin.cases false y))
      have ih1 := canonicalDeMorganFormula_leafSize_le (fun y => f (Fin.cases true y))
      have hpow : 1 ≤ 4 ^ n := Nat.pow_pos (by decide)
      rw [Nat.pow_succ]
      omega

/-- Choice-free list of all `DeMorganFormula n` trees of depth at most `d`. -/
def enumDeMorganOfDepth (n : Nat) : Nat → List (DeMorganFormula n)
  | 0 => [.const false, .const true] ++
      (List.finRange n).flatMap (fun v => [.atom v true, .atom v false])
  | d + 1 =>
      let prev := enumDeMorganOfDepth n d
      prev ++ prev.flatMap (fun l => prev.flatMap (fun r => [.and l r, .or l r]))

/-- Completeness of `enumDeMorganOfDepth`: every formula with `φ.depth ≤ d` appears. -/
theorem mem_enumDeMorganOfDepth {n : Nat} :
    ∀ {d : Nat} (φ : DeMorganFormula n), φ.depth ≤ d → φ ∈ enumDeMorganOfDepth n d
  | 0, .const b, _ => by
      cases b <;> simp [enumDeMorganOfDepth]
  | 0, .atom v pos, _ => by
      apply List.mem_append_right
      refine List.mem_flatMap.mpr ⟨v, List.mem_finRange v, ?_⟩
      cases pos <;> simp
  | 0, .and _ _, hd => by
      dsimp only [DeMorganFormula.depth] at hd
      omega
  | 0, .or _ _, hd => by
      dsimp only [DeMorganFormula.depth] at hd
      omega
  | d + 1, .const b, _ =>
      List.mem_append_left _ (mem_enumDeMorganOfDepth (.const b) (Nat.zero_le _))
  | d + 1, .atom v pos, _ =>
      List.mem_append_left _ (mem_enumDeMorganOfDepth (.atom v pos) (Nat.zero_le _))
  | d + 1, .and l r, hd => by
      dsimp only [DeMorganFormula.depth] at hd
      have hl : l ∈ enumDeMorganOfDepth n d := mem_enumDeMorganOfDepth l (by omega)
      have hr : r ∈ enumDeMorganOfDepth n d := mem_enumDeMorganOfDepth r (by omega)
      apply List.mem_append_right
      exact List.mem_flatMap.mpr ⟨l, hl, List.mem_flatMap.mpr ⟨r, hr, by simp⟩⟩
  | d + 1, .or l r, hd => by
      dsimp only [DeMorganFormula.depth] at hd
      have hl : l ∈ enumDeMorganOfDepth n d := mem_enumDeMorganOfDepth l (by omega)
      have hr : r ∈ enumDeMorganOfDepth n d := mem_enumDeMorganOfDepth r (by omega)
      apply List.mem_append_right
      exact List.mem_flatMap.mpr ⟨l, hl, List.mem_flatMap.mpr ⟨r, hr, by simp⟩⟩

/-- Choice-free list of all `DeMorganFormula n` trees of leaf size at most `s`. -/
def enumDeMorganOfLeafSize (n : Nat) : Nat → List (DeMorganFormula n)
  | 0 => []
  | 1 => [.const false, .const true] ++
      (List.finRange n).flatMap (fun v => [.atom v true, .atom v false])
  | s + 2 =>
      let prev := enumDeMorganOfLeafSize n (s + 1)
      let pairs := (List.range (s + 1)).attach.flatMap fun ⟨k, hk⟩ =>
        have _ : k < s + 1 := List.mem_range.mp hk
        let ls := enumDeMorganOfLeafSize n (k + 1)
        let rs := enumDeMorganOfLeafSize n (s + 1 - k)
        ls.flatMap fun l => rs.flatMap fun r => [.and l r, .or l r]
      prev ++ pairs
termination_by s => s
decreasing_by all_goals omega

private theorem enumDeMorganOfLeafSize_mono {n : Nat} :
    ∀ {a b : Nat}, a ≤ b →
      ∀ φ : DeMorganFormula n, φ ∈ enumDeMorganOfLeafSize n a →
        φ ∈ enumDeMorganOfLeafSize n b
  | 0, _, _, φ, h => by simp [enumDeMorganOfLeafSize] at h
  | 1, 0, hab, _, _ => by omega
  | 1, 1, _, φ, h => h
  | 1, b + 2, _, φ, h => by
      rw [enumDeMorganOfLeafSize]
      exact List.mem_append_left _
        (enumDeMorganOfLeafSize_mono (Nat.succ_le_succ (Nat.zero_le b)) φ h)
  | a + 2, b, hab, φ, h => by
      cases b with
      | zero => omega
      | succ b' =>
          cases b' with
          | zero => omega
          | succ b'' =>
              rcases Nat.eq_or_lt_of_le hab with heq | hlt
              · have h1 : b'' + 1 + 1 = a + 2 := heq.symm
                rw [h1]
                exact h
              · have hle : a + 2 ≤ b'' + 1 := by omega
                change φ ∈ enumDeMorganOfLeafSize n (b'' + 2)
                rw [enumDeMorganOfLeafSize]
                exact List.mem_append_left _ (enumDeMorganOfLeafSize_mono hle φ h)

private theorem enumDeMorganOfLeafSize_pair_step {n s : Nat}
    (l r : DeMorganFormula n) (k : Nat) (hk : k < s + 1)
    (hl : l ∈ enumDeMorganOfLeafSize n (k + 1))
    (hr : r ∈ enumDeMorganOfLeafSize n (s + 1 - k)) :
    l.and r ∈ enumDeMorganOfLeafSize n (s + 2) ∧
    l.or r ∈ enumDeMorganOfLeafSize n (s + 2) := by
  rw [enumDeMorganOfLeafSize]
  constructor <;>
    exact List.mem_append_right _
      (List.mem_flatMap.mpr ⟨⟨k, List.mem_range.mpr hk⟩, List.mem_attach _ _,
        List.mem_flatMap.mpr ⟨l, hl, List.mem_flatMap.mpr ⟨r, hr, by simp⟩⟩⟩)

/-- Completeness of `enumDeMorganOfLeafSize`: every formula with `φ.leafSize ≤ s` appears. -/
theorem mem_enumDeMorganOfLeafSize {n : Nat} :
    ∀ {s : Nat} (φ : DeMorganFormula n), φ.leafSize ≤ s → φ ∈ enumDeMorganOfLeafSize n s
  | 0, φ, hs => by
      have hpos := φ.leafSize_pos
      omega
  | 1, .const b, _ => by
      rw [enumDeMorganOfLeafSize]
      cases b <;> simp
  | 1, .atom v pos, _ => by
      rw [enumDeMorganOfLeafSize]
      apply List.mem_append_right
      refine List.mem_flatMap.mpr ⟨v, List.mem_finRange v, ?_⟩
      cases pos <;> simp
  | 1, .and l r, hs => by
      have hl := l.leafSize_pos
      have hr := r.leafSize_pos
      dsimp only [DeMorganFormula.leafSize] at hs
      omega
  | 1, .or l r, hs => by
      have hl := l.leafSize_pos
      have hr := r.leafSize_pos
      dsimp only [DeMorganFormula.leafSize] at hs
      omega
  | s + 2, .const b, _ =>
      enumDeMorganOfLeafSize_mono (by omega : 1 ≤ s + 2) (.const b)
        (mem_enumDeMorganOfLeafSize (.const b) le_rfl)
  | s + 2, .atom v pos, _ =>
      enumDeMorganOfLeafSize_mono (by omega : 1 ≤ s + 2) (.atom v pos)
        (mem_enumDeMorganOfLeafSize (.atom v pos) le_rfl)
  | s + 2, .and l r, hs => by
      have hlpos := l.leafSize_pos
      have hrpos := r.leafSize_pos
      dsimp only [DeMorganFormula.leafSize] at hs
      by_cases hsmall : l.leafSize + r.leafSize ≤ s + 1
      · rw [enumDeMorganOfLeafSize]
        exact List.mem_append_left _ (mem_enumDeMorganOfLeafSize (.and l r) hsmall)
      · have hsum : l.leafSize + r.leafSize = s + 2 := by omega
        let k := l.leafSize - 1
        have hk : k < s + 1 := by omega
        have hkl : l.leafSize ≤ k + 1 := by omega
        have hkr : r.leafSize ≤ s + 1 - k := by omega
        have hl := mem_enumDeMorganOfLeafSize l hkl
        have hr := mem_enumDeMorganOfLeafSize r hkr
        exact (enumDeMorganOfLeafSize_pair_step l r k hk hl hr).1
  | s + 2, .or l r, hs => by
      have hlpos := l.leafSize_pos
      have hrpos := r.leafSize_pos
      dsimp only [DeMorganFormula.leafSize] at hs
      by_cases hsmall : l.leafSize + r.leafSize ≤ s + 1
      · rw [enumDeMorganOfLeafSize]
        exact List.mem_append_left _ (mem_enumDeMorganOfLeafSize (.or l r) hsmall)
      · have hsum : l.leafSize + r.leafSize = s + 2 := by omega
        let k := l.leafSize - 1
        have hk : k < s + 1 := by omega
        have hkl : l.leafSize ≤ k + 1 := by omega
        have hkr : r.leafSize ≤ s + 1 - k := by omega
        have hl := mem_enumDeMorganOfLeafSize l hkl
        have hr := mem_enumDeMorganOfLeafSize r hkr
        exact (enumDeMorganOfLeafSize_pair_step l r k hk hl hr).2

/-- Executable Boolean check that `φ` computes `f` on all `n`-bit assignments. -/
def computesBool {n : Nat} (φ : DeMorganFormula n) (f : Assignment n → Bool) : Bool :=
  (allAssignments n).all fun x => φ.eval x == f x

/-- Equivalence between `computesBool φ f = true` and extensional agreement. -/
theorem computesBool_eq_true_iff {n : Nat} (φ : DeMorganFormula n)
    (f : Assignment n → Bool) :
    computesBool φ f = true ↔ ∀ x : Assignment n, φ.eval x = f x := by
  dsimp only [computesBool]
  rw [List.all_eq_true]
  constructor
  · intro h x
    exact beq_iff_eq.mp (h x (mem_allAssignments x))
  · intro h x _
    exact beq_iff_eq.mpr (h x)

/-- Executable depth-`d` realizability check for `f : Assignment n → Bool`. -/
def hasDeMorganOfDepth (n d : Nat) (f : Assignment n → Bool) : Bool :=
  (enumDeMorganOfDepth n d).any fun φ => decide (φ.depth ≤ d) && computesBool φ f

/-- Executable leaf-size-`s` realizability check for `f : Assignment n → Bool`. -/
def hasDeMorganOfLeafSize (n s : Nat) (f : Assignment n → Bool) : Bool :=
  (enumDeMorganOfLeafSize n s).any fun φ => decide (φ.leafSize ≤ s) && computesBool φ f

/-- Choice-free computable De Morgan formula depth complexity `D(f)`. -/
def minDeMorganDepth {n : Nat} (f : Assignment n → Bool) : Nat :=
  ((List.range (2 * n + 1)).find? fun d => hasDeMorganOfDepth n d f).getD (2 * n)

/-- Choice-free computable De Morgan formula leaf-size complexity `L(f)`. -/
def minDeMorganLeafSize {n : Nat} (f : Assignment n → Bool) : Nat :=
  ((List.range (4 ^ n + 1)).find? fun s => hasDeMorganOfLeafSize n s f).getD (4 ^ n)

private theorem find?_range_first :
    ∀ {k : Nat} {P : Nat → Bool} {d : Nat},
      (List.range k).find? P = some d →
      d < k ∧ P d = true ∧ ∀ j < d, P j = false
  | 0, _, _, h => by simp at h
  | k + 1, P, d, h => by
      rw [List.range_succ, List.find?_append] at h
      cases hprev : (List.range k).find? P with
      | some d' =>
          rw [hprev] at h
          simp only [Option.some_or, Option.some.injEq] at h
          subst h
          have ih := find?_range_first hprev
          exact ⟨by omega, ih.2.1, ih.2.2⟩
      | none =>
          rw [hprev, Option.none_or] at h
          have hPd : P k = true ∧ d = k := by
            dsimp only [List.find?] at h
            cases hPk : P k with
            | false => simp [hPk] at h
            | true => simp [hPk] at h; exact ⟨rfl, h.symm⟩
          rcases hPd with ⟨hPd1, rfl⟩
          refine ⟨Nat.lt_succ_self _, hPd1, fun j hj => ?_⟩
          exact Bool.eq_false_iff.mpr (List.find?_eq_none.mp hprev j (List.mem_range.mpr hj))

private theorem find?_range_some_of_ex {k : Nat} (P : Nat → Bool) {r : Nat}
    (hr : r < k) (hPr : P r = true) :
    ∃ d, (List.range k).find? P = some d := by
  cases hf : (List.range k).find? P with
  | some d => exact ⟨d, rfl⟩
  | none =>
      have hnone := List.find?_eq_none.mp hf r (List.mem_range.mpr hr)
      exact False.elim (hnone hPr)

/-- Achievability of `minDeMorganDepth f`: there is a formula of depth `≤ minDeMorganDepth f`
computing `f`. -/
theorem minDeMorganDepth_achievable {n : Nat} (f : Assignment n → Bool) :
    ∃ φ : DeMorganFormula n, φ.depth ≤ minDeMorganDepth f ∧ ∀ x : Assignment n, φ.eval x = f x := by
  have hcan_true : hasDeMorganOfDepth n (2 * n) f = true := by
    dsimp only [hasDeMorganOfDepth]
    refine List.any_eq_true.mpr ⟨canonicalDeMorganFormula f,
      mem_enumDeMorganOfDepth _ (canonicalDeMorganFormula_depth_le f), ?_⟩
    rw [decide_eq_true (canonicalDeMorganFormula_depth_le f), Bool.true_and]
    exact (computesBool_eq_true_iff _ f).mpr (canonicalDeMorganFormula_eval f)
  obtain ⟨d, hd⟩ := find?_range_some_of_ex (fun d => hasDeMorganOfDepth n d f)
    (Nat.lt_succ_self (2 * n)) hcan_true
  obtain ⟨_, hPd, _⟩ := find?_range_first hd
  have hmin : minDeMorganDepth f = d := by
    dsimp only [minDeMorganDepth]
    rw [hd]
    rfl
  dsimp only [hasDeMorganOfDepth] at hPd
  obtain ⟨φ, _, hboth⟩ := List.any_eq_true.mp hPd
  have ⟨hdep, hcomp⟩ := Bool.and_eq_true_iff.mp hboth
  exact ⟨φ, hmin ▸ of_decide_eq_true hdep, (computesBool_eq_true_iff φ f).mp hcomp⟩

/-- Minimality of `minDeMorganDepth f`: every `DeMorganFormula n` computing `f` has depth at
least `minDeMorganDepth f`. -/
theorem minDeMorganDepth_le_depth {n : Nat} (f : Assignment n → Bool)
    {φ : DeMorganFormula n} (hev : ∀ x : Assignment n, φ.eval x = f x) :
    minDeMorganDepth f ≤ φ.depth := by
  have hcan : hasDeMorganOfDepth n (2 * n) f = true := by
    dsimp only [hasDeMorganOfDepth]
    refine List.any_eq_true.mpr ⟨canonicalDeMorganFormula f,
      mem_enumDeMorganOfDepth _ (canonicalDeMorganFormula_depth_le f), ?_⟩
    rw [decide_eq_true (canonicalDeMorganFormula_depth_le f), Bool.true_and]
    exact (computesBool_eq_true_iff _ f).mpr (canonicalDeMorganFormula_eval f)
  obtain ⟨d, hd⟩ := find?_range_some_of_ex (fun d => hasDeMorganOfDepth n d f)
    (Nat.lt_succ_self (2 * n)) hcan
  obtain ⟨hdlt, _, hfirst⟩ := find?_range_first hd
  have hmin : minDeMorganDepth f = d := by dsimp only [minDeMorganDepth]; rw [hd]; rfl
  by_cases hbig : 2 * n ≤ φ.depth
  · omega
  · by_contra hlt
    have hlt' : φ.depth < d := by omega
    have htrue : hasDeMorganOfDepth n φ.depth f = true := by
      dsimp only [hasDeMorganOfDepth]
      refine List.any_eq_true.mpr ⟨φ, mem_enumDeMorganOfDepth φ le_rfl, ?_⟩
      rw [decide_eq_true le_rfl, Bool.true_and]
      exact (computesBool_eq_true_iff φ f).mpr hev
    have hfalse := hfirst φ.depth hlt'
    rw [htrue] at hfalse
    cases hfalse

/-- Exact characterization `minDeMorganDepth f ≤ d`. -/
theorem minDeMorganDepth_le_iff {n : Nat} (f : Assignment n → Bool) (d : Nat) :
    minDeMorganDepth f ≤ d ↔ ∃ φ : DeMorganFormula n, φ.depth ≤ d ∧ ∀ x, φ.eval x = f x := by
  constructor
  · intro h
    obtain ⟨φ, hφd, hev⟩ := minDeMorganDepth_achievable f
    exact ⟨φ, Nat.le_trans hφd h, hev⟩
  · rintro ⟨φ, hφd, hev⟩
    exact Nat.le_trans (minDeMorganDepth_le_depth f hev) hφd

/-- Achievability of `minDeMorganLeafSize f`. -/
theorem minDeMorganLeafSize_achievable {n : Nat} (f : Assignment n → Bool) :
    ∃ φ : DeMorganFormula n,
      φ.leafSize ≤ minDeMorganLeafSize f ∧ ∀ x : Assignment n, φ.eval x = f x := by
  have hcan_true : hasDeMorganOfLeafSize n (4 ^ n) f = true := by
    dsimp only [hasDeMorganOfLeafSize]
    refine List.any_eq_true.mpr ⟨canonicalDeMorganFormula f,
      mem_enumDeMorganOfLeafSize _ (canonicalDeMorganFormula_leafSize_le f), ?_⟩
    rw [decide_eq_true (canonicalDeMorganFormula_leafSize_le f), Bool.true_and]
    exact (computesBool_eq_true_iff _ f).mpr (canonicalDeMorganFormula_eval f)
  obtain ⟨s, hs⟩ := find?_range_some_of_ex (fun s => hasDeMorganOfLeafSize n s f)
    (Nat.lt_succ_self (4 ^ n)) hcan_true
  obtain ⟨_, hPs, _⟩ := find?_range_first hs
  have hmin : minDeMorganLeafSize f = s := by
    dsimp only [minDeMorganLeafSize]
    rw [hs]
    rfl
  dsimp only [hasDeMorganOfLeafSize] at hPs
  obtain ⟨φ, _, hboth⟩ := List.any_eq_true.mp hPs
  have ⟨hsz, hcomp⟩ := Bool.and_eq_true_iff.mp hboth
  exact ⟨φ, hmin ▸ of_decide_eq_true hsz, (computesBool_eq_true_iff φ f).mp hcomp⟩

/-- Minimality of `minDeMorganLeafSize f`. -/
theorem minDeMorganLeafSize_le_leafSize {n : Nat} (f : Assignment n → Bool)
    {φ : DeMorganFormula n} (hev : ∀ x : Assignment n, φ.eval x = f x) :
    minDeMorganLeafSize f ≤ φ.leafSize := by
  have hcan : hasDeMorganOfLeafSize n (4 ^ n) f = true := by
    dsimp only [hasDeMorganOfLeafSize]
    refine List.any_eq_true.mpr ⟨canonicalDeMorganFormula f,
      mem_enumDeMorganOfLeafSize _ (canonicalDeMorganFormula_leafSize_le f), ?_⟩
    rw [decide_eq_true (canonicalDeMorganFormula_leafSize_le f), Bool.true_and]
    exact (computesBool_eq_true_iff _ f).mpr (canonicalDeMorganFormula_eval f)
  obtain ⟨s, hs⟩ := find?_range_some_of_ex (fun s => hasDeMorganOfLeafSize n s f)
    (Nat.lt_succ_self (4 ^ n)) hcan
  obtain ⟨hslt, _, hfirst⟩ := find?_range_first hs
  have hmin : minDeMorganLeafSize f = s := by dsimp only [minDeMorganLeafSize]; rw [hs]; rfl
  by_cases hbig : 4 ^ n ≤ φ.leafSize
  · omega
  · by_contra hlt
    have hlt' : φ.leafSize < s := by omega
    have htrue : hasDeMorganOfLeafSize n φ.leafSize f = true := by
      dsimp only [hasDeMorganOfLeafSize]
      refine List.any_eq_true.mpr ⟨φ, mem_enumDeMorganOfLeafSize φ le_rfl, ?_⟩
      rw [decide_eq_true le_rfl, Bool.true_and]
      exact (computesBool_eq_true_iff φ f).mpr hev
    have hfalse := hfirst φ.leafSize hlt'
    rw [htrue] at hfalse
    cases hfalse

/-- Every `f : Assignment n → Bool` satisfies `1 ≤ minDeMorganLeafSize f`. -/
theorem minDeMorganLeafSize_pos {n : Nat} (f : Assignment n → Bool) :
    1 ≤ minDeMorganLeafSize f := by
  obtain ⟨φ, hle, _⟩ := minDeMorganLeafSize_achievable f
  exact Nat.le_trans φ.leafSize_pos hle

/-- Exact characterization `minDeMorganLeafSize f ≤ s`. -/
theorem minDeMorganLeafSize_le_iff {n : Nat} (f : Assignment n → Bool) (s : Nat) :
    minDeMorganLeafSize f ≤ s ↔
      ∃ φ : DeMorganFormula n, φ.leafSize ≤ s ∧ ∀ x, φ.eval x = f x := by
  constructor
  · intro h
    obtain ⟨φ, hφs, hev⟩ := minDeMorganLeafSize_achievable f
    exact ⟨φ, Nat.le_trans hφs h, hev⟩
  · rintro ⟨φ, hφs, hev⟩
    exact Nat.le_trans (minDeMorganLeafSize_le_leafSize f hev) hφs

/-- Leaf size upper-bounds `2 ^ minDeMorganDepth`: `minDeMorganLeafSize f ≤ 2 ^ minDeMorganDepth f`. -/
theorem minDeMorganLeafSize_le_two_pow_depth {n : Nat} (f : Assignment n → Bool) :
    minDeMorganLeafSize f ≤ 2 ^ minDeMorganDepth f := by
  obtain ⟨φ, hdep, hev⟩ := minDeMorganDepth_achievable f
  exact Nat.le_trans (minDeMorganLeafSize_le_leafSize f hev)
    (Nat.le_trans φ.leafSize_le_two_pow_depth (Nat.pow_le_pow_right (by omega) hdep))

/-! ## Section 2: Deterministic Communication Protocols & Non-Monotone KW Duality -/

/-- General deterministic binary communication protocol tree between Alice (`X`) and Bob (`Y`)
producing an answer in `Out` at each leaf. -/
inductive CommProtocol (X Y Out : Type) where
  | leaf (out : Out)
  | alice (bit : X → Bool) (onFalse onTrue : CommProtocol X Y Out)
  | bob (bit : Y → Bool) (onFalse onTrue : CommProtocol X Y Out)

/-- Execute a `CommProtocol X Y Out` on inputs `(x, y)`. -/
def CommProtocol.run {X Y Out : Type} : CommProtocol X Y Out → X → Y → Out
  | .leaf out, _, _ => out
  | .alice bit onF onT, x, y => if bit x then onT.run x y else onF.run x y
  | .bob bit onF onT, x, y => if bit y then onT.run x y else onF.run x y

/-- Worst-case communication depth (bits exchanged) of a `CommProtocol`. -/
def CommProtocol.depth {X Y Out : Type} : CommProtocol X Y Out → Nat
  | .leaf _ => 0
  | .alice _ onF onT => max onF.depth onT.depth + 1
  | .bob _ onF onT => max onF.depth onT.depth + 1

/-- Total number of leaves in a `CommProtocol` tree. -/
def CommProtocol.leafCount {X Y Out : Type} : CommProtocol X Y Out → Nat
  | .leaf _ => 1
  | .alice _ onF onT => onF.leafCount + onT.leafCount
  | .bob _ onF onT => onF.leafCount + onT.leafCount

/-- Every `CommProtocol` has positive `leafCount` (`1 ≤ π.leafCount`). -/
theorem CommProtocol.leafCount_pos {X Y Out : Type} :
    ∀ π : CommProtocol X Y Out, 1 ≤ π.leafCount
  | .leaf _ => le_rfl
  | .alice _ onF onT => by
      have h1 := onF.leafCount_pos
      have h2 := onT.leafCount_pos
      dsimp only [CommProtocol.leafCount]
      omega
  | .bob _ onF onT => by
      have h1 := onF.leafCount_pos
      have h2 := onT.leafCount_pos
      dsimp only [CommProtocol.leafCount]
      omega

/-- Every `CommProtocol` of depth `d` has at most `2 ^ d` leaves. -/
theorem CommProtocol.leafCount_le_two_pow_depth {X Y Out : Type} :
    ∀ π : CommProtocol X Y Out, π.leafCount ≤ 2 ^ π.depth
  | .leaf _ => Nat.le_refl 1
  | .alice _ onF onT => by
      have hF := onF.leafCount_le_two_pow_depth
      have hT := onT.leafCount_le_two_pow_depth
      have h1 : 2 ^ onF.depth ≤ 2 ^ max onF.depth onT.depth :=
        Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
      have h2 : 2 ^ onT.depth ≤ 2 ^ max onF.depth onT.depth :=
        Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
      dsimp only [CommProtocol.leafCount, CommProtocol.depth]
      rw [Nat.pow_succ, Nat.mul_two]
      omega
  | .bob _ onF onT => by
      have hF := onF.leafCount_le_two_pow_depth
      have hT := onT.leafCount_le_two_pow_depth
      have h1 : 2 ^ onF.depth ≤ 2 ^ max onF.depth onT.depth :=
        Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
      have h2 : 2 ^ onT.depth ≤ 2 ^ max onF.depth onT.depth :=
        Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
      dsimp only [CommProtocol.leafCount, CommProtocol.depth]
      rw [Nat.pow_succ, Nat.mul_two]
      omega

/-- A protocol `π` solves search relation `R : X → Y → Out → Prop` on domain `Dom : X → Y → Prop`
if every valid input pair `(x, y)` outputs a valid answer `R x y (π.run x y)`. -/
def CommProtocol.SolvesRel {X Y Out : Type} (π : CommProtocol X Y Out)
    (Dom : X → Y → Prop) (R : X → Y → Out → Prop) : Prop :=
  ∀ x y, Dom x y → R x y (π.run x y)

/-- Non-monotone Karchmer–Wigderson relation `KW(f)` on `x ∈ f⁻¹(1)`, `y ∈ f⁻¹(0)`:
output `i : Fin n` with `x i ≠ y i`. -/
def kwRel {n : Nat} (f : Assignment n → Bool)
    (x y : Assignment n) (i : Fin n) : Prop :=
  f x = true ∧ f y = false ∧ x i ≠ y i

/-- Rectangle correctness for non-monotone Karchmer–Wigderson protocols: on all `x ∈ X` and
`y ∈ Y`, `π.run x y` outputs `i` with `x i ≠ y i`. -/
def SolvesKWRect {n : Nat} (π : CommProtocol (Assignment n) (Assignment n) (Fin n))
    (X Y : Assignment n → Bool) : Prop :=
  ∀ x y : Assignment n, X x = true → Y y = true → x (π.run x y) ≠ y (π.run x y)

/-- A protocol `π` solves the non-monotone Karchmer–Wigderson game `KW(f)` if it solves
`SolvesKWRect f (fun y => !f y)`. -/
def SolvesKW {n : Nat} (π : CommProtocol (Assignment n) (Assignment n) (Fin n))
    (f : Assignment n → Bool) : Prop :=
  SolvesKWRect π f (fun y => !f y)

/-- Equivalent `SolvesRel` formulation of `SolvesKW`. -/
theorem solvesKW_iff_solvesRel {n : Nat}
    (π : CommProtocol (Assignment n) (Assignment n) (Fin n)) (f : Assignment n → Bool) :
    SolvesKW π f ↔
      π.SolvesRel (fun x y => f x = true ∧ f y = false) (kwRel f) := by
  constructor
  · intro h x y ⟨hx, hy⟩
    refine ⟨hx, hy, h x y hx (by simp [hy])⟩
  · intro h x y hx hy
    have hy' : f y = false := by cases hfy : f y <;> simp_all
    exact (h x y ⟨hx, hy'⟩).2.2

/-- Compile a `DeMorganFormula n` into a `CommProtocol` solving `KW(φ.eval)` of the exact same
depth and leaf count (assuming `0 < n`). -/
def deMorganToKW {n : Nat} (hn : 0 < n) :
    DeMorganFormula n → CommProtocol (Assignment n) (Assignment n) (Fin n)
  | .const _ => .leaf ⟨0, hn⟩
  | .atom v _ => .leaf v
  | .or l r => .alice (fun x => l.eval x) (deMorganToKW hn r) (deMorganToKW hn l)
  | .and l r => .bob (fun y => l.eval y) (deMorganToKW hn l) (deMorganToKW hn r)

/-- Exact depth preservation for `deMorganToKW`. -/
theorem deMorganToKW_depth {n : Nat} (hn : 0 < n) (φ : DeMorganFormula n) :
    (deMorganToKW hn φ).depth = φ.depth := by
  induction φ with
  | const _ => rfl
  | atom _ _ => rfl
  | and l r ihl ihr => simp [deMorganToKW, CommProtocol.depth, DeMorganFormula.depth, ihl, ihr]
  | or l r ihl ihr =>
      simp [deMorganToKW, CommProtocol.depth, DeMorganFormula.depth, ihl, ihr, Nat.max_comm]

/-- Exact leaf-count preservation for `deMorganToKW`. -/
theorem deMorganToKW_leafCount {n : Nat} (hn : 0 < n) (φ : DeMorganFormula n) :
    (deMorganToKW hn φ).leafCount = φ.leafSize := by
  induction φ with
  | const _ => rfl
  | atom _ _ => rfl
  | and l r ihl ihr =>
      simp [deMorganToKW, CommProtocol.leafCount, DeMorganFormula.leafSize, ihl, ihr]
  | or l r ihl ihr =>
      simp [deMorganToKW, CommProtocol.leafCount, DeMorganFormula.leafSize, ihl, ihr, Nat.add_comm]

/-- Correctness of `deMorganToKW`: `(deMorganToKW hn φ)` solves `KW(φ.eval)`. -/
theorem deMorganToKW_solves {n : Nat} (hn : 0 < n) (φ : DeMorganFormula n) :
    SolvesKW (deMorganToKW hn φ) φ.eval := by
  induction φ with
  | const b =>
      intro x y hx hy
      dsimp only [DeMorganFormula.eval] at hx hy
      rw [hx] at hy
      cases hy
  | atom v pos =>
      intro x y hx hy
      dsimp only [DeMorganFormula.eval, deMorganToKW, CommProtocol.run] at hx hy ⊢
      have hyf : (y v == pos) = false := by cases h : (y v == pos) <;> simp_all
      intro heq
      rw [heq, hyf] at hx
      cases hx
  | or l r ihl ihr =>
      intro x y hx hy
      have hy' : (l.eval y || r.eval y) = false := by
        dsimp only [DeMorganFormula.eval] at hy
        cases h : (l.eval y || r.eval y) with
        | false => rfl
        | true => rw [h] at hy; cases hy
      have ⟨hly, hry⟩ := Bool.or_eq_false_iff.mp hy'
      dsimp only [deMorganToKW, CommProtocol.run]
      by_cases hlx : l.eval x = true
      · simp only [hlx, ↓reduceIte]
        exact ihl x y hlx (by dsimp only; rw [hly]; rfl)
      · have hlxf : l.eval x = false := Bool.eq_false_iff.mpr hlx
        simp only [hlxf, Bool.false_eq_true, ↓reduceIte]
        dsimp only [DeMorganFormula.eval] at hx
        rw [hlxf, Bool.false_or] at hx
        exact ihr x y hx (by dsimp only; rw [hry]; rfl)
  | and l r ihl ihr =>
      intro x y hx hy
      have ⟨hlx, hrx⟩ := Bool.and_eq_true_iff.mp hx
      have hy' : (l.eval y && r.eval y) = false := by
        dsimp only [DeMorganFormula.eval] at hy
        cases h : (l.eval y && r.eval y) with
        | false => rfl
        | true => rw [h] at hy; cases hy
      dsimp only [deMorganToKW, CommProtocol.run]
      by_cases hly : l.eval y = true
      · simp only [hly, ↓reduceIte]
        rw [hly, Bool.true_and] at hy'
        exact ihr x y hrx (by dsimp only; rw [hy']; rfl)
      · have hlyf : l.eval y = false := Bool.eq_false_iff.mpr hly
        simp only [hlyf, Bool.false_eq_true, ↓reduceIte]
        exact ihl x y hlx (by dsimp only; rw [hlyf]; rfl)

private def firstTrueAssignment? {n : Nat} (P : Assignment n → Bool) : Option (Assignment n) :=
  (allAssignments n).find? P

private theorem firstTrueAssignment?_none {n : Nat} {P : Assignment n → Bool}
    (h : firstTrueAssignment? P = none) (x : Assignment n) : P x = false :=
  Bool.eq_false_iff.mpr (List.find?_eq_none.mp h x (mem_allAssignments x))

private theorem firstTrueAssignment?_some {n : Nat} {P : Assignment n → Bool}
    {x₀ : Assignment n} (h : firstTrueAssignment? P = some x₀) : P x₀ = true :=
  List.find?_some h

/-- Choice-free compilation from any `CommProtocol` solving `SolvesKWRect π X Y` into a
separating `DeMorganFormula n` of at most the same depth and leaf size. -/
def kwToDeMorgan {n : Nat} :
    (Assignment n → Bool) → (Assignment n → Bool) →
    CommProtocol (Assignment n) (Assignment n) (Fin n) → DeMorganFormula n
  | X, Y, .leaf i =>
      match firstTrueAssignment? X with
      | none => .const false
      | some x₀ =>
          match firstTrueAssignment? Y with
          | none => .const true
          | some _ => .atom i (x₀ i)
  | X, Y, .alice bit onF onT =>
      .or (kwToDeMorgan (fun x => X x && !bit x) Y onF)
          (kwToDeMorgan (fun x => X x && bit x) Y onT)
  | X, Y, .bob bit onF onT =>
      .and (kwToDeMorgan X (fun y => Y y && !bit y) onF)
           (kwToDeMorgan X (fun y => Y y && bit y) onT)

/-- Depth preservation for `kwToDeMorgan`: `(kwToDeMorgan X Y π).depth ≤ π.depth`. -/
theorem kwToDeMorgan_depth {n : Nat} (π : CommProtocol (Assignment n) (Assignment n) (Fin n)) :
    ∀ X Y : Assignment n → Bool, (kwToDeMorgan X Y π).depth ≤ π.depth := by
  induction π with
  | leaf i =>
      intro X Y
      dsimp only [kwToDeMorgan, CommProtocol.depth]
      cases firstTrueAssignment? X with
      | none => exact Nat.le_refl 0
      | some _ =>
          cases firstTrueAssignment? Y <;> exact Nat.le_refl 0
  | alice bit onF onT ihF ihT =>
      intro X Y
      dsimp only [kwToDeMorgan, DeMorganFormula.depth, CommProtocol.depth]
      have h1 := ihF (fun x => X x && !bit x) Y
      have h2 := ihT (fun x => X x && bit x) Y
      omega
  | bob bit onF onT ihF ihT =>
      intro X Y
      dsimp only [kwToDeMorgan, DeMorganFormula.depth, CommProtocol.depth]
      have h1 := ihF X (fun y => Y y && !bit y)
      have h2 := ihT X (fun y => Y y && bit y)
      omega

/-- Leaf-size preservation for `kwToDeMorgan`: `(kwToDeMorgan X Y π).leafSize ≤ π.leafCount`. -/
theorem kwToDeMorgan_leafSize {n : Nat} (π : CommProtocol (Assignment n) (Assignment n) (Fin n)) :
    ∀ X Y : Assignment n → Bool, (kwToDeMorgan X Y π).leafSize ≤ π.leafCount := by
  induction π with
  | leaf i =>
      intro X Y
      dsimp only [kwToDeMorgan, CommProtocol.leafCount]
      cases firstTrueAssignment? X with
      | none => exact Nat.le_refl 1
      | some _ =>
          cases firstTrueAssignment? Y <;> exact Nat.le_refl 1
  | alice bit onF onT ihF ihT =>
      intro X Y
      dsimp only [kwToDeMorgan, DeMorganFormula.leafSize, CommProtocol.leafCount]
      exact Nat.add_le_add (ihF _ Y) (ihT _ Y)
  | bob bit onF onT ihF ihT =>
      intro X Y
      dsimp only [kwToDeMorgan, DeMorganFormula.leafSize, CommProtocol.leafCount]
      exact Nat.add_le_add (ihF X _) (ihT X _)

/-- Separation soundness of `kwToDeMorgan`: if `SolvesKWRect π X Y`, then `kwToDeMorgan X Y π`
evaluates to `true` on `X` and `false` on `Y`. -/
theorem kwToDeMorgan_separates {n : Nat} (π : CommProtocol (Assignment n) (Assignment n) (Fin n)) :
    ∀ (X Y : Assignment n → Bool), SolvesKWRect π X Y →
      (∀ x : Assignment n, X x = true → (kwToDeMorgan X Y π).eval x = true) ∧
      (∀ y : Assignment n, Y y = true → (kwToDeMorgan X Y π).eval y = false) := by
  induction π with
  | leaf i =>
      intro X Y hsol
      dsimp only [kwToDeMorgan]
      cases hX : firstTrueAssignment? X with
      | none =>
          refine ⟨fun x hx => ?_, fun _ _ => rfl⟩
          have hf := firstTrueAssignment?_none hX x
          rw [hx] at hf
          cases hf
      | some x₀ =>
          have hx₀ := firstTrueAssignment?_some hX
          cases hY : firstTrueAssignment? Y with
          | none =>
              refine ⟨fun _ _ => rfl, fun y hy => ?_⟩
              have hf := firstTrueAssignment?_none hY y
              rw [hy] at hf
              cases hf
          | some y₀ =>
              have hy₀ := firstTrueAssignment?_some hY
              have hxy0 : x₀ i ≠ y₀ i := hsol x₀ y₀ hx₀ hy₀
              refine ⟨fun x hx => ?_, fun y hy => ?_⟩
              · dsimp only [DeMorganFormula.eval]
                have hxy : x i ≠ y₀ i := hsol x y₀ hx hy₀
                have heq : x i = x₀ i := by
                  cases hx' : x i <;> cases hx0' : x₀ i <;> cases hy0' : y₀ i <;> simp_all
                exact beq_iff_eq.mpr heq
              · dsimp only [DeMorganFormula.eval]
                have hxy : x₀ i ≠ y i := hsol x₀ y hx₀ hy
                exact beq_false_of_ne hxy.symm
  | alice bit onF onT ihF ihT =>
      intro X Y hsol
      have hsolF : SolvesKWRect onF (fun x => X x && !bit x) Y := by
        intro x y hx hy
        have ⟨hXx, hbx⟩ := Bool.and_eq_true_iff.mp hx
        have hbf : bit x = false := by cases h : bit x <;> simp_all
        have h := hsol x y hXx hy
        simpa only [CommProtocol.run, hbf, Bool.false_eq_true, ↓reduceIte] using h
      have hsolT : SolvesKWRect onT (fun x => X x && bit x) Y := by
        intro x y hx hy
        have ⟨hXx, hbx⟩ := Bool.and_eq_true_iff.mp hx
        have h := hsol x y hXx hy
        simpa only [CommProtocol.run, hbx, ↓reduceIte] using h
      obtain ⟨hFx, hFy⟩ := ihF _ Y hsolF
      obtain ⟨hTx, hTy⟩ := ihT _ Y hsolT
      refine ⟨fun x hx => ?_, fun y hy => ?_⟩
      · dsimp only [kwToDeMorgan, DeMorganFormula.eval]
        cases hbx : bit x with
        | false =>
            have h1 := hFx x (by rw [hx, hbx]; rfl)
            rw [h1]
            rfl
        | true =>
            have h2 := hTx x (by rw [hx, hbx]; rfl)
            rw [h2]
            exact Bool.or_true _
      · dsimp only [kwToDeMorgan, DeMorganFormula.eval]
        rw [hFy y hy, hTy y hy]
        rfl
  | bob bit onF onT ihF ihT =>
      intro X Y hsol
      have hsolF : SolvesKWRect onF X (fun y => Y y && !bit y) := by
        intro x y hx hy
        have ⟨hYy, hby⟩ := Bool.and_eq_true_iff.mp hy
        have hbf : bit y = false := by cases h : bit y <;> simp_all
        have h := hsol x y hx hYy
        simpa only [CommProtocol.run, hbf, Bool.false_eq_true, ↓reduceIte] using h
      have hsolT : SolvesKWRect onT X (fun y => Y y && bit y) := by
        intro x y hx hy
        have ⟨hYy, hby⟩ := Bool.and_eq_true_iff.mp hy
        have h := hsol x y hx hYy
        simpa only [CommProtocol.run, hby, ↓reduceIte] using h
      obtain ⟨hFx, hFy⟩ := ihF X _ hsolF
      obtain ⟨hTx, hTy⟩ := ihT X _ hsolT
      refine ⟨fun x hx => ?_, fun y hy => ?_⟩
      · dsimp only [kwToDeMorgan, DeMorganFormula.eval]
        rw [hFx x hx, hTx x hx]
        rfl
      · dsimp only [kwToDeMorgan, DeMorganFormula.eval]
        cases hby : bit y with
        | false =>
            have h1 := hFy y (by rw [hy, hby]; rfl)
            rw [h1]
            rfl
        | true =>
            have h2 := hTy y (by rw [hy, hby]; rfl)
            rw [h2]
            exact Bool.and_false _

/-- **Karchmer–Wigderson (1988) Non-Monotone Depth Equivalence Theorem (`100%` choice-free):**
For `0 < n`, `f : Assignment n → Bool`, and depth bound `d`, there is a `CommProtocol` of
depth `≤ d` solving `KW(f)` iff there is a `DeMorganFormula n` of depth `≤ d` computing `f`. -/
theorem kw_nonmonotone_depth_iff {n : Nat} (hn : 0 < n) (f : Assignment n → Bool) (d : Nat) :
    (∃ π : CommProtocol (Assignment n) (Assignment n) (Fin n),
      π.depth ≤ d ∧ SolvesKW π f) ↔
    (∃ φ : DeMorganFormula n, φ.depth ≤ d ∧ ∀ x : Assignment n, φ.eval x = f x) := by
  constructor
  · rintro ⟨π, hdepth, hsol⟩
    refine ⟨kwToDeMorgan f (fun y => !f y) π,
      Nat.le_trans (kwToDeMorgan_depth π _ _) hdepth, fun x => ?_⟩
    obtain ⟨hx, hy⟩ := kwToDeMorgan_separates π f (fun y => !f y) hsol
    cases hfx : f x with
    | true => exact hx x hfx
    | false => exact hy x (by rw [hfx]; rfl)
  · rintro ⟨φ, hdepth, hev⟩
    refine ⟨deMorganToKW hn φ, by rw [deMorganToKW_depth]; exact hdepth, ?_⟩
    intro x y hx hy
    have hfx : φ.eval x = true := by rw [hev x]; exact hx
    have hfy : (!φ.eval y) = true := by dsimp only at hy; rw [hev y]; exact hy
    exact deMorganToKW_solves hn φ x y hfx hfy

/-- **Karchmer–Wigderson (1988) Non-Monotone Formula-Size / Protocol-Leaves Equivalence:**
There is a `CommProtocol` with `≤ s` leaves solving `KW(f)` iff there is a `DeMorganFormula n`
with `leafSize ≤ s` computing `f`. -/
theorem kw_nonmonotone_leafCount_iff {n : Nat} (hn : 0 < n) (f : Assignment n → Bool) (s : Nat) :
    (∃ π : CommProtocol (Assignment n) (Assignment n) (Fin n),
      π.leafCount ≤ s ∧ SolvesKW π f) ↔
    (∃ φ : DeMorganFormula n, φ.leafSize ≤ s ∧ ∀ x : Assignment n, φ.eval x = f x) := by
  constructor
  · rintro ⟨π, hcnt, hsol⟩
    refine ⟨kwToDeMorgan f (fun y => !f y) π,
      Nat.le_trans (kwToDeMorgan_leafSize π _ _) hcnt, fun x => ?_⟩
    obtain ⟨hx, hy⟩ := kwToDeMorgan_separates π f (fun y => !f y) hsol
    cases hfx : f x with
    | true => exact hx x hfx
    | false => exact hy x (by rw [hfx]; rfl)
  · rintro ⟨φ, hsz, hev⟩
    refine ⟨deMorganToKW hn φ, by rw [deMorganToKW_leafCount]; exact hsz, ?_⟩
    intro x y hx hy
    have hfx : φ.eval x = true := by rw [hev x]; exact hx
    have hfy : (!φ.eval y) = true := by dsimp only at hy; rw [hev y]; exact hy
    exact deMorganToKW_solves hn φ x y hfx hfy

/-- Exact `minDeMorganDepth` optimality equivalence with `CommProtocol.depth` on `KW(f)`. -/
theorem kw_min_depth_eq_deMorganDepth {n : Nat} (hn : 0 < n) (f : Assignment n → Bool) :
    (∃ π : CommProtocol (Assignment n) (Assignment n) (Fin n),
      π.depth ≤ minDeMorganDepth f ∧ SolvesKW π f) ∧
    (∀ π : CommProtocol (Assignment n) (Assignment n) (Fin n),
      SolvesKW π f → minDeMorganDepth f ≤ π.depth) := by
  constructor
  · exact (kw_nonmonotone_depth_iff hn f (minDeMorganDepth f)).mpr (minDeMorganDepth_achievable f)
  · intro π hsol
    obtain ⟨φ, hφd, hev⟩ :=
      (kw_nonmonotone_depth_iff hn f π.depth).mp ⟨π, le_rfl, hsol⟩
    exact Nat.le_trans (minDeMorganDepth_le_depth f hev) hφd

/-- Exact `minDeMorganLeafSize` optimality equivalence with `CommProtocol.leafCount` on `KW(f)`. -/
theorem kw_min_leafCount_eq_deMorganLeafSize {n : Nat} (hn : 0 < n) (f : Assignment n → Bool) :
    (∃ π : CommProtocol (Assignment n) (Assignment n) (Fin n),
      π.leafCount ≤ minDeMorganLeafSize f ∧ SolvesKW π f) ∧
    (∀ π : CommProtocol (Assignment n) (Assignment n) (Fin n),
      SolvesKW π f → minDeMorganLeafSize f ≤ π.leafCount) := by
  constructor
  · exact (kw_nonmonotone_leafCount_iff hn f (minDeMorganLeafSize f)).mpr
      (minDeMorganLeafSize_achievable f)
  · intro π hsol
    obtain ⟨φ, hφs, hev⟩ :=
      (kw_nonmonotone_leafCount_iff hn f π.leafCount).mp ⟨π, le_rfl, hsol⟩
    exact Nat.le_trans (minDeMorganLeafSize_le_leafSize f hev) hφs

/-! ## Section 3: `NC¹` and Spira (1971) Formula-Balancing Bridges -/

/-- Push negations to leaves inside an `NC1Formula` with polarity `pol : Bool` over `n` inputs,
returning a `DeMorganFormula n`. -/
def nc1ToDeMorganAux (n : Nat) : Bool → NC1Formula → DeMorganFormula n
  | pol, .const b => .const (if pol then b else !b)
  | pol, .input idx =>
      if h : idx < n then .atom ⟨idx, h⟩ pol else .const (!pol)
  | pol, .neg f => nc1ToDeMorganAux n (!pol) f
  | true, .and f₁ f₂ => .and (nc1ToDeMorganAux n true f₁) (nc1ToDeMorganAux n true f₂)
  | false, .and f₁ f₂ => .or (nc1ToDeMorganAux n false f₁) (nc1ToDeMorganAux n false f₂)
  | true, .or f₁ f₂ => .or (nc1ToDeMorganAux n true f₁) (nc1ToDeMorganAux n true f₂)
  | false, .or f₁ f₂ => .and (nc1ToDeMorganAux n false f₁) (nc1ToDeMorganAux n false f₂)

/-- Translate a well-formed `NC1Formula` over `n` variables into a `DeMorganFormula n`. -/
def nc1ToDeMorgan (n : Nat) (f : NC1Formula) : DeMorganFormula n :=
  nc1ToDeMorganAux n true f

private theorem nc1ToDeMorganAux_eval (n : Nat) (x : Word) (hx : x.length = n) :
    ∀ (pol : Bool) (f : NC1Formula), f.WellFormed n →
      (nc1ToDeMorganAux n pol f).eval (wordAssignment x) =
        if pol then f.eval x else !(f.eval x)
  | pol, .const b, _ => by
      cases pol <;> rfl
  | pol, .input idx, hwf => by
      have hlt : idx < n := of_decide_eq_true hwf
      have hxidx : idx < x.length := hx ▸ hlt
      simp only [nc1ToDeMorganAux, hlt, ↓reduceDIte, DeMorganFormula.eval, NC1Formula.eval,
        wordAssignment, PNP.OracleCircuit.lookup, List.getElem?_eq_getElem hxidx, Option.getD_some]
      cases x[idx] <;> cases pol <;> simp
  | pol, .neg f, hwf => by
      have ih := nc1ToDeMorganAux_eval n x hx (!pol) f hwf
      dsimp only [nc1ToDeMorganAux, NC1Formula.eval]
      rw [ih]
      cases pol <;> simp
  | pol, .and f₁ f₂, hwf => by
      have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hwf
      have ih1 := nc1ToDeMorganAux_eval n x hx pol f₁ h1
      have ih2 := nc1ToDeMorganAux_eval n x hx pol f₂ h2
      cases pol <;>
        simp [nc1ToDeMorganAux, DeMorganFormula.eval, NC1Formula.eval, ih1, ih2, Bool.not_and]
  | pol, .or f₁ f₂, hwf => by
      have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hwf
      have ih1 := nc1ToDeMorganAux_eval n x hx pol f₁ h1
      have ih2 := nc1ToDeMorganAux_eval n x hx pol f₂ h2
      cases pol <;>
        simp [nc1ToDeMorganAux, DeMorganFormula.eval, NC1Formula.eval, ih1, ih2, Bool.not_or]

/-- `nc1ToDeMorgan` preserves semantics on every `n`-bit word `x`. -/
theorem nc1ToDeMorgan_eval {n : Nat} (f : NC1Formula) (hwf : f.WellFormed n)
    (x : Word) (hx : x.length = n) :
    (nc1ToDeMorgan n f).eval (wordAssignment x) = f.eval x :=
  nc1ToDeMorganAux_eval n x hx true f hwf

private theorem nc1ToDeMorganAux_depth (n : Nat) :
    ∀ (pol : Bool) (f : NC1Formula), (nc1ToDeMorganAux n pol f).depth ≤ f.depth
  | _, .const _ => Nat.zero_le _
  | _, .input _ => by
      dsimp only [nc1ToDeMorganAux]
      split_ifs <;> exact Nat.zero_le _
  | pol, .neg f => nc1ToDeMorganAux_depth n (!pol) f
  | pol, .and f₁ f₂ => by
      have h1 := nc1ToDeMorganAux_depth n pol f₁
      have h2 := nc1ToDeMorganAux_depth n pol f₂
      cases pol <;> dsimp only [nc1ToDeMorganAux, DeMorganFormula.depth, NC1Formula.depth] <;> omega
  | pol, .or f₁ f₂ => by
      have h1 := nc1ToDeMorganAux_depth n pol f₁
      have h2 := nc1ToDeMorganAux_depth n pol f₂
      cases pol <;> dsimp only [nc1ToDeMorganAux, DeMorganFormula.depth, NC1Formula.depth] <;> omega

/-- `nc1ToDeMorgan` preserves depth (`≤ f.depth`). -/
theorem nc1ToDeMorgan_depth {n : Nat} (f : NC1Formula) :
    (nc1ToDeMorgan n f).depth ≤ f.depth :=
  nc1ToDeMorganAux_depth n true f

private theorem nc1ToDeMorganAux_leafSize (n : Nat) :
    ∀ (pol : Bool) (f : NC1Formula), (nc1ToDeMorganAux n pol f).leafSize ≤ f.size
  | _, .const _ => Nat.le_refl 1
  | _, .input _ => by
      dsimp only [nc1ToDeMorganAux]
      split_ifs <;> exact Nat.le_refl 1
  | pol, .neg f =>
      Nat.le_trans (nc1ToDeMorganAux_leafSize n (!pol) f) (by simp [NC1Formula.size])
  | pol, .and f₁ f₂ => by
      have h1 := nc1ToDeMorganAux_leafSize n pol f₁
      have h2 := nc1ToDeMorganAux_leafSize n pol f₂
      cases pol <;>
        dsimp only [nc1ToDeMorganAux, DeMorganFormula.leafSize, NC1Formula.size] <;> omega
  | pol, .or f₁ f₂ => by
      have h1 := nc1ToDeMorganAux_leafSize n pol f₁
      have h2 := nc1ToDeMorganAux_leafSize n pol f₂
      cases pol <;>
        dsimp only [nc1ToDeMorganAux, DeMorganFormula.leafSize, NC1Formula.size] <;> omega

/-- `nc1ToDeMorgan` has leaf size at most `f.size`. -/
theorem nc1ToDeMorgan_leafSize {n : Nat} (f : NC1Formula) :
    (nc1ToDeMorgan n f).leafSize ≤ f.size :=
  nc1ToDeMorganAux_leafSize n true f

/-- Compile a `DeMorganFormula n` back to an `NC1Formula`. -/
def deMorganToNC1 {n : Nat} : DeMorganFormula n → NC1Formula
  | .const b => .const b
  | .atom v true => .input v.val
  | .atom v false => .neg (.input v.val)
  | .and l r => .and (deMorganToNC1 l) (deMorganToNC1 r)
  | .or l r => .or (deMorganToNC1 l) (deMorganToNC1 r)

/-- Well-formedness of `deMorganToNC1 φ`. -/
theorem deMorganToNC1_wellFormed {n : Nat} :
    ∀ φ : DeMorganFormula n, (deMorganToNC1 φ).WellFormed n
  | .const _ => rfl
  | .atom v true => decide_eq_true v.isLt
  | .atom v false => decide_eq_true v.isLt
  | .and l r => by
      dsimp only [deMorganToNC1, NC1Formula.WellFormed, NC1Formula.valid]
      rw [deMorganToNC1_wellFormed l, deMorganToNC1_wellFormed r]
      rfl
  | .or l r => by
      dsimp only [deMorganToNC1, NC1Formula.WellFormed, NC1Formula.valid]
      rw [deMorganToNC1_wellFormed l, deMorganToNC1_wellFormed r]
      rfl

/-- Semantic equivalence of `deMorganToNC1`. -/
theorem deMorganToNC1_eval {n : Nat} (φ : DeMorganFormula n) (x : Word) (hx : x.length = n) :
    (deMorganToNC1 φ).eval x = φ.eval (wordAssignment x) := by
  induction φ with
  | const _ => rfl
  | atom v pos =>
      have hlt : v.val < x.length := hx ▸ v.isLt
      cases pos
      · simp [deMorganToNC1, NC1Formula.eval, DeMorganFormula.eval, wordAssignment,
          PNP.OracleCircuit.lookup, List.getElem?_eq_getElem hlt]
      · simp [deMorganToNC1, NC1Formula.eval, DeMorganFormula.eval, wordAssignment,
          PNP.OracleCircuit.lookup, List.getElem?_eq_getElem hlt]
  | and l r ihl ihr => simp [deMorganToNC1, NC1Formula.eval, DeMorganFormula.eval, ihl, ihr]
  | or l r ihl ihr => simp [deMorganToNC1, NC1Formula.eval, DeMorganFormula.eval, ihl, ihr]

/-- Exact depth preservation for `deMorganToNC1`. -/
theorem deMorganToNC1_depth {n : Nat} :
    ∀ φ : DeMorganFormula n, (deMorganToNC1 φ).depth = φ.depth
  | .const _ => rfl
  | .atom _ true => rfl
  | .atom _ false => rfl
  | .and l r => by
      dsimp only [deMorganToNC1, NC1Formula.depth, DeMorganFormula.depth]
      rw [deMorganToNC1_depth l, deMorganToNC1_depth r, Nat.add_comm]
  | .or l r => by
      dsimp only [deMorganToNC1, NC1Formula.depth, DeMorganFormula.depth]
      rw [deMorganToNC1_depth l, deMorganToNC1_depth r, Nat.add_comm]

private theorem deMorganToNC1_size_succ_le {n : Nat} :
    ∀ φ : DeMorganFormula n, (deMorganToNC1 φ).size + 1 ≤ 3 * φ.leafSize
  | .const _ => by simp [deMorganToNC1, NC1Formula.size, DeMorganFormula.leafSize]
  | .atom _ true => by simp [deMorganToNC1, NC1Formula.size, DeMorganFormula.leafSize]
  | .atom _ false => by simp [deMorganToNC1, NC1Formula.size, DeMorganFormula.leafSize]
  | .and l r => by
      have hl := deMorganToNC1_size_succ_le l
      have hr := deMorganToNC1_size_succ_le r
      dsimp only [deMorganToNC1, NC1Formula.size, DeMorganFormula.leafSize]
      omega
  | .or l r => by
      have hl := deMorganToNC1_size_succ_le l
      have hr := deMorganToNC1_size_succ_le r
      dsimp only [deMorganToNC1, NC1Formula.size, DeMorganFormula.leafSize]
      omega

/-- Size bound for `deMorganToNC1`: `(deMorganToNC1 φ).size ≤ 3 * φ.leafSize`. -/
theorem deMorganToNC1_size_le {n : Nat} (φ : DeMorganFormula n) :
    (deMorganToNC1 φ).size ≤ 3 * φ.leafSize :=
  Nat.le_trans (Nat.le_succ _) (deMorganToNC1_size_succ_le φ)

/-- Every `InNC1 L` language has `O(log n)` De Morgan formula depth at every input length `n`. -/
theorem inNC1_implies_deMorgan_log_depth {L : Word → Bool} (hNC1 : InNC1 L) :
    ∃ (c d : Nat), ∀ (n : Nat),
      ∃ φ : DeMorganFormula n,
        φ.depth ≤ c * Nat.log2 (n + 2) + d ∧
        ∀ x : Word, x.length = n → φ.eval (wordAssignment x) = L x := by
  obtain ⟨c, d, _, _, F, hwf, hdep, _, hev⟩ := hNC1
  refine ⟨c, d, fun n => ⟨nc1ToDeMorgan n (F n),
    Nat.le_trans (nc1ToDeMorgan_depth (F n)) (hdep n), fun x hx => ?_⟩⟩
  rw [nc1ToDeMorgan_eval (F n) (hwf n) x hx]
  exact hev n x ((mem_wordsOfLen_iff n x).mpr hx)

/-- Embed `DeMorganFormula n` into `FregeTreeAndDepth.BForm` for Spira formula balancing. -/
def deMorganToBForm {n : Nat} : DeMorganFormula n → BForm
  | .const false => .bot
  | .const true => .top
  | .atom v true => .var v.val
  | .atom v false => .neg (.var v.val)
  | .and l r => .and (deMorganToBForm l) (deMorganToBForm r)
  | .or l r => .or (deMorganToBForm l) (deMorganToBForm r)

/-- Evaluation equivalence for `deMorganToBForm`. -/
theorem deMorganToBForm_eval {n : Nat} (φ : DeMorganFormula n) (x : Assignment n) :
    (deMorganToBForm φ).bEval (fun k => if hk : k < n then x ⟨k, hk⟩ else false) = φ.eval x := by
  induction φ with
  | const b => cases b <;> rfl
  | atom v pos =>
      cases pos
      · simp [deMorganToBForm, BForm.bEval, DeMorganFormula.eval, v.isLt]
      · simp [deMorganToBForm, BForm.bEval, DeMorganFormula.eval, v.isLt]
  | and l r ihl ihr => simp [deMorganToBForm, BForm.bEval, DeMorganFormula.eval, ihl, ihr]
  | or l r ihl ihr => simp [deMorganToBForm, BForm.bEval, DeMorganFormula.eval, ihl, ihr]

private theorem deMorganToBForm_bSize_succ_le {n : Nat} :
    ∀ φ : DeMorganFormula n, (deMorganToBForm φ).bSize + 1 ≤ 3 * φ.leafSize
  | .const false => Nat.le_succ 2
  | .const true => Nat.le_succ 2
  | .atom _ true => Nat.le_succ 2
  | .atom _ false => Nat.le_refl 3
  | .and l r => by
      have hl := deMorganToBForm_bSize_succ_le l
      have hr := deMorganToBForm_bSize_succ_le r
      dsimp only [deMorganToBForm, BForm.bSize, DeMorganFormula.leafSize]
      omega
  | .or l r => by
      have hl := deMorganToBForm_bSize_succ_le l
      have hr := deMorganToBForm_bSize_succ_le r
      dsimp only [deMorganToBForm, BForm.bSize, DeMorganFormula.leafSize]
      omega

/-- Size bound `(deMorganToBForm φ).bSize ≤ 3 * φ.leafSize`. -/
theorem deMorganToBForm_bSize_le {n : Nat} (φ : DeMorganFormula n) :
    (deMorganToBForm φ).bSize ≤ 3 * φ.leafSize :=
  Nat.le_trans (Nat.le_succ _) (deMorganToBForm_bSize_succ_le φ)

/-- Push negations in a `BForm` (over variable indices `< n`) to obtain a `DeMorganFormula n`. -/
def bFormToDeMorgan (n : Nat) : Bool → BForm → DeMorganFormula n
  | pol, .bot => .const (!pol)
  | pol, .top => .const pol
  | pol, .var k => if hk : k < n then .atom ⟨k, hk⟩ pol else .const (!pol)
  | pol, .neg ψ => bFormToDeMorgan n (!pol) ψ
  | true, .and a b => .and (bFormToDeMorgan n true a) (bFormToDeMorgan n true b)
  | false, .and a b => .or (bFormToDeMorgan n false a) (bFormToDeMorgan n false b)
  | true, .or a b => .or (bFormToDeMorgan n true a) (bFormToDeMorgan n true b)
  | false, .or a b => .and (bFormToDeMorgan n false a) (bFormToDeMorgan n false b)
  | true, .imp a b => .or (bFormToDeMorgan n false a) (bFormToDeMorgan n true b)
  | false, .imp a b => .and (bFormToDeMorgan n true a) (bFormToDeMorgan n false b)

private def bFormAllVarsLt (n : Nat) : BForm → Bool
  | .bot | .top => true
  | .var k => decide (k < n)
  | .neg ψ => bFormAllVarsLt n ψ
  | .and a b | .or a b | .imp a b => bFormAllVarsLt n a && bFormAllVarsLt n b

private theorem deMorganToBForm_allVarsLt {n : Nat} :
    ∀ φ : DeMorganFormula n, bFormAllVarsLt n (deMorganToBForm φ) = true
  | .const false | .const true => rfl
  | .atom v true => decide_eq_true v.isLt
  | .atom v false => decide_eq_true v.isLt
  | .and l r => by
      simp [deMorganToBForm, bFormAllVarsLt, deMorganToBForm_allVarsLt l,
        deMorganToBForm_allVarsLt r]
  | .or l r => by
      simp [deMorganToBForm, bFormAllVarsLt, deMorganToBForm_allVarsLt l,
        deMorganToBForm_allVarsLt r]

private theorem bFormAllVarsLt_fill {n : Nat} {C : SpiraFormulaBalancing.Ctx} {ψ : BForm} :
    bFormAllVarsLt n (C.fill ψ) = true ↔ bFormAllVarsLt n ψ = true ∧
      bFormAllVarsLt n (C.fill .top) = true := by
  induction C with
  | hole => simp [SpiraFormulaBalancing.Ctx.fill, bFormAllVarsLt]
  | neg C ih =>
      simp only [SpiraFormulaBalancing.Ctx.fill, bFormAllVarsLt]
      exact ih
  | andL C r ih | orL C r ih | impL C r ih =>
      simp only [SpiraFormulaBalancing.Ctx.fill, bFormAllVarsLt, Bool.and_eq_true]
      constructor
      · rintro ⟨h1, h2⟩
        have h := ih.mp h1
        exact ⟨h.1, h.2, h2⟩
      · rintro ⟨hψ, hc, hr⟩
        exact ⟨ih.mpr ⟨hψ, hc⟩, hr⟩
  | andR l C ih | orR l C ih | impR l C ih =>
      simp only [SpiraFormulaBalancing.Ctx.fill, bFormAllVarsLt, Bool.and_eq_true]
      constructor
      · rintro ⟨h1, h2⟩
        have h := ih.mp h2
        exact ⟨h.1, h1, h.2⟩
      · rintro ⟨hψ, hl, hc⟩
        exact ⟨hl, ih.mpr ⟨hψ, hc⟩⟩

private theorem bFormAllVarsLt_spiraBalance {n : Nat} (ψ : BForm)
    (h : bFormAllVarsLt n ψ = true) : bFormAllVarsLt n (spiraBalance ψ) = true := by
  induction hn : ψ.bSize using Nat.strongRecOn generalizing ψ with
  | ind m ih =>
      by_cases h5 : 5 ≤ ψ.bSize
      · rw [SpiraFormulaBalancing.spiraBalance_of_ge_five h5]
        have hs := SpiraFormulaBalancing.findCentroid_spec ψ h5
        have hfill : bFormAllVarsLt n ((SpiraFormulaBalancing.findCentroid ψ).1.fill
            (SpiraFormulaBalancing.findCentroid ψ).2) = true := by
          rw [hs.1]; exact h
        have hc := bFormAllVarsLt_fill.mp hfill
        have hbot : bFormAllVarsLt n ((SpiraFormulaBalancing.findCentroid ψ).1.fill .bot) = true :=
          bFormAllVarsLt_fill.mpr ⟨rfl, hc.2⟩
        let b1 := (SpiraFormulaBalancing.findCentroid ψ).2
        let b2 := (SpiraFormulaBalancing.findCentroid ψ).1.fill .top
        let b3 := (SpiraFormulaBalancing.findCentroid ψ).1.fill .bot
        have h1 := ih b1.bSize (by rw [← hn]; exact hs.2.2.2.2.1) b1 hc.1 rfl
        have h2 := ih b2.bSize (by rw [← hn]; exact hs.2.2.2.2.2.1) b2 hc.2 rfl
        have h3 := ih b3.bSize (by rw [← hn]; exact hs.2.2.2.2.2.2.1) b3 hbot rfl
        simp [PNP.FregeTreeAndDepth.iteForm, bFormAllVarsLt, b1, b2, b3, h1, h2, h3]
      · rw [SpiraFormulaBalancing.spiraBalance_of_lt_five (by omega)]
        exact h

private theorem bFormToDeMorgan_eval_aux (n : Nat) (x : Assignment n) :
    ∀ (pol : Bool) (ψ : BForm), bFormAllVarsLt n ψ = true →
      (bFormToDeMorgan n pol ψ).eval x =
        if pol then ψ.bEval (fun k => if hk : k < n then x ⟨k, hk⟩ else false)
        else !(ψ.bEval (fun k => if hk : k < n then x ⟨k, hk⟩ else false))
  | pol, .bot, _ => by cases pol <;> rfl
  | pol, .top, _ => by cases pol <;> rfl
  | pol, .var k, h => by
      have hk : k < n := of_decide_eq_true h
      simp only [bFormToDeMorgan, BForm.bEval, hk, ↓reduceDIte, DeMorganFormula.eval]
      cases pol <;> cases x ⟨k, hk⟩ <;> simp
  | pol, .neg ψ, h => by
      have ih := bFormToDeMorgan_eval_aux n x (!pol) ψ h
      dsimp only [bFormToDeMorgan, BForm.bEval]
      rw [ih]
      cases pol <;> simp
  | pol, .and a b, h => by
      have ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
      have iha := bFormToDeMorgan_eval_aux n x pol a ha
      have ihb := bFormToDeMorgan_eval_aux n x pol b hb
      cases pol <;> simp [bFormToDeMorgan, DeMorganFormula.eval, BForm.bEval, iha, ihb, Bool.not_and]
  | pol, .or a b, h => by
      have ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
      have iha := bFormToDeMorgan_eval_aux n x pol a ha
      have ihb := bFormToDeMorgan_eval_aux n x pol b hb
      cases pol <;> simp [bFormToDeMorgan, DeMorganFormula.eval, BForm.bEval, iha, ihb, Bool.not_or]
  | pol, .imp a b, h => by
      have ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
      have iha := bFormToDeMorgan_eval_aux n x (!pol) a ha
      have ihb := bFormToDeMorgan_eval_aux n x pol b hb
      cases pol
      · simp only [Bool.not_false, ↓reduceIte] at iha
        simp only [Bool.false_eq_true, ↓reduceIte] at ihb
        simp [bFormToDeMorgan, DeMorganFormula.eval, BForm.bEval, iha, ihb, Bool.not_or]
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at iha
        simp only [↓reduceIte] at ihb
        simp [bFormToDeMorgan, DeMorganFormula.eval, BForm.bEval, iha, ihb]

private theorem bFormToDeMorgan_depth_le (n : Nat) :
    ∀ (pol : Bool) (ψ : BForm), (bFormToDeMorgan n pol ψ).depth ≤ ψ.bDepth
  | _, .bot => Nat.zero_le _
  | _, .top => Nat.zero_le _
  | _, .var _ => by dsimp only [bFormToDeMorgan]; split_ifs <;> exact Nat.zero_le _
  | pol, .neg ψ =>
      Nat.le_trans (bFormToDeMorgan_depth_le n (!pol) ψ) (by simp [BForm.bDepth])
  | pol, .and a b => by
      have ha := bFormToDeMorgan_depth_le n pol a
      have hb := bFormToDeMorgan_depth_le n pol b
      cases pol <;> dsimp only [bFormToDeMorgan, DeMorganFormula.depth, BForm.bDepth] <;> omega
  | pol, .or a b => by
      have ha := bFormToDeMorgan_depth_le n pol a
      have hb := bFormToDeMorgan_depth_le n pol b
      cases pol <;> dsimp only [bFormToDeMorgan, DeMorganFormula.depth, BForm.bDepth] <;> omega
  | false, .imp a b => by
      have ha := bFormToDeMorgan_depth_le n true a
      have hb := bFormToDeMorgan_depth_le n false b
      dsimp only [bFormToDeMorgan, DeMorganFormula.depth, BForm.bDepth]
      omega
  | true, .imp a b => by
      have ha := bFormToDeMorgan_depth_le n false a
      have hb := bFormToDeMorgan_depth_le n true b
      dsimp only [bFormToDeMorgan, DeMorganFormula.depth, BForm.bDepth]
      omega

private theorem bFormToDeMorgan_leafSize_le (n : Nat) :
    ∀ (pol : Bool) (ψ : BForm), (bFormToDeMorgan n pol ψ).leafSize ≤ ψ.bSize
  | _, .bot => Nat.le_refl 1
  | _, .top => Nat.le_refl 1
  | _, .var _ => by dsimp only [bFormToDeMorgan]; split_ifs <;> exact Nat.le_refl 1
  | pol, .neg ψ =>
      Nat.le_trans (bFormToDeMorgan_leafSize_le n (!pol) ψ) (by simp [BForm.bSize])
  | pol, .and a b => by
      have ha := bFormToDeMorgan_leafSize_le n pol a
      have hb := bFormToDeMorgan_leafSize_le n pol b
      cases pol <;> dsimp only [bFormToDeMorgan, DeMorganFormula.leafSize, BForm.bSize] <;> omega
  | pol, .or a b => by
      have ha := bFormToDeMorgan_leafSize_le n pol a
      have hb := bFormToDeMorgan_leafSize_le n pol b
      cases pol <;> dsimp only [bFormToDeMorgan, DeMorganFormula.leafSize, BForm.bSize] <;> omega
  | false, .imp a b => by
      have ha := bFormToDeMorgan_leafSize_le n true a
      have hb := bFormToDeMorgan_leafSize_le n false b
      dsimp only [bFormToDeMorgan, DeMorganFormula.leafSize, BForm.bSize]
      omega
  | true, .imp a b => by
      have ha := bFormToDeMorgan_leafSize_le n false a
      have hb := bFormToDeMorgan_leafSize_le n true b
      dsimp only [bFormToDeMorgan, DeMorganFormula.leafSize, BForm.bSize]
      omega

private theorem log2_mono {a b : Nat} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  by_cases ha : a = 0
  · subst ha; exact Nat.zero_le _
  · by_cases hlog : Nat.log2 a = 0
    · rw [hlog]; exact Nat.zero_le _
    · have hb : b ≠ 0 := by omega
      have h1 : 2 ^ Nat.log2 a ≤ a := (Nat.le_log2 ha).mp le_rfl
      exact (Nat.le_log2 hb).mpr (Nat.le_trans h1 h)

/-- **Spira (1971) Balancing for `DeMorganFormula`:**
Every `DeMorganFormula n` of leaf size `L` is semantically equivalent to a `DeMorganFormula n`
of depth `≤ 6 * Nat.log2 (3 * L + 2) + 4` (and leaf size `≤ 6 * (3 * L + 1) ^ 4`). -/
theorem spira_deMorgan_balance {n : Nat} (φ : DeMorganFormula n) :
    ∃ ψ : DeMorganFormula n,
      ψ.depth ≤ 6 * Nat.log2 (3 * φ.leafSize + 2) + 4 ∧
      ψ.leafSize ≤ 6 * (3 * φ.leafSize + 1) ^ 4 ∧
      ∀ x : Assignment n, ψ.eval x = φ.eval x := by
  let b := deMorganToBForm φ
  let bal := spiraBalance b
  let ψ := bFormToDeMorgan n true bal
  have hvars : bFormAllVarsLt n bal = true :=
    bFormAllVarsLt_spiraBalance b (deMorganToBForm_allVarsLt φ)
  have hbsz : b.bSize ≤ 3 * φ.leafSize := deMorganToBForm_bSize_le φ
  have hdep1 : bal.bDepth ≤ 6 * Nat.log2 (b.bSize + 2) + 4 := bDepth_spiraBalance_le b
  have hlog : Nat.log2 (b.bSize + 2) ≤ Nat.log2 (3 * φ.leafSize + 2) :=
    log2_mono (by omega)
  have hdep : ψ.depth ≤ 6 * Nat.log2 (3 * φ.leafSize + 2) + 4 :=
    Nat.le_trans (bFormToDeMorgan_depth_le n true bal) (by omega)
  have hsz1 : bal.bSize ≤ 6 * (b.bSize + 1) ^ 4 := bSize_spiraBalance_le b
  have hsz : ψ.leafSize ≤ 6 * (3 * φ.leafSize + 1) ^ 4 :=
    Nat.le_trans (bFormToDeMorgan_leafSize_le n true bal)
      (Nat.le_trans hsz1 (Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left (by omega) 4)))
  refine ⟨ψ, hdep, hsz, fun x => ?_⟩
  have he := bFormToDeMorgan_eval_aux n x true bal hvars
  simp only [↓reduceIte] at he
  rw [he]
  dsimp only [bal]
  rw [bEval_spiraBalance, deMorganToBForm_eval]

/-- Spira logarithmic depth upper bound in terms of minimum leaf size:
`minDeMorganDepth f ≤ 6 * Nat.log2 (3 * minDeMorganLeafSize f + 2) + 4`. -/
theorem deMorganDepth_le_spira_log_leafSize {n : Nat} (f : Assignment n → Bool) :
    minDeMorganDepth f ≤ 6 * Nat.log2 (3 * minDeMorganLeafSize f + 2) + 4 := by
  obtain ⟨φ, hφs, hφev⟩ := minDeMorganLeafSize_achievable f
  obtain ⟨ψ, hψd, _, hψev⟩ := spira_deMorgan_balance φ
  have hlog : Nat.log2 (3 * φ.leafSize + 2) ≤ Nat.log2 (3 * minDeMorganLeafSize f + 2) :=
    log2_mono (by omega)
  have hev : ∀ x, ψ.eval x = f x := fun x => (hψev x).trans (hφev x)
  exact Nat.le_trans (minDeMorganDepth_le_depth f hev) (by omega)

/-- Choice-free Spira balancing lift: an explicit polynomial-leaf-size `DeMorganFormula` family
for `L` places `L` inside `InNC1`. -/
theorem polyLeafSizeFn_implies_inNC1 {L : Word → Bool} {A k : Nat}
    (Φ : ∀ n : Nat, DeMorganFormula n)
    (hsz : ∀ n : Nat, (Φ n).leafSize ≤ A * (n + 2) ^ k)
    (hev : ∀ n (x : Word), x.length = n → (Φ n).eval (wordAssignment x) = L x) :
    InNC1 L := by
  let balDeM (n : Nat) : DeMorganFormula n :=
    bFormToDeMorgan n true (spiraBalance (deMorganToBForm (Φ n)))
  let F (n : Nat) : NC1Formula := deMorganToNC1 (balDeM n)
  let C := 3 * A + 2
  refine ⟨6 * k, 6 * (C + k) + 4, 18 * C ^ 4, 4 * k, F, fun n => ?_, fun n => ?_, fun n => ?_,
    fun n x hx => ?_⟩
  · exact deMorganToNC1_wellFormed (balDeM n)
  · have hdep1 : (spiraBalance (deMorganToBForm (Φ n))).bDepth ≤
        6 * Nat.log2 ((deMorganToBForm (Φ n)).bSize + 2) + 4 :=
      bDepth_spiraBalance_le _
    have hbsz : (deMorganToBForm (Φ n)).bSize ≤ 3 * (Φ n).leafSize :=
      deMorganToBForm_bSize_le (Φ n)
    have hlog1 : Nat.log2 ((deMorganToBForm (Φ n)).bSize + 2) ≤
        Nat.log2 (3 * (A * (n + 2) ^ k) + 2) :=
      log2_mono (by have := hsz n; omega)
    have hp : 1 ≤ (n + 2) ^ k := Nat.pow_pos (by omega)
    have hle : 3 * (A * (n + 2) ^ k) + 2 ≤ C * (n + 2) ^ k := by
      dsimp only [C]
      rw [Nat.add_mul, Nat.mul_assoc]
      omega
    have hpow2 : C ≤ 2 ^ C := (Nat.lt_pow_self (a := 2) (n := C) (by decide)).le
    have hlog_n : n + 2 < 2 ^ (Nat.log2 (n + 2) + 1) := Nat.lt_log2_self
    have hpow_k : (n + 2) ^ k ≤ 2 ^ (k * (Nat.log2 (n + 2) + 1)) := by
      rw [Nat.mul_comm, Nat.pow_mul]
      exact Nat.pow_le_pow_left hlog_n.le k
    have hprod : C * (n + 2) ^ k ≤ 2 ^ (C + k * (Nat.log2 (n + 2) + 1)) := by
      rw [Nat.pow_add]
      exact Nat.mul_le_mul hpow2 hpow_k
    have hlog_le : Nat.log2 (3 * (A * (n + 2) ^ k) + 2) ≤
        C + k * (Nat.log2 (n + 2) + 1) := by
      have h1 := log2_mono (Nat.le_trans hle hprod)
      rwa [Nat.log2_two_pow] at h1
    have hbal_d : (balDeM n).depth ≤ (spiraBalance (deMorganToBForm (Φ n))).bDepth :=
      bFormToDeMorgan_depth_le n true _
    dsimp only [F]
    rw [deMorganToNC1_depth]
    have hmul : 6 * (C + k * (Nat.log2 (n + 2) + 1)) =
        6 * k * Nat.log2 (n + 2) + 6 * (C + k) := by
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.mul_assoc]
      omega
    omega
  · have hsz1 : (spiraBalance (deMorganToBForm (Φ n))).bSize ≤
        6 * ((deMorganToBForm (Φ n)).bSize + 1) ^ 4 :=
      bSize_spiraBalance_le _
    have hbsz : (deMorganToBForm (Φ n)).bSize ≤ 3 * (Φ n).leafSize :=
      deMorganToBForm_bSize_le (Φ n)
    have hp : 1 ≤ (n + 2) ^ k := Nat.pow_pos (by omega)
    have hle : (deMorganToBForm (Φ n)).bSize + 1 ≤ C * (n + 2) ^ k := by
      have hsn := hsz n
      dsimp only [C]
      rw [Nat.add_mul, Nat.mul_assoc]
      omega
    have hpow4 : ((deMorganToBForm (Φ n)).bSize + 1) ^ 4 ≤ (C * (n + 2) ^ k) ^ 4 :=
      Nat.pow_le_pow_left hle 4
    have hpow_eq : (C * (n + 2) ^ k) ^ 4 = C ^ 4 * (n + 2) ^ (4 * k) := by
      rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm k 4]
    have hbal_s : (balDeM n).leafSize ≤ (spiraBalance (deMorganToBForm (Φ n))).bSize :=
      bFormToDeMorgan_leafSize_le n true _
    have hnc1 : (F n).size ≤ 3 * (balDeM n).leafSize := deMorganToNC1_size_le (balDeM n)
    calc (F n).size ≤ 3 * (balDeM n).leafSize := hnc1
      _ ≤ 3 * (spiraBalance (deMorganToBForm (Φ n))).bSize := Nat.mul_le_mul_left 3 hbal_s
      _ ≤ 3 * (6 * ((deMorganToBForm (Φ n)).bSize + 1) ^ 4) := Nat.mul_le_mul_left 3 hsz1
      _ = 18 * ((deMorganToBForm (Φ n)).bSize + 1) ^ 4 := by omega
      _ ≤ 18 * (C * (n + 2) ^ k) ^ 4 := Nat.mul_le_mul_left 18 hpow4
      _ = 18 * C ^ 4 * (n + 2) ^ (4 * k) := by rw [hpow_eq, Nat.mul_assoc]
  · have hlen : x.length = n := (mem_wordsOfLen_iff n x).mp hx
    have hvars : bFormAllVarsLt n (spiraBalance (deMorganToBForm (Φ n))) = true :=
      bFormAllVarsLt_spiraBalance _ (deMorganToBForm_allVarsLt (Φ n))
    dsimp only [F]
    rw [deMorganToNC1_eval _ x hlen]
    dsimp only [balDeM]
    have he := bFormToDeMorgan_eval_aux n (wordAssignment x) true _ hvars
    simp only [↓reduceIte] at he
    rw [he, bEval_spiraBalance, deMorganToBForm_eval]
    exact hev n x hlen

/-- Polynomial De Morgan formula leaf size implies membership in `InNC1` via Spira balancing. -/
theorem polyLeafSize_implies_inNC1 {L : Word → Bool} {A k : Nat}
    (hpoly : ∀ n : Nat, ∃ φ : DeMorganFormula n,
      φ.leafSize ≤ A * (n + 2) ^ k ∧
      ∀ x : Word, x.length = n → φ.eval (wordAssignment x) = L x) :
    InNC1 L := by
  choose Φ hΦ using hpoly
  exact polyLeafSizeFn_implies_inNC1 Φ (fun n => (hΦ n).1) (fun n => (hΦ n).2)

/-! ## Section 4: Block Composition (`f ⋄ g`), Iterated Trees, & Relation Composition -/

/-- Flatten block index `(i : Fin m, j : Fin k)` into `Fin (m * k)`. -/
def blockCoord {m k : Nat} (i : Fin m) (j : Fin k) : Fin (m * k) :=
  ⟨i.val * k + j.val, by
    have h1 : i.val * k + j.val < i.val * k + k := Nat.add_lt_add_left j.isLt _
    have h2 : i.val * k + k = (i.val + 1) * k := by rw [Nat.add_mul, Nat.one_mul]
    have h3 : (i.val + 1) * k ≤ m * k := Nat.mul_le_mul_right k i.isLt
    omega⟩

/-- Recover the outer block index `Fin m` from `e : Fin (m * k)` when `0 < k`. -/
def blockIdx {m k : Nat} (_hk : 0 < k) (e : Fin (m * k)) : Fin m :=
  ⟨e.val / k, Nat.div_lt_of_lt_mul (Nat.mul_comm m k ▸ e.isLt)⟩

/-- Recover the inner offset `Fin k` from `e : Fin (m * k)` when `0 < k`. -/
def blockOff {m k : Nat} (hk : 0 < k) (e : Fin (m * k)) : Fin k :=
  ⟨e.val % k, Nat.mod_lt e.val hk⟩

/-- `blockIdx hk (blockCoord i j) = i`. -/
@[simp] theorem blockIdx_blockCoord {m k : Nat} (hk : 0 < k) (i : Fin m) (j : Fin k) :
    blockIdx hk (blockCoord i j) = i := by
  apply Fin.ext
  dsimp only [blockIdx, blockCoord]
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt j.isLt, Nat.zero_add]

/-- `blockOff hk (blockCoord i j) = j`. -/
@[simp] theorem blockOff_blockCoord {m k : Nat} (hk : 0 < k) (i : Fin m) (j : Fin k) :
    blockOff hk (blockCoord i j) = j := by
  apply Fin.ext
  dsimp only [blockOff, blockCoord]
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]

/-- `blockCoord (blockIdx hk e) (blockOff hk e) = e`. -/
@[simp] theorem blockCoord_blockIdx_blockOff {m k : Nat} (hk : 0 < k) (e : Fin (m * k)) :
    blockCoord (blockIdx hk e) (blockOff hk e) = e := by
  apply Fin.ext
  dsimp only [blockCoord, blockIdx, blockOff]
  rw [Nat.mul_comm (e.val / k) k, Nat.div_add_mod]

/-- Extract the `i`-th `k`-bit block of an assignment `x : Assignment (m * k)`. -/
def blockSlice {m k : Nat} (x : Assignment (m * k)) (i : Fin m) : Assignment k :=
  fun j => x (blockCoord i j)

/-- Assemble `m` inner `k`-bit assignments into `Assignment (m * k)`. -/
def blockJoin {m k : Nat} (hk : 0 < k) (X : Fin m → Assignment k) : Assignment (m * k) :=
  fun e => X (blockIdx hk e) (blockOff hk e)

/-- `blockSlice (blockJoin hk X) i = X i`. -/
@[simp] theorem blockSlice_blockJoin {m k : Nat} (hk : 0 < k)
    (X : Fin m → Assignment k) (i : Fin m) :
    blockSlice (blockJoin hk X) i = X i := by
  funext j
  dsimp only [blockSlice, blockJoin]
  rw [blockIdx_blockCoord, blockOff_blockCoord]

/-- `blockJoin hk (blockSlice x) = x`. -/
@[simp] theorem blockJoin_blockSlice {m k : Nat} (hk : 0 < k) (x : Assignment (m * k)) :
    blockJoin hk (blockSlice x) = x := by
  funext e
  dsimp only [blockJoin, blockSlice]
  rw [blockCoord_blockIdx_blockOff]

/-- Block composition `(f ⋄ g)(x₀, ..., x_{m-1}) = f(g(x₀), ..., g(x_{m-1}))`. -/
def blockComp {m k : Nat} (f : Assignment m → Bool) (g : Assignment k → Bool) :
    Assignment (m * k) → Bool :=
  fun x => f (fun i => g (blockSlice x i))

/-- Non-constancy predicate on Boolean functions `Assignment n → Bool`. -/
def NonConstant {n : Nat} (f : Assignment n → Bool) : Prop :=
  ∃ x y : Assignment n, f x = true ∧ f y = false

/-- Block composition preserves `NonConstant` whenever `0 < k`. -/
theorem NonConstant.blockComp {m k : Nat} (hk : 0 < k)
    {f : Assignment m → Bool} {g : Assignment k → Bool}
    (hf : NonConstant f) (hg : NonConstant g) :
    NonConstant (blockComp f g) := by
  obtain ⟨a, b, ha, hb⟩ := hf
  obtain ⟨u, v, hu, hv⟩ := hg
  refine ⟨blockJoin hk (fun i => if a i then u else v),
          blockJoin hk (fun i => if b i then u else v), ?_, ?_⟩
  · dsimp only [KRWBlockCompositionCore.blockComp]
    have harg : (fun i => g (blockSlice (blockJoin hk (fun i => if a i then u else v)) i)) = a := by
      funext i
      rw [blockSlice_blockJoin]
      cases a i <;> simp [hu, hv]
    rw [harg]
    exact ha
  · dsimp only [KRWBlockCompositionCore.blockComp]
    have harg : (fun i => g (blockSlice (blockJoin hk (fun i => if b i then u else v)) i)) = b := by
      funext i
      rw [blockSlice_blockJoin]
      cases b i <;> simp [hu, hv]
    rw [harg]
    exact hb

/-- Compose two `DeMorganFormula`s by substituting block-indexed copies of `ψ` into `φ`. -/
def DeMorganFormula.compose {m k : Nat} (φ : DeMorganFormula m)
    (ψ : DeMorganFormula k) : DeMorganFormula (m * k) :=
  φ.substVars fun i => ψ.substVars fun j => .atom (blockCoord i j) true

/-- Semantic correctness of `DeMorganFormula.compose`:
`(φ.compose ψ).eval x = blockComp φ.eval ψ.eval x`. -/
@[simp] theorem DeMorganFormula.eval_compose {m k : Nat} (φ : DeMorganFormula m)
    (ψ : DeMorganFormula k) (x : Assignment (m * k)) :
    (φ.compose ψ).eval x = blockComp φ.eval ψ.eval x := by
  dsimp only [DeMorganFormula.compose, blockComp]
  rw [DeMorganFormula.eval_substVars]
  congr 1
  funext i
  rw [DeMorganFormula.eval_substVars]
  congr 1
  funext j
  dsimp only [DeMorganFormula.eval, blockSlice]
  cases x (blockCoord i j) <;> rfl

/-- Depth upper bound for formula composition: `(φ.compose ψ).depth ≤ φ.depth + ψ.depth`. -/
theorem DeMorganFormula.depth_compose_le {m k : Nat} (φ : DeMorganFormula m)
    (ψ : DeMorganFormula k) :
    (φ.compose ψ).depth ≤ φ.depth + ψ.depth := by
  apply DeMorganFormula.depth_substVars_le
  intro i
  have h := DeMorganFormula.depth_substVars_le (fun j => @DeMorganFormula.atom (m * k) (blockCoord i j) true)
    0 (fun _ => Nat.le_refl 0) ψ
  simpa using h

/-- Leaf-size upper bound for formula composition:
`(φ.compose ψ).leafSize ≤ φ.leafSize * ψ.leafSize`. -/
theorem DeMorganFormula.leafSize_compose_le {m k : Nat} (φ : DeMorganFormula m)
    (ψ : DeMorganFormula k) :
    (φ.compose ψ).leafSize ≤ φ.leafSize * ψ.leafSize := by
  apply DeMorganFormula.leafSize_substVars_le _ ψ.leafSize ψ.leafSize_pos
  intro i
  have h := DeMorganFormula.leafSize_substVars_le
    (fun j => @DeMorganFormula.atom (m * k) (blockCoord i j) true) 1 le_rfl (fun _ => le_rfl) ψ
  simpa using h

/-- Formula-depth subadditivity under block composition: `D(f ⋄ g) ≤ D(f) + D(g)`. -/
theorem deMorganDepth_blockComp_le_add {m k : Nat}
    (f : Assignment m → Bool) (g : Assignment k → Bool) :
    minDeMorganDepth (blockComp f g) ≤ minDeMorganDepth f + minDeMorganDepth g := by
  obtain ⟨φ, hφd, hφev⟩ := minDeMorganDepth_achievable f
  obtain ⟨ψ, hψd, hψev⟩ := minDeMorganDepth_achievable g
  have hdep : (φ.compose ψ).depth ≤ minDeMorganDepth f + minDeMorganDepth g :=
    Nat.le_trans (φ.depth_compose_le ψ) (Nat.add_le_add hφd hψd)
  have hev : ∀ x, (φ.compose ψ).eval x = blockComp f g x := fun x => by
    rw [DeMorganFormula.eval_compose]
    dsimp only [blockComp]
    rw [hφev]
    congr 1
    funext i
    exact hψev (blockSlice x i)
  exact Nat.le_trans (minDeMorganDepth_le_depth (blockComp f g) hev) hdep

/-- Formula-size submultiplicativity under block composition: `L(f ⋄ g) ≤ L(f) * L(g)`. -/
theorem deMorganLeafSize_blockComp_le_mul {m k : Nat}
    (f : Assignment m → Bool) (g : Assignment k → Bool) :
    minDeMorganLeafSize (blockComp f g) ≤ minDeMorganLeafSize f * minDeMorganLeafSize g := by
  obtain ⟨φ, hφs, hφev⟩ := minDeMorganLeafSize_achievable f
  obtain ⟨ψ, hψs, hψev⟩ := minDeMorganLeafSize_achievable g
  have hsz : (φ.compose ψ).leafSize ≤ minDeMorganLeafSize f * minDeMorganLeafSize g :=
    Nat.le_trans (φ.leafSize_compose_le ψ) (Nat.mul_le_mul hφs hψs)
  have hev : ∀ x, (φ.compose ψ).eval x = blockComp f g x := fun x => by
    rw [DeMorganFormula.eval_compose]
    dsimp only [blockComp]
    rw [hφev]
    congr 1
    funext i
    exact hψev (blockSlice x i)
  exact Nat.le_trans (minDeMorganLeafSize_le_leafSize (blockComp f g) hev) hsz

/-- Left-associated power `s ^ k` (`treePow s (k + 1) = s * treePow s k`) for clean
definitional block-composition arities. -/
def treePow (s : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => s * treePow s k

/-- `treePow s k` equals `s ^ k`. -/
@[simp] theorem treePow_eq_pow (s : Nat) : ∀ k : Nat, treePow s k = s ^ k
  | 0 => rfl
  | k + 1 => by
      dsimp only [treePow]
      rw [treePow_eq_pow s k, Nat.pow_succ, Nat.mul_comm]

/-- Iterated `k`-level block composition `f^{(k)}` over `treePow s k` variables:
base `k = 0` reads the single input bit; `k + 1` composes `f` with `iterTreeComp f k`. -/
def iterTreeComp {s : Nat} (f : Assignment s → Bool) : (k : Nat) → Assignment (treePow s k) → Bool
  | 0 => fun x => x ⟨0, Nat.zero_lt_one⟩
  | k + 1 => blockComp f (iterTreeComp f k)

/-- Non-constancy of `iterTreeComp f k` whenever `f` is non-constant and `0 < s`. -/
theorem NonConstant.iterTreeComp {s : Nat} (hs : 0 < s) {f : Assignment s → Bool}
    (hf : NonConstant f) : ∀ k : Nat, NonConstant (iterTreeComp f k)
  | 0 => ⟨fun _ => true, fun _ => false, rfl, rfl⟩
  | k + 1 => by
      have hpos : 0 < treePow s k := by rw [treePow_eq_pow]; exact Nat.pow_pos hs
      exact NonConstant.blockComp hpos hf (NonConstant.iterTreeComp hs hf k)

/-- Generalized relation composition `R₁ ⋄ R₂` (Karchmer–Raz–Wigderson 1995):
Alice holds `(a, X)` with `a : Assignment m`, `X : Fin m → XDom`; Bob holds `(b, Y)` with
`b : Assignment m`, `Y : Fin m → YDom`; an answer `(i, z)` is valid iff `R₁ a b i` and
`R₂ (X i) (Y i) z`. -/
def relComp {m : Nat} {XDom YDom Out : Type}
    (R₁ : Assignment m → Assignment m → Fin m → Prop)
    (R₂ : XDom → YDom → Out → Prop)
    (ax : Assignment m × (Fin m → XDom))
    (by_ : Assignment m × (Fin m → YDom))
    (ans : Fin m × Out) : Prop :=
  R₁ ax.1 by_.1 ans.1 ∧ R₂ (ax.2 ans.1) (by_.2 ans.1) ans.2

/-- Map outputs of a `CommProtocol` through `g : Out → Out'`. -/
def CommProtocol.mapOut {X Y Out Out' : Type} (g : Out → Out') :
    CommProtocol X Y Out → CommProtocol X Y Out'
  | .leaf o => .leaf (g o)
  | .alice bit onF onT => .alice bit (onF.mapOut g) (onT.mapOut g)
  | .bob bit onF onT => .bob bit (onF.mapOut g) (onT.mapOut g)

/-- Running `CommProtocol.mapOut` commutes with `g`. -/
@[simp] theorem CommProtocol.run_mapOut {X Y Out Out' : Type} (g : Out → Out')
    (π : CommProtocol X Y Out) (x : X) (y : Y) :
    (π.mapOut g).run x y = g (π.run x y) := by
  induction π with
  | leaf _ => rfl
  | alice _ _ _ ihF ihT =>
      dsimp only [CommProtocol.mapOut, CommProtocol.run]
      split_ifs <;> simp [ihF, ihT]
  | bob _ _ _ ihF ihT =>
      dsimp only [CommProtocol.mapOut, CommProtocol.run]
      split_ifs <;> simp [ihF, ihT]

/-- `CommProtocol.mapOut` preserves depth exactly. -/
@[simp] theorem CommProtocol.depth_mapOut {X Y Out Out' : Type} (g : Out → Out')
    (π : CommProtocol X Y Out) : (π.mapOut g).depth = π.depth := by
  induction π with
  | leaf _ => rfl
  | alice _ _ _ ihF ihT => simp [CommProtocol.mapOut, CommProtocol.depth, ihF, ihT]
  | bob _ _ _ ihF ihT => simp [CommProtocol.mapOut, CommProtocol.depth, ihF, ihT]

/-- `CommProtocol.mapOut` preserves leaf count exactly. -/
@[simp] theorem CommProtocol.leafCount_mapOut {X Y Out Out' : Type} (g : Out → Out')
    (π : CommProtocol X Y Out) : (π.mapOut g).leafCount = π.leafCount := by
  induction π with
  | leaf _ => rfl
  | alice _ _ _ ihF ihT => simp [CommProtocol.mapOut, CommProtocol.leafCount, ihF, ihT]
  | bob _ _ _ ihF ihT => simp [CommProtocol.mapOut, CommProtocol.leafCount, ihF, ihT]

/-- Pull back inputs of a `CommProtocol` along `(fA : X' → X, fB : Y' → Y)`. -/
def CommProtocol.pullback {X Y X' Y' Out : Type} (fA : X' → X) (fB : Y' → Y) :
    CommProtocol X Y Out → CommProtocol X' Y' Out
  | .leaf o => .leaf o
  | .alice bit onF onT => .alice (fun x' => bit (fA x')) (onF.pullback fA fB) (onT.pullback fA fB)
  | .bob bit onF onT => .bob (fun y' => bit (fB y')) (onF.pullback fA fB) (onT.pullback fA fB)

/-- Running `CommProtocol.pullback` evaluates on transformed inputs. -/
@[simp] theorem CommProtocol.run_pullback {X Y X' Y' Out : Type}
    (fA : X' → X) (fB : Y' → Y) (π : CommProtocol X Y Out) (x' : X') (y' : Y') :
    (π.pullback fA fB).run x' y' = π.run (fA x') (fB y') := by
  induction π with
  | leaf _ => rfl
  | alice _ _ _ ihF ihT =>
      dsimp only [CommProtocol.pullback, CommProtocol.run]
      split_ifs <;> simp [ihF, ihT]
  | bob _ _ _ ihF ihT =>
      dsimp only [CommProtocol.pullback, CommProtocol.run]
      split_ifs <;> simp [ihF, ihT]

/-- `CommProtocol.pullback` preserves depth exactly. -/
@[simp] theorem CommProtocol.depth_pullback {X Y X' Y' Out : Type}
    (fA : X' → X) (fB : Y' → Y) (π : CommProtocol X Y Out) :
    (π.pullback fA fB).depth = π.depth := by
  induction π with
  | leaf _ => rfl
  | alice _ _ _ ihF ihT => simp [CommProtocol.pullback, CommProtocol.depth, ihF, ihT]
  | bob _ _ _ ihF ihT => simp [CommProtocol.pullback, CommProtocol.depth, ihF, ihT]

/-- `CommProtocol.pullback` preserves leaf count exactly. -/
@[simp] theorem CommProtocol.leafCount_pullback {X Y X' Y' Out : Type}
    (fA : X' → X) (fB : Y' → Y) (π : CommProtocol X Y Out) :
    (π.pullback fA fB).leafCount = π.leafCount := by
  induction π with
  | leaf _ => rfl
  | alice _ _ _ ihF ihT => simp [CommProtocol.pullback, CommProtocol.leafCount, ihF, ihT]
  | bob _ _ _ ihF ihT => simp [CommProtocol.pullback, CommProtocol.leafCount, ihF, ihT]

/-- Symmetric Karchmer–Wigderson relation `KW±(g)` on all pairs `(u, v)` with `g u ≠ g v`:
output `j : Fin k` with `u j ≠ v j`. -/
def kwDiffRel {k : Nat} (g : Assignment k → Bool)
    (u v : Assignment k) (j : Fin k) : Prop :=
  g u ≠ g v ∧ u j ≠ v j

/-- Sequentially compose an outer protocol `p1` (producing `i : Fin m`) with an inner protocol
`p2` executed on `(X i, Y i)`. -/
def relCompProtocol {m : Nat} {XDom YDom Out : Type}
    (p1 : CommProtocol (Assignment m) (Assignment m) (Fin m))
    (p2 : CommProtocol XDom YDom Out) :
    CommProtocol (Assignment m × (Fin m → XDom)) (Assignment m × (Fin m → YDom)) (Fin m × Out) :=
  match p1 with
  | .leaf i => (p2.pullback (fun ax => ax.2 i) (fun by_ => by_.2 i)).mapOut (fun z => (i, z))
  | .alice bit onF onT =>
      .alice (fun ax => bit ax.1) (relCompProtocol onF p2) (relCompProtocol onT p2)
  | .bob bit onF onT =>
      .bob (fun by_ => bit by_.1) (relCompProtocol onF p2) (relCompProtocol onT p2)

/-- Depth bound for `relCompProtocol`: `depth = p1.depth + p2.depth`. -/
theorem relCompProtocol_depth {m : Nat} {XDom YDom Out : Type}
    (p1 : CommProtocol (Assignment m) (Assignment m) (Fin m))
    (p2 : CommProtocol XDom YDom Out) :
    (relCompProtocol p1 p2).depth = p1.depth + p2.depth := by
  induction p1 with
  | leaf i =>
      dsimp only [relCompProtocol, CommProtocol.depth]
      rw [CommProtocol.depth_mapOut, CommProtocol.depth_pullback, Nat.zero_add]
  | alice _ _ _ ihF ihT =>
      dsimp only [relCompProtocol, CommProtocol.depth]
      rw [ihF, ihT]
      omega
  | bob _ _ _ ihF ihT =>
      dsimp only [relCompProtocol, CommProtocol.depth]
      rw [ihF, ihT]
      omega

/-- Leaf-count identity for `relCompProtocol`: `leafCount = p1.leafCount * p2.leafCount`. -/
theorem relCompProtocol_leafCount {m : Nat} {XDom YDom Out : Type}
    (p1 : CommProtocol (Assignment m) (Assignment m) (Fin m))
    (p2 : CommProtocol XDom YDom Out) :
    (relCompProtocol p1 p2).leafCount = p1.leafCount * p2.leafCount := by
  induction p1 with
  | leaf i =>
      dsimp only [relCompProtocol, CommProtocol.leafCount]
      rw [CommProtocol.leafCount_mapOut, CommProtocol.leafCount_pullback, Nat.one_mul]
  | alice _ _ _ ihF ihT =>
      dsimp only [relCompProtocol, CommProtocol.leafCount]
      rw [ihF, ihT, Nat.add_mul]
  | bob _ _ _ ihF ihT =>
      dsimp only [relCompProtocol, CommProtocol.leafCount]
      rw [ihF, ihT, Nat.add_mul]

/-- Execution semantics of `relCompProtocol`. -/
theorem relCompProtocol_run {m : Nat} {XDom YDom Out : Type}
    (p1 : CommProtocol (Assignment m) (Assignment m) (Fin m))
    (p2 : CommProtocol XDom YDom Out)
    (ax : Assignment m × (Fin m → XDom)) (by_ : Assignment m × (Fin m → YDom)) :
    (relCompProtocol p1 p2).run ax by_ =
      (p1.run ax.1 by_.1, p2.run (ax.2 (p1.run ax.1 by_.1)) (by_.2 (p1.run ax.1 by_.1))) := by
  induction p1 with
  | leaf i =>
      dsimp only [relCompProtocol, CommProtocol.run]
      rw [CommProtocol.run_mapOut, CommProtocol.run_pullback]
  | alice _ _ _ ihF ihT =>
      dsimp only [relCompProtocol, CommProtocol.run]
      split_ifs <;> simp [ihF, ihT]
  | bob _ _ _ ihF ihT =>
      dsimp only [relCompProtocol, CommProtocol.run]
      split_ifs <;> simp [ihF, ihT]

/-- Correctness of `relCompProtocol`: composing solvers for `(Dom₁, R₁)` and `(Dom₂, R₂)` solves
`relComp R₁ R₂` on the composed promise domain. -/
theorem relComp_protocol_compose {m : Nat} {XDom YDom Out : Type}
    {Dom₁ : Assignment m → Assignment m → Prop}
    {R₁ : Assignment m → Assignment m → Fin m → Prop}
    {Dom₂ : XDom → YDom → Prop}
    {R₂ : XDom → YDom → Out → Prop}
    (p1 : CommProtocol (Assignment m) (Assignment m) (Fin m))
    (p2 : CommProtocol XDom YDom Out)
    (h₁ : p1.SolvesRel Dom₁ R₁)
    (h₂ : p2.SolvesRel Dom₂ R₂) :
    (relCompProtocol p1 p2).SolvesRel
      (fun ax by_ => Dom₁ ax.1 by_.1 ∧ ∀ i, R₁ ax.1 by_.1 i → Dom₂ (ax.2 i) (by_.2 i))
      (relComp R₁ R₂) := by
  intro ax by_ ⟨hDom1, hDom2⟩
  rw [relCompProtocol_run]
  have hr1 : R₁ ax.1 by_.1 (p1.run ax.1 by_.1) := h₁ ax.1 by_.1 hDom1
  have hr2 : R₂ (ax.2 (p1.run ax.1 by_.1)) (by_.2 (p1.run ax.1 by_.1))
      (p2.run (ax.2 (p1.run ax.1 by_.1)) (by_.2 (p1.run ax.1 by_.1))) :=
    h₂ _ _ (hDom2 _ hr1)
  exact ⟨hr1, hr2⟩

/-- **Reduction `KW(f ⋄ g) ≤ KW(f) ⋄ KW±(g)`:**
Any protocol solving `relComp (kwRel f) (kwDiffRel g)` on valid pairs immediately yields a
protocol solving `KW(blockComp f g)` of the exact same depth and leaf count. -/
theorem kw_blockComp_reduces_to_relComp {m k : Nat}
    (f : Assignment m → Bool) (g : Assignment k → Bool)
    (p : CommProtocol (Assignment m × (Fin m → Assignment k))
                      (Assignment m × (Fin m → Assignment k)) (Fin m × Fin k))
    (hp : p.SolvesRel
      (fun ax by_ => (f ax.1 = true ∧ f by_.1 = false) ∧
        ∀ i, kwRel f ax.1 by_.1 i → g (ax.2 i) ≠ g (by_.2 i))
      (relComp (kwRel f) (kwDiffRel g))) :
    ∃ p' : CommProtocol (Assignment (m * k)) (Assignment (m * k)) (Fin (m * k)),
      p'.depth = p.depth ∧ p'.leafCount = p.leafCount ∧ SolvesKW p' (blockComp f g) := by
  let liftA : Assignment (m * k) → Assignment m × (Fin m → Assignment k) :=
    fun x => (fun i => g (blockSlice x i), blockSlice x)
  let p' := (p.pullback liftA liftA).mapOut (fun q => blockCoord q.1 q.2)
  refine ⟨p', by simp [p'], by simp [p'], ?_⟩
  intro x y hx hy
  have hyf : blockComp f g y = false := by cases h : blockComp f g y <;> simp_all
  have hrel := hp (liftA x) (liftA y) ⟨⟨hx, hyf⟩, fun i ⟨_, _, hne⟩ => hne⟩
  obtain ⟨_, _, hdiff⟩ := hrel
  dsimp only [p']
  rw [CommProtocol.run_mapOut, CommProtocol.run_pullback]
  exact hdiff

end PNP.KRWBlockCompositionCore
