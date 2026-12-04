/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import PNP.HRST17SipserFunctionCore
import PNP.HRST17ProjectionSwitchingCore

/-!
# HRST17 Unconditional Average-Case Depth Hierarchy Theorem for `AC⁰`

This module proves the main theorem of Håstad, Rossman, Servedio, & Tan
(*J. ACM* 64(5):Article 35, 2017, doi:10.1145/3095799; preliminary *FOCS* 2015,
doi:10.1109/focs.2015.67), *An Average-Case Depth Hierarchy Theorem for Boolean Circuits*,
entirely in exact rational arithmetic (`ℚ`):

For every depth `d ≥ 2` and every scale `m = 2 * h` (`h ≥ 6`), the balanced depth-`d` Sipser
function `hrst17Sipser d m` (on `N = hrst17VarCount d m ≤ (16 * m)^d * 2^(8 * m * (d - 1))`
inputs, computed by an alternating depth-`d` read-once `AC⁰` formula of `≤ N` gates) cannot be
approximated with uniform agreement exceeding `1 / 2 + (20 * m + d) * (1 / 2)^h` by ANY
depth-`(d - 1)` unbounded fan-in alternating circuit (`LayeredAC0`) of size at most
`2 ^ (2 ^ (m - 1))` (`= 2 ^ (Ω(N ^ (1 / (9 * (d - 1)))))`).

## Proof Architecture

1. **Alternating `LayeredAC0` circuits & bottom-layer trimming (`trimLayeredAC0`):** on the uniform
   distribution `U_N`, replacing every depth-`1` gate with `> k = 2^m` distinct literals by its
   dominant constant changes the circuit output on at most `S * (1/2)^k` inputs while enforcing
   bottom width `≤ k`.
2. **Level-1 exact zero-TV-error projection (`lam = 1, alpha = 0`):** collapses the bottom
   `AND_{8*m}` layer of `hrst17Sipser d m` deterministically onto independent fresh bits
   `y_b ~ Bern(targetBias m)` while preserving depth `d - 1`, bottom width `≤ k`, and upper gate
   count `≤ S`.
3. **Iterative `d - 2` round collapse (`hrst17_iterative_collapse`):** at each round, applies
   `hybridBlockProjWeight` (`lam = 2^(-4*m)`, `alpha = 2^(-m)`, `qMax = 2^(-2*m)`), switching
   all `≤ S` depth-`2` subcircuits simultaneously via `hrst17_family_projection_switching` (failure
   probability `≤ S * (1/4)^(2^m) ≤ 2^(-2^m)`) and merging converted depth-`< k` decision trees
   into the parent layer, reducing circuit depth by `1` per round without increasing `upperGates`.
4. **Pure-`ℚ` read-once tree second-moment contraction (`secondMoment_contraction`):** proves by
   induction on tree height that the conditional rare-event probability after all `d - 2` rounds is
   an exact martingale with second moment at most `(1 + 256 * m * 2^(-m)) * μ²` (independent of
   depth `d`!), closing the final `BoolDT` base case via `dt_allTrue_agree_le`/`dt_anyTrue_agree_le`
   and `abs_le_half_add_sq_div`.
-/

namespace PNP.HRST17

open scoped BigOperators
open PNP.HRST17SipserFunctionCore

/-! ### Section 1: Alternating `LayeredAC0` Circuits, Trimming, Substitution, & Collapse -/

/-- Depth-`0` leaf of an alternating `LayeredAC0` circuit: either a literal or a Boolean constant. -/
inductive Depth0Leaf (n : ℕ) where
  | lit (pos : Bool) (var : Fin n)
  | const (val : Bool)

/-- Alternating unbounded fan-in Boolean circuit tree of exact depth `L` over `Fin n`:
depth `0` is a `Depth0Leaf n` (literal or constant), and depth `L + 1` is a list of depth-`L`
subcircuits (evaluated with alternating polarities from a chosen root polarity `isOr : Bool`). -/
abbrev LayeredAC0 (n : ℕ) : ℕ → Type
  | 0 => Depth0Leaf n
  | L + 1 => List (LayeredAC0 n L)

/-- Evaluate a `LayeredAC0 n L` circuit with root polarity `isOr` on input `x : Fin n → Bool`. -/
def LayeredAC0.eval {n : ℕ} : {L : ℕ} → LayeredAC0 n L → Bool → (Fin n → Bool) → Bool
  | 0, .lit pos i, _, x => if pos then x i else !(x i)
  | 0, .const val, _, _ => val
  | _ + 1, cs, true, x => cs.any (fun c => LayeredAC0.eval c false x)
  | _ + 1, cs, false, x => cs.all (fun c => LayeredAC0.eval c true x)

/-- Total number of gate nodes (depth `≥ 1`) in a `LayeredAC0` circuit. -/
def LayeredAC0.gateCount {n : ℕ} : {L : ℕ} → LayeredAC0 n L → ℕ
  | 0, _ => 0
  | _ + 1, cs => 1 + (cs.map (fun c => LayeredAC0.gateCount c)).sum

/-- Number of gate nodes at depth `≥ 2` (upper gates) in a `LayeredAC0` circuit. -/
def LayeredAC0.upperGates {n : ℕ} : {L : ℕ} → LayeredAC0 n L → ℕ
  | 0, _ => 0
  | 1, _ => 0
  | _ + 2, cs => 1 + (cs.map (fun c => LayeredAC0.upperGates c)).sum

/-- Every circuit satisfies `upperGates ≤ gateCount`. -/
theorem LayeredAC0.upperGates_le_gateCount {n : ℕ} :
    ∀ {L : ℕ} (C : LayeredAC0 n L), C.upperGates ≤ C.gateCount
  | 0, _ => le_rfl
  | 1, _ => Nat.zero_le _
  | L + 2, cs => by
    change 1 + (cs.map (LayeredAC0.upperGates (L := L + 1))).sum ≤
      1 + (cs.map (LayeredAC0.gateCount (L := L + 1))).sum
    apply Nat.add_le_add_left
    have hsum : ∀ (l : List (LayeredAC0 n (L + 1))),
        (l.map LayeredAC0.upperGates).sum ≤ (l.map LayeredAC0.gateCount).sum := by
      intro l
      induction l with
      | nil => simp
      | cons c rest ih =>
        simp only [List.map_cons, List.sum_cons]
        exact Nat.add_le_add (LayeredAC0.upperGates_le_gateCount c) ih
    exact hsum cs

/-- Predicate asserting that every depth-`1` gate in a `LayeredAC0` circuit has fan-in `≤ k`. -/
def LayeredAC0.botWidthLe {n : ℕ} (k : ℕ) : {L : ℕ} → LayeredAC0 n L → Prop
  | 0, _ => True
  | 1, cs => cs.length ≤ k
  | _ + 2, cs => ∀ c ∈ cs, LayeredAC0.botWidthLe k c

/-- Extract literals and detect a dominating constant in a list of depth-`0` children for a
depth-`1` gate of polarity `isOr`. Returns `none` if a dominating constant (`val = isOr`) is
present, else `some lits`. -/
def extractDepth0Lits {n : ℕ} (isOr : Bool) :
    List (Depth0Leaf n) → Option (List (Fin n × Bool))
  | [] => some []
  | .const val :: rest =>
    if val = isOr then none else extractDepth0Lits isOr rest
  | .lit pos i :: rest =>
    match extractDepth0Lits isOr rest with
    | none => none
    | some acc => some ((i, pos) :: acc)

/-- Helper: evaluate a depth-`1` list of literals `(var, pos)` as an `OR` (`isOr = true`) or `AND`
(`isOr = false`). -/
def evalLitList {n : ℕ} (isOr : Bool) (lits : List (Fin n × Bool)) (x : Fin n → Bool) : Bool :=
  if isOr then
    lits.any (fun l => if l.2 then x l.1 else !(x l.1))
  else
    lits.all (fun l => if l.2 then x l.1 else !(x l.1))

/-- Semantics of `extractDepth0Lits`. -/
theorem extractDepth0Lits_spec {n : ℕ} (isOr : Bool) :
    ∀ (cs : LayeredAC0 n 1),
      (extractDepth0Lits isOr cs = none → ∀ x, cs.eval isOr x = isOr) ∧
      (∀ lits, extractDepth0Lits isOr cs = some lits →
        ∀ x, cs.eval isOr x = evalLitList isOr lits x)
  | [] => ⟨fun h => (by cases h), fun lits h x => by injection h with hl; subst hl; cases isOr <;> rfl⟩
  | .const val :: rest => by
    have ⟨hNone, hSome⟩ := extractDepth0Lits_spec isOr rest
    unfold extractDepth0Lits
    by_cases hv : val = isOr
    · subst hv; simp only [↓reduceIte]
      exact ⟨fun _ x => by cases val <;> simp [LayeredAC0.eval], fun _ h => (by cases h)⟩
    · simp only [hv, ↓reduceIte]
      have hne : val = !isOr := by cases val <;> cases isOr <;> simp_all
      subst hne
      refine ⟨fun h x => ?_, fun lits h x => ?_⟩
      · have hr := hNone h x
        cases isOr <;> simp only [LayeredAC0.eval, List.any_cons, List.all_cons, Bool.not_true,
          Bool.not_false, Bool.false_or, Bool.true_and] at hr ⊢ <;> exact hr
      · have hr := hSome lits h x
        cases isOr <;> simp only [LayeredAC0.eval, List.any_cons, List.all_cons, Bool.not_true,
          Bool.not_false, Bool.false_or, Bool.true_and] at hr ⊢ <;> exact hr
  | .lit pos i :: rest => by
    have ⟨hNone, hSome⟩ := extractDepth0Lits_spec isOr rest
    unfold extractDepth0Lits
    cases hrec : extractDepth0Lits isOr rest with
    | none =>
      refine ⟨fun _ x => ?_, fun _ h => (by cases h)⟩
      have hr := hNone hrec x
      cases isOr <;> simp only [LayeredAC0.eval, List.any_cons, List.all_cons] at hr ⊢ <;> rw [hr] <;> simp
    | some acc =>
      refine ⟨fun h => (by cases h), fun lits h x => ?_⟩
      injection h with hl; subst hl; have hr := hSome acc hrec x
      cases isOr <;> simp only [LayeredAC0.eval, evalLitList, ↓reduceIte, Bool.false_eq_true,
        List.any_cons, List.all_cons] at hr ⊢ <;> rw [hr]

/-- Deduplicate a list of flat literals `(var, pos)`, returning `none` if complementary literals
on the same variable appear. -/
def dedupFlatLits {n : ℕ} : List (Fin n × Bool) → Option (List (Fin n × Bool))
  | [] => some []
  | l :: rest =>
    match dedupFlatLits rest with
    | none => none
    | some acc =>
      if acc.any (fun l' => decide (l'.1 = l.1 ∧ l'.2 = !l.2)) then none
      else if acc.any (fun l' => decide (l'.1 = l.1 ∧ l'.2 = l.2)) then some acc
      else some (l :: acc)

/-- Specification of `dedupFlatLits` for both `OR` (`isOr = true`) and `AND` (`isOr = false`). -/
theorem dedupFlatLits_spec {n : ℕ} (isOr : Bool) :
    ∀ (lits : List (Fin n × Bool)),
      (dedupFlatLits lits = none → ∀ x, evalLitList isOr lits x = isOr) ∧
      (∀ acc, dedupFlatLits lits = some acc →
        (acc.map Prod.fst).Nodup ∧
        ∀ x, evalLitList isOr acc x = evalLitList isOr lits x)
  | [] => ⟨fun h => (by cases h), fun acc h => by injection h with ha; subst ha; exact ⟨List.nodup_nil, fun _ => rfl⟩⟩
  | l :: rest => by
    have ⟨hNone, hSome⟩ := dedupFlatLits_spec isOr rest
    unfold dedupFlatLits
    cases hrec : dedupFlatLits rest with
    | none =>
      refine ⟨fun _ x => ?_, fun _ h => (by cases h)⟩
      have hr := hNone hrec x
      cases isOr <;> simp only [evalLitList, ↓reduceIte, Bool.false_eq_true, List.any_cons,
        List.all_cons] at hr ⊢ <;> rw [hr] <;> simp
    | some acc =>
      have ⟨hnd, hev⟩ := hSome acc hrec; dsimp only
      split_ifs with h1 h2
      · refine ⟨fun _ x => ?_, fun _ h => (by cases h)⟩
        rw [List.any_eq_true] at h1; rcases h1 with ⟨l', hl'mem, hl'eq⟩
        simp only [decide_eq_true_eq] at hl'eq; rcases hl'eq with ⟨hv, hp⟩
        have hr := hev x
        cases isOr with
        | true =>
          simp only [evalLitList, ↓reduceIte, List.any_cons] at hr ⊢; rw [← hr]
          by_cases hlv : (if l.2 then x l.1 else !(x l.1)) = true
          · simp [hlv]
          · have hl't : (if l'.2 then x l'.1 else !(x l'.1)) = true := by
              rw [hv, hp]; cases hl2 : l.2 <;> simp_all
            have hany : acc.any (fun l => if l.2 then x l.1 else !(x l.1)) = true :=
              List.any_eq_true.mpr ⟨l', hl'mem, hl't⟩
            simp [hany]
        | false =>
          simp only [evalLitList, Bool.false_eq_true, ↓reduceIte, List.all_cons] at hr ⊢; rw [← hr]
          by_cases hlv : (if l.2 then x l.1 else !(x l.1)) = true
          · have hl'f : (if l'.2 then x l'.1 else !(x l'.1)) = false := by
              rw [hv, hp]; cases hl2 : l.2 <;> simp_all
            have hall : acc.all (fun l => if l.2 then x l.1 else !(x l.1)) = false :=
              List.all_eq_false.mpr ⟨l', hl'mem, by simp [hl'f]⟩
            simp [hall]
          · simp [Bool.eq_false_iff.mpr hlv]
      · refine ⟨fun h => (by cases h), fun acc' h => ?_⟩
        injection h with ha; subst ha; refine ⟨hnd, fun x => ?_⟩
        rw [List.any_eq_true] at h2; rcases h2 with ⟨l', hl'mem, hl'eq⟩
        simp only [decide_eq_true_eq] at hl'eq; rcases hl'eq with ⟨hv, hp⟩
        have hr := hev x
        have hleq : (if l'.2 then x l'.1 else !(x l'.1)) = (if l.2 then x l.1 else !(x l.1)) := by rw [hv, hp]
        cases isOr with
        | true =>
          simp only [evalLitList, ↓reduceIte, List.any_cons] at hr ⊢; rw [← hr]
          cases hacc : acc.any (fun l => if l.2 then x l.1 else !(x l.1)) with
          | true => simp
          | false =>
            have hfl := List.any_eq_false.mp hacc l' hl'mem; rw [hleq] at hfl
            simp [Bool.eq_false_iff.mpr hfl]
        | false =>
          simp only [evalLitList, Bool.false_eq_true, ↓reduceIte, List.all_cons] at hr ⊢; rw [← hr]
          cases hacc : acc.all (fun l => if l.2 then x l.1 else !(x l.1)) with
          | false => simp
          | true => have htl := List.all_eq_true.mp hacc l' hl'mem; rw [hleq] at htl; simp [htl]
      · refine ⟨fun h => (by cases h), fun acc' h => ?_⟩
        injection h with ha; subst ha; refine ⟨?_, fun x => ?_⟩
        · rw [List.map_cons, List.nodup_cons]; refine ⟨fun hmem => ?_, hnd⟩
          rw [List.mem_map] at hmem; rcases hmem with ⟨l', hl'mem, hv⟩
          by_cases hp : l'.2 = l.2
          · exact h2 (List.any_eq_true.mpr ⟨l', hl'mem, by simp [hv, hp]⟩)
          · have hp' : l'.2 = !l.2 := by cases h1p : l'.2 <;> cases h2p : l.2 <;> simp_all
            exact h1 (List.any_eq_true.mpr ⟨l', hl'mem, by simp [hv, hp']⟩)
        · have hr := hev x
          cases isOr <;> simp only [evalLitList, ↓reduceIte, Bool.false_eq_true,
            List.any_cons, List.all_cons] at hr ⊢ <;> rw [hr]

/-- Uniform probability that a list of `Nodup` literals all evaluate to `false` (for `OR`) or all
evaluate to `true` (for `AND`) equals `(1 / 2) ^ acc.length`. -/
theorem uniformProb_evalLitList_rare {n : ℕ} (isOr : Bool) (acc : List (Fin n × Bool))
    (hnd : (acc.map Prod.fst).Nodup) :
    uniformProb (fun x => evalLitList isOr acc x != isOr) = (1 / 2 : ℚ) ^ acc.length := by
  have hfind_all : ∀ (ls : List (Fin n × Bool)), (ls.map Prod.fst).Nodup →
      ∀ l ∈ ls, ls.find? (fun l' => decide (l'.1 = l.1)) = some l := by
    intro ls; induction ls with
    | nil => intro _ l hl; cases hl
    | cons a rest ih =>
      intro hnd' l hl; rw [List.map_cons, List.nodup_cons] at hnd'
      rcases List.mem_cons.mp hl with rfl | hmem
      · simp
      · have hne : a.1 ≠ l.1 := fun h => hnd'.1 (List.mem_map.mpr ⟨l, hmem, h.symm⟩)
        simp [hne, ih hnd'.2 l hmem]
  have hfind := hfind_all acc hnd
  let S : Finset (Fin n) := (acc.map Prod.fst).toFinset
  have hScard : S.card = acc.length := by
    dsimp only [S]; rw [List.toFinset_card_of_nodup hnd, List.length_map]
  let req : Fin n → Bool := fun i =>
    match acc.find? (fun l => decide (l.1 = i)) with
    | some l => if isOr then !l.2 else l.2 | none => false
  have hev_iff : ∀ x : Fin n → Bool,
      (evalLitList isOr acc x != isOr) = true ↔ ∀ i ∈ S, x i = req i := by
    intro x
    have hpred : (evalLitList isOr acc x != isOr) = true ↔
        ∀ l ∈ acc, x l.1 = (if isOr then !l.2 else l.2) := by
      cases isOr with
      | true =>
        simp only [evalLitList, ↓reduceIte, Bool.bne_true, Bool.not_eq_true', List.any_eq_false]
        constructor <;> intro h l hl <;> have h1 := h l hl <;> cases hl2 : l.2 <;> cases hx : x l.1 <;> simp_all
      | false =>
        simp only [evalLitList, Bool.false_eq_true, ↓reduceIte, Bool.bne_false, List.all_eq_true]
        constructor <;> intro h l hl <;> have h1 := h l hl <;> cases hl2 : l.2 <;> cases hx : x l.1 <;> simp_all
    rw [hpred]
    exact ⟨fun h i hi => by
        rw [List.mem_toFinset, List.mem_map] at hi; rcases hi with ⟨l, hlmem, rfl⟩
        dsimp only [req]; rw [hfind l hlmem]; exact h l hlmem,
      fun h l hlmem => by
        have h1 := h l.1 (List.mem_toFinset.mpr (List.mem_map.mpr ⟨l, hlmem, rfl⟩))
        dsimp only [req] at h1; rw [hfind l hlmem] at h1; exact h1⟩
  unfold uniformProb prodProb
  have hsum : ∑ x : Fin n → Bool,
      (if (evalLitList isOr acc x != isOr) = true then prodWeight (fun _ => 1 / 2) x else 0) =
      ∏ i : Fin n, (if i ∈ S then (1 / 2 : ℚ) else 1) := by
    have hpt : ∀ x : Fin n → Bool,
        (if (evalLitList isOr acc x != isOr) = true then prodWeight (fun _ => 1 / 2) x else 0) =
        ∏ i : Fin n, (if i ∈ S then (if x i == req i then (1 / 2 : ℚ) else 0) else (1 / 2 : ℚ)) := by
      intro x
      rcases Classical.em (∀ i ∈ S, x i = req i) with hc | hc
      · simp only [(hev_iff x).mpr hc, ↓reduceIte, prodWeight, bernWeight]
        apply Finset.prod_congr rfl; intro i _
        by_cases hi : i ∈ S
        · simp only [hi, hc i hi, beq_self_eq_true, ↓reduceIte]; cases x i <;> norm_num
        · simp only [hi, ↓reduceIte]; cases x i <;> norm_num
      · simp only [Bool.eq_false_iff.mpr (fun h => hc ((hev_iff x).mp h)), Bool.false_eq_true, ↓reduceIte]
        push Not at hc; rcases hc with ⟨i, hiS, hne⟩
        exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hiS, beq_eq_false_iff_ne.mpr hne])).symm
    simp_rw [hpt]
    rw [← Fintype.prod_sum (fun i b =>
      if i ∈ S then (if (b == req i) = true then (1 / 2 : ℚ) else 0) else (1 / 2 : ℚ))]
    apply Finset.prod_congr rfl; intro i _; rw [Fintype.sum_bool]
    by_cases hi : i ∈ S <;> simp only [hi, ↓reduceIte]
    · cases req i <;> norm_num
    · norm_num
  rw [hsum, ← Finset.prod_mul_prod_compl S]
  have h1 : ∏ i ∈ S, (if i ∈ S then (1 / 2 : ℚ) else 1) = (1 / 2 : ℚ) ^ S.card := by
    rw [Finset.prod_congr rfl (g := fun _ => (1 / 2 : ℚ)) (fun i hi => by simp only [hi, ↓reduceIte]),
        Finset.prod_const]
  rw [h1, Finset.prod_eq_one (fun i hi => by simp [Finset.mem_compl.mp hi]), mul_one, hScard]

/-- Trim every depth-`1` gate of a `LayeredAC0 n L` circuit of root polarity `isOr` to have
fan-in `≤ k` (`1 ≤ k`). -/
def trimLayeredAC0 {n : ℕ} (k : ℕ) : {L : ℕ} → Bool → LayeredAC0 n L → LayeredAC0 n L
  | 0, _, C => C
  | 1, isOr, cs =>
    match extractDepth0Lits isOr cs with
    | none => [.const isOr]
    | some lits =>
      match dedupFlatLits lits with
      | none => [.const isOr]
      | some acc =>
        if acc.length ≤ k then acc.map (fun l => .lit l.2 l.1) else [.const isOr]
  | _ + 2, isOr, cs => cs.map (fun c => trimLayeredAC0 k (!isOr) c)

/-- Trimming preserves `upperGates`, enforces `botWidthLe k` (for `1 ≤ k`), and disagrees with the
original circuit on at most `C.gateCount * (1 / 2) ^ k` of uniform inputs. -/
theorem trimLayeredAC0_spec {n : ℕ} {k : ℕ} (hk : 1 ≤ k) :
    ∀ {L : ℕ} (isOr : Bool) (C : LayeredAC0 n L),
      (trimLayeredAC0 k isOr C).upperGates = C.upperGates ∧
      (trimLayeredAC0 k isOr C).botWidthLe k ∧
      uniformProb (fun x => C.eval isOr x != (trimLayeredAC0 k isOr C).eval isOr x) ≤
        (C.gateCount : ℚ) * (1 / 2 : ℚ) ^ k
  | 0, _, _ => ⟨rfl, trivial, by simp [trimLayeredAC0, uniformProb, prodProb]⟩
  | 1, isOr, cs => by
    have ⟨hExtNone, hExtSome⟩ := extractDepth0Lits_spec isOr cs
    have hconst_eval : ∀ x : Fin n → Bool,
        LayeredAC0.eval (L := 1) ([Depth0Leaf.const isOr] : LayeredAC0 n 1) isOr x = isOr :=
      fun _ => by cases isOr <;> rfl
    have hgc : 1 ≤ LayeredAC0.gateCount (L := 1) cs := by change 1 ≤ 1 + _; omega
    unfold trimLayeredAC0
    cases hext : extractDepth0Lits isOr cs with
    | none =>
      refine ⟨rfl, by simpa [LayeredAC0.botWidthLe] using hk, ?_⟩
      have h0 : uniformProb (fun x => LayeredAC0.eval (L := 1) cs isOr x !=
          LayeredAC0.eval (L := 1) ([Depth0Leaf.const isOr] : LayeredAC0 n 1) isOr x) = 0 := by
        unfold uniformProb prodProb; apply Finset.sum_eq_zero; intro x _
        simp [hExtNone hext x, hconst_eval x]
      rw [h0]; positivity
    | some lits =>
      dsimp only
      have ⟨hDedNone, hDedSome⟩ := dedupFlatLits_spec isOr lits
      cases hded : dedupFlatLits lits with
      | none =>
        refine ⟨rfl, by simpa [LayeredAC0.botWidthLe] using hk, ?_⟩
        have h0 : uniformProb (fun x => LayeredAC0.eval (L := 1) cs isOr x !=
            LayeredAC0.eval (L := 1) ([Depth0Leaf.const isOr] : LayeredAC0 n 1) isOr x) = 0 := by
          unfold uniformProb prodProb; apply Finset.sum_eq_zero; intro x _
          simp [hExtSome lits hext x, hDedNone hded x, hconst_eval x]
        rw [h0]; positivity
      | some acc =>
        have ⟨hnd, hevAcc⟩ := hDedSome acc hded; dsimp only
        by_cases hlen : acc.length ≤ k
        · simp only [hlen, ↓reduceIte]
          refine ⟨rfl, by simpa [LayeredAC0.botWidthLe] using hlen, ?_⟩
          have heq : ∀ x, LayeredAC0.eval (L := 1) (acc.map (fun l => Depth0Leaf.lit l.2 l.1))
              isOr x = evalLitList isOr acc x := fun x => by
            cases isOr <;> simp [LayeredAC0.eval, evalLitList, Function.comp_def]
          have h0 : uniformProb (fun x => LayeredAC0.eval (L := 1) cs isOr x !=
              LayeredAC0.eval (L := 1) (acc.map (fun l => Depth0Leaf.lit l.2 l.1)) isOr x) = 0 := by
            unfold uniformProb prodProb; apply Finset.sum_eq_zero; intro x _
            simp [hExtSome lits hext x, ← hevAcc x, heq x]
          rw [h0]; positivity
        · simp only [hlen, ↓reduceIte]
          refine ⟨rfl, by simpa [LayeredAC0.botWidthLe] using hk, ?_⟩
          have heq : (fun x => LayeredAC0.eval (L := 1) cs isOr x !=
              LayeredAC0.eval (L := 1) ([Depth0Leaf.const isOr] : LayeredAC0 n 1) isOr x) =
              (fun x => evalLitList isOr acc x != isOr) := by
            funext x; rw [hExtSome lits hext x, ← hevAcc x, hconst_eval x]
          rw [heq, uniformProb_evalLitList_rare isOr acc hnd]
          have hpow : (1 / 2 : ℚ) ^ acc.length ≤ (1 / 2 : ℚ) ^ k :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_of_not_ge hlen)
          have hgcQ : (1 : ℚ) ≤ (LayeredAC0.gateCount (L := 1) cs : ℚ) := by exact_mod_cast hgc
          nlinarith [pow_nonneg (show (0 : ℚ) ≤ 1 / 2 by norm_num) k]
  | L + 2, isOr, cs => by
    refine ⟨?_, ?_, ?_⟩
    · change 1 + ((cs.map (trimLayeredAC0 k (!isOr))).map LayeredAC0.upperGates).sum =
        1 + (cs.map LayeredAC0.upperGates).sum
      congr 1; rw [List.map_map]
      exact congrArg List.sum (List.map_congr_left (fun c _ => (trimLayeredAC0_spec hk (!isOr) c).1))
    · change ∀ c' ∈ cs.map (trimLayeredAC0 k (!isOr)), c'.botWidthLe k
      intro c' hc'; rw [List.mem_map] at hc'; rcases hc' with ⟨c, _, rfl⟩
      exact (trimLayeredAC0_spec hk (!isOr) c).2.1
    · have hlist : ∀ (ls : List (LayeredAC0 n (L + 1))),
          uniformProb (fun x => LayeredAC0.eval (L := L + 2) ls isOr x !=
            LayeredAC0.eval (L := L + 2) (ls.map (trimLayeredAC0 k (!isOr))) isOr x) ≤
          ((ls.map LayeredAC0.gateCount).sum : ℚ) * (1 / 2 : ℚ) ^ k := by
        intro ls; induction ls with
        | nil => cases isOr <;> simp [LayeredAC0.eval, uniformProb, prodProb]
        | cons c rest ih =>
          have hc := (trimLayeredAC0_spec hk (!isOr) c).2.2
          have hmono : uniformProb (fun x => LayeredAC0.eval (L := L + 2) (c :: rest) isOr x !=
              LayeredAC0.eval (L := L + 2) ((c :: rest).map (trimLayeredAC0 k (!isOr))) isOr x) ≤
              uniformProb (fun x =>
                (c.eval (!isOr) x != (trimLayeredAC0 k (!isOr) c).eval (!isOr) x) ||
                (LayeredAC0.eval (L := L + 2) rest isOr x !=
                  LayeredAC0.eval (L := L + 2) (rest.map (trimLayeredAC0 k (!isOr))) isOr x)) := by
            apply prodProb_mono (fun _ => by norm_num)
            intro x hx; by_contra hfalse
            have hf := Bool.eq_false_iff.mpr hfalse; simp only [Bool.or_eq_false_iff] at hf
            have h1 : c.eval (!isOr) x = (trimLayeredAC0 k (!isOr) c).eval (!isOr) x := by
              cases hA : c.eval (!isOr) x <;> cases hB : (trimLayeredAC0 k (!isOr) c).eval (!isOr) x <;> simp_all
            have h2 : LayeredAC0.eval (L := L + 2) rest isOr x =
                LayeredAC0.eval (L := L + 2) (rest.map (trimLayeredAC0 k (!isOr))) isOr x := by
              cases hA : LayeredAC0.eval (L := L + 2) rest isOr x <;>
                cases hB : LayeredAC0.eval (L := L + 2) (rest.map (trimLayeredAC0 k (!isOr))) isOr x <;> simp_all
            cases isOr with
            | true =>
              simp only [Bool.not_true] at h1 h2
              change ((c.eval false x || LayeredAC0.eval (L := L + 2) rest true x) !=
                ((trimLayeredAC0 k false c).eval false x ||
                  LayeredAC0.eval (L := L + 2) (rest.map (trimLayeredAC0 k false)) true x)) = true at hx
              rw [h1, h2] at hx; simp at hx
            | false =>
              simp only [Bool.not_false] at h1 h2
              change ((c.eval true x && LayeredAC0.eval (L := L + 2) rest false x) !=
                ((trimLayeredAC0 k true c).eval true x &&
                  LayeredAC0.eval (L := L + 2) (rest.map (trimLayeredAC0 k true)) false x)) = true at hx
              rw [h1, h2] at hx; simp at hx
          have hor := prodProb_or_le (qs := fun _ => (1 / 2 : ℚ)) (fun _ => by norm_num)
            (fun x => c.eval (!isOr) x != (trimLayeredAC0 k (!isOr) c).eval (!isOr) x)
            (fun x => LayeredAC0.eval (L := L + 2) rest isOr x !=
              LayeredAC0.eval (L := L + 2) (rest.map (trimLayeredAC0 k (!isOr))) isOr x)
          unfold uniformProb at hmono hc ih ⊢
          simp only [List.map_cons, List.sum_cons, Nat.cast_add] at hmono ⊢; linarith
      have hstep := hlist cs
      change uniformProb (fun x => LayeredAC0.eval (L := L + 2) cs isOr x !=
        LayeredAC0.eval (L := L + 2) (cs.map (trimLayeredAC0 k (!isOr))) isOr x) ≤
        ((1 + (cs.map LayeredAC0.gateCount).sum : ℕ) : ℚ) * (1 / 2 : ℚ) ^ k
      rw [Nat.cast_add, Nat.cast_one]
      linarith [pow_nonneg (show (0 : ℚ) ≤ 1 / 2 by norm_num) k]

/-- Substitute variables along a dual projection `π : Fin M → BlockProj B` via `e : Fin N ≃ Fin M × Fin B`,
producing a `LayeredAC0` circuit over `Fin M` of the exact same depth, `upperGates`, and
bottom width. -/
def substDualProj {N M B : ℕ} (e : Fin N ≃ Fin M × Fin B) (π : Fin M → BlockProj B) :
    {L : ℕ} → LayeredAC0 N L → LayeredAC0 M L
  | 0, .const val => .const val
  | 0, .lit pos i =>
    let p := e i
    if (π p.1).alive then
      if (π p.1).vec p.2 then .lit pos p.1 else .const pos
    else
      .const (if pos then !((π p.1).vec p.2) else (π p.1).vec p.2)
  | _ + 1, cs => cs.map (substDualProj e π)

/-- Exact evaluation, `upperGates`, and `botWidthLe` preservation for `substDualProj`. -/
theorem substDualProj_spec {N M B : ℕ} (e : Fin N ≃ Fin M × Fin B) (π : Fin M → BlockProj B) :
    ∀ {L : ℕ} (C : LayeredAC0 N L),
      (∀ (isOr : Bool) (y : Fin M → Bool),
        (substDualProj e π C).eval isOr y =
          C.eval isOr (fun i => applyDualMultiProj π y (e i).1 (e i).2)) ∧
      (substDualProj e π C).upperGates = C.upperGates ∧
      (∀ k, C.botWidthLe k → (substDualProj e π C).botWidthLe k)
  | 0, .const _ => ⟨fun _ _ => rfl, rfl, fun _ _ => trivial⟩
  | 0, .lit pos i => by
    refine ⟨fun isOr y => ?_, rfl, fun _ _ => trivial⟩
    simp only [substDualProj, LayeredAC0.eval, applyDualMultiProj, applyDualBlockProj, applyBlockProj]
    cases (π (e i).1).alive <;> cases (π (e i).1).vec (e i).2 <;> cases pos <;> simp [LayeredAC0.eval]
  | L + 1, cs => by
    refine ⟨fun isOr y => ?_, ?_, ?_⟩
    · cases isOr with
      | true =>
        change (cs.map (substDualProj e π)).any (fun c => c.eval false y) =
          cs.any (fun c => c.eval false (fun i => applyDualMultiProj π y (e i).1 (e i).2))
        rw [List.any_map]
        apply Bool.eq_iff_iff.mpr; simp only [List.any_eq_true, Function.comp_def]
        constructor <;> rintro ⟨c, hc, hval⟩ <;> refine ⟨c, hc, ?_⟩ <;>
          have he := (substDualProj_spec e π c).1 false y <;> simp_all
      | false =>
        change (cs.map (substDualProj e π)).all (fun c => c.eval true y) =
          cs.all (fun c => c.eval true (fun i => applyDualMultiProj π y (e i).1 (e i).2))
        rw [List.all_map]
        apply Bool.eq_iff_iff.mpr; simp only [List.all_eq_true, Function.comp_def]
        constructor <;> intro h c hc <;>
          have he := (substDualProj_spec e π c).1 true y <;> have := h c hc <;> simp_all
    · cases L with
      | zero => rfl
      | succ L' =>
        change 1 + ((cs.map (substDualProj e π)).map LayeredAC0.upperGates).sum =
          1 + (cs.map LayeredAC0.upperGates).sum
        congr 1; rw [List.map_map]
        exact congrArg List.sum (List.map_congr_left (fun c _ => (substDualProj_spec e π c).2.1))
    · intro k hW
      cases L with
      | zero => simpa [substDualProj, LayeredAC0.botWidthLe] using hW
      | succ L' =>
        change ∀ c' ∈ cs.map (substDualProj e π), c'.botWidthLe k
        intro c' hc'; rw [List.mem_map] at hc'; rcases hc' with ⟨c, hcmem, rfl⟩
        exact (substDualProj_spec e π c).2.2 k (hW c hcmem)

/-- Convert a depth-`2` `LayeredAC0 N 2` circuit (of root polarity `isOr`) into a `SplitDNF M B`
via `e : Fin N ≃ Fin M × Fin B` (interpreted as a DNF when `isOr = true`, or a CNF when
`isOr = false`). -/
def depth2ToSplitFormula {N M B : ℕ} (e : Fin N ≃ Fin M × Fin B) (isOr : Bool)
    (cs : LayeredAC0 N 2) : SplitDNF M B :=
  cs.filterMap (fun lits =>
    match extractDepth0Lits (!isOr) lits with
    | none => none
    | some flatLits => some (flatLits.map (fun l => ((e l.1).1, (e l.1).2, l.2))))

/-- Width bound and exact evaluation equivalence for `depth2ToSplitFormula`. -/
theorem depth2ToSplitFormula_spec {N M B : ℕ} (e : Fin N ≃ Fin M × Fin B)
    (isOr : Bool) (C : LayeredAC0 N 2) :
    (∀ k, C.botWidthLe k → ∀ T ∈ depth2ToSplitFormula e isOr C, T.length ≤ k) ∧
    (∀ x : Fin M → Fin B → Bool,
      (if !isOr then evalSplitCNF (depth2ToSplitFormula e isOr C) x
       else evalSplitDNF (depth2ToSplitFormula e isOr C) x) =
      C.eval isOr (fun i => x (e i).1 (e i).2)) := by
  constructor
  · intro k hW T hT
    unfold depth2ToSplitFormula at hT
    rw [List.mem_filterMap] at hT
    rcases hT with ⟨lits, hcmem, hmap⟩
    cases hext : extractDepth0Lits (!isOr) lits with
    | none => simp [hext] at hmap
    | some flatLits =>
      simp only [hext, Option.some.injEq] at hmap
      subst hmap; rw [List.length_map]
      have hlen_ext : ∀ (ls : List (Depth0Leaf N)) (fl : List (Fin N × Bool)),
          extractDepth0Lits (!isOr) ls = some fl → fl.length ≤ ls.length := by
        intro ls
        induction ls with
        | nil => intro fl h; injection h with hf; subst hf; exact le_rfl
        | cons a rest ih =>
          intro fl h
          cases a with
          | const val =>
            unfold extractDepth0Lits at h
            by_cases hv : val = !isOr
            · simp [hv] at h
            · simp only [hv, ↓reduceIte] at h; exact Nat.le_succ_of_le (ih fl h)
          | lit pos i =>
            unfold extractDepth0Lits at h
            cases hr : extractDepth0Lits (!isOr) rest with
            | none => simp [hr] at h
            | some acc =>
              simp only [hr, Option.some.injEq] at h; subst h
              exact Nat.succ_le_succ (ih acc hr)
      exact le_trans (hlen_ext lits flatLits hext) (hW lits hcmem)
  · intro x
    induction C with
    | nil => cases isOr <;> rfl
    | cons lits rest ih =>
      have ⟨hNone, hSome⟩ := extractDepth0Lits_spec (!isOr) lits
      unfold depth2ToSplitFormula at ih ⊢
      simp only [List.filterMap_cons]
      cases hext : extractDepth0Lits (!isOr) lits with
      | none =>
        have hcval := hNone hext (fun i => x (e i).1 (e i).2)
        cases isOr with
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ih hcval ⊢
          change _ = (lits.eval false (fun i => x (e i).1 (e i).2) ||
            LayeredAC0.eval (L := 2) rest true (fun i => x (e i).1 (e i).2))
          rw [hcval, Bool.false_or, ih]
        | false =>
          simp only [Bool.not_false, ↓reduceIte] at ih hcval ⊢
          change _ = (lits.eval true (fun i => x (e i).1 (e i).2) &&
            LayeredAC0.eval (L := 2) rest false (fun i => x (e i).1 (e i).2))
          rw [hcval, Bool.true_and, ih]
      | some flatLits =>
        have hcval := hSome flatLits hext (fun i => x (e i).1 (e i).2)
        cases isOr with
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ih hcval ⊢
          simp only [evalSplitDNF, List.any_cons] at ih ⊢
          change (_ || _) = (lits.eval false (fun i => x (e i).1 (e i).2) ||
            LayeredAC0.eval (L := 2) rest true (fun i => x (e i).1 (e i).2))
          rw [hcval, ih]; congr 1
          unfold evalSplitTerm evalLitList
          simp only [Bool.false_eq_true, ↓reduceIte, List.all_map]; congr 1
        | false =>
          simp only [Bool.not_false, ↓reduceIte] at ih hcval ⊢
          simp only [evalSplitCNF, List.all_cons] at ih ⊢
          change (_ && _) = (lits.eval true (fun i => x (e i).1 (e i).2) &&
            LayeredAC0.eval (L := 2) rest false (fun i => x (e i).1 (e i).2))
          rw [hcval, ih]; congr 1
          unfold evalSplitClause evalLitList
          simp only [↓reduceIte, List.any_map]; congr 1

/-- Polarity of all depth-`2` subcircuits inside a `LayeredAC0 n (L + 2)` circuit of root polarity
`isOr`. -/
def depth2Pol (L : ℕ) (isOr : Bool) : Bool :=
  if L % 2 = 0 then isOr else !isOr

/-- Collect all depth-`2` subcircuits of a `LayeredAC0 N (L + 2)` circuit (with root polarity
`isOr`) as a list of `SplitDNF M B` formulas (all sharing polarity `depth2Pol L isOr`). -/
def collectDepth2 {N M B : ℕ} (e : Fin N ≃ Fin M × Fin B) :
    {L : ℕ} → Bool → LayeredAC0 N (L + 2) → List (SplitDNF M B)
  | 0, isOr, C => [depth2ToSplitFormula e isOr C]
  | _ + 1, isOr, cs => cs.flatMap (fun c => collectDepth2 e (!isOr) c)

/-- Every formula in `collectDepth2 e isOr C` has width `≤ k`, and the list length is at most
`C.upperGates`. -/
theorem collectDepth2_spec {N M B : ℕ} (e : Fin N ≃ Fin M × Fin B) :
    ∀ {L : ℕ} (isOr : Bool) (C : LayeredAC0 N (L + 2)),
      (collectDepth2 e isOr C).length ≤ C.upperGates ∧
      (∀ k, C.botWidthLe k → ∀ F ∈ collectDepth2 e isOr C, ∀ T ∈ F, T.length ≤ k)
  | 0, isOr, C => by
    constructor
    · change 1 ≤ 1 + _; omega
    · intro k hW F hF T hT
      simp only [collectDepth2, List.mem_singleton] at hF
      subst hF; exact (depth2ToSplitFormula_spec e isOr C).1 k hW T hT
  | L + 1, isOr, cs => by
    constructor
    · change (cs.flatMap (collectDepth2 e (!isOr))).length ≤
        1 + (cs.map LayeredAC0.upperGates).sum
      have hlen : ∀ (ls : List (LayeredAC0 N (L + 2))),
          (ls.flatMap (collectDepth2 e (!isOr))).length ≤ (ls.map LayeredAC0.upperGates).sum := by
        intro ls; induction ls with
        | nil => simp
        | cons c rest ih =>
          simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
          exact Nat.add_le_add (collectDepth2_spec e (!isOr) c).1 ih
      have := hlen cs; omega
    · intro k hW F hF T hT
      change F ∈ cs.flatMap (collectDepth2 e (!isOr)) at hF
      rw [List.mem_flatMap] at hF
      rcases hF with ⟨c, hcmem, hFc⟩
      exact (collectDepth2_spec e (!isOr) c).2 k (hW c hcmem) F hFc T hT

/-- Helper: convert a list of flat literal lists (from `dtToDNF` or `dtToCNF`) into depth-`1`
`LayeredAC0 M 1` gates. -/
def clausesToDepth1 {M : ℕ} (cls : List (List (Fin M × Bool))) : List (LayeredAC0 M 1) :=
  cls.map (fun lits => lits.map (fun l => Depth0Leaf.lit l.2 l.1))

/-- Collapse a `LayeredAC0 N (L + 3)` circuit (of root polarity `isOr`) by one depth level under
projection `π` (`isDual = false` for primal `OR`-block projection, `true` for dual `AND`-block
projection), switching every depth-`2` subcircuit via `switchedDT` and merging the resulting
`dtToCNF`/`dtToDNF` into the depth-`3` parent gate. -/
def collapseLayeredAC0 {N M B : ℕ} (e : Fin N ≃ Fin M × Fin B) (isDual : Bool)
    (π : Fin M → BlockProj B) :
    {L : ℕ} → Bool → LayeredAC0 N (L + 3) → LayeredAC0 M (L + 2)
  | 0, isOr, cs =>
    cs.flatMap (fun c =>
      let dt := switchedDT isDual isOr (depth2ToSplitFormula e (!isOr) c) π
      if isOr then clausesToDepth1 (dtToDNF dt) else clausesToDepth1 (dtToCNF dt))
  | _ + 1, isOr, cs => cs.map (collapseLayeredAC0 e isDual π (!isOr))

/-- Exact evaluation, `upperGates`, and `botWidthLe` preservation for `collapseLayeredAC0` whenever
all depth-`2` subcircuits in `collectDepth2 e isOr C` switched to depth `≤ k`. -/
theorem collapseLayeredAC0_spec {N M B : ℕ} (e : Fin N ≃ Fin M × Fin B) (isDual : Bool)
    (π : Fin M → BlockProj B) {q : Fin M → Fin B → ℚ} {lam alpha qMax : ℚ} {k : ℕ}
    (hq : ∀ b j, 0 ≤ q b j ∧ q b j ≤ qMax) (hqMax0 : 0 ≤ qMax) (hqMax1 : qMax ≤ 1)
    (hkq : (k : ℚ) * qMax ≤ 1 / 2)
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1 / 2)
    (ha0 : 0 < alpha) (ha1 : alpha ≤ 1) :
    ∀ {L : ℕ} (isOr : Bool) (C : LayeredAC0 N (L + 3)),
      C.botWidthLe k →
      (∀ F ∈ collectDepth2 e isOr C,
        (switchedDT isDual (!(depth2Pol (L + 1) isOr)) F π).depth ≤ k) →
      (collapseLayeredAC0 e isDual π isOr C).upperGates ≤ C.upperGates ∧
      (collapseLayeredAC0 e isDual π isOr C).botWidthLe k ∧
      ∀ y : Fin M → Bool,
        (collapseLayeredAC0 e isDual π isOr C).eval isOr y =
          C.eval isOr (fun i =>
            (if isDual then applyDualMultiProj π y else applyMultiProj π y) (e i).1 (e i).2)
  | 0, isOr, cs, hW, hdep => by
    have hpol : (!depth2Pol 1 isOr) = isOr := by cases isOr <;> rfl
    refine ⟨?_, ?_, ?_⟩
    · change 1 + ((collapseLayeredAC0 e isDual π isOr cs).map
          (LayeredAC0.upperGates (L := 1))).sum ≤ 1 + (cs.map LayeredAC0.upperGates).sum
      have hzero : ∀ (ls : List (LayeredAC0 M 1)), (ls.map LayeredAC0.upperGates).sum = 0 := by
        intro ls; induction ls with | nil => rfl | cons _ rest ih => exact zero_add _ |>.trans ih
      rw [hzero]; omega
    · change ∀ g ∈ cs.flatMap _, LayeredAC0.botWidthLe (L := 1) k g
      intro g hg; rw [List.mem_flatMap] at hg; rcases hg with ⟨c, hcmem, hgc⟩
      have hFmem : depth2ToSplitFormula e (!isOr) c ∈ collectDepth2 e isOr cs :=
        List.mem_flatMap.mpr ⟨c, hcmem, by simp [collectDepth2]⟩
      have hdt_dep : (switchedDT isDual isOr (depth2ToSplitFormula e (!isOr) c) π).depth ≤ k := by
        have h1 := hdep _ hFmem; rwa [hpol] at h1
      cases isOr with
      | true =>
        simp only [↓reduceIte, clausesToDepth1, List.mem_map] at hgc
        rcases hgc with ⟨T, hTmem, rfl⟩; change (T.map _).length ≤ k
        rw [List.length_map]; exact le_trans (dtToDNF_width _ T hTmem) hdt_dep
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, clausesToDepth1, List.mem_map] at hgc
        rcases hgc with ⟨C0, hC0mem, rfl⟩; change (C0.map _).length ≤ k
        rw [List.length_map]; exact le_trans (dtToCNF_width _ C0 hC0mem) hdt_dep
    · intro y
      have hchild : ∀ c ∈ cs,
          (switchedDT isDual isOr (depth2ToSplitFormula e (!isOr) c) π).eval y =
          c.eval (!isOr) (fun i =>
            (if isDual then applyDualMultiProj π y else applyMultiProj π y) (e i).1 (e i).2) := by
        intro c hcmem
        have hW_F := (depth2ToSplitFormula_spec e (!isOr) c).1 k (hW c hcmem)
        have hsw := (hrst17_unified_projection_switching hq hqMax0 hqMax1 hkq hlam0 hlam1 ha0 ha1
          isDual isOr (depth2ToSplitFormula e (!isOr) c) hW_F (t := k)).1 π y
        have hspec := (depth2ToSplitFormula_spec e (!isOr) c).2
          (if isDual then applyDualMultiProj π y else applyMultiProj π y)
        rw [hsw]; cases isOr <;> simpa using hspec
      cases isOr with
      | true =>
        simp only [Bool.not_true] at hchild
        change (cs.flatMap (fun c => clausesToDepth1
          (dtToDNF (switchedDT isDual true (depth2ToSplitFormula e false c) π)))).any
            (fun g => g.eval false y) =
          cs.any (fun c => c.eval false (fun i =>
            (if isDual then applyDualMultiProj π y else applyMultiProj π y) (e i).1 (e i).2))
        rw [List.any_flatMap]; apply Bool.eq_iff_iff.mpr; simp only [List.any_eq_true]
        have hev : ∀ dt : BoolDT M,
            (clausesToDepth1 (dtToDNF dt)).any (fun g => LayeredAC0.eval (L := 1) g false y) =
              dt.eval y := fun dt => by
          rw [← dtToDNF_eval y dt]; unfold clausesToDepth1; rw [List.any_map]
          congr 1; funext T; simp only [Function.comp_def, LayeredAC0.eval, List.all_map]
        constructor <;> rintro ⟨c, hcmem, hval⟩ <;> refine ⟨c, hcmem, ?_⟩
        · have h1 := List.any_eq_true.mpr hval; rw [hev, hchild c hcmem] at h1; exact h1
        · exact List.any_eq_true.mp (by rw [hev, hchild c hcmem]; exact hval)
      | false =>
        simp only [Bool.not_false] at hchild
        change (cs.flatMap (fun c => clausesToDepth1
          (dtToCNF (switchedDT isDual false (depth2ToSplitFormula e true c) π)))).all
            (fun g => g.eval true y) =
          cs.all (fun c => c.eval true (fun i =>
            (if isDual then applyDualMultiProj π y else applyMultiProj π y) (e i).1 (e i).2))
        rw [List.all_flatMap]; apply Bool.eq_iff_iff.mpr; simp only [List.all_eq_true]
        have hev : ∀ dt : BoolDT M,
            (clausesToDepth1 (dtToCNF dt)).all (fun g => LayeredAC0.eval (L := 1) g true y) =
              dt.eval y := fun dt => by
          rw [← dtToCNF_eval y dt]; unfold clausesToDepth1; rw [List.all_map]
          congr 1; funext C0; simp only [Function.comp_def, LayeredAC0.eval, List.any_map]
        constructor <;> intro hall c hcmem
        · have h1 := List.all_eq_true.mpr (hall c hcmem); rw [hev, hchild c hcmem] at h1; exact h1
        · exact List.all_eq_true.mp (by rw [hev, hchild c hcmem]; exact hall c hcmem)
  | L + 1, isOr, cs, hW, hdep => by
    have hpol_shift : depth2Pol (L + 2) isOr = depth2Pol (L + 1) (!isOr) := by
      unfold depth2Pol
      by_cases h : (L + 1) % 2 = 0
      · have h2 : (L + 2) % 2 ≠ 0 := by omega
        simp only [h, h2, ↓reduceIte]
      · have h2 : (L + 2) % 2 = 0 := by omega
        simp only [h, h2, ↓reduceIte, Bool.not_not]
    have hchild_dep : ∀ c ∈ cs, ∀ F ∈ collectDepth2 e (!isOr) c,
        (switchedDT isDual (!(depth2Pol (L + 1) (!isOr))) F π).depth ≤ k := by
      intro c hcmem F hFc
      rw [← hpol_shift]
      exact hdep F (List.mem_flatMap.mpr ⟨c, hcmem, hFc⟩)
    refine ⟨?_, ?_, ?_⟩
    · change 1 + ((cs.map (collapseLayeredAC0 e isDual π (!isOr))).map LayeredAC0.upperGates).sum ≤
        1 + (cs.map LayeredAC0.upperGates).sum
      apply Nat.add_le_add_left; rw [List.map_map]
      have hsum : ∀ (ls : List (LayeredAC0 N (L + 3))),
          (∀ c ∈ ls, (collapseLayeredAC0 e isDual π (!isOr) c).upperGates ≤ c.upperGates) →
          (ls.map (LayeredAC0.upperGates ∘ collapseLayeredAC0 e isDual π (!isOr))).sum ≤
            (ls.map LayeredAC0.upperGates).sum := by
        intro ls hls
        induction ls with
        | nil => simp
        | cons c rest ih =>
          simp only [List.map_cons, List.sum_cons, Function.comp_def]
          exact Nat.add_le_add (hls c List.mem_cons_self)
            (ih (fun c' hc' => hls c' (List.mem_cons_of_mem _ hc')))
      exact hsum cs (fun c hcmem =>
        (collapseLayeredAC0_spec e isDual π hq hqMax0 hqMax1 hkq hlam0 hlam1 ha0 ha1
          (!isOr) c (hW c hcmem) (hchild_dep c hcmem)).1)
    · change ∀ c' ∈ cs.map (collapseLayeredAC0 e isDual π (!isOr)), c'.botWidthLe k
      intro c' hc'; rw [List.mem_map] at hc'; rcases hc' with ⟨c, hcmem, rfl⟩
      exact (collapseLayeredAC0_spec e isDual π hq hqMax0 hqMax1 hkq hlam0 hlam1 ha0 ha1
        (!isOr) c (hW c hcmem) (hchild_dep c hcmem)).2.1
    · intro y
      cases isOr with
      | true =>
        change (cs.map (collapseLayeredAC0 e isDual π false)).any (fun c => c.eval false y) =
          cs.any (fun c => c.eval false (fun i =>
            (if isDual then applyDualMultiProj π y else applyMultiProj π y) (e i).1 (e i).2))
        rw [List.any_map]
        apply Bool.eq_iff_iff.mpr; simp only [List.any_eq_true, Function.comp_def]
        constructor <;> rintro ⟨c, hcmem, hval⟩ <;> refine ⟨c, hcmem, ?_⟩ <;>
          have he := (collapseLayeredAC0_spec e isDual π hq hqMax0 hqMax1 hkq hlam0 hlam1 ha0 ha1
            false c (hW c hcmem) (hchild_dep c hcmem)).2.2 y <;> simp_all
      | false =>
        change (cs.map (collapseLayeredAC0 e isDual π true)).all (fun c => c.eval true y) =
          cs.all (fun c => c.eval true (fun i =>
            (if isDual then applyDualMultiProj π y else applyMultiProj π y) (e i).1 (e i).2))
        rw [List.all_map]
        apply Bool.eq_iff_iff.mpr; simp only [List.all_eq_true, Function.comp_def]
        constructor <;> intro h c hcmem <;>
          have he := (collapseLayeredAC0_spec e isDual π hq hqMax0 hqMax1 hkq hlam0 hlam1 ha0 ha1
            true c (hW c hcmem) (hchild_dep c hcmem)).2.2 y <;> have := h c hcmem <;> simp_all

/-! ### Section 2: Partial Sipser Trees, Exact Martingale, & Pure-`ℚ` Second-Moment Contraction -/

/-- Polarity at depth `n` below a root of polarity `topIsOr`: `topIsOr` when `n` is even,
`!topIsOr` when `n` is odd. -/
def layerIsOr (topIsOr : Bool) (n : ℕ) : Bool :=
  if n % 2 = 0 then topIsOr else !topIsOr

/-- Shift lemma for `layerIsOr`. -/
theorem layerIsOr_succ (topIsOr : Bool) (n : ℕ) :
    layerIsOr topIsOr (n + 1) = layerIsOr (!topIsOr) n := by
  unfold layerIsOr
  by_cases h : n % 2 = 0
  · have h1 : (n + 1) % 2 ≠ 0 := by omega
    simp [h, h1]
  · have h1 : (n + 1) % 2 = 0 := by omega
    simp [h, h1]

/-- Evaluate a partial Sipser tree where each leaf `i` is either alive (`st i = none`, taking `y i`)
or fixed to a constant (`st i = some v`). -/
def evalPartialSipser (topIsOr : Bool) (ws : List ℕ)
    (st : Fin (leafCount ws) → Option Bool) (y : Fin (leafCount ws) → Bool) : Bool :=
  sipserEval topIsOr ws (fun i => (st i).getD (y i))

/-- Leaf Bernoulli `true`-bias corresponding to leaf rare-event probabilities `q`:
the rare leaf value is `!(layerIsOr topIsOr ws.length)`, so `Pr[y_i = true]` is `1 - q i` when
`layerIsOr topIsOr ws.length = true` and `q i` otherwise. -/
def leafBias (topIsOr : Bool) (ws : List ℕ) (q : Fin (leafCount ws) → ℚ)
    (i : Fin (leafCount ws)) : ℚ :=
  if layerIsOr topIsOr ws.length then 1 - q i else q i

/-- Exact rare-event probability `Pr[evalPartialSipser topIsOr ws st y = !topIsOr]` of a partial
Sipser tree, defined recursively from the leaves upward. -/
def partialRareProb (topIsOr : Bool) :
    (ws : List ℕ) → (Fin (leafCount ws) → Option Bool) → (Fin (leafCount ws) → ℚ) → ℚ
  | [], st, q =>
    match st ⟨0, by simp [leafCount]⟩ with
    | none => q ⟨0, by simp [leafCount]⟩
    | some v => if v = !topIsOr then 1 else 0
  | w :: rest, st, q =>
    ∏ b : Fin w,
      (1 - partialRareProb (!topIsOr) rest
        (fun j => st (joinIdx b j)) (fun j => q (joinIdx b j)))

/-- Exact agreement of `partialRareProb` with `prodProb` under `leafBias`. -/
theorem partialRareProb_eq_prodProb :
    ∀ (topIsOr : Bool) (ws : List ℕ) (_hpos : ∀ w ∈ ws, 0 < w)
      (st : Fin (leafCount ws) → Option Bool) (q : Fin (leafCount ws) → ℚ),
      (∀ i, st i ≠ none → q i = 0) →
      partialRareProb topIsOr ws st q =
        prodProb (leafBias topIsOr ws q)
          (fun y => evalPartialSipser topIsOr ws st y == !topIsOr)
  | topIsOr, [], _, st, q, _ => by
    unfold partialRareProb evalPartialSipser sipserEval prodProb
    have huniq : ∀ y : Fin (leafCount []) → Bool,
        prodWeight (leafBias topIsOr [] q) y =
        bernWeight (if topIsOr then 1 - q ⟨0, by simp [leafCount]⟩
          else q ⟨0, by simp [leafCount]⟩) (y ⟨0, by simp [leafCount]⟩) := by
      intro y
      unfold prodWeight leafBias layerIsOr
      have hcard : (Finset.univ : Finset (Fin (leafCount []))) = {⟨0, by simp [leafCount]⟩} := by
        ext i; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact Fin.ext (by have := i.2; simp [leafCount] at this; omega)
      rw [hcard, Finset.prod_singleton]
      simp
    let e : (Fin (leafCount []) → Bool) ≃ Bool :=
      { toFun := fun y => y ⟨0, by simp [leafCount]⟩
        invFun := fun b _ => b
        left_inv := fun y => by
          funext i
          have hi : i = ⟨0, by simp [leafCount]⟩ :=
            Fin.ext (by have := i.2; simp [leafCount] at this; omega)
          rw [hi]
        right_inv := fun _ => rfl }
    rw [Fintype.sum_equiv e _ (fun b =>
      if ((st ⟨0, by simp [leafCount]⟩).getD b == !topIsOr) = true then
        bernWeight (if topIsOr then 1 - q ⟨0, by simp [leafCount]⟩
          else q ⟨0, by simp [leafCount]⟩) b
      else 0)]
    · rw [Fintype.sum_bool]
      cases hst : st ⟨0, by simp [leafCount]⟩ with
      | none =>
        cases topIsOr <;> simp [bernWeight]
      | some v =>
        cases v <;> cases topIsOr <;> simp [bernWeight]
    · intro y
      have h0 : (⟨0, by simp [leafCount]⟩ : Fin (leafCount [])) = ⟨0, by simp [leafCount]⟩ := rfl
      simp only [e, Equiv.coe_fn_mk, huniq y]
  | topIsOr, w :: rest, hpos, st, q, hstq => by
    have hrest_pos : ∀ r ∈ rest, 0 < r := fun r hr => hpos r (List.mem_cons_of_mem _ hr)
    have hlc_pos : 0 < leafCount rest := leafCount_pos rest hrest_pos
    have hbias_shift : ∀ (b : Fin w) (j : Fin (leafCount rest)),
        leafBias topIsOr (w :: rest) q (joinIdx b j) =
        leafBias (!topIsOr) rest (fun j => q (joinIdx b j)) j := by
      intro b j
      unfold leafBias
      rw [List.length_cons, layerIsOr_succ]
    unfold partialRareProb evalPartialSipser
    have hsub : ∀ b : Fin w,
        1 - partialRareProb (!topIsOr) rest (fun j => st (joinIdx b j)) (fun j => q (joinIdx b j)) =
        prodProb (leafBias (!topIsOr) rest (fun j => q (joinIdx b j)))
          (fun z => !(evalPartialSipser (!topIsOr) rest (fun j => st (joinIdx b j)) z == topIsOr)) := by
      intro b
      rw [partialRareProb_eq_prodProb (!topIsOr) rest hrest_pos
          (fun j => st (joinIdx b j)) (fun j => q (joinIdx b j)) (fun j hj => hstq _ hj)]
      rw [Bool.not_not, prodProb_not]
    simp_rw [hsub]
    -- Apply `prodProb_block_all` on `Fin (w * leafCount rest)`!
    have heq_fn : (fun y : Fin (leafCount (w :: rest)) → Bool =>
        sipserEval topIsOr (w :: rest) (fun i => (st i).getD (y i)) == !topIsOr) =
        (fun y : Fin (leafCount (w :: rest)) → Bool =>
          decide (∀ b : Fin w,
            (!(evalPartialSipser (!topIsOr) rest (fun j => st (joinIdx b j)) (sliceBlock b y) ==
              topIsOr)) = true)) := by
      funext y
      unfold sipserEval evalPartialSipser
      cases topIsOr with
      | true =>
        simp only [↓reduceIte, Bool.not_true, beq_false, Bool.not_eq_true', beq_true]
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq]
        constructor
        · intro h b
          have h1 : ¬ (∃ i : Fin w, sipserEval false rest
              (sliceBlock i (fun i => (st i).getD (y i))) = true) :=
            decide_eq_false_iff_not.mp ((Bool.not_eq_true' _).mp h)
          exact Bool.eq_false_iff.mpr (fun hb => h1 ⟨b, hb⟩)
        · intro h
          rw [Bool.not_eq_true', decide_eq_false_iff_not]
          rintro ⟨b, hb⟩
          have hb' : sipserEval false rest (fun j => (st (joinIdx b j)).getD (sliceBlock b y j)) =
              true := hb
          exact absurd hb' (by simp [h b])
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, beq_true, beq_false]
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq, Bool.not_not]
        constructor <;> intro h b <;> exact h b
    have hblock := prodProb_block_all hlc_pos (leafBias topIsOr (w :: rest) q)
      (fun b z => !(evalPartialSipser (!topIsOr) rest (fun j => st (joinIdx b j)) z == topIsOr))
    change (∏ b : Fin w, prodProb (leafBias (!topIsOr) rest (fun j => q (joinIdx b j)))
        (fun z => !(evalPartialSipser (!topIsOr) rest (fun j => st (joinIdx b j)) z == topIsOr))) =
      prodProb (leafBias topIsOr (w :: rest) q)
        (fun y => sipserEval topIsOr (w :: rest) (fun i => (st i).getD (y i)) == !topIsOr)
    rw [heq_fn]
    have hprod_eq : (∏ b : Fin w, prodProb (leafBias (!topIsOr) rest (fun j => q (joinIdx b j)))
        (fun z => !(evalPartialSipser (!topIsOr) rest (fun j => st (joinIdx b j)) z == topIsOr))) =
        ∏ b : Fin w, prodProb (fun j => leafBias topIsOr (w :: rest) q (joinIdx b j))
          (fun z => !(evalPartialSipser (!topIsOr) rest (fun j => st (joinIdx b j)) z == topIsOr)) := by
      apply Finset.prod_congr rfl; intro b _
      rw [show leafBias (!topIsOr) rest (fun j => q (joinIdx b j)) =
          fun j => leafBias topIsOr (w :: rest) q (joinIdx b j) from
        funext fun j => (hbias_shift b j).symm]
    exact hprod_eq.trans hblock.symm

/-- Canonical index equivalence `Fin (leafCount (ws ++ [B])) ≃ Fin (leafCount ws) × Fin B`. -/
def appendBlockEquiv (ws : List ℕ) (B : ℕ) (hB : 0 < B) :
    Fin (leafCount (ws ++ [B])) ≃ Fin (leafCount ws) × Fin B :=
  (Equiv.cast (congrArg Fin (leafCount_append_singleton ws B))).trans (blockIdxEquiv hB)

/-- Explicit `.val` formula for `appendBlockEquiv.symm`. -/
theorem appendBlockEquiv_symm_val (ws : List ℕ) (B : ℕ) (hB : 0 < B)
    (b : Fin (leafCount ws)) (j : Fin B) :
    ((appendBlockEquiv ws B hB).symm (b, j)).1 = b.1 * B + j.1 := by
  change (cast (congrArg Fin (leafCount_append_singleton ws B).symm) (joinIdx b j)).1 = b.1 * B + j.1
  rw [val_cast_fin (h := (leafCount_append_singleton ws B).symm)]; rfl

/-- Explicit `.val` formulas for `appendBlockEquiv`. -/
theorem appendBlockEquiv_val (ws : List ℕ) (B : ℕ) (hB : 0 < B) (i : Fin (leafCount (ws ++ [B]))) :
    (appendBlockEquiv ws B hB i).1.1 = i.1 / B ∧ (appendBlockEquiv ws B hB i).2.1 = i.1 % B :=
  ⟨by change (cast (congrArg Fin (leafCount_append_singleton ws B)) i).1 / B = _
      rw [val_cast_fin (h := leafCount_append_singleton ws B)],
   by change (cast (congrArg Fin (leafCount_append_singleton ws B)) i).1 % B = _
      rw [val_cast_fin (h := leafCount_append_singleton ws B)]⟩

/-- Extract block `b`'s coordinate biases from `q : Fin (leafCount (ws ++ [B])) → ℚ`. -/
def blockQ {ws : List ℕ} {B : ℕ} (hB : 0 < B) (q : Fin (leafCount (ws ++ [B])) → ℚ)
    (b : Fin (leafCount ws)) (j : Fin B) : ℚ :=
  q ((appendBlockEquiv ws B hB).symm (b, j))

/-- Whether block `b` in `ws ++ [B]` already contains a killer leaf fixed to `botIsOr`. -/
def blockHasKiller (topIsOr : Bool) {ws : List ℕ} {B : ℕ} (hB : 0 < B)
    (st : Fin (leafCount (ws ++ [B])) → Option Bool) (b : Fin (leafCount ws)) : Bool :=
  let bot := layerIsOr topIsOr ws.length
  decide (∃ j : Fin B, st ((appendBlockEquiv ws B hB).symm (b, j)) = some bot)

/-- Updated leaf status on `ws` after applying projection `π : Fin (leafCount ws) → BlockProj B`
to the bottom layer `B` of `ws ++ [B]`. -/
def stepSt (topIsOr : Bool) {ws : List ℕ} {B : ℕ} (hB : 0 < B)
    (st : Fin (leafCount (ws ++ [B])) → Option Bool)
    (π : Fin (leafCount ws) → BlockProj B) (b : Fin (leafCount ws)) : Option Bool :=
  let bot := layerIsOr topIsOr ws.length
  if blockHasKiller topIsOr hB st b then
    some bot
  else if (π b).alive then
    if (π b).vec = allFalseVec B then some (!bot) else none
  else if (π b).vec = allFalseVec B then
    some (!bot)
  else
    some bot

/-- Updated leaf rare-event probabilities on `ws` after projection `π`. -/
def stepQ (topIsOr : Bool) {ws : List ℕ} {B : ℕ} (hB : 0 < B)
    (st : Fin (leafCount (ws ++ [B])) → Option Bool)
    (q : Fin (leafCount (ws ++ [B])) → ℚ) (lam alpha qMax : ℚ)
    (π : Fin (leafCount ws) → BlockProj B) (b : Fin (leafCount ws)) : ℚ :=
  if stepSt topIsOr hB st π b = none then
    hybridFreshZeroProb (blockQ hB q b) lam alpha qMax
  else
    0

/-- `stepQ` vanishes on all fixed blocks and stays within `[0, qMax]`. -/
theorem stepQ_inv (topIsOr : Bool) {ws : List ℕ} {B : ℕ} (hB : 0 < B)
    (st : Fin (leafCount (ws ++ [B])) → Option Bool)
    (q : Fin (leafCount (ws ++ [B])) → ℚ) (lam alpha qMax : ℚ)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ qMax) (hqMax0 : 0 ≤ qMax) (hqMax1 : qMax ≤ 1)
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (ha0 : 0 ≤ alpha) (ha1 : alpha ≤ 1)
    (π : Fin (leafCount ws) → BlockProj B) :
    (∀ b, stepSt topIsOr hB st π b ≠ none → stepQ topIsOr hB st q lam alpha qMax π b = 0) ∧
    (∀ b, 0 ≤ stepQ topIsOr hB st q lam alpha qMax π b ∧
      stepQ topIsOr hB st q lam alpha qMax π b ≤ qMax) := by
  have hq1 : ∀ b j, 0 ≤ blockQ hB q b j ∧ blockQ hB q b j ≤ 1 :=
    fun b j => ⟨(hq _).1, le_trans (hq _).2 hqMax1⟩
  constructor
  · intro b hb; unfold stepQ; simp [hb]
  · intro b; unfold stepQ
    split_ifs
    · exact hybridFreshZeroProb_bounds (hq1 b) hlam0 hlam1 ha0 ha1 hqMax0
    · exact ⟨le_rfl, hqMax0⟩

/-- Exact multi-block collapse of `evalPartialSipser` under one round of projection `π`
(on every `π` in the support of `multiProjWeight`). -/
theorem evalPartialSipser_step (topIsOr : Bool) (ws : List ℕ) (B : ℕ) (hB : 0 < B)
    (_hpos : ∀ w ∈ ws, 0 < w)
    (st : Fin (leafCount (ws ++ [B])) → Option Bool)
    (q : Fin (leafCount (ws ++ [B])) → ℚ) (lam alpha qMax : ℚ)
    (hstq : ∀ i, st i ≠ none → q i = 0)
    (π : Fin (leafCount ws) → BlockProj B)
    (hsupp : multiProjWeight (blockQ hB q) lam alpha qMax π ≠ 0)
    (y : Fin (leafCount ws) → Bool) :
    let bot := layerIsOr topIsOr ws.length
    let proj := if !bot then applyDualMultiProj π y else applyMultiProj π y
    evalPartialSipser topIsOr (ws ++ [B]) st
      (fun i => proj (appendBlockEquiv ws B hB i).1 (appendBlockEquiv ws B hB i).2) =
    evalPartialSipser topIsOr ws (stepSt topIsOr hB st π) y := by
  intro bot proj
  -- Helper: on every block `b`, `q b j = 0 → (π b).vec j = false` because `w(π b) ≠ 0`.
  have hvec_zero : ∀ (b : Fin (leafCount ws)) (j : Fin B),
      blockQ hB q b j = 0 → (π b).vec j = false := by
    intro b j hqj
    by_contra htrue
    have hvt : (π b).vec j = true := Bool.eq_true_of_not_eq_false htrue
    have hpw0 : prodWeight (blockQ hB q b) (π b).vec = 0 := by
      unfold prodWeight
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      simp [bernWeight, hvt, hqj]
    have hne : (π b).vec ≠ allFalseVec B := fun h => by
      have := congrFun h j; simp [allFalseVec, hvt] at this
    have hwb0 : hybridBlockProjWeight (blockQ hB q b) lam alpha qMax (π b) = 0 := by
      unfold hybridBlockProjWeight
      split_ifs <;> simp [hpw0]
    apply hsupp
    unfold multiProjWeight
    exact Finset.prod_eq_zero (Finset.mem_univ b) hwb0
  -- Evaluate the bottom `B`-gate on each block `b : Fin (leafCount ws)`.
  have hbot_eq : ∀ b : Fin (leafCount ws),
      (if bot then
        decide (∃ j : Fin B,
          (st ((appendBlockEquiv ws B hB).symm (b, j))).getD (proj b j) = true)
       else
        decide (∀ j : Fin B,
          (st ((appendBlockEquiv ws B hB).symm (b, j))).getD (proj b j) = true)) =
      (stepSt topIsOr hB st π b).getD (y b) := by
    intro b
    unfold stepSt
    dsimp only
    by_cases hk : blockHasKiller topIsOr hB st b = true
    · simp only [hk, ↓reduceIte, Option.getD_some]
      unfold blockHasKiller at hk
      simp only [decide_eq_true_eq] at hk
      rcases hk with ⟨j, hj⟩
      change (if bot then _ else _) = bot
      have hj' : st ((appendBlockEquiv ws B hB).symm (b, j)) = some bot := hj
      cases hbot : bot with
      | true =>
        simp only [↓reduceIte, decide_eq_true_eq]
        exact ⟨j, by rw [hbot] at hj'; simp [hj']⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not]
        intro hall
        have h1 := hall j
        rw [hbot] at hj'
        simp [hj'] at h1
    · have hkf : blockHasKiller topIsOr hB st b = false := Bool.eq_false_iff.mpr hk
      simp only [hkf, Bool.false_eq_true, ↓reduceIte]
      have hleaf_eq : ∀ j : Fin B,
          (st ((appendBlockEquiv ws B hB).symm (b, j))).getD (proj b j) = proj b j := by
        intro j
        cases hstj : st ((appendBlockEquiv ws B hB).symm (b, j)) with
        | none => rfl
        | some v =>
          have hne_bot : v ≠ bot := by
            intro heq; apply hk; unfold blockHasKiller; simp only [decide_eq_true_eq]
            exact ⟨j, by rw [hstj, heq]⟩
          have hv : v = !bot := by cases v <;> cases hbot : bot <;> simp_all
          have hqj : blockQ hB q b j = 0 := hstq _ (by simp [hstj])
          have hvj : (π b).vec j = false := hvec_zero b j hqj
          dsimp only [proj]
          cases hbot : bot with
          | true =>
            rw [hbot] at hv; simp only [hv, Bool.not_true, Option.getD_some,
              Bool.false_eq_true, ↓reduceIte, applyMultiProj, applyBlockProj, hvj]
            cases (π b).alive <;> simp
          | false =>
            rw [hbot] at hv; simp only [hv, Bool.not_false, Option.getD_some,
              ↓reduceIte, applyDualMultiProj, applyDualBlockProj, applyBlockProj, hvj]
            cases (π b).alive <;> simp
      simp_rw [hleaf_eq]
      dsimp only [proj]
      have hbot_eq_aux : ∀ b0 : Bool,
          (if b0 then decide (∃ j : Fin B,
            (if !b0 then applyDualMultiProj π y else applyMultiProj π y) b j = true)
          else decide (∀ j : Fin B,
            (if !b0 then applyDualMultiProj π y else applyMultiProj π y) b j = true)) =
          (if (π b).alive = true then if (π b).vec = allFalseVec B then some !b0 else none
            else if (π b).vec = allFalseVec B then some !b0 else some b0).getD (y b) := by
        intro b0; cases b0 with
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, applyMultiProj]
          rw [orBlock_under_projection]
          cases (π b).alive <;> by_cases hv0 : (π b).vec = allFalseVec B <;> simp [hv0]
        | false =>
          simp only [Bool.not_false, ↓reduceIte, applyDualMultiProj]
          rw [andBlock_under_dualProjection]
          cases (π b).alive <;> by_cases hv0 : (π b).vec = allFalseVec B <;> simp [hv0]
      exact hbot_eq_aux bot
  unfold evalPartialSipser
  have h1 := sipserEval_append_singleton B hB ws topIsOr
    (fun i => (st i).getD (proj (appendBlockEquiv ws B hB i).1 (appendBlockEquiv ws B hB i).2))
  rw [h1]
  congr 1; funext b
  have hcast_eq : ∀ j : Fin B,
      (cast (congrArg Fin (leafCount_append_singleton ws B).symm) (joinIdx b j)) =
      (appendBlockEquiv ws B hB).symm (b, j) := by
    intro j
    apply Fin.ext
    change (cast _ (joinIdx b j) : Fin (leafCount (ws ++ [B]))).1 =
      (cast _ (joinIdx b j) : Fin (leafCount (ws ++ [B]))).1
    rfl
  simp_rw [hcast_eq, Equiv.apply_symm_apply]
  exact hbot_eq b

/-- Recursive expected second moment `𝔼[(P_final)^2]` of the rare-event probability after running
`ws.length - 1` rounds of `hybridBlockProjWeight` (so `ws = [w]` has `0` rounds left, and
`ws = ws_top ++ [B]` averages over `π ~ multiProjWeight`). -/
def finalSecondMoment (topIsOr : Bool) (lam alpha qMax : ℚ) :
    (ws : List ℕ) → (∀ w ∈ ws, 0 < w) →
    (Fin (leafCount ws) → Option Bool) → (Fin (leafCount ws) → ℚ) → ℚ
  | [], _, st, q => (partialRareProb topIsOr [] st q) ^ 2
  | [w], _, st, q => (partialRareProb topIsOr [w] st q) ^ 2
  | w₁ :: w₂ :: rest, hpos, st, q =>
    let ws_top := (w₁ :: w₂ :: rest).dropLast
    let B := (w₁ :: w₂ :: rest).getLast (by simp)
    have hEq : ws_top ++ [B] = w₁ :: w₂ :: rest := List.dropLast_append_getLast (by simp)
    have hB : 0 < B := hpos B (List.getLast_mem (by simp))
    have htop_pos : ∀ w ∈ ws_top, 0 < w := fun w hw => hpos w (List.dropLast_subset _ hw)
    let st' : Fin (leafCount (ws_top ++ [B])) → Option Bool :=
      fun i => st (cast (congrArg Fin (congrArg leafCount hEq)) i)
    let q' : Fin (leafCount (ws_top ++ [B])) → ℚ :=
      fun i => q (cast (congrArg Fin (congrArg leafCount hEq)) i)
    ∑ π : Fin (leafCount ws_top) → BlockProj B,
      multiProjWeight (blockQ hB q') lam alpha qMax π *
      finalSecondMoment topIsOr lam alpha qMax ws_top htop_pos
        (stepSt topIsOr hB st' π) (stepQ topIsOr hB st' q' lam alpha qMax π)
termination_by ws => ws.length
decreasing_by simp

/-- Single-round expectation of `partialRareProb` over `π ~ multiProjWeight` is an EXACT martingale!
Also proves that `partialRareProb` factors cleanly across blocks of `ws_top ++ [B]`. -/
theorem partialRareProb_append_step_eq (topIsOr : Bool) (ws : List ℕ) (B : ℕ) (hB : 0 < B)
    (st : Fin (leafCount (ws ++ [B])) → Option Bool)
    (q : Fin (leafCount (ws ++ [B])) → ℚ) (lam alpha qMax : ℚ) :
    ∀ (π : Fin (leafCount ws) → BlockProj B),
      partialRareProb topIsOr ws (stepSt topIsOr hB st π) (stepQ topIsOr hB st q lam alpha qMax π) =
      partialRareProb topIsOr ws (fun _ => none)
        (fun b => if blockHasKiller topIsOr hB st b then 0
          else blockCondRareProb (blockQ hB q b) lam alpha qMax (π b)) := by
  intro π
  have hgen : ∀ (tO : Bool) (us : List ℕ)
      (st0 : Fin (leafCount us) → Option Bool) (q0 q1 : Fin (leafCount us) → ℚ),
      (∀ b, (match st0 b with
        | none => q0 b
        | some v => if v = !(layerIsOr tO us.length) then 1 else 0) = q1 b) →
      partialRareProb tO us st0 q0 = partialRareProb tO us (fun _ => none) q1 := by
    intro tO us
    induction us generalizing tO with
    | nil =>
      intro st0 q0 q1 hmatch; unfold partialRareProb
      simpa [layerIsOr] using hmatch ⟨0, by simp [leafCount]⟩
    | cons w rest ih =>
      intro st0 q0 q1 hmatch; unfold partialRareProb
      apply Finset.prod_congr rfl; intro b _; congr 1
      apply ih (!tO); intro j
      have h1 := hmatch (joinIdx b j); rw [List.length_cons, layerIsOr_succ] at h1; exact h1
  apply hgen topIsOr ws; intro b
  by_cases hk : blockHasKiller topIsOr hB st b = true
  · simp [stepSt, hk]
  · have hkf : blockHasKiller topIsOr hB st b = false := Bool.eq_false_iff.mpr hk
    simp only [stepQ, stepSt, blockCondRareProb, hkf, Bool.false_eq_true, ↓reduceIte]
    cases (π b).alive <;> by_cases hv0 : (π b).vec = allFalseVec B <;> simp [hv0]

/-- Exact formula for `partialRareProb topIsOr (ws ++ [B])` in terms of block rare probabilities. -/
theorem partialRareProb_append_eq (topIsOr : Bool) (ws : List ℕ) (B : ℕ) (hB : 0 < B)
    (st : Fin (leafCount (ws ++ [B])) → Option Bool)
    (q : Fin (leafCount (ws ++ [B])) → ℚ)
    (hstq : ∀ i, st i ≠ none → q i = 0) :
    partialRareProb topIsOr (ws ++ [B]) st q =
      partialRareProb topIsOr ws (fun _ => none)
        (fun b => if blockHasKiller topIsOr hB st b then 0
          else blockZeroProb (blockQ hB q b)) := by
  induction ws generalizing topIsOr with
  | nil =>
    unfold partialRareProb
    simp only [List.nil_append]
    have hcard : ∀ j : Fin B,
        (1 - partialRareProb (!topIsOr) []
          (fun k => st (joinIdx j k)) (fun k => q (joinIdx j k))) =
        (match st ((appendBlockEquiv [] B hB).symm (⟨0, by simp [leafCount]⟩, j)) with
         | none => 1 - blockQ hB q ⟨0, by simp [leafCount]⟩ j
         | some v => if v = topIsOr then 0 else 1) := by
      intro j
      have hidx : (joinIdx j (⟨0, by simp [leafCount]⟩ : Fin (leafCount [])) :
            Fin (leafCount ([] ++ [B]))) =
          (appendBlockEquiv [] B hB).symm (⟨0, by simp [leafCount]⟩, j) := by
        apply Fin.ext; rw [appendBlockEquiv_symm_val]; simp [joinIdx, leafCount]
      unfold partialRareProb blockQ
      change (1 - match st (joinIdx j ⟨0, by simp [leafCount]⟩) with
          | none => q (joinIdx j ⟨0, by simp [leafCount]⟩)
          | some v => if v = !!topIsOr then 1 else 0) = _
      rw [hidx]
      cases st ((appendBlockEquiv [] B hB).symm (⟨0, by simp [leafCount]⟩, j)) with
      | none => simp
      | some v => cases v <;> cases topIsOr <;> simp
    simp_rw [hcard]
    by_cases hk : blockHasKiller topIsOr hB st ⟨0, by simp [leafCount]⟩ = true
    · simp only [hk, ↓reduceIte]
      unfold blockHasKiller at hk
      simp only [List.length_nil, layerIsOr, Nat.zero_mod, ↓reduceIte, decide_eq_true_eq] at hk
      rcases hk with ⟨j, hj⟩
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
    · have hkf : blockHasKiller topIsOr hB st ⟨0, by simp [leafCount]⟩ = false :=
        Bool.eq_false_iff.mpr hk
      simp only [hkf, Bool.false_eq_true, ↓reduceIte, blockZeroProb]
      apply Finset.prod_congr rfl; intro j _
      cases hst : st ((appendBlockEquiv [] B hB).symm (⟨0, by simp [leafCount]⟩, j)) with
      | none => rfl
      | some v =>
        have hne : v ≠ topIsOr := by
          intro heq; apply hk; unfold blockHasKiller
          simp only [List.length_nil, layerIsOr, Nat.zero_mod, ↓reduceIte, decide_eq_true_eq]
          exact ⟨j, by rw [hst, heq]⟩
        have hq0 : blockQ hB q ⟨0, by simp [leafCount]⟩ j = 0 := hstq _ (by simp [hst])
        simp [hne, hq0]
  | cons w rest ih =>
    simp only [List.cons_append]
    unfold partialRareProb
    apply Finset.prod_congr rfl; intro b _; congr 1
    have hidx_eq : ∀ (j : Fin (leafCount (rest ++ [B]))),
        (appendBlockEquiv (w :: rest) B hB (joinIdx b j)).1 =
          joinIdx b (appendBlockEquiv rest B hB j).1 ∧
        (appendBlockEquiv (w :: rest) B hB (joinIdx b j)).2 =
          (appendBlockEquiv rest B hB j).2 := by
      intro j
      have hdiv : (b.1 * (leafCount rest * B) + j.1) / B = b.1 * leafCount rest + j.1 / B := by
        have : b.1 * (leafCount rest * B) + j.1 = B * (b.1 * leafCount rest) + j.1 := by ring
        rw [this, Nat.mul_add_div hB]
      have hmod : (b.1 * (leafCount rest * B) + j.1) % B = j.1 % B := by
        have : b.1 * (leafCount rest * B) + j.1 = B * (b.1 * leafCount rest) + j.1 := by ring
        rw [this, Nat.mul_add_mod]
      have hval1 := appendBlockEquiv_val (w :: rest) B hB
        (joinIdx b j : Fin (leafCount ((w :: rest) ++ [B])))
      have hval2 := appendBlockEquiv_val rest B hB j
      have hmul_lc : b.1 * leafCount (rest ++ [B]) = b.1 * (leafCount rest * B) :=
        congrArg (b.1 * ·) (leafCount_append_singleton rest B)
      constructor <;> apply Fin.ext
      · change (appendBlockEquiv (w :: rest) B hB (joinIdx b j)).1.1 =
          b.1 * leafCount rest + (appendBlockEquiv rest B hB j).1.1
        rw [hval1.1, hval2.1]; simp only [joinIdx]
        change (b.1 * leafCount (rest ++ [B]) + j.1) / B = _; rw [hmul_lc]; exact hdiv
      · rw [hval1.2, hval2.2]; simp only [joinIdx]
        change (b.1 * leafCount (rest ++ [B]) + j.1) % B = _; rw [hmul_lc]; exact hmod
    have hsymm_eq : ∀ (r : Fin (leafCount rest)) (j : Fin B),
        (joinIdx b ((appendBlockEquiv rest B hB).symm (r, j)) : Fin (leafCount (w :: rest ++ [B]))) =
        (appendBlockEquiv (w :: rest) B hB).symm (joinIdx b r, j) := by
      intro r j
      apply (appendBlockEquiv (w :: rest) B hB).injective
      rw [Equiv.apply_symm_apply]
      have ⟨h1, h2⟩ := hidx_eq ((appendBlockEquiv rest B hB).symm (r, j))
      rw [Equiv.apply_symm_apply] at h1 h2
      exact Prod.ext h1 h2
    rw [ih (!topIsOr) (fun j => st (joinIdx b j)) (fun j => q (joinIdx b j))
        (fun j hj => hstq _ hj)]
    congr 1; funext r
    have hkill : blockHasKiller (!topIsOr) hB (fun j => st (joinIdx b j)) r =
        blockHasKiller topIsOr hB st (joinIdx b r) := by
      unfold blockHasKiller
      simp_rw [hsymm_eq, List.length_cons, layerIsOr_succ]
    have hbq : blockQ hB (fun j => q (joinIdx b j)) r = blockQ hB q (joinIdx b r) := by
      funext j; unfold blockQ; exact congrArg q (hsymm_eq r j)
    rw [hkill, hbq]

/-- Expectation of `partialRareProb` over any product measure on leaf values `X_b` equals
`partialRareProb` evaluated at the means `𝔼[X_b]`. -/
theorem expect_partialRareProb_eq {P : Type*} [Fintype P] :
    ∀ (topIsOr : Bool) (ws : List ℕ) (_hpos : ∀ w ∈ ws, 0 < w)
      (w : Fin (leafCount ws) → P → ℚ)
      (_hsum : ∀ b, ∑ p : P, w b p = 1)
      (X : Fin (leafCount ws) → P → ℚ),
      ∑ π : Fin (leafCount ws) → P, (∏ b, w b (π b)) *
        partialRareProb topIsOr ws (fun _ => none) (fun b => X b (π b)) =
      partialRareProb topIsOr ws (fun _ => none) (fun b => ∑ p : P, w b p * X b p)
  | topIsOr, [], _, w, _, X => by
    unfold partialRareProb
    let e : (Fin (leafCount []) → P) ≃ P :=
      { toFun := fun π => π ⟨0, by simp [leafCount]⟩
        invFun := fun p _ => p
        left_inv := fun π => by
          funext b
          have hb : b = ⟨0, by simp [leafCount]⟩ :=
            Fin.ext (by have := b.2; simp [leafCount] at this; omega)
          rw [hb]
        right_inv := fun _ => rfl }
    rw [Fintype.sum_equiv e _ (fun p => w ⟨0, by simp [leafCount]⟩ p * X ⟨0, by simp [leafCount]⟩ p)]
    intro π
    have hcard : (Finset.univ : Finset (Fin (leafCount []))) = {⟨0, by simp [leafCount]⟩} := by
      ext i; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Fin.ext (by have := i.2; simp [leafCount] at this; omega)
    simp only [hcard, Finset.prod_singleton, e, Equiv.coe_fn_mk]
  | topIsOr, m :: rest, hpos, w, hsum, X => by
    have hrest_pos : ∀ r ∈ rest, 0 < r := fun r hr => hpos r (List.mem_cons_of_mem _ hr)
    have hrc_pos : 0 < leafCount rest := leafCount_pos rest hrest_pos
    let e : (Fin (m * leafCount rest) → P) ≃ (Fin m → Fin (leafCount rest) → P) :=
      { toFun := fun π b j => π (joinIdx b j)
        invFun := fun f i => f (splitIdx hrc_pos i).1 (splitIdx hrc_pos i).2
        left_inv := fun π => by funext i; exact congrArg π ((blockIdxEquiv hrc_pos).left_inv i)
        right_inv := fun f => by
          funext b j
          have h : splitIdx hrc_pos (joinIdx b j) = (b, j) := (blockIdxEquiv hrc_pos).right_inv (b, j)
          dsimp only; rw [congrArg Prod.fst h, congrArg Prod.snd h] }
    have hfactor : ∀ π : Fin (m * leafCount rest) → P,
        (∏ i : Fin (m * leafCount rest), w i (π i)) =
        ∏ b : Fin m, ∏ j : Fin (leafCount rest), w (joinIdx b j) (e π b j) := by
      intro π
      have hpe := Fintype.prod_equiv (blockIdxEquiv hrc_pos)
        (fun i : Fin (m * leafCount rest) => w i (π i))
        (fun p : Fin m × Fin (leafCount rest) => w (joinIdx p.1 p.2) (e π p.1 p.2))
        (fun i => by
          have hi : joinIdx (splitIdx hrc_pos i).1 (splitIdx hrc_pos i).2 = i :=
            (blockIdxEquiv hrc_pos).left_inv i
          change w i (π i) = w (joinIdx (splitIdx hrc_pos i).1 (splitIdx hrc_pos i).2)
            (π (joinIdx (splitIdx hrc_pos i).1 (splitIdx hrc_pos i).2))
          rw [hi])
      exact hpe.trans (Fintype.prod_prod_type _)
    unfold partialRareProb
    have hse := Fintype.sum_equiv e
      (fun π : Fin (m * leafCount rest) → P => (∏ i : Fin (m * leafCount rest), w i (π i)) *
        ∏ b : Fin m, (1 - partialRareProb (!topIsOr) rest (fun _ => none)
          (fun j => X (joinIdx b j) (π (joinIdx b j)))))
      (fun f : Fin m → Fin (leafCount rest) → P =>
        ∏ b : Fin m, ((∏ j : Fin (leafCount rest), w (joinIdx b j) (f b j)) *
          (1 - partialRareProb (!topIsOr) rest (fun _ => none)
            (fun j => X (joinIdx b j) (f b j)))))
      (fun π => by rw [hfactor π, ← Finset.prod_mul_distrib]; rfl)
    change (∑ π : Fin (m * leafCount rest) → P, (∏ i : Fin (m * leafCount rest), w i (π i)) *
        ∏ b : Fin m, (1 - partialRareProb (!topIsOr) rest (fun _ => none)
          (fun j => X (joinIdx b j) (π (joinIdx b j))))) = _
    rw [hse]
    rw [← Fintype.prod_sum (fun (b : Fin m) (g : Fin (leafCount rest) → P) =>
      (∏ j : Fin (leafCount rest), w (joinIdx b j) (g j)) *
        (1 - partialRareProb (!topIsOr) rest (fun _ => none) (fun j => X (joinIdx b j) (g j))))]
    apply Finset.prod_congr rfl; intro b _
    have h1 : ∑ g : Fin (leafCount rest) → P,
        (∏ j : Fin (leafCount rest), w (joinIdx b j) (g j)) *
        (1 - partialRareProb (!topIsOr) rest (fun _ => none)
          (fun j => X (joinIdx b j) (g j))) =
        (∑ g : Fin (leafCount rest) → P, ∏ j, w (joinIdx b j) (g j)) -
        (∑ g : Fin (leafCount rest) → P, (∏ j, w (joinIdx b j) (g j)) *
          partialRareProb (!topIsOr) rest (fun _ => none)
            (fun j => X (joinIdx b j) (g j))) := by
      rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro g _; ring
    rw [h1, ← Fintype.prod_sum]
    have hsum1 : ∏ j : Fin (leafCount rest), ∑ p : P, w (joinIdx b j) p = 1 :=
      Finset.prod_eq_one (fun j _ => hsum _)
    rw [hsum1, expect_partialRareProb_eq (!topIsOr) rest hrest_pos
      (fun j => w (joinIdx b j)) (fun j => hsum _) (fun j => X (joinIdx b j))]

/-- **Exact Single-Round Martingale Property** of `partialRareProb`. -/
theorem partialRareProb_martingale (topIsOr : Bool) (ws : List ℕ) (B : ℕ) (hB : 0 < B)
    (hpos : ∀ w ∈ ws, 0 < w)
    (st : Fin (leafCount (ws ++ [B])) → Option Bool)
    (q : Fin (leafCount (ws ++ [B])) → ℚ) (lam alpha qMax : ℚ)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ qMax) (hqMax0 : 0 < qMax) (hqMax1 : qMax ≤ 1)
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (ha0 : 0 ≤ alpha) (ha1 : alpha ≤ 1)
    (hlq : lam * qMax ≤ 1 / 2)
    (hstq : ∀ i, st i ≠ none → q i = 0) :
    ∑ π : Fin (leafCount ws) → BlockProj B,
      multiProjWeight (blockQ hB q) lam alpha qMax π *
      partialRareProb topIsOr ws (stepSt topIsOr hB st π) (stepQ topIsOr hB st q lam alpha qMax π) =
    partialRareProb topIsOr (ws ++ [B]) st q := by
  have hq1 : ∀ b j, 0 ≤ blockQ hB q b j ∧ blockQ hB q b j ≤ 1 :=
    fun b j => ⟨(hq _).1, le_trans (hq _).2 hqMax1⟩
  simp_rw [partialRareProb_append_step_eq topIsOr ws B hB st q lam alpha qMax]
  rw [partialRareProb_append_eq topIsOr ws B hB st q hstq]
  have hexp := expect_partialRareProb_eq topIsOr ws hpos
    (fun b => hybridBlockProjWeight (blockQ hB q b) lam alpha qMax)
    (fun b => sum_hybridBlockProjWeight_eq_one (blockQ hB q b) lam alpha qMax)
    (fun b p => if blockHasKiller topIsOr hB st b then 0
      else blockCondRareProb (blockQ hB q b) lam alpha qMax p)
  rw [show (∑ π : Fin (leafCount ws) → BlockProj B,
      multiProjWeight (blockQ hB q) lam alpha qMax π *
      partialRareProb topIsOr ws (fun _ => none)
        (fun b => if blockHasKiller topIsOr hB st b then 0
          else blockCondRareProb (blockQ hB q b) lam alpha qMax (π b))) =
      partialRareProb topIsOr ws (fun _ => none)
        (fun b => ∑ p : BlockProj B,
          hybridBlockProjWeight (blockQ hB q b) lam alpha qMax p *
          (if blockHasKiller topIsOr hB st b then 0
            else blockCondRareProb (blockQ hB q b) lam alpha qMax p)) from hexp]
  congr 1; funext b
  by_cases hk : blockHasKiller topIsOr hB st b = true
  · simp [hk]
  · have hkf : blockHasKiller topIsOr hB st b = false := Bool.eq_false_iff.mpr hk
    simp only [hkf, Bool.false_eq_true, ↓reduceIte]
    exact (blockProj_condProb_moments (hq1 b) hlam0 hlam1 ha0 ha1 hqMax0 hqMax1 hlq).1

/-- Key structural factorization of `finalSecondMoment` across the `w` children of the root gate
`w :: rest` (`rest ≠ []`): because the projections in disjoint subtrees are independent, the
second moment of `∏_{b : Fin w} (1 - Y_b)` equals `∏_{b : Fin w} (1 - 2 * 𝔼[Y_b] + 𝔼[Y_b²])`,
where each child `Y_b` is the `blockCondRareProb` of the last round applied to the child's
collapsed height-1 gate! -/
theorem secondMoment_root_factor {P : Type*} [Fintype P] {w : ℕ}
    (μ : Fin w → ℚ) (M₂ : Fin w → ℚ)
    (wt : Fin w → P → ℚ) (Y : Fin w → P → ℚ)
    (hsum : ∀ b, ∑ p : P, wt b p = 1)
    (hE1 : ∀ b, ∑ p : P, wt b p * Y b p = μ b)
    (hE2 : ∀ b, ∑ p : P, wt b p * (Y b p) ^ 2 ≤ M₂ b)
    (hpos : ∀ b, 0 ≤ 1 - 2 * μ b + (∑ p : P, wt b p * (Y b p) ^ 2)) :
    ∑ π : Fin w → P, (∏ b : Fin w, wt b (π b)) * (∏ b : Fin w, (1 - Y b (π b))) ^ 2 ≤
      ∏ b : Fin w, (1 - 2 * μ b + M₂ b) := by
  have hrew : ∀ π : Fin w → P,
      (∏ b : Fin w, wt b (π b)) * (∏ b : Fin w, (1 - Y b (π b))) ^ 2 =
      ∏ b : Fin w, (wt b (π b) * (1 - Y b (π b)) ^ 2) := fun π => by
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  simp_rw [hrew]
  rw [← Fintype.prod_sum (fun b p => wt b p * (1 - Y b p) ^ 2)]
  have hsingle : ∀ b : Fin w,
      ∑ p : P, wt b p * (1 - Y b p) ^ 2 =
        1 - 2 * μ b + ∑ p : P, wt b p * (Y b p) ^ 2 := by
    intro b
    have hexp : ∀ p : P, wt b p * (1 - Y b p) ^ 2 =
        wt b p - 2 * (wt b p * Y b p) + wt b p * (Y b p) ^ 2 := fun p => by ring
    simp_rw [hexp]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum b, hE1 b]
  simp_rw [hsingle]
  exact rat_prod_le_prod Finset.univ _ _ (fun b _ => hpos b) (fun b _ => by linarith [hE2 b])

/-- Recursive second-moment bound for the final single-gate probability of ANY balanced Sipser tree
`ws` (`ws.length ≥ 1`): proves simultaneously for every `ws` that:
1. Every child probability stays bounded by `targetBias m`,
2. `finalSecondMoment topIsOr lam alpha qMax ws hpos (fun _ => none) (fun _ => q₀) ≤ (1 + ρ) * μ²`
   where `ρ = 256 * m * (1 / 2)^m ≤ 1` (for `m ≥ 12`), completely INDEPENDENT of `ws.length`! -/
theorem finalSecondMoment_contraction_step {w : ℕ} {m : ℕ} (hm : 12 ≤ m)
    (hw_le : w ≤ 16 * m * 2 ^ (8 * m))
    (μ : Fin w → ℚ) (hμ0 : ∀ b, 0 ≤ μ b) (hμ_le : ∀ b, μ b ≤ targetBias m)
    (M₂ : Fin w → ℚ) (hM₂0 : ∀ b, 0 ≤ M₂ b)
    (hM₂_le : ∀ b, M₂ b ≤ (1 / 2 : ℚ) ^ m * μ b + 2 * (μ b) ^ 2 / ((1 / 2 : ℚ) ^ (6 * m))) :
    ∏ b : Fin w, (1 - 2 * μ b + M₂ b) ≤
      (1 + 256 * (m : ℚ) * (1 / 2 : ℚ) ^ m) * (∏ b : Fin w, (1 - μ b)) ^ 2 := by
  have hm1 : 1 ≤ m := by omega
  have htb : targetBias m ≤ 1 / 256 := targetBias_le_inv256 hm1
  have h1m_ge : ∀ b : Fin w, (1 / 2 : ℚ) ≤ 1 - μ b := fun b => by linarith [hμ_le b]
  have h1m_sq_ge : ∀ b : Fin w, (1 / 4 : ℚ) ≤ (1 - μ b) ^ 2 := fun b => by nlinarith [h1m_ge b]
  have hpow2m : (2 : ℚ) ^ (8 * m) * (1 / 2 : ℚ) ^ (8 * m) = 1 := by rw [← mul_pow]; norm_num
  have hpow_m_le : (1 / 2 : ℚ) ^ m ≤ 1 / 4096 :=
    le_trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) hm) (by norm_num)
  have hM₂_num : ∀ b : Fin w, M₂ b ≤ 2 * (1 / 2 : ℚ) ^ (9 * m) := by
    intro b
    have h1 : (1 / 2 : ℚ) ^ m * μ b ≤ (1 / 2 : ℚ) ^ (9 * m) := by
      calc (1 / 2 : ℚ) ^ m * μ b ≤ (1 / 2 : ℚ) ^ m * targetBias m :=
            mul_le_mul_of_nonneg_left (hμ_le b) (by positivity)
        _ = (1 / 2 : ℚ) ^ (9 * m) := by unfold targetBias; rw [← pow_add]; congr 1; omega
    have h2 : 2 * (μ b) ^ 2 / ((1 / 2 : ℚ) ^ (6 * m)) ≤ (1 / 2 : ℚ) ^ (9 * m) := by
      have hsq : (μ b) ^ 2 ≤ (targetBias m) ^ 2 := by
        have := hμ_le b; have := hμ0 b; nlinarith
      have hdiv : 2 * (μ b) ^ 2 / ((1 / 2 : ℚ) ^ (6 * m)) ≤
          2 * (targetBias m) ^ 2 / ((1 / 2 : ℚ) ^ (6 * m)) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      have heq : 2 * (targetBias m) ^ 2 / ((1 / 2 : ℚ) ^ (6 * m)) =
          2 * (1 / 2 : ℚ) ^ m * (1 / 2 : ℚ) ^ (9 * m) := by
        unfold targetBias
        have h16 : ((1 / 2 : ℚ) ^ (8 * m)) ^ 2 = (1 / 2 : ℚ) ^ (16 * m) := by
          rw [← pow_mul]; congr 1; omega
        have hsp : (1 / 2 : ℚ) ^ (16 * m) = (1 / 2 : ℚ) ^ (10 * m) * (1 / 2 : ℚ) ^ (6 * m) := by
          rw [← pow_add]; congr 1; omega
        have hsp2 : (1 / 2 : ℚ) ^ (10 * m) = (1 / 2 : ℚ) ^ m * (1 / 2 : ℚ) ^ (9 * m) := by
          rw [← pow_add]; congr 1; omega
        have hne6 : (1 / 2 : ℚ) ^ (6 * m) ≠ 0 := by positivity
        rw [h16, hsp, mul_div_assoc, mul_div_assoc, div_self hne6, mul_one, hsp2]; ring
      have h2m : 2 * (1 / 2 : ℚ) ^ m ≤ 1 := by linarith [hpow_m_le]
      linarith [mul_le_mul_of_nonneg_right h2m (pow_nonneg (show (0 : ℚ) ≤ 1 / 2 by norm_num) (9 * m))]
    linarith [hM₂_le b]
  let c : Fin w → ℚ := fun _ => 8 * (1 / 2 : ℚ) ^ (9 * m)
  have hfac_le : ∀ b : Fin w, 1 - 2 * μ b + M₂ b ≤ (1 - μ b) ^ 2 * (1 + c b) := fun b => by
    have hM := hM₂_num b; have hsq := h1m_sq_ge b
    have h1 : M₂ b ≤ (1 - μ b) ^ 2 * c b := by
      dsimp only [c]; nlinarith [pow_nonneg (show (0 : ℚ) ≤ 1 / 2 by norm_num) (9 * m)]
    have h2 : 1 - 2 * μ b + M₂ b = (1 - μ b) ^ 2 + (M₂ b - (μ b) ^ 2) := by ring
    nlinarith [sq_nonneg (μ b)]
  have hsum_c : ∑ b : Fin w, c b ≤ 128 * (m : ℚ) * (1 / 2 : ℚ) ^ m := by
    dsimp only [c]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hwQ : (w : ℚ) ≤ 16 * (m : ℚ) * (2 : ℚ) ^ (8 * m) := by exact_mod_cast hw_le
    have h9 : (1 / 2 : ℚ) ^ (9 * m) = (1 / 2 : ℚ) ^ (8 * m) * (1 / 2 : ℚ) ^ m := by
      rw [← pow_add]; congr 1; omega
    calc (w : ℚ) * (8 * (1 / 2 : ℚ) ^ (9 * m))
        ≤ (16 * (m : ℚ) * (2 : ℚ) ^ (8 * m)) * (8 * (1 / 2 : ℚ) ^ (9 * m)) :=
          mul_le_mul_of_nonneg_right hwQ (by positivity)
      _ = 128 * (m : ℚ) * ((2 : ℚ) ^ (8 * m) * (1 / 2 : ℚ) ^ (8 * m)) * (1 / 2 : ℚ) ^ m := by
          rw [h9]; ring
      _ = 128 * (m : ℚ) * (1 / 2 : ℚ) ^ m := by rw [hpow2m, mul_one]
  have h256m : 256 * m ≤ 2 ^ m := by
    have hind : ∀ k : ℕ, 256 * (k + 12) ≤ 2 ^ (k + 12) := fun k => by
      induction k with
      | zero => norm_num
      | succ k ih => rw [show k + 1 + 12 = (k + 12) + 1 by omega, pow_succ]; omega
    have h := hind (m - 12); rwa [Nat.sub_add_cancel hm] at h
  have hsum_half : ∑ b : Fin w, c b ≤ 1 / 2 := by
    have h256Q : 256 * (m : ℚ) ≤ (2 : ℚ) ^ m := by exact_mod_cast h256m
    have hmul : (2 : ℚ) ^ m * (1 / 2 : ℚ) ^ m = 1 := by rw [← mul_pow]; norm_num
    have := mul_le_mul_of_nonneg_right h256Q (pow_nonneg (show (0 : ℚ) ≤ 1 / 2 by norm_num) m)
    linarith
  have hprod_c := prod_one_add_le_one_add_two_sum Finset.univ c
    (fun _ _ => by dsimp [c]; positivity) hsum_half
  calc ∏ b : Fin w, (1 - 2 * μ b + M₂ b)
      ≤ ∏ b : Fin w, ((1 - μ b) ^ 2 * (1 + c b)) :=
        rat_prod_le_prod Finset.univ _ _ (fun b _ => by linarith [hμ_le b, hM₂0 b]) (fun b _ => hfac_le b)
    _ = (∏ b : Fin w, (1 - μ b)) ^ 2 * (∏ b : Fin w, (1 + c b)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_pow]
    _ ≤ (∏ b : Fin w, (1 - μ b)) ^ 2 * (1 + 2 * ∑ b : Fin w, c b) :=
        mul_le_mul_of_nonneg_left hprod_c (sq_nonneg _)
    _ ≤ (∏ b : Fin w, (1 - μ b)) ^ 2 * (1 + 256 * (m : ℚ) * (1 / 2 : ℚ) ^ m) :=
        mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    _ = (1 + 256 * (m : ℚ) * (1 / 2 : ℚ) ^ m) * (∏ b : Fin w, (1 - μ b)) ^ 2 := by ring

/-! ### Section 3: Exact Recursive Second Moment Bound for All Sipser Trees -/

/-- `finalSecondMoment` is always nonnegative. -/
theorem finalSecondMoment_nonneg (topIsOr : Bool) (lam alpha qMax : ℚ)
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (ha0 : 0 ≤ alpha) (ha1 : alpha ≤ 1)
    (hqMax0 : 0 ≤ qMax) (hqMax1 : qMax ≤ 1) :
    ∀ (ws : List ℕ) (hpos : ∀ w ∈ ws, 0 < w)
      (st : Fin (leafCount ws) → Option Bool) (q : Fin (leafCount ws) → ℚ),
      (∀ i, 0 ≤ q i ∧ q i ≤ qMax) →
      0 ≤ finalSecondMoment topIsOr lam alpha qMax ws hpos st q
  | [], _, _, _, _ => by unfold finalSecondMoment; exact sq_nonneg _
  | [_], _, _, _, _ => by unfold finalSecondMoment; exact sq_nonneg _
  | w₁ :: w₂ :: rest, hpos, st, q, hq => by
    unfold finalSecondMoment
    dsimp only
    let ws_top := (w₁ :: w₂ :: rest).dropLast
    let B := (w₁ :: w₂ :: rest).getLast (by simp)
    have hEq : ws_top ++ [B] = w₁ :: w₂ :: rest := List.dropLast_append_getLast (by simp)
    have hB : 0 < B := hpos B (List.getLast_mem (by simp))
    have hq1 : ∀ (b : Fin (leafCount ws_top)) (j : Fin B),
        0 ≤ blockQ hB (fun i => q (cast (congrArg Fin (congrArg leafCount hEq)) i)) b j ∧
        blockQ hB (fun i => q (cast (congrArg Fin (congrArg leafCount hEq)) i)) b j ≤ 1 :=
      fun b j => ⟨(hq _).1, le_trans (hq _).2 hqMax1⟩
    apply Finset.sum_nonneg; intro π _
    apply mul_nonneg
    · exact multiProjWeight_nonneg hq1 (le_of_lt hlam0) hlam1 ha0 ha1 π
    · exact finalSecondMoment_nonneg topIsOr lam alpha qMax hlam0 hlam1 ha0 ha1 hqMax0 hqMax1
        ws_top _ _ _ (stepQ_inv topIsOr hB _ _ lam alpha qMax (fun i => hq _) hqMax0 hqMax1
          hlam0 hlam1 ha0 ha1 π).2
termination_by ws => ws.length
decreasing_by simp

/-- Helper: unfolding `finalSecondMoment` on `ws_top ++ [B]` (`ws_top ≠ []`). -/
theorem finalSecondMoment_append (topIsOr : Bool) (lam alpha qMax : ℚ)
    (ws_top : List ℕ) (hne : ws_top ≠ []) (B : ℕ) (hB : 0 < B)
    (htop_pos : ∀ w ∈ ws_top, 0 < w)
    (st : Fin (leafCount (ws_top ++ [B])) → Option Bool)
    (q : Fin (leafCount (ws_top ++ [B])) → ℚ) :
    let hpos : ∀ w ∈ ws_top ++ [B], 0 < w := fun w hw => by
      rcases List.mem_append.mp hw with h1 | h2
      · exact htop_pos w h1
      · simp only [List.mem_singleton] at h2; subst h2; exact hB
    finalSecondMoment topIsOr lam alpha qMax (ws_top ++ [B]) hpos st q =
      ∑ π : Fin (leafCount ws_top) → BlockProj B,
        multiProjWeight (blockQ hB q) lam alpha qMax π *
        finalSecondMoment topIsOr lam alpha qMax ws_top htop_pos
          (stepSt topIsOr hB st π) (stepQ topIsOr hB st q lam alpha qMax π) := by
  intro hpos
  cases ws_top with
  | nil => exact absurd rfl hne
  | cons w₁ r =>
    have hgen : ∀ (L : List ℕ) (ws' : List ℕ) (B' : ℕ) (hL : L = ws' ++ [B'])
        (hB' : 0 < B') (htp' : ∀ w ∈ ws', 0 < w)
        (hp : ∀ w ∈ L, 0 < w) (stL : Fin (leafCount L) → Option Bool)
        (qL : Fin (leafCount L) → ℚ),
        ws' ≠ [] →
        finalSecondMoment topIsOr lam alpha qMax L hp stL qL =
        ∑ π : Fin (leafCount ws') → BlockProj B',
          multiProjWeight (blockQ hB' (fun i => qL (cast (congrArg Fin (congrArg leafCount hL.symm)) i)))
            lam alpha qMax π *
          finalSecondMoment topIsOr lam alpha qMax ws' htp'
            (stepSt topIsOr hB' (fun i => stL (cast (congrArg Fin (congrArg leafCount hL.symm)) i)) π)
            (stepQ topIsOr hB' (fun i => stL (cast (congrArg Fin (congrArg leafCount hL.symm)) i))
              (fun i => qL (cast (congrArg Fin (congrArg leafCount hL.symm)) i)) lam alpha qMax π) := by
      intro L ws' B' hL hB' htp' hp stL qL hws'ne
      cases L with
      | nil => simp at hL
      | cons a l1 =>
        cases l1 with
        | nil =>
          have hlen := congrArg List.length hL
          have hpos_len : 0 < ws'.length := List.length_pos_of_ne_nil hws'ne
          simp only [List.length_singleton, List.length_append] at hlen; omega
        | cons b l2 =>
          have hdl : (a :: b :: l2).dropLast = ws' := by
            rw [hL, List.dropLast_append_of_ne_nil (by simp : ([B'] : List ℕ) ≠ [])]; simp
          have hgl : (a :: b :: l2).getLast (by simp) = B' := by
            have : ∀ (l : List ℕ) (hne' : l ≠ []), l = ws' ++ [B'] → l.getLast hne' = B' := by
              intro l hne' hl; subst hl; exact List.getLast_append_singleton (l := ws')
            exact this (a :: b :: l2) (by simp) hL
          subst hdl; subst hgl
          conv_lhs => unfold finalSecondMoment
    exact hgen ((w₁ :: r) ++ [B]) (w₁ :: r) B rfl hB htop_pos hpos st q (by simp)

/-- Subtree factorization of `finalSecondMoment` on `w :: rest` (`rest ≠ []`):
proved by induction on `rest.length` using `secondMoment_root_factor`, `blockProj_condProb_moments`,
and `partialRareProb_martingale`. -/
theorem finalSecondMoment_factor_cons (topIsOr : Bool) (lam alpha qMax : ℚ)
    (hqMax0 : 0 < qMax) (hqMax1 : qMax ≤ 1)
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (ha0 : 0 ≤ alpha) (ha1 : alpha ≤ 1)
    (hlq : lam * qMax ≤ 1 / 2) :
    ∀ (n : ℕ) (w : ℕ) (hw : 0 < w) (rest : List ℕ) (_hlen : rest.length = n + 1)
      (hrest_pos : ∀ r ∈ rest, 0 < r)
      (st : Fin (leafCount (w :: rest)) → Option Bool) (q : Fin (leafCount (w :: rest)) → ℚ)
      (hq : ∀ i, 0 ≤ q i ∧ q i ≤ qMax) (hstq : ∀ i, st i ≠ none → q i = 0),
      let hpos : ∀ r ∈ w :: rest, 0 < r := fun r hr => by
        rcases List.mem_cons.mp hr with rfl | h' <;> [exact hw; exact hrest_pos r h']
      finalSecondMoment topIsOr lam alpha qMax (w :: rest) hpos st q ≤
        ∏ b : Fin w,
          (1 - 2 * partialRareProb (!topIsOr) rest
              (fun j => st (joinIdx b j)) (fun j => q (joinIdx b j)) +
            (alpha * partialRareProb (!topIsOr) rest
                (fun j => st (joinIdx b j)) (fun j => q (joinIdx b j)) +
              finalSecondMoment (!topIsOr) lam alpha qMax rest hrest_pos
                (fun j => st (joinIdx b j)) (fun j => q (joinIdx b j)) / (lam * qMax)))
  | 0, w, hw, rest, hlen, hrest_pos, st, q, hq, hstq => by
    -- Base case `rest = [B]`: `w :: [B] = [w] ++ [B]`.
    cases rest with
    | nil => simp at hlen
    | cons B r0 =>
      cases r0 with
      | cons _ _ => simp at hlen
      | nil =>
        intro hpos
        have hB : 0 < B := hrest_pos B List.mem_cons_self
        have hw_pos : ∀ r ∈ [w], 0 < r := fun r hr => by
          simp only [List.mem_singleton] at hr; subst hr; exact hw
        have hq1 : ∀ (b : Fin (leafCount [w])) (j : Fin B),
            0 ≤ blockQ (ws := [w]) hB q b j ∧ blockQ (ws := [w]) hB q b j ≤ 1 :=
          fun b j => ⟨(hq _).1, le_trans (hq _).2 hqMax1⟩
        have hrew := finalSecondMoment_append topIsOr lam alpha qMax [w] (by simp) B hB hw_pos st q
        change finalSecondMoment topIsOr lam alpha qMax ([w] ++ [B]) _ st q ≤ _
        rw [hrew]
        let eW : Fin (leafCount [w]) ≃ Fin w :=
          Equiv.cast (congrArg Fin (by simp [leafCount]))
        have hstep_sq : ∀ π : Fin (leafCount [w]) → BlockProj B,
            finalSecondMoment topIsOr lam alpha qMax [w] hw_pos
              (stepSt topIsOr hB st π) (stepQ topIsOr hB st q lam alpha qMax π) =
            (∏ b : Fin w, (1 - (if blockHasKiller topIsOr hB st (eW.symm b) then 0
              else blockCondRareProb (blockQ hB q (eW.symm b)) lam alpha qMax (π (eW.symm b))))) ^ 2 := by
          intro π
          unfold finalSecondMoment
          rw [partialRareProb_append_step_eq topIsOr [w] B hB st q lam alpha qMax π]
          unfold partialRareProb; congr 1
          apply Finset.prod_congr rfl; intro b _; congr 1
          have hidx : (joinIdx b (⟨0, by simp [leafCount]⟩ : Fin (leafCount [])) : Fin (leafCount [w])) =
              eW.symm b := by
            apply Fin.ext
            change b.1 * 1 + 0 = (cast (congrArg Fin (by simp [leafCount] : w = leafCount [w])) b).1
            rw [val_cast_fin (h := (by simp [leafCount] : w = leafCount [w]))]; omega
          unfold partialRareProb; dsimp only; rw [hidx]
        simp_rw [hstep_sq]
        let ePi : (Fin (leafCount [w]) → BlockProj B) ≃ (Fin w → BlockProj B) :=
          Equiv.arrowCongr eW (Equiv.refl _)
        rw [Fintype.sum_equiv ePi _ (fun π' : Fin w → BlockProj B =>
            (∏ b : Fin w, hybridBlockProjWeight (blockQ hB q (eW.symm b)) lam alpha qMax (π' b)) *
            (∏ b : Fin w, (1 - (if blockHasKiller topIsOr hB st (eW.symm b) then 0
              else blockCondRareProb (blockQ hB q (eW.symm b)) lam alpha qMax (π' b)))) ^ 2)]
        · have hμ_eq : ∀ b : Fin w,
              partialRareProb (!topIsOr) [B] (fun j => st (joinIdx b j)) (fun j => q (joinIdx b j)) =
              if blockHasKiller topIsOr hB st (eW.symm b) then 0
              else blockZeroProb (blockQ hB q (eW.symm b)) := by
            intro b
            have h1 : partialRareProb (!topIsOr) [B]
                (fun j => st (joinIdx b j)) (fun j => q (joinIdx b j)) =
                if blockHasKiller (!topIsOr) (ws := []) hB
                  (fun j => st (joinIdx b j)) ⟨0, by simp [leafCount]⟩ then 0
                else blockZeroProb (blockQ (ws := []) hB (fun j => q (joinIdx b j)) ⟨0, by simp [leafCount]⟩) :=
              partialRareProb_append_eq (!topIsOr) [] B hB
                (fun j => st (joinIdx b j)) (fun j => q (joinIdx b j)) (fun j hj => hstq _ hj)
            rw [h1]
            have hidx_eq : ∀ j : Fin B,
                (joinIdx b ((appendBlockEquiv [] B hB).symm (⟨0, by simp [leafCount]⟩, j)) :
                  Fin (leafCount [w, B])) =
                (appendBlockEquiv [w] B hB).symm (eW.symm b, j) := by
              intro j; apply Fin.ext
              change b.1 * leafCount [B] + ((appendBlockEquiv [] B hB).symm (⟨0, _⟩, j)).1 =
                ((appendBlockEquiv [w] B hB).symm (eW.symm b, j)).1
              rw [appendBlockEquiv_symm_val, appendBlockEquiv_symm_val]
              have hev : (eW.symm b).1 = b.1 := by
                change (cast (congrArg Fin (by simp [leafCount] : w = leafCount [w])) b).1 = b.1
                rw [val_cast_fin (h := (by simp [leafCount] : w = leafCount [w]))]
              rw [hev]; simp only [leafCount]; ring
            have hkill : blockHasKiller (!topIsOr) (ws := []) hB (fun j => st (joinIdx b j))
                ⟨0, by simp [leafCount]⟩ = blockHasKiller topIsOr hB st (eW.symm b) := by
              unfold blockHasKiller
              simp_rw [hidx_eq, List.length_singleton, List.length_nil, layerIsOr]
              cases topIsOr <;> rfl
            have hbq : blockQ (ws := []) hB (fun j => q (joinIdx b j)) ⟨0, by simp [leafCount]⟩ =
                blockQ hB q (eW.symm b) := by funext j; unfold blockQ; exact congrArg q (hidx_eq j)
            rw [hkill, hbq]
          have hfsm_B : ∀ b : Fin w,
              finalSecondMoment (!topIsOr) lam alpha qMax [B] hrest_pos
                (fun j => st (joinIdx b j)) (fun j => q (joinIdx b j)) =
              (partialRareProb (!topIsOr) [B]
                (fun j => st (joinIdx b j)) (fun j => q (joinIdx b j))) ^ 2 :=
            fun _ => by unfold finalSecondMoment; rfl
          simp_rw [hfsm_B, hμ_eq]
          let μf : Fin w → ℚ := fun b =>
            if blockHasKiller topIsOr hB st (eW.symm b) then 0
            else blockZeroProb (blockQ hB q (eW.symm b))
          let M2f : Fin w → ℚ := fun b => alpha * μf b + (μf b) ^ 2 / (lam * qMax)
          let wtf : Fin w → BlockProj B → ℚ := fun b p =>
            hybridBlockProjWeight (blockQ hB q (eW.symm b)) lam alpha qMax p
          let Yf : Fin w → BlockProj B → ℚ := fun b p =>
            if blockHasKiller topIsOr hB st (eW.symm b) then 0
            else blockCondRareProb (blockQ hB q (eW.symm b)) lam alpha qMax p
          refine secondMoment_root_factor μf M2f wtf Yf ?_ ?_ ?_ ?_
          · intro b; exact sum_hybridBlockProjWeight_eq_one _ _ _ _
          · intro b; dsimp only [wtf, Yf, μf]
            by_cases hk : blockHasKiller topIsOr hB st (eW.symm b) = true
            · simp [hk]
            · simp only [Bool.eq_false_iff.mpr hk, Bool.false_eq_true, ↓reduceIte]
              exact (blockProj_condProb_moments (hq1 _) hlam0 hlam1 ha0 ha1 hqMax0 hqMax1 hlq).1
          · intro b; dsimp only [wtf, Yf, M2f, μf]
            by_cases hk : blockHasKiller topIsOr hB st (eW.symm b) = true
            · simp [hk]
            · simp only [Bool.eq_false_iff.mpr hk, Bool.false_eq_true, ↓reduceIte]
              exact (blockProj_condProb_moments (hq1 _) hlam0 hlam1 ha0 ha1 hqMax0 hqMax1 hlq).2
          · intro b
            have hsq : ∑ p : BlockProj B, wtf b p * (1 - Yf b p) ^ 2 =
                1 - 2 * μf b + ∑ p : BlockProj B, wtf b p * (Yf b p) ^ 2 := by
              simp_rw [show ∀ p, wtf b p * (1 - Yf b p) ^ 2 =
                wtf b p - 2 * (wtf b p * Yf b p) + wtf b p * (Yf b p) ^ 2 from fun _ => by ring]
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
                  sum_hybridBlockProjWeight_eq_one]
              congr 1; congr 1; congr 1; dsimp only [wtf, Yf, μf]
              by_cases hk : blockHasKiller topIsOr hB st (eW.symm b) = true
              · simp [hk]
              · simp only [Bool.eq_false_iff.mpr hk, Bool.false_eq_true, ↓reduceIte]
                exact (blockProj_condProb_moments (hq1 _) hlam0 hlam1 ha0 ha1 hqMax0 hqMax1 hlq).1
            rw [← hsq]
            exact Finset.sum_nonneg (fun p _ => mul_nonneg
              (hybridBlockProjWeight_nonneg (hq1 _) (le_of_lt hlam0) hlam1 ha0 ha1 p) (sq_nonneg _))
        · intro π
          congr 1
          unfold multiProjWeight; exact Fintype.prod_equiv eW _ _ (fun b => by simp [ePi])
  | n + 1, w, hw, rest, hlen, hrest_pos, st, q, hq, hstq => by
    intro hpos
    have hrest_ne : rest ≠ [] := fun h => by simp [h] at hlen
    let r_top := rest.dropLast
    let B := rest.getLast hrest_ne
    have hr_eq : r_top ++ [B] = rest := List.dropLast_append_getLast hrest_ne
    have hr_len : r_top.length = n + 1 := by
      have := congrArg List.length hr_eq; simp at this; omega
    have hr_ne : r_top ≠ [] := fun h => by simp [h] at hr_len
    have hB : 0 < B := hrest_pos B (List.getLast_mem hrest_ne)
    have hr_pos : ∀ r ∈ r_top, 0 < r := fun r hr => hrest_pos r (List.dropLast_subset _ hr)
    have hwr_pos : ∀ r ∈ w :: r_top, 0 < r := fun r hr => by
      rcases List.mem_cons.mp hr with rfl | h'
      · exact hw
      · exact hr_pos r h'
    have hlc_rtop : 0 < leafCount r_top := leafCount_pos r_top hr_pos
    revert hrest_pos st q hq hstq hpos
    rw [← hr_eq]
    intro hrest_pos st q hq hstq hpos
    have hq1 : ∀ (b : Fin (leafCount (w :: r_top))) (j : Fin B),
        0 ≤ blockQ (ws := w :: r_top) hB q b j ∧ blockQ (ws := w :: r_top) hB q b j ≤ 1 :=
      fun b j => ⟨(hq _).1, le_trans (hq _).2 hqMax1⟩
    have hrew := finalSecondMoment_append topIsOr lam alpha qMax (w :: r_top) (by simp) B hB
      hwr_pos st q
    change finalSecondMoment topIsOr lam alpha qMax ((w :: r_top) ++ [B]) _ st q ≤ _
    rw [hrew]
    have hstep_ih : ∀ π : Fin (leafCount (w :: r_top)) → BlockProj B,
        finalSecondMoment topIsOr lam alpha qMax (w :: r_top) hwr_pos
          (stepSt topIsOr hB st π) (stepQ topIsOr hB st q lam alpha qMax π) ≤
        ∏ b : Fin w,
          (1 - 2 * partialRareProb (!topIsOr) r_top
              (fun j => stepSt topIsOr hB st π (joinIdx b j))
              (fun j => stepQ topIsOr hB st q lam alpha qMax π (joinIdx b j)) +
            (alpha * partialRareProb (!topIsOr) r_top
                (fun j => stepSt topIsOr hB st π (joinIdx b j))
                (fun j => stepQ topIsOr hB st q lam alpha qMax π (joinIdx b j)) +
              finalSecondMoment (!topIsOr) lam alpha qMax r_top hr_pos
                (fun j => stepSt topIsOr hB st π (joinIdx b j))
                (fun j => stepQ topIsOr hB st q lam alpha qMax π (joinIdx b j)) / (lam * qMax))) := by
      intro π
      have ⟨hstq', hq'⟩ := stepQ_inv topIsOr hB st q lam alpha qMax hq (le_of_lt hqMax0) hqMax1
        hlam0 hlam1 ha0 ha1 π
      exact finalSecondMoment_factor_cons topIsOr lam alpha qMax hqMax0 hqMax1 hlam0 hlam1
        ha0 ha1 hlq n w hw r_top hr_len hr_pos _ _ hq' hstq'
    have hsymm_eq : ∀ (b : Fin w) (r : Fin (leafCount r_top)) (j : Fin B),
        (joinIdx b ((appendBlockEquiv r_top B hB).symm (r, j)) :
          Fin (leafCount ((w :: r_top) ++ [B]))) =
        (appendBlockEquiv (w :: r_top) B hB).symm (joinIdx b r, j) := by
      intro b r j; apply Fin.ext
      change b.1 * leafCount (r_top ++ [B]) + ((appendBlockEquiv r_top B hB).symm (r, j)).1 =
        ((appendBlockEquiv (w :: r_top) B hB).symm ((joinIdx b r : Fin (leafCount (w :: r_top))), j)).1
      rw [appendBlockEquiv_symm_val r_top B hB r j,
          appendBlockEquiv_symm_val (w :: r_top) B hB (joinIdx b r : Fin (leafCount (w :: r_top))) j]
      simp only [joinIdx, leafCount_append_singleton]; ring
    have hst_slice : ∀ (π : Fin (leafCount (w :: r_top)) → BlockProj B) (b : Fin w)
        (r : Fin (leafCount r_top)),
        stepSt topIsOr hB st π (joinIdx b r) =
        stepSt (!topIsOr) hB (fun j => st (joinIdx b j)) (fun r => π (joinIdx b r)) r := by
      intro π b r; unfold stepSt blockHasKiller
      simp_rw [List.length_cons, layerIsOr_succ, hsymm_eq]
    have hq_slice : ∀ (π : Fin (leafCount (w :: r_top)) → BlockProj B) (b : Fin w)
        (r : Fin (leafCount r_top)),
        stepQ topIsOr hB st q lam alpha qMax π (joinIdx b r) =
        stepQ (!topIsOr) hB (fun j => st (joinIdx b j)) (fun j => q (joinIdx b j))
          lam alpha qMax (fun r => π (joinIdx b r)) r := by
      intro π b r; unfold stepQ; rw [hst_slice π b r]
      have hbq : blockQ (ws := w :: r_top) hB q (joinIdx b r) =
          blockQ (ws := r_top) hB (fun j => q (joinIdx b j)) r := by
        funext j; unfold blockQ; exact congrArg q (hsymm_eq b r j).symm
      rw [hbq]
    let ePi : (Fin (w * leafCount r_top) → BlockProj B) ≃
        (Fin w → Fin (leafCount r_top) → BlockProj B) :=
      { toFun := fun π b r => π (joinIdx b r)
        invFun := fun f i => f (splitIdx hlc_rtop i).1 (splitIdx hlc_rtop i).2
        left_inv := fun π => by funext i; exact congrArg π ((blockIdxEquiv hlc_rtop).left_inv i)
        right_inv := fun f => by
          funext b r
          have h : splitIdx hlc_rtop (joinIdx b r) = (b, r) := (blockIdxEquiv hlc_rtop).right_inv (b, r)
          dsimp only; rw [congrArg Prod.fst h, congrArg Prod.snd h] }
    have hwt_factor : ∀ π : Fin (leafCount (w :: r_top)) → BlockProj B,
        multiProjWeight (blockQ (ws := w :: r_top) hB q) lam alpha qMax π =
        ∏ b : Fin w, multiProjWeight (blockQ (ws := r_top) hB (fun j => q (joinIdx b j)))
          lam alpha qMax (ePi π b) := by
      intro π; unfold multiProjWeight
      have hpe := Fintype.prod_equiv (blockIdxEquiv hlc_rtop)
        (fun i : Fin (w * leafCount r_top) =>
          hybridBlockProjWeight (blockQ (ws := w :: r_top) hB q i) lam alpha qMax (π i))
        (fun p : Fin w × Fin (leafCount r_top) =>
          hybridBlockProjWeight (blockQ (ws := r_top) hB (fun j => q (joinIdx p.1 j)) p.2) lam alpha qMax
            (ePi π p.1 p.2))
        (fun i => by
          have hi : joinIdx (splitIdx hlc_rtop i).1 (splitIdx hlc_rtop i).2 = i :=
            (blockIdxEquiv hlc_rtop).left_inv i
          have hbq : blockQ (ws := r_top) hB (fun j => q (joinIdx (splitIdx hlc_rtop i).1 j))
              (splitIdx hlc_rtop i).2 = blockQ (ws := w :: r_top) hB q i := by
            funext j; unfold blockQ
            exact congrArg q ((hsymm_eq (splitIdx hlc_rtop i).1 (splitIdx hlc_rtop i).2 j).trans
              (by rw [hi]))
          change hybridBlockProjWeight (blockQ (ws := w :: r_top) hB q i) lam alpha qMax (π i) =
            hybridBlockProjWeight (blockQ (ws := r_top) hB (fun j => q (joinIdx (splitIdx hlc_rtop i).1 j))
              (splitIdx hlc_rtop i).2) lam alpha qMax
              (π (joinIdx (splitIdx hlc_rtop i).1 (splitIdx hlc_rtop i).2))
          rw [hi, hbq])
      exact hpe.trans (Fintype.prod_prod_type _)
    let F : Fin w → (Fin (leafCount r_top) → BlockProj B) → ℚ := fun b πb =>
      1 - 2 * partialRareProb (!topIsOr) r_top
          (stepSt (!topIsOr) hB (fun j => st (joinIdx b j)) πb)
          (stepQ (!topIsOr) hB (fun j => st (joinIdx b j)) (fun j => q (joinIdx b j))
            lam alpha qMax πb) +
        (alpha * partialRareProb (!topIsOr) r_top
            (stepSt (!topIsOr) hB (fun j => st (joinIdx b j)) πb)
            (stepQ (!topIsOr) hB (fun j => st (joinIdx b j)) (fun j => q (joinIdx b j))
              lam alpha qMax πb) +
          finalSecondMoment (!topIsOr) lam alpha qMax r_top hr_pos
            (stepSt (!topIsOr) hB (fun j => st (joinIdx b j)) πb)
            (stepQ (!topIsOr) hB (fun j => st (joinIdx b j)) (fun j => q (joinIdx b j))
              lam alpha qMax πb) / (lam * qMax))
    calc ∑ π : Fin (leafCount (w :: r_top)) → BlockProj B,
          multiProjWeight (blockQ hB q) lam alpha qMax π *
          finalSecondMoment topIsOr lam alpha qMax (w :: r_top) hwr_pos
            (stepSt topIsOr hB st π) (stepQ topIsOr hB st q lam alpha qMax π)
        ≤ ∑ π : Fin (leafCount (w :: r_top)) → BlockProj B,
            multiProjWeight (blockQ hB q) lam alpha qMax π * ∏ b : Fin w, F b (ePi π b) := by
          apply Finset.sum_le_sum; intro π _
          apply mul_le_mul_of_nonneg_left _ (multiProjWeight_nonneg hq1 (le_of_lt hlam0) hlam1 ha0 ha1 π)
          have h1 := hstep_ih π
          have hst_fun : ∀ b : Fin w, (fun r => stepSt topIsOr hB st π (joinIdx b r)) =
              stepSt (!topIsOr) hB (fun j => st (joinIdx b j)) (ePi π b) :=
            fun b => funext (hst_slice π b)
          have hq_fun : ∀ b : Fin w, (fun r => stepQ topIsOr hB st q lam alpha qMax π (joinIdx b r)) =
              stepQ (!topIsOr) hB (fun j => st (joinIdx b j)) (fun j => q (joinIdx b j))
                lam alpha qMax (ePi π b) := fun b => funext (hq_slice π b)
          simpa only [F, hst_fun, hq_fun] using h1
      _ = ∏ b : Fin w, ∑ πb : Fin (leafCount r_top) → BlockProj B,
            multiProjWeight (blockQ hB (fun j => q (joinIdx b j))) lam alpha qMax πb * F b πb := by
          have hse := Fintype.sum_equiv ePi
            (fun π : Fin (leafCount (w :: r_top)) → BlockProj B =>
              multiProjWeight (blockQ (ws := w :: r_top) hB q) lam alpha qMax π *
                ∏ b : Fin w, F b (ePi π b))
            (fun f : Fin w → Fin (leafCount r_top) → BlockProj B =>
              ∏ b : Fin w,
                multiProjWeight (blockQ hB (fun j => q (joinIdx b j))) lam alpha qMax (f b) * F b (f b))
            (fun π => by rw [hwt_factor π, ← Finset.prod_mul_distrib])
          exact hse.trans (Fintype.prod_sum (fun b πb =>
            multiProjWeight (blockQ hB (fun j => q (joinIdx b j))) lam alpha qMax πb * F b πb)).symm
      _ = ∏ b : Fin w,
            (1 - 2 * partialRareProb (!topIsOr) (r_top ++ [B])
                (fun j => st (joinIdx b j)) (fun j => q (joinIdx b j)) +
              (alpha * partialRareProb (!topIsOr) (r_top ++ [B])
                  (fun j => st (joinIdx b j)) (fun j => q (joinIdx b j)) +
                finalSecondMoment (!topIsOr) lam alpha qMax (r_top ++ [B]) hrest_pos
                  (fun j => st (joinIdx b j)) (fun j => q (joinIdx b j)) / (lam * qMax))) := by
          apply Finset.prod_congr rfl; intro b _
          have hsum1 := sum_multiProjWeight_eq_one (blockQ hB (fun j => q (joinIdx b j)))
            lam alpha qMax
          have hmart := partialRareProb_martingale (!topIsOr) r_top B hB hr_pos
            (fun j => st (joinIdx b j)) (fun j => q (joinIdx b j)) lam alpha qMax
            (fun j => hq _) hqMax0 hqMax1 hlam0 hlam1 ha0 ha1 hlq (fun j hj => hstq _ hj)
          have hfsm := finalSecondMoment_append (!topIsOr) lam alpha qMax r_top hr_ne B hB hr_pos
            (fun j => st (joinIdx b j)) (fun j => q (joinIdx b j))
          have hlin : ∀ πb : Fin (leafCount r_top) → BlockProj B,
              multiProjWeight (blockQ hB (fun j => q (joinIdx b j))) lam alpha qMax πb * F b πb =
              multiProjWeight (blockQ hB (fun j => q (joinIdx b j))) lam alpha qMax πb +
              (alpha - 2) *
                (multiProjWeight (blockQ hB (fun j => q (joinIdx b j))) lam alpha qMax πb *
                  partialRareProb (!topIsOr) r_top
                    (stepSt (!topIsOr) hB (fun j => st (joinIdx b j)) πb)
                    (stepQ (!topIsOr) hB (fun j => st (joinIdx b j)) (fun j => q (joinIdx b j))
                      lam alpha qMax πb)) +
              (1 / (lam * qMax)) *
                (multiProjWeight (blockQ hB (fun j => q (joinIdx b j))) lam alpha qMax πb *
                  finalSecondMoment (!topIsOr) lam alpha qMax r_top hr_pos
                    (stepSt (!topIsOr) hB (fun j => st (joinIdx b j)) πb)
                    (stepQ (!topIsOr) hB (fun j => st (joinIdx b j)) (fun j => q (joinIdx b j))
                      lam alpha qMax πb)) := fun _ => by dsimp only [F]; ring
          simp_rw [hlin]
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
              hsum1, hmart, ← hfsm]
          ring

/-- Recursive suffix-bias predicate: every proper suffix of `ws` (starting from the children of
the top gate down to `[]`) has `partialRareProb ≤ targetBias m` on i.i.d. leaves `targetBias m`. -/
def SuffixBiasLe (m : ℕ) : Bool → List ℕ → Prop
  | _, [] => True
  | topIsOr, _ :: rest =>
    partialRareProb (!topIsOr) rest (fun _ => none) (fun _ => targetBias m) ≤ targetBias m ∧
    SuffixBiasLe m (!topIsOr) rest

/-- Nonnegativity of `partialRareProb` on `[0, 1]` leaf probabilities. -/
theorem partialRareProb_nonneg :
    ∀ (topIsOr : Bool) (ws : List ℕ) (st : Fin (leafCount ws) → Option Bool)
      (q : Fin (leafCount ws) → ℚ),
      (∀ i, 0 ≤ q i ∧ q i ≤ 1) →
      0 ≤ partialRareProb topIsOr ws st q ∧ partialRareProb topIsOr ws st q ≤ 1
  | topIsOr, [], st, q, hq => by
    unfold partialRareProb
    cases st ⟨0, by simp [leafCount]⟩ with
    | none => exact hq _
    | some v => dsimp only; split_ifs <;> norm_num
  | topIsOr, w :: rest, st, q, hq => by
    unfold partialRareProb
    have hchild : ∀ b : Fin w,
        0 ≤ 1 - partialRareProb (!topIsOr) rest (fun j => st (joinIdx b j))
          (fun j => q (joinIdx b j)) ∧
        1 - partialRareProb (!topIsOr) rest (fun j => st (joinIdx b j))
          (fun j => q (joinIdx b j)) ≤ 1 := fun b => by
      have ⟨h0, h1⟩ := partialRareProb_nonneg (!topIsOr) rest
        (fun j => st (joinIdx b j)) (fun j => q (joinIdx b j)) (fun j => hq _)
      exact ⟨by linarith, by linarith⟩
    exact ⟨Finset.prod_nonneg (fun b _ => (hchild b).1),
      (rat_prod_le_prod Finset.univ _ (fun _ => 1) (fun b _ => (hchild b).1)
        (fun b _ => (hchild b).2)).trans_eq (by simp)⟩

/-- **Global Pure-`ℚ` Second-Moment Contraction Theorem** for any balanced Sipser tree of depth
`≥ 1` on i.i.d. leaves `q₀ = targetBias m`:
`finalSecondMoment ≤ (1 + 256 * m * (1 / 2)^m) * μ²`, completely independent of tree depth. -/
theorem hrst17_secondMoment_contraction {m : ℕ} (hm : 12 ≤ m)
    (lam alpha qMax : ℚ)
    (hlam : lam = (1 / 2 : ℚ) ^ (4 * m))
    (halpha : alpha = (1 / 2 : ℚ) ^ m)
    (hqMax : qMax = (1 / 2 : ℚ) ^ (2 * m)) :
    ∀ (ws : List ℕ) (topIsOr : Bool), ws ≠ [] →
      ∀ (hpos : ∀ w ∈ ws, 0 < w),
        (∀ w ∈ ws, w ≤ 16 * m * 2 ^ (8 * m)) →
        SuffixBiasLe m topIsOr ws →
        finalSecondMoment topIsOr lam alpha qMax ws hpos (fun _ => none) (fun _ => targetBias m) ≤
          (1 + 256 * (m : ℚ) * (1 / 2 : ℚ) ^ m) *
            (partialRareProb topIsOr ws (fun _ => none) (fun _ => targetBias m)) ^ 2 := by
  have hm1 : 1 ≤ m := by omega
  have hlam0 : 0 < lam := by rw [hlam]; positivity
  have hlam1 : lam ≤ 1 := by rw [hlam]; exact pow_le_one₀ (by norm_num) (by norm_num)
  have ha0 : 0 ≤ alpha := by rw [halpha]; positivity
  have ha1 : alpha ≤ 1 := by rw [halpha]; exact pow_le_one₀ (by norm_num) (by norm_num)
  have hqMax0 : 0 < qMax := by rw [hqMax]; positivity
  have hqMax1 : qMax ≤ 1 := by rw [hqMax]; exact pow_le_one₀ (by norm_num) (by norm_num)
  have hlq_eq : lam * qMax = (1 / 2 : ℚ) ^ (6 * m) := by rw [hlam, hqMax, ← pow_add]; congr 1; omega
  have hlq_le : lam * qMax ≤ 1 / 2 := by
    rw [hlq_eq]; exact le_trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 1 ≤ 6 * m)) (by norm_num)
  have htb_le_qMax : targetBias m ≤ qMax := by
    rw [hqMax]; unfold targetBias; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have htb0 : 0 ≤ targetBias m := le_of_lt (targetBias_pos m)
  have htb1 : targetBias m ≤ 1 := le_trans htb_le_qMax hqMax1
  have h256_le_one : 256 * (m : ℚ) * (1 / 2 : ℚ) ^ m ≤ 1 := by
    have h256m : 256 * m ≤ 2 ^ m := by
      have hind : ∀ k : ℕ, 256 * (k + 12) ≤ 2 ^ (k + 12) := fun k => by
        induction k with | zero => norm_num | succ k ih => rw [show k + 1 + 12 = (k + 12) + 1 by omega, pow_succ]; omega
      have h := hind (m - 12); rwa [Nat.sub_add_cancel hm] at h
    have h256Q : 256 * (m : ℚ) ≤ (2 : ℚ) ^ m := by exact_mod_cast h256m
    have hmul : (2 : ℚ) ^ m * (1 / 2 : ℚ) ^ m = 1 := by rw [← mul_pow]; norm_num
    have := mul_le_mul_of_nonneg_right h256Q (pow_nonneg (show (0 : ℚ) ≤ 1 / 2 by norm_num) m); linarith
  intro ws; induction ws with
  | nil => intro _ hne; exact absurd rfl hne
  | cons w rest ih =>
    intro topIsOr _ hpos hmax hsuff
    cases rest with
    | nil =>
      unfold finalSecondMoment
      have hrho : (0 : ℚ) ≤ 256 * (m : ℚ) * (1 / 2 : ℚ) ^ m := by positivity
      nlinarith [sq_nonneg (partialRareProb topIsOr [w] (fun _ => none) (fun _ => targetBias m))]
    | cons r0 rtail =>
      set rest' := r0 :: rtail
      have hw : 0 < w := hpos w List.mem_cons_self
      have hrest_pos : ∀ r ∈ rest', 0 < r := fun r hr => hpos r (List.mem_cons_of_mem _ hr)
      have hih := ih (!topIsOr) (by simp) hrest_pos (fun r hr => hmax r (List.mem_cons_of_mem _ hr)) hsuff.2
      have hfac := finalSecondMoment_factor_cons topIsOr lam alpha qMax hqMax0 hqMax1 hlam0 hlam1
        ha0 ha1 hlq_le rtail.length w hw rest' rfl hrest_pos (fun _ => none) (fun _ => targetBias m)
        (fun _ => ⟨htb0, htb_le_qMax⟩) (fun _ h => absurd rfl h)
      have hμ_val : 0 ≤ partialRareProb (!topIsOr) rest' (fun _ => none) (fun _ => targetBias m) :=
        (partialRareProb_nonneg (!topIsOr) rest' _ _ (fun _ => ⟨htb0, htb1⟩)).1
      have hM₂_nonneg : 0 ≤ alpha * partialRareProb (!topIsOr) rest' (fun _ => none) (fun _ => targetBias m) +
          finalSecondMoment (!topIsOr) lam alpha qMax rest' hrest_pos (fun _ => none) (fun _ => targetBias m) /
            (lam * qMax) := add_nonneg (mul_nonneg ha0 hμ_val) (div_nonneg
        (finalSecondMoment_nonneg (!topIsOr) lam alpha qMax hlam0 hlam1 ha0 ha1 (le_of_lt hqMax0) hqMax1
          rest' hrest_pos _ _ (fun _ => ⟨htb0, htb_le_qMax⟩)) (mul_pos hlam0 hqMax0).le)
      have hM₂_le : alpha * partialRareProb (!topIsOr) rest' (fun _ => none) (fun _ => targetBias m) +
          finalSecondMoment (!topIsOr) lam alpha qMax rest' hrest_pos (fun _ => none) (fun _ => targetBias m) /
            (lam * qMax) ≤
          (1 / 2 : ℚ) ^ m * partialRareProb (!topIsOr) rest' (fun _ => none) (fun _ => targetBias m) +
          2 * (partialRareProb (!topIsOr) rest' (fun _ => none) (fun _ => targetBias m)) ^ 2 /
            ((1 / 2 : ℚ) ^ (6 * m)) := by
        have h2 : finalSecondMoment (!topIsOr) lam alpha qMax rest' hrest_pos (fun _ => none) (fun _ => targetBias m) ≤
            2 * (partialRareProb (!topIsOr) rest' (fun _ => none) (fun _ => targetBias m)) ^ 2 := by
          nlinarith [sq_nonneg (partialRareProb (!topIsOr) rest' (fun _ => none) (fun _ => targetBias m))]
        have hdiv := div_le_div_of_nonneg_right h2 (pow_nonneg (show (0 : ℚ) ≤ 1 / 2 by norm_num) (6 * m))
        have hmul_eq : alpha * partialRareProb (!topIsOr) rest' (fun _ => none) (fun _ => targetBias m) =
            (1 / 2 : ℚ) ^ m * partialRareProb (!topIsOr) rest' (fun _ => none) (fun _ => targetBias m) :=
          congrArg (· * _) halpha
        rw [hlq_eq, hmul_eq]; linarith
      exact le_trans hfac (finalSecondMoment_contraction_step hm (hmax w List.mem_cons_self)
        (fun _ : Fin w => partialRareProb (!topIsOr) rest' (fun _ => none) (fun _ => targetBias m))
        (fun _ => hμ_val) (fun _ => hsuff.1)
        (fun _ : Fin w => alpha * partialRareProb (!topIsOr) rest' (fun _ => none) (fun _ => targetBias m) +
          finalSecondMoment (!topIsOr) lam alpha qMax rest' hrest_pos (fun _ => none) (fun _ => targetBias m) /
            (lam * qMax))
        (fun _ => hM₂_nonneg) (fun _ => hM₂_le))

/-! ### Section 4: Expected Final Bias, Iterative `d - 2` Round Collapse, & Level-1 Coupling -/

/-- Recursive expected maximum bias `𝔼[max(P_final, 1 - P_final)]` after running `ws.length - 1`
rounds of `hybridBlockProjWeight`. -/
def finalExpectedMaxBias (topIsOr : Bool) (lam alpha qMax : ℚ) :
    (ws : List ℕ) → (∀ w ∈ ws, 0 < w) →
    (Fin (leafCount ws) → Option Bool) → (Fin (leafCount ws) → ℚ) → ℚ
  | [], _, st, q => max (partialRareProb topIsOr [] st q) (1 - partialRareProb topIsOr [] st q)
  | [w], _, st, q => max (partialRareProb topIsOr [w] st q) (1 - partialRareProb topIsOr [w] st q)
  | w₁ :: w₂ :: rest, hpos, st, q =>
    let ws_top := (w₁ :: w₂ :: rest).dropLast
    let B := (w₁ :: w₂ :: rest).getLast (by simp)
    have hEq : ws_top ++ [B] = w₁ :: w₂ :: rest := List.dropLast_append_getLast (by simp)
    have hB : 0 < B := hpos B (List.getLast_mem (by simp))
    have htop_pos : ∀ w ∈ ws_top, 0 < w := fun w hw => hpos w (List.dropLast_subset _ hw)
    let st' : Fin (leafCount (ws_top ++ [B])) → Option Bool :=
      fun i => st (cast (congrArg Fin (congrArg leafCount hEq)) i)
    let q' : Fin (leafCount (ws_top ++ [B])) → ℚ :=
      fun i => q (cast (congrArg Fin (congrArg leafCount hEq)) i)
    ∑ π : Fin (leafCount ws_top) → BlockProj B,
      multiProjWeight (blockQ hB q') lam alpha qMax π *
      finalExpectedMaxBias topIsOr lam alpha qMax ws_top htop_pos
        (stepSt topIsOr hB st' π) (stepQ topIsOr hB st' q' lam alpha qMax π)
termination_by ws => ws.length
decreasing_by simp

/-- `finalExpectedMaxBias` is always nonnegative. -/
theorem finalExpectedMaxBias_nonneg (topIsOr : Bool) (lam alpha qMax : ℚ)
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (ha0 : 0 ≤ alpha) (ha1 : alpha ≤ 1)
    (hqMax0 : 0 ≤ qMax) (hqMax1 : qMax ≤ 1) :
    ∀ (ws : List ℕ) (hpos : ∀ w ∈ ws, 0 < w)
      (st : Fin (leafCount ws) → Option Bool) (q : Fin (leafCount ws) → ℚ),
      (∀ i, 0 ≤ q i ∧ q i ≤ qMax) →
      0 ≤ finalExpectedMaxBias topIsOr lam alpha qMax ws hpos st q
  | [], _, st, q, hq => by
    unfold finalExpectedMaxBias
    exact le_trans (partialRareProb_nonneg topIsOr [] st q (fun i => ⟨(hq i).1, le_trans (hq i).2 hqMax1⟩)).1
      (le_max_left _ _)
  | [w], _, st, q, hq => by
    unfold finalExpectedMaxBias
    exact le_trans (partialRareProb_nonneg topIsOr [w] st q (fun i => ⟨(hq i).1, le_trans (hq i).2 hqMax1⟩)).1
      (le_max_left _ _)
  | w₁ :: w₂ :: rest, hpos, st, q, hq => by
    unfold finalExpectedMaxBias; dsimp only
    let ws_top := (w₁ :: w₂ :: rest).dropLast
    let B := (w₁ :: w₂ :: rest).getLast (by simp)
    have hEq : ws_top ++ [B] = w₁ :: w₂ :: rest := List.dropLast_append_getLast (by simp)
    have hB : 0 < B := hpos B (List.getLast_mem (by simp))
    have hq1 : ∀ (b : Fin (leafCount ws_top)) (j : Fin B),
        0 ≤ blockQ hB (fun i => q (cast (congrArg Fin (congrArg leafCount hEq)) i)) b j ∧
        blockQ hB (fun i => q (cast (congrArg Fin (congrArg leafCount hEq)) i)) b j ≤ 1 :=
      fun b j => ⟨(hq _).1, le_trans (hq _).2 hqMax1⟩
    apply Finset.sum_nonneg; intro π _
    exact mul_nonneg (multiProjWeight_nonneg hq1 (le_of_lt hlam0) hlam1 ha0 ha1 π)
      (finalExpectedMaxBias_nonneg topIsOr lam alpha qMax hlam0 hlam1 ha0 ha1 hqMax0 hqMax1
        ws_top _ _ _ (stepQ_inv topIsOr hB _ _ lam alpha qMax (fun i => hq _) hqMax0 hqMax1
          hlam0 hlam1 ha0 ha1 π).2)
termination_by ws => ws.length
decreasing_by simp

/-- Unfolding `finalExpectedMaxBias` on `ws_top ++ [B]` (`ws_top ≠ []`). -/
theorem finalExpectedMaxBias_append (topIsOr : Bool) (lam alpha qMax : ℚ)
    (ws_top : List ℕ) (hne : ws_top ≠ []) (B : ℕ) (hB : 0 < B)
    (htop_pos : ∀ w ∈ ws_top, 0 < w)
    (st : Fin (leafCount (ws_top ++ [B])) → Option Bool)
    (q : Fin (leafCount (ws_top ++ [B])) → ℚ) :
    let hpos : ∀ w ∈ ws_top ++ [B], 0 < w := fun w hw => by
      rcases List.mem_append.mp hw with h1 | h2
      · exact htop_pos w h1
      · simp only [List.mem_singleton] at h2; subst h2; exact hB
    finalExpectedMaxBias topIsOr lam alpha qMax (ws_top ++ [B]) hpos st q =
      ∑ π : Fin (leafCount ws_top) → BlockProj B,
        multiProjWeight (blockQ hB q) lam alpha qMax π *
        finalExpectedMaxBias topIsOr lam alpha qMax ws_top htop_pos
          (stepSt topIsOr hB st π) (stepQ topIsOr hB st q lam alpha qMax π) := by
  intro hpos
  cases ws_top with
  | nil => exact absurd rfl hne
  | cons w₁ r =>
    have hgen : ∀ (L : List ℕ) (ws' : List ℕ) (B' : ℕ) (hL : L = ws' ++ [B'])
        (hB' : 0 < B') (htp' : ∀ w ∈ ws', 0 < w)
        (hp : ∀ w ∈ L, 0 < w) (stL : Fin (leafCount L) → Option Bool)
        (qL : Fin (leafCount L) → ℚ),
        ws' ≠ [] →
        finalExpectedMaxBias topIsOr lam alpha qMax L hp stL qL =
        ∑ π : Fin (leafCount ws') → BlockProj B',
          multiProjWeight (blockQ hB' (fun i => qL (cast (congrArg Fin (congrArg leafCount hL.symm)) i)))
            lam alpha qMax π *
          finalExpectedMaxBias topIsOr lam alpha qMax ws' htp'
            (stepSt topIsOr hB' (fun i => stL (cast (congrArg Fin (congrArg leafCount hL.symm)) i)) π)
            (stepQ topIsOr hB' (fun i => stL (cast (congrArg Fin (congrArg leafCount hL.symm)) i))
              (fun i => qL (cast (congrArg Fin (congrArg leafCount hL.symm)) i)) lam alpha qMax π) := by
      intro L ws' B' hL hB' htp' hp stL qL hws'ne
      cases L with
      | nil => simp at hL
      | cons a l1 =>
        cases l1 with
        | nil =>
          have hlen := congrArg List.length hL
          have hpos_len : 0 < ws'.length := List.length_pos_of_ne_nil hws'ne
          simp only [List.length_singleton, List.length_append] at hlen; omega
        | cons b l2 =>
          have hdl : (a :: b :: l2).dropLast = ws' := by
            rw [hL, List.dropLast_append_of_ne_nil (by simp : ([B'] : List ℕ) ≠ [])]; simp
          have hgl : (a :: b :: l2).getLast (by simp) = B' := by
            have : ∀ (l : List ℕ) (hne' : l ≠ []), l = ws' ++ [B'] → l.getLast hne' = B' := by
              intro l hne' hl; subst hl; exact List.getLast_append_singleton (l := ws')
            exact this (a :: b :: l2) (by simp) hL
          subst hdl; subst hgl
          conv_lhs => unfold finalExpectedMaxBias
    exact hgen ((w₁ :: r) ++ [B]) (w₁ :: r) B rfl hB htop_pos hpos st q (by simp)

/-- **Pure-`ℚ` Second-Moment Bound on `finalExpectedMaxBias`:**
For any `δ > 0` and any `μ₀ : ℚ`,
`finalExpectedMaxBias ≤ 1/2 + |μ₀ - 1/2| + δ/2 + (finalSecondMoment - 2 * μ₀ * μ + μ₀²) / (2 * δ)`.
Setting `μ₀ = μ` gives `1/2 + |μ - 1/2| + δ/2 + (finalSecondMoment - μ²) / (2 * δ)`. -/
theorem finalExpectedMaxBias_le_secondMoment (topIsOr : Bool) (lam alpha qMax : ℚ)
    (hqMax0 : 0 < qMax) (hqMax1 : qMax ≤ 1)
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (ha0 : 0 ≤ alpha) (ha1 : alpha ≤ 1)
    (hlq : lam * qMax ≤ 1 / 2) (μ₀ δ : ℚ) (hδ : 0 < δ) :
    ∀ (ws : List ℕ) (hpos : ∀ w ∈ ws, 0 < w)
      (st : Fin (leafCount ws) → Option Bool) (q : Fin (leafCount ws) → ℚ),
      (∀ i, 0 ≤ q i ∧ q i ≤ qMax) → (∀ i, st i ≠ none → q i = 0) →
      finalExpectedMaxBias topIsOr lam alpha qMax ws hpos st q ≤
        (1 / 2 + |μ₀ - 1 / 2| + δ / 2 + μ₀ ^ 2 / (2 * δ)) -
        (μ₀ / δ) * partialRareProb topIsOr ws st q +
        finalSecondMoment topIsOr lam alpha qMax ws hpos st q / (2 * δ) := by
  have hbase : ∀ p : ℚ,
      max p (1 - p) ≤
        (1 / 2 + |μ₀ - 1 / 2| + δ / 2 + μ₀ ^ 2 / (2 * δ)) - (μ₀ / δ) * p + p ^ 2 / (2 * δ) := by
    intro p
    have hmax : max p (1 - p) = 1 / 2 + |p - 1 / 2| := by
      rcases le_total p (1 - p) with h | h
      · rw [max_eq_right h, abs_of_nonpos (by linarith)]; ring
      · rw [max_eq_left h, abs_of_nonneg (by linarith)]; ring
    have htri : |p - 1 / 2| ≤ |p - μ₀| + |μ₀ - 1 / 2| := by
      have : p - 1 / 2 = (p - μ₀) + (μ₀ - 1 / 2) := by ring
      rw [this]; exact abs_add_le _ _
    have habs := abs_le_half_add_sq_div (p - μ₀) δ hδ
    have halg : (p - μ₀) ^ 2 / (2 * δ) = μ₀ ^ 2 / (2 * δ) - (μ₀ / δ) * p + p ^ 2 / (2 * δ) := by
      have hδne : δ ≠ 0 := ne_of_gt hδ
      field_simp [hδne]; ring
    linarith
  intro ws
  have haux : ∀ (n : ℕ) (ws : List ℕ), ws.length = n →
      ∀ (hpos : ∀ w ∈ ws, 0 < w) (st : Fin (leafCount ws) → Option Bool)
        (q : Fin (leafCount ws) → ℚ),
        (∀ i, 0 ≤ q i ∧ q i ≤ qMax) → (∀ i, st i ≠ none → q i = 0) →
        finalExpectedMaxBias topIsOr lam alpha qMax ws hpos st q ≤
          (1 / 2 + |μ₀ - 1 / 2| + δ / 2 + μ₀ ^ 2 / (2 * δ)) -
          (μ₀ / δ) * partialRareProb topIsOr ws st q +
          finalSecondMoment topIsOr lam alpha qMax ws hpos st q / (2 * δ) := by
    intro n
    induction n with
    | zero =>
      intro ws hlen hpos st q _ _
      cases ws with
      | nil => unfold finalExpectedMaxBias finalSecondMoment; exact hbase _
      | cons _ _ => simp at hlen
    | succ k ih =>
      intro ws hlen hpos st q hq hstq
      cases k with
      | zero =>
        cases ws with
        | nil => simp at hlen
        | cons w r =>
          cases r with
          | nil => unfold finalExpectedMaxBias finalSecondMoment; exact hbase _
          | cons _ _ => simp at hlen
      | succ k' =>
        have hne : ws ≠ [] := fun h => by simp [h] at hlen
        let ws_top := ws.dropLast
        let B := ws.getLast hne
        have heq : ws_top ++ [B] = ws := List.dropLast_append_getLast hne
        have htop_len : ws_top.length = k' + 1 := by
          have := congrArg List.length heq; simp at this; omega
        have htop_ne : ws_top ≠ [] := fun h => by simp [h] at htop_len
        have hB : 0 < B := hpos B (List.getLast_mem hne)
        have htop_pos : ∀ w ∈ ws_top, 0 < w := fun w hw => hpos w (List.dropLast_subset _ hw)
        revert hpos st q hq hstq
        rw [← heq]
        intro hpos st q hq hstq
        have hq1 : ∀ b j, 0 ≤ blockQ hB q b j ∧ blockQ hB q b j ≤ 1 :=
          fun b j => ⟨(hq _).1, le_trans (hq _).2 hqMax1⟩
        rw [finalExpectedMaxBias_append topIsOr lam alpha qMax ws_top htop_ne B hB htop_pos st q]
        rw [finalSecondMoment_append topIsOr lam alpha qMax ws_top htop_ne B hB htop_pos st q]
        have hmart := partialRareProb_martingale topIsOr ws_top B hB htop_pos st q lam alpha qMax
          hq hqMax0 hqMax1 hlam0 hlam1 ha0 ha1 hlq hstq
        have hsum1 := sum_multiProjWeight_eq_one (blockQ hB q) lam alpha qMax
        set C0 := 1 / 2 + |μ₀ - 1 / 2| + δ / 2 + μ₀ ^ 2 / (2 * δ)
        calc ∑ π : Fin (leafCount ws_top) → BlockProj B,
              multiProjWeight (blockQ hB q) lam alpha qMax π *
              finalExpectedMaxBias topIsOr lam alpha qMax ws_top htop_pos
                (stepSt topIsOr hB st π) (stepQ topIsOr hB st q lam alpha qMax π)
            ≤ ∑ π : Fin (leafCount ws_top) → BlockProj B,
                multiProjWeight (blockQ hB q) lam alpha qMax π *
                (C0 - (μ₀ / δ) * partialRareProb topIsOr ws_top
                    (stepSt topIsOr hB st π) (stepQ topIsOr hB st q lam alpha qMax π) +
                  finalSecondMoment topIsOr lam alpha qMax ws_top htop_pos
                    (stepSt topIsOr hB st π) (stepQ topIsOr hB st q lam alpha qMax π) / (2 * δ)) := by
              apply Finset.sum_le_sum; intro π _
              have ⟨hstq', hq'⟩ := stepQ_inv topIsOr hB st q lam alpha qMax hq (le_of_lt hqMax0)
                hqMax1 hlam0 hlam1 ha0 ha1 π
              exact mul_le_mul_of_nonneg_left (ih ws_top htop_len htop_pos _ _ hq' hstq')
                (multiProjWeight_nonneg hq1 (le_of_lt hlam0) hlam1 ha0 ha1 π)
          _ = C0 - (μ₀ / δ) * partialRareProb topIsOr (ws_top ++ [B]) st q +
              (∑ π : Fin (leafCount ws_top) → BlockProj B,
                multiProjWeight (blockQ hB q) lam alpha qMax π *
                finalSecondMoment topIsOr lam alpha qMax ws_top htop_pos
                  (stepSt topIsOr hB st π) (stepQ topIsOr hB st q lam alpha qMax π)) / (2 * δ) := by
              have hlin : ∀ π : Fin (leafCount ws_top) → BlockProj B,
                  multiProjWeight (blockQ hB q) lam alpha qMax π *
                  (C0 - (μ₀ / δ) * partialRareProb topIsOr ws_top
                      (stepSt topIsOr hB st π) (stepQ topIsOr hB st q lam alpha qMax π) +
                    finalSecondMoment topIsOr lam alpha qMax ws_top htop_pos
                      (stepSt topIsOr hB st π) (stepQ topIsOr hB st q lam alpha qMax π) / (2 * δ)) =
                  C0 * multiProjWeight (blockQ hB q) lam alpha qMax π -
                  (μ₀ / δ) * (multiProjWeight (blockQ hB q) lam alpha qMax π *
                    partialRareProb topIsOr ws_top
                      (stepSt topIsOr hB st π) (stepQ topIsOr hB st q lam alpha qMax π)) +
                  (1 / (2 * δ)) * (multiProjWeight (blockQ hB q) lam alpha qMax π *
                    finalSecondMoment topIsOr lam alpha qMax ws_top htop_pos
                      (stepSt topIsOr hB st π) (stepQ topIsOr hB st q lam alpha qMax π)) :=
                fun _ => by ring
              simp_rw [hlin]
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
                  ← Finset.mul_sum, ← Finset.mul_sum, hsum1, hmart]
              ring
  exact haux ws.length ws rfl

/-- Base-case single-gate decision tree agreement bound on `ws = [w]`:
for any `BoolDT (leafCount [w])` of depth `≤ k`, any `st`, `q` (`0 ≤ q i ≤ qMax`, `st i ≠ none → q i = 0`),
the agreement with `evalPartialSipser topIsOr [w] st` under `leafBias topIsOr [w] q` is at most
`max (partialRareProb topIsOr [w] st q) (1 - partialRareProb topIsOr [w] st q) + k * qMax`. -/
theorem dt_singleGate_partialSipser_agree_le (topIsOr : Bool) (w : ℕ) (hw : 0 < w)
    (st : Fin (leafCount [w]) → Option Bool) (q : Fin (leafCount [w]) → ℚ)
    (qMax : ℚ) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ qMax) (hqMax0 : 0 ≤ qMax) (hqMax1 : qMax ≤ 1)
    (hstq : ∀ i, st i ≠ none → q i = 0)
    (dt : BoolDT (leafCount [w])) (k : ℕ) (hdep : dt.depth ≤ k) :
    prodProb (leafBias topIsOr [w] q)
      (fun y => dt.eval y == evalPartialSipser topIsOr [w] st y) ≤
    max (partialRareProb topIsOr [w] st q) (1 - partialRareProb topIsOr [w] st q) +
      (k : ℚ) * qMax := by
  have hq1 : ∀ i, 0 ≤ q i ∧ q i ≤ 1 := fun i => ⟨(hq i).1, le_trans (hq i).2 hqMax1⟩
  have hbias_bds : ∀ i, 0 ≤ leafBias topIsOr [w] q i ∧ leafBias topIsOr [w] q i ≤ 1 := by
    intro i; unfold leafBias; split_ifs <;> constructor <;> linarith [(hq1 i).1, (hq1 i).2]
  -- Case 1: there exists a killer `i` with `st i = some topIsOr`. Then `partialRareProb = 0`,
  -- so `max 0 1 = 1`, and `prodProb ≤ 1 ≤ 1 + k * qMax`!
  by_cases hkill : ∃ i : Fin (leafCount [w]), st i = some topIsOr
  · rcases hkill with ⟨i0, hi0⟩
    have hP0 : partialRareProb topIsOr [w] st q = 0 := by
      unfold partialRareProb
      let b0 : Fin w := ⟨i0.1, by have := i0.2; simp [leafCount] at this; omega⟩
      apply Finset.prod_eq_zero (Finset.mem_univ b0)
      have hidx : (joinIdx b0 (⟨0, by simp [leafCount]⟩ : Fin (leafCount [])) : Fin (leafCount [w])) = i0 := by
        apply Fin.ext; simp [joinIdx, leafCount, b0]
      unfold partialRareProb
      change 1 - (match st (joinIdx b0 ⟨0, by simp [leafCount]⟩) with
        | none => q (joinIdx b0 ⟨0, by simp [leafCount]⟩)
        | some v => if v = !!topIsOr then 1 else 0) = 0
      rw [hidx, hi0]; simp
    rw [hP0]
    have hle1 := prodProb_le_one hbias_bds (fun y => dt.eval y == evalPartialSipser topIsOr [w] st y)
    have hkq : 0 ≤ (k : ℚ) * qMax := mul_nonneg (Nat.cast_nonneg k) hqMax0
    have hmax1 : max (0 : ℚ) (1 - 0) = 1 := by norm_num
    linarith
  · push Not at hkill
    have hsupp_eq : ∀ y : Fin (leafCount [w]) → Bool,
        prodWeight (leafBias topIsOr [w] q) y ≠ 0 →
        ∀ i : Fin (leafCount [w]), (st i).getD (y i) = y i := by
      intro y hne i
      cases hsti : st i with
      | none => rfl
      | some v =>
        have hv_ne : v ≠ topIsOr := fun h => hkill i (by rw [hsti, h])
        have hv : v = !topIsOr := by cases v <;> cases topIsOr <;> simp_all
        have hqi : q i = 0 := hstq i (by simp [hsti])
        have hyi : y i = !topIsOr := by
          by_contra hny
          have hy_top : y i = topIsOr := by cases hy : y i <;> cases topIsOr <;> simp_all
          apply hne; unfold prodWeight; apply Finset.prod_eq_zero (Finset.mem_univ i)
          unfold leafBias layerIsOr bernWeight; cases topIsOr <;> simp [hy_top, hqi]
        rw [hv, hyi]; rfl
    have heval_sipser : ∀ y : Fin (leafCount [w]) → Bool,
        sipserEval topIsOr [w] y =
        if topIsOr then decide (∃ i : Fin (leafCount [w]), y i = true)
        else decide (∀ i : Fin (leafCount [w]), y i = true) := by
      intro y; unfold sipserEval
      have heq_idx : ∀ b : Fin w,
          sipserEval (!topIsOr) [] (sliceBlock b (y : Fin (w * leafCount []) → Bool)) =
          y ⟨b.1, by simp [leafCount]⟩ := fun b => by
        unfold sipserEval sliceBlock; congr 1; apply Fin.ext; simp [joinIdx, leafCount]
      cases topIsOr with
      | true =>
        simp only [↓reduceIte]; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
        constructor
        · rintro ⟨b, hb⟩; exact ⟨⟨b.1, by simp [leafCount]⟩, (heq_idx b).symm.trans hb⟩
        · rintro ⟨i, hi⟩
          exact ⟨⟨i.1, by have := i.2; simp [leafCount] at this; omega⟩, (heq_idx _).trans hi⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
        constructor
        · intro h i
          exact (heq_idx ⟨i.1, by have := i.2; simp [leafCount] at this; omega⟩).symm.trans (h _)
        · intro h b; exact (heq_idx b).trans (h _)
    have hprob_eq : prodProb (leafBias topIsOr [w] q)
        (fun y => dt.eval y == evalPartialSipser topIsOr [w] st y) =
        prodProb (leafBias topIsOr [w] q)
          (fun y => dt.eval y ==
            (if topIsOr then decide (∃ i : Fin (leafCount [w]), y i = true)
             else decide (∀ i : Fin (leafCount [w]), y i = true))) := by
      unfold prodProb; apply Finset.sum_congr rfl; intro y _
      by_cases hnz : prodWeight (leafBias topIsOr [w] q) y = 0
      · simp [hnz]
      · have hs : evalPartialSipser topIsOr [w] st y =
            if topIsOr then decide (∃ i : Fin (leafCount [w]), y i = true)
            else decide (∀ i : Fin (leafCount [w]), y i = true) := by
          unfold evalPartialSipser; rw [funext (hsupp_eq y hnz), heval_sipser]
        simp only [hs]
    have hP_eq : partialRareProb topIsOr [w] st q = ∏ i : Fin (leafCount [w]), (1 - q i) := by
      rw [partialRareProb_eq_prodProb topIsOr [w] (fun r hr => by simp at hr; subst hr; exact hw)
          st q hstq]
      have hsame : prodProb (leafBias topIsOr [w] q)
          (fun y => evalPartialSipser topIsOr [w] st y == !topIsOr) =
          prodProb (leafBias topIsOr [w] q)
            (fun y => (if topIsOr then decide (∃ i, y i = true) else decide (∀ i, y i = true)) ==
              !topIsOr) := by
        unfold prodProb; apply Finset.sum_congr rfl; intro y _
        by_cases hnz : prodWeight (leafBias topIsOr [w] q) y = 0
        · simp [hnz]
        · have hs : evalPartialSipser topIsOr [w] st y =
              if topIsOr then decide (∃ i : Fin (leafCount [w]), y i = true)
              else decide (∀ i : Fin (leafCount [w]), y i = true) := by
            unfold evalPartialSipser; rw [funext (hsupp_eq y hnz), heval_sipser]
          simp only [hs]
      rw [hsame]
      cases topIsOr with
      | true =>
        have hlb : leafBias true [w] q = q := by funext i; unfold leafBias layerIsOr; simp
        rw [hlb]
        have hfn : (fun y : Fin (leafCount [w]) → Bool => (decide (∃ i, y i = true) == false)) =
            (fun y => decide (∀ i, y i = false)) := by funext y; apply Bool.eq_iff_iff.mpr; simp
        simp only [↓reduceIte, Bool.not_true]; rw [hfn, prodProb_allFalse]
      | false =>
        have hlb : leafBias false [w] q = fun i => 1 - q i := by funext i; unfold leafBias layerIsOr; simp
        rw [hlb]; simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, beq_true]
        rw [prodProb_allTrue]
    rw [hprob_eq, hP_eq]
    have hdepQ : (dt.depth : ℚ) * qMax ≤ (k : ℚ) * qMax :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdep) hqMax0
    cases topIsOr with
    | true =>
      have hlb : leafBias true [w] q = q := by funext i; unfold leafBias layerIsOr; simp
      rw [hlb]; simp only [↓reduceIte]
      have hdt := dt_anyTrue_agree_le q qMax hq1 (fun i => (hq i).2) hqMax0 dt
      dsimp only at hdt; linarith
    | false =>
      have hlb : leafBias false [w] q = fun i => 1 - q i := by funext i; unfold leafBias layerIsOr; simp
      rw [hlb]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hdt := dt_allTrue_agree_le q qMax hq1 (fun i => (hq i).2) hqMax0 dt
      dsimp only at hdt; linarith

/-- Marginalization over a coordinate subset `S`: if `q_old` and `q_new` agree outside `S`, and
every `S`-fixing of `f` has `prodProb q_new ≤ B`, then `prodProb q_old f ≤ B`. -/
theorem prodProb_marginalize_subset {M : ℕ} (S : Finset (Fin M))
    (q_old q_new : Fin M → ℚ)
    (hqo : ∀ b, 0 ≤ q_old b ∧ q_old b ≤ 1)
    (hagree : ∀ b ∉ S, q_old b = q_new b)
    (f : (Fin M → Bool) → Bool) (B : ℚ)
    (hbound : ∀ y_fix : Fin M → Bool,
      prodProb q_new (fun y => f (fun b => if b ∈ S then y_fix b else y b)) ≤ B) :
    prodProb q_old f ≤ B := by
  let e : (Fin M → Bool) ≃ ((↥S → Bool) × ({ b // b ∉ S } → Bool)) :=
    Equiv.piEquivPiSubtypeProd (fun b => b ∈ S) (fun _ => Bool)
  have hwt_split : ∀ (q : Fin M → ℚ) (y : Fin M → Bool),
      prodWeight q y =
      (∏ b : ↥S, bernWeight (q b.1) ((e y).1 b)) *
      (∏ b : { b // b ∉ S }, bernWeight (q b.1) ((e y).2 b)) := by
    intro q y
    unfold prodWeight
    rw [← Finset.prod_mul_prod_compl S]
    congr 1
    · rw [← Finset.prod_attach S]; rfl
    · rw [← Finset.prod_attach Sᶜ]
      apply Finset.prod_nbij (fun b => ⟨b.1, Finset.mem_compl.mp b.2⟩)
      · intro _ _; exact Finset.mem_univ _
      · intro _ _ _ _ h; exact Subtype.ext (Subtype.mk.inj h)
      · intro b _; exact ⟨⟨b.1, Finset.mem_compl.mpr b.2⟩, Finset.mem_univ _, rfl⟩
      · intro _ _; rfl
  have hsum1 : ∀ (q : Fin M → ℚ),
      (∑ x1 : ↥S → Bool, ∏ b : ↥S, bernWeight (q b.1) (x1 b) = 1) ∧
      (∑ x2 : { b // b ∉ S } → Bool, ∏ b : { b // b ∉ S }, bernWeight (q b.1) (x2 b) = 1) := by
    intro q
    constructor
    · rw [← Fintype.prod_sum]; apply Finset.prod_eq_one; intro b _
      rw [Fintype.sum_bool]; unfold bernWeight; simp
    · rw [← Fintype.prod_sum]; apply Finset.prod_eq_one; intro b _
      rw [Fintype.sum_bool]; unfold bernWeight; simp
  have hq2_eq : ∀ x2 : { b // b ∉ S } → Bool,
      (∏ b : { b // b ∉ S }, bernWeight (q_new b.1) (x2 b)) =
      (∏ b : { b // b ∉ S }, bernWeight (q_old b.1) (x2 b)) := by
    intro x2; apply Finset.prod_congr rfl; intro b _; rw [hagree b.1 b.2]
  have hident : prodProb q_old f =
      ∑ y_fix : Fin M → Bool, prodWeight q_old y_fix *
        prodProb q_new (fun y => f (fun b => if b ∈ S then y_fix b else y b)) := by
    let w1 (q : Fin M → ℚ) (x1 : ↥S → Bool) := ∏ b : ↥S, bernWeight (q b.1) (x1 b)
    let w2 (q : Fin M → ℚ) (x2 : { b // b ∉ S } → Bool) :=
      ∏ b : { b // b ∉ S }, bernWeight (q b.1) (x2 b)
    have hinner : ∀ y_fix : Fin M → Bool,
        prodProb q_new (fun y => f (fun b => if b ∈ S then y_fix b else y b)) =
        ∑ x2 : { b // b ∉ S } → Bool,
          w2 q_old x2 * (if f (e.symm ((e y_fix).1, x2)) = true then 1 else 0) := by
      intro y_fix; unfold prodProb
      rw [Fintype.sum_equiv e _ (fun p =>
        w1 q_new p.1 * (w2 q_old p.2 * (if f (e.symm ((e y_fix).1, p.2)) = true then 1 else 0)))]
      · rw [Fintype.sum_prod_type]
        simp_rw [← Finset.mul_sum]
        rw [← Finset.sum_mul Finset.univ (w1 q_new)
          (∑ i, w2 q_old i * if f (e.symm ((e y_fix).1, i)) = true then 1 else 0),
          (hsum1 q_new).1, one_mul]
      · intro y
        have hov : (fun b => if b ∈ S then y_fix b else y b) = e.symm ((e y_fix).1, (e y).2) := by
          apply e.injective; rw [Equiv.apply_symm_apply]
          apply Prod.ext <;> funext b <;> simp [e, b.2]
        have hfov : f (fun b => if b ∈ S then y_fix b else y b) = f (e.symm ((e y_fix).1, (e y).2)) :=
          congrArg f hov
        simp only [hfov, hwt_split q_new y, hq2_eq, w1, w2]; split_ifs <;> ring
    simp_rw [hinner]
    rw [Fintype.sum_equiv e _ (fun p =>
      w2 q_old p.2 * (w1 q_old p.1 *
        ∑ x2 : { b // b ∉ S } → Bool,
          w2 q_old x2 * (if f (e.symm (p.1, x2)) = true then 1 else 0)))]
    · rw [Fintype.sum_prod_type]
      have hpull : ∀ x1 : ↥S → Bool,
          ∑ x2 : { b // b ∉ S } → Bool, w2 q_old x2 * (w1 q_old x1 *
            ∑ z2 : { b // b ∉ S } → Bool, w2 q_old z2 *
              (if f (e.symm (x1, z2)) = true then 1 else 0)) =
          w1 q_old x1 * ∑ z2 : { b // b ∉ S } → Bool,
            w2 q_old z2 * (if f (e.symm (x1, z2)) = true then 1 else 0) := fun x1 => by
        rw [← Finset.sum_mul, (hsum1 q_old).2, one_mul]
      simp_rw [hpull]
      unfold prodProb
      rw [Fintype.sum_equiv e _ (fun p =>
        w1 q_old p.1 * (w2 q_old p.2 * (if f (e.symm (p.1, p.2)) = true then 1 else 0)))]
      · rw [Fintype.sum_prod_type]; apply Finset.sum_congr rfl; intro x1 _; rw [Finset.mul_sum]
      · intro y; have hy : e.symm ((e y).1, (e y).2) = y := e.left_inv y
        rw [hy, hwt_split q_old y]; split_ifs <;> ring
    · intro y_fix; rw [hwt_split q_old y_fix]; ring
  rw [hident]
  calc ∑ y_fix : Fin M → Bool, prodWeight q_old y_fix *
        prodProb q_new (fun y => f (fun b => if b ∈ S then y_fix b else y b))
      ≤ ∑ y_fix : Fin M → Bool, prodWeight q_old y_fix * B :=
        Finset.sum_le_sum (fun y_fix _ =>
          mul_le_mul_of_nonneg_left (hbound y_fix) (prodWeight_nonneg hqo y_fix))
    _ = (∑ y_fix : Fin M → Bool, prodWeight q_old y_fix) * B := by rw [← Finset.sum_mul]
    _ = B := by rw [sum_prodWeight_eq_one, one_mul]

/-- Fix a subset `S` of variables in a `BoolDT M` to constants `val`, without increasing depth. -/
def fixConstDT {M : ℕ} (S : Finset (Fin M)) (val : Fin M → Bool) : BoolDT M → BoolDT M
  | .leaf b => .leaf b
  | .branch i lo hi =>
    if i ∈ S then
      if val i then fixConstDT S val hi else fixConstDT S val lo
    else
      .branch i (fixConstDT S val lo) (fixConstDT S val hi)

/-- `fixConstDT` preserves evaluation on overridden inputs and does not increase depth. -/
theorem fixConstDT_spec {M : ℕ} (S : Finset (Fin M)) (val : Fin M → Bool) :
    ∀ dt : BoolDT M,
      (fixConstDT S val dt).depth ≤ dt.depth ∧
      ∀ y : Fin M → Bool,
        (fixConstDT S val dt).eval y = dt.eval (fun b => if b ∈ S then val b else y b)
  | .leaf _ => ⟨le_rfl, fun _ => rfl⟩
  | .branch i lo hi => by
    have ⟨hd1, he1⟩ := fixConstDT_spec S val lo
    have ⟨hd2, he2⟩ := fixConstDT_spec S val hi
    unfold fixConstDT
    by_cases hiS : i ∈ S
    · simp only [hiS, ↓reduceIte]
      cases hv : val i with
      | true =>
        simp only [↓reduceIte]
        refine ⟨by simp only [BoolDT.depth]; omega, fun y => ?_⟩
        simp only [BoolDT.eval, hiS, hv, ↓reduceIte]; exact he2 y
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨by simp only [BoolDT.depth]; omega, fun y => ?_⟩
        simp only [BoolDT.eval, hiS, hv, Bool.false_eq_true, ↓reduceIte]; exact he1 y
    · simp only [hiS, ↓reduceIte, BoolDT.depth]
      refine ⟨by omega, fun y => ?_⟩
      simp only [BoolDT.eval, hiS, ↓reduceIte]; cases y i <;> simp [he1, he2]

/-- Transport a `LayeredAC0` circuit along an equality of depths `h : L₁ = L₂`. -/
def castLayered {n L₁ L₂ : ℕ} (h : L₁ = L₂) (C : LayeredAC0 n L₁) : LayeredAC0 n L₂ := h ▸ C

/-- `castLayered` preserves evaluation, `upperGates`, and `botWidthLe`. -/
theorem castLayered_spec {n L₁ L₂ : ℕ} (h : L₁ = L₂) (C : LayeredAC0 n L₁) :
    (∀ isOr y, (castLayered h C).eval isOr y = C.eval isOr y) ∧
    (castLayered h C).upperGates = C.upperGates ∧
    (∀ k, C.botWidthLe k → (castLayered h C).botWidthLe k) := by
  subst h; exact ⟨fun _ _ => rfl, rfl, fun _ hW => hW⟩

/-- Fix a subset `S` of variables in a `LayeredAC0 M L` circuit to constants `val`. -/
def fixConstLayered {M : ℕ} (S : Finset (Fin M)) (val : Fin M → Bool) :
    {L : ℕ} → LayeredAC0 M L → LayeredAC0 M L
  | 0, .const b => .const b
  | 0, .lit pos i =>
    if i ∈ S then .const (if pos then val i else !(val i)) else .lit pos i
  | _ + 1, cs => cs.map (fixConstLayered S val)

/-- `fixConstLayered` preserves `upperGates`, `botWidthLe`, and evaluates on overridden inputs. -/
theorem fixConstLayered_spec {M : ℕ} (S : Finset (Fin M)) (val : Fin M → Bool) :
    ∀ {L : ℕ} (C : LayeredAC0 M L),
      (fixConstLayered S val C).upperGates = C.upperGates ∧
      (∀ k, C.botWidthLe k → (fixConstLayered S val C).botWidthLe k) ∧
      ∀ (isOr : Bool) (y : Fin M → Bool),
        (fixConstLayered S val C).eval isOr y =
          C.eval isOr (fun b => if b ∈ S then val b else y b)
  | 0, .const _ => ⟨rfl, fun _ _ => trivial, fun _ _ => rfl⟩
  | 0, .lit pos i => by
    refine ⟨rfl, fun _ _ => trivial, fun isOr y => ?_⟩
    change LayeredAC0.eval (L := 0) (if i ∈ S then Depth0Leaf.const (if pos then val i else !(val i))
      else Depth0Leaf.lit pos i) isOr y = _
    by_cases hi : i ∈ S <;> simp [hi, LayeredAC0.eval]
  | L + 1, cs => by
    refine ⟨?_, ?_, fun isOr y => ?_⟩
    · cases L with
      | zero => rfl
      | succ L' =>
        change 1 + ((cs.map (fixConstLayered S val)).map LayeredAC0.upperGates).sum =
          1 + (cs.map LayeredAC0.upperGates).sum
        congr 1; rw [List.map_map]
        exact congrArg List.sum (List.map_congr_left (fun c _ => (fixConstLayered_spec S val c).1))
    · intro k hW
      cases L with
      | zero => simpa [fixConstLayered, LayeredAC0.botWidthLe] using hW
      | succ L' =>
        change ∀ c' ∈ cs.map (fixConstLayered S val), c'.botWidthLe k
        intro c' hc'; rw [List.mem_map] at hc'; rcases hc' with ⟨c, hcm, rfl⟩
        exact (fixConstLayered_spec S val c).2.1 k (hW c hcm)
    · cases isOr with
      | true =>
        change (cs.map (fixConstLayered S val)).any (fun c => c.eval false y) =
          cs.any (fun c => c.eval false (fun b => if b ∈ S then val b else y b))
        rw [List.any_map]
        apply Bool.eq_iff_iff.mpr; simp only [List.any_eq_true, Function.comp_def]
        constructor <;> rintro ⟨c, hc, hv⟩ <;> refine ⟨c, hc, ?_⟩ <;>
          have he := (fixConstLayered_spec S val c).2.2 false y <;> simp_all
      | false =>
        change (cs.map (fixConstLayered S val)).all (fun c => c.eval true y) =
          cs.all (fun c => c.eval true (fun b => if b ∈ S then val b else y b))
        rw [List.all_map]
        apply Bool.eq_iff_iff.mpr; simp only [List.all_eq_true, Function.comp_def]
        constructor <;> intro h c hc <;>
          have he := (fixConstLayered_spec S val c).2.2 true y <;> have := h c hc <;> simp_all

/-- Exact single-round coupling identity connecting `prodProb` on `ws_top ++ [B]` to an average
over `π ~ multiProjWeight` of `prodProb` on `ws_top` (with raw fresh-bit biases `rawQ`). -/
theorem single_round_exact_coupling (topIsOr : Bool) (ws_top : List ℕ) (B : ℕ) (hB : 0 < B)
    (q : Fin (leafCount (ws_top ++ [B])) → ℚ) (lam alpha qMax : ℚ) (hlam0 : 0 < lam)
    (f : (Fin (leafCount (ws_top ++ [B])) → Bool) → Bool) :
    let e := appendBlockEquiv ws_top B hB
    let bot := layerIsOr topIsOr ws_top.length
    let isDual : Bool := !bot
    let rawQ : Fin (leafCount ws_top) → ℚ :=
      fun b => hybridFreshZeroProb (blockQ hB q b) lam alpha qMax
    prodProb (leafBias topIsOr (ws_top ++ [B]) q) f =
      ∑ π : Fin (leafCount ws_top) → BlockProj B,
        multiProjWeight (blockQ hB q) lam alpha qMax π *
        prodProb (leafBias topIsOr ws_top rawQ)
          (fun y => f (fun i =>
            (if isDual then applyDualMultiProj π y else applyMultiProj π y) (e i).1 (e i).2)) := by
  intro e bot isDual rawQ
  let g : (Fin (leafCount ws_top) → Fin B → Bool) → ℚ := fun z =>
    if f (fun i => z (e i).1 (e i).2) = true then 1 else 0
  let eFun : (Fin (leafCount (ws_top ++ [B])) → Bool) ≃
      (Fin (leafCount ws_top) → Fin B → Bool) :=
    { toFun := fun x b j => x (e.symm (b, j))
      invFun := fun z i => z (e i).1 (e i).2
      left_inv := fun x => by funext i; simp [e]
      right_inv := fun z => by funext b j; simp [e] }
  have hpar : layerIsOr topIsOr (ws_top ++ [B]).length = !bot := by
    rw [List.length_append, List.length_singleton]
    dsimp only [bot]; unfold layerIsOr
    by_cases h : ws_top.length % 2 = 0
    · have h1 : (ws_top.length + 1) % 2 ≠ 0 := by omega
      simp [h, h1]
    · have h1 : (ws_top.length + 1) % 2 = 0 := by omega
      simp [h, h1]
  have hLHS : prodProb (leafBias topIsOr (ws_top ++ [B]) q) f =
      ∑ z : Fin (leafCount ws_top) → Fin B → Bool,
        (∏ b : Fin (leafCount ws_top),
          prodWeight (if bot then blockQ hB q b else fun j => 1 - blockQ hB q b j) (z b)) * g z := by
    unfold prodProb
    rw [Fintype.sum_equiv eFun _ _]
    intro x
    have hval : g (eFun x) = if f x = true then 1 else 0 := by
      dsimp only [g, eFun]
      have hinv : (fun i => x (e.symm (e i))) = x := funext fun i => by simp
      change (if f (fun i => x (e.symm (e i))) = true then 1 else 0) = _
      rw [hinv]
    have hwt : prodWeight (leafBias topIsOr (ws_top ++ [B]) q) x =
        ∏ b : Fin (leafCount ws_top),
          prodWeight (if bot then blockQ hB q b else fun j => 1 - blockQ hB q b j) (eFun x b) := by
      unfold prodWeight
      rw [Fintype.prod_equiv e _
        (fun p : Fin (leafCount ws_top) × Fin B =>
          bernWeight ((if bot then blockQ hB q p.1 else fun j => 1 - blockQ hB q p.1 j) p.2)
            (eFun x p.1 p.2))]
      · exact Fintype.prod_prod_type _
      · intro i
        have hbq : blockQ hB q (e i).1 (e i).2 = q i := by unfold blockQ; simp [e]
        have hefun_i : eFun x (e i).1 (e i).2 = x i := by simp [eFun]
        rw [hefun_i]; unfold leafBias; rw [hpar]
        cases bot <;> simp [hbq]
    rw [hval, hwt]; split_ifs <;> ring
  rw [hLHS]
  have hcouple : ∑ z : Fin (leafCount ws_top) → Fin B → Bool,
      (∏ b : Fin (leafCount ws_top),
        prodWeight (if bot then blockQ hB q b else fun j => 1 - blockQ hB q b j) (z b)) * g z =
      ∑ π : Fin (leafCount ws_top) → BlockProj B,
        multiProjWeight (blockQ hB q) lam alpha qMax π *
        ∑ y : Fin (leafCount ws_top) → Bool,
          prodWeight (leafBias topIsOr ws_top rawQ) y *
          g (if isDual then applyDualMultiProj π y else applyMultiProj π y) := by
    dsimp only [isDual]
    have hlb : leafBias topIsOr ws_top rawQ = fun b => if bot then 1 - rawQ b else rawQ b :=
      funext fun _ => rfl
    rw [hlb]
    have haux : ∀ b0 : Bool,
        ∑ z : Fin (leafCount ws_top) → Fin B → Bool,
          (∏ b : Fin (leafCount ws_top),
            prodWeight (if b0 then blockQ hB q b else fun j => 1 - blockQ hB q b j) (z b)) * g z =
        ∑ π : Fin (leafCount ws_top) → BlockProj B,
          multiProjWeight (blockQ hB q) lam alpha qMax π *
          ∑ y : Fin (leafCount ws_top) → Bool,
            prodWeight (fun b => if b0 then 1 - rawQ b else rawQ b) y *
            g (if !b0 then applyDualMultiProj π y else applyMultiProj π y) := by
      intro b0; cases b0 with
      | true =>
        simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        exact (multiProj_exact_coupling (blockQ hB q) lam alpha qMax hlam0 g).symm
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
        exact (dualMultiProj_exact_coupling (blockQ hB q) lam alpha qMax hlam0 g).symm
    exact haux bot
  rw [hcouple]
  apply Finset.sum_congr rfl; intro π _; congr 1
  unfold prodProb; apply Finset.sum_congr rfl; intro y _
  dsimp only [g]; split_ifs <;> ring

/-- Base case (`r = 0`) of `hrst17_iterative_collapse` on a 2-layer tree `[w₁, B]`. -/
theorem hrst17_iterative_collapse_base (lam alpha qMax : ℚ) (k S : ℕ)
    (hqMax0 : 0 < qMax) (hqMax1 : qMax ≤ 1) (hkq : (k : ℚ) * qMax ≤ 1 / 2)
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1 / 2) (ha0 : 0 < alpha) (ha1 : alpha ≤ 1)
    (topIsOr : Bool) (w₁ B : ℕ) (hw₁ : 0 < w₁) (hB : 0 < B) (hpos : ∀ w ∈ [w₁, B], 0 < w)
    (st : Fin (leafCount [w₁, B]) → Option Bool) (q : Fin (leafCount [w₁, B]) → ℚ)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ qMax) (hstq : ∀ i, st i ≠ none → q i = 0)
    (isOr : Bool) (C : LayeredAC0 (leafCount [w₁, B]) 2) (hW : C.botWidthLe k) (hS : C.upperGates ≤ S) :
    prodProb (leafBias topIsOr [w₁, B] q)
        (fun x => C.eval isOr x == evalPartialSipser topIsOr [w₁, B] st x) ≤
      finalExpectedMaxBias topIsOr lam alpha qMax [w₁, B] hpos st q +
        (k : ℚ) * qMax + (S : ℚ) * (32 * lam * (k : ℚ) / alpha) ^ k := by
  have hlam1' : lam ≤ 1 := by linarith
  have ha0' : 0 ≤ alpha := le_of_lt ha0
  have hqMax0' : 0 ≤ qMax := le_of_lt hqMax0
  have hw₁_pos : ∀ w ∈ [w₁], 0 < w := fun w hw => by simp at hw; subst hw; exact hw₁
  have hq1 : ∀ (b : Fin (leafCount [w₁])) (j : Fin B),
      0 ≤ blockQ (ws := [w₁]) hB q b j ∧ blockQ (ws := [w₁]) hB q b j ≤ 1 :=
    fun b j => ⟨(hq _).1, le_trans (hq _).2 hqMax1⟩
  let e := appendBlockEquiv [w₁] B hB
  let isDual : Bool := !(layerIsOr topIsOr 1)
  let rawQ : Fin (leafCount [w₁]) → ℚ := fun b =>
    hybridFreshZeroProb (blockQ (ws := [w₁]) hB q b) lam alpha qMax
  have hrawQ_bds : ∀ b, 0 ≤ rawQ b ∧ rawQ b ≤ qMax := fun b =>
    hybridFreshZeroProb_bounds (hq1 b) hlam0 hlam1' ha0' ha1 hqMax0'
  have hrawBias_bds : ∀ b, 0 ≤ leafBias topIsOr [w₁] rawQ b ∧ leafBias topIsOr [w₁] rawQ b ≤ 1 := fun b => by
    unfold leafBias; split_ifs <;> constructor <;> linarith [(hrawQ_bds b).1, (hrawQ_bds b).2]
  have hsc := single_round_exact_coupling topIsOr [w₁] B hB q lam alpha qMax hlam0
    (fun x => C.eval isOr x == evalPartialSipser topIsOr ([w₁] ++ [B]) st x)
  change prodProb (leafBias topIsOr ([w₁] ++ [B]) q)
    (fun x => C.eval isOr x == evalPartialSipser topIsOr ([w₁] ++ [B]) st x) ≤ _
  rw [hsc]
  let F := depth2ToSplitFormula e isOr C
  have ⟨hsw_eval, hsw_prob⟩ := hrst17_unified_projection_switching
    (q := blockQ (ws := [w₁]) hB q) (lam := lam) (alpha := alpha) (qMax := qMax) (k := k) (t := k)
    (fun b j => hq _) hqMax0' hqMax1 hkq hlam0 hlam1 ha0 ha1 isDual (!isOr) F
    ((depth2ToSplitFormula_spec e isOr C).1 k hW)
  have hS1 : 1 ≤ S := by change 1 + _ ≤ S at hS; omega
  have hpt : ∀ π : Fin (leafCount [w₁]) → BlockProj B,
      multiProjWeight (blockQ (ws := [w₁]) hB q) lam alpha qMax π *
      prodProb (leafBias topIsOr [w₁] rawQ)
        (fun y => C.eval isOr (fun i =>
            (if isDual then applyDualMultiProj π y else applyMultiProj π y) (e i).1 (e i).2) ==
          evalPartialSipser topIsOr [w₁, B] st (fun i =>
            (if isDual then applyDualMultiProj π y else applyMultiProj π y) (e i).1 (e i).2)) ≤
      multiProjWeight (blockQ (ws := [w₁]) hB q) lam alpha qMax π *
        (finalExpectedMaxBias topIsOr lam alpha qMax [w₁] hw₁_pos
          (stepSt topIsOr (ws := [w₁]) hB st π) (stepQ topIsOr (ws := [w₁]) hB st q lam alpha qMax π) +
          (k : ℚ) * qMax) +
      (if k ≤ (switchedDT isDual (!isOr) F π).depth then
        multiProjWeight (blockQ (ws := [w₁]) hB q) lam alpha qMax π else 0) := by
    intro π
    have hwt_nn := multiProjWeight_nonneg (qMax := qMax) hq1 (le_of_lt hlam0) hlam1' ha0' ha1 π
    by_cases hnz : multiProjWeight (blockQ (ws := [w₁]) hB q) lam alpha qMax π = 0
    · simp [hnz]
    · by_cases hbad : k ≤ (switchedDT isDual (!isOr) F π).depth
      · simp only [hbad, ↓reduceIte]
        have hle1 := prodProb_le_one hrawBias_bds (fun y => C.eval isOr (fun i =>
            (if isDual then applyDualMultiProj π y else applyMultiProj π y) (e i).1 (e i).2) ==
          evalPartialSipser topIsOr [w₁, B] st (fun i =>
            (if isDual then applyDualMultiProj π y else applyMultiProj π y) (e i).1 (e i).2))
        have hq_step := (stepQ_inv topIsOr (ws := [w₁]) hB st q lam alpha qMax hq hqMax0' hqMax1
          hlam0 hlam1' ha0' ha1 π).2
        have hfnn := finalExpectedMaxBias_nonneg topIsOr lam alpha qMax hlam0 hlam1' ha0' ha1 hqMax0' hqMax1
          [w₁] hw₁_pos (stepSt topIsOr (ws := [w₁]) hB st π)
          (stepQ topIsOr (ws := [w₁]) hB st q lam alpha qMax π) hq_step
        have hkq0 : 0 ≤ (k : ℚ) * qMax := by positivity
        nlinarith
      · simp only [hbad, ↓reduceIte, add_zero]
        apply mul_le_mul_of_nonneg_left _ hwt_nn
        have hdep_le : (switchedDT isDual (!isOr) F π).depth ≤ k := le_of_not_ge hbad
        have hfn_eq : (fun y : Fin (leafCount [w₁]) → Bool => C.eval isOr (fun i =>
              (if isDual then applyDualMultiProj π y else applyMultiProj π y) (e i).1 (e i).2) ==
            evalPartialSipser topIsOr [w₁, B] st (fun i =>
              (if isDual then applyDualMultiProj π y else applyMultiProj π y) (e i).1 (e i).2)) =
            (fun y => (switchedDT isDual (!isOr) F π).eval y ==
              evalPartialSipser topIsOr [w₁] (stepSt topIsOr (ws := [w₁]) hB st π) y) := by
          funext y; congr 1
          · have hspec := (depth2ToSplitFormula_spec e isOr C).2
              (if isDual then applyDualMultiProj π y else applyMultiProj π y)
            rw [hsw_eval π y]; cases isOr <;> simpa [F] using hspec.symm
          · exact evalPartialSipser_step topIsOr [w₁] B hB hw₁_pos st q lam alpha qMax hstq π hnz y
        rw [hfn_eq]
        let S_fix : Finset (Fin (leafCount [w₁])) :=
          Finset.univ.filter (fun b => stepSt topIsOr (ws := [w₁]) hB st π b ≠ none)
        apply prodProb_marginalize_subset S_fix (leafBias topIsOr [w₁] rawQ)
          (leafBias topIsOr [w₁] (stepQ topIsOr (ws := [w₁]) hB st q lam alpha qMax π)) hrawBias_bds
        · intro b hnb
          have hnone : stepSt topIsOr (ws := [w₁]) hB st π b = none := by
            by_contra hne; exact hnb (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hne⟩)
          unfold leafBias stepQ rawQ; simp [hnone]
        · intro y_fix
          have hov_eq : (fun y : Fin (leafCount [w₁]) → Bool =>
              (switchedDT isDual (!isOr) F π).eval (fun b => if b ∈ S_fix then y_fix b else y b) ==
              evalPartialSipser topIsOr [w₁] (stepSt topIsOr (ws := [w₁]) hB st π)
                (fun b => if b ∈ S_fix then y_fix b else y b)) =
              (fun y => (fixConstDT S_fix y_fix (switchedDT isDual (!isOr) F π)).eval y ==
                evalPartialSipser topIsOr [w₁] (stepSt topIsOr (ws := [w₁]) hB st π) y) := by
            funext y; congr 1
            · exact ((fixConstDT_spec S_fix y_fix _).2 y).symm
            · unfold evalPartialSipser; congr 1; funext b
              by_cases hb : b ∈ S_fix
              · cases hst : stepSt topIsOr (ws := [w₁]) hB st π b with
                | none => exact absurd hst (Finset.mem_filter.mp hb).2
                | some _ => rfl
              · simp [hb]
          rw [hov_eq]
          have ⟨hstq', hq'⟩ := stepQ_inv topIsOr (ws := [w₁]) hB st q lam alpha qMax hq hqMax0' hqMax1
            hlam0 hlam1' ha0' ha1 π
          simpa only [finalExpectedMaxBias] using dt_singleGate_partialSipser_agree_le topIsOr w₁ hw₁
            (stepSt topIsOr (ws := [w₁]) hB st π) (stepQ topIsOr (ws := [w₁]) hB st q lam alpha qMax π) qMax
            hq' hqMax0' hqMax1 hstq' (fixConstDT S_fix y_fix (switchedDT isDual (!isOr) F π)) k
            (le_trans (fixConstDT_spec S_fix y_fix _).1 hdep_le)
  have hsum_le := Finset.sum_le_sum (s := Finset.univ) (fun π _ => hpt π)
  rw [Finset.sum_add_distrib] at hsum_le
  have hfirst : ∑ π : Fin (leafCount [w₁]) → BlockProj B,
      multiProjWeight (blockQ (ws := [w₁]) hB q) lam alpha qMax π *
        (finalExpectedMaxBias topIsOr lam alpha qMax [w₁] hw₁_pos
          (stepSt topIsOr (ws := [w₁]) hB st π) (stepQ topIsOr (ws := [w₁]) hB st q lam alpha qMax π) +
          (k : ℚ) * qMax) =
      finalExpectedMaxBias topIsOr lam alpha qMax [w₁, B] hpos st q + (k : ℚ) * qMax := by
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_multiProjWeight_eq_one, one_mul]
    congr 1
    exact (finalExpectedMaxBias_append topIsOr lam alpha qMax [w₁] (by simp) B hB hw₁_pos st q).symm
  have hS1Q : (1 : ℚ) ≤ (S : ℚ) := by exact_mod_cast hS1
  have hpow_nn : (0 : ℚ) ≤ (32 * lam * (k : ℚ) / alpha) ^ k := pow_nonneg (div_nonneg (by positivity) ha0') k
  exact le_trans hsum_le (by linarith [mul_le_mul_of_nonneg_right hS1Q hpow_nn])

/-- **Iterative `r + 1` Round Collapse Theorem:**
For any `ws` of length `r + 2` (`r ≥ 0`) and any `LayeredAC0` circuit `C` of depth `r + 2`,
root polarity `isOr`, bottom width `≤ k`, and `upperGates ≤ S`, the agreement with
`evalPartialSipser topIsOr ws st` under `leafBias topIsOr ws q` is at most
`finalExpectedMaxBias + k * qMax + (r + 1) * S * (32 * lam * k / alpha) ^ k`. -/
theorem hrst17_iterative_collapse (lam alpha qMax : ℚ) (k S : ℕ)
    (hqMax0 : 0 < qMax) (hqMax1 : qMax ≤ 1) (hkq : (k : ℚ) * qMax ≤ 1 / 2)
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1 / 2) (ha0 : 0 < alpha) (ha1 : alpha ≤ 1) :
    ∀ (r : ℕ) (topIsOr : Bool) (ws : List ℕ) (_hlen : ws.length = r + 2) (hpos : ∀ w ∈ ws, 0 < w)
      (st : Fin (leafCount ws) → Option Bool) (q : Fin (leafCount ws) → ℚ)
      (_hq : ∀ i, 0 ≤ q i ∧ q i ≤ qMax) (_hstq : ∀ i, st i ≠ none → q i = 0)
      (isOr : Bool) (C : LayeredAC0 (leafCount ws) (r + 2)) (_hW : C.botWidthLe k) (_hS : C.upperGates ≤ S),
      prodProb (leafBias topIsOr ws q) (fun x => C.eval isOr x == evalPartialSipser topIsOr ws st x) ≤
      finalExpectedMaxBias topIsOr lam alpha qMax ws hpos st q +
        (k : ℚ) * qMax + ((r + 1 : ℕ) : ℚ) * (S : ℚ) * (32 * lam * (k : ℚ) / alpha) ^ k := by
  have hlam1' : lam ≤ 1 := by linarith
  have ha0' : 0 ≤ alpha := le_of_lt ha0
  have hqMax0' : 0 ≤ qMax := le_of_lt hqMax0
  intro r
  induction r with
  | zero =>
    intro topIsOr ws hlen hpos st q hq hstq isOr C hW hS
    cases ws with
    | nil => simp at hlen
    | cons w₁ r1 =>
      cases r1 with
      | nil => simp at hlen
      | cons B r2 =>
        cases r2 with
        | cons _ _ => simp at hlen
        | nil =>
          simpa only [Nat.zero_add, Nat.cast_one, one_mul] using
            hrst17_iterative_collapse_base lam alpha qMax k S hqMax0 hqMax1 hkq hlam0 hlam1
              ha0 ha1 topIsOr w₁ B (hpos w₁ List.mem_cons_self)
              (hpos B (List.mem_cons_of_mem _ List.mem_cons_self)) hpos st q hq hstq isOr C hW hS
  | succ r' ih =>
    intro topIsOr ws hlen hpos st q hq hstq isOr C hW hS
    have hne : ws ≠ [] := fun h => by simp [h] at hlen
    let ws_top := ws.dropLast
    let B := ws.getLast hne
    have heq : ws_top ++ [B] = ws := List.dropLast_append_getLast hne
    have htop_len : ws_top.length = r' + 2 := by
      have := congrArg List.length heq; simp at this; omega
    have htop_ne : ws_top ≠ [] := fun h => by simp [h] at htop_len
    have hB : 0 < B := hpos B (List.getLast_mem hne)
    have htop_pos : ∀ w ∈ ws_top, 0 < w := fun w hw => hpos w (List.dropLast_subset _ hw)
    revert hpos st q hq hstq C hW hS
    rw [← heq]
    intro hpos st q hq hstq C hW hS
    have hq1 : ∀ (b : Fin (leafCount ws_top)) (j : Fin B),
        0 ≤ blockQ (ws := ws_top) hB q b j ∧ blockQ (ws := ws_top) hB q b j ≤ 1 :=
      fun b j => ⟨(hq _).1, le_trans (hq _).2 hqMax1⟩
    let e := appendBlockEquiv ws_top B hB
    let bot := layerIsOr topIsOr ws_top.length
    let isDual : Bool := !bot
    let rawQ : Fin (leafCount ws_top) → ℚ :=
      fun b => hybridFreshZeroProb (blockQ hB q b) lam alpha qMax
    have hrawQ_bds : ∀ b, 0 ≤ rawQ b ∧ rawQ b ≤ qMax :=
      fun b => hybridFreshZeroProb_bounds (hq1 b) hlam0 hlam1' ha0' ha1 hqMax0'
    have hrawBias_bds : ∀ b, 0 ≤ leafBias topIsOr ws_top rawQ b ∧
        leafBias topIsOr ws_top rawQ b ≤ 1 := fun b => by
      unfold leafBias; split_ifs <;> constructor <;> linarith [(hrawQ_bds b).1, (hrawQ_bds b).2]
    rw [single_round_exact_coupling topIsOr ws_top B hB q lam alpha qMax hlam0]
    let Fs := collectDepth2 e isOr C
    let isCNF : Bool := !(depth2Pol (r' + 1) isOr)
    have ⟨hFs_len, hFs_W⟩ := collectDepth2_spec e isOr C
    have hfam := hrst17_family_projection_switching
      (q := blockQ hB q) (lam := lam) (alpha := alpha) (qMax := qMax) (k := k) (t := k)
      (fun b j => hq _) hqMax0' hqMax1 hkq hlam0 hlam1 ha0 ha1 isDual isCNF Fs (hFs_W k hW)
    let rem : ℚ := (k : ℚ) * qMax + ((r' + 1 : ℕ) : ℚ) * (S : ℚ) * (32 * lam * (k : ℚ) / alpha) ^ k
    have hpt : ∀ π : Fin (leafCount ws_top) → BlockProj B,
        multiProjWeight (blockQ hB q) lam alpha qMax π *
        prodProb (leafBias topIsOr ws_top rawQ)
          (fun y =>
            C.eval isOr (fun i =>
              (if isDual then applyDualMultiProj π y else applyMultiProj π y) (e i).1 (e i).2) ==
            evalPartialSipser topIsOr (ws_top ++ [B]) st (fun i =>
              (if isDual then applyDualMultiProj π y else applyMultiProj π y) (e i).1 (e i).2)) ≤
        multiProjWeight (blockQ hB q) lam alpha qMax π *
          (finalExpectedMaxBias topIsOr lam alpha qMax ws_top htop_pos
            (stepSt topIsOr hB st π) (stepQ topIsOr hB st q lam alpha qMax π) + rem) +
        (if Fs.any (fun F => decide (k ≤ (switchedDT isDual isCNF F π).depth)) then
          multiProjWeight (blockQ hB q) lam alpha qMax π else 0) := by
      intro π
      have hwt_nn := multiProjWeight_nonneg (qMax := qMax) hq1 (le_of_lt hlam0) hlam1' ha0' ha1 π
      by_cases hnz : multiProjWeight (blockQ hB q) lam alpha qMax π = 0
      · simp [hnz]
      · by_cases hbad : Fs.any (fun F => decide (k ≤ (switchedDT isDual isCNF F π).depth)) = true
        · simp only [hbad, ↓reduceIte]
          have hle1 := prodProb_le_one hrawBias_bds (fun y => C.eval isOr (fun i =>
              (if isDual then applyDualMultiProj π y else applyMultiProj π y) (e i).1 (e i).2) ==
            evalPartialSipser topIsOr (ws_top ++ [B]) st (fun i =>
              (if isDual then applyDualMultiProj π y else applyMultiProj π y) (e i).1 (e i).2))
          have hfnn := finalExpectedMaxBias_nonneg topIsOr lam alpha qMax hlam0 hlam1'
            ha0' ha1 hqMax0' hqMax1 ws_top htop_pos (stepSt topIsOr hB st π)
            (stepQ topIsOr hB st q lam alpha qMax π)
            (stepQ_inv topIsOr hB st q lam alpha qMax hq hqMax0' hqMax1 hlam0 hlam1' ha0' ha1 π).2
          have hrem0 : 0 ≤ rem :=
            add_nonneg (by positivity) (mul_nonneg (by positivity) (pow_nonneg (div_nonneg (by positivity) ha0') k))
          nlinarith
        · have hbadf := Bool.eq_false_iff.mpr hbad
          simp only [hbadf, Bool.false_eq_true, ↓reduceIte, add_zero]
          apply mul_le_mul_of_nonneg_left _ hwt_nn
          have hall_ok : ∀ F ∈ Fs, (switchedDT isDual isCNF F π).depth ≤ k := fun F hF => by
            have hlt := List.any_eq_false.mp hbadf F hF
            simp only [decide_eq_true_eq] at hlt; exact le_of_not_ge hlt
          have ⟨hcol_up, hcol_W, hcol_ev⟩ := collapseLayeredAC0_spec e isDual π (q := blockQ hB q)
            (fun b j => hq _) hqMax0' hqMax1 hkq hlam0 hlam1 ha0 ha1 isOr C hW hall_ok
          have hfn_eq : (fun y : Fin (leafCount ws_top) → Bool => C.eval isOr (fun i =>
                (if isDual then applyDualMultiProj π y else applyMultiProj π y) (e i).1 (e i).2) ==
              evalPartialSipser topIsOr (ws_top ++ [B]) st (fun i =>
                (if isDual then applyDualMultiProj π y else applyMultiProj π y) (e i).1 (e i).2)) =
              (fun y => (collapseLayeredAC0 e isDual π isOr C).eval isOr y ==
                evalPartialSipser topIsOr ws_top (stepSt topIsOr hB st π) y) := by
            funext y; congr 1
            · exact (hcol_ev y).symm
            · exact evalPartialSipser_step topIsOr ws_top B hB htop_pos st q lam alpha qMax hstq π hnz y
          rw [hfn_eq]
          let S_fix : Finset (Fin (leafCount ws_top)) :=
            Finset.univ.filter (fun b => stepSt topIsOr hB st π b ≠ none)
          apply prodProb_marginalize_subset S_fix (leafBias topIsOr ws_top rawQ)
            (leafBias topIsOr ws_top (stepQ topIsOr hB st q lam alpha qMax π)) hrawBias_bds
          · intro b hnb
            have hnone : stepSt topIsOr hB st π b = none := by
              by_contra hne; exact hnb (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hne⟩)
            unfold leafBias stepQ rawQ; simp [hnone]
          · intro y_fix
            let C_fix := fixConstLayered S_fix y_fix (collapseLayeredAC0 e isDual π isOr C)
            have hov_eq : (fun y : Fin (leafCount ws_top) → Bool =>
                (collapseLayeredAC0 e isDual π isOr C).eval isOr (fun b => if b ∈ S_fix then y_fix b else y b) ==
                evalPartialSipser topIsOr ws_top (stepSt topIsOr hB st π)
                  (fun b => if b ∈ S_fix then y_fix b else y b)) =
                (fun y => C_fix.eval isOr y == evalPartialSipser topIsOr ws_top (stepSt topIsOr hB st π) y) := by
              funext y; congr 1
              · exact ((fixConstLayered_spec S_fix y_fix _).2.2 isOr y).symm
              · unfold evalPartialSipser; congr 1; funext b
                by_cases hb : b ∈ S_fix
                · cases hst : stepSt topIsOr hB st π b with
                  | none => exact absurd hst (Finset.mem_filter.mp hb).2
                  | some _ => rfl
                · simp [hb]
            rw [hov_eq]
            have ⟨hstq', hq'⟩ := stepQ_inv topIsOr hB st q lam alpha qMax hq hqMax0' hqMax1
              hlam0 hlam1' ha0' ha1 π
            have hih := ih topIsOr ws_top htop_len htop_pos (stepSt topIsOr hB st π)
              (stepQ topIsOr hB st q lam alpha qMax π) hq' hstq' isOr C_fix
              ((fixConstLayered_spec S_fix y_fix _).2.1 k hcol_W)
              (by rw [(fixConstLayered_spec S_fix y_fix _).1]; exact le_trans hcol_up hS)
            dsimp only [rem]; linarith
    have hsum_le := Finset.sum_le_sum (s := Finset.univ) (fun π _ => hpt π)
    rw [Finset.sum_add_distrib] at hsum_le
    have hfirst : ∑ π : Fin (leafCount ws_top) → BlockProj B,
        multiProjWeight (blockQ hB q) lam alpha qMax π *
          (finalExpectedMaxBias topIsOr lam alpha qMax ws_top htop_pos
            (stepSt topIsOr hB st π) (stepQ topIsOr hB st q lam alpha qMax π) + rem) =
        finalExpectedMaxBias topIsOr lam alpha qMax (ws_top ++ [B]) hpos st q + rem := by
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_multiProjWeight_eq_one, one_mul,
          finalExpectedMaxBias_append topIsOr lam alpha qMax ws_top htop_ne B hB htop_pos st q]
    have hlen_le : (Fs.length : ℚ) ≤ (S : ℚ) := by exact_mod_cast le_trans hFs_len hS
    have hpow_nn : (0 : ℚ) ≤ (32 * lam * (k : ℚ) / alpha) ^ k := pow_nonneg (div_nonneg (by positivity) ha0') k
    have hfam' := mul_le_mul_of_nonneg_right hlen_le hpow_nn
    have hcast_r : ((r' + 1 + 1 : ℕ) : ℚ) = ((r' + 1 : ℕ) : ℚ) + 1 := by push_cast; ring
    rw [hcast_r]; dsimp only [rem] at hfirst; linarith

/-! ### Section 5: Structural Calibration of `hrst17FanIns` & Main Average-Case Hierarchy Theorem -/

/-- The bottom fan-in of `buildInternalLayers m hm k` is `8 * m`, and removing it yields a
`k`-element list whose suffix rare probabilities all lie in `(targetBias m / 2, targetBias m]`. -/
theorem buildInternalLayers_dropLast_spec (m : ℕ) (hm : 1 ≤ m) :
    ∀ k : ℕ,
      let ws := (buildInternalLayers m hm k).1.1
      let p := (buildInternalLayers m hm k).1.2
      ws.getLast (by
        intro h; have := buildInternalLayers_length m hm k; simp only [ws] at h; rw [h] at this; simp at this) = 8 * m ∧
      partialRareProb (decide (k % 2 = 1)) ws.dropLast (fun _ => none) (fun _ => targetBias m) = p ∧
      SuffixBiasLe m (decide (k % 2 = 1)) ws.dropLast
  | 0 => ⟨by simp [buildInternalLayers], rfl, by simp [buildInternalLayers, SuffixBiasLe]⟩
  | k + 1 => by
    have ⟨hlast, hprob, hsuff⟩ := buildInternalLayers_dropLast_spec m hm k
    have hinv := buildInternalLayers_inv m hm k
    let prev := (buildInternalLayers m hm k).1
    have hprev_ne : prev.1 ≠ [] := by
      intro h; have := buildInternalLayers_length m hm k; rw [h] at this; simp at this
    let w := calibratedFanIn prev.2 (targetBias m) hinv.1
      (le_trans hinv.2.1 (le_trans (targetBias_le_inv256 hm) (by norm_num))) (targetBias_pos m)
    have hdl : (w :: prev.1).dropLast = w :: prev.1.dropLast := List.dropLast_cons_of_ne_nil hprev_ne
    have hpol : (!(decide ((k + 1) % 2 = 1))) = decide (k % 2 = 1) := by
      by_cases h : k % 2 = 1
      · have h1 : (k + 1) % 2 ≠ 1 := by omega
        simp [h, h1]
      · have h1 : (k + 1) % 2 = 1 := by omega
        simp [h, h1]
    change (w :: prev.1).getLast _ = 8 * m ∧
      partialRareProb (decide ((k + 1) % 2 = 1)) (w :: prev.1).dropLast
        (fun _ => none) (fun _ => targetBias m) = (1 - prev.2) ^ w ∧
      SuffixBiasLe m (decide ((k + 1) % 2 = 1)) (w :: prev.1).dropLast
    refine ⟨by rw [List.getLast_cons hprev_ne]; exact hlast, ?_, ?_⟩
    · rw [hdl]; unfold partialRareProb; rw [hpol]
      have hprob' : partialRareProb (decide (k % 2 = 1)) prev.1.dropLast
          (fun _ => none) (fun _ => targetBias m) = prev.2 := hprob
      simp_rw [hprob']; simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    · rw [hdl]; unfold SuffixBiasLe; rw [hpol, hprob]; exact ⟨hinv.2.1, hsuff⟩

/-- **HRST17 Unconditional Average-Case Depth Hierarchy Theorem (`AC⁰_{d-1} < AC⁰_d`):**
For EVERY depth `d ≥ 2`, EVERY scale parameter `h ≥ 6` (`m = 2 * h`), and EVERY alternating
depth-`(d - 1)` unbounded fan-in circuit `C : LayeredAC0 (hrst17VarCount d m hd hm) (d - 1)`
with root polarity `isOrC` and at most `2 ^ (2 ^ (m - 1))` gates:
`uniformAgree (C.eval isOrC) (hrst17Sipser d m hd hm) ≤ 1 / 2 + (20 * m + d) * (1 / 2) ^ h`. -/
theorem hrst17_depth_d_vs_d_minus_1_avg_sep (d h : ℕ) (hd : 2 ≤ d) (hh : 6 ≤ h)
    (isOrC : Bool)
    (C : LayeredAC0 (hrst17VarCount d (2 * h) hd (by omega)) (d - 1))
    (hS : C.gateCount ≤ 2 ^ (2 ^ (2 * h - 1))) :
    uniformAgree (C.eval isOrC) (hrst17Sipser d (2 * h) hd (by omega)) ≤
      1 / 2 + (20 * ((2 * h : ℕ) : ℚ) + (d : ℚ)) * (1 / 2 : ℚ) ^ h := by
  set m := 2 * h
  have hm : 12 ≤ m := by omega
  have hm1 : 1 ≤ m := by omega
  by_cases hd2 : d = 2
  · subst hd2
    have ⟨hExtNone, hExtSome⟩ := extractDepth0Lits_spec isOrC C
    have hbal := hrst17Sipser_balanced 2 m (by omega) hm1
    have htb_le : targetBias m ≤ (1 / 2 : ℚ) ^ h :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    cases hext : extractDepth0Lits isOrC C with
    | none =>
      have hconst : ∀ x, C.eval isOrC x = isOrC := hExtNone hext
      have hag : uniformAgree (C.eval isOrC) (hrst17Sipser 2 m (by omega) hm1) ≤ 1 / 2 + targetBias m := by
        have habs := abs_le.mp hbal
        cases isOrC with
        | true =>
          have heq : uniformAgree (C.eval true) (hrst17Sipser 2 m (by omega) hm1) =
              uniformProb (hrst17Sipser 2 m (by omega) hm1) := by
            unfold uniformAgree uniformProb prodProb
            apply Finset.sum_congr rfl; intro x _; simp only [hconst x, Bool.true_beq]
            rfl
          rw [heq]; linarith [habs.2]
        | false =>
          have heq : uniformAgree (C.eval false) (hrst17Sipser 2 m (by omega) hm1) =
              1 - uniformProb (hrst17Sipser 2 m (by omega) hm1) := by
            unfold uniformAgree uniformProb
            rw [← prodProb_not]
            unfold prodProb; apply Finset.sum_congr rfl; intro x _; simp only [hconst x, Bool.false_beq]
            rfl
          rw [heq]; linarith [habs.1]
      have hpos : (0 : ℚ) ≤ (1 / 2 : ℚ) ^ h := by positivity
      have hm20 : (1 : ℚ) ≤ 20 * (m : ℚ) + (2 : ℚ) := by
        have hmQ : (12 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
        linarith
      nlinarith
    | some lits =>
      let g : Depth1Gate (hrst17VarCount 2 m (by omega) hm1) := ⟨isOrC, lits⟩
      have hgev : g.eval = C.eval isOrC := by funext x; rw [hExtSome lits hext x]; rfl
      rw [← hgev]
      have htr := tribes_vs_depth1_avg_sep m hm1 g
      have hpow4 : (1 / 2 : ℚ) ^ (4 * m) ≤ (1 / 2 : ℚ) ^ h :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have hpos : (0 : ℚ) ≤ (1 / 2 : ℚ) ^ h := by positivity
      have hcoef : (8 * (m : ℚ) + 2) ≤ 20 * (m : ℚ) + 2 := by
        have : (0 : ℚ) ≤ (m : ℚ) := Nat.cast_nonneg m; linarith
      nlinarith [pow_nonneg (show (0 : ℚ) ≤ 1 / 2 by norm_num) (4 * m)]
  · have hd3 : 3 ≤ d := by omega
    set r := d - 3
    have hd_eq : d - 1 = r + 2 := by omega
    set k := 2 ^ m
    set S := 2 ^ (2 ^ (m - 1))
    set lam : ℚ := (1 / 2 : ℚ) ^ (4 * m)
    set alpha : ℚ := (1 / 2 : ℚ) ^ m
    set qMax : ℚ := (1 / 2 : ℚ) ^ (2 * m)
    have hk1 : 1 ≤ k := Nat.one_le_two_pow
    have hlam0 : 0 < lam := by positivity
    have hlam1 : lam ≤ 1 / 2 :=
      le_trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 1 ≤ 4 * m)) (by norm_num)
    have hlam1' : lam ≤ 1 := by linarith
    have ha0 : 0 < alpha := by positivity
    have ha1 : alpha ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hqMax0 : 0 < qMax := by positivity
    have hqMax1 : qMax ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hkq_eq : (k : ℚ) * qMax = (1 / 2 : ℚ) ^ m := by
      dsimp only [k, qMax]
      have h2m : (1 / 2 : ℚ) ^ (2 * m) = (1 / 2 : ℚ) ^ m * (1 / 2 : ℚ) ^ m := by
        rw [← pow_add]; congr 1; omega
      have hmul : (2 : ℚ) ^ m * (1 / 2 : ℚ) ^ m = 1 := by rw [← mul_pow]; norm_num
      push_cast; rw [h2m, ← mul_assoc, hmul, one_mul]
    have hkq_le : (k : ℚ) * qMax ≤ 1 / 2 := by
      rw [hkq_eq]
      exact le_trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 1 ≤ m)) (by norm_num)
    have hlq_le : lam * qMax ≤ 1 / 2 := by
      dsimp only [lam, qMax]; rw [← pow_add]
      exact le_trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 1 ≤ 4 * m + 2 * m)) (by norm_num)
    let C_trim := trimLayeredAC0 k isOrC C
    have ⟨htrim_up, htrim_W, htrim_err⟩ := trimLayeredAC0_spec hk1 isOrC C
    have htrim_S : C_trim.upperGates ≤ S := by
      rw [htrim_up]; exact le_trans C.upperGates_le_gateCount hS
    let ws := hrst17FanIns d m hd hm1
    have hws_len : ws.length = d := hrst17FanIns_length d m hd hm1
    have hws_ne : ws ≠ [] := fun h => by simp [h] at hws_len; omega
    let ws_top := ws.dropLast
    have hinner_spec := buildInternalLayers_dropLast_spec m hm1 (d - 2)
    have hws_last : ws.getLast hws_ne = 8 * m := by
      unfold ws hrst17FanIns
      have hne_in : (buildInternalLayers m hm1 (d - 2)).1.1 ≠ [] := by
        intro h; have := buildInternalLayers_length m hm1 (d - 2); simp [h] at this
      rw [List.getLast_cons hne_in]; exact hinner_spec.1
    have hws_eq : ws_top ++ [8 * m] = ws := by rw [← hws_last]; exact List.dropLast_append_getLast hws_ne
    have htop_len : ws_top.length = r + 2 := by
      have := congrArg List.length hws_eq; simp [hws_len] at this; omega
    have htop_ne : ws_top ≠ [] := fun h => by simp [h] at htop_len
    have hB : 0 < 8 * m := by omega
    have hws_bds := hrst17FanIns_bounds d m hd hm1
    have htop_pos : ∀ w ∈ ws_top, 0 < w := fun w hw => by
      have := (hws_bds w (List.dropLast_subset _ hw)).1; omega
    have htop_max : ∀ w ∈ ws_top, w ≤ 16 * m * 2 ^ (8 * m) := fun w hw =>
      (hws_bds w (List.dropLast_subset _ hw)).2
    have hpol_top : (!hrst17TopIsOr d) = decide ((d - 2) % 2 = 1) := by
      unfold hrst17TopIsOr
      by_cases h : d % 2 = 0
      · have h1 : (d - 2) % 2 ≠ 1 := by omega
        simp [h, h1]
      · have h1 : (d - 2) % 2 = 1 := by omega
        simp [h, h1]
    have hws_top_cons : ws_top =
        calibratedFanIn (buildInternalLayers m hm1 (d - 2)).1.2 (1 / 2)
          (buildInternalLayers_inv m hm1 (d - 2)).1
          (le_trans (buildInternalLayers_inv m hm1 (d - 2)).2.1
            (le_trans (targetBias_le_inv256 hm1) (by norm_num))) (by norm_num) ::
        (buildInternalLayers m hm1 (d - 2)).1.1.dropLast := by
      unfold ws_top ws hrst17FanIns
      have hne_in : (buildInternalLayers m hm1 (d - 2)).1.1 ≠ [] := by
        intro h; have := buildInternalLayers_length m hm1 (d - 2); rw [h] at this; simp at this
      exact List.dropLast_cons_of_ne_nil hne_in
    have hsuff_top : SuffixBiasLe m (hrst17TopIsOr d) ws_top := by
      rw [hws_top_cons]; unfold SuffixBiasLe; rw [hpol_top, hinner_spec.2.1]
      exact ⟨(buildInternalLayers_inv m hm1 (d - 2)).2.1, hinner_spec.2.2⟩
    have hμ_bal : |partialRareProb (hrst17TopIsOr d) ws_top (fun _ => none) (fun _ => targetBias m) -
        1 / 2| ≤ targetBias m := by
      rw [hws_top_cons]; unfold partialRareProb
      have hprod : (∏ b : Fin (calibratedFanIn (buildInternalLayers m hm1 (d - 2)).1.2 (1 / 2)
          (buildInternalLayers_inv m hm1 (d - 2)).1
          (le_trans (buildInternalLayers_inv m hm1 (d - 2)).2.1
            (le_trans (targetBias_le_inv256 hm1) (by norm_num))) (by norm_num)),
          (1 - partialRareProb (!hrst17TopIsOr d) (buildInternalLayers m hm1 (d - 2)).1.1.dropLast
            (fun _ => none) (fun _ => targetBias m))) =
          (1 - (buildInternalLayers m hm1 (d - 2)).1.2) ^
            calibratedFanIn (buildInternalLayers m hm1 (d - 2)).1.2 (1 / 2)
              (buildInternalLayers_inv m hm1 (d - 2)).1
              (le_trans (buildInternalLayers_inv m hm1 (d - 2)).2.1
                (le_trans (targetBias_le_inv256 hm1) (by norm_num))) (by norm_num) := by
        rw [hpol_top, hinner_spec.2.1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      change |(∏ b : Fin _, (1 - partialRareProb (!hrst17TopIsOr d)
          (buildInternalLayers m hm1 (d - 2)).1.1.dropLast (fun _ => none) (fun _ => targetBias m))) -
          1 / 2| ≤ targetBias m
      rw [hprod]
      set p := (buildInternalLayers m hm1 (d - 2)).1.2
      have hinv := buildInternalLayers_inv m hm1 (d - 2)
      have hp_lt1 : p < 1 := lt_of_le_of_lt hinv.2.1 (lt_of_le_of_lt (targetBias_le_inv256 hm1) (by norm_num))
      have hle := calibratedFanIn_le p (1 / 2) hinv.1 (le_of_lt hp_lt1) (by norm_num)
      have hgt := calibratedFanIn_gt_mul p (1 / 2) hinv.1 hp_lt1 (by norm_num) (by norm_num)
      have hp_le : p ≤ targetBias m := hinv.2.1
      have hp_pos : 0 < p := hinv.1
      rw [abs_le]; constructor <;> linarith
    have hLevel1 : uniformAgree (C_trim.eval isOrC) (hrst17Sipser d m hd hm1) ≤
        finalExpectedMaxBias (hrst17TopIsOr d) lam alpha qMax ws_top htop_pos
          (fun _ => none) (fun _ => targetBias m) +
        (k : ℚ) * qMax + ((r + 1 : ℕ) : ℚ) * (S : ℚ) * (32 * lam * (k : ℚ) / alpha) ^ k := by
      have hN_eq : hrst17VarCount d m hd hm1 = leafCount (ws_top ++ [8 * m]) := by
        unfold hrst17VarCount; exact congrArg leafCount hws_eq.symm
      let eN : Fin (hrst17VarCount d m hd hm1) ≃ Fin (leafCount (ws_top ++ [8 * m])) :=
        Equiv.cast (congrArg Fin hN_eq)
      let e1 : Fin (hrst17VarCount d m hd hm1) ≃ Fin (leafCount ws_top) × Fin (8 * m) :=
        eN.trans (appendBlockEquiv ws_top (8 * m) hB)
      have hbot1 : layerIsOr (hrst17TopIsOr d) ws_top.length = false := by
        unfold layerIsOr hrst17TopIsOr; rw [htop_len]
        by_cases h : d % 2 = 0
        · have h1 : (r + 2) % 2 ≠ 0 := by omega
          simp only [h, h1, ↓reduceIte, decide_true, Bool.not_true]
        · have h1 : (r + 2) % 2 = 0 := by omega
          simp only [h, h1, ↓reduceIte, decide_false]
      have hfresh1 : ∀ b : Fin (leafCount ws_top),
          hybridFreshZeroProb (blockQ hB (fun _ : Fin (leafCount (ws_top ++ [8 * m])) => (1 / 2 : ℚ)) b)
            1 0 1 = targetBias m := fun b => by
        have hp0 : blockZeroProb (blockQ hB (fun _ => (1 / 2 : ℚ)) b) = targetBias m := by
          unfold blockZeroProb blockQ targetBias
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          congr 1; norm_num
        have hnorm : isNormalBlock (blockQ hB (fun _ => (1 / 2 : ℚ)) b) 1 1 := by
          unfold isNormalBlock; rw [hp0]; have h256 := targetBias_le_inv256 hm1
          exact ⟨by linarith, by linarith⟩
        unfold hybridFreshZeroProb; simp only [hnorm, ↓reduceIte, hp0]; ring
      let f1 : (Fin (leafCount (ws_top ++ [8 * m])) → Bool) → Bool := fun x =>
        C_trim.eval isOrC (fun i => x (eN i)) ==
        evalPartialSipser (hrst17TopIsOr d) (ws_top ++ [8 * m]) (fun _ => none) x
      have hunif_eq : uniformAgree (C_trim.eval isOrC) (hrst17Sipser d m hd hm1) =
          prodProb (leafBias (hrst17TopIsOr d) (ws_top ++ [8 * m]) (fun _ => 1 / 2)) f1 := by
        have hlb12 : leafBias (hrst17TopIsOr d) (ws_top ++ [8 * m]) (fun _ => 1 / 2) = fun _ => 1 / 2 := by
          funext i; unfold leafBias; split_ifs <;> norm_num
        rw [hlb12]; unfold uniformAgree uniformProb prodProb
        rw [Fintype.sum_equiv (Equiv.arrowCongr eN (Equiv.refl Bool)) _ _]
        intro x
        have hwt : prodWeight (fun _ => (1 / 2 : ℚ)) x =
            prodWeight (fun _ => (1 / 2 : ℚ)) (Equiv.arrowCongr eN (Equiv.refl Bool) x) := by
          unfold prodWeight; exact Fintype.prod_equiv eN _ _ (fun i => by simp)
        have hf_eq : (C_trim.eval isOrC x == hrst17Sipser d m hd hm1 x) =
            f1 (Equiv.arrowCongr eN (Equiv.refl Bool) x) := by
          dsimp only [f1]; congr 1
          · congr 1; funext i; simp
          · unfold hrst17Sipser evalPartialSipser
            have htrans : ∀ (L₁ L₂ : List ℕ) (hL : L₁ = L₂) (x₁ : Fin (leafCount L₁) → Bool),
                sipserEval (hrst17TopIsOr d) L₁ x₁ =
                sipserEval (hrst17TopIsOr d) L₂
                  (fun i => x₁ (cast (congrArg Fin (congrArg leafCount hL.symm)) i)) := by
              intro L₁ L₂ hL; subst hL; intro _; rfl
            exact htrans ws (ws_top ++ [8 * m]) hws_eq.symm x
        simp only [hf_eq]; rw [hwt]
      rw [hunif_eq, single_round_exact_coupling (hrst17TopIsOr d) ws_top (8 * m) hB
          (fun _ => 1 / 2) 1 0 1 (by norm_num) f1]
      have hpt1 : ∀ π : Fin (leafCount ws_top) → BlockProj (8 * m),
          multiProjWeight (blockQ hB (fun _ => (1 / 2 : ℚ))) 1 0 1 π *
          prodProb (leafBias (hrst17TopIsOr d) ws_top
            (fun b => hybridFreshZeroProb (blockQ hB (fun _ => (1 / 2 : ℚ)) b) 1 0 1))
            (fun y => f1 (fun i =>
              (if !(layerIsOr (hrst17TopIsOr d) ws_top.length) then applyDualMultiProj π y
               else applyMultiProj π y)
              (appendBlockEquiv ws_top (8 * m) hB i).1
              (appendBlockEquiv ws_top (8 * m) hB i).2)) ≤
          multiProjWeight (blockQ hB (fun _ => (1 / 2 : ℚ))) 1 0 1 π *
            (finalExpectedMaxBias (hrst17TopIsOr d) lam alpha qMax ws_top htop_pos
              (fun _ => none) (fun _ => targetBias m) +
            (k : ℚ) * qMax + ((r + 1 : ℕ) : ℚ) * (S : ℚ) * (32 * lam * (k : ℚ) / alpha) ^ k) := by
        intro π
        by_cases hnz : multiProjWeight (blockQ hB (fun _ => (1 / 2 : ℚ))) 1 0 1 π = 0
        · rw [hnz, zero_mul, zero_mul]
        · apply mul_le_mul_of_nonneg_left _ (multiProjWeight_nonneg (qMax := 1)
            (fun _ _ => by unfold blockQ; norm_num) (by norm_num) le_rfl le_rfl (by norm_num) π)
          have hst_none : stepSt (hrst17TopIsOr d) hB (fun _ => none) π = fun _ => none := by
            funext b
            have hwb_ne : hybridBlockProjWeight (blockQ hB (fun _ => (1 / 2 : ℚ)) b) 1 0 1 (π b) ≠ 0 :=
              fun h0 => hnz (Finset.prod_eq_zero (Finset.mem_univ b) h0)
            have hnorm : isNormalBlock (blockQ hB (fun _ => (1 / 2 : ℚ)) b) 1 1 := by
              unfold isNormalBlock blockZeroProb blockQ
              have h256 := targetBias_le_inv256 hm1; unfold targetBias at h256
              simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
                show (1 : ℚ) - 1 / 2 = 1 / 2 by norm_num]
              exact ⟨by linarith, by linarith⟩
            have hal : (π b).alive = true := by
              by_contra hfa; apply hwb_ne; unfold hybridBlockProjWeight
              simp only [hnorm, hfa, ↓reduceIte]; norm_num
            have hvne : (π b).vec ≠ allFalseVec (8 * m) := fun hv0 => by
              apply hwb_ne; unfold hybridBlockProjWeight
              simp only [hnorm, hal, hv0, ↓reduceIte]
            unfold stepSt blockHasKiller; simp [hal, hvne]
          have hfn_eq : (fun y : Fin (leafCount ws_top) → Bool =>
              f1 (fun i =>
                (if !(layerIsOr (hrst17TopIsOr d) ws_top.length) then applyDualMultiProj π y
                 else applyMultiProj π y)
                (appendBlockEquiv ws_top (8 * m) hB i).1
                (appendBlockEquiv ws_top (8 * m) hB i).2)) =
              (fun y => (substDualProj e1 π C_trim).eval isOrC y ==
                evalPartialSipser (hrst17TopIsOr d) ws_top (fun _ => none) y) := by
            funext y; dsimp only [f1]; congr 1
            · rw [(substDualProj_spec e1 π C_trim).1 isOrC y]
              simp only [hbot1, Bool.not_false, ↓reduceIte]; rfl
            · rw [evalPartialSipser_step (hrst17TopIsOr d) ws_top (8 * m) hB htop_pos
                (fun _ => none) (fun _ => 1 / 2) 1 0 1 (fun _ h => absurd rfl h) π hnz y,
                hst_none]
          rw [hfn_eq, show (fun b => hybridFreshZeroProb
              (blockQ hB (fun _ : Fin (leafCount (ws_top ++ [8 * m])) => (1 / 2 : ℚ)) b) 1 0 1) =
              fun _ => targetBias m from funext hfresh1]
          let C_sub : LayeredAC0 (leafCount ws_top) (r + 2) :=
            castLayered hd_eq (substDualProj e1 π C_trim)
          have ⟨hC_ev, hC_up, hC_W⟩ := castLayered_spec hd_eq (substDualProj e1 π C_trim)
          simp_rw [← hC_ev isOrC]
          have htb_le_qMax : targetBias m ≤ qMax := by
            dsimp only [qMax]; unfold targetBias
            exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          exact hrst17_iterative_collapse lam alpha qMax k S hqMax0 hqMax1 hkq_le hlam0 hlam1
            ha0 ha1 r (hrst17TopIsOr d) ws_top htop_len htop_pos (fun _ => none)
            (fun _ => targetBias m) (fun _ => ⟨le_of_lt (targetBias_pos m), htb_le_qMax⟩)
            (fun _ h => absurd rfl h) isOrC C_sub
            (hC_W k ((substDualProj_spec e1 π C_trim).2.2 k htrim_W))
            (by rw [hC_up, (substDualProj_spec e1 π C_trim).2.1]; exact htrim_S)
      calc ∑ π : Fin (leafCount ws_top) → BlockProj (8 * m),
            multiProjWeight (blockQ hB (fun _ => (1 / 2 : ℚ))) 1 0 1 π * _
          ≤ ∑ π : Fin (leafCount ws_top) → BlockProj (8 * m),
            multiProjWeight (blockQ hB (fun _ => (1 / 2 : ℚ))) 1 0 1 π *
              (finalExpectedMaxBias (hrst17TopIsOr d) lam alpha qMax ws_top htop_pos
                (fun _ => none) (fun _ => targetBias m) +
              (k : ℚ) * qMax + ((r + 1 : ℕ) : ℚ) * (S : ℚ) * (32 * lam * (k : ℚ) / alpha) ^ k) :=
            Finset.sum_le_sum (fun π _ => hpt1 π)
        _ = finalExpectedMaxBias (hrst17TopIsOr d) lam alpha qMax ws_top htop_pos
              (fun _ => none) (fun _ => targetBias m) +
            (k : ℚ) * qMax + ((r + 1 : ℕ) : ℚ) * (S : ℚ) * (32 * lam * (k : ℚ) / alpha) ^ k := by
            rw [← Finset.sum_mul, sum_multiProjWeight_eq_one, one_mul]
    have htri := uniformAgree_le_of_approx (h := hrst17Sipser d m hd hm1) htrim_err
    set μ := partialRareProb (hrst17TopIsOr d) ws_top (fun _ => none) (fun _ => targetBias m)
    set δ : ℚ := 16 * (1 / 2 : ℚ) ^ h
    have hδ0 : 0 < δ := by positivity
    have htb_le_qMax : targetBias m ≤ qMax := by
      dsimp only [qMax]; unfold targetBias
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hmax_le := finalExpectedMaxBias_le_secondMoment (hrst17TopIsOr d) lam alpha qMax
      hqMax0 hqMax1 hlam0 hlam1' (le_of_lt ha0) ha1 hlq_le μ δ hδ0 ws_top htop_pos
      (fun _ => none) (fun _ => targetBias m)
      (fun _ => ⟨le_of_lt (targetBias_pos m), htb_le_qMax⟩) (fun _ h => absurd rfl h)
    have hsm_le := hrst17_secondMoment_contraction hm lam alpha qMax rfl rfl rfl
      ws_top (hrst17TopIsOr d) htop_ne htop_pos htop_max hsuff_top
    have hμ_bds := partialRareProb_nonneg (hrst17TopIsOr d) ws_top (fun _ => none)
      (fun _ => targetBias m) (fun _ => ⟨le_of_lt (targetBias_pos m),
        le_trans (targetBias_le_inv256 hm1) (by norm_num)⟩)
    have hμ_sq_le1 : μ ^ 2 ≤ 1 := by nlinarith [hμ_bds.1, hμ_bds.2]
    have hvar_div : (finalSecondMoment (hrst17TopIsOr d) lam alpha qMax ws_top htop_pos
        (fun _ => none) (fun _ => targetBias m) - μ ^ 2) / (2 * δ) ≤
        8 * (m : ℚ) * (1 / 2 : ℚ) ^ h := by
      have hdiff : finalSecondMoment (hrst17TopIsOr d) lam alpha qMax ws_top htop_pos
          (fun _ => none) (fun _ => targetBias m) - μ ^ 2 ≤ 256 * (m : ℚ) * (1 / 2 : ℚ) ^ m := by
        have hpos : (0 : ℚ) ≤ 256 * (m : ℚ) * (1 / 2 : ℚ) ^ m := by positivity
        nlinarith
      have hdiv := div_le_div_of_nonneg_right hdiff (show (0 : ℚ) ≤ 2 * δ by linarith)
      have heq : 256 * (m : ℚ) * (1 / 2 : ℚ) ^ m / (2 * δ) = 8 * (m : ℚ) * (1 / 2 : ℚ) ^ h := by
        dsimp only [δ]
        have hm2h : (1 / 2 : ℚ) ^ m = (1 / 2 : ℚ) ^ h * (1 / 2 : ℚ) ^ h := by
          rw [← pow_add]; congr 1; omega
        have hne : (1 / 2 : ℚ) ^ h ≠ 0 := by positivity
        rw [hm2h]; field_simp [hne]; ring
      linarith
    have hmax_num : finalExpectedMaxBias (hrst17TopIsOr d) lam alpha qMax ws_top htop_pos
        (fun _ => none) (fun _ => targetBias m) ≤
        1 / 2 + targetBias m + (8 + 8 * (m : ℚ)) * (1 / 2 : ℚ) ^ h := by
      have halg : (1 / 2 + |μ - 1 / 2| + δ / 2 + μ ^ 2 / (2 * δ)) - (μ / δ) * μ +
          finalSecondMoment (hrst17TopIsOr d) lam alpha qMax ws_top htop_pos
            (fun _ => none) (fun _ => targetBias m) / (2 * δ) =
          1 / 2 + |μ - 1 / 2| + δ / 2 +
          (finalSecondMoment (hrst17TopIsOr d) lam alpha qMax ws_top htop_pos
            (fun _ => none) (fun _ => targetBias m) - μ ^ 2) / (2 * δ) := by
        have hne : δ ≠ 0 := ne_of_gt hδ0; field_simp [hne]; ring
      rw [halg] at hmax_le
      have hδhalf : δ / 2 = 8 * (1 / 2 : ℚ) ^ h := by dsimp only [δ]; ring
      linarith [hμ_bal, hvar_div]
    have hSk_le : (S : ℚ) * (1 / 2 : ℚ) ^ k ≤ (1 / 2 : ℚ) ^ h := by
      have hk2 : k = 2 ^ (m - 1) + 2 ^ (m - 1) := by
        dsimp only [k]; rw [← two_mul, ← pow_succ']; congr 1; omega
      have heq : (S : ℚ) * (1 / 2 : ℚ) ^ k = (1 / 2 : ℚ) ^ (2 ^ (m - 1)) := by
        dsimp only [S]; rw [hk2, pow_add]; push_cast
        have hmul : (2 : ℚ) ^ (2 ^ (m - 1)) * (1 / 2 : ℚ) ^ (2 ^ (m - 1)) = 1 := by
          rw [← mul_pow]; norm_num
        rw [← mul_assoc, hmul, one_mul]
      rw [heq]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num)
        (le_trans (le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by norm_num) (by omega)))
    have hsw_base : 32 * lam * (k : ℚ) / alpha ≤ 1 / 2 := by
      dsimp only [lam, k, alpha]
      have h1 : (2 : ℚ) ^ m * (1 / 2 : ℚ) ^ (4 * m) / (1 / 2 : ℚ) ^ m = (1 / 2 : ℚ) ^ (2 * m) := by
        have h4 : (1 / 2 : ℚ) ^ (4 * m) =
            (1 / 2 : ℚ) ^ m * (1 / 2 : ℚ) ^ m * (1 / 2 : ℚ) ^ (2 * m) := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        have hmul : (2 : ℚ) ^ m * (1 / 2 : ℚ) ^ m = 1 := by rw [← mul_pow]; norm_num
        have hne : (1 / 2 : ℚ) ^ m ≠ 0 := by positivity
        rw [h4, mul_div_assoc]; field_simp [hne]; exact hmul
      have heq : 32 * (1 / 2 : ℚ) ^ (4 * m) * ((2 ^ m : ℕ) : ℚ) / (1 / 2 : ℚ) ^ m =
          32 * (1 / 2 : ℚ) ^ (2 * m) := by push_cast; rw [← h1]; ring
      rw [heq]
      have hle24 : (1 / 2 : ℚ) ^ (2 * m) ≤ (1 / 2 : ℚ) ^ 6 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      linarith [show (32 : ℚ) * (1 / 2 : ℚ) ^ 6 = 1 / 2 by norm_num]
    have hsw_err : ((r + 1 : ℕ) : ℚ) * (S : ℚ) * (32 * lam * (k : ℚ) / alpha) ^ k ≤
        (d : ℚ) * (1 / 2 : ℚ) ^ h := by
      have hpow : (32 * lam * (k : ℚ) / alpha) ^ k ≤ (1 / 2 : ℚ) ^ k :=
        pow_le_pow_left₀ (div_nonneg (by positivity) (le_of_lt ha0)) hsw_base k
      have hSsw : (S : ℚ) * (32 * lam * (k : ℚ) / alpha) ^ k ≤ (1 / 2 : ℚ) ^ h :=
        le_trans (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg S)) hSk_le
      have hr_le : ((r + 1 : ℕ) : ℚ) ≤ (d : ℚ) := by exact_mod_cast (show r + 1 ≤ d by omega)
      calc ((r + 1 : ℕ) : ℚ) * (S : ℚ) * (32 * lam * (k : ℚ) / alpha) ^ k
          = ((r + 1 : ℕ) : ℚ) * ((S : ℚ) * (32 * lam * (k : ℚ) / alpha) ^ k) := by ring
        _ ≤ ((r + 1 : ℕ) : ℚ) * (1 / 2 : ℚ) ^ h := mul_le_mul_of_nonneg_left hSsw (Nat.cast_nonneg _)
        _ ≤ (d : ℚ) * (1 / 2 : ℚ) ^ h := mul_le_mul_of_nonneg_right hr_le (by positivity)
    have htrim_bound : (C.gateCount : ℚ) * (1 / 2 : ℚ) ^ k ≤ (1 / 2 : ℚ) ^ h :=
      le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hS : (C.gateCount : ℚ) ≤ (S : ℚ))
        (by positivity)) hSk_le
    have htb_le_h : targetBias m ≤ (1 / 2 : ℚ) ^ h := by
      unfold targetBias; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hkq_le_h : (k : ℚ) * qMax ≤ (1 / 2 : ℚ) ^ h := by
      rw [hkq_eq]; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hm_ge : (12 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
    have hcombine : (11 + 8 * (m : ℚ) + (d : ℚ)) * (1 / 2 : ℚ) ^ h ≤
        (20 * (m : ℚ) + (d : ℚ)) * (1 / 2 : ℚ) ^ h :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith

/-- **Worst-Case Depth Hierarchy Corollary (`AC⁰_{d-1} ⊊ AC⁰_d` for all `d ≥ 2`):**
For every depth `d ≥ 2`, there exists an explicit scale `m = 2 * h` (`h = max 6 (d + 10)`) such
that `hrst17Sipser d m` is computed by a read-once depth-`d` `AC⁰` formula of `≤ N` gates, yet NO
depth-`(d - 1)` `LayeredAC0` circuit of size `≤ 2 ^ (2 ^ (m - 1))` computes `hrst17Sipser d m` on
all inputs. -/
theorem hrst17_worst_case_depth_hierarchy (d : ℕ) (hd : 2 ≤ d) :
    let h := max 6 (d + 10)
    let m := 2 * h
    ∀ (isOrC : Bool) (C : LayeredAC0 (hrst17VarCount d m hd (by omega)) (d - 1)),
      C.gateCount ≤ 2 ^ (2 ^ (m - 1)) →
      ∃ x : Fin (hrst17VarCount d m hd (by omega)) → Bool,
        C.eval isOrC x ≠ hrst17Sipser d m hd (by omega) x := by
  intro h m isOrC C hS
  have havg := hrst17_depth_d_vs_d_minus_1_avg_sep d h hd (le_max_left 6 (d + 10)) isOrC C hS
  have hlt_half : (20 * (m : ℚ) + (d : ℚ)) * (1 / 2 : ℚ) ^ h < 1 / 2 := by
    have hnat : 2 * (20 * m + d) < 2 ^ h := by
      have hge10 : 10 ≤ h := le_trans (by omega : 10 ≤ d + 10) (le_max_right 6 (d + 10))
      have hexp : ∀ t : ℕ, 82 * (t + 10) < 2 ^ (t + 10) := fun t => by
        induction t with | zero => norm_num | succ t ih => rw [show t + 1 + 10 = (t + 10) + 1 by omega, pow_succ]; omega
      have h1 := hexp (h - 10); rw [Nat.sub_add_cancel hge10] at h1; omega
    have hnatQ : 2 * (20 * (m : ℚ) + (d : ℚ)) < (2 : ℚ) ^ h := by exact_mod_cast hnat
    have hmul : (2 : ℚ) ^ h * (1 / 2 : ℚ) ^ h = 1 := by rw [← mul_pow]; norm_num
    have := mul_lt_mul_of_pos_right hnatQ (by positivity : (0 : ℚ) < (1 / 2 : ℚ) ^ h); linarith
  by_contra hall; push Not at hall
  have hag1 : uniformAgree (C.eval isOrC) (hrst17Sipser d m hd (by omega)) = 1 := by
    unfold uniformAgree uniformProb prodProb
    simp_rw [show ∀ x, (if (C.eval isOrC x == hrst17Sipser d m hd (by omega) x) = true then
      prodWeight (fun _ => (1 / 2 : ℚ)) x else 0) = prodWeight (fun _ => (1 / 2 : ℚ)) x from
      fun x => by rw [hall x]; simp]
    exact sum_prodWeight_eq_one _
  linarith

end PNP.HRST17

