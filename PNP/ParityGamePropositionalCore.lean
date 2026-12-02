/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ParityGameUPCoUPAndWitnessing
import PNP.PigeonholeTreeResolution

/-!
# Propositional Parity-Game Principles `PG(n, k)`: Encoding, Substitution, & Unsatisfiability

This module encodes, as explicit CNF formulas, the propositional parity-game principles studied by
Arnold Beckmann, Pavel Pudlák, and Neil Thapen (*Parity games and propositional proofs*, ACM Trans.
Comput. Logic 15(2), Article 17, 2014): "on the same finite parity game and the same start vertex,
both players have certified positional winning strategies". The encoding is connected directly to
the finite parity games of `PNP.ParityGameUPCoUPAndWitnessing`.

1. **Section 1 — Variable layout and literal helpers:** a single mixed-radix layout
   `pgVar k p v u` over `11 * (P + 1) * V * V` variables with decoding functions, covering
   strategy-choice, reachability (winning region), order-witness, and game-structure variables.
2. **Section 2 — Variable substitutions:** a general substitution calculus `CNF.subst` (variables
   mapped to constants or literals) with the exact semantic law `cnfSubst_eval`.
3. **Section 3 — The CNF families:**
   - `pgWinCNF V P pl v₀`: the game is given by variables (`n = V` vertices, `k = P + 1`
     priorities), and player `pl` has a positional strategy whose winning region contains `v₀`,
     certified by a strict/weak order witness for every priority of the losing parity.
   - `pgCNF V P v₀` (`PG(n, k)`): both players simultaneously satisfy `pgWinCNF`.
   - `pgDisjointCNF G v₀` and `pgWinCNFOf G pl v₀`: the same formulas with the game structure of
     a fixed `G : ParityGame V P` substituted by constants (`gameSubst G`).
   - `pgDeterminacyCNF G v₀`: the claim that the player who loses `v₀` (as computed by Zielonka's
     solver `zielonkaSolve`) nevertheless wins from `v₀`.
4. **Section 4 — Soundness of order witnesses:** a satisfying assignment of `pgWinCNF` yields a
   genuine positional winning strategy in the sense of `IsEvenWinningStratFrom` /
   `IsOddWinningStratFrom`, via a cycle argument on the order witness.
5. **Section 5 — Unsatisfiability and size:** `pgCNF_unsat`, `pgDisjointCNF_unsat`,
   `pgDeterminacyCNF_unsat`, explicit polynomial bounds on variables and clauses, and the
   clause-family decompositions `mem_pgGameClauses_cases` and `mem_pgPlayerClauses_cases`.
6. **Section 6 — Completeness of order witnesses:** from any positional winning strategy, a
   canonical witness (reachability inside each priority band) satisfies `pgWinCNFOf`, so the
   encoding is faithful: `pgWinCNFOf_sat_iff` (satisfiable iff the player wins).

## Encoding details

For player `pl` (`false` = Even, `true` = Odd), the losing parity is `pgBad pl` (`1` for Even,
`0` for Odd). The witness consists of a choice relation `ch(v, u)`, a region `reach(v)` containing
`v₀` and closed under the player's chosen edges and all opponent edges, and for every priority `p`
of the losing parity, relations `ge_p(v, u)` and `gt_p(v, u)` such that every region edge between
vertices of priority `≤ p` is weakly decreasing (`ge_p`), strictly decreasing (`gt_p`) when it
leaves a priority-`p` vertex, `ge_p` is transitive, `gt_p ∘ ge_p ⊆ gt_p`, and `gt_p` is
irreflexive. A cycle of the losing parity with maximal priority `p` then forces `gt_p(x, x)`.
-/

set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace PNP.ParityGamePropositionalCore

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.ParityGameUPCoUPAndWitnessing

/-! ## Section 1: Variable Layout and Literal Helpers -/

/-- Mixed-radix bound: `a < A` and `b < B` give `a * B + b < A * B`. -/
theorem pg_mr_lt {a b A B : Nat} (ha : a < A) (hb : b < B) : a * B + b < A * B :=
  calc a * B + b < a * B + B := Nat.add_lt_add_left hb _
    _ = (a + 1) * B := (Nat.succ_mul a B).symm
    _ ≤ A * B := Nat.mul_le_mul_right B ha

/-- Mixed-radix remainder: `(a * B + b) % B = b` for `b < B`. -/
theorem pg_mr_mod {a b B : Nat} (hb : b < B) : (a * B + b) % B = b := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]

/-- Mixed-radix quotient: `(a * B + b) / B = a` for `b < B`. -/
theorem pg_mr_div {a b B : Nat} (hb : b < B) : (a * B + b) / B = a := by
  have hB : 0 < B := Nat.lt_of_le_of_lt (Nat.zero_le b) hb
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt hb, Nat.zero_add]

/-- Number of propositional variables of the parity-game encoding over `V` vertices and
priorities `0, ..., P`: eleven blocks of `(P + 1) * V * V` variables. -/
def pgNumVars (V P : Nat) : Nat := ((11 * (P + 1)) * V) * V

/-- Index bound for the mixed-radix variable layout. -/
theorem pgIdx_lt {V P k p v u : Nat} (hk : k < 11) (hp : p < P + 1) (hv : v < V) (hu : u < V) :
    ((k * (P + 1) + p) * V + v) * V + u < pgNumVars V P :=
  pg_mr_lt (pg_mr_lt (pg_mr_lt hk hp) hv) hu

/-- Variable of kind `k < 11` with priority slot `p` and vertex slots `v`, `u`. -/
def pgVar {V P : Nat} (k : Nat) (hk : k < 11) (p : Fin (P + 1)) (v u : Fin V) :
    Fin (pgNumVars V P) :=
  ⟨((k * (P + 1) + p.val) * V + v.val) * V + u.val, pgIdx_lt hk p.isLt v.isLt u.isLt⟩

/-- Kind offset of player `pl`'s witness block (`0` for Even, `4` for Odd). -/
def plOff (pl : Bool) : Nat := if pl then 4 else 0

/-- Witness kinds `plOff pl + j` (`j < 4`) are valid kinds. -/
theorem plOff_add_lt (pl : Bool) {j : Nat} (hj : j < 4) : plOff pl + j < 11 := by
  cases pl <;> simp only [plOff, Bool.false_eq_true, ↓reduceIte] <;> omega

/-- The zero priority slot. -/
def pgP0 (P : Nat) : Fin (P + 1) := ⟨0, Nat.succ_pos P⟩

/-- Strategy-choice variable `ch_pl(v, u)` ("player `pl` may move from `v` to `u`"). -/
def pgChVar {V P : Nat} (pl : Bool) (v u : Fin V) : Fin (pgNumVars V P) :=
  pgVar (plOff pl + 0) (plOff_add_lt pl (by decide)) (pgP0 P) v u

/-- Region variable `reach_pl(v)` ("`v` lies in player `pl`'s certified winning region"). -/
def pgReachVar {V P : Nat} (pl : Bool) (v : Fin V) : Fin (pgNumVars V P) :=
  pgVar (plOff pl + 1) (plOff_add_lt pl (by decide)) (pgP0 P) v v

/-- Weak order variable `ge_{pl,p}(v, u)`. -/
def pgGeVar {V P : Nat} (pl : Bool) (p : Fin (P + 1)) (v u : Fin V) : Fin (pgNumVars V P) :=
  pgVar (plOff pl + 2) (plOff_add_lt pl (by decide)) p v u

/-- Strict order variable `gt_{pl,p}(v, u)`. -/
def pgGtVar {V P : Nat} (pl : Bool) (p : Fin (P + 1)) (v u : Fin V) : Fin (pgNumVars V P) :=
  pgVar (plOff pl + 3) (plOff_add_lt pl (by decide)) p v u

/-- Game-structure variable `adj(v, u)` (edge `v → u`). -/
def pgAdjVar {V P : Nat} (v u : Fin V) : Fin (pgNumVars V P) :=
  pgVar 8 (by decide) (pgP0 P) v u

/-- Game-structure variable `own(v)` (`true` iff `v` belongs to Odd). -/
def pgOwnVar {V P : Nat} (v : Fin V) : Fin (pgNumVars V P) :=
  pgVar 9 (by decide) (pgP0 P) v v

/-- Game-structure variable `pr(v, q)` (vertex `v` has priority `q`). -/
def pgPrVar {V P : Nat} (v : Fin V) (q : Fin (P + 1)) : Fin (pgNumVars V P) :=
  pgVar 10 (by decide) q v v

/-- Any variable index forces at least one vertex. -/
theorem pg_pos_of_var {V P : Nat} (x : Fin (pgNumVars V P)) : 0 < V := by
  rcases Nat.eq_zero_or_pos V with h | h
  · exfalso
    have hx := x.isLt
    simp only [pgNumVars, h, Nat.mul_zero] at hx
    exact Nat.not_lt_zero _ hx
  · exact h

/-- Decoded kind of a variable. -/
def pgKindOf {V P : Nat} (x : Fin (pgNumVars V P)) : Nat := x.val / V / V / (P + 1)

/-- Decoded priority slot of a variable. -/
def pgPOf {V P : Nat} (x : Fin (pgNumVars V P)) : Fin (P + 1) :=
  ⟨x.val / V / V % (P + 1), Nat.mod_lt _ (Nat.succ_pos P)⟩

/-- Decoded first vertex slot of a variable. -/
def pgVOf {V P : Nat} (x : Fin (pgNumVars V P)) : Fin V :=
  ⟨x.val / V % V, Nat.mod_lt _ (pg_pos_of_var x)⟩

/-- Decoded second vertex slot of a variable. -/
def pgUOf {V P : Nat} (x : Fin (pgNumVars V P)) : Fin V :=
  ⟨x.val % V, Nat.mod_lt _ (pg_pos_of_var x)⟩

/-- Decoding the kind of `pgVar k hk p v u` returns `k`. -/
theorem pgKindOf_pgVar {V P : Nat} (k : Nat) (hk : k < 11) (p : Fin (P + 1)) (v u : Fin V) :
    pgKindOf (pgVar k hk p v u) = k := by
  simp only [pgKindOf, pgVar]
  rw [pg_mr_div u.isLt, pg_mr_div v.isLt, pg_mr_div p.isLt]

/-- Decoding the priority slot of `pgVar k hk p v u` returns `p`. -/
theorem pgPOf_pgVar {V P : Nat} (k : Nat) (hk : k < 11) (p : Fin (P + 1)) (v u : Fin V) :
    pgPOf (pgVar k hk p v u) = p := by
  apply Fin.ext
  simp only [pgPOf, pgVar]
  rw [pg_mr_div u.isLt, pg_mr_div v.isLt, pg_mr_mod p.isLt]

/-- Decoding the first vertex slot of `pgVar k hk p v u` returns `v`. -/
theorem pgVOf_pgVar {V P : Nat} (k : Nat) (hk : k < 11) (p : Fin (P + 1)) (v u : Fin V) :
    pgVOf (pgVar k hk p v u) = v := by
  apply Fin.ext
  simp only [pgVOf, pgVar]
  rw [pg_mr_div u.isLt, pg_mr_mod v.isLt]

/-- Decoding the second vertex slot of `pgVar k hk p v u` returns `u`. -/
theorem pgUOf_pgVar {V P : Nat} (k : Nat) (hk : k < 11) (p : Fin (P + 1)) (v u : Fin V) :
    pgUOf (pgVar k hk p v u) = u := by
  apply Fin.ext
  simp only [pgUOf, pgVar]
  rw [pg_mr_mod u.isLt]

/-- The layout is injective: equal variables have equal kind, slots, and vertices. -/
theorem pgVar_inj {V P : Nat} {k k' : Nat} {hk : k < 11} {hk' : k' < 11} {p p' : Fin (P + 1)}
    {v v' u u' : Fin V} (h : pgVar k hk p v u = pgVar k' hk' p' v' u') :
    k = k' ∧ p = p' ∧ v = v' ∧ u = u' := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← pgKindOf_pgVar k hk p v u, h, pgKindOf_pgVar]
  · rw [← pgPOf_pgVar k hk p v u, h, pgPOf_pgVar]
  · rw [← pgVOf_pgVar k hk p v u, h, pgVOf_pgVar]
  · rw [← pgUOf_pgVar k hk p v u, h, pgUOf_pgVar]

/-- Positive literal `x`. -/
def pgPos {n : Nat} (x : Fin n) : Lit n := ⟨x, true⟩

/-- Negative literal `¬x`. -/
def pgNeg {n : Nat} (x : Fin n) : Lit n := ⟨x, false⟩

/-- Evaluation of a positive literal. -/
@[simp] theorem pgPos_eval {n : Nat} (x : Fin n) (a : Assignment n) : (pgPos x).eval a = a x := by
  simp only [pgPos, Lit.eval]; cases a x <;> rfl

/-- Evaluation of a negative literal. -/
@[simp] theorem pgNeg_eval {n : Nat} (x : Fin n) (a : Assignment n) : (pgNeg x).eval a = !a x := by
  simp only [pgNeg, Lit.eval]; cases a x <;> rfl

/-- Evaluation of a signed literal `⟨x, s⟩`. -/
theorem pg_lit_eval {n : Nat} (x : Fin n) (s : Bool) (a : Assignment n) :
    (⟨x, s⟩ : Lit n).eval a = (a x == s) := rfl

/-! ## Section 2: Variable Substitutions -/

/-- Image of a variable under a substitution: a constant or a literal over the target variables. -/
inductive SubstVal (n : Nat) where
  | fixed (b : Bool)
  | atom (l : Lit n)
  deriving DecidableEq

/-- Value of a `SubstVal` under an assignment. -/
def SubstVal.eval {n : Nat} (a : Assignment n) : SubstVal n → Bool
  | .fixed b => b
  | .atom l => l.eval a

/-- Substitution of the `m` source variables by constants or `n`-variable literals. -/
abbrev Subst (m n : Nat) := Fin m → SubstVal n

/-- Complementary literal. -/
def litFlip {n : Nat} (l : Lit n) : Lit n := ⟨l.var, !l.sign⟩

/-- Evaluation of the complementary literal. -/
theorem litFlip_eval {n : Nat} (l : Lit n) (a : Assignment n) : (litFlip l).eval a = !(l.eval a) := by
  simp only [litFlip, Lit.eval]; cases a l.var <;> cases l.sign <;> rfl

/-- Image of a literal under a substitution. -/
def substLit {m n : Nat} (τ : Subst m n) (l : Lit m) : SubstVal n :=
  match τ l.var with
  | .fixed b => .fixed (b == l.sign)
  | .atom l' => .atom (if l.sign then l' else litFlip l')

/-- Pull an assignment of the target variables back along a substitution. -/
def pullback {m n : Nat} (τ : Subst m n) (a : Assignment n) : Assignment m :=
  fun x => (τ x).eval a

/-- Semantic law for literals: the image evaluates as the literal under the pulled-back assignment. -/
theorem substLit_eval {m n : Nat} (τ : Subst m n) (l : Lit m) (a : Assignment n) :
    (substLit τ l).eval a = l.eval (pullback τ a) := by
  have hp : pullback τ a l.var = (τ l.var).eval a := rfl
  unfold substLit Lit.eval
  rw [hp]
  cases τ l.var with
  | fixed b => rfl
  | atom l' =>
      simp only [SubstVal.eval]
      cases hs : l.sign
      · simp only [Bool.false_eq_true, ↓reduceIte, litFlip_eval]
        cases l'.eval a <;> rfl
      · simp only [↓reduceIte]
        cases l'.eval a <;> rfl

/-- Target literals kept from a source literal (empty when the literal becomes a constant). -/
def substKeep {m n : Nat} (τ : Subst m n) (l : Lit m) : List (Lit n) :=
  match substLit τ l with
  | .fixed _ => []
  | .atom l' => [l']

/-- Whether a clause is satisfied outright by the constants of a substitution. -/
def clauseSatBy {m n : Nat} (τ : Subst m n) (c : Clause m) : Bool :=
  c.any (fun l => substLit τ l == .fixed true)

/-- Image of a clause under a substitution (`[]` when it is satisfied by a constant). -/
def substClause {m n : Nat} (τ : Subst m n) (c : Clause m) : List (Clause n) :=
  if clauseSatBy τ c then [] else [c.flatMap (substKeep τ)]

/-- Image of a CNF under a substitution. -/
def cnfSubst {m n : Nat} (F : CNF m) (τ : Subst m n) : CNF n :=
  F.flatMap (substClause τ)

/-- Clause-level semantic law of substitution. -/
theorem clause_eval_pullback {m n : Nat} (τ : Subst m n) (a : Assignment n) :
    ∀ c : Clause m, Clause.eval c (pullback τ a) =
      (clauseSatBy τ c || Clause.eval (c.flatMap (substKeep τ)) a)
  | [] => rfl
  | l :: c => by
      have ih := clause_eval_pullback τ a c
      have hl := substLit_eval τ l a
      have e1 : Clause.eval (l :: c) (pullback τ a) =
          (l.eval (pullback τ a) || Clause.eval c (pullback τ a)) := rfl
      have e2 : clauseSatBy τ (l :: c) = ((substLit τ l == .fixed true) || clauseSatBy τ c) := rfl
      have e3 : (l :: c).flatMap (substKeep τ) = substKeep τ l ++ c.flatMap (substKeep τ) := rfl
      rw [e1, e2, e3, ih, ← hl]
      generalize clauseSatBy τ c = s
      generalize c.flatMap (substKeep τ) = r
      cases hs : substLit τ l with
      | fixed b =>
          have hk : substKeep τ l = [] := by simp only [substKeep, hs]
          rw [hk, List.nil_append]
          cases b <;> cases s <;> rfl
      | atom l' =>
          have hk : substKeep τ l = [l'] := by simp only [substKeep, hs]
          rw [hk]
          have e4 : Clause.eval ([l'] ++ r) a = (l'.eval a || Clause.eval r a) := rfl
          have hne : (SubstVal.atom l' == SubstVal.fixed true) = false := rfl
          rw [e4, hne]
          simp only [SubstVal.eval]
          cases l'.eval a <;> cases s <;> cases Clause.eval r a <;> rfl

/-- **Semantic law of substitution (`cnfSubst_eval`):** the substituted CNF evaluates under `a`
exactly as the source CNF evaluates under the pulled-back assignment `pullback τ a`. -/
theorem cnfSubst_eval {m n : Nat} (F : CNF m) (τ : Subst m n) (a : Assignment n) :
    CNF.eval (cnfSubst F τ) a = CNF.eval F (pullback τ a) := by
  induction F with
  | nil => rfl
  | cons c F ih =>
      simp only [cnfSubst, List.flatMap_cons, CNF.eval, List.all_append, List.all_cons] at ih ⊢
      rw [ih, clause_eval_pullback τ a c]
      unfold substClause
      cases clauseSatBy τ c <;> simp

/-- Unsatisfiability transfers from a CNF to all of its substitution instances. -/
theorem cnfSubst_unsat {m n : Nat} {F : CNF m} (hF : CNF.Unsatisfiable F) (τ : Subst m n) :
    CNF.Unsatisfiable (cnfSubst F τ) := fun a => by rw [cnfSubst_eval]; exact hF _

/-- A substitution never increases the number of clauses. -/
theorem cnfSubst_length_le {m n : Nat} (F : CNF m) (τ : Subst m n) :
    (cnfSubst F τ).length ≤ F.length := by
  induction F with
  | nil => exact Nat.le_refl 0
  | cons c F ih =>
      have h1 : (substClause τ c).length ≤ 1 := by
        unfold substClause
        cases clauseSatBy τ c <;> simp
      have e : (cnfSubst (c :: F) τ).length = (substClause τ c).length + (cnfSubst F τ).length := by
        simp only [cnfSubst, List.flatMap_cons, List.length_append]
      rw [e, List.length_cons]
      omega

/-- Membership in a substituted CNF: every clause is the image of a source clause. -/
theorem mem_cnfSubst {m n : Nat} {F : CNF m} {τ : Subst m n} {c' : Clause n} :
    c' ∈ cnfSubst F τ ↔ ∃ c ∈ F, clauseSatBy τ c = false ∧ c' = c.flatMap (substKeep τ) := by
  simp only [cnfSubst, List.mem_flatMap, substClause]
  constructor
  · rintro ⟨c, hc, hmem⟩
    cases hs : clauseSatBy τ c with
    | true => rw [hs] at hmem; simp at hmem
    | false =>
        rw [hs] at hmem
        simp only [Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hmem
        exact ⟨c, hc, hs, hmem⟩
  · rintro ⟨c, hc, hs, rfl⟩
    exact ⟨c, hc, by rw [hs]; simp⟩

/-! ## Section 3: The Parity-Game CNF Families -/

/-- Losing parity of player `pl`: Even (`false`) must avoid cycles with odd maximal priority
(`pgBad false = 1`) and Odd (`true`) must avoid cycles with even maximal priority (`pgBad true = 0`). -/
def pgBad (pl : Bool) : Nat := if pl then 0 else 1

/-- Literals `pr(v, q)` for all priorities `q > p`; under one-hot priorities they are all false
exactly when `prio v ≤ p`. -/
def pgHighPr {V P : Nat} (v : Fin V) (p : Fin (P + 1)) : Clause (pgNumVars V P) :=
  ((List.finRange (P + 1)).filter (fun q => decide (p.val < q.val))).map
    (fun q => pgPos (pgPrVar v q))

/-- Negated edge hypothesis for player `pl` along `v → u`. With `o = true` it negates
"`v` is owned by `pl` and `ch_pl(v, u)`"; with `o = false` it negates "`v` is owned by the
opponent and `adj(v, u)`". -/
def pgEdgeGuard {V P : Nat} (pl o : Bool) (v u : Fin V) : Clause (pgNumVars V P) :=
  if o then [⟨pgOwnVar v, !pl⟩, pgNeg (pgChVar pl v u)]
  else [⟨pgOwnVar v, pl⟩, pgNeg (pgAdjVar v u)]

/-- Game-structure clauses: every vertex has a successor, and every vertex has exactly one
priority. -/
def pgGameClauses (V P : Nat) : CNF (pgNumVars V P) :=
  ((List.finRange V).map fun v => (List.finRange V).map fun u => pgPos (pgAdjVar v u)) ++
  ((List.finRange V).map fun v => (List.finRange (P + 1)).map fun q => pgPos (pgPrVar v q)) ++
  ((List.finRange V).flatMap fun v => (List.finRange (P + 1)).flatMap fun q =>
    (List.finRange (P + 1)).flatMap fun q' =>
      if q.val < q'.val then [[pgNeg (pgPrVar v q), pgNeg (pgPrVar v q')]] else [])

/-- Choice clauses: player `pl` chooses at least one successor at every vertex. -/
def pgChoiceClauses (V P : Nat) (pl : Bool) : CNF (pgNumVars V P) :=
  (List.finRange V).map fun v => (List.finRange V).map fun u => pgPos (pgChVar pl v u)

/-- Legality clauses: player `pl` only chooses edges of the game. -/
def pgLegalClauses (V P : Nat) (pl : Bool) : CNF (pgNumVars V P) :=
  (List.finRange V).flatMap fun v => (List.finRange V).map fun u =>
    [pgNeg (pgChVar pl v u), pgPos (pgAdjVar v u)]

/-- Region clauses: `v₀` is in the region, and the region is closed under the chosen edges of
`pl`-vertices and all edges of opponent vertices. -/
def pgReachClauses (V P : Nat) (pl : Bool) (v₀ : Fin V) : CNF (pgNumVars V P) :=
  [pgPos (pgReachVar pl v₀)] :: ((List.finRange V).flatMap fun v => (List.finRange V).flatMap fun u =>
    [false, true].map fun o =>
      (pgNeg (pgReachVar pl v) :: pgEdgeGuard pl o v u) ++ [pgPos (pgReachVar pl u)])

/-- Common hypothesis part of the order-edge clauses at priority `p`: `v` is in the region, the
edge `v → u` is available to the region, and both endpoints have priority `≤ p`. -/
def pgOrderGuard {V P : Nat} (pl o : Bool) (p : Fin (P + 1)) (v u : Fin V) :
    Clause (pgNumVars V P) :=
  (pgNeg (pgReachVar pl v) :: pgEdgeGuard pl o v u) ++ pgHighPr v p ++ pgHighPr u p

/-- Order-edge clauses at priority `p`: region edges are weakly decreasing, and strictly
decreasing when leaving a priority-`p` vertex. -/
def pgOrderEdgeClauses (V P : Nat) (pl : Bool) (p : Fin (P + 1)) : CNF (pgNumVars V P) :=
  (List.finRange V).flatMap fun v => (List.finRange V).flatMap fun u => [false, true].flatMap fun o =>
    [pgOrderGuard pl o p v u ++ [pgPos (pgGeVar pl p v u)],
     (pgOrderGuard pl o p v u ++ [pgNeg (pgPrVar v p)]) ++ [pgPos (pgGtVar pl p v u)]]

/-- Order-closure clauses at priority `p`: `gt_p` is irreflexive and contained in `ge_p`, `ge_p`
is transitive, and `gt_p ∘ ge_p ⊆ gt_p`. -/
def pgOrderClosureClauses (V P : Nat) (pl : Bool) (p : Fin (P + 1)) : CNF (pgNumVars V P) :=
  (List.finRange V).flatMap fun v => [pgNeg (pgGtVar pl p v v)] :: ((List.finRange V).flatMap fun u =>
    [pgNeg (pgGtVar pl p v u), pgPos (pgGeVar pl p v u)] :: ((List.finRange V).flatMap fun w =>
      [[pgNeg (pgGeVar pl p v u), pgNeg (pgGeVar pl p u w), pgPos (pgGeVar pl p v w)],
       [pgNeg (pgGtVar pl p v u), pgNeg (pgGeVar pl p u w), pgPos (pgGtVar pl p v w)]]))

/-- All order clauses of player `pl` (one order witness per priority of the losing parity). -/
def pgOrderClauses (V P : Nat) (pl : Bool) : CNF (pgNumVars V P) :=
  (List.finRange (P + 1)).flatMap fun p =>
    if p.val % 2 = pgBad pl then pgOrderEdgeClauses V P pl p ++ pgOrderClosureClauses V P pl p else []

/-- All witness clauses of player `pl` with start vertex `v₀`. -/
def pgPlayerClauses (V P : Nat) (pl : Bool) (v₀ : Fin V) : CNF (pgNumVars V P) :=
  pgChoiceClauses V P pl ++ pgLegalClauses V P pl ++ pgReachClauses V P pl v₀ ++ pgOrderClauses V P pl

/-- **`pgWinCNF V P pl v₀`:** on a game with `V` vertices and priorities `0, ..., P` given by
variables, player `pl` has a positional strategy with an order-certified winning region
containing `v₀`. -/
def pgWinCNF (V P : Nat) (pl : Bool) (v₀ : Fin V) : CNF (pgNumVars V P) :=
  pgGameClauses V P ++ pgPlayerClauses V P pl v₀

/-- **`PG(n, k)` (`pgCNF V P v₀`):** on one game with `n = V` vertices and `k = P + 1` priorities
given by variables, both players have order-certified positional winning strategies from `v₀`. -/
def pgCNF (V P : Nat) (v₀ : Fin V) : CNF (pgNumVars V P) :=
  pgGameClauses V P ++ pgPlayerClauses V P false v₀ ++ pgPlayerClauses V P true v₀

/-- Substitution fixing the game-structure variables to the structure of `G` and leaving all
witness variables unchanged. -/
def gameSubst {V P : Nat} (G : ParityGame V P) : Subst (pgNumVars V P) (pgNumVars V P) := fun x =>
  if pgKindOf x = 8 then .fixed (G.adj (pgVOf x) (pgUOf x))
  else if pgKindOf x = 9 then .fixed (G.owner (pgVOf x))
  else if pgKindOf x = 10 then .fixed (decide (G.prio (pgVOf x) = pgPOf x))
  else .atom (pgPos x)

/-- `pgWinCNF` specialized to the fixed game `G`. -/
def pgWinCNFOf {V P : Nat} (G : ParityGame V P) (pl : Bool) (v₀ : Fin V) : CNF (pgNumVars V P) :=
  cnfSubst (pgWinCNF V P pl v₀) (gameSubst G)

/-- **`pgDisjointCNF G v₀`:** on the fixed game `G`, both players have order-certified positional
winning strategies from the same vertex `v₀`. -/
def pgDisjointCNF {V P : Nat} (G : ParityGame V P) (v₀ : Fin V) : CNF (pgNumVars V P) :=
  cnfSubst (pgCNF V P v₀) (gameSubst G)

/-- **`pgDeterminacyCNF G v₀`:** the player who loses `v₀` according to Zielonka's solver
(`Odd` exactly when `(zielonkaSolve G).winEven v₀ = true`) has an order-certified winning
strategy from `v₀`. -/
def pgDeterminacyCNF {V P : Nat} (G : ParityGame V P) (v₀ : Fin V) : CNF (pgNumVars V P) :=
  pgWinCNFOf G ((zielonkaSolve G).winEven v₀) v₀

/-- Pulled-back value of an edge variable under `gameSubst G`. -/
theorem pullback_gameSubst_adj {V P : Nat} (G : ParityGame V P) (a : Assignment (pgNumVars V P))
    (v u : Fin V) : pullback (gameSubst G) a (pgAdjVar v u) = G.adj v u := by
  simp only [pullback, gameSubst, pgAdjVar, pgKindOf_pgVar, pgVOf_pgVar, pgUOf_pgVar, ↓reduceIte,
    SubstVal.eval]

/-- Pulled-back value of an ownership variable under `gameSubst G`. -/
theorem pullback_gameSubst_own {V P : Nat} (G : ParityGame V P) (a : Assignment (pgNumVars V P))
    (v : Fin V) : pullback (gameSubst G) a (pgOwnVar v) = G.owner v := by
  simp only [pullback, gameSubst, pgOwnVar, pgKindOf_pgVar, pgVOf_pgVar, ↓reduceIte,
    SubstVal.eval, Nat.reduceEqDiff]

/-- Pulled-back value of a priority variable under `gameSubst G`. -/
theorem pullback_gameSubst_pr {V P : Nat} (G : ParityGame V P) (a : Assignment (pgNumVars V P))
    (v : Fin V) (q : Fin (P + 1)) :
    pullback (gameSubst G) a (pgPrVar v q) = decide (G.prio v = q) := by
  simp only [pullback, gameSubst, pgPrVar, pgKindOf_pgVar, pgVOf_pgVar, pgPOf_pgVar, ↓reduceIte,
    SubstVal.eval, Nat.reduceEqDiff]

/-! ## Section 4: Soundness of Order Witnesses -/

/-- Maximal priorities of vertex lists are bounded by `P`. -/
theorem pg_maxPrioList_le {V P : Nat} (G : ParityGame V P) : ∀ l : List (Fin V), maxPrioList G l ≤ P
  | [] => Nat.zero_le _
  | v :: vs => Nat.max_le.mpr ⟨Nat.le_of_lt_succ (G.prio v).isLt, pg_maxPrioList_le G vs⟩

/-- Every member's priority is at most the maximal priority of the list. -/
theorem pg_le_maxPrioList {V P : Nat} (G : ParityGame V P) :
    ∀ {l : List (Fin V)} {x : Fin V}, x ∈ l → (G.prio x).val ≤ maxPrioList G l
  | v :: vs, x, h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (pg_le_maxPrioList G h) (Nat.le_max_right _ _)

/-- The maximal priority of a nonempty list is attained by a member. -/
theorem pg_maxPrioList_attained {V P : Nat} (G : ParityGame V P) :
    ∀ {l : List (Fin V)}, l ≠ [] → ∃ x ∈ l, (G.prio x).val = maxPrioList G l
  | [], h => absurd rfl h
  | v :: vs, _ => by
      cases vs with
      | nil => exact ⟨v, List.mem_cons_self, by simp only [maxPrioList, Nat.max_zero]⟩
      | cons y ys =>
          obtain ⟨x, hx, hxe⟩ := pg_maxPrioList_attained G (List.cons_ne_nil y ys)
          rcases Nat.le_total (G.prio v).val (maxPrioList G (y :: ys)) with h | h
          · refine ⟨x, List.mem_cons_of_mem _ hx, ?_⟩
            show (G.prio x).val = max (G.prio v).val (maxPrioList G (y :: ys))
            rw [Nat.max_eq_right h, hxe]
          · refine ⟨v, List.mem_cons_self, ?_⟩
            show (G.prio v).val = max (G.prio v).val (maxPrioList G (y :: ys))
            rw [Nat.max_eq_left h]

/-- Splitting a walk along a list concatenation. -/
theorem pg_walk_split {V : Nat} {E : Fin V → Fin V → Bool} :
    ∀ {l₁ l₂ : List (Fin V)} {a c : Fin V},
      IsWalk E (l₁ ++ l₂) a c → ∃ b : Fin V, IsWalk E l₁ a b ∧ IsWalk E l₂ b c
  | [], _, a, _, h => ⟨a, rfl, h⟩
  | _ :: _, _, _, _, ⟨he, hr⟩ => by
      obtain ⟨b, h1, h2⟩ := pg_walk_split hr
      exact ⟨b, ⟨he, h1⟩, h2⟩

/-- The endpoint of a nonempty walk is its last recorded vertex, hence a member. -/
theorem pg_walk_end_mem {V : Nat} {E : Fin V → Fin V → Bool} :
    ∀ {l : List (Fin V)} {a b : Fin V}, l ≠ [] → IsWalk E l a b → b ∈ l
  | [], _, _, hne, _ => absurd rfl hne
  | [w], _, _, _, ⟨_, h⟩ => by rw [← h]; exact List.mem_cons_self
  | w :: u :: us, _, _, _, ⟨_, hr⟩ =>
      List.mem_cons_of_mem w (pg_walk_end_mem (List.cons_ne_nil u us) hr)

/-- A region closed under `E` contains every vertex of a walk starting inside it. -/
theorem pg_walk_reach {V : Nat} {E : Fin V → Fin V → Bool} {reach : Fin V → Bool}
    (hstep : ∀ v u, reach v = true → E v u = true → reach u = true) :
    ∀ {l : List (Fin V)} {a b : Fin V}, IsWalk E l a b → reach a = true →
      reach b = true ∧ ∀ x ∈ l, reach x = true
  | [], _, _, h, ha => ⟨h ▸ ha, fun _ hx => absurd hx List.not_mem_nil⟩
  | y :: ys, a, b, ⟨he, hw⟩, ha => by
      have hy := hstep a y ha he
      obtain ⟨hb, hall⟩ := pg_walk_reach hstep hw hy
      refine ⟨hb, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hy
      · exact hall x hx

/-- A nonempty walk through vertices satisfying `Good`, along edges that are weakly decreasing
for a transitive relation `ge`, yields `ge a b`. -/
theorem pg_walk_ge {V : Nat} {E : Fin V → Fin V → Bool} {Good : Fin V → Prop}
    {ge : Fin V → Fin V → Bool}
    (hedge : ∀ v u, Good v → Good u → E v u = true → ge v u = true)
    (htr : ∀ v u w, ge v u = true → ge u w = true → ge v w = true) :
    ∀ {l : List (Fin V)} {a b : Fin V}, IsWalk E l a b → Good a → (∀ x ∈ l, Good x) → l ≠ [] →
      ge a b = true
  | [], _, _, _, _, _, hne => absurd rfl hne
  | [y], a, b, ⟨he, hyb⟩, ha, hall, _ => by
      have hyb' : y = b := hyb
      rw [← hyb']
      exact hedge a y ha (hall y List.mem_cons_self) he
  | y :: z :: rest, a, b, ⟨he, hw⟩, ha, hall, _ => by
      have hy : Good y := hall y List.mem_cons_self
      have h1 := hedge a y ha hy he
      have h2 := pg_walk_ge hedge htr hw hy (fun x hx => hall x (List.mem_cons_of_mem _ hx))
        (List.cons_ne_nil _ _)
      exact htr _ _ _ h1 h2

/-- From a vertex `x` on a closed walk there is an edge `x → y` followed by a walk from `y` back
to `x`, all inside the closed walk. -/
theorem pg_cycle_through {V : Nat} {E : Fin V → Fin V → Bool} {cyc : List (Fin V)} {w x : Fin V}
    (hcyc : IsWalk E cyc w w) (hx : x ∈ cyc) :
    ∃ y rest, E x y = true ∧ IsWalk E rest y x ∧ (∀ z ∈ rest, z ∈ cyc) ∧ y ∈ cyc := by
  obtain ⟨l1, l3, hsplit⟩ := List.append_of_mem hx
  have hcyc' := hcyc
  rw [hsplit] at hcyc'
  obtain ⟨b, hw1, hbx, hw3⟩ := pg_walk_split hcyc'
  cases l3 with
  | cons y l3' =>
      obtain ⟨hxy, hw4⟩ := hw3
      have hw5 : IsWalk E (l1 ++ [x]) w x := IsWalk.append hw1 ⟨hbx, rfl⟩
      refine ⟨y, l3' ++ (l1 ++ [x]), hxy, IsWalk.append hw4 hw5, ?_, ?_⟩
      · intro z hz
        rw [hsplit]
        simp only [List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil,
          or_false] at hz ⊢
        rcases hz with hz | hz | hz
        · exact Or.inr (Or.inr (Or.inr hz))
        · exact Or.inl hz
        · exact Or.inr (Or.inl hz)
      · rw [hsplit]; simp
  | nil =>
      have hxw : x = w := hw3
      cases hc : cyc with
      | nil => rw [hc] at hx; exact absurd hx List.not_mem_nil
      | cons c1 rest =>
          rw [hc] at hcyc
          obtain ⟨hwc, hrest⟩ := hcyc
          refine ⟨c1, rest, hxw ▸ hwc, hxw ▸ hrest, fun z hz => List.mem_cons_of_mem _ hz,
            List.mem_cons_self⟩

/-- **Order-witness cycle lemma (`pg_order_cycle`):** if a region `reach` containing `v₀` is
closed under `E`, and for every priority `p` of parity `bad` the relations `ge p`, `gt p` decrease
along region edges between vertices of priority `≤ p` (strictly when leaving a priority-`p`
vertex), with `ge p` transitive, `gt p ∘ ge p ⊆ gt p`, and `gt p` irreflexive, then no closed walk
reachable from `v₀` has maximal priority of parity `bad`. -/
theorem pg_order_cycle {V P : Nat} {G : ParityGame V P} {E : Fin V → Fin V → Bool} {bad : Nat}
    {reach : Fin V → Bool} {ge gt : Fin (P + 1) → Fin V → Fin V → Bool}
    (hstep : ∀ v u, reach v = true → E v u = true → reach u = true)
    (hge : ∀ (p : Fin (P + 1)) (v u : Fin V), p.val % 2 = bad → reach v = true → E v u = true →
      (G.prio v).val ≤ p.val → (G.prio u).val ≤ p.val → ge p v u = true)
    (hgt : ∀ (p : Fin (P + 1)) (v u : Fin V), p.val % 2 = bad → reach v = true → E v u = true →
      G.prio v = p → (G.prio u).val ≤ p.val → gt p v u = true)
    (hirr : ∀ (p : Fin (P + 1)) (v : Fin V), p.val % 2 = bad → gt p v v = false)
    (hgege : ∀ (p : Fin (P + 1)) (v u w : Fin V), p.val % 2 = bad →
      ge p v u = true → ge p u w = true → ge p v w = true)
    (hgtge : ∀ (p : Fin (P + 1)) (v u w : Fin V), p.val % 2 = bad →
      gt p v u = true → ge p u w = true → gt p v w = true)
    {v₀ w : Fin V} {stem cyc : List (Fin V)} (h0 : reach v₀ = true)
    (hstem : IsWalk E stem v₀ w) (hne : cyc ≠ []) (hcyc : IsWalk E cyc w w) :
    maxPrioList G cyc % 2 ≠ bad := by
  intro hbad
  let p : Fin (P + 1) := ⟨maxPrioList G cyc, Nat.lt_succ_of_le (pg_maxPrioList_le G cyc)⟩
  have hpb : p.val % 2 = bad := hbad
  have hw : reach w = true := (pg_walk_reach hstep hstem h0).1
  have hcycR : ∀ x ∈ cyc, reach x = true := (pg_walk_reach hstep hcyc hw).2
  let Good : Fin V → Prop := fun x => reach x = true ∧ (G.prio x).val ≤ p.val
  have hgood : ∀ x ∈ cyc, Good x := fun x hx => ⟨hcycR x hx, pg_le_maxPrioList G hx⟩
  have hedge : ∀ v u, Good v → Good u → E v u = true → ge p v u = true :=
    fun v u hv hu he => hge p v u hpb hv.1 he hv.2 hu.2
  have htr : ∀ v u w', ge p v u = true → ge p u w' = true → ge p v w' = true :=
    fun v u w' => hgege p v u w' hpb
  obtain ⟨x, hx, hxp⟩ := pg_maxPrioList_attained G hne
  obtain ⟨y, rest, hxy, hwalk, hrest, hy⟩ := pg_cycle_through hcyc hx
  have hxP : G.prio x = p := Fin.ext hxp
  have hgxy : gt p x y = true := hgt p x y hpb (hcycR x hx) hxy hxP (hgood y hy).2
  cases hr : rest with
  | nil =>
      rw [hr] at hwalk
      have hyx : y = x := hwalk
      rw [hyx, hirr p x hpb] at hgxy
      cases hgxy
  | cons r rs =>
      rw [hr] at hwalk hrest
      have hyx : ge p y x = true :=
        pg_walk_ge hedge htr hwalk (hgood y hy) (fun z hz => hgood z (hrest z hz)) (List.cons_ne_nil _ _)
      have hxx := hgtge p x y x hpb hgxy hyx
      rw [hirr p x hpb] at hxx
      cases hxx

/-- Edge relation of the subgraph in which player `pl` commits to the positional strategy `σ`
(`pl`-vertices keep only `v → σ v`, opponent vertices keep all game edges). -/
def plSub {V P : Nat} (G : ParityGame V P) (pl : Bool) (σ : Fin V → Fin V) (v u : Fin V) : Bool :=
  if G.owner v == pl then decide (u = σ v) else G.adj v u

/-- Player `pl` (`false` = Even, `true` = Odd) has a positional winning strategy from `v₀`. -/
def PlWins {V P : Nat} (G : ParityGame V P) : Bool → Fin V → Prop
  | false, v₀ => EvenWinsFrom G v₀
  | true, v₀ => OddWinsFrom G v₀

/-- A valid positional strategy whose reachable cycles avoid the losing parity is winning. -/
theorem plWins_of_cycles {V P : Nat} (G : ParityGame V P) (pl : Bool) (σ : Fin V → Fin V)
    (v₀ : Fin V) (hvalid : ∀ v, G.owner v = pl → G.adj v (σ v) = true)
    (hpar : ∀ (stem cyc : List (Fin V)) (w : Fin V), IsWalk (plSub G pl σ) stem v₀ w → cyc ≠ [] →
      IsWalk (plSub G pl σ) cyc w w → maxPrioList G cyc % 2 ≠ pgBad pl) :
    PlWins G pl v₀ := by
  cases pl with
  | false =>
      refine ⟨σ, hvalid, fun stem cyc w h1 h2 h3 => ?_⟩
      have h := hpar stem cyc w h1 h2 h3
      rcases Nat.mod_two_eq_zero_or_one (maxPrioList G cyc) with h' | h'
      · exact h'
      · exact absurd h' h
  | true =>
      refine ⟨σ, hvalid, fun stem cyc w h1 h2 h3 => ?_⟩
      have h := hpar stem cyc w h1 h2 h3
      rcases Nat.mod_two_eq_zero_or_one (maxPrioList G cyc) with h' | h'
      · exact absurd h' h
      · exact h'

/-- If the last literal is the only possibly true literal, it is true. -/
theorem pg_concl {n : Nat} {c : Clause n} {l : Lit n} {a : Assignment n}
    (h : Clause.eval (c ++ [l]) a = true) (hc : ∀ x ∈ c, x.eval a = false) : l.eval a = true := by
  rcases (Clause.eval_eq_true_iff _ a).mp h with ⟨x, hx, hxe⟩
  rcases List.mem_append.mp hx with hx | hx
  · rw [hc x hx] at hxe; cases hxe
  · rw [List.mem_singleton.mp hx] at hxe; exact hxe

/-- A clause whose literals are all false evaluates to `false`. -/
theorem pg_clause_false {n : Nat} {c : Clause n} {a : Assignment n}
    (hc : ∀ x ∈ c, x.eval a = false) : Clause.eval c a = false := by
  cases h : Clause.eval c a with
  | false => rfl
  | true =>
      obtain ⟨x, hx, hxe⟩ := (Clause.eval_eq_true_iff _ a).mp h
      rw [hc x hx] at hxe; cases hxe

/-- A satisfied clause of positive literals `f u` yields a witness `u` with `a (f u) = true`. -/
theorem pg_pos_clause_witness {n V : Nat} {f : Fin V → Fin n} {a : Assignment n}
    (h : Clause.eval ((List.finRange V).map fun u => pgPos (f u)) a = true) : ∃ u, a (f u) = true := by
  obtain ⟨x, hx, hxe⟩ := (Clause.eval_eq_true_iff _ a).mp h
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
  exact ⟨u, by rw [pgPos_eval] at hxe; exact hxe⟩

/-- First element of `List.finRange V` satisfying a Boolean test (default `d`). -/
def pgFirst {V : Nat} (t : Fin V → Bool) (d : Fin V) : Fin V :=
  ((List.finRange V).find? t).getD d

/-- `pgFirst` returns an element satisfying the test whenever one exists. -/
theorem pgFirst_spec {V : Nat} {t : Fin V → Bool} (d : Fin V) (h : ∃ u, t u = true) :
    t (pgFirst t d) = true := by
  unfold pgFirst
  cases hf : (List.finRange V).find? t with
  | none =>
      obtain ⟨u, hu⟩ := h
      exact absurd hu (List.find?_eq_none.mp hf u (List.mem_finRange u))
  | some y => exact List.find?_some hf

/-- Extracted priority: the first `q` with `pr(v, q)` true. -/
def pgFirstPrio {V P : Nat} (a : Assignment (pgNumVars V P)) (v : Fin V) : Fin (P + 1) :=
  pgFirst (fun q => a (pgPrVar v q)) (pgP0 P)

section Extraction

variable {V P : Nat} {a : Assignment (pgNumVars V P)}

/-- Membership of the successor clause of `v` in the game clauses. -/
theorem pg_mem_succ_clause (v : Fin V) :
    ((List.finRange V).map fun u => pgPos (pgAdjVar (P := P) v u)) ∈ pgGameClauses V P :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩))

/-- Membership of the at-least-one-priority clause of `v` in the game clauses. -/
theorem pg_mem_alo_clause (v : Fin V) :
    ((List.finRange (P + 1)).map fun q => pgPos (pgPrVar v q)) ∈ pgGameClauses V P :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩))

/-- Membership of the at-most-one-priority clauses of `v` in the game clauses. -/
theorem pg_mem_amo_clause (v : Fin V) {q q' : Fin (P + 1)} (h : q.val < q'.val) :
    [pgNeg (pgPrVar v q), pgNeg (pgPrVar v q')] ∈ pgGameClauses V P := by
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨v, List.mem_finRange v,
    List.mem_flatMap.mpr ⟨q, List.mem_finRange q, List.mem_flatMap.mpr ⟨q', List.mem_finRange q', ?_⟩⟩⟩)
  simp only [h, ↓reduceIte, List.mem_singleton]

/-- Game clauses give every vertex a successor. -/
theorem pg_succ_of_game (hg : ∀ c ∈ pgGameClauses V P, Clause.eval c a = true) :
    ∀ v : Fin V, ∃ u : Fin V, a (pgAdjVar v u) = true :=
  fun v => pg_pos_clause_witness (hg _ (pg_mem_succ_clause v))

/-- Under the game clauses, `pr(v, q)` holds exactly for the extracted priority `q`. -/
theorem pg_pr_iff (hg : ∀ c ∈ pgGameClauses V P, Clause.eval c a = true) (v : Fin V)
    (q : Fin (P + 1)) : a (pgPrVar v q) = true ↔ pgFirstPrio a v = q := by
  have hex : ∃ q, a (pgPrVar v q) = true := pg_pos_clause_witness (hg _ (pg_mem_alo_clause v))
  have h1 : a (pgPrVar v (pgFirstPrio a v)) = true := pgFirst_spec (pgP0 P) hex
  have hamo : ∀ q₁ q₂ : Fin (P + 1), q₁.val < q₂.val → a (pgPrVar v q₁) = true →
      a (pgPrVar v q₂) = true → False := by
    intro q₁ q₂ hlt h₁ h₂
    have hc := hg _ (pg_mem_amo_clause v hlt)
    rw [pg_clause_false (c := [pgNeg (pgPrVar v q₁), pgNeg (pgPrVar v q₂)])] at hc
    · cases hc
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · rw [pgNeg_eval, h₁]; rfl
      · rw [pgNeg_eval, h₂]; rfl
  constructor
  · intro hq
    refine Fin.ext ?_
    rcases Nat.lt_trichotomy (pgFirstPrio a v).val q.val with hlt | heq | hgt
    · exact absurd (hamo _ _ hlt h1 hq) id
    · exact heq
    · exact absurd (hamo _ _ hgt hq h1) id
  · intro h; rw [← h]; exact h1

/-- The parity game extracted from an assignment satisfying the game clauses. -/
def pgExtract (a : Assignment (pgNumVars V P)) (hs : ∀ v : Fin V, ∃ u : Fin V, a (pgAdjVar v u) = true) :
    ParityGame V P where
  owner v := a (pgOwnVar v)
  prio v := pgFirstPrio a v
  adj v u := a (pgAdjVar v u)
  has_succ := hs

/-- The positional strategy of player `pl` extracted from the choice variables. -/
def pgStrat (a : Assignment (pgNumVars V P)) (pl : Bool) (v : Fin V) : Fin V :=
  pgFirst (fun u => a (pgChVar pl v u)) v


/-- Membership of the choice clause of `v` in the player clauses. -/
theorem pg_mem_player_choice (pl : Bool) (v₀ v : Fin V) :
    ((List.finRange V).map fun u => pgPos (pgChVar (P := P) pl v u)) ∈ pgPlayerClauses V P pl v₀ :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩)))

/-- Membership of the legality clause of `v → u` in the player clauses. -/
theorem pg_mem_player_legal (pl : Bool) (v₀ v u : Fin V) :
    [pgNeg (pgChVar pl v u), pgPos (pgAdjVar v u)] ∈ pgPlayerClauses V P pl v₀ :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨v, List.mem_finRange v, List.mem_map.mpr ⟨u, List.mem_finRange u, rfl⟩⟩)))

/-- Membership of the start clause `reach_pl(v₀)` in the player clauses. -/
theorem pg_mem_player_reach0 (pl : Bool) (v₀ : Fin V) :
    [pgPos (pgReachVar (P := P) pl v₀)] ∈ pgPlayerClauses V P pl v₀ :=
  List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)

/-- Membership of the region-closure clauses in the player clauses. -/
theorem pg_mem_player_reachStep (pl o : Bool) (v₀ v u : Fin V) :
    ((pgNeg (pgReachVar pl v) :: pgEdgeGuard pl o v u) ++ [pgPos (pgReachVar pl u)]) ∈
      pgPlayerClauses V P pl v₀ :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _
    (List.mem_flatMap.mpr ⟨v, List.mem_finRange v, List.mem_flatMap.mpr ⟨u, List.mem_finRange u,
      List.mem_map.mpr ⟨o, by cases o <;> simp, rfl⟩⟩⟩)))

/-- Membership of the order clauses of a losing-parity priority in the player clauses. -/
theorem pg_mem_player_order (pl : Bool) (v₀ : Fin V) (p : Fin (P + 1)) (hp : p.val % 2 = pgBad pl)
    {c : Clause (pgNumVars V P)}
    (hc : c ∈ pgOrderEdgeClauses V P pl p ++ pgOrderClosureClauses V P pl p) :
    c ∈ pgPlayerClauses V P pl v₀ :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨p, List.mem_finRange p, by
    simp only [hp, ↓reduceIte]; exact hc⟩)

/-- Membership of the weak order-edge clause. -/
theorem pg_mem_edge_ge (pl o : Bool) (p : Fin (P + 1)) (v u : Fin V) :
    pgOrderGuard pl o p v u ++ [pgPos (pgGeVar pl p v u)] ∈ pgOrderEdgeClauses V P pl p :=
  List.mem_flatMap.mpr ⟨v, List.mem_finRange v, List.mem_flatMap.mpr ⟨u, List.mem_finRange u,
    List.mem_flatMap.mpr ⟨o, by cases o <;> simp, List.mem_cons_self⟩⟩⟩

/-- Membership of the strict order-edge clause. -/
theorem pg_mem_edge_gt (pl o : Bool) (p : Fin (P + 1)) (v u : Fin V) :
    (pgOrderGuard pl o p v u ++ [pgNeg (pgPrVar v p)]) ++ [pgPos (pgGtVar pl p v u)] ∈
      pgOrderEdgeClauses V P pl p :=
  List.mem_flatMap.mpr ⟨v, List.mem_finRange v, List.mem_flatMap.mpr ⟨u, List.mem_finRange u,
    List.mem_flatMap.mpr ⟨o, by cases o <;> simp, List.mem_cons_of_mem _ List.mem_cons_self⟩⟩⟩

/-- Membership of the irreflexivity clause. -/
theorem pg_mem_irr (pl : Bool) (p : Fin (P + 1)) (v : Fin V) :
    [pgNeg (pgGtVar pl p v v)] ∈ pgOrderClosureClauses V P pl p :=
  List.mem_flatMap.mpr ⟨v, List.mem_finRange v, List.mem_cons_self⟩

/-- Membership of the inclusion clause `gt_p ⊆ ge_p`. -/
theorem pg_mem_gt_ge (pl : Bool) (p : Fin (P + 1)) (v u : Fin V) :
    [pgNeg (pgGtVar pl p v u), pgPos (pgGeVar pl p v u)] ∈ pgOrderClosureClauses V P pl p :=
  List.mem_flatMap.mpr ⟨v, List.mem_finRange v, List.mem_cons_of_mem _
    (List.mem_flatMap.mpr ⟨u, List.mem_finRange u, List.mem_cons_self⟩)⟩

/-- Membership of the transitivity clause of `ge_p`. -/
theorem pg_mem_ge_trans (pl : Bool) (p : Fin (P + 1)) (v u w : Fin V) :
    [pgNeg (pgGeVar pl p v u), pgNeg (pgGeVar pl p u w), pgPos (pgGeVar pl p v w)] ∈
      pgOrderClosureClauses V P pl p :=
  List.mem_flatMap.mpr ⟨v, List.mem_finRange v, List.mem_cons_of_mem _
    (List.mem_flatMap.mpr ⟨u, List.mem_finRange u, List.mem_cons_of_mem _
      (List.mem_flatMap.mpr ⟨w, List.mem_finRange w, List.mem_cons_self⟩)⟩)⟩

/-- Membership of the composition clause `gt_p ∘ ge_p ⊆ gt_p`. -/
theorem pg_mem_gt_comp (pl : Bool) (p : Fin (P + 1)) (v u w : Fin V) :
    [pgNeg (pgGtVar pl p v u), pgNeg (pgGeVar pl p u w), pgPos (pgGtVar pl p v w)] ∈
      pgOrderClosureClauses V P pl p :=
  List.mem_flatMap.mpr ⟨v, List.mem_finRange v, List.mem_cons_of_mem _
    (List.mem_flatMap.mpr ⟨u, List.mem_finRange u, List.mem_cons_of_mem _
      (List.mem_flatMap.mpr ⟨w, List.mem_finRange w, List.mem_cons_of_mem _ List.mem_cons_self⟩)⟩)⟩

/-- Every edge of the strategy subgraph falsifies one of the two edge guards. -/
theorem pg_guard_false (hs : ∀ v : Fin V, ∃ u : Fin V, a (pgAdjVar v u) = true) (pl : Bool)
    (hch : ∀ v, a (pgChVar pl v (pgStrat a pl v)) = true) {v u : Fin V}
    (h : plSub (pgExtract a hs) pl (pgStrat a pl) v u = true) :
    ∃ o : Bool, ∀ x ∈ pgEdgeGuard pl o v u, x.eval a = false := by
  unfold plSub at h
  by_cases ho : a (pgOwnVar v) = pl
  · refine ⟨true, ?_⟩
    have hb : ((pgExtract a hs).owner v == pl) = true := beq_iff_eq.mpr ho
    rw [hb] at h
    have hu : u = pgStrat a pl v := of_decide_eq_true h
    intro x hx
    simp only [pgEdgeGuard, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · rw [pg_lit_eval, ho]; cases pl <;> rfl
    · rw [pgNeg_eval, hu, hch]; rfl
  · refine ⟨false, ?_⟩
    have hb : ((pgExtract a hs).owner v == pl) = false := beq_eq_false_iff_ne.mpr ho
    rw [hb] at h
    have hadj : a (pgAdjVar v u) = true := h
    intro x hx
    simp only [pgEdgeGuard, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    rcases hx with rfl | rfl
    · rw [pg_lit_eval]; cases h' : a (pgOwnVar v) <;> cases pl <;> simp_all
    · rw [pgNeg_eval, hadj]; rfl

end Extraction

/-- **Soundness of the witness clauses (`pgPlayer_sound`):** if an assignment satisfies the game
clauses and the witness clauses of player `pl` for `v₀`, then on the extracted game player `pl`
has a genuine positional winning strategy from `v₀` (`EvenWinsFrom` / `OddWinsFrom`). -/
theorem pgPlayer_sound {V P : Nat} {a : Assignment (pgNumVars V P)}
    (hg : ∀ c ∈ pgGameClauses V P, Clause.eval c a = true) {pl : Bool} {v₀ : Fin V}
    (hp : ∀ c ∈ pgPlayerClauses V P pl v₀, Clause.eval c a = true) :
    PlWins (pgExtract a (pg_succ_of_game hg)) pl v₀ := by
  have hs := pg_succ_of_game hg
  let G := pgExtract a hs
  let σ := pgStrat a pl
  have hch : ∀ v, a (pgChVar pl v (σ v)) = true := fun v =>
    pgFirst_spec v (pg_pos_clause_witness (hp _ (pg_mem_player_choice pl v₀ v)))
  have hvalid : ∀ v, G.owner v = pl → G.adj v (σ v) = true := by
    intro v _
    have hc := pg_concl (c := [pgNeg (pgChVar pl v (σ v))]) (hp _ (pg_mem_player_legal pl v₀ v (σ v)))
      (by intro x hx; rw [List.mem_singleton.mp hx, pgNeg_eval, hch]; rfl)
    rw [pgPos_eval] at hc
    exact hc
  have hhigh : ∀ (v : Fin V) (p : Fin (P + 1)), (G.prio v).val ≤ p.val →
      ∀ x ∈ pgHighPr v p, x.eval a = false := by
    intro v p hle x hx
    simp only [pgHighPr, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq] at hx
    obtain ⟨q, hq, rfl⟩ := hx
    rw [pgPos_eval]
    cases hpr : a (pgPrVar v q) with
    | false => rfl
    | true =>
        have h := (pg_pr_iff hg v q).mp hpr
        have hv : (G.prio v).val = q.val := by rw [← h]; rfl
        omega
  have hguard : ∀ (o : Bool) (p : Fin (P + 1)) (v u : Fin V), a (pgReachVar pl v) = true →
      (∀ x ∈ pgEdgeGuard pl o v u, x.eval a = false) → (G.prio v).val ≤ p.val →
      (G.prio u).val ≤ p.val → ∀ x ∈ pgOrderGuard pl o p v u, x.eval a = false := by
    intro o p v u hr hg' hv hu x hx
    simp only [pgOrderGuard, List.mem_append, List.mem_cons] at hx
    rcases hx with ((rfl | hx) | hx) | hx
    · rw [pgNeg_eval, hr]; rfl
    · exact hg' x hx
    · exact hhigh v p hv x hx
    · exact hhigh u p hu x hx
  refine plWins_of_cycles G pl σ v₀ hvalid ?_
  intro stem cyc w h1 h2 h3
  refine pg_order_cycle (G := G) (E := plSub G pl σ) (bad := pgBad pl)
    (reach := fun v => a (pgReachVar pl v)) (ge := fun p v u => a (pgGeVar pl p v u))
    (gt := fun p v u => a (pgGtVar pl p v u)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ h1 h2 h3
  · intro v u hr he
    obtain ⟨o, ho⟩ := pg_guard_false hs pl hch he
    have hc := pg_concl (hp _ (pg_mem_player_reachStep pl o v₀ v u)) (by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · rw [pgNeg_eval, hr]; rfl
      · exact ho x hx)
    rw [pgPos_eval] at hc
    exact hc
  · intro p v u hpb hr he hv hu
    obtain ⟨o, ho⟩ := pg_guard_false hs pl hch he
    have hc := pg_concl (hp _ (pg_mem_player_order pl v₀ p hpb
      (List.mem_append_left _ (pg_mem_edge_ge pl o p v u)))) (hguard o p v u hr ho hv hu)
    rw [pgPos_eval] at hc
    exact hc
  · intro p v u hpb hr he hv hu
    obtain ⟨o, ho⟩ := pg_guard_false hs pl hch he
    have hpv : a (pgPrVar v p) = true := (pg_pr_iff hg v p).mpr hv
    have hc := pg_concl (hp _ (pg_mem_player_order pl v₀ p hpb
      (List.mem_append_left _ (pg_mem_edge_gt pl o p v u)))) (by
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hguard o p v u hr ho (by rw [← hv]) hu x hx
        · rw [List.mem_singleton.mp hx, pgNeg_eval, hpv]; rfl)
    rw [pgPos_eval] at hc
    exact hc
  · intro p v hpb
    have hc := hp _ (pg_mem_player_order pl v₀ p hpb (List.mem_append_right _ (pg_mem_irr pl p v)))
    simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, pgNeg_eval] at hc
    cases h : a (pgGtVar pl p v v) with
    | false => rfl
    | true => rw [h] at hc; cases hc
  · intro p v u w' hpb h₁ h₂
    have hc := pg_concl (c := [pgNeg (pgGeVar pl p v u), pgNeg (pgGeVar pl p u w')])
      (hp _ (pg_mem_player_order pl v₀ p hpb (List.mem_append_right _ (pg_mem_ge_trans pl p v u w'))))
      (by
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · rw [pgNeg_eval]; rw [h₁]; rfl
        · rw [pgNeg_eval]; rw [h₂]; rfl)
    rw [pgPos_eval] at hc
    exact hc
  · intro p v u w' hpb h₁ h₂
    have hc := pg_concl (c := [pgNeg (pgGtVar pl p v u), pgNeg (pgGeVar pl p u w')])
      (hp _ (pg_mem_player_order pl v₀ p hpb (List.mem_append_right _ (pg_mem_gt_comp pl p v u w'))))
      (by
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · rw [pgNeg_eval]; rw [h₁]; rfl
        · rw [pgNeg_eval]; rw [h₂]; rfl)
    rw [pgPos_eval] at hc
    exact hc
  · have hc := hp _ (pg_mem_player_reach0 pl v₀)
    simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, pgPos_eval] at hc
    exact hc


/-! ## Section 5: Unsatisfiability and Polynomial Size -/

/-- **`PG(n, k)` is unsatisfiable (`pgCNF_unsat`):** no assignment describes a parity game with
`V` vertices and priorities `0, ..., P` on which both players have order-certified positional
winning strategies from `v₀`. The proof extracts the game and both strategies, certifies both
as winning (`pgPlayer_sound`), and applies `evenWinsFrom_not_oddWinsFrom`. -/
theorem pgCNF_unsat (V P : Nat) (v₀ : Fin V) : CNF.Unsatisfiable (pgCNF V P v₀) := by
  intro a
  cases h : CNF.eval (pgCNF V P v₀) a with
  | false => rfl
  | true =>
      exfalso
      have hall := (CNF.eval_eq_true_iff _ a).mp h
      have hg : ∀ c ∈ pgGameClauses V P, Clause.eval c a = true :=
        fun c hc => hall c (List.mem_append_left _ (List.mem_append_left _ hc))
      have h0 := pgPlayer_sound hg (pl := false) (v₀ := v₀)
        (fun c hc => hall c (List.mem_append_left _ (List.mem_append_right _ hc)))
      have h1 := pgPlayer_sound hg (pl := true) (v₀ := v₀)
        (fun c hc => hall c (List.mem_append_right _ hc))
      exact evenWinsFrom_not_oddWinsFrom _ v₀ ⟨h0, h1⟩

/-- **Fixed-game disjointness (`pgDisjointCNF_unsat`):** for every finite parity game `G` and
vertex `v₀`, `pgDisjointCNF G v₀` is unsatisfiable (a substitution instance of `pgCNF_unsat`). -/
theorem pgDisjointCNF_unsat {V P : Nat} (G : ParityGame V P) (v₀ : Fin V) :
    CNF.Unsatisfiable (pgDisjointCNF G v₀) :=
  cnfSubst_unsat (pgCNF_unsat V P v₀) (gameSubst G)

/-- Extensionality for parity games. -/
theorem pg_parityGame_ext {V P : Nat} {G G' : ParityGame V P} (ho : ∀ v, G.owner v = G'.owner v)
    (hp : ∀ v, G.prio v = G'.prio v) (ha : ∀ v u, G.adj v u = G'.adj v u) : G = G' := by
  cases G; cases G'
  simp only [ParityGame.mk.injEq]
  exact ⟨funext ho, funext hp, funext fun v => funext (ha v)⟩

/-- Extracting the game from an assignment pulled back along `gameSubst G` returns `G`. -/
theorem pgExtract_gameSubst {V P : Nat} (G : ParityGame V P) (a : Assignment (pgNumVars V P))
    (hs : ∀ v : Fin V, ∃ u : Fin V, pullback (gameSubst G) a (pgAdjVar v u) = true) :
    pgExtract (pullback (gameSubst G) a) hs = G := by
  refine pg_parityGame_ext (fun v => pullback_gameSubst_own G a v) (fun v => ?_)
    (fun v u => pullback_gameSubst_adj G a v u)
  show pgFirst (fun q => pullback (gameSubst G) a (pgPrVar v q)) (pgP0 P) = G.prio v
  have h := pgFirst_spec (t := fun q => pullback (gameSubst G) a (pgPrVar v q)) (pgP0 P)
    ⟨G.prio v, by rw [pullback_gameSubst_pr]; exact decide_eq_true rfl⟩
  rw [pullback_gameSubst_pr] at h
  exact (of_decide_eq_true h).symm

/-- **Fixed-game soundness (`pgWinCNFOf_sound`):** every satisfying assignment of
`pgWinCNFOf G pl v₀` certifies that player `pl` wins `G` from `v₀`. -/
theorem pgWinCNFOf_sound {V P : Nat} (G : ParityGame V P) (pl : Bool) (v₀ : Fin V)
    (a : Assignment (pgNumVars V P)) (h : CNF.eval (pgWinCNFOf G pl v₀) a = true) :
    PlWins G pl v₀ := by
  rw [pgWinCNFOf, cnfSubst_eval] at h
  have hall := (CNF.eval_eq_true_iff _ _).mp h
  have hg : ∀ c ∈ pgGameClauses V P, Clause.eval c (pullback (gameSubst G) a) = true :=
    fun c hc => hall c (List.mem_append_left _ hc)
  have hw := pgPlayer_sound hg (pl := pl) (v₀ := v₀) (fun c hc => hall c (List.mem_append_right _ hc))
  rw [pgExtract_gameSubst G a (pg_succ_of_game hg)] at hw
  exact hw

/-- **Determinacy principle (`pgDeterminacyCNF_unsat`):** the claim that the Zielonka loser of
`v₀` has an order-certified winning strategy from `v₀` is unsatisfiable, by positional
determinacy (`zielonkaSolve_spec`) and disjointness of winning regions. -/
theorem pgDeterminacyCNF_unsat {V P : Nat} (G : ParityGame V P) (v₀ : Fin V) :
    CNF.Unsatisfiable (pgDeterminacyCNF G v₀) := by
  intro a
  cases h : CNF.eval (pgDeterminacyCNF G v₀) a with
  | false => rfl
  | true =>
      exfalso
      have hw := pgWinCNFOf_sound G _ v₀ a h
      obtain ⟨hE, hO, hpart⟩ := zielonkaSolve_spec G v₀
      cases hz : (zielonkaSolve G).winEven v₀ with
      | true =>
          rw [hz] at hw
          exact evenWinsFrom_not_oddWinsFrom G v₀ ⟨hE.mp hz, hw⟩
      | false =>
          rw [hz] at hw
          have hodd : (zielonkaSolve G).winOdd v₀ = true := by rw [hpart, hz]; rfl
          exact evenWinsFrom_not_oddWinsFrom G v₀ ⟨hw, hO.mp hodd⟩

/-- Length bound for `List.flatMap` with uniformly bounded pieces. -/
theorem pg_length_flatMap_le {α β : Type} :
    ∀ (l : List α) (f : α → List β) (B : Nat), (∀ x ∈ l, (f x).length ≤ B) →
      (l.flatMap f).length ≤ l.length * B
  | [], _, _, _ => by simp
  | x :: xs, f, B, h => by
      rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
      have h1 := h x List.mem_cons_self
      have h2 := pg_length_flatMap_le xs f B (fun y hy => h y (List.mem_cons_of_mem _ hy))
      omega

/-- Length bound for `flatMap` over `List.finRange V`. -/
theorem pg_len_flatMap_fin {β : Type} {V : Nat} {f : Fin V → List β} {B : Nat}
    (h : ∀ v, (f v).length ≤ B) : ((List.finRange V).flatMap f).length ≤ V * B := by
  have h' := pg_length_flatMap_le (List.finRange V) f B (fun v _ => h v)
  rwa [List.length_finRange] at h'

/-- Explicit clause-count bound for the game-structure clauses. -/
def pgGameSizeBound (V P : Nat) : Nat := V + V + V * ((P + 1) * ((P + 1) * 1))

/-- Explicit clause-count bound for the witness clauses of one player. -/
def pgPlayerSizeBound (V P : Nat) : Nat :=
  V + V * V + (1 + V * (V * 2)) + (P + 1) * (V * (V * (2 * 2)) + V * (1 + V * (1 + V * 2)))

/-- Clause count of the game-structure clauses. -/
theorem pgGameClauses_length_le (V P : Nat) : (pgGameClauses V P).length ≤ pgGameSizeBound V P := by
  unfold pgGameClauses pgGameSizeBound
  simp only [List.length_append, List.length_map, List.length_finRange]
  have h : ((List.finRange V).flatMap fun v => (List.finRange (P + 1)).flatMap fun q =>
      (List.finRange (P + 1)).flatMap fun q' =>
        if q.val < q'.val then [[pgNeg (pgPrVar v q), pgNeg (pgPrVar v q')]] else []).length ≤
      V * ((P + 1) * ((P + 1) * 1)) := by
    refine pg_len_flatMap_fin (fun v => ?_)
    refine pg_len_flatMap_fin (fun q => ?_)
    refine pg_len_flatMap_fin (fun q' => ?_)
    split <;> simp
  omega

/-- Clause count of the order-edge clauses at one priority. -/
theorem pgOrderEdgeClauses_length_le (V P : Nat) (pl : Bool) (p : Fin (P + 1)) :
    (pgOrderEdgeClauses V P pl p).length ≤ V * (V * (2 * 2)) := by
  unfold pgOrderEdgeClauses
  refine pg_len_flatMap_fin (fun v => ?_)
  refine pg_len_flatMap_fin (fun u => ?_)
  exact pg_length_flatMap_le [false, true] _ 2 (fun o _ => by simp)

/-- Clause count of the order-closure clauses at one priority. -/
theorem pgOrderClosureClauses_length_le (V P : Nat) (pl : Bool) (p : Fin (P + 1)) :
    (pgOrderClosureClauses V P pl p).length ≤ V * (1 + V * (1 + V * 2)) := by
  unfold pgOrderClosureClauses
  refine pg_len_flatMap_fin (fun v => ?_)
  rw [List.length_cons, Nat.add_comm 1]
  refine Nat.succ_le_succ (pg_len_flatMap_fin (fun u => ?_))
  rw [List.length_cons, Nat.add_comm 1]
  refine Nat.succ_le_succ (pg_len_flatMap_fin (fun w => ?_))
  simp

/-- Clause count of the witness clauses of one player. -/
theorem pgPlayerClauses_length_le (V P : Nat) (pl : Bool) (v₀ : Fin V) :
    (pgPlayerClauses V P pl v₀).length ≤ pgPlayerSizeBound V P := by
  have hch : (pgChoiceClauses V P pl).length = V := by
    simp only [pgChoiceClauses, List.length_map, List.length_finRange]
  have hle : (pgLegalClauses V P pl).length ≤ V * V := by
    unfold pgLegalClauses
    refine pg_len_flatMap_fin (fun v => ?_)
    simp
  have hre : (pgReachClauses V P pl v₀).length ≤ 1 + V * (V * 2) := by
    unfold pgReachClauses
    rw [List.length_cons, Nat.add_comm _ 1]
    refine Nat.add_le_add_left (pg_len_flatMap_fin (fun v => ?_)) 1
    refine pg_len_flatMap_fin (fun u => ?_)
    simp
  have hor : (pgOrderClauses V P pl).length ≤
      (P + 1) * (V * (V * (2 * 2)) + V * (1 + V * (1 + V * 2))) := by
    unfold pgOrderClauses
    refine pg_len_flatMap_fin (fun p => ?_)
    by_cases hp : p.val % 2 = pgBad pl
    · simp only [hp, ↓reduceIte, List.length_append]
      exact Nat.add_le_add (pgOrderEdgeClauses_length_le V P pl p)
        (pgOrderClosureClauses_length_le V P pl p)
    · simp only [hp, ↓reduceIte, List.length_nil]; exact Nat.zero_le _
  unfold pgPlayerClauses pgPlayerSizeBound
  simp only [List.length_append]
  omega

/-- **Polynomial size of `PG(n, k)` (`pgCNF_size`):** `pgCNF V P v₀` has exactly
`11 * (P + 1) * V * V` variables and at most `pgGameSizeBound V P + 2 * pgPlayerSizeBound V P`
clauses, an explicit polynomial of degree `3` in `V` and `2` in `P + 1` (`O(|V| · |V|² · k)` for
the order witnesses plus `O(|V| · k²)` for one-hot priorities). The same bounds hold for every
fixed game `G`. -/
theorem pgCNF_size (V P : Nat) (v₀ : Fin V) :
    pgNumVars V P = 11 * (P + 1) * V * V ∧
    (pgCNF V P v₀).length ≤ pgGameSizeBound V P + 2 * pgPlayerSizeBound V P := by
  refine ⟨rfl, ?_⟩
  unfold pgCNF
  simp only [List.length_append]
  have h1 := pgGameClauses_length_le V P
  have h2 := pgPlayerClauses_length_le V P false v₀
  have h3 := pgPlayerClauses_length_le V P true v₀
  omega

/-- The fixed-game formulas obey the same polynomial size bound. -/
theorem pgDisjointCNF_size {V P : Nat} (G : ParityGame V P) (v₀ : Fin V) :
    (pgDisjointCNF G v₀).length ≤ pgGameSizeBound V P + 2 * pgPlayerSizeBound V P :=
  Nat.le_trans (cnfSubst_length_le _ _) (pgCNF_size V P v₀).2


/-! ### Clause-family decomposition -/

/-- Shapes of the game-structure clauses. -/
theorem mem_pgGameClauses_cases {V P : Nat} {c : Clause (pgNumVars V P)} (h : c ∈ pgGameClauses V P) :
    (∃ v : Fin V, c = (List.finRange V).map fun u => pgPos (pgAdjVar v u)) ∨
    (∃ v : Fin V, c = (List.finRange (P + 1)).map fun q => pgPos (pgPrVar v q)) ∨
    (∃ (v : Fin V) (q q' : Fin (P + 1)), q.val < q'.val ∧
      c = [pgNeg (pgPrVar v q), pgNeg (pgPrVar v q')]) := by
  unfold pgGameClauses at h
  rcases List.mem_append.mp h with h | h
  · rcases List.mem_append.mp h with h | h
    · obtain ⟨v, _, rfl⟩ := List.mem_map.mp h; exact Or.inl ⟨v, rfl⟩
    · obtain ⟨v, _, rfl⟩ := List.mem_map.mp h; exact Or.inr (Or.inl ⟨v, rfl⟩)
  · obtain ⟨v, _, h⟩ := List.mem_flatMap.mp h
    obtain ⟨q, _, h⟩ := List.mem_flatMap.mp h
    obtain ⟨q', _, h⟩ := List.mem_flatMap.mp h
    by_cases hlt : q.val < q'.val
    · simp only [hlt, ↓reduceIte, List.mem_singleton] at h
      exact Or.inr (Or.inr ⟨v, q, q', hlt, h⟩)
    · simp only [hlt, ↓reduceIte, List.not_mem_nil] at h

/-- Shapes of the order clauses of one priority. -/
def OrderShape {V P : Nat} (pl : Bool) (p : Fin (P + 1)) (c : Clause (pgNumVars V P)) : Prop :=
  (∃ (o : Bool) (v u : Fin V), c = pgOrderGuard pl o p v u ++ [pgPos (pgGeVar pl p v u)] ∨
      c = (pgOrderGuard pl o p v u ++ [pgNeg (pgPrVar v p)]) ++ [pgPos (pgGtVar pl p v u)]) ∨
  (∃ v : Fin V, c = [pgNeg (pgGtVar pl p v v)]) ∨
  (∃ v u : Fin V, c = [pgNeg (pgGtVar pl p v u), pgPos (pgGeVar pl p v u)]) ∨
  (∃ v u w : Fin V,
    c = [pgNeg (pgGeVar pl p v u), pgNeg (pgGeVar pl p u w), pgPos (pgGeVar pl p v w)] ∨
    c = [pgNeg (pgGtVar pl p v u), pgNeg (pgGeVar pl p u w), pgPos (pgGtVar pl p v w)])

/-- Shapes of the witness clauses of one player. -/
theorem mem_pgPlayerClauses_cases {V P : Nat} {pl : Bool} {v₀ : Fin V} {c : Clause (pgNumVars V P)}
    (h : c ∈ pgPlayerClauses V P pl v₀) :
    (∃ v : Fin V, c = (List.finRange V).map fun u => pgPos (pgChVar pl v u)) ∨
    (∃ v u : Fin V, c = [pgNeg (pgChVar pl v u), pgPos (pgAdjVar v u)]) ∨
    c = [pgPos (pgReachVar pl v₀)] ∨
    (∃ (o : Bool) (v u : Fin V),
      c = (pgNeg (pgReachVar pl v) :: pgEdgeGuard pl o v u) ++ [pgPos (pgReachVar pl u)]) ∨
    (∃ p : Fin (P + 1), p.val % 2 = pgBad pl ∧ OrderShape pl p c) := by
  unfold pgPlayerClauses at h
  rcases List.mem_append.mp h with h | h
  · rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · obtain ⟨v, _, rfl⟩ := List.mem_map.mp h; exact Or.inl ⟨v, rfl⟩
      · obtain ⟨v, _, h⟩ := List.mem_flatMap.mp h
        obtain ⟨u, _, rfl⟩ := List.mem_map.mp h
        exact Or.inr (Or.inl ⟨v, u, rfl⟩)
    · unfold pgReachClauses at h
      rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr (Or.inr (Or.inl rfl))
      · obtain ⟨v, _, h⟩ := List.mem_flatMap.mp h
        obtain ⟨u, _, h⟩ := List.mem_flatMap.mp h
        obtain ⟨o, _, rfl⟩ := List.mem_map.mp h
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨o, v, u, rfl⟩)))
  · unfold pgOrderClauses at h
    obtain ⟨p, _, h⟩ := List.mem_flatMap.mp h
    by_cases hp : p.val % 2 = pgBad pl
    · simp only [hp, ↓reduceIte] at h
      refine Or.inr (Or.inr (Or.inr (Or.inr ⟨p, hp, ?_⟩)))
      rcases List.mem_append.mp h with h | h
      · unfold pgOrderEdgeClauses at h
        obtain ⟨v, _, h⟩ := List.mem_flatMap.mp h
        obtain ⟨u, _, h⟩ := List.mem_flatMap.mp h
        obtain ⟨o, _, h⟩ := List.mem_flatMap.mp h
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        exact Or.inl ⟨o, v, u, h⟩
      · unfold pgOrderClosureClauses at h
        obtain ⟨v, _, h⟩ := List.mem_flatMap.mp h
        rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr (Or.inl ⟨v, rfl⟩)
        obtain ⟨u, _, h⟩ := List.mem_flatMap.mp h
        rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr (Or.inr (Or.inl ⟨v, u, rfl⟩))
        obtain ⟨w, _, h⟩ := List.mem_flatMap.mp h
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        exact Or.inr (Or.inr (Or.inr ⟨v, u, w, h⟩))
    · simp only [hp, ↓reduceIte, List.not_mem_nil] at h


/-! ## Section 6: Completeness of Order Witnesses -/

/-- Witness kinds are below the game-structure kinds. -/
theorem pg_plOff_lt_eight (pl : Bool) {j : Nat} (hj : j < 4) : plOff pl + j < 8 := by
  cases pl <;> simp only [plOff, Bool.false_eq_true, ↓reduceIte] <;> omega

/-- Pulled-back value of a witness variable under `gameSubst G`. -/
theorem pullback_gameSubst_wit {V P : Nat} (G : ParityGame V P) (a : Assignment (pgNumVars V P))
    (x : Fin (pgNumVars V P)) (hk : pgKindOf x < 8) : pullback (gameSubst G) a x = a x := by
  have h8 : pgKindOf x ≠ 8 := by omega
  have h9 : pgKindOf x ≠ 9 := by omega
  have h10 : pgKindOf x ≠ 10 := by omega
  simp only [pullback, gameSubst, h8, h9, h10, ↓reduceIte, SubstVal.eval, pgPos_eval]

/-- A clause `g ++ [l]` holds whenever `l` holds as soon as every literal of `g` fails. -/
theorem pg_clause_true_of_impl {n : Nat} {c : Clause n} {l : Lit n} {a : Assignment n}
    (h : (∀ x ∈ c, x.eval a = false) → l.eval a = true) : Clause.eval (c ++ [l]) a = true := by
  by_cases hc : ∃ x ∈ c, x.eval a = true
  · obtain ⟨x, hx, hxe⟩ := hc
    exact (Clause.eval_eq_true_iff _ a).mpr ⟨x, List.mem_append_left _ hx, hxe⟩
  · have hall : ∀ x ∈ c, x.eval a = false := fun x hx => by
      cases hxe : x.eval a with
      | false => rfl
      | true => exact absurd ⟨x, hx, hxe⟩ hc
    exact (Clause.eval_eq_true_iff _ a).mpr ⟨l, List.mem_append_right _ (List.mem_singleton_self _), h hall⟩

/-- Unpacking a positional win into a strategy whose reachable cycles avoid the losing parity. -/
theorem plWins_unpack {V P : Nat} {G : ParityGame V P} {pl : Bool} {v₀ : Fin V} (h : PlWins G pl v₀) :
    ∃ σ : Fin V → Fin V, (∀ v, G.owner v = pl → G.adj v (σ v) = true) ∧
      ∀ (stem cyc : List (Fin V)) (w : Fin V), IsWalk (plSub G pl σ) stem v₀ w → cyc ≠ [] →
        IsWalk (plSub G pl σ) cyc w w → maxPrioList G cyc % 2 ≠ pgBad pl := by
  cases pl with
  | false =>
      obtain ⟨σ, hv, hc⟩ := h
      exact ⟨σ, hv, fun stem cyc w h1 h2 h3 => by
        have := hc stem cyc w h1 h2 h3; simp only [pgBad, Bool.false_eq_true, ↓reduceIte]; omega⟩
  | true =>
      obtain ⟨σ, hv, hc⟩ := h
      exact ⟨σ, hv, fun stem cyc w h1 h2 h3 => by
        have := hc stem cyc w h1 h2 h3; simp only [pgBad, ↓reduceIte]; omega⟩

section Completeness

open Classical

variable {V P : Nat} (G : ParityGame V P) (pl : Bool) (σ : Fin V → Fin V) (v₀ : Fin V)

/-- The strategy `σ` on `pl`-vertices, completed by an arbitrary legal move elsewhere. -/
def pgTotalStrat (v : Fin V) : Fin V := if G.owner v = pl then σ v else pgFirst (G.adj v) v

/-- Vertices reachable from `v₀` in the strategy subgraph. -/
def pgReachSet (v : Fin V) : Prop := ∃ stem : List (Fin V), IsWalk (plSub G pl σ) stem v₀ v

/-- Region edges between vertices of priority `≤ p`. -/
noncomputable def pgEdgeP (p : Nat) (v u : Fin V) : Bool :=
  decide (pgReachSet G pl σ v₀ v ∧ plSub G pl σ v u = true ∧ (G.prio v).val ≤ p ∧ (G.prio u).val ≤ p)

/-- Canonical weak order: a nonempty region path inside priorities `≤ p`. -/
def pgGeRel (p : Nat) (v u : Fin V) : Prop :=
  ∃ l : List (Fin V), l ≠ [] ∧ IsWalk (pgEdgeP G pl σ v₀ p) l v u

/-- Canonical strict order: a region path inside priorities `≤ p` leaving a priority-`p` vertex. -/
def pgGtRel (p : Nat) (v u : Fin V) : Prop :=
  ∃ (x y : Fin V) (l₁ l₂ : List (Fin V)), IsWalk (pgEdgeP G pl σ v₀ p) l₁ v x ∧
    (G.prio x).val = p ∧ pgEdgeP G pl σ v₀ p x y = true ∧ IsWalk (pgEdgeP G pl σ v₀ p) l₂ y u

/-- **Canonical witness assignment** built from a positional strategy `σ` of player `pl`. -/
noncomputable def pgWitnessAssign : Assignment (pgNumVars V P) := fun x =>
  if pgKindOf x = plOff pl + 0 then decide (pgUOf x = pgTotalStrat G pl σ (pgVOf x))
  else if pgKindOf x = plOff pl + 1 then decide (pgReachSet G pl σ v₀ (pgVOf x))
  else if pgKindOf x = plOff pl + 2 then decide (pgGeRel G pl σ v₀ (pgPOf x).val (pgVOf x) (pgUOf x))
  else if pgKindOf x = plOff pl + 3 then decide (pgGtRel G pl σ v₀ (pgPOf x).val (pgVOf x) (pgUOf x))
  else false

/-- Choice variables are witness variables. -/
theorem pgKindOf_ch_lt8 (pl : Bool) (v u : Fin V) : pgKindOf (pgChVar (P := P) pl v u) < 8 := by
  rw [pgChVar, pgKindOf_pgVar]; exact pg_plOff_lt_eight pl (by decide)

/-- Region variables are witness variables. -/
theorem pgKindOf_reach_lt8 (pl : Bool) (v : Fin V) : pgKindOf (pgReachVar (P := P) pl v) < 8 := by
  rw [pgReachVar, pgKindOf_pgVar]; exact pg_plOff_lt_eight pl (by decide)

/-- Weak order variables are witness variables. -/
theorem pgKindOf_ge_lt8 (pl : Bool) (p : Fin (P + 1)) (v u : Fin V) : pgKindOf (pgGeVar pl p v u) < 8 := by
  rw [pgGeVar, pgKindOf_pgVar]; exact pg_plOff_lt_eight pl (by decide)

/-- Strict order variables are witness variables. -/
theorem pgKindOf_gt_lt8 (pl : Bool) (p : Fin (P + 1)) (v u : Fin V) : pgKindOf (pgGtVar pl p v u) < 8 := by
  rw [pgGtVar, pgKindOf_pgVar]; exact pg_plOff_lt_eight pl (by decide)

/-- Value of the canonical assignment on choice variables. -/
theorem pgWitnessAssign_ch (v u : Fin V) :
    pgWitnessAssign G pl σ v₀ (pgChVar pl v u) = decide (u = pgTotalStrat G pl σ v) := by
  unfold pgWitnessAssign
  rw [pgChVar, pgKindOf_pgVar, pgVOf_pgVar, pgUOf_pgVar, ite_eq_left_of_eq_true _ _ (eq_self _)]

/-- Value of the canonical assignment on region variables. -/
theorem pgWitnessAssign_reach (v : Fin V) :
    pgWitnessAssign G pl σ v₀ (pgReachVar pl v) = decide (pgReachSet G pl σ v₀ v) := by
  have h0 : plOff pl + 1 ≠ plOff pl + 0 := by omega
  unfold pgWitnessAssign
  rw [pgReachVar, pgKindOf_pgVar, pgVOf_pgVar, ite_eq_right_of_eq_false _ _ (eq_false h0),
    ite_eq_left_of_eq_true _ _ (eq_self _)]

/-- Value of the canonical assignment on weak order variables. -/
theorem pgWitnessAssign_ge (p : Fin (P + 1)) (v u : Fin V) :
    pgWitnessAssign G pl σ v₀ (pgGeVar pl p v u) = decide (pgGeRel G pl σ v₀ p.val v u) := by
  have h0 : plOff pl + 2 ≠ plOff pl + 0 := by omega
  have h1 : plOff pl + 2 ≠ plOff pl + 1 := by omega
  unfold pgWitnessAssign
  rw [pgGeVar, pgKindOf_pgVar, pgVOf_pgVar, pgUOf_pgVar, pgPOf_pgVar, ite_eq_right_of_eq_false _ _ (eq_false h0),
    ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_left_of_eq_true _ _ (eq_self _)]

/-- Value of the canonical assignment on strict order variables. -/
theorem pgWitnessAssign_gt (p : Fin (P + 1)) (v u : Fin V) :
    pgWitnessAssign G pl σ v₀ (pgGtVar pl p v u) = decide (pgGtRel G pl σ v₀ p.val v u) := by
  have h0 : plOff pl + 3 ≠ plOff pl + 0 := by omega
  have h1 : plOff pl + 3 ≠ plOff pl + 1 := by omega
  have h2 : plOff pl + 3 ≠ plOff pl + 2 := by omega
  unfold pgWitnessAssign
  rw [pgGtVar, pgKindOf_pgVar, pgVOf_pgVar, pgUOf_pgVar, pgPOf_pgVar, ite_eq_right_of_eq_false _ _ (eq_false h0),
    ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h2),
    ite_eq_left_of_eq_true _ _ (eq_self _)]

/-- Pulled-back canonical values on choice variables. -/
theorem pgWB_ch (v u : Fin V) :
    pullback (gameSubst G) (pgWitnessAssign G pl σ v₀) (pgChVar pl v u) =
      decide (u = pgTotalStrat G pl σ v) := by
  rw [pullback_gameSubst_wit _ _ _ (pgKindOf_ch_lt8 pl v u), pgWitnessAssign_ch]

/-- Pulled-back canonical values on region variables. -/
theorem pgWB_reach (v : Fin V) :
    pullback (gameSubst G) (pgWitnessAssign G pl σ v₀) (pgReachVar pl v) =
      decide (pgReachSet G pl σ v₀ v) := by
  rw [pullback_gameSubst_wit _ _ _ (pgKindOf_reach_lt8 pl v), pgWitnessAssign_reach]

/-- Pulled-back canonical values on weak order variables. -/
theorem pgWB_ge (p : Fin (P + 1)) (v u : Fin V) :
    pullback (gameSubst G) (pgWitnessAssign G pl σ v₀) (pgGeVar pl p v u) =
      decide (pgGeRel G pl σ v₀ p.val v u) := by
  rw [pullback_gameSubst_wit _ _ _ (pgKindOf_ge_lt8 pl p v u), pgWitnessAssign_ge]

/-- Pulled-back canonical values on strict order variables. -/
theorem pgWB_gt (p : Fin (P + 1)) (v u : Fin V) :
    pullback (gameSubst G) (pgWitnessAssign G pl σ v₀) (pgGtVar pl p v u) =
      decide (pgGtRel G pl σ v₀ p.val v u) := by
  rw [pullback_gameSubst_wit _ _ _ (pgKindOf_gt_lt8 pl p v u), pgWitnessAssign_gt]

/-- The completed strategy induces the same strategy subgraph. -/
theorem plSub_totalStrat (v u : Fin V) : plSub G pl (pgTotalStrat G pl σ) v u = plSub G pl σ v u := by
  unfold plSub pgTotalStrat
  by_cases h : G.owner v = pl
  · simp only [h, beq_self_eq_true, ↓reduceIte]
  · have hb : (G.owner v == pl) = false := beq_eq_false_iff_ne.mpr h
    simp only [hb, Bool.false_eq_true, ↓reduceIte]

/-- Falsified edge guards certify a strategy-subgraph edge. -/
theorem pgWB_guard (o : Bool) (v u : Fin V)
    (hg : ∀ x ∈ pgEdgeGuard pl o v u, x.eval (pullback (gameSubst G) (pgWitnessAssign G pl σ v₀)) = false) :
    plSub G pl σ v u = true := by
  cases o with
  | true =>
      have h1 := hg _ List.mem_cons_self
      have h2 := hg _ (List.mem_cons_of_mem _ List.mem_cons_self)
      rw [pg_lit_eval, pullback_gameSubst_own] at h1
      rw [pgNeg_eval, pgWB_ch] at h2
      have ho : G.owner v = pl := by cases hgo : G.owner v <;> cases pl <;> simp_all
      have hu : u = pgTotalStrat G pl σ v := by simpa using h2
      unfold plSub
      rw [beq_iff_eq.mpr ho, hu]
      simp [pgTotalStrat, ho]
  | false =>
      have h1 := hg _ List.mem_cons_self
      have h2 := hg _ (List.mem_cons_of_mem _ List.mem_cons_self)
      rw [pg_lit_eval, pullback_gameSubst_own] at h1
      rw [pgNeg_eval, pullback_gameSubst_adj] at h2
      have hb : (G.owner v == pl) = false := h1
      unfold plSub
      rw [hb]
      simpa using h2

/-- Falsified high-priority literals certify `prio v ≤ p`. -/
theorem pgWB_high (v : Fin V) (p : Fin (P + 1))
    (hg : ∀ x ∈ pgHighPr v p, x.eval (pullback (gameSubst G) (pgWitnessAssign G pl σ v₀)) = false) :
    (G.prio v).val ≤ p.val := by
  refine Nat.le_of_not_lt fun hlt => ?_
  have hmem : pgPos (pgPrVar v (G.prio v)) ∈ pgHighPr v p :=
    List.mem_map.mpr ⟨G.prio v, List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true hlt⟩, rfl⟩
  have h := hg _ hmem
  rw [pgPos_eval, pullback_gameSubst_pr] at h
  simp at h

/-- Region edges are strategy-subgraph edges. -/
theorem pgEdgeP_sub (p : Nat) (v u : Fin V) (h : pgEdgeP G pl σ v₀ p v u = true) :
    plSub G pl σ v u = true := (of_decide_eq_true h).2.1

/-- Region-path vertices have priority `≤ p`. -/
theorem pgEdgeP_walk_prio (p : Nat) :
    ∀ {l : List (Fin V)} {a b : Fin V}, IsWalk (pgEdgeP G pl σ v₀ p) l a b → ∀ z ∈ l, (G.prio z).val ≤ p
  | [], _, _, _, _, hz => absurd hz List.not_mem_nil
  | y :: ys, a, b, ⟨he, hw⟩, z, hz => by
      rcases List.mem_cons.mp hz with rfl | hz
      · exact (of_decide_eq_true he).2.2.2
      · exact pgEdgeP_walk_prio p hw z hz

/-- A list whose priorities are bounded by `M` has maximal priority `≤ M`. -/
theorem pg_maxPrioList_le_of_all {M : Nat} :
    ∀ {l : List (Fin V)}, (∀ z ∈ l, (G.prio z).val ≤ M) → maxPrioList G l ≤ M
  | [], _ => Nat.zero_le _
  | z :: zs, h => Nat.max_le.mpr ⟨h z List.mem_cons_self,
      pg_maxPrioList_le_of_all (fun w hw => h w (List.mem_cons_of_mem _ hw))⟩

/-- Irreflexivity of the canonical strict order, from the winning condition. -/
theorem pgGtRel_irrefl
    (hwin : ∀ (stem cyc : List (Fin V)) (w : Fin V), IsWalk (plSub G pl σ) stem v₀ w → cyc ≠ [] →
      IsWalk (plSub G pl σ) cyc w w → maxPrioList G cyc % 2 ≠ pgBad pl)
    (p : Fin (P + 1)) (hp : p.val % 2 = pgBad pl) (v : Fin V) : ¬ pgGtRel G pl σ v₀ p.val v v := by
  rintro ⟨x, y, l₁, l₂, h1, hx, hxy, h2⟩
  let E := pgEdgeP G pl σ v₀ p.val
  have hcyc : IsWalk E (y :: (l₂ ++ l₁)) x x := ⟨hxy, IsWalk.append h2 h1⟩
  have hR : pgReachSet G pl σ v₀ x := (of_decide_eq_true hxy).1
  obtain ⟨stem, hstem⟩ := hR
  have hsub : ∀ a b, E a b = true → plSub G pl σ a b = true := pgEdgeP_sub G pl σ v₀ p.val
  have hcyc' := IsWalk.mono hsub hcyc
  have hne : y :: (l₂ ++ l₁) ≠ [] := List.cons_ne_nil _ _
  have hmax : maxPrioList G (y :: (l₂ ++ l₁)) = p.val := by
    refine Nat.le_antisymm ?_ ?_
    · exact pg_maxPrioList_le_of_all G (pgEdgeP_walk_prio G pl σ v₀ p.val hcyc)
    · rw [← hx]; exact pg_le_maxPrioList G (pg_walk_end_mem hne hcyc)
  exact hwin stem _ x hstem hne hcyc' (by rw [hmax]; exact hp)

end Completeness

/-- **Completeness of order witnesses (`pgWinCNFOf_complete`):** if player `pl` has a positional
winning strategy from `v₀` in `G`, then `pgWinCNFOf G pl v₀` is satisfiable (by the canonical
witness built from reachability inside each priority band). -/
theorem pgWinCNFOf_complete {V P : Nat} (G : ParityGame V P) (pl : Bool) (v₀ : Fin V)
    (h : PlWins G pl v₀) : ∃ a : Assignment (pgNumVars V P), CNF.eval (pgWinCNFOf G pl v₀) a = true := by
  classical
  obtain ⟨σ, hvalid, hwin⟩ := plWins_unpack h
  refine ⟨pgWitnessAssign G pl σ v₀, ?_⟩
  rw [pgWinCNFOf, cnfSubst_eval]
  refine (CNF.eval_eq_true_iff _ _).mpr fun c hc => ?_
  show Clause.eval c (pullback (gameSubst G) (pgWitnessAssign G pl σ v₀)) = true
  have hR0 : pgReachSet G pl σ v₀ v₀ := ⟨[], rfl⟩
  have hRstep : ∀ v u, pgReachSet G pl σ v₀ v → plSub G pl σ v u = true → pgReachSet G pl σ v₀ u :=
    fun v u ⟨stem, hs⟩ he => ⟨stem ++ [u], IsWalk.append hs ⟨he, rfl⟩⟩
  rcases List.mem_append.mp hc with hc | hc
  · rcases mem_pgGameClauses_cases hc with ⟨v, rfl⟩ | ⟨v, rfl⟩ | ⟨v, q, q', hqq, rfl⟩
    · obtain ⟨u, hu⟩ := G.has_succ v
      exact (Clause.eval_eq_true_iff _ _).mpr ⟨_, List.mem_map.mpr ⟨u, List.mem_finRange _, rfl⟩,
        by rw [pgPos_eval]; show pullback (gameSubst G) _ _ = true; rw [pullback_gameSubst_adj]; exact hu⟩
    · exact (Clause.eval_eq_true_iff _ _).mpr ⟨_, List.mem_map.mpr ⟨G.prio v, List.mem_finRange _, rfl⟩,
        by rw [pgPos_eval]; show pullback (gameSubst G) _ _ = true; rw [pullback_gameSubst_pr]; simp⟩
    · by_cases hq : G.prio v = q
      · refine (Clause.eval_eq_true_iff _ _).mpr ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
        rw [pgNeg_eval]; show (!pullback (gameSubst G) _ _) = true; rw [pullback_gameSubst_pr]
        have : G.prio v ≠ q' := fun h' => by rw [hq] at h'; rw [h'] at hqq; exact Nat.lt_irrefl _ hqq
        simp [this]
      · refine (Clause.eval_eq_true_iff _ _).mpr ⟨_, List.mem_cons_self, ?_⟩
        rw [pgNeg_eval]; show (!pullback (gameSubst G) _ _) = true; rw [pullback_gameSubst_pr]
        simp [hq]
  · rcases mem_pgPlayerClauses_cases hc with ⟨v, rfl⟩ | ⟨v, u, rfl⟩ | rfl | ⟨o, v, u, rfl⟩ | ⟨p, hp, hshape⟩
    · exact (Clause.eval_eq_true_iff _ _).mpr ⟨_, List.mem_map.mpr ⟨pgTotalStrat G pl σ v,
        List.mem_finRange _, rfl⟩, by rw [pgPos_eval, pgWB_ch]; simp⟩
    · by_cases hu : u = pgTotalStrat G pl σ v
      · refine (Clause.eval_eq_true_iff _ _).mpr ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
        rw [pgPos_eval]; show pullback (gameSubst G) _ _ = true; rw [pullback_gameSubst_adj, hu]
        unfold pgTotalStrat
        by_cases ho : G.owner v = pl
        · simp only [ho, ↓reduceIte]; exact hvalid v ho
        · simp only [ho, ↓reduceIte]; exact pgFirst_spec v (G.has_succ v)
      · refine (Clause.eval_eq_true_iff _ _).mpr ⟨_, List.mem_cons_self, ?_⟩
        rw [pgNeg_eval, pgWB_ch]; simp [hu]
    · exact (Clause.eval_eq_true_iff _ _).mpr ⟨_, List.mem_cons_self, by rw [pgPos_eval, pgWB_reach]; simp [hR0]⟩
    · refine pg_clause_true_of_impl fun hall => ?_
      have hr := hall _ List.mem_cons_self
      rw [pgNeg_eval, pgWB_reach] at hr
      have hrv : pgReachSet G pl σ v₀ v := by simpa using hr
      have he := pgWB_guard G pl σ v₀ o v u (fun x hx => hall x (List.mem_cons_of_mem _ hx))
      rw [pgPos_eval, pgWB_reach]
      exact decide_eq_true (hRstep v u hrv he)
    · rcases hshape with ⟨o, v, u, rfl | rfl⟩ | ⟨v, rfl⟩ | ⟨v, u, rfl⟩ | ⟨v, u, w, rfl | rfl⟩
      · refine pg_clause_true_of_impl fun hall => ?_
        have hr := hall _ (List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self))
        rw [pgNeg_eval, pgWB_reach] at hr
        have hrv : pgReachSet G pl σ v₀ v := by simpa using hr
        have he := pgWB_guard G pl σ v₀ o v u (fun x hx =>
          hall x (List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ hx))))
        have hv := pgWB_high G pl σ v₀ v p (fun x hx => hall x (List.mem_append_left _ (List.mem_append_right _ hx)))
        have hu := pgWB_high G pl σ v₀ u p (fun x hx => hall x (List.mem_append_right _ hx))
        rw [pgPos_eval, pgWB_ge]
        exact decide_eq_true ⟨[u], List.cons_ne_nil _ _, decide_eq_true ⟨hrv, he, hv, hu⟩, rfl⟩
      · refine pg_clause_true_of_impl fun hall => ?_
        have hall' : ∀ x ∈ pgOrderGuard pl o p v u,
            x.eval (pullback (gameSubst G) (pgWitnessAssign G pl σ v₀)) = false :=
          fun x hx => hall x (List.mem_append_left _ hx)
        have hr := hall' _ (List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self))
        rw [pgNeg_eval, pgWB_reach] at hr
        have hrv : pgReachSet G pl σ v₀ v := by simpa using hr
        have he := pgWB_guard G pl σ v₀ o v u (fun x hx =>
          hall' x (List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ hx))))
        have hv := pgWB_high G pl σ v₀ v p
          (fun x hx => hall' x (List.mem_append_left _ (List.mem_append_right _ hx)))
        have hu := pgWB_high G pl σ v₀ u p (fun x hx => hall' x (List.mem_append_right _ hx))
        have hpr := hall _ (List.mem_append_right _ (List.mem_singleton_self _))
        rw [pgNeg_eval] at hpr
        have hpv : G.prio v = p := by
          have : pullback (gameSubst G) (pgWitnessAssign G pl σ v₀) (pgPrVar v p) = true := by simpa using hpr
          rw [pullback_gameSubst_pr] at this; simpa using this
        rw [pgPos_eval, pgWB_gt]
        exact decide_eq_true ⟨v, u, [], [], rfl, by rw [hpv], decide_eq_true ⟨hrv, he, hv, hu⟩, rfl⟩
      · refine (Clause.eval_eq_true_iff _ _).mpr ⟨_, List.mem_cons_self, ?_⟩
        rw [pgNeg_eval, pgWB_gt]
        simp only [Bool.not_eq_true', decide_eq_false_iff_not]
        exact pgGtRel_irrefl G pl σ v₀ hwin p hp v
      · refine pg_clause_true_of_impl (c := [pgNeg (pgGtVar pl p v u)]) fun hall => ?_
        have h1 := hall _ List.mem_cons_self
        rw [pgNeg_eval, pgWB_gt] at h1
        obtain ⟨x, y, l₁, l₂, hw1, hx, hxy, hw2⟩ := of_decide_eq_true (by simpa using h1)
        rw [pgPos_eval, pgWB_ge]
        exact decide_eq_true ⟨l₁ ++ (y :: l₂), by simp, IsWalk.append hw1 ⟨hxy, hw2⟩⟩
      · refine pg_clause_true_of_impl (c := [pgNeg (pgGeVar pl p v u), pgNeg (pgGeVar pl p u w)]) fun hall => ?_
        have h1 := hall _ List.mem_cons_self
        have h2 := hall _ (List.mem_cons_of_mem _ List.mem_cons_self)
        rw [pgNeg_eval, pgWB_ge] at h1 h2
        obtain ⟨l₁, hne₁, hw1⟩ := of_decide_eq_true (by simpa using h1)
        obtain ⟨l₂, _, hw2⟩ := of_decide_eq_true (by simpa using h2)
        rw [pgPos_eval, pgWB_ge]
        exact decide_eq_true ⟨l₁ ++ l₂, by simp [hne₁], IsWalk.append hw1 hw2⟩
      · refine pg_clause_true_of_impl (c := [pgNeg (pgGtVar pl p v u), pgNeg (pgGeVar pl p u w)]) fun hall => ?_
        have h1 := hall _ List.mem_cons_self
        have h2 := hall _ (List.mem_cons_of_mem _ List.mem_cons_self)
        rw [pgNeg_eval, pgWB_gt] at h1
        rw [pgNeg_eval, pgWB_ge] at h2
        obtain ⟨x, y, l₁, l₂, hw1, hx, hxy, hw2⟩ := of_decide_eq_true (by simpa using h1)
        obtain ⟨l₃, _, hw3⟩ := of_decide_eq_true (by simpa using h2)
        rw [pgPos_eval, pgWB_gt]
        exact decide_eq_true ⟨x, y, l₁, l₂ ++ l₃, hw1, hx, hxy, IsWalk.append hw2 hw3⟩

/-- **Faithfulness of the encoding (`pgWinCNFOf_sat_iff`):** `pgWinCNFOf G pl v₀` is satisfiable
exactly when player `pl` has a positional winning strategy from `v₀` in `G`. -/
theorem pgWinCNFOf_sat_iff {V P : Nat} (G : ParityGame V P) (pl : Bool) (v₀ : Fin V) :
    (∃ a : Assignment (pgNumVars V P), CNF.eval (pgWinCNFOf G pl v₀) a = true) ↔ PlWins G pl v₀ :=
  ⟨fun ⟨a, ha⟩ => pgWinCNFOf_sound G pl v₀ a ha, pgWinCNFOf_complete G pl v₀⟩

end PNP.ParityGamePropositionalCore
