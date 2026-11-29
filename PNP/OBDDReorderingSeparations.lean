import PNP.OBDDUnaryCCRefutation
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Bertrand

/-!
# Buss–Itsykson–Knop–Sokolov Variable-Reordering Separation & Grand Synthesis

Completes the OBDD proof-complexity hierarchy by proving the unconditional exponential separation
`OBDD(∧, ∃) ⊊_p OBDD(∧, ∃, reorder)` (Buss–Itsykson–Knop–Sokolov 2018) and assembling the
unified grand synthesis:

1. **Sub-block 3B.3 — `biksReorderSepCNF` & Unconditional `OBDD(∧, ∃) ⊊_p OBDD(∧, ∃, reorder)`:**
   - Constructs `biksReorderSepCNF t` by `OR`-amplifying the variables of `unaryCCSplitCNF`
     (`m = 4 * V` copies per variable) under the full family of pairwise independent affine
     injections `x ↦ a * x + b (mod p)` (`a ∈ [1, p - 1]`, `b ∈ [0, p - 1]`, prime `p`), guarded
     by selector variables `s_{a, b}` (`⋁_{a, b} s_{a, b}`).
   - **All-Orders Fixed-Order Exponential Lower Bound (`obddProj_biksReorderSep_exp_lower_bound`):**
     For **every** fixed variable order `τ`, a `ZMod p` second-moment argument produces a pair
     `(a*, b*)` placing one copy of every `X`-variable in the lower half of `τ` and one copy of
     every `Y`-variable in the upper half of `τ`. Pulling back any `OBDDProjProof τ` via
     `pullbackOBDDProjProof` yields an `XBeforeY` refutation of `unaryCCSplitCNF` of no larger
     size, forcing `2 ^ (t / 4 - 1) ≤ P.totalSize`.
   - **Polynomial Reordered Upper Bound (`obddReorder_biksReorderSep_poly_refutation`):**
     Lifts `unaryCCVertexOrderProof` to each `(a, b)`-aligned order `piAB a b`, derives
     `[¬s_{a, b}]`, transports `[¬s_{a, b}]` to `Equiv.refl` via `reorderFamily_along_adjSwapChain`,
     and resolves with `⋁_{a, b} s_{a, b}` in explicit polynomial total OBDD size.

2. **Section 4 — OBDD Proof-Complexity Grand Synthesis (`obdd_proof_complexity_grand_synthesis`):**
   - Unifies `DAGRes <_p OBDD(∧, ∃) ⊊_p OBDD(∧, ∃, reorder)`, Krajíček feasible interpolation,
     the `Clique–Coloring` exponential lower bound, Bryant's cyclic-matching separation, and
     `OptimalProofSystems.unSatWord` soundness.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace PNP.OBDDReorderingSeparations

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.MonotoneKWAndRazborovBarrier
open PNP.OptimalProofSystems
open PNP.OBDDProofSystemCore
open PNP.OBDDFeasibleInterpolation
open PNP.OBDDUnaryCCRefutation

local macro "dcases " h:Lean.binderIdent " : " p:term : tactic =>
  `(tactic| refine if $h : $p then ?_ else ?_)

/-! ## Sub-block 3B.3: BIKS `OBDD(∧, ∃) ⊊_p OBDD(∧, ∃, reorder)` Separation -/

/-- Clique threshold `k = t ^ 2 + 1` for the BIKS separation parameter `t`. -/
def biksK (t : Nat) : Nat := t ^ 2 + 1

/-- Graph vertex count `n = 256 * t ^ 8` for the BIKS separation parameter `t`. -/
def biksN (t : Nat) : Nat := 256 * t ^ 8

/-- `2 ≤ biksK t` whenever `1 ≤ t`. -/
theorem biksK_ge_two {t : Nat} (ht : 1 ≤ t) : 2 ≤ biksK t := by
  dsimp [biksK]
  have : 1 ≤ t ^ 2 := Nat.pow_pos ht
  omega

/-- Number of variables `V` in `unaryCCSplitCNF (biksN t) (biksK t)`. -/
abbrev biksV (t : Nat) : Nat := unaryCCTotalVars (biksN t) (biksK t)

/-- `OR`-amplification factor `m = 4 * biksV t` per original variable. -/
def biksM (t : Nat) : Nat := 4 * biksV t

/-- Total amplified domain size `L = biksV t * biksM t` embedded into `ZMod p`. -/
def biksL (t : Nat) : Nat := biksV t * biksM t

/-- `1 ≤ biksV t` whenever `1 ≤ t`. -/
theorem biksV_pos {t : Nat} (ht : 1 ≤ t) : 1 ≤ biksV t := by
  dsimp [biksV, unaryCCTotalVars, unaryCC_nA, biksN, biksK]
  have hn : 1 ≤ 256 * t ^ 8 := by have := Nat.pow_pos (n := 8) ht; omega
  exact Nat.le_add_right_of_le (Nat.le_add_right_of_le (Nat.le_add_right_of_le hn))

/-- `4 ≤ biksM t` and `4 ≤ biksL t` whenever `1 ≤ t`. -/
theorem biksL_ge_four {t : Nat} (ht : 1 ≤ t) : 4 ≤ biksL t := by
  have hV := biksV_pos ht
  dsimp [biksL, biksM]
  nlinarith

private theorem biksPrime_exists (t : Nat) :
    ∃ p : Nat, Nat.Prime p ∧ 2 * biksL t + 9 ≤ p ∧ p ≤ 2 * (2 * biksL t + 9) := by
  obtain ⟨p, hp, _, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * biksL t + 8) (by omega)
  exact ⟨p, hp, by omega, by omega⟩

/-- Explicit prime modulus `p` strictly exceeding `2 * biksL t + 8` and bounded by
`4 * biksL t + 18` (`O(V ^ 2)`). -/
def biksPrime (t : Nat) : Nat := Nat.find (biksPrime_exists t)

/-- `biksPrime t` is prime. -/
theorem biksPrime_prime (t : Nat) : Nat.Prime (biksPrime t) :=
  (Nat.find_spec (biksPrime_exists t)).1

/-- `Fact (Nat.Prime (biksPrime t))` instance for `ZMod (biksPrime t)`. -/
instance biksPrime_fact (t : Nat) : Fact (Nat.Prime (biksPrime t)) :=
  ⟨biksPrime_prime t⟩

/-- Lower bound `2 * biksL t + 9 ≤ biksPrime t` (hence `9 ≤ biksPrime t` and `biksL t < biksPrime t`). -/
theorem biksPrime_lower (t : Nat) : 2 * biksL t + 9 ≤ biksPrime t :=
  (Nat.find_spec (biksPrime_exists t)).2.1

/-- Upper bound `biksPrime t ≤ 4 * biksL t + 18`. -/
theorem biksPrime_upper (t : Nat) : biksPrime t ≤ 4 * biksL t + 18 := by
  have h := (Nat.find_spec (biksPrime_exists t)).2.2
  dsimp [biksPrime]
  omega

/-- Total Boolean variables in `biksReorderSepCNF t`: `(p - 1) * p` selector variables plus
`p` slot variables, totaling `p * p`. -/
def biksNumVars (t : Nat) : Nat := biksPrime t * biksPrime t

/-- Selector variable `s_{a, b}` (`a : Fin (p - 1)` for nonzero multiplier `a.val + 1`,
`b : Fin p` for shift). -/
def selVar (t : Nat) (a : Fin (biksPrime t - 1)) (b : Fin (biksPrime t)) :
    Fin (biksNumVars t) :=
  ⟨a.val * biksPrime t + b.val, by
    have ha : a.val + 1 ≤ biksPrime t - 1 := a.isLt
    have hb : b.val < biksPrime t := b.isLt
    dsimp [biksNumVars]
    calc a.val * biksPrime t + b.val
        < a.val * biksPrime t + biksPrime t := Nat.add_lt_add_left hb _
      _ = (a.val + 1) * biksPrime t := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ (biksPrime t - 1) * biksPrime t := Nat.mul_le_mul_right _ ha
      _ ≤ biksPrime t * biksPrime t := Nat.mul_le_mul_right _ (Nat.sub_le _ _)⟩

/-- Slot variable `y_s` (`s : Fin p`), occupying indices `(p - 1) * p + s.val`. -/
def slotVar (t : Nat) (s : Fin (biksPrime t)) : Fin (biksNumVars t) :=
  ⟨(biksPrime t - 1) * biksPrime t + s.val, by
    have hp := biksPrime_lower t
    have hs : s.val < biksPrime t := s.isLt
    dsimp [biksNumVars]
    have hmul : (biksPrime t - 1) * biksPrime t + biksPrime t = biksPrime t * biksPrime t := by
      cases h : biksPrime t with
      | zero => omega
      | succ q => simp [Nat.succ_mul]
    omega⟩

/-- `selVar` and `slotVar` are disjoint (`selVar ≠ slotVar`). -/
theorem selVar_ne_slotVar {t : Nat} (a : Fin (biksPrime t - 1)) (b s : Fin (biksPrime t)) :
    selVar t a b ≠ slotVar t s := by
  intro h
  have hv := congrArg Fin.val h
  dsimp [selVar, slotVar] at hv
  have ha : a.val + 1 ≤ biksPrime t - 1 := a.isLt
  have hb : b.val < biksPrime t := b.isLt
  have h1 : a.val * biksPrime t + b.val < (a.val + 1) * biksPrime t := by
    rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left hb _
  have h2 : (a.val + 1) * biksPrime t ≤ (biksPrime t - 1) * biksPrime t :=
    Nat.mul_le_mul_right _ ha
  omega

/-- `selVar` is injective in `(a, b)`. -/
theorem selVar_inj {t : Nat} {a₁ a₂ : Fin (biksPrime t - 1)} {b₁ b₂ : Fin (biksPrime t)}
    (h : selVar t a₁ b₁ = selVar t a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have hv := congrArg Fin.val h
  dsimp [selVar] at hv
  have hb1 := b₁.isLt
  have hb2 := b₂.isLt
  have ha : a₁.val = a₂.val := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have h1 : a₁.val * biksPrime t + b₁.val < (a₁.val + 1) * biksPrime t := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      have h2 : (a₁.val + 1) * biksPrime t ≤ a₂.val * biksPrime t + b₂.val :=
        Nat.le_trans (Nat.mul_le_mul_right (biksPrime t) (Nat.succ_le_of_lt hlt))
          (Nat.le_add_right _ _)
      omega
    · have h1 : a₂.val * biksPrime t + b₂.val < (a₂.val + 1) * biksPrime t := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      have h2 : (a₂.val + 1) * biksPrime t ≤ a₁.val * biksPrime t + b₁.val :=
        Nat.le_trans (Nat.mul_le_mul_right (biksPrime t) (Nat.succ_le_of_lt hlt))
          (Nat.le_add_right _ _)
      omega
  have hb : b₁.val = b₂.val := by rw [ha] at hv; omega
  exact ⟨Fin.ext ha, Fin.ext hb⟩

/-- `slotVar` is injective in `s`. -/
theorem slotVar_inj {t : Nat} {s₁ s₂ : Fin (biksPrime t)}
    (h : slotVar t s₁ = slotVar t s₂) : s₁ = s₂ := by
  have hv := congrArg Fin.val h
  dsimp [slotVar] at hv
  exact Fin.ext (by omega)

/-- Affine slot map `affineSlot t a b r j = ((a + 1) * (r * m + j) + b) mod p`. -/
def affineSlot (t : Nat) (a : Fin (biksPrime t - 1)) (b : Fin (biksPrime t))
    (r : Fin (biksV t)) (j : Fin (biksM t)) : Fin (biksPrime t) :=
  ⟨((a.val + 1) * (r.val * biksM t + j.val) + b.val) % biksPrime t,
    Nat.mod_lt _ (by have := biksPrime_lower t; omega)⟩

private theorem pairCode_lt_prime {t : Nat} (r : Fin (biksV t)) (j : Fin (biksM t)) :
    r.val * biksM t + j.val < biksPrime t := by
  have hp := biksPrime_lower t
  have hr : r.val + 1 ≤ biksV t := r.isLt
  have hj : j.val < biksM t := j.isLt
  have h1 : r.val * biksM t + j.val < (r.val + 1) * biksM t := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  have h2 : (r.val + 1) * biksM t ≤ biksL t :=
    Nat.mul_le_mul_right (biksM t) hr
  omega

/-- Casting `affineSlot t a b r j` to `ZMod (biksPrime t)` equals `(a + 1) * (r * m + j) + b`. -/
theorem affineSlot_zmod {t : Nat} (a : Fin (biksPrime t - 1)) (b : Fin (biksPrime t))
    (r : Fin (biksV t)) (j : Fin (biksM t)) :
    ((affineSlot t a b r j).val : ZMod (biksPrime t)) =
      ((a.val + 1 : Nat) : ZMod (biksPrime t)) *
        ((r.val * biksM t + j.val : Nat) : ZMod (biksPrime t)) +
      (b.val : ZMod (biksPrime t)) := by
  dsimp [affineSlot]
  rw [ZMod.natCast_mod]
  push_cast
  ring

/-- `affineSlot t a b` is injective on `(r, j)` because `a.val + 1 ≠ 0 (mod p)` and
`r.val * m + j.val < p`. -/
theorem affineSlot_inj {t : Nat} (a : Fin (biksPrime t - 1)) (b : Fin (biksPrime t)) :
    ∀ {r₁ r₂ : Fin (biksV t)} {j₁ j₂ : Fin (biksM t)},
      affineSlot t a b r₁ j₁ = affineSlot t a b r₂ j₂ → r₁ = r₂ ∧ j₁ = j₂ := by
  intro r₁ r₂ j₁ j₂ h
  have hz : (((affineSlot t a b r₁ j₁).val : ZMod (biksPrime t))) =
      (((affineSlot t a b r₂ j₂).val : ZMod (biksPrime t))) := by
    rw [congrArg Fin.val h]
  rw [affineSlot_zmod, affineSlot_zmod] at hz
  have ha0 : ((a.val + 1 : Nat) : ZMod (biksPrime t)) ≠ 0 := by
    intro hzero
    have hdvd := (ZMod.natCast_eq_zero_iff (a.val + 1) (biksPrime t)).mp hzero
    have ha_lt : a.val + 1 < biksPrime t := by have := a.isLt; omega
    have hle := Nat.le_of_dvd (Nat.succ_pos a.val) hdvd
    omega
  have hz2 : ((r₁.val * biksM t + j₁.val : Nat) : ZMod (biksPrime t)) =
      ((r₂.val * biksM t + j₂.val : Nat) : ZMod (biksPrime t)) := by
    have hsub : ((a.val + 1 : Nat) : ZMod (biksPrime t)) *
        (((r₁.val * biksM t + j₁.val : Nat) : ZMod (biksPrime t)) -
          ((r₂.val * biksM t + j₂.val : Nat) : ZMod (biksPrime t))) = 0 := by
      linear_combination hz
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left ha0)
  have hlt1 := pairCode_lt_prime r₁ j₁
  have hlt2 := pairCode_lt_prime r₂ j₂
  have hval1 : ZMod.val ((r₁.val * biksM t + j₁.val : Nat) : ZMod (biksPrime t)) =
      r₁.val * biksM t + j₁.val := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt1]
  have hval2 : ZMod.val ((r₂.val * biksM t + j₂.val : Nat) : ZMod (biksPrime t)) =
      r₂.val * biksM t + j₂.val := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt2]
  have hcode : r₁.val * biksM t + j₁.val = r₂.val * biksM t + j₂.val := by
    rw [← hval1, ← hval2, hz2]
  have hj1 := j₁.isLt
  have hj2 := j₂.isLt
  have hr : r₁.val = r₂.val := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have h1 : r₁.val * biksM t + j₁.val < (r₁.val + 1) * biksM t := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      have h2 : (r₁.val + 1) * biksM t ≤ r₂.val * biksM t + j₂.val :=
        Nat.le_trans (Nat.mul_le_mul_right (biksM t) (Nat.succ_le_of_lt hlt))
          (Nat.le_add_right _ _)
      omega
    · have h1 : r₂.val * biksM t + j₂.val < (r₂.val + 1) * biksM t := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      have h2 : (r₂.val + 1) * biksM t ≤ r₁.val * biksM t + j₁.val :=
        Nat.le_trans (Nat.mul_le_mul_right (biksM t) (Nat.succ_le_of_lt hlt))
          (Nat.le_add_right _ _)
      omega
  have hj : j₁.val = j₂.val := by rw [hr] at hcode; omega
  exact ⟨Fin.ext hr, Fin.ext hj⟩

/-- Recursive CNF `OR`-amplification accumulator for a clause `cl` under affine embedding
`(a, b)`. Positive literals expand in-place into `m` copies; negative literals branch into `m`
clauses, yielding `m ^ (negCount cl)` clauses. -/
def orifyClauseAcc (t : Nat) (a : Fin (biksPrime t - 1)) (b : Fin (biksPrime t))
    (pref : Clause (biksNumVars t)) : Clause (biksV t) → CNF (biksNumVars t)
  | [] => [pref]
  | ⟨r, true⟩ :: rest =>
      let posLits := (List.finRange (biksM t)).map fun j =>
        (⟨slotVar t (affineSlot t a b r j), true⟩ : Lit (biksNumVars t))
      orifyClauseAcc t a b (pref ++ posLits) rest
  | ⟨r, false⟩ :: rest =>
      (List.finRange (biksM t)).flatMap fun j =>
        orifyClauseAcc t a b (pref ++ [⟨slotVar t (affineSlot t a b r j), false⟩]) rest

/-- Pulled-back assignment `x ↦ (r ↦ ⋁_{j < m} x(slot(a * (r * m + j) + b)))`. -/
def orPullback (t : Nat) (a : Fin (biksPrime t - 1)) (b : Fin (biksPrime t))
    (x : Assignment (biksNumVars t)) : Assignment (biksV t) :=
  fun r => (List.finRange (biksM t)).any fun j => x (slotVar t (affineSlot t a b r j))

/-- Exact semantic equivalence for `orifyClauseAcc`: all generated clauses hold iff `pref` holds
or `cl` holds under `orPullback`. -/
theorem orifyClauseAcc_eval_iff {t : Nat} (a : Fin (biksPrime t - 1)) (b : Fin (biksPrime t))
    (x : Assignment (biksNumVars t)) :
    ∀ (cl : Clause (biksV t)) (pref : Clause (biksNumVars t)),
      (∀ c' ∈ orifyClauseAcc t a b pref cl, c'.eval x = true) ↔
        (pref.eval x = true ∨ cl.eval (orPullback t a b x) = true) := by
  intro cl
  induction cl with
  | nil =>
      intro pref
      simp [orifyClauseAcc, Clause.eval]
  | cons lt₀ rest ih =>
      intro pref
      rcases lt₀ with ⟨r, sg⟩
      cases sg with
      | true =>
          dsimp only [orifyClauseAcc]
          rw [ih]
          let posCl : Clause (biksNumVars t) := (List.finRange (biksM t)).map fun j =>
            (⟨slotVar t (affineSlot t a b r j), true⟩ : Lit (biksNumVars t))
          have hlit : (⟨r, true⟩ : Lit (biksV t)).eval (orPullback t a b x) = Clause.eval posCl x := by
            simp only [Lit.eval, orPullback, posCl, Clause.eval, List.any_map, Function.comp_def,
              beq_true]
          have happ : Clause.eval (pref ++ posCl) x = (Clause.eval pref x || Clause.eval posCl x) := by
            simp only [Clause.eval, List.any_append]
          have hcons : Clause.eval (⟨r, true⟩ :: rest) (orPullback t a b x) =
              ((⟨r, true⟩ : Lit (biksV t)).eval (orPullback t a b x) ||
                Clause.eval rest (orPullback t a b x)) := by
            simp only [Clause.eval, List.any_cons, Bool.or_comm]
          rw [happ, hcons, ← hlit]
          simp only [Bool.or_eq_true, or_assoc]
      | false =>
          dsimp only [orifyClauseAcc]
          constructor
          · intro hall
            dcases hp : Clause.eval pref x = true
            · exact Or.inl hp
            · refine Or.inr ?_
              simp only [Clause.eval, List.any_cons, Lit.eval, Bool.or_eq_true]
              dcases hr_all : ∀ j : Fin (biksM t), x (slotVar t (affineSlot t a b r j)) = false
              · left
                simp [orPullback, hr_all]
              · right
                push Not at hr_all
                obtain ⟨j, hj⟩ := hr_all
                have hj' : x (slotVar t (affineSlot t a b r j)) = true := by
                  cases hx : x (slotVar t (affineSlot t a b r j)) <;> simp_all
                have hih := (ih (pref ++ [⟨slotVar t (affineSlot t a b r j), false⟩])).mp fun c' hc' =>
                  hall c' (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, hc'⟩)
                rcases hih with hpref | hrest
                · exfalso
                  dsimp only [Clause.eval] at hpref hp
                  simp only [List.any_append, List.any_cons, List.any_nil,
                    Bool.or_false, Lit.eval, Bool.or_eq_true, hj'] at hpref
                  rcases hpref with hpref | hfalse
                  · exact hp hpref
                  · cases hfalse
                · exact hrest
          · intro h c' hc'
            obtain ⟨j, _, hc'j⟩ := List.mem_flatMap.mp hc'
            refine (ih _).mpr ?_ c' hc'j
            rcases h with hp | hcl
            · exact Or.inl (by
                dsimp only [Clause.eval] at hp ⊢
                simp [List.any_append, hp])
            · simp only [Clause.eval, List.any_cons, Lit.eval, Bool.or_eq_true, orPullback] at hcl
              rcases hcl with hneg | hrest
              · rw [beq_iff_eq, List.any_eq_false] at hneg
                have hzero : (x (slotVar t (affineSlot t a b r j)) == false) = true := by
                  cases hx : x (slotVar t (affineSlot t a b r j))
                  · rfl
                  · exfalso; exact hneg j (List.mem_finRange j) hx
                exact Or.inl (by
                  dsimp only [Clause.eval]
                  simp [List.any_append, Lit.eval, hzero, Bool.or_true])
              · exact Or.inr hrest

/-- Selector non-triviality clause `⋁_{a, b} s_{a, b}`. -/
def selAnyClause (t : Nat) : Clause (biksNumVars t) :=
  (List.finRange (biksPrime t - 1)).flatMap fun a =>
    (List.finRange (biksPrime t)).map fun b =>
      ⟨selVar t a b, true⟩

/-- All lifted clauses for a fixed affine embedding `(a, b)`. -/
def biksBlockCNF (t : Nat) (a : Fin (biksPrime t - 1)) (b : Fin (biksPrime t)) :
    CNF (biksNumVars t) :=
  (unaryCCSplitCNF (biksN t) (biksK t)).toCNF.flatMap fun cl =>
    orifyClauseAcc t a b [⟨selVar t a b, false⟩] cl

/-- The Buss–Itsykson–Knop–Sokolov variable-reordering separation CNF `biksReorderSepCNF t`.
Under `OBDD(∧, ∃)` with **any** fixed variable order `τ`, every refutation has total OBDD size
`≥ 2 ^ (t / 4 - 1)`, while `OBDD(∧, ∃, reorder)` refutes it in polynomial total size. -/
def biksReorderSepCNF (t : Nat) : CNF (biksNumVars t) :=
  selAnyClause t ::
    (List.finRange (biksPrime t - 1)).flatMap fun a =>
      (List.finRange (biksPrime t)).flatMap fun b =>
        biksBlockCNF t a b

private theorem discrete_ivt {f : Nat → Nat} (N K : Nat)
    (h0 : f 0 ≤ K) (hN : K ≤ f N) (hstep : ∀ i, f (i + 1) ≤ f i + 1) :
    ∃ T, T ≤ N ∧ f T = K := by
  induction N with
  | zero => exact ⟨0, le_rfl, le_antisymm h0 hN⟩
  | succ N ih =>
      rcases le_or_gt K (f N) with hle | hgt
      · obtain ⟨T, hTN, hT⟩ := ih hle
        exact ⟨T, Nat.le_succ_of_le hTN, hT⟩
      · have hs := hstep N
        exact ⟨N + 1, le_rfl, by omega⟩

private theorem exists_slot_median {t : Nat} (τ : Equiv.Perm (Fin (biksNumVars t))) :
    ∃ T : Nat, T ≤ biksNumVars t ∧
      (Finset.univ.filter fun y : Fin (biksPrime t) => (τ.symm (slotVar t y)).val < T).card =
        biksPrime t / 2 := by
  let cnt (T : Nat) : Nat :=
    (Finset.univ.filter fun y : Fin (biksPrime t) => (τ.symm (slotVar t y)).val < T).card
  have h0 : cnt 0 ≤ biksPrime t / 2 := by simp [cnt]
  have hN : biksPrime t / 2 ≤ cnt (biksNumVars t) := by
    have : (Finset.univ.filter fun y : Fin (biksPrime t) =>
        (τ.symm (slotVar t y)).val < biksNumVars t) = Finset.univ := by
      ext y; simp [(τ.symm (slotVar t y)).isLt]
    simp [cnt, this, Nat.div_le_self]
  have hstep : ∀ T, cnt (T + 1) ≤ cnt T + 1 := by
    intro T
    have hsub : (Finset.univ.filter fun y : Fin (biksPrime t) =>
          (τ.symm (slotVar t y)).val < T + 1) ⊆
        (Finset.univ.filter fun y : Fin (biksPrime t) => (τ.symm (slotVar t y)).val < T) ∪
        (Finset.univ.filter fun y : Fin (biksPrime t) => (τ.symm (slotVar t y)).val = T) := by
      intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hy ⊢
      omega
    have hle_one : (Finset.univ.filter fun y : Fin (biksPrime t) =>
        (τ.symm (slotVar t y)).val = T).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun y₁ hy₁ y₂ hy₂ => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy₁ hy₂
      exact slotVar_inj (τ.symm.injective (Fin.ext (hy₁.trans hy₂.symm)))
    exact le_trans (Finset.card_le_card hsub)
      (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left hle_one _))
  exact discrete_ivt (biksNumVars t) (biksPrime t / 2) h0 hN hstep

private theorem zmod_affine_first_moment (p : Nat) [Fact (Nat.Prime p)]
    (S : Finset (ZMod p)) (z : ZMod p) :
    ∑ ab ∈ (Finset.univ.erase (0 : ZMod p)) ×ˢ (Finset.univ : Finset (ZMod p)),
      (if ab.1 * z + ab.2 ∈ S then (1 : Nat) else 0) = (p - 1) * S.card := by
  rw [Finset.sum_product]
  have hinner : ∀ a : ZMod p,
      ∑ b : ZMod p, (if a * z + b ∈ S then (1 : Nat) else 0) = S.card := by
    intro a
    rw [← Finset.sum_filter]
    have hcard : (Finset.univ.filter fun b : ZMod p => a * z + b ∈ S).card = S.card := by
      refine Finset.card_bij (fun b _ => a * z + b)
        (fun b hb => (Finset.mem_filter.mp hb).2)
        (fun b₁ _ b₂ _ h => add_left_cancel h)
        (fun y hy => ⟨y - a * z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hy⟩,
          by ring⟩)
    simp [hcard]
  simp_rw [hinner, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, ZMod.card, smul_eq_mul]

private theorem zmod_affine_second_moment (p : Nat) [Fact (Nat.Prime p)]
    (S : Finset (ZMod p)) {z₁ z₂ : ZMod p} (hz : z₁ ≠ z₂) :
    ∑ ab ∈ (Finset.univ.erase (0 : ZMod p)) ×ˢ (Finset.univ : Finset (ZMod p)),
      (if ab.1 * z₁ + ab.2 ∈ S then (1 : Nat) else 0) *
      (if ab.1 * z₂ + ab.2 ∈ S then (1 : Nat) else 0) = S.card * (S.card - 1) := by
  let pairs := (Finset.univ.erase (0 : ZMod p)) ×ˢ (Finset.univ : Finset (ZMod p))
  let offAll := (Finset.univ ×ˢ (Finset.univ : Finset (ZMod p))).filter fun yy : ZMod p × ZMod p =>
    yy.1 ≠ yy.2
  have hbij : ∑ ab ∈ pairs,
        (if ab.1 * z₁ + ab.2 ∈ S then (1 : Nat) else 0) *
        (if ab.1 * z₂ + ab.2 ∈ S then (1 : Nat) else 0) =
      ∑ yy ∈ offAll,
        (if yy.1 ∈ S then (1 : Nat) else 0) * (if yy.2 ∈ S then (1 : Nat) else 0) := by
    refine Finset.sum_bij (fun ab _ => (ab.1 * z₁ + ab.2, ab.1 * z₂ + ab.2))
      (fun ab hab => ?_) (fun ab₁ hab₁ ab₂ hab₂ heq => ?_) (fun yy hyy => ?_) (fun _ _ => rfl)
    · simp only [pairs, Finset.mem_product, Finset.mem_erase, Finset.mem_univ,
        and_true] at hab
      simp only [offAll, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
      intro heq
      have h0 : ab.1 * (z₁ - z₂) = 0 := by linear_combination heq
      rcases mul_eq_zero.mp h0 with ha0 | hz0
      · exact hab ha0
      · exact hz (sub_eq_zero.mp hz0)
    · have h1 : ab₁.1 * z₁ + ab₁.2 = ab₂.1 * z₁ + ab₂.2 := congrArg Prod.fst heq
      have h2 : ab₁.1 * z₂ + ab₁.2 = ab₂.1 * z₂ + ab₂.2 := congrArg Prod.snd heq
      have hdiff : (ab₁.1 - ab₂.1) * (z₁ - z₂) = 0 := by linear_combination h1 - h2
      have ha : ab₁.1 = ab₂.1 :=
        sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr hz))
      have hb : ab₁.2 = ab₂.2 := by linear_combination h1 - z₁ * ha
      exact Prod.ext ha hb
    · simp only [offAll, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hyy
      let a := (yy.1 - yy.2) * (z₁ - z₂)⁻¹
      let b := yy.1 - a * z₁
      have hz0 : z₁ - z₂ ≠ 0 := sub_ne_zero.mpr hz
      have ha0 : a ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hyy) (inv_ne_zero hz0)
      refine ⟨(a, b), ?_, ?_⟩
      · simp [pairs, ha0]
      · refine Prod.ext (by dsimp [b]; ring) ?_
        dsimp [a, b]
        calc (yy.1 - yy.2) * (z₁ - z₂)⁻¹ * z₂ + (yy.1 - (yy.1 - yy.2) * (z₁ - z₂)⁻¹ * z₁)
            = yy.1 - (yy.1 - yy.2) * ((z₁ - z₂) * (z₁ - z₂)⁻¹) := by ring
          _ = yy.1 - (yy.1 - yy.2) * 1 := by rw [mul_inv_cancel₀ hz0]
          _ = yy.2 := by ring
  rw [hbij]
  have hsum : ∑ yy ∈ offAll,
        (if yy.1 ∈ S then (1 : Nat) else 0) * (if yy.2 ∈ S then (1 : Nat) else 0) =
      ((S ×ˢ S).filter fun yy => yy.1 ≠ yy.2).card := by
    have hsplit : ∀ yy : ZMod p × ZMod p,
        (if yy.1 ∈ S then (1 : Nat) else 0) * (if yy.2 ∈ S then 1 else 0) =
          if yy ∈ S ×ˢ S then 1 else 0 := by
      intro ⟨y₁, y₂⟩
      by_cases h1 : y₁ ∈ S <;> by_cases h2 : y₂ ∈ S <;> simp [h1, h2]
    simp_rw [hsplit, Finset.sum_boole, Nat.cast_id]
    congr 1
    ext ⟨y₁, y₂⟩
    simp [offAll]
    tauto
  rw [hsum]
  let diagS := (S ×ˢ S).filter fun yy : ZMod p × ZMod p => yy.1 = yy.2
  have hdiag_card : diagS.card = S.card := by
    refine Finset.card_bij (fun yy _ => yy.1)
      (fun yy hy => by simp only [diagS, Finset.mem_filter, Finset.mem_product] at hy; exact hy.1.1)
      (fun yy₁ hy₁ yy₂ hy₂ h => by
        simp only [diagS, Finset.mem_filter] at hy₁ hy₂
        exact Prod.ext h (hy₁.2.symm.trans (h.trans hy₂.2)))
      (fun y hy => ⟨(y, y), by simp [diagS, hy], rfl⟩)
  have hpart : ((S ×ˢ S).filter fun yy => yy.1 ≠ yy.2).card + diagS.card = (S ×ˢ S).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext ⟨y₁, y₂⟩
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product, diagS]
      tauto
    · rw [Finset.disjoint_left]
      intro yy h1 h2
      simp only [Finset.mem_filter, diagS] at h1 h2
      exact h1.2 h2.2
  rw [hdiag_card, Finset.card_product] at hpart
  rcases Nat.eq_zero_or_pos S.card with hs0 | hspos
  · simp [hs0] at hpart ⊢; exact hpart
  · have hmul : S.card * (S.card - 1) + S.card = S.card * S.card := by
      have : S.card - 1 + 1 = S.card := Nat.sub_add_cancel hspos
      calc S.card * (S.card - 1) + S.card
          = S.card * (S.card - 1 + 1) := by ring
        _ = S.card * S.card := by rw [this]
    omega

private theorem chebyshev_var_bound {t : Nat} (ht : 1 ≤ t)
    (S : Finset (ZMod (biksPrime t))) (hS : biksPrime t / 2 ≤ S.card) (r : Fin (biksV t)) :
    let p := biksPrime t
    let m := biksM t
    let pairs := (Finset.univ.erase (0 : ZMod p)) ×ˢ (Finset.univ : Finset (ZMod p))
    let bad := pairs.filter fun ab =>
      ((Finset.univ : Finset (Fin m)).filter fun j =>
        ab.1 * ((r.val * m + j.val : Nat) : ZMod p) + ab.2 ∈ S).card = 0
    bad.card * m ≤ 2 * p ^ 2 := by
  intro p m pairs bad
  have hp_lo := biksPrime_lower t
  have hm_ge : 4 ≤ m := by have := biksV_pos ht; dsimp [m, biksM]; omega
  have hm_le_p : m ≤ p := by
    have hm_le_L : m ≤ biksL t := Nat.le_mul_of_pos_left _ (biksV_pos ht)
    omega
  let ind (ab : ZMod p × ZMod p) (j : Fin m) : Nat :=
    if ab.1 * ((r.val * m + j.val : Nat) : ZMod p) + ab.2 ∈ S then 1 else 0
  let hit (ab : ZMod p × ZMod p) : Nat :=
    ((Finset.univ : Finset (Fin m)).filter fun j =>
      ab.1 * ((r.val * m + j.val : Nat) : ZMod p) + ab.2 ∈ S).card
  have hhit_eq : ∀ ab, hit ab = ∑ j : Fin m, ind ab j := fun ab => by
    simp [hit, ind, Finset.sum_boole]
  have hsum1 : ∑ ab ∈ pairs, hit ab = m * (p - 1) * S.card := by
    simp_rw [hhit_eq]; rw [Finset.sum_comm]
    have hinner : ∀ j : Fin m, ∑ ab ∈ pairs, ind ab j = (p - 1) * S.card :=
      fun j => zmod_affine_first_moment p S _
    simp_rw [hinner, Finset.sum_const, Finset.card_fin, smul_eq_mul]; ring
  have hsum2 : ∑ ab ∈ pairs, (hit ab) ^ 2 =
      m * (p - 1) * S.card + m * (m - 1) * S.card * (S.card - 1) := by
    have hrewrite : ∀ ab, (hit ab) ^ 2 = ∑ j₁ : Fin m, ∑ j₂ : Fin m, ind ab j₁ * ind ab j₂ := by
      intro ab; rw [Nat.pow_two, hhit_eq, Finset.sum_mul_sum]
    simp_rw [hrewrite]; rw [Finset.sum_comm]
    have hdiag_split : ∀ j₁ : Fin m,
        ∑ ab ∈ pairs, ∑ j₂ : Fin m, ind ab j₁ * ind ab j₂ =
          (p - 1) * S.card + (m - 1) * (S.card * (S.card - 1)) := by
      intro j₁; rw [Finset.sum_comm]
      have hterm : ∀ j₂ : Fin m,
          ∑ ab ∈ pairs, ind ab j₁ * ind ab j₂ =
            if j₁ = j₂ then (p - 1) * S.card else S.card * (S.card - 1) := by
        intro j₂; dcases heq : j₁ = j₂
        · subst heq; simp only [↓reduceIte]
          have hsq01 : ∀ ab, ind ab j₁ * ind ab j₁ = ind ab j₁ := fun ab => by
            dsimp [ind]; split_ifs <;> rfl
          simp_rw [hsq01]; exact zmod_affine_first_moment p S _
        · simp only [heq, ↓reduceIte]
          have hzne : ((r.val * m + j₁.val : Nat) : ZMod p) ≠ ((r.val * m + j₂.val : Nat) : ZMod p) := by
            intro hzeq
            have hv1 : ZMod.val ((r.val * m + j₁.val : Nat) : ZMod p) = r.val * m + j₁.val := by
              rw [ZMod.val_natCast, Nat.mod_eq_of_lt (pairCode_lt_prime r j₁)]
            have hv2 : ZMod.val ((r.val * m + j₂.val : Nat) : ZMod p) = r.val * m + j₂.val := by
              rw [ZMod.val_natCast, Nat.mod_eq_of_lt (pairCode_lt_prime r j₂)]
            have hcode : r.val * m + j₁.val = r.val * m + j₂.val := by rw [← hv1, ← hv2, hzeq]
            exact heq (Fin.ext (by omega))
          exact zmod_affine_second_moment p S hzne
      simp_rw [hterm]
      have hsplit : ∑ j₂ : Fin m, (if j₁ = j₂ then (p - 1) * S.card else S.card * (S.card - 1)) =
          (p - 1) * S.card + ∑ j₂ ∈ Finset.univ.erase j₁, S.card * (S.card - 1) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₁)]
        simp only [↓reduceIte, Nat.add_left_cancel_iff]
        exact Finset.sum_congr rfl fun j₂ hj₂ => by simp [(Finset.mem_erase.mp hj₂).1.symm]
      rw [hsplit, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j₁),
        Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    simp_rw [hdiag_split, Finset.sum_const, Finset.card_fin, smul_eq_mul]; ring
  have hpairs_card : pairs.card = (p - 1) * p := by
    simp [pairs, Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _), ZMod.card]
  have hS_le_p : S.card ≤ p := by have := S.card_le_univ; rwa [ZMod.card] at this
  have hS_pos : 1 ≤ S.card := by omega
  have hvar_z : (∑ ab ∈ pairs, ((p : Int) * (hit ab : Int) - (m * S.card : Int)) ^ 2) =
      (p : Int) * (m : Int) * (S.card : Int) * ((p : Int) - m) * ((p : Int) - S.card) := by
    have hexp : ∀ ab, ((p : Int) * (hit ab : Int) - (m * S.card : Int)) ^ 2 =
        (p : Int) ^ 2 * (hit ab : Int) ^ 2 - 2 * (p : Int) * (m : Int) * (S.card : Int) * (hit ab : Int) +
        (m : Int) ^ 2 * (S.card : Int) ^ 2 := fun ab => by ring
    have hexp_sum : (∑ ab ∈ pairs, ((p : Int) * (hit ab : Int) - (m * S.card : Int)) ^ 2) =
        (p : Int) ^ 2 * (∑ ab ∈ pairs, (hit ab : Int) ^ 2) -
        2 * (p : Int) * (m : Int) * (S.card : Int) * (∑ ab ∈ pairs, (hit ab : Int)) +
        (pairs.card : Int) * ((m : Int) ^ 2 * (S.card : Int) ^ 2) := by
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have hz1 : (∑ ab ∈ pairs, (hit ab : Int)) = ((m * (p - 1) * S.card : Nat) : Int) := by exact_mod_cast hsum1
    have hz2 : (∑ ab ∈ pairs, (hit ab : Int) ^ 2) =
        ((m * (p - 1) * S.card + m * (m - 1) * S.card * (S.card - 1) : Nat) : Int) := by exact_mod_cast hsum2
    rw [hexp_sum, hz1, hz2, hpairs_card]
    have hp1 : ((p - 1 : Nat) : Int) = (p : Int) - 1 := by omega
    have hm1 : ((m - 1 : Nat) : Int) = (m : Int) - 1 := by omega
    have hS1 : ((S.card - 1 : Nat) : Int) = (S.card : Int) - 1 := by omega
    push_cast; rw [hp1, hm1, hS1]; ring
  have hbad_le : ((bad.card : Nat) : Int) * ((m : Int) * (S.card : Int)) ^ 2 ≤
      ∑ ab ∈ pairs, ((p : Int) * (hit ab : Int) - (m * S.card : Int)) ^ 2 := by
    have h1 : ∑ ab ∈ bad, ((p : Int) * (hit ab : Int) - (m * S.card : Int)) ^ 2 ≤
        ∑ ab ∈ pairs, ((p : Int) * (hit ab : Int) - (m * S.card : Int)) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
    have hterm : ∀ ab ∈ bad, ((p : Int) * (hit ab : Int) - (m * S.card : Int)) ^ 2 =
        ((m : Int) * (S.card : Int)) ^ 2 := fun ab hab => by
      rw [show hit ab = 0 from (Finset.mem_filter.mp hab).2]; ring
    have h2 : ∑ ab ∈ bad, ((p : Int) * (hit ab : Int) - (m * S.card : Int)) ^ 2 =
        ((bad.card : Nat) : Int) * ((m : Int) * (S.card : Int)) ^ 2 := by
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    omega
  rw [hvar_z] at hbad_le
  have hvar_nat : bad.card * (m * S.card) ^ 2 ≤ p * m * S.card * (p - m) * (p - S.card) := by
    have hp_m : ((p - m : Nat) : Int) = (p : Int) - m := by omega
    have hp_S : ((p - S.card : Nat) : Int) = (p : Int) - S.card := by omega
    have := hbad_le; rw [← hp_m, ← hp_S] at this; exact_mod_cast this
  have hpm : p - m ≤ p := Nat.sub_le p m
  have hpS : p - S.card ≤ 2 * S.card := by omega
  have hS_sq : 0 < m * S.card * S.card := Nat.mul_pos (Nat.mul_pos (by omega) hS_pos) hS_pos
  have hcomb : (bad.card * m) * (m * S.card * S.card) ≤ (2 * p ^ 2) * (m * S.card * S.card) :=
    calc (bad.card * m) * (m * S.card * S.card) = bad.card * (m * S.card) ^ 2 := by ring
      _ ≤ p * m * S.card * (p - m) * (p - S.card) := hvar_nat
      _ ≤ p * m * S.card * p * (2 * S.card) := by gcongr
      _ = (2 * p ^ 2) * (m * S.card * S.card) := by ring
  exact Nat.le_of_mul_le_mul_right hcomb hS_sq

private theorem exists_good_affine_pair {t : Nat} (ht : 1 ≤ t)
    (τ : Equiv.Perm (Fin (biksNumVars t))) :
    ∃ (T : Nat) (a : Fin (biksPrime t - 1)) (b : Fin (biksPrime t)),
      T ≤ biksNumVars t ∧
      (∀ i : Fin (unaryCC_nA (biksN t) (biksK t)), ∃ j : Fin (biksM t),
        (τ.symm (slotVar t (affineSlot t a b
          (splitVarX (unaryCC_nA (biksN t) (biksK t)) (biksN t * (biksK t - 1)) (biksN t * biksN t) i)
          j))).val < T) ∧
      (∀ k : Fin (biksN t * (biksK t - 1)), ∃ j : Fin (biksM t),
        T ≤ (τ.symm (slotVar t (affineSlot t a b
          (splitVarY (unaryCC_nA (biksN t) (biksK t)) (biksN t * (biksK t - 1)) (biksN t * biksN t) k)
          j))).val) := by
  let p := biksPrime t; let m := biksM t; let n := biksN t; let k := biksK t
  let nA := unaryCC_nA n k; let nB := n * (k - 1); let nZ := n * n
  obtain ⟨T, hT_le, hT_card⟩ := exists_slot_median τ
  let S_left : Finset (ZMod p) :=
    Finset.univ.filter fun z => (τ.symm (slotVar t ⟨z.val, ZMod.val_lt z⟩)).val < T
  let S_right : Finset (ZMod p) :=
    Finset.univ.filter fun z => T ≤ (τ.symm (slotVar t ⟨z.val, ZMod.val_lt z⟩)).val
  have hS_left_card : S_left.card = p / 2 := by
    rw [← hT_card]
    refine Finset.card_bij (fun z _ => ⟨z.val, ZMod.val_lt z⟩)
      (fun z hz => by simpa [S_left] using hz) (fun z₁ _ z₂ _ h => ZMod.val_injective p (congrArg Fin.val h))
      (fun y hy => have hvy : ((y.val : ZMod p)).val = y.val := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt y.isLt]
        ⟨(y.val : ZMod p), by
          simp only [S_left, Finset.mem_filter, Finset.mem_univ, true_and]
          have hfin : (⟨ZMod.val (y.val : ZMod p), ZMod.val_lt _⟩ : Fin (biksPrime t)) = y := Fin.ext hvy
          rw [congrArg (fun u : Fin (biksPrime t) => (τ.symm (slotVar t u)).val) hfin]
          exact (Finset.mem_filter.mp hy).2, Fin.ext hvy⟩)
  have hS_right_card : p / 2 ≤ S_right.card := by
    have hdisj : Disjoint S_left S_right := Finset.disjoint_left.mpr fun z h1 h2 => by
      simp only [S_left, S_right, Finset.mem_filter] at h1 h2; omega
    have hunion : S_left ∪ S_right = Finset.univ := by
      ext z; simp only [S_left, S_right, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact lt_or_ge _ T
    have hsum : S_left.card + S_right.card = p := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, ZMod.card]
    omega
  let pairs := (Finset.univ.erase (0 : ZMod p)) ×ˢ (Finset.univ : Finset (ZMod p))
  let badS (S : Finset (ZMod p)) (r : Fin (biksV t)) := pairs.filter fun ab =>
    ((Finset.univ : Finset (Fin m)).filter fun j => ab.1 * ((r.val * m + j.val : Nat) : ZMod p) + ab.2 ∈ S).card = 0
  let badAll := (Finset.univ.biUnion fun i : Fin nA => badS S_left (splitVarX nA nB nZ i)) ∪
    (Finset.univ.biUnion fun q : Fin nB => badS S_right (splitVarY nA nB nZ q))
  have hp_lo := biksPrime_lower t; have hV_pos := biksV_pos ht
  have hpairs : pairs.card = (p - 1) * p := by
    simp [pairs, Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _), ZMod.card]
  have hbad_bound : badAll.card * m < pairs.card * m := by
    have h1 : badAll.card ≤ (∑ i : Fin nA, (badS S_left (splitVarX nA nB nZ i)).card) +
        (∑ q : Fin nB, (badS S_right (splitVarY nA nB nZ q)).card) :=
      le_trans (Finset.card_union_le _ _) (Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le)
    have h2 : badAll.card * m ≤ (∑ i : Fin nA, (badS S_left (splitVarX nA nB nZ i)).card * m) +
        (∑ q : Fin nB, (badS S_right (splitVarY nA nB nZ q)).card * m) := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.add_mul]; exact Nat.mul_le_mul_right m h1
    have hX_le : ∑ i : Fin nA, (badS S_left (splitVarX nA nB nZ i)).card * m ≤ nA * (2 * p ^ 2) :=
      calc ∑ i : Fin nA, (badS S_left (splitVarX nA nB nZ i)).card * m
          ≤ ∑ _i : Fin nA, 2 * p ^ 2 := Finset.sum_le_sum fun i _ =>
            chebyshev_var_bound ht S_left (by omega) (splitVarX nA nB nZ i)
        _ = nA * (2 * p ^ 2) := by simp
    have hY_le : ∑ q : Fin nB, (badS S_right (splitVarY nA nB nZ q)).card * m ≤ nB * (2 * p ^ 2) :=
      calc ∑ q : Fin nB, (badS S_right (splitVarY nA nB nZ q)).card * m
          ≤ ∑ _q : Fin nB, 2 * p ^ 2 := Finset.sum_le_sum fun q _ =>
            chebyshev_var_bound ht S_right hS_right_card (splitVarY nA nB nZ q)
        _ = nB * (2 * p ^ 2) := by simp
    have hAB_le : nA + nB ≤ biksV t := by dsimp [nA, nB, biksV, unaryCCTotalVars, n, k, biksN, biksK]; omega
    have hstrict : biksV t * (2 * p ^ 2) < (p - 1) * p * m := by
      dsimp [m, biksM]
      have hmul1 : 2 * p < 4 * (p - 1) := by omega
      calc biksV t * (2 * p ^ 2) = (biksV t * p) * (2 * p) := by ring
        _ < (biksV t * p) * (4 * (p - 1)) := Nat.mul_lt_mul_of_pos_left hmul1 (Nat.mul_pos hV_pos (by omega))
        _ = (p - 1) * p * (4 * biksV t) := by ring
    calc badAll.card * m ≤ nA * (2 * p ^ 2) + nB * (2 * p ^ 2) := le_trans h2 (Nat.add_le_add hX_le hY_le)
      _ = (nA + nB) * (2 * p ^ 2) := by ring
      _ ≤ biksV t * (2 * p ^ 2) := Nat.mul_le_mul_right _ hAB_le
      _ < pairs.card * m := by rw [hpairs]; exact hstrict
  have hnonempty : (pairs \ badAll).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hemp
    have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
    have := Nat.lt_of_mul_lt_mul_right hbad_bound; omega
  obtain ⟨⟨aZ, bZ⟩, hab⟩ := hnonempty
  have hab_pairs : (aZ, bZ) ∈ pairs := (Finset.mem_sdiff.mp hab).1
  have hab_not_bad : (aZ, bZ) ∉ badAll := (Finset.mem_sdiff.mp hab).2
  have ha_val_pos : 0 < aZ.val := Nat.pos_of_ne_zero fun h =>
    (by simp [pairs] at hab_pairs; exact hab_pairs : aZ ≠ 0) (ZMod.val_injective p (by simpa using h))
  let a : Fin (p - 1) := ⟨aZ.val - 1, by have := ZMod.val_lt aZ; omega⟩
  let b : Fin p := ⟨bZ.val, ZMod.val_lt bZ⟩
  have haff_eq : ∀ (r : Fin (biksV t)) (j : Fin m),
      ((aZ * ((r.val * m + j.val : Nat) : ZMod p) + bZ).val) = (affineSlot t a b r j).val := by
    intro r j; dsimp [affineSlot, a, b]; rw [Nat.sub_add_cancel ha_val_pos]
    have hz : aZ * ((r.val * m + j.val : Nat) : ZMod p) + bZ =
        (((aZ.val * (r.val * m + j.val) + bZ.val : Nat)) : ZMod p) := by
      push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rw [hz, ZMod.val_natCast]
  have hpick : ∀ (S : Finset (ZMod p)) (r : Fin (biksV t)), (aZ, bZ) ∉ badS S r →
      ∃ j : Fin m, aZ * ((r.val * m + j.val : Nat) : ZMod p) + bZ ∈ S := fun S r hnot => by
    have hpos : 0 < ((Finset.univ : Finset (Fin m)).filter fun j =>
        aZ * ((r.val * m + j.val : Nat) : ZMod p) + bZ ∈ S).card := by
      by_contra hc; exact hnot (Finset.mem_filter.mpr ⟨hab_pairs, Nat.le_zero.mp (Nat.le_of_not_lt hc)⟩)
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
    exact ⟨j, (Finset.mem_filter.mp hj).2⟩
  refine ⟨T, a, b, hT_le, ?_, ?_⟩
  · intro i
    obtain ⟨j, hj⟩ := hpick S_left _ fun hm =>
      hab_not_bad (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hm⟩))
    simp only [S_left, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨j, by rwa [show (⟨_, ZMod.val_lt _⟩ : Fin p) = affineSlot t a b _ j from Fin.ext (haff_eq _ _)] at hj⟩
  · intro q
    obtain ⟨j, hj⟩ := hpick S_right _ fun hm =>
      hab_not_bad (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ _, hm⟩))
    simp only [S_right, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨j, by rwa [show (⟨_, ZMod.val_lt _⟩ : Fin p) = affineSlot t a b _ j from Fin.ext (haff_eq _ _)] at hj⟩

private noncomputable def pullbackOrderFromEmb {m N : Nat} (τ : Equiv.Perm (Fin N))
    (emb : Fin m → Fin N) (hinj : Function.Injective emb) : Equiv.Perm (Fin m) :=
  let S : Finset (Fin N) := Finset.univ.image (fun r => τ.symm (emb r))
  have hcard : S.card = m := by
    rw [Finset.card_image_of_injective _ (fun r₁ r₂ h => hinj (τ.symm.injective h)),
      Finset.card_univ, Fintype.card_fin]
  let o : Fin m ≃o S := S.orderIsoOfFin hcard
  let e : Fin m ≃ S := Equiv.ofBijective
    (fun r => ⟨τ.symm (emb r), Finset.mem_image_of_mem _ (Finset.mem_univ r)⟩)
    ⟨fun r₁ r₂ h => hinj (τ.symm.injective (congrArg Subtype.val h)),
     fun ⟨y, hy⟩ => by
       obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hy
       exact ⟨r, Subtype.ext hr⟩⟩
  (e.trans o.symm.toEquiv).symm

private theorem pullbackOrderFromEmb_mono {m N : Nat} (τ : Equiv.Perm (Fin N))
    (emb : Fin m → Fin N) (hinj : Function.Injective emb) :
    ∀ u v : Fin m, (τ.symm (emb u)).val < (τ.symm (emb v)).val →
      ((pullbackOrderFromEmb τ emb hinj).symm u).val <
        ((pullbackOrderFromEmb τ emb hinj).symm v).val := by
  intro u v huv
  let S : Finset (Fin N) := Finset.univ.image (fun r => τ.symm (emb r))
  have hcard : S.card = m := by
    rw [Finset.card_image_of_injective _ (fun r₁ r₂ h => hinj (τ.symm.injective h)),
      Finset.card_univ, Fintype.card_fin]
  change ((S.orderIsoOfFin hcard).symm ⟨τ.symm (emb u), _⟩).val <
      ((S.orderIsoOfFin hcard).symm ⟨τ.symm (emb v), _⟩).val
  exact Fin.lt_def.mp ((S.orderIsoOfFin hcard).symm.lt_iff_lt.mpr huv)

private theorem mem_orifyClauseAcc_pref {t : Nat} (a : Fin (biksPrime t - 1)) (b : Fin (biksPrime t)) :
    ∀ (cl : Clause (biksV t)) (pref d : Clause (biksNumVars t)),
      d ∈ orifyClauseAcc t a b pref cl → pref ⊆ d := by
  intro cl
  induction cl with
  | nil =>
      intro pref d hd
      simp only [orifyClauseAcc, List.mem_singleton] at hd
      subst hd
      exact List.Subset.refl _
  | cons lt₀ rs ih =>
      intro pref d hd
      rcases lt₀ with ⟨r, sg⟩
      cases sg with
      | true =>
          dsimp only [orifyClauseAcc] at hd
          exact fun x hx => ih _ d hd (List.mem_append_left _ hx)
      | false =>
          dsimp only [orifyClauseAcc] at hd
          obtain ⟨j, _, hdj⟩ := List.mem_flatMap.mp hd
          exact fun x hx => ih _ d hdj (List.mem_append_left _ hx)

/-- **All-Orders Fixed-Order Exponential Lower Bound for `biksReorderSepCNF`:**
For **every** parameter `t ≥ 8` and **every** fixed variable order `τ : Equiv.Perm (Fin (biksNumVars t))`,
every `OBDD(∧, ∃)` refutation `P : OBDDProjProof τ (biksReorderSepCNF t)` has total OBDD size at
least `2 ^ (t / 4 - 1)`. -/
theorem obddProj_biksReorderSep_exp_lower_bound {t : Nat} (ht8 : 8 ≤ t)
    (τ : Equiv.Perm (Fin (biksNumVars t)))
    (P : OBDDProjProof τ (biksReorderSepCNF t)) :
    2 ^ (t / 4 - 1) ≤ P.totalSize := by
  have ht1 : 1 ≤ t := by omega
  have hk2 := biksK_ge_two ht1
  let n := biksN t
  let k := biksK t
  let nA := unaryCC_nA n k
  let nB := n * (k - 1)
  let nZ := n * n
  let V := biksV t
  let m := biksM t
  have hm_pos : 0 < m := by have := biksV_pos ht1; dsimp [m, biksM]; omega
  obtain ⟨T, a, b, _, hX, hY⟩ := exists_good_affine_pair ht1 τ
  let jX : Fin nA → Fin m := fun i => Classical.choose (hX i)
  let jY : Fin nB → Fin m := fun q => Classical.choose (hY q)
  let chosenJ (r : Fin V) : Fin m :=
    if h1 : r.val < nA then jX ⟨r.val, h1⟩
    else if h2 : r.val < nA + nB then jY ⟨r.val - nA, by omega⟩
    else ⟨0, hm_pos⟩
  let emb (r : Fin V) : Fin (biksNumVars t) := slotVar t (affineSlot t a b r (chosenJ r))
  have hemb_inj : Function.Injective emb := by
    intro r₁ r₂ h
    exact (affineSlot_inj a b (slotVar_inj h)).1
  let π_small := pullbackOrderFromEmb τ emb hemb_inj
  have hmono : ∀ u v : Fin V, (τ.symm (emb u)).val < (τ.symm (emb v)).val →
      (π_small.symm u).val < (π_small.symm v).val :=
    pullbackOrderFromEmb_mono τ emb hemb_inj
  have hX_lt : ∀ i : Fin nA,
      (τ.symm (emb (splitVarX nA nB nZ i))).val < T := by
    intro i
    have hspec := Classical.choose_spec (hX i)
    have hr : (splitVarX nA nB nZ i).val < nA := i.isLt
    have hch : chosenJ (splitVarX nA nB nZ i) = jX i := by
      dsimp [chosenJ]
      simp only [hr, ↓reduceDIte]
      rfl
    dsimp [emb]
    rw [hch]
    exact hspec
  have hY_ge : ∀ q : Fin nB,
      T ≤ (τ.symm (emb (splitVarY nA nB nZ q))).val := by
    intro q
    have hspec := Classical.choose_spec (hY q)
    have h1 : ¬ (splitVarY nA nB nZ q).val < nA := by dsimp [splitVarY]; omega
    have h2 : (splitVarY nA nB nZ q).val < nA + nB := by dsimp [splitVarY]; omega
    have hch : chosenJ (splitVarY nA nB nZ q) = jY q := by
      dsimp [chosenJ]
      simp only [h1, h2, ↓reduceDIte]
      congr 1; exact Fin.ext (by dsimp [splitVarY]; omega)
    dsimp [emb]
    rw [hch]
    exact hspec
  have hXY : XBeforeY nA nB nZ π_small := by
    intro i q
    exact hmono _ _ (lt_of_lt_of_le (hX_lt i) (hY_ge q))
  let base : Assignment (biksNumVars t) := fun v => decide (v = selVar t a b)
  let cnfSmall := (unaryCCSplitCNF n k).toCNF
  let c0 : Clause V := [⟨uVarCnt n k ⟨0, Nat.succ_pos n⟩ ⟨1, by dsimp [k]; omega⟩, false⟩]
  have hc0_mem : c0 ∈ cnfSmall := by
    dsimp [cnfSmall, SplitCNF.toCNF, unaryCCSplitCNF, unaryCCClausesA]
    apply List.mem_append_left
    apply List.mem_append_left
    apply List.mem_append_left
    apply List.mem_append_left
    exact List.mem_map.mpr ⟨⟨0, by omega⟩, List.mem_finRange _, rfl⟩
  let matchesChosen (cl : Clause V) (c' : Clause (biksNumVars t)) : Bool :=
    decide (c' ∈ orifyClauseAcc t a b [⟨selVar t a b, false⟩] cl ∧
      ∀ r : Fin V, ∀ j : Fin m,
        (⟨slotVar t (affineSlot t a b r j), false⟩ : Lit (biksNumVars t)) ∈ c' → j = chosenJ r)
  let mapClause (c' : Clause (biksNumVars t)) : Clause V :=
    (cnfSmall.find? (fun cl => matchesChosen cl c')).getD c0
  have hclause : ∀ C ∈ biksReorderSepCNF t, mapClause C ∈ cnfSmall ∧
      ∀ x : Assignment V, (mapClause C).eval x = true → C.eval (liftAssign emb base x) = true := by
    intro C hC
    have hmem_map : mapClause C ∈ cnfSmall := by
      dsimp only [mapClause]
      cases hf : cnfSmall.find? (fun cl => matchesChosen cl C) with
      | none => exact hc0_mem
      | some cl => exact List.mem_of_find?_eq_some hf
    refine ⟨hmem_map, fun x hmap => ?_⟩
    have hmem_sel : ∀ c' ∈ biksReorderSepCNF t,
        c' = selAnyClause t ∨
        ∃ a' b' cl, cl ∈ cnfSmall ∧ c' ∈ orifyClauseAcc t a' b' [⟨selVar t a' b', false⟩] cl := by
      intro c' hc'
      rcases List.mem_cons.mp hc' with rfl | hrest
      · exact Or.inl rfl
      · obtain ⟨a', _, hrest1⟩ := List.mem_flatMap.mp hrest
        obtain ⟨b', _, hrest2⟩ := List.mem_flatMap.mp hrest1
        obtain ⟨cl, hcl, hc'cl⟩ := List.mem_flatMap.mp hrest2
        exact Or.inr ⟨a', b', cl, hcl, hc'cl⟩
    rcases hmem_sel C hC with rfl | ⟨a', b', cl, hcl_mem, hC_acc⟩
    · simp only [selAnyClause, Clause.eval, List.any_eq_true, List.mem_flatMap, List.mem_map,
        List.mem_finRange, true_and]
      refine ⟨⟨selVar t a b, true⟩, ⟨a, b, rfl⟩, ?_⟩
      have hne_emb : ∀ r, emb r ≠ selVar t a b := fun r => (selVar_ne_slotVar a b _).symm
      dsimp only [Lit.eval]
      rw [liftAssign_of_not_range base x hne_emb]
      simp [base]
    · dcases heq_ab : a' = a ∧ b' = b
      · obtain ⟨ha_eq, hb_eq⟩ := heq_ab
        subst a'; subst b'
        have hpos_kept : ∀ (cl0 : Clause V) (pref : Clause (biksNumVars t))
            (c'' : Clause (biksNumVars t)),
            c'' ∈ orifyClauseAcc t a b pref cl0 →
            ∀ r : Fin V, ⟨r, true⟩ ∈ cl0 →
              ⟨slotVar t (affineSlot t a b r (chosenJ r)), true⟩ ∈ c'' := by
          intro cl0
          induction cl0 with
          | nil => intro pref c'' _ r hr; cases hr
          | cons lt₀ rest ih =>
              intro pref c'' hc'' r hr
              rcases lt₀ with ⟨r0, sg0⟩
              rcases List.mem_cons.mp hr with heq | hrest
              · rcases heq with ⟨rfl, rfl⟩
                dsimp only [orifyClauseAcc] at hc''
                apply mem_orifyClauseAcc_pref a b rest _ c'' hc''
                apply List.mem_append_right
                exact List.mem_map.mpr ⟨chosenJ r, List.mem_finRange _, rfl⟩
              · cases sg0 with
                | true => exact ih _ c'' hc'' r hrest
                | false =>
                    obtain ⟨j0, _, hc''j⟩ := List.mem_flatMap.mp hc''
                    exact ih _ c'' hc''j r hrest
        dcases hbad_neg : ∃ r : Fin V, ∃ j : Fin m,
            (⟨slotVar t (affineSlot t a b r j), false⟩ : Lit (biksNumVars t)) ∈ C ∧ j ≠ chosenJ r
        · obtain ⟨r, j, hlmem, hjne⟩ := hbad_neg
          simp only [Clause.eval, List.any_eq_true]
          refine ⟨⟨slotVar t (affineSlot t a b r j), false⟩, hlmem, ?_⟩
          have hnot_emb : ∀ u : Fin V, emb u ≠ slotVar t (affineSlot t a b r j) := by
            intro u hu
            have h1 := affineSlot_inj a b (slotVar_inj hu)
            have hr_eq : u = r := h1.1
            subst hr_eq
            exact hjne h1.2.symm
          have hnot_sel : slotVar t (affineSlot t a b r j) ≠ selVar t a b :=
            (selVar_ne_slotVar a b _).symm
          dsimp only [Lit.eval]
          rw [liftAssign_of_not_range base x hnot_emb]
          simp [base, hnot_sel]
        · push Not at hbad_neg
          have hmatch_cl : matchesChosen cl C = true := by
            simp only [matchesChosen, decide_eq_true_eq]
            exact ⟨hC_acc, hbad_neg⟩
          have hfind_some : ∃ cl', cnfSmall.find? (fun c => matchesChosen c C) = some cl' ∧
              matchesChosen cl' C = true := by
            cases hf : cnfSmall.find? (fun c => matchesChosen c C) with
            | none =>
                exfalso
                have := List.find?_eq_none.mp hf cl hcl_mem
                rw [hmatch_cl] at this
                exact this rfl
            | some cl' =>
                exact ⟨cl', rfl, List.find?_some (p := fun c => matchesChosen c C) hf⟩
          obtain ⟨cl', hf_eq, hmatch'⟩ := hfind_some
          have hmap_eq : mapClause C = cl' := by dsimp [mapClause]; rw [hf_eq]; rfl
          rw [hmap_eq] at hmap
          simp only [matchesChosen, decide_eq_true_eq] at hmatch'
          obtain ⟨hcl'_acc, hcl'_neg⟩ := hmatch'
          simp only [Clause.eval, List.any_eq_true] at hmap ⊢
          obtain ⟨⟨r, sg⟩, hlit_mem, hlit_val⟩ := hmap
          cases sg with
          | true =>
              refine ⟨⟨emb r, true⟩, hpos_kept cl' [⟨selVar t a b, false⟩] C hcl'_acc r hlit_mem, ?_⟩
              have hval : (liftAssign emb base x) (emb r) = x r := liftAssign_emb hemb_inj base x r
              simpa [Lit.eval, hval] using hlit_val
          | false =>
              have hneg_kept : ∀ (cl0 : Clause V) (pref : Clause (biksNumVars t))
                  (c'' : Clause (biksNumVars t)),
                  c'' ∈ orifyClauseAcc t a b pref cl0 →
                  ∀ r : Fin V, ⟨r, false⟩ ∈ cl0 →
                    ∃ j : Fin m, ⟨slotVar t (affineSlot t a b r j), false⟩ ∈ c'' := by
                intro cl0
                induction cl0 with
                | nil => intro _ _ _ _ hr; cases hr
                | cons l0 rs0 ih =>
                    intro pref c'' hc'' r hr
                    rcases l0 with ⟨r0, sg0⟩
                    rcases List.mem_cons.mp hr with heq | hrest
                    · rcases heq with ⟨rfl, rfl⟩
                      obtain ⟨j, _, hc''j⟩ := List.mem_flatMap.mp hc''
                      exact ⟨j, mem_orifyClauseAcc_pref a b rs0 _ c'' hc''j
                        (List.mem_append_right _ List.mem_cons_self)⟩
                    · cases sg0 with
                      | true => exact ih _ c'' hc'' r hrest
                      | false =>
                          obtain ⟨j0, _, hc''j⟩ := List.mem_flatMap.mp hc''
                          exact ih _ c'' hc''j r hrest
              obtain ⟨j, hj_mem⟩ := hneg_kept cl' [⟨selVar t a b, false⟩] C hcl'_acc r hlit_mem
              have hj_eq : j = chosenJ r := hcl'_neg r j hj_mem
              subst hj_eq
              refine ⟨⟨emb r, false⟩, hj_mem, ?_⟩
              have hval : (liftAssign emb base x) (emb r) = x r := liftAssign_emb hemb_inj base x r
              simpa [Lit.eval, hval] using hlit_val
      · have hsel_mem : (⟨selVar t a' b', false⟩ : Lit (biksNumVars t)) ∈ C :=
          mem_orifyClauseAcc_pref a' b' cl [⟨selVar t a' b', false⟩] C hC_acc List.mem_cons_self
        simp only [Clause.eval, List.any_eq_true]
        refine ⟨⟨selVar t a' b', false⟩, hsel_mem, ?_⟩
        have hnot_emb : ∀ u : Fin V, emb u ≠ selVar t a' b' := fun u => (selVar_ne_slotVar a' b' _).symm
        have hneq_sel : selVar t a' b' ≠ selVar t a b := by
          intro h
          obtain ⟨ha, hb⟩ := selVar_inj h
          exact heq_ab ⟨ha, hb⟩
        dsimp only [Lit.eval]
        rw [liftAssign_of_not_range base x hnot_emb]
        simp [base, hneq_sel]
  let P_small := pullbackOBDDProjProof emb base mapClause hemb_inj hmono hclause P
  have hlow := unaryCC_obddProj_exp_lower_bound ht8 (le_refl (biksN t)) hXY P_small
  have hsz := pullbackOBDDProjProof_totalSize emb base mapClause hemb_inj hmono hclause P
  exact le_trans hlow.2 hsz.le

/-! ### Polynomial-Size `OBDD(∧, ∃, reorder)` Refutation of `biksReorderSepCNF` -/

private def permOfNodupList {N : Nat} (L : List (Fin N)) (hnod : L.Nodup)
    (hmem : ∀ v : Fin N, v ∈ L) : Equiv.Perm (Fin N) :=
  have hlen : L.length = N := by
    have hfin : L.toFinset = Finset.univ := by
      ext v; simp [hmem v]
    have hcard : L.toFinset.card = L.length := List.toFinset_card_of_nodup hnod
    rw [← hcard, hfin, Finset.card_univ, Fintype.card_fin]
  { toFun := fun idx => L[idx.val]'(idx.isLt.trans_eq hlen.symm)
    invFun := fun v => ⟨L.idxOf v, (List.idxOf_lt_length_of_mem (hmem v)).trans_eq hlen⟩
    left_inv := fun idx => by
      have hhi := idx.isLt.trans_eq hlen.symm
      have hidx_lt : L.idxOf L[idx.val] < L.length :=
        List.idxOf_lt_length_of_mem (List.getElem_mem hhi)
      have hget : L[L.idxOf L[idx.val]] = L[idx.val] := List.getElem_idxOf hidx_lt
      exact Fin.ext (hnod.getElem_inj.mp hget)
    right_inv := fun v => List.getElem_idxOf (List.idxOf_lt_length_of_mem (hmem v)) }

private theorem permOfNodupList_symm_getElem {N : Nat} (L : List (Fin N)) (hnod : L.Nodup)
    (hmem : ∀ v : Fin N, v ∈ L) (idx : Nat) (hidx : idx < N) :
    have hlen : L.length = N := by
      have hfin : L.toFinset = Finset.univ := by ext v; simp [hmem v]
      have hcard : L.toFinset.card = L.length := List.toFinset_card_of_nodup hnod
      rw [← hcard, hfin, Finset.card_univ, Fintype.card_fin]
    ((permOfNodupList L hnod hmem).symm (L[idx]'(hidx.trans_eq hlen.symm))).val = idx := by
  intro hlen
  dsimp only [permOfNodupList, Equiv.coe_fn_symm_mk]
  have hhi := hidx.trans_eq hlen.symm
  have hidx_lt : L.idxOf L[idx] < L.length :=
    List.idxOf_lt_length_of_mem (List.getElem_mem hhi)
  have hget : L[L.idxOf L[idx]] = L[idx] := List.getElem_idxOf hidx_lt
  exact hnod.getElem_inj.mp hget

private def piABPrefix {t : Nat} (ht : 1 ≤ t) (a : Fin (biksPrime t - 1))
    (b : Fin (biksPrime t)) : List (Fin (biksNumVars t)) :=
  let ord := vertexOrder (biksN t) (biksK t) (biksK_ge_two ht)
  selVar t a b ::
    ((List.finRange (biksV t)).flatMap fun lvl =>
      (List.finRange (biksM t)).map fun j =>
        slotVar t (affineSlot t a b (ord lvl) j))

private theorem piABPrefix_length {t : Nat} (ht : 1 ≤ t) (a : Fin (biksPrime t - 1))
    (b : Fin (biksPrime t)) :
    (piABPrefix ht a b).length = 1 + biksV t * biksM t := by
  dsimp only [piABPrefix]
  rw [List.length_cons, List.length_flatMap]
  simp only [List.length_map, List.length_finRange, List.map_const', List.sum_replicate,
    smul_eq_mul]
  rw [Nat.add_comm]

private theorem piABPrefix_nodup {t : Nat} (ht : 1 ≤ t) (a : Fin (biksPrime t - 1))
    (b : Fin (biksPrime t)) : (piABPrefix ht a b).Nodup := by
  let ord := vertexOrder (biksN t) (biksK t) (biksK_ge_two ht)
  dsimp only [piABPrefix]
  rw [List.nodup_cons]
  refine ⟨?_, ?_⟩
  · intro hm
    obtain ⟨lvl, _, hm1⟩ := List.mem_flatMap.mp hm
    obtain ⟨j, _, hj⟩ := List.mem_map.mp hm1
    exact selVar_ne_slotVar a b _ hj.symm
  · rw [List.nodup_flatMap]
    refine ⟨fun lvl _ => List.Nodup.map ?_ (List.nodup_finRange _), ?_⟩
    · intro j₁ j₂ hj
      exact (affineSlot_inj a b (slotVar_inj hj)).2
    · rw [List.pairwise_iff_getElem]
      intro i₁ i₂ h1 h2 hlt
      dsimp [Function.onFun]
      rw [List.disjoint_left]
      intro v hv₁ hv₂
      obtain ⟨j₁, _, rfl⟩ := List.mem_map.mp hv₁
      obtain ⟨j₂, _, hj2⟩ := List.mem_map.mp hv₂
      have hr := (affineSlot_inj a b (slotVar_inj hj2)).1
      let fr := List.finRange (biksV t)
      have hl_eq : fr[i₁]'h1 = fr[i₂]'h2 := ord.injective hr.symm
      have hv_eq : i₁ = i₂ := by simpa [fr, List.getElem_finRange, Fin.ext_iff] using hl_eq
      omega

private def piABList {t : Nat} (ht : 1 ≤ t) (a : Fin (biksPrime t - 1))
    (b : Fin (biksPrime t)) : List (Fin (biksNumVars t)) :=
  let pref := piABPrefix ht a b
  let otherSlots :=
    ((List.finRange (biksPrime t)).filter fun y => !(slotVar t y ∈ pref)).map (slotVar t)
  let allSels := (List.finRange (biksPrime t - 1)).flatMap fun a' =>
    (List.finRange (biksPrime t)).map fun b' => selVar t a' b'
  let otherSels := allSels.filter fun v => v ≠ selVar t a b
  pref ++ otherSlots ++ otherSels

private theorem piABList_nodup {t : Nat} (ht : 1 ≤ t) (a : Fin (biksPrime t - 1))
    (b : Fin (biksPrime t)) : (piABList ht a b).Nodup := by
  dsimp only [piABList]
  have h1 : (piABPrefix ht a b).Nodup := piABPrefix_nodup ht a b
  have h2 : (((List.finRange (biksPrime t)).filter fun y =>
      !(slotVar t y ∈ piABPrefix ht a b)).map (slotVar t)).Nodup :=
    List.Nodup.map (fun _ _ => slotVar_inj) (List.Nodup.filter _ (List.nodup_finRange _))
  have h12 : (piABPrefix ht a b ++ ((List.finRange (biksPrime t)).filter fun y =>
      !(slotVar t y ∈ piABPrefix ht a b)).map (slotVar t)).Nodup := by
    rw [List.nodup_append]
    refine ⟨h1, h2, fun v₁ hv₁ v₂ hv₂ heq => ?_⟩
    subst heq
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hv₂
    have hyf := (List.mem_filter.mp hy).2
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hyf
    exact hyf hv₁
  have hallSels : ((List.finRange (biksPrime t - 1)).flatMap fun a' =>
      (List.finRange (biksPrime t)).map fun b' => selVar t a' b').Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun a' _ => List.Nodup.map (fun _ _ h => (selVar_inj h).2) (List.nodup_finRange _), ?_⟩
    rw [List.pairwise_iff_getElem]
    intro i₁ i₂ h1 h2 hlt
    dsimp [Function.onFun]
    rw [List.disjoint_left]
    intro v hv₁ hv₂
    obtain ⟨b₁, _, rfl⟩ := List.mem_map.mp hv₁
    obtain ⟨b₂, _, hb2⟩ := List.mem_map.mp hv₂
    let fr := List.finRange (biksPrime t - 1)
    have ha_eq : fr[i₁]'h1 = fr[i₂]'h2 := (selVar_inj hb2).1.symm
    have hi_eq : i₁ = i₂ := by simpa [fr, List.getElem_finRange, Fin.ext_iff] using ha_eq
    omega
  have h3 := List.Nodup.filter (fun v : Fin (biksNumVars t) => decide (v ≠ selVar t a b)) hallSels
  rw [List.nodup_append]
  refine ⟨h12, h3, fun v₁ hv₁ v₂ hv₂ heq => ?_⟩
  subst heq
  have hv2' := (List.mem_filter.mp hv₂).1
  obtain ⟨a', _, hm'⟩ := List.mem_flatMap.mp hv2'
  obtain ⟨b', _, rfl⟩ := List.mem_map.mp hm'
  have hne_ab : selVar t a' b' ≠ selVar t a b := by
    simpa using (List.mem_filter.mp hv₂).2
  rcases List.mem_append.mp hv₁ with hp | hs
  · rcases List.mem_cons.mp hp with heq | hsl
    · exact hne_ab heq
    · obtain ⟨lvl, _, hm1⟩ := List.mem_flatMap.mp hsl
      obtain ⟨j, _, hj⟩ := List.mem_map.mp hm1
      exact selVar_ne_slotVar a' b' _ hj.symm
  · obtain ⟨y, _, hy⟩ := List.mem_map.mp hs
    exact selVar_ne_slotVar a' b' y hy.symm

private theorem piABList_mem {t : Nat} (ht : 1 ≤ t) (a : Fin (biksPrime t - 1))
    (b : Fin (biksPrime t)) (v : Fin (biksNumVars t)) : v ∈ piABList ht a b := by
  dsimp only [piABList]
  have hp := biksPrime_lower t
  dcases hv_lt : v.val < (biksPrime t - 1) * biksPrime t
  · let a' : Fin (biksPrime t - 1) :=
      ⟨v.val / biksPrime t, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hv_lt)⟩
    let b' : Fin (biksPrime t) := ⟨v.val % biksPrime t, Nat.mod_lt _ (by omega)⟩
    have hveq : v = selVar t a' b' := Fin.ext (by
      dsimp [selVar, a', b']; have := Nat.div_add_mod v.val (biksPrime t)
      rw [Nat.mul_comm] at this; omega)
    rw [hveq]
    dcases heq : selVar t a' b' = selVar t a b
    · rw [heq]; exact List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)
    · exact List.mem_append_right _ (List.mem_filter.mpr
        ⟨List.mem_flatMap.mpr ⟨a', List.mem_finRange _, List.mem_map.mpr ⟨b', List.mem_finRange _, rfl⟩⟩,
          decide_eq_true heq⟩)
  · have hmul : (biksPrime t - 1) * biksPrime t + biksPrime t = biksPrime t * biksPrime t := by
      cases h : biksPrime t with | zero => omega | succ q => simp [Nat.succ_mul]
    have hv_lt2 : v.val < biksPrime t * biksPrime t := v.isLt
    let y : Fin (biksPrime t) := ⟨v.val - (biksPrime t - 1) * biksPrime t, by omega⟩
    rw [show v = slotVar t y from Fin.ext (by dsimp [slotVar, y]; omega)]
    dcases hpref : slotVar t y ∈ piABPrefix ht a b
    · exact List.mem_append_left _ (List.mem_append_left _ hpref)
    · exact List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.mpr ⟨y, List.mem_filter.mpr ⟨List.mem_finRange _, by simp [decide_eq_false hpref]⟩, rfl⟩))

/-- `(a, b)`-aligned variable order `piAB`: places `selVar t a b` at rank `0`, then
`slotVar t (affineSlot t a b (vertexOrder ... lvl) j)` contiguously for each `lvl < V` and `j < m`,
followed by the remaining slots and selectors. -/
private def piAB {t : Nat} (ht : 1 ≤ t) (a : Fin (biksPrime t - 1))
    (b : Fin (biksPrime t)) : Equiv.Perm (Fin (biksNumVars t)) :=
  permOfNodupList (piABList ht a b) (piABList_nodup ht a b) (piABList_mem ht a b)

private theorem piABList_length {t : Nat} (ht : 1 ≤ t) (a : Fin (biksPrime t - 1))
    (b : Fin (biksPrime t)) : (piABList ht a b).length = biksNumVars t := by
  have hfin : (piABList ht a b).toFinset = Finset.univ := by ext v; simp [piABList_mem ht a b v]
  rw [← List.toFinset_card_of_nodup (piABList_nodup ht a b), hfin, Finset.card_univ, Fintype.card_fin]

private theorem piAB_selVar_rank {t : Nat} (ht : 1 ≤ t) (a : Fin (biksPrime t - 1))
    (b : Fin (biksPrime t)) : ((piAB ht a b).symm (selVar t a b)).val = 0 := by
  have hp := biksPrime_lower t
  have hpos : 0 < biksNumVars t := by dsimp [biksNumVars]; nlinarith
  have hget : (let L := piABList ht a b; L[0]'(by rw [piABList_length]; exact hpos)) = selVar t a b := by
    simp [piABList, piABPrefix]
  have hr := permOfNodupList_symm_getElem (piABList ht a b) (piABList_nodup ht a b)
    (piABList_mem ht a b) 0 hpos
  dsimp only [piAB]; simpa [hget] using hr

private theorem piAB_slot_rank {t : Nat} (ht : 1 ≤ t) (a : Fin (biksPrime t - 1))
    (b : Fin (biksPrime t)) (lvl : Fin (biksV t)) (j : Fin (biksM t)) :
    let ord := vertexOrder (biksN t) (biksK t) (biksK_ge_two ht)
    ((piAB ht a b).symm (slotVar t (affineSlot t a b (ord lvl) j))).val =
      1 + lvl.val * biksM t + j.val := by
  intro ord
  have hlt_pref : 1 + lvl.val * biksM t + j.val < (piABPrefix ht a b).length := by
    rw [piABPrefix_length]
    have hmul : (lvl.val + 1) * biksM t ≤ biksV t * biksM t := Nat.mul_le_mul_right _ lvl.isLt
    rw [Nat.add_mul, Nat.one_mul] at hmul; have := j.isLt; omega
  have hlt_N : 1 + lvl.val * biksM t + j.val < biksNumVars t := by
    have hp := biksPrime_lower t
    have : 1 + lvl.val * biksM t + j.val < 1 + biksV t * biksM t := by
      rw [← piABPrefix_length ht a b]; exact hlt_pref
    have hL : biksV t * biksM t = biksL t := rfl
    dsimp [biksNumVars]; nlinarith
  let f : Fin (biksV t) → List (Fin (biksNumVars t)) := fun l =>
    (List.finRange (biksM t)).map fun j' => slotVar t (affineSlot t a b (ord l) j')
  have hflat := getElem_flatMap_const_len f (biksM t) (fun l => by simp [f])
    (List.finRange (biksV t)) lvl.val j.val (by simp [lvl.isLt]) j.isLt
  have hget_pref : (let pref := piABPrefix ht a b; pref[1 + lvl.val * biksM t + j.val]?) =
      some (slotVar t (affineSlot t a b (ord lvl) j)) := by
    dsimp only [piABPrefix]
    rw [show 1 + lvl.val * biksM t + j.val = (lvl.val * biksM t + j.val) + 1 by omega,
      List.getElem?_cons_succ]
    let ys := (List.finRange (biksV t)).flatMap f
    change ys[lvl.val * biksM t + j.val]? = some (slotVar t (affineSlot t a b (ord lvl) j))
    rw [hflat]; congr 2; simp [f, List.getElem_finRange]
  have hget_full : (let L := piABList ht a b
      L[1 + lvl.val * biksM t + j.val]'(by rw [piABList_length]; exact hlt_N)) =
      slotVar t (affineSlot t a b (ord lvl) j) := by
    have hq : (let L := piABList ht a b; L[1 + lvl.val * biksM t + j.val]?) =
        some (slotVar t (affineSlot t a b (ord lvl) j)) := by
      dsimp only [piABList]; rw [List.append_assoc, List.getElem?_append_left hlt_pref]; exact hget_pref
    rw [List.getElem?_eq_getElem (by rw [piABList_length]; exact hlt_N)] at hq
    exact Option.some.inj hq
  have hr := permOfNodupList_symm_getElem (piABList ht a b) (piABList_nodup ht a b)
    (piABList_mem ht a b) (1 + lvl.val * biksM t + j.val) hlt_N
  dsimp only [piAB]; simpa [hget_full] using hr

private theorem piAB_apply_zero {t : Nat} (ht : 1 ≤ t) (a : Fin (biksPrime t - 1))
    (b : Fin (biksPrime t)) (h0 : 0 < biksNumVars t) :
    piAB ht a b ⟨0, h0⟩ = selVar t a b := by
  apply (piAB ht a b).symm.injective
  rw [Equiv.symm_apply_apply]
  exact Fin.ext (piAB_selVar_rank ht a b).symm

private theorem piAB_apply_slot {t : Nat} (ht : 1 ≤ t) (a : Fin (biksPrime t - 1))
    (b : Fin (biksPrime t)) (lvl : Fin (biksV t)) (j : Fin (biksM t))
    (hlt : 1 + lvl.val * biksM t + j.val < biksNumVars t) :
    piAB ht a b ⟨1 + lvl.val * biksM t + j.val, hlt⟩ =
      slotVar t (affineSlot t a b (vertexOrder (biksN t) (biksK t) (biksK_ge_two ht) lvl) j) := by
  apply (piAB ht a b).symm.injective
  rw [Equiv.symm_apply_apply]
  exact Fin.ext (piAB_slot_rank ht a b lvl j).symm

private theorem piAB_other_not_active {t : Nat} (ht : 1 ≤ t) (a : Fin (biksPrime t - 1))
    (b : Fin (biksPrime t)) {idx : Fin (biksNumVars t)}
    (hge : 1 + biksV t * biksM t ≤ idx.val) :
    piAB ht a b idx ≠ selVar t a b ∧
    ∀ (r : Fin (biksV t)) (j : Fin (biksM t)),
      piAB ht a b idx ≠ slotVar t (affineSlot t a b r j) := by
  have h1 : piAB ht a b idx ≠ selVar t a b := by
    intro h
    have hr := congrArg (fun v => ((piAB ht a b).symm v).val) h
    rw [Equiv.symm_apply_apply, piAB_selVar_rank ht a b] at hr
    omega
  refine ⟨h1, fun r j heq => ?_⟩
  let ord := vertexOrder (biksN t) (biksK t) (biksK_ge_two ht)
  let lvl := ord.symm r
  have hr_eq : r = ord lvl := (ord.apply_symm_apply r).symm
  rw [hr_eq] at heq
  have hr := congrArg (fun v => ((piAB ht a b).symm v).val) heq
  rw [Equiv.symm_apply_apply, piAB_slot_rank ht a b lvl j] at hr
  have hl := lvl.isLt
  have hj := j.isLt
  have hmul : (lvl.val + 1) * biksM t ≤ biksV t * biksM t := Nat.mul_le_mul_right _ hl
  rw [Nat.add_mul, Nat.one_mul] at hmul
  omega

private def liftOrBlock {t : Nat} (a : Fin (biksPrime t - 1)) (b : Fin (biksPrime t))
    (i : Nat) (nd : OBDDNode (biksV t)) : List (OBDDNode (biksNumVars t)) :=
  let m := biksM t
  (List.finRange m).map fun k =>
    match nd with
    | .falseSink => .falseSink
    | .trueSink => .trueSink
    | .branch r lo hi =>
        let j : Fin m := ⟨m - 1 - k.val, by omega⟩
        let loChild := if k.val = 0 then m * lo + (m - 1) else m * i + (k.val - 1)
        let hiChild := m * hi + (m - 1)
        .branch (slotVar t (affineSlot t a b r j)) loChild hiChild

private theorem liftOrBlock_getD {t : Nat} (a : Fin (biksPrime t - 1)) (b : Fin (biksPrime t))
    (i k : Nat) (hk : k < biksM t) (nd : OBDDNode (biksV t)) :
    (liftOrBlock a b i nd).getD k .falseSink =
      match nd with
      | .falseSink => .falseSink
      | .trueSink => .trueSink
      | .branch r lo hi =>
          let m := biksM t
          let j : Fin m := ⟨m - 1 - k, by omega⟩
          let loChild := if k = 0 then m * lo + (m - 1) else m * i + (k - 1)
          let hiChild := m * hi + (m - 1)
          .branch (slotVar t (affineSlot t a b r j)) loChild hiChild := by
  dsimp only [liftOrBlock]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem (by simpa using hk)]
  simp [List.getElem_finRange]

/-- Lift an `OBDD (biksV t)` (under `vertexOrder`) to an `OBDD (biksNumVars t)` (under
`piAB ht a b`) representing `!x (selVar t a b) || evalOBDD D (orPullback t a b x)` in linear
size `biksM t * D.size + 2`. -/
private def liftOrOBDD {t : Nat} (a : Fin (biksPrime t - 1)) (b : Fin (biksPrime t))
    (D : OBDD (biksV t)) : OBDD (biksNumVars t) :=
  let m := biksM t
  let body := (List.range D.nodes.length).flatMap fun i =>
    liftOrBlock a b i (D.nodes.getD i .falseSink)
  let guardIdx := D.nodes.length * m
  let rootNode : OBDDNode (biksNumVars t) :=
    .branch (selVar t a b) guardIdx (D.root * m + (m - 1))
  { nodes := body ++ [.trueSink, rootNode], root := guardIdx + 1 }

private theorem liftOrOBDD_size {t : Nat} (a : Fin (biksPrime t - 1)) (b : Fin (biksPrime t))
    (D : OBDD (biksV t)) :
    (liftOrOBDD a b D).size = biksM t * D.size + 2 := by
  dsimp only [liftOrOBDD, OBDD.size]
  rw [List.length_append, List.length_flatMap]
  have hmap : ((List.range D.nodes.length).map fun i =>
      (liftOrBlock a b i (D.nodes.getD i .falseSink)).length) =
      List.replicate D.nodes.length (biksM t) := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp [liftOrBlock]
  rw [hmap, List.sum_replicate, smul_eq_mul]
  simp only [List.length_cons, List.length_nil]
  ring

private theorem liftOrOBDD_spec {t : Nat} (ht : 1 ≤ t) (a : Fin (biksPrime t - 1))
    (b : Fin (biksPrime t)) {D : OBDD (biksV t)}
    (hord : WellOrderedOBDD (vertexOrder (biksN t) (biksK t) (biksK_ge_two ht)) D = true) :
    WellOrderedOBDD (piAB ht a b) (liftOrOBDD a b D) = true ∧
    (liftOrOBDD a b D).size = biksM t * D.size + 2 ∧
    ∀ x : Assignment (biksNumVars t),
      evalOBDD (liftOrOBDD a b D) x = (!x (selVar t a b) || evalOBDD D (orPullback t a b x)) := by
  let ord := vertexOrder (biksN t) (biksK t) (biksK_ge_two ht)
  let π := piAB ht a b
  let m := biksM t
  have hm_ge : 4 ≤ m := by have := biksV_pos ht; dsimp [m, biksM]; omega
  have hm_pos : 0 < m := by omega
  let D' := liftOrOBDD a b D
  have hD_sz := liftOrOBDD_size a b D
  obtain ⟨hrootD, hnodesD⟩ := wellOrderedOBDD_iff.mp hord
  have hwfD := (WellOrderedOBDD.wellFormed hord).1
  simp only [WellFormedOBDD, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hwfD
  have hblock_len : ∀ i, (liftOrBlock a b i (D.nodes.getD i .falseSink)).length = m := fun i => by
    simp [liftOrBlock, m]
  have hbody_len : ((List.range D.nodes.length).flatMap fun i =>
      liftOrBlock a b i (D.nodes.getD i .falseSink)).length = D.nodes.length * m := by
    rw [List.length_flatMap]
    have hmap : ((List.range D.nodes.length).map fun i =>
        (liftOrBlock a b i (D.nodes.getD i .falseSink)).length) =
        List.replicate D.nodes.length m := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
        exact hblock_len i
    rw [hmap, List.sum_replicate, smul_eq_mul]
  have hget_body : ∀ (i k : Nat) (hi : i < D.nodes.length) (hk : k < m),
      D'.nodes.getD (i * m + k) .falseSink =
        (liftOrBlock a b i (D.nodes.getD i .falseSink)).getD k .falseSink := by
    intro i k hi hk
    have hlt_b : i * m + k < D.nodes.length * m := by
      calc i * m + k < i * m + m := Nat.add_lt_add_left hk _
        _ = (i + 1) * m := (Nat.succ_mul i m).symm
        _ ≤ D.nodes.length * m := Nat.mul_le_mul_right m hi
    dsimp only [D', liftOrOBDD]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hbody_len]; exact hlt_b)]
    let fg : Nat → List (OBDDNode (biksNumVars t)) :=
      fun idx => liftOrBlock a b idx (D.nodes.getD idx .falseSink)
    have hfl := getElem_flatMap_const_len fg m (fun idx => hblock_len idx)
      (List.range D.nodes.length) i k (by simpa using hi) hk
    simp only [List.getElem_range] at hfl
    let ys := (List.range D.nodes.length).flatMap fg
    change ys[i * m + k]?.getD .falseSink = _
    rw [hfl, Option.getD_some, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by show (fg i).length > k; rw [hblock_len]; exact hk),
      Option.getD_some]
  have hget_tail0 : D'.nodes.getD (D.nodes.length * m) .falseSink = .trueSink := by
    dsimp only [D', liftOrOBDD]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hbody_len]), hbody_len,
      Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  have hget_tail1 : D'.nodes.getD (D.nodes.length * m + 1) .falseSink =
      .branch (selVar t a b) (D.nodes.length * m) (D.root * m + (m - 1)) := by
    dsimp only [D', liftOrOBDD]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hbody_len]; omega),
      hbody_len, show D.nodes.length * m + 1 - D.nodes.length * m = 1 by omega]
    rfl
  have hrank_entry : ∀ i : Nat, i < D.nodes.length →
      match D.nodes.getD i .falseSink with
      | .falseSink => nodeRank π (D'.nodes.getD (i * m + (m - 1)) .falseSink) = biksNumVars t
      | .trueSink => nodeRank π (D'.nodes.getD (i * m + (m - 1)) .falseSink) = biksNumVars t
      | .branch r _ _ =>
          nodeRank π (D'.nodes.getD (i * m + (m - 1)) .falseSink) =
            1 + (ord.symm r).val * m := by
    intro i hi
    rw [hget_body i (m - 1) hi (by omega), liftOrBlock_getD a b i (m - 1) (by omega)]
    rcases hnd : D.nodes.getD i .falseSink with _ | _ | ⟨r, lo, hi_c⟩
    · rfl
    · rfl
    · simp only [nodeRank]
      have h0 : m - 1 - (m - 1) = 0 := by omega
      have hr_rank := piAB_slot_rank ht a b (ord.symm r) ⟨0, hm_pos⟩
      have hord_r : ord (ord.symm r) = r := ord.apply_symm_apply r
      dsimp only at hr_rank
      dsimp only [ord] at hr_rank hord_r
      rw [hord_r] at hr_rank
      have hfin0 : (⟨m - 1 - (m - 1), by omega⟩ : Fin m) = ⟨0, hm_pos⟩ := Fin.ext h0
      change ((piAB ht a b).symm (slotVar t (affineSlot t a b r ⟨m - 1 - (m - 1), _⟩))).val =
        1 + (ord.symm r).val * m
      rw [hfin0]
      exact hr_rank
  have hordD' : WellOrderedOBDD π D' = true := by
    rw [wellOrderedOBDD_iff]
    refine ⟨by
      dsimp [D', liftOrOBDD]
      rw [List.length_append, hbody_len, List.length_cons, List.length_cons, List.length_nil]
      dsimp only [m]
      omega, fun idx hidx => ?_⟩
    have hidx' : idx < D.nodes.length * m + 2 := by
      dsimp [D', liftOrOBDD] at hidx; rw [List.length_append, hbody_len] at hidx; exact hidx
    dcases hlt : idx < D.nodes.length * m
    · let i := idx / m
      let k := idx % m
      have hi : i < D.nodes.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlt)
      have hk : k < m := Nat.mod_lt idx hm_pos
      have hidx_eq : idx = i * m + k := by
        dsimp only [i, k]; rw [Nat.mul_comm (idx / m) m, Nat.div_add_mod]
      rw [hidx_eq, hget_body i k hi hk, liftOrBlock_getD a b i k hk]
      have ho := hnodesD i hi
      rcases hnd : D.nodes.getD i .falseSink with _ | _ | ⟨r, lo, hi_c⟩
      · rfl
      · rfl
      · rw [hnd] at ho
        simp only [OBDDNode.orderedAt, Bool.and_eq_true, decide_eq_true_eq] at ho ⊢
        let j : Fin m := ⟨m - 1 - k, by omega⟩
        have hrk_j : (π.symm (slotVar t (affineSlot t a b r j))).val =
            1 + (ord.symm r).val * m + (m - 1 - k) := by
          have hr1 := piAB_slot_rank ht a b (ord.symm r) j
          have hord_r : ord (ord.symm r) = r := ord.apply_symm_apply r
          dsimp only at hr1
          dsimp only [ord] at hr1 hord_r
          rw [hord_r] at hr1
          exact hr1
        have hlo_lt : (if k = 0 then m * lo + (m - 1) else m * i + (k - 1)) < i * m + k := by
          dcases hk0 : k = 0
          · simp only [hk0, ↓reduceIte]
            have hmul : (lo + 1) * m ≤ i * m := Nat.mul_le_mul_right m ho.1.1.1
            rw [Nat.add_mul, Nat.one_mul] at hmul
            rw [Nat.mul_comm m lo]; omega
          · simp only [hk0, ↓reduceIte, Nat.mul_comm m i]; omega
        have hhi_lt : m * hi_c + (m - 1) < i * m + k := by
          have hmul : (hi_c + 1) * m ≤ i * m := Nat.mul_le_mul_right m ho.1.1.2
          rw [Nat.add_mul, Nat.one_mul] at hmul
          rw [Nat.mul_comm m hi_c]; omega
        have hlo_rk : (π.symm (slotVar t (affineSlot t a b r j))).val <
            nodeRank π (D'.nodes.getD (if k = 0 then m * lo + (m - 1) else m * i + (k - 1)) .falseSink) := by
          dcases hk0 : k = 0
          · simp only [hk0, ↓reduceIte]
            have hre := hrank_entry lo (Nat.lt_trans ho.1.1.1 hi)
            rw [Nat.mul_comm m lo]
            rcases hndl : D.nodes.getD lo .falseSink with _ | _ | ⟨rl, _, _⟩ <;> rw [hndl] at hre
            · rw [hre]; exact (π.symm _).isLt
            · rw [hre]; exact (π.symm _).isLt
            · rw [hrk_j, hre]
              rw [hndl] at ho
              dsimp only [nodeRank] at ho
              have hle : (ord.symm r).val + 1 ≤ (ord.symm rl).val := ho.1.2
              have hmul : ((ord.symm r).val + 1) * m ≤ (ord.symm rl).val * m :=
                Nat.mul_le_mul_right m hle
              rw [Nat.add_mul, Nat.one_mul] at hmul
              omega
          · simp only [hk0, ↓reduceIte]
            rw [hrk_j, Nat.mul_comm m i, hget_body i (k - 1) hi (by omega),
              liftOrBlock_getD a b i (k - 1) (by omega), hnd]
            simp only [nodeRank]
            have hrk1 := piAB_slot_rank ht a b (ord.symm r) ⟨m - 1 - (k - 1), by omega⟩
            have hord_r : ord (ord.symm r) = r := ord.apply_symm_apply r
            dsimp only at hrk1
            dsimp only [ord] at hrk1 hord_r
            rw [hord_r] at hrk1
            dsimp only [ord, m] at hrk_j hrk1 ⊢
            change _ < (π.symm (slotVar t (affineSlot t a b r ⟨biksM t - 1 - (k - 1), _⟩))).val
            rw [hrk1]
            omega
        have hhi_rk : (π.symm (slotVar t (affineSlot t a b r j))).val <
            nodeRank π (D'.nodes.getD (m * hi_c + (m - 1)) .falseSink) := by
          rw [Nat.mul_comm m hi_c]
          have hre := hrank_entry hi_c (Nat.lt_trans ho.1.1.2 hi)
          rcases hndh : D.nodes.getD hi_c .falseSink with _ | _ | ⟨rh, _, _⟩ <;> rw [hndh] at hre
          · rw [hre]; exact (π.symm _).isLt
          · rw [hre]; exact (π.symm _).isLt
          · rw [hrk_j, hre]
            rw [hndh] at ho
            dsimp only [nodeRank] at ho
            have hle : (ord.symm r).val + 1 ≤ (ord.symm rh).val := ho.2
            have hmul : ((ord.symm r).val + 1) * m ≤ (ord.symm rh).val * m :=
              Nat.mul_le_mul_right m hle
            rw [Nat.add_mul, Nat.one_mul] at hmul
            omega
        exact ⟨⟨⟨hlo_lt, hhi_lt⟩, hlo_rk⟩, hhi_rk⟩
    · dcases h0 : idx = D.nodes.length * m
      · rw [h0, hget_tail0]; rfl
      · have h1 : idx = D.nodes.length * m + 1 := by omega
        rw [h1, hget_tail1]
        simp only [OBDDNode.orderedAt, Bool.and_eq_true, decide_eq_true_eq, hget_tail0]
        dsimp only [π]
        rw [piAB_selVar_rank ht a b]
        refine ⟨⟨⟨by omega, ?_⟩, ?_⟩, ?_⟩
        · have hmul : (D.root + 1) * m ≤ D.nodes.length * m := Nat.mul_le_mul_right m hrootD
          rw [Nat.add_mul, Nat.one_mul] at hmul; omega
        · have hp := biksPrime_lower t
          have hN_pos : 0 < biksNumVars t := by dsimp [biksNumVars]; nlinarith
          exact hN_pos
        · have hre := hrank_entry D.root hrootD
          have hp := biksPrime_lower t
          have hN_pos : 0 < biksNumVars t := by dsimp [biksNumVars]; nlinarith
          rcases hndr : D.nodes.getD D.root .falseSink with _ | _ | ⟨rr, _, _⟩ <;>
            rw [hndr] at hre
          · rw [hre]; exact hN_pos
          · rw [hre]; exact hN_pos
          · dsimp only [π] at hre; rw [hre]; omega
  refine ⟨hordD', hD_sz, fun x => ?_⟩
  have hwfD' := (WellOrderedOBDD.wellFormed hordD').1
  simp only [WellFormedOBDD, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hwfD'
  let y : Assignment (biksV t) := orPullback t a b x
  have heval_nodes : ∀ i : Nat, i < D.nodes.length →
      (evalOBDDNodes x D'.nodes []).getD (i * m + (m - 1)) false =
        (evalOBDDNodes y D.nodes []).getD i false := by
    refine nat_strong_ind fun i ih hi => ?_
    rw [evalOBDDNodes_getD_step y D.nodes hi (hwfD.2 i hi)]
    rcases hnd : D.nodes.getD i .falseSink with _ | _ | ⟨r, lo, hi_c⟩
    · have hlt_i : i * m + (m - 1) < D'.nodes.length := by
        dsimp [D', liftOrOBDD]; rw [List.length_append, hbody_len]
        have hm1 : (i + 1) * m ≤ D.nodes.length * m := Nat.mul_le_mul_right m hi
        rw [Nat.add_mul, Nat.one_mul] at hm1; omega
      rw [evalOBDDNodes_getD_step x D'.nodes hlt_i (hwfD'.2 _ hlt_i),
        hget_body i (m - 1) hi (by omega), liftOrBlock_getD a b i (m - 1) (by omega), hnd]
      rfl
    · have hlt_i : i * m + (m - 1) < D'.nodes.length := by
        dsimp [D', liftOrOBDD]; rw [List.length_append, hbody_len]
        have hm1 : (i + 1) * m ≤ D.nodes.length * m := Nat.mul_le_mul_right m hi
        rw [Nat.add_mul, Nat.one_mul] at hm1; omega
      rw [evalOBDDNodes_getD_step x D'.nodes hlt_i (hwfD'.2 _ hlt_i),
        hget_body i (m - 1) hi (by omega), liftOrBlock_getD a b i (m - 1) (by omega), hnd]
      rfl
    · have hwo := hwfD.2 i hi
      rw [hnd] at hwo
      simp only [OBDDNode.wfAt, Bool.and_eq_true, decide_eq_true_eq] at hwo
      have hlo_eq := ih lo hwo.1 (Nat.lt_trans hwo.1 hi)
      have hhi_eq := ih hi_c hwo.2 (Nat.lt_trans hwo.2 hi)
      have hchain : ∀ k : Nat, k < m →
          (evalOBDDNodes x D'.nodes []).getD (i * m + k) false =
            if (List.finRange m).any (fun j =>
                m - 1 - k ≤ j.val && x (slotVar t (affineSlot t a b r j))) then
              (evalOBDDNodes y D.nodes []).getD hi_c false
            else
              (evalOBDDNodes y D.nodes []).getD lo false := by
        intro k
        induction k with
        | zero =>
            intro hk0
            have hlt_i : i * m + 0 < D'.nodes.length := by
              dsimp [D', liftOrOBDD]; rw [List.length_append, hbody_len]
              have hm1 : (i + 1) * m ≤ D.nodes.length * m := Nat.mul_le_mul_right m hi
              rw [Nat.add_mul, Nat.one_mul] at hm1; omega
            rw [evalOBDDNodes_getD_step x D'.nodes hlt_i (hwfD'.2 _ hlt_i),
              hget_body i 0 hi hk0, liftOrBlock_getD a b i 0 hk0, hnd]
            simp only [Nat.sub_zero, ↓reduceIte, OBDDNode.evalStep]
            dsimp only [m] at hlo_eq hhi_eq ⊢
            rw [Nat.mul_comm (biksM t) hi_c, Nat.mul_comm (biksM t) lo, hlo_eq, hhi_eq]
            have hany_last : ((List.finRange m).any fun j : Fin m =>
                m - 1 ≤ j.val && x (slotVar t (affineSlot t a b r j))) =
                x (slotVar t (affineSlot t a b r ⟨m - 1, by omega⟩)) := by
              dcases hx_last : x (slotVar t (affineSlot t a b r ⟨m - 1, by omega⟩)) = true
              · rw [hx_last, List.any_eq_true]
                exact ⟨⟨m - 1, by omega⟩, List.mem_finRange _, by simp [hx_last]⟩
              · rw [Bool.eq_false_iff.mpr hx_last, List.any_eq_false]
                intro j _
                dcases hj : m - 1 ≤ j.val
                · have hjeq : j = ⟨m - 1, by omega⟩ := Fin.ext (by have := j.isLt; dsimp only [m] at *; omega)
                  rw [hjeq]; simp [hx_last]
                · simp [hj]
            dsimp only [m] at hany_last
            simp only [hany_last]
        | succ k' ihk =>
            intro hk1
            have hlt_i : i * m + (k' + 1) < D'.nodes.length := by
              dsimp [D', liftOrOBDD]; rw [List.length_append, hbody_len]
              have hm1 : (i + 1) * m ≤ D.nodes.length * m := Nat.mul_le_mul_right m hi
              rw [Nat.add_mul, Nat.one_mul] at hm1; omega
            rw [evalOBDDNodes_getD_step x D'.nodes hlt_i (hwfD'.2 _ hlt_i),
              hget_body i (k' + 1) hi hk1, liftOrBlock_getD a b i (k' + 1) hk1, hnd]
            simp only [Nat.add_eq_zero_iff, one_ne_zero,
              and_false, ↓reduceIte, Nat.add_sub_cancel, OBDDNode.evalStep]
            dsimp only [m] at hhi_eq ihk ⊢
            rw [Nat.mul_comm (biksM t) hi_c, Nat.mul_comm (biksM t) i, hhi_eq,
              ihk (Nat.lt_of_succ_lt hk1)]
            let j0 : Fin m := ⟨m - 1 - (k' + 1), by omega⟩
            have hany_step : ((List.finRange m).any fun j : Fin m =>
                m - 1 - (k' + 1) ≤ j.val && x (slotVar t (affineSlot t a b r j))) =
                (x (slotVar t (affineSlot t a b r j0)) ||
                  (List.finRange m).any fun j : Fin m =>
                    m - 1 - k' ≤ j.val && x (slotVar t (affineSlot t a b r j))) := by
              dcases hx0 : x (slotVar t (affineSlot t a b r j0)) = true
              · simp only [hx0, Bool.true_or, List.any_eq_true]
                exact ⟨j0, List.mem_finRange _, by simp [j0, hx0]⟩
              · have hxf : x (slotVar t (affineSlot t a b r j0)) = false :=
                  Bool.eq_false_iff.mpr hx0
                rw [hxf, Bool.false_or, Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
                constructor
                · rintro ⟨j, hj, hcond⟩
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
                  dcases hjeq : j.val = m - 1 - (k' + 1)
                  · have : j = j0 := Fin.ext hjeq
                    rw [this] at hcond; rw [hxf] at hcond; simp at hcond
                  · exact ⟨j, hj, by simp [hcond.2]; omega⟩
                · rintro ⟨j, hj, hcond⟩
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
                  exact ⟨j, hj, by simp [hcond.2]; omega⟩
            dsimp only [m] at hany_step
            simp only [hany_step]
            cases x (slotVar t (affineSlot t a b r j0)) <;> rfl
      have hm1 := hchain (m - 1) (by omega)
      have hany_all : ((List.finRange m).any fun j : Fin m =>
          m - 1 - (m - 1) ≤ j.val && x (slotVar t (affineSlot t a b r j))) = y r := by
        dsimp only [y, orPullback, m]
        simp [Nat.sub_self]
      dsimp only [OBDDNode.evalStep]
      rw [hm1, hany_all]
  have hlt_tail0 : D.nodes.length * m < D'.nodes.length := by
    dsimp [D', liftOrOBDD]; rw [List.length_append, hbody_len]; simp
  have hlt_tail1 : D.nodes.length * m + 1 < D'.nodes.length := by
    dsimp [D', liftOrOBDD]; rw [List.length_append, hbody_len]; simp
  have hval_t0 : (evalOBDDNodes x D'.nodes []).getD (D.nodes.length * m) false = true := by
    rw [evalOBDDNodes_getD_step x D'.nodes hlt_tail0 (hwfD'.2 _ hlt_tail0), hget_tail0]
    rfl
  dsimp only [evalOBDD]
  have hroot_eq : D'.root = D.nodes.length * m + 1 := rfl
  rw [hroot_eq, evalOBDDNodes_getD_step x D'.nodes hlt_tail1 (hwfD'.2 _ hlt_tail1), hget_tail1]
  dsimp only [OBDDNode.evalStep]
  rw [hval_t0, heval_nodes D.root hrootD]
  cases x (selVar t a b) <;> rfl

private inductive BiksBlockKind where
  | posOr
  | negPref (len : Nat)
  deriving DecidableEq

private def evalBiksBlock {t : Nat} (a : Fin (biksPrime t - 1)) (b : Fin (biksPrime t))
    (x : Assignment (biksNumVars t)) (r : Fin (biksV t)) : BiksBlockKind → Bool
  | .posOr => (List.finRange (biksM t)).any fun j => x (slotVar t (affineSlot t a b r j))
  | .negPref len => (List.finRange (biksM t)).all fun j =>
      !(decide (j.val < len)) || !x (slotVar t (affineSlot t a b r j))

private theorem evalBiksBlock_negPref_all {t : Nat} (a : Fin (biksPrime t - 1))
    (b : Fin (biksPrime t)) (x : Assignment (biksNumVars t)) (r : Fin (biksV t)) :
    evalBiksBlock a b x r (.negPref (biksM t)) =
      !((List.finRange (biksM t)).any fun j => x (slotVar t (affineSlot t a b r j))) := by
  dsimp only [evalBiksBlock]
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, List.mem_finRange, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt, Bool.not_eq_true, List.any_eq_false]
  exact ⟨fun h j hj => (h j hj).resolve_left (Nat.not_le_of_gt j.isLt),
    fun h j hj => Or.inr (h j hj)⟩

private theorem evalBiksBlock_negPref_one {t : Nat} (ht : 1 ≤ t) (a : Fin (biksPrime t - 1))
    (b : Fin (biksPrime t)) (x : Assignment (biksNumVars t)) (r : Fin (biksV t)) :
    evalBiksBlock a b x r (.negPref 1) =
      !x (slotVar t (affineSlot t a b r ⟨0, by have := biksV_pos ht; dsimp [biksM]; omega⟩)) := by
  dsimp only [evalBiksBlock]
  cases hx : x (slotVar t (affineSlot t a b r ⟨0, by have := biksV_pos ht; dsimp [biksM]; omega⟩))
  · simp only [Bool.not_false, eq_iff_iff, iff_true, List.all_eq_true, List.mem_finRange,
      Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
    intro j _
    dcases hj0 : j.val = 0
    · right
      have : j = ⟨0, by have := biksV_pos ht; dsimp [biksM]; omega⟩ := Fin.ext hj0
      rw [this, hx]
    · left; omega
  · simp only [Bool.not_true, eq_iff_iff, iff_false, Bool.not_eq_true, List.all_eq_false]
    refine ⟨⟨0, by have := biksV_pos ht; dsimp [biksM]; omega⟩, List.mem_finRange _, ?_⟩
    simp [hx]

private theorem evalBiksBlock_negPref_succ {t : Nat} (a : Fin (biksPrime t - 1))
    (b : Fin (biksPrime t)) (x : Assignment (biksNumVars t)) (r : Fin (biksV t))
    (len : Nat) (hlen : len < biksM t) :
    evalBiksBlock a b x r (.negPref (len + 1)) =
      (evalBiksBlock a b x r (.negPref len) &&
        !x (slotVar t (affineSlot t a b r ⟨len, hlen⟩))) := by
  dsimp only [evalBiksBlock]
  cases hx : x (slotVar t (affineSlot t a b r ⟨len, hlen⟩))
  · simp only [Bool.not_false, Bool.and_true]
    congr 1; funext j
    dcases hjl : j.val = len
    · have : j = ⟨len, hlen⟩ := Fin.ext hjl
      subst this
      simp [hx]
    · have hdec : decide (j.val < len + 1) = decide (j.val < len) := by
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq]
        omega
      rw [hdec]
  · simp only [Bool.not_true, Bool.and_false, List.all_eq_false]
    refine ⟨⟨len, hlen⟩, List.mem_finRange _, ?_⟩
    simp [hx]

private def blockSpecStep {t : Nat} (ht : 1 ≤ t) (a : Fin (biksPrime t - 1))
    (b : Fin (biksPrime t)) (fixedPos : List (Fin (biksV t)))
    (fixedNeg : List (Fin (biksV t) × Fin (biksM t)))
    (blocks : List (Fin (biksV t) × BiksBlockKind))
    (lvl : Fin (biksNumVars t)) (st : Fin 4) (bt : Bool) : Fin 4 :=
  let sat := decide (st.val / 2 = 1)
  let cur := decide (st.val % 2 = 1)
  let mk (s c : Bool) : Fin 4 := ⟨2 * s.toNat + c.toNat, by cases s <;> cases c <;> decide⟩
  let m := biksM t
  if lvl.val = 0 then
    mk (sat || !bt) false
  else if hlt : lvl.val - 1 < biksV t * m then
    let k := (lvl.val - 1) / m
    let jVal := (lvl.val - 1) % m
    have hk_lt : k < biksV t := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlt)
    have hm_pos : 0 < m := by have := biksV_pos ht; dsimp [m, biksM]; omega
    have hj_lt : jVal < m := Nat.mod_lt _ hm_pos
    let ord := vertexOrder (biksN t) (biksK t) (biksK_ge_two ht)
    let r := ord ⟨k, hk_lt⟩
    let j : Fin m := ⟨jVal, hj_lt⟩
    if r ∈ fixedPos then
      mk (sat || bt) false
    else if (r, j) ∈ fixedNeg then
      mk (sat || !bt) false
    else
      match blocks.find? (fun p => decide (p.1 = r)) with
      | none => mk sat false
      | some (_, .posOr) =>
          let cur1 := if jVal = 0 then bt else (cur || bt)
          if jVal + 1 = m then mk (sat || cur1) false else mk sat cur1
      | some (_, .negPref len) =>
          if jVal < len then
            let cur1 := if jVal = 0 then !bt else (cur && !bt)
            if jVal + 1 = len then mk (sat || cur1) false else mk sat cur1
          else
            mk sat false
  else
    mk sat false

private def blockSpecOBDD {t : Nat} (ht : 1 ≤ t) (a : Fin (biksPrime t - 1))
    (b : Fin (biksPrime t)) (fixedPos : List (Fin (biksV t)))
    (fixedNeg : List (Fin (biksV t) × Fin (biksM t)))
    (blocks : List (Fin (biksV t) × BiksBlockKind)) : OBDD (biksNumVars t) :=
  dfaToOBDD (piAB ht a b) 4 (by decide) ⟨0, by decide⟩ (fun st => decide (st.val / 2 = 1))
    (blockSpecStep ht a b fixedPos fixedNeg blocks)

private theorem finRange_split_piAB {t : Nat} (ht : 1 ≤ t) :
    let V := biksV t
    let m := biksM t
    let N := biksNumVars t
    have h0 : 0 < N := by have := biksPrime_lower t; dsimp [N, biksNumVars]; nlinarith
    have hVm : 1 + V * m ≤ N := by
      have hp := biksPrime_lower t
      have hL : V * m = biksL t := rfl
      dsimp [N, biksNumVars]; nlinarith
    List.finRange N =
      [⟨0, h0⟩] ++
      ((List.finRange V).flatMap fun k =>
        (List.finRange m).map fun j =>
          (⟨1 + k.val * m + j.val, by
            have hk := k.isLt; have hj := j.isLt
            have hmul : (k.val + 1) * m ≤ V * m := Nat.mul_le_mul_right m hk
            rw [Nat.add_mul, Nat.one_mul] at hmul; omega⟩ : Fin N)) ++
      ((List.finRange (N - (1 + V * m))).map fun d =>
        (⟨1 + V * m + d.val, by omega⟩ : Fin N)) := by
  intro V m N h0 hVm
  have hm_pos : 0 < m := by have := biksV_pos ht; dsimp [m, biksM]; omega
  let blk (k : Fin V) : List (Fin N) :=
    (List.finRange m).map fun j =>
      ⟨1 + k.val * m + j.val, by
        have hk := k.isLt; have hj := j.isLt
        have hmul : (k.val + 1) * m ≤ V * m := Nat.mul_le_mul_right m hk
        rw [Nat.add_mul, Nat.one_mul] at hmul; omega⟩
  have hblk_len : ∀ k, (blk k).length = m := fun k => by simp [blk]
  have hmid_len : ((List.finRange V).flatMap blk).length = V * m := by
    rw [List.length_flatMap]
    have hmap : ((List.finRange V).map fun k => (blk k).length) = List.replicate V m := by
      apply List.ext_getElem
      · simp
      · intro i _ _; simp [blk]
    rw [hmap, List.sum_replicate, smul_eq_mul]
  apply List.ext_getElem
  · simp [hmid_len]; omega
  · intro idx h1 h2
    have hidxN : idx < N := by simpa using h1
    simp only [List.getElem_finRange]
    apply Fin.ext
    dcases hi0 : idx = 0
    · subst hi0
      rw [List.getElem_append_left (by simp [hmid_len])]
      rw [List.getElem_append_left (by simp)]
      rfl
    · dcases him : idx < 1 + V * m
      · rw [List.getElem_append_left (by simp [hmid_len]; omega)]
        rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_singleton]
        let q := (idx - 1) / m
        let r := (idx - 1) % m
        have hq : q < V := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
        have hr : r < m := Nat.mod_lt _ hm_pos
        have hidx_eq : idx - 1 = q * m + r := by
          dsimp [q, r]; rw [Nat.mul_comm, Nat.div_add_mod]
        have hfl := getElem_flatMap_const_len blk m hblk_len (List.finRange V) q r
          (by simpa using hq) hr
        let mid := (List.finRange V).flatMap blk
        have hget_opt : mid[idx - 1]? =
            some (⟨1 + q * m + r, by omega⟩ : Fin N) := by
          dsimp only [mid]
          rw [hidx_eq, hfl]
          congr 2
          simp [blk, List.getElem_finRange]
        have hlt_mid : idx - 1 < mid.length := by
          dsimp only [mid]; rw [hmid_len]; omega
        rw [List.getElem?_eq_getElem hlt_mid] at hget_opt
        have hval := congrArg Fin.val (Option.some.inj hget_opt)
        change _ = (mid[idx - 1]'(by dsimp only [mid]; rw [hmid_len]; omega)).val
        rw [hval]
        change idx = 1 + q * m + r
        omega
      · rw [List.getElem_append_right (by simp [hmid_len]; omega)]
        simp [hmid_len]; omega

private theorem blockSpecStep_fin_tail {t : Nat} (ht : 1 ≤ t) (a : Fin (biksPrime t - 1))
    (b : Fin (biksPrime t)) (fixedPos : List (Fin (biksV t)))
    (fixedNeg : List (Fin (biksV t) × Fin (biksM t)))
    (blocks : List (Fin (biksV t) × BiksBlockKind))
    (x : Assignment (biksNumVars t)) (lvl : Fin (biksNumVars t))
    (hge : 1 + biksV t * biksM t ≤ lvl.val) (sat cur : Bool) :
    blockSpecStep ht a b fixedPos fixedNeg blocks lvl
      ⟨2 * sat.toNat + cur.toNat, by cases sat <;> cases cur <;> decide⟩
      (x (piAB ht a b lvl)) =
      ⟨2 * sat.toNat, by cases sat <;> decide⟩ := by
  dsimp only [blockSpecStep]
  have hne0 : lvl.val ≠ 0 := by omega
  have hnot_lt : ¬ (lvl.val - 1 < biksV t * biksM t) := by omega
  simp only [hne0, ↓reduceIte, hnot_lt, ↓reduceDIte]
  have hsat : decide ((2 * sat.toNat + cur.toNat) / 2 = 1) = sat := by
    cases sat <;> cases cur <;> decide
  rw [hsat]
  cases sat <;> decide

private theorem blockSpecOBDD_spec {t : Nat} (ht : 1 ≤ t) (a : Fin (biksPrime t - 1))
    (b : Fin (biksPrime t)) (fixedPos : List (Fin (biksV t)))
    (fixedNeg : List (Fin (biksV t) × Fin (biksM t)))
    (blocks : List (Fin (biksV t) × BiksBlockKind))
    (hnod : (blocks.map Prod.fst).Nodup)
    (hdisj_pos_neg : ∀ r ∈ fixedPos, ∀ p ∈ fixedNeg, r ≠ p.1)
    (hdisj_pos_blk : ∀ r ∈ fixedPos, ∀ p ∈ blocks, r ≠ p.1)
    (hdisj_neg_blk : ∀ p ∈ fixedNeg, ∀ q ∈ blocks, p.1 ≠ q.1)
    (hlen_ok : ∀ r len, (r, BiksBlockKind.negPref len) ∈ blocks → 1 ≤ len ∧ len ≤ biksM t) :
    let D := blockSpecOBDD ht a b fixedPos fixedNeg blocks
    WellOrderedOBDD (piAB ht a b) D = true ∧
    D.size = 4 * (biksNumVars t + 1) ∧
    ∀ x : Assignment (biksNumVars t),
      evalOBDD D x =
        (!x (selVar t a b) ||
          fixedPos.any (fun r => (List.finRange (biksM t)).any fun j =>
            x (slotVar t (affineSlot t a b r j))) ||
          fixedNeg.any (fun p => !x (slotVar t (affineSlot t a b p.1 p.2))) ||
          blocks.any (fun q => evalBiksBlock a b x q.1 q.2)) := by
  intro D
  have hord := wellOrdered_dfaToOBDD (piAB ht a b) 4 (by decide) ⟨0, by decide⟩
    (fun st => decide (st.val / 2 = 1)) (blockSpecStep ht a b fixedPos fixedNeg blocks)
  have hsz : D.size = 4 * (biksNumVars t + 1) := by
    dsimp [D, blockSpecOBDD]
    rw [dfaToOBDD_size, Nat.mul_comm]
  refine ⟨hord, hsz, fun x => ?_⟩
  dsimp only [D, blockSpecOBDD]
  rw [evalOBDD_dfaToOBDD]
  let V := biksV t
  let m := biksM t
  let N := biksNumVars t
  let ord := vertexOrder (biksN t) (biksK t) (biksK_ge_two ht)
  let step : Fin 4 → Fin N → Fin 4 := fun st lvl =>
    blockSpecStep ht a b fixedPos fixedNeg blocks lvl st (x (piAB ht a b lvl))
  let mk (s c : Bool) : Fin 4 := ⟨2 * s.toNat + c.toNat, by cases s <;> cases c <;> decide⟩
  have h0 : 0 < N := by have := biksPrime_lower t; dsimp [N, biksNumVars]; nlinarith
  have hVm : 1 + V * m ≤ N := by
    have hp := biksPrime_lower t
    have hL : V * m = biksL t := rfl
    dsimp [N, biksNumVars]; nlinarith
  have hm_pos : 0 < m := by have := biksV_pos ht; dsimp [m, biksM]; omega
  have hsplit := finRange_split_piAB ht
  dsimp only at hsplit
  rw [hsplit, List.foldl_append, List.foldl_append]
  have hstep0 : ([⟨0, h0⟩] : List (Fin N)).foldl step ⟨0, by decide⟩ =
      mk (!x (selVar t a b)) false := by
    simp only [List.foldl_cons, List.foldl_nil, step, blockSpecStep]
    rw [piAB_apply_zero ht a b h0]
    cases x (selVar t a b) <;> rfl
  have htail_fold : ∀ (ls : List (Fin N)) (sat cur : Bool),
      (∀ lvl ∈ ls, 1 + V * m ≤ lvl.val) →
      (ls.foldl step (mk sat cur)).val / 2 = sat.toNat := by
    intro ls
    induction ls with
    | nil =>
        intro sat cur _
        rw [List.foldl_nil]
        dsimp only [mk]
        cases sat <;> cases cur <;> rfl
    | cons lvl rest ih =>
        intro sat cur hge
        rw [List.foldl_cons]
        have hstep_l : step (mk sat cur) lvl = mk sat false :=
          blockSpecStep_fin_tail ht a b fixedPos fixedNeg blocks x lvl
            (hge lvl List.mem_cons_self) sat cur
        rw [hstep_l]
        exact ih sat false (fun l hl => hge l (List.mem_cons_of_mem _ hl))
  have htail_mem : ∀ lvl ∈ ((List.finRange (N - (1 + V * m))).map fun d =>
      (⟨1 + V * m + d.val, by omega⟩ : Fin N)), 1 + V * m ≤ lvl.val := by
    intro lvl hl
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp hl
    dsimp only; omega
  let midFold := (((List.finRange V).flatMap fun k =>
    (List.finRange m).map fun j =>
      (⟨1 + k.val * m + j.val, by
        have hk := k.isLt; have hj := j.isLt
        have hmul : (k.val + 1) * m ≤ V * m := Nat.mul_le_mul_right m hk
        rw [Nat.add_mul, Nat.one_mul] at hmul; omega⟩ : Fin N))).foldl step (mk (!x (selVar t a b)) false)
  let rEval (r : Fin V) : Bool :=
    if r ∈ fixedPos then
      (List.finRange m).any fun j => x (slotVar t (affineSlot t a b r j))
    else if (List.finRange m).any (fun j => decide ((r, j) ∈ fixedNeg)) then
      (List.finRange m).any fun j => decide ((r, j) ∈ fixedNeg) && !x (slotVar t (affineSlot t a b r j))
    else
      match blocks.find? (fun p => decide (p.1 = r)) with
      | none => false
      | some (_, kind) => evalBiksBlock a b x r kind
  have hslice : ∀ (k : Fin V) (sat : Bool),
      ((List.finRange m).map fun j =>
        (⟨1 + k.val * m + j.val, by
          have hk := k.isLt; have hj := j.isLt
          have hmul : (k.val + 1) * m ≤ V * m := Nat.mul_le_mul_right m hk
          rw [Nat.add_mul, Nat.one_mul] at hmul; omega⟩ : Fin N)).foldl step (mk sat false) =
        mk (sat || rEval (ord k)) false := by
    intro k sat
    let r := ord k
    let fLvl (j : Fin m) : Fin N := ⟨1 + k.val * m + j.val, by
      have hk := k.isLt; have hj := j.isLt
      have hmul : (k.val + 1) * m ≤ V * m := Nat.mul_le_mul_right m hk
      rw [Nat.add_mul, Nat.one_mul] at hmul; omega⟩
    have hstep_at : ∀ (j : Fin m) (s c : Bool),
        step (mk s c) (fLvl j) =
          let bt := x (slotVar t (affineSlot t a b r j))
          if r ∈ fixedPos then mk (s || bt) false
          else if (r, j) ∈ fixedNeg then mk (s || !bt) false
          else
            match blocks.find? (fun p => decide (p.1 = r)) with
            | none => mk s false
            | some (_, .posOr) =>
                let cur1 := if j.val = 0 then bt else (c || bt)
                if j.val + 1 = m then mk (s || cur1) false else mk s cur1
            | some (_, .negPref len) =>
                if j.val < len then
                  let cur1 := if j.val = 0 then !bt else (c && !bt)
                  if j.val + 1 = len then mk (s || cur1) false else mk s cur1
                else mk s false := by
      intro j s c
      dsimp only [step]
      have hpi : piAB ht a b (fLvl j) = slotVar t (affineSlot t a b (ord k) j) :=
        piAB_apply_slot ht a b k j _
      rw [hpi]
      dsimp only [blockSpecStep]
      have hne0 : (fLvl j).val ≠ 0 := by dsimp [fLvl]; omega
      have hlt_sub : (fLvl j).val - 1 < biksV t * biksM t := by
        dsimp [fLvl, m]
        have hk := k.isLt; have hj := j.isLt
        have hmul : (k.val + 1) * biksM t ≤ biksV t * biksM t := Nat.mul_le_mul_right _ hk
        rw [Nat.add_mul, Nat.one_mul] at hmul
        dsimp only [V, m] at hmul hj ⊢; omega
      have hsub : (fLvl j).val - 1 = k.val * biksM t + j.val := by
        dsimp [fLvl, m]; omega
      have hdiv : ((fLvl j).val - 1) / biksM t = k.val := by
        rw [hsub, Nat.mul_comm k.val (biksM t),
          Nat.mul_add_div hm_pos, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
      have hmod : ((fLvl j).val - 1) % biksM t = j.val := by
        rw [hsub, Nat.mul_comm k.val (biksM t),
          Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
      have hsat_s : decide ((mk s c).val / 2 = 1) = s := by
        dsimp only [mk]; cases s <;> cases c <;> decide
      have hcur_c : decide ((mk s c).val % 2 = 1) = c := by
        dsimp only [mk]; cases s <;> cases c <;> decide
      have hk_eq : (⟨((fLvl j).val - 1) / biksM t, by
          exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlt_sub)⟩ : Fin (biksV t)) = k :=
        Fin.ext hdiv
      have hj_eq : (⟨((fLvl j).val - 1) % biksM t, Nat.mod_lt _ (by omega)⟩ : Fin (biksM t)) = j :=
        Fin.ext hmod
      simp only [hne0, ↓reduceIte, hlt_sub, ↓reduceDIte, hsat_s, hcur_c, hk_eq, hj_eq, hmod]
      rfl
    have hfold_take : ∀ (len' : Nat) (_ : len' ≤ m),
        let pref := ((List.finRange m).take len').map fLvl
        pref.foldl step (mk sat false) =
          if r ∈ fixedPos then
            mk (sat || (List.finRange m).any fun j =>
              decide (j.val < len') && x (slotVar t (affineSlot t a b r j))) false
          else if (List.finRange m).any (fun j => decide ((r, j) ∈ fixedNeg)) then
            mk (sat || (List.finRange m).any fun j =>
              decide (j.val < len' ∧ (r, j) ∈ fixedNeg) && !x (slotVar t (affineSlot t a b r j))) false
          else
            match blocks.find? (fun p => decide (p.1 = r)) with
            | none => mk sat false
            | some (_, .posOr) =>
                let cur := (List.finRange m).any fun j =>
                  decide (j.val < len') && x (slotVar t (affineSlot t a b r j))
                if len' = m then mk (sat || cur) false else mk sat cur
            | some (_, .negPref L) =>
                if len' < L then
                  let cur := len' > 0 && (List.finRange m).all fun j =>
                    !(decide (j.val < len')) || !x (slotVar t (affineSlot t a b r j))
                  mk sat cur
                else if L = 0 then mk sat false
                else
                  let satL := sat || (List.finRange m).all fun j =>
                    !(decide (j.val < L)) || !x (slotVar t (affineSlot t a b r j))
                  mk satL false := by
      intro len'
      induction len' with
      | zero =>
          intro _
          have hz1 : ((List.finRange m).any fun j =>
              decide (j.val < 0) && x (slotVar t (affineSlot t a b r j))) = false := by
            simp
          have hz2 : ((List.finRange m).any fun j =>
              decide (j.val < 0 ∧ (r, j) ∈ fixedNeg) &&
                !x (slotVar t (affineSlot t a b r j))) = false := by
            simp
          simp only [List.take_zero, List.map_nil, List.foldl_nil, hz1, hz2, Bool.or_false]
          dcases hp : r ∈ fixedPos
          · simp [hp]
          · dcases hn : (List.finRange m).any (fun j => decide ((r, j) ∈ fixedNeg)) = true
            · simp [hp, hn]
            · simp only [hp, hn, ↓reduceIte]
              cases hfind : blocks.find? (fun p => decide (p.1 = r)) with
              | none => rfl
              | some p =>
                  rcases p with ⟨r', kind⟩
                  cases kind with
                  | posOr => simp [show m ≠ 0 by omega]
                  | negPref L =>
                      cases L with
                      | zero => simp
                      | succ L' => simp
      | succ t' ih =>
          intro ht1
          have ht_le : t' ≤ m := Nat.le_of_lt ht1
          have ih' := ih ht_le
          have htake_succ : ((List.finRange m).take (t' + 1)).map fLvl =
              ((List.finRange m).take t').map fLvl ++ [fLvl ⟨t', ht1⟩] := by
            rw [List.take_add_one, List.getElem?_eq_getElem (by simp; exact ht1)]
            simp [List.map_append, List.getElem_finRange]
          dsimp only
          rw [htake_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          change step (((List.finRange m).take t').map fLvl |>.foldl step (mk sat false)) (fLvl ⟨t', ht1⟩) = _
          rw [ih']
          dcases hp : r ∈ fixedPos
          · have hnot_neg : ¬ ((r, (⟨t', ht1⟩ : Fin m)) ∈ fixedNeg) := fun hm =>
              hdisj_pos_neg r hp _ hm rfl
            simp only [hp, ↓reduceIte]
            rw [hstep_at ⟨t', ht1⟩ _ false]
            simp only [hp, ↓reduceIte]
            rw [Bool.or_assoc]
            apply congrArg (fun s => mk (sat || s) false)
            rw [Bool.eq_iff_iff, Bool.or_eq_true, List.any_eq_true, List.any_eq_true]
            constructor
            · rintro (⟨j, hj, hc⟩ | hlast)
              · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
                exact ⟨j, hj, by simp [hc.2]; omega⟩
              · exact ⟨⟨t', ht1⟩, List.mem_finRange _, by simp [hlast]⟩
            · rintro ⟨j, hj, hc⟩
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
              dcases hjt : j.val = t'
              · right; have : j = ⟨t', ht1⟩ := Fin.ext hjt; simpa [this] using hc.2
              · left; exact ⟨j, hj, by simp [hc.2]; omega⟩
          · dcases hn : (List.finRange m).any (fun j => decide ((r, j) ∈ fixedNeg)) = true
            · simp only [hp, hn, ↓reduceIte]
              rw [hstep_at ⟨t', ht1⟩ _ false]
              simp only [hp, ↓reduceIte]
              dcases hjt_in : (r, (⟨t', ht1⟩ : Fin m)) ∈ fixedNeg
              · simp only [hjt_in, ↓reduceIte]
                rw [Bool.or_assoc]
                apply congrArg (fun s => mk (sat || s) false)
                rw [Bool.eq_iff_iff, Bool.or_eq_true, List.any_eq_true, List.any_eq_true]
                constructor
                · rintro (⟨j, hj, hc⟩ | hlast)
                  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
                    exact ⟨j, hj, by simp [hc.1.2, hc.2]; omega⟩
                  · exact ⟨⟨t', ht1⟩, List.mem_finRange _, by simp [hjt_in, hlast]⟩
                · rintro ⟨j, hj, hc⟩
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
                  dcases hjt : j.val = t'
                  · right; have : j = ⟨t', ht1⟩ := Fin.ext hjt; simpa [this] using hc.2
                  · left; exact ⟨j, hj, by simp [hc.1.2, hc.2]; omega⟩
              · simp only [hjt_in, ↓reduceIte]
                have hnone_blk : blocks.find? (fun p => decide (p.1 = r)) = none := by
                  rw [List.find?_eq_none]
                  intro q hq heq
                  simp only [decide_eq_true_eq] at heq
                  rw [List.any_eq_true] at hn
                  obtain ⟨j', _, hj'⟩ := hn
                  simp only [decide_eq_true_eq] at hj'
                  exact hdisj_neg_blk _ hj' q hq heq.symm
                rw [hnone_blk]
                apply congrArg (fun s => mk (sat || s) false)
                rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
                constructor
                · rintro ⟨j, hj, hc⟩
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
                  exact ⟨j, hj, by simp [hc.1.2, hc.2]; omega⟩
                · rintro ⟨j, hj, hc⟩
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
                  have hjne : j.val ≠ t' := fun heq => by
                    have : j = ⟨t', ht1⟩ := Fin.ext heq
                    subst this; exact hjt_in hc.1.2
                  exact ⟨j, hj, by simp [hc.1.2, hc.2]; omega⟩
            · have hjt_not : (r, (⟨t', ht1⟩ : Fin m)) ∉ fixedNeg := by
                intro hm
                apply hn
                rw [List.any_eq_true]
                exact ⟨⟨t', ht1⟩, List.mem_finRange _, decide_eq_true hm⟩
              have hhn : ((List.finRange m).any fun j => decide ((r, j) ∈ fixedNeg)) = false :=
                Bool.eq_false_iff.mpr hn
              simp only [hp, hhn, Bool.false_eq_true, ↓reduceIte]
              cases hfind : blocks.find? (fun p => decide (p.1 = r)) with
              | none =>
                  rw [hstep_at ⟨t', ht1⟩ _ false]
                  simp [hp, hjt_not, hfind]
              | some p =>
                  rcases p with ⟨r', kind⟩
                  have hlt_ne_m : ¬ (t' = m) := by omega
                  have heq_r' : r' = r := by
                    have hs := List.find?_some hfind
                    simpa using hs
                  cases kind with
                  | posOr =>
                      simp only [hlt_ne_m, ↓reduceIte]
                      rw [hstep_at ⟨t', ht1⟩ _ _]
                      simp only [hp, hjt_not, ↓reduceIte, hfind]
                      have hcur_eq : (if t' = 0 then x (slotVar t (affineSlot t a b r ⟨t', ht1⟩)) else
                          ((List.finRange m).any fun j =>
                            decide (j.val < t') && x (slotVar t (affineSlot t a b r j))) ||
                            x (slotVar t (affineSlot t a b r ⟨t', ht1⟩))) =
                          (List.finRange m).any fun j =>
                            decide (j.val < t' + 1) && x (slotVar t (affineSlot t a b r j)) := by
                        dcases ht0 : t' = 0
                        · subst ht0
                          simp only [↓reduceIte]
                          cases hx0 : x (slotVar t (affineSlot t a b r ⟨0, ht1⟩))
                          · rw [eq_comm, List.any_eq_false]
                            intro j _; dcases hj0 : j.val = 0
                            · have : j = ⟨0, ht1⟩ := Fin.ext hj0; rw [this, hx0]; simp
                            · simp [show ¬(j.val < 1) by omega]
                          · rw [eq_comm, List.any_eq_true]
                            exact ⟨⟨0, ht1⟩, List.mem_finRange _, by simp [hx0]⟩
                        · simp only [ht0, ↓reduceIte]
                          rw [Bool.eq_iff_iff, Bool.or_eq_true, List.any_eq_true, List.any_eq_true]
                          constructor
                          · rintro (⟨j, hj, hc⟩ | hlast)
                            · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
                              exact ⟨j, hj, by simp [hc.2]; omega⟩
                            · exact ⟨⟨t', ht1⟩, List.mem_finRange _, by simp [hlast]⟩
                          · rintro ⟨j, hj, hc⟩
                            simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
                            dcases hjt : j.val = t'
                            · right; have : j = ⟨t', ht1⟩ := Fin.ext hjt; simpa [this] using hc.2
                            · left; exact ⟨j, hj, by simp [hc.2]; omega⟩
                      rw [hcur_eq]
                  | negPref L =>
                      have hmem_p : (r, BiksBlockKind.negPref L) ∈ blocks := by
                        rw [← heq_r']
                        exact List.mem_of_find?_eq_some hfind
                      have hL_b := hlen_ok r L hmem_p
                      have hL_ne0 : L ≠ 0 := by omega
                      dcases hltL : t' < L
                      · simp only [hltL, ↓reduceIte]
                        rw [hstep_at ⟨t', ht1⟩ _ _]
                        simp only [hp, hjt_not, ↓reduceIte, hfind, hltL]
                        have hcur_eq : (if t' = 0 then !x (slotVar t (affineSlot t a b r ⟨t', ht1⟩)) else
                            (decide (t' > 0) && (List.finRange m).all fun j =>
                              !decide (j.val < t') || !x (slotVar t (affineSlot t a b r j))) &&
                              !x (slotVar t (affineSlot t a b r ⟨t', ht1⟩))) =
                            (decide (t' + 1 > 0) && (List.finRange m).all fun j =>
                              !decide (j.val < t' + 1) || !x (slotVar t (affineSlot t a b r j))) := by
                          have hpos1 : decide (t' + 1 > 0) = true := decide_eq_true (Nat.succ_pos t')
                          rw [hpos1, Bool.true_and]
                          dcases ht0 : t' = 0
                          · subst ht0
                            simp only [↓reduceIte]
                            cases hx0 : x (slotVar t (affineSlot t a b r ⟨0, ht1⟩))
                            · rw [eq_comm]
                              simp only [Bool.not_false, List.all_eq_true, List.mem_finRange,
                                  Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
                              intro j _; dcases hj0 : j.val = 0
                              · right; have : j = ⟨0, ht1⟩ := Fin.ext hj0; rw [this, hx0]
                              · left; omega
                            · rw [eq_comm]
                              simp only [Bool.not_true, Bool.false_eq_true, iff_false,
                                  Bool.not_eq_true, List.all_eq_false]
                              exact ⟨⟨0, ht1⟩, List.mem_finRange _, by simp [hx0]⟩
                          · have hpos0 : decide (t' > 0) = true := decide_eq_true (Nat.pos_of_ne_zero ht0)
                            simp only [ht0, ↓reduceIte, hpos0, Bool.true_and]
                            rw [Bool.eq_iff_iff, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
                            constructor
                            · rintro ⟨ha, hb⟩ j hj
                              dcases hjt : j.val = t'
                              · have : j = ⟨t', ht1⟩ := Fin.ext hjt
                                subst this; simp [hb]
                              · have := ha j hj
                                simp only [Bool.or_eq_true, Bool.not_eq_true',
                                  decide_eq_false_iff_not, not_lt] at this ⊢
                                rcases this with hle | hgood
                                · left; omega
                                · exact Or.inr hgood
                            · intro hall
                              refine ⟨fun j hj => ?_, ?_⟩
                              · have := hall j hj
                                simp only [Bool.or_eq_true, Bool.not_eq_true',
                                  decide_eq_false_iff_not, not_lt] at this ⊢
                                rcases this with hle | hgood
                                · left; omega
                                · exact Or.inr hgood
                              · have := hall ⟨t', ht1⟩ (List.mem_finRange _)
                                simpa using this
                        rw [hcur_eq]
                        dcases hsucc : t' + 1 < L
                        · have : ¬(t' + 1 = L) := by omega
                          simp only [hsucc, ↓reduceIte, this]
                        · have heqL : t' + 1 = L := by omega
                          simp only [hsucc, ↓reduceIte, heqL, hL_ne0, Nat.lt_irrefl]
                          have hposL : decide (L > 0) = true := decide_eq_true (Nat.pos_of_ne_zero hL_ne0)
                          rw [hposL, Bool.true_and]
                      · have hnot_succ : ¬(t' + 1 < L) := by omega
                        simp only [hltL, ↓reduceIte, hL_ne0, hnot_succ]
                        rw [hstep_at ⟨t', ht1⟩ _ false]
                        simp only [hp, hjt_not, ↓reduceIte, hfind, hltL]
    have hm_full := hfold_take m (le_refl m)
    rw [List.take_of_length_le (by simp)] at hm_full
    change ((List.finRange m).map fLvl).foldl step (mk sat false) = _
    rw [hm_full]
    dsimp only [rEval]
    dsimp only [r]
    dcases hp : ord k ∈ fixedPos
    · simp only [hp, ↓reduceIte]
      congr 3; funext j; simp [j.isLt]
    · dcases hn : (List.finRange m).any (fun j => decide ((ord k, j) ∈ fixedNeg)) = true
      · simp only [hp, hn, ↓reduceIte]
        congr 3; funext j; simp [j.isLt]
      · have hhn : ((List.finRange m).any fun j => decide ((ord k, j) ∈ fixedNeg)) = false :=
          Bool.eq_false_iff.mpr hn
        simp only [hp, hhn, Bool.false_eq_true, ↓reduceIte]
        cases hfind : blocks.find? (fun p => decide (p.1 = ord k)) with
        | none => simp [Bool.or_false]
        | some p =>
            rcases p with ⟨r', kind⟩
            have heq_r' : r' = ord k := by
              have hs := List.find?_some hfind
              simpa using hs
            cases kind with
            | posOr =>
                simp only [↓reduceIte, evalBiksBlock]
                congr 3; funext j; simp [j.isLt]
            | negPref L =>
                have hmem_p : (ord k, BiksBlockKind.negPref L) ∈ blocks := by
                  rw [← heq_r']; exact List.mem_of_find?_eq_some hfind
                have hL_b := hlen_ok (ord k) L hmem_p
                have hnot_lt : ¬(m < L) := by omega
                have hL_ne0 : L ≠ 0 := by omega
                simp [hnot_lt, hL_ne0, evalBiksBlock, m]
  have hmid_fold : ∀ (ls : List (Fin V)) (sat : Bool),
      ((ls.flatMap fun k =>
        (List.finRange m).map fun j =>
          (⟨1 + k.val * m + j.val, by
            have hk := k.isLt; have hj := j.isLt
            have hmul : (k.val + 1) * m ≤ V * m := Nat.mul_le_mul_right m hk
            rw [Nat.add_mul, Nat.one_mul] at hmul; omega⟩ : Fin N)).foldl step (mk sat false)) =
        mk (sat || ls.any fun k => rEval (ord k)) false := by
    intro ls
    induction ls with
    | nil => intro sat; simp
    | cons k rest ih =>
        intro sat
        rw [List.flatMap_cons, List.foldl_append, hslice k sat, ih, List.any_cons, Bool.or_assoc]
  rw [hstep0, hmid_fold]
  have htail_res := htail_fold _ (!x (selVar t a b) || (List.finRange V).any fun k => rEval (ord k)) false htail_mem
  rw [htail_res]
  have hbool_toNat : ∀ b : Bool, decide (b.toNat = 1) = b := by intro b; cases b <;> rfl
  rw [hbool_toNat, Bool.eq_iff_iff]
  have hany_V : ((List.finRange V).any fun k => rEval (ord k)) = true ↔
      (fixedPos.any (fun r => (List.finRange m).any fun j => x (slotVar t (affineSlot t a b r j))) ||
       fixedNeg.any (fun p => !x (slotVar t (affineSlot t a b p.1 p.2))) ||
       blocks.any (fun q => evalBiksBlock a b x q.1 q.2)) = true := by
    simp only [Bool.or_eq_true, List.any_eq_true, List.mem_finRange, true_and]
    constructor
    · rintro ⟨k, hk⟩
      dsimp only [rEval] at hk
      dcases hp : ord k ∈ fixedPos
      · simp only [hp, ↓reduceIte] at hk
        exact Or.inl (Or.inl ⟨ord k, hp, by simpa [List.any_eq_true] using hk⟩)
      · dcases hn : (List.finRange m).any (fun j => decide ((ord k, j) ∈ fixedNeg)) = true
        · simp only [hp, hn, ↓reduceIte, List.any_eq_true, List.mem_finRange, true_and,
            Bool.and_eq_true, decide_eq_true_eq] at hk
          obtain ⟨j, hmem_neg, hval⟩ := hk
          exact Or.inl (Or.inr ⟨(ord k, j), hmem_neg, hval⟩)
        · simp only [hp, hn, ↓reduceIte] at hk
          cases hfind : blocks.find? (fun p => decide (p.1 = ord k)) with
          | none => rw [hfind] at hk; cases hk
          | some q =>
              rw [hfind] at hk
              have hq_mem : q ∈ blocks := List.mem_of_find?_eq_some hfind
              have heq_q : q.1 = ord k := by
                have hs := List.find?_some hfind
                simpa using hs
              rw [← heq_q] at hk
              exact Or.inr ⟨q, hq_mem, hk⟩
    · rintro ((⟨r, hr, hrx⟩ | ⟨⟨r, j⟩, hp_mem, hpx⟩) | ⟨⟨r, kind⟩, hq_mem, hqx⟩)
      · refine ⟨ord.symm r, ?_⟩
        rw [ord.apply_symm_apply]
        dsimp only [rEval]; simp [hr, hrx]
      · refine ⟨ord.symm r, ?_⟩
        rw [ord.apply_symm_apply]
        have hnot_pos : r ∉ fixedPos := fun hp => hdisj_pos_neg r hp (r, j) hp_mem rfl
        have hneg_any : ((List.finRange m).any fun j' => decide ((r, j') ∈ fixedNeg)) = true := by
          rw [List.any_eq_true]; exact ⟨j, List.mem_finRange _, decide_eq_true hp_mem⟩
        dsimp only [rEval]
        simp only [hnot_pos, ↓reduceIte, hneg_any, List.any_eq_true, List.mem_finRange, true_and,
          Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨j, hp_mem, hpx⟩
      · refine ⟨ord.symm r, ?_⟩
        rw [ord.apply_symm_apply]
        have hnot_pos : r ∉ fixedPos := fun hp => hdisj_pos_blk r hp (r, kind) hq_mem rfl
        have hnot_neg : ¬ ((List.finRange m).any fun j' => decide ((r, j') ∈ fixedNeg)) = true := by
          rw [List.any_eq_true]; rintro ⟨j', _, hj'⟩
          exact hdisj_neg_blk (r, j') (decide_eq_true_eq.mp hj') (r, kind) hq_mem rfl
        have hfind_some : blocks.find? (fun p => decide (p.1 = r)) = some (r, kind) := by
          cases hf : blocks.find? (fun p => decide (p.1 = r)) with
          | none =>
              exfalso
              have := List.find?_eq_none.mp hf (r, kind) hq_mem
              simp at this
          | some p' =>
              have hp'_mem : p' ∈ blocks := List.mem_of_find?_eq_some hf
              have hp'_eq : p'.1 = r := by
                have hs := List.find?_some hf
                simpa using hs
              have hnod_pair : ∀ (l : List (Fin V × BiksBlockKind)), (l.map Prod.fst).Nodup →
                  ∀ u v, u ∈ l → v ∈ l → u.1 = v.1 → u = v := by
                intro l hl
                induction l with
                | nil => intro _ _ h; cases h
                | cons w ws ihw =>
                    intro u v hu hv huv
                    rcases List.nodup_cons.mp hl with ⟨hw_mem, hws_nod⟩
                    rcases List.mem_cons.mp hu with rfl | hu' <;> rcases List.mem_cons.mp hv with rfl | hv'
                    · rfl
                    · exfalso; exact hw_mem (huv ▸ List.mem_map.mpr ⟨v, hv', rfl⟩)
                    · exfalso; exact hw_mem (huv.symm ▸ List.mem_map.mpr ⟨u, hu', rfl⟩)
                    · exact ihw hws_nod u v hu' hv' huv
              have heq_p := hnod_pair blocks hnod p' (r, kind) hp'_mem hq_mem hp'_eq
              rw [heq_p]
        have hhn' : ((List.finRange m).any fun j' => decide ((r, j') ∈ fixedNeg)) = false :=
          Bool.eq_false_iff.mpr hnot_neg
        dsimp only [rEval]
        simp only [hnot_pos, hhn', Bool.false_eq_true, ↓reduceIte, hfind_some, hqx]
  simp only [Bool.or_eq_true, Bool.or_assoc] at hany_V ⊢
  rw [hany_V]

/-! ### 3B.4: Polynomial `OBDD(∧, ∃, reorder)` Refutation of `biksReorderSepCNF` -/

private def biksSub_cast {N : Nat} {π : Equiv.Perm (Fin N)} {cnf : CNF N}
    {D₁ D₂ : OBDD N} (h : D₁ = D₂) (P : ConjSubproof π cnf D₁) :
    ConjSubproof π cnf D₂ :=
  h ▸ P

@[simp] private theorem biksSub_cast_size {N : Nat} {π : Equiv.Perm (Fin N)} {cnf : CNF N}
    {D₁ D₂ : OBDD N} (h : D₁ = D₂) (P : ConjSubproof π cnf D₁) :
    (biksSub_cast h P).totalSize = P.totalSize := by
  subst h; rfl

private def orifyAllPosClause (t : Nat) (a : Fin (biksPrime t - 1)) (b : Fin (biksPrime t))
    (pref : Clause (biksNumVars t)) : Clause (biksV t) → Clause (biksNumVars t)
  | [] => pref
  | ⟨r, _⟩ :: rest =>
      orifyAllPosClause t a b (pref ++ (List.finRange (biksM t)).map fun j =>
        ⟨slotVar t (affineSlot t a b r j), true⟩) rest

private theorem orifyClauseAcc_all_pos {t : Nat} (a : Fin (biksPrime t - 1))
    (b : Fin (biksPrime t)) (cl : Clause (biksV t)) (pref : Clause (biksNumVars t))
    (hpos : ∀ lt₀ ∈ cl, lt₀.sign = true) :
    orifyClauseAcc t a b pref cl = [orifyAllPosClause t a b pref cl] := by
  induction cl generalizing pref with
  | nil => rfl
  | cons lt₀ rest ih =>
      rcases lt₀ with ⟨r, s⟩
      have hs : s = true := hpos ⟨r, s⟩ List.mem_cons_self
      subst hs
      dsimp only [orifyClauseAcc, orifyAllPosClause]
      exact ih _ (fun l hl => hpos l (List.mem_cons_of_mem _ hl))

private theorem uVarCnt_inj {n k : Nat} {u₁ u₂ : Fin (n + 1)} {c₁ c₂ : Fin (k + 1)}
    (h : uVarCnt n k u₁ c₁ = uVarCnt n k u₂ c₂) : u₁ = u₂ ∧ c₁ = c₂ := by
  have hv := congrArg Fin.val h
  dsimp only [uVarCnt, splitVarX, cntSlot] at hv
  have hsum : u₁.val * (k + 1) + c₁.val = u₂.val * (k + 1) + c₂.val := by omega
  have hdiv := congrArg (fun z => z / (k + 1)) hsum
  have hmod := congrArg (fun z => z % (k + 1)) hsum
  have hkpos : 0 < k + 1 := Nat.succ_pos k
  rw [Nat.mul_comm u₁.val _, Nat.mul_comm u₂.val _,
    Nat.mul_add_div hkpos, Nat.mul_add_div hkpos,
    Nat.div_eq_of_lt c₁.isLt, Nat.div_eq_of_lt c₂.isLt] at hdiv
  simp only [Nat.add_zero] at hdiv
  rw [Nat.mul_comm u₁.val _, Nat.mul_comm u₂.val _,
    Nat.mul_add_mod, Nat.mul_add_mod,
    Nat.mod_eq_of_lt c₁.isLt, Nat.mod_eq_of_lt c₂.isLt] at hmod
  exact ⟨Fin.ext hdiv, Fin.ext hmod⟩

private theorem uVarCnt_ne_uVarQ {n k : Nat} (u₁ : Fin (n + 1)) (c₁ : Fin (k + 1)) (u₂ : Fin n) :
    uVarCnt n k u₁ c₁ ≠ uVarQ n k u₂ := by
  intro h
  have hv := congrArg Fin.val h
  dsimp only [uVarCnt, uVarQ, splitVarX, cntSlot, qSlot] at hv
  omega

private theorem uVarCol_inj_u {n k : Nat} {u₁ u₂ : Fin n} {c : Fin (k - 1)}
    (hne : u₁ ≠ u₂) : uVarCol n k u₁ c ≠ uVarCol n k u₂ c := by
  intro h
  have hv := congrArg Fin.val h
  dsimp only [uVarCol, splitVarY, colorSlotVar] at hv
  have hc := c.isLt
  have hmul : u₁.val * (k - 1) + c.val = u₂.val * (k - 1) + c.val := by omega
  have hne_val : u₁.val ≠ u₂.val := fun he => hne (Fin.ext he)
  rcases Nat.lt_or_gt_of_ne hne_val with hlt | hgt
  · have hm : (u₁.val + 1) * (k - 1) ≤ u₂.val * (k - 1) := Nat.mul_le_mul_right _ hlt
    rw [Nat.add_mul, Nat.one_mul] at hm; omega
  · have hm : (u₂.val + 1) * (k - 1) ≤ u₁.val * (k - 1) := Nat.mul_le_mul_right _ hgt
    rw [Nat.add_mul, Nat.one_mul] at hm; omega

private theorem uVarX_ne_uVarZ {n k : Nat} (x : Fin (unaryCC_nA n k)) (z : Fin (n * n)) :
    splitVarX (unaryCC_nA n k) (n * (k - 1)) (n * n) x ≠
      splitVarZ (unaryCC_nA n k) (n * (k - 1)) (n * n) z := by
  intro h
  have hv := congrArg Fin.val h
  dsimp only [splitVarX, splitVarZ] at hv
  have hx := x.isLt
  omega

private theorem uVarY_ne_uVarZ {n k : Nat} (y : Fin (n * (k - 1))) (z : Fin (n * n)) :
    splitVarY (unaryCC_nA n k) (n * (k - 1)) (n * n) y ≠
      splitVarZ (unaryCC_nA n k) (n * (k - 1)) (n * n) z := by
  intro h
  have hv := congrArg Fin.val h
  dsimp only [splitVarY, splitVarZ] at hv
  have hy := y.isLt
  omega

private theorem nodup_three {α : Type} {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ([a, b, c] : List α).Nodup := by
  simp [List.nodup_cons, hab, hac, hbc]

private theorem unaryCC_clause_shape {n k : Nat} (cl : Clause (unaryCCTotalVars n k))
    (hcl : cl ∈ (unaryCCSplitCNF n k).toCNF) :
    if cl.all Lit.sign then (∀ lt₀ ∈ cl, lt₀.sign = true)
    else (cl.map Lit.var).Nodup ∧ cl.length ≤ 3 ∧ (cl.filter (fun l => !l.sign)).length ≤ 3 := by
  dsimp only [SplitCNF.toCNF, unaryCCSplitCNF] at hcl
  rcases List.mem_append.mp hcl with hA | hB
  · dsimp only [unaryCCClausesA] at hA
    rcases List.mem_append.mp hA with h123 | h4
    · rcases List.mem_append.mp h123 with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · obtain ⟨c, _, rfl⟩ := List.mem_map.mp h1
          simp [List.all]
        · obtain ⟨u, _, h2'⟩ := List.mem_flatMap.mp h2
          obtain ⟨c, _, h2''⟩ := List.mem_flatMap.mp h2'
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h2''
          rcases h2'' with rfl | rfl
          · dsimp only [List.all, Lit.sign]; simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            refine ⟨nodup_three ?_ ?_ ?_, by simp, by simp⟩
            · intro h; exact absurd (Fin.mk.inj (uVarCnt_inj h).1) (by omega)
            · intro h; exact absurd (Fin.mk.inj (uVarCnt_inj h).1) (by omega)
            · intro h; exact absurd (Fin.mk.inj (uVarCnt_inj h).2) (by omega)
          · dsimp only [List.all, Lit.sign]; simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            refine ⟨nodup_three ?_ ?_ ?_, by simp, by simp⟩
            · intro h; exact absurd (Fin.mk.inj (uVarCnt_inj h).1) (by omega)
            · exact uVarCnt_ne_uVarQ _ _ _
            · exact uVarCnt_ne_uVarQ _ _ _
      · obtain rfl := List.mem_singleton.mp h3
        simp [List.all]
    · obtain ⟨u, _, h4'⟩ := List.mem_flatMap.mp h4
      obtain ⟨v, _, h4''⟩ := List.mem_flatMap.mp h4'
      dcases huv : u.val < v.val
      · simp only [huv, ↓reduceIte, List.mem_singleton] at h4''
        subst h4''
        dsimp only [List.all, Lit.sign]; simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        refine ⟨nodup_three ?_ (uVarX_ne_uVarZ _ _) (uVarX_ne_uVarZ _ _), by simp, by simp⟩
        intro h; have hv := congrArg Fin.val h; dsimp only [uVarQ, splitVarX, qSlot] at hv; omega
      · simp [huv] at h4''
  · dsimp only [unaryCCClausesB] at hB
    rcases List.mem_append.mp hB with h1 | h2
    · obtain ⟨u, _, rfl⟩ := List.mem_map.mp h1
      simp only [List.all_eq_true, List.mem_map]
      have hall : ∀ lt₀ : Lit (unaryCCTotalVars n k),
          (∃ c, { var := uVarCol n k u c, sign := true } = lt₀) → lt₀.sign = true := by
        rintro _ ⟨c, rfl⟩; rfl
      simp [hall]
    · obtain ⟨u, _, h2'⟩ := List.mem_flatMap.mp h2
      obtain ⟨v, _, h2''⟩ := List.mem_flatMap.mp h2'
      dcases huv : u.val < v.val
      · simp only [huv, ↓reduceIte] at h2''
        obtain ⟨c, _, rfl⟩ := List.mem_map.mp h2''
        dsimp only [List.all, Lit.sign]; simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact ⟨nodup_three (uVarCol_inj_u (fun he => by subst he; exact Nat.lt_irrefl _ huv))
          (uVarY_ne_uVarZ _ _) (uVarY_ne_uVarZ _ _), by simp, by simp⟩
      · simp [huv] at h2''

private def biksLitToBlock {t : Nat} (lt₀ : Lit (biksV t)) : Fin (biksV t) × BiksBlockKind :=
  (lt₀.var, if lt₀.sign then .posOr else .negPref (biksM t))

private theorem evalBiksBlock_biksLitToBlock {t : Nat} (a : Fin (biksPrime t - 1))
    (b : Fin (biksPrime t)) (x : Assignment (biksNumVars t)) (lt₀ : Lit (biksV t)) :
    evalBiksBlock a b x (biksLitToBlock lt₀).1 (biksLitToBlock lt₀).2 =
      lt₀.eval (orPullback t a b x) := by
  rcases lt₀ with ⟨r, sg⟩
  cases sg
  · simp [biksLitToBlock, evalBiksBlock_negPref_all, Lit.eval, orPullback]
  · simp [biksLitToBlock, evalBiksBlock, Lit.eval, orPullback]

private theorem blocks_nodup_disjoint {V m : Nat}
    {fixedPos : List (Fin V)} {fixedNeg : List (Fin V × Fin m)}
    {blocks : List (Fin V × BiksBlockKind)}
    (hnod : (fixedPos ++ fixedNeg.map Prod.fst ++ blocks.map Prod.fst).Nodup) :
    (blocks.map Prod.fst).Nodup ∧
    (∀ r ∈ fixedPos, ∀ p ∈ fixedNeg, r ≠ p.1) ∧
    (∀ r ∈ fixedPos, ∀ p ∈ blocks, r ≠ p.1) ∧
    (∀ p ∈ fixedNeg, ∀ q ∈ blocks, p.1 ≠ q.1) := by
  rw [List.nodup_append, List.nodup_append] at hnod
  rcases hnod with ⟨⟨_, _, hpn⟩, hblk, h12⟩
  refine ⟨hblk,
    fun r hr p hp heq => hpn r hr p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩) heq,
    fun r hr p hp heq => h12 r (List.mem_append_left _ hr) p.1
      (List.mem_map.mpr ⟨p, hp, rfl⟩) heq,
    fun p hp q hq heq => h12 p.1 (List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩))
      q.1 (List.mem_map.mpr ⟨q, hq, rfl⟩) heq⟩

private theorem blockSpecOBDD_spec_clean {t : Nat} (ht : 1 ≤ t) (a : Fin (biksPrime t - 1))
    (b : Fin (biksPrime t)) (fixedPos : List (Fin (biksV t)))
    (fixedNeg : List (Fin (biksV t) × Fin (biksM t)))
    (blocks : List (Fin (biksV t) × BiksBlockKind))
    (hnod : (fixedPos ++ fixedNeg.map Prod.fst ++ blocks.map Prod.fst).Nodup)
    (hlen_ok : ∀ r len, (r, BiksBlockKind.negPref len) ∈ blocks → 1 ≤ len ∧ len ≤ biksM t) :
    let D := blockSpecOBDD ht a b fixedPos fixedNeg blocks
    WellOrderedOBDD (piAB ht a b) D = true ∧
    D.size = 4 * (biksNumVars t + 1) ∧
    ∀ x : Assignment (biksNumVars t),
      evalOBDD D x =
        (!x (selVar t a b) ||
          fixedPos.any (fun r => (List.finRange (biksM t)).any fun j =>
            x (slotVar t (affineSlot t a b r j))) ||
          fixedNeg.any (fun p => !x (slotVar t (affineSlot t a b p.1 p.2))) ||
          blocks.any (fun q => evalBiksBlock a b x q.1 q.2)) := by
  obtain ⟨hb, hp, hpb, hnb⟩ := blocks_nodup_disjoint hnod
  exact blockSpecOBDD_spec ht a b fixedPos fixedNeg blocks hb hp hpb hnb hlen_ok

private theorem nodup_move_mid {α : Type} {xs ys zs : List α} {x : α}
    (h : (xs ++ ys ++ (x :: zs)).Nodup) : (xs ++ (ys ++ [x]) ++ zs).Nodup := by
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h

private theorem nodup_move_fst {α : Type} {xs ys zs : List α} {x : α}
    (h : (xs ++ ys ++ (x :: zs)).Nodup) : ((xs ++ [x]) ++ ys ++ zs).Nodup := by
  have hperm : List.Perm ((xs ++ [x]) ++ ys ++ zs) (xs ++ ys ++ (x :: zs)) := by
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    exact List.Perm.append_left xs List.perm_middle.symm
  exact hperm.nodup_iff.mpr h

private abbrev biksPosLits (t : Nat) (a : Fin (biksPrime t - 1)) (b : Fin (biksPrime t))
    (r : Fin (biksV t)) : Clause (biksNumVars t) :=
  (List.finRange (biksM t)).map fun j =>
    (⟨slotVar t (affineSlot t a b r j), true⟩ : Lit (biksNumVars t))

private theorem biksLitToBlock_fst {t : Nat} (rest : Clause (biksV t)) :
    (rest.map (biksLitToBlock (t := t))).map Prod.fst = rest.map Lit.var := by
  rw [List.map_map]; rfl

private theorem biksLitToBlock_hlen {t : Nat} (ht : 1 ≤ t) (rest : Clause (biksV t))
    {r' : Fin (biksV t)} {len : Nat}
    (hm : (r', BiksBlockKind.negPref len) ∈ rest.map (biksLitToBlock (t := t))) :
    1 ≤ len ∧ len ≤ biksM t := by
  obtain ⟨l, _, hl⟩ := List.mem_map.mp hm
  rcases l with ⟨_, sg⟩
  cases sg
  · simp only [biksLitToBlock, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq,
      BiksBlockKind.negPref.injEq] at hl
    have hm_pos : 1 ≤ biksM t := by have := biksV_pos ht; dsimp [biksM]; omega
    exact ⟨hm_pos.trans_eq hl.2, hl.2.symm.le⟩
  · simp [biksLitToBlock] at hl

private def biksNegLoop {t : Nat} (ht : 1 ≤ t) (a : Fin (biksPrime t - 1))
    (b : Fin (biksPrime t)) (fixedPos : List (Fin (biksV t)))
    (fixedNeg : List (Fin (biksV t) × Fin (biksM t)))
    (r : Fin (biksV t)) (rest : Clause (biksV t))
    (hnod : (fixedPos ++ fixedNeg.map Prod.fst ++ (r :: rest.map Lit.var)).Nodup)
    (B : Nat)
    (Pbase : ∀ j : Fin (biksM t),
      { P : ConjSubproof (piAB ht a b) (biksReorderSepCNF t)
        (blockSpecOBDD ht a b fixedPos (fixedNeg ++ [(r, j)]) (rest.map biksLitToBlock)) //
        P.totalSize ≤ B }) :
    ∀ (k : Nat) (hk : k < biksM t),
      { P : ConjSubproof (piAB ht a b) (biksReorderSepCNF t)
        (blockSpecOBDD ht a b fixedPos fixedNeg ((r, .negPref (k + 1)) :: rest.map biksLitToBlock)) //
        P.totalSize ≤ (k + 1) * (B + 4 * (biksNumVars t + 1)) }
  | 0, hk0 => by
      have h0 : 0 < biksM t := hk0
      let j0 : Fin (biksM t) := ⟨0, h0⟩
      have hnod_base : (fixedPos ++ (fixedNeg ++ [(r, j0)]).map Prod.fst ++
          (rest.map biksLitToBlock).map Prod.fst).Nodup := by
        rw [List.map_append, List.map_cons, List.map_nil, biksLitToBlock_fst]
        exact nodup_move_mid hnod
      have hnod_tgt : (fixedPos ++ fixedNeg.map Prod.fst ++
          ((r, .negPref 1) :: rest.map biksLitToBlock).map Prod.fst).Nodup := by
        simpa only [List.map_cons, biksLitToBlock_fst, List.append_assoc] using hnod
      have hspec1 := blockSpecOBDD_spec_clean ht a b fixedPos (fixedNeg ++ [(r, j0)])
        (rest.map biksLitToBlock) hnod_base (fun _ _ hm => biksLitToBlock_hlen ht rest hm)
      have hspec2 := blockSpecOBDD_spec_clean ht a b fixedPos fixedNeg
        ((r, .negPref 1) :: rest.map biksLitToBlock) hnod_tgt (fun r' len hm => by
          rcases List.mem_cons.mp hm with heq | htl
          · cases heq; exact ⟨le_rfl, h0⟩
          · exact biksLitToBlock_hlen ht rest htl)
      refine ⟨(Pbase j0).1.weaken hspec2.1 fun x hx => ?_, ?_⟩
      · rw [hspec1.2.2 x] at hx
        rw [hspec2.2.2 x]
        simp only [List.any_append, List.any_cons, List.any_nil, Bool.or_false,
          Bool.or_eq_true, j0] at hx ⊢
        rw [evalBiksBlock_negPref_one ht a b x r]
        tauto
      · rw [ConjSubproof.weaken_size, hspec2.2.1, Nat.one_mul]
        exact Nat.add_le_add_right (Pbase j0).2 _
  | k + 1, hk1 => by
      have hk : k < biksM t := Nat.lt_of_succ_lt hk1
      let jk1 : Fin (biksM t) := ⟨k + 1, hk1⟩
      have Pprev := biksNegLoop ht a b fixedPos fixedNeg r rest hnod B Pbase k hk
      have hnod_1 : (fixedPos ++ fixedNeg.map Prod.fst ++
          ((r, .negPref (k + 1)) :: rest.map biksLitToBlock).map Prod.fst).Nodup := by
        simpa only [List.map_cons, biksLitToBlock_fst, List.append_assoc] using hnod
      have hnod_2 : (fixedPos ++ (fixedNeg ++ [(r, jk1)]).map Prod.fst ++
          (rest.map biksLitToBlock).map Prod.fst).Nodup := by
        rw [List.map_append, List.map_cons, List.map_nil, biksLitToBlock_fst]
        exact nodup_move_mid hnod
      have hnod_3 : (fixedPos ++ fixedNeg.map Prod.fst ++
          ((r, .negPref (k + 2)) :: rest.map biksLitToBlock).map Prod.fst).Nodup := by
        simpa only [List.map_cons, biksLitToBlock_fst, List.append_assoc] using hnod
      have hspec1 := blockSpecOBDD_spec_clean ht a b fixedPos fixedNeg
        ((r, .negPref (k + 1)) :: rest.map biksLitToBlock) hnod_1 (fun r' len hm => by
          rcases List.mem_cons.mp hm with heq | htl
          · cases heq; exact ⟨Nat.succ_pos _, hk⟩
          · exact biksLitToBlock_hlen ht rest htl)
      have hspec2 := blockSpecOBDD_spec_clean ht a b fixedPos (fixedNeg ++ [(r, jk1)])
        (rest.map biksLitToBlock) hnod_2 (fun _ _ hm => biksLitToBlock_hlen ht rest hm)
      have hspec3 := blockSpecOBDD_spec_clean ht a b fixedPos fixedNeg
        ((r, .negPref (k + 2)) :: rest.map biksLitToBlock) hnod_3 (fun r' len hm => by
          rcases List.mem_cons.mp hm with heq | htl
          · cases heq; exact ⟨Nat.succ_pos _, hk1⟩
          · exact biksLitToBlock_hlen ht rest htl)
      refine ⟨Pprev.1.combine (Pbase jk1).1 hspec3.1 fun x hx1 hx2 => ?_, ?_⟩
      · rw [hspec1.2.2 x] at hx1
        rw [hspec2.2.2 x] at hx2
        rw [hspec3.2.2 x]
        simp only [List.any_append, List.any_cons, List.any_nil, Bool.or_false,
          Bool.or_eq_true, jk1] at hx1 hx2 ⊢
        rw [evalBiksBlock_negPref_succ a b x r (k + 1) hk1]
        simp only [Bool.and_eq_true]
        rcases hx1 with hbase | (hp1 | hrest)
        · exact Or.inl hbase
        · rcases hx2 with ((h1 | h2) | (h3 | h3')) | h4
          · exact Or.inl (Or.inl (Or.inl h1))
          · exact Or.inl (Or.inl (Or.inr h2))
          · exact Or.inl (Or.inr h3)
          · exact Or.inr (Or.inl ⟨hp1, h3'⟩)
          · exact Or.inr (Or.inr h4)
        · exact Or.inr (Or.inr hrest)
      · rw [ConjSubproof.combine_size, hspec3.2.1]
        have h1 := Pprev.2
        have h2 := (Pbase jk1).2
        have hmul : (k + 1 + 1) * (B + 4 * (biksNumVars t + 1)) =
            (k + 1) * (B + 4 * (biksNumVars t + 1)) + (B + 4 * (biksNumVars t + 1)) := by
          rw [Nat.add_mul, Nat.one_mul]
        omega

private def deriveOrClauseAcc {t : Nat} (ht : 1 ≤ t) (a : Fin (biksPrime t - 1))
    (b : Fin (biksPrime t)) :
    (rem : Clause (biksV t)) →
    (fixedPos : List (Fin (biksV t))) →
    (fixedNeg : List (Fin (biksV t) × Fin (biksM t))) →
    (prefCl : Clause (biksNumVars t)) →
    (∀ c' ∈ orifyClauseAcc t a b prefCl rem, c' ∈ biksReorderSepCNF t) →
    (∀ x : Assignment (biksNumVars t), prefCl.eval x =
      (!x (selVar t a b) ||
        fixedPos.any (fun r => (List.finRange (biksM t)).any fun j =>
          x (slotVar t (affineSlot t a b r j))) ||
        fixedNeg.any (fun p => !x (slotVar t (affineSlot t a b p.1 p.2))))) →
    (fixedPos ++ fixedNeg.map Prod.fst ++ rem.map Lit.var).Nodup →
    { P : ConjSubproof (piAB ht a b) (biksReorderSepCNF t)
      (blockSpecOBDD ht a b fixedPos fixedNeg (rem.map biksLitToBlock)) //
      P.totalSize ≤ (biksM t + 1) ^ (rem.filter (fun l => !l.sign)).length *
        (rem.length + 2) * (4 * (biksNumVars t + 1)) }
  | [], fixedPos, fixedNeg, prefCl, hmem, hpref, hnod => by
      have hc'_mem : prefCl ∈ biksReorderSepCNF t := hmem prefCl (by simp [orifyClauseAcc])
      have hnod_nil : (fixedPos ++ fixedNeg.map Prod.fst ++
          (([] : Clause (biksV t)).map biksLitToBlock).map Prod.fst).Nodup := by
        simpa using hnod
      have hspec := blockSpecOBDD_spec_clean ht a b fixedPos fixedNeg [] hnod_nil
        (fun _ _ h => by cases h)
      refine ⟨ConjSubproof.ofAxiom hc'_mem hspec.1 fun x hx => ?_, ?_⟩
      · have hp := hpref x
        dsimp only [Clause.eval] at hp hx
        rw [hp] at hx
        change evalOBDD (blockSpecOBDD ht a b fixedPos fixedNeg []) x = true
        rw [hspec.2.2 x]
        simpa [List.any_nil, Bool.or_false] using hx
      · rw [ConjSubproof.ofAxiom_size]
        change (blockSpecOBDD ht a b fixedPos fixedNeg []).size ≤ _
        rw [hspec.2.1]; simp [Nat.le_mul_of_pos_left]
  | ⟨r, true⟩ :: rest, fixedPos, fixedNeg, prefCl, hmem, hpref, hnod => by
      have hmem' : ∀ c' ∈ orifyClauseAcc t a b (prefCl ++ biksPosLits t a b r) rest,
          c' ∈ biksReorderSepCNF t := fun c' hc' => hmem c' hc'
      have hpref' : ∀ x, (prefCl ++ biksPosLits t a b r).eval x =
          (!x (selVar t a b) ||
            (fixedPos ++ [r]).any (fun r' => (List.finRange (biksM t)).any fun j =>
              x (slotVar t (affineSlot t a b r' j))) ||
            fixedNeg.any (fun p => !x (slotVar t (affineSlot t a b p.1 p.2)))) := by
        intro x
        have hp := hpref x
        dsimp only [Clause.eval] at hp ⊢
        rw [List.any_append, hp]
        simp only [List.any_append, List.any_cons, List.any_nil, Bool.or_false,
          biksPosLits, List.any_map, Function.comp_def, Lit.eval, beq_true]
        rw [Bool.eq_iff_iff]; simp only [Bool.or_eq_true]; tauto
      have hnod' : ((fixedPos ++ [r]) ++ fixedNeg.map Prod.fst ++ rest.map Lit.var).Nodup :=
        nodup_move_fst (by simpa only [List.map_cons, List.append_assoc] using hnod)
      have Psub := deriveOrClauseAcc ht a b rest (fixedPos ++ [r]) fixedNeg
        (prefCl ++ biksPosLits t a b r) hmem' hpref' hnod'
      have hnod_1 : ((fixedPos ++ [r]) ++ fixedNeg.map Prod.fst ++
          (rest.map biksLitToBlock).map Prod.fst).Nodup := by
        simpa only [biksLitToBlock_fst, List.append_assoc] using hnod'
      have hnod_2 : (fixedPos ++ fixedNeg.map Prod.fst ++
          (((⟨r, true⟩ : Lit (biksV t)) :: rest).map biksLitToBlock).map Prod.fst).Nodup := by
        simpa only [List.map_cons, biksLitToBlock, biksLitToBlock_fst, List.append_assoc] using hnod
      have hspec1 := blockSpecOBDD_spec_clean ht a b (fixedPos ++ [r]) fixedNeg
        (rest.map biksLitToBlock) hnod_1 (fun _ _ hm => biksLitToBlock_hlen ht rest hm)
      have hspec2 := blockSpecOBDD_spec_clean ht a b fixedPos fixedNeg
        ((⟨r, true⟩ :: rest).map biksLitToBlock) hnod_2
        (fun _ _ hm => biksLitToBlock_hlen ht _ hm)
      refine ⟨Psub.1.weaken hspec2.1 fun x hx => ?_, ?_⟩
      · rw [hspec1.2.2 x] at hx
        rw [hspec2.2.2 x]
        simp only [List.map_cons, List.any_append, List.any_cons, List.any_nil, Bool.or_false,
          biksLitToBlock, evalBiksBlock, Bool.or_eq_true] at hx ⊢
        tauto
      · rw [ConjSubproof.weaken_size, hspec2.2.1]
        let negK := (rest.filter (fun l => !l.sign)).length
        have hfil : ((⟨r, true⟩ :: rest : Clause (biksV t)).filter (fun l => !l.sign)).length =
            negK := by simp [negK, List.filter_cons]
        rw [hfil, List.length_cons]
        have hpow : 1 ≤ (biksM t + 1) ^ negK := Nat.one_le_pow _ _ (Nat.succ_pos _)
        let S := 4 * (biksNumVars t + 1)
        have hS1 : S ≤ (biksM t + 1) ^ negK * S := by
          simpa only [Nat.one_mul] using Nat.mul_le_mul_right S hpow
        have hsub : Psub.1.totalSize ≤ (biksM t + 1) ^ negK * (rest.length + 2) * S := Psub.2
        calc Psub.1.totalSize + S
            ≤ (biksM t + 1) ^ negK * (rest.length + 2) * S + S := Nat.add_le_add_right hsub S
          _ ≤ (biksM t + 1) ^ negK * (rest.length + 2) * S + (biksM t + 1) ^ negK * S :=
              Nat.add_le_add_left hS1 _
          _ = (biksM t + 1) ^ negK * (rest.length + 1 + 2) * S := by ring
  | ⟨r, false⟩ :: rest, fixedPos, fixedNeg, prefCl, hmem, hpref, hnod => by
      have hm_pos : 0 < biksM t := by have := biksV_pos ht; dsimp [biksM]; omega
      have hnod_r : (fixedPos ++ fixedNeg.map Prod.fst ++ (r :: rest.map Lit.var)).Nodup := by
        simpa only [List.map_cons, List.append_assoc] using hnod
      set S := 4 * (biksNumVars t + 1)
      set negK := (rest.filter (fun l => !l.sign)).length
      set B := (biksM t + 1) ^ negK * (rest.length + 2) * S
      have Pbase : ∀ j : Fin (biksM t),
          { P : ConjSubproof (piAB ht a b) (biksReorderSepCNF t)
            (blockSpecOBDD ht a b fixedPos (fixedNeg ++ [(r, j)]) (rest.map biksLitToBlock)) //
            P.totalSize ≤ B } := fun j =>
        let pref' := prefCl ++ [⟨slotVar t (affineSlot t a b r j), false⟩]
        have hmem' : ∀ c' ∈ orifyClauseAcc t a b pref' rest, c' ∈ biksReorderSepCNF t :=
          fun c' hc' => hmem c' (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, hc'⟩)
        have hpref' : ∀ x, pref'.eval x =
            (!x (selVar t a b) ||
              fixedPos.any (fun r' => (List.finRange (biksM t)).any fun j' =>
                x (slotVar t (affineSlot t a b r' j'))) ||
              (fixedNeg ++ [(r, j)]).any (fun p => !x (slotVar t (affineSlot t a b p.1 p.2)))) := by
          intro x; dsimp only [Clause.eval] at hpref ⊢; rw [List.any_append, hpref x]
          simp only [List.any_append, List.any_cons, List.any_nil, Bool.or_false, Lit.eval, beq_false]
          rw [Bool.eq_iff_iff]; simp only [Bool.or_eq_true]; tauto
        have hnod' : (fixedPos ++ (fixedNeg ++ [(r, j)]).map Prod.fst ++ rest.map Lit.var).Nodup := by
          rw [List.map_append, List.map_cons, List.map_nil]; exact nodup_move_mid hnod_r
        deriveOrClauseAcc ht a b rest fixedPos (fixedNeg ++ [(r, j)]) pref' hmem' hpref' hnod'
      have Ppref := biksNegLoop ht a b fixedPos fixedNeg r rest hnod_r B Pbase (biksM t - 1)
        (Nat.sub_lt hm_pos Nat.one_pos)
      have hm1 : biksM t - 1 + 1 = biksM t := Nat.sub_add_cancel hm_pos
      have hcast : blockSpecOBDD ht a b fixedPos fixedNeg
          ((r, .negPref (biksM t - 1 + 1)) :: rest.map biksLitToBlock) =
          blockSpecOBDD ht a b fixedPos fixedNeg ((⟨r, false⟩ :: rest).map biksLitToBlock) := by
        simp only [List.map_cons, biksLitToBlock, Bool.false_eq_true, ↓reduceIte, hm1]
      refine ⟨biksSub_cast hcast Ppref.1, ?_⟩
      rw [biksSub_cast_size]
      have htotal_le : Ppref.1.totalSize ≤ biksM t * (B + S) := by simpa only [hm1] using Ppref.2
      have hfil : ((⟨r, false⟩ :: rest : Clause (biksV t)).filter (fun l => !l.sign)).length =
          negK + 1 := by simp [negK, List.filter_cons]
      have hpow : 1 ≤ (biksM t + 1) ^ negK := Nat.one_le_pow _ _ (Nat.succ_pos _)
      rw [hfil, List.length_cons]
      have hS1 : biksM t * S ≤ (biksM t + 1) * ((biksM t + 1) ^ negK * S) := by
        calc biksM t * S ≤ (biksM t + 1) * S := Nat.mul_le_mul_right S (Nat.le_succ _)
          _ ≤ (biksM t + 1) * ((biksM t + 1) ^ negK * S) :=
              Nat.mul_le_mul_left _ (by simpa only [Nat.one_mul] using Nat.mul_le_mul_right S hpow)
      calc _ ≤ biksM t * B + biksM t * S := by rw [← Nat.mul_add]; exact htotal_le
        _ ≤ biksM t * ((biksM t + 1) ^ negK * (rest.length + 2) * S) +
              (biksM t + 1) * ((biksM t + 1) ^ negK * S) := Nat.add_le_add le_rfl hS1
        _ ≤ (biksM t + 1) ^ (negK + 1) * (rest.length + 1 + 2) * S := by
            rw [Nat.pow_succ]
            have hid : (biksM t + 1) ^ negK * (biksM t + 1) * (rest.length + 1 + 2) * S =
                biksM t * ((biksM t + 1) ^ negK * (rest.length + 2) * S) +
                  (biksM t + 1) * ((biksM t + 1) ^ negK * S) +
                  (biksM t + 1) ^ negK * (rest.length + 2) * S := by ring
            rw [hid]; exact Nat.le_add_right _ _

private def deriveOrClause {t : Nat} (ht : 1 ≤ t) (a : Fin (biksPrime t - 1))
    (b : Fin (biksPrime t)) (cl : Clause (biksV t))
    (hcl : cl ∈ (unaryCCSplitCNF (biksN t) (biksK t)).toCNF) :
    { P : ConjSubproof (piAB ht a b) (biksReorderSepCNF t)
      (liftOrOBDD a b (clauseOBDD (vertexOrder (biksN t) (biksK t) (biksK_ge_two ht)) cl)) //
      P.totalSize ≤ (biksM t + 1) ^ 3 * 24 * (biksNumVars t + 1) } := by
  let ord := vertexOrder (biksN t) (biksK t) (biksK_ge_two ht)
  have hmem_base : ∀ c' ∈ orifyClauseAcc t a b [⟨selVar t a b, false⟩] cl,
      c' ∈ biksReorderSepCNF t := fun c' hc' =>
    List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨a, List.mem_finRange _,
      List.mem_flatMap.mpr ⟨b, List.mem_finRange _, List.mem_flatMap.mpr ⟨cl, hcl, hc'⟩⟩⟩)
  have hspec_tgt := liftOrOBDD_spec ht a b (wellOrdered_clauseOBDD ord cl)
  have hV_le : biksV t + 1 ≤ biksNumVars t + 1 := by
    have hp := biksPrime_lower t
    have hm_pos : 1 ≤ biksM t := by have := biksV_pos ht; dsimp [biksM]; omega
    have hL : biksV t ≤ biksL t := Nat.le_mul_of_pos_right _ hm_pos
    have hpp : biksPrime t ≤ biksPrime t * biksPrime t := Nat.le_mul_of_pos_right _ (by omega)
    dsimp only [biksNumVars]; omega
  have hlt_sz : (liftOrOBDD a b (clauseOBDD ord cl)).size ≤
      2 * (biksM t + 1) * (biksNumVars t + 1) := by
    rw [liftOrOBDD_size, clauseOBDD_size]
    have hmul : biksM t * ((biksV t + 1) * 2) ≤ biksM t * (2 * (biksNumVars t + 1)) :=
      Nat.mul_le_mul_left _ (by omega)
    calc biksM t * ((biksV t + 1) * 2) + 2 ≤ biksM t * (2 * (biksNumVars t + 1)) + 2 := by omega
      _ ≤ 2 * biksM t * (biksNumVars t + 1) + 2 * (biksNumVars t + 1) := by nlinarith
      _ = 2 * (biksM t + 1) * (biksNumVars t + 1) := by ring
  have hm_pow3 : biksM t + 1 ≤ (biksM t + 1) ^ 3 :=
    calc biksM t + 1 = (biksM t + 1) ^ 1 := (Nat.pow_one _).symm
      _ ≤ (biksM t + 1) ^ 3 := Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)
  have hshape := unaryCC_clause_shape cl hcl
  dcases hpos : cl.all Lit.sign = true
  · simp only [hpos, ↓reduceIte] at hshape
    have hc'_eq := orifyClauseAcc_all_pos a b cl [⟨selVar t a b, false⟩] hshape
    let c' := orifyAllPosClause t a b [⟨selVar t a b, false⟩] cl
    have hc'_mem : c' ∈ biksReorderSepCNF t :=
      hmem_base c' (by rw [hc'_eq]; exact List.mem_cons_self)
    refine ⟨ConjSubproof.ofAxiom hc'_mem hspec_tgt.1 fun x hx => ?_, ?_⟩
    · have hev := (orifyClauseAcc_eval_iff a b x cl [⟨selVar t a b, false⟩]).mp
        (fun c'' hc'' => by rw [hc'_eq, List.mem_singleton] at hc''; subst hc''; exact hx)
      rw [hspec_tgt.2.2 x, evalOBDD_clauseOBDD]; simpa [Clause.eval, Lit.eval, Bool.or_eq_true] using hev
    · rw [ConjSubproof.ofAxiom_size]
      calc _ ≤ 2 * (biksM t + 1) * (biksNumVars t + 1) := hlt_sz
        _ ≤ 2 * (biksM t + 1) ^ 3 * (biksNumVars t + 1) := by gcongr
        _ = (biksM t + 1) ^ 3 * 2 * (biksNumVars t + 1) := by ring
        _ ≤ (biksM t + 1) ^ 3 * 24 * (biksNumVars t + 1) := by gcongr; decide
  · simp only [Bool.eq_false_iff.mpr hpos, Bool.false_eq_true, ↓reduceIte] at hshape
    obtain ⟨hnod, hlen, hneg⟩ := hshape
    have hpref0 : ∀ x : Assignment (biksNumVars t), Clause.eval [⟨selVar t a b, false⟩] x =
        (!x (selVar t a b) ||
          ([] : List (Fin (biksV t))).any (fun r => (List.finRange (biksM t)).any fun j =>
            x (slotVar t (affineSlot t a b r j))) ||
          ([] : List (Fin (biksV t) × Fin (biksM t))).any (fun p =>
            !x (slotVar t (affineSlot t a b p.1 p.2)))) := fun x => by simp [Clause.eval, Lit.eval]
    have hnod0 : (([] : List (Fin (biksV t))) ++
        ([] : List (Fin (biksV t) × Fin (biksM t))).map Prod.fst ++ cl.map Lit.var).Nodup := by
      simpa using hnod
    have Pblk := deriveOrClauseAcc ht a b cl [] [] [⟨selVar t a b, false⟩] hmem_base hpref0 hnod0
    have hnod_blk : ([] ++ ([] : List (Fin (biksV t) × Fin (biksM t))).map Prod.fst ++
        (cl.map biksLitToBlock).map Prod.fst).Nodup := by
      simpa only [biksLitToBlock_fst, List.append_assoc, List.nil_append, List.map_nil] using hnod0
    have hspec_blk := blockSpecOBDD_spec_clean ht a b [] [] (cl.map biksLitToBlock) hnod_blk
      (fun _ _ hm => biksLitToBlock_hlen ht cl hm)
    refine ⟨Pblk.1.weaken hspec_tgt.1 fun x hx => ?_, ?_⟩
    · rw [hspec_blk.2.2 x] at hx; rw [hspec_tgt.2.2 x, evalOBDD_clauseOBDD]
      simpa only [Clause.eval, List.any_nil, Bool.or_false, List.any_map, Function.comp_def,
        evalBiksBlock_biksLitToBlock] using hx
    · rw [ConjSubproof.weaken_size]
      have hp_neg : (biksM t + 1) ^ (cl.filter (fun l => !l.sign)).length ≤ (biksM t + 1) ^ 3 :=
        Nat.pow_le_pow_right (Nat.succ_pos _) hneg
      have hacc' : Pblk.1.totalSize ≤ (biksM t + 1) ^ 3 * 20 * (biksNumVars t + 1) :=
        calc _ ≤ (biksM t + 1) ^ (cl.filter (fun l => !l.sign)).length *
                (cl.length + 2) * (4 * (biksNumVars t + 1)) := Pblk.2
          _ ≤ (biksM t + 1) ^ 3 * (3 + 2) * (4 * (biksNumVars t + 1)) := by gcongr
          _ = (biksM t + 1) ^ 3 * 20 * (biksNumVars t + 1) := by ring
      have hlt' : (liftOrOBDD a b (clauseOBDD ord cl)).size ≤ (biksM t + 1) ^ 3 * 4 * (biksNumVars t + 1) :=
        calc _ ≤ 2 * (biksM t + 1) * (biksNumVars t + 1) := hlt_sz
          _ ≤ 4 * (biksM t + 1) ^ 3 * (biksNumVars t + 1) := by gcongr; decide
          _ = (biksM t + 1) ^ 3 * 4 * (biksNumVars t + 1) := by ring
      calc _ ≤ (biksM t + 1) ^ 3 * 20 * (biksNumVars t + 1) +
              (biksM t + 1) ^ 3 * 4 * (biksNumVars t + 1) := Nat.add_le_add hacc' hlt'
        _ = (biksM t + 1) ^ 3 * 24 * (biksNumVars t + 1) := by ring

private structure BiksLiftState {t : Nat} (ht : 1 ≤ t) (a : Fin (biksPrime t - 1))
    (b : Fin (biksPrime t)) (origPrev : List (OBDD (biksV t))) where
  steps : List (OBDDConjStep (biksNumVars t))
  idxFn : Nat → Nat
  valid : obddConjStepsValid (piAB ht a b) (biksReorderSepCNF t) [] steps = true
  origOrd : ∀ D ∈ origPrev, WellOrderedOBDD (vertexOrder (biksN t) (biksK t) (biksK_ge_two ht)) D = true
  idxOk : ∀ k (hk : k < origPrev.length),
    let xs := steps.map OBDDConjStep.obdd
    xs[idxFn k]? = some (liftOrOBDD a b (origPrev[k]'hk))

private def biksLiftAppend {t : Nat} {ht : 1 ≤ t} {a : Fin (biksPrime t - 1)}
    {b : Fin (biksPrime t)} {origPrev : List (OBDD (biksV t))}
    (st : BiksLiftState ht a b origPrev) (mid : List (OBDDConjStep (biksNumVars t)))
    (step : OBDDConjStep (biksNumVars t)) (D : OBDD (biksV t))
    (hvmid : obddConjStepsValid (piAB ht a b) (biksReorderSepCNF t) (st.steps.map OBDDConjStep.obdd) mid = true)
    (hvstep : step.isValid (piAB ht a b) (biksReorderSepCNF t)
      (st.steps.map OBDDConjStep.obdd ++ mid.map OBDDConjStep.obdd) = true)
    (hD : WellOrderedOBDD (vertexOrder (biksN t) (biksK t) (biksK_ge_two ht)) D = true)
    (hstep : step.obdd = liftOrOBDD a b D) :
    BiksLiftState ht a b (origPrev ++ [D]) where
  steps := st.steps ++ mid ++ [step]
  idxFn := fun k => if k < origPrev.length then st.idxFn k else st.steps.length + mid.length
  valid := by
    simp only [obddConjStepsValid_append, List.nil_append, List.map_append, st.valid, hvmid,
      obddConjStepsValid, hvstep, Bool.and_true]
  origOrd := fun E hE => (List.mem_append.mp hE).elim (st.origOrd E) (fun h => List.mem_singleton.mp h ▸ hD)
  idxOk := fun k hk => by
    dsimp only; simp only [List.length_append, List.length_singleton] at hk
    simp only [List.map_append, List.map_cons, List.map_nil]
    dcases hk' : k < origPrev.length
    · have hok := st.idxOk k hk'; dsimp only at hok
      have hlt : st.idxFn k < (st.steps.map OBDDConjStep.obdd).length :=
        Nat.lt_of_not_le fun hge => by rw [List.getElem?_eq_none hge] at hok; cases hok
      simp only [hk', ↓reduceIte]
      rw [List.append_assoc, List.getElem?_append_left hlt, List.getElem_append_left hk']; exact hok
    · have hkeq : k = origPrev.length := by omega
      subst hkeq; simp only [Nat.lt_irrefl, ↓reduceIte]
      rw [List.append_assoc, List.getElem?_append_right (by simp), List.getElem?_append_right (by simp)]
      have hsub : st.steps.length + mid.length -
          (st.steps.map OBDDConjStep.obdd).length - (mid.map OBDDConjStep.obdd).length = 0 := by simp
      rw [hsub]; simp [hstep]

private def biksLiftStep {t : Nat} (ht : 1 ≤ t) (a : Fin (biksPrime t - 1))
    (b : Fin (biksPrime t)) (origPrev : List (OBDD (biksV t)))
    (st : BiksLiftState ht a b origPrev) :
    (s : OBDDConjStep (biksV t)) →
    s.isValid (vertexOrder (biksN t) (biksK t) (biksK_ge_two ht))
      (unaryCCSplitCNF (biksN t) (biksK t)).toCNF origPrev = true →
    { st' : BiksLiftState ht a b (origPrev ++ [s.obdd]) //
      st'.steps.foldl (fun acc x => acc + x.obdd.size) 0 ≤
        st.steps.foldl (fun acc x => acc + x.obdd.size) 0 +
          ((biksM t + 1) ^ 3 * 24 * (biksNumVars t + 1) + 2) + biksM t * s.obdd.size }
  | .axiomClause cl D, hvs => by
      simp only [OBDDConjStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hvs
      obtain ⟨⟨hcl, hD⟩, himp⟩ := hvs
      let ord := vertexOrder (biksN t) (biksK t) (biksK_ge_two ht)
      have Pcl := deriveOrClause ht a b cl hcl
      let off := st.steps.length
      let s₁ := Pcl.1.steps.map (shiftConjStep off)
      let wStep : OBDDConjStep (biksNumVars t) :=
        .conjImplies (off + Pcl.1.steps.length - 1) (off + Pcl.1.steps.length - 1) (liftOrOBDD a b D)
      have hspecD := liftOrOBDD_spec ht a b hD
      have hspecCl := liftOrOBDD_spec ht a b (wellOrdered_clauseOBDD ord cl)
      have hv₁ : obddConjStepsValid (piAB ht a b) (biksReorderSepCNF t)
          (st.steps.map OBDDConjStep.obdd) s₁ = true := by
        simpa [s₁, off] using obddConjStepsValid_shift (piAB ht a b) (biksReorderSepCNF t)
          Pcl.1.steps (st.steps.map OBDDConjStep.obdd) [] Pcl.1.valid
      have hmap₁ : s₁.map OBDDConjStep.obdd = Pcl.1.steps.map OBDDConjStep.obdd := by
        dsimp only [s₁]; rw [List.map_map]; congr 1; funext u; exact shiftConjStep_obdd _ u
      have hposCl : 0 < Pcl.1.steps.length := List.length_pos_of_ne_nil Pcl.1.nonempty
      have hlCl : let xs := st.steps.map OBDDConjStep.obdd ++ s₁.map OBDDConjStep.obdd
          xs[off + Pcl.1.steps.length - 1]? = some (liftOrOBDD a b (clauseOBDD ord cl)) := by
        dsimp only; rw [hmap₁, List.getElem?_append_right (by simp [off]; omega),
          show off + Pcl.1.steps.length - 1 - (st.steps.map OBDDConjStep.obdd).length =
            Pcl.1.steps.length - 1 by simp [off]; omega]
        exact conjSubproof_last_lookup Pcl.1
      have hwValid : wStep.isValid (piAB ht a b) (biksReorderSepCNF t)
          (st.steps.map OBDDConjStep.obdd ++ s₁.map OBDDConjStep.obdd) = true := by
        dsimp only [wStep, OBDDConjStep.isValid]; rw [hlCl]; simp only [hspecD.1, Bool.true_and]
        refine (obddImpliesPair_iff hspecCl.1 hspecCl.1 hspecD.1).2.mpr fun x hx _ => ?_
        rw [hspecCl.2.2 x, evalOBDD_clauseOBDD] at hx; rw [hspecD.2.2 x]
        exact (Bool.or_eq_true_iff.mp hx).elim (fun h0 => by simp [h0]) fun h1 =>
          Bool.or_eq_true_iff.mpr (Or.inr
            ((obddImplies_iff (wellOrdered_clauseOBDD ord cl) hD).2.mp himp _ (by rw [evalOBDD_clauseOBDD]; exact h1)))
      refine ⟨biksLiftAppend st s₁ wStep D hv₁ hwValid hD rfl, ?_⟩
      dsimp only [biksLiftAppend]; rw [foldl_size_append, foldl_size_append, foldl_size_map]
      simp_rw [shiftConjStep_obdd]
      simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add, wStep, OBDDConjStep.obdd, hspecD.2.1]
      have hPcl := Pcl.2; dsimp only [ConjSubproof.totalSize, OBDDConjStep.obdd] at hPcl ⊢; omega
  | .conjImplies i j D, hvs => by
      dsimp only [OBDDConjStep.isValid] at hvs
      rcases hi : origPrev[i]? with _ | D₁
      · rw [hi] at hvs; cases hvs
      · rcases hj : origPrev[j]? with _ | D₂
        · rw [hi, hj] at hvs; cases hvs
        · rw [hi, hj] at hvs; simp only [Bool.and_eq_true] at hvs; obtain ⟨hD, himp⟩ := hvs
          have hi_lt : i < origPrev.length :=
            Nat.lt_of_not_le fun hge => by rw [List.getElem?_eq_none hge] at hi; cases hi
          have hj_lt : j < origPrev.length :=
            Nat.lt_of_not_le fun hge => by rw [List.getElem?_eq_none hge] at hj; cases hj
          have hi_eq : origPrev[i]'hi_lt = D₁ := Option.some.inj ((List.getElem?_eq_getElem hi_lt).symm.trans hi)
          have hj_eq : origPrev[j]'hj_lt = D₂ := Option.some.inj ((List.getElem?_eq_getElem hj_lt).symm.trans hj)
          have hD₁ := st.origOrd D₁ (hi_eq ▸ List.getElem_mem hi_lt)
          have hD₂ := st.origOrd D₂ (hj_eq ▸ List.getElem_mem hj_lt)
          let xs := st.steps.map OBDDConjStep.obdd
          have hok₁ : xs[st.idxFn i]? = some (liftOrOBDD a b D₁) := hi_eq ▸ st.idxOk i hi_lt
          have hok₂ : xs[st.idxFn j]? = some (liftOrOBDD a b D₂) := hj_eq ▸ st.idxOk j hj_lt
          have hspecD := liftOrOBDD_spec ht a b hD
          have hspec1 := liftOrOBDD_spec ht a b hD₁
          have hspec2 := liftOrOBDD_spec ht a b hD₂
          let cStep : OBDDConjStep (biksNumVars t) := .conjImplies (st.idxFn i) (st.idxFn j) (liftOrOBDD a b D)
          have hcValid : cStep.isValid (piAB ht a b) (biksReorderSepCNF t)
              (xs ++ ([] : List (OBDDConjStep (biksNumVars t))).map OBDDConjStep.obdd) = true := by
            dsimp only [cStep, OBDDConjStep.isValid]; rw [List.map_nil, List.append_nil, hok₁, hok₂]
            simp only [hspecD.1, Bool.true_and]
            refine (obddImpliesPair_iff hspec1.1 hspec2.1 hspecD.1).2.mpr fun x hx1 hx2 => ?_
            rw [hspec1.2.2 x] at hx1; rw [hspec2.2.2 x] at hx2; rw [hspecD.2.2 x]
            exact (Bool.or_eq_true_iff.mp hx1).elim (fun h0 => by simp [h0]) fun h1 =>
              (Bool.or_eq_true_iff.mp hx2).elim (fun h0 => by simp [h0]) fun h2 =>
                Bool.or_eq_true_iff.mpr (Or.inr ((obddImpliesPair_iff hD₁ hD₂ hD).2.mp himp _ h1 h2))
          refine ⟨biksLiftAppend st [] cStep D rfl hcValid hD rfl, ?_⟩
          dsimp only [biksLiftAppend]; rw [List.append_nil, foldl_size_append]
          simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add, cStep, OBDDConjStep.obdd, hspecD.2.1]; omega

private def biksLiftState_cast {t : Nat} {ht : 1 ≤ t} {a : Fin (biksPrime t - 1)}
    {b : Fin (biksPrime t)} {p₁ p₂ : List (OBDD (biksV t))} (h : p₁ = p₂)
    (st : BiksLiftState ht a b p₁) : BiksLiftState ht a b p₂ := by subst h; exact st

@[simp] private theorem biksLiftState_cast_steps {t : Nat} {ht : 1 ≤ t}
    {a : Fin (biksPrime t - 1)} {b : Fin (biksPrime t)} {p₁ p₂ : List (OBDD (biksV t))}
    (h : p₁ = p₂) (st : BiksLiftState ht a b p₁) : (biksLiftState_cast h st).steps = st.steps := by
  subst h; rfl

private def biksLiftLoop {t : Nat} (ht : 1 ≤ t) (a : Fin (biksPrime t - 1)) (b : Fin (biksPrime t)) :
    (ss : List (OBDDConjStep (biksV t))) → (origPrev : List (OBDD (biksV t))) →
    (st : BiksLiftState ht a b origPrev) →
    obddConjStepsValid (vertexOrder (biksN t) (biksK t) (biksK_ge_two ht))
      (unaryCCSplitCNF (biksN t) (biksK t)).toCNF origPrev ss = true →
    { stFin : BiksLiftState ht a b (origPrev ++ ss.map OBDDConjStep.obdd) //
      stFin.steps.foldl (fun acc x => acc + x.obdd.size) 0 ≤
        st.steps.foldl (fun acc x => acc + x.obdd.size) 0 +
        ss.length * ((biksM t + 1) ^ 3 * 24 * (biksNumVars t + 1) + 2) +
        biksM t * (ss.foldl (fun acc x => acc + x.obdd.size) 0) }
  | [], _, st, _ => ⟨biksLiftState_cast (by simp) st, by simp⟩
  | s :: ss, origPrev, st, hv => by
      simp only [obddConjStepsValid, Bool.and_eq_true] at hv
      have hStep := biksLiftStep ht a b origPrev st s hv.1
      have hRec := biksLiftLoop ht a b ss (origPrev ++ [s.obdd]) hStep.1 hv.2
      refine ⟨biksLiftState_cast (by simp [List.append_assoc]) hRec.1, ?_⟩
      simp only [biksLiftState_cast_steps]
      have hrec := hRec.2; have hs := hStep.2
      have h1 := Nat.add_mul ss.length 1 ((biksM t + 1) ^ 3 * 24 * (biksNumVars t + 1) + 2)
      rw [Nat.one_mul] at h1
      have h2 := Nat.mul_add (biksM t) s.obdd.size (ss.foldl (fun acc x => acc + x.obdd.size) 0)
      rw [List.length_cons, List.foldl_cons, Nat.zero_add,
        foldl_size_add_init (fun x : OBDDConjStep (biksV t) => x.obdd.size) ss s.obdd.size, h1, h2]
      omega

private def biksLiftToNegSel {t : Nat} (ht : 1 ≤ t) (a : Fin (biksPrime t - 1))
    (b : Fin (biksPrime t)) :
    { P : ConjSubproof (piAB ht a b) (biksReorderSepCNF t)
      (clauseOBDD (piAB ht a b) [⟨selVar t a b, false⟩]) //
      P.totalSize ≤
        (unaryCCVertexOrderProof (n := biksN t) (k := biksK t) (biksK_ge_two ht)).totalSize *
          ((biksM t + 1) ^ 3 * 24 * (biksNumVars t + 1) + biksM t + 2) + 2 * (biksNumVars t + 1) } := by
  let Psm := unaryCCVertexOrderProof (n := biksN t) (k := biksK t) (biksK_ge_two ht)
  let π := piAB ht a b
  let st₀ : BiksLiftState ht a b [] :=
    { steps := [], idxFn := fun _ => 0, valid := rfl
      origOrd := (fun _ h => by simp at h), idxOk := (fun _ h => by simp at h) }
  have res := biksLiftLoop ht a b Psm.steps [] st₀ Psm.valid
  have hpos : 0 < Psm.steps.length := List.length_pos_of_ne_nil Psm.nonempty
  let lastOrig := Psm.steps.length - 1
  let ys := [] ++ Psm.steps.map OBDDConjStep.obdd
  have hlen_m : ys.length = Psm.steps.length := by dsimp [ys]; simp
  have hlt_ys : lastOrig < ys.length := by rw [hlen_m]; exact Nat.sub_lt hpos Nat.one_pos
  have hlast_eq : ys[lastOrig]'hlt_ys = OBDD.falseConst (biksV t) := by
    dsimp only [ys]; simp only [List.nil_append, List.getElem_map]
    rw [← List.getLast_eq_getElem Psm.nonempty]; exact Psm.last_false
  let xs := res.1.steps.map OBDDConjStep.obdd
  have hok_bot : xs[res.1.idxFn lastOrig]? = some (liftOrOBDD a b (OBDD.falseConst (biksV t))) := by
    have hok := res.1.idxOk lastOrig hlt_ys
    dsimp only [xs]; rwa [hlast_eq] at hok
  let tgt := clauseOBDD π [⟨selVar t a b, false⟩]
  let wFin : OBDDConjStep (biksNumVars t) := .conjImplies (res.1.idxFn lastOrig) (res.1.idxFn lastOrig) tgt
  have hspecBot := liftOrOBDD_spec ht a b (wellOrdered_falseConst _)
  have hwOk : wFin.isValid π (biksReorderSepCNF t) (res.1.steps.map OBDDConjStep.obdd) = true := by
    dsimp only [wFin, OBDDConjStep.isValid, tgt]; rw [hok_bot]; simp only [wellOrdered_clauseOBDD π _, Bool.true_and]
    refine (obddImpliesPair_iff hspecBot.1 hspecBot.1 (wellOrdered_clauseOBDD π _)).2.mpr fun x hx _ => ?_
    rw [hspecBot.2.2 x] at hx; rw [evalOBDD_clauseOBDD]
    simpa [evalOBDD_falseConst, Clause.eval, Lit.eval, Bool.or_false] using hx
  refine ⟨{
    steps := res.1.steps ++ [wFin]
    nonempty := by simp
    valid := by rw [obddConjStepsValid_append, res.1.valid]; simpa [List.nil_append, obddConjStepsValid] using hwOk
    last_eq := by simp [wFin, OBDDConjStep.obdd, tgt, π]
    ord_ok := wellOrdered_clauseOBDD π _ }, ?_⟩
  have hNil : [wFin].foldl (fun acc x => acc + x.obdd.size) 0 = tgt.size := by simp [wFin, OBDDConjStep.obdd]
  dsimp only [ConjSubproof.totalSize]; rw [foldl_size_append, hNil]
  have hlen_le := length_le_foldl_size (fun s : OBDDConjStep (biksV t) => s.obdd.size) Psm.steps fun s hs =>
    (WellOrderedOBDD.wellFormed (res.1.origOrd s.obdd (by simp [List.mem_map]; exact ⟨s, hs, rfl⟩))).2
  let pSz := Psm.steps.foldl (fun acc x => acc + x.obdd.size) 0
  have h1 : res.1.steps.foldl (fun acc x => acc + x.obdd.size) 0 ≤
      Psm.steps.length * ((biksM t + 1) ^ 3 * 24 * (biksNumVars t + 1) + 2) + biksM t * pSz := by
    simpa [st₀, pSz] using res.2
  calc res.1.steps.foldl (fun acc x => acc + x.obdd.size) 0 + tgt.size
      ≤ pSz * ((biksM t + 1) ^ 3 * 24 * (biksNumVars t + 1) + 2) + biksM t * pSz + 2 * (biksNumVars t + 1) :=
        Nat.add_le_add (Nat.le_trans h1 (Nat.add_le_add_right (Nat.mul_le_mul_right _ hlen_le) _))
          (by dsimp only [tgt]; rw [clauseOBDD_size, Nat.mul_comm])
    _ = (unaryCCVertexOrderProof (n := biksN t) (k := biksK t) (biksK_ge_two ht)).totalSize *
          ((biksM t + 1) ^ 3 * 24 * (biksNumVars t + 1) + biksM t + 2) + 2 * (biksNumVars t + 1) := by
        dsimp only [pSz, OBDDConjProof.totalSize, Psm]; ring

private theorem biksPair_negSel_reorder {t : Nat} (ht : 1 ≤ t) (a : Fin (biksPrime t - 1))
    (b : Fin (biksPrime t)) (prev : List (OrderedOBDD (biksNumVars t))) :
    ∃ ext : List (OBDDReorderStep (biksNumVars t)),
      ext ≠ [] ∧ obddReorderStepsValid (biksReorderSepCNF t) prev ext = true ∧
      (prev ++ ext.map OBDDReorderStep.line).getLast? =
        some ⟨Equiv.refl (Fin (biksNumVars t)),
          clauseOBDD (Equiv.refl (Fin (biksNumVars t))) [⟨selVar t a b, false⟩]⟩ ∧
      ext.foldl (fun acc s => acc + s.obdd.size) 0 ≤
        (unaryCCVertexOrderProof (n := biksN t) (k := biksK t) (biksK_ge_two ht)).totalSize *
          ((biksM t + 1) ^ 3 * 24 * (biksNumVars t + 1) + biksM t + 2) +
          (2 * biksNumVars t ^ 2 + 2) * (2 * (biksNumVars t + 1)) := by
  let N := biksNumVars t
  let Pab := biksLiftToNegSel ht a b
  let ext₁ := Pab.1.steps.map (shiftConjToReorderStep (piAB ht a b) prev.length)
  have hv₁ : obddReorderStepsValid (biksReorderSepCNF t) prev ext₁ = true := by
    simpa [ext₁] using obddReorderStepsValid_shiftConj (piAB ht a b) (biksReorderSepCNF t)
      Pab.1.steps prev [] Pab.1.valid
  have hpos := List.length_pos_of_ne_nil Pab.1.nonempty
  have hmap_l : ext₁.map OBDDReorderStep.line =
      Pab.1.steps.map fun s => (⟨piAB ht a b, s.obdd⟩ : OrderedOBDD N) := by
    dsimp only [ext₁]; rw [List.map_map]; congr 1; funext s; simp [shiftConjToReorderStep_line]
  have hget₁ : let xs := prev ++ ext₁.map OBDDReorderStep.line
      xs[prev.length + Pab.1.steps.length - 1]? =
        some ⟨piAB ht a b, clauseOBDD (piAB ht a b) [⟨selVar t a b, false⟩]⟩ := by
    dsimp only; rw [List.getElem?_append_right (by omega),
      show prev.length + Pab.1.steps.length - 1 - prev.length = Pab.1.steps.length - 1 by omega,
      hmap_l, List.getElem?_map, List.getElem?_eq_getElem (by omega)]
    simp [← List.getLast_eq_getElem Pab.1.nonempty, Pab.1.last_eq]
  let F : Equiv.Perm (Fin N) → OBDD N := fun ord => clauseOBDD ord [⟨selVar t a b, false⟩]
  obtain ⟨ext₂, _, hv₂, hlast₂, _, hsz₂⟩ := reorderFamily_along_adjSwapChain (biksReorderSepCNF t)
    F (2 * (N + 1)) (fun ord => wellOrdered_clauseOBDD ord _)
    (fun ord => by dsimp [F]; rw [clauseOBDD_size, Nat.mul_comm])
    (fun ord₁ ord₂ x => by dsimp [F]; rw [evalOBDD_clauseOBDD, evalOBDD_clauseOBDD])
    (piAB ht a b) (Equiv.refl (Fin N)) (prev ++ ext₁.map OBDDReorderStep.line)
    (prev.length + Pab.1.steps.length - 1) (F (piAB ht a b)) hget₁ (wellOrdered_clauseOBDD _ _) (fun _ => rfl)
  refine ⟨ext₁ ++ ext₂, by simp [ext₁, Pab.1.nonempty],
    by rw [obddReorderStepsValid_append, hv₁, hv₂]; rfl,
    by simpa [List.map_append, List.append_assoc] using hlast₂, ?_⟩
  have hsz₁ : (Pab.1.steps.map (shiftConjToReorderStep (piAB ht a b) prev.length)).foldl
      (fun acc s => acc + s.obdd.size) 0 = Pab.1.totalSize := by
    dsimp only [ConjSubproof.totalSize]; rw [foldl_size_map]
    congr 1; funext acc s; simp [OBDDReorderStep.obdd, shiftConjToReorderStep_line]
  have hPab := Pab.2; dsimp only [ext₁]; rw [foldl_size_append, hsz₁]
  have hring : (2 * N ^ 2 + 2) * (2 * (N + 1)) = 2 * (N + 1) + (2 * N ^ 2 + 1) * (2 * (N + 1)) := by ring
  dsimp only [N] at hsz₂ hring; omega

private theorem biksReorderPeel {t : Nat} (ht : 1 ≤ t) :
    ∀ (todo : List (Fin (biksPrime t - 1) × Fin (biksPrime t)))
      (prev : List (OBDDReorderStep (biksNumVars t))),
      prev ≠ [] → obddReorderStepsValid (biksReorderSepCNF t) [] prev = true →
      (prev.map OBDDReorderStep.line).getLast? =
        some ⟨Equiv.refl (Fin (biksNumVars t)),
          clauseOBDD (Equiv.refl (Fin (biksNumVars t))) (todo.map fun q => ⟨selVar t q.1 q.2, true⟩)⟩ →
      ∃ fin : List (OBDDReorderStep (biksNumVars t)),
        fin ≠ [] ∧ obddReorderStepsValid (biksReorderSepCNF t) [] fin = true ∧
        (fin.map OBDDReorderStep.line).getLast? =
          some ⟨Equiv.refl (Fin (biksNumVars t)), OBDD.falseConst (biksNumVars t)⟩ ∧
        fin.foldl (fun acc s => acc + s.obdd.size) 0 ≤
          prev.foldl (fun acc s => acc + s.obdd.size) 0 +
            todo.length * (
              (unaryCCVertexOrderProof (n := biksN t) (k := biksK t) (biksK_ge_two ht)).totalSize *
                ((biksM t + 1) ^ 3 * 24 * (biksNumVars t + 1) + biksM t + 2) +
              (2 * biksNumVars t ^ 2 + 3) * (2 * (biksNumVars t + 1))) + 1 := by
  intro todo
  induction todo with
  | nil =>
      intro prev hne hv hlast
      simp only [List.map_nil] at hlast
      let ord0 := Equiv.refl (Fin (biksNumVars t))
      let bot := OBDD.falseConst (biksNumVars t)
      let sBot : OBDDReorderStep (biksNumVars t) := .conjImplies ord0 (prev.length - 1) (prev.length - 1) bot
      have hpos : 0 < prev.length := List.length_pos_of_ne_nil hne
      have hget : let xs := prev.map OBDDReorderStep.line
          xs[prev.length - 1]? = some ⟨ord0, clauseOBDD ord0 []⟩ := by
        dsimp only; rw [← hlast, List.getLast?_eq_some_getLast (fun h => hne (List.map_eq_nil_iff.mp h)),
          List.getElem?_eq_getElem (by simp; omega), List.getLast_eq_getElem]; simp [List.length_map]
      have hsOk : sBot.isValid (biksReorderSepCNF t) (prev.map OBDDReorderStep.line) = true := by
        dsimp only [sBot, OBDDReorderStep.isValid]; rw [hget]
        simp only [(permEqBool_iff ord0 ord0).mpr rfl, wellOrdered_falseConst _, Bool.true_and]
        exact (obddImpliesPair_iff (wellOrdered_clauseOBDD ord0 []) (wellOrdered_clauseOBDD ord0 [])
          (wellOrdered_falseConst _)).2.mpr fun x hx _ => by rw [evalOBDD_clauseOBDD] at hx; cases hx
      refine ⟨prev ++ [sBot], by simp,
        by simp [obddReorderStepsValid_append, hv, obddReorderStepsValid, hsOk],
        by simp [sBot, OBDDReorderStep.line, bot, ord0], ?_⟩
      rw [foldl_size_append]
      simp [sBot, OBDDReorderStep.obdd, OBDDReorderStep.line, bot, OBDD.size, OBDD.falseConst]
  | cons p rest ih =>
      intro prev hne hv hlast; rcases p with ⟨a, b⟩
      let ord0 := Equiv.refl (Fin (biksNumVars t))
      obtain ⟨ext, hne_e, hv_e, hlast_e, hsz_e⟩ := biksPair_negSel_reorder ht a b (prev.map OBDDReorderStep.line)
      let Dnext := clauseOBDD ord0 (rest.map fun q => ⟨selVar t q.1 q.2, true⟩)
      let sNext : OBDDReorderStep (biksNumVars t) :=
        .conjImplies ord0 (prev.length - 1) (prev.length + ext.length - 1) Dnext
      let prev' := prev ++ ext ++ [sNext]
      have hpos : 0 < prev.length := List.length_pos_of_ne_nil hne
      have hpos_e : 0 < ext.length := List.length_pos_of_ne_nil hne_e
      have hmap_ne : (prev.map OBDDReorderStep.line) ≠ [] := fun h => hne (List.map_eq_nil_iff.mp h)
      have hget1 : let xs := (prev ++ ext).map OBDDReorderStep.line
          xs[prev.length - 1]? =
            some ⟨ord0, clauseOBDD ord0 (((a, b) :: rest).map fun q => ⟨selVar t q.1 q.2, true⟩)⟩ := by
        dsimp only; rw [List.map_append, List.getElem?_append_left (by simp; omega), ← hlast,
          List.getLast?_eq_some_getLast hmap_ne, List.getElem?_eq_getElem (by simp; omega), List.getLast_eq_getElem]
        simp
      have hget2 : let xs := (prev ++ ext).map OBDDReorderStep.line
          xs[prev.length + ext.length - 1]? = some ⟨ord0, clauseOBDD ord0 [⟨selVar t a b, false⟩]⟩ := by
        dsimp only; rw [List.map_append, ← hlast_e,
          List.getLast?_eq_some_getLast (by simp [hmap_ne]),
          List.getElem?_eq_getElem (by simp; omega), List.getLast_eq_getElem]; simp
      have hsOk : sNext.isValid (biksReorderSepCNF t) ((prev ++ ext).map OBDDReorderStep.line) = true := by
        dsimp only [sNext, OBDDReorderStep.isValid, Dnext]; rw [hget1, hget2]
        simp only [(permEqBool_iff ord0 ord0).mpr rfl, wellOrdered_clauseOBDD ord0 _, Bool.true_and]
        refine (obddImpliesPair_iff (wellOrdered_clauseOBDD ord0 _) (wellOrdered_clauseOBDD ord0 _)
          (wellOrdered_clauseOBDD ord0 _)).2.mpr fun x h1 h2 => ?_
        rw [evalOBDD_clauseOBDD] at h1 h2 ⊢
        simp only [Clause.eval, List.map_cons, List.any_cons, List.any_nil, Bool.or_false,
          Lit.eval, beq_false, beq_true, Bool.or_eq_true] at h1 h2 ⊢
        exact h1.elim (fun hhead => by rw [hhead] at h2; cases h2) id
      have hv' : obddReorderStepsValid (biksReorderSepCNF t) [] prev' = true := by
        dsimp only [prev']
        rw [obddReorderStepsValid_append, obddReorderStepsValid_append, hv, List.nil_append, hv_e]
        simpa [obddReorderStepsValid, Bool.and_true, List.map_append] using hsOk
      have hlast' : (prev'.map OBDDReorderStep.line).getLast? = some ⟨ord0, Dnext⟩ := by
        dsimp only [prev']; simp [List.map_append, sNext, OBDDReorderStep.line]
      obtain ⟨fin, hne_f, hv_f, hlast_f, hsz_f⟩ := ih prev' (by simp [prev']) hv' hlast'
      refine ⟨fin, hne_f, hv_f, hlast_f, ?_⟩
      have hprev'_sz : prev'.foldl (fun acc s => acc + s.obdd.size) 0 =
          prev.foldl (fun acc s => acc + s.obdd.size) 0 +
          ext.foldl (fun acc s => acc + s.obdd.size) 0 + 2 * (biksNumVars t + 1) := by
        dsimp only [prev']; rw [foldl_size_append, foldl_size_append]
        simp [sNext, OBDDReorderStep.obdd, OBDDReorderStep.line, Dnext, clauseOBDD_size, Nat.mul_comm]
      have hmul : (2 * biksNumVars t ^ 2 + 3) * (2 * (biksNumVars t + 1)) =
          (2 * biksNumVars t ^ 2 + 2) * (2 * (biksNumVars t + 1)) + 2 * (biksNumVars t + 1) := by ring
      rw [hprev'_sz] at hsz_f; rw [List.length_cons, Nat.add_mul, Nat.one_mul]; omega

private theorem biksReorder_size_arith {t V PsmSz n k m p N plen finSz : Nat}
    (ht : 1 ≤ t) (hV : 1 ≤ V) (hnV : n + 1 ≤ V + 1) (hkV : k + 1 ≤ V + 1)
    (hnT : n ≤ 256 * (t + 1) ^ 8) (hkT : k = t ^ 2 + 1)
    (hVeq : V = n + (n + 1) * (k + 1) + n * (k - 1) + n * n) (hm : m = 4 * V)
    (hp : p ≤ 4 * (4 * V * V) + 18) (hN : N = p * p) (hplen : plen ≤ N)
    (hPsm : PsmSz ≤ 250 * (n + 1) ^ 2 * (k + 1) ^ 2 * (V + 1) ^ 2 + 1)
    (hfin : finSz ≤ 2 * (N + 1) + plen * (PsmSz * ((m + 1) ^ 3 * 24 * (N + 1) + m + 2) +
      (2 * N ^ 2 + 3) * (2 * (N + 1))) + 1) :
    finSz ≤ 10 ^ 12 * (V + 1) ^ 17 ∧ finSz ≤ 10 ^ 97 * (t + 1) ^ 272 := by
  let V1 := V + 1
  have hm_le : m + 1 ≤ 4 * V1 := by dsimp [V1]; omega
  have hp_le : p + 1 ≤ 21 * V1 ^ 2 := by
    have hV2 : 4 ≤ V1 ^ 2 := Nat.pow_le_pow_left (show 2 ≤ V1 by dsimp [V1]; omega) 2
    have hvv : V * V ≤ V1 ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul (Nat.le_succ V) (Nat.le_succ V)
    have hp' : p ≤ 16 * (V * V) + 18 :=
      calc p ≤ 4 * (4 * V * V) + 18 := hp
        _ = 16 * (V * V) + 18 := by ring
    dsimp [V1] at hvv hV2 ⊢; omega
  have hN_le : N + 1 ≤ 441 * V1 ^ 4 :=
    calc N + 1 = p * p + 1 := by rw [hN]
      _ ≤ p * p + 2 * p + 1 := by omega
      _ = (p + 1) ^ 2 := by ring
      _ ≤ (21 * V1 ^ 2) ^ 2 := Nat.pow_le_pow_left hp_le 2
      _ = 441 * V1 ^ 4 := by ring
  have hPsm' : PsmSz ≤ 251 * V1 ^ 6 :=
    calc PsmSz ≤ 250 * (n + 1) ^ 2 * (k + 1) ^ 2 * V1 ^ 2 + 1 := hPsm
      _ ≤ 250 * V1 ^ 2 * V1 ^ 2 * V1 ^ 2 + V1 ^ 6 :=
          Nat.add_le_add (by gcongr) (Nat.one_le_pow _ _ (by dsimp [V1]; omega))
      _ = 251 * V1 ^ 6 := by ring
  have hcap_le : (m + 1) ^ 3 * 24 * (N + 1) + m + 2 ≤ 10 ^ 6 * V1 ^ 7 := by
    have h1 : (m + 1) ^ 3 * 24 * (N + 1) ≤ (4 * V1) ^ 3 * 24 * (441 * V1 ^ 4) := by gcongr
    have hV7 : V1 ≤ V1 ^ 7 := by simpa using Nat.pow_le_pow_right (show 1 ≤ V1 by dsimp [V1]; omega) (by omega : 1 ≤ 7)
    have heq : (4 * V1) ^ 3 * 24 * (441 * V1 ^ 4) = 677376 * V1 ^ 7 := by ring
    have h2 : m + 2 ≤ 5 * V1 ^ 7 := Nat.le_trans (by dsimp [V1]; omega) (Nat.mul_le_mul_left 5 hV7)
    omega
  have hreord : (2 * N ^ 2 + 3) * (2 * (N + 1)) ≤ 52 * 10 ^ 7 * V1 ^ 13 := by
    have h2n : 2 * N ^ 2 ≤ 3 * N ^ 2 := Nat.mul_le_mul_right _ (by omega)
    have h1 : 2 * N ^ 2 + 3 ≤ 3 * (N + 1) ^ 2 :=
      calc 2 * N ^ 2 + 3 ≤ 3 * N ^ 2 + 6 * N + 3 := by omega
        _ = 3 * (N + 1) ^ 2 := by ring
    calc _ ≤ 3 * (N + 1) ^ 2 * (2 * (N + 1)) := Nat.mul_le_mul_right _ h1
      _ = 6 * (N + 1) ^ 3 := by ring
      _ ≤ 6 * (441 * V1 ^ 4) ^ 3 := by gcongr
      _ = 514596726 * V1 ^ 12 := by ring
      _ ≤ 52 * 10 ^ 7 * V1 ^ 13 :=
          Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by dsimp [V1]; omega) (by omega))
  have hB1 : finSz ≤ 10 ^ 12 * V1 ^ 17 := by
    have hterm1 : PsmSz * ((m + 1) ^ 3 * 24 * (N + 1) + m + 2) ≤ 251 * 10 ^ 6 * V1 ^ 13 :=
      calc _ ≤ (251 * V1 ^ 6) * (10 ^ 6 * V1 ^ 7) := Nat.mul_le_mul hPsm' hcap_le
        _ = 251 * 10 ^ 6 * V1 ^ 13 := by ring
    have hpair1 : PsmSz * ((m + 1) ^ 3 * 24 * (N + 1) + m + 2) +
        (2 * N ^ 2 + 3) * (2 * (N + 1)) ≤ 10 ^ 9 * V1 ^ 13 :=
      calc _ ≤ 251 * 10 ^ 6 * V1 ^ 13 + 52 * 10 ^ 7 * V1 ^ 13 := Nat.add_le_add hterm1 hreord
        _ = 771 * 10 ^ 6 * V1 ^ 13 := by ring
        _ ≤ 10 ^ 9 * V1 ^ 13 := Nat.mul_le_mul_right _ (by omega)
    have hall : plen * (PsmSz * ((m + 1) ^ 3 * 24 * (N + 1) + m + 2) +
        (2 * N ^ 2 + 3) * (2 * (N + 1))) ≤ 441 * 10 ^ 9 * V1 ^ 17 :=
      calc _ ≤ (441 * V1 ^ 4) * (10 ^ 9 * V1 ^ 13) := Nat.mul_le_mul (by omega) hpair1
        _ = 441 * 10 ^ 9 * V1 ^ 17 := by ring
    have hs1 : 2 * (N + 1) + 1 ≤ 10 ^ 4 * V1 ^ 17 :=
      calc 2 * (N + 1) + 1 ≤ 2 * (441 * V1 ^ 4) + V1 ^ 4 :=
            Nat.add_le_add (Nat.mul_le_mul_left 2 hN_le) (Nat.one_le_pow _ _ (by dsimp [V1]; omega))
        _ = 883 * V1 ^ 4 := by ring
        _ ≤ 10 ^ 4 * V1 ^ 17 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by dsimp [V1]; omega) (by omega))
    calc finSz ≤ (2 * (N + 1) + 1) + plen * (PsmSz * ((m + 1) ^ 3 * 24 * (N + 1) + m + 2) +
            (2 * N ^ 2 + 3) * (2 * (N + 1))) := by omega
      _ ≤ 10 ^ 4 * V1 ^ 17 + 441 * 10 ^ 9 * V1 ^ 17 := Nat.add_le_add hs1 hall
      _ = (10 ^ 4 + 441 * 10 ^ 9) * V1 ^ 17 := by ring
      _ ≤ 10 ^ 12 * V1 ^ 17 := Nat.mul_le_mul_right _ (by omega)
  refine ⟨hB1, ?_⟩
  have hV_t : V1 ≤ 10 ^ 5 * (t + 1) ^ 16 := by
    let T := t + 1; have hT : 1 ≤ T := Nat.succ_pos t; change n ≤ 256 * T ^ 8 at hnT
    have hT2 : 4 ≤ T ^ 2 := Nat.pow_le_pow_left (show 2 ≤ T by dsimp [T]; omega) 2
    have hk_le : k + 1 ≤ 2 * T ^ 2 := by
      have : t ^ 2 ≤ T ^ 2 := Nat.pow_le_pow_left (show t ≤ T by dsimp [T]; omega) 2; omega
    have hT8 : T ^ 8 ≤ T ^ 16 := Nat.pow_le_pow_right hT (by omega)
    have hT10 : T ^ 10 ≤ T ^ 16 := Nat.pow_le_pow_right hT (by omega)
    have h0 : n ≤ 256 * T ^ 16 := Nat.le_trans hnT (Nat.mul_le_mul_left _ hT8)
    have h1 : n + 1 ≤ 257 * T ^ 8 := by have : 1 ≤ T ^ 8 := Nat.one_le_pow _ _ hT; omega
    have h2 : (n + 1) * (k + 1) ≤ 514 * T ^ 16 := Nat.le_trans (Nat.mul_le_mul h1 hk_le)
      (by rw [show (257 * T ^ 8) * (2 * T ^ 2) = 514 * T ^ 10 by ring]; exact Nat.mul_le_mul_left _ hT10)
    have h3 : n * (k - 1) ≤ 512 * T ^ 16 := Nat.le_trans (Nat.mul_le_mul hnT (show k - 1 ≤ 2 * T ^ 2 by omega))
      (by rw [show (256 * T ^ 8) * (2 * T ^ 2) = 512 * T ^ 10 by ring]; exact Nat.mul_le_mul_left _ hT10)
    have h4 : n * n ≤ 65536 * T ^ 16 := Nat.le_trans (Nat.mul_le_mul hnT hnT)
      (le_of_eq (by ring : (256 * T ^ 8) * (256 * T ^ 8) = 65536 * T ^ 16))
    calc V1 = n + (n + 1) * (k + 1) + n * (k - 1) + n * n + 1 := by dsimp [V1]; omega
      _ ≤ 256 * T ^ 16 + 514 * T ^ 16 + 512 * T ^ 16 + 65536 * T ^ 16 + T ^ 16 := by
          have : 1 ≤ T ^ 16 := Nat.one_le_pow _ _ hT; omega
      _ = 66819 * T ^ 16 := by ring
      _ ≤ 10 ^ 5 * T ^ 16 := Nat.mul_le_mul_right _ (by omega)
  have hpow10 : 10 ^ 12 * (10 ^ 5) ^ 17 = 10 ^ 97 := by rw [← Nat.pow_mul, ← Nat.pow_add]
  have hpowt_gen : ∀ k : Nat, 16 * 17 = k → ((t + 1) ^ 16) ^ 17 = (t + 1) ^ k := by intro k hk; rw [← hk, Nat.pow_mul]
  have hpowt := hpowt_gen 272 rfl
  calc finSz ≤ 10 ^ 12 * V1 ^ 17 := hB1
    _ ≤ 10 ^ 12 * (10 ^ 5 * (t + 1) ^ 16) ^ 17 := by gcongr
    _ = (10 ^ 12 * (10 ^ 5) ^ 17) * ((t + 1) ^ 16) ^ 17 := by rw [Nat.mul_pow, Nat.mul_assoc]
    _ = 10 ^ 97 * (t + 1) ^ 272 := by rw [hpow10, hpowt]

/-- **Polynomial-Size `OBDD(∧, ∃, reorder)` Refutation of `biksReorderSepCNF`:**
For every `t ≥ 1`, `biksReorderSepCNF t` admits an explicit `OBDDReorderProof` of polynomial total
OBDD size `≤ 10 ^ 12 * (biksV t + 1) ^ 17` (`≤ 10 ^ 97 * (t + 1) ^ 272`). -/
theorem obddReorder_biksReorderSep_poly_refutation {t : Nat} (ht : 1 ≤ t) :
    ∃ P : OBDDReorderProof (biksReorderSepCNF t),
      P.totalSize ≤ 10 ^ 12 * (biksV t + 1) ^ 17 ∧
      P.totalSize ≤ 10 ^ 97 * (t + 1) ^ 272 := by
  let N := biksNumVars t
  let ord0 := Equiv.refl (Fin N)
  let allPairs : List (Fin (biksPrime t - 1) × Fin (biksPrime t)) :=
    (List.finRange (biksPrime t - 1)).flatMap fun a =>
      (List.finRange (biksPrime t)).map fun b => (a, b)
  have hsel_eq : (allPairs.map fun q => (⟨selVar t q.1 q.2, true⟩ : Lit N)) = selAnyClause t := by
    dsimp only [allPairs, selAnyClause]; rw [List.map_flatMap]; simp only [List.map_map]; rfl
  let sInit : OBDDReorderStep N := .axiomClause ord0 (selAnyClause t) (clauseOBDD ord0 (selAnyClause t))
  have hv0 : obddReorderStepsValid (biksReorderSepCNF t) [] [sInit] = true := by
    simp only [obddReorderStepsValid, sInit, OBDDReorderStep.isValid, biksReorderSepCNF,
      List.mem_cons_self, decide_true, wellOrdered_clauseOBDD, Bool.true_and, Bool.and_true]
    exact (obddImplies_iff (wellOrdered_clauseOBDD ord0 (selAnyClause t))
      (wellOrdered_clauseOBDD ord0 (selAnyClause t))).2.mpr fun _ h => h
  have hlast0 : ([sInit].map OBDDReorderStep.line).getLast? =
      some ⟨ord0, clauseOBDD ord0 (allPairs.map fun q => ⟨selVar t q.1 q.2, true⟩)⟩ := by
    rw [hsel_eq]; rfl
  obtain ⟨fin, hne, hv, hlast, hsz⟩ := biksReorderPeel ht allPairs [sInit] (by simp) hv0 hlast0
  have hfalse : (fin.getLast hne).obdd = OBDD.falseConst N := by
    rw [List.getLast?_eq_some_getLast (fun h => hne (List.map_eq_nil_iff.mp h)), List.getLast_map] at hlast
    exact congrArg OrderedOBDD.obdd (Option.some.inj hlast)
  refine ⟨{ steps := fin, valid := hv, nonempty := hne, last_false := hfalse }, ?_⟩
  have hpair_len : allPairs.length ≤ biksNumVars t := by
    have hlen : allPairs.length = (biksPrime t - 1) * biksPrime t := by
      dsimp only [allPairs]; rw [List.length_flatMap]
      have hrep : ((List.finRange (biksPrime t - 1)).map fun a =>
          ((List.finRange (biksPrime t)).map fun b => (a, b)).length) =
          List.replicate (biksPrime t - 1) (biksPrime t) := List.ext_getElem (by simp) (by simp)
      rw [hrep, List.sum_replicate, smul_eq_mul]
    dsimp [biksNumVars]; exact Nat.le_trans (le_of_eq hlen) (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  have hsInit : [sInit].foldl (fun acc s => acc + s.obdd.size) 0 = 2 * (biksNumVars t + 1) := by
    simp [sInit, OBDDReorderStep.obdd, OBDDReorderStep.line, clauseOBDD_size, Nat.mul_comm, N]
  rw [hsInit] at hsz
  have hPsm := unaryCCVertexOrderProof_size (n := biksN t) (k := biksK t) (biksK_ge_two ht)
  exact biksReorder_size_arith (V := biksV t) (n := biksN t) (k := biksK t)
    (m := biksM t) (p := biksPrime t) (N := biksNumVars t) ht (biksV_pos ht)
    (by dsimp [biksV, unaryCCTotalVars, unaryCC_nA]; omega)
    (by have := Nat.le_mul_of_pos_left (biksK t + 1) (show 0 < biksN t + 1 from Nat.succ_pos _)
        dsimp [biksV, unaryCCTotalVars, unaryCC_nA]; omega)
    (by dsimp [biksN]; gcongr; exact Nat.le_succ t) rfl rfl rfl
    (by have := biksPrime_upper t; have : biksL t = 4 * biksV t * biksV t := by dsimp [biksL, biksM]; ring
        omega) rfl hpair_len hPsm hsz

/-- **Theorem 3B — Unconditional Exponential Separation `OBDD(∧, ∃) ⊊_p OBDD(∧, ∃, reorder)`
(Buss–Itsykson–Knop–Sokolov 2018):**
For every `t ≥ 8`, **every** fixed-order `OBDD(∧, ∃)` refutation `P : OBDDProjProof τ (biksReorderSepCNF t)`
(for **any** variable permutation `τ`) requires exponential total OBDD size `≥ 2 ^ (t / 4 - 1)`,
whereas `OBDD(∧, ∃, reorder)` refutes `biksReorderSepCNF t` in polynomial total OBDD size
`≤ 10 ^ 12 * (biksV t + 1) ^ 17` (`≤ 10 ^ 97 * (t + 1) ^ 272`). -/
theorem obddReorder_exponentially_separates_from_fixedOrder {t : Nat} (ht8 : 8 ≤ t) :
    (∀ (τ : Equiv.Perm (Fin (biksNumVars t))) (P : OBDDProjProof τ (biksReorderSepCNF t)),
      2 ^ (t / 4 - 1) ≤ P.totalSize) ∧
    (∃ P : OBDDReorderProof (biksReorderSepCNF t),
      P.totalSize ≤ 10 ^ 12 * (biksV t + 1) ^ 17 ∧
      P.totalSize ≤ 10 ^ 97 * (t + 1) ^ 272) :=
  ⟨fun τ P => obddProj_biksReorderSep_exp_lower_bound ht8 τ P,
   obddReorder_biksReorderSep_poly_refutation (by omega)⟩

/-! ## Section 4: OBDD Proof-Complexity Grand Synthesis -/

/-- **OBDD Proof-Complexity Grand Synthesis:**
Unifies the three canonical OBDD proof systems (`OBDD(∧)`, `OBDD(∧, ∃)`, `OBDD(∧, ∃, reorder)`)
and their separations:
1. Unconditional soundness via `CNFProofSystem.unSatWord_sound`;
2. Polynomial simulation `DAGRes ≤_p OBDD(∧, ∃)` (`obddProj_p_simulates_dagRes`) and exponential
   separation `DAGRes <_p OBDD(∧)` / `DAGRes <_p OBDD(∧, ∃)` on `gridTseitinCNF`
   (`obddProj_exponentially_separates_from_dagRes`);
3. Krajíček feasible interpolation & monotone feasible interpolation for `OBDD(∧, ∃)`
   (`obddProj_admits_feasible_interpolation`) and its `2 ^ Ω(n ^ (1 / 8))` exponential
   lower bound on `Clique–Coloring` (`obddProj_clique_coloring_exp_lower_bound`);
4. Bryant's cyclic-matching reordering gap (`shiftMatch_exp_lower_bound_vs_linear_reorder`) and
   the Buss–Itsykson–Knop–Sokolov unconditional exponential proof-system separation
   `OBDD(∧, ∃) ⊊_p OBDD(∧, ∃, reorder)` (`obddReorder_exponentially_separates_from_fixedOrder`). -/
theorem obdd_proof_complexity_grand_synthesis :
    (∀ {n : Nat} {cnf : CNF n} (P : OBDDConjProof (Equiv.refl (Fin n)) cnf),
      CNFProofSystem.unSatWord_sound obddConjCNFSystem P =
        CNFProofSystem.unSatWord_sound obddConjCNFSystem P ∧
      unSatWord (encodeFormula cnf.toFormula) = true) ∧
    (∀ {n : Nat} {cnf : CNF n} (P : OBDDReorderProof cnf),
      unSatWord (encodeFormula cnf.toFormula) = true) ∧
    (∀ {n : Nat} (π : Equiv.Perm (Fin n)) {cnf : CNF n} (P_res : DAGResProof cnf),
      ∃ P : OBDDProjProof π cnf,
        P.totalSize ≤ 8 * P_res.size * (n + 1) ^ 2 + 1 ∧ P.lineCount = 2 * P_res.size + 1) ∧
    (∀ (m : Nat) (hm : 2 ≤ m) (π : Equiv.Perm (Fin (grid4Graph m hm).numE)),
      (∃ Pc : OBDDConjProof π (gridTseitinCNF m hm), Pc.totalSize ≤ 340000 * m ^ 8 + 1) ∧
      (∀ Pr : DAGResProof (gridTseitinCNF m hm), 2 ^ (m ^ 2 / 4096) ≤ Pr.size)) ∧
    AdmitsFeasibleInterpolation obddProjCNFSystem 10 4 ∧
    (∀ {t n : Nat} (ht : 2 ≤ t) (hn : 256 * t ^ 8 ≤ n)
        {π : Equiv.Perm (Fin (ccTotalVars n (t ^ 2 + 1)))}
        (_ : XBeforeY ((t ^ 2 + 1) * n) (n * ((t ^ 2 + 1) - 1)) (n * n) π)
        (P : OBDDProjProof π (cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF),
      2 ^ t ≤ 10 * (P.totalSize + 1) ^ 4) ∧
    (∀ {t : Nat} (ht8 : 8 ≤ t),
      (∀ (τ : Equiv.Perm (Fin (biksNumVars t))) (P : OBDDProjProof τ (biksReorderSepCNF t)),
        2 ^ (t / 4 - 1) ≤ P.totalSize) ∧
      (∃ P : OBDDReorderProof (biksReorderSepCNF t),
        P.totalSize ≤ 10 ^ 12 * (biksV t + 1) ^ 17 ∧
        P.totalSize ≤ 10 ^ 97 * (t + 1) ^ 272)) := by
  refine ⟨fun {_ _} P => ⟨rfl, CNFProofSystem.unSatWord_sound obddConjCNFSystem P⟩,
    fun {_ _} P => CNFProofSystem.unSatWord_sound obddReorderCNFSystem P,
    fun {_} π {_} P_res => obddProj_p_simulates_dagRes π P_res,
    fun m hm π => ⟨(obddProj_exponentially_separates_from_dagRes m hm π).1,
      (obddProj_exponentially_separates_from_dagRes m hm π).2.2⟩,
    obddProj_admits_feasible_interpolation.1,
    fun {_ _} ht hn {_} hXY P => (obddProj_clique_coloring_exp_lower_bound ht hn hXY P).1,
    fun {_} ht8 => obddReorder_exponentially_separates_from_fixedOrder ht8⟩

end PNP.OBDDReorderingSeparations

