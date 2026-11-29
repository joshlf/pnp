import PNP.OBDDFeasibleInterpolation
import Mathlib.NumberTheory.Bertrand

/-!
# Cyclic-Matching Lower Bounds & Polynomial Fixed-Order Refutation of Unary `Clique–Coloring`

Formalizes the structural separation core preceding the full Buss–Itsykson–Knop–Sokolov
variable-reordering proof-complexity theorem:

1. **Section 3A — All-Orders Cyclic-Matching Exponential Lower Bound vs Linear Reordering:**
   - Explicit cyclic-matching family `shiftMatchFunc m s` and unsatisfiable `doubleMatchCNF m`:
     for **every** fixed variable order `π` on `Fin (2 * m)`, some shift `s` crosses the midpoint
     with `≥ m / 2` independent pairs (forcing `≥ 2 ^ (m / 2)` `π`-OBDD nodes by Bryant's theorem),
     whereas reordering to `pairedMatchOrder m s` computes it in `(2 * m + 1) * 4` nodes via
     `≤ 8 * m ^ 2` polynomial-time verifiable adjacent swaps.

2. **Section 3B.1 — Unary `Clique–Coloring` Split CNF `unaryCCSplitCNF`:**
   - Every `XBeforeY` variable order requires `≥ 2 ^ (t / 4 - 1)` total OBDD size in
     `OBDD(∧, ∃)` (`unaryCC_obddProj_exp_lower_bound`).

3. **Section 3B.2 — Polynomial Fixed-Order `OBDD(∧)` Refutation of `unaryCCSplitCNF`:**
   - Under the vertex-interleaved order `vertexOrder`, `unaryCCSplitCNF n k` has an explicit
     `OBDD(∧)` refutation (`unaryCCVertexOrderProof`, `unaryCC_vertexOrder_obddConj_poly_refutation`)
     of total OBDD size polynomial in `n` and `k`.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace PNP.OBDDUnaryCCRefutation

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.MonotoneKWAndRazborovBarrier
open PNP.OptimalProofSystems
open PNP.OBDDProofSystemCore
open PNP.OBDDFeasibleInterpolation

local macro "dcases " h:Lean.binderIdent " : " p:term : tactic =>
  `(tactic| refine if $h : $p then ?_ else ?_)

/-! ## Section 3A: Cyclic-Matching Reordering Separation via Bryant's Cross-Section Bound -/

/-- Left bipartite variable `u_i` (`i < m`) inside `Fin (2 * m)`. -/
def leftMatchVar (m : Nat) (i : Fin m) : Fin (2 * m) := ⟨i.val, by omega⟩

/-- Right bipartite variable `v_j` (`j < m`) inside `Fin (2 * m)`. -/
def rightMatchVar (m : Nat) (j : Fin m) : Fin (2 * m) := ⟨m + j.val, by omega⟩

/-- Cyclic-shift mate `(i + s) mod m` on `Fin m`. -/
def mateIdx (m : Nat) (s i : Fin m) : Fin m :=
  ⟨(i.val + s.val) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt s.isLt)⟩

/-- Inverse cyclic-shift `(j + m - s) mod m` on `Fin m`. -/
def unmateIdx (m : Nat) (s j : Fin m) : Fin m :=
  ⟨(j.val + (m - s.val)) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt s.isLt)⟩

private theorem mateIdx_unmateIdx {m : Nat} (s j : Fin m) : mateIdx m s (unmateIdx m s j) = j := by
  apply Fin.ext; dsimp only [mateIdx, unmateIdx]
  rw [Nat.mod_add_mod]
  have h1 : j.val + (m - s.val) + s.val = j.val + m := by have := s.isLt; omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]

private theorem unmateIdx_mateIdx {m : Nat} (s i : Fin m) : unmateIdx m s (mateIdx m s i) = i := by
  apply Fin.ext; dsimp only [mateIdx, unmateIdx]
  rw [Nat.mod_add_mod]
  have h1 : i.val + s.val + (m - s.val) = i.val + m := by have := s.isLt; omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

/-- Shifted bipartite equality Boolean function `⋀_{i < m} (u_i ↔ v_{(i + s) mod m})` on `2 * m` variables. -/
def shiftMatchFunc (m : Nat) (s : Fin m) (x : Assignment (2 * m)) : Bool :=
  (List.finRange m).all fun i => x (leftMatchVar m i) == x (rightMatchVar m (mateIdx m s i))

/-- Paired variable order `u_0, v_{s}, u_1, v_{1+s}, ...` on `Fin (2 * m)` aligning `shiftMatchFunc m s`. -/
def pairedMatchOrder (m : Nat) (s : Fin m) : Equiv.Perm (Fin (2 * m)) where
  toFun p :=
    have hp2 : p.val / 2 < m := by omega
    if p.val % 2 = 0 then leftMatchVar m ⟨p.val / 2, hp2⟩
    else rightMatchVar m (mateIdx m s ⟨p.val / 2, hp2⟩)
  invFun w :=
    if hw : w.val < m then ⟨2 * w.val, by omega⟩
    else
      have hm_pos : 0 < m := Nat.zero_lt_of_lt s.isLt
      let u := unmateIdx m s ⟨w.val - m, by omega⟩
      ⟨2 * u.val + 1, by have := u.isLt; omega⟩
  left_inv p := by
    apply Fin.ext; dsimp only
    dcases hev : p.val % 2 = 0
    · simp only [hev, ↓reduceIte, leftMatchVar]
      have hlt : p.val / 2 < m := by omega
      simp only [hlt, ↓reduceDIte]; omega
    · simp only [hev, ↓reduceIte, rightMatchVar]
      have hge : ¬ (m + (mateIdx m s ⟨p.val / 2, by omega⟩).val < m) := by omega
      simp only [hge, ↓reduceDIte, Nat.add_sub_cancel_left]
      have hum : unmateIdx m s (mateIdx m s ⟨p.val / 2, by omega⟩) = ⟨p.val / 2, by omega⟩ :=
        unmateIdx_mateIdx s _
      rw [hum]; dsimp only; omega
  right_inv w := by
    apply Fin.ext; dsimp only
    dcases hw : w.val < m
    · simp only [hw, ↓reduceDIte]
      have h0 : (2 * w.val) % 2 = 0 := by omega
      have hq : (2 * w.val) / 2 = w.val := by omega
      simp [h0, leftMatchVar, hq]
    · simp only [hw, ↓reduceDIte]
      have h1 : ¬ ((2 * (unmateIdx m s ⟨w.val - m, by omega⟩).val + 1) % 2 = 0) := by omega
      simp only [h1, ↓reduceIte, rightMatchVar]
      have hq : (2 * (unmateIdx m s ⟨w.val - m, by omega⟩).val + 1) / 2 =
          (unmateIdx m s ⟨w.val - m, by omega⟩).val := by omega
      have hmu : mateIdx m s ⟨(2 * (unmateIdx m s ⟨w.val - m, by omega⟩).val + 1) / 2, by
          have := (unmateIdx m s ⟨w.val - m, by omega⟩).isLt; omega⟩ = ⟨w.val - m, by omega⟩ := by
        have heq_f : (⟨(2 * (unmateIdx m s ⟨w.val - m, by omega⟩).val + 1) / 2, by
            have := (unmateIdx m s ⟨w.val - m, by omega⟩).isLt; omega⟩ : Fin m) =
            unmateIdx m s ⟨w.val - m, by omega⟩ := Fin.ext hq
        rw [heq_f]; exact mateIdx_unmateIdx s _
      rw [hmu]; dsimp only; omega

private def pairedMatchStep {N : Nat} (_lvl : Fin N) (st : Fin 4) (b : Bool) : Fin 4 :=
  if st.val = 0 then (if b then ⟨2, by decide⟩ else ⟨1, by decide⟩)
  else if st.val = 1 then (if b then ⟨3, by decide⟩ else ⟨0, by decide⟩)
  else if st.val = 2 then (if b then ⟨0, by decide⟩ else ⟨3, by decide⟩)
  else ⟨3, by decide⟩

/-- Explicit `(2 * m + 1) * 4`-node `(pairedMatchOrder m s)`-OBDD computing `shiftMatchFunc m s`. -/
def pairedMatchOBDD (m : Nat) (s : Fin m) : OBDD (2 * m) :=
  dfaToOBDD (pairedMatchOrder m s) 4 (by decide) ⟨0, by decide⟩ (fun q => q.val == 0) pairedMatchStep

/-- `pairedMatchOBDD m s` is well-ordered under `pairedMatchOrder m s`, has exact size `(2 * m + 1) * 4`,
and computes `shiftMatchFunc m s` on every assignment. -/
theorem pairedMatchOBDD_spec (m : Nat) (s : Fin m) :
    WellOrderedOBDD (pairedMatchOrder m s) (pairedMatchOBDD m s) = true ∧
    (pairedMatchOBDD m s).size = (2 * m + 1) * 4 ∧
    ∀ x : Assignment (2 * m), evalOBDD (pairedMatchOBDD m s) x = shiftMatchFunc m s x := by
  refine ⟨wellOrdered_dfaToOBDD _ _ _ _ _ _, dfaToOBDD_size _ _ _ _ _ _, fun x => ?_⟩
  dsimp only [pairedMatchOBDD, shiftMatchFunc]
  rw [evalOBDD_dfaToOBDD]
  let ord := pairedMatchOrder m s
  have hdead : ∀ (ls : List (Fin (2 * m))),
      ls.foldl (fun st lvl => pairedMatchStep lvl st (x (ord lvl))) ⟨3, by decide⟩ = ⟨3, by decide⟩ := by
    intro ls; induction ls with
    | nil => rfl
    | cons l ls ih => dsimp only [List.foldl_cons, pairedMatchStep]; exact ih
  have hpair : ∀ (k : Nat) (hk : k ≤ m),
      ((List.finRange (2 * m)).take (2 * k)).foldl
        (fun st lvl => pairedMatchStep lvl st (x (ord lvl))) ⟨0, by decide⟩ =
      if ((List.finRange m).take k).all
          (fun i => x (leftMatchVar m i) == x (rightMatchVar m (mateIdx m s i)))
      then ⟨0, by decide⟩ else ⟨3, by decide⟩ := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k' ih =>
        intro hk
        have htake2 : (List.finRange (2 * m)).take (2 * (k' + 1)) =
            (List.finRange (2 * m)).take (2 * k') ++
              [⟨2 * k', by omega⟩, ⟨2 * k' + 1, by omega⟩] := by
          have h1 : 2 * (k' + 1) = 2 * k' + 1 + 1 := by omega
          rw [h1, List.take_succ_eq_append_getElem (by simp; omega),
            List.take_succ_eq_append_getElem (by simp; omega)]
          simp [List.append_assoc]
        have htake1 : (List.finRange m).take (k' + 1) =
            (List.finRange m).take k' ++ [⟨k', hk⟩] := by
          rw [List.take_succ_eq_append_getElem (by simp; omega)]; simp
        rw [htake2, htake1, List.foldl_append, ih (Nat.le_of_lt hk), List.all_append,
          List.all_cons, List.all_nil, Bool.and_true]
        have hev0 : ord ⟨2 * k', by omega⟩ = leftMatchVar m ⟨k', hk⟩ := by
          have hmod : (2 * k') % 2 = 0 := by omega
          have hdiv : (2 * k') / 2 = k' := by omega
          simp only [ord, pairedMatchOrder, Equiv.coe_fn_mk, hmod, ↓reduceIte]; congr 1; exact Fin.ext hdiv
        have hev1 : ord ⟨2 * k' + 1, by omega⟩ = rightMatchVar m (mateIdx m s ⟨k', hk⟩) := by
          have hmod : (2 * k' + 1) % 2 ≠ 0 := by omega
          have hdiv : (2 * k' + 1) / 2 = k' := by omega
          simp only [ord, pairedMatchOrder, Equiv.coe_fn_mk, hmod, ↓reduceIte]; congr 2; exact Fin.ext hdiv
        cases hall : ((List.finRange m).take k').all
            (fun i => x (leftMatchVar m i) == x (rightMatchVar m (mateIdx m s i)))
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]
          exact hdead [⟨2 * k', by omega⟩, ⟨2 * k' + 1, by omega⟩]
        · simp only [↓reduceIte, Bool.true_and, List.foldl_cons, List.foldl_nil, hev0, hev1]
          dsimp only [pairedMatchStep]
          cases x (leftMatchVar m ⟨k', hk⟩) <;>
            cases x (rightMatchVar m (mateIdx m s ⟨k', hk⟩)) <;> rfl
  have hfull := hpair m (Nat.le_refl m)
  rw [List.take_of_length_le (by simp : (List.finRange (2 * m)).length ≤ 2 * m),
    List.take_of_length_le (by simp : (List.finRange m).length ≤ m)] at hfull
  rw [hfull]
  cases (List.finRange m).all (fun i => x (leftMatchVar m i) == x (rightMatchVar m (mateIdx m s i))) <;> rfl

/-- Explicit unsatisfiable double-matching 2-CNF (`doubleMatchCNF m`, `m ≥ 2`): enforces `u_i ↔ v_i` for
all `i < m`, `u_i ↔ v_{i+1}` for `i + 1 < m`, and negated wrap-around `u_{m-1} ↔ ¬v_0`. -/
def doubleMatchCNF (m : Nat) : CNF (2 * m) :=
  ((List.finRange m).flatMap fun i =>
    let u := leftMatchVar m i
    let v := rightMatchVar m i
    [[⟨u, false⟩, ⟨v, true⟩], [⟨u, true⟩, ⟨v, false⟩]]) ++
  ((List.finRange m).flatMap fun i =>
    let u := leftMatchVar m i
    if hi1 : i.val + 1 < m then
      let v1 := rightMatchVar m ⟨i.val + 1, hi1⟩
      [[⟨u, false⟩, ⟨v1, true⟩], [⟨u, true⟩, ⟨v1, false⟩]]
    else if hm0 : 0 < m then
      let v0 := rightMatchVar m ⟨0, hm0⟩
      [[⟨u, false⟩, ⟨v0, false⟩], [⟨u, true⟩, ⟨v0, true⟩]]
    else [])

/-- `doubleMatchCNF m` is unsatisfiable for every `m ≥ 1`. -/
theorem doubleMatchCNF_unsat {m : Nat} (hm : 1 ≤ m) : (doubleMatchCNF m).Unsatisfiable := by
  intro x
  cases hev : (doubleMatchCNF m).eval x with
  | false => rfl
  | true =>
      exfalso
      have hall := (CNF.eval_eq_true_iff _ x).mp hev
      have huv : ∀ i : Fin m, x (leftMatchVar m i) = x (rightMatchVar m i) := by
        intro i
        have h1 : [⟨leftMatchVar m i, false⟩, ⟨rightMatchVar m i, true⟩] ∈ doubleMatchCNF m :=
          List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, by simp⟩)
        have h2 : [⟨leftMatchVar m i, true⟩, ⟨rightMatchVar m i, false⟩] ∈ doubleMatchCNF m :=
          List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, by simp⟩)
        have e1 := hall _ h1; have e2 := hall _ h2
        simp [Clause.eval, Lit.eval] at e1 e2
        cases hxL : x (leftMatchVar m i) <;> cases hxR : x (rightMatchVar m i) <;> simp_all
      have hstep : ∀ (k : Nat) (hk : k < m),
          x (rightMatchVar m ⟨k, hk⟩) = x (rightMatchVar m ⟨0, hm⟩) := by
        intro k; induction k with
        | zero => intro _; rfl
        | succ k' ih =>
            intro hk
            let ik : Fin m := ⟨k', Nat.lt_trans (Nat.lt_succ_self _) hk⟩
            have h1 : [⟨leftMatchVar m ik, false⟩, ⟨rightMatchVar m ⟨k' + 1, hk⟩, true⟩] ∈ doubleMatchCNF m :=
              List.mem_append_right _ (List.mem_flatMap.mpr ⟨ik, List.mem_finRange ik, by simp [ik, hk]⟩)
            have h2 : [⟨leftMatchVar m ik, true⟩, ⟨rightMatchVar m ⟨k' + 1, hk⟩, false⟩] ∈ doubleMatchCNF m :=
              List.mem_append_right _ (List.mem_flatMap.mpr ⟨ik, List.mem_finRange ik, by simp [ik, hk]⟩)
            have e1 := hall _ h1; have e2 := hall _ h2
            simp [Clause.eval, Lit.eval] at e1 e2
            have heq_step : x (leftMatchVar m ik) = x (rightMatchVar m ⟨k' + 1, hk⟩) := by
              cases hxL : x (leftMatchVar m ik) <;> cases hxR : x (rightMatchVar m ⟨k' + 1, hk⟩) <;> simp_all
            rw [← heq_step, huv ik, ih (Nat.lt_trans (Nat.lt_succ_self _) hk)]
      let ilast : Fin m := ⟨m - 1, by omega⟩
      have hm0 : 0 < m := by omega
      have hnlt : ¬ (ilast.val + 1 < m) := by dsimp [ilast]; omega
      have hneg1 : [⟨leftMatchVar m ilast, false⟩, ⟨rightMatchVar m ⟨0, hm0⟩, false⟩] ∈ doubleMatchCNF m :=
        List.mem_append_right _ (List.mem_flatMap.mpr ⟨ilast, List.mem_finRange ilast, by simp [hnlt, hm0]⟩)
      have hneg2 : [⟨leftMatchVar m ilast, true⟩, ⟨rightMatchVar m ⟨0, hm0⟩, true⟩] ∈ doubleMatchCNF m :=
        List.mem_append_right _ (List.mem_flatMap.mpr ⟨ilast, List.mem_finRange ilast, by simp [hnlt, hm0]⟩)
      have n1 := hall _ hneg1; have n2 := hall _ hneg2
      have hsame : x (leftMatchVar m ilast) = x (rightMatchVar m ⟨0, hm0⟩) :=
        (huv ilast).trans (hstep (m - 1) (by omega))
      simp [Clause.eval, Lit.eval] at n1 n2
      rw [hsame] at n1 n2
      cases hx0 : x (rightMatchVar m ⟨0, hm0⟩) <;> simp_all

private theorem sq_add_sub_ge_half_mul (m a : Nat) (ha : a ≤ m) :
    (m / 2) * m ≤ a * a + (m - a) * (m - a) := by
  have h2 : 2 * ((m / 2) * m) ≤ 2 * (a * a + (m - a) * (m - a)) := by
    have hdiv : 2 * (m / 2) ≤ m := Nat.mul_div_le m 2
    have hm_le : 2 * ((m / 2) * m) ≤ m * m := by
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right m hdiv
    suffices hsq : m * m ≤ 2 * (a * a + (m - a) * (m - a)) from Nat.le_trans hm_le hsq
    set b := m - a
    have hab : a + b = m := by omega
    rw [← hab]
    dcases hab_le : a ≤ b
    · let d := b - a
      have hbd : b = a + d := by omega
      rw [hbd]
      calc (a + (a + d)) * (a + (a + d))
          = 4 * (a * a) + 4 * (a * d) + d * d := by
            simp only [Nat.add_mul, Nat.mul_add, ← Nat.add_assoc, Nat.mul_comm d a]
            omega
        _ ≤ 4 * (a * a) + 4 * (a * d) + 2 * (d * d) := by omega
        _ = 2 * (a * a + (a + d) * (a + d)) := by
            simp only [Nat.add_mul, Nat.mul_add, ← Nat.add_assoc, Nat.mul_comm d a]
            omega
    · let d := a - b
      have had : a = b + d := by omega
      rw [had]
      calc ((b + d) + b) * ((b + d) + b)
          = 4 * (b * b) + 4 * (b * d) + d * d := by
            simp only [Nat.add_mul, Nat.mul_add, ← Nat.add_assoc, Nat.mul_comm d b]
            omega
        _ ≤ 4 * (b * b) + 4 * (b * d) + 2 * (d * d) := by omega
        _ = 2 * ((b + d) * (b + d) + b * b) := by
            simp only [Nat.add_mul, Nat.mul_add, ← Nat.add_assoc, Nat.mul_comm d b]
            omega
  omega

private def crossingPairsList {m : Nat} (π : Equiv.Perm (Fin (2 * m))) (s : Fin m) : List (Fin m) :=
  (List.finRange m).filter fun i =>
    decide ((π.symm (leftMatchVar m i)).val < m) !=
      decide ((π.symm (rightMatchVar m (mateIdx m s i))).val < m)

private theorem exists_shift_crossing_half {m : Nat} (hm : 1 ≤ m)
    (π : Equiv.Perm (Fin (2 * m))) :
    ∃ s : Fin m, m / 2 ≤ (crossingPairsList π s).length := by
  let inTop : Fin (2 * m) → Bool := fun w => decide ((π.symm w).val < m)
  let UT : Finset (Fin m) := Finset.univ.filter fun i => inTop (leftMatchVar m i) = true
  let UB : Finset (Fin m) := Finset.univ.filter fun i => inTop (leftMatchVar m i) = false
  let VT : Finset (Fin m) := Finset.univ.filter fun j => inTop (rightMatchVar m j) = true
  let VB : Finset (Fin m) := Finset.univ.filter fun j => inTop (rightMatchVar m j) = false
  have hU_sum : UT.card + UB.card = m := by
    have hnot : UB = Finset.univ.filter (fun i : Fin m => ¬ (inTop (leftMatchVar m i) = true)) := by
      ext i; simp [UB]
    rw [hnot, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  have hV_sum : VT.card + VB.card = m := by
    have hnot : VB = Finset.univ.filter (fun j : Fin m => ¬ (inTop (rightMatchVar m j) = true)) := by
      ext j; simp [VB]
    rw [hnot, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  have htot_top : UT.card + VT.card = m := by
    let TopAll : Finset (Fin (2 * m)) := Finset.univ.filter fun w => inTop w = true
    have hcard_all : TopAll.card = m := by
      let embTop : Fin m ↪ Fin (2 * m) :=
        ⟨fun r => π ⟨r.val, by omega⟩, fun r₁ r₂ heq => by
          have := π.injective heq
          exact Fin.ext (congrArg (Fin.val : Fin (2 * m) → Nat) this)⟩
      have hmap_eq : Finset.univ.map embTop = TopAll := by
        have hemb : ∀ r : Fin m, embTop r = π ⟨r.val, by omega⟩ := fun _ => rfl
        ext w; simp only [Finset.mem_map, Finset.mem_univ, true_and, TopAll, Finset.mem_filter,
          inTop, decide_eq_true_eq]
        refine ⟨fun ⟨r, hr⟩ => by rw [← hr, hemb r, Equiv.symm_apply_apply]; exact r.isLt, fun hlt => ?_⟩
        exact ⟨⟨(π.symm w).val, hlt⟩, by rw [hemb]; exact π.apply_symm_apply w⟩
      rw [← hmap_eq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    let embL : Fin m ↪ Fin (2 * m) :=
      ⟨leftMatchVar m, fun _ _ h => Fin.ext (congrArg (Fin.val : Fin (2 * m) → Nat) h)⟩
    let embR : Fin m ↪ Fin (2 * m) :=
      ⟨rightMatchVar m, fun a b h => Fin.ext (by
        have hv : m + a.val = m + b.val := congrArg (Fin.val : Fin (2 * m) → Nat) h; omega)⟩
    have hpart : TopAll = UT.map embL ∪ VT.map embR := by
      ext w; simp only [TopAll, UT, VT, Finset.mem_union, Finset.mem_map, Finset.mem_filter,
        Finset.mem_univ, true_and, embL, embR, Function.Embedding.coeFn_mk]
      constructor
      · intro hw
        dcases hlt : w.val < m
        · exact Or.inl ⟨⟨w.val, hlt⟩, by simp [leftMatchVar, hw], Fin.ext rfl⟩
        · have heq : rightMatchVar m ⟨w.val - m, by omega⟩ = w :=
            Fin.ext (show m + (w.val - m) = w.val by omega)
          exact Or.inr ⟨⟨w.val - m, by omega⟩, by rwa [heq], heq⟩
      · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩) <;> assumption
    have hdisj : Disjoint (UT.map embL) (VT.map embR) := by
      rw [Finset.disjoint_left]
      intro w hwL hwR
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hwL
      obtain ⟨j, _, heq⟩ := Finset.mem_map.mp hwR
      have hv : m + j.val = i.val := congrArg (Fin.val : Fin (2 * m) → Nat) heq; omega
    rw [hpart, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map] at hcard_all
    exact hcard_all
  let CrossAll : Finset (Fin m × Fin m) := Finset.univ.filter fun p =>
    (inTop (leftMatchVar m p.2) != inTop (rightMatchVar m (mateIdx m p.1 p.2))) = true
  have hCross_card : CrossAll.card = UT.card * UT.card + (m - UT.card) * (m - UT.card) := by
    let Target : Finset (Fin m × Fin m) := UT ×ˢ VB ∪ UB ×ˢ VT
    have hT_card : Target.card = UT.card * VB.card + UB.card * VT.card := by
      have hdisj : Disjoint (UT ×ˢ VB) (UB ×ˢ VT) := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        have h1 := (Finset.mem_filter.mp (Finset.mem_product.mp hp1).1).2
        have h2 := (Finset.mem_filter.mp (Finset.mem_product.mp hp2).1).2
        rw [h1] at h2; cases h2
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_product]
    let bij : (Fin m × Fin m) ≃ (Fin m × Fin m) :=
      { toFun := fun p => (p.2, mateIdx m p.1 p.2)
        invFun := fun p => (unmateIdx m p.1 p.2, p.1)
        left_inv := fun ⟨s, i⟩ => by
          dsimp only; congr 1; apply Fin.ext; dsimp [unmateIdx, mateIdx]
          rw [Nat.mod_add_mod]
          have h1 : i.val + s.val + (m - i.val) = s.val + m := by have := i.isLt; omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt s.isLt]
        right_inv := fun ⟨i, j⟩ => by
          dsimp only; congr 1; apply Fin.ext; dsimp [unmateIdx, mateIdx]
          have h1 : (i.val + (j.val + (m - i.val)) % m) % m = (i.val + (j.val + (m - i.val))) % m :=
            Nat.add_mod_mod _ _ _
          rw [h1]
          have h2 : i.val + (j.val + (m - i.val)) = j.val + m := by have := i.isLt; omega
          rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt] }
    have hmap_T : CrossAll.map bij.toEmbedding = Target := by
      ext ⟨i, j⟩
      simp only [Finset.mem_map_equiv, CrossAll, Target, UT, UB, VT, VB, Finset.mem_union,
        Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
      have hm_eq : mateIdx m (bij.symm (i, j)).1 (bij.symm (i, j)).2 = j :=
        congrArg Prod.snd (bij.apply_symm_apply (i, j))
      have hi_eq : (bij.symm (i, j)).2 = i := rfl
      rw [hm_eq, hi_eq]
      cases inTop (leftMatchVar m i) <;> cases inTop (rightMatchVar m j) <;> simp
    rw [← Finset.card_map bij.toEmbedding, hmap_T, hT_card]
    have hvb : VB.card = UT.card := by omega
    have hub : UB.card = m - UT.card := by omega
    have hvt : VT.card = m - UT.card := by omega
    rw [hvb, hub, hvt]
  have hlb : (m / 2) * m ≤ CrossAll.card := by
    rw [hCross_card]; exact sq_add_sub_ge_half_mul m UT.card (by omega)
  have hfiber_len : ∀ s : Fin m,
      (crossingPairsList π s).length =
        (Finset.univ.filter fun i : Fin m =>
          (inTop (leftMatchVar m i) != inTop (rightMatchVar m (mateIdx m s i))) = true).card := by
    intro s
    dsimp only [crossingPairsList]
    have hnd : ((List.finRange m).filter fun i =>
        inTop (leftMatchVar m i) != inTop (rightMatchVar m (mateIdx m s i))).Nodup :=
      (List.nodup_finRange m).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1; ext i; simp [List.mem_toFinset, List.mem_filter, List.mem_finRange, inTop]
  cases hfind : (List.finRange m).find? (fun s => decide (m / 2 ≤ (crossingPairsList π s).length)) with
  | some s =>
      have hs := List.find?_some (p := fun s => decide (m / 2 ≤ (crossingPairsList π s).length)) hfind
      exact ⟨s, of_decide_eq_true hs⟩
  | none =>
      exfalso
      have hall_lt : ∀ s : Fin m, (crossingPairsList π s).length < m / 2 := fun s =>
        Nat.lt_of_not_le fun hle =>
          List.find?_eq_none.mp hfind s (List.mem_finRange s) (decide_eq_true hle)
      have hm2_pos : 1 ≤ m / 2 := by
        have := hall_lt ⟨0, hm⟩; omega
      have hbi : CrossAll = Finset.univ.biUnion fun s : Fin m =>
          (Finset.univ.filter fun i : Fin m =>
            (inTop (leftMatchVar m i) != inTop (rightMatchVar m (mateIdx m s i))) = true).map
              ⟨fun i => (s, i), fun _ _ h => (Prod.mk.inj h).2⟩ := by
        ext ⟨s, i⟩
        simp only [CrossAll, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map,
          Finset.mem_filter, Function.Embedding.coeFn_mk]
        exact ⟨fun h => ⟨s, i, h, rfl⟩, fun ⟨_, _, h, heq⟩ => by cases heq; exact h⟩
      have hub_card : CrossAll.card ≤ Finset.univ.sum (fun _ : Fin m => m / 2 - 1) := by
        rw [hbi]
        refine Nat.le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun s _ => ?_)
        rw [Finset.card_map, ← hfiber_len s]
        have := hall_lt s; omega
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hub_card
      have hlt_mul : m * (m / 2 - 1) < (m / 2) * m := by
        rw [Nat.mul_comm (m / 2) m]
        exact Nat.mul_lt_mul_of_pos_left (by omega) hm
      omega

/-- **Theorem 3A — All-Orders Cyclic-Matching Exponential Lower Bound vs Linear Reordered OBDD:**
For every `m ≥ 1` and **every** fixed variable order `π : Equiv.Perm (Fin (2 * m))`, there exists
a cyclic shift `s : Fin m` such that:
1. **Exponential Fixed-Order `π`-OBDD Lower Bound (`≥ 2 ^ (m / 2)`):** Every `π`-ordered OBDD `D`
   computing `shiftMatchFunc m s` has `2 ^ (m / 2) ≤ D.size` (proved via Bryant's cross-section
   theorem `obdd_size_ge_distinct_subfunctions`);
2. **Linear-Size Reordered OBDD + Quadratic Adjacent-Swap Chain:** Under `pairedMatchOrder m s`,
   `pairedMatchOBDD m s` computes `shiftMatchFunc m s` in `(2 * m + 1) * 4` nodes, and `adjSwapChain`
   connects `π` to `pairedMatchOrder m s` in `≤ 8 * m ^ 2` polynomial-time verifiable adjacent swaps. -/
theorem shiftMatch_exp_lower_bound_vs_linear_reorder {m : Nat} (hm : 1 ≤ m)
    (π : Equiv.Perm (Fin (2 * m))) :
    ∃ s : Fin m,
      (∀ D : OBDD (2 * m), WellOrderedOBDD π D = true →
        (∀ x : Assignment (2 * m), evalOBDD D x = shiftMatchFunc m s x) →
        2 ^ (m / 2) ≤ D.size) ∧
      WellOrderedOBDD (pairedMatchOrder m s) (pairedMatchOBDD m s) = true ∧
      (pairedMatchOBDD m s).size = (2 * m + 1) * 4 ∧
      (∀ x : Assignment (2 * m), evalOBDD (pairedMatchOBDD m s) x = shiftMatchFunc m s x) ∧
      (adjSwapChain π (pairedMatchOrder m s)).length ≤ 8 * m ^ 2 ∧
      ValidAdjSwapPath π (adjSwapChain π (pairedMatchOrder m s)) (pairedMatchOrder m s) := by
  obtain ⟨s, hs_cross⟩ := exists_shift_crossing_half hm π
  obtain ⟨hp_ord, hp_sz, hp_ev⟩ := pairedMatchOBDD_spec m s
  obtain ⟨hsw_path, hsw_len⟩ := adjSwapChain_spec π (pairedMatchOrder m s)
  have hsw_le : (adjSwapChain π (pairedMatchOrder m s)).length ≤ 8 * m ^ 2 := by
    have heq8 : 2 * (2 * m) ^ 2 = 8 * m ^ 2 := by
      simp only [Nat.pow_two]; calc
        2 * (2 * m * (2 * m)) = 2 * (2 * (m * (2 * m))) := by rw [Nat.mul_assoc 2 m (2 * m)]
        _ = 2 * (2 * (2 * (m * m))) := by rw [Nat.mul_left_comm m 2 m]
        _ = 8 * (m * m) := by simp [← Nat.mul_assoc]
    exact heq8 ▸ hsw_len
  refine ⟨s, fun D hord hev => ?_, hp_ord, hp_sz, hp_ev, hsw_le, hsw_path⟩
  let k := m / 2
  let cs := crossingPairsList π s
  have hcs_nd : cs.Nodup := (List.nodup_finRange m).filter _
  let inTop : Fin (2 * m) → Bool := fun w => decide ((π.symm w).val < m)
  let idx : Fin k → Fin m := fun t => cs[t.val]'(Nat.lt_of_lt_of_le t.isLt hs_cross)
  have hidx_inj : Function.Injective idx := by
    intro t₁ t₂ heq
    have h1 := Nat.lt_of_lt_of_le t₁.isLt hs_cross
    have h2 := Nat.lt_of_lt_of_le t₂.isLt hs_cross
    exact Fin.ext ((List.Nodup.getElem_inj_iff hcs_nd).mp heq)
  have hidx_cross : ∀ t : Fin k,
      (inTop (leftMatchVar m (idx t)) != inTop (rightMatchVar m (mateIdx m s (idx t)))) = true := by
    intro t
    have hmem : idx t ∈ cs := List.getElem_mem _
    exact (List.mem_filter.mp hmem).2
  let topVar : Fin k → Fin (2 * m) := fun t =>
    if inTop (leftMatchVar m (idx t)) then leftMatchVar m (idx t)
    else rightMatchVar m (mateIdx m s (idx t))
  let botVar : Fin k → Fin (2 * m) := fun t =>
    if inTop (leftMatchVar m (idx t)) then rightMatchVar m (mateIdx m s (idx t))
    else leftMatchVar m (idx t)
  have hmate_inj : Function.Injective (mateIdx m s) := fun i₁ i₂ h => by
    rw [← unmateIdx_mateIdx s i₁, ← unmateIdx_mateIdx s i₂, h]
  have htop_lt : ∀ t : Fin k, (π.symm (topVar t)).val < m := by
    intro t; have hc := hidx_cross t; dsimp only [topVar]
    cases hL : inTop (leftMatchVar m (idx t))
    · rw [hL] at hc; simp only [Bool.false_eq_true, ↓reduceIte]
      cases hR : inTop (rightMatchVar m (mateIdx m s (idx t)))
      · rw [hR] at hc; cases hc
      · exact of_decide_eq_true hR
    · simp only [↓reduceIte]; exact of_decide_eq_true hL
  have hbot_ge : ∀ t : Fin k, m ≤ (π.symm (botVar t)).val := by
    intro t; have hc := hidx_cross t; dsimp only [botVar]
    cases hL : inTop (leftMatchVar m (idx t))
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact Nat.le_of_not_lt (of_decide_eq_false hL)
    · rw [hL] at hc; simp only [↓reduceIte]
      cases hR : inTop (rightMatchVar m (mateIdx m s (idx t)))
      · exact Nat.le_of_not_lt (of_decide_eq_false hR)
      · rw [hR] at hc; cases hc
  have htop_inj : Function.Injective topVar := by
    intro t₁ t₂ heq; dsimp only [topVar] at heq
    cases h1 : inTop (leftMatchVar m (idx t₁)) <;> cases h2 : inTop (leftMatchVar m (idx t₂)) <;>
      simp [h1, h2] at heq
    · have hv : m + (mateIdx m s (idx t₁)).val = m + (mateIdx m s (idx t₂)).val :=
        congrArg (Fin.val : Fin (2 * m) → Nat) heq
      exact hidx_inj (hmate_inj (Fin.ext (by omega)))
    · have hv : m + (mateIdx m s (idx t₁)).val = (idx t₂).val :=
        congrArg (Fin.val : Fin (2 * m) → Nat) heq
      omega
    · have hv : (idx t₁).val = m + (mateIdx m s (idx t₂)).val :=
        congrArg (Fin.val : Fin (2 * m) → Nat) heq
      omega
    · exact hidx_inj (Fin.ext (congrArg (Fin.val : Fin (2 * m) → Nat) heq))
  have hbot_inj : Function.Injective botVar := by
    intro t₁ t₂ heq; dsimp only [botVar] at heq
    cases h1 : inTop (leftMatchVar m (idx t₁)) <;> cases h2 : inTop (leftMatchVar m (idx t₂)) <;>
      simp [h1, h2] at heq
    · exact hidx_inj (Fin.ext (congrArg (Fin.val : Fin (2 * m) → Nat) heq))
    · have hv : (idx t₁).val = m + (mateIdx m s (idx t₂)).val :=
        congrArg (Fin.val : Fin (2 * m) → Nat) heq
      omega
    · have hv : m + (mateIdx m s (idx t₁)).val = (idx t₂).val :=
        congrArg (Fin.val : Fin (2 * m) → Nat) heq
      omega
    · have hv : m + (mateIdx m s (idx t₁)).val = m + (mateIdx m s (idx t₂)).val :=
        congrArg (Fin.val : Fin (2 * m) → Nat) heq
      exact hidx_inj (hmate_inj (Fin.ext (by omega)))
  let prefAssign : Fin (2 ^ k) → Assignment (2 * m) := fun r =>
    liftAssign topVar (fun _ => false) (fun t => r.val.testBit t.val)
  refine obdd_size_ge_distinct_subfunctions π m (by omega) hord prefAssign (fun r₁ r₂ hne => ?_)
  have hdiff : ∃ t₀ : Fin k, r₁.val.testBit t₀.val ≠ r₂.val.testBit t₀.val := by
    cases hf : (List.finRange k).find? (fun t : Fin k => decide (r₁.val.testBit t.val ≠ r₂.val.testBit t.val)) with
    | some t₀ =>
        have ht₀ := List.find?_some (p := fun t : Fin k => decide (r₁.val.testBit t.val ≠ r₂.val.testBit t.val)) hf
        exact ⟨t₀, of_decide_eq_true ht₀⟩
    | none =>
        exfalso; apply hne; apply Fin.ext; apply Nat.eq_of_testBit_eq; intro j
        dcases hj : j < k
        · have hn := List.find?_eq_none.mp hf ⟨j, hj⟩ (List.mem_finRange _)
          cases hb1 : r₁.val.testBit j <;> cases hb2 : r₂.val.testBit j <;> simp [hb1, hb2] at hn ⊢
        · have h1 : r₁.val < 2 ^ j :=
            Nat.lt_of_lt_of_le r₁.isLt (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hj))
          have h2 : r₂.val < 2 ^ j :=
            Nat.lt_of_lt_of_le r₂.isLt (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hj))
          rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]
  obtain ⟨t₀, ht₀⟩ := hdiff
  let sufAssign : Assignment (2 * m) :=
    liftAssign botVar (fun _ => false) (fun t => r₁.val.testBit t.val)
  refine ⟨sufAssign, ?_⟩
  rw [hev, hev]
  have hw_top : ∀ (r : Fin (2 ^ k)) (t : Fin k),
      mergeByOrder π m (prefAssign r) sufAssign (topVar t) = r.val.testBit t.val := by
    intro r t; dsimp only [mergeByOrder]
    simp only [htop_lt t, ↓reduceIte, prefAssign, liftAssign_emb htop_inj]
  have hw_bot : ∀ (r : Fin (2 ^ k)) (t : Fin k),
      mergeByOrder π m (prefAssign r) sufAssign (botVar t) = r₁.val.testBit t.val := by
    intro r t; dsimp only [mergeByOrder]
    simp only [Nat.not_lt.mpr (hbot_ge t), ↓reduceIte, sufAssign, liftAssign_emb hbot_inj]
  have hr1_true : shiftMatchFunc m s (mergeByOrder π m (prefAssign r₁) sufAssign) = true := by
    dsimp only [shiftMatchFunc]; rw [List.all_eq_true]
    intro i _
    cases hf_idx : invEmb? idx i with
    | some t =>
        have hit : idx t = i := invEmb?_some_imp hf_idx
        rw [← hit]
        have hT := hw_top r₁ t; have hB := hw_bot r₁ t
        dsimp only [topVar, botVar] at hT hB
        cases hL : inTop (leftMatchVar m (idx t))
        · rw [hL] at hT hB; simp only [Bool.false_eq_true, ↓reduceIte] at hT hB
          rw [hB, hT]; exact beq_self_eq_true _
        · rw [hL] at hT hB; simp only [↓reduceIte] at hT hB
          rw [hT, hB]; exact beq_self_eq_true _
    | none =>
        have hne_i : ∀ t : Fin k, idx t ≠ i := fun t heq => by
          have := invEmb?_eq_some_of_injective hidx_inj t
          rw [heq, hf_idx] at this; cases this
        have hnot_top : ∀ w, (w = leftMatchVar m i ∨ w = rightMatchVar m (mateIdx m s i)) →
            ∀ t : Fin k, topVar t ≠ w := by
          intro w hw t heq; dsimp only [topVar] at heq
          rcases hw with rfl | rfl <;> cases h1 : inTop (leftMatchVar m (idx t)) <;> simp [h1] at heq
          · have hv : m + (mateIdx m s (idx t)).val = i.val :=
              congrArg (Fin.val : Fin (2 * m) → Nat) heq; omega
          · exact hne_i t (Fin.ext (congrArg (Fin.val : Fin (2 * m) → Nat) heq))
          · have hv : m + (mateIdx m s (idx t)).val = m + (mateIdx m s i).val :=
              congrArg (Fin.val : Fin (2 * m) → Nat) heq
            exact hne_i t (hmate_inj (Fin.ext (by omega)))
          · have hv : (idx t).val = m + (mateIdx m s i).val :=
              congrArg (Fin.val : Fin (2 * m) → Nat) heq; omega
        have hnot_bot : ∀ w, (w = leftMatchVar m i ∨ w = rightMatchVar m (mateIdx m s i)) →
            ∀ t : Fin k, botVar t ≠ w := by
          intro w hw t heq; dsimp only [botVar] at heq
          rcases hw with rfl | rfl <;> cases h1 : inTop (leftMatchVar m (idx t)) <;> simp [h1] at heq
          · exact hne_i t (Fin.ext (congrArg (Fin.val : Fin (2 * m) → Nat) heq))
          · have hv : m + (mateIdx m s (idx t)).val = i.val :=
              congrArg (Fin.val : Fin (2 * m) → Nat) heq; omega
          · have hv : (idx t).val = m + (mateIdx m s i).val :=
              congrArg (Fin.val : Fin (2 * m) → Nat) heq; omega
          · have hv : m + (mateIdx m s (idx t)).val = m + (mateIdx m s i).val :=
              congrArg (Fin.val : Fin (2 * m) → Nat) heq
            exact hne_i t (hmate_inj (Fin.ext (by omega)))
        have hzero : ∀ w, (w = leftMatchVar m i ∨ w = rightMatchVar m (mateIdx m s i)) →
            mergeByOrder π m (prefAssign r₁) sufAssign w = false := by
          intro w hw; dsimp only [mergeByOrder]
          dcases hlt : (π.symm w).val < m
          · simp only [hlt, ↓reduceIte, prefAssign, liftAssign]
            cases hf : invEmb? topVar w with
            | none => rfl
            | some t => exact False.elim (hnot_top w hw t (invEmb?_some_imp hf))
          · simp only [hlt, ↓reduceIte, sufAssign, liftAssign]
            cases hf : invEmb? botVar w with
            | none => rfl
            | some t => exact False.elim (hnot_bot w hw t (invEmb?_some_imp hf))
        rw [hzero _ (Or.inl rfl), hzero _ (Or.inr rfl)]; rfl
  have hr2_false : shiftMatchFunc m s (mergeByOrder π m (prefAssign r₂) sufAssign) = false := by
    apply Bool.eq_false_iff.mpr; intro htrue
    have hi0 := (List.all_eq_true.mp htrue) (idx t₀) (List.mem_finRange _)
    have hT := hw_top r₂ t₀; have hB := hw_bot r₂ t₀
    dsimp only [topVar, botVar] at hT hB
    cases hL : inTop (leftMatchVar m (idx t₀))
    · rw [hL] at hT hB; simp only [Bool.false_eq_true, ↓reduceIte] at hT hB
      rw [hB, hT] at hi0; exact ht₀ (beq_iff_eq.mp hi0)
    · rw [hL] at hT hB; simp only [↓reduceIte] at hT hB
      rw [hT, hB] at hi0; exact ht₀ (beq_iff_eq.mp hi0).symm
  rw [hr1_true, hr2_false]; decide

/-! ## Section 3B: Buss–Itsykson–Knop–Sokolov Separation `OBDD(∧, ∃) ⊊_p OBDD(∧, ∃, reorder)` -/

/-- Number of private `A`-variables in `unaryCCSplitCNF n k`: `n` clique indicators `q_u`
plus `(n + 1) * (k + 1)` unary prefix-threshold counters `cnt_{u, c}`. -/
abbrev unaryCC_nA (n k : Nat) : Nat := n + (n + 1) * (k + 1)

/-- Total variables in `unaryCCSplitCNF n k`: `unaryCC_nA n k + n * (k - 1) + n * n`. -/
abbrev unaryCCTotalVars (n k : Nat) : Nat := unaryCC_nA n k + n * (k - 1) + n * n

/-- Clique-membership indicator slot `q_u` (`u < n`) inside `Fin (unaryCC_nA n k)`. -/
def qSlot (n k : Nat) (u : Fin n) : Fin (unaryCC_nA n k) :=
  ⟨u.val, by dsimp [unaryCC_nA]; omega⟩

/-- Unary prefix-counter slot `cnt_{u, c}` (`u ≤ n, c ≤ k`) inside `Fin (unaryCC_nA n k)`. -/
def cntSlot (n k : Nat) (u : Fin (n + 1)) (c : Fin (k + 1)) : Fin (unaryCC_nA n k) :=
  ⟨n + u.val * (k + 1) + c.val, by
    dsimp only [unaryCC_nA]
    have hmul : u.val * (k + 1) + (k + 1) ≤ (n + 1) * (k + 1) := by
      simpa only [Nat.succ_mul] using Nat.mul_le_mul_right (k + 1) (Nat.succ_le_of_lt u.isLt)
    omega⟩

/-- Full variable index of `q_u` inside `Fin (unaryCCTotalVars n k)`. -/
def uVarQ (n k : Nat) (u : Fin n) : Fin (unaryCCTotalVars n k) :=
  splitVarX (unaryCC_nA n k) (n * (k - 1)) (n * n) (qSlot n k u)

/-- Full variable index of `cnt_{u, c}` inside `Fin (unaryCCTotalVars n k)`. -/
def uVarCnt (n k : Nat) (u : Fin (n + 1)) (c : Fin (k + 1)) : Fin (unaryCCTotalVars n k) :=
  splitVarX (unaryCC_nA n k) (n * (k - 1)) (n * n) (cntSlot n k u c)

/-- Full variable index of coloring slot `col_{u, c}` inside `Fin (unaryCCTotalVars n k)`. -/
def uVarCol (n k : Nat) (u : Fin n) (c : Fin (k - 1)) : Fin (unaryCCTotalVars n k) :=
  splitVarY (unaryCC_nA n k) (n * (k - 1)) (n * n) (colorSlotVar n k u c)

/-- Full variable index of shared edge variable `z_{u, v}` inside `Fin (unaryCCTotalVars n k)`. -/
def uVarEdge (n k : Nat) (u v : Fin n) : Fin (unaryCCTotalVars n k) :=
  splitVarZ (unaryCC_nA n k) (n * (k - 1)) (n * n) (edgeVar n u v)

/-- `A`-clauses of `unaryCCSplitCNF n k`: unary prefix counting `k ≤ ∑_{u < n} q_u` plus
positive-in-`z` clique edge constraints `¬q_u ∨ ¬q_v ∨ z_{u, v}` (`u < v`). Every clause
has at most `2` negated private literals. -/
def unaryCCClausesA (n k : Nat) : CNF (unaryCCTotalVars n k) :=
  let baseCnt := (List.finRange k).map fun c =>
    [⟨uVarCnt n k ⟨0, Nat.succ_pos n⟩ ⟨c.val + 1, Nat.succ_lt_succ c.isLt⟩, false⟩]
  let stepCnt := (List.finRange n).flatMap fun u =>
    (List.finRange k).flatMap fun c =>
      let u0 : Fin (n + 1) := ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩
      let u1 : Fin (n + 1) := ⟨u.val + 1, Nat.succ_lt_succ u.isLt⟩
      let c0 : Fin (k + 1) := ⟨c.val, Nat.lt_succ_of_lt c.isLt⟩
      let c1 : Fin (k + 1) := ⟨c.val + 1, Nat.succ_lt_succ c.isLt⟩
      [[⟨uVarCnt n k u1 c1, false⟩, ⟨uVarCnt n k u0 c1, true⟩, ⟨uVarCnt n k u0 c0, true⟩],
       [⟨uVarCnt n k u1 c1, false⟩, ⟨uVarCnt n k u0 c1, true⟩, ⟨uVarQ n k u, true⟩]]
  let goalCnt := [[⟨uVarCnt n k ⟨n, Nat.lt_succ_self n⟩ ⟨k, Nat.lt_succ_self k⟩, true⟩]]
  let edgeCl := (List.finRange n).flatMap fun u =>
    (List.finRange n).flatMap fun v =>
      if u.val < v.val then
        [[⟨uVarQ n k u, false⟩, ⟨uVarQ n k v, false⟩, ⟨uVarEdge n k u v, true⟩]]
      else []
  baseCnt ++ stepCnt ++ goalCnt ++ edgeCl

/-- `B`-clauses of `unaryCCSplitCNF n k`: vertex color totality `⋁_{c < k - 1} col_{u, c}`
plus proper coloring `¬col_{u, c} ∨ ¬col_{v, c} ∨ ¬z_{u, v}` (`u < v`). Every clause has at
most `2` negated private literals. -/
def unaryCCClausesB (n k : Nat) : CNF (unaryCCTotalVars n k) :=
  let totCol := (List.finRange n).map fun u =>
    (List.finRange (k - 1)).map fun c => ⟨uVarCol n k u c, true⟩
  let propCol := (List.finRange n).flatMap fun u =>
    (List.finRange n).flatMap fun v =>
      if u.val < v.val then
        (List.finRange (k - 1)).map fun c =>
          [⟨uVarCol n k u c, false⟩, ⟨uVarCol n k v c, false⟩, ⟨uVarEdge n k u v, false⟩]
      else []
  totCol ++ propCol

private theorem u_isVarY_X_false {nA nB nZ : Nat} (i : Fin nA) :
    isVarY nA nB nZ (splitVarX nA nB nZ i) = false := by
  dsimp only [isVarY, splitVarX]
  rw [decide_eq_false (by omega), Bool.false_and]

private theorem u_isVarY_Z_false {nA nB nZ : Nat} (r : Fin nZ) :
    isVarY nA nB nZ (splitVarZ nA nB nZ r) = false := by
  dsimp only [isVarY, splitVarZ]
  rw [decide_eq_false (show ¬(nA + nB + r.val < nA + nB) by omega), Bool.and_false]

private theorem u_isVarX_Y_false {nA nB nZ : Nat} (j : Fin nB) :
    isVarX nA nB nZ (splitVarY nA nB nZ j) = false :=
  decide_eq_false (by dsimp [splitVarY]; omega)

private theorem u_isVarX_Z_false {nA nB nZ : Nat} (r : Fin nZ) :
    isVarX nA nB nZ (splitVarZ nA nB nZ r) = false :=
  decide_eq_false (by dsimp [splitVarZ]; omega)

private theorem u_isVarZ_X_false {nA nB nZ : Nat} (i : Fin nA) :
    isVarZ nA nB nZ (splitVarX nA nB nZ i) = false :=
  decide_eq_false (by dsimp [splitVarX]; omega)

private theorem u_isVarZ_Y_false {nA nB nZ : Nat} (j : Fin nB) :
    isVarZ nA nB nZ (splitVarY nA nB nZ j) = false :=
  decide_eq_false (by dsimp [splitVarY]; omega)

/-- Unary-counter `Clique–Coloring` split CNF `unaryCCSplitCNF n k`: refutable in polynomial
`OBDD(∧)` size under vertex-interleaved variable order `vertexOrder`, while requiring `2 ^ Ω(t)`
size in `OBDD(∧, ∃)` under **every** `XBeforeY` variable order. -/
def unaryCCSplitCNF (n k : Nat) : SplitCNF (unaryCC_nA n k) (n * (k - 1)) (n * n) where
  clausesA := unaryCCClausesA n k
  clausesB := unaryCCClausesB n k
  onlyXZ := by
    intro cl hcl
    rcases List.mem_append.mp hcl with h123 | h4
    · rcases List.mem_append.mp h123 with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · obtain ⟨c, _, rfl⟩ := List.mem_map.mp h1
          simp [isAClause, uVarCnt, u_isVarY_X_false]
        · obtain ⟨u, _, h2'⟩ := List.mem_flatMap.mp h2
          obtain ⟨c, _, h2''⟩ := List.mem_flatMap.mp h2'
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h2''
          rcases h2'' with rfl | rfl <;> simp [isAClause, uVarCnt, uVarQ, u_isVarY_X_false]
      · obtain rfl := List.mem_singleton.mp h3
        simp [isAClause, uVarCnt, u_isVarY_X_false]
    · obtain ⟨u, _, h4'⟩ := List.mem_flatMap.mp h4
      obtain ⟨v, _, h4''⟩ := List.mem_flatMap.mp h4'
      dcases huv : u.val < v.val
      · simp only [huv, ↓reduceIte, List.mem_singleton] at h4''
        subst h4''; simp [isAClause, uVarQ, uVarEdge, u_isVarY_X_false, u_isVarY_Z_false]
      · simp [huv] at h4''
  onlyYZ := by
    intro cl hcl
    rcases List.mem_append.mp hcl with h1 | h2
    · obtain ⟨u, _, rfl⟩ := List.mem_map.mp h1
      rw [isBClause, List.all_eq_true]
      intro l hl; obtain ⟨c, _, rfl⟩ := List.mem_map.mp hl
      simp [uVarCol, u_isVarX_Y_false]
    · obtain ⟨u, _, h2'⟩ := List.mem_flatMap.mp h2
      obtain ⟨v, _, h2''⟩ := List.mem_flatMap.mp h2'
      dcases huv : u.val < v.val
      · simp only [huv, ↓reduceIte] at h2''
        obtain ⟨c, _, rfl⟩ := List.mem_map.mp h2''
        simp [isBClause, uVarCol, uVarEdge, u_isVarX_Y_false, u_isVarX_Z_false]
      · simp [huv] at h2''

/-- Shared edge variables `z` appear only positively in `unaryCCSplitCNF.clausesA`. -/
theorem unaryCC_zPosOnlyInA (n k : Nat) : (unaryCCSplitCNF n k).zPosOnlyInA := by
  intro cl hcl l hl hz
  rcases List.mem_append.mp hcl with h123 | h4
  · rcases List.mem_append.mp h123 with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · obtain ⟨c, _, rfl⟩ := List.mem_map.mp h1
        obtain rfl := List.mem_singleton.mp hl
        simp [uVarCnt, u_isVarZ_X_false] at hz
      · obtain ⟨u, _, h2'⟩ := List.mem_flatMap.mp h2
        obtain ⟨c, _, h2''⟩ := List.mem_flatMap.mp h2'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h2''
        rcases h2'' with rfl | rfl <;>
          (simp only [List.mem_cons, List.not_mem_nil, or_false] at hl;
           rcases hl with rfl | rfl | rfl <;> simp [uVarCnt, uVarQ, u_isVarZ_X_false] at hz)
    · obtain rfl := List.mem_singleton.mp h3
      obtain rfl := List.mem_singleton.mp hl
      simp [uVarCnt, u_isVarZ_X_false] at hz
  · obtain ⟨u, _, h4'⟩ := List.mem_flatMap.mp h4
    obtain ⟨v, _, h4''⟩ := List.mem_flatMap.mp h4'
    dcases huv : u.val < v.val
    · simp only [huv, ↓reduceIte, List.mem_singleton] at h4''
      subst h4''
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl
      · simp [uVarQ, u_isVarZ_X_false] at hz
      · simp [uVarQ, u_isVarZ_X_false] at hz
      · rfl
    · simp [huv] at h4''

/-- Shared edge variables `z` appear only negatively in `unaryCCSplitCNF.clausesB`. -/
theorem unaryCC_zNegOnlyInB (n k : Nat) : zNegOnlyInB (unaryCCSplitCNF n k) := by
  intro cl hcl l hl hz
  rcases List.mem_append.mp hcl with h1 | h2
  · obtain ⟨u, _, rfl⟩ := List.mem_map.mp h1
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hl
    simp [uVarCol, u_isVarZ_Y_false] at hz
  · obtain ⟨u, _, h2'⟩ := List.mem_flatMap.mp h2
    obtain ⟨v, _, h2''⟩ := List.mem_flatMap.mp h2'
    dcases huv : u.val < v.val
    · simp only [huv, ↓reduceIte] at h2''
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp h2''
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl
      · simp [uVarCol, u_isVarZ_Y_false] at hz
      · simp [uVarCol, u_isVarZ_Y_false] at hz
      · rfl
    · simp [huv] at h2''

/-- Every `k`-clique `K` satisfies `unaryCCSplitCNF.evalA` on `cliqueAssign K`. -/
theorem unaryCC_evalA_of_clique {n k : Nat} {K : Finset (Fin n)} (hK : K.card = k) :
    ∃ x : Assignment (unaryCC_nA n k),
      (unaryCCSplitCNF n k).evalA x (cliqueAssign K) = true := by
  let prefCnt : Nat → Nat := fun u => (K.filter fun w => w.val < u).card
  let x : Assignment (unaryCC_nA n k) := fun idx =>
    if hlt : idx.val < n then decide (⟨idx.val, hlt⟩ ∈ K)
    else
      let rem := idx.val - n
      let u := rem / (k + 1)
      let c := rem % (k + 1)
      decide (c ≤ prefCnt u)
  have hxQ : ∀ u : Fin n, x (qSlot n k u) = decide (u ∈ K) := by
    intro u; dsimp only [x, qSlot]; simp only [u.isLt, ↓reduceDIte, Fin.eta]
  have hxCnt : ∀ (u : Fin (n + 1)) (c : Fin (k + 1)),
      x (cntSlot n k u c) = decide (c.val ≤ prefCnt u.val) := by
    intro u c; dsimp only [x, cntSlot]
    have hge : ¬ (n + u.val * (k + 1) + c.val < n) := by omega
    simp only [hge, ↓reduceDIte]
    have hrem : n + u.val * (k + 1) + c.val - n = c.val + (k + 1) * u.val := by
      rw [Nat.mul_comm]; omega
    rw [hrem, Nat.add_mul_div_left _ _ (Nat.succ_pos k), Nat.div_eq_of_lt c.isLt, Nat.zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt c.isLt]
  refine ⟨x, ?_⟩
  dsimp only [SplitCNF.evalA, unaryCCSplitCNF]
  rw [CNF.eval_eq_true_iff]
  intro cl hcl
  rcases List.mem_append.mp hcl with h123 | h4
  · rcases List.mem_append.mp h123 with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · obtain ⟨c, _, rfl⟩ := List.mem_map.mp h1
        have hp0 : prefCnt 0 = 0 := by
          dsimp only [prefCnt]; convert Finset.card_empty
          ext w; simp
        simp [Clause.eval, Lit.eval, uVarCnt, hxCnt, hp0]
      · obtain ⟨u, _, h2'⟩ := List.mem_flatMap.mp h2
        obtain ⟨c, _, h2''⟩ := List.mem_flatMap.mp h2'
        have hstep_card : prefCnt (u.val + 1) = prefCnt u.val + (if u ∈ K then 1 else 0) := by
          dsimp only [prefCnt]
          dcases huK : u ∈ K
          · simp only [huK, ↓reduceIte]
            have hsub : K.filter (fun w => w.val < u.val + 1) =
                insert u (K.filter fun w => w.val < u.val) := by
              ext w; simp only [Finset.mem_filter, Finset.mem_insert]
              refine ⟨fun ⟨hwK, hlt⟩ => ?_, fun h => ?_⟩
              · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with h1 | heq
                · exact Or.inr ⟨hwK, h1⟩
                · exact Or.inl (Fin.ext heq)
              · rcases h with rfl | ⟨hwK, h1⟩
                · exact ⟨huK, Nat.lt_succ_self _⟩
                · exact ⟨hwK, Nat.lt_succ_of_lt h1⟩
            have hnin : u ∉ K.filter (fun w => w.val < u.val) := by simp
            rw [hsub, Finset.card_insert_of_notMem hnin, Nat.add_comm]
          · simp only [huK, ↓reduceIte, Nat.add_zero]
            congr 1; ext w; simp only [Finset.mem_filter]
            refine ⟨fun ⟨hwK, hlt⟩ => ⟨hwK, ?_⟩, fun ⟨hwK, hlt⟩ => ⟨hwK, Nat.lt_succ_of_lt hlt⟩⟩
            rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with h1 | heq
            · exact h1
            · exact False.elim (huK (Fin.ext heq ▸ hwK))
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h2''
        rcases h2'' with rfl | rfl
        · simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Lit.eval,
            uVarCnt, splitAssign_varX, hxCnt]
          dcases hle1 : c.val + 1 ≤ prefCnt (u.val + 1)
          · have hle0 : c.val ≤ prefCnt u.val := by rw [hstep_card] at hle1; split_ifs at hle1 <;> omega
            simp [hle1, hle0]
          · simp [hle1]
        · simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Lit.eval,
            uVarCnt, uVarQ, splitAssign_varX, hxCnt, hxQ]
          dcases hle1 : c.val + 1 ≤ prefCnt (u.val + 1)
          · dcases huK : u ∈ K
            · simp [hle1, huK]
            · have hle_same : c.val + 1 ≤ prefCnt u.val := by simpa [hstep_card, huK] using hle1
              simp [hle1, hle_same]
          · simp [hle1]
    · obtain rfl := List.mem_singleton.mp h3
      have hpn : prefCnt n = k := by
        dsimp only [prefCnt]
        have hall : K.filter (fun w => w.val < n) = K := by ext w; simp [w.isLt]
        rw [hall, hK]
      simp [Clause.eval, Lit.eval, uVarCnt, hxCnt, hpn]
  · obtain ⟨u, _, h4'⟩ := List.mem_flatMap.mp h4
    obtain ⟨v, _, h4''⟩ := List.mem_flatMap.mp h4'
    dcases huv : u.val < v.val
    · simp only [huv, ↓reduceIte, List.mem_singleton] at h4''
      subst h4''
      simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Lit.eval,
        uVarQ, uVarEdge, splitAssign_varX, splitAssign_varZ, hxQ]
      dcases huK : u ∈ K
      · dcases hvK : v ∈ K
        · have hne : u ≠ v := fun h => by subst h; omega
          simp [huK, hvK, cliqueAssign_edgeVar, hne]
        · simp [huK, hvK]
      · simp [huK]
    · simp [huv] at h4''

/-- Every `(k - 1)`-coloring `col` satisfies `unaryCCSplitCNF.evalB` on `coloringAssign col`. -/
theorem unaryCC_evalB_of_coloring {n k : Nat} (col : Fin n → Fin (k - 1)) :
    ∃ y : Assignment (n * (k - 1)),
      (unaryCCSplitCNF n k).evalB y (coloringAssign col) = true := by
  let y : Assignment (n * (k - 1)) := fun idx =>
    if hc : k - 1 = 0 then false
    else
      let hpos : 0 < k - 1 := Nat.pos_of_ne_zero hc
      let uval := idx.val / (k - 1)
      let cval := idx.val % (k - 1)
      if hu : uval < n then decide ((col ⟨uval, hu⟩).val = cval) else false
  have hyCol : ∀ (u : Fin n) (c : Fin (k - 1)),
      y (colorSlotVar n k u c) = decide (col u = c) := by
    intro u c
    have hc : k - 1 ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) c.isLt)
    have hpos : 0 < k - 1 := Nat.pos_of_ne_zero hc
    dsimp only [y, colorSlotVar]
    simp only [hc, ↓reduceDIte]
    have hdiv : (u.val * (k - 1) + c.val) / (k - 1) = u.val := by
      rw [Nat.mul_comm u.val (k - 1), Nat.mul_add_div hpos, Nat.div_eq_of_lt c.isLt, Nat.add_zero]
    have hmod : (u.val * (k - 1) + c.val) % (k - 1) = c.val := by
      rw [Nat.mul_comm u.val (k - 1), Nat.mul_add_mod, Nat.mod_eq_of_lt c.isLt]
    simp only [hdiv, hmod, u.isLt, ↓reduceDIte, Fin.eta]
    dcases heq : col u = c
    · simp [heq]
    · have hne : (col u).val ≠ c.val := fun h => heq (Fin.ext h)
      simp [heq, hne]
  refine ⟨y, ?_⟩
  dsimp only [SplitCNF.evalB, unaryCCSplitCNF]
  rw [CNF.eval_eq_true_iff]
  intro cl hcl
  rcases List.mem_append.mp hcl with h1 | h2
  · obtain ⟨u, _, rfl⟩ := List.mem_map.mp h1
    rw [Clause.eval_eq_true_iff]
    exact ⟨⟨uVarCol n k u (col u), true⟩,
      List.mem_map.mpr ⟨col u, List.mem_finRange _, rfl⟩,
      by simp [Lit.eval, uVarCol, splitAssign_varY, hyCol]⟩
  · obtain ⟨u, _, h2'⟩ := List.mem_flatMap.mp h2
    obtain ⟨v, _, h2''⟩ := List.mem_flatMap.mp h2'
    dcases huv : u.val < v.val
    · simp only [huv, ↓reduceIte] at h2''
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp h2''
      simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Lit.eval,
        uVarCol, uVarEdge, splitAssign_varY, splitAssign_varZ, hyCol]
      dcases hcu : col u = c
      · dcases hcv : col v = c
        · have heq : col u = col v := hcu.trans hcv.symm
          simp [hcu, hcv, coloringAssign, edgeSrc_edgeVar, edgeDst_edgeVar, heq]
        · simp [hcu, hcv]
      · simp [hcu]
    · simp [huv] at h2''

/-- **Exponential `OBDD(∧, ∃)` Lower Bound on `unaryCCSplitCNF` under Any `XBeforeY` Order:**
For every `t ≥ 8`, `n ≥ 256 * t ^ 8`, every variable order `π` satisfying `XBeforeY`, and every
`P : OBDDProjProof π (unaryCCSplitCNF n (t ^ 2 + 1)).toCNF`, `2 ^ (t / 4 - 1) ≤ P.totalSize`. -/
theorem unaryCC_obddProj_exp_lower_bound {t n : Nat} (ht8 : 8 ≤ t) (hn : 256 * t ^ 8 ≤ n)
    {π : Equiv.Perm (Fin (unaryCCTotalVars n (t ^ 2 + 1)))}
    (hXY : XBeforeY (unaryCC_nA n (t ^ 2 + 1)) (n * ((t ^ 2 + 1) - 1)) (n * n) π)
    (P : OBDDProjProof π (unaryCCSplitCNF n (t ^ 2 + 1)).toCNF) :
    2 ^ t ≤ 10 * (P.totalSize + 1) ^ 4 ∧ 2 ^ (t / 4 - 1) ≤ P.totalSize := by
  let k := t ^ 2 + 1
  let S := unaryCCSplitCNF n k
  obtain ⟨_, hsz, _, hA, hB⟩ := obddProj_monotone_feasible_interpolation hXY S
    (unaryCC_zPosOnlyInA n k) (Or.inl (unaryCC_zNegOnlyInB n k)) P
  let I := extractMonotoneOBDDInterpolant S P
  have hsep : SeparatesCliqueColoring n k I :=
    ⟨fun K hK => hA (cliqueAssign K) (unaryCC_evalA_of_clique hK),
     fun col => hB (coloringAssign col) (unaryCC_evalB_of_coloring col)⟩
  have hlow : 2 ^ t ≤ I.size := razborov_alon_boppana_exp_bound (by omega) hn hsep
  have h1 : 2 ^ t ≤ 10 * (P.totalSize + 1) ^ 4 := Nat.le_trans hlow hsz
  refine ⟨h1, ?_⟩
  dcases hlt : P.totalSize < 2 ^ (t / 4 - 1)
  · exfalso
    have hle_pow : P.totalSize + 1 ≤ 2 ^ (t / 4 - 1) := Nat.succ_le_of_lt hlt
    have hp4 : (P.totalSize + 1) ^ 4 ≤ 2 ^ (4 * (t / 4 - 1)) := by
      calc (P.totalSize + 1) ^ 4 ≤ (2 ^ (t / 4 - 1)) ^ 4 := Nat.pow_le_pow_left hle_pow 4
        _ = 2 ^ ((t / 4 - 1) * 4) := (Nat.pow_mul 2 (t / 4 - 1) 4).symm
        _ = 2 ^ (4 * (t / 4 - 1)) := by rw [Nat.mul_comm]
    have h16 : 10 * (P.totalSize + 1) ^ 4 < 16 * 2 ^ (4 * (t / 4 - 1)) := by
      have hpos : 1 ≤ 2 ^ (4 * (t / 4 - 1)) := Nat.pow_pos (by omega)
      have := Nat.mul_le_mul_left 10 hp4
      omega
    have h16_eq : 16 * 2 ^ (4 * (t / 4 - 1)) = 2 ^ (4 * (t / 4)) := by
      have hexp : 4 * (t / 4) = 4 * (t / 4 - 1) + 4 := by omega
      rw [hexp, Nat.pow_add, Nat.mul_comm]
    have hpow_le : 2 ^ (4 * (t / 4)) ≤ 2 ^ t :=
      Nat.pow_le_pow_right (by omega) (Nat.mul_div_le t 4)
    omega
  · exact Nat.le_of_not_lt hlt

/-! ### Sub-block 3B.2: Compositional `OBDD(∧)` Subproofs & Polynomial Refutation in `vertexOrder` -/

private abbrev getOpt {α : Type} (xs : List α) (i : Nat) : Option α := xs[i]?

/-- Shift step-reference indices inside an `OBDDConjStep` by offset `off`. -/
def shiftConjStep {N : Nat} (off : Nat) : OBDDConjStep N → OBDDConjStep N
  | .axiomClause c D => .axiomClause c D
  | .conjImplies i j D => .conjImplies (off + i) (off + j) D

/-- `shiftConjStep` preserves the derived `OBDD` of every step. -/
@[simp] theorem shiftConjStep_obdd {N : Nat} (off : Nat) (s : OBDDConjStep N) :
    (shiftConjStep off s).obdd = s.obdd := by
  cases s <;> rfl

/-- Concatenation law for `obddConjStepsValid`. -/
theorem obddConjStepsValid_append {N : Nat} (π : Equiv.Perm (Fin N)) (cnf : CNF N)
    (s₁ s₂ : List (OBDDConjStep N)) (prev : List (OBDD N)) :
    obddConjStepsValid π cnf prev (s₁ ++ s₂) =
      (obddConjStepsValid π cnf prev s₁ &&
        obddConjStepsValid π cnf (prev ++ s₁.map OBDDConjStep.obdd) s₂) := by
  induction s₁ generalizing prev with
  | nil => simp [obddConjStepsValid]
  | cons s s₁ ih =>
      simp only [List.cons_append, List.map_cons, obddConjStepsValid, ih, Bool.and_assoc]
      congr 2; simp [List.append_assoc]

/-- Shifting step indices allows relocating a valid `OBDD(∧)` derivation behind any prefix `prev₁`. -/
theorem obddConjStepsValid_shift {N : Nat} (π : Equiv.Perm (Fin N)) (cnf : CNF N)
    (ss : List (OBDDConjStep N)) (prev₁ prev₂ : List (OBDD N))
    (hv : obddConjStepsValid π cnf prev₂ ss = true) :
    obddConjStepsValid π cnf (prev₁ ++ prev₂) (ss.map (shiftConjStep prev₁.length)) = true := by
  induction ss generalizing prev₂ with
  | nil => rfl
  | cons s ss ih =>
      simp only [obddConjStepsValid, Bool.and_eq_true] at hv
      simp only [List.map_cons, obddConjStepsValid, Bool.and_eq_true, shiftConjStep_obdd]
      refine ⟨?_, ?_⟩
      · cases s with
        | axiomClause c D => exact hv.1
        | conjImplies i j D =>
            dsimp only [shiftConjStep, OBDDConjStep.isValid] at hv ⊢
            rcases hi : prev₂[i]? with _ | D₁
            · rw [hi] at hv; cases hv.1
            · rcases hj : prev₂[j]? with _ | D₂
              · rw [hi, hj] at hv; cases hv.1
              · rw [hi, hj] at hv
                have hi' : getOpt (prev₁ ++ prev₂) (prev₁.length + i) = some D₁ := by
                  dsimp only [getOpt]
                  rw [List.getElem?_append_right (Nat.le_add_right _ _),
                    Nat.add_sub_cancel_left, hi]
                have hj' : getOpt (prev₁ ++ prev₂) (prev₁.length + j) = some D₂ := by
                  dsimp only [getOpt]
                  rw [List.getElem?_append_right (Nat.le_add_right _ _),
                    Nat.add_sub_cancel_left, hj]
                change (match getOpt (prev₁ ++ prev₂) (prev₁.length + i),
                    getOpt (prev₁ ++ prev₂) (prev₁.length + j) with
                  | some D₁, some D₂ => WellOrderedOBDD π D && obddImpliesPair π D₁ D₂ D
                  | _, _ => false) = true
                rw [hi', hj']; exact hv.1
      · have happ : (prev₁ ++ prev₂) ++ [s.obdd] = prev₁ ++ (prev₂ ++ [s.obdd]) :=
          List.append_assoc _ _ _
        rw [happ]; exact ih (prev₂ ++ [s.obdd]) hv.2

/-- Compositional single-use `OBDD(∧)` derivation of target OBDD `D` from `cnf` under order `π`. -/
structure ConjSubproof {N : Nat} (π : Equiv.Perm (Fin N)) (cnf : CNF N) (D : OBDD N) where
  steps : List (OBDDConjStep N)
  nonempty : steps ≠ []
  valid : obddConjStepsValid π cnf [] steps = true
  last_eq : (steps.getLast nonempty).obdd = D
  ord_ok : WellOrderedOBDD π D = true

/-- Total OBDD node count of a `ConjSubproof`. -/
def ConjSubproof.totalSize {N : Nat} {π : Equiv.Perm (Fin N)} {cnf : CNF N} {D : OBDD N}
    (P : ConjSubproof π cnf D) : Nat :=
  P.steps.foldl (fun acc s => acc + s.obdd.size) 0

/-- Looking up the final line index of `P.steps` yields `some D`. -/
theorem conjSubproof_last_lookup {N : Nat} {π : Equiv.Perm (Fin N)} {cnf : CNF N}
    {D : OBDD N} (P : ConjSubproof π cnf D) :
    let obdds := P.steps.map OBDDConjStep.obdd
    obdds[P.steps.length - 1]? = some D := by
  dsimp only
  have hpos : 0 < P.steps.length := List.length_pos_of_ne_nil P.nonempty
  rw [List.getElem?_map, List.getElem?_eq_getElem (by omega),
    ← List.getLast_eq_getElem P.nonempty]
  exact congrArg some P.last_eq

/-- Introduce a single-step `ConjSubproof` of `D` implied by a clause `c ∈ cnf`. -/
def ConjSubproof.ofAxiom {N : Nat} {π : Equiv.Perm (Fin N)} {cnf : CNF N}
    {c : Clause N} (hc : c ∈ cnf) {D : OBDD N} (hD : WellOrderedOBDD π D = true)
    (himp : ∀ x : Assignment N, c.eval x = true → evalOBDD D x = true) :
    ConjSubproof π cnf D where
  steps := [.axiomClause c D]
  nonempty := List.cons_ne_nil _ _
  valid := by
    simp only [obddConjStepsValid, OBDDConjStep.isValid, Bool.and_true, Bool.and_eq_true,
      decide_eq_true_eq]
    refine ⟨⟨hc, hD⟩, ?_⟩
    rw [(obddImplies_iff (wellOrdered_clauseOBDD π c) hD).2]
    intro x hx; rw [evalOBDD_clauseOBDD] at hx; exact himp x hx
  last_eq := rfl
  ord_ok := hD

/-- Total OBDD size of `ConjSubproof.ofAxiom`. -/
@[simp] theorem ConjSubproof.ofAxiom_size {N : Nat} {π : Equiv.Perm (Fin N)} {cnf : CNF N}
    {c : Clause N} (hc : c ∈ cnf) {D : OBDD N} (hD : WellOrderedOBDD π D = true)
    (himp : ∀ x, c.eval x = true → evalOBDD D x = true) :
    (ConjSubproof.ofAxiom hc hD himp).totalSize = D.size := by
  simp [ConjSubproof.totalSize, ConjSubproof.ofAxiom, OBDDConjStep.obdd]

/-- Weaken a `ConjSubproof` of `D₁` to any semantically implied well-ordered `D₂`. -/
def ConjSubproof.weaken {N : Nat} {π : Equiv.Perm (Fin N)} {cnf : CNF N}
    {D₁ D₂ : OBDD N} (P₁ : ConjSubproof π cnf D₁) (hD₂ : WellOrderedOBDD π D₂ = true)
    (himp : ∀ x : Assignment N, evalOBDD D₁ x = true → evalOBDD D₂ x = true) :
    ConjSubproof π cnf D₂ :=
  let sLast : OBDDConjStep N := .conjImplies (P₁.steps.length - 1) (P₁.steps.length - 1) D₂
  { steps := P₁.steps ++ [sLast]
    nonempty := by simp
    valid := by
      rw [obddConjStepsValid_append, P₁.valid, Bool.true_and]
      simp only [List.nil_append, obddConjStepsValid, Bool.and_true, sLast, OBDDConjStep.isValid]
      change (match getOpt (P₁.steps.map OBDDConjStep.obdd) (P₁.steps.length - 1),
          getOpt (P₁.steps.map OBDDConjStep.obdd) (P₁.steps.length - 1) with
        | some D₁, some D₂_1 => WellOrderedOBDD π D₂ && obddImpliesPair π D₁ D₂_1 D₂
        | _, _ => false) = true
      have hlast : getOpt (P₁.steps.map OBDDConjStep.obdd) (P₁.steps.length - 1) = some D₁ :=
        conjSubproof_last_lookup P₁
      rw [hlast]
      simp only [hD₂, Bool.true_and]
      rw [(obddImpliesPair_iff P₁.ord_ok P₁.ord_ok hD₂).2]
      exact fun x hx _ => himp x hx
    last_eq := by simp [sLast, OBDDConjStep.obdd]
    ord_ok := hD₂ }

/-- Total OBDD size of `ConjSubproof.weaken`. -/
@[simp] theorem ConjSubproof.weaken_size {N : Nat} {π : Equiv.Perm (Fin N)} {cnf : CNF N}
    {D₁ D₂ : OBDD N} (P₁ : ConjSubproof π cnf D₁) (hD₂ : WellOrderedOBDD π D₂ = true)
    (himp : ∀ x, evalOBDD D₁ x = true → evalOBDD D₂ x = true) :
    (P₁.weaken hD₂ himp).totalSize = P₁.totalSize + D₂.size := by
  dsimp only [ConjSubproof.totalSize, ConjSubproof.weaken]
  rw [foldl_size_append]; simp [OBDDConjStep.obdd]

/-- Combine two `ConjSubproof`s of `D₁` and `D₂` into a `ConjSubproof` of any implied `D₃`. -/
def ConjSubproof.combine {N : Nat} {π : Equiv.Perm (Fin N)} {cnf : CNF N}
    {D₁ D₂ D₃ : OBDD N} (P₁ : ConjSubproof π cnf D₁) (P₂ : ConjSubproof π cnf D₂)
    (hD₃ : WellOrderedOBDD π D₃ = true)
    (himp : ∀ x : Assignment N, evalOBDD D₁ x = true → evalOBDD D₂ x = true → evalOBDD D₃ x = true) :
    ConjSubproof π cnf D₃ :=
  let s₂ := P₂.steps.map (shiftConjStep P₁.steps.length)
  let sLast : OBDDConjStep N :=
    .conjImplies (P₁.steps.length - 1) (P₁.steps.length + P₂.steps.length - 1) D₃
  { steps := P₁.steps ++ s₂ ++ [sLast]
    nonempty := by simp
    valid := by
      rw [obddConjStepsValid_append, obddConjStepsValid_append, P₁.valid, Bool.true_and]
      have hv₂ : obddConjStepsValid π cnf ([] ++ P₁.steps.map OBDDConjStep.obdd) s₂ = true := by
        have h := obddConjStepsValid_shift π cnf P₂.steps (P₁.steps.map OBDDConjStep.obdd) [] P₂.valid
        simpa [s₂] using h
      rw [hv₂, Bool.true_and]
      simp only [List.nil_append, obddConjStepsValid, Bool.and_true, sLast, OBDDConjStep.isValid]
      have hmap_s₂ : s₂.map OBDDConjStep.obdd = P₂.steps.map OBDDConjStep.obdd := by
        dsimp only [s₂]; rw [List.map_map]; congr 1; funext s; exact shiftConjStep_obdd _ s
      have hl₁ : getOpt (P₁.steps.map OBDDConjStep.obdd ++ s₂.map OBDDConjStep.obdd)
          (P₁.steps.length - 1) = some D₁ := by
        dsimp only [getOpt]
        have hpos₁ : 0 < P₁.steps.length := List.length_pos_of_ne_nil P₁.nonempty
        rw [List.getElem?_append_left (by simp; omega)]
        exact conjSubproof_last_lookup P₁
      have hl₂ : getOpt (P₁.steps.map OBDDConjStep.obdd ++ s₂.map OBDDConjStep.obdd)
          (P₁.steps.length + P₂.steps.length - 1) = some D₂ := by
        dsimp only [getOpt]
        have hpos₂ : 0 < P₂.steps.length := List.length_pos_of_ne_nil P₂.nonempty
        rw [hmap_s₂, List.getElem?_append_right (by simp; omega)]
        have hsub : P₁.steps.length + P₂.steps.length - 1 -
            (P₁.steps.map OBDDConjStep.obdd).length = P₂.steps.length - 1 := by simp; omega
        rw [hsub]; exact conjSubproof_last_lookup P₂
      rw [List.map_append]
      change (match getOpt (P₁.steps.map OBDDConjStep.obdd ++ s₂.map OBDDConjStep.obdd)
            (P₁.steps.length - 1),
          getOpt (P₁.steps.map OBDDConjStep.obdd ++ s₂.map OBDDConjStep.obdd)
            (P₁.steps.length + P₂.steps.length - 1) with
        | some D₁, some D₂ => WellOrderedOBDD π D₃ && obddImpliesPair π D₁ D₂ D₃
        | _, _ => false) = true
      rw [hl₁, hl₂]; simp only [hD₃, Bool.true_and]
      rw [(obddImpliesPair_iff P₁.ord_ok P₂.ord_ok hD₃).2]
      exact himp
    last_eq := by simp [sLast, OBDDConjStep.obdd]
    ord_ok := hD₃ }

/-- Total OBDD size of `ConjSubproof.combine`. -/
@[simp] theorem ConjSubproof.combine_size {N : Nat} {π : Equiv.Perm (Fin N)} {cnf : CNF N}
    {D₁ D₂ D₃ : OBDD N} (P₁ : ConjSubproof π cnf D₁) (P₂ : ConjSubproof π cnf D₂)
    (hD₃ : WellOrderedOBDD π D₃ = true)
    (himp : ∀ x, evalOBDD D₁ x = true → evalOBDD D₂ x = true → evalOBDD D₃ x = true) :
    (P₁.combine P₂ hD₃ himp).totalSize = P₁.totalSize + P₂.totalSize + D₃.size := by
  dsimp only [ConjSubproof.totalSize, ConjSubproof.combine]
  rw [foldl_size_append, foldl_size_append, foldl_size_map]
  have hf : (P₂.steps.foldl (fun acc x => acc + (shiftConjStep P₁.steps.length x).obdd.size) 0) =
      P₂.steps.foldl (fun acc x => acc + x.obdd.size) 0 := by
    congr 1; funext acc x; rw [shiftConjStep_obdd]
  dsimp only [OBDDConjStep.obdd] at hf
  simp only [List.foldl_cons, List.foldl_nil, OBDDConjStep.obdd, Nat.zero_add, hf]

private def ConjSubproof.toProof {N : Nat} {π : Equiv.Perm (Fin N)} {cnf : CNF N}
    (P : ConjSubproof π cnf (OBDD.falseConst N)) : OBDDConjProof π cnf where
  steps := P.steps
  valid := P.valid
  nonempty := P.nonempty
  last_false := P.last_eq

private def vertexOrderTo (n k : Nat) (hk : 2 ≤ k) (r : Fin (unaryCCTotalVars n k)) :
    Fin (unaryCCTotalVars n k) :=
  have hnk_eq : n + n * (k - 1) = n * k := by
    calc n + n * (k - 1) = n * 1 + n * (k - 1) := by rw [Nat.mul_one]
      _ = n * (1 + (k - 1)) := (Nat.mul_add n 1 (k - 1)).symm
      _ = n * k := by congr 1; omega
  if hr1 : r.val < n * k then
    let u : Fin n := ⟨r.val / k, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hr1)⟩
    if r.val % k = 0 then uVarQ n k u
    else uVarCol n k u ⟨r.val % k - 1, by have := Nat.mod_lt r.val (by omega : 0 < k); omega⟩
  else if hr2 : r.val < n * k + (n + 1) * (k + 1) then
    ⟨n + (r.val - n * k), by dsimp [unaryCCTotalVars, unaryCC_nA]; omega⟩
  else
    ⟨r.val, r.isLt⟩

/-- Vertex-interleaved variable order `vertexOrder n k hk` (`2 ≤ k`) on `Fin (unaryCCTotalVars n k)`:
places `q_u, col_{u, 0}, ..., col_{u, k-2}` in `[u * k, (u + 1) * k)` for `u < n`, followed by
`cnt` in `[n * k, n * k + (n + 1) * (k + 1))` and `z` in the remaining positions. -/
def vertexOrder (n k : Nat) (hk : 2 ≤ k) : Equiv.Perm (Fin (unaryCCTotalVars n k)) where
  toFun := vertexOrderTo n k hk
  invFun w :=
    have hnk_eq : n + n * (k - 1) = n * k := by
      calc n + n * (k - 1) = n * 1 + n * (k - 1) := by rw [Nat.mul_one]
        _ = n * (1 + (k - 1)) := (Nat.mul_add n 1 (k - 1)).symm
        _ = n * k := by congr 1; omega
    if hw1 : w.val < n then
      ⟨w.val * k, by
        have hlt : w.val * k < n * k := Nat.mul_lt_mul_of_pos_right hw1 (by omega)
        dsimp [unaryCCTotalVars, unaryCC_nA]; omega⟩
    else if hw2 : w.val < unaryCC_nA n k then
      ⟨n * k + (w.val - n), by dsimp [unaryCCTotalVars, unaryCC_nA] at hw2 ⊢; omega⟩
    else if hw3 : w.val < unaryCC_nA n k + n * (k - 1) then
      let idx := w.val - unaryCC_nA n k
      let u := idx / (k - 1)
      let c := idx % (k - 1)
      ⟨u * k + (c + 1), by
        have hidx : idx < (k - 1) * n := by rw [Nat.mul_comm]; omega
        have hu : u < n := Nat.div_lt_of_lt_mul hidx
        have hc : c < k - 1 := Nat.mod_lt idx (by omega)
        have hmul : (u + 1) * k ≤ n * k := Nat.mul_le_mul_right k (Nat.succ_le_of_lt hu)
        have hlt_nk : u * k + (c + 1) < n * k := by rw [Nat.succ_mul] at hmul; omega
        dsimp [unaryCCTotalVars, unaryCC_nA]; omega⟩
    else
      ⟨w.val, w.isLt⟩
  left_inv r := by
    have hnk_eq : n + n * (k - 1) = n * k := by
      calc n + n * (k - 1) = n * 1 + n * (k - 1) := by rw [Nat.mul_one]
        _ = n * (1 + (k - 1)) := (Nat.mul_add n 1 (k - 1)).symm
        _ = n * k := by congr 1; omega
    apply Fin.ext; dsimp only [vertexOrderTo]
    dcases hr1 : r.val < n * k
    · simp only [hr1, ↓reduceDIte]
      have hu_lt : r.val / k < n := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hr1)
      dcases hrem : r.val % k = 0
      · simp only [hrem, ↓reduceIte, uVarQ, splitVarX, qSlot, hu_lt, ↓reduceDIte]
        have hdiv := Nat.div_add_mod r.val k
        rw [hrem, Nat.add_zero, Nat.mul_comm] at hdiv; exact hdiv
      · simp only [hrem, ↓reduceIte, uVarCol, splitVarY, colorSlotVar]
        have hnot1 : ¬ (unaryCC_nA n k + (r.val / k * (k - 1) + (r.val % k - 1)) < n) := by
          dsimp [unaryCC_nA]; omega
        have hnot2 : ¬ (unaryCC_nA n k + (r.val / k * (k - 1) + (r.val % k - 1)) < unaryCC_nA n k) := by omega
        have hlt_rem : r.val % k < k := Nat.mod_lt r.val (by omega)
        have hlt3 : unaryCC_nA n k + (r.val / k * (k - 1) + (r.val % k - 1)) <
            unaryCC_nA n k + n * (k - 1) := by
          have hm : (r.val / k + 1) * (k - 1) ≤ n * (k - 1) :=
            Nat.mul_le_mul_right (k - 1) (Nat.succ_le_of_lt hu_lt)
          rw [Nat.succ_mul] at hm; omega
        simp only [hnot1, hnot2, hlt3, ↓reduceDIte, Nat.add_sub_cancel_left]
        have hidx_eq : r.val / k * (k - 1) + (r.val % k - 1) =
            (r.val % k - 1) + (k - 1) * (r.val / k) := by rw [Nat.mul_comm, Nat.add_comm]
        rw [hidx_eq, Nat.add_mul_div_left _ _ (by omega : 0 < k - 1),
          Nat.div_eq_of_lt (by omega : r.val % k - 1 < k - 1), Nat.zero_add,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : r.val % k - 1 < k - 1)]
        have hdiv := Nat.div_add_mod r.val k
        rw [Nat.mul_comm] at hdiv; omega
    · simp only [hr1, ↓reduceDIte]
      dcases hr2 : r.val < n * k + (n + 1) * (k + 1)
      · simp only [hr2, ↓reduceDIte]
        have hnot1 : ¬ (n + (r.val - n * k) < n) := by omega
        have hlt2 : n + (r.val - n * k) < unaryCC_nA n k := by dsimp [unaryCC_nA]; omega
        simp only [hnot1, hlt2, ↓reduceDIte]; omega
      · simp only [hr2, ↓reduceDIte]
        have hge : unaryCC_nA n k + n * (k - 1) ≤ r.val := by dsimp [unaryCC_nA]; omega
        have h1 : ¬ (r.val < n) := by omega
        have h2 : ¬ (r.val < unaryCC_nA n k) := by omega
        have h3 : ¬ (r.val < unaryCC_nA n k + n * (k - 1)) := by omega
        simp [h1, h2, h3]
  right_inv w := by
    have hnk_eq : n + n * (k - 1) = n * k := by
      calc n + n * (k - 1) = n * 1 + n * (k - 1) := by rw [Nat.mul_one]
        _ = n * (1 + (k - 1)) := (Nat.mul_add n 1 (k - 1)).symm
        _ = n * k := by congr 1; omega
    apply Fin.ext; dsimp only
    dcases hw1 : w.val < n
    · simp only [hw1, ↓reduceDIte, vertexOrderTo]
      have hlt : w.val * k < n * k := Nat.mul_lt_mul_of_pos_right hw1 (by omega)
      have hmod : w.val * k % k = 0 := Nat.mul_mod_left w.val k
      have hdiv : w.val * k / k = w.val := Nat.mul_div_cancel w.val (by omega)
      simp [hlt, hmod, uVarQ, splitVarX, qSlot, hdiv]
    · simp only [hw1, ↓reduceDIte]
      dcases hw2 : w.val < unaryCC_nA n k
      · simp only [hw2, ↓reduceDIte, vertexOrderTo]
        have hnlt : ¬ (n * k + (w.val - n) < n * k) := by omega
        have hlt2 : n * k + (w.val - n) < n * k + (n + 1) * (k + 1) := by
          dsimp [unaryCC_nA] at hw2; omega
        simp only [hnlt, hlt2, ↓reduceDIte]; omega
      · simp only [hw2, ↓reduceDIte]
        dcases hw3 : w.val < unaryCC_nA n k + n * (k - 1)
        · simp only [hw3, ↓reduceDIte]
          set idx := w.val - unaryCC_nA n k
          have hidx : idx < (k - 1) * n := by rw [Nat.mul_comm]; omega
          have hu : idx / (k - 1) < n := Nat.div_lt_of_lt_mul hidx
          have hc : idx % (k - 1) < k - 1 := Nat.mod_lt idx (by omega)
          have hmul : (idx / (k - 1) + 1) * k ≤ n * k :=
            Nat.mul_le_mul_right k (Nat.succ_le_of_lt hu)
          have hlt_nk : idx / (k - 1) * k + (idx % (k - 1) + 1) < n * k := by
            rw [Nat.succ_mul] at hmul; omega
          have heq_r : idx / (k - 1) * k + (idx % (k - 1) + 1) =
              (idx % (k - 1) + 1) + k * (idx / (k - 1)) := by rw [Nat.mul_comm, Nat.add_comm]
          have hmod_r : (idx / (k - 1) * k + (idx % (k - 1) + 1)) % k = idx % (k - 1) + 1 := by
            rw [heq_r, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
          have hdiv_r : (idx / (k - 1) * k + (idx % (k - 1) + 1)) / k = idx / (k - 1) := by
            rw [heq_r, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
          have hne0 : (idx / (k - 1) * k + (idx % (k - 1) + 1)) % k ≠ 0 := by rw [hmod_r]; omega
          have hdm := Nat.div_add_mod idx (k - 1)
          have hlt_w : idx / (k - 1) * k + (idx % (k - 1) + 1) < unaryCCTotalVars n k := by
            dsimp [unaryCCTotalVars, unaryCC_nA]; omega
          dsimp only [vertexOrderTo]
          rw [dite_eq_left_of_eq_true (eq_true hlt_nk)]
          dsimp only [idx] at hne0 hdiv_r hmod_r hdm
          simp only [hne0, ↓reduceIte, uVarCol, splitVarY, colorSlotVar]
          rw [hdiv_r, hmod_r]
          rw [Nat.mul_comm] at hdm
          omega
        · simp only [hw3, ↓reduceDIte, vertexOrderTo]
          have hge : n * k + (n + 1) * (k + 1) ≤ w.val := by dsimp [unaryCC_nA] at hw3; omega
          have h1 : ¬ (w.val < n * k) := by omega
          have h2 : ¬ (w.val < n * k + (n + 1) * (k + 1)) := by omega
          simp [h1, h2]

private theorem vertexOrder_q (n k : Nat) (hk : 2 ≤ k) (u : Fin n)
    (hr : u.val * k < unaryCCTotalVars n k) :
    vertexOrder n k hk ⟨u.val * k, hr⟩ = uVarQ n k u := by
  have hlt : u.val * k < n * k := Nat.mul_lt_mul_of_pos_right u.isLt (by omega)
  have hmod : u.val * k % k = 0 := Nat.mul_mod_left u.val k
  have hdiv : u.val * k / k = u.val := Nat.mul_div_cancel u.val (by omega)
  simp only [vertexOrder, vertexOrderTo, Equiv.coe_fn_mk, hlt, ↓reduceDIte, hmod, ↓reduceIte]
  congr 1; exact Fin.ext hdiv

private theorem vertexOrder_col (n k : Nat) (hk : 2 ≤ k) (u : Fin n) (c : Fin (k - 1))
    (hr : u.val * k + (c.val + 1) < unaryCCTotalVars n k) :
    vertexOrder n k hk ⟨u.val * k + (c.val + 1), hr⟩ = uVarCol n k u c := by
  have hmul : (u.val + 1) * k ≤ n * k := Nat.mul_le_mul_right k (Nat.succ_le_of_lt u.isLt)
  have hlt : u.val * k + (c.val + 1) < n * k := by rw [Nat.succ_mul] at hmul; omega
  have heq : u.val * k + (c.val + 1) = (c.val + 1) + k * u.val := by rw [Nat.mul_comm, Nat.add_comm]
  have hmod : (u.val * k + (c.val + 1)) % k = c.val + 1 := by
    rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hdiv : (u.val * k + (c.val + 1)) / k = u.val := by
    rw [heq, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
  have hne0 : (u.val * k + (c.val + 1)) % k ≠ 0 := by rw [hmod]; omega
  simp only [vertexOrder, vertexOrderTo, Equiv.coe_fn_mk, hlt, ↓reduceDIte, hne0, ↓reduceIte]
  congr 1
  · exact Fin.ext hdiv
  · apply Fin.ext; dsimp only; rw [hmod]; omega

private theorem vertexOrder_cnt (n k : Nat) (hk : 2 ≤ k) (u : Fin (n + 1)) (c : Fin (k + 1))
    (hr : n * k + (u.val * (k + 1) + c.val) < unaryCCTotalVars n k) :
    vertexOrder n k hk ⟨n * k + (u.val * (k + 1) + c.val), hr⟩ = uVarCnt n k u c := by
  have hnlt : ¬ (n * k + (u.val * (k + 1) + c.val) < n * k) := by omega
  have hmul : (u.val + 1) * (k + 1) ≤ (n + 1) * (k + 1) :=
    Nat.mul_le_mul_right (k + 1) (Nat.succ_le_of_lt u.isLt)
  have hlt2 : n * k + (u.val * (k + 1) + c.val) < n * k + (n + 1) * (k + 1) := by
    rw [Nat.succ_mul] at hmul; omega
  simp only [vertexOrder, vertexOrderTo, Equiv.coe_fn_mk, hnlt, hlt2, ↓reduceDIte]
  apply Fin.ext; dsimp [uVarCnt, splitVarX, cntSlot]; omega

private def packVS {S : Nat} (st : Fin S) (q ok rej : Bool) : Fin (8 * S) :=
  ⟨8 * st.val + ((if q then 4 else 0) + (if ok then 2 else 0) + (if rej then 1 else 0)), by
    have hb : (if q then 4 else 0) + (if ok then 2 else 0) + (if rej then 1 else 0) ≤ 7 := by
      cases q <;> cases ok <;> cases rej <;> decide
    omega⟩

private def unpackVS {S : Nat} (_hS : 0 < S) (z : Fin (8 * S)) : Fin S × Bool × Bool × Bool :=
  (⟨z.val / 8, Nat.div_lt_of_lt_mul z.isLt⟩,
   decide ((z.val % 8) / 4 = 1),
   decide ((z.val % 4) / 2 = 1),
   decide (z.val % 2 = 1))

private theorem unpackVS_packVS_simp {S : Nat} (hS : 0 < S) (st : Fin S) (q ok rej : Bool) :
    unpackVS hS (packVS st q ok rej) = (st, q, ok, rej) := by
  dsimp only [unpackVS, packVS]
  set bits := (if q then 4 else 0) + (if ok then 2 else 0) + (if rej then 1 else 0)
  have hb : bits ≤ 7 := by dsimp [bits]; cases q <;> cases ok <;> cases rej <;> decide
  have h1 : (8 * st.val + bits) / 8 = st.val := by
    have hs8 : 8 * st.val = st.val * 8 := Nat.mul_comm 8 st.val
    rw [hs8, Nat.add_comm, Nat.add_mul_div_right _ _ (by decide : 0 < 8),
      Nat.div_eq_of_lt (by omega), Nat.zero_add]
  have hm8 : (8 * st.val + bits) % 8 = bits := by
    have hs8 : 8 * st.val = st.val * 8 := Nat.mul_comm 8 st.val
    rw [hs8, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hm4 : (8 * st.val + bits) % 4 = bits % 4 := by
    have h4 : 8 * st.val = 4 * (2 * st.val) := by omega
    rw [h4, Nat.add_comm, Nat.add_mul_mod_self_left]
  have hm2 : (8 * st.val + bits) % 2 = bits % 2 := by
    have h2 : 8 * st.val = 2 * (4 * st.val) := by omega
    rw [h2, Nat.add_comm, Nat.add_mul_mod_self_left]
  have h2 : decide (bits / 4 = 1) = q := by
    dsimp [bits]; cases q <;> cases ok <;> cases rej <;> decide
  have h3 : decide ((bits % 4) / 2 = 1) = ok := by
    dsimp [bits]; cases q <;> cases ok <;> cases rej <;> decide
  have h4 : decide (bits % 2 = 1) = rej := by
    dsimp [bits]; cases q <;> cases ok <;> cases rej <;> decide
  rw [hm8, hm4, hm2, h2, h3, h4]
  congr 1; exact Fin.ext h1

private def vertexHit {n k : Nat} (initOk : Fin n → Bool) (useCol : Fin n → Fin (k - 1) → Bool)
    (x : Assignment (unaryCCTotalVars n k)) (u : Fin n) : Bool :=
  x (uVarQ n k u) && (initOk u || (List.finRange (k - 1)).any fun c => useCol u c && x (uVarCol n k u c))

private def vsStep {n k S : Nat} (hk : 2 ≤ k) (hS : 0 < S)
    (initOk : Fin n → Bool) (useCol : Fin n → Fin (k - 1) → Bool)
    (commitV : Fin n → Fin S → Bool → Fin S)
    (postReject : Nat → Fin S → Bool)
    (lvl : Fin (unaryCCTotalVars n k)) (z : Fin (8 * S)) (b : Bool) : Fin (8 * S) :=
  let d := unpackVS hS z
  let st := d.1
  let curQ := d.2.1
  let curOk := d.2.2.1
  let rej := d.2.2.2
  if hlvl : lvl.val < n * k then
    let u : Fin n := ⟨lvl.val / k, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlvl)⟩
    if lvl.val % k = 0 then
      packVS st b (initOk u) rej
    else
      let c : Fin (k - 1) := ⟨lvl.val % k - 1, by have := Nat.mod_lt lvl.val (by omega : 0 < k); omega⟩
      let ok' := curOk || (useCol u c && b)
      if lvl.val % k = k - 1 then
        packVS (commitV u st (curQ && ok')) false false rej
      else
        packVS st curQ ok' rej
  else
    packVS st false false (rej || (b && postReject lvl.val st))

private theorem vsStep_q_step {n k S : Nat} (hk : 2 ≤ k) (hS : 0 < S)
    (initOk : Fin n → Bool) (useCol : Fin n → Fin (k - 1) → Bool)
    (commitV : Fin n → Fin S → Bool → Fin S) (postReject : Nat → Fin S → Bool)
    (u : Fin n) (st : Fin S) (b : Bool) (hlvl_lt : u.val * k < unaryCCTotalVars n k) :
    vsStep hk hS initOk useCol commitV postReject ⟨u.val * k, hlvl_lt⟩
        (packVS st false false false) b =
      packVS st b (initOk u) false := by
  dsimp only [vsStep]
  rw [unpackVS_packVS_simp hS]
  have hlt : u.val * k < n * k := Nat.mul_lt_mul_of_pos_right u.isLt (by omega)
  have hmod : u.val * k % k = 0 := Nat.mul_mod_left u.val k
  have hdiv : u.val * k / k = u.val := Nat.mul_div_cancel u.val (by omega)
  simp only [hlt, ↓reduceDIte, hmod, ↓reduceIte]
  have hu : ∀ pf, (⟨(u.val * k) / k, pf⟩ : Fin n) = u := fun _ => Fin.ext hdiv
  rw [hu _]

private theorem vsStep_col_mid_step {n k S : Nat} (hk : 2 ≤ k) (hS : 0 < S)
    (initOk : Fin n → Bool) (useCol : Fin n → Fin (k - 1) → Bool)
    (commitV : Fin n → Fin S → Bool → Fin S) (postReject : Nat → Fin S → Bool)
    (u : Fin n) (c : Fin (k - 1)) (hc_lt : c.val < k - 2) (st : Fin S) (q curOk b : Bool)
    (hlvl_lt : u.val * k + (c.val + 1) < unaryCCTotalVars n k) :
    vsStep hk hS initOk useCol commitV postReject ⟨u.val * k + (c.val + 1), hlvl_lt⟩
        (packVS st q curOk false) b =
      packVS st q (curOk || (useCol u c && b)) false := by
  dsimp only [vsStep]
  rw [unpackVS_packVS_simp hS]
  have hlt : u.val * k + (c.val + 1) < n * k := by
    have : (u.val + 1) * k ≤ n * k := Nat.mul_le_mul_right k u.isLt
    rw [Nat.succ_mul] at this; omega
  have heq : u.val * k + (c.val + 1) = (c.val + 1) + k * u.val := by rw [Nat.mul_comm, Nat.add_comm]
  have hmod : (u.val * k + (c.val + 1)) % k = c.val + 1 := by
    rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hdiv : (u.val * k + (c.val + 1)) / k = u.val := by
    rw [heq, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
  have hne0 : (u.val * k + (c.val + 1)) % k ≠ 0 := by rw [hmod]; omega
  have hnek1 : (u.val * k + (c.val + 1)) % k ≠ k - 1 := by rw [hmod]; omega
  simp only [hlt, ↓reduceDIte, hne0, ↓reduceIte, hnek1]
  have hu : ∀ pf, (⟨(u.val * k + (c.val + 1)) / k, pf⟩ : Fin n) = u := fun _ => Fin.ext hdiv
  have hc : ∀ pf, (⟨(u.val * k + (c.val + 1)) % k - 1, pf⟩ : Fin (k - 1)) = c :=
    fun _ => Fin.ext (by dsimp only; rw [hmod]; omega)
  rw [hu _, hc _]

private theorem vsStep_col_last_step {n k S : Nat} (hk : 2 ≤ k) (hS : 0 < S)
    (initOk : Fin n → Bool) (useCol : Fin n → Fin (k - 1) → Bool)
    (commitV : Fin n → Fin S → Bool → Fin S) (postReject : Nat → Fin S → Bool)
    (u : Fin n) (st : Fin S) (q curOk b : Bool)
    (hlvl_lt : u.val * k + (k - 1) < unaryCCTotalVars n k) :
    vsStep hk hS initOk useCol commitV postReject ⟨u.val * k + (k - 1), hlvl_lt⟩
        (packVS st q curOk false) b =
      packVS (commitV u st (q && (curOk || (useCol u ⟨k - 2, by omega⟩ && b)))) false false false := by
  dsimp only [vsStep]
  rw [unpackVS_packVS_simp hS]
  have hlt : u.val * k + (k - 1) < n * k := by
    have : (u.val + 1) * k ≤ n * k := Nat.mul_le_mul_right k u.isLt
    rw [Nat.succ_mul] at this; omega
  have heq : u.val * k + (k - 1) = (k - 1) + k * u.val := by rw [Nat.mul_comm, Nat.add_comm]
  have hmod : (u.val * k + (k - 1)) % k = k - 1 := by
    rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hdiv : (u.val * k + (k - 1)) / k = u.val := by
    rw [heq, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
  have hne0 : (u.val * k + (k - 1)) % k ≠ 0 := by rw [hmod]; omega
  have hk1 : k - 1 ≠ 0 := by omega
  simp only [hlt, ↓reduceDIte, hne0, ↓reduceIte, hmod, hk1]
  have hu : ∀ pf, (⟨(u.val * k + (k - 1)) / k, pf⟩ : Fin n) = u := fun _ => Fin.ext hdiv
  have hc : ∀ pf, (⟨k - 1 - 1, pf⟩ : Fin (k - 1)) = ⟨k - 2, by omega⟩ :=
    fun _ => Fin.ext (by dsimp only; omega)
  rw [hu _, hc _]

private theorem vsStep_post_step {n k S : Nat} (hk : 2 ≤ k) (hS : 0 < S)
    (initOk : Fin n → Bool) (useCol : Fin n → Fin (k - 1) → Bool)
    (commitV : Fin n → Fin S → Bool → Fin S) (postReject : Nat → Fin S → Bool)
    (lvl : Fin (unaryCCTotalVars n k)) (hge : n * k ≤ lvl.val)
    (st : Fin S) (rej b : Bool) :
    vsStep hk hS initOk useCol commitV postReject lvl (packVS st false false rej) b =
      packVS st false false (rej || (b && postReject lvl.val st)) := by
  dsimp only [vsStep]
  rw [unpackVS_packVS_simp hS]
  have hn : ¬ (lvl.val < n * k) := Nat.not_lt.mpr hge
  simp only [hn, ↓reduceDIte]

private def vertexSummaryOBDD {n k S : Nat} (hk : 2 ≤ k) (hS : 0 < S) (s0 : Fin S)
    (initOk : Fin n → Bool) (useCol : Fin n → Fin (k - 1) → Bool)
    (commitV : Fin n → Fin S → Bool → Fin S)
    (postReject : Nat → Fin S → Bool) (acceptS : Fin S → Bool) : OBDD (unaryCCTotalVars n k) :=
  dfaToOBDD (vertexOrder n k hk) (8 * S) (by omega)
    (packVS s0 false false false)
    (fun z => let d := unpackVS hS z; (!d.2.2.2) && acceptS d.1)
    (vsStep hk hS initOk useCol commitV postReject)

private theorem vertexSummaryOBDD_spec {n k S : Nat} (hk : 2 ≤ k) (hS : 0 < S) (s0 : Fin S)
    (initOk : Fin n → Bool) (useCol : Fin n → Fin (k - 1) → Bool)
    (commitV : Fin n → Fin S → Bool → Fin S)
    (postReject : Nat → Fin S → Bool) (acceptS : Fin S → Bool) :
    let D := vertexSummaryOBDD hk hS s0 initOk useCol commitV postReject acceptS
    WellOrderedOBDD (vertexOrder n k hk) D = true ∧
    D.size = (unaryCCTotalVars n k + 1) * (8 * S) ∧
    ∀ x : Assignment (unaryCCTotalVars n k),
      let stFinal := (List.finRange n).foldl
        (fun st u => commitV u st (vertexHit initOk useCol x u)) s0
      (evalOBDD D x = true ↔
        acceptS stFinal = true ∧
        ∀ lvl : Fin (unaryCCTotalVars n k),
          n * k ≤ lvl.val → x (vertexOrder n k hk lvl) = true → postReject lvl.val stFinal = false) := by
  intro D
  let U := unaryCCTotalVars n k
  let ord := vertexOrder n k hk
  have hnk_le_U : n * k ≤ U := by
    have hnk_eq : n + n * (k - 1) = n * k := by
      calc n + n * (k - 1) = n * 1 + n * (k - 1) := by rw [Nat.mul_one]
        _ = n * (1 + (k - 1)) := (Nat.mul_add n 1 (k - 1)).symm
        _ = n * k := by congr 1; omega
    dsimp [U, unaryCCTotalVars, unaryCC_nA]; omega
  refine ⟨wellOrdered_dfaToOBDD _ _ _ _ _ _, dfaToOBDD_size _ _ _ _ _ _, fun x => ?_⟩
  dsimp only [D, vertexSummaryOBDD]
  rw [evalOBDD_dfaToOBDD]
  let stepF := fun z (lvl : Fin U) => vsStep hk hS initOk useCol commitV postReject lvl z (x (ord lvl))
  have hblock : ∀ (u : Fin n) (st : Fin S),
      (((List.finRange U).drop (u.val * k)).take k).foldl stepF (packVS st false false false) =
        packVS (commitV u st (vertexHit initOk useCol x u)) false false false := by
    intro u st
    have hum : (u.val + 1) * k ≤ n * k := Nat.mul_le_mul_right k (Nat.succ_le_of_lt u.isLt)
    have hum' : u.val * k + k ≤ n * k := by simpa [Nat.succ_mul] using hum
    have hu_end : u.val * k + k ≤ U := Nat.le_trans hum' hnk_le_U
    have hcol_acc : ∀ (j : Nat) (hj : j ≤ k - 2),
        (((List.finRange U).drop (u.val * k)).take (j + 1)).foldl stepF (packVS st false false false) =
          packVS st (x (uVarQ n k u))
            (initOk u || ((List.finRange (k - 1)).take j).any
              (fun c => useCol u c && x (uVarCol n k u c))) false := by
      intro j; induction j with
      | zero =>
          intro _
          have htk1 : ((List.finRange U).drop (u.val * k)).take 1 = [⟨u.val * k, by omega⟩] := by
            rw [List.take_succ_eq_append_getElem (by simp; omega)]; simp
          rw [htk1, List.foldl_cons, List.foldl_nil, List.take_zero, List.any_nil, Bool.or_false]
          dsimp only [stepF]
          rw [vertexOrder_q n k hk u (by omega)]
          exact vsStep_q_step hk hS initOk useCol commitV postReject u st _ (by omega)
      | succ j' ih =>
          intro hj
          have htk_s : ((List.finRange U).drop (u.val * k)).take (j' + 1 + 1) =
              ((List.finRange U).drop (u.val * k)).take (j' + 1) ++
                [⟨u.val * k + (j' + 1), by omega⟩] := by
            rw [List.take_succ_eq_append_getElem (by simp; omega)]; simp
          let cj : Fin (k - 1) := ⟨j', by omega⟩
          have htk_c : (List.finRange (k - 1)).take (j' + 1) =
              (List.finRange (k - 1)).take j' ++ [cj] := by
            rw [List.take_succ_eq_append_getElem (by simp; omega)]; simp [cj]
          rw [htk_s, List.foldl_append, ih (by omega), List.foldl_cons, List.foldl_nil,
            htk_c, List.any_append, List.any_cons, List.any_nil, Bool.or_false, ← Bool.or_assoc]
          dsimp only [stepF]
          have hcj_lvl : (⟨u.val * k + (j' + 1), by omega⟩ : Fin U) =
              ⟨u.val * k + (cj.val + 1), by omega⟩ := Fin.ext rfl
          rw [hcj_lvl, vertexOrder_col n k hk u cj (by omega)]
          exact vsStep_col_mid_step hk hS initOk useCol commitV postReject u cj
            (by dsimp [cj]; omega) st _ _ _ (by omega)
    let clast : Fin (k - 1) := ⟨k - 2, by omega⟩
    have hlast_split : ((List.finRange U).drop (u.val * k)).take k =
        ((List.finRange U).drop (u.val * k)).take (k - 2 + 1) ++
          [⟨u.val * k + (k - 1), by omega⟩] := by
      have hidx_len : k - 2 + 1 < ((List.finRange U).drop (u.val * k)).length := by
        simp only [List.length_drop, List.length_finRange]; omega
      have hk_take : ((List.finRange U).drop (u.val * k)).take k =
          ((List.finRange U).drop (u.val * k)).take ((k - 2 + 1) + 1) := by
        congr 1; omega
      rw [hk_take, List.take_succ_eq_append_getElem hidx_len]
      simp only [List.getElem_drop, List.getElem_finRange]
      congr 2; apply Fin.ext; simp only [Fin.val_cast]; omega
    have hc_full : (List.finRange (k - 1)).take (k - 2) ++ [clast] = List.finRange (k - 1) := by
      have h1 := List.take_succ_eq_append_getElem (l := List.finRange (k - 1)) (i := k - 2) (by simp; omega)
      have h2 : (List.finRange (k - 1)).take (k - 2 + 1) = List.finRange (k - 1) :=
        List.take_of_length_le (by simp; omega)
      rw [h2] at h1; simpa [clast] using h1.symm
    rw [hlast_split, List.foldl_append, hcol_acc (k - 2) (Nat.le_refl _), List.foldl_cons, List.foldl_nil]
    have hcl_lvl : (⟨u.val * k + (k - 1), by omega⟩ : Fin U) =
        ⟨u.val * k + (clast.val + 1), by omega⟩ := Fin.ext (by dsimp [clast]; omega)
    have hhit_eq : (x (uVarQ n k u) &&
        ((initOk u || ((List.finRange (k - 1)).take (k - 2)).any
          (fun c => useCol u c && x (uVarCol n k u c))) ||
          (useCol u clast && x (uVarCol n k u clast)))) = vertexHit initOk useCol x u := by
      conv_rhs =>
        dsimp only [vertexHit]
        rw [← hc_full, List.any_append, List.any_cons, List.any_nil, Bool.or_false]
      simp only [Bool.or_assoc]
    dsimp only [stepF]
    have hord_last : ord ⟨u.val * k + (k - 1), by omega⟩ = uVarCol n k u clast := by
      rw [hcl_lvl]; exact vertexOrder_col n k hk u clast (by omega)
    rw [hord_last, vsStep_col_last_step hk hS initOk useCol commitV postReject u st _ _ _ (by omega)]
    change packVS (commitV u st (x (uVarQ n k u) &&
        ((initOk u || ((List.finRange (k - 1)).take (k - 2)).any
          (fun c => useCol u c && x (uVarCol n k u c))) ||
          (useCol u clast && x (uVarCol n k u clast))))) false false false = _
    rw [hhit_eq]
  have hprefix : ∀ (m : Nat) (hm : m ≤ n),
      ((List.finRange U).take (m * k)).foldl stepF (packVS s0 false false false) =
        packVS (((List.finRange n).take m).foldl
          (fun st u => commitV u st (vertexHit initOk useCol x u)) s0) false false false := by
    intro m; induction m with
    | zero => intro _; simp
    | succ m' ih =>
        intro hm
        have hsplit_tk : (List.finRange U).take ((m' + 1) * k) =
            (List.finRange U).take (m' * k) ++ ((List.finRange U).drop (m' * k)).take k := by
          rw [Nat.succ_mul, List.take_add]
        have hsplit_n : (List.finRange n).take (m' + 1) =
            (List.finRange n).take m' ++ [⟨m', hm⟩] := by
          rw [List.take_succ_eq_append_getElem (by simp; omega)]; simp
        rw [hsplit_tk, hsplit_n, List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil,
          ih (Nat.le_of_lt hm), hblock ⟨m', hm⟩]
  let stFinal := (List.finRange n).foldl (fun st u => commitV u st (vertexHit initOk useCol x u)) s0
  have hpref_n : ((List.finRange U).take (n * k)).foldl stepF (packVS s0 false false false) =
      packVS stFinal false false false := by
    simpa [stFinal, List.take_of_length_le (by simp : (List.finRange n).length ≤ n)] using
      hprefix n (Nat.le_refl n)
  have hsuffix : ∀ (ls : List (Fin U)) (rej : Bool),
      (∀ lvl ∈ ls, n * k ≤ lvl.val) →
      ls.foldl stepF (packVS stFinal false false rej) =
        packVS stFinal false false (rej || ls.any (fun lvl => x (ord lvl) && postReject lvl.val stFinal)) := by
    intro ls; induction ls with
    | nil => intro rej _; simp
    | cons lvl ls ih =>
        intro rej hge
        have hstep : stepF (packVS stFinal false false rej) lvl =
            packVS stFinal false false (rej || (x (ord lvl) && postReject lvl.val stFinal)) :=
          vsStep_post_step hk hS initOk useCol commitV postReject lvl
            (hge lvl List.mem_cons_self) stFinal rej (x (ord lvl))
        rw [List.foldl_cons, hstep,
          ih _ (fun l hl => hge l (List.mem_cons_of_mem _ hl)), List.any_cons, Bool.or_assoc]
  have hfull_split : List.finRange U =
      (List.finRange U).take (n * k) ++ (List.finRange U).drop (n * k) :=
    (List.take_append_drop _ _).symm
  let dr := (List.finRange U).drop (n * k)
  have hdrop_ge : ∀ lvl ∈ dr, n * k ≤ lvl.val := by
    intro lvl hlvl
    obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem hlvl
    have hval : lvl.val = n * k + idx := by
      rw [← heq]; dsimp only [dr]; simp [List.getElem_drop]
    omega
  have hmem_drop : ∀ lvl : Fin U, n * k ≤ lvl.val ↔ lvl ∈ dr := by
    intro lvl
    refine ⟨fun hge => ?_, hdrop_ge lvl⟩
    have hmem_all : lvl ∈ List.finRange U := List.mem_finRange lvl
    rw [hfull_split] at hmem_all
    rcases List.mem_append.mp hmem_all with htk | hdr
    · exfalso
      obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem htk
      rw [List.length_take] at hidx
      rw [List.getElem_take, List.getElem_finRange] at heq
      have : lvl.val = idx := congrArg Fin.val heq.symm
      omega
    · exact hdr
  have hfold_eq : (List.finRange U).foldl
      (fun st lvl => vsStep hk hS initOk useCol commitV postReject lvl st (x ((vertexOrder n k hk) lvl)))
      (packVS s0 false false false) =
      packVS stFinal false false (dr.any (fun lvl => x (ord lvl) && postReject lvl.val stFinal)) := by
    change (List.finRange U).foldl stepF (packVS s0 false false false) = _
    rw [hfull_split, List.foldl_append, hpref_n, hsuffix dr false hdrop_ge, Bool.false_or]
  rw [hfold_eq, unpackVS_packVS_simp hS]
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false]
  refine ⟨fun ⟨hrej, hacc⟩ => ⟨hacc, fun lvl hge hx => ?_⟩,
    fun ⟨hacc, hall⟩ => ⟨fun lvl hlvl => ?_, hacc⟩⟩
  · have hn := hrej lvl ((hmem_drop lvl).mp hge)
    cases hpr : postReject lvl.val stFinal
    · rfl
    · exact False.elim (hn ⟨hx, hpr⟩)
  · simp only [Bool.and_eq_true, not_and]
    exact fun hx hpr => by rw [hall lvl ((hmem_drop lvl).mpr hlvl) hx] at hpr; cases hpr

private def cntInvOBDD {n k : Nat} (hk : 2 ≤ k) (m_u c : Nat) : OBDD (unaryCCTotalVars n k) :=
  vertexSummaryOBDD hk (by omega : 0 < k + 1) ⟨0, by omega⟩
    (fun _ => true) (fun _ _ => false)
    (fun u st hit =>
      if u.val < m_u ∧ hit then ⟨min (st.val + 1) k, by omega⟩ else st)
    (fun lvl st =>
      if lvl < n * k + (n + 1) * (k + 1) then
        let rem := lvl - n * k
        let u' := rem / (k + 1)
        let c' := rem % (k + 1)
        decide (u' = m_u ∧ c' = c ∧ st.val < c)
      else false)
    (fun _ => true)

private theorem cntInvOBDD_spec {n k : Nat} (hk : 2 ≤ k) (m_u c : Nat)
    (hm_u : m_u ≤ n) (hc : c ≤ k) :
    let D := cntInvOBDD hk m_u c
    WellOrderedOBDD (vertexOrder n k hk) D = true ∧
    D.size = (unaryCCTotalVars n k + 1) * (8 * (k + 1)) ∧
    ∀ x : Assignment (unaryCCTotalVars n k),
      (evalOBDD D x = true ↔
        x (uVarCnt n k ⟨m_u, Nat.lt_succ_of_le hm_u⟩ ⟨c, Nat.lt_succ_of_le hc⟩) = true →
          c ≤ ((List.finRange n).filter fun w => w.val < m_u && x (uVarQ n k w)).length) := by
  intro D
  have hsp := vertexSummaryOBDD_spec (n := n) (k := k) (S := k + 1) hk (by omega) ⟨0, by omega⟩
    (fun _ => true) (fun _ _ => false)
    (fun u st hit => if u.val < m_u ∧ hit then ⟨min (st.val + 1) k, by omega⟩ else st)
    (fun lvl st =>
      if lvl < n * k + (n + 1) * (k + 1) then
        let rem := lvl - n * k
        let u' := rem / (k + 1)
        let c' := rem % (k + 1)
        decide (u' = m_u ∧ c' = c ∧ st.val < c)
      else false)
    (fun _ => true)
  refine ⟨hsp.1, hsp.2.1, fun x => ?_⟩
  have hx := hsp.2.2 x
  dsimp only [D, cntInvOBDD] at hx ⊢
  simp only [hx, eq_self_iff_true, true_and]
  have hhit_q : ∀ w : Fin n, vertexHit (fun _ => true) (fun _ _ => false) x w = x (uVarQ n k w) := by
    intro w; simp [vertexHit]
  have hfold_eq : ∀ (ls : List (Fin n)) (init : Fin (k + 1)),
      (ls.foldl (fun st u =>
        if u.val < m_u ∧ vertexHit (fun _ => true) (fun _ _ => false) x u then
          ⟨min (st.val + 1) k, by omega⟩
        else st) init).val =
        min (init.val + (ls.filter fun w => w.val < m_u && x (uVarQ n k w)).length) k := by
    intro ls; induction ls with
    | nil => intro init; simp; omega
    | cons w ws ih =>
        intro init
        simp only [List.foldl_cons, hhit_q w, List.filter_cons]
        dcases hcond : (w.val < m_u && x (uVarQ n k w)) = true
        · have hwa : w.val < m_u ∧ x (uVarQ n k w) = true := by simpa [Bool.and_eq_true] using hcond
          simp only [List.filter_cons, hcond, ↓reduceIte, List.length_cons]
          simp only [hwa, and_self, ↓reduceIte, ih]
          omega
        · have hb : (decide (w.val < m_u) && x (uVarQ n k w)) = false := Bool.eq_false_iff.mpr hcond
          have hwa : ¬ (w.val < m_u ∧ x (uVarQ n k w) = true) := by simpa [Bool.and_eq_true] using hcond
          simp only [List.filter_cons, hb, Bool.false_eq_true, ↓reduceIte]
          simp only [hwa, ↓reduceIte, ih]
  set stFinal : Fin (k + 1) := (List.finRange n).foldl (fun st u =>
    if u.val < m_u ∧ vertexHit (fun _ => true) (fun _ _ => false) x u then
      ⟨min (st.val + 1) k, by omega⟩
    else st) ⟨0, by omega⟩
  have hst_val : stFinal.val =
      min ((List.finRange n).filter fun w => w.val < m_u && x (uVarQ n k w)).length k := by
    simpa [stFinal] using hfold_eq (List.finRange n) ⟨0, by omega⟩
  have hlvl_bound : n * k + (m_u * (k + 1) + c) < unaryCCTotalVars n k := by
    have hnk_eq : n + n * (k - 1) = n * k := by
      calc n + n * (k - 1) = n * 1 + n * (k - 1) := by rw [Nat.mul_one]
        _ = n * (1 + (k - 1)) := (Nat.mul_add n 1 (k - 1)).symm
        _ = n * k := by congr 1; omega
    have hm_mul : (m_u + 1) * (k + 1) ≤ (n + 1) * (k + 1) :=
      Nat.mul_le_mul_right (k + 1) (Nat.add_le_add_right hm_u 1)
    rw [Nat.succ_mul] at hm_mul
    dsimp [unaryCCTotalVars, unaryCC_nA]; omega
  let targetLvl : Fin (unaryCCTotalVars n k) := ⟨n * k + (m_u * (k + 1) + c), hlvl_bound⟩
  have hord_target : vertexOrder n k hk targetLvl =
      uVarCnt n k ⟨m_u, Nat.lt_succ_of_le hm_u⟩ ⟨c, Nat.lt_succ_of_le hc⟩ :=
    vertexOrder_cnt n k hk ⟨m_u, Nat.lt_succ_of_le hm_u⟩ ⟨c, Nat.lt_succ_of_le hc⟩ hlvl_bound
  constructor
  · intro hall hxc
    have hlt_2 : targetLvl.val < n * k + (n + 1) * (k + 1) := by
      have hm_mul : (m_u + 1) * (k + 1) ≤ (n + 1) * (k + 1) :=
        Nat.mul_le_mul_right (k + 1) (Nat.add_le_add_right hm_u 1)
      rw [Nat.succ_mul] at hm_mul; dsimp [targetLvl]; omega
    have hpr := hall targetLvl (by dsimp [targetLvl]; omega) (by rwa [hord_target])
    have hrem : targetLvl.val - n * k = c + (k + 1) * m_u := by
      dsimp [targetLvl]; rw [Nat.add_sub_cancel_left, Nat.add_comm, Nat.mul_comm m_u]
    have hu' : (targetLvl.val - n * k) / (k + 1) = m_u := by
      rw [hrem, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
    have hc' : (targetLvl.val - n * k) % (k + 1) = c := by
      rw [hrem, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    simp only [hlt_2, ↓reduceIte] at hpr
    change decide ((targetLvl.val - n * k) / (k + 1) = m_u ∧
        (targetLvl.val - n * k) % (k + 1) = c ∧ stFinal.val < c) = false at hpr
    rw [hu', hc', decide_eq_false_iff_not] at hpr
    have hge_st : c ≤ stFinal.val := by
      by_contra hlt_st
      exact hpr ⟨rfl, rfl, Nat.lt_of_not_ge hlt_st⟩
    rw [hst_val] at hge_st; omega
  · intro himp lvl hge hxlvl
    dcases hlt2 : lvl.val < n * k + (n + 1) * (k + 1)
    · simp only [hlt2, ↓reduceIte]
      dcases heq : (lvl.val - n * k) / (k + 1) = m_u ∧ (lvl.val - n * k) % (k + 1) = c
      · have hdm := Nat.div_add_mod (lvl.val - n * k) (k + 1)
        rw [heq.1, heq.2, Nat.mul_comm] at hdm
        have hlvl_eq : lvl = targetLvl := Fin.ext (by dsimp [targetLvl]; omega)
        rw [hlvl_eq, hord_target] at hxlvl
        have hlen := himp hxlvl
        have hge_st : c ≤ stFinal.val := by rw [hst_val]; omega
        simp [heq.1, heq.2, show ¬ stFinal.val < c by omega]
      · simp only [decide_eq_false_iff_not]
        intro ⟨h1, h2, _⟩; exact heq ⟨h1, h2⟩
    · simp [hlt2]

private theorem filter_take_succ_lt {n : Nat} (p : Fin n → Bool) (m : Nat) (hm : m < n) :
    ((List.finRange n).filter fun w => w.val < m + 1 && p w).length =
      ((List.finRange n).filter fun w => w.val < m && p w).length + (if p ⟨m, hm⟩ then 1 else 0) := by
  let S (k : Nat) := Finset.univ.filter fun w : Fin n => w.val < k ∧ p w = true
  have hlen : ∀ k : Nat, ((List.finRange n).filter fun w => w.val < k && p w).length = (S k).card := by
    intro k
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
    congr 1; ext w; simp [S, List.mem_toFinset, List.mem_filter, List.mem_finRange, Bool.and_eq_true]
  rw [hlen (m + 1), hlen m]
  dsimp only [S]
  dcases hp : p ⟨m, hm⟩ = true
  · simp only [hp, ↓reduceIte]
    have hins : (Finset.univ.filter fun w : Fin n => w.val < m + 1 ∧ p w = true) =
        insert ⟨m, hm⟩ (Finset.univ.filter fun w : Fin n => w.val < m ∧ p w = true) := by
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      refine ⟨fun ⟨hlt, hw⟩ => ?_, fun h => ?_⟩
      · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with h1 | heq
        · exact Or.inr ⟨h1, hw⟩
        · exact Or.inl (Fin.ext heq)
      · rcases h with rfl | ⟨h1, hw⟩
        · exact ⟨Nat.lt_succ_self _, hp⟩
        · exact ⟨Nat.lt_succ_of_lt h1, hw⟩
    have hnin : (⟨m, hm⟩ : Fin n) ∉ Finset.univ.filter (fun w : Fin n => w.val < m ∧ p w = true) := by
      simp
    rw [hins, Finset.card_insert_of_notMem hnin, Nat.add_comm]
  · simp only [hp, ↓reduceIte, Bool.false_eq_true, Nat.add_zero]
    congr 1; apply Finset.ext; intro w; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨hlt, hw⟩ => ⟨?_, hw⟩, fun ⟨h1, hw⟩ => ⟨Nat.lt_succ_of_lt h1, hw⟩⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with h1 | heq
    · exact h1
    · exact False.elim (hp ((Fin.ext heq : w = ⟨m, hm⟩) ▸ hw))

private theorem mem_cntInvStep1 {n k : Nat} (u : Fin n) (c : Fin k) :
    [⟨uVarCnt n k ⟨u.val + 1, Nat.succ_lt_succ u.isLt⟩ ⟨c.val + 1, Nat.succ_lt_succ c.isLt⟩, false⟩,
     ⟨uVarCnt n k ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩ ⟨c.val + 1, Nat.succ_lt_succ c.isLt⟩, true⟩,
     ⟨uVarCnt n k ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩ ⟨c.val, Nat.lt_succ_of_lt c.isLt⟩, true⟩] ∈
      (unaryCCSplitCNF n k).toCNF :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_flatMap.mpr ⟨u, List.mem_finRange u,
      List.mem_flatMap.mpr ⟨c, List.mem_finRange c, by simp⟩⟩))))

private theorem mem_cntInvStep2 {n k : Nat} (u : Fin n) (c : Fin k) :
    [⟨uVarCnt n k ⟨u.val + 1, Nat.succ_lt_succ u.isLt⟩ ⟨c.val + 1, Nat.succ_lt_succ c.isLt⟩, false⟩,
     ⟨uVarCnt n k ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩ ⟨c.val + 1, Nat.succ_lt_succ c.isLt⟩, true⟩,
     ⟨uVarQ n k u, true⟩] ∈
      (unaryCCSplitCNF n k).toCNF :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_flatMap.mpr ⟨u, List.mem_finRange u,
      List.mem_flatMap.mpr ⟨c, List.mem_finRange c, by simp⟩⟩))))

private theorem getOpt_lt_length {α : Type} {xs : List α} {i : Nat} {a : α}
    (h : getOpt xs i = some a) : i < xs.length := by
  dsimp only [getOpt] at h
  exact (List.getElem?_eq_some_iff.mp h).1

private theorem getOpt_append_left {α : Type} {xs ys : List α} {i : Nat} {a : α}
    (h : getOpt xs i = some a) : getOpt (xs ++ ys) i = some a := by
  have hlt := getOpt_lt_length h
  dsimp only [getOpt] at h ⊢
  rw [List.getElem?_append_left hlt]; exact h

private theorem getOpt_append_sub {α : Type} {xs ys : List α} {i : Nat}
    (hi : xs.length ≤ i) : getOpt (xs ++ ys) i = getOpt ys (i - xs.length) := by
  dsimp only [getOpt]; exact List.getElem?_append_right hi

/-- Constructive `OBDD(∧)` derivation builder accumulating lines on top of `unaryCCSplitCNF` under
`vertexOrder n k hk`. -/
private def buildCntLevelChain {n k : Nat} (hk : 2 ≤ k) (c : Nat) (hc : c < k)
    (m_u : Nat) (hm : m_u ≤ n)
    (prevSteps : List (OBDDConjStep (unaryCCTotalVars n k)))
    (hv_prev : obddConjStepsValid (vertexOrder n k hk) (unaryCCSplitCNF n k).toCNF [] prevSteps = true)
    (idxDrop : Fin (m_u + 1) → Nat)
    (hDrop_ok : ∀ u : Fin (m_u + 1),
      getOpt (prevSteps.map OBDDConjStep.obdd) (idxDrop u) = some (cntInvOBDD hk u.val c))
    (idxBase : Nat)
    (hBase_ok : getOpt (prevSteps.map OBDDConjStep.obdd) idxBase = some (cntInvOBDD hk 0 (c + 1))) :
    Σ' (ext : List (OBDDConjStep (unaryCCTotalVars n k))) (idxOut : Fin (m_u + 1) → Nat),
      obddConjStepsValid (vertexOrder n k hk) (unaryCCSplitCNF n k).toCNF [] (prevSteps ++ ext) = true ∧
      ext.foldl (fun acc s => acc + s.obdd.size) 0 ≤
        m_u * (44 * (unaryCCTotalVars n k + 1) ^ 2 * (k + 1)) ∧
      ∀ u : Fin (m_u + 1),
        getOpt ((prevSteps ++ ext).map OBDDConjStep.obdd) (idxOut u) = some (cntInvOBDD hk u.val (c + 1)) := by
  revert idxDrop hDrop_ok idxBase hBase_ok prevSteps hv_prev
  induction m_u with
  | zero =>
      intro prevSteps hv_prev _ _ idxBase hBase_ok
      refine ⟨[], fun _ => idxBase, by simpa using hv_prev, by simp, fun u => ?_⟩
      have hu0 : u.val = 0 := by omega
      simpa [hu0] using hBase_ok
  | succ m' ih =>
      intro prevSteps hv_prev idxDrop hDrop_ok idxBase hBase_ok
      obtain ⟨ext1, idx1, hv1, hsz1, hidx1⟩ := ih (by omega) prevSteps hv_prev
        (fun u => idxDrop ⟨u.val, by omega⟩) (fun u => hDrop_ok ⟨u.val, by omega⟩) idxBase hBase_ok
      let cur1 := prevSteps ++ ext1
      let ord := vertexOrder n k hk
      let uFin : Fin n := ⟨m', by omega⟩
      let u0 : Fin (n + 1) := ⟨m', by omega⟩
      let u1 : Fin (n + 1) := ⟨m' + 1, Nat.lt_succ_of_le hm⟩
      let c0 : Fin (k + 1) := ⟨c, by omega⟩
      let c1 : Fin (k + 1) := ⟨c + 1, Nat.succ_lt_succ hc⟩
      let cl1 : Clause (unaryCCTotalVars n k) :=
        [⟨uVarCnt n k u1 c1, false⟩, ⟨uVarCnt n k u0 c1, true⟩, ⟨uVarCnt n k u0 c0, true⟩]
      let cl2 : Clause (unaryCCTotalVars n k) :=
        [⟨uVarCnt n k u1 c1, false⟩, ⟨uVarCnt n k u0 c1, true⟩, ⟨uVarQ n k uFin, true⟩]
      let dc1 := clauseOBDD ord cl1
      let dc2 := clauseOBDD ord cl2
      let dPrev := @cntInvOBDD n k hk m' (c + 1)
      let dDrop := @cntInvOBDD n k hk m' c
      let dMid1 := obddAnd ord dPrev dc1
      let dMid2 := obddAnd ord dDrop dc2
      let dOut := @cntInvOBDD n k hk (m' + 1) (c + 1)
      have spPrev := cntInvOBDD_spec (n := n) hk m' (c + 1) (by omega) (Nat.succ_le_of_lt hc)
      have spDrop := cntInvOBDD_spec (n := n) hk m' c (by omega) (Nat.le_of_lt hc)
      have spOut := cntInvOBDD_spec (n := n) hk (m' + 1) (c + 1) hm (Nat.succ_le_of_lt hc)
      have hm1 := obddAnd_spec spPrev.1 (wellOrdered_clauseOBDD ord cl1)
      have hm2 := obddAnd_spec spDrop.1 (wellOrdered_clauseOBDD ord cl2)
      let L := cur1.length
      let s0 : OBDDConjStep (unaryCCTotalVars n k) := .axiomClause cl1 dc1
      let s1 : OBDDConjStep (unaryCCTotalVars n k) := .axiomClause cl2 dc2
      let s2 : OBDDConjStep (unaryCCTotalVars n k) := .conjImplies (idx1 ⟨m', by omega⟩) L dMid1
      let s3 : OBDDConjStep (unaryCCTotalVars n k) := .conjImplies (idxDrop ⟨m', by omega⟩) (L + 1) dMid2
      let s4 : OBDDConjStep (unaryCCTotalVars n k) := .conjImplies (L + 2) (L + 3) dOut
      let ext2 := [s0, s1, s2, s3, s4]
      have hlen_map : (cur1.map OBDDConjStep.obdd).length = L := by simp [L]
      have hl_prev : getOpt (cur1.map OBDDConjStep.obdd) (idx1 ⟨m', by omega⟩) = some dPrev :=
        hidx1 ⟨m', by omega⟩
      have hl_drop : getOpt (cur1.map OBDDConjStep.obdd) (idxDrop ⟨m', by omega⟩) = some dDrop := by
        dsimp only [getOpt, cur1]
        have h := hDrop_ok ⟨m', by omega⟩
        have hlt := getOpt_lt_length h
        rw [List.map_append, List.getElem?_append_left hlt]; exact h
      have hvalid_ext2 : obddConjStepsValid ord (unaryCCSplitCNF n k).toCNF [] (cur1 ++ ext2) = true := by
        rw [obddConjStepsValid_append, hv1, Bool.true_and]
        dsimp only [List.nil_append, ext2, obddConjStepsValid, Bool.and_true]
        simp only [Bool.and_eq_true, and_true]
        refine ⟨?_, ⟨?_, ⟨?_, ⟨?_, ?_⟩⟩⟩⟩
        · simp only [s0, OBDDConjStep.isValid, Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨⟨mem_cntInvStep1 uFin ⟨c, hc⟩, wellOrdered_clauseOBDD ord cl1⟩, ?_⟩
          rw [(obddImplies_iff (wellOrdered_clauseOBDD ord cl1) (wellOrdered_clauseOBDD ord cl1)).2]
          exact fun _ h => h
        · simp only [s1, OBDDConjStep.isValid, Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨⟨mem_cntInvStep2 uFin ⟨c, hc⟩, wellOrdered_clauseOBDD ord cl2⟩, ?_⟩
          rw [(obddImplies_iff (wellOrdered_clauseOBDD ord cl2) (wellOrdered_clauseOBDD ord cl2)).2]
          exact fun _ h => h
        · simp only [s2, OBDDConjStep.isValid]
          have ha1 : getOpt (cur1.map OBDDConjStep.obdd ++ [s0.obdd] ++ [s1.obdd])
              (idx1 ⟨m', by omega⟩) = some dPrev :=
            getOpt_append_left (getOpt_append_left hl_prev)
          have ha2 : getOpt (cur1.map OBDDConjStep.obdd ++ [s0.obdd] ++ [s1.obdd]) L = some dc1 := by
            rw [List.append_assoc, getOpt_append_sub (Nat.le_of_eq hlen_map), hlen_map, Nat.sub_self]
            rfl
          dsimp only [getOpt] at ha1 ha2
          rw [ha1, ha2]
          refine Bool.and_eq_true_iff.mpr ⟨hm1.1,
            (obddImpliesPair_iff spPrev.1 (wellOrdered_clauseOBDD ord cl1) hm1.1).2.mpr fun x h1 h2 => ?_⟩
          rw [hm1.2.2 x, h1, h2]; rfl
        · simp only [s3, OBDDConjStep.isValid]
          have ha1 : getOpt (cur1.map OBDDConjStep.obdd ++ [s0.obdd] ++ [s1.obdd] ++ [s2.obdd])
              (idxDrop ⟨m', by omega⟩) = some dDrop :=
            getOpt_append_left (getOpt_append_left (getOpt_append_left hl_drop))
          have ha2 : getOpt (cur1.map OBDDConjStep.obdd ++ [s0.obdd] ++ [s1.obdd] ++ [s2.obdd])
              (L + 1) = some dc2 := by
            rw [List.append_assoc, List.append_assoc,
              getOpt_append_sub (by rw [hlen_map]; omega), hlen_map, Nat.add_sub_cancel_left]
            rfl
          dsimp only [getOpt] at ha1 ha2
          rw [ha1, ha2]
          refine Bool.and_eq_true_iff.mpr ⟨hm2.1,
            (obddImpliesPair_iff spDrop.1 (wellOrdered_clauseOBDD ord cl2) hm2.1).2.mpr fun x h1 h2 => ?_⟩
          rw [hm2.2.2 x, h1, h2]; rfl
        · simp only [s4, OBDDConjStep.isValid]
          have hp_app : ((((cur1.map OBDDConjStep.obdd ++ [s0.obdd]) ++ [s1.obdd]) ++ [s2.obdd]) ++
              [s3.obdd]) = cur1.map OBDDConjStep.obdd ++ [s0.obdd, s1.obdd, s2.obdd, s3.obdd] := by
            simp [List.append_assoc]
          rw [hp_app]
          have ha1 : getOpt (cur1.map OBDDConjStep.obdd ++ [s0.obdd, s1.obdd, s2.obdd, s3.obdd])
              (L + 2) = some dMid1 := by
            rw [getOpt_append_sub (by rw [hlen_map]; omega), hlen_map, Nat.add_sub_cancel_left]; rfl
          have ha2 : getOpt (cur1.map OBDDConjStep.obdd ++ [s0.obdd, s1.obdd, s2.obdd, s3.obdd])
              (L + 3) = some dMid2 := by
            rw [getOpt_append_sub (by rw [hlen_map]; omega), hlen_map, Nat.add_sub_cancel_left]; rfl
          dsimp only [getOpt] at ha1 ha2
          rw [ha1, ha2]
          refine Bool.and_eq_true_iff.mpr ⟨spOut.1,
            (obddImpliesPair_iff hm1.1 hm2.1 spOut.1).2.mpr fun x h1 h2 => ?_⟩
          rw [hm1.2.2 x] at h1; rw [hm2.2.2 x] at h2
          have hP := Bool.and_eq_true_iff.mp h1
          have hD := Bool.and_eq_true_iff.mp h2
          have hP_ev := (spPrev.2.2 x).mp hP.1
          have hD_ev := (spDrop.2.2 x).mp hD.1
          have hc1_ev : cl1.eval x = true := by rw [← evalOBDD_clauseOBDD]; exact hP.2
          have hc2_ev : cl2.eval x = true := by rw [← evalOBDD_clauseOBDD]; exact hD.2
          rw [spOut.2.2 x]; intro hu1
          have hu1' : x (uVarCnt n k u1 c1) = true := hu1
          simp only [cl1, cl2, Clause.eval, List.any_cons, List.any_nil, Bool.or_false,
            Lit.eval, Bool.or_eq_true, beq_iff_eq] at hc1_ev hc2_ev
          rw [hu1'] at hc1_ev hc2_ev
          rw [filter_take_succ_lt _ m' (by omega)]
          cases hcu01 : x (uVarCnt n k u0 c1)
          · rw [hcu01] at hc1_ev hc2_ev
            rcases hc1_ev with hbad | (hbad2 | hcu00)
            · cases hbad
            · cases hbad2
            · rcases hc2_ev with hbad | (hbad2 | hq)
              · cases hbad
              · cases hbad2
              · have hlen := hD_ev hcu00
                simp [uFin, hq]; omega
          · have hlen := hP_ev hcu01
            cases x (uVarQ n k uFin) <;> simp <;> omega
      have hext2_sz : ext2.foldl (fun acc s => acc + s.obdd.size) 0 ≤
          44 * (unaryCCTotalVars n k + 1) ^ 2 * (k + 1) := by
        dsimp only [ext2, List.foldl_cons, List.foldl_nil, Nat.zero_add, s0, s1, s2, s3, s4,
          OBDDConjStep.obdd]
        set U1 := unaryCCTotalVars n k + 1
        have hU1 : 1 ≤ U1 := by omega
        have hU_sq : U1 ≤ U1 ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left U1 hU1
        have hsc1 : dc1.size = U1 * 2 := clauseOBDD_size ord cl1
        have hsc2 : dc2.size = U1 * 2 := clauseOBDD_size ord cl2
        have hsm1 : dMid1.size ≤ U1 ^ 2 * (16 * (k + 1)) :=
          Nat.le_of_eq (by rw [hm1.2.1, spPrev.2.1, hsc1]; ring)
        have hsm2 : dMid2.size ≤ U1 ^ 2 * (16 * (k + 1)) :=
          Nat.le_of_eq (by rw [hm2.2.1, spDrop.2.1, hsc2]; ring)
        have hso : dOut.size ≤ U1 ^ 2 * (8 * (k + 1)) := by
          rw [spOut.2.1]; exact Nat.mul_le_mul_right _ hU_sq
        have hsc1' : dc1.size ≤ U1 ^ 2 * (2 * (k + 1)) := by
          rw [hsc1]
          calc U1 * 2 ≤ U1 ^ 2 * 2 := Nat.mul_le_mul_right 2 hU_sq
            _ ≤ U1 ^ 2 * (2 * (k + 1)) := Nat.mul_le_mul_left _ (by omega)
        have hsc2' : dc2.size ≤ U1 ^ 2 * (2 * (k + 1)) := by
          rw [hsc2]
          calc U1 * 2 ≤ U1 ^ 2 * 2 := Nat.mul_le_mul_right 2 hU_sq
            _ ≤ U1 ^ 2 * (2 * (k + 1)) := Nat.mul_le_mul_left _ (by omega)
        have h44 : 44 * U1 ^ 2 * (k + 1) = U1 ^ 2 * (44 * (k + 1)) := by
          calc 44 * U1 ^ 2 * (k + 1) = U1 ^ 2 * 44 * (k + 1) := by rw [Nat.mul_comm 44]
            _ = U1 ^ 2 * (44 * (k + 1)) := Nat.mul_assoc _ _ _
        rw [h44]
        have hsum_le : dc1.size + dc2.size + dMid1.size + dMid2.size + dOut.size ≤
            U1 ^ 2 * (44 * (k + 1)) := by
          calc dc1.size + dc2.size + dMid1.size + dMid2.size + dOut.size
              ≤ U1 ^ 2 * (2 * (k + 1)) + U1 ^ 2 * (2 * (k + 1)) + U1 ^ 2 * (16 * (k + 1)) +
                  U1 ^ 2 * (16 * (k + 1)) + U1 ^ 2 * (8 * (k + 1)) := by omega
            _ = U1 ^ 2 * (44 * (k + 1)) := by ring
        simp only [Nat.zero_add]
        exact hsum_le
      refine ⟨ext1 ++ ext2,
        (fun u => if hlt : u.val ≤ m' then idx1 ⟨u.val, Nat.lt_succ_of_le hlt⟩ else L + 4),
        by simpa [cur1, List.append_assoc] using hvalid_ext2, ?_, fun u => ?_⟩
      · rw [foldl_size_append, show (m' + 1) * (44 * (unaryCCTotalVars n k + 1) ^ 2 * (k + 1)) =
            m' * (44 * (unaryCCTotalVars n k + 1) ^ 2 * (k + 1)) +
              44 * (unaryCCTotalVars n k + 1) ^ 2 * (k + 1) from Nat.succ_mul _ _]
        exact Nat.add_le_add hsz1 hext2_sz
      dcases hlt : u.val ≤ m'
      · simp only [hlt, ↓reduceIte]
        have hu_prev := hidx1 ⟨u.val, Nat.lt_succ_of_le hlt⟩
        dsimp only [cur1] at hu_prev
        rw [← List.append_assoc, List.map_append]
        exact getOpt_append_left hu_prev
      · simp only [hlt, ↓reduceIte]
        have hueq : u.val = m' + 1 := by omega
        rw [← List.append_assoc, List.map_append]
        change getOpt (cur1.map OBDDConjStep.obdd ++ ext2.map OBDDConjStep.obdd) (L + 4) =
          some (cntInvOBDD hk u.val (c + 1))
        rw [getOpt_append_sub (by rw [hlen_map]; omega), hlen_map, Nat.add_sub_cancel_left]
        have hout_eq : dOut = cntInvOBDD hk u.val (c + 1) := by rw [hueq]
        simpa [ext2, s4, OBDDConjStep.obdd] using congrArg some hout_eq

private theorem mem_baseCnt {n k : Nat} (c : Fin k) :
    [⟨uVarCnt n k ⟨0, Nat.succ_pos n⟩ ⟨c.val + 1, Nat.succ_lt_succ c.isLt⟩, false⟩] ∈
      (unaryCCSplitCNF n k).toCNF :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_map.mpr ⟨c, List.mem_finRange c, rfl⟩))))

private theorem mem_goalCnt (n k : Nat) :
    [⟨uVarCnt n k ⟨n, Nat.lt_succ_self n⟩ ⟨k, Nat.lt_succ_self k⟩, true⟩] ∈
      (unaryCCSplitCNF n k).toCNF :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.mpr rfl)))

private theorem mem_edgeCl {n k : Nat} {u v : Fin n} (huv : u.val < v.val) :
    [⟨uVarQ n k u, false⟩, ⟨uVarQ n k v, false⟩, ⟨uVarEdge n k u v, true⟩] ∈
      (unaryCCSplitCNF n k).toCNF := by
  apply List.mem_append_left
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨u, List.mem_finRange u,
    List.mem_flatMap.mpr ⟨v, List.mem_finRange v, ?_⟩⟩
  simp [huv]

private theorem mem_totCol {n k : Nat} (u : Fin n) :
    ((List.finRange (k - 1)).map fun c => ⟨uVarCol n k u c, true⟩) ∈
      (unaryCCSplitCNF n k).toCNF :=
  List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨u, List.mem_finRange u, rfl⟩))

private theorem mem_propCol {n k : Nat} {u v : Fin n} (huv : u.val < v.val) (c : Fin (k - 1)) :
    [⟨uVarCol n k u c, false⟩, ⟨uVarCol n k v c, false⟩, ⟨uVarEdge n k u v, false⟩] ∈
      (unaryCCSplitCNF n k).toCNF := by
  apply List.mem_append_right
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨u, List.mem_finRange u,
    List.mem_flatMap.mpr ⟨v, List.mem_finRange v, ?_⟩⟩
  simp only [huv, ↓reduceIte]
  exact List.mem_map.mpr ⟨c, List.mem_finRange c, rfl⟩

private def qCountOBDD {n k : Nat} (hk : 2 ≤ k) : OBDD (unaryCCTotalVars n k) :=
  vertexSummaryOBDD hk (by omega : 0 < k + 1) ⟨0, by omega⟩
    (fun _ => true) (fun _ _ => false)
    (fun _ st hit => if hit then ⟨min (st.val + 1) k, by omega⟩ else st)
    (fun _ _ => false)
    (fun st => decide (k ≤ st.val))

private theorem qCountOBDD_spec {n k : Nat} (hk : 2 ≤ k) :
    let D := @qCountOBDD n k hk
    WellOrderedOBDD (vertexOrder n k hk) D = true ∧
    D.size = (unaryCCTotalVars n k + 1) * (8 * (k + 1)) ∧
    ∀ x : Assignment (unaryCCTotalVars n k),
      (evalOBDD D x = true ↔ k ≤ ((List.finRange n).filter fun w => x (uVarQ n k w)).length) := by
  intro D
  have hsp := vertexSummaryOBDD_spec (n := n) (k := k) (S := k + 1) hk (by omega) ⟨0, by omega⟩
    (fun _ => true) (fun _ _ => false)
    (fun _ st hit => if hit then ⟨min (st.val + 1) k, by omega⟩ else st)
    (fun _ _ => false)
    (fun st => decide (k ≤ st.val))
  refine ⟨hsp.1, hsp.2.1, fun x => ?_⟩
  have hx := hsp.2.2 x
  dsimp only [D, qCountOBDD] at hx ⊢
  rw [hx]
  have hhit_q : ∀ w : Fin n, vertexHit (fun _ => true) (fun _ _ => false) x w = x (uVarQ n k w) := by
    intro w; simp [vertexHit]
  have hfold_eq : ∀ (ls : List (Fin n)) (init : Fin (k + 1)),
      (ls.foldl (fun st u =>
        if vertexHit (fun _ => true) (fun _ _ => false) x u then ⟨min (st.val + 1) k, by omega⟩
        else st) init).val =
        min (init.val + (ls.filter fun w => x (uVarQ n k w)).length) k := by
    intro ls; induction ls with
    | nil => intro init; simp; omega
    | cons w ws ih =>
        intro init
        simp only [List.foldl_cons, hhit_q w, List.filter_cons]
        cases hq : x (uVarQ n k w)
        · simp only [Bool.false_eq_true, ↓reduceIte, ih]
        · simp only [↓reduceIte, List.length_cons, ih]; omega
  have hst : (List.foldl (fun st u =>
      if vertexHit (fun _ => true) (fun _ _ => false) x u then ⟨min (st.val + 1) k, by omega⟩
      else st) (⟨0, by omega⟩ : Fin (k + 1)) (List.finRange n)).val =
      min ((List.finRange n).filter fun w => x (uVarQ n k w)).length k := by
    simpa using hfold_eq (List.finRange n) ⟨0, by omega⟩
  constructor
  · intro ⟨hdec, _⟩
    simp only [decide_eq_true_eq, hst] at hdec; omega
  · intro hlen
    refine ⟨?_, fun _ _ _ => rfl⟩
    simp only [decide_eq_true_eq, hst]; omega

private def buildCntZeroRow {n k : Nat} (hk : 2 ≤ k) (m_u : Nat) (hm : m_u ≤ n) :
    Σ' (steps : List (OBDDConjStep (unaryCCTotalVars n k))) (idxOut : Fin (m_u + 1) → Nat),
      steps ≠ [] ∧
      obddConjStepsValid (vertexOrder n k hk) (unaryCCSplitCNF n k).toCNF [] steps = true ∧
      steps.foldl (fun acc s => acc + s.obdd.size) 0 ≤
        (m_u + 2) * (8 * (unaryCCTotalVars n k + 1) * (k + 1)) ∧
      getOpt (steps.map OBDDConjStep.obdd) 0 =
        some (clauseOBDD (vertexOrder n k hk)
          [⟨uVarCnt n k ⟨n, Nat.lt_succ_self n⟩ ⟨k, Nat.lt_succ_self k⟩, true⟩]) ∧
      ∀ u : Fin (m_u + 1),
        getOpt (steps.map OBDDConjStep.obdd) (idxOut u) = some (cntInvOBDD hk u.val 0) := by
  let ord := vertexOrder n k hk
  let clGoal : Clause (unaryCCTotalVars n k) :=
    [⟨uVarCnt n k ⟨n, Nat.lt_succ_self n⟩ ⟨k, Nat.lt_succ_self k⟩, true⟩]
  let dGoal := clauseOBDD ord clGoal
  let sGoal : OBDDConjStep (unaryCCTotalVars n k) := .axiomClause clGoal dGoal
  have hsGoal_ok : obddConjStepsValid ord (unaryCCSplitCNF n k).toCNF [] [sGoal] = true := by
    simp only [obddConjStepsValid, sGoal, OBDDConjStep.isValid, Bool.and_true, Bool.and_eq_true,
      decide_eq_true_eq]
    refine ⟨⟨mem_goalCnt n k, wellOrdered_clauseOBDD ord clGoal⟩, ?_⟩
    rw [(obddImplies_iff (wellOrdered_clauseOBDD ord clGoal) (wellOrdered_clauseOBDD ord clGoal)).2]
    exact fun _ h => h
  induction m_u with
  | zero =>
      let d0 := @cntInvOBDD n k hk 0 0
      have sp0 := cntInvOBDD_spec (n := n) hk 0 0 (Nat.zero_le n) (Nat.zero_le k)
      let s0 : OBDDConjStep (unaryCCTotalVars n k) := .conjImplies 0 0 d0
      refine ⟨[sGoal, s0], fun _ => 1, by simp, ?_, ?_, rfl, fun u => ?_⟩
      · rw [show [sGoal, s0] = [sGoal] ++ [s0] from rfl, obddConjStepsValid_append, hsGoal_ok,
          Bool.true_and]
        dsimp only [List.nil_append, obddConjStepsValid, s0, OBDDConjStep.isValid, getOpt]
        simp only [List.map_cons, List.map_nil, List.getElem?_cons_zero, Bool.and_true, sp0.1,
          Bool.true_and]
        exact Bool.and_eq_true_iff.mpr ⟨sp0.1,
          (obddImpliesPair_iff (wellOrdered_clauseOBDD ord clGoal)
            (wellOrdered_clauseOBDD ord clGoal) sp0.1).2.mpr fun x _ _ =>
              (sp0.2.2 x).mpr (fun _ => Nat.zero_le _)⟩
      · dsimp only [List.foldl_cons, List.foldl_nil, sGoal, s0, OBDDConjStep.obdd]
        rw [Nat.zero_add, clauseOBDD_size ord clGoal, sp0.2.1]
        have : (0 + 2) * (8 * (unaryCCTotalVars n k + 1) * (k + 1)) =
            16 * (unaryCCTotalVars n k + 1) * (k + 1) := by ring
        rw [this]
        have hposU : 1 ≤ unaryCCTotalVars n k + 1 := by omega
        calc (unaryCCTotalVars n k + 1) * 2 + (unaryCCTotalVars n k + 1) * (8 * (k + 1))
            ≤ (unaryCCTotalVars n k + 1) * (8 * (k + 1)) +
                (unaryCCTotalVars n k + 1) * (8 * (k + 1)) := by
              gcongr; omega
          _ = 16 * (unaryCCTotalVars n k + 1) * (k + 1) := by ring
      · have hu0 : u.val = 0 := by omega
        simp [hu0, getOpt, s0, OBDDConjStep.obdd, d0]
  | succ m' ih =>
      obtain ⟨prev, idx1, hne1, hv1, hsz1, hg0, hidx1⟩ := ih (by omega)
      let dOut := @cntInvOBDD n k hk (m' + 1) 0
      have spOut := cntInvOBDD_spec (n := n) hk (m' + 1) 0 hm (Nat.zero_le k)
      let L := prev.length
      let sNew : OBDDConjStep (unaryCCTotalVars n k) := .conjImplies 0 0 dOut
      refine ⟨prev ++ [sNew],
        fun u => if hlt : u.val ≤ m' then idx1 ⟨u.val, Nat.lt_succ_of_le hlt⟩ else L,
        by simp, ?_, ?_, ?_, fun u => ?_⟩
      · rw [obddConjStepsValid_append, hv1, Bool.true_and]
        dsimp only [List.nil_append, obddConjStepsValid, sNew, OBDDConjStep.isValid]
        have ha := hg0
        dsimp only [getOpt] at ha
        rw [ha]
        change ((WellOrderedOBDD ord dOut && obddImpliesPair ord dGoal dGoal dOut) && true) = true
        rw [Bool.and_true, Bool.and_eq_true]
        exact ⟨spOut.1,
          (obddImpliesPair_iff (wellOrdered_clauseOBDD ord clGoal)
            (wellOrdered_clauseOBDD ord clGoal) spOut.1).2.mpr fun x _ _ =>
              (spOut.2.2 x).mpr (fun _ => Nat.zero_le _)⟩
      · rw [foldl_size_append]
        have hsum_new : prev.foldl (fun acc s => acc + s.obdd.size) 0 + dOut.size ≤
            (m' + 1 + 2) * (8 * (unaryCCTotalVars n k + 1) * (k + 1)) := by
          rw [spOut.2.1]
          calc prev.foldl (fun acc s => acc + s.obdd.size) 0 +
                (unaryCCTotalVars n k + 1) * (8 * (k + 1))
              ≤ (m' + 2) * (8 * (unaryCCTotalVars n k + 1) * (k + 1)) +
                  8 * (unaryCCTotalVars n k + 1) * (k + 1) := by
                apply Nat.add_le_add hsz1; exact Nat.le_of_eq (by ring)
            _ = (m' + 1 + 2) * (8 * (unaryCCTotalVars n k + 1) * (k + 1)) := by ring
        simpa [sNew, OBDDConjStep.obdd] using hsum_new
      · rw [List.map_append]; exact getOpt_append_left hg0
      · dcases hlt : u.val ≤ m'
        · simp only [hlt, ↓reduceDIte]
          rw [List.map_append]; exact getOpt_append_left (hidx1 ⟨u.val, Nat.lt_succ_of_le hlt⟩)
        · simp only [hlt, ↓reduceDIte]
          have hueq : u.val = m' + 1 := by omega
          have hlen_p : (prev.map OBDDConjStep.obdd).length = L := by simp [L]
          rw [List.map_append, getOpt_append_sub (Nat.le_of_eq hlen_p), hlen_p, Nat.sub_self]
          have hout : dOut = cntInvOBDD hk u.val 0 := by rw [hueq]
          simpa [getOpt, sNew, OBDDConjStep.obdd] using congrArg some hout

private def buildCntBaseCol {n k : Nat} (hk : 2 ≤ k) (c : Nat) (hc : c ≤ k)
    (prev : List (OBDDConjStep (unaryCCTotalVars n k)))
    (hv_prev : obddConjStepsValid (vertexOrder n k hk) (unaryCCSplitCNF n k).toCNF [] prev = true) :
    Σ' (ext : List (OBDDConjStep (unaryCCTotalVars n k))) (idxBase : Fin (c + 1) → Nat),
      obddConjStepsValid (vertexOrder n k hk) (unaryCCSplitCNF n k).toCNF [] (prev ++ ext) = true ∧
      ext.foldl (fun acc s => acc + s.obdd.size) 0 ≤
        c * (10 * (unaryCCTotalVars n k + 1) * (k + 1)) ∧
      ∀ c' : Fin c,
        getOpt ((prev ++ ext).map OBDDConjStep.obdd) (idxBase ⟨c'.val + 1, by omega⟩) =
          some (cntInvOBDD hk 0 (c'.val + 1)) := by
  induction c with
  | zero =>
      refine ⟨[], fun _ => 0, by simpa using hv_prev, by simp, fun c' => absurd c'.isLt (by omega)⟩
  | succ c' ih =>
      obtain ⟨ext1, idx1, hv1, hsz1, hidx1⟩ := ih (by omega)
      let cur1 := prev ++ ext1
      let ord := vertexOrder n k hk
      let cFin : Fin k := ⟨c', by omega⟩
      let cl : Clause (unaryCCTotalVars n k) :=
        [⟨uVarCnt n k ⟨0, Nat.succ_pos n⟩ ⟨c' + 1, Nat.succ_lt_succ (by omega)⟩, false⟩]
      let dc := clauseOBDD ord cl
      let dOut := @cntInvOBDD n k hk 0 (c' + 1)
      have spOut := cntInvOBDD_spec (n := n) hk 0 (c' + 1) (Nat.zero_le n) hc
      let L := cur1.length
      let s0 : OBDDConjStep (unaryCCTotalVars n k) := .axiomClause cl dc
      let s1 : OBDDConjStep (unaryCCTotalVars n k) := .conjImplies L L dOut
      let ext2 := [s0, s1]
      refine ⟨ext1 ++ ext2,
        fun r => if hlt : r.val ≤ c' then idx1 ⟨r.val, Nat.lt_succ_of_le hlt⟩ else L + 1,
        ?_, ?_, fun r => ?_⟩
      · rw [← List.append_assoc, obddConjStepsValid_append, hv1, Bool.true_and]
        simp only [List.nil_append, ext2, obddConjStepsValid, Bool.and_true, Bool.and_eq_true]
        refine ⟨?_, ?_⟩
        · simp only [s0, OBDDConjStep.isValid, Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨⟨mem_baseCnt cFin, wellOrdered_clauseOBDD ord cl⟩, ?_⟩
          rw [(obddImplies_iff (wellOrdered_clauseOBDD ord cl) (wellOrdered_clauseOBDD ord cl)).2]
          exact fun _ h => h
        · simp only [s1, OBDDConjStep.isValid]
          have ha : getOpt (cur1.map OBDDConjStep.obdd ++ [s0.obdd]) L = some dc := by
            rw [getOpt_append_sub (by simp [L]), show (cur1.map OBDDConjStep.obdd).length = L by simp [L],
              Nat.sub_self]; rfl
          dsimp only [getOpt] at ha; rw [ha]
          refine Bool.and_eq_true_iff.mpr ⟨spOut.1,
            (obddImpliesPair_iff (wellOrdered_clauseOBDD ord cl)
              (wellOrdered_clauseOBDD ord cl) spOut.1).2.mpr fun x hx _ => ?_⟩
          have hcl : cl.eval x = true := by rw [← evalOBDD_clauseOBDD]; exact hx
          rw [spOut.2.2 x]; intro hcnt
          have h0 : (0 : Fin (n + 1)) = ⟨0, Nat.succ_pos n⟩ := rfl
          simp only [cl, Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Lit.eval,
            h0, hcnt, Bool.false_eq_true] at hcl
          cases hcl
      · rw [foldl_size_append]
        have hext2 : ext2.foldl (fun acc s => acc + s.obdd.size) 0 ≤
            10 * (unaryCCTotalVars n k + 1) * (k + 1) := by
          dsimp only [ext2, List.foldl_cons, List.foldl_nil, s0, s1, OBDDConjStep.obdd]
          simp only [Nat.zero_add]
          rw [clauseOBDD_size ord cl, spOut.2.1]
          have hk1 : 1 ≤ k + 1 := by omega
          calc (unaryCCTotalVars n k + 1) * 2 + (unaryCCTotalVars n k + 1) * (8 * (k + 1))
              ≤ (unaryCCTotalVars n k + 1) * (2 * (k + 1)) +
                  (unaryCCTotalVars n k + 1) * (8 * (k + 1)) := by gcongr; omega
            _ = 10 * (unaryCCTotalVars n k + 1) * (k + 1) := by ring
        calc ext1.foldl (fun acc s => acc + s.obdd.size) 0 +
              ext2.foldl (fun acc s => acc + s.obdd.size) 0
            ≤ c' * (10 * (unaryCCTotalVars n k + 1) * (k + 1)) +
                10 * (unaryCCTotalVars n k + 1) * (k + 1) := Nat.add_le_add hsz1 hext2
          _ = (c' + 1) * (10 * (unaryCCTotalVars n k + 1) * (k + 1)) := by ring
      · dcases hlt : r.val + 1 ≤ c'
        · simp only [hlt, ↓reduceIte]
          rw [← List.append_assoc, List.map_append]
          exact getOpt_append_left (hidx1 ⟨r.val, by omega⟩)
        · simp only [hlt, ↓reduceIte]
          have hreq : r.val = c' := by omega
          rw [← List.append_assoc, List.map_append]
          have hlen_c : (cur1.map OBDDConjStep.obdd).length = L := by simp [L]
          change getOpt (cur1.map OBDDConjStep.obdd ++ ext2.map OBDDConjStep.obdd) (L + 1) =
            some (cntInvOBDD hk 0 (r.val + 1))
          rw [getOpt_append_sub (by rw [hlen_c]; omega), hlen_c, Nat.add_sub_cancel_left]
          have hout : dOut = cntInvOBDD hk 0 (r.val + 1) := by rw [hreq]
          simpa [getOpt, ext2, s1, OBDDConjStep.obdd] using congrArg some hout

private def buildCntFullGrid {n k : Nat} (hk : 2 ≤ k)
    (prev : List (OBDDConjStep (unaryCCTotalVars n k)))
    (hv_prev : obddConjStepsValid (vertexOrder n k hk) (unaryCCSplitCNF n k).toCNF [] prev = true)
    (idxZero : Fin (n + 1) → Nat)
    (hZero : ∀ u : Fin (n + 1),
      getOpt (prev.map OBDDConjStep.obdd) (idxZero u) = some (cntInvOBDD hk u.val 0))
    (idxBase : Fin (k + 1) → Nat)
    (hBase : ∀ c' : Fin k,
      getOpt (prev.map OBDDConjStep.obdd) (idxBase ⟨c'.val + 1, by omega⟩) =
        some (cntInvOBDD hk 0 (c'.val + 1)))
    (cMax : Nat) (hcMax : cMax ≤ k) :
    Σ' (ext : List (OBDDConjStep (unaryCCTotalVars n k))) (idxRow : Fin (n + 1) → Nat),
      obddConjStepsValid (vertexOrder n k hk) (unaryCCSplitCNF n k).toCNF [] (prev ++ ext) = true ∧
      ext.foldl (fun acc s => acc + s.obdd.size) 0 ≤
        cMax * (n * (44 * (unaryCCTotalVars n k + 1) ^ 2 * (k + 1))) ∧
      ∀ u : Fin (n + 1),
        getOpt ((prev ++ ext).map OBDDConjStep.obdd) (idxRow u) = some (cntInvOBDD hk u.val cMax) := by
  induction cMax with
  | zero => exact ⟨[], idxZero, by simpa using hv_prev, by simp, fun u => by simpa using hZero u⟩
  | succ c' ih =>
      obtain ⟨ext1, idx1, hv1, hsz1, hidx1⟩ := ih (by omega)
      have hBase1 : getOpt ((prev ++ ext1).map OBDDConjStep.obdd) (idxBase ⟨c' + 1, by omega⟩) =
          some (cntInvOBDD hk 0 (c' + 1)) := by
        rw [List.map_append]; exact getOpt_append_left (hBase ⟨c', by omega⟩)
      obtain ⟨ext2, idx2, hv2, hsz2, hidx2⟩ := buildCntLevelChain hk c' (by omega) n (Nat.le_refl n)
        (prev ++ ext1) hv1 idx1 hidx1 (idxBase ⟨c' + 1, by omega⟩) hBase1
      refine ⟨ext1 ++ ext2, idx2, by simpa [List.append_assoc] using hv2, ?_,
        fun u => by simpa [List.append_assoc] using hidx2 u⟩
      rw [foldl_size_append]
      calc ext1.foldl (fun acc s => acc + s.obdd.size) 0 +
            ext2.foldl (fun acc s => acc + s.obdd.size) 0
          ≤ c' * (n * (44 * (unaryCCTotalVars n k + 1) ^ 2 * (k + 1))) +
              n * (44 * (unaryCCTotalVars n k + 1) ^ 2 * (k + 1)) := Nat.add_le_add hsz1 hsz2
        _ = (c' + 1) * (n * (44 * (unaryCCTotalVars n k + 1) ^ 2 * (k + 1))) := by ring

private def qCount_subproof {n k : Nat} (hk : 2 ≤ k) :
    ConjSubproof (vertexOrder n k hk) (unaryCCSplitCNF n k).toCNF (qCountOBDD hk) :=
  let ord := vertexOrder n k hk
  let clGoal : Clause (unaryCCTotalVars n k) :=
    [⟨uVarCnt n k ⟨n, Nat.lt_succ_self n⟩ ⟨k, Nat.lt_succ_self k⟩, true⟩]
  let dQ := @qCountOBDD n k hk
  let sLast : OBDDConjStep (unaryCCTotalVars n k) :=
    .conjImplies ((buildCntFullGrid hk
      ((buildCntZeroRow hk n (Nat.le_refl n)).1 ++
        (buildCntBaseCol hk k (Nat.le_refl k) (buildCntZeroRow hk n (Nat.le_refl n)).1
          (buildCntZeroRow hk n (Nat.le_refl n)).2.2.2.1).1)
      (buildCntBaseCol hk k (Nat.le_refl k) (buildCntZeroRow hk n (Nat.le_refl n)).1
        (buildCntZeroRow hk n (Nat.le_refl n)).2.2.2.1).2.2.1
      (buildCntZeroRow hk n (Nat.le_refl n)).2.1
      (fun u => by
        rw [List.map_append]
        exact getOpt_append_left ((buildCntZeroRow hk n (Nat.le_refl n)).2.2.2.2.2.2 u))
      (buildCntBaseCol hk k (Nat.le_refl k) (buildCntZeroRow hk n (Nat.le_refl n)).1
        (buildCntZeroRow hk n (Nat.le_refl n)).2.2.2.1).2.1
      (buildCntBaseCol hk k (Nat.le_refl k) (buildCntZeroRow hk n (Nat.le_refl n)).1
        (buildCntZeroRow hk n (Nat.le_refl n)).2.2.2.1).2.2.2.2
      k (Nat.le_refl k)).2.1 ⟨n, Nat.lt_succ_self n⟩) 0 dQ
  let rZ := buildCntZeroRow hk n (Nat.le_refl n)
  let rB := buildCntBaseCol hk k (Nat.le_refl k) rZ.1 rZ.2.2.2.1
  let rG := buildCntFullGrid hk (rZ.1 ++ rB.1) rB.2.2.1 rZ.2.1
    (fun u => by rw [List.map_append]; exact getOpt_append_left (rZ.2.2.2.2.2.2 u))
    rB.2.1 rB.2.2.2.2 k (Nat.le_refl k)
  let cur := rZ.1 ++ rB.1 ++ rG.1
  { steps := cur ++ [sLast]
    nonempty := by simp
    valid := by
      have spQ := qCountOBDD_spec (n := n) hk
      have spCnt := cntInvOBDD_spec (n := n) hk n k (Nat.le_refl n) (Nat.le_refl k)
      have hvG := rG.2.2.1
      rw [obddConjStepsValid_append, show obddConjStepsValid ord (unaryCCSplitCNF n k).toCNF [] cur = true from
        by simpa [cur, List.append_assoc] using hvG, Bool.true_and]
      simp only [List.nil_append, obddConjStepsValid, Bool.and_true, sLast, OBDDConjStep.isValid]
      have hgGoal : getOpt (cur.map OBDDConjStep.obdd) 0 = some (clauseOBDD ord clGoal) := by
        dsimp only [cur]; rw [List.map_append, List.map_append]
        exact getOpt_append_left (getOpt_append_left rZ.2.2.2.2.2.1)
      have hcntG : getOpt (cur.map OBDDConjStep.obdd) (rG.2.1 ⟨n, Nat.lt_succ_self n⟩) =
          some (cntInvOBDD hk n k) := by
        simpa [cur, List.append_assoc] using rG.2.2.2.2 ⟨n, Nat.lt_succ_self n⟩
      dsimp only [getOpt] at hgGoal hcntG ⊢
      rw [hcntG, hgGoal]
      refine Bool.and_eq_true_iff.mpr ⟨spQ.1,
        (obddImpliesPair_iff spCnt.1 (wellOrdered_clauseOBDD ord clGoal) spQ.1).2.mpr fun x h1 h2 => ?_⟩
      have hcl : clGoal.eval x = true := by rw [← evalOBDD_clauseOBDD]; exact h2
      have hxc : x (uVarCnt n k ⟨n, Nat.lt_succ_self n⟩ ⟨k, Nat.lt_succ_self k⟩) = true := by
        simpa [clGoal, Clause.eval, Lit.eval] using hcl
      have hlen := (spCnt.2.2 x).mp h1 hxc
      rw [spQ.2.2 x]
      have hfil : ((List.finRange n).filter fun w => w.val < n && x (uVarQ n k w)) =
          (List.finRange n).filter fun w => x (uVarQ n k w) := by
        congr 1; funext w; simp [w.isLt]
      rw [hfil] at hlen; exact hlen
    last_eq := by simp [sLast, OBDDConjStep.obdd, dQ]
    ord_ok := (qCountOBDD_spec (n := n) hk).1 }

private theorem qCount_subproof_size {n k : Nat} (hk : 2 ≤ k) :
    (qCount_subproof (n := n) hk).totalSize ≤
      100 * (n + 1) * (k + 1) ^ 2 * (unaryCCTotalVars n k + 1) ^ 2 := by
  dsimp only [ConjSubproof.totalSize, qCount_subproof]
  rw [foldl_size_append, foldl_size_append, foldl_size_append]
  have hlast : ∀ (i j : Nat) (D : OBDD (unaryCCTotalVars n k)),
      (OBDDConjStep.conjImplies i j D).obdd = D := fun _ _ _ => rfl
  simp only [List.foldl_cons, List.foldl_nil, hlast, Nat.zero_add,
    (qCountOBDD_spec (n := n) hk).2.1]
  have hrZ := (buildCntZeroRow hk n (Nat.le_refl n)).2.2.2.2.1
  have hrB := (buildCntBaseCol hk k (Nat.le_refl k) (buildCntZeroRow hk n (Nat.le_refl n)).1
    (buildCntZeroRow hk n (Nat.le_refl n)).2.2.2.1).2.2.2.1
  have hrG := (buildCntFullGrid hk
    ((buildCntZeroRow hk n (Nat.le_refl n)).1 ++
      (buildCntBaseCol hk k (Nat.le_refl k) (buildCntZeroRow hk n (Nat.le_refl n)).1
        (buildCntZeroRow hk n (Nat.le_refl n)).2.2.2.1).1)
    (buildCntBaseCol hk k (Nat.le_refl k) (buildCntZeroRow hk n (Nat.le_refl n)).1
      (buildCntZeroRow hk n (Nat.le_refl n)).2.2.2.1).2.2.1
    (buildCntZeroRow hk n (Nat.le_refl n)).2.1
    (fun u => by rw [List.map_append]; exact getOpt_append_left ((buildCntZeroRow hk n (Nat.le_refl n)).2.2.2.2.2.2 u))
    (buildCntBaseCol hk k (Nat.le_refl k) (buildCntZeroRow hk n (Nat.le_refl n)).1
      (buildCntZeroRow hk n (Nat.le_refl n)).2.2.2.1).2.1
    (buildCntBaseCol hk k (Nat.le_refl k) (buildCntZeroRow hk n (Nat.le_refl n)).1
      (buildCntZeroRow hk n (Nat.le_refl n)).2.2.2.1).2.2.2.2
    k (Nat.le_refl k)).2.2.2.1
  set U1 := unaryCCTotalVars n k + 1
  have hU1 : 1 ≤ U1 := by omega
  have hU_sq : U1 ≤ U1 ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left U1 hU1
  have hZ_bound : (n + 2) * (8 * (unaryCCTotalVars n k + 1) * (k + 1)) ≤
      16 * (n + 1) * (k + 1) ^ 2 * U1 ^ 2 := by
    calc (n + 2) * (8 * (unaryCCTotalVars n k + 1) * (k + 1))
        = (n + 2) * (8 * U1 * (k + 1)) := rfl
      _ ≤ (2 * (n + 1)) * (8 * U1 ^ 2 * (k + 1)) := by gcongr; omega
      _ = 16 * (n + 1) * (k + 1) * U1 ^ 2 := by ring
      _ ≤ 16 * (n + 1) * (k + 1) ^ 2 * U1 ^ 2 := by gcongr; nlinarith
  have hZ'' := le_trans hrZ hZ_bound
  have hB_bound : k * (10 * (unaryCCTotalVars n k + 1) * (k + 1)) ≤
      10 * (n + 1) * (k + 1) ^ 2 * U1 ^ 2 := by
    calc k * (10 * (unaryCCTotalVars n k + 1) * (k + 1))
        = k * (10 * U1 * (k + 1)) := rfl
      _ ≤ (k + 1) * (10 * U1 ^ 2 * (k + 1)) := by gcongr; omega
      _ = 10 * (k + 1) ^ 2 * U1 ^ 2 := by ring
      _ ≤ 10 * (n + 1) * (k + 1) ^ 2 * U1 ^ 2 := by gcongr; nlinarith
  have hB'' := le_trans hrB hB_bound
  have hG_bound : k * (n * (44 * (unaryCCTotalVars n k + 1) ^ 2 * (k + 1))) ≤
      44 * (n + 1) * (k + 1) ^ 2 * U1 ^ 2 := by
    calc k * (n * (44 * (unaryCCTotalVars n k + 1) ^ 2 * (k + 1)))
        = k * (n * (44 * U1 ^ 2 * (k + 1))) := rfl
      _ ≤ (k + 1) * ((n + 1) * (44 * U1 ^ 2 * (k + 1))) := by gcongr <;> omega
      _ = 44 * (n + 1) * (k + 1) ^ 2 * U1 ^ 2 := by ring
  have hG'' := le_trans hrG hG_bound
  have hU' : (unaryCCTotalVars n k + 1) * (8 * (k + 1)) ≤ 8 * (n + 1) * (k + 1) ^ 2 * U1 ^ 2 := by
    calc U1 * (8 * (k + 1)) ≤ U1 ^ 2 * (8 * (k + 1)) := Nat.mul_le_mul_right _ hU_sq
      _ = 8 * 1 * (k + 1) * U1 ^ 2 := by ring
      _ ≤ 8 * (n + 1) * (k + 1) ^ 2 * U1 ^ 2 := by gcongr <;> nlinarith
  have h78 := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hZ'' hB'') hG'') hU'
  have hcoeff : 16 * (n + 1) * (k + 1) ^ 2 * U1 ^ 2 + 10 * (n + 1) * (k + 1) ^ 2 * U1 ^ 2 +
      44 * (n + 1) * (k + 1) ^ 2 * U1 ^ 2 + 8 * (n + 1) * (k + 1) ^ 2 * U1 ^ 2 =
      78 * (n + 1) * (k + 1) ^ 2 * U1 ^ 2 := by ring
  exact le_trans (h78.trans_eq hcoeff) (by gcongr; omega)

private def goalTautSubproof {n k : Nat} (hk : 2 ≤ k) {D : OBDD (unaryCCTotalVars n k)}
    (hD : WellOrderedOBDD (vertexOrder n k hk) D = true)
    (htaut : ∀ x : Assignment (unaryCCTotalVars n k), evalOBDD D x = true) :
    ConjSubproof (vertexOrder n k hk) (unaryCCSplitCNF n k).toCNF D :=
  let ord := vertexOrder n k hk
  let clGoal : Clause (unaryCCTotalVars n k) :=
    [⟨uVarCnt n k ⟨n, Nat.lt_succ_self n⟩ ⟨k, Nat.lt_succ_self k⟩, true⟩]
  (ConjSubproof.ofAxiom (mem_goalCnt n k) (wellOrdered_clauseOBDD ord clGoal)
    fun _ h => by rwa [evalOBDD_clauseOBDD]).weaken hD fun x _ => htaut x

private theorem goalTautSubproof_size {n k : Nat} (hk : 2 ≤ k) {D : OBDD (unaryCCTotalVars n k)}
    (hD : WellOrderedOBDD (vertexOrder n k hk) D = true)
    (htaut : ∀ x : Assignment (unaryCCTotalVars n k), evalOBDD D x = true) :
    (goalTautSubproof (n := n) hk hD htaut).totalSize =
      (unaryCCTotalVars n k + 1) * 2 + D.size := by
  simp [goalTautSubproof, clauseOBDD_size]

private def pairConflictOBDD {n k : Nat} (hk : 2 ≤ k) (u v : Fin n) (r : Fin (k - 1)) :
    OBDD (unaryCCTotalVars n k) :=
  clauseOBDD (vertexOrder n k hk)
    [⟨uVarQ n k u, false⟩, ⟨uVarQ n k v, false⟩, ⟨uVarCol n k u r, false⟩, ⟨uVarCol n k v r, false⟩]

private theorem pairConflictOBDD_spec {n k : Nat} (hk : 2 ≤ k) (u v : Fin n) (r : Fin (k - 1)) :
    let D := pairConflictOBDD hk u v r
    WellOrderedOBDD (vertexOrder n k hk) D = true ∧
    D.size = (unaryCCTotalVars n k + 1) * 2 ∧
    ∀ x : Assignment (unaryCCTotalVars n k),
      (evalOBDD D x = true ↔
        !(x (uVarQ n k u) && x (uVarCol n k u r) && (x (uVarQ n k v) && x (uVarCol n k v r))) = true) := by
  intro D
  refine ⟨wellOrdered_clauseOBDD _ _, clauseOBDD_size _ _, fun x => ?_⟩
  dsimp only [D, pairConflictOBDD]
  rw [evalOBDD_clauseOBDD]
  simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Lit.eval, Bool.not_eq_true']
  cases x (uVarQ n k u) <;> cases x (uVarCol n k u r) <;> cases x (uVarQ n k v) <;>
    cases x (uVarCol n k v r) <;> decide

private def pairConflict_subproof {n k : Nat} (hk : 2 ≤ k) {u v : Fin n} (huv : u.val < v.val)
    (r : Fin (k - 1)) :
    ConjSubproof (vertexOrder n k hk) (unaryCCSplitCNF n k).toCNF (pairConflictOBDD hk u v r) :=
  let ord := vertexOrder n k hk
  let clE : Clause (unaryCCTotalVars n k) :=
    [⟨uVarQ n k u, false⟩, ⟨uVarQ n k v, false⟩, ⟨uVarEdge n k u v, true⟩]
  let clC : Clause (unaryCCTotalVars n k) :=
    [⟨uVarCol n k u r, false⟩, ⟨uVarCol n k v r, false⟩, ⟨uVarEdge n k u v, false⟩]
  let pE := ConjSubproof.ofAxiom (mem_edgeCl huv) (wellOrdered_clauseOBDD ord clE)
    fun _ h => by rwa [evalOBDD_clauseOBDD]
  let pC := ConjSubproof.ofAxiom (mem_propCol huv r) (wellOrdered_clauseOBDD ord clC)
    fun _ h => by rwa [evalOBDD_clauseOBDD]
  pE.combine pC (pairConflictOBDD_spec hk u v r).1 fun x h1 h2 => by
    have he1 : clE.eval x = true := by rwa [← evalOBDD_clauseOBDD]
    have he2 : clC.eval x = true := by rwa [← evalOBDD_clauseOBDD]
    rw [(pairConflictOBDD_spec hk u v r).2.2 x]
    simp only [clE, clC, Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Lit.eval] at he1 he2
    cases hq1 : x (uVarQ n k u) <;> cases hc1 : x (uVarCol n k u r) <;>
      cases hq2 : x (uVarQ n k v) <;> cases hc2 : x (uVarCol n k v r) <;>
      cases he : x (uVarEdge n k u v) <;> simp_all

private theorem pairConflict_subproof_size {n k : Nat} (hk : 2 ≤ k) {u v : Fin n}
    (huv : u.val < v.val) (r : Fin (k - 1)) :
    (pairConflict_subproof hk huv r).totalSize = 6 * (unaryCCTotalVars n k + 1) := by
  dsimp only [pairConflict_subproof]
  rw [ConjSubproof.combine_size, ConjSubproof.ofAxiom_size, ConjSubproof.ofAxiom_size,
    clauseOBDD_size, clauseOBDD_size, (pairConflictOBDD_spec hk u v r).2.1]
  ring

private def forbidPrefixOBDD {n k : Nat} (hk : 2 ≤ k) (r : Fin (k - 1)) (v : Fin n) (m' : Nat) :
    OBDD (unaryCCTotalVars n k) :=
  vertexSummaryOBDD hk (by omega : 0 < 3) ⟨0, by omega⟩
    (fun _ => false) (fun _ c => decide (c = r))
    (fun u st hit =>
      if u.val < m' ∧ hit then ⟨max st.val 1, by omega⟩
      else if u.val = v.val ∧ hit ∧ st.val = 1 then ⟨2, by omega⟩
      else st)
    (fun _ _ => false)
    (fun st => decide (st.val < 2))

private theorem forbidPrefixOBDD_spec {n k : Nat} (hk : 2 ≤ k) (r : Fin (k - 1)) (v : Fin n)
    {m' : Nat} (hm : m' ≤ v.val) :
    let D := forbidPrefixOBDD hk r v m'
    WellOrderedOBDD (vertexOrder n k hk) D = true ∧
    D.size = (unaryCCTotalVars n k + 1) * 24 ∧
    ∀ x : Assignment (unaryCCTotalVars n k),
      (evalOBDD D x = true ↔
        ∀ w : Fin n, w.val < m' →
          !(x (uVarQ n k w) && x (uVarCol n k w r) && (x (uVarQ n k v) && x (uVarCol n k v r))) = true) := by
  intro D
  have hsp := vertexSummaryOBDD_spec (n := n) (k := k) (S := 3) hk (by omega) ⟨0, by omega⟩
    (fun _ => false) (fun _ c => decide (c = r))
    (fun u st hit =>
      if u.val < m' ∧ hit then ⟨max st.val 1, by omega⟩
      else if u.val = v.val ∧ hit ∧ st.val = 1 then ⟨2, by omega⟩
      else st)
    (fun _ _ => false)
    (fun st => decide (st.val < 2))
  refine ⟨hsp.1, hsp.2.1, fun x => ?_⟩
  have hx := hsp.2.2 x
  dsimp only [D, forbidPrefixOBDD] at hx ⊢
  rw [hx]
  have hhit_eq : ∀ w : Fin n,
      vertexHit (fun _ => false) (fun _ c => decide (c = r)) x w =
        (x (uVarQ n k w) && x (uVarCol n k w r)) := by
    intro w; dsimp only [vertexHit]; rw [Bool.false_or]
    have hany : ((List.finRange (k - 1)).any fun c => decide (c = r) && x (uVarCol n k w c)) =
        x (uVarCol n k w r) := by
      cases hcr : x (uVarCol n k w r)
      · rw [List.any_eq_false]; intro c _; dcases h : c = r
        · subst h; simp [hcr]
        · simp [h]
      · rw [List.any_eq_true]; exact ⟨r, List.mem_finRange r, by simp [hcr]⟩
    rw [hany]
  let hitF : Fin n → Bool := fun w => x (uVarQ n k w) && x (uVarCol n k w r)
  let stepC := fun (st : Fin 3) (u : Fin n) =>
    if u.val < m' ∧ hitF u = true then ⟨max st.val 1, by omega⟩
    else if u.val = v.val ∧ hitF u = true ∧ st.val = 1 then ⟨2, by omega⟩
    else st
  have hfold_pre : ∀ (ls : List (Fin n)) (init : Fin 3),
      (∀ u ∈ ls, u.val < v.val) → init.val ≤ 1 →
      let res := ls.foldl stepC init
      res.val ≤ 1 ∧ (res.val = 1 ↔ init.val = 1 ∨ ∃ u ∈ ls, u.val < m' ∧ hitF u = true) := by
    intro ls; induction ls with
    | nil => intro init _ hi; exact ⟨hi, ⟨fun h => Or.inl h, fun h => h.elim id (fun ⟨_, hm, _⟩ => by cases hm)⟩⟩
    | cons u us ih =>
        intro init hlt hi
        have huv : u.val ≠ v.val := Nat.ne_of_lt (hlt u List.mem_cons_self)
        have hstep : stepC init u =
            if u.val < m' ∧ hitF u = true then ⟨max init.val 1, by omega⟩ else init := by
          dsimp only [stepC]; dcases hm1 : u.val < m' ∧ hitF u = true
          · simp [hm1]
          · simp [hm1, huv]
        rw [List.foldl_cons, hstep]
        dcases hm1 : u.val < m' ∧ hitF u = true
        · have heq1 : max init.val 1 = 1 := by omega
          have hif_t : (if u.val < m' ∧ hitF u = true then (⟨max init.val 1, by omega⟩ : Fin 3) else init) =
              ⟨1, by omega⟩ := by
            simp only [hm1, ↓reduceIte]
            exact Fin.ext heq1
          rw [hif_t]
          have hsub := ih ⟨1, by omega⟩ (fun w hw => hlt w (List.mem_cons_of_mem _ hw)) (Nat.le_refl 1)
          refine ⟨hsub.1, hsub.2.trans ?_⟩
          exact ⟨fun _ => Or.inr ⟨u, List.mem_cons_self, hm1⟩, fun _ => Or.inl rfl⟩
        · have hif_f : (if u.val < m' ∧ hitF u = true then (⟨max init.val 1, by omega⟩ : Fin 3) else init) =
              init := by
            simp only [hm1, ↓reduceIte]
          rw [hif_f]
          have hsub := ih init (fun w hw => hlt w (List.mem_cons_of_mem _ hw)) hi
          refine ⟨hsub.1, hsub.2.trans ?_⟩
          constructor
          · rintro (h | ⟨w, hw, hwm, hwh⟩)
            · exact Or.inl h
            · exact Or.inr ⟨w, List.mem_cons_of_mem _ hw, hwm, hwh⟩
          · rintro (h | ⟨w, hw, hwm, hwh⟩)
            · exact Or.inl h
            · rcases List.mem_cons.mp hw with rfl | hws
              · exact False.elim (hm1 ⟨hwm, hwh⟩)
              · exact Or.inr ⟨w, hws, hwm, hwh⟩
  have hfold_post : ∀ (ls : List (Fin n)) (init : Fin 3),
      (∀ u ∈ ls, v.val < u.val) → ls.foldl stepC init = init := by
    intro ls; induction ls with
    | nil => intro init _; rfl
    | cons u us ih =>
        intro init hgt
        have h1 := hgt u List.mem_cons_self
        have hstep : stepC init u = init := by
          dsimp only [stepC]
          simp only [show ¬ (u.val < m' ∧ hitF u = true) by omega,
            show ¬ (u.val = v.val ∧ hitF u = true ∧ init.val = 1) by omega, ↓reduceIte]
        rw [List.foldl_cons, hstep, ih init (fun w hw => hgt w (List.mem_cons_of_mem _ hw))]
  have hsplit : List.finRange n =
      (List.finRange n).take v.val ++ v :: (List.finRange n).drop (v.val + 1) := by
    have ht := List.take_append_drop v.val (List.finRange n)
    have hvn : v.val < n := v.isLt
    have hd : (List.finRange n).drop v.val = v :: (List.finRange n).drop (v.val + 1) := by
      rw [List.drop_eq_getElem_cons (by simp : v.val < (List.finRange n).length)]
      congr 1; simp [Fin.ext_iff]
    rw [hd] at ht; exact ht.symm
  have hstep_eq : (fun (st : Fin 3) (u : Fin n) =>
      if u.val < m' ∧ vertexHit (fun _ => false) (fun _ c => decide (c = r)) x u = true then
        ⟨max st.val 1, by omega⟩
      else if u.val = v.val ∧ vertexHit (fun _ => false) (fun _ c => decide (c = r)) x u = true ∧ st.val = 1 then
        ⟨2, by omega⟩
      else st) = stepC := by
    funext st u; dsimp only [stepC, hitF]; rw [hhit_eq u]
  rw [hstep_eq, hsplit, List.foldl_append, List.foldl_cons]
  have hpre_lt : ∀ u ∈ (List.finRange n).take v.val, u.val < v.val := by
    intro u hu; obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hu
    rw [List.length_take, List.length_finRange] at hi
    rw [List.getElem_take, List.getElem_finRange] at heq
    have : u.val = i := congrArg Fin.val heq.symm; omega
  have hpost_gt : ∀ u ∈ (List.finRange n).drop (v.val + 1), v.val < u.val := by
    intro u hu; obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hu
    have : u.val = v.val + 1 + i := by
      rw [← heq, List.getElem_drop, List.getElem_finRange]; simp
    omega
  have hp := hfold_pre ((List.finRange n).take v.val) ⟨0, by omega⟩ hpre_lt (Nat.zero_le 1)
  set pre := ((List.finRange n).take v.val).foldl stepC ⟨0, by omega⟩
  have hv_step : stepC pre v =
      if hitF v = true ∧ pre.val = 1 then ⟨2, by omega⟩ else pre := by
    dsimp only [stepC]
    simp only [show ¬ (v.val < m' ∧ hitF v = true) by omega, true_and, ↓reduceIte]
  rw [hv_step, hfold_post _ _ hpost_gt]
  have hpre1 : pre.val = 1 ↔ ∃ w : Fin n, w.val < m' ∧ hitF w = true := by
    rw [hp.2]
    refine ⟨fun h => h.elim (fun h0 => by cases h0) (fun ⟨w, _, hwm, hwh⟩ => ⟨w, hwm, hwh⟩),
      fun ⟨w, hwm, hwh⟩ => Or.inr ⟨w, ?_, hwm, hwh⟩⟩
    have hw_mem : w ∈ List.finRange n := List.mem_finRange w
    rw [← List.take_append_drop v.val (List.finRange n)] at hw_mem
    rcases List.mem_append.mp hw_mem with htk | hdr
    · exact htk
    · obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hdr
      have : w.val = v.val + i := by
        rw [← heq, List.getElem_drop, List.getElem_finRange]; simp
      omega
  have hlt2_iff : ((if hitF v = true ∧ pre.val = 1 then (⟨2, by omega⟩ : Fin 3) else pre).val < 2) ↔
      ¬ (hitF v = true ∧ pre.val = 1) := by
    dcases hc : hitF v = true ∧ pre.val = 1
    · simp [hc]
    · have hle := hp.1; simp [hc]; omega
  constructor
  · intro ⟨hdec, _⟩ w hwm
    rw [decide_eq_true_eq, hlt2_iff, hpre1] at hdec
    by_contra hbad
    have hb : hitF w = true ∧ hitF v = true := by
      dsimp only [hitF]
      cases hq1 : x (uVarQ n k w) <;> cases hc1 : x (uVarCol n k w r) <;>
        cases hq2 : x (uVarQ n k v) <;> cases hc2 : x (uVarCol n k v r) <;>
        simp only [hq1, hc1, hq2, hc2, Bool.true_and, Bool.false_and, Bool.and_false,
          Bool.and_true, Bool.not_true, Bool.not_false] at hbad ⊢ <;>
        try contradiction
      exact ⟨trivial, trivial⟩
    exact hdec ⟨hb.2, ⟨w, hwm, hb.1⟩⟩
  · intro hall
    refine ⟨?_, fun _ _ _ => rfl⟩
    rw [decide_eq_true_eq, hlt2_iff, hpre1]
    intro ⟨hv_hit, w, hwm, hw_hit⟩
    have := hall w hwm
    dsimp only [hitF] at hw_hit hv_hit
    rw [hw_hit, hv_hit] at this; cases this

private def forbidPrefix_subproof {n k : Nat} (hk : 2 ≤ k) (r : Fin (k - 1)) (v : Fin n) :
    (m' : Nat) → m' ≤ v.val →
    ConjSubproof (vertexOrder n k hk) (unaryCCSplitCNF n k).toCNF (forbidPrefixOBDD hk r v m')
  | 0, _ =>
      goalTautSubproof hk (forbidPrefixOBDD_spec hk r v (Nat.zero_le v.val)).1 fun x =>
        (forbidPrefixOBDD_spec hk r v (Nat.zero_le v.val)).2.2 x |>.mpr fun _ hw =>
          absurd hw (Nat.not_lt_zero _)
  | m'' + 1, hm =>
      let prev := forbidPrefix_subproof hk r v m'' (by omega)
      let pPair := pairConflict_subproof hk (u := ⟨m'', by omega⟩) (v := v) (by simp; omega) r
      prev.combine pPair (forbidPrefixOBDD_spec hk r v hm).1 fun x h1 h2 => by
        rw [(forbidPrefixOBDD_spec hk r v (by omega)).2.2 x] at h1
        rw [(pairConflictOBDD_spec hk ⟨m'', by omega⟩ v r).2.2 x] at h2
        rw [(forbidPrefixOBDD_spec hk r v hm).2.2 x]
        intro w hw
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hw) with hlt | heq
        · exact h1 w hlt
        · have hweq : w = ⟨m'', by omega⟩ := Fin.ext heq
          rw [hweq]; exact h2

private theorem forbidPrefix_subproof_size {n k : Nat} (hk : 2 ≤ k) (r : Fin (k - 1)) (v : Fin n)
    (m' : Nat) (hm : m' ≤ v.val) :
    (forbidPrefix_subproof hk r v m' hm).totalSize ≤
      (m' + 1) * (30 * (unaryCCTotalVars n k + 1)) := by
  induction m' with
  | zero =>
      dsimp only [forbidPrefix_subproof]
      rw [goalTautSubproof_size (n := n), (forbidPrefixOBDD_spec hk r v (Nat.zero_le v.val)).2.1]
      omega
  | succ m'' ih =>
      dsimp only [forbidPrefix_subproof]
      rw [ConjSubproof.combine_size, pairConflict_subproof_size,
        (forbidPrefixOBDD_spec hk r v hm).2.1]
      have hsub := ih (by omega)
      calc (forbidPrefix_subproof hk r v m'' (by omega)).totalSize +
            6 * (unaryCCTotalVars n k + 1) + (unaryCCTotalVars n k + 1) * 24
          ≤ (m'' + 1) * (30 * (unaryCCTotalVars n k + 1)) + 30 * (unaryCCTotalVars n k + 1) := by
            have := Nat.add_le_add_right hsub (6 * (unaryCCTotalVars n k + 1) +
              (unaryCCTotalVars n k + 1) * 24)
            omega
        _ = (m'' + 1 + 1) * (30 * (unaryCCTotalVars n k + 1)) := by ring

private def atMostOnePrefixOBDD {n k : Nat} (hk : 2 ≤ k) (r : Fin (k - 1)) (m : Nat) :
    OBDD (unaryCCTotalVars n k) :=
  vertexSummaryOBDD hk (by omega : 0 < 3) ⟨0, by omega⟩
    (fun _ => false) (fun _ c => decide (c = r))
    (fun u st hit => if u.val < m ∧ hit then ⟨min (st.val + 1) 2, by omega⟩ else st)
    (fun _ _ => false)
    (fun st => decide (st.val ≤ 1))

private theorem atMostOnePrefixOBDD_spec {n k : Nat} (hk : 2 ≤ k) (r : Fin (k - 1)) (m : Nat) :
    let D := atMostOnePrefixOBDD hk r m
    WellOrderedOBDD (vertexOrder n k hk) D = true ∧
    D.size = (unaryCCTotalVars n k + 1) * 24 ∧
    ∀ x : Assignment (unaryCCTotalVars n k),
      (evalOBDD D x = true ↔
        ((List.finRange n).filter fun w =>
          w.val < m && (x (uVarQ n k w) && x (uVarCol n k w r))).length ≤ 1) := by
  intro D
  have hsp := vertexSummaryOBDD_spec (n := n) (k := k) (S := 3) hk (by omega) ⟨0, by omega⟩
    (fun _ => false) (fun _ c => decide (c = r))
    (fun u st hit => if u.val < m ∧ hit then ⟨min (st.val + 1) 2, by omega⟩ else st)
    (fun _ _ => false)
    (fun st => decide (st.val ≤ 1))
  refine ⟨hsp.1, hsp.2.1, fun x => ?_⟩
  have hx := hsp.2.2 x
  dsimp only [D, atMostOnePrefixOBDD] at hx ⊢
  rw [hx]
  have hhit_eq : ∀ w : Fin n,
      vertexHit (fun _ => false) (fun _ c => decide (c = r)) x w =
        (x (uVarQ n k w) && x (uVarCol n k w r)) := by
    intro w; dsimp only [vertexHit]; rw [Bool.false_or]
    have hany : ((List.finRange (k - 1)).any fun c => decide (c = r) && x (uVarCol n k w c)) =
        x (uVarCol n k w r) := by
      cases hcr : x (uVarCol n k w r)
      · rw [List.any_eq_false]; intro c _; dcases h : c = r
        · subst h; simp [hcr]
        · simp [h]
      · rw [List.any_eq_true]; exact ⟨r, List.mem_finRange r, by simp [hcr]⟩
    rw [hany]
  have hfold_eq : ∀ (ls : List (Fin n)) (init : Fin 3),
      (ls.foldl (fun st u =>
        if u.val < m ∧ vertexHit (fun _ => false) (fun _ c => decide (c = r)) x u then
          ⟨min (st.val + 1) 2, by omega⟩
        else st) init).val =
        min (init.val + (ls.filter fun w => w.val < m && (x (uVarQ n k w) && x (uVarCol n k w r))).length) 2 := by
    intro ls; induction ls with
    | nil => intro init; simp; omega
    | cons w ws ih =>
        intro init
        simp only [List.foldl_cons, hhit_eq w, List.filter_cons]
        dcases hcond : (w.val < m && (x (uVarQ n k w) && x (uVarCol n k w r))) = true
        · have hwa : w.val < m ∧ (x (uVarQ n k w) && x (uVarCol n k w r)) = true := by
            simpa [Bool.and_eq_true] using hcond
          simp only [List.filter_cons, hcond, ↓reduceIte, List.length_cons]
          simp only [hwa, and_self, ↓reduceIte, ih]
          omega
        · have hb : (decide (w.val < m) && (x (uVarQ n k w) && x (uVarCol n k w r))) = false :=
            Bool.eq_false_iff.mpr hcond
          have hwa : ¬ (w.val < m ∧ (x (uVarQ n k w) && x (uVarCol n k w r)) = true) := by
            simpa [Bool.and_eq_true] using hcond
          simp only [List.filter_cons, hb, Bool.false_eq_true, ↓reduceIte]
          simp only [hwa, ↓reduceIte, ih]
  have hst := hfold_eq (List.finRange n) ⟨0, by omega⟩
  rw [Nat.zero_add] at hst
  constructor
  · intro ⟨hdec, _⟩
    simp only [decide_eq_true_eq, hst] at hdec; omega
  · intro hlen
    refine ⟨?_, fun _ _ _ => rfl⟩
    simp only [decide_eq_true_eq, hst]; omega

private def singleColorAtMostOnce_subproof {n k : Nat} (hk : 2 ≤ k) (r : Fin (k - 1)) :
    (m : Nat) → m ≤ n →
    ConjSubproof (vertexOrder n k hk) (unaryCCSplitCNF n k).toCNF (atMostOnePrefixOBDD hk r m)
  | 0, _ =>
      goalTautSubproof hk (atMostOnePrefixOBDD_spec hk r 0).1 fun x =>
        (atMostOnePrefixOBDD_spec hk r 0).2.2 x |>.mpr (by simp)
  | m' + 1, hm =>
      let pPrev := singleColorAtMostOnce_subproof hk r m' (by omega)
      let pForbid := forbidPrefix_subproof hk r ⟨m', hm⟩ m' (Nat.le_refl m')
      pPrev.combine pForbid (atMostOnePrefixOBDD_spec hk r (m' + 1)).1 fun x h1 h2 => by
        rw [(atMostOnePrefixOBDD_spec hk r m').2.2 x] at h1
        rw [(forbidPrefixOBDD_spec hk r ⟨m', hm⟩ (Nat.le_refl m')).2.2 x] at h2
        rw [(atMostOnePrefixOBDD_spec hk r (m' + 1)).2.2 x]
        rw [filter_take_succ_lt _ m' hm]
        cases hhit : x (uVarQ n k ⟨m', hm⟩) && x (uVarCol n k ⟨m', hm⟩ r)
        · simp only [hhit, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; exact h1
        · simp only [hhit, ↓reduceIte]
          have hfil_zero : ((List.finRange n).filter fun w =>
              w.val < m' && (x (uVarQ n k w) && x (uVarCol n k w r))).length = 0 := by
            rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
            intro w _ hw
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
            have hb := h2 w hw.1
            simp only [hw.2.1, hw.2.2, hhit] at hb; cases hb
          omega

private theorem singleColorAtMostOnce_subproof_size {n k : Nat} (hk : 2 ≤ k) (r : Fin (k - 1))
    (m : Nat) (hm : m ≤ n) :
    (singleColorAtMostOnce_subproof hk r m hm).totalSize ≤
      (m + 1) ^ 2 * (54 * (unaryCCTotalVars n k + 1)) := by
  induction m with
  | zero =>
      dsimp only [singleColorAtMostOnce_subproof]
      rw [goalTautSubproof_size (n := n), (atMostOnePrefixOBDD_spec hk r 0).2.1]
      omega
  | succ m' ih =>
      dsimp only [singleColorAtMostOnce_subproof]
      rw [ConjSubproof.combine_size, (atMostOnePrefixOBDD_spec hk r (m' + 1)).2.1]
      have h1 := ih (by omega)
      have h2 := forbidPrefix_subproof_size hk r ⟨m', hm⟩ m' (Nat.le_refl m')
      have h24 : (unaryCCTotalVars n k + 1) * 24 = 24 * (unaryCCTotalVars n k + 1) := by ring
      rw [h24]
      calc (singleColorAtMostOnce_subproof hk r m' (by omega)).totalSize +
            (forbidPrefix_subproof hk r ⟨m', hm⟩ m' (Nat.le_refl m')).totalSize +
            24 * (unaryCCTotalVars n k + 1)
          ≤ (m' + 1) ^ 2 * (54 * (unaryCCTotalVars n k + 1)) +
              (m' + 1) * (30 * (unaryCCTotalVars n k + 1)) + 24 * (unaryCCTotalVars n k + 1) := by
            apply Nat.add_le_add (Nat.add_le_add h1 h2) (Nat.le_refl _)
        _ ≤ (m' + 1 + 1) ^ 2 * (54 * (unaryCCTotalVars n k + 1)) := by
            nlinarith

private def colBoundedSumOBDD {n k : Nat} (hk : 2 ≤ k) (r : Nat) :
    OBDD (unaryCCTotalVars n k) :=
  vertexSummaryOBDD hk (by omega : 0 < k + 1) ⟨0, by omega⟩
    (fun _ => false) (fun _ c => decide (c.val < r))
    (fun _ st hit => if hit then ⟨min (st.val + 1) k, by omega⟩ else st)
    (fun _ _ => false)
    (fun st => decide (st.val ≤ r))

private theorem colBoundedSumOBDD_spec {n k : Nat} (hk : 2 ≤ k) (r : Nat) (hr : r ≤ k - 1) :
    let D := colBoundedSumOBDD hk r
    WellOrderedOBDD (vertexOrder n k hk) D = true ∧
    D.size = (unaryCCTotalVars n k + 1) * (8 * (k + 1)) ∧
    ∀ x : Assignment (unaryCCTotalVars n k),
      (evalOBDD D x = true ↔
        ((List.finRange n).filter fun w =>
          x (uVarQ n k w) &&
            ((List.finRange (k - 1)).any fun c => decide (c.val < r) && x (uVarCol n k w c))).length ≤ r) := by
  intro D
  have hsp := vertexSummaryOBDD_spec (n := n) (k := k) (S := k + 1) hk (by omega) ⟨0, by omega⟩
    (fun _ => false) (fun _ c => decide (c.val < r))
    (fun _ st hit => if hit then ⟨min (st.val + 1) k, by omega⟩ else st)
    (fun _ _ => false)
    (fun st => decide (st.val ≤ r))
  refine ⟨hsp.1, hsp.2.1, fun x => ?_⟩
  have hx := hsp.2.2 x
  dsimp only [D, colBoundedSumOBDD] at hx ⊢
  rw [hx]
  let pred : Fin n → Bool := fun w =>
    x (uVarQ n k w) && ((List.finRange (k - 1)).any fun c => decide (c.val < r) && x (uVarCol n k w c))
  have hhit : ∀ w : Fin n, vertexHit (fun _ => false) (fun _ c => decide (c.val < r)) x w = pred w := by
    intro w; simp [vertexHit, pred]
  have hfold_eq : ∀ (ls : List (Fin n)) (init : Fin (k + 1)),
      (ls.foldl (fun st u =>
        if vertexHit (fun _ => false) (fun _ c => decide (c.val < r)) x u then
          ⟨min (st.val + 1) k, by omega⟩
        else st) init).val = min (init.val + (ls.filter pred).length) k := by
    intro ls; induction ls with
    | nil => intro init; simp; omega
    | cons w ws ih =>
        intro init
        simp only [List.foldl_cons, hhit w, List.filter_cons]
        cases hcond : pred w
        · simp only [Bool.false_eq_true, ↓reduceIte, ih]
        · simp only [↓reduceIte, List.length_cons, ih]; omega
  have hst := hfold_eq (List.finRange n) ⟨0, by omega⟩
  rw [Nat.zero_add] at hst
  dsimp only [pred] at hst
  constructor
  · intro ⟨hdec, _⟩
    simp only [decide_eq_true_eq, hst] at hdec; omega
  · intro hlen
    refine ⟨?_, fun _ _ _ => rfl⟩
    simp only [decide_eq_true_eq, hst]; omega

private theorem filter_or_length_le {α : Type} (ls : List α) (p q : α → Bool) :
    (ls.filter fun a => p a || q a).length ≤ (ls.filter p).length + (ls.filter q).length := by
  induction ls with
  | nil => simp
  | cons a as ih =>
      simp only [List.filter_cons]
      cases hp : p a <;> cases hq : q a <;> simp <;> omega

private def colBoundedSum_subproof {n k : Nat} (hk : 2 ≤ k) :
    (r : Nat) → r ≤ k - 1 →
    ConjSubproof (vertexOrder n k hk) (unaryCCSplitCNF n k).toCNF (colBoundedSumOBDD hk r)
  | 0, _ =>
      goalTautSubproof hk (colBoundedSumOBDD_spec hk 0 (Nat.zero_le _)).1 fun x =>
        (colBoundedSumOBDD_spec hk 0 (Nat.zero_le _)).2.2 x |>.mpr (by simp)
  | r' + 1, hr =>
      let pPrev := colBoundedSum_subproof hk r' (by omega)
      let pCol := singleColorAtMostOnce_subproof hk ⟨r', by omega⟩ n (Nat.le_refl n)
      pPrev.combine pCol (colBoundedSumOBDD_spec hk (r' + 1) hr).1 fun x h1 h2 => by
        rw [(colBoundedSumOBDD_spec hk r' (by omega)).2.2 x] at h1
        rw [(atMostOnePrefixOBDD_spec hk ⟨r', by omega⟩ n).2.2 x] at h2
        rw [(colBoundedSumOBDD_spec hk (r' + 1) hr).2.2 x]
        let pA : Fin n → Bool := fun w =>
          x (uVarQ n k w) && ((List.finRange (k - 1)).any fun c => decide (c.val < r') && x (uVarCol n k w c))
        let pB : Fin n → Bool := fun w => x (uVarQ n k w) && x (uVarCol n k w ⟨r', by omega⟩)
        have hor_eq : ((List.finRange n).filter fun w =>
            x (uVarQ n k w) && ((List.finRange (k - 1)).any fun c =>
              decide (c.val < r' + 1) && x (uVarCol n k w c))) =
            (List.finRange n).filter fun w => pA w || pB w := by
          congr 1; funext w
          dsimp only [pA, pB]
          cases hq : x (uVarQ n k w)
          · simp
          · simp only [Bool.true_and]
            rw [Bool.eq_iff_iff]; simp only [Bool.or_eq_true, List.any_eq_true, List.mem_finRange,
              Bool.and_eq_true, decide_eq_true_eq, true_and]
            constructor
            · rintro ⟨c, hc, hcx⟩
              rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hc) with hlt | heq
              · exact Or.inl ⟨c, hlt, hcx⟩
              · exact Or.inr (by have hce : c = ⟨r', by omega⟩ := Fin.ext heq; rwa [← hce])
            · rintro (⟨c, hlt, hcx⟩ | hrx)
              · exact ⟨c, Nat.lt_succ_of_lt hlt, hcx⟩
              · exact ⟨⟨r', by omega⟩, Nat.lt_succ_self _, hrx⟩
        have hB_le : ((List.finRange n).filter pB).length ≤ 1 := by
          have hfil : ((List.finRange n).filter fun w =>
              w.val < n && (x (uVarQ n k w) && x (uVarCol n k w ⟨r', by omega⟩))) =
              (List.finRange n).filter pB := by
            congr 1; funext w; simp [pB, w.isLt]
          rw [← hfil]; exact h2
        rw [hor_eq]
        exact (filter_or_length_le (List.finRange n) pA pB).trans (Nat.add_le_add h1 hB_le)

private theorem colBoundedSum_subproof_size {n k : Nat} (hk : 2 ≤ k) (r : Nat) (hr : r ≤ k - 1) :
    (colBoundedSum_subproof (n := n) hk r hr).totalSize ≤
      (r + 1) * ((n + 1) ^ 2 * (unaryCCTotalVars n k + 1) * (64 + 8 * (k + 1))) := by
  induction r with
  | zero =>
      dsimp only [colBoundedSum_subproof]
      rw [goalTautSubproof_size (n := n), (colBoundedSumOBDD_spec hk 0 (Nat.zero_le _)).2.1]
      set U1 := unaryCCTotalVars n k + 1
      calc U1 * 2 + U1 * (8 * (k + 1)) = 1 * (1 ^ 2 * U1 * (2 + 8 * (k + 1))) := by ring
        _ ≤ (0 + 1) * ((n + 1) ^ 2 * U1 * (64 + 8 * (k + 1))) := by
            gcongr <;> nlinarith
  | succ r' ih =>
      dsimp only [colBoundedSum_subproof]
      rw [ConjSubproof.combine_size, (colBoundedSumOBDD_spec hk (r' + 1) hr).2.1]
      have h1 := ih (by omega)
      have h2 := singleColorAtMostOnce_subproof_size hk ⟨r', by omega⟩ n (Nat.le_refl n)
      set U1 := unaryCCTotalVars n k + 1
      have hU : (n + 1) ^ 2 * (54 * U1) + U1 * (8 * (k + 1)) ≤
          (n + 1) ^ 2 * U1 * (64 + 8 * (k + 1)) := by
        have h1n : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow 2 (n + 1) (Nat.succ_pos n)
        calc (n + 1) ^ 2 * (54 * U1) + U1 * (8 * (k + 1))
            ≤ (n + 1) ^ 2 * U1 * 54 + (n + 1) ^ 2 * U1 * (8 * (k + 1)) := by
              apply Nat.add_le_add (Nat.le_of_eq (by ring))
              calc U1 * (8 * (k + 1)) = 1 * U1 * (8 * (k + 1)) := by ring
                _ ≤ (n + 1) ^ 2 * U1 * (8 * (k + 1)) := by gcongr
          _ ≤ (n + 1) ^ 2 * U1 * (64 + 8 * (k + 1)) := by nlinarith
      calc (colBoundedSum_subproof (n := n) hk r' (by omega)).totalSize +
            (singleColorAtMostOnce_subproof hk ⟨r', by omega⟩ n (Nat.le_refl n)).totalSize +
            U1 * (8 * (k + 1))
          ≤ (r' + 1) * ((n + 1) ^ 2 * U1 * (64 + 8 * (k + 1))) +
              ((n + 1) ^ 2 * (54 * U1) + U1 * (8 * (k + 1))) := by
            have := Nat.add_le_add h1 h2; omega
        _ ≤ (r' + 1) * ((n + 1) ^ 2 * U1 * (64 + 8 * (k + 1))) +
              (n + 1) ^ 2 * U1 * (64 + 8 * (k + 1)) := Nat.add_le_add_left hU _
        _ = (r' + 1 + 1) * ((n + 1) ^ 2 * U1 * (64 + 8 * (k + 1))) := by ring

private def qUpperOBDD {n k : Nat} (hk : 2 ≤ k) (m : Nat) : OBDD (unaryCCTotalVars n k) :=
  vertexSummaryOBDD hk (by omega : 0 < k + 1) ⟨0, by omega⟩
    (fun w => decide (w.val < m)) (fun _ _ => true)
    (fun _ st hit => if hit then ⟨min (st.val + 1) k, by omega⟩ else st)
    (fun _ _ => false)
    (fun st => decide (st.val ≤ k - 1))

private theorem qUpperOBDD_spec {n k : Nat} (hk : 2 ≤ k) (m : Nat) :
    let D := @qUpperOBDD n k hk m
    WellOrderedOBDD (vertexOrder n k hk) D = true ∧
    D.size = (unaryCCTotalVars n k + 1) * (8 * (k + 1)) ∧
    ∀ x : Assignment (unaryCCTotalVars n k),
      (evalOBDD D x = true ↔
        ((List.finRange n).filter fun w =>
          x (uVarQ n k w) &&
            (decide (w.val < m) || (List.finRange (k - 1)).any fun c => x (uVarCol n k w c))).length ≤ k - 1) := by
  intro D
  have hsp := vertexSummaryOBDD_spec (n := n) (k := k) (S := k + 1) hk (by omega) ⟨0, by omega⟩
    (fun w => decide (w.val < m)) (fun _ _ => true)
    (fun _ st hit => if hit then ⟨min (st.val + 1) k, by omega⟩ else st)
    (fun _ _ => false)
    (fun st => decide (st.val ≤ k - 1))
  refine ⟨hsp.1, hsp.2.1, fun x => ?_⟩
  have hx := hsp.2.2 x
  dsimp only [D, qUpperOBDD] at hx ⊢
  rw [hx]
  let pred : Fin n → Bool := fun w =>
    x (uVarQ n k w) && (decide (w.val < m) || (List.finRange (k - 1)).any fun c => x (uVarCol n k w c))
  have hhit : ∀ w : Fin n,
      vertexHit (fun w => decide (w.val < m)) (fun _ _ => true) x w = pred w := by
    intro w; simp [vertexHit, pred]
  have hfold_eq : ∀ (ls : List (Fin n)) (init : Fin (k + 1)),
      (ls.foldl (fun st u =>
        if vertexHit (fun w => decide (w.val < m)) (fun _ _ => true) x u then
          ⟨min (st.val + 1) k, by omega⟩
        else st) init).val = min (init.val + (ls.filter pred).length) k := by
    intro ls; induction ls with
    | nil => intro init; simp; omega
    | cons w ws ih =>
        intro init
        simp only [List.foldl_cons, hhit w, List.filter_cons]
        cases hc : pred w
        · simp only [Bool.false_eq_true, ↓reduceIte, ih]
        · simp only [↓reduceIte, List.length_cons, ih]; omega
  have hst := hfold_eq (List.finRange n) ⟨0, by omega⟩
  rw [Nat.zero_add] at hst
  dsimp only [pred] at hst
  constructor
  · intro ⟨hdec, _⟩
    simp only [decide_eq_true_eq, hst] at hdec; omega
  · intro hlen
    refine ⟨?_, fun _ _ _ => rfl⟩
    simp only [decide_eq_true_eq, hst]; omega

private def qUpper_subproof {n k : Nat} (hk : 2 ≤ k) :
    (m : Nat) → m ≤ n →
    ConjSubproof (vertexOrder n k hk) (unaryCCSplitCNF n k).toCNF (qUpperOBDD hk m)
  | 0, _ =>
      let pBase := colBoundedSum_subproof (n := n) hk (k - 1) (Nat.le_refl _)
      pBase.weaken (qUpperOBDD_spec hk 0).1 fun x hx => by
        rw [(colBoundedSumOBDD_spec hk (k - 1) (Nat.le_refl _)).2.2 x] at hx
        rw [(qUpperOBDD_spec hk 0).2.2 x]
        have heq : ((List.finRange n).filter fun w =>
            x (uVarQ n k w) && (decide (w.val < 0) ||
              (List.finRange (k - 1)).any fun c => x (uVarCol n k w c))) =
            (List.finRange n).filter fun w =>
              x (uVarQ n k w) && ((List.finRange (k - 1)).any fun c =>
                decide (c.val < k - 1) && x (uVarCol n k w c)) := by
          congr 1; funext w; simp [Nat.not_lt_zero, Fin.isLt]
        rwa [heq]
  | m' + 1, hm =>
      let pPrev := qUpper_subproof hk m' (by omega)
      let ord := vertexOrder n k hk
      let uFin : Fin n := ⟨m', hm⟩
      let clTot : Clause (unaryCCTotalVars n k) :=
        (List.finRange (k - 1)).map fun c => ⟨uVarCol n k uFin c, true⟩
      let pTot := ConjSubproof.ofAxiom (mem_totCol uFin) (wellOrdered_clauseOBDD ord clTot)
        fun _ h => by rwa [evalOBDD_clauseOBDD]
      pPrev.combine pTot (qUpperOBDD_spec hk (m' + 1)).1 fun x h1 h2 => by
        rw [(qUpperOBDD_spec hk m').2.2 x] at h1
        rw [(qUpperOBDD_spec hk (m' + 1)).2.2 x]
        have hcl : clTot.eval x = true := by rwa [← evalOBDD_clauseOBDD]
        have hcol_ex : ((List.finRange (k - 1)).any fun c => x (uVarCol n k uFin c)) = true := by
          simpa [clTot, Clause.eval, Lit.eval, List.any_map] using hcl
        have hfil_eq : ((List.finRange n).filter fun w =>
            x (uVarQ n k w) && (decide (w.val < m' + 1) ||
              (List.finRange (k - 1)).any fun c => x (uVarCol n k w c))) =
            (List.finRange n).filter fun w =>
              x (uVarQ n k w) && (decide (w.val < m') ||
                (List.finRange (k - 1)).any fun c => x (uVarCol n k w c)) := by
          congr 1; funext w
          dcases hwm : w.val = m'
          · have hwu : w = uFin := Fin.ext hwm
            subst hwu; simp [hcol_ex]
          · simp [show (w.val < m' + 1) ↔ (w.val < m') by omega]
        rwa [hfil_eq]

private theorem qUpper_subproof_size {n k : Nat} (hk : 2 ≤ k) (m : Nat) (hm : m ≤ n) :
    (qUpper_subproof (n := n) hk m hm).totalSize ≤
      (colBoundedSum_subproof (n := n) hk (k - 1) (Nat.le_refl _)).totalSize +
        (unaryCCTotalVars n k + 1) * (8 * (k + 1)) +
        m * (10 * (unaryCCTotalVars n k + 1) * (k + 1)) := by
  induction m with
  | zero =>
      dsimp only [qUpper_subproof]
      rw [ConjSubproof.weaken_size, (qUpperOBDD_spec hk 0).2.1]
      omega
  | succ m' ih =>
      dsimp only [qUpper_subproof]
      rw [ConjSubproof.combine_size, ConjSubproof.ofAxiom_size, clauseOBDD_size,
        (qUpperOBDD_spec hk (m' + 1)).2.1]
      have h1 := ih (by omega)
      set U1 := unaryCCTotalVars n k + 1
      have hstep : U1 * 2 + U1 * (8 * (k + 1)) ≤ 10 * U1 * (k + 1) := by
        calc U1 * 2 + U1 * (8 * (k + 1)) ≤ U1 * (2 * (k + 1)) + U1 * (8 * (k + 1)) := by gcongr; omega
          _ = 10 * U1 * (k + 1) := by ring
      calc (qUpper_subproof hk m' (by omega)).totalSize + U1 * 2 + U1 * (8 * (k + 1))
          ≤ ((colBoundedSum_subproof hk (k - 1) (Nat.le_refl _)).totalSize +
              U1 * (8 * (k + 1)) + m' * (10 * U1 * (k + 1))) + 10 * U1 * (k + 1) := by
            have := Nat.add_le_add_right h1 (U1 * 2 + U1 * (8 * (k + 1))); omega
        _ = (colBoundedSum_subproof hk (k - 1) (Nat.le_refl _)).totalSize +
              U1 * (8 * (k + 1)) + (m' + 1) * (10 * U1 * (k + 1)) := by ring

/-- Explicit polynomial-size `OBDDConjProof` refuting `(unaryCCSplitCNF n k).toCNF` under
`vertexOrder n k hk`. -/
def unaryCCVertexOrderProof {n k : Nat} (hk : 2 ≤ k) :
    OBDDConjProof (vertexOrder n k hk) (unaryCCSplitCNF n k).toCNF :=
  let pLo := qCount_subproof (n := n) hk
  let pHi := qUpper_subproof (n := n) hk n (Nat.le_refl n)
  let bot := OBDD.falseConst (unaryCCTotalVars n k)
  let hbot : WellOrderedOBDD (vertexOrder n k hk) bot = true := wellOrdered_falseConst _
  let pFinal : ConjSubproof (vertexOrder n k hk) (unaryCCSplitCNF n k).toCNF bot :=
    pLo.combine pHi hbot fun x h1 h2 => by
      rw [(qCountOBDD_spec hk).2.2 x] at h1
      rw [(qUpperOBDD_spec hk n).2.2 x] at h2
      have hfil : ((List.finRange n).filter fun w =>
          x (uVarQ n k w) && (decide (w.val < n) ||
            (List.finRange (k - 1)).any fun c => x (uVarCol n k w c))) =
          (List.finRange n).filter fun w => x (uVarQ n k w) := by
        congr 1; funext w; simp [w.isLt]
      rw [hfil] at h2; omega
  pFinal.toProof

/-- Polynomial total-size bound for `unaryCCVertexOrderProof`. -/
theorem unaryCCVertexOrderProof_size {n k : Nat} (hk : 2 ≤ k) :
    (unaryCCVertexOrderProof (n := n) hk).totalSize ≤
      250 * (n + 1) ^ 2 * (k + 1) ^ 2 * (unaryCCTotalVars n k + 1) ^ 2 + 1 := by
  dsimp only [unaryCCVertexOrderProof]
  set pLo := qCount_subproof (n := n) hk
  set pHi := qUpper_subproof (n := n) hk n (Nat.le_refl n)
  set bot := OBDD.falseConst (unaryCCTotalVars n k)
  have hbot : WellOrderedOBDD (vertexOrder n k hk) bot = true := wellOrdered_falseConst _
  let pFinal : ConjSubproof (vertexOrder n k hk) (unaryCCSplitCNF n k).toCNF bot :=
    pLo.combine pHi hbot fun x h1 h2 => by
      rw [(qCountOBDD_spec hk).2.2 x] at h1
      rw [(qUpperOBDD_spec hk n).2.2 x] at h2
      have hfil : ((List.finRange n).filter fun w =>
          x (uVarQ n k w) && (decide (w.val < n) ||
            (List.finRange (k - 1)).any fun c => x (uVarCol n k w c))) =
          (List.finRange n).filter fun w => x (uVarQ n k w) := by
        congr 1; funext w; simp [w.isLt]
      rw [hfil] at h2; omega
  change pFinal.totalSize ≤ _
  dsimp only [pFinal]
  rw [ConjSubproof.combine_size]
  have hLo := qCount_subproof_size (n := n) hk
  have hHi := qUpper_subproof_size (n := n) hk n (Nat.le_refl n)
  have hSum := colBoundedSum_subproof_size (n := n) hk (k - 1) (Nat.le_refl _)
  set U1 := unaryCCTotalVars n k + 1
  have hU1 : 1 ≤ U1 := by omega
  have hU_sq : U1 ≤ U1 ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left U1 hU1
  have hbot_sz : bot.size = 1 := rfl
  have hSum' : (colBoundedSum_subproof (n := n) hk (k - 1) (Nat.le_refl _)).totalSize ≤
      80 * (n + 1) ^ 2 * (k + 1) ^ 2 * U1 ^ 2 := by
    calc (colBoundedSum_subproof hk (k - 1) (Nat.le_refl _)).totalSize
        ≤ (k - 1 + 1) * ((n + 1) ^ 2 * U1 * (64 + 8 * (k + 1))) := hSum
      _ ≤ (k + 1) * ((n + 1) ^ 2 * U1 ^ 2 * (72 * (k + 1))) := by
          gcongr <;> omega
      _ = 72 * (n + 1) ^ 2 * (k + 1) ^ 2 * U1 ^ 2 := by ring
      _ ≤ 80 * (n + 1) ^ 2 * (k + 1) ^ 2 * U1 ^ 2 := by gcongr; omega
  have hHi' : pHi.totalSize ≤ 100 * (n + 1) ^ 2 * (k + 1) ^ 2 * U1 ^ 2 := by
    calc pHi.totalSize
        ≤ (colBoundedSum_subproof hk (k - 1) (Nat.le_refl _)).totalSize +
            U1 * (8 * (k + 1)) + n * (10 * U1 * (k + 1)) := hHi
      _ ≤ 80 * (n + 1) ^ 2 * (k + 1) ^ 2 * U1 ^ 2 +
            8 * (n + 1) ^ 2 * (k + 1) ^ 2 * U1 ^ 2 +
            10 * (n + 1) ^ 2 * (k + 1) ^ 2 * U1 ^ 2 := by
          apply Nat.add_le_add (Nat.add_le_add hSum' _) _
          · calc U1 * (8 * (k + 1)) = 8 * 1 * (k + 1) * U1 := by ring
              _ ≤ 8 * (n + 1) ^ 2 * (k + 1) ^ 2 * U1 ^ 2 := by gcongr <;> nlinarith
          · calc n * (10 * U1 * (k + 1)) ≤ (n + 1) * (10 * U1 ^ 2 * (k + 1)) := by gcongr; omega
              _ = 10 * (n + 1) * (k + 1) * U1 ^ 2 := by ring
              _ ≤ 10 * (n + 1) ^ 2 * (k + 1) ^ 2 * U1 ^ 2 := by gcongr <;> nlinarith
      _ = 98 * (n + 1) ^ 2 * (k + 1) ^ 2 * U1 ^ 2 := by ring
      _ ≤ 100 * (n + 1) ^ 2 * (k + 1) ^ 2 * U1 ^ 2 := by gcongr; omega
  have hLo' : pLo.totalSize ≤ 100 * (n + 1) ^ 2 * (k + 1) ^ 2 * U1 ^ 2 := by
    calc pLo.totalSize
        ≤ 100 * (n + 1) * (k + 1) ^ 2 * U1 ^ 2 := hLo
      _ ≤ 100 * (n + 1) ^ 2 * (k + 1) ^ 2 * U1 ^ 2 := by gcongr; nlinarith
  have hLo'' : pLo.totalSize ≤ 100 * (n + 1) ^ 2 * (k + 1) ^ 2 * U1 ^ 2 := hLo'
  have hHi'' : pHi.totalSize ≤ 100 * (n + 1) ^ 2 * (k + 1) ^ 2 * U1 ^ 2 := hHi'
  set M := (n + 1) ^ 2 * (k + 1) ^ 2 * U1 ^ 2
  have hpos_M : 1 ≤ M := by
    have hn : 0 < (n + 1) ^ 2 := Nat.pow_pos (Nat.succ_pos n)
    have hk2 : 0 < (k + 1) ^ 2 := Nat.pow_pos (Nat.succ_pos k)
    have hU2 : 0 < U1 ^ 2 := Nat.pow_pos hU1
    exact Nat.succ_le_of_lt (Nat.mul_pos (Nat.mul_pos hn hk2) hU2)
  have h100 : 100 * (n + 1) ^ 2 * (k + 1) ^ 2 * U1 ^ 2 = 100 * M := by dsimp [M]; ring
  have h250 : 250 * (n + 1) ^ 2 * (k + 1) ^ 2 * U1 ^ 2 = 250 * M := by dsimp [M]; ring
  rw [h100] at hLo'' hHi''
  rw [h250, hbot_sz]
  omega

/-- **Polynomial-Size Fixed-Order `OBDD(∧)` Refutation of `unaryCCSplitCNF` (`vertexOrder`):**
For every `n` and `k ≥ 2`, `unaryCCSplitCNF n k` admits a valid `OBDDConjProof` under
`vertexOrder n k hk` of total OBDD size polynomial in `n` and `k`
(`≤ 250 * (n + 1) ^ 2 * (k + 1) ^ 2 * (unaryCCTotalVars n k + 1) ^ 2 + 1`). -/
theorem unaryCC_vertexOrder_obddConj_poly_refutation {n k : Nat} (hk : 2 ≤ k) :
    ∃ P : OBDDConjProof (vertexOrder n k hk) (unaryCCSplitCNF n k).toCNF,
      P.totalSize ≤ 250 * (n + 1) ^ 2 * (k + 1) ^ 2 * (unaryCCTotalVars n k + 1) ^ 2 + 1 :=
  ⟨unaryCCVertexOrderProof hk, unaryCCVertexOrderProof_size hk⟩

end PNP.OBDDUnaryCCRefutation
