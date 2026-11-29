import PNP.FiniteSearch
import PNP.BoundedDepthFregeAndInterpolation
import PNP.MonotoneKWAndRazborovBarrier
import PNP.FregeTreeAndDepthCore
import PNP.SpiraFormulaBalancing
import PNP.TreeCPDensityCore
import PNP.MonotoneNCHierarchyCore
import PNP.PyramidPebblingAndDARTCore
import PNP.RazMcKenzieLiftingTheorem

/-!
# Strict Separation of the Monotone `NC` Hierarchy (`mNC^i ⊊ mNC^{i+1}`, `mNC ⊊ mP`, `mNL ⊊ mP`)

This module combines the Raz–McKenzie (*FOCS 1997* / *Combinatorica* 19(3):403–435, 1999)
structured query-to-communication lifting lower bound (`PNP.RazMcKenzieLiftingTheorem`)
with the `O(h · log m)` `MonotoneCircuit` upper bound and Savitch simulation `mNL ⊆ mNC^2`
(`PNP.MonotoneNCHierarchyCore`), proving the full strict monotone `NC` hierarchy and
synthesizing it with non-monotone Spira (`1971`) balancing and Razborov–Alon–Boppana
barriers.

## Main Results

- `monotone_nc_strict_hierarchy`: for every `i ≥ 1`, there exists an explicit monotone
  Boolean family `F` in `mNC^{i+1} \ mNC^i`.
- `monotone_p_not_subseteq_monotone_nc`: `mNC ⊊ mP` via `pyrGenPolyFamily` (`O(n)`-size
  monotone circuits requiring super-polylogarithmic monotone depth, witnessed at every `k`
  via `(k + 3) * Nat.log 2 (MPoly k) ≤ 2 * circuitDepth`).
- `monotone_nl_strict_subset_monotone_p`: `mNL ⊊ mP` via `inMonotoneNL_subset_mNC2` and
  `pyrGenPolyFamily`.
- `monotone_vs_nonmonotone_nc_barrier_atlas`: master synthesis combining the strict
  hierarchy `mNC^i ⊊ mNC^{i+1}`, `mNC ⊊ mP`, `mNL ⊊ mP`, KW depth equivalence,
  Razborov–Alon–Boppana exponential lower bounds, parity interpolation inapproximability,
  and non-monotone `O(log S)` Spira formula balancing (`NC¹ = Formula`).
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.MonotoneNCHierarchySeparations

open PNP.FiniteSearch
open PNP.BoundedDepthFregeAndInterpolation
open PNP.MonotoneKWAndRazborovBarrier
open PNP.FregeTreeAndDepth
open PNP.SpiraFormulaBalancing
open PNP.TreeCPDensityCore
open PNP.MonotoneNCHierarchyCore
open PNP.PyramidPebblingAndDARTCore
open PNP.RazMcKenzieLiftingTheorem

/-! ## Section 1: Generic Strict-Monotone Indexing & Asymptotic Growth Helpers -/

/-- Find the unique index `k ≤ n` with `f k = n`, if one exists. -/
def findParamIdx (f : Nat → Nat) (n : Nat) : Option Nat :=
  (List.range (n + 1)).find? fun k => f k == n

private theorem strictMono_lt_of_lt {f : Nat → Nat} (hf : ∀ k, f k < f (k + 1)) :
    ∀ {a b : Nat}, a < b → f a < f b := by
  intro a b hab
  induction b with
  | zero => exact False.elim (Nat.not_lt_zero a hab)
  | succ b ih =>
      by_cases hlt : a < b
      · exact Nat.lt_trans (ih hlt) (hf b)
      · have heq : a = b := by omega
        subst heq; exact hf a

private theorem strictMono_inj {f : Nat → Nat} (hf : ∀ k, f k < f (k + 1))
    {a b : Nat} (heq : f a = f b) : a = b := by
  by_contra hne
  rcases Nat.lt_trichotomy a b with hlt | heq' | hgt
  · have := strictMono_lt_of_lt hf hlt; omega
  · exact hne heq'
  · have := strictMono_lt_of_lt hf hgt; omega

private theorem nat_list_find_some (p : Nat → Bool) :
    ∀ (l : List Nat) {k : Nat}, l.find? p = some k → p k = true
  | [], _, h => by simp at h
  | x :: xs, k, h => by
      simp only [List.find?] at h
      cases hp : p x with
      | false => simp only [hp] at h; exact nat_list_find_some p xs h
      | true =>
          simp only [hp] at h
          injection h with hxk
          subst hxk
          exact hp

/-- Soundness of `findParamIdx`: if `findParamIdx f n = some k`, then `f k = n`. -/
theorem findParamIdx_some (f : Nat → Nat) {n k : Nat}
    (h : findParamIdx f n = some k) : f k = n := by
  dsimp only [findParamIdx] at h
  exact beq_iff_eq.mp (nat_list_find_some (fun j => f j == n) (List.range (n + 1)) h)

/-- Completeness of `findParamIdx` when `f` is strictly increasing and `k < f k`. -/
theorem findParamIdx_eq_some {f : Nat → Nat} (hf : ∀ k, f k < f (k + 1))
    (hgt : ∀ k, k < f k) {n k : Nat} (heq : f k = n) :
    findParamIdx f n = some k := by
  dsimp only [findParamIdx]
  have hmem : k ∈ List.range (n + 1) := List.mem_range.mpr (by have := hgt k; omega)
  cases hfind : (List.range (n + 1)).find? (fun j => f j == n) with
  | none =>
      have hfn := List.find?_eq_none.mp hfind k hmem
      exact False.elim (hfn (beq_iff_eq.mpr heq))
  | some k' =>
      have hk' : f k' = n :=
        beq_iff_eq.mp (nat_list_find_some (fun j => f j == n) (List.range (n + 1)) hfind)
      have heq' : k' = k := strictMono_inj hf (hk'.trans heq.symm)
      subst heq'; rfl

private def withParamIdx (f : Nat → Nat) (n : Nat) : Option { k : Nat // f k = n } :=
  match h : findParamIdx f n with
  | none => none
  | some k => some ⟨k, findParamIdx_some f h⟩

private theorem exp_beats_poly_nat (A E : Nat) :
    ∃ t : Nat, A + 4 ≤ t ∧ A * (2 ^ t) ^ E < 2 ^ (2 ^ t) := by
  have hquad : ∀ u : Nat, 4 ≤ u → u ^ 2 ≤ 2 ^ u := by
    intro u hu
    induction u with
    | zero => omega
    | succ u ih =>
        by_cases h4 : u < 4
        · have : u = 3 := by omega
          subst this; decide
        · have ih' := ih (by omega)
          have hpow : 2 ^ (u + 1) = 2 * 2 ^ u := by rw [Nat.pow_succ, Nat.mul_comm]
          have hstep : (u + 1) ^ 2 ≤ 2 * u ^ 2 := by
            simp only [Nat.pow_two]; nlinarith
          omega
  let u := A + E + 4
  have hu4 : 4 ≤ u := by omega
  refine ⟨u, by dsimp only [u]; omega, ?_⟩
  have hAltu : A < 2 ^ u :=
    Nat.lt_of_lt_of_le (Nat.lt_pow_self (by decide : 1 < 2))
      (Nat.pow_le_pow_right (by decide) (by omega))
  have hpowE : (2 ^ u) ^ E = 2 ^ (u * E) := (Nat.pow_mul 2 u E).symm
  have huE : u + u * E ≤ 2 ^ u := by
    have hq := hquad u hu4
    have h1 : u + u * E = u * (E + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
    have h2 : u * (E + 1) ≤ u ^ 2 := by
      rw [Nat.pow_two]
      exact Nat.mul_le_mul_left u (by dsimp only [u]; omega)
    omega
  calc A * (2 ^ u) ^ E < 2 ^ u * 2 ^ (u * E) := by
        rw [hpowE]
        exact Nat.mul_lt_mul_of_pos_right hAltu (Nat.pow_pos (by decide))
    _ = 2 ^ (u + u * E) := (Nat.pow_add 2 u (u * E)).symm
    _ ≤ 2 ^ (2 ^ u) := Nat.pow_le_pow_right (by decide) huE

private theorem exp_shift_beats_poly (A E : Nat) :
    ∃ k : Nat, A ≤ k + 4 ∧ (k + 4) ^ E ≤ 2 ^ (k + 4) := by
  obtain ⟨v, hv4, hvbig⟩ := exp_beats_poly_nat (A + 1) E
  have h16 : 16 ≤ 2 ^ v := by
    calc 16 = 2 ^ 4 := by decide
      _ ≤ 2 ^ v := Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨2 ^ v - 4, ?_, ?_⟩
  · have hA : A < 2 ^ v :=
      Nat.lt_of_lt_of_le (by omega) (Nat.lt_pow_self (by decide : 1 < 2))
    omega
  · have hsum : (2 ^ v - 4) + 4 = 2 ^ v := by omega
    rw [hsum]
    calc (2 ^ v) ^ E ≤ (A + 1) * (2 ^ v) ^ E := Nat.le_mul_of_pos_left _ (by omega)
      _ ≤ 2 ^ (2 ^ v) := Nat.le_of_lt hvbig

/-! ## Section 2: Generic `PyrGen` Parameterized Family & Upper Bounds -/

/-- Parameterized Boolean function family backed by `pyrGenEval (hfn k) (mfn k)` at matched
input lengths `n = pyrGenVars (hfn k) (mfn k)`. -/
def pyrGenParamFamily (hfn mfn : Nat → Nat) (hh : ∀ k, 1 ≤ hfn k) (hm : ∀ k, 1 ≤ mfn k) :
    BoolFamily :=
  fun n z =>
    match withParamIdx (fun k => pyrGenVars (hfn k) (mfn k)) n with
    | none => false
    | some p => pyrGenEval (hfn p.1) (mfn p.1) (hh p.1) (hm p.1) (fun u => z (Fin.cast p.2 u))

private theorem pyrGenParamFamily_monotone (hfn mfn : Nat → Nat)
    (hh : ∀ k, 1 ≤ hfn k) (hm : ∀ k, 1 ≤ mfn k) :
    IsMonotoneFamily (pyrGenParamFamily hfn mfn hh hm) := by
  intro n x y hxy hx
  dsimp only [pyrGenParamFamily] at hx ⊢
  cases h : withParamIdx (fun k => pyrGenVars (hfn k) (mfn k)) n with
  | none => simp [h] at hx
  | some p =>
      simp only [h] at hx ⊢
      exact pyrGenEval_monotone (hfn p.1) (mfn p.1) (hh p.1) (hm p.1)
        (fun u => hxy (Fin.cast p.2 u)) hx

private theorem withParamIdx_eq_some {f : Nat → Nat} (hf : ∀ k, f k < f (k + 1))
    (hgt : ∀ k, k < f k) {n k : Nat} (heq : f k = n) :
    ∃ p : { j : Nat // f j = n }, withParamIdx f n = some p ∧ p.1 = k := by
  have hfind := findParamIdx_eq_some hf hgt heq
  dsimp only [withParamIdx]
  split
  next hnone => exact False.elim (by rw [hnone] at hfind; cases hfind)
  next k' hsome =>
    have hk' : k' = k := Option.some.inj (hsome.symm.trans hfind)
    subst hk'
    exact ⟨⟨k', findParamIdx_some f hsome⟩, rfl, rfl⟩

private theorem pyrGenEval_eq_of_idx {h₁ h₂ m₁ m₂ : Nat}
    (hh₁ : 1 ≤ h₁) (hm₁ : 1 ≤ m₁) (hh₂ : 1 ≤ h₂) (hm₂ : 1 ≤ m₂)
    (hh_eq : h₁ = h₂) (hm_eq : m₁ = m₂)
    (heq : pyrGenVars h₁ m₁ = pyrGenVars h₂ m₂)
    (z : Assignment (pyrGenVars h₂ m₂)) :
    pyrGenEval h₁ m₁ hh₁ hm₁ (fun u => z (Fin.cast heq u)) =
      pyrGenEval h₂ m₂ hh₂ hm₂ z := by
  subst hh_eq
  subst hm_eq
  rfl

private theorem pyrGenParamFamily_at (hfn mfn : Nat → Nat)
    (hh : ∀ k, 1 ≤ hfn k) (hm : ∀ k, 1 ≤ mfn k)
    (hmono : ∀ k, pyrGenVars (hfn k) (mfn k) < pyrGenVars (hfn (k + 1)) (mfn (k + 1)))
    (hgt : ∀ k, k < pyrGenVars (hfn k) (mfn k))
    (k : Nat) (z : Assignment (pyrGenVars (hfn k) (mfn k))) :
    pyrGenParamFamily hfn mfn hh hm (pyrGenVars (hfn k) (mfn k)) z =
      pyrGenEval (hfn k) (mfn k) (hh k) (hm k) z := by
  obtain ⟨p, hp, hpk⟩ := withParamIdx_eq_some hmono hgt (k := k)
    (n := pyrGenVars (hfn k) (mfn k)) rfl
  dsimp only [pyrGenParamFamily]
  rw [hp]
  exact pyrGenEval_eq_of_idx (hh p.1) (hm p.1) (hh k) (hm k)
    (congrArg hfn hpk) (congrArg mfn hpk) p.2 z

/-- Parameterized `MonotoneCircuit` family implementing `pyrGenParamFamily` in linear size
`≤ 3 * n` and depth `≤ (h - 1) * (Nat.log 2 (m^2 + 1) + 3) + (Nat.log 2 (m + 1) + 2)`. -/
def pyrGenParamCircuit (hfn mfn : Nat → Nat) (hh : ∀ k, 1 ≤ hfn k) (hm : ∀ k, 1 ≤ mfn k)
    (n : Nat) : MonotoneCircuit n :=
  match withParamIdx (fun k => pyrGenVars (hfn k) (mfn k)) n with
  | none => { gates := [], output := .const false }
  | some p => p.2 ▸ pyrGenCircuit (hfn p.1) (mfn p.1) (hh p.1) (hm p.1)

private theorem pyrGenParamCircuit_eval_size_depth (hfn mfn : Nat → Nat)
    (hh : ∀ k, 1 ≤ hfn k) (hm : ∀ k, 1 ≤ mfn k) (n : Nat) :
    ComputesMonoFn (pyrGenParamCircuit hfn mfn hh hm n)
      (pyrGenParamFamily hfn mfn hh hm n) ∧
    (pyrGenParamCircuit hfn mfn hh hm n).size ≤ 3 * n ∧
    (match findParamIdx (fun k => pyrGenVars (hfn k) (mfn k)) n with
      | none => circuitDepth (pyrGenParamCircuit hfn mfn hh hm n) = 0
      | some k => circuitDepth (pyrGenParamCircuit hfn mfn hh hm n) ≤
          (hfn k - 1) * (Nat.log 2 (mfn k ^ 2 + 1) + 3) + (Nat.log 2 (mfn k + 1) + 2)) := by
  dsimp only [pyrGenParamCircuit]
  cases h : withParamIdx (fun k => pyrGenVars (hfn k) (mfn k)) n with
  | none =>
      have hfind : findParamIdx (fun k => pyrGenVars (hfn k) (mfn k)) n = none := by
        dsimp only [withParamIdx] at h
        split at h
        next hnone => exact hnone
        next hsome => cases h
      simp only [hfind]
      refine ⟨⟨⟨rfl, fun _ hi => by cases hi⟩, fun z => ?_⟩, Nat.zero_le _, rfl⟩
      dsimp only [pyrGenParamFamily]
      rw [h]
      rfl
  | some p =>
      have hfind : findParamIdx (fun k => pyrGenVars (hfn k) (mfn k)) n = some p.1 := by
        dsimp only [withParamIdx] at h
        split at h
        next => cases h
        next k hsome =>
          have hp : ⟨k, findParamIdx_some (fun j => pyrGenVars (hfn j) (mfn j)) hsome⟩ = p :=
            Option.some.inj h
          rw [← hp]
          exact hsome
      simp only [hfind]
      rcases p with ⟨k, heq⟩
      dsimp only
      obtain ⟨hWF0, hev0, hsz0, hdep0⟩ := pyrGenCircuit_spec (hfn k) (mfn k) (hh k) (hm k)
      have hsz_n : 3 * tri (hfn k - 1) * mfn k ^ 3 + 2 * mfn k ≤
          3 * pyrGenVars (hfn k) (mfn k) := by
        dsimp only [pyrGenVars]
        have := hh k
        nlinarith [Nat.zero_le (tri (hfn k - 1)), Nat.zero_le (mfn k ^ 3), Nat.zero_le (mfn k)]
      have hsz1 : (pyrGenCircuit (hfn k) (mfn k) (hh k) (hm k)).size ≤
          3 * pyrGenVars (hfn k) (mfn k) := Nat.le_trans hsz0 hsz_n
      subst heq
      refine ⟨⟨hWF0, fun z => ?_⟩, hsz1, hdep0⟩
      dsimp only [pyrGenParamFamily]
      rw [h]
      exact hev0 z

private theorem tri_strictMono {a b : Nat} (h : a < b) : tri a < tri b := by
  have h1 : a + 1 ≤ b := h
  calc tri a < tri a + (a + 1) := Nat.lt_add_of_pos_right (Nat.succ_pos a)
    _ = tri (a + 1) := (tri_succ a).symm
    _ ≤ tri b := tri_mono h1

private theorem nat_log_pow2_add_le {x e : Nat} (hx : 1 ≤ x) (hlt : x < 2 ^ e) :
    Nat.log 2 x ≤ e := by
  by_contra hgt
  have h1 : e ≤ Nat.log 2 x := by omega
  have h2 := Nat.pow_le_pow_right (by decide : 1 ≤ 2) h1
  have h3 := Nat.pow_log_le_self 2 (by omega : x ≠ 0)
  omega

/-! ## Section 3: Strict `mNC` Hierarchy (`mNC^i ⊊ mNC^{i+1}` for all `i ≥ 1`) -/

/-- Height sequence `hHier i k = (k + 4)^i` for separating `mNC^{i+1}` from `mNC^i`. -/
def hHier (i k : Nat) : Nat := (k + 4) ^ i

/-- Lifting parameter `MHier i k = max (2^(k + 12)) (256 * tri (hHier i k))`. -/
def MHier (i k : Nat) : Nat := max (2 ^ (k + 12)) (256 * tri (hHier i k))

/-- Alphabet size `mHier i k = (MHier i k)^5` for `pyrGenHierarchyFamily i`. -/
def mHier (i k : Nat) : Nat := (MHier i k) ^ 5

private theorem hHier_ge4 {i : Nat} (hi : 1 ≤ i) (k : Nat) : 4 ≤ hHier i k := by
  dsimp only [hHier]
  calc 4 ≤ (k + 4) ^ 1 := by rw [Nat.pow_one]; omega
    _ ≤ (k + 4) ^ i := Nat.pow_le_pow_right (by omega) hi

private theorem hHier_strictMono {i : Nat} (hi : 1 ≤ i) (k : Nat) :
    hHier i k < hHier i (k + 1) := by
  dsimp only [hHier]
  have hp : ∀ j : Nat, 1 ≤ j → (k + 4) ^ j < (k + 5) ^ j := by
    intro j hj
    induction j with
    | zero => cases hj
    | succ j ih =>
        cases j with
        | zero => simp
        | succ j' =>
            have ih' := ih (by omega)
            rw [Nat.pow_succ, Nat.pow_succ]
            calc (k + 4) ^ (j' + 1) * (k + 4)
                ≤ (k + 5) ^ (j' + 1) * (k + 4) := Nat.mul_le_mul_right _ (Nat.le_of_lt ih')
              _ < (k + 5) ^ (j' + 1) * (k + 5) :=
                  Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pow_pos (by omega))
  exact hp i hi

private theorem MHier_strictMono {i : Nat} (hi : 1 ≤ i) (k : Nat) :
    MHier i k < MHier i (k + 1) := by
  dsimp only [MHier]
  have h1 : 2 ^ (k + 12) < 2 ^ (k + 1 + 12) := Nat.pow_lt_pow_right (by decide) (by omega)
  have h2 : 256 * tri (hHier i k) < 256 * tri (hHier i (k + 1)) :=
    Nat.mul_lt_mul_of_pos_left (tri_strictMono (hHier_strictMono hi k)) (by decide)
  exact max_lt_max h1 h2

private theorem mHier_pos (i k : Nat) : 1 ≤ mHier i k := by
  dsimp only [mHier, MHier]
  have h1 : 1 ≤ 2 ^ (k + 12) := Nat.pow_pos (by decide)
  have hM : 1 ≤ max (2 ^ (k + 12)) (256 * tri (hHier i k)) := le_trans h1 (le_max_left _ _)
  exact Nat.pow_pos hM

private theorem pyrVarsHier_strictMono {i : Nat} (hi : 1 ≤ i) (k : Nat) :
    pyrGenVars (hHier i k) (mHier i k) < pyrGenVars (hHier i (k + 1)) (mHier i (k + 1)) := by
  dsimp only [pyrGenVars]
  have hh : hHier i k < hHier i (k + 1) := hHier_strictMono hi k
  have hm : mHier i k < mHier i (k + 1) := by
    dsimp only [mHier]
    exact Nat.pow_lt_pow_left (MHier_strictMono hi k) (by decide)
  have h1 : hHier i k * mHier i k < hHier i (k + 1) * mHier i (k + 1) := by
    calc hHier i k * mHier i k
        ≤ hHier i (k + 1) * mHier i k := Nat.mul_le_mul_right _ (Nat.le_of_lt hh)
      _ < hHier i (k + 1) * mHier i (k + 1) :=
          Nat.mul_lt_mul_of_pos_left hm (le_trans (by decide : 1 ≤ 4) (hHier_ge4 hi (k + 1)))
  have h2 : tri (hHier i k - 1) * mHier i k ^ 3 ≤ tri (hHier i (k + 1) - 1) * mHier i (k + 1) ^ 3 :=
    Nat.mul_le_mul (tri_mono (by omega)) (Nat.pow_le_pow_left (Nat.le_of_lt hm) 3)
  omega

private theorem pyrVarsHier_gt_idx (i k : Nat) :
    k < pyrGenVars (hHier i k) (mHier i k) := by
  have hm : 2 ^ (k + 12) ≤ mHier i k := by
    dsimp only [mHier]
    have hM : 2 ^ (k + 12) ≤ MHier i k := le_max_left _ _
    calc 2 ^ (k + 12) ≤ MHier i k := hM
      _ = MHier i k ^ 1 := (Nat.pow_one _).symm
      _ ≤ MHier i k ^ 5 :=
          Nat.pow_le_pow_right (le_trans (Nat.pow_pos (by decide)) hM) (by decide)
  have hlt : k < 2 ^ (k + 12) :=
    Nat.lt_of_lt_of_le (Nat.lt_pow_self (by decide : 1 < 2))
      (Nat.pow_le_pow_right (by decide) (by omega))
  have hm_le : mHier i k ≤ pyrGenVars (hHier i k) (mHier i k) := by
    dsimp only [pyrGenVars]; omega
  omega

/-- Monotone Boolean family separating `mNC^{i+1}` from `mNC^i` (`1 ≤ i`). -/
def pyrGenHierarchyFamily (i : Nat) (hi : 1 ≤ i) : BoolFamily :=
  pyrGenParamFamily (hHier i) (mHier i)
    (fun k => le_trans (by decide : 1 ≤ 4) (hHier_ge4 hi k)) (mHier_pos i)

/-- `pyrGenHierarchyFamily i` is a monotone Boolean family. -/
theorem isMonotone_pyrGenHierarchyFamily (i : Nat) (hi : 1 ≤ i) :
    IsMonotoneFamily (pyrGenHierarchyFamily i hi) :=
  pyrGenParamFamily_monotone _ _ _ _

/-- Membership `pyrGenHierarchyFamily i ∈ mNC^{i+1}` for every `i ≥ 1`. -/
theorem inMonotoneNCLevel_succ_pyrGenHierarchyFamily (i : Nat) (hi : 1 ≤ i) :
    InMonotoneNCLevel (i + 1) (pyrGenHierarchyFamily i hi) := by
  refine ⟨3, 1, 11, 11, pyrGenParamCircuit (hHier i) (mHier i)
    (fun k => le_trans (by decide : 1 ≤ 4) (hHier_ge4 hi k)) (mHier_pos i), fun n => ?_⟩
  obtain ⟨hcomp, hsz, hdep⟩ := pyrGenParamCircuit_eval_size_depth (hHier i) (mHier i)
    (fun k => le_trans (by decide : 1 ≤ 4) (hHier_ge4 hi k)) (mHier_pos i) n
  refine ⟨hcomp, le_trans hsz (by rw [Nat.pow_one]; omega), ?_⟩
  cases hfind : findParamIdx (fun k => pyrGenVars (hHier i k) (mHier i k)) n with
  | none =>
      rw [hfind] at hdep
      rw [hdep]; exact Nat.zero_le _
  | some k =>
      rw [hfind] at hdep
      have heq : pyrGenVars (hHier i k) (mHier i k) = n :=
        findParamIdx_some (fun j => pyrGenVars (hHier i j) (mHier i j)) hfind
      have hm_le_n : mHier i k ≤ n := by
        rw [← heq]; dsimp only [pyrGenVars]; omega
      have h2k_le_n : 2 ^ (k + 12) ≤ n + 2 := by
        have hM : 2 ^ (k + 12) ≤ MHier i k := le_max_left _ _
        have hMm : MHier i k ≤ mHier i k := by
          dsimp only [mHier]
          calc MHier i k = MHier i k ^ 1 := (Nat.pow_one _).symm
            _ ≤ MHier i k ^ 5 := Nat.pow_le_pow_right
                (le_trans (Nat.pow_pos (by decide)) hM) (by decide)
        omega
      have hk_log : k + 12 ≤ Nat.log 2 (n + 2) :=
        (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr h2k_le_n
      let L := Nat.log 2 (n + 2)
      have hL1 : 1 ≤ L := by dsimp only [L]; omega
      have hh_le : hHier i k ≤ L ^ i := by
        dsimp only [hHier, L]
        exact Nat.pow_le_pow_left (by omega) i
      have hm2_le : mHier i k ^ 2 + 1 ≤ (n + 2) ^ 2 := by
        have h1 : mHier i k ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hm_le_n 2
        have h2 : n ^ 2 + 1 ≤ (n + 2) ^ 2 := by simp only [Nat.pow_two]; nlinarith
        exact Nat.le_trans (Nat.add_le_add_right h1 1) h2
      have hlog_m2 : Nat.log 2 (mHier i k ^ 2 + 1) ≤ 2 * L + 2 := by
        have h1 : Nat.log 2 (mHier i k ^ 2 + 1) ≤ Nat.log 2 ((n + 2) ^ 2) :=
          Nat.log_mono_right hm2_le
        have h2 : (n + 2) ^ 2 < 2 ^ (2 * L + 2) := by
          have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n + 2)
          calc (n + 2) ^ 2 < (2 ^ (L + 1)) ^ 2 := Nat.pow_lt_pow_left hlt (by decide)
            _ = 2 ^ ((L + 1) * 2) := (Nat.pow_mul 2 (L + 1) 2).symm
            _ = 2 ^ (2 * L + 2) := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm L 2]
        exact Nat.le_trans h1 (nat_log_pow2_add_le (by omega) h2)
      have hlog_m1 : Nat.log 2 (mHier i k + 1) ≤ L + 1 :=
        Nat.le_trans (Nat.log_mono_right (by omega)) (Nat.le_succ _)
      calc circuitDepth (pyrGenParamCircuit (hHier i) (mHier i) _ _ n)
          ≤ (hHier i k - 1) * (Nat.log 2 (mHier i k ^ 2 + 1) + 3) +
              (Nat.log 2 (mHier i k + 1) + 2) := hdep
        _ ≤ hHier i k * (2 * L + 5) + (L + 3) :=
            Nat.add_le_add (Nat.mul_le_mul (Nat.sub_le _ 1) (by omega)) (by omega)
        _ ≤ L ^ i * (7 * L) + 4 * L := by
            have h2L5 : 2 * L + 5 ≤ 7 * L := by omega
            have hL3 : L + 3 ≤ 4 * L := by omega
            exact Nat.add_le_add (Nat.mul_le_mul hh_le h2L5) hL3
        _ = 7 * (L ^ i * L) + 4 * L := by ac_rfl
        _ = 7 * L ^ (i + 1) + 4 * L := by rw [← Nat.pow_succ]
        _ ≤ 11 * L ^ (i + 1) + 11 := by
            have hL_pow : L ≤ L ^ (i + 1) := Nat.le_self_pow (by omega) L
            omega

/-- Lower bound / separation: `pyrGenHierarchyFamily i ∉ mNC^i` for every `i ≥ 1`. -/
theorem not_inMonotoneNCLevel_pyrGenHierarchyFamily (i : Nat) (hi : 1 ≤ i) :
    ¬ InMonotoneNCLevel i (pyrGenHierarchyFamily i hi) := by
  intro ⟨cS, kS, cD, d0, C, hC⟩
  let A_big := 4 * cD * 60 ^ i + 4 * d0 + 16
  obtain ⟨k, hk_A, hk_exp⟩ := exp_shift_beats_poly A_big (2 * i)
  let h := hHier i k
  have hh4 : 4 ≤ h := hHier_ge4 hi k
  have htri_le : tri h ≤ h * h := by
    dsimp only [tri]
    have : h ≤ h * h := Nat.le_mul_of_pos_right h (by omega)
    rw [Nat.mul_add, Nat.mul_one]; omega
  have hM_eq : MHier i k = 2 ^ (k + 12) := by
    dsimp only [MHier]
    have htri2 : 256 * tri h ≤ 2 ^ (k + 12) := by
      calc 256 * tri h ≤ 256 * (h * h) := Nat.mul_le_mul_left 256 htri_le
        _ = 2 ^ 8 * (k + 4) ^ (2 * i) := by
            dsimp only [h, hHier]
            rw [Nat.mul_comm 2 i, Nat.pow_mul, Nat.pow_two ((k + 4) ^ i)]
            norm_num
        _ ≤ 2 ^ 8 * 2 ^ (k + 4) := Nat.mul_le_mul_left _ hk_exp
        _ = 2 ^ (k + 12) := by rw [← Nat.pow_add]; congr 1; omega
    exact max_eq_left htri2
  let M := MHier i k
  let m := mHier i k
  let n := pyrGenVars h m
  have hM_ge : 256 * tri h ≤ M := le_max_right _ _
  have hm_pos : 1 ≤ m := mHier_pos i k
  obtain ⟨hcomp, _, hdep_ub⟩ := hC n
  have hcomp_Cn : ComputesMonoFn (C n) (pyrGenEval h m (by omega) hm_pos) := by
    refine ⟨hcomp.1, fun z => ?_⟩
    rw [hcomp.2 z]
    exact pyrGenParamFamily_at (hHier i) (mHier i) _ _
      (pyrVarsHier_strictMono hi) (pyrVarsHier_gt_idx i) k z
  have hlb_raw := razMcKenzie_monotoneCircuit_pyrGen_depth_lb h M hh4 hM_ge (C n) hcomp_Cn
  have hlogM : Nat.log 2 M = k + 12 := by
    dsimp only [M]
    rw [hM_eq, Nat.log_pow (by decide : 1 < 2)]
  have hh_half : h ≤ 2 * (h - 1) := by omega
  have hlb : h * (k + 12) ≤ 4 * circuitDepth (C n) := by
    calc h * (k + 12) ≤ (2 * (h - 1)) * (k + 12) := Nat.mul_le_mul_right _ hh_half
      _ = 2 * ((h - 1) * Nat.log 2 M) := by rw [hlogM]; ac_rfl
      _ ≤ 2 * (2 * circuitDepth (C n)) := Nat.mul_le_mul_left 2 hlb_raw
      _ = 4 * circuitDepth (C n) := by omega
  have h_le_2k4 : h ≤ 2 ^ (k + 4) := by
    have hpow : h ≤ (k + 4) ^ (2 * i) := by
      dsimp only [h, hHier]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    exact Nat.le_trans hpow hk_exp
  have hm_pow : m = 2 ^ (5 * (k + 12)) := by
    dsimp only [m, mHier]
    rw [hM_eq, ← Nat.pow_mul, Nat.mul_comm (k + 12) 5]
  have hm3_pow : m ^ 3 = 2 ^ (15 * (k + 12)) := by
    rw [hm_pow, ← Nat.pow_mul, Nat.mul_comm (5 * (k + 12)) 3, ← Nat.mul_assoc]
  have hn_lt : n + 2 < 2 ^ (18 * (k + 12)) := by
    have hterm1 : h * m ≤ 2 ^ (17 * (k + 12)) := by
      calc h * m ≤ 2 ^ (k + 4) * 2 ^ (5 * (k + 12)) := by
            rw [← hm_pow]; exact Nat.mul_le_mul_right m h_le_2k4
        _ = 2 ^ ((k + 4) + 5 * (k + 12)) := (Nat.pow_add 2 _ _).symm
        _ ≤ 2 ^ (17 * (k + 12)) := Nat.pow_le_pow_right (by decide) (by omega)
    have hterm2 : tri (h - 1) * m ^ 3 ≤ 2 ^ (17 * (k + 12)) := by
      have htri_le' : tri (h - 1) ≤ 2 ^ (2 * (k + 4)) := by
        have h1 : tri (h - 1) ≤ tri h := tri_mono (Nat.sub_le h 1)
        have h2 : h * h ≤ 2 ^ (k + 4) * 2 ^ (k + 4) := Nat.mul_le_mul h_le_2k4 h_le_2k4
        have h3 : 2 ^ (k + 4) * 2 ^ (k + 4) = 2 ^ (2 * (k + 4)) := by
          rw [← Nat.pow_add, Nat.two_mul]
        exact Nat.le_trans h1 (Nat.le_trans htri_le (h3 ▸ h2))
      calc tri (h - 1) * m ^ 3
          ≤ 2 ^ (2 * (k + 4)) * 2 ^ (15 * (k + 12)) := by
              rw [← hm3_pow]; exact Nat.mul_le_mul_right _ htri_le'
        _ = 2 ^ (2 * (k + 4) + 15 * (k + 12)) := (Nat.pow_add 2 _ _).symm
        _ ≤ 2 ^ (17 * (k + 12)) := Nat.pow_le_pow_right (by decide) (by omega)
    have hterm3 : m ≤ 2 ^ (17 * (k + 12)) := by
      rw [hm_pow]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have hpow_sum : 3 * 2 ^ (17 * (k + 12)) + 2 < 2 ^ (18 * (k + 12)) := by
      have h18 : 2 ^ (18 * (k + 12)) = 2 ^ (k + 12) * 2 ^ (17 * (k + 12)) := by
        rw [← Nat.pow_add, show (k + 12) + 17 * (k + 12) = 18 * (k + 12) by omega]
      have h4k : 4 ≤ 2 ^ (k + 12) := by
        calc 4 = 2 ^ 2 := by decide
          _ ≤ 2 ^ (k + 12) := Nat.pow_le_pow_right (by decide) (by omega)
      have hpos : 2 < 2 ^ (17 * (k + 12)) := by
        calc 2 < 2 ^ 2 := by decide
          _ ≤ 2 ^ (17 * (k + 12)) := Nat.pow_le_pow_right (by decide) (by omega)
      calc 3 * 2 ^ (17 * (k + 12)) + 2
          < 3 * 2 ^ (17 * (k + 12)) + 2 ^ (17 * (k + 12)) := by omega
        _ = 4 * 2 ^ (17 * (k + 12)) := by omega
        _ ≤ 2 ^ (k + 12) * 2 ^ (17 * (k + 12)) := Nat.mul_le_mul_right _ h4k
        _ = 2 ^ (18 * (k + 12)) := h18.symm
    dsimp only [n, pyrGenVars]
    omega
  have hlog_n : Nat.log 2 (n + 2) ≤ 18 * (k + 12) :=
    nat_log_pow2_add_le (by omega) hn_lt
  have hlog_k4 : Nat.log 2 (n + 2) ≤ 60 * (k + 4) := by
    have hk12 : k + 12 ≤ 3 * (k + 4) := by omega
    calc Nat.log 2 (n + 2) ≤ 18 * (k + 12) := hlog_n
      _ ≤ 18 * (3 * (k + 4)) := Nat.mul_le_mul_left 18 hk12
      _ ≤ 60 * (k + 4) := by omega
  have hub : 4 * circuitDepth (C n) ≤ 4 * cD * 60 ^ i * h + 4 * d0 := by
    have hpow_log : (Nat.log 2 (n + 2)) ^ i ≤ (60 * (k + 4)) ^ i :=
      Nat.pow_le_pow_left hlog_k4 i
    rw [Nat.mul_pow] at hpow_log
    have h1 : 4 * (cD * (Nat.log 2 (n + 2)) ^ i + d0) ≤ 4 * (cD * (60 ^ i * h) + d0) := by
      exact Nat.mul_le_mul_left 4 (Nat.add_le_add_right (Nat.mul_le_mul_left cD hpow_log) d0)
    have h2 : 4 * (cD * (60 ^ i * h) + d0) = 4 * cD * 60 ^ i * h + 4 * d0 := by ring
    exact Nat.le_trans (Nat.mul_le_mul_left 4 hdep_ub) (h2 ▸ h1)
  have h_pos : 1 ≤ h := by omega
  have hcontra : 4 * cD * 60 ^ i * h + 4 * d0 + 16 ≤ h * (k + 12) := by
    have hA_mul : h * A_big ≤ h * (k + 12) := Nat.mul_le_mul_left h (by omega)
    have hd0_mul : 4 * d0 + 16 ≤ h * (4 * d0 + 16) := Nat.le_mul_of_pos_left _ h_pos
    calc 4 * cD * 60 ^ i * h + 4 * d0 + 16
        ≤ 4 * cD * 60 ^ i * h + h * (4 * d0 + 16) := by omega
      _ = h * A_big := by dsimp only [A_big]; ring
      _ ≤ h * (k + 12) := hA_mul
  omega

/-- Full strict separation of the monotone `NC` hierarchy: for every `i ≥ 1`,
`mNC^i ⊊ mNC^{i+1}`. -/
theorem monotone_nc_strict_hierarchy :
    ∀ i : Nat, 1 ≤ i →
      ∃ F : BoolFamily, IsMonotoneFamily F ∧
        InMonotoneNCLevel (i + 1) F ∧ ¬ InMonotoneNCLevel i F :=
  fun i hi => ⟨pyrGenHierarchyFamily i hi, isMonotone_pyrGenHierarchyFamily i hi,
    inMonotoneNCLevel_succ_pyrGenHierarchyFamily i hi,
    not_inMonotoneNCLevel_pyrGenHierarchyFamily i hi⟩

/-! ## Section 4: `mNC ⊊ mP`, `mNL ⊊ mP`, & Synthesis with Non-Monotone `NC¹` / Barriers -/

/-- Height sequence `hPoly k = k + 4` for `pyrGenPolyFamily` (`mP \ mNC`). -/
def hPoly (k : Nat) : Nat := k + 4

/-- Alphabet lifting parameter `MPoly k = 256 * tri (k + 4)`. -/
def MPoly (k : Nat) : Nat := 256 * tri (k + 4)

/-- Alphabet size `mPoly k = (MPoly k)^5`. -/
def mPoly (k : Nat) : Nat := (MPoly k) ^ 5

private theorem hPoly_strictMono (k : Nat) : hPoly k < hPoly (k + 1) := by
  dsimp only [hPoly]; omega

private theorem MPoly_strictMono (k : Nat) : MPoly k < MPoly (k + 1) := by
  dsimp only [MPoly]
  exact Nat.mul_lt_mul_of_pos_left (tri_strictMono (hPoly_strictMono k)) (by decide)

private theorem mPoly_pos (k : Nat) : 1 ≤ mPoly k := by
  dsimp only [mPoly, MPoly]
  have : 1 ≤ tri (k + 4) := tri_pos (by omega)
  exact Nat.pow_pos (by omega)

private theorem pyrVarsPoly_strictMono (k : Nat) :
    pyrGenVars (hPoly k) (mPoly k) < pyrGenVars (hPoly (k + 1)) (mPoly (k + 1)) := by
  dsimp only [pyrGenVars]
  have hm : mPoly k < mPoly (k + 1) := Nat.pow_lt_pow_left (MPoly_strictMono k) (by decide)
  have h1 : hPoly k * mPoly k < hPoly (k + 1) * mPoly (k + 1) := by
    calc hPoly k * mPoly k
        ≤ hPoly (k + 1) * mPoly k := Nat.mul_le_mul_right _ (Nat.le_of_lt (hPoly_strictMono k))
      _ < hPoly (k + 1) * mPoly (k + 1) :=
          Nat.mul_lt_mul_of_pos_left hm (by dsimp only [hPoly]; omega)
  have h2 : tri (hPoly k - 1) * mPoly k ^ 3 ≤ tri (hPoly (k + 1) - 1) * mPoly (k + 1) ^ 3 :=
    Nat.mul_le_mul (tri_mono (by dsimp only [hPoly]; omega)) (Nat.pow_le_pow_left (Nat.le_of_lt hm) 3)
  omega

private theorem pyrVarsPoly_gt_idx (k : Nat) : k < pyrGenVars (hPoly k) (mPoly k) := by
  have hm : 256 ≤ mPoly k := by
    dsimp only [mPoly, MPoly]
    have h1 : 1 ≤ tri (k + 4) := tri_pos (by omega)
    have h2 : 256 ≤ 256 * tri (k + 4) := Nat.le_mul_of_pos_right 256 h1
    calc 256 ≤ 256 * tri (k + 4) := h2
      _ = (256 * tri (k + 4)) ^ 1 := (Nat.pow_one _).symm
      _ ≤ (256 * tri (k + 4)) ^ 5 := Nat.pow_le_pow_right (by omega) (by decide)
  have hm_big : k < mPoly k := by
    have htri : k + 4 ≤ tri (k + 4) := by
      have : k + 4 = (k + 3) + 1 := by omega
      rw [this, tri_succ]; omega
    have hM : 256 * (k + 4) ≤ MPoly k := Nat.mul_le_mul_left 256 htri
    have hm1 : MPoly k ≤ mPoly k := by
      dsimp only [mPoly]
      calc MPoly k = MPoly k ^ 1 := (Nat.pow_one _).symm
        _ ≤ MPoly k ^ 5 := Nat.pow_le_pow_right (by omega) (by decide)
    omega
  have hm_le : mPoly k ≤ pyrGenVars (hPoly k) (mPoly k) := by
    dsimp only [pyrGenVars]; omega
  omega

/-- Monotone Boolean family separating `mP` from `mNC` and `mNL`. -/
def pyrGenPolyFamily : BoolFamily :=
  pyrGenParamFamily hPoly mPoly (fun k => by dsimp only [hPoly]; omega) mPoly_pos

/-- `pyrGenPolyFamily` is a monotone Boolean family. -/
theorem isMonotone_pyrGenPolyFamily : IsMonotoneFamily pyrGenPolyFamily :=
  pyrGenParamFamily_monotone _ _ _ _

/-- Membership `pyrGenPolyFamily ∈ mP` via linear-size `O(n)` monotone circuits. -/
theorem inMonotoneP_pyrGenPolyFamily : InMonotoneP pyrGenPolyFamily := by
  refine ⟨3, 1, pyrGenParamCircuit hPoly mPoly (fun k => by dsimp only [hPoly]; omega) mPoly_pos,
    fun n => ?_⟩
  obtain ⟨hcomp, hsz, _⟩ := pyrGenParamCircuit_eval_size_depth hPoly mPoly
    (fun k => by dsimp only [hPoly]; omega) mPoly_pos n
  exact ⟨hcomp, le_trans hsz (by rw [Nat.pow_one]; omega)⟩

/-- For every fixed `i : Nat`, `pyrGenPolyFamily ∉ mNC^i`. -/
theorem not_inMonotoneNCLevel_pyrGenPolyFamily (i : Nat) :
    ¬ InMonotoneNCLevel i pyrGenPolyFamily := by
  intro ⟨cS, kS, cD, d0, C, hC⟩
  let A_poly := 2 * cD * 100 ^ i + 2 * d0 + 16
  obtain ⟨t, ht4, ht_big⟩ := exp_beats_poly_nat A_poly i
  let u := 2 ^ t
  have hu4 : 4 ≤ u := by
    dsimp only [u]
    calc 4 ≤ 2 ^ 4 := by decide
      _ ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) (by omega)
  have h16 : 16 ≤ 2 ^ u := by
    calc 16 = 2 ^ 4 := by decide
      _ ≤ 2 ^ u := Nat.pow_le_pow_right (by decide) hu4
  let k := 2 ^ u - 4
  have hk4 : k + 4 = 2 ^ u := by omega
  let h := hPoly k
  let M := MPoly k
  let m := mPoly k
  let n := pyrGenVars h m
  have hh4 : 4 ≤ h := by dsimp only [h, hPoly]; omega
  have hM_ge : 256 * tri h ≤ M := Nat.le_refl _
  have hm_pos : 1 ≤ m := mPoly_pos k
  obtain ⟨hcomp, _, hdep_ub⟩ := hC n
  have hcomp_Cn : ComputesMonoFn (C n) (pyrGenEval h m (by omega) hm_pos) := by
    refine ⟨hcomp.1, fun z => ?_⟩
    rw [hcomp.2 z]
    exact pyrGenParamFamily_at hPoly mPoly _ _
      pyrVarsPoly_strictMono pyrVarsPoly_gt_idx k z
  have hlb_raw := razMcKenzie_monotoneCircuit_pyrGen_depth_lb h M hh4 hM_ge (C n) hcomp_Cn
  have hlogM_pos : 1 ≤ Nat.log 2 M := by
    have htri1 : 1 ≤ tri (k + 4) := tri_pos (by omega)
    have hM2 : 2 ≤ M := by dsimp only [M, MPoly]; omega
    exact (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by omega)
  have hlb : 2 ^ u - 1 ≤ 2 * circuitDepth (C n) := by
    have hh_sub : 2 ^ u - 1 ≤ h - 1 := by dsimp only [h, hPoly]; omega
    calc 2 ^ u - 1 ≤ (h - 1) * 1 := by omega
      _ ≤ (h - 1) * Nat.log 2 M := Nat.mul_le_mul_left _ hlogM_pos
      _ ≤ 2 * circuitDepth (C n) := hlb_raw
  have htri_le : tri h ≤ 2 ^ (2 * u) := by
    have h1 : tri h ≤ h * h := by
      dsimp only [tri]
      have : h ≤ h * h := Nat.le_mul_of_pos_right h (by omega)
      rw [Nat.mul_add, Nat.mul_one]; omega
    have h2 : h * h = 2 ^ (2 * u) := by
      dsimp only [h, hPoly]; rw [hk4, ← Nat.pow_add, Nat.two_mul]
    exact h2 ▸ h1
  have hM_le : M ≤ 2 ^ (2 * u + 8) := by
    dsimp only [M, MPoly]
    calc 256 * tri h ≤ 2 ^ 8 * 2 ^ (2 * u) := Nat.mul_le_mul_left 256 htri_le
      _ = 2 ^ (2 * u + 8) := by rw [← Nat.pow_add]; congr 1; omega
  have hm_le : m ≤ 2 ^ (10 * u + 40) := by
    dsimp only [m, mPoly]
    calc M ^ 5 ≤ (2 ^ (2 * u + 8)) ^ 5 := Nat.pow_le_pow_left hM_le 5
      _ = 2 ^ ((2 * u + 8) * 5) := (Nat.pow_mul 2 _ 5).symm
      _ = 2 ^ (10 * u + 40) := by congr 1; omega
  have hm3_le : m ^ 3 ≤ 2 ^ (30 * u + 120) := by
    calc m ^ 3 ≤ (2 ^ (10 * u + 40)) ^ 3 := Nat.pow_le_pow_left hm_le 3
      _ = 2 ^ ((10 * u + 40) * 3) := (Nat.pow_mul 2 _ 3).symm
      _ = 2 ^ (30 * u + 120) := by congr 1; omega
  have hn_lt : n + 2 < 2 ^ (100 * u) := by
    have hterm1 : h * m ≤ 2 ^ (33 * u + 120) := by
      calc h * m ≤ 2 ^ u * 2 ^ (10 * u + 40) := by
            have : h = 2 ^ u := by dsimp only [h, hPoly]; exact hk4
            rw [this]; exact Nat.mul_le_mul_left _ hm_le
        _ = 2 ^ (u + (10 * u + 40)) := (Nat.pow_add 2 _ _).symm
        _ ≤ 2 ^ (33 * u + 120) := Nat.pow_le_pow_right (by decide) (by omega)
    have hterm2 : tri (h - 1) * m ^ 3 ≤ 2 ^ (33 * u + 120) := by
      have h1 : tri (h - 1) ≤ 2 ^ (2 * u) := Nat.le_trans (tri_mono (Nat.sub_le h 1)) htri_le
      calc tri (h - 1) * m ^ 3 ≤ 2 ^ (2 * u) * 2 ^ (30 * u + 120) := Nat.mul_le_mul h1 hm3_le
        _ = 2 ^ (2 * u + (30 * u + 120)) := (Nat.pow_add 2 _ _).symm
        _ ≤ 2 ^ (33 * u + 120) := Nat.pow_le_pow_right (by decide) (by omega)
    have hterm3 : m ≤ 2 ^ (33 * u + 120) :=
      Nat.le_trans hm_le (Nat.pow_le_pow_right (by decide) (by omega))
    have hpow_sum : 3 * 2 ^ (33 * u + 120) + 2 < 2 ^ (100 * u) := by
      have h4 : 4 * 2 ^ (33 * u + 120) ≤ 2 ^ (100 * u) := by
        calc 4 * 2 ^ (33 * u + 120) = 2 ^ 2 * 2 ^ (33 * u + 120) := by
              rw [show (4 : Nat) = 2 ^ 2 by decide]
          _ = 2 ^ (33 * u + 120 + 2) := by rw [← Nat.pow_add]; congr 1; omega
          _ ≤ 2 ^ (100 * u) := Nat.pow_le_pow_right (by decide) (by omega)
      have hpos : 2 < 2 ^ (33 * u + 120) := by
        calc 2 < 2 ^ 2 := by decide
          _ ≤ 2 ^ (33 * u + 120) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    dsimp only [n, pyrGenVars]
    omega
  have hlog_n : Nat.log 2 (n + 2) ≤ 100 * (2 ^ t) := by
    exact nat_log_pow2_add_le (by omega) hn_lt
  have hub : 2 * circuitDepth (C n) ≤ 2 * cD * 100 ^ i * (2 ^ t) ^ i + 2 * d0 := by
    have hpow_log : (Nat.log 2 (n + 2)) ^ i ≤ (100 * (2 ^ t)) ^ i :=
      Nat.pow_le_pow_left hlog_n i
    rw [Nat.mul_pow] at hpow_log
    have h1 : 2 * (cD * (Nat.log 2 (n + 2)) ^ i + d0) ≤
        2 * (cD * (100 ^ i * (2 ^ t) ^ i) + d0) :=
      Nat.mul_le_mul_left 2 (Nat.add_le_add_right (Nat.mul_le_mul_left cD hpow_log) d0)
    have h2 : 2 * (cD * (100 ^ i * (2 ^ t) ^ i) + d0) =
        2 * cD * 100 ^ i * (2 ^ t) ^ i + 2 * d0 := by ring
    exact Nat.le_trans (Nat.mul_le_mul_left 2 hdep_ub) (h2 ▸ h1)
  have hpow_pos : 1 ≤ (2 ^ t) ^ i := Nat.pow_pos (Nat.pow_pos (by decide))
  have hsum_big : 2 * cD * 100 ^ i * (2 ^ t) ^ i + 2 * d0 + 16 ≤ A_poly * (2 ^ t) ^ i := by
    have hd : 2 * d0 + 16 ≤ (2 * d0 + 16) * (2 ^ t) ^ i := Nat.le_mul_of_pos_right _ hpow_pos
    calc 2 * cD * 100 ^ i * (2 ^ t) ^ i + 2 * d0 + 16
        ≤ 2 * cD * 100 ^ i * (2 ^ t) ^ i + (2 * d0 + 16) * (2 ^ t) ^ i := by omega
      _ = A_poly * (2 ^ t) ^ i := by dsimp only [A_poly]; ring
  have hlt_pow : A_poly * (2 ^ t) ^ i < 2 ^ u := ht_big
  omega

/-- Strict separation `mNC ⊊ mP`. -/
theorem monotone_p_not_subseteq_monotone_nc :
    ∃ F : BoolFamily, IsMonotoneFamily F ∧ InMonotoneP F ∧ ¬ InMonotoneNC F := by
  refine ⟨pyrGenPolyFamily, isMonotone_pyrGenPolyFamily, inMonotoneP_pyrGenPolyFamily, ?_⟩
  intro ⟨i, hi⟩
  exact not_inMonotoneNCLevel_pyrGenPolyFamily i hi

/-- Strict separation `mNL ⊊ mP` via Savitch's simulation `mNL ⊆ mNC^2` and
`pyrGenPolyFamily`. -/
theorem monotone_nl_strict_subset_monotone_p :
    (∀ F : BoolFamily, InMonotoneNL F → InMonotoneP F) ∧
    (∃ F : BoolFamily, IsMonotoneFamily F ∧ InMonotoneP F ∧ ¬ InMonotoneNL F) := by
  refine ⟨fun _ hF => monotoneNCLevel_subset_monotoneP (inMonotoneNL_subset_mNC2 hF),
    ⟨pyrGenPolyFamily, isMonotone_pyrGenPolyFamily, inMonotoneP_pyrGenPolyFamily, ?_⟩⟩
  intro hNL
  exact not_inMonotoneNCLevel_pyrGenPolyFamily 2 (inMonotoneNL_subset_mNC2 hNL)

/-- Master synthesis contrasting the strict monotone `NC` hierarchy (`mNC^i ⊊ mNC^{i+1}`,
`mNC ⊊ mP`, `mNL ⊊ mP`) against Karchmer–Wigderson formula equivalence, Razborov–Alon–Boppana
monotone lower bounds, parity interpolation inapproximability, and Spira (`1971`) `O(log S)`
balancing (`NC¹ = Formula`). -/
theorem monotone_vs_nonmonotone_nc_barrier_atlas :
    (∀ i : Nat, 1 ≤ i →
      ∃ F : BoolFamily, IsMonotoneFamily F ∧
        InMonotoneNCLevel (i + 1) F ∧ ¬ InMonotoneNCLevel i F) ∧
    (∃ F : BoolFamily, IsMonotoneFamily F ∧ InMonotoneP F ∧ ¬ InMonotoneNC F) ∧
    ((∀ F : BoolFamily, InMonotoneNL F → InMonotoneP F) ∧
      (∃ F : BoolFamily, IsMonotoneFamily F ∧ InMonotoneP F ∧ ¬ InMonotoneNL F)) ∧
    (∀ {n : Nat} (_hn : 0 < n) (f : Assignment n → Bool) (d : Nat),
      (∃ π : KWProtocol n, π.depth ≤ d ∧ π.SolvesMonoKW f) ↔
        (∃ φ : MonoFormula n, φ.depth ≤ d ∧ ∀ x, φ.eval x = f x)) ∧
    (∀ (t n : Nat) (_ht : 2 ≤ t) (_hn : 256 * t ^ 8 ≤ n)
      (C : MonotoneCircuit (n * n)),
      SeparatesCliqueColoring n (t ^ 2 + 1) C → 2 ^ t ≤ C.size) ∧
    (∀ (m : Nat) (_hm : 2 ≤ m),
      ((parityInterpCircuit m).WellFormed ∧
       (parityInterpCircuit m).size = 4 * m ∧
       ∀ x : Assignment m, (parityInterpCircuit m).eval x = parityFn m x) ∧
      (∀ C : MonotoneCircuit m,
        2 ^ (m - 2) ≤
          (Finset.univ.filter (fun x : Assignment m => C.eval x ≠ parityFn m x)).card)) ∧
    (∀ (φ : BForm) (ρ : Nat → Bool),
      (spiraBalance φ).bEval ρ = φ.bEval ρ ∧
      (spiraBalance φ).bDepth ≤ 6 * Nat.log2 (φ.bSize + 2) + 4 ∧
      (spiraBalance φ).bSize ≤ 6 * (φ.bSize + 1) ^ 4) := by
  refine ⟨monotone_nc_strict_hierarchy, monotone_p_not_subseteq_monotone_nc,
    monotone_nl_strict_subset_monotone_p, ?_, ?_, ?_, ?_⟩
  · intro n hn f d; exact kw_monotone_depth_iff hn f d
  · intro t n ht hn C hsep; exact razborov_alon_boppana_exp_bound ht hn hsep
  · intro m hm; exact parity_linear_interp_vs_monotone_inapprox hm
  · intro φ ρ; exact ⟨bEval_spiraBalance ρ φ, bDepth_spiraBalance_le φ, bSize_spiraBalance_le φ⟩

end PNP.MonotoneNCHierarchySeparations
