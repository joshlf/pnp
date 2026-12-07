/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/

import PNP.GHS91AEComplexTimeModelCore

/-!
# Geske–Huynh–Seiferas (1991) Tight Almost-Everywhere Time Hierarchy & `P`-Bi-Immunity

This module formalizes the flagship theorems of John G. Geske, Dung T. Huynh, and Joel I. Seiferas
(1991), *"A note on almost-everywhere-complex sets and separating deterministic-time-complexity
classes"*, *Information and Computation* **92**(1):97–104 (`doi:10.1016/0890-5401(91)90022-t`).

## Architecture

1. **Requirement Indexing & Budgeted Queue-Agenda Search (`phase2Prog`, `ghsPhase2Val`):**
   - Bijective encoding of diagonalization requirements `r ↦ (code, coeff, mode)` covering every
     `DTMProg` machine `M`, every linear scaling constant `c`, and both bi-immunity polarities
     (`mode = 0` refuting `S ⊆ L`, `mode = 1` refuting `S ⊆ complLang L`).
   - Concrete `DTMProg` subroutine `phase2Prog P_t` scanning uncancelled requirements inside a
     `budgetLoop` of step budget `B₂ = T(|x|) / 2` using `simUniversal` (with full Hennie–Stearns
     two-tape simulation overhead `hsSimCost`).
   - Proves exact shape (`r_win ≤ B₂`), soundness (a winning requirement is uncancelled and halts
     with output `true` within `c * t(|x|) + c` steps), and bounded-cost reachability under
     `TimeHierarchyGap t T`.
2. **Delayed Lookback History Reconstruction (`stepWorkProg`, `lookupHistProg`, `phase1Prog`):**
   - Pure bottom-up history specification `ghsHistStep`, `ghsCumWork`, `ghsHorizon`, `ghsCancelled`,
     `ghsWinner`, and `ghsLang t T : Lang`.
   - Concrete `DTMProg` diagonalizer `ghsDiagProg P_t P_T` reconstructing the exact cancelled
     bitmask `ghsCancelled t T (ghsHorizon t T |x|)` within `O(T(|x|))` bit-charged steps via
     `stepWorkProg` and `lookupHistProg`, then running `phase2Prog P_t` on `x`.
   - Proves `ghsDiagProg_inDTIME` (`InDTIME T (ghsLang t T)`), `ghsHorizon_unbounded`, and the
     priority cancellation theorem `ghsWinner_refutes_infinite_trigger`.
3. **Three Flagship Theorems:**
   - **Flagship Theorem 1 (`ghs91_ae_time_hierarchy`):** For any `TimeConstructible t`,
     monotone `TimeConstructible T` with `TimeHierarchyGap t T` (`t(n) · log(t(n) + 2) = o(T(n))`),
     `ghsLang t T` lies in `InDTIME T`, is `DTIME(t)`-bi-immune, is almost-everywhere `DTIME(t)`-
     hard, has `{0, 1}^*` as a whole-domain `DTIME(t)`-complexity core, and satisfies
     `¬ InIODTIME t (ghsLang t T)` and `¬ InDTIME t (ghsLang t T)`.
   - **Flagship Theorem 2 (`ghs91_poly_ae_hierarchy_and_bi_immunity`):**
     Instantiates Flagship Theorem 1 cleanly to all polynomial levels `k ≥ 1` (`DTIME((n+2)^(k+1))`
     vs. `DTIME((n+2)^k)`), to the tight polylog gap `DTIME((n+2)^k · (log((n+2)^k + 2) + 1)^2)`
     vs. `DTIME((n+2)^k)`, and constructs an explicit `P`-bi-immune, almost-everywhere `P`-hard
     language in `InE` (`DTIME(2^(n+2))`) via `t(n) = 2^(n/2)`.
   - **Flagship Theorem 3 (`ghs91_strong_separation_and_core`):**
     Proves two-sided complement-closed strong separation (`ghsLang t T` and `complLang` both in
     `InDTIME T` and `DTIME(t)`-bi-immune), infinite two-sided disagreement with every
     `S ∈ InDTIME t` (when `LinearOrAbove t`), and finite agreement domain for every sound partial
     `DTIME(t)` decider of `ghsLang t T`.
-/

set_option autoImplicit false

namespace PNP.GHS91AETimeHierarchyTheoremCore

open PNP.GHS91AEComplexTimeModelCore

private theorem nat_size_add_le (a b : Nat) :
    Nat.size (a + b) ≤ max (Nat.size a) (Nat.size b) + 1 := by
  apply Nat.size_le.mpr
  have ha := Nat.lt_size_self a
  have hb := Nat.lt_size_self b
  have h1 := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (le_max_left (Nat.size a) (Nat.size b))
  have h2 := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (le_max_right (Nat.size a) (Nat.size b))
  rw [Nat.pow_succ]; omega

private theorem nat_size_mul_le (a b : Nat) :
    Nat.size (a * b) ≤ Nat.size a + Nat.size b + 1 := by
  apply Nat.size_le.mpr
  have hmul := Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_size_self a) (Nat.lt_size_self b)
  rw [← Nat.pow_add] at hmul
  have hp := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (Nat.le_succ (Nat.size a + Nat.size b))
  omega

private theorem nat_mul_succ_succ_le (c t : Nat) : c * t + c + 1 ≤ (c + 1) * (t + 1) := by
  simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega

private theorem nat_mul_succ_add2_le (c t : Nat) : c * t + c + 2 ≤ (c + 1) * (t + 2) := by
  simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul]; omega

/-! ## Section 1: Requirement Indexing & Phase-2 Budgeted Agenda Search -/

/-- Decoded Gödel number of the machine targeted by requirement `r`. -/
def reqCode (r : Nat) : Nat := (Nat.unpair (r / 2)).1

/-- Decoded linear-scaling constant `c` targeted by requirement `r`. -/
def reqCoeff (r : Nat) : Nat := (Nat.unpair (r / 2)).2

/-- Polarity bit of requirement `r`: `false` (`r % 2 = 0`) refutes `S ⊆ L`, while `true`
(`r % 2 = 1`) refutes `S ⊆ complLang L`. -/
def reqOutBit (r : Nat) : Bool := r % 2 == 1

/-- Canonical requirement index for machine `M`, constant `c`, and target output bit `want`. -/
def encodeReq (M : DTMProg) (c : Nat) (want : Bool) : Nat :=
  2 * Nat.pair (encodeProg M) c + if want then 1 else 0

/-- Round-trip decoding of `reqCode` on `encodeReq`. -/
@[simp] theorem reqCode_encodeReq (M : DTMProg) (c : Nat) (want : Bool) :
    reqCode (encodeReq M c want) = encodeProg M := by
  unfold reqCode encodeReq
  cases want <;> simp [show ∀ a, (2 * a + 1) / 2 = a by intro a; omega]

/-- Round-trip decoding of `reqCoeff` on `encodeReq`. -/
@[simp] theorem reqCoeff_encodeReq (M : DTMProg) (c : Nat) (want : Bool) :
    reqCoeff (encodeReq M c want) = c := by
  unfold reqCoeff encodeReq
  cases want <;> simp [show ∀ a, (2 * a + 1) / 2 = a by intro a; omega]

/-- Round-trip decoding of `reqOutBit` on `encodeReq`. -/
@[simp] theorem reqOutBit_encodeReq (M : DTMProg) (c : Nat) (want : Bool) :
    reqOutBit (encodeReq M c want) = want := by
  unfold reqOutBit encodeReq
  cases want <;> simp [show ∀ a, (2 * a + 1) % 2 = 1 by intro a; omega]

/-- Environment passed to the Phase-2 agenda `budgetLoop`:
`[nat t_n, pair (word x) (pair (nat C) (nat B₂))]`. -/
def agendaEnv (t_n : Nat) (x : Word) (C B₂ : Nat) : List Val :=
  [.nat t_n, .pair (.word x) (.pair (.nat C) (.nat B₂))]

/-- Loop condition for Phase-2 agenda search: continue while `found = 0` (`!(snd state)`). -/
def agendaCondProg : DTMProg :=
  .uop .notBool (.uop .snd (.var 0))

/-- Loop body for Phase-2 agenda search in `state :: agendaEnv t_n x C B₂`, where
`state = pair (nat r) (nat found)`:
skips `r` if `testBit C r = 1`, else simulates `decodeProg (reqCode r)` on `x` for
`reqCoeff r * t_n + reqCoeff r` steps via `simUniversal`, stopping at `(r, 1)` on acceptance. -/
def agendaBodyProg : DTMProg :=
  .letE (.uop .fst (.var 0)) -- var 0 = r, var 2 = t_n, var 3 = (x, (C, B₂))
    (.ite (.bop .testBit (.uop .fst (.uop .snd (.var 3))) (.var 0))
      (.bop .mkPair (.uop .succ (.var 0)) (.const (.nat 0)))
      (.letE (.uop .div2 (.var 0)) -- var 0 = q = r/2, var 1 = r, var 3 = t_n, var 4 = (x, (C, B₂))
        (.letE (.uop .unpairR (.var 0)) -- var 0 = c, var 1 = q, var 2 = r, var 4 = t_n, var 5 = pkg
          (.letE
            (.simUniversal
              (.uop .unpairL (.var 1))
              (.uop .fst (.var 5))
              (.bop .add (.bop .mul (.var 0) (.var 4)) (.var 0)))
            -- var 0 = simRes, var 1 = c, var 2 = q, var 3 = r
            (.ite (.uop .fst (.var 0))
              (.ite (.uop .snd (.var 0))
                (.bop .mkPair (.var 3) (.const (.nat 1)))
                (.bop .mkPair (.uop .succ (.var 3)) (.const (.nat 0))))
              (.bop .mkPair (.uop .succ (.var 3)) (.const (.nat 0))))))))

/-- Complete Phase-2 subroutine expecting singleton input `[pair (word x) (pair (nat C) (nat B₂))]`,
computing `t(|x|)` via `P_t` and running the budgeted agenda search for `B₂` steps. -/
def phase2Prog (P_t : DTMProg) : DTMProg :=
  .letE (.withInput (.uop .fst (.var 0)) P_t)
    (.budgetLoop
      (.uop .snd (.uop .snd (.var 1)))
      (.const (.pair (.nat 0) (.nat 0)))
      agendaCondProg
      agendaBodyProg)

/-- Pure mathematical result of the Phase-2 budgeted agenda search on `(x, C, B₂)` with clock `t`. -/
def ghsPhase2Val (t : Nat → Nat) (x : Word) (C B₂ : Nat) : Val :=
  evalBudgetLoop B₂ (agendaEnv (t x.length) x C B₂)
    (.pair (.nat 0) (.nat 0)) agendaCondProg agendaBodyProg

/-- Exact evaluation of `agendaCondProg` on state `(r, f)`. -/
private theorem evalDTM_agendaCond {rem r f t_n C B₂ : Nat} {x : Word} (hrem : 3 ≤ rem) :
    evalDTM rem (.pair (.nat r) (.nat f) :: agendaEnv t_n x C B₂) agendaCondProg =
      some (Val.ofBool (!(Val.nat f).toBool), 3) := by
  have hv0 : evalDTM rem (.pair (.nat r) (.nat f) :: agendaEnv t_n x C B₂) (.var 0) =
      some (.pair (.nat r) (.nat f), 1) := evalDTM_var (by omega)
  have hsnd : evalDTM rem (.pair (.nat r) (.nat f) :: agendaEnv t_n x C B₂) (.uop .snd (.var 0)) =
      some (.nat f, 2) := evalDTM_uop hv0 (by dsimp [uopCost]; omega)
  exact evalDTM_uop hsnd (by dsimp [uopCost]; omega)

private theorem evalDTM_var' {f f0 idx : Nat} {env : List Val} (hf : f0 ≤ f)
    (h1 : 1 ≤ f0 := by decide) : evalDTM f env (.var idx) = some (env.getD idx (.nat 0), 1) :=
  evalDTM_var (le_trans h1 hf)

private theorem evalDTM_const' {f f0 : Nat} {v : Val} {env : List Val} (hf : f0 ≤ f)
    (h1 : 1 ≤ f0 := by decide) : evalDTM f env (.const v) = some (v, 1) :=
  evalDTM_const (le_trans h1 hf)

private theorem evalDTM_fst' {f f0 s : Nat} {env : List Val} {e : DTMProg} {a b : Val}
    (he : evalDTM f env e = some (.pair a b, s)) (hf : f0 ≤ f) (hs : s + 1 ≤ f0 := by decide) :
    evalDTM f env (.uop .fst e) = some (a, s + 1) := evalDTM_uop he (le_trans hs hf)

private theorem evalDTM_snd' {f f0 s : Nat} {env : List Val} {e : DTMProg} {a b : Val}
    (he : evalDTM f env e = some (.pair a b, s)) (hf : f0 ≤ f) (hs : s + 1 ≤ f0 := by decide) :
    evalDTM f env (.uop .snd e) = some (b, s + 1) := evalDTM_uop he (le_trans hs hf)

private theorem evalDTM_succ {f s : Nat} {env : List Val} {e : DTMProg} {n : Nat}
    (he : evalDTM f env e = some (.nat n, s)) (hf : s + (n.size + 1) ≤ f) :
    evalDTM f env (.uop .succ e) = some (.nat (n + 1), s + (n.size + 1)) := evalDTM_uop he hf

private theorem evalDTM_div2 {f s : Nat} {env : List Val} {e : DTMProg} {n : Nat}
    (he : evalDTM f env e = some (.nat n, s)) (hf : s + (n.size + 1) ≤ f) :
    evalDTM f env (.uop .div2 e) = some (.nat (n / 2), s + (n.size + 1)) := evalDTM_uop he hf

private theorem evalDTM_natSize {f s : Nat} {env : List Val} {e : DTMProg} {n : Nat}
    (he : evalDTM f env e = some (.nat n, s)) (hf : s + (n.size + 1) ≤ f) :
    evalDTM f env (.uop .natSize e) = some (.nat n.size, s + (n.size + 1)) := evalDTM_uop he hf

private theorem evalDTM_add {f s₁ s₂ : Nat} {env : List Val} {e₁ e₂ : DTMProg} {a b : Nat}
    (h1 : evalDTM f env e₁ = some (.nat a, s₁))
    (h2 : evalDTM (f - s₁) env e₂ = some (.nat b, s₂))
    (hf : s₁ + s₂ + (a.size + b.size + 1) ≤ f) :
    evalDTM f env (.bop .add e₁ e₂) = some (.nat (a + b), s₁ + s₂ + (a.size + b.size + 1)) :=
  evalDTM_bop h1 h2 hf

private theorem evalDTM_mkPair {f s₁ s₂ : Nat} {env : List Val} {e₁ e₂ : DTMProg} {v₁ v₂ : Val}
    (h1 : evalDTM f env e₁ = some (v₁, s₁)) (h2 : evalDTM (f - s₁) env e₂ = some (v₂, s₂))
    (hf : s₁ + s₂ + 1 ≤ f) :
    evalDTM f env (.bop .mkPair e₁ e₂) = some (.pair v₁ v₂, s₁ + s₂ + 1) := evalDTM_bop h1 h2 hf

private theorem evalDTM_ite_true' {f : Nat} {c t f' : DTMProg} {vc vt : Val} {sc st : Nat}
    {env : List Val} (hc : evalDTM f env c = some (vc, sc)) (hvc : vc.toBool = true)
    (ht : evalDTM (f - (sc + 1)) env t = some (vt, st)) :
    evalDTM f env (.ite c t f') = some (vt, sc + st + 1) :=
  evalDTM_ite_true hc hvc ht
    (by have := evalDTM_steps_pos ht; have := evalDTM_steps_le ht; omega)

private theorem evalDTM_ite_false' {f : Nat} {c t f' : DTMProg} {vc vf : Val} {sc sf : Nat}
    {env : List Val} (hc : evalDTM f env c = some (vc, sc)) (hvc : vc.toBool = false)
    (hfb : evalDTM (f - (sc + 1)) env f' = some (vf, sf)) :
    evalDTM f env (.ite c t f') = some (vf, sc + sf + 1) :=
  evalDTM_ite_false hc hvc hfb
    (by have := evalDTM_steps_pos hfb; have := evalDTM_steps_le hfb; omega)

private theorem evalDTM_letE' {f : Nat} {vE body : DTMProg} {vv vb : Val} {sv sb : Nat}
    {env : List Val} (hv : evalDTM f env vE = some (vv, sv))
    (hb : evalDTM (f - (sv + 1)) (vv :: env) body = some (vb, sb)) :
    evalDTM f env (.letE vE body) = some (vb, sv + sb + 1) :=
  evalDTM_letE hv hb (by have := evalDTM_steps_pos hb; have := evalDTM_steps_le hb; omega)

private theorem evalDTM_withInput' {f : Nat} {argE body : DTMProg} {va vb : Val} {sa sb : Nat}
    {env : List Val} (ha : evalDTM f env argE = some (va, sa))
    (hb : evalDTM (f - (sa + 1)) [va] body = some (vb, sb)) :
    evalDTM f env (.withInput argE body) = some (vb, sa + sb + 1) :=
  evalDTM_withInput ha hb
    (by have := evalDTM_steps_pos hb; have := evalDTM_steps_le hb; omega)

private theorem evalWhile_steps_pos {fuel : Nat} {env : List Val} {st : Val} {c b : DTMProg}
    {v : Val} {s : Nat} (h : evalWhile fuel env st c b = some (v, s)) : 1 ≤ s := by
  rw [evalWhile] at h; split at h; swap; simp at h
  cases hcond : evalDTM (fuel - 1) (st :: env) c with
  | none => simp [hcond] at h
  | some p =>
      simp only [hcond] at h; split at h
      · split at h <;> (simp_all; try omega)
      · split at h; swap; simp at h
        cases hbody : evalDTM (fuel - (p.2 + 1)) (st :: env) b with
        | none => simp [hbody] at h
        | some p2 =>
            simp only [hbody] at h; split at h; swap; simp at h
            cases hrec : evalWhile (fuel - (p.2 + p2.2 + 1)) env p2.1 c b <;> (simp_all; try omega)

/-- Upper bound on the step cost of a single Phase-2 agenda iteration at requirement `r` and
time value `t_n`. -/
def agendaIterCostBound (r t_n : Nat) : Nat :=
  let c := reqCoeff r
  let code := reqCode r
  let bud := c * t_n + c
  100 + 2 * r + 6 * Nat.size r + 6 * (Nat.size c + 1) * (Nat.size t_n + 2) +
    2 * Nat.size (c * t_n) + hsSimCost (progSize (decodeProg code)) bud

/-- Helper: `agendaIterCostBound r t_n` is bounded by `K * (t_n + 1) * (Nat.log 2 (t_n + 2) + 1)`
for an explicit constant `K` depending only on `r`. -/
theorem agendaIterCostBound_le_gap_mul (r : Nat) :
    ∃ K : Nat, ∀ t_n : Nat,
      agendaIterCostBound r t_n ≤ K * (t_n + 1) * (Nat.log 2 (t_n + 2) + 1) := by
  set c := reqCoeff r
  set sz := progSize (decodeProg (reqCode r))
  refine ⟨100 + 2 * r + 6 * Nat.size r + 20 * (Nat.size c + 2) +
      (sz + 1) * (c + 1) * (Nat.log 2 (c + 1) + 4), fun t_n => ?_⟩
  have hszt : Nat.size t_n ≤ t_n + 1 := nat_size_le_succ t_n
  have hsz_ct := nat_size_mul_le c t_n
  have hbud_le := nat_mul_succ_succ_le c t_n
  have hlog_le : Nat.log 2 (c * t_n + c + 2) + 1 ≤
      (Nat.log 2 (c + 1) + 4) * (Nat.log 2 (t_n + 2) + 1) := by
    have hmono := Nat.log_mono_right (b := 2) (nat_mul_succ_add2_le c t_n)
    have hmul := nat_log_mul_le (c + 1) (t_n + 2)
    have hpos : 1 ≤ Nat.log 2 (t_n + 2) + 1 := Nat.succ_pos _
    have hA := Nat.le_mul_of_pos_right (Nat.log 2 (c + 1)) hpos
    have h4 := Nat.mul_le_mul_left 4 hpos
    rw [Nat.add_mul]; omega
  have hhs : hsSimCost sz (c * t_n + c) ≤
      ((sz + 1) * (c + 1) * (Nat.log 2 (c + 1) + 4)) * (t_n + 1) * (Nat.log 2 (t_n + 2) + 1) := by
    unfold hsSimCost
    have h1 := Nat.mul_le_mul_left (sz + 1) hbud_le
    have h2 := Nat.mul_le_mul h1 hlog_le
    simp only [Nat.mul_assoc] at h2 ⊢
    rw [Nat.mul_left_comm (t_n + 1) (Nat.log 2 (c + 1) + 4)] at h2; exact h2
  have hmul_sz : 6 * (Nat.size c + 1) * (Nat.size t_n + 2) + 2 * Nat.size (c * t_n) ≤
      20 * (Nat.size c + 2) * (t_n + 1) := by
    have h1 : (Nat.size c + 1) * (Nat.size t_n + 2) ≤ (Nat.size c + 1) * (3 * (t_n + 1)) :=
      Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_left_comm (Nat.size c + 1) 3] at h1
    have h2 : Nat.size (c * t_n) ≤ (Nat.size c + 2) * (t_n + 1) := by
      have hsz_m := nat_size_mul_le c t_n
      have hsz_t : Nat.size t_n ≤ t_n := Nat.size_le.mpr Nat.lt_two_pow_self
      have ha : Nat.size c ≤ Nat.size c * (t_n + 1) :=
        Nat.le_mul_of_pos_right _ (Nat.succ_pos t_n)
      have hb : 2 * (t_n + 1) ≤ (Nat.size c + 2) * (t_n + 1) :=
        Nat.mul_le_mul_right _ (by omega : 2 ≤ Nat.size c + 2)
      have hc : (Nat.size c + 2) * (t_n + 1) = Nat.size c * (t_n + 1) + 2 * (t_n + 1) :=
        Nat.add_mul _ _ _
      omega
    have h3 : 6 * ((Nat.size c + 1) * (Nat.size t_n + 2)) ≤
        18 * ((Nat.size c + 1) * (t_n + 1)) := by
      have := Nat.mul_le_mul_left 6 h1; omega
    have h4 : (Nat.size c + 1) * (t_n + 1) ≤ (Nat.size c + 2) * (t_n + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    simp only [Nat.mul_assoc] at h3 ⊢; omega
  have hLpos : 1 ≤ Nat.log 2 (t_n + 2) + 1 := Nat.succ_pos _
  have hTpos : 1 ≤ (t_n + 1) * (Nat.log 2 (t_n + 2) + 1) := Nat.mul_pos (Nat.succ_pos _) hLpos
  set A := 100 + 2 * r + 6 * Nat.size r
  set B := 20 * (Nat.size c + 2)
  set D := (sz + 1) * (c + 1) * (Nat.log 2 (c + 1) + 4)
  have hA : A ≤ A * (t_n + 1) * (Nat.log 2 (t_n + 2) + 1) := by
    have := Nat.le_mul_of_pos_right A hTpos; rwa [← Nat.mul_assoc] at this
  have hB : B * (t_n + 1) ≤ B * (t_n + 1) * (Nat.log 2 (t_n + 2) + 1) :=
    Nat.le_mul_of_pos_right _ hLpos
  have hdist : (A + B + D) * (t_n + 1) * (Nat.log 2 (t_n + 2) + 1) =
      A * (t_n + 1) * (Nat.log 2 (t_n + 2) + 1) +
      B * (t_n + 1) * (Nat.log 2 (t_n + 2) + 1) +
      D * (t_n + 1) * (Nat.log 2 (t_n + 2) + 1) := by simp only [Nat.add_mul]
  have hbound_eq : agendaIterCostBound r t_n =
      A + (6 * (Nat.size c + 1) * (Nat.size t_n + 2) + 2 * Nat.size (c * t_n)) +
        hsSimCost sz (c * t_n + c) := by
    unfold agendaIterCostBound; dsimp only [A, c, sz]; omega
  rw [hbound_eq]
  change A + (6 * (Nat.size c + 1) * (Nat.size t_n + 2) + 2 * Nat.size (c * t_n)) +
      hsSimCost sz (c * t_n + c) ≤ _
  have hB' : B * (t_n + 1) = 20 * (Nat.size c + 2) * (t_n + 1) := rfl
  omega

/-- Exact single-step evaluation of `agendaBodyProg` when `r` is already cancelled
(`Nat.testBit C r = true`). -/
private theorem evalDTM_agendaBody_cancelled {fuel r f t_n C B₂ : Nat} {x : Word}
    (hcan : Nat.testBit C r = true) (hf : 20 + r + Nat.size r ≤ fuel) :
    ∃ s ≤ 20 + r + Nat.size r,
      evalDTM fuel (.pair (.nat r) (.nat f) :: agendaEnv t_n x C B₂) agendaBodyProg =
        some (.pair (.nat (r + 1)) (.nat 0), s) := by
  set env0 := Val.pair (.nat r) (.nat f) :: agendaEnv t_n x C B₂
  set env1 := Val.nat r :: env0
  have hfc : 20 ≤ fuel := by clear * - hf; omega
  have hv0 : evalDTM fuel env0 (.var 0) = some (.pair (.nat r) (.nat f), 1) := evalDTM_var' hfc
  have hfst := evalDTM_fst' hv0 hfc
  set F1 := fuel - 3
  have hF1 : 17 + r + Nat.size r ≤ F1 := by clear * - hf; dsimp [F1]; omega
  have hF1c : 17 ≤ F1 := by clear * - hF1; omega
  have hv3 : evalDTM F1 env1 (.var 3) = some (.pair (.word x) (.pair (.nat C) (.nat B₂)), 1) :=
    evalDTM_var' hF1c
  have hC := evalDTM_fst' (evalDTM_snd' hv3 hF1c) hF1c
  have htb : evalDTM F1 env1 (.bop .testBit (.uop .fst (.uop .snd (.var 3))) (.var 0)) =
      some (Val.ofBool true, 3 + 1 + (r + 1)) := by
    have hF1_3 : 10 ≤ F1 - 3 := by clear * - hF1; omega
    have hr : evalDTM (F1 - 3) env1 (.var 0) = some (.nat r, 1) := evalDTM_var' hF1_3
    have h := evalDTM_bop (op := .testBit) hC hr
      (by clear * - hF1; dsimp [bopCost, Val.toNat]; omega)
    simpa [evalBOp, bopCost, Val.toNat, hcan] using h
  set F2 := F1 - (3 + 1 + (r + 1) + 1)
  have hF2 : 11 + Nat.size r ≤ F2 := by clear * - hF1; dsimp [F2]; omega
  have hF2c : 11 ≤ F2 := by clear * - hF2; omega
  have hr2 : evalDTM F2 env1 (.var 0) = some (.nat r, 1) := evalDTM_var' hF2c
  have hsucc := evalDTM_succ hr2 (by clear * - hF2; omega)
  have hc0 : evalDTM (F2 - (1 + (Nat.size r + 1))) env1 (.const (.nat 0)) = some (.nat 0, 1) :=
    evalDTM_const' (by clear * - hF2; omega : 4 ≤ F2 - (1 + (Nat.size r + 1)))
  have hpair := evalDTM_mkPair hsucc hc0 (by clear * - hF2; omega)
  exact ⟨_, by clear * -; omega, evalDTM_letE' hfst (evalDTM_ite_true' htb rfl hpair)⟩

/-- Exact single-step evaluation of `agendaBodyProg` when `r` is uncancelled
(`Nat.testBit C r = false`). -/
private theorem evalDTM_agendaBody_active {fuel r f t_n C B₂ : Nat} {x : Word}
    (hcan : Nat.testBit C r = false) (hf : agendaIterCostBound r t_n ≤ fuel) :
    ∃ s ≤ agendaIterCostBound r t_n,
      evalDTM fuel (.pair (.nat r) (.nat f) :: agendaEnv t_n x C B₂) agendaBodyProg =
        some (match runClocked (decodeProg (reqCode r)) x (reqCoeff r * t_n + reqCoeff r) with
              | some (true, _) => .pair (.nat r) (.nat 1)
              | _ => .pair (.nat (r + 1)) (.nat 0), s) := by
  set c := reqCoeff r
  set code := reqCode r
  set q := r / 2
  set bud := c * t_n + c
  set ovh := hsSimCost (progSize (decodeProg code)) bud
  have hszq : Nat.size q ≤ Nat.size r := Nat.size_le_size (Nat.div_le_self r 2)
  have hsz_unpL : Nat.size code ≤ Nat.size q := Nat.size_le_size (Nat.unpair_left_le q)
  have hsz_c : Nat.size c ≤ Nat.size q := Nat.size_le_size (Nat.unpair_right_le q)
  have hbound : agendaIterCostBound r t_n =
      100 + 2 * r + 6 * Nat.size r + 6 * (Nat.size c + 1) * (Nat.size t_n + 2) +
        2 * Nat.size (c * t_n) + ovh := rfl
  have hf' : 100 + 2 * r + 6 * Nat.size r + 6 * (Nat.size c + 1) * (Nat.size t_n + 2) +
      2 * Nat.size (c * t_n) + ovh ≤ fuel := hf
  set env0 := Val.pair (.nat r) (.nat f) :: agendaEnv t_n x C B₂
  set env1 := Val.nat r :: env0
  set env2 := Val.nat q :: env1
  set env3 := Val.nat c :: env2
  have hv0 : evalDTM fuel env0 (.var 0) = some (.pair (.nat r) (.nat f), 1) :=
    evalDTM_var (by clear * - hf'; omega)
  have hfc : 10 ≤ fuel := by clear * - hf'; omega
  have hfst := evalDTM_fst' hv0 hfc
  set F1 := fuel - 3
  have hF1 : 97 + 2 * r + 6 * Nat.size r + 6 * (Nat.size c + 1) * (Nat.size t_n + 2) +
      2 * Nat.size (c * t_n) + ovh ≤ F1 := by clear * - hf'; dsimp [F1]; omega
  have hF1c : 10 ≤ F1 := by clear * - hF1; omega
  have hv3 : evalDTM F1 env1 (.var 3) = some (.pair (.word x) (.pair (.nat C) (.nat B₂)), 1) :=
    evalDTM_var' hF1c
  have hC := evalDTM_fst' (evalDTM_snd' hv3 hF1c) hF1c
  have htb : evalDTM F1 env1 (.bop .testBit (.uop .fst (.uop .snd (.var 3))) (.var 0)) =
      some (Val.ofBool false, 3 + 1 + (r + 1)) := by
    have hr : evalDTM (F1 - 3) env1 (.var 0) = some (.nat r, 1) :=
      evalDTM_var (by clear * - hF1; omega)
    have h := evalDTM_bop (op := .testBit) hC hr
      (by clear * - hF1; dsimp [bopCost, Val.toNat]; omega)
    simpa [evalBOp, bopCost, Val.toNat, hcan] using h
  set F2 := F1 - (3 + 1 + (r + 1) + 1)
  have hF2 : 91 + r + 6 * Nat.size r + 6 * (Nat.size c + 1) * (Nat.size t_n + 2) +
      2 * Nat.size (c * t_n) + ovh ≤ F2 := by clear * - hF1; dsimp [F2]; omega
  have hdiv2 : evalDTM F2 env1 (.uop .div2 (.var 0)) = some (.nat q, 1 + (Nat.size r + 1)) := by
    have hr : evalDTM F2 env1 (.var 0) = some (.nat r, 1) := evalDTM_var (by clear * - hF2; omega)
    exact evalDTM_uop hr (by clear * - hF2; dsimp [uopCost, Val.toNat]; omega)
  set F3 := F2 - (1 + (Nat.size r + 1) + 1)
  have hF3 : 88 + r + 5 * Nat.size r + 6 * (Nat.size c + 1) * (Nat.size t_n + 2) +
      2 * Nat.size (c * t_n) + ovh ≤ F3 := by clear * - hF2; dsimp [F3]; omega
  have hunpR : evalDTM F3 env2 (.uop .unpairR (.var 0)) = some (.nat c, 1 + (Nat.size q + 1)) := by
    have hq0 : evalDTM F3 env2 (.var 0) = some (.nat q, 1) := evalDTM_var (by clear * - hF3; omega)
    exact evalDTM_uop hq0 (by clear * - hF3 hszq; dsimp [uopCost, Val.toNat]; omega)
  set F4 := F3 - (1 + (Nat.size q + 1) + 1)
  have hF4 : 85 + r + 4 * Nat.size r + 6 * (Nat.size c + 1) * (Nat.size t_n + 2) +
      2 * Nat.size (c * t_n) + ovh ≤ F4 := by clear * - hF3 hszq; dsimp [F4]; omega
  have hcode : evalDTM F4 env3 (.uop .unpairL (.var 1)) =
      some (.nat code, 1 + (Nat.size q + 1)) := by
    have hq1 : evalDTM F4 env3 (.var 1) = some (.nat q, 1) := evalDTM_var (by clear * - hF4; omega)
    exact evalDTM_uop hq1 (by clear * - hF4 hszq; dsimp [uopCost, Val.toNat]; omega)
  set sc := 1 + (Nat.size q + 1)
  have harg : evalDTM (F4 - sc) env3 (.uop .fst (.var 5)) = some (.word x, 2) := by
    have hp : evalDTM (F4 - sc) env3 (.var 5) =
        some (.pair (.word x) (.pair (.nat C) (.nat B₂)), 1) :=
      evalDTM_var (by clear * - hF4 hszq; dsimp [sc]; omega)
    exact evalDTM_fst' hp (by clear * - hF4 hszq; dsimp [sc]; omega : 4 ≤ F4 - sc)
  set F5 := F4 - (sc + 2)
  set sBud := (1 + 1 + (Nat.size c + 1) * (Nat.size t_n + 1)) + 1 +
      (Nat.size (c * t_n) + Nat.size c + 1)
  have hsBud_le : sBud ≤ 6 * (Nat.size c + 1) * (Nat.size t_n + 2) + 2 * Nat.size (c * t_n) := by
    dsimp [sBud]
    have h1 := Nat.le_mul_of_pos_right (Nat.size c + 1) (by omega : 1 ≤ Nat.size t_n + 2)
    have h2 := Nat.mul_le_mul_left (Nat.size c + 1) (by omega : Nat.size t_n + 1 ≤ Nat.size t_n + 2)
    rw [Nat.mul_assoc]; omega
  have hbud : evalDTM F5 env3 (.bop .add (.bop .mul (.var 0) (.var 4)) (.var 0)) =
      some (.nat bud, sBud) := by
    have h5le : sBud + 4 ≤ F5 := by
      clear * - hF4 hsBud_le hszq; dsimp [F5, sc, sBud]; omega
    have hc0 : evalDTM F5 env3 (.var 0) = some (.nat c, 1) := evalDTM_var (by clear * - h5le; omega)
    have ht4 : evalDTM (F5 - 1) env3 (.var 4) = some (.nat t_n, 1) :=
      evalDTM_var (by clear * - h5le; omega)
    have hmul : evalDTM F5 env3 (.bop .mul (.var 0) (.var 4)) =
        some (.nat (c * t_n), 1 + 1 + (Nat.size c + 1) * (Nat.size t_n + 1)) :=
      evalDTM_bop hc0 ht4 (by clear * - h5le; dsimp [bopCost, Val.toNat, sBud] at h5le ⊢; omega)
    have hc1 : evalDTM (F5 - (1 + 1 + (Nat.size c + 1) * (Nat.size t_n + 1))) env3 (.var 0) =
        some (.nat c, 1) :=
      evalDTM_var (by clear * - h5le; dsimp [sBud] at h5le; omega)
    exact evalDTM_bop hmul hc1
      (by clear * - h5le; dsimp [bopCost, Val.toNat, sBud] at h5le ⊢; omega)
  have hsim_le : sc + 2 + sBud + ovh ≤ F4 := by clear * - hF4 hsBud_le hszq; dsimp [sc]; omega
  have hsim_base := evalDTM_simUniversal hcode harg hbud hsim_le
  set sSim := sc + 2 + sBud + ovh
  set F6 := F4 - (sSim + 1)
  have hF6 : 20 + Nat.size r ≤ F6 := by
    clear * - hF4 hsBud_le hszq; dsimp [F6, sSim, sc]; omega
  have hF6c : 20 ≤ F6 := by clear * - hF6; omega
  have hF6_3 : 10 + Nat.size r ≤ F6 - 3 := by clear * - hF6; omega
  have hF6_3c : 10 ≤ F6 - 3 := by clear * - hF6_3; omega
  have hF6_6 : 7 + Nat.size r ≤ F6 - 3 - 3 := by clear * - hF6_3; omega
  have hF6_6c : 7 ≤ F6 - 3 - 3 := by clear * - hF6_6; omega
  cases hM : evalDTM bud [Val.word x] (decodeProg code) with
  | none =>
      have hsim : evalDTM F4 env3
          (.simUniversal (.uop .unpairL (.var 1)) (.uop .fst (.var 5))
            (.bop .add (.bop .mul (.var 0) (.var 4)) (.var 0))) =
          some (.pair (.nat 0) (.nat 0), sSim) := by simpa [Val.toNat, hM] using hsim_base
      set env4 := Val.pair (.nat 0) (.nat 0) :: env3
      have hv0' : evalDTM F6 env4 (.var 0) = some (.pair (.nat 0) (.nat 0), 1) := evalDTM_var' hF6c
      have hfst0 := evalDTM_fst' hv0' hF6c
      have hr3 : evalDTM (F6 - 3) env4 (.var 3) = some (.nat r, 1) := evalDTM_var' hF6_3c
      have hsucc := evalDTM_succ hr3 (by clear * - hF6_3; omega)
      have hc0 : evalDTM (F6 - 3 - (1 + (Nat.size r + 1))) env4 (.const (.nat 0)) = some (.nat 0, 1) :=
        evalDTM_const' (by clear * - hF6_3; omega : 4 ≤ F6 - 3 - (1 + (Nat.size r + 1)))
      have hpair := evalDTM_mkPair hsucc hc0 (by clear * - hF6_3; omega)
      have hres : (match runClocked (decodeProg (reqCode r)) x (reqCoeff r * t_n + reqCoeff r) with
          | some (true, _) => .pair (.nat r) (.nat 1)
          | _ => .pair (.nat (r + 1)) (.nat 0)) = Val.pair (.nat (r + 1)) (.nat 0) := by
        simp [runClocked, code, bud, c, hM]
      rw [hres]
      refine ⟨_, ?_, evalDTM_letE' hfst (evalDTM_ite_false' htb rfl
        (evalDTM_letE' hdiv2 (evalDTM_letE' hunpR (evalDTM_letE' hsim
          (evalDTM_ite_false' hfst0 rfl hpair)))))⟩
      dsimp [sSim, sc]; clear * - hbound hsBud_le hszq; omega
  | some p =>
      rcases p with ⟨vr, sr⟩
      have hsim : evalDTM F4 env3
          (.simUniversal (.uop .unpairL (.var 1)) (.uop .fst (.var 5))
            (.bop .add (.bop .mul (.var 0) (.var 4)) (.var 0))) =
          some (.pair (.nat 1) vr, sSim) := by simpa [Val.toNat, hM] using hsim_base
      set env4 := Val.pair (.nat 1) vr :: env3
      have hv0' : evalDTM F6 env4 (.var 0) = some (.pair (.nat 1) vr, 1) := evalDTM_var' hF6c
      have hfst1 := evalDTM_fst' hv0' hF6c
      have hv0'' : evalDTM (F6 - 3) env4 (.var 0) = some (.pair (.nat 1) vr, 1) := evalDTM_var' hF6_3c
      have hsnd1 := evalDTM_snd' hv0'' hF6_3c
      cases hvb : vr.toBool with
      | true =>
          have hv3' : evalDTM (F6 - 3 - 3) env4 (.var 3) = some (.nat r, 1) := evalDTM_var' hF6_6c
          have hc1 : evalDTM (F6 - 3 - 3 - 1) env4 (.const (.nat 1)) = some (.nat 1, 1) :=
            evalDTM_const' (by clear * - hF6_6; omega : 4 ≤ F6 - 3 - 3 - 1)
          have hpair := evalDTM_mkPair hv3' hc1 (by clear * - hF6_6; omega)
          have hres : (match runClocked (decodeProg (reqCode r)) x (reqCoeff r * t_n + reqCoeff r) with
              | some (true, _) => .pair (.nat r) (.nat 1)
              | _ => .pair (.nat (r + 1)) (.nat 0)) = Val.pair (.nat r) (.nat 1) := by
            simp [runClocked, code, bud, c, hM, hvb]
          rw [hres]
          refine ⟨_, ?_, evalDTM_letE' hfst (evalDTM_ite_false' htb rfl
            (evalDTM_letE' hdiv2 (evalDTM_letE' hunpR (evalDTM_letE' hsim
              (evalDTM_ite_true' hfst1 rfl (evalDTM_ite_true' hsnd1 hvb hpair))))))⟩
          dsimp [sSim, sc]; clear * - hbound hsBud_le hszq; omega
      | false =>
          have hr3 : evalDTM (F6 - 3 - 3) env4 (.var 3) = some (.nat r, 1) := evalDTM_var' hF6_6c
          have hsucc := evalDTM_succ hr3 (by clear * - hF6_6; omega)
          have hc0 : evalDTM (F6 - 3 - 3 - (1 + (Nat.size r + 1))) env4 (.const (.nat 0)) =
              some (.nat 0, 1) :=
            evalDTM_const' (by clear * - hF6_6; omega : 4 ≤ F6 - 3 - 3 - (1 + (Nat.size r + 1)))
          have hpair := evalDTM_mkPair hsucc hc0 (by clear * - hF6_6; omega)
          have hres : (match runClocked (decodeProg (reqCode r)) x (reqCoeff r * t_n + reqCoeff r) with
              | some (true, _) => .pair (.nat r) (.nat 1)
              | _ => .pair (.nat (r + 1)) (.nat 0)) = Val.pair (.nat (r + 1)) (.nat 0) := by
            simp [runClocked, code, bud, c, hM, hvb]
          rw [hres]
          refine ⟨_, ?_, evalDTM_letE' hfst (evalDTM_ite_false' htb rfl
            (evalDTM_letE' hdiv2 (evalDTM_letE' hunpR (evalDTM_letE' hsim
              (evalDTM_ite_true' hfst1 rfl (evalDTM_ite_false' hsnd1 hvb hpair))))))⟩
          dsimp [sSim, sc]; clear * - hbound hsBud_le hszq; omega

/-- Soundness of a single `agendaBodyProg` step for arbitrary fuel `fuel`: if `agendaBodyProg`
halts on `(r, 0)`, it either returns `(r + 1, 0)` or returns `(r, 1)` with `r` uncancelled and
triggered on `x`. -/
private theorem agendaBody_sound {fuel r f t_n C B₂ : Nat} {x : Word} {v' : Val} {s : Nat}
    (heval : evalDTM fuel (.pair (.nat r) (.nat f) :: agendaEnv t_n x C B₂) agendaBodyProg =
      some (v', s)) :
    v' = .pair (.nat (r + 1)) (.nat 0) ∨
    (v' = .pair (.nat r) (.nat 1) ∧
     Nat.testBit C r = false ∧
     ∃ sr, runClocked (decodeProg (reqCode r)) x (reqCoeff r * t_n + reqCoeff r) =
       some (true, sr)) := by
  by_cases hcan : Nat.testBit C r = true
  · rcases evalDTM_agendaBody_cancelled (fuel := max fuel (20 + r + Nat.size r)) (f := f)
        (t_n := t_n) (C := C) (B₂ := B₂) (x := x) hcan (le_max_right _ _) with ⟨s', _, hev'⟩
    rcases evalDTM_unique heval hev' with ⟨rfl, _⟩
    exact Or.inl rfl
  · have hcanF : Nat.testBit C r = false := Bool.eq_false_iff.mpr hcan
    rcases evalDTM_agendaBody_active (fuel := max fuel (agendaIterCostBound r t_n)) (f := f)
        (t_n := t_n) (C := C) (B₂ := B₂) (x := x) hcanF (le_max_right _ _) with ⟨s', _, hev'⟩
    rcases evalDTM_unique heval hev' with ⟨rfl, _⟩
    cases hrun : runClocked (decodeProg (reqCode r)) x (reqCoeff r * t_n + reqCoeff r) with
    | none => exact Or.inl rfl
    | some p =>
        rcases p with ⟨b, sr⟩
        cases b with
        | false => exact Or.inl rfl
        | true => exact Or.inr ⟨rfl, hcanF, sr, rfl⟩

/-- Loop invariant for `evalBudgetLoop` on `agendaCondProg` / `agendaBodyProg`:
starting from `(r, 0)` with budget `rem`, the output is always `(r', f')` with `r ≤ r' ≤ r + rem`,
`f' ≤ 1`, and if `f' = 1` then `r'` is uncancelled and triggers on `x`. -/
theorem agendaLoop_invariant (rem : Nat) :
    ∀ (r t_n C B₂ : Nat) (x : Word),
      ∃ r' f',
        evalBudgetLoop rem (agendaEnv t_n x C B₂) (.pair (.nat r) (.nat 0))
          agendaCondProg agendaBodyProg = .pair (.nat r') (.nat f') ∧
        r ≤ r' ∧ r' ≤ r + rem ∧ f' ≤ 1 ∧
        (f' = 1 →
          Nat.testBit C r' = false ∧
          ∃ sr, runClocked (decodeProg (reqCode r')) x (reqCoeff r' * t_n + reqCoeff r') =
            some (true, sr)) := by
  induction rem using Nat.strong_induction_on with
  | h rem ih =>
      intro r t_n C B₂ x
      by_cases hrem4 : 4 ≤ rem
      · rw [evalBudgetLoop]
        have h1 : 1 ≤ rem := by omega
        have hc := evalDTM_agendaCond (rem := rem - 1) (r := r) (f := 0) (t_n := t_n)
          (C := C) (B₂ := B₂) (x := x) (by omega)
        have hvc : (Val.ofBool (!(Val.nat 0).toBool)).toBool = true := rfl
        simp only [h1, ↓reduceDIte, hc, hvc, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          show 3 + 1 ≤ rem by omega]
        cases hb : evalDTM (rem - (3 + 1)) (.pair (.nat r) (.nat 0) :: agendaEnv t_n x C B₂)
            agendaBodyProg with
        | none =>
            exact ⟨r, 0, rfl, le_refl _, by omega, by omega, fun h => by omega⟩
        | some p =>
            rcases p with ⟨v', sb⟩
            by_cases hsb : 3 + sb + 1 ≤ rem
            · simp only [hsb, ↓reduceDIte]
              rcases agendaBody_sound hb with rfl | ⟨rfl, hcan, htrig⟩
              · rcases ih (rem - (3 + sb + 1)) (by omega) (r + 1) t_n C B₂ x with
                    ⟨r', f', heq, hrle, hrhi, hf', hsound⟩
                exact ⟨r', f', heq, by omega, by omega, hf', hsound⟩
              · -- Next step sees `f = 1` and stops immediately!
                by_cases hrem' : 4 ≤ rem - (3 + sb + 1)
                · have hstop := evalBudgetLoop_stop (rem := rem - (3 + sb + 1))
                    (bodyE := agendaBodyProg) (by omega)
                    (evalDTM_agendaCond (rem := rem - (3 + sb + 1) - 1) (r := r) (f := 1)
                      (t_n := t_n) (C := C) (B₂ := B₂) (x := x) (by omega))
                    rfl
                  exact ⟨r, 1, hstop, le_refl _, by omega, le_refl _, fun _ => ⟨hcan, htrig⟩⟩
                · -- Even if `rem - (3 + sb + 1) < 4`, `evalBudgetLoop` returns `.pair (.nat r) (.nat 1)`!
                  have hret : evalBudgetLoop (rem - (3 + sb + 1)) (agendaEnv t_n x C B₂)
                      (.pair (.nat r) (.nat 1)) agendaCondProg agendaBodyProg =
                      .pair (.nat r) (.nat 1) := by
                    rw [evalBudgetLoop]
                    split
                    · cases hc2 : evalDTM (rem - (3 + sb + 1) - 1)
                          (.pair (.nat r) (.nat 1) :: agendaEnv t_n x C B₂) agendaCondProg with
                      | none => rfl
                      | some q =>
                          rcases q with ⟨vq, sq⟩
                          have hq' := evalDTM_agendaCond (rem := max (rem - (3 + sb + 1) - 1) 3)
                            (r := r) (f := 1) (t_n := t_n) (C := C) (B₂ := B₂) (x := x)
                            (le_max_right _ _)
                          rcases evalDTM_unique hc2 hq' with ⟨rfl, _⟩
                          have hvc1 : (Val.ofBool (!(Val.nat 1).toBool)).toBool = false := rfl
                          simp [hvc1]
                    · rfl
                  exact ⟨r, 1, hret, le_refl _, by omega, le_refl _, fun _ => ⟨hcan, htrig⟩⟩
            · simp only [hsb, ↓reduceDIte]
              exact ⟨r, 0, rfl, le_refl _, by omega, by omega, fun h => by omega⟩
      · -- `rem < 4`, so `agendaCondProg` (3 steps) + `1 ≤ rem` cannot even enter body!
        have hret : evalBudgetLoop rem (agendaEnv t_n x C B₂) (.pair (.nat r) (.nat 0))
            agendaCondProg agendaBodyProg = .pair (.nat r) (.nat 0) := by
          rw [evalBudgetLoop]
          split
          · cases hc2 : evalDTM (rem - 1) (.pair (.nat r) (.nat 0) :: agendaEnv t_n x C B₂)
                agendaCondProg with
            | none => rfl
            | some q =>
                rcases q with ⟨vq, sq⟩
                have hle := evalDTM_steps_le hc2
                have hq' := evalDTM_agendaCond (rem := 3) (r := r) (f := 0) (t_n := t_n)
                  (C := C) (B₂ := B₂) (x := x) (le_refl 3)
                rcases evalDTM_unique hc2 hq' with ⟨rfl, rfl⟩
                omega
          · rfl
        exact ⟨r, 0, hret, le_refl _, by omega, by omega, fun h => by omega⟩

/-- Cumulative worst-case Phase-2 step budget needed to test requirements `0, 1, ..., k - 1`. -/
def agendaPrefixBudget : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, t_n => agendaPrefixBudget k t_n + (agendaIterCostBound k t_n + 10)

/-- `agendaPrefixBudget k t_n` is bounded by `K * (t_n + 1) * (Nat.log 2 (t_n + 2) + 1)` for a
constant `K` depending only on `k`. -/
theorem agendaPrefixBudget_le_gap_mul (k : Nat) :
    ∃ K : Nat, ∀ t_n : Nat,
      agendaPrefixBudget k t_n ≤ K * (t_n + 1) * (Nat.log 2 (t_n + 2) + 1) := by
  induction k with
  | zero => exact ⟨0, fun _ => by simp [agendaPrefixBudget]⟩
  | succ k ih =>
      rcases ih with ⟨K₁, hK₁⟩
      rcases agendaIterCostBound_le_gap_mul k with ⟨K₂, hK₂⟩
      refine ⟨K₁ + K₂ + 10, fun t_n => ?_⟩
      have h1 := hK₁ t_n
      have h2 := hK₂ t_n
      have hpos : 1 ≤ (t_n + 1) * (Nat.log 2 (t_n + 2) + 1) :=
        Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
      have h10 : 10 ≤ 10 * (t_n + 1) * (Nat.log 2 (t_n + 2) + 1) := by
        rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_right 10 hpos
      have hdist : (K₁ + K₂ + 10) * (t_n + 1) * (Nat.log 2 (t_n + 2) + 1) =
          K₁ * (t_n + 1) * (Nat.log 2 (t_n + 2) + 1) +
          K₂ * (t_n + 1) * (Nat.log 2 (t_n + 2) + 1) +
          10 * (t_n + 1) * (Nat.log 2 (t_n + 2) + 1) := by simp only [Nat.add_mul]
      unfold agendaPrefixBudget
      omega

/-- Reachability lemma for Phase-2 agenda search: if every requirement `j < r*` is either
cancelled (`testBit C j = true`) or does not trigger on `x`, and `r*` is uncancelled and triggers
on `x`, and `B₂ ≥ agendaPrefixBudget (r* + 1) (t |x|) + 10`, then `ghsPhase2Val t x C B₂`
returns `.pair (.nat r*) (.nat 1)`. -/
theorem ghsPhase2Val_reaches {t : Nat → Nat} {x : Word} {C B₂ r_star : Nat}
    (hprev : ∀ j < r_star, Nat.testBit C j = true ∨
      ∀ sr, runClocked (decodeProg (reqCode j)) x (reqCoeff j * t x.length + reqCoeff j) ≠
        some (true, sr))
    (hcan : Nat.testBit C r_star = false)
    (htrig : ∃ sr, runClocked (decodeProg (reqCode r_star)) x
      (reqCoeff r_star * t x.length + reqCoeff r_star) = some (true, sr))
    (hbud : agendaPrefixBudget (r_star + 1) (t x.length) + 10 ≤ B₂) :
    ghsPhase2Val t x C B₂ = .pair (.nat r_star) (.nat 1) := by
  set t_n := t x.length
  -- First advance through `0, 1, ..., r_star - 1` by induction on `k ≤ r_star`.
  have hadv : ∀ k ≤ r_star, ∃ rem,
      agendaPrefixBudget (r_star + 1) t_n - agendaPrefixBudget k t_n + 10 ≤ rem ∧
      evalBudgetLoop B₂ (agendaEnv t_n x C B₂) (.pair (.nat 0) (.nat 0))
        agendaCondProg agendaBodyProg =
      evalBudgetLoop rem (agendaEnv t_n x C B₂) (.pair (.nat k) (.nat 0))
        agendaCondProg agendaBodyProg := by
    intro k hk
    induction k with
    | zero =>
        have h0 : agendaPrefixBudget 0 t_n = 0 := rfl
        exact ⟨B₂, by rw [h0]; omega, rfl⟩
    | succ k ih =>
        rcases ih (by omega) with ⟨rem, hrem, heq⟩
        have hmono : agendaPrefixBudget (k + 1) t_n ≤ agendaPrefixBudget (r_star + 1) t_n := by
          have hstep : ∀ a b, a ≤ b → agendaPrefixBudget a t_n ≤ agendaPrefixBudget b t_n := by
            intro a b hab
            induction hab with
            | refl => exact le_refl _
            | @step m _ ihab =>
                exact le_trans ihab (Nat.le_add_right _ _)
          exact hstep (k + 1) (r_star + 1) (by omega)
        have hsucc : agendaPrefixBudget (k + 1) t_n =
            agendaPrefixBudget k t_n + (agendaIterCostBound k t_n + 10) := rfl
        have hstep_cost : agendaIterCostBound k t_n + 10 ≤ rem := by omega
        have hc := evalDTM_agendaCond (rem := rem - 1) (r := k) (f := 0) (t_n := t_n)
          (C := C) (B₂ := B₂) (x := x) (by omega)
        have hbody_next : ∃ sb ≤ agendaIterCostBound k t_n,
            evalDTM (rem - (3 + 1)) (.pair (.nat k) (.nat 0) :: agendaEnv t_n x C B₂)
              agendaBodyProg = some (.pair (.nat (k + 1)) (.nat 0), sb) := by
          cases hck : Nat.testBit C k with
          | true =>
              have hle20 : 20 + k + Nat.size k ≤ agendaIterCostBound k t_n := by
                unfold agendaIterCostBound; dsimp only; omega
              rcases evalDTM_agendaBody_cancelled (fuel := rem - 4) (f := 0) (t_n := t_n)
                (C := C) (B₂ := B₂) (x := x) hck (by omega) with ⟨sb, hsb, hbe⟩
              exact ⟨sb, le_trans hsb hle20, hbe⟩
          | false =>
              rcases evalDTM_agendaBody_active (fuel := rem - 4) (f := 0) (t_n := t_n)
                (C := C) (B₂ := B₂) (x := x) hck (by omega) with ⟨sb, hsb, hbe⟩
              have hnot : ∀ sr, runClocked (decodeProg (reqCode k)) x
                  (reqCoeff k * t_n + reqCoeff k) ≠ some (true, sr) := by
                rcases hprev k (by omega) with htrue | hno
                · rw [hck] at htrue; exact Bool.noConfusion htrue
                · exact hno
              have hmatch : (match runClocked (decodeProg (reqCode k)) x
                  (reqCoeff k * t_n + reqCoeff k) with
                  | some (true, _) => Val.pair (.nat k) (.nat 1)
                  | _ => Val.pair (.nat (k + 1)) (.nat 0)) = .pair (.nat (k + 1)) (.nat 0) := by
                cases hr : runClocked (decodeProg (reqCode k)) x
                    (reqCoeff k * t_n + reqCoeff k) with
                | none => rfl
                | some p =>
                    rcases p with ⟨b, sr⟩
                    cases b with
                    | false => rfl
                    | true => exact False.elim (hnot sr hr)
              rw [hmatch] at hbe
              exact ⟨sb, hsb, hbe⟩
        rcases hbody_next with ⟨sb, hsb, hbe⟩
        have hstep := evalBudgetLoop_step hc rfl hbe (by omega)
        refine ⟨rem - (3 + sb + 1), ?_, heq.trans hstep⟩
        omega
  rcases hadv r_star (le_refl _) with ⟨rem, hrem, heq⟩
  unfold ghsPhase2Val
  rw [heq]
  have hsucc_r : agendaPrefixBudget (r_star + 1) t_n =
      agendaPrefixBudget r_star t_n + (agendaIterCostBound r_star t_n + 10) := rfl
  have hcost : agendaIterCostBound r_star t_n + 10 ≤ rem := by omega
  have hc := evalDTM_agendaCond (rem := rem - 1) (r := r_star) (f := 0) (t_n := t_n)
    (C := C) (B₂ := B₂) (x := x) (by omega)
  rcases evalDTM_agendaBody_active (fuel := rem - 4) (f := 0) (t_n := t_n)
    (C := C) (B₂ := B₂) (x := x) hcan (by omega) with ⟨sb, hsb, hbe⟩
  rcases htrig with ⟨sr, hsr⟩
  rw [hsr] at hbe
  dsimp only at hbe
  have hstep := evalBudgetLoop_step hc rfl hbe (by omega)
  rw [hstep]
  exact evalBudgetLoop_stop (bodyE := agendaBodyProg) (by omega)
    (evalDTM_agendaCond (rem := rem - (3 + sb + 1) - 1) (r := r_star) (f := 1)
      (t_n := t_n) (C := C) (B₂ := B₂) (x := x) (by omega))
    rfl

/-- Exact specification of `phase2Prog tc_t.prog` on `[pair (word x) (pair (nat C) (nat B₂))]`. -/
theorem evalDTM_phase2Prog {t : Nat → Nat} (tc_t : TimeConstructible t)
    (x : Word) (C B₂ fuel : Nat)
    (hf : tc_t.coeff * (t x.length + 1) + B₂ + 30 ≤ fuel) :
    ∃ s ≤ tc_t.coeff * (t x.length + 1) + B₂ + 30,
      evalDTM fuel [.pair (.word x) (.pair (.nat C) (.nat B₂))] (phase2Prog tc_t.prog) =
        some (ghsPhase2Val t x C B₂, s) := by
  set pkg := Val.pair (.word x) (.pair (.nat C) (.nat B₂))
  rcases tc_t.spec x with ⟨st, hst, het⟩
  have hfst : evalDTM fuel [pkg] (.uop .fst (.var 0)) = some (.word x, 2) :=
    evalDTM_uop (evalDTM_var (by omega)) (by dsimp [uopCost]; omega)
  have het' := evalDTM_mono het (show tc_t.coeff * (t x.length + 1) ≤ fuel - 3 by omega)
  have hwi : evalDTM fuel [pkg] (.withInput (.uop .fst (.var 0)) tc_t.prog) =
      some (.nat (t x.length), 2 + st + 1) :=
    evalDTM_withInput hfst het' (by omega)
  set F1 := fuel - (2 + st + 1 + 1)
  have hB2 : evalDTM F1 (agendaEnv (t x.length) x C B₂) (.uop .snd (.uop .snd (.var 1))) =
      some (.nat B₂, 3) := by
    have hv1 : evalDTM F1 (agendaEnv (t x.length) x C B₂) (.var 1) = some (pkg, 1) :=
      evalDTM_var (by dsimp [F1]; omega)
    have hs1 : evalDTM F1 (agendaEnv (t x.length) x C B₂) (.uop .snd (.var 1)) =
        some (.pair (.nat C) (.nat B₂), 2) :=
      evalDTM_uop hv1 (by dsimp [uopCost, F1]; omega)
    exact evalDTM_uop hs1 (by dsimp [uopCost, F1]; omega)
  have hinit : evalDTM (F1 - 3) (agendaEnv (t x.length) x C B₂) (.const (.pair (.nat 0) (.nat 0))) =
      some (.pair (.nat 0) (.nat 0), 1) := evalDTM_const (by dsimp [F1]; omega)
  have hbl := evalDTM_budgetLoop (condE := agendaCondProg) (bodyE := agendaBodyProg)
    hB2 hinit (by dsimp [Val.toNat, F1]; omega)
  dsimp [Val.toNat] at hbl
  have hfull := evalDTM_letE hwi hbl (by omega)
  exact ⟨2 + st + 1 + (3 + 1 + B₂ + 1) + 1, by omega, hfull⟩

/-! ## Section 2: Delayed Lookback History Reconstruction & `ghsDiagProg` -/

/-- Pure per-step work charge `stepWork t T k cw` for step `k` of the bottom-up lookback table. -/
def stepWork (t T : Nat → Nat) (k cw : Nat) : Nat :=
  let m := (wordOfIdx k).length
  T m + t m + (k + 1) * (Nat.size cw + Nat.size (T m) + Nat.size m + 1) + 1

/-- Encoded history list entry `(len_i, cw_{i+1}, C_{i+1})` prepended to `prev`. -/
def histCons (len cw C : Nat) (prev : Val) : Val :=
  .pair (.pair (.nat len) (.pair (.nat cw) (.nat C))) prev

/-- Pure lookup in a newest-first `hist` value: returns `C` of the first entry with
`len < m ∧ cw ≤ B₁`, or `0` if none exists. -/
def lookupHistPure (m B₁ : Nat) : Val → Nat
  | .pair (.pair (.nat len) (.pair (.nat cw) (.nat C))) prev =>
      if len < m ∧ cw ≤ B₁ then C else lookupHistPure m B₁ prev
  | _ => 0

/-- Pure bottom-up history state after processing steps `0, 1, ..., k - 1`:
returns `(C_k, cumWork_k, hist_k)`. -/
def ghsHistState (t T : Nat → Nat) : Nat → Nat × Nat × Val
  | 0 => (0, 0, .nat 0)
  | k + 1 =>
      let (C_k, cw_k, hist_k) := ghsHistState t T k
      let y := wordOfIdx k
      let m := y.length
      let w_k := stepWork t T k cw_k
      let cw_next := cw_k + w_k
      let C_y := lookupHistPure m (T m / 4) hist_k
      let res := ghsPhase2Val t y C_y (T m / 2)
      let C_next :=
        match res with
        | .pair (.nat r_win) (.nat 1) => C_k ||| (1 <<< r_win)
        | _ => C_k
      (C_next, cw_next, histCons m cw_next C_next hist_k)

/-- Cumulative lookback work after `k` history steps. -/
def ghsCumWork (t T : Nat → Nat) (k : Nat) : Nat := (ghsHistState t T k).2.1

/-- Cancelled requirement bitmask after `k` history steps. -/
def ghsCancelled (t T : Nat → Nat) (k : Nat) : Nat := (ghsHistState t T k).1

/-- Lookback horizon `H(n)`: the largest `k ≤ T n / 4` such that every `i < k` satisfies
`|wordOfIdx i| < n` and `ghsCumWork t T k ≤ T n / 4`. -/
def ghsHorizonAux (t T : Nat → Nat) (n B₁ : Nat) : Nat → Nat
  | 0 => 0
  | fuel + 1 =>
      let k := ghsHorizonAux t T n B₁ fuel
      if k = fuel ∧ (wordOfIdx k).length < n ∧
          ghsCumWork t T k + stepWork t T k (ghsCumWork t T k) ≤ B₁ then
        k + 1
      else k

/-- Lookback horizon `H(n)` computed from `T(n) / 4`. -/
def ghsHorizon (t T : Nat → Nat) (n : Nat) : Nat :=
  ghsHorizonAux t T n (T n / 4) (T n / 4)

/-- Winning requirement (if any) triggered by input `x` under `ghsLang t T`. -/
def ghsWinner (t T : Nat → Nat) (x : Word) : Option Nat :=
  let C := ghsCancelled t T (ghsHorizon t T x.length)
  match ghsPhase2Val t x C (T x.length / 2) with
  | .pair (.nat r_win) (.nat 1) => some r_win
  | _ => none

/-- Explicit Geske–Huynh–Seiferas (1991) diagonal language `L_{GHS}(t, T)`. -/
def ghsLang (t T : Nat → Nat) : Lang := fun x =>
  match ghsWinner t T x with
  | some r_win => reqOutBit r_win
  | none => false

/-- `ghsCumWork` increases strictly by at least `1` at every step. -/
theorem ghsCumWork_succ (t T : Nat → Nat) (k : Nat) :
    ghsCumWork t T (k + 1) = ghsCumWork t T k + stepWork t T k (ghsCumWork t T k) := by
  simp [ghsCumWork, ghsHistState]

/-- Lower bound: `k ≤ ghsCumWork t T k` for every `k`. -/
theorem le_ghsCumWork (t T : Nat → Nat) (k : Nat) : k ≤ ghsCumWork t T k := by
  induction k with
  | zero => simp [ghsCumWork, ghsHistState]
  | succ k ih =>
      rw [ghsCumWork_succ]
      unfold stepWork
      dsimp only
      omega

/-- Monotonicity of `ghsCumWork`. -/
theorem ghsCumWork_mono (t T : Nat → Nat) {i j : Nat} (h : i ≤ j) :
    ghsCumWork t T i ≤ ghsCumWork t T j := by
  induction h with
  | refl => exact le_refl _
  | step _ ih => rw [ghsCumWork_succ]; omega

/-- Predicate characterizing when `k` is within the lookback horizon for `(n, B₁)`. -/
def InHorizon (t T : Nat → Nat) (n B₁ k : Nat) : Prop :=
  (∀ i < k, (wordOfIdx i).length < n) ∧ ghsCumWork t T k ≤ B₁

/-- `InHorizon` is downward-closed in `k`. -/
theorem InHorizon.down {t T : Nat → Nat} {n B₁ j k : Nat} (h : InHorizon t T n B₁ k)
    (hjk : j ≤ k) : InHorizon t T n B₁ j :=
  ⟨fun i hi => h.1 i (lt_of_lt_of_le hi hjk), le_trans (ghsCumWork_mono t T hjk) h.2⟩

/-- Exact characterization of `ghsHorizonAux`: it equals `k` iff `k ≤ fuel`, `InHorizon k`,
and either `k = fuel` or `¬ InHorizon (k + 1)`. -/
theorem ghsHorizonAux_spec (t T : Nat → Nat) (n B₁ fuel : Nat) :
    let h := ghsHorizonAux t T n B₁ fuel
    h ≤ fuel ∧ InHorizon t T n B₁ h ∧
      (h < fuel → ¬ ((wordOfIdx h).length < n ∧
        ghsCumWork t T h + stepWork t T h (ghsCumWork t T h) ≤ B₁)) := by
  induction fuel with
  | zero =>
      simp [ghsHorizonAux, InHorizon, ghsCumWork, ghsHistState]
  | succ fuel ih =>
      rcases ih with ⟨hle, hin, hstop⟩
      dsimp only [ghsHorizonAux]
      set k := ghsHorizonAux t T n B₁ fuel
      by_cases hc : k = fuel ∧ (wordOfIdx k).length < n ∧
          ghsCumWork t T k + stepWork t T k (ghsCumWork t T k) ≤ B₁
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
        refine ⟨by omega, ⟨?_, ?_⟩, fun hlt => by omega⟩
        · intro i hi
          by_cases hik : i < k
          · exact hin.1 i hik
          · have heq : i = k := by omega
            subst heq; exact hc.2.1
        · rw [ghsCumWork_succ]; exact hc.2.2
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
        refine ⟨by omega, hin, fun hlt => ?_⟩
        by_cases hkf : k = fuel
        · intro hcond
          exact hc ⟨hkf, hcond⟩
        · exact hstop (by omega)

/-- Exact characterization of `ghsHorizon t T n`: it satisfies `InHorizon` and stops at the
exact first step failing `|wordOfIdx h| < n ∧ cumWork + stepWork ≤ T n / 4`. -/
theorem ghsHorizon_spec (t T : Nat → Nat) (n : Nat) :
    let h := ghsHorizon t T n
    InHorizon t T n (T n / 4) h ∧
      ¬ ((wordOfIdx h).length < n ∧
        ghsCumWork t T h + stepWork t T h (ghsCumWork t T h) ≤ T n / 4) := by
  have ⟨hle, hin, hstop⟩ := ghsHorizonAux_spec t T n (T n / 4) (T n / 4)
  refine ⟨hin, ?_⟩
  intro hcond
  have hlt : ghsHorizon t T n < T n / 4 := by
    have hcw : ghsHorizon t T n + 1 ≤ ghsCumWork t T (ghsHorizon t T n + 1) :=
      le_ghsCumWork t T _
    rw [ghsCumWork_succ] at hcw
    have h2 := hcond.2
    omega
  exact hstop hlt hcond

/-- Maximality of `ghsHorizon`: any `k` satisfying `InHorizon t T n (T n / 4) k` obeys
`k ≤ ghsHorizon t T n`. -/
theorem le_ghsHorizon_of_inHorizon {t T : Nat → Nat} {n k : Nat}
    (hk : InHorizon t T n (T n / 4) k) : k ≤ ghsHorizon t T n := by
  by_contra hgt
  have hlt : ghsHorizon t T n < k := Nat.lt_of_not_le hgt
  have ⟨_, hstop⟩ := ghsHorizon_spec t T n
  apply hstop
  refine ⟨hk.1 _ hlt, ?_⟩
  rw [← ghsCumWork_succ]
  exact le_trans (ghsCumWork_mono t T hlt) hk.2

/-- Unboundedness of `ghsHorizon` under `TimeHierarchyGap t T`: for every `k₀`, there exists
`N` such that `k₀ ≤ ghsHorizon t T n` for all `n ≥ N`. -/
theorem ghsHorizon_unbounded {t T : Nat → Nat} (hgap : TimeHierarchyGap t T) (k₀ : Nat) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n → k₀ ≤ ghsHorizon t T n := by
  rcases hgap.unbounded (4 * ghsCumWork t T k₀ + 4) with ⟨N₁, hN₁⟩
  refine ⟨max N₁ (k₀ + 1), fun n hn => ?_⟩
  apply le_ghsHorizon_of_inHorizon
  refine ⟨fun i hi => ?_, ?_⟩
  · have hlen := wordOfIdx_length_le i
    have : k₀ + 1 ≤ n := le_trans (le_max_right _ _) hn
    omega
  · have hT := hN₁ n (le_trans (le_max_left _ _) hn)
    omega

/-- Exact self-consistency of `lookupHistPure`: for any `k` and `m` with `m ≤ (wordOfIdx k).length`,
looking up `(m, T m / 4)` in the `k`-step history table returns `ghsCancelled t T (ghsHorizon t T m)`. -/
theorem lookupHistPure_eq_ghsCancelled (t T : Nat → Nat) (k m : Nat)
    (hm : m ≤ (wordOfIdx k).length) :
    lookupHistPure m (T m / 4) (ghsHistState t T k).2.2 =
      ghsCancelled t T (ghsHorizon t T m) := by
  have hHle : ghsHorizon t T m ≤ k := by
    by_contra hgt
    have hlt : k < ghsHorizon t T m := Nat.lt_of_not_le hgt
    have hlen := (ghsHorizon_spec t T m).1.1 k hlt
    omega
  suffices hgen : ∀ j, ghsHorizon t T m ≤ j →
      lookupHistPure m (T m / 4) (ghsHistState t T j).2.2 =
        ghsCancelled t T (ghsHorizon t T m) from hgen k hHle
  intro j hj
  induction j with
  | zero =>
      have h0 : ghsHorizon t T m = 0 := by omega
      rw [h0]; simp [ghsHistState, ghsCancelled, lookupHistPure]
  | succ j ih =>
      simp only [ghsHistState, histCons, lookupHistPure]
      split_ifs with hcond
      · -- Then `j + 1` is `InHorizon`, so `j + 1 ≤ ghsHorizon t T m`, hence `j + 1 = ghsHorizon t T m`!
        have hcond' : (wordOfIdx j).length < m ∧
            ghsCumWork t T j + stepWork t T j (ghsCumWork t T j) ≤ T m / 4 := hcond
        have hin : InHorizon t T m (T m / 4) (j + 1) := by
          refine ⟨fun i hi => ?_, ?_⟩
          · exact lt_of_le_of_lt (wordOfIdx_length_mono (by omega)) hcond'.1
          · rw [ghsCumWork_succ]; exact hcond'.2
        have hleH := le_ghsHorizon_of_inHorizon hin
        have heq : ghsHorizon t T m = j + 1 := by omega
        rw [heq]
        rfl
      · -- Then `ghsHorizon t T m ≠ j + 1`, so `ghsHorizon t T m ≤ j`!
        have hne : ghsHorizon t T m ≠ j + 1 := by
          intro heq
          have hin := (ghsHorizon_spec t T m).1
          rw [heq] at hin
          apply hcond
          refine ⟨hin.1 j (by omega), ?_⟩
          have h2 := hin.2
          rw [ghsCumWork_succ] at h2
          exact h2
        exact ih (by omega)

/-- Exact faithfulness of `ghsCancelled`: bit `r` is set in `ghsCancelled t T k` iff some
earlier word `wordOfIdx j` (`j < k`) actually triggered `ghsWinner t T (wordOfIdx j) = some r`. -/
theorem ghsCancelled_testBit_iff (t T : Nat → Nat) (k r : Nat) :
    Nat.testBit (ghsCancelled t T k) r = true ↔
      ∃ j < k, ghsWinner t T (wordOfIdx j) = some r := by
  induction k with
  | zero =>
      simp [ghsCancelled, ghsHistState]
  | succ k ih =>
      have hlookup := lookupHistPure_eq_ghsCancelled t T k (wordOfIdx k).length (le_refl _)
      unfold ghsCancelled ghsHistState
      dsimp only
      rw [hlookup]
      have hwin_eq : ghsWinner t T (wordOfIdx k) =
          match ghsPhase2Val t (wordOfIdx k)
              (ghsCancelled t T (ghsHorizon t T (wordOfIdx k).length))
              (T (wordOfIdx k).length / 2) with
          | .pair (.nat r_win) (.nat 1) => some r_win
          | _ => none := rfl
      have hnone_branch : ∀ {v : Val},
          ghsPhase2Val t (wordOfIdx k)
              (ghsCancelled t T (ghsHorizon t T (wordOfIdx k).length))
              (T (wordOfIdx k).length / 2) = v →
          (match v with | .pair (.nat r_win) (.nat 1) => some r_win | _ => none) = none →
          (Nat.testBit (ghsCancelled t T k) r = true ↔
            ∃ j < k + 1, ghsWinner t T (wordOfIdx j) = some r) := by
        intro v hv hno
        rw [hv, hno] at hwin_eq
        rw [ih]
        constructor
        · rintro ⟨j, hj, hw⟩; exact ⟨j, by omega, hw⟩
        · rintro ⟨j, hj, hw⟩
          by_cases hjk : j < k
          · exact ⟨j, hjk, hw⟩
          · have heq : j = k := by omega
            subst heq; rw [hwin_eq] at hw; exact nomatch hw
      cases hres : ghsPhase2Val t (wordOfIdx k)
          (ghsCancelled t T (ghsHorizon t T (wordOfIdx k).length))
          (T (wordOfIdx k).length / 2) with
      | pair a b =>
          cases a with
          | nat r_win =>
              cases b with
              | nat f =>
                  cases f with
                  | succ f' =>
                      cases f' with
                      | zero =>
                          rw [hres] at hwin_eq
                          change Nat.testBit ((ghsCancelled t T k) ||| (1 <<< r_win)) r = true ↔ _
                          rw [Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_shiftLeft]
                          constructor
                          · intro hor
                            rcases hor with hprev | hbit
                            · rcases hprev with ⟨j, hj, hw⟩; exact ⟨j, by omega, hw⟩
                            · by_cases hge : r ≥ r_win
                              · simp only [hge, decide_true] at hbit
                                have hrw : r = r_win := by
                                  by_contra hne
                                  have h0 : Nat.testBit 1 (r - r_win) = false := by
                                    cases hd : r - r_win with
                                    | zero => omega
                                    | succ d => simp [Nat.testBit_succ]
                                  rw [h0] at hbit; exact Bool.noConfusion hbit
                                subst hrw; exact ⟨k, Nat.lt_succ_self k, hwin_eq⟩
                              · simp [hge] at hbit
                          · rintro ⟨j, hj, hw⟩
                            by_cases hjk : j < k
                            · exact Or.inl ⟨j, hjk, hw⟩
                            · have heq : j = k := by omega
                              subst heq; rw [hwin_eq] at hw
                              rcases Option.some.inj hw with rfl; right; simp
                      | succ _ => exact hnone_branch hres rfl
                  | zero => exact hnone_branch hres rfl
              | word _ => exact hnone_branch hres rfl
              | pair _ _ => exact hnone_branch hres rfl
          | word _ => exact hnone_branch hres rfl
          | pair _ _ => exact hnone_branch hres rfl
      | nat _ => exact hnone_branch hres rfl
      | word _ => exact hnone_branch hres rfl

/-- **Priority Cancellation Theorem (`ghsWinner_refutes_infinite_trigger`):**
Under `TimeHierarchyGap t T`, if a requirement `r*` triggers on infinitely many inputs `x`, then
there exists an input `x₀` such that `ghsWinner t T x₀ = some r*` (and hence `ghsLang t T x₀ =
reqOutBit r*` and `r*` triggers on `x₀`). -/
theorem ghsWinner_refutes_infinite_trigger {t T : Nat → Nat} (hgap : TimeHierarchyGap t T)
    (r_star : Nat)
    (hinf : ∀ N : Nat, ∃ x : Word, N ≤ x.length ∧
      ∃ sr, runClocked (decodeProg (reqCode r_star)) x
        (reqCoeff r_star * t x.length + reqCoeff r_star) = some (true, sr)) :
    ∃ x₀ : Word, ghsWinner t T x₀ = some r_star ∧
      (∃ sr, runClocked (decodeProg (reqCode r_star)) x₀
        (reqCoeff r_star * t x₀.length + reqCoeff r_star) = some (true, sr)) := by
  -- Either `r*` already wins on some word, or we push past all higher-priority winners `j < r*`!
  by_cases halready : ∃ x₀ : Word, ghsWinner t T x₀ = some r_star
  · rcases halready with ⟨x₀, hx₀⟩
    refine ⟨x₀, hx₀, ?_⟩
    unfold ghsWinner at hx₀
    dsimp only at hx₀
    rcases agendaLoop_invariant (T x₀.length / 2) 0 (t x₀.length)
        (ghsCancelled t T (ghsHorizon t T x₀.length)) (T x₀.length / 2) x₀ with
      ⟨r', f', hloop, _, _, hf', hsound⟩
    unfold ghsPhase2Val at hx₀
    rw [hloop] at hx₀
    cases f' with
    | zero => simp at hx₀
    | succ f'' =>
        cases f'' with
        | zero =>
            simp only [Option.some.injEq] at hx₀
            subst hx₀
            exact (hsound rfl).2
        | succ _ => omega
  · -- For every `j < r_star`, if `j` ever wins on some `y_j`, pick a threshold `N_j` past `y_j`.
    have hexN : ∀ k : Nat, ∃ N : Nat, ∀ j < k,
        (∃ y, ghsWinner t T y = some j) →
          ∀ n ≥ N, Nat.testBit (ghsCancelled t T (ghsHorizon t T n)) j = true := by
      intro k
      induction k with
      | zero => exact ⟨0, fun j hj => by omega⟩
      | succ k ih =>
          rcases ih with ⟨N₁, hN₁⟩
          by_cases hwk : ∃ y, ghsWinner t T y = some k
          · rcases hwk with ⟨yk, hyk⟩
            rcases ghsHorizon_unbounded hgap (idxOfWord yk + 1) with ⟨N₂, hN₂⟩
            refine ⟨max N₁ N₂, fun j hj hwy n hn => ?_⟩
            by_cases hjk : j < k
            · exact hN₁ j hjk hwy n (le_trans (le_max_left _ _) hn)
            · have heq : j = k := by omega
              subst heq
              rw [ghsCancelled_testBit_iff]
              exact ⟨idxOfWord yk, by have := hN₂ n (le_trans (le_max_right _ _) hn); omega,
                by simpa using hyk⟩
          · refine ⟨N₁, fun j hj hwy n hn => ?_⟩
            by_cases hjk : j < k
            · exact hN₁ j hjk hwy n hn
            · have heq : j = k := by omega
              subst heq; exact False.elim (hwk hwy)
    rcases hexN r_star with ⟨N₁, hN₁⟩
    rcases agendaPrefixBudget_le_gap_mul (r_star + 1) with ⟨K, hK⟩
    rcases hgap (2 * K + 22) with ⟨N₂, hN₂⟩
    rcases hinf (max N₁ N₂) with ⟨x, hx, htrig⟩
    have hcan : Nat.testBit (ghsCancelled t T (ghsHorizon t T x.length)) r_star = false := by
      cases hc : Nat.testBit (ghsCancelled t T (ghsHorizon t T x.length)) r_star with
      | false => rfl
      | true =>
          rw [ghsCancelled_testBit_iff] at hc
          rcases hc with ⟨j, _, hjw⟩
          exact False.elim (halready ⟨wordOfIdx j, hjw⟩)
    have hbud : agendaPrefixBudget (r_star + 1) (t x.length) + 10 ≤ T x.length / 2 := by
      have h1 := hK (t x.length)
      have h2 := hN₂ x.length (le_trans (le_max_right _ _) hx)
      have hpos : 1 ≤ (t x.length + 1) * (Nat.log 2 (t x.length + 2) + 1) :=
        Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
      have hdist : (2 * K + 22) * (t x.length + 1) * (Nat.log 2 (t x.length + 2) + 1) =
          2 * (K * (t x.length + 1) * (Nat.log 2 (t x.length + 2) + 1)) +
          22 * ((t x.length + 1) * (Nat.log 2 (t x.length + 2) + 1)) := by
        simp only [Nat.add_mul, Nat.mul_assoc]
      omega
    -- Check if any uncancelled `j < r_star` triggers on `x`; if so, the smallest such `j` wins on `x`
    -- — contradicting `hN₁`!
    have hprev : ∀ j < r_star,
        Nat.testBit (ghsCancelled t T (ghsHorizon t T x.length)) j = true ∨
        ∀ sr, runClocked (decodeProg (reqCode j)) x (reqCoeff j * t x.length + reqCoeff j) ≠
          some (true, sr) := by
      intro j hj
      by_cases hcj : Nat.testBit (ghsCancelled t T (ghsHorizon t T x.length)) j = true
      · exact Or.inl hcj
      · right
        intro sr hsr
        -- Take the smallest `j₀ < r_star` that is uncancelled and triggers on `x`!
        have hex : ∃ j₀ < r_star,
            Nat.testBit (ghsCancelled t T (ghsHorizon t T x.length)) j₀ = false ∧
            ∃ sr₀, runClocked (decodeProg (reqCode j₀)) x
              (reqCoeff j₀ * t x.length + reqCoeff j₀) = some (true, sr₀) :=
          ⟨j, hj, Bool.eq_false_iff.mpr hcj, sr, hsr⟩
        classical
        let j₀ := Nat.find hex
        have hj₀ := Nat.find_spec hex
        have hmin : ∀ i < j₀,
            Nat.testBit (ghsCancelled t T (ghsHorizon t T x.length)) i = true ∨
            ∀ sr', runClocked (decodeProg (reqCode i)) x
              (reqCoeff i * t x.length + reqCoeff i) ≠ some (true, sr') := by
          intro i hi
          by_cases hci : Nat.testBit (ghsCancelled t T (ghsHorizon t T x.length)) i = true
          · exact Or.inl hci
          · right; intro sr' hsr'
            exact Nat.find_min hex hi ⟨lt_trans hi hj₀.1, Bool.eq_false_iff.mpr hci, sr', hsr'⟩
        have hbud0 : agendaPrefixBudget (j₀ + 1) (t x.length) + 10 ≤ T x.length / 2 := by
          have hstep : ∀ a b, a ≤ b → agendaPrefixBudget a (t x.length) ≤
              agendaPrefixBudget b (t x.length) := by
            intro a b hab
            induction hab with
            | refl => exact le_refl _
            | step _ ihab => exact le_trans ihab (Nat.le_add_right _ _)
          exact le_trans (Nat.add_le_add_right (hstep _ _ (by omega)) 10) hbud
        have hreach0 := ghsPhase2Val_reaches hmin hj₀.2.1 hj₀.2.2 hbud0
        have hwin0 : ghsWinner t T x = some j₀ := by
          unfold ghsWinner; dsimp only; rw [hreach0]; rfl
        have hcan0 := hN₁ j₀ hj₀.1 ⟨x, hwin0⟩ x.length (le_trans (le_max_left _ _) hx)
        rw [hj₀.2.1] at hcan0
        exact Bool.noConfusion hcan0
    have hreach := ghsPhase2Val_reaches hprev hcan htrig hbud
    have hwin : ghsWinner t T x = some r_star := by
      unfold ghsWinner; dsimp only; rw [hreach]; rfl
    exact False.elim (halready ⟨x, hwin⟩)

/-! ## Section 2b: Concrete `DTMProg` Realization (`ghsDiagProg`) & `InDTIME T` Proof -/

/-- Subroutine `stepWorkProg P_t P_T` expecting `[pair (nat k) (nat cw)]` and returning
`nat (stepWork t T k cw)`. -/
def stepWorkProg (P_t P_T : DTMProg) : DTMProg :=
  .letE (.uop .wordOfIdx (.uop .fst (.var 0))) -- var 0 = y, var 1 = (k, cw)
    (.letE (.uop .wordLen (.var 0)) -- var 0 = m, var 1 = y, var 2 = (k, cw)
      (.letE (.withInput (.var 1) P_T) -- var 0 = T_m, var 1 = m, var 2 = y, var 3 = (k, cw)
        (.letE (.withInput (.var 2) P_t) -- var 0 = t_m, var 1 = T_m, var 2 = m, var 3 = y, var 4 = (k, cw)
          (.bop .add
            (.bop .add
              (.bop .add (.var 1) (.var 0))
              (.bop .mul
                (.uop .succ (.uop .fst (.var 4)))
                (.bop .add
                  (.bop .add
                    (.bop .add (.uop .natSize (.uop .snd (.var 4))) (.uop .natSize (.var 1)))
                    (.uop .natSize (.var 2)))
                  (.const (.nat 1)))))
            (.const (.nat 1))))))

private theorem evalDTM_stepWork_body {F4 Tm tm m k cw : Nat} {y : Word}
    (hm : m ≤ k) (hF4 : 50 * (Tm.size + tm.size + cw.size + k.size + 2) ^ 2 + 40 ≤ F4) :
    let S := Tm.size + tm.size + cw.size + k.size + 2
    let env4 := [Val.nat tm, .nat Tm, .nat m, .word y, .pair (.nat k) (.nat cw)]
    ∃ sFin ≤ 30 * S ^ 2 + 35,
      evalDTM F4 env4 (.bop .add (.bop .add (.bop .add (.var 1) (.var 0))
          (.bop .mul (.uop .succ (.uop .fst (.var 4)))
            (.bop .add (.bop .add (.bop .add (.uop .natSize (.uop .snd (.var 4)))
              (.uop .natSize (.var 1))) (.uop .natSize (.var 2))) (.const (.nat 1)))))
        (.const (.nat 1))) =
        some (.nat (Tm + tm + (k + 1) * (cw.size + Tm.size + m.size + 1) + 1), sFin) := by
  set S := Tm.size + tm.size + cw.size + k.size + 2
  set env4 := [Val.nat tm, .nat Tm, .nat m, .word y, .pair (.nat k) (.nat cw)]
  have hF4' : 50 * S ^ 2 + 40 ≤ F4 := hF4
  have hS1 : 2 ≤ S := by dsimp [S]; omega
  have hS_sq : S ≤ S ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_self S
  have hmS : m.size ≤ S := le_trans (Nat.size_le_size hm) (by dsimp [S]; omega)
  have hsz1 : Nat.size 1 = 1 := by decide
  set sA1 := 1 + 1 + (Tm.size + tm.size + 1)
  have hsA1 : sA1 ≤ 2 * S + 3 := by dsimp [sA1, S]; omega
  have hv1 : evalDTM F4 env4 (.var 1) = some (.nat Tm, 1) :=
    evalDTM_var (by clear * - hF4'; omega)
  have hv0 : evalDTM (F4 - 1) env4 (.var 0) = some (.nat tm, 1) :=
    evalDTM_var (by clear * - hF4'; omega)
  have hAdd1 : evalDTM F4 env4 (.bop .add (.var 1) (.var 0)) = some (.nat (Tm + tm), sA1) :=
    evalDTM_add hv1 hv0 (by clear * - hF4' hS_sq; dsimp [S]; omega)
  have hF4_A1 : 30 * S ^ 2 + 25 ≤ F4 - sA1 := by clear * - hF4' hsA1 hS_sq; omega
  have hF4_A1c : 4 ≤ F4 - sA1 := by clear * - hF4_A1; omega
  set sk1 := 2 + (k.size + 1)
  have hsk1 : sk1 ≤ S + 3 := by dsimp [sk1, S]; omega
  have hv4_1 : evalDTM (F4 - sA1) env4 (.var 4) = some (.pair (.nat k) (.nat cw), 1) :=
    evalDTM_var' hF4_A1c
  have hk1 := evalDTM_succ (evalDTM_fst' hv4_1 hF4_A1c)
    (by clear * - hF4_A1 hS_sq; dsimp [S] at *; omega)
  set F5 := F4 - sA1 - sk1
  have hF5 : 28 * S ^ 2 + 20 ≤ F5 := by clear * - hF4_A1 hsk1 hS_sq; dsimp [F5]; omega
  have hF5c : 4 ≤ F5 := by clear * - hF5; omega
  set s1 := 2 + (cw.size + 1)
  have hs1 : s1 ≤ S + 3 := by dsimp [s1, S]; omega
  have hv4_2 : evalDTM F5 env4 (.var 4) = some (.pair (.nat k) (.nat cw), 1) := evalDTM_var' hF5c
  have hSzcw := evalDTM_natSize (evalDTM_snd' hv4_2 hF5c)
    (by clear * - hF5 hS_sq; dsimp [S] at *; omega)
  set s2 := 1 + (Tm.size + 1)
  have hs2 : s2 ≤ S + 2 := by dsimp [s2, S]; omega
  have hv1_2 : evalDTM (F5 - s1) env4 (.var 1) = some (.nat Tm, 1) :=
    evalDTM_var (by clear * - hF5 hs1 hS_sq; omega)
  have hSzTm := evalDTM_natSize hv1_2 (by clear * - hF5 hs1 hS_sq; dsimp [S] at *; omega)
  have hsz_cw := nat_size_le_succ cw.size; have hsz_Tm := nat_size_le_succ Tm.size
  set s12 := s1 + s2 + (cw.size.size + Tm.size.size + 1)
  have hs12 : s12 ≤ 4 * S + 10 := by clear * - hs1 hs2 hsz_cw hsz_Tm; dsimp [s12, S] at *; omega
  have hSz12 := evalDTM_add hSzcw hSzTm (by clear * - hF5 hs1 hs2 hsz_cw hsz_Tm hS_sq; dsimp [S] at *; omega)
  set s3 := 1 + (m.size + 1)
  have hs3 : s3 ≤ S + 2 := by clear * - hmS; dsimp [s3]; omega
  have hv2_2 : evalDTM (F5 - s12) env4 (.var 2) = some (.nat m, 1) :=
    evalDTM_var (by clear * - hF5 hs12 hS_sq; omega)
  have hSzm := evalDTM_natSize hv2_2 (by clear * - hF5 hs12 hmS hS_sq; omega)
  have h12 := nat_size_le_succ (cw.size + Tm.size); have hsz_m := nat_size_le_succ m.size
  set s123 := s12 + s3 + ((cw.size + Tm.size).size + m.size.size + 1)
  have hs123 : s123 ≤ 8 * S + 16 := by clear * - hs12 hs3 h12 hsz_m; dsimp [s123, S] at *; omega
  have hSz123 := evalDTM_add hSz12 hSzm (by clear * - hF5 hs12 hs3 h12 hsz_m hS_sq; dsimp [S] at *; omega)
  have hszm := Nat.size_le_size hm
  set szSum := cw.size + Tm.size + m.size + 1
  have hszSum : szSum + 1 ≤ S := by clear * - hszm; dsimp [szSum, S]; omega
  have h123 := nat_size_le_succ (cw.size + Tm.size + m.size)
  set sSum := s123 + 1 + ((cw.size + Tm.size + m.size).size + Nat.size 1 + 1)
  have hsSum : sSum ≤ 12 * S + 22 := by clear * - hs123 h123 hsz1 hszm; dsimp [sSum, S] at *; omega
  have hc1_1 : evalDTM (F5 - s123) env4 (.const (.nat 1)) = some (.nat 1, 1) :=
    evalDTM_const (by clear * - hF5 hs123 hS_sq hS1; omega)
  have hSzAll := evalDTM_add hSz123 hc1_1 (by clear * - hF5 hs123 h123 hsz1 hS_sq; dsimp [S] at *; omega)
  have hsz_k1 : (k + 1).size ≤ S := by have := nat_size_add_le k 1; clear * - this hsz1; dsimp [S]; omega
  have hsz_szSum : szSum.size ≤ S := by have := nat_size_le_succ szSum; clear * - this hszSum; omega
  have hmp_le : ((k + 1).size + 1) * (szSum.size + 1) ≤ 4 * S ^ 2 := by
    have h1 := Nat.mul_le_mul (by clear * - hsz_k1; omega : (k + 1).size + 1 ≤ S + 1)
      (by clear * - hsz_szSum; omega : szSum.size + 1 ≤ S + 1)
    have h2 : (S + 1) * (S + 1) = S ^ 2 + 2 * S + 1 := by
      rw [Nat.pow_two]; simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
    have := Nat.mul_le_mul_left 2 hS_sq; clear * - h1 h2 this hS1; omega
  set sMul := sk1 + sSum + ((k + 1).size + 1) * (szSum.size + 1)
  have hsMul : sMul ≤ 18 * S ^ 2 + 25 := by clear * - hsk1 hsSum hmp_le hS_sq; dsimp [sMul]; omega
  have hMul := evalDTM_bop (op := .mul) hk1 hSzAll
    (by clear * - hF4_A1 hsk1 hsSum hmp_le hS_sq; dsimp [szSum] at hmp_le; dsimp [bopCost, Val.toNat]; omega)
  have hsz_Ttm : (Tm + tm).size ≤ S := by have := nat_size_add_le Tm tm; clear * - this; dsimp [S]; omega
  have hsz_prod : ((k + 1) * szSum).size ≤ 2 * S + 1 := by
    have := nat_size_mul_le (k + 1) szSum; clear * - this hsz_k1 hsz_szSum; omega
  set sA2 := sA1 + sMul + ((Tm + tm).size + ((k + 1) * szSum).size + 1)
  have hsA2 : sA2 ≤ 24 * S ^ 2 + 30 := by clear * - hsA1 hsMul hsz_Ttm hsz_prod hS_sq; dsimp [sA2]; omega
  have hAdd2 : evalDTM F4 env4 (.bop .add (.bop .add (.var 1) (.var 0))
      (.bop .mul (.uop .succ (.uop .fst (.var 4)))
        (.bop .add (.bop .add (.bop .add (.uop .natSize (.uop .snd (.var 4)))
          (.uop .natSize (.var 1))) (.uop .natSize (.var 2))) (.const (.nat 1))))) =
      some (.nat (Tm + tm + (k + 1) * szSum), sA2) :=
    evalDTM_add hAdd1 hMul (by clear * - hF4' hsA1 hsMul hsz_Ttm hsz_prod hS_sq; omega)
  have hsz_body : (Tm + tm + (k + 1) * szSum).size ≤ 2 * S + 2 := by
    have := nat_size_add_le (Tm + tm) ((k + 1) * szSum); clear * - this hsz_Ttm hsz_prod; omega
  have hc1_2 : evalDTM (F4 - sA2) env4 (.const (.nat 1)) = some (.nat 1, 1) :=
    evalDTM_const (by clear * - hF4' hsA2 hS_sq hS1; omega)
  have hAdd3 := evalDTM_add hAdd2 hc1_2 (by clear * - hF4' hsA2 hsz_body hsz1 hS_sq; omega)
  exact ⟨_, by clear * - hsA2 hsz_body hsz1 hS_sq; omega, hAdd3⟩

/-- Exact evaluation and step bound for `stepWorkProg`. -/
theorem evalDTM_stepWorkProg {t T : Nat → Nat} (tc_t : TimeConstructible t)
    (tc_T : TimeConstructible T) (k cw fuel : Nat)
    (hf : tc_T.coeff * (T (wordOfIdx k).length + 1) +
          tc_t.coeff * (t (wordOfIdx k).length + 1) +
          60 * (Nat.size (T (wordOfIdx k).length) + Nat.size (t (wordOfIdx k).length) +
                Nat.size cw + Nat.size k + 2) ^ 2 +
          4 * (wordOfIdx k).length + 60 ≤ fuel) :
    ∃ s ≤ tc_T.coeff * (T (wordOfIdx k).length + 1) +
          tc_t.coeff * (t (wordOfIdx k).length + 1) +
          60 * (Nat.size (T (wordOfIdx k).length) + Nat.size (t (wordOfIdx k).length) +
                Nat.size cw + Nat.size k + 2) ^ 2 +
          4 * (wordOfIdx k).length + 60,
      evalDTM fuel [.pair (.nat k) (.nat cw)] (stepWorkProg tc_t.prog tc_T.prog) =
        some (.nat (stepWork t T k cw), s) := by
  set y := wordOfIdx k; set m := y.length; set Tm := T m; set tm := t m
  set S := Nat.size Tm + Nat.size tm + Nat.size cw + Nat.size k + 2
  have hS1 : 2 ≤ S := by dsimp [S]; omega
  have hS_le_sq : S ≤ S ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_self S
  have hkS : Nat.size k ≤ S := by dsimp [S]; omega
  have hf' : tc_T.coeff * (Tm + 1) + tc_t.coeff * (tm + 1) + 60 * S ^ 2 + 4 * m + 60 ≤ fuel := hf
  set env0 := [Val.pair (.nat k) (.nat cw)]; set env1 := Val.word y :: env0
  set env2 := Val.nat m :: env1; set env3 := Val.nat Tm :: env2
  have hfc : 60 ≤ fuel := by clear * - hf'; omega
  have hv0 : evalDTM fuel env0 (.var 0) = some (.pair (.nat k) (.nat cw), 1) := evalDTM_var' hfc
  have hy : evalDTM fuel env0 (.uop .wordOfIdx (.uop .fst (.var 0))) =
      some (.word y, 2 + (Nat.size k + 1)) :=
    evalDTM_uop (evalDTM_fst' hv0 hfc) (by clear * - hf' hkS hS_le_sq; dsimp [uopCost, Val.toNat]; omega)
  set F1 := fuel - (2 + (Nat.size k + 1) + 1)
  have hF1 : tc_T.coeff * (Tm + 1) + tc_t.coeff * (tm + 1) + 58 * S ^ 2 + 4 * m + 54 ≤ F1 := by
    clear * - hf' hkS hS_le_sq; dsimp [F1]; omega
  have hv0_1 : evalDTM F1 env1 (.var 0) = some (.word y, 1) := evalDTM_var (by clear * - hF1; omega)
  have hm : evalDTM F1 env1 (.uop .wordLen (.var 0)) = some (.nat m, 1 + (m + 1)) :=
    evalDTM_uop hv0_1 (by clear * - hF1; dsimp [uopCost, Val.toWord]; omega)
  set F2 := F1 - (1 + (m + 1) + 1)
  have hF2 : tc_T.coeff * (Tm + 1) + tc_t.coeff * (tm + 1) + 58 * S ^ 2 + 3 * m + 50 ≤ F2 := by
    clear * - hF1; dsimp [F2]; omega
  rcases tc_T.spec y with ⟨sT, hsT, heT⟩
  have hsT' : sT ≤ tc_T.coeff * (Tm + 1) := hsT
  have heT' : evalDTM (tc_T.coeff * (Tm + 1)) [Val.word y] tc_T.prog = some (.nat Tm, sT) := heT
  have hv1_2 : evalDTM F2 env2 (.var 1) = some (.word y, 1) := evalDTM_var (by clear * - hF2; omega)
  have hTm := evalDTM_withInput' hv1_2 (evalDTM_mono heT' (by clear * - hF2; omega))
  set F3 := F2 - (1 + sT + 1 + 1)
  have hF3 : tc_t.coeff * (tm + 1) + 58 * S ^ 2 + 3 * m + 46 ≤ F3 := by
    clear * - hF2 hsT'; dsimp [F3]; omega
  rcases tc_t.spec y with ⟨st, hst, het⟩
  have hst' : st ≤ tc_t.coeff * (tm + 1) := hst
  have het' : evalDTM (tc_t.coeff * (tm + 1)) [Val.word y] tc_t.prog = some (.nat tm, st) := het
  have hv2_3 : evalDTM F3 env3 (.var 2) = some (.word y, 1) := evalDTM_var (by clear * - hF3; omega)
  have htm := evalDTM_withInput' hv2_3 (evalDTM_mono het' (by clear * - hF3; omega))
  set F4 := F3 - (1 + st + 1 + 1)
  have hF4 : 50 * S ^ 2 + 40 ≤ F4 := by clear * - hF3 hst'; dsimp [F4]; omega
  rcases evalDTM_stepWork_body (wordOfIdx_length_le k) hF4 with ⟨sFin, hsFin_le, hAdd3⟩
  have hsFin' : sFin ≤ 30 * S ^ 2 + 35 := hsFin_le
  have hsw_eq : Tm + tm + (k + 1) * (cw.size + Tm.size + m.size + 1) + 1 = stepWork t T k cw := rfl
  rw [hsw_eq] at hAdd3
  have htot : 2 + (Nat.size k + 1) + (1 + (m + 1) + (1 + sT + 1 + (1 + st + 1 + sFin + 1) + 1) + 1) + 1 ≤
      tc_T.coeff * (Tm + 1) + tc_t.coeff * (tm + 1) + 60 * S ^ 2 + 4 * m + 60 := by
    clear * - hsT' hst' hsFin' hkS hS_le_sq; omega
  have h1 := evalDTM_letE' hy (evalDTM_letE' hm (evalDTM_letE' hTm (evalDTM_letE' htm hAdd3)))
  dsimp only [stepWorkProg]
  exact ⟨_, htot, h1⟩

/-- Loop condition for `lookupHistProg`: continue while `isPair cur` and the head entry does not
satisfy `len < m ∧ cw ≤ B₁`. Env: `[cur, pair (nat m) (pair (nat B₁) hist)]`. -/
def lookupHistCondProg : DTMProg :=
  .ite (.uop .isPair (.var 0))
    (.ite (.bop .ltNat (.uop .fst (.uop .fst (.var 0))) (.uop .fst (.var 1)))
      (.ite (.bop .leNat (.uop .fst (.uop .snd (.uop .fst (.var 0)))) (.uop .fst (.uop .snd (.var 1))))
        (.const (.nat 0))
        (.const (.nat 1)))
      (.const (.nat 1)))
    (.const (.nat 0))

/-- Subroutine `lookupHistProg` expecting `[pair (nat m) (pair (nat B₁) hist)]` and returning
`nat (lookupHistPure m B₁ hist)`. -/
def lookupHistProg : DTMProg :=
  .letE
    (.whileLoop
      (.uop .snd (.uop .snd (.var 0)))
      lookupHistCondProg
      (.uop .snd (.var 0)))
    (.ite (.uop .isPair (.var 0))
      (.uop .snd (.uop .snd (.uop .fst (.var 0))))
      (.const (.nat 0)))

/-- Well-formedness and size bound predicate for a `k`-entry history list `hist` bounded by
`(maxLen, maxCw)`. -/
def HistBounded (maxLen maxCw : Nat) : Nat → Val → Prop
  | 0, .nat 0 => True
  | k + 1, .pair (.pair (.nat len) (.pair (.nat cw) (.nat _))) prev =>
      len ≤ maxLen ∧ cw ≤ maxCw ∧ HistBounded maxLen maxCw k prev
  | _, _ => False

/-- Every `ghsHistState t T k` satisfies `HistBounded (wordOfIdx k).length (ghsCumWork t T k) k`. -/
theorem ghsHistState_bounded (t T : Nat → Nat) (k : Nat) :
    HistBounded (wordOfIdx k).length (ghsCumWork t T k) k (ghsHistState t T k).2.2 := by
  have hmono : ∀ {L₁ L₂ W₁ W₂ k h}, L₁ ≤ L₂ → W₁ ≤ W₂ →
      HistBounded L₁ W₁ k h → HistBounded L₂ W₂ k h := by
    intro L₁ L₂ W₁ W₂ k
    induction k with
    | zero =>
        intro h _ _ hb
        cases h with
        | nat v => cases v <;> exact hb
        | _ => exact hb
    | succ k ih =>
        intro h hL hW hb
        cases h with
        | pair a prev =>
            cases a with
            | pair a1 a2 =>
                cases a1 with
                | nat len =>
                    cases a2 with
                    | pair b1 b2 =>
                        cases b1 with
                        | nat cw =>
                            cases b2 with
                            | nat C =>
                                rcases hb with ⟨h1, h2, h3⟩
                                exact ⟨le_trans h1 hL, le_trans h2 hW, ih hL hW h3⟩
                            | _ => exact hb
                        | _ => exact hb
                    | _ => exact hb
                | _ => exact hb
            | _ => exact hb
        | _ => exact hb
  induction k with
  | zero => simp [ghsHistState, HistBounded]
  | succ k ih =>
      simp only [ghsHistState, histCons, HistBounded]
      refine ⟨wordOfIdx_length_mono (Nat.le_succ k), le_refl _, ?_⟩
      exact hmono (wordOfIdx_length_mono (Nat.le_succ k))
        (ghsCumWork_mono t T (Nat.le_succ k)) ih

private theorem histBounded_succ_inv {m maxCw j : Nat} {cur : Val}
    (h : HistBounded m maxCw (j + 1) cur) :
    ∃ len cw C prev, cur = .pair (.pair (.nat len) (.pair (.nat cw) (.nat C))) prev ∧
      len ≤ m ∧ cw ≤ maxCw ∧ HistBounded m maxCw j prev := by
  rcases cur with _ | _ | ⟨_ | _ | ⟨len | _ | _, _ | _ | ⟨cw | _ | _, C | _ | _⟩⟩, prev⟩ <;>
    first | exact False.elim h | exact ⟨len, cw, C, prev, rfl, h⟩

private theorem lookupHistCondProg_eval {m B₁ len cw C Fc : Nat} {prev hist : Val}
    (hFc : Nat.size len + Nat.size m + Nat.size cw + Nat.size B₁ + 25 ≤ Fc) :
    ∃ sc ≤ Nat.size len + Nat.size m + Nat.size cw + Nat.size B₁ + 25,
      evalDTM Fc [.pair (.pair (.nat len) (.pair (.nat cw) (.nat C))) prev,
          .pair (.nat m) (.pair (.nat B₁) hist)] lookupHistCondProg =
        some (Val.ofBool (!(decide (len < m ∧ cw ≤ B₁))), sc) := by
  set st := Val.pair (.pair (.nat len) (.pair (.nat cw) (.nat C))) prev
  set pkg := Val.pair (.nat m) (.pair (.nat B₁) hist)
  have hFcc : 25 ≤ Fc := by clear * - hFc; omega
  have hv0 : evalDTM Fc [st, pkg] (.var 0) = some (st, 1) := evalDTM_var' hFcc
  have his : evalDTM Fc [st, pkg] (.uop .isPair (.var 0)) = some (.nat 1, 2) :=
    evalDTM_uop hv0 (by clear * - hFcc; dsimp [uopCost]; omega)
  set Fc1 := Fc - 3
  have hFc1c : 19 ≤ Fc1 := by clear * - hFcc; dsimp [Fc1]; omega
  have hv0' : evalDTM Fc1 [st, pkg] (.var 0) = some (st, 1) := evalDTM_var' hFc1c
  have hlenE := evalDTM_fst' (evalDTM_fst' hv0' hFc1c) hFc1c
  have hFc1_3 : 16 ≤ Fc1 - 3 := by clear * - hFc1c; omega
  have hv1' : evalDTM (Fc1 - 3) [st, pkg] (.var 1) = some (pkg, 1) := evalDTM_var' hFc1_3
  have hmE := evalDTM_fst' hv1' hFc1_3
  have hltE : evalDTM Fc1 [st, pkg]
      (.bop .ltNat (.uop .fst (.uop .fst (.var 0))) (.uop .fst (.var 1))) =
      some (Val.ofBool (decide (len < m)), 5 + (Nat.size len + Nat.size m + 1)) := by
    have h := evalDTM_bop (op := .ltNat) hlenE hmE (by clear * - hFc; dsimp [bopCost, Val.toNat, Fc1]; omega)
    have hev : evalBOp .ltNat (.nat len) (.nat m) = Val.ofBool (decide (len < m)) := by
      by_cases hlm : len < m <;> simp [evalBOp, Val.toNat, hlm]
    simpa [hev, bopCost, Val.toNat] using h
  set slt := 5 + (Nat.size len + Nat.size m + 1)
  by_cases hlm : len < m
  · set Fc2 := Fc1 - (slt + 1)
    have hFc2c : 12 ≤ Fc2 := by clear * - hFc; dsimp [Fc2, Fc1, slt]; omega
    have hv0'' : evalDTM Fc2 [st, pkg] (.var 0) = some (st, 1) := evalDTM_var' hFc2c
    have hcwE := evalDTM_fst' (evalDTM_snd' (evalDTM_fst' hv0'' hFc2c) hFc2c) hFc2c
    have hFc2_4 : 8 ≤ Fc2 - 4 := by clear * - hFc2c; omega
    have hv1'' : evalDTM (Fc2 - 4) [st, pkg] (.var 1) = some (pkg, 1) := evalDTM_var' hFc2_4
    have hB1E := evalDTM_fst' (evalDTM_snd' hv1'' hFc2_4) hFc2_4
    have hleE : evalDTM Fc2 [st, pkg]
        (.bop .leNat (.uop .fst (.uop .snd (.uop .fst (.var 0)))) (.uop .fst (.uop .snd (.var 1)))) =
        some (Val.ofBool (decide (cw ≤ B₁)), 7 + (Nat.size cw + Nat.size B₁ + 1)) := by
      have h := evalDTM_bop (op := .leNat) hcwE hB1E
        (by clear * - hFc; dsimp [bopCost, Val.toNat, Fc2, Fc1, slt]; omega)
      have hev : evalBOp .leNat (.nat cw) (.nat B₁) = Val.ofBool (decide (cw ≤ B₁)) := by
        by_cases hcb : cw ≤ B₁ <;> simp [evalBOp, Val.toNat, hcb]
      simpa [hev, bopCost, Val.toNat] using h
    set sle := 7 + (Nat.size cw + Nat.size B₁ + 1)
    by_cases hcb : cw ≤ B₁
    · have hc0 : evalDTM (Fc2 - (sle + 1)) [st, pkg] (.const (.nat 0)) = some (.nat 0, 1) :=
        evalDTM_const' (by clear * - hFc; dsimp [Fc2, Fc1, slt, sle]; omega : 4 ≤ Fc2 - (sle + 1))
      have hite0 : evalDTM Fc [st, pkg] lookupHistCondProg =
          some (.nat 0, 2 + (slt + (sle + 1 + 1) + 1) + 1) :=
        evalDTM_ite_true' his rfl (evalDTM_ite_true' hltE (by simp [hlm])
          (evalDTM_ite_true' hleE (by simp [hcb]) hc0))
      refine ⟨2 + (slt + (sle + 1 + 1) + 1) + 1, by clear * -; dsimp [slt, sle]; omega, ?_⟩
      simpa [hlm, hcb, Val.ofBool] using hite0
    · have hc1 : evalDTM (Fc2 - (sle + 1)) [st, pkg] (.const (.nat 1)) = some (.nat 1, 1) :=
        evalDTM_const' (by clear * - hFc; dsimp [Fc2, Fc1, slt, sle]; omega : 4 ≤ Fc2 - (sle + 1))
      have hite0 : evalDTM Fc [st, pkg] lookupHistCondProg =
          some (.nat 1, 2 + (slt + (sle + 1 + 1) + 1) + 1) :=
        evalDTM_ite_true' his rfl (evalDTM_ite_true' hltE (by simp [hlm])
          (evalDTM_ite_false' hleE (by simp [hcb]) hc1))
      refine ⟨2 + (slt + (sle + 1 + 1) + 1) + 1, by clear * -; dsimp [slt, sle]; omega, ?_⟩
      simpa [hlm, hcb, Val.ofBool] using hite0
  · have hc1 : evalDTM (Fc1 - (slt + 1)) [st, pkg] (.const (.nat 1)) = some (.nat 1, 1) :=
      evalDTM_const' (by clear * - hFc; dsimp [Fc1, slt]; omega : 4 ≤ Fc1 - (slt + 1))
    have hite0 : evalDTM Fc [st, pkg] lookupHistCondProg = some (.nat 1, 2 + (slt + 1 + 1) + 1) :=
      evalDTM_ite_true' his rfl (evalDTM_ite_false' hltE (by simp [hlm]) hc1)
    refine ⟨2 + (slt + 1 + 1) + 1, by clear * -; dsimp [slt]; omega, ?_⟩
    simpa [hlm, Val.ofBool] using hite0

/-- Exact evaluation and step bound for `lookupHistProg` on any `HistBounded m maxCw k hist`. -/
theorem evalDTM_lookupHistProg {m B₁ maxCw k fuel : Nat} {hist : Val}
    (hb : HistBounded m maxCw k hist)
    (hf : (k + 1) * (4 * Nat.size maxCw + 4 * Nat.size B₁ + 4 * Nat.size m + 30) + 20 ≤ fuel) :
    ∃ s ≤ (k + 1) * (4 * Nat.size maxCw + 4 * Nat.size B₁ + 4 * Nat.size m + 30) + 20,
      evalDTM fuel [.pair (.nat m) (.pair (.nat B₁) hist)] lookupHistProg =
        some (.nat (lookupHistPure m B₁ hist), s) := by
  set pkg := Val.pair (.nat m) (.pair (.nat B₁) hist)
  set perStep := 4 * Nat.size maxCw + 4 * Nat.size B₁ + 4 * Nat.size m + 30
  have hper_ge : 30 ≤ perStep := by dsimp [perStep]; omega
  -- First prove the `whileLoop` invariant by induction on `k`.
  have hloop : ∀ (j : Nat) (cur : Val), HistBounded m maxCw j cur →
      ∃ (res : Val) (s : Nat), s ≤ (j + 1) * perStep ∧
        evalWhile ((j + 1) * perStep) [pkg] cur lookupHistCondProg (.uop .snd (.var 0)) =
          some (res, s) ∧
        (∃ j', HistBounded m maxCw j' res) ∧
        (match res with
         | .pair (.pair (.nat _) (.pair (.nat _) (.nat C))) _ => C
         | _ => 0) = lookupHistPure m B₁ cur := by
    intro j
    induction j with
    | zero =>
        intro cur hcur
        cases cur with
        | nat v =>
            cases v with
            | zero =>
                refine ⟨.nat 0, 5, by dsimp [perStep]; omega, ?_, ⟨0, trivial⟩, rfl⟩
                rw [evalWhile]
                have h1 : 1 ≤ perStep := by dsimp [perStep]; omega
                have hcond : evalDTM (perStep - 1) [.nat 0, pkg] lookupHistCondProg =
                    some (.nat 0, 4) := by
                  have his : evalDTM (perStep - 1) [.nat 0, pkg] (.uop .isPair (.var 0)) =
                      some (.nat 0, 2) :=
                    evalDTM_uop (evalDTM_var (by omega)) (by dsimp [uopCost, perStep]; omega)
                  exact evalDTM_ite_false his rfl (evalDTM_const (by dsimp [perStep]; omega))
                    (by dsimp [perStep]; omega)
                simp only [Nat.zero_add, Nat.one_mul, h1, ↓reduceDIte, hcond, Val.toBool,
                  Bool.not_false, ↓reduceIte, show 4 + 1 ≤ perStep by dsimp [perStep]; omega]
            | succ _ => exact False.elim hcur
        | _ => exact False.elim hcur
    | succ j ih =>
        intro cur hcur
        rcases histBounded_succ_inv hcur with ⟨len, cw, C, prev, rfl, hlen, hcw, hprev⟩
        have hszlen : Nat.size len ≤ Nat.size m := Nat.size_le_size hlen
        have hszcw : Nat.size cw ≤ Nat.size maxCw := Nat.size_le_size hcw
        set Fw := (j + 1 + 1) * perStep
        set st := Val.pair (.pair (.nat len) (.pair (.nat cw) (.nat C))) prev
        have hFw : 2 * perStep ≤ Fw := by
          dsimp [Fw]; rw [Nat.add_mul, Nat.one_mul, Nat.two_mul]
          exact Nat.add_le_add_right (Nat.le_mul_of_pos_left perStep (Nat.succ_pos j)) perStep
        have hcond_req : Nat.size len + Nat.size m + Nat.size cw + Nat.size B₁ + 25 ≤ Fw - 1 := by
          dsimp [perStep] at hFw ⊢; omega
        rcases lookupHistCondProg_eval (C := C) (prev := prev) (hist := hist) hcond_req with
          ⟨sc, hsc0, hcond0⟩
        have hcond : evalDTM (Fw - 1) [st, pkg] lookupHistCondProg =
            some (Val.ofBool (!(decide (len < m ∧ cw ≤ B₁))), sc) := hcond0
        have hsc : sc ≤ perStep - 5 := by dsimp [perStep]; omega
        have hFexp : Fw = (j + 1) * perStep + perStep := by dsimp [Fw]; rw [Nat.add_mul, Nat.one_mul]
        by_cases hhit : len < m ∧ cw ≤ B₁
        · refine ⟨st, sc + 1, by dsimp [perStep] at hsc hFw; omega, ?_, ⟨j + 1, hlen, hcw, hprev⟩, ?_⟩
          · rw [evalWhile]
            have hvc : (Val.ofBool (!decide (len < m ∧ cw ≤ B₁))).toBool = false := by simp [hhit]
            have h1 : 1 ≤ Fw := by omega
            have h2 : sc + 1 ≤ Fw := by omega
            simp only [h1, ↓reduceDIte, hcond, hvc, Bool.not_false, ↓reduceIte, h2]
          · simp [st, lookupHistPure, hhit]
        · rcases ih prev hprev with ⟨res, s', hs', hw', hresB, hres⟩
          have hrem : s' ≤ Fw - (sc + 2 + 1) := by omega
          have hw'' := (evalDTM_evalWhile_exact_fuel _).1 _ _ _ _ _ _ hw' (Fw - (sc + 2 + 1)) hrem
          have hbody : evalDTM (Fw - (sc + 1)) [st, pkg] (.uop .snd (.var 0)) = some (prev, 2) :=
            evalDTM_uop (evalDTM_var (by omega)) (by dsimp [uopCost]; omega)
          refine ⟨res, sc + 2 + s' + 1, by omega, ?_, hresB, ?_⟩
          · rw [evalWhile]
            have h1 : 1 ≤ Fw := by omega
            have h2 : sc + 1 ≤ Fw := by omega
            have h3 : sc + 2 + 1 ≤ Fw := by omega
            have h4 : sc + 2 + s' + 1 ≤ Fw := by omega
            simp only [h1, ↓reduceDIte, hcond, hhit, decide_false, Bool.not_false,
              Val.toBool_ofBool, Bool.not_true, Bool.false_eq_true, ↓reduceIte, h2, hbody, h3, hw'', h4]
          · simp [st, lookupHistPure, hhit, hres]
  rcases hloop k hist hb with ⟨res, sw, hsw, hweval, ⟨j', hj'⟩, hres⟩
  have hinit : evalDTM fuel [pkg] (.uop .snd (.uop .snd (.var 0))) = some (hist, 3) := by
    have a : evalDTM fuel [pkg] (.uop .snd (.var 0)) = some (.pair (.nat B₁) hist, 2) :=
      evalDTM_uop (evalDTM_var (by omega)) (by dsimp [uopCost, perStep] at hf ⊢; omega)
    exact evalDTM_uop a (by dsimp [uopCost, perStep] at hf ⊢; omega)
  have hweval' := (evalDTM_evalWhile_exact_fuel _).1 _ _ _ _ _ _ hweval (fuel - 4) (by omega)
  have hwl : evalDTM fuel [pkg]
      (.whileLoop (.uop .snd (.uop .snd (.var 0))) lookupHistCondProg (.uop .snd (.var 0))) =
      some (res, 3 + sw + 1) :=
    evalDTM_whileLoop hinit hweval' (by omega)
  set F1 := fuel - (3 + sw + 1 + 1)
  have hF1 : 12 ≤ F1 := by dsimp [F1]; omega
  -- Extract `C` from `res` (either `.pair ...` or `.nat 0` by `hj' : HistBounded m maxCw j' res`).
  have hbody : ∃ sb ≤ 8, evalDTM F1 [res, pkg]
      (.ite (.uop .isPair (.var 0))
        (.uop .snd (.uop .snd (.uop .fst (.var 0))))
        (.const (.nat 0))) = some (.nat (lookupHistPure m B₁ hist), sb) := by
    cases j' with
    | zero =>
        cases res with
        | nat v =>
            cases v with
            | zero =>
                have his : evalDTM F1 [.nat 0, pkg] (.uop .isPair (.var 0)) = some (.nat 0, 2) :=
                  evalDTM_uop (evalDTM_var (by omega)) (by dsimp [uopCost]; omega)
                refine ⟨2 + 1 + 1, by omega, ?_⟩
                rw [← hres]
                exact evalDTM_ite_false his rfl (evalDTM_const (by omega)) (by omega)
            | succ _ => exact False.elim hj'
        | _ => exact False.elim hj'
    | succ j'' =>
        cases res with
        | pair a prev =>
            cases a with
            | pair a1 a2 =>
                cases a1 with
                | nat len =>
                    cases a2 with
                    | pair b1 b2 =>
                        cases b1 with
                        | nat cw =>
                            cases b2 with
                            | nat C =>
                                set rpair := Val.pair (.pair (.nat len) (.pair (.nat cw) (.nat C))) prev
                                have his : evalDTM F1 [rpair, pkg] (.uop .isPair (.var 0)) =
                                    some (.nat 1, 2) :=
                                  evalDTM_uop (evalDTM_var (by omega)) (by dsimp [uopCost]; omega)
                                have hfst : evalDTM (F1 - 3) [rpair, pkg] (.uop .fst (.var 0)) =
                                    some (.pair (.nat len) (.pair (.nat cw) (.nat C)), 2) :=
                                  evalDTM_uop (evalDTM_var (by omega)) (by dsimp [uopCost]; omega)
                                have hs1 : evalDTM (F1 - 3) [rpair, pkg]
                                    (.uop .snd (.uop .fst (.var 0))) =
                                    some (.pair (.nat cw) (.nat C), 3) :=
                                  evalDTM_uop hfst (by dsimp [uopCost]; omega)
                                have hs2 : evalDTM (F1 - 3) [rpair, pkg]
                                    (.uop .snd (.uop .snd (.uop .fst (.var 0)))) = some (.nat C, 4) :=
                                  evalDTM_uop hs1 (by dsimp [uopCost]; omega)
                                refine ⟨2 + 4 + 1, by omega, ?_⟩
                                rw [← hres]
                                exact evalDTM_ite_true his rfl hs2 (by omega)
                            | _ => exact False.elim hj'
                        | _ => exact False.elim hj'
                    | _ => exact False.elim hj'
                | _ => exact False.elim hj'
            | _ => exact False.elim hj'
        | _ => exact False.elim hj'
  rcases hbody with ⟨sb, hsb, hb_eval⟩
  exact ⟨_, by omega, evalDTM_letE hwl hb_eval (by omega)⟩

/-- Loop condition for Phase-1 history reconstruction.
Env: `[state, pair (nat n) (nat B₁)]`, where `state = pair (nat k) (pair (nat C) (pair (nat cw) hist))`.
Returns truthy iff `|wordOfIdx k| < n ∧ cw + stepWork t T k cw ≤ B₁`. -/
def phase1CondProg (P_t P_T : DTMProg) : DTMProg :=
  .letE (.uop .fst (.var 0)) -- var 0 = k, var 1 = state, var 2 = (n, B₁)
    (.ite (.bop .ltNat (.uop .wordLen (.uop .wordOfIdx (.var 0))) (.uop .fst (.var 2)))
      (.bop .leNat
        (.bop .add
          (.uop .fst (.uop .snd (.uop .snd (.var 1))))
          (.withInput
            (.bop .mkPair (.var 0) (.uop .fst (.uop .snd (.uop .snd (.var 1)))))
            (stepWorkProg P_t P_T)))
        (.uop .snd (.var 2)))
      (.const (.nat 0)))

/-- Loop body for Phase-1 history reconstruction.
Advances `(k, (C_k, (cw_k, hist_k)))` to `(k + 1, (C_{k+1}, (cw_{k+1}, hist_{k+1})))`. -/
def phase1BodyProg (P_t P_T : DTMProg) : DTMProg :=
  .letE (.uop .fst (.var 0)) -- var 0 = k, var 1 = state, var 2 = (n, B₁)
    (.letE (.uop .wordOfIdx (.var 0)) -- var 0 = y, var 1 = k, var 2 = state
      (.letE (.uop .wordLen (.var 0)) -- var 0 = m, var 1 = y, var 2 = k, var 3 = state
        (.letE (.withInput (.var 1) P_T) -- var 0 = Tm, var 1 = m, var 2 = y, var 3 = k, var 4 = state
          (.letE
            (.withInput
              (.bop .mkPair (.var 1)
                (.bop .mkPair (.uop .div2 (.uop .div2 (.var 0)))
                  (.uop .snd (.uop .snd (.uop .snd (.var 4))))))
              lookupHistProg)
            -- var 0 = C_y, var 1 = Tm, var 2 = m, var 3 = y, var 4 = k, var 5 = state
            (.letE
              (.withInput
                (.bop .mkPair (.var 3) (.bop .mkPair (.var 0) (.uop .div2 (.var 1))))
                (phase2Prog P_t))
              -- var 0 = res, var 1 = C_y, var 2 = Tm, var 3 = m, var 4 = y, var 5 = k, var 6 = state
              (.letE
                (.ite (.uop .snd (.var 0))
                  (.bop .setBit (.uop .fst (.uop .snd (.var 6))) (.uop .fst (.var 0)))
                  (.uop .fst (.uop .snd (.var 6))))
                -- var 0 = C_next, ..., var 4 = m, var 6 = k, var 7 = state
                (.letE
                  (.bop .add
                    (.uop .fst (.uop .snd (.uop .snd (.var 7))))
                    (.withInput
                      (.bop .mkPair (.var 6) (.uop .fst (.uop .snd (.uop .snd (.var 7)))))
                      (stepWorkProg P_t P_T)))
                  -- var 0 = cw_next, var 1 = C_next, ..., var 5 = m, var 7 = k, var 8 = state
                  (.bop .mkPair (.uop .succ (.var 7))
                    (.bop .mkPair (.var 1)
                      (.bop .mkPair (.var 0)
                        (.bop .mkPair
                          (.bop .mkPair (.var 5) (.bop .mkPair (.var 0) (.var 1)))
                          (.uop .snd (.uop .snd (.uop .snd (.var 8)))))))))))))))

/-- Phase-1 subroutine expecting `[pair (nat n) (nat B₁)]` and returning `nat (ghsCancelled t T (ghsHorizon t T n))`. -/
def phase1Prog (P_t P_T : DTMProg) : DTMProg :=
  .uop .fst (.uop .snd
    (.whileLoop
      (.const (.pair (.nat 0) (.pair (.nat 0) (.pair (.nat 0) (.nat 0)))))
      (phase1CondProg P_t P_T)
      (phase1BodyProg P_t P_T)))

/-- Complete Geske–Huynh–Seiferas (1991) deterministic diagonalizer `ghsDiagProg P_t P_T`.
Given input `[word x]`:
1. Computes `T(|x|)` via `P_T`;
2. Runs `phase1Prog P_t P_T` on `(|x|, T(|x|) / 4)` to reconstruct the cancelled mask `C`;
3. Runs `phase2Prog P_t` on `(x, (C, T(|x|) / 2))` to obtain `(r_win, found)`;
4. Outputs `reqOutBit r_win` (`r_win % 2`) if `found = 1`, else `0`. -/
def ghsDiagProg (P_t P_T : DTMProg) : DTMProg :=
  .letE P_T -- var 0 = Tn, var 1 = x
    (.letE
      (.withInput
        (.bop .mkPair (.uop .wordLen (.var 1)) (.uop .div2 (.uop .div2 (.var 0))))
        (phase1Prog P_t P_T))
      -- var 0 = C, var 1 = Tn, var 2 = x
      (.letE
        (.withInput
          (.bop .mkPair (.var 2) (.bop .mkPair (.var 0) (.uop .div2 (.var 1))))
          (phase2Prog P_t))
        -- var 0 = (r_win, found)
        (.ite (.uop .snd (.var 0))
          (.uop .mod2 (.uop .fst (.var 0)))
          (.const (.nat 0)))))

/-- Any `TimeHierarchyGap t T` implies `t` is linearly bounded by `T` everywhere:
`∃ c₀, ∀ n, t n ≤ c₀ * T n + c₀`. -/
theorem t_le_linear_T {t T : Nat → Nat} (hgap : TimeHierarchyGap t T) :
    ∃ c₀ : Nat, ∀ n : Nat, t n ≤ c₀ * T n + c₀ := by
  rcases hgap 1 with ⟨N, hN⟩
  have hpref : ∀ m : Nat, ∃ B : Nat, ∀ n < m, t n ≤ B := by
    intro m
    induction m with
    | zero => exact ⟨0, fun n hn => by omega⟩
    | succ m ih =>
        rcases ih with ⟨B, hB⟩
        refine ⟨max B (t m), fun n hn => ?_⟩
        by_cases hnm : n < m
        · exact le_trans (hB n hnm) (le_max_left _ _)
        · have heq : n = m := by omega
          subst heq; exact le_max_right _ _
  rcases hpref N with ⟨B, hB⟩
  refine ⟨B + 1, fun n => ?_⟩
  by_cases hn : n < N
  · have := hB n hn; omega
  · have hT := hN n (by omega)
    simp only [Nat.one_mul] at hT
    have hmul : t n + 1 ≤ (t n + 1) * (Nat.log 2 (t n + 2) + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have hB2 := Nat.le_mul_of_pos_left (T n) (Nat.succ_pos B)
    exact le_trans (Nat.le_succ (t n))
      (le_trans hmul (le_trans hT (le_trans hB2 (Nat.le_add_right _ _))))

/-- Quadratic lower bound on cumulative lookback work: `k ^ 2 ≤ 2 * ghsCumWork t T k`.
Used via AM-GM (`H * L ≤ H ^ 2 + L ^ 2`) to amortize `O(log n + log B₁)` comparisons in
`phase1CondProg` into `O(T n)`. -/
theorem sq_le_two_mul_ghsCumWork (t T : Nat → Nat) (k : Nat) :
    k ^ 2 ≤ 2 * ghsCumWork t T k := by
  induction k with
  | zero => simp [ghsCumWork, ghsHistState]
  | succ k ih =>
      rw [ghsCumWork_succ]
      have hsw : k + 2 ≤ stepWork t T k (ghsCumWork t T k) := by
        unfold stepWork; dsimp only
        have h1 : 1 ≤ (ghsCumWork t T k).size + (T (wordOfIdx k).length).size +
            (wordOfIdx k).length.size + 1 := by omega
        have h2 := Nat.le_mul_of_pos_right (k + 1) h1
        omega
      have hsq : (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by
        rw [Nat.pow_two (k + 1)]; simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
        rw [← Nat.pow_two k]; omega
      omega

private theorem size_le_self (a : Nat) : a.size ≤ a := by
  apply Nat.size_le.mpr
  induction a with
  | zero => decide
  | succ a ih => rw [Nat.pow_succ]; omega

private theorem size_sq_le_linear (m : Nat) : m.size ^ 2 ≤ 36 * (m + 1) := by
  have h1 : m.size ^ 2 ≤ (m.size + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ _) 2
  exact le_trans h1 (nat_size_sq_le_linear m)

private theorem two_mul_le_sq_add_sq (a b : Nat) : 2 * a * b ≤ a ^ 2 + b ^ 2 := by
  rcases le_total a b with hab | hba
  · have hb : b = a + (b - a) := (Nat.add_sub_cancel' hab).symm
    rw [Nat.pow_two, Nat.pow_two, hb]
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_comm a (b - a)]
    omega
  · have ha : a = b + (a - b) := (Nat.add_sub_cancel' hba).symm
    rw [Nat.pow_two, Nat.pow_two, ha]
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_comm b (a - b)]
    omega

private theorem sq2_le (a b : Nat) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  have h := two_mul_le_sq_add_sq a b
  have h3 : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by
    rw [Nat.pow_two (a + b)]
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm b a, Nat.mul_assoc 2 a b]
    rw [← Nat.pow_two a, ← Nat.pow_two b]
    omega
  omega

private theorem sq5_le (a b c d e : Nat) :
    (a + b + c + d + e) ^ 2 ≤ 8 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2) := by
  have h1 := sq2_le (a + b + c) (d + e)
  have h2 := sq2_le (a + b) c
  have h3 := sq2_le a b
  have h4 := sq2_le d e
  have heq : a + b + c + d + e = (a + b + c) + (d + e) := by omega
  rw [heq]; omega

/-- Polynomial upper bound on `ghsCumWork t T j` in terms of `j` and `T (wordOfIdx k).length`,
guaranteeing `(Nat.size (ghsCumWork t T k)) ^ 2 = O(stepWork t T k (ghsCumWork t T k))`. -/
private theorem ghsCumWork_le_cubic {t T : Nat → Nat}
    (hTmono : ∀ a b, a ≤ b → T a ≤ T b)
    {c₀ : Nat} (htT : ∀ n, t n ≤ c₀ * T n + c₀) (k : Nat) :
    ∀ j ≤ k, ghsCumWork t T j ≤ 100 * (j + 1) ^ 3 * ((c₀ + 2) * (T (wordOfIdx k).length + 2)) := by
  set M := (c₀ + 2) * (T (wordOfIdx k).length + 2)
  have hM4 : 4 ≤ M := Nat.mul_le_mul (by omega : 2 ≤ c₀ + 2) (by omega : 2 ≤ T (wordOfIdx k).length + 2)
  intro j hj
  induction j with
  | zero => simp [ghsCumWork, ghsHistState]
  | succ j ih =>
      have hcw_j := ih (by omega)
      rw [ghsCumWork_succ]
      set mj := (wordOfIdx j).length
      have hmj_le_j : mj ≤ j := wordOfIdx_length_le j
      have hTmj : T mj ≤ T (wordOfIdx k).length := hTmono _ _ (wordOfIdx_length_mono (by omega))
      have htmj : t mj ≤ c₀ * T (wordOfIdx k).length + c₀ :=
        le_trans (htT mj) (Nat.add_le_add_right (Nat.mul_le_mul_left c₀ hTmj) c₀)
      have hTmj_M : T mj + 2 ≤ M :=
        le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega : 1 ≤ c₀ + 2))
      have htmj_M : t mj ≤ M := by
        have := nat_mul_succ_add2_le c₀ (T (wordOfIdx k).length)
        have := Nat.mul_le_mul_right (T (wordOfIdx k).length + 2) (by omega : c₀ + 1 ≤ c₀ + 2)
        omega
      have hsz_cw : Nat.size (ghsCumWork t T j) ≤ 15 + 3 * (j + 2) + M := by
        have h1 := Nat.size_le_size hcw_j
        have h2 := nat_size_mul_le (100 * (j + 1) ^ 3) M
        have h3 := nat_size_mul_le 100 ((j + 1) ^ 3)
        have h4 : Nat.size ((j + 1) ^ 3) ≤ 3 * Nat.size (j + 1) + 2 := by
          rw [Nat.pow_succ _ 2, Nat.pow_two]
          have := nat_size_mul_le ((j + 1) * (j + 1)) (j + 1)
          have := nat_size_mul_le (j + 1) (j + 1); omega
        have hsz100 : Nat.size 100 = 7 := by decide
        have := nat_size_le_succ (j + 1); have := nat_size_le_succ M; omega
      have := size_le_self (T mj); have := size_le_self mj
      have hsw_le : stepWork t T j (ghsCumWork t T j) ≤ 30 * (j + 1) ^ 2 * M := by
        set X := (j + 1) ^ 2 * M
        change T mj + t mj + (j + 1) * ((ghsCumWork t T j).size + (T mj).size + mj.size + 1) + 1 ≤ _
        have hsum : (ghsCumWork t T j).size + (T mj).size + mj.size + 1 ≤ 25 * ((j + 1) * M) := by
          have ha : 4 * (j + 1) ≤ (j + 1) * M := by
            rw [Nat.mul_comm 4]; exact Nat.mul_le_mul_left (j + 1) hM4
          have hb : 2 * M ≤ 2 * ((j + 1) * M) :=
            Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left M (Nat.succ_pos j))
          have hc : 25 ≤ 22 * ((j + 1) * M) := by
            have := Nat.le_mul_of_pos_left M (Nat.succ_pos j); omega
          omega
        have hsq : (j + 1) * (25 * ((j + 1) * M)) = 25 * X := by
          dsimp [X]; rw [Nat.mul_left_comm (j + 1) 25, ← Nat.mul_assoc (j + 1), ← Nat.pow_two]
        have hMX : M ≤ X := Nat.le_mul_of_pos_left M (Nat.one_le_pow _ _ (Nat.succ_pos _))
        have hprod := Nat.mul_le_mul_left (j + 1) hsum
        rw [hsq] at hprod
        have h30 : 30 * (j + 1) ^ 2 * M = 30 * X := Nat.mul_assoc 30 ((j + 1) ^ 2) M
        omega
      have hdiff : 100 * (j + 1) ^ 3 * M + 30 * (j + 1) ^ 2 * M ≤ 100 * (j + 1 + 1) ^ 3 * M := by
        rw [← Nat.add_mul]
        refine Nat.mul_le_mul_right M ?_
        rw [Nat.pow_succ, Nat.pow_two, Nat.pow_succ, Nat.pow_two]
        simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
      omega

/-- Amortized upper bound: the `stepWorkProg` step cost at `(k, ghsCumWork t T k)` is bounded by
`K_sw * stepWork t T k (ghsCumWork t T k)` for a constant `K_sw` depending only on `tc_t`, `tc_T`,
and `c₀`. -/
private theorem stepWorkProg_cost_le_mul_stepWork {t T : Nat → Nat}
    (tc_t : TimeConstructible t) (tc_T : TimeConstructible T)
    (hTmono : ∀ a b, a ≤ b → T a ≤ T b) {c₀ : Nat} (htT : ∀ n, t n ≤ c₀ * T n + c₀) (k : Nat) :
    tc_T.coeff * (T (wordOfIdx k).length + 1) +
    tc_t.coeff * (t (wordOfIdx k).length + 1) +
    60 * (Nat.size (T (wordOfIdx k).length) + Nat.size (t (wordOfIdx k).length) +
          Nat.size (ghsCumWork t T k) + Nat.size k + 2) ^ 2 +
    4 * (wordOfIdx k).length + 60 ≤
      (tc_T.coeff + tc_t.coeff + 500000 * (c₀ + 2)) *
        stepWork t T k (ghsCumWork t T k) := by
  set m := (wordOfIdx k).length
  set Tm := T m
  set tm := t m
  set cw := ghsCumWork t T k
  set w := stepWork t T k cw
  set M := (c₀ + 2) * (Tm + 2)
  set CW := (c₀ + 2) * w
  have hm_le_k : m ≤ k := wordOfIdx_length_le k
  have hw_def : w = Tm + tm + (k + 1) * (cw.size + Tm.size + m.size + 1) + 1 := rfl
  have hw_Tm : Tm + 1 ≤ w := by omega
  have hw_tm : tm + 1 ≤ w := by omega
  have hw_k : k + 2 ≤ w := by
    have h1 : 1 ≤ cw.size + Tm.size + m.size + 1 := by omega
    have h2 := Nat.le_mul_of_pos_right (k + 1) h1
    omega
  have hw_le_CW : w ≤ CW := Nat.le_mul_of_pos_left w (by omega)
  have hCW_pos : 1 ≤ CW := by dsimp [CW]; exact Nat.mul_pos (by omega) (by omega)
  have hcw_le : cw ≤ 100 * (k + 1) ^ 3 * M := ghsCumWork_le_cubic hTmono htT k k (le_refl k)
  have hsz_cw : cw.size ≤ 12 + 3 * (k + 1).size + M.size := by
    have h1 : cw.size ≤ (100 * (k + 1) ^ 3 * M).size := Nat.size_le_size hcw_le
    have h2 := nat_size_mul_le (100 * (k + 1) ^ 3) M
    have h3 := nat_size_mul_le 100 ((k + 1) ^ 3)
    have hpow : (k + 1) ^ 3 = (k + 1) * ((k + 1) * (k + 1)) := by
      rw [Nat.pow_succ, Nat.pow_two, Nat.mul_comm _ (k + 1)]
    have h4 : ((k + 1) ^ 3).size ≤ 3 * (k + 1).size + 2 := by
      rw [hpow]
      have ha := nat_size_mul_le (k + 1) ((k + 1) * (k + 1))
      have hb := nat_size_mul_le (k + 1) (k + 1)
      omega
    have hsz100 : Nat.size 100 = 7 := by decide
    omega
  have hsz_sum : Tm.size + tm.size + cw.size + k.size + 2 ≤
      Tm.size + tm.size + M.size + 4 * (k + 1).size + 14 := by
    have hk_le : k.size ≤ (k + 1).size := Nat.size_le_size (Nat.le_succ k)
    omega
  have hsq_le : (Tm.size + tm.size + cw.size + k.size + 2) ^ 2 ≤
      8 * (Tm.size ^ 2 + tm.size ^ 2 + M.size ^ 2 + 16 * (k + 1).size ^ 2 + 196) := by
    have h0 := Nat.pow_le_pow_left hsz_sum 2
    have h5 := sq5_le Tm.size tm.size M.size (4 * (k + 1).size) 14
    have h4k : (4 * (k + 1).size) ^ 2 = 16 * (k + 1).size ^ 2 := by rw [Nat.mul_pow]
    have h14 : (14 : Nat) ^ 2 = 196 := by decide
    omega
  have hTm2 := size_sq_le_linear Tm
  have htm2 := size_sq_le_linear tm
  have hM2 := size_sq_le_linear M
  have hk2 := size_sq_le_linear (k + 1)
  have hM_le : M + 1 ≤ 3 * CW := by
    have h1 : Tm + 2 ≤ 2 * w := by omega
    have h2 := Nat.mul_le_mul_left (c₀ + 2) h1
    have h4 : (c₀ + 2) * (2 * w) = 2 * CW := by dsimp [CW]; rw [Nat.mul_left_comm]
    dsimp [M]; omega
  have h60_sq : 60 * (Tm.size + tm.size + cw.size + k.size + 2) ^ 2 ≤ 480000 * CW := by
    have hinner : Tm.size ^ 2 + tm.size ^ 2 + M.size ^ 2 + 16 * (k + 1).size ^ 2 + 196 ≤
        960 * CW := by omega
    omega
  have hT_term : tc_T.coeff * (Tm + 1) ≤ tc_T.coeff * w := Nat.mul_le_mul_left _ hw_Tm
  have ht_term : tc_t.coeff * (tm + 1) ≤ tc_t.coeff * w := Nat.mul_le_mul_left _ hw_tm
  have hdist : (tc_T.coeff + tc_t.coeff + 500000 * (c₀ + 2)) * w =
      tc_T.coeff * w + tc_t.coeff * w + 500000 * CW := by
    dsimp [CW]; simp only [Nat.add_mul, Nat.mul_assoc]
  have htail : 4 * m + 60 ≤ 20000 * CW := by omega
  omega

/-- Encoded Phase-1 loop state value at step `k`:
`(k, (C_k, (cw_k, hist_k)))`. -/
def phase1StateVal (t T : Nat → Nat) (k : Nat) : Val :=
  let st := ghsHistState t T k
  .pair (.nat k) (.pair (.nat st.1) (.pair (.nat st.2.1) st.2.2))

/-- Exact evaluation and step bound for `phase1CondProg` on an arbitrary encoded state tuple
`(k, (C, (cw, hist)))` and `(n, B₁)`. -/
private theorem evalDTM_phase1Cond {t T : Nat → Nat} (tc_t : TimeConstructible t)
    (tc_T : TimeConstructible T) (n B₁ k C cw fuel swBound : Nat) (hist : Val)
    (hswB : tc_T.coeff * (T (wordOfIdx k).length + 1) +
            tc_t.coeff * (t (wordOfIdx k).length + 1) +
            60 * (Nat.size (T (wordOfIdx k).length) + Nat.size (t (wordOfIdx k).length) +
                  Nat.size cw + Nat.size k + 2) ^ 2 +
            4 * (wordOfIdx k).length + 60 ≤ swBound)
    (hf : swBound + 4 * (wordOfIdx k).length + 4 * Nat.size k + 4 * Nat.size n +
          4 * Nat.size B₁ + 4 * Nat.size cw +
          4 * Nat.size (stepWork t T k cw) + 50 ≤ fuel) :
    ∃ s ≤ swBound + 4 * (wordOfIdx k).length + 4 * Nat.size k + 4 * Nat.size n +
          4 * Nat.size B₁ + 4 * Nat.size cw +
          4 * Nat.size (stepWork t T k cw) + 50,
      evalDTM fuel
          [.pair (.nat k) (.pair (.nat C) (.pair (.nat cw) hist)), .pair (.nat n) (.nat B₁)]
          (phase1CondProg tc_t.prog tc_T.prog) =
        some (Val.ofBool (decide ((wordOfIdx k).length < n ∧
          cw + stepWork t T k cw ≤ B₁)), s) := by
  set y := wordOfIdx k
  set m := y.length
  set w := stepWork t T k cw
  set stateV := Val.pair (.nat k) (.pair (.nat C) (.pair (.nat cw) hist))
  set pkg := Val.pair (.nat n) (.nat B₁)
  set env0 := [stateV, pkg]
  set env1 := Val.nat k :: env0
  have hfst : evalDTM fuel env0 (.uop .fst (.var 0)) = some (.nat k, 2) := by
    have hv0 : evalDTM fuel env0 (.var 0) = some (stateV, 1) := evalDTM_var (by omega)
    exact evalDTM_uop hv0 (by dsimp [uopCost]; omega)
  set F1 := fuel - 3
  have hF1 : swBound + 4 * m + 4 * k.size + 4 * n.size + 4 * B₁.size + 4 * cw.size +
      4 * w.size + 47 ≤ F1 := by dsimp [F1]; omega
  have hlen_ex : ∃ sL ≤ m + k.size + 4,
      evalDTM F1 env1 (.uop .wordLen (.uop .wordOfIdx (.var 0))) = some (.nat m, sL) := by
    have hv0 : evalDTM F1 env1 (.var 0) = some (.nat k, 1) := evalDTM_var (by omega)
    have hwi : evalDTM F1 env1 (.uop .wordOfIdx (.var 0)) = some (.word y, 1 + (k.size + 1)) :=
      evalDTM_uop hv0 (by dsimp [uopCost, Val.toNat]; omega)
    exact ⟨1 + (k.size + 1) + (m + 1), by omega,
      evalDTM_uop hwi (by dsimp [uopCost, Val.toWord]; omega)⟩
  rcases hlen_ex with ⟨sL, hsL, hlen⟩
  have hnE : evalDTM (F1 - sL) env1 (.uop .fst (.var 2)) = some (.nat n, 2) := by
    have hv2 : evalDTM (F1 - sL) env1 (.var 2) = some (pkg, 1) := evalDTM_var (by omega)
    exact evalDTM_uop hv2 (by dsimp [uopCost]; omega)
  have hszm : m.size ≤ k.size := Nat.size_le_size (wordOfIdx_length_le k)
  have hlt_ex : ∃ sLt ≤ m + 2 * k.size + n.size + 8,
      evalDTM F1 env1 (.bop .ltNat (.uop .wordLen (.uop .wordOfIdx (.var 0))) (.uop .fst (.var 2))) =
        some (Val.ofBool (decide (m < n)), sLt) := by
    have h := evalDTM_bop (op := .ltNat) hlen hnE (by dsimp [bopCost, Val.toNat]; omega)
    have hev : evalBOp .ltNat (.nat m) (.nat n) = Val.ofBool (decide (m < n)) := by
      by_cases hmn : m < n <;> simp [evalBOp, Val.toNat, hmn]
    refine ⟨sL + 2 + (m.size + n.size + 1), by omega, ?_⟩
    simpa [hev, bopCost, Val.toNat] using h
  rcases hlt_ex with ⟨sLt, hsLt, hlt⟩
  set F2 := F1 - (sLt + 1)
  have hF2 : swBound + 3 * m + 2 * k.size + 3 * n.size + 4 * B₁.size + 4 * cw.size +
      4 * w.size + 38 ≤ F2 := by dsimp [F2]; omega
  have hF2c : 38 ≤ F2 := by clear * - hF2; omega
  by_cases hmn : m < n
  · have hv0 : evalDTM F2 env1 (.var 0) = some (.nat k, 1) := evalDTM_var' hF2c
    have hv1 : evalDTM F2 env1 (.var 1) = some (stateV, 1) := evalDTM_var' hF2c
    have hcwE := evalDTM_fst' (evalDTM_snd' (evalDTM_snd' hv1 hF2c) hF2c) hF2c
    have hpair_ex : evalDTM (F2 - 4) env1
        (.bop .mkPair (.var 0) (.uop .fst (.uop .snd (.uop .snd (.var 1))))) =
        some (.pair (.nat k) (.nat cw), 6) := by
      have hF2_4 : 10 ≤ F2 - 4 - 1 := by clear * - hF2c; omega
      have hv1' : evalDTM (F2 - 4 - 1) env1 (.var 1) = some (stateV, 1) := evalDTM_var' hF2_4
      have hcw4 := evalDTM_fst' (evalDTM_snd' (evalDTM_snd' hv1' hF2_4) hF2_4) hF2_4
      exact evalDTM_mkPair (evalDTM_var (by clear * - hF2c; omega)) hcw4 (by clear * - hF2c; omega)
    rcases evalDTM_stepWorkProg tc_t tc_T k cw (F2 - 4 - (6 + 1))
        (le_trans hswB (by clear * - hF2; omega)) with ⟨ssw, hssw, hesw⟩
    have hssw' : ssw ≤ swBound := le_trans hssw hswB
    have hesw' : evalDTM (F2 - 4 - (6 + 1)) [.pair (.nat k) (.nat cw)]
        (stepWorkProg tc_t.prog tc_T.prog) = some (.nat w, ssw) := hesw
    have hadd := evalDTM_add hcwE (evalDTM_withInput' hpair_ex hesw') (by clear * - hF2 hssw'; omega)
    have hF2_s : 10 ≤ F2 - (4 + (6 + ssw + 1) + (cw.size + w.size + 1)) := by
      clear * - hF2 hssw'; omega
    have hv2 : evalDTM (F2 - (4 + (6 + ssw + 1) + (cw.size + w.size + 1))) env1 (.var 2) =
        some (pkg, 1) := evalDTM_var' hF2_s
    have hB1E := evalDTM_snd' hv2 hF2_s
    have hsz_add := nat_size_add_le cw w
    have hle := evalDTM_bop (op := .leNat) hadd hB1E
      (by clear * - hF2 hssw' hsz_add; dsimp [bopCost, Val.toNat]; omega)
    have hev : evalBOp .leNat (.nat (cw + w)) (.nat B₁) = Val.ofBool (decide (cw + w ≤ B₁)) := by
      by_cases hle : cw + w ≤ B₁ <;> simp [evalBOp, Val.toNat, hle]
    rw [hev] at hle; simp only [bopCost, Val.toNat] at hle
    have hdec : decide (m < n ∧ cw + w ≤ B₁) = decide (cw + w ≤ B₁) := by simp [hmn]
    rw [hdec]
    refine ⟨_, ?_, evalDTM_letE' hfst (evalDTM_ite_true' (f' := .const (.nat 0)) hlt (by simp [hmn]) hle)⟩
    clear * - hsLt hssw' hsz_add; omega
  · have hite := evalDTM_ite_false' (t := .bop .leNat
        (.bop .add (.uop .fst (.uop .snd (.uop .snd (.var 1))))
          (.withInput (.bop .mkPair (.var 0) (.uop .fst (.uop .snd (.uop .snd (.var 1)))))
            (stepWorkProg tc_t.prog tc_T.prog)))
        (.uop .snd (.var 2))) hlt (by simp [hmn]) (evalDTM_const' (v := .nat 0) hF2c)
    have hfull := evalDTM_letE' hfst hite
    refine ⟨2 + (sLt + 1 + 1) + 1, by clear * - hsLt; omega, ?_⟩
    have hdec : Val.ofBool (decide (m < n ∧ cw + w ≤ B₁)) = .nat 0 := by simp [hmn, Val.ofBool]
    rw [hdec]; exact hfull

private theorem evalDTM_phase1Body_pack {m cwNext Cnext cw C k Cy Tm : Nat}
    {res y pkg hist : Val} :
    let stateV := Val.pair (.nat k) (.pair (.nat C) (.pair (.nat cw) hist))
    let env8 := [Val.nat cwNext, Val.nat Cnext, res, .nat Cy, .nat Tm, .nat m, y, .nat k, stateV, pkg]
    evalDTM 22 env8
      (.bop .mkPair (.var 1)
        (.bop .mkPair (.var 0)
          (.bop .mkPair (.bop .mkPair (.var 5) (.bop .mkPair (.var 0) (.var 1)))
            (.uop .snd (.uop .snd (.uop .snd (.var 8))))))) =
      some (.pair (.nat Cnext) (.pair (.nat cwNext) (histCons m cwNext Cnext hist)), 14) := by
  dsimp only
  let stateV := Val.pair (.nat k) (.pair (.nat C) (.pair (.nat cw) hist))
  let env8 := [Val.nat cwNext, Val.nat Cnext, res, .nat Cy, .nat Tm, .nat m, y, .nat k, stateV, pkg]
  have hv8 : evalDTM (22 - 1 - 1 - 5) env8 (.var 8) = some (stateV, 1) := evalDTM_var (by decide)
  have hhist8 := evalDTM_snd' (evalDTM_snd' (evalDTM_snd' hv8 (by decide : 10 ≤ _))
    (by decide : 10 ≤ _)) (by decide : 10 ≤ _)
  exact evalDTM_mkPair (evalDTM_var (by decide)) (evalDTM_mkPair (evalDTM_var (by decide))
    (evalDTM_mkPair (evalDTM_mkPair (evalDTM_var (by decide))
      (evalDTM_mkPair (evalDTM_var (by decide)) (evalDTM_var (by decide)) (by decide)) (by decide))
      hhist8 (by decide)) (by decide)) (by decide)

/-- Helper for Steps 7–9 of `phase1BodyProg`: updates the cancelled bitmask `C`, increments
cumulative work `cw`, and packs the next Phase-1 state tuple. -/
private theorem evalDTM_phase1Body_tail {t T : Nat → Nat} (tc_t : TimeConstructible t)
    (tc_T : TimeConstructible T) (n B₁ k C cw Ksw F6 : Nat) (hist : Val)
    (hsw_cost : tc_T.coeff * (T (wordOfIdx k).length + 1) +
      tc_t.coeff * (t (wordOfIdx k).length + 1) +
      60 * (Nat.size (T (wordOfIdx k).length) + Nat.size (t (wordOfIdx k).length) +
            Nat.size cw + Nat.size k + 2) ^ 2 +
      4 * (wordOfIdx k).length + 60 ≤ Ksw * stepWork t T k cw)
    (hF6 : Ksw * stepWork t T k cw + 65 * stepWork t T k cw ≤ F6) :
    let y := wordOfIdx k
    let m := y.length
    let Tm := T m
    let w := stepWork t T k cw
    let Cy := lookupHistPure m (Tm / 4) hist
    let res := ghsPhase2Val t y Cy (Tm / 2)
    let Cnext :=
      match res with
      | .pair (.nat r_win) (.nat 1) => C ||| (1 <<< r_win)
      | _ => C
    let cwNext := cw + w
    let stateV := Val.pair (.nat k) (.pair (.nat C) (.pair (.nat cw) hist))
    let pkg := Val.pair (.nat n) (.nat B₁)
    let env6 := [res, .nat Cy, .nat Tm, .nat m, .word y, .nat k, stateV, pkg]
    ∃ s ≤ Ksw * w + 5 * w + 60,
      evalDTM F6 env6
        (.letE
          (.ite (.uop .snd (.var 0))
            (.bop .setBit (.uop .fst (.uop .snd (.var 6))) (.uop .fst (.var 0)))
            (.uop .fst (.uop .snd (.var 6))))
          (.letE
            (.bop .add (.uop .fst (.uop .snd (.uop .snd (.var 7))))
              (.withInput
                (.bop .mkPair (.var 6) (.uop .fst (.uop .snd (.uop .snd (.var 7)))))
                (stepWorkProg tc_t.prog tc_T.prog)))
            (.bop .mkPair (.uop .succ (.var 7))
              (.bop .mkPair (.var 1)
                (.bop .mkPair (.var 0)
                  (.bop .mkPair
                    (.bop .mkPair (.var 5) (.bop .mkPair (.var 0) (.var 1)))
                    (.uop .snd (.uop .snd (.uop .snd (.var 8)))))))))) =
        some (.pair (.nat (k + 1)) (.pair (.nat Cnext) (.pair (.nat cwNext)
          (histCons m cwNext Cnext hist))), s) := by
  dsimp only
  set y := wordOfIdx k
  set m := y.length
  set Tm := T m
  set tm := t m
  set w := stepWork t T k cw
  have hw_def : w = Tm + tm + (k + 1) * (cw.size + Tm.size + m.size + 1) + 1 := rfl
  have hw_pos : 1 ≤ w := by omega
  have hw_k : k + 2 ≤ w := by
    have h1 : 1 ≤ cw.size + Tm.size + m.size + 1 := by omega
    have h2 : k + 1 ≤ (k + 1) * (cw.size + Tm.size + m.size + 1) := Nat.le_mul_of_pos_right _ h1
    omega
  have hw_prod : (k + 1) * (cw.size + Tm.size + m.size + 1) ≤ w := by omega
  have hsz_k : k.size ≤ w := le_trans (size_le_self k) (by omega)
  have hsz_cw : cw.size ≤ w := by
    have h1 : cw.size ≤ cw.size + Tm.size + m.size + 1 := by omega
    exact le_trans h1 (le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos k)) hw_prod)
  have hsz_w : w.size ≤ w := size_le_self w
  set Cy := lookupHistPure m (Tm / 4) hist
  set res := ghsPhase2Val t y Cy (Tm / 2)
  set Cnext := match res with | .pair (.nat r_win) (.nat 1) => C ||| (1 <<< r_win) | _ => C
  set cwNext := cw + w
  set stateV := Val.pair (.nat k) (.pair (.nat C) (.pair (.nat cw) hist))
  set pkg := Val.pair (.nat n) (.nat B₁)
  set env6 := [res, .nat Cy, .nat Tm, .nat m, .word y, .nat k, stateV, pkg]
  set env7 := Val.nat Cnext :: env6
  set env8 := Val.nat cwNext :: env7
  have hF6' : Ksw * w + 65 * w ≤ F6 := hF6
  rcases agendaLoop_invariant (Tm / 2) 0 tm Cy (Tm / 2) y with
    ⟨r_win, f_win, hres_eq, _, hr_le, hf_le, _⟩
  have hres_val : res = .pair (.nat r_win) (.nat f_win) := hres_eq
  have hCnext_eq : Cnext = if f_win = 1 then C ||| (1 <<< r_win) else C := by
    dsimp [Cnext]; rw [hres_val]
    cases f_win with
    | zero => rfl
    | succ f' => cases f' with | zero => rfl | succ _ => omega
  have hCnext_ex : ∃ sC ≤ w + 12,
      evalDTM F6 env6
        (.ite (.uop .snd (.var 0))
          (.bop .setBit (.uop .fst (.uop .snd (.var 6))) (.uop .fst (.var 0)))
          (.uop .fst (.uop .snd (.var 6)))) = some (.nat Cnext, sC) := by
    have hv0 : evalDTM F6 env6 (.var 0) = some (.pair (.nat r_win) (.nat f_win), 1) := by
      rw [← hres_val]; exact evalDTM_var (by omega)
    have hsnd0 : evalDTM F6 env6 (.uop .snd (.var 0)) = some (.nat f_win, 2) :=
      evalDTM_uop hv0 (by dsimp [uopCost]; omega)
    have hF6_3c : 4 ≤ F6 - 3 := by omega
    have hv6 : evalDTM (F6 - 3) env6 (.var 6) = some (stateV, 1) := evalDTM_var' hF6_3c
    have hCE := evalDTM_fst' (evalDTM_snd' hv6 hF6_3c) hF6_3c
    cases f_win with
    | zero =>
        rw [hCnext_eq]; simp only [zero_ne_one, ↓reduceIte]
        exact ⟨_, by omega, evalDTM_ite_false' hsnd0 rfl hCE⟩
    | succ f' =>
        cases f' with
        | zero =>
            rw [hCnext_eq]; simp only [↓reduceIte]
            have hF6_6c : 4 ≤ F6 - 3 - 3 := by omega
            have hv0' : evalDTM (F6 - 3 - 3) env6 (.var 0) = some (.pair (.nat r_win) (.nat 1), 1) := by
              rw [← hres_val]; exact evalDTM_var' hF6_6c
            have hsb := evalDTM_bop (op := .setBit) hCE (evalDTM_fst' hv0' hF6_6c)
              (by clear * - hF6' hw_def hr_le hw_pos; dsimp [bopCost, Val.toNat]; omega)
            refine ⟨_, ?_, evalDTM_ite_true' hsnd0 rfl hsb⟩
            have : 2 * (Tm / 2) ≤ Tm := Nat.mul_div_le Tm 2
            clear * - this hw_def hr_le; dsimp [bopCost, Val.toNat]; omega
        | succ _ => omega
  rcases hCnext_ex with ⟨sC, hsC, hCnextE⟩
  set F7 := F6 - (sC + 1)
  have hF7 : Ksw * w + 50 * w ≤ F7 := by dsimp [F7]; omega
  have hF7c : 50 ≤ F7 := by clear * - hF7 hw_pos; omega
  have hv7 : evalDTM F7 env7 (.var 7) = some (stateV, 1) := evalDTM_var' hF7c
  have hcw7 := evalDTM_fst' (evalDTM_snd' (evalDTM_snd' hv7 hF7c) hF7c) hF7c
  have hF7_4 : 10 ≤ F7 - 4 - 1 := by clear * - hF7c; omega
  have hv7' : evalDTM (F7 - 4 - 1) env7 (.var 7) = some (stateV, 1) := evalDTM_var' hF7_4
  have hcw7' := evalDTM_fst' (evalDTM_snd' (evalDTM_snd' hv7' hF7_4) hF7_4) hF7_4
  have hv6' : evalDTM (F7 - 4) env7 (.var 6) = some (.nat k, 1) := evalDTM_var (by clear * - hF7c; omega)
  have hpair := evalDTM_mkPair hv6' hcw7' (by clear * - hF7c; omega)
  rcases evalDTM_stepWorkProg tc_t tc_T k cw (F7 - 4 - 7)
      (le_trans hsw_cost (by clear * - hF7 hw_pos; omega)) with ⟨ssw, hssw, hesw⟩
  have hssw' : ssw ≤ Ksw * w := le_trans hssw hsw_cost
  have hesw' : evalDTM (F7 - 4 - 7) [.pair (.nat k) (.nat cw)]
      (stepWorkProg tc_t.prog tc_T.prog) = some (.nat w, ssw) := hesw
  have hcwNextE := evalDTM_add hcw7 (evalDTM_withInput' hpair hesw')
    (by clear * - hF7 hssw' hsz_cw hsz_w hw_pos; omega)
  set F8 := F7 - (4 + (6 + ssw + 1) + (cw.size + w.size + 1) + 1)
  have hF8 : w + 25 ≤ F8 := by clear * - hF7 hssw' hsz_cw hsz_w hw_pos; dsimp [F8]; omega
  have hv7'' : evalDTM F8 env8 (.var 7) = some (.nat k, 1) := evalDTM_var (by clear * - hF8 hw_pos; omega)
  have hk1 := evalDTM_succ hv7'' (by clear * - hF8 hsz_k; omega)
  have hF9 : 22 ≤ F8 - (1 + (k.size + 1)) := by clear * - hF8 hsz_k; omega
  have hpackE := evalDTM_mkPair hk1 (evalDTM_mono evalDTM_phase1Body_pack hF9) (by clear * - hF8 hsz_k; omega)
  exact ⟨_, by clear * - hsC hssw' hsz_cw hsz_w hsz_k; omega,
    evalDTM_letE' hCnextE (evalDTM_letE' hcwNextE hpackE)⟩

/-- Generic single-step evaluation of `phase1BodyProg` on any bounded state tuple
`(k, (C, (cw, hist)))`, free of recursive `ghsHistState` unfolding. -/
private theorem evalDTM_phase1Body_aux {t T : Nat → Nat} (tc_t : TimeConstructible t)
    (tc_T : TimeConstructible T) (n B₁ k C cw Ksw fuel : Nat) (hist : Val)
    (hbnd : HistBounded (wordOfIdx k).length cw k hist)
    (hsw_cost : tc_T.coeff * (T (wordOfIdx k).length + 1) +
      tc_t.coeff * (t (wordOfIdx k).length + 1) +
      60 * (Nat.size (T (wordOfIdx k).length) + Nat.size (t (wordOfIdx k).length) +
            Nat.size cw + Nat.size k + 2) ^ 2 +
      4 * (wordOfIdx k).length + 60 ≤ Ksw * stepWork t T k cw)
    (hf : (tc_T.coeff + tc_t.coeff + Ksw + 250) * stepWork t T k cw ≤ fuel) :
    let y := wordOfIdx k
    let m := y.length
    let w := stepWork t T k cw
    let cwNext := cw + w
    let Cy := lookupHistPure m (T m / 4) hist
    let Cnext :=
      match ghsPhase2Val t y Cy (T m / 2) with
      | .pair (.nat r_win) (.nat 1) => C ||| (1 <<< r_win)
      | _ => C
    ∃ s ≤ (tc_T.coeff + tc_t.coeff + Ksw + 250) * w,
      evalDTM fuel
          [.pair (.nat k) (.pair (.nat C) (.pair (.nat cw) hist)), .pair (.nat n) (.nat B₁)]
          (phase1BodyProg tc_t.prog tc_T.prog) =
        some (.pair (.nat (k + 1)) (.pair (.nat Cnext) (.pair (.nat cwNext)
          (histCons m cwNext Cnext hist))), s) := by
  dsimp only
  set y := wordOfIdx k
  set m := y.length
  set Tm := T m
  set tm := t m
  set w := stepWork t T k cw
  set K := tc_T.coeff + tc_t.coeff + Ksw + 250
  have hw_def : w = Tm + tm + (k + 1) * (cw.size + Tm.size + m.size + 1) + 1 := rfl
  have hw_pos : 1 ≤ w := by omega
  have hw_Tm : Tm + 1 ≤ w := by omega
  have hw_tm : tm + 1 ≤ w := by omega
  have hm_le_k : m ≤ k := wordOfIdx_length_le k
  have hszm : m.size ≤ k.size := Nat.size_le_size hm_le_k
  have hw_k : k + 2 ≤ w := by
    have h1 : 1 ≤ cw.size + Tm.size + m.size + 1 := by omega
    have h2 : k + 1 ≤ (k + 1) * (cw.size + Tm.size + m.size + 1) := Nat.le_mul_of_pos_right _ h1
    omega
  have hw_prod : (k + 1) * (cw.size + Tm.size + m.size + 1) ≤ w := by omega
  have hsz_k : k.size ≤ w := le_trans (size_le_self k) (by omega)
  have hsz_cw : cw.size ≤ w := by
    have h1 : cw.size ≤ cw.size + Tm.size + m.size + 1 := by omega
    exact le_trans h1 (le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos k)) hw_prod)
  have hsz_Tm : Tm.size ≤ w := le_trans (size_le_self Tm) (by omega)
  have hKdist : K * w = tc_T.coeff * w + tc_t.coeff * w + Ksw * w + 250 * w := by
    dsimp [K]; simp only [Nat.add_mul]
  have hf_exp : tc_T.coeff * w + tc_t.coeff * w + Ksw * w + 250 * w ≤ fuel := by
    have : K * w ≤ fuel := hf; omega
  set stateV := Val.pair (.nat k) (.pair (.nat C) (.pair (.nat cw) hist))
  set pkg := Val.pair (.nat n) (.nat B₁)
  set env0 := [stateV, pkg]
  set env1 := Val.nat k :: env0
  set env2 := Val.word y :: env1
  set env3 := Val.nat m :: env2
  set env4 := Val.nat Tm :: env3
  have hfc : 250 ≤ fuel := by clear * - hf_exp hw_pos; omega
  have hv0 : evalDTM fuel env0 (.var 0) = some (stateV, 1) := evalDTM_var' hfc
  have hkE := evalDTM_fst' hv0 hfc
  set F1 := fuel - 3
  have hF1 : tc_T.coeff * w + tc_t.coeff * w + Ksw * w + 247 * w ≤ F1 := by
    clear * - hf_exp hw_pos; dsimp [F1]; omega
  have hF1c : 247 ≤ F1 := by clear * - hF1 hw_pos; omega
  have hy_ex : ∃ sy ≤ w + 4, evalDTM F1 env1 (.uop .wordOfIdx (.var 0)) = some (.word y, sy) := by
    have hv0' : evalDTM F1 env1 (.var 0) = some (.nat k, 1) := evalDTM_var' hF1c
    exact ⟨1 + (k.size + 1), by clear * - hsz_k; omega,
      evalDTM_uop hv0' (by clear * - hF1 hsz_k hw_pos; dsimp [uopCost, Val.toNat]; omega)⟩
  rcases hy_ex with ⟨sy, hsy, hyE⟩
  set F2 := F1 - (sy + 1)
  have hF2 : tc_T.coeff * w + tc_t.coeff * w + Ksw * w + 240 * w ≤ F2 := by
    clear * - hF1 hsy hw_pos; dsimp [F2]; omega
  have hF2c : 240 ≤ F2 := by clear * - hF2 hw_pos; omega
  have hm_ex : ∃ sm ≤ w + 4, evalDTM F2 env2 (.uop .wordLen (.var 0)) = some (.nat m, sm) := by
    have hv0' : evalDTM F2 env2 (.var 0) = some (.word y, 1) := evalDTM_var' hF2c
    exact ⟨1 + (m + 1), by clear * - hm_le_k hw_k; omega,
      evalDTM_uop hv0' (by clear * - hF2 hm_le_k hw_k; dsimp [uopCost, Val.toWord]; omega)⟩
  rcases hm_ex with ⟨sm, hsm, hmE⟩
  set F3 := F2 - (sm + 1)
  have hF3 : tc_T.coeff * w + tc_t.coeff * w + Ksw * w + 233 * w ≤ F3 := by
    clear * - hF2 hsm hw_pos; dsimp [F3]; omega
  have hF3c : 233 ≤ F3 := by clear * - hF3 hw_pos; omega
  rcases tc_T.spec y with ⟨sT, hsT, heT⟩
  have hTm_ex : ∃ sTm ≤ tc_T.coeff * w + 4,
      evalDTM F3 env3 (.withInput (.var 1) tc_T.prog) = some (.nat Tm, sTm) := by
    have hTc_le : tc_T.coeff * (T y.length + 1) ≤ tc_T.coeff * w := Nat.mul_le_mul_left _ hw_Tm
    have hsT' : sT ≤ tc_T.coeff * w := le_trans hsT hTc_le
    exact ⟨1 + sT + 1, by clear * - hsT'; omega,
      evalDTM_withInput' (evalDTM_var' hF3c) (evalDTM_mono heT (by clear * - hF3 hw_pos hTc_le; omega))⟩
  rcases hTm_ex with ⟨sTm, hsTm, hTmE⟩
  set F4 := F3 - (sTm + 1)
  have hF4 : tc_t.coeff * w + Ksw * w + 225 * w ≤ F4 := by clear * - hF3 hsTm hw_pos; dsimp [F4]; omega
  have hF4c : 225 ≤ F4 := by clear * - hF4 hw_pos; omega
  set Cy := lookupHistPure m (Tm / 4) hist
  set env5 := Val.nat Cy :: env4
  have hF4_1 : 220 ≤ F4 - 1 := by clear * - hF4c; omega
  have hv0' : evalDTM (F4 - 1) env4 (.var 0) = some (.nat Tm, 1) := evalDTM_var' hF4_1
  have hdiv := evalDTM_div2 (evalDTM_div2 hv0' (by clear * - hF4 hsz_Tm hw_pos; omega))
    (by clear * - hF4 hsz_Tm hw_pos; have := Nat.size_le_size (Nat.div_le_self Tm 2); omega)
  have hdiv4 : Tm / 2 / 2 = Tm / 4 := by omega
  rw [hdiv4] at hdiv
  set sd := 1 + (Tm.size + 1) + ((Tm / 2).size + 1)
  have hsd : sd ≤ 2 * w + 6 := by
    have := Nat.size_le_size (Nat.div_le_self Tm 2); clear * - hsz_Tm this; dsimp [sd]; omega
  have hF4_sd : 20 ≤ F4 - 1 - sd := by clear * - hF4 hsd hw_pos; omega
  have hv1 : evalDTM F4 env4 (.var 1) = some (.nat m, 1) := evalDTM_var' hF4c
  have hv4 : evalDTM (F4 - 1 - sd) env4 (.var 4) = some (stateV, 1) := evalDTM_var' hF4_sd
  have hhistE := evalDTM_snd' (evalDTM_snd' (evalDTM_snd' hv4 hF4_sd) hF4_sd) hF4_sd
  have harg := evalDTM_mkPair hv1 (evalDTM_mkPair hdiv hhistE (by clear * - hF4 hsd hw_pos; omega))
    (by clear * - hF4 hsd hw_pos; omega)
  have hszT4 := Nat.size_le_size (Nat.div_le_self Tm 4)
  have hlk_bound : (k + 1) * (4 * cw.size + 4 * (Tm / 4).size + 4 * m.size + 30) + 20 ≤ 30 * w + 20 := by
    have h1 := Nat.mul_le_mul_left (k + 1)
      (by clear * - hszT4; omega :
        4 * cw.size + 4 * (Tm / 4).size + 4 * m.size + 30 ≤ 30 * (cw.size + Tm.size + m.size + 1))
    rw [Nat.mul_left_comm (k + 1) 30 _] at h1; clear * - h1 hw_prod; omega
  rcases evalDTM_lookupHistProg (B₁ := Tm / 4) (fuel := F4 - (1 + (sd + 4 + 1) + 1 + 1))
      hbnd (le_trans hlk_bound (by clear * - hF4 hsd hw_k hsz_Tm; omega)) with ⟨slk, hslk, helk⟩
  have hCyE := evalDTM_withInput' harg helk
  set sCy := 1 + (sd + 4 + 1) + 1 + slk + 1
  have hsCy : sCy ≤ 60 * w + 40 := by
    have := le_trans hslk hlk_bound; clear * - hsd this hw_pos; dsimp [sCy]; omega
  set F5 := F4 - (sCy + 1)
  have hF5 : tc_t.coeff * w + Ksw * w + 120 * w ≤ F5 := by clear * - hF4 hsCy hw_pos; dsimp [F5]; omega
  set res := ghsPhase2Val t y Cy (Tm / 2)
  have hv3 : evalDTM F5 env5 (.var 3) = some (.word y, 1) := evalDTM_var (by clear * - hF5 hw_pos; omega)
  have hv0 : evalDTM (F5 - 1) env5 (.var 0) = some (.nat Cy, 1) := evalDTM_var (by clear * - hF5 hw_pos; omega)
  have hv1 : evalDTM (F5 - 1 - 1) env5 (.var 1) = some (.nat Tm, 1) :=
    evalDTM_var (by clear * - hF5 hw_pos; omega)
  have hdiv2 := evalDTM_div2 hv1 (by clear * - hF5 hsz_Tm hw_pos; omega)
  have harg2 := evalDTM_mkPair hv3
    (evalDTM_mkPair hv0 hdiv2 (by clear * - hF5 hsz_Tm hw_pos; omega))
    (by clear * - hF5 hsz_Tm hw_pos; omega)
  have hp2_le : tc_t.coeff * (t y.length + 1) + Tm / 2 + 30 ≤ tc_t.coeff * w + w + 30 := by
    change tc_t.coeff * (tm + 1) + Tm / 2 + 30 ≤ _
    have := Nat.mul_le_mul_left tc_t.coeff hw_tm; clear * - this hw_Tm; omega
  rcases evalDTM_phase2Prog tc_t y Cy (Tm / 2) (F5 - (1 + (1 + (1 + (Tm.size + 1)) + 1) + 1 + 1))
      (le_trans hp2_le (by clear * - hF5 hsz_Tm hw_pos; omega)) with ⟨sp2, hsp2, hep2⟩
  have hResE := evalDTM_withInput' harg2 hep2
  set sRes := 1 + (1 + (1 + (Tm.size + 1)) + 1) + 1 + sp2 + 1
  have hsRes : sRes ≤ tc_t.coeff * w + 3 * w + 45 := by
    have := le_trans hsp2 hp2_le; clear * - this hsz_Tm hw_pos; dsimp [sRes]; omega
  set F6 := F5 - (sRes + 1)
  have hF6 : Ksw * w + 65 * w ≤ F6 := by clear * - hF5 hsRes hw_pos; dsimp [F6]; omega
  rcases evalDTM_phase1Body_tail tc_t tc_T n B₁ k C cw Ksw F6 hist hsw_cost hF6 with ⟨sTail, hsTail, hTailE⟩
  have hsTail' : sTail ≤ Ksw * w + 5 * w + 60 := hsTail
  have h1 := evalDTM_letE' hkE (evalDTM_letE' hyE (evalDTM_letE' hmE
    (evalDTM_letE' hTmE (evalDTM_letE' hCyE (evalDTM_letE' hResE hTailE)))))
  have htot : 2 + (sy + (sm + (sTm + (sCy + (sRes + sTail + 1) + 1) + 1) + 1) + 1) + 1 ≤
      (tc_T.coeff + tc_t.coeff + Ksw + 250) * w := by
    change _ ≤ K * w; rw [hKdist]; clear * - hsy hsm hsTm hsCy hsRes hsTail' hw_pos; omega
  exact ⟨_, htot, h1⟩

/-- Exact evaluation and amortized step bound for `phase1BodyProg` on `phase1StateVal t T k`. -/
private theorem evalDTM_phase1Body {t T : Nat → Nat} (tc_t : TimeConstructible t)
    (tc_T : TimeConstructible T) {Ksw : Nat}
    (hsw_all : ∀ k, tc_T.coeff * (T (wordOfIdx k).length + 1) +
      tc_t.coeff * (t (wordOfIdx k).length + 1) +
      60 * (Nat.size (T (wordOfIdx k).length) + Nat.size (t (wordOfIdx k).length) +
            Nat.size (ghsCumWork t T k) + Nat.size k + 2) ^ 2 +
      4 * (wordOfIdx k).length + 60 ≤ Ksw * stepWork t T k (ghsCumWork t T k))
    (n B₁ k fuel : Nat)
    (hf : (tc_T.coeff + tc_t.coeff + Ksw + 250) * stepWork t T k (ghsCumWork t T k) ≤ fuel) :
    ∃ s ≤ (tc_T.coeff + tc_t.coeff + Ksw + 250) * stepWork t T k (ghsCumWork t T k),
      evalDTM fuel [phase1StateVal t T k, .pair (.nat n) (.nat B₁)]
          (phase1BodyProg tc_t.prog tc_T.prog) =
        some (phase1StateVal t T (k + 1), s) :=
  evalDTM_phase1Body_aux tc_t tc_T n B₁ k (ghsHistState t T k).1 (ghsCumWork t T k) Ksw fuel
    (ghsHistState t T k).2.2 (ghsHistState_bounded t T k) (hsw_all k) hf

/-- Final-step exit check of `phase1CondProg` at `k = ghsHorizon t T n`, bounded linearly in `T n`. -/
private theorem evalDTM_phase1Cond_final {t T : Nat → Nat} (tc_t : TimeConstructible t)
    (tc_T : TimeConstructible T) (hTmono : ∀ a b, a ≤ b → T a ≤ T b)
    (hTlin : LinearOrAbove T) {c₀ : Nat} (htT : ∀ n, t n ≤ c₀ * T n + c₀) :
    ∃ Kbf : Nat, ∀ n : Nat, ∃ sF ≤ Kbf * (T n + 1),
      evalDTM (Kbf * (T n + 1))
          [phase1StateVal t T (ghsHorizon t T n), .pair (.nat n) (.nat (T n / 4))]
          (phase1CondProg tc_t.prog tc_T.prog) = some (.nat 0, sF) := by
  rcases hTlin with ⟨cL, hcL⟩
  refine ⟨100000 * (tc_T.coeff + tc_t.coeff + 1) * (c₀ + 2) * (cL + 2), fun n => ?_⟩
  set B₁ := T n / 4
  set H := ghsHorizon t T n
  set pkg := Val.pair (.nat n) (.nat B₁)
  set Tn := T n
  set U := (tc_T.coeff + tc_t.coeff + 1) * (c₀ + 2) * (cL + 2) * (Tn + 1)
  have hBF_eq : 100000 * (tc_T.coeff + tc_t.coeff + 1) * (c₀ + 2) * (cL + 2) * (Tn + 1) =
      100000 * U := by
    dsimp [U]
    simp only [Nat.mul_assoc]
  have hB1_le_Tn : B₁ ≤ Tn := Nat.div_le_self Tn 4
  have hU_pos : 1 ≤ U := by
    dsimp [U]; exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)
  have hU_Tn : Tn + 1 ≤ U := Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
  have hU_c0 : (c₀ + 2) * (Tn + 1) ≤ U := by
    have := Nat.le_mul_of_pos_left ((c₀ + 2) * (Tn + 1))
      (Nat.mul_pos (by omega : 1 ≤ tc_T.coeff + tc_t.coeff + 1) (by omega : 1 ≤ cL + 2))
    dsimp [U]; simp only [Nat.mul_assoc] at this ⊢; rw [Nat.mul_left_comm (cL + 2) (c₀ + 2)] at this; exact this
  have hU_cL : (cL + 2) * (Tn + 1) ≤ U := by
    have := Nat.le_mul_of_pos_left ((cL + 2) * (Tn + 1))
      (Nat.mul_pos (by omega : 1 ≤ tc_T.coeff + tc_t.coeff + 1) (by omega : 1 ≤ c₀ + 2))
    dsimp [U]; simp only [Nat.mul_assoc] at this ⊢; exact this
  have hU_Tc : tc_T.coeff * (Tn + 1) ≤ U := by
    have : tc_T.coeff ≤ (tc_T.coeff + tc_t.coeff + 1) * (c₀ + 2) * (cL + 2) := by
      have := Nat.le_mul_of_pos_right (tc_T.coeff + tc_t.coeff + 1)
        (Nat.mul_pos (by omega : 1 ≤ c₀ + 2) (by omega : 1 ≤ cL + 2))
      rw [← Nat.mul_assoc] at this; omega
    exact Nat.mul_le_mul_right _ this
  have hU_tc : tc_t.coeff * ((c₀ + 2) * (Tn + 1)) ≤ U := by
    have ha : tc_t.coeff * (c₀ + 2) ≤ (tc_T.coeff + tc_t.coeff + 1) * (c₀ + 2) * (cL + 2) :=
      le_trans (Nat.mul_le_mul_right _ (by omega)) (Nat.le_mul_of_pos_right _ (by omega))
    rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ ha
  have hHspec := ghsHorizon_spec t T n
  have hHin : InHorizon t T n B₁ H := hHspec.1
  have hHstop : ¬ ((wordOfIdx H).length < n ∧
      ghsCumWork t T H + stepWork t T H (ghsCumWork t T H) ≤ B₁) := hHspec.2
  have hcwH_le : ghsCumWork t T H ≤ B₁ := hHin.2
  have hH_le : H ≤ B₁ := le_trans (le_ghsCumWork t T H) hcwH_le
  have hn_le_U : n + 1 ≤ U := by
    have h1 : n ≤ cL * Tn + cL := hcL n
    have h2 : cL * Tn + cL + 1 ≤ (cL + 2) * (Tn + 1) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_one]
      have : 1 ≤ 2 * Tn + 2 := by omega
      omega
    omega
  have hsz_B1_sq : B₁.size ^ 2 ≤ 36 * U := le_trans (size_sq_le_linear B₁) (by omega)
  rw [show 100000 * (tc_T.coeff + tc_t.coeff + 1) * (c₀ + 2) * (cL + 2) * (T n + 1) =
      100000 * U from hBF_eq]
  by_cases hHlt : (wordOfIdx H).length < n
  · set mH := (wordOfIdx H).length
    have hTmH : T mH ≤ Tn := hTmono mH n (by omega)
    have htmH : t mH ≤ c₀ * Tn + c₀ := by
      have := htT mH
      have hmul : c₀ * T mH ≤ c₀ * Tn := Nat.mul_le_mul_left c₀ hTmH
      omega
    have htmH_U : t mH + 1 ≤ (c₀ + 2) * (Tn + 1) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_one]
      omega
    have hsz_TmH : (T mH).size ^ 2 ≤ 36 * U :=
      le_trans (Nat.pow_le_pow_left (Nat.size_le_size hTmH) 2)
        (le_trans (size_sq_le_linear Tn) (by omega))
    have hsz_tmH : (t mH).size ^ 2 ≤ 36 * U := le_trans (size_sq_le_linear (t mH)) (by omega)
    have hsz_cwH : (ghsCumWork t T H).size ^ 2 ≤ 36 * U :=
      le_trans (Nat.pow_le_pow_left (Nat.size_le_size hcwH_le) 2) hsz_B1_sq
    have hsz_H : H.size ^ 2 ≤ 36 * U :=
      le_trans (Nat.pow_le_pow_left (Nat.size_le_size hH_le) 2) hsz_B1_sq
    have hsq5 := sq5_le (T mH).size (t mH).size (ghsCumWork t T H).size H.size 2
    have hmH_le : mH ≤ H := wordOfIdx_length_le H
    have hsz_swH_lin : (stepWork t T H (ghsCumWork t T H)).size ≤ 10 * U := by
      have h1 : stepWork t T H (ghsCumWork t T H) ≤ 4 * U * U := by
        change T mH + t mH + (H + 1) * ((ghsCumWork t T H).size + (T mH).size + mH.size + 1) + 1 ≤ _
        have ha := le_trans (size_le_self (ghsCumWork t T H)) hcwH_le
        have hb := le_trans (size_le_self (T mH)) hTmH
        have hc := le_trans (size_le_self mH) hmH_le
        have hmul := Nat.mul_le_mul (by omega : H + 1 ≤ U)
          (by omega : (ghsCumWork t T H).size + (T mH).size + mH.size + 1 ≤ 2 * U)
        have hU4 : 4 ≤ U := by
          dsimp [U]
          exact le_trans (by decide : 4 ≤ 1 * 2 * 2 * 1)
            (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)) (by omega))
        have := Nat.mul_le_mul_right U hU4
        rw [Nat.mul_left_comm U 2 U] at hmul; rw [Nat.mul_assoc 4 U U]; omega
      have h2 := Nat.size_le_size h1
      have := nat_size_mul_le (4 * U) U; have := nat_size_mul_le 4 U
      have hsz4 : Nat.size 4 = 3 := by decide
      have := size_le_self U; omega
    set swFinal := tc_T.coeff * (T mH + 1) + tc_t.coeff * (t mH + 1) +
        60 * ((T mH).size + (t mH).size + (ghsCumWork t T H).size + H.size + 2) ^ 2 + 4 * mH + 60
    set finalBound := swFinal + 4 * mH + 4 * H.size + 4 * n.size + 4 * B₁.size +
        4 * (ghsCumWork t T H).size + 4 * (stepWork t T H (ghsCumWork t T H)).size + 50
    have := le_trans (Nat.mul_le_mul_left _ (by omega : T mH + 1 ≤ Tn + 1)) hU_Tc
    have := le_trans (Nat.mul_le_mul_left _ htmH_U) hU_tc
    have := le_trans (size_le_self H) (by omega : H ≤ U)
    have := le_trans (size_le_self n) (by omega : n ≤ U)
    have := le_trans (size_le_self B₁) (by omega : B₁ ≤ U)
    have := le_trans (size_le_self (ghsCumWork t T H)) (by omega : ghsCumWork t T H ≤ U)
    have hfinal_le : finalBound ≤ 100000 * U := by dsimp [finalBound, swFinal]; omega
    rcases evalDTM_phase1Cond tc_t tc_T n B₁ H (ghsHistState t T H).1 (ghsCumWork t T H)
        (100000 * U) swFinal (ghsHistState t T H).2.2 (le_refl _) hfinal_le with ⟨sF, hsF, heF⟩
    refine ⟨sF, le_trans hsF hfinal_le, ?_⟩
    have hdec : Val.ofBool (decide ((wordOfIdx H).length < n ∧
        ghsCumWork t T H + stepWork t T H (ghsCumWork t T H) ≤ B₁)) = .nat 0 := by
      rw [decide_eq_false hHstop]; rfl
    rwa [hdec] at heF
  · set yH := wordOfIdx H
    set mH := yH.length
    have hmH_le : mH ≤ H := wordOfIdx_length_le H
    have hsz_mH := Nat.size_le_size hmH_le
    have hsz_H_le : H.size ≤ U := le_trans (size_le_self H) (by omega)
    have hsz_n_le : n.size ≤ U := le_trans (size_le_self n) (by omega)
    set env0 := [phase1StateVal t T H, pkg]
    set env1 := Val.nat H :: env0
    have hUc : 100 ≤ 100000 * U := by clear * - hU_pos; omega
    have hv0 : evalDTM (100000 * U) env0 (.var 0) = some (phase1StateVal t T H, 1) :=
      evalDTM_var' hUc
    have hfst := evalDTM_fst' hv0 hUc
    set F1 := 100000 * U - 3
    have hF1 : 99990 * U ≤ F1 := by clear * - hU_pos; dsimp [F1]; omega
    have hv0' : evalDTM F1 env1 (.var 0) = some (.nat H, 1) :=
      evalDTM_var (by clear * - hF1 hU_pos; omega)
    have hwi : evalDTM F1 env1 (.uop .wordOfIdx (.var 0)) = some (.word yH, 1 + (H.size + 1)) :=
      evalDTM_uop hv0' (by clear * - hF1 hsz_H_le hU_pos; dsimp [uopCost, Val.toNat]; omega)
    have hlen : evalDTM F1 env1 (.uop .wordLen (.uop .wordOfIdx (.var 0))) =
        some (.nat mH, 1 + (H.size + 1) + (mH + 1)) :=
      evalDTM_uop hwi
        (by clear * - hF1 hmH_le hsz_H_le hH_le hB1_le_Tn hU_Tn hU_pos; dsimp [uopCost, Val.toWord]; omega)
    have hF1_s : 10 ≤ F1 - (1 + (H.size + 1) + (mH + 1)) := by
      clear * - hF1 hmH_le hsz_H_le hH_le hB1_le_Tn hU_Tn hU_pos; omega
    have hv2 : evalDTM (F1 - (1 + (H.size + 1) + (mH + 1))) env1 (.var 2) =
        some (pkg, 1) := evalDTM_var' hF1_s
    have hnE := evalDTM_fst' hv2 hF1_s
    have hlt := evalDTM_bop (op := .ltNat) hlen hnE
      (by clear * - hF1 hsz_mH hsz_H_le hsz_n_le hmH_le hH_le hB1_le_Tn hU_Tn hU_pos; dsimp [bopCost, Val.toNat]; omega)
    have hev : evalBOp .ltNat (.nat mH) (.nat n) = Val.ofBool false := by simp [evalBOp, Val.toNat, hHlt]
    rw [hev] at hlt; simp only [bopCost, Val.toNat] at hlt
    have hc0 : evalDTM (F1 - (1 + (H.size + 1) + (mH + 1) + 2 + (mH.size + n.size + 1) + 1))
        env1 (.const (.nat 0)) = some (.nat 0, 1) :=
      evalDTM_const (by clear * - hF1 hsz_mH hsz_H_le hsz_n_le hmH_le hH_le hB1_le_Tn hU_Tn hU_pos; omega)
    have hite := evalDTM_ite_false' (t := .bop .leNat
        (.bop .add (.uop .fst (.uop .snd (.uop .snd (.var 1))))
          (.withInput (.bop .mkPair (.var 0) (.uop .fst (.uop .snd (.uop .snd (.var 1)))))
            (stepWorkProg tc_t.prog tc_T.prog)))
        (.uop .snd (.var 2))) hlt rfl hc0
    exact ⟨_, by clear * - hsz_mH hsz_H_le hsz_n_le hmH_le hH_le hB1_le_Tn hU_Tn hU_pos; omega,
      evalDTM_letE' hfst hite⟩

/-- Unfolding lemma for `evalWhile` when the condition evaluates to `false`. -/
private theorem evalWhile_stop {fuel : Nat} {env : List Val} {st vc : Val} {sc : Nat}
    {condE bodyE : DTMProg} (hc : evalDTM (fuel - 1) (st :: env) condE = some (vc, sc))
    (hvc : vc.toBool = false) :
    evalWhile fuel env st condE bodyE = some (st, sc + 1) := by
  have h1 : 1 ≤ sc := evalDTM_steps_pos hc
  have h2 : sc ≤ fuel - 1 := evalDTM_steps_le hc
  rw [evalWhile]
  simp only [show 1 ≤ fuel by omega, ↓reduceDIte, hc, hvc, Bool.not_false, ↓reduceIte,
    show sc + 1 ≤ fuel by omega]

/-- Unfolding lemma for `evalWhile` when one iteration executes and the remainder terminates. -/
private theorem evalWhile_step {fuel : Nat} {env : List Val} {st vc s' sf : Val}
    {sc sb sr : Nat} {condE bodyE : DTMProg}
    (hc : evalDTM (fuel - 1) (st :: env) condE = some (vc, sc)) (hvc : vc.toBool = true)
    (hb : evalDTM (fuel - (sc + 1)) (st :: env) bodyE = some (s', sb))
    (hr : evalWhile (fuel - (sc + sb + 1)) env s' condE bodyE = some (sf, sr)) :
    evalWhile fuel env st condE bodyE = some (sf, sc + sb + sr + 1) := by
  have hsr1 : 1 ≤ sr := evalWhile_steps_pos hr
  have hsr2 : sr ≤ fuel - (sc + sb + 1) := evalWhile_steps_le hr
  have hsb1 : 1 ≤ sb := evalDTM_steps_pos hb
  have hsc1 : 1 ≤ sc := evalDTM_steps_pos hc
  rw [evalWhile]
  simp only [show 1 ≤ fuel by omega, ↓reduceDIte, hc, hvc, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte, show sc + 1 ≤ fuel by omega, hb, show sc + sb + 1 ≤ fuel by omega, hr,
    show sc + sb + sr + 1 ≤ fuel by omega]

/-- Inductive `evalWhile` trace for `phase1Prog` advancing from step `k` to horizon `H = k + d`. -/
private theorem evalDTM_phase1While {t T : Nat → Nat} (tc_t : TimeConstructible t)
    (tc_T : TimeConstructible T) {Ksw n BF sF : Nat}
    (hsw_all : ∀ k, tc_T.coeff * (T (wordOfIdx k).length + 1) +
      tc_t.coeff * (t (wordOfIdx k).length + 1) +
      60 * (Nat.size (T (wordOfIdx k).length) + Nat.size (t (wordOfIdx k).length) +
            Nat.size (ghsCumWork t T k) + Nat.size k + 2) ^ 2 +
      4 * (wordOfIdx k).length + 60 ≤ Ksw * stepWork t T k (ghsCumWork t T k))
    (hsF : sF ≤ BF)
    (heF : evalDTM BF [phase1StateVal t T (ghsHorizon t T n), .pair (.nat n) (.nat (T n / 4))]
      (phase1CondProg tc_t.prog tc_T.prog) = some (.nat 0, sF))
    (d k : Nat) (hk : k + d = ghsHorizon t T n) :
    ∃ sw ≤ ((tc_T.coeff + tc_t.coeff + Ksw + 250) + Ksw + 100) *
          (ghsCumWork t T (ghsHorizon t T n) - ghsCumWork t T k) +
        d * (4 * n.size + 4 * (T n / 4).size + 100) + BF + 10,
      evalWhile (((tc_T.coeff + tc_t.coeff + Ksw + 250) + Ksw + 100) *
          (ghsCumWork t T (ghsHorizon t T n) - ghsCumWork t T k) +
          d * (4 * n.size + 4 * (T n / 4).size + 100) + BF + 10)
        [.pair (.nat n) (.nat (T n / 4))] (phase1StateVal t T k)
        (phase1CondProg tc_t.prog tc_T.prog) (phase1BodyProg tc_t.prog tc_T.prog) =
        some (phase1StateVal t T (ghsHorizon t T n), sw) := by
  set B₁ := T n / 4
  set H := ghsHorizon t T n
  set pkg := Val.pair (.nat n) (.nat B₁)
  set Kbody := tc_T.coeff + tc_t.coeff + Ksw + 250
  set Kiter := Kbody + Ksw + 100
  have hHin : InHorizon t T n B₁ H := (ghsHorizon_spec t T n).1
  induction d generalizing k with
  | zero =>
      have hkeq : k = H := by omega
      subst hkeq
      set F0 := Kiter * (ghsCumWork t T H - ghsCumWork t T H) +
          0 * (4 * n.size + 4 * B₁.size + 100) + BF + 10
      have hBF_le : BF ≤ F0 - 1 := by dsimp [F0]; omega
      exact ⟨sF + 1, by dsimp [F0]; omega,
        evalWhile_stop (evalDTM_mono heF hBF_le) rfl⟩
  | succ d ih =>
      have hklt : k < H := by omega
      have hcw_le_H : ghsCumWork t T (k + 1) ≤ ghsCumWork t T H := ghsCumWork_mono t T (by omega)
      have hcw_succ := ghsCumWork_succ t T k
      set w := stepWork t T k (ghsCumWork t T k)
      have hcond_true : (wordOfIdx k).length < n ∧ ghsCumWork t T k + w ≤ B₁ :=
        ⟨hHin.1 k hklt, by have := hHin.2; omega⟩
      set Ftot := Kiter * (ghsCumWork t T H - ghsCumWork t T k) +
          (d + 1) * (4 * n.size + 4 * B₁.size + 100) + BF + 10
      set Fnext := Kiter * (ghsCumWork t T H - ghsCumWork t T (k + 1)) +
          d * (4 * n.size + 4 * B₁.size + 100) + BF + 10
      have hFsplit : Ftot = Fnext + Kbody * w + Ksw * w + 100 * w +
          (4 * n.size + 4 * B₁.size + 100) := by
        have hsub : ghsCumWork t T H - ghsCumWork t T k =
            (ghsCumWork t T H - ghsCumWork t T (k + 1)) + w := by omega
        dsimp [Ftot, Fnext, Kiter]
        rw [hsub, Nat.mul_add]
        simp only [Nat.add_mul]
        omega
      have hw_def : w = T (wordOfIdx k).length + t (wordOfIdx k).length +
          (k + 1) * ((ghsCumWork t T k).size + (T (wordOfIdx k).length).size +
            (wordOfIdx k).length.size + 1) + 1 := rfl
      have hw_k : k + 2 ≤ w := by
        have h1 : 1 ≤ (ghsCumWork t T k).size + (T (wordOfIdx k).length).size +
            (wordOfIdx k).length.size + 1 := by omega
        have h2 := Nat.le_mul_of_pos_right (k + 1) h1
        omega
      have hm_le_k : (wordOfIdx k).length ≤ k := wordOfIdx_length_le k
      have hsz_k : k.size ≤ w := le_trans (size_le_self k) (by omega)
      have hsz_cw : (ghsCumWork t T k).size ≤ w := by
        have h1 : (ghsCumWork t T k).size ≤ (ghsCumWork t T k).size +
            (T (wordOfIdx k).length).size + (wordOfIdx k).length.size + 1 := by omega
        exact le_trans h1 (le_trans (Nat.le_mul_of_pos_left _ (by omega : 0 < k + 1)) (by omega))
      have hsz_w : w.size ≤ w := size_le_self w
      have hcond_f : Ksw * w + 4 * (wordOfIdx k).length + 4 * k.size + 4 * n.size +
          4 * B₁.size + 4 * (ghsCumWork t T k).size +
          4 * (stepWork t T k (ghsCumWork t T k)).size + 50 ≤ Ftot - 1 := by
        change Ksw * w + 4 * (wordOfIdx k).length + 4 * k.size + 4 * n.size +
          4 * B₁.size + 4 * (ghsCumWork t T k).size + 4 * w.size + 50 ≤ Ftot - 1; omega
      rcases evalDTM_phase1Cond tc_t tc_T n B₁ k (ghsHistState t T k).1 (ghsCumWork t T k)
          (Ftot - 1) (Ksw * w) (ghsHistState t T k).2.2 (hsw_all k) hcond_f with ⟨sc, hsc, hec⟩
      have hsc' : sc ≤ Ksw * w + 16 * w + (4 * n.size + 4 * B₁.size + 50) := by
        change sc ≤ Ksw * w + 4 * (wordOfIdx k).length + 4 * k.size + 4 * n.size +
          4 * B₁.size + 4 * (ghsCumWork t T k).size + 4 * w.size + 50 at hsc; omega
      have hbody_f : (tc_T.coeff + tc_t.coeff + Ksw + 250) *
          stepWork t T k (ghsCumWork t T k) ≤ Ftot - (sc + 1) := by
        change Kbody * w ≤ Ftot - (sc + 1); omega
      rcases evalDTM_phase1Body tc_t tc_T hsw_all n B₁ k (Ftot - (sc + 1)) hbody_f with
        ⟨sb, hsb, heb⟩
      have hsb' : sb ≤ Kbody * w := hsb
      rcases ih (k + 1) (by omega) with ⟨sr, hsr, her⟩
      have hsr' : sr ≤ Fnext := hsr
      have hrem_le : sr ≤ Ftot - (sc + sb + 1) := by omega
      have her' := (evalDTM_evalWhile_exact_fuel _).1 _ _ _ _ _ _ her (Ftot - (sc + sb + 1)) hrem_le
      have hvc : (Val.ofBool (decide ((wordOfIdx k).length < n ∧
          ghsCumWork t T k + w ≤ B₁))).toBool = true := by simp [hcond_true]
      exact ⟨sc + sb + sr + 1, by clear * - hsc' hsb' hsr' hFsplit; omega,
        evalWhile_step hec hvc heb her'⟩

/-- Exact evaluation and `O(T n)` step bound for `phase1Prog tc_t.prog tc_T.prog` on
`[pair (nat n) (nat (T n / 4))]`, returning `nat (ghsCancelled t T (ghsHorizon t T n))`. -/
private theorem evalDTM_phase1Prog {t T : Nat → Nat} (tc_t : TimeConstructible t)
    (tc_T : TimeConstructible T) (hTmono : ∀ a b, a ≤ b → T a ≤ T b)
    (hTlin : LinearOrAbove T) {c₀ : Nat} (htT : ∀ n, t n ≤ c₀ * T n + c₀) :
    ∃ C₁ : Nat, ∀ n : Nat, ∃ s ≤ C₁ * T n + C₁,
      evalDTM (C₁ * T n + C₁) [.pair (.nat n) (.nat (T n / 4))]
          (phase1Prog tc_t.prog tc_T.prog) =
        some (.nat (ghsCancelled t T (ghsHorizon t T n)), s) := by
  rcases hTlin with ⟨cL, hcL⟩
  have hsw_ex : ∃ Ksw : Nat, ∀ k : Nat,
      tc_T.coeff * (T (wordOfIdx k).length + 1) +
      tc_t.coeff * (t (wordOfIdx k).length + 1) +
      60 * (Nat.size (T (wordOfIdx k).length) + Nat.size (t (wordOfIdx k).length) +
            Nat.size (ghsCumWork t T k) + Nat.size k + 2) ^ 2 +
      4 * (wordOfIdx k).length + 60 ≤ Ksw * stepWork t T k (ghsCumWork t T k) :=
    ⟨_, stepWorkProg_cost_le_mul_stepWork tc_t tc_T hTmono htT⟩
  rcases hsw_ex with ⟨Ksw, hsw_all⟩
  rcases evalDTM_phase1Cond_final tc_t tc_T hTmono ⟨cL, hcL⟩ htT with ⟨Kbf, hfinal_all⟩
  set Kiter := (tc_T.coeff + tc_t.coeff + Ksw + 250) + Ksw + 100
  set C₁ := Kiter + Kbf + 100 * cL + 300
  refine ⟨C₁, fun n => ?_⟩
  set B₁ := T n / 4
  set H := ghsHorizon t T n
  set pkg := Val.pair (.nat n) (.nat B₁)
  set Tn := T n
  set BF := Kbf * (Tn + 1)
  have hHin : InHorizon t T n B₁ H := (ghsHorizon_spec t T n).1
  have hcwH_le : ghsCumWork t T H ≤ B₁ := hHin.2
  have hH_le : H ≤ B₁ := le_trans (le_ghsCumWork t T H) hcwH_le
  have hHsq : H ^ 2 ≤ 2 * B₁ := le_trans (sq_le_two_mul_ghsCumWork t T H) (by omega)
  have hB1_le_Tn : B₁ ≤ Tn := Nat.div_le_self Tn 4
  have hn_le_cL : n ≤ cL * Tn + cL := hcL n
  have hsz_n_sq : n.size ^ 2 ≤ 36 * (cL * Tn + cL + 1) :=
    le_trans (size_sq_le_linear n) (by omega)
  have hsz_B1_sq : B₁.size ^ 2 ≤ 36 * (B₁ + 1) := size_sq_le_linear B₁
  rcases hfinal_all n with ⟨sF, hsF, heF⟩
  rcases evalDTM_phase1While tc_t tc_T hsw_all hsF heF H 0 (by omega) with ⟨sw, hsw, hew⟩
  have hcw0 : ghsCumWork t T 0 = 0 := rfl
  have hamgm : H * (4 * n.size + 4 * B₁.size + 100) ≤
      4 * H ^ 2 + 2 * n.size ^ 2 + 2 * B₁.size ^ 2 + 100 * H := by
    have := two_mul_le_sq_add_sq H n.size; have := two_mul_le_sq_add_sq H B₁.size
    have h4n : H * (4 * n.size) = 2 * (2 * H * n.size) := by
      rw [Nat.mul_left_comm H 4, show (4 : Nat) = 2 * 2 from rfl]; simp only [Nat.mul_assoc]
    have h4b : H * (4 * B₁.size) = 2 * (2 * H * B₁.size) := by
      rw [Nat.mul_left_comm H 4, show (4 : Nat) = 2 * 2 from rfl]; simp only [Nat.mul_assoc]
    simp only [Nat.mul_add]; rw [h4n, h4b, Nat.mul_comm H 100]; omega
  have hsw_tot : sw + 20 ≤ C₁ * Tn + C₁ := by
    change sw ≤ Kiter * (ghsCumWork t T H - ghsCumWork t T 0) +
        H * (4 * n.size + 4 * B₁.size + 100) + BF + 10 at hsw
    rw [hcw0, Nat.sub_zero] at hsw
    have := Nat.mul_le_mul_left Kiter (by omega : ghsCumWork t T H ≤ Tn + 1)
    have hC1_eq : C₁ * Tn + C₁ = Kiter * (Tn + 1) + BF + 100 * (cL * Tn + cL) + 300 * (Tn + 1) := by
      dsimp [C₁, BF]; simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.mul_assoc 100 cL Tn]; omega
    omega
  set Ftot := C₁ * Tn + C₁
  have hinit : evalDTM Ftot [pkg]
      (.const (.pair (.nat 0) (.pair (.nat 0) (.pair (.nat 0) (.nat 0))))) =
      some (phase1StateVal t T 0, 1) := evalDTM_const (by omega)
  have hew' := (evalDTM_evalWhile_exact_fuel _).1 _ _ _ _ _ _ hew (Ftot - 2) (by omega)
  have hwl : evalDTM Ftot [pkg]
      (.whileLoop (.const (.pair (.nat 0) (.pair (.nat 0) (.pair (.nat 0) (.nat 0)))))
        (phase1CondProg tc_t.prog tc_T.prog) (phase1BodyProg tc_t.prog tc_T.prog)) =
      some (phase1StateVal t T H, 1 + sw + 1) :=
    evalDTM_whileLoop hinit hew' (by omega)
  have hsnd : evalDTM Ftot [pkg]
      (.uop .snd (.whileLoop (.const (.pair (.nat 0) (.pair (.nat 0) (.pair (.nat 0) (.nat 0)))))
        (phase1CondProg tc_t.prog tc_T.prog) (phase1BodyProg tc_t.prog tc_T.prog))) =
      some (.pair (.nat (ghsCancelled t T H))
        (.pair (.nat (ghsCumWork t T H)) (ghsHistState t T H).2.2), 1 + sw + 1 + 1) :=
    evalDTM_uop hwl (by dsimp [uopCost]; omega)
  have hfst : evalDTM Ftot [pkg] (phase1Prog tc_t.prog tc_T.prog) =
      some (.nat (ghsCancelled t T H), 1 + sw + 1 + 1 + 1) :=
    evalDTM_uop hsnd (by dsimp [uopCost]; omega)
  exact ⟨1 + sw + 1 + 1 + 1, by omega, hfst⟩

/-- **Upper-Bound Theorem (`ghsDiagProg_inDTIME`):**
For time-constructible `t` and `T` with `T` monotone, `LinearOrAbove T`, and `TimeHierarchyGap t T`,
the explicit diagonalizer `ghsDiagProg tc_t.prog tc_T.prog` decides `ghsLang t T` within `O(T(|x|))`
steps, so `InDTIME T (ghsLang t T)`. -/
theorem ghsDiagProg_inDTIME {t T : Nat → Nat} (tc_t : TimeConstructible t)
    (tc_T : TimeConstructible T) (hTmono : ∀ a b, a ≤ b → T a ≤ T b)
    (hTlin : LinearOrAbove T) (hgap : TimeHierarchyGap t T) :
    InDTIME T (ghsLang t T) := by
  rcases t_le_linear_T hgap with ⟨c₀, htT⟩
  rcases hTlin with ⟨cL, hcL⟩
  rcases evalDTM_phase1Prog tc_t tc_T hTmono ⟨cL, hcL⟩ htT with ⟨C₁, hP1⟩
  refine ⟨ghsDiagProg tc_t.prog tc_T.prog,
    tc_T.coeff + C₁ + tc_t.coeff * (c₀ + 1) + cL + 100, fun x => ?_⟩
  set n := x.length
  set Tn := T n
  set Ctot := tc_T.coeff + C₁ + tc_t.coeff * (c₀ + 1) + cL + 100
  set F := Ctot * Tn + Ctot
  have hn_le : n ≤ cL * Tn + cL := hcL n
  have htn_le : t n ≤ c₀ * Tn + c₀ := htT n
  have htc_le : tc_t.coeff * (t n + 1) ≤ tc_t.coeff * (c₀ + 1) * (Tn + 1) := by
    have h1 : t n + 1 ≤ (c₀ + 1) * (Tn + 1) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_one]; omega
    have h2 := Nat.mul_le_mul_left tc_t.coeff h1
    rwa [← Nat.mul_assoc] at h2
  have hF_dist : F = tc_T.coeff * (Tn + 1) + (C₁ * Tn + C₁) +
      tc_t.coeff * (c₀ + 1) * (Tn + 1) + (cL * Tn + cL) + 100 * (Tn + 1) := by
    dsimp [F, Ctot]
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one]
    omega
  have hsz_Tn : Tn.size ≤ Tn := size_le_self Tn
  -- Step 1: `Tn = evalDTM P_T`
  rcases tc_T.spec x with ⟨sT, hsT, heT⟩
  have hsT' : sT ≤ tc_T.coeff * (Tn + 1) := hsT
  have hTc_eq : tc_T.coeff * (T x.length + 1) = tc_T.coeff * (Tn + 1) := rfl
  have hT_eval : evalDTM F [Val.word x] tc_T.prog = some (.nat Tn, sT) :=
    evalDTM_mono heT (by rw [hTc_eq]; omega)
  set env1 := [Val.nat Tn, Val.word x]
  set F1 := F - (sT + 1)
  have hF1 : (C₁ * Tn + C₁) + tc_t.coeff * (c₀ + 1) * (Tn + 1) + (cL * Tn + cL) +
      99 * Tn + 99 ≤ F1 := by clear * - hF_dist hsT'; dsimp [F1]; omega
  -- Step 2: `C = phase1Prog (n, Tn / 4)`
  set C := ghsCancelled t T (ghsHorizon t T n)
  have hv1_1 : evalDTM F1 env1 (.var 1) = some (.word x, 1) := evalDTM_var (by clear * - hF1; omega)
  have hlen : evalDTM F1 env1 (.uop .wordLen (.var 1)) = some (.nat n, 1 + (n + 1)) :=
    evalDTM_uop hv1_1 (by clear * - hF1 hn_le; dsimp [uopCost, Val.toWord]; omega)
  set slen := 1 + (n + 1)
  have hsz2 := Nat.size_le_size (Nat.div_le_self Tn 2)
  have hv0_1 : evalDTM (F1 - slen) env1 (.var 0) = some (.nat Tn, 1) :=
    evalDTM_var (by clear * - hF1 hn_le; dsimp [slen]; omega)
  have hdiv := evalDTM_div2 (evalDTM_div2 hv0_1 (by clear * - hF1 hn_le hsz_Tn; dsimp [slen]; omega))
    (by clear * - hF1 hn_le hsz_Tn hsz2; dsimp [slen]; omega)
  have hdiv4 : Tn / 2 / 2 = Tn / 4 := by omega
  rw [hdiv4] at hdiv
  set sd := 1 + (Tn.size + 1) + ((Tn / 2).size + 1)
  have hsd : sd ≤ 2 * Tn + 4 := by clear * - hsz_Tn hsz2; dsimp [sd]; omega
  have harg := evalDTM_mkPair hlen hdiv (by clear * - hF1 hn_le hsd; dsimp [slen]; omega)
  rcases hP1 n with ⟨s1, hs1, he1⟩
  have hs1' : s1 ≤ C₁ * Tn + C₁ := hs1
  have he1_tn : evalDTM (C₁ * Tn + C₁) [.pair (.nat n) (.nat (Tn / 4))]
      (phase1Prog tc_t.prog tc_T.prog) = some (.nat C, s1) := he1
  have hP1E := evalDTM_withInput' harg (evalDTM_mono (fuel₂ := F1 - (slen + sd + 1 + 1)) he1_tn
    (by clear * - hF1 hn_le hsd; dsimp [slen]; omega))
  set sP1 := slen + sd + 1 + s1 + 1
  have hsP1 : sP1 ≤ C₁ * Tn + C₁ + n + 2 * Tn + 16 := by
    clear * - hs1' hsd; dsimp [sP1, slen]; omega
  set env2 := Val.nat C :: env1
  set F2 := F1 - (sP1 + 1)
  have hF2 : tc_t.coeff * (c₀ + 1) * (Tn + 1) + 95 * Tn + 80 ≤ F2 := by
    clear * - hF1 hsP1 hn_le; dsimp [F2]; omega
  -- Step 3: `res = phase2Prog (x, (C, Tn / 2))`
  set res := ghsPhase2Val t x C (Tn / 2)
  have hv2 : evalDTM F2 env2 (.var 2) = some (.word x, 1) := evalDTM_var (by clear * - hF2; omega)
  have hv0_2 : evalDTM (F2 - 1) env2 (.var 0) = some (.nat C, 1) := evalDTM_var (by clear * - hF2; omega)
  have hv1_2 : evalDTM (F2 - 1 - 1) env2 (.var 1) = some (.nat Tn, 1) :=
    evalDTM_var (by clear * - hF2; omega)
  have hdiv2 := evalDTM_div2 hv1_2 (by clear * - hF2 hsz_Tn; omega)
  have harg2 := evalDTM_mkPair hv2 (evalDTM_mkPair hv0_2 hdiv2 (by clear * - hF2 hsz_Tn; omega))
    (by clear * - hF2 hsz_Tn; omega)
  have hp2_le : tc_t.coeff * (t x.length + 1) + Tn / 2 + 30 ≤
      tc_t.coeff * (c₀ + 1) * (Tn + 1) + Tn + 30 := by
    change tc_t.coeff * (t n + 1) + Tn / 2 + 30 ≤ _; clear * - htc_le; omega
  rcases evalDTM_phase2Prog tc_t x C (Tn / 2)
      (F2 - (1 + (1 + (1 + (Tn.size + 1)) + 1) + 1 + 1))
      (le_trans hp2_le (by clear * - hF2 hsz_Tn; omega)) with ⟨sp2, hsp2, hep2⟩
  have hP2E := evalDTM_withInput' harg2 hep2
  set sP2 := 1 + (1 + (1 + (Tn.size + 1)) + 1) + 1 + sp2 + 1
  have hsP2 : sP2 ≤ tc_t.coeff * (t n + 1) + 2 * Tn + 42 := by
    have hsp2' : sp2 ≤ tc_t.coeff * (t n + 1) + Tn / 2 + 30 := hsp2
    clear * - hsp2' hsz_Tn; dsimp [sP2]; omega
  set env3 := res :: env2
  set F3 := F2 - (sP2 + 1)
  have hF3 : 20 ≤ F3 := by clear * - hF2 hsP2 htc_le; dsimp [F3]; omega
  -- Step 4: Output `reqOutBit r_win` if `f_win = 1`, else `0`
  rcases agendaLoop_invariant (Tn / 2) 0 (t n) C (Tn / 2) x with
    ⟨r_win, f_win, hres_eq, _, _, hf_le, _⟩
  have hres_val : res = .pair (.nat r_win) (.nat f_win) := hres_eq
  have hv0 : evalDTM F3 env3 (.var 0) = some (.pair (.nat r_win) (.nat f_win), 1) := by
    rw [← hres_val]; exact evalDTM_var' hF3
  have hsnd0 := evalDTM_snd' hv0 hF3
  cases f_win with
  | zero =>
      have hc0 : evalDTM (F3 - 3) env3 (.const (.nat 0)) = some (.nat 0, 1) :=
        evalDTM_const' (by clear * - hF3; omega : 4 ≤ F3 - 3)
      have hite := evalDTM_ite_false' (t := .uop .mod2 (.uop .fst (.var 0))) hsnd0 rfl hc0
      have hfull : evalDTM F [Val.word x] (ghsDiagProg tc_t.prog tc_T.prog) =
          some (.nat 0, sT + (sP1 + (sP2 + (2 + 1 + 1) + 1) + 1) + 1) :=
        evalDTM_letE' hT_eval (evalDTM_letE' hP1E (evalDTM_letE' hP2E hite))
      have hlang : ghsLang t T x = false := by
        unfold ghsLang ghsWinner; dsimp only
        rw [show ghsPhase2Val t x (ghsCancelled t T (ghsHorizon t T x.length)) (T x.length / 2) =
            .pair (.nat r_win) (.nat 0) from hres_val]
        rfl
      refine ⟨sT + (sP1 + (sP2 + (2 + 1 + 1) + 1) + 1) + 1, ?_⟩
      unfold runClocked
      change Option.map (fun p => (p.1.toBool, p.2))
        (evalDTM F [Val.word x] (ghsDiagProg tc_t.prog tc_T.prog)) = _
      rw [hfull, hlang]; rfl
  | succ f' =>
      cases f' with
      | zero =>
          have hF3_3 : 10 ≤ F3 - 3 := by clear * - hF3; omega
          have hv0' : evalDTM (F3 - 3) env3 (.var 0) = some (.pair (.nat r_win) (.nat 1), 1) := by
            rw [← hres_val]; exact evalDTM_var' hF3_3
          have hfst0 := evalDTM_fst' hv0' hF3_3
          have hmod : evalDTM (F3 - 3) env3 (.uop .mod2 (.uop .fst (.var 0))) =
              some (.nat (r_win % 2), 3) := evalDTM_uop hfst0 (by clear * - hF3_3; dsimp [uopCost]; omega)
          have hite := evalDTM_ite_true' (f' := .const (.nat 0)) hsnd0 rfl hmod
          have hfull : evalDTM F [Val.word x] (ghsDiagProg tc_t.prog tc_T.prog) =
              some (.nat (r_win % 2), sT + (sP1 + (sP2 + (2 + 3 + 1) + 1) + 1) + 1) :=
            evalDTM_letE' hT_eval (evalDTM_letE' hP1E (evalDTM_letE' hP2E hite))
          have hlang : ghsLang t T x = reqOutBit r_win := by
            unfold ghsLang ghsWinner; dsimp only
            rw [show ghsPhase2Val t x (ghsCancelled t T (ghsHorizon t T x.length)) (T x.length / 2) =
                .pair (.nat r_win) (.nat 1) from hres_val]
            rfl
          have htoBool : (Val.nat (r_win % 2)).toBool = reqOutBit r_win := by
            unfold Val.toBool reqOutBit
            have hcases : r_win % 2 = 0 ∨ r_win % 2 = 1 := by omega
            rcases hcases with h | h <;> simp [h]
          refine ⟨sT + (sP1 + (sP2 + (2 + 3 + 1) + 1) + 1) + 1, ?_⟩
          unfold runClocked
          change Option.map (fun p => (p.1.toBool, p.2))
            (evalDTM F [Val.word x] (ghsDiagProg tc_t.prog tc_T.prog)) = _
          rw [hfull, hlang]
          simp [htoBool]
      | succ _ => omega

/-! ## Section 3: The Three Flagship Theorems of Geske–Huynh–Seiferas (1991) -/

/-- Helper program applying `wordTail` exactly `N` times to `p`. -/
def wordTailN : Nat → DTMProg → DTMProg
  | 0, p => p
  | k + 1, p => .uop .wordTail (wordTailN k p)

/-- Constant-time (`N + 3` steps) program accepting exactly words of length `> N`. -/
def hasLenGeProg (N : Nat) : DTMProg :=
  .uop .notBool (.uop .wordIsNil (wordTailN N (.var 0)))

/-- Exact evaluation of `wordTailN N (.var 0)` on `[word x]`: returns `word (x.drop N)` in `N + 1` steps. -/
private theorem evalDTM_wordTailN (N : Nat) (x : Word) (fuel : Nat) (hf : N + 1 ≤ fuel) :
    evalDTM fuel [Val.word x] (wordTailN N (.var 0)) = some (.word (x.drop N), N + 1) := by
  have hdrop_all : ∀ (w : Word) (k : Nat), (w.drop k).tail = w.drop (k + 1) := by
    intro w
    induction w with
    | nil => intro k; simp
    | cons a tl ih =>
        intro k
        cases k with
        | zero => simp
        | succ k => exact ih k
  induction N with
  | zero =>
      simp only [wordTailN, List.drop_zero]
      exact evalDTM_var (by omega)
  | succ N ih =>
      have hprev := ih (by omega)
      have htail := evalDTM_uop (op := .wordTail) hprev (by dsimp [uopCost]; omega)
      simpa [wordTailN, evalUOp, uopCost, Val.toWord, hdrop_all x N] using htail

/-- Exact evaluation of `hasLenGeProg N` on `[word x]`: runs in `N + 3` steps and outputs
`decide (N < x.length)`. -/
theorem evalDTM_hasLenGeProg (N : Nat) (x : Word) (fuel : Nat) (hf : N + 3 ≤ fuel) :
    evalDTM fuel [Val.word x] (hasLenGeProg N) =
      some (Val.ofBool (decide (N < x.length)), N + 3) := by
  have ht := evalDTM_wordTailN N x fuel (by omega)
  have hnil : evalDTM fuel [Val.word x] (.uop .wordIsNil (wordTailN N (.var 0))) =
      some (Val.ofBool (x.drop N).isEmpty, N + 2) := by
    have h := evalDTM_uop (op := .wordIsNil) ht (by dsimp [uopCost]; omega)
    simpa [evalUOp, uopCost, Val.toWord] using h
  have hnot : evalDTM fuel [Val.word x] (hasLenGeProg N) =
      some (Val.ofBool (!(x.drop N).isEmpty), N + 3) := by
    have h := evalDTM_uop (op := .notBool) hnil (by dsimp [uopCost]; omega)
    simpa [hasLenGeProg, evalUOp, uopCost, Val.toBool_ofBool] using h
  have hnil_eq : (x.drop N).isEmpty = !decide (N < x.length) := by
    by_cases hlt : N < x.length
    · have hne : x.drop N ≠ [] := by
        intro hnil0; have := List.drop_eq_nil_iff.mp hnil0; omega
      cases hd : x.drop N with
      | nil => exact False.elim (hne hd)
      | cons _ _ => simp [hlt]
    · rw [List.drop_eq_nil_of_le (by omega)]; simp [hlt]
  simpa [hnil_eq] using hnot

/-- Both `ghsLang t T` and its complement `complLang (ghsLang t T)` are infinite whenever
`TimeHierarchyGap t T` holds. -/
theorem ghsLang_and_compl_infinite {t T : Nat → Nat} (hgap : TimeHierarchyGap t T) :
    IsInfiniteLang (ghsLang t T) ∧ IsInfiniteLang (complLang (ghsLang t T)) := by
  have hside : ∀ (want : Bool) (N : Nat), ∃ x : Word, N ≤ x.length ∧ ghsLang t T x = want := by
    intro want N
    set r_star := encodeReq (hasLenGeProg N) (N + 3) want
    have hinf : ∀ M : Nat, ∃ x : Word, M ≤ x.length ∧
        ∃ sr, runClocked (decodeProg (reqCode r_star)) x
          (reqCoeff r_star * t x.length + reqCoeff r_star) = some (true, sr) := by
      intro M
      refine ⟨List.replicate (max (N + 1) M) false, by simp, N + 3, ?_⟩
      rw [reqCode_encodeReq, decodeProg_encodeProg, reqCoeff_encodeReq]
      unfold runClocked
      have hev := evalDTM_hasLenGeProg N (List.replicate (max (N + 1) M) false)
        ((N + 3) * t (List.replicate (max (N + 1) M) false).length + (N + 3)) (by omega)
      rw [hev]
      simp [Nat.lt_of_succ_le (le_max_left (N + 1) M)]
    rcases ghsWinner_refutes_infinite_trigger hgap r_star hinf with ⟨x₀, hwin, sr, hrun⟩
    rw [reqCode_encodeReq, decodeProg_encodeProg, reqCoeff_encodeReq] at hrun
    have hle : N ≤ x₀.length := by
      unfold runClocked at hrun
      rcases Option.map_eq_some_iff.mp hrun with ⟨⟨v, s'⟩, hv, hpair⟩
      have hev := evalDTM_hasLenGeProg N x₀ ((N + 3) * t x₀.length + (N + 3)) (by omega)
      rw [hev] at hv
      rcases Option.some.inj hv with ⟨rfl, rfl⟩
      have htb : (Val.ofBool (decide (N < x₀.length))).toBool = true :=
        (Prod.mk.inj hpair).1
      rw [Val.toBool_ofBool] at htb
      exact Nat.le_of_lt (of_decide_eq_true htb)
    refine ⟨x₀, hle, ?_⟩
    unfold ghsLang
    rw [hwin]; dsimp only
    rw [reqOutBit_encodeReq]
  exact ⟨fun N => hside true N,
    fun N => by
      rcases hside false N with ⟨x, hx, hfx⟩
      exact ⟨x, hx, by simp [complLang, hfx]⟩⟩

/-- **Bi-Immunity Theorem (`ghsLang_isBiImmune`):**
Under `TimeHierarchyGap t T`, `ghsLang t T` is `DTIME(t)`-bi-immune: neither `ghsLang t T` nor
its complement contains any infinite `DTIME(t)` subset. -/
theorem ghsLang_isBiImmune {t T : Nat → Nat} (hgap : TimeHierarchyGap t T) :
    IsBiImmuneDTIME t (ghsLang t T) := by
  have ⟨hinfL, hinfC⟩ := ghsLang_and_compl_infinite hgap
  refine ⟨⟨hinfL, ?_⟩, ⟨hinfC, ?_⟩⟩
  · -- Immunity of `ghsLang t T`
    intro S hS hsub
    rcases hS with ⟨M, c, hM⟩
    by_contra hnotfin
    have hinfS : IsInfiniteLang S := (not_isFiniteLang_iff_isInfiniteLang S).mp hnotfin
    set r_star := encodeReq M c false
    have htrig : ∀ N : Nat, ∃ x : Word, N ≤ x.length ∧
        ∃ sr, runClocked (decodeProg (reqCode r_star)) x
          (reqCoeff r_star * t x.length + reqCoeff r_star) = some (true, sr) := by
      intro N
      rcases hinfS N with ⟨x, hx, hSx⟩
      rcases hM x with ⟨sr, hrun⟩
      rw [hSx] at hrun
      refine ⟨x, hx, sr, ?_⟩
      rwa [reqCode_encodeReq, decodeProg_encodeProg, reqCoeff_encodeReq]
    rcases ghsWinner_refutes_infinite_trigger hgap r_star htrig with ⟨x₀, hwin, sr, hrun⟩
    rw [reqCode_encodeReq, decodeProg_encodeProg, reqCoeff_encodeReq] at hrun
    rcases hM x₀ with ⟨sr', hrun'⟩
    rw [hrun] at hrun'
    have hSx₀ : S x₀ = true := (Prod.mk.inj (Option.some.inj hrun')).1.symm
    have hLx₀ : ghsLang t T x₀ = true := hsub x₀ hSx₀
    have hdiag : ghsLang t T x₀ = false := by
      unfold ghsLang; rw [hwin]; dsimp only; rw [reqOutBit_encodeReq]
    rw [hdiag] at hLx₀
    exact Bool.noConfusion hLx₀
  · -- Immunity of `complLang (ghsLang t T)`
    intro S hS hsub
    rcases hS with ⟨M, c, hM⟩
    by_contra hnotfin
    have hinfS : IsInfiniteLang S := (not_isFiniteLang_iff_isInfiniteLang S).mp hnotfin
    set r_star := encodeReq M c true
    have htrig : ∀ N : Nat, ∃ x : Word, N ≤ x.length ∧
        ∃ sr, runClocked (decodeProg (reqCode r_star)) x
          (reqCoeff r_star * t x.length + reqCoeff r_star) = some (true, sr) := by
      intro N
      rcases hinfS N with ⟨x, hx, hSx⟩
      rcases hM x with ⟨sr, hrun⟩
      rw [hSx] at hrun
      refine ⟨x, hx, sr, ?_⟩
      rwa [reqCode_encodeReq, decodeProg_encodeProg, reqCoeff_encodeReq]
    rcases ghsWinner_refutes_infinite_trigger hgap r_star htrig with ⟨x₀, hwin, sr, hrun⟩
    rw [reqCode_encodeReq, decodeProg_encodeProg, reqCoeff_encodeReq] at hrun
    rcases hM x₀ with ⟨sr', hrun'⟩
    rw [hrun] at hrun'
    have hSx₀ : S x₀ = true := (Prod.mk.inj (Option.some.inj hrun')).1.symm
    have hCx₀ : complLang (ghsLang t T) x₀ = true := hsub x₀ hSx₀
    have hdiag : ghsLang t T x₀ = true := by
      unfold ghsLang; rw [hwin]; dsimp only; rw [reqOutBit_encodeReq]
    simp [complLang, hdiag] at hCx₀

/-- **Flagship Theorem 1 (`ghs91_ae_time_hierarchy`):**
*Geske, Huynh, & Seiferas (1991), Main Theorem.*
For any time-constructible `t, T` with `T` monotone, `LinearOrAbove T`, and `TimeHierarchyGap t T`
(`T(n) = ω(t(n) log t(n))`), the explicit diagonal language `L = ghsLang t T` simultaneously
satisfies:
1. `InDTIME T L` (decided in `O(T(n))` steps by `ghsDiagProg tc_t.prog tc_T.prog`);
2. `IsBiImmuneDTIME t L` (`DTIME(t)`-bi-immune);
3. `IsAEHardDTIME t L` (almost-everywhere `DTIME(t)`-hard);
4. `IsWholeDomainCore t L` (whole-domain `DTIME(t)` complexity core);
5. `¬ InIODTIME t L` (not even infinitely-often decidable within `DTIME(t)`);
6. `¬ InDTIME t L` (strictly outside `DTIME(t)`). -/
theorem ghs91_ae_time_hierarchy {t T : Nat → Nat} (tc_t : TimeConstructible t)
    (tc_T : TimeConstructible T) (hTmono : ∀ a b, a ≤ b → T a ≤ T b)
    (hTlin : LinearOrAbove T) (hgap : TimeHierarchyGap t T) :
    InDTIME T (ghsLang t T) ∧
    IsBiImmuneDTIME t (ghsLang t T) ∧
    IsAEHardDTIME t (ghsLang t T) ∧
    IsWholeDomainCore t (ghsLang t T) ∧
    ¬ InIODTIME t (ghsLang t T) ∧
    ¬ InDTIME t (ghsLang t T) := by
  have hinT : InDTIME T (ghsLang t T) := ghsDiagProg_inDTIME tc_t tc_T hTmono hTlin hgap
  have hbi : IsBiImmuneDTIME t (ghsLang t T) := ghsLang_isBiImmune hgap
  have hnotIO : ¬ InIODTIME t (ghsLang t T) :=
    (isBiImmuneDTIME_iff_not_inIODTIME tc_t).mp hbi |>.2.2
  have hdec : DecidableInDTM (ghsLang t T) := by
    rcases hinT with ⟨M, c, hM⟩
    exact ⟨M, fun x => by rcases hM x with ⟨s, hs⟩; exact ⟨c * T x.length + c, s, hs⟩⟩
  have hae : IsAEHardDTIME t (ghsLang t T) :=
    (isBiImmuneDTIME_iff_isAEHardDTIME tc_t hdec hbi.1.1 hbi.2.1).mp hbi
  have hcore : IsWholeDomainCore t (ghsLang t T) :=
    (isWholeDomainCore_iff_isAEHardDTIME t (ghsLang t T)).mpr hae
  have hnotIn : ¬ InDTIME t (ghsLang t T) := by
    intro hIn
    have hfin := hbi.1.2 (ghsLang t T) hIn (fun _ hx => hx)
    exact ((not_isFiniteLang_iff_isInfiniteLang (ghsLang t T)).mpr hbi.1.1) hfin
  exact ⟨hinT, hbi, hae, hcore, hnotIO, hnotIn⟩

/-- **Flagship Theorem 2 (`ghs91_poly_ae_hierarchy_and_bi_immunity`):**
Concrete polynomial, tight polylog, and `E`-vs-`P` corollaries of Geske–Huynh–Seiferas (1991):
1. *Polynomial a.e. hierarchy:* for every `k ≥ 1`, there exists `L ∈ DTIME((n+2)^(k+1))` that is
   `DTIME((n+2)^k)`-bi-immune, almost-everywhere `DTIME((n+2)^k)`-hard, and `∉ i.o.-DTIME((n+2)^k)`;
2. *Tight Hennie–Stearns polylog a.e. hierarchy:* for every `k ≥ 1`, there exists
   `L ∈ DTIME((n+2)^k * (log((n+2)^k + 2) + 1)^2)` that is `DTIME((n+2)^k)`-bi-immune and
   almost-everywhere `DTIME((n+2)^k)`-hard;
3. *`P`-bi-immune and `a.e.-P`-hard set in `E`:* there exists `L ∈ E` that is `P`-bi-immune,
   almost-everywhere `P`-hard, and `∉ P`. -/
theorem ghs91_poly_ae_hierarchy_and_bi_immunity :
    (∀ k : Nat, 1 ≤ k →
      ∃ L : Lang,
        InDTIME (fun n => (n + 2) ^ (k + 1)) L ∧
        IsBiImmuneDTIME (fun n => (n + 2) ^ k) L ∧
        IsAEHardDTIME (fun n => (n + 2) ^ k) L ∧
        ¬ InIODTIME (fun n => (n + 2) ^ k) L) ∧
    (∀ k : Nat, 1 ≤ k →
      ∃ L : Lang,
        InDTIME (fun n => (n + 2) ^ k * (Nat.log 2 ((n + 2) ^ k + 2) + 1) ^ 2) L ∧
        IsBiImmuneDTIME (fun n => (n + 2) ^ k) L ∧
        IsAEHardDTIME (fun n => (n + 2) ^ k) L ∧
        ¬ InIODTIME (fun n => (n + 2) ^ k) L) ∧
    (∃ L : Lang, InE L ∧ IsPBiImmune L ∧ IsAEHardP L ∧ ¬ InP L) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    have hTmono : ∀ a b, a ≤ b → (a + 2) ^ (k + 1) ≤ (b + 2) ^ (k + 1) :=
      fun a b hab => Nat.pow_le_pow_left (by omega) _
    have hTlin : LinearOrAbove (fun n => (n + 2) ^ (k + 1)) :=
      ⟨1, fun n => by
        dsimp only
        have h1 : (n + 2) ^ 1 ≤ (n + 2) ^ (k + 1) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        simp only [pow_one] at h1; omega⟩
    have hmain := ghs91_ae_time_hierarchy (tc_poly k) (tc_poly (k + 1)) hTmono hTlin
      (poly_timeHierarchyGap k hk)
    exact ⟨_, hmain.1, hmain.2.1, hmain.2.2.1, hmain.2.2.2.2.1⟩
  · intro k hk
    have hTmono : ∀ a b, a ≤ b →
        (a + 2) ^ k * (Nat.log 2 ((a + 2) ^ k + 2) + 1) ^ 2 ≤
        (b + 2) ^ k * (Nat.log 2 ((b + 2) ^ k + 2) + 1) ^ 2 := by
      intro a b hab
      have hp : (a + 2) ^ k ≤ (b + 2) ^ k := Nat.pow_le_pow_left (by omega) k
      have hl : Nat.log 2 ((a + 2) ^ k + 2) ≤ Nat.log 2 ((b + 2) ^ k + 2) :=
        Nat.log_mono_right (by omega)
      exact Nat.mul_le_mul hp (Nat.pow_le_pow_left (by omega) 2)
    have hTlin : LinearOrAbove (fun n => (n + 2) ^ k * (Nat.log 2 ((n + 2) ^ k + 2) + 1) ^ 2) :=
      ⟨1, fun n => by
        dsimp only
        have h1 : (n + 2) ^ 1 ≤ (n + 2) ^ k := Nat.pow_le_pow_right (by omega) hk
        have h2 : 1 ≤ (Nat.log 2 ((n + 2) ^ k + 2) + 1) ^ 2 :=
          Nat.one_le_pow _ _ (Nat.succ_pos _)
        have h3 : (n + 2) ^ k ≤ (n + 2) ^ k * (Nat.log 2 ((n + 2) ^ k + 2) + 1) ^ 2 :=
          Nat.le_mul_of_pos_right _ h2
        simp only [pow_one] at h1; omega⟩
    have hmain := ghs91_ae_time_hierarchy (tc_poly k) (tc_tightLogSq k) hTmono hTlin
      (tight_log_sq_timeHierarchyGap k hk)
    exact ⟨_, hmain.1, hmain.2.1, hmain.2.2.1, hmain.2.2.2.2.1⟩
  · -- `E` vs `P`: instantiate with `t(n) = 2^(n/2)` and `T(n) = 2^(n+2)`.
    have hTmono : ∀ a b, a ≤ b → 2 ^ (a + 2) ≤ 2 ^ (b + 2) :=
      fun a b hab => Nat.pow_le_pow_right (by omega) (by omega)
    have hTlin : LinearOrAbove (fun n => 2 ^ (n + 2)) :=
      ⟨1, fun n => by
        dsimp only
        have hp : ∀ m, m < 2 ^ m := by
          intro m; induction m with | zero => decide | succ m ih => rw [Nat.pow_succ]; omega
        have := hp (n + 2); omega⟩
    have hmain := ghs91_ae_time_hierarchy tc_halfExp tc_exp hTmono hTlin halfExp_timeHierarchyGap
    set L := ghsLang (fun n => 2 ^ (n / 2)) (fun n => 2 ^ (n + 2))
    have hinE : InE L := by
      refine ⟨2, ?_⟩
      rcases hmain.1 with ⟨M, c, hM⟩
      refine ⟨M, c, fun x => ?_⟩
      rcases hM x with ⟨s, hs⟩
      have hpow : 2 ^ (x.length + 2) ≤ 2 ^ (2 * x.length + 2) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      refine ⟨s, ?_⟩
      unfold runClocked at hs ⊢
      rcases Option.map_eq_some_iff.mp hs with ⟨⟨v, s'⟩, hv, hpair⟩
      have hv' := evalDTM_mono hv (show c * 2 ^ (x.length + 2) + c ≤
          c * 2 ^ (2 * x.length + 2) + c by
        have hle : 2 ^ (x.length + 2) ≤ 2 ^ (2 * x.length + 2) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        exact Nat.add_le_add_right (Nat.mul_le_mul_left c hle) c)
      rw [hv']; simpa using hpair
    have hP_sub : ∀ (k : Nat) (S : Lang),
        InDTIME (fun n => (n + 2) ^ k) S → InDTIME (fun n => 2 ^ (n / 2)) S := by
      intro k S ⟨M, c, hM⟩
      rcases poly_le_halfExp c k with ⟨c', hc'⟩
      refine ⟨M, c', fun x => ?_⟩
      rcases hM x with ⟨s, hs⟩
      refine ⟨s, ?_⟩
      unfold runClocked at hs ⊢
      rcases Option.map_eq_some_iff.mp hs with ⟨⟨v, s'⟩, hv, hpair⟩
      rw [evalDTM_mono hv (hc' x.length)]; simpa using hpair
    have hPbi : IsPBiImmune L := fun k =>
      ⟨⟨hmain.2.1.1.1, fun S hS hsub => hmain.2.1.1.2 S (hP_sub k S hS) hsub⟩,
       ⟨hmain.2.1.2.1, fun S hS hsub => hmain.2.1.2.2 S (hP_sub k S hS) hsub⟩⟩
    have hPae : IsAEHardP L := by
      intro k M hM c
      rcases two_pow_half_dominates_pow k with ⟨N₁, hN₁⟩
      rcases hmain.2.2.1 M hM c with ⟨N₂, hN₂⟩
      refine ⟨max N₁ N₂, fun x hx => ?_⟩
      have hnone := hN₂ x (le_trans (le_max_right _ _) hx)
      have hle : c * (x.length + 2) ^ k + c ≤ c * 2 ^ (x.length / 2) + c :=
        Nat.add_le_add_right (Nat.mul_le_mul_left c (hN₁ x.length (le_trans (le_max_left _ _) hx))) c
      cases hrun : runClocked M x (c * (x.length + 2) ^ k + c) with
      | none => rfl
      | some p =>
          rcases p with ⟨b, s⟩
          unfold runClocked at hrun hnone
          rcases Option.map_eq_some_iff.mp hrun with ⟨⟨v, s'⟩, hv, _⟩
          have hv' := evalDTM_mono hv hle
          rw [hv'] at hnone
          simp at hnone
    have hnotP : ¬ InP L := by
      rintro ⟨k, hIn⟩
      exact ((not_isFiniteLang_iff_isInfiniteLang L).mpr (hPbi k).1.1)
        ((hPbi k).1.2 L hIn (fun _ hx => hx))
    exact ⟨L, hinE, hPbi, hPae, hnotP⟩

/-- **Flagship Theorem 3 (`ghs91_strong_separation_and_core`):**
*Strong Separation, Complementary Symmetry, Sound-Partial-Decider Finiteness, & Complexity Core.*
Under `tc_t`, `tc_T`, `hTmono`, `hTlin`, and `hgap`:
1. Both `L = ghsLang t T` and `complLang L` belong to `InDTIME T`, are `DTIME(t)`-bi-immune,
   almost-everywhere `DTIME(t)`-hard, and whole-domain `DTIME(t)` complexity cores;
2. Every sound partial `DTIME(t)` decider `M` for `L` decides only **finitely many** inputs within
   `c * t(|x|) + c` steps (and note by `no_total_lang_disagrees_ae_with_all_fast_machines` in
   `GHS91AEComplexTimeModelCore`, no total language can disagree almost everywhere with every total
   `DTIME(t)` language since both `constFalse` and `constTrue` lie in `DTIME(t)`);
3. Whenever `LinearOrAbove t`, every total `S ∈ DTIME(t)` disagrees with `L` on infinitely many
   inputs (`IsInfiniteLang (symmDiffLang L S)`), and every infinite `S ∈ DTIME(t)` intersects both
   `L` and `complLang L` infinitely often (two-sided strong separation). -/
theorem ghs91_strong_separation_and_core {t T : Nat → Nat} (tc_t : TimeConstructible t)
    (tc_T : TimeConstructible T) (hTmono : ∀ a b, a ≤ b → T a ≤ T b)
    (hTlin : LinearOrAbove T) (hgap : TimeHierarchyGap t T) :
    let L := ghsLang t T
    (InDTIME T L ∧ InDTIME T (complLang L)) ∧
    (IsBiImmuneDTIME t L ∧ IsBiImmuneDTIME t (complLang L)) ∧
    (IsAEHardDTIME t L ∧ IsAEHardDTIME t (complLang L)) ∧
    (IsWholeDomainCore t L ∧ IsWholeDomainCore t (complLang L)) ∧
    (∀ (M : DTMProg) (c : Nat), SoundPartialDecider M L t c →
      IsFiniteLang (fun x => (runClocked M x (c * t x.length + c)).isSome)) ∧
    (LinearOrAbove t → ∀ S : Lang, InDTIME t S →
      IsInfiniteLang (symmDiffLang L S) ∧
      (IsInfiniteLang S →
        IsInfiniteLang (fun x => S x && L x) ∧ IsInfiniteLang (fun x => S x && !L x))) := by
  dsimp only
  have hmain := ghs91_ae_time_hierarchy tc_t tc_T hTmono hTlin hgap
  set L := ghsLang t T
  have hcompl_inT : InDTIME T (complLang L) := hmain.1.compl
  have hcompl_bi : IsBiImmuneDTIME t (complLang L) := by
    refine ⟨hmain.2.1.2, ?_⟩
    simpa [complLang_complLang] using hmain.2.1.1
  have hcompl_dec : DecidableInDTM (complLang L) := by
    rcases hcompl_inT with ⟨M, c, hM⟩
    exact ⟨M, fun x => by rcases hM x with ⟨s, hs⟩; exact ⟨c * T x.length + c, s, hs⟩⟩
  have hcompl_ae : IsAEHardDTIME t (complLang L) :=
    (isBiImmuneDTIME_iff_isAEHardDTIME tc_t hcompl_dec
      hcompl_bi.1.1 hcompl_bi.2.1).mp hcompl_bi
  have hcompl_core : IsWholeDomainCore t (complLang L) :=
    (isWholeDomainCore_iff_isAEHardDTIME t (complLang L)).mpr hcompl_ae
  refine ⟨⟨hmain.1, hcompl_inT⟩, ⟨hmain.2.1, hcompl_bi⟩, ⟨hmain.2.2.1, hcompl_ae⟩,
    ⟨hmain.2.2.2.1, hcompl_core⟩, ?_, ?_⟩
  · intro M c hsound
    by_contra hnotfin
    have hinf := (not_isFiniteLang_iff_isInfiniteLang _).mp hnotfin
    exact hmain.2.2.2.2.1 ⟨M, c, hsound, hinf⟩
  · intro htlin S hS
    exact isBiImmuneDTIME_two_sided_disagreement htlin hmain.2.1 hS

end PNP.GHS91AETimeHierarchyTheoremCore
