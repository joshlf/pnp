/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ParityGameUPCoUPAndWitnessing

/-!
# Vöge–Jurdziński Discrete Strategy Improvement for Parity Games (CAV 2000)

This module formalizes the discrete strategy-valuation framework and termination/optimality
theorems of Jens Vöge and Marcin Jurdziński (*CAV* 2000, LNCS 1855, pp. 202–215,
`doi:10.1007/10722167_18`) over the parity-game semantics of `PNP.ParityGameUPCoUPAndWitnessing`:

1. **Section 1 — Distinct-Priority Games & Finite-Orbit Cycle Geometry:**
   - Defines `HasDistinctPrios G`, functional iteration `stepN`, finite pigeonhole repetition
     on `Fin V`, cycle-entry stabilization (`stepN f V x`), cycle maximum extraction, and
     minimality / periodicity invariants.
2. **Section 2 — Discrete Strategy Valuations `(ω, P, d)` & Strict Total Order:**
   - Defines `VJVal P` (`omega : Nat`, `pathSet : Fin (P + 1) → Bool`, `dist : Nat`),
     priority rewards `prioReward`, exact exponential path-set weights `pathSetWeight`,
     and distance scores `distScore`.
   - Proves the `|diff| ≤ 2^k - 1` truncation bound (`pathSetWeightUpTo_abs_le`), injectivity
     (`pathSetWeight_inj`), strict total order laws (`vjLt_irrefl`, `vjLt_trans`,
     `vjLt_trichotomous`), and the key `aboveKey` domination lemma (`vjLe_imp_aboveKey_le`).
3. **Section 3 — Pair Valuation `evalPair` & Universal Monotone-Step Valuation Lemma:**
   - Defines `evalPair G σ τ` via exact cycle-maximum decomposition and proves the one-step
     valuation progression identities (`evalPair_step_zero`, `evalPair_step_succ`).
   - Proves the universal monotone-step lemma `vj_val_le_of_step_le` (and its dual
     `vj_val_le_of_step_le_dual`): if `∀ v, μ (s₁ v) ≤ μ (s₂ v)` on distinct-priority games,
     then `∀ v, μ v ≤ ν v`.
4. **Section 4 — Best Responses, Improvement Policies, Termination, and Optimality:**
   - Proves uniqueness of best-response valuations (`bestOddResponse_val_unique`), existence of
     best Odd responses (`bestOddResponse_exists`) via finite Odd strategy improvement,
     strict monotonic progress without cycling for `SwitchAllStep`, `SingleSwitchStep`, and
     general profitable improvement (`ProfitableEvenStep`, including cycle-shortening steps),
     finite termination, and winning-region soundness into `EvenWinsFrom` and `OddWinsFrom`.

## References

- J. Vöge and M. Jurdziński, *A discrete strategy improvement algorithm for solving parity
  games*, Computer Aided Verification (CAV 2000), LNCS 1855, 202–215 (2000),
  `doi:10.1007/10722167_18`.
-/

set_option autoImplicit false

namespace PNP.VJ00DiscreteStrategyImprovementCore

open PNP.ParityGameUPCoUPAndWitnessing

private theorem vj_ite_pos {α : Sort _} {c : Prop} [Decidable c] (h : c) {a b : α} :
    (if c then a else b) = a := by
  cases ‹Decidable c› with
  | isTrue _ => rfl
  | isFalse hn => exact False.elim (hn h)

private theorem vj_ite_neg {α : Sort _} {c : Prop} [Decidable c] (h : ¬ c) {a b : α} :
    (if c then a else b) = b := by
  cases ‹Decidable c› with
  | isTrue hp => exact False.elim (h hp)
  | isFalse _ => rfl

private theorem vj_find_some {V : Nat} {p : Fin V → Bool} {x : Fin V}
    (h : (List.finRange V).find? p = some x) : p x = true := by
  have aux : ∀ l : List (Fin V), l.find? p = some x → p x = true := by
    intro l
    induction l with
    | nil => intro he; cases he
    | cons a ls ih =>
        intro he
        dsimp only [List.find?] at he
        cases ha : p a with
        | true => rw [ha] at he; injection he with heq; subst heq; exact ha
        | false => rw [ha] at he; exact ih he
  exact aux (List.finRange V) h

private theorem vj_find_none {V : Nat} {p : Fin V → Bool}
    (h : (List.finRange V).find? p = none) (x : Fin V) : p x = false :=
  Bool.eq_false_iff.mpr (List.find?_eq_none.mp h x (List.mem_finRange x))

/-! ## Section 1: Distinct-Priority Parity Games & Finite-Orbit Cycle Geometry -/

/-- A parity game has distinct priorities if no two distinct vertices share the same priority. -/
def HasDistinctPrios {V P : Nat} (G : ParityGame V P) : Prop :=
  ∀ u v : Fin V, (G.prio u).val = (G.prio v).val → u = v

/-- Iterated application of a functional transition map `f : Fin V → Fin V`. -/
def stepN {V : Nat} (f : Fin V → Fin V) : Nat → Fin V → Fin V
  | 0, x => x
  | k + 1, x => f (stepN f k x)

/-- Additive composition law for `stepN`: `stepN f (a + b) x = stepN f a (stepN f b x)`. -/
theorem stepN_add {V : Nat} (f : Fin V → Fin V) :
    ∀ (a b : Nat) (x : Fin V), stepN f (a + b) x = stepN f a (stepN f b x)
  | 0, _, _ => by simp [stepN]
  | a + 1, b, x => by
      rw [Nat.add_right_comm a 1 b, stepN, stepN, stepN_add f a b x]

/-- Commutation between outer and inner step in `stepN`: `stepN f (k + 1) x = stepN f k (f x)`. -/
theorem stepN_succ_inner {V : Nat} (f : Fin V → Fin V) :
    ∀ (k : Nat) (x : Fin V), stepN f (k + 1) x = stepN f k (f x)
  | 0, _ => rfl
  | k + 1, x => by
      dsimp only [stepN]
      rw [← stepN_succ_inner f k x]
      rfl

/-- Filtering preserves `List.Nodup`. -/
private theorem nodup_filter {α : Type _} (p : α → Bool) :
    ∀ {l : List α}, l.Nodup → (l.filter p).Nodup
  | [], _ => List.nodup_nil
  | a :: as, hnd => by
      obtain ⟨ha, has⟩ := List.nodup_cons.mp hnd
      have ih := nodup_filter p has
      dsimp only [List.filter]
      cases p a with
      | false => exact ih
      | true => exact List.nodup_cons.mpr ⟨fun hm => ha (List.mem_filter.mp hm).1, ih⟩

/-- Periodic reduction modulo `p` when `stepN f p c = c` and `0 < p`. -/
theorem stepN_periodic {V : Nat} (f : Fin V → Fin V) {c : Fin V} {p : Nat}
    (hp : stepN f p c = c) : ∀ (q m : Nat), stepN f (q * p + m) c = stepN f m c
  | 0, m => by simp
  | q + 1, m => by
      rw [show (q + 1) * p + m = (q * p + m) + p from by rw [Nat.succ_mul]; omega,
        stepN_add, hp, stepN_periodic f hp q m]

/-- Length bound for duplicate-free lists over `Fin V`. -/
private theorem nodup_fin_len_le {V : Nat} :
    ∀ (l : List (Fin V)), l.Nodup → l.length ≤ V := by
  intro l hnd
  have aux : ∀ (m : Nat) (xs : List (Fin V)), xs.Nodup → (∀ x ∈ xs, x.val < m) →
      xs.length ≤ m := by
    intro m
    induction m with
    | zero =>
        intro xs _ hlt
        cases xs with
        | nil => exact Nat.le_refl 0
        | cons a _ => exact False.elim (Nat.not_lt_zero a.val (hlt a List.mem_cons_self))
    | succ m ih =>
        intro xs hnd' hlt
        by_cases hmem : ∃ x ∈ xs, x.val = m
        · obtain ⟨x₀, hx₀Mem, hx₀Val⟩ := hmem
          let xs' := xs.filter (fun y => decide (y.val ≠ m))
          have hndSub : xs'.Nodup := nodup_filter _ hnd'
          have hltSub : ∀ y ∈ xs', y.val < m := by
            intro y hy
            obtain ⟨hyXs, hyNe⟩ := List.mem_filter.mp hy
            have hyLt := hlt y hyXs
            have hyNe' := of_decide_eq_true hyNe
            omega
          have hleSub := ih xs' hndSub hltSub
          have hSplit : xs.length ≤ xs'.length + 1 := by
            clear ih hndSub hltSub hleSub
            have hAux : ∀ ys : List (Fin V), ys.Nodup → (∀ y ∈ ys, y.val ≤ m) →
                x₀ ∈ ys → ys.length ≤ (ys.filter (fun y => decide (y.val ≠ m))).length + 1 := by
              intro ys hny hle hyx
              induction ys with
              | nil => cases hyx
              | cons a as iha =>
                  obtain ⟨haNot, hasNd⟩ := List.nodup_cons.mp hny
                  have hleA := hle a List.mem_cons_self
                  have hleAs : ∀ y ∈ as, y.val ≤ m := fun y hy =>
                    hle y (List.mem_cons_of_mem a hy)
                  rcases List.mem_cons.mp hyx with rfl | hrest
                  · have hf : decide (x₀.val ≠ m) = false := decide_eq_false (by omega)
                    have heq : as.filter (fun y => decide (y.val ≠ m)) = as := by
                      apply List.filter_eq_self.mpr
                      intro y hy
                      have hne : y ≠ x₀ := fun h => haNot (h ▸ hy)
                      exact decide_eq_true (fun hval => hne (Fin.ext (by omega)))
                    rw [List.filter_cons, hf, vj_ite_neg Bool.false_ne_true, heq,
                      List.length_cons]
                    exact Nat.le_refl _
                  · have hsub := iha hasNd hleAs hrest
                    by_cases haEq : a.val = m
                    · have : a = x₀ := Fin.ext (by omega)
                      subst this
                      exact False.elim (haNot hrest)
                    · have ht : decide (a.val ≠ m) = true := decide_eq_true haEq
                      rw [List.filter_cons, ht, vj_ite_pos rfl, List.length_cons,
                        List.length_cons]
                      omega
            exact hAux xs hnd' (fun y hy => Nat.le_of_lt_succ (hlt y hy)) hx₀Mem
          omega
        · refine Nat.le_trans (ih xs hnd' (fun y hy => by
            have hyLt := hlt y hy
            have hyNe : y.val ≠ m := fun h => hmem ⟨y, hy, h⟩
            omega)) (Nat.le_succ m)
  exact aux V l hnd (fun x _ => x.isLt)

/-- Every finite orbit `stepN f k x` repeats at some indices `i < j ≤ V`. -/
theorem stepN_repeats {V : Nat} (f : Fin V → Fin V) (x : Fin V) :
    ∃ i j : Nat, i < j ∧ j ≤ V ∧ stepN f i x = stepN f j x := by
  let trace := (List.range (V + 1)).map (fun k => stepN f k x)
  have hlen : trace.length = V + 1 := by simp [trace]
  have hnotNd : ¬ trace.Nodup := fun hnd => by
    have hle := nodup_fin_len_le trace hnd
    omega
  have hex : ∀ l : List (Fin V), ¬ l.Nodup →
      ∃ i j : Nat, i < j ∧ j < l.length ∧
        ∀ (hi : i < l.length) (hj : j < l.length), l[i] = l[j] := by
    intro l
    induction l with
    | nil => intro hn; exact False.elim (hn List.nodup_nil)
    | cons a ls ih =>
        intro hn
        by_cases ha : a ∈ ls
        · obtain ⟨j, hj, hjEq⟩ := List.mem_iff_getElem.mp ha
          refine ⟨0, j + 1, Nat.zero_lt_succ j, Nat.succ_lt_succ hj, fun _ _ => ?_⟩
          exact hjEq.symm
        · have hlsNot : ¬ ls.Nodup := fun hnd => hn (List.nodup_cons.mpr ⟨ha, hnd⟩)
          obtain ⟨i, j, hij, hjLt, heq⟩ := ih hlsNot
          refine ⟨i + 1, j + 1, Nat.succ_lt_succ hij, Nat.succ_lt_succ hjLt, fun _ _ => ?_⟩
          exact heq (by omega) (by omega)
  obtain ⟨i, j, hij, hjLt, heq⟩ := hex trace hnotNd
  refine ⟨i, j, hij, by omega, ?_⟩
  have hiLt : i < (List.range (V + 1)).length := by rw [List.length_range]; omega
  have hjLt' : j < (List.range (V + 1)).length := by rw [List.length_range]; omega
  have h1 := heq (by rw [hlen]; omega) (by rw [hlen]; omega)
  dsimp only [trace] at h1
  simp only [List.getElem_map, List.getElem_range] at h1
  exact h1

/-- After `V` steps, `stepN f V x` lies on a closed cycle of length `1 ≤ p ≤ V`. -/
theorem stepN_V_on_cycle {V : Nat} (f : Fin V → Fin V) (x : Fin V) :
    ∃ p : Nat, 1 ≤ p ∧ p ≤ V ∧ stepN f p (stepN f V x) = stepN f V x := by
  obtain ⟨i, j, hij, hjV, hrep⟩ := stepN_repeats f x
  refine ⟨j - i, by omega, by omega, ?_⟩
  have h1 : V = (V - i) + i := by omega
  have h2 : (j - i) + V = (V - i) + j := by omega
  rw [← stepN_add, h2, stepN_add, ← hrep, ← stepN_add, ← h1]

/-- Minimal-index specification for `find?` on shifted ranges `(List.range n).map (· + a)`. -/
private theorem range_map_add_find?_spec :
    ∀ (n a : Nat) (p : Nat → Bool) (m : Nat),
      ((List.range n).map (· + a)).find? p = some m →
      a ≤ m ∧ m < a + n ∧ p m = true ∧ ∀ k : Nat, a ≤ k → k < m → p k = false
  | 0, _, _, _, h => by simp at h
  | n + 1, a, p, m, h => by
      have hmap : (List.range (n + 1)).map (· + a) =
          a :: (List.range n).map (· + (a + 1)) := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map, Nat.zero_add]
        congr 1
        exact List.map_congr_left (fun x _ => by dsimp only [Function.comp]; omega)
      rw [hmap] at h
      dsimp only [List.find?] at h
      cases ha : p a with
      | true =>
          rw [ha] at h; injection h with heq; subst heq
          exact ⟨Nat.le_refl _, by omega, ha, fun k h1 h2 => by omega⟩
      | false =>
          rw [ha] at h
          obtain ⟨h1, h2, h3, h4⟩ := range_map_add_find?_spec n (a + 1) p m h
          refine ⟨by omega, by omega, h3, fun k hk1 hk2 => ?_⟩
          by_cases hka : k = a
          · rw [hka]; exact ha
          · exact h4 k (by omega) hk2

/-- Minimal-index specification for `find?` on `List.range n`. -/
private theorem range_find?_spec {n : Nat} {p : Nat → Bool} {m : Nat}
    (h : (List.range n).find? p = some m) :
    m < n ∧ p m = true ∧ ∀ k : Nat, k < m → p k = false := by
  have hmap : ∀ k : Nat, (List.range k).map (· + 0) = List.range k := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => rw [List.range_succ, List.map_append, ih]; simp
  rw [← hmap n] at h
  obtain ⟨_, h2, h3, h4⟩ := range_map_add_find?_spec n 0 p m h
  exact ⟨by omega, h3, fun k hk => h4 k (Nat.zero_le _) hk⟩

/-- First strictly positive return period `1 ≤ p ≤ V` of a periodic vertex `c` under `f`. -/
def firstReturnPeriod {V : Nat} (f : Fin V → Fin V) (c : Fin V) : Nat :=
  match (List.range V).find? (fun m => decide (stepN f (m + 1) c = c)) with
  | some m => m + 1
  | none => V + 1

/-- If `stepN f p c = c` with `1 ≤ p ≤ V`, then `firstReturnPeriod f c` is the minimal
positive period `1 ≤ L ≤ V` returning to `c`. -/
theorem firstReturnPeriod_spec {V : Nat} (f : Fin V → Fin V) {c : Fin V}
    (hcyc : ∃ p : Nat, 1 ≤ p ∧ p ≤ V ∧ stepN f p c = c) :
    let L := firstReturnPeriod f c
    1 ≤ L ∧ L ≤ V ∧ stepN f L c = c ∧ ∀ k : Nat, 1 ≤ k → k < L → stepN f k c ≠ c := by
  obtain ⟨p, hp1, hpV, hpEq⟩ := hcyc
  dsimp only [firstReturnPeriod]
  cases hf : (List.range V).find? (fun m => decide (stepN f (m + 1) c = c)) with
  | none =>
      have hm : p - 1 ∈ List.range V := List.mem_range.mpr (by omega)
      have hff := Bool.eq_false_iff.mpr (List.find?_eq_none.mp hf (p - 1) hm)
      have hbad : stepN f (p - 1 + 1) c = c := by rw [Nat.sub_add_cancel hp1]; exact hpEq
      rw [decide_eq_true hbad] at hff
      cases hff
  | some m =>
      dsimp only
      obtain ⟨hmLt, hpm, hmin⟩ := range_find?_spec hf
      refine ⟨by omega, by omega, of_decide_eq_true hpm, fun k hk1 hkLt hkeq => ?_⟩
      have hkm : k - 1 < m := by omega
      have hfFalse := hmin (k - 1) hkm
      have hk' : stepN f (k - 1 + 1) c = c := by rw [Nat.sub_add_cancel hk1]; exact hkeq
      rw [decide_eq_true hk'] at hfFalse
      cases hfFalse

/-- Cycle length along `f` starting from `x` (`firstReturnPeriod f (stepN f V x)`). -/
def cycPeriod {V : Nat} (f : Fin V → Fin V) (x : Fin V) : Nat :=
  firstReturnPeriod f (stepN f V x)

/-- Specification of `cycPeriod f x`: `1 ≤ L ≤ V` and minimal positive return period of `stepN f V x`. -/
theorem cycPeriod_spec {V : Nat} (f : Fin V → Fin V) (x : Fin V) :
    let L := cycPeriod f x
    1 ≤ L ∧ L ≤ V ∧
    stepN f L (stepN f V x) = stepN f V x ∧
    ∀ k : Nat, 1 ≤ k → k < L → stepN f k (stepN f V x) ≠ stepN f V x :=
  firstReturnPeriod_spec f (stepN_V_on_cycle f x)

/-- List of vertices lying on the unique closed cycle reached from `x` under `f`. -/
def cycList {V : Nat} (f : Fin V → Fin V) (x : Fin V) : List (Fin V) :=
  (List.range (cycPeriod f x)).map (fun k => stepN f k (stepN f V x))

/-- `cycList f x` is non-empty for every `x : Fin V`. -/
theorem cycList_ne_nil {V : Nat} (f : Fin V → Fin V) (x : Fin V) :
    cycList f x ≠ [] := by
  dsimp only [cycList]
  have h1 := (cycPeriod_spec f x).1
  intro hnil
  have hlen := congrArg List.length hnil
  simp only [List.length_map, List.length_range, List.length_nil] at hlen
  omega

/-- Every vertex in `cycList f x` steps inside `cycList f x`. -/
theorem step_mem_cycList {V : Nat} (f : Fin V → Fin V) (x : Fin V) {u : Fin V}
    (hu : u ∈ cycList f x) : f u ∈ cycList f x := by
  dsimp only [cycList] at hu ⊢
  obtain ⟨k, hkMem, rfl⟩ := List.mem_map.mp hu
  have hkLt := List.mem_range.mp hkMem
  have hspec := cycPeriod_spec f x
  by_cases hlast : k + 1 < cycPeriod f x
  · exact List.mem_map.mpr ⟨k + 1, List.mem_range.mpr hlast, rfl⟩
  · have hkEq : k + 1 = cycPeriod f x := by omega
    refine List.mem_map.mpr ⟨0, List.mem_range.mpr hspec.1, ?_⟩
    show stepN f 0 (stepN f V x) = f (stepN f k (stepN f V x))
    rw [← hkEq] at hspec
    exact hspec.2.2.1.symm

/-- `cycPeriod` is invariant along `f`: `cycPeriod f (f x) = cycPeriod f x`. -/
theorem cycPeriod_step {V : Nat} (f : Fin V → Fin V) (x : Fin V) :
    cycPeriod f (f x) = cycPeriod f x := by
  have h1 := cycPeriod_spec f x
  have h2 := cycPeriod_spec f (f x)
  have hV : stepN f V (f x) = f (stepN f V x) := by
    rw [← stepN_succ_inner]; rfl
  have hper2 : stepN f (cycPeriod f x) (stepN f V (f x)) = stepN f V (f x) := by
    rw [hV, ← stepN_succ_inner]
    change f (stepN f (cycPeriod f x) (stepN f V x)) = f (stepN f V x)
    rw [h1.2.2.1]
  have hle1 : cycPeriod f (f x) ≤ cycPeriod f x := by
    by_cases hlt : cycPeriod f x < cycPeriod f (f x)
    · exact False.elim (h2.2.2.2 (cycPeriod f x) h1.1 hlt hper2)
    · omega
  have hper1 : stepN f (cycPeriod f (f x)) (stepN f V x) = stepN f V x := by
    have hs := h2.2.2.1
    rw [hV, ← stepN_succ_inner] at hs
    have hap := congrArg (stepN f (cycPeriod f x - 1)) hs
    have hL : stepN f (cycPeriod f x - 1) (stepN f (cycPeriod f (f x) + 1) (stepN f V x)) =
        stepN f (cycPeriod f (f x)) (stepN f (cycPeriod f x) (stepN f V x)) := by
      rw [← stepN_add, show (cycPeriod f x - 1) + (cycPeriod f (f x) + 1) =
        cycPeriod f (f x) + cycPeriod f x by omega, stepN_add]
    have hR : stepN f (cycPeriod f x - 1) (f (stepN f V x)) = stepN f V x := by
      rw [← stepN_succ_inner, show (cycPeriod f x - 1) + 1 = cycPeriod f x by omega]
      exact h1.2.2.1
    rw [hL, h1.2.2.1, hR] at hap
    exact hap
  have hle2 : cycPeriod f x ≤ cycPeriod f (f x) := by
    by_cases hlt : cycPeriod f (f x) < cycPeriod f x
    · exact False.elim (h1.2.2.2 (cycPeriod f (f x)) h2.1 hlt hper1)
    · omega
  omega

/-- Vertices in `cycList f (f x)` have exact same membership as `cycList f x`. -/
theorem mem_cycList_step_iff {V : Nat} (f : Fin V → Fin V) (x u : Fin V) :
    u ∈ cycList f (f x) ↔ u ∈ cycList f x := by
  have h1 := cycPeriod_spec f x
  have h2 := cycPeriod_spec f (f x)
  have hP := cycPeriod_step f x
  have hV : stepN f V (f x) = f (stepN f V x) := by rw [← stepN_succ_inner]; rfl
  constructor
  · intro hu
    dsimp only [cycList] at hu
    obtain ⟨k, hkMem, rfl⟩ := List.mem_map.mp hu
    rw [hV, ← stepN_succ_inner]
    change stepN f (k + 1) (stepN f V x) ∈ cycList f x
    exact step_mem_cycList f x (List.mem_map.mpr
      ⟨k, List.mem_range.mpr (by rw [← hP]; exact List.mem_range.mp hkMem), rfl⟩)
  · intro hu
    dsimp only [cycList] at hu ⊢
    obtain ⟨k, hkMem, rfl⟩ := List.mem_map.mp hu
    have hkLt := List.mem_range.mp hkMem
    cases k with
    | zero =>
        refine List.mem_map.mpr ⟨cycPeriod f x - 1,
          List.mem_range.mpr (by rw [hP]; omega), ?_⟩
        rw [hV, ← stepN_succ_inner]
        show stepN f ((cycPeriod f x - 1) + 1) (stepN f V x) = stepN f 0 (stepN f V x)
        rw [Nat.sub_add_cancel h1.1]; exact h1.2.2.1
    | succ k' =>
        refine List.mem_map.mpr ⟨k', List.mem_range.mpr (by rw [hP]; omega), ?_⟩
        rw [hV, ← stepN_succ_inner]

/-- Auxiliary folder selecting a vertex with maximum priority from a list. -/
def maxPrioVertex {V P : Nat} (G : ParityGame V P) : List (Fin V) → Fin V → Fin V
  | [], best => best
  | u :: us, best =>
      let best' := if (G.prio best).val < (G.prio u).val then u else best
      maxPrioVertex G us best'

/-- Specification of `maxPrioVertex`: stays inside `acc :: l` and attains max priority. -/
private theorem maxPrioVertex_spec {V P : Nat} (G : ParityGame V P) :
    ∀ (l : List (Fin V)) (acc : Fin V),
      let z := maxPrioVertex G l acc
      (z = acc ∨ z ∈ l) ∧ (G.prio acc).val ≤ (G.prio z).val ∧
      ∀ u ∈ l, (G.prio u).val ≤ (G.prio z).val
  | [], acc => ⟨Or.inl rfl, Nat.le_refl _, fun _ h => by cases h⟩
  | u :: us, acc => by
      dsimp only [maxPrioVertex]
      let best' := if (G.prio acc).val < (G.prio u).val then u else acc
      obtain ⟨hzIn, hzBest, hzUs⟩ := maxPrioVertex_spec G us best'
      have hbIn : best' = acc ∨ best' ∈ u :: us := by
        by_cases hlt : (G.prio acc).val < (G.prio u).val
        · have hb : best' = u := vj_ite_pos hlt
          rw [hb]; exact Or.inr List.mem_cons_self
        · have hb : best' = acc := vj_ite_neg hlt
          rw [hb]; exact Or.inl rfl
      have haccLe : (G.prio acc).val ≤ (G.prio best').val := by
        by_cases hlt : (G.prio acc).val < (G.prio u).val
        · rw [show best' = u from vj_ite_pos hlt]; exact Nat.le_of_lt hlt
        · rw [show best' = acc from vj_ite_neg hlt]; exact Nat.le_refl _
      have huLe : (G.prio u).val ≤ (G.prio best').val := by
        by_cases hlt : (G.prio acc).val < (G.prio u).val
        · rw [show best' = u from vj_ite_pos hlt]; exact Nat.le_refl _
        · rw [show best' = acc from vj_ite_neg hlt]; omega
      refine ⟨?_, Nat.le_trans haccLe hzBest, fun v hv => ?_⟩
      · rcases hzIn with h | h
        · rw [h]; exact hbIn
        · exact Or.inr (List.mem_cons_of_mem u h)
      · rcases List.mem_cons.mp hv with rfl | hrest
        · exact Nat.le_trans huLe hzBest
        · exact hzUs v hrest

/-- Maximum-priority vertex on the closed cycle reached from `x` under `f`. -/
def cycMax {V P : Nat} (G : ParityGame V P) (f : Fin V → Fin V) (x : Fin V) : Fin V :=
  maxPrioVertex G (cycList f x) (stepN f V x)

/-- Specification of `cycMax`: `cycMax G f x ∈ cycList f x` and dominates all cycle priorities. -/
theorem cycMax_spec {V P : Nat} (G : ParityGame V P) (f : Fin V → Fin V) (x : Fin V) :
    let c := cycMax G f x
    c ∈ cycList f x ∧ ∀ u ∈ cycList f x, (G.prio u).val ≤ (G.prio c).val := by
  dsimp only [cycMax]
  obtain ⟨hcIn, _, hle⟩ := maxPrioVertex_spec G (cycList f x) (stepN f V x)
  have hmem : stepN f V x ∈ cycList f x := by
    dsimp only [cycList]
    exact List.mem_map.mpr ⟨0, List.mem_range.mpr (cycPeriod_spec f x).1, rfl⟩
  refine ⟨?_, hle⟩
  rcases hcIn with h | h
  · rw [h]; exact hmem
  · exact h

/-- In a distinct-priority game, `cycMax G f` is invariant along `f`. -/
theorem cycMax_step {V P : Nat} {G : ParityGame V P} (hdist : HasDistinctPrios G)
    (f : Fin V → Fin V) (x : Fin V) :
    cycMax G f (f x) = cycMax G f x := by
  have hc1 := cycMax_spec G f x
  have hc2 := cycMax_spec G f (f x)
  have hc1' : cycMax G f x ∈ cycList f (f x) := (mem_cycList_step_iff f x _).mpr hc1.1
  have hc2' : cycMax G f (f x) ∈ cycList f x := (mem_cycList_step_iff f x _).mp hc2.1
  have hle1 := hc2.2 _ hc1'
  have hle2 := hc1.2 _ hc2'
  exact hdist _ _ (by omega)

/-- Any vertex `u ∈ cycList f x` has the same `cycList` membership as `x` and same `cycMax`. -/
theorem cycMax_on_cycle {V P : Nat} {G : ParityGame V P} (hdist : HasDistinctPrios G)
    (f : Fin V → Fin V) {x u : Fin V} (hu : u ∈ cycList f x) :
    cycMax G f u = cycMax G f x := by
  have stepN_cyc : ∀ m : Nat, cycMax G f (stepN f m x) = cycMax G f x := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [stepN, cycMax_step hdist, ih]
  dsimp only [cycList] at hu
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hu
  rw [← stepN_add]
  exact stepN_cyc (k + V)

/-- Idempotence of `cycMax` on distinct-priority games: `cycMax G f (cycMax G f x) = cycMax G f x`. -/
theorem cycMax_idem {V P : Nat} {G : ParityGame V P} (hdist : HasDistinctPrios G)
    (f : Fin V → Fin V) (x : Fin V) :
    cycMax G f (cycMax G f x) = cycMax G f x :=
  cycMax_on_cycle hdist f (cycMax_spec G f x).1

/-- Every vertex in `cycList f x` stays in `cycList f x` after any number of steps. -/
theorem stepN_mem_cycList {V : Nat} (f : Fin V → Fin V) (x : Fin V) {u : Fin V}
    (hu : u ∈ cycList f x) : ∀ k : Nat, stepN f k u ∈ cycList f x := by
  intro k
  induction k with
  | zero => exact hu
  | succ k ih => exact step_mem_cycList f x ih

/-- First step index `0 ≤ k ≤ 2 * V` at which `stepN f k x = c`. -/
def firstHitDist {V : Nat} (f : Fin V → Fin V) (x c : Fin V) : Nat :=
  match (List.range (2 * V + 1)).find? (fun k => decide (stepN f k x = c)) with
  | some k => k
  | none => 2 * V + 1

/-- Existence and minimality of `firstHitDist f x (cycMax G f x)`. -/
theorem firstHitDist_spec {V P : Nat} (G : ParityGame V P) (f : Fin V → Fin V) (x : Fin V) :
    let c := cycMax G f x
    let d := firstHitDist f x c
    d ≤ 2 * V ∧ stepN f d x = c ∧ ∀ k : Nat, k < d → stepN f k x ≠ c := by
  dsimp only [firstHitDist]
  have hcMem := (cycMax_spec G f x).1
  dsimp only [cycList] at hcMem
  obtain ⟨k₀, hk₀Mem, hk₀Eq⟩ := List.mem_map.mp hcMem
  have hk₀Lt : k₀ < cycPeriod f x := List.mem_range.mp hk₀Mem
  have hLV := (cycPeriod_spec f x).2.1
  have hreach : stepN f (k₀ + V) x = cycMax G f x := by
    rw [stepN_add]; exact hk₀Eq
  cases hf : (List.range (2 * V + 1)).find?
      (fun k => decide (stepN f k x = cycMax G f x)) with
  | none =>
      have hm : k₀ + V ∈ List.range (2 * V + 1) := List.mem_range.mpr (by omega)
      have hff := Bool.eq_false_iff.mpr (List.find?_eq_none.mp hf (k₀ + V) hm)
      rw [decide_eq_true hreach] at hff
      cases hff
  | some d =>
      dsimp only
      obtain ⟨hdLt, hdP, hdMin⟩ := range_find?_spec hf
      refine ⟨by omega, of_decide_eq_true hdP, fun k hk hkeq => ?_⟩
      have hff := hdMin k hk
      rw [decide_eq_true hkeq] at hff
      cases hff

/-- One-step recurrence for `firstHitDist` when `x ≠ cycMax G f x`. -/
theorem firstHitDist_step {V P : Nat} {G : ParityGame V P} (hdist : HasDistinctPrios G)
    (f : Fin V → Fin V) {x : Fin V} (hne : x ≠ cycMax G f x) :
    firstHitDist f x (cycMax G f x) = firstHitDist f (f x) (cycMax G f (f x)) + 1 := by
  have hd1 := firstHitDist_spec G f x
  have hd2 := firstHitDist_spec G f (f x)
  have hcEq := cycMax_step hdist f x
  have hd1Pos : 1 ≤ firstHitDist f x (cycMax G f x) := by
    by_cases hz : firstHitDist f x (cycMax G f x) = 0
    · have h0 := hd1.2.1; rw [hz, stepN] at h0; exact False.elim (hne h0)
    · omega
  have hstep1 : stepN f (firstHitDist f x (cycMax G f x) - 1) (f x) = cycMax G f (f x) := by
    rw [hcEq, ← stepN_succ_inner, show (firstHitDist f x (cycMax G f x) - 1) + 1 =
      firstHitDist f x (cycMax G f x) by omega]
    exact hd1.2.1
  have hle1 : firstHitDist f (f x) (cycMax G f (f x)) ≤
      firstHitDist f x (cycMax G f x) - 1 := by
    by_cases hlt : firstHitDist f x (cycMax G f x) - 1 <
        firstHitDist f (f x) (cycMax G f (f x))
    · exact False.elim (hd2.2.2 _ hlt hstep1)
    · omega
  have hstep2 : stepN f (firstHitDist f (f x) (cycMax G f (f x)) + 1) x = cycMax G f x := by
    rw [stepN_succ_inner, ← hcEq]; exact hd2.2.1
  have hle2 : firstHitDist f x (cycMax G f x) ≤
      firstHitDist f (f x) (cycMax G f (f x)) + 1 := by
    by_cases hlt : firstHitDist f (f x) (cycMax G f (f x)) + 1 <
        firstHitDist f x (cycMax G f x)
    · exact False.elim (hd1.2.2 _ hlt hstep2)
    · omega
  omega

/-- On `x = cycMax G f x`, `firstHitDist f x (cycMax G f x) = 0`. -/
theorem firstHitDist_self {V : Nat} (f : Fin V → Fin V) (c : Fin V) :
    firstHitDist f c c = 0 := by
  dsimp only [firstHitDist]
  have h0 : ∃ m, (List.range (2 * V + 1)).find? (fun k => decide (stepN f k c = c)) = some m := by
    cases hf : (List.range (2 * V + 1)).find? (fun k => decide (stepN f k c = c)) with
    | some m => exact ⟨m, rfl⟩
    | none =>
        have hbad := List.find?_eq_none.mp hf 0 (List.mem_range.mpr (by omega))
        simp [stepN] at hbad
  obtain ⟨m, hm⟩ := h0
  rw [hm]
  obtain ⟨_, _, hmin⟩ := range_find?_spec hm
  by_cases hm0 : m = 0
  · exact hm0
  · have := hmin 0 (by omega); simp [stepN] at this

/-- No vertex `x ≠ cycMax G f x` repeats along its stem before reaching `cycMax`. -/
theorem no_repeat_before_cycMax {V P : Nat} {G : ParityGame V P} (hdist : HasDistinctPrios G)
    (f : Fin V → Fin V) {x : Fin V} (hne : x ≠ cycMax G f x) :
    ∀ j : Nat, j < firstHitDist f (f x) (cycMax G f (f x)) → stepN f j (f x) ≠ x := by
  intro j hj hrep
  have hcEq := cycMax_step hdist f x
  have hstep : stepN f (j + 1) x = x := by rw [stepN_succ_inner]; exact hrep
  have hd := firstHitDist_spec G f x
  let d := firstHitDist f x (cycMax G f x)
  have hdEq : d = firstHitDist f (f x) (cycMax G f (f x)) + 1 := firstHitDist_step hdist f hne
  have hpos : 0 < j + 1 := Nat.zero_lt_succ j
  have hdiv : (d / (j + 1)) * (j + 1) + d % (j + 1) = d := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod d (j + 1)
  have hmodReach : stepN f (d % (j + 1)) x = cycMax G f x := by
    rw [← stepN_periodic f hstep (d / (j + 1)) (d % (j + 1)), hdiv]
    exact hd.2.1
  have hmodLt : d % (j + 1) < d := Nat.lt_of_lt_of_le (Nat.mod_lt d hpos) (by omega)
  exact hd.2.2 (d % (j + 1)) hmodLt hmodReach

/-! ## Section 2: Discrete Strategy Valuations `(ω, P, d)` & Strict Total Order -/

/-- Discrete Vöge–Jurdziński valuation triple `(ω, P, d)` over priority bound `P`. -/
structure VJVal (P : Nat) where
  -- Cycle maximum priority `ω`.
  omega : Nat
  -- Set of priorities strictly above `ω` visited before entering the cycle maximum.
  pathSet : Fin (P + 1) → Bool
  -- Distance (number of edges) from the vertex to the first occurrence of the cycle maximum.
  dist : Nat

/-- Signed priority reward for Even (`+ω` if even, `-ω` if odd). -/
def prioReward (w : Nat) : Int :=
  if w % 2 == 0 then (w : Int) else -(w : Int)

/-- Injectivity of `prioReward`. -/
theorem prioReward_inj {a b : Nat} (h : prioReward a = prioReward b) : a = b := by
  dsimp only [prioReward] at h
  by_cases ha : a % 2 = 0 <;> by_cases hb : b % 2 = 0
  · simp [ha, hb] at h; omega
  · simp [ha, hb] at h; omega
  · simp [ha, hb] at h; omega
  · simp [ha, hb] at h; omega

/-- Signed exponential weight of a single priority `r`: `+2^r` if even, `-2^r` if odd. -/
def signedPrioWeight (r : Nat) : Int :=
  if r % 2 == 0 then ((2 ^ r : Nat) : Int) else -((2 ^ r : Nat) : Int)

/-- `signedPrioWeight r` is strictly non-zero for every `r`. -/
theorem signedPrioWeight_ne_zero (r : Nat) : signedPrioWeight r ≠ 0 := by
  dsimp only [signedPrioWeight]
  have hpos : 0 < 2 ^ r := Nat.one_le_pow r 2 (by omega)
  split <;> omega

/-- Contribution of priority bit `k` to a path-set indicator `S : Fin (P + 1) → Bool`. -/
def bitTerm (P k : Nat) (S : Fin (P + 1) → Bool) : Int :=
  if h : k < P + 1 then (if S ⟨k, h⟩ then signedPrioWeight k else 0) else 0

/-- Partial sum of signed path-set weights over priorities `r < k`. -/
def pathSetWeightUpTo (P : Nat) : Nat → (Fin (P + 1) → Bool) → Int
  | 0, _ => 0
  | k + 1, S => pathSetWeightUpTo P k S + bitTerm P k S

/-- Total exact exponential weight of a priority path-set `S : Fin (P + 1) → Bool`. -/
def pathSetWeight {P : Nat} (S : Fin (P + 1) → Bool) : Int :=
  pathSetWeightUpTo P (P + 1) S

/-- Simplification helper for `bitTerm` when `k < P + 1`. -/
private theorem bitTerm_eq_pos {P k : Nat} (hk : k < P + 1) (S : Fin (P + 1) → Bool) :
    bitTerm P k S = if S ⟨k, hk⟩ then signedPrioWeight k else 0 := by
  dsimp only [bitTerm]; split; rfl; contradiction

/-- Simplification helper for `bitTerm` when `¬ k < P + 1`. -/
private theorem bitTerm_eq_neg {P k : Nat} (hk : ¬ k < P + 1) (S : Fin (P + 1) → Bool) :
    bitTerm P k S = 0 := by
  dsimp only [bitTerm]; split; contradiction; rfl

/-- Zero helper for `bitTerm` when `S ⟨k, hk⟩ = false`. -/
private theorem bitTerm_false {P k : Nat} {S : Fin (P + 1) → Bool}
    (h : ∀ hk : k < P + 1, S ⟨k, hk⟩ = false) : bitTerm P k S = 0 := by
  by_cases hk : k < P + 1
  · rw [bitTerm_eq_pos hk S, h hk]; rfl
  · exact bitTerm_eq_neg hk S

/-- Value helper for `bitTerm` when `S ⟨k, hk⟩ = true`. -/
private theorem bitTerm_true {P k : Nat} (hk : k < P + 1) {S : Fin (P + 1) → Bool}
    (ht : S ⟨k, hk⟩ = true) : bitTerm P k S = signedPrioWeight k := by
  rw [bitTerm_eq_pos hk S, ht]; rfl

/-- Congruence helper for `bitTerm`. -/
private theorem bitTerm_congr {P k : Nat} {S₁ S₂ : Fin (P + 1) → Bool}
    (h : ∀ hk : k < P + 1, S₁ ⟨k, hk⟩ = S₂ ⟨k, hk⟩) : bitTerm P k S₁ = bitTerm P k S₂ := by
  by_cases hk : k < P + 1
  · rw [bitTerm_eq_pos hk S₁, bitTerm_eq_pos hk S₂, h hk]
  · rw [bitTerm_eq_neg hk S₁, bitTerm_eq_neg hk S₂]

/-- Per-bit difference bound: `bitTerm P k S₂ - bitTerm P k S₁ ≤ 2^k`. -/
private theorem bitTerm_diff_le (P k : Nat) (S₁ S₂ : Fin (P + 1) → Bool) :
    bitTerm P k S₂ - bitTerm P k S₁ ≤ ((2 ^ k : Nat) : Int) := by
  have hpow : (0 : Int) ≤ ((2 ^ k : Nat) : Int) := Int.natCast_nonneg _
  by_cases h : k < P + 1
  · have hstep : ∀ S : Fin (P + 1) → Bool,
        (k % 2 = 0 → 0 ≤ bitTerm P k S ∧ bitTerm P k S ≤ ((2 ^ k : Nat) : Int)) ∧
        (k % 2 ≠ 0 → -((2 ^ k : Nat) : Int) ≤ bitTerm P k S ∧ bitTerm P k S ≤ 0) := by
      intro S
      cases hs : S ⟨k, h⟩
      · rw [bitTerm_false (fun _ => hs)]; constructor <;> intro _ <;> omega
      · rw [bitTerm_true h hs]; dsimp only [signedPrioWeight]
        constructor
        · intro hev; rw [vj_ite_pos (beq_iff_eq.mpr hev)]; omega
        · intro hodd; rw [vj_ite_neg (fun hb => hodd (beq_iff_eq.mp hb))]; omega
    obtain ⟨he1, ho1⟩ := hstep S₁
    obtain ⟨he2, ho2⟩ := hstep S₂
    by_cases hev : k % 2 = 0
    · have a := he1 hev; have b := he2 hev; omega
    · have a := ho1 hev; have b := ho2 hev; omega
  · rw [bitTerm_eq_neg h S₂, bitTerm_eq_neg h S₁]; omega

/-- Truncation difference bound: `pathSetWeightUpTo P k S₂ - pathSetWeightUpTo P k S₁ ≤ 2^k - 1`. -/
theorem pathSetWeightUpTo_diff_le (P : Nat) :
    ∀ (k : Nat) (S₁ S₂ : Fin (P + 1) → Bool),
      pathSetWeightUpTo P k S₂ - pathSetWeightUpTo P k S₁ ≤ ((2 ^ k : Nat) : Int) - 1
  | 0, _, _ => by simp [pathSetWeightUpTo]
  | k + 1, S₁, S₂ => by
      have ih := pathSetWeightUpTo_diff_le P k S₁ S₂
      have hb := bitTerm_diff_le P k S₁ S₂
      have hpow : ((2 ^ (k + 1) : Nat) : Int) = 2 * ((2 ^ k : Nat) : Int) := by
        rw [Nat.pow_succ, Nat.mul_comm, Int.natCast_mul]; rfl
      dsimp only [pathSetWeightUpTo]
      omega

/-- Restriction of a path-set indicator `S` to priorities `≥ p`. -/
def truncGE {P : Nat} (p : Nat) (S : Fin (P + 1) → Bool) : Fin (P + 1) → Bool :=
  fun r => if p ≤ r.val then S r else false

/-- Splitting identity between full partial weight, truncated weight `≥ p`, and low weight `< p`. -/
theorem pathSetWeightUpTo_split (P p : Nat) (S : Fin (P + 1) → Bool) :
    ∀ k : Nat,
      pathSetWeightUpTo P k S - pathSetWeightUpTo P k (truncGE p S) =
        pathSetWeightUpTo P (min k p) S := by
  intro k
  induction k with
  | zero => simp [pathSetWeightUpTo]
  | succ k ih =>
      dsimp only [pathSetWeightUpTo]
      by_cases hlt : k < p
      · have hmin : min (k + 1) p = min k p + 1 := by omega
        have hmk : min k p = k := Nat.min_eq_left (by omega)
        have htr : bitTerm P k (truncGE p S) = 0 :=
          bitTerm_false (fun _ => by dsimp only [truncGE]; exact vj_ite_neg (by omega))
        rw [hmk] at ih
        rw [hmin, hmk, pathSetWeightUpTo, htr]
        omega
      · have hmin : min (k + 1) p = min k p := by omega
        have htr : bitTerm P k (truncGE p S) = bitTerm P k S :=
          bitTerm_congr (fun _ => by dsimp only [truncGE]; exact vj_ite_pos (by omega))
        rw [hmin, htr]
        omega

/-- Every partial sum of `truncGE p S` is an integer multiple of `2^p`. -/
theorem pathSetWeightUpTo_truncGE_mul (P p : Nat) (S : Fin (P + 1) → Bool) :
    ∀ k : Nat, ∃ c : Int, pathSetWeightUpTo P k (truncGE p S) = ((2 ^ p : Nat) : Int) * c
  | 0 => ⟨0, by simp [pathSetWeightUpTo]⟩
  | k + 1 => by
      obtain ⟨c, hc⟩ := pathSetWeightUpTo_truncGE_mul P p S k
      dsimp only [pathSetWeightUpTo]
      by_cases hlt : k < p
      · have htr : bitTerm P k (truncGE p S) = 0 :=
          bitTerm_false (fun _ => by dsimp only [truncGE]; exact vj_ite_neg (by omega))
        exact ⟨c, by rw [htr, Int.add_zero, hc]⟩
      · have hpow : ((2 ^ k : Nat) : Int) = ((2 ^ p : Nat) : Int) * ((2 ^ (k - p) : Nat) : Int) := by
          rw [← Int.natCast_mul, ← Nat.pow_add, Nat.add_sub_of_le (by omega)]
        by_cases hkp : k < P + 1
        · cases htr : truncGE p S ⟨k, hkp⟩ with
          | false => exact ⟨c, by rw [bitTerm_false (fun _ => htr), Int.add_zero, hc]⟩
          | true =>
              rw [bitTerm_true hkp htr]
              dsimp only [signedPrioWeight]
              by_cases hev : k % 2 = 0
              · have hbeq : (k % 2 == 0) = true := beq_iff_eq.mpr hev
                rw [vj_ite_pos hbeq, hc, hpow]
                exact ⟨c + ((2 ^ (k - p) : Nat) : Int), by rw [Int.mul_add]⟩
              · have hbeq : ¬ ((k % 2 == 0) = true) := fun h => hev (beq_iff_eq.mp h)
                rw [vj_ite_neg hbeq, hc, hpow]
                exact ⟨c - ((2 ^ (k - p) : Nat) : Int), by rw [Int.mul_sub]; omega⟩
        · exact ⟨c, by rw [bitTerm_eq_neg hkp, Int.add_zero, hc]⟩

/-- Upper-tail domination:
`pathSetWeight S₁ ≤ pathSetWeight S₂ → pathSetWeight (truncGE p S₁) ≤ pathSetWeight (truncGE p S₂)`. -/
theorem pathSetWeight_truncGE_le_of_weight_le {P : Nat} (p : Nat)
    {S₁ S₂ : Fin (P + 1) → Bool} (h : pathSetWeight S₁ ≤ pathSetWeight S₂) :
    pathSetWeight (truncGE p S₁) ≤ pathSetWeight (truncGE p S₂) := by
  by_cases hgt : pathSetWeight (truncGE p S₂) < pathSetWeight (truncGE p S₁)
  · dsimp only [pathSetWeight] at h hgt
    obtain ⟨c₁, hc₁⟩ := pathSetWeightUpTo_truncGE_mul P p S₁ (P + 1)
    obtain ⟨c₂, hc₂⟩ := pathSetWeightUpTo_truncGE_mul P p S₂ (P + 1)
    have hltC : c₂ < c₁ := by
      have hpos : (0 : Int) < ((2 ^ p : Nat) : Int) :=
        Int.natCast_pos.mpr (Nat.one_le_pow p 2 (by omega))
      rw [hc₁, hc₂] at hgt
      by_cases hle : c₁ ≤ c₂
      · exact False.elim (Int.not_lt.mpr (Int.mul_le_mul_of_nonneg_left hle (Int.le_of_lt hpos)) hgt)
      · omega
    have hpowPos : (1 : Int) ≤ c₁ - c₂ := by omega
    have hmul : ((2 ^ p : Nat) : Int) ≤ pathSetWeightUpTo P (P + 1) (truncGE p S₁) -
        pathSetWeightUpTo P (P + 1) (truncGE p S₂) := by
      rw [hc₁, hc₂, ← Int.mul_sub]
      calc ((2 ^ p : Nat) : Int) = ((2 ^ p : Nat) : Int) * 1 := (Int.mul_one _).symm
        _ ≤ ((2 ^ p : Nat) : Int) * (c₁ - c₂) :=
            Int.mul_le_mul_of_nonneg_left hpowPos (Int.natCast_nonneg _)
    have hs1 := pathSetWeightUpTo_split P p S₁ (P + 1)
    have hs2 := pathSetWeightUpTo_split P p S₂ (P + 1)
    have hlow := pathSetWeightUpTo_diff_le P (min (P + 1) p) S₁ S₂
    have hpowLe : ((2 ^ min (P + 1) p : Nat) : Int) ≤ ((2 ^ p : Nat) : Int) :=
      Int.ofNat_le.mpr (Nat.pow_le_pow_right (by omega) (Nat.min_le_right _ _))
    omega
  · omega

/-- Single-bit difference between `truncGE r` and `truncGE (r + 1)`. -/
private theorem pathSetWeightUpTo_truncGE_step (P r : Nat) (S : Fin (P + 1) → Bool) :
    ∀ k : Nat,
      pathSetWeightUpTo P k (truncGE r S) - pathSetWeightUpTo P k (truncGE (r + 1) S) =
        if r < k then bitTerm P r S else 0
  | 0 => by simp [pathSetWeightUpTo]
  | k + 1 => by
      have ih := pathSetWeightUpTo_truncGE_step P r S k
      dsimp only [pathSetWeightUpTo]
      by_cases hlt : k < r
      · have hb1 : bitTerm P k (truncGE r S) = 0 :=
          bitTerm_false (fun _ => by dsimp only [truncGE]; exact vj_ite_neg (by omega))
        have hb2 : bitTerm P k (truncGE (r + 1) S) = 0 :=
          bitTerm_false (fun _ => by dsimp only [truncGE]; exact vj_ite_neg (by omega))
        have hc : (if r < k then bitTerm P r S else 0) = 0 := vj_ite_neg (by omega)
        have hd : (if r < k + 1 then bitTerm P r S else 0) = 0 := vj_ite_neg (by omega)
        rw [hc] at ih
        rw [hb1, hb2, hd]
        omega
      · by_cases heq : k = r
        · subst heq
          have hb1 : bitTerm P k (truncGE k S) = bitTerm P k S :=
            bitTerm_congr (fun _ => by dsimp only [truncGE]; exact vj_ite_pos (by omega))
          have hb2 : bitTerm P k (truncGE (k + 1) S) = 0 :=
            bitTerm_false (fun _ => by dsimp only [truncGE]; exact vj_ite_neg (by omega))
          have hc : (if k < k then bitTerm P k S else 0) = 0 := vj_ite_neg (by omega)
          have hd : (if k < k + 1 then bitTerm P k S else 0) = bitTerm P k S :=
            vj_ite_pos (by omega)
          rw [hc] at ih
          rw [hb1, hb2, hd]
          omega
        · have hbEq : bitTerm P k (truncGE r S) = bitTerm P k (truncGE (r + 1) S) :=
            bitTerm_congr (fun _ => by
              dsimp only [truncGE]; rw [vj_ite_pos (by omega), vj_ite_pos (by omega)])
          have hc : (if r < k then bitTerm P r S else 0) = bitTerm P r S := vj_ite_pos (by omega)
          have hd : (if r < k + 1 then bitTerm P r S else 0) = bitTerm P r S :=
            vj_ite_pos (by omega)
          rw [hc] at ih
          rw [hbEq, hd]
          omega

/-- Injectivity of `pathSetWeight`: equal signed exponential weights imply identical path sets. -/
theorem pathSetWeight_inj {P : Nat} {S₁ S₂ : Fin (P + 1) → Bool}
    (h : pathSetWeight S₁ = pathSetWeight S₂) : S₁ = S₂ := by
  funext r
  have hle1 : pathSetWeight (truncGE r.val S₁) = pathSetWeight (truncGE r.val S₂) :=
    Int.le_antisymm (pathSetWeight_truncGE_le_of_weight_le r.val (Int.le_of_eq h))
      (pathSetWeight_truncGE_le_of_weight_le r.val (Int.le_of_eq h.symm))
  have hle2 : pathSetWeight (truncGE (r.val + 1) S₁) = pathSetWeight (truncGE (r.val + 1) S₂) :=
    Int.le_antisymm (pathSetWeight_truncGE_le_of_weight_le (r.val + 1) (Int.le_of_eq h))
      (pathSetWeight_truncGE_le_of_weight_le (r.val + 1) (Int.le_of_eq h.symm))
  have hs1 := pathSetWeightUpTo_truncGE_step P r.val S₁ (P + 1)
  have hs2 := pathSetWeightUpTo_truncGE_step P r.val S₂ (P + 1)
  dsimp only [pathSetWeight] at hle1 hle2
  have hbit : bitTerm P r.val S₁ = bitTerm P r.val S₂ := by
    rw [vj_ite_pos r.isLt] at hs1 hs2
    omega
  have hnz := signedPrioWeight_ne_zero r.val
  cases h1 : S₁ r <;> cases h2 : S₂ r
  · rfl
  · have hb1 := bitTerm_false (fun _ => h1)
    have hb2 := bitTerm_true r.isLt h2
    rw [hb1, hb2] at hbit; exact False.elim (hnz hbit.symm)
  · have hb1 := bitTerm_true r.isLt h1
    have hb2 := bitTerm_false (fun _ => h2)
    rw [hb1, hb2] at hbit; exact False.elim (hnz hbit)
  · rfl

/-- Insert a priority `q` into path-set indicator `S`. -/
def insertPrio {P : Nat} (q : Nat) (S : Fin (P + 1) → Bool) : Fin (P + 1) → Bool :=
  fun r => if decide (r.val = q) then true else S r

/-- Exact partial-sum update formula under `insertPrio`. -/
private theorem pathSetWeightUpTo_insertPrio {P q : Nat} (hq : q < P + 1)
    {S : Fin (P + 1) → Bool} (habs : S ⟨q, hq⟩ = false) :
    ∀ k : Nat,
      pathSetWeightUpTo P k (insertPrio q S) =
        pathSetWeightUpTo P k S + if q < k then signedPrioWeight q else 0
  | 0 => by simp [pathSetWeightUpTo]
  | k + 1 => by
      have ih := pathSetWeightUpTo_insertPrio hq habs k
      dsimp only [pathSetWeightUpTo]
      by_cases hlt : k < q
      · have hbt : bitTerm P k (insertPrio q S) = bitTerm P k S :=
          bitTerm_congr (fun _ => by
            dsimp only [insertPrio]; rw [vj_ite_neg (by simp; omega)])
        rw [ih, hbt, vj_ite_neg (by omega), vj_ite_neg (by omega)]
        omega
      · by_cases heq : k = q
        · subst heq
          have hbt1 : bitTerm P k (insertPrio k S) = signedPrioWeight k :=
            bitTerm_true hq (by dsimp only [insertPrio]; exact vj_ite_pos (by simp))
          have hbt0 : bitTerm P k S = 0 := bitTerm_false (fun _ => habs)
          rw [ih, hbt1, hbt0, vj_ite_neg (by omega), vj_ite_pos (by omega)]
        · have hbt : bitTerm P k (insertPrio q S) = bitTerm P k S :=
            bitTerm_congr (fun _ => by
              dsimp only [insertPrio]; rw [vj_ite_neg (by simp; omega)])
          rw [ih, hbt, vj_ite_pos (by omega), vj_ite_pos (by omega)]
          omega

/-- Exact weight update when inserting an absent priority `q < P + 1` into `S`. -/
theorem pathSetWeight_insertPrio {P q : Nat} (hq : q < P + 1)
    {S : Fin (P + 1) → Bool} (habs : S ⟨q, hq⟩ = false) :
    pathSetWeight (insertPrio q S) = pathSetWeight S + signedPrioWeight q := by
  dsimp only [pathSetWeight]
  rw [pathSetWeightUpTo_insertPrio hq habs (P + 1), vj_ite_pos hq]

/-- Signed truncation weight update for `truncGE p (insertPrio q S)`. -/
theorem pathSetWeight_truncGE_insertPrio {P p q : Nat} (hq : q < P + 1)
    {S : Fin (P + 1) → Bool} (habs : S ⟨q, hq⟩ = false) :
    pathSetWeight (truncGE p (insertPrio q S)) =
      pathSetWeight (truncGE p S) + if p ≤ q then signedPrioWeight q else 0 := by
  by_cases hpq : p ≤ q
  · have htrEq : truncGE p (insertPrio q S) = insertPrio q (truncGE p S) := by
      funext r
      dsimp only [truncGE, insertPrio]
      by_cases h1 : p ≤ r.val
      · rw [vj_ite_pos h1, vj_ite_pos h1]
      · rw [vj_ite_neg h1, vj_ite_neg h1, decide_eq_false (by omega), vj_ite_neg Bool.false_ne_true]
    have habsTr : (truncGE p S) ⟨q, hq⟩ = false := by
      dsimp only [truncGE]; rw [vj_ite_pos hpq, habs]
    rw [htrEq, pathSetWeight_insertPrio hq habsTr, vj_ite_pos hpq]
  · have htrEq : truncGE p (insertPrio q S) = truncGE p S := by
      funext r
      dsimp only [truncGE, insertPrio]
      by_cases h1 : p ≤ r.val
      · rw [vj_ite_pos h1, vj_ite_pos h1, decide_eq_false (by omega), vj_ite_neg Bool.false_ne_true]
      · rw [vj_ite_neg h1, vj_ite_neg h1]
    rw [htrEq, vj_ite_neg hpq, Int.add_zero]

/-- Signed distance score (`-d` for even `ω`, `+d` for odd `ω`). -/
def distScore (w d : Nat) : Int :=
  if w % 2 == 0 then -(d : Int) else (d : Int)

/-- Injectivity of `distScore` for fixed `w`. -/
theorem distScore_inj {w d₁ d₂ : Nat} (h : distScore w d₁ = distScore w d₂) : d₁ = d₂ := by
  dsimp only [distScore] at h
  by_cases hev : w % 2 = 0 <;> simp [hev] at h <;> omega

/-- Total three-way lexicographic comparison on `VJVal P`. -/
def vjCmp {P : Nat} (a b : VJVal P) : Ordering :=
  match compare (prioReward a.omega) (prioReward b.omega) with
  | .eq =>
      match compare (pathSetWeight a.pathSet) (pathSetWeight b.pathSet) with
      | .eq => compare (distScore a.omega a.dist) (distScore b.omega b.dist)
      | o => o
  | o => o

/-- Strict preference order on `VJVal P` (`a` strictly worse for Even than `b`). -/
def vjLt {P : Nat} (a b : VJVal P) : Prop := vjCmp a b = .lt

/-- Non-strict preference order on `VJVal P` (`a` no better for Even than `b`). -/
def vjLe {P : Nat} (a b : VJVal P) : Prop := vjCmp a b ≠ .gt

/-- Decidable Boolean strict preference check on `VJVal P`. -/
def vjLtB {P : Nat} (a b : VJVal P) : Bool := vjCmp a b == .lt

/-- Decidable Boolean non-strict preference check on `VJVal P`. -/
def vjLeB {P : Nat} (a b : VJVal P) : Bool := vjCmp a b != .gt

/-- Equivalence between `vjLtB` and `vjLt`. -/
theorem vjLtB_iff {P : Nat} {a b : VJVal P} : vjLtB a b = true ↔ vjLt a b := beq_iff_eq

/-- Equivalence between `vjLeB` and `vjLe`. -/
theorem vjLeB_iff {P : Nat} {a b : VJVal P} : vjLeB a b = true ↔ vjLe a b := bne_iff_ne

/-- Helper: `Int` `compare` `.lt` equivalence. -/
private theorem int_compare_lt {x y : Int} : compare x y = .lt ↔ x < y := by
  dsimp only [compare, compareOfLessAndEq]
  by_cases h1 : x < y <;> by_cases h2 : x = y <;> simp [h1, h2] <;> omega

/-- Helper: `Int` `compare` `.eq` equivalence. -/
private theorem int_compare_eq {x y : Int} : compare x y = .eq ↔ x = y := by
  dsimp only [compare, compareOfLessAndEq]
  by_cases h1 : x < y <;> by_cases h2 : x = y <;> simp [h1, h2] <;> omega

/-- Helper: `Int` `compare` `.gt` equivalence. -/
private theorem int_compare_gt {x y : Int} : compare x y = .gt ↔ y < x := by
  dsimp only [compare, compareOfLessAndEq]
  by_cases h1 : x < y <;> by_cases h2 : x = y <;> simp [h1, h2] <;> omega

/-- Explicit lexicographic expansion of `vjLt a b`. -/
theorem vjLt_iff {P : Nat} {a b : VJVal P} :
    vjLt a b ↔
      prioReward a.omega < prioReward b.omega ∨
      (a.omega = b.omega ∧ pathSetWeight a.pathSet < pathSetWeight b.pathSet) ∨
      (a.omega = b.omega ∧ a.pathSet = b.pathSet ∧
        distScore a.omega a.dist < distScore b.omega b.dist) := by
  dsimp only [vjLt, vjCmp]
  cases hc1 : compare (prioReward a.omega) (prioReward b.omega) with
  | lt =>
      have h1 := int_compare_lt.mp hc1
      exact ⟨fun _ => Or.inl h1, fun _ => rfl⟩
  | gt =>
      have h1 := int_compare_gt.mp hc1
      constructor
      · intro h; cases h
      · intro h
        rcases h with hlt | ⟨heq, _⟩ | ⟨heq, _⟩
        · omega
        · rw [heq] at h1; exact False.elim (Int.lt_irrefl _ h1)
        · rw [heq] at h1; exact False.elim (Int.lt_irrefl _ h1)
  | eq =>
      have h1 := int_compare_eq.mp hc1
      have hw : a.omega = b.omega := prioReward_inj h1
      cases hc2 : compare (pathSetWeight a.pathSet) (pathSetWeight b.pathSet) with
      | lt =>
          have h2 := int_compare_lt.mp hc2
          exact ⟨fun _ => Or.inr (Or.inl ⟨hw, h2⟩), fun _ => rfl⟩
      | gt =>
          have h2 := int_compare_gt.mp hc2
          constructor
          · intro h; cases h
          · intro h
            rcases h with hlt | ⟨_, hlt2⟩ | ⟨_, heq2, _⟩
            · rw [h1] at hlt; exact False.elim (Int.lt_irrefl _ hlt)
            · omega
            · rw [heq2] at h2; exact False.elim (Int.lt_irrefl _ h2)
      | eq =>
          have h2 := int_compare_eq.mp hc2
          have hS : a.pathSet = b.pathSet := pathSetWeight_inj h2
          cases hc3 : compare (distScore a.omega a.dist) (distScore b.omega b.dist) with
          | lt =>
              have h3 := int_compare_lt.mp hc3
              exact ⟨fun _ => Or.inr (Or.inr ⟨hw, hS, h3⟩), fun _ => rfl⟩
          | gt =>
              have h3 := int_compare_gt.mp hc3
              constructor
              · intro h; cases h
              · intro h
                rcases h with hlt | ⟨_, hlt2⟩ | ⟨_, _, hlt3⟩
                · rw [h1] at hlt; exact False.elim (Int.lt_irrefl _ hlt)
                · rw [h2] at hlt2; exact False.elim (Int.lt_irrefl _ hlt2)
                · omega
          | eq =>
              have h3 := int_compare_eq.mp hc3
              constructor
              · intro h; cases h
              · intro h
                rcases h with hlt | ⟨_, hlt2⟩ | ⟨_, _, hlt3⟩
                · rw [h1] at hlt; exact False.elim (Int.lt_irrefl _ hlt)
                · rw [h2] at hlt2; exact False.elim (Int.lt_irrefl _ hlt2)
                · rw [h3] at hlt3; exact False.elim (Int.lt_irrefl _ hlt3)

/-- Equality characterization `vjCmp a b = .eq ↔ a = b`. -/
theorem vjCmp_eq_iff {P : Nat} {a b : VJVal P} : vjCmp a b = .eq ↔ a = b := by
  dsimp only [vjCmp]
  constructor
  · intro h
    cases hc1 : compare (prioReward a.omega) (prioReward b.omega) <;> rw [hc1] at h
    · cases h
    · have hw := prioReward_inj (int_compare_eq.mp hc1)
      cases hc2 : compare (pathSetWeight a.pathSet) (pathSetWeight b.pathSet) <;> rw [hc2] at h
      · cases h
      · have hS := pathSetWeight_inj (int_compare_eq.mp hc2)
        have hd := distScore_inj (hw ▸ int_compare_eq.mp h)
        cases a; cases b; simp only at hw hS hd; subst hw hS hd; rfl
      · cases h
    · cases h
  · intro h; subst h
    rw [int_compare_eq.mpr rfl, int_compare_eq.mpr rfl, int_compare_eq.mpr rfl]

/-- Antisymmetry / flip law: `vjCmp a b = .gt ↔ vjCmp b a = .lt`. -/
theorem vjCmp_gt_iff {P : Nat} {a b : VJVal P} : vjCmp a b = .gt ↔ vjLt b a := by
  have hi : ∀ x y : Int, compare x y = .gt ↔ compare y x = .lt := fun x y => by
    rw [int_compare_gt, int_compare_lt]
  dsimp only [vjLt, vjCmp]
  cases hc1 : compare (prioReward a.omega) (prioReward b.omega) <;>
    cases hc1' : compare (prioReward b.omega) (prioReward a.omega)
  · have := int_compare_lt.mp hc1; have := int_compare_lt.mp hc1'; omega
  · have := int_compare_eq.mp hc1'; have := int_compare_lt.mp hc1; omega
  · simp
  · have := int_compare_eq.mp hc1; have := int_compare_lt.mp hc1'; omega
  · cases hc2 : compare (pathSetWeight a.pathSet) (pathSetWeight b.pathSet) <;>
      cases hc2' : compare (pathSetWeight b.pathSet) (pathSetWeight a.pathSet)
    · have := int_compare_lt.mp hc2; have := int_compare_lt.mp hc2'; omega
    · have := int_compare_lt.mp hc2; have := int_compare_eq.mp hc2'; omega
    · simp
    · have := int_compare_eq.mp hc2; have := int_compare_lt.mp hc2'; omega
    · rw [hi]
    · have := int_compare_eq.mp hc2; have := int_compare_gt.mp hc2'; omega
    · simp
    · have := int_compare_gt.mp hc2; have := int_compare_eq.mp hc2'; omega
    · have := int_compare_gt.mp hc2; have := int_compare_gt.mp hc2'; omega
  · have := int_compare_eq.mp hc1; have := int_compare_gt.mp hc1'; omega
  · simp
  · have := int_compare_gt.mp hc1; have := int_compare_eq.mp hc1'; omega
  · have := int_compare_gt.mp hc1; have := int_compare_gt.mp hc1'; omega

/-- Characterization `vjLe a b ↔ vjLt a b ∨ a = b`. -/
theorem vjLe_iff_lt_or_eq {P : Nat} {a b : VJVal P} : vjLe a b ↔ vjLt a b ∨ a = b := by
  dsimp only [vjLe, vjLt]
  rw [← vjCmp_eq_iff]
  cases vjCmp a b <;> simp

/-- Characterization `vjLe a b ↔ ¬ vjLt b a`. -/
theorem vjLe_iff_not_lt {P : Nat} {a b : VJVal P} : vjLe a b ↔ ¬ vjLt b a := by
  dsimp only [vjLe]; exact not_congr vjCmp_gt_iff

/-- Reflexivity of `vjLe`. -/
theorem vjLe_refl {P : Nat} (a : VJVal P) : vjLe a a :=
  vjLe_iff_lt_or_eq.mpr (Or.inr rfl)

/-- Irreflexivity of `vjLt`. -/
theorem vjLt_irrefl {P : Nat} (a : VJVal P) : ¬ vjLt a a := by
  rw [vjLt_iff]; rintro (h | ⟨_, h⟩ | ⟨_, _, h⟩) <;> exact Int.lt_irrefl _ h

/-- Totality of `vjLe`. -/
theorem vjLe_total {P : Nat} (a b : VJVal P) : vjLe a b ∨ vjLe b a := by
  cases h : vjCmp a b
  · exact Or.inl (by dsimp only [vjLe]; rw [h]; decide)
  · exact Or.inl (by dsimp only [vjLe]; rw [h]; decide)
  · exact Or.inr (vjLe_iff_not_lt.mpr (fun hba => by
      have := vjCmp_gt_iff.mp h
      have h1 := vjLt_iff.mp this
      have h2 := vjLt_iff.mp hba
      rcases h1 with ha | ⟨ha, ha2⟩ | ⟨ha, haS, ha3⟩ <;>
        rcases h2 with hb | ⟨hb, hb2⟩ | ⟨hb, hbS, hb3⟩
      · omega
      · rw [hb] at ha; omega
      · rw [hb] at ha; omega
      · rw [ha] at hb; omega
      · omega
      · rw [hbS] at ha2; omega
      · rw [ha] at hb; omega
      · rw [haS] at hb2; omega
      · omega))

/-- Asymmetry of `vjLt`. -/
theorem vjLt_asymm {P : Nat} {a b : VJVal P} (hab : vjLt a b) : ¬ vjLt b a := by
  intro hba
  have hgt := vjCmp_gt_iff.mpr hba
  dsimp only [vjLt] at hab
  rw [hab] at hgt; cases hgt

/-- Transitivity of `vjLt`. -/
theorem vjLt_trans {P : Nat} {a b c : VJVal P} (hab : vjLt a b) (hbc : vjLt b c) :
    vjLt a c := by
  rw [vjLt_iff] at hab hbc ⊢
  rcases hab with h1 | ⟨hw1, h2⟩ | ⟨hw1, hs1, h3⟩ <;>
    rcases hbc with k1 | ⟨kw1, k2⟩ | ⟨kw1, ks1, k3⟩
  · exact Or.inl (Int.lt_trans h1 k1)
  · rw [kw1] at h1; exact Or.inl h1
  · rw [kw1] at h1; exact Or.inl h1
  · rw [← hw1] at k1; exact Or.inl k1
  · exact Or.inr (Or.inl ⟨hw1.trans kw1, Int.lt_trans h2 k2⟩)
  · rw [ks1] at h2; exact Or.inr (Or.inl ⟨hw1.trans kw1, h2⟩)
  · rw [← hw1] at k1; exact Or.inl k1
  · rw [← hs1] at k2; exact Or.inr (Or.inl ⟨hw1.trans kw1, k2⟩)
  · exact Or.inr (Or.inr ⟨hw1.trans kw1, hs1.trans ks1, by
      have hk' : distScore a.omega a.dist < distScore c.omega c.dist :=
        Int.lt_trans h3 k3
      exact hk'⟩)

/-- Transitivity of `vjLe`. -/
theorem vjLe_trans {P : Nat} {a b c : VJVal P} (hab : vjLe a b) (hbc : vjLe b c) :
    vjLe a c := by
  rw [vjLe_iff_lt_or_eq] at hab hbc ⊢
  rcases hab with hlt1 | rfl <;> rcases hbc with hlt2 | rfl
  · exact Or.inl (vjLt_trans hlt1 hlt2)
  · exact Or.inl hlt1
  · exact Or.inl hlt2
  · exact Or.inr rfl

/-- Mixed transitivity `vjLt` followed by `vjLe`. -/
theorem vjLt_of_lt_of_le {P : Nat} {a b c : VJVal P} (hab : vjLt a b) (hbc : vjLe b c) :
    vjLt a c := by
  rcases vjLe_iff_lt_or_eq.mp hbc with h | rfl
  · exact vjLt_trans hab h
  · exact hab

/-- Mixed transitivity `vjLe` followed by `vjLt`. -/
theorem vjLt_of_le_of_lt {P : Nat} {a b c : VJVal P} (hab : vjLe a b) (hbc : vjLt b c) :
    vjLt a c := by
  rcases vjLe_iff_lt_or_eq.mp hab with h | rfl
  · exact vjLt_trans h hbc
  · exact hbc

/-- Antisymmetry of `vjLe`. -/
theorem vjLe_antisymm {P : Nat} {a b : VJVal P} (hab : vjLe a b) (hba : vjLe b a) :
    a = b := by
  rcases vjLe_iff_lt_or_eq.mp hab with hlt | heq
  · exact False.elim ((vjLe_iff_not_lt.mp hba) hlt)
  · exact heq

/-- Trichotomy on `VJVal P`: `vjLt a b ∨ a = b ∨ vjLt b a`. -/
theorem vjLt_trichotomous {P : Nat} (a b : VJVal P) : vjLt a b ∨ a = b ∨ vjLt b a := by
  rcases vjLe_total a b with hab | hba
  · rcases vjLe_iff_lt_or_eq.mp hab with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · rcases vjLe_iff_lt_or_eq.mp hba with h | h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h.symm)

/-- Monotone one-step valuation transformer `stepUp q v` prepending priority `q`. -/
def stepUp {P : Nat} (q : Nat) (v : VJVal P) : VJVal P :=
  ⟨v.omega,
   fun r => if decide (v.omega < q) && decide (r.val = q) then true else v.pathSet r,
   v.dist + 1⟩

/-- Strict monotonicity of `stepUp q` when `q` differs from `.omega` and is absent from `.pathSet`. -/
theorem vjLt_stepUp_mono {P : Nat} (q : Nat) (hq : q < P + 1) {a b : VJVal P}
    (hlt : vjLt a b) (hqa : q ≠ a.omega) (hqb : q ≠ b.omega)
    (habsA : a.pathSet ⟨q, hq⟩ = false) (habsB : b.pathSet ⟨q, hq⟩ = false) :
    vjLt (stepUp q a) (stepUp q b) := by
  have hset : ∀ (v : VJVal P), q ≠ v.omega → v.pathSet ⟨q, hq⟩ = false →
      pathSetWeight (stepUp q v).pathSet =
        pathSetWeight v.pathSet + if v.omega < q then signedPrioWeight q else 0 := by
    intro v _ habsV
    by_cases hltW : v.omega < q
    · have heq : (stepUp q v).pathSet = insertPrio q v.pathSet := by
        funext r
        dsimp only [stepUp, insertPrio]
        by_cases hrq : r.val = q <;> simp [hltW, hrq]
      rw [heq, pathSetWeight_insertPrio hq habsV, vj_ite_pos hltW]
    · have heq : (stepUp q v).pathSet = v.pathSet := by
        funext r
        dsimp only [stepUp]
        by_cases hrq : r.val = q <;> simp [hltW, hrq]
      rw [heq, vj_ite_neg hltW, Int.add_zero]
  rw [vjLt_iff] at hlt ⊢
  rcases hlt with hrew | ⟨hw, hwt⟩ | ⟨hw, hS, hd⟩
  · exact Or.inl hrew
  · refine Or.inr (Or.inl ⟨hw, ?_⟩)
    rw [hset a hqa habsA, hset b hqb habsB, hw]
    omega
  · refine Or.inr (Or.inr ⟨hw, ?_, ?_⟩)
    · dsimp only [stepUp]; rw [hw, hS]
    · dsimp only [stepUp, distScore] at hd ⊢
      rw [hw] at hd ⊢
      by_cases hev : b.omega % 2 = 0 <;> simp [hev] at hd ⊢ <;> omega

/-- Non-strict monotonicity of `stepUp q` under the same distinctness and absence hypotheses. -/
theorem vjLe_stepUp_mono {P : Nat} (q : Nat) (hq : q < P + 1) {a b : VJVal P}
    (hle : vjLe a b) (hqa : q ≠ a.omega) (hqb : q ≠ b.omega)
    (habsA : a.pathSet ⟨q, hq⟩ = false) (habsB : b.pathSet ⟨q, hq⟩ = false) :
    vjLe (stepUp q a) (stepUp q b) := by
  rcases vjLe_iff_lt_or_eq.mp hle with hlt | rfl
  · exact vjLe_iff_lt_or_eq.mpr (Or.inl (vjLt_stepUp_mono q hq hlt hqa hqb habsA habsB))
  · exact vjLe_refl _

/-- Strict decrease along `stepUp q v < v` when `q < v.omega` and `v.omega` is even. -/
theorem vjLt_stepUp_of_lt_even {P : Nat} (q : Nat) {v : VJVal P}
    (hq : q < v.omega) (hev : v.omega % 2 = 0) :
    vjLt (stepUp q v) v := by
  rw [vjLt_iff]
  refine Or.inr (Or.inr ⟨rfl, ?_, ?_⟩)
  · funext r
    dsimp only [stepUp]
    cases hb : decide (v.omega < q) && decide (r.val = q) with
    | false => rfl
    | true =>
        exfalso
        have h1 := of_decide_eq_true (Bool.and_eq_true_iff.mp hb).1
        omega
  · dsimp only [stepUp, distScore]
    simp [hev]; omega

/-- Highest-differing-priority comparison lemma: if `u` and `v` have equal `.omega` and identical
`.pathSet` strictly above `p*`, then whichever player wins at `p*` (`even` wants `true`, `odd`
wants `false`) strictly dominates under `vjLt`. -/
theorem vjLt_of_dom_diff {P : Nat} {u v : VJVal P} (p : Nat) (hp : p < P + 1)
    (hω : u.omega = v.omega)
    (habove : ∀ r : Fin (P + 1), p < r.val → u.pathSet r = v.pathSet r)
    (hdiff : (p % 2 = 0 ∧ u.pathSet ⟨p, hp⟩ = false ∧ v.pathSet ⟨p, hp⟩ = true) ∨
      (p % 2 = 1 ∧ u.pathSet ⟨p, hp⟩ = true ∧ v.pathSet ⟨p, hp⟩ = false)) :
    vjLt u v := by
  rw [vjLt_iff]
  refine Or.inr (Or.inl ⟨hω, ?_⟩)
  have htr1 : truncGE (p + 1) u.pathSet = truncGE (p + 1) v.pathSet := by
    funext r
    dsimp only [truncGE]
    by_cases hpr : p + 1 ≤ r.val
    · rw [vj_ite_pos hpr, vj_ite_pos hpr, habove r (by omega)]
    · rw [vj_ite_neg hpr, vj_ite_neg hpr]
  have hsU := pathSetWeightUpTo_truncGE_step P p u.pathSet (P + 1)
  have hsV := pathSetWeightUpTo_truncGE_step P p v.pathSet (P + 1)
  rw [vj_ite_pos hp] at hsU hsV
  have hspU := pathSetWeightUpTo_split P p u.pathSet (P + 1)
  have hspV := pathSetWeightUpTo_split P p v.pathSet (P + 1)
  have hlow := pathSetWeightUpTo_diff_le P (min (P + 1) p) v.pathSet u.pathSet
  have hmin : min (P + 1) p = p := Nat.min_eq_right (by omega)
  rw [hmin] at hspU hspV hlow
  have hposPow : (0 : Int) < ((2 ^ p : Nat) : Int) :=
    Int.natCast_pos.mpr (Nat.one_le_pow p 2 (by omega))
  dsimp only [pathSetWeight] at *
  have hgeEq : pathSetWeightUpTo P (P + 1) (truncGE (p + 1) u.pathSet) =
      pathSetWeightUpTo P (P + 1) (truncGE (p + 1) v.pathSet) := by rw [htr1]
  rcases hdiff with ⟨hp0, huF, hvT⟩ | ⟨hp1, huT, hvF⟩
  · have hbU : bitTerm P p u.pathSet = 0 := bitTerm_false (fun _ => huF)
    have hbV : bitTerm P p v.pathSet = signedPrioWeight p := bitTerm_true hp hvT
    dsimp only [signedPrioWeight] at hbV
    rw [vj_ite_pos (beq_iff_eq.mpr hp0)] at hbV
    omega
  · have hbU : bitTerm P p u.pathSet = signedPrioWeight p := bitTerm_true hp huT
    have hbV : bitTerm P p v.pathSet = 0 := bitTerm_false (fun _ => hvF)
    dsimp only [signedPrioWeight] at hbU
    rw [vj_ite_neg (fun h => by have := beq_iff_eq.mp h; omega)] at hbU
    omega

/-- Truncated key `(prioReward ω, pathSetWeight (truncGE p pathSet))` ignoring weights `< p`. -/
def aboveKey {P : Nat} (p : Nat) (v : VJVal P) : Int × Int :=
  (prioReward v.omega, pathSetWeight (truncGE p v.pathSet))

/-- Strict lexicographic order on `Int × Int`. -/
def lexPairLt (x y : Int × Int) : Prop :=
  x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2 < y.2)

/-- Non-strict lexicographic order on `Int × Int`. -/
def lexPairLe (x y : Int × Int) : Prop :=
  x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2 ≤ y.2)

/-- Irreflexivity of `lexPairLt`. -/
theorem lexPairLt_irrefl (x : Int × Int) : ¬ lexPairLt x x := by
  rintro (h | ⟨_, h⟩) <;> exact Int.lt_irrefl _ h

/-- Transitivity `lexPairLt` + `lexPairLe` -> `lexPairLt`. -/
theorem lexPairLt_of_lt_of_le {x y z : Int × Int} (h1 : lexPairLt x y) (h2 : lexPairLe y z) :
    lexPairLt x z := by
  rcases h1 with a1 | ⟨a1, a2⟩ <;> rcases h2 with b1 | ⟨b1, b2⟩
  · exact Or.inl (Int.lt_trans a1 b1)
  · exact Or.inl (b1 ▸ a1)
  · exact Or.inl (a1 ▸ b1)
  · exact Or.inr ⟨a1.trans b1, Int.lt_of_lt_of_le a2 b2⟩

/-- Projection monotonicity: `vjLe a b → lexPairLe (aboveKey p a) (aboveKey p b)`. -/
theorem vjLe_imp_aboveKey_le {P : Nat} (p : Nat) {a b : VJVal P} (hle : vjLe a b) :
    lexPairLe (aboveKey p a) (aboveKey p b) := by
  dsimp only [aboveKey, lexPairLe]
  rcases vjLe_iff_lt_or_eq.mp hle with hlt | rfl
  · rcases vjLt_iff.mp hlt with h1 | ⟨hw, h2⟩ | ⟨hw, hS, _⟩
    · exact Or.inl h1
    · exact Or.inr ⟨by rw [hw], pathSetWeight_truncGE_le_of_weight_le p (Int.le_of_lt h2)⟩
    · exact Or.inr ⟨by rw [hw], by rw [hS]; exact Int.le_refl _⟩
  · exact Or.inr ⟨rfl, Int.le_refl _⟩

/-- When `q < p`, `stepUp q` preserves `aboveKey p` identically. -/
theorem stepUp_aboveKey_eq {P : Nat} {p q : Nat} (hqp : q < p) (hq : q < P + 1)
    {v : VJVal P} (_habs : v.pathSet ⟨q, hq⟩ = false) :
    aboveKey p (stepUp q v) = aboveKey p v := by
  dsimp only [aboveKey, stepUp]
  congr 1
  congr 1
  funext r
  dsimp only [truncGE]
  by_cases hpr : p ≤ r.val
  · rw [vj_ite_pos hpr, vj_ite_pos hpr]
    by_cases hlt : v.omega < q
    · rw [decide_eq_true hlt, Bool.true_and, decide_eq_false (by omega),
        vj_ite_neg Bool.false_ne_true]
    · rw [decide_eq_false hlt, Bool.false_and, vj_ite_neg Bool.false_ne_true]
  · rw [vj_ite_neg hpr, vj_ite_neg hpr]

/-- When `p` is odd, `v.omega < p`, and `p ∉ v.pathSet`, `stepUp p` strictly drops `aboveKey p`. -/
theorem stepUp_aboveKey_odd_lt {P p : Nat} (hp : p < P + 1) (hpOdd : p % 2 = 1)
    {v : VJVal P} (hwp : v.omega < p) (habs : v.pathSet ⟨p, hp⟩ = false) :
    lexPairLt (aboveKey p (stepUp p v)) (aboveKey p v) := by
  dsimp only [aboveKey, lexPairLt]
  refine Or.inr ⟨rfl, ?_⟩
  have htr : (stepUp p v).pathSet = insertPrio p v.pathSet := by
    funext r
    dsimp only [stepUp, insertPrio]
    rw [decide_eq_true hwp, Bool.true_and]
  rw [htr, pathSetWeight_truncGE_insertPrio hp habs, vj_ite_pos (Nat.le_refl p)]
  dsimp only [signedPrioWeight]
  have hf : (p % 2 == 0) = false := beq_false_of_ne (by omega)
  rw [hf, vj_ite_neg Bool.false_ne_true]
  have hpos : (0 : Int) < ((2 ^ p : Nat) : Int) :=
    Int.natCast_pos.mpr (Nat.one_le_pow p 2 (by omega))
  omega

/-! ## Section 3: Pair Valuation `evalPair` & Universal Monotone-Step Valuation Lemma -/

/-- Functional valuation of a finite strategy-induced transition map `f : Fin V → Fin V`. -/
def evalFun {V P : Nat} (G : ParityGame V P) (f : Fin V → Fin V) (x : Fin V) : VJVal P :=
  let c := cycMax G f x
  let ω := (G.prio c).val
  let d := firstHitDist f x c
  let S : Fin (P + 1) → Bool := fun r =>
    decide (ω < r.val) &&
      (List.range d).any (fun k => decide ((G.prio (stepN f k x)).val = r.val))
  ⟨ω, S, d⟩

/-- Joint Vöge–Jurdziński valuation induced by positional strategies `(σ, τ)`. -/
def evalPair {V P : Nat} (G : ParityGame V P) (σ : EvenPosStrat V) (τ : OddPosStrat V) :
    Fin V → VJVal P :=
  evalFun G (stepBoth G σ τ)

/-- At `x = cycMax G f x`, `evalFun` equals `(prio x, ∅, 0)`. -/
theorem evalFun_cycMax {V P : Nat} (G : ParityGame V P) (f : Fin V → Fin V)
    {x : Fin V} (hx : x = cycMax G f x) :
    evalFun G f x = ⟨(G.prio x).val, fun _ => false, 0⟩ := by
  dsimp only [evalFun]
  have hc : cycMax G f x = x := hx.symm
  rw [hc, firstHitDist_self]
  simp

/-- At `x = cycMax G f x`, the successor `f x` lies on the cycle so its pathSet is empty. -/
theorem evalFun_cycMax_step_pathSet {V P : Nat} {G : ParityGame V P}
    (hdist : HasDistinctPrios G) (f : Fin V → Fin V) {x : Fin V} (hx : x = cycMax G f x) :
    (evalFun G f (f x)).pathSet = fun _ => false := by
  dsimp only [evalFun]
  funext r
  have hcEq : cycMax G f (f x) = x := (cycMax_step hdist f x).trans hx.symm
  rw [hcEq]
  cases hlt : decide ((G.prio x).val < r.val) with
  | false => simp
  | true =>
      rw [Bool.true_and]
      cases hany : (List.range (firstHitDist f (f x) x)).any
          (fun k => decide ((G.prio (stepN f k (f x))).val = r.val)) with
      | false => rfl
      | true =>
          obtain ⟨k, _, hkEq⟩ := List.any_eq_true.mp hany
          have hcMem := (cycMax_spec G f x).1
          have hxMem : x ∈ cycList f x := by rwa [← hx] at hcMem
          have hfxMem : f x ∈ cycList f x := step_mem_cycList f x hxMem
          have hstepMem : stepN f k (f x) ∈ cycList f x := stepN_mem_cycList f x hfxMem k
          have hle := (cycMax_spec G f x).2 _ hstepMem
          rw [← hx] at hle
          have h1 := of_decide_eq_true hlt
          have h2 := of_decide_eq_true hkEq
          omega

/-- One-step recurrence for `evalFun` off the cycle maximum, together with absence & distinctness. -/
theorem evalFun_stepUp {V P : Nat} {G : ParityGame V P} (hdist : HasDistinctPrios G)
    (f : Fin V → Fin V) {x : Fin V} (hne : x ≠ cycMax G f x) :
    evalFun G f x = stepUp (G.prio x).val (evalFun G f (f x)) ∧
    (G.prio x).val ≠ (evalFun G f (f x)).omega ∧
    (evalFun G f (f x)).pathSet (G.prio x) = false := by
  have hcEq : cycMax G f (f x) = cycMax G f x := cycMax_step hdist f x
  have hneW : (G.prio x).val ≠ (evalFun G f (f x)).omega := by
    intro heq
    dsimp only [evalFun] at heq
    rw [hcEq] at heq
    exact hne (hdist _ _ heq)
  have habs : (evalFun G f (f x)).pathSet (G.prio x) = false := by
    dsimp only [evalFun]
    rw [Bool.and_eq_false_iff]; right
    cases hany : (List.range (firstHitDist f (f x) (cycMax G f (f x)))).any
        (fun k => decide ((G.prio (stepN f k (f x))).val = (G.prio x).val)) with
    | false => rfl
    | true =>
        obtain ⟨k, hkMem, hkEq⟩ := List.any_eq_true.mp hany
        have hkLt := List.mem_range.mp hkMem
        have hEqV := hdist _ _ (of_decide_eq_true hkEq)
        exact False.elim (no_repeat_before_cycMax hdist f hne k hkLt hEqV)
  refine ⟨?_, hneW, habs⟩
  dsimp only [evalFun, stepUp]
  have hdEq : firstHitDist f x (cycMax G f x) =
      firstHitDist f (f x) (cycMax G f (f x)) + 1 := firstHitDist_step hdist f hne
  rw [hdEq, hcEq]
  congr 1
  funext r
  by_cases hlt : (G.prio (cycMax G f x)).val < r.val
  · have hltB : decide ((G.prio (cycMax G f x)).val < r.val) = true := decide_eq_true hlt
    rw [hltB, Bool.true_and]
    rw [List.range_succ_eq_map, List.any_cons, Bool.true_and, stepN]
    by_cases heq : (G.prio x).val = r.val
    · have hxq : (G.prio (cycMax G f x)).val < (G.prio x).val := by omega
      rw [decide_eq_true hxq, decide_eq_true heq.symm, Bool.true_and, vj_ite_pos rfl,
        decide_eq_true heq, Bool.true_or]
    · have hneSym : ¬ r.val = (G.prio x).val := fun h => heq h.symm
      rw [decide_eq_false hneSym, Bool.and_false, vj_ite_neg Bool.false_ne_true,
        decide_eq_false heq, Bool.false_or, List.any_map]
      congr 1; funext j
      rw [Function.comp_apply, stepN_succ_inner]
  · have hltF : decide ((G.prio (cycMax G f x)).val < r.val) = false := decide_eq_false hlt
    rw [hltF, Bool.false_and]
    by_cases hxq : (G.prio (cycMax G f x)).val < (G.prio x).val
    · have hneR : r.val ≠ (G.prio x).val := by omega
      rw [decide_eq_true hxq, Bool.true_and, decide_eq_false hneR, vj_ite_neg Bool.false_ne_true,
        Bool.false_and]
    · rw [decide_eq_false hxq, Bool.false_and, vj_ite_neg Bool.false_ne_true, Bool.false_and]

/-- Auxiliary argmax on a non-empty vertex list with respect to `vjLe`. -/
private theorem list_argmax_vj {V P : Nat} (g : Fin V → VJVal P) :
    ∀ l : List (Fin V), l ≠ [] → ∃ u ∈ l, ∀ v ∈ l, vjLe (g v) (g u)
  | [], h => False.elim (h rfl)
  | [a], _ => ⟨a, List.mem_cons_self, fun v hv => by
      rcases List.mem_cons.mp hv with rfl | hnil
      · exact vjLe_refl _
      · cases hnil⟩
  | a :: b :: ls, _ => by
      obtain ⟨m, hmMem, hmMax⟩ := list_argmax_vj g (b :: ls) (List.cons_ne_nil b ls)
      rcases vjLe_total (g a) (g m) with ham | hma
      · refine ⟨m, List.mem_cons_of_mem a hmMem, fun v hv => ?_⟩
        rcases List.mem_cons.mp hv with rfl | hrest
        · exact ham
        · exact hmMax v hrest
      · refine ⟨a, List.mem_cons_self, fun v hv => ?_⟩
        rcases List.mem_cons.mp hv with rfl | hrest
        · exact vjLe_refl _
        · exact vjLe_trans (hmMax v hrest) hma

/-- **Universal Monotone-Step Valuation Lemma (Vöge–Jurdziński 2000):**
on a distinct-priority game, if `∀ v, evalFun G f₁ (f₁ v) ≤ evalFun G f₁ (f₂ v)`, then
`∀ v, evalFun G f₁ v ≤ evalFun G f₂ v`. -/
theorem evalFun_le_of_step_le {V P : Nat} {G : ParityGame V P} (hdist : HasDistinctPrios G)
    (f₁ f₂ : Fin V → Fin V)
    (hstep : ∀ v : Fin V, vjLe (evalFun G f₁ (f₁ v)) (evalFun G f₁ (f₂ v))) :
    ∀ v : Fin V, vjLe (evalFun G f₁ v) (evalFun G f₂ v) := by
  let μ := evalFun G f₁
  let ν := evalFun G f₂
  have hCycMax : ∀ c : Fin V, c = cycMax G f₂ c → vjLe (μ c) (ν c) := by
    intro c hcEq
    refine vjLe_iff_not_lt.mpr (fun hgt => ?_)
    have hνC : ν c = ⟨(G.prio c).val, fun _ => false, 0⟩ := evalFun_cycMax G f₂ hcEq
    let p := (G.prio c).val
    let C := cycList f₂ c
    have hCne : C ≠ [] := cycList_ne_nil f₂ c
    have hCmax : ∀ u ∈ C, (G.prio u).val ≤ p := by
      intro u hu
      have := (cycMax_spec G f₂ c).2 u hu
      rwa [← hcEq] at this
    by_cases hEvenCase : p % 2 = 0 ∨ ∃ u ∈ C, p < (μ u).omega ∧ (μ u).omega % 2 = 0
    · obtain ⟨umax, humaxMem, humax⟩ := list_argmax_vj μ C hCne
      have hcMem : c ∈ C := by rw [hcEq]; exact (cycMax_spec G f₂ c).1
      have hgeC : vjLe (μ c) (μ umax) := humax c hcMem
      have hgtNu : vjLt (ν c) (μ umax) := vjLt_of_lt_of_le hgt hgeC
      have hqLeP : (G.prio umax).val ≤ p := hCmax umax humaxMem
      have hEvenU : (μ umax).omega % 2 = 0 ∧ p ≤ (μ umax).omega := by
        rcases hEvenCase with hp0 | ⟨u₀, hu₀Mem, hu₀Gt, hu₀Ev⟩
        · have hrew : prioReward (ν c).omega ≤ prioReward (μ umax).omega := by
            rcases vjLt_iff.mp hgtNu with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
            · exact Int.le_of_lt h1
            · rw [h1]; exact Int.le_refl _
            · rw [h1]; exact Int.le_refl _
          rw [hνC] at hrew
          dsimp only [prioReward] at hrew
          have hpB : (p % 2 == 0) = true := beq_iff_eq.mpr hp0
          rw [hpB, vj_ite_pos rfl] at hrew
          by_cases huEv : (μ umax).omega % 2 = 0
          · have h2 : ((μ umax).omega % 2 == 0) = true := beq_iff_eq.mpr huEv
            rw [h2, vj_ite_pos rfl] at hrew
            exact ⟨huEv, by omega⟩
          · have h2 : ¬ (((μ umax).omega % 2 == 0) = true) := fun h => huEv (beq_iff_eq.mp h)
            rw [vj_ite_neg h2] at hrew; omega
        · have hleU0 : vjLe (μ u₀) (μ umax) := humax u₀ hu₀Mem
          have hrew : prioReward (μ u₀).omega ≤ prioReward (μ umax).omega := by
            rcases vjLe_iff_lt_or_eq.mp hleU0 with hlt0 | heq0
            · rcases vjLt_iff.mp hlt0 with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
              · exact Int.le_of_lt h1
              · rw [h1]; exact Int.le_refl _
              · rw [h1]; exact Int.le_refl _
            · rw [heq0]; exact Int.le_refl _
          dsimp only [prioReward] at hrew
          have hu0B : ((μ u₀).omega % 2 == 0) = true := beq_iff_eq.mpr hu₀Ev
          rw [hu0B, vj_ite_pos rfl] at hrew
          by_cases huEv : (μ umax).omega % 2 = 0
          · have h2 : ((μ umax).omega % 2 == 0) = true := beq_iff_eq.mpr huEv
            rw [h2, vj_ite_pos rfl] at hrew; exact ⟨huEv, by omega⟩
          · have h2 : ¬ (((μ umax).omega % 2 == 0) = true) := fun h => huEv (beq_iff_eq.mp h)
            rw [vj_ite_neg h2] at hrew; omega
      have hneU : umax ≠ cycMax G f₁ umax := by
        intro heqMax
        have hmuEq := evalFun_cycMax G f₁ heqMax
        have hwEq : (μ umax).omega = (G.prio umax).val := by dsimp only [μ]; rw [hmuEq]
        have hpEq : p = (G.prio umax).val := by omega
        have huEqC : umax = c := hdist umax c hpEq.symm
        rw [huEqC] at hmuEq
        have hsame : μ c = ν c := by dsimp only [μ]; rw [hmuEq, hνC]
        rw [hsame] at hgt; exact vjLt_irrefl _ hgt
      have hqLtW : (G.prio umax).val < (μ umax).omega := by
        have : (G.prio umax).val ≠ (μ umax).omega := by
          intro hqeq
          dsimp only [μ, evalFun] at hqeq
          exact hneU (hdist _ _ hqeq)
        omega
      have hstepUp := (evalFun_stepUp hdist f₁ hneU).1
      have hWsame : (evalFun G f₁ (f₁ umax)).omega = (μ umax).omega := by
        dsimp only [μ]; rw [hstepUp]; rfl
      have hltStep : vjLt (μ umax) (μ (f₁ umax)) := by
        dsimp only [μ]
        rw [hstepUp]
        exact vjLt_stepUp_of_lt_even (G.prio umax).val (hWsame ▸ hqLtW) (hWsame ▸ hEvenU.1)
      have hsucc : vjLt (μ umax) (μ (f₂ umax)) := vjLt_of_lt_of_le hltStep (hstep umax)
      have hf2Mem : f₂ umax ∈ C := step_mem_cycList f₂ c humaxMem
      exact (vjLe_iff_not_lt.mp (humax (f₂ umax) hf2Mem)) hsucc
    · have hpOdd : p % 2 = 1 := by
        have := Nat.mod_lt p (by omega : 0 < 2)
        rcases (by omega : p % 2 = 0 ∨ p % 2 = 1) with hp0 | hp1
        · exact False.elim (hEvenCase (Or.inl hp0))
        · exact hp1
      have hNoEvenGt : ∀ u ∈ C, ¬ (p < (μ u).omega ∧ (μ u).omega % 2 = 0) :=
        fun u hu hbad => hEvenCase (Or.inr ⟨u, hu, hbad⟩)
      have hCne1 : c ≠ cycMax G f₁ c := by
        intro heq1
        have hmuEq := evalFun_cycMax G f₁ heq1
        have hsame : μ c = ν c := by dsimp only [μ]; rw [hmuEq, hνC]
        rw [hsame] at hgt
        exact vjLt_irrefl _ hgt
      have hwLtP : (μ (f₁ c)).omega < p := by
        have hstC := (evalFun_stepUp hdist f₁ hCne1).1
        have hwC : (μ (f₁ c)).omega = (μ c).omega := by dsimp only [μ]; rw [hstC]; rfl
        have hneC : (μ c).omega ≠ p := by
          intro heq
          dsimp only [μ, evalFun] at heq
          exact hCne1 (hdist _ _ heq.symm)
        have hrew : prioReward (ν c).omega ≤ prioReward (μ c).omega := by
          rcases vjLt_iff.mp hgt with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact Int.le_of_lt h1
          · rw [h1]; exact Int.le_refl _
          · rw [h1]; exact Int.le_refl _
        rw [hνC] at hrew
        dsimp only [prioReward] at hrew
        have hpF : ¬ ((p % 2 == 0) = true) := fun h => by have := beq_iff_eq.mp h; omega
        rw [vj_ite_neg hpF] at hrew
        have hcMem : c ∈ C := by rw [hcEq]; exact (cycMax_spec G f₂ c).1
        by_cases hwEv : (μ c).omega % 2 = 0
        · have hnotGt : ¬ (p < (μ c).omega) := fun hgt' => hNoEvenGt c hcMem ⟨hgt', hwEv⟩
          omega
        · have hwB : ¬ (((μ c).omega % 2 == 0) = true) := fun h => hwEv (beq_iff_eq.mp h)
          rw [vj_ite_neg hwB] at hrew; omega
      have hCstepLt : lexPairLt (aboveKey p (μ c)) (aboveKey p (μ (f₂ c))) := by
        have hstC := (evalFun_stepUp hdist f₁ hCne1)
        have hltAbv : lexPairLt (aboveKey p (μ c)) (aboveKey p (μ (f₁ c))) := by
          dsimp only [μ]
          rw [hstC.1]
          exact stepUp_aboveKey_odd_lt (G.prio c).isLt hpOdd hwLtP hstC.2.2
        exact lexPairLt_of_lt_of_le hltAbv (vjLe_imp_aboveKey_le p (hstep c))
      have hGenLe : ∀ u ∈ C, lexPairLe (aboveKey p (μ u)) (aboveKey p (μ (f₂ u))) := by
        intro u huMem
        have hstepU := vjLe_imp_aboveKey_le p (hstep u)
        by_cases huc : u = c
        · rw [huc]; rcases hCstepLt with h | ⟨h1, h2⟩
          · exact Or.inl h
          · exact Or.inr ⟨h1, Int.le_of_lt h2⟩
        · have hqLtP : (G.prio u).val < p := by
            have hle := hCmax u huMem
            have hne : (G.prio u).val ≠ p := fun heq => huc (hdist u c heq)
            omega
          by_cases huMax1 : u = cycMax G f₁ u
          · have heqAbv : aboveKey p (μ u) = aboveKey p (μ (f₁ u)) := by
              have h1 := evalFun_cycMax G f₁ huMax1
              have h2 := evalFun_cycMax_step_pathSet hdist f₁ huMax1
              have hwStep : (μ (f₁ u)).omega = (G.prio u).val := by
                dsimp only [μ, evalFun]; rw [cycMax_step hdist, ← huMax1]
              dsimp only [aboveKey, μ]
              rw [h1, h2, hwStep]
            rw [heqAbv]; exact hstepU
          · have hstU := evalFun_stepUp hdist f₁ huMax1
            have heqAbv : aboveKey p (μ u) = aboveKey p (μ (f₁ u)) := by
              dsimp only [μ]; rw [hstU.1]
              exact stepUp_aboveKey_eq hqLtP (G.prio u).isLt hstU.2.2
            rw [heqAbv]; exact hstepU
      have hLspec := cycPeriod_spec f₂ c
      have hPerL : stepN f₂ (cycPeriod f₂ c) c = c := by
        have hcMem : c ∈ C := by rw [hcEq]; exact (cycMax_spec G f₂ c).1
        dsimp only [C, cycList] at hcMem
        obtain ⟨k, _, hkEq⟩ := List.mem_map.mp hcMem
        have hper := (cycPeriod_spec f₂ c).2.2.1
        calc stepN f₂ (cycPeriod f₂ c) c
            = stepN f₂ (cycPeriod f₂ c) (stepN f₂ k (stepN f₂ V c)) := by rw [hkEq]
          _ = stepN f₂ (k + cycPeriod f₂ c) (stepN f₂ V c) := by
              rw [← stepN_add, Nat.add_comm]
          _ = stepN f₂ k (stepN f₂ (cycPeriod f₂ c) (stepN f₂ V c)) := by rw [stepN_add]
          _ = c := by rw [hper, hkEq]
      have hTele : ∀ m : Nat, 1 ≤ m →
          lexPairLt (aboveKey p (μ c)) (aboveKey p (μ (stepN f₂ m c))) := by
        intro m
        induction m with
        | zero => intro h0; omega
        | succ m ih =>
            intro _
            cases m with
            | zero => exact hCstepLt
            | succ m' =>
                have ih' := ih (by omega)
                have hmemM : stepN f₂ (m' + 1) c ∈ C := by
                  have hcMem : c ∈ C := by rw [hcEq]; exact (cycMax_spec G f₂ c).1
                  exact stepN_mem_cycList f₂ c hcMem (m' + 1)
                exact lexPairLt_of_lt_of_le ih' (hGenLe _ hmemM)
      have hContra := hTele (cycPeriod f₂ c) hLspec.1
      rw [hPerL] at hContra
      exact lexPairLt_irrefl _ hContra
  have hProp : ∀ k : Nat, ∀ y : Fin V, stepN f₂ k y = cycMax G f₂ y → vjLe (μ y) (ν y) := by
    intro k
    induction k with
    | zero =>
        intro y hy
        rw [stepN] at hy
        exact hCycMax y hy
    | succ k ih =>
        intro y hy
        by_cases hyEq : y = cycMax G f₂ y
        · exact hCycMax y hyEq
        · have hcEq := cycMax_step hdist f₂ y
          have hyStep : stepN f₂ k (f₂ y) = cycMax G f₂ (f₂ y) := by
            rw [hcEq, ← stepN_succ_inner]; exact hy
          have hIH : vjLe (μ (f₂ y)) (ν (f₂ y)) := ih (f₂ y) hyStep
          have hTrans : vjLe (μ (f₁ y)) (ν (f₂ y)) := vjLe_trans (hstep y) hIH
          have hνStep := evalFun_stepUp hdist f₂ hyEq
          by_cases hyEq1 : y = cycMax G f₁ y
          · have hμC := evalFun_cycMax G f₁ hyEq1
            have hq : (μ y).omega = (G.prio y).val := by dsimp only [μ]; rw [hμC]
            have hq1 : (μ (f₁ y)).omega = (G.prio y).val := by
              dsimp only [μ, evalFun]; rw [cycMax_step hdist, ← hyEq1]
            have hp : (ν y).omega = (ν (f₂ y)).omega := by dsimp only [ν]; rw [hνStep.1]; rfl
            have hneW : (G.prio y).val ≠ (ν (f₂ y)).omega := hνStep.2.1
            have hneRew : prioReward (μ y).omega ≠ prioReward (ν y).omega := fun heq => by
              have hw := prioReward_inj heq
              rw [hq, hp] at hw
              exact hneW hw
            have hleRew : prioReward (μ (f₁ y)).omega ≤ prioReward (ν (f₂ y)).omega := by
              rcases vjLe_iff_lt_or_eq.mp hTrans with hlt | heq
              · rcases vjLt_iff.mp hlt with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
                · exact Int.le_of_lt h1
                · rw [h1]; exact Int.le_refl _
                · rw [h1]; exact Int.le_refl _
              · rw [heq]; exact Int.le_refl _
            rw [hq1, ← hq, ← hp] at hleRew
            exact vjLe_iff_lt_or_eq.mpr (Or.inl (vjLt_iff.mpr (Or.inl (by omega))))
          · have hμStep := evalFun_stepUp hdist f₁ hyEq1
            dsimp only [μ, ν]
            rw [hμStep.1, hνStep.1]
            exact vjLe_stepUp_mono (G.prio y).val (G.prio y).isLt hTrans
              hμStep.2.1 hνStep.2.1 hμStep.2.2 hνStep.2.2
  intro v
  exact hProp (firstHitDist f₂ v (cycMax G f₂ v)) v (firstHitDist_spec G f₂ v).2.1

/-- Priority-shifted parity game (increasing every priority by `+1`), reversing Even/Odd preference. -/
def shiftPrioGame {V P : Nat} (G : ParityGame V P) : ParityGame V (P + 1) where
  owner := G.owner
  prio := fun v => ⟨(G.prio v).val + 1, by have := (G.prio v).isLt; omega⟩
  adj := G.adj
  has_succ := G.has_succ

/-- Priority-shifted VJ valuation corresponding to `shiftPrioGame`. -/
def shiftVal {P : Nat} (v : VJVal P) : VJVal (P + 1) where
  omega := v.omega + 1
  pathSet := fun r =>
    match r.val with
    | 0 => false
    | k + 1 => if h : k < P + 1 then v.pathSet ⟨k, h⟩ else false
  dist := v.dist

/-- `shiftPrioGame` preserves distinct priorities. -/
theorem shiftPrioGame_hasDistinctPrios {V P : Nat} {G : ParityGame V P}
    (hdist : HasDistinctPrios G) : HasDistinctPrios (shiftPrioGame G) := by
  intro u v h
  dsimp only [shiftPrioGame] at h
  exact hdist u v (by omega)

/-- `cycMax G₂ f x = cycMax G₁ f x` whenever `∀ v, (G₂.prio v).val = (G₁.prio v).val + 1`. -/
theorem cycMax_shiftPrio_eq {V P : Nat} (G₁ : ParityGame V P) (G₂ : ParityGame V (P + 1))
    (hprio : ∀ v : Fin V, (G₂.prio v).val = (G₁.prio v).val + 1)
    (f : Fin V → Fin V) (x : Fin V) :
    cycMax G₂ f x = cycMax G₁ f x := by
  dsimp only [cycMax]
  have aux : ∀ (l : List (Fin V)) (best : Fin V),
      maxPrioVertex G₂ l best = maxPrioVertex G₁ l best := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons u us ih =>
        intro best
        dsimp only [maxPrioVertex]
        have hcmp : ((G₂.prio best).val < (G₂.prio u).val) ↔
            ((G₁.prio best).val < (G₁.prio u).val) := by
          rw [hprio best, hprio u]; omega
        by_cases hlt : (G₁.prio best).val < (G₁.prio u).val
        · rw [vj_ite_pos (hcmp.mpr hlt), vj_ite_pos hlt]; exact ih u
        · rw [vj_ite_neg (fun h => hlt (hcmp.mp h)), vj_ite_neg hlt]; exact ih best
  exact aux (cycList f x) (stepN f V x)

/-- `cycMax (shiftPrioGame G) f x = cycMax G f x`. -/
theorem cycMax_shiftPrioGame {V P : Nat} (G : ParityGame V P) (f : Fin V → Fin V) (x : Fin V) :
    cycMax (shiftPrioGame G) f x = cycMax G f x :=
  cycMax_shiftPrio_eq G (shiftPrioGame G) (fun _ => rfl) f x

/-- Exact commutation between `evalFun` and any `+1`-priority-shifted game `G₂`. -/
theorem evalFun_shiftPrio_eq {V P : Nat} (G₁ : ParityGame V P) (G₂ : ParityGame V (P + 1))
    (hprio : ∀ v : Fin V, (G₂.prio v).val = (G₁.prio v).val + 1)
    (f : Fin V → Fin V) (x : Fin V) :
    evalFun G₂ f x = shiftVal (evalFun G₁ f x) := by
  dsimp only [evalFun, shiftVal]
  rw [cycMax_shiftPrio_eq G₁ G₂ hprio]
  congr 1
  · exact hprio (cycMax G₁ f x)
  · funext r
    cases hr : r.val with
    | zero =>
        have h1 : decide ((G₂.prio (cycMax G₁ f x)).val < 0) = false :=
          decide_eq_false (by rw [hprio]; omega)
        rw [h1, Bool.false_and]
    | succ k =>
        have hk : k < P + 1 := by have := r.isLt; omega
        dsimp only
        rw [dite_eq_left_of_eq_true (eq_true hk)]
        congr 1
        · exact decide_eq_decide.mpr (by rw [hprio]; omega)
        · congr 1; funext j; exact decide_eq_decide.mpr (by rw [hprio]; omega)

/-- Exact commutation between `evalFun` and `shiftPrioGame` / `shiftVal`. -/
theorem evalFun_shiftPrioGame {V P : Nat} (G : ParityGame V P) (f : Fin V → Fin V) (x : Fin V) :
    evalFun (shiftPrioGame G) f x = shiftVal (evalFun G f x) :=
  evalFun_shiftPrio_eq G (shiftPrioGame G) (fun _ => rfl) f x

/-- Helper relation: `pathSetWeight (shiftVal v).pathSet = -2 * pathSetWeight v.pathSet`. -/
private theorem pathSetWeight_shiftVal {P : Nat} (v : VJVal P) :
    pathSetWeight (shiftVal v).pathSet = -2 * pathSetWeight v.pathSet := by
  have aux : ∀ k : Nat,
      pathSetWeightUpTo (P + 1) (k + 1) (shiftVal v).pathSet =
        -2 * pathSetWeightUpTo P k v.pathSet := by
    intro k
    induction k with
    | zero =>
        dsimp only [pathSetWeightUpTo]
        rw [bitTerm_false (fun _ => rfl)]; simp
    | succ k ih =>
        have hlhs : pathSetWeightUpTo (P + 1) ((k + 1) + 1) (shiftVal v).pathSet =
            pathSetWeightUpTo (P + 1) (k + 1) (shiftVal v).pathSet +
              bitTerm (P + 1) (k + 1) (shiftVal v).pathSet := rfl
        have hrhs : pathSetWeightUpTo P (k + 1) v.pathSet =
            pathSetWeightUpTo P k v.pathSet + bitTerm P k v.pathSet := rfl
        rw [hlhs, hrhs, ih]
        have hbt : bitTerm (P + 1) (k + 1) (shiftVal v).pathSet = -2 * bitTerm P k v.pathSet := by
          by_cases hk : k < P + 1
          · have hkp1 : k + 1 < P + 1 + 1 := by omega
            cases hv : v.pathSet ⟨k, hk⟩ with
            | false =>
                have hs1 : (shiftVal v).pathSet ⟨k + 1, hkp1⟩ = false := by
                  dsimp only [shiftVal]; rw [dite_eq_left_of_eq_true (eq_true hk), hv]
                rw [bitTerm_false (fun _ => hs1), bitTerm_false (fun _ => hv)]; simp
            | true =>
                have hs1 : (shiftVal v).pathSet ⟨k + 1, hkp1⟩ = true := by
                  dsimp only [shiftVal]; rw [dite_eq_left_of_eq_true (eq_true hk), hv]
                rw [bitTerm_true hkp1 hs1, bitTerm_true hk hv]
                dsimp only [signedPrioWeight]
                have hpow : ((2 ^ (k + 1) : Nat) : Int) = 2 * ((2 ^ k : Nat) : Int) := by
                  rw [Nat.pow_succ, Nat.mul_comm, Int.natCast_mul]; rfl
                by_cases hev : k % 2 = 0
                · have h1 : (k % 2 == 0) = true := beq_iff_eq.mpr hev
                  have h2 : ¬ (((k + 1) % 2 == 0) = true) := fun h => by
                    have := beq_iff_eq.mp h; omega
                  rw [vj_ite_pos h1, vj_ite_neg h2, hpow]; omega
                · have h1 : ¬ ((k % 2 == 0) = true) := fun h => hev (beq_iff_eq.mp h)
                  have h2 : ((k + 1) % 2 == 0) = true := beq_iff_eq.mpr (by omega)
                  rw [vj_ite_neg h1, vj_ite_pos h2, hpow]; omega
          · rw [bitTerm_eq_neg (by omega : ¬ k + 1 < P + 1 + 1), bitTerm_eq_neg hk]; omega
        rw [hbt]; omega
  exact aux (P + 1)

/-- Shifting `VJVal` strictly reverses `vjLt`: `vjLt (shiftVal b) (shiftVal a) ↔ vjLt a b`. -/
theorem vjLt_shiftVal_iff {P : Nat} {a b : VJVal P} :
    vjLt (shiftVal b) (shiftVal a) ↔ vjLt a b := by
  have hrew : ∀ x y : Nat, prioReward (y + 1) < prioReward (x + 1) ↔ prioReward x < prioReward y := by
    intro x y
    dsimp only [prioReward]
    by_cases hx : x % 2 = 0 <;> by_cases hy : y % 2 = 0
    · have h1 : (x + 1) % 2 = 1 := by omega
      have h2 : (y + 1) % 2 = 1 := by omega
      simp [hx, hy, h1, h2]; try omega
    · have h1 : (x + 1) % 2 = 1 := by omega
      have h2 : (y + 1) % 2 = 0 := by omega
      simp [hx, hy, h1, h2]; try omega
    · have h1 : (x + 1) % 2 = 0 := by omega
      have h2 : (y + 1) % 2 = 1 := by omega
      simp [hx, hy, h1, h2]; try omega
    · have h1 : (x + 1) % 2 = 0 := by omega
      have h2 : (y + 1) % 2 = 0 := by omega
      simp [hx, hy, h1, h2]; try omega
  have hwt : ∀ x y : VJVal P,
      pathSetWeight (shiftVal y).pathSet < pathSetWeight (shiftVal x).pathSet ↔
        pathSetWeight x.pathSet < pathSetWeight y.pathSet := by
    intro x y; rw [pathSetWeight_shiftVal, pathSetWeight_shiftVal]; omega
  have hdist : ∀ x y : VJVal P,
      (x.omega = y.omega →
        (distScore (y.omega + 1) y.dist < distScore (x.omega + 1) x.dist ↔
          distScore x.omega x.dist < distScore y.omega y.dist)) := by
    intro x y hw
    dsimp only [distScore]; rw [hw]
    by_cases hy : y.omega % 2 = 0
    · have h1 : (y.omega + 1) % 2 = 1 := by omega
      simp [hy, h1]; try omega
    · have h1 : (y.omega + 1) % 2 = 0 := by omega
      simp [hy, h1]; try omega
  have hsEq : ∀ x y : VJVal P,
      (shiftVal y).pathSet = (shiftVal x).pathSet ↔ x.pathSet = y.pathSet := by
    intro x y
    constructor
    · intro h
      have := congrArg pathSetWeight h
      rw [pathSetWeight_shiftVal, pathSetWeight_shiftVal] at this
      exact (pathSetWeight_inj (by omega)).symm
    · intro h; dsimp only [shiftVal]; rw [h]
  rw [vjLt_iff, vjLt_iff]
  dsimp only [shiftVal]
  constructor
  · rintro (h1 | ⟨hw, h2⟩ | ⟨hw, hs, h3⟩)
    · exact Or.inl ((hrew a.omega b.omega).mp h1)
    · exact Or.inr (Or.inl ⟨(by omega : a.omega = b.omega), (hwt a b).mp h2⟩)
    · have hw' : a.omega = b.omega := by omega
      exact Or.inr (Or.inr ⟨hw', (hsEq a b).mp hs, (hdist a b hw').mp h3⟩)
  · rintro (h1 | ⟨hw, h2⟩ | ⟨hw, hs, h3⟩)
    · exact Or.inl ((hrew a.omega b.omega).mpr h1)
    · exact Or.inr (Or.inl ⟨(by omega : b.omega + 1 = a.omega + 1), (hwt a b).mpr h2⟩)
    · exact Or.inr (Or.inr ⟨(by omega : b.omega + 1 = a.omega + 1), (hsEq a b).mpr hs,
        (hdist a b hw).mpr h3⟩)

/-- Shifting `VJVal` strictly reverses `vjLe`: `vjLe (shiftVal b) (shiftVal a) ↔ vjLe a b`. -/
theorem vjLe_shiftVal_iff {P : Nat} {a b : VJVal P} :
    vjLe (shiftVal b) (shiftVal a) ↔ vjLe a b := by
  rw [vjLe_iff_not_lt, vjLe_iff_not_lt, vjLt_shiftVal_iff]

/-- **Dual Universal Monotone-Step Valuation Lemma (Odd Improvement Direction):**
if `∀ v, evalFun G f₁ (f₂ v) ≤ evalFun G f₁ (f₁ v)`, then `∀ v, evalFun G f₂ v ≤ evalFun G f₁ v`. -/
theorem evalFun_ge_of_step_le {V P : Nat} {G : ParityGame V P} (hdist : HasDistinctPrios G)
    (f₁ f₂ : Fin V → Fin V)
    (hstep : ∀ v : Fin V, vjLe (evalFun G f₁ (f₂ v)) (evalFun G f₁ (f₁ v))) :
    ∀ v : Fin V, vjLe (evalFun G f₂ v) (evalFun G f₁ v) := by
  have hs := evalFun_le_of_step_le (shiftPrioGame_hasDistinctPrios hdist) f₁ f₂ (fun v => by
    rw [evalFun_shiftPrioGame, evalFun_shiftPrioGame, vjLe_shiftVal_iff]
    exact hstep v)
  intro v
  have hv := hs v
  rwa [evalFun_shiftPrioGame, evalFun_shiftPrioGame, vjLe_shiftVal_iff] at hv

/-- Universal monotone-step valuation lemma for positional strategy pairs `(σ₁, τ₁)` and `(σ₂, τ₂)`. -/
theorem vj_val_le_of_step_le {V P : Nat} {G : ParityGame V P} (hdist : HasDistinctPrios G)
    (σ₁ σ₂ : EvenPosStrat V) (τ₁ τ₂ : OddPosStrat V)
    (hstep : ∀ v : Fin V,
      vjLe (evalPair G σ₁ τ₁ (stepBoth G σ₁ τ₁ v)) (evalPair G σ₁ τ₁ (stepBoth G σ₂ τ₂ v))) :
    ∀ v : Fin V, vjLe (evalPair G σ₁ τ₁ v) (evalPair G σ₂ τ₂ v) :=
  evalFun_le_of_step_le hdist (stepBoth G σ₁ τ₁) (stepBoth G σ₂ τ₂) hstep

/-- Dual monotone-step valuation lemma for Odd downward improvement. -/
theorem vj_val_le_of_step_le_dual {V P : Nat} {G : ParityGame V P} (hdist : HasDistinctPrios G)
    (σ₁ σ₂ : EvenPosStrat V) (τ₁ τ₂ : OddPosStrat V)
    (hstep : ∀ v : Fin V,
      vjLe (evalPair G σ₁ τ₁ (stepBoth G σ₂ τ₂ v)) (evalPair G σ₁ τ₁ (stepBoth G σ₁ τ₁ v))) :
    ∀ v : Fin V, vjLe (evalPair G σ₂ τ₂ v) (evalPair G σ₁ τ₁ v) :=
  evalFun_ge_of_step_le hdist (stepBoth G σ₁ τ₁) (stepBoth G σ₂ τ₂) hstep

/-! ## Section 4: Best Odd Responses, Improvement Progress, Termination, & Optimality -/

/-- An Odd positional strategy `τ` is a best response to `σ` when it is valid and minimizes
the induced `evalPair G σ τ` valuation among all legal outgoing moves at every Odd vertex. -/
def IsBestOddResponse {V P : Nat} (G : ParityGame V P) (σ : EvenPosStrat V)
    (τ : OddPosStrat V) : Prop :=
  ValidOddStrat G τ ∧
    ∀ v : Fin V, G.owner v = true → ∀ u : Fin V, G.adj v u = true →
      vjLe (evalPair G σ τ (τ v)) (evalPair G σ τ u)

/-- Any best Odd response `τ` to `σ` dominates every valid Odd response `τ'` pointwise (`≤`). -/
theorem bestOddResponse_le {V P : Nat} {G : ParityGame V P} (hdist : HasDistinctPrios G)
    {σ : EvenPosStrat V} {τ τ' : OddPosStrat V}
    (hbest : IsBestOddResponse G σ τ) (hval : ValidOddStrat G τ') :
    ∀ v : Fin V, vjLe (evalPair G σ τ v) (evalPair G σ τ' v) := by
  refine vj_val_le_of_step_le hdist σ σ τ τ' (fun v => ?_)
  dsimp only [stepBoth]
  cases hown : G.owner v with
  | false => exact vjLe_refl _
  | true => exact hbest.2 v hown (τ' v) (hval v hown)

/-- **Uniqueness of Best-Response Valuations (Vöge–Jurdziński 2000):**
all best Odd responses to `σ` induce the exact same vertex valuation `evalPair G σ τ` and the
exact same successor valuation `evalPair G σ τ (stepBoth G σ τ v)`. -/
theorem bestOddResponse_val_unique {V P : Nat} {G : ParityGame V P} (hdist : HasDistinctPrios G)
    {σ : EvenPosStrat V} {τ₁ τ₂ : OddPosStrat V}
    (h1 : IsBestOddResponse G σ τ₁) (h2 : IsBestOddResponse G σ τ₂) :
    evalPair G σ τ₁ = evalPair G σ τ₂ ∧
    ∀ v : Fin V, evalPair G σ τ₁ (stepBoth G σ τ₁ v) = evalPair G σ τ₂ (stepBoth G σ τ₂ v) := by
  have hle1 : ∀ v, vjLe (evalPair G σ τ₁ v) (evalPair G σ τ₂ v) :=
    bestOddResponse_le hdist h1 h2.1
  have hle2 : ∀ v, vjLe (evalPair G σ τ₂ v) (evalPair G σ τ₁ v) :=
    bestOddResponse_le hdist h2 h1.1
  have heq : evalPair G σ τ₁ = evalPair G σ τ₂ := by
    funext v; exact vjLe_antisymm (hle1 v) (hle2 v)
  refine ⟨heq, fun v => ?_⟩
  dsimp only [stepBoth]
  cases hown : G.owner v with
  | false => exact congrFun heq (σ v)
  | true =>
      have ha : vjLe (evalPair G σ τ₁ (τ₁ v)) (evalPair G σ τ₂ (τ₂ v)) := by
        rw [← heq]; exact h1.2 v hown (τ₂ v) (h2.1 v hown)
      have hb : vjLe (evalPair G σ τ₂ (τ₂ v)) (evalPair G σ τ₁ (τ₁ v)) := by
        rw [heq]; exact h2.2 v hown (τ₁ v) (h1.1 v hown)
      exact vjLe_antisymm ha hb

/-- Lexicographic pair comparison on `VJVal P × VJVal P` (`(val, succVal)`). -/
def pairCmp {P : Nat} (a b : VJVal P × VJVal P) : Ordering :=
  match vjCmp a.1 b.1 with
  | .eq => vjCmp a.2 b.2
  | o => o

/-- Strict pair ordering `a < b`. -/
def pairLt {P : Nat} (a b : VJVal P × VJVal P) : Prop :=
  vjLt a.1 b.1 ∨ (a.1 = b.1 ∧ vjLt a.2 b.2)

/-- Non-strict pair ordering `a ≤ b`. -/
def pairLe {P : Nat} (a b : VJVal P × VJVal P) : Prop :=
  vjLt a.1 b.1 ∨ (a.1 = b.1 ∧ vjLe a.2 b.2)

/-- Equivalence between `pairCmp a b = .lt` and `pairLt a b`. -/
theorem pairCmp_lt_iff {P : Nat} {a b : VJVal P × VJVal P} :
    pairCmp a b = .lt ↔ pairLt a b := by
  dsimp only [pairCmp, pairLt]
  cases h1 : vjCmp a.1 b.1 with
  | lt => simp [show vjLt a.1 b.1 from h1]
  | eq =>
      have heq := vjCmp_eq_iff.mp h1
      have hne : ¬ vjLt a.1 b.1 := fun h => by rw [heq] at h; exact vjLt_irrefl _ h
      have hnot : vjLt a.1 b.1 ↔ False := ⟨hne, False.elim⟩
      rw [hnot, false_or, heq]; simp [vjLt]
  | gt =>
      have hgt := vjCmp_gt_iff.mp h1
      simp [vjLt_asymm hgt, show a.1 ≠ b.1 from fun heq => by
        rw [heq] at hgt; exact vjLt_irrefl _ hgt]

/-- Equivalence between `pairCmp a b = .eq` and `a = b`. -/
theorem pairCmp_eq_iff {P : Nat} {a b : VJVal P × VJVal P} :
    pairCmp a b = .eq ↔ a = b := by
  dsimp only [pairCmp]
  cases h1 : vjCmp a.1 b.1 with
  | lt => simp [show a ≠ b from fun h => by subst h; exact vjLt_irrefl _ h1]
  | gt =>
      have hgt := vjCmp_gt_iff.mp h1
      simp [show a ≠ b from fun h => by subst h; exact vjLt_irrefl _ hgt]
  | eq =>
      have heq1 := vjCmp_eq_iff.mp h1
      rw [vjCmp_eq_iff]
      cases a; cases b; simp only at heq1 ⊢; constructor
      · intro h; simp [heq1, h]
      · intro h; cases h; rfl

/-- Total lexicographic comparison on lists. -/
def listCmp {α : Type _} (cmp : α → α → Ordering) : List α → List α → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: as, b :: bs =>
      match cmp a b with
      | .eq => listCmp cmp as bs
      | o => o

/-- Strict `listCmp` progress when one coordinate strictly improves and no coordinate worsens. -/
theorem listCmp_pair_lt_of_pointwise {α : Type _} {P : Nat} (f g : α → VJVal P × VJVal P) :
    ∀ l : List α,
      (∀ x ∈ l, pairLe (f x) (g x)) →
      (∃ x ∈ l, pairLt (f x) (g x)) →
      listCmp pairCmp (l.map f) (l.map g) = .lt
  | [], _, ⟨_, h, _⟩ => by cases h
  | x :: xs, hle, ⟨z, hz, hlt⟩ => by
      dsimp only [List.map, listCmp]
      have hxLe := hle x List.mem_cons_self
      have hxsLe : ∀ y ∈ xs, pairLe (f y) (g y) := fun y hy => hle y (List.mem_cons_of_mem x hy)
      rcases List.mem_cons.mp hz with rfl | hzXs
      · rw [pairCmp_lt_iff.mpr hlt]
      · cases hc : pairCmp (f z) (g z) with
        | lt =>
            cases hx : pairCmp (f x) (g x) with
            | lt => rfl
            | eq => exact listCmp_pair_lt_of_pointwise f g xs hxsLe ⟨z, hzXs, hlt⟩
            | gt =>
                dsimp only [pairLe, pairCmp] at hxLe hx
                rcases hxLe with h1 | ⟨he1, h2⟩
                · rw [h1] at hx; cases hx
                · rw [vjCmp_eq_iff.mpr he1] at hx; dsimp only at hx
                  exact False.elim ((vjLe_iff_not_lt.mp h2) (vjCmp_gt_iff.mp hx))
        | eq => exact False.elim (by rw [pairCmp_lt_iff.mpr hlt] at hc; cases hc)
        | gt => exact False.elim (by rw [pairCmp_lt_iff.mpr hlt] at hc; cases hc)

/-- Irreflexivity of `listCmp pairCmp`. -/
theorem listCmp_pair_irrefl {P : Nat} : ∀ l : List (VJVal P × VJVal P), listCmp pairCmp l l = .eq
  | [] => rfl
  | a :: as => by
      dsimp only [listCmp]
      rw [pairCmp_eq_iff.mpr rfl]
      exact listCmp_pair_irrefl as

/-- Flip law for `listCmp pairCmp`. -/
theorem listCmp_pair_gt_iff {P : Nat} :
    ∀ (l₁ l₂ : List (VJVal P × VJVal P)),
      listCmp pairCmp l₁ l₂ = .gt ↔ listCmp pairCmp l₂ l₁ = .lt
  | [], [] => by simp [listCmp]
  | [], _ :: _ => by simp [listCmp]
  | _ :: _, [] => by simp [listCmp]
  | a :: as, b :: bs => by
      dsimp only [listCmp]
      have hflip : ∀ x y : VJVal P × VJVal P, pairCmp x y = .gt ↔ pairCmp y x = .lt := by
        intro x y
        rw [pairCmp_lt_iff]
        dsimp only [pairCmp, pairLt]
        cases ha : vjCmp x.1 y.1 <;> cases hb : vjCmp y.1 x.1
        · exact False.elim (vjLt_asymm ha hb)
        · have := vjCmp_eq_iff.mp hb; rw [this] at ha; exact False.elim (vjLt_irrefl _ ha)
        · have hna : ¬ vjLt y.1 x.1 := vjLt_asymm ha
          have hne : y.1 ≠ x.1 := fun h => by rw [h] at ha; exact vjLt_irrefl _ ha
          simp [hna, hne]
        · have := vjCmp_eq_iff.mp ha; rw [this] at hb; exact False.elim (vjLt_irrefl _ hb)
        · have := vjCmp_eq_iff.mp ha
          constructor
          · intro h; refine Or.inr ⟨this.symm, ?_⟩
            exact vjCmp_gt_iff.mp h
          · rintro (h | ⟨_, h⟩)
            · rw [this] at h; exact False.elim (vjLt_irrefl _ h)
            · exact vjCmp_gt_iff.mpr h
        · have := vjCmp_gt_iff.mp hb; have heq := vjCmp_eq_iff.mp ha
          rw [heq] at this; exact False.elim (vjLt_irrefl _ this)
        · have hgt := vjCmp_gt_iff.mp ha
          exact ⟨fun _ => Or.inl hgt, fun _ => rfl⟩
        · have := vjCmp_eq_iff.mp hb; rw [this] at ha
          exact False.elim (vjLt_irrefl _ (vjCmp_gt_iff.mp ha))
        · have := vjCmp_gt_iff.mp ha; have := vjCmp_gt_iff.mp hb
          exact False.elim (vjLt_asymm ‹_› ‹_›)
      have heqFlip : pairCmp a b = .eq ↔ pairCmp b a = .eq := by
        rw [pairCmp_eq_iff, pairCmp_eq_iff, eq_comm]
      cases hc1 : pairCmp a b with
      | lt =>
          have h2 : pairCmp b a = .gt := (hflip b a).mpr hc1
          rw [h2]; simp
      | gt =>
          have h2 : pairCmp b a = .lt := (hflip a b).mp hc1
          rw [h2]; simp
      | eq =>
          have h2 : pairCmp b a = .eq := heqFlip.mp hc1
          rw [h2]; exact listCmp_pair_gt_iff as bs

/-- Transitivity of `listCmp pairCmp` `.lt`. -/
theorem listCmp_pair_lt_trans {P : Nat} :
    ∀ {l₁ l₂ l₃ : List (VJVal P × VJVal P)},
      listCmp pairCmp l₁ l₂ = .lt → listCmp pairCmp l₂ l₃ = .lt → listCmp pairCmp l₁ l₃ = .lt
  | [], [], [], h1, _ => by cases h1
  | [], _ :: _, [], _, h2 => by cases h2
  | [], _ :: _, _ :: _, _, _ => rfl
  | _ :: _, [], _, h1, _ => by cases h1
  | _ :: _, _ :: _, [], _, h2 => by cases h2
  | a :: as, b :: bs, c :: cs, h1, h2 => by
      dsimp only [listCmp] at h1 h2 ⊢
      have hpair_trans : ∀ {x y z : VJVal P × VJVal P},
          pairCmp x y = .lt → pairCmp y z = .lt → pairCmp x z = .lt := by
        intro x y z hxy hyz
        rw [pairCmp_lt_iff] at hxy hyz ⊢
        rcases hxy with hx | ⟨hx1, hx2⟩ <;> rcases hyz with hy | ⟨hy1, hy2⟩
        · exact Or.inl (vjLt_trans hx hy)
        · exact Or.inl (hy1 ▸ hx)
        · exact Or.inl (hx1 ▸ hy)
        · exact Or.inr ⟨hx1.trans hy1, vjLt_trans hx2 hy2⟩
      cases hab : pairCmp a b with
      | lt =>
          cases hbc : pairCmp b c with
          | lt => rw [hpair_trans hab hbc]
          | eq => have heq := pairCmp_eq_iff.mp hbc; rw [← heq, hab]
          | gt => rw [hbc] at h2; cases h2
      | eq =>
          rw [hab] at h1; dsimp only at h1
          have heq := pairCmp_eq_iff.mp hab; subst heq
          cases hbc : pairCmp a c with
          | lt => rfl
          | eq =>
              rw [hbc] at h2; dsimp only at h2
              exact listCmp_pair_lt_trans h1 h2
          | gt => rw [hbc] at h2; cases h2
      | gt => rw [hab] at h1; cases h1

/-- Equivalence of `isValidEvenStrat` and `ValidEvenStrat`. -/
theorem isValidEvenStrat_iff {V P : Nat} {G : ParityGame V P} {σ : EvenPosStrat V} :
    isValidEvenStrat G σ = true ↔ ValidEvenStrat G σ := by
  dsimp only [isValidEvenStrat, ValidEvenStrat]
  rw [List.all_eq_true]
  constructor
  · intro h v hv
    have h1 := h v (List.mem_finRange v)
    rw [hv, Bool.false_or] at h1
    exact h1
  · intro h v _
    cases hv : G.owner v
    · simp [h v hv]
    · simp

/-- Equivalence of `isValidOddStrat` and `ValidOddStrat`. -/
theorem isValidOddStrat_iff {V P : Nat} {G : ParityGame V P} {τ : OddPosStrat V} :
    isValidOddStrat G τ = true ↔ ValidOddStrat G τ := by
  dsimp only [isValidOddStrat, ValidOddStrat]
  rw [List.all_eq_true]
  constructor
  · intro h v hv
    have h1 := h v (List.mem_finRange v)
    rw [hv, Bool.not_true, Bool.false_or] at h1
    exact h1
  · intro h v _
    cases hv : G.owner v
    · simp
    · simp [h v hv]

/-- Enumeration of all functions `Fin n → Fin V`. -/
def allFinFuns : (n V : Nat) → List (Fin n → Fin V)
  | 0, _ => [fun x => Fin.elim0 x]
  | n + 1, V =>
      (List.finRange V).flatMap fun y =>
        (allFinFuns n V).map fun f x =>
          if h : x.val < n then f ⟨x.val, h⟩ else y

/-- Completeness: every function `f : Fin n → Fin V` appears in `allFinFuns n V`. -/
theorem mem_allFinFuns : ∀ (n V : Nat) (f : Fin n → Fin V), f ∈ allFinFuns n V
  | 0, V, f => by
      dsimp only [allFinFuns]
      have heq : f = (fun x => Fin.elim0 x) := funext (fun x => Fin.elim0 x)
      rw [heq]; exact List.mem_cons_self
  | n + 1, V, f => by
      dsimp only [allFinFuns]
      let y : Fin V := f ⟨n, Nat.lt_succ_self n⟩
      let f' : Fin n → Fin V := fun x => f ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩
      have hf' : f' ∈ allFinFuns n V := mem_allFinFuns n V f'
      refine List.mem_flatMap.mpr ⟨y, List.mem_finRange y, List.mem_map.mpr ⟨f', hf', ?_⟩⟩
      funext x
      by_cases hx : x.val < n
      · rw [dite_eq_left_of_eq_true (eq_true hx)]
      · rw [dite_eq_right_of_eq_false (eq_false hx)]
        exact congrArg f (Fin.ext (show (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)).val = x.val by
          dsimp; have hlt := x.isLt; omega))

/-- Explicit valid default Odd strategy via first legal edge lookup. -/
def defaultOddStrat {V P : Nat} (G : ParityGame V P) : OddPosStrat V :=
  fun v =>
    match (List.finRange V).find? (fun u => G.adj v u) with
    | some u => u
    | none => v

/-- `defaultOddStrat G` is always a valid Odd strategy. -/
theorem defaultOddStrat_valid {V P : Nat} (G : ParityGame V P) : ValidOddStrat G (defaultOddStrat G) := by
  intro v _
  dsimp only [defaultOddStrat]
  cases hf : (List.finRange V).find? (fun u => G.adj v u) with
  | some u => exact vj_find_some hf
  | none =>
      obtain ⟨u, hu⟩ := G.has_succ v
      have hbad := vj_find_none hf u
      rw [hu] at hbad; cases hbad

/-- Explicit valid default Even strategy via first legal edge lookup. -/
def defaultEvenStrat {V P : Nat} (G : ParityGame V P) : EvenPosStrat V :=
  fun v =>
    match (List.finRange V).find? (fun u => G.adj v u) with
    | some u => u
    | none => v

/-- `defaultEvenStrat G` is always a valid Even strategy. -/
theorem defaultEvenStrat_valid {V P : Nat} (G : ParityGame V P) : ValidEvenStrat G (defaultEvenStrat G) := by
  intro v _
  dsimp only [defaultEvenStrat]
  cases hf : (List.finRange V).find? (fun u => G.adj v u) with
  | some u => exact vj_find_some hf
  | none =>
      obtain ⟨u, hu⟩ := G.has_succ v
      have hbad := vj_find_none hf u
      rw [hu] at hbad; cases hbad

/-- Canonical combined valuation-and-successor list vector `(val, succVal)` across all vertices. -/
def strategyKeyVec {V P : Nat} (G : ParityGame V P) (σ : EvenPosStrat V) (τ : OddPosStrat V) :
    List (VJVal P × VJVal P) :=
  (List.finRange V).map (fun v => (evalPair G σ τ v, evalPair G σ τ (stepBoth G σ τ v)))

/-- Extremum selector over a non-empty list using a three-way ordering comparator. -/
private def extListAux {α β : Type _} (cmp : β → β → Ordering) (key : α → β) :
    α → List α → α
  | best, [] => best
  | best, x :: xs =>
      let best' := if cmp (key x) (key best) == .lt then x else best
      extListAux cmp key best' xs

/-- Directional list comparator (`flip = false` minimizes, `flip = true` maximizes wrt `listCmp pairCmp`). -/
private def dirListCmp {P : Nat} (flip : Bool) (a b : List (VJVal P × VJVal P)) : Ordering :=
  if flip then listCmp pairCmp b a else listCmp pairCmp a b

/-- Equality characterization for `listCmp pairCmp`. -/
theorem listCmp_pair_eq_iff {P : Nat} :
    ∀ (l₁ l₂ : List (VJVal P × VJVal P)), listCmp pairCmp l₁ l₂ = .eq ↔ l₁ = l₂
  | [], [] => by simp [listCmp]
  | [], _ :: _ => by simp [listCmp]
  | _ :: _, [] => by simp [listCmp]
  | a :: as, b :: bs => by
      dsimp only [listCmp]
      cases h : pairCmp a b with
      | lt =>
          have hne : a ≠ b := fun he => by subst he; rw [pairCmp_eq_iff.mpr rfl] at h; cases h
          simp [hne]
      | gt =>
          have hne : a ≠ b := fun he => by subst he; rw [pairCmp_eq_iff.mpr rfl] at h; cases h
          simp [hne]
      | eq =>
          rw [pairCmp_eq_iff.mp h, listCmp_pair_eq_iff as bs]
          simp

/-- Non-strict transitivity `≠ .gt` for `listCmp pairCmp`. -/
theorem listCmp_pair_le_trans {P : Nat} {l₁ l₂ l₃ : List (VJVal P × VJVal P)}
    (h12 : listCmp pairCmp l₁ l₂ ≠ .gt) (h23 : listCmp pairCmp l₂ l₃ ≠ .gt) :
    listCmp pairCmp l₁ l₃ ≠ .gt := by
  cases h1 : listCmp pairCmp l₁ l₂ <;> rw [h1] at h12
  · cases h2 : listCmp pairCmp l₂ l₃ <;> rw [h2] at h23
    · rw [listCmp_pair_lt_trans h1 h2]; decide
    · have he := (listCmp_pair_eq_iff l₂ l₃).mp h2; subst he; rw [h1]; decide
    · cases h23 rfl
  · have he := (listCmp_pair_eq_iff l₁ l₂).mp h1; subst he; exact h23
  · cases h12 rfl

/-- Directional irreflexivity (`dirListCmp flip a a = .eq`). -/
private theorem dirListCmp_irrefl {P : Nat} (flip : Bool) (a : List (VJVal P × VJVal P)) :
    dirListCmp flip a a = .eq := by
  cases flip <;> simp [dirListCmp, listCmp_pair_irrefl]

/-- Directional flip law (`dirListCmp flip a b = .gt ↔ dirListCmp flip b a = .lt`). -/
private theorem dirListCmp_gt_iff {P : Nat} (flip : Bool) (a b : List (VJVal P × VJVal P)) :
    dirListCmp flip a b = .gt ↔ dirListCmp flip b a = .lt := by
  cases flip <;> simp [dirListCmp, listCmp_pair_gt_iff]

/-- Directional transitivity (`≠ .gt`). -/
private theorem dirListCmp_le_trans {P : Nat} (flip : Bool) {a b c : List (VJVal P × VJVal P)}
    (h1 : dirListCmp flip a b ≠ .gt) (h2 : dirListCmp flip b c ≠ .gt) :
    dirListCmp flip a c ≠ .gt := by
  cases flip <;> simp [dirListCmp] at h1 h2 ⊢
  · exact listCmp_pair_le_trans h1 h2
  · exact listCmp_pair_le_trans h2 h1

/-- Unified extremum specification for `extListAux` under `dirListCmp flip`. -/
private theorem extListAux_spec {α : Type _} {P : Nat} (flip : Bool)
    (key : α → List (VJVal P × VJVal P)) :
    ∀ (xs : List α) (best : α),
      let m := extListAux (dirListCmp flip) key best xs
      m ∈ best :: xs ∧ dirListCmp flip (key m) (key best) ≠ .gt ∧
      ∀ x ∈ xs, dirListCmp flip (key m) (key x) ≠ .gt
  | [], best => ⟨List.mem_cons_self,
      by dsimp only [extListAux]; rw [dirListCmp_irrefl]; decide, fun _ h => by cases h⟩
  | x :: xs, best => by
      dsimp only [extListAux]
      let best' := if dirListCmp flip (key x) (key best) == .lt then x else best
      obtain ⟨hmMem, hmB, hmXs⟩ := extListAux_spec flip key xs best'
      have hbMem : best' ∈ best :: x :: xs := by
        dsimp only [best']; split
        · exact List.mem_cons_of_mem best List.mem_cons_self
        · exact List.mem_cons_self
      have hmResMem : extListAux (dirListCmp flip) key best' xs ∈ best :: x :: xs := by
        rcases List.mem_cons.mp hmMem with heq | hrest
        · rw [heq]; exact hbMem
        · exact List.mem_cons_of_mem best (List.mem_cons_of_mem x hrest)
      have hbBest : dirListCmp flip (key best') (key best) ≠ .gt := by
        dsimp only [best']
        by_cases hlt : dirListCmp flip (key x) (key best) = .lt
        · rw [vj_ite_pos (beq_iff_eq.mpr hlt), hlt]; decide
        · rw [vj_ite_neg (fun h => hlt (beq_iff_eq.mp h)), dirListCmp_irrefl]; decide
      have hbX : dirListCmp flip (key best') (key x) ≠ .gt := by
        dsimp only [best']
        by_cases hlt : dirListCmp flip (key x) (key best) = .lt
        · rw [vj_ite_pos (beq_iff_eq.mpr hlt), dirListCmp_irrefl]; decide
        · rw [vj_ite_neg (fun h => hlt (beq_iff_eq.mp h))]
          exact fun hg => hlt ((dirListCmp_gt_iff flip (key best) (key x)).mp hg)
      refine ⟨hmResMem, dirListCmp_le_trans flip hmB hbBest, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hyXs
      · exact dirListCmp_le_trans flip hmB hbX
      · exact hmXs y hyXs

/-- **Existence of Best Odd Response (Vöge–Jurdziński 2000):**
on any distinct-priority parity game and any Even strategy `σ`, a valid best Odd response `τ`
exists. -/
theorem bestOddResponse_exists {V P : Nat} {G : ParityGame V P} (hdist : HasDistinctPrios G)
    (σ : EvenPosStrat V) : ∃ τ : OddPosStrat V, IsBestOddResponse G σ τ := by
  let xs := (allFinFuns V V).filter (isValidOddStrat G)
  let best := defaultOddStrat G
  let τ := extListAux (dirListCmp false) (strategyKeyVec G σ) best xs
  have hspec := extListAux_spec false (strategyKeyVec G σ) xs best
  have hτValid : ValidOddStrat G τ := by
    rcases List.mem_cons.mp hspec.1 with heq | hmemXs
    · dsimp only [τ]; rw [heq]; exact defaultOddStrat_valid G
    · exact isValidOddStrat_iff.mp ((List.mem_filter.mp hmemXs).2)
  refine ⟨τ, hτValid, fun v hown u hadj => ?_⟩
  refine vjLe_iff_not_lt.mpr (fun hlt => ?_)
  let τ' : OddPosStrat V := fun x => if x = v then u else τ x
  have hτ'Valid : ValidOddStrat G τ' := by
    intro w hw
    dsimp only [τ']
    by_cases hwv : w = v
    · subst hwv; rw [vj_ite_pos rfl]; exact hadj
    · rw [vj_ite_neg hwv]; exact hτValid w hw
  have hτ'In : τ' ∈ xs :=
    List.mem_filter.mpr ⟨mem_allFinFuns V V τ', isValidOddStrat_iff.mpr hτ'Valid⟩
  have hmin := hspec.2.2 τ' hτ'In
  dsimp only [dirListCmp] at hmin
  have hstep : ∀ w : Fin V,
      vjLe (evalPair G σ τ (stepBoth G σ τ' w)) (evalPair G σ τ (stepBoth G σ τ w)) := by
    intro w
    dsimp only [stepBoth]
    cases hwOwn : G.owner w with
    | false => exact vjLe_refl _
    | true =>
        dsimp only [τ']
        by_cases hwv : w = v
        · subst hwv; rw [vj_ite_pos rfl]; exact vjLe_iff_lt_or_eq.mpr (Or.inl hlt)
        · rw [vj_ite_neg hwv]; exact vjLe_refl _
  have hleVal : ∀ w : Fin V, vjLe (evalPair G σ τ' w) (evalPair G σ τ w) :=
    vj_val_le_of_step_le_dual hdist σ σ τ τ' hstep
  have hpairLe : ∀ w ∈ List.finRange V,
      pairLe (evalPair G σ τ' w, evalPair G σ τ' (stepBoth G σ τ' w))
        (evalPair G σ τ w, evalPair G σ τ (stepBoth G σ τ w)) := by
    intro w _
    dsimp only [pairLe]
    rcases vjLe_iff_lt_or_eq.mp (hleVal w) with hwlt | hweq
    · exact Or.inl hwlt
    · refine Or.inr ⟨hweq, vjLe_trans ?_ (hstep w)⟩
      exact hleVal (stepBoth G σ τ' w)
  have hpairLtV :
      pairLt (evalPair G σ τ' v, evalPair G σ τ' (stepBoth G σ τ' v))
        (evalPair G σ τ v, evalPair G σ τ (stepBoth G σ τ v)) := by
    dsimp only [pairLt]
    rcases vjLe_iff_lt_or_eq.mp (hleVal v) with hvlt | hveq
    · exact Or.inl hvlt
    · refine Or.inr ⟨hveq, ?_⟩
      have hs1 : stepBoth G σ τ' v = u := by
        dsimp only [stepBoth, τ']; rw [hown]; simp
      have hs2 : stepBoth G σ τ v = τ v := by
        dsimp only [stepBoth]; rw [hown]; simp
      rw [hs1, hs2]
      exact vjLt_of_le_of_lt (hleVal u) hlt
  have hcmpLt : listCmp pairCmp (strategyKeyVec G σ τ') (strategyKeyVec G σ τ) = .lt :=
    listCmp_pair_lt_of_pointwise _ _ (List.finRange V) hpairLe
      ⟨v, List.mem_finRange v, hpairLtV⟩
  have hgt : listCmp pairCmp (strategyKeyVec G σ τ) (strategyKeyVec G σ τ') = .gt :=
    (listCmp_pair_gt_iff _ _).mpr hcmpLt
  exact hmin hgt

/-- Profitable Even strategy improvement step `σ → σ'` relative to a best Odd response `τ`:
no Even vertex loses value and at least one Even vertex strictly improves against `τ`. -/
def ProfitableEvenStep {V P : Nat} (G : ParityGame V P)
    (σ σ' : EvenPosStrat V) : Prop :=
  ValidEvenStrat G σ' ∧
    ∃ τ : OddPosStrat V, IsBestOddResponse G σ τ ∧
      (∀ v : Fin V, G.owner v = false →
        vjLe (evalPair G σ τ (σ v)) (evalPair G σ τ (σ' v))) ∧
      (∃ v : Fin V, G.owner v = false ∧
        vjLt (evalPair G σ τ (σ v)) (evalPair G σ τ (σ' v)))

/-- Simultaneous all-profitable-vertices best-neighbor Even switch policy (`switch_all`). -/
def IsSwitchAllStep {V P : Nat} (G : ParityGame V P)
    (σ σ' : EvenPosStrat V) : Prop :=
  ValidEvenStrat G σ' ∧
    ∃ τ : OddPosStrat V, IsBestOddResponse G σ τ ∧
      (∀ v : Fin V, G.owner v = false →
        (∀ u : Fin V, G.adj v u = true → vjLe (evalPair G σ τ u) (evalPair G σ τ (σ' v))) ∧
        (vjLe (evalPair G σ τ (σ' v)) (evalPair G σ τ (σ v)) → σ' v = σ v)) ∧
      (∃ v : Fin V, G.owner v = false ∧
        vjLt (evalPair G σ τ (σ v)) (evalPair G σ τ (σ' v)))

/-- Single-vertex profitable Even switch policy (`single_switch`). -/
def IsSingleSwitchStep {V P : Nat} (G : ParityGame V P)
    (σ σ' : EvenPosStrat V) : Prop :=
  ValidEvenStrat G σ' ∧
    ∃ (τ : OddPosStrat V) (v₀ : Fin V),
      IsBestOddResponse G σ τ ∧ G.owner v₀ = false ∧
      vjLt (evalPair G σ τ (σ v₀)) (evalPair G σ τ (σ' v₀)) ∧
      ∀ v : Fin V, v ≠ v₀ → σ' v = σ v

/-- Every `IsSwitchAllStep` is a `ProfitableEvenStep` (when `σ` is valid). -/
theorem switchAllStep_imp_profitableEvenStep {V P : Nat} {G : ParityGame V P}
    {σ σ' : EvenPosStrat V} (hσ : ValidEvenStrat G σ) (hsw : IsSwitchAllStep G σ σ') :
    ProfitableEvenStep G σ σ' := by
  obtain ⟨hvalid', τ, hbest, hvert, hex⟩ := hsw
  refine ⟨hvalid', τ, hbest, fun v hown => ?_, hex⟩
  exact (hvert v hown).1 (σ v) (hσ v hown)

/-- Every `IsSingleSwitchStep` is a `ProfitableEvenStep`. -/
theorem singleSwitchStep_imp_profitableEvenStep {V P : Nat} {G : ParityGame V P}
    {σ σ' : EvenPosStrat V} (hsw : IsSingleSwitchStep G σ σ') :
    ProfitableEvenStep G σ σ' := by
  obtain ⟨hvalid', τ, v₀, hbest, hown, hlt, hother⟩ := hsw
  refine ⟨hvalid', τ, hbest, fun v _ => ?_, ⟨v₀, hown, hlt⟩⟩
  by_cases heq : v = v₀
  · subst heq; exact vjLe_iff_lt_or_eq.mpr (Or.inl hlt)
  · rw [hother v heq]; exact vjLe_refl _

/-- **Strict Progress Theorem (Vöge–Jurdziński 2000):**
along any `ProfitableEvenStep G σ σ'`, for ANY best Odd responses `τ, τ'` to `σ, σ'`,
no vertex loses valuation and the combined vector `strategyKeyVec` strictly increases. -/
theorem vj_profitableStep_strict_progress {V P : Nat} {G : ParityGame V P}
    (hdist : HasDistinctPrios G) {σ σ' : EvenPosStrat V} {τ τ' : OddPosStrat V}
    (hstep : ProfitableEvenStep G σ σ')
    (hbest : IsBestOddResponse G σ τ) (hbest' : IsBestOddResponse G σ' τ') :
    (∀ v : Fin V, vjLe (evalPair G σ τ v) (evalPair G σ' τ' v)) ∧
    ((∃ v : Fin V, vjLt (evalPair G σ τ v) (evalPair G σ' τ' v)) ∨
      (evalPair G σ τ = evalPair G σ' τ' ∧
        ∃ v : Fin V, vjLt (evalPair G σ τ (stepBoth G σ τ v))
          (evalPair G σ' τ' (stepBoth G σ' τ' v)))) ∧
    listCmp pairCmp (strategyKeyVec G σ τ) (strategyKeyVec G σ' τ') = .lt := by
  obtain ⟨_, τ₀, hbest₀, hle₀, v₀, hown₀, hlt₀⟩ := hstep
  obtain ⟨heqVal, heqSucc⟩ := bestOddResponse_val_unique hdist hbest hbest₀
  have hstepBothLe : ∀ v : Fin V,
      vjLe (evalPair G σ τ (stepBoth G σ τ v)) (evalPair G σ τ (stepBoth G σ' τ' v)) := by
    intro v
    dsimp only [stepBoth]
    cases hv : G.owner v with
    | false => rw [heqVal]; exact hle₀ v hv
    | true => exact hbest.2 v hv (τ' v) (hbest'.1 v hv)
  have hvalLe : ∀ v : Fin V, vjLe (evalPair G σ τ v) (evalPair G σ' τ' v) :=
    vj_val_le_of_step_le hdist σ σ' τ τ' hstepBothLe
  have hltSuccV₀ :
      vjLt (evalPair G σ τ (stepBoth G σ τ v₀)) (evalPair G σ' τ' (stepBoth G σ' τ' v₀)) := by
    have hs1 : stepBoth G σ τ v₀ = σ v₀ := by dsimp only [stepBoth]; rw [hown₀]; rfl
    have hs2 : stepBoth G σ' τ' v₀ = σ' v₀ := by dsimp only [stepBoth]; rw [hown₀]; rfl
    rw [hs1, hs2, heqVal]
    exact vjLt_of_lt_of_le hlt₀ (by rw [← heqVal]; exact hvalLe (σ' v₀))
  have hpairLe : ∀ v ∈ List.finRange V,
      pairLe (evalPair G σ τ v, evalPair G σ τ (stepBoth G σ τ v))
        (evalPair G σ' τ' v, evalPair G σ' τ' (stepBoth G σ' τ' v)) := by
    intro v _
    dsimp only [pairLe]
    rcases vjLe_iff_lt_or_eq.mp (hvalLe v) with hvlt | hveq
    · exact Or.inl hvlt
    · exact Or.inr ⟨hveq, vjLe_trans (hstepBothLe v) (hvalLe (stepBoth G σ' τ' v))⟩
  have hpairLtV₀ :
      pairLt (evalPair G σ τ v₀, evalPair G σ τ (stepBoth G σ τ v₀))
        (evalPair G σ' τ' v₀, evalPair G σ' τ' (stepBoth G σ' τ' v₀)) := by
    dsimp only [pairLt]
    rcases vjLe_iff_lt_or_eq.mp (hvalLe v₀) with hvlt | hveq
    · exact Or.inl hvlt
    · exact Or.inr ⟨hveq, hltSuccV₀⟩
  have hcmpLt : listCmp pairCmp (strategyKeyVec G σ τ) (strategyKeyVec G σ' τ') = .lt :=
    listCmp_pair_lt_of_pointwise _ _ (List.finRange V) hpairLe
      ⟨v₀, List.mem_finRange v₀, hpairLtV₀⟩
  refine ⟨hvalLe, ?_, hcmpLt⟩
  by_cases hsame : evalPair G σ τ = evalPair G σ' τ'
  · exact Or.inr ⟨hsame, v₀, hltSuccV₀⟩
  · have hexNe : ∃ v : Fin V, evalPair G σ τ v ≠ evalPair G σ' τ' v := by
      by_cases h : ∀ v, evalPair G σ τ v = evalPair G σ' τ' v
      · exact False.elim (hsame (funext h))
      · exact Classical.not_forall.mp h
    obtain ⟨v, hvNe⟩ := hexNe
    rcases vjLe_iff_lt_or_eq.mp (hvalLe v) with hvlt | hveq
    · exact Or.inl ⟨v, hvlt⟩
    · exact False.elim (hvNe hveq)

/-- Non-cycling chain of `N` consecutive profitable Even improvement steps. -/
def ProfitableChain {V P : Nat} (G : ParityGame V P) (N : Nat)
    (seq : Nat → EvenPosStrat V) : Prop :=
  (∀ i : Nat, i ≤ N → ValidEvenStrat G (seq i)) ∧
    ∀ i : Nat, i < N → ProfitableEvenStep G (seq i) (seq (i + 1))

/-- Every pair of strategies in a `ProfitableChain` is distinct (`seq i ≠ seq j` for `i < j ≤ N`). -/
theorem vj_profitableChain_distinct {V P : Nat} {G : ParityGame V P} (hdist : HasDistinctPrios G)
    {N : Nat} {seq : Nat → EvenPosStrat V} (hc : ProfitableChain G N seq) :
    ∀ i j : Nat, i < j → j ≤ N → seq i ≠ seq j := by
  have hbest : ∀ k : Nat, ∃ τ : OddPosStrat V, IsBestOddResponse G (seq k) τ :=
    fun k => bestOddResponse_exists hdist (seq k)
  let tau : Nat → OddPosStrat V := fun k => (hbest k).choose
  have htau : ∀ k : Nat, IsBestOddResponse G (seq k) (tau k) := fun k => (hbest k).choose_spec
  have hchainLt : ∀ i d : Nat, i + (d + 1) ≤ N →
      listCmp pairCmp (strategyKeyVec G (seq i) (tau i))
        (strategyKeyVec G (seq (i + (d + 1))) (tau (i + (d + 1)))) = .lt := by
    intro i d
    induction d with
    | zero =>
        intro hle
        exact (vj_profitableStep_strict_progress hdist (hc.2 i (by omega))
          (htau i) (htau (i + 1))).2.2
    | succ d ih =>
        intro hle
        have h1 := ih (by omega)
        have h2 := (vj_profitableStep_strict_progress hdist
          (hc.2 (i + (d + 1)) (by omega)) (htau (i + (d + 1)))
          (htau (i + (d + 2)))).2.2
        exact listCmp_pair_lt_trans h1 h2
  intro i j hij hjN heq
  let d := j - i - 1
  have hjd : j = i + (d + 1) := by omega
  have hlt := hchainLt i d (by omega)
  rw [← hjd] at hlt
  have hkeyEq : ∀ {σ₁ σ₂ : EvenPosStrat V} {τ₁ τ₂ : OddPosStrat V},
      σ₁ = σ₂ → IsBestOddResponse G σ₁ τ₁ → IsBestOddResponse G σ₂ τ₂ →
      strategyKeyVec G σ₁ τ₁ = strategyKeyVec G σ₂ τ₂ := by
    intro σ₁ σ₂ τ₁ τ₂ hσ h₁ h₂
    subst hσ
    obtain ⟨h1, h2⟩ := bestOddResponse_val_unique hdist h₁ h₂
    dsimp only [strategyKeyVec]
    congr 1; funext v; simp [h1, h2 v]
  have hvecEq : strategyKeyVec G (seq i) (tau i) = strategyKeyVec G (seq j) (tau j) :=
    hkeyEq heq (htau i) (htau j)
  rw [hvecEq, listCmp_pair_irrefl] at hlt
  cases hlt

/-- Finite pigeonhole principle on an arbitrary list `U` for injective sequences. -/
private theorem list_pigeonhole_inj {α : Type _} :
    ∀ (U : List α) (a : Nat → α) (n : Nat),
      (∀ t : Nat, t < n → a t ∈ U) →
      (∀ i j : Nat, i < j → j < n → a i ≠ a j) →
      n ≤ U.length
  | [], a, n, hmem, _ => by
      cases n with
      | zero => exact Nat.zero_le _
      | succ _ => exact False.elim (by have := hmem 0 (Nat.zero_lt_succ _); cases this)
  | u :: us, a, n, hmem, hinj => by
      by_cases hex : ∃ t₀ : Nat, t₀ < n ∧ a t₀ = u
      · obtain ⟨t₀, ht₀, hu⟩ := hex
        let a' : Nat → α := fun t => if t < t₀ then a t else a (t + 1)
        have hmem' : ∀ t : Nat, t < n - 1 → a' t ∈ us := by
          intro t ht
          dsimp only [a']
          by_cases hlt : t < t₀
          · rw [vj_ite_pos hlt]
            rcases List.mem_cons.mp (hmem t (by omega)) with hbad | hus
            · exact False.elim (hinj t t₀ hlt ht₀ (hbad.trans hu.symm))
            · exact hus
          · rw [vj_ite_neg hlt]
            rcases List.mem_cons.mp (hmem (t + 1) (by omega)) with hbad | hus
            · exact False.elim (hinj t₀ (t + 1) (by omega) (by omega) (hu.trans hbad.symm))
            · exact hus
        have hinj' : ∀ i j : Nat, i < j → j < n - 1 → a' i ≠ a' j := by
          intro i j hij hjn
          dsimp only [a']
          by_cases hi : i < t₀ <;> by_cases hj : j < t₀
          · rw [vj_ite_pos hi, vj_ite_pos hj]; exact hinj i j hij (by omega)
          · rw [vj_ite_pos hi, vj_ite_neg hj]; exact hinj i (j + 1) (by omega) (by omega)
          · omega
          · rw [vj_ite_neg hi, vj_ite_neg hj]; exact hinj (i + 1) (j + 1) (by omega) (by omega)
        have ih := list_pigeonhole_inj us a' (n - 1) hmem' hinj'
        dsimp only [List.length_cons]
        omega
      · have hmem' : ∀ t : Nat, t < n → a t ∈ us := by
          intro t ht
          rcases List.mem_cons.mp (hmem t ht) with hbad | hus
          · exact False.elim (hex ⟨t, ht, hbad⟩)
          · exact hus
        exact Nat.le_trans (list_pigeonhole_inj us a n hmem' hinj) (Nat.le_succ _)

/-- **Finite Termination Bound (Vöge–Jurdziński 2000):**
every `ProfitableChain` (in particular every `IsSwitchAllStep` and `IsSingleSwitchStep` sequence)
terminates strictly within the finite strategy space (`N < (allFinFuns V V).length`). -/
theorem vj_profitableChain_len_le {V P : Nat} {G : ParityGame V P} (hdist : HasDistinctPrios G)
    {N : Nat} {seq : Nat → EvenPosStrat V} (hc : ProfitableChain G N seq) :
    N + 1 ≤ (allFinFuns V V).length :=
  list_pigeonhole_inj (allFinFuns V V) seq (N + 1)
    (fun t _ => mem_allFinFuns V V (seq t))
    (fun i j hij hj => vj_profitableChain_distinct hdist hc i j hij (by omega))

/-- Termination corollary for `IsSwitchAllStep` sequences. -/
theorem vj_switchAll_terminates {V P : Nat} {G : ParityGame V P} (hdist : HasDistinctPrios G)
    {N : Nat} {seq : Nat → EvenPosStrat V}
    (hvalid : ∀ i : Nat, i ≤ N → ValidEvenStrat G (seq i))
    (hstep : ∀ i : Nat, i < N → IsSwitchAllStep G (seq i) (seq (i + 1))) :
    N + 1 ≤ (allFinFuns V V).length :=
  vj_profitableChain_len_le hdist
    ⟨hvalid, fun i hi => switchAllStep_imp_profitableEvenStep (hvalid i (by omega)) (hstep i hi)⟩

/-- Termination corollary for `IsSingleSwitchStep` sequences. -/
theorem vj_singleSwitch_terminates {V P : Nat} {G : ParityGame V P} (hdist : HasDistinctPrios G)
    {N : Nat} {seq : Nat → EvenPosStrat V}
    (hvalid : ∀ i : Nat, i ≤ N → ValidEvenStrat G (seq i))
    (hstep : ∀ i : Nat, i < N → IsSingleSwitchStep G (seq i) (seq (i + 1))) :
    N + 1 ≤ (allFinFuns V V).length :=
  vj_profitableChain_len_le hdist
    ⟨hvalid, fun i hi => singleSwitchStep_imp_profitableEvenStep (hstep i hi)⟩

/-- Joint Vöge–Jurdziński fixed point `(σ, τ)`: `σ` has no profitable switches and `τ` is a
best Odd response to `σ`. -/
def IsJointFixedPoint {V P : Nat} (G : ParityGame V P)
    (σ : EvenPosStrat V) (τ : OddPosStrat V) : Prop :=
  ValidEvenStrat G σ ∧ IsBestOddResponse G σ τ ∧
    ∀ v : Fin V, G.owner v = false → ∀ u : Fin V, G.adj v u = true →
      vjLe (evalPair G σ τ u) (evalPair G σ τ (σ v))

/-- Existence of a joint fixed point `(σ*, τ*)` on any distinct-priority game. -/
theorem vj_jointFixedPoint_exists {V P : Nat} {G : ParityGame V P} (hdist : HasDistinctPrios G) :
    ∃ (σ : EvenPosStrat V) (τ : OddPosStrat V), IsJointFixedPoint G σ τ := by
  let hbest : EvenPosStrat V → OddPosStrat V := fun σ => (bestOddResponse_exists hdist σ).choose
  have hhbest : ∀ σ, IsBestOddResponse G σ (hbest σ) :=
    fun σ => (bestOddResponse_exists hdist σ).choose_spec
  let xs := (allFinFuns V V).filter (isValidEvenStrat G)
  let σ₀ := defaultEvenStrat G
  let σs := extListAux (dirListCmp true) (fun σ => strategyKeyVec G σ (hbest σ)) σ₀ xs
  have hspec := extListAux_spec true (fun s => strategyKeyVec G s (hbest s)) xs σ₀
  have hσValid : ValidEvenStrat G σs := by
    rcases List.mem_cons.mp hspec.1 with heq | hmem
    · dsimp only [σs]; rw [show extListAux (dirListCmp true) (fun σ => strategyKeyVec G σ (hbest σ))
        σ₀ xs = σ₀ from heq]; exact defaultEvenStrat_valid G
    · exact isValidEvenStrat_iff.mp ((List.mem_filter.mp hmem).2)
  refine ⟨σs, hbest σs, hσValid, hhbest σs, fun v hown u hadj => ?_⟩
  refine vjLe_iff_not_lt.mpr (fun hlt => ?_)
  let σ' : EvenPosStrat V := fun w => if w = v then u else σs w
  have hσ'Valid : ValidEvenStrat G σ' := by
    intro w hw; dsimp only [σ']
    by_cases hwv : w = v
    · subst hwv; rw [vj_ite_pos rfl]; exact hadj
    · rw [vj_ite_neg hwv]; exact hσValid w hw
  have hstep : ProfitableEvenStep G σs σ' := by
    refine ⟨hσ'Valid, hbest σs, hhbest σs, fun w _ => ?_, v, hown, ?_⟩
    · dsimp only [σ']
      by_cases hwv : w = v
      · subst hwv; rw [vj_ite_pos rfl]; exact vjLe_iff_lt_or_eq.mpr (Or.inl hlt)
      · rw [vj_ite_neg hwv]; exact vjLe_refl _
    · dsimp only [σ']; rw [vj_ite_pos rfl]; exact hlt
  have hltVec := (vj_profitableStep_strict_progress hdist hstep (hhbest σs) (hhbest σ')).2.2
  have hσ'In : σ' ∈ xs :=
    List.mem_filter.mpr ⟨mem_allFinFuns V V σ', isValidEvenStrat_iff.mpr hσ'Valid⟩
  have hle := hspec.2.2 σ' hσ'In
  dsimp only [dirListCmp] at hle
  rw [vj_ite_pos rfl, (listCmp_pair_gt_iff _ _).mpr hltVec] at hle
  exact hle rfl

/-- Every vertex in a non-empty closed walk `IsWalk E l w w` has a successor inside `l`. -/
private theorem isWalk_cycle_has_succ {V : Nat} {E : Fin V → Fin V → Bool} :
    ∀ {l : List (Fin V)} {a b : Fin V},
      IsWalk E l a b → ∀ z ∈ l, (z = b ∧ l ≠ []) ∨ ∃ y ∈ l, E z y = true
  | [], _, _, _, _, hz => by cases hz
  | [u], a, _, ⟨_, rfl⟩, z, hz => by
      rcases List.mem_cons.mp hz with rfl | hnil
      · exact Or.inl ⟨rfl, List.cons_ne_nil z []⟩
      · cases hnil
  | u :: u' :: us, _, _, ⟨_, hr⟩, z, hz => by
      rcases List.mem_cons.mp hz with rfl | hrest
      · exact Or.inr ⟨u', List.mem_cons_of_mem z List.mem_cons_self, hr.1⟩
      · rcases isWalk_cycle_has_succ hr z hrest with ⟨hzb, _⟩ | ⟨y, hyMem, hzy⟩
        · exact Or.inl ⟨hzb, List.cons_ne_nil u (u' :: us)⟩
        · exact Or.inr ⟨y, List.mem_cons_of_mem u hyMem, hzy⟩

/-- Telescoping `lexPairLe`/`lexPairLt` along a directed walk `IsWalk E l a b`. -/
private theorem isWalk_lexPair_le_or_lt {V : Nat} {E : Fin V → Fin V → Bool}
    (g : Fin V → Int × Int) (S Strict : Fin V → Prop)
    (hle : ∀ x y : Fin V, S x → S y → E x y = true → lexPairLe (g x) (g y))
    (hlt : ∀ x y : Fin V, S x → S y → E x y = true → Strict x → lexPairLt (g x) (g y)) :
    ∀ {l : List (Fin V)} {a b : Fin V},
      S a → (∀ v ∈ l, S v) → IsWalk E l a b →
      lexPairLe (g a) (g b) ∧
        ((Strict a ∧ l ≠ []) ∨ (∃ v ∈ l, v ≠ b ∧ Strict v) → lexPairLt (g a) (g b))
  | [], a, _, _, _, rfl =>
      ⟨Or.inr ⟨rfl, Int.le_refl _⟩, fun h => by
        rcases h with ⟨_, hne⟩ | ⟨_, hm, _⟩
        · exact False.elim (hne rfl)
        · cases hm⟩
  | u :: us, a, b, ha, hl, ⟨he, hr⟩ => by
      have hu : S u := hl u List.mem_cons_self
      have hus : ∀ v ∈ us, S v := fun v hv => hl v (List.mem_cons_of_mem u hv)
      obtain ⟨hubLe, hubLt⟩ := isWalk_lexPair_le_or_lt g S Strict hle hlt hu hus hr
      have hauLe : lexPairLe (g a) (g u) := hle a u ha hu he
      have habLe : lexPairLe (g a) (g b) := by
        rcases hauLe with a1 | ⟨a1, a2⟩ <;> rcases hubLe with b1 | ⟨b1, b2⟩
        · exact Or.inl (Int.lt_trans a1 b1)
        · exact Or.inl (b1 ▸ a1)
        · exact Or.inl (a1 ▸ b1)
        · exact Or.inr ⟨a1.trans b1, Int.le_trans a2 b2⟩
      refine ⟨habLe, fun hstr => ?_⟩
      rcases hstr with ⟨hSa, _⟩ | ⟨v, hv, hvb, hSv⟩
      · exact lexPairLt_of_lt_of_le (hlt a u ha hu he hSa) hubLe
      · have hubLt' : lexPairLt (g u) (g b) := by
          rcases List.mem_cons.mp hv with rfl | hvUs
          · have husNe : us ≠ [] := by
              intro hnil; subst hnil
              cases hr; exact hvb rfl
            exact hubLt (Or.inl ⟨hSv, husNe⟩)
          · exact hubLt (Or.inr ⟨v, hvUs, hvb, hSv⟩)
        rcases hauLe with a1 | ⟨a1, a2⟩
        · rcases hubLt' with b1 | ⟨b1, _⟩
          · exact Or.inl (Int.lt_trans a1 b1)
          · exact Or.inl (b1 ▸ a1)
        · rcases hubLt' with b1 | ⟨b1, b2⟩
          · exact Or.inl (a1 ▸ b1)
          · exact Or.inr ⟨a1.trans b1, Int.lt_of_le_of_lt a2 b2⟩

/-- Maximum priority attainment on any non-empty vertex list. -/
private theorem maxPrioList_attained_vj {V P : Nat} (G : ParityGame V P) :
    ∀ l : List (Fin V), l ≠ [] →
      (∃ c ∈ l, (G.prio c).val = maxPrioList G l) ∧
      (∀ u ∈ l, (G.prio u).val ≤ maxPrioList G l)
  | [], h => False.elim (h rfl)
  | [a], _ => ⟨⟨a, List.mem_cons_self, by simp [maxPrioList]⟩, fun u hu => by
      rcases List.mem_cons.mp hu with rfl | hnil
      · simp [maxPrioList]
      · cases hnil⟩
  | a :: b :: ls, _ => by
      obtain ⟨⟨c, hcMem, hcEq⟩, hle⟩ := maxPrioList_attained_vj G (b :: ls) (List.cons_ne_nil b ls)
      have hstep : maxPrioList G (a :: b :: ls) =
          max (G.prio a).val (maxPrioList G (b :: ls)) := rfl
      rw [hstep]
      refine ⟨?_, fun u hu => ?_⟩
      · by_cases hcmp : (G.prio a).val ≤ maxPrioList G (b :: ls)
        · refine ⟨c, List.mem_cons_of_mem a hcMem, ?_⟩
          rw [hcEq, Nat.max_eq_right hcmp]
        · refine ⟨a, List.mem_cons_self, ?_⟩
          rw [Nat.max_eq_left (by omega)]
      · rcases List.mem_cons.mp hu with rfl | hrest
        · exact Nat.le_max_left _ _
        · exact Nat.le_trans (hle u hrest) (Nat.le_max_right _ _)

/-- Terminal vertex of a non-empty walk belongs to the walk's vertex list. -/
private theorem isWalk_end_mem {V : Nat} {E : Fin V → Fin V → Bool} :
    ∀ {l : List (Fin V)} {a b : Fin V}, l ≠ [] → IsWalk E l a b → b ∈ l
  | [], _, _, h0, _ => False.elim (h0 rfl)
  | [z], _, _, _, ⟨_, rfl⟩ => List.mem_cons_self
  | z :: z' :: zs, _, _, _, ⟨_, hr⟩ =>
      List.mem_cons_of_mem z (isWalk_end_mem (List.cons_ne_nil z' zs) hr)

/-- **Even Fixed-Point Soundness:**
for any joint fixed point `(σ, τ)` on a distinct-priority game, every vertex `v₀` with
`(evalPair G σ τ v₀).omega % 2 = 0` is won by Even via positional strategy `σ`. -/
theorem vj_evenFixedPoint_winning {V P : Nat} {G : ParityGame V P} (hdist : HasDistinctPrios G)
    {σ : EvenPosStrat V} {τ : OddPosStrat V} (hfp : IsJointFixedPoint G σ τ)
    {v₀ : Fin V} (hev : (evalPair G σ τ v₀).omega % 2 = 0) :
    IsEvenWinningStratFrom G σ v₀ := by
  let μ := evalPair G σ τ
  let s := stepBoth G σ τ
  have hSubEdgeLe : ∀ x y : Fin V, evenSubgraphEdge G σ x y = true → vjLe (μ (s x)) (μ y) := by
    intro x y hxy
    dsimp only [evenSubgraphEdge] at hxy
    cases hown : G.owner x with
    | false =>
        have hb : (G.owner x == false) = true := beq_iff_eq.mpr hown
        rw [vj_ite_pos hb] at hxy
        have hy : y = σ x := of_decide_eq_true hxy
        have hsx : s x = σ x := by dsimp only [s, stepBoth]; rw [hb, vj_ite_pos rfl]
        rw [hy, hsx]; exact vjLe_refl _
    | true =>
        have hf : ¬ ((G.owner x == false) = true) := fun h => by
          have := beq_iff_eq.mp h; rw [hown] at this; cases this
        rw [vj_ite_neg hf] at hxy
        have hsx : s x = τ x := by dsimp only [s, stepBoth]; rw [vj_ite_neg hf]
        rw [hsx]; exact hfp.2.1.2 x hown y hxy
  have hEvenStep : ∀ x y : Fin V, (μ x).omega % 2 = 0 →
      evenSubgraphEdge G σ x y = true → (μ y).omega % 2 = 0 := by
    intro x y hEvX hxy
    have hle := hSubEdgeLe x y hxy
    have hWx : (μ (s x)).omega = (μ x).omega := by
      by_cases hmax : x = cycMax G s x
      · have h1 := evalFun_cycMax G s hmax
        have h2 : (μ (s x)).omega = (G.prio x).val := by
          dsimp only [μ, evalPair, evalFun]; rw [cycMax_step hdist, ← hmax]
        rw [h2]; dsimp only [μ, evalPair]; rw [h1]
      · have h1 := (evalFun_stepUp hdist s hmax).1
        dsimp only [μ, evalPair]; rw [h1]; rfl
    have hrew : prioReward (μ (s x)).omega ≤ prioReward (μ y).omega := by
      rcases vjLe_iff_lt_or_eq.mp hle with hlt | heq
      · rcases vjLt_iff.mp hlt with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
        · exact Int.le_of_lt h1
        · rw [h1]; exact Int.le_refl _
        · rw [h1]; exact Int.le_refl _
      · rw [heq]; exact Int.le_refl _
    rw [hWx] at hrew
    dsimp only [prioReward] at hrew
    rw [vj_ite_pos (beq_iff_eq.mpr hEvX)] at hrew
    by_cases hEvY : (μ y).omega % 2 = 0
    · exact hEvY
    · rw [vj_ite_neg (fun h => hEvY (beq_iff_eq.mp h))] at hrew; omega
  have hWalkEven : ∀ {l : List (Fin V)} {a b : Fin V},
      (μ a).omega % 2 = 0 → IsWalk (evenSubgraphEdge G σ) l a b →
      (μ b).omega % 2 = 0 ∧ ∀ v ∈ l, (μ v).omega % 2 = 0 := by
    intro l
    induction l with
    | nil => intro a b ha rfl; exact ⟨ha, fun _ h => by cases h⟩
    | cons u us ih =>
        intro a b ha ⟨he, hr⟩
        have hu := hEvenStep a u ha he
        obtain ⟨hb, hus⟩ := ih hu hr
        refine ⟨hb, fun v hv => ?_⟩
        rcases List.mem_cons.mp hv with rfl | hrest
        · exact hu
        · exact hus v hrest
  refine ⟨hfp.1, fun stem cyc w hstem hne hcyc => ?_⟩
  obtain ⟨hwEv, _⟩ := hWalkEven hev hstem
  obtain ⟨_, hcycEv⟩ := hWalkEven hwEv hcyc
  have hMod : maxPrioList G cyc % 2 = 0 ∨ maxPrioList G cyc % 2 = 1 := by
    have := Nat.mod_lt (maxPrioList G cyc) (by omega : 0 < 2); omega
  rcases hMod with hp0 | hp1
  · exact hp0
  · exfalso
    let p := maxPrioList G cyc
    obtain ⟨⟨c, hcMem, hcP⟩, hCmax⟩ := maxPrioList_attained_vj G cyc hne
    by_cases hGtCase : ∃ u ∈ cyc, p < (μ u).omega
    · obtain ⟨umax, humaxMem, humax⟩ := list_argmax_vj μ cyc hne
      obtain ⟨u₀, hu₀Mem, hu₀Gt⟩ := hGtCase
      have hmaxGe : p < (μ umax).omega := by
        have hle := humax u₀ hu₀Mem
        have hu0Ev := hcycEv u₀ hu₀Mem
        have humEv := hcycEv umax humaxMem
        have hrew : prioReward (μ u₀).omega ≤ prioReward (μ umax).omega := by
          rcases vjLe_iff_lt_or_eq.mp hle with hlt | heq
          · rcases vjLt_iff.mp hlt with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
            · exact Int.le_of_lt h1
            · rw [h1]; exact Int.le_refl _
            · rw [h1]; exact Int.le_refl _
          · rw [heq]; exact Int.le_refl _
        dsimp only [prioReward] at hrew
        rw [vj_ite_pos (beq_iff_eq.mpr hu0Ev), vj_ite_pos (beq_iff_eq.mpr humEv)] at hrew
        omega
      have hqLtW : (G.prio umax).val < (μ umax).omega :=
        Nat.lt_of_le_of_lt (hCmax umax humaxMem) hmaxGe
      have hneMax : umax ≠ cycMax G s umax := by
        intro heq
        have h1 := evalFun_cycMax G s heq
        have hwEq : (μ umax).omega = (G.prio umax).val := by dsimp only [μ, evalPair]; rw [h1]
        omega
      have hst := (evalFun_stepUp hdist s hneMax).1
      have hWsame : (μ (s umax)).omega = (μ umax).omega := by dsimp only [μ, evalPair]; rw [hst]; rfl
      have hltStep : vjLt (μ umax) (μ (s umax)) := by
        dsimp only [μ, evalPair]
        rw [hst]
        exact vjLt_stepUp_of_lt_even (G.prio umax).val (hWsame ▸ hqLtW) (hWsame ▸ hcycEv umax humaxMem)
      rcases isWalk_cycle_has_succ hcyc umax humaxMem with ⟨hUw, _⟩ | ⟨y, hyMem, hUy⟩
      · have hWsucc : ∃ y ∈ cyc, evenSubgraphEdge G σ w y = true := by
          cases cyc with
          | nil => exact False.elim (hne rfl)
          | cons y₀ ys => exact ⟨y₀, List.mem_cons_self, hcyc.1⟩
        obtain ⟨y, hyMem, hWy⟩ := hWsucc
        rw [hUw] at hltStep
        have hsucc : vjLt (μ w) (μ y) := vjLt_of_lt_of_le hltStep (hSubEdgeLe w y hWy)
        exact (vjLe_iff_not_lt.mp (humax y hyMem)) (hUw ▸ hsucc)
      · have hsucc : vjLt (μ umax) (μ y) := vjLt_of_lt_of_le hltStep (hSubEdgeLe umax y hUy)
        exact (vjLe_iff_not_lt.mp (humax y hyMem)) hsucc
    · have hAllLtP : ∀ u ∈ cyc, (μ u).omega < p := by
        intro u hu
        have hnot : ¬ (p < (μ u).omega) := fun hgt => hGtCase ⟨u, hu, hgt⟩
        have hne : (μ u).omega ≠ p := by intro heq; have := hcycEv u hu; omega
        omega
      have hEdgeAbvLe : ∀ x y : Fin V, x ∈ cyc → y ∈ cyc →
          evenSubgraphEdge G σ x y = true → lexPairLe (aboveKey p (μ x)) (aboveKey p (μ y)) := by
        intro x y hx _ hxy
        have hsub := vjLe_imp_aboveKey_le p (hSubEdgeLe x y hxy)
        by_cases hxmax : x = cycMax G s x
        · have heq : aboveKey p (μ x) = aboveKey p (μ (s x)) := by
            have h1 := evalFun_cycMax G s hxmax
            have h2 := evalFun_cycMax_step_pathSet hdist s hxmax
            have hwStep : (μ (s x)).omega = (G.prio x).val := by
              dsimp only [μ, evalPair, evalFun]; rw [cycMax_step hdist, ← hxmax]
            dsimp only [aboveKey]
            rw [hwStep]
            dsimp only [μ, evalPair]
            rw [h1, h2]
          rw [heq]; exact hsub
        · have hst := evalFun_stepUp hdist s hxmax
          by_cases hxp : (G.prio x).val = p
          · have hltAbv : lexPairLt (aboveKey p (μ x)) (aboveKey p (μ (s x))) := by
              dsimp only [μ, evalPair]; rw [hst.1]
              have hwx : (evalFun G s (s x)).omega < (G.prio x).val := by
                have := hAllLtP x hx
                have hw' : (evalFun G s (s x)).omega = (μ x).omega := by
                  dsimp only [μ, evalPair]; rw [hst.1]; rfl
                omega
              have hstSet : (evalFun G s (s x)).pathSet ⟨(G.prio x).val, (G.prio x).isLt⟩ = false := by
                rw [show (⟨(G.prio x).val, (G.prio x).isLt⟩ : Fin (P + 1)) = G.prio x from
                  Fin.ext rfl]
                exact hst.2.2
              rw [← hxp]
              exact stepUp_aboveKey_odd_lt (G.prio x).isLt (hxp ▸ hp1) hwx hstSet
            have := lexPairLt_of_lt_of_le hltAbv hsub
            rcases this with a | ⟨a, b⟩
            · exact Or.inl a
            · exact Or.inr ⟨a, Int.le_of_lt b⟩
          · have hqLtP : (G.prio x).val < p := by have := hCmax x hx; omega
            have heq : aboveKey p (μ x) = aboveKey p (μ (s x)) := by
              dsimp only [μ, evalPair]; rw [hst.1]
              exact stepUp_aboveKey_eq hqLtP (G.prio x).isLt hst.2.2
            rw [heq]; exact hsub
      have hEdgeAbvLt : ∀ x y : Fin V, x ∈ cyc → y ∈ cyc →
          evenSubgraphEdge G σ x y = true → x = c →
          lexPairLt (aboveKey p (μ x)) (aboveKey p (μ y)) := by
        intro x y hx _ hxy hxc
        subst hxc
        have hsub := vjLe_imp_aboveKey_le p (hSubEdgeLe x y hxy)
        have hneMax : x ≠ cycMax G s x := by
          intro heq
          have h1 := evalFun_cycMax G s heq
          have hwEq : (μ x).omega = p := by dsimp only [μ, evalPair]; rw [h1, hcP]
          have := hAllLtP x hx; omega
        have hst := evalFun_stepUp hdist s hneMax
        have hw' : (evalFun G s (s x)).omega < p := by
          have := hAllLtP x hx
          have hw2 : (evalFun G s (s x)).omega = (μ x).omega := by
            dsimp only [μ, evalPair]; rw [hst.1]; rfl
          omega
        have hltAbv : lexPairLt (aboveKey p (μ x)) (aboveKey p (μ (s x))) := by
          have hpLt : p < P + 1 := by have := (G.prio x).isLt; omega
          have hpx : (evalFun G s (s x)).pathSet ⟨p, hpLt⟩ = false := by
            rw [show (⟨p, hpLt⟩ : Fin (P + 1)) = G.prio x from Fin.ext hcP.symm]
            exact hst.2.2
          dsimp only [μ, evalPair]; rw [hst.1, hcP]
          exact stepUp_aboveKey_odd_lt hpLt hp1 hw' hpx
        exact lexPairLt_of_lt_of_le hltAbv hsub
      have hwInCyc : w ∈ cyc := isWalk_end_mem hne hcyc
      obtain ⟨_, hcycLt⟩ := isWalk_lexPair_le_or_lt (fun z => aboveKey p (μ z))
        (fun z => z ∈ cyc) (fun z => z = c) hEdgeAbvLe hEdgeAbvLt hwInCyc (fun _ h => h) hcyc
      have hContra : lexPairLt (aboveKey p (μ w)) (aboveKey p (μ w)) := by
        apply hcycLt
        by_cases hcw : c = w
        · exact Or.inl ⟨hcw.symm, hne⟩
        · exact Or.inr ⟨c, hcMem, hcw, rfl⟩
      exact lexPairLt_irrefl _ hContra

/-- Priority-shifted player-flipped game for Odd symmetry in fixed-point soundness. -/
def flipGame {V P : Nat} (G : ParityGame V P) : ParityGame V (P + 1) where
  owner := fun v => !G.owner v
  prio := (shiftPrioGame G).prio
  adj := G.adj
  has_succ := G.has_succ

/-- `maxPrioList (flipGame G)` shifts every vertex priority by `+1`. -/
private theorem maxPrioList_flipGame {V P : Nat} (G : ParityGame V P) :
    ∀ l : List (Fin V), l ≠ [] → maxPrioList (flipGame G) l = maxPrioList G l + 1
  | [], h => False.elim (h rfl)
  | [a], _ => by simp [maxPrioList, flipGame, shiftPrioGame]
  | a :: b :: ls, _ => by
      have ih := maxPrioList_flipGame G (b :: ls) (List.cons_ne_nil b ls)
      have h1 : maxPrioList (flipGame G) (a :: b :: ls) =
          max ((G.prio a).val + 1) (maxPrioList (flipGame G) (b :: ls)) := rfl
      have h2 : maxPrioList G (a :: b :: ls) =
          max (G.prio a).val (maxPrioList G (b :: ls)) := rfl
      rw [h1, h2, ih, Nat.add_max_add_right]

/-- **Odd Fixed-Point Soundness (via Priority-Shifted Player Duality):**
for any joint fixed point `(σ, τ)` on a distinct-priority game, every vertex `v₀` with
`(evalPair G σ τ v₀).omega % 2 = 1` is won by Odd via positional strategy `τ`. -/
theorem vj_oddFixedPoint_winning {V P : Nat} {G : ParityGame V P} (hdist : HasDistinctPrios G)
    {σ : EvenPosStrat V} {τ : OddPosStrat V} (hfp : IsJointFixedPoint G σ τ)
    {v₀ : Fin V} (hodd : (evalPair G σ τ v₀).omega % 2 = 1) :
    IsOddWinningStratFrom G τ v₀ := by
  let Gf := flipGame G
  have hdistF : HasDistinctPrios Gf := shiftPrioGame_hasDistinctPrios hdist
  have hsEq : stepBoth Gf τ σ = stepBoth G σ τ := by
    funext v; dsimp only [stepBoth, Gf, flipGame]
    by_cases hown : G.owner v = true
    · simp [hown]
    · have hf := Bool.eq_false_iff.mpr hown; simp [hf]
  have hevalF : ∀ v : Fin V, evalPair Gf τ σ v = shiftVal (evalPair G σ τ v) := by
    intro v
    dsimp only [evalPair]
    rw [hsEq]
    exact evalFun_shiftPrio_eq G Gf (fun _ => rfl) (stepBoth G σ τ) v
  have hfpF : IsJointFixedPoint Gf τ σ := by
    refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
    · intro v hown; exact hfp.2.1.1 v (by dsimp only [Gf, flipGame] at hown; cases h : G.owner v <;> simp_all)
    · intro v hown; exact hfp.1 v (by dsimp only [Gf, flipGame] at hown; cases h : G.owner v <;> simp_all)
    · intro v hown u hadj
      have hown0 : G.owner v = false := by
        dsimp only [Gf, flipGame] at hown; cases h : G.owner v <;> simp_all
      rw [hevalF, hevalF, vjLe_shiftVal_iff]
      exact hfp.2.2 v hown0 u hadj
    · intro v hown u hadj
      have hown1 : G.owner v = true := by
        dsimp only [Gf, flipGame] at hown; cases h : G.owner v <;> simp_all
      rw [hevalF, hevalF, vjLe_shiftVal_iff]
      exact hfp.2.1.2 v hown1 u hadj
  have hEvF : (evalPair Gf τ σ v₀).omega % 2 = 0 := by
    rw [hevalF]; dsimp only [shiftVal]; omega
  have hwinF := vj_evenFixedPoint_winning hdistF hfpF hEvF
  have hedge : evenSubgraphEdge Gf τ = oddSubgraphEdge G τ := by
    funext x y; dsimp only [evenSubgraphEdge, oddSubgraphEdge, Gf, flipGame]
    by_cases hown : G.owner x = true
    · simp [hown]
    · have hf := Bool.eq_false_iff.mpr hown; simp [hf]
  refine ⟨hfp.2.1.1, fun stem cyc w hs hne hc => ?_⟩
  rw [← hedge] at hs hc
  have h0 := hwinF.2 stem cyc w hs hne hc
  rw [maxPrioList_flipGame G cyc hne] at h0
  omega

/-- **VJ00 Fixed-Point Winning-Region Theorem (Vöge–Jurdziński 2000):**
at any joint fixed point `(σ, τ)` of a distinct-priority game, `evalPair G σ τ` partitions
`Fin V` into exact winning regions: Even wins from `v` iff `(evalPair G σ τ v).omega % 2 = 0`,
and Odd wins from `v` iff `(evalPair G σ τ v).omega % 2 = 1`. -/
theorem vj_fixedPoint_winning_regions {V P : Nat} {G : ParityGame V P}
    (hdist : HasDistinctPrios G) {σ : EvenPosStrat V} {τ : OddPosStrat V}
    (hfp : IsJointFixedPoint G σ τ) (v : Fin V) :
    (EvenWinsFrom G v ↔ (evalPair G σ τ v).omega % 2 = 0) ∧
    (OddWinsFrom G v ↔ (evalPair G σ τ v).omega % 2 = 1) := by
  have hmod : (evalPair G σ τ v).omega % 2 = 0 ∨ (evalPair G σ τ v).omega % 2 = 1 := by
    have := Nat.mod_lt (evalPair G σ τ v).omega (by omega : 0 < 2); omega
  constructor
  · constructor
    · intro hev
      rcases hmod with h0 | h1
      · exact h0
      · exact False.elim (evenWinsFrom_not_oddWinsFrom G v
          ⟨hev, ⟨τ, vj_oddFixedPoint_winning hdist hfp h1⟩⟩)
    · intro h0; exact ⟨σ, vj_evenFixedPoint_winning hdist hfp h0⟩
  · constructor
    · intro hodd
      rcases hmod with h0 | h1
      · exact False.elim (evenWinsFrom_not_oddWinsFrom G v
          ⟨⟨σ, vj_evenFixedPoint_winning hdist hfp h0⟩, hodd⟩)
      · exact h1
    · intro h1; exact ⟨τ, vj_oddFixedPoint_winning hdist hfp h1⟩

end PNP.VJ00DiscreteStrategyImprovementCore
