/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Myhill55ReducibilityAndIsoCore
import Mathlib.Computability.Primrec.List
import Mathlib.Data.List.Nodup

/-!
# Myhill (`1955`) Isomorphism Theorem Core (`PNP.Myhill55IsomorphismTheoremCore`)

Formalizes **Myhill's Isomorphism Theorem** (John Myhill, *"Creative sets"*, *Zeitschrift für
Mathematische Logik und Grundlagen der Mathematik* 1(2):97–108, 1955,
`doi:10.1002/malq.19550010205`, Theorem 5): two sets `A, B : Set ℕ` are one-one equivalent
(`A ≡_1 B`) if and only if they are recursively isomorphic (`A ≡ B`).

## Proof Architecture (Effective Back-and-Forth / Effective Cantor–Schröder–Bernstein)

Given injective total computable reductions `f : ℕ → ℕ` (`A ≤_1 B`) and `g : ℕ → ℕ` (`B ≤_1 A`),
we construct an explicit, kernel-executable stage-by-stage finite partial bijection
`stageMap f g : ℕ → List (ℕ × ℕ)`:

1. **Finite partial bijection lookup (`lookupFwd`, `lookupBwd`):** Primitive-recursive lookups on
   `List (ℕ × ℕ)` with exact `Nodup` soundness and swap symmetry.
2. **Fuel-bounded alternating chain chase (`chaseStep`, `chaseFwd`):** Given `x ∉ dom L`, iterating
   `chaseStep f L` (`x ↦ x'` if `(x', f x) ∈ L`, else fixed point `x`) exactly `L.length` times
   must hit a fixed point `u` with `f u ∉ ran L` by a pigeonhole argument on `L.length + 1`
   distinct images under the injection `f`. Moreover, every link preserves `A`/`B`-membership.
3. **Symmetric back-and-forth extension (`extendFwd`, `extendBwd`, `stageMap`):** At even stage
   `2n`, `extendFwd` ensures `n ∈ dom`; at odd stage `2n + 1`, `extendBwd` symmetrically ensures
   `n ∈ ran` by invoking `chaseFwd g (L.map Prod.swap) n`.
4. **Effective Cantor–Schröder–Bernstein & Flagship Theorem 1 (`myhill55_isomorphism_theorem`):**
   - `effective_cantor_schroeder_bernstein`: any two computable injections `f, g : ℕ → ℕ` yield a
     computable bijection `myhillIso f g : ℕ ≃ ℕ` with computable inverse `myhillIso.symm`.
   - `myhill55_isomorphism_theorem`: `OneOneEquiv A B ↔ RecIso A B`.
-/

namespace PNP.Myhill55

open Function

/-! ## Section 1: Finite Partial Bijection Lookups and Pigeonhole Helper -/

/-- Forward lookup in a finite association list `L : List (ℕ × ℕ)`: returns the first paired value
for key `x`, or `none` if `x` does not occur as a first coordinate. -/
def lookupFwd (L : List (ℕ × ℕ)) (x : ℕ) : Option ℕ :=
  L.foldr (fun p acc => if p.1 = x then some p.2 else acc) none

/-- Backward lookup in a finite association list `L : List (ℕ × ℕ)`: returns the first paired key
for value `y`, or `none` if `y` does not occur as a second coordinate. -/
def lookupBwd (L : List (ℕ × ℕ)) (y : ℕ) : Option ℕ :=
  L.foldr (fun p acc => if p.2 = y then some p.1 else acc) none

/-- `lookupFwd` on the empty list returns `none`. -/
@[simp] theorem lookupFwd_nil (x : ℕ) : lookupFwd [] x = none := rfl

/-- `lookupFwd` on a cons list checks the head first. -/
@[simp] theorem lookupFwd_cons (a b x : ℕ) (L : List (ℕ × ℕ)) :
    lookupFwd ((a, b) :: L) x = if a = x then some b else lookupFwd L x := rfl

/-- `lookupBwd` on the empty list returns `none`. -/
@[simp] theorem lookupBwd_nil (y : ℕ) : lookupBwd [] y = none := rfl

/-- `lookupBwd` on a cons list checks the head first. -/
@[simp] theorem lookupBwd_cons (a b y : ℕ) (L : List (ℕ × ℕ)) :
    lookupBwd ((a, b) :: L) y = if b = y then some a else lookupBwd L y := rfl

/-- Forward lookup on the swapped list `L.map Prod.swap` equals backward lookup on `L`. -/
@[simp] theorem lookupFwd_map_swap (L : List (ℕ × ℕ)) (y : ℕ) :
    lookupFwd (L.map Prod.swap) y = lookupBwd L y := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    rcases p with ⟨a, b⟩
    simp [ih]

/-- Backward lookup on the swapped list `L.map Prod.swap` equals forward lookup on `L`. -/
@[simp] theorem lookupBwd_map_swap (L : List (ℕ × ℕ)) (x : ℕ) :
    lookupBwd (L.map Prod.swap) x = lookupFwd L x := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    rcases p with ⟨a, b⟩
    simp [ih]

/-- If `lookupFwd L x = some y`, then `(x, y) ∈ L`. -/
theorem lookupFwd_eq_some_mem {L : List (ℕ × ℕ)} {x y : ℕ} (h : lookupFwd L x = some y) :
    (x, y) ∈ L := by
  induction L with
  | nil => simp at h
  | cons p L ih =>
    rcases p with ⟨a, b⟩
    simp only [lookupFwd_cons] at h
    split_ifs at h with hax
    · injection h with hby
      subst hax; subst hby
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

/-- If `lookupBwd L y = some x`, then `(x, y) ∈ L`. -/
theorem lookupBwd_eq_some_mem {L : List (ℕ × ℕ)} {x y : ℕ} (h : lookupBwd L y = some x) :
    (x, y) ∈ L := by
  induction L with
  | nil => simp at h
  | cons p L ih =>
    rcases p with ⟨a, b⟩
    simp only [lookupBwd_cons] at h
    split_ifs at h with hby
    · injection h with hax
      subst hax; subst hby
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

/-- `lookupFwd L x = none` iff `x` is not in `L.map Prod.fst`. -/
theorem lookupFwd_eq_none_iff {L : List (ℕ × ℕ)} {x : ℕ} :
    lookupFwd L x = none ↔ x ∉ L.map Prod.fst := by
  induction L with
  | nil => simp
  | cons p L ih =>
    rcases p with ⟨a, b⟩
    simp only [lookupFwd_cons, List.map_cons, List.mem_cons, not_or]
    split_ifs with hax
    · subst hax; simp
    · simp [ih, Ne.symm hax]

/-- `lookupBwd L y = none` iff `y` is not in `L.map Prod.snd`. -/
theorem lookupBwd_eq_none_iff {L : List (ℕ × ℕ)} {y : ℕ} :
    lookupBwd L y = none ↔ y ∉ L.map Prod.snd := by
  induction L with
  | nil => simp
  | cons p L ih =>
    rcases p with ⟨a, b⟩
    simp only [lookupBwd_cons, List.map_cons, List.mem_cons, not_or]
    split_ifs with hby
    · subst hby; simp
    · simp [ih, Ne.symm hby]

/-- Under `(L.map Prod.fst).Nodup`, two pairs in `L` with the same first coordinate are equal. -/
theorem eq_snd_of_nodup_fst {L : List (ℕ × ℕ)} (h : (L.map Prod.fst).Nodup)
    {x y₁ y₂ : ℕ} (h1 : (x, y₁) ∈ L) (h2 : (x, y₂) ∈ L) : y₁ = y₂ := by
  induction L with
  | nil => simp at h1
  | cons p L ih =>
    rcases p with ⟨a, b⟩
    simp only [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp h1 with h1' | h1' <;> rcases List.mem_cons.mp h2 with h2' | h2'
    · cases h1'; cases h2'; rfl
    · cases h1'
      exact absurd (List.mem_map.mpr ⟨(x, y₂), h2', rfl⟩) h.1
    · cases h2'
      exact absurd (List.mem_map.mpr ⟨(x, y₁), h1', rfl⟩) h.1
    · exact ih h.2 h1' h2'

/-- Under `(L.map Prod.snd).Nodup`, two pairs in `L` with the same second coordinate are equal. -/
theorem eq_fst_of_nodup_snd {L : List (ℕ × ℕ)} (h : (L.map Prod.snd).Nodup)
    {x₁ x₂ y : ℕ} (h1 : (x₁, y) ∈ L) (h2 : (x₂, y) ∈ L) : x₁ = x₂ := by
  induction L with
  | nil => simp at h1
  | cons p L ih =>
    rcases p with ⟨a, b⟩
    simp only [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp h1 with h1' | h1' <;> rcases List.mem_cons.mp h2 with h2' | h2'
    · cases h1'; cases h2'; rfl
    · cases h1'
      exact absurd (List.mem_map.mpr ⟨(x₂, y), h2', rfl⟩) h.1
    · cases h2'
      exact absurd (List.mem_map.mpr ⟨(x₁, y), h1', rfl⟩) h.1
    · exact ih h.2 h1' h2'

/-- Under `(L.map Prod.fst).Nodup`, `(x, y) ∈ L` implies `lookupFwd L x = some y`. -/
theorem lookupFwd_of_mem {L : List (ℕ × ℕ)} (h : (L.map Prod.fst).Nodup)
    {x y : ℕ} (hmem : (x, y) ∈ L) : lookupFwd L x = some y := by
  cases hlu : lookupFwd L x with
  | none =>
    exact absurd (List.mem_map.mpr ⟨(x, y), hmem, rfl⟩) (lookupFwd_eq_none_iff.mp hlu)
  | some y' =>
    exact congrArg some (eq_snd_of_nodup_fst h (lookupFwd_eq_some_mem hlu) hmem)

/-- Under `(L.map Prod.snd).Nodup`, `(x, y) ∈ L` implies `lookupBwd L y = some x`. -/
theorem lookupBwd_of_mem {L : List (ℕ × ℕ)} (h : (L.map Prod.snd).Nodup)
    {x y : ℕ} (hmem : (x, y) ∈ L) : lookupBwd L y = some x := by
  cases hlu : lookupBwd L y with
  | none =>
    exact absurd (List.mem_map.mpr ⟨(x, y), hmem, rfl⟩) (lookupBwd_eq_none_iff.mp hlu)
  | some x' =>
    exact congrArg some (eq_fst_of_nodup_snd h (lookupBwd_eq_some_mem hlu) hmem)

/-- Elementary list pigeonhole: if `l₁` has no duplicates and every element of `l₁` lies in `l₂`,
then `l₁.length ≤ l₂.length`. -/
theorem nodup_subset_length_le :
    ∀ {l₁ l₂ : List ℕ}, l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | a :: as, l₂, hnd, hsub => by
    rw [List.nodup_cons] at hnd
    have ha₂ : a ∈ l₂ := hsub a List.mem_cons_self
    have hsub' : ∀ x ∈ as, x ∈ l₂.erase a := fun x hx =>
      (List.mem_erase_of_ne (fun hxa => hnd.1 (by rwa [← hxa]))).mpr
        (hsub x (List.mem_cons_of_mem _ hx))
    have ih := nodup_subset_length_le hnd.2 hsub'
    have hlen : (l₂.erase a).length + 1 = l₂.length := by
      rw [List.length_erase_of_mem ha₂]
      exact Nat.sub_add_cancel (List.length_pos_of_mem ha₂)
    simp only [List.length_cons]
    omega

/-- `lookupFwd` is primitive recursive (hence computable). -/
theorem primrec₂_lookupFwd : Primrec₂ lookupFwd := by
  have heq : PrimrecPred (fun p : (List (ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × Option ℕ) => p.2.1.1 = p.1.2) :=
    (Primrec.eq (α := ℕ)).comp
      (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.fst)
  have hstep : Primrec₂ (fun (a : List (ℕ × ℕ) × ℕ) (ps : (ℕ × ℕ) × Option ℕ) =>
      if ps.1.1 = a.2 then some ps.1.2 else ps.2) :=
    Primrec.ite heq
      (Primrec.option_some.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
      (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr Primrec.fst (Primrec.const none) hstep

/-- `lookupBwd` is primitive recursive (hence computable). -/
theorem primrec₂_lookupBwd : Primrec₂ lookupBwd := by
  have heq : PrimrecPred (fun p : (List (ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × Option ℕ) => p.2.1.2 = p.1.2) :=
    (Primrec.eq (α := ℕ)).comp
      (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.fst)
  have hstep : Primrec₂ (fun (a : List (ℕ × ℕ) × ℕ) (ps : (ℕ × ℕ) × Option ℕ) =>
      if ps.1.2 = a.2 then some ps.1.1 else ps.2) :=
    Primrec.ite heq
      (Primrec.option_some.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))
      (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr Primrec.fst (Primrec.const none) hstep

/-! ## Section 2: Alternating Chain Chase and Partial Bijection Invariants -/

/-- A finite association list `L : List (ℕ × ℕ)` is a finite partial bijection if both projections
are duplicate-free. -/
def IsPartialBij (L : List (ℕ × ℕ)) : Prop :=
  (L.map Prod.fst).Nodup ∧ (L.map Prod.snd).Nodup

/-- A finite association list `L` is a finite partial isomorphism between `A` and `B` if it is a
partial bijection preserving membership `p.1 ∈ A ↔ p.2 ∈ B`. -/
def IsPartialIso (A B : Set ℕ) (L : List (ℕ × ℕ)) : Prop :=
  IsPartialBij L ∧ ∀ p ∈ L, p.1 ∈ A ↔ p.2 ∈ B

/-- Swapping coordinates turns a partial bijection into a partial bijection. -/
theorem IsPartialBij.swap {L : List (ℕ × ℕ)} (h : IsPartialBij L) :
    IsPartialBij (L.map Prod.swap) := by
  refine ⟨?_, ?_⟩
  · simpa [List.map_map, Function.comp_def] using h.2
  · simpa [List.map_map, Function.comp_def] using h.1

/-- Swapping coordinates turns a partial isomorphism `(A, B)` into a partial isomorphism `(B, A)`. -/
theorem IsPartialIso.swap {A B : Set ℕ} {L : List (ℕ × ℕ)} (h : IsPartialIso A B L) :
    IsPartialIso B A (L.map Prod.swap) := by
  refine ⟨h.1.swap, fun p hp => ?_⟩
  rcases List.mem_map.mp hp with ⟨⟨a, b⟩, hab, rfl⟩
  exact (h.2 (a, b) hab).symm

/-- One step of Myhill's chain chase: if `f x` is already in `ran L` with preimage `x'`, step to
`x'`; otherwise stay at the fixed point `x`. -/
def chaseStep (f : ℕ → ℕ) (L : List (ℕ × ℕ)) (x : ℕ) : ℕ :=
  match lookupBwd L (f x) with
  | none => x
  | some x' => x'

/-- Fuel-bounded forward chain chase: iterates `chaseStep f L` exactly `L.length` times from `x`
and applies `f`. -/
def chaseFwd (f : ℕ → ℕ) (L : List (ℕ × ℕ)) (x : ℕ) : ℕ :=
  f ((chaseStep f L)^[L.length] x)

/-- Once `lookupBwd L (f x) = none`, `x` is a fixed point of `chaseStep f L`. -/
theorem chaseStep_fixed {f : ℕ → ℕ} {L : List (ℕ × ℕ)} {x : ℕ}
    (h : lookupBwd L (f x) = none) : chaseStep f L x = x := by
  simp [chaseStep, h]

/-- Iterating `chaseStep f L` starting from a fixed point stays at that fixed point. -/
theorem iterate_chaseStep_fixed {f : ℕ → ℕ} {L : List (ℕ × ℕ)} {x : ℕ}
    (h : lookupBwd L (f x) = none) (m : ℕ) : (chaseStep f L)^[m] x = x := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih, chaseStep_fixed h]

/-- **Termination of Myhill's chain chase:** for any injective `f`, any partial bijection `L`, and
any `x₀ ∉ dom L`, `chaseFwd f L x₀` lands strictly outside `ran L`. -/
theorem chaseFwd_not_mem_ran {f : ℕ → ℕ} (hf_inj : Injective f)
    {L : List (ℕ × ℕ)} (hL : IsPartialBij L) {x₀ : ℕ} (hx₀ : x₀ ∉ L.map Prod.fst) :
    chaseFwd f L x₀ ∉ L.map Prod.snd := by
  let u : ℕ → ℕ := fun k => (chaseStep f L)^[k] x₀
  suffices hstop : ∃ k ≤ L.length, lookupBwd L (f (u k)) = none by
    rcases hstop with ⟨k, hkle, hk⟩
    have hEq : u L.length = u k := by
      have hdiff : L.length = (L.length - k) + k := (Nat.sub_add_cancel hkle).symm
      change (chaseStep f L)^[L.length] x₀ = u k
      rw [hdiff, Function.iterate_add_apply]
      exact iterate_chaseStep_fixed hk (L.length - k)
    exact lookupBwd_eq_none_iff.mp (by simpa [chaseFwd, u, hEq] using hk)
  by_contra hno
  push Not at hno
  have hstep : ∀ k ≤ L.length, ∃ x', lookupBwd L (f (u k)) = some x' ∧ (x', f (u k)) ∈ L ∧
      u (k + 1) = x' := by
    intro k hk
    cases hlu : lookupBwd L (f (u k)) with
    | none => exact absurd hlu (hno k hk)
    | some x' =>
      refine ⟨x', rfl, lookupBwd_eq_some_mem hlu, ?_⟩
      dsimp only [u] at hlu ⊢
      rw [Function.iterate_succ_apply']
      simp [chaseStep, hlu]
  have hu_inj : ∀ i j, i < j → j ≤ L.length → u i ≠ u j := by
    intro i
    induction i with
    | zero =>
      intro j hj hjl heq
      obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hj)
      obtain ⟨x', _, hmem, hnext⟩ := hstep j' (Nat.le_of_succ_le hjl)
      have hin : u (j' + 1) ∈ L.map Prod.fst :=
        List.mem_map.mpr ⟨(x', f (u j')), hmem, hnext.symm⟩
      rw [← heq] at hin
      exact hx₀ hin
    | succ i ih =>
      intro j hj hjl heq
      obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.lt_of_le_of_lt (Nat.zero_le _) hj).ne'
      obtain ⟨x₁, _, hmem₁, hnext₁⟩ := hstep i (Nat.le_of_succ_le (Nat.le_of_lt (Nat.lt_of_lt_of_le hj hjl)))
      obtain ⟨x₂, _, hmem₂, hnext₂⟩ := hstep j' (Nat.le_of_succ_le hjl)
      have hx12 : x₁ = x₂ := by rw [← hnext₁, ← hnext₂, heq]
      subst hx12
      have hf_eq : f (u i) = f (u j') := eq_snd_of_nodup_fst hL.1 hmem₁ hmem₂
      exact ih j' (Nat.lt_of_succ_lt_succ hj) (Nat.le_of_succ_le hjl) (hf_inj hf_eq)
  let imgs : List ℕ := (List.range (L.length + 1)).map (fun k => f (u k))
  have hnd : imgs.Nodup := by
    refine List.nodup_map_iff_inj_on List.nodup_range |>.mpr ?_
    intro i hi j hj hij
    rw [List.mem_range] at hi hj
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hu_inj i j hlt (Nat.lt_succ_iff.mp hj) (hf_inj hij)
    · exact hu_inj j i hgt (Nat.lt_succ_iff.mp hi) (hf_inj hij.symm)
  have hsub : ∀ y ∈ imgs, y ∈ L.map Prod.snd := by
    intro y hy
    rcases List.mem_map.mp hy with ⟨k, hk, rfl⟩
    rw [List.mem_range] at hk
    obtain ⟨x', _, hmem, _⟩ := hstep k (Nat.lt_succ_iff.mp hk)
    exact List.mem_map.mpr ⟨(x', f (u k)), hmem, rfl⟩
  have hcard := nodup_subset_length_le hnd hsub
  simp only [imgs, List.length_map, List.length_range] at hcard
  omega

/-- Every iteration of `chaseStep f L` preserves membership in `A` whenever `L` is a partial
isomorphism `(A, B)` and `f` preserves `A ↔ B`. -/
theorem iterate_chaseStep_mem_iff {A B : Set ℕ} {f : ℕ → ℕ}
    (hf_mem : ∀ x, x ∈ A ↔ f x ∈ B) {L : List (ℕ × ℕ)} (hL : IsPartialIso A B L)
    (x₀ : ℕ) (k : ℕ) :
    (chaseStep f L)^[k] x₀ ∈ A ↔ x₀ ∈ A := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    dsimp only [chaseStep]
    cases hlu : lookupBwd L (f ((chaseStep f L)^[k] x₀)) with
    | none => exact ih
    | some x' =>
      have hmem := hL.2 (x', f ((chaseStep f L)^[k] x₀)) (lookupBwd_eq_some_mem hlu)
      exact hmem.trans ((hf_mem _).symm.trans ih)

/-- `chaseFwd f L x₀` preserves membership: `x₀ ∈ A ↔ chaseFwd f L x₀ ∈ B`. -/
theorem chaseFwd_mem_iff {A B : Set ℕ} {f : ℕ → ℕ}
    (hf_mem : ∀ x, x ∈ A ↔ f x ∈ B) {L : List (ℕ × ℕ)} (hL : IsPartialIso A B L) (x₀ : ℕ) :
    x₀ ∈ A ↔ chaseFwd f L x₀ ∈ B := by
  unfold chaseFwd
  exact (iterate_chaseStep_mem_iff hf_mem hL x₀ L.length).symm.trans (hf_mem _)

/-! ## Section 3: Back-and-Forth Stage Construction (`extendFwd`, `extendBwd`, `stageMap`) -/

/-- Forward extension step: if `x` is already in `dom L`, leave `L` unchanged; otherwise prepend
`(x, chaseFwd f L x)` to `L`. -/
def extendFwd (f : ℕ → ℕ) (L : List (ℕ × ℕ)) (x : ℕ) : List (ℕ × ℕ) :=
  match lookupFwd L x with
  | some _ => L
  | none => (x, chaseFwd f L x) :: L

/-- Backward extension step: if `y` is already in `ran L`, leave `L` unchanged; otherwise prepend
`(chaseFwd g (L.map Prod.swap) y, y)` to `L`. -/
def extendBwd (g : ℕ → ℕ) (L : List (ℕ × ℕ)) (y : ℕ) : List (ℕ × ℕ) :=
  match lookupBwd L y with
  | some _ => L
  | none => (chaseFwd g (L.map Prod.swap) y, y) :: L

/-- Explicit stage-by-stage back-and-forth finite partial bijection `stageMap f g : ℕ → List (ℕ × ℕ)`.
At even stage `2n`, `extendFwd` covers `n` in the domain; at odd stage `2n + 1`, `extendBwd`
covers `n` in the range. -/
def stageMap (f g : ℕ → ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | s + 1 =>
    let L := stageMap f g s
    if s % 2 = 0 then extendFwd f L (s / 2)
    else extendBwd g L (s / 2)

/-- `extendFwd` preserves every existing pair in `L`. -/
theorem extendFwd_subset (f : ℕ → ℕ) (L : List (ℕ × ℕ)) (x : ℕ) :
    ∀ p ∈ L, p ∈ extendFwd f L x := by
  intro p hp
  unfold extendFwd
  cases lookupFwd L x with
  | some _ => exact hp
  | none => exact List.mem_cons_of_mem _ hp

/-- `extendBwd` preserves every existing pair in `L`. -/
theorem extendBwd_subset (g : ℕ → ℕ) (L : List (ℕ × ℕ)) (y : ℕ) :
    ∀ p ∈ L, p ∈ extendBwd g L y := by
  intro p hp
  unfold extendBwd
  cases lookupBwd L y with
  | some _ => exact hp
  | none => exact List.mem_cons_of_mem _ hp

/-- After `extendFwd f L x`, `x` is in the domain `dom (extendFwd f L x)`. -/
theorem extendFwd_mem_dom (f : ℕ → ℕ) (L : List (ℕ × ℕ)) (x : ℕ) :
    x ∈ (extendFwd f L x).map Prod.fst := by
  unfold extendFwd
  cases hlu : lookupFwd L x with
  | some y => exact List.mem_map.mpr ⟨(x, y), lookupFwd_eq_some_mem hlu, rfl⟩
  | none => exact List.mem_cons_self

/-- After `extendBwd g L y`, `y` is in the range `ran (extendBwd g L y)`. -/
theorem extendBwd_mem_ran (g : ℕ → ℕ) (L : List (ℕ × ℕ)) (y : ℕ) :
    y ∈ (extendBwd g L y).map Prod.snd := by
  unfold extendBwd
  cases hlu : lookupBwd L y with
  | some x => exact List.mem_map.mpr ⟨(x, y), lookupBwd_eq_some_mem hlu, rfl⟩
  | none => exact List.mem_cons_self

/-- `extendFwd` preserves `IsPartialBij` whenever `f` is injective. -/
theorem extendFwd_isPartialBij {f : ℕ → ℕ} (hf_inj : Injective f)
    {L : List (ℕ × ℕ)} (hL : IsPartialBij L) (x : ℕ) :
    IsPartialBij (extendFwd f L x) := by
  unfold extendFwd
  cases hlu : lookupFwd L x with
  | some _ => exact hL
  | none =>
    have hx : x ∉ L.map Prod.fst := lookupFwd_eq_none_iff.mp hlu
    have hy : chaseFwd f L x ∉ L.map Prod.snd := chaseFwd_not_mem_ran hf_inj hL hx
    exact ⟨List.nodup_cons.mpr ⟨hx, hL.1⟩, List.nodup_cons.mpr ⟨hy, hL.2⟩⟩

/-- `extendBwd` preserves `IsPartialBij` whenever `g` is injective. -/
theorem extendBwd_isPartialBij {g : ℕ → ℕ} (hg_inj : Injective g)
    {L : List (ℕ × ℕ)} (hL : IsPartialBij L) (y : ℕ) :
    IsPartialBij (extendBwd g L y) := by
  unfold extendBwd
  cases hlu : lookupBwd L y with
  | some _ => exact hL
  | none =>
    have hy : y ∉ L.map Prod.snd := lookupBwd_eq_none_iff.mp hlu
    have hy' : y ∉ (L.map Prod.swap).map Prod.fst := by
      simpa [List.map_map, Function.comp_def] using hy
    have hx' : chaseFwd g (L.map Prod.swap) y ∉ (L.map Prod.swap).map Prod.snd :=
      chaseFwd_not_mem_ran hg_inj hL.swap hy'
    have hx : chaseFwd g (L.map Prod.swap) y ∉ L.map Prod.fst := by
      simpa [List.map_map, Function.comp_def] using hx'
    exact ⟨List.nodup_cons.mpr ⟨hx, hL.1⟩, List.nodup_cons.mpr ⟨hy, hL.2⟩⟩

/-- `extendFwd` preserves `IsPartialIso A B`. -/
theorem extendFwd_isPartialIso {A B : Set ℕ} {f : ℕ → ℕ} (hf_inj : Injective f)
    (hf_mem : ∀ x, x ∈ A ↔ f x ∈ B) {L : List (ℕ × ℕ)} (hL : IsPartialIso A B L) (x : ℕ) :
    IsPartialIso A B (extendFwd f L x) := by
  refine ⟨extendFwd_isPartialBij hf_inj hL.1 x, fun p hp => ?_⟩
  unfold extendFwd at hp
  cases hlu : lookupFwd L x with
  | some _ =>
    rw [hlu] at hp
    exact hL.2 p hp
  | none =>
    rw [hlu] at hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact chaseFwd_mem_iff hf_mem hL x
    · exact hL.2 p hp'

/-- `extendBwd` preserves `IsPartialIso A B`. -/
theorem extendBwd_isPartialIso {A B : Set ℕ} {g : ℕ → ℕ} (hg_inj : Injective g)
    (hg_mem : ∀ y, y ∈ B ↔ g y ∈ A) {L : List (ℕ × ℕ)} (hL : IsPartialIso A B L) (y : ℕ) :
    IsPartialIso A B (extendBwd g L y) := by
  refine ⟨extendBwd_isPartialBij hg_inj hL.1 y, fun p hp => ?_⟩
  unfold extendBwd at hp
  cases hlu : lookupBwd L y with
  | some _ =>
    rw [hlu] at hp
    exact hL.2 p hp
  | none =>
    rw [hlu] at hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact (chaseFwd_mem_iff hg_mem hL.swap y).symm
    · exact hL.2 p hp'

/-- Every stage `stageMap f g s` is a finite partial bijection whenever `f` and `g` are injective. -/
theorem stageMap_isPartialBij {f g : ℕ → ℕ} (hf_inj : Injective f) (hg_inj : Injective g) (s : ℕ) :
    IsPartialBij (stageMap f g s) := by
  induction s with
  | zero => exact ⟨List.nodup_nil, List.nodup_nil⟩
  | succ s ih =>
    simp only [stageMap]
    split_ifs
    · exact extendFwd_isPartialBij hf_inj ih _
    · exact extendBwd_isPartialBij hg_inj ih _

/-- Every stage `stageMap f g s` is a finite partial isomorphism between `A` and `B`. -/
theorem stageMap_isPartialIso {A B : Set ℕ} {f g : ℕ → ℕ}
    (hf_inj : Injective f) (hf_mem : ∀ x, x ∈ A ↔ f x ∈ B)
    (hg_inj : Injective g) (hg_mem : ∀ y, y ∈ B ↔ g y ∈ A) (s : ℕ) :
    IsPartialIso A B (stageMap f g s) := by
  induction s with
  | zero => exact ⟨⟨List.nodup_nil, List.nodup_nil⟩, fun _ hp => nomatch hp⟩
  | succ s ih =>
    simp only [stageMap]
    split_ifs
    · exact extendFwd_isPartialIso hf_inj hf_mem ih _
    · exact extendBwd_isPartialIso hg_inj hg_mem ih _

/-- Monotonicity of `stageMap`: every pair present at stage `s` remains present at every stage
`t ≥ s`. -/
theorem stageMap_mono {f g : ℕ → ℕ} {s t : ℕ} (hst : s ≤ t) :
    ∀ p ∈ stageMap f g s, p ∈ stageMap f g t := by
  induction t with
  | zero =>
    obtain rfl : s = 0 := Nat.le_zero.mp hst
    exact fun _ hp => hp
  | succ t ih =>
    rcases Nat.le_succ_iff.mp hst with hle | rfl
    · intro p hp
      have hpt := ih hle p hp
      simp only [stageMap]
      split_ifs
      · exact extendFwd_subset _ _ _ p hpt
      · exact extendBwd_subset _ _ _ p hpt
    · exact fun _ hp => hp

/-- Every `x : ℕ` enters the domain of `stageMap f g` by stage `2 * x + 1`. -/
theorem stageMap_dom_covered (f g : ℕ → ℕ) (x : ℕ) :
    x ∈ (stageMap f g (2 * x + 1)).map Prod.fst := by
  have heven : (2 * x) % 2 = 0 := by omega
  have hdiv : (2 * x) / 2 = x := by omega
  simp only [stageMap, heven, ↓reduceIte, hdiv]
  exact extendFwd_mem_dom f (stageMap f g (2 * x)) x

/-- Every `y : ℕ` enters the range of `stageMap f g` by stage `2 * y + 2`. -/
theorem stageMap_ran_covered (f g : ℕ → ℕ) (y : ℕ) :
    y ∈ (stageMap f g (2 * y + 2)).map Prod.snd := by
  have hodd : ¬ ((2 * y + 1) % 2 = 0) := by omega
  have hdiv : (2 * y + 1) / 2 = y := by omega
  simp only [stageMap, hodd, ↓reduceIte, hdiv]
  exact extendBwd_mem_ran g (stageMap f g (2 * y + 1)) y

/-! ## Section 4: Computability of the Stage Construction -/

/-- `chaseStep f` is computable whenever `f` is computable. -/
theorem computable_chaseStep {f : ℕ → ℕ} (hf : Computable f) :
    Computable₂ (chaseStep f) := by
  have hlu : Computable (fun p : List (ℕ × ℕ) × ℕ => lookupBwd p.1 (f p.2)) :=
    primrec₂_lookupBwd.to_comp.comp Computable.fst (hf.comp Computable.snd)
  refine (Computable.option_casesOn hlu Computable.snd
    (Computable.snd (α := List (ℕ × ℕ) × ℕ) (β := ℕ)).to₂).of_eq fun ⟨L, x⟩ => ?_
  unfold chaseStep
  cases lookupBwd L (f x) <;> rfl

/-- `chaseFwd f` is computable whenever `f` is computable. -/
theorem computable_chaseFwd {f : ℕ → ℕ} (hf : Computable f) :
    Computable₂ (chaseFwd f) := by
  have hstep : Computable₂ (fun (a : List (ℕ × ℕ) × ℕ) (yi : ℕ × ℕ) => chaseStep f a.1 yi.2) :=
    ((computable_chaseStep hf).comp
      (Computable.fst.comp Computable.fst) (Computable.snd.comp Computable.snd)).to₂
  have hiter : Computable (fun p : List (ℕ × ℕ) × ℕ =>
      Nat.rec (motive := fun _ => ℕ) p.2 (fun _ ih => chaseStep f p.1 ih) p.1.length) :=
    Computable.nat_rec (Primrec.list_length.to_comp.comp Computable.fst) Computable.snd hstep
  have hiter_eq : Computable (fun p : List (ℕ × ℕ) × ℕ => (chaseStep f p.1)^[p.1.length] p.2) := by
    refine hiter.of_eq fun ⟨L, x⟩ => ?_
    generalize L.length = n
    induction n with
    | zero => rfl
    | succ n ih => simp [Function.iterate_succ_apply', ih]
  exact hf.comp hiter_eq

/-- `extendFwd f` is computable whenever `f` is computable. -/
theorem computable_extendFwd {f : ℕ → ℕ} (hf : Computable f) :
    Computable₂ (extendFwd f) := by
  have hlu : Computable (fun p : List (ℕ × ℕ) × ℕ => lookupFwd p.1 p.2) :=
    primrec₂_lookupFwd.to_comp
  have hcons : Computable (fun p : List (ℕ × ℕ) × ℕ => (p.2, chaseFwd f p.1 p.2) :: p.1) :=
    Primrec.list_cons.to_comp.comp (Computable.snd.pair (computable_chaseFwd hf)) Computable.fst
  refine (Computable.option_casesOn hlu hcons
    (Computable.fst.comp (Computable.fst (α := List (ℕ × ℕ) × ℕ) (β := ℕ))).to₂).of_eq
    fun ⟨L, x⟩ => ?_
  unfold extendFwd
  cases lookupFwd L x <;> rfl

/-- `extendBwd g` is computable whenever `g` is computable. -/
theorem computable_extendBwd {g : ℕ → ℕ} (hg : Computable g) :
    Computable₂ (extendBwd g) := by
  have hswap : Primrec (fun L : List (ℕ × ℕ) => L.map Prod.swap) :=
    Primrec.list_map Primrec.id
      ((Primrec.snd.comp Primrec.snd).pair (Primrec.fst.comp Primrec.snd)).to₂
  have hlu : Computable (fun p : List (ℕ × ℕ) × ℕ => lookupBwd p.1 p.2) :=
    primrec₂_lookupBwd.to_comp
  have hchase : Computable (fun p : List (ℕ × ℕ) × ℕ => chaseFwd g (p.1.map Prod.swap) p.2) :=
    (computable_chaseFwd hg).comp (hswap.to_comp.comp Computable.fst) Computable.snd
  have hcons : Computable (fun p : List (ℕ × ℕ) × ℕ =>
      (chaseFwd g (p.1.map Prod.swap) p.2, p.2) :: p.1) :=
    Primrec.list_cons.to_comp.comp (hchase.pair Computable.snd) Computable.fst
  refine (Computable.option_casesOn hlu hcons
    (Computable.fst.comp (Computable.fst (α := List (ℕ × ℕ) × ℕ) (β := ℕ))).to₂).of_eq
    fun ⟨L, y⟩ => ?_
  unfold extendBwd
  cases lookupBwd L y <;> rfl

/-- `stageMap f g` is computable whenever `f` and `g` are computable. -/
theorem computable_stageMap {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable (stageMap f g) := by
  have hmod : Computable (fun p : ℕ × (ℕ × List (ℕ × ℕ)) => p.2.1 % 2) :=
    Primrec.nat_mod.to_comp.comp (Computable.fst.comp Computable.snd) (Computable.const 2)
  have heven : Computable (fun p : ℕ × (ℕ × List (ℕ × ℕ)) => decide (p.2.1 % 2 = 0)) :=
    computable_nat_eq_decide.comp (hmod.pair (Computable.const 0))
  have hhalf : Computable (fun p : ℕ × (ℕ × List (ℕ × ℕ)) => p.2.1 / 2) :=
    Primrec.nat_div.to_comp.comp (Computable.fst.comp Computable.snd) (Computable.const 2)
  have hcur : Computable (fun p : ℕ × (ℕ × List (ℕ × ℕ)) => p.2.2) :=
    Computable.snd.comp Computable.snd
  have hstep : Computable₂ (fun (_ : ℕ) (sL : ℕ × List (ℕ × ℕ)) =>
      cond (decide (sL.1 % 2 = 0)) (extendFwd f sL.2 (sL.1 / 2))
        (extendBwd g sL.2 (sL.1 / 2))) :=
    (Computable.cond heven
      ((computable_extendFwd hf).comp hcur hhalf)
      ((computable_extendBwd hg).comp hcur hhalf)).to₂
  have hrec : Computable (fun n : ℕ =>
      Nat.rec (motive := fun _ => List (ℕ × ℕ)) []
        (fun s L => cond (decide (s % 2 = 0)) (extendFwd f L (s / 2))
          (extendBwd g L (s / 2))) n) :=
    Computable.nat_rec Computable.id (Computable.const []) hstep
  refine hrec.of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih =>
    change cond (decide (n % 2 = 0))
        (extendFwd f (Nat.rec [] (fun s L => cond (decide (s % 2 = 0))
          (extendFwd f L (s / 2)) (extendBwd g L (s / 2))) n) (n / 2))
        (extendBwd g (Nat.rec [] (fun s L => cond (decide (s % 2 = 0))
          (extendFwd f L (s / 2)) (extendBwd g L (s / 2))) n) (n / 2)) =
      stageMap f g (n + 1)
    rw [ih]
    simp only [stageMap, Bool.cond_decide]

/-! ## Section 5: Effective Cantor–Schröder–Bernstein & Flagship Theorem 1 -/

/-- Forward map of Myhill's back-and-forth bijection: evaluates `x` at stage `2 * x + 1`. -/
def myhillToFun (f g : ℕ → ℕ) (x : ℕ) : ℕ :=
  (lookupFwd (stageMap f g (2 * x + 1)) x).getD 0

/-- Inverse map of Myhill's back-and-forth bijection: evaluates `y` at stage `2 * y + 2`. -/
def myhillInvFun (f g : ℕ → ℕ) (y : ℕ) : ℕ :=
  (lookupBwd (stageMap f g (2 * y + 2)) y).getD 0

/-- `(x, myhillToFun f g x)` belongs to `stageMap f g (2 * x + 1)`. -/
theorem mem_stageMap_myhillToFun (f g : ℕ → ℕ) (x : ℕ) :
    (x, myhillToFun f g x) ∈ stageMap f g (2 * x + 1) := by
  have hcov := stageMap_dom_covered f g x
  unfold myhillToFun
  cases hlu : lookupFwd (stageMap f g (2 * x + 1)) x with
  | none => exact absurd hcov (lookupFwd_eq_none_iff.mp hlu)
  | some y => exact lookupFwd_eq_some_mem hlu

/-- `(myhillInvFun f g y, y)` belongs to `stageMap f g (2 * y + 2)`. -/
theorem mem_stageMap_myhillInvFun (f g : ℕ → ℕ) (y : ℕ) :
    (myhillInvFun f g y, y) ∈ stageMap f g (2 * y + 2) := by
  have hcov := stageMap_ran_covered f g y
  unfold myhillInvFun
  cases hlu : lookupBwd (stageMap f g (2 * y + 2)) y with
  | none => exact absurd hcov (lookupBwd_eq_none_iff.mp hlu)
  | some x => exact lookupBwd_eq_some_mem hlu

/-- Left inverse law: `myhillInvFun f g (myhillToFun f g x) = x`. -/
theorem myhillInvFun_myhillToFun {f g : ℕ → ℕ} (hf_inj : Injective f) (hg_inj : Injective g)
    (x : ℕ) : myhillInvFun f g (myhillToFun f g x) = x := by
  let y := myhillToFun f g x
  let M := max (2 * x + 1) (2 * y + 2)
  have h1 : (x, y) ∈ stageMap f g M :=
    stageMap_mono (Nat.le_max_left _ _) _ (mem_stageMap_myhillToFun f g x)
  have h2 : (myhillInvFun f g y, y) ∈ stageMap f g M :=
    stageMap_mono (Nat.le_max_right _ _) _ (mem_stageMap_myhillInvFun f g y)
  exact eq_fst_of_nodup_snd (stageMap_isPartialBij hf_inj hg_inj M).2 h2 h1

/-- Right inverse law: `myhillToFun f g (myhillInvFun f g y) = y`. -/
theorem myhillToFun_myhillInvFun {f g : ℕ → ℕ} (hf_inj : Injective f) (hg_inj : Injective g)
    (y : ℕ) : myhillToFun f g (myhillInvFun f g y) = y := by
  let x := myhillInvFun f g y
  let M := max (2 * x + 1) (2 * y + 2)
  have h1 : (x, myhillToFun f g x) ∈ stageMap f g M :=
    stageMap_mono (Nat.le_max_left _ _) _ (mem_stageMap_myhillToFun f g x)
  have h2 : (x, y) ∈ stageMap f g M :=
    stageMap_mono (Nat.le_max_right _ _) _ (mem_stageMap_myhillInvFun f g y)
  exact eq_snd_of_nodup_fst (stageMap_isPartialBij hf_inj hg_inj M).1 h1 h2

/-- Explicit bijection `myhillIso f g : ℕ ≃ ℕ` assembled from `myhillToFun` and `myhillInvFun`. -/
def myhillIso {f g : ℕ → ℕ} (hf_inj : Injective f) (hg_inj : Injective g) : ℕ ≃ ℕ where
  toFun := myhillToFun f g
  invFun := myhillInvFun f g
  left_inv := myhillInvFun_myhillToFun hf_inj hg_inj
  right_inv := myhillToFun_myhillInvFun hf_inj hg_inj

/-- `myhillToFun f g` is computable whenever `f` and `g` are computable. -/
theorem computable_myhillToFun {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable (myhillToFun f g) := by
  have hidx : Computable (fun x : ℕ => 2 * x + 1) :=
    (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)).to_comp
  have hlu : Computable (fun x : ℕ => lookupFwd (stageMap f g (2 * x + 1)) x) :=
    primrec₂_lookupFwd.to_comp.comp ((computable_stageMap hf hg).comp hidx) Computable.id
  exact Computable.option_getD hlu (Computable.const 0)

/-- `myhillInvFun f g` is computable whenever `f` and `g` are computable. -/
theorem computable_myhillInvFun {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable (myhillInvFun f g) := by
  have hidx : Computable (fun y : ℕ => 2 * y + 2) :=
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id) (Primrec.const 2)).to_comp
  have hlu : Computable (fun y : ℕ => lookupBwd (stageMap f g (2 * y + 2)) y) :=
    primrec₂_lookupBwd.to_comp.comp ((computable_stageMap hf hg).comp hidx) Computable.id
  exact Computable.option_getD hlu (Computable.const 0)

/-- **Effective Cantor–Schröder–Bernstein Theorem on `ℕ`:** any two computable injections
`f, g : ℕ → ℕ` yield a computable bijection `myhillIso hf_inj hg_inj : ℕ ≃ ℕ` whose inverse is
also computable. -/
theorem effective_cantor_schroeder_bernstein {f g : ℕ → ℕ}
    (hf : Computable f) (hf_inj : Injective f)
    (hg : Computable g) (hg_inj : Injective g) :
    Computable (myhillIso hf_inj hg_inj) ∧ Computable (myhillIso hf_inj hg_inj).symm :=
  ⟨computable_myhillToFun hf hg, computable_myhillInvFun hf hg⟩

/-- `myhillIso` preserves set membership `x ∈ A ↔ myhillIso x ∈ B`. -/
theorem myhillIso_mem_iff {A B : Set ℕ} {f g : ℕ → ℕ}
    (hf_inj : Injective f) (hf_mem : ∀ x, x ∈ A ↔ f x ∈ B)
    (hg_inj : Injective g) (hg_mem : ∀ y, y ∈ B ↔ g y ∈ A) (x : ℕ) :
    x ∈ A ↔ myhillIso hf_inj hg_inj x ∈ B :=
  (stageMap_isPartialIso hf_inj hf_mem hg_inj hg_mem (2 * x + 1)).2
    (x, myhillToFun f g x) (mem_stageMap_myhillToFun f g x)

/-- **Flagship Theorem 1 — Myhill's Isomorphism Theorem (Myhill 1955, Theorem 5):**
Two sets `A, B : Set ℕ` are one-one equivalent (`A ≡_1 B`) if and only if they are recursively
isomorphic (`A ≡ B`). -/
theorem myhill55_isomorphism_theorem (A B : Set ℕ) :
    OneOneEquiv A B ↔ RecIso A B := by
  constructor
  · rintro ⟨⟨f, hf, hf_inj, hf_mem⟩, ⟨g, hg, hg_inj, hg_mem⟩⟩
    exact ⟨myhillIso hf_inj hg_inj, computable_myhillToFun hf hg, computable_myhillInvFun hf hg,
      myhillIso_mem_iff hf_inj hf_mem hg_inj hg_mem⟩
  · exact RecIso.toOneOneEquiv

end PNP.Myhill55
