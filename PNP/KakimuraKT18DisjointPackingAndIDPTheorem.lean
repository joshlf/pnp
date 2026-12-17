/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Init.Data.Rat.Lemmas
import PNP.Kamiyama10QuasiAdditiveLPDualityCore
import PNP.KakimuraKT18BBranchingSparsityCore
import PNP.KakimuraKT18MultiPhaseGreedyAndTDICore

/-!
# Disjoint b-Branching Packing, Covering, Integer Decomposition Property, and Convex-Hull Equality

This module formalizes Section 4.1 and Section 4.3 of Naonori Kakimura, Naoyuki Kamiyama, and
Kenjiro Takazawa, *"The b-branching problem in digraphs"* (`arXiv:1802.02381v1`, *MFCS 2018*
LIPIcs 117:12, *DAM* 283 (2020)), incorporating three constructive repairs to the published proofs:

1. **Cut Submodularity & Repaired Lemma 9 (`Section 1`):**
   - Proves submodularity of `cutIn` (`cutIn_submodular`) and supermodularity of multiset induced
     arc counts (`multIndCount_supermodular`).
   - Formalizes the demand-saturation function `satDemandCount` and proves **intersecting**
     supermodularity (`lemma9_intersecting_supermodular`) plus its exact equality characterization
     (`lemma9_eq_char`), repairing the published claim of global supermodularity (which fails on
     disjoint sets).
2. **Theorem 10 & Theorem 8 (`Section 2`):**
   - Proves **Theorem 10** (`theorem10_disjoint_bBranchings`): exact necessary and sufficient cut
     conditions `(27), (30), (31)` for packing `k` arc-disjoint `b`-branchings with prescribed
     indegree vectors `b_1, ..., b_k`.
   - Derives **Theorem 8** (`theorem8_prescribed_indegree`) as the `k = 1` specialization (validating
     existence directly against `b`-branching sparsity rather than `b'`-branching sparsity).
3. **Corollary 14 (`Section 3`):**
   - Proves **Corollary 14** (`corollary14_partition_and_covering`): equivalence of partitioning `A`
     into `k` `b`-branchings, covering `A` by `k` `b`-branchings, and inequalities `(45)-(46)`.
4. **Repaired Corollary 15 (IDP) & Literal Convex-Hull Polytope Equality (`Section 4`):**
   - Proves **Corollary 15** (`corollary15_idp`): the `b`-branching polytope `P_b` has the integer
     decomposition property, repairing the parallel-arc multiplicity flaw in the published reduction
     to Corollary 14 via a square-potential exchange induction (`Psi(M) = sum_{i,a} M(i,a)^2`) using
     intersecting tightness closure.
   - Derives literal polytope equality `theorem7_polytope_eq_convHull`: `PrimalFeasible D b x` iff
     `x` is a rational convex combination of `b`-branching characteristic vectors.
-/

set_option autoImplicit false

namespace PNP.KakimuraKT18

open PNP.Kamiyama10QuasiAdditiveLPDualityCore
  (ratListSum ratListSum_congr ratListSum_add ratListSum_mul_left ratListSum_mul_right
   ratListSum_le_ratListSum ratListSum_swap)

/-! ## Section 1: List-Sum Utilities, Minimum-Mask Finder, Cut Submodularity, and Repaired Lemma 9 -/

private theorem natListSum_map {α β : Type} (l : List α) (φ : α → β) (f : β → Nat) :
    natListSum (l.map φ) f = natListSum l (fun x => f (φ x)) := by
  induction l with | nil => rfl | cons a l ih => simp [ih]

private theorem natListSum_finRange_getElem {β : Type} (l : List β) (h : β → Nat) :
    natListSum (List.finRange l.length) (fun i => h (l[i.val]'i.isLt)) = natListSum l h := by induction l with
  | nil => rfl
  | cons a l ih =>
      simp only [List.length_cons, List.finRange_succ, natListSum_cons, natListSum_map]
      exact congrArg (h a + ·) ih

private theorem natListSum_flatMap {α β : Type} (l : List α) (f : α → List β) (h : β → Nat) :
    natListSum (l.flatMap f) h = natListSum l (fun a => natListSum (f a) h) := by
  induction l with | nil => rfl | cons a l ih => simp [List.flatMap_cons, natListSum_append, ih]

private theorem natListSum_replicate {β : Type} (c : Nat) (x : β) (h : β → Nat) :
    natListSum (List.replicate c x) h = c * h x := by
  induction c with | zero => simp | succ c ih => simp [List.replicate_succ, ih, Nat.succ_mul]; omega

private theorem natListSum_finRange_succ_last (n : Nat) (g : Fin (n + 1) → Nat) :
    natListSum (List.finRange (n + 1)) g = natListSum (List.finRange n) (fun i => g i.castSucc) + g (Fin.last n) := by
  have h := congrArg (fun l => natListSum l g) (List.finRange_succ_last (n := n))
  simpa [natListSum_append, natListSum_map] using h

private theorem natListSum_finRange_add (m₁ m₂ : Nat) (f : Fin (m₁ + m₂) → Nat) :
    natListSum (List.finRange (m₁ + m₂)) f =
      natListSum (List.finRange m₁) (fun i => f ⟨i.val, by omega⟩) +
      natListSum (List.finRange m₂) (fun j => f ⟨m₁ + j.val, by omega⟩) := by induction m₂ with
  | zero => simp [Nat.add_zero]
  | succ m₂ ih =>
      have h1 : natListSum (List.finRange (m₁ + (m₂ + 1))) f =
          natListSum (List.finRange (m₁ + m₂)) (fun i => f i.castSucc) + f (Fin.last (m₁ + m₂)) :=
        natListSum_finRange_succ_last (m₁ + m₂) f
      have h2 := natListSum_finRange_succ_last m₂ (fun j => f ⟨m₁ + j.val, by omega⟩)
      rw [h1, h2, ih (fun u => f u.castSucc)]
      simp only [Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.last]; omega

private theorem natListSum_finRange_add_eq {m m₁ m₂ : Nat} (hm : m = m₁ + m₂) (f : Fin m → Nat) :
    natListSum (List.finRange m) f =
      natListSum (List.finRange m₁) (fun i => f ⟨i.val, by omega⟩) +
      natListSum (List.finRange m₂) (fun j => f ⟨m₁ + j.val, by omega⟩) := by
  subst hm; exact natListSum_finRange_add m₁ m₂ f

private theorem natListSum_const_finRange (k c : Nat) :
    natListSum (List.finRange k) (fun _ => c) = k * c := by
  have h : ∀ l : List (Fin k), natListSum l (fun _ => c) = l.length * c := by
    intro l; induction l with | nil => simp | cons _ l ih => simp [ih, Nat.succ_mul]; omega
  rw [h, List.length_finRange]

private theorem natListSum_eq_of_one {α : Type} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    {f g : α → Nat} {a : α} (ha : a ∈ l) (hoth : ∀ x, x ≠ a → f x = g x) :
    natListSum l f + g a = natListSum l g + f a := by
  rw [natListSum_split_mem hnd f ha, natListSum_split_mem hnd g ha]
  have hr : natListSum l (fun x => if x = a then 0 else f x) =
      natListSum l (fun x => if x = a then 0 else g x) :=
    natListSum_congr fun x _ => by by_cases h : x = a; simp [h]; simp [h, hoth x h]
  omega

private theorem natListSum_split_two {α : Type} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    (f : α → Nat) {a b : α} (ha : a ∈ l) (hb : b ∈ l) (hab : b ≠ a) :
    natListSum l f = f a + f b + natListSum l (fun x => if x = b then 0 else if x = a then 0 else f x) := by
  rw [natListSum_split_mem hnd f ha, natListSum_split_mem hnd (fun x => if x = a then 0 else f x) hb]
  simp only [hab, ↓reduceIte]; omega

private theorem natListSum_eq_of_two {α : Type} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    {f g : α → Nat} {a b : α} (ha : a ∈ l) (hb : b ∈ l) (hab : b ≠ a)
    (hoth : ∀ x, x ≠ a → x ≠ b → f x = g x) :
    natListSum l f + (g a + g b) = natListSum l g + (f a + f b) := by
  rw [natListSum_split_two hnd f ha hb hab, natListSum_split_two hnd g ha hb hab]
  have hr : natListSum l (fun x => if x = b then 0 else if x = a then 0 else f x) =
      natListSum l (fun x => if x = b then 0 else if x = a then 0 else g x) :=
    natListSum_congr fun x _ => by
      by_cases h1 : x = b
      · simp [h1]
      · by_cases h2 : x = a; simp [h2]; simp [h1, h2, hoth x h2 h1]
  omega

private theorem exists_of_not_forall_fin_local {k : Nat} {P : Fin k → Prop} [DecidablePred P]
    (h : ¬ ∀ i : Fin k, P i) : ∃ i : Fin k, ¬ P i := by
  have haux : ∀ l : List (Fin k), (¬ ∀ x ∈ l, P x) → ∃ x ∈ l, ¬ P x := by
    intro l; induction l with
    | nil => intro h0; exact False.elim (h0 fun _ hx => nomatch hx)
    | cons a l ih =>
        intro h0; by_cases ha : P a
        · obtain ⟨x, hx, hnx⟩ := ih fun hl => h0 fun y hy => by
            rcases List.mem_cons.mp hy with rfl | hyl; exact ha; exact hl y hyl
          exact ⟨x, List.mem_cons_of_mem a hx, hnx⟩
        · exact ⟨a, List.mem_cons_self, ha⟩
  obtain ⟨i, _, hni⟩ := haux (List.finRange k) fun hl => h fun i => hl i (List.mem_finRange i)
  exact ⟨i, hni⟩

/-- Constructive search for a minimum-cardinality mask `S : Mask n` satisfying boolean predicate `P`. -/
def findMinMaskAux {n : Nat} (P : Mask n → Bool) :
    List (Mask n) → Option (Mask n) → Option (Mask n)
  | [], best => best
  | S :: rest, best =>
      if P S then
        let best' := match best with
          | none => some S
          | some B => if vertCard (memMask S) < vertCard (memMask B) then some S else some B
        findMinMaskAux P rest best'
      else findMinMaskAux P rest best

/-- Find a minimum-cardinality mask `S : Mask n` satisfying `P S = true`, if any exists. -/
def findMinMask {n : Nat} (P : Mask n → Bool) : Option (Mask n) := findMinMaskAux P (List.finRange (2 ^ n)) none

private theorem findMinMaskAux_some_ne_none {n : Nat} (P : Mask n → Bool) (l : List (Mask n))
    (B : Mask n) : findMinMaskAux P l (some B) ≠ none := by induction l generalizing B with
  | nil => intro h; cases h
  | cons S rest ih => unfold findMinMaskAux; split; dsimp only; split; exact ih S; exact ih B; exact ih B

private theorem findMinMaskAux_none {n : Nat} (P : Mask n → Bool) (l : List (Mask n))
    (h : findMinMaskAux P l none = none) : ∀ S ∈ l, P S = false := by induction l with
  | nil => intro _ hm; cases hm
  | cons S rest ih =>
      intro T hT; unfold findMinMaskAux at h; cases hPS : P S with
      | true => rw [hPS] at h; simp only [↓reduceIte] at h; exact False.elim (findMinMaskAux_some_ne_none P rest S h)
      | false =>
          rw [hPS] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
          rcases List.mem_cons.mp hT with rfl | hTr; exact hPS; exact ih h T hTr

private theorem findMinMaskAux_some {n : Nat} (P : Mask n → Bool) (l : List (Mask n))
    (best : Option (Mask n)) (R : Mask n) (hb : ∀ B, best = some B → P B = true)
    (hres : findMinMaskAux P l best = some R) :
    P R = true ∧ (∀ B, best = some B → vertCard (memMask R) ≤ vertCard (memMask B)) ∧
    (∀ S ∈ l, P S = true → vertCard (memMask R) ≤ vertCard (memMask S)) := by induction l generalizing best with
  | nil =>
      simp only [findMinMaskAux] at hres
      refine ⟨hb R hres, fun B hB => ?_, (fun _ hm => nomatch hm)⟩
      rw [hB] at hres; injection hres with heq; subst heq; exact Nat.le_refl _
  | cons S rest ih =>
      unfold findMinMaskAux at hres; cases hPS : P S with
      | false =>
          rw [hPS] at hres; simp only [Bool.false_eq_true, ↓reduceIte] at hres
          obtain ⟨h1, h2, h3⟩ := ih best hb hres
          exact ⟨h1, h2, fun T hT hPT => by
            rcases List.mem_cons.mp hT with rfl | hTr; (rw [hPS] at hPT; cases hPT); exact h3 T hTr hPT⟩
      | true =>
          have hSb : ∀ B, some S = some B → P B = true := fun _ hB => by injection hB with h; subst h; exact hPS
          rw [hPS] at hres; simp only [↓reduceIte] at hres; cases best with
          | none =>
              obtain ⟨h1, h2, h3⟩ := ih (some S) hSb hres
              exact ⟨h1, (fun _ h => nomatch h), fun T hT hPT => by
                rcases List.mem_cons.mp hT with rfl | hTr; exact h2 T rfl; exact h3 T hTr hPT⟩
          | some B =>
              by_cases hlt : vertCard (memMask S) < vertCard (memMask B)
              · simp only [hlt, ↓reduceIte] at hres
                obtain ⟨h1, h2, h3⟩ := ih (some S) hSb hres
                refine ⟨h1, fun _ hB => by injection hB with heq; subst heq; have := h2 S rfl; omega,
                  fun T hT hPT => by rcases List.mem_cons.mp hT with rfl | hTr; exact h2 T rfl; exact h3 T hTr hPT⟩
              · simp only [hlt, ↓reduceIte] at hres
                obtain ⟨h1, h2, h3⟩ := ih (some B) hb hres
                exact ⟨h1, h2, fun T hT hPT => by
                  rcases List.mem_cons.mp hT with rfl | hTr; (have := h2 B rfl; omega); exact h3 T hTr hPT⟩

/-- Specification of `findMinMask`: `none` certifies no mask satisfies `P`. -/
theorem findMinMask_none {n : Nat} {P : Mask n → Bool} (h : findMinMask P = none) (S : Mask n) :
    P S = false := findMinMaskAux_none P (List.finRange (2 ^ n)) h S (List.mem_finRange S)

/-- Specification of `findMinMask`: `some R` certifies `P R = true` and minimum `vertCard`. -/
theorem findMinMask_some {n : Nat} {P : Mask n → Bool} {R : Mask n} (h : findMinMask P = some R) :
    P R = true ∧ ∀ S : Mask n, P S = true → vertCard (memMask R) ≤ vertCard (memMask S) := by
  obtain ⟨h1, _, h3⟩ := findMinMaskAux_some P (List.finRange (2 ^ n)) none R (fun _ h => nomatch h) h
  exact ⟨h1, fun S hPS => h3 S (List.mem_finRange S) hPS⟩

/-- Submodularity of cut indegree `cutIn`: `d_A^-(X U Y) + d_A^-(X cap Y) <= d_A^-(X) + d_A^-(Y)`. -/
theorem cutIn_submodular {n : Nat} (D : Digraph n) (A : Fin D.m → Bool) (X Y : Fin n → Bool) :
    cutIn D A (fun v => X v || Y v) + cutIn D A (fun v => X v && Y v) ≤ cutIn D A X + cutIn D A Y := by
  unfold cutIn; rw [← natListSum_add, ← natListSum_add]; refine natListSum_le fun a _ => ?_
  by_cases hA : A a = true <;> by_cases hXs : X (D.src a) = true <;>
    by_cases hXd : X (D.dst a) = true <;> by_cases hYs : Y (D.src a) = true <;>
    by_cases hYd : Y (D.dst a) = true <;> simp [hA, hXs, hXd, hYs, hYd]

/-- Demand-saturation test for one branching `b'` on vertex subset `X`: `X` is nonempty and
`b'(v) = b(v)` for every `v in X`. -/
def isDemandSat {n : Nat} (b b' : Fin n → Nat) (X : Fin n → Bool) : Bool :=
  (List.finRange n).any (fun v => X v) && (List.finRange n).all (fun v => !X v || (b' v == b v))

/-- Demand-saturation counter `g(X)` (Eq. `(29)`): number of indices `i : Fin k` whose demand
vector `bs i` saturates every vertex of nonempty subset `X`. -/
def satDemandCount {n k : Nat} (b : Fin n → Nat) (bs : Fin k → Fin n → Nat) (X : Fin n → Bool) : Nat :=
  natListSum (List.finRange k) (fun i => if isDemandSat b (bs i) X then 1 else 0)

/-- Characterization of `isDemandSat`: `true` iff `X` is nonempty and `b' v = b v` on all `v in X`. -/
theorem isDemandSat_iff {n : Nat} (b b' : Fin n → Nat) (X : Fin n → Bool) :
    isDemandSat b b' X = true ↔ (∃ v : Fin n, X v = true) ∧ (∀ v : Fin n, X v = true → b' v = b v) := by
  unfold isDemandSat; simp only [Bool.and_eq_true, List.any_eq_true, List.all_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq]
  exact ⟨fun ⟨⟨v, _, hv⟩, hall⟩ => ⟨⟨v, hv⟩, fun w hw => by
      rcases hall w (List.mem_finRange w) with hwf | heq; rw [hw] at hwf; cases hwf; exact heq⟩,
    fun ⟨⟨v, hv⟩, hall⟩ => ⟨⟨v, List.mem_finRange v, hv⟩, fun w _ => by
      cases hw : X w with | false => exact Or.inl rfl | true => exact Or.inr (hall w hw)⟩⟩

/-- Under `PosCap n b` and `b' <= b`, `isDemandSat b b' X = true` iff `b'(X) = b(X)` and `b(X) != 0`
(exact match to Eq. `(29)` of Kakimura-Kamiyama-Takazawa 2018). -/
theorem isDemandSat_iff_capSum {n : Nat} {b b' : Fin n → Nat} (hb : PosCap n b)
    (hle : ∀ v, b' v ≤ b v) (X : Fin n → Bool) :
    isDemandSat b b' X = true ↔ capSum b' X = capSum b X ∧ capSum b X ≠ 0 := by
  rw [isDemandSat_iff]; constructor
  · rintro ⟨⟨v, hv⟩, hall⟩; have hpos := capSum_pos_of_nonempty hb hv
    exact ⟨natListSum_congr fun w _ => by cases hw : X w with | false => simp | true => simp [hall w hw], by omega⟩
  · rintro ⟨heq, hne0⟩
    have hne : ∃ v : Fin n, X v = true := by
      by_cases h : ∀ v, X v = false
      · exfalso; apply hne0; exact natListSum_eq_zero_of_forall fun v _ => by simp [h v]
      · obtain ⟨v, hv⟩ := exists_of_not_forall_fin_local h
        cases hXv : X v with | true => exact ⟨v, hXv⟩ | false => exact False.elim (hv hXv)
    refine ⟨hne, fun v hv => ?_⟩; by_cases hbv : b' v = b v; exact hbv
    exfalso; have hlt : capSum b' X < capSum b X := natListSum_lt_of_le_of_lt (a := v)
      (fun w _ => by cases X w <;> simp [hle w]) (List.mem_finRange v) (by have := hle v; simp [hv]; omega)
    omega

private theorem isDemandSat_inter_union_step {n : Nat} (b b' : Fin n → Nat) {X Y : Fin n → Bool}
    (hinter : ∃ v : Fin n, X v = true ∧ Y v = true) :
    (if isDemandSat b b' X then 1 else 0) + (if isDemandSat b b' Y then 1 else 0) ≤
      (if isDemandSat b b' (fun v => X v || Y v) then 1 else 0) +
      (if isDemandSat b b' (fun v => X v && Y v) then 1 else 0) := by
  obtain ⟨v0, hv0X, hv0Y⟩ := hinter
  cases hX : isDemandSat b b' X with
  | false => cases hY : isDemandSat b b' Y with
    | false => simp
    | true =>
        have hY' := (isDemandSat_iff b b' Y).mp hY
        have hI : isDemandSat b b' (fun v => X v && Y v) = true := (isDemandSat_iff _ _ _).mpr
          ⟨⟨v0, by simp [hv0X, hv0Y]⟩, fun v hv => hY'.2 v ((Bool.and_eq_true _ _).mp hv).2⟩
        simp [hI]
  | true =>
      have hX' := (isDemandSat_iff b b' X).mp hX
      have hI : isDemandSat b b' (fun v => X v && Y v) = true := (isDemandSat_iff _ _ _).mpr
        ⟨⟨v0, by simp [hv0X, hv0Y]⟩, fun v hv => hX'.2 v ((Bool.and_eq_true _ _).mp hv).1⟩
      cases hY : isDemandSat b b' Y with
      | false => simp [hI]
      | true =>
          have hY' := (isDemandSat_iff b b' Y).mp hY
          have hU : isDemandSat b b' (fun v => X v || Y v) = true := (isDemandSat_iff _ _ _).mpr
            ⟨⟨v0, by simp [hv0X]⟩, fun v hv => by
              rcases (Bool.or_eq_true _ _).mp hv with h1 | h2; exact hX'.2 v h1; exact hY'.2 v h2⟩
          simp [hI, hU]

/-- **Repaired Lemma 9 (Intersecting Supermodularity of `g`):** Whenever `X cap Y != emptyset`,
`g(X) + g(Y) <= g(X U Y) + g(X cap Y)`. (Global supermodularity fails on disjoint `X, Y`.) -/
theorem lemma9_intersecting_supermodular {n k : Nat} (b : Fin n → Nat) (bs : Fin k → Fin n → Nat)
    {X Y : Fin n → Bool} (hinter : ∃ v : Fin n, X v = true ∧ Y v = true) :
    satDemandCount b bs X + satDemandCount b bs Y ≤
      satDemandCount b bs (fun v => X v || Y v) + satDemandCount b bs (fun v => X v && Y v) := by
  unfold satDemandCount; rw [← natListSum_add, ← natListSum_add]
  exact natListSum_le fun i _ => isDemandSat_inter_union_step b (bs i) hinter

/-- **Equality Characterization for Lemma 9:** When `X cap Y != emptyset` and equality holds in
`lemma9_intersecting_supermodular`, any index `i` unsatisfied on both `X` and `Y` remains
unsatisfied on `X cap Y`. -/
theorem lemma9_eq_char {n k : Nat} (b : Fin n → Nat) (bs : Fin k → Fin n → Nat)
    {X Y : Fin n → Bool} (hinter : ∃ v : Fin n, X v = true ∧ Y v = true)
    (heq : satDemandCount b bs X + satDemandCount b bs Y =
      satDemandCount b bs (fun v => X v || Y v) + satDemandCount b bs (fun v => X v && Y v))
    (i : Fin k) (hX : isDemandSat b (bs i) X = false) (hY : isDemandSat b (bs i) Y = false) :
    isDemandSat b (bs i) (fun v => X v && Y v) = false := by
  cases hI : isDemandSat b (bs i) (fun v => X v && Y v) with
  | false => rfl
  | true =>
      exfalso; unfold satDemandCount at heq; rw [← natListSum_add, ← natListSum_add] at heq
      have hlt : natListSum (List.finRange k) (fun j =>
            (if isDemandSat b (bs j) X then 1 else 0) + (if isDemandSat b (bs j) Y then 1 else 0)) <
          natListSum (List.finRange k) (fun j =>
            (if isDemandSat b (bs j) (fun v => X v || Y v) then 1 else 0) +
            (if isDemandSat b (bs j) (fun v => X v && Y v) then 1 else 0)) :=
        natListSum_lt_of_le_of_lt (a := i)
          (fun j _ => isDemandSat_inter_union_step b (bs j) hinter) (List.mem_finRange i)
          (by simp [hX, hY, hI])
      omega

/-! ## Section 2: Theorem 10 (Disjoint b-Branchings Packing) and Theorem 8 (Prescribed Indegree) -/

/-- Total prescribed demand across all `k` branchings and all `n` vertices. -/
def totalDemand {n k : Nat} (bs : Fin k → Fin n → Nat) : Nat :=
  natListSum (List.finRange k) (fun i => capSum (bs i) (fun _ => true))

private theorem thm10_necessity {n k : Nat} {D : Digraph n} {b : Fin n → Nat}
    {A : Fin D.m → Bool} {bs : Fin k → Fin n → Nat} {B : Fin k → Fin D.m → Bool}
    (hsub : ∀ i a, B i a = true → A a = true)
    (hdisj : ∀ i j a, i ≠ j → B i a = true → B j a = false)
    (hbb : ∀ i, IsBBranching D b (B i)) (hdeg : ∀ i v, dIn D (B i) v = bs i v) :
    (∀ i v, bs i v ≤ b v) ∧ (∀ v, natListSum (List.finRange k) (fun i => bs i v) ≤ dIn D A v) ∧
    (∀ X : Fin n → Bool, satDemandCount b bs X ≤ cutIn D A X) := by
  have hdisj_sum : ∀ (p : Fin D.m → Bool),
      natListSum (List.finRange k) (fun i => natListSum (List.finRange D.m) (fun a => if B i a && p a then 1 else 0)) ≤
      natListSum (List.finRange D.m) (fun a => if A a && p a then 1 else 0) := fun p => by
    rw [natListSum_swap]; apply natListSum_le; intro a _
    by_cases hex : ∃ i : Fin k, B i a = true
    · obtain ⟨i0, hi0⟩ := hex
      rw [natListSum_eq_single (List.nodup_finRange k) (List.mem_finRange i0)]
      · simp [hi0, hsub i0 a hi0]
      · intro j _ hne; simp [hdisj i0 j a (Ne.symm hne) hi0]
    · have hz : natListSum (List.finRange k) (fun i => if B i a && p a then 1 else 0) = 0 :=
        natListSum_eq_zero_of_forall fun i _ => by
          cases hBi : B i a with | false => simp | true => exact False.elim (hex ⟨i, hBi⟩)
      omega
  refine ⟨fun i v => by rw [← hdeg i v]; exact (hbb i).1 v, fun v => ?_, fun X => ?_⟩
  · have heq : natListSum (List.finRange k) (fun i => bs i v) =
        natListSum (List.finRange k) (fun i => dIn D (B i) v) := natListSum_congr fun i _ => (hdeg i v).symm
    rw [heq]; exact hdisj_sum (fun a => D.dst a == v)
  · have hcut_each : ∀ i : Fin k, (if isDemandSat b (bs i) X then 1 else 0) ≤ cutIn D (B i) X := fun i => by
      cases hsat : isDemandSat b (bs i) X with
      | false => simp
      | true =>
          obtain ⟨hne, hall⟩ := (isDemandSat_iff b (bs i) X).mp hsat
          have hid := cutIn_add_inducedCount D (B i) X; have hsp := (hbb i).2 X hne
          have hsum : natListSum (List.finRange n) (fun v => if X v then dIn D (B i) v else 0) = capSum b X :=
            natListSum_congr fun v _ => by cases hXv : X v with | false => simp | true => simp [hdeg i v, hall v hXv]
          simp only [↓reduceIte]; omega
    have hsum1 := natListSum_le (l := List.finRange k) fun i _ => hcut_each i
    have hsum2 : natListSum (List.finRange k) (fun i => cutIn D (B i) X) ≤ cutIn D A X := by
      have hL : natListSum (List.finRange k) (fun i => cutIn D (B i) X) = natListSum (List.finRange k) (fun i =>
          natListSum (List.finRange D.m) (fun a => if B i a && (!X (D.src a) && X (D.dst a)) then 1 else 0)) :=
        natListSum_congr fun i _ => natListSum_congr fun a _ => by
          cases B i a <;> cases X (D.src a) <;> cases X (D.dst a) <;> rfl
      have hR : cutIn D A X = natListSum (List.finRange D.m)
          (fun a => if A a && (!X (D.src a) && X (D.dst a)) then 1 else 0) :=
        natListSum_congr fun a _ => by cases A a <;> cases X (D.src a) <;> cases X (D.dst a) <;> rfl
      rw [hL, hR]; exact hdisj_sum (fun a => !X (D.src a) && X (D.dst a))
    exact Nat.le_trans hsum1 hsum2

private theorem thm10_claim1_clean {n k : Nat} {D : Digraph n} {b : Fin n → Nat} (hb : PosCap n b)
    {A : Fin D.m → Bool} {bs : Fin k → Fin n → Nat} (h27 : ∀ i v, bs i v ≤ b v)
    (h30 : ∀ v, natListSum (List.finRange k) (fun i => bs i v) ≤ dIn D A v)
    (h31 : ∀ X : Fin n → Bool, satDemandCount b bs X ≤ cutIn D A X) (i0 : Fin k) {W : Fin n → Bool}
    (h34 : ∃ v, W v = true ∧ bs i0 v < b v) (h35 : ∃ v, W v = true ∧ 1 ≤ bs i0 v)
    (h36 : cutIn D A W = satDemandCount b bs W) :
    ∃ a0 : Fin D.m, A a0 = true ∧ W (D.src a0) = true ∧ bs i0 (D.src a0) < b (D.src a0) ∧
      W (D.dst a0) = true ∧ 1 ≤ bs i0 (D.dst a0) := by
  by_cases hex : ∃ a0 : Fin D.m, A a0 = true ∧ W (D.src a0) = true ∧
      bs i0 (D.src a0) < b (D.src a0) ∧ W (D.dst a0) = true ∧ 1 ≤ bs i0 (D.dst a0)
  · exact hex
  · exfalso
    have hno : ∀ a : Fin D.m, A a = true → W (D.src a) = true → bs i0 (D.src a) < b (D.src a) →
        W (D.dst a) = true → 1 ≤ bs i0 (D.dst a) → False := fun a hA hs hlt hd hge => hex ⟨a, hA, hs, hlt, hd, hge⟩
    have hi0_notW : isDemandSat b (bs i0) W = false := by
      cases h : isDemandSat b (bs i0) W with | false => rfl | true =>
        obtain ⟨u, huW, _⟩ := h34; have := (isDemandSat_iff b (bs i0) W).mp h |>.2 u huW; omega
    let W2 : Fin n → Bool := fun v => W v && decide (bs i0 v = b v)
    by_cases hW2 : ∃ v : Fin n, W2 v = true
    · obtain ⟨v2, hv2⟩ := hW2
      have hcut_le : cutIn D A W2 ≤ cutIn D A W := natListSum_le fun a _ => by
        cases hAa : A a with | false => simp | true =>
          cases hd2 : W2 (D.dst a) with | false => simp | true =>
            have hd2' := (Bool.and_eq_true _ _).mp hd2
            have hd_eq : bs i0 (D.dst a) = b (D.dst a) := by simpa using hd2'.2
            have hd_pos : 1 ≤ bs i0 (D.dst a) := by have := hb (D.dst a); omega
            cases hs2 : W2 (D.src a) with | true => simp | false =>
              have hsW : W (D.src a) = false := by
                cases h1 : W (D.src a) with | false => rfl | true =>
                  have hne_s : bs i0 (D.src a) ≠ b (D.src a) := fun heq => by
                    have h : W2 (D.src a) = true := by simp [W2, h1, heq]
                    rw [hs2] at h; cases h
                  have := h27 i0 (D.src a); exact False.elim (hno a hAa h1 (by omega) hd2'.1 hd_pos)
              simp [hsW, hd2'.1]
      have hg_lt : satDemandCount b bs W < satDemandCount b bs W2 := natListSum_lt_of_le_of_lt (a := i0)
        (fun i _ => by
          cases hW : isDemandSat b (bs i) W with | false => simp | true =>
            have hW' := (isDemandSat_iff b (bs i) W).mp hW
            have h2 : isDemandSat b (bs i) W2 = true := (isDemandSat_iff _ _ _).mpr
              ⟨⟨v2, hv2⟩, fun w hw => hW'.2 w ((Bool.and_eq_true _ _).mp hw).1⟩
            simp [h2])
        (List.mem_finRange i0) (by
          have hi02 : isDemandSat b (bs i0) W2 = true := (isDemandSat_iff _ _ _).mpr
            ⟨⟨v2, hv2⟩, fun w hw => by simpa using ((Bool.and_eq_true _ _).mp hw).2⟩
          simp [hi0_notW, hi02])
      have := h31 W2; omega
    · obtain ⟨v1, hv1W, hv1pos⟩ := h35
      have hdin_le : dIn D A v1 ≤ cutIn D A W := natListSum_le fun a _ => by
        cases hAa : A a with | false => simp | true =>
          cases hdv : (D.dst a == v1) with | false => simp | true =>
            have hda : D.dst a = v1 := by simpa using hdv
            have hsW : W (D.src a) = false := by
              cases h1 : W (D.src a) with | false => rfl | true =>
                have hne_s : bs i0 (D.src a) ≠ b (D.src a) := fun heq => hW2 ⟨D.src a, by simp [W2, h1, heq]⟩
                have := h27 i0 (D.src a); exact False.elim (hno a hAa h1 (by omega) (hda ▸ hv1W) (hda ▸ hv1pos))
            simp [hsW, hda, hv1W]
      have hg_lt : satDemandCount b bs W < natListSum (List.finRange k) (fun i => bs i v1) :=
        natListSum_lt_of_le_of_lt (a := i0) (fun i _ => by
          cases hW : isDemandSat b (bs i) W with | false => simp | true =>
            have heq := (isDemandSat_iff b (bs i) W).mp hW |>.2 v1 hv1W; have := hb v1; simp; omega)
          (List.mem_finRange i0) (by simp [hi0_notW]; omega)
      have := h30 v1; omega

private theorem thm10_sufficiency {n k : Nat} (D : Digraph n) {b : Fin n → Nat} (hb : PosCap n b)
    (A : Fin D.m → Bool) (bs : Fin k → Fin n → Nat) (h27 : ∀ i v, bs i v ≤ b v)
    (h30 : ∀ v, natListSum (List.finRange k) (fun i => bs i v) ≤ dIn D A v)
    (h31 : ∀ X : Fin n → Bool, satDemandCount b bs X ≤ cutIn D A X) :
    ∃ B : Fin k → Fin D.m → Bool, (∀ i a, B i a = true → A a = true) ∧
      (∀ i j a, i ≠ j → B i a = true → B j a = false) ∧
      (∀ i, IsBBranching D b (B i)) ∧ (∀ i v, dIn D (B i) v = bs i v) := by
  suffices hmain : ∀ t (A : Fin D.m → Bool) (bs : Fin k → Fin n → Nat), totalDemand bs = t →
      (∀ i v, bs i v ≤ b v) → (∀ v, natListSum (List.finRange k) (fun i => bs i v) ≤ dIn D A v) →
      (∀ X : Fin n → Bool, satDemandCount b bs X ≤ cutIn D A X) →
      ∃ B : Fin k → Fin D.m → Bool, (∀ i a, B i a = true → A a = true) ∧
        (∀ i j a, i ≠ j → B i a = true → B j a = false) ∧
        (∀ i, IsBBranching D b (B i)) ∧ (∀ i v, dIn D (B i) v = bs i v) from
    hmain (totalDemand bs) A bs rfl h27 h30 h31
  intro t; induction t using Nat.strongRecOn with | ind t ih =>
  intro A bs ht h27 h30 h31
  by_cases ht0 : t = 0
  · refine ⟨fun _ _ => false, (fun _ _ h => by cases h), (fun _ _ _ _ h => by cases h),
      fun _ => empty_isBBranching D hb, fun i v => ?_⟩
    have : bs i v ≤ capSum (bs i) (fun _ => true) :=
      le_natListSum_of_mem (List.mem_finRange v) (fun w => if true then bs i w else 0)
    have : capSum (bs i) (fun _ => true) ≤ totalDemand bs :=
      le_natListSum_of_mem (List.mem_finRange i) (fun j => capSum (bs j) (fun _ => true))
    have : dIn D (fun _ => false) v = 0 := natListSum_eq_zero_of_forall fun _ _ => by simp
    dsimp only; omega
  · have htot_pos : 0 < totalDemand bs := by omega
    obtain ⟨i0, _, hi0_pos⟩ := exists_lt_of_natListSum_lt (f := fun _ => 0)
      (g := fun i => capSum (bs i) (fun _ => true)) (by rw [natListSum_zero]; exact htot_pos)
    obtain ⟨vpos, _, hvpos⟩ := exists_lt_of_natListSum_lt (f := fun _ => 0)
      (g := fun v => if true then bs i0 v else 0) (by rw [natListSum_zero]; exact hi0_pos)
    simp only [↓reduceIte] at hvpos
    have hlt_ex : ∃ u : Fin n, bs i0 u < b u := by
      by_cases hall : ∀ u : Fin n, bs i0 u = b u
      · exfalso
        have hsatV : isDemandSat b (bs i0) (fun _ => true) = true :=
          (isDemandSat_iff _ _ _).mpr ⟨⟨vpos, rfl⟩, fun u _ => hall u⟩
        have hge1 : 1 ≤ satDemandCount b bs (fun _ => true) := by
          unfold satDemandCount; simpa [hsatV] using le_natListSum_of_mem (List.mem_finRange i0)
            (fun i => if isDemandSat b (bs i) (fun _ => true) then 1 else 0)
        have hcutV : cutIn D A (fun _ => true) = 0 := natListSum_eq_zero_of_forall fun _ _ => by simp
        have := h31 (fun _ => true); omega
      · obtain ⟨u, hne⟩ := exists_of_not_forall_fin_local hall; have := h27 i0 u; exact ⟨u, by omega⟩
    obtain ⟨ult, hult⟩ := hlt_ex
    let candP : Mask n → Bool := fun S =>
      (List.finRange n).any (fun v => memMask S v && decide (bs i0 v < b v)) &&
      (List.finRange n).any (fun v => memMask S v && decide (1 ≤ bs i0 v)) &&
      (cutIn D A (memMask S) == satDemandCount b bs (memMask S))
    have hcand_iff : ∀ S : Mask n, candP S = true ↔ (∃ v, memMask S v = true ∧ bs i0 v < b v) ∧
        (∃ v, memMask S v = true ∧ 1 ≤ bs i0 v) ∧ cutIn D A (memMask S) = satDemandCount b bs (memMask S) := fun S => by
      simp only [candP, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq, beq_iff_eq]
      exact ⟨fun ⟨⟨⟨u, _, hu⟩, ⟨v, _, hv⟩⟩, heq⟩ => ⟨⟨u, hu⟩, ⟨v, hv⟩, heq⟩,
        fun ⟨⟨u, hu⟩, ⟨v, hv⟩, heq⟩ => ⟨⟨⟨u, List.mem_finRange u, hu⟩, ⟨v, List.mem_finRange v, hv⟩⟩, heq⟩⟩
    have hV_cand : candP (ofPred fun _ => true) = true := (hcand_iff _).mpr <| by
      have hmemV : memMask (ofPred (fun _ : Fin n => true)) = (fun _ => true) := funext fun v => memMask_ofPred _ v
      rw [hmemV]; have hcutV : cutIn D A (fun _ => true) = 0 := natListSum_eq_zero_of_forall fun _ _ => by simp
      have := h31 (fun _ => true); exact ⟨⟨ult, rfl, hult⟩, ⟨vpos, rfl, by omega⟩, by omega⟩
    cases hmin : findMinMask candP with
    | none =>
        exact False.elim (by have := findMinMask_none hmin (ofPred fun _ => true); rw [hV_cand] at this; cases this)
    | some W =>
        obtain ⟨hW_cand, hW_min⟩ := findMinMask_some hmin
        obtain ⟨hW34, hW35, hW36⟩ := (hcand_iff W).mp hW_cand
        obtain ⟨a0, ha0A, ha0_srcW, ha0_srcLt, ha0_dstW, ha0_dstPos⟩ :=
          thm10_claim1_clean hb h27 h30 h31 i0 hW34 hW35 hW36
        let A' : Fin D.m → Bool := fun a => if a = a0 then false else A a
        let bs' : Fin k → Fin n → Nat := fun i v => if i = i0 ∧ v = D.dst a0 then bs i v - 1 else bs i v
        have ht'_lt : totalDemand bs' < t := by
          rw [← ht]; apply natListSum_lt_of_le_of_lt (a := i0)
          · intro i _; apply natListSum_le; intro v _; by_cases hc : i = i0 ∧ v = D.dst a0 <;> simp [bs', hc]
          · exact List.mem_finRange i0
          · apply natListSum_lt_of_le_of_lt (a := D.dst a0)
            · intro v _; by_cases hv : v = D.dst a0 <;> simp [bs', hv]
            · exact List.mem_finRange (D.dst a0)
            · simp [bs']; omega
        have h27' : ∀ i v, bs' i v ≤ b v := fun i v => by
          by_cases hc : i = i0 ∧ v = D.dst a0
          · simp [bs', hc]; exact Nat.le_trans (h27 _ _) (Nat.le_succ _)
          · simp [bs', hc]; exact h27 i v
        have h30' : ∀ v, natListSum (List.finRange k) (fun i => bs' i v) ≤ dIn D A' v := fun v => by
          have hdin_split : dIn D A' v + (if D.dst a0 == v then 1 else 0) = dIn D A v := by
            simpa [dIn, A', ha0A] using natListSum_eq_of_one (List.nodup_finRange D.m)
              (f := fun a => if A' a && (D.dst a == v) then 1 else 0)
              (g := fun a => if A a && (D.dst a == v) then 1 else 0)
              (List.mem_finRange a0) (fun a ha => by simp [A', ha])
          have hbs_split : natListSum (List.finRange k) (fun i => bs' i v) + (if D.dst a0 == v then 1 else 0) =
              natListSum (List.finRange k) (fun i => bs i v) := by
            have h := natListSum_eq_of_one (List.nodup_finRange k) (f := fun i => bs' i v) (g := fun i => bs i v)
              (List.mem_finRange i0) (fun i hi => by simp [bs', hi])
            by_cases hv : v = D.dst a0
            · subst hv; have := ha0_dstPos; have hs : bs' i0 (D.dst a0) = bs i0 (D.dst a0) - 1 := by simp [bs']
              rw [hs] at h; simp; omega
            · have hs : bs' i0 v = bs i0 v := by simp [bs', hv]
              rw [hs] at h; simp [beq_false_of_ne (Ne.symm hv)]; omega
          have := h30 v; omega
        have h31' : ∀ X : Fin n → Bool, satDemandCount b bs' X ≤ cutIn D A' X := fun X => by
          have hcut_split : cutIn D A' X + (if !X (D.src a0) && X (D.dst a0) then 1 else 0) = cutIn D A X := by
            simpa [cutIn, A', ha0A] using natListSum_eq_of_one (List.nodup_finRange D.m)
              (f := fun a => if A' a && !X (D.src a) && X (D.dst a) then 1 else 0)
              (g := fun a => if A a && !X (D.src a) && X (D.dst a) then 1 else 0)
              (List.mem_finRange a0) (fun a ha => by simp [A', ha])
          have hsat_le_each : ∀ i : Fin k, isDemandSat b (bs' i) X = true → isDemandSat b (bs i) X = true :=
            fun i h => by
              obtain ⟨hne, hall⟩ := (isDemandSat_iff b (bs' i) X).mp h
              exact (isDemandSat_iff b (bs i) X).mpr ⟨hne, fun v hv => by
                have h1 := hall v hv; have h2 := h27 i v
                by_cases hc : i = i0 ∧ v = D.dst a0
                · rcases hc with ⟨rfl, rfl⟩; have := ha0_dstPos; simp [bs'] at h1; omega
                · simp [bs', hc] at h1; exact h1⟩
          have hg'_le : satDemandCount b bs' X ≤ satDemandCount b bs X := natListSum_le fun i _ => by
            cases h : isDemandSat b (bs' i) X with | false => simp | true => simp [hsat_le_each i h]
          have h31X := h31 X
          by_cases hcross : (!X (D.src a0) && X (D.dst a0)) = true
          · have hsrcX : X (D.src a0) = false := by simpa using ((Bool.and_eq_true _ _).mp hcross).1
            have hdstX : X (D.dst a0) = true := ((Bool.and_eq_true _ _).mp hcross).2
            by_cases hgt : satDemandCount b bs' X < satDemandCount b bs X
            · simp only [hcross, ↓reduceIte] at hcut_split; omega
            · by_cases htightX : cutIn D A X = satDemandCount b bs X
              · exfalso
                have hi0_notX : isDemandSat b (bs i0) X = false := by
                  cases h1 : isDemandSat b (bs i0) X with | false => rfl | true =>
                    have hi0_not' : isDemandSat b (bs' i0) X = false := by
                      cases h2 : isDemandSat b (bs' i0) X with | false => rfl | true =>
                        have heq := (isDemandSat_iff b (bs' i0) X).mp h2 |>.2 (D.dst a0) hdstX
                        have := h27 i0 (D.dst a0); simp [bs'] at heq; omega
                    have hlt_g : satDemandCount b bs' X < satDemandCount b bs X := natListSum_lt_of_le_of_lt
                      (a := i0) (fun i _ => by cases h : isDemandSat b (bs' i) X <;> simp [hsat_le_each i, h])
                      (List.mem_finRange i0) (by simp [h1, hi0_not'])
                    omega
                have hi0_notW : isDemandSat b (bs i0) (memMask W) = false := by
                  cases h1 : isDemandSat b (bs i0) (memMask W) with | false => rfl | true =>
                    obtain ⟨u, huW, _⟩ := hW34; have := (isDemandSat_iff _ _ _).mp h1 |>.2 u huW; omega
                have hinter : ∃ v : Fin n, X v = true ∧ memMask W v = true := ⟨D.dst a0, hdstX, ha0_dstW⟩
                have hsub := cutIn_submodular D A X (memMask W)
                have hsup := lemma9_intersecting_supermodular b bs hinter
                have h31U := h31 (fun v => X v || memMask W v); have h31I := h31 (fun v => X v && memMask W v)
                have htightI : cutIn D A (fun v => X v && memMask W v) =
                    satDemandCount b bs (fun v => X v && memMask W v) := by omega
                have hg_eq : satDemandCount b bs X + satDemandCount b bs (memMask W) =
                    satDemandCount b bs (fun v => X v || memMask W v) +
                    satDemandCount b bs (fun v => X v && memMask W v) := by omega
                have hi0_notI := lemma9_eq_char b bs hinter hg_eq i0 hi0_notX hi0_notW
                have hI34 : ∃ v : Fin n, (X v && memMask W v) = true ∧ bs i0 v < b v := by
                  by_cases hall : ∀ v : Fin n, (X v && memMask W v) = true → bs i0 v = b v
                  · exfalso; have hsatI : isDemandSat b (bs i0) (fun v => X v && memMask W v) = true :=
                      (isDemandSat_iff _ _ _).mpr ⟨⟨D.dst a0, by simp [hdstX, ha0_dstW]⟩, hall⟩
                    rw [hi0_notI] at hsatI; cases hsatI
                  · obtain ⟨v, hv⟩ := exists_of_not_forall_fin_local
                      (P := fun v => (X v && memMask W v) = true → bs i0 v = b v) hall
                    have hvI : (X v && memMask W v) = true := by cases h : (X v && memMask W v) with
                      | true => rfl | false => exact False.elim (hv fun h' => by cases (h ▸ h'))
                    have := h27 i0 v; exact ⟨v, hvI, by have : bs i0 v ≠ b v := fun heq => hv fun _ => heq; omega⟩
                let WI := ofPred (fun v => X v && memMask W v)
                have hWI_mem : memMask WI = (fun v => X v && memMask W v) := funext fun v => memMask_ofPred _ v
                have hWI_cand := (hcand_iff WI).mpr (by
                  rw [hWI_mem]; exact ⟨hI34, ⟨D.dst a0, by simp [hdstX, ha0_dstW], ha0_dstPos⟩, htightI⟩)
                have hcard_le := hW_min WI hWI_cand
                have hcard_lt := hWI_mem ▸ vertCard_lt_of_ssubset (w := D.src a0)
                  (fun v hv => ((Bool.and_eq_true _ _).mp hv).2) (by simp [hsrcX]) ha0_srcW
                omega
              · simp only [hcross, ↓reduceIte] at hcut_split; omega
          · have hcf : (!X (D.src a0) && X (D.dst a0)) = false := by cases h : (!X (D.src a0) && X (D.dst a0)) with
              | false => rfl | true => exact False.elim (hcross h)
            simp only [hcf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hcut_split; omega
        obtain ⟨B', hB'sub, hB'disj, hB'bb, hB'deg⟩ := ih (totalDemand bs') ht'_lt A' bs' rfl h27' h30' h31'
        let B : Fin k → Fin D.m → Bool := fun i a => if i = i0 ∧ a = a0 then true else B' i a
        have hB'_not_a0 : ∀ i, B' i a0 = false := fun i => by
          cases h : B' i a0 with | false => rfl | true => have := hB'sub i a0 h; simp [A'] at this
        have hB_deg : ∀ i v, dIn D (B i) v = bs i v := fun i v => by
          by_cases hi : i = i0
          · subst hi
            have hsplit : dIn D (B i) v = (if D.dst a0 == v then 1 else 0) + dIn D (B' i) v := by
              have h := natListSum_eq_of_one (List.nodup_finRange D.m)
                (f := fun a => if B i a && (D.dst a == v) then 1 else 0)
                (g := fun a => if B' i a && (D.dst a == v) then 1 else 0)
                (List.mem_finRange a0) (fun a ha => by simp [B, ha])
              simpa [dIn, B, hB'_not_a0 i, Nat.add_comm] using h
            rw [hsplit, hB'deg i v]; by_cases hv : v = D.dst a0
            · subst hv; have := ha0_dstPos; simp [bs']; omega
            · simp [bs', hv, beq_false_of_ne (Ne.symm hv)]
          · rw [show dIn D (B i) v = dIn D (B' i) v from natListSum_congr fun a _ => by simp [B, hi], hB'deg i v]
            simp [bs', hi]
        refine ⟨B, fun i a hBi => ?_, fun i j a hne hBi => ?_,
          fun i => ⟨fun v => by rw [hB_deg i v]; exact h27 i v, fun X hneX => ?_⟩, hB_deg⟩
        · by_cases hc : i = i0 ∧ a = a0
          · rw [hc.2]; exact ha0A
          · simp [B, hc] at hBi; have := hB'sub i a hBi
            by_cases ha : a = a0; (simp [A', ha] at this); simpa [A', ha] using this
        · by_cases hi : i = i0 ∧ a = a0
          · have hj : j ≠ i0 := fun h => hne (hi.1.trans h.symm); simp [B, hj, hi.2, hB'_not_a0 j]
          · simp [B, hi] at hBi; by_cases ha : a = a0
            · subst ha; simp [hB'_not_a0 i] at hBi
            · simp [B, ha, hB'disj i j a hne hBi]
        · by_cases hi : i = i0
          · subst hi; by_cases ha0X : X (D.src a0) = true ∧ X (D.dst a0) = true
            · have hid := cutIn_add_inducedCount D (B i) X
              have hsum : natListSum (List.finRange n) (fun v => if X v then dIn D (B i) v else 0) = capSum (bs i) X :=
                natListSum_congr fun v _ => by cases X v <;> simp [hB_deg i v]
              have hlt_cap : capSum (bs i) X < capSum b X := natListSum_lt_of_le_of_lt (a := D.src a0)
                (fun v _ => by cases X v <;> simp [h27 i v]) (List.mem_finRange (D.src a0))
                (by simp [ha0X.1, ha0_srcLt])
              omega
            · have hind_eq : inducedCount D (B i) X = inducedCount D (B' i) X := natListSum_congr fun a _ => by
                by_cases ha : a = a0
                · subst ha; cases hs : X (D.src a) <;> cases hd : X (D.dst a) <;>
                    try simp; try exact False.elim (ha0X ⟨hs, hd⟩)
                · simp [B, ha]
              rw [hind_eq]; exact (hB'bb i).2 X hneX
          · have hind_eq : inducedCount D (B i) X = inducedCount D (B' i) X :=
              natListSum_congr fun a _ => by simp [B, hi]
            rw [hind_eq]; exact (hB'bb i).2 X hneX

/-- **Theorem 10 (Packing `k` Disjoint `b`-Branchings with Prescribed Indegrees):** Under `PosCap n b`,
arc subset `A` contains `k` pairwise arc-disjoint `b`-branchings with prescribed vertex indegrees
`bs 0, ..., bs (k-1)` iff `(27) bs i v <= b v`, `(30) sum_i bs i v <= d_A^-(v)`, and
`(31) g(X) <= d_A^-(X)` for every `X <= V`. -/
theorem theorem10_disjoint_bBranchings {n k : Nat} (D : Digraph n) {b : Fin n → Nat} (hb : PosCap n b)
    (A : Fin D.m → Bool) (bs : Fin k → Fin n → Nat) :
    (∃ B : Fin k → Fin D.m → Bool, (∀ i a, B i a = true → A a = true) ∧
      (∀ i j a, i ≠ j → B i a = true → B j a = false) ∧
      (∀ i, IsBBranching D b (B i)) ∧ (∀ i v, dIn D (B i) v = bs i v)) ↔
    ((∀ i v, bs i v ≤ b v) ∧ (∀ v, natListSum (List.finRange k) (fun i => bs i v) ≤ dIn D A v) ∧
      (∀ X : Fin n → Bool, satDemandCount b bs X ≤ cutIn D A X)) :=
  ⟨fun ⟨_, hs, hd, hbb, hdeg⟩ => thm10_necessity hs hd hbb hdeg,
   fun ⟨h27, h30, h31⟩ => thm10_sufficiency D hb A bs h27 h30 h31⟩

/-- **Theorem 8 (Existence of a `b`-Branching with Prescribed Indegree `b'`):** Derived directly
as the `k = 1` specialization of Theorem 10: `A` contains a `b`-branching `B` with `d_B^- = b'`
iff `b' <= b`, `b' <= d_A^-`, and every nonempty `X` with `b'(v) = b(v)` on `X` has `1 <= d_A^-(X)`. -/
theorem theorem8_prescribed_indegree {n : Nat} (D : Digraph n) {b : Fin n → Nat} (hb : PosCap n b)
    (A : Fin D.m → Bool) (b' : Fin n → Nat) :
    (∃ B : Fin D.m → Bool, (∀ a, B a = true → A a = true) ∧ IsBBranching D b B ∧ ∀ v, dIn D B v = b' v) ↔
    ((∀ v, b' v ≤ b v) ∧ (∀ v, b' v ≤ dIn D A v) ∧
      (∀ X : Fin n → Bool, (∃ v, X v = true) → (∀ v, X v = true → b' v = b v) → 1 ≤ cutIn D A X)) := by
  have h10 := theorem10_disjoint_bBranchings D hb A (k := 1) (fun _ => b')
  have hsum1 : ∀ f : Fin 1 → Nat, natListSum (List.finRange 1) f = f ⟨0, by omega⟩ := fun f => by
    simp [List.finRange_succ]
  constructor
  · rintro ⟨B, hsub, hbb, hdeg⟩
    obtain ⟨h27, h30, h31⟩ := h10.mp ⟨fun _ => B, fun _ => hsub,
      fun i j _ hne => False.elim (hne (Fin.ext (by omega))), fun _ => hbb, fun _ => hdeg⟩
    refine ⟨fun v => h27 ⟨0, by omega⟩ v, fun v => by simpa [hsum1] using h30 v, fun X hne hall => ?_⟩
    have h := h31 X; unfold satDemandCount at h; rw [hsum1] at h
    simpa [(isDemandSat_iff b b' X).mpr ⟨hne, hall⟩] using h
  · rintro ⟨hle, hdin, hcut⟩
    obtain ⟨B, hsub, _, hbb, hdeg⟩ := h10.mpr ⟨fun _ => hle, fun v => by simpa [hsum1] using hdin v, fun X => by
      unfold satDemandCount; rw [hsum1]; cases hsat : isDemandSat b b' X with
      | false => simp
      | true => obtain ⟨hne, hall⟩ := (isDemandSat_iff b b' X).mp hsat; simpa using hcut X hne hall⟩
    exact ⟨B ⟨0, by omega⟩, hsub ⟨0, by omega⟩, hbb ⟨0, by omega⟩, hdeg ⟨0, by omega⟩⟩

/-! ## Section 3: Corollary 14 (Partitioning and Covering by `k` `b`-Branchings) -/

/-- Auxiliary root-augmented digraph on `Fin (n + 1)` adding `k * b v - d_A^-(v)` parallel arcs
from root `Fin.last n` to each `v.castSucc`. -/
def augRootDigraph {n : Nat} (D : Digraph n) (b : Fin n → Nat) (A : Fin D.m → Bool) (k : Nat) :
    Digraph (n + 1) :=
  let extra : List (Fin n) := (List.finRange n).flatMap fun v => List.replicate (k * b v - dIn D A v) v
  { m := D.m + extra.length
    src := fun a => if h : a.val < D.m then (D.src ⟨a.val, h⟩).castSucc else Fin.last n
    dst := fun a => if h : a.val < D.m then (D.dst ⟨a.val, h⟩).castSucc
      else (extra[a.val - D.m]'(by omega)).castSucc }

private theorem augRoot_src_lt {n : Nat} {D : Digraph n} {b : Fin n → Nat} {A : Fin D.m → Bool} {k : Nat}
    (i : Fin D.m) : (augRootDigraph D b A k).src ⟨i.val, Nat.lt_add_right _ i.isLt⟩ = (D.src i).castSucc := by
  simp [augRootDigraph, i.isLt]

private theorem augRoot_dst_lt {n : Nat} {D : Digraph n} {b : Fin n → Nat} {A : Fin D.m → Bool} {k : Nat}
    (i : Fin D.m) : (augRootDigraph D b A k).dst ⟨i.val, Nat.lt_add_right _ i.isLt⟩ = (D.dst i).castSucc := by
  simp [augRootDigraph, i.isLt]

private theorem beq_castSucc_eq {n : Nat} (x y : Fin n) : (x.castSucc == y.castSucc) = (x == y) := by
  by_cases h : x = y
  · simp [h]
  · simp [beq_false_of_ne h]
    intro hc; apply h; exact Fin.ext (by simpa [Fin.castSucc] using congrArg Fin.val hc)

/-- **Corollary 14 (Partitioning and Covering `A` by `k` `b`-Branchings):** For `k >= 1` and
`PosCap n b`, the following are equivalent:
(1) `A` can be partitioned into `k` `b`-branchings,
(2) `A` can be covered by `k` `b`-branchings,
(3) `(45) d_A^-(v) <= k * b(v)` and `(46) |A[X]| + k <= k * b(X)` for all nonempty `X <= V`. -/
theorem corollary14_partition_and_covering {n : Nat} (D : Digraph n) {b : Fin n → Nat}
    (hb : PosCap n b) (A : Fin D.m → Bool) {k : Nat} (hk : 1 ≤ k) :
    ((∃ B : Fin k → Fin D.m → Bool, (∀ i, IsBBranching D b (B i)) ∧
        (∀ i j a, i ≠ j → B i a = true → B j a = false) ∧ (∀ a, A a = true ↔ ∃ i, B i a = true)) ↔
      ((∀ v, dIn D A v ≤ k * b v) ∧
        (∀ X : Fin n → Bool, (∃ v, X v = true) → inducedCount D A X + k ≤ k * capSum b X))) ∧
    ((∃ B : Fin k → Fin D.m → Bool, (∀ i, IsBBranching D b (B i)) ∧
        (∀ a, A a = true → ∃ i, B i a = true)) ↔
      ((∀ v, dIn D A v ≤ k * b v) ∧
        (∀ X : Fin n → Bool, (∃ v, X v = true) → inducedCount D A X + k ≤ k * capSum b X))) := by
  let _ := hk
  have hcov_to_cond : (∃ B : Fin k → Fin D.m → Bool, (∀ i, IsBBranching D b (B i)) ∧
      (∀ a, A a = true → ∃ i, B i a = true)) →
      (∀ v, dIn D A v ≤ k * b v) ∧
      (∀ X : Fin n → Bool, (∃ v, X v = true) → inducedCount D A X + k ≤ k * capSum b X) := by
    rintro ⟨B, hbb, hcov⟩
    have hpt : ∀ (p : Fin D.m → Bool),
        natListSum (List.finRange D.m) (fun a => if A a && p a then 1 else 0) ≤
        natListSum (List.finRange k) (fun i =>
          natListSum (List.finRange D.m) (fun a => if B i a && p a then 1 else 0)) := fun p => by
      rw [natListSum_swap]; apply natListSum_le; intro a _
      cases hAa : A a with | false => simp | true =>
        obtain ⟨i0, hi0⟩ := hcov a hAa
        exact Nat.le_trans (by simp [hi0])
          (le_natListSum_of_mem (List.mem_finRange i0) (fun i => if B i a && p a then 1 else 0))
    refine ⟨fun v => ?_, fun X hneX => ?_⟩
    · have h2 : natListSum (List.finRange k) (fun i => dIn D (B i) v) ≤ k * b v := by
        rw [← natListSum_const_finRange k (b v)]; exact natListSum_le fun i _ => (hbb i).1 v
      exact Nat.le_trans (hpt (fun a => D.dst a == v)) h2
    · have h1 : inducedCount D A X ≤ natListSum (List.finRange k) (fun i => inducedCount D (B i) X) := by
        simpa [inducedCount, Bool.and_assoc] using hpt (fun a => X (D.src a) && X (D.dst a))
      have h2 : natListSum (List.finRange k) (fun i => inducedCount D (B i) X + 1) ≤ k * capSum b X := by
        rw [← natListSum_const_finRange k (capSum b X)]; exact natListSum_le fun i _ => (hbb i).2 X hneX
      rw [natListSum_add, natListSum_const_finRange k 1] at h2; omega
  have hcond_to_part : ((∀ v, dIn D A v ≤ k * b v) ∧
      (∀ X : Fin n → Bool, (∃ v, X v = true) → inducedCount D A X + k ≤ k * capSum b X)) →
      ∃ B : Fin k → Fin D.m → Bool, (∀ i, IsBBranching D b (B i)) ∧
        (∀ i j a, i ≠ j → B i a = true → B j a = false) ∧ (∀ a, A a = true ↔ ∃ i, B i a = true) := by
    rintro ⟨h45, h46⟩
    let extra : List (Fin n) := (List.finRange n).flatMap fun v => List.replicate (k * b v - dIn D A v) v
    let D' := augRootDigraph D b A k
    let A' : Fin D'.m → Bool := fun a => if h : a.val < D.m then A ⟨a.val, h⟩ else true
    let b' : Fin (n + 1) → Nat := fun u => if h : u.val < n then b ⟨u.val, h⟩ else 1
    let bs' : Fin k → Fin (n + 1) → Nat := fun _ u => if h : u.val < n then b ⟨u.val, h⟩ else 0
    have hb' : PosCap (n + 1) b' := fun u => by by_cases h : u.val < n <;> simp [b', h]; exact hb ⟨u.val, h⟩
    have hD'_m : D'.m = D.m + extra.length := rfl
    have hdin_v : ∀ v : Fin n, dIn D' A' v.castSucc = k * b v := fun v => by
      unfold dIn; rw [natListSum_finRange_add_eq hD'_m]
      have h1 : natListSum (List.finRange D.m)
            (fun i => if A' ⟨i.val, by omega⟩ && (D'.dst ⟨i.val, by omega⟩ == v.castSucc) then 1 else 0) = dIn D A v :=
        natListSum_congr fun i _ => by
          simp [D', augRoot_dst_lt i, show A' ⟨i.val, by omega⟩ = A i by simp [A', i.isLt], beq_castSucc_eq]
      have h2 : natListSum (List.finRange extra.length) (fun j =>
            if A' ⟨D.m + j.val, by omega⟩ && (D'.dst ⟨D.m + j.val, by omega⟩ == v.castSucc) then 1 else 0) =
          k * b v - dIn D A v := by
        rw [natListSum_congr (g := fun j => if extra[j.val]'j.isLt == v then 1 else 0) fun j _ => by
              have hlt : ¬ (D.m + j.val < D.m) := by omega
              have hd : D'.dst ⟨D.m + j.val, by omega⟩ = (extra[j.val]'j.isLt).castSucc := by
                change (if h : D.m + j.val < D.m then _ else (extra[D.m + j.val - D.m]'(by omega)).castSucc) = _
                simp [hlt, show D.m + j.val - D.m = j.val by omega]
              simp [A', hlt, hd, beq_castSucc_eq],
            natListSum_finRange_getElem extra (fun x => if x == v then 1 else 0)]
        simp only [extra, natListSum_flatMap, natListSum_replicate]
        rw [natListSum_eq_single (List.nodup_finRange n) (List.mem_finRange v)]
        · simp
        · intro u _ hne; simp [beq_false_of_ne hne]
      rw [h1, h2]; have := h45 v; omega
    have hdin_r : dIn D' A' (Fin.last n) = 0 := natListSum_eq_zero_of_forall fun a _ => by
      have hne : D'.dst a ≠ Fin.last n := by
        simp only [D', augRootDigraph]; split <;> intro hc <;>
          (have hv := congrArg Fin.val hc; simp [Fin.castSucc, Fin.last] at hv; omega)
      simp [beq_false_of_ne hne]
    have h27 : ∀ i u, bs' i u ≤ b' u := fun _ u => by by_cases h : u.val < n <;> simp [bs', b', h]
    have h30 : ∀ u, natListSum (List.finRange k) (fun i => bs' i u) ≤ dIn D' A' u := fun u => by
      by_cases h : u.val < n
      · rw [show u = (⟨u.val, h⟩ : Fin n).castSucc from Fin.ext rfl, hdin_v ⟨u.val, h⟩,
          ← natListSum_const_finRange k (b ⟨u.val, h⟩)]
        exact Nat.le_of_eq (natListSum_congr fun _ _ => by simp [bs', h])
      · have := natListSum_eq_zero_of_forall (l := List.finRange k)
          (f := fun i => bs' i u) fun _ _ => by simp [bs', h]
        omega
    have h31 : ∀ Y : Fin (n + 1) → Bool, satDemandCount b' bs' Y ≤ cutIn D' A' Y := fun Y => by
      cases hYr : Y (Fin.last n) with
      | true =>
          have := natListSum_eq_zero_of_forall (l := List.finRange k)
            (f := fun i => if isDemandSat b' (bs' i) Y then 1 else 0) fun i _ => by
            cases hs : isDemandSat b' (bs' i) Y with | false => rfl | true =>
              have := (isDemandSat_iff b' (bs' i) Y).mp hs |>.2 (Fin.last n) hYr; simp [b', bs', Fin.last] at this
          unfold satDemandCount; omega
      | false =>
          let X : Fin n → Bool := fun v => Y v.castSucc
          by_cases hneX : ∃ v : Fin n, X v = true
          · have hsat_le : satDemandCount b' bs' Y ≤ k := by
              have h1 := natListSum_le (l := List.finRange k)
                (f := fun i => if isDemandSat b' (bs' i) Y then 1 else 0) (g := fun _ => 1)
                fun i _ => by cases isDemandSat b' (bs' i) Y <;> decide
              have h2 := natListSum_const_finRange k 1; unfold satDemandCount; omega
            have hid := cutIn_add_inducedCount D' A' Y
            have hsum_deg : natListSum (List.finRange (n + 1)) (fun u => if Y u then dIn D' A' u else 0) =
                k * capSum b X := by
              rw [natListSum_finRange_succ_last, hYr]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
              rw [capSum, natListSum_mul_left]; exact natListSum_congr fun v _ => by
                cases hXv : X v with
                | false => simp [X] at hXv; simp [Fin.castSucc] at *; simp [hXv]
                | true => simp [X] at hXv; simp [Fin.castSucc] at *; simp [hXv, hdin_v v]
            have hind_eq : inducedCount D' A' Y = inducedCount D A X := by
              unfold inducedCount; rw [natListSum_finRange_add_eq hD'_m]
              have h1 : natListSum (List.finRange D.m) (fun i => if A' ⟨i.val, by omega⟩ &&
                    Y (D'.src ⟨i.val, by omega⟩) && Y (D'.dst ⟨i.val, by omega⟩) then 1 else 0) = inducedCount D A X :=
                natListSum_congr fun i _ => by
                  simp [D', augRoot_src_lt i, augRoot_dst_lt i, show A' ⟨i.val, by omega⟩ = A i by simp [A', i.isLt], X]
              have h2 : natListSum (List.finRange extra.length) (fun j => if A' ⟨D.m + j.val, by omega⟩ &&
                    Y (D'.src ⟨D.m + j.val, by omega⟩) && Y (D'.dst ⟨D.m + j.val, by omega⟩) then 1 else 0) = 0 :=
                natListSum_eq_zero_of_forall fun j _ => by
                  have hlt : ¬ (D.m + j.val < D.m) := by omega
                  simp [show D'.src ⟨D.m + j.val, by omega⟩ = Fin.last n by simp [D', augRootDigraph, hlt], hYr]
              rw [h1, h2]; exact Nat.add_zero _
            have := h46 X hneX; omega
          · have hz : satDemandCount b' bs' Y = 0 := natListSum_eq_zero_of_forall fun i _ => by
              cases hs : isDemandSat b' (bs' i) Y with | false => rfl | true =>
                obtain ⟨⟨u, huY⟩, _⟩ := (isDemandSat_iff b' (bs' i) Y).mp hs
                by_cases hu : u.val < n
                · exact False.elim (hneX ⟨⟨u.val, hu⟩, by simpa [X, Fin.castSucc] using huY⟩)
                · rw [show u = Fin.last n from Fin.ext (by simp [Fin.last]; omega), hYr] at huY; cases huY
            omega
    obtain ⟨B', hB'sub, hB'disj, hB'bb, hB'deg⟩ := (theorem10_disjoint_bBranchings D' hb' A' bs').mpr ⟨h27, h30, h31⟩
    let B : Fin k → Fin D.m → Bool := fun i a => B' i ⟨a.val, by omega⟩
    have hB_in : ∀ i, IsInIndep D b (B i) := fun i v => by
      have hle : dIn D (B i) v ≤ dIn D' (B' i) v.castSucc := by
        unfold dIn; rw [natListSum_finRange_add_eq hD'_m]
        have h1 : natListSum (List.finRange D.m) (fun a => if B i a && (D.dst a == v) then 1 else 0) =
            natListSum (List.finRange D.m) (fun a =>
              if B' i ⟨a.val, by omega⟩ && (D'.dst ⟨a.val, by omega⟩ == v.castSucc) then 1 else 0) :=
          natListSum_congr fun a _ => by simp [B, D', augRoot_dst_lt a, beq_castSucc_eq]
        omega
      have hdeg := hB'deg i v.castSucc; simp [bs', v.isLt] at hdeg; omega
    have hB_sp : ∀ i, IsSparsityIndep D b (B i) := fun i X ⟨v0, hv0⟩ => by
      let Y : Fin (n + 1) → Bool := fun u => if h : u.val < n then X ⟨u.val, h⟩ else false
      have hsp' := (hB'bb i).2 Y ⟨v0.castSucc, by simp [Y, Fin.castSucc, v0.isLt, hv0]⟩
      have hcap : capSum b' Y = capSum b X := by
        unfold capSum; rw [natListSum_finRange_succ_last]
        simp only [Y, Fin.last, Nat.lt_irrefl, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact natListSum_congr fun v _ => by simp [b', Fin.castSucc, v.isLt]
      have hind : inducedCount D (B i) X ≤ inducedCount D' (B' i) Y := by
        unfold inducedCount; rw [natListSum_finRange_add_eq hD'_m]
        have h1 : natListSum (List.finRange D.m) (fun a => if B i a && X (D.src a) && X (D.dst a) then 1 else 0) =
            natListSum (List.finRange D.m) (fun a => if B' i ⟨a.val, by omega⟩ &&
              Y (D'.src ⟨a.val, by omega⟩) && Y (D'.dst ⟨a.val, by omega⟩) then 1 else 0) :=
          natListSum_congr fun a _ => by simp [B, D', augRoot_src_lt a, augRoot_dst_lt a, Y, Fin.castSucc]
        omega
      omega
    refine ⟨B, fun i => ⟨hB_in i, hB_sp i⟩, fun i j a hne hBi => hB'disj i j ⟨a.val, by omega⟩ hne hBi,
      fun a => ⟨?_, ?_⟩⟩
    · intro hAa; by_cases hex : ∃ i : Fin k, B i a = true; exact hex
      exfalso
      have ha' : A' ⟨a.val, by omega⟩ = true := by simp [A', a.isLt, hAa]
      have hdst' : D'.dst ⟨a.val, by omega⟩ = (D.dst a).castSucc := by simp [D', augRootDigraph, a.isLt]
      have hsum_B : natListSum (List.finRange k) (fun i => dIn D' (B' i) (D.dst a).castSucc) = k * b (D.dst a) :=
        (natListSum_congr fun i _ => by rw [hB'deg i (D.dst a).castSucc]; simp [bs', (D.dst a).isLt]).trans
          (natListSum_const_finRange k (b (D.dst a)))
      have hlt : natListSum (List.finRange k) (fun i => dIn D' (B' i) (D.dst a).castSucc) <
          dIn D' A' (D.dst a).castSucc := by
        unfold dIn; rw [natListSum_swap]
        refine natListSum_lt_of_le_of_lt (a := (⟨a.val, by omega⟩ : Fin D'.m)) (fun e _ => ?_)
          (List.mem_finRange _) ?_
        · by_cases hexE : ∃ i : Fin k, B' i e = true
          · obtain ⟨i0, hi0⟩ := hexE; rw [natListSum_eq_single (List.nodup_finRange k) (List.mem_finRange i0)]
            · simp [hi0, hB'sub i0 e hi0]
            · intro j _ hne; simp [hB'disj i0 j e (Ne.symm hne) hi0]
          · have hz : natListSum (List.finRange k)
                (fun i => if B' i e && (D'.dst e == (D.dst a).castSucc) then 1 else 0) = 0 :=
              natListSum_eq_zero_of_forall fun i _ => by
                cases h : B' i e with | false => simp | true => exact False.elim (hexE ⟨i, h⟩)
            omega
        · have hz : natListSum (List.finRange k) (fun i => if B' i ⟨a.val, by omega⟩ then 1 else 0) = 0 :=
            natListSum_eq_zero_of_forall fun i _ => by
              cases h : B' i ⟨a.val, by omega⟩ with | false => simp | true => exact False.elim (hex ⟨i, h⟩)
          have hle_b : natListSum (List.finRange k) (fun i => if B' i ⟨a.val, by omega⟩ &&
                (D'.dst ⟨a.val, by omega⟩ == (D.dst a).castSucc) then 1 else 0) ≤
              natListSum (List.finRange k) (fun i => if B' i ⟨a.val, by omega⟩ then 1 else 0) :=
            natListSum_le fun i _ => by
              cases B' i ⟨a.val, by omega⟩ <;> cases (D'.dst ⟨a.val, by omega⟩ == (D.dst a).castSucc) <;> decide
          simp only [ha', hdst', beq_self_eq_true, Bool.and_true, ↓reduceIte]; omega
      rw [hdin_v (D.dst a)] at hlt; omega
    · rintro ⟨i, hBi⟩; have := hB'sub i ⟨a.val, by omega⟩ hBi; simpa [A', a.isLt] using this
  have hpart_to_cov : (∃ B : Fin k → Fin D.m → Bool, (∀ i, IsBBranching D b (B i)) ∧
      (∀ i j a, i ≠ j → B i a = true → B j a = false) ∧ (∀ a, A a = true ↔ ∃ i, B i a = true)) →
      ∃ B : Fin k → Fin D.m → Bool, (∀ i, IsBBranching D b (B i)) ∧
        (∀ a, A a = true → ∃ i, B i a = true) :=
    fun ⟨B, hbb, _, hiff⟩ => ⟨B, hbb, fun a h => (hiff a).mp h⟩
  exact ⟨⟨fun h => hcov_to_cond (hpart_to_cov h), hcond_to_part⟩,
    ⟨hcov_to_cond, fun h => hpart_to_cov (hcond_to_part h)⟩⟩

/-! ## Section 4: Repaired Corollary 15 (IDP) and Literal Convex-Hull Polytope Equality -/

/-- Multiset indegree `sum_{dst a = v} M a` for a nonnegative integer arc vector `M`. -/
def multInDeg {n : Nat} (D : Digraph n) (M : Fin D.m → Nat) (v : Fin n) : Nat :=
  natListSum (List.finRange D.m) (fun a => if D.dst a == v then M a else 0)

/-- Multiset cut indegree `sum_{src a notin X, dst a in X} M a`. -/
def multCutIn {n : Nat} (D : Digraph n) (M : Fin D.m → Nat) (X : Fin n → Bool) : Nat :=
  natListSum (List.finRange D.m) (fun a => if !X (D.src a) && X (D.dst a) then M a else 0)

/-- Multiset induced arc sum `sum_{src a in X, dst a in X} M a`. -/
def multIndCount {n : Nat} (D : Digraph n) (M : Fin D.m → Nat) (X : Fin n → Bool) : Nat :=
  natListSum (List.finRange D.m) (fun a => if X (D.src a) && X (D.dst a) then M a else 0)

private theorem multCutIn_add_multIndCount {n : Nat} (D : Digraph n) (M : Fin D.m → Nat)
    (X : Fin n → Bool) :
    multCutIn D M X + multIndCount D M X =
      natListSum (List.finRange n) (fun v => if X v then multInDeg D M v else 0) := by
  unfold multCutIn multIndCount multInDeg; rw [← natListSum_add]
  have hrhs : natListSum (List.finRange n) (fun v => if X v then
        natListSum (List.finRange D.m) (fun a => if D.dst a == v then M a else 0) else 0) =
      natListSum (List.finRange n) (fun v => natListSum (List.finRange D.m)
        (fun a => if X v && (D.dst a == v) then M a else 0)) :=
    natListSum_congr fun v _ => by cases hXv : X v with | false => simp [natListSum_zero] | true => simp
  rw [hrhs, natListSum_swap]; apply natListSum_congr; intro a _
  rw [natListSum_eq_single (List.nodup_finRange n) (List.mem_finRange (D.dst a))]
  · cases X (D.src a) <;> cases X (D.dst a) <;> simp
  · intro v _ hne; simp [beq_false_of_ne (Ne.symm hne)]

/-- Supermodularity of multiset induced arc counts: `M(A[X]) + M(A[Y]) <= M(A[X U Y]) + M(A[X cap Y])`. -/
theorem multIndCount_supermodular {n : Nat} (D : Digraph n) (M : Fin D.m → Nat) (X Y : Fin n → Bool) :
    multIndCount D M X + multIndCount D M Y ≤
      multIndCount D M (fun v => X v || Y v) + multIndCount D M (fun v => X v && Y v) := by
  unfold multIndCount; rw [← natListSum_add, ← natListSum_add]; refine natListSum_le fun a _ => ?_
  by_cases hXs : X (D.src a) = true <;> by_cases hXd : X (D.dst a) = true <;>
    by_cases hYs : Y (D.src a) = true <;> by_cases hYd : Y (D.dst a) = true <;>
    simp [hXs, hXd, hYs, hYd] <;> omega

/-- Quadratic multiplicity potential `Psi(M) = sum_{i, a} M(i, a)^2` driving Corollary 15 termination. -/
def sqPotential {k m : Nat} (M : Fin k → Fin m → Nat) : Nat :=
  natListSum (List.finRange k) (fun i => natListSum (List.finRange m) (fun a => M i a * M i a))

private theorem sq_drop_transfer {p : Nat} (hp : 2 ≤ p) : (p - 1) * (p - 1) + 1 * 1 + 2 ≤ p * p + 0 * 0 := by
  conv => rhs; rw [show p = (p - 1) + 1 by omega]
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul, Nat.mul_zero, Nat.add_zero]; omega

private theorem sq_drop_swap {p r s : Nat} (hp : 2 ≤ p) (hrs : r < s) :
    (p - 1) * (p - 1) + 1 * 1 + ((r + 1) * (r + 1) + (s - 1) * (s - 1)) + 2 ≤ p * p + 0 * 0 + (r * r + s * s) := by
  have h1 := sq_drop_transfer hp
  have h2 : (r + 1) * (r + 1) + (s - 1) * (s - 1) ≤ r * r + s * s := by
    let d := s - (r + 1)
    rw [show s - 1 = r + d by omega, show s = r + 1 + d by omega]
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
  omega

private theorem multIndCount_swap_step {n : Nat} (D : Digraph n) (f g : Fin D.m → Nat)
    {a0 e0 : Fin D.m} (hne : e0 ≠ a0) (hoth : ∀ a, a ≠ a0 → a ≠ e0 → g a = f a) (Y : Fin n → Bool) :
    multIndCount D g Y + (if Y (D.src a0) && Y (D.dst a0) then f a0 else 0) +
        (if Y (D.src e0) && Y (D.dst e0) then f e0 else 0) =
      multIndCount D f Y + (if Y (D.src a0) && Y (D.dst a0) then g a0 else 0) +
        (if Y (D.src e0) && Y (D.dst e0) then g e0 else 0) := by
  have h := natListSum_eq_of_two (List.nodup_finRange D.m)
    (f := fun a => if Y (D.src a) && Y (D.dst a) then g a else 0)
    (g := fun a => if Y (D.src a) && Y (D.dst a) then f a else 0)
    (List.mem_finRange a0) (List.mem_finRange e0) hne (fun a ha he => by simp [hoth a ha he])
  unfold multIndCount; omega

private theorem swap_preserves_sp1 {n : Nat} {D : Digraph n} {b : Fin n → Nat} {M1 M1' : Fin D.m → Nat}
    {a0 e0 : Fin D.m} (hne : e0 ≠ a0) (hdst : D.dst e0 = D.dst a0)
    (hin1 : ∀ v, multInDeg D M1 v ≤ b v)
    (hsp1 : ∀ Y : Fin n → Bool, (∃ v, Y v = true) → multIndCount D M1 Y + 1 ≤ capSum b Y)
    (hge2 : 2 ≤ M1 a0) (ha0' : M1' a0 = M1 a0 - 1) (he0' : M1' e0 = M1 e0 + 1)
    (hoth : ∀ a, a ≠ a0 → a ≠ e0 → M1' a = M1 a) :
    ∀ Y : Fin n → Bool, (∃ v, Y v = true) → multIndCount D M1' Y + 1 ≤ capSum b Y := by
  intro Y hneY; have hid := multIndCount_swap_step D M1 M1' hne hoth Y; have hspY := hsp1 Y hneY
  cases hYe : (Y (D.src e0) && Y (D.dst e0)) with
  | false =>
      simp only [hYe, Bool.false_eq_true, ↓reduceIte] at hid
      cases ha0Y : (Y (D.src a0) && Y (D.dst a0)) <;> simp [ha0Y, ha0'] at hid <;> omega
  | true =>
      have hYv : Y (D.dst a0) = true := by rw [← hdst]; exact ((Bool.and_eq_true _ _).mp hYe).2
      cases hYu : Y (D.src a0) with
      | true => simp only [hYe, hYu, hYv, Bool.and_self, ↓reduceIte, ha0', he0'] at hid; omega
      | false =>
          have hcut_ge : 2 ≤ multCutIn D M1 Y := by
            have hle := le_natListSum_of_mem (List.mem_finRange a0)
              (fun a => if !Y (D.src a) && Y (D.dst a) then M1 a else 0)
            change (if !Y (D.src a0) && Y (D.dst a0) then M1 a0 else 0) ≤ multCutIn D M1 Y at hle
            simp [hYu, hYv] at hle; omega
          have hci := multCutIn_add_multIndCount D M1 Y
          have hdeg_le : natListSum (List.finRange n) (fun v => if Y v then multInDeg D M1 v else 0) ≤ capSum b Y :=
            natListSum_le fun v _ => by cases Y v <;> simp [hin1 v]
          simp only [hYe, hYu, Bool.false_and, Bool.false_eq_true, ↓reduceIte, he0'] at hid; omega

private theorem sqPotential_swap_lt {k m : Nat} {M M' : Fin k → Fin m → Nat}
    {i1 i2 : Fin k} (hi_ne : i1 ≠ i2) {a0 e0 : Fin m} (ha_ne : e0 ≠ a0)
    (hp : 2 ≤ M i1 a0) (hq : M i2 a0 = 0) (hrs : M i1 e0 < M i2 e0)
    (h1a : M' i1 a0 = M i1 a0 - 1) (h1e : M' i1 e0 = M i1 e0 + 1)
    (h2a : M' i2 a0 = 1) (h2e : M' i2 e0 = M i2 e0 - 1)
    (hoth_i : ∀ i a, i ≠ i1 → i ≠ i2 → M' i a = M i a)
    (hoth_a : ∀ i a, a ≠ a0 → a ≠ e0 → M' i a = M i a) : sqPotential M' < sqPotential M := by
  let row (N : Fin k → Fin m → Nat) (i : Fin k) : Nat := natListSum (List.finRange m) (fun a => N i a * N i a)
  have hrow : ∀ i, row M' i + (M i a0 * M i a0 + M i e0 * M i e0) =
      row M i + (M' i a0 * M' i a0 + M' i e0 * M' i e0) := fun i => by
    simpa [row] using natListSum_eq_of_two (List.nodup_finRange m)
      (f := fun a => M' i a * M' i a) (g := fun a => M i a * M i a)
      (List.mem_finRange a0) (List.mem_finRange e0) ha_ne (fun a ha he => by rw [hoth_a i a ha he])
  have hsum := natListSum_eq_of_two (List.nodup_finRange k) (f := row M') (g := row M)
    (List.mem_finRange i1) (List.mem_finRange i2) (Ne.symm hi_ne)
    (fun i hi1 hi2 => by simp only [row]; exact natListSum_congr fun a _ => by rw [hoth_i i a hi1 hi2])
  have hr1 := hrow i1; have hr2 := hrow i2; have hdrop := sq_drop_swap hp hrs
  rw [h1a, h1e] at hr1; rw [h2a, h2e, hq] at hr2
  change natListSum (List.finRange k) (row M') < natListSum (List.finRange k) (row M); omega

private theorem sqPotential_transfer_lt {k m : Nat} {M M' : Fin k → Fin m → Nat}
    {i1 i2 : Fin k} (hi_ne : i1 ≠ i2) {a0 : Fin m} (hp : 2 ≤ M i1 a0) (hq : M i2 a0 = 0)
    (h1a : M' i1 a0 = M i1 a0 - 1) (h2a : M' i2 a0 = 1)
    (hoth : ∀ i a, ¬ (i = i1 ∧ a = a0) → ¬ (i = i2 ∧ a = a0) → M' i a = M i a) :
    sqPotential M' < sqPotential M := by
  let row (N : Fin k → Fin m → Nat) (i : Fin k) : Nat := natListSum (List.finRange m) (fun a => N i a * N i a)
  have hsum := natListSum_eq_of_two (List.nodup_finRange k) (f := row M') (g := row M)
    (List.mem_finRange i1) (List.mem_finRange i2) (Ne.symm hi_ne) (fun i hi1 hi2 => by
      simp only [row]; exact natListSum_congr fun a _ => by rw [hoth i a (fun h => hi1 h.1) (fun h => hi2 h.1)])
  have hr1 := natListSum_eq_of_one (List.nodup_finRange m) (f := fun a => M' i1 a * M' i1 a)
    (g := fun a => M i1 a * M i1 a) (List.mem_finRange a0)
    (fun a ha => by rw [hoth i1 a (fun h => ha h.2) (fun h => hi_ne h.1)])
  have hr2 := natListSum_eq_of_one (List.nodup_finRange m) (f := fun a => M' i2 a * M' i2 a)
    (g := fun a => M i2 a * M i2 a) (List.mem_finRange a0)
    (fun a ha => by rw [hoth i2 a (fun h => hi_ne h.1.symm) (fun h => ha h.2)])
  change row M' i1 + _ = row M i1 + _ at hr1; change row M' i2 + _ = row M i2 + _ at hr2
  have hdrop := sq_drop_transfer hp; rw [h1a] at hr1; rw [h2a, hq] at hr2
  change natListSum (List.finRange k) (row M') < natListSum (List.finRange k) (row M); omega

private theorem m2_swap_sp1_of_branch {n : Nat} {D : Digraph n} {b : Fin n → Nat} {M2 : Fin D.m → Nat}
    {a0 e0 : Fin D.m} (hne : e0 ≠ a0) (ha0_0 : M2 a0 = 0) (he0_pos : 1 ≤ M2 e0)
    (hsp2 : ∀ Y : Fin n → Bool, (∃ w, Y w = true) → multIndCount D M2 Y + 1 ≤ capSum b Y)
    (hgood : ∀ Y : Fin n → Bool, Y (D.src a0) = true → Y (D.dst a0) = true →
      (Y (D.src e0) = true ∧ Y (D.dst e0) = true) ∨ multIndCount D M2 Y + 2 ≤ capSum b Y) :
    ∀ Y : Fin n → Bool, (∃ w, Y w = true) →
      multIndCount D (fun a => if a = a0 then 1 else if a = e0 then M2 e0 - 1 else M2 a) Y + 1 ≤
        capSum b Y := by
  intro Y hneY
  let M2' : Fin D.m → Nat := fun a => if a = a0 then 1 else if a = e0 then M2 e0 - 1 else M2 a
  have ha0' : M2' a0 = 1 := by simp [M2'];
  have he0' : M2' e0 = M2 e0 - 1 := by simp [M2', hne]
  change multIndCount D M2' Y + 1 ≤ capSum b Y
  have hid := multIndCount_swap_step D M2 M2' hne (fun a h1 h2 => by simp [M2', h1, h2]) Y; have hspY := hsp2 Y hneY
  cases ha0Y : (Y (D.src a0) && Y (D.dst a0)) with
  | false =>
      simp only [ha0Y, Bool.false_eq_true, ↓reduceIte] at hid
      cases he0Y : (Y (D.src e0) && Y (D.dst e0)) <;> simp [he0Y, he0'] at hid <;> omega
  | true =>
      have ha0_and := (Bool.and_eq_true _ _).mp ha0Y
      rcases hgood Y ha0_and.1 ha0_and.2 with ⟨hs, hd⟩ | hnt
      · have he0Y : (Y (D.src e0) && Y (D.dst e0)) = true := by simp [hs, hd]
        simp only [ha0Y, he0Y, ↓reduceIte, ha0', he0', ha0_0] at hid; omega
      · cases he0Y : (Y (D.src e0) && Y (D.dst e0)) <;> simp [ha0Y, he0Y, ha0', he0', ha0_0] at hid <;> omega

private theorem multIndCount_group_by_dst {n : Nat} (D : Digraph n) (M : Fin D.m → Nat)
    (X : Fin n → Bool) :
    multIndCount D M X = natListSum (List.finRange n) (fun w => if X w then
      natListSum (List.finRange D.m) (fun e => if X (D.src e) && (D.dst e == w) then M e else 0) else 0) := by
  have hr : natListSum (List.finRange n) (fun w => if X w then
        natListSum (List.finRange D.m) (fun e => if X (D.src e) && (D.dst e == w) then M e else 0) else 0) =
      natListSum (List.finRange n) (fun w => natListSum (List.finRange D.m)
        (fun e => if X w && X (D.src e) && (D.dst e == w) then M e else 0)) :=
    natListSum_congr fun w _ => by cases hXw : X w with | false => simp [natListSum_zero] | true => simp
  rw [hr, natListSum_swap]; unfold multIndCount
  exact natListSum_congr fun e _ => by
    rw [natListSum_eq_single (List.nodup_finRange n) (List.mem_finRange (D.dst e))]
    · cases X (D.src e) <;> cases X (D.dst e) <;> simp
    · intro w _ hne; simp [beq_false_of_ne (Ne.symm hne)]

private theorem multiset_to_simple_decomp {n k : Nat} {D : Digraph n} {b : Fin n → Nat}
    {x : Fin D.m → Nat} (hx_le : ∀ a, x a ≤ k) (M : Fin k → Fin D.m → Nat)
    (hsum : ∀ a, natListSum (List.finRange k) (fun i => M i a) = x a)
    (hin : ∀ i v, multInDeg D (M i) v ≤ b v)
    (hsp : ∀ i (X : Fin n → Bool), (∃ v, X v = true) → multIndCount D (M i) X + 1 ≤ capSum b X) :
    ∃ M' : Fin k → Fin D.m → Nat, (∀ a, natListSum (List.finRange k) (fun i => M' i a) = x a) ∧
      (∀ i v, multInDeg D (M' i) v ≤ b v) ∧
      (∀ i (X : Fin n → Bool), (∃ v, X v = true) → multIndCount D (M' i) X + 1 ≤ capSum b X) ∧
      (∀ i a, M' i a ≤ 1) := by
  suffices hmain : ∀ pot (M : Fin k → Fin D.m → Nat), sqPotential M = pot →
      (∀ a, natListSum (List.finRange k) (fun i => M i a) = x a) →
      (∀ i v, multInDeg D (M i) v ≤ b v) →
      (∀ i (X : Fin n → Bool), (∃ v, X v = true) → multIndCount D (M i) X + 1 ≤ capSum b X) →
      ∃ M' : Fin k → Fin D.m → Nat, (∀ a, natListSum (List.finRange k) (fun i => M' i a) = x a) ∧
        (∀ i v, multInDeg D (M' i) v ≤ b v) ∧
        (∀ i (X : Fin n → Bool), (∃ v, X v = true) → multIndCount D (M' i) X + 1 ≤ capSum b X) ∧
        (∀ i a, M' i a ≤ 1) from hmain (sqPotential M) M rfl hsum hin hsp
  intro pot; induction pot using Nat.strongRecOn with | ind pot ih =>
  intro M hpot hsum hin hsp
  by_cases hsimp : ∀ i : Fin k, ∀ a : Fin D.m, M i a ≤ 1
  · exact ⟨M, hsum, hin, hsp, hsimp⟩
  · obtain ⟨i1, hi1⟩ := exists_of_not_forall_fin_local (P := fun i => ∀ a : Fin D.m, M i a ≤ 1) hsimp
    obtain ⟨a0, ha0⟩ := exists_of_not_forall_fin_local (P := fun a => M i1 a ≤ 1) hi1
    have hge2 : 2 ≤ M i1 a0 := by omega
    have hex_i2 : ∃ i2 : Fin k, M i2 a0 = 0 := by
      by_cases hall : ∀ i : Fin k, 1 ≤ M i a0
      · exfalso; have hk1 := natListSum_const_finRange k 1
        have := natListSum_lt_of_le_of_lt (a := i1) (fun i _ => hall i) (List.mem_finRange i1) (by omega)
        have := hsum a0; have := hx_le a0; omega
      · obtain ⟨i2, hi2⟩ := exists_of_not_forall_fin_local hall; exact ⟨i2, by omega⟩
    obtain ⟨i2, hi2_0⟩ := hex_i2
    have hi_ne : i1 ≠ i2 := fun heq => by rw [heq, hi2_0] at hge2; omega
    let u := D.src a0; let v := D.dst a0
    have hM1_in_v : M i1 a0 + natListSum (List.finRange D.m)
        (fun e => if e = a0 then 0 else if D.dst e == v then M i1 e else 0) ≤ b v := by
      have h := hin i1 v; unfold multInDeg at h
      rw [natListSum_split_mem (List.nodup_finRange D.m) _ (List.mem_finRange a0)] at h; simpa [v] using h
    let tightP : Mask n → Bool := fun S =>
      memMask S u && memMask S v && (multIndCount D (M i2) (memMask S) + 1 == capSum b (memMask S))
    have htight_iff : ∀ S : Mask n, tightP S = true ↔ memMask S u = true ∧ memMask S v = true ∧
        multIndCount D (M i2) (memMask S) + 1 = capSum b (memMask S) :=
      fun S => by simp [tightP, Bool.and_eq_true, beq_iff_eq, and_assoc]
    have hdo_swap : ∀ (e0 : Fin D.m), e0 ≠ a0 → D.dst e0 = v → M i1 e0 < M i2 e0 →
        (∀ Y : Fin n → Bool, (∃ w, Y w = true) → multIndCount D
          (fun a => if a = a0 then 1 else if a = e0 then M i2 e0 - 1 else M i2 a) Y + 1 ≤ capSum b Y) →
        ∃ M' : Fin k → Fin D.m → Nat, (∀ a, natListSum (List.finRange k) (fun i => M' i a) = x a) ∧
          (∀ i w, multInDeg D (M' i) w ≤ b w) ∧ (∀ i (X : Fin n → Bool), (∃ w, X w = true) →
            multIndCount D (M' i) X + 1 ≤ capSum b X) ∧ (∀ i a, M' i a ≤ 1) :=
      fun e0 he0_ne he0_dst hlt_e0 hsp2' => by
      let M' : Fin k → Fin D.m → Nat := fun i a =>
        if i = i1 then (if a = a0 then M i1 a0 - 1 else if a = e0 then M i1 e0 + 1 else M i1 a)
        else if i = i2 then (if a = a0 then 1 else if a = e0 then M i2 e0 - 1 else M i2 a) else M i a
      have hpot_lt : sqPotential M' < pot := by
        rw [← hpot]; exact sqPotential_swap_lt hi_ne he0_ne hge2 hi2_0 hlt_e0
          (by simp [M']) (by simp [M', he0_ne]) (by simp [M', Ne.symm hi_ne])
          (by simp [M', Ne.symm hi_ne, he0_ne]) (fun i a h1 h2 => by simp [M', h1, h2]) (fun i a h1 h2 => by
            by_cases c1 : i = i1
            · simp [M', c1, h1, h2]
            · by_cases c2 : i = i2 <;> simp [M', c1, c2, h1, h2, Ne.symm hi_ne])
      have hsum' : ∀ a, natListSum (List.finRange k) (fun i => M' i a) = x a := fun a => by
        have h := natListSum_eq_of_two (List.nodup_finRange k) (f := fun i => M' i a) (g := fun i => M i a)
          (List.mem_finRange i1) (List.mem_finRange i2) (Ne.symm hi_ne) (fun i h1 h2 => by simp [M', h1, h2])
        have h12 : M' i1 a + M' i2 a = M i1 a + M i2 a := by
          by_cases ha : a = a0
          · subst ha; simp [M', Ne.symm hi_ne, hi2_0]; have := hge2; omega
          · by_cases he : a = e0
            · subst he; simp [M', Ne.symm hi_ne, he0_ne]; have := hlt_e0; omega
            · simp [M', Ne.symm hi_ne, ha, he]
        rw [hsum a, h12] at h; exact Nat.add_right_cancel h
      have hin' : ∀ i w, multInDeg D (M' i) w ≤ b w := fun i w => by
        have hdeg_eq : multInDeg D (M' i) w = multInDeg D (M i) w := by
          have h := natListSum_eq_of_two (List.nodup_finRange D.m)
            (f := fun a => if D.dst a == w then M' i a else 0) (g := fun a => if D.dst a == w then M i a else 0)
            (List.mem_finRange a0) (List.mem_finRange e0) he0_ne (fun a ha he => by
              by_cases c1 : i = i1
              · simp [M', c1, ha, he]
              · by_cases c2 : i = i2 <;> simp [M', c1, c2, ha, he, Ne.symm hi_ne])
          change multInDeg D (M' i) w + _ = multInDeg D (M i) w + _ at h
          have hae : M' i a0 + M' i e0 = M i a0 + M i e0 := by
            by_cases c1 : i = i1
            · subst c1; simp [M', he0_ne]; have := hge2; omega
            · by_cases c2 : i = i2
              · subst c2; simp [M', c1, he0_ne, hi2_0]; have := hlt_e0; omega
              · simp [M', c1, c2]
          rw [he0_dst] at h; by_cases hw : (v == w) = true
          · have hdv : (D.dst a0 == w) = true := hw; simp only [hw, hdv, ↓reduceIte] at h
            rw [hae] at h; exact Nat.add_right_cancel h
          · have hvf : (v == w) = false := by cases h1 : (v == w) with | false => rfl | true => exact False.elim (hw h1)
            have hdv : (D.dst a0 == w) = false := hvf; simp [hvf, hdv] at h; exact h
        rw [hdeg_eq]; exact hin i w
      have hsp' : ∀ i (Y : Fin n → Bool), (∃ w, Y w = true) → multIndCount D (M' i) Y + 1 ≤ capSum b Y :=
        fun i Y hneY => by
          by_cases c1 : i = i1
          · subst c1; exact swap_preserves_sp1 he0_ne he0_dst (hin i) (hsp i) hge2
              (by simp [M']) (by simp [M', he0_ne]) (fun a h1 h2 => by simp [M', h1, h2]) Y hneY
          · by_cases c2 : i = i2
            · subst c2
              have hfun : M' i = (fun a => if a = a0 then 1 else if a = e0 then M i e0 - 1 else M i a) :=
                funext fun a => by simp [M', c1]
              rw [hfun]; exact hsp2' Y hneY
            · have hfun : M' i = M i := funext fun a => by simp [M', c1, c2]
              rw [hfun]; exact hsp i Y hneY
      exact ih (sqPotential M') hpot_lt M' rfl hsum' hin' hsp'
    cases hfind : findMinMask tightP with
    | some Smin =>
        obtain ⟨hS_t, hS_min⟩ := findMinMask_some hfind
        obtain ⟨hSu, hSv, hS_eq⟩ := (htight_iff Smin).mp hS_t
        let Xmin := memMask Smin
        have hS_eq' : multIndCount D (M i2) Xmin + 1 = capSum b Xmin := hS_eq
        have hXmin_sub : ∀ Y : Fin n → Bool, Y u = true → Y v = true →
            multIndCount D (M i2) Y + 1 = capSum b Y → ∀ z, Xmin z = true → Y z = true :=
          fun Y hYu hYv hY_eq z hzX => by
          cases hzY : Y z with | true => rfl | false =>
            exfalso; let YI := ofPred (fun w => Xmin w && Y w)
            have hYI_mem : memMask YI = (fun w => Xmin w && Y w) := funext fun w => memMask_ofPred _ w
            have hsup := multIndCount_supermodular D (M i2) Xmin Y; have hmod := capSum_modular b Xmin Y
            have hspU := hsp i2 (fun w => Xmin w || Y w) ⟨v, by simp [Xmin, hSv]⟩
            have hspI := hsp i2 (fun w => Xmin w && Y w) ⟨v, by simp [Xmin, hSv, hYv]⟩
            have hI_t : tightP YI = true := (htight_iff YI).mpr (by
              rw [hYI_mem]; refine ⟨by simp [Xmin, hSu, hYu], by simp [Xmin, hSv, hYv], by omega⟩)
            have hmin_le := hS_min YI hI_t; change vertCard Xmin ≤ vertCard (memMask YI) at hmin_le
            have hcard_lt : vertCard (memMask YI) < vertCard Xmin := hYI_mem ▸ vertCard_lt_of_ssubset
              (w := z) (fun w hw => ((Bool.and_eq_true _ _).mp hw).1) (by simp [hzY]) hzX
            omega
        have hM2_in_Xmin : b v ≤ natListSum (List.finRange D.m)
            (fun e => if e = a0 then 0 else if Xmin (D.src e) && (D.dst e == v) then M i2 e else 0) + 1 := by
          have hsplit_v : multIndCount D (M i2) Xmin =
              natListSum (List.finRange D.m) (fun e => if Xmin (D.src e) && (D.dst e == v) then M i2 e else 0) +
              natListSum (List.finRange n) (fun w => if w = v then 0 else if Xmin w then
                natListSum (List.finRange D.m)
                  (fun e => if Xmin (D.src e) && (D.dst e == w) then M i2 e else 0) else 0) := by
            rw [multIndCount_group_by_dst, natListSum_split_mem (List.nodup_finRange n) _ (List.mem_finRange v)]
            simp [Xmin, hSv]
          have hcap_split : capSum b Xmin =
              b v + natListSum (List.finRange n) (fun w => if w = v then 0 else if Xmin w then b w else 0) := by
            unfold capSum; rw [natListSum_split_mem (List.nodup_finRange n) _ (List.mem_finRange v)]; simp [Xmin, hSv]
          have hoth_le : natListSum (List.finRange n) (fun w => if w = v then 0 else if Xmin w then
                natListSum (List.finRange D.m)
                  (fun e => if Xmin (D.src e) && (D.dst e == w) then M i2 e else 0) else 0) ≤
              natListSum (List.finRange n) (fun w => if w = v then 0 else if Xmin w then b w else 0) :=
            natListSum_le fun w _ => by
              by_cases hw : w = v <;> cases hXw : Xmin w <;> simp only [hw, ↓reduceIte] <;>
                first | exact Nat.le_refl _ | exact Nat.le_trans (natListSum_le fun e _ => by
                  cases Xmin (D.src e) <;> cases (D.dst e == w) <;> simp) (hin i2 w)
          have hdrop_a0 : natListSum (List.finRange D.m)
                (fun e => if Xmin (D.src e) && (D.dst e == v) then M i2 e else 0) =
              natListSum (List.finRange D.m)
                (fun e => if e = a0 then 0 else if Xmin (D.src e) && (D.dst e == v) then M i2 e else 0) :=
            natListSum_congr fun e _ => by by_cases he : e = a0 <;> simp [he, hi2_0]
          omega
        have hM1_in_Xmin : natListSum (List.finRange D.m)
            (fun e => if e = a0 then 0 else if Xmin (D.src e) && (D.dst e == v) then M i1 e else 0) + 2 ≤ b v := by
          have hle : natListSum (List.finRange D.m)
                (fun e => if e = a0 then 0 else if Xmin (D.src e) && (D.dst e == v) then M i1 e else 0) ≤
              natListSum (List.finRange D.m) (fun e => if e = a0 then 0 else if D.dst e == v then M i1 e else 0) :=
            natListSum_le fun e _ => by
              by_cases he : e = a0 <;> simp only [he, ↓reduceIte] <;>
                first | exact Nat.le_refl _ | (cases Xmin (D.src e) <;> cases (D.dst e == v) <;> simp)
          omega
        obtain ⟨e0, _, he0_lt⟩ := exists_lt_of_natListSum_lt (by omega :
          natListSum (List.finRange D.m)
            (fun e => if e = a0 then 0 else if Xmin (D.src e) && (D.dst e == v) then M i1 e else 0) <
          natListSum (List.finRange D.m)
            (fun e => if e = a0 then 0 else if Xmin (D.src e) && (D.dst e == v) then M i2 e else 0))
        have he0_ne : e0 ≠ a0 := fun heq => by simp [heq] at he0_lt
        simp only [he0_ne, ↓reduceIte] at he0_lt
        have he0_cond : (Xmin (D.src e0) && (D.dst e0 == v)) = true := by
          cases h : (Xmin (D.src e0) && (D.dst e0 == v)) with | true => rfl | false => simp [h] at he0_lt
        have he0_src := ((Bool.and_eq_true _ _).mp he0_cond).1
        have he0_dst : D.dst e0 = v := by simpa using ((Bool.and_eq_true _ _).mp he0_cond).2
        simp only [he0_cond, ↓reduceIte] at he0_lt
        exact hdo_swap e0 he0_ne he0_dst he0_lt (m2_swap_sp1_of_branch he0_ne hi2_0 (by omega) (hsp i2)
          fun Y hYu hYv => by
            by_cases htightY : multIndCount D (M i2) Y + 1 = capSum b Y
            · exact Or.inl ⟨hXmin_sub Y hYu hYv htightY (D.src e0) he0_src, he0_dst ▸ hYv⟩
            · exact Or.inr (by have := hsp i2 Y ⟨v, hYv⟩; omega))
    | none =>
        have hnot_tight : ∀ Y : Fin n → Bool, Y u = true → Y v = true →
            multIndCount D (M i2) Y + 2 ≤ capSum b Y := fun Y hYu hYv => by
          have hspY := hsp i2 Y ⟨v, hYv⟩; have hnt := findMinMask_none hfind (ofPred Y)
          by_cases heq : multIndCount D (M i2) Y + 1 = capSum b Y
          · exfalso; have ht := (htight_iff (ofPred Y)).mpr
              (by rw [show memMask (ofPred Y) = Y from funext fun w => memMask_ofPred Y w]; exact ⟨hYu, hYv, heq⟩)
            rw [hnt] at ht; cases ht
          · omega
        by_cases hdeg2 : multInDeg D (M i2) v < b v
        · let M' : Fin k → Fin D.m → Nat := fun i a =>
            if i = i1 ∧ a = a0 then M i1 a0 - 1 else if i = i2 ∧ a = a0 then 1 else M i a
          have hpot_lt : sqPotential M' < pot := by
            rw [← hpot]; exact sqPotential_transfer_lt hi_ne hge2 hi2_0
              (by simp [M']) (by simp [M', Ne.symm hi_ne]) (fun i a h1 h2 => by simp [M', h1, h2])
          have hsum' : ∀ a, natListSum (List.finRange k) (fun i => M' i a) = x a := fun a => by
            have h := natListSum_eq_of_two (List.nodup_finRange k) (f := fun i => M' i a) (g := fun i => M i a)
              (List.mem_finRange i1) (List.mem_finRange i2) (Ne.symm hi_ne) (fun i h1 h2 => by simp [M', h1, h2])
            have h12 : M' i1 a + M' i2 a = M i1 a + M i2 a := by
              by_cases ha : a = a0
              · subst ha; simp [M', Ne.symm hi_ne, hi2_0]; have := hge2; omega
              · simp [M', Ne.symm hi_ne, ha]
            rw [hsum a, h12] at h; exact Nat.add_right_cancel h
          have hin' : ∀ i w, multInDeg D (M' i) w ≤ b w := fun i w => by
            by_cases c1 : i = i1
            · subst c1; exact Nat.le_trans (natListSum_le fun a _ => by
                by_cases ha : a = a0 <;> cases (D.dst a == w) <;> simp [M', ha]) (hin i w)
            · by_cases c2 : i = i2
              · subst c2; have h := natListSum_eq_of_one (List.nodup_finRange D.m)
                  (f := fun a => if D.dst a == w then M' i a else 0) (g := fun a => if D.dst a == w then M i a else 0)
                  (List.mem_finRange a0) (fun a ha => by simp [M', ha])
                change multInDeg D (M' i) w + _ = multInDeg D (M i) w + _ at h
                rw [show M' i a0 = 1 by simp [M', c1], hi2_0] at h
                by_cases hw : w = v
                · subst hw; simp [show (D.dst a0 == v) = true by simp [v]] at h; have := hdeg2; omega
                · simp [show (D.dst a0 == w) = false from beq_false_of_ne (fun h1 => hw h1.symm)] at h
                  have := hin i w; omega
              · have hfun : M' i = M i := funext fun a => by simp [M', c1, c2]
                rw [hfun]; exact hin i w
          have hsp' : ∀ i (Y : Fin n → Bool), (∃ w, Y w = true) → multIndCount D (M' i) Y + 1 ≤ capSum b Y :=
            fun i Y hneY => by
              by_cases c1 : i = i1
              · subst c1; exact Nat.le_trans (Nat.add_le_add_right (natListSum_le fun a _ => by
                  by_cases ha : a = a0 <;> cases (Y (D.src a) && Y (D.dst a)) <;> simp [M', ha]) 1) (hsp i Y hneY)
              · by_cases c2 : i = i2
                · subst c2; have h := natListSum_eq_of_one (List.nodup_finRange D.m)
                    (f := fun a => if Y (D.src a) && Y (D.dst a) then M' i a else 0)
                    (g := fun a => if Y (D.src a) && Y (D.dst a) then M i a else 0)
                    (List.mem_finRange a0) (fun a ha => by simp [M', ha])
                  change multIndCount D (M' i) Y + _ = multIndCount D (M i) Y + _ at h
                  rw [show M' i a0 = 1 by simp [M', c1], hi2_0] at h
                  cases hYu : Y u <;> cases hYv : Y v <;> simp [u, v, hYu, hYv] at h <;> have := hsp i Y hneY <;>
                    first | omega | (have := hnot_tight Y hYu hYv; omega)
                · have hfun : M' i = M i := funext fun a => by simp [M', c1, c2]
                  rw [hfun]; exact hsp i Y hneY
          exact ih (sqPotential M') hpot_lt M' rfl hsum' hin' hsp'
        · have hM2_eq : natListSum (List.finRange D.m)
              (fun e => if e = a0 then 0 else if D.dst e == v then M i2 e else 0) = b v := by
            have h := hin i2 v; have heq : multInDeg D (M i2) v = b v := by omega
            unfold multInDeg at heq
            rw [natListSum_split_mem (List.nodup_finRange D.m) _ (List.mem_finRange a0)] at heq
            simpa [hi2_0] using heq
          obtain ⟨e0, _, he0_lt⟩ := exists_lt_of_natListSum_lt (by omega :
            natListSum (List.finRange D.m) (fun e => if e = a0 then 0 else if D.dst e == v then M i1 e else 0) <
            natListSum (List.finRange D.m) (fun e => if e = a0 then 0 else if D.dst e == v then M i2 e else 0))
          have he0_ne : e0 ≠ a0 := fun heq => by simp [heq] at he0_lt
          simp only [he0_ne, ↓reduceIte] at he0_lt
          have he0_dst : D.dst e0 = v := by
            cases h : (D.dst e0 == v) with | true => simpa using h | false => simp [h] at he0_lt
          simp only [he0_dst, beq_self_eq_true, ↓reduceIte] at he0_lt
          exact hdo_swap e0 he0_ne he0_dst he0_lt
            (m2_swap_sp1_of_branch he0_ne hi2_0 (by omega) (hsp i2) fun Y hYu hYv => Or.inr (hnot_tight Y hYu hYv))

/-- **Corollary 15 (Integer Decomposition Property of `P_b`):** For every `k >= 1`, `PosCap n b`,
and nonnegative integer vector `x in k * P_b` (satisfying `(C1) x(delta^-(v)) <= k * b(v)`,
`(C2) x(A[X]) + k <= k * b(X)` for nonempty `X`, and `(C3) x(a) <= k`), there exist `k`
`b`-branchings `B 0, ..., B (k-1)` whose characteristic vectors sum to `x`. -/
theorem corollary15_idp {n : Nat} (D : Digraph n) {b : Fin n → Nat} (hb : PosCap n b)
    {k : Nat} (hk : 1 ≤ k) (x : Fin D.m → Nat)
    (hC1 : ∀ v : Fin n, multInDeg D x v ≤ k * b v)
    (hC2 : ∀ X : Fin n → Bool, (∃ v, X v = true) → multIndCount D x X + k ≤ k * capSum b X)
    (hC3 : ∀ a : Fin D.m, x a ≤ k) :
    ∃ B : Fin k → Fin D.m → Bool, (∀ i : Fin k, IsBBranching D b (B i)) ∧
      (∀ a : Fin D.m, natListSum (List.finRange k) (fun i => if B i a then 1 else 0) = x a) := by
  let arcList : List (Fin D.m) := (List.finRange D.m).flatMap fun a => List.replicate (x a) a
  let Dx : Digraph n :=
    { m := arcList.length
      src := fun e => D.src (arcList[e.val]'e.isLt)
      dst := fun e => D.dst (arcList[e.val]'e.isLt) }
  have hDx_sum : ∀ h : Fin D.m → Nat,
      natListSum (List.finRange Dx.m) (fun e => h (arcList[e.val]'e.isLt)) =
      natListSum (List.finRange D.m) (fun a => x a * h a) := fun h => by
    change natListSum (List.finRange arcList.length) _ = _
    rw [natListSum_finRange_getElem]; simp only [arcList, natListSum_flatMap, natListSum_replicate]
  have hDx_pred : ∀ p : Fin D.m → Bool,
      natListSum (List.finRange Dx.m) (fun e => if p (arcList[e.val]'e.isLt) then 1 else 0) =
      natListSum (List.finRange D.m) (fun a => if p a then x a else 0) := fun p =>
    (hDx_sum fun a => if p a then 1 else 0).trans (natListSum_congr fun a _ => by cases p a <;> simp)
  have h45 : ∀ v : Fin n, dIn Dx (fun _ => true) v ≤ k * b v := fun v => by
    have heq : dIn Dx (fun _ => true) v = multInDeg D x v :=
      (natListSum_congr fun _ _ => by simp [Dx]).trans (hDx_pred (fun a => D.dst a == v))
    rw [heq]; exact hC1 v
  have h46 : ∀ X : Fin n → Bool, (∃ v, X v = true) → inducedCount Dx (fun _ => true) X + k ≤ k * capSum b X :=
    fun X hne => by
      have heq : inducedCount Dx (fun _ => true) X = multIndCount D x X :=
        (natListSum_congr fun _ _ => by simp [Dx]).trans (hDx_pred (fun a => X (D.src a) && X (D.dst a)))
      rw [heq]; exact hC2 X hne
  obtain ⟨Bx, hBx_bb, hBx_disj, hBx_part⟩ :=
    (corollary14_partition_and_covering Dx hb (fun _ => true) hk).1.mpr ⟨h45, h46⟩
  let M : Fin k → Fin D.m → Nat := fun i a =>
    natListSum (List.finRange Dx.m) (fun e => if Bx i e && (arcList[e.val]'e.isLt == a) then 1 else 0)
  have hM_sum : ∀ a, natListSum (List.finRange k) (fun i => M i a) = x a := fun a => by
    unfold M; rw [natListSum_swap, natListSum_congr (g := fun e =>
      (fun a' => if a' == a then 1 else 0) (arcList[e.val]'e.isLt)) fun e _ => by
      obtain ⟨i0, hi0⟩ := (hBx_part e).mp rfl
      rw [natListSum_eq_single (List.nodup_finRange k) (List.mem_finRange i0)]
      · simp [hi0]
      · intro j _ hne; simp [hBx_disj i0 j e (Ne.symm hne) hi0],
      hDx_sum (fun a' => if a' == a then 1 else 0),
      natListSum_eq_single (List.nodup_finRange D.m) (List.mem_finRange a)]
    · simp
    · intro a' _ hne; simp [beq_false_of_ne hne]
  have hM_pull : ∀ (i : Fin k) (p : Fin D.m → Bool),
      natListSum (List.finRange D.m) (fun a => if p a then M i a else 0) =
      natListSum (List.finRange Dx.m) (fun e => if Bx i e && p (arcList[e.val]'e.isLt) then 1 else 0) := fun i p => by
    rw [natListSum_congr (g := fun a => natListSum (List.finRange Dx.m)
        (fun e => if p a && Bx i e && (arcList[e.val]'e.isLt == a) then 1 else 0))
      fun a _ => by cases hp : p a with | false => simp [natListSum_zero] | true => simp [M], natListSum_swap]
    exact natListSum_congr fun e _ => by
      rw [natListSum_eq_single (List.nodup_finRange D.m) (List.mem_finRange (arcList[e.val]'e.isLt))]
      · cases Bx i e <;> cases p (arcList[e.val]'e.isLt) <;> simp
      · intro a _ hne; simp [beq_false_of_ne (Ne.symm hne)]
  have hM_in : ∀ i v, multInDeg D (M i) v ≤ b v := fun i v => by
    unfold multInDeg; rw [hM_pull i (fun a => D.dst a == v)]; exact (hBx_bb i).1 v
  have hM_sp : ∀ i (X : Fin n → Bool), (∃ v, X v = true) → multIndCount D (M i) X + 1 ≤ capSum b X :=
    fun i X hne => by
      unfold multIndCount; rw [hM_pull i (fun a => X (D.src a) && X (D.dst a))]
      have hrew : natListSum (List.finRange Dx.m) (fun e => if Bx i e && (X (Dx.src e) && X (Dx.dst e)) then 1 else 0) =
          inducedCount Dx (Bx i) X :=
        natListSum_congr fun e _ => by cases Bx i e <;> cases X (Dx.src e) <;> cases X (Dx.dst e) <;> rfl
      rw [hrew]; exact (hBx_bb i).2 X hne
  obtain ⟨M', hsum', hin', hsp', hle1⟩ := multiset_to_simple_decomp hC3 M hM_sum hM_in hM_sp
  let B : Fin k → Fin D.m → Bool := fun i a => decide (M' i a = 1)
  have hB_eq : ∀ i a, (if B i a then 1 else 0) = M' i a := fun i a => by
    have := hle1 i a; by_cases h : M' i a = 1 <;> simp [B, h] <;> omega
  refine ⟨B, fun i => ⟨fun v => ?_, fun X hne => ?_⟩,
    fun a => by rw [← hsum' a]; exact natListSum_congr fun i _ => hB_eq i a⟩
  · rw [show dIn D (B i) v = multInDeg D (M' i) v from
      natListSum_congr fun a _ => by cases (D.dst a == v) <;> simp [← hB_eq i a]]; exact hin' i v
  · rw [show inducedCount D (B i) X = multIndCount D (M' i) X from
      natListSum_congr fun a _ => by cases X (D.src a) <;> cases X (D.dst a) <;> simp [← hB_eq i a]]; exact hsp' i X hne

/-- **Theorem 7 (Literal Polytope / Convex-Hull Equality):** Under `PosCap n b`, a rational vector
`x : Fin D.m -> Rat` lies in the LP polytope `P_b` (`PrimalFeasible D b x`) iff `x` is a rational
convex combination (with uniform denominator `k >= 1`) of `b`-branching characteristic vectors. -/
theorem theorem7_polytope_eq_convHull {n : Nat} (D : Digraph n) {b : Fin n → Nat} (hb : PosCap n b)
    (x : Fin D.m → Rat) :
    PrimalFeasible D b x ↔
      ∃ k : Nat, 1 ≤ k ∧ ∃ B : Fin k → Fin D.m → Bool, (∀ i : Fin k, IsBBranching D b (B i)) ∧
        (∀ a : Fin D.m, x a = ((k : Nat) : Rat)⁻¹ * ratListSum (List.finRange k) (fun i => charVec (B i) a)) := by
  constructor
  · intro hx; let k : Nat := commonDenom x; have hk : 1 ≤ k := commonDenom_pos x
    have hk_pos : (0 : Rat) < ((k : Nat) : Rat) := Rat.natCast_lt_natCast.mpr hk
    have hk_ne : ((k : Nat) : Rat) ≠ 0 := Rat.ne_of_gt hk_pos
    have hnum_nn : ∀ a : Fin D.m, 0 ≤ (x a).num * ((k / (x a).den : Nat) : Int) := fun a => by
      have hkx_nn := Rat.mul_nonneg (Rat.le_of_lt hk_pos) (hx.x_nonneg a)
      rw [mul_commonDenom_eq_int x a] at hkx_nn; exact Rat.intCast_le_intCast.mp hkx_nn
    let z : Fin D.m → Nat := fun a => ((x a).num * ((k / (x a).den : Nat) : Int)).toNat
    have hz_cast : ∀ a : Fin D.m, ((z a : Nat) : Rat) = ((k : Nat) : Rat) * x a := fun a => by
      rw [← Rat.intCast_natCast, Int.toNat_of_nonneg (hnum_nn a), ← mul_commonDenom_eq_int x a]
    have hkx_pred : ∀ p : Fin D.m → Bool,
        ratListSum (List.finRange D.m) (fun a => ((k : Nat) : Rat) * if p a then x a else 0) =
        ((natListSum (List.finRange D.m) (fun a => if p a then z a else 0) : Nat) : Rat) := fun p => by
      rw [ratListSum_natCast_local]
      exact ratListSum_congr fun a _ => by cases p a <;> simp [hz_cast a, Rat.mul_zero]
    have hC1 : ∀ v : Fin n, multInDeg D z v ≤ k * b v := fun v => by
      have hmul := Rat.mul_le_mul_of_nonneg_left (hx.in_bound v) (Rat.le_of_lt hk_pos)
      rw [ratListSum_mul_left, hkx_pred, ← Rat.natCast_mul] at hmul; exact Rat.natCast_le_natCast.mp hmul
    have hC2 : ∀ X : Fin n → Bool, (∃ v, X v = true) → multIndCount D z X + k ≤ k * capSum b X :=
      fun X ⟨v0, hv0⟩ => by
        let S := ofPred X; have hmem : memMask S = X := funext fun w => memMask_ofPred X w
        have hmul := Rat.mul_le_mul_of_nonneg_left
          (hx.sp_bound S ((nonemptyMask_iff S).mpr ⟨v0, by simp [S, hv0]⟩)) (Rat.le_of_lt hk_pos)
        rw [ratListSum_mul_left, hmem, hkx_pred] at hmul
        have hadd := Rat.add_le_add_right (c := ((k : Nat) : Rat)).mpr hmul
        have hrhs : ((k : Nat) : Rat) * (((capSum b X : Nat) : Rat) - 1) + ((k : Nat) : Rat) =
            ((k * capSum b X : Nat) : Rat) := by
          conv => lhs; rhs; rw [← Rat.mul_one ((k : Nat) : Rat)]
          rw [← Rat.mul_add, Rat.sub_add_cancel, Rat.natCast_mul]
        rw [hrhs, ← Rat.natCast_add] at hadd; exact Rat.natCast_le_natCast.mp hadd
    have hC3 : ∀ a : Fin D.m, z a ≤ k := fun a => by
      have hmul := Rat.mul_le_mul_of_nonneg_left (hx.x_le_one a) (Rat.le_of_lt hk_pos)
      rw [Rat.mul_one, ← hz_cast a] at hmul; exact Rat.natCast_le_natCast.mp hmul
    obtain ⟨B, hBB, hsumB⟩ := corollary15_idp D hb hk z hC1 hC2 hC3
    refine ⟨k, hk, B, hBB, fun a => ?_⟩
    have hsum_rat : ratListSum (List.finRange k) (fun i => charVec (B i) a) = ((k : Nat) : Rat) * x a := by
      rw [← hz_cast a, ← hsumB a, ratListSum_natCast_local]
      exact ratListSum_congr fun i _ => by cases h : B i a <;> simp [charVec, h]
    rw [hsum_rat, ← Rat.mul_assoc, Rat.inv_mul_cancel _ hk_ne, Rat.one_mul]
  · rintro ⟨k, hk, B, hBB, hx⟩
    have hk_pos : (0 : Rat) < ((k : Nat) : Rat) := Rat.natCast_lt_natCast.mpr hk
    have hk_ne : ((k : Nat) : Rat) ≠ 0 := Rat.ne_of_gt hk_pos
    have hinv_nn : (0 : Rat) ≤ ((k : Nat) : Rat)⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr hk_pos)
    have hconst_rat : ∀ c : Rat, ratListSum (List.finRange k) (fun _ => c) = ((k : Nat) : Rat) * c := fun c => by
      have h : ∀ l : List (Fin k), ratListSum l (fun _ => c) = ((l.length : Nat) : Rat) * c := fun l => by
        induction l with
        | nil => simp [Rat.zero_mul]
        | cons _ l ih => simp [ih, Rat.natCast_add, Rat.add_mul, Rat.one_mul, Rat.add_comm]
      rw [h, List.length_finRange]
    have h0_rat : ratListSum (List.finRange k) (fun _ : Fin k => (0 : Rat)) = 0 := by rw [hconst_rat 0, Rat.mul_zero]
    have hscale_le : ∀ {lhs rhs : Rat}, lhs ≤ ((k : Nat) : Rat) * rhs → ((k : Nat) : Rat)⁻¹ * lhs ≤ rhs :=
      fun h => by simpa [← Rat.mul_assoc, Rat.inv_mul_cancel _ hk_ne, Rat.one_mul] using
        Rat.mul_le_mul_of_nonneg_left h hinv_nn
    have hpf : ∀ i : Fin k, PrimalFeasible D b (charVec (B i)) := fun i => bBranching_to_primalFeasible (hBB i)
    have hscale_pred : ∀ p : Fin D.m → Bool, ratListSum (List.finRange D.m) (fun a => if p a then x a else 0) =
        ((k : Nat) : Rat)⁻¹ * ratListSum (List.finRange k) (fun i =>
          ratListSum (List.finRange D.m) (fun a => if p a then charVec (B i) a else 0)) := fun p => by
      rw [ratListSum_swap, ratListSum_mul_left]
      exact ratListSum_congr fun a _ => by cases p a <;> simp [hx a, h0_rat, Rat.mul_zero]
    refine ⟨fun a => ?_, fun a => ?_, fun v => ?_, fun S hneS => ?_⟩
    · rw [hx a]; exact Rat.mul_nonneg hinv_nn
        (by rw [← h0_rat]; exact ratListSum_le_ratListSum fun i _ => (hpf i).x_nonneg a)
    · rw [hx a]; exact hscale_le (by rw [← hconst_rat 1]; exact ratListSum_le_ratListSum fun i _ => (hpf i).x_le_one a)
    · rw [hscale_pred]; exact hscale_le
        (by rw [← hconst_rat (b v : Rat)]; exact ratListSum_le_ratListSum fun i _ => (hpf i).in_bound v)
    · rw [hscale_pred]; exact hscale_le (by
        rw [← hconst_rat (((capSum b (memMask S) : Nat) : Rat) - 1)]
        exact ratListSum_le_ratListSum fun i _ => (hpf i).sp_bound S hneS)

end PNP.KakimuraKT18
