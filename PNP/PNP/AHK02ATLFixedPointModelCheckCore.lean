/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AHK02ConcurrentGameStructCore
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Find
import Mathlib.Order.FixedPoints

/-!
# ATL Fixed-Point Characterization, Memoryless Adequacy, Symbolic Model Checking, and Bisimulation

This module proves the core fixed-point, determinacy-of-memory, symbolic model-checking, and
invariance theorems of Alternating-Time Temporal Logic (`ATL`) from Rajeev Alur, Thomas A.
Henzinger, and Orna Kupferman, *"Alternating-time temporal logic"*, *Journal of the ACM*
**49**(5):672–713 (September 2002, `doi:10.1145/585265.585270`; preliminary version FOCS 1997).

## Main Results

1. **Flagship Theorem 1 — Memoryless (Positional) Strategy Adequacy & Exact Fixed-Point
   Characterization (`ahk02_positional_adequacy_and_fixedpoint`):**
   - `⟦⟪A⟫○ φ⟧ = Pre(A, ⟦φ⟧) = posNext S A ⟦φ⟧ = stratNext S A ⟦φ⟧`.
   - `⟦⟪A⟫□ φ⟧ = gfp (fun Z => ⟦φ⟧ ∩ Pre(A, Z)) = posBox S A ⟦φ⟧ = stratBox S A ⟦φ⟧`.
   - `⟦⟪A⟫(φ U ψ)⟧ = lfp (fun Z => ⟦ψ⟧ ∪ (⟦φ⟧ ∩ Pre(A, Z))) = posUntil S A ⟦φ⟧ ⟦ψ⟧
     = stratUntil S A ⟦φ⟧ ⟦ψ⟧`.
   - Because each state has finitely many joint moves (`enumJointMoves`), `untilOp` is
     ω-continuous even over arbitrary (possibly infinite) state spaces `Q`, yielding uniform
     memoryless winning strategies via Kleene rank minimization without assuming `Fintype Q`.
2. **Finite-State Kleene Convergence & Executable Symbolic `ATL` Model Checker (`decideATLSat`):**
   - Over any finite state space `[Fintype Q]`, ascending and descending Kleene iterations of any
     monotone operator on `Set Q` stabilize in at most `Fintype.card Q` steps
     (`kleeneLfp_card_eq_lfp`, `kleeneGfp_card_eq_gfp`).
   - `evalATLFinset` computes exact satisfaction sets bottom-up over `Finset Q` using `preFinset`
     and `Fintype.card Q` Kleene steps per temporal modality, giving a completely executable
     polynomial-time symbolic model checker `decideATLSat S q φ : Bool` proved sound and complete
     (`decideATLSat_iff_atlSat : decideATLSat S q φ = true ↔ atlSat S q φ`).
3. **Alternating Bisimulation Invariance (`altBisim_atl_invariance`):**
   - Defines full alternating bisimulation `IsAltBisim S₁ S₂ R` across all coalitions `A` and
     proves via Knaster–Tarski fixed-point transfer that alternatingly bisimilar states satisfy
     the exact same `ATL` formulas (for arbitrary state spaces `Q₁, Q₂`).

## Prior Art & Attribution

- Fixed-point characterizations, symbolic `ATL` model checking, memoryless adequacy for `ATL`
  safety/reachability objectives, and alternating bisimulation invariance are due to Alur,
  Henzinger, and Kupferman (FOCS 1997; JACM 2002, `doi:10.1145/585265.585270`), building on
  `CTL` model checking (Clarke, Emerson, and Sistla, 1986).
- Related multi-agent temporal and game-logic mechanizations exist in Coq, Isabelle/HOL, and Lean
  (using Knaster–Tarski fixed points from Mathlib's `OrderHom.lfp`/`OrderHom.gfp`); this module
  pairs an assumption-minimal semantic proof with a kernel-computable `Finset`-based model checker.
-/

namespace PNP.AHK02ATLFixedPointModelCheckCore

open PNP.AHK02ConcurrentGameStructCore

/-! ## Section 1: Monotone Fixed-Point Operators for `⟪A⟫□` and `⟪A⟫(_ U _)` -/

/-- Monotone fixed-point operator `Z ↦ X ∩ Pre(A, Z)` whose greatest fixed point characterizes
`⟪A⟫□ X`. -/
def boxOp {k : ℕ} {Q AP : Type} (S : CGS k Q AP) (A : Finset (Fin k)) (X : Set Q) :
    Set Q →o Set Q where
  toFun Z := X ∩ Pre S A Z
  monotone' _ _ h := Set.inter_subset_inter_right X (pre_mono S A h)

/-- Monotone fixed-point operator `Z ↦ Y ∪ (X ∩ Pre(A, Z))` whose least fixed point characterizes
`⟪A⟫(X U Y)`. -/
def untilOp {k : ℕ} {Q AP : Type} (S : CGS k Q AP) (A : Finset (Fin k)) (X Y : Set Q) :
    Set Q →o Set Q where
  toFun Z := Y ∪ (X ∩ Pre S A Z)
  monotone' _ _ h := Set.union_subset_union_right Y (Set.inter_subset_inter_right X (pre_mono S A h))

/-- Ascending Kleene iterate `op^[n] ∅` starting from bottom `∅`. -/
def kleeneLfp {Q : Type} (op : Set Q →o Set Q) : ℕ → Set Q
  | 0 => ∅
  | n + 1 => op (kleeneLfp op n)

/-- Descending Kleene iterate `op^[n] Set.univ` starting from top `Set.univ`. -/
def kleeneGfp {Q : Type} (op : Set Q →o Set Q) : ℕ → Set Q
  | 0 => Set.univ
  | n + 1 => op (kleeneGfp op n)

/-- Ascending Kleene iterates are monotone one step at a time. -/
theorem kleeneLfp_step_subset {Q : Type} (op : Set Q →o Set Q) :
    ∀ n : ℕ, kleeneLfp op n ⊆ kleeneLfp op (n + 1)
  | 0 => Set.empty_subset _
  | n + 1 => op.monotone (kleeneLfp_step_subset op n)

/-- Ascending Kleene iterates are monotone in the step index. -/
theorem kleeneLfp_mono {Q : Type} (op : Set Q →o Set Q) {m n : ℕ} (hmn : m ≤ n) :
    kleeneLfp op m ⊆ kleeneLfp op n := by
  induction hmn with
  | refl => exact Set.Subset.rfl
  | step _ ih => exact ih.trans (kleeneLfp_step_subset op _)

/-- Every ascending Kleene iterate is contained in `op.lfp`. -/
theorem kleeneLfp_subset_lfp {Q : Type} (op : Set Q →o Set Q) :
    ∀ n : ℕ, kleeneLfp op n ⊆ op.lfp
  | 0 => Set.empty_subset _
  | n + 1 =>
      calc
        op (kleeneLfp op n) ⊆ op op.lfp := op.monotone (kleeneLfp_subset_lfp op n)
        _ = op.lfp := op.map_lfp

/-- Descending Kleene iterates are antitone one step at a time. -/
theorem kleeneGfp_step_subset {Q : Type} (op : Set Q →o Set Q) :
    ∀ n : ℕ, kleeneGfp op (n + 1) ⊆ kleeneGfp op n
  | 0 => Set.subset_univ _
  | n + 1 => op.monotone (kleeneGfp_step_subset op n)

/-- Descending Kleene iterates are antitone in the step index. -/
theorem kleeneGfp_anti {Q : Type} (op : Set Q →o Set Q) {m n : ℕ} (hmn : m ≤ n) :
    kleeneGfp op n ⊆ kleeneGfp op m := by
  induction hmn with
  | refl => exact Set.Subset.rfl
  | step _ ih => exact (kleeneGfp_step_subset op _).trans ih

/-- Every descending Kleene iterate contains `op.gfp`. -/
theorem gfp_subset_kleeneGfp {Q : Type} (op : Set Q →o Set Q) :
    ∀ n : ℕ, op.gfp ⊆ kleeneGfp op n
  | 0 => Set.subset_univ _
  | n + 1 =>
      calc
        op.gfp = op op.gfp := op.map_gfp.symm
        _ ⊆ op (kleeneGfp op n) := op.monotone (gfp_subset_kleeneGfp op n)

/-! ## Section 2: Next (`⟪A⟫○`) Characterization & Positional Adequacy -/

/-- Every state in `Pre(A, X)` admits a positional strategy enforcing `X` at step `1`. -/
theorem pre_subset_posNext {k : ℕ} {Q AP : Type} (S : CGS k Q AP)
    (A : Finset (Fin k)) (X : Set Q) :
    Pre S A X ⊆ posNext S A X := by
  classical
  intro q ⟨mA, hmA⟩
  let f : PosStrat S A := fun s =>
    if hs : s = q then hs ▸ mA else S.defaultCoalMove A s
  refine ⟨f, fun ρ hρ => ?_⟩
  obtain ⟨m, hm, hstep⟩ := isOutcome_posStrat_step hρ 0
  have hρ0 : ρ 0 = q := hρ.1
  rw [hstep]
  have hm' : Extends S A q mA (hρ0 ▸ m) := by
    subst hρ0
    simpa [f] using hm
  have hmem := hmA (hρ0 ▸ m) hm'
  subst hρ0
  exact hmem

/-- Every state with a memoryful `Next` strategy lies in `Pre(A, X)`. -/
theorem stratNext_subset_pre {k : ℕ} {Q AP : Type} (S : CGS k Q AP)
    (A : Finset (Fin k)) (X : Set Q) :
    stratNext S A X ⊆ Pre S A X := by
  intro q ⟨F, hF⟩
  refine ⟨F ([], q), fun m hm => ?_⟩
  obtain ⟨ρ, hρ, hρ1⟩ := exists_outcome_with_first_move S q F m hm
  rw [← hρ1]
  exact hF ρ hρ

/-- Memoryful strategic `Next` coincides with `Pre(A, X)`. -/
theorem stratNext_eq_pre {k : ℕ} {Q AP : Type} (S : CGS k Q AP)
    (A : Finset (Fin k)) (X : Set Q) :
    stratNext S A X = Pre S A X :=
  Set.Subset.antisymm (stratNext_subset_pre S A X)
    ((pre_subset_posNext S A X).trans (posNext_subset_stratNext S A X))

/-- Positional strategic `Next` coincides with `Pre(A, X)` and memoryful `stratNext`. -/
theorem posNext_eq_pre {k : ℕ} {Q AP : Type} (S : CGS k Q AP)
    (A : Finset (Fin k)) (X : Set Q) :
    posNext S A X = Pre S A X :=
  Set.Subset.antisymm ((posNext_subset_stratNext S A X).trans (stratNext_subset_pre S A X))
    (pre_subset_posNext S A X)

/-- Formula-level characterization: `S, q ⊨ ⟪A⟫○ φ` iff `q ∈ Pre(A, ⟦φ⟧)`. -/
theorem atlSat_coopNext_iff_pre {k : ℕ} {Q AP : Type} (S : CGS k Q AP)
    (A : Finset (Fin k)) (φ : ATLFormula k AP) (q : Q) :
    atlSat S q (.coopNext A φ) ↔ q ∈ Pre S A (atlSem S φ) := by
  change q ∈ stratNext S A (atlSem S φ) ↔ _
  rw [stratNext_eq_pre]

/-! ## Section 3: Always (`⟪A⟫□`) Fixed-Point Characterization & Positional Adequacy -/

/-- Uniform positional winning strategy on `(boxOp S A X).gfp`: every state in the greatest fixed
point admits a single shared positional strategy keeping all outcomes inside `X` forever. -/
theorem gfp_boxOp_subset_posBox {k : ℕ} {Q AP : Type} (S : CGS k Q AP)
    (A : Finset (Fin k)) (X : Set Q) :
    (boxOp S A X).gfp ⊆ posBox S A X := by
  classical
  let W : Set Q := (boxOp S A X).gfp
  have hW : W = X ∩ Pre S A W := (boxOp S A X).map_gfp.symm
  have hPre : ∀ s ∈ W, ∃ mA : CoalMove S A s,
      ∀ m : JointMove S s, Extends S A s mA m → S.trans s m ∈ W := by
    intro s hs
    have hs' : s ∈ X ∩ Pre S A W := hW ▸ hs
    exact hs'.2
  let f : PosStrat S A := fun s =>
    if hs : s ∈ W then Classical.choose (hPre s hs) else S.defaultCoalMove A s
  intro q hq
  refine ⟨f, fun ρ hρ => ?_⟩
  have hstay : ∀ i : ℕ, ρ i ∈ W := by
    intro i
    induction i with
    | zero => simpa [hρ.1] using hq
    | succ i ih =>
        obtain ⟨m, hm, hstep⟩ := isOutcome_posStrat_step hρ i
        rw [hstep]
        have hm' : Extends S A (ρ i) (Classical.choose (hPre (ρ i) ih)) m := by
          simpa [f, ih] using hm
        exact Classical.choose_spec (hPre (ρ i) ih) m hm'
  intro i
  have hi : ρ i ∈ X ∩ Pre S A W := hW ▸ hstay i
  exact hi.1

/-- Coinduction: every state with a memoryful `Box` strategy lies in `(boxOp S A X).gfp`. -/
theorem stratBox_subset_gfp_boxOp {k : ℕ} {Q AP : Type} (S : CGS k Q AP)
    (A : Finset (Fin k)) (X : Set Q) :
    stratBox S A X ⊆ (boxOp S A X).gfp := by
  apply OrderHom.le_gfp
  intro q ⟨F, hF⟩
  constructor
  · obtain ⟨ρ, hρ⟩ := outcomes_nonempty S q F
    simpa [hρ.1] using hF ρ hρ 0
  · refine ⟨F ([], q), fun m hm => ?_⟩
    refine ⟨shiftStrat F q, fun ρ' hρ' i => ?_⟩
    have hpre := prependPath_mem_outcomes hm hρ'
    simpa [prependPath] using hF (prependPath q ρ') hpre (i + 1)

/-- Exact greatest-fixed-point characterization of memoryful `⟪A⟫□`. -/
theorem stratBox_eq_gfp {k : ℕ} {Q AP : Type} (S : CGS k Q AP)
    (A : Finset (Fin k)) (X : Set Q) :
    stratBox S A X = (boxOp S A X).gfp :=
  Set.Subset.antisymm (stratBox_subset_gfp_boxOp S A X)
    ((gfp_boxOp_subset_posBox S A X).trans (posBox_subset_stratBox S A X))

/-- Positional adequacy for `⟪A⟫□`: memoryless strategies are as strong as memoryful ones. -/
theorem posBox_eq_stratBox {k : ℕ} {Q AP : Type} (S : CGS k Q AP)
    (A : Finset (Fin k)) (X : Set Q) :
    posBox S A X = stratBox S A X :=
  Set.Subset.antisymm (posBox_subset_stratBox S A X)
    ((stratBox_subset_gfp_boxOp S A X).trans (gfp_boxOp_subset_posBox S A X))

/-- Formula-level characterization: `S, q ⊨ ⟪A⟫□ φ` iff `q ∈ (boxOp S A ⟦φ⟧).gfp`. -/
theorem atlSat_coopBox_iff_gfp {k : ℕ} {Q AP : Type} (S : CGS k Q AP)
    (A : Finset (Fin k)) (φ : ATLFormula k AP) (q : Q) :
    atlSat S q (.coopBox A φ) ↔ q ∈ (boxOp S A (atlSem S φ)).gfp := by
  change q ∈ stratBox S A (atlSem S φ) ↔ _
  rw [stratBox_eq_gfp]

/-! ## Section 4: Until (`⟪A⟫(φ U ψ)`) Fixed-Point Characterization & Positional Adequacy -/

/-- Helper: given a finite list `L` and a monotone family of predicates `P : ℕ → α → Prop`, if
every element of `L` satisfies `P n a` for some `n`, then one uniform bound `N` works for all
elements of `L`. -/
private theorem exists_uniform_nat_bound {α : Type} (P : ℕ → α → Prop)
    (hmono : ∀ {m n a}, m ≤ n → P m a → P n a) :
    ∀ (L : List α), (∀ a ∈ L, ∃ n, P n a) → ∃ N, ∀ a ∈ L, P N a
  | [], _ => ⟨0, fun _ h => by cases h⟩
  | a :: L, h => by
      obtain ⟨n₀, hn₀⟩ := h a (List.mem_cons_self ..)
      obtain ⟨n₁, hn₁⟩ := exists_uniform_nat_bound P hmono L
        (fun b hb => h b (List.mem_cons_of_mem a hb))
      refine ⟨max n₀ n₁, fun b hb => ?_⟩
      rcases List.mem_cons.mp hb with rfl | hb
      · exact hmono (le_max_left _ _) hn₀
      · exact hmono (le_max_right _ _) (hn₁ b hb)

/-- Because each state has only finitely many joint moves (`enumJointMoves`), `untilOp` is
ω-continuous: its least fixed point equals the countable union of its ascending Kleene iterates
(even over infinite state spaces `Q`). -/
theorem lfp_untilOp_eq_iUnion_kleene {k : ℕ} {Q AP : Type} (S : CGS k Q AP)
    (A : Finset (Fin k)) (X Y : Set Q) :
    (untilOp S A X Y).lfp = ⋃ n : ℕ, kleeneLfp (untilOp S A X Y) n := by
  apply Set.Subset.antisymm
  · apply OrderHom.lfp_le
    intro q hq
    rcases hq with hY | ⟨hX, mA, hmA⟩
    · refine Set.mem_iUnion.mpr ⟨1, ?_⟩
      exact Or.inl hY
    · have hlist : ∀ m ∈ enumJointMoves S q,
          ∃ n : ℕ, Extends S A q mA m → S.trans q m ∈ kleeneLfp (untilOp S A X Y) n := by
        intro m _
        by_cases hext : Extends S A q mA m
        · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hmA m hext)
          exact ⟨n, fun _ => hn⟩
        · exact ⟨0, fun h => absurd h hext⟩
      obtain ⟨N, hN⟩ := exists_uniform_nat_bound
        (fun n m => Extends S A q mA m → S.trans q m ∈ kleeneLfp (untilOp S A X Y) n)
        (fun hmn hm hext => kleeneLfp_mono (untilOp S A X Y) hmn (hm hext))
        (enumJointMoves S q) hlist
      refine Set.mem_iUnion.mpr ⟨N + 1, ?_⟩
      change q ∈ Y ∪ (X ∩ Pre S A (kleeneLfp (untilOp S A X Y) N))
      exact Or.inr ⟨hX, mA, fun m hext => hN m (mem_enumJointMoves S q m) hext⟩
  · exact Set.iUnion_subset (kleeneLfp_subset_lfp (untilOp S A X Y))

/-- Uniform positional winning strategy on `(untilOp S A X Y).lfp`: at each state `q ∈ lfp \ Y`,
pick a move strictly decreasing its minimal Kleene rank. -/
theorem lfp_untilOp_subset_posUntil {k : ℕ} {Q AP : Type} (S : CGS k Q AP)
    (A : Finset (Fin k)) (X Y : Set Q) :
    (untilOp S A X Y).lfp ⊆ posUntil S A X Y := by
  classical
  let op := untilOp S A X Y
  let L := op.lfp
  have hEq : L = ⋃ n : ℕ, kleeneLfp op n := lfp_untilOp_eq_iUnion_kleene S A X Y
  have hEx : ∀ s ∈ L, ∃ n : ℕ, s ∈ kleeneLfp op n := fun s hs =>
    Set.mem_iUnion.mp (hEq ▸ hs)
  have hStep : ∀ s (hs : s ∈ L), s ∉ Y →
      ∃ mA : CoalMove S A s,
        ∀ m : JointMove S s, Extends S A s mA m →
          S.trans s m ∈ kleeneLfp op (Nat.find (hEx s hs) - 1) := by
    intro s hs hsY
    have hmem : s ∈ kleeneLfp op (Nat.find (hEx s hs)) := Nat.find_spec (hEx s hs)
    cases hfind : Nat.find (hEx s hs) with
    | zero =>
        rw [hfind] at hmem
        exact False.elim hmem
    | succ r =>
        rw [hfind] at hmem
        change s ∈ Y ∪ (X ∩ Pre S A (kleeneLfp op r)) at hmem
        rcases hmem with hY' | ⟨_, hpre⟩
        · exact absurd hY' hsY
        · simpa [Pre, hfind] using hpre
  let f : PosStrat S A := fun s =>
    if hs : s ∈ L then
      if hsY : s ∈ Y then S.defaultCoalMove A s
      else Classical.choose (hStep s hs hsY)
    else S.defaultCoalMove A s
  have hInd : ∀ n : ℕ, ∀ s ∈ kleeneLfp op n,
      ∀ ρ ∈ Outcomes S s f.toStrat, ∃ j : ℕ, ρ j ∈ Y ∧ ∀ i < j, ρ i ∈ X := by
    intro n
    induction n with
    | zero =>
        intro s hs
        exact False.elim hs
    | succ r ih =>
        intro s hs ρ hρ
        by_cases hsY : s ∈ Y
        · refine ⟨0, ?_, fun i hi => by omega⟩
          simpa [hρ.1] using hsY
        · have hsL : s ∈ L := kleeneLfp_subset_lfp op (r + 1) hs
          have hle : Nat.find (hEx s hsL) ≤ r + 1 := Nat.find_min' (hEx s hsL) hs
          have hpos : 0 < Nat.find (hEx s hsL) := by
            by_contra h0
            have hz : Nat.find (hEx s hsL) = 0 := by omega
            have hm0 := Nat.find_spec (hEx s hsL)
            rw [hz] at hm0
            exact hm0
          have hsub_le : Nat.find (hEx s hsL) - 1 ≤ r := by omega
          have hsX : s ∈ X := by
            change s ∈ Y ∪ (X ∩ Pre S A (kleeneLfp op r)) at hs
            rcases hs with hY' | ⟨hX', _⟩
            · exact absurd hY' hsY
            · exact hX'
          obtain ⟨m, hm, hstep⟩ := isOutcome_posStrat_step hρ 0
          have hρ0 : ρ 0 = s := hρ.1
          have hm' : Extends S A s (Classical.choose (hStep s hsL hsY)) (hρ0 ▸ m) := by
            subst hρ0
            simpa [f, hsL, hsY] using hm
          have hnext_prev : S.trans s (hρ0 ▸ m) ∈ kleeneLfp op (Nat.find (hEx s hsL) - 1) :=
            Classical.choose_spec (hStep s hsL hsY) (hρ0 ▸ m) hm'
          have hnext_r : ρ 1 ∈ kleeneLfp op r := by
            have h1 : ρ 1 = S.trans s (hρ0 ▸ m) := by
              subst hρ0
              exact hstep
            rw [h1]
            exact kleeneLfp_mono op hsub_le hnext_prev
          let ρ' : ℕ → Q := fun i => ρ (i + 1)
          have hρ' : ρ' ∈ Outcomes S (ρ 1) f.toStrat := by
            refine ⟨rfl, fun i => ?_⟩
            obtain ⟨m', hm', hst'⟩ := isOutcome_posStrat_step hρ (i + 1)
            exact ⟨m', by simpa [PosStrat.toStrat, pathHistory_snd] using hm', hst'⟩
          obtain ⟨j', hj'Y, hj'X⟩ := ih (ρ 1) hnext_r ρ' hρ'
          refine ⟨j' + 1, hj'Y, fun i hi => ?_⟩
          cases i with
          | zero => simpa [hρ0] using hsX
          | succ i => exact hj'X i (Nat.succ_lt_succ_iff.mp hi)
  intro q hq
  obtain ⟨n, hn⟩ := hEx q hq
  exact ⟨f, fun ρ hρ => hInd n q hn ρ hρ⟩

/-- Soundness of the least fixed point for memoryful `⟪A⟫(X U Y)`: any state outside
`(untilOp S A X Y).lfp` admits a spoiler-built outcome path against any memoryful strategy `F`
that never enters `lfp` while remaining in `X`, preventing `Y` from ever being reached. -/
theorem stratUntil_subset_lfp_untilOp {k : ℕ} {Q AP : Type} (S : CGS k Q AP)
    (A : Finset (Fin k)) (X Y : Set Q) :
    stratUntil S A X Y ⊆ (untilOp S A X Y).lfp := by
  classical
  let op := untilOp S A X Y
  let L := op.lfp
  have hL : L = Y ∪ (X ∩ Pre S A L) := op.map_lfp.symm
  intro q ⟨F, hF⟩
  by_contra hqL
  have hEscape : ∀ (h : History Q), h.2 ∈ X → h.2 ∉ L →
      ∃ m : JointMove S h.2, Extends S A h.2 (F h) m ∧ S.trans h.2 m ∉ L := by
    intro h hX hnotL
    by_contra hall
    push Not at hall
    have hpre : h.2 ∈ Pre S A L := ⟨F h, hall⟩
    have hin : h.2 ∈ Y ∪ (X ∩ Pre S A L) := Or.inr ⟨hX, hpre⟩
    exact hnotL (hL ▸ hin)
  let opp : (h : History Q) → JointMove S h.2 := fun h =>
    if hcond : h.2 ∈ X ∧ h.2 ∉ L then
      Classical.choose (hEscape h hcond.1 hcond.2)
    else
      S.defaultMove h.2
  let ρ := runPath S F opp q
  have hρ : ρ ∈ Outcomes S q F := runPath_mem_outcomes S F opp q
  obtain ⟨j, hjY, hjX⟩ := hF ρ hρ
  have hAvoid : ∀ i ≤ j, ρ i ∉ L := by
    intro i hi
    induction i with
    | zero => exact hqL
    | succ i ih =>
        have hi_lt : i < j := Nat.lt_of_succ_le hi
        have hnotL_i : ρ i ∉ L := ih (Nat.le_of_lt hi_lt)
        have hX_i : ρ i ∈ X := hjX i hi_lt
        let h := pathHistory ρ i
        have hh2 : h.2 = ρ i := pathHistory_snd ρ i
        have hcond : h.2 ∈ X ∧ h.2 ∉ L := ⟨hh2 ▸ hX_i, hh2 ▸ hnotL_i⟩
        have hspec := Classical.choose_spec (hEscape h hcond.1 hcond.2)
        have hopp : opp h = Classical.choose (hEscape h hcond.1 hcond.2) := by
          simp [opp, hcond]
        have hcomb : combineMove (F h) (opp h) = Classical.choose (hEscape h hcond.1 hcond.2) := by
          rw [hopp]
          funext a
          simp only [combineMove]
          split_ifs with ha
          · exact (hspec.1 a ha).symm
          · rfl
        have hstep : ρ (i + 1) = S.trans h.2 (combineMove (F h) (opp h)) := by
          have hrun : pathHistory (runPath S F opp q) i = runHistory S F opp q i :=
            pathHistory_runPath S F opp q i
          change S.trans (runHistory S F opp q i).2
              (combineMove (F (runHistory S F opp q i)) (opp (runHistory S F opp q i))) =
            S.trans (pathHistory (runPath S F opp q) i).2
              (combineMove (F (pathHistory (runPath S F opp q) i))
                (opp (pathHistory (runPath S F opp q) i)))
          rw [hrun]
        rw [hstep, hcomb]
        exact hspec.2
  have hj_notL : ρ j ∉ L := hAvoid j (le_refl j)
  have hj_inL : ρ j ∈ L := hL ▸ (Or.inl hjY)
  exact hj_notL hj_inL

/-- Exact least-fixed-point characterization of memoryful `⟪A⟫(X U Y)`. -/
theorem stratUntil_eq_lfp {k : ℕ} {Q AP : Type} (S : CGS k Q AP)
    (A : Finset (Fin k)) (X Y : Set Q) :
    stratUntil S A X Y = (untilOp S A X Y).lfp :=
  Set.Subset.antisymm (stratUntil_subset_lfp_untilOp S A X Y)
    ((lfp_untilOp_subset_posUntil S A X Y).trans (posUntil_subset_stratUntil S A X Y))

/-- Positional adequacy for `⟪A⟫(X U Y)`: memoryless strategies are as strong as memoryful ones. -/
theorem posUntil_eq_stratUntil {k : ℕ} {Q AP : Type} (S : CGS k Q AP)
    (A : Finset (Fin k)) (X Y : Set Q) :
    posUntil S A X Y = stratUntil S A X Y :=
  Set.Subset.antisymm (posUntil_subset_stratUntil S A X Y)
    ((stratUntil_subset_lfp_untilOp S A X Y).trans (lfp_untilOp_subset_posUntil S A X Y))

/-- Formula-level characterization: `S, q ⊨ ⟪A⟫(φ U ψ)` iff `q ∈ (untilOp S A ⟦φ⟧ ⟦ψ⟧).lfp`. -/
theorem atlSat_coopUntil_iff_lfp {k : ℕ} {Q AP : Type} (S : CGS k Q AP)
    (A : Finset (Fin k)) (φ ψ : ATLFormula k AP) (q : Q) :
    atlSat S q (.coopUntil A φ ψ) ↔ q ∈ (untilOp S A (atlSem S φ) (atlSem S ψ)).lfp := by
  change q ∈ stratUntil S A (atlSem S φ) (atlSem S ψ) ↔ _
  rw [stratUntil_eq_lfp]

/-- **Flagship Theorem 1 (Alur–Henzinger–Kupferman 2002 — Memoryless Strategy Adequacy & Exact
Fixed-Point Characterization of `ATL`):**
Over every concurrent game structure `S`, all three `ATL` temporal modalities coincide with their
exact `Pre`-fixed points and satisfy memoryless/positional strategy equivalence:
1. `⟪A⟫○ φ` = `Pre(A, ⟦φ⟧)` = `posNext S A ⟦φ⟧`,
2. `⟪A⟫□ φ` = `gfp (fun Z => ⟦φ⟧ ∩ Pre(A, Z))` = `posBox S A ⟦φ⟧`,
3. `⟪A⟫(φ U ψ)` = `lfp (fun Z => ⟦ψ⟧ ∪ (⟦φ⟧ ∩ Pre(A, Z)))` = `posUntil S A ⟦φ⟧ ⟦ψ⟧`. -/
theorem ahk02_positional_adequacy_and_fixedpoint {k : ℕ} {Q AP : Type} (S : CGS k Q AP)
    (A : Finset (Fin k)) (φ ψ : ATLFormula k AP) :
    (atlSem S (.coopNext A φ) = Pre S A (atlSem S φ) ∧
     posNext S A (atlSem S φ) = stratNext S A (atlSem S φ)) ∧
    (atlSem S (.coopBox A φ) = (boxOp S A (atlSem S φ)).gfp ∧
     posBox S A (atlSem S φ) = stratBox S A (atlSem S φ)) ∧
    (atlSem S (.coopUntil A φ ψ) = (untilOp S A (atlSem S φ) (atlSem S ψ)).lfp ∧
     posUntil S A (atlSem S φ) (atlSem S ψ) = stratUntil S A (atlSem S φ) (atlSem S ψ)) :=
  ⟨⟨stratNext_eq_pre S A (atlSem S φ),
    (posNext_eq_pre S A (atlSem S φ)).trans (stratNext_eq_pre S A (atlSem S φ)).symm⟩,
   ⟨stratBox_eq_gfp S A (atlSem S φ), posBox_eq_stratBox S A (atlSem S φ)⟩,
   ⟨stratUntil_eq_lfp S A (atlSem S φ) (atlSem S ψ),
    posUntil_eq_stratUntil S A (atlSem S φ) (atlSem S ψ)⟩⟩

/-! ## Section 5: Finite-State Kleene Convergence (`≤ |Q|` Steps) & Executable `decideATLSat` -/

/-- Cardinality of a finite subset of `Q` strictly increases on proper inclusions. -/
private theorem finset_card_lt_of_ssubset {Q : Type} [Fintype Q] [DecidableEq Q]
    (s t : Set Q) [DecidablePred (· ∈ s)] [DecidablePred (· ∈ t)]
    (hsub : s ⊆ t) (hne : s ≠ t) :
    (Finset.univ.filter (· ∈ s)).card < (Finset.univ.filter (· ∈ t)).card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun q hq => ?_, fun heq => hne ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    exact hsub hq
  · ext q
    have hq := Finset.ext_iff.mp heq q
    simpa [Finset.mem_filter] using hq

/-- Over a finite state space `Q`, ascending Kleene iteration stabilizes within `Fintype.card Q`
steps and equals `op.lfp`. -/
theorem kleeneLfp_card_eq_lfp {Q : Type} [Fintype Q] (op : Set Q →o Set Q) :
    kleeneLfp op (Fintype.card Q) = op.lfp := by
  classical
  have hstab : ∃ n ≤ Fintype.card Q, kleeneLfp op (n + 1) = kleeneLfp op n := by
    by_contra hall
    push Not at hall
    have hgrow : ∀ k ≤ Fintype.card Q + 1,
        k ≤ (Finset.univ.filter (· ∈ kleeneLfp op k)).card := by
      intro k
      induction k with
      | zero => intro _; exact Nat.zero_le _
      | succ k ih =>
          intro hk
          have hk' : k ≤ Fintype.card Q := Nat.le_of_succ_le_succ hk
          have hlt := finset_card_lt_of_ssubset (kleeneLfp op k) (kleeneLfp op (k + 1))
            (kleeneLfp_step_subset op k) (Ne.symm (hall k hk'))
          have hle := ih (Nat.le_succ_of_le hk')
          omega
    have hbig := hgrow (Fintype.card Q + 1) (le_refl _)
    have hbound : (Finset.univ.filter (· ∈ kleeneLfp op (Fintype.card Q + 1))).card ≤
        Fintype.card Q := by
      simpa [Finset.card_univ] using
        Finset.card_filter_le (Finset.univ : Finset Q) (· ∈ kleeneLfp op (Fintype.card Q + 1))
    omega
  obtain ⟨n, hn, hfix⟩ := hstab
  apply Set.Subset.antisymm (kleeneLfp_subset_lfp op (Fintype.card Q))
  have hlfp_le : op.lfp ⊆ kleeneLfp op n := by
    apply OrderHom.lfp_le
    change kleeneLfp op (n + 1) ⊆ kleeneLfp op n
    rw [hfix]
  exact hlfp_le.trans (kleeneLfp_mono op hn)

/-- Over a finite state space `Q`, descending Kleene iteration stabilizes within `Fintype.card Q`
steps and equals `op.gfp`. -/
theorem kleeneGfp_card_eq_gfp {Q : Type} [Fintype Q] (op : Set Q →o Set Q) :
    kleeneGfp op (Fintype.card Q) = op.gfp := by
  classical
  have hstab : ∃ n ≤ Fintype.card Q, kleeneGfp op (n + 1) = kleeneGfp op n := by
    by_contra hall
    push Not at hall
    have hshrink : ∀ k ≤ Fintype.card Q + 1,
        (Finset.univ.filter (· ∈ kleeneGfp op k)).card + k ≤ Fintype.card Q := by
      intro k
      induction k with
      | zero =>
          intro _
          simpa [Finset.card_univ] using
            Finset.card_filter_le (Finset.univ : Finset Q) (· ∈ kleeneGfp op 0)
      | succ k ih =>
          intro hk
          have hk' : k ≤ Fintype.card Q := Nat.le_of_succ_le_succ hk
          have hlt := finset_card_lt_of_ssubset (kleeneGfp op (k + 1)) (kleeneGfp op k)
            (kleeneGfp_step_subset op k) (hall k hk')
          have hle := ih (Nat.le_succ_of_le hk')
          omega
    have hsmall := hshrink (Fintype.card Q + 1) (le_refl _)
    omega
  obtain ⟨n, hn, hfix⟩ := hstab
  apply Set.Subset.antisymm _ (gfp_subset_kleeneGfp op (Fintype.card Q))
  have hle_gfp : kleeneGfp op n ⊆ op.gfp := by
    apply OrderHom.le_gfp
    change kleeneGfp op n ⊆ kleeneGfp op (n + 1)
    rw [hfix]
  exact (kleeneGfp_anti op hn).trans hle_gfp

/-- Executable `Finset`-level enforceable predecessor operator `Pre(A, X)`. -/
def preFinset {k : ℕ} {Q AP : Type} [Fintype Q] [DecidableEq Q]
    (S : CGS k Q AP) (A : Finset (Fin k)) (X : Finset Q) : Finset Q :=
  Finset.univ.filter fun q => preBool S A (fun s => decide (s ∈ X)) q

/-- Coercing `preFinset S A X` to `Set Q` yields exact `Pre S A (X : Set Q)`. -/
theorem coe_preFinset {k : ℕ} {Q AP : Type} [Fintype Q] [DecidableEq Q]
    (S : CGS k Q AP) (A : Finset (Fin k)) (X : Finset Q) :
    (preFinset S A X : Set Q) = Pre S A (X : Set Q) := by
  ext q
  simp only [preFinset, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
    preBool_eq_true_iff]
  have hset : { s : Q | decide (s ∈ X) = true } = (X : Set Q) := by
    ext s
    simp
  rw [hset]

/-- Executable bottom-up symbolic `ATL` model checker returning the exact `Finset Q` of states
satisfying `φ`, running at most `Fintype.card Q` Kleene iterations per `□`/`U` modality. -/
def evalATLFinset {k : ℕ} {Q AP : Type} [Fintype Q] [DecidableEq Q]
    (S : CGS k Q AP) : ATLFormula k AP → Finset Q
  | .atom p => Finset.univ.filter fun q => S.lab q p
  | .tt => Finset.univ
  | .not φ => Finset.univ \ evalATLFinset S φ
  | .and φ ψ => evalATLFinset S φ ∩ evalATLFinset S ψ
  | .coopNext A φ => preFinset S A (evalATLFinset S φ)
  | .coopBox A φ =>
      let X := evalATLFinset S φ
      (fun Z => X ∩ preFinset S A Z)^[Fintype.card Q] Finset.univ
  | .coopUntil A φ ψ =>
      let X := evalATLFinset S φ
      let Y := evalATLFinset S ψ
      (fun Z => Y ∪ (X ∩ preFinset S A Z))^[Fintype.card Q] ∅

/-- Executable polynomial-time symbolic `ATL` model checker deciding whether `S, q ⊨ φ`. -/
def decideATLSat {k : ℕ} {Q AP : Type} [Fintype Q] [DecidableEq Q]
    (S : CGS k Q AP) (q : Q) (φ : ATLFormula k AP) : Bool :=
  decide (q ∈ evalATLFinset S φ)

/-- Coercion lemma for iterated `boxOp` on `Finset Q`. -/
private theorem coe_iterate_boxFinset {k : ℕ} {Q AP : Type} [Fintype Q] [DecidableEq Q]
    (S : CGS k Q AP) (A : Finset (Fin k)) (X : Finset Q) :
    ∀ n : ℕ, (((fun Z => X ∩ preFinset S A Z)^[n] Finset.univ : Finset Q) : Set Q) =
      kleeneGfp (boxOp S A (X : Set Q)) n
  | 0 => by simp [kleeneGfp]
  | n + 1 => by
      simp only [Function.iterate_succ_apply', Finset.coe_inter, coe_preFinset,
        coe_iterate_boxFinset S A X n, kleeneGfp]
      rfl

/-- Coercion lemma for iterated `untilOp` on `Finset Q`. -/
private theorem coe_iterate_untilFinset {k : ℕ} {Q AP : Type} [Fintype Q] [DecidableEq Q]
    (S : CGS k Q AP) (A : Finset (Fin k)) (X Y : Finset Q) :
    ∀ n : ℕ, (((fun Z => Y ∪ (X ∩ preFinset S A Z))^[n] ∅ : Finset Q) : Set Q) =
      kleeneLfp (untilOp S A (X : Set Q) (Y : Set Q)) n
  | 0 => by simp [kleeneLfp]
  | n + 1 => by
      simp only [Function.iterate_succ_apply', Finset.coe_union, Finset.coe_inter, coe_preFinset,
        coe_iterate_untilFinset S A X Y n, kleeneLfp]
      rfl

/-- Exact set-level soundness and completeness of `evalATLFinset`: its output equals `atlSem S φ`. -/
theorem coe_evalATLFinset {k : ℕ} {Q AP : Type} [Fintype Q] [DecidableEq Q]
    (S : CGS k Q AP) :
    ∀ φ : ATLFormula k AP, (evalATLFinset S φ : Set Q) = atlSem S φ
  | .atom p => by
      ext q
      simp [evalATLFinset, atlSem, atlSat]
  | .tt => by
      ext q
      simp [evalATLFinset, atlSem, atlSat]
  | .not φ => by
      ext q
      have ih := coe_evalATLFinset S φ
      simp only [evalATLFinset, Finset.coe_sdiff, Finset.coe_univ, Set.mem_sdiff, Set.mem_univ,
        true_and, ih, atlSem, Set.mem_ofPred_eq, atlSat]
  | .and φ ψ => by
      ext q
      have ih₁ := coe_evalATLFinset S φ
      have ih₂ := coe_evalATLFinset S ψ
      simp only [evalATLFinset, Finset.coe_inter, ih₁, ih₂, Set.mem_inter_iff, atlSem,
        Set.mem_ofPred_eq, atlSat]
  | .coopNext A φ => by
      simp only [evalATLFinset, coe_preFinset, coe_evalATLFinset S φ]
      exact (stratNext_eq_pre S A (atlSem S φ)).symm
  | .coopBox A φ => by
      simp only [evalATLFinset, coe_iterate_boxFinset, coe_evalATLFinset S φ,
        kleeneGfp_card_eq_gfp]
      exact (stratBox_eq_gfp S A (atlSem S φ)).symm
  | .coopUntil A φ ψ => by
      simp only [evalATLFinset, coe_iterate_untilFinset, coe_evalATLFinset S φ,
        coe_evalATLFinset S ψ, kleeneLfp_card_eq_lfp]
      exact (stratUntil_eq_lfp S A (atlSem S φ) (atlSem S ψ)).symm

/-- **Exact Soundness and Completeness of Symbolic `ATL` Model Checking (AHK 2002, Section 5):**
The executable Kleene-iteration model checker `decideATLSat S q φ` returns `true` if and only if
`atlSat S q φ` holds under full memoryful strategy semantics. -/
theorem decideATLSat_iff_atlSat {k : ℕ} {Q AP : Type} [Fintype Q] [DecidableEq Q]
    (S : CGS k Q AP) (q : Q) (φ : ATLFormula k AP) :
    decideATLSat S q φ = true ↔ atlSat S q φ := by
  simp only [decideATLSat, decide_eq_true_eq]
  have h := Set.ext_iff.mp (coe_evalATLFinset S φ) q
  simpa [atlSem] using h

/-! ## Section 6: Alternating Bisimulation Invariance of `ATL` -/

/-- A relation `R : Q₁ → Q₂ → Prop` is an **Alternating Bisimulation** between two `k`-agent
concurrent game structures `S₁` and `S₂` (AHK 2002, Section 6) if related states agree on all
atomic propositions and mutually simulate every coalition `A`'s one-step strategic capabilities. -/
structure IsAltBisim {k : ℕ} {Q₁ Q₂ AP : Type}
    (S₁ : CGS k Q₁ AP) (S₂ : CGS k Q₂ AP) (R : Q₁ → Q₂ → Prop) : Prop where
  -- Related states satisfy the exact same atomic propositions.
  lab_eq : ∀ q₁ q₂, R q₁ q₂ → ∀ p : AP, S₁.lab q₁ p = S₂.lab q₂ p
  -- Forward alternating simulation for every coalition `A`.
  forth : ∀ q₁ q₂, R q₁ q₂ → ∀ (A : Finset (Fin k)) (mA₁ : CoalMove S₁ A q₁),
    ∃ mA₂ : CoalMove S₂ A q₂, ∀ m₂ : JointMove S₂ q₂, Extends S₂ A q₂ mA₂ m₂ →
      ∃ m₁ : JointMove S₁ q₁, Extends S₁ A q₁ mA₁ m₁ ∧ R (S₁.trans q₁ m₁) (S₂.trans q₂ m₂)
  -- Backward alternating simulation for every coalition `A`.
  back : ∀ q₁ q₂, R q₁ q₂ → ∀ (A : Finset (Fin k)) (mA₂ : CoalMove S₂ A q₂),
    ∃ mA₁ : CoalMove S₁ A q₁, ∀ m₁ : JointMove S₁ q₁, Extends S₁ A q₁ mA₁ m₁ →
      ∃ m₂ : JointMove S₂ q₂, Extends S₂ A q₂ mA₂ m₂ ∧ R (S₁.trans q₁ m₁) (S₂.trans q₂ m₂)

/-- The identity relation is an alternating bisimulation on any `CGS`. -/
theorem isAltBisim_refl {k : ℕ} {Q AP : Type} (S : CGS k Q AP) :
    IsAltBisim S S Eq where
  lab_eq _ _ h _ := by subst h; rfl
  forth _ _ h _ mA := by subst h; exact ⟨mA, fun m hm => ⟨m, hm, rfl⟩⟩
  back _ _ h _ mA := by subst h; exact ⟨mA, fun m hm => ⟨m, hm, rfl⟩⟩

/-- Alternating bisimulation is symmetric: flipping `R` yields an alternating bisimulation from
`S₂` to `S₁`. -/
theorem isAltBisim_symm {k : ℕ} {Q₁ Q₂ AP : Type}
    {S₁ : CGS k Q₁ AP} {S₂ : CGS k Q₂ AP} {R : Q₁ → Q₂ → Prop}
    (hR : IsAltBisim S₁ S₂ R) :
    IsAltBisim S₂ S₁ (fun q₂ q₁ => R q₁ q₂) where
  lab_eq q₂ q₁ h p := (hR.lab_eq q₁ q₂ h p).symm
  forth q₂ q₁ h A mA₂ := hR.back q₁ q₂ h A mA₂
  back q₂ q₁ h A mA₁ := hR.forth q₁ q₂ h A mA₁

/-- Two state sets `X₁ ⊆ Q₁` and `X₂ ⊆ Q₂` match across `R` when `R`-related states agree on
membership. -/
def RelMatches {Q₁ Q₂ : Type} (R : Q₁ → Q₂ → Prop) (X₁ : Set Q₁) (X₂ : Set Q₂) : Prop :=
  ∀ q₁ q₂, R q₁ q₂ → (q₁ ∈ X₁ ↔ q₂ ∈ X₂)

/-- Alternating bisimulation preserves `Pre(A, ·)` in the forward direction. -/
theorem altBisim_pre_forth {k : ℕ} {Q₁ Q₂ AP : Type}
    {S₁ : CGS k Q₁ AP} {S₂ : CGS k Q₂ AP} {R : Q₁ → Q₂ → Prop}
    (hR : IsAltBisim S₁ S₂ R) (A : Finset (Fin k))
    {X₁ : Set Q₁} {X₂ : Set Q₂}
    (hX : ∀ q₁ q₂, R q₁ q₂ → q₁ ∈ X₁ → q₂ ∈ X₂)
    {q₁ : Q₁} {q₂ : Q₂} (hq : R q₁ q₂) (hpre : q₁ ∈ Pre S₁ A X₁) :
    q₂ ∈ Pre S₂ A X₂ := by
  obtain ⟨mA₁, hmA₁⟩ := hpre
  obtain ⟨mA₂, hmA₂⟩ := hR.forth q₁ q₂ hq A mA₁
  refine ⟨mA₂, fun m₂ hm₂ => ?_⟩
  obtain ⟨m₁, hm₁, hrel⟩ := hmA₂ m₂ hm₂
  exact hX _ _ hrel (hmA₁ m₁ hm₁)

/-- Alternating bisimulation preserves `Pre(A, ·)` bidirectionally on `R`-matching sets. -/
theorem altBisim_preserves_pre {k : ℕ} {Q₁ Q₂ AP : Type}
    {S₁ : CGS k Q₁ AP} {S₂ : CGS k Q₂ AP} {R : Q₁ → Q₂ → Prop}
    (hR : IsAltBisim S₁ S₂ R) (A : Finset (Fin k))
    {X₁ : Set Q₁} {X₂ : Set Q₂} (hX : RelMatches R X₁ X₂) :
    RelMatches R (Pre S₁ A X₁) (Pre S₂ A X₂) := by
  intro q₁ q₂ hq
  exact ⟨altBisim_pre_forth hR A (fun a b h ha => (hX a b h).mp ha) hq,
    altBisim_pre_forth (isAltBisim_symm hR) A (fun b a h hb => (hX a b h).mpr hb) hq⟩

/-- Alternating bisimulation preserves `(boxOp S A X).gfp` in the forward direction via
Knaster–Tarski coinduction (valid for arbitrary state spaces `Q₁, Q₂`). -/
private theorem altBisim_boxOp_gfp_forth {k : ℕ} {Q₁ Q₂ AP : Type}
    {S₁ : CGS k Q₁ AP} {S₂ : CGS k Q₂ AP} {R : Q₁ → Q₂ → Prop}
    (hR : IsAltBisim S₁ S₂ R) (A : Finset (Fin k))
    {X₁ : Set Q₁} {X₂ : Set Q₂} (hX : RelMatches R X₁ X₂) :
    ∀ q₁ q₂, R q₁ q₂ → q₁ ∈ (boxOp S₁ A X₁).gfp → q₂ ∈ (boxOp S₂ A X₂).gfp := by
  let G₁ := (boxOp S₁ A X₁).gfp
  let img : Set Q₂ := { q₂ | ∃ q₁, R q₁ q₂ ∧ q₁ ∈ G₁ }
  have himg : img ⊆ (boxOp S₂ A X₂).gfp := by
    apply OrderHom.le_gfp
    rintro q₂ ⟨q₁, hq, hq₁⟩
    have hG₁ : G₁ = X₁ ∩ Pre S₁ A G₁ := (boxOp S₁ A X₁).map_gfp.symm
    have h1 : q₁ ∈ X₁ ∩ Pre S₁ A G₁ := hG₁ ▸ hq₁
    refine ⟨(hX q₁ q₂ hq).mp h1.1, ?_⟩
    exact altBisim_pre_forth hR A (X₁ := G₁) (X₂ := img) (fun a b hab ha => ⟨a, hab, ha⟩) hq h1.2
  intro q₁ q₂ hq hq₁
  exact himg ⟨q₁, hq, hq₁⟩

/-- Alternating bisimulation preserves `(untilOp S A X Y).lfp` in the forward direction via
Knaster–Tarski induction (valid for arbitrary state spaces `Q₁, Q₂`). -/
private theorem altBisim_untilOp_lfp_forth {k : ℕ} {Q₁ Q₂ AP : Type}
    {S₁ : CGS k Q₁ AP} {S₂ : CGS k Q₂ AP} {R : Q₁ → Q₂ → Prop}
    (hR : IsAltBisim S₁ S₂ R) (A : Finset (Fin k))
    {X₁ : Set Q₁} {X₂ : Set Q₂} (hX : RelMatches R X₁ X₂)
    {Y₁ : Set Q₁} {Y₂ : Set Q₂} (hY : RelMatches R Y₁ Y₂) :
    ∀ q₁ q₂, R q₁ q₂ → q₁ ∈ (untilOp S₁ A X₁ Y₁).lfp → q₂ ∈ (untilOp S₂ A X₂ Y₂).lfp := by
  let L₂ := (untilOp S₂ A X₂ Y₂).lfp
  let pull : Set Q₁ := { q₁ | ∀ q₂, R q₁ q₂ → q₂ ∈ L₂ }
  have hpull : (untilOp S₁ A X₁ Y₁).lfp ⊆ pull := by
    apply OrderHom.lfp_le
    intro q₁ hq₁ q₂ hq
    have h2 : L₂ = Y₂ ∪ (X₂ ∩ Pre S₂ A L₂) := (untilOp S₂ A X₂ Y₂).map_lfp.symm
    rw [h2]
    rcases hq₁ with hY₁ | ⟨hX₁, hpre₁⟩
    · exact Or.inl ((hY q₁ q₂ hq).mp hY₁)
    · refine Or.inr ⟨(hX q₁ q₂ hq).mp hX₁, ?_⟩
      exact altBisim_pre_forth hR A (X₁ := pull) (X₂ := L₂) (fun a b hab ha => ha b hab) hq hpre₁
  intro q₁ q₂ hq hq₁
  exact hpull hq₁ q₂ hq

/-- **Alternating Bisimulation Invariance of `ATL` (AHK 2002, Section 6):**
If `R` is an alternating bisimulation between `S₁` and `S₂` and `R q₁ q₂` holds, then `q₁` and
`q₂` satisfy the exact same `ATL` formulas. -/
theorem altBisim_atl_invariance {k : ℕ} {Q₁ Q₂ AP : Type}
    {S₁ : CGS k Q₁ AP} {S₂ : CGS k Q₂ AP} {R : Q₁ → Q₂ → Prop}
    (hR : IsAltBisim S₁ S₂ R) :
    ∀ (φ : ATLFormula k AP) {q₁ : Q₁} {q₂ : Q₂},
      R q₁ q₂ → (atlSat S₁ q₁ φ ↔ atlSat S₂ q₂ φ)
  | .atom p, q₁, q₂, hq => by
      simp [atlSat, hR.lab_eq q₁ q₂ hq p]
  | .tt, _, _, _ => Iff.rfl
  | .not φ, q₁, q₂, hq => by
      simp [atlSat, altBisim_atl_invariance hR φ hq]
  | .and φ ψ, q₁, q₂, hq => by
      simp [atlSat, altBisim_atl_invariance hR φ hq, altBisim_atl_invariance hR ψ hq]
  | .coopNext A φ, q₁, q₂, hq => by
      rw [atlSat_coopNext_iff_pre, atlSat_coopNext_iff_pre]
      exact altBisim_preserves_pre hR A
        (fun a b hab => altBisim_atl_invariance hR φ hab) q₁ q₂ hq
  | .coopBox A φ, q₁, q₂, hq => by
      rw [atlSat_coopBox_iff_gfp, atlSat_coopBox_iff_gfp]
      have hX : RelMatches R (atlSem S₁ φ) (atlSem S₂ φ) :=
        fun a b hab => altBisim_atl_invariance hR φ hab
      exact ⟨altBisim_boxOp_gfp_forth hR A hX q₁ q₂ hq,
        altBisim_boxOp_gfp_forth (isAltBisim_symm hR) A
          (fun b a hab => (hX a b hab).symm) q₂ q₁ hq⟩
  | .coopUntil A φ ψ, q₁, q₂, hq => by
      rw [atlSat_coopUntil_iff_lfp, atlSat_coopUntil_iff_lfp]
      have hX : RelMatches R (atlSem S₁ φ) (atlSem S₂ φ) :=
        fun a b hab => altBisim_atl_invariance hR φ hab
      have hY : RelMatches R (atlSem S₁ ψ) (atlSem S₂ ψ) :=
        fun a b hab => altBisim_atl_invariance hR ψ hab
      exact ⟨altBisim_untilOp_lfp_forth hR A hX hY q₁ q₂ hq,
        altBisim_untilOp_lfp_forth (isAltBisim_symm hR) A
          (fun b a hab => (hX a b hab).symm)
          (fun b a hab => (hY a b hab).symm) q₂ q₁ hq⟩

end PNP.AHK02ATLFixedPointModelCheckCore
