/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.QBFProofComplexityCore
import PNP.QBFStrategyLowerBounds
import PNP.QBFCostAndCapacityCore
import PNP.QBFCapacityQResLowerBounds
import PNP.QBFFregeStrategyCore

/-!
# Critical-Clause QBF Gadget Composition, Semantic Cost Lower Bounds, and Treelike `EF + ∀-red` (`SB '22`)

This module mechanizes the core gadget-composition and treelike `EF + ∀-red` foundations of Agnes
Schleitzer and Olaf Beyersdorff, *"Classes of Hard Formulas for QBF Resolution"* (*SAT 2022*,
LIPIcs Vol. 236, Art. 5, pp. 5:1–5:18, `https://doi.org/10.4230/LIPIcs.SAT.2022.5`; full version
*JAIR* 77, 2023, pp. 1455–1487, `https://doi.org/10.1613/jair.1.14710`), together with a completely
inline, zero-black-box proof of Beyersdorff–Hinde's treelike `EF + ∀-red` strategy-size lower bound
(`Theorem 27`) and two published-proof diagnostic repairs (`[SB22-E2]` and `[SB22-E5]`):

1. **Critical Clauses & Deficiency-1 Minimal-Unsatisfiability Generator (`Def. 5`, `Lemma 21`):**
   Formalizes `IsUnsatQCNF`, `IsCriticalClause`, `IsCriticalSet`, `IsMinUnsatQCNF`, and the
   splitting-step generator `def1Build` starting from `[[]]`, proving every generated formula is
   minimally unsatisfiable (`sb22_lemma21_def1_minUnsat`) with exact deficiency `1`
   (`clauses.length = vars.length + 1`) and instantiating `SC_n`.
2. **`Σ^b_2` QBF Gadgets, `RG^F_{a,b}` (`Lemma 20`), & Exact `F_{a,b}` Enumeration (`[SB22-E2]`):**
   Formalizes `Sigma2Gadget` (false `Σ^b_2` QBF with zero constant winning strategies),
   `HasDisjointWinningPair`, `HasHellyHittingSet`, `rgGadget a b F` (`Def. 19`, `Lemma 20`),
   exact `(2 ^ b) ^ (2 ^ a) - 2 ^ b` non-constant function count (`14` `F_{2,1}`-gadgets at
   `a = 2, b = 1` vs. `16` and transposed `F_{1,2}` count `12`, `[SB22-E2]`), and `EQ`/`XOR`.
3. **Gadget Composition `chiGadgetCompose`, `Lemma 13`, Helly Cost Bound, Repaired `Theorem 12`, &
   `[SB22-E5]` `avoid3` Counterexample:**
   Proves winning-strategy factoring (`sb22_lemma13_winning_strategy_factors`), the general
   Helly-number lower bound `qbfCost * ∏ (k_i - 1) ≥ ∏ k_i` for all `Def. 9` gadgets
   (`sb22_helly_cost_and_quRes_lower_bound`), the exact `2 ^ n` `qbfCost` and `QU-Res` lower bound
   under `HasDisjointWinningPair` (`sb22_theorem12_quRes_exp_lower_bound`, automatic for all
   `|U_i| = 1` gadgets and all `F_{a,b}`-gadgets), and the explicit 4-variable `avoid3Gadget`
   counterexample (`qbfCost = 3 < 4 = 2 ^ 2`) to unrestricted `Def. 9` composition (`[SB22-E5]`).
4. **Inline `Theorem 27` (`TreeQEFProof`):**
   Proves `qbfTotalCost Φ ≤ π.root.univRedCount + 1 ≤ π.size` 100% inline from scratch via
   post-order pruned-subtree causal strategy extraction (`sb22_theorem27_treeQEF_size_ge_qbfTotalCost`)
   for treelike `EF + ∀-red` with arbitrary non-monotone `∀-red` order and shared acyclic extension
   axioms. Companion concrete hard families (`EQ_n`, `IC^{EQ}_n` `[SB22-E1]`, `EC^{EQ}_n`,
   `SC^{XOR}_n`, `Prop. 22`, `Cor. 24`), treelike `Q-Res`/`QU-Res`, and the `[P2-SB22-E1]`
   `NC_DOM_04` counterexample live in `PNP.SB22HardFamiliesAndTreeQResCore`. -/

set_option autoImplicit false

namespace PNP.SB22QBFGadgetCostAndTreeQEFStrategyCore

open PNP.OracleCircuit
open PNP.ConstructiveKarpLipton
open PNP.QBFProofComplexityCore
open PNP.QBFStrategyLowerBounds
open PNP.QBFCostAndCapacityCore
open PNP.QBFCapacityQResLowerBounds
open PNP.ExtendedAndSubstitutionFrege
open PNP.QBFFregeStrategyCore

/-! ## Section 1: Critical Clauses, Minimally Unsatisfiable CNFs, & `Lemma 21` Generator -/

/-- A propositional CNF over `QClause` is unsatisfiable iff every Boolean assignment falsifies it. -/
def IsUnsatQCNF (χ : List QClause) : Prop :=
  ∀ a : QAssign, evalMatrix χ a = false

/-- Remove the clause at zero-based index `idx` from a clause list `χ`. -/
def removeClauseAt : List QClause → Nat → List QClause
  | [], _ => []
  | _ :: cs, 0 => cs
  | c :: cs, k + 1 => c :: removeClauseAt cs k

/-- Length of `removeClauseAt χ idx` when `idx < χ.length`. -/
theorem removeClauseAt_length {χ : List QClause} {idx : Nat} (h : idx < χ.length) :
    (removeClauseAt χ idx).length + 1 = χ.length := by
  induction χ generalizing idx with
  | nil => cases h
  | cons c cs ih =>
      cases idx with
      | zero => rfl
      | succ k =>
          simp only [removeClauseAt, List.length_cons]
          have hk : k < cs.length := Nat.lt_of_succ_lt_succ h
          have := ih hk; omega

/-- Exact positional lookup for `removeClauseAt χ idx`. -/
theorem removeClauseAt_getElem {χ : List QClause} {idx r : Nat}
    (hidx : idx < χ.length) (hr : r < (removeClauseAt χ idx).length) :
    ∃ hj : (if r < idx then r else r + 1) < χ.length,
      (if r < idx then r else r + 1) ≠ idx ∧
      GetElem.getElem (removeClauseAt χ idx) r hr = χ[if r < idx then r else r + 1]'hj := by
  induction χ generalizing idx r with
  | nil => cases hidx
  | cons c cs ih =>
      cases idx with
      | zero =>
          have hj : r + 1 < (c :: cs).length := Nat.succ_lt_succ hr
          exact ⟨hj, Nat.succ_ne_zero r, rfl⟩
      | succ k =>
          have hk : k < cs.length := Nat.lt_of_succ_lt_succ hidx
          cases r with
          | zero =>
              refine ⟨Nat.zero_lt_succ _, Nat.zero_ne_add_one k, rfl⟩
          | succ r' =>
              have hr' : r' < (removeClauseAt cs k).length := Nat.lt_of_succ_lt_succ hr
              obtain ⟨hj', hne', heq'⟩ := ih hk hr'
              by_cases hlt : r' < k
              · have hlt' : r' + 1 < k + 1 := Nat.succ_lt_succ hlt
                simp only [hlt, ↓reduceIte] at hj' hne' heq'
                simp only [hlt', ↓reduceIte]
                exact ⟨Nat.succ_lt_succ hj', fun h => hne' (Nat.succ.inj h), heq'⟩
              · have hlt' : ¬(r' + 1 < k + 1) := fun h => hlt (Nat.lt_of_succ_lt_succ h)
                simp only [hlt, ↓reduceIte] at hj' hne' heq'
                simp only [hlt', ↓reduceIte]
                exact ⟨Nat.succ_lt_succ hj', fun h => hne' (Nat.succ.inj h), heq'⟩

/-- Membership characterization of `removeClauseAt χ idx`. -/
theorem mem_removeClauseAt_iff {χ : List QClause} {idx : Nat} (h : idx < χ.length) (D : QClause) :
    D ∈ removeClauseAt χ idx ↔ ∃ j : Nat, ∃ hj : j < χ.length, j ≠ idx ∧ χ[j] = D := by
  constructor
  · intro hD
    obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hD
    obtain ⟨hj, hne, heq⟩ := removeClauseAt_getElem h hr
    exact ⟨if r < idx then r else r + 1, hj, hne, heq.symm⟩
  · rintro ⟨j, hj, hne, rfl⟩
    have hlen := removeClauseAt_length h
    by_cases hlt : j < idx
    · have hr : j < (removeClauseAt χ idx).length := by omega
      obtain ⟨_, _, heq⟩ := removeClauseAt_getElem h hr
      simp only [hlt, ↓reduceIte] at heq
      rw [← heq]
      exact List.getElem_mem hr
    · have hgt : idx < j := by omega
      have hr : j - 1 < (removeClauseAt χ idx).length := by omega
      obtain ⟨hj', _, heq⟩ := removeClauseAt_getElem h hr
      have hnot : ¬(j - 1 < idx) := by omega
      simp only [hnot, ↓reduceIte] at hj' heq
      have hget : χ[j - 1 + 1]'hj' = χ[j]'hj := by congr 1; omega
      rw [← hget, ← heq]
      exact List.getElem_mem hr

/-- **Definition 5 (Critical Clause):** Clause `C ∈ χ` is critical in `χ` iff `χ` is unsatisfiable
and deleting all occurrences of `C` makes the remaining formula satisfiable. -/
def IsCriticalClause (χ : List QClause) (C : QClause) : Prop :=
  C ∈ χ ∧ IsUnsatQCNF χ ∧ ∃ a : QAssign, evalMatrix (χ.filter fun D => decide (D ≠ C)) a = true

/-- **Definition 5 (Indexed Critical Set):** A list of clauses `cs` paired with remaining clauses
`ds` forms an indexed critical decomposition of `χ = cs ++ ds` iff `χ` is unsatisfiable and for
every `i < cs.length`, deleting only `cs[i]` (keeping all `cs[j]` for `j ≠ i` and all `ds`) is
satisfiable. -/
def IsCriticalSet (cs ds : List QClause) : Prop :=
  IsUnsatQCNF (cs ++ ds) ∧
  ∀ (i : Nat), i < cs.length →
    ∃ a : QAssign,
      (∀ (j : Nat) (hj : j < cs.length), j ≠ i → QClause.eval (cs[j]'hj) a = true) ∧
      evalMatrix ds a = true

/-- Every clause of a critical set `cs` is critical in `cs ++ ds`. -/
theorem isCriticalClause_of_isCriticalSet {cs ds : List QClause} (hcrit : IsCriticalSet cs ds)
    {i : Nat} (hi : i < cs.length) :
    IsCriticalClause (cs ++ ds) (cs[i]'hi) := by
  refine ⟨List.mem_append_left ds (List.getElem_mem hi), hcrit.1, ?_⟩
  obtain ⟨a, hcs, hds⟩ := hcrit.2 i hi
  refine ⟨a, (evalMatrix_eq_true_iff _ a).mpr fun D hD => ?_⟩
  obtain ⟨hD_mem, hD_ne⟩ := List.mem_filter.mp hD
  have hne : D ≠ cs[i]'hi := of_decide_eq_true hD_ne
  rcases List.mem_append.mp hD_mem with h1 | h2
  · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp h1
    have hji : j ≠ i := fun heq => hne (by subst heq; rfl)
    exact hcs j hj hji
  · exact (evalMatrix_eq_true_iff ds a).mp hds D h2

/-- A propositional CNF `χ` is **minimally unsatisfiable** (`MU`) iff it is unsatisfiable and
deleting any single clause index `i < χ.length` yields a satisfiable formula. -/
def IsMinUnsatQCNF (χ : List QClause) : Prop :=
  IsUnsatQCNF χ ∧ ∀ (i : Nat) (_ : i < χ.length),
    ∃ a : QAssign, evalMatrix (removeClauseAt χ i) a = true

/-- In any minimally unsatisfiable formula `χ`, the entire clause list `χ` (with `ds = []`) forms
a critical set. -/
theorem isCriticalSet_of_minUnsat {χ : List QClause} (hmu : IsMinUnsatQCNF χ) :
    IsCriticalSet χ [] := by
  refine ⟨by simpa only [List.append_nil] using hmu.1, fun i hi => ?_⟩
  obtain ⟨a, ha⟩ := hmu.2 i hi
  refine ⟨a, fun j hj hne => ?_, rfl⟩
  exact (evalMatrix_eq_true_iff _ a).mp ha (χ[j]'hj)
    ((mem_removeClauseAt_iff hi _).mpr ⟨j, hj, hne, rfl⟩)

/-- Any splitting of a minimally unsatisfiable formula `χ` into `cs ++ ds` makes `cs` a critical
set. -/
theorem isCriticalSet_append_of_minUnsat {cs ds : List QClause} (hmu : IsMinUnsatQCNF (cs ++ ds)) :
    IsCriticalSet cs ds := by
  refine ⟨hmu.1, fun i hi => ?_⟩
  have hi' : i < (cs ++ ds).length := by rw [List.length_append]; omega
  obtain ⟨a, ha⟩ := hmu.2 i hi'
  have hall := (evalMatrix_eq_true_iff _ a).mp ha
  refine ⟨a, fun j hj hne => ?_, (evalMatrix_eq_true_iff ds a).mpr fun D hD => ?_⟩
  · have hj' : j < (cs ++ ds).length := by rw [List.length_append]; omega
    have hmem : cs[j]'hj ∈ removeClauseAt (cs ++ ds) i :=
      (mem_removeClauseAt_iff hi' _).mpr ⟨j, hj', hne, List.getElem_append_left hj⟩
    exact hall _ hmem
  · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hD
    have hjk : cs.length + k < (cs ++ ds).length := by rw [List.length_append]; omega
    have hne : cs.length + k ≠ i := by omega
    let allC := cs ++ ds
    have hget : allC[cs.length + k] = ds[k] := by
      dsimp only [allC]
      rw [List.getElem_append_right (Nat.le_add_right _ _)]
      simp only [Nat.add_sub_cancel_left]
    exact hall _ ((mem_removeClauseAt_iff hi' _).mpr ⟨cs.length + k, hjk, hne, hget⟩)

/-- Deduplicated list of variable identifiers occurring in a clause list `χ`. -/
def cnfVars (χ : List QClause) : List Nat :=
  dedupList (χ.flatMap fun c => c.map QLit.var)

/-- Membership characterization of `cnfVars χ`. -/
theorem mem_cnfVars_iff {χ : List QClause} {v : Nat} :
    v ∈ cnfVars χ ↔ ∃ c ∈ χ, ∃ l ∈ c, l.var = v := by
  simp only [cnfVars, mem_dedupList_iff, List.mem_flatMap, List.mem_map]

/-- Single deficiency-1 splitting step (`Lemma 21`): pick clause index `idx`, split it into
`(c1, c2)` with `c1 ++ c2` having the same literal set as `F[idx]`, and introduce a fresh
variable `freshVar`. -/
structure Def1Step where
  -- Zero-based index of the clause in `F_{i-1}` being split.
  idx : Nat
  -- First subclause receiving positive literal `⟨freshVar, true⟩`.
  c1 : QClause
  -- Second subclause receiving negative literal `⟨freshVar, false⟩`.
  c2 : QClause
  -- Fresh variable identifier not appearing in `F_{i-1}`.
  freshVar : Nat
  deriving DecidableEq, Repr

/-- Apply a single `Def1Step` to a clause list `F`, replacing `F[step.idx]` by
`step.c1 ++ [⟨v, true⟩]` and `step.c2 ++ [⟨v, false⟩]`. -/
def def1ApplyStep (F : List QClause) (st : Def1Step) : List QClause :=
  (st.c1 ++ [⟨st.freshVar, true⟩]) :: (st.c2 ++ [⟨st.freshVar, false⟩]) :: removeClauseAt F st.idx

/-- Validity predicate for a `Def1Step` on clause list `F`: `idx < F.length`, `c1 ++ c2` has the
exact same literals as `F[idx]`, and `freshVar` does not appear in `F`. -/
def Def1Step.isValid (F : List QClause) (st : Def1Step) : Prop :=
  ∃ hidx : st.idx < F.length,
    (∀ l : QLit, l ∈ st.c1 ∨ l ∈ st.c2 ↔ l ∈ F[st.idx]'hidx) ∧
    (∀ c ∈ F, ∀ l ∈ c, l.var ≠ st.freshVar)

/-- Iteratively build a deficiency-1 formula from `[[]]` along a sequence of splitting steps. -/
def def1Build : List Def1Step → List QClause
  | [] => [[]]
  | st :: rest => def1ApplyStep (def1Build rest) st

/-- Validity of a sequence of deficiency-1 splitting steps (most recent step at the head). -/
def def1StepsValid : List Def1Step → Prop
  | [] => True
  | st :: rest => st.isValid (def1Build rest) ∧ def1StepsValid rest

/-- Exact clause count of `def1Build steps`: `steps.length + 1`. -/
theorem def1Build_length : ∀ (steps : List Def1Step),
    def1StepsValid steps → (def1Build steps).length = steps.length + 1
  | [], _ => rfl
  | st :: rest, ⟨⟨hidx, _, _⟩, hrest⟩ => by
      dsimp only [def1Build, def1ApplyStep]
      have hrem := removeClauseAt_length hidx
      have ih := def1Build_length rest hrest
      simp only [List.length_cons] at hrem ⊢
      omega

/-- Exact variable-set characterization for `def1Build steps`: every variable occurring in
`def1Build steps` is one of `steps.map Def1Step.freshVar`, which is duplicate-free. -/
theorem def1Build_vars_exact : ∀ (steps : List Def1Step),
    def1StepsValid steps →
    (steps.map Def1Step.freshVar).Nodup ∧
    ∀ v : Nat, v ∈ cnfVars (def1Build steps) ↔ v ∈ steps.map Def1Step.freshVar
  | [], _ => by
      refine ⟨List.nodup_nil, fun v => ?_⟩
      simp [def1Build, cnfVars, dedupList]
  | st :: rest, ⟨⟨hidx, hsplit, hfresh⟩, hrest⟩ => by
      obtain ⟨hnd_rest, hvars_rest⟩ := def1Build_vars_exact rest hrest
      have hst_nin : st.freshVar ∉ rest.map Def1Step.freshVar := by
        intro hm
        obtain ⟨c, hc, l, hl, hlv⟩ := mem_cnfVars_iff.mp ((hvars_rest st.freshVar).mpr hm)
        exact hfresh c hc l hl hlv
      refine ⟨List.nodup_cons.mpr ⟨hst_nin, hnd_rest⟩, fun v => ?_⟩
      rw [mem_cnfVars_iff, List.map_cons, List.mem_cons]
      constructor
      · rintro ⟨c, hc, l, hl, rfl⟩
        dsimp only [def1Build, def1ApplyStep] at hc
        rcases List.mem_cons.mp hc with rfl | hc1
        · rcases List.mem_append.mp hl with hl1 | hl2
          · have hmemF : l ∈ GetElem.getElem (def1Build rest) st.idx hidx := (hsplit l).mp (Or.inl hl1)
            exact Or.inr ((hvars_rest l.var).mp (mem_cnfVars_iff.mpr
              ⟨_, List.getElem_mem hidx, l, hmemF, rfl⟩))
          · obtain rfl := List.mem_singleton.mp hl2
            exact Or.inl rfl
        · rcases List.mem_cons.mp hc1 with rfl | hc2
          · rcases List.mem_append.mp hl with hl1 | hl2
            · have hmemF : l ∈ GetElem.getElem (def1Build rest) st.idx hidx := (hsplit l).mp (Or.inr hl1)
              exact Or.inr ((hvars_rest l.var).mp (mem_cnfVars_iff.mpr
                ⟨_, List.getElem_mem hidx, l, hmemF, rfl⟩))
            · obtain rfl := List.mem_singleton.mp hl2
              exact Or.inl rfl
          · obtain ⟨j, hj, _, rfl⟩ := (mem_removeClauseAt_iff hidx c).mp hc2
            exact Or.inr ((hvars_rest l.var).mp (mem_cnfVars_iff.mpr
              ⟨_, List.getElem_mem hj, l, hl, rfl⟩))
      · rintro (rfl | hv_rest)
        · exact ⟨st.c1 ++ [⟨st.freshVar, true⟩], List.mem_cons_self,
            ⟨st.freshVar, true⟩, List.mem_append_right _ List.mem_cons_self, rfl⟩
        · obtain ⟨c, hc, l, hl, rfl⟩ := mem_cnfVars_iff.mp ((hvars_rest v).mpr hv_rest)
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
          by_cases hji : j = st.idx
          · subst hji
            rcases (hsplit l).mpr hl with hl1 | hl2
            · exact ⟨st.c1 ++ [⟨st.freshVar, true⟩], List.mem_cons_self,
                l, List.mem_append_left _ hl1, rfl⟩
            · exact ⟨st.c2 ++ [⟨st.freshVar, false⟩],
                List.mem_cons_of_mem _ List.mem_cons_self,
                l, List.mem_append_left _ hl2, rfl⟩
          · exact ⟨GetElem.getElem (def1Build rest) j hj,
              List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                ((mem_removeClauseAt_iff hidx _).mpr ⟨j, hj, hji, rfl⟩)),
              l, hl, rfl⟩

/-- **Exact Deficiency-1 Clause/Variable Law (`Lemma 21`):**
Every valid `def1Build steps` formula has `(def1Build steps).length = (cnfVars (def1Build steps)).length + 1`. -/
theorem def1Build_deficiency_one {steps : List Def1Step} (hv : def1StepsValid steps) :
    (def1Build steps).length = (cnfVars (def1Build steps)).length + 1 := by
  obtain ⟨hnd, hiff⟩ := def1Build_vars_exact steps hv
  have hlen_v : (cnfVars (def1Build steps)).length = (steps.map Def1Step.freshVar).length :=
    Nat.le_antisymm
      (nodup_length_le_of_subset _ _ (dedupList_nodup _) fun v hv' => (hiff v).mp hv')
      (nodup_length_le_of_subset _ _ hnd fun v hv' => (hiff v).mpr hv')
  rw [def1Build_length steps hv, hlen_v, List.length_map]

private theorem eval_append_clause (c1 c2 : QClause) (a : QAssign) :
    QClause.eval (c1 ++ c2) a = (QClause.eval c1 a || QClause.eval c2 a) := by
  simp only [QClause.eval, List.any_append]

private theorem def1ApplyStep_minUnsat {F : List QClause} {st : Def1Step}
    (hmu : IsMinUnsatQCNF F) (hv : st.isValid F) :
    IsMinUnsatQCNF (def1ApplyStep F st) := by
  obtain ⟨hidx, hsplit, hfresh⟩ := hv
  have hunsat : IsUnsatQCNF (def1ApplyStep F st) := by
    intro a
    cases hev : evalMatrix (def1ApplyStep F st) a with
    | false => rfl
    | true =>
        exfalso
        have hall := (evalMatrix_eq_true_iff _ a).mp hev
        have hc1 : QClause.eval (st.c1 ++ [⟨st.freshVar, true⟩]) a = true :=
          hall _ List.mem_cons_self
        have hc2 : QClause.eval (st.c2 ++ [⟨st.freshVar, false⟩]) a = true :=
          hall _ (List.mem_cons_of_mem _ List.mem_cons_self)
        have hsatF : evalMatrix F a = true := by
          refine (evalMatrix_eq_true_iff F a).mpr fun D hD => ?_
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hD
          by_cases hji : j = st.idx
          · subst hji
            cases hva : a st.freshVar with
            | false =>
                rw [eval_append_clause] at hc1
                have hc1' : QClause.eval st.c1 a = true := by
                  have hlit : QClause.eval [⟨st.freshVar, true⟩] a = false := by
                    simp [QClause.eval, QLit.eval, hva]
                  rw [hlit, Bool.or_false] at hc1; exact hc1
                obtain ⟨l, hl, hlev⟩ := (QClause.eval_eq_true_iff st.c1 a).mp hc1'
                exact (QClause.eval_eq_true_iff _ a).mpr ⟨l, (hsplit l).mp (Or.inl hl), hlev⟩
            | true =>
                rw [eval_append_clause] at hc2
                have hc2' : QClause.eval st.c2 a = true := by
                  have hlit : QClause.eval [⟨st.freshVar, false⟩] a = false := by
                    simp [QClause.eval, QLit.eval, hva]
                  rw [hlit, Bool.or_false] at hc2; exact hc2
                obtain ⟨l, hl, hlev⟩ := (QClause.eval_eq_true_iff st.c2 a).mp hc2'
                exact (QClause.eval_eq_true_iff _ a).mpr ⟨l, (hsplit l).mp (Or.inr hl), hlev⟩
          · exact hall _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              ((mem_removeClauseAt_iff hidx _).mpr ⟨j, hj, hji, rfl⟩)))
        rw [hmu.1 a] at hsatF; cases hsatF
  refine ⟨hunsat, fun i hi => ?_⟩
  cases i with
  | zero =>
      obtain ⟨a, ha⟩ := hmu.2 st.idx hidx
      let a' := updateAssign a st.freshVar false
      refine ⟨a', (evalMatrix_eq_true_iff _ a').mpr fun D hD => ?_⟩
      dsimp only [def1ApplyStep, removeClauseAt] at hD
      rcases List.mem_cons.mp hD with rfl | hrem
      · exact (QClause.eval_eq_true_iff _ a').mpr
          ⟨⟨st.freshVar, false⟩, List.mem_append_right _ List.mem_cons_self,
            by simp [QLit.eval, a']⟩
      · have hD_F : D ∈ F := by
          obtain ⟨j, hj, _, rfl⟩ := (mem_removeClauseAt_iff hidx D).mp hrem
          exact List.getElem_mem hj
        rw [QClause.eval_congr fun l hl => updateAssign_ne a (hfresh D hD_F l hl) false]
        exact (evalMatrix_eq_true_iff _ a).mp ha D hrem
  | succ i' =>
      cases i' with
      | zero =>
          obtain ⟨a, ha⟩ := hmu.2 st.idx hidx
          let a' := updateAssign a st.freshVar true
          refine ⟨a', (evalMatrix_eq_true_iff _ a').mpr fun D hD => ?_⟩
          dsimp only [def1ApplyStep, removeClauseAt] at hD
          rcases List.mem_cons.mp hD with rfl | hrem
          · exact (QClause.eval_eq_true_iff _ a').mpr
              ⟨⟨st.freshVar, true⟩, List.mem_append_right _ List.mem_cons_self,
                by simp [QLit.eval, a']⟩
          · have hD_F : D ∈ F := by
              obtain ⟨j, hj, _, rfl⟩ := (mem_removeClauseAt_iff hidx D).mp hrem
              exact List.getElem_mem hj
            rw [QClause.eval_congr fun l hl => updateAssign_ne a (hfresh D hD_F l hl) true]
            exact (evalMatrix_eq_true_iff _ a).mp ha D hrem
      | succ k =>
          have hk : k < (removeClauseAt F st.idx).length := by
            dsimp only [def1ApplyStep] at hi
            simp only [List.length_cons] at hi; omega
          obtain ⟨hj₀, hne_j₀, _⟩ := removeClauseAt_getElem hidx hk
          let j₀ := if k < st.idx then k else k + 1
          obtain ⟨a, ha⟩ := hmu.2 j₀ hj₀
          have hFidx_sat : QClause.eval (F[st.idx]'hidx) a = true :=
            (evalMatrix_eq_true_iff _ a).mp ha (F[st.idx]'hidx)
              ((mem_removeClauseAt_iff hj₀ _).mpr ⟨st.idx, hidx, Ne.symm hne_j₀, rfl⟩)
          obtain ⟨l₀, hl₀_mem, hl₀_ev⟩ := (QClause.eval_eq_true_iff _ a).mp hFidx_sat
          have hrem_sat : ∀ (b : Bool) (D : QClause),
              D ∈ removeClauseAt (removeClauseAt F st.idx) k →
              QClause.eval D (updateAssign a st.freshVar b) = true := by
            intro b D hD
            obtain ⟨r, hr, hne_rk, rfl⟩ := (mem_removeClauseAt_iff hk D).mp hD
            obtain ⟨hj, _, hj_eq⟩ := removeClauseAt_getElem hidx hr
            let j := if r < st.idx then r else r + 1
            have hne_jj₀ : j ≠ j₀ := by
              dsimp only [j, j₀]; split_ifs <;> omega
            have hD_F : GetElem.getElem (removeClauseAt F st.idx) r hr ∈ F := by
              rw [hj_eq]; exact List.getElem_mem hj
            rw [QClause.eval_congr fun l hl => updateAssign_ne a (hfresh _ hD_F l hl) b]
            rw [hj_eq]
            exact (evalMatrix_eq_true_iff _ a).mp ha (F[j]'hj)
              ((mem_removeClauseAt_iff hj₀ _).mpr ⟨j, hj, hne_jj₀, rfl⟩)
          rcases (hsplit l₀).mpr hl₀_mem with hl₀_c1 | hl₀_c2
          · let a' := updateAssign a st.freshVar false
            refine ⟨a', (evalMatrix_eq_true_iff _ a').mpr fun D hD => ?_⟩
            dsimp only [def1ApplyStep, removeClauseAt] at hD
            rcases List.mem_cons.mp hD with rfl | hD1
            · refine (QClause.eval_eq_true_iff _ a').mpr ⟨l₀, List.mem_append_left _ hl₀_c1, ?_⟩
              have hl₀_ne := hfresh (F[st.idx]'hidx) (List.getElem_mem hidx) l₀ hl₀_mem
              simpa [QLit.eval, a', updateAssign_ne a hl₀_ne] using hl₀_ev
            · rcases List.mem_cons.mp hD1 with rfl | hD2
              · exact (QClause.eval_eq_true_iff _ a').mpr
                  ⟨⟨st.freshVar, false⟩, List.mem_append_right _ List.mem_cons_self,
                    by simp [QLit.eval, a']⟩
              · exact hrem_sat false D hD2
          · let a' := updateAssign a st.freshVar true
            refine ⟨a', (evalMatrix_eq_true_iff _ a').mpr fun D hD => ?_⟩
            dsimp only [def1ApplyStep, removeClauseAt] at hD
            rcases List.mem_cons.mp hD with rfl | hD1
            · exact (QClause.eval_eq_true_iff _ a').mpr
                ⟨⟨st.freshVar, true⟩, List.mem_append_right _ List.mem_cons_self,
                  by simp [QLit.eval, a']⟩
            · rcases List.mem_cons.mp hD1 with rfl | hD2
              · refine (QClause.eval_eq_true_iff _ a').mpr ⟨l₀, List.mem_append_left _ hl₀_c2, ?_⟩
                have hl₀_ne := hfresh (F[st.idx]'hidx) (List.getElem_mem hidx) l₀ hl₀_mem
                simpa [QLit.eval, a', updateAssign_ne a hl₀_ne] using hl₀_ev
              · exact hrem_sat true D hD2

/-- **SB '22 Lemma 21 (Deficiency-1 Minimal-Unsatisfiability Generator):**
Every formula generated from `[[]]` by a valid sequence of `Def1Step` splitting steps is
minimally unsatisfiable (and has deficiency `1` by `def1Build_deficiency_one`). -/
theorem sb22_lemma21_def1_minUnsat : ∀ (steps : List Def1Step),
    def1StepsValid steps → IsMinUnsatQCNF (def1Build steps)
  | [], _ =>
      ⟨fun _ => rfl, fun i hi => by
        cases i with
        | zero => exact ⟨fun _ => false, rfl⟩
        | succ _ => simp [def1Build] at hi⟩
  | st :: rest, ⟨hst, hrest⟩ =>
      def1ApplyStep_minUnsat (sb22_lemma21_def1_minUnsat rest hrest) hst

/-! ## Section 2: `Σ^b_2` QBF Gadgets, `RG^F_{a,b}` (`Lemma 20`), & Exact `F_{a,b}` Enumeration -/

/-- Combine an existential assignment `e` and a universal assignment `u` across universal block
`varsU`. -/
def combineSigma2 (varsU : List Nat) (e u : QAssign) : QAssign :=
  fun v => if decide (v ∈ varsU) then u v else e v

/-- Build the `Σ^b_2` quantifier prefix `∃ varsX ∀ varsU`. -/
def sigma2Prefix (varsX varsU : List Nat) : Prefix :=
  varsX.map (Quant.exist, ·) ++ varsU.map (Quant.univ, ·)

/-- `prefixVars (sigma2Prefix varsX varsU)` equals `varsX ++ varsU`. -/
theorem prefixVars_sigma2Prefix (varsX varsU : List Nat) :
    prefixVars (sigma2Prefix varsX varsU) = varsX ++ varsU := by
  simp only [prefixVars, sigma2Prefix, List.map_append, List.map_map]
  congr 1 <;> exact List.map_id'' (fun _ => rfl) _

/-- **Definition 9 (`Σ^b_2` QBF Gadget):**
A closed false `Σ^b_2` QBF `∃ varsX ∀ varsU · matrix` with non-tautological matrix clauses that
admits zero constant winning universal strategies. -/
structure Sigma2Gadget where
  -- Existential block variables `X`.
  varsX : List Nat
  -- Universal block variables `U`.
  varsU : List Nat
  -- CNF matrix clauses `φ`.
  matrix : List QClause
  -- All variables in `X ++ U` are distinct.
  nodup_vars : (varsX ++ varsU).Nodup
  -- Every literal variable in `matrix` is bound in `X ++ U`.
  wf_matrix : ∀ c ∈ matrix, ∀ l ∈ c, l.var ∈ varsX ++ varsU
  -- Every matrix clause is non-tautological.
  nonTaut_matrix : ∀ c ∈ matrix, isNonTaut c = true
  -- The `Σ^b_2` QBF is false: for every existential `e`, some universal `u` falsifies `matrix`.
  is_false : ∀ e : QAssign, ∃ u : QAssign, evalMatrix matrix (combineSigma2 varsU e u) = false
  -- Zero constant winning universal strategies: every fixed `u` fails on some existential `e`.
  no_const : ∀ u : QAssign, ∃ e : QAssign, evalMatrix matrix (combineSigma2 varsU e u) = true

/-- Convert a `Sigma2Gadget` into a closed `PCNF`. -/
def Sigma2Gadget.toPCNF (g : Sigma2Gadget) : PCNF where
  qprefix := sigma2Prefix g.varsX g.varsU
  matrix := g.matrix
  wf_prefix := by
    change (prefixVars (sigma2Prefix g.varsX g.varsU)).Nodup
    rw [prefixVars_sigma2Prefix]; exact g.nodup_vars
  wf_matrix := fun c hc l hl => by
    change l.var ∈ prefixVars (sigma2Prefix g.varsX g.varsU)
    rw [prefixVars_sigma2Prefix]; exact g.wf_matrix c hc l hl

/-- Helper: variables in `g.varsX` and `g.varsU` are disjoint, and `quantOf` matches their block. -/
theorem Sigma2Gadget.quantOf_vars (g : Sigma2Gadget) :
    (∀ x ∈ g.varsX, x ∉ g.varsU ∧ quantOf g.toPCNF.qprefix x = some .exist) ∧
    (∀ u ∈ g.varsU, u ∉ g.varsX ∧ quantOf g.toPCNF.qprefix u = some .univ) := by
  obtain ⟨_, _, hdis⟩ := List.nodup_append.mp g.nodup_vars
  refine ⟨fun x hx => ⟨fun hu => hdis x hx x hu rfl, ?_⟩,
    fun u hu => ⟨fun hx => hdis u hx u hu rfl, ?_⟩⟩
  · exact quantOf_eq_some_of_mem_prefix g.toPCNF.wf_prefix
      (List.mem_append_left _ (List.mem_map_of_mem hx))
  · exact quantOf_eq_some_of_mem_prefix g.toPCNF.wf_prefix
      (List.mem_append_right _ (List.mem_map_of_mem hu))

/-- Every `Sigma2Gadget` has nonempty universal block (`g.varsU ≠ []`). -/
theorem Sigma2Gadget.varsU_ne_nil (g : Sigma2Gadget) : g.varsU ≠ [] := by
  intro hnil
  obtain ⟨e, he⟩ := g.no_const (fun _ => false)
  obtain ⟨u, hu⟩ := g.is_false e
  have hcongr : evalMatrix g.matrix (combineSigma2 g.varsU e u) =
      evalMatrix g.matrix (combineSigma2 g.varsU e (fun _ => false)) := by
    apply evalMatrix_congr
    intro _ _ l _
    simp [combineSigma2, hnil]
  rw [hcongr, he] at hu; cases hu

/-- Computable universal response selector for a `Sigma2Gadget` `g` given existential assignment `e`. -/
def Sigma2Gadget.pickWinU (g : Sigma2Gadget) (e : QAssign) : QAssign :=
  match (wordsOfLen g.varsU.length).find? (fun w =>
      !evalMatrix g.matrix (combineSigma2 g.varsU e (assignFromVars g.varsU w))) with
  | some w => assignFromVars g.varsU w
  | none => fun _ => false

/-- `g.pickWinU e` depends solely on `e` restricted to `g.varsX`. -/
theorem Sigma2Gadget.pickWinU_congr (g : Sigma2Gadget) {a₁ a₂ : QAssign}
    (hag : ∀ x ∈ g.varsX, a₁ x = a₂ x) (v : Nat) :
    g.pickWinU a₁ v = g.pickWinU a₂ v := by
  dsimp only [Sigma2Gadget.pickWinU]
  have hfind : ∀ w : List Bool,
      (!evalMatrix g.matrix (combineSigma2 g.varsU a₁ (assignFromVars g.varsU w))) =
      (!evalMatrix g.matrix (combineSigma2 g.varsU a₂ (assignFromVars g.varsU w))) := by
    intro w
    congr 1
    apply evalMatrix_congr
    intro c hc l hl
    dsimp only [combineSigma2]
    by_cases hu : l.var ∈ g.varsU
    · simp only [decide_eq_true hu, ↓reduceIte]
    · simp only [decide_eq_false hu, Bool.false_eq_true, ↓reduceIte]
      have hx : l.var ∈ g.varsX := (List.mem_append.mp (g.wf_matrix c hc l hl)).resolve_right hu
      exact hag l.var hx
  have hf_eq :
      (wordsOfLen g.varsU.length).find? (fun w =>
        !evalMatrix g.matrix (combineSigma2 g.varsU a₁ (assignFromVars g.varsU w))) =
      (wordsOfLen g.varsU.length).find? (fun w =>
        !evalMatrix g.matrix (combineSigma2 g.varsU a₂ (assignFromVars g.varsU w))) := by
    clear v
    induction (wordsOfLen g.varsU.length) with
    | nil => rfl
    | cons hd tl ih =>
        simp only [List.find?, hfind hd]
        cases !evalMatrix g.matrix (combineSigma2 g.varsU a₂ (assignFromVars g.varsU hd)) <;>
          simp [ih]
  rw [hf_eq]

/-- `g.pickWinU e` always falsifies `g.matrix` against `e`. -/
theorem Sigma2Gadget.pickWinU_falsifies (g : Sigma2Gadget) (e : QAssign) :
    evalMatrix g.matrix (combineSigma2 g.varsU e (g.pickWinU e)) = false := by
  have hndU : g.varsU.Nodup := (List.nodup_append.mp g.nodup_vars).2.1
  obtain ⟨u₀, hu₀⟩ := g.is_false e
  let w₀ := g.varsU.map u₀
  have hw₀_mem : w₀ ∈ wordsOfLen g.varsU.length := (mem_wordsOfLen_iff _ w₀).mpr (List.length_map _)
  have hw₀_fal : evalMatrix g.matrix (combineSigma2 g.varsU e (assignFromVars g.varsU w₀)) = false := by
    rw [← hu₀]
    apply evalMatrix_congr
    intro _ _ l _
    dsimp only [combineSigma2]
    by_cases hu : l.var ∈ g.varsU
    · simp only [decide_eq_true hu, ↓reduceIte]
      exact assignFromVars_map_eq_self hndU u₀ hu
    · simp only [decide_eq_false hu, Bool.false_eq_true, ↓reduceIte]
  cases hf : (wordsOfLen g.varsU.length).find? (fun w =>
      !evalMatrix g.matrix (combineSigma2 g.varsU e (assignFromVars g.varsU w))) with
  | none =>
      exfalso
      have hn := List.find?_eq_none.mp hf w₀ hw₀_mem
      rw [hw₀_fal] at hn; exact hn rfl
  | some w =>
      have hs := List.find?_some (p := fun w =>
        !evalMatrix g.matrix (combineSigma2 g.varsU e (assignFromVars g.varsU w))) hf
      dsimp only [Sigma2Gadget.pickWinU]
      rw [hf]
      simpa only [Bool.not_eq_true'] using hs

/-- Every `Sigma2Gadget` evaluates to `false` under `evalPCNF` (computably, zero `Classical.choice`). -/
theorem Sigma2Gadget.evalPCNF_eq_false (g : Sigma2Gadget) : evalPCNF g.toPCNF = false := by
  rw [evalPCNF_eq_false_iff_exists_strategy]
  let S : UnivStrategy g.toPCNF :=
    { resp := fun u e => g.pickWinU e u
      respects_prefix := fun u hu a₁ a₂ hag => by
        apply g.pickWinU_congr fun x hx => ?_
        have hqx := (g.quantOf_vars.1 x hx).2
        have hu_in : u ∈ g.varsU := by
          have hm := mem_vars_of_quantOf_eq_some hu
          change u ∈ prefixVars (sigma2Prefix g.varsX g.varsU) at hm
          rw [prefixVars_sigma2Prefix] at hm
          rcases List.mem_append.mp hm with hx' | hu'
          · have := (g.quantOf_vars.1 u hx').2; rw [hu] at this; cases this
          · exact hu'
        have hP1 : g.toPCNF.qprefix = g.varsX.map (Quant.exist, ·) ++ g.varsU.map (Quant.univ, ·) := rfl
        have hpx : x ∈ prefixVars (g.varsX.map (Quant.exist, ·)) := by
          simpa only [prefixVars, List.map_map, Function.comp_def, List.map_id'] using hx
        have hpu : u ∉ prefixVars (g.varsX.map (Quant.exist, ·)) := by
          simpa only [prefixVars, List.map_map, Function.comp_def, List.map_id'] using
            (g.quantOf_vars.2 u hu_in).1
        have hlt : levelOf g.toPCNF.qprefix x < levelOf g.toPCNF.qprefix u := by
          rw [hP1, levelOf_append_left hpx, levelOf_append_right hpu]
          have h1 := levelOf_lt_length_iff_mem_vars.mpr hpx
          omega
        exact hag x hqx hlt }
  refine ⟨S, fun e => ?_⟩
  have hplay : evalMatrix g.matrix (S.playAssign e) =
      evalMatrix g.matrix (combineSigma2 g.varsU e (g.pickWinU e)) := by
    apply evalMatrix_congr
    intro c hc l hl
    dsimp only [UnivStrategy.playAssign, combineSigma2, S]
    by_cases hu : l.var ∈ g.varsU
    · rw [(g.quantOf_vars.2 l.var hu).2]
      simp only [beq_self_eq_true, decide_eq_true hu, ↓reduceIte]
    · have hx : l.var ∈ g.varsX := (List.mem_append.mp (g.wf_matrix c hc l hl)).resolve_right hu
      rw [(g.quantOf_vars.1 l.var hx).2]
      simp only [show (some Quant.exist == some Quant.univ) = false from rfl,
        decide_eq_false hu, Bool.false_eq_true, ↓reduceIte]
  change evalMatrix g.matrix (S.playAssign e) = false
  rw [hplay]
  exact g.pickWinU_falsifies e

/-- **Helly Hitting-Set Property (`HasHellyHittingSet g k`):**
There exist `k ≥ 2` existential plays `es` such that every universal assignment `u` is defeated
(satisfies `g.matrix`) by at least one `e ∈ es`. -/
def HasHellyHittingSet (g : Sigma2Gadget) (k : Nat) : Prop :=
  2 ≤ k ∧ ∃ es : List QAssign, es.length = k ∧
    ∀ u : QAssign, ∃ e ∈ es, evalMatrix g.matrix (combineSigma2 g.varsU e u) = true

/-- **Disjoint Winning-Response Pair (`HasDisjointWinningPair g`):**
The `k = 2` special case of `HasHellyHittingSet`: there exist two existential plays `e₀, e₁`
sharing no common winning universal response. -/
def HasDisjointWinningPair (g : Sigma2Gadget) : Prop :=
  HasHellyHittingSet g 2

/-- Every single-universal-variable (`|U| = 1`) `Sigma2Gadget` automatically satisfies
`HasDisjointWinningPair`. -/
theorem hasDisjointWinningPair_of_univ_singleton (g : Sigma2Gadget) (h1 : g.varsU.length = 1) :
    HasDisjointWinningPair g := by
  cases hU : g.varsU with
  | nil => rw [hU] at h1; cases h1
  | cons u₀ rest =>
      cases rest with
      | cons _ _ => rw [hU] at h1; simp at h1
      | nil =>
          obtain ⟨e₀, he₀⟩ := g.no_const (fun _ => false)
          obtain ⟨e₁, he₁⟩ := g.no_const (fun _ => true)
          refine ⟨Nat.le_refl 2, [e₀, e₁], rfl, fun u => ?_⟩
          cases hu₀ : u u₀ with
          | false =>
              refine ⟨e₀, List.mem_cons_self, ?_⟩
              rw [← he₀]
              apply evalMatrix_congr
              intro _ _ l _
              dsimp only [combineSigma2]
              rw [hU]
              by_cases hlu : l.var = u₀
              · subst hlu; simp [hu₀]
              · simp [hlu]
          | true =>
              refine ⟨e₁, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
              rw [← he₁]
              apply evalMatrix_congr
              intro _ _ l _
              dsimp only [combineSigma2]
              rw [hU]
              by_cases hlu : l.var = u₀
              · subst hlu; simp [hu₀]
              · simp [hlu]

/-- Every `Sigma2Gadget` with a unique winning universal response function `winU` (including every
`F_{a,b}`-gadget of `Definition 19`) automatically satisfies `HasDisjointWinningPair`. -/
theorem hasDisjointWinningPair_of_unique_winning (g : Sigma2Gadget) (winU : QAssign → List Bool)
    (huniq : ∀ e u : QAssign, evalMatrix g.matrix (combineSigma2 g.varsU e u) = false →
      g.varsU.map u = winU e) :
    HasDisjointWinningPair g := by
  have hndU : g.varsU.Nodup := (List.nodup_append.mp g.nodup_vars).2.1
  let e₀ : QAssign := fun _ => false
  obtain ⟨u₀, hu₀⟩ := g.is_false e₀
  obtain ⟨e₁, he₁⟩ := g.no_const u₀
  refine ⟨Nat.le_refl 2, [e₀, e₁], rfl, fun u => ?_⟩
  cases h0 : evalMatrix g.matrix (combineSigma2 g.varsU e₀ u) with
  | true => exact ⟨e₀, List.mem_cons_self, h0⟩
  | false =>
      refine ⟨e₁, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
      have hmap_eq : g.varsU.map u = g.varsU.map u₀ := (huniq e₀ u h0).trans (huniq e₀ u₀ hu₀).symm
      rw [← he₁]
      apply evalMatrix_congr
      intro _ _ l _
      dsimp only [combineSigma2]
      by_cases hlu : l.var ∈ g.varsU
      · simp only [decide_eq_true hlu, ↓reduceIte]
        have h1 := assignFromVars_map_eq_self hndU u hlu
        have h2 := assignFromVars_map_eq_self hndU u₀ hlu
        rw [← h1, hmap_eq, h2]
      · simp only [decide_eq_false hlu, Bool.false_eq_true, ↓reduceIte]

/-- Every `Sigma2Gadget` admits a Helly hitting set of size `2 ^ g.varsU.length` (`≥ 2`),
computably over `wordsOfLen g.varsU.length` (zero `Classical.choice`). -/
theorem hasHellyHittingSet_of_gadget (g : Sigma2Gadget) :
    HasHellyHittingSet g (2 ^ g.varsU.length) := by
  have hposU : 1 ≤ g.varsU.length := List.length_pos_of_ne_nil g.varsU_ne_nil
  have hge2 : 2 ≤ 2 ^ g.varsU.length := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ g.varsU.length := Nat.pow_le_pow_right (by omega) hposU
  have hndU : g.varsU.Nodup := (List.nodup_append.mp g.nodup_vars).2.1
  have hndX : g.varsX.Nodup := (List.nodup_append.mp g.nodup_vars).1
  let pickE (wU : List Bool) : QAssign :=
    match (wordsOfLen g.varsX.length).find? (fun wX =>
        evalMatrix g.matrix (combineSigma2 g.varsU (assignFromVars g.varsX wX)
          (assignFromVars g.varsU wU))) with
    | some wX => assignFromVars g.varsX wX
    | none => fun _ => false
  refine ⟨hge2, (wordsOfLen g.varsU.length).map pickE, by simp [wordsOfLen_length], fun u => ?_⟩
  let wU := g.varsU.map u
  have hwU_mem : wU ∈ wordsOfLen g.varsU.length := (mem_wordsOfLen_iff _ wU).mpr (List.length_map _)
  refine ⟨pickE wU, List.mem_map_of_mem hwU_mem, ?_⟩
  have hcongr_u : ∀ e : QAssign,
      evalMatrix g.matrix (combineSigma2 g.varsU e u) =
      evalMatrix g.matrix (combineSigma2 g.varsU e (assignFromVars g.varsU wU)) := by
    intro e
    apply evalMatrix_congr
    intro _ _ l _
    dsimp only [combineSigma2]
    by_cases hlu : l.var ∈ g.varsU
    · simp only [decide_eq_true hlu, ↓reduceIte]
      exact (assignFromVars_map_eq_self hndU u hlu).symm
    · simp only [decide_eq_false hlu, Bool.false_eq_true, ↓reduceIte]
  rw [hcongr_u]
  obtain ⟨e₀, he₀⟩ := g.no_const (assignFromVars g.varsU wU)
  let wX₀ := g.varsX.map e₀
  have hwX₀_mem : wX₀ ∈ wordsOfLen g.varsX.length := (mem_wordsOfLen_iff _ wX₀).mpr (List.length_map _)
  have hwX₀_sat : evalMatrix g.matrix (combineSigma2 g.varsU (assignFromVars g.varsX wX₀)
      (assignFromVars g.varsU wU)) = true := by
    rw [← he₀]
    apply evalMatrix_congr
    intro c hc l hl
    dsimp only [combineSigma2]
    by_cases hlu : l.var ∈ g.varsU
    · simp only [decide_eq_true hlu, ↓reduceIte]
    · simp only [decide_eq_false hlu, Bool.false_eq_true, ↓reduceIte]
      have hlx : l.var ∈ g.varsX := (List.mem_append.mp (g.wf_matrix c hc l hl)).resolve_right hlu
      exact assignFromVars_map_eq_self hndX e₀ hlx
  cases hf : (wordsOfLen g.varsX.length).find? (fun wX =>
      evalMatrix g.matrix (combineSigma2 g.varsU (assignFromVars g.varsX wX)
        (assignFromVars g.varsU wU))) with
  | none =>
      exfalso
      have hn := List.find?_eq_none.mp hf wX₀ hwX₀_mem
      rw [hwX₀_sat] at hn; exact hn rfl
  | some wX =>
      dsimp only [pickE]; rw [hf]
      exact List.find?_some (p := fun wX =>
        evalMatrix g.matrix (combineSigma2 g.varsU (assignFromVars g.varsX wX)
          (assignFromVars g.varsU wU))) hf

/-! ### `F_{a,b}`-Gadgets (`Def. 18–19`, `Lemma 20`), Exact Enumeration `[SB22-E2]`, `EQ`, & `XOR` -/

/-- Convert a Boolean vector `bs : List Bool` of length `a` into a `Fin a → Bool` input. -/
def listToFinBool (a : Nat) (bs : List Bool) : Fin a → Bool :=
  fun i => bs.getD i.val false

/-- Convert a `Fin b → Bool` output into a Boolean vector `List Bool` of length `b`. -/
def finBoolToList (b : Nat) (f : Fin b → Bool) : List Bool :=
  (List.finRange b).map f

/-- Single clause of an `F_{a,b}`-gadget (`Definition 19`) falsified by `(xBits, uBits)`. -/
def rgClause (a b : Nat) (xBits uBits : List Bool) : QClause :=
  (List.range a).map (fun i => ⟨i, !xBits.getD i false⟩) ++
  (List.range b).map (fun j => ⟨a + j, !uBits.getD j false⟩)

/-- Matrix of the `F_{a,b}`-gadget `RG^F_{a,b}` (`2 ^ a` clauses, each of width `a + b`). -/
def rgMatrix (a b : Nat) (F : (Fin a → Bool) → (Fin b → Bool)) : List QClause :=
  (wordsOfLen a).map fun xBits =>
    rgClause a b xBits (finBoolToList b (F (listToFinBool a xBits)))

/-- `rgMatrix a b F` has exact clause count `2 ^ a`. -/
theorem rgMatrix_length (a b : Nat) (F : (Fin a → Bool) → (Fin b → Bool)) :
    (rgMatrix a b F).length = 2 ^ a := by
  simp only [rgMatrix, List.length_map, wordsOfLen_length]

/-- Every clause of `rgMatrix a b F` has exact length `a + b`. -/
theorem rgMatrix_clause_length (a b : Nat) (F : (Fin a → Bool) → (Fin b → Bool))
    {c : QClause} (hc : c ∈ rgMatrix a b F) : c.length = a + b := by
  obtain ⟨xBits, _, rfl⟩ := List.mem_map.mp hc
  simp only [rgClause, List.length_append, List.length_map, List.length_range]

private theorem isNonTaut_of_nodup_vars_sb22 {c : QClause} (hnd : (c.map QLit.var).Nodup) :
    isNonTaut c = true := by
  cases ht : isTautology c with
  | false => simp [isNonTaut, ht]
  | true =>
      exfalso
      obtain ⟨l, hl, hcomp⟩ := List.any_eq_true.mp ht
      have hcomp_in : ({ var := l.var, sign := !l.sign } : QLit) ∈ c := of_decide_eq_true hcomp
      have hne : l ≠ ({ var := l.var, sign := !l.sign } : QLit) := by
        cases l with | mk v s => intro h; cases s <;> cases h
      have hsame_var : ∀ d : QClause, (d.map QLit.var).Nodup →
          ∀ l₁ ∈ d, ∀ l₂ ∈ d, l₁.var = l₂.var → l₁ = l₂ := by
        intro d hd
        induction d with
        | nil => intro _ h; cases h
        | cons a' cs ih =>
            obtain ⟨ha_nin, hcs_nd⟩ := List.nodup_cons.mp hd
            intro l₁ h1 l₂ h2 hveq
            rcases List.mem_cons.mp h1 with rfl | h1'
            · rcases List.mem_cons.mp h2 with rfl | h2'
              · rfl
              · exact False.elim (ha_nin (hveq ▸ List.mem_map_of_mem h2'))
            · rcases List.mem_cons.mp h2 with rfl | h2'
              · exact False.elim (ha_nin (hveq.symm ▸ List.mem_map_of_mem h1'))
              · exact ih hcs_nd l₁ h1' l₂ h2' hveq
      exact hne (hsame_var c hnd l hl _ hcomp_in rfl)

private theorem rgClause_nonTaut (a b : Nat) (xBits uBits : List Bool) :
    isNonTaut (rgClause a b xBits uBits) = true := by
  apply isNonTaut_of_nodup_vars_sb22
  have hmap : (rgClause a b xBits uBits).map QLit.var =
      List.range a ++ (List.range b).map (a + ·) := by
    simp only [rgClause, List.map_append, List.map_map]
    congr 1
    · exact List.map_id'' (fun _ => rfl) _
  rw [hmap]
  refine List.nodup_append.mpr ⟨List.nodup_range, nodup_map_of_inj List.nodup_range
    (fun i j hij => by omega), fun x hx y hy hxy => ?_⟩
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
  have hlt := List.mem_range.mp hx
  omega

/-- Exact semantic characterization of `rgClause a b xBits uBits`: falsified under `assign` iff
`assign` matches `xBits` on `0..a-1` and `uBits` on `a..a+b-1`. -/
theorem rgClause_eval_false_iff (a b : Nat) (xBits uBits : List Bool) (assign : QAssign) :
    QClause.eval (rgClause a b xBits uBits) assign = false ↔
      (∀ i < a, assign i = xBits.getD i false) ∧
      (∀ j < b, assign (a + j) = uBits.getD j false) := by
  rw [QClause.eval_eq_false_iff]
  constructor
  · intro hall
    refine ⟨fun i hi => ?_, fun j hj => ?_⟩
    · have hl := hall ⟨i, !xBits.getD i false⟩
        (List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.mpr hi)))
      dsimp only [QLit.eval] at hl
      cases h1 : assign i <;> cases h2 : xBits.getD i false <;>
        simp only [h1, h2, Bool.not_false, Bool.not_true, beq_self_eq_true,
          Bool.true_eq_false] at hl ⊢
    · have hl := hall ⟨a + j, !uBits.getD j false⟩
        (List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.mpr hj)))
      dsimp only [QLit.eval] at hl
      cases h1 : assign (a + j) <;> cases h2 : uBits.getD j false <;>
        simp only [h1, h2, Bool.not_false, Bool.not_true, beq_self_eq_true,
          Bool.true_eq_false] at hl ⊢
  · rintro ⟨hx, hu⟩ l hl
    rcases List.mem_append.mp hl with h1 | h2
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h1
      dsimp only [QLit.eval]
      rw [hx i (List.mem_range.mp hi)]
      cases xBits.getD i false <;> rfl
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h2
      dsimp only [QLit.eval]
      rw [hu j (List.mem_range.mp hj)]
      cases uBits.getD j false <;> rfl

private theorem finBoolToList_getD (b : Nat) (f : Fin b → Bool) (j : Nat) (hj : j < b) :
    (finBoolToList b f).getD j false = f ⟨j, hj⟩ := by
  have hlen : j < (finBoolToList b f).length := by simp [finBoolToList, hj]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
  simp [finBoolToList]

/-- Exact semantic characterization of `rgMatrix a b F`: falsified under `assign` iff `assign`
is `F`-satisfying (`Definition 18`), i.e., `u = F(x)`. -/
theorem rgMatrix_eval_false_iff (a b : Nat) (F : (Fin a → Bool) → (Fin b → Bool)) (assign : QAssign) :
    evalMatrix (rgMatrix a b F) assign = false ↔
      ∀ j : Fin b, assign (a + j.val) = F (fun i : Fin a => assign i.val) j := by
  rw [evalMatrix_eq_false_iff]
  constructor
  · rintro ⟨c, hc, hcf⟩
    obtain ⟨xBits, _, rfl⟩ := List.mem_map.mp hc
    obtain ⟨hx, hu⟩ := (rgClause_eval_false_iff a b _ _ assign).mp hcf
    have hfun_eq : listToFinBool a xBits = fun i : Fin a => assign i.val := by
      funext i; exact (hx i.val i.isLt).symm
    intro j
    have huj := hu j.val j.isLt
    rw [hfun_eq, finBoolToList_getD b _ j.val j.isLt] at huj
    exact huj
  · intro hsat
    let xBits : List Bool := (List.range a).map assign
    have hx_mem : xBits ∈ wordsOfLen a := (mem_wordsOfLen_iff a xBits).mpr (by simp [xBits])
    refine ⟨rgClause a b xBits (finBoolToList b (F (listToFinBool a xBits))),
      List.mem_map_of_mem hx_mem, (rgClause_eval_false_iff a b _ _ assign).mpr ⟨?_, ?_⟩⟩
    · intro i hi
      simp only [xBits, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
        Option.map_some, Option.getD_some]
    · intro j hj
      have hfun_eq : listToFinBool a xBits = fun i : Fin a => assign i.val := by
        funext i
        simp only [listToFinBool, xBits, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_range i.isLt, Option.map_some, Option.getD_some]
      rw [hfun_eq, finBoolToList_getD b _ j hj]
      exact hsat ⟨j, hj⟩

/-- **SB '22 Definition 19 & Lemma 20 (`rgGadget`):**
Every non-constant Boolean function `F : (Fin a → Bool) → (Fin b → Bool)` produces a valid
`Sigma2Gadget` `RG^F_{a,b}` with unique winning strategy `F` and `HasDisjointWinningPair`. -/
def rgGadget (a b : Nat) (F : (Fin a → Bool) → (Fin b → Bool))
    (hnc : ∃ x₀ x₁ : Fin a → Bool, F x₀ ≠ F x₁) : Sigma2Gadget where
  varsX := List.range a
  varsU := (List.range b).map (a + ·)
  matrix := rgMatrix a b F
  nodup_vars := by
    refine List.nodup_append.mpr ⟨List.nodup_range,
      nodup_map_of_inj List.nodup_range (fun i j hij => by omega),
      fun x hx y hy hxy => ?_⟩
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
    have := List.mem_range.mp hx
    omega
  wf_matrix := fun c hc l hl => by
    obtain ⟨xBits, _, rfl⟩ := List.mem_map.mp hc
    rcases List.mem_append.mp hl with h1 | h2
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h1
      exact List.mem_append_left _ hi
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h2
      exact List.mem_append_right _ (List.mem_map_of_mem hj)
  nonTaut_matrix := fun c hc => by
    obtain ⟨xBits, _, rfl⟩ := List.mem_map.mp hc
    exact rgClause_nonTaut a b _ _
  is_false := fun e => by
    let u : QAssign := fun v =>
      if h : a ≤ v ∧ v < a + b then F (fun i : Fin a => e i.val) ⟨v - a, by omega⟩ else false
    refine ⟨u, (rgMatrix_eval_false_iff a b F _).mpr fun j => ?_⟩
    have hj_in : a + j.val ∈ (List.range b).map (a + ·) :=
      List.mem_map_of_mem (List.mem_range.mpr j.isLt)
    have hfun : (fun i : Fin a => combineSigma2 ((List.range b).map (a + ·)) e u i.val) =
        fun i : Fin a => e i.val := by
      funext i
      have hnin : i.val ∉ (List.range b).map (a + ·) := by
        intro hm; obtain ⟨k, _, hk⟩ := List.mem_map.mp hm; omega
      simp [combineSigma2, hnin]
    rw [hfun]
    dsimp only [combineSigma2, u]
    rw [decide_eq_true hj_in]
    simp only [↓reduceIte]
    split_ifs with h
    · simp only [Nat.add_sub_cancel_left, Fin.eta]
    · exact False.elim (h ⟨Nat.le_add_right _ _, by omega⟩)
  no_const := fun u => by
    obtain ⟨x₀, x₁, hne⟩ := hnc
    let uFn : Fin b → Bool := fun j => u (a + j.val)
    let pickX : Fin a → Bool := if F x₀ = uFn then x₁ else x₀
    have hneq : F pickX ≠ uFn := by
      dsimp only [pickX]
      by_cases h0 : F x₀ = uFn
      · simp only [h0, ↓reduceIte]
        intro h1; exact hne (h0.trans h1.symm)
      · simp only [h0, ↓reduceIte]; exact h0
    let e : QAssign := fun v => if h : v < a then pickX ⟨v, h⟩ else false
    refine ⟨e, ?_⟩
    cases hev : evalMatrix (rgMatrix a b F) (combineSigma2 ((List.range b).map (a + ·)) e u) with
    | true => rfl
    | false =>
        exfalso
        have hsat := (rgMatrix_eval_false_iff a b F _).mp hev
        apply hneq
        funext j
        have hj := hsat j
        have hj_in : a + j.val ∈ (List.range b).map (a + ·) :=
          List.mem_map_of_mem (List.mem_range.mpr j.isLt)
        have hfun : (fun i : Fin a => combineSigma2 ((List.range b).map (a + ·)) e u i.val) =
            pickX := by
          funext i
          have hnin : i.val ∉ (List.range b).map (a + ·) := by
            intro hm; obtain ⟨k, _, hk⟩ := List.mem_map.mp hm; omega
          simp [combineSigma2, hnin, e, i.isLt]
        rw [hfun] at hj
        simp only [combineSigma2, decide_eq_true hj_in, ↓reduceIte] at hj
        exact hj.symm

/-- **SB '22 Lemma 20 (Properties of `RG^F_{a,b}`):**
Every `rgGadget a b F hnc` has unique winning universal response `F`, satisfies
`HasDisjointWinningPair`, has `2 ^ a` clauses of width `a + b`, and has `2 ≤ qbfCost` and
`2 ≤ qbfTotalCost`. -/
theorem sb22_lemma20_rgGadget (a b : Nat) (F : (Fin a → Bool) → (Fin b → Bool))
    (hnc : ∃ x₀ x₁ : Fin a → Bool, F x₀ ≠ F x₁) :
    let g := rgGadget a b F hnc
    evalPCNF g.toPCNF = false ∧
    HasDisjointWinningPair g ∧
    g.matrix.length = 2 ^ a ∧
    (∀ c ∈ g.matrix, c.length = a + b) ∧
    2 ≤ qbfCost g.toPCNF ∧ 2 ≤ qbfTotalCost g.toPCNF := by
  intro g
  have hfal : evalPCNF g.toPCNF = false := g.evalPCNF_eq_false
  have huniq : ∀ e u : QAssign, evalMatrix g.matrix (combineSigma2 g.varsU e u) = false →
      g.varsU.map u = finBoolToList b (F (fun i : Fin a => e i.val)) := by
    intro e u hcf
    have hsat := (rgMatrix_eval_false_iff a b F _).mp hcf
    have hfun : (fun i : Fin a => combineSigma2 g.varsU e u i.val) = fun i : Fin a => e i.val := by
      funext i
      have hnin : i.val ∉ g.varsU := by
        intro hm; obtain ⟨k, _, hk⟩ := List.mem_map.mp hm; omega
      simp [combineSigma2, hnin]
    rw [hfun] at hsat
    dsimp only [g, rgGadget, finBoolToList]
    rw [List.map_map]
    refine List.ext_getElem (by simp) fun j hj1 _ => ?_
    simp only [List.length_map, List.length_range] at hj1
    simp only [List.getElem_map, List.getElem_range, List.getElem_finRange, Function.comp_apply]
    have h1 := hsat ⟨j, hj1⟩
    have hj_in : a + j ∈ g.varsU := List.mem_map_of_mem (List.mem_range.mpr hj1)
    simpa only [combineSigma2, decide_eq_true hj_in, ↓reduceIte, Fin.cast_mk] using h1
  have hdisj : HasDisjointWinningPair g := hasDisjointWinningPair_of_unique_winning g _ huniq
  have hcost2 : 2 ≤ qbfCost g.toPCNF := by
    obtain ⟨x₀, x₁, hne⟩ := hnc
    let e₀ : QAssign := fun v => if h : v < a then x₀ ⟨v, h⟩ else false
    let e₁ : QAssign := fun v => if h : v < a then x₁ ⟨v, h⟩ else false
    let sp : Sigma3Split g.toPCNF := ⟨g.varsX, g.varsU, [], by simp [Sigma2Gadget.toPCNF, sigma2Prefix]⟩
    have hub : univBlocks g.toPCNF.qprefix = [g.varsU] := univBlocks_sigma3 sp g.varsU_ne_nil
    have hforce : ∀ S : UnivStrategy g.toPCNF, S.falsifies →
        ∀ e ∈ [e₀, e₁],
          strategyBlockResponse S g.varsU e = finBoolToList b (F (fun i : Fin a => e i.val)) := by
      intro S hS e _
      have hplay : evalMatrix g.matrix (combineSigma2 g.varsU e (fun u => S.resp u e)) = false := by
        rw [← hS e]
        apply evalMatrix_congr
        intro c hc l hl
        dsimp only [combineSigma2, UnivStrategy.playAssign]
        by_cases hu : l.var ∈ g.varsU
        · rw [(g.quantOf_vars.2 l.var hu).2]; simp [hu]
        · have hx : l.var ∈ g.varsX := (List.mem_append.mp (g.wf_matrix c hc l hl)).resolve_right hu
          rw [(g.quantOf_vars.1 l.var hx).2]; simp [hu]
      exact huniq e (fun u => S.resp u e) hplay
    have hdist : ∀ i j : Fin ([e₀, e₁] : List QAssign).length, i ≠ j →
        finBoolToList b (F (fun k : Fin a => ([e₀, e₁][i.val]'i.isLt) k.val)) ≠
        finBoolToList b (F (fun k : Fin a => ([e₀, e₁][j.val]'j.isLt) k.val)) := by
      have hfn0 : (fun k : Fin a => e₀ k.val) = x₀ := by funext k; simp [e₀, k.isLt]
      have hfn1 : (fun k : Fin a => e₁ k.val) = x₁ := by funext k; simp [e₁, k.isLt]
      have hfin_inj : ∀ f₁ f₂ : Fin b → Bool, finBoolToList b f₁ = finBoolToList b f₂ → f₁ = f₂ := by
        intro f₁ f₂ heq; funext j
        have hget := congrArg (fun l => l.getD j.val false) heq
        rwa [finBoolToList_getD b f₁ j.val j.isLt, finBoolToList_getD b f₂ j.val j.isLt] at hget
      intro i j hij heq
      rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩
      have hiv' : iv = 0 ∨ iv = 1 := by simp at hiv; omega
      have hjv' : jv = 0 ∨ jv = 1 := by simp at hjv; omega
      rcases hiv' with rfl | rfl <;> rcases hjv' with rfl | rfl
      · exact hij rfl
      · exact hne (by simpa [hfn0, hfn1] using hfin_inj _ _ heq)
      · exact hne (by simpa [hfn0, hfn1] using (hfin_inj _ _ heq).symm)
      · exact hij rfl
    exact (qbfCost_mono_of_unique_response hfal (hub ▸ List.mem_cons_self) [e₀, e₁]
      (fun e => finBoolToList b (F (fun k : Fin a => e k.val))) hforce hdist).2
  exact ⟨hfal, hdisj, rgMatrix_length a b F, fun c hc => rgMatrix_clause_length a b F hc,
    hcost2, Nat.le_trans hcost2 (qbfCost_le_qbfTotalCost g.toPCNF)⟩

/-- Enumerate all `m`-entry tables with values in `wordsOfLen b` (canonical encoding of all
functions `{0, 1}^a → {0, 1}^b` when `m = 2 ^ a`). -/
def allFnTables (b : Nat) : Nat → List (List (List Bool))
  | 0 => [[]]
  | m + 1 => (wordsOfLen b).flatMap fun row => (allFnTables b m).map (row :: ·)

/-- Exact length of `allFnTables b m`: `(2 ^ b) ^ m`. -/
theorem allFnTables_length (b : Nat) : ∀ m : Nat, (allFnTables b m).length = (2 ^ b) ^ m
  | 0 => rfl
  | m + 1 => by
      dsimp only [allFnTables]
      have hflat : ∀ (xs : List (List Bool)) (ys : List (List (List Bool))),
          (xs.flatMap fun r => ys.map (r :: ·)).length = xs.length * ys.length := by
        intro xs ys
        induction xs with
        | nil => simp
        | cons x xs ih =>
            rw [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons,
              Nat.succ_mul, Nat.add_comm]
      rw [hflat, wordsOfLen_length, allFnTables_length b m, Nat.pow_succ, Nat.mul_comm]

/-- Check whether a nonempty table of Boolean vectors is constant across all entries. -/
def isConstFnTable : List (List Bool) → Bool
  | [] => true
  | r :: rs => rs.all (· == r)

/-- All non-constant Boolean functions `{0, 1}^a → {0, 1}^b` as canonical truth tables. -/
def nonConstBoolFns (a b : Nat) : List (List (List Bool)) :=
  (allFnTables b (2 ^ a)).filter fun tbl => !isConstFnTable tbl

private theorem countP_const_allFnTables (b : Nat) (m : Nat) (r : List Bool) (hr : r ∈ wordsOfLen b) :
    (allFnTables b m).countP (fun tbl => tbl.all (· == r)) = 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
      have hflat_cp : ∀ (xs : List (List Bool)) (p : List (List Bool) → Bool),
          (xs.flatMap fun row => (allFnTables b m).map (row :: ·)).countP p =
          (xs.map fun row => ((allFnTables b m).map (row :: ·)).countP p).sum := by
        intro xs p
        induction xs with
        | nil => rfl
        | cons x xs ihx => rw [List.flatMap_cons, List.countP_append, ihx, List.map_cons, List.sum_cons]
      dsimp only [allFnTables]
      rw [hflat_cp]
      have hrow : ∀ row : List Bool,
          ((allFnTables b m).map (row :: ·)).countP (fun tbl => tbl.all (· == r)) =
          if row = r then 1 else 0 := by
        intro row
        rw [List.countP_map]
        by_cases hrr : row = r
        · subst hrr
          simpa only [Function.comp_def, List.all_cons, beq_self_eq_true, Bool.true_and, ↓reduceIte]
            using ih
        · have hne : (row == r) = false := beq_false_of_ne hrr
          simp only [Function.comp_def, List.all_cons, hne, Bool.false_and, hrr, ↓reduceIte]
          clear * -
          induction (allFnTables b m) with
          | nil => rfl
          | cons _ _ ihl => simp [ihl]
      have hsum : ∀ (xs : List (List Bool)), xs.Nodup → r ∈ xs →
          (xs.map fun row => if row = r then 1 else 0).sum = 1 := by
        intro xs hnd hmem
        induction xs with
        | nil => cases hmem
        | cons x xs ihx =>
            obtain ⟨hx_nin, hxs_nd⟩ := List.nodup_cons.mp hnd
            simp only [List.map_cons, List.sum_cons]
            rcases List.mem_cons.mp hmem with rfl | hmem'
            · simp only [↓reduceIte]
              have hzero : ∀ (ys : List (List Bool)), r ∉ ys →
                  (ys.map fun row => if row = r then 1 else 0).sum = 0 := by
                intro ys hnin
                induction ys with
                | nil => rfl
                | cons y ys ihy =>
                    have hne : y ≠ r := fun h => hnin (h ▸ List.mem_cons_self)
                    simp [hne, ihy (fun hm => hnin (List.mem_cons_of_mem _ hm))]
              rw [hzero xs hx_nin]
            · have hne : x ≠ r := fun h => hx_nin (h ▸ hmem')
              simp only [hne, ↓reduceIte, Nat.zero_add]
              exact ihx hxs_nd hmem'
      rw [List.map_congr_left (fun row _ => hrow row)]
      exact hsum (wordsOfLen b) (wordsOfLen_nodup b) hr

/-- **Exact `F_{a,b}`-Gadget Count (`[SB22-E2]`):**
For all `a, b : Nat`, the number of non-constant functions `{0, 1}^a → {0, 1}^b` is exactly
`(2 ^ b) ^ (2 ^ a) - 2 ^ b`. In particular, for `a = 2, b = 1` (`Example 23`), there are **`14`**
non-constant `F_{2,1}`-gadgets (not `16`), and for transposed `F_{1,2}` (`a = 1, b = 2`) there are
**`12`** (not `16`). -/
theorem sb22_e2_exact_fab_count (a b : Nat) :
    (nonConstBoolFns a b).length = (2 ^ b) ^ (2 ^ a) - 2 ^ b := by
  have hm_pos : 0 < 2 ^ a := Nat.two_pow_pos a
  obtain ⟨m, hm⟩ : ∃ m, 2 ^ a = m + 1 := ⟨2 ^ a - 1, by omega⟩
  dsimp only [nonConstBoolFns]
  rw [← List.countP_eq_length_filter, hm]
  have hconst_cnt : (allFnTables b (m + 1)).countP isConstFnTable = 2 ^ b := by
    have hflat_cp : ∀ (xs : List (List Bool)) (p : List (List Bool) → Bool),
        (xs.flatMap fun row => (allFnTables b m).map (row :: ·)).countP p =
        (xs.map fun row => ((allFnTables b m).map (row :: ·)).countP p).sum := by
      intro xs p
      induction xs with
      | nil => rfl
      | cons x xs ihx => rw [List.flatMap_cons, List.countP_append, ihx, List.map_cons, List.sum_cons]
    dsimp only [allFnTables]
    rw [hflat_cp]
    have hrow : ∀ r ∈ wordsOfLen b,
        ((allFnTables b m).map (r :: ·)).countP isConstFnTable = 1 := by
      intro r hr
      rw [List.countP_map]
      exact countP_const_allFnTables b m r hr
    have hsum_ones : ∀ k : Nat, (List.replicate k (1 : Nat)).sum = k := by
      intro k; induction k with
      | zero => rfl
      | succ k ihk => simp only [List.replicate_succ, List.sum_cons, ihk]; omega
    rw [List.map_congr_left hrow, List.map_const', hsum_ones, wordsOfLen_length]
  have htot := List.length_eq_countP_add_countP isConstFnTable (l := allFnTables b (m + 1))
  have hneg : (allFnTables b (m + 1)).countP (fun tbl => !isConstFnTable tbl) =
      (allFnTables b (m + 1)).countP (fun a => decide (¬ isConstFnTable a = true)) := by
    congr 1; funext tbl; cases isConstFnTable tbl <;> rfl
  rw [allFnTables_length b (m + 1), hconst_cnt, ← hneg] at htot
  omega

/-- Concrete `[SB22-E2]` kernel-checked arithmetic witnesses (`14` `F_{2,1}`-gadgets, `12`
transposed `F_{1,2}`-gadgets, `2` `F_{1,1}`-gadgets, refuting `16`). -/
theorem sb22_e2_concrete_counts :
    (nonConstBoolFns 2 1).length = 14 ∧
    (nonConstBoolFns 2 1).length ≠ 16 ∧
    (nonConstBoolFns 1 2).length = 12 ∧
    (nonConstBoolFns 1 2).length ≠ 16 ∧
    (nonConstBoolFns 1 1).length = 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [sb22_e2_exact_fab_count] <;> decide

/-- **Example 10 (Equality Gadget `EQ`):** `∃ x_0 ∀ u_1 · {{x_0, u_1}, {¬x_0, ¬u_1}}` (`RG^{id}_{1,1}`). -/
def eqGadget : Sigma2Gadget :=
  rgGadget 1 1 (fun x => x) ⟨fun _ => false, fun _ => true, fun h => by
    have := congrFun h ⟨0, by decide⟩; cases this⟩

/-- **Example 11 (XOR Gadget `XOR`):** `∃ x_0 x_1 ∀ u_2 · (x_0 ⊕ x_1) ≠ u_2` (`RG^{⊕}_{2,1}`). -/
def xorGadget : Sigma2Gadget :=
  rgGadget 2 1 (fun x _ => xor (x ⟨0, by decide⟩) (x ⟨1, by decide⟩))
    ⟨fun _ => false, fun i => decide (i.val = 0), fun h => by
      have := congrFun h ⟨0, by decide⟩; simp at this⟩

/-- Both `eqGadget` and `xorGadget` satisfy `HasDisjointWinningPair`. -/
theorem eqGadget_xorGadget_disjoint :
    HasDisjointWinningPair eqGadget ∧ HasDisjointWinningPair xorGadget :=
  ⟨hasDisjointWinningPair_of_univ_singleton eqGadget rfl,
   hasDisjointWinningPair_of_univ_singleton xorGadget rfl⟩

/-! ## Section 3: Gadget Composition (`chiGadgetCompose`), `Lemma 13`, Helly Bound, `Theorem 12`, & `[SB22-E5]` -/

/-- Rename every literal variable in a clause by `f : Nat → Nat`. -/
def renameClause (f : Nat → Nat) (c : QClause) : QClause :=
  c.map fun l => ⟨f l.var, l.sign⟩

/-- Semantic evaluation of a renamed matrix pulls back along `f`. -/
theorem evalMatrix_map_rename (f : Nat → Nat) (cs : List QClause) (a : QAssign) :
    evalMatrix (cs.map (renameClause f)) a = evalMatrix cs (fun v => a (f v)) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
      dsimp only [evalMatrix] at ih ⊢
      rw [List.map_cons, List.all_cons, List.all_cons, ih]
      congr 1
      induction c with
      | nil => rfl
      | cons l ls ihl =>
          dsimp only [renameClause, QClause.eval, QLit.eval] at ihl ⊢
          simp only [List.map_cons, List.any_cons]
          rw [ihl]

/-- Rename a `Sigma2Gadget` by an injective map `f : Nat → Nat`, preserving all gadget properties. -/
def renameGadget (f : Nat → Nat) (hinj : ∀ a b, f a = f b → a = b) (g : Sigma2Gadget) : Sigma2Gadget where
  varsX := g.varsX.map f
  varsU := g.varsU.map f
  matrix := g.matrix.map (renameClause f)
  nodup_vars := by
    rw [← List.map_append]
    exact nodup_map_of_inj g.nodup_vars hinj
  wf_matrix := fun c hc l hl => by
    obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
    obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.mp hl
    rw [← List.map_append]
    exact List.mem_map_of_mem (g.wf_matrix c₀ hc₀ l₀ hl₀)
  nonTaut_matrix := fun c hc => by
    obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
    have hnt₀ := g.nonTaut_matrix c₀ hc₀
    cases ht : isTautology (renameClause f c₀) with
    | false => simp [isNonTaut, ht]
    | true =>
        exfalso
        obtain ⟨l, hl, hcomp⟩ := List.any_eq_true.mp ht
        obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.mp hl
        obtain ⟨l₁, hl₁, hl₁_eq⟩ := List.mem_map.mp (of_decide_eq_true hcomp)
        have hv_eq : l₁.var = l₀.var := hinj l₁.var l₀.var (congrArg QLit.var hl₁_eq)
        have hs_eq : l₁.sign = !l₀.sign := congrArg QLit.sign hl₁_eq
        have hl₁_is : l₁ = ⟨l₀.var, !l₀.sign⟩ := by cases l₁; dsimp at hv_eq hs_eq; subst hv_eq hs_eq; rfl
        exact nonTaut_no_complementary hnt₀ hl₀ (hl₁_is ▸ hl₁)
  is_false := fun e => by
    obtain ⟨u₀, hu₀⟩ := g.is_false (fun v => e (f v))
    let u : QAssign := fun w =>
      match g.varsU.find? (fun v => f v == w) with
      | some v => u₀ v
      | none => false
    refine ⟨u, ?_⟩
    rw [evalMatrix_map_rename]
    have hcongr : evalMatrix g.matrix (fun v => combineSigma2 (g.varsU.map f) e u (f v)) =
        evalMatrix g.matrix (combineSigma2 g.varsU (fun v => e (f v)) u₀) := by
      apply evalMatrix_congr
      intro _ _ l _
      dsimp only [combineSigma2]
      by_cases hv : l.var ∈ g.varsU
      · have hfv : f l.var ∈ g.varsU.map f := List.mem_map_of_mem hv
        simp only [decide_eq_true hv, decide_eq_true hfv, ↓reduceIte, u]
        cases hfd : g.varsU.find? (fun v => f v == f l.var) with
        | none =>
            exfalso
            have hn := List.find?_eq_none.mp hfd l.var hv
            simp at hn
        | some v =>
            have hfv_eq := beq_iff_eq.mp (List.find?_some (p := fun v => f v == f l.var) hfd)
            rw [hinj v l.var hfv_eq]
      · have hfv : f l.var ∉ g.varsU.map f := by
          intro hm; obtain ⟨v, hv', hfv'⟩ := List.mem_map.mp hm
          exact hv (hinj v l.var hfv' ▸ hv')
        simp only [decide_eq_false hv, decide_eq_false hfv, Bool.false_eq_true, ↓reduceIte]
    rw [hcongr, hu₀]
  no_const := fun u => by
    obtain ⟨e₀, he₀⟩ := g.no_const (fun v => u (f v))
    let e : QAssign := fun w =>
      match g.varsX.find? (fun v => f v == w) with
      | some v => e₀ v
      | none => false
    refine ⟨e, ?_⟩
    rw [evalMatrix_map_rename]
    have hcongr : evalMatrix g.matrix (fun v => combineSigma2 (g.varsU.map f) e u (f v)) =
        evalMatrix g.matrix (combineSigma2 g.varsU e₀ (fun v => u (f v))) := by
      apply evalMatrix_congr
      intro c hc l hl
      dsimp only [combineSigma2]
      by_cases hv : l.var ∈ g.varsU
      · have hfv : f l.var ∈ g.varsU.map f := List.mem_map_of_mem hv
        simp only [decide_eq_true hv, decide_eq_true hfv, ↓reduceIte]
      · have hfv : f l.var ∉ g.varsU.map f := by
          intro hm; obtain ⟨v, hv', hfv'⟩ := List.mem_map.mp hm
          exact hv (hinj v l.var hfv' ▸ hv')
        have hlx : l.var ∈ g.varsX :=
          (List.mem_append.mp (g.wf_matrix c hc l hl)).resolve_right hv
        simp only [decide_eq_false hv, decide_eq_false hfv, Bool.false_eq_true, ↓reduceIte, e]
        cases hfd : g.varsX.find? (fun v => f v == f l.var) with
        | none =>
            exfalso
            have hn := List.find?_eq_none.mp hfd l.var hlx
            simp at hn
        | some v =>
            have hfv_eq := beq_iff_eq.mp (List.find?_some (p := fun v => f v == f l.var) hfd)
            rw [hinj v l.var hfv_eq]
    rw [hcongr, he₀]

/-- Renaming a `Sigma2Gadget` preserves `HasHellyHittingSet` identically. -/
theorem renameGadget_hasHellyHittingSet (f : Nat → Nat) (hinj : ∀ a b, f a = f b → a = b)
    {g : Sigma2Gadget} {k : Nat} (hk : HasHellyHittingSet g k) :
    HasHellyHittingSet (renameGadget f hinj g) k := by
  obtain ⟨hk2, es, hlen, hhit⟩ := hk
  let liftE (e₀ : QAssign) : QAssign := fun w =>
    match g.varsX.find? (fun v => f v == w) with
    | some v => e₀ v
    | none => false
  refine ⟨hk2, es.map liftE, by rw [List.length_map, hlen], fun u => ?_⟩
  obtain ⟨e₀, he₀_mem, he₀_sat⟩ := hhit (fun v => u (f v))
  refine ⟨liftE e₀, List.mem_map_of_mem he₀_mem, ?_⟩
  dsimp only [renameGadget]
  rw [evalMatrix_map_rename, ← he₀_sat]
  apply evalMatrix_congr
  intro c hc l hl
  dsimp only [combineSigma2]
  by_cases hv : l.var ∈ g.varsU
  · have hfv : f l.var ∈ g.varsU.map f := List.mem_map_of_mem hv
    simp only [decide_eq_true hv, decide_eq_true hfv, ↓reduceIte]
  · have hfv : f l.var ∉ g.varsU.map f := by
      intro hm; obtain ⟨v, hv', hfv'⟩ := List.mem_map.mp hm
      exact hv (hinj v l.var hfv' ▸ hv')
    have hlx : l.var ∈ g.varsX :=
      (List.mem_append.mp (g.wf_matrix c hc l hl)).resolve_right hv
    simp only [decide_eq_false hv, decide_eq_false hfv, Bool.false_eq_true, ↓reduceIte, liftE]
    cases hfd : g.varsX.find? (fun v => f v == f l.var) with
    | none =>
        exfalso
        have hn := List.find?_eq_none.mp hfd l.var hlx
        simp at hn
    | some v =>
        have hfv_eq := beq_iff_eq.mp (List.find?_some (p := fun v => f v == f l.var) hfd)
        rw [hinj v l.var hfv_eq]

/-- A sequence of `n` pairwise variable-disjoint `Sigma2Gadget`s (`Φ_n = (ϕ_0, ..., ϕ_{n-1})`). -/
structure DisjointGadgetFamily (n : Nat) where
  -- Gadget `ϕ_i` for each `i : Fin n`.
  gadgets : Fin n → Sigma2Gadget
  -- Distinct gadgets share zero variables across their `X` and `U` blocks.
  disjoint : ∀ i j : Fin n, i ≠ j →
    ∀ v ∈ (gadgets i).varsX ++ (gadgets i).varsU,
      v ∉ (gadgets j).varsX ++ (gadgets j).varsU

/-- Combined existential variable block `X_0 ++ ⋯ ++ X_{n-1}` of a `DisjointGadgetFamily n`. -/
def DisjointGadgetFamily.allVarsX {n : Nat} (Φ : DisjointGadgetFamily n) : List Nat :=
  (List.finRange n).flatMap fun i => (Φ.gadgets i).varsX

/-- Combined universal variable block `U_0 ++ ⋯ ++ U_{n-1}` of a `DisjointGadgetFamily n`. -/
def DisjointGadgetFamily.allVarsU {n : Nat} (Φ : DisjointGadgetFamily n) : List Nat :=
  (List.finRange n).flatMap fun i => (Φ.gadgets i).varsU

/-- Clause product `φ × C := {B ++ C | B ∈ φ}` (`Section 3.3`). -/
def clauseProduct (φ : List QClause) (C : QClause) : List QClause :=
  φ.map (· ++ C)

/-- Semantic evaluation of `clauseProduct φ C`: satisfied iff `C` is satisfied or all of `φ` is. -/
theorem evalMatrix_clauseProduct (φ : List QClause) (C : QClause) (a : QAssign) :
    evalMatrix (clauseProduct φ C) a = (QClause.eval C a || evalMatrix φ a) := by
  induction φ with
  | nil => simp [clauseProduct, evalMatrix]
  | cons B Bs ih =>
      simp only [clauseProduct, List.map_cons, evalMatrix, List.all_cons, eval_append_clause] at ih ⊢
      rw [ih]
      cases QClause.eval C a <;> cases QClause.eval B a <;> cases evalMatrix Bs a <;> rfl

/-- Helper: variables in `Φ.allVarsX ++ Φ.allVarsU` are duplicate-free. -/
theorem DisjointGadgetFamily.nodup_XU {n : Nat} (Φ : DisjointGadgetFamily n) :
    (Φ.allVarsX ++ Φ.allVarsU).Nodup := by
  have hflat_nd : ∀ (is : List (Fin n)) (sel : Fin n → List Nat),
      is.Nodup →
      (∀ i : Fin n, (sel i).Nodup) →
      (∀ i j : Fin n, i ≠ j → ∀ v ∈ sel i, v ∉ sel j) →
      (is.flatMap sel).Nodup := by
    intro is sel his hnd hdis
    induction is with
    | nil => exact List.nodup_nil
    | cons i rest ih =>
        obtain ⟨hi_nin, hrest_nd⟩ := List.nodup_cons.mp his
        rw [List.flatMap_cons]
        refine List.nodup_append.mpr ⟨hnd i, ih hrest_nd, fun a ha b hb hab => ?_⟩
        obtain ⟨j, hj_mem, hbj⟩ := List.mem_flatMap.mp hb
        have hij : i ≠ j := fun h => hi_nin (h ▸ hj_mem)
        exact hdis i j hij a ha (hab ▸ hbj)
  have hndX : Φ.allVarsX.Nodup :=
    hflat_nd (List.finRange n) (fun i => (Φ.gadgets i).varsX) (List.nodup_finRange n)
      (fun i => (List.nodup_append.mp (Φ.gadgets i).nodup_vars).1)
      (fun i j hij v hv hm => Φ.disjoint i j hij v (List.mem_append_left _ hv)
        (List.mem_append_left _ hm))
  have hndU : Φ.allVarsU.Nodup :=
    hflat_nd (List.finRange n) (fun i => (Φ.gadgets i).varsU) (List.nodup_finRange n)
      (fun i => (List.nodup_append.mp (Φ.gadgets i).nodup_vars).2.1)
      (fun i j hij v hv hm => Φ.disjoint i j hij v (List.mem_append_right _ hv)
        (List.mem_append_right _ hm))
  refine List.nodup_append.mpr ⟨hndX, hndU, fun a ha b hb hab => ?_⟩
  obtain ⟨i, _, hai⟩ := List.mem_flatMap.mp ha
  obtain ⟨j, _, hbj⟩ := List.mem_flatMap.mp hb
  by_cases hij : i = j
  · subst hij
    exact (List.nodup_append.mp (Φ.gadgets i).nodup_vars).2.2 a hai b hbj hab
  · exact Φ.disjoint i j hij a (List.mem_append_left _ hai) (List.mem_append_right _ (hab ▸ hbj))

/-- **SB '22 Theorem 12 Composition (`chiGadgetCompose`):**
Combines a variable-disjoint gadget family `Φ : DisjointGadgetFamily n` with a propositional CNF
`χ = cs ++ ds` (`cs.length = n`) over disjoint existential variables `varsT` into the closed
`Σ^b_3` QBF `∃ X_0…X_{n-1} ∀ U_0…U_{n-1} ∃ varsT · (⋃_{i < n} (φ_i × C_i)) ∪ ds`. -/
def chiGadgetCompose {n : Nat} (Φ : DisjointGadgetFamily n) (cs ds : List QClause)
    (hcs_len : cs.length = n) (varsT : List Nat) (hndT : varsT.Nodup)
    (hdisjT : ∀ v ∈ Φ.allVarsX ++ Φ.allVarsU, v ∉ varsT)
    (hwf_chi : ∀ c ∈ cs ++ ds, ∀ l ∈ c, l.var ∈ varsT) : PCNF where
  qprefix :=
    Φ.allVarsX.map (Quant.exist, ·) ++
    Φ.allVarsU.map (Quant.univ, ·) ++
    varsT.map (Quant.exist, ·)
  matrix :=
    ((List.finRange n).flatMap fun i =>
      clauseProduct (Φ.gadgets i).matrix (cs[i.val]'(hcs_len ▸ i.isLt))) ++ ds
  wf_prefix := by
    change (prefixVars (Φ.allVarsX.map (Quant.exist, ·) ++ Φ.allVarsU.map (Quant.univ, ·) ++
      varsT.map (Quant.exist, ·))).Nodup
    have hmap : prefixVars (Φ.allVarsX.map (Quant.exist, ·) ++ Φ.allVarsU.map (Quant.univ, ·) ++
        varsT.map (Quant.exist, ·)) = (Φ.allVarsX ++ Φ.allVarsU) ++ varsT := by
      simp only [prefixVars, List.map_append, List.map_map]
      congr 1
      · congr 1 <;> exact List.map_id'' (fun _ => rfl) _
      · exact List.map_id'' (fun _ => rfl) _
    rw [hmap]
    exact List.nodup_append.mpr ⟨Φ.nodup_XU, hndT, fun a ha b hb hab => hdisjT a ha (hab ▸ hb)⟩
  wf_matrix := fun c hc l hl => by
    change l.var ∈ prefixVars _
    have hmap : prefixVars (Φ.allVarsX.map (Quant.exist, ·) ++ Φ.allVarsU.map (Quant.univ, ·) ++
        varsT.map (Quant.exist, ·)) = (Φ.allVarsX ++ Φ.allVarsU) ++ varsT := by
      simp only [prefixVars, List.map_append, List.map_map]
      congr 1
      · congr 1 <;> exact List.map_id'' (fun _ => rfl) _
      · exact List.map_id'' (fun _ => rfl) _
    rw [hmap]
    rcases List.mem_append.mp hc with hprod | hds
    · obtain ⟨i, _, hci⟩ := List.mem_flatMap.mp hprod
      obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hci
      rcases List.mem_append.mp hl with hlB | hlC
      · rcases List.mem_append.mp ((Φ.gadgets i).wf_matrix B hB l hlB) with hX | hU
        · exact List.mem_append_left _ (List.mem_append_left _
            (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hX⟩))
        · exact List.mem_append_left _ (List.mem_append_right _
            (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hU⟩))
      · exact List.mem_append_right _
          (hwf_chi _ (List.mem_append_left ds (List.getElem_mem (hcs_len ▸ i.isLt))) l hlC)
    · exact List.mem_append_right _ (hwf_chi c (List.mem_append_right cs hds) l hl)

/-- Canonical `Sigma3Split` for `chiGadgetCompose`. -/
def chiGadgetComposeSplit {n : Nat} (Φ : DisjointGadgetFamily n) (cs ds : List QClause)
    (hcs_len : cs.length = n) (varsT : List Nat) (hndT : varsT.Nodup)
    (hdisjT : ∀ v ∈ Φ.allVarsX ++ Φ.allVarsU, v ∉ varsT)
    (hwf_chi : ∀ c ∈ cs ++ ds, ∀ l ∈ c, l.var ∈ varsT) :
    Sigma3Split (chiGadgetCompose Φ cs ds hcs_len varsT hndT hdisjT hwf_chi) where
  varsX := Φ.allVarsX
  varsU := Φ.allVarsU
  varsT := varsT
  qprefix_eq := rfl

private theorem evalMatrix_append_sb22 (m₁ m₂ : List QClause) (a : QAssign) :
    evalMatrix (m₁ ++ m₂) a = (evalMatrix m₁ a && evalMatrix m₂ a) := by
  simp only [evalMatrix, List.all_append]

private theorem evalMatrix_flatMap_true_iff {α : Type} (xs : List α) (f : α → List QClause)
    (a : QAssign) :
    evalMatrix (xs.flatMap f) a = true ↔ ∀ x ∈ xs, evalMatrix (f x) a = true := by
  simp only [evalMatrix, List.all_eq_true, List.mem_flatMap]
  exact ⟨fun h x hx c hc => h c ⟨x, hx, hc⟩, fun h c ⟨x, hx, hc⟩ => h x hx c hc⟩

private theorem sigma3_level_lt_X_U {Ψ : PCNF} (sp : Sigma3Split Ψ)
    {x u : Nat} (hx : x ∈ sp.varsX) (hu : u ∈ sp.varsU) :
    levelOf Ψ.qprefix x < levelOf Ψ.qprefix u := by
  have hnd := Ψ.wf_prefix
  rw [sp.qprefix_eq] at hnd
  have hpx : x ∈ prefixVars (sp.varsX.map (Quant.exist, ·)) := by
    simpa only [prefixVars, List.map_map, Function.comp_def, List.map_id'] using hx
  have hdis_xu : ∀ a ∈ sp.varsX, a ∉ sp.varsU := by
    have hmap : prefixVars (sp.varsX.map (Quant.exist, ·) ++ sp.varsU.map (Quant.univ, ·) ++
        sp.varsT.map (Quant.exist, ·)) = (sp.varsX ++ sp.varsU) ++ sp.varsT := by
      simp only [prefixVars, List.map_append, List.map_map]
      congr 1
      · congr 1 <;> exact List.map_id'' (fun _ => rfl) _
      · exact List.map_id'' (fun _ => rfl) _
    change (prefixVars _).Nodup at hnd
    rw [hmap] at hnd
    have h1 := (List.nodup_append.mp hnd).1
    intro a ha hau
    exact (List.nodup_append.mp h1).2.2 a ha a hau rfl
  have hpu : u ∉ prefixVars (sp.varsX.map (Quant.exist, ·)) := by
    simpa only [prefixVars, List.map_map, Function.comp_def, List.map_id'] using
      fun h => hdis_xu u h hu
  have hP : Ψ.qprefix = sp.varsX.map (Quant.exist, ·) ++
      (sp.varsU.map (Quant.univ, ·) ++ sp.varsT.map (Quant.exist, ·)) := by
    rw [sp.qprefix_eq, List.append_assoc]
  rw [hP, levelOf_append_left hpx, levelOf_append_right hpu]
  have hlt := levelOf_lt_length_iff_mem_vars.mpr hpx
  omega

private theorem sigma3_quantOf_blocks {Ψ : PCNF} (sp : Sigma3Split Ψ) :
    (∀ x ∈ sp.varsX, quantOf Ψ.qprefix x = some .exist) ∧
    (∀ u ∈ sp.varsU, quantOf Ψ.qprefix u = some .univ) ∧
    (∀ t ∈ sp.varsT, quantOf Ψ.qprefix t = some .exist) := by
  refine ⟨fun x hx => quantOf_eq_some_of_mem_prefix Ψ.wf_prefix ?_,
    fun u hu => quantOf_eq_some_of_mem_prefix Ψ.wf_prefix ?_,
    fun t ht => quantOf_eq_some_of_mem_prefix Ψ.wf_prefix ?_⟩
  · rw [sp.qprefix_eq]; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hx))
  · rw [sp.qprefix_eq]; exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hu))
  · rw [sp.qprefix_eq]; exact List.mem_append_right _ (List.mem_map_of_mem ht)

/-- **SB '22 Lemma 13 (Winning-Strategy Factoring & Falsity of `χ^Φ_n`):**
For any `DisjointGadgetFamily n` and critical decomposition `(cs, ds)` (`IsCriticalSet cs ds`):
1. `chiGadgetCompose` is false (`evalPCNF = false`, via combining gadget winning strategies);
2. Every winning universal strategy `S` of `chiGadgetCompose` induces a winning universal response
   on **every** gadget `i : Fin n` under **every** existential assignment `e : QAssign`. -/
theorem sb22_lemma13_winning_strategy_factors {n : Nat} (Φ : DisjointGadgetFamily n)
    (cs ds : List QClause) (hcs_len : cs.length = n) (hcrit : IsCriticalSet cs ds)
    (varsT : List Nat) (hndT : varsT.Nodup)
    (hdisjT : ∀ v ∈ Φ.allVarsX ++ Φ.allVarsU, v ∉ varsT)
    (hwf_chi : ∀ c ∈ cs ++ ds, ∀ l ∈ c, l.var ∈ varsT) :
    let Ψ := chiGadgetCompose Φ cs ds hcs_len varsT hndT hdisjT hwf_chi
    evalPCNF Ψ = false ∧
    ∀ (S : UnivStrategy Ψ), S.falsifies →
      ∀ (i : Fin n) (e : QAssign),
        evalMatrix (Φ.gadgets i).matrix
          (combineSigma2 (Φ.gadgets i).varsU e (fun u => S.resp u e)) = false := by
  intro Ψ
  let sp := chiGadgetComposeSplit Φ cs ds hcs_len varsT hndT hdisjT hwf_chi
  obtain ⟨hqX, hqU, hqT⟩ := sigma3_quantOf_blocks sp
  have hΨ_mat : Ψ.matrix =
      ((List.finRange n).flatMap fun i =>
        clauseProduct (Φ.gadgets i).matrix (cs[i.val]'(hcs_len ▸ i.isLt))) ++ ds := rfl
  have hPsi_false : evalPCNF Ψ = false := by
    rw [evalPCNF_eq_false_iff_exists_strategy]
    let respComb (u : Nat) (e : QAssign) : Bool :=
      match (List.finRange n).find? (fun i => decide (u ∈ (Φ.gadgets i).varsU)) with
      | some i => (Φ.gadgets i).pickWinU e u
      | none => false
    let S : UnivStrategy Ψ :=
      { resp := respComb
        respects_prefix := fun u _ a₁ a₂ hag => by
          dsimp only [respComb]
          cases hf : (List.finRange n).find? (fun i => decide (u ∈ (Φ.gadgets i).varsU)) with
          | none => rfl
          | some i =>
              have hu_i : u ∈ (Φ.gadgets i).varsU :=
                of_decide_eq_true (List.find?_some (p := fun i => decide (u ∈ (Φ.gadgets i).varsU)) hf)
              have hu_all : u ∈ sp.varsU := List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hu_i⟩
              apply (Φ.gadgets i).pickWinU_congr fun x hx => ?_
              have hx_all : x ∈ sp.varsX := List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hx⟩
              exact hag x (hqX x hx_all) (sigma3_level_lt_X_U sp hx_all hu_all) }
    refine ⟨S, fun e => ?_⟩
    cases hev : evalMatrix Ψ.matrix (S.playAssign e) with
    | false => rfl
    | true =>
        exfalso
        rw [hΨ_mat, evalMatrix_append_sb22, Bool.and_eq_true, evalMatrix_flatMap_true_iff] at hev
        obtain ⟨hprods, hds_sat⟩ := hev
        have hchi_sat : evalMatrix (cs ++ ds) (S.playAssign e) = true := by
          rw [evalMatrix_append_sb22, Bool.and_eq_true]
          refine ⟨(evalMatrix_eq_true_iff cs _).mpr fun c hc => ?_, hds_sat⟩
          obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hc
          let i : Fin n := ⟨idx, hcs_len ▸ hidx⟩
          have hpi := hprods i (List.mem_finRange i)
          rw [evalMatrix_clauseProduct, Bool.or_eq_true] at hpi
          have hgi_fal : evalMatrix (Φ.gadgets i).matrix (S.playAssign e) = false := by
            have hcongr : evalMatrix (Φ.gadgets i).matrix (S.playAssign e) =
                evalMatrix (Φ.gadgets i).matrix
                  (combineSigma2 (Φ.gadgets i).varsU e ((Φ.gadgets i).pickWinU e)) := by
              apply evalMatrix_congr
              intro c' hc' l hl
              dsimp only [UnivStrategy.playAssign, combineSigma2, S, respComb]
              by_cases hu : l.var ∈ (Φ.gadgets i).varsU
              · have hu_all : l.var ∈ sp.varsU := List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hu⟩
                rw [hqU l.var hu_all]
                simp only [beq_self_eq_true, decide_eq_true hu, ↓reduceIte]
                cases hf : (List.finRange n).find? (fun j => decide (l.var ∈ (Φ.gadgets j).varsU)) with
                | none =>
                    exfalso
                    have hn := List.find?_eq_none.mp hf i (List.mem_finRange i)
                    simp [hu] at hn
                | some j =>
                    have hj_u := of_decide_eq_true
                      (List.find?_some (p := fun j => decide (l.var ∈ (Φ.gadgets j).varsU)) hf)
                    have hji : j = i := by
                      by_contra hne
                      exact Φ.disjoint j i hne l.var (List.mem_append_right _ hj_u)
                        (List.mem_append_right _ hu)
                    subst hji; rfl
              · have hx : l.var ∈ (Φ.gadgets i).varsX :=
                  (List.mem_append.mp ((Φ.gadgets i).wf_matrix c' hc' l hl)).resolve_right hu
                have hx_all : l.var ∈ sp.varsX := List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hx⟩
                rw [hqX l.var hx_all]
                simp only [show (some Quant.exist == some Quant.univ) = false from rfl,
                  decide_eq_false hu, Bool.false_eq_true, ↓reduceIte]
            rw [hcongr]
            exact (Φ.gadgets i).pickWinU_falsifies e
          rcases hpi with hci | hgi
          · exact hci
          · rw [hgi_fal] at hgi; cases hgi
        rw [hcrit.1 (S.playAssign e)] at hchi_sat; cases hchi_sat
  refine ⟨hPsi_false, fun S hS i e => ?_⟩
  cases hgi : evalMatrix (Φ.gadgets i).matrix
      (combineSigma2 (Φ.gadgets i).varsU e (fun u => S.resp u e)) with
  | false => rfl
  | true =>
      exfalso
      obtain ⟨τ, hτ_cs, hτ_ds⟩ := hcrit.2 i.val (hcs_len ▸ i.isLt)
      let e' : QAssign := fun v => if decide (v ∈ varsT) then τ v else e v
      have hS_agree : ∀ u ∈ sp.varsU, S.resp u e' = S.resp u e := by
        intro u hu
        refine S.respects_prefix u (hqU u hu) e' e fun x hqx hlt => ?_
        have hx_not_T : x ∉ varsT := by
          intro hxT
          have hP : Ψ.qprefix = (sp.varsX.map (Quant.exist, ·) ++ sp.varsU.map (Quant.univ, ·)) ++
              sp.varsT.map (Quant.exist, ·) := sp.qprefix_eq
          have hu_L : u ∈ prefixVars (sp.varsX.map (Quant.exist, ·) ++ sp.varsU.map (Quant.univ, ·)) := by
            simp only [prefixVars, List.map_append, List.map_map, Function.comp_def, List.map_id']
            exact List.mem_append_right _ hu
          have hx_not_L : x ∉ prefixVars (sp.varsX.map (Quant.exist, ·) ++ sp.varsU.map (Quant.univ, ·)) := by
            simp only [prefixVars, List.map_append, List.map_map, Function.comp_def, List.map_id']
            intro hm; exact hdisjT x hm hxT
          rw [hP, levelOf_append_left hu_L, levelOf_append_right hx_not_L] at hlt
          have := levelOf_lt_length_iff_mem_vars.mpr hu_L
          omega
        simp [e', hx_not_T]
      have hplay_T : ∀ v ∈ varsT, S.playAssign e' v = τ v := by
        intro v hv
        dsimp only [UnivStrategy.playAssign]
        rw [hqT v hv]
        simp [e', hv]
      have hsat_all : evalMatrix Ψ.matrix (S.playAssign e') = true := by
        rw [hΨ_mat, evalMatrix_append_sb22, Bool.and_eq_true, evalMatrix_flatMap_true_iff]
        refine ⟨fun j _ => ?_, ?_⟩
        · rw [evalMatrix_clauseProduct, Bool.or_eq_true]
          by_cases hji : j = i
          · subst hji
            right
            rw [← hgi]
            apply evalMatrix_congr
            intro c' hc' l hl
            dsimp only [UnivStrategy.playAssign, combineSigma2]
            by_cases hu : l.var ∈ (Φ.gadgets j).varsU
            · have hu_all : l.var ∈ sp.varsU := List.mem_flatMap.mpr ⟨j, List.mem_finRange j, hu⟩
              rw [hqU l.var hu_all]
              simp only [beq_self_eq_true, decide_eq_true hu, ↓reduceIte]
              exact hS_agree l.var hu_all
            · have hx : l.var ∈ (Φ.gadgets j).varsX :=
                (List.mem_append.mp ((Φ.gadgets j).wf_matrix c' hc' l hl)).resolve_right hu
              have hx_all : l.var ∈ sp.varsX := List.mem_flatMap.mpr ⟨j, List.mem_finRange j, hx⟩
              have hx_not_T : l.var ∉ varsT := hdisjT l.var (List.mem_append_left _ hx_all)
              rw [hqX l.var hx_all]
              simp [e', hx_not_T, hu]
          · left
            have hne_val : j.val ≠ i.val := fun heq => hji (Fin.ext heq)
            have hj_cs : j.val < cs.length := hcs_len ▸ j.isLt
            rw [QClause.eval_congr fun l hl =>
              hplay_T l.var (hwf_chi _ (List.mem_append_left ds (List.getElem_mem hj_cs)) l hl)]
            exact hτ_cs j.val hj_cs hne_val
        · rw [evalMatrix_congr fun c hc l hl =>
            hplay_T l.var (hwf_chi c (List.mem_append_right cs hc) l hl)]
          exact hτ_ds
      rw [hS e'] at hsat_all; cases hsat_all

private theorem list_prod_replicate_two : ∀ n : Nat, ((List.finRange n).map fun _ => (2 : Nat)).prod = 2 ^ n
  | 0 => rfl
  | n + 1 => by
      have hlen : ((List.finRange (n + 1)).map fun _ => (2 : Nat)) = List.replicate (n + 1) 2 := by
        rw [List.map_const', List.length_finRange]
      rw [hlen, List.prod_replicate]

private theorem list_prod_replicate_one : ∀ n : Nat, ((List.finRange n).map fun _ => (1 : Nat)).prod = 1
  | 0 => rfl
  | n + 1 => by
      have hlen : ((List.finRange (n + 1)).map fun _ => (1 : Nat)) = List.replicate (n + 1) 1 := by
        rw [List.map_const', List.length_finRange]
      rw [hlen, List.prod_replicate, Nat.one_pow]

/-- Build the Cartesian product of existential play lists `es i` across disjoint `varsX` blocks
indexed by `idxs : List (Fin n)`. -/
def prodGadgetAssigns {n : Nat} (Φ : DisjointGadgetFamily n) (es : Fin n → List QAssign) :
    List (Fin n) → List QAssign
  | [] => [fun _ => false]
  | i :: rest =>
      (es i).flatMap fun e₀ =>
        (prodGadgetAssigns Φ es rest).map fun eRest =>
          fun v => if decide (v ∈ (Φ.gadgets i).varsX) then e₀ v else eRest v

private theorem prodGadgetAssigns_length {n : Nat} (Φ : DisjointGadgetFamily n)
    (es : Fin n → List QAssign) :
    ∀ is : List (Fin n),
      (prodGadgetAssigns Φ es is).length = (is.map fun i => (es i).length).prod
  | [] => rfl
  | i :: rest => by
      dsimp only [prodGadgetAssigns]
      have hflat : ∀ (xs : List QAssign) (ys : List QAssign),
          (xs.flatMap fun e₀ => ys.map fun eRest =>
            fun v => if decide (v ∈ (Φ.gadgets i).varsX) then e₀ v else eRest v).length =
          xs.length * ys.length := by
        intro xs ys
        induction xs with
        | nil => simp
        | cons x xs ih =>
            rw [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons,
              Nat.succ_mul, Nat.add_comm]
      rw [hflat, prodGadgetAssigns_length Φ es rest, List.map_cons, List.prod_cons]

private theorem countP_prodGadgetAssigns_le {n : Nat} (Φ : DisjointGadgetFamily n)
    (es : Fin n → List QAssign) (k : Fin n → Nat) (u : QAssign)
    (hkl : ∀ i : Fin n, (es i).length = k i)
    (hhit : ∀ i : Fin n, ∃ e ∈ es i, evalMatrix (Φ.gadgets i).matrix (combineSigma2 (Φ.gadgets i).varsU e u) = true) :
    ∀ (is : List (Fin n)), is.Nodup →
      (prodGadgetAssigns Φ es is).countP (fun e =>
        is.all fun i => !evalMatrix (Φ.gadgets i).matrix (combineSigma2 (Φ.gadgets i).varsU e u)) ≤
      (is.map fun i => k i - 1).prod := by
  intro is hnd
  induction is with
  | nil => simp [prodGadgetAssigns]
  | cons i rest ih =>
      obtain ⟨hi_nin, hrest_nd⟩ := List.nodup_cons.mp hnd
      dsimp only [prodGadgetAssigns]
      let pRest (e : QAssign) : Bool :=
        rest.all fun j => !evalMatrix (Φ.gadgets j).matrix (combineSigma2 (Φ.gadgets j).varsU e u)
      let pAll (e : QAssign) : Bool :=
        !evalMatrix (Φ.gadgets i).matrix (combineSigma2 (Φ.gadgets i).varsU e u) && pRest e
      change ((es i).flatMap fun e₀ => (prodGadgetAssigns Φ es rest).map fun eRest =>
          fun v => if decide (v ∈ (Φ.gadgets i).varsX) then e₀ v else eRest v).countP pAll ≤
        (k i - 1) * (rest.map fun j => k j - 1).prod
      have hflat_cp : ∀ (xs : List QAssign) (f : QAssign → List QAssign),
          (xs.flatMap f).countP pAll = (xs.map fun e₀ => (f e₀).countP pAll).sum := by
        intro xs f
        induction xs with
        | nil => rfl
        | cons x xs ihx => rw [List.flatMap_cons, List.countP_append, ihx, List.map_cons, List.sum_cons]
      rw [hflat_cp]
      have hrow_le : ∀ e₀ : QAssign,
          ((prodGadgetAssigns Φ es rest).map fun eRest =>
            fun v => if decide (v ∈ (Φ.gadgets i).varsX) then e₀ v else eRest v).countP pAll ≤
          if !evalMatrix (Φ.gadgets i).matrix (combineSigma2 (Φ.gadgets i).varsU e₀ u) then
            (rest.map fun j => k j - 1).prod
          else 0 := by
        intro e₀
        rw [List.countP_map]
        have hcomp : ∀ eRest : QAssign,
            pAll (fun v => if decide (v ∈ (Φ.gadgets i).varsX) then e₀ v else eRest v) =
            (!evalMatrix (Φ.gadgets i).matrix (combineSigma2 (Φ.gadgets i).varsU e₀ u) && pRest eRest) := by
          intro eRest
          dsimp only [pAll, pRest]
          congr 1
          · congr 1
            apply evalMatrix_congr
            intro c hc l hl
            dsimp only [combineSigma2]
            by_cases hu : l.var ∈ (Φ.gadgets i).varsU
            · simp [hu]
            · have hx : l.var ∈ (Φ.gadgets i).varsX :=
                (List.mem_append.mp ((Φ.gadgets i).wf_matrix c hc l hl)).resolve_right hu
              simp [hu, hx]
          · have hall_rest : ∀ (js : List (Fin n)), i ∉ js →
                (js.all fun j => !evalMatrix (Φ.gadgets j).matrix
                  (combineSigma2 (Φ.gadgets j).varsU
                    (fun v => if decide (v ∈ (Φ.gadgets i).varsX) then e₀ v else eRest v) u)) =
                (js.all fun j => !evalMatrix (Φ.gadgets j).matrix
                  (combineSigma2 (Φ.gadgets j).varsU eRest u)) := by
              intro js hnin
              induction js with
              | nil => rfl
              | cons j js' ihj =>
                  simp only [List.all_cons]
                  congr 1
                  · congr 1
                    apply evalMatrix_congr
                    intro c hc l hl
                    dsimp only [combineSigma2]
                    by_cases hu : l.var ∈ (Φ.gadgets j).varsU
                    · simp [hu]
                    · have hxj : l.var ∈ (Φ.gadgets j).varsX :=
                        (List.mem_append.mp ((Φ.gadgets j).wf_matrix c hc l hl)).resolve_right hu
                      have hji : j ≠ i := fun heq => hnin (heq ▸ List.mem_cons_self)
                      have hnot_xi : l.var ∉ (Φ.gadgets i).varsX := fun hm =>
                        Φ.disjoint j i hji l.var (List.mem_append_left _ hxj)
                          (List.mem_append_left _ hm)
                      simp [hu, hnot_xi]
                  · exact ihj fun hm => hnin (List.mem_cons_of_mem _ hm)
            exact hall_rest rest hi_nin
        have hcp_eq : (prodGadgetAssigns Φ es rest).countP
            (pAll ∘ fun eRest v => if decide (v ∈ (Φ.gadgets i).varsX) then e₀ v else eRest v) =
            (prodGadgetAssigns Φ es rest).countP
              (fun eRest =>
                !evalMatrix (Φ.gadgets i).matrix (combineSigma2 (Φ.gadgets i).varsU e₀ u) &&
                  pRest eRest) := by
          congr 1; funext eRest; exact hcomp eRest
        rw [hcp_eq]
        cases h0 : !evalMatrix (Φ.gadgets i).matrix (combineSigma2 (Φ.gadgets i).varsU e₀ u) with
        | false =>
            simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            have hzero : ∀ l : List QAssign, l.countP (fun _ => false) = 0 := by
              intro l; induction l with | nil => rfl | cons _ _ ihl => simp [ihl]
            rw [hzero]
        | true =>
            simp only [Bool.true_and, ↓reduceIte]
            exact ih hrest_nd
      have hsum_le : ∀ (xs : List QAssign) (f g : QAssign → Nat),
          (∀ x ∈ xs, f x ≤ g x) → (xs.map f).sum ≤ (xs.map g).sum := by
        intro xs f g hle
        induction xs with
        | nil => exact Nat.le_refl 0
        | cons x xs ihx =>
            simp only [List.map_cons, List.sum_cons]
            exact Nat.add_le_add (hle x List.mem_cons_self)
              (ihx fun y hy => hle y (List.mem_cons_of_mem _ hy))
      let M := (rest.map fun j => k j - 1).prod
      have h1 := hsum_le (es i)
        (fun e₀ => ((prodGadgetAssigns Φ es rest).map fun eRest =>
          fun v => if decide (v ∈ (Φ.gadgets i).varsX) then e₀ v else eRest v).countP pAll)
        (fun e₀ => if !evalMatrix (Φ.gadgets i).matrix (combineSigma2 (Φ.gadgets i).varsU e₀ u) then M else 0)
        (fun e₀ _ => hrow_le e₀)
      have h2 : ((es i).map fun e₀ =>
          if !evalMatrix (Φ.gadgets i).matrix (combineSigma2 (Φ.gadgets i).varsU e₀ u) then M else 0).sum =
          ((es i).countP fun e₀ => !evalMatrix (Φ.gadgets i).matrix (combineSigma2 (Φ.gadgets i).varsU e₀ u)) * M := by
        clear * -
        induction (es i) with
        | nil => simp
        | cons e₀ restE ihE =>
            simp only [List.map_cons, List.sum_cons, List.countP_cons, ihE]
            cases !evalMatrix (Φ.gadgets i).matrix (combineSigma2 (Φ.gadgets i).varsU e₀ u)
            · simp
            · simp [Nat.add_mul, Nat.add_comm]
      have hcnt_le : (es i).countP (fun e₀ =>
          !evalMatrix (Φ.gadgets i).matrix (combineSigma2 (Φ.gadgets i).varsU e₀ u)) ≤ k i - 1 := by
        obtain ⟨eHit, heHit_mem, heHit_sat⟩ := hhit i
        have htot := List.length_eq_countP_add_countP
          (fun e₀ => !evalMatrix (Φ.gadgets i).matrix (combineSigma2 (Φ.gadgets i).varsU e₀ u)) (l := es i)
        have hneg_eq : (es i).countP (fun a =>
            decide (¬(!evalMatrix (Φ.gadgets i).matrix (combineSigma2 (Φ.gadgets i).varsU a u)) = true)) =
            (es i).countP (fun e₀ =>
              evalMatrix (Φ.gadgets i).matrix (combineSigma2 (Φ.gadgets i).varsU e₀ u)) := by
          congr 1; funext a
          cases evalMatrix (Φ.gadgets i).matrix (combineSigma2 (Φ.gadgets i).varsU a u) <;> rfl
        have hpos_not : 1 ≤ (es i).countP (fun e₀ =>
            evalMatrix (Φ.gadgets i).matrix (combineSigma2 (Φ.gadgets i).varsU e₀ u)) := by
          have : 0 < (es i).countP (fun e₀ =>
              evalMatrix (Φ.gadgets i).matrix (combineSigma2 (Φ.gadgets i).varsU e₀ u)) :=
            List.countP_pos_iff.mpr ⟨eHit, heHit_mem, heHit_sat⟩
          omega
        rw [hkl i, hneg_eq] at htot
        omega
      exact Nat.le_trans h1 (h2 ▸ Nat.mul_le_mul_right M hcnt_le)

private theorem countP_cover_sum_ge {α β : Type} [DecidableEq β] (xs : List α) (f : α → β)
    (ys : List β) (hcov : ∀ x ∈ xs, f x ∈ ys) :
    xs.length ≤ (ys.map fun y => xs.countP fun x => decide (f x = y)).sum := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
      have htail := ih fun x hx => hcov x (List.mem_cons_of_mem _ hx)
      have ha_in : f a ∈ ys := hcov a List.mem_cons_self
      have hstep : (ys.map fun y => (a :: xs).countP fun x => decide (f x = y)).sum =
          (ys.map fun y => if f a = y then 1 else 0).sum +
          (ys.map fun y => xs.countP fun x => decide (f x = y)).sum := by
        clear * -
        induction ys with
        | nil => rfl
        | cons y ys ihy =>
            simp only [List.map_cons, List.sum_cons]
            rw [ihy, List.countP_cons]
            by_cases h : f a = y <;> simp [h] <;> omega
      have hpos : 1 ≤ (ys.map fun y => if f a = y then 1 else 0).sum := by
        clear * - ha_in
        induction ys with
        | nil => cases ha_in
        | cons y ys ihy =>
            simp only [List.map_cons, List.sum_cons]
            rcases List.mem_cons.mp ha_in with rfl | hm
            · simp
            · have := ihy hm; omega
      simp only [List.length_cons, hstep]
      omega

/-- **General Helly-Number Cost & `QU-Res` Lower Bound for All `Def. 9` Gadgets:**
For any `DisjointGadgetFamily n` (`1 ≤ n`) with Helly hitting numbers `k : Fin n → Nat`
(`HasHellyHittingSet (Φ.gadgets i) (k i)`) and any critical decomposition `IsCriticalSet cs ds`:
- `∏_{i < n} k_i ≤ qbfCost Ψ * ∏_{i < n} (k_i - 1)`, and
- `∏_{i < n} k_i ≤ π.size * ∏_{i < n} (k_i - 1)` for every `QUResProof Ψ` (and `QResProof Ψ`). -/
theorem sb22_helly_cost_and_quRes_lower_bound {n : Nat} (hn : 1 ≤ n)
    (Φ : DisjointGadgetFamily n) (k : Fin n → Nat)
    (hhelly : ∀ i : Fin n, HasHellyHittingSet (Φ.gadgets i) (k i))
    (cs ds : List QClause) (hcs_len : cs.length = n) (hcrit : IsCriticalSet cs ds)
    (varsT : List Nat) (hndT : varsT.Nodup)
    (hdisjT : ∀ v ∈ Φ.allVarsX ++ Φ.allVarsU, v ∉ varsT)
    (hwf_chi : ∀ c ∈ cs ++ ds, ∀ l ∈ c, l.var ∈ varsT) :
    let Ψ := chiGadgetCompose Φ cs ds hcs_len varsT hndT hdisjT hwf_chi
    ((List.finRange n).map k).prod ≤ qbfCost Ψ * ((List.finRange n).map fun i => k i - 1).prod ∧
    (∀ π : QUResProof Ψ,
      ((List.finRange n).map k).prod ≤ π.size * ((List.finRange n).map fun i => k i - 1).prod) ∧
    (∀ π : QResProof Ψ,
      ((List.finRange n).map k).prod ≤ π.size * ((List.finRange n).map fun i => k i - 1).prod) := by
  intro Ψ
  let sp := chiGadgetComposeSplit Φ cs ds hcs_len varsT hndT hdisjT hwf_chi
  obtain ⟨hPsi_fal, hfact⟩ :=
    sb22_lemma13_winning_strategy_factors Φ cs ds hcs_len hcrit varsT hndT hdisjT hwf_chi
  have hU_ne : sp.varsU ≠ [] := by
    let i0 : Fin n := ⟨0, hn⟩
    obtain ⟨u0, hu0⟩ := List.exists_mem_of_ne_nil _ (Φ.gadgets i0).varsU_ne_nil
    exact List.ne_nil_of_mem (List.mem_flatMap.mpr ⟨i0, List.mem_finRange i0, hu0⟩)
  have hub : univBlocks Ψ.qprefix = [sp.varsU] := univBlocks_sigma3 sp hU_ne
  have hU_univ : ∀ u ∈ sp.varsU, quantOf Ψ.qprefix u = some .univ :=
    (sigma3_quantOf_blocks sp).2.1
  have hndU : sp.varsU.Nodup := (List.nodup_append.mp Φ.nodup_XU).2.1
  have hcost_mul : ((List.finRange n).map k).prod ≤
      qbfCost Ψ * ((List.finRange n).map fun i => k i - 1).prod := by
    obtain ⟨S, hS_win, hS_eq⟩ := exists_min_cost_winning_strategy hPsi_fal
    rw [← hS_eq]
    have hblk_le : strategyBlockCost Ψ S sp.varsU ≤ strategyCost Ψ S :=
      strategyBlockCost_le_strategyCost S (hub ▸ List.mem_cons_self)
    suffices hblk_mul : ((List.finRange n).map k).prod ≤
        strategyBlockCost Ψ S sp.varsU * ((List.finRange n).map fun i => k i - 1).prod by
      exact Nat.le_trans hblk_mul (Nat.mul_le_mul_right _ hblk_le)
    -- Choice-free finite extraction of hitting-set lists per gadget `i : Fin n`
    have fin_choice : ∀ (m : Nat) (P : Fin m → List QAssign → Prop),
        (∀ i : Fin m, ∃ es, P i es) → ∃ f : Fin m → List QAssign, ∀ i : Fin m, P i (f i) := by
      intro m
      induction m with
      | zero => intro _ _; exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
      | succ m ih =>
          intro P hP
          obtain ⟨f0, hf0⟩ := ih (fun i => P i.castSucc) (fun i => hP i.castSucc)
          obtain ⟨el, hel⟩ := hP (Fin.last m)
          refine ⟨fun i => if h : i.val < m then f0 ⟨i.val, h⟩ else el, fun i => ?_⟩
          by_cases h : i.val < m
          · simp only [h, ↓reduceDIte]
            exact hf0 ⟨i.val, h⟩
          · simp only [h, ↓reduceDIte]
            have heq : i = Fin.last m := Fin.ext (by rw [Fin.val_last]; omega)
            rw [heq]; exact hel
    obtain ⟨es, hes⟩ := fin_choice n
      (fun i es => es.length = k i ∧
        ∀ u : QAssign, ∃ e ∈ es,
          evalMatrix (Φ.gadgets i).matrix (combineSigma2 (Φ.gadgets i).varsU e u) = true)
      (fun i => (hhelly i).2)
    have hkl : ∀ i : Fin n, (es i).length = k i := fun i => (hes i).1
    have hhit : ∀ i : Fin n, ∀ u : QAssign, ∃ e ∈ es i,
        evalMatrix (Φ.gadgets i).matrix (combineSigma2 (Φ.gadgets i).varsU e u) = true :=
      fun i => (hes i).2
    let xs := prodGadgetAssigns Φ es (List.finRange n)
    let ys := strategyBlockResponses Ψ S sp.varsU
    have hcov : ∀ e ∈ xs, strategyBlockResponse S sp.varsU e ∈ ys := fun e _ =>
      (mem_strategyBlockResponses_iff S hU_univ _).mpr ⟨e, rfl⟩
    have hsum_ge := countP_cover_sum_ge xs (strategyBlockResponse S sp.varsU) ys hcov
    have hlen_xs : xs.length = ((List.finRange n).map k).prod := by
      rw [prodGadgetAssigns_length]
      congr 1; exact List.map_congr_left fun i _ => hkl i
    let B := ((List.finRange n).map fun i => k i - 1).prod
    have heach_le : ∀ w ∈ ys,
        xs.countP (fun e => decide (strategyBlockResponse S sp.varsU e = w)) ≤ B := by
      intro w hw
      let u := assignFromVars sp.varsU w
      have hw_len : w.length = sp.varsU.length := by
        obtain ⟨e₀, rfl⟩ := (mem_strategyBlockResponses_iff S hU_univ w).mp hw
        exact List.length_map _
      have hu_eq : sp.varsU.map u = w := map_assignFromVars_eq hndU hw_len
      have hmono : xs.countP (fun e => decide (strategyBlockResponse S sp.varsU e = w)) ≤
          xs.countP (fun e => (List.finRange n).all fun i =>
            !evalMatrix (Φ.gadgets i).matrix (combineSigma2 (Φ.gadgets i).varsU e u)) := by
        have hcp_le : ∀ (l : List QAssign) (p q : QAssign → Bool),
            (∀ x ∈ l, p x = true → q x = true) → l.countP p ≤ l.countP q := by
          intro l p q himp
          induction l with
          | nil => exact Nat.le_refl 0
          | cons a as iha =>
              simp only [List.countP_cons]
              have hrest := iha fun x hx => himp x (List.mem_cons_of_mem _ hx)
              cases hp : p a with
              | false => simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; omega
              | true =>
                  have hq := himp a List.mem_cons_self hp
                  simp only [hq, ↓reduceIte]; omega
        refine hcp_le xs _ _ fun e _ heq => ?_
        have hresp : strategyBlockResponse S sp.varsU e = sp.varsU.map u :=
          (of_decide_eq_true heq).trans hu_eq.symm
        refine List.all_eq_true.mpr fun i _ => ?_
        have hgi := hfact S hS_win i e
        have hcongr : evalMatrix (Φ.gadgets i).matrix (combineSigma2 (Φ.gadgets i).varsU e u) =
            evalMatrix (Φ.gadgets i).matrix
              (combineSigma2 (Φ.gadgets i).varsU e (fun v => S.resp v e)) := by
          apply evalMatrix_congr
          intro _ _ l _
          dsimp only [combineSigma2]
          by_cases hlu : l.var ∈ (Φ.gadgets i).varsU
          · simp only [decide_eq_true hlu, ↓reduceIte]
            have hlu_all : l.var ∈ sp.varsU := List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hlu⟩
            have h1 := assignFromVars_map_eq_self hndU u hlu_all
            have h2 := assignFromVars_map_eq_self hndU (fun v => S.resp v e) hlu_all
            dsimp only [strategyBlockResponse] at hresp
            rw [← h1, ← hresp, h2]
          · simp only [decide_eq_false hlu, Bool.false_eq_true, ↓reduceIte]
        rw [hcongr, hgi]; rfl
      exact Nat.le_trans hmono (countP_prodGadgetAssigns_le Φ es k u hkl (fun i => hhit i u)
        (List.finRange n) (List.nodup_finRange n))
    have hsum_le : (ys.map fun w => xs.countP fun e =>
        decide (strategyBlockResponse S sp.varsU e = w)).sum ≤ ys.length * B := by
      have haux : ∀ (l : List (List Bool)) (f : List Bool → Nat),
          (∀ w ∈ l, f w ≤ B) → (l.map f).sum ≤ l.length * B := by
        intro l f hf
        induction l with
        | nil => simp
        | cons w ws ihw =>
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
            have h1 := hf w List.mem_cons_self
            have h2 := ihw fun w' hw' => hf w' (List.mem_cons_of_mem _ hw')
            omega
      exact haux ys _ heach_le
    rw [← hlen_xs]
    exact Nat.le_trans hsum_ge hsum_le
  refine ⟨hcost_mul, fun π => ?_, fun π => ?_⟩
  · exact Nat.le_trans hcost_mul (Nat.mul_le_mul_right _ (quRes_size_ge_qbfCost π))
  · exact Nat.le_trans hcost_mul (Nat.mul_le_mul_right _ (qRes_size_ge_qbfCost π))

/-- **SB '22 Repaired Theorem 12 (`2 ^ n` `qbfCost` & `QU-Res` Lower Bound):**
Whenever every gadget in `Φ : DisjointGadgetFamily n` satisfies `HasDisjointWinningPair` (automatic
for every `|U_i| = 1` gadget and every `F_{a,b}`-gadget of `Definition 19`), the composed `Σ^b_3`
formula `χ^Φ_n` is false and requires `qbfCost ≥ 2 ^ n`, `qbfTotalCost ≥ 2 ^ n`, and
`QU-Res` / `Q-Res` refutation size `≥ 2 ^ n`. -/
theorem sb22_theorem12_quRes_exp_lower_bound {n : Nat}
    (Φ : DisjointGadgetFamily n)
    (hdisjPair : ∀ i : Fin n, HasDisjointWinningPair (Φ.gadgets i))
    (cs ds : List QClause) (hcs_len : cs.length = n) (hcrit : IsCriticalSet cs ds)
    (varsT : List Nat) (hndT : varsT.Nodup)
    (hdisjT : ∀ v ∈ Φ.allVarsX ++ Φ.allVarsU, v ∉ varsT)
    (hwf_chi : ∀ c ∈ cs ++ ds, ∀ l ∈ c, l.var ∈ varsT) :
    let Ψ := chiGadgetCompose Φ cs ds hcs_len varsT hndT hdisjT hwf_chi
    evalPCNF Ψ = false ∧
    (1 ≤ n → 2 ^ n ≤ qbfCost Ψ) ∧
    (∀ π : QUResProof Ψ, 2 ^ n ≤ π.size) ∧
    (∀ π : QResProof Ψ, 2 ^ n ≤ π.size) := by
  intro Ψ
  have hfal := (sb22_lemma13_winning_strategy_factors Φ cs ds hcs_len hcrit varsT hndT hdisjT hwf_chi).1
  cases n with
  | zero =>
      exact ⟨hfal, fun h => by omega, fun π => π.one_le_size, fun π => π.one_le_size⟩
  | succ m =>
      have hn : 1 ≤ m + 1 := Nat.succ_pos m
      obtain ⟨hc, hqu, hq⟩ := sb22_helly_cost_and_quRes_lower_bound hn Φ (fun _ => 2)
        hdisjPair cs ds hcs_len hcrit varsT hndT hdisjT hwf_chi
      rw [list_prod_replicate_two (m + 1),
        show ((List.finRange (m + 1)).map fun _ : Fin (m + 1) => 2 - 1).prod = 1 from
          list_prod_replicate_one (m + 1)] at hc hqu hq
      simp only [Nat.mul_one] at hc hqu hq
      exact ⟨hfal, fun _ => hc, hqu, hq⟩

/-! ### `[SB22-E5]` Formal Counterexample to Unrestricted `Def. 9` Composition (`qbfCost = 3 < 2 ^ 2`) -/

/-- Three-color projection of two existential bits (`(0,0)↦0, (0,1)↦1, (1,0)↦2, (1,1)↦0`). -/
def avoid3Color (x0 x1 : Bool) : Nat :=
  match x0, x1 with
  | false, false => 0
  | false, true => 1
  | true, false => 2
  | true, true => 0

/-- Binary encoding of colors `0, 1, 2` onto two universal bits. -/
def avoid3Enc : Nat → Bool × Bool
  | 0 => (false, false)
  | 1 => (false, true)
  | _ => (true, false)

/-- Explicit 8-clause matrix of the 4-variable 3-color avoidance `Σ^b_2` gadget on
`X = [0, 1], U = [2, 3]`: for each `(x0, x1)`, universal wins iff `(u2, u3) = avoid3Enc k` for
either of the two colors `k ∈ {0, 1, 2} \ {avoid3Color x0 x1}`. -/
def avoid3Matrix : List QClause :=
  [(false, false), (false, true), (true, false), (true, true)].flatMap fun (x0, x1) =>
    ([0, 1, 2].filter fun k => decide (k ≠ avoid3Color x0 x1)).map fun k =>
      let (u2, u3) := avoid3Enc k
      [⟨0, !x0⟩, ⟨1, !x1⟩, ⟨2, !u2⟩, ⟨3, !u3⟩]

/-- **4-Variable `avoid3Gadget` (`[SB22-E5]`):**
A valid `Definition 9` `Σ^b_2` QBF gadget (`evalPCNF = false` and zero constant winning strategies),
with Helly hitting number `k = 3` (`HasDisjointWinningPair` fails). -/
def avoid3Gadget : Sigma2Gadget where
  varsX := [0, 1]
  varsU := [2, 3]
  matrix := avoid3Matrix
  nodup_vars := by decide
  wf_matrix := by decide
  nonTaut_matrix := by decide
  is_false := fun e => by
    let k := (avoid3Color (e 0) (e 1) + 1) % 3
    let u : QAssign := fun v => if v = 2 then (avoid3Enc k).1 else if v = 3 then (avoid3Enc k).2 else false
    refine ⟨u, ?_⟩
    have hcongr : evalMatrix avoid3Matrix (combineSigma2 [2, 3] e u) =
        evalMatrix avoid3Matrix (fun v =>
          if v = 0 then e 0 else if v = 1 then e 1 else if v = 2 then (avoid3Enc k).1
          else if v = 3 then (avoid3Enc k).2 else false) := by
      apply evalMatrix_congr
      intro c hc l hl
      have hv : l.var ∈ ([0, 1, 2, 3] : List Nat) := by
        revert c hc l hl; decide
      rcases List.mem_cons.mp hv with h | hv1
      · rw [h]; rfl
      · rcases List.mem_cons.mp hv1 with h | hv2
        · rw [h]; rfl
        · rcases List.mem_cons.mp hv2 with h | hv3
          · rw [h]; rfl
          · have h3 := List.mem_singleton.mp hv3; rw [h3]; rfl
    rw [hcongr]
    dsimp only [k]
    generalize e 0 = b0; generalize e 1 = b1
    cases b0 <;> cases b1 <;> decide
  no_const := fun u => by
    let xPair : Bool × Bool :=
      match u 2, u 3 with
      | false, false => (false, false)
      | false, true => (false, true)
      | true, false => (true, false)
      | true, true => (false, false)
    let e : QAssign := fun v => if v = 0 then xPair.1 else if v = 1 then xPair.2 else false
    refine ⟨e, ?_⟩
    have hcongr : evalMatrix avoid3Matrix (combineSigma2 [2, 3] e u) =
        evalMatrix avoid3Matrix (fun v =>
          if v = 0 then xPair.1 else if v = 1 then xPair.2 else if v = 2 then u 2
          else if v = 3 then u 3 else false) := by
      apply evalMatrix_congr
      intro c hc l hl
      have hv : l.var ∈ ([0, 1, 2, 3] : List Nat) := by
        revert c hc l hl; decide
      rcases List.mem_cons.mp hv with h | hv1
      · rw [h]; rfl
      · rcases List.mem_cons.mp hv1 with h | hv2
        · rw [h]; rfl
        · rcases List.mem_cons.mp hv2 with h | hv3
          · rw [h]; rfl
          · have h3 := List.mem_singleton.mp hv3; rw [h3]; rfl
    rw [hcongr]
    dsimp only [xPair]
    generalize u 2 = b2; generalize u 3 = b3
    cases b2 <;> cases b3 <;> decide

/-- `avoid3Gadget` has Helly hitting number `3` (witnessed by `(0,0), (0,1), (1,0)`). -/
theorem avoid3Gadget_helly3 : HasHellyHittingSet avoid3Gadget 3 := by
  let e0 : QAssign := fun _ => false
  let e1 : QAssign := fun v => decide (v = 1)
  let e2 : QAssign := fun v => decide (v = 0)
  refine ⟨by decide, [e0, e1, e2], rfl, fun u => ?_⟩
  have hcongr : ∀ e : QAssign, evalMatrix avoid3Matrix (combineSigma2 [2, 3] e u) =
      evalMatrix avoid3Matrix (fun v =>
        if v = 0 then e 0 else if v = 1 then e 1 else if v = 2 then u 2
        else if v = 3 then u 3 else false) := by
    intro e
    apply evalMatrix_congr
    intro c hc l hl
    have hv : l.var ∈ ([0, 1, 2, 3] : List Nat) := by revert c hc l hl; decide
    rcases List.mem_cons.mp hv with h | hv1
    · rw [h]; rfl
    · rcases List.mem_cons.mp hv1 with h | hv2
      · rw [h]; rfl
      · rcases List.mem_cons.mp hv2 with h | hv3
        · rw [h]; rfl
        · have h3 := List.mem_singleton.mp hv3; rw [h3]; rfl
  cases hu2 : u 2 <;> cases hu3 : u 3
  · exact ⟨e0, List.mem_cons_self, by dsimp only [avoid3Gadget]; rw [hcongr, hu2, hu3]; decide⟩
  · exact ⟨e1, List.mem_cons_of_mem _ List.mem_cons_self,
      by dsimp only [avoid3Gadget]; rw [hcongr, hu2, hu3]; decide⟩
  · exact ⟨e2, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
      by dsimp only [avoid3Gadget]; rw [hcongr, hu2, hu3]; decide⟩
  · exact ⟨e0, List.mem_cons_self, by dsimp only [avoid3Gadget]; rw [hcongr, hu2, hu3]; decide⟩

/-- Disjoint 2-copy family of `avoid3Gadget` on `{0,1,2,3}` and `{4,5,6,7}`. -/
def avoid3PairFamily : DisjointGadgetFamily 2 where
  gadgets i :=
    if i.val = 0 then avoid3Gadget
    else renameGadget (· + 4) (fun _ _ h => by omega) avoid3Gadget
  disjoint i j hij v hvi hvj := by
    rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩
    have hi : iv = 0 ∨ iv = 1 := by omega
    have hj : jv = 0 ∨ jv = 1 := by omega
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact hij rfl
    · simp only [↓reduceIte, show ¬(1 = 0) from by decide, avoid3Gadget, renameGadget,
        List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at hvi hvj
      omega
    · simp only [↓reduceIte, show ¬(1 = 0) from by decide, avoid3Gadget, renameGadget,
        List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at hvi hvj
      omega
    · exact hij rfl

private theorem avoid3PairFamily_disj_89 :
    ∀ v ∈ avoid3PairFamily.allVarsX ++ avoid3PairFamily.allVarsU, v ∉ ([8, 9] : List Nat) := by
  intro v hv
  have hmem : v ∈ ([0, 1, 4, 5, 2, 3, 6, 7] : List Nat) := hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem ⊢
  omega

private theorem avoid3_nd89 : ([8, 9] : List Nat).Nodup := by decide

private theorem avoid3_wf89 :
    ∀ c ∈ ([[⟨8, false⟩], [⟨9, false⟩]] ++ [[⟨8, true⟩, ⟨9, true⟩]] : List QClause),
      ∀ l ∈ c, l.var ∈ ([8, 9] : List Nat) := by decide

private theorem sb22_helly_cost_ge_of_prod {n : Nat} (hn : 1 ≤ n)
    (Φ : DisjointGadgetFamily n) (k : Fin n → Nat)
    (hhelly : ∀ i : Fin n, HasHellyHittingSet (Φ.gadgets i) (k i))
    (cs ds : List QClause) (hcs_len : cs.length = n) (hcrit : IsCriticalSet cs ds)
    (varsT : List Nat) (hndT : varsT.Nodup)
    (hdisjT : ∀ v ∈ Φ.allVarsX ++ Φ.allVarsU, v ∉ varsT)
    (hwf_chi : ∀ c ∈ cs ++ ds, ∀ l ∈ c, l.var ∈ varsT)
    {P Q c : Nat}
    (hP : ((List.finRange n).map k).prod = P)
    (hQ : ((List.finRange n).map fun i => k i - 1).prod = Q)
    (hdiv : ∀ x : Nat, P ≤ x * Q → c ≤ x) :
    c ≤ qbfCost (chiGadgetCompose Φ cs ds hcs_len varsT hndT hdisjT hwf_chi) := by
  have h := (sb22_helly_cost_and_quRes_lower_bound hn Φ k hhelly cs ds hcs_len hcrit
    varsT hndT hdisjT hwf_chi).1
  rw [hP, hQ] at h
  exact hdiv _ h

/-- `SC_2` critical clauses `[[¬t_8], [¬t_9]]` and remaining clause `[[t_8, t_9]]` on `varsT = [8, 9]`. -/
def avoid3SC2Compose : PCNF :=
  chiGadgetCompose avoid3PairFamily [[⟨8, false⟩], [⟨9, false⟩]] [[⟨8, true⟩, ⟨9, true⟩]]
    rfl [8, 9] avoid3_nd89 avoid3PairFamily_disj_89 avoid3_wf89

/-- **`[SB22-E5]` Formal Counterexample to Unrestricted `Theorem 12` (`qbfCost = 3 < 4 = 2 ^ 2`):**
Composing two variable-disjoint `Definition 9` gadgets (`avoid3Gadget`) with the minimally
unsatisfiable 2-clause critical base `SC_2` yields a false `Σ^b_3` QBF whose exact semantic cost
is **`3 < 2 ^ 2 = 4`** (matching both the Helly lower bound `3 * 4 ≥ 9` and the explicit 3-vector
correlated winning strategy), proving that `Theorem 12`'s `2 ^ n` cost bound strictly requires
`HasDisjointWinningPair` (or the general Helly-number bound `sb22_helly_cost_and_quRes_lower_bound`). -/
theorem sb22_e5_avoid3_theorem12_counterexample :
    evalPCNF avoid3SC2Compose = false ∧
    qbfCost avoid3SC2Compose = 3 ∧
    qbfCost avoid3SC2Compose < 2 ^ 2 := by
  have hcrit : IsCriticalSet [[⟨8, false⟩], [⟨9, false⟩]] [[⟨8, true⟩, ⟨9, true⟩]] := by
    refine ⟨fun a => ?_, fun i hi => ?_⟩
    · cases h8 : a 8 <;> cases h9 : a 9 <;>
        simp [evalMatrix, QClause.eval, QLit.eval, h8, h9]
    · have hi' : i = 0 ∨ i = 1 := by simp at hi; omega
      rcases hi' with rfl | rfl
      · refine ⟨fun v => decide (v = 8), fun j hj hne => ?_, by decide⟩
        have hj' : j = 1 := by simp at hj; omega
        subst hj'; rfl
      · refine ⟨fun v => decide (v = 9), fun j hj hne => ?_, by decide⟩
        have hj' : j = 0 := by simp at hj; omega
        subst hj'; rfl
  have hhelly : ∀ i : Fin 2, HasHellyHittingSet (avoid3PairFamily.gadgets i) 3 := by
    intro i; rcases i with ⟨iv, hiv⟩
    have hi : iv = 0 ∨ iv = 1 := by omega
    rcases hi with rfl | rfl
    · exact avoid3Gadget_helly3
    · exact renameGadget_hasHellyHittingSet (· + 4) (fun _ _ h => by omega) avoid3Gadget_helly3
  have hdef : avoid3SC2Compose =
      chiGadgetCompose avoid3PairFamily [[⟨8, false⟩], [⟨9, false⟩]] [[⟨8, true⟩, ⟨9, true⟩]]
        rfl [8, 9] avoid3_nd89 avoid3PairFamily_disj_89 avoid3_wf89 := rfl
  have hge3_raw := sb22_helly_cost_ge_of_prod (by omega : 1 ≤ 2) avoid3PairFamily
    (fun _ => 3) hhelly [[⟨8, false⟩], [⟨9, false⟩]] [[⟨8, true⟩, ⟨9, true⟩]]
    rfl hcrit [8, 9] avoid3_nd89 avoid3PairFamily_disj_89 avoid3_wf89
    (P := 9) (Q := 4) (c := 3) (by decide) (by decide) (fun _ hx => by omega)
  have hge3 : 3 ≤ qbfCost avoid3SC2Compose :=
    @Eq.subst PCNF (fun P => 3 ≤ qbfCost P) _ avoid3SC2Compose hdef.symm hge3_raw
  have hfal_raw := (sb22_lemma13_winning_strategy_factors avoid3PairFamily
    [[⟨8, false⟩], [⟨9, false⟩]] [[⟨8, true⟩, ⟨9, true⟩]]
    rfl hcrit [8, 9] avoid3_nd89 avoid3PairFamily_disj_89 avoid3_wf89).1
  have hfal : evalPCNF avoid3SC2Compose = false :=
    @Eq.subst PCNF (fun P => evalPCNF P = false) _ avoid3SC2Compose hdef.symm hfal_raw
  have hqpref : avoid3SC2Compose.qprefix =
      [(.exist, 0), (.exist, 1), (.exist, 4), (.exist, 5),
       (.univ, 2), (.univ, 3), (.univ, 6), (.univ, 7),
       (.exist, 8), (.exist, 9)] := rfl
  -- Build the explicit correlated 3-output winning universal strategy `S3`
  let thirdColorBits (b0 b1 b4 b5 : Bool) : Nat :=
    let c0 := avoid3Color b0 b1
    let c1 := avoid3Color b4 b5
    if c0 ≠ 0 ∧ c1 ≠ 0 then 0 else if c0 ≠ 1 ∧ c1 ≠ 1 then 1 else 2
  have hthird_avoids : ∀ b0 b1 b4 b5 : Bool,
      let p := avoid3Enc (thirdColorBits b0 b1 b4 b5)
      evalMatrix avoid3Matrix (fun v =>
        if v = 0 then b0 else if v = 1 then b1 else if v = 2 then p.1
        else if v = 3 then p.2 else false) = false ∧
      evalMatrix avoid3Matrix (fun v =>
        if v = 0 then b4 else if v = 1 then b5 else if v = 2 then p.1
        else if v = 3 then p.2 else false) = false := by
    intro b0 b1 b4 b5
    cases b0 <;> cases b1 <;> cases b4 <;> cases b5 <;> decide
  let S3 : UnivStrategy avoid3SC2Compose :=
    { resp := fun u e =>
        let p := avoid3Enc (thirdColorBits (e 0) (e 1) (e 4) (e 5))
        if u = 2 ∨ u = 6 then p.1 else if u = 3 ∨ u = 7 then p.2 else false
      respects_prefix := fun u hu a₁ a₂ hag => by
        rw [hqpref] at hu
        have hu_in : u ∈ ([2, 3, 6, 7] : List Nat) := by
          have hm := mem_vars_of_quantOf_eq_some hu
          dsimp [prefixVars] at hm
          rcases List.mem_cons.mp hm with rfl | hm
          · cases hu
          · rcases List.mem_cons.mp hm with rfl | hm
            · cases hu
            · rcases List.mem_cons.mp hm with rfl | hm
              · cases hu
              · rcases List.mem_cons.mp hm with rfl | hm
                · cases hu
                · rcases List.mem_cons.mp hm with rfl | hm
                  · decide
                  · rcases List.mem_cons.mp hm with rfl | hm
                    · decide
                    · rcases List.mem_cons.mp hm with rfl | hm
                      · decide
                      · rcases List.mem_cons.mp hm with rfl | hm
                        · decide
                        · rcases List.mem_cons.mp hm with rfl | hm
                          · cases hu
                          · rw [List.mem_singleton.mp hm] at hu; cases hu
        have hlv_lt : ∀ x ∈ ([0, 1, 4, 5] : List Nat), ∀ w ∈ ([2, 3, 6, 7] : List Nat),
            quantOf avoid3SC2Compose.qprefix x = some .exist ∧
            levelOf avoid3SC2Compose.qprefix x < levelOf avoid3SC2Compose.qprefix w := by
          rw [hqpref]; decide
        have h0 := hag 0 (hlv_lt 0 (by decide) u hu_in).1 (hlv_lt 0 (by decide) u hu_in).2
        have h1 := hag 1 (hlv_lt 1 (by decide) u hu_in).1 (hlv_lt 1 (by decide) u hu_in).2
        have h4 := hag 4 (hlv_lt 4 (by decide) u hu_in).1 (hlv_lt 4 (by decide) u hu_in).2
        have h5 := hag 5 (hlv_lt 5 (by decide) u hu_in).1 (hlv_lt 5 (by decide) u hu_in).2
        simp only [h0, h1, h4, h5] }
  have hS3_win : S3.falsifies := by
    intro e
    have hmat_eq : avoid3SC2Compose.matrix =
        clauseProduct avoid3Matrix [⟨8, false⟩] ++
        clauseProduct (avoid3Matrix.map (renameClause (· + 4))) [⟨9, false⟩] ++
        [[⟨8, true⟩, ⟨9, true⟩]] := rfl
    rw [hmat_eq, evalMatrix_append_sb22, evalMatrix_append_sb22,
      evalMatrix_clauseProduct, evalMatrix_clauseProduct]
    have hplay_at : ∀ v ∈ ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9] : List Nat),
        S3.playAssign e v =
          (let p := avoid3Enc (thirdColorBits (e 0) (e 1) (e 4) (e 5))
           if v = 0 then e 0 else if v = 1 then e 1 else if v = 4 then e 4 else if v = 5 then e 5
           else if v = 2 ∨ v = 6 then p.1 else if v = 3 ∨ v = 7 then p.2
           else if v = 8 then e 8 else if v = 9 then e 9 else false) := by
      intro v hv
      simp only [UnivStrategy.playAssign, hqpref, S3]
      rcases List.mem_cons.mp hv with rfl | hv
      · rfl
      · rcases List.mem_cons.mp hv with rfl | hv
        · rfl
        · rcases List.mem_cons.mp hv with rfl | hv
          · rfl
          · rcases List.mem_cons.mp hv with rfl | hv
            · rfl
            · rcases List.mem_cons.mp hv with rfl | hv
              · rfl
              · rcases List.mem_cons.mp hv with rfl | hv
                · rfl
                · rcases List.mem_cons.mp hv with rfl | hv
                  · rfl
                  · rcases List.mem_cons.mp hv with rfl | hv
                    · rfl
                    · rcases List.mem_cons.mp hv with rfl | hv
                      · rfl
                      · rw [List.mem_singleton.mp hv]; rfl
    have hg0 : evalMatrix avoid3Matrix (S3.playAssign e) = false := by
      have hcongr : evalMatrix avoid3Matrix (S3.playAssign e) =
          evalMatrix avoid3Matrix (fun v =>
            let p := avoid3Enc (thirdColorBits (e 0) (e 1) (e 4) (e 5))
            if v = 0 then e 0 else if v = 1 then e 1 else if v = 2 then p.1
            else if v = 3 then p.2 else false) := by
        apply evalMatrix_congr
        intro c hc l hl
        have hv : l.var ∈ ([0, 1, 2, 3] : List Nat) := by revert c hc l hl; decide
        have hv10 : l.var ∈ ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9] : List Nat) := by
          revert hv; generalize l.var = k; intro hk; simp at hk ⊢; omega
        rw [hplay_at l.var hv10]
        rcases List.mem_cons.mp hv with h | hv
        · rw [h]; rfl
        · rcases List.mem_cons.mp hv with h | hv
          · rw [h]; rfl
          · rcases List.mem_cons.mp hv with h | hv
            · rw [h]; rfl
            · rw [List.mem_singleton.mp hv]; rfl
      rw [hcongr]
      exact (hthird_avoids (e 0) (e 1) (e 4) (e 5)).1
    have hg1 : evalMatrix (avoid3Matrix.map (renameClause (· + 4)))
        (S3.playAssign e) = false := by
      rw [evalMatrix_map_rename (· + 4) avoid3Matrix (S3.playAssign e)]
      have hcongr : evalMatrix avoid3Matrix (fun v => S3.playAssign e (v + 4)) =
          evalMatrix avoid3Matrix (fun v =>
            let p := avoid3Enc (thirdColorBits (e 0) (e 1) (e 4) (e 5))
            if v = 0 then e 4 else if v = 1 then e 5 else if v = 2 then p.1
            else if v = 3 then p.2 else false) := by
        apply evalMatrix_congr
        intro c hc l hl
        have hv : l.var ∈ ([0, 1, 2, 3] : List Nat) := by revert c hc l hl; decide
        have hv10 : l.var + 4 ∈ ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9] : List Nat) := by
          revert hv; generalize l.var = k; intro hk; simp at hk ⊢; omega
        rw [hplay_at (l.var + 4) hv10]
        rcases List.mem_cons.mp hv with h | hv
        · rw [h]; rfl
        · rcases List.mem_cons.mp hv with h | hv
          · rw [h]; rfl
          · rcases List.mem_cons.mp hv with h | hv
            · rw [h]; rfl
            · rw [List.mem_singleton.mp hv]; rfl
      rw [hcongr]
      exact (hthird_avoids (e 0) (e 1) (e 4) (e 5)).2
    have h8 : S3.playAssign e 8 = e 8 := hplay_at 8 (by decide)
    have h9 : S3.playAssign e 9 = e 9 := hplay_at 9 (by decide)
    rw [hg0, hg1]
    simp only [QClause.eval, QLit.eval, evalMatrix, List.any_cons, List.any_nil, List.all_cons,
      List.all_nil, h8, h9]
    cases e 8 <;> cases e 9 <;> decide
  have hle3 : qbfCost avoid3SC2Compose ≤ 3 := by
    refine qbfCost_le_of_winning_block_capacity hS3_win fun U hU => ?_
    have hub : univBlocks avoid3SC2Compose.qprefix = [[2, 3, 6, 7]] := by rw [hqpref]; decide
    rw [hub] at hU
    obtain rfl := List.mem_singleton.mp hU
    refine ⟨[[false, false, false, false], [false, true, false, true], [true, false, true, false]],
      Nat.le_refl 3, fun e => ?_⟩
    dsimp only [strategyBlockResponse, S3]
    generalize e 0 = b0; generalize e 1 = b1; generalize e 4 = b4; generalize e 5 = b5
    cases b0 <;> cases b1 <;> cases b4 <;> cases b5 <;> decide
  exact ⟨hfal, Nat.le_antisymm hle3 hge3, Nat.lt_of_le_of_lt hle3 (by decide)⟩

/-! ## Section 4: Inline `Theorem 27` — Treelike `EF + ∀-red`, `Q-Res`, & `QU-Res` Strategy Bounds (`[P2-SB22-E1]`) -/

/-- Prefix entries strictly preceding the first occurrence of variable `u`. -/
def prefixBeforeVar (u : Nat) : Prefix → Prefix
  | [] => []
  | (q, v) :: rest => if v = u then [] else (q, v) :: prefixBeforeVar u rest

/-- Prefix entries strictly following the first occurrence of variable `u`. -/
def prefixAfterVar (u : Nat) : Prefix → Prefix
  | [] => []
  | (_, v) :: rest => if v = u then rest else prefixAfterVar u rest

private theorem prefix_split_at_var {P : Prefix} {q : Quant} {u : Nat} (hq : quantOf P u = some q) :
    P = prefixBeforeVar u P ++ (q, u) :: prefixAfterVar u P ∧
    u ∉ prefixVars (prefixBeforeVar u P) ∧
    (prefixBeforeVar u P).length = levelOf P u := by
  induction P with
  | nil => cases hq
  | cons hd rest ih =>
      rcases hd with ⟨q', v⟩
      dsimp only [quantOf] at hq
      by_cases huv : u = v
      · subst huv
        simp only [↓reduceIte, Option.some.injEq] at hq
        subst hq
        refine ⟨by simp [prefixBeforeVar, prefixAfterVar], by simp [prefixBeforeVar, prefixVars], ?_⟩
        simp [prefixBeforeVar, levelOf]
      · simp only [huv, ↓reduceIte] at hq
        obtain ⟨hsplit, hnin, hlen⟩ := ih hq
        have hvne : v ≠ u := Ne.symm huv
        refine ⟨?_, ?_, ?_⟩
        · simp only [prefixBeforeVar, prefixAfterVar, hvne, ↓reduceIte, List.cons_append]
          exact congrArg ((q', v) :: ·) hsplit
        · simp only [prefixBeforeVar, hvne, ↓reduceIte, prefixVars, List.map_cons, List.mem_cons,
            not_or]
          exact ⟨huv, hnin⟩
        · simp only [prefixBeforeVar, hvne, ↓reduceIte, List.length_cons, levelOf, huv]
          omega

private theorem prefix_before_mem_lt {P₁ P₂ : Prefix} (hnd : (prefixVars (P₁ ++ P₂)).Nodup)
    {q : Quant} {v : Nat} (hv : (q, v) ∈ P₁) :
    quantOf (P₁ ++ P₂) v = some q ∧ levelOf (P₁ ++ P₂) v < P₁.length := by
  induction P₁ with
  | nil => cases hv
  | cons hd rest ih =>
      rcases hd with ⟨q', w⟩
      simp only [List.cons_append, prefixVars, List.map_cons] at hnd ⊢
      obtain ⟨hw_nin, hrest_nd⟩ := List.nodup_cons.mp hnd
      rcases List.mem_cons.mp hv with heq | hmem
      · cases heq
        exact ⟨by simp [quantOf], by simp [levelOf]⟩
      · have hvw : v ≠ w := by
          intro h; subst h
          exact hw_nin (by
            simp only [List.map_append]
            exact List.mem_append_left _ (List.mem_map.mpr ⟨(q, v), hmem, rfl⟩))
        obtain ⟨hq', hlt⟩ := ih hrest_nd hmem
        refine ⟨by simp [quantOf, hvw, hq'], ?_⟩
        simp only [levelOf, hvw, ↓reduceIte, List.length_cons]
        omega

private theorem levelOf_lt_imp_mem_prefix {P₁ P₂ : Prefix} {v : Nat}
    (hlt : levelOf (P₁ ++ P₂) v < P₁.length) : v ∈ prefixVars P₁ := by
  induction P₁ with
  | nil => simp at hlt
  | cons hd rest ih =>
      rcases hd with ⟨_, w⟩
      simp only [List.cons_append, levelOf, List.length_cons] at hlt
      by_cases hvw : v = w
      · subst hvw; exact List.mem_cons_self
      · simp only [hvw, ↓reduceIte] at hlt
        exact List.mem_cons_of_mem _ (ih (by omega))

private theorem levelOf_ge_of_not_mem_prefix {P₁ P₂ : Prefix} {v : Nat}
    (hnin : v ∉ prefixVars P₁) : P₁.length ≤ levelOf (P₁ ++ P₂) v := by
  rw [levelOf_append_right hnin]; omega

private theorem maxVarSucc_pformSubstBool_le (u : Nat) (b : Bool) :
    ∀ φ : PForm, (pformSubstBool u b φ).maxVarSucc ≤ φ.maxVarSucc
  | .var w => by
      dsimp only [pformSubstBool, PForm.subst]
      by_cases hwu : w = u
      · subst hwu; cases b <;> simp [PForm.top, PForm.maxVarSucc]
      · simp [hwu, PForm.maxVarSucc]
  | .bot => Nat.le_refl 0
  | .imp α β => by
      change max (pformSubstBool u b α).maxVarSucc (pformSubstBool u b β).maxVarSucc ≤
        max α.maxVarSucc β.maxVarSucc
      exact Nat.max_le.mpr
        ⟨Nat.le_trans (maxVarSucc_pformSubstBool_le u b α) (Nat.le_max_left _ _),
         Nat.le_trans (maxVarSucc_pformSubstBool_le u b β) (Nat.le_max_right _ _)⟩

private theorem pformDepLevel_substBool_le (lvl : Nat → Nat) (u k : Nat) (b : Bool) (φ : PForm)
    (hall : pformVarsAllowed u lvl k φ = true) :
    pformDepLevel lvl (pformSubstBool u b φ) ≤ k := by
  refine (pformDepLevel_le_iff lvl k _).mpr fun v hv => ?_
  have hne : v ≠ u := by
    intro h; subst h; rw [occursIn_pformSubstBool_self] at hv; cases hv
  rw [occursIn_pformSubstBool_of_ne hne] at hv
  rcases (pformVarsAllowed_iff u lvl k φ).mp hall v hv with rfl | hlt
  · exact False.elim (hne rfl)
  · omega

private theorem pformDepLevel_child_le (Φ : PCNF) (base : Nat) (defs : List PForm)
    {u : Nat} (hu : u < base) (φ : PForm)
    (hall : pformVarsAllowed u (extDepLevel Φ base defs) (levelOf Φ.qprefix u) φ = true) :
    pformDepLevel (extDepLevel Φ base defs) φ ≤ levelOf Φ.qprefix u + 1 := by
  refine (pformDepLevel_le_iff _ _ φ).mpr fun v hv => ?_
  rcases (pformVarsAllowed_iff u _ _ φ).mp hall v hv with rfl | hlt
  · rw [extDepLevel_lt_base Φ base defs hu]
  · omega

/-! ### Treelike `EF + ∀-red` (`TreeQEFProof`) & Post-Order Pruned-Subtree Extraction (`Theorem 27`) -/

/-- Treelike `EF + ∀-red` derivation tree over `PForm` (`stdPFormRules` Hilbert axioms `[K, S, DN]`,
Modus Ponens `.mp`, universal reduction `.univRed`, and internal pruned tautological leaf
`.trueLeaf` disallowed in user proofs). -/
inductive TreeQEFDeriv where
  | trueLeaf (φ : PForm) : TreeQEFDeriv
  | hyp (φ : PForm) : TreeQEFDeriv
  | axK (α β : PForm) : TreeQEFDeriv
  | axS (α β γ : PForm) : TreeQEFDeriv
  | axDN (α : PForm) : TreeQEFDeriv
  | mp (left right : TreeQEFDeriv) : TreeQEFDeriv
  | univRed (u : Nat) (b : Bool) (child : TreeQEFDeriv) : TreeQEFDeriv

/-- Formula derived at the root of a `TreeQEFDeriv`. -/
def TreeQEFDeriv.formula : TreeQEFDeriv → PForm
  | .trueLeaf φ => φ
  | .hyp φ => φ
  | .axK α β => α.imp (β.imp α)
  | .axS α β γ => (α.imp (β.imp γ)).imp ((α.imp β).imp (α.imp γ))
  | .axDN α => ((α.imp .bot).imp .bot).imp α
  | .mp left _ => match left.formula with | .imp _ β => β | _ => .bot
  | .univRed u b ch => pformSubstBool u b ch.formula

/-- Number of tree nodes in a `TreeQEFDeriv`. -/
def TreeQEFDeriv.size : TreeQEFDeriv → Nat
  | .trueLeaf _ | .hyp _ | .axK _ _ | .axS _ _ _ | .axDN _ => 1
  | .mp l r => 1 + l.size + r.size
  | .univRed _ _ ch => 1 + ch.size

/-- Number of `.univRed` nodes in a `TreeQEFDeriv`. -/
def TreeQEFDeriv.univRedCount : TreeQEFDeriv → Nat
  | .trueLeaf _ | .hyp _ | .axK _ _ | .axS _ _ _ | .axDN _ => 0
  | .mp l r => l.univRedCount + r.univRedCount
  | .univRed _ _ ch => 1 + ch.univRedCount

/-- Every `TreeQEFDeriv` satisfies `t.univRedCount + 1 ≤ t.size`. -/
theorem TreeQEFDeriv.univRedCount_succ_le_size : ∀ t : TreeQEFDeriv, t.univRedCount + 1 ≤ t.size
  | .trueLeaf _ | .hyp _ | .axK _ _ | .axS _ _ _ | .axDN _ => Nat.le_refl 1
  | .mp l r => by
      have hl := l.univRedCount_succ_le_size
      have hr := r.univRedCount_succ_le_size
      dsimp only [TreeQEFDeriv.univRedCount, TreeQEFDeriv.size]; omega
  | .univRed _ _ ch => by
      have hc := ch.univRedCount_succ_le_size
      dsimp only [TreeQEFDeriv.univRedCount, TreeQEFDeriv.size]; omega

/-- Decidable check whether a `TreeQEFDeriv` contains any internal `.trueLeaf` node. -/
def TreeQEFDeriv.hasTrueLeaf : TreeQEFDeriv → Bool
  | .trueLeaf _ => true
  | .hyp _ | .axK _ _ | .axS _ _ _ | .axDN _ => false
  | .mp l r => l.hasTrueLeaf || r.hasTrueLeaf
  | .univRed _ _ ch => ch.hasTrueLeaf

/-- Post-order listing (deepest children first) of all `(b, child)` pairs from `.univRed u b child`
nodes in `t`. -/
def TreeQEFDeriv.postorderUnivReds (u : Nat) : TreeQEFDeriv → List (Bool × TreeQEFDeriv)
  | .trueLeaf _ | .hyp _ | .axK _ _ | .axS _ _ _ | .axDN _ => []
  | .mp l r => l.postorderUnivReds u ++ r.postorderUnivReds u
  | .univRed v b ch => ch.postorderUnivReds u ++ if v = u then [(b, ch)] else []

/-- Prune all `.univRed u b ch` nodes in `t` into `.trueLeaf (pformSubstBool u b ch.formula)` nodes,
preserving `.formula` identically at every node. -/
def TreeQEFDeriv.pruneU (u : Nat) : TreeQEFDeriv → TreeQEFDeriv
  | .trueLeaf φ => .trueLeaf φ
  | .hyp φ => .hyp φ
  | .axK α β => .axK α β
  | .axS α β γ => .axS α β γ
  | .axDN α => .axDN α
  | .mp l r => .mp (l.pruneU u) (r.pruneU u)
  | .univRed v b ch =>
      if v = u then .trueLeaf (pformSubstBool v b ch.formula) else .univRed v b (ch.pruneU u)

private theorem TreeQEFDeriv.formula_pruneU (u : Nat) :
    ∀ t : TreeQEFDeriv, (t.pruneU u).formula = t.formula
  | .trueLeaf _ | .hyp _ | .axK _ _ | .axS _ _ _ | .axDN _ => rfl
  | .mp l r => by dsimp only [pruneU, formula]; rw [formula_pruneU u l]
  | .univRed v b ch => by
      dsimp only [pruneU]
      by_cases hvu : v = u
      · simp [hvu, formula]
      · simp [hvu, formula, formula_pruneU u ch]

/-- Exact tree-partition identity for `TreeQEFDeriv.univRedCount`: pruning `u` splits `t`'s
universal reductions cleanly between `t.pruneU u` and `t.postorderUnivReds u`. -/
theorem TreeQEFDeriv.univRedCount_pruneU_add_postorder (u : Nat) :
    ∀ t : TreeQEFDeriv,
      (t.pruneU u).univRedCount +
        ((t.postorderUnivReds u).map fun p => (p.2.pruneU u).univRedCount + 1).sum =
      t.univRedCount
  | .trueLeaf _ | .hyp _ | .axK _ _ | .axS _ _ _ | .axDN _ => rfl
  | .mp l r => by
      have hl := univRedCount_pruneU_add_postorder u l
      have hr := univRedCount_pruneU_add_postorder u r
      dsimp only [pruneU, postorderUnivReds, univRedCount]
      rw [List.map_append, List.sum_append]; omega
  | .univRed v b ch => by
      have hc := univRedCount_pruneU_add_postorder u ch
      dsimp only [pruneU, postorderUnivReds, univRedCount]
      by_cases hvu : v = u
      · simp only [hvu, ↓reduceIte, univRedCount, List.map_append, List.sum_append,
          List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
        omega
      · simp only [hvu, ↓reduceIte, univRedCount, List.append_nil]
        omega

/-- Local syntactic validity of a `TreeQEFDeriv` against `Φ`, acyclic extension block `(base, defs)`. -/
def TreeQEFDeriv.isValid (Φ : PCNF) (base : Nat) (defs : List PForm) : TreeQEFDeriv → Bool
  | .trueLeaf _ => false
  | .hyp φ =>
      decide (φ ∈ pefExtHyps base defs ++ pcnfMatrixPForms Φ) &&
      decide (φ.maxVarSucc ≤ base + defs.length)
  | .axK α β => decide ((α.imp (β.imp α)).maxVarSucc ≤ base + defs.length)
  | .axS α β γ =>
      decide (((α.imp (β.imp γ)).imp ((α.imp β).imp (α.imp γ))).maxVarSucc ≤ base + defs.length)
  | .axDN α => decide ((((α.imp .bot).imp .bot).imp α).maxVarSucc ≤ base + defs.length)
  | .mp l r =>
      l.isValid Φ base defs && r.isValid Φ base defs &&
      match l.formula with
      | .imp α _ => decide (r.formula = α)
      | _ => false
  | .univRed u _b ch =>
      ch.isValid Φ base defs &&
      (quantOf Φ.qprefix u == some .univ) &&
      pformVarsAllowed u (extDepLevel Φ base defs) (levelOf Φ.qprefix u) ch.formula

/-- **Treelike `EF + ∀-red` Refutation (`TreeQEFProof Φ`):**
Tree-structured Extended Frege derivation with quantifier-level-tracked extension axioms
`pefExtHyps base defs` and sound universal reduction `∀-red`, concluding `PForm.bot`. -/
structure TreeQEFProof (Φ : PCNF) where
  base : Nat
  base_ge : pcnfVarBound Φ ≤ base
  defs : List PForm
  extValid : pefExtValid base defs
  root : TreeQEFDeriv
  valid : root.isValid Φ base defs = true
  concludes_bot : root.formula = PForm.bot

/-- Node count of a `TreeQEFProof Φ`. -/
def TreeQEFProof.size {Φ : PCNF} (π : TreeQEFProof Φ) : Nat :=
  π.root.size

/-- Internal pruned-tree semantic invariant at quantifier level `k` under partial assignment `cur`. -/
def QEFPrunedValid (Φ : PCNF) (base : Nat) (defs : List PForm) (k : Nat) (cur : QAssign) :
    TreeQEFDeriv → Prop
  | .trueLeaf φ =>
      φ.maxVarSucc ≤ base + defs.length ∧
      pformDepLevel (extDepLevel Φ base defs) φ ≤ k ∧
      φ.eval (pefExtEval base defs cur) = true
  | .hyp φ =>
      φ ∈ pefExtHyps base defs ++ pcnfMatrixPForms Φ ∧
      φ.maxVarSucc ≤ base + defs.length
  | .axK α β => (α.imp (β.imp α)).maxVarSucc ≤ base + defs.length
  | .axS α β γ =>
      ((α.imp (β.imp γ)).imp ((α.imp β).imp (α.imp γ))).maxVarSucc ≤ base + defs.length
  | .axDN α => (((α.imp .bot).imp .bot).imp α).maxVarSucc ≤ base + defs.length
  | .mp l r =>
      QEFPrunedValid Φ base defs k cur l ∧ QEFPrunedValid Φ base defs k cur r ∧
      ∃ α β, l.formula = .imp α β ∧ r.formula = α
  | .univRed u _ ch =>
      QEFPrunedValid Φ base defs k cur ch ∧
      quantOf Φ.qprefix u = some .univ ∧
      k ≤ levelOf Φ.qprefix u ∧
      pformVarsAllowed u (extDepLevel Φ base defs) (levelOf Φ.qprefix u) ch.formula = true

private theorem qefPrunedValid_of_isValid {Φ : PCNF} {base : Nat} {defs : List PForm}
    {cur : QAssign} :
    ∀ {t : TreeQEFDeriv}, t.isValid Φ base defs = true → QEFPrunedValid Φ base defs 0 cur t
  | .trueLeaf _, hv => by cases hv
  | .hyp φ, hv => by
      simp only [TreeQEFDeriv.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      exact hv
  | .axK _ _, hv => by dsimp only [QEFPrunedValid]; exact of_decide_eq_true hv
  | .axS _ _ _, hv => by dsimp only [QEFPrunedValid]; exact of_decide_eq_true hv
  | .axDN _, hv => by dsimp only [QEFPrunedValid]; exact of_decide_eq_true hv
  | .mp l r, hv => by
      simp only [TreeQEFDeriv.isValid, Bool.and_eq_true] at hv
      rcases hv with ⟨⟨hl, hr⟩, hmp⟩
      cases hlf : l.formula with
      | var _ => rw [hlf] at hmp; cases hmp
      | bot => rw [hlf] at hmp; cases hmp
      | imp α β =>
          rw [hlf] at hmp
          exact ⟨qefPrunedValid_of_isValid hl, qefPrunedValid_of_isValid hr,
            α, β, hlf, of_decide_eq_true hmp⟩
  | .univRed u b ch, hv => by
      simp only [TreeQEFDeriv.isValid, Bool.and_eq_true, beq_iff_eq] at hv
      exact ⟨qefPrunedValid_of_isValid hv.1.1, hv.1.2, Nat.zero_le _, hv.2⟩

private theorem qefPrunedValid_maxVarSucc {Φ : PCNF} {base : Nat} {defs : List PForm}
    {k : Nat} {cur : QAssign} :
    ∀ {t : TreeQEFDeriv}, QEFPrunedValid Φ base defs k cur t →
      t.formula.maxVarSucc ≤ base + defs.length
  | .trueLeaf _, h => h.1
  | .hyp _, h => h.2
  | .axK _ _, h | .axS _ _ _, h | .axDN _, h => h
  | .mp l _, ⟨hl, _, α, β, hlf, _⟩ => by
      have hlm := qefPrunedValid_maxVarSucc hl
      rw [hlf] at hlm
      dsimp only [TreeQEFDeriv.formula]; rw [hlf]
      exact Nat.le_trans (Nat.le_max_right _ _) hlm
  | .univRed u b ch, ⟨hch, _, _, _⟩ =>
      Nat.le_trans (maxVarSucc_pformSubstBool_le u b ch.formula) (qefPrunedValid_maxVarSucc hch)

private theorem qefPrunedValid_step_update {Φ : PCNF} {base : Nat} {defs : List PForm}
    (hvalid : pefExtValid base defs) {k : Nat} {cur : QAssign} {w : Nat} {b : Bool}
    (hw_ge : k ≤ levelOf Φ.qprefix w)
    {t : TreeQEFDeriv} (ht : QEFPrunedValid Φ base defs k cur t)
    (hno_k : ∀ v, quantOf Φ.qprefix v = some .univ → levelOf Φ.qprefix v = k →
      t.postorderUnivReds v = []) :
    QEFPrunedValid Φ base defs (k + 1) (updateAssign cur w b) t := by
  induction t with
  | trueLeaf φ =>
      obtain ⟨hmax, hdep, hev⟩ := ht
      refine ⟨hmax, Nat.le_trans hdep (Nat.le_succ k), ?_⟩
      rw [← hev]
      apply PForm.eval_congr_occurs
      intro v hv
      have hv_lt : v < base + defs.length :=
        Nat.lt_of_lt_of_le (PForm.lt_maxVarSucc_of_occursIn hv) hmax
      have hv_dep : extDepLevel Φ base defs v ≤ k :=
        (pformDepLevel_le_iff _ k φ).mp hdep v hv
      refine pefExtEval_congr_depLevel Φ base defs hvalid k ?_ v hv_lt hv_dep
      intro z _ hz_lev
      have hzw : z ≠ w := by intro heq; subst heq; omega
      exact updateAssign_ne cur hzw b
  | hyp _ | axK _ _ | axS _ _ _ | axDN _ => exact ht
  | mp l r ihl ihr =>
      obtain ⟨hl, hr, α, β, hlf, hrf⟩ := ht
      refine ⟨ihl hl fun v hqv hlv => ?_, ihr hr fun v hqv hlv => ?_, α, β, hlf, hrf⟩
      · have h := hno_k v hqv hlv
        dsimp only [TreeQEFDeriv.postorderUnivReds] at h
        exact (List.append_eq_nil_iff.mp h).1
      · have h := hno_k v hqv hlv
        dsimp only [TreeQEFDeriv.postorderUnivReds] at h
        exact (List.append_eq_nil_iff.mp h).2
  | univRed v bv ch ih =>
      obtain ⟨hch, hqv, hlev, hall⟩ := ht
      have hne_k : levelOf Φ.qprefix v ≠ k := by
        intro heq
        have h := hno_k v hqv heq
        simp only [TreeQEFDeriv.postorderUnivReds, ↓reduceIte] at h
        have := List.append_eq_nil_iff.mp h
        cases this.2
      refine ⟨ih hch fun v' hqv' hlv' => ?_, hqv, by omega, hall⟩
      have h := hno_k v' hqv' hlv'
      dsimp only [TreeQEFDeriv.postorderUnivReds] at h
      exact (List.append_eq_nil_iff.mp h).1

private theorem qefPrunedValid_pruneU {Φ : PCNF} {base : Nat} {defs : List PForm}
    {k : Nat} {cur : QAssign} {u : Nat} (hu_lev : levelOf Φ.qprefix u = k) :
    ∀ {t : TreeQEFDeriv}, QEFPrunedValid Φ base defs k cur t →
      (∀ p ∈ t.postorderUnivReds u,
        (pformSubstBool u p.1 p.2.formula).eval (pefExtEval base defs cur) = true) →
      QEFPrunedValid Φ base defs k cur (t.pruneU u) ∧ (t.pruneU u).postorderUnivReds u = []
  | .trueLeaf _, ht, _ => ⟨ht, rfl⟩
  | .hyp _, ht, _ | .axK _ _, ht, _ | .axS _ _ _, ht, _ | .axDN _, ht, _ => ⟨ht, rfl⟩
  | .mp l r, ⟨hl, hr, α, β, hlf, hrf⟩, htrue => by
      obtain ⟨hl', hnl⟩ := qefPrunedValid_pruneU hu_lev hl fun p hp =>
        htrue p (List.mem_append_left _ hp)
      obtain ⟨hr', hnr⟩ := qefPrunedValid_pruneU hu_lev hr fun p hp =>
        htrue p (List.mem_append_right _ hp)
      refine ⟨⟨hl', hr', α, β, by rw [TreeQEFDeriv.formula_pruneU, hlf],
        by rw [TreeQEFDeriv.formula_pruneU, hrf]⟩, ?_⟩
      simp [TreeQEFDeriv.pruneU, TreeQEFDeriv.postorderUnivReds, hnl, hnr]
  | .univRed v b ch, ⟨hch, hqv, hlev, hall⟩, htrue => by
      dsimp only [TreeQEFDeriv.pruneU]
      by_cases hvu : v = u
      · subst hvu
        simp only [↓reduceIte]
        have hev := htrue (b, ch) (by simp [TreeQEFDeriv.postorderUnivReds])
        have hmax := Nat.le_trans (maxVarSucc_pformSubstBool_le v b ch.formula)
          (qefPrunedValid_maxVarSucc hch)
        have hdep := pformDepLevel_substBool_le _ v k b ch.formula (hu_lev ▸ hall)
        exact ⟨⟨hmax, hdep, hev⟩, rfl⟩
      · simp only [hvu, ↓reduceIte]
        obtain ⟨hch', hnch⟩ := qefPrunedValid_pruneU hu_lev hch fun p hp =>
          htrue p (List.mem_append_left _ hp)
        refine ⟨⟨hch', hqv, hlev, by rw [TreeQEFDeriv.formula_pruneU]; exact hall⟩, ?_⟩
        simp [TreeQEFDeriv.postorderUnivReds, hvu, hnch]

private theorem find?_postorderUnivReds_minimal {u : Nat} {pred : Bool × TreeQEFDeriv → Bool} :
    ∀ {t : TreeQEFDeriv} {b : Bool} {ch : TreeQEFDeriv},
      (t.postorderUnivReds u).find? pred = some (b, ch) →
      ∀ q ∈ ch.postorderUnivReds u, pred q = false
  | .trueLeaf _, _, _, h => by cases h
  | .hyp _, _, _, h | .axK _ _, _, _, h | .axS _ _ _, _, _, h | .axDN _, _, _, h => by cases h
  | .mp l r, _, _, h => by
      dsimp only [TreeQEFDeriv.postorderUnivReds] at h
      rw [List.find?_append] at h
      cases hl : (l.postorderUnivReds u).find? pred with
      | some p =>
          rw [hl] at h; cases h
          exact find?_postorderUnivReds_minimal hl
      | none =>
          rw [hl] at h
          exact find?_postorderUnivReds_minimal h
  | .univRed v bv ch₀, _, _, h => by
      dsimp only [TreeQEFDeriv.postorderUnivReds] at h
      rw [List.find?_append] at h
      cases hc : (ch₀.postorderUnivReds u).find? pred with
      | some p =>
          rw [hc] at h; cases h
          exact find?_postorderUnivReds_minimal hc
      | none =>
          rw [hc] at h
          by_cases hvu : v = u
          · simp only [hvu, ↓reduceIte, List.find?] at h
            cases hp : pred (bv, ch₀) with
            | false => rw [hp] at h; cases h
            | true =>
                rw [hp] at h
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
                intro q hq
                have hn := List.find?_eq_none.mp hc q hq
                cases hq' : pred q with
                | false => rfl
                | true => rw [hq'] at hn; exact False.elim (hn rfl)
          · simp [hvu] at h

private theorem qefPrunedValid_mem_postorder {Φ : PCNF} {base : Nat} {defs : List PForm}
    {k : Nat} {cur : QAssign} {u : Nat} :
    ∀ {t : TreeQEFDeriv}, QEFPrunedValid Φ base defs k cur t →
      ∀ {b : Bool} {ch : TreeQEFDeriv}, (b, ch) ∈ t.postorderUnivReds u →
        QEFPrunedValid Φ base defs k cur ch ∧
        pformVarsAllowed u (extDepLevel Φ base defs) (levelOf Φ.qprefix u) ch.formula = true
  | .trueLeaf _, _, _, _, h => by cases h
  | .hyp _, _, _, _, h | .axK _ _, _, _, _, h | .axS _ _ _, _, _, _, h | .axDN _, _, _, _, h => by
      cases h
  | .mp l r, ⟨hl, hr, _, _, _, _⟩, _, _, hmem => by
      rcases List.mem_append.mp hmem with h1 | h2
      · exact qefPrunedValid_mem_postorder hl h1
      · exact qefPrunedValid_mem_postorder hr h2
  | .univRed v bv ch₀, ⟨hch₀, _, _, hall₀⟩, _, _, hmem => by
      rcases List.mem_append.mp hmem with h1 | h2
      · exact qefPrunedValid_mem_postorder hch₀ h1
      · by_cases hvu : v = u
        · subst hvu
          simp only [↓reduceIte, List.mem_singleton, Prod.mk.injEq] at h2
          rcases h2 with ⟨rfl, rfl⟩
          exact ⟨hch₀, hall₀⟩
        · simp [hvu] at h2

private theorem qefPrunedValid_end_sound {Φ : PCNF} {base : Nat} {defs : List PForm}
    (hbase : pcnfVarBound Φ ≤ base) (hvalid : pefExtValid base defs)
    {cur : QAssign} (hmat : evalMatrix Φ.matrix cur = true) :
    ∀ {t : TreeQEFDeriv}, QEFPrunedValid Φ base defs Φ.qprefix.length cur t →
      t.formula.eval (pefExtEval base defs cur) = true
  | .trueLeaf _, h => h.2.2
  | .hyp φ, ⟨hmem, _⟩ => by
      rcases List.mem_append.mp hmem with hext | hmx
      · exact pefExtEval_satisfies base defs cur hvalid φ hext
      · have hsat_ext : evalMatrix Φ.matrix (pefExtEval base defs cur) = true := by
          rw [← hmat]
          apply evalMatrix_congr
          intro c hc l hl
          exact pefExtEval_lt base defs cur
            (Nat.lt_of_lt_of_le (lt_pcnfVarBound_of_mem_matrix hc hl) hbase)
        exact (pcnfMatrixPForms_eval_iff Φ _).mpr hsat_ext φ hmx
  | .axK α β, _ => by
      dsimp only [TreeQEFDeriv.formula, PForm.eval]
      cases α.eval (pefExtEval base defs cur) <;> cases β.eval (pefExtEval base defs cur) <;> rfl
  | .axS α β γ, _ => by
      dsimp only [TreeQEFDeriv.formula, PForm.eval]
      cases α.eval (pefExtEval base defs cur) <;> cases β.eval (pefExtEval base defs cur) <;>
        cases γ.eval (pefExtEval base defs cur) <;> rfl
  | .axDN α, _ => by
      dsimp only [TreeQEFDeriv.formula, PForm.eval]
      cases α.eval (pefExtEval base defs cur) <;> rfl
  | .mp l r, ⟨hl, hr, α, β, hlf, hrf⟩ => by
      have hle := qefPrunedValid_end_sound hbase hvalid hmat hl
      have hre := qefPrunedValid_end_sound hbase hvalid hmat hr
      rw [hlf] at hle; rw [hrf] at hre
      dsimp only [TreeQEFDeriv.formula]; rw [hlf]
      dsimp only [PForm.eval] at hle
      rw [hre] at hle
      simpa using hle
  | .univRed u _ _, ⟨_, hqu, hlev, _⟩ => by
      have hlt := levelOf_lt_length_iff_mem_vars.mpr (mem_vars_of_quantOf_eq_some hqu)
      omega

/-- Single universal-round step of our post-order pruned-subtree `TreeQEF` strategy extractor. -/
def treeQEFStep (base : Nat) (defs : List PForm) (u : Nat)
    (cur : QAssign) (t : TreeQEFDeriv) : Bool × TreeQEFDeriv :=
  match (t.postorderUnivReds u).find? (fun p =>
      !(pformSubstBool u p.1 p.2.formula).eval (pefExtEval base defs cur)) with
  | some (b, ch) => (b, ch.pruneU u)
  | none => (false, t.pruneU u)

/-- Prefix-ordered execution of the post-order pruned-subtree `TreeQEF` strategy extractor. -/
def runTreeQEF (base : Nat) (defs : List PForm) :
    Prefix → QAssign → TreeQEFDeriv → QAssign → QAssign × TreeQEFDeriv × List Bool
  | [], cur, t, _ => (cur, t, [])
  | (.exist, x) :: rest, cur, t, e =>
      runTreeQEF base defs rest (updateAssign cur x (e x)) t e
  | (.univ, u) :: rest, cur, t, e =>
      let st := treeQEFStep base defs u cur t
      let res := runTreeQEF base defs rest (updateAssign cur u st.1) st.2 e
      (res.1, res.2.1, st.1 :: res.2.2)

/-- Finite response-vector cover for `runTreeQEF`, independent of existential play `e`. -/
def qefRespCover : Prefix → TreeQEFDeriv → List (List Bool)
  | [], _ => [[]]
  | (.exist, _) :: rest, t => qefRespCover rest t
  | (.univ, u) :: rest, t =>
      ((qefRespCover rest (t.pruneU u)).map (false :: ·)) ++
      ((t.postorderUnivReds u).flatMap fun p => (qefRespCover rest (p.2.pruneU u)).map (p.1 :: ·))

private theorem qefRespCover_length_le :
    ∀ (P : Prefix) (t : TreeQEFDeriv), (qefRespCover P t).length ≤ t.univRedCount + 1
  | [], _ => Nat.succ_le_succ (Nat.zero_le _)
  | (.exist, _) :: rest, t => qefRespCover_length_le rest t
  | (.univ, u) :: rest, t => by
      dsimp only [qefRespCover]
      rw [List.length_append, List.length_map]
      have h1 := qefRespCover_length_le rest (t.pruneU u)
      have h2 : ∀ ps : List (Bool × TreeQEFDeriv),
          (ps.flatMap fun p => (qefRespCover rest (p.2.pruneU u)).map (p.1 :: ·)).length ≤
          (ps.map fun p => (p.2.pruneU u).univRedCount + 1).sum := by
        intro ps; induction ps with
        | nil => exact Nat.le_refl 0
        | cons p ps ih =>
            rw [List.flatMap_cons, List.length_append, List.length_map, List.map_cons, List.sum_cons]
            exact Nat.add_le_add (qefRespCover_length_le rest (p.2.pruneU u)) ih
      have hpart := TreeQEFDeriv.univRedCount_pruneU_add_postorder u t
      have h2' := h2 (t.postorderUnivReds u)
      omega

private theorem runTreeQEF_mem_cover (base : Nat) (defs : List PForm) :
    ∀ (P : Prefix) (cur : QAssign) (t : TreeQEFDeriv) (e : QAssign),
      (runTreeQEF base defs P cur t e).2.2 ∈ qefRespCover P t
  | [], _, _, _ => List.mem_cons_self
  | (.exist, x) :: rest, cur, t, e =>
      runTreeQEF_mem_cover base defs rest (updateAssign cur x (e x)) t e
  | (.univ, u) :: rest, cur, t, e => by
      dsimp only [runTreeQEF, treeQEFStep, qefRespCover]
      cases hf : (t.postorderUnivReds u).find? (fun p =>
          !(pformSubstBool u p.1 p.2.formula).eval (pefExtEval base defs cur)) with
      | none =>
          exact List.mem_append_left _ (List.mem_map_of_mem
            (runTreeQEF_mem_cover base defs rest (updateAssign cur u false) (t.pruneU u) e))
      | some p =>
          have hpm := List.mem_of_find?_eq_some hf
          exact List.mem_append_right _ (List.mem_flatMap.mpr
            ⟨p, hpm, List.mem_map_of_mem
              (runTreeQEF_mem_cover base defs rest (updateAssign cur u p.1) (p.2.pruneU u) e)⟩)

private theorem runTreeQEF_append (base : Nat) (defs : List PForm)
    (P₁ P₂ : Prefix) (cur : QAssign) (t : TreeQEFDeriv) (e : QAssign) :
    let r₁ := runTreeQEF base defs P₁ cur t e
    let r₂ := runTreeQEF base defs P₂ r₁.1 r₁.2.1 e
    runTreeQEF base defs (P₁ ++ P₂) cur t e = (r₂.1, r₂.2.1, r₁.2.2 ++ r₂.2.2) := by
  induction P₁ generalizing cur t with
  | nil => simp [runTreeQEF]
  | cons hd rest ih =>
      rcases hd with ⟨q, v⟩
      cases q with
      | exist => exact ih (updateAssign cur v (e v)) t
      | univ =>
          dsimp only [List.cons_append, runTreeQEF]
          have h := ih (updateAssign cur v (treeQEFStep base defs v cur t).1)
            (treeQEFStep base defs v cur t).2
          dsimp only at h ⊢
          rw [h]

private theorem runTreeQEF_congr_exist (base : Nat) (defs : List PForm)
    (P : Prefix) (cur : QAssign) (t : TreeQEFDeriv) {e₁ e₂ : QAssign}
    (hag : ∀ x, (.exist, x) ∈ P → e₁ x = e₂ x) :
    runTreeQEF base defs P cur t e₁ = runTreeQEF base defs P cur t e₂ := by
  induction P generalizing cur t with
  | nil => rfl
  | cons hd rest ih =>
      rcases hd with ⟨q, v⟩
      cases q with
      | exist =>
          dsimp only [runTreeQEF]
          rw [hag v List.mem_cons_self]
          exact ih _ _ fun x hx => hag x (List.mem_cons_of_mem _ hx)
      | univ =>
          dsimp only [runTreeQEF]
          rw [ih _ _ fun x hx => hag x (List.mem_cons_of_mem _ hx)]

private theorem runTreeQEF_preserves_other (base : Nat) (defs : List PForm)
    (P : Prefix) (cur : QAssign) (t : TreeQEFDeriv) (e : QAssign)
    {v : Nat} (hv : v ∉ prefixVars P) :
    (runTreeQEF base defs P cur t e).1 v = cur v := by
  induction P generalizing cur t with
  | nil => rfl
  | cons hd rest ih =>
      rcases hd with ⟨q, w⟩
      have hvw : v ≠ w := fun h => hv (h ▸ List.mem_cons_self)
      have hrest : v ∉ prefixVars rest := fun h => hv (List.mem_cons_of_mem _ h)
      cases q with
      | exist =>
          dsimp only [runTreeQEF]
          rw [ih _ _ hrest, updateAssign_ne cur hvw]
      | univ =>
          dsimp only [runTreeQEF]
          rw [ih _ _ hrest, updateAssign_ne cur hvw]

/-- Causal universal winning strategy extracted from a `TreeQEFProof Φ` via post-order
pruned-subtree traversal (`[P2-SB22-E1]`-safe for arbitrary non-monotone `∀-red` order). -/
def extractTreeQEFStrategy {Φ : PCNF} (π : TreeQEFProof Φ) : UnivStrategy Φ where
  resp u e :=
    let pre := runTreeQEF π.base π.defs (prefixBeforeVar u Φ.qprefix) (fun _ => false) π.root e
    (treeQEFStep π.base π.defs u pre.1 pre.2.1).1
  respects_prefix u hu a₁ a₂ hag := by
    obtain ⟨hsplit, _, hlen⟩ := prefix_split_at_var hu
    have hcongr : runTreeQEF π.base π.defs (prefixBeforeVar u Φ.qprefix) (fun _ => false) π.root a₁ =
        runTreeQEF π.base π.defs (prefixBeforeVar u Φ.qprefix) (fun _ => false) π.root a₂ := by
      refine runTreeQEF_congr_exist π.base π.defs _ _ _ fun x hx => ?_
      have hnd := hsplit ▸ Φ.wf_prefix
      obtain ⟨hqx, hlt⟩ := prefix_before_mem_lt hnd hx
      rw [← hsplit] at hqx hlt
      exact hag x hqx (hlen ▸ hlt)
    rw [hcongr]

private theorem extractTreeQEFStrategy_matches_run {Φ : PCNF} (π : TreeQEFProof Φ) (e : QAssign) :
    ∀ (P₁ P₂ : Prefix), Φ.qprefix = P₁ ++ P₂ →
      let r₁ := runTreeQEF π.base π.defs P₁ (fun _ => false) π.root e
      let r₂ := runTreeQEF π.base π.defs P₂ r₁.1 r₁.2.1 e
      (∀ v ∈ prefixVars P₂, r₂.1 v = (extractTreeQEFStrategy π).playAssign e v) ∧
      r₂.2.2 = strategyBlockResponse (extractTreeQEFStrategy π) (univVars P₂) e := by
  intro P₁ P₂
  induction P₂ generalizing P₁ with
  | nil => intro _; exact ⟨fun _ h => (by cases h), rfl⟩
  | cons hd rest ih =>
      intro hsplit
      rcases hd with ⟨q, w⟩
      have hnd : (prefixVars (P₁ ++ (q, w) :: rest)).Nodup := hsplit ▸ Φ.wf_prefix
      have hsplit' : Φ.qprefix = (P₁ ++ [(q, w)]) ++ rest := by simp [hsplit]
      have hqw : quantOf Φ.qprefix w = some q := by
        have h1 : (q, w) ∈ P₁ ++ [(q, w)] := List.mem_append_right _ List.mem_cons_self
        have := (prefix_before_mem_lt (hsplit' ▸ Φ.wf_prefix) h1).1
        rwa [← hsplit'] at this
      have hw_nin_P₁ : w ∉ prefixVars P₁ := by
        rw [prefixVars, List.map_append, List.map_cons] at hnd
        have hdis := (List.nodup_append.mp hnd).2.2
        intro hm; exact hdis w hm w List.mem_cons_self rfl
      have hw_nin_rest : w ∉ prefixVars rest := by
        rw [prefixVars, List.map_append, List.map_cons] at hnd
        exact (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1
      have hih := ih (P₁ ++ [(q, w)]) hsplit'
      have happ := runTreeQEF_append π.base π.defs P₁ [(q, w)] (fun _ => false) π.root e
      cases q with
      | exist =>
          dsimp only [runTreeQEF, List.append_nil] at happ hih ⊢
          rw [happ] at hih
          refine ⟨fun v hv => ?_, hih.2⟩
          rcases List.mem_cons.mp hv with rfl | hv'
          · rw [runTreeQEF_preserves_other _ _ rest _ _ e hw_nin_rest, updateAssign_self]
            simp [UnivStrategy.playAssign, hqw]
          · exact hih.1 v hv'
      | univ =>
          have hpre_eq : prefixBeforeVar w Φ.qprefix = P₁ := by
            have haux : ∀ (A B : Prefix), w ∉ prefixVars A →
                prefixBeforeVar w (A ++ (Quant.univ, w) :: B) = A := by
              intro A B hnin; induction A with
              | nil => simp [prefixBeforeVar]
              | cons p ps iha =>
                  rcases p with ⟨qp, vp⟩
                  have hne : vp ≠ w := fun h => hnin (h ▸ List.mem_cons_self)
                  simp [prefixBeforeVar, hne, iha (fun h => hnin (List.mem_cons_of_mem _ h))]
            rw [hsplit]; exact haux P₁ rest hw_nin_P₁
          dsimp only [runTreeQEF, List.append_nil] at happ hih ⊢
          rw [happ] at hih
          have hresp_w : (extractTreeQEFStrategy π).resp w e =
              (treeQEFStep π.base π.defs w
                (runTreeQEF π.base π.defs P₁ (fun _ => false) π.root e).1
                (runTreeQEF π.base π.defs P₁ (fun _ => false) π.root e).2.1).1 := by
            dsimp only [extractTreeQEFStrategy]
            rw [hpre_eq]
          refine ⟨fun v hv => ?_, ?_⟩
          · rcases List.mem_cons.mp hv with rfl | hv'
            · rw [runTreeQEF_preserves_other _ _ rest _ _ e hw_nin_rest, updateAssign_self]
              simp [UnivStrategy.playAssign, hqw, hresp_w]
            · exact hih.1 v hv'
          · have huv : univVars ((Quant.univ, w) :: rest) = w :: univVars rest := by
              simp [univVars]
            rw [huv]
            simp only [strategyBlockResponse, List.map_cons, hresp_w]
            exact congrArg (_ :: ·) hih.2

private theorem runTreeQEF_maintains_inv {Φ : PCNF} (π : TreeQEFProof Φ) (e : QAssign) :
    ∀ (P₁ P₂ : Prefix), Φ.qprefix = P₁ ++ P₂ →
      ∀ (cur : QAssign) (t : TreeQEFDeriv),
        QEFPrunedValid Φ π.base π.defs P₁.length cur t →
        pformDepLevel (extDepLevel Φ π.base π.defs) t.formula ≤ P₁.length →
        t.formula.eval (pefExtEval π.base π.defs cur) = false →
        let res := runTreeQEF π.base π.defs P₂ cur t e
        QEFPrunedValid Φ π.base π.defs Φ.qprefix.length res.1 res.2.1 ∧
        res.2.1.formula.eval (pefExtEval π.base π.defs res.1) = false := by
  intro P₁ P₂
  induction P₂ generalizing P₁ with
  | nil =>
      intro hsplit cur t hval _ hfal
      rw [List.append_nil] at hsplit
      rw [hsplit]; exact ⟨hval, hfal⟩
  | cons hd rest ih =>
      intro hsplit cur t hval hdep hfal
      rcases hd with ⟨q, w⟩
      have hsplit' : Φ.qprefix = (P₁ ++ [(q, w)]) ++ rest := by simp [hsplit]
      have hnd : (prefixVars (P₁ ++ (q, w) :: rest)).Nodup := hsplit ▸ Φ.wf_prefix
      have hw_nin : w ∉ prefixVars P₁ := by
        rw [prefixVars, List.map_append, List.map_cons] at hnd
        intro hm; exact (List.nodup_append.mp hnd).2.2 w hm w List.mem_cons_self rfl
      have hw_lev : levelOf Φ.qprefix w = P₁.length := by
        rw [hsplit, levelOf_append_right hw_nin]; simp [levelOf]
      have hw_q : quantOf Φ.qprefix w = some q := by
        have := (prefix_before_mem_lt (hsplit' ▸ Φ.wf_prefix)
          (List.mem_append_right _ List.mem_cons_self)).1
        rwa [← hsplit'] at this
      have hlen' : (P₁ ++ [(q, w)]).length = P₁.length + 1 := by simp
      have hcongr_le : ∀ (b : Bool) (φ : PForm),
          φ.maxVarSucc ≤ π.base + π.defs.length →
          pformDepLevel (extDepLevel Φ π.base π.defs) φ ≤ P₁.length →
          φ.eval (pefExtEval π.base π.defs (updateAssign cur w b)) =
          φ.eval (pefExtEval π.base π.defs cur) := by
        intro b φ hmax hdp
        apply PForm.eval_congr_occurs
        intro v hv
        refine pefExtEval_congr_depLevel Φ π.base π.defs π.extValid P₁.length ?_ v
          (Nat.lt_of_lt_of_le (PForm.lt_maxVarSucc_of_occursIn hv) hmax)
          ((pformDepLevel_le_iff _ _ φ).mp hdp v hv)
        intro z _ hz_lev
        have hzw : z ≠ w := by intro heq; subst heq; omega
        exact updateAssign_ne cur hzw b
      cases q with
      | exist =>
          dsimp only [runTreeQEF]
          have hval' : QEFPrunedValid Φ π.base π.defs (P₁ ++ [(Quant.exist, w)]).length
              (updateAssign cur w (e w)) t := by
            rw [hlen']
            refine qefPrunedValid_step_update π.extValid (hw_lev ▸ Nat.le_refl _) hval fun v hqv hlv => ?_
            have hvw : v = w := levelOf_inj_of_nodup Φ.wf_prefix
              (mem_vars_of_quantOf_eq_some hqv) (mem_vars_of_quantOf_eq_some hw_q)
              (hlv.trans hw_lev.symm)
            rw [hvw, hw_q] at hqv; cases hqv
          have hfal' : t.formula.eval (pefExtEval π.base π.defs (updateAssign cur w (e w))) = false := by
            rw [hcongr_le (e w) t.formula (qefPrunedValid_maxVarSucc hval) hdep, hfal]
          exact ih (P₁ ++ [(Quant.exist, w)]) hsplit' _ _ hval' (by omega) hfal'
      | univ =>
          dsimp only [runTreeQEF, treeQEFStep]
          cases hf : (t.postorderUnivReds w).find? (fun p =>
              !(pformSubstBool w p.1 p.2.formula).eval (pefExtEval π.base π.defs cur)) with
          | none =>
              have hall_true : ∀ p ∈ t.postorderUnivReds w,
                  (pformSubstBool w p.1 p.2.formula).eval (pefExtEval π.base π.defs cur) = true := by
                intro p hp
                have hn := List.find?_eq_none.mp hf p hp
                cases hev : (pformSubstBool w p.1 p.2.formula).eval (pefExtEval π.base π.defs cur) with
                | true => rfl
                | false => rw [hev] at hn; exact False.elim (hn rfl)
              obtain ⟨hpr_val, hpr_no⟩ := qefPrunedValid_pruneU hw_lev hval hall_true
              have hval' : QEFPrunedValid Φ π.base π.defs (P₁ ++ [(Quant.univ, w)]).length
                  (updateAssign cur w false) (t.pruneU w) := by
                rw [hlen']
                refine qefPrunedValid_step_update π.extValid (hw_lev ▸ Nat.le_refl _) hpr_val
                  fun v hqv hlv => ?_
                have hvw : v = w := levelOf_inj_of_nodup Φ.wf_prefix
                  (mem_vars_of_quantOf_eq_some hqv) (mem_vars_of_quantOf_eq_some hw_q)
                  (hlv.trans hw_lev.symm)
                subst hvw; exact hpr_no
              have hdep' : pformDepLevel (extDepLevel Φ π.base π.defs) (t.pruneU w).formula ≤
                  (P₁ ++ [(Quant.univ, w)]).length := by
                rw [TreeQEFDeriv.formula_pruneU, hlen']; omega
              have hfal' : (t.pruneU w).formula.eval
                  (pefExtEval π.base π.defs (updateAssign cur w false)) = false := by
                rw [TreeQEFDeriv.formula_pruneU,
                  hcongr_le false t.formula (qefPrunedValid_maxVarSucc hval) hdep, hfal]
              exact ih (P₁ ++ [(Quant.univ, w)]) hsplit' _ _ hval' hdep' hfal'
          | some p =>
              rcases p with ⟨b, ch⟩
              have hp_mem := List.mem_of_find?_eq_some hf
              have hp_fal : (pformSubstBool w b ch.formula).eval (pefExtEval π.base π.defs cur) = false := by
                have hs := List.find?_some (p := fun p : Bool × TreeQEFDeriv =>
                  !(pformSubstBool w p.1 p.2.formula).eval (pefExtEval π.base π.defs cur)) hf
                simpa only [Bool.not_eq_true'] using hs
              obtain ⟨hch_val, hch_all⟩ := qefPrunedValid_mem_postorder hval hp_mem
              have hch_true : ∀ q ∈ ch.postorderUnivReds w,
                  (pformSubstBool w q.1 q.2.formula).eval (pefExtEval π.base π.defs cur) = true := by
                intro q hq
                have hmin := find?_postorderUnivReds_minimal hf q hq
                simpa only [Bool.not_eq_false'] using hmin
              obtain ⟨hpr_val, hpr_no⟩ := qefPrunedValid_pruneU hw_lev hch_val hch_true
              have hval' : QEFPrunedValid Φ π.base π.defs (P₁ ++ [(Quant.univ, w)]).length
                  (updateAssign cur w b) (ch.pruneU w) := by
                rw [hlen']
                refine qefPrunedValid_step_update π.extValid (hw_lev ▸ Nat.le_refl _) hpr_val
                  fun v hqv hlv => ?_
                have hvw : v = w := levelOf_inj_of_nodup Φ.wf_prefix
                  (mem_vars_of_quantOf_eq_some hqv) (mem_vars_of_quantOf_eq_some hw_q)
                  (hlv.trans hw_lev.symm)
                subst hvw; exact hpr_no
              have hw_lt_base : w < π.base :=
                Nat.lt_of_lt_of_le (lt_pcnfVarBound_of_mem_prefixVars (mem_vars_of_quantOf_eq_some hw_q))
                  π.base_ge
              have hdep' : pformDepLevel (extDepLevel Φ π.base π.defs) (ch.pruneU w).formula ≤
                  (P₁ ++ [(Quant.univ, w)]).length := by
                rw [TreeQEFDeriv.formula_pruneU, hlen', ← hw_lev]
                exact pformDepLevel_child_le Φ π.base π.defs hw_lt_base ch.formula hch_all
              have hfal' : (ch.pruneU w).formula.eval
                  (pefExtEval π.base π.defs (updateAssign cur w b)) = false := by
                rw [TreeQEFDeriv.formula_pruneU, ← hp_fal, eval_pformSubstBool]
                apply PForm.eval_congr_occurs
                intro v hv
                have hv_lt : v < π.base + π.defs.length :=
                  Nat.lt_of_lt_of_le (PForm.lt_maxVarSucc_of_occursIn hv)
                    (qefPrunedValid_maxVarSucc hch_val)
                rcases (pformVarsAllowed_iff w _ _ ch.formula).mp hch_all v hv with rfl | hlt
                · rw [pefExtEval_lt _ _ _ hw_lt_base, updateAssign_self, updateAssign_self]
                · have hvw : v ≠ w := by
                    intro heq; subst heq
                    rw [extDepLevel_lt_base Φ π.base π.defs hw_lt_base] at hlt; omega
                  rw [updateAssign_ne _ hvw]
                  refine pefExtEval_congr_depLevel Φ π.base π.defs π.extValid (levelOf Φ.qprefix w)
                    ?_ v hv_lt (by omega)
                  intro z _ hz_lev
                  have hzw : z ≠ w := by intro heq; subst heq; omega
                  exact updateAssign_ne cur hzw b
              exact ih (P₁ ++ [(Quant.univ, w)]) hsplit' _ _ hval' hdep' hfal'

/-- **SB '22 Theorem 27 — Treelike `EF + ∀-red` Strategy-Size Lower Bound (Inline, Choice-Free):**
For every closed `PCNF` `Φ` and every treelike `EF + ∀-red` refutation `π : TreeQEFProof Φ`
(including non-monotone `∀-red` orders and arbitrary shared acyclic extension axioms),
`extractTreeQEFStrategy π` is a winning universal strategy emitting at most `π.root.univRedCount + 1`
distinct joint universal response vectors, certifying:
- `evalPCNF Φ = false`,
- `qbfCost Φ ≤ qbfTotalCost Φ ≤ π.root.univRedCount + 1 ≤ π.size`. -/
theorem sb22_theorem27_treeQEF_size_ge_qbfTotalCost {Φ : PCNF} (π : TreeQEFProof Φ) :
    evalPCNF Φ = false ∧
    qbfCost Φ ≤ π.size ∧
    qbfTotalCost Φ ≤ π.root.univRedCount + 1 ∧
    qbfTotalCost Φ ≤ π.size := by
  let S := extractTreeQEFStrategy π
  have hS_win : S.falsifies := by
    intro e
    have hmatch := extractTreeQEFStrategy_matches_run π e [] Φ.qprefix rfl
    have hinv := runTreeQEF_maintains_inv π e [] Φ.qprefix rfl (fun _ => false) π.root
      (qefPrunedValid_of_isValid π.valid)
      (by rw [π.concludes_bot]; exact Nat.le_refl 0)
      (by rw [π.concludes_bot]; rfl)
    dsimp only [runTreeQEF] at hmatch hinv
    cases hmat : evalMatrix Φ.matrix (S.playAssign e) with
    | false => rfl
    | true =>
        exfalso
        have hmat_run : evalMatrix Φ.matrix
            (runTreeQEF π.base π.defs Φ.qprefix (fun _ => false) π.root e).1 = true := by
          rw [← hmat]
          apply evalMatrix_congr
          intro c hc l hl
          exact hmatch.1 l.var (Φ.wf_matrix c hc l hl)
        have hsound := qefPrunedValid_end_sound π.base_ge π.extValid hmat_run hinv.1
        rw [hinv.2] at hsound; cases hsound
  have hfal : evalPCNF Φ = false := (evalPCNF_eq_false_iff_exists_strategy Φ).mpr ⟨S, hS_win⟩
  have hcov : ∀ e : QAssign,
      strategyBlockResponse S (univVars Φ.qprefix) e ∈ qefRespCover Φ.qprefix π.root := by
    intro e
    have hmatch := extractTreeQEFStrategy_matches_run π e [] Φ.qprefix rfl
    dsimp only [runTreeQEF] at hmatch
    rw [← hmatch.2]
    exact runTreeQEF_mem_cover π.base π.defs Φ.qprefix (fun _ => false) π.root e
  have hcap := qbfTotalCost_le_of_winning_total_capacity hS_win
    (qefRespCover_length_le Φ.qprefix π.root) hcov
  have hsz := π.root.univRedCount_succ_le_size
  exact ⟨hfal, Nat.le_trans hcap.1 hsz, hcap.2, Nat.le_trans hcap.2 hsz⟩

end PNP.SB22QBFGadgetCostAndTreeQEFStrategyCore
