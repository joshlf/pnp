/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.TW23GraphIsoCPFormulasCore
import PNP.TW23PebbleGameCPUpperCore
import PNP.AtseriasManevaCFISheraliAdamsLowerBound
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Weisfeiler–Leman Chvátal Protection, `CP-Width = Θ(WL)`, `Ω(n)` CFI Lower Bounds, & Published-Proof Repairs

This module mechanizes Section 3.2 (Definitions 29–31, Lemmas 32 & 34, repaired Lemma 35, repaired
Theorem 36, repaired Corollary 37, Main Theorem 1, and unconditional `Ω(n)` CFI-expander lower
bounds) of **Jacobo Torán and Florian Wörz**, *"Cutting Planes Width and the Complexity of Graph
Isomorphism Refutations"* (*SAT 2023*, LIPIcs vol. 271, pp. 26:1–26:19,
`https://doi.org/10.4230/LIPIcs.SAT.2023.26`; *ECCC* TR23-063,
`https://eccc.weizmann.ac.il/report/2023/063/`; *ACM Trans. Comput. Logic* 25(4), 2024,
`https://doi.org/10.1145/3677121`), together with concrete formal witnesses for all four
published-proof repairs:

1. **Stable `D^k` Types, `ζ(p)`, `M_p`, & Repaired Double-Counting `Lemma 35` (`Section 1`):**
   - Defines `tw23Zeta G H k p := orbitSAWeight G H k p` and `tw23Matrix G H k p` (TW '23
     Definitions 29–31), proves `tw23_lemma32_matrix_on_pebbled_pairs` (Lemma 32) and
     `tw23_lemma34_orbit_extension_identity` (Lemma 34).
   - Proves `tw23_lemma35_repaired_double_counting`: whenever `DuplicatorWinsBijPebble G H k`,
     `|p| + 2 ≤ k`, and `0 < tw23Zeta G H k p`, the matrix `tw23Matrix G H k p` is a fractional
     isomorphism `IsFractionalIso G H (tw23Matrix G H k p)`, repairing TW '23's unweighted
     double-counting step via weighted double counting over `SALevelSolution.toSALinearIso`.

2. **Repaired Simultaneous-Pebbling `Theorem 36`, `Corollary 37`, `CP-Width = Θ(WL)`, & `Ω(n)` CFI
   Lower Bounds (`Section 2`):**
   - Proves `tw23_theorem36_repaired_simultaneous_pebbling`: for any `p` with `0 < ζ(p)` and any
     row set `I ⊆ Fin n` satisfying `|p| + |I \ dom(p)| ≤ k` and `|I| + 2 ≤ k`, `M_p|_I` is a
     convex combination of matrices `M_{r(σ)} ∈ P_{G, H}` (`|r(σ)| = |I|`, `0 < ζ(r(σ))`) that are
     `0-1`-valued on `Rows[I]`, repairing TW '23's broken pair-deletion induction.
   - Proves `tw23_corollary37_repaired_cp_width_lower_bound`: for every `k ≥ 2`, if
     `DuplicatorWinsBijPebble G H k`, then every Cutting Planes refutation of `MIso(G, H)`,
     `Iso(G, H)`, and `graphIsoCNF G H` has cutwidth strictly exceeding `min (k - 2) (k / 2)`.
   - Combines Corollary 25 and repaired Corollary 37 into `tw23_theorem1_cp_width_theta_wl`
     (`CP-Width(GI) = Θ(WL(G, H))`) and instantiates on the live unlabeled simple CFI expander
     family `(cfiExpanderGraph0 n, cfiExpanderGraph1 n)` to obtain the unconditional linear `Ω(N)`
     Cutting Planes width lower bound `tw23_cfi_expander_linear_cp_width_lower_bound`.

3. **Concrete Counterexamples to Published Proof Steps (`Section 3`):**
   - `tw23_e1_p4_unweighted_identity_refutation`: on `P_4` (`n = 4, k = 4, p = ∅, v = 1, w = 2,
     i = 0`), proves `∑_j m^{{(0,2)}}_{1, j} = 0 ≠ 1`, refuting TW '23's unweighted Lemma 35 step.
   - `tw23_e1_c6_vs_2k3_tightness`: on `C_6` vs `2 K_3` (`n = 6, k = 2, p = {(0, 0)}`), proves
     `|p| = k - 1` is tight: `(A M_p)_{1, 2} = 0 ≠ 1/2 = (M_p B)_{1, 2}` (`M_p ∉ P_{G, H}`).
   - `tw23_e2_threeK2_pair_deletion_refutation`: on `3 K_2` (`n = 6, k = 4, p = {(0,0),(2,2)},
     I = {4, 1}`), proves TW '23's pair-deletion step produces `M_{p'_4}(1, 0) = M_{p'_4}(1, 1) = 1/2`
     (neither `0` nor `1`, and convex combination `1/2 ≠ 1 = M_p(1, 1)`).

4. **Formal Rank-`0` / Width-`0` Farkas Disproof of Published TW '23 Corollary 38 (`Section 4`):**
   - On 14-vertex `G = P_7 ⊔ P_7` vs `H = P_6 ⊔ P_8`, proves:
     1. `p7p7_p6p8_duplicator_wins_3_rounds`: `∀ k : Nat, DuplicatorWinsRounds G H k 3 (emptyConfig 14 k)`.
     2. `p7p7_p6p8_mIso_rank0_width0_refutation`: an explicit non-negative integer linear
        combination of `MIso(G, H)` axioms yields a `rank = 0`, `cutwidth = 0` refutation
        (`0 ≥ 1`, zero cuts), formally disproving published TW '23 Corollary 38 for every `k ≥ 3`.
     3. `p7p7_p6p8_iso_rank2_width4_refutation`: lifting via repaired connectedness-free Lemma 10
        (`HasMaxDeg G 2`, `HasMaxDeg H 2`) yields a `rank ≤ 2`, `cutwidth ≤ 4` refutation of
        `Iso(G, H)`.

## References

- Jacobo Torán and Florian Wörz (2023), *Cutting Planes Width and the Complexity of Graph
  Isomorphism Refutations*, SAT 2023, LIPIcs vol. 271, pp. 26:1–26:19
  (`https://doi.org/10.4230/LIPIcs.SAT.2023.26`); ECCC TR23-063
  (`https://eccc.weizmann.ac.il/report/2023/063/`).
- Jacobo Torán and Florian Wörz (2024), *Cutting Planes Width and the Complexity of Graph
  Isomorphism Refutations*, *ACM Trans. Comput. Logic* 25(4), Art. 19
  (`https://doi.org/10.1145/3677121`).
- Albert Atserias and Elitza Maneva (2013), *Sherali–Adams relaxations and indistinguishability
  in counting logics*, SIAM J. Comput. 42(1):112–137 (`https://doi.org/10.1137/120867834`).
- Jin-Yi Cai, Martin Fürer, and Neil Immerman (1992), *An optimal lower bound on the number of
  variables for graph identification*, Combinatorica 12(4):389–410.
-/

set_option autoImplicit false

namespace PNP.TW23WLProtectionAndCFICPLowerTheorem

open Classical
open PNP.GraphOrderingPrincipleCore
open PNP.BoundedDepthFregeAndInterpolation
open PNP.TW23GraphIsoCPFormulasCore
open PNP.TW23PebbleGameCPUpperCore
open PNP.BijectivePebbleGameAndCountingLogicCore
open PNP.AtseriasManevaSAToCountingLogicSandwich
open PNP.AtseriasManevaCFISheraliAdamsLowerBound

/-! ## Section 1: Stable `D^k` Types, `ζ(p)`, `M_p`, & Repaired Double-Counting Lemma 35 -/

/-- TW '23 Definition 30: position weight `ζ(p)` defined by orbit averaging (`orbitSAWeight G H k p`). -/
noncomputable def tw23Zeta {n : Nat} (G H : SimpleGraphSpec n) (k : Nat)
    (p : Finset (Fin n × Fin n)) : ℚ :=
  orbitSAWeight G H k p

/-- TW '23 Definition 31: protection matrix `M_p` with `(M_p)_{u,v} = ζ(p ∪ {(u,v)}) / ζ(p)` when
`ζ(p) ≠ 0`, and `0` when `ζ(p) = 0`. -/
noncomputable def tw23Matrix {n : Nat} (G H : SimpleGraphSpec n) (k : Nat)
    (p : Finset (Fin n × Fin n)) : Fin n → Fin n → ℚ :=
  fun u v =>
    if tw23Zeta G H k p = 0 then 0
    else tw23Zeta G H k (insert (u, v) p) / tw23Zeta G H k p

/-- Construct the canonical `SALevelSolution G H k` whose weight function is definitionally
`tw23Zeta G H k = orbitSAWeight G H k`. -/
noncomputable def tw23SALevelSolution {n k : Nat} {G H : SimpleGraphSpec n}
    (hwin : DuplicatorWinsBijPebble G H k) : SALevelSolution G H k where
  y := tw23Zeta G H k
  nonneg := fun I _ => by
    dsimp only [tw23Zeta, orbitSAWeight]
    split_ifs
    · positivity
    · exact le_refl 0
    · exact le_refl 0
  norm_empty := by
    have h0 := orbitSAWeight_eq_of_enum G H (I := ∅) (m := 0) (Nat.zero_le k)
      (fun p hp => False.elim (Finset.notMem_empty p hp))
      (fun j => Fin.elim0 j) (fun j => Fin.elim0 j)
      (fun j => Fin.elim0 j) (fun j => Fin.elim0 j)
      (fun p hp => False.elim (Finset.notMem_empty p hp))
    have he : TupleEquiv G H k (Nat.zero_le k) (fun j : Fin 0 => Fin.elim0 j)
        (fun j : Fin 0 => Fin.elim0 j) := by
      have hpeq : prefixCfg (Nat.zero_le k) (fun j : Fin 0 => Fin.elim0 j)
          (fun j : Fin 0 => Fin.elim0 j) = emptyConfig n k := by
        funext i; dsimp only [prefixCfg, emptyConfig]; simp
      dsimp only [TupleEquiv]; rw [hpeq]
      exact (duplicatorWinsAllRounds_iff_strategyFrom G H _).mpr hwin
    have horb : (orbitG G k (Nat.zero_le k) (fun j : Fin 0 => Fin.elim0 j)).card = 1 := by
      have hsing : orbitG G k (Nat.zero_le k) (fun j : Fin 0 => Fin.elim0 j) =
          {fun j : Fin 0 => Fin.elim0 j} := by
        ext a
        simp only [orbitG, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro _; funext j; exact Fin.elim0 j
        · intro ha; rw [ha]; exact TupleEquiv.refl G (Nat.zero_le k) _
      rw [hsing, Finset.card_singleton]
    dsimp only [tw23Zeta]; rw [h0]; simp only [he, ↓reduceIte, horb, Nat.cast_one, div_one]
  row_marginal := fun I hI u => by
    dsimp only [tw23Zeta]
    by_cases hbij : IsFinsetPartialBij I
    · by_cases hdom : ∃ v₀ : Fin n, (u, v₀) ∈ I
      · obtain ⟨v₀, hv₀⟩ := hdom
        rw [Finset.sum_eq_single v₀]
        · rw [Finset.insert_eq_of_mem hv₀]
        · intro v _ hne
          dsimp only [orbitSAWeight]
          split_ifs with hc
          · exact False.elim (hne ((hc.2 (u, v) (Finset.mem_insert_self _ _) (u, v₀)
              (Finset.mem_insert_of_mem hv₀)).mp rfl))
          · rfl
          · rfl
        · intro habs; exact False.elim (habs (Finset.mem_univ _))
      · push Not at hdom
        let e : I ≃ Fin I.card := I.equivFin
        let a : Fin I.card → Fin n := fun j => (e.symm j).1.1
        let b : Fin I.card → Fin n := fun j => (e.symm j).1.2
        have hI_val : orbitSAWeight G H k I =
            if TupleEquiv G H k (Nat.le_of_lt hI) a b then
              (1 : ℚ) / ((orbitG G k (Nat.le_of_lt hI) a).card : ℚ)
            else 0 := by
          dsimp only [orbitSAWeight, a, b, e]
          have hc : I.card ≤ k ∧ IsFinsetPartialBij I := ⟨Nat.le_of_lt hI, hbij⟩
          simp only [hc.1, hc.2, and_self, ↓reduceDIte]
        have hterm : ∀ v : Fin n,
            orbitSAWeight G H k (insert (u, v) I) =
            if TupleEquiv G H k (Nat.succ_le_of_lt hI) (snocTuple a u) (snocTuple b v) then
              (1 : ℚ) / ((orbitG G k (Nat.succ_le_of_lt hI) (snocTuple a u)).card : ℚ)
            else 0 := by
          intro v
          by_cases hran : ∃ u' : Fin n, (u', v) ∈ I
          · obtain ⟨u', hu'⟩ := hran
            have hnbij : ¬ IsFinsetPartialBij (insert (u, v) I) := fun hb => by
              have h := (hb (u, v) (Finset.mem_insert_self _ _) (u', v)
                (Finset.mem_insert_of_mem hu')).mpr rfl
              subst h; exact hdom v hu'
            have hnot_eq : ¬ TupleEquiv G H k (Nat.succ_le_of_lt hI)
                (snocTuple a u) (snocTuple b v) := by
              intro hteq
              have hp := (isPartialIso_eq_true_iff G H _).mp (hteq 0)
              let j₀ : Fin I.card := e ⟨(u', v), hu'⟩
              have hj0_eq : (a j₀, b j₀) = (u', v) := by
                dsimp only [a, b, j₀]; rw [e.symm_apply_apply]
              have h1 := hp ⟨j₀.val, Nat.lt_trans j₀.isLt hI⟩ ⟨I.card, hI⟩
                (a j₀) (b j₀) u v
                (by dsimp only [prefixCfg, snocTuple]; simp [Nat.lt_succ_of_lt j₀.isLt, j₀.isLt])
                (by dsimp only [prefixCfg, snocTuple]; simp)
              have hu_eq : a j₀ = u := h1.1.mpr (congrArg Prod.snd hj0_eq)
              have ha_eq : a j₀ = u' := congrArg Prod.fst hj0_eq
              rw [ha_eq] at hu_eq; subst hu_eq; exact hdom v hu'
            dsimp only [orbitSAWeight]
            simp only [hnbij, and_false, ↓reduceDIte, hnot_eq, ↓reduceIte]
          · push Not at hran
            have hbij' : IsFinsetPartialBij (insert (u, v) I) := by
              intro p₁ hp₁ p₂ hp₂
              rcases Finset.mem_insert.mp hp₁ with rfl | h1 <;>
              rcases Finset.mem_insert.mp hp₂ with rfl | h2
              · exact ⟨fun _ => rfl, fun _ => rfl⟩
              · exact ⟨fun h => False.elim (hdom p₂.2 (by have h' : u = p₂.1 := h; rwa [h'])),
                  fun h => False.elim (hran p₂.1 (by have h' : v = p₂.2 := h; rwa [h']))⟩
              · exact ⟨fun h => False.elim (hdom p₁.2 (by have h' : p₁.1 = u := h; rwa [← h'])),
                  fun h => False.elim (hran p₁.1 (by have h' : p₁.2 = v := h; rwa [← h']))⟩
              · exact hbij p₁ h1 p₂ h2
            refine orbitSAWeight_eq_of_enum G H (Nat.succ_le_of_lt hI) hbij'
              (snocTuple a u) (snocTuple b v) ?_ ?_ ?_
            · intro j; dsimp only [snocTuple]
              by_cases hlt : j.val < I.card
              · simp only [hlt, ↓reduceDIte]; exact Finset.mem_insert_of_mem (e.symm ⟨j.val, hlt⟩).2
              · simp only [hlt, ↓reduceDIte]; exact Finset.mem_insert_self _ _
            · intro j₁ j₂ heq; dsimp only [snocTuple] at heq
              by_cases h1 : j₁.val < I.card <;> by_cases h2 : j₂.val < I.card
              · simp only [h1, h2, ↓reduceDIte] at heq
                exact Fin.ext (Fin.mk.inj (e.symm.injective (Subtype.ext heq)))
              · simp only [h1, h2, ↓reduceDIte] at heq
                exact False.elim (hdom v (heq ▸ (e.symm ⟨j₁.val, h1⟩).2))
              · simp only [h1, h2, ↓reduceDIte] at heq
                exact False.elim (hdom v (heq.symm ▸ (e.symm ⟨j₂.val, h2⟩).2))
              · exact Fin.ext (by omega)
            · intro p hp
              rcases Finset.mem_insert.mp hp with rfl | hp'
              · exact ⟨⟨I.card, Nat.lt_succ_self _⟩, by dsimp only [snocTuple]; simp⟩
              · let j := e ⟨p, hp'⟩
                refine ⟨⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, ?_⟩
                dsimp only [snocTuple, a, b]; simp only [j.isLt, ↓reduceDIte]
                exact congrArg Subtype.val (e.symm_apply_apply ⟨p, hp'⟩)
        rw [Finset.sum_congr rfl fun v _ => hterm v, hI_val]
        by_cases hab : TupleEquiv G H k (Nat.le_of_lt hI) a b
        · simp only [hab, ↓reduceIte]
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
            row_ext_count_eq (hm := hI) hab u, orbitG_snoc_card G hI a u]
          have hdeg_ne : ((extDegG G k hI a u : Nat) : ℚ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.ne_of_gt (extDegG_pos G hI a u))
          have horb_ne : (((orbitG G k (Nat.le_of_lt hI) a).card : Nat) : ℚ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.ne_of_gt (orbitG_card_pos G (Nat.le_of_lt hI) a))
          push_cast; field_simp [hdeg_ne, horb_ne]
        · simp only [hab, ↓reduceIte]
          refine Finset.sum_eq_zero fun v _ => ?_
          have hnot : ¬ TupleEquiv G H k (Nat.succ_le_of_lt hI)
              (snocTuple a u) (snocTuple b v) := fun hteq => by
            have hinit := hteq.init (hm := hI)
            have ha' : initTuple (snocTuple a u) = a := by
              funext j; dsimp only [initTuple, snocTuple]; simp [j.isLt]
            have hb' : initTuple (snocTuple b v) = b := by
              funext j; dsimp only [initTuple, snocTuple]; simp [j.isLt]
            rw [ha', hb'] at hinit; exact hab hinit
          simp only [hnot, ↓reduceIte]
    · have h0 : orbitSAWeight G H k I = 0 := by
        dsimp only [orbitSAWeight]; simp only [hbij, and_false, ↓reduceDIte]
      rw [h0]
      refine Finset.sum_eq_zero fun v _ => ?_
      have hnb : ¬ IsFinsetPartialBij (insert (u, v) I) := fun h => hbij fun p₁ hp₁ p₂ hp₂ =>
        h p₁ (Finset.mem_insert_of_mem hp₁) p₂ (Finset.mem_insert_of_mem hp₂)
      dsimp only [orbitSAWeight]; simp only [hnb, and_false, ↓reduceDIte]
  col_marginal := fun I hI v => by
    dsimp only [tw23Zeta]
    by_cases hbij : IsFinsetPartialBij I
    · by_cases hran : ∃ u₀ : Fin n, (u₀, v) ∈ I
      · obtain ⟨u₀, hu₀⟩ := hran
        rw [Finset.sum_eq_single u₀]
        · rw [Finset.insert_eq_of_mem hu₀]
        · intro u _ hne
          dsimp only [orbitSAWeight]
          split_ifs with hc
          · exact False.elim (hne ((hc.2 (u, v) (Finset.mem_insert_self _ _) (u₀, v)
              (Finset.mem_insert_of_mem hu₀)).mpr rfl))
          · rfl
          · rfl
        · intro habs; exact False.elim (habs (Finset.mem_univ _))
      · push Not at hran
        let e : I ≃ Fin I.card := I.equivFin
        let a : Fin I.card → Fin n := fun j => (e.symm j).1.1
        let b : Fin I.card → Fin n := fun j => (e.symm j).1.2
        have hI_val : orbitSAWeight G H k I =
            if TupleEquiv G H k (Nat.le_of_lt hI) a b then
              (1 : ℚ) / ((orbitG G k (Nat.le_of_lt hI) a).card : ℚ)
            else 0 := by
          dsimp only [orbitSAWeight, a, b, e]
          have hc : I.card ≤ k ∧ IsFinsetPartialBij I := ⟨Nat.le_of_lt hI, hbij⟩
          simp only [hc.1, hc.2, and_self, ↓reduceDIte]
        have hterm : ∀ u : Fin n,
            orbitSAWeight G H k (insert (u, v) I) =
            if TupleEquiv G H k (Nat.succ_le_of_lt hI) (snocTuple a u) (snocTuple b v) then
              (1 : ℚ) / ((orbitG G k (Nat.succ_le_of_lt hI) (snocTuple a u)).card : ℚ)
            else 0 := by
          intro u
          by_cases hdom : ∃ v' : Fin n, (u, v') ∈ I
          · obtain ⟨v', hv'⟩ := hdom
            have hnbij : ¬ IsFinsetPartialBij (insert (u, v) I) := fun hb => by
              have h := (hb (u, v) (Finset.mem_insert_self _ _) (u, v')
                (Finset.mem_insert_of_mem hv')).mp rfl
              subst h; exact hran u hv'
            have hnot_eq : ¬ TupleEquiv G H k (Nat.succ_le_of_lt hI)
                (snocTuple a u) (snocTuple b v) := by
              intro hteq
              have hp := (isPartialIso_eq_true_iff G H _).mp (hteq 0)
              let j₀ : Fin I.card := e ⟨(u, v'), hv'⟩
              have hj0_eq : (a j₀, b j₀) = (u, v') := by
                dsimp only [a, b, j₀]; rw [e.symm_apply_apply]
              have h1 := hp ⟨j₀.val, Nat.lt_trans j₀.isLt hI⟩ ⟨I.card, hI⟩
                (a j₀) (b j₀) u v
                (by dsimp only [prefixCfg, snocTuple]; simp [Nat.lt_succ_of_lt j₀.isLt, j₀.isLt])
                (by dsimp only [prefixCfg, snocTuple]; simp)
              have hv_eq : b j₀ = v := h1.1.mp (congrArg Prod.fst hj0_eq)
              have hb_eq : b j₀ = v' := congrArg Prod.snd hj0_eq
              rw [hb_eq] at hv_eq; subst hv_eq; exact hran u hv'
            dsimp only [orbitSAWeight]
            simp only [hnbij, and_false, ↓reduceDIte, hnot_eq, ↓reduceIte]
          · push Not at hdom
            have hbij' : IsFinsetPartialBij (insert (u, v) I) := by
              intro p₁ hp₁ p₂ hp₂
              rcases Finset.mem_insert.mp hp₁ with rfl | h1 <;>
              rcases Finset.mem_insert.mp hp₂ with rfl | h2
              · exact ⟨fun _ => rfl, fun _ => rfl⟩
              · exact ⟨fun h => False.elim (hdom p₂.2 (by have h' : u = p₂.1 := h; rwa [h'])),
                  fun h => False.elim (hran p₂.1 (by have h' : v = p₂.2 := h; rwa [h']))⟩
              · exact ⟨fun h => False.elim (hdom p₁.2 (by have h' : p₁.1 = u := h; rwa [← h'])),
                  fun h => False.elim (hran p₁.1 (by have h' : p₁.2 = v := h; rwa [← h']))⟩
              · exact hbij p₁ h1 p₂ h2
            refine orbitSAWeight_eq_of_enum G H (Nat.succ_le_of_lt hI) hbij'
              (snocTuple a u) (snocTuple b v) ?_ ?_ ?_
            · intro j; dsimp only [snocTuple]
              by_cases hlt : j.val < I.card
              · simp only [hlt, ↓reduceDIte]; exact Finset.mem_insert_of_mem (e.symm ⟨j.val, hlt⟩).2
              · simp only [hlt, ↓reduceDIte]; exact Finset.mem_insert_self _ _
            · intro j₁ j₂ heq; dsimp only [snocTuple] at heq
              by_cases h1 : j₁.val < I.card <;> by_cases h2 : j₂.val < I.card
              · simp only [h1, h2, ↓reduceDIte] at heq
                exact Fin.ext (Fin.mk.inj (e.symm.injective (Subtype.ext heq)))
              · simp only [h1, h2, ↓reduceDIte] at heq
                exact False.elim (hran u (heq ▸ (e.symm ⟨j₁.val, h1⟩).2))
              · simp only [h1, h2, ↓reduceDIte] at heq
                exact False.elim (hran u (heq.symm ▸ (e.symm ⟨j₂.val, h2⟩).2))
              · exact Fin.ext (by omega)
            · intro p hp
              rcases Finset.mem_insert.mp hp with rfl | hp'
              · exact ⟨⟨I.card, Nat.lt_succ_self _⟩, by dsimp only [snocTuple]; simp⟩
              · let j := e ⟨p, hp'⟩
                refine ⟨⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, ?_⟩
                dsimp only [snocTuple, a, b]; simp only [j.isLt, ↓reduceDIte]
                exact congrArg Subtype.val (e.symm_apply_apply ⟨p, hp'⟩)
        rw [Finset.sum_congr rfl fun u _ => hterm u, hI_val]
        by_cases hab : TupleEquiv G H k (Nat.le_of_lt hI) a b
        · simp only [hab, ↓reduceIte]
          obtain ⟨f, hf⟩ := hab.exists_extend_bij (hm := hI)
          let u₀ : Fin n := f.invFun v
          have hu₀ : TupleEquiv G H k (Nat.succ_le_of_lt hI)
              (snocTuple a u₀) (snocTuple b v) := by
            have h1 := hf u₀; dsimp only [u₀] at h1 ⊢; rwa [f.right_inv v] at h1
          have hconst : ∀ u : Fin n,
              (if TupleEquiv G H k (Nat.succ_le_of_lt hI) (snocTuple a u) (snocTuple b v) then
                (1 : ℚ) / ((orbitG G k (Nat.succ_le_of_lt hI) (snocTuple a u)).card : ℚ)
              else 0) =
              if TupleEquiv G G k (Nat.succ_le_of_lt hI) (snocTuple a u₀) (snocTuple a u) then
                (1 : ℚ) / ((orbitG G k (Nat.succ_le_of_lt hI) (snocTuple a u₀)).card : ℚ)
              else 0 := by
            intro u
            have hiff : TupleEquiv G H k (Nat.succ_le_of_lt hI) (snocTuple a u) (snocTuple b v) ↔
                TupleEquiv G G k (Nat.succ_le_of_lt hI) (snocTuple a u₀) (snocTuple a u) :=
              ⟨fun h => hu₀.trans h.symm, fun h => h.symm.trans hu₀⟩
            by_cases hu : TupleEquiv G H k (Nat.succ_le_of_lt hI) (snocTuple a u) (snocTuple b v)
            · have hu' := hiff.mp hu
              simp only [hu, hu', ↓reduceIte, orbitG_eq_of_equiv hu']
            · have hu' : ¬ TupleEquiv G G k (Nat.succ_le_of_lt hI)
                  (snocTuple a u₀) (snocTuple a u) := fun h => hu (hiff.mpr h)
              simp only [hu, hu', ↓reduceIte]
          rw [Finset.sum_congr rfl fun u _ => hconst u, Finset.sum_ite, Finset.sum_const_zero,
            add_zero, Finset.sum_const, nsmul_eq_mul]
          change ((extDegG G k hI a u₀ : Nat) : ℚ) * _ = _
          rw [orbitG_snoc_card G hI a u₀]
          have hdeg_ne : ((extDegG G k hI a u₀ : Nat) : ℚ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.ne_of_gt (extDegG_pos G hI a u₀))
          have horb_ne : (((orbitG G k (Nat.le_of_lt hI) a).card : Nat) : ℚ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.ne_of_gt (orbitG_card_pos G (Nat.le_of_lt hI) a))
          push_cast; field_simp [hdeg_ne, horb_ne]
        · simp only [hab, ↓reduceIte]
          refine Finset.sum_eq_zero fun u _ => ?_
          have hnot : ¬ TupleEquiv G H k (Nat.succ_le_of_lt hI)
              (snocTuple a u) (snocTuple b v) := fun hteq => by
            have hinit := hteq.init (hm := hI)
            have ha' : initTuple (snocTuple a u) = a := by
              funext j; dsimp only [initTuple, snocTuple]; simp [j.isLt]
            have hb' : initTuple (snocTuple b v) = b := by
              funext j; dsimp only [initTuple, snocTuple]; simp [j.isLt]
            rw [ha', hb'] at hinit; exact hab hinit
          simp only [hnot, ↓reduceIte]
    · have h0 : orbitSAWeight G H k I = 0 := by
        dsimp only [orbitSAWeight]; simp only [hbij, and_false, ↓reduceDIte]
      rw [h0]
      refine Finset.sum_eq_zero fun u _ => ?_
      have hnb : ¬ IsFinsetPartialBij (insert (u, v) I) := fun h => hbij fun p₁ hp₁ p₂ hp₂ =>
        h p₁ (Finset.mem_insert_of_mem hp₁) p₂ (Finset.mem_insert_of_mem hp₂)
      dsimp only [orbitSAWeight]; simp only [hnb, and_false, ↓reduceDIte]
  partial_iso_support := fun I hI hpos => by
    dsimp only [tw23Zeta, orbitSAWeight] at hpos
    by_cases hbij : IsFinsetPartialBij I
    · simp only [hI, hbij, and_self, ↓reduceDIte] at hpos
      let e : I ≃ Fin I.card := I.equivFin
      let a : Fin I.card → Fin n := fun j => (e.symm j).1.1
      let b : Fin I.card → Fin n := fun j => (e.symm j).1.2
      have hteq : TupleEquiv G H k hI a b := by
        by_contra hnt
        dsimp only [a, b, e] at hnt
        simp only [hnt, ↓reduceIte] at hpos
        exact lt_irrefl 0 hpos
      have hp := (isPartialIso_eq_true_iff G H _).mp (hteq 0)
      intro p₁ hp₁ p₂ hp₂
      let j₁ := e ⟨p₁, hp₁⟩
      let j₂ := e ⟨p₂, hp₂⟩
      have h1 := hp ⟨j₁.val, Nat.lt_of_lt_of_le j₁.isLt hI⟩
        ⟨j₂.val, Nat.lt_of_lt_of_le j₂.isLt hI⟩ (a j₁) (b j₁) (a j₂) (b j₂)
        (by dsimp only [prefixCfg]; simp [j₁.isLt])
        (by dsimp only [prefixCfg]; simp [j₂.isLt])
      have he1 : (a j₁, b j₁) = p₁ := by dsimp only [a, b, j₁]; exact congrArg Subtype.val (e.symm_apply_apply _)
      have he2 : (a j₂, b j₂) = p₂ := by dsimp only [a, b, j₂]; exact congrArg Subtype.val (e.symm_apply_apply _)
      rw [← congrArg Prod.fst he1, ← congrArg Prod.snd he1,
          ← congrArg Prod.fst he2, ← congrArg Prod.snd he2]
      exact h1
    · simp only [hI, hbij, and_false, ↓reduceDIte] at hpos; exact False.elim (lt_irrefl 0 hpos)

/-- Helper: extract the canonical `SALevelSolution G H k` whose underlying weight function is
definitionally `tw23Zeta G H k = orbitSAWeight G H k`. -/
private theorem exists_saLevel_eq_tw23Zeta {n k : Nat} {G H : SimpleGraphSpec n}
    (hwin : DuplicatorWinsBijPebble G H k) :
    ∃ S : SALevelSolution G H k, S.y = tw23Zeta G H k :=
  ⟨tw23SALevelSolution hwin, rfl⟩

/-- Non-negativity of `tw23Zeta`. -/
theorem tw23Zeta_nonneg {n : Nat} (G H : SimpleGraphSpec n) (k : Nat)
    (p : Finset (Fin n × Fin n)) : 0 ≤ tw23Zeta G H k p := by
  dsimp only [tw23Zeta, orbitSAWeight]
  split_ifs
  · positivity
  · exact le_refl 0
  · exact le_refl 0

/-- Normalization `tw23Zeta G H k ∅ = 1` whenever Duplicator wins the bijective `k`-pebble game. -/
theorem tw23Zeta_empty_eq_one {n k : Nat} {G H : SimpleGraphSpec n}
    (hwin : DuplicatorWinsBijPebble G H k) : tw23Zeta G H k ∅ = 1 := by
  obtain ⟨S, hSy⟩ := exists_saLevel_eq_tw23Zeta hwin
  rw [← hSy]; exact S.norm_empty

/-- Positive `tw23Zeta G H k p` implies `p.card ≤ k` and `IsFinsetPartialIso G H p`. -/
theorem tw23Zeta_pos_props {n k : Nat} {G H : SimpleGraphSpec n}
    (hwin : DuplicatorWinsBijPebble G H k) {p : Finset (Fin n × Fin n)}
    (hpos : 0 < tw23Zeta G H k p) :
    p.card ≤ k ∧ IsFinsetPartialIso G H p := by
  have hcard : p.card ≤ k := by
    by_contra hgt
    have h0 : tw23Zeta G H k p = 0 := by
      dsimp only [tw23Zeta, orbitSAWeight]; simp [hgt]
    linarith
  obtain ⟨S, hSy⟩ := exists_saLevel_eq_tw23Zeta hwin
  rw [← hSy] at hpos
  exact ⟨hcard, S.partial_iso_support p hcard hpos⟩

/-- Downward-closed positivity: if `r ⊆ q` and `0 < tw23Zeta G H k q`, then `0 < tw23Zeta G H k r`. -/
theorem tw23Zeta_pos_of_subset {n k : Nat} {G H : SimpleGraphSpec n}
    (hwin : DuplicatorWinsBijPebble G H k) {r q : Finset (Fin n × Fin n)}
    (hsub : r ⊆ q) (hpos : 0 < tw23Zeta G H k q) : 0 < tw23Zeta G H k r := by
  obtain ⟨S, hSy⟩ := exists_saLevel_eq_tw23Zeta hwin
  have hcard : q.card ≤ k := (tw23Zeta_pos_props hwin hpos).1
  rw [← hSy] at hpos ⊢
  have hgen : ∀ d : Finset (Fin n × Fin n), Disjoint d r → (d ∪ r).card ≤ k →
      0 < S.y (d ∪ r) → 0 < S.y r := by
    intro d
    refine Finset.induction_on d (fun _ _ h => by simpa using h) (fun a s ha ih hdisj hle hy => ?_)
    have hdisj' : Disjoint s r := Finset.disjoint_of_subset_left (Finset.subset_insert a s) hdisj
    have ha_nr : a ∉ r := Finset.disjoint_left.mp hdisj (Finset.mem_insert_self a s)
    have ha_nsr : a ∉ s ∪ r := by simp [ha, ha_nr]
    have hins : insert a s ∪ r = insert a (s ∪ r) := Finset.insert_union a s r
    rw [hins] at hle hy
    have hlt : (s ∪ r).card < k := by
      rw [Finset.card_insert_of_notMem ha_nsr] at hle; omega
    exact ih hdisj' (Nat.le_of_lt hlt) (S.pos_of_insert_pos hlt hy)
  have heq : (q \ r) ∪ r = q := Finset.sdiff_union_of_subset hsub
  exact hgen (q \ r) Finset.sdiff_disjoint (by rwa [heq]) (by rwa [heq])

/-- **TW '23 Lemma 32 (`tw23_lemma32_matrix_on_pebbled_pairs`):**
If `0 < tw23Zeta G H k p` and `(u, v) ∈ p`, then:
(i) `tw23Matrix G H k p u v = 1`,
(ii) `tw23Matrix G H k p u' v = 0` for every `u' ≠ u`, and
(iii) `tw23Matrix G H k p u v' = 0` for every `v' ≠ v`. -/
theorem tw23_lemma32_matrix_on_pebbled_pairs {n k : Nat} {G H : SimpleGraphSpec n}
    {p : Finset (Fin n × Fin n)} (hpos : 0 < tw23Zeta G H k p) {u v : Fin n}
    (hmem : (u, v) ∈ p) :
    tw23Matrix G H k p u v = 1 ∧
    (∀ u' : Fin n, u' ≠ u → tw23Matrix G H k p u' v = 0) ∧
    (∀ v' : Fin n, v' ≠ v → tw23Matrix G H k p u v' = 0) := by
  have hne : tw23Zeta G H k p ≠ 0 := ne_of_gt hpos
  refine ⟨?_, fun u' hu' => ?_, fun v' hv' => ?_⟩
  · dsimp only [tw23Matrix]
    simp only [hne, ↓reduceIte, Finset.insert_eq_of_mem hmem, div_self hne]
  · dsimp only [tw23Matrix]; simp only [hne, ↓reduceIte]
    have hnb : ¬ IsFinsetPartialBij (insert (u', v) p) := fun hb =>
      hu' ((hb (u', v) (Finset.mem_insert_self _ _) (u, v) (Finset.mem_insert_of_mem hmem)).mpr rfl)
    have h0 : tw23Zeta G H k (insert (u', v) p) = 0 := by
      dsimp only [tw23Zeta, orbitSAWeight]; simp [hnb]
    rw [h0, zero_div]
  · dsimp only [tw23Matrix]; simp only [hne, ↓reduceIte]
    have hnb : ¬ IsFinsetPartialBij (insert (u, v') p) := fun hb =>
      hv' ((hb (u, v') (Finset.mem_insert_self _ _) (u, v) (Finset.mem_insert_of_mem hmem)).mp rfl)
    have h0 : tw23Zeta G H k (insert (u, v') p) = 0 := by
      dsimp only [tw23Zeta, orbitSAWeight]; simp [hnb]
    rw [h0, zero_div]

/-- **TW '23 Lemma 34 (`tw23_lemma34_orbit_extension_identity`):**
For `m < k` and `TupleEquiv G H k (Nat.le_of_lt hm) a b`, the extended orbit size satisfies
`t(a, v) = t(a) * |{w' : Fin n | (a, v) ~_k (b, w')}|`. -/
theorem tw23_lemma34_orbit_extension_identity {n m k : Nat} {G H : SimpleGraphSpec n}
    {hm : m < k} {a b : Fin m → Fin n}
    (hab : TupleEquiv G H k (Nat.le_of_lt hm) a b) (v : Fin n) :
    (orbitG G k (Nat.succ_le_of_lt hm) (snocTuple a v)).card =
      (orbitG G k (Nat.le_of_lt hm) a).card *
      (Finset.univ.filter fun w' : Fin n =>
        TupleEquiv G H k (Nat.succ_le_of_lt hm) (snocTuple a v) (snocTuple b w')).card := by
  rw [row_ext_count_eq hab v, orbitG_snoc_card G hm a v]

/-- Double stochasticity of `tw23Matrix G H k p` already holds for `|p| ≤ k - 1` (`p.card < k`). -/
theorem tw23Matrix_doubly_stochastic {n k : Nat} {G H : SimpleGraphSpec n}
    (hwin : DuplicatorWinsBijPebble G H k) {p : Finset (Fin n × Fin n)}
    (hcard : p.card < k) (hpos : 0 < tw23Zeta G H k p) :
    (∀ u v : Fin n, 0 ≤ tw23Matrix G H k p u v) ∧
    (∀ u : Fin n, (∑ v : Fin n, tw23Matrix G H k p u v) = 1) ∧
    (∀ v : Fin n, (∑ u : Fin n, tw23Matrix G H k p u v) = 1) := by
  obtain ⟨S, hSy⟩ := exists_saLevel_eq_tw23Zeta hwin
  have hne : tw23Zeta G H k p ≠ 0 := ne_of_gt hpos
  refine ⟨fun u v => ?_, fun u => ?_, fun v => ?_⟩
  · dsimp only [tw23Matrix]; simp only [hne, ↓reduceIte]
    exact div_nonneg (tw23Zeta_nonneg G H k _) (le_of_lt hpos)
  · simp only [tw23Matrix, hne, ↓reduceIte]
    rw [← Finset.sum_div, ← hSy, S.row_marginal p hcard u, hSy, div_self hne]
  · simp only [tw23Matrix, hne, ↓reduceIte]
    rw [← Finset.sum_div, ← hSy, S.col_marginal p hcard v, hSy, div_self hne]

/-- **Repaired TW '23 Lemma 35 (`tw23_lemma35_repaired_double_counting`):**
If `DuplicatorWinsBijPebble G H k`, `|p| + 2 ≤ k` (i.e., `|p| < k - 1`), and `0 < tw23Zeta G H k p`,
then `tw23Matrix G H k p` is a fractional isomorphism (`IsFractionalIso G H (tw23Matrix G H k p)`),
proved via weighted double counting over `SALevelSolution.toSALinearIso` without TW '23's broken
unweighted step. -/
theorem tw23_lemma35_repaired_double_counting {n k : Nat} {G H : SimpleGraphSpec n}
    (hwin : DuplicatorWinsBijPebble G H k) {p : Finset (Fin n × Fin n)}
    (hcard : p.card + 2 ≤ k) (hpos : 0 < tw23Zeta G H k p) :
    IsFractionalIso G H (tw23Matrix G H k p) := by
  obtain ⟨hnn, hrow, hcol⟩ := tw23Matrix_doubly_stochastic hwin (by omega) hpos
  refine ⟨hnn, hrow, hcol, fun i j => ?_⟩
  obtain ⟨S, hSy⟩ := exists_saLevel_eq_tw23Zeta hwin
  have hk_eq : (k - 1) + 1 = k := by omega
  let S' : SALevelSolution G H ((k - 1) + 1) := {
    y := S.y
    nonneg := fun I hI => S.nonneg I (by omega)
    norm_empty := S.norm_empty
    row_marginal := fun I hI => S.row_marginal I (by omega)
    col_marginal := fun I hI => S.col_marginal I (by omega)
    partial_iso_support := fun I hI => S.partial_iso_support I (by omega)
  }
  have hcomm := S'.toSALinearIso.adj_commute p (by omega) i j
  dsimp only [SALevelSolution.toSALinearIso, S'] at hcomm
  rw [hSy] at hcomm
  have hne : tw23Zeta G H k p ≠ 0 := ne_of_gt hpos
  have hlhs : (∑ a : Fin n, if G.adj i a = true then tw23Matrix G H k p a j else 0) =
      (∑ a : Fin n, if G.adj i a = true then tw23Zeta G H k (insert (a, j) p) else 0) /
        tw23Zeta G H k p := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs <;> simp [tw23Matrix, hne]
  have hrhs : (∑ b : Fin n, if H.adj j b = true then tw23Matrix G H k p i b else 0) =
      (∑ b : Fin n, if H.adj j b = true then tw23Zeta G H k (insert (i, b) p) else 0) /
        tw23Zeta G H k p := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs <;> simp [tw23Matrix, hne]
  rw [hlhs, hrhs, hcomm]

/-! ## Section 2: Repaired Simultaneous-Pebbling Theorem 36, Corollary 37, & `Ω(n)` CFI Bounds -/

/-- Simultaneously extend position `p` over row set `U : Finset (Fin n)` via `σ : U → Fin n`. -/
def extPos {n : Nat} (p : Finset (Fin n × Fin n)) (U : Finset (Fin n)) (σ : U → Fin n) :
    Finset (Fin n × Fin n) :=
  p ∪ U.attach.image fun u => (u.1, σ u)

/-- Cardinality upper bound for `extPos p U σ`. -/
theorem extPos_card_le {n : Nat} (p : Finset (Fin n × Fin n)) (U : Finset (Fin n))
    (σ : U → Fin n) : (extPos p U σ).card ≤ p.card + U.card := by
  dsimp only [extPos]
  calc (p ∪ U.attach.image fun u => (u.1, σ u)).card
      ≤ p.card + (U.attach.image fun u => (u.1, σ u)).card := Finset.card_union_le _ _
    _ ≤ p.card + U.attach.card := Nat.add_le_add_left Finset.card_image_le _
    _ = p.card + U.card := by rw [Finset.card_attach]

/-- Simultaneous-pebbling total-mass law: summing `S.y (extPos p U σ)` over all `σ : U → Fin n`
recovers `S.y p` identically whenever `p.card + U.card ≤ k`. -/
theorem sum_extPos_eq {n k : Nat} {G H : SimpleGraphSpec n} (S : SALevelSolution G H k) :
    ∀ (U : Finset (Fin n)) (p : Finset (Fin n × Fin n)), p.card + U.card ≤ k →
      (∑ σ : U → Fin n, S.y (extPos p U σ)) = S.y p := by
  intro U
  refine Finset.induction_on U (fun p _ => ?_) (fun u U' hu ih p hle => ?_)
  · have huniq : ∀ σ : (∅ : Finset (Fin n)) → Fin n, extPos p ∅ σ = p := fun σ => by
      simp [extPos]
    have hcard1 : Fintype.card ((∅ : Finset (Fin n)) → Fin n) = 1 := by simp
    simp only [huniq, Finset.sum_const, Finset.card_univ, hcard1, one_smul]
  · rw [Finset.card_insert_of_notMem hu] at hle
    let e : (↥(insert u U') → Fin n) ≃ Fin n × (↥U' → Fin n) := {
      toFun := fun σ =>
        (σ ⟨u, Finset.mem_insert_self u U'⟩,
          fun w => σ ⟨w.1, Finset.mem_insert_of_mem w.2⟩)
      invFun := fun pσ w =>
        if h : w.1 = u then pσ.1
        else pσ.2 ⟨w.1, (Finset.mem_insert.mp w.2).resolve_left h⟩
      left_inv := fun σ => by
        funext w
        by_cases h : w.1 = u
        · have hw : w = ⟨u, Finset.mem_insert_self u U'⟩ := Subtype.ext h
          subst hw; simp
        · simp only [h, ↓reduceDIte]
      right_inv := fun ⟨v, σ'⟩ => by
        refine Prod.ext (by simp) (funext fun w => ?_)
        have hne : w.1 ≠ u := fun he => hu (he ▸ w.2)
        simp only [hne, ↓reduceDIte]
    }
    have hext : ∀ σ : ↥(insert u U') → Fin n,
        extPos p (insert u U') σ = extPos (insert (u, (e σ).1) p) U' (e σ).2 := by
      intro σ
      ext q
      simp only [extPos, e, Finset.mem_union, Finset.mem_image, Finset.mem_attach, true_and,
        Finset.mem_insert, Subtype.exists]
      constructor
      · rintro (hp | ⟨a, ha, rfl⟩)
        · exact Or.inl (Or.inr hp)
        · rcases ha with rfl | ha'
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr ⟨a, ha', rfl⟩
      · rintro ((rfl | hp) | ⟨a, ha', rfl⟩)
        · exact Or.inr ⟨u, Or.inl rfl, rfl⟩
        · exact Or.inl hp
        · exact Or.inr ⟨a, Or.inr ha', rfl⟩
    calc (∑ σ : ↥(insert u U') → Fin n, S.y (extPos p (insert u U') σ))
        = ∑ σ : ↥(insert u U') → Fin n,
            S.y (extPos (insert (u, (e σ).1) p) U' (e σ).2) :=
          Finset.sum_congr rfl fun σ _ => by rw [hext σ]
      _ = ∑ pσ : Fin n × (U' → Fin n), S.y (extPos (insert (u, pσ.1) p) U' pσ.2) :=
          Fintype.sum_equiv e _ _ (fun _ => rfl)
      _ = ∑ v : Fin n, ∑ σ' : U' → Fin n, S.y (extPos (insert (u, v) p) U' σ') :=
          Fintype.sum_prod_type _
      _ = ∑ v : Fin n, S.y (insert (u, v) p) := by
          refine Finset.sum_congr rfl fun v _ => ih (insert (u, v) p) ?_
          have hc := Finset.card_insert_le (u, v) p; omega
      _ = S.y p := S.row_marginal p (by omega) u

/-- Simultaneous-pebbling single-row marginal law: fixing `σ u₀ = v₀` and summing `S.y (extPos p U σ)`
over all remaining rows in `U` recovers `S.y (insert (u₀.1, v₀) p)`. -/
theorem sum_extPos_single_eq {n k : Nat} {G H : SimpleGraphSpec n} (S : SALevelSolution G H k)
    (U : Finset (Fin n)) (p : Finset (Fin n × Fin n)) (hle : p.card + U.card ≤ k)
    (u₀ : U) (v₀ : Fin n) :
    (∑ σ : U → Fin n, if σ u₀ = v₀ then S.y (extPos p U σ) else 0) =
      S.y (insert (u₀.1, v₀) p) := by
  let U' := U.erase u₀.1
  have hu₀_nin : u₀.1 ∉ U' := Finset.notMem_erase u₀.1 U
  have hU_eq : insert u₀.1 U' = U := Finset.insert_erase u₀.2
  have hU'_card : U'.card = U.card - 1 := Finset.card_erase_of_mem u₀.2
  let e : (U → Fin n) ≃ Fin n × (U' → Fin n) := {
    toFun := fun σ => (σ u₀, fun w => σ ⟨w.1, Finset.mem_of_mem_erase w.2⟩)
    invFun := fun pσ w =>
      if h : w.1 = u₀.1 then pσ.1
      else pσ.2 ⟨w.1, Finset.mem_erase.mpr ⟨h, w.2⟩⟩
    left_inv := fun σ => by
      funext w
      by_cases h : w.1 = u₀.1
      · have hw : w = u₀ := Subtype.ext h
        subst hw; simp
      · simp [h]
    right_inv := fun ⟨v, σ'⟩ => by
      refine Prod.ext (by simp) (funext fun w => ?_)
      have hne : w.1 ≠ u₀.1 := (Finset.mem_erase.mp w.2).1
      simp [hne]
  }
  have hext : ∀ σ : U → Fin n,
      extPos p U σ = extPos (insert (u₀.1, (e σ).1) p) U' (e σ).2 := by
    intro σ
    ext q
    simp only [extPos, e, Finset.mem_union, Finset.mem_image, Finset.mem_attach, true_and,
      Finset.mem_insert, Subtype.exists]
    constructor
    · rintro (hp | ⟨a, ha, rfl⟩)
      · exact Or.inl (Or.inr hp)
      · by_cases h : a = u₀.1
        · subst h; exact Or.inl (Or.inl rfl)
        · exact Or.inr ⟨a, Finset.mem_erase.mpr ⟨h, ha⟩, rfl⟩
    · rintro ((rfl | hp) | ⟨a, ha', rfl⟩)
      · exact Or.inr ⟨u₀.1, u₀.2, rfl⟩
      · exact Or.inl hp
      · exact Or.inr ⟨a, Finset.mem_of_mem_erase ha', rfl⟩
  calc (∑ σ : U → Fin n, if σ u₀ = v₀ then S.y (extPos p U σ) else 0)
      = ∑ σ : U → Fin n, if (e σ).1 = v₀ then S.y (extPos (insert (u₀.1, (e σ).1) p) U' (e σ).2) else 0 :=
        Finset.sum_congr rfl fun σ _ => by rw [hext σ]; rfl
    _ = ∑ pσ : Fin n × (U' → Fin n),
          if pσ.1 = v₀ then S.y (extPos (insert (u₀.1, pσ.1) p) U' pσ.2) else 0 :=
        Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = ∑ v : Fin n, ∑ σ' : U' → Fin n,
          if v = v₀ then S.y (extPos (insert (u₀.1, v) p) U' σ') else 0 :=
        Fintype.sum_prod_type _
    _ = ∑ σ' : U' → Fin n, S.y (extPos (insert (u₀.1, v₀) p) U' σ') := by
        rw [Finset.sum_eq_single v₀]
        · simp
        · intro v _ hne; simp [hne]
        · intro h; exact False.elim (h (Finset.mem_univ v₀))
    _ = S.y (insert (u₀.1, v₀) p) := by
        refine sum_extPos_eq S U' (insert (u₀.1, v₀) p) ?_
        have hpos : 0 < U.card := Finset.card_pos.mpr ⟨u₀.1, u₀.2⟩
        have hc := Finset.card_insert_le (u₀.1, v₀) p
        omega

/-- **Repaired TW '23 Theorem 36 (`tw23_theorem36_repaired_simultaneous_pebbling`):**
Let `DuplicatorWinsBijPebble G H k`, `0 < tw23Zeta G H k p`, and `I : Finset (Fin n)` satisfy
`p.card + (I \ p.image Prod.fst).card ≤ k` and `I.card + 2 ≤ k`. Then `tw23Matrix G H k p` on
`Rows[I]` is a finite convex combination of fractional isomorphisms `tw23Matrix G H k (ps t)` with
`(ps t).card = I.card`, `0 < tw23Zeta G H k (ps t)`, and each `tw23Matrix G H k (ps t)` is
`0-1`-valued on `Rows[I]`. -/
theorem tw23_theorem36_repaired_simultaneous_pebbling {n k : Nat} {G H : SimpleGraphSpec n}
    (hwin : DuplicatorWinsBijPebble G H k)
    {p : Finset (Fin n × Fin n)} (hpos : 0 < tw23Zeta G H k p)
    (I : Finset (Fin n)) (hsum_le : p.card + (I \ p.image Prod.fst).card ≤ k)
    (hI_le : I.card + 2 ≤ k) :
    ∃ (s : Nat) (wt : Fin s → ℚ) (ps : Fin s → Finset (Fin n × Fin n)),
      (∀ t : Fin s, 0 ≤ wt t) ∧
      (∑ t : Fin s, wt t) = 1 ∧
      (∀ t : Fin s, (ps t).card = I.card ∧ 0 < tw23Zeta G H k (ps t) ∧
        IsFractionalIso G H (tw23Matrix G H k (ps t))) ∧
      (∀ t : Fin s, ∀ u ∈ I, ∀ v : Fin n,
        tw23Matrix G H k (ps t) u v = 0 ∨ tw23Matrix G H k (ps t) u v = 1) ∧
      (∀ u ∈ I, ∀ v : Fin n,
        tw23Matrix G H k p u v = ∑ t : Fin s, wt t * tw23Matrix G H k (ps t) u v) := by
  obtain ⟨S, hSy⟩ := exists_saLevel_eq_tw23Zeta hwin
  let U : Finset (Fin n) := I \ p.image Prod.fst
  let posSet : Finset (U → Fin n) := Finset.univ.filter fun σ => 0 < tw23Zeta G H k (extPos p U σ)
  have htot : (∑ σ : U → Fin n, tw23Zeta G H k (extPos p U σ)) = tw23Zeta G H k p := by
    rw [← hSy]; exact sum_extPos_eq S U p hsum_le
  have htot_pos : (∑ σ ∈ posSet, tw23Zeta G H k (extPos p U σ)) = tw23Zeta G H k p := by
    rw [← htot]
    refine Finset.sum_subset (Finset.subset_univ posSet) fun σ _ hnin => ?_
    have hle : tw23Zeta G H k (extPos p U σ) ≤ 0 := by
      by_contra hgt
      exact hnin (Finset.mem_filter.mpr ⟨Finset.mem_univ σ, lt_of_not_ge hgt⟩)
    exact le_antisymm hle (tw23Zeta_nonneg G H k _)
  let restr : (U → Fin n) → Finset (Fin n × Fin n) := fun σ =>
    (extPos p U σ).filter fun q => q.1 ∈ I
  have hrestr_props : ∀ σ ∈ posSet,
      (restr σ).card = I.card ∧
      0 < tw23Zeta G H k (restr σ) ∧
      (∀ u ∈ I, ∃ v : Fin n, (u, v) ∈ restr σ) := by
    intro σ hσ
    have hσ_pos : 0 < tw23Zeta G H k (extPos p U σ) := (Finset.mem_filter.mp hσ).2
    have hQ_iso : IsFinsetPartialIso G H (extPos p U σ) := (tw23Zeta_pos_props hwin hσ_pos).2
    have hQ_bij : IsFinsetPartialBij (extPos p U σ) := hQ_iso.toPartialBij
    have hcov : ∀ u ∈ I, ∃ v : Fin n, (u, v) ∈ restr σ := by
      intro u hu
      by_cases hp : u ∈ p.image Prod.fst
      · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
        exact ⟨q.2, Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hq, hu⟩⟩
      · have huU : u ∈ U := Finset.mem_sdiff.mpr ⟨hu, hp⟩
        refine ⟨σ ⟨u, huU⟩, Finset.mem_filter.mpr ⟨Finset.mem_union_right _ ?_, hu⟩⟩
        exact Finset.mem_image.mpr ⟨⟨u, huU⟩, Finset.mem_attach _ _, rfl⟩
    have hcard_eq : (restr σ).card = I.card := by
      refine Finset.card_bij (fun q _ => q.1) (fun q hq => (Finset.mem_filter.mp hq).2)
        (fun q₁ h₁ q₂ h₂ heq => ?_) (fun u hu => ?_)
      · have h1 := (Finset.mem_filter.mp h₁).1
        have h2 := (Finset.mem_filter.mp h₂).1
        exact Prod.ext heq ((hQ_bij q₁ h1 q₂ h2).mp heq)
      · obtain ⟨v, hv⟩ := hcov u hu
        exact ⟨(u, v), hv, rfl⟩
    have hr_sub : restr σ ⊆ extPos p U σ := Finset.filter_subset _ _
    exact ⟨hcard_eq, tw23Zeta_pos_of_subset hwin hr_sub hσ_pos, hcov⟩
  let e : posSet ≃ Fin posSet.card := posSet.equivFin
  let wt : Fin posSet.card → ℚ := fun t =>
    tw23Zeta G H k (extPos p U (e.symm t).1) / tw23Zeta G H k p
  let ps : Fin posSet.card → Finset (Fin n × Fin n) := fun t => restr (e.symm t).1
  have hne : tw23Zeta G H k p ≠ 0 := ne_of_gt hpos
  refine ⟨posSet.card, wt, ps, fun t => ?_, ?_, fun t => ?_, fun t u hu v => ?_, fun u hu v => ?_⟩
  · dsimp only [wt]
    exact div_nonneg (tw23Zeta_nonneg G H k _) (le_of_lt hpos)
  · dsimp only [wt]
    rw [← Finset.sum_div]
    have hrew : (∑ t : Fin posSet.card, tw23Zeta G H k (extPos p U (e.symm t).1)) =
        ∑ σ ∈ posSet, tw23Zeta G H k (extPos p U σ) := by
      rw [← Finset.sum_coe_sort posSet (fun σ => tw23Zeta G H k (extPos p U σ))]
      exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
    rw [hrew, htot_pos, div_self hne]
  · obtain ⟨hc, hzp, _⟩ := hrestr_props (e.symm t).1 (e.symm t).2
    exact ⟨hc, hzp, tw23_lemma35_repaired_double_counting hwin (by dsimp only [ps]; rw [hc]; omega) hzp⟩
  · obtain ⟨_, hzp, hcov⟩ := hrestr_props (e.symm t).1 (e.symm t).2
    obtain ⟨v₀, hv₀⟩ := hcov u hu
    have hlem := tw23_lemma32_matrix_on_pebbled_pairs hzp hv₀
    by_cases hv_eq : v = v₀
    · subst hv_eq; exact Or.inr hlem.1
    · exact Or.inl (hlem.2.2 v hv_eq)
  · have hsum_rew : (∑ t : Fin posSet.card, wt t * tw23Matrix G H k (ps t) u v) =
        (∑ σ ∈ posSet, tw23Zeta G H k (extPos p U σ) * tw23Matrix G H k (restr σ) u v) /
          tw23Zeta G H k p := by
      dsimp only [wt, ps]
      rw [Finset.sum_div]
      rw [← Finset.sum_coe_sort posSet]
      refine Fintype.sum_equiv e.symm _ _ fun t => by ring
    rw [hsum_rew]
    have hmat_ind : ∀ σ ∈ posSet,
        tw23Matrix G H k (restr σ) u v = if (u, v) ∈ extPos p U σ then 1 else 0 := by
      intro σ hσ
      obtain ⟨_, hzp, hcov⟩ := hrestr_props σ hσ
      obtain ⟨v₀, hv₀⟩ := hcov u hu
      have hlem := tw23_lemma32_matrix_on_pebbled_pairs hzp hv₀
      have hQ_bij := (tw23Zeta_pos_props hwin (Finset.mem_filter.mp hσ).2).2.toPartialBij
      have hv₀_Q : (u, v₀) ∈ extPos p U σ := (Finset.mem_filter.mp hv₀).1
      by_cases hv_eq : v = v₀
      · subst hv_eq; simp only [hv₀_Q, ↓reduceIte, hlem.1]
      · have hnin : (u, v) ∉ extPos p U σ := fun hmem =>
          hv_eq ((hQ_bij (u, v) hmem (u, v₀) hv₀_Q).mp rfl)
        simp only [hnin, ↓reduceIte, hlem.2.2 v hv_eq]
    have hnum_pos : (∑ σ ∈ posSet, tw23Zeta G H k (extPos p U σ) * tw23Matrix G H k (restr σ) u v) =
        ∑ σ : U → Fin n, if (u, v) ∈ extPos p U σ then tw23Zeta G H k (extPos p U σ) else 0 := by
      calc (∑ σ ∈ posSet, tw23Zeta G H k (extPos p U σ) * tw23Matrix G H k (restr σ) u v)
          = ∑ σ ∈ posSet, if (u, v) ∈ extPos p U σ then tw23Zeta G H k (extPos p U σ) else 0 :=
            Finset.sum_congr rfl fun σ hσ => by rw [hmat_ind σ hσ]; split_ifs <;> ring
        _ = ∑ σ : U → Fin n, if (u, v) ∈ extPos p U σ then tw23Zeta G H k (extPos p U σ) else 0 := by
            refine Finset.sum_subset (Finset.subset_univ posSet) fun σ _ hnin => ?_
            have hle : tw23Zeta G H k (extPos p U σ) ≤ 0 := by
              by_contra hgt
              exact hnin (Finset.mem_filter.mpr ⟨Finset.mem_univ σ, lt_of_not_ge hgt⟩)
            have h0 : tw23Zeta G H k (extPos p U σ) = 0 :=
              le_antisymm hle (tw23Zeta_nonneg G H k _)
            split_ifs <;> simp [h0]
    rw [hnum_pos]
    by_cases hp_dom : u ∈ p.image Prod.fst
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp_dom
      have hlem_p := tw23_lemma32_matrix_on_pebbled_pairs hpos hq
      by_cases hv_eq : v = q.2
      · subst hv_eq
        have hall : ∀ σ : U → Fin n, (q.1, q.2) ∈ extPos p U σ := fun σ =>
          Finset.mem_union_left _ hq
        simp only [hall, ↓reduceIte, htot, div_self hne, hlem_p.1]
      · have hzero : ∀ σ : U → Fin n,
            (if (q.1, v) ∈ extPos p U σ then tw23Zeta G H k (extPos p U σ) else 0) = 0 := by
          intro σ
          split_ifs with hm
          · have hnb : ¬ IsFinsetPartialBij (extPos p U σ) := fun hb =>
              hv_eq ((hb (q.1, v) hm (q.1, q.2) (Finset.mem_union_left _ hq)).mp rfl)
            dsimp only [tw23Zeta, orbitSAWeight]; simp [hnb]
          · rfl
        rw [Finset.sum_eq_zero (fun σ _ => hzero σ), zero_div, hlem_p.2.2 v hv_eq]
    · have huU : u ∈ U := Finset.mem_sdiff.mpr ⟨hu, hp_dom⟩
      have hmem_iff : ∀ σ : U → Fin n, (u, v) ∈ extPos p U σ ↔ σ ⟨u, huU⟩ = v := by
        intro σ
        dsimp only [extPos]
        rw [Finset.mem_union, Finset.mem_image]
        constructor
        · rintro (hm | ⟨w, _, heq⟩)
          · exact False.elim (hp_dom (Finset.mem_image.mpr ⟨(u, v), hm, rfl⟩))
          · have hw : w = ⟨u, huU⟩ := Subtype.ext (congrArg Prod.fst heq)
            subst hw; exact congrArg Prod.snd heq
        · intro heq
          exact Or.inr ⟨⟨u, huU⟩, Finset.mem_attach _ _, Prod.ext rfl heq⟩
      have hsum_eq : (∑ σ : U → Fin n, if (u, v) ∈ extPos p U σ then tw23Zeta G H k (extPos p U σ) else 0) =
          tw23Zeta G H k (insert (u, v) p) := by
        rw [← hSy]
        calc (∑ σ : U → Fin n, if (u, v) ∈ extPos p U σ then S.y (extPos p U σ) else 0)
            = ∑ σ : U → Fin n, if σ ⟨u, huU⟩ = v then S.y (extPos p U σ) else 0 :=
              Finset.sum_congr rfl fun σ _ => by simp only [hmem_iff σ]
          _ = S.y (insert (u, v) p) := sum_extPos_single_eq S U p hsum_le ⟨u, huU⟩ v
      rw [hsum_eq]; dsimp only [tw23Matrix]; simp only [hne, ↓reduceIte]

/-- **Repaired TW '23 Corollary 37 (`tw23_corollary37_repaired_cp_width_lower_bound`):**
For every `k ≥ 2`, if Duplicator wins Hella's bijective `k`-pebble game on `(G, H)`, then the
nonempty family `{ M_p | |p| ≤ w ∧ 0 < ζ(p) }` with `w := min (k - 2) (k / 2)` is self-protected
inside `P_{G, H}` at width `w`, and therefore every Cutting Planes refutation of `MIso(G, H)`,
`Iso(G, H)`, and `graphIsoCNF G H` has cutwidth strictly greater than `min (k - 2) (k / 2)`. -/
theorem tw23_corollary37_repaired_cp_width_lower_bound {n k : Nat} {G H : SimpleGraphSpec n}
    (hk : 2 ≤ k) (hwin : DuplicatorWinsBijPebble G H k) :
    (∀ π : GeneralCPProof (IsMIsoAxiom G H), min (k - 2) (k / 2) < π.cutwidth) ∧
    (∀ π : GeneralCPProof (IsIsoAxiom G H), min (k - 2) (k / 2) < π.cutwidth) ∧
    (∀ π : CPProof (graphIsoCNF G H), min (k - 2) (k / 2) < cpProofCutwidth π) := by
  let w := min (k - 2) (k / 2)
  let ℱ : (Fin n → Fin n → ℚ) → Prop := fun X =>
    ∃ p : Finset (Fin n × Fin n), p.card ≤ w ∧ 0 < tw23Zeta G H k p ∧ X = tw23Matrix G H k p
  refine no_cp_refutation_of_self_protected_mIso_family ℱ ?_ ?_ ?_
  · refine ⟨tw23Matrix G H k ∅, ∅, Nat.zero_le w, ?_, rfl⟩
    rw [tw23Zeta_empty_eq_one hwin]; norm_num
  · rintro X ⟨p, hp_le, hpos, rfl⟩
    exact tw23_lemma35_repaired_double_counting hwin (by dsimp only [w] at hp_le; omega) hpos
  · rintro X ⟨p, hp_le, hpos, rfl⟩ I hI_le
    have hdiff_le : (I \ p.image Prod.fst).card ≤ I.card := Finset.card_le_card Finset.sdiff_subset
    have hsum_le : p.card + (I \ p.image Prod.fst).card ≤ k := by
      dsimp only [w] at hp_le hI_le; omega
    have hI2 : I.card + 2 ≤ k := by omega
    obtain ⟨s, wt, ps, hnn, hsum, hmem, h01, hconv⟩ :=
      tw23_theorem36_repaired_simultaneous_pebbling hwin hpos I hsum_le hI2
    refine ⟨s, wt, fun t => tw23Matrix G H k (ps t), hnn, hsum, fun t => ?_, h01, hconv⟩
    exact ⟨ps t, by rw [(hmem t).1]; exact hI_le, (hmem t).2.1, rfl⟩

/-- **TW '23 Main Theorem 1 — Exact `CP-Width(GI) = Θ(WL(G, H))` Characterization
(`tw23_theorem1_cp_width_theta_wl`):**
For any two graphs `G, H : SimpleGraphSpec n` and parameter `k`:
1. (**Upper Bound — TW '23 Corollary 25**) If `¬ KWLIndistinguishable G H k` (equivalently
   `¬ CountingLogicEquiv G H k`), then `Iso(G, H)` admits a Cutting Planes refutation of
   simultaneous `cutwidth ≤ k`, `rank ≤ (n^2 + 1)^k`, and polynomial size
   `4 * n + 2 * n^2 + n^4 + 2 * (n^2 + 1)^k + 1` (`n^{O(k)}`), and `MIso(G, H)` admits a
   Cutting Planes refutation of simultaneous `cutwidth ≤ k` and `rank ≤ (n^2 + 1)^k`.
2. (**Lower Bound — Repaired TW '23 Corollary 37**) If `2 ≤ k` and `KWLIndistinguishable G H k`
   (equivalently `CountingLogicEquiv G H k`), then every Cutting Planes refutation of
   `MIso(G, H)`, `Iso(G, H)`, and `graphIsoCNF G H` requires cutwidth strictly greater than
   `min (k - 2) (k / 2)` (which equals `k / 2` for every `k ≥ 4`). -/
theorem tw23_theorem1_cp_width_theta_wl {n k : Nat} (G H : SimpleGraphSpec n) :
    (¬ KWLIndistinguishable G H k →
      (∃ π : GeneralCPProof (IsIsoAxiom G H),
        π.cutwidth ≤ k ∧ π.rank ≤ (n * n + 1) ^ k ∧
        π.size ≤ 4 * n + 2 * (n * n) + n ^ 4 + 2 * (n * n + 1) ^ k + 1) ∧
      (∃ π' : GeneralCPProof (IsMIsoAxiom G H),
        π'.cutwidth ≤ k ∧ π'.rank ≤ (n * n + 1) ^ k)) ∧
    (2 ≤ k → KWLIndistinguishable G H k →
      (∀ π : GeneralCPProof (IsMIsoAxiom G H), min (k - 2) (k / 2) < π.cutwidth) ∧
      (∀ π : GeneralCPProof (IsIsoAxiom G H), min (k - 2) (k / 2) < π.cutwidth) ∧
      (∀ π : CPProof (graphIsoCNF G H), min (k - 2) (k / 2) < cpProofCutwidth π)) := by
  refine ⟨tw23_corollary25_of_not_kwl, fun hk hkwl => ?_⟩
  exact tw23_corollary37_repaired_cp_width_lower_bound hk
    ((duplicatorWinsBijPebble_iff_kwlIndistinguishable G H k).mpr hkwl)

/-- **Unconditional Linear `Ω(N)` Cutting Planes Width Lower Bound on Live Unlabeled CFI Expanders
(`tw23_cfi_expander_linear_cp_width_lower_bound`):**
For every `n ≥ 1024`, the explicit unlabeled non-isomorphic simple CFI expander pair
`(G₀, G₁) = (cfiExpanderGraph0 n, cfiExpanderGraph1 n)` on `N = cfiNumV (explicitCubicExpander n)`
vertices (`0 < N ≤ 182 * n`, with `w = n / 512 ≥ 2`, hence `N ≤ 93184 * (w + 1)`) satisfies:
1. `IsEmpty (GraphIso G₀ G₁)` (`G₀ ≇ G₁`),
2. `∀ π : GeneralCPProof (IsMIsoAxiom G₀ G₁), n / 512 < π.cutwidth`,
3. `∀ π : GeneralCPProof (IsIsoAxiom G₀ G₁), n / 512 < π.cutwidth`, and
4. `∀ π : CPProof (graphIsoCNF G₀ G₁), n / 512 < cpProofCutwidth π`. -/
theorem tw23_cfi_expander_linear_cp_width_lower_bound (n : Nat) (hn : 1024 ≤ n) :
    let G₀ := cfiExpanderGraph0 n (by omega)
    let G₁ := cfiExpanderGraph1 n (by omega)
    0 < cfiNumV (explicitCubicExpander n) ∧
    cfiNumV (explicitCubicExpander n) ≤ 182 * n ∧
    cfiNumV (explicitCubicExpander n) ≤ 93184 * (n / 512 + 1) ∧
    IsEmpty (GraphIso G₀ G₁) ∧
    (∀ π : GeneralCPProof (IsMIsoAxiom G₀ G₁), n / 512 < π.cutwidth) ∧
    (∀ π : GeneralCPProof (IsIsoAxiom G₀ G₁), n / 512 < π.cutwidth) ∧
    (∀ π : CPProof (graphIsoCNF G₀ G₁), n / 512 < cpProofCutwidth π) := by
  intro G₀ G₁
  have ham := atserias_maneva_cfi_linear_sa_lower_bound n (by omega)
  have hpos := ham.1
  have hle := ham.2.1
  have hne := ham.2.2.2.1
  have hwin := ham.2.2.2.2.1
  have hk4 : 4 ≤ n / 256 := by omega
  have hlb := tw23_corollary37_repaired_cp_width_lower_bound (by omega) hwin
  have hmin : min (n / 256 - 2) ((n / 256) / 2) = n / 512 := by omega
  rw [hmin] at hlb
  exact ⟨hpos, hle, by omega, hne, hlb.1, hlb.2.1, hlb.2.2⟩

/-! ## Section 3: Concrete Witnesses for Published-Proof Repairs (`[TW23-E1]`, `[TW23-E2]`) -/

/-- The 4-vertex path graph `P_4` (`0 - 1 - 2 - 3`). -/
def p4Graph : SimpleGraphSpec 4 where
  adj := fun u v =>
    (u.val == 0 && v.val == 1) || (u.val == 1 && v.val == 0) ||
    (u.val == 1 && v.val == 2) || (u.val == 2 && v.val == 1) ||
    (u.val == 2 && v.val == 3) || (u.val == 3 && v.val == 2)
  symm := by decide
  irrefl := by decide

/-- **Concrete Counterexample to TW '23's Unweighted Lemma 35 Step (`[TW23-E1]` on `P_4`):**
On `G = H = P_4` with `n = 4`, `k = 4`, `p = ∅`, `v = 1`, `w = 2`, and neighbor `i = 0 ∈ N(1)`,
vertex `0` has degree `1` while vertex `2` has degree `2`, so `{(0, 2)} ∉ D^4(P_4, P_4)` and
`∑_{j : Fin 4} (M_{{(0, 2)}})_{1, j} = 0 ≠ 1`, refuting TW '23's unweighted claim
`1 = ∑_j m^{p ∪ iw}_{v, j}`. -/
theorem tw23_e1_p4_unweighted_identity_refutation :
    p4Graph.adj 1 0 = true ∧
    (∑ j : Fin 4, tw23Matrix p4Graph p4Graph 4 {(0, 2)} 1 j) = 0 ∧
    (∑ j : Fin 4, tw23Matrix p4Graph p4Graph 4 {(0, 2)} 1 j) ≠ 1 := by
  have hadj : p4Graph.adj 1 0 = true := by decide
  have hnot_eq : ¬ TupleEquiv p4Graph p4Graph 4 (by omega : 1 ≤ 4)
      (fun _ : Fin 1 => (0 : Fin 4)) (fun _ : Fin 1 => (2 : Fin 4)) := by
    intro hte
    have hr1 := hte 1
    obtain ⟨f, hf⟩ := hr1.2 1
    have hpres : ∀ u : Fin 4, p4Graph.adj 0 u = p4Graph.adj 2 (f.toFun u) := fun u => by
      have hp := (isPartialIso_eq_true_iff p4Graph p4Graph _).mp (hf u) 0 1 0 2 u (f.toFun u)
        (by simp [setPebble, prefixCfg]) (by simp [setPebble])
      exact hp.2
    have hdeg := f.filter_length_eq (fun u => p4Graph.adj 0 u) (fun v => p4Graph.adj 2 v) hpres
    have h0 : ((List.finRange 4).filter fun u => p4Graph.adj 0 u).length = 1 := by decide
    have h2 : ((List.finRange 4).filter fun v => p4Graph.adj 2 v).length = 2 := by decide
    omega
  have hz0 : tw23Zeta p4Graph p4Graph 4 {(0, 2)} = 0 := by
    dsimp only [tw23Zeta]
    rw [orbitSAWeight_eq_of_enum p4Graph p4Graph (I := {(0, 2)}) (m := 1) (by omega)
      (fun p₁ hp₁ p₂ hp₂ => by
        rw [Finset.mem_singleton.mp hp₁, Finset.mem_singleton.mp hp₂]; exact ⟨fun _ => rfl, fun _ => rfl⟩)
      (fun _ => 0) (fun _ => 2)
      (fun _ => Finset.mem_singleton_self _)
      (fun j₁ j₂ _ => Subsingleton.elim j₁ j₂)
      (fun q hq => ⟨0, (Finset.mem_singleton.mp hq).symm⟩)]
    simp [hnot_eq]
  have hsum : (∑ j : Fin 4, tw23Matrix p4Graph p4Graph 4 {(0, 2)} 1 j) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    dsimp only [tw23Matrix]; simp only [hz0, ↓reduceIte]
  exact ⟨hadj, hsum, by rw [hsum]; norm_num⟩

/-- The 6-cycle `C_6` (`0 - 1 - 2 - 3 - 4 - 5 - 0`). -/
def c6Graph : SimpleGraphSpec 6 where
  adj := fun u v =>
    (u.val + 1) % 6 == v.val || (v.val + 1) % 6 == u.val
  symm := by decide
  irrefl := by decide

/-- The disjoint union of two triangles `2 K_3` (`{0, 1, 2}` and `{3, 4, 5}`). -/
def twoK3Graph : SimpleGraphSpec 6 where
  adj := fun u v =>
    u != v && ((u.val < 3 && v.val < 3) || (3 ≤ u.val && 3 ≤ v.val))
  symm := by decide
  irrefl := by decide

/-- General helper: two 2-regular 6-vertex graphs are 2-pebble indistinguishable (`Win = isPartialIso`). -/
private theorem c6_twoK3_duplicator_wins_2pebble :
    DuplicatorWinsBijPebble c6Graph twoK3Graph 2 := by
  have hstep1 : ∀ u₀ v₀ : Fin 6, ∃ f : FinBij 6,
      ∀ u : Fin 6, (u = u₀ ↔ f.toFun u = v₀) ∧ c6Graph.adj u₀ u = twoK3Graph.adj v₀ (f.toFun u) := by
    intro u₀ v₀
    let keyG : Fin 6 → Bool × Bool := fun u => (decide (u = u₀), c6Graph.adj u₀ u)
    let keyH : Fin 6 → Bool × Bool := fun v => (decide (v = v₀), twoK3Graph.adj v₀ v)
    have hcnt : ∀ u : Fin 6,
        ((List.finRange 6).filter fun u' => keyG u == keyG u').length =
        ((List.finRange 6).filter fun v => keyG u == keyH v).length := by
      have hall : (List.finRange 6).all (fun a => (List.finRange 6).all fun b =>
          (List.finRange 6).all fun u =>
            ((List.finRange 6).filter fun u' =>
              (decide (u = a), c6Graph.adj a u) == (decide (u' = a), c6Graph.adj a u')).length ==
            ((List.finRange 6).filter fun v =>
              (decide (u = a), c6Graph.adj a u) == (decide (v = b), twoK3Graph.adj b v)).length) =
          true := by decide
      intro u
      have h1 := List.all_eq_true.mp hall u₀ (List.mem_finRange u₀)
      have h2 := List.all_eq_true.mp h1 v₀ (List.mem_finRange v₀)
      exact beq_iff_eq.mp (List.all_eq_true.mp h2 u (List.mem_finRange u))
    obtain ⟨f, hf⟩ := bijection_of_class_size_match
      (fun u u' => keyG u == keyG u') (fun u v => keyG u == keyH v)
      (fun _ => by simp) (fun _ _ h => by simpa [beq_iff_eq] using (beq_iff_eq.mp h).symm)
      (fun _ _ _ h1 h2 => by
        rw [beq_iff_eq] at h1 h2 ⊢; exact h1.trans h2)
      (fun _ _ _ h => by rw [beq_iff_eq] at h; rw [h])
      (fun _ _ _ h1 h2 => by
        rw [beq_iff_eq] at h1 h2 ⊢; exact h1.trans h2.symm)
      hcnt
    refine ⟨f, fun u => ?_⟩
    have hku := beq_iff_eq.mp (hf u)
    have h1 := congrArg Prod.fst hku
    have h2 := congrArg Prod.snd hku
    dsimp only [keyG, keyH] at h1 h2
    refine ⟨⟨fun hu => ?_, fun hv => ?_⟩, h2⟩
    · rw [decide_eq_true hu] at h1; exact of_decide_eq_true h1.symm
    · rw [decide_eq_true hv] at h1; exact of_decide_eq_true h1
  refine ⟨{
    Win := fun cfg => isPartialIso c6Graph twoK3Graph cfg = true
    start_win := isPartialIso_empty c6Graph twoK3Graph
    win_partialIso := fun _ h => h
    win_step := fun cfg _ i => by
      let j : Fin 2 := ⟨1 - i.val, by omega⟩
      have hji : j ≠ i := by intro he; have := congrArg Fin.val he; dsimp only [j] at this; omega
      cases hcj : cfg j with
      | none =>
          refine ⟨FinBij.id 6, fun u => ?_⟩
          rw [isPartialIso_eq_true_iff]
          intro a b u₁ v₁ u₂ v₂ ha hb
          have ha_eq : a = i := by
            by_contra hne
            have haj : a = j := by apply Fin.ext; dsimp only [j]; omega
            subst haj; simp [setPebble, hne, hcj] at ha
          have hb_eq : b = i := by
            by_contra hne
            have hbj : b = j := by apply Fin.ext; dsimp only [j]; omega
            subst hbj; simp [setPebble, hne, hcj] at hb
          subst ha_eq; subst hb_eq
          simp only [setPebble, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at ha hb
          obtain ⟨rfl, rfl⟩ := ha; obtain ⟨rfl, rfl⟩ := hb
          exact ⟨⟨fun _ => rfl, fun _ => rfl⟩, by rw [c6Graph.irrefl, twoK3Graph.irrefl]⟩
      | some p0 =>
          rcases p0 with ⟨u0, v0⟩
          obtain ⟨f, hf⟩ := hstep1 u0 v0
          refine ⟨f, fun u => ?_⟩
          rw [isPartialIso_eq_true_iff]
          intro a b u₁ v₁ u₂ v₂ ha hb
          have hslot : ∀ c u' v', setPebble cfg i (some (u, f.toFun u)) c = some (u', v') →
              (u' = u ∧ v' = f.toFun u) ∨ (u' = u0 ∧ v' = v0) := by
            intro c u' v' hc
            by_cases hci : c = i
            · subst hci; simp only [setPebble, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hc
              exact Or.inl ⟨hc.1.symm, hc.2.symm⟩
            · have hcj' : c = j := by apply Fin.ext; dsimp only [j]; omega
              subst hcj'; simp only [setPebble, hci, ↓reduceIte, hcj, Option.some.injEq,
                Prod.mk.injEq] at hc
              exact Or.inr ⟨hc.1.symm, hc.2.symm⟩
          rcases hslot a u₁ v₁ ha with ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩ <;>
          rcases hslot b u₂ v₂ hb with ⟨hu2, hv2⟩ | ⟨hu2, hv2⟩ <;>
          rw [hu1, hv1, hu2, hv2]
          · exact ⟨⟨fun _ => rfl, fun _ => rfl⟩, by rw [c6Graph.irrefl, twoK3Graph.irrefl]⟩
          · obtain ⟨heq, hadj⟩ := hf u
            rw [c6Graph.symm, twoK3Graph.symm]; exact ⟨heq, hadj⟩
          · obtain ⟨heq, hadj⟩ := hf u
            exact ⟨⟨fun h => (heq.mp h.symm).symm, fun h => (heq.mpr h.symm).symm⟩, hadj⟩
          · exact ⟨⟨fun _ => rfl, fun _ => rfl⟩, by rw [c6Graph.irrefl, twoK3Graph.irrefl]⟩
  }⟩

/-- Automorphism invariance of `tw23Zeta`: any graph automorphism `e : GraphIso H H` leaves
`tw23Zeta G H k` invariant when applied to all right coordinates. -/
theorem tw23Zeta_map_right_aut {n k : Nat} {G H : SimpleGraphSpec n}
    (e : GraphIso H H) (p : Finset (Fin n × Fin n)) :
    tw23Zeta G H k (p.image fun q => (q.1, e.bij.toFun q.2)) = tw23Zeta G H k p := by
  let p' := p.image fun q => (q.1, e.bij.toFun q.2)
  have hbij_iff : IsFinsetPartialBij p' ↔ IsFinsetPartialBij p := by
    constructor
    · intro h q₁ h₁ q₂ h₂
      have hm1 : (q₁.1, e.bij.toFun q₁.2) ∈ p' := Finset.mem_image.mpr ⟨q₁, h₁, rfl⟩
      have hm2 : (q₂.1, e.bij.toFun q₂.2) ∈ p' := Finset.mem_image.mpr ⟨q₂, h₂, rfl⟩
      have := h _ hm1 _ hm2
      exact ⟨fun he => e.bij.injective (this.mp he), fun he => this.mpr (congrArg e.bij.toFun he)⟩
    · intro h r₁ h₁ r₂ h₂
      obtain ⟨q₁, hq₁, rfl⟩ := Finset.mem_image.mp h₁
      obtain ⟨q₂, hq₂, rfl⟩ := Finset.mem_image.mp h₂
      have := h q₁ hq₁ q₂ hq₂
      exact ⟨fun he => congrArg e.bij.toFun (this.mp he), fun he => this.mpr (e.bij.injective he)⟩
  have hcard : p'.card = p.card :=
    Finset.card_image_of_injective p fun q₁ q₂ h => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      exact Prod.ext h1 (e.bij.injective h2)
  by_cases hcond : p.card ≤ k ∧ IsFinsetPartialBij p
  · let eqv : p ≃ Fin p.card := p.equivFin
    let a : Fin p.card → Fin n := fun j => (eqv.symm j).1.1
    let b : Fin p.card → Fin n := fun j => (eqv.symm j).1.2
    let b' : Fin p.card → Fin n := fun j => e.bij.toFun (b j)
    have h1 := orbitSAWeight_eq_of_enum G H hcond.1 hcond.2 a b
      (fun j => (eqv.symm j).2)
      (fun j₁ j₂ h => eqv.symm.injective (Subtype.ext h))
      (fun q hq => ⟨eqv ⟨q, hq⟩, by simp [a, b]⟩)
    have h2 := orbitSAWeight_eq_of_enum G H (I := p') hcond.1 (hbij_iff.mpr hcond.2) a b'
      (fun j => Finset.mem_image.mpr ⟨(eqv.symm j).1, (eqv.symm j).2, rfl⟩)
      (fun j₁ j₂ h => by
        obtain ⟨hf, hs⟩ := Prod.mk.inj h
        exact eqv.symm.injective (Subtype.ext (Prod.ext hf (e.bij.injective hs))))
      (fun r hr => by
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hr
        exact ⟨eqv ⟨q, hq⟩, by simp [a, b, b']⟩)
    dsimp only [tw23Zeta]; rw [h1, h2]
    have hte_iff : TupleEquiv G H k hcond.1 a b' ↔ TupleEquiv G H k hcond.1 a b := by
      have he_eq : TupleEquiv H H k hcond.1 b b' := by
        let S := e.toBijPebbleStrategy k
        have hwin : S.Win (prefixCfg hcond.1 b b') := fun i u v hi => by
          dsimp only [prefixCfg] at hi
          by_cases hlt : i.val < p.card
          · simp only [hlt, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hi
            rw [← hi.1, ← hi.2]
          · simp only [hlt, ↓reduceDIte, reduceCtorEq] at hi
        exact BijPebbleStrategyFrom.wins_all_rounds
          { Win := S.Win, start_win := hwin, win_partialIso := S.win_partialIso,
            win_step := S.win_step }
      exact ⟨fun h => h.trans he_eq.symm, fun h => h.trans he_eq⟩
    simp only [hte_iff]
  · have hcond' : ¬ (p'.card ≤ k ∧ IsFinsetPartialBij p') := by
      rw [hcard, hbij_iff]; exact hcond
    dsimp only [tw23Zeta, orbitSAWeight]
    simp only [hcond, ↓reduceDIte]
    have hcond'' : ¬ ((p.image fun q => (q.1, e.bij.toFun q.2)).card ≤ k ∧
        IsFinsetPartialBij (p.image fun q => (q.1, e.bij.toFun q.2))) := hcond'
    simp only [hcond'', ↓reduceDIte]

/-- **Tightness Witness for Lemma 35 Threshold `|p| < k - 1` (`[TW23-E1]` on `C_6` vs `2 K_3`):**
Duplicator wins the `k = 2` bijective pebble game on `(C_6, 2 K_3)`, yet for the size-`1`
(`= k - 1`) position `p = {(0, 0)}`, `0 < ζ(p)` and `M_p ∉ P_{C_6, 2 K_3}` because
`(A M_p)_{1, 2} = 0 ≠ 1/2 = (M_p B)_{1, 2}`. -/
theorem tw23_e1_c6_vs_2k3_tightness :
    DuplicatorWinsBijPebble c6Graph twoK3Graph 2 ∧
    0 < tw23Zeta c6Graph twoK3Graph 2 {(0, 0)} ∧
    ({(0, 0)} : Finset (Fin 6 × Fin 6)).card = 1 ∧
    (∑ a : Fin 6, if c6Graph.adj 1 a = true then tw23Matrix c6Graph twoK3Graph 2 {(0, 0)} a 2 else 0) = 0 ∧
    (∑ b : Fin 6, if twoK3Graph.adj 2 b = true then tw23Matrix c6Graph twoK3Graph 2 {(0, 0)} 1 b else 0) = 1 / 2 ∧
    ¬ IsFractionalIso c6Graph twoK3Graph (tw23Matrix c6Graph twoK3Graph 2 {(0, 0)}) := by
  have hwin := c6_twoK3_duplicator_wins_2pebble
  have h00_pos : 0 < tw23Zeta c6Graph twoK3Graph 2 {(0, 0)} := by
    dsimp only [tw23Zeta]
    rw [orbitSAWeight_eq_of_enum c6Graph twoK3Graph (I := {(0, 0)}) (m := 1) (by omega)
      (fun p₁ hp₁ p₂ hp₂ => by rw [Finset.mem_singleton.mp hp₁, Finset.mem_singleton.mp hp₂])
      (fun _ => 0) (fun _ => 0) (fun _ => Finset.mem_singleton_self _)
      (fun j₁ j₂ _ => Subsingleton.elim j₁ j₂)
      (fun q hq => ⟨0, (Finset.mem_singleton.mp hq).symm⟩)]
    have hte : TupleEquiv c6Graph twoK3Graph 2 (by omega : 1 ≤ 2)
        (fun _ : Fin 1 => (0 : Fin 6)) (fun _ : Fin 1 => (0 : Fin 6)) := by
      obtain ⟨S⟩ := hwin
      have hsub : ∀ r, DuplicatorWinsRounds c6Graph twoK3Graph 2 r
          (prefixCfg (by omega : 1 ≤ 2) (fun _ => 0) (fun _ => 0)) := by
        intro r
        have hst : BijPebbleStrategyFrom c6Graph twoK3Graph 2
            (prefixCfg (by omega : 1 ≤ 2) (fun _ => 0) (fun _ => 0)) := {
          Win := fun cfg => isPartialIso c6Graph twoK3Graph cfg = true
          start_win := by
            rw [isPartialIso_eq_true_iff]
            intro i j u₁ v₁ u₂ v₂ hi hj
            dsimp only [prefixCfg] at hi hj
            by_cases h1 : i.val < 1 <;> by_cases h2 : j.val < 1
            · simp only [h1, h2, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hi hj
              obtain ⟨rfl, rfl⟩ := hi; obtain ⟨rfl, rfl⟩ := hj
              exact ⟨⟨fun _ => rfl, fun _ => rfl⟩, rfl⟩
            · simp only [h2, ↓reduceDIte, reduceCtorEq] at hj
            · simp only [h1, ↓reduceDIte, reduceCtorEq] at hi
            · simp only [h1, ↓reduceDIte, reduceCtorEq] at hi
          win_partialIso := fun _ h => h
          win_step := fun cfg hc i => c6_twoK3_step cfg hc i
        }
        exact hst.wins_all_rounds r
      exact hsub
    simp only [hte, ↓reduceIte]
    have hc : 0 < (orbitG c6Graph 2 (by omega : 1 ≤ 2) (fun _ : Fin 1 => (0 : Fin 6))).card :=
      orbitG_card_pos _ _ _
    positivity
  have hne : tw23Zeta c6Graph twoK3Graph 2 {(0, 0)} ≠ 0 := ne_of_gt h00_pos
  have h00_lem := tw23_lemma32_matrix_on_pebbled_pairs h00_pos (Finset.mem_singleton_self (0, 0))
  have hzero_of_bad : ∀ u v : Fin 6,
      c6Graph.adj 0 u ≠ twoK3Graph.adj 0 v → tw23Matrix c6Graph twoK3Graph 2 {(0, 0)} u v = 0 := by
    intro u v hbad
    dsimp only [tw23Matrix]; simp only [hne, ↓reduceIte]
    have h0 : tw23Zeta c6Graph twoK3Graph 2 (insert (u, v) {(0, 0)}) = 0 := by
      by_contra hnz
      have hpos' : 0 < tw23Zeta c6Graph twoK3Graph 2 (insert (u, v) {(0, 0)}) :=
        lt_of_le_of_ne (tw23Zeta_nonneg _ _ _ _) (Ne.symm hnz)
      have hiso := (tw23Zeta_pos_props hwin hpos').2
      exact hbad (hiso (0, 0) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        (u, v) (Finset.mem_insert_self _ _)).2
    rw [h0, zero_div]
  have hlhs : (∑ a : Fin 6, if c6Graph.adj 1 a = true then
      tw23Matrix c6Graph twoK3Graph 2 {(0, 0)} a 2 else 0) = 0 := by
    rw [Fin.sum_univ_six]
    have ha0 : c6Graph.adj 1 0 = true := by decide
    have ha1 : c6Graph.adj 1 1 = false := by decide
    have ha2 : c6Graph.adj 1 2 = true := by decide
    have ha3 : c6Graph.adj 1 3 = false := by decide
    have ha4 : c6Graph.adj 1 4 = false := by decide
    have ha5 : c6Graph.adj 1 5 = false := by decide
    have h02 : tw23Matrix c6Graph twoK3Graph 2 {(0, 0)} 0 2 = 0 := h00_lem.2.2 2 (by decide)
    have h22 : tw23Matrix c6Graph twoK3Graph 2 {(0, 0)} 2 2 = 0 := hzero_of_bad 2 2 (by decide)
    simp only [ha0, ha1, ha2, ha3, ha4, ha5, Bool.false_eq_true, ↓reduceIte, h02, h22]
    ring
  let swap12 : GraphIso twoK3Graph twoK3Graph := {
    bij := {
      toFun := fun v => if v = 1 then 2 else if v = 2 then 1 else v
      invFun := fun v => if v = 1 then 2 else if v = 2 then 1 else v
      left_inv := by decide
      right_inv := by decide
    }
    map_adj := by decide
  }
  have h11_eq_12 : tw23Matrix c6Graph twoK3Graph 2 {(0, 0)} 1 1 =
      tw23Matrix c6Graph twoK3Graph 2 {(0, 0)} 1 2 := by
    dsimp only [tw23Matrix]; simp only [hne, ↓reduceIte]
    have himg : (insert (1, 1) {(0, 0)} : Finset (Fin 6 × Fin 6)).image
        (fun q => (q.1, swap12.bij.toFun q.2)) = insert (1, 2) {(0, 0)} := by decide
    rw [← himg, tw23Zeta_map_right_aut swap12]
  have hrow1 := (tw23Matrix_doubly_stochastic hwin (by simp) h00_pos).2.1 1
  have h11_half : tw23Matrix c6Graph twoK3Graph 2 {(0, 0)} 1 1 = 1 / 2 := by
    have hsum1 : (∑ v : Fin 6, tw23Matrix c6Graph twoK3Graph 2 {(0, 0)} 1 v) =
        tw23Matrix c6Graph twoK3Graph 2 {(0, 0)} 1 1 +
        tw23Matrix c6Graph twoK3Graph 2 {(0, 0)} 1 2 := by
      rw [Fin.sum_univ_six]
      have h10 : tw23Matrix c6Graph twoK3Graph 2 {(0, 0)} 1 0 = 0 := h00_lem.2.1 1 (by decide)
      have h13 : tw23Matrix c6Graph twoK3Graph 2 {(0, 0)} 1 3 = 0 := hzero_of_bad 1 3 (by decide)
      have h14 : tw23Matrix c6Graph twoK3Graph 2 {(0, 0)} 1 4 = 0 := hzero_of_bad 1 4 (by decide)
      have h15 : tw23Matrix c6Graph twoK3Graph 2 {(0, 0)} 1 5 = 0 := hzero_of_bad 1 5 (by decide)
      rw [h10, h13, h14, h15]; ring
    linarith
  have hrhs : (∑ b : Fin 6, if twoK3Graph.adj 2 b = true then
      tw23Matrix c6Graph twoK3Graph 2 {(0, 0)} 1 b else 0) = 1 / 2 := by
    rw [Fin.sum_univ_six]
    have h10 : tw23Matrix c6Graph twoK3Graph 2 {(0, 0)} 1 0 = 0 := h00_lem.2.1 1 (by decide)
    have ha0 : twoK3Graph.adj 2 0 = true := by decide
    have ha1 : twoK3Graph.adj 2 1 = true := by decide
    have ha2 : twoK3Graph.adj 2 2 = false := by decide
    have ha3 : twoK3Graph.adj 2 3 = false := by decide
    have ha4 : twoK3Graph.adj 2 4 = false := by decide
    have ha5 : twoK3Graph.adj 2 5 = false := by decide
    simp only [ha0, ha1, ha2, ha3, ha4, ha5, Bool.false_eq_true, ↓reduceIte, h10, h11_half]
    ring
  refine ⟨hwin, h00_pos, Finset.card_singleton _, hlhs, hrhs, fun hf => ?_⟩
  have heq := hf.2.2.2 1 2
  rw [hlhs, hrhs] at heq
  norm_num at heq
where
  c6_twoK3_step (cfg : PebbleConfig 6 2) (hc : isPartialIso c6Graph twoK3Graph cfg = true)
      (i : Fin 2) :
      ∃ f : FinBij 6, ∀ u : Fin 6,
        isPartialIso c6Graph twoK3Graph (setPebble cfg i (some (u, f.toFun u))) = true := by
    have hstep1 : ∀ u₀ v₀ : Fin 6, ∃ f : FinBij 6,
        ∀ u : Fin 6, (u = u₀ ↔ f.toFun u = v₀) ∧ c6Graph.adj u₀ u = twoK3Graph.adj v₀ (f.toFun u) := by
      intro u₀ v₀
      let keyG : Fin 6 → Bool × Bool := fun u => (decide (u = u₀), c6Graph.adj u₀ u)
      let keyH : Fin 6 → Bool × Bool := fun v => (decide (v = v₀), twoK3Graph.adj v₀ v)
      have hcnt : ∀ u : Fin 6,
          ((List.finRange 6).filter fun u' => keyG u == keyG u').length =
          ((List.finRange 6).filter fun v => keyG u == keyH v).length := by
        have hall : (List.finRange 6).all (fun a => (List.finRange 6).all fun b =>
            (List.finRange 6).all fun u =>
              ((List.finRange 6).filter fun u' =>
                (decide (u = a), c6Graph.adj a u) == (decide (u' = a), c6Graph.adj a u')).length ==
              ((List.finRange 6).filter fun v =>
                (decide (u = a), c6Graph.adj a u) == (decide (v = b), twoK3Graph.adj b v)).length) =
            true := by decide
        intro u
        have h1 := List.all_eq_true.mp hall u₀ (List.mem_finRange u₀)
        have h2 := List.all_eq_true.mp h1 v₀ (List.mem_finRange v₀)
        exact beq_iff_eq.mp (List.all_eq_true.mp h2 u (List.mem_finRange u))
      obtain ⟨f, hf⟩ := bijection_of_class_size_match
        (fun u u' => keyG u == keyG u') (fun u v => keyG u == keyH v)
        (fun _ => by simp) (fun _ _ h => by simpa [beq_iff_eq] using (beq_iff_eq.mp h).symm)
        (fun _ _ _ h1 h2 => by rw [beq_iff_eq] at h1 h2 ⊢; exact h1.trans h2)
        (fun _ _ _ h => by rw [beq_iff_eq] at h; rw [h])
        (fun _ _ _ h1 h2 => by rw [beq_iff_eq] at h1 h2 ⊢; exact h1.trans h2.symm)
        hcnt
      refine ⟨f, fun u => ?_⟩
      have hku := beq_iff_eq.mp (hf u)
      have h1 := congrArg Prod.fst hku
      have h2 := congrArg Prod.snd hku
      dsimp only [keyG, keyH] at h1 h2
      refine ⟨⟨fun hu => ?_, fun hv => ?_⟩, h2⟩
      · rw [decide_eq_true hu] at h1; exact of_decide_eq_true h1.symm
      · rw [decide_eq_true hv] at h1; exact of_decide_eq_true h1
    let j : Fin 2 := ⟨1 - i.val, by omega⟩
    cases hcj : cfg j with
    | none =>
        refine ⟨FinBij.id 6, fun u => ?_⟩
        rw [isPartialIso_eq_true_iff]
        intro a b u₁ v₁ u₂ v₂ ha hb
        have ha_eq : a = i := by
          by_contra hne
          have haj : a = j := by apply Fin.ext; dsimp only [j]; omega
          subst haj; simp [setPebble, hne, hcj] at ha
        have hb_eq : b = i := by
          by_contra hne
          have hbj : b = j := by apply Fin.ext; dsimp only [j]; omega
          subst hbj; simp [setPebble, hne, hcj] at hb
        subst ha_eq; subst hb_eq
        simp only [setPebble, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at ha hb
        obtain ⟨rfl, rfl⟩ := ha; obtain ⟨rfl, rfl⟩ := hb
        exact ⟨⟨fun _ => rfl, fun _ => rfl⟩, by rw [c6Graph.irrefl, twoK3Graph.irrefl]⟩
    | some p0 =>
        rcases p0 with ⟨u0, v0⟩
        obtain ⟨f, hf⟩ := hstep1 u0 v0
        refine ⟨f, fun u => ?_⟩
        rw [isPartialIso_eq_true_iff]
        intro a b u₁ v₁ u₂ v₂ ha hb
        have hslot : ∀ c u' v', setPebble cfg i (some (u, f.toFun u)) c = some (u', v') →
            (u' = u ∧ v' = f.toFun u) ∨ (u' = u0 ∧ v' = v0) := by
          intro c u' v' hc'
          by_cases hci : c = i
          · subst hci; simp only [setPebble, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hc'
            exact Or.inl ⟨hc'.1.symm, hc'.2.symm⟩
          · have hcj' : c = j := by apply Fin.ext; dsimp only [j]; omega
            subst hcj'; simp only [setPebble, hci, ↓reduceIte, hcj, Option.some.injEq,
              Prod.mk.injEq] at hc'
            exact Or.inr ⟨hc'.1.symm, hc'.2.symm⟩
        rcases hslot a u₁ v₁ ha with ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩ <;>
        rcases hslot b u₂ v₂ hb with ⟨hu2, hv2⟩ | ⟨hu2, hv2⟩ <;>
        rw [hu1, hv1, hu2, hv2]
        · exact ⟨⟨fun _ => rfl, fun _ => rfl⟩, by rw [c6Graph.irrefl, twoK3Graph.irrefl]⟩
        · obtain ⟨heq, hadj⟩ := hf u
          rw [c6Graph.symm, twoK3Graph.symm]; exact ⟨heq, hadj⟩
        · obtain ⟨heq, hadj⟩ := hf u
          exact ⟨⟨fun h => (heq.mp h.symm).symm, fun h => (heq.mpr h.symm).symm⟩, hadj⟩
        · exact ⟨⟨fun _ => rfl, fun _ => rfl⟩, by rw [c6Graph.irrefl, twoK3Graph.irrefl]⟩

/-- The 6-vertex matching graph `3 K_2` (`{0-1, 2-3, 4-5}`). -/
def threeK2Graph : SimpleGraphSpec 6 where
  adj := fun u v =>
    (u.val == 0 && v.val == 1) || (u.val == 1 && v.val == 0) ||
    (u.val == 2 && v.val == 3) || (u.val == 3 && v.val == 2) ||
    (u.val == 4 && v.val == 5) || (u.val == 5 && v.val == 4)
  symm := by decide
  irrefl := by decide

/-- **Concrete Counterexample to TW '23's Theorem 36 Pair-Deletion Step (`[TW23-E2]` on `3 K_2`):**
On `G = H = 3 K_2` with `n = 6`, `k = 4`, `p = {(0, 0), (2, 2)}` (`|p| = 2 = k - 2`), and
`I = {4, 1}`, deleting `(0, 0)` from `p` and adding `(4, 4)` or `(4, 5)` yields
`p'_4 = {(2, 2), (4, 4)}` and `p'_5 = {(2, 2), (4, 5)}` whose matrices satisfy:
1. `(M_p)_{1, 1} = 1` (row `1 ∈ I` is forced to `1`),
2. `(M_{p'_4})_{1, 0} = (M_{p'_4})_{1, 1} = 1/2` (fails `0-1`-valuedness on `Rows[I]`), and
3. `(1/2) (M_{p'_4})_{1, 1} + (1/2) (M_{p'_5})_{1, 1} = 1/2 ≠ 1 = (M_p)_{1, 1}`. -/
theorem tw23_e2_threeK2_pair_deletion_refutation :
    let p : Finset (Fin 6 × Fin 6) := {(0, 0), (2, 2)}
    let p4 : Finset (Fin 6 × Fin 6) := {(2, 2), (4, 4)}
    let p5 : Finset (Fin 6 × Fin 6) := {(2, 2), (4, 5)}
    tw23Matrix threeK2Graph threeK2Graph 4 p 1 1 = 1 ∧
    tw23Matrix threeK2Graph threeK2Graph 4 p4 1 0 = 1 / 2 ∧
    tw23Matrix threeK2Graph threeK2Graph 4 p4 1 1 = 1 / 2 ∧
    tw23Matrix threeK2Graph threeK2Graph 4 p5 1 1 = 1 / 2 ∧
    (1 / 2 : ℚ) * tw23Matrix threeK2Graph threeK2Graph 4 p4 1 1 +
      (1 / 2 : ℚ) * tw23Matrix threeK2Graph threeK2Graph 4 p5 1 1 ≠
      tw23Matrix threeK2Graph threeK2Graph 4 p 1 1 := by
  intro p p4 p5
  have hwin : DuplicatorWinsBijPebble threeK2Graph threeK2Graph 4 :=
    ⟨(GraphIso.refl threeK2Graph).toBijPebbleStrategy 4⟩
  have hpos_of_aut : ∀ (e : GraphIso threeK2Graph threeK2Graph) (u₁ u₂ : Fin 6), u₁ ≠ u₂ →
      0 < tw23Zeta threeK2Graph threeK2Graph 4 {(u₁, e.bij.toFun u₁), (u₂, e.bij.toFun u₂)} := by
    intro e u₁ u₂ hne
    let q : Finset (Fin 6 × Fin 6) := {(u₁, e.bij.toFun u₁), (u₂, e.bij.toFun u₂)}
    have hbij : IsFinsetPartialBij q := by
      intro x hx y hy
      simp only [q, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact ⟨fun _ => rfl, fun _ => rfl⟩
      · exact ⟨fun h => False.elim (hne h), fun h => False.elim (hne (e.bij.injective h))⟩
      · exact ⟨fun h => False.elim (hne h.symm), fun h => False.elim (hne (e.bij.injective h.symm))⟩
      · exact ⟨fun _ => rfl, fun _ => rfl⟩
    let a : Fin 2 → Fin 6 := fun j => if j.val = 0 then u₁ else u₂
    let b : Fin 2 → Fin 6 := fun j => e.bij.toFun (a j)
    dsimp only [tw23Zeta]
    rw [orbitSAWeight_eq_of_enum threeK2Graph threeK2Graph (I := q) (m := 2) (by omega) hbij a b
      (fun j => by fin_cases j <;> simp [q, a, b])
      (fun j₁ j₂ h => by
        fin_cases j₁ <;> fin_cases j₂ <;> simp [a, b] at h ⊢
        · exact False.elim (hne h.1)
        · exact False.elim (hne h.1.symm))
      (fun r hr => by
        simp only [q, Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl
        · exact ⟨0, by simp [a, b]⟩
        · exact ⟨1, by simp [a, b]⟩)]
    have hte : TupleEquiv threeK2Graph threeK2Graph 4 (by omega : 2 ≤ 4) a b := by
      let S := e.toBijPebbleStrategy 4
      have hsw : S.Win (prefixCfg (by omega : 2 ≤ 4) a b) := fun i u v hi => by
        dsimp only [prefixCfg] at hi
        by_cases hlt : i.val < 2
        · simp only [hlt, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hi
          rw [← hi.1, ← hi.2]
        · simp only [hlt, ↓reduceDIte, reduceCtorEq] at hi
      exact BijPebbleStrategyFrom.wins_all_rounds
        { Win := S.Win, start_win := hsw, win_partialIso := S.win_partialIso, win_step := S.win_step }
    simp only [hte, ↓reduceIte]
    have hc := orbitG_card_pos threeK2Graph (by omega : 2 ≤ 4) a
    positivity
  let swap45 : GraphIso threeK2Graph threeK2Graph := {
    bij := {
      toFun := fun v => if v = 4 then 5 else if v = 5 then 4 else v
      invFun := fun v => if v = 4 then 5 else if v = 5 then 4 else v
      left_inv := by decide
      right_inv := by decide
    }
    map_adj := by decide
  }
  let swap01 : GraphIso threeK2Graph threeK2Graph := {
    bij := {
      toFun := fun v => if v = 0 then 1 else if v = 1 then 0 else v
      invFun := fun v => if v = 0 then 1 else if v = 1 then 0 else v
      left_inv := by decide
      right_inv := by decide
    }
    map_adj := by decide
  }
  have hp_pos : 0 < tw23Zeta threeK2Graph threeK2Graph 4 p :=
    hpos_of_aut (GraphIso.refl threeK2Graph) 0 2 (by decide)
  have hp4_pos : 0 < tw23Zeta threeK2Graph threeK2Graph 4 p4 :=
    hpos_of_aut (GraphIso.refl threeK2Graph) 2 4 (by decide)
  have hp5_pos : 0 < tw23Zeta threeK2Graph threeK2Graph 4 p5 := by
    have h := hpos_of_aut swap45 2 4 (by decide)
    have heq : ({((2 : Fin 6), swap45.bij.toFun 2), (4, swap45.bij.toFun 4)} : Finset _) = p5 := by
      decide
    rwa [heq] at h
  have hp_11 : tw23Matrix threeK2Graph threeK2Graph 4 p 1 1 = 1 := by
    have hrow := (tw23Matrix_doubly_stochastic hwin (by decide) hp_pos).2.1 1
    rw [Fin.sum_univ_six] at hrow
    have hz : ∀ v : Fin 6, v ≠ 1 → tw23Matrix threeK2Graph threeK2Graph 4 p 1 v = 0 := by
      intro v hv
      dsimp only [tw23Matrix]; simp only [ne_of_gt hp_pos, ↓reduceIte]
      have h0 : tw23Zeta threeK2Graph threeK2Graph 4 (insert (1, v) p) = 0 := by
        by_contra hnz
        have hpos' : 0 < tw23Zeta threeK2Graph threeK2Graph 4 (insert (1, v) p) :=
          lt_of_le_of_ne (tw23Zeta_nonneg _ _ _ _) (Ne.symm hnz)
        have hiso := (tw23Zeta_pos_props hwin hpos').2
        have hadj := (hiso (0, 0) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          (1, v) (Finset.mem_insert_self _ _)).2
        have hne_adj : ∀ w : Fin 6, w ≠ 1 → threeK2Graph.adj 0 1 ≠ threeK2Graph.adj 0 w := by
          decide
        exact hne_adj v hv hadj
      rw [h0, zero_div]
    rw [hz 0 (by decide), hz 2 (by decide), hz 3 (by decide), hz 4 (by decide),
      hz 5 (by decide)] at hrow
    linarith
  have hhalf_on : ∀ (q : Finset (Fin 6 × Fin 6)),
      0 < tw23Zeta threeK2Graph threeK2Graph 4 q → q.card < 4 →
      (q.image fun r => (r.1, swap01.bij.toFun r.2)) = q →
      (∀ v : Fin 6, v ≠ 0 → v ≠ 1 → tw23Matrix threeK2Graph threeK2Graph 4 q 1 v = 0) →
      tw23Matrix threeK2Graph threeK2Graph 4 q 1 0 = 1 / 2 ∧
      tw23Matrix threeK2Graph threeK2Graph 4 q 1 1 = 1 / 2 := by
    intro q hqp hqc himg hzero
    have hrow := (tw23Matrix_doubly_stochastic hwin hqc hqp).2.1 1
    rw [Fin.sum_univ_six] at hrow
    rw [hzero 2 (by decide) (by decide), hzero 3 (by decide) (by decide),
      hzero 4 (by decide) (by decide), hzero 5 (by decide) (by decide)] at hrow
    have heq01 : tw23Matrix threeK2Graph threeK2Graph 4 q 1 0 =
        tw23Matrix threeK2Graph threeK2Graph 4 q 1 1 := by
      dsimp only [tw23Matrix]; simp only [ne_of_gt hqp, ↓reduceIte]
      have hi : (insert ((1 : Fin 6), (0 : Fin 6)) q).image
          (fun r => (r.1, swap01.bij.toFun r.2)) = insert (1, 1) q := by
        rw [Finset.image_insert, himg]
        have hs0 : swap01.bij.toFun 0 = 1 := by decide
        rw [hs0]
      rw [← hi, tw23Zeta_map_right_aut swap01]
    exact ⟨by linarith, by linarith⟩
  have hz_p4 : ∀ v : Fin 6, v ≠ 0 → v ≠ 1 → tw23Matrix threeK2Graph threeK2Graph 4 p4 1 v = 0 := by
    intro v hv0 hv1
    dsimp only [tw23Matrix]; simp only [ne_of_gt hp4_pos, ↓reduceIte]
    have h0 : tw23Zeta threeK2Graph threeK2Graph 4 (insert (1, v) p4) = 0 := by
      by_contra hnz
      have hpos' : 0 < tw23Zeta threeK2Graph threeK2Graph 4 (insert (1, v) p4) :=
        lt_of_le_of_ne (tw23Zeta_nonneg _ _ _ _) (Ne.symm hnz)
      have hiso := (tw23Zeta_pos_props hwin hpos').2
      have h2 := hiso (2, 2) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        (1, v) (Finset.mem_insert_self _ _)
      have h4 := hiso (4, 4) (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_singleton_self _))) (1, v) (Finset.mem_insert_self _ _)
      have hbad : ∀ w : Fin 6, w ≠ 0 → w ≠ 1 →
          ¬ (((((2 : Fin 6) = 1 ↔ (2 : Fin 6) = w) ∧
              threeK2Graph.adj 2 1 = threeK2Graph.adj 2 w) ∧
            (((4 : Fin 6) = 1 ↔ (4 : Fin 6) = w) ∧
              threeK2Graph.adj 4 1 = threeK2Graph.adj 4 w))) := by decide
      exact hbad v hv0 hv1 ⟨h2, h4⟩
    rw [h0, zero_div]
  have hz_p5 : ∀ v : Fin 6, v ≠ 0 → v ≠ 1 → tw23Matrix threeK2Graph threeK2Graph 4 p5 1 v = 0 := by
    intro v hv0 hv1
    dsimp only [tw23Matrix]; simp only [ne_of_gt hp5_pos, ↓reduceIte]
    have h0 : tw23Zeta threeK2Graph threeK2Graph 4 (insert (1, v) p5) = 0 := by
      by_contra hnz
      have hpos' : 0 < tw23Zeta threeK2Graph threeK2Graph 4 (insert (1, v) p5) :=
        lt_of_le_of_ne (tw23Zeta_nonneg _ _ _ _) (Ne.symm hnz)
      have hiso := (tw23Zeta_pos_props hwin hpos').2
      have h2 := hiso (2, 2) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        (1, v) (Finset.mem_insert_self _ _)
      have h4 := hiso (4, 5) (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_singleton_self _))) (1, v) (Finset.mem_insert_self _ _)
      have hbad : ∀ w : Fin 6, w ≠ 0 → w ≠ 1 →
          ¬ (((((2 : Fin 6) = 1 ↔ (2 : Fin 6) = w) ∧
              threeK2Graph.adj 2 1 = threeK2Graph.adj 2 w) ∧
            (((4 : Fin 6) = 1 ↔ (5 : Fin 6) = w) ∧
              threeK2Graph.adj 4 1 = threeK2Graph.adj 5 w))) := by decide
      exact hbad v hv0 hv1 ⟨h2, h4⟩
    rw [h0, zero_div]
  obtain ⟨hp4_10, hp4_11⟩ := hhalf_on p4 hp4_pos (by decide) (by decide) hz_p4
  obtain ⟨_, hp5_11⟩ := hhalf_on p5 hp5_pos (by decide) (by decide) hz_p5
  refine ⟨hp_11, hp4_10, hp4_11, hp5_11, ?_⟩
  rw [hp4_11, hp5_11, hp_11]; norm_num

/-! ## Section 4: Formal Rank-`0` / Width-`0` Farkas Disproof of Published Corollary 38 (`[TW23-E4]`) -/

/-- The 14-vertex graph `P_7 ⊔ P_7` (paths `0-1-2-3-4-5-6` and `7-8-9-10-11-12-13`). -/
def p7p7Graph : SimpleGraphSpec 14 where
  adj := fun u v =>
    (u.val < 6 && v.val == u.val + 1) || (v.val < 6 && u.val == v.val + 1) ||
    (7 ≤ u.val && u.val < 13 && v.val == u.val + 1) ||
    (7 ≤ v.val && v.val < 13 && u.val == v.val + 1)
  symm := by decide
  irrefl := by decide

/-- The 14-vertex graph `P_6 ⊔ P_8` (paths `0-1-2-3-4-5` and `6-7-8-9-10-11-12-13`). -/
def p6p8Graph : SimpleGraphSpec 14 where
  adj := fun u v =>
    (u.val < 5 && v.val == u.val + 1) || (v.val < 5 && u.val == v.val + 1) ||
    (6 ≤ u.val && u.val < 13 && v.val == u.val + 1) ||
    (6 ≤ v.val && v.val < 13 && u.val == v.val + 1)
  symm := by decide
  irrefl := by decide

/-- Both `P_7 ⊔ P_7` and `P_6 ⊔ P_8` have maximum degree `2`. -/
theorem p7p7_p6p8_hasMaxDeg_two :
    HasMaxDeg p7p7Graph 2 ∧ HasMaxDeg p6p8Graph 2 := by
  have h1 : (List.finRange 14).all (fun u => decide ((nbrs p7p7Graph u).length ≤ 2)) = true := by
    decide
  have h2 : (List.finRange 14).all (fun u => decide ((nbrs p6p8Graph u).length ≤ 2)) = true := by
    decide
  exact ⟨fun u => of_decide_eq_true (List.all_eq_true.mp h1 u (List.mem_finRange u)),
    fun u => of_decide_eq_true (List.all_eq_true.mp h2 u (List.mem_finRange u))⟩

/-- Distance to the nearest degree-1 endpoint in `P_7 ⊔ P_7`. -/
private def dEndP7P7 (u : Fin 14) : Nat :=
  let d := if u.val < 7 then u.val else u.val - 7
  min d (6 - d)

/-- Distance to the nearest degree-1 endpoint in `P_6 ⊔ P_8`. -/
private def dEndP6P8 (v : Fin 14) : Nat :=
  if v.val < 6 then min v.val (5 - v.val)
  else min (v.val - 6) (13 - v.val)

/-- Degree of vertex `u` in a `SimpleGraphSpec n`. -/
private def graphDeg {n : Nat} (G : SimpleGraphSpec n) (u : Fin n) : Nat :=
  ((List.finRange n).filter fun w => G.adj u w).length

/-- Number of common neighbors of `u₁, u₂` in a `SimpleGraphSpec n`. -/
private def commonNbrsCount {n : Nat} (G : SimpleGraphSpec n) (u₁ u₂ : Fin n) : Nat :=
  ((List.finRange n).filter fun w => G.adj u₁ w && G.adj u₂ w).length

/-- 1-round pair signature `(u₁ = u₂, adj u₁ u₂, deg u₁, deg u₂, commonNbrs u₁ u₂)`. -/
private def r1PairKey {n : Nat} (G : SimpleGraphSpec n) (u₁ u₂ : Fin n) :
    Bool × Bool × Nat × Nat × Nat :=
  (decide (u₁ = u₂), G.adj u₁ u₂, graphDeg G u₁, graphDeg G u₂, commonNbrsCount G u₁ u₂)

/-- General 1-round extension bijection from matching `r1PairKey`: for ANY two simple graphs
`G, H : SimpleGraphSpec n` and pairs `(u₁, u₂)` and `(v₁, v₂)` with equal `r1PairKey`, there exists
`f : FinBij n` preserving equality and adjacency to both vertices simultaneously. -/
private theorem exists_bij_of_r1PairKey_eq {n : Nat} (G H : SimpleGraphSpec n)
    (u₁ u₂ v₁ v₂ : Fin n) (hkey : r1PairKey G u₁ u₂ = r1PairKey H v₁ v₂) :
    ∃ f : FinBij n, ∀ u : Fin n,
      (u = u₁ ↔ f.toFun u = v₁) ∧
      (u = u₂ ↔ f.toFun u = v₂) ∧
      G.adj u₁ u = H.adj v₁ (f.toFun u) ∧
      G.adj u₂ u = H.adj v₂ (f.toFun u) := by
  have h12_eq : decide (u₁ = u₂) = decide (v₁ = v₂) := congrArg Prod.fst hkey
  have h12_adj : G.adj u₁ u₂ = H.adj v₁ v₂ := congrArg (fun t => t.2.1) hkey
  have hdeg1 : graphDeg G u₁ = graphDeg H v₁ := congrArg (fun t => t.2.2.1) hkey
  have hdeg2 : graphDeg G u₂ = graphDeg H v₂ := congrArg (fun t => t.2.2.2.1) hkey
  have hcn : commonNbrsCount G u₁ u₂ = commonNbrsCount H v₁ v₂ :=
    congrArg (fun t => t.2.2.2.2) hkey
  let atomG : Fin n → Bool × Bool × Bool × Bool := fun u =>
    (decide (u = u₁), decide (u = u₂), G.adj u₁ u, G.adj u₂ u)
  let atomH : Fin n → Bool × Bool × Bool × Bool := fun v =>
    (decide (v = v₁), decide (v = v₂), H.adj v₁ v, H.adj v₂ v)
  have hbucket_eq : ∀ b : Bool × Bool × Bool × Bool,
      ((List.finRange n).filter fun u => atomG u == b).length =
      ((List.finRange n).filter fun v => atomH v == b).length := by
    intro b
    have hcard_filt : ∀ (p : Fin n → Bool),
        ((List.finRange n).filter p).length = (Finset.univ.filter fun x => p x = true).card := by
      intro p
      have hnd : ((List.finRange n).filter p).Nodup := (List.nodup_finRange n).filter p
      rw [← List.toFinset_card_of_nodup hnd]
      congr 1; ext x; simp
    have hsum_part : ∀ (A : SimpleGraphSpec n) (a₁ a₂ : Fin n),
        let c11 := (Finset.univ.filter fun x => A.adj a₁ x = true ∧ A.adj a₂ x = true).card
        let c10 := (Finset.univ.filter fun x => x ≠ a₂ ∧ A.adj a₁ x = true ∧ A.adj a₂ x = false).card
        let c01 := (Finset.univ.filter fun x => x ≠ a₁ ∧ A.adj a₁ x = false ∧ A.adj a₂ x = true).card
        let c00 := (Finset.univ.filter fun x => x ≠ a₁ ∧ x ≠ a₂ ∧ A.adj a₁ x = false ∧ A.adj a₂ x = false).card
        c11 = commonNbrsCount A a₁ a₂ ∧
        c10 = graphDeg A a₁ - commonNbrsCount A a₁ a₂ - (if A.adj a₁ a₂ = true then 1 else 0) ∧
        c01 = graphDeg A a₂ - commonNbrsCount A a₁ a₂ - (if A.adj a₁ a₂ = true then 1 else 0) ∧
        c00 = n - (if a₁ = a₂ then 1 else 2) - c11 - c10 - c01 := by
      intro A a₁ a₂ c11 c10 c01 c00
      have hc11 : c11 = commonNbrsCount A a₁ a₂ := by
        dsimp only [c11, commonNbrsCount]; rw [hcard_filt]; congr 1; ext x; simp
      have hdeg1_s : graphDeg A a₁ =
          c11 + c10 + (if A.adj a₁ a₂ = true then 1 else 0) := by
        dsimp only [graphDeg]; rw [hcard_filt]
        have hsp : (Finset.univ.filter fun x => A.adj a₁ x = true) =
            (Finset.univ.filter fun x => A.adj a₁ x = true ∧ A.adj a₂ x = true) ∪
            (Finset.univ.filter fun x => x ≠ a₂ ∧ A.adj a₁ x = true ∧ A.adj a₂ x = false) ∪
            (if A.adj a₁ a₂ = true then {a₂} else ∅) := by
          ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hx2 : x = a₂
          · rw [hx2]; cases A.adj a₁ a₂ <;> simp [A.irrefl]
          · cases h1 : A.adj a₁ x <;> cases h2 : A.adj a₂ x <;> split_ifs <;> simp [hx2]
        rw [hsp, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
        · split_ifs <;> simp [c11, c10]
        · rw [Finset.disjoint_left]; intro x hx1 hx2
          simp only [Finset.mem_filter] at hx1 hx2; rw [hx1.2.2] at hx2; cases hx2.2.2.2
        · rw [Finset.disjoint_left]; intro x hx1 hx2
          split_ifs at hx2 with ha
          · obtain rfl := Finset.mem_singleton.mp hx2
            simp only [Finset.mem_union, Finset.mem_filter] at hx1
            rcases hx1 with h | h
            · rw [A.irrefl] at h; cases h.2.2
            · exact h.2.1 rfl
          · exact Finset.notMem_empty x hx2
      have hdeg2_s : graphDeg A a₂ =
          c11 + c01 + (if A.adj a₁ a₂ = true then 1 else 0) := by
        dsimp only [graphDeg]; rw [hcard_filt]
        have hsp : (Finset.univ.filter fun x => A.adj a₂ x = true) =
            (Finset.univ.filter fun x => A.adj a₁ x = true ∧ A.adj a₂ x = true) ∪
            (Finset.univ.filter fun x => x ≠ a₁ ∧ A.adj a₁ x = false ∧ A.adj a₂ x = true) ∪
            (if A.adj a₁ a₂ = true then {a₁} else ∅) := by
          ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hx1 : x = a₁
          · rw [hx1, A.symm a₂ a₁]; cases A.adj a₁ a₂ <;> simp [A.irrefl]
          · cases h1 : A.adj a₁ x <;> cases h2 : A.adj a₂ x <;> split_ifs <;> simp [hx1]
        rw [hsp, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
        · split_ifs <;> simp [c11, c01]
        · rw [Finset.disjoint_left]; intro x hx1 hx2
          simp only [Finset.mem_filter] at hx1 hx2; rw [hx1.2.1] at hx2; cases hx2.2.2.1
        · rw [Finset.disjoint_left]; intro x hx1 hx2
          split_ifs at hx2 with ha
          · obtain rfl := Finset.mem_singleton.mp hx2
            simp only [Finset.mem_union, Finset.mem_filter] at hx1
            rcases hx1 with h | h
            · rw [A.irrefl] at h; cases h.2.1
            · exact h.2.1 rfl
          · exact Finset.notMem_empty x hx2
      have htot_s : n = (if a₁ = a₂ then 1 else 2) + c11 + c10 + c01 + c00 := by
        have huniv : (Finset.univ : Finset (Fin n)) =
            ({a₁, a₂} : Finset (Fin n)) ∪
            (Finset.univ.filter fun x => A.adj a₁ x = true ∧ A.adj a₂ x = true) ∪
            (Finset.univ.filter fun x => x ≠ a₂ ∧ A.adj a₁ x = true ∧ A.adj a₂ x = false) ∪
            (Finset.univ.filter fun x => x ≠ a₁ ∧ A.adj a₁ x = false ∧ A.adj a₂ x = true) ∪
            (Finset.univ.filter fun x => x ≠ a₁ ∧ x ≠ a₂ ∧ A.adj a₁ x = false ∧ A.adj a₂ x = false) := by
          ext x; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_insert,
            Finset.mem_singleton, Finset.mem_filter, true_and, true_iff]
          by_cases hx1 : x = a₁
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx1))))
          · by_cases hx2 : x = a₂
            · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx2))))
            · cases h1 : A.adj a₁ x <;> cases h2 : A.adj a₂ x <;> simp [hx1, hx2]
        calc n = (Finset.univ : Finset (Fin n)).card := by simp
          _ = (if a₁ = a₂ then 1 else 2) + c11 + c10 + c01 + c00 := by
              rw [huniv, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
                Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
              · have hp : ({a₁, a₂} : Finset (Fin n)).card = if a₁ = a₂ then 1 else 2 := by
                  by_cases h : a₁ = a₂
                  · subst h; simp
                  · simp only [h, ↓reduceIte, Finset.card_pair h]
                rw [hp]
              · rw [Finset.disjoint_left]; intro x hx1 hx2
                simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter] at hx1 hx2
                rcases hx1 with rfl | rfl
                · rw [A.irrefl] at hx2; cases hx2.2.1
                · rw [A.irrefl] at hx2; cases hx2.2.2
              · rw [Finset.disjoint_left]; intro x hx1 hx2
                simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
                  Finset.mem_filter] at hx1 hx2
                rcases hx1 with (rfl | rfl) | h
                · rw [A.irrefl] at hx2; cases hx2.2.2.1
                · exact hx2.2.1 rfl
                · rw [h.2.2] at hx2; cases hx2.2.2.2
              · rw [Finset.disjoint_left]; intro x hx1 hx2
                simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
                  Finset.mem_filter] at hx1 hx2
                rcases hx1 with ((rfl | rfl) | h) | h
                · exact hx2.2.1 rfl
                · rw [A.irrefl] at hx2; cases hx2.2.2.2
                · rw [h.2.1] at hx2; cases hx2.2.2.1
                · rw [h.2.2.1] at hx2; cases hx2.2.2.1
              · rw [Finset.disjoint_left]; intro x hx1 hx2
                simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
                  Finset.mem_filter] at hx1 hx2
                rcases hx1 with (((rfl | rfl) | h) | h) | h
                · exact hx2.2.1 rfl
                · exact hx2.2.2.1 rfl
                · rw [h.2.1] at hx2; cases hx2.2.2.2.1
                · rw [h.2.2.1] at hx2; cases hx2.2.2.2.1
                · rw [h.2.2.2] at hx2; cases hx2.2.2.2.2
      exact ⟨hc11, by omega, by omega, by omega⟩
    have hpG := hsum_part G u₁ u₂
    have hpH := hsum_part H v₁ v₂
    have hiff12 : u₁ = u₂ ↔ v₁ = v₂ := by
      constructor
      · intro h; rw [decide_eq_true h] at h12_eq; exact of_decide_eq_true h12_eq.symm
      · intro h; rw [decide_eq_true h] at h12_eq; exact of_decide_eq_true h12_eq
    rcases b with ⟨b1, b2, b3, b4⟩
    rw [hcard_filt, hcard_filt]
    have hfilt_eq : ∀ (A : SimpleGraphSpec n) (a₁ a₂ : Fin n),
        (Finset.univ.filter fun x => ((decide (x = a₁), decide (x = a₂), A.adj a₁ x, A.adj a₂ x) ==
          (b1, b2, b3, b4)) = true) =
        Finset.univ.filter fun x => decide (x = a₁) = b1 ∧ decide (x = a₂) = b2 ∧
          A.adj a₁ x = b3 ∧ A.adj a₂ x = b4 := by
      intro A a₁ a₂; ext x; simp
    have h21_eq : decide (u₂ = u₁) = decide (v₂ = v₁) := by
      by_cases h : u₁ = u₂
      · rw [decide_eq_true h.symm, decide_eq_true (hiff12.mp h).symm]
      · rw [decide_eq_false (Ne.symm h), decide_eq_false (Ne.symm (mt hiff12.mpr h))]
    have hsing : ∀ (A : SimpleGraphSpec n) (a₁ a₂ : Fin n) (c1 c2 c3 c4 : Bool),
        (c1 = true ∨ c2 = true) →
        (Finset.univ.filter fun x => decide (x = a₁) = c1 ∧ decide (x = a₂) = c2 ∧
          A.adj a₁ x = c3 ∧ A.adj a₂ x = c4).card =
        if c1 = true then
          if decide (a₁ = a₂) = c2 ∧ false = c3 ∧ A.adj a₁ a₂ = c4 then 1 else 0
        else
          if decide (a₂ = a₁) = c1 ∧ A.adj a₁ a₂ = c3 ∧ false = c4 then 1 else 0 := by
      intro A a₁ a₂ c1 c2 c3 c4 hc12
      cases c1
      · have hc2 : c2 = true := hc12.resolve_left (by decide)
        subst hc2
        simp only [Bool.false_eq_true, ↓reduceIte]
        split_ifs with hc
        · have hs : (Finset.univ.filter fun x => decide (x = a₁) = false ∧
              decide (x = a₂) = true ∧ A.adj a₁ x = c3 ∧ A.adj a₂ x = c4) = {a₂} := by
            ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            constructor
            · intro h; exact of_decide_eq_true h.2.1
            · rintro rfl; exact ⟨hc.1, decide_eq_true rfl, hc.2.1, by rw [A.irrefl]; exact hc.2.2⟩
          rw [hs, Finset.card_singleton]
        · have he : (Finset.univ.filter fun x => decide (x = a₁) = false ∧
              decide (x = a₂) = true ∧ A.adj a₁ x = c3 ∧ A.adj a₂ x = c4) = ∅ := by
            ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false]
            intro h
            have hx : x = a₂ := of_decide_eq_true h.2.1
            subst hx; rw [A.irrefl] at h
            exact hc ⟨h.1, h.2.2.1, h.2.2.2⟩
          rw [he, Finset.card_empty]
      · simp only [↓reduceIte]
        split_ifs with hc
        · have hs : (Finset.univ.filter fun x => decide (x = a₁) = true ∧
              decide (x = a₂) = c2 ∧ A.adj a₁ x = c3 ∧ A.adj a₂ x = c4) = {a₁} := by
            ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            constructor
            · intro h; exact of_decide_eq_true h.1
            · rintro rfl
              exact ⟨decide_eq_true rfl, hc.1, by rw [A.irrefl]; exact hc.2.1,
                by rw [A.symm]; exact hc.2.2⟩
          rw [hs, Finset.card_singleton]
        · have he : (Finset.univ.filter fun x => decide (x = a₁) = true ∧
              decide (x = a₂) = c2 ∧ A.adj a₁ x = c3 ∧ A.adj a₂ x = c4) = ∅ := by
            ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false]
            intro h
            have hx : x = a₁ := of_decide_eq_true h.1
            subst hx; rw [A.irrefl, A.symm] at h
            exact hc ⟨h.2.1, h.2.2.1, h.2.2.2⟩
          rw [he, Finset.card_empty]
    rw [hfilt_eq, hfilt_eq]
    cases b1 <;> cases b2 <;> cases b3 <;> cases b4
    · -- (false, false, false, false): c00
      have hG : (Finset.univ.filter fun x => decide (x = u₁) = false ∧ decide (x = u₂) = false ∧
          G.adj u₁ x = false ∧ G.adj u₂ x = false) =
          Finset.univ.filter fun x => x ≠ u₁ ∧ x ≠ u₂ ∧ G.adj u₁ x = false ∧ G.adj u₂ x = false := by
        ext x; simp
      have hH : (Finset.univ.filter fun x => decide (x = v₁) = false ∧ decide (x = v₂) = false ∧
          H.adj v₁ x = false ∧ H.adj v₂ x = false) =
          Finset.univ.filter fun x => x ≠ v₁ ∧ x ≠ v₂ ∧ H.adj v₁ x = false ∧ H.adj v₂ x = false := by
        ext x; simp
      rw [hG, hH, hpG.2.2.2, hpH.2.2.2, hpG.1, hpH.1, hpG.2.1, hpH.2.1, hpG.2.2.1, hpH.2.2.1,
        hdeg1, hdeg2, hcn, h12_adj]
      by_cases h : u₁ = u₂
      · simp [h, hiff12.mp h]
      · simp [h, mt hiff12.mpr h]
    · -- (false, false, false, true): c01
      have hG : (Finset.univ.filter fun x => decide (x = u₁) = false ∧ decide (x = u₂) = false ∧
          G.adj u₁ x = false ∧ G.adj u₂ x = true) =
          Finset.univ.filter fun x => x ≠ u₁ ∧ G.adj u₁ x = false ∧ G.adj u₂ x = true := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_false_iff_not]
        exact ⟨fun ⟨h1, _, h3, h4⟩ => ⟨h1, h3, h4⟩,
          fun ⟨h1, h3, h4⟩ => ⟨h1, (fun he => by subst he; rw [G.irrefl] at h4; cases h4), h3, h4⟩⟩
      have hH : (Finset.univ.filter fun x => decide (x = v₁) = false ∧ decide (x = v₂) = false ∧
          H.adj v₁ x = false ∧ H.adj v₂ x = true) =
          Finset.univ.filter fun x => x ≠ v₁ ∧ H.adj v₁ x = false ∧ H.adj v₂ x = true := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_false_iff_not]
        exact ⟨fun ⟨h1, _, h3, h4⟩ => ⟨h1, h3, h4⟩,
          fun ⟨h1, h3, h4⟩ => ⟨h1, (fun he => by subst he; rw [H.irrefl] at h4; cases h4), h3, h4⟩⟩
      rw [hG, hH, hpG.2.2.1, hpH.2.2.1, hdeg2, hcn, h12_adj]
    · -- (false, false, true, false): c10
      have hG : (Finset.univ.filter fun x => decide (x = u₁) = false ∧ decide (x = u₂) = false ∧
          G.adj u₁ x = true ∧ G.adj u₂ x = false) =
          Finset.univ.filter fun x => x ≠ u₂ ∧ G.adj u₁ x = true ∧ G.adj u₂ x = false := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_false_iff_not]
        exact ⟨fun ⟨_, h2, h3, h4⟩ => ⟨h2, h3, h4⟩,
          fun ⟨h2, h3, h4⟩ => ⟨(fun he => by subst he; rw [G.irrefl] at h3; cases h3), h2, h3, h4⟩⟩
      have hH : (Finset.univ.filter fun x => decide (x = v₁) = false ∧ decide (x = v₂) = false ∧
          H.adj v₁ x = true ∧ H.adj v₂ x = false) =
          Finset.univ.filter fun x => x ≠ v₂ ∧ H.adj v₁ x = true ∧ H.adj v₂ x = false := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_false_iff_not]
        exact ⟨fun ⟨_, h2, h3, h4⟩ => ⟨h2, h3, h4⟩,
          fun ⟨h2, h3, h4⟩ => ⟨(fun he => by subst he; rw [H.irrefl] at h3; cases h3), h2, h3, h4⟩⟩
      rw [hG, hH, hpG.2.1, hpH.2.1, hdeg1, hcn, h12_adj]
    · -- (false, false, true, true): c11
      have hG : (Finset.univ.filter fun x => decide (x = u₁) = false ∧ decide (x = u₂) = false ∧
          G.adj u₁ x = true ∧ G.adj u₂ x = true) =
          Finset.univ.filter fun x => G.adj u₁ x = true ∧ G.adj u₂ x = true := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_false_iff_not]
        exact ⟨fun ⟨_, _, h3, h4⟩ => ⟨h3, h4⟩, fun ⟨h3, h4⟩ =>
          ⟨(fun he => by subst he; rw [G.irrefl] at h3; cases h3),
           (fun he => by subst he; rw [G.irrefl] at h4; cases h4), h3, h4⟩⟩
      have hH : (Finset.univ.filter fun x => decide (x = v₁) = false ∧ decide (x = v₂) = false ∧
          H.adj v₁ x = true ∧ H.adj v₂ x = true) =
          Finset.univ.filter fun x => H.adj v₁ x = true ∧ H.adj v₂ x = true := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_false_iff_not]
        exact ⟨fun ⟨_, _, h3, h4⟩ => ⟨h3, h4⟩, fun ⟨h3, h4⟩ =>
          ⟨(fun he => by subst he; rw [H.irrefl] at h3; cases h3),
           (fun he => by subst he; rw [H.irrefl] at h4; cases h4), h3, h4⟩⟩
      rw [hG, hH, hpG.1, hpH.1, hcn]
    all_goals
      rw [hsing G u₁ u₂ _ _ _ _ (by decide), hsing H v₁ v₂ _ _ _ _ (by decide),
        h12_eq, h21_eq, h12_adj]
  obtain ⟨f, hf⟩ := bijection_of_class_size_match
    (fun u u' => atomG u == atomG u') (fun u v => atomG u == atomH v)
    (fun _ => by simp) (fun _ _ h => by simpa [beq_iff_eq] using (beq_iff_eq.mp h).symm)
    (fun _ _ _ h1 h2 => by rw [beq_iff_eq] at h1 h2 ⊢; exact h1.trans h2)
    (fun _ _ _ h => by rw [beq_iff_eq] at h; rw [h])
    (fun _ _ _ h1 h2 => by rw [beq_iff_eq] at h1 h2 ⊢; exact h1.trans h2.symm)
    (fun u => by
      have h := hbucket_eq (atomG u)
      have hcomm : ∀ x y : Bool × Bool × Bool × Bool, (x == y) = (y == x) := by decide
      simpa only [hcomm (atomG u)] using h)
  refine ⟨f, fun u => ?_⟩
  have hk := beq_iff_eq.mp (hf u)
  have h1 : decide (u = u₁) = decide (f.toFun u = v₁) := congrArg Prod.fst hk
  have h2 : decide (u = u₂) = decide (f.toFun u = v₂) := congrArg (fun t => t.2.1) hk
  have h3 : G.adj u₁ u = H.adj v₁ (f.toFun u) := congrArg (fun t => t.2.2.1) hk
  have h4 : G.adj u₂ u = H.adj v₂ (f.toFun u) := congrArg (fun t => t.2.2.2) hk
  refine ⟨⟨fun hu => by rw [decide_eq_true hu] at h1; exact of_decide_eq_true h1.symm,
      fun hv => by rw [decide_eq_true hv] at h1; exact of_decide_eq_true h1⟩,
    ⟨fun hu => by rw [decide_eq_true hu] at h2; exact of_decide_eq_true h2.symm,
      fun hv => by rw [decide_eq_true hv] at h2; exact of_decide_eq_true h2⟩, h3, h4⟩

/-- **3-Round Bijective `k`-Pebble Victory on `P_7 ⊔ P_7` vs `P_6 ⊔ P_8` (`∀ k : Nat`):**
For EVERY pebble count `k : Nat`, Duplicator wins `3` rounds of Hella's bijective `k`-pebble game
on `(p7p7Graph, p6p8Graph)` from the empty board. -/
theorem p7p7_p6p8_duplicator_wins_3_rounds (k : Nat) :
    DuplicatorWinsRounds p7p7Graph p6p8Graph k 3 (emptyConfig 14 k) := by
  have hdEnd_cnt : ∀ u : Fin 14,
      ((List.finRange 14).filter fun u' => dEndP7P7 u == dEndP7P7 u').length =
      ((List.finRange 14).filter fun v => dEndP7P7 u == dEndP6P8 v).length := by
    have hall : (List.finRange 14).all (fun u =>
        ((List.finRange 14).filter fun u' => dEndP7P7 u == dEndP7P7 u').length ==
        ((List.finRange 14).filter fun v => dEndP7P7 u == dEndP6P8 v).length) = true := by decide
    intro u; exact beq_iff_eq.mp (List.all_eq_true.mp hall u (List.mem_finRange u))
  obtain ⟨f₁, hf₁⟩ := bijection_of_class_size_match
    (fun u u' => dEndP7P7 u == dEndP7P7 u') (fun u v => dEndP7P7 u == dEndP6P8 v)
    (fun _ => by simp) (fun _ _ h => by simpa [beq_iff_eq] using (beq_iff_eq.mp h).symm)
    (fun _ _ _ h1 h2 => by rw [beq_iff_eq] at h1 h2 ⊢; exact h1.trans h2)
    (fun _ _ _ h => by rw [beq_iff_eq] at h; rw [h])
    (fun _ _ _ h1 h2 => by rw [beq_iff_eq] at h1 h2 ⊢; exact h1.trans h2.symm)
    hdEnd_cnt
  have hr1_all : (List.finRange 14).all (fun u₁ => (List.finRange 14).all fun v₁ =>
      if dEndP7P7 u₁ == dEndP6P8 v₁ then
        (List.finRange 14).all fun u₂ =>
          ((List.finRange 14).filter fun u₂' =>
            r1PairKey p7p7Graph u₁ u₂ == r1PairKey p7p7Graph u₁ u₂').length ==
          ((List.finRange 14).filter fun v₂ =>
            r1PairKey p7p7Graph u₁ u₂ == r1PairKey p6p8Graph v₁ v₂).length
      else true) = true := by decide
  have hstep_r1 : ∀ (cfg : PebbleConfig 14 k) (u₁ u₂ v₁ v₂ : Fin 14),
      r1PairKey p7p7Graph u₁ u₂ = r1PairKey p6p8Graph v₁ v₂ →
      (∀ i : Fin k, ∀ p : Fin 14 × Fin 14, cfg i = some p → p = (u₁, v₁) ∨ p = (u₂, v₂)) →
      DuplicatorWinsRounds p7p7Graph p6p8Graph k 1 cfg := by
    intro cfg u₁ u₂ v₁ v₂ hkey hdom
    have h12_eq : u₁ = u₂ ↔ v₁ = v₂ := by
      have hd : decide (u₁ = u₂) = decide (v₁ = v₂) := congrArg Prod.fst hkey
      exact ⟨fun h => by rw [decide_eq_true h] at hd; exact of_decide_eq_true hd.symm,
        fun h => by rw [decide_eq_true h] at hd; exact of_decide_eq_true hd⟩
    have h12_adj : p7p7Graph.adj u₁ u₂ = p6p8Graph.adj v₁ v₂ := congrArg (fun t => t.2.1) hkey
    have hpi : isPartialIso p7p7Graph p6p8Graph cfg = true := by
      rw [isPartialIso_eq_true_iff]
      intro a b x₁ y₁ x₂ y₂ ha hb
      rcases hdom a _ ha with h1 | h1 <;> rcases hdom b _ hb with h2 | h2 <;>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1 <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
      · exact ⟨⟨fun _ => rfl, fun _ => rfl⟩, by rw [p7p7Graph.irrefl, p6p8Graph.irrefl]⟩
      · exact ⟨h12_eq, h12_adj⟩
      · rw [p7p7Graph.symm, p6p8Graph.symm]
        exact ⟨⟨fun h => (h12_eq.mp h.symm).symm, fun h => (h12_eq.mpr h.symm).symm⟩, h12_adj⟩
      · exact ⟨⟨fun _ => rfl, fun _ => rfl⟩, by rw [p7p7Graph.irrefl, p6p8Graph.irrefl]⟩
    refine ⟨hpi, fun i₃ => ?_⟩
    obtain ⟨f₃, hf₃⟩ := exists_bij_of_r1PairKey_eq p7p7Graph p6p8Graph u₁ u₂ v₁ v₂ hkey
    refine ⟨f₃, fun u₃ => ?_⟩
    rw [DuplicatorWinsRounds, isPartialIso_eq_true_iff]
    intro a b x₁ y₁ x₂ y₂ ha hb
    have hslot : ∀ c x y, setPebble cfg i₃ (some (u₃, f₃.toFun u₃)) c = some (x, y) →
        (x = u₁ ∧ y = v₁) ∨ (x = u₂ ∧ y = v₂) ∨ (x = u₃ ∧ y = f₃.toFun u₃) := by
      intro c x y hc
      by_cases hci : c = i₃
      · subst hci; simp only [setPebble, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hc
        exact Or.inr (Or.inr ⟨hc.1.symm, hc.2.symm⟩)
      · simp only [setPebble, hci, ↓reduceIte] at hc
        rcases hdom c _ hc with h | h
        · exact Or.inl (Prod.mk.inj h)
        · exact Or.inr (Or.inl (Prod.mk.inj h))
    obtain ⟨heq1, heq2, hadj1, hadj2⟩ := hf₃ u₃
    rcases hslot a x₁ y₁ ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hslot b x₂ y₂ hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨⟨fun _ => rfl, fun _ => rfl⟩, by rw [p7p7Graph.irrefl, p6p8Graph.irrefl]⟩
    · exact ⟨h12_eq, h12_adj⟩
    · exact ⟨⟨fun h => (heq1.mp h.symm).symm, fun h => (heq1.mpr h.symm).symm⟩, hadj1⟩
    · rw [p7p7Graph.symm, p6p8Graph.symm]
      exact ⟨⟨fun h => (h12_eq.mp h.symm).symm, fun h => (h12_eq.mpr h.symm).symm⟩, h12_adj⟩
    · exact ⟨⟨fun _ => rfl, fun _ => rfl⟩, by rw [p7p7Graph.irrefl, p6p8Graph.irrefl]⟩
    · exact ⟨⟨fun h => (heq2.mp h.symm).symm, fun h => (heq2.mpr h.symm).symm⟩, hadj2⟩
    · rw [p7p7Graph.symm, p6p8Graph.symm]; exact ⟨heq1, hadj1⟩
    · rw [p7p7Graph.symm, p6p8Graph.symm]; exact ⟨heq2, hadj2⟩
    · exact ⟨⟨fun _ => rfl, fun _ => rfl⟩, by rw [p7p7Graph.irrefl, p6p8Graph.irrefl]⟩
  refine ⟨isPartialIso_empty p7p7Graph p6p8Graph, fun i₁ => ⟨f₁, fun u₁ => ?_⟩⟩
  let v₁ := f₁.toFun u₁
  have hd1 : dEndP7P7 u₁ = dEndP6P8 v₁ := beq_iff_eq.mp (hf₁ u₁)
  let cfg₁ := setPebble (emptyConfig 14 k) i₁ (some (u₁, v₁))
  have hpi₁ : isPartialIso p7p7Graph p6p8Graph cfg₁ = true := by
    rw [isPartialIso_eq_true_iff]
    intro a b x₁ y₁ x₂ y₂ ha hb
    dsimp only [cfg₁, setPebble, emptyConfig] at ha hb
    by_cases h1 : a = i₁ <;> by_cases h2 : b = i₁
    · simp only [h1, h2, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at ha hb
      obtain ⟨rfl, rfl⟩ := ha; obtain ⟨rfl, rfl⟩ := hb
      exact ⟨⟨fun _ => rfl, fun _ => rfl⟩, by rw [p7p7Graph.irrefl, p6p8Graph.irrefl]⟩
    · simp only [h2, ↓reduceIte, reduceCtorEq] at hb
    · simp only [h1, ↓reduceIte, reduceCtorEq] at ha
    · simp only [h1, ↓reduceIte, reduceCtorEq] at ha
  refine ⟨hpi₁, fun i₂ => ?_⟩
  by_cases hi12 : i₂ = i₁
  · subst hi12
    refine ⟨f₁, fun u₂ => ?_⟩
    have hdeg_eq : r1PairKey p7p7Graph u₂ u₂ = r1PairKey p6p8Graph (f₁.toFun u₂) (f₁.toFun u₂) := by
      have hd2 : dEndP7P7 u₂ = dEndP6P8 (f₁.toFun u₂) := beq_iff_eq.mp (hf₁ u₂)
      have hdiag : (List.finRange 14).all (fun a => (List.finRange 14).all fun b =>
          if dEndP7P7 a == dEndP6P8 b then
            r1PairKey p7p7Graph a a == r1PairKey p6p8Graph b b
          else true) = true := by decide
      have h1 := List.all_eq_true.mp hdiag u₂ (List.mem_finRange u₂)
      have h2 := List.all_eq_true.mp h1 (f₁.toFun u₂) (List.mem_finRange _)
      simp only [beq_iff_eq.mpr hd2, ↓reduceIte] at h2
      exact beq_iff_eq.mp h2
    refine hstep_r1 _ u₂ u₂ (f₁.toFun u₂) (f₁.toFun u₂) hdeg_eq fun c p hc => ?_
    dsimp only [cfg₁, setPebble, emptyConfig] at hc
    by_cases h : c = i₂
    · simp only [h, ↓reduceIte, Option.some.injEq] at hc
      exact Or.inl hc.symm
    · simp only [h, ↓reduceIte, reduceCtorEq] at hc
  · have hcnt2 : ∀ u₂ : Fin 14,
        ((List.finRange 14).filter fun u₂' =>
          r1PairKey p7p7Graph u₁ u₂ == r1PairKey p7p7Graph u₁ u₂').length =
        ((List.finRange 14).filter fun v₂ =>
          r1PairKey p7p7Graph u₁ u₂ == r1PairKey p6p8Graph v₁ v₂).length := by
      intro u₂
      have h1 := List.all_eq_true.mp hr1_all u₁ (List.mem_finRange u₁)
      have h2 := List.all_eq_true.mp h1 v₁ (List.mem_finRange v₁)
      simp only [beq_iff_eq.mpr hd1, ↓reduceIte] at h2
      exact beq_iff_eq.mp (List.all_eq_true.mp h2 u₂ (List.mem_finRange u₂))
    obtain ⟨f₂, hf₂⟩ := bijection_of_class_size_match
      (fun u₂ u₂' => r1PairKey p7p7Graph u₁ u₂ == r1PairKey p7p7Graph u₁ u₂')
      (fun u₂ v₂ => r1PairKey p7p7Graph u₁ u₂ == r1PairKey p6p8Graph v₁ v₂)
      (fun _ => by simp) (fun _ _ h => by simpa [beq_iff_eq] using (beq_iff_eq.mp h).symm)
      (fun _ _ _ h1 h2 => by rw [beq_iff_eq] at h1 h2 ⊢; exact h1.trans h2)
      (fun _ _ _ h => by rw [beq_iff_eq] at h; rw [h])
      (fun _ _ _ h1 h2 => by rw [beq_iff_eq] at h1 h2 ⊢; exact h1.trans h2.symm)
      hcnt2
    refine ⟨f₂, fun u₂ => ?_⟩
    refine hstep_r1 _ u₁ u₂ v₁ (f₂.toFun u₂) (beq_iff_eq.mp (hf₂ u₂)) fun c p hc => ?_
    dsimp only [cfg₁, setPebble, emptyConfig] at hc
    by_cases hc2 : c = i₂
    · simp only [hc2, ↓reduceIte, Option.some.injEq] at hc
      exact Or.inr hc.symm
    · simp only [hc2, ↓reduceIte] at hc
      by_cases hc1 : c = i₁
      · simp only [hc1, ↓reduceIte, Option.some.injEq] at hc
        exact Or.inl hc.symm
      · simp only [hc1, ↓reduceIte] at hc; cases hc

/-- Explicit 91-term structured non-negative integer linear combination of `MIso(P_7 ⊔ P_7, P_6 ⊔ P_8)`
axioms whose coefficients are all `≤ 0` and whose RHS equals `1`. -/
def cor38BaseTerms : List (Nat × CPLineq (14 * 14)) :=
  [(1, colSumGe 14 9), (1, mIsoCommGe p7p7Graph p6p8Graph 3 10),
   (1, mIsoCommGe p7p7Graph p6p8Graph 10 10)] ++
  ([1, 5, 8, 12] : List (Fin 14)).flatMap (fun i =>
    [(1, mIsoCommLe p7p7Graph p6p8Graph i 9), (1, mIsoCommLe p7p7Graph p6p8Graph i 10)]) ++
  ([0, 6, 7, 13] : List (Fin 14)).flatMap (fun i =>
    [(1, mIsoCommLe p7p7Graph p6p8Graph i 8), (2, mIsoCommLe p7p7Graph p6p8Graph i 9),
     (1, mIsoCommLe p7p7Graph p6p8Graph i 10), (1, mIsoCommLe p7p7Graph p6p8Graph i 11)]) ++
  ([(0, 1), (6, 5), (7, 8), (13, 12)] : List (Fin 14 × Fin 14)).flatMap (fun p =>
    (2, rowSumLe 14 p.2) :: (2, rowSumGe 14 p.1) ::
    (List.finRange 14).map fun j => (2, mIsoCommGe p7p7Graph p6p8Graph p.1 j))

/-- Fast closed-form evaluator matching `(linCombList cor38BaseTerms).coeffs (isoVar 14 u v)`. -/
private def cor38BaseCoeffFast (u v : Fin 14) : Int :=
  (if v = 9 then 1 else 0) +
  (if v = 10 && p7p7Graph.adj 3 u then 1 else 0) -
  (if u = 3 && p6p8Graph.adj 10 v then 1 else 0) +
  (if v = 10 && p7p7Graph.adj 10 u then 1 else 0) -
  (if u = 10 && p6p8Graph.adj 10 v then 1 else 0) +
  (([1, 5, 8, 12] : List (Fin 14)).map fun i =>
    (-(if v = 9 && p7p7Graph.adj i u then (1 : Int) else 0) +
      (if u = i && p6p8Graph.adj 9 v then 1 else 0)) +
    (-(if v = 10 && p7p7Graph.adj i u then 1 else 0) +
      (if u = i && p6p8Graph.adj 10 v then 1 else 0))).sum +
  (([0, 6, 7, 13] : List (Fin 14)).map fun i =>
    (-(if v = 8 && p7p7Graph.adj i u then (1 : Int) else 0) +
      (if u = i && p6p8Graph.adj 8 v then 1 else 0)) +
    2 * (-(if v = 9 && p7p7Graph.adj i u then (1 : Int) else 0) +
      (if u = i && p6p8Graph.adj 9 v then 1 else 0)) +
    (-(if v = 10 && p7p7Graph.adj i u then 1 else 0) +
      (if u = i && p6p8Graph.adj 10 v then 1 else 0)) +
    (-(if v = 11 && p7p7Graph.adj i u then 1 else 0) +
      (if u = i && p6p8Graph.adj 11 v then 1 else 0))).sum +
  (([(0, 1), (6, 5), (7, 8), (13, 12)] : List (Fin 14 × Fin 14)).map fun p =>
    (if u = p.2 then (-2 : Int) else 0) + (if u = p.1 then 2 else 0) +
    ((List.finRange 14).map fun j =>
      2 * ((if v = j && p7p7Graph.adj p.1 u then (1 : Int) else 0) -
           (if u = p.1 && p6p8Graph.adj j v then 1 else 0))).sum).sum

/-- Every entry of `cor38BaseTerms` is an `IsMIsoAxiom p7p7Graph p6p8Graph`. -/
private theorem cor38BaseTerms_axioms :
    ∀ t ∈ cor38BaseTerms, IsMIsoAxiom p7p7Graph p6p8Graph t.2 := by
  intro t ht
  simp only [cor38BaseTerms, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_flatMap, List.mem_map] at ht
  rcases ht with (((rfl | rfl | rfl) | ⟨i, _, rfl | rfl⟩) | ⟨i, _, rfl | rfl | rfl | rfl⟩) |
    ⟨p, _, rfl | rfl | ⟨j, _, rfl⟩⟩
  · exact Or.inr (Or.inl ⟨9, Or.inl rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨3, 10, Or.inl rfl⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨10, 10, Or.inl rfl⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨i, 9, Or.inr rfl⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨i, 10, Or.inr rfl⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨i, 8, Or.inr rfl⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨i, 9, Or.inr rfl⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨i, 10, Or.inr rfl⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨i, 11, Or.inr rfl⟩))
  · exact Or.inl ⟨p.2, Or.inr rfl⟩
  · exact Or.inl ⟨p.1, Or.inl rfl⟩
  · exact Or.inr (Or.inr (Or.inl ⟨p.1, j, Or.inl rfl⟩))

/-- Exact equality between `(linCombList cor38BaseTerms).coeffs x` and `cor38BaseCoeffFast`. -/
private theorem cor38BaseTerms_coeffs_eq (x : Fin (14 * 14)) :
    (linCombList cor38BaseTerms).coeffs x =
      cor38BaseCoeffFast (isoBlock 14 (by omega) x) (isoCol 14 (by omega) x) := by
  have hn : (0 : Nat) < 14 := by omega
  let u := isoBlock 14 hn x
  let v := isoCol 14 hn x
  have hflat : ∀ {α : Type} (xs : List α) (f : α → List (Nat × CPLineq (14 * 14))),
      ((xs.flatMap f).map fun t : Nat × CPLineq (14 * 14) => (t.1 : Int) * t.2.coeffs x).sum =
      (xs.map fun a => ((f a).map fun t => (t.1 : Int) * t.2.coeffs x).sum).sum := by
    intro α xs f
    induction xs with
    | nil => rfl
    | cons a rest ih => simp only [List.flatMap_cons, List.map_append, List.sum_append,
        List.map_cons, List.sum_cons, ih]
  rw [linCombList_coeffs]
  dsimp only [cor38BaseTerms]
  simp only [List.map_append, List.sum_append, hflat]
  dsimp only [cor38BaseCoeffFast, u, v]
  have h1 : ([(1, colSumGe 14 9), (1, mIsoCommGe p7p7Graph p6p8Graph 3 10),
      (1, mIsoCommGe p7p7Graph p6p8Graph 10 10)].map
      fun t : Nat × CPLineq (14 * 14) => (t.1 : Int) * t.2.coeffs x).sum =
      (if isoCol 14 hn x = 9 then 1 else 0) +
      (if isoCol 14 hn x = 10 && p7p7Graph.adj 3 (isoBlock 14 hn x) then 1 else 0) -
      (if isoBlock 14 hn x = 3 && p6p8Graph.adj 10 (isoCol 14 hn x) then 1 else 0) +
      (if isoCol 14 hn x = 10 && p7p7Graph.adj 10 (isoBlock 14 hn x) then 1 else 0) -
      (if isoBlock 14 hn x = 10 && p6p8Graph.adj 10 (isoCol 14 hn x) then 1 else 0) := by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, colSumGe, mIsoCommGe,
      hn, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq]
    by_cases hv9 : isoCol 14 hn x = 9 <;> by_cases hv10 : isoCol 14 hn x = 10 <;>
    by_cases hu3 : isoBlock 14 hn x = 3 <;> by_cases hu10 : isoBlock 14 hn x = 10 <;>
    cases p7p7Graph.adj 3 (isoBlock 14 hn x) <;> cases p7p7Graph.adj 10 (isoBlock 14 hn x) <;>
    cases p6p8Graph.adj 10 (isoCol 14 hn x) <;> simp [hv9, hv10, hu3, hu10]
  have hcommLe_eval : ∀ i j : Fin 14,
      (mIsoCommLe p7p7Graph p6p8Graph i j).coeffs x =
      -(if isoCol 14 hn x = j && p7p7Graph.adj i (isoBlock 14 hn x) then (1 : Int) else 0) +
        (if isoBlock 14 hn x = i && p6p8Graph.adj j (isoCol 14 hn x) then 1 else 0) := by
    intro i j
    dsimp only [mIsoCommLe]; simp only [hn, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq]
    by_cases hv : isoCol 14 hn x = j <;> by_cases hu : isoBlock 14 hn x = i <;>
    cases p7p7Graph.adj i (isoBlock 14 hn x) <;> cases p6p8Graph.adj j (isoCol 14 hn x) <;>
    simp [hv, hu]
  have hcommGe_eval : ∀ i j : Fin 14,
      (mIsoCommGe p7p7Graph p6p8Graph i j).coeffs x =
      (if isoCol 14 hn x = j && p7p7Graph.adj i (isoBlock 14 hn x) then (1 : Int) else 0) -
        (if isoBlock 14 hn x = i && p6p8Graph.adj j (isoCol 14 hn x) then 1 else 0) := by
    intro i j
    dsimp only [mIsoCommGe]; simp only [hn, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq]
  have h2 : (([1, 5, 8, 12] : List (Fin 14)).map fun i =>
      ([(1, mIsoCommLe p7p7Graph p6p8Graph i 9),
        (1, mIsoCommLe p7p7Graph p6p8Graph i 10)].map
        fun t : Nat × CPLineq (14 * 14) => (t.1 : Int) * t.2.coeffs x).sum) =
      ([1, 5, 8, 12] : List (Fin 14)).map fun i =>
        (-(if isoCol 14 hn x = 9 && p7p7Graph.adj i (isoBlock 14 hn x) then (1 : Int) else 0) +
          (if isoBlock 14 hn x = i && p6p8Graph.adj 9 (isoCol 14 hn x) then 1 else 0)) +
        (-(if isoCol 14 hn x = 10 && p7p7Graph.adj i (isoBlock 14 hn x) then 1 else 0) +
          (if isoBlock 14 hn x = i && p6p8Graph.adj 10 (isoCol 14 hn x) then 1 else 0)) := by
    refine List.map_congr_left fun i _ => ?_
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_one,
      one_mul, hcommLe_eval]
  have h3 : (([0, 6, 7, 13] : List (Fin 14)).map fun i =>
      ([(1, mIsoCommLe p7p7Graph p6p8Graph i 8), (2, mIsoCommLe p7p7Graph p6p8Graph i 9),
        (1, mIsoCommLe p7p7Graph p6p8Graph i 10), (1, mIsoCommLe p7p7Graph p6p8Graph i 11)].map
        fun t : Nat × CPLineq (14 * 14) => (t.1 : Int) * t.2.coeffs x).sum) =
      ([0, 6, 7, 13] : List (Fin 14)).map fun i =>
        (-(if isoCol 14 hn x = 8 && p7p7Graph.adj i (isoBlock 14 hn x) then (1 : Int) else 0) +
          (if isoBlock 14 hn x = i && p6p8Graph.adj 8 (isoCol 14 hn x) then 1 else 0)) +
        2 * (-(if isoCol 14 hn x = 9 && p7p7Graph.adj i (isoBlock 14 hn x) then (1 : Int) else 0) +
          (if isoBlock 14 hn x = i && p6p8Graph.adj 9 (isoCol 14 hn x) then 1 else 0)) +
        (-(if isoCol 14 hn x = 10 && p7p7Graph.adj i (isoBlock 14 hn x) then 1 else 0) +
          (if isoBlock 14 hn x = i && p6p8Graph.adj 10 (isoCol 14 hn x) then 1 else 0)) +
        (-(if isoCol 14 hn x = 11 && p7p7Graph.adj i (isoBlock 14 hn x) then 1 else 0) +
          (if isoBlock 14 hn x = i && p6p8Graph.adj 11 (isoCol 14 hn x) then 1 else 0)) := by
    refine List.map_congr_left fun i _ => ?_
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_one,
      one_mul, hcommLe_eval]; push_cast; ring
  have h4 : (([(0, 1), (6, 5), (7, 8), (13, 12)] : List (Fin 14 × Fin 14)).map fun p =>
      (((2, rowSumLe 14 p.2) :: (2, rowSumGe 14 p.1) ::
        (List.finRange 14).map fun j => (2, mIsoCommGe p7p7Graph p6p8Graph p.1 j)).map
        fun t : Nat × CPLineq (14 * 14) => (t.1 : Int) * t.2.coeffs x).sum) =
      ([(0, 1), (6, 5), (7, 8), (13, 12)] : List (Fin 14 × Fin 14)).map fun p =>
        (if isoBlock 14 hn x = p.2 then (-2 : Int) else 0) +
        (if isoBlock 14 hn x = p.1 then 2 else 0) +
        ((List.finRange 14).map fun j =>
          2 * ((if isoCol 14 hn x = j && p7p7Graph.adj p.1 (isoBlock 14 hn x) then (1 : Int) else 0) -
               (if isoBlock 14 hn x = p.1 && p6p8Graph.adj j (isoCol 14 hn x) then 1 else 0))).sum := by
    refine List.map_congr_left fun p _ => ?_
    simp only [List.map_cons, List.sum_cons, List.map_map, rowSumLe, rowSumGe, hn, ↓reduceDIte]
    have hmap : ((List.finRange 14).map ((fun t : Nat × CPLineq (14 * 14) =>
        (t.1 : Int) * t.2.coeffs x) ∘ fun j => (2, mIsoCommGe p7p7Graph p6p8Graph p.1 j))) =
        (List.finRange 14).map fun j =>
          2 * ((if isoCol 14 hn x = j && p7p7Graph.adj p.1 (isoBlock 14 hn x) then (1 : Int) else 0) -
               (if isoBlock 14 hn x = p.1 && p6p8Graph.adj j (isoCol 14 hn x) then 1 else 0)) := by
      refine List.map_congr_left fun j _ => ?_
      dsimp only [Function.comp_apply]; rw [hcommGe_eval]; push_cast; rfl
    rw [hmap]
    by_cases h2' : isoBlock 14 hn x = p.2 <;> by_cases h1' : isoBlock 14 hn x = p.1 <;>
    simp [h1', h2'] <;> ring
  rw [h1, h2, h3, h4]

/-- **Rank-`0`, Cutwidth-`0` Farkas Refutation of `MIso(P_7 ⊔ P_7, P_6 ⊔ P_8)`:**
Adding non-negative integer multiples of `boxNonneg` to `cor38BaseTerms` yields a valid
`GeneralCPProof (IsMIsoAxiom p7p7Graph p6p8Graph)` ending in `0 ≥ 1` with `rank = 0` and
`cutwidth = 0` (zero Gomory–Chvátal cuts). -/
theorem p7p7_p6p8_mIso_rank0_width0_refutation :
    ∃ π : GeneralCPProof (IsMIsoAxiom p7p7Graph p6p8Graph),
      π.rank = 0 ∧ π.cutwidth = 0 := by
  have hnonpos_fast : (List.finRange 14).all (fun u =>
      (List.finRange 14).all fun v => decide (cor38BaseCoeffFast u v ≤ 0)) = true := by decide
  have hnonpos : ∀ x : Fin (14 * 14), (linCombList cor38BaseTerms).coeffs x ≤ 0 := fun x => by
    rw [cor38BaseTerms_coeffs_eq x]
    have h1 := List.all_eq_true.mp hnonpos_fast (isoBlock 14 (by omega) x) (List.mem_finRange _)
    exact of_decide_eq_true (List.all_eq_true.mp h1 (isoCol 14 (by omega) x) (List.mem_finRange _))
  have hrhs_base : (linCombList cor38BaseTerms).rhs = 1 := by
    rw [linCombList_rhs]
    have hflat : ∀ {α : Type} (xs : List α) (f : α → List (Nat × CPLineq (14 * 14))),
        ((xs.flatMap f).map fun t : Nat × CPLineq (14 * 14) => (t.1 : Int) * t.2.rhs).sum =
        (xs.map fun a => ((f a).map fun t => (t.1 : Int) * t.2.rhs).sum).sum := by
      intro α xs f
      induction xs with
      | nil => rfl
      | cons a rest ih => simp only [List.flatMap_cons, List.map_append, List.sum_append,
          List.map_cons, List.sum_cons, ih]
    dsimp only [cor38BaseTerms]
    simp only [List.map_append, List.sum_append, hflat]
    decide
  let fullTerms : List (Nat × CPLineq (14 * 14)) :=
    cor38BaseTerms ++
    (List.finRange (14 * 14)).map fun y =>
      ((-(linCombList cor38BaseTerms).coeffs y).toNat, boxNonneg (14 * 14) y)
  have hax : ∀ t ∈ fullTerms, IsMIsoAxiom p7p7Graph p6p8Graph t.2 := by
    intro t ht
    rcases List.mem_append.mp ht with h1 | h2
    · exact cor38BaseTerms_axioms t h1
    · obtain ⟨y, _, rfl⟩ := List.mem_map.mp h2
      exact Or.inr (Or.inr (Or.inr ⟨y, Or.inl rfl⟩))
  have hbox_sum : ∀ x : Fin (14 * 14),
      ((List.finRange (14 * 14)).map fun y =>
        (((-(linCombList cor38BaseTerms).coeffs y).toNat : Int) *
          (boxNonneg (14 * 14) y).coeffs x)).sum =
      -(linCombList cor38BaseTerms).coeffs x := by
    intro x
    have hgen : ∀ (ys : List (Fin (14 * 14))), ys.Nodup →
        (ys.map fun y => (((-(linCombList cor38BaseTerms).coeffs y).toNat : Int) *
          (boxNonneg (14 * 14) y).coeffs x)).sum =
        if x ∈ ys then ((-(linCombList cor38BaseTerms).coeffs x).toNat : Int) else 0 := by
      intro ys hnd
      induction ys with
      | nil => simp
      | cons y rest ih =>
          obtain ⟨hy, hnd'⟩ := List.nodup_cons.mp hnd
          rw [List.map_cons, List.sum_cons, ih hnd']
          dsimp only [boxNonneg]
          by_cases hxy : x = y
          · subst hxy; simp [hy]
          · simp [hxy]
    rw [hgen (List.finRange (14 * 14)) (List.nodup_finRange _)]
    simp only [List.mem_finRange, ↓reduceIte]
    have hle := hnonpos x
    omega
  have hbox_rhs :
      ((List.finRange (14 * 14)).map fun y =>
        (((-(linCombList cor38BaseTerms).coeffs y).toNat : Int) *
          (boxNonneg (14 * 14) y).rhs)).sum = 0 := by
    have hgen : ∀ ys : List (Fin (14 * 14)),
        (ys.map fun y => (((-(linCombList cor38BaseTerms).coeffs y).toNat : Int) *
          (boxNonneg (14 * 14) y).rhs)).sum = 0 := by
      intro ys
      induction ys with
      | nil => rfl
      | cons _ _ ih => rw [List.map_cons, List.sum_cons, ih]; simp [boxNonneg]
    exact hgen _
  have hcontra : (linCombList fullTerms).isContradiction = true := by
    dsimp only [CPLineq.isContradiction]
    rw [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    refine ⟨fun x _ => ?_, ?_⟩
    · rw [beq_iff_eq, linCombList_coeffs]
      dsimp only [fullTerms]
      rw [List.map_append, List.sum_append, ← linCombList_coeffs, List.map_map]
      have hrew : ((List.finRange (14 * 14)).map
          ((fun t : Nat × CPLineq (14 * 14) => (t.1 : Int) * t.2.coeffs x) ∘
            fun y => ((-(linCombList cor38BaseTerms).coeffs y).toNat, boxNonneg (14 * 14) y))).sum =
          -(linCombList cor38BaseTerms).coeffs x := hbox_sum x
      rw [hrew]; omega
    · rw [linCombList_rhs]
      dsimp only [fullTerms]
      rw [List.map_append, List.sum_append, ← linCombList_rhs, hrhs_base, List.map_map]
      have hrew : ((List.finRange (14 * 14)).map
          ((fun t : Nat × CPLineq (14 * 14) => (t.1 : Int) * t.2.rhs) ∘
            fun y => ((-(linCombList cor38BaseTerms).coeffs y).toNat, boxNonneg (14 * 14) y))).sum =
          0 := hbox_rhs
      rw [hrew]; omega
  let d := GeneralCPDeriv.ofAxiomLinComb fullTerms hax
  have hm := GeneralCPDeriv.ofAxiomLinComb_metrics fullTerms hax
  refine ⟨{
    steps := d.steps
    valid := d.valid
    nonempty := d.nonempty
    last_contra := by rw [d.last_eq]; exact hcontra
  }, hm.1, hm.2.1⟩

/-- Lifting `p7p7_p6p8_mIso_rank0_width0_refutation` through repaired connectedness-free Lemma 10
gives a `rank ≤ 2`, `cutwidth ≤ 4` Cutting Planes refutation of `Iso(P_7 ⊔ P_7, P_6 ⊔ P_8)`. -/
theorem p7p7_p6p8_iso_rank2_width4_refutation :
    ∃ π : GeneralCPProof (IsIsoAxiom p7p7Graph p6p8Graph),
      π.rank ≤ 2 ∧ π.cutwidth ≤ 4 := by
  obtain ⟨π, hr, hw⟩ := p7p7_p6p8_mIso_rank0_width0_refutation
  obtain ⟨hdegG, hdegH⟩ := p7p7_p6p8_hasMaxDeg_two
  obtain ⟨π', hr', hw'⟩ := mIsoRefutation_to_isoRefutation hdegG hdegH π
  exact ⟨π', by omega, by omega⟩

/-- **Formal Disproof of Published TW '23 Corollary 38 (`tw23_e4_corollary38_formal_disproof`):**
For EVERY `k ≥ 3` (with `r = 3`), the disconnected 14-vertex graph pair
`(p7p7Graph, p6p8Graph) = (P_7 ⊔ P_7, P_6 ⊔ P_8)` satisfies the exact hypothesis of published
TW '23 Corollary 38 (`DuplicatorWinsRounds G H k 3 (emptyConfig 14 k)`), yet admits:
1. a **rank-`0`, cutwidth-`0`** Cutting Planes refutation of `MIso(G, H)` (satisfying
   `π.cutwidth ≤ k - 2` and `π.rank ≤ 3 / (k - 2)` for every `k ≥ 3`, contradicting Corollary 38),
   and
2. a **rank-`≤ 2`, cutwidth-`≤ 4`** Cutting Planes refutation of `Iso(G, H)` via repaired
   connectedness-free Lemma 10. -/
theorem tw23_e4_corollary38_formal_disproof :
    (∀ k : Nat, DuplicatorWinsRounds p7p7Graph p6p8Graph k 3 (emptyConfig 14 k)) ∧
    (∃ π : GeneralCPProof (IsMIsoAxiom p7p7Graph p6p8Graph),
      π.rank = 0 ∧ π.cutwidth = 0 ∧
      ∀ k : Nat, 3 ≤ k → π.cutwidth ≤ k - 2 ∧ π.rank ≤ 3 / (k - 2)) ∧
    (∃ π' : GeneralCPProof (IsIsoAxiom p7p7Graph p6p8Graph),
      π'.rank ≤ 2 ∧ π'.cutwidth ≤ 4) := by
  obtain ⟨π, hr, hw⟩ := p7p7_p6p8_mIso_rank0_width0_refutation
  exact ⟨p7p7_p6p8_duplicator_wins_3_rounds,
    ⟨π, hr, hw, fun k hk => ⟨by omega, by rw [hr]; exact Nat.zero_le _⟩⟩,
    p7p7_p6p8_iso_rank2_width4_refutation⟩

end PNP.TW23WLProtectionAndCFICPLowerTheorem
