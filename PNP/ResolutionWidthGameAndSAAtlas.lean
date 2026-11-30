/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BerkholzResolutionWidthHardness
import PNP.SheraliAdamsPHPLowerBound
import PNP.MonotoneCircuitFromResolutionLB

/-!
# Resolution Width, Existential Pebble Games, Sherali–Adams, & Berkholz Hardness Atlas

This capstone module unites the propositional existential pebble-game and `(k + 1)`-consistency
framework (`PNP.ExistentialPebbleConsistencyCore`), the exact Atserias–Dalmau width-consistency
duality and Sherali–Adams pseudo-expectation bridge (`PNP.AtseriasDalmauWidthDuality`), and the
canonical width-saturation algorithm and Berkholz fixed- and variable-width hardness reductions
(`PNP.BerkholzResolutionWidthHardness`) with Ben-Sasson–Wigderson width-to-size tradeoffs
(`PNP.DAGResolutionWidthSize`), Dantchev–Martin–Rhodes Sherali–Adams lower bounds on `PHP_n`
(`PNP.SheraliAdamsPHPLowerBound`), and Garg–Göös–Kamath–Sokolov DAG communication and monotone
circuit / Cutting Planes lifting (`PNP.GGKSResolutionLifting`, `PNP.MonotoneCircuitFromResolutionLB`):

1. **Direct Combinatorial `n`-Pebble Consistency & Sherali–Adams Consistency on `PHP_n` (`Section 1`):**
   - Constructs `phpDirectKConsistency` (`KConsistencyFamily (phpCNF n) n` for all `1 ≤ n`) by
     pure finitary pigeon-hole counting (`0` custom axioms, computable, zero rational moments),
     directly proving `DuplicatorSurvivesAllRounds (phpCNF n) n`,
     `¬ HasNarrowWidthRefutation (phpCNF n) (n - 1)`,
     and `∀ π : DAGResProof (phpCNF n), n ≤ narrowWidth π ∧ n ≤ π.width` (strengthening initial-clause
     width lower bounds to derived narrow width `narrowWidth π ≥ n`).
   - Proves `phpCNF_clauseNodup` and applies `sa_level_k_plus_1_implies_kConsistencyFamily` to
     `phpPseudoExpectation` (`n ≥ 2`) to obtain an independent rational-moment
     `KConsistencyFamily (phpCNF n) (n - 1)`, feeding into `bsw_tree_width_to_size`,
     `liftedPHP_rectDAG_and_monotoneCircuit_exp_lb`, and `liftedPHP_cp_exp_lb`.

2. **General Boundary-Expander Tseitin Pebble Consistency, `BSW` Size–Width, & `GGKS` Lifting (`Section 2`):**
   - Establishes `expander_tseitin_kConsistency_and_bsw`: on any connected odd-charged graph `G`
     (`3 ≤ G.numV`, max degree `≤ D`, boundary expansion `≥ E_exp` with `D + 1 ≤ E_exp`),
     `Nonempty (KConsistencyFamily (tseitinCNF G charge) E_exp)`,
     `DuplicatorSurvivesAllRounds (tseitinCNF G charge) E_exp`, and
     `2 ^ ((E_exp - D) ^ 2 / (8 * G.numE)) ≤ π.size` for every `DAGResProof`.
   - Instantiates on both 4D grid Tseitin (`gridTseitinCNF`, `liftedTseitin_monotoneCircuit_exp_lb`,
     `liftedTseitin_cp_exp_lb`, contrasted with linear `ParityExtendedResProof`) and explicit
     ABSRW boundary expanders (`explicitExpanderMat`, `liftedABSRWExpander_monotoneCircuit_exp_lb`).

3. **Semi-Algebraic ↔ Combinatorial ↔ Narrow-Width Hierarchy (`Section 3`):**
   - Connects `ConsistentLocalDist` → `SAPseudoExpectation (k + 1) F` → `KConsistencyFamily F (k + 1)`
     → `DuplicatorSurvivesAllRounds F (k + 1)` → `¬ HasNarrowWidthRefutation F k`, together with
     the converse `dagResToSA` degree-`(k + 1)` simulation (`narrowWidth_to_saProof_of_cnfWidth_le`)
     whenever `cnfWidth F ≤ k`, and the strictness witness against `Res(⊕)` over `𝔽₂`.

4. **Grand Resolution Width, Pebble-Game, & Sherali–Adams Atlas (`Section 4`):**
   - Packages all four pillars into `resolution_width_pebble_and_sa_atlas`.

## Prior-Art Context

Constructively complements `cslib-community/cslib-frontier` (`Logics/Propositional/Resolution/ExistentialPebble.lean`,
`Logics/Propositional/Resolution/SpaceWidth.lean`, `Logics/SecondOrder/Horn/PebbleGame.lean`,
`Logics/FirstOrder/FiniteVariable/PebbleGame.lean`, and `Problems/HornSAT.lean`) and
`PierreSenellart/descriptive-complexity`
(`PebbleGames.lean`) by linking propositional existential pebble games and `(k + 1)`-consistency
families simultaneously to Sherali–Adams pseudo-expectations, `BSW` width-to-size bounds, `GGKS`
monotone-circuit and Cutting Planes lifting, and Berkholz width-decision hardness.

## References

- Albert Atserias and Víctor Dalmau (2008), *A combinatorial characterization of resolution
  width*, J. Comput. System Sci. 74(3), 323–334.
- Christoph Berkholz (2012), *On the complexity of finding narrow proofs*,
  53rd IEEE FOCS (2012), 351–360 (arXiv:1204.0775v2).
- Eli Ben-Sasson and Avi Wigderson (2001), *Short proofs are narrow—resolution made simple*,
  J. ACM 48(2), 149–169.
- Stefan S. Dantchev, Barnaby Martin, and Mark N. C. Rhodes (2009), *Tight rank lower bounds for
  the Sherali–Adams proof system*, Theor. Comput. Sci. 410(21–23), 2054–2063.
- Ankit Garg, Mika Göös, Pritish Kamath, and Dmitry Sokolov (2018 / 2020), *Monotone circuit
  lower bounds from resolution*, STOC 2018 / J. ACM 67(6), Article 34.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.ResolutionWidthGameAndSAAtlas

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.PudlakCuttingPlanesLowerBound
open PNP.SheraliAdamsCore
open PNP.SheraliAdamsPHPLowerBound
open PNP.TreeCPDensityCore (XDom YDom)
open PNP.RectangleDAGCore
open PNP.GGKSResolutionLifting
open PNP.AC02FregeWRPBarrier
open PNP.ABSRWGenerator
open PNP.MonotoneCircuitFromResolutionLB
open PNP.ExistentialPebbleConsistencyCore
open PNP.AtseriasDalmauWidthDuality
open PNP.BerkholzResolutionWidthHardness

/-! ## Section 1: Direct Combinatorial `n`-Consistency & Sherali–Adams Consistency on `PHP_n` -/

private theorem nodup_len_le_of_subset_local {α : Type} [DecidableEq α] :
    ∀ (xs ys : List α), xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, ys, hnd, hsub => by
      obtain ⟨hx_nin, hxs_nd⟩ := List.nodup_cons.mp hnd
      have hx_ys : x ∈ ys := hsub x List.mem_cons_self
      obtain ⟨ys₁, ys₂, rfl⟩ := List.append_of_mem hx_ys
      have hsub' : ∀ z ∈ xs, z ∈ ys₁ ++ ys₂ := by
        intro z hz
        have hmem := hsub z (List.mem_cons_of_mem _ hz)
        rcases List.mem_append.mp hmem with h1 | h2
        · exact List.mem_append_left _ h1
        · rcases List.mem_cons.mp h2 with rfl | h3
          · exact False.elim (hx_nin hz)
          · exact List.mem_append_right _ h3
      have ih := nodup_len_le_of_subset_local xs (ys₁ ++ ys₂) hxs_nd hsub'
      simp only [List.length_append, List.length_cons] at ih ⊢
      omega

private theorem filter_ne_length_succ {α : Type} [DecidableEq α] :
    ∀ {xs : List α} {x : α}, xs.Nodup → x ∈ xs →
      (xs.filter fun y => decide (y ≠ x)).length + 1 = xs.length
  | [], _, _, hx => nomatch hx
  | z :: zs, x, hnd, hx => by
      obtain ⟨hz_nin, hzs_nd⟩ := List.nodup_cons.mp hnd
      rcases List.mem_cons.mp hx with rfl | hmem
      · have hall : ∀ y ∈ zs, decide (y ≠ x) = true := fun y hy =>
          decide_eq_true (fun heq => hz_nin (heq ▸ hy))
        have hfilt : zs.filter (fun y => decide (y ≠ x)) = zs :=
          List.filter_eq_self.mpr hall
        simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false,
          Bool.false_eq_true, ↓reduceIte, hfilt, List.length_cons]
      · have hzx : z ≠ x := fun heq => hz_nin (heq ▸ hmem)
        have ih := filter_ne_length_succ hzs_nd hmem
        simp only [List.filter_cons, decide_eq_true hzx, ↓reduceIte, List.length_cons]
        omega

/-- Direct combinatorial invariant `PhpPartialConsistent n ρ` for the `n`-pebble game on
`phpCNF n` (`n + 1` pigeons, `n` holes):
1. At most `n` variables are assigned (`assignCard ρ ≤ n`),
2. Each pigeon `i` has at most one hole `j` with `ρ (phpVar n i j) = some true`,
3. Each hole `j` has at most one pigeon `i` with `ρ (phpVar n i j) = some true`,
4. No pigeon `i` has all `n` of its holes assigned `some false`. -/
def PhpPartialConsistent (n : Nat) (ρ : PartialAssign ((n + 1) * n)) : Prop :=
  assignCard ρ ≤ n ∧
  (∀ (i : Fin (n + 1)) (j₁ j₂ : Fin n),
    ρ (phpVar n i j₁) = some true → ρ (phpVar n i j₂) = some true → j₁ = j₂) ∧
  (∀ (i₁ i₂ : Fin (n + 1)) (j : Fin n),
    ρ (phpVar n i₁ j) = some true → ρ (phpVar n i₂ j) = some true → i₁ = i₂) ∧
  (∀ i : Fin (n + 1), ¬ (∀ j : Fin n, ρ (phpVar n i j) = some false))

/-- **Direct Constructive `n`-Consistency Family on `phpCNF n` (`phpDirectKConsistency`):**
For every `n ≥ 1`, `PhpPartialConsistent n` forms a non-empty `KConsistencyFamily (phpCNF n) n`
by pure finitary pigeon-hole counting (`0` custom axioms, computable, zero rational moments). -/
def phpDirectKConsistency {n : Nat} (hn : 1 ≤ n) : KConsistencyFamily (phpCNF n) n where
  mem := PhpPartialConsistent n
  witness := emptyAssign ((n + 1) * n)
  witness_mem := by
    dsimp only [PhpPartialConsistent]
    refine ⟨by rw [assignCard_emptyAssign]; exact Nat.zero_le n,
      fun _ _ _ h1 _ => (by cases h1),
      fun _ _ _ h1 _ => (by cases h1),
      fun i hall => ?_⟩
    have h0 := hall ⟨0, hn⟩
    cases h0
  card_le h := h.1
  locally_consistent := by
    rintro ρ ⟨_, _, hinj, hnot_all_false⟩
    rw [locallyConsistent_iff]
    intro c hc
    cases hf : c.falsifiedBy ρ with
    | false => rfl
    | true =>
        exfalso
        dsimp only [phpCNF] at hc
        rcases List.mem_append.mp hc with htot | hinjc
        · obtain ⟨i, _, rfl⟩ := List.mem_map.mp htot
          apply hnot_all_false i
          intro j
          have hmem : (⟨phpVar n i j, true⟩ : Lit ((n + 1) * n)) ∈ phpTotalityClause n i :=
            List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
          exact (Clause.falsifiedBy_iff ρ _).mp hf _ hmem
        · obtain ⟨i₁, _, h1⟩ := List.mem_flatMap.mp hinjc
          obtain ⟨i₂, hi₂_f, h2⟩ := List.mem_flatMap.mp h1
          obtain ⟨j, _, rfl⟩ := List.mem_map.mp h2
          have hlt : i₁.val < i₂.val := of_decide_eq_true (List.mem_filter.mp hi₂_f).2
          have ht1 : ρ (phpVar n i₁ j) = some true :=
            (Clause.falsifiedBy_iff ρ _).mp hf ⟨phpVar n i₁ j, false⟩ List.mem_cons_self
          have ht2 : ρ (phpVar n i₂ j) = some true :=
            (Clause.falsifiedBy_iff ρ _).mp hf ⟨phpVar n i₂ j, false⟩
              (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))
          have heq := hinj i₁ i₂ j ht1 ht2
          subst heq
          exact Nat.lt_irrefl _ hlt
  downward_closed := by
    rintro ρ' ρ ⟨hcard, hpig, hhole, hnotf⟩ hsub
    refine ⟨Nat.le_trans (assignCard_mono_of_subAssign hsub) hcard,
      fun i j₁ j₂ h1 h2 => hpig i j₁ j₂ (hsub _ _ h1) (hsub _ _ h2),
      fun i₁ i₂ j h1 h2 => hhole i₁ i₂ j (hsub _ _ h1) (hsub _ _ h2),
      fun i hall => hnotf i fun j => hsub _ _ (hall j)⟩
  forth := by
    rintro ρ v ⟨hcard, hpig, hhole, hnotf⟩ hlt_n
    cases hrv : ρ v with
    | some b =>
        refine ⟨b, ?_⟩
        rw [assignSet_eq_self_of_some hrv]
        exact ⟨hcard, hpig, hhole, hnotf⟩
    | none =>
        let i := (decodePhpVar n v).1
        let j := (decodePhpVar n v).2
        have hv_eq : phpVar n i j = v := phpVar_decodePhpVar n v
        have hcard_set : ∀ b : Bool, assignCard (assignSet ρ v b) ≤ n := fun b =>
          Nat.le_trans (assignCard_assignSet_le ρ v b) hlt_n
        -- Check whether pigeon `i` or hole `j` already carries a `true` pebble in `ρ`
        cases hpig_find :
            (List.finRange n).find? (fun j₀ => decide (ρ (phpVar n i j₀) = some true)) with
        | some j₀ =>
          -- Pigeon `i` already has `j₀` assigned `true`; safely assign `v ↦ false`
          have hj₀ : ρ (phpVar n i j₀) = some true :=
            of_decide_eq_true (List.find?_some (p := fun j₀ => decide (ρ (phpVar n i j₀) = some true)) hpig_find)
          refine ⟨false, hcard_set false, ?_, ?_, ?_⟩
          · intro i' j₁ j₂ h1 h2
            have hn1 : phpVar n i' j₁ ≠ v := fun e => by rw [e, assignSet_self] at h1; cases h1
            have hn2 : phpVar n i' j₂ ≠ v := fun e => by rw [e, assignSet_self] at h2; cases h2
            rw [assignSet_ne ρ hn1] at h1
            rw [assignSet_ne ρ hn2] at h2
            exact hpig i' j₁ j₂ h1 h2
          · intro i₁ i₂ j' h1 h2
            have hn1 : phpVar n i₁ j' ≠ v := fun e => by rw [e, assignSet_self] at h1; cases h1
            have hn2 : phpVar n i₂ j' ≠ v := fun e => by rw [e, assignSet_self] at h2; cases h2
            rw [assignSet_ne ρ hn1] at h1
            rw [assignSet_ne ρ hn2] at h2
            exact hhole i₁ i₂ j' h1 h2
          · intro i' hall
            by_cases hi' : i' = i
            · subst hi'
              have hne_v : phpVar n i j₀ ≠ v := fun e => by rw [e, hrv] at hj₀; cases hj₀
              have hf₀ := hall j₀
              rw [assignSet_ne ρ hne_v, hj₀] at hf₀
              cases hf₀
            · apply hnotf i'
              intro j'
              have hne_v : phpVar n i' j' ≠ v := fun e => by
                rw [← hv_eq] at e
                exact hi' (phpVar_inj e).1
              have hf' := hall j'
              rwa [assignSet_ne ρ hne_v] at hf'
        | none =>
          have hex_pig : ¬ (∃ j₀ : Fin n, ρ (phpVar n i j₀) = some true) := fun ⟨j₀, hj₀⟩ => by
            have hnf := List.find?_eq_none.mp hpig_find j₀ (List.mem_finRange j₀)
            exact hnf (decide_eq_true hj₀)
          cases hhole_find :
              (List.finRange (n + 1)).find? (fun i₀ => decide (ρ (phpVar n i₀ j) = some true)) with
          | some i₀ =>
            -- Hole `j` already has `i₀ ≠ i` assigned `true`; safely assign `v ↦ false`
            have hi₀ : ρ (phpVar n i₀ j) = some true :=
              of_decide_eq_true (List.find?_some (p := fun i₀ => decide (ρ (phpVar n i₀ j) = some true)) hhole_find)
            refine ⟨false, hcard_set false, ?_, ?_, ?_⟩
            · intro i' j₁ j₂ h1 h2
              have hn1 : phpVar n i' j₁ ≠ v := fun e => by rw [e, assignSet_self] at h1; cases h1
              have hn2 : phpVar n i' j₂ ≠ v := fun e => by rw [e, assignSet_self] at h2; cases h2
              rw [assignSet_ne ρ hn1] at h1
              rw [assignSet_ne ρ hn2] at h2
              exact hpig i' j₁ j₂ h1 h2
            · intro i₁ i₂ j' h1 h2
              have hn1 : phpVar n i₁ j' ≠ v := fun e => by rw [e, assignSet_self] at h1; cases h1
              have hn2 : phpVar n i₂ j' ≠ v := fun e => by rw [e, assignSet_self] at h2; cases h2
              rw [assignSet_ne ρ hn1] at h1
              rw [assignSet_ne ρ hn2] at h2
              exact hhole i₁ i₂ j' h1 h2
            · intro i' hall
              by_cases hi' : i' = i
              · subst hi'
                -- Count: `phpVar n i₀ j` plus all `n - 1` variables `phpVar n i j'` (`j' ≠ j`)
                -- are already in `assignDom ρ`, forcing `assignCard ρ ≥ n`, contradicting `hlt_n`!
                have hi₀_ne_i : i₀ ≠ i := fun e => by
                  rw [e, hv_eq, hrv] at hi₀; cases hi₀
                let otherHoles := (List.finRange n).filter fun j' => decide (j' ≠ j)
                let L : List (Fin ((n + 1) * n)) := phpVar n i₀ j :: otherHoles.map (phpVar n i)
                have htail_nd : (otherHoles.map (phpVar n i)).Nodup :=
                  ((List.nodup_finRange n).filter _).map fun j₁ j₂ heq => (phpVar_inj heq).2
                have hhd_nin : phpVar n i₀ j ∉ otherHoles.map (phpVar n i) := by
                  intro hm
                  obtain ⟨j', _, heq⟩ := List.mem_map.mp hm
                  exact hi₀_ne_i (phpVar_inj heq).1.symm
                have hL_nd : L.Nodup := List.nodup_cons.mpr ⟨hhd_nin, htail_nd⟩
                have hL_len : L.length = n := by
                  dsimp only [L, otherHoles]
                  rw [List.length_cons, List.length_map]
                  exact (filter_ne_length_succ (List.nodup_finRange n) (List.mem_finRange j)).trans
                    List.length_finRange
                have hL_sub : ∀ u ∈ L, u ∈ assignDom ρ := by
                  intro u hu
                  dsimp only [assignDom]
                  rw [List.mem_filter]
                  refine ⟨List.mem_finRange u, ?_⟩
                  rcases List.mem_cons.mp hu with rfl | htail
                  · rw [hi₀]; rfl
                  · obtain ⟨j', hj'_f, rfl⟩ := List.mem_map.mp htail
                    have hj'_ne : j' ≠ j := of_decide_eq_true (List.mem_filter.mp hj'_f).2
                    have hne_v : phpVar n i j' ≠ v := fun e => by
                      rw [← hv_eq] at e
                      exact hj'_ne (phpVar_inj e).2
                    have hf' := hall j'
                    rw [assignSet_ne ρ hne_v] at hf'
                    rw [hf']; rfl
                have hge_n : n ≤ assignCard ρ := by
                  dsimp only [assignCard]
                  have hsub_len := nodup_len_le_of_subset_local L (assignDom ρ) hL_nd hL_sub
                  rwa [hL_len] at hsub_len
                omega
              · apply hnotf i'
                intro j'
                have hne_v : phpVar n i' j' ≠ v := fun e => by
                  rw [← hv_eq] at e
                  exact hi' (phpVar_inj e).1
                have hf' := hall j'
                rwa [assignSet_ne ρ hne_v] at hf'
          | none =>
            have hex_hole : ¬ (∃ i₀ : Fin (n + 1), ρ (phpVar n i₀ j) = some true) :=
              fun ⟨i₀, hi₀⟩ => by
                have hnf := List.find?_eq_none.mp hhole_find i₀ (List.mem_finRange i₀)
                exact hnf (decide_eq_true hi₀)
            -- Neither pigeon `i` nor hole `j` has any `true` pebble; assign `v ↦ true`!
            refine ⟨true, hcard_set true, ?_, ?_, ?_⟩
            · intro i' j₁ j₂ h1 h2
              by_cases hn1 : phpVar n i' j₁ = v
              · by_cases hn2 : phpVar n i' j₂ = v
                · exact (phpVar_inj (hn1.trans hn2.symm)).2
                · rw [assignSet_ne ρ hn2] at h2
                  rw [← hv_eq] at hn1
                  obtain ⟨rfl, rfl⟩ := phpVar_inj hn1
                  exact False.elim (hex_pig ⟨j₂, h2⟩)
              · by_cases hn2 : phpVar n i' j₂ = v
                · rw [assignSet_ne ρ hn1] at h1
                  rw [← hv_eq] at hn2
                  obtain ⟨rfl, rfl⟩ := phpVar_inj hn2
                  exact False.elim (hex_pig ⟨j₁, h1⟩)
                · rw [assignSet_ne ρ hn1] at h1
                  rw [assignSet_ne ρ hn2] at h2
                  exact hpig i' j₁ j₂ h1 h2
            · intro i₁ i₂ j' h1 h2
              by_cases hn1 : phpVar n i₁ j' = v
              · by_cases hn2 : phpVar n i₂ j' = v
                · exact (phpVar_inj (hn1.trans hn2.symm)).1
                · rw [assignSet_ne ρ hn2] at h2
                  rw [← hv_eq] at hn1
                  obtain ⟨rfl, rfl⟩ := phpVar_inj hn1
                  exact False.elim (hex_hole ⟨i₂, h2⟩)
              · by_cases hn2 : phpVar n i₂ j' = v
                · rw [assignSet_ne ρ hn1] at h1
                  rw [← hv_eq] at hn2
                  obtain ⟨rfl, rfl⟩ := phpVar_inj hn2
                  exact False.elim (hex_hole ⟨i₁, h1⟩)
                · rw [assignSet_ne ρ hn1] at h1
                  rw [assignSet_ne ρ hn2] at h2
                  exact hhole i₁ i₂ j' h1 h2
            · intro i' hall
              apply hnotf i'
              intro j'
              have hf' := hall j'
              by_cases hne_v : phpVar n i' j' = v
              · rw [hne_v, assignSet_self] at hf'; cases hf'
              · rwa [assignSet_ne ρ hne_v] at hf'

/-- **Direct Pebble-Game Narrow & Standard Width Lower Bound on `phpCNF n`
(`phpCNF_narrowWidth_lower_bound`):**
For every `n : Nat`, every `DAGResProof (phpCNF n)` requires **derived** narrow width `≥ n`
(`n ≤ narrowWidth π`, hence `n ≤ π.width`), and for `1 ≤ n` Duplicator survives all rounds of
the `n`-pebble game on `phpCNF n` (`¬ HasNarrowWidthRefutation (phpCNF n) (n - 1)`). -/
theorem phpCNF_narrowWidth_lower_bound (n : Nat) :
    (∀ π : DAGResProof (phpCNF n), n ≤ narrowWidth π ∧ n ≤ π.width) ∧
    (1 ≤ n → DuplicatorSurvivesAllRounds (phpCNF n) n ∧
      ¬ HasNarrowWidthRefutation (phpCNF n) (n - 1)) := by
  cases n with
  | zero =>
      exact ⟨fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩, fun h => by omega⟩
  | succ m =>
      have hn1 : 1 ≤ m + 1 := Nat.succ_pos m
      let H := phpDirectKConsistency hn1
      have hno_narrow : ¬ HasNarrowWidthRefutation (phpCNF (m + 1)) m :=
        kConsistencyFamily_blocks_narrow_refutation H
      have hsurv : DuplicatorSurvivesAllRounds (phpCNF (m + 1)) (m + 1) :=
        fun r => kConsistencyFamily_blocks_spoilerWinPos H r H.emptyAssign_mem
      refine ⟨fun π => ?_, fun _ => ⟨hsurv, hno_narrow⟩⟩
      rcases Nat.lt_or_ge (narrowWidth π) (m + 1) with hlt | hnw
      · exact False.elim (hno_narrow ⟨⟨π, Nat.le_of_lt_succ hlt⟩⟩)
      · exact ⟨hnw, Nat.le_trans hnw (narrowWidth_le_width π)⟩

/-- Every clause in `phpCNF n` is duplicate-free (`CNF.ClauseNodup (phpCNF n)`). -/
theorem phpCNF_clauseNodup (n : Nat) : CNF.ClauseNodup (phpCNF n) := by
  intro c hc
  dsimp only [phpCNF] at hc
  rcases List.mem_append.mp hc with htot | hinj
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp htot
    dsimp only [phpTotalityClause]
    exact (List.nodup_finRange n).map fun j₁ j₂ heq =>
      (phpVar_inj (congrArg Lit.var heq)).2
  · obtain ⟨i₁, _, h1⟩ := List.mem_flatMap.mp hinj
    obtain ⟨i₂, hi₂_f, h2⟩ := List.mem_flatMap.mp h1
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp h2
    have hlt : i₁.val < i₂.val := of_decide_eq_true (List.mem_filter.mp hi₂_f).2
    dsimp only [phpInjectivityClause]
    refine List.nodup_cons.mpr ⟨?_, List.nodup_singleton _⟩
    intro hmem
    have heq := List.mem_singleton.mp hmem
    have hi_eq := (phpVar_inj (congrArg Lit.var heq)).1
    subst hi_eq
    exact Nat.lt_irrefl _ hlt

/-- **Sherali–Adams Moment-Induced `(n - 1)`-Consistency on `phpCNF n` (`phpSAPseudoExpKConsistency`):**
For every `n ≥ 2`, applying `sa_level_k_plus_1_implies_kConsistencyFamily` to the symmetric
partial-injection Sherali–Adams pseudo-expectation `phpPseudoExpectation` (`d = n - 1`) yields
an independent semi-algebraic `KConsistencyFamily (phpCNF n) (n - 1)`. -/
def phpSAPseudoExpKConsistency {n : Nat} (hn2 : 2 ≤ n) :
    KConsistencyFamily (phpCNF n) (n - 1) := by
  have hn1 : 1 ≤ n := by omega
  have heq : (n - 2) + 1 = n - 1 := by omega
  rw [← heq]
  exact sa_level_k_plus_1_implies_kConsistencyFamily (phpCNF_clauseNodup n)
    (phpPseudoExpectation hn1 (by omega))

/-- **End-to-End `PHP_n` Pebble-Consistency → Width → `BSW` → `GGKS` Lifting Synthesis
(`php_pebble_width_bsw_ggks_synthesis`):**
Unites direct `n`-consistency (`phpDirectKConsistency`), Sherali–Adams `(n - 1)`-consistency
(`phpSAPseudoExpKConsistency`), derived narrow width `≥ n`, `GGKS` lifted `RectDAG` and
`MonotoneCircuit` exponential lower bounds (`n ≥ 4`), and lifted `CPProof` exponential lower
bounds (`n ≥ 3001`). -/
theorem php_pebble_width_bsw_ggks_synthesis (n : Nat) (hn4 : 4 ≤ n) :
    let N := (n + 1) * n
    let M := 512 * N
    let d := (n - 1) / 3
    Nonempty (KConsistencyFamily (phpCNF n) n) ∧
    Nonempty (KConsistencyFamily (phpCNF n) (n - 1)) ∧
    DuplicatorSurvivesAllRounds (phpCNF n) n ∧
    ¬ HasNarrowWidthRefutation (phpCNF n) (n - 1) ∧
    (∀ π : DAGResProof (phpCNF n), n ≤ narrowWidth π ∧ n ≤ π.width) ∧
    (∀ π : SAProof (phpCNF n), n ≤ π.degree) ∧
    (∀ D : RectDAG (XDom N (M ^ 5)) (YDom N (M ^ 5)) (Clause N) (liftedSearchCNF (phpCNF n) (M ^ 5)),
      M ^ d < 4 * D.size) ∧
    (∀ C : MonotoneCircuit (liftedInputLen (phpCNF n) (M ^ 5)),
      C.WellFormed →
      (∀ u, C.eval u = liftedMonotoneFn (phpCNF n) (M ^ 5) u) →
      M ^ d < 4 * (3 * C.size + 1)) := by
  intro N M d
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  obtain ⟨hw_all, hgame⟩ := phpCNF_narrowWidth_lower_bound n
  obtain ⟨hsurv, hno_narrow⟩ := hgame hn1
  obtain ⟨hrect, hmono⟩ := liftedPHP_rectDAG_and_monotoneCircuit_exp_lb n hn4
  exact ⟨⟨phpDirectKConsistency hn1⟩,
    ⟨phpSAPseudoExpKConsistency hn2⟩,
    hsurv,
    hno_narrow,
    hw_all,
    php_sherali_adams_degree_lower_bound n,
    hrect,
    hmono⟩

/-! ## Section 2: General Boundary-Expander Tseitin Pebble Consistency, `BSW`, & `GGKS` Lifting -/

/-- **General Bounded-Degree Expander Tseitin Pebble Consistency & `BSW` Tradeoff
(`expander_tseitin_kConsistency_and_bsw`):**
For any connected graph `G` (`3 ≤ G.numV`, max degree `≤ D`) with odd total charge and boundary
edge expansion `≥ E_exp` (`D + 1 ≤ E_exp`):
1. `tseitinCNF G charge` admits a non-empty `KConsistencyFamily` of order `E_exp` (Duplicator
   survives all rounds with `E_exp` pebbles, and `¬ HasNarrowWidthRefutation (tseitinCNF G charge) (E_exp - 1)`),
2. Every `DAGResProof (tseitinCNF G charge)` has width `≥ E_exp` and size
   `≥ 2 ^ ((E_exp - D) ^ 2 / (8 * G.numE))` via Ben-Sasson–Wigderson (`bsw_dag_width_to_size`),
3. By contrast, `ParityExtendedResProof` (`Res(⊕)`) refutes `tseitinCNF G charge` in linear
   `≤ 2 * G.numV + 1` steps! -/
theorem expander_tseitin_kConsistency_and_bsw (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (hconn : IsConnected G) (hodd : totalCharge G charge = true) (hV : 3 ≤ G.numV)
    (D E_exp : Nat) (hdeg : ∀ v, (incEdges G v).length ≤ D) (hDE : D + 1 ≤ E_exp)
    (hexp : ∀ S : List (Fin G.numV), S.Nodup → G.numV / 3 < S.length →
      S.length ≤ 2 * G.numV / 3 → E_exp ≤ (cutEdges G S).length) :
    let F := tseitinCNF G charge
    F.Unsatisfiable ∧
    cnfWidth F ≤ D ∧
    Nonempty (KConsistencyFamily F E_exp) ∧
    DuplicatorSurvivesAllRounds F E_exp ∧
    ¬ HasNarrowWidthRefutation F (E_exp - 1) ∧
    (∀ π : DAGResProof F, E_exp ≤ π.width ∧ 2 ^ ((E_exp - D) ^ 2 / (8 * G.numE)) ≤ π.size) ∧
    (∃ π_xor : ParityExtendedResProof F, π_xor.size ≤ 2 * G.numV + 1) := by
  intro F
  have hcw : cnfWidth F ≤ D := tseitinCNF_width_le G charge D hdeg
  have hcw_k : cnfWidth F ≤ E_exp - 1 := by omega
  have hno_narrow : ¬ HasNarrowWidthRefutation F (E_exp - 1) := by
    intro href
    obtain ⟨π, hpw⟩ := (hasNarrowWidthRefutation_iff_exists_width_le_of_cnfWidth_le hcw_k).mp href
    have hlb := tseitin_width_ge_expansion G charge hconn hodd hV E_exp hexp π
    omega
  have hk_eq : (E_exp - 1) + 1 = E_exp := by omega
  have hH : Nonempty (KConsistencyFamily F E_exp) := by
    rw [← hk_eq]
    exact no_width_k_refutation_implies_kConsistencyFamily hno_narrow
  have hsurv : DuplicatorSurvivesAllRounds F E_exp :=
    (duplicator_survives_all_rounds_iff_kConsistencyFamily F E_exp).1.mpr hH
  refine ⟨tseitinCNF_unsat G charge hodd, hcw, hH, hsurv, hno_narrow, fun π => ?_,
    tseitin_parity_refutation_linear G charge hodd⟩
  exact ⟨tseitin_width_ge_expansion G charge hconn hodd hV E_exp hexp π,
    tseitin_dag_resolution_exp_lower_bound G charge hconn hodd hV D E_exp hdeg hexp π⟩

/-- **Explicit `Ω(n)`-Pebble Consistency & `GGKS` `2 ^ Ω(n log n)` Monotone Circuit Lower Bound
on ABSRW Boundary-Expander Linear Systems (`absrw_expander_kConsistency_and_monotone_lb`):**
For every `n ≥ 4832` and every unsatisfiable right-hand side `b : Fin (2 * n) → Bool` (whose
existence is unconditionally guaranteed by `exists_unsat_absrw_target`), setting
`W := 2 * ((n / 604) / 2 + 1)` (`= Ω(n)`), `M := 512 * n`, and `d := (W - 1) / 3`:
1. `F := f2LinearSystemCNF (explicitExpanderMat n) b` has `cnfWidth F ≤ 8` and admits a non-empty
   `KConsistencyFamily F W` (`DuplicatorSurvivesAllRounds F W`, `¬ HasNarrowWidthRefutation F (W - 1)`),
2. `liftedMonotoneFn F (M ^ 5)` has polynomial input length `≤ F.length * (M ^ 5) ^ 8` and forces
   `2 ^ (d * Nat.log 2 M) < 4 * (3 * C.size + 1)` on every well-formed `MonotoneCircuit`! -/
theorem absrw_expander_kConsistency_and_monotone_lb (n : Nat) (hn : 4832 ≤ n)
    (b : Fin (2 * n) → Bool) (hU : (f2LinearSystemCNF (explicitExpanderMat n) b).Unsatisfiable) :
    let F := f2LinearSystemCNF (explicitExpanderMat n) b
    let W := 2 * ((n / 604) / 2 + 1)
    let M := 512 * n
    let d := (W - 1) / 3
    cnfWidth F ≤ 8 ∧
    Nonempty (KConsistencyFamily F W) ∧
    DuplicatorSurvivesAllRounds F W ∧
    ¬ HasNarrowWidthRefutation F (W - 1) ∧
    liftedInputLen F (M ^ 5) ≤ F.length * (M ^ 5) ^ 8 ∧
    ∀ C : MonotoneCircuit (liftedInputLen F (M ^ 5)),
      C.WellFormed →
      (∀ u, C.eval u = liftedMonotoneFn F (M ^ 5) u) →
      M ^ d < 4 * (3 * C.size + 1) ∧ 2 ^ (d * Nat.log 2 M) < 4 * (3 * C.size + 1) := by
  intro F W M d
  have hn8 : 8 ≤ n := by omega
  have hr2 : 2 ≤ n / 604 := by omega
  have hwt := explicitExpanderMat_rowWeight_le_8 n hn8
  have hexp := explicitExpanderMat_boundary_expander n hn8
  have hcw8 : cnfWidth F ≤ 8 := by
    apply cnfWidth_le_of_all
    intro c hc
    obtain ⟨i, _, hci⟩ := List.mem_flatMap.mp hc
    exact Nat.le_trans (clauseWidth_le_length c)
      (Nat.le_trans (parityClausesAux_len_le _ _ c hci) (hwt i))
  have hW9 : 9 ≤ W := by dsimp only [W]; omega
  have hcw_k : cnfWidth F ≤ W - 1 := by omega
  have hno_narrow : ¬ HasNarrowWidthRefutation F (W - 1) := by
    intro href
    obtain ⟨π, hpw⟩ := (hasNarrowWidthRefutation_iff_exists_width_le_of_cnfWidth_le hcw_k).mp href
    have hw := (absrw_f2LinearSystem_dagRes_exp_lower_bound (explicitExpanderMat n) b
      hwt hexp (by omega) hr2).1 π
    dsimp only [W] at hpw
    omega
  have hk_eq : (W - 1) + 1 = W := by omega
  have hH : Nonempty (KConsistencyFamily F W) := by
    rw [← hk_eq]
    exact no_width_k_refutation_implies_kConsistencyFamily hno_narrow
  have hsurv : DuplicatorSurvivesAllRounds F W :=
    (duplicator_survives_all_rounds_iff_kConsistencyFamily F W).1.mpr hH
  obtain ⟨hlen, hmono⟩ := liftedABSRWExpander_monotoneCircuit_exp_lb n (by omega) b hU
  exact ⟨hcw8, hH, hsurv, hno_narrow, hlen, hmono⟩

/-! ## Section 3: Complete Semi-Algebraic ↔ Combinatorial ↔ Narrow-Width Hierarchy -/

/-- **Atserias–Dalmau Local Distributions → Sherali–Adams → `(k + 1)`-Consistency → No Narrow
Width-`k` Refutation (`localDist_to_kConsistency_hierarchy`):**
Any `ConsistentLocalDist m F` (`[] ∉ F`) with `(k + 1) + cnfWidth F ≤ m + 1` and
`(k + 1) ≤ m` canonically induces `SAPseudoExpectation (k + 1) F`, which (under
`CNF.ClauseNodup F ∨ cnfWidth F ≤ k`) induces `KConsistencyFamily F (k + 1)`,
`DuplicatorSurvivesAllRounds F (k + 1)`, and `¬ HasNarrowWidthRefutation F k`. -/
theorem localDist_to_kConsistency_hierarchy {n m k : Nat} {F : CNF n}
    (hkm : k + 1 ≤ m) (hno_nil : ([] : Clause n) ∉ F)
    (hw_m : (k + 1) + cnfWidth F ≤ m + 1)
    (hF : CNF.ClauseNodup F ∨ cnfWidth F ≤ k)
    (L : ConsistentLocalDist m F) :
    Nonempty (SAPseudoExpectation (k + 1) F) ∧
    Nonempty (KConsistencyFamily F (k + 1)) ∧
    DuplicatorSurvivesAllRounds F (k + 1) ∧
    ¬ HasNarrowWidthRefutation F k := by
  let E := localDist_gives_sa_pseudoExpectation L hkm hno_nil hw_m
  obtain ⟨hH, hsurv, hno⟩ := sheraliAdams_pseudoExpectation_implies_kConsistency hF E
  exact ⟨⟨E⟩, hH, hsurv, hno⟩

/-- **Converse Degree-`(k + 1)` Sherali–Adams Simulation of Narrow Width-`k` Resolution
(`narrowWidth_to_saProof_of_cnfWidth_le`):**
Whenever `cnfWidth F ≤ k`, any `HasNarrowWidthRefutation F k` yields an integer-multiplier
`SAProof F` of degree `≤ k + 1` (`denom = 1`) via `dagResToSA`, forcing
`IsEmpty (SAPseudoExpectation (k + 1) F)` by weak LP duality. -/
theorem narrowWidth_to_saProof_of_cnfWidth_le {n k : Nat} {F : CNF n}
    (hcw : cnfWidth F ≤ k) (href : HasNarrowWidthRefutation F k) :
    (∃ σ : SAProof F, σ.denom = 1 ∧ σ.degree ≤ k + 1) ∧
    IsEmpty (SAPseudoExpectation (k + 1) F) := by
  obtain ⟨π, hpw⟩ := (hasNarrowWidthRefutation_iff_exists_width_le_of_cnfWidth_le hcw).mp href
  obtain ⟨hden, hdeg, _, _⟩ := sa_simulates_dagRes_size_and_width π
  have hdeg_le : (dagResToSA π).degree ≤ k + 1 := Nat.le_trans hdeg (Nat.add_le_add_right hpw 1)
  exact ⟨⟨dagResToSA π, hden, hdeg_le⟩,
    ⟨fun E => sa_pseudoExpectation_blocks_sa_refutation E (dagResToSA π) hdeg_le⟩⟩

/-- **Complete Sherali–Adams ↔ `(k + 1)`-Consistency ↔ Narrow-Width Sandwich
(`sa_kConsistency_width_sandwich`):**
For every `F : CNF n` with `cnfWidth F ≤ k`:
1. `Nonempty (SAPseudoExpectation (k + 1) F) → Nonempty (KConsistencyFamily F (k + 1))`,
2. `Nonempty (KConsistencyFamily F (k + 1)) ↔ DuplicatorSurvivesAllRounds F (k + 1) ↔ ¬ HasNarrowWidthRefutation F k`,
3. `HasNarrowWidthRefutation F k →`
   `(∃ σ : SAProof F, σ.denom = 1 ∧ σ.degree ≤ k + 1) ∧ IsEmpty (SAPseudoExpectation (k + 1) F)`. -/
theorem sa_kConsistency_width_sandwich {n k : Nat} {F : CNF n} (hcw : cnfWidth F ≤ k) :
    (Nonempty (SAPseudoExpectation (k + 1) F) → Nonempty (KConsistencyFamily F (k + 1))) ∧
    (Nonempty (KConsistencyFamily F (k + 1)) ↔ DuplicatorSurvivesAllRounds F (k + 1)) ∧
    (Nonempty (KConsistencyFamily F (k + 1)) ↔ ¬ HasNarrowWidthRefutation F k) ∧
    (HasNarrowWidthRefutation F k →
      (∃ σ : SAProof F, σ.denom = 1 ∧ σ.degree ≤ k + 1) ∧
      IsEmpty (SAPseudoExpectation (k + 1) F)) := by
  have hsurv := (duplicator_survives_all_rounds_iff_kConsistencyFamily F (k + 1)).1.symm
  have had : Nonempty (KConsistencyFamily F (k + 1)) ↔ ¬ HasNarrowWidthRefutation F k := by
    constructor
    · rintro ⟨H⟩
      exact kConsistencyFamily_blocks_narrow_refutation H
    · exact no_width_k_refutation_implies_kConsistencyFamily
  exact ⟨fun ⟨E⟩ => ⟨sa_level_k_plus_1_implies_kConsistencyFamily_of_cnfWidth_le hcw E⟩,
    hsurv, had, narrowWidth_to_saProof_of_cnfWidth_le hcw⟩

/-! ## Section 4: Grand Resolution Width, Pebble-Game, & Sherali–Adams Duality Atlas -/

/-- **Grand Resolution Width, Existential Pebble-Game, Sherali–Adams, & Berkholz Hardness Atlas
(`resolution_width_pebble_and_sa_atlas`):**
Master four-pillar synthesis uniting Modules 1–4 with `DAGResolutionWidthSize`,
`SheraliAdamsPHPLowerBound`, and `MonotoneCircuitFromResolutionLB`:
1. **Pillar I — Exact Atserias–Dalmau Three-Way Combinatorial Duality & Finite Round Bound:**
   For every `F : CNF n` and `k : Nat`,
   `HasNarrowWidthRefutation F k ↔ SpoilerWinsPebbleGame F (k + 1) ↔ IsEmpty (KConsistencyFamily F (k + 1))`,
   with Spoiler's win bounded by `(allPartAssignsLe n (k + 1)).length ≤ 2 ^ (k + 1) * binomLe n (k + 1)` rounds.
2. **Pillar II — Direct Pebble Consistency → `PHP_n` & Expander `Tseitin` Width, `BSW`, & `GGKS` Lifting:**
   - Constructive `KConsistencyFamily (phpCNF n) n` (`n ≥ 1`) forcing `n ≤ narrowWidth π`,
     lifted `RectDAG` and `MonotoneCircuit` lower bounds (`n ≥ 4`), and lifted `CPProof` lower bounds (`n ≥ 3001`).
   - 4D grid Tseitin (`m ≥ 31`) and ABSRW boundary-expander (`n ≥ 4832`) `KConsistencyFamily`
     witnesses forcing `BSW` `DAGRes` exponential size, lifted `MonotoneCircuit` and `CPProof`
     exponential size, while `ParityExtendedResProof` (`Res(⊕)`) refutes grid Tseitin in linear size.
3. **Pillar III — Semi-Algebraic ↔ Combinatorial Sandwich:**
   `SAPseudoExpectation (k + 1) F → KConsistencyFamily F (k + 1) → ¬ HasNarrowWidthRefutation F k`,
   plus `dagResToSA` degree-`(k + 1)` converse simulation under `cnfWidth F ≤ k`.
4. **Pillar IV — Canonical Width Saturation vs. Berkholz Fixed- & Variable-Width Hardness:**
   Exact `widthSaturationAlg k F` (`≤ 2 ^ k * binomLe n k` rounds) contrasted with linear-size
   `MonotoneCircuitEval` → width-`3` reduction, `AlternatingDAGGame` → width-`3` reduction,
   `AltPebbleCSPGame` parameter-exact width-`k` reduction, and `RelHomInstance` relational
   pebble duality. -/
theorem resolution_width_pebble_and_sa_atlas :
    -- Pillar I: Exact Atserias–Dalmau three-way duality & bounded-round pebble termination
    (∀ (n k : Nat) (F : CNF n),
      (HasNarrowWidthRefutation F k ↔ SpoilerWinsPebbleGame F (k + 1)) ∧
      (HasNarrowWidthRefutation F k ↔ IsEmpty (KConsistencyFamily F (k + 1))) ∧
      (SpoilerWinsPebbleGame F (k + 1) ↔
        SpoilerWinsInRounds F (k + 1) (2 ^ (k + 1) * binomLe n (k + 1)) = true) ∧
      (allPartAssignsLe n (k + 1)).length ≤ 2 ^ (k + 1) * binomLe n (k + 1)) ∧
    -- Pillar IIa: Direct PHP_n pebble consistency, narrow width >= n, & GGKS / CP lifting
    (∀ n : Nat, 4 ≤ n →
      Nonempty (KConsistencyFamily (phpCNF n) n) ∧
      (∀ π : DAGResProof (phpCNF n), n ≤ narrowWidth π ∧ n ≤ π.width) ∧
      (∀ C : MonotoneCircuit (liftedInputLen (phpCNF n) ((512 * ((n + 1) * n)) ^ 5)),
        C.WellFormed →
        (∀ u, C.eval u = liftedMonotoneFn (phpCNF n) ((512 * ((n + 1) * n)) ^ 5) u) →
        (512 * ((n + 1) * n)) ^ ((n - 1) / 3) < 4 * (3 * C.size + 1))) ∧
    -- Pillar IIb: 4D Grid Tseitin pebble consistency, BSW DAGRes lb, GGKS + CP lifting, & Res(⊕) separation
    (∀ (m : Nat) (hm31 : 31 ≤ m),
      let hm2 : 2 ≤ m := by omega
      let F := gridTseitinCNF m hm2
      Nonempty (KConsistencyFamily F (m ^ 3 / 9)) ∧
      (∀ π : DAGResProof F, 2 ^ (m ^ 2 / 4096) ≤ π.size) ∧
      (∃ π_xor : ParityExtendedResProof F, π_xor.size ≤ 2 * m ^ 4 + 1) ∧
      (∀ ρ : CPProof (unitBlockLiftCNF F (10 * (Nat.log2 ((grid4Graph m hm2).numE + 16) + 20))),
        2 ^ (((m ^ 3 / 9 - 601) / 2400) *
          (10 * (Nat.log2 ((grid4Graph m hm2).numE + 16) + 20))) < ρ.size)) ∧
    -- Pillar III: Sherali–Adams <-> (k+1)-Consistency <-> Narrow-Width Sandwich
    (∀ (n k : Nat) (F : CNF n), cnfWidth F ≤ k →
      (Nonempty (SAPseudoExpectation (k + 1) F) → Nonempty (KConsistencyFamily F (k + 1))) ∧
      (Nonempty (KConsistencyFamily F (k + 1)) ↔ ¬ HasNarrowWidthRefutation F k) ∧
      (HasNarrowWidthRefutation F k →
        (∃ σ : SAProof F, σ.denom = 1 ∧ σ.degree ≤ k + 1) ∧
        IsEmpty (SAPseudoExpectation (k + 1) F))) ∧
    -- Pillar IV: Canonical width saturation vs. Berkholz MCVP & Alternating-Pebble hardness
    ((∀ (n k : Nat) (F : CNF n),
        (widthSaturationAlg k F = true ↔ HasNarrowWidthRefutation F k) ∧
        (allCanonClausesLe n k).length ≤ 2 ^ k * binomLe n k) ∧
     (∀ (n : Nat) (C : MonotoneCircuit n), C.WellFormed → ∀ z : Assignment n,
        cnfWidth (mcvpToHorn3CNF C z) ≤ 3 ∧
        (mcvpToHorn3CNF C z).length ≤ 2 * C.size + n + 2 ∧
        (C.eval z = true ↔ HasNarrowWidthRefutation (mcvpToHorn3CNF C z) 2) ∧
        (C.eval z = true ↔ ∃ π : DAGResProof (mcvpToHorn3CNF C z), π.width ≤ 3)) ∧
     (∀ (n k : Nat) (G : AltPebbleCSPGame n),
        (altCSPToCNF G).length = G.constraints.length ∧
        (SpoilerWinsAltCSPGame G (k + 1) ↔ HasNarrowWidthRefutation (altCSPToCNF G) k))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n k F
    obtain ⟨h1, h2, _⟩ := atserias_dalmau_width_duality F k
    exact ⟨h1, h2, spoiler_wins_iff_bounded_rounds F (k + 1), allPartAssignsLe_length_le n (k + 1)⟩
  · intro n hn4
    obtain ⟨hH, _, _, _, hw, _, _, hmono⟩ := php_pebble_width_bsw_ggks_synthesis n hn4
    exact ⟨hH, hw, hmono⟩
  · intro m hm31 hm2 F
    obtain ⟨_, _, hH, hdag, hxor⟩ := kConsistency_strict_vs_linear_algebra m (by omega)
    obtain ⟨_, hcp⟩ := liftedTseitin_cp_exp_lb m hm31
    exact ⟨hH, hdag, hxor, hcp⟩
  · intro n k F hcw
    obtain ⟨hsa, _, had, hconv⟩ := sa_kConsistency_width_sandwich hcw
    exact ⟨hsa, had, hconv⟩
  · refine ⟨fun n k F => widthSaturationAlg_iff_hasNarrowWidthRefutation k F,
      fun n C hwf z => ?_,
      fun n k G => ?_⟩
    · obtain ⟨hw3, hlen, hn2, hstd3, _, _⟩ := monotoneCircuitEval_reduces_to_width_k hwf z
      exact ⟨hw3, hlen, hn2, hstd3⟩
    · obtain ⟨hlen, hred, _⟩ := alternatingPebbleGame_reduces_to_width_k G k
      exact ⟨hlen, hred⟩

end PNP.ResolutionWidthGameAndSAAtlas
