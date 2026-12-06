/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Lutz97Delta2MeasureAndLownessCore
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lutz (1997) Main Theorems: `Δ_2^P`-Lowness, Extended Lowness, and Resource-Bounded Measure

This module proves the core lowness, extended-lowness, resource-bounded measure-zero, and
`E`/`E^{SAT}` diagonalization theorems for Jack H. Lutz, *"Observations on Measure and Lowness
for Δ₂^P"*, *Theory of Computing Systems* **30**(4):429–442, 1997 (`doi:10.1007/s002240000060`;
preliminary version in *13th STACS '96*, LNCS 1046, pp. 87–97, 1996,
`doi:10.1007/3-540-60922-9_8`):

1. **Section 1 — Oracle Substitution, Hierarchy Closure, and `satOracle` Completeness:**
   - Soundness of syntactic oracle substitution `evalProg_substOracle`, transitivity `P^{P^B} ⊆ P^B`,
     oracle monotonicity `inP_joinOracle_left`/`inP_joinOracle_right`, `inP_emptyOracle_subset`,
     polynomial precomposition `inSigmaP_comp_poly`, `inPiP_subset_inSigmaP_succ`,
     `satOracle_inNP`, `inNP_reduces_to_satOracle`, `inDelta2P_emptyOracle_iff_inP_satOracle`,
     and `inSigmaP_two_emptyOracle_iff_inNP_satOracle`.
2. **Section 2 — Lowness & Extended Lowness Collapse (`Low(NP)`, `Low(Δ_2^P)`, `EL_2`, `EL_3`):**
   - `inNP_inter_inCoNP_iff_lowNP` (`NP ∩ co-NP = Low(NP)`), `lowNP_subset_lowDelta2P`,
     `lowDelta2P_subset_lowSigma2P`, `lowDelta2P_subset_el2Delta`, `el2Delta_subset_el2`,
     `lutz97_low_chain`, `inEL_mono`, `inEL2_inter_inNP_iff_L2`,
     `tally_subset_censusSparse`, `sparse_inter_inNP_subset_censusSparse`,
     `lutz97_census_sparse_subset_el2`, `lutz97_tally_subset_el2`,
     `lutz97_sparse_inter_inNP_subset_L2`, `lutz97_sparse_subset_ppoly`,
     `lutz97_ppoly_subset_el3`, and `lutz97_sparse_subset_el3`.
3. **Section 3 — Resource-Bounded Measure-Zero Theorems and `E`/`E^{SAT}` Diagonalization:**
   - `lutz97_sparse_has_p_measure_zero`, `lutz97_tally_has_p_measure_zero`,
     `lutz97_p_has_p_measure_zero`, `lutz97_delta2p_has_delta2p_measure_zero`,
     `lutz97_plinear_has_p_measure_zero`, `lutz97_plog_has_p_measure_zero`,
     `lutz97_ppoly_bound_has_p2_measure_zero`, `lutz97_ppoly_has_e_measure_zero`,
     greedy diagonalization `lutz97_e_not_p_measure_zero` (`μ_p(E) ≠ 0`) and
     `lutz97_esat_not_delta2_measure_zero` (`μ_{Δ_2^P}(E^{SAT}) ≠ 0`),
     `lutz97_prandom_consequences`, and `lutz97_p_measure_np_nonzero_consequences`.
-/

set_option autoImplicit false

namespace PNP.Lutz97

/-! ## Section 1: Oracle Substitution, Hierarchy Closure, and `satOracle` Completeness -/

/-- Soundness and multiplicative budget bound for `substOracle`: if `Q` computes oracle `A`
relative to `B` on all words of length `< M` within budget `K`, then `substOracle Q P`
simulates `P^A` relative to `B` within budget `g * (K + 2)`. -/
theorem evalProg_substOracle {A B : Oracle} {Q : LutzProg} {M K : ℕ}
    (hQ : ∀ q : Word, q.length < M →
      ∃ r, evalProg (totalOracle B) K Q (.word q) = some (.done (.bool (A q)), r)) :
    ∀ (g : ℕ) (P : LutzProg) (v out : LutzVal) (r : ℕ),
      valSize v + g ≤ M →
      evalProg (totalOracle A) g P v = some (.done out, r) →
      ∃ r', r * (K + 2) ≤ r' ∧
        evalProg (totalOracle B) (g * (K + 2)) (substOracle Q P) v = some (.done out, r') :=
  fun g => (aux g).1
where
  aux : ∀ g : ℕ,
      (∀ P v out r, valSize v + g ≤ M →
        evalProg (totalOracle A) g P v = some (.done out, r) →
        ∃ r', r * (K + 2) ≤ r' ∧
          evalProg (totalOracle B) (g * (K + 2)) (substOracle Q P) v = some (.done out, r')) ∧
      (∀ n S v out r, valSize v + g ≤ M →
        evalIter (totalOracle A) g n S v = some (.done out, r) →
        ∃ r', r * (K + 2) ≤ r' ∧
          evalIter (totalOracle B) (g * (K + 2)) n (substOracle Q S) v = some (.done out, r')) := by
    intro g
    induction g using Nat.strong_induction_on with
    | h g ih =>
      constructor
      · intro P v out r hM he
        cases g with
        | zero => simp [evalProg] at he
        | succ g₀ =>
          have hgmul : (g₀ + 1) * (K + 2) = (g₀ * (K + 2) + (K + 1)) + 1 := by ring
          cases P with
          | id =>
            simp only [evalProg, Option.some.injEq, Prod.mk.injEq, EvalRes.done.injEq] at he
            rcases he with ⟨rfl, rfl⟩
            exact ⟨g₀ * (K + 2) + (K + 1), by omega, by rw [hgmul]; simp [substOracle, evalProg]⟩
          | constVal c =>
            simp only [evalProg] at he; split_ifs at he with hle
            simp only [Option.some.injEq, Prod.mk.injEq, EvalRes.done.injEq] at he
            rcases he with ⟨rfl, rfl⟩
            have hle' : valSize c ≤ g₀ * (K + 2) + (K + 1) := by nlinarith
            refine ⟨g₀ * (K + 2) + (K + 1) - valSize c, ?_,
              by rw [hgmul]; simp [substOracle, evalProg, hle']⟩
            rcases Nat.exists_eq_add_of_le hle with ⟨d, hd⟩
            have hsub : g₀ - valSize c = d := by omega
            have hadd : d * (K + 2) + valSize c ≤ g₀ * (K + 2) + (K + 1) := by rw [hd]; nlinarith
            rw [hsub]; omega
          | prim op =>
            simp only [evalProg] at he; split_ifs at he with hle
            simp only [Option.some.injEq, Prod.mk.injEq, EvalRes.done.injEq] at he
            rcases he with ⟨rfl, rfl⟩
            have hle' : valSize (evalPrim op v) ≤ g₀ * (K + 2) + (K + 1) := by nlinarith
            refine ⟨g₀ * (K + 2) + (K + 1) - valSize (evalPrim op v), ?_,
              by rw [hgmul]; simp [substOracle, evalProg, hle']⟩
            rcases Nat.exists_eq_add_of_le hle with ⟨d, hd⟩
            have hsub : g₀ - valSize (evalPrim op v) = d := by omega
            have hadd : d * (K + 2) + valSize (evalPrim op v) ≤ g₀ * (K + 2) + (K + 1) := by
              rw [hd]; nlinarith
            rw [hsub]; omega
          | query =>
            cases v with
            | word q0 =>
              simp only [evalProg, totalOracle, Option.some.injEq, Prod.mk.injEq,
                EvalRes.done.injEq] at he
              rcases he with ⟨rfl, rfl⟩
              simp only [valSize] at hM
              obtain ⟨rq, hqrun⟩ := hQ q0 (by omega)
              have hle : K ≤ (g₀ + 1) * (K + 2) := by nlinarith
              have hadd : g₀ * (K + 2) + K ≤ (g₀ + 1) * (K + 2) := by nlinarith
              refine ⟨rq + ((g₀ + 1) * (K + 2) - K), by omega, evalProg_mono hle hqrun⟩
            | _ => simp [evalProg] at he
          | simTable =>
            simp only [evalProg] at he
            cases hd : decodeSimArgs v with
            | none => simp [hd] at he
            | some t =>
              rcases t with ⟨code, tbl, av, bud⟩; simp only [hd] at he
              split_ifs at he with hle
              simp only [Option.some.injEq, Prod.mk.injEq, EvalRes.done.injEq] at he
              rcases he with ⟨rfl, rfl⟩
              have hle' : bud + 4 ≤ g₀ * (K + 2) + (K + 1) := by nlinarith
              refine ⟨g₀ * (K + 2) + (K + 1) - (bud + 4), ?_,
                by rw [hgmul]; simp [substOracle, evalProg, hd, hle']⟩
              rcases Nat.exists_eq_add_of_le hle with ⟨d, hd2⟩
              have hsub : g₀ - (bud + 4) = d := by omega
              have hadd : d * (K + 2) + (bud + 4) ≤ g₀ * (K + 2) + (K + 1) := by rw [hd2]; nlinarith
              rw [hsub]; omega
          | comp P₁ P₂ =>
            simp only [evalProg] at he
            cases h1 : evalProg (totalOracle A) g₀ P₁ v with
            | none => simp [h1] at he
            | some p1 =>
              rcases p1 with ⟨r1, g1⟩; simp only [h1] at he; have hg1 := evalProg_rem_lt h1
              cases r1 with
              | need q0 => exact absurd h1 (evalProg_total_no_need A g₀ P₁ v q0 g1)
              | done w =>
                dsimp only at he
                have hs1 := evalProg_done_size_le h1
                have hm : min g1 g₀ = g1 := by omega
                rw [hm] at he
                obtain ⟨r1', hr1', h1'⟩ := (ih g₀ (by omega)).1 P₁ v w g1 (by omega) h1
                obtain ⟨r2', hr2', h2'⟩ := (ih g1 (by omega)).1 P₂ w out r (by omega) he
                have h1s := evalProg_shift (K + 1) h1'
                have h1rem := evalProg_rem_lt h1s
                have hmin' : min (r1' + (K + 1)) (g₀ * (K + 2) + (K + 1)) = r1' + (K + 1) := by
                  omega
                have h2s := evalProg_mono (g₂ := r1' + (K + 1)) (by omega) h2'
                refine ⟨r2' + (r1' + (K + 1) - g1 * (K + 2)), by omega, ?_⟩
                rw [hgmul]; simp only [substOracle, evalProg, h1s, hmin', h2s]
          | mkPair P₁ P₂ =>
            simp only [evalProg] at he
            cases h1 : evalProg (totalOracle A) g₀ P₁ v with
            | none => simp [h1] at he
            | some p1 =>
              rcases p1 with ⟨r1, g1⟩; simp only [h1] at he; have hg1 := evalProg_rem_lt h1
              cases r1 with
              | need q0 => exact absurd h1 (evalProg_total_no_need A g₀ P₁ v q0 g1)
              | done a =>
                dsimp only at he
                have hm : min g1 g₀ = g1 := by omega
                rw [hm] at he
                cases h2 : evalProg (totalOracle A) g1 P₂ v with
                | none => simp [h2] at he
                | some p2 =>
                  rcases p2 with ⟨r2, g2⟩; simp only [h2] at he; have hg2 := evalProg_rem_lt h2
                  cases r2 with
                  | need q0 => exact absurd h2 (evalProg_total_no_need A g1 P₂ v q0 g2)
                  | done b =>
                    dsimp only at he; split_ifs at he with hle
                    simp only [Option.some.injEq, Prod.mk.injEq, EvalRes.done.injEq] at he
                    rcases he with ⟨rfl, rfl⟩
                    obtain ⟨r1', hr1', h1'⟩ := (ih g₀ (by omega)).1 P₁ v a g1 (by omega) h1
                    obtain ⟨r2', hr2', h2'⟩ := (ih g1 (by omega)).1 P₂ v b g2 (by omega) h2
                    have h1s := evalProg_shift (K + 1) h1'
                    have h1rem := evalProg_rem_lt h1s
                    have hmin' : min (r1' + (K + 1)) (g₀ * (K + 2) + (K + 1)) = r1' + (K + 1) := by
                      omega
                    have h2s := evalProg_mono (g₂ := r1' + (K + 1)) (by omega) h2'
                    set g2' := r2' + (r1' + (K + 1) - g1 * (K + 2))
                    have hg2' : g2 * (K + 2) ≤ g2' := by omega
                    have hcost : valSize a + valSize b + 1 ≤ g2' := by nlinarith
                    refine ⟨g2' - (valSize a + valSize b + 1), ?_, ?_⟩
                    · rcases Nat.exists_eq_add_of_le hle with ⟨d, hd⟩
                      have hsub : g2 - (valSize a + valSize b + 1) = d := by omega
                      have hadd : d * (K + 2) + (valSize a + valSize b + 1) ≤ g2' := by
                        rw [hd] at hg2'; nlinarith
                      rw [hsub]; omega
                    · rw [hgmul]; simp only [substOracle, evalProg, h1s, hmin', h2s]
                      dsimp only [g2'] at hcost ⊢
                      simp only [hcost, ↓reduceIte]
          | ite C T F =>
            simp only [evalProg] at he
            cases h1 : evalProg (totalOracle A) g₀ C v with
            | none => simp [h1] at he
            | some p1 =>
              rcases p1 with ⟨r1, g1⟩; simp only [h1] at he; have hg1 := evalProg_rem_lt h1
              cases r1 with
              | need q0 => exact absurd h1 (evalProg_total_no_need A g₀ C v q0 g1)
              | done val =>
                have hm : min g1 g₀ = g1 := by omega
                cases val with
                | bool b =>
                  obtain ⟨r1', hr1', h1'⟩ := (ih g₀ (by omega)).1 C v (.bool b) g1 (by omega) h1
                  have h1s := evalProg_shift (K + 1) h1'
                  have h1rem := evalProg_rem_lt h1s
                  have hmin' : min (r1' + (K + 1)) (g₀ * (K + 2) + (K + 1)) = r1' + (K + 1) := by
                    omega
                  cases b
                  · dsimp only at he; rw [hm] at he
                    obtain ⟨r2', hr2', h2'⟩ := (ih g1 (by omega)).1 F v out r (by omega) he
                    have h2s := evalProg_mono (g₂ := r1' + (K + 1)) (by omega) h2'
                    refine ⟨r2' + (r1' + (K + 1) - g1 * (K + 2)), by omega, ?_⟩
                    rw [hgmul]; simp only [substOracle, evalProg, h1s, hmin', h2s]
                  · dsimp only at he; rw [hm] at he
                    obtain ⟨r2', hr2', h2'⟩ := (ih g1 (by omega)).1 T v out r (by omega) he
                    have h2s := evalProg_mono (g₂ := r1' + (K + 1)) (by omega) h2'
                    refine ⟨r2' + (r1' + (K + 1) - g1 * (K + 2)), by omega, ?_⟩
                    rw [hgmul]; simp only [substOracle, evalProg, h1s, hmin', h2s]
                | _ => simp at he
          | iter C S =>
            simp only [evalProg] at he
            cases h1 : evalProg (totalOracle A) g₀ C v with
            | none => simp [h1] at he
            | some p1 =>
              rcases p1 with ⟨r1, g1⟩; simp only [h1] at he; have hg1 := evalProg_rem_lt h1
              cases r1 with
              | need q0 => exact absurd h1 (evalProg_total_no_need A g₀ C v q0 g1)
              | done val =>
                have hm : min g1 g₀ = g1 := by omega
                cases val with
                | nat n =>
                  dsimp only at he; rw [hm] at he
                  obtain ⟨r1', hr1', h1'⟩ := (ih g₀ (by omega)).1 C v (.nat n) g1 (by omega) h1
                  obtain ⟨r2', hr2', h2'⟩ := (ih g1 (by omega)).2 n S v out r (by omega) he
                  have h1s := evalProg_shift (K + 1) h1'
                  have h1rem := evalProg_rem_lt h1s
                  have hmin' : min (r1' + (K + 1)) (g₀ * (K + 2) + (K + 1)) = r1' + (K + 1) := by
                    omega
                  have h2s : evalIter (totalOracle B) (r1' + (K + 1)) n (substOracle Q S) v =
                      some (.done out, r2' + (r1' + (K + 1) - g1 * (K + 2))) := by
                    have heq : g1 * (K + 2) + (r1' + (K + 1) - g1 * (K + 2)) = r1' + (K + 1) := by
                      omega
                    simpa [heq] using evalIter_shift (r1' + (K + 1) - g1 * (K + 2)) h2'
                  refine ⟨r2' + (r1' + (K + 1) - g1 * (K + 2)), by omega, ?_⟩
                  rw [hgmul]; simp only [substOracle, evalProg, h1s, hmin', h2s]
                | _ => simp at he
      · intro n S v out r hM he
        cases n with
        | zero =>
          simp only [evalIter, Option.some.injEq, Prod.mk.injEq, EvalRes.done.injEq] at he
          rcases he with ⟨rfl, rfl⟩; exact ⟨g * (K + 2), le_refl _, by simp [evalIter]⟩
        | succ n₀ =>
          cases g with
          | zero => simp [evalIter] at he
          | succ g₀ =>
            have hgmul : (g₀ + 1) * (K + 2) = (g₀ * (K + 2) + (K + 1)) + 1 := by ring
            simp only [evalIter] at he
            cases h1 : evalProg (totalOracle A) g₀ S v with
            | none => simp [h1] at he
            | some p1 =>
              rcases p1 with ⟨r1, g1⟩; simp only [h1] at he; have hg1 := evalProg_rem_lt h1
              cases r1 with
              | need q0 => exact absurd h1 (evalProg_total_no_need A g₀ S v q0 g1)
              | done w =>
                dsimp only at he
                have hs1 := evalProg_done_size_le h1
                have hm : min g1 g₀ = g1 := by omega
                rw [hm] at he
                obtain ⟨r1', hr1', h1'⟩ := (ih g₀ (by omega)).1 S v w g1 (by omega) h1
                obtain ⟨r2', hr2', h2'⟩ := (ih g1 (by omega)).2 n₀ S w out r (by omega) he
                have h1s := evalProg_shift (K + 1) h1'
                have h1rem := evalProg_rem_lt h1s
                have hmin' : min (r1' + (K + 1)) (g₀ * (K + 2) + (K + 1)) = r1' + (K + 1) := by
                  omega
                have h2s : evalIter (totalOracle B) (r1' + (K + 1)) n₀ (substOracle Q S) w =
                    some (.done out, r2' + (r1' + (K + 1) - g1 * (K + 2))) := by
                  have heq : g1 * (K + 2) + (r1' + (K + 1) - g1 * (K + 2)) = r1' + (K + 1) := by
                    omega
                  simpa [heq] using evalIter_shift (r1' + (K + 1) - g1 * (K + 2)) h2'
                refine ⟨r2' + (r1' + (K + 1) - g1 * (K + 2)), by omega, ?_⟩
                rw [hgmul]; simp only [evalIter, h1s, hmin', h2s]

/-- Budget bound helper for `.ite` when condition evaluates to `true`. -/
theorem evalProg_ite_true_spec {O : Word → Option Bool} {C T F : LutzProg} {v z : LutzVal}
    {b1 b2 r1 r2 : ℕ}
    (h1 : evalProg O b1 C v = some (.done (.bool true), r1))
    (h2 : evalProg O b2 T v = some (.done z, r2)) :
    ∃ r, evalProg O (b1 + b2 + 1) (.ite C T F) v = some (.done z, r) := by
  have h1s := evalProg_shift b2 h1
  have hr1 := evalProg_rem_lt h1
  have hmin : min (r1 + b2) (b1 + b2) = r1 + b2 := by omega
  have h2s := evalProg_shift r1 h2
  have hcomm : b2 + r1 = r1 + b2 := Nat.add_comm _ _
  rw [hcomm] at h2s
  exact ⟨r2 + r1, by simp only [evalProg, h1s, hmin, h2s]⟩

/-- Budget bound helper for `.ite` when condition evaluates to `false`. -/
theorem evalProg_ite_false_spec {O : Word → Option Bool} {C T F : LutzProg} {v z : LutzVal}
    {b1 b2 r1 r2 : ℕ}
    (h1 : evalProg O b1 C v = some (.done (.bool false), r1))
    (h2 : evalProg O b2 F v = some (.done z, r2)) :
    ∃ r, evalProg O (b1 + b2 + 1) (.ite C T F) v = some (.done z, r) := by
  have h1s := evalProg_shift b2 h1
  have hr1 := evalProg_rem_lt h1
  have hmin : min (r1 + b2) (b1 + b2) = r1 + b2 := by omega
  have h2s := evalProg_shift r1 h2
  have hcomm : b2 + r1 = r1 + b2 := Nat.add_comm _ _
  rw [hcomm] at h2s
  exact ⟨r2 + r1, by simp only [evalProg, h1s, hmin, h2s]⟩

/-- Budget bound helper for `.iter`. -/
theorem evalProg_iter_spec {O : Word → Option Bool} {C S : LutzProg} {v z : LutzVal}
    {n b1 b2 r1 r2 : ℕ}
    (h1 : evalProg O b1 C v = some (.done (.nat n), r1))
    (h2 : evalIter O b2 n S v = some (.done z, r2)) :
    ∃ r, evalProg O (b1 + b2 + 1) (.iter C S) v = some (.done z, r) := by
  have h1s := evalProg_shift b2 h1
  have hr1 := evalProg_rem_lt h1
  have hmin : min (r1 + b2) (b1 + b2) = r1 + b2 := by omega
  have h2s := evalIter_shift r1 h2
  have hcomm : b2 + r1 = r1 + b2 := Nat.add_comm _ _
  rw [hcomm] at h2s
  exact ⟨r2 + r1, by simp only [evalProg, h1s, hmin, h2s]⟩

/-- Transitivity of polynomial-time oracle computation: `P^{P^B} ⊆ P^B`. -/
theorem inP_of_inP_oracle {A B L : Oracle} (hA : InP B A) (hL : InP A L) : InP B L := by
  rcases hA with ⟨Q, tQ, hQ⟩
  rcases hL with ⟨P, tP, hP⟩
  set Mbound : PolyBound := (PolyBound.linear 2).add tP
  set Kbound : PolyBound := (tQ.comp Mbound).add (PolyBound.const 2)
  refine ⟨substOracle Q P, tP.mul Kbound, fun x => ?_⟩
  have hrun := hP x
  unfold runBool runVal at hrun ⊢
  cases he : evalProg (totalOracle A) (tP.eval x.length) P (.word x) with
  | none => simp [he] at hrun
  | some p =>
    rcases p with ⟨res, r⟩; simp only [he] at hrun
    cases res with
    | need _ => simp at hrun
    | done val =>
      cases val with
      | bool b =>
        simp only [Option.some.injEq] at hrun; subst hrun
        set M := Mbound.eval x.length
        set K := (tQ.comp Mbound).eval x.length
        have hM : valSize (.word x) + tP.eval x.length ≤ M := by
          have ha := (PolyBound.linear 2).le_add tP x.length
          have hlin : (PolyBound.linear 2).eval x.length = 2 * (x.length + 1) := by
            simp [PolyBound.linear, PolyBound.eval]
          simp only [valSize]; dsimp only [M, Mbound]; omega
        have hQspec : ∀ q : Word, q.length < M →
            ∃ rq, evalProg (totalOracle B) K Q (.word q) = some (.done (.bool (A q)), rq) := by
          intro q hq
          have hqrun := hQ q
          unfold runBool runVal at hqrun
          cases hqe : evalProg (totalOracle B) (tQ.eval q.length) Q (.word q) with
          | none => simp [hqe] at hqrun
          | some pq =>
            rcases pq with ⟨rq1, rq2⟩; simp only [hqe] at hqrun
            cases rq1 with
            | need _ => simp at hqrun
            | done vq =>
              cases vq with
              | bool bq =>
                simp only [Option.some.injEq] at hqrun; subst hqrun
                have htle : tQ.eval q.length ≤ K :=
                  (tQ.eval_mono (Nat.le_of_lt hq)).trans (tQ.le_comp Mbound x.length)
                exact ⟨_, evalProg_mono htle hqe⟩
              | _ => simp at hqrun
        obtain ⟨r', _, he'⟩ := evalProg_substOracle hQspec (tP.eval x.length) P (.word x)
          (.bool (L x)) r hM he
        have hbud : tP.eval x.length * (K + 2) ≤ (tP.mul Kbound).eval x.length := by
          rw [← PolyBound.eval_mul]
          apply Nat.mul_le_mul_left
          have ha := (tQ.comp Mbound).le_add (PolyBound.const 2) x.length
          have h2 : (PolyBound.const 2).eval x.length = 2 := by simp [PolyBound.const, PolyBound.eval]
          dsimp only [K, Kbound]; omega
        rw [evalProg_mono hbud he']
      | _ => simp at hrun

/-- Left embedding `A ∈ P^{A ⊕ B}`. -/
theorem inP_joinOracle_self_left (A B : Oracle) : InP (joinOracle A B) A := by
  let Q : LutzProg := .comp (.mkPair (.constVal (.bool false)) .id) (.comp (.prim .wordCons) .query)
  refine ⟨Q, PolyBound.linear 16, fun x => ?_⟩
  have h1 : evalProg (totalOracle (joinOracle A B)) 2 (.constVal (.bool false)) (.word x) =
      some (.done (.bool false), 0) := by
    simpa [valSize] using evalProg_constVal_spec (totalOracle (joinOracle A B)) (.bool false) (.word x)
  have h2 := evalProg_id_spec (totalOracle (joinOracle A B)) (.word x)
  obtain ⟨rm, hm⟩ := evalProg_mkPair_spec h1 h2
  have h3 : evalProg (totalOracle (joinOracle A B)) (x.length + 3) (.prim .wordCons)
      (.pair (.bool false) (.word x)) = some (.done (.word (false :: x)), 0) := by
    simpa [evalPrim, valSize] using
      evalProg_prim_spec (totalOracle (joinOracle A B)) .wordCons (.pair (.bool false) (.word x))
  have h4 := evalProg_query_spec (joinOracle A B) (false :: x)
  obtain ⟨r34, h34⟩ := evalProg_comp_spec h3 h4
  obtain ⟨rf, hf⟩ := evalProg_comp_spec hm h34
  have hbud : 2 + 1 + valSize (.bool false) + valSize (.word x) + 2 + (x.length + 3 + 1 + 1) + 1 ≤
      (PolyBound.linear 16).eval x.length := by
    simp only [valSize, PolyBound.linear, PolyBound.eval, Nat.pow_one]; omega
  unfold runBool runVal; rw [evalProg_mono hbud hf]; rfl

/-- Right embedding `B ∈ P^{A ⊕ B}`. -/
theorem inP_joinOracle_self_right (A B : Oracle) : InP (joinOracle A B) B := by
  let Q : LutzProg := .comp (.mkPair (.constVal (.bool true)) .id) (.comp (.prim .wordCons) .query)
  refine ⟨Q, PolyBound.linear 16, fun x => ?_⟩
  have h1 : evalProg (totalOracle (joinOracle A B)) 2 (.constVal (.bool true)) (.word x) =
      some (.done (.bool true), 0) := by
    simpa [valSize] using evalProg_constVal_spec (totalOracle (joinOracle A B)) (.bool true) (.word x)
  have h2 := evalProg_id_spec (totalOracle (joinOracle A B)) (.word x)
  obtain ⟨rm, hm⟩ := evalProg_mkPair_spec h1 h2
  have h3 : evalProg (totalOracle (joinOracle A B)) (x.length + 3) (.prim .wordCons)
      (.pair (.bool true) (.word x)) = some (.done (.word (true :: x)), 0) := by
    simpa [evalPrim, valSize] using
      evalProg_prim_spec (totalOracle (joinOracle A B)) .wordCons (.pair (.bool true) (.word x))
  have h4 := evalProg_query_spec (joinOracle A B) (true :: x)
  obtain ⟨r34, h34⟩ := evalProg_comp_spec h3 h4
  obtain ⟨rf, hf⟩ := evalProg_comp_spec hm h34
  have hbud : 2 + 1 + valSize (.bool true) + valSize (.word x) + 2 + (x.length + 3 + 1 + 1) + 1 ≤
      (PolyBound.linear 16).eval x.length := by
    simp only [valSize, PolyBound.linear, PolyBound.eval, Nat.pow_one]; omega
  unfold runBool runVal; rw [evalProg_mono hbud hf]; rfl

/-- Left oracle monotonicity: `P^A ⊆ P^{A ⊕ B}`. -/
theorem inP_joinOracle_left {A B L : Oracle} (h : InP A L) : InP (joinOracle A B) L :=
  inP_of_inP_oracle (inP_joinOracle_self_left A B) h

/-- Right oracle monotonicity: `P^B ⊆ P^{A ⊕ B}`. -/
theorem inP_joinOracle_right {A B L : Oracle} (h : InP B L) : InP (joinOracle A B) L :=
  inP_of_inP_oracle (inP_joinOracle_self_right A B) h

/-- Every `P` language (relative to `emptyOracle`) has an oracle-free `P` decider. -/
theorem inP_emptyOracle_exists_oracleFree {L : Lang} (h : InP emptyOracle L) :
    ∃ (P : LutzProg) (tB : PolyBound),
      isOracleFree P = true ∧ ∀ x : Word, runBool emptyOracle (tB.eval x.length) P x = some (L x) := by
  rcases h with ⟨P, tB, hP⟩
  let Q : LutzProg := .constVal (.bool false)
  refine ⟨substOracle Q P, tB.mul (PolyBound.const 4), isOracleFree_substOracle rfl P, fun x => ?_⟩
  have hrun := hP x
  unfold runBool runVal at hrun ⊢
  cases he : evalProg (totalOracle emptyOracle) (tB.eval x.length) P (.word x) with
  | none => simp [he] at hrun
  | some p =>
    rcases p with ⟨res, r⟩; simp only [he] at hrun
    cases res with
    | need _ => simp at hrun
    | done val =>
      cases val with
      | bool b =>
        simp only [Option.some.injEq] at hrun; subst hrun
        have hQ : ∀ q : Word, q.length < valSize (.word x) + tB.eval x.length →
            ∃ rq, evalProg (totalOracle emptyOracle) 2 Q (.word q) =
              some (.done (.bool (emptyOracle q)), rq) := fun q _ =>
          ⟨0, by simpa [Q, valSize, emptyOracle] using
            evalProg_constVal_spec (totalOracle emptyOracle) (.bool false) (.word q)⟩
        obtain ⟨r', _, he'⟩ :=
          evalProg_substOracle hQ (tB.eval x.length) P (.word x) (.bool (L x)) r (le_refl _) he
        have hbud : tB.eval x.length * (2 + 2) = (tB.mul (PolyBound.const 4)).eval x.length := by
          rw [← PolyBound.eval_mul]; simp [PolyBound.const, PolyBound.eval]
        rw [← hbud, he']
      | _ => simp at hrun

/-- Unrelativized `P` embeds into `P^A` for every oracle `A`. -/
theorem inP_emptyOracle_subset (A : Oracle) {L : Lang} (h : InP emptyOracle L) : InP A L := by
  rcases inP_emptyOracle_exists_oracleFree h with ⟨P, tB, hfree, hP⟩
  refine ⟨P, tB, fun x => ?_⟩
  have hrun := hP x
  unfold runBool runVal at hrun ⊢
  rwa [evalProg_oracleFree (totalOracle A) (totalOracle emptyOracle) _ hfree]

/-- `Σ_k^P ⊆ Σ_k^{P, A}` for every oracle `A`. -/
theorem inSigmaP_emptyOracle_subset (A : Oracle) (k : ℕ) {L : Lang} (h : InSigmaP emptyOracle k L) :
    InSigmaP A k L :=
  inSigmaP_of_inP_subset (fun _ => inP_emptyOracle_subset A) k L h

/-- `Σ_k^{P, A} ⊆ Σ_k^{P, A ⊕ B}`. -/
theorem inSigmaP_joinOracle_left (A B : Oracle) (k : ℕ) {L : Lang} (h : InSigmaP A k L) :
    InSigmaP (joinOracle A B) k L :=
  inSigmaP_of_inP_subset (fun _ => inP_joinOracle_left) k L h

/-- `Σ_k^{P, B} ⊆ Σ_k^{P, A ⊕ B}`. -/
theorem inSigmaP_joinOracle_right (A B : Oracle) (k : ℕ) {L : Lang} (h : InSigmaP B k L) :
    InSigmaP (joinOracle A B) k L :=
  inSigmaP_of_inP_subset (fun _ => inP_joinOracle_right) k L h

/-- `NP^A ⊆ NP^B` whenever `P^A ⊆ P^B`. -/
theorem inNP_of_inP_subset {A B : Oracle} (hsub : ∀ L, InP A L → InP B L) {L : Lang}
    (h : InNP A L) : InNP B L :=
  (inSigmaP_one_iff B L).mp (inSigmaP_of_inP_subset hsub 1 L ((inSigmaP_one_iff A L).mpr h))

/-- `NP ⊆ NP^A` for every oracle `A`. -/
theorem inNP_emptyOracle_subset (A : Oracle) {L : Lang} (h : InNP emptyOracle L) : InNP A L :=
  inNP_of_inP_subset (fun _ => inP_emptyOracle_subset A) h

/-- `Δ_2^P ⊆ Δ_2^{P, A}` for every oracle `A`. -/
theorem inDelta2P_emptyOracle_subset (A : Oracle) {L : Lang} (h : InDelta2P emptyOracle L) :
    InDelta2P A L :=
  let ⟨B, hB, hL⟩ := h; ⟨B, inNP_emptyOracle_subset A hB, hL⟩

/-- Oracle-free program raising `.nat m` to the `k`-th power. -/
def powProg : ℕ → LutzProg
  | 0 => .constVal (.nat 1)
  | k + 1 => .comp (.mkPair (powProg k) .id) (.prim .natMul)

/-- `powProg k` is syntactically oracle-free. -/
theorem isOracleFree_powProg : ∀ k : ℕ, isOracleFree (powProg k) = true
  | 0 => rfl
  | k + 1 => by simp [powProg, isOracleFree, isOracleFree_powProg k]

private theorem log2_mul_le_m2 (a b : ℕ) : Nat.log2 (a * b) ≤ Nat.log2 a + Nat.log2 b + 1 := by
  by_cases ha : a = 0
  · subst ha; simp
  by_cases hb : b = 0
  · subst hb; simp
  have h1 : a < 2 ^ (Nat.log2 a + 1) := Nat.lt_log2_self
  have h2 : b < 2 ^ (Nat.log2 b + 1) := Nat.lt_log2_self
  have hmul : a * b < 2 ^ (Nat.log2 a + Nat.log2 b + 2) := by
    calc a * b < 2 ^ (Nat.log2 a + 1) * 2 ^ (Nat.log2 b + 1) := Nat.mul_lt_mul'' h1 h2
      _ = 2 ^ (Nat.log2 a + Nat.log2 b + 2) := by rw [← Nat.pow_add]; ring_nf
  by_contra hgt
  have hlt : Nat.log2 a + Nat.log2 b + 2 ≤ Nat.log2 (a * b) := by omega
  have hge : 2 ^ (Nat.log2 a + Nat.log2 b + 2) ≤ a * b :=
    (Nat.pow_le_pow_right (by omega) hlt).trans (Nat.log2_self_le (Nat.mul_ne_zero ha hb))
  omega

private theorem log2_pow_le (m : ℕ) : ∀ k : ℕ, Nat.log2 (m ^ k) ≤ k * (Nat.log2 m + 1)
  | 0 => by simp only [Nat.pow_zero, zero_mul, Nat.le_zero]; decide
  | k + 1 => by
    rw [Nat.pow_succ]
    have h1 := log2_mul_le_m2 (m ^ k) m
    have ih := log2_pow_le m k
    nlinarith

/-- Evaluation specification for `powProg k`: computes `m ^ k` within budget
`(k + 1) ^ 2 * (Nat.log2 m + 6)`. -/
theorem eval_powProg (O : Word → Option Bool) (m : ℕ) :
    ∀ k : ℕ, ∃ r, evalProg O ((k + 1) ^ 2 * (Nat.log2 m + 6)) (powProg k) (.nat m) =
      some (.done (.nat (m ^ k)), r)
  | 0 => by
    have h := evalProg_constVal_spec O (.nat 1) (.nat m)
    have hle : valSize (.nat 1) + 1 ≤ (0 + 1) ^ 2 * (Nat.log2 m + 6) := by
      have h0 : Nat.log2 1 = 0 := by decide
      simp only [valSize, h0]; omega
    exact ⟨_, evalProg_mono hle h⟩
  | k + 1 => by
    obtain ⟨r1, h1⟩ := eval_powProg O m k
    have h2 := evalProg_id_spec O (.nat m)
    obtain ⟨rm, hm⟩ := evalProg_mkPair_spec h1 h2
    have h3 := evalProg_prim_spec O .natMul (.pair (.nat (m ^ k)) (.nat m))
    obtain ⟨rf, hf⟩ := evalProg_comp_spec hm h3
    have hp1 := log2_pow_le m k
    have hp2 := log2_pow_le m (k + 1)
    have hbud : (k + 1) ^ 2 * (Nat.log2 m + 6) + 1 + valSize (.nat (m ^ k)) + valSize (.nat m) + 2 +
        (valSize (evalPrim .natMul (.pair (.nat (m ^ k)) (.nat m))) + 1) + 1 ≤
        (k + 1 + 1) ^ 2 * (Nat.log2 m + 6) := by
      simp only [evalPrim, valSize, ← Nat.pow_succ]
      nlinarith
    exact ⟨_, by simpa [powProg, evalPrim, ← Nat.pow_succ] using evalProg_mono hbud hf⟩

/-- Oracle-free program evaluating `p.eval n = p.c * (n + 1) ^ p.k` on `.nat n`. -/
def polyEvalProg (p : PolyBound) : LutzProg :=
  .comp
    (.mkPair (.constVal (.nat p.c))
      (.comp (.comp (.mkPair .id (.constVal (.nat 1))) (.prim .natAdd)) (powProg p.k)))
    (.prim .natMul)

/-- `polyEvalProg p` is syntactically oracle-free. -/
theorem isOracleFree_polyEvalProg (p : PolyBound) : isOracleFree (polyEvalProg p) = true := by
  simp [polyEvalProg, isOracleFree, isOracleFree_powProg]

/-- Evaluation specification for `polyEvalProg p` on `.nat n` within budget
`(p.k + 2) ^ 2 * (Nat.log2 (n + 1) + 10) + 4 * (Nat.log2 p.c + 4)`. -/
theorem eval_polyEvalProg (O : Word → Option Bool) (p : PolyBound) (n : ℕ) :
    ∃ r, evalProg O ((p.k + 2) ^ 2 * (Nat.log2 (n + 1) + 10) + 4 * (Nat.log2 p.c + 4))
      (polyEvalProg p) (.nat n) = some (.done (.nat (p.eval n)), r) := by
  have hc := evalProg_constVal_spec O (.nat p.c) (.nat n)
  have hid := evalProg_id_spec O (.nat n)
  have h1 := evalProg_constVal_spec O (.nat 1) (.nat n)
  obtain ⟨rm1, hm1⟩ := evalProg_mkPair_spec hid h1
  have hadd := evalProg_prim_spec O .natAdd (.pair (.nat n) (.nat 1))
  obtain ⟨radd, hadd'⟩ := evalProg_comp_spec hm1 hadd
  obtain ⟨rpow, hpow⟩ := eval_powProg O (n + 1) p.k
  obtain ⟨rpowc, hpowc⟩ := evalProg_comp_spec hadd' hpow
  obtain ⟨rm2, hm2⟩ := evalProg_mkPair_spec hc hpowc
  have hmul := evalProg_prim_spec O .natMul (.pair (.nat p.c) (.nat ((n + 1) ^ p.k)))
  obtain ⟨rf, hf⟩ := evalProg_comp_spec hm2 hmul
  have hlogn : Nat.log2 n ≤ Nat.log2 (n + 1) := by
    by_cases hn : n = 0
    · subst hn; simp
    · exact (Nat.le_log2 (by omega)).mpr ((Nat.log2_self_le hn).trans (Nat.le_succ n))
  have hlp := log2_pow_le (n + 1) p.k
  have hlm := log2_mul_le_m2 p.c ((n + 1) ^ p.k)
  have hl1 : Nat.log2 1 = 0 := by decide
  have hbud : valSize (.nat p.c) + 1 +
      (1 + (valSize (.nat 1) + 1) + valSize (.nat n) + valSize (.nat 1) + 2 +
        (valSize (evalPrim .natAdd (.pair (.nat n) (.nat 1))) + 1) + 1 +
        (p.k + 1) ^ 2 * (Nat.log2 (n + 1) + 6) + 1) +
      valSize (.nat p.c) + valSize (.nat ((n + 1) ^ p.k)) + 2 +
      (valSize (evalPrim .natMul (.pair (.nat p.c) (.nat ((n + 1) ^ p.k)))) + 1) + 1 ≤
      (p.k + 2) ^ 2 * (Nat.log2 (n + 1) + 10) + 4 * (Nat.log2 p.c + 4) := by
    simp only [evalPrim, valSize, hl1]
    nlinarith
  exact ⟨_, by simpa [polyEvalProg, PolyBound.eval, evalPrim] using evalProg_mono hbud hf⟩

/-- Polynomial-time word function relative to oracle `A`. -/
def InFP (A : Oracle) (f : Word → Word) : Prop :=
  ∃ (F : LutzProg) (tB lB : PolyBound),
    (∀ x : Word, (f x).length ≤ lB.eval x.length) ∧
    ∀ x : Word, runWord A (tB.eval x.length) F x = some (f x)

/-- Closure of `Σ_k^{P, A}` under `FP^A` many-one precomposition `z ↦ f z`. -/
theorem inSigmaP_comp_poly (A : Oracle) :
    ∀ (k : ℕ) (M : Lang) (f : Word → Word),
      InFP A f → InSigmaP A k M → InSigmaP A k (fun z => M (f z))
  | 0, M, f, ⟨F, tF, lF, hlen, hF⟩, ⟨P, tP, hP⟩ => by
    refine ⟨.comp F P, tF.add ((tP.comp lF).add (PolyBound.const 1)), fun z => ?_⟩
    have hf := hF z
    have hp := hP (f z)
    unfold runWord runVal at hf
    unfold runBool runVal at hp ⊢
    cases hfe : evalProg (totalOracle A) (tF.eval z.length) F (.word z) with
    | none => simp [hfe] at hf
    | some pf =>
      rcases pf with ⟨rf1, rf2⟩; simp only [hfe] at hf
      cases rf1 with
      | need _ => simp at hf
      | done vf =>
        cases vf with
        | word y =>
          simp only [Option.some.injEq] at hf; subst hf
          cases hpe : evalProg (totalOracle A) (tP.eval (f z).length) P (.word (f z)) with
          | none => simp [hpe] at hp
          | some pp =>
            rcases pp with ⟨rp1, rp2⟩; simp only [hpe] at hp
            cases rp1 with
            | need _ => simp at hp
            | done vp =>
              cases vp with
              | bool b =>
                simp only [Option.some.injEq] at hp; subst hp
                obtain ⟨r', hr'⟩ := evalProg_comp_spec hfe hpe
                have h1 := tF.le_add ((tP.comp lF).add (PolyBound.const 1)) z.length
                have h2 := (tP.comp lF).le_add (PolyBound.const 1) z.length
                have h3 := (tP.eval_mono (hlen z)).trans (tP.le_comp lF z.length)
                have h1c : (PolyBound.const 1).eval z.length = 1 := by
                  simp [PolyBound.const, PolyBound.eval]
                have hbud : tF.eval z.length + tP.eval (f z).length + 1 ≤
                    (tF.add ((tP.comp lF).add (PolyBound.const 1))).eval z.length := by omega
                rw [evalProg_mono hbud hr']
              | _ => simp at hp
        | _ => simp at hf
  | k + 1, M, f, hfp, ⟨N, wB, hN, hM⟩ => by
    rcases hfp with ⟨F, tF, lF, hlen, hF⟩
    -- Lift `f` to `f'(u) := pairWord (f (fstWord u)) ((sndWord u).take (wB.eval (f (fstWord u)).length))`.
    let f' : Word → Word := fun u =>
      pairWord (f (fstWord u)) ((sndWord u).take (wB.eval (f (fstWord u)).length))
    let F' : LutzProg :=
      .comp
        (.mkPair (.comp (.prim .fstWordOp) F) (.prim .sndWordOp))
        (.comp
          (.mkPair (.prim .fst)
            (.comp
              (.mkPair (.comp (.comp (.prim .fst) (.prim .wordLen)) (polyEvalProg wB)) (.prim .snd))
              (.prim .wordTake)))
          (.prim .pairWordOp))
    have hfp' : InFP A f' := by
      set lF' : PolyBound := ((PolyBound.const 2).mul lF).add (PolyBound.linear 1)
      set tF' : PolyBound :=
        (tF.add (PolyBound.linear 40)).add
          ((PolyBound.const (2 * (wB.k + 2) ^ 2 + 8 * (Nat.log2 wB.c + 4) + 60)).mul
            (lF.add (PolyBound.linear 12)))
      refine ⟨F', tF', lF', fun u => ?_, fun u => ?_⟩
      · have h1 := hlen (fstWord u)
        have h2 := lF.eval_mono (fstWord_length_le u)
        have h3 : ((sndWord u).take (wB.eval (f (fstWord u)).length)).length ≤ u.length :=
          (List.length_take_le' _ _).trans (sndWord_length_le u)
        have ha := ((PolyBound.const 2).mul lF).le_add (PolyBound.linear 1) u.length
        have hm := (PolyBound.const 2).eval_mul lF u.length
        have h2c : (PolyBound.const 2).eval u.length = 2 := by simp [PolyBound.const, PolyBound.eval]
        have hlin : (PolyBound.linear 1).eval u.length = u.length + 1 := by
          simp [PolyBound.linear, PolyBound.eval]
        simp only [f', pairWord_length]; dsimp only [lF'] at ha ⊢; rw [h2c] at hm; omega
      · -- Execute `F'` on `u`:
        have hfst := evalProg_prim_spec (totalOracle A) .fstWordOp (.word u)
        have hsnd := evalProg_prim_spec (totalOracle A) .sndWordOp (.word u)
        have hfu := hF (fstWord u)
        unfold runWord runVal at hfu ⊢
        cases hfe : evalProg (totalOracle A) (tF.eval (fstWord u).length) F (.word (fstWord u)) with
        | none => simp [hfe] at hfu
        | some pf =>
          rcases pf with ⟨rf1, rf2⟩; simp only [hfe] at hfu
          cases rf1 with
          | need _ => simp at hfu
          | done vf =>
            cases vf with
            | word y =>
              simp only [Option.some.injEq] at hfu; subst hfu
              obtain ⟨r1, h1⟩ := evalProg_comp_spec hfst hfe
              obtain ⟨r2, h2⟩ := evalProg_mkPair_spec h1 hsnd
              set y0 := f (fstWord u)
              set pval := LutzVal.pair (.word y0) (.word (sndWord u))
              have hp_fst := evalProg_prim_spec (totalOracle A) .fst pval
              have hp_wlen := evalProg_prim_spec (totalOracle A) .wordLen (.word y0)
              obtain ⟨r3, h3⟩ := evalProg_comp_spec hp_fst hp_wlen
              obtain ⟨r4, h4⟩ := eval_polyEvalProg (totalOracle A) wB y0.length
              obtain ⟨r5, h5⟩ := evalProg_comp_spec h3 h4
              have hp_snd := evalProg_prim_spec (totalOracle A) .snd pval
              obtain ⟨r6, h6⟩ := evalProg_mkPair_spec h5 hp_snd
              have hp_take := evalProg_prim_spec (totalOracle A) .wordTake
                (.pair (.nat (wB.eval y0.length)) (.word (sndWord u)))
              obtain ⟨r7, h7⟩ := evalProg_comp_spec h6 hp_take
              obtain ⟨r8, h8⟩ := evalProg_mkPair_spec hp_fst h7
              have hp_pw := evalProg_prim_spec (totalOracle A) .pairWordOp
                (.pair (.word y0) (.word ((sndWord u).take (wB.eval y0.length))))
              obtain ⟨r9, h9⟩ := evalProg_comp_spec h8 hp_pw
              obtain ⟨rf, hf⟩ := evalProg_comp_spec h2 h9
              have hyl : y0.length ≤ lF.eval u.length :=
                (hlen (fstWord u)).trans (lF.eval_mono (fstWord_length_le u))
              have hfs : (fstWord u).length ≤ u.length := fstWord_length_le u
              have hsn : (sndWord u).length ≤ u.length := sndWord_length_le u
              have htk : ((sndWord u).take (wB.eval y0.length)).length ≤ u.length :=
                (List.length_take_le' _ _).trans hsn
              have htf : tF.eval (fstWord u).length ≤ tF.eval u.length := tF.eval_mono hfs
              have hlog1 : Nat.log2 (y0.length + 1) ≤ y0.length + 1 :=
                (Nat.log2_le_self _).trans (le_refl _)
              have hlog2 : Nat.log2 (wB.eval y0.length) ≤
                  wB.k * (Nat.log2 (y0.length + 1) + 1) + Nat.log2 wB.c + 1 := by
                have h1 := log2_mul_le_m2 wB.c ((y0.length + 1) ^ wB.k)
                have h2 := log2_pow_le (y0.length + 1) wB.k
                simp only [PolyBound.eval]; omega
              have hlog_y : Nat.log2 y0.length ≤ y0.length := Nat.log2_le_self _
              have ha1 := (tF.add (PolyBound.linear 40)).le_add
                ((PolyBound.const (2 * (wB.k + 2) ^ 2 + 8 * (Nat.log2 wB.c + 4) + 60)).mul
                  (lF.add (PolyBound.linear 12))) u.length
              have ha2 := tF.le_add (PolyBound.linear 40) u.length
              have ha3 := lF.le_add (PolyBound.linear 12) u.length
              have hm3 := (PolyBound.const (2 * (wB.k + 2) ^ 2 + 8 * (Nat.log2 wB.c + 4) + 60)).eval_mul
                (lF.add (PolyBound.linear 12)) u.length
              have hc3 : (PolyBound.const (2 * (wB.k + 2) ^ 2 + 8 * (Nat.log2 wB.c + 4) + 60)).eval
                  u.length = 2 * (wB.k + 2) ^ 2 + 8 * (Nat.log2 wB.c + 4) + 60 := by
                simp [PolyBound.const, PolyBound.eval]
              have hl40 : (PolyBound.linear 40).eval u.length = 40 * (u.length + 1) := by
                simp [PolyBound.linear, PolyBound.eval]
              have hl12 : (PolyBound.linear 12).eval u.length = 12 * (u.length + 1) := by
                simp [PolyBound.linear, PolyBound.eval]
              have hprod : ((PolyBound.const (2 * (wB.k + 2) ^ 2 + 8 * (Nat.log2 wB.c + 4) + 60)).mul
                  (lF.add (PolyBound.linear 12))).eval u.length =
                  (2 * (wB.k + 2) ^ 2 + 8 * (Nat.log2 wB.c + 4) + 60) *
                    (lF.add (PolyBound.linear 12)).eval u.length := by
                rw [← hm3, hc3]
              have hM_ge : Nat.log2 (y0.length + 1) + 10 ≤ (lF.add (PolyBound.linear 12)).eval u.length := by
                omega
              have hM_pos : 1 ≤ (lF.add (PolyBound.linear 12)).eval u.length := by omega
              have hq1 : (wB.k + 2) ^ 2 * (Nat.log2 (y0.length + 1) + 10) ≤
                  (wB.k + 2) ^ 2 * (lF.add (PolyBound.linear 12)).eval u.length :=
                Nat.mul_le_mul_left _ hM_ge
              have hq2 : wB.k * (Nat.log2 (y0.length + 1) + 1) ≤
                  (wB.k + 2) ^ 2 * (lF.add (PolyBound.linear 12)).eval u.length :=
                Nat.mul_le_mul (by nlinarith) (by omega)
              have hq3 : 8 * (Nat.log2 wB.c + 4) ≤
                  8 * (Nat.log2 wB.c + 4) * (lF.add (PolyBound.linear 12)).eval u.length :=
                Nat.le_mul_of_pos_right _ hM_pos
              have hf' := evalProg_mono (g₂ := tF'.eval u.length) (by
                dsimp only [tF'] at ha1 ⊢
                simp only [pval, evalPrim, valSize, pairWord_length]
                have hdist : (2 * (wB.k + 2) ^ 2 + 8 * (Nat.log2 wB.c + 4) + 60) *
                    (lF.add (PolyBound.linear 12)).eval u.length =
                    2 * ((wB.k + 2) ^ 2 * (lF.add (PolyBound.linear 12)).eval u.length) +
                    8 * (Nat.log2 wB.c + 4) * (lF.add (PolyBound.linear 12)).eval u.length +
                    60 * (lF.add (PolyBound.linear 12)).eval u.length := by ring
                omega) hf
              simp only [F', f', evalPrim] at hf' ⊢
              rw [hf']
            | _ => simp at hfu
    refine ⟨fun u => N (f' u), wB.comp lF,
      inSigmaP_comp_poly A k (fun u => !N u) f' hfp' hN, fun z => ?_⟩
    rw [hM (f z)]
    constructor
    · rintro ⟨w, hw, hnw⟩
      have hwb : w.length ≤ (wB.comp lF).eval z.length :=
        hw.trans ((wB.eval_mono (hlen z)).trans (wB.le_comp lF z.length))
      refine ⟨w, hwb, ?_⟩
      simpa [f', List.take_of_length_le hw] using hnw
    · rintro ⟨w, _, hnw⟩
      refine ⟨w.take (wB.eval (f z).length), List.length_take_le _ _, ?_⟩
      simpa [f'] using hnw

/-- `Π_k^{P, A} ⊆ Σ_{k+1}^{P, A}` via a dummy witness of length `0`. -/
theorem inPiP_subset_inSigmaP_succ (A : Oracle) (k : ℕ) {L : Lang} (h : InPiP A k L) :
    InSigmaP A (k + 1) L := by
  have hfp : InFP A fstWord :=
    ⟨.prim .fstWordOp, PolyBound.linear 2, PolyBound.linear 1,
     fun z => (fstWord_length_le z).trans (by simp [PolyBound.linear, PolyBound.eval]),
     fun z => by
       have h1 := evalProg_prim_spec (totalOracle A) .fstWordOp (.word z)
       have hbud : valSize (evalPrim .fstWordOp (.word z)) + 1 ≤
           (PolyBound.linear 2).eval z.length := by
         have hf := fstWord_length_le z
         simp only [evalPrim, valSize, PolyBound.linear, PolyBound.eval, Nat.pow_one]; omega
       unfold runWord runVal; rw [evalProg_mono hbud h1]; rfl⟩
  exact ⟨fun z => L (fstWord z), PolyBound.const 0,
    inSigmaP_comp_poly A k (fun x => !L x) fstWord hfp h, fun x =>
    ⟨fun hx => ⟨[], by simp [PolyBound.const, PolyBound.eval], by simp [hx]⟩,
     fun ⟨_, _, hw⟩ => by simpa using hw⟩⟩

/-- `Σ_k^{P, A} ⊆ Π_{k+1}^{P, A}` and `Σ_k^{P, A} ⊆ Σ_{k+1}^{P, A}`?
First, `Σ_k^{P, A} ⊆ Π_{k+1}^{P, A}` by taking complements of `inPiP_subset_inSigmaP_succ`. -/
theorem inSigmaP_subset_inPiP_succ (A : Oracle) (k : ℕ) {L : Lang} (h : InSigmaP A k L) :
    InPiP A (k + 1) L := by
  have hpi : InPiP A k (fun x => !L x) := by simpa [InPiP, Bool.not_not] using h
  exact inPiP_subset_inSigmaP_succ A k hpi

/-- Canonical `NP`-complete oracle `satOracle` belongs to `NP` (`InNP emptyOracle satOracle`). -/
theorem satOracle_inNP : InNP emptyOracle satOracle := by
  -- Verifier `V` on `z = pairWord x w`:
  -- checks `isPairWord x`, `x = (codeW, r1)`, `isPairWord r1`, `r1 = (argW, r2)`,
  -- `isPairWord r2`, `r2 = (budW, witLenW)`, `|w| ≤ |witLenW|`, and
  -- `simTable (wordToNat codeW, [], .word (pairWord argW w), |budW|) == (.nat 1, .bool true)`.
  let getX : LutzProg := .prim .fstWordOp
  let getW : LutzProg := .prim .sndWordOp
  let getCodeW : LutzProg := .comp getX (.prim .fstWordOp)
  let getR1 : LutzProg := .comp getX (.prim .sndWordOp)
  let getArgW : LutzProg := .comp getR1 (.prim .fstWordOp)
  let getR2 : LutzProg := .comp getR1 (.prim .sndWordOp)
  let getBudW : LutzProg := .comp getR2 (.prim .fstWordOp)
  let getWitW : LutzProg := .comp getR2 (.prim .sndWordOp)
  let chkFmt : LutzProg :=
    .comp
      (.mkPair (.comp getX (.prim .isPairWord))
        (.comp (.mkPair (.comp getR1 (.prim .isPairWord)) (.comp getR2 (.prim .isPairWord)))
          (.prim .boolAnd)))
      (.prim .boolAnd)
  let chkLen : LutzProg :=
    .comp (.mkPair (.comp getW (.prim .wordLen)) (.comp getWitW (.prim .wordLen))) (.prim .natLe)
  let simCall : LutzProg :=
    .comp
      (.mkPair (.comp getCodeW (.prim .wordToNat))
        (.mkPair (.constVal (.list []))
          (.mkPair (.comp (.mkPair getArgW getW) (.prim .pairWordOp))
            (.comp getBudW (.prim .wordLen)))))
      .simTable
  let chkSim : LutzProg :=
    .comp (.mkPair simCall (.constVal (.list [.pair (.nat 1) (.bool true)]))) (.prim .listMem)
  let V : LutzProg :=
    .ite chkFmt (.ite chkLen chkSim (.constVal (.bool false))) (.constVal (.bool false))
  have hV_spec : ∀ z : Word,
      let x := fstWord z
      let w := sndWord z
      let expected : Bool :=
        match unpairWord x with
        | none => false
        | some (codeW, r1) =>
          match unpairWord r1 with
          | none => false
          | some (argW, r2) =>
            match unpairWord r2 with
            | none => false
            | some (budW, witLenW) =>
              decide (w.length ≤ witLenW.length) &&
              match evalProg (lookupTable []) budW.length (decodeProg (wordToNat codeW))
                  (.word (pairWord argW w)) with
              | some (.done (.bool true), _) => true
              | _ => false
      runBool emptyOracle ((PolyBound.linear 400).eval z.length) V z = some expected := by
    intro z
    set x := fstWord z
    set w := sndWord z
    have hxl : x.length ≤ z.length := fstWord_length_le z
    have hwl : w.length ≤ z.length := sndWord_length_le z
    have hgetX : evalProg (totalOracle emptyOracle) (z.length + 2) getX (.word z) =
        some (.done (.word x), z.length + 2 - (x.length + 2)) := by
      have h := evalProg_prim_spec (totalOracle emptyOracle) .fstWordOp (.word z)
      have hle : valSize (evalPrim .fstWordOp (.word z)) + 1 ≤ z.length + 2 := by
        simp only [evalPrim, valSize]; dsimp only [x] at hxl; omega
      simpa [getX, evalPrim, valSize] using evalProg_mono hle h
    have hgetW : evalProg (totalOracle emptyOracle) (z.length + 2) getW (.word z) =
        some (.done (.word w), z.length + 2 - (w.length + 2)) := by
      have h := evalProg_prim_spec (totalOracle emptyOracle) .sndWordOp (.word z)
      have hle : valSize (evalPrim .sndWordOp (.word z)) + 1 ≤ z.length + 2 := by
        simp only [evalPrim, valSize]; dsimp only [w] at hwl; omega
      simpa [getW, evalPrim, valSize] using evalProg_mono hle h
    have hgetR1 : ∃ r, evalProg (totalOracle emptyOracle) (2 * z.length + 5) getR1 (.word z) =
        some (.done (.word (sndWord x)), r) := by
      have h := evalProg_prim_spec (totalOracle emptyOracle) .sndWordOp (.word x)
      obtain ⟨r, hr⟩ := evalProg_comp_spec hgetX h
      have hle : z.length + 2 + (valSize (evalPrim .sndWordOp (.word x)) + 1) + 1 ≤
          2 * z.length + 5 := by
        have := (sndWord_length_le x).trans hxl; simp only [evalPrim, valSize]; omega
      exact ⟨_, evalProg_mono hle hr⟩
    have hgetR2 : ∃ r, evalProg (totalOracle emptyOracle) (3 * z.length + 8) getR2 (.word z) =
        some (.done (.word (sndWord (sndWord x))), r) := by
      obtain ⟨r1, h1⟩ := hgetR1
      have h := evalProg_prim_spec (totalOracle emptyOracle) .sndWordOp (.word (sndWord x))
      obtain ⟨r, hr⟩ := evalProg_comp_spec h1 h
      have hle : 2 * z.length + 5 + (valSize (evalPrim .sndWordOp (.word (sndWord x))) + 1) + 1 ≤
          3 * z.length + 8 := by
        have := ((sndWord_length_le (sndWord x)).trans (sndWord_length_le x)).trans hxl
        simp only [evalPrim, valSize]; omega
      exact ⟨_, evalProg_mono hle hr⟩
    -- Compute `chkFmt`:
    have hchkFmt : ∃ r, evalProg (totalOracle emptyOracle) (6 * z.length + 40) chkFmt (.word z) =
        some (.done (.bool ((unpairWord x).isSome &&
          ((unpairWord (sndWord x)).isSome && (unpairWord (sndWord (sndWord x))).isSome))), r) := by
      obtain ⟨r1, h1⟩ := hgetR1
      obtain ⟨r2, h2⟩ := hgetR2
      have hp0 := evalProg_prim_spec (totalOracle emptyOracle) .isPairWord (.word x)
      have hp1 := evalProg_prim_spec (totalOracle emptyOracle) .isPairWord (.word (sndWord x))
      have hp2 := evalProg_prim_spec (totalOracle emptyOracle) .isPairWord (.word (sndWord (sndWord x)))
      obtain ⟨rc0, hc0⟩ := evalProg_comp_spec hgetX hp0
      obtain ⟨rc1, hc1⟩ := evalProg_comp_spec h1 hp1
      obtain ⟨rc2, hc2⟩ := evalProg_comp_spec h2 hp2
      obtain ⟨rm1, hm1⟩ := evalProg_mkPair_spec hc1 hc2
      have hand1 := evalProg_prim_spec (totalOracle emptyOracle) .boolAnd
        (.pair (.bool (unpairWord (sndWord x)).isSome) (.bool (unpairWord (sndWord (sndWord x))).isSome))
      obtain ⟨ra1, ha1⟩ := evalProg_comp_spec hm1 hand1
      obtain ⟨rm2, hm2⟩ := evalProg_mkPair_spec hc0 ha1
      have hand2 := evalProg_prim_spec (totalOracle emptyOracle) .boolAnd
        (.pair (.bool (unpairWord x).isSome)
          (.bool ((unpairWord (sndWord x)).isSome && (unpairWord (sndWord (sndWord x))).isSome)))
      obtain ⟨ra2, ha2⟩ := evalProg_comp_spec hm2 hand2
      have ha2' := evalProg_mono (g₂ := 6 * z.length + 40) (by simp only [evalPrim, valSize]; omega) ha2
      exact ⟨_, by simpa [chkFmt, evalPrim] using ha2'⟩
    obtain ⟨rfmt, hfmt⟩ := hchkFmt
    cases hu1 : unpairWord x with
    | none =>
      simp only [hu1, Option.isSome_none, Bool.false_and] at hfmt
      have hfalse := evalProg_constVal_spec (totalOracle emptyOracle) (.bool false) (.word z)
      obtain ⟨rfin, hfin⟩ := evalProg_ite_false_spec (T := .ite chkLen chkSim (.constVal (.bool false))) hfmt hfalse
      have hbud : 6 * z.length + 40 + (valSize (.bool false) + 1) + 1 ≤
          (PolyBound.linear 400).eval z.length := by
        simp only [valSize, PolyBound.linear, PolyBound.eval, Nat.pow_one]; omega
      unfold runBool runVal; rw [evalProg_mono hbud hfin]; simp only [hu1]
    | some p1 =>
      rcases p1 with ⟨codeW, r1⟩
      have hr1_eq : sndWord x = r1 := by simp [sndWord, hu1]
      have hcode_eq : fstWord x = codeW := by simp [fstWord, hu1]
      cases hu2 : unpairWord r1 with
      | none =>
        simp only [hu1, hr1_eq, hu2, Option.isSome_some, Option.isSome_none, Bool.false_and,
          Bool.true_and] at hfmt
        have hfalse := evalProg_constVal_spec (totalOracle emptyOracle) (.bool false) (.word z)
        obtain ⟨rfin, hfin⟩ := evalProg_ite_false_spec
          (T := .ite chkLen chkSim (.constVal (.bool false))) hfmt hfalse
        have hbud : 6 * z.length + 40 + (valSize (.bool false) + 1) + 1 ≤
            (PolyBound.linear 400).eval z.length := by
          simp only [valSize, PolyBound.linear, PolyBound.eval, Nat.pow_one]; omega
        unfold runBool runVal; rw [evalProg_mono hbud hfin]; simp only [hu1, hu2]
      | some p2 =>
        rcases p2 with ⟨argW, r2⟩
        have hr2_eq : sndWord r1 = r2 := by simp [sndWord, hu2]
        have harg_eq : fstWord r1 = argW := by simp [fstWord, hu2]
        cases hu3 : unpairWord r2 with
        | none =>
          simp only [hu1, hr1_eq, hu2, hr2_eq, hu3, Option.isSome_some, Option.isSome_none,
            Bool.true_and] at hfmt
          have hfalse := evalProg_constVal_spec (totalOracle emptyOracle) (.bool false) (.word z)
          obtain ⟨rfin, hfin⟩ := evalProg_ite_false_spec
            (T := .ite chkLen chkSim (.constVal (.bool false))) hfmt hfalse
          have hbud : 6 * z.length + 40 + (valSize (.bool false) + 1) + 1 ≤
              (PolyBound.linear 400).eval z.length := by
            simp only [valSize, PolyBound.linear, PolyBound.eval, Nat.pow_one]; omega
          unfold runBool runVal; rw [evalProg_mono hbud hfin]; simp only [hu1, hu2, hu3]
        | some p3 =>
          rcases p3 with ⟨budW, witLenW⟩
          have hbud_eq : fstWord r2 = budW := by simp [fstWord, hu3]
          have hwit_eq : sndWord r2 = witLenW := by simp [sndWord, hu3]
          have hcode_l : codeW.length ≤ z.length := by
            rw [← hcode_eq]; exact (fstWord_length_le x).trans hxl
          have hr1_l : r1.length ≤ z.length := by
            rw [← hr1_eq]; exact (sndWord_length_le x).trans hxl
          have harg_l : argW.length ≤ z.length := by
            rw [← harg_eq]; exact (fstWord_length_le r1).trans hr1_l
          have hr2_l : r2.length ≤ z.length := by
            rw [← hr2_eq]; exact (sndWord_length_le r1).trans hr1_l
          have hbud_l : budW.length ≤ z.length := by
            rw [← hbud_eq]; exact (fstWord_length_le r2).trans hr2_l
          have hwit_l : witLenW.length ≤ z.length := by
            rw [← hwit_eq]; exact (sndWord_length_le r2).trans hr2_l
          simp only [hu1, hr1_eq, hu2, hr2_eq, hu3, Option.isSome_some, Bool.true_and] at hfmt
          -- Compute `chkLen`:
          have hchkLen : ∃ r, evalProg (totalOracle emptyOracle) (10 * z.length + 40) chkLen (.word z) =
              some (.done (.bool (decide (w.length ≤ witLenW.length))), r) := by
            obtain ⟨rr2, hrr2⟩ := hgetR2
            rw [hr1_eq, hr2_eq] at hrr2
            have hp_w1 := evalProg_prim_spec (totalOracle emptyOracle) .wordLen (.word w)
            obtain ⟨rl1, hl1⟩ := evalProg_comp_spec hgetW hp_w1
            have hp_wit := evalProg_prim_spec (totalOracle emptyOracle) .sndWordOp (.word r2)
            obtain ⟨rwit, hwit⟩ := evalProg_comp_spec hrr2 hp_wit
            have hp_w2 := evalProg_prim_spec (totalOracle emptyOracle) .wordLen (.word witLenW)
            obtain ⟨rl2, hl2⟩ := evalProg_comp_spec (by simpa [evalPrim, hwit_eq] using hwit) hp_w2
            obtain ⟨rm, hm⟩ := evalProg_mkPair_spec hl1 hl2
            have hle_op := evalProg_prim_spec (totalOracle emptyOracle) .natLe
              (.pair (.nat w.length) (.nat witLenW.length))
            obtain ⟨rf, hf⟩ := evalProg_comp_spec hm hle_op
            have hlog1 : Nat.log2 w.length ≤ z.length := (Nat.log2_le_self _).trans hwl
            have hlog2 : Nat.log2 witLenW.length ≤ z.length := (Nat.log2_le_self _).trans hwit_l
            have hf' := evalProg_mono (g₂ := 10 * z.length + 40) (by simp only [evalPrim, valSize]; omega) hf
            exact ⟨_, by simpa [chkLen, evalPrim] using hf'⟩
          obtain ⟨rlen, hlen'⟩ := hchkLen
          by_cases hle_w : w.length ≤ witLenW.length
          · simp only [hle_w, decide_true] at hlen' ⊢
            -- Compute `simCall`:
            set simRes : LutzVal :=
              match evalProg (lookupTable []) budW.length (decodeProg (wordToNat codeW))
                  (.word (pairWord argW w)) with
              | none => .pair (.nat 0) .nil
              | some (.done out, _) => .pair (.nat 1) out
              | some (.need q, _) => .pair (.nat 2) (.word q)
            have hsimCall : ∃ r, evalProg (totalOracle emptyOracle) (40 * z.length + 120)
                simCall (.word z) = some (.done simRes, r) := by
              obtain ⟨rr1, hrr1⟩ := hgetR1
              obtain ⟨rr2, hrr2⟩ := hgetR2
              rw [hr1_eq] at hrr1; rw [hr1_eq, hr2_eq] at hrr2
              have hp_code := evalProg_prim_spec (totalOracle emptyOracle) .fstWordOp (.word x)
              obtain ⟨rcw, hcw⟩ := evalProg_comp_spec hgetX hp_code
              have hp_w2n := evalProg_prim_spec (totalOracle emptyOracle) .wordToNat (.word codeW)
              obtain ⟨rcn, hcn⟩ := evalProg_comp_spec (by simpa [evalPrim, hcode_eq] using hcw) hp_w2n
              have hnil := evalProg_constVal_spec (totalOracle emptyOracle) (.list []) (.word z)
              have hp_arg := evalProg_prim_spec (totalOracle emptyOracle) .fstWordOp (.word r1)
              obtain ⟨raw, haw⟩ := evalProg_comp_spec hrr1 hp_arg
              obtain ⟨rap, hap⟩ := evalProg_mkPair_spec (by simpa [evalPrim, harg_eq] using haw) hgetW
              have hp_pw := evalProg_prim_spec (totalOracle emptyOracle) .pairWordOp
                (.pair (.word argW) (.word w))
              obtain ⟨rpw, hpw⟩ := evalProg_comp_spec hap hp_pw
              have hp_bud := evalProg_prim_spec (totalOracle emptyOracle) .fstWordOp (.word r2)
              obtain ⟨rbw, hbw⟩ := evalProg_comp_spec hrr2 hp_bud
              have hp_blen := evalProg_prim_spec (totalOracle emptyOracle) .wordLen (.word budW)
              obtain ⟨rbl, hbl⟩ := evalProg_comp_spec (by simpa [evalPrim, hbud_eq] using hbw) hp_blen
              obtain ⟨rp3, hp3⟩ := evalProg_mkPair_spec hpw hbl
              obtain ⟨rp2, hp2⟩ := evalProg_mkPair_spec hnil hp3
              obtain ⟨rp1, hp1⟩ := evalProg_mkPair_spec hcn hp2
              have hsim_step : evalProg (totalOracle emptyOracle) ((budW.length + 4) + 1) .simTable
                  (.pair (.nat (wordToNat codeW))
                    (.pair (.list []) (.pair (.word (pairWord argW w)) (.nat budW.length)))) =
                  some (.done simRes, 0) := by
                simp only [evalProg, decodeSimArgs, Nat.le_refl, ↓reduceIte, Nat.sub_self]; rfl
              obtain ⟨rf, hf⟩ := evalProg_comp_spec hp1 hsim_step
              have hlogc : Nat.log2 (wordToNat codeW) ≤ z.length + 1 := by
                have hlt := wordToNat_lt_two_pow_succ codeW
                by_cases hz : wordToNat codeW = 0
                · rw [hz]; simp
                · by_contra hgt
                  have hge : 2 ^ (codeW.length + 1) ≤ wordToNat codeW :=
                    (Nat.pow_le_pow_right (by omega) (by omega)).trans (Nat.log2_self_le hz)
                  omega
              have hlogb : Nat.log2 budW.length ≤ z.length := (Nat.log2_le_self _).trans hbud_l
              have hf' := evalProg_mono (g₂ := 40 * z.length + 120)
                (by simp only [evalPrim, valSize, valSize.valSizeList, pairWord_length]; omega) hf
              exact ⟨_, by simpa [simCall, evalPrim] using hf'⟩
            obtain ⟨rsim, hsim⟩ := hsimCall
            have hsim_sz : valSize simRes ≤ 41 * z.length + 121 := by
              have hs := evalProg_done_size_le hsim
              simp only [valSize] at hs; omega
            have hchkSim : ∃ r, evalProg (totalOracle emptyOracle) (90 * z.length + 280)
                chkSim (.word z) = some (.done (.bool
                  (match evalProg (lookupTable []) budW.length (decodeProg (wordToNat codeW))
                      (.word (pairWord argW w)) with
                   | some (.done (.bool true), _) => true
                   | _ => false)), r) := by
              have hlst := evalProg_constVal_spec (totalOracle emptyOracle)
                (.list [.pair (.nat 1) (.bool true)]) (.word z)
              obtain ⟨rm, hm⟩ := evalProg_mkPair_spec hsim hlst
              have hmem := evalProg_prim_spec (totalOracle emptyOracle) .listMem
                (.pair simRes (.list [.pair (.nat 1) (.bool true)]))
              obtain ⟨rf, hf⟩ := evalProg_comp_spec hm hmem
              have hval_eq :
                  evalPrim .listMem (.pair simRes (.list [.pair (.nat 1) (.bool true)])) =
                  .bool (match evalProg (lookupTable []) budW.length (decodeProg (wordToNat codeW))
                      (.word (pairWord argW w)) with
                   | some (.done (.bool true), _) => true
                   | _ => false) := by
                simp only [evalPrim, List.mem_singleton, simRes]
                cases evalProg (lookupTable []) budW.length (decodeProg (wordToNat codeW))
                    (.word (pairWord argW w)) with
                | none => simp
                | some p =>
                  rcases p with ⟨res, _⟩
                  cases res with
                  | need _ => simp
                  | done val =>
                    cases val with
                    | bool bb => cases bb <;> simp
                    | _ => simp
              have hl1 : Nat.log2 1 = 0 := by decide
              have hf' := evalProg_mono (g₂ := 90 * z.length + 280) (by
                rw [hval_eq]
                simp only [valSize, valSize.valSizeList, hl1] at hsim_sz ⊢; omega) hf
              rw [hval_eq] at hf'
              exact ⟨_, by simpa [chkSim] using hf'⟩
            obtain ⟨rchk, hchk⟩ := hchkSim
            obtain ⟨rinner, hinner⟩ :=
              evalProg_ite_true_spec (F := .constVal (.bool false)) hlen' hchk
            obtain ⟨router, houter⟩ :=
              evalProg_ite_true_spec (F := .constVal (.bool false)) hfmt hinner
            have houter' := evalProg_mono (g₂ := (PolyBound.linear 400).eval z.length) (by
              simp only [PolyBound.linear, PolyBound.eval, Nat.pow_one]; omega) houter
            unfold runBool runVal; rw [houter']; simp only [hu1, hu2, hu3, hle_w, decide_true, Bool.true_and]
          · simp only [hle_w, decide_false] at hlen' ⊢
            have hfalse := evalProg_constVal_spec (totalOracle emptyOracle) (.bool false) (.word z)
            obtain ⟨rinner, hinner⟩ := evalProg_ite_false_spec (T := chkSim) hlen' hfalse
            obtain ⟨router, houter⟩ :=
              evalProg_ite_true_spec (F := .constVal (.bool false)) hfmt hinner
            have houter' := evalProg_mono (g₂ := (PolyBound.linear 400).eval z.length) (by
              simp only [valSize, PolyBound.linear, PolyBound.eval, Nat.pow_one]; omega) houter
            unfold runBool runVal; rw [houter']; simp only [hu1, hu2, hu3, hle_w, decide_false, Bool.false_and]
  refine ⟨V, PolyBound.linear 400, PolyBound.linear 1, fun z => ⟨_, hV_spec z⟩, fun x => ?_⟩
  have hrun := fun w => hV_spec (pairWord x w)
  simp only [fstWord_pairWord, sndWord_pairWord] at hrun
  cases hu1 : unpairWord x with
  | none =>
    simp only [satOracle, hu1, Bool.false_eq_true, false_iff, not_exists, not_and]
    intro w _
    have := hrun w; simp only [hu1] at this; rw [this]; decide
  | some p1 =>
    rcases p1 with ⟨codeW, r1⟩
    cases hu2 : unpairWord r1 with
    | none =>
      simp only [satOracle, hu1, hu2, Bool.false_eq_true, false_iff, not_exists, not_and]
      intro w _
      have := hrun w; simp only [hu1, hu2] at this; rw [this]; decide
    | some p2 =>
      rcases p2 with ⟨argW, r2⟩
      cases hu3 : unpairWord r2 with
      | none =>
        simp only [satOracle, hu1, hu2, hu3, Bool.false_eq_true, false_iff, not_exists, not_and]
        intro w _
        have := hrun w; simp only [hu1, hu2, hu3] at this; rw [this]; decide
      | some p3 =>
        rcases p3 with ⟨budW, witLenW⟩
        have hwit_le : witLenW.length ≤ (PolyBound.linear 1).eval x.length := by
          have h1 : r1.length ≤ x.length := by
            have := sndWord_length_le x; simpa [sndWord, hu1] using this
          have h2 : r2.length ≤ r1.length := by
            have := sndWord_length_le r1; simpa [sndWord, hu2] using this
          have h3 : witLenW.length ≤ r2.length := by
            have := sndWord_length_le r2; simpa [sndWord, hu3] using this
          simp only [PolyBound.linear, PolyBound.eval, Nat.pow_one]; omega
        simp only [satOracle, hu1, hu2, hu3, List.any_eq_true, List.mem_range]
        constructor
        · rintro ⟨k, hk, w, hw, hmatch⟩
          have hlen : w.length = k := (mem_wordsOfLen_iff k w).mp hw
          refine ⟨w, by omega, ?_⟩
          have := hrun w; simp only [hu1, hu2, hu3] at this; rw [this]
          have hle : w.length ≤ witLenW.length := by omega
          simp only [Option.some.injEq, hle, decide_true, Bool.true_and]
          exact hmatch
        · rintro ⟨w, _, hacc⟩
          have := hrun w; simp only [hu1, hu2, hu3] at this
          rw [this, Option.some.injEq, Bool.and_eq_true, decide_eq_true_eq] at hacc
          exact ⟨w.length, by omega, w, (mem_wordsOfLen_iff w.length w).mpr rfl, hacc.2⟩

/-- Every `L ∈ NP` is polynomial-time reducible to `satOracle`, hence `L ∈ P^{SAT}`. -/
theorem inNP_reduces_to_satOracle {L : Lang} (hL : InNP emptyOracle L) : InP satOracle L := by
  rcases (inSigmaP_one_iff emptyOracle L).mpr hL with ⟨B, wB, hB, hspec⟩
  rcases inP_emptyOracle_exists_oracleFree ((inPiP_zero_iff emptyOracle B).mp hB) with
    ⟨V, tB, hfree, hV⟩
  -- For input `x`, build `pairWord (natToWord (encodeProg V)) (pairWord x (pairWord (1^bud) (1^wlen)))`
  -- where `wlen = wB.eval |x|` and `bud = tB.eval (2*|x| + wlen + 1)`, then `.query` `satOracle`.
  set lenB : PolyBound := (PolyBound.linear 2).add wB
  set budB : PolyBound := tB.comp lenB
  let codeW : Word := natToWord (encodeProg V)
  let mkBud : LutzProg :=
    .comp (.mkPair (.comp (.prim .wordLen) (polyEvalProg budB)) (.constVal (.bool true)))
      (.prim .wordReplicate)
  let mkWit : LutzProg :=
    .comp (.mkPair (.comp (.prim .wordLen) (polyEvalProg wB)) (.constVal (.bool true)))
      (.prim .wordReplicate)
  let redP : LutzProg :=
    .comp
      (.mkPair (.constVal (.word codeW))
        (.comp (.mkPair .id (.comp (.mkPair mkBud mkWit) (.prim .pairWordOp))) (.prim .pairWordOp)))
      (.comp (.prim .pairWordOp) .query)
  set bigB : PolyBound :=
    ((PolyBound.const (20 + codeW.length + (budB.k + 2) ^ 2 + (wB.k + 2) ^ 2 +
        4 * (Nat.log2 budB.c + 4) + 4 * (Nat.log2 wB.c + 4))).mul
      ((budB.add wB).add (PolyBound.linear 20)))
  refine ⟨redP, bigB, fun x => ?_⟩
  have hlen_x := evalProg_prim_spec (totalOracle satOracle) .wordLen (.word x)
  obtain ⟨rb1, hb1⟩ := eval_polyEvalProg (totalOracle satOracle) budB x.length
  obtain ⟨rb2, hb2⟩ := evalProg_comp_spec hlen_x hb1
  have ht := evalProg_constVal_spec (totalOracle satOracle) (.bool true) (.word x)
  obtain ⟨rb3, hb3⟩ := evalProg_mkPair_spec hb2 ht
  have hrep1 := evalProg_prim_spec (totalOracle satOracle) .wordReplicate
    (.pair (.nat (budB.eval x.length)) (.bool true))
  obtain ⟨rb4, hb4⟩ := evalProg_comp_spec hb3 hrep1
  obtain ⟨rw1, hw1⟩ := eval_polyEvalProg (totalOracle satOracle) wB x.length
  obtain ⟨rw2, hw2⟩ := evalProg_comp_spec hlen_x hw1
  obtain ⟨rw3, hw3⟩ := evalProg_mkPair_spec hw2 ht
  have hrep2 := evalProg_prim_spec (totalOracle satOracle) .wordReplicate
    (.pair (.nat (wB.eval x.length)) (.bool true))
  obtain ⟨rw4, hw4⟩ := evalProg_comp_spec hw3 hrep2
  set budW : Word := List.replicate (budB.eval x.length) true
  set witW : Word := List.replicate (wB.eval x.length) true
  obtain ⟨rp1, hp1⟩ := evalProg_mkPair_spec hb4 hw4
  have hpw1 := evalProg_prim_spec (totalOracle satOracle) .pairWordOp (.pair (.word budW) (.word witW))
  obtain ⟨rp2, hp2⟩ := evalProg_comp_spec hp1 hpw1
  have hid := evalProg_id_spec (totalOracle satOracle) (.word x)
  obtain ⟨rp3, hp3⟩ := evalProg_mkPair_spec hid hp2
  have hpw2 := evalProg_prim_spec (totalOracle satOracle) .pairWordOp
    (.pair (.word x) (.word (pairWord budW witW)))
  obtain ⟨rp4, hp4⟩ := evalProg_comp_spec hp3 hpw2
  have hcw := evalProg_constVal_spec (totalOracle satOracle) (.word codeW) (.word x)
  obtain ⟨rp5, hp5⟩ := evalProg_mkPair_spec hcw hp4
  have hpw3 := evalProg_prim_spec (totalOracle satOracle) .pairWordOp
    (.pair (.word codeW) (.word (pairWord x (pairWord budW witW))))
  have hq := evalProg_query_spec satOracle (pairWord codeW (pairWord x (pairWord budW witW)))
  obtain ⟨rp6, hp6⟩ := evalProg_comp_spec hpw3 hq
  obtain ⟨rf, hf⟩ := evalProg_comp_spec hp5 hp6
  -- Show `satOracle (pairWord codeW (pairWord x (pairWord budW witW))) = L x`:
  have hsat_eq : satOracle (pairWord codeW (pairWord x (pairWord budW witW))) = L x := by
    apply Bool.eq_iff_iff.mpr
    rw [satOracle_spec (encodeProg V) x budW witW, hspec x]
    simp only [decodeProg_encodeProg, budW, witW, List.length_replicate]
    constructor
    · rintro ⟨w, hw, r, he⟩
      refine ⟨w, hw, ?_⟩
      have he' : evalProg (totalOracle emptyOracle) (budB.eval x.length) V (.word (pairWord x w)) =
          some (.done (.bool true), r) := by
        rwa [evalProg_oracleFree (totalOracle emptyOracle) (lookupTable []) _ hfree]
      have hlen_pw : (pairWord x w).length ≤ lenB.eval x.length := by
        have ha := (PolyBound.linear 2).le_add wB x.length
        have hlin : (PolyBound.linear 2).eval x.length = 2 * (x.length + 1) := by
          simp [PolyBound.linear, PolyBound.eval]
        simp only [pairWord_length]; dsimp only [lenB]; omega
      have htb_le : tB.eval (pairWord x w).length ≤ budB.eval x.length :=
        (tB.eval_mono hlen_pw).trans (tB.le_comp lenB x.length)
      have hrun := runBool_mono htb_le (hV (pairWord x w))
      unfold runBool runVal at hrun
      rw [he'] at hrun
      exact (Option.some.inj hrun).symm
    · rintro ⟨w, hw, hbw⟩
      have hlen_pw : (pairWord x w).length ≤ lenB.eval x.length := by
        have ha := (PolyBound.linear 2).le_add wB x.length
        have hlin : (PolyBound.linear 2).eval x.length = 2 * (x.length + 1) := by
          simp [PolyBound.linear, PolyBound.eval]
        simp only [pairWord_length]; dsimp only [lenB]; omega
      have htb_le : tB.eval (pairWord x w).length ≤ budB.eval x.length :=
        (tB.eval_mono hlen_pw).trans (tB.le_comp lenB x.length)
      have hrun := runBool_mono htb_le (hV (pairWord x w))
      rw [hbw] at hrun
      unfold runBool runVal at hrun
      cases he : evalProg (totalOracle emptyOracle) (budB.eval x.length) V (.word (pairWord x w)) with
      | none => simp [he] at hrun
      | some p =>
        rcases p with ⟨res, r⟩; simp only [he] at hrun
        cases res with
        | need _ => simp at hrun
        | done val =>
          cases val with
          | bool b =>
            simp only [Option.some.injEq] at hrun; subst hrun
            rw [evalProg_oracleFree (totalOracle emptyOracle) (lookupTable []) _ hfree] at he
            exact ⟨w, hw, r, he⟩
          | _ => simp at hrun
  have hlogx : Nat.log2 x.length ≤ x.length := Nat.log2_le_self _
  have hlogx1 : Nat.log2 (x.length + 1) ≤ x.length + 1 := Nat.log2_le_self _
  have hlogb : Nat.log2 (budB.eval x.length) ≤ budB.eval x.length := Nat.log2_le_self _
  have hlogw : Nat.log2 (wB.eval x.length) ≤ wB.eval x.length := Nat.log2_le_self _
  have ha1 := budB.le_add wB x.length
  have ha2 := (budB.add wB).le_add (PolyBound.linear 20) x.length
  have hm := (PolyBound.const (20 + codeW.length + (budB.k + 2) ^ 2 + (wB.k + 2) ^ 2 +
      4 * (Nat.log2 budB.c + 4) + 4 * (Nat.log2 wB.c + 4))).eval_mul
    ((budB.add wB).add (PolyBound.linear 20)) x.length
  have hc : (PolyBound.const (20 + codeW.length + (budB.k + 2) ^ 2 + (wB.k + 2) ^ 2 +
      4 * (Nat.log2 budB.c + 4) + 4 * (Nat.log2 wB.c + 4))).eval x.length =
      20 + codeW.length + (budB.k + 2) ^ 2 + (wB.k + 2) ^ 2 +
      4 * (Nat.log2 budB.c + 4) + 4 * (Nat.log2 wB.c + 4) := by
    simp [PolyBound.const, PolyBound.eval]
  have hlin : (PolyBound.linear 20).eval x.length = 20 * (x.length + 1) := by
    simp [PolyBound.linear, PolyBound.eval]
  have hf' := evalProg_mono (g₂ := bigB.eval x.length) (by
    dsimp only [bigB]; rw [← hm, hc]
    simp only [budW, witW, evalPrim, valSize, pairWord_length, List.length_replicate]
    nlinarith) hf
  unfold runBool runVal
  simp only [redP, mkBud, mkWit, evalPrim] at hf' ⊢
  rw [hf', hsat_eq]

/-- Exact characterization `Δ_2^P = P^{SAT}`. -/
theorem inDelta2P_emptyOracle_iff_inP_satOracle (L : Lang) :
    InDelta2P emptyOracle L ↔ InP satOracle L := by
  constructor
  · rintro ⟨B, hB, hL⟩
    exact inP_of_inP_oracle (inNP_reduces_to_satOracle hB) hL
  · intro hL
    exact ⟨satOracle, satOracle_inNP, hL⟩

/-! ## Section 2: Lowness and Extended Lowness Collapse (`Low(NP)`, `Low(Δ_2^P)`, `EL_2`, `EL_3`) -/

/-- Exact round-trip characterization of `unpairWord`. -/
theorem unpairWord_eq_some_iff (xs a b : Word) :
    unpairWord xs = some (a, b) ↔ xs = pairWord a b := by
  constructor
  · intro h
    unfold unpairWord at h
    cases hp : parseUnary xs with
    | none => simp [hp] at h
    | some p =>
      rcases p with ⟨n, rest⟩; simp only [hp] at h
      split_ifs at h with hle
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have hs := parseUnary_sound hp
        have hal : (rest.take n).length = n := by simp [List.length_take, Nat.min_eq_left hle]
        rw [hs, pairWord, hal, List.append_assoc, List.take_append_drop]
  · rintro rfl; exact unpairWord_pairWord a b

/-- Encodes a finite list of words as a single binary word via nested `pairWord`. -/
def encodeWordChain : List Word → Word
  | [] => []
  | w :: ws => pairWord w (encodeWordChain ws)

/-- Fuel-bounded decoder for `encodeWordChain`. -/
def decodeWordChainFuel : ℕ → Word → List Word
  | 0, _ => []
  | k + 1, w =>
    match unpairWord w with
    | none => []
    | some (a, b) => a :: decodeWordChainFuel k b

/-- Canonical decoder for `encodeWordChain`. -/
def decodeWordChain (w : Word) : List Word :=
  decodeWordChainFuel w.length w

/-- Length lower bound on `encodeWordChain`: always at least the list length. -/
theorem length_le_encodeWordChain_length : ∀ ws : List Word, ws.length ≤ (encodeWordChain ws).length
  | [] => by simp [encodeWordChain]
  | w :: ws => by
    have ih := length_le_encodeWordChain_length ws
    simp only [encodeWordChain, pairWord_length, List.length_cons]; omega

/-- Length upper bound on `encodeWordChain` when every entry has length `≤ M`. -/
theorem encodeWordChain_length_le (M : ℕ) :
    ∀ ws : List Word, (∀ w ∈ ws, w.length ≤ M) →
      (encodeWordChain ws).length ≤ (2 * M + 1) * ws.length
  | [], _ => by simp [encodeWordChain]
  | w :: ws, h => by
    have hw : w.length ≤ M := h w (List.mem_cons_self ..)
    have ih := encodeWordChain_length_le M ws (fun u hu => h u (List.mem_cons_of_mem _ hu))
    simp only [encodeWordChain, pairWord_length, List.length_cons]
    nlinarith

/-- Fuel-independence of `decodeWordChainFuel` once fuel exceeds the word length. -/
theorem decodeWordChainFuel_eq_of_le :
    ∀ (w : Word) (k : ℕ), w.length ≤ k → decodeWordChainFuel k w = decodeWordChain w := by
  intro w
  induction hlen : w.length using Nat.strong_induction_on generalizing w with
  | h n ih =>
    intro k hk
    unfold decodeWordChain
    cases hu : unpairWord w with
    | none =>
      cases k with
      | zero =>
        have h0 : w.length = 0 := by omega
        simp [decodeWordChainFuel, h0]
      | succ k₀ =>
        cases h0 : w.length with
        | zero => simp [decodeWordChainFuel, hu]
        | succ m => simp [decodeWordChainFuel, hu]
    | some p =>
      rcases p with ⟨a, b⟩
      have hpw : w = pairWord a b := (unpairWord_eq_some_iff w a b).mp hu
      have hblt : b.length < w.length := by rw [hpw, pairWord_length]; omega
      cases k with
      | zero => omega
      | succ k₀ =>
        cases hn : w.length with
        | zero => omega
        | succ m =>
          simp only [decodeWordChainFuel, hu, List.cons.injEq, true_and]
          have h1 := ih b.length (by omega) b rfl k₀ (by omega)
          have h2 := ih b.length (by omega) b rfl m (by omega)
          rw [h1, h2]

/-- Exact left inverse: `decodeWordChain (encodeWordChain ws) = ws`. -/
theorem decodeWordChain_encodeWordChain : ∀ ws : List Word, decodeWordChain (encodeWordChain ws) = ws
  | [] => rfl
  | w :: ws => by
    unfold decodeWordChain
    have hpos : 0 < (encodeWordChain (w :: ws)).length := by
      simp [encodeWordChain, pairWord_length]
    cases hlen : (encodeWordChain (w :: ws)).length with
    | zero => omega
    | succ m =>
      simp only [decodeWordChainFuel, encodeWordChain, unpairWord_pairWord, List.cons.injEq, true_and]
      have hle : (encodeWordChain ws).length ≤ m := by
        simp only [encodeWordChain, pairWord_length] at hlen; omega
      rw [decodeWordChainFuel_eq_of_le _ m hle, decodeWordChain_encodeWordChain ws]

/-- Oracle-free program unpacking a `pairWord`-chain `.word w` into `.list` of `.word` entries
(in reverse order). -/
def unpackWordChainProg : LutzProg :=
  let step : LutzProg :=
    .ite (.comp (.prim .fst) (.prim .isPairWord))
      (.mkPair (.comp (.prim .fst) (.prim .sndWordOp))
        (.comp (.mkPair (.comp (.prim .fst) (.prim .fstWordOp)) (.prim .snd)) (.prim .listCons)))
      .id
  .comp
    (.mkPair .id (.constVal (.list [])))
    (.comp (.iter (.comp (.prim .fst) (.prim .wordLen)) step) (.prim .snd))

/-- `unpackWordChainProg` is syntactically oracle-free. -/
theorem isOracleFree_unpackWordChainProg : isOracleFree unpackWordChainProg = true := rfl

private def unpackChainState : ℕ → Word → List LutzVal → Word × List LutzVal
  | 0, cur, acc => (cur, acc)
  | j + 1, cur, acc =>
    match unpairWord cur with
    | none => (cur, acc)
    | some (a, b) => unpackChainState j b (.word a :: acc)

private theorem unpackChainState_size :
    ∀ (j : ℕ) (cur : Word) (acc : List LutzVal),
      2 * (unpackChainState j cur acc).1.length + valSize.valSizeList (unpackChainState j cur acc).2 ≤
        2 * cur.length + valSize.valSizeList acc
  | 0, _, _ => le_refl _
  | j + 1, cur, acc => by
    cases hu : unpairWord cur with
    | none => simp [unpackChainState, hu]
    | some p =>
      rcases p with ⟨a, b⟩
      have hpw : cur = pairWord a b := (unpairWord_eq_some_iff cur a b).mp hu
      have ih := unpackChainState_size j b (.word a :: acc)
      simp only [unpackChainState, hu, valSize.valSizeList, valSize] at ih ⊢
      have hcl : cur.length = 2 * a.length + b.length + 1 := by rw [hpw, pairWord_length]
      omega

private theorem unpackChainState_snd :
    ∀ (j : ℕ) (cur : Word) (acc : List LutzVal),
      (unpackChainState j cur acc).2 = (decodeWordChainFuel j cur).reverse.map .word ++ acc
  | 0, _, _ => by simp [unpackChainState, decodeWordChainFuel]
  | j + 1, cur, acc => by
    simp only [unpackChainState, decodeWordChainFuel]
    cases hu : unpairWord cur with
    | none => simp
    | some p =>
      rcases p with ⟨a, b⟩
      rw [unpackChainState_snd j b (.word a :: acc)]
      simp [List.reverse_cons, List.map_append]

private theorem unpackChainState_succ (j : ℕ) (cur : Word) (acc : List LutzVal) :
    unpackChainState (j + 1) cur acc =
      let st := unpackChainState j cur acc
      match unpairWord st.1 with
      | none => st
      | some (a, b) => (b, .word a :: st.2) := by
  induction j generalizing cur acc with
  | zero => rfl
  | succ j ih =>
    simp only [unpackChainState]
    cases hu : unpairWord cur with
    | none => simp [hu]
    | some p =>
      rcases p with ⟨a, b⟩
      exact ih b (.word a :: acc)

/-- Exact evaluation specification for `unpackWordChainProg`. -/
theorem eval_unpackWordChainProg (O : Word → Option Bool) (w : Word) :
    ∃ r, evalProg O (80 * (w.length + 1) ^ 2) unpackWordChainProg (.word w) =
      some (.done (.list ((decodeWordChain w).reverse.map .word)), r) := by
  let step : LutzProg :=
    .ite (.comp (.prim .fst) (.prim .isPairWord))
      (.mkPair (.comp (.prim .fst) (.prim .sndWordOp))
        (.comp (.mkPair (.comp (.prim .fst) (.prim .fstWordOp)) (.prim .snd)) (.prim .listCons)))
      .id
  let f : ℕ → LutzVal := fun j =>
    let st := unpackChainState j w []
    .pair (.word st.1) (.list st.2)
  have hstep : ∀ j, ∃ r, evalProg O (24 * w.length + 60) step (f j) = some (.done (f (j + 1)), r) := by
    intro j
    set st := unpackChainState j w []
    have hsz : 2 * st.1.length + valSize.valSizeList st.2 ≤ 2 * w.length + 1 := by
      simpa [st, valSize.valSizeList] using unpackChainState_size j w []
    have hfst : evalProg O (st.1.length + 2) (.prim .fst) (f j) = some (.done (.word st.1), 0) := by
      simpa [f, st, evalPrim, valSize] using evalProg_prim_spec O .fst (f j)
    have hsnd : evalProg O (valSize.valSizeList st.2 + 1) (.prim .snd) (f j) =
        some (.done (.list st.2), 0) := by
      simpa [f, st, evalPrim, valSize] using evalProg_prim_spec O .snd (f j)
    have hisp := evalProg_prim_spec O .isPairWord (.word st.1)
    obtain ⟨rc, hc⟩ := evalProg_comp_spec hfst hisp
    have hstep_eq : f (j + 1) =
        match unpairWord st.1 with
        | none => f j
        | some (a, b) => .pair (.word b) (.list (.word a :: st.2)) := by
      simp only [f, st, unpackChainState_succ]
      cases unpairWord (unpackChainState j w []).1 <;> rfl
    rw [hstep_eq]
    cases hu : unpairWord st.1 with
    | none =>
      simp only [evalPrim, hu, Option.isSome_none] at hc
      have hid := evalProg_id_spec O (f j)
      obtain ⟨r, hr⟩ := evalProg_ite_false_spec (T := _) hc hid
      have hr' := evalProg_mono (g₂ := 24 * w.length + 60)
        (by simp only [valSize]; omega) hr
      exact ⟨_, hr'⟩
    | some p =>
      rcases p with ⟨a, b⟩
      have hpw : st.1 = pairWord a b := (unpairWord_eq_some_iff st.1 a b).mp hu
      have hfeq : fstWord st.1 = a := by simp [fstWord, hu]
      have hseq : sndWord st.1 = b := by simp [sndWord, hu]
      have hal : a.length ≤ st.1.length := by rw [hpw, pairWord_length]; omega
      have hbl : b.length ≤ st.1.length := by rw [hpw, pairWord_length]; omega
      simp only [evalPrim, hu, Option.isSome_some] at hc
      have hfw := evalProg_prim_spec O .fstWordOp (.word st.1)
      have hsw := evalProg_prim_spec O .sndWordOp (.word st.1)
      obtain ⟨r1, h1⟩ := evalProg_comp_spec hfst hsw
      obtain ⟨r2, h2⟩ := evalProg_comp_spec hfst hfw
      obtain ⟨r3, h3⟩ := evalProg_mkPair_spec h2 hsnd
      have hcons := evalProg_prim_spec O .listCons (.pair (.word (fstWord st.1)) (.list st.2))
      obtain ⟨r4, h4⟩ := evalProg_comp_spec h3 hcons
      obtain ⟨r5, h5⟩ := evalProg_mkPair_spec h1 h4
      obtain ⟨r6, h6⟩ := evalProg_ite_true_spec (F := .id) hc h5
      have h6' := evalProg_mono (g₂ := 24 * w.length + 60) (by
        simp only [evalPrim, valSize, valSize.valSizeList, hfeq, hseq] at hsz ⊢
        omega) h6
      exact ⟨_, by simpa [step, evalPrim, hfeq, hseq] using h6'⟩
  have hinit1 := evalProg_id_spec O (.word w)
  have hinit2 := evalProg_constVal_spec O (.list []) (.word w)
  obtain ⟨ri, hi⟩ := evalProg_mkPair_spec hinit1 hinit2
  have hfst0 : evalProg O (w.length + 2) (.prim .fst) (f 0) = some (.done (.word w), 0) := by
    simpa [f, unpackChainState, evalPrim, valSize] using evalProg_prim_spec O .fst (f 0)
  have hlen0 := evalProg_prim_spec O .wordLen (.word w)
  obtain ⟨rcnt, hcnt⟩ := evalProg_comp_spec hfst0 hlen0
  obtain ⟨rit, hit⟩ := evalIter_spec O step (24 * w.length + 60) f hstep w.length 0
  obtain ⟨rloop, hloop⟩ := evalProg_iter_spec hcnt (by simpa [evalPrim] using hit)
  have hsndf := evalProg_prim_spec O .snd (f w.length)
  obtain ⟨r1, h1⟩ := evalProg_comp_spec hloop hsndf
  obtain ⟨rf, hf⟩ := evalProg_comp_spec hi (by simpa [f, unpackChainState] using h1)
  have hszf : valSize.valSizeList (unpackChainState w.length w []).2 ≤ 2 * w.length + 1 := by
    have := unpackChainState_size w.length w []; simp only [valSize.valSizeList] at this; omega
  have hlogw : Nat.log2 w.length ≤ w.length := Nat.log2_le_self _
  have hf' := evalProg_mono (g₂ := 80 * (w.length + 1) ^ 2) (by
    simp only [evalPrim, valSize, valSize.valSizeList] at hszf ⊢
    nlinarith) hf
  have hres : (unpackChainState w.length w []).2 = (decodeWordChain w).reverse.map .word := by
    simpa [decodeWordChain] using unpackChainState_snd w.length w []
  exact ⟨_, by simpa [unpackWordChainProg, step, f, evalPrim, hres] using hf'⟩

/-- Generic oracle-free list universal quantifier combinator: given `P` evaluating
`.pair ctx item ↦ .bool (pred item)`, `listAllProg P` evaluates `.pair ctx (.list xs) ↦ .bool (xs.all pred)`. -/
def listAllProg (P : LutzProg) : LutzProg :=
  let getOk : LutzProg := .prim .fst
  let getCtx : LutzProg := .comp (.prim .snd) (.prim .fst)
  let getRem : LutzProg := .comp (.prim .snd) (.prim .snd)
  let step : LutzProg :=
    .ite (.comp getRem (.prim .listIsNil))
      .id
      (.mkPair
        (.comp (.mkPair getOk (.comp (.mkPair getCtx (.comp getRem (.prim .listHead))) P)) (.prim .boolAnd))
        (.mkPair getCtx (.comp getRem (.prim .listTail))))
  .comp
    (.mkPair (.constVal (.bool true)) .id)
    (.comp (.iter (.comp getRem (.prim .listLen)) step) (.prim .fst))

/-- `listAllProg P` is oracle-free whenever `P` is oracle-free. -/
theorem isOracleFree_listAllProg {P : LutzProg} (h : isOracleFree P = true) :
    isOracleFree (listAllProg P) = true := by
  simp [listAllProg, isOracleFree, h]

private theorem valSizeList_drop_le : ∀ (xs : List LutzVal) (j : ℕ),
    valSize.valSizeList (xs.drop j) ≤ valSize.valSizeList xs
  | [], _ => by simp [valSize.valSizeList]
  | _ :: _, 0 => le_refl _
  | x :: xs, j + 1 => by
    simp only [List.drop_succ_cons, valSize.valSizeList]
    have := valSizeList_drop_le xs j
    omega

/-- Exact evaluation specification for `listAllProg P`. -/
theorem eval_listAllProg {O : Word → Option Bool} {P : LutzProg} {ctx : LutzVal}
    {xs : List LutzVal} {pred : LutzVal → Bool} {B : ℕ}
    (hP : ∀ x ∈ xs, ∃ r, evalProg O B P (.pair ctx x) = some (.done (.bool (pred x)), r)) :
    ∃ r, evalProg O ((xs.length + 1) * (B + 20 * (valSize ctx + valSize (.list xs)) + 60) + 40)
      (listAllProg P) (.pair ctx (.list xs)) = some (.done (.bool (xs.all pred)), r) := by
  let getOk : LutzProg := .prim .fst
  let getCtx : LutzProg := .comp (.prim .snd) (.prim .fst)
  let getRem : LutzProg := .comp (.prim .snd) (.prim .snd)
  let step : LutzProg :=
    .ite (.comp getRem (.prim .listIsNil))
      .id
      (.mkPair
        (.comp (.mkPair getOk (.comp (.mkPair getCtx (.comp getRem (.prim .listHead))) P)) (.prim .boolAnd))
        (.mkPair getCtx (.comp getRem (.prim .listTail))))
  let S : ℕ := valSize ctx + valSize (.list xs)
  let stepBud : ℕ := B + 20 * S + 50
  let f : ℕ → LutzVal := fun j =>
    .pair (.bool ((xs.take j).all pred)) (.pair ctx (.list (xs.drop j)))
  have hstep : ∀ j, ∃ r, evalProg O stepBud step (f j) = some (.done (f (j + 1)), r) := by
    intro j
    have hsnd0 : evalProg O (valSize (.pair ctx (.list (xs.drop j))) + 1) (.prim .snd) (f j) =
        some (.done (.pair ctx (.list (xs.drop j))), 0) := by
      simpa [f, evalPrim] using evalProg_prim_spec O .snd (f j)
    have hctx0 : evalProg O (valSize ctx + 1) (.prim .fst) (.pair ctx (.list (xs.drop j))) =
        some (.done ctx, 0) := by
      simpa [evalPrim] using evalProg_prim_spec O .fst (.pair ctx (.list (xs.drop j)))
    have hrem0 : evalProg O (valSize (.list (xs.drop j)) + 1) (.prim .snd)
        (.pair ctx (.list (xs.drop j))) = some (.done (.list (xs.drop j)), 0) := by
      simpa [evalPrim] using evalProg_prim_spec O .snd (.pair ctx (.list (xs.drop j)))
    obtain ⟨rc1, hctx⟩ := evalProg_comp_spec hsnd0 hctx0
    obtain ⟨rr1, hrem⟩ := evalProg_comp_spec hsnd0 hrem0
    have hisnil := evalProg_prim_spec O .listIsNil (.list (xs.drop j))
    obtain ⟨rnil, hnil⟩ := evalProg_comp_spec hrem hisnil
    have hdrop_sz : valSize (.list (xs.drop j)) ≤ valSize (.list xs) := by
      simp only [valSize]; have := valSizeList_drop_le xs j; omega
    cases hdj : xs.drop j with
    | nil =>
      have hge : xs.length ≤ j := List.drop_eq_nil_iff.mp hdj
      have htake1 : xs.take j = xs := List.take_of_length_le hge
      have htake2 : xs.take (j + 1) = xs := List.take_of_length_le (by omega)
      have hdrop2 : xs.drop (j + 1) = [] := List.drop_eq_nil_iff.mpr (by omega)
      have hf_eq : f (j + 1) = f j := by simp [f, htake1, htake2, hdj, hdrop2]
      simp only [evalPrim, hdj, List.isEmpty_nil] at hnil
      have hid := evalProg_id_spec O (f j)
      obtain ⟨r, hr⟩ := evalProg_ite_true_spec (F := _) hnil hid
      have hr' := evalProg_mono (g₂ := stepBud) (by
        simp only [stepBud, S, valSize, valSize.valSizeList] at hdrop_sz ⊢; omega) hr
      exact ⟨_, by simpa [step, hf_eq] using hr'⟩
    | cons a rest =>
      have hlt : j < xs.length := by
        by_contra hge
        have : xs.drop j = [] := List.drop_eq_nil_iff.mpr (by omega)
        rw [this] at hdj; cases hdj
      have ha_eq : xs[j] = a := by
        have h := List.drop_eq_getElem_cons hlt
        rw [hdj] at h; exact (List.cons.inj h).1.symm
      have hrest_eq : xs.drop (j + 1) = rest := by
        have h := List.drop_eq_getElem_cons hlt
        rw [hdj] at h; exact (List.cons.inj h).2.symm
      have ha_mem : a ∈ xs := by rw [← ha_eq]; exact List.getElem_mem hlt
      have htake_succ : (xs.take (j + 1)).all pred = ((xs.take j).all pred && pred a) := by
        rw [List.take_succ_eq_append_getElem hlt, List.all_append, ha_eq]
        simp
      have ha_sz : valSize a ≤ valSize (.list xs) := by
        have : valSize (.list (a :: rest)) ≤ valSize (.list xs) := by rwa [← hdj]
        simp only [valSize, valSize.valSizeList] at this ⊢; omega
      have hrest_sz : valSize (.list rest) ≤ valSize (.list xs) := by
        have : valSize (.list (a :: rest)) ≤ valSize (.list xs) := by rwa [← hdj]
        simp only [valSize, valSize.valSizeList] at this ⊢; omega
      simp only [evalPrim, hdj, List.isEmpty_cons] at hnil
      have hok : evalProg O 2 (.prim .fst) (f j) =
          some (.done (.bool ((xs.take j).all pred)), 0) := by
        simpa [f, evalPrim, valSize] using evalProg_prim_spec O .fst (f j)
      have hhd : evalProg O (valSize a + 1) (.prim .listHead) (.list (a :: rest)) =
          some (.done a, 0) := by
        simpa [evalPrim] using evalProg_prim_spec O .listHead (.list (a :: rest))
      have htl : evalProg O (valSize (.list rest) + 1) (.prim .listTail) (.list (a :: rest)) =
          some (.done (.list rest), 0) := by
        simpa [evalPrim] using evalProg_prim_spec O .listTail (.list (a :: rest))
      obtain ⟨rhd, hhd'⟩ := evalProg_comp_spec (by simpa [hdj] using hrem) hhd
      obtain ⟨rtl, htl'⟩ := evalProg_comp_spec (by simpa [hdj] using hrem) htl
      obtain ⟨rp1, hp1⟩ := evalProg_mkPair_spec hctx hhd'
      obtain ⟨rp2, hp2⟩ := hP a ha_mem
      obtain ⟨rp3, hp3⟩ := evalProg_comp_spec hp1 hp2
      obtain ⟨rp4, hp4⟩ := evalProg_mkPair_spec hok hp3
      have hand := evalProg_prim_spec O .boolAnd (.pair (.bool ((xs.take j).all pred)) (.bool (pred a)))
      obtain ⟨rp5, hp5⟩ := evalProg_comp_spec hp4 hand
      obtain ⟨rp6, hp6⟩ := evalProg_mkPair_spec hctx htl'
      obtain ⟨rp7, hp7⟩ := evalProg_mkPair_spec hp5 hp6
      obtain ⟨rf, hf⟩ := evalProg_ite_false_spec (T := .id) hnil hp7
      have hcons_sz : valSize.valSizeList (a :: rest) ≤ valSize.valSizeList xs := by
        rw [← hdj]; exact valSizeList_drop_le xs j
      have hf' := evalProg_mono (g₂ := stepBud) (by
        simp only [stepBud, S, evalPrim, valSize] at hdrop_sz ha_sz hrest_sz hcons_sz ⊢
        omega) hf
      have hf_eq : f (j + 1) = .pair (.bool ((xs.take j).all pred && pred a))
          (.pair ctx (.list rest)) := by
        simp [f, htake_succ, hrest_eq]
      exact ⟨_, by simpa [step, hf_eq, evalPrim] using hf'⟩
  have ht := evalProg_constVal_spec O (.bool true) (.pair ctx (.list xs))
  have hid := evalProg_id_spec O (.pair ctx (.list xs))
  obtain ⟨ri, hi⟩ := evalProg_mkPair_spec ht hid
  have hsnd0 : evalProg O (valSize (.pair ctx (.list xs)) + 1) (.prim .snd) (f 0) =
      some (.done (.pair ctx (.list xs)), 0) := by
    simpa [f, evalPrim] using evalProg_prim_spec O .snd (f 0)
  have hrem0 : evalProg O (valSize (.list xs) + 1) (.prim .snd) (.pair ctx (.list xs)) =
      some (.done (.list xs), 0) := by
    simpa [evalPrim] using evalProg_prim_spec O .snd (.pair ctx (.list xs))
  obtain ⟨rr0, hrem⟩ := evalProg_comp_spec hsnd0 hrem0
  have hlen0 := evalProg_prim_spec O .listLen (.list xs)
  obtain ⟨rcnt, hcnt⟩ := evalProg_comp_spec hrem hlen0
  obtain ⟨rit, hit⟩ := evalIter_spec O step stepBud f hstep xs.length 0
  obtain ⟨rloop, hloop⟩ := evalProg_iter_spec hcnt (by simpa [evalPrim] using hit)
  have hfstf := evalProg_prim_spec O .fst (f xs.length)
  obtain ⟨r1, h1⟩ := evalProg_comp_spec hloop hfstf
  obtain ⟨rf, hf⟩ := evalProg_comp_spec hi (by simpa [f] using h1)
  have hlogl : Nat.log2 xs.length ≤ valSize (.list xs) := by
    have h1 : xs.length ≤ valSize.valSizeList xs := by
      clear * -; induction xs with
      | nil => simp [valSize.valSizeList]
      | cons a as ih => simp only [List.length_cons, valSize.valSizeList]; have := valSize_pos a; omega
    have h2 := Nat.log2_le_self xs.length
    simp only [valSize]; omega
  have hf' := evalProg_mono
    (g₂ := (xs.length + 1) * (B + 20 * (valSize ctx + valSize (.list xs)) + 60) + 40) (by
      simp only [stepBud, S, evalPrim, valSize] at hlogl ⊢
      nlinarith) hf
  exact ⟨_, by simpa [listAllProg, step, f, evalPrim] using hf'⟩

/-- Generic oracle-free list map combinator: given `F` mapping `.pair ctx item ↦ f item`,
`listMapProg F` maps `.pair ctx (.list xs) ↦ .list ((xs.map f).reverse)`. -/
def listMapProg (F : LutzProg) : LutzProg :=
  let getAcc : LutzProg := .prim .fst
  let getCtx : LutzProg := .comp (.prim .snd) (.prim .fst)
  let getRem : LutzProg := .comp (.prim .snd) (.prim .snd)
  let step : LutzProg :=
    .ite (.comp getRem (.prim .listIsNil))
      .id
      (.mkPair
        (.comp (.mkPair (.comp (.mkPair getCtx (.comp getRem (.prim .listHead))) F) getAcc)
          (.prim .listCons))
        (.mkPair getCtx (.comp getRem (.prim .listTail))))
  .comp
    (.mkPair (.constVal (.list [])) .id)
    (.comp (.iter (.comp getRem (.prim .listLen)) step) (.prim .fst))

/-- `listMapProg F` is oracle-free whenever `F` is oracle-free. -/
theorem isOracleFree_listMapProg {F : LutzProg} (h : isOracleFree F = true) :
    isOracleFree (listMapProg F) = true := by
  simp [listMapProg, isOracleFree, h]

/-- Bit-size bound for a mapped list of `LutzVal` values. -/
theorem valSizeList_map_le {α : Type} (xs : List α) (g : α → LutzVal) (M : ℕ)
    (hM : ∀ x ∈ xs, valSize (g x) ≤ M) :
    valSize.valSizeList (xs.map g) ≤ xs.length * (M + 1) + 1 := by
  induction xs with
  | nil => simp [valSize.valSizeList]
  | cons a as ih =>
    have ha := hM a (List.mem_cons_self ..)
    have ih' := ih (fun u hu => hM u (List.mem_cons_of_mem _ hu))
    simp only [List.map_cons, valSize.valSizeList, List.length_cons]
    nlinarith

/-- Reversing a `List LutzVal` preserves `valSize.valSizeList`. -/
theorem valSizeList_reverse : ∀ xs : List LutzVal,
    valSize.valSizeList xs.reverse = valSize.valSizeList xs := by
  have happ : ∀ a b : List LutzVal,
      valSize.valSizeList (a ++ b) + 1 = valSize.valSizeList a + valSize.valSizeList b := by
    intro a b; induction a with
    | nil => simp [valSize.valSizeList]; omega
    | cons u us ih => simp [valSize.valSizeList]; omega
  intro xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have h := happ xs.reverse [x]
    simp only [List.reverse_cons, valSize.valSizeList, ih] at h ⊢
    omega

/-- Exact evaluation specification for `listMapProg F`. -/
theorem eval_listMapProg {O : Word → Option Bool} {F : LutzProg} {ctx : LutzVal}
    {xs : List LutzVal} {g : LutzVal → LutzVal} {B M : ℕ}
    (hF : ∀ x ∈ xs, ∃ r, evalProg O B F (.pair ctx x) = some (.done (g x), r))
    (hM : ∀ x ∈ xs, valSize (g x) ≤ M) :
    ∃ r, evalProg O
      ((xs.length + 1) * (B + 20 * (valSize ctx + valSize (.list xs) + xs.length * (M + 1) + M) + 60) + 40)
      (listMapProg F) (.pair ctx (.list xs)) = some (.done (.list ((xs.map g).reverse)), r) := by
  let getAcc : LutzProg := .prim .fst
  let getCtx : LutzProg := .comp (.prim .snd) (.prim .fst)
  let getRem : LutzProg := .comp (.prim .snd) (.prim .snd)
  let step : LutzProg :=
    .ite (.comp getRem (.prim .listIsNil))
      .id
      (.mkPair
        (.comp (.mkPair (.comp (.mkPair getCtx (.comp getRem (.prim .listHead))) F) getAcc)
          (.prim .listCons))
        (.mkPair getCtx (.comp getRem (.prim .listTail))))
  let S : ℕ := valSize ctx + valSize (.list xs) + xs.length * (M + 1) + M
  let stepBud : ℕ := B + 20 * S + 50
  let stF : ℕ → LutzVal := fun j =>
    .pair (.list (((xs.take j).map g).reverse)) (.pair ctx (.list (xs.drop j)))
  have hstep : ∀ j, ∃ r, evalProg O stepBud step (stF j) = some (.done (stF (j + 1)), r) := by
    intro j
    have hacc_sz : valSize (.list (((xs.take j).map g).reverse)) ≤ xs.length * (M + 1) + 1 := by
      simp only [valSize, valSizeList_reverse]
      have h1 := valSizeList_map_le (xs.take j) g M (fun u hu => hM u (List.mem_of_mem_take hu))
      have h2 : (xs.take j).length ≤ xs.length := List.length_take_le' j xs
      have h3 : (xs.take j).length * (M + 1) ≤ xs.length * (M + 1) := Nat.mul_le_mul_right (M + 1) h2
      omega
    have hdrop_sz : valSize (.list (xs.drop j)) ≤ valSize (.list xs) := by
      simp only [valSize]; have := valSizeList_drop_le xs j; omega
    have hsnd0 : evalProg O (valSize (.pair ctx (.list (xs.drop j))) + 1) (.prim .snd) (stF j) =
        some (.done (.pair ctx (.list (xs.drop j))), 0) := by
      simpa [stF, evalPrim] using evalProg_prim_spec O .snd (stF j)
    have hctx0 : evalProg O (valSize ctx + 1) (.prim .fst) (.pair ctx (.list (xs.drop j))) =
        some (.done ctx, 0) := by
      simpa [evalPrim] using evalProg_prim_spec O .fst (.pair ctx (.list (xs.drop j)))
    have hrem0 : evalProg O (valSize (.list (xs.drop j)) + 1) (.prim .snd)
        (.pair ctx (.list (xs.drop j))) = some (.done (.list (xs.drop j)), 0) := by
      simpa [evalPrim] using evalProg_prim_spec O .snd (.pair ctx (.list (xs.drop j)))
    obtain ⟨rc1, hctx⟩ := evalProg_comp_spec hsnd0 hctx0
    obtain ⟨rr1, hrem⟩ := evalProg_comp_spec hsnd0 hrem0
    have hisnil := evalProg_prim_spec O .listIsNil (.list (xs.drop j))
    obtain ⟨rnil, hnil⟩ := evalProg_comp_spec hrem hisnil
    cases hdj : xs.drop j with
    | nil =>
      have hge : xs.length ≤ j := List.drop_eq_nil_iff.mp hdj
      have htake1 : xs.take j = xs := List.take_of_length_le hge
      have htake2 : xs.take (j + 1) = xs := List.take_of_length_le (by omega)
      have hdrop2 : xs.drop (j + 1) = [] := List.drop_eq_nil_iff.mpr (by omega)
      have hf_eq : stF (j + 1) = stF j := by dsimp only [stF]; rw [htake1, htake2, hdj, hdrop2]
      simp only [evalPrim, hdj, List.isEmpty_nil] at hnil
      have hid := evalProg_id_spec O (stF j)
      obtain ⟨r, hr⟩ := evalProg_ite_true_spec (F := _) hnil hid
      have hr' := evalProg_mono (g₂ := stepBud) (by
        simp only [stepBud, S, valSize, valSize.valSizeList] at hdrop_sz hacc_sz ⊢; omega) hr
      exact ⟨_, by simpa [step, hf_eq] using hr'⟩
    | cons a rest =>
      have hlt : j < xs.length := by
        by_contra hge
        have : xs.drop j = [] := List.drop_eq_nil_iff.mpr (by omega)
        rw [this] at hdj; cases hdj
      have ha_eq : xs[j] = a := by
        have h := List.drop_eq_getElem_cons hlt
        rw [hdj] at h; exact (List.cons.inj h).1.symm
      have hrest_eq : xs.drop (j + 1) = rest := by
        have h := List.drop_eq_getElem_cons hlt
        rw [hdj] at h; exact (List.cons.inj h).2.symm
      have ha_mem : a ∈ xs := by rw [← ha_eq]; exact List.getElem_mem hlt
      have hga_sz : valSize (g a) ≤ M := hM a ha_mem
      have ha_sz : valSize a ≤ valSize (.list xs) := by
        have : valSize (.list (a :: rest)) ≤ valSize (.list xs) := by rwa [← hdj]
        simp only [valSize, valSize.valSizeList] at this ⊢; omega
      have hrest_sz : valSize (.list rest) ≤ valSize (.list xs) := by
        have : valSize (.list (a :: rest)) ≤ valSize (.list xs) := by rwa [← hdj]
        simp only [valSize, valSize.valSizeList] at this ⊢; omega
      have htake_succ : ((xs.take (j + 1)).map g).reverse = g a :: ((xs.take j).map g).reverse := by
        rw [List.take_succ_eq_append_getElem hlt, ha_eq, List.map_append, List.reverse_append]
        simp
      simp only [evalPrim, hdj, List.isEmpty_cons] at hnil
      have hacc : evalProg O (valSize (.list (((xs.take j).map g).reverse)) + 1) (.prim .fst) (stF j) =
          some (.done (.list (((xs.take j).map g).reverse)), 0) := by
        simpa [stF, evalPrim] using evalProg_prim_spec O .fst (stF j)
      have hhd : evalProg O (valSize a + 1) (.prim .listHead) (.list (a :: rest)) =
          some (.done a, 0) := by
        simpa [evalPrim] using evalProg_prim_spec O .listHead (.list (a :: rest))
      have htl : evalProg O (valSize (.list rest) + 1) (.prim .listTail) (.list (a :: rest)) =
          some (.done (.list rest), 0) := by
        simpa [evalPrim] using evalProg_prim_spec O .listTail (.list (a :: rest))
      obtain ⟨rhd, hhd'⟩ := evalProg_comp_spec (by simpa [hdj] using hrem) hhd
      obtain ⟨rtl, htl'⟩ := evalProg_comp_spec (by simpa [hdj] using hrem) htl
      obtain ⟨rp1, hp1⟩ := evalProg_mkPair_spec hctx hhd'
      obtain ⟨rp2, hp2⟩ := hF a ha_mem
      obtain ⟨rp3, hp3⟩ := evalProg_comp_spec hp1 hp2
      obtain ⟨rp4, hp4⟩ := evalProg_mkPair_spec hp3 hacc
      have hcons := evalProg_prim_spec O .listCons (.pair (g a) (.list (((xs.take j).map g).reverse)))
      obtain ⟨rp5, hp5⟩ := evalProg_comp_spec hp4 hcons
      obtain ⟨rp6, hp6⟩ := evalProg_mkPair_spec hctx htl'
      obtain ⟨rp7, hp7⟩ := evalProg_mkPair_spec hp5 hp6
      obtain ⟨rf, hf⟩ := evalProg_ite_false_spec (T := .id) hnil hp7
      have hcons_sz : valSize.valSizeList (a :: rest) ≤ valSize.valSizeList xs := by
        rw [← hdj]; exact valSizeList_drop_le xs j
      have hf' := evalProg_mono (g₂ := stepBud) (by
        simp only [stepBud, S, evalPrim, valSize, valSize.valSizeList] at hdrop_sz hacc_sz ha_sz ⊢
        simp only [valSize, valSize.valSizeList] at hrest_sz hga_sz hcons_sz
        omega) hf
      have hf_eq : stF (j + 1) = .pair (.list (g a :: ((xs.take j).map g).reverse))
          (.pair ctx (.list rest)) := by
        dsimp only [stF]; rw [htake_succ, hrest_eq]
      exact ⟨_, by simpa [step, hf_eq, evalPrim] using hf'⟩
  have ht := evalProg_constVal_spec O (.list []) (.pair ctx (.list xs))
  have hid := evalProg_id_spec O (.pair ctx (.list xs))
  obtain ⟨ri, hi⟩ := evalProg_mkPair_spec ht hid
  have hsnd0 : evalProg O (valSize (.pair ctx (.list xs)) + 1) (.prim .snd) (stF 0) =
      some (.done (.pair ctx (.list xs)), 0) := by
    simpa [stF, evalPrim] using evalProg_prim_spec O .snd (stF 0)
  have hrem0 : evalProg O (valSize (.list xs) + 1) (.prim .snd) (.pair ctx (.list xs)) =
      some (.done (.list xs), 0) := by
    simpa [evalPrim] using evalProg_prim_spec O .snd (.pair ctx (.list xs))
  obtain ⟨rr0, hrem⟩ := evalProg_comp_spec hsnd0 hrem0
  have hlen0 := evalProg_prim_spec O .listLen (.list xs)
  obtain ⟨rcnt, hcnt⟩ := evalProg_comp_spec hrem hlen0
  obtain ⟨rit, hit⟩ := evalIter_spec O step stepBud stF hstep xs.length 0
  obtain ⟨rloop, hloop⟩ := evalProg_iter_spec hcnt (by simpa [evalPrim] using hit)
  have hfstf : evalProg O (valSize (.list ((xs.map g).reverse)) + 1) (.prim .fst) (stF xs.length) =
      some (.done (.list ((xs.map g).reverse)), 0) := by
    simpa [stF, evalPrim, List.take_length] using evalProg_prim_spec O .fst (stF xs.length)
  obtain ⟨r1, h1⟩ := evalProg_comp_spec hloop hfstf
  obtain ⟨rf, hf⟩ := evalProg_comp_spec hi (by simpa [stF] using h1)
  have hlogl : Nat.log2 xs.length ≤ valSize (.list xs) := by
    have h1 : xs.length ≤ valSize.valSizeList xs := by
      clear * -; induction xs with
      | nil => simp [valSize.valSizeList]
      | cons a as ih => simp only [List.length_cons, valSize.valSizeList]; have := valSize_pos a; omega
    have h2 := Nat.log2_le_self xs.length
    simp only [valSize]; omega
  have hf_acc_sz : valSize (.list ((xs.map g).reverse)) ≤ xs.length * (M + 1) + 1 := by
    simp only [valSize, valSizeList_reverse]
    have := valSizeList_map_le xs g M hM; omega
  have hf' := evalProg_mono
    (g₂ := (xs.length + 1) * (B + 20 * (valSize ctx + valSize (.list xs) + xs.length * (M + 1) + M) + 60) + 40) (by
      simp only [stepBud, S, evalPrim, valSize, valSize.valSizeList] at hlogl hf_acc_sz ⊢
      nlinarith) hf
  exact ⟨_, by simpa [listMapProg, step] using hf'⟩

/-- If a table `tbl` agrees with total oracle `A` wherever defined and `evalProg (lookupTable tbl) g P v`
pauses at `.need q`, then `lookupTable tbl q = none` and `q` appears in `queriesProg (totalOracle A) g P v`. -/
theorem evalProg_need_mem_queriesProg {A : Oracle} {tbl : List LutzVal}
    (hsound : ∀ q b, lookupTable tbl q = some b → A q = b) :
    ∀ (g : ℕ) (P : LutzProg) (v : LutzVal) (q : Word) (r : ℕ),
      evalProg (lookupTable tbl) g P v = some (.need q, r) →
      lookupTable tbl q = none ∧ q ∈ queriesProg (totalOracle A) g P v :=
  fun g => (aux g).1
where
  aux : ∀ g : ℕ,
      (∀ P v q r, evalProg (lookupTable tbl) g P v = some (.need q, r) →
        lookupTable tbl q = none ∧ q ∈ queriesProg (totalOracle A) g P v) ∧
      (∀ n S v q r, evalIter (lookupTable tbl) g n S v = some (.need q, r) →
        lookupTable tbl q = none ∧ q ∈ queriesIter (totalOracle A) g n S v) := by
    intro g
    induction g using Nat.strong_induction_on with
    | h g ih =>
      constructor
      · intro P v q r he
        cases g with
        | zero => simp [evalProg] at he
        | succ g₀ =>
          have ihP := (ih g₀ (by omega)).1
          cases P with
          | id => simp [evalProg] at he
          | constVal _ | prim _ => simp only [evalProg] at he; split_ifs at he; simp at he
          | simTable =>
            simp only [evalProg] at he
            cases hd : decodeSimArgs v with
            | none => simp [hd] at he
            | some t =>
              rcases t with ⟨code, tbl', av, bud⟩; simp only [hd] at he
              split_ifs at he; simp at he
          | query =>
            cases v with
            | word q0 =>
              simp only [evalProg] at he
              cases ho : lookupTable tbl q0 with
              | some b => simp [ho] at he
              | none =>
                simp only [ho, Option.some.injEq, Prod.mk.injEq, EvalRes.need.injEq] at he
                rcases he with ⟨rfl, rfl⟩
                exact ⟨ho, by simp [queriesProg]⟩
            | _ => simp [evalProg] at he
          | comp P Q =>
            simp only [evalProg] at he
            cases h1 : evalProg (lookupTable tbl) g₀ P v with
            | none => simp [h1] at he
            | some p1 =>
              rcases p1 with ⟨r1, g1⟩; simp only [h1] at he; have hg1 := evalProg_rem_lt h1
              cases r1 with
              | need q0 =>
                simp only [Option.some.injEq, Prod.mk.injEq, EvalRes.need.injEq] at he
                rcases he with ⟨rfl, rfl⟩
                obtain ⟨hn, hm⟩ := ihP P v q0 g1 h1
                refine ⟨hn, ?_⟩
                simp only [queriesProg]
                cases h1A : evalProg (totalOracle A) g₀ P v with
                | none => exact hm
                | some pA =>
                  rcases pA with ⟨rA, gA⟩
                  cases rA with
                  | need _ => exact hm
                  | done _ => exact List.mem_append_left _ hm
              | done w =>
                have h1A := evalProg_table_sound hsound h1
                obtain ⟨hn, hm⟩ := (ih (min g1 g₀) (by omega)).1 Q w q r he
                exact ⟨hn, by simp only [queriesProg, h1A]; exact List.mem_append_right _ hm⟩
          | mkPair P Q =>
            simp only [evalProg] at he
            cases h1 : evalProg (lookupTable tbl) g₀ P v with
            | none => simp [h1] at he
            | some p1 =>
              rcases p1 with ⟨r1, g1⟩; simp only [h1] at he; have hg1 := evalProg_rem_lt h1
              cases r1 with
              | need q0 =>
                simp only [Option.some.injEq, Prod.mk.injEq, EvalRes.need.injEq] at he
                rcases he with ⟨rfl, rfl⟩
                obtain ⟨hn, hm⟩ := ihP P v q0 g1 h1
                refine ⟨hn, ?_⟩
                simp only [queriesProg]
                cases h1A : evalProg (totalOracle A) g₀ P v with
                | none => exact hm
                | some pA =>
                  rcases pA with ⟨rA, gA⟩
                  cases rA with
                  | need _ => exact hm
                  | done _ => exact List.mem_append_left _ hm
              | done a =>
                have h1A := evalProg_table_sound hsound h1
                cases h2 : evalProg (lookupTable tbl) (min g1 g₀) Q v with
                | none => simp [h2] at he
                | some p2 =>
                  rcases p2 with ⟨r2, g2⟩; simp only [h2] at he
                  cases r2 with
                  | need q0 =>
                    simp only [Option.some.injEq, Prod.mk.injEq, EvalRes.need.injEq] at he
                    rcases he with ⟨rfl, rfl⟩
                    obtain ⟨hn, hm⟩ := (ih (min g1 g₀) (by omega)).1 Q v q0 g2 h2
                    exact ⟨hn, by simp only [queriesProg, h1A]; exact List.mem_append_right _ hm⟩
                  | done b => dsimp only at he; split_ifs at he; simp at he
          | ite C T F =>
            simp only [evalProg] at he
            cases h1 : evalProg (lookupTable tbl) g₀ C v with
            | none => simp [h1] at he
            | some p1 =>
              rcases p1 with ⟨r1, g1⟩; simp only [h1] at he; have hg1 := evalProg_rem_lt h1
              cases r1 with
              | need q0 =>
                simp only [Option.some.injEq, Prod.mk.injEq, EvalRes.need.injEq] at he
                rcases he with ⟨rfl, rfl⟩
                obtain ⟨hn, hm⟩ := ihP C v q0 g1 h1
                refine ⟨hn, ?_⟩
                simp only [queriesProg]
                cases h1A : evalProg (totalOracle A) g₀ C v with
                | none => exact hm
                | some pA =>
                  rcases pA with ⟨rA, gA⟩
                  cases rA with
                  | need _ => exact hm
                  | done val =>
                    cases val with
                    | bool b => cases b <;> exact List.mem_append_left _ hm
                    | _ => exact hm
              | done val =>
                have h1A := evalProg_table_sound hsound h1
                cases val with
                | bool b =>
                  cases b
                  · obtain ⟨hn, hm⟩ := (ih (min g1 g₀) (by omega)).1 F v q r he
                    exact ⟨hn, by simp only [queriesProg, h1A]; exact List.mem_append_right _ hm⟩
                  · obtain ⟨hn, hm⟩ := (ih (min g1 g₀) (by omega)).1 T v q r he
                    exact ⟨hn, by simp only [queriesProg, h1A]; exact List.mem_append_right _ hm⟩
                | _ => simp at he
          | iter C S =>
            simp only [evalProg] at he
            cases h1 : evalProg (lookupTable tbl) g₀ C v with
            | none => simp [h1] at he
            | some p1 =>
              rcases p1 with ⟨r1, g1⟩; simp only [h1] at he; have hg1 := evalProg_rem_lt h1
              cases r1 with
              | need q0 =>
                simp only [Option.some.injEq, Prod.mk.injEq, EvalRes.need.injEq] at he
                rcases he with ⟨rfl, rfl⟩
                obtain ⟨hn, hm⟩ := ihP C v q0 g1 h1
                refine ⟨hn, ?_⟩
                simp only [queriesProg]
                cases h1A : evalProg (totalOracle A) g₀ C v with
                | none => exact hm
                | some pA =>
                  rcases pA with ⟨rA, gA⟩
                  cases rA with
                  | need _ => exact hm
                  | done val =>
                    cases val with
                    | nat _ => exact List.mem_append_left _ hm
                    | _ => exact hm
              | done val =>
                have h1A := evalProg_table_sound hsound h1
                cases val with
                | nat n =>
                  obtain ⟨hn, hm⟩ := (ih (min g1 g₀) (by omega)).2 n S v q r he
                  exact ⟨hn, by simp only [queriesProg, h1A]; exact List.mem_append_right _ hm⟩
                | _ => simp at he
      · intro n S v q r he
        cases n with
        | zero => simp [evalIter] at he
        | succ n₀ =>
          cases g with
          | zero => simp [evalIter] at he
          | succ g₀ =>
            simp only [evalIter] at he
            cases h1 : evalProg (lookupTable tbl) g₀ S v with
            | none => simp [h1] at he
            | some p1 =>
              rcases p1 with ⟨r1, g1⟩; simp only [h1] at he; have hg1 := evalProg_rem_lt h1
              cases r1 with
              | need q0 =>
                simp only [Option.some.injEq, Prod.mk.injEq, EvalRes.need.injEq] at he
                rcases he with ⟨rfl, rfl⟩
                obtain ⟨hn, hm⟩ := (ih g₀ (by omega)).1 S v q0 g1 h1
                refine ⟨hn, ?_⟩
                simp only [queriesIter]
                cases h1A : evalProg (totalOracle A) g₀ S v with
                | none => exact hm
                | some pA =>
                  rcases pA with ⟨rA, gA⟩
                  cases rA with
                  | need _ => exact hm
                  | done _ => exact List.mem_append_left _ hm
              | done w =>
                have h1A := evalProg_table_sound hsound h1
                obtain ⟨hn, hm⟩ := (ih (min g1 g₀) (by omega)).2 n₀ S w q r he
                exact ⟨hn, by simp only [queriesIter, h1A]; exact List.mem_append_right _ hm⟩

/-- If a table `tbl` agrees with total oracle `A` wherever defined and
`evalProg (totalOracle A) g P v = some (.done out, r)`, then `evalProg (lookupTable tbl) g P v`
cannot fail with `none` (it either completes with the same result or pauses at `.need`). -/
theorem evalProg_partial_ne_none {A : Oracle} {tbl : List LutzVal}
    (hsound : ∀ q b, lookupTable tbl q = some b → A q = b) :
    ∀ (g : ℕ) (P : LutzProg) (v out : LutzVal) (r : ℕ),
      evalProg (totalOracle A) g P v = some (.done out, r) →
      evalProg (lookupTable tbl) g P v ≠ none :=
  fun g => (aux g).1
where
  aux : ∀ g : ℕ,
      (∀ P v out r, evalProg (totalOracle A) g P v = some (.done out, r) →
        evalProg (lookupTable tbl) g P v ≠ none) ∧
      (∀ n S v out r, evalIter (totalOracle A) g n S v = some (.done out, r) →
        evalIter (lookupTable tbl) g n S v ≠ none) := by
    intro g
    induction g using Nat.strong_induction_on with
    | h g ih =>
      constructor
      · intro P v out r hA hnone
        cases g with
        | zero => simp [evalProg] at hA
        | succ g₀ =>
          have ihP := (ih g₀ (by omega)).1
          cases P with
          | id => simp [evalProg] at hnone
          | constVal _ | prim _ =>
            simp only [evalProg] at hA hnone
            split_ifs at hA hnone
          | simTable =>
            simp only [evalProg] at hA hnone
            cases hd : decodeSimArgs v with
            | none => simp [hd] at hA
            | some t =>
              rcases t with ⟨_, _, _, _⟩; simp only [hd] at hA hnone
              split_ifs at hA hnone
          | query =>
            cases v with
            | word q0 => simp only [evalProg] at hnone; cases ho : lookupTable tbl q0 <;> simp [ho] at hnone
            | _ => simp [evalProg] at hA
          | comp P Q =>
            simp only [evalProg] at hA hnone
            cases h1A : evalProg (totalOracle A) g₀ P v with
            | none => simp [h1A] at hA
            | some p1A =>
              rcases p1A with ⟨r1A, g1A⟩; simp only [h1A] at hA; have hg1A := evalProg_rem_lt h1A
              cases r1A with
              | need q0 => exact evalProg_total_no_need A g₀ P v q0 g1A h1A
              | done w =>
                cases h1 : evalProg (lookupTable tbl) g₀ P v with
                | none => exact ihP P v w g1A h1A h1
                | some p1 =>
                  rcases p1 with ⟨r1, g1⟩; simp only [h1] at hnone
                  cases r1 with
                  | need _ => simp at hnone
                  | done w' =>
                    have heq := evalProg_table_sound hsound h1
                    rw [h1A] at heq; simp only [Option.some.injEq, Prod.mk.injEq, EvalRes.done.injEq] at heq
                    rcases heq with ⟨rfl, rfl⟩
                    exact (ih (min g1A g₀) (by omega)).1 Q w out r hA hnone
          | mkPair P Q =>
            simp only [evalProg] at hA hnone
            cases h1A : evalProg (totalOracle A) g₀ P v with
            | none => simp [h1A] at hA
            | some p1A =>
              rcases p1A with ⟨r1A, g1A⟩; simp only [h1A] at hA; have hg1A := evalProg_rem_lt h1A
              cases r1A with
              | need q0 => exact evalProg_total_no_need A g₀ P v q0 g1A h1A
              | done a =>
                cases h1 : evalProg (lookupTable tbl) g₀ P v with
                | none => exact ihP P v a g1A h1A h1
                | some p1 =>
                  rcases p1 with ⟨r1, g1⟩; simp only [h1] at hnone
                  cases r1 with
                  | need _ => simp at hnone
                  | done a' =>
                    have heq1 := evalProg_table_sound hsound h1
                    rw [h1A] at heq1; simp only [Option.some.injEq, Prod.mk.injEq, EvalRes.done.injEq] at heq1
                    rcases heq1 with ⟨rfl, rfl⟩
                    cases h2A : evalProg (totalOracle A) (min g1A g₀) Q v with
                    | none => simp [h2A] at hA
                    | some p2A =>
                      rcases p2A with ⟨r2A, g2A⟩; simp only [h2A] at hA
                      cases r2A with
                      | need q0 => exact evalProg_total_no_need A (min g1A g₀) Q v q0 g2A h2A
                      | done b =>
                        cases h2 : evalProg (lookupTable tbl) (min g1A g₀) Q v with
                        | none => exact (ih (min g1A g₀) (by omega)).1 Q v b g2A h2A h2
                        | some p2 =>
                          rcases p2 with ⟨r2, g2⟩; simp only [h2] at hnone
                          cases r2 with
                          | need _ => simp at hnone
                          | done b' =>
                            have heq2 := evalProg_table_sound hsound h2
                            rw [h2A] at heq2
                            simp only [Option.some.injEq, Prod.mk.injEq, EvalRes.done.injEq] at heq2
                            rcases heq2 with ⟨rfl, rfl⟩
                            dsimp only at hA hnone
                            split_ifs at hA hnone
          | ite C T F =>
            simp only [evalProg] at hA hnone
            cases h1A : evalProg (totalOracle A) g₀ C v with
            | none => simp [h1A] at hA
            | some p1A =>
              rcases p1A with ⟨r1A, g1A⟩; simp only [h1A] at hA; have hg1A := evalProg_rem_lt h1A
              cases r1A with
              | need q0 => exact evalProg_total_no_need A g₀ C v q0 g1A h1A
              | done val =>
                cases h1 : evalProg (lookupTable tbl) g₀ C v with
                | none => exact ihP C v val g1A h1A h1
                | some p1 =>
                  rcases p1 with ⟨r1, g1⟩; simp only [h1] at hnone
                  cases r1 with
                  | need _ => simp at hnone
                  | done val' =>
                    have heq1 := evalProg_table_sound hsound h1
                    rw [h1A] at heq1; simp only [Option.some.injEq, Prod.mk.injEq, EvalRes.done.injEq] at heq1
                    rcases heq1 with ⟨rfl, rfl⟩
                    cases val with
                    | bool b =>
                      cases b
                      · exact (ih (min g1A g₀) (by omega)).1 F v out r hA hnone
                      · exact (ih (min g1A g₀) (by omega)).1 T v out r hA hnone
                    | _ => simp at hA
          | iter C S =>
            simp only [evalProg] at hA hnone
            cases h1A : evalProg (totalOracle A) g₀ C v with
            | none => simp [h1A] at hA
            | some p1A =>
              rcases p1A with ⟨r1A, g1A⟩; simp only [h1A] at hA; have hg1A := evalProg_rem_lt h1A
              cases r1A with
              | need q0 => exact evalProg_total_no_need A g₀ C v q0 g1A h1A
              | done val =>
                cases h1 : evalProg (lookupTable tbl) g₀ C v with
                | none => exact ihP C v val g1A h1A h1
                | some p1 =>
                  rcases p1 with ⟨r1, g1⟩; simp only [h1] at hnone
                  cases r1 with
                  | need _ => simp at hnone
                  | done val' =>
                    have heq1 := evalProg_table_sound hsound h1
                    rw [h1A] at heq1; simp only [Option.some.injEq, Prod.mk.injEq, EvalRes.done.injEq] at heq1
                    rcases heq1 with ⟨rfl, rfl⟩
                    cases val with
                    | nat n => exact (ih (min g1A g₀) (by omega)).2 n S v out r hA hnone
                    | _ => simp at hA
      · intro n S v out r hA hnone
        cases n with
        | zero => simp [evalIter] at hnone
        | succ n₀ =>
          cases g with
          | zero => simp [evalIter] at hA
          | succ g₀ =>
            simp only [evalIter] at hA hnone
            cases h1A : evalProg (totalOracle A) g₀ S v with
            | none => simp [h1A] at hA
            | some p1A =>
              rcases p1A with ⟨r1A, g1A⟩; simp only [h1A] at hA; have hg1A := evalProg_rem_lt h1A
              cases r1A with
              | need q0 => exact evalProg_total_no_need A g₀ S v q0 g1A h1A
              | done w =>
                cases h1 : evalProg (lookupTable tbl) g₀ S v with
                | none => exact (ih g₀ (by omega)).1 S v w g1A h1A h1
                | some p1 =>
                  rcases p1 with ⟨r1, g1⟩; simp only [h1] at hnone
                  cases r1 with
                  | need _ => simp at hnone
                  | done w' =>
                    have heq1 := evalProg_table_sound hsound h1
                    rw [h1A] at heq1; simp only [Option.some.injEq, Prod.mk.injEq, EvalRes.done.injEq] at heq1
                    rcases heq1 with ⟨rfl, rfl⟩
                    exact (ih (min g1A g₀) (by omega)).2 n₀ S w out r hA hnone

/-! ### Exact `NP ∩ co-NP = Low(NP)` Characterization and Basic Lowness Consequences -/

/-- Exact oracle-free verifier extraction from `InNP emptyOracle A`. -/
theorem inNP_emptyOracle_exists_oracleFree {A : Lang} (h : InNP emptyOracle A) :
    ∃ (V : LutzProg) (tB wB : PolyBound),
      isOracleFree V = true ∧
      (∀ z : Word, ∃ b : Bool, runBool emptyOracle (tB.eval z.length) V z = some b) ∧
      ∀ x : Word, A x = true ↔
        ∃ w : Word, w.length ≤ wB.eval x.length ∧
          runBool emptyOracle (tB.eval (pairWord x w).length) V (pairWord x w) = some true := by
  rcases (inSigmaP_one_iff emptyOracle A).mpr h with ⟨B, wB, hB, hspec⟩
  rcases inP_emptyOracle_exists_oracleFree ((inPiP_zero_iff emptyOracle B).mp hB) with
    ⟨V, tB, hfree, hV⟩
  refine ⟨V, tB, wB, hfree, fun z => ⟨B z, hV z⟩, fun x => ?_⟩
  rw [hspec x]
  constructor <;> rintro ⟨w, hw, hbw⟩ <;> refine ⟨w, hw, ?_⟩
  · rw [hV (pairWord x w), hbw]
  · have := hV (pairWord x w); rw [hbw] at this; exact (Option.some.inj this).symm

/-- Lookup membership lemma: if `.pair (.word q) (.bool b)` appears in a consistent table `tbl`,
then `lookupTable tbl q = some b`. -/
theorem lookupTable_of_mem_cons {tbl : List LutzVal} {q : Word} {b : Bool}
    (hmem : .pair (.word q) (.bool b) ∈ tbl)
    (hcons : ∀ q' b', .pair (.word q') (.bool b') ∈ tbl → q' = q → b' = b) :
    lookupTable tbl q = some b := by
  induction tbl with
  | nil => cases hmem
  | cons hd rest ih =>
    have ih' : .pair (.word q) (.bool b) ∈ rest → lookupTable rest q = some b := fun hr =>
      ih hr (fun q'' b'' hm hq => hcons q'' b'' (List.mem_cons_of_mem _ hm) hq)
    rcases List.mem_cons.mp hmem with rfl | hrest
    · simp [lookupTable]
    · match hd with
      | .pair (.word q') (.bool b') =>
        simp only [lookupTable]
        by_cases heq : q' = q
        · subst heq
          have hbeq : b' = b := hcons q' b' (List.mem_cons_self ..) rfl
          simp [hbeq]
        · have hf : (q' == q) = false := beq_false_of_ne heq
          rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte]
          exact ih' hrest
      | .nil | .bool _ | .nat _ | .word _ | .rat _ | .list _ => exact ih' hrest
      | .pair .nil _ | .pair (.bool _) _ | .pair (.nat _) _ | .pair (.rat _) _
      | .pair (.pair _ _) _ | .pair (.list _) _ => exact ih' hrest
      | .pair (.word _) .nil | .pair (.word _) (.nat _) | .pair (.word _) (.word _)
      | .pair (.word _) (.rat _) | .pair (.word _) (.pair _ _) | .pair (.word _) (.list _) =>
        exact ih' hrest

/-- Every answer returned by `lookupTable tbl q = some b` comes from a matching pair in `tbl`. -/
theorem lookupTable_mem_of_some {tbl : List LutzVal} {q : Word} {b : Bool}
    (h : lookupTable tbl q = some b) : .pair (.word q) (.bool b) ∈ tbl := by
  induction tbl with
  | nil => simp [lookupTable] at h
  | cons hd rest ih =>
    match hd with
    | .pair (.word q') (.bool b') =>
      simp only [lookupTable] at h
      by_cases heq : q' = q
      · subst heq; simp at h; subst h; exact List.mem_cons_self ..
      · have hf : (q' == q) = false := beq_false_of_ne heq
        rw [hf] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
        exact List.mem_cons_of_mem _ (ih h)
    | .nil | .bool _ | .nat _ | .word _ | .rat _ | .list _ => exact List.mem_cons_of_mem _ (ih h)
    | .pair .nil _ | .pair (.bool _) _ | .pair (.nat _) _ | .pair (.rat _) _
    | .pair (.pair _ _) _ | .pair (.list _) _ => exact List.mem_cons_of_mem _ (ih h)
    | .pair (.word _) .nil | .pair (.word _) (.nat _) | .pair (.word _) (.word _)
    | .pair (.word _) (.rat _) | .pair (.word _) (.pair _ _) | .pair (.word _) (.list _) =>
      exact List.mem_cons_of_mem _ (ih h)

private def entryToPairProg : LutzProg :=
  .comp (.prim .snd)
    (.mkPair (.comp (.mkPair (.constVal (.nat 1)) (.prim .fstWordOp)) (.prim .wordDrop))
      (.comp (.mkPair (.prim .fstWordOp) (.constVal (.nat 0))) (.prim .wordGetBit)))

private def chkEntryBranchProg (V : LutzProg) (w : PolyBound) : LutzProg :=
  let e := LutzProg.prim .snd
  let bq := LutzProg.comp e (.prim .fstWordOp)
  let wit := LutzProg.comp e (.prim .sndWordOp)
  let q := LutzProg.comp (.mkPair (.constVal (.nat 1)) bq) (.prim .wordDrop)
  let qw := LutzProg.comp (.mkPair q wit) (.prim .pairWordOp)
  let okLen := LutzProg.comp (.mkPair (.comp wit (.prim .wordLen))
    (.comp (.comp q (.prim .wordLen)) (polyEvalProg w))) (.prim .natLe)
  .ite okLen (.comp qw V) (.constVal (.bool false))

private def chkEntryProg (V₁ V₀ : LutzProg) (w₁ w₀ : PolyBound) : LutzProg :=
  let e := LutzProg.prim .snd
  let bq := LutzProg.comp e (.prim .fstWordOp)
  let b := LutzProg.comp (.mkPair bq (.constVal (.nat 0))) (.prim .wordGetBit)
  .ite (.comp (.mkPair (.constVal (.nat 1)) (.comp bq (.prim .wordLen))) (.prim .natLe))
    (.ite b (chkEntryBranchProg V₁ w₁) (chkEntryBranchProg V₀ w₀))
    (.constVal (.bool false))

private def inNPTableSimRun (P : LutzProg) (tP : PolyBound) : LutzProg :=
  let getX : LutzProg := .prim .fstWordOp
  let getW : LutzProg := .comp (.prim .sndWordOp) (.prim .fstWordOp)
  let getChain : LutzProg := .comp (.prim .sndWordOp) (.prim .sndWordOp)
  let getXW : LutzProg := .comp (.mkPair getX getW) (.prim .pairWordOp)
  let getList : LutzProg := .comp getChain unpackWordChainProg
  let mkTbl : LutzProg := .comp (.mkPair (.constVal .nil) getList) (listMapProg entryToPairProg)
  .comp
    (.mkPair (.constVal (.nat (encodeProg P)))
      (.mkPair mkTbl
        (.mkPair getXW (.comp (.comp getXW (.prim .wordLen)) (polyEvalProg tP)))))
    .simTable

private def inNPTableChkSim (P : LutzProg) (tP : PolyBound) : LutzProg :=
  .comp (.mkPair (inNPTableSimRun P tP) (.constVal (.list [.pair (.nat 1) (.bool true)])))
    (.prim .listMem)

private def inNPTableVerifier (V₁ V₀ P : LutzProg) (w₁ w₀ wB tP : PolyBound) : LutzProg :=
  let getX : LutzProg := .prim .fstWordOp
  let getW : LutzProg := .comp (.prim .sndWordOp) (.prim .fstWordOp)
  let getChain : LutzProg := .comp (.prim .sndWordOp) (.prim .sndWordOp)
  let getList : LutzProg := .comp getChain unpackWordChainProg
  let chkWLen : LutzProg :=
    .comp (.mkPair (.comp getW (.prim .wordLen))
      (.comp (.comp getX (.prim .wordLen)) (polyEvalProg wB))) (.prim .natLe)
  let chkEntries : LutzProg :=
    .comp (.mkPair (.constVal .nil) getList) (listAllProg (chkEntryProg V₁ V₀ w₁ w₀))
  .ite chkWLen (.ite chkEntries (inNPTableChkSim P tP) (.constVal (.bool false)))
    (.constVal (.bool false))

private def inNPMaxLenB : PolyBound := (PolyBound.linear 4).add (PolyBound.const 2)

private def inNPEntryBud (t₁ t₀ w₁ w₀ : PolyBound) : PolyBound :=
  ((t₁.comp inNPMaxLenB).add (t₀.comp inNPMaxLenB)).add
    ((PolyBound.const (2 * (w₁.k + 2) ^ 2 + 2 * (w₀.k + 2) ^ 2 +
      8 * (Nat.log2 w₁.c + 4) + 8 * (Nat.log2 w₀.c + 4) + 200)).mul (PolyBound.linear 20))

private def inNPSimBud (P : LutzProg) (tP wB : PolyBound) : PolyBound :=
  (tP.comp inNPMaxLenB).add
    ((PolyBound.const (4 * (tP.k + 2) ^ 2 + 4 * (wB.k + 2) ^ 2 +
      8 * (Nat.log2 tP.c + 4) + 8 * (Nat.log2 wB.c + 4) +
      4 * valSize (.nat (encodeProg P)) + 600)).mul
      ((PolyBound.linear 2).mul ((PolyBound.linear 2).mul (PolyBound.linear 2))))

private def inNPTotBud (P : LutzProg) (t₁ t₀ w₁ w₀ wB tP : PolyBound) : PolyBound :=
  (((PolyBound.linear 2).mul ((inNPEntryBud t₁ t₀ w₁ w₀).add (PolyBound.linear 60))).add
    (inNPSimBud P tP wB)).mul (PolyBound.const 200)

private def inNPEntryValid (V₁ V₀ : LutzProg) (t₁ t₀ w₁ w₀ : PolyBound) (e : Word) : Bool :=
  let bq := fstWord e
  let wit := sndWord e
  if 1 ≤ bq.length then
    let q := bq.drop 1
    let b := bq.getD 0 false
    if b then
      decide (wit.length ≤ w₁.eval q.length) &&
      (runBool emptyOracle (t₁.eval (pairWord q wit).length) V₁ (pairWord q wit)).getD false
    else
      decide (wit.length ≤ w₀.eval q.length) &&
      (runBool emptyOracle (t₀.eval (pairWord q wit).length) V₀ (pairWord q wit)).getD false
  else false

private def inNPEntryValidVal (V₁ V₀ : LutzProg) (t₁ t₀ w₁ w₀ : PolyBound) : LutzVal → Bool
  | .word e => inNPEntryValid V₁ V₀ t₁ t₀ w₁ w₀ e
  | _ => false

private def inNPEntryPair (e : Word) : LutzVal :=
  .pair (.word ((fstWord e).drop 1)) (.bool ((fstWord e).getD 0 false))

private def inNPEntryPairVal : LutzVal → LutzVal
  | .word e => inNPEntryPair e
  | _ => .pair (.word []) (.bool false)

/-- Length bounds for the word list decoded by `decodeWordChain`. -/
theorem decodeWordChain_len_bounds (u : Word) :
    (decodeWordChain u).length ≤ u.length ∧ ∀ e ∈ decodeWordChain u, e.length ≤ u.length := by
  suffices ∀ k u, (decodeWordChainFuel k u).length ≤ u.length ∧
      ∀ e ∈ decodeWordChainFuel k u, e.length ≤ u.length from this u.length u
  intro k
  induction k with
  | zero => intro u; simp [decodeWordChainFuel]
  | succ k ih =>
    intro u; simp only [decodeWordChainFuel]
    cases hu : unpairWord u with
    | none => simp
    | some p =>
      rcases p with ⟨a, b⟩
      have hpw : u = pairWord a b := (unpairWord_eq_some_iff u a b).mp hu
      have hlen_u : u.length = 2 * a.length + b.length + 1 := by rw [hpw, pairWord_length]
      obtain ⟨ih1, ih2⟩ := ih b
      refine ⟨by simp; omega, fun e he => ?_⟩
      rcases List.mem_cons.mp he with rfl | hmem
      · omega
      · have := ih2 e hmem; omega

/-- Bit-size bound for the unpacked word list produced by `unpackWordChainProg`. -/
theorem decodeWordChain_valSize_le (u : Word) :
    valSize (.list ((decodeWordChain u).reverse.map LutzVal.word)) ≤ 2 * u.length + 2 := by
  have h1 := unpackChainState_size u.length u []
  have h2 : (unpackChainState u.length u []).2 = (decodeWordChain u).reverse.map LutzVal.word := by
    simpa [decodeWordChain] using unpackChainState_snd u.length u []
  rw [h2] at h1; simp only [valSize, valSize.valSizeList] at h1 ⊢; omega

private def inNPEntryBranchValid (V : LutzProg) (t w : PolyBound) (e : Word) : Bool :=
  let q := (fstWord e).drop 1
  let wit := sndWord e
  decide (wit.length ≤ w.eval q.length) &&
    (runBool emptyOracle (t.eval (pairWord q wit).length) V (pairWord q wit)).getD false

private theorem eval_chkEntryBranch {V : LutzProg} {t w : PolyBound}
    (htot : ∀ z : Word, ∃ b : Bool, runBool emptyOracle (t.eval z.length) V z = some b)
    (n : ℕ) (e : Word) (hel : e.length ≤ n) :
    ∃ r, evalProg (totalOracle emptyOracle)
      (t.eval (inNPMaxLenB.eval n) + 2 * (w.k + 2) ^ 2 * (20 * (n + 1)) +
        8 * (Nat.log2 w.c + 4) * (20 * (n + 1)) + 80 * (20 * (n + 1)))
      (chkEntryBranchProg V w) (.pair .nil (.word e)) =
      some (.done (.bool (inNPEntryBranchValid V t w e)), r) := by
  dsimp only [chkEntryBranchProg, inNPEntryBranchValid]
  let eP := LutzProg.prim .snd
  let bqP := LutzProg.comp eP (.prim .fstWordOp)
  let witP := LutzProg.comp eP (.prim .sndWordOp)
  let qP := LutzProg.comp (.mkPair (.constVal (.nat 1)) bqP) (.prim .wordDrop)
  let qwP := LutzProg.comp (.mkPair qP witP) (.prim .pairWordOp)
  set bq := fstWord e
  set wit := sndWord e
  set q := bq.drop 1
  have hbql : bq.length ≤ n := (fstWord_length_le e).trans hel
  have hwitl : wit.length ≤ n := (sndWord_length_le e).trans hel
  have hql : q.length ≤ n := by simp only [q, List.length_drop]; omega
  have hlogq : Nat.log2 q.length ≤ n := (Nat.log2_le_self _).trans hql
  have hlogq1 : Nat.log2 (q.length + 1) ≤ n + 1 := (Nat.log2_le_self _).trans (by omega)
  have hlogwit : Nat.log2 wit.length ≤ n := (Nat.log2_le_self _).trans hwitl
  have hl1 : Nat.log2 1 = 0 := by decide
  have hpwl : (pairWord q wit).length ≤ inNPMaxLenB.eval n := by
    have ha := (PolyBound.linear 4).le_add (PolyBound.const 2) n
    have hlin : (PolyBound.linear 4).eval n = 4 * (n + 1) := by simp [PolyBound.linear, PolyBound.eval]
    have hc2 : (PolyBound.const 2).eval n = 2 := by simp [PolyBound.const, PolyBound.eval]
    simp only [pairWord_length]; dsimp only [inNPMaxLenB]; omega
  have he_op : evalProg (totalOracle emptyOracle) (e.length + 2) eP (.pair .nil (.word e)) =
      some (.done (.word e), 0) := by
    simpa [eP, evalPrim, valSize] using evalProg_prim_spec (totalOracle emptyOracle) .snd (.pair .nil (.word e))
  have hbq_op : evalProg (totalOracle emptyOracle) (bq.length + 2) (.prim .fstWordOp) (.word e) =
      some (.done (.word bq), 0) := by
    simpa [bq, evalPrim, valSize] using evalProg_prim_spec (totalOracle emptyOracle) .fstWordOp (.word e)
  have hwit_op : evalProg (totalOracle emptyOracle) (wit.length + 2) (.prim .sndWordOp) (.word e) =
      some (.done (.word wit), 0) := by
    simpa [wit, evalPrim, valSize] using evalProg_prim_spec (totalOracle emptyOracle) .sndWordOp (.word e)
  obtain ⟨rbq, hbq⟩ := evalProg_comp_spec he_op hbq_op
  obtain ⟨rwit, hwit⟩ := evalProg_comp_spec he_op hwit_op
  have h1c := evalProg_constVal_spec (totalOracle emptyOracle) (.nat 1) (.pair .nil (.word e))
  obtain ⟨rmq, hmq⟩ := evalProg_mkPair_spec h1c hbq
  have hdrop : evalProg (totalOracle emptyOracle) (valSize (.word q) + 1) (.prim .wordDrop)
      (.pair (.nat 1) (.word bq)) = some (.done (.word q), 0) := by
    simpa [q, evalPrim] using evalProg_prim_spec (totalOracle emptyOracle) .wordDrop (.pair (.nat 1) (.word bq))
  obtain ⟨rq, hq⟩ := evalProg_comp_spec hmq hdrop
  obtain ⟨rmqw, hmqw⟩ := evalProg_mkPair_spec hq hwit
  have hpw_op := evalProg_prim_spec (totalOracle emptyOracle) .pairWordOp (.pair (.word q) (.word wit))
  obtain ⟨rqw, hqw⟩ := evalProg_comp_spec hmqw hpw_op
  have hwl_op := evalProg_prim_spec (totalOracle emptyOracle) .wordLen (.word wit)
  obtain ⟨rwl1, hwl1⟩ := evalProg_comp_spec hwit hwl_op
  have hql_op := evalProg_prim_spec (totalOracle emptyOracle) .wordLen (.word q)
  obtain ⟨rql1, hql1⟩ := evalProg_comp_spec hq hql_op
  obtain ⟨rp, hp⟩ := eval_polyEvalProg (totalOracle emptyOracle) w q.length
  obtain ⟨rpw, hpw⟩ := evalProg_comp_spec (by simpa [evalPrim] using hql1) hp
  obtain ⟨rmk, hmk⟩ := evalProg_mkPair_spec (by simpa [evalPrim] using hwl1) hpw
  have hle_op := evalProg_prim_spec (totalOracle emptyOracle) .natLe
    (.pair (.nat wit.length) (.nat (w.eval q.length)))
  obtain ⟨rok, hok⟩ := evalProg_comp_spec hmk hle_op
  have hlogw : Nat.log2 (w.eval q.length) ≤ w.k * (n + 2) + Nat.log2 w.c + 1 := by
    have h1 := log2_mul_le_m2 w.c ((q.length + 1) ^ w.k)
    have h2 := log2_pow_le (q.length + 1) w.k
    have h3 : w.k * (Nat.log2 (q.length + 1) + 1) ≤ w.k * (n + 2) := Nat.mul_le_mul_left _ (by omega)
    simp only [PolyBound.eval]; omega
  have hw_t1 : (w.k + 2) ^ 2 * (Nat.log2 (q.length + 1) + 10) ≤
      (w.k + 2) ^ 2 * (20 * (n + 1)) := Nat.mul_le_mul_left _ (by omega)
  have hw_t2 : w.k * (n + 2) ≤ (w.k + 2) ^ 2 * (20 * (n + 1)) :=
    Nat.mul_le_mul (by nlinarith) (by omega)
  have hw_c : 8 * (Nat.log2 w.c + 4) ≤ 8 * (Nat.log2 w.c + 4) * (20 * (n + 1)) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have hw_2 : 2 * (w.k + 2) ^ 2 * (20 * (n + 1)) =
      (w.k + 2) ^ 2 * (20 * (n + 1)) + (w.k + 2) ^ 2 * (20 * (n + 1)) := by ring
  by_cases hlen : wit.length ≤ w.eval q.length
  · simp only [evalPrim, hlen, decide_true, Bool.true_and] at hok ⊢
    obtain ⟨bv, hbv⟩ := htot (pairWord q wit)
    have hrun := hbv
    unfold runBool runVal at hrun
    cases hev : evalProg (totalOracle emptyOracle) (t.eval (pairWord q wit).length) V
        (.word (pairWord q wit)) with
    | none => rw [hev] at hrun; cases hrun
    | some pv =>
      rcases pv with ⟨resv, rv'⟩; rw [hev] at hrun
      cases resv with
      | need _ => cases hrun
      | done valv =>
        cases valv with
        | bool bb =>
          simp only [Option.some.injEq] at hrun; subst hrun
          obtain ⟨rv, hv⟩ := evalProg_comp_spec (by simpa [evalPrim] using hqw) hev
          obtain ⟨ri, hi⟩ := evalProg_ite_true_spec (F := .constVal (.bool false)) hok hv
          have ht_le : t.eval (pairWord q wit).length ≤ t.eval (inNPMaxLenB.eval n) := t.eval_mono hpwl
          have hi' := evalProg_mono
            (g₂ := t.eval (inNPMaxLenB.eval n) + 2 * (w.k + 2) ^ 2 * (20 * (n + 1)) +
              8 * (Nat.log2 w.c + 4) * (20 * (n + 1)) + 80 * (20 * (n + 1)))
            (by simp only [valSize, pairWord_length, hl1] at hlogw ht_le ⊢; omega) hi
          rw [hbv, Option.getD_some]; exact ⟨_, hi'⟩
        | _ => cases hrun
  · simp only [evalPrim, hlen, decide_false, Bool.false_and] at hok ⊢
    have hfc := evalProg_constVal_spec (totalOracle emptyOracle) (.bool false) (.pair .nil (.word e))
    obtain ⟨ri, hi⟩ := evalProg_ite_false_spec (T := .comp qwP V) hok hfc
    have hi' := evalProg_mono
      (g₂ := t.eval (inNPMaxLenB.eval n) + 2 * (w.k + 2) ^ 2 * (20 * (n + 1)) +
        8 * (Nat.log2 w.c + 4) * (20 * (n + 1)) + 80 * (20 * (n + 1)))
      (by simp only [valSize, hl1] at hlogw ⊢; omega) hi
    exact ⟨_, hi'⟩

private theorem eval_chkEntryProg {V₁ V₀ : LutzProg} {t₁ t₀ w₁ w₀ : PolyBound}
    (htot₁ : ∀ z : Word, ∃ b : Bool, runBool emptyOracle (t₁.eval z.length) V₁ z = some b)
    (htot₀ : ∀ z : Word, ∃ b : Bool, runBool emptyOracle (t₀.eval z.length) V₀ z = some b)
    (n : ℕ) (e : Word) (hel : e.length ≤ n) :
    ∃ r, evalProg (totalOracle emptyOracle) ((inNPEntryBud t₁ t₀ w₁ w₀).eval n)
      (chkEntryProg V₁ V₀ w₁ w₀) (.pair .nil (.word e)) =
      some (.done (.bool (inNPEntryValid V₁ V₀ t₁ t₀ w₁ w₀ e)), r) := by
  let eP := LutzProg.prim .snd
  let bqP := LutzProg.comp eP (.prim .fstWordOp)
  let bP := LutzProg.comp (.mkPair bqP (.constVal (.nat 0))) (.prim .wordGetBit)
  let innerIte := LutzProg.ite bP (chkEntryBranchProg V₁ w₁) (chkEntryBranchProg V₀ w₀)
  set bq := fstWord e
  have hbql : bq.length ≤ n := (fstWord_length_le e).trans hel
  have he_op : evalProg (totalOracle emptyOracle) (e.length + 2) eP (.pair .nil (.word e)) =
      some (.done (.word e), 0) := by
    simpa [eP, evalPrim, valSize] using evalProg_prim_spec (totalOracle emptyOracle) .snd (.pair .nil (.word e))
  have hbq_op : evalProg (totalOracle emptyOracle) (bq.length + 2) (.prim .fstWordOp) (.word e) =
      some (.done (.word bq), 0) := by
    simpa [bq, evalPrim, valSize] using evalProg_prim_spec (totalOracle emptyOracle) .fstWordOp (.word e)
  obtain ⟨rbq, hbq⟩ := evalProg_comp_spec he_op hbq_op
  have h1c := evalProg_constVal_spec (totalOracle emptyOracle) (.nat 1) (.pair .nil (.word e))
  have h0c := evalProg_constVal_spec (totalOracle emptyOracle) (.nat 0) (.pair .nil (.word e))
  have hbqlen_op := evalProg_prim_spec (totalOracle emptyOracle) .wordLen (.word bq)
  obtain ⟨rbl, hbl⟩ := evalProg_comp_spec hbq hbqlen_op
  obtain ⟨rml, hml⟩ := evalProg_mkPair_spec h1c (by simpa [evalPrim] using hbl)
  have hle1 := evalProg_prim_spec (totalOracle emptyOracle) .natLe (.pair (.nat 1) (.nat bq.length))
  obtain ⟨rc1, hc1⟩ := evalProg_comp_spec hml hle1
  have hl1 : Nat.log2 1 = 0 := by decide
  have hl0 : Nat.log2 0 = 0 := by decide
  have hlogbq : Nat.log2 bq.length ≤ n := (Nat.log2_le_self _).trans hbql
  have hent_ge : t₁.eval (inNPMaxLenB.eval n) + t₀.eval (inNPMaxLenB.eval n) +
      2 * (w₁.k + 2) ^ 2 * (20 * (n + 1)) + 2 * (w₀.k + 2) ^ 2 * (20 * (n + 1)) +
      8 * (Nat.log2 w₁.c + 4) * (20 * (n + 1)) + 8 * (Nat.log2 w₀.c + 4) * (20 * (n + 1)) +
      200 * (20 * (n + 1)) ≤
      (inNPEntryBud t₁ t₀ w₁ w₀).eval n := by
    have ha1 := ((t₁.comp inNPMaxLenB).add (t₀.comp inNPMaxLenB)).le_add
      ((PolyBound.const (2 * (w₁.k + 2) ^ 2 + 2 * (w₀.k + 2) ^ 2 +
        8 * (Nat.log2 w₁.c + 4) + 8 * (Nat.log2 w₀.c + 4) + 200)).mul (PolyBound.linear 20)) n
    have ha2 := (t₁.comp inNPMaxLenB).le_add (t₀.comp inNPMaxLenB) n
    have hc1' := t₁.le_comp inNPMaxLenB n
    have hc0' := t₀.le_comp inNPMaxLenB n
    have hm := (PolyBound.const (2 * (w₁.k + 2) ^ 2 + 2 * (w₀.k + 2) ^ 2 +
      8 * (Nat.log2 w₁.c + 4) + 8 * (Nat.log2 w₀.c + 4) + 200)).eval_mul (PolyBound.linear 20) n
    have hcc : (PolyBound.const (2 * (w₁.k + 2) ^ 2 + 2 * (w₀.k + 2) ^ 2 +
      8 * (Nat.log2 w₁.c + 4) + 8 * (Nat.log2 w₀.c + 4) + 200)).eval n =
      2 * (w₁.k + 2) ^ 2 + 2 * (w₀.k + 2) ^ 2 +
      8 * (Nat.log2 w₁.c + 4) + 8 * (Nat.log2 w₀.c + 4) + 200 := by simp [PolyBound.const, PolyBound.eval]
    have hlin : (PolyBound.linear 20).eval n = 20 * (n + 1) := by simp [PolyBound.linear, PolyBound.eval]
    have hr : (2 * (w₁.k + 2) ^ 2 + 2 * (w₀.k + 2) ^ 2 +
        8 * (Nat.log2 w₁.c + 4) + 8 * (Nat.log2 w₀.c + 4) + 200) * (20 * (n + 1)) =
        2 * (w₁.k + 2) ^ 2 * (20 * (n + 1)) + 2 * (w₀.k + 2) ^ 2 * (20 * (n + 1)) +
        8 * (Nat.log2 w₁.c + 4) * (20 * (n + 1)) + 8 * (Nat.log2 w₀.c + 4) * (20 * (n + 1)) +
        200 * (20 * (n + 1)) := by ring
    dsimp only [inNPEntryBud]; rw [hcc, hlin] at hm; omega
  by_cases h1le : 1 ≤ bq.length
  · simp only [evalPrim, h1le, decide_true] at hc1
    set b := bq.getD 0 false
    obtain ⟨rmb, hmb⟩ := evalProg_mkPair_spec hbq h0c
    have hbit : evalProg (totalOracle emptyOracle) 2 (.prim .wordGetBit) (.pair (.word bq) (.nat 0)) =
        some (.done (.bool b), 0) := by
      simpa [b, evalPrim, valSize] using
        evalProg_prim_spec (totalOracle emptyOracle) .wordGetBit (.pair (.word bq) (.nat 0))
    obtain ⟨rb, hb⟩ := evalProg_comp_spec hmb hbit
    cases hbval : b with
    | true =>
      rw [hbval] at hb
      obtain ⟨r1, h1⟩ := eval_chkEntryBranch (w := w₁) htot₁ n e hel
      obtain ⟨ri2, hi2⟩ := evalProg_ite_true_spec (F := chkEntryBranchProg V₀ w₀) hb h1
      obtain ⟨ri3, hi3⟩ := evalProg_ite_true_spec (F := .constVal (.bool false)) hc1 hi2
      have hi3' := evalProg_mono (g₂ := (inNPEntryBud t₁ t₀ w₁ w₀).eval n) (by
        simp only [valSize, hl1, hl0]
        linarith only [hent_ge, hbql, hlogbq, hel, Nat.zero_le n,
          Nat.zero_le (t₀.eval (inNPMaxLenB.eval n)),
          Nat.zero_le (2 * (w₀.k + 2) ^ 2 * (20 * (n + 1))),
          Nat.zero_le (8 * (Nat.log2 w₀.c + 4) * (20 * (n + 1)))]) hi3
      have hval : inNPEntryValid V₁ V₀ t₁ t₀ w₁ w₀ e = inNPEntryBranchValid V₁ t₁ w₁ e := by
        simp only [inNPEntryValid, inNPEntryBranchValid]; dsimp only [bq, b] at h1le hbval
        simp only [h1le, ↓reduceIte, hbval]
      rw [hval]; exact ⟨_, by dsimp only [chkEntryProg]; exact hi3'⟩
    | false =>
      rw [hbval] at hb
      obtain ⟨r0, h0⟩ := eval_chkEntryBranch (w := w₀) htot₀ n e hel
      obtain ⟨ri2, hi2⟩ := evalProg_ite_false_spec (T := chkEntryBranchProg V₁ w₁) hb h0
      obtain ⟨ri3, hi3⟩ := evalProg_ite_true_spec (F := .constVal (.bool false)) hc1 hi2
      have hi3' := evalProg_mono (g₂ := (inNPEntryBud t₁ t₀ w₁ w₀).eval n) (by
        simp only [valSize, hl1, hl0]
        linarith only [hent_ge, hbql, hlogbq, hel, Nat.zero_le n,
          Nat.zero_le (t₁.eval (inNPMaxLenB.eval n)),
          Nat.zero_le (2 * (w₁.k + 2) ^ 2 * (20 * (n + 1))),
          Nat.zero_le (8 * (Nat.log2 w₁.c + 4) * (20 * (n + 1)))]) hi3
      have hval : inNPEntryValid V₁ V₀ t₁ t₀ w₁ w₀ e = inNPEntryBranchValid V₀ t₀ w₀ e := by
        simp only [inNPEntryValid, inNPEntryBranchValid]; dsimp only [bq, b] at h1le hbval
        simp only [h1le, ↓reduceIte, hbval, Bool.false_eq_true]
      rw [hval]; exact ⟨_, by dsimp only [chkEntryProg]; exact hi3'⟩
  · simp only [evalPrim, h1le, decide_false] at hc1
    have hfc := evalProg_constVal_spec (totalOracle emptyOracle) (.bool false) (.pair .nil (.word e))
    obtain ⟨ri3, hi3⟩ := evalProg_ite_false_spec (T := innerIte) hc1 hfc
    have hi3' := evalProg_mono (g₂ := (inNPEntryBud t₁ t₀ w₁ w₀).eval n) (by
      simp only [valSize, hl1] at hent_ge ⊢; omega) hi3
    have hval : inNPEntryValid V₁ V₀ t₁ t₀ w₁ w₀ e = false := by
      simp only [inNPEntryValid]; dsimp only [bq] at h1le; simp only [h1le, ↓reduceIte]
    rw [hval]; exact ⟨_, by dsimp only [chkEntryProg]; exact hi3'⟩

private theorem eval_inNPTableChkSim (P : LutzProg) (tP wB : PolyBound) (z : Word) :
    let x := fstWord z
    let w := fstWord (sndWord z)
    let es := decodeWordChain (sndWord (sndWord z))
    let tbl := (es.reverse.map inNPEntryPair).reverse
    let simRes : LutzVal :=
      match evalProg (lookupTable tbl) (tP.eval (pairWord x w).length) P (.word (pairWord x w)) with
      | none => .pair (.nat 0) .nil
      | some (.done out, _) => .pair (.nat 1) out
      | some (.need q, _) => .pair (.nat 2) (.word q)
    ∃ r, evalProg (totalOracle emptyOracle) (5 * (inNPSimBud P tP wB).eval z.length + 200)
      (inNPTableChkSim P tP) (.word z) =
      some (.done (.bool (decide (simRes = .pair (.nat 1) (.bool true)))), r) := by
  set x := fstWord z
  set w := fstWord (sndWord z)
  set chainW := sndWord (sndWord z)
  set es := decodeWordChain chainW
  set tbl := (es.reverse.map inNPEntryPair).reverse
  have hxl : x.length ≤ z.length := fstWord_length_le z
  have hswl : (sndWord z).length ≤ z.length := sndWord_length_le z
  have hwl : w.length ≤ z.length := (fstWord_length_le (sndWord z)).trans hswl
  have hchl : chainW.length ≤ z.length := (sndWord_length_le (sndWord z)).trans hswl
  have hes_len : es.length ≤ chainW.length ∧ ∀ e ∈ es, e.length ≤ chainW.length :=
    decodeWordChain_len_bounds chainW
  have hgetX : evalProg (totalOracle emptyOracle) (z.length + 2) (.prim .fstWordOp) (.word z) =
      some (.done (.word x), z.length + 2 - (x.length + 2)) := by
    simpa [x, evalPrim, valSize] using evalProg_mono (g₂ := z.length + 2)
      (by dsimp only [x] at hxl; simp [evalPrim, valSize]; omega)
      (evalProg_prim_spec (totalOracle emptyOracle) .fstWordOp (.word z))
  have hgetSnd : evalProg (totalOracle emptyOracle) (z.length + 2) (.prim .sndWordOp) (.word z) =
      some (.done (.word (sndWord z)), z.length + 2 - ((sndWord z).length + 2)) := by
    simpa [evalPrim, valSize] using evalProg_mono (g₂ := z.length + 2)
      (by simp [evalPrim, valSize]; omega) (evalProg_prim_spec (totalOracle emptyOracle) .sndWordOp (.word z))
  have hgetW : ∃ r, evalProg (totalOracle emptyOracle) (2 * z.length + 6)
      (.comp (.prim .sndWordOp) (.prim .fstWordOp)) (.word z) = some (.done (.word w), r) := by
    obtain ⟨r, hr⟩ := evalProg_comp_spec hgetSnd
      (evalProg_prim_spec (totalOracle emptyOracle) .fstWordOp (.word (sndWord z)))
    exact ⟨_, evalProg_mono (g₂ := 2 * z.length + 6)
      (by dsimp only [w] at hwl; simp [evalPrim, valSize]; omega) hr⟩
  have hgetCh : ∃ r, evalProg (totalOracle emptyOracle) (2 * z.length + 6)
      (.comp (.prim .sndWordOp) (.prim .sndWordOp)) (.word z) = some (.done (.word chainW), r) := by
    obtain ⟨r, hr⟩ := evalProg_comp_spec hgetSnd
      (evalProg_prim_spec (totalOracle emptyOracle) .sndWordOp (.word (sndWord z)))
    exact ⟨_, evalProg_mono (g₂ := 2 * z.length + 6)
      (by dsimp only [chainW] at hchl; simp [evalPrim, valSize]; omega) hr⟩
  have hgetList : ∃ r, evalProg (totalOracle emptyOracle) (90 * (z.length + 1) ^ 2)
      (.comp (.comp (.prim .sndWordOp) (.prim .sndWordOp)) unpackWordChainProg) (.word z) =
      some (.done (.list (es.reverse.map .word)), r) := by
    obtain ⟨r1, h1⟩ := hgetCh
    obtain ⟨r2, h2⟩ := eval_unpackWordChainProg (totalOracle emptyOracle) chainW
    obtain ⟨r3, h3⟩ := evalProg_comp_spec h1 h2
    have hsq : (chainW.length + 1) ^ 2 ≤ (z.length + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    exact ⟨_, evalProg_mono (g₂ := 90 * (z.length + 1) ^ 2) (by nlinarith) h3⟩
  have hval_list_sz : valSize (.list (es.reverse.map LutzVal.word)) ≤ 2 * z.length + 2 := by
    have h1 := unpackChainState_size chainW.length chainW []
    have h2 : (unpackChainState chainW.length chainW []).2 = es.reverse.map LutzVal.word := by
      simpa [es, decodeWordChain] using unpackChainState_snd chainW.length chainW []
    rw [h2] at h1; simp only [valSize, valSize.valSizeList] at h1 ⊢; omega
  have hentryPair_spec : ∀ v ∈ es.reverse.map LutzVal.word,
      ∃ r, evalProg (totalOracle emptyOracle) (12 * z.length + 60) entryToPairProg (.pair .nil v) =
        some (.done (inNPEntryPairVal v), r) := by
    intro v hv
    rcases List.mem_map.mp hv with ⟨e, he_rev, rfl⟩
    have hel : e.length ≤ z.length := (hes_len.2 e (List.mem_reverse.mp he_rev)).trans hchl
    have hbql : (fstWord e).length ≤ z.length := (fstWord_length_le e).trans hel
    have h1c := evalProg_constVal_spec (totalOracle emptyOracle) (.nat 1) (.word e)
    have h0c := evalProg_constVal_spec (totalOracle emptyOracle) (.nat 0) (.word e)
    have hfw := evalProg_prim_spec (totalOracle emptyOracle) .fstWordOp (.word e)
    obtain ⟨rm1, hm1⟩ := evalProg_mkPair_spec h1c hfw
    have hdrop := evalProg_prim_spec (totalOracle emptyOracle) .wordDrop
      (.pair (.nat 1) (.word (fstWord e)))
    obtain ⟨rq, hq⟩ := evalProg_comp_spec hm1 (by simpa [evalPrim] using hdrop)
    obtain ⟨rm2, hm2⟩ := evalProg_mkPair_spec hfw h0c
    have hbit := evalProg_prim_spec (totalOracle emptyOracle) .wordGetBit
      (.pair (.word (fstWord e)) (.nat 0))
    obtain ⟨rb, hb⟩ := evalProg_comp_spec hm2 (by simpa [evalPrim] using hbit)
    obtain ⟨rm3, hm3⟩ := evalProg_mkPair_spec hq hb
    have hsnd := evalProg_prim_spec (totalOracle emptyOracle) .snd (.pair .nil (.word e))
    obtain ⟨rf, hf⟩ := evalProg_comp_spec hsnd (by simpa [evalPrim] using hm3)
    have hl1 : Nat.log2 1 = 0 := by decide
    have hl0 : Nat.log2 0 = 0 := by decide
    have hf' := evalProg_mono (g₂ := 12 * z.length + 60) (by
      simp only [evalPrim, valSize, List.length_tail, hl1, hl0]; omega) hf
    exact ⟨_, by simpa [entryToPairProg, inNPEntryPairVal, inNPEntryPair, evalPrim] using hf'⟩
  have hmkTbl : ∃ r, evalProg (totalOracle emptyOracle) (500 * (z.length + 1) ^ 3 + 200)
      (.comp (.mkPair (.constVal .nil)
        (.comp (.comp (.prim .sndWordOp) (.prim .sndWordOp)) unpackWordChainProg))
        (listMapProg entryToPairProg)) (.word z) = some (.done (.list tbl), r) := by
    obtain ⟨rgl, hgl⟩ := hgetList
    have hnc := evalProg_constVal_spec (totalOracle emptyOracle) .nil (.word z)
    obtain ⟨rm, hm⟩ := evalProg_mkPair_spec hnc hgl
    have hM : ∀ v ∈ es.reverse.map LutzVal.word, valSize (inNPEntryPairVal v) ≤ z.length + 4 := by
      intro v hv; rcases List.mem_map.mp hv with ⟨e, he_rev, rfl⟩
      have hel : e.length ≤ z.length := (hes_len.2 e (List.mem_reverse.mp he_rev)).trans hchl
      have hbql : (fstWord e).length ≤ z.length := (fstWord_length_le e).trans hel
      simp only [inNPEntryPairVal, inNPEntryPair, valSize, List.length_drop]; omega
    obtain ⟨rmap, hmap⟩ := eval_listMapProg hentryPair_spec hM
    obtain ⟨rf, hf⟩ := evalProg_comp_spec hm hmap
    have htbl_eq : ((es.reverse.map LutzVal.word).map inNPEntryPairVal).reverse = tbl := by
      simp only [tbl, List.map_map]; rfl
    rw [htbl_eq] at hf
    have hlen_le : (es.reverse.map LutzVal.word).length ≤ z.length := by
      simp only [List.length_map, List.length_reverse]; omega
    have hmul1 : (es.reverse.map LutzVal.word).length * (z.length + 4 + 1) ≤ (z.length + 1) ^ 2 * 5 := by
      have h1 : (es.reverse.map LutzVal.word).length * (z.length + 5) ≤ (z.length + 1) * (5 * (z.length + 1)) :=
        Nat.mul_le_mul (by omega) (by omega)
      nlinarith
    have hmul2 : ((es.reverse.map LutzVal.word).length + 1) *
        (12 * z.length + 60 + 20 * (valSize .nil + valSize (.list (es.reverse.map LutzVal.word)) +
          (es.reverse.map LutzVal.word).length * (z.length + 4 + 1) + (z.length + 4)) + 60) ≤
        (z.length + 1) * (200 * (z.length + 1) ^ 2 + 200) :=
      Nat.mul_le_mul (by omega) (by simp only [valSize] at hval_list_sz ⊢; nlinarith)
    have hf' := evalProg_mono (g₂ := 500 * (z.length + 1) ^ 3 + 200) (by
      simp only [valSize] at hval_list_sz ⊢; nlinarith) hf
    exact ⟨_, hf'⟩
  -- Assemble `inNPTableSimRun` and `inNPTableChkSim`:
  set simRes : LutzVal :=
    match evalProg (lookupTable tbl) (tP.eval (pairWord x w).length) P (.word (pairWord x w)) with
    | none => .pair (.nat 0) .nil
    | some (.done out, _) => .pair (.nat 1) out
    | some (.need q, _) => .pair (.nat 2) (.word q)
  have hlin2 : (PolyBound.linear 2).eval z.length = 2 * (z.length + 1) := by
    simp [PolyBound.linear, PolyBound.eval]
  have hmax_ge : (pairWord x w).length ≤ inNPMaxLenB.eval z.length := by
    have ha := (PolyBound.linear 4).le_add (PolyBound.const 2) z.length
    have hlin4 : (PolyBound.linear 4).eval z.length = 4 * (z.length + 1) := by
      simp [PolyBound.linear, PolyBound.eval]
    have hc2 : (PolyBound.const 2).eval z.length = 2 := by simp [PolyBound.const, PolyBound.eval]
    simp only [pairWord_length]; dsimp only [inNPMaxLenB]; omega
  set Z3 := (z.length + 1) ^ 3
  have hZ3_pos : 1 ≤ Z3 := Nat.one_le_pow 3 (z.length + 1) (by omega)
  have hZ1_le : z.length + 1 ≤ Z3 := by dsimp only [Z3]; exact Nat.le_self_pow (by decide) _
  have hZ2_le : (z.length + 1) ^ 2 ≤ Z3 := by
    dsimp only [Z3]; exact Nat.pow_le_pow_right (by omega) (by decide)
  have hsimB_expand : tP.eval (pairWord x w).length +
      4 * (tP.k + 2) ^ 2 * (8 * Z3) + 4 * (wB.k + 2) ^ 2 * (8 * Z3) +
      8 * (Nat.log2 tP.c + 4) * (8 * Z3) + 8 * (Nat.log2 wB.c + 4) * (8 * Z3) +
      4 * valSize (.nat (encodeProg P)) * (8 * Z3) + 600 * (8 * Z3) ≤
      (inNPSimBud P tP wB).eval z.length := by
    have ha := (tP.comp inNPMaxLenB).le_add
      ((PolyBound.const (4 * (tP.k + 2) ^ 2 + 4 * (wB.k + 2) ^ 2 +
        8 * (Nat.log2 tP.c + 4) + 8 * (Nat.log2 wB.c + 4) +
        4 * valSize (.nat (encodeProg P)) + 600)).mul
        ((PolyBound.linear 2).mul ((PolyBound.linear 2).mul (PolyBound.linear 2)))) z.length
    have htp := (tP.eval_mono hmax_ge).trans (tP.le_comp inNPMaxLenB z.length)
    have hm1 := (PolyBound.const (4 * (tP.k + 2) ^ 2 + 4 * (wB.k + 2) ^ 2 +
      8 * (Nat.log2 tP.c + 4) + 8 * (Nat.log2 wB.c + 4) +
      4 * valSize (.nat (encodeProg P)) + 600)).eval_mul
      ((PolyBound.linear 2).mul ((PolyBound.linear 2).mul (PolyBound.linear 2))) z.length
    have hm2 := (PolyBound.linear 2).eval_mul ((PolyBound.linear 2).mul (PolyBound.linear 2)) z.length
    have hm3 := (PolyBound.linear 2).eval_mul (PolyBound.linear 2) z.length
    have hcc : (PolyBound.const (4 * (tP.k + 2) ^ 2 + 4 * (wB.k + 2) ^ 2 +
      8 * (Nat.log2 tP.c + 4) + 8 * (Nat.log2 wB.c + 4) +
      4 * valSize (.nat (encodeProg P)) + 600)).eval z.length =
      4 * (tP.k + 2) ^ 2 + 4 * (wB.k + 2) ^ 2 +
      8 * (Nat.log2 tP.c + 4) + 8 * (Nat.log2 wB.c + 4) +
      4 * valSize (.nat (encodeProg P)) + 600 := by simp [PolyBound.const, PolyBound.eval]
    have hcube : ((PolyBound.linear 2).mul ((PolyBound.linear 2).mul (PolyBound.linear 2))).eval z.length =
        8 * Z3 := by rw [← hm2, ← hm3, hlin2]; dsimp only [Z3]; ring
    have hr : (4 * (tP.k + 2) ^ 2 + 4 * (wB.k + 2) ^ 2 +
        8 * (Nat.log2 tP.c + 4) + 8 * (Nat.log2 wB.c + 4) +
        4 * valSize (.nat (encodeProg P)) + 600) * (8 * Z3) =
        4 * (tP.k + 2) ^ 2 * (8 * Z3) + 4 * (wB.k + 2) ^ 2 * (8 * Z3) +
        8 * (Nat.log2 tP.c + 4) * (8 * Z3) + 8 * (Nat.log2 wB.c + 4) * (8 * Z3) +
        4 * valSize (.nat (encodeProg P)) * (8 * Z3) + 600 * (8 * Z3) := by ring
    dsimp only [inNPSimBud] at ha ⊢; rw [hcc, hcube] at hm1; omega
  obtain ⟨rw1, hw1⟩ := hgetW
  obtain ⟨rxw1, hxw1⟩ := evalProg_mkPair_spec hgetX hw1
  have hpw_op := evalProg_prim_spec (totalOracle emptyOracle) .pairWordOp (.pair (.word x) (.word w))
  obtain ⟨rxw, hxw⟩ := evalProg_comp_spec hxw1 hpw_op
  have hxwl_op := evalProg_prim_spec (totalOracle emptyOracle) .wordLen (.word (pairWord x w))
  obtain ⟨rxwl, hxwl⟩ := evalProg_comp_spec (by simpa [evalPrim] using hxw) hxwl_op
  obtain ⟨rtp, htp⟩ := eval_polyEvalProg (totalOracle emptyOracle) tP (pairWord x w).length
  obtain ⟨rtpc, htpc⟩ := evalProg_comp_spec (by simpa [evalPrim] using hxwl) htp
  obtain ⟨rm3, hm3⟩ := evalProg_mkPair_spec (by simpa [evalPrim] using hxw) htpc
  obtain ⟨rtbl, htbl⟩ := hmkTbl
  obtain ⟨rm2, hm2⟩ := evalProg_mkPair_spec htbl hm3
  have hcode := evalProg_constVal_spec (totalOracle emptyOracle) (.nat (encodeProg P)) (.word z)
  obtain ⟨rm1, hm1⟩ := evalProg_mkPair_spec hcode hm2
  have hsim_op : evalProg (totalOracle emptyOracle) ((tP.eval (pairWord x w).length + 4) + 1) .simTable
      (.pair (.nat (encodeProg P))
        (.pair (.list tbl) (.pair (.word (pairWord x w)) (.nat (tP.eval (pairWord x w).length))))) =
      some (.done simRes, 0) := by
    simp only [evalProg, decodeSimArgs, Nat.le_refl, ↓reduceIte, Nat.sub_self,
      decodeProg_encodeProg]; rfl
  obtain ⟨rsim, hsim⟩ := evalProg_comp_spec hm1 hsim_op
  have htbl_sz : valSize (.list tbl) ≤ 6 * (z.length + 1) ^ 2 := by
    have h1 : valSize.valSizeList tbl ≤ tbl.length * (z.length + 5) + 1 := by
      simp only [tbl, valSizeList_reverse, List.length_reverse, List.length_map]
      simpa [List.length_reverse] using
        valSizeList_map_le es.reverse inNPEntryPair (z.length + 4) fun e he => by
          have hel : e.length ≤ z.length := (hes_len.2 e (List.mem_reverse.mp he)).trans hchl
          have hbql : (fstWord e).length ≤ z.length := (fstWord_length_le e).trans hel
          simp only [inNPEntryPair, valSize, List.length_drop]; omega
    have htl : tbl.length ≤ z.length := by simp [tbl]; omega
    have hmul : tbl.length * (z.length + 5) ≤ (z.length + 1) * (5 * (z.length + 1)) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hsq : (z.length + 1) * (5 * (z.length + 1)) = 5 * (z.length + 1) ^ 2 := by ring
    have hpos : 1 ≤ (z.length + 1) ^ 2 := Nat.one_le_pow 2 (z.length + 1) (by omega)
    simp only [valSize]; omega
  have hlogpw : Nat.log2 ((pairWord x w).length + 1) ≤ 3 * z.length + 2 :=
    (Nat.log2_le_self _).trans (by simp [pairWord_length]; omega)
  have hlogpw0 : Nat.log2 (pairWord x w).length ≤ 3 * z.length + 1 :=
    (Nat.log2_le_self _).trans (by simp [pairWord_length]; omega)
  have hlogtp : Nat.log2 (tP.eval (pairWord x w).length) ≤
      tP.k * (3 * z.length + 3) + Nat.log2 tP.c + 1 := by
    have h1 := log2_mul_le_m2 tP.c (((pairWord x w).length + 1) ^ tP.k)
    have h2 := log2_pow_le ((pairWord x w).length + 1) tP.k
    have h3 : tP.k * (Nat.log2 ((pairWord x w).length + 1) + 1) ≤ tP.k * (3 * z.length + 3) :=
      Nat.mul_le_mul_left tP.k (by omega)
    simp only [PolyBound.eval]; omega
  have hsim' : evalProg (totalOracle emptyOracle) (2 * (inNPSimBud P tP wB).eval z.length + 80)
      (inNPTableSimRun P tP) (.word z) = some (.done simRes, rsim + _) :=
    evalProg_mono (g₂ := 2 * (inNPSimBud P tP wB).eval z.length + 80) (by
      have htp_term : (tP.k + 2) ^ 2 * (Nat.log2 ((pairWord x w).length + 1) + 10) ≤
          (tP.k + 2) ^ 2 * (16 * Z3) := Nat.mul_le_mul_left _ (by omega)
      have htp_term2 : tP.k * (3 * z.length + 3) ≤ (tP.k + 2) ^ 2 * (8 * Z3) := by
        have hk2 : tP.k ≤ (tP.k + 2) ^ 2 := by nlinarith
        exact Nat.mul_le_mul hk2 (by omega)
      have htp_c : 8 * (Nat.log2 tP.c + 4) ≤ 8 * (Nat.log2 tP.c + 4) * (8 * Z3) :=
        Nat.le_mul_of_pos_right _ (by omega)
      have hcode_t : 4 * valSize (.nat (encodeProg P)) ≤
          4 * valSize (.nat (encodeProg P)) * (8 * Z3) :=
        Nat.le_mul_of_pos_right _ (by omega)
      have h16 : (tP.k + 2) ^ 2 * (16 * Z3) = 2 * (tP.k + 2) ^ 2 * (8 * Z3) := by ring
      have h4eq : 4 * (tP.k + 2) ^ 2 * (8 * Z3) =
          2 * (tP.k + 2) ^ 2 * (8 * Z3) + (tP.k + 2) ^ 2 * (8 * Z3) + (tP.k + 2) ^ 2 * (8 * Z3) := by ring
      simp only [valSize, pairWord_length] at htbl_sz hsimB_expand hcode_t hlogpw hlogpw0 hlogtp htp_term ⊢
      omega) hsim
  have hsim_sz : valSize simRes ≤ 2 * (inNPSimBud P tP wB).eval z.length + 80 + z.length + 1 := by
    have := evalProg_done_size_le hsim'; simp only [valSize] at this; omega
  have hlst := evalProg_constVal_spec (totalOracle emptyOracle)
    (.list [.pair (.nat 1) (.bool true)]) (.word z)
  obtain ⟨rml, hml⟩ := evalProg_mkPair_spec hsim' hlst
  have hmem := evalProg_prim_spec (totalOracle emptyOracle) .listMem
    (.pair simRes (.list [.pair (.nat 1) (.bool true)]))
  obtain ⟨rf, hf⟩ := evalProg_comp_spec hml hmem
  have hl1 : Nat.log2 1 = 0 := by decide
  have hf' := evalProg_mono (g₂ := 5 * (inNPSimBud P tP wB).eval z.length + 200) (by
    simp only [evalPrim, valSize, valSize.valSizeList, hl1] at hsim_sz hsimB_expand ⊢; omega) hf
  have hval_mem : evalPrim .listMem (.pair simRes (.list [.pair (.nat 1) (.bool true)])) =
      .bool (decide (simRes = .pair (.nat 1) (.bool true))) := by
    simp [evalPrim]
  rw [hval_mem] at hf'
  exact ⟨_, hf'⟩

/-- Helper: given an oracle `A` with an oracle-free positive verifier `(V₁, t₁, w₁)` for `A`
and an oracle-free negative verifier `(V₀, t₀, w₀)` for `!A`, every `L ∈ NP^A` belongs to `NP`. -/
theorem inNP_of_inNP_and_inCoNP_oracle {A L : Lang}
    (hA_np : InNP emptyOracle A) (hA_conp : InCoNP emptyOracle A) (hL : InNP A L) :
    InNP emptyOracle L := by
  rcases inNP_emptyOracle_exists_oracleFree hA_np with ⟨V₁, t₁, w₁, hfree₁, htot₁, hspec₁⟩
  rcases inNP_emptyOracle_exists_oracleFree hA_conp with ⟨V₀, t₀, w₀, hfree₀, htot₀, hspec₀⟩
  rcases (inSigmaP_one_iff A L).mpr hL with ⟨B, wB, hB, hLspec⟩
  rcases (inPiP_zero_iff A B).mp hB with ⟨P, tP, hP⟩
  let getX : LutzProg := .prim .fstWordOp
  let getW : LutzProg := .comp (.prim .sndWordOp) (.prim .fstWordOp)
  let getChain : LutzProg := .comp (.prim .sndWordOp) (.prim .sndWordOp)
  let getList : LutzProg := .comp getChain unpackWordChainProg
  let chkWLen : LutzProg :=
    .comp (.mkPair (.comp getW (.prim .wordLen))
      (.comp (.comp getX (.prim .wordLen)) (polyEvalProg wB))) (.prim .natLe)
  let chkEntries : LutzProg :=
    .comp (.mkPair (.constVal .nil) getList) (listAllProg (chkEntryProg V₁ V₀ w₁ w₀))
  let V_all : LutzProg := inNPTableVerifier V₁ V₀ P w₁ w₀ wB tP
  let entryBud : PolyBound := inNPEntryBud t₁ t₀ w₁ w₀
  let simBudB : PolyBound := inNPSimBud P tP wB
  let totBud : PolyBound := inNPTotBud P t₁ t₀ w₁ w₀ wB tP
  have hV_spec : ∀ z : Word,
      let x := fstWord z
      let w := fstWord (sndWord z)
      let es := decodeWordChain (sndWord (sndWord z))
      let tbl := (es.reverse.map inNPEntryPair).reverse
      ∃ b : Bool,
        runBool emptyOracle (totBud.eval z.length) V_all z = some b ∧
        (b = true ↔
          w.length ≤ wB.eval x.length ∧
          (∀ e ∈ es, inNPEntryValid V₁ V₀ t₁ t₀ w₁ w₀ e = true) ∧
          ∃ r, evalProg (lookupTable tbl) (tP.eval (pairWord x w).length) P
            (.word (pairWord x w)) = some (.done (.bool true), r)) := by
    intro z
    set x := fstWord z
    set w := fstWord (sndWord z)
    set chainW := sndWord (sndWord z)
    set es := decodeWordChain chainW
    set tbl := (es.reverse.map inNPEntryPair).reverse
    have hxl : x.length ≤ z.length := fstWord_length_le z
    have hswl : (sndWord z).length ≤ z.length := sndWord_length_le z
    have hwl : w.length ≤ z.length := (fstWord_length_le (sndWord z)).trans hswl
    have hchl : chainW.length ≤ z.length := (sndWord_length_le (sndWord z)).trans hswl
    have hes_len : es.length ≤ chainW.length ∧ ∀ e ∈ es, e.length ≤ chainW.length :=
      decodeWordChain_len_bounds chainW
    have hgetX : evalProg (totalOracle emptyOracle) (z.length + 2) getX (.word z) =
        some (.done (.word x), z.length + 2 - (x.length + 2)) := by
      simpa [getX, x, evalPrim, valSize] using evalProg_mono (g₂ := z.length + 2)
        (by dsimp only [x] at hxl; simp [evalPrim, valSize]; omega)
        (evalProg_prim_spec (totalOracle emptyOracle) .fstWordOp (.word z))
    have hgetSnd : evalProg (totalOracle emptyOracle) (z.length + 2) (.prim .sndWordOp) (.word z) =
        some (.done (.word (sndWord z)), z.length + 2 - ((sndWord z).length + 2)) := by
      simpa [evalPrim, valSize] using evalProg_mono (g₂ := z.length + 2)
        (by simp [evalPrim, valSize]; omega) (evalProg_prim_spec (totalOracle emptyOracle) .sndWordOp (.word z))
    have hgetW : ∃ r, evalProg (totalOracle emptyOracle) (2 * z.length + 6) getW (.word z) =
        some (.done (.word w), r) := by
      obtain ⟨r, hr⟩ := evalProg_comp_spec hgetSnd
        (evalProg_prim_spec (totalOracle emptyOracle) .fstWordOp (.word (sndWord z)))
      exact ⟨_, evalProg_mono (g₂ := 2 * z.length + 6)
        (by dsimp only [w] at hwl; simp [evalPrim, valSize]; omega) hr⟩
    have hgetCh : ∃ r, evalProg (totalOracle emptyOracle) (2 * z.length + 6) getChain (.word z) =
        some (.done (.word chainW), r) := by
      obtain ⟨r, hr⟩ := evalProg_comp_spec hgetSnd
        (evalProg_prim_spec (totalOracle emptyOracle) .sndWordOp (.word (sndWord z)))
      exact ⟨_, evalProg_mono (g₂ := 2 * z.length + 6)
        (by dsimp only [chainW] at hchl; simp [evalPrim, valSize]; omega) hr⟩
    have hgetList : ∃ r, evalProg (totalOracle emptyOracle) (90 * (z.length + 1) ^ 2) getList (.word z) =
        some (.done (.list (es.reverse.map .word)), r) := by
      obtain ⟨r1, h1⟩ := hgetCh
      obtain ⟨r2, h2⟩ := eval_unpackWordChainProg (totalOracle emptyOracle) chainW
      obtain ⟨r3, h3⟩ := evalProg_comp_spec h1 h2
      have hsq : (chainW.length + 1) ^ 2 ≤ (z.length + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      exact ⟨_, evalProg_mono (g₂ := 90 * (z.length + 1) ^ 2) (by nlinarith) h3⟩
    have hchkWLen : ∃ r, evalProg (totalOracle emptyOracle)
        (2 * (wB.k + 2) ^ 2 * (z.length + 12) + 8 * (Nat.log2 wB.c + 4) + 12 * z.length + 40)
        chkWLen (.word z) = some (.done (.bool (decide (w.length ≤ wB.eval x.length))), r) := by
      obtain ⟨rw1, hw1⟩ := hgetW
      have hwl_op := evalProg_prim_spec (totalOracle emptyOracle) .wordLen (.word w)
      obtain ⟨r1, h1⟩ := evalProg_comp_spec hw1 hwl_op
      have hxl_op := evalProg_prim_spec (totalOracle emptyOracle) .wordLen (.word x)
      obtain ⟨r2, h2⟩ := evalProg_comp_spec hgetX hxl_op
      obtain ⟨r3, h3⟩ := eval_polyEvalProg (totalOracle emptyOracle) wB x.length
      obtain ⟨r4, h4⟩ := evalProg_comp_spec (by simpa [evalPrim] using h2) h3
      obtain ⟨r5, h5⟩ := evalProg_mkPair_spec (by simpa [evalPrim] using h1) h4
      have hle_op := evalProg_prim_spec (totalOracle emptyOracle) .natLe
        (.pair (.nat w.length) (.nat (wB.eval x.length)))
      obtain ⟨r6, h6⟩ := evalProg_comp_spec h5 hle_op
      have hlogx : Nat.log2 x.length ≤ z.length := (Nat.log2_le_self _).trans hxl
      have hlogw : Nat.log2 w.length ≤ z.length := (Nat.log2_le_self _).trans hwl
      have hlogx1 : Nat.log2 (x.length + 1) ≤ z.length + 1 := (Nat.log2_le_self _).trans (by omega)
      have hlogwb : Nat.log2 (wB.eval x.length) ≤ wB.k * (z.length + 2) + Nat.log2 wB.c + 1 := by
        have h1 := log2_mul_le_m2 wB.c ((x.length + 1) ^ wB.k)
        have h2 := log2_pow_le (x.length + 1) wB.k
        have h3 : wB.k * (Nat.log2 (x.length + 1) + 1) ≤ wB.k * (z.length + 2) :=
          Nat.mul_le_mul_left _ (by omega)
        simp only [PolyBound.eval]; omega
      have h6' := evalProg_mono
        (g₂ := 2 * (wB.k + 2) ^ 2 * (z.length + 12) + 8 * (Nat.log2 wB.c + 4) + 12 * z.length + 40) (by
          have ht1 : (wB.k + 2) ^ 2 * (Nat.log2 (x.length + 1) + 10) ≤ (wB.k + 2) ^ 2 * (z.length + 12) :=
            Nat.mul_le_mul_left _ (by omega)
          have ht2 : wB.k * (z.length + 2) ≤ (wB.k + 2) ^ 2 * (z.length + 12) :=
            Nat.mul_le_mul (by nlinarith) (by omega)
          have h2m : 2 * (wB.k + 2) ^ 2 * (z.length + 12) =
              (wB.k + 2) ^ 2 * (z.length + 12) + (wB.k + 2) ^ 2 * (z.length + 12) := by ring
          simp only [evalPrim, valSize]; omega) h6
      exact ⟨_, by simpa [chkWLen, evalPrim] using h6'⟩
    have hval_list_sz : valSize (.list (es.reverse.map LutzVal.word)) ≤ 2 * z.length + 2 := by
      have h1 := unpackChainState_size chainW.length chainW []
      have h2 : (unpackChainState chainW.length chainW []).2 = es.reverse.map LutzVal.word := by
        simpa [es, decodeWordChain] using unpackChainState_snd chainW.length chainW []
      rw [h2] at h1; simp only [valSize, valSize.valSizeList] at h1 ⊢; omega
    have hchkEntries : ∃ r, evalProg (totalOracle emptyOracle)
        ((z.length + 1) * (entryBud.eval z.length + 40 * z.length + 120) + 200 * (z.length + 1) ^ 2 + 200)
        chkEntries (.word z) =
        some (.done (.bool (es.reverse.all (inNPEntryValid V₁ V₀ t₁ t₀ w₁ w₀))), r) := by
      obtain ⟨rgl, hgl⟩ := hgetList
      have hnc := evalProg_constVal_spec (totalOracle emptyOracle) .nil (.word z)
      obtain ⟨rm, hm⟩ := evalProg_mkPair_spec hnc hgl
      have hce : ∀ v ∈ es.reverse.map LutzVal.word,
          ∃ r, evalProg (totalOracle emptyOracle) (entryBud.eval z.length) (chkEntryProg V₁ V₀ w₁ w₀)
            (.pair .nil v) = some (.done (.bool (inNPEntryValidVal V₁ V₀ t₁ t₀ w₁ w₀ v)), r) := by
        intro v hv; rcases List.mem_map.mp hv with ⟨e, he_rev, rfl⟩
        exact eval_chkEntryProg htot₁ htot₀ z.length e ((hes_len.2 e (List.mem_reverse.mp he_rev)).trans hchl)
      obtain ⟨rall, hall⟩ := eval_listAllProg hce
      obtain ⟨rf, hf⟩ := evalProg_comp_spec hm hall
      have hall_eq : (es.reverse.map LutzVal.word).all (inNPEntryValidVal V₁ V₀ t₁ t₀ w₁ w₀) =
          es.reverse.all (inNPEntryValid V₁ V₀ t₁ t₀ w₁ w₀) := by
        induction es.reverse with | nil => rfl | cons a as ih => simp [inNPEntryValidVal, ih]
      rw [hall_eq] at hf
      have hlen_le : (es.reverse.map LutzVal.word).length ≤ z.length := by
        simp only [List.length_map, List.length_reverse]; omega
      have hmul_le : ((es.reverse.map LutzVal.word).length + 1) *
          (entryBud.eval z.length + 20 * (valSize .nil + valSize (.list (es.reverse.map LutzVal.word))) + 60) ≤
          (z.length + 1) * (entryBud.eval z.length + 40 * z.length + 120) :=
        Nat.mul_le_mul (by omega) (by simp only [valSize] at hval_list_sz ⊢; omega)
      have hzk : z.length + 1 ≤ (z.length + 1) ^ 2 := Nat.le_self_pow (by decide) _
      have hf' := evalProg_mono
        (g₂ := (z.length + 1) * (entryBud.eval z.length + 40 * z.length + 120) + 200 * (z.length + 1) ^ 2 + 200)
        (by simp only [valSize] at hval_list_sz hmul_le ⊢; omega) hf
      exact ⟨_, by simpa [chkEntries] using hf'⟩
    have hlin2 : (PolyBound.linear 2).eval z.length = 2 * (z.length + 1) := by
      simp [PolyBound.linear, PolyBound.eval]
    have htot_ge : 200 * (2 * (z.length + 1) * (entryBud.eval z.length + 60 * (z.length + 1)) +
        simBudB.eval z.length) ≤ totBud.eval z.length := by
      have hm1 := (((PolyBound.linear 2).mul (entryBud.add (PolyBound.linear 60))).add simBudB).eval_mul
        (PolyBound.const 200) z.length
      have ha1 := ((PolyBound.linear 2).mul (entryBud.add (PolyBound.linear 60))).le_add simBudB z.length
      have hm2 := (PolyBound.linear 2).eval_mul (entryBud.add (PolyBound.linear 60)) z.length
      have ha2 := entryBud.le_add (PolyBound.linear 60) z.length
      have hc200 : (PolyBound.const 200).eval z.length = 200 := by simp [PolyBound.const, PolyBound.eval]
      have hl60 : (PolyBound.linear 60).eval z.length = 60 * (z.length + 1) := by
        simp [PolyBound.linear, PolyBound.eval]
      have hmul_le : 2 * (z.length + 1) * (entryBud.eval z.length + 60 * (z.length + 1)) ≤
          ((PolyBound.linear 2).mul (entryBud.add (PolyBound.linear 60))).eval z.length := by
        rw [← hm2, hlin2]; exact Nat.mul_le_mul_left _ (by omega)
      dsimp only [totBud, inNPTotBud]; rw [← hm1, hc200]; omega
    obtain ⟨rwl, hwl'⟩ := hchkWLen
    obtain ⟨rent, hent'⟩ := hchkEntries
    obtain ⟨rsim, hsim'⟩ := eval_inNPTableChkSim P tP wB z
    set simRes : LutzVal :=
      match evalProg (lookupTable tbl) (tP.eval (pairWord x w).length) P (.word (pairWord x w)) with
      | none => .pair (.nat 0) .nil
      | some (.done out, _) => .pair (.nat 1) out
      | some (.need q, _) => .pair (.nat 2) (.word q)
    set Z3 := (z.length + 1) ^ 3
    have hZ3_pos : 1 ≤ Z3 := Nat.one_le_pow 3 (z.length + 1) (by omega)
    have hZ1_le : z.length + 1 ≤ Z3 := by dsimp only [Z3]; exact Nat.le_self_pow (by decide) _
    have hZ2_le : (z.length + 1) ^ 2 ≤ Z3 := by
      dsimp only [Z3]; exact Nat.pow_le_pow_right (by omega) (by decide)
    have hsimB_expand : 4 * (wB.k + 2) ^ 2 * (8 * Z3) + 8 * (Nat.log2 wB.c + 4) * (8 * Z3) +
        600 * (8 * Z3) ≤ simBudB.eval z.length := by
      have ha := (tP.comp inNPMaxLenB).le_add
        ((PolyBound.const (4 * (tP.k + 2) ^ 2 + 4 * (wB.k + 2) ^ 2 +
          8 * (Nat.log2 tP.c + 4) + 8 * (Nat.log2 wB.c + 4) +
          4 * valSize (.nat (encodeProg P)) + 600)).mul
          ((PolyBound.linear 2).mul ((PolyBound.linear 2).mul (PolyBound.linear 2)))) z.length
      have hm1 := (PolyBound.const (4 * (tP.k + 2) ^ 2 + 4 * (wB.k + 2) ^ 2 +
        8 * (Nat.log2 tP.c + 4) + 8 * (Nat.log2 wB.c + 4) +
        4 * valSize (.nat (encodeProg P)) + 600)).eval_mul
        ((PolyBound.linear 2).mul ((PolyBound.linear 2).mul (PolyBound.linear 2))) z.length
      have hm2 := (PolyBound.linear 2).eval_mul ((PolyBound.linear 2).mul (PolyBound.linear 2)) z.length
      have hm3 := (PolyBound.linear 2).eval_mul (PolyBound.linear 2) z.length
      have hcc : (PolyBound.const (4 * (tP.k + 2) ^ 2 + 4 * (wB.k + 2) ^ 2 +
        8 * (Nat.log2 tP.c + 4) + 8 * (Nat.log2 wB.c + 4) +
        4 * valSize (.nat (encodeProg P)) + 600)).eval z.length =
        4 * (tP.k + 2) ^ 2 + 4 * (wB.k + 2) ^ 2 +
        8 * (Nat.log2 tP.c + 4) + 8 * (Nat.log2 wB.c + 4) +
        4 * valSize (.nat (encodeProg P)) + 600 := by simp [PolyBound.const, PolyBound.eval]
      have hcube : ((PolyBound.linear 2).mul ((PolyBound.linear 2).mul (PolyBound.linear 2))).eval z.length =
          8 * Z3 := by rw [← hm2, ← hm3, hlin2]; dsimp only [Z3]; ring
      have hr : (4 * (tP.k + 2) ^ 2 + 4 * (wB.k + 2) ^ 2 +
          8 * (Nat.log2 tP.c + 4) + 8 * (Nat.log2 wB.c + 4) +
          4 * valSize (.nat (encodeProg P)) + 600) * (8 * Z3) =
          4 * (tP.k + 2) ^ 2 * (8 * Z3) + 4 * (wB.k + 2) ^ 2 * (8 * Z3) +
          8 * (Nat.log2 tP.c + 4) * (8 * Z3) + 8 * (Nat.log2 wB.c + 4) * (8 * Z3) +
          4 * valSize (.nat (encodeProg P)) * (8 * Z3) + 600 * (8 * Z3) := by ring
      dsimp only [simBudB, inNPSimBud] at ha ⊢; rw [hcc, hcube] at hm1; omega
    have hwb_le : 2 * (wB.k + 2) ^ 2 * (z.length + 12) + 8 * (Nat.log2 wB.c + 4) + 12 * z.length + 40 ≤
        simBudB.eval z.length := by
      have h1 : 2 * (wB.k + 2) ^ 2 * (z.length + 12) ≤ 2 * (wB.k + 2) ^ 2 * (16 * Z3) :=
        Nat.mul_le_mul_left _ (by omega)
      have h16 : 2 * (wB.k + 2) ^ 2 * (16 * Z3) = 4 * (wB.k + 2) ^ 2 * (8 * Z3) := by ring
      have h2 : 8 * (Nat.log2 wB.c + 4) ≤ 8 * (Nat.log2 wB.c + 4) * (8 * Z3) :=
        Nat.le_mul_of_pos_right _ (by omega)
      omega
    have hent_le : (z.length + 1) * (entryBud.eval z.length + 40 * z.length + 120) +
        200 * (z.length + 1) ^ 2 + 200 ≤ totBud.eval z.length / 4 := by
      have h1 : (z.length + 1) * (entryBud.eval z.length + 40 * z.length + 120) ≤
          2 * (z.length + 1) * (entryBud.eval z.length + 60 * (z.length + 1)) := by
        have h2 : 2 * (z.length + 1) * (entryBud.eval z.length + 60 * (z.length + 1)) =
            (z.length + 1) * (2 * entryBud.eval z.length + 120 * (z.length + 1)) := by ring
        rw [h2]; exact Nat.mul_le_mul_left _ (by omega)
      omega
    have hsimRes_iff : simRes = .pair (.nat 1) (.bool true) ↔
        ∃ r, evalProg (lookupTable tbl) (tP.eval (pairWord x w).length) P
          (.word (pairWord x w)) = some (.done (.bool true), r) := by
      simp only [simRes]
      cases h : evalProg (lookupTable tbl) (tP.eval (pairWord x w).length) P (.word (pairWord x w)) with
      | none => simp
      | some p =>
        rcases p with ⟨res, r⟩
        cases res with
        | need _ => simp
        | done val => cases val <;> simp
    by_cases h1 : w.length ≤ wB.eval x.length
    · simp only [h1, decide_true] at hwl'
      by_cases h2 : es.reverse.all (inNPEntryValid V₁ V₀ t₁ t₀ w₁ w₀) = true
      · rw [h2] at hent'
        obtain ⟨ri, hi⟩ := evalProg_ite_true_spec (F := .constVal (.bool false)) hent' hsim'
        obtain ⟨ro, ho⟩ := evalProg_ite_true_spec (F := .constVal (.bool false)) hwl' hi
        have ho' := evalProg_mono (g₂ := totBud.eval z.length) (by
          dsimp only [simBudB] at htot_ge hsimB_expand hwb_le; omega) ho
        refine ⟨decide (simRes = .pair (.nat 1) (.bool true)), ?_, ?_⟩
        · change runBool emptyOracle (totBud.eval z.length)
            (.ite chkWLen (.ite chkEntries (inNPTableChkSim P tP) (.constVal (.bool false)))
              (.constVal (.bool false))) z = _
          unfold runBool runVal; rw [ho']
        · have hall : ∀ e ∈ es, inNPEntryValid V₁ V₀ t₁ t₀ w₁ w₀ e = true := fun e he =>
            List.all_eq_true.mp h2 e (List.mem_reverse.mpr he)
          exact ⟨fun h => ⟨h1, hall, hsimRes_iff.mp (decide_eq_true_eq.mp h)⟩,
            fun ⟨_, _, h⟩ => decide_eq_true_eq.mpr (hsimRes_iff.mpr h)⟩
      · have h2f : es.reverse.all (inNPEntryValid V₁ V₀ t₁ t₀ w₁ w₀) = false := Bool.eq_false_iff.mpr h2
        rw [h2f] at hent'
        have hfc := evalProg_constVal_spec (totalOracle emptyOracle) (.bool false) (.word z)
        obtain ⟨ri, hi⟩ := evalProg_ite_false_spec (T := inNPTableChkSim P tP) hent' hfc
        obtain ⟨ro, ho⟩ := evalProg_ite_true_spec (F := .constVal (.bool false)) hwl' hi
        have ho' := evalProg_mono (g₂ := totBud.eval z.length) (by simp only [valSize]; omega) ho
        refine ⟨false, ?_, ?_⟩
        · change runBool emptyOracle (totBud.eval z.length)
            (.ite chkWLen (.ite chkEntries (inNPTableChkSim P tP) (.constVal (.bool false)))
              (.constVal (.bool false))) z = _
          unfold runBool runVal; rw [ho']
        · simp only [Bool.false_eq_true, false_iff, not_and]
          intro _ hall _
          exact h2 (List.all_eq_true.mpr fun e he => hall e (List.mem_reverse.mp he))
    · simp only [h1, decide_false] at hwl'
      have hfc := evalProg_constVal_spec (totalOracle emptyOracle) (.bool false) (.word z)
      obtain ⟨ro, ho⟩ := evalProg_ite_false_spec
        (T := .ite chkEntries (inNPTableChkSim P tP) (.constVal (.bool false))) hwl' hfc
      have ho' := evalProg_mono (g₂ := totBud.eval z.length) (by simp only [valSize]; omega) ho
      refine ⟨false, ?_, by simp [h1]⟩
      change runBool emptyOracle (totBud.eval z.length)
        (.ite chkWLen (.ite chkEntries (inNPTableChkSim P tP) (.constVal (.bool false)))
          (.constVal (.bool false))) z = _
      unfold runBool runVal; rw [ho']
  -- Build polynomial witness bound `wAll` for `W = pairWord w chainW`:
  set lenXW : PolyBound := (PolyBound.linear 2).add wB
  set qMax : PolyBound := (lenXW.add (tP.comp lenXW)).add (PolyBound.const 4)
  set entryMax : PolyBound :=
    ((PolyBound.const 2).mul (qMax.add (PolyBound.const 2))).add ((w₁.comp qMax).add (w₀.comp qMax))
  set chainMax : PolyBound :=
    (((PolyBound.const 2).mul entryMax).add (PolyBound.const 2)).mul (tP.comp lenXW)
  set wAll : PolyBound := (((PolyBound.const 2).mul wB).add chainMax).add (PolyBound.const 2)
  refine ⟨V_all, totBud, wAll, fun z => ⟨(hV_spec z).choose, (hV_spec z).choose_spec.1⟩, fun x => ?_⟩
  rw [hLspec x]
  constructor
  · rintro ⟨w, hwl, hbw⟩
    have hrun := hP (pairWord x w)
    rw [hbw] at hrun
    unfold runBool runVal at hrun
    cases he : evalProg (totalOracle A) (tP.eval (pairWord x w).length) P (.word (pairWord x w)) with
    | none => rw [he] at hrun; cases hrun
    | some p =>
      rcases p with ⟨res, r⟩; rw [he] at hrun
      cases res with
      | need _ => cases hrun
      | done val =>
        cases val with
        | bool b =>
          simp only [Option.some.injEq] at hrun; subst hrun
          set qs := queriesProg (totalOracle A) (tP.eval (pairWord x w).length) P (.word (pairWord x w))
          have hq_len : qs.length ≤ tP.eval (pairWord x w).length := queriesProg_length_le _ _ _ _
          have hq_mem : ∀ q ∈ qs, q.length < valSize (.word (pairWord x w)) + tP.eval (pairWord x w).length :=
            fun _ hq => queriesProg_mem_length_lt _ _ _ _ hq
          -- Build certified entry `e(q) = pairWord (A q :: q) wit(q)` for each `q ∈ qs`:
          have hex_entry : ∀ q : Word, ∃ wit : Word,
              inNPEntryValid V₁ V₀ t₁ t₀ w₁ w₀ (pairWord (A q :: q) wit) = true ∧
              wit.length ≤ w₁.eval q.length + w₀.eval q.length := by
            intro q
            cases haq : A q with
            | true =>
              obtain ⟨wit, hw1, hv1⟩ := (hspec₁ q).mp haq
              refine ⟨wit, ?_, by omega⟩
              simp only [inNPEntryValid, fstWord_pairWord, sndWord_pairWord, List.length_cons,
                Nat.le_add_left, ↓reduceIte, List.drop_succ_cons, List.drop_zero, List.getD_cons_zero,
                hw1, decide_true, Bool.true_and, hv1, Option.getD_some]
            | false =>
              have hnot : (!A q) = true := by simp [haq]
              obtain ⟨wit, hw0, hv0⟩ := (hspec₀ q).mp hnot
              refine ⟨wit, ?_, by omega⟩
              simp only [inNPEntryValid, fstWord_pairWord, sndWord_pairWord, List.length_cons,
                Nat.le_add_left, ↓reduceIte, List.drop_succ_cons, List.drop_zero, List.getD_cons_zero,
                Bool.false_eq_true, hw0, decide_true, Bool.true_and, hv0, Option.getD_some]
          let mkEnt (q : Word) : Word := pairWord (A q :: q) (hex_entry q).choose
          let es : List Word := qs.map mkEnt
          let chainW : Word := encodeWordChain es
          let W : Word := pairWord w chainW
          have hlen_xw : (pairWord x w).length ≤ lenXW.eval x.length := by
            have ha := (PolyBound.linear 2).le_add wB x.length
            have hlin : (PolyBound.linear 2).eval x.length = 2 * (x.length + 1) := by
              simp [PolyBound.linear, PolyBound.eval]
            simp only [pairWord_length]; dsimp only [lenXW]; omega
          have htp_le : tP.eval (pairWord x w).length ≤ (tP.comp lenXW).eval x.length :=
            (tP.eval_mono hlen_xw).trans (tP.le_comp lenXW x.length)
          have hent_le : ∀ e ∈ es, e.length ≤ entryMax.eval x.length := by
            intro e he_mem
            rcases List.mem_map.mp he_mem with ⟨q, hq, rfl⟩
            have hql : q.length ≤ qMax.eval x.length := by
              have hlt := hq_mem q hq; simp only [valSize] at hlt
              have ha1 := (lenXW.add (tP.comp lenXW)).le_add (PolyBound.const 4) x.length
              have ha2 := lenXW.le_add (tP.comp lenXW) x.length
              have hc4 : (PolyBound.const 4).eval x.length = 4 := by simp [PolyBound.const, PolyBound.eval]
              dsimp only [qMax]; omega
            have hwit_le : (hex_entry q).choose.length ≤ w₁.eval q.length + w₀.eval q.length :=
              (hex_entry q).choose_spec.2
            have hw1_le : w₁.eval q.length ≤ (w₁.comp qMax).eval x.length :=
              (w₁.eval_mono hql).trans (w₁.le_comp qMax x.length)
            have hw0_le : w₀.eval q.length ≤ (w₀.comp qMax).eval x.length :=
              (w₀.eval_mono hql).trans (w₀.le_comp qMax x.length)
            have ha1 := ((PolyBound.const 2).mul (qMax.add (PolyBound.const 2))).le_add
              ((w₁.comp qMax).add (w₀.comp qMax)) x.length
            have ha2 := (w₁.comp qMax).le_add (w₀.comp qMax) x.length
            have ha3 := qMax.le_add (PolyBound.const 2) x.length
            have hm := (PolyBound.const 2).eval_mul (qMax.add (PolyBound.const 2)) x.length
            have hc2 : (PolyBound.const 2).eval x.length = 2 := by simp [PolyBound.const, PolyBound.eval]
            simp only [mkEnt, pairWord_length, List.length_cons]
            dsimp only [entryMax] at ha1 ⊢; rw [hc2] at hm; omega
          have hch_le : chainW.length ≤ chainMax.eval x.length := by
            have h1 := encodeWordChain_length_le (entryMax.eval x.length) es hent_le
            have h2 : es.length ≤ (tP.comp lenXW).eval x.length := by simp only [es, List.length_map]; omega
            have h3 := (((PolyBound.const 2).mul entryMax).add (PolyBound.const 2)).eval_mul
              (tP.comp lenXW) x.length
            have ha := ((PolyBound.const 2).mul entryMax).le_add (PolyBound.const 2) x.length
            have hm := (PolyBound.const 2).eval_mul entryMax x.length
            have hc2 : (PolyBound.const 2).eval x.length = 2 := by simp [PolyBound.const, PolyBound.eval]
            have h4 : 2 * entryMax.eval x.length + 1 ≤
                (((PolyBound.const 2).mul entryMax).add (PolyBound.const 2)).eval x.length := by
              rw [hc2] at hm; omega
            have hmul := Nat.mul_le_mul h4 h2
            dsimp only [chainMax]; rw [← h3]; exact h1.trans hmul
          have hW_le : W.length ≤ wAll.eval x.length := by
            have ha1 := (((PolyBound.const 2).mul wB).add chainMax).le_add (PolyBound.const 2) x.length
            have ha2 := ((PolyBound.const 2).mul wB).le_add chainMax x.length
            have hm := (PolyBound.const 2).eval_mul wB x.length
            have hc2 : (PolyBound.const 2).eval x.length = 2 := by simp [PolyBound.const, PolyBound.eval]
            simp only [W, pairWord_length]; dsimp only [wAll] at ha1 ⊢; rw [hc2] at hm; omega
          refine ⟨W, hW_le, ?_⟩
          have hspec := hV_spec (pairWord x W)
          obtain ⟨b_out, hrun_out, hiff_out⟩ := hspec
          simp only [fstWord_pairWord, sndWord_pairWord, W, chainW, decodeWordChain_encodeWordChain] at hiff_out
          have hcov : ∀ q ∈ qs, lookupTable ((es.reverse.map inNPEntryPair).reverse) q = some (A q) := by
            intro q hq
            have hmem_tbl : .pair (.word q) (.bool (A q)) ∈ (es.reverse.map inNPEntryPair).reverse := by
              rw [List.mem_reverse]
              refine List.mem_map.mpr ⟨mkEnt q, List.mem_reverse.mpr (List.mem_map.mpr ⟨q, hq, rfl⟩), ?_⟩
              simp [inNPEntryPair, mkEnt]
            refine lookupTable_of_mem_cons hmem_tbl fun q' b' hm hqq => ?_
            rw [List.mem_reverse] at hm
            rcases List.mem_map.mp hm with ⟨e, he_rev, heq⟩
            rcases List.mem_map.mp (List.mem_reverse.mp he_rev) with ⟨q0, _, rfl⟩
            simp only [inNPEntryPair, mkEnt, fstWord_pairWord, List.drop_succ_cons, List.drop_zero,
              List.getD_cons_zero, LutzVal.pair.injEq, LutzVal.word.injEq, LutzVal.bool.injEq] at heq
            rcases heq with ⟨rfl, rfl⟩; subst hqq; rfl
          have hsim_ok : evalProg (lookupTable ((es.reverse.map inNPEntryPair).reverse))
              (tP.eval (pairWord x w).length) P (.word (pairWord x w)) = some (.done (.bool true), r) := by
            rw [evalProg_table_complete hcov, he]
          have hall_ok : ∀ e ∈ es, inNPEntryValid V₁ V₀ t₁ t₀ w₁ w₀ e = true := by
            intro e he_m; rcases List.mem_map.mp he_m with ⟨q, _, rfl⟩
            exact (hex_entry q).choose_spec.1
          have hb_true : b_out = true := hiff_out.mpr ⟨hwl, hall_ok, r, hsim_ok⟩
          rw [hrun_out, hb_true]
        | _ => simp at hrun
  · rintro ⟨W, _, hacc⟩
    have hspec := hV_spec (pairWord x W)
    obtain ⟨b_out, hrun_out, hiff_out⟩ := hspec
    rw [hrun_out, Option.some.injEq] at hacc
    simp only [fstWord_pairWord, sndWord_pairWord] at hiff_out
    obtain ⟨hwl, hall, r, hsim⟩ := hiff_out.mp hacc
    set w := fstWord W
    set es := decodeWordChain (sndWord W)
    set tbl := (es.reverse.map inNPEntryPair).reverse
    -- Every entry answered by `tbl` agrees with `A`!
    have htbl_sound : ∀ q b, lookupTable tbl q = some b → A q = b := by
      intro q b hlk
      have hm := lookupTable_mem_of_some hlk
      rw [List.mem_reverse] at hm
      rcases List.mem_map.mp hm with ⟨e, he_rev, heq⟩
      have hv := hall e (List.mem_reverse.mp he_rev)
      simp only [inNPEntryPair, LutzVal.pair.injEq, LutzVal.word.injEq, LutzVal.bool.injEq] at heq
      rcases heq with ⟨hq_eq, hb_eq⟩
      simp only [inNPEntryValid] at hv
      split_ifs at hv with h1le hbit
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
        obtain ⟨hw1, hv1⟩ := hv
        rw [hq_eq] at hw1 hv1
        have hrun1 : runBool emptyOracle (t₁.eval (pairWord q (sndWord e)).length) V₁
            (pairWord q (sndWord e)) = some true := by
          obtain ⟨b1, hb1⟩ := htot₁ (pairWord q (sndWord e))
          rw [hb1] at hv1; simp at hv1; rw [hb1, hv1]
        have ha1 : A q = true := (hspec₁ q).mpr ⟨sndWord e, hw1, hrun1⟩
        rw [← hb_eq, hbit, ha1]
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
        obtain ⟨hw0, hv0⟩ := hv
        rw [hq_eq] at hw0 hv0
        have hrun0 : runBool emptyOracle (t₀.eval (pairWord q (sndWord e)).length) V₀
            (pairWord q (sndWord e)) = some true := by
          obtain ⟨b0, hb0⟩ := htot₀ (pairWord q (sndWord e))
          rw [hb0] at hv0; simp at hv0; rw [hb0, hv0]
        have ha0 : (!A q) = true := (hspec₀ q).mpr ⟨sndWord e, hw0, hrun0⟩
        have haf : A q = false := by cases h : A q with | false => rfl | true => rw [h] at ha0; cases ha0
        have hbf : ((fstWord e).getD 0 false) = false := Bool.eq_false_iff.mpr hbit
        rw [← hb_eq, hbf, haf]
    have hA_run := evalProg_table_sound htbl_sound hsim
    have hP_run := hP (pairWord x w)
    unfold runBool runVal at hP_run
    rw [hA_run] at hP_run
    exact ⟨w, hwl, (Option.some.inj hP_run).symm⟩

/-- Exact characterization `NP ∩ co-NP = Low(NP)` (Schöning 1983 / Lutz 1997). -/
theorem inNP_inter_inCoNP_iff_lowNP (A : Lang) :
    LowNP A ↔ InNP emptyOracle A ∧ InCoNP emptyOracle A := by
  constructor
  · intro hlow
    exact ⟨(hlow A).mp (inP_subset_inNP (inP_self A)),
      (hlow (fun x => !A x)).mp (inP_subset_inNP (inP_compl (inP_self A)))⟩
  · rintro ⟨hnp, hconp⟩ L
    exact ⟨inNP_of_inNP_and_inCoNP_oracle hnp hconp, inNP_emptyOracle_subset A⟩

/-- `Low(NP) ⊆ Low(Δ_2^P)`: if `NP^A = NP` then `Δ_2^{P, A} = Δ_2^P`. -/
theorem lowNP_subset_lowDelta2P {A : Oracle} (h : LowNP A) : LowDelta2P A := by
  intro L
  constructor
  · rintro ⟨B, hB, hL⟩
    exact ⟨B, (h B).mp hB, hL⟩
  · exact inDelta2P_emptyOracle_subset A

/-- Monotonicity of the Extended Low Hierarchy: `EL_k ⊆ EL_{k+1}` for every `k ≥ 2`. -/
theorem inEL_mono {k : ℕ} (hk : 2 ≤ k) {A : Oracle} (h : InEL k A) : InEL (k + 1) A := by
  intro L hL
  rcases hL with ⟨B, wB, hB, hspec⟩
  have hB' : InSigmaP (joinOracle A satOracle) (k - 1) (fun z => !B z) := h (fun z => !B z) hB
  have hkeq : (k - 1) + 1 = k := by omega
  have hres : InSigmaP (joinOracle A satOracle) ((k - 1) + 1) L := ⟨B, wB, hB', hspec⟩
  simpa [hkeq] using hres

end PNP.Lutz97
