/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.NullstellensatzInductionBoundsCore
import PNP.NullstellensatzInductionDegreeLB
import PNP.BCIPPebblingNSVsPCExponentialSep
import PNP.TreeResXorAndAtlas

/-!
# Static vs. Dynamic Algebraic Proof Complexity Atlas (`AlgNS_F`, `PC_F`, `PCR_F`, Resolution)

This module synthesizes the Buss–Pitassi (1998) chain-induction bounds and the
Buresh-Oppenheim–Clegg–Impagliazzo–Pitassi (BCIP, 2002) lifted-pebbling exponential separation
into a unified static-vs-dynamic proof-complexity atlas alongside the Resolution and Frege
tree-vs-DAG hierarchy (`PNP.TreeResXorAndAtlas`):

1. **Chain Induction (`chainIndCNF n`):** Both `TreeRes` and `DAGRes` refute `chainIndCNF n` in
   linear size `≤ 2 * n + 3` and constant width `≤ 2`, matching `PC_F` / `PCR_F` (`deg ≤ 2`,
   linear size), whereas static `AlgNS_F` requires tight logarithmic degree `Θ(log n)`
   (`Nat.log 2 n + 1 ≤ π.deg` and `∃ π, π.deg ≤ Nat.clog 2 n + 2`) over every `[Field F]`.
2. **Block-Lifted Pyramid Pebbling (`pyrLiftCNF h`):** Over every `[Field F]`, `PC_F` refutes
   `pyrLiftCNF h` in constant degree `≤ 6` and quadratic size `≤ 23000 * tri h + 11000`, whereas
   every static `AlgNS_F` refutation requires linear height degree `h ≤ π.deg` and exponential
   monomial size `2 ^ ((h - 3) / 3) ≤ π.size`, proving `AlgNS_F ⊊_p PC_F ≤_p PCR_F`.
3. **Unified Static-vs-Dynamic Phase-Transition Atlas:** Pairs the all-field algebraic strict
   hierarchy `AlgNS_F ⊊_p PC_F ≤_p PCR_F` with the propositional tree-vs-DAG hierarchy
   (`TreeRes ⊊_p DAGRes`, `TreeResXor ⊊_p DAGResXor`, `TreeCP ⊊_p DAGCP`, vs.
   `TreeFrege ≡_p DAGFrege`).
-/

namespace PNP.StaticVsDynamicAlgebraicAtlas

open PNP
open PNP.PigeonholeTreeResolution
open PNP.BussFregePHP
open PNP.BoundedDepthFregeAndInterpolation
open PNP.DAGResolutionWidthSize
open PNP.AlgebraicProofCore
open PNP.AlgebraicProofSimulations
open PNP.TreeCPCommunicationCore
open PNP.TreeCPDensityCore
open PNP.TreeCPVsDAGCP
open PNP.ResXorLinearAlgebraCore
open PNP.FregeTreeAndDepth
open PNP.FregeTreeAndLogDepth
open PNP.OrderingPrincipleSeparation
open PNP.RegularVsDAGResolution
open PNP.NullstellensatzInductionBoundsCore
open PNP.NullstellensatzInductionDegreeLB
open PNP.BCIPPebblingNSVsPCExponentialSep
open PNP.TreeResXorAndAtlas

/-! ## Section 1: Linear-Size Width-2 `TreeRes` and `DAGRes` Refutations of `chainIndCNF` -/

/-- Forward Tree-Resolution prefix deriving the unit clause `[⟨k, true⟩]` from `chainIndCNF n`. -/
def chainIndTreePrefix (n : Nat) : (k : Nat) → k ≤ n → TreeResTree (n + 1)
  | 0, _ => .leaf (chainIndSourceClause n)
  | k + 1, hk =>
      have hk_lt : k < n := hk
      .resolve ⟨k, Nat.lt_trans hk_lt (Nat.lt_succ_self n)⟩
        [⟨⟨k + 1, Nat.succ_lt_succ hk_lt⟩, true⟩]
        (chainIndTreePrefix n k (Nat.le_of_lt hk_lt))
        (.leaf (chainIndStepClause n k hk_lt))

private theorem clauseWidth_le_length' {m : Nat} (c : Clause m) : clauseWidth c ≤ c.length :=
  nodup_length_le_of_subset (dedupLits c) c (nodup_dedupLits c) fun _ hx => mem_dedupLits.mp hx

private theorem chainIndStepClause_mem {n k : Nat} (hk : k < n) :
    chainIndStepClause n k hk ∈ chainIndCNF n := by
  dsimp only [chainIndCNF]
  refine List.mem_cons_of_mem _ (List.mem_append_left _ ?_)
  refine List.mem_map.mpr ⟨⟨k, hk⟩, List.mem_finRange ⟨k, hk⟩, rfl⟩

private theorem chainIndTreePrefix_spec (n k : Nat) (hk : k ≤ n) :
    (chainIndTreePrefix n k hk).rootClause =
      [⟨⟨k, Nat.lt_succ_of_le hk⟩, true⟩] ∧
    (chainIndTreePrefix n k hk).isValid (chainIndCNF n) = true ∧
    (chainIndTreePrefix n k hk).size = 2 * k + 1 ∧
    treeResWidth (chainIndTreePrefix n k hk) ≤ 2 := by
  induction k with
  | zero =>
      have hmem : chainIndSourceClause n ∈ chainIndCNF n := by
        dsimp only [chainIndCNF]; exact List.mem_cons_self
      have hrc : (chainIndTreePrefix n 0 hk).rootClause =
          [⟨⟨0, Nat.zero_lt_succ n⟩, true⟩] := rfl
      have hval : (chainIndTreePrefix n 0 hk).isValid (chainIndCNF n) = true := by
        simp [chainIndTreePrefix, TreeResTree.isValid, hmem]
      have hsz : (chainIndTreePrefix n 0 hk).size = 1 := rfl
      have hwid : treeResWidth (chainIndTreePrefix n 0 hk) ≤ 2 := by
        dsimp only [chainIndTreePrefix, treeResWidth]
        exact le_trans (clauseWidth_le_length' _) (by simp [chainIndSourceClause])
      exact ⟨hrc, hval, hsz, hwid⟩
  | succ k ih =>
      obtain ⟨hrc, hval, hsz, hwid⟩ := ih (Nat.le_trans (Nat.le_succ k) hk)
      have hk_lt : k < n := hk
      let vk : Fin (n + 1) := ⟨k, Nat.lt_trans hk_lt (Nat.lt_succ_self n)⟩
      let vk1 : Fin (n + 1) := ⟨k + 1, Nat.succ_lt_succ hk_lt⟩
      have hstep_mem : chainIndStepClause n k hk_lt ∈ chainIndCNF n := chainIndStepClause_mem hk_lt
      have hrc' : (chainIndTreePrefix n (k + 1) hk).rootClause = [⟨vk1, true⟩] := rfl
      have hval' : (chainIndTreePrefix n (k + 1) hk).isValid (chainIndCNF n) = true := by
        dsimp only [chainIndTreePrefix, TreeResTree.isValid]
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
        refine ⟨⟨⟨⟨⟨hval, hstep_mem⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
        · rw [hrc]; simp
        · simp [TreeResTree.rootClause, chainIndStepClause]
        · intro lt hlt
          rw [hrc, List.mem_singleton] at hlt
          left; exact hlt
        · intro lt hlt
          dsimp only [TreeResTree.rootClause, chainIndStepClause] at hlt
          rcases List.mem_cons.mp hlt with rfl | hlt'
          · left; rfl
          · right; exact hlt'
      have hsz' : (chainIndTreePrefix n (k + 1) hk).size = 2 * (k + 1) + 1 := by
        dsimp only [chainIndTreePrefix, TreeResTree.size]
        rw [hsz]
        omega
      have hwid' : treeResWidth (chainIndTreePrefix n (k + 1) hk) ≤ 2 := by
        dsimp only [chainIndTreePrefix, treeResWidth]
        have hcw1 : clauseWidth [⟨vk1, true⟩] ≤ 2 :=
          le_trans (clauseWidth_le_length' _) (by simp [List.length_cons, List.length_nil])
        have hcw2 : clauseWidth (chainIndStepClause n k hk_lt) ≤ 2 :=
          le_trans (clauseWidth_le_length' _) (by simp [chainIndStepClause])
        exact max_le hcw1 (max_le hwid hcw2)
      exact ⟨hrc', hval', hsz', hwid'⟩

/-- Explicit linear-size (`2 * n + 3`), width-`2` `TreeResProof` of `chainIndCNF n`. -/
def chainIndTreeRefutation (n : Nat) : TreeResProof (chainIndCNF n) where
  tree := .resolve ⟨n, Nat.lt_succ_self n⟩ []
    (chainIndTreePrefix n n le_rfl) (.leaf (chainIndSinkClause n))
  valid := by
    obtain ⟨hrc, hval, _, _⟩ := chainIndTreePrefix_spec n n le_rfl
    have hsink : chainIndSinkClause n ∈ chainIndCNF n := by
      dsimp only [chainIndCNF]
      exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))
    dsimp only [TreeResTree.isValid]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
    refine ⟨⟨⟨⟨⟨hval, hsink⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [hrc]; simp
    · simp [TreeResTree.rootClause, chainIndSinkClause]
    · intro lt hlt; rw [hrc, List.mem_singleton] at hlt; left; exact hlt
    · intro lt hlt
      dsimp only [TreeResTree.rootClause, chainIndSinkClause] at hlt
      rw [List.mem_singleton] at hlt; left; exact hlt
  root_nil := rfl

/-- `chainIndCNF n` admits a `TreeResProof` of exact size `2 * n + 3` and width at most `2`. -/
theorem chainInd_treeRes_linear_size_width2 (n : Nat) :
    ∃ π : TreeResProof (chainIndCNF n), π.tree.size = 2 * n + 3 ∧ treeResWidth π.tree ≤ 2 := by
  obtain ⟨_, _, hsz, hwid⟩ := chainIndTreePrefix_spec n n le_rfl
  refine ⟨chainIndTreeRefutation n, ?_, ?_⟩
  · dsimp only [chainIndTreeRefutation, TreeResTree.size]
    rw [hsz]
    omega
  · dsimp only [chainIndTreeRefutation, treeResWidth]
    have hcw0 : clauseWidth ([] : Clause (n + 1)) ≤ 2 :=
      le_trans (clauseWidth_le_length' _) (by simp [List.length_nil])
    have hcw1 : clauseWidth (chainIndSinkClause n) ≤ 2 :=
      le_trans (clauseWidth_le_length' _) (by simp [chainIndSinkClause])
    exact max_le hcw0 (max_le hwid hcw1)

/-- `chainIndCNF n` admits a `DAGResProof` of size at most `2 * n + 3` and width at most `2`. -/
theorem chainInd_dagRes_linear_size_width2 (n : Nat) :
    ∃ π : DAGResProof (chainIndCNF n), π.size ≤ 2 * n + 3 ∧ π.width ≤ 2 := by
  obtain ⟨t, hsz, hwid⟩ := chainInd_treeRes_linear_size_width2 n
  obtain ⟨π, hpsz, hpw⟩ := treeRes_embeds_in_dagRes t
  exact ⟨π, by omega, by omega⟩

/-- Every `TreeResProof` embeds linearly into `DAGResProof`, giving `DAGRes ≤_p TreeRes`. -/
theorem dagRes_p_simulates_treeRes : PSimulates dagResSystem treeResSystem := by
  refine ⟨1, 1, fun {n} {cnf} t => ?_⟩
  obtain ⟨δ, hsz, _⟩ := treeRes_embeds_in_dagRes t
  refine ⟨δ, ?_⟩
  show δ.size ≤ 1 * (t.tree.size + cnfSize cnf + n + 2) ^ 1
  rw [Nat.one_mul, Nat.pow_one]
  omega

private theorem gtCNF_cnfSize_le (n : Nat) (hn : 2 ≤ n) :
    cnfSize (gtCNF n) ≤ 6 * n ^ 4 := by
  have hfm : ∀ {α β : Type} (l : List α) (f : α → List β) (B : Nat),
      (∀ x ∈ l, (f x).length ≤ B) → (l.flatMap f).length ≤ l.length * B := by
    intro α β l f B hf
    induction l with
    | nil => simp
    | cons a t ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons]
        have ha := hf a List.mem_cons_self
        have ht := ih fun x hx => hf x (List.mem_cons_of_mem _ hx)
        nlinarith
  have hasym_len : (gtAsymClauses n).length ≤ n * n := by
    have h1 := hfm (List.finRange n)
      (fun i => ((List.finRange n).filter (fun j => decide (j ≠ i))).map fun j => gtAsymClause n i j)
      n (fun i _ => by
        rw [List.length_map]
        exact (List.length_filter_le _ _).trans_eq (List.length_finRange))
    simpa [gtAsymClauses, List.length_finRange] using h1
  have htrans_len : (gtTransClauses n).length ≤ n * (n * n) := by
    have h1 := hfm (List.finRange n)
      (fun i => ((List.finRange n).filter (fun j => decide (j ≠ i))).flatMap fun j =>
        ((List.finRange n).filter (fun k => decide (k ≠ i) && decide (k ≠ j))).map fun k =>
          gtTransClause n i j k)
      (n * n) (fun i _ => by
        have h2 := hfm ((List.finRange n).filter (fun j => decide (j ≠ i)))
          (fun j => ((List.finRange n).filter (fun k => decide (k ≠ i) && decide (k ≠ j))).map
            fun k => gtTransClause n i j k)
          n (fun j _ => by
            rw [List.length_map]
            exact (List.length_filter_le _ _).trans_eq (List.length_finRange))
        have hfl : ((List.finRange n).filter (fun j => decide (j ≠ i))).length ≤ n :=
          (List.length_filter_le _ _).trans_eq (List.length_finRange)
        exact le_trans h2 (Nat.mul_le_mul_right n hfl))
    simpa [gtTransClauses, List.length_finRange] using h1
  have hnomax_len : (gtNoMaxClauses n).length = n := by
    simp [gtNoMaxClauses, List.length_map, List.length_finRange]
  have hlen : (gtCNF n).length ≤ 3 * n ^ 3 := by
    have hnn : n * n ≤ n ^ 3 := by
      have hpos : 0 < n := by omega
      calc n * n = n ^ 2 * 1 := by ring
        _ ≤ n ^ 2 * n := Nat.mul_le_mul_left _ (by omega)
        _ = n ^ 3 := by ring
    have hn1 : n ≤ n ^ 3 := by nlinarith
    have hnnn : n * (n * n) = n ^ 3 := by ring
    dsimp only [gtCNF]
    simp only [List.length_append]
    omega
  have hwid : ∀ c ∈ gtCNF n, c.length + 1 ≤ n + 2 := by
    intro c hc
    dsimp only [gtCNF] at hc
    rcases List.mem_append.mp hc with ha | hb
    · rcases List.mem_append.mp ha with ha1 | ha2
      · simp only [gtAsymClauses, List.mem_flatMap, List.mem_map] at ha1
        rcases ha1 with ⟨i, _, j, _, rfl⟩
        simp only [gtAsymClause, List.length_cons, List.length_nil]
        omega
      · simp only [gtTransClauses, List.mem_flatMap, List.mem_map] at ha2
        rcases ha2 with ⟨i, _, j, _, k, _, rfl⟩
        simp only [gtTransClause, List.length_cons, List.length_nil]
        omega
    · simp only [gtNoMaxClauses, List.mem_map] at hb
      rcases hb with ⟨i, _, rfl⟩
      have hfl : (gtNoMaxClause n i).length ≤ n := by
        dsimp only [gtNoMaxClause]
        rw [List.length_map]
        exact (List.length_filter_le _ _).trans_eq (List.length_finRange)
      omega
  have hsz := cnfSize_le (n + 2) (gtCNF n) hwid
  have hmul : (gtCNF n).length * (n + 2) ≤ (3 * n ^ 3) * (2 * n) :=
    Nat.mul_le_mul hlen (by omega)
  have h6 : (3 * n ^ 3) * (2 * n) = 6 * n ^ 4 := by ring
  omega

/-- `TreeRes` cannot `p`-simulate `DAGRes` (witnessed via `gtCNF` and `RegularRes`). -/
theorem treeRes_cannot_p_simulate_dagRes : ¬ PSimulates treeResSystem dagResSystem := by
  rintro ⟨c, k, hsim⟩
  obtain ⟨n, hn2, _, _, ⟨π_reg, hreg_sz⟩, htree_lb⟩ :=
    treeRes_strictly_p_dominated_by_regularRes.2 (c * 10 ^ k + 1) (2 * k)
  obtain ⟨δ, hδ_eq⟩ := regularRes_strictly_p_dominated_by_dagRes.1 π_reg
  have hδ_sz : δ.size ≤ 3 * n ^ 3 + n := hδ_eq ▸ hreg_sz
  obtain ⟨t, ht_sz⟩ := hsim δ
  have hcnf : cnfSize (gtCNF n) ≤ 6 * n ^ 4 := gtCNF_cnfSize_le n hn2
  have hn4 : n ^ 4 ≤ (3 * n ^ 3 + n + 1) ^ 2 := by
    have hsq : n ^ 4 = (n ^ 2) ^ 2 := by ring
    have hn23 : n ^ 2 ≤ 3 * n ^ 3 + n + 1 := by
      have h1 : n ^ 2 ≤ n ^ 3 := by nlinarith
      omega
    rw [hsq]
    exact Nat.pow_le_pow_left hn23 2
  have hn2' : n * n ≤ (3 * n ^ 3 + n + 1) ^ 2 := by
    have h1 : n * n ≤ n ^ 4 := by nlinarith
    exact le_trans h1 hn4
  have hbase : (dagResSystem.size δ + cnfSize (gtCNF n) + n * n + 2) ≤
      10 * (3 * n ^ 3 + n + 1) ^ 2 := by
    have hlin : δ.size + 2 ≤ (3 * n ^ 3 + n + 1) ^ 2 := by
      have h1 : 3 * n ^ 3 + n + 2 ≤ (3 * n ^ 3 + n + 1) ^ 2 := by nlinarith
      have h2 : dagResSystem.size δ = δ.size := rfl
      omega
    have h2 : dagResSystem.size δ = δ.size := rfl
    omega
  have ht_ub : t.tree.size ≤ (c * 10 ^ k) * (3 * n ^ 3 + n + 1) ^ (2 * k) := by
    have hpow : (dagResSystem.size δ + cnfSize (gtCNF n) + n * n + 2) ^ k ≤
        (10 * (3 * n ^ 3 + n + 1) ^ 2) ^ k := Nat.pow_le_pow_left hbase k
    have hmul : (10 * (3 * n ^ 3 + n + 1) ^ 2) ^ k =
        10 ^ k * (3 * n ^ 3 + n + 1) ^ (2 * k) := by
      rw [Nat.mul_pow, ← Nat.pow_mul]
    have h1 : t.tree.size ≤ c * (dagResSystem.size δ + cnfSize (gtCNF n) + n * n + 2) ^ k := ht_sz
    have h2 : c * (dagResSystem.size δ + cnfSize (gtCNF n) + n * n + 2) ^ k ≤
        c * (10 ^ k * (3 * n ^ 3 + n + 1) ^ (2 * k)) := by
      exact Nat.mul_le_mul_left c (hmul ▸ hpow)
    calc t.tree.size ≤ c * (10 ^ k * (3 * n ^ 3 + n + 1) ^ (2 * k)) := le_trans h1 h2
      _ = (c * 10 ^ k) * (3 * n ^ 3 + n + 1) ^ (2 * k) := by ring
  have hlb := htree_lb t
  have hpos : 0 < (3 * n ^ 3 + n + 1) ^ (2 * k) := Nat.pow_pos (by omega)
  have hlt : (c * 10 ^ k) * (3 * n ^ 3 + n + 1) ^ (2 * k) <
      (c * 10 ^ k + 1) * (3 * n ^ 3 + n + 1) ^ (2 * k) := by nlinarith
  omega

/-! ## Section 2: Unified Chain-Induction Static-vs-Dynamic Theorem -/

/-- **Buss–Pitassi (1998) Full Algebraic & Resolution Comparison on `chainIndCNF n`:**
Over every `[Field F]` and `n ≥ 1`, `chainIndCNF n` is width-`2`, size-`3 * n + 4` unsatisfiable
and simultaneously enjoys `O(1)` (`≤ 2`) degree/width and `O(n)` size refutations in dynamic
`PC_F`, `PCR_F`, `TreeRes`, and `DAGRes`, while forcing tight `Θ(log n)` degree in static
`AlgNS_F`. -/
theorem chainInd_static_vs_dynamic_summary (F : Type) [Field F] (n : Nat) (hn : 1 ≤ n) :
    (chainIndCNF n).Unsatisfiable ∧
    cnfWidth (chainIndCNF n) ≤ 2 ∧
    cnfSize (chainIndCNF n) = 3 * n + 4 ∧
    (∃ π : PCProof F ((chainIndCNF n).map (clausePoly F)), π.deg ≤ 2 ∧ π.size ≤ 10 * n + 5) ∧
    (∃ π : PCRProof F (chainIndCNF n), π.deg ≤ 2 ∧ π.size ≤ 11 * n + 9) ∧
    (∃ π : TreeResProof (chainIndCNF n), π.tree.size = 2 * n + 3 ∧ treeResWidth π.tree ≤ 2) ∧
    (∃ π : DAGResProof (chainIndCNF n), π.size ≤ 2 * n + 3 ∧ π.width ≤ 2) ∧
    (∃ π : AlgNSRefutation F ((chainIndCNF n).map (clausePoly F)),
      π.deg ≤ Nat.clog 2 n + 2 ∧ π.size ≤ 4 * n ^ 2 + 7) ∧
    (∀ π : AlgNSRefutation F ((chainIndCNF n).map (clausePoly F)),
      Nat.log 2 n + 1 ≤ π.deg) := by
  obtain ⟨hunsat, hwid, hsz, hpc, hpcr, hns_ub, hns_lb⟩ :=
    buss_pitassi_chainInd_tight_theta_log_separation F n hn
  exact ⟨hunsat, hwid, hsz, hpc, hpcr,
    chainInd_treeRes_linear_size_width2 n,
    chainInd_dagRes_linear_size_width2 n,
    hns_ub, hns_lb⟩

/-! ## Section 3: BCIP Exponential `AlgNS_F ⊊_p PC_F ≤_p PCR_F` Separation Summary -/

/-- **BCIP (2002) All-Field Strict Simulation Hierarchy (`AlgNS_F ⊊_p PC_F ≤_p PCR_F`):**
Over every `[Field F]`, dynamic `PC_F` and `PCR_F` strictly `p`-dominate static `AlgNS_F`,
witnessed by the width-`6` quadratic-size lifted pyramid pebbling family `pyrLiftCNF h`. -/
theorem bcip_static_vs_dynamic_algebraic_sep (F : Type) [Field F] :
    PSimulates (pcCNFSystem F) (algNSCNFSystem F) ∧
    PSimulates (pcrCNFSystem F) (pcCNFSystem F) ∧
    PSimulates (pcrCNFSystem F) (algNSCNFSystem F) ∧
    ¬ PSimulates (algNSCNFSystem F) (pcCNFSystem F) ∧
    ¬ PSimulates (algNSCNFSystem F) (pcrCNFSystem F) ∧
    (∀ (h : Nat) (hh : 1 ≤ h),
      (pyrLiftCNF h hh).Unsatisfiable ∧
      cnfWidth (pyrLiftCNF h hh) ≤ 6 ∧
      cnfSize (pyrLiftCNF h hh) ≤ 56 * (tri h + 1) ∧
      (∃ π : PCProof F ((pyrLiftCNF h hh).map (clausePoly F)),
        π.deg ≤ 6 ∧ π.size ≤ 23000 * tri h + 11000) ∧
      (∃ c k : Nat, ∀ h' (hh' : 1 ≤ h'),
        ∃ π : PCRProof F (pyrLiftCNF h' hh'),
          π.size ≤ c * ((23000 * tri h' + 11000) + 56 * (tri h' + 1) +
            (2 * tri h' + tri h') + 2) ^ k) ∧
      (∀ π : AlgNSRefutation F ((pyrLiftCNF h hh).map (clausePoly F)),
        h ≤ π.deg ∧ 2 ^ ((h - 3) / 3) ≤ π.size)) := by
  obtain ⟨h1, h2, h3, h4, h5, hw⟩ := algNS_strictly_p_dominated_by_pc_all_fields F
  refine ⟨h1, h2, h3, h4, h5, fun h hh => ?_⟩
  obtain ⟨hu, hw6, hsz, hpc, hns⟩ := hw h hh
  exact ⟨hu, hw6, hsz, hpc, pyrLiftCNF_pcr_poly_size F, hns⟩

/-- Explicit characteristic-`0` (`ℚ`) instantiation of the tight `Θ(log n)` `chainIndCNF`
degree separation and the exponential `AlgNS_ℚ ⊊_p PC_ℚ ≤_p PCR_ℚ` size separation. -/
theorem rational_static_vs_dynamic_algebraic_sep :
    (∀ n : Nat, 1 ≤ n →
      (∃ π : PCProof ℚ ((chainIndCNF n).map (clausePoly ℚ)), π.deg ≤ 2 ∧ π.size ≤ 10 * n + 5) ∧
      (∃ π : AlgNSRefutation ℚ ((chainIndCNF n).map (clausePoly ℚ)),
        π.deg ≤ Nat.clog 2 n + 2 ∧ π.size ≤ 4 * n ^ 2 + 7) ∧
      (∀ π : AlgNSRefutation ℚ ((chainIndCNF n).map (clausePoly ℚ)),
        Nat.log 2 n + 1 ≤ π.deg)) ∧
    (PSimulates (pcCNFSystem ℚ) (algNSCNFSystem ℚ) ∧
      ¬ PSimulates (algNSCNFSystem ℚ) (pcCNFSystem ℚ) ∧
      ¬ PSimulates (algNSCNFSystem ℚ) (pcrCNFSystem ℚ)) := by
  refine ⟨fun n hn => ?_, ?_⟩
  · exact ⟨chainInd_pc_deg2_linear_size ℚ n,
      buss_pitassi_chainInd_ns_log_degree_ub ℚ n,
      fun π => chainInd_ns_log_degree_lb_rat n hn π⟩
  · exact ⟨pc_p_simulates_algNS ℚ,
      algNS_cannot_p_simulate_pc ℚ,
      algNS_cannot_p_simulate_pcr ℚ⟩

/-! ## Section 4: Master Static-vs-Dynamic Algebraic & Resolution Phase-Transition Atlas -/

/-- **Master Static-vs-Dynamic Algebraic & Resolution Phase-Transition Atlas:**
Unifies the Buss–Pitassi (1998) `chainIndCNF` `Θ(log n)`-vs-`O(1)` degree separation, the BCIP
(2002) `AlgNS_F ⊊_p PC_F ≤_p PCR_F` all-field exponential size separation on `pyrLiftCNF`,
and the propositional tree-vs-DAG phase transitions (`TreeRes ⊊_p DAGRes`, `TreeCP ⊊_p DAGCP`,
`TreeResXor ⊊_p DAGResXor`, vs. `TreeFrege ≡_p DAGFrege`):
1. **Algebraic Static-vs-Dynamic (`∀ [Field F]`):**
   `AlgNS_F` strictly `p`-dominated by `PC_F ≤_p PCR_F`, witnessed exponentially in size by
   `pyrLiftCNF` (`2 ^ ((h - 3) / 3)` vs. `23000 * tri h + 11000` at degree `≤ 6`) and
   logarithmically in degree by `chainIndCNF` (`[Nat.log 2 n + 1, Nat.clog 2 n + 2]` vs. `≤ 2`).
2. **Propositional Tree-vs-DAG (`TreeResXorAndAtlas`):**
   `TreeRes ⊊_p DAGRes`, `TreeCP ⊊_p DAGCP`, `TreeResXor ⊊_p DAGResXor`, contrasting with the
   `TreeFrege ≡_p DAGFrege` collapse (`PSimulates treeFregeCNFSystem dagFregeCNFSystem`). -/
theorem master_static_vs_dynamic_algebraic_atlas :
    (∀ (F : Type) [Field F],
      PSimulates (pcCNFSystem F) (algNSCNFSystem F) ∧
      PSimulates (pcrCNFSystem F) (pcCNFSystem F) ∧
      PSimulates (pcrCNFSystem F) (algNSCNFSystem F) ∧
      ¬ PSimulates (algNSCNFSystem F) (pcCNFSystem F) ∧
      ¬ PSimulates (algNSCNFSystem F) (pcrCNFSystem F)) ∧
    (∀ (F : Type) [Field F] (n : Nat), 1 ≤ n →
      (∃ π : PCProof F ((chainIndCNF n).map (clausePoly F)), π.deg ≤ 2 ∧ π.size ≤ 10 * n + 5) ∧
      (∃ π : PCRProof F (chainIndCNF n), π.deg ≤ 2 ∧ π.size ≤ 11 * n + 9) ∧
      (∃ π : TreeResProof (chainIndCNF n), π.tree.size = 2 * n + 3 ∧ treeResWidth π.tree ≤ 2) ∧
      (∃ π : DAGResProof (chainIndCNF n), π.size ≤ 2 * n + 3 ∧ π.width ≤ 2) ∧
      (∃ π : AlgNSRefutation F ((chainIndCNF n).map (clausePoly F)),
        π.deg ≤ Nat.clog 2 n + 2 ∧ π.size ≤ 4 * n ^ 2 + 7) ∧
      (∀ π : AlgNSRefutation F ((chainIndCNF n).map (clausePoly F)),
        Nat.log 2 n + 1 ≤ π.deg)) ∧
    (∀ (F : Type) [Field F] (h : Nat) (hh : 1 ≤ h),
      (pyrLiftCNF h hh).Unsatisfiable ∧
      cnfWidth (pyrLiftCNF h hh) ≤ 6 ∧
      cnfSize (pyrLiftCNF h hh) ≤ 56 * (tri h + 1) ∧
      (∃ π : PCProof F ((pyrLiftCNF h hh).map (clausePoly F)),
        π.deg ≤ 6 ∧ π.size ≤ 23000 * tri h + 11000) ∧
      (∀ π : AlgNSRefutation F ((pyrLiftCNF h hh).map (clausePoly F)),
        h ≤ π.deg ∧ 2 ^ ((h - 3) / 3) ≤ π.size)) ∧
    ((PSimulates dagResSystem treeResSystem ∧
        ¬ PSimulates treeResSystem dagResSystem) ∧
      (PSimulates cuttingPlanesSystem treeCPSystem ∧
        ¬ PSimulates treeCPSystem cuttingPlanesSystem) ∧
      (PSimulates dagResXorSystem treeResXorSystem ∧
        ¬ PSimulates treeResXorSystem dagResXorSystem) ∧
      (PSimulates dagFregeCNFSystem treeFregeCNFSystem ∧
        PSimulates treeFregeCNFSystem dagFregeCNFSystem)) := by
  obtain ⟨_, _, hCP, _, hXor, hFrCNF, _⟩ := master_tree_vs_dag_phase_transition_atlas
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro F _
    obtain ⟨h1, h2, h3, h4, h5, _⟩ := algNS_strictly_p_dominated_by_pc_all_fields F
    exact ⟨h1, h2, h3, h4, h5⟩
  · intro F _ n hn
    obtain ⟨_, _, _, hpc, hpcr, htr, hdr, hns_ub, hns_lb⟩ :=
      chainInd_static_vs_dynamic_summary F n hn
    exact ⟨hpc, hpcr, htr, hdr, hns_ub, hns_lb⟩
  · intro F _ h hh
    exact (algNS_strictly_p_dominated_by_pc_all_fields F).2.2.2.2.2 h hh
  · exact ⟨⟨dagRes_p_simulates_treeRes, treeRes_cannot_p_simulate_dagRes⟩,
      hCP, ⟨hXor.1, hXor.2.1⟩, hFrCNF⟩

end PNP.StaticVsDynamicAlgebraicAtlas
