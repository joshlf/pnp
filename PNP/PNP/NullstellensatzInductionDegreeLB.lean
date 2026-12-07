/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.NullstellensatzInductionBoundsCore

/-!
# Tight Logarithmic Nullstellensatz Degree Lower Bound for Chain Induction

This module proves the matching `Ω(log n)` (`Nat.log 2 n + 1`) static Nullstellensatz (`AlgNS_F`)
degree lower bound for the `n`-step chain induction contradiction `chainIndCNF n` over every
nontrivial commutative ring `R` (in particular over every field `F`, including `ℚ` and every
finite field `GF(p)`), establishing the tight `Θ(log n)` vs. `O(1)` (`≤ 2`) degree separation
between static Nullstellensatz and dynamic Polynomial Calculus (`Buss–Pitassi 1998`).

1. **Reversible 1D-Chain Pebbling (`ValidHStep`, `ReachH`, `reversiblePebble_bound`):**
   Models reversible black pebbling on `{1, …, n}` with capacity `q`, where vertex `1` may be
   placed or removed unconditionally and vertex `i + 1` (`1 ≤ i`) may be placed or removed
   whenever `i` carries a pebble. A self-contained `q → q + 1` interval-splitting induction proves
   that `ReachH q T` never reaches any element `≥ 2 ^ q`.
2. **Characteristic-Free Chain-Induction Design (`chainIndDesign`, `chainInd_ns_log_degree_lb`):**
   Assigns weight `1` to monomial `μ` when `ReachH d ((μ.support.image Fin.val).erase 0)` holds and
   `0` otherwise. This linear functional automatically annihilates all Boolean axioms
   `P * (X i ^ 2 - X i)`, the source axiom `P * (1 - X 0)`, the sink axiom `P * X n` whenever
   `2 ^ d ≤ n`, and every step axiom `P * (X i * (1 - X (i + 1)))` whenever `polyDeg P + 2 ≤ d`.
   Taking `d = Nat.log 2 n` yields `Nat.log 2 n + 1 ≤ π.deg` for all `n ≥ 1` (and
   `Nat.log 2 (n + 1) ≤ π.deg` for all `n : Nat`) over every `[CommRing R] [Nontrivial R]`.
3. **Tight Separation Theorem (`buss_pitassi_chainInd_tight_theta_log_separation`):**
   Combines `PNP.NullstellensatzInductionBoundsCore` (`PC_F` and `PCR_F` in degree `≤ 2` and linear
   size; `AlgNS_F` in degree `≤ Nat.clog 2 n + 2` and quadratic size) with the matching
   `Nat.log 2 n + 1 ≤ π.deg` lower bound over every `[Field F]`.
-/

namespace PNP.NullstellensatzInductionDegreeLB

open scoped BigOperators
open Classical in
attribute [local instance] Classical.propDecidable

open PNP.PigeonholeTreeResolution
open PNP.FiniteSearch
open PNP.BussFregePHP
open PNP.DAGResolutionWidthSize
open PNP.AlgebraicProofCore
open PNP.AlgebraicProofSimulations
open PNP.NullstellensatzInductionBoundsCore

/-! ## Section 1: Reversible 1D-Chain Pebbling and the `2^q` Reachability Bound -/

/-- One symmetric reversible pebbling transition on positive indices with capacity at most `q`:
place or remove `1` unconditionally, or place/remove `i + 1` (`1 ≤ i`) while `i` is pebbled. -/
def ValidHStep (q : Nat) (A B : Finset Nat) : Prop :=
  A.card ≤ q ∧ B.card ≤ q ∧
    ((B = insert 1 A ∨ A = insert 1 B) ∨
      ∃ i : Nat, 1 ≤ i ∧ ((i ∈ A ∧ B = insert (i + 1) A) ∨ (i ∈ B ∧ A = insert (i + 1) B)))

/-- Symmetry of `ValidHStep`. -/
theorem validHStep_symm {q : Nat} {A B : Finset Nat} (h : ValidHStep q A B) :
    ValidHStep q B A := by
  rcases h with ⟨hA, hB, (h1 | h1) | ⟨i, hi, (hs | hs)⟩⟩
  · exact ⟨hB, hA, Or.inl (Or.inr h1)⟩
  · exact ⟨hB, hA, Or.inl (Or.inl h1)⟩
  · exact ⟨hB, hA, Or.inr ⟨i, hi, Or.inr hs⟩⟩
  · exact ⟨hB, hA, Or.inr ⟨i, hi, Or.inl hs⟩⟩

/-- Reflexive-transitive closure of `ValidHStep q` starting from the empty configuration `∅`. -/
inductive ReachH (q : Nat) : Finset Nat → Prop where
  | empty : ReachH q ∅
  | step {A B : Finset Nat} : ReachH q A → ValidHStep q A B → ReachH q B

/-- Any `ValidHStep q` step preserves reachability in both directions. -/
theorem reachH_iff_of_step {q : Nat} {A B : Finset Nat} (h : ValidHStep q A B) :
    ReachH q A ↔ ReachH q B :=
  ⟨fun hA => ReachH.step hA h, fun hB => ReachH.step hB (validHStep_symm h)⟩

/-- Every reachable configuration under `ReachH q` has cardinality at most `q`. -/
theorem reachH_card_le {q : Nat} {T : Finset Nat} (h : ReachH q T) : T.card ≤ q := by
  cases h with
  | empty => exact Nat.zero_le q
  | step _ hs => exact hs.2.1

/-- Every element in a `ReachH q`-reachable set is positive (`≥ 1`). -/
theorem reachH_pos {q : Nat} {T : Finset Nat} (h : ReachH q T) : ∀ x ∈ T, 1 ≤ x := by
  induction h with
  | empty => intro x hx; simp at hx
  | @step A B _ hs ih =>
      intro x hx
      rcases hs.2.2 with (rfl | rfl) | ⟨i, hi, (⟨_, rfl⟩ | ⟨_, rfl⟩)⟩
      · rcases Finset.mem_insert.mp hx with rfl | hmem
        · exact le_rfl
        · exact ih x hmem
      · exact ih x (Finset.mem_insert_of_mem hx)
      · rcases Finset.mem_insert.mp hx with rfl | hmem
        · omega
        · exact ih x hmem
      · exact ih x (Finset.mem_insert_of_mem hx)

private theorem reachH_to_seq {q : Nat} {T : Finset Nat} (h : ReachH q T) :
    ∃ (seq : List (Finset Nat)) (hne : 0 < seq.length),
      seq[0]'hne = ∅ ∧
      seq[seq.length - 1]'(Nat.sub_lt hne Nat.zero_lt_one) = T ∧
      ∀ (j : Nat) (hj : j + 1 < seq.length),
        ValidHStep q (seq[j]'(Nat.lt_of_succ_lt hj)) (seq[j + 1]'hj) := by
  induction h with
  | empty =>
      refine ⟨[∅], by decide, rfl, rfl, fun j hj => by simp at hj⟩
  | @step A B _ hs ih =>
      rcases ih with ⟨seq, hlen, hstart, hend, hsteps⟩
      refine ⟨seq ++ [B], by simp, ?_, ?_, ?_⟩
      · rw [List.getElem_append_left hlen]; exact hstart
      · simp
      · intro j hj
        simp only [List.length_append, List.length_cons, List.length_nil] at hj
        by_cases hlt : j + 1 < seq.length
        · have hj1 : j < seq.length := Nat.lt_of_succ_lt hlt
          rw [List.getElem_append_left hj1, List.getElem_append_left hlt]
          exact hsteps j hlt
        · have hj_eq : j = seq.length - 1 := by omega
          have hjl : j < seq.length := by omega
          rw [List.getElem_append_left hjl, List.getElem_append_right (by omega)]
          have hsub : j + 1 - seq.length = 0 := by omega
          simp only [hsub, List.getElem_cons_zero]
          simpa [hj_eq, hend] using hs

private theorem exists_last_pred {P : Nat → Prop} [DecidablePred P] :
    ∀ k : Nat, P 0 → ¬ P k → ∃ t < k, P t ∧ ∀ j : Nat, t < j → j ≤ k → ¬ P j
  | 0, h0, hk => absurd h0 hk
  | k + 1, h0, hk => by
      by_cases hpk : P k
      · refine ⟨k, Nat.lt_succ_self k, hpk, fun j h1 h2 => ?_⟩
        have hjk : j = k + 1 := by omega
        subst hjk; exact hk
      · obtain ⟨t, hlt, hpt, hmax⟩ := exists_last_pred k h0 hpk
        refine ⟨t, Nat.lt_trans hlt (Nat.lt_succ_self k), hpt, fun j h1 h2 => ?_⟩
        by_cases hjk : j ≤ k
        · exact hmax j h1 hjk
        · have hj_eq : j = k + 1 := by omega
          subst hj_eq; exact hk

private theorem card_filter_le_pred {S : Finset Nat} {P : Nat → Prop} [DecidablePred P]
    {q : Nat} (hcard : S.card ≤ q + 1) (hwit : ∃ y ∈ S, ¬ P y) :
    (S.filter P).card ≤ q := by
  rcases hwit with ⟨y, hyS, hny⟩
  have hsub : S.filter P ⊆ S.erase y := by
    intro z hz
    rcases Finset.mem_filter.mp hz with ⟨hzS, hPz⟩
    exact Finset.mem_erase.mpr ⟨fun hzy => hny (hzy ▸ hPz), hzS⟩
  have herase : (S.erase y).card = S.card - 1 := Finset.card_erase_of_mem hyS
  exact le_trans (Finset.card_le_card hsub) (by omega)

private theorem validHStep_filter_le {q m : Nat} {A B : Finset Nat}
    (h1m : 1 ≤ m) (hA : (A.filter (· ≤ m)).card ≤ q) (hB : (B.filter (· ≤ m)).card ≤ q)
    (hs : ValidHStep (q + 1) A B) :
    A.filter (· ≤ m) = B.filter (· ≤ m) ∨ ValidHStep q (A.filter (· ≤ m)) (B.filter (· ≤ m)) := by
  have filt_ins_le : ∀ (S : Finset Nat) (x : Nat),
      x ≤ m → (insert x S).filter (· ≤ m) = insert x (S.filter (· ≤ m)) := by
    intro S x hx
    ext z; simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hz, hzm⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hz, hzm⟩
    · rintro (rfl | ⟨hz, hzm⟩)
      · exact ⟨Or.inl rfl, hx⟩
      · exact ⟨Or.inr hz, hzm⟩
  have filt_ins_gt : ∀ (S : Finset Nat) (x : Nat),
      m < x → (insert x S).filter (· ≤ m) = S.filter (· ≤ m) := by
    intro S x hx
    ext z; simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hz, hzm⟩
      · omega
      · exact ⟨hz, hzm⟩
    · rintro ⟨hz, hzm⟩; exact ⟨Or.inr hz, hzm⟩
  rcases hs.2.2 with (rfl | rfl) | ⟨i, hi, (⟨hiA, rfl⟩ | ⟨hiB, rfl⟩)⟩
  · right; refine ⟨hA, hB, Or.inl (Or.inl (filt_ins_le A 1 h1m))⟩
  · right; refine ⟨hA, hB, Or.inl (Or.inr (filt_ins_le B 1 h1m))⟩
  · by_cases him : i + 1 ≤ m
    · right
      have hi_mem : i ∈ A.filter (· ≤ m) := Finset.mem_filter.mpr ⟨hiA, by omega⟩
      exact ⟨hA, hB, Or.inr ⟨i, hi, Or.inl ⟨hi_mem, filt_ins_le A (i + 1) him⟩⟩⟩
    · left; exact (filt_ins_gt A (i + 1) (Nat.lt_of_not_le him)).symm
  · by_cases him : i + 1 ≤ m
    · right
      have hi_mem : i ∈ B.filter (· ≤ m) := Finset.mem_filter.mpr ⟨hiB, by omega⟩
      exact ⟨hA, hB, Or.inr ⟨i, hi, Or.inr ⟨hi_mem, filt_ins_le B (i + 1) him⟩⟩⟩
    · left; exact filt_ins_gt B (i + 1) (Nat.lt_of_not_le him)

private theorem validHStep_shift_gt {q m : Nat} {A B : Finset Nat}
    (h1m : 1 ≤ m)
    (hA : ((A.filter (m < ·)).image (· - m)).card ≤ q)
    (hB : ((B.filter (m < ·)).image (· - m)).card ≤ q)
    (hs : ValidHStep (q + 1) A B) :
    (A.filter (m < ·)).image (· - m) = (B.filter (m < ·)).image (· - m) ∨
      ValidHStep q ((A.filter (m < ·)).image (· - m)) ((B.filter (m < ·)).image (· - m)) := by
  let g (S : Finset Nat) : Finset Nat := (S.filter (m < ·)).image (· - m)
  have g_ins_le : ∀ (S : Finset Nat) (x : Nat), x ≤ m → g (insert x S) = g S := by
    intro S x hx
    dsimp only [g]; congr 1
    ext z; simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hz, hmz⟩
      · omega
      · exact ⟨hz, hmz⟩
    · rintro ⟨hz, hmz⟩; exact ⟨Or.inr hz, hmz⟩
  have g_ins_gt : ∀ (S : Finset Nat) (x : Nat), m < x → g (insert x S) = insert (x - m) (g S) := by
    intro S x hx
    dsimp only [g]
    have hfilt : (insert x S).filter (m < ·) = insert x (S.filter (m < ·)) := by
      ext z; simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hz, hmz⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hz, hmz⟩
      · rintro (rfl | ⟨hz, hmz⟩)
        · exact ⟨Or.inl rfl, hx⟩
        · exact ⟨Or.inr hz, hmz⟩
    rw [hfilt, Finset.image_insert]
  change g A = g B ∨ ValidHStep q (g A) (g B)
  rcases hs.2.2 with (rfl | rfl) | ⟨i, hi, (⟨hiA, rfl⟩ | ⟨hiB, rfl⟩)⟩
  · left; exact (g_ins_le A 1 h1m).symm
  · left; exact g_ins_le B 1 h1m
  · by_cases him : i + 1 ≤ m
    · left; exact (g_ins_le A (i + 1) him).symm
    · have hm_lt : m < i + 1 := Nat.lt_of_not_le him
      by_cases heq : i = m
      · subst i
        have hsub : m + 1 - m = 1 := by omega
        right; refine ⟨hA, hB, Or.inl (Or.inl ?_)⟩
        rw [g_ins_gt A (m + 1) hm_lt, hsub]
      · have hmi : m < i := by omega
        have hge : 1 ≤ i - m := by omega
        have hmem : i - m ∈ g A := Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨hiA, hmi⟩, rfl⟩
        have heq_sub : i + 1 - m = (i - m) + 1 := by omega
        right; refine ⟨hA, hB, Or.inr ⟨i - m, hge, Or.inl ⟨hmem, ?_⟩⟩⟩
        rw [g_ins_gt A (i + 1) hm_lt, heq_sub]
  · by_cases him : i + 1 ≤ m
    · left; exact g_ins_le B (i + 1) him
    · have hm_lt : m < i + 1 := Nat.lt_of_not_le him
      by_cases heq : i = m
      · subst i
        have hsub : m + 1 - m = 1 := by omega
        right; refine ⟨hA, hB, Or.inl (Or.inr ?_)⟩
        rw [g_ins_gt B (m + 1) hm_lt, hsub]
      · have hmi : m < i := by omega
        have hge : 1 ≤ i - m := by omega
        have hmem : i - m ∈ g B := Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨hiB, hmi⟩, rfl⟩
        have heq_sub : i + 1 - m = (i - m) + 1 := by omega
        right; refine ⟨hA, hB, Or.inr ⟨i - m, hge, Or.inr ⟨hmem, ?_⟩⟩⟩
        rw [g_ins_gt B (i + 1) hm_lt, heq_sub]

/-- **Reversible 1D-Chain Pebbling Height Bound (`reversiblePebble_bound`):**
Every configuration reachable from `∅` via `ValidHStep q` (`ReachH q T`) contains only indices
strictly smaller than `2 ^ q`. -/
theorem reversiblePebble_bound :
    ∀ (q : Nat) (T : Finset Nat), ReachH q T → ∀ x ∈ T, x < 2 ^ q := by
  intro q
  induction q with
  | zero =>
      intro T hT x hx
      have hcard := reachH_card_le hT
      have hzero : T = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      subst hzero; simp at hx
  | succ q ih =>
      intro T hT x hx
      by_contra hnot
      have hxge : 2 ^ (q + 1) ≤ x := Nat.le_of_not_lt hnot
      let m : Nat := 2 ^ q
      have h1m : 1 ≤ m := Nat.one_le_pow q 2 (by decide)
      have hm_lt_x : m < x := by
        have hpow : 2 ^ (q + 1) = 2 * m := by rw [Nat.pow_succ']
        omega
      obtain ⟨seq, hlen, hstart, hend, hsteps⟩ := reachH_to_seq hT
      let cfg (k : Nat) : Finset Nat := if hk : k < seq.length then seq[k]'hk else ∅
      have hcfg0 : cfg 0 = ∅ := by simp [cfg, hlen, hstart]
      have hcfglast : cfg (seq.length - 1) = T := by
        have hl : seq.length - 1 < seq.length := Nat.sub_lt hlen Nat.zero_lt_one
        simp [cfg, hl, hend]
      have hcfg_card : ∀ k : Nat, (cfg k).card ≤ q + 1 := by
        intro k
        dsimp only [cfg]
        split_ifs with hk
        · by_cases hk0 : k = 0
          · subst hk0; simp [hstart]
          · have hk1 : (k - 1) + 1 < seq.length := by omega
            have hs := hsteps (k - 1) hk1
            have hkeq : k - 1 + 1 = k := by omega
            simpa [hkeq] using hs.2.1
        · simp
      have hcfg_step : ∀ k : Nat, k + 1 < seq.length → ValidHStep (q + 1) (cfg k) (cfg (k + 1)) := by
        intro k hk
        have hk0 : k < seq.length := Nat.lt_of_succ_lt hk
        simp only [cfg, hk0, hk, ↓reduceDIte]
        exact hsteps k hk
      let P (k : Nat) : Prop := ∀ z ∈ cfg k, z ≤ m
      have hP0 : P 0 := by intro z hz; rw [hcfg0] at hz; simp at hz
      have hPlast : ¬ P (seq.length - 1) := fun h => by
        have hx' : x ∈ cfg (seq.length - 1) := by rw [hcfglast]; exact hx
        have hle := h x hx'
        omega
      obtain ⟨t0, ht0_lt, ht0_P, ht0_max⟩ := exists_last_pred (seq.length - 1) hP0 hPlast
      have ht0_succ_lt : t0 + 1 < seq.length := by omega
      have ht0_notP : ¬ P (t0 + 1) := ht0_max (t0 + 1) (Nat.lt_succ_self t0) (by omega)
      have hstep0 := hcfg_step t0 ht0_succ_lt
      have hm_in_t0 : m ∈ cfg t0 ∧ (cfg t0).card ≤ q := by
        have hy : ∃ y ∈ cfg (t0 + 1), m < y := by
          by_contra hnone
          apply ht0_notP
          intro z hz
          by_contra hgt
          exact hnone ⟨z, hz, Nat.lt_of_not_le hgt⟩
        rcases hy with ⟨y, hy_mem, hy_gt⟩
        rcases hstep0.2.2 with (heq | heq) | ⟨i, hi, (⟨hiA, heq⟩ | ⟨hiB, heq⟩)⟩
        · rw [heq] at hy_mem
          rcases Finset.mem_insert.mp hy_mem with rfl | hmem
          · omega
          · exact absurd (ht0_P y hmem) (by omega)
        · have hyA : y ∈ cfg t0 := by rw [heq]; exact Finset.mem_insert_of_mem hy_mem
          exact absurd (ht0_P y hyA) (by omega)
        · have hnotA : y ∉ cfg t0 := fun hmem => absurd (ht0_P y hmem) (by omega)
          rw [heq] at hy_mem
          rcases Finset.mem_insert.mp hy_mem with rfl | hmem
          · have him_le : i ≤ m := ht0_P i hiA
            have hi_eq : i = m := by omega
            subst hi_eq
            have hnotm : m + 1 ∉ cfg t0 := fun hmem => absurd (ht0_P (m + 1) hmem) (by omega)
            have hcard_eq : (cfg (t0 + 1)).card = (cfg t0).card + 1 := by
              rw [heq]; exact Finset.card_insert_of_notMem hnotm
            have hBcard : (cfg (t0 + 1)).card ≤ q + 1 := hstep0.2.1
            exact ⟨hiA, by omega⟩
          · exact absurd hmem hnotA
        · have hyA : y ∈ cfg t0 := by rw [heq]; exact Finset.mem_insert_of_mem hy_mem
          exact absurd (ht0_P y hyA) (by omega)
      by_cases hdrop : ∃ t, t0 < t ∧ t < seq.length ∧ (cfg t).filter (· ≤ m) = ∅
      · rcases hdrop with ⟨t, ht1, ht2, hempty⟩
        let f (S : Finset Nat) : Finset Nat := S.filter (· ≤ m)
        have hstep_rev : ∀ j : Nat, j ≤ t - t0 → ReachH q (f (cfg (t - j))) := by
          intro j
          induction j with
          | zero =>
              intro _
              simp only [Nat.sub_zero, f, hempty]
              exact ReachH.empty
          | succ j ihj =>
              intro hj
              have hjp : j ≤ t - t0 := by omega
              have hreach_prev := ihj hjp
              set idx := t - (j + 1)
              have hidx_succ : idx + 1 = t - j := by omega
              have hidx_lt : idx + 1 < seq.length := by omega
              have hvs := hcfg_step idx hidx_lt
              have hfa_card : (f (cfg idx)).card ≤ q := by
                by_cases hidx0 : idx = t0
                · rw [hidx0]
                  have hfeq : f (cfg t0) = cfg t0 :=
                    Finset.filter_true_of_mem (fun z hz => ht0_P z hz)
                  rw [hfeq]; exact hm_in_t0.2
                · have hgt : t0 < idx := by omega
                  have hnot : ¬ P idx := ht0_max idx hgt (by omega)
                  have hwit : ∃ y ∈ cfg idx, ¬ (y ≤ m) := by
                    by_contra hnone
                    apply hnot; intro z hz
                    by_contra hzgt; exact hnone ⟨z, hz, hzgt⟩
                  exact card_filter_le_pred (hcfg_card idx) hwit
              have hfb_card : (f (cfg (idx + 1))).card ≤ q := by
                have hgt : t0 < idx + 1 := by omega
                have hnot : ¬ P (idx + 1) := ht0_max (idx + 1) hgt (by omega)
                have hwit : ∃ y ∈ cfg (idx + 1), ¬ (y ≤ m) := by
                  by_contra hnone
                  apply hnot; intro z hz
                  by_contra hzgt; exact hnone ⟨z, hz, hzgt⟩
                exact card_filter_le_pred (hcfg_card (idx + 1)) hwit
              have hfstep := validHStep_filter_le h1m hfa_card hfb_card hvs
              rw [hidx_succ] at hfstep
              rcases hfstep with heq | hstepq
              · dsimp only [f] at *; rw [heq]; exact hreach_prev
              · exact (reachH_iff_of_step hstepq).mpr hreach_prev
        have hreach_t0 := hstep_rev (t - t0) le_rfl
        have hsub0 : t - (t - t0) = t0 := by omega
        have hfeq : f (cfg t0) = cfg t0 :=
          Finset.filter_true_of_mem (fun z hz => ht0_P z hz)
        rw [hsub0, hfeq] at hreach_t0
        have hm_lt := ih (cfg t0) hreach_t0 m hm_in_t0.1
        omega
      · have hstay : ∀ t, t0 < t → t < seq.length → ∃ y ∈ cfg t, y ≤ m := by
          intro t ht1 ht2
          by_contra hnone
          apply hdrop
          refine ⟨t, ht1, ht2, Finset.filter_eq_empty_iff.mpr fun z hz hzm => hnone ⟨z, hz, hzm⟩⟩
        let g (S : Finset Nat) : Finset Nat := (S.filter (m < ·)).image (· - m)
        have hg_card : ∀ t, t0 ≤ t → t < seq.length → (g (cfg t)).card ≤ q := by
          intro t ht1 ht2
          rcases Nat.eq_or_lt_of_le ht1 with rfl | hgt
          · have hem : (cfg t0).filter (m < ·) = ∅ :=
              Finset.filter_eq_empty_iff.mpr fun z hz => Nat.not_lt.mpr (ht0_P z hz)
            simp [g, hem]
          · obtain ⟨y, hy_mem, hy_le⟩ := hstay t hgt ht2
            have hfc := card_filter_le_pred (P := fun z => m < z) (hcfg_card t)
              ⟨y, hy_mem, Nat.not_lt.mpr hy_le⟩
            exact le_trans Finset.card_image_le hfc
        have hstep_fwd : ∀ j : Nat, j ≤ seq.length - 1 - t0 → ReachH q (g (cfg (t0 + j))) := by
          intro j
          induction j with
          | zero =>
              intro _
              have hem : (cfg t0).filter (m < ·) = ∅ :=
                Finset.filter_eq_empty_iff.mpr fun z hz => Nat.not_lt.mpr (ht0_P z hz)
              simp only [Nat.add_zero, g, hem, Finset.image_empty]
              exact ReachH.empty
          | succ j ihj =>
              intro hj
              have hjp : j ≤ seq.length - 1 - t0 := by omega
              have hreach_prev := ihj hjp
              have hlt_s : t0 + j + 1 < seq.length := by omega
              have hvs := hcfg_step (t0 + j) hlt_s
              have ha := hg_card (t0 + j) (by omega) (Nat.lt_of_succ_lt hlt_s)
              have hb := hg_card (t0 + j + 1) (by omega) hlt_s
              have hgstep := validHStep_shift_gt h1m ha hb hvs
              rcases hgstep with heq | hstepq
              · dsimp only [g] at *
                rw [show t0 + (j + 1) = t0 + j + 1 by omega, ← heq]
                exact hreach_prev
              · exact ReachH.step hreach_prev hstepq
        have hreach_end := hstep_fwd (seq.length - 1 - t0) le_rfl
        have hadd : t0 + (seq.length - 1 - t0) = seq.length - 1 := by omega
        rw [hadd, hcfglast] at hreach_end
        have hmem_gt : x - m ∈ g T :=
          Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hm_lt_x⟩, rfl⟩
        have hlt_q := ih (g T) hreach_end (x - m) hmem_gt
        have hpow_le : 2 ^ q ≤ x - m := by
          have hpow : 2 ^ (q + 1) = 2 * 2 ^ q := by rw [Nat.pow_succ']
          dsimp only [m] at *; omega
        omega

/-! ## Section 2: Characteristic-Free `chainInd` Nullstellensatz Design and `Ω(log n)` Lower Bound -/

/-- Monomial weight for the `chainIndCNF` Nullstellensatz design: `1` if the positive support
indices of `μ` are reversibly pebbleable within `d` pebbles, and `0` otherwise. -/
noncomputable def chainIndWeight (R : Type) [CommRing R] {n : Nat} (d : Nat)
    (S : Finset (Fin (n + 1))) : R :=
  if ReachH d ((S.image Fin.val).erase 0) then 1 else 0

/-- `R`-linear evaluation functional `chainIndDesignEval R n d` mapping each polynomial `P` to
`∑ μ ∈ P.support, P.coeff μ * chainIndWeight R d μ.support`. -/
noncomputable def chainIndDesignEval (R : Type) [CommRing R] (n d : Nat) :
    MvPolynomial (Fin (n + 1)) R →ₗ[R] R where
  toFun p := ∑ μ ∈ p.support, p.coeff μ * chainIndWeight R d μ.support
  map_add' p q := by
    let U := p.support ∪ q.support
    have hsubp : p.support ⊆ U := Finset.subset_union_left
    have hsubq : q.support ⊆ U := Finset.subset_union_right
    have hsubpq : (p + q).support ⊆ U :=
      Finset.Subset.trans MvPolynomial.support_add (Finset.union_subset hsubp hsubq)
    have hp : (∑ μ ∈ p.support, p.coeff μ * chainIndWeight R d μ.support) =
        ∑ μ ∈ U, p.coeff μ * chainIndWeight R d μ.support := by
      refine Finset.sum_subset hsubp fun μ _ hnot => ?_
      rw [MvPolynomial.notMem_support_iff.mp hnot, zero_mul]
    have hq : (∑ μ ∈ q.support, q.coeff μ * chainIndWeight R d μ.support) =
        ∑ μ ∈ U, q.coeff μ * chainIndWeight R d μ.support := by
      refine Finset.sum_subset hsubq fun μ _ hnot => ?_
      rw [MvPolynomial.notMem_support_iff.mp hnot, zero_mul]
    have hpq : (∑ μ ∈ (p + q).support, (p + q).coeff μ * chainIndWeight R d μ.support) =
        ∑ μ ∈ U, (p + q).coeff μ * chainIndWeight R d μ.support := by
      refine Finset.sum_subset hsubpq fun μ _ hnot => ?_
      rw [MvPolynomial.notMem_support_iff.mp hnot, zero_mul]
    rw [hpq, hp, hq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [← MvPolynomial.lcoeff_apply, map_add, MvPolynomial.lcoeff_apply,
      MvPolynomial.lcoeff_apply, add_mul]
  map_smul' a p := by
    have hsub : (a • p).support ⊆ p.support := MvPolynomial.support_smul
    have hap : (∑ μ ∈ (a • p).support, (a • p).coeff μ * chainIndWeight R d μ.support) =
        ∑ μ ∈ p.support, (a • p).coeff μ * chainIndWeight R d μ.support := by
      refine Finset.sum_subset hsub fun μ _ hnot => ?_
      rw [MvPolynomial.notMem_support_iff.mp hnot, zero_mul]
    rw [hap, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_assoc]

private theorem chainIndDesignEval_monomial (R : Type) [CommRing R] (n d : Nat)
    (m : Fin (n + 1) →₀ Nat) :
    chainIndDesignEval R n d (MvPolynomial.monomial m (1 : R)) = chainIndWeight R d m.support := by
  dsimp only [chainIndDesignEval, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases h10 : (1 : R) = 0
  · have hzero : MvPolynomial.monomial m (1 : R) = 0 := by rw [h10, MvPolynomial.monomial_zero]
    rw [hzero, MvPolynomial.support_zero, Finset.sum_empty]
    dsimp only [chainIndWeight]
    split_ifs
    · exact h10.symm
    · rfl
  · rw [MvPolynomial.support_monomial, ite_eq_right_iff.mpr (fun h => absurd h h10),
      Finset.sum_singleton, MvPolynomial.coeff_monomial,
      ite_eq_left_iff.mpr (fun h => absurd rfl h), one_mul]

private theorem chainIndDesignEval_one (R : Type) [CommRing R] (n d : Nat) :
    chainIndDesignEval R n d 1 = 1 := by
  have hone : (1 : MvPolynomial (Fin (n + 1)) R) = MvPolynomial.monomial 0 (1 : R) := by
    rw [← MvPolynomial.C_1, MvPolynomial.C_apply]
  rw [hone, chainIndDesignEval_monomial]
  dsimp only [chainIndWeight]
  have hem : ((0 : Fin (n + 1) →₀ Nat).support.image Fin.val).erase 0 = ∅ := by simp
  rw [hem]
  exact ite_eq_left_iff.mpr fun h => absurd ReachH.empty h

private theorem support_add_two_single_eq {k : Nat} (m : Fin k →₀ Nat) (i : Fin k) :
    (m + 2 • Finsupp.single i 1).support = (m + Finsupp.single i 1).support := by
  ext v
  simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply,
    smul_eq_mul]
  by_cases hvi : i = v
  · subst hvi; simp only [↓reduceIte]; omega
  · simp [hvi]

private theorem chainIndDesignEval_bool_mul (R : Type) [CommRing R] (n d : Nat)
    (P : MvPolynomial (Fin (n + 1)) R) (i : Fin (n + 1)) :
    chainIndDesignEval R n d (P * (MvPolynomial.X i ^ 2 - MvPolynomial.X i)) = 0 := by
  have hmono : ∀ m : Fin (n + 1) →₀ Nat,
      chainIndDesignEval R n d
        (MvPolynomial.monomial m (1 : R) * (MvPolynomial.X i ^ 2 - MvPolynomial.X i)) = 0 := by
    intro m
    have hX2 : (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) R) ^ 2 =
        MvPolynomial.monomial (2 • Finsupp.single i 1) 1 := by
      rw [MvPolynomial.X_pow_eq_monomial, Finsupp.smul_single, smul_eq_mul, mul_one]
    have hX1 : (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) R) =
        MvPolynomial.monomial (Finsupp.single i 1) 1 := by rw [MvPolynomial.X]
    rw [mul_sub, hX2, hX1, MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial,
      mul_one, map_sub, chainIndDesignEval_monomial, chainIndDesignEval_monomial,
      support_add_two_single_eq, sub_self]
  nth_rw 1 [MvPolynomial.as_sum P]
  rw [Finset.sum_mul, map_sum]
  refine Finset.sum_eq_zero fun m _ => ?_
  have hsc : MvPolynomial.monomial m (P.coeff m) = P.coeff m • MvPolynomial.monomial m (1 : R) := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hsc, smul_mul_assoc, map_smul, hmono m, smul_zero]

private theorem erase_zero_image_add_single_zero {n : Nat} (m : Fin (n + 1) →₀ Nat) :
    let v0 : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩
    (((m + Finsupp.single v0 1).support.image Fin.val).erase 0) =
      ((m.support.image Fin.val).erase 0) := by
  intro v0
  ext k
  simp only [Finset.mem_erase, Finset.mem_image, Finsupp.mem_support_iff, ne_eq]
  constructor
  · rintro ⟨hk0, v, hv, rfl⟩
    have hv0 : v0 ≠ v := fun heq => hk0 (by rw [← heq])
    rw [Finsupp.add_apply, Finsupp.single_apply,
      ite_eq_right_iff.mpr (fun h => absurd h hv0), Nat.add_zero] at hv
    exact ⟨hk0, v, hv, rfl⟩
  · rintro ⟨hk0, v, hv, rfl⟩
    refine ⟨hk0, v, ?_, rfl⟩
    rw [Finsupp.add_apply]
    omega

private theorem chainIndDesignEval_source_mul (R : Type) [CommRing R] (n d : Nat)
    (P : MvPolynomial (Fin (n + 1)) R) :
    chainIndDesignEval R n d (P * chainIndSourcePoly R n) = 0 := by
  have hmono : ∀ m : Fin (n + 1) →₀ Nat,
      chainIndDesignEval R n d (MvPolynomial.monomial m (1 : R) * chainIndSourcePoly R n) = 0 := by
    intro m
    dsimp only [chainIndSourcePoly]
    rw [mul_sub, mul_one, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, map_sub,
      chainIndDesignEval_monomial, chainIndDesignEval_monomial]
    dsimp only [chainIndWeight]
    rw [erase_zero_image_add_single_zero]
    exact sub_self _
  nth_rw 1 [MvPolynomial.as_sum P]
  rw [Finset.sum_mul, map_sum]
  refine Finset.sum_eq_zero fun m _ => ?_
  have hsc : MvPolynomial.monomial m (P.coeff m) = P.coeff m • MvPolynomial.monomial m (1 : R) := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hsc, smul_mul_assoc, map_smul, hmono m, smul_zero]

private theorem chainIndDesignEval_sink_mul (R : Type) [CommRing R] (n d : Nat)
    (hle : 2 ^ d ≤ n) (P : MvPolynomial (Fin (n + 1)) R) :
    chainIndDesignEval R n d (P * chainIndSinkPoly R n) = 0 := by
  have hn1 : 1 ≤ n := le_trans (Nat.one_le_pow d 2 (by decide)) hle
  have hmono : ∀ m : Fin (n + 1) →₀ Nat,
      chainIndDesignEval R n d (MvPolynomial.monomial m (1 : R) * chainIndSinkPoly R n) = 0 := by
    intro m
    let vn : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    dsimp only [chainIndSinkPoly]
    rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, chainIndDesignEval_monomial]
    dsimp only [chainIndWeight]
    have hn_mem : n ∈ ((m + Finsupp.single vn 1).support.image Fin.val).erase 0 := by
      refine Finset.mem_erase.mpr ⟨by omega, Finset.mem_image.mpr ⟨vn, ?_, rfl⟩⟩
      rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same]
      omega
    have hnot : ¬ ReachH d (((m + Finsupp.single vn 1).support.image Fin.val).erase 0) := fun hr => by
      have hlt := reversiblePebble_bound d _ hr n hn_mem
      omega
    exact ite_eq_right_iff.mpr fun h => absurd h hnot
  nth_rw 1 [MvPolynomial.as_sum P]
  rw [Finset.sum_mul, map_sum]
  refine Finset.sum_eq_zero fun m _ => ?_
  have hsc : MvPolynomial.monomial m (P.coeff m) = P.coeff m • MvPolynomial.monomial m (1 : R) := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hsc, smul_mul_assoc, map_smul, hmono m, smul_zero]

private theorem erase_zero_image_add_single_pos {n : Nat} (vk : Fin (n + 1)) (hk1 : 1 ≤ vk.val)
    (m : Fin (n + 1) →₀ Nat) :
    (((m + Finsupp.single vk 1).support.image Fin.val).erase 0) =
      insert vk.val ((m.support.image Fin.val).erase 0) := by
  ext z
  simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_insert, Finsupp.mem_support_iff, ne_eq]
  constructor
  · rintro ⟨hz0, v, hv, rfl⟩
    by_cases heq : vk = v
    · exact Or.inl (congrArg Fin.val heq).symm
    · rw [Finsupp.add_apply, Finsupp.single_apply,
        ite_eq_right_iff.mpr (fun h => absurd h heq), Nat.add_zero] at hv
      exact Or.inr ⟨hz0, v, hv, rfl⟩
  · rintro (rfl | ⟨hz0, v, hv, rfl⟩)
    · refine ⟨by omega, vk, ?_, rfl⟩
      rw [Finsupp.add_apply, Finsupp.single_eq_same]
      omega
    · refine ⟨hz0, v, ?_, rfl⟩
      rw [Finsupp.add_apply]
      omega

private theorem support_card_le_totalDegree {R : Type} [CommRing R] {m_n : Nat}
    {P : MvPolynomial (Fin m_n) R} {μ : Fin m_n →₀ Nat} (hμ : μ ∈ P.support) :
    μ.support.card ≤ polyDeg P := by
  have h1 : μ.support.card ≤ μ.sum fun _ e => e := by
    calc
      μ.support.card = ∑ _v ∈ μ.support, 1 := by simp
      _ ≤ ∑ v ∈ μ.support, μ v := Finset.sum_le_sum fun v hv =>
          Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv))
      _ = μ.sum fun _ e => e := rfl
  have h2 : (μ.sum fun _ e => e) ≤ polyDeg P :=
    Finset.le_sup (f := fun s : Fin m_n →₀ Nat => s.sum fun _ e => e) hμ
  exact le_trans h1 h2

private theorem card_erase_zero_image_le {n : Nat} (m : Fin (n + 1) →₀ Nat) :
    (((m.support.image Fin.val).erase 0)).card ≤ m.support.card :=
  le_trans (Finset.card_erase_le) Finset.card_image_le

private theorem chainIndDesignEval_step_mul (R : Type) [CommRing R] (n d : Nat)
    (P : MvPolynomial (Fin (n + 1)) R) (i : Nat) (hi : i < n)
    (hdeg : polyDeg P + 2 ≤ d) :
    chainIndDesignEval R n d (P * chainIndStepPoly R n i hi) = 0 := by
  let vi : Fin (n + 1) := ⟨i, Nat.lt_trans hi (Nat.lt_succ_self n)⟩
  let vi1 : Fin (n + 1) := ⟨i + 1, Nat.succ_lt_succ hi⟩
  have hmono : ∀ m : Fin (n + 1) →₀ Nat, m.support.card + 2 ≤ d →
      chainIndDesignEval R n d
        (MvPolynomial.monomial m (1 : R) * chainIndStepPoly R n i hi) = 0 := by
    intro m hm_card
    have hstep_eq : chainIndStepPoly R n i hi =
        MvPolynomial.X vi - MvPolynomial.X vi * MvPolynomial.X vi1 := by
      dsimp only [chainIndStepPoly]; ring
    have hmul : MvPolynomial.monomial m (1 : R) * chainIndStepPoly R n i hi =
        MvPolynomial.monomial (m + Finsupp.single vi 1) 1 -
          MvPolynomial.monomial (m + Finsupp.single vi 1 + Finsupp.single vi1 1) 1 := by
      rw [hstep_eq, mul_sub, ← mul_assoc, MvPolynomial.X, MvPolynomial.X,
        MvPolynomial.monomial_mul_monomial, mul_one,
        MvPolynomial.monomial_mul_monomial, mul_one]
    rw [hmul, map_sub, chainIndDesignEval_monomial, chainIndDesignEval_monomial]
    dsimp only [chainIndWeight]
    let A := (((m + Finsupp.single vi 1).support.image Fin.val).erase 0)
    let B := (((m + Finsupp.single vi 1 + Finsupp.single vi1 1).support.image Fin.val).erase 0)
    have hB_ins : B = insert (i + 1) A :=
      erase_zero_image_add_single_pos vi1 (Nat.succ_pos i) (m + Finsupp.single vi 1)
    have hsupA : (m + Finsupp.single vi 1).support.card ≤ m.support.card + 1 := by
      refine le_trans (Finset.card_le_card Finsupp.support_add) (le_trans (Finset.card_union_le _ _) ?_)
      exact Nat.add_le_add_left
        (le_trans (Finset.card_le_card (Finsupp.support_single_subset (a := vi) (b := (1 : Nat))))
          (Finset.card_singleton vi).le) _
    have hA_le : A.card ≤ m.support.card + 1 := le_trans (card_erase_zero_image_le _) hsupA
    have hA_card : A.card ≤ d := by omega
    have hB_card : B.card ≤ d := by
      rw [hB_ins]
      exact le_trans (Finset.card_insert_le (i + 1) A) (by omega)
    have hvs : ValidHStep d A B := by
      refine ⟨hA_card, hB_card, ?_⟩
      rcases Nat.eq_zero_or_pos i with rfl | hi_pos
      · left; left; simpa using hB_ins
      · right
        have hiA : i ∈ A := by
          refine Finset.mem_erase.mpr ⟨by omega, Finset.mem_image.mpr ⟨vi, ?_, rfl⟩⟩
          rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same]
          omega
        exact ⟨i, hi_pos, Or.inl ⟨hiA, hB_ins⟩⟩
    have hiff := reachH_iff_of_step hvs
    by_cases hA_r : ReachH d A
    · have hB_r := hiff.mp hA_r
      change (if ReachH d A then (1 : R) else 0) - (if ReachH d B then 1 else 0) = 0
      rw [ite_eq_left_iff.mpr fun h => absurd hA_r h,
        ite_eq_left_iff.mpr fun h => absurd hB_r h, sub_self]
    · have hB_nr : ¬ ReachH d B := fun hB => hA_r (hiff.mpr hB)
      change (if ReachH d A then (1 : R) else 0) - (if ReachH d B then 1 else 0) = 0
      rw [ite_eq_right_iff.mpr fun h => absurd h hA_r,
        ite_eq_right_iff.mpr fun h => absurd h hB_nr, sub_self]
  nth_rw 1 [MvPolynomial.as_sum P]
  rw [Finset.sum_mul, map_sum]
  refine Finset.sum_eq_zero fun m hm => ?_
  have hsc : MvPolynomial.monomial m (P.coeff m) = P.coeff m • MvPolynomial.monomial m (1 : R) := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hsc, smul_mul_assoc, map_smul,
    hmono m (le_trans (Nat.add_le_add_right (support_card_le_totalDegree hm) 2) hdeg), smul_zero]

/-- Abstract degree-`d` Nullstellensatz design for `chainIndCNF n` over a commutative ring `R`. -/
structure ChainIndNSDesign (R : Type) [CommRing R] (n d : Nat) where
  -- `R`-linear evaluation functional on polynomials in `n + 1` variables.
  eval : MvPolynomial (Fin (n + 1)) R →ₗ[R] R
  -- Normalization on the constant polynomial `1`.
  eval_one : eval 1 = 1
  -- Annihilates every Boolean axiom multiple `P * (X i ^ 2 - X i)`.
  eval_bool : ∀ (P : MvPolynomial (Fin (n + 1)) R) (i : Fin (n + 1)),
    eval (P * (MvPolynomial.X i ^ 2 - MvPolynomial.X i)) = 0
  -- Annihilates every source axiom multiple `P * (1 - X 0)`.
  eval_source : ∀ P : MvPolynomial (Fin (n + 1)) R,
    eval (P * chainIndSourcePoly R n) = 0
  -- Annihilates every sink axiom multiple `P * X n`.
  eval_sink : ∀ P : MvPolynomial (Fin (n + 1)) R,
    eval (P * chainIndSinkPoly R n) = 0
  -- Annihilates every step axiom multiple `P * (X i * (1 - X (i + 1)))` of degree at most `d`.
  eval_step : ∀ (P : MvPolynomial (Fin (n + 1)) R) (i : Nat) (hi : i < n),
    polyDeg P + 2 ≤ d → eval (P * chainIndStepPoly R n i hi) = 0

/-- Constructive `ChainIndNSDesign R n d` whenever `2 ^ d ≤ n` over any `[CommRing R]`. -/
noncomputable def chainIndNSDesign (R : Type) [CommRing R] (n d : Nat) (hle : 2 ^ d ≤ n) :
    ChainIndNSDesign R n d where
  eval := chainIndDesignEval R n d
  eval_one := chainIndDesignEval_one R n d
  eval_bool := chainIndDesignEval_bool_mul R n d
  eval_source := chainIndDesignEval_source_mul R n d
  eval_sink := chainIndDesignEval_sink_mul R n d hle
  eval_step := fun P i hi hdeg => chainIndDesignEval_step_mul R n d P i hi hdeg

private theorem chainIndStepPoly_ne_zero_and_deg {R : Type} [CommRing R] [Nontrivial R]
    (n i : Nat) (hi : i < n) :
    chainIndStepPoly R n i hi ≠ 0 ∧ 2 ≤ polyDeg (chainIndStepPoly R n i hi) := by
  let vi : Fin (n + 1) := ⟨i, Nat.lt_trans hi (Nat.lt_succ_self n)⟩
  let vi1 : Fin (n + 1) := ⟨i + 1, Nat.succ_lt_succ hi⟩
  let μ : Fin (n + 1) →₀ Nat := Finsupp.single vi 1 + Finsupp.single vi1 1
  have hne : vi ≠ vi1 := fun h => by
    have hv := congrArg Fin.val h; dsimp only [vi, vi1] at hv; omega
  have hcoeff : (chainIndStepPoly R n i hi).coeff μ = -1 := by
    change (MvPolynomial.X (R := R) vi * (1 - MvPolynomial.X (R := R) vi1)).coeff μ = -1
    rw [mul_sub, mul_one, MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
      mul_one, ← MvPolynomial.lcoeff_apply, map_sub, MvPolynomial.lcoeff_apply,
      MvPolynomial.lcoeff_apply, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    have h1 : Finsupp.single vi 1 ≠ μ := fun h => by
      have hc := congrArg (fun f : Fin (n + 1) →₀ Nat => f vi1) h
      simp [μ, vi, vi1] at hc
    rw [ite_eq_right_iff.mpr (fun h => absurd h h1)]
    have h2 : Finsupp.single vi 1 + Finsupp.single vi1 1 = μ := rfl
    rw [ite_eq_left_iff.mpr (fun h => absurd h2 h), zero_sub]
  have hmem : μ ∈ (chainIndStepPoly R n i hi).support := by
    rw [MvPolynomial.mem_support_iff, hcoeff]
    exact neg_ne_zero.mpr one_ne_zero
  have hne0 : chainIndStepPoly R n i hi ≠ 0 := fun hz => by
    rw [hz, MvPolynomial.support_zero] at hmem; simp at hmem
  have hdeg2 : 2 ≤ polyDeg (chainIndStepPoly R n i hi) := by
    have hsum : (μ.sum fun _ e => e) ≤ polyDeg (chainIndStepPoly R n i hi) :=
      Finset.le_sup (f := fun s : Fin (n + 1) →₀ Nat => s.sum fun _ e => e) hmem
    have hμ2 : (μ.sum fun _ e => e) = 2 := by
      have hdisj : Disjoint (Finsupp.single vi 1).support (Finsupp.single vi1 1).support := by
        rw [Finset.disjoint_left]
        intro a ha1 ha2
        rw [Finsupp.mem_support_iff, Finsupp.single_apply] at ha1 ha2
        by_cases h1 : vi = a <;> by_cases h2 : vi1 = a
        · exact hne (h1.trans h2.symm)
        · simp [h2] at ha2
        · simp [h1] at ha1
        · simp [h1] at ha1
      change (Finsupp.single vi 1 + Finsupp.single vi1 1).sum (fun _ e => e) = 2
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
      simp
    omega
  exact ⟨hne0, hdeg2⟩

/-- **Design Soundness (`ns_deg_gt_of_chainIndNSDesign`):**
The existence of a `ChainIndNSDesign R n d` over `[CommRing R] [Nontrivial R]` forces every
Nullstellensatz refutation `π` of `chainIndCNF n` to satisfy `d < π.deg`. -/
theorem ns_deg_gt_of_chainIndNSDesign {R : Type} [CommRing R] [Nontrivial R] {n d : Nat}
    (D : ChainIndNSDesign R n d)
    (π : AlgNSRefutation R ((chainIndCNF n).map (clausePoly R))) :
    d < π.deg := by
  by_contra hle
  have hdeg : π.deg ≤ d := Nat.le_of_not_gt hle
  let axioms := (chainIndCNF n).map (clausePoly R)
  have hlen : axioms.length = n + 2 := by
    dsimp only [axioms]; rw [List.length_map, chainIndCNF_length]
  have hbool_zero : ∀ i : Fin (n + 1),
      D.eval (π.boolPolys i * (MvPolynomial.X i ^ 2 - MvPolynomial.X i)) = 0 :=
    fun i => D.eval_bool (π.boolPolys i) i
  have hax_zero : ∀ j : Fin axioms.length,
      D.eval ((π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) * axioms[j.val]) = 0 := by
    intro j
    have hj : j.val < n + 2 := by rw [← hlen]; exact j.isLt
    set p := π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)
    have heq_a : axioms[j.val] = axioms.getD j.val 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j.isLt, Option.getD_some]
    change D.eval (p * axioms[j.val]) = 0
    rcases Nat.eq_zero_or_pos j.val with hj0 | hjp
    · rw [heq_a, hj0, chainInd_axiom_zero]
      exact D.eval_source _
    · by_cases hjn : j.val = n + 1
      · rw [heq_a, hjn, chainInd_axiom_sink]
        exact D.eval_sink _
      · set idx := j.val - 1
        have hidx_lt : idx < n := by omega
        have hjs : j.val = idx + 1 := by omega
        by_cases hp0 : p = 0
        · rw [hp0, zero_mul, map_zero]
        · obtain ⟨hax_ne, hax_deg⟩ := chainIndStepPoly_ne_zero_and_deg (R := R) n idx hidx_lt
          have hax_eq : axioms[j.val] = chainIndStepPoly R n idx hidx_lt := by
            rw [heq_a, hjs, chainInd_axiom_step R n idx hidx_lt]
          have hax_ne' : axioms[j.val] ≠ 0 := hax_eq ▸ hax_ne
          have hterm : polyDeg p + polyDeg axioms[j.val] ≤ π.deg := by
            have hsup : (if p = 0 ∨ axioms[j.val] = 0 then 0
                else polyDeg p + polyDeg axioms[j.val]) ≤ π.deg := by
              dsimp only [AlgNSRefutation.deg]
              refine le_trans (Finset.le_sup (f := fun k : Fin axioms.length =>
                if (π.axPolys[k.val]'(by rw [π.axLen]; exact k.isLt)) = 0 ∨ axioms[k.val] = 0
                then 0
                else polyDeg (π.axPolys[k.val]'(by rw [π.axLen]; exact k.isLt)) +
                  polyDeg axioms[k.val]) (Finset.mem_univ j)) (le_max_left _ _)
            rwa [ite_eq_right_iff.mpr (fun h => by rcases h with h | h <;> contradiction)] at hsup
          have hax_deg' : 2 ≤ polyDeg axioms[j.val] := hax_eq ▸ hax_deg
          rw [hax_eq]
          exact D.eval_step p idx hidx_lt (by omega)
  have hzero : (1 : R) = 0 := by
    calc
      (1 : R) = D.eval 1 := D.eval_one.symm
      _ = D.eval ((∑ j : Fin axioms.length,
            (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) * axioms[j.val]) +
            ∑ i : Fin (n + 1), π.boolPolys i * (MvPolynomial.X i ^ 2 - MvPolynomial.X i)) := by
            rw [π.sum_eq_one]
      _ = (∑ j : Fin axioms.length,
            D.eval ((π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) * axioms[j.val])) +
            ∑ i : Fin (n + 1),
              D.eval (π.boolPolys i * (MvPolynomial.X i ^ 2 - MvPolynomial.X i)) := by
            rw [map_add, map_sum, map_sum]
      _ = 0 := by
            simp only [hax_zero, hbool_zero, Finset.sum_const_zero, add_zero]
  exact one_ne_zero hzero

/-- **Buss–Pitassi (1998): Matching `Ω(log n)` Static Nullstellensatz Degree Lower Bound
(`chainInd_ns_log_degree_lb`):**
For every `n ≥ 1` and every nontrivial commutative ring `R` (in particular every field `F`,
whether characteristic `0` such as `ℚ` or positive characteristic such as `ZMod p`), every
static Nullstellensatz (`AlgNS_R`) refutation `π` of `chainIndCNF n` satisfies
`Nat.log 2 n + 1 ≤ π.deg`. -/
theorem chainInd_ns_log_degree_lb (R : Type) [CommRing R] [Nontrivial R]
    (n : Nat) (hn : 1 ≤ n)
    (π : AlgNSRefutation R ((chainIndCNF n).map (clausePoly R))) :
    Nat.log 2 n + 1 ≤ π.deg := by
  have hle : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  exact ns_deg_gt_of_chainIndNSDesign (chainIndNSDesign R n (Nat.log 2 n) hle) π

/-- **All-`n` Logarithmic `AlgNS_R` Degree Lower Bound (`chainInd_ns_log_degree_lb_all`):**
For every `n : Nat` (including `n = 0`) and every nontrivial commutative ring `R`, every static
Nullstellensatz refutation `π` of `chainIndCNF n` satisfies `Nat.log 2 (n + 1) ≤ π.deg`. -/
theorem chainInd_ns_log_degree_lb_all (R : Type) [CommRing R] [Nontrivial R]
    (n : Nat) (π : AlgNSRefutation R ((chainIndCNF n).map (clausePoly R))) :
    Nat.log 2 (n + 1) ≤ π.deg := by
  by_cases hn : n = 0
  · subst hn; simp
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
    have hlog : Nat.log 2 (n + 1) ≤ Nat.log 2 n + 1 := by
      by_cases hpow : n + 1 < 2 ^ (Nat.log 2 n + 1)
      · have hlt : Nat.log 2 (n + 1) < Nat.log 2 n + 1 :=
          Nat.log_lt_of_lt_pow (by omega) hpow
        omega
      · have hpow_le : 2 ^ (Nat.log 2 n + 1) ≤ n + 1 := Nat.le_of_not_lt hpow
        have hlt_n : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
        have heq : n + 1 = 2 ^ (Nat.log 2 n + 1) := by omega
        rw [heq, Nat.log_pow (by decide : 1 < 2)]
    exact le_trans hlog (chainInd_ns_log_degree_lb R n hn1 π)

/-- Specialization of `chainInd_ns_log_degree_lb` over `ℚ` (`[CharZero]`). -/
theorem chainInd_ns_log_degree_lb_rat (n : Nat) (hn : 1 ≤ n)
    (π : AlgNSRefutation ℚ ((chainIndCNF n).map (clausePoly ℚ))) :
    Nat.log 2 n + 1 ≤ π.deg :=
  chainInd_ns_log_degree_lb ℚ n hn π

/-! ## Section 3: Tight `Θ(log n)` vs. `O(1)` (`≤ 2`) Static-vs-Dynamic Degree Separation -/

/-- **Buss–Pitassi (1998) Tight `Θ(log n)` `AlgNS_F` vs. `O(1)` (`≤ 2`) `PC_F` / `PCR_F`
Degree Separation on `chainIndCNF`:**
Over every field `F`:
1. `chainIndCNF n` has `O(n)` CNF size (`3 * n + 4`), width `≤ 2`, and is unsatisfiable.
2. `PC_F` refutes `chainIndCNF n` in constant degree `≤ 2` and linear size `≤ 10 * n + 5`.
3. `PCR_F` refutes `chainIndCNF n` in constant degree `≤ 2` and linear size `≤ 11 * n + 9`.
4. `AlgNS_F` refutes `chainIndCNF n` in logarithmic degree `≤ Nat.clog 2 n + 2` and explicit
   polynomial size `≤ 4 * n ^ 2 + 7`.
5. Every `AlgNS_F` refutation of `chainIndCNF n` (`n ≥ 1`) requires degree at least
   `Nat.log 2 n + 1` (tight up to an additive constant `≤ 2`). -/
theorem buss_pitassi_chainInd_tight_theta_log_separation (F : Type) [Field F]
    (n : Nat) (hn : 1 ≤ n) :
    (chainIndCNF n).Unsatisfiable ∧
    cnfWidth (chainIndCNF n) ≤ 2 ∧
    cnfSize (chainIndCNF n) = 3 * n + 4 ∧
    (∃ π : PCProof F ((chainIndCNF n).map (clausePoly F)), π.deg ≤ 2 ∧ π.size ≤ 10 * n + 5) ∧
    (∃ π : PCRProof F (chainIndCNF n), π.deg ≤ 2 ∧ π.size ≤ 11 * n + 9) ∧
    (∃ π : AlgNSRefutation F ((chainIndCNF n).map (clausePoly F)),
      π.deg ≤ Nat.clog 2 n + 2 ∧ π.size ≤ 4 * n ^ 2 + 7) ∧
    (∀ π : AlgNSRefutation F ((chainIndCNF n).map (clausePoly F)),
      Nat.log 2 n + 1 ≤ π.deg) :=
  ⟨chainIndCNF_unsat n,
   chainIndCNF_width_le_2 n,
   cnfSize_chainIndCNF_eq n,
   chainInd_pc_deg2_linear_size F n,
   chainInd_pcr_deg2_linear_size F n,
   buss_pitassi_chainInd_ns_log_degree_ub F n,
   fun π => chainInd_ns_log_degree_lb F n hn π⟩

end PNP.NullstellensatzInductionDegreeLB
