/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AK06UniqueSGSTableAndSPPCore
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Arvind–Kurur (2006) `⊕P`, `Mod_k P`, `SPP` Self-Lowness, Collapse Consequences, and Witnesses

This module builds on `PNP.AK06UniqueSGSTableAndSPPCore` to formalize the counting-class
containments, adaptive oracle self-lowness theorems, collapse consequences, sharpness
separations, and kernel-checked `decide` witnesses of V. Arvind and Piyush P. Kurur,
*Graph Isomorphism is in SPP*, *Information and Computation* 204(5):835–852 (2006),
`doi:10.1016/j.ic.2006.02.002` (conference version: *FOCS 2002*, pp. 743–750,
`doi:10.1109/sfcs.2002.1181999`):

1. **Modular & Counting Classes (`InParityP`, `InModkP`, `InLWPP`, `InCEqP`, `InPP`):**
   - Defines unsigned `#P` witness families (`SharpPWitnessFamily`), modular counting classes
     `InParityP` and `InModkP k` (`k ≥ 2`), `InLWPP`, `InCEqP`, and `InPP`.
   - Proves exact `GapP`-to-`#P` modular conversion (`gapP_to_sharpP_mod_k`, adding `k - 1`
     accepting copies per rejecting path so `#acc + (k - 1) * #rej ≡ #acc - #rej (mod k)`),
     complement closure of `SPP` (`spp_closed_under_complement`), and **Flagship Theorem 2
     (`ak06_gi_in_parityP_and_all_modkP`):** `GI` and `co-GI` lie in `SPP`, `⊕P`, `Mod_k P`
     for every `k ≥ 2` (prime or composite!), `C=P`, and `PP`.
2. **Adaptive Oracle Simulation & `SPP` Self-Lowness (Flagship Theorem 3):**
   - Defines polynomial-query adaptive oracle `GapP` families (`OracleGapPWitnessFamily`) and
     proves the Fenner–Fortnow–Kurtz / Arvind–Kurur master simulation theorem
     (`gapP_oracle_spp_simulation`): multiplying each path by the product of `{0, 1}` oracle
     selectors `b_r · f(y_r) + (1 - b_r) · (1 - f(y_r))` isolates the unique true adaptive
     oracle transcript with exact weight `1` (zero `H(n)^q` blowup!).
   - Deduces **`ak06_SPP_low_for_SPP_ParityP_CEqP_PP`**: `SPP^{SPP} = SPP`, `⊕P^{SPP} = ⊕P`,
     `∀ k ≥ 2, Mod_k P^{SPP} = Mod_k P`, `C=P^{SPP} = C=P`, and `PP^{SPP} = PP`, and
     specializes to **`GI`**: `SPP^{GI} = SPP`, `⊕P^{GI} = ⊕P`, `Mod_k P^{GI} = Mod_k P`,
     `C=P^{GI} = C=P`, and `PP^{GI} = PP`.
   - Proves `NP`-hardness collapse consequences (`ak06_np_reduces_gi_implies_ph_in_spp`):
     if every `NP` problem Turing-reduces to `GI`, then `NP ⊆ SPP ⊆ ⊕P`; and if relativized
     `NP^O` collapses into `SPP^O` on `SPP` oracles, then the entire Polynomial Hierarchy
     collapses into `SPP` (`PH ⊆ SPP ⊆ ⊕P`).
3. **Sharpness Separations & Executable `decide` Witnesses:**
   - **`lwpp_even_gap_fails_mod2_vs_spp`:** An `LWPP` functional with even target `h = 2` (or
     composite `h = 6`) vanishes identically mod `2` (and mod `3`, `6`), failing to witness
     `⊕P`, whereas `SPP`'s `{0, 1}` gap witnesses `Mod_k P` for every `k ≥ 2` simultaneously.
   - **`non_coset_reduced_iso_vanishes_mod2_mod3`:** On `K_3`, the unreduced isomorphism count
     is `6 ≡ 0 (mod 2)` and `6 ≡ 0 (mod 3)`, whereas `isCosetMin` pins literally `1` canonical
     isomorphism.
   - **Executable `decide` Witnesses (`n = 3` and `n = 4`):** Concrete graphs `K_3`, `P_3`,
     `P_3'`, `E_3`, `C_4` (`|Aut(C_4)| = 8` dihedral!), `C_4'`, and `K_{1,3}` (`|Aut(K_{1,3})| = 6`)
     verifying `trueCanonicalSGS`, `cFull = 1` vs `0`, and `F_SPP = 1` vs `0` by kernel `decide`.
-/

namespace PNP.AK06ParityModPAndLownessTheorem

open PNP.AK06SchreierSimsCosetMinCore
open PNP.AK06UniqueSGSTableAndSPPCore

/-! ## Section 1: Unsigned `#P`, `⊕P`, `Mod_k P`, `LWPP`, `C=P`, and `PP` -/

/-- An unsigned `#P` witness family over input family `Inst : ℕ → Type`:
polynomial-bit-width finite witness space `Witness n` (`|Witness n| ≤ 2 ^ (c * (n + 1)^d)`)
with an accepting-leaf Boolean predicate `acc`. -/
structure SharpPWitnessFamily (Inst : ℕ → Type) where
  -- Witness space at size parameter `n`.
  Witness : ℕ → Type
  -- Finiteness of each witness space.
  fintypeWitness : ∀ n, Fintype (Witness n)
  -- Polynomial bit-length coefficient `c`.
  polyC : ℕ
  -- Polynomial bit-length degree `d`.
  polyD : ℕ
  -- Cardinality ceiling `|Witness n| ≤ 2 ^ (c * (n + 1) ^ d)`.
  card_le : ∀ n, @Fintype.card (Witness n) (fintypeWitness n) ≤ 2 ^ (polyC * (n + 1) ^ polyD)
  -- Accepting-leaf Boolean predicate.
  acc : ∀ {n}, Inst n → Witness n → Bool

/-- Unsigned witness count `#(acc x)` of a `SharpPWitnessFamily`. -/
def SharpPWitnessFamily.count {Inst : ℕ → Type} (M : SharpPWitnessFamily Inst) {n : ℕ}
    (x : Inst n) : ℕ :=
  letI := M.fintypeWitness n
  ((Finset.univ : Finset (M.Witness n)).filter (fun w => M.acc x w = true)).card

/-- A sized decision problem `L : ∀ n : ℕ, Inst n → Prop` lies in **`InModkP k`** (`k ≥ 2`)
iff an unsigned `SharpPWitnessFamily` has `M.count x % k ≠ 0 ↔ L n x`. -/
def InModkP {Inst : ℕ → Type} (k : ℕ) (L : ∀ n : ℕ, Inst n → Prop) : Prop :=
  ∃ M : SharpPWitnessFamily Inst, ∀ (n : ℕ) (x : Inst n), M.count x % k ≠ 0 ↔ L n x

/-- A sized decision problem `L` lies in **`InParityP`** (`⊕P`) iff it lies in `InModkP 2`
(equivalently `M.count x % 2 = 1 ↔ L n x`). -/
def InParityP {Inst : ℕ → Type} (L : ∀ n : ℕ, Inst n → Prop) : Prop :=
  InModkP 2 L

/-- A sized decision problem `L` lies in **`InLWPP`** iff there is a `GapPWitnessFamily` `M`
and a non-vanishing size-only gap target `h : ℕ → ℤ` (`∀ n, h n ≠ 0`) with `M.gap x = h n`
on positive instances and `M.gap x = 0` on negative instances. -/
def InLWPP {Inst : ℕ → Type} (L : ∀ n : ℕ, Inst n → Prop) : Prop :=
  ∃ (M : GapPWitnessFamily Inst) (h : ℕ → ℤ),
    (∀ n, h n ≠ 0) ∧
    ∀ (n : ℕ) (x : Inst n), (L n x → M.gap x = h n) ∧ (¬ L n x → M.gap x = 0)

/-- A sized decision problem `L` lies in **`InCEqP`** (`C=P`) iff a `GapPWitnessFamily` has
`M.gap x = 0 ↔ L n x`. -/
def InCEqP {Inst : ℕ → Type} (L : ∀ n : ℕ, Inst n → Prop) : Prop :=
  ∃ M : GapPWitnessFamily Inst, ∀ (n : ℕ) (x : Inst n), M.gap x = 0 ↔ L n x

/-- A sized decision problem `L` lies in **`InPP`** (`PP`) iff a `GapPWitnessFamily` has
`0 < M.gap x ↔ L n x`. -/
def InPP {Inst : ℕ → Type} (L : ∀ n : ℕ, Inst n → Prop) : Prop :=
  ∃ M : GapPWitnessFamily Inst, ∀ (n : ℕ) (x : Inst n), 0 < M.gap x ↔ L n x

/-- Helper: `1 ≤ (n + 1) ^ d` for all `n, d : ℕ`. -/
private theorem one_le_succ_pow (n d : ℕ) : 1 ≤ (n + 1) ^ d :=
  Nat.one_le_pow d (n + 1) (Nat.succ_pos n)

/-- Helper: `1 + 2 ^ e ≤ 2 ^ (e + 1)` for all `e : ℕ`. -/
private theorem one_add_two_pow_le (e : ℕ) : 1 + 2 ^ e ≤ 2 ^ (e + 1) := by
  have h1 : 1 ≤ 2 ^ e := Nat.one_le_pow e 2 (by decide)
  rw [Nat.pow_succ]
  omega

/-- Complement transformation on a `GapPWitnessFamily`: adds one accepting path `none` and
swaps `acc`/`rej` on `some w`, realizing `M_comp.gap x = 1 - M.gap x`. -/
def complementGapFamily {Inst : ℕ → Type} (M : GapPWitnessFamily Inst) :
    GapPWitnessFamily Inst where
  Witness n := Option (M.Witness n)
  fintypeWitness n := letI := M.fintypeWitness n; inferInstance
  polyC := M.polyC + 1
  polyD := M.polyD
  card_le n := by
    let _ := M.fintypeWitness n
    rw [Fintype.card_option, add_comm]
    have hcard := M.card_le n
    have h1 : 1 + Fintype.card (M.Witness n) ≤ 2 ^ (M.polyC * (n + 1) ^ M.polyD + 1) :=
      le_trans (Nat.add_le_add_left hcard 1) (one_add_two_pow_le _)
    have hexp : M.polyC * (n + 1) ^ M.polyD + 1 ≤ (M.polyC + 1) * (n + 1) ^ M.polyD := by
      have hp := one_le_succ_pow n M.polyD
      rw [Nat.add_mul, one_mul]
      omega
    exact le_trans h1 (Nat.pow_le_pow_right (by decide) hexp)
  acc x
    | none => true
    | some w => M.rej x w
  rej x
    | none => false
    | some w => M.acc x w

/-- Exact gap identity for `complementGapFamily M`: `gap = 1 - M.gap x`. -/
theorem complementGapFamily_gap {Inst : ℕ → Type} (M : GapPWitnessFamily Inst) {n : ℕ}
    (x : Inst n) :
    (complementGapFamily M).gap x = 1 - M.gap x := by
  let _ := M.fintypeWitness n
  unfold GapPWitnessFamily.gap complementGapFamily
  dsimp only
  have hacc :
      ((Finset.univ : Finset (Option (M.Witness n))).filter
        (fun opt => (match opt with | none => true | some w => M.rej x w) = true)).card =
      1 + ((Finset.univ : Finset (M.Witness n)).filter (fun w => M.rej x w = true)).card := by
    have hsum :
        (((Finset.univ : Finset (Option (M.Witness n))).filter
          (fun opt => (match opt with | none => true | some w => M.rej x w) = true)).card : ℕ) =
        ∑ opt : Option (M.Witness n),
          if (match opt with | none => true | some w => M.rej x w) = true then 1 else 0 := by
      simp [Finset.sum_boole]
    rw [hsum, Fintype.sum_option]
    simp [Finset.sum_boole]
  have hrej :
      ((Finset.univ : Finset (Option (M.Witness n))).filter
        (fun opt => (match opt with | none => false | some w => M.acc x w) = true)).card =
      ((Finset.univ : Finset (M.Witness n)).filter (fun w => M.acc x w = true)).card := by
    have hsum :
        (((Finset.univ : Finset (Option (M.Witness n))).filter
          (fun opt => (match opt with | none => false | some w => M.acc x w) = true)).card : ℕ) =
        ∑ opt : Option (M.Witness n),
          if (match opt with | none => false | some w => M.acc x w) = true then 1 else 0 := by
      simp [Finset.sum_boole]
    rw [hsum, Fintype.sum_option]
    simp [Finset.sum_boole]
  rw [hacc, hrej]
  push_cast
  ring

/-- `SPP` is closed under complementation (`co-SPP = SPP`). -/
theorem spp_closed_under_complement {Inst : ℕ → Type} {L : ∀ n : ℕ, Inst n → Prop}
    (hL : InSPP L) :
    InSPP (fun n x => ¬ L n x) := by
  rcases hL with ⟨M, hM⟩
  refine ⟨complementGapFamily M, fun n x => ?_⟩
  rw [complementGapFamily_gap]
  obtain ⟨hpos, hneg⟩ := hM n x
  constructor
  · intro hnot
    rw [hneg hnot]
    norm_num
  · intro hnotnot
    have hLx : L n x := by
      by_contra hnot
      exact hnotnot hnot
    rw [hpos hLx]
    norm_num

/-- **Exact `GapP`-to-`#P` Modular Converter (`gapToSharpMod`):**
Given a `GapPWitnessFamily M` and modulus `k ≥ 2`, pairs each witness with `j : Fin k`:
`j = 0` accepts iff `M.acc x w`, and each of the `k - 1` copies `j ≠ 0` accepts iff
`M.rej x w`, yielding `count = #acc + (k - 1) * #rej ≡ M.gap x (mod k)`. -/
def gapToSharpMod {Inst : ℕ → Type} (k : ℕ) (M : GapPWitnessFamily Inst) :
    SharpPWitnessFamily Inst where
  Witness n := M.Witness n × Fin k
  fintypeWitness n := letI := M.fintypeWitness n; inferInstance
  polyC := M.polyC + Nat.size k
  polyD := M.polyD
  card_le n := by
    let _ := M.fintypeWitness n
    rw [Fintype.card_prod, Fintype.card_fin]
    have hk : k ≤ 2 ^ Nat.size k := Nat.le_of_lt (Nat.lt_size_self k)
    have h1 : Fintype.card (M.Witness n) * k ≤
        2 ^ (M.polyC * (n + 1) ^ M.polyD) * 2 ^ Nat.size k :=
      Nat.mul_le_mul (M.card_le n) hk
    rw [← Nat.pow_add] at h1
    have hexp : M.polyC * (n + 1) ^ M.polyD + Nat.size k ≤
        (M.polyC + Nat.size k) * (n + 1) ^ M.polyD := by
      have hp := one_le_succ_pow n M.polyD
      rw [Nat.add_mul]
      have hsz : Nat.size k ≤ Nat.size k * (n + 1) ^ M.polyD :=
        Nat.le_mul_of_pos_right (Nat.size k) (Nat.lt_of_lt_of_le (by decide) hp)
      omega
    exact le_trans h1 (Nat.pow_le_pow_right (by decide) hexp)
  acc x p := if p.2.val = 0 then M.acc x p.1 else M.rej x p.1

/-- Exact count identity for `gapToSharpMod k M` (`k ≥ 1`):
`(gapToSharpMod k M).count x = #acc + (k - 1) * #rej`. -/
theorem gapToSharpMod_count {Inst : ℕ → Type} {k : ℕ} (hk : 1 ≤ k)
    (M : GapPWitnessFamily Inst) {n : ℕ} (x : Inst n) :
    (gapToSharpMod k M).count x =
      letI := M.fintypeWitness n
      ((Finset.univ : Finset (M.Witness n)).filter (fun w => M.acc x w = true)).card +
      (k - 1) * ((Finset.univ : Finset (M.Witness n)).filter (fun w => M.rej x w = true)).card := by
  let _ := M.fintypeWitness n
  unfold SharpPWitnessFamily.count gapToSharpMod
  dsimp only
  have hsum :
      ((Finset.univ : Finset (M.Witness n × Fin k)).filter
        (fun p => (if p.2.val = 0 then M.acc x p.1 else M.rej x p.1) = true)).card =
      ∑ w : M.Witness n, ∑ j : Fin k,
        if (if j.val = 0 then M.acc x w else M.rej x w) = true then 1 else 0 := by
    rw [← Fintype.sum_prod_type']
    simp [Finset.sum_boole]
  rw [hsum]
  have hinner : ∀ w : M.Witness n,
      (∑ j : Fin k, if (if j.val = 0 then M.acc x w else M.rej x w) = true then 1 else 0) =
      (if M.acc x w = true then 1 else 0) +
      (k - 1) * (if M.rej x w = true then 1 else 0) := by
    intro w
    let j0 : Fin k := ⟨0, hk⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
    have h0 : (if (if j0.val = 0 then M.acc x w else M.rej x w) = true then 1 else 0) =
        (if M.acc x w = true then 1 else 0) := by simp [j0]
    have hrest :
        (∑ j ∈ Finset.univ.erase j0,
            if (if j.val = 0 then M.acc x w else M.rej x w) = true then 1 else 0) =
        (k - 1) * (if M.rej x w = true then 1 else 0) := by
      have hcongr :
          ∑ j ∈ Finset.univ.erase j0,
            (if (if j.val = 0 then M.acc x w else M.rej x w) = true then 1 else 0) =
          ∑ _j ∈ Finset.univ.erase j0, (if M.rej x w = true then 1 else 0) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hne : j ≠ j0 := (Finset.mem_erase.mp hj).1
        have hval : j.val ≠ 0 := fun hv => hne (Fin.ext hv)
        simp [hval]
      rw [hcongr, Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ j0),
        Finset.card_univ, Fintype.card_fin]
    rw [h0, hrest]
  simp_rw [hinner, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp [Finset.sum_boole]

/-- **Modular Congruence (`gapP_to_sharpP_mod_k`):**
For every `k ≥ 2` and `M : GapPWitnessFamily Inst`,
`((gapToSharpMod k M).count x : ℤ) ≡ M.gap x [ZMOD k]`. -/
theorem gapP_to_sharpP_mod_k {Inst : ℕ → Type} {k : ℕ} (hk : 2 ≤ k)
    (M : GapPWitnessFamily Inst) {n : ℕ} (x : Inst n) :
    ((gapToSharpMod k M).count x : ℤ) ≡ M.gap x [ZMOD (k : ℤ)] := by
  let _ := M.fintypeWitness n
  rw [gapToSharpMod_count (Nat.le_trans (by decide) hk) M x]
  unfold GapPWitnessFamily.gap
  set a := ((Finset.univ : Finset (M.Witness n)).filter (fun w => M.acc x w = true)).card
  set b := ((Finset.univ : Finset (M.Witness n)).filter (fun w => M.rej x w = true)).card
  rw [Int.modEq_iff_dvd]
  refine ⟨-(b : ℤ), ?_⟩
  have hk1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
  push_cast
  rw [hk1]
  ring

/-- Every `SPP` language lies in `LWPP` (with constant gap target `h(n) = 1`). -/
theorem spp_subset_lwpp {Inst : ℕ → Type} {L : ∀ n : ℕ, Inst n → Prop} (hL : InSPP L) :
    InLWPP L := by
  rcases hL with ⟨M, hM⟩
  exact ⟨M, fun _ => 1, fun _ => one_ne_zero, hM⟩

/-- Every `SPP` language lies in `Mod_k P` for **every** integer `k ≥ 2` (prime OR composite!). -/
theorem spp_subset_modkP {Inst : ℕ → Type} {L : ∀ n : ℕ, Inst n → Prop} (hL : InSPP L)
    {k : ℕ} (hk : 2 ≤ k) :
    InModkP k L := by
  rcases hL with ⟨M, hM⟩
  refine ⟨gapToSharpMod k M, fun n x => ?_⟩
  have hmod := gapP_to_sharpP_mod_k hk M x
  obtain ⟨hpos, hneg⟩ := hM n x
  by_cases hx : L n x
  · have hg : M.gap x = 1 := hpos hx
    rw [hg] at hmod
    have hrem : ((gapToSharpMod k M).count x : ℤ) % (k : ℤ) = 1 := by
      calc
        ((gapToSharpMod k M).count x : ℤ) % (k : ℤ) = (1 : ℤ) % (k : ℤ) := hmod
        _ = 1 := Int.emod_eq_of_lt (by omega) (by omega)
    have hnat : (gapToSharpMod k M).count x % k = 1 := by omega
    simp [hnat, hx]
  · have hg : M.gap x = 0 := hneg hx
    rw [hg] at hmod
    have hrem : ((gapToSharpMod k M).count x : ℤ) % (k : ℤ) = 0 := by
      calc
        ((gapToSharpMod k M).count x : ℤ) % (k : ℤ) = (0 : ℤ) % (k : ℤ) := hmod
        _ = 0 := Int.zero_emod _
    have hnat : (gapToSharpMod k M).count x % k = 0 := by omega
    simp [hnat, hx]

/-- Every `SPP` language lies in `⊕P` (`InParityP`). -/
theorem spp_subset_parityP {Inst : ℕ → Type} {L : ∀ n : ℕ, Inst n → Prop} (hL : InSPP L) :
    InParityP L :=
  spp_subset_modkP hL (le_refl 2)

/-- Every `SPP` language lies in `C=P` (`InCEqP`) via `1 - gap`. -/
theorem spp_subset_cEqP {Inst : ℕ → Type} {L : ∀ n : ℕ, Inst n → Prop} (hL : InSPP L) :
    InCEqP L := by
  rcases hL with ⟨M, hM⟩
  refine ⟨complementGapFamily M, fun n x => ?_⟩
  rw [complementGapFamily_gap]
  obtain ⟨hpos, hneg⟩ := hM n x
  by_cases hx : L n x
  · simp [hpos hx, hx]
  · simp [hneg hx, hx]

/-- Every `SPP` language lies in `PP` (`InPP`). -/
theorem spp_subset_pp {Inst : ℕ → Type} {L : ∀ n : ℕ, Inst n → Prop} (hL : InSPP L) :
    InPP L := by
  rcases hL with ⟨M, hM⟩
  refine ⟨M, fun n x => ?_⟩
  obtain ⟨hpos, hneg⟩ := hM n x
  by_cases hx : L n x
  · simp [hpos hx, hx]
  · simp [hneg hx, hx]

/-- **Flagship Theorem 2 (`ak06_gi_in_parityP_and_all_modkP`):**
Graph Isomorphism (`GI`) and Graph Non-Isomorphism (`co-GI`) both belong to `SPP`, `⊕P`,
`Mod_k P` for ALL integers `k ≥ 2` (prime and composite alike, including `k = 6`), `C=P`,
and `PP`. -/
theorem ak06_gi_in_parityP_and_all_modkP :
    InSPP GraphIsomorphismLang ∧
    InSPP GraphNonIsomorphismLang ∧
    InParityP GraphIsomorphismLang ∧
    InParityP GraphNonIsomorphismLang ∧
    (∀ k : ℕ, 2 ≤ k →
      InModkP k GraphIsomorphismLang ∧
      InModkP k GraphNonIsomorphismLang) ∧
    InCEqP GraphIsomorphismLang ∧
    InCEqP GraphNonIsomorphismLang ∧
    InPP GraphIsomorphismLang ∧
    InPP GraphNonIsomorphismLang := by
  have hgi : InSPP GraphIsomorphismLang := ak06_gi_in_SPP
  have hcogi : InSPP GraphNonIsomorphismLang := spp_closed_under_complement hgi
  refine ⟨hgi, hcogi, spp_subset_parityP hgi, spp_subset_parityP hcogi,
    fun k hk => ⟨spp_subset_modkP hgi hk, spp_subset_modkP hcogi hk⟩,
    spp_subset_cEqP hgi, spp_subset_cEqP hcogi,
    spp_subset_pp hgi, spp_subset_pp hcogi⟩

/-! ## Section 2: Adaptive Oracle `GapP` Machines and `SPP` Self-Lowness (Flagship Theorem 3) -/

/-- A polynomial-query **adaptive oracle `GapP` witness family** over input family `Inst`
querying an oracle over `OInst`:
on input `x : Inst n` and nondeterministic path `w : Witness n`, the machine makes `qCount n`
adaptive queries of size `qSize n`, where query `r` depends on `(x, w)` and the previous
answers `Fin r.val → Bool`, and finishes with accepting/rejecting predicates of `(x, w, b)`. -/
structure OracleGapPWitnessFamily (Inst OInst : ℕ → Type) where
  -- Nondeterministic path space at input size `n`.
  Witness : ℕ → Type
  -- Finiteness of each path space.
  fintypeWitness : ∀ n, Fintype (Witness n)
  -- Witness bit-length polynomial coefficient `c`.
  polyC : ℕ
  -- Witness bit-length polynomial degree `d`.
  polyD : ℕ
  -- Witness cardinality bound `|Witness n| ≤ 2 ^ (c * (n + 1) ^ d)`.
  card_le : ∀ n, @Fintype.card (Witness n) (fintypeWitness n) ≤ 2 ^ (polyC * (n + 1) ^ polyD)
  -- Number of adaptive oracle queries per path at input size `n`.
  qCount : ℕ → ℕ
  -- Query-count polynomial coefficient.
  qPolyC : ℕ
  -- Query-count polynomial degree.
  qPolyD : ℕ
  -- Query-count bound `qCount n ≤ qPolyC * (n + 1) ^ qPolyD`.
  qCount_le : ∀ n, qCount n ≤ qPolyC * (n + 1) ^ qPolyD
  -- Query size parameter at input size `n`.
  qSize : ℕ → ℕ
  -- Query-size polynomial coefficient.
  sPolyC : ℕ
  -- Query-size polynomial degree.
  sPolyD : ℕ
  -- Query-size bound `qSize n + 1 ≤ sPolyC * (n + 1) ^ sPolyD`.
  qSize_le : ∀ n, qSize n + 1 ≤ sPolyC * (n + 1) ^ sPolyD
  -- Adaptive query generator at step `r`, given previous oracle answers `Fin r.val → Bool`.
  nextQuery : ∀ {n : ℕ}, Inst n → Witness n →
    (r : Fin (qCount n)) → (Fin r.val → Bool) → OInst (qSize n)
  -- Accepting-leaf predicate given the full oracle answer vector `Fin (qCount n) → Bool`.
  acc : ∀ {n : ℕ}, Inst n → Witness n → (Fin (qCount n) → Bool) → Bool
  -- Rejecting-leaf predicate given the full oracle answer vector `Fin (qCount n) → Bool`.
  rej : ∀ {n : ℕ}, Inst n → Witness n → (Fin (qCount n) → Bool) → Bool

/-- Evaluates the `r`-th adaptive query of `M` under a guessed answer vector `b`. -/
def OracleGapPWitnessFamily.queryAt {Inst OInst : ℕ → Type}
    (M : OracleGapPWitnessFamily Inst OInst) {n : ℕ} (x : Inst n) (w : M.Witness n)
    (b : Fin (M.qCount n) → Bool) (r : Fin (M.qCount n)) : OInst (M.qSize n) :=
  M.nextQuery x w r (fun j => b ⟨j.val, lt_trans j.isLt r.isLt⟩)

/-- Recursively computes the unique true adaptive oracle answer at step `r` when answering
queries with Boolean oracle `O : ∀ m : ℕ, OInst m → Bool`. -/
def OracleGapPWitnessFamily.trueAnswerAt {Inst OInst : ℕ → Type}
    (M : OracleGapPWitnessFamily Inst OInst) (O : ∀ m : ℕ, OInst m → Bool)
    {n : ℕ} (x : Inst n) (w : M.Witness n) : (r : Fin (M.qCount n)) → Bool :=
  fun r =>
    O (M.qSize n)
      (M.nextQuery x w r (fun j => M.trueAnswerAt O x w ⟨j.val, lt_trans j.isLt r.isLt⟩))
termination_by r => r.val
decreasing_by exact j.isLt

/-- **Unique Transcript Consistency (`answers_consistent_iff_eq_trueAnswerAt`):**
A guessed answer vector `b : Fin (M.qCount n) → Bool` satisfies
`b r = O (M.qSize n) (M.queryAt x w b r)` for every query step `r` if and only if
`b = M.trueAnswerAt O x w`. -/
theorem answers_consistent_iff_eq_trueAnswerAt {Inst OInst : ℕ → Type}
    (M : OracleGapPWitnessFamily Inst OInst) (O : ∀ m : ℕ, OInst m → Bool)
    {n : ℕ} (x : Inst n) (w : M.Witness n) (b : Fin (M.qCount n) → Bool) :
    (∀ r : Fin (M.qCount n), b r = O (M.qSize n) (M.queryAt x w b r)) ↔
      b = M.trueAnswerAt O x w := by
  constructor
  · intro hcons
    funext r
    have hstrong : ∀ k : ℕ, ∀ (hk : k < M.qCount n),
        b ⟨k, hk⟩ = M.trueAnswerAt O x w ⟨k, hk⟩ := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k ih =>
        intro hk
        rw [hcons ⟨k, hk⟩]
        unfold OracleGapPWitnessFamily.queryAt
        conv_rhs => rw [OracleGapPWitnessFamily.trueAnswerAt]
        congr 1
        congr 1
        funext j
        exact ih j.val j.isLt (lt_trans j.isLt hk)
    exact hstrong r.val r.isLt
  · rintro rfl r
    unfold OracleGapPWitnessFamily.queryAt
    conv_lhs => rw [OracleGapPWitnessFamily.trueAnswerAt]

/-- Gap value computed by an adaptive oracle machine `M` with Boolean oracle `O`. -/
def OracleGapPWitnessFamily.oracleGap {Inst OInst : ℕ → Type}
    (M : OracleGapPWitnessFamily Inst OInst) (O : ∀ m : ℕ, OInst m → Bool)
    {n : ℕ} (x : Inst n) : ℤ :=
  letI := M.fintypeWitness n
  (((Finset.univ : Finset (M.Witness n)).filter
      (fun w => M.acc x w (M.trueAnswerAt O x w) = true)).card : ℤ) -
  (((Finset.univ : Finset (M.Witness n)).filter
      (fun w => M.rej x w (M.trueAnswerAt O x w) = true)).card : ℤ)

/-- An oracle `O : ∀ m : ℕ, OInst m → Bool` is realized in `InSPP` iff there exists a
`GapPWitnessFamily W` with `W.gap y = 1` when `O m y = true` and `W.gap y = 0` when
`O m y = false`. -/
def BoolOracleInSPP {OInst : ℕ → Type} (O : ∀ m : ℕ, OInst m → Bool) : Prop :=
  InSPP (fun m y => O m y = true)

/-- Relativized **`InSPP_Oracle O L`**: `L` is decided with `{0, 1}` gap by an adaptive
`OracleGapPWitnessFamily` querying `O`. -/
def InSPP_Oracle {Inst OInst : ℕ → Type} (O : ∀ m : ℕ, OInst m → Bool)
    (L : ∀ n : ℕ, Inst n → Prop) : Prop :=
  ∃ M : OracleGapPWitnessFamily Inst OInst,
    ∀ (n : ℕ) (x : Inst n), (L n x → M.oracleGap O x = 1) ∧ (¬ L n x → M.oracleGap O x = 0)

/-- Relativized **`InModkP_Oracle k O L`** (`k ≥ 2`): `L` is decided modulo `k` by an adaptive
`OracleGapPWitnessFamily` querying `O` (`M.oracleGap O x % k ≠ 0 ↔ L n x`). -/
def InModkP_Oracle {Inst OInst : ℕ → Type} (k : ℕ) (O : ∀ m : ℕ, OInst m → Bool)
    (L : ∀ n : ℕ, Inst n → Prop) : Prop :=
  ∃ M : OracleGapPWitnessFamily Inst OInst,
    ∀ (n : ℕ) (x : Inst n), (M.oracleGap O x % (k : ℤ) ≠ 0) ↔ L n x

/-- Relativized **`InParityP_Oracle O L`** (`⊕P^O`). -/
def InParityP_Oracle {Inst OInst : ℕ → Type} (O : ∀ m : ℕ, OInst m → Bool)
    (L : ∀ n : ℕ, Inst n → Prop) : Prop :=
  InModkP_Oracle 2 O L

/-- Relativized **`InCEqP_Oracle O L`** (`C=P^O`). -/
def InCEqP_Oracle {Inst OInst : ℕ → Type} (O : ∀ m : ℕ, OInst m → Bool)
    (L : ∀ n : ℕ, Inst n → Prop) : Prop :=
  ∃ M : OracleGapPWitnessFamily Inst OInst,
    ∀ (n : ℕ) (x : Inst n), M.oracleGap O x = 0 ↔ L n x

/-- Relativized **`InPP_Oracle O L`** (`PP^O`). -/
def InPP_Oracle {Inst OInst : ℕ → Type} (O : ∀ m : ℕ, OInst m → Bool)
    (L : ∀ n : ℕ, Inst n → Prop) : Prop :=
  ∃ M : OracleGapPWitnessFamily Inst OInst,
    ∀ (n : ℕ) (x : Inst n), 0 < M.oracleGap O x ↔ L n x

/-- Single-query `{0, 1}` unit-signed selector leaf for an `SPP` oracle machine `W_O`:
summing over `Option (Bool × W_O.Witness m)` yields `W_O.gap y` when `b = true` and
`1 - W_O.gap y` when `b = false`. -/
def oracleSelLeaf {OInst : ℕ → Type} (W_O : GapPWitnessFamily OInst) {m : ℕ}
    (y : OInst m) (b : Bool) : Option (Bool × W_O.Witness m) → ℤ
  | none => if b then 0 else 1
  | some (true, u) =>
    if W_O.acc y u = true then (if b then 1 else -1) else 0
  | some (false, u) =>
    if W_O.rej y u = true then (if b then -1 else 1) else 0

/-- Every leaf of `oracleSelLeaf` lies in `{-1, 0, 1}`. -/
theorem isUnitSign_oracleSelLeaf {OInst : ℕ → Type} (W_O : GapPWitnessFamily OInst) {m : ℕ}
    (y : OInst m) (b : Bool) (opt : Option (Bool × W_O.Witness m)) :
    IsUnitSign (oracleSelLeaf W_O y b opt) := by
  cases opt with
  | none =>
    cases b <;> simp [oracleSelLeaf, IsUnitSign]
  | some p =>
    rcases p with ⟨flag, u⟩
    cases flag <;> cases b
    · change IsUnitSign (if W_O.rej y u = true then 1 else 0)
      split_ifs <;> simp [IsUnitSign]
    · change IsUnitSign (if W_O.rej y u = true then -1 else 0)
      split_ifs <;> simp [IsUnitSign]
    · change IsUnitSign (if W_O.acc y u = true then -1 else 0)
      split_ifs <;> simp [IsUnitSign]
    · change IsUnitSign (if W_O.acc y u = true then 1 else 0)
      split_ifs <;> simp [IsUnitSign]

/-- Summing `oracleSelLeaf W_O y b` over all choices yields `W_O.gap y` for `b = true` and
`1 - W_O.gap y` for `b = false`. -/
theorem sum_oracleSelLeaf {OInst : ℕ → Type} (W_O : GapPWitnessFamily OInst) {m : ℕ}
    (y : OInst m) (b : Bool) :
    letI := W_O.fintypeWitness m
    ∑ opt : Option (Bool × W_O.Witness m), oracleSelLeaf W_O y b opt =
      if b then W_O.gap y else 1 - W_O.gap y := by
  let _ := W_O.fintypeWitness m
  rw [Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_bool]
  unfold GapPWitnessFamily.gap oracleSelLeaf
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have h1 : (∑ u : W_O.Witness m, if W_O.acc y u = true then (-1 : ℤ) else 0) =
        -(((Finset.univ : Finset (W_O.Witness m)).filter (fun u => W_O.acc y u = true)).card : ℤ) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      ring
    have h2 : (∑ u : W_O.Witness m, if W_O.rej y u = true then (1 : ℤ) else 0) =
        (((Finset.univ : Finset (W_O.Witness m)).filter (fun u => W_O.rej y u = true)).card : ℤ) := by
      simp [Finset.sum_boole]
    rw [h1, h2]
    ring
  · simp only [↓reduceIte]
    have h1 : (∑ u : W_O.Witness m, if W_O.acc y u = true then (1 : ℤ) else 0) =
        (((Finset.univ : Finset (W_O.Witness m)).filter (fun u => W_O.acc y u = true)).card : ℤ) := by
      simp [Finset.sum_boole]
    have h2 : (∑ u : W_O.Witness m, if W_O.rej y u = true then (-1 : ℤ) else 0) =
        -(((Finset.univ : Finset (W_O.Witness m)).filter (fun u => W_O.rej y u = true)).card : ℤ) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [h1, h2]
    ring

/-- Compiled witness tuple for simulating an adaptive oracle `GapP` machine `M` with an `SPP`
oracle realization `W_O`. -/
abbrev SimOracleWitness {Inst OInst : ℕ → Type} (M : OracleGapPWitnessFamily Inst OInst)
    (W_O : GapPWitnessFamily OInst) (n : ℕ) : Type :=
  M.Witness n ×
  (Fin (M.qCount n) → Bool) ×
  (Fin (M.qCount n) → Option (Bool × W_O.Witness (M.qSize n))) ×
  Bool

/-- Unit-signed leaf evaluator for the compiled oracle-free simulator. -/
def simOracleLeafSign {Inst OInst : ℕ → Type} (M : OracleGapPWitnessFamily Inst OInst)
    (W_O : GapPWitnessFamily OInst) {n : ℕ} (x : Inst n)
    (z : SimOracleWitness M W_O n) : ℤ :=
  let w := z.1
  let b := z.2.1
  let ψ := z.2.2.1
  let signBit := z.2.2.2
  let base : ℤ :=
    if signBit then
      if M.acc x w b = true then 1 else 0
    else
      if M.rej x w b = true then -1 else 0
  base * ∏ r : Fin (M.qCount n), oracleSelLeaf W_O (M.queryAt x w b r) (b r) (ψ r)

/-- Every leaf sign of `simOracleLeafSign` lies in `{-1, 0, 1}`. -/
theorem isUnitSign_simOracleLeafSign {Inst OInst : ℕ → Type}
    (M : OracleGapPWitnessFamily Inst OInst) (W_O : GapPWitnessFamily OInst) {n : ℕ}
    (x : Inst n) (z : SimOracleWitness M W_O n) :
    IsUnitSign (simOracleLeafSign M W_O x z) := by
  unfold simOracleLeafSign
  apply isUnitSign_mul
  · cases z.2.2.2 <;> split_ifs <;> simp [IsUnitSign]
  · exact isUnitSign_prod Finset.univ _ (fun r _ => isUnitSign_oracleSelLeaf W_O _ _ _)

/-- Helper arithmetic bound: polynomial exponent for `SimOracleWitness M W_O n`. -/
private theorem simOracleWitness_card_le {Inst OInst : ℕ → Type}
    (M : OracleGapPWitnessFamily Inst OInst) (W_O : GapPWitnessFamily OInst) (n : ℕ) :
    letI := M.fintypeWitness n
    letI := W_O.fintypeWitness (M.qSize n)
    let C := M.polyC + 1 + M.qPolyC * (3 + W_O.polyC * M.sPolyC ^ W_O.polyD)
    let D := M.polyD + M.qPolyD + M.sPolyD * W_O.polyD
    Fintype.card (SimOracleWitness M W_O n) ≤ 2 ^ (C * (n + 1) ^ D) := by
  let _ := M.fintypeWitness n
  let _ := W_O.fintypeWitness (M.qSize n)
  unfold SimOracleWitness
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_pi, Fintype.card_pi, Fintype.card_bool]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_bool,
    Fintype.card_option, Fintype.card_prod]
  set E_O := W_O.polyC * (M.qSize n + 1) ^ W_O.polyD
  have hWO : Fintype.card (W_O.Witness (M.qSize n)) ≤ 2 ^ E_O := W_O.card_le (M.qSize n)
  have hopt : 2 * Fintype.card (W_O.Witness (M.qSize n)) + 1 ≤ 2 ^ (E_O + 2) := by
    have h1 : 1 ≤ 2 ^ E_O := Nat.one_le_pow E_O 2 (by decide)
    have h2 : 2 * Fintype.card (W_O.Witness (M.qSize n)) + 1 ≤ 2 * 2 ^ E_O + 2 ^ E_O := by omega
    have h3 : 2 * 2 ^ E_O + 2 ^ E_O ≤ 4 * 2 ^ E_O := by omega
    have h4 : 4 * 2 ^ E_O = 2 ^ (E_O + 2) := by
      rw [Nat.pow_add]
      ring
    omega
  have hpow_opt : (2 * Fintype.card (W_O.Witness (M.qSize n)) + 1) ^ M.qCount n ≤
      2 ^ ((E_O + 2) * M.qCount n) := by
    calc
      (2 * Fintype.card (W_O.Witness (M.qSize n)) + 1) ^ M.qCount n
        ≤ (2 ^ (E_O + 2)) ^ M.qCount n := Nat.pow_le_pow_left hopt _
      _ = 2 ^ ((E_O + 2) * M.qCount n) := (Nat.pow_mul 2 _ _).symm
  have hprod :
      Fintype.card (M.Witness n) *
        (2 ^ M.qCount n * ((2 * Fintype.card (W_O.Witness (M.qSize n)) + 1) ^ M.qCount n * 2)) ≤
      2 ^ (M.polyC * (n + 1) ^ M.polyD + 1 + M.qCount n * (E_O + 3)) := by
    have hM := M.card_le n
    have hstep := Nat.mul_le_mul hM
      (Nat.mul_le_mul_left (2 ^ M.qCount n) (Nat.mul_le_mul_right 2 hpow_opt))
    refine le_trans hstep ?_
    have heq :
        2 ^ (M.polyC * (n + 1) ^ M.polyD) *
          (2 ^ M.qCount n * (2 ^ ((E_O + 2) * M.qCount n) * 2)) =
        2 ^ (M.polyC * (n + 1) ^ M.polyD + 1 + M.qCount n * (E_O + 3)) := by
      have h2eq : (2 : ℕ) = 2 ^ 1 := rfl
      conv_lhs => rhs; rhs; rhs; rw [h2eq]
      rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
      congr 1
      ring
    rw [heq]
  refine le_trans hprod (Nat.pow_le_pow_right (by decide) ?_)
  set N := n + 1
  have hNpos : 1 ≤ N := Nat.succ_pos n
  set D := M.polyD + M.qPolyD + M.sPolyD * W_O.polyD
  have hpow_mono : ∀ a b, a ≤ b → N ^ a ≤ N ^ b := fun _ _ hab => Nat.pow_le_pow_right hNpos hab
  have hE_O : E_O ≤ W_O.polyC * M.sPolyC ^ W_O.polyD * N ^ (M.sPolyD * W_O.polyD) := by
    have hqs : (M.qSize n + 1) ^ W_O.polyD ≤ (M.sPolyC * N ^ M.sPolyD) ^ W_O.polyD :=
      Nat.pow_le_pow_left (M.qSize_le n) W_O.polyD
    rw [Nat.mul_pow, ← Nat.pow_mul] at hqs
    calc
      E_O = W_O.polyC * (M.qSize n + 1) ^ W_O.polyD := rfl
      _ ≤ W_O.polyC * (M.sPolyC ^ W_O.polyD * N ^ (M.sPolyD * W_O.polyD)) :=
        Nat.mul_le_mul_left _ hqs
      _ = W_O.polyC * M.sPolyC ^ W_O.polyD * N ^ (M.sPolyD * W_O.polyD) := by ring
  have hE3 : E_O + 3 ≤ (3 + W_O.polyC * M.sPolyC ^ W_O.polyD) * N ^ (M.sPolyD * W_O.polyD) := by
    have h1 : 1 ≤ N ^ (M.sPolyD * W_O.polyD) := one_le_succ_pow n _
    nlinarith
  have hqE : M.qCount n * (E_O + 3) ≤
      (M.qPolyC * (3 + W_O.polyC * M.sPolyC ^ W_O.polyD)) * N ^ D := by
    have h1 : M.qCount n * (E_O + 3) ≤
        (M.qPolyC * N ^ M.qPolyD) *
          ((3 + W_O.polyC * M.sPolyC ^ W_O.polyD) * N ^ (M.sPolyD * W_O.polyD)) :=
      Nat.mul_le_mul (M.qCount_le n) hE3
    have h2 :
        (M.qPolyC * N ^ M.qPolyD) *
          ((3 + W_O.polyC * M.sPolyC ^ W_O.polyD) * N ^ (M.sPolyD * W_O.polyD)) =
        (M.qPolyC * (3 + W_O.polyC * M.sPolyC ^ W_O.polyD)) *
          N ^ (M.qPolyD + M.sPolyD * W_O.polyD) := by
      rw [Nat.pow_add]
      ring
    rw [h2] at h1
    exact le_trans h1 (Nat.mul_le_mul_left _ (hpow_mono _ _ (by omega)))
  have hMpow : M.polyC * N ^ M.polyD ≤ M.polyC * N ^ D :=
    Nat.mul_le_mul_left _ (hpow_mono _ _ (by omega))
  have h1pow : 1 ≤ N ^ D := one_le_succ_pow n D
  calc
    M.polyC * N ^ M.polyD + 1 + M.qCount n * (E_O + 3)
      ≤ M.polyC * N ^ D + N ^ D +
          (M.qPolyC * (3 + W_O.polyC * M.sPolyC ^ W_O.polyD)) * N ^ D := by omega
    _ = (M.polyC + 1 + M.qPolyC * (3 + W_O.polyC * M.sPolyC ^ W_O.polyD)) * N ^ D := by ring

/-- Compiled oracle-free `GapPWitnessFamily` simulating an adaptive `OracleGapPWitnessFamily M`
using an `SPP` oracle realization `W_O`. -/
def compileOracleGapFamily {Inst OInst : ℕ → Type} (M : OracleGapPWitnessFamily Inst OInst)
    (W_O : GapPWitnessFamily OInst) : GapPWitnessFamily Inst where
  Witness n := SimOracleWitness M W_O n
  fintypeWitness n :=
    letI := M.fintypeWitness n
    letI := W_O.fintypeWitness (M.qSize n)
    inferInstance
  polyC := M.polyC + 1 + M.qPolyC * (3 + W_O.polyC * M.sPolyC ^ W_O.polyD)
  polyD := M.polyD + M.qPolyD + M.sPolyD * W_O.polyD
  card_le n := simOracleWitness_card_le M W_O n
  acc x z := decide (simOracleLeafSign M W_O x z = 1)
  rej x z := decide (simOracleLeafSign M W_O x z = -1)

/-- **Master `SPP` Oracle Simulation Theorem (`gapP_oracle_spp_simulation`):**
Whenever `W_O` is an `SPP` realization of Boolean oracle `O` (`W_O.gap y = if O m y then 1 else 0`),
the compiled oracle-free `GapPWitnessFamily` `compileOracleGapFamily M W_O` computes the
**exact same gap** as the adaptive oracle machine `M` with oracle `O` — with **zero**
`H(n)^q` blowup! -/
theorem gapP_oracle_spp_simulation {Inst OInst : ℕ → Type}
    (M : OracleGapPWitnessFamily Inst OInst) (O : ∀ m : ℕ, OInst m → Bool)
    (W_O : GapPWitnessFamily OInst)
    (hWO : ∀ (m : ℕ) (y : OInst m),
      (O m y = true → W_O.gap y = 1) ∧ (O m y ≠ true → W_O.gap y = 0))
    {n : ℕ} (x : Inst n) :
    (compileOracleGapFamily M W_O).gap x = M.oracleGap O x := by
  let _ := M.fintypeWitness n
  let _ := W_O.fintypeWitness (M.qSize n)
  have hWO_eq : ∀ y : OInst (M.qSize n), W_O.gap y = if O (M.qSize n) y = true then 1 else 0 := by
    intro y
    split_ifs with h
    · exact (hWO (M.qSize n) y).1 h
    · exact (hWO (M.qSize n) y).2 h
  have hgap_sum :
      (compileOracleGapFamily M W_O).gap x =
        ∑ z : SimOracleWitness M W_O n, simOracleLeafSign M W_O x z := by
    unfold GapPWitnessFamily.gap compileOracleGapFamily
    dsimp only
    calc
      (((Finset.univ : Finset (SimOracleWitness M W_O n)).filter
          (fun z => decide (simOracleLeafSign M W_O x z = 1) = true)).card : ℤ) -
        (((Finset.univ : Finset (SimOracleWitness M W_O n)).filter
          (fun z => decide (simOracleLeafSign M W_O x z = -1) = true)).card : ℤ)
        = (∑ z : SimOracleWitness M W_O n,
              if simOracleLeafSign M W_O x z = 1 then (1 : ℤ) else 0) -
          (∑ z : SimOracleWitness M W_O n,
              if simOracleLeafSign M W_O x z = -1 then (1 : ℤ) else 0) := by
            simp [Finset.sum_boole]
      _ = ∑ z : SimOracleWitness M W_O n,
            ((if simOracleLeafSign M W_O x z = 1 then (1 : ℤ) else 0) -
             (if simOracleLeafSign M W_O x z = -1 then (1 : ℤ) else 0)) := by
            rw [Finset.sum_sub_distrib]
      _ = ∑ z : SimOracleWitness M W_O n, simOracleLeafSign M W_O x z := by
            refine Finset.sum_congr rfl fun z _ =>
              (unitSign_eq_acc_sub_rej (isUnitSign_simOracleLeafSign M W_O x z)).symm
  rw [hgap_sum]
  unfold SimOracleWitness simOracleLeafSign
  rw [Fintype.sum_prod_type]
  have houter : ∀ w : M.Witness n,
      (∑ p : (Fin (M.qCount n) → Bool) ×
          (Fin (M.qCount n) → Option (Bool × W_O.Witness (M.qSize n))) × Bool,
        (if p.2.2 then (if M.acc x w p.1 = true then (1 : ℤ) else 0)
         else (if M.rej x w p.1 = true then -1 else 0)) *
        ∏ r : Fin (M.qCount n), oracleSelLeaf W_O (M.queryAt x w p.1 r) (p.1 r) (p.2.1 r)) =
      (if M.acc x w (M.trueAnswerAt O x w) = true then (1 : ℤ) else 0) -
      (if M.rej x w (M.trueAnswerAt O x w) = true then (1 : ℤ) else 0) := by
    intro w
    rw [Fintype.sum_prod_type]
    have hfor_b : ∀ b : Fin (M.qCount n) → Bool,
        (∑ q : (Fin (M.qCount n) → Option (Bool × W_O.Witness (M.qSize n))) × Bool,
          (if q.2 then (if M.acc x w b = true then (1 : ℤ) else 0)
           else (if M.rej x w b = true then -1 else 0)) *
          ∏ r : Fin (M.qCount n), oracleSelLeaf W_O (M.queryAt x w b r) (b r) (q.1 r)) =
        ((if M.acc x w b = true then (1 : ℤ) else 0) -
         (if M.rej x w b = true then (1 : ℤ) else 0)) *
        (if b = M.trueAnswerAt O x w then (1 : ℤ) else 0) := by
      intro b
      rw [Fintype.sum_prod_type]
      have hsign : ∀ ψ : Fin (M.qCount n) → Option (Bool × W_O.Witness (M.qSize n)),
          (∑ sb : Bool,
            (if sb then (if M.acc x w b = true then (1 : ℤ) else 0)
             else (if M.rej x w b = true then -1 else 0)) *
            ∏ r : Fin (M.qCount n), oracleSelLeaf W_O (M.queryAt x w b r) (b r) (ψ r)) =
          ((if M.acc x w b = true then (1 : ℤ) else 0) -
           (if M.rej x w b = true then (1 : ℤ) else 0)) *
          ∏ r : Fin (M.qCount n), oracleSelLeaf W_O (M.queryAt x w b r) (b r) (ψ r) := by
        intro ψ
        rw [Fintype.sum_bool]
        simp only [Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> ring
      simp_rw [hsign, ← Finset.mul_sum]
      congr 1
      rw [← Fintype.prod_sum]
      have hprod_sel :
          (∏ r : Fin (M.qCount n),
            ∑ opt : Option (Bool × W_O.Witness (M.qSize n)),
              oracleSelLeaf W_O (M.queryAt x w b r) (b r) opt) =
          ∏ r : Fin (M.qCount n),
            if b r = O (M.qSize n) (M.queryAt x w b r) then (1 : ℤ) else 0 := by
        refine Finset.prod_congr rfl fun r _ => ?_
        rw [sum_oracleSelLeaf W_O (M.queryAt x w b r) (b r), hWO_eq]
        cases hb : b r <;> cases ho : O (M.qSize n) (M.queryAt x w b r) <;> simp
      rw [hprod_sel]
      by_cases heq : b = M.trueAnswerAt O x w
      · simp only [heq, ↓reduceIte]
        apply Finset.prod_eq_one
        intro r _
        have hcons := (answers_consistent_iff_eq_trueAnswerAt M O x w b).mpr heq r
        rw [heq] at hcons
        simp [hcons]
      · simp only [heq, ↓reduceIte]
        have hnotall : ¬ ∀ r, b r = O (M.qSize n) (M.queryAt x w b r) :=
          fun hall => heq ((answers_consistent_iff_eq_trueAnswerAt M O x w b).mp hall)
        have hex : ∃ r : Fin (M.qCount n), b r ≠ O (M.qSize n) (M.queryAt x w b r) := by
          by_contra hall
          apply hnotall
          intro r
          by_contra hne
          exact hall ⟨r, hne⟩
        rcases hex with ⟨r₀, hr₀⟩
        exact Finset.prod_eq_zero (Finset.mem_univ r₀) (by simp [hr₀])
    simp_rw [hfor_b]
    rw [Finset.sum_eq_single (M.trueAnswerAt O x w)]
    · simp
    · intro b _ hne
      simp [hne]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ _))
  simp_rw [houter]
  rw [Finset.sum_sub_distrib]
  unfold OracleGapPWitnessFamily.oracleGap
  simp [Finset.sum_boole]

/-- **Self-Lowness for `SPP` (`spp_oracle_spp_subset_spp`):** `SPP^{SPP} ⊆ SPP`. -/
theorem spp_oracle_spp_subset_spp {Inst OInst : ℕ → Type}
    {O : ∀ m : ℕ, OInst m → Bool} (hO : BoolOracleInSPP O)
    {L : ∀ n : ℕ, Inst n → Prop} (hL : InSPP_Oracle O L) :
    InSPP L := by
  rcases hO with ⟨W_O, hWO⟩
  rcases hL with ⟨M, hM⟩
  refine ⟨compileOracleGapFamily M W_O, fun n x => ?_⟩
  rw [gapP_oracle_spp_simulation M O W_O hWO x]
  exact hM n x

/-- **Lowness of `SPP` for `Mod_k P` (`modkP_oracle_spp_subset_modkP`):**
For every `k ≥ 2`, `Mod_k P^{SPP} ⊆ Mod_k P`. -/
theorem modkP_oracle_spp_subset_modkP {Inst OInst : ℕ → Type} {k : ℕ} (hk : 2 ≤ k)
    {O : ∀ m : ℕ, OInst m → Bool} (hO : BoolOracleInSPP O)
    {L : ∀ n : ℕ, Inst n → Prop} (hL : InModkP_Oracle k O L) :
    InModkP k L := by
  rcases hO with ⟨W_O, hWO⟩
  rcases hL with ⟨M, hM⟩
  let M' := compileOracleGapFamily M W_O
  refine ⟨gapToSharpMod k M', fun n x => ?_⟩
  have hsim : M'.gap x = M.oracleGap O x := gapP_oracle_spp_simulation M O W_O hWO x
  have hmod := gapP_to_sharpP_mod_k hk M' x
  rw [hsim] at hmod
  have hrem_eq : ((gapToSharpMod k M').count x : ℤ) % (k : ℤ) = M.oracleGap O x % (k : ℤ) := hmod
  have hiff : (gapToSharpMod k M').count x % k ≠ 0 ↔ M.oracleGap O x % (k : ℤ) ≠ 0 := by
    constructor <;> intro h <;> omega
  exact hiff.trans (hM n x)

/-- **Lowness of `SPP` for `⊕P` (`parityP_oracle_spp_subset_parityP`):** `⊕P^{SPP} ⊆ ⊕P`. -/
theorem parityP_oracle_spp_subset_parityP {Inst OInst : ℕ → Type}
    {O : ∀ m : ℕ, OInst m → Bool} (hO : BoolOracleInSPP O)
    {L : ∀ n : ℕ, Inst n → Prop} (hL : InParityP_Oracle O L) :
    InParityP L :=
  modkP_oracle_spp_subset_modkP (le_refl 2) hO hL

/-- **Lowness of `SPP` for `C=P` (`cEqP_oracle_spp_subset_cEqP`):** `C=P^{SPP} ⊆ C=P`. -/
theorem cEqP_oracle_spp_subset_cEqP {Inst OInst : ℕ → Type}
    {O : ∀ m : ℕ, OInst m → Bool} (hO : BoolOracleInSPP O)
    {L : ∀ n : ℕ, Inst n → Prop} (hL : InCEqP_Oracle O L) :
    InCEqP L := by
  rcases hO with ⟨W_O, hWO⟩
  rcases hL with ⟨M, hM⟩
  refine ⟨compileOracleGapFamily M W_O, fun n x => ?_⟩
  rw [gapP_oracle_spp_simulation M O W_O hWO x]
  exact hM n x

/-- **Lowness of `SPP` for `PP` (`pp_oracle_spp_subset_pp`):** `PP^{SPP} ⊆ PP`. -/
theorem pp_oracle_spp_subset_pp {Inst OInst : ℕ → Type}
    {O : ∀ m : ℕ, OInst m → Bool} (hO : BoolOracleInSPP O)
    {L : ∀ n : ℕ, Inst n → Prop} (hL : InPP_Oracle O L) :
    InPP L := by
  rcases hO with ⟨W_O, hWO⟩
  rcases hL with ⟨M, hM⟩
  refine ⟨compileOracleGapFamily M W_O, fun n x => ?_⟩
  rw [gapP_oracle_spp_simulation M O W_O hWO x]
  exact hM n x

/-- Boolean Graph Isomorphism oracle `giOracle : ∀ n, GraphPair n → Bool`. -/
def giOracle (n : ℕ) (p : GraphPair n) : Bool :=
  decide (Isomorphic p.1 p.2)

/-- `giOracle` belongs to `BoolOracleInSPP`. -/
theorem giOracle_in_SPP : BoolOracleInSPP giOracle := by
  rcases ak06_gi_in_SPP with ⟨M, hM⟩
  refine ⟨M, fun n p => ?_⟩
  simpa [giOracle, GraphIsomorphismLang] using hM n p

/-- **Flagship Theorem 3 (`ak06_SPP_low_for_SPP_ParityP_CEqP_PP`):**
Every `SPP` oracle — and in particular the Graph Isomorphism oracle `giOracle` — is low for
`SPP`, `⊕P`, `Mod_k P` (`∀ k ≥ 2`), `C=P`, and `PP` (`SPP^{GI} = SPP`, `⊕P^{GI} = ⊕P`,
`Mod_k P^{GI} = Mod_k P`, `C=P^{GI} = C=P`, `PP^{GI} = PP`). -/
theorem ak06_SPP_low_for_SPP_ParityP_CEqP_PP :
    (∀ {Inst : ℕ → Type} {L : ∀ n : ℕ, Inst n → Prop},
      InSPP_Oracle giOracle L → InSPP L) ∧
    (∀ {Inst : ℕ → Type} {L : ∀ n : ℕ, Inst n → Prop},
      InParityP_Oracle giOracle L → InParityP L) ∧
    (∀ {Inst : ℕ → Type} {k : ℕ}, 2 ≤ k → ∀ {L : ∀ n : ℕ, Inst n → Prop},
      InModkP_Oracle k giOracle L → InModkP k L) ∧
    (∀ {Inst : ℕ → Type} {L : ∀ n : ℕ, Inst n → Prop},
      InCEqP_Oracle giOracle L → InCEqP L) ∧
    (∀ {Inst : ℕ → Type} {L : ∀ n : ℕ, Inst n → Prop},
      InPP_Oracle giOracle L → InPP L) :=
  ⟨fun h => spp_oracle_spp_subset_spp giOracle_in_SPP h,
   fun h => parityP_oracle_spp_subset_parityP giOracle_in_SPP h,
   fun {_} {_} hk {_} h => modkP_oracle_spp_subset_modkP hk giOracle_in_SPP h,
   fun h => cEqP_oracle_spp_subset_cEqP giOracle_in_SPP h,
   fun h => pp_oracle_spp_subset_pp giOracle_in_SPP h⟩

/-! ## Section 3: Deterministic `≤_T^p` Closure and `NP`-Hardness Collapse Consequences -/

/-- A deterministic polynomial-query adaptive Turing reduction `PolyTuringRed L O` from a
language `L` to a Boolean oracle `O`: an `OracleGapPWitnessFamily` with singleton path space
`Witness n = Unit` and `rej = false` whose single path accepts iff `L n x`. -/
def PolyTuringRed {Inst OInst : ℕ → Type} (L : ∀ n : ℕ, Inst n → Prop)
    (O : ∀ m : ℕ, OInst m → Bool) : Prop :=
  ∃ M : OracleGapPWitnessFamily Inst OInst,
    (∀ n, M.Witness n = Unit) ∧
    (∀ {n} (x : Inst n) w b, M.rej x w b = false) ∧
    ∀ (n : ℕ) (x : Inst n),
      (L n x → M.oracleGap O x = 1) ∧ (¬ L n x → M.oracleGap O x = 0)

/-- Any deterministic polynomial-time Turing reduction `L ≤_T^p O` is a special case of
`InSPP_Oracle O L`. -/
theorem polyTuringRed_imp_inSPP_Oracle {Inst OInst : ℕ → Type}
    {L : ∀ n : ℕ, Inst n → Prop} {O : ∀ m : ℕ, OInst m → Bool}
    (hred : PolyTuringRed L O) :
    InSPP_Oracle O L := by
  rcases hred with ⟨M, _, _, hgap⟩
  exact ⟨M, hgap⟩

/-- `SPP` is closed downward under deterministic polynomial-time Turing reductions `≤_T^p`. -/
theorem spp_closed_under_polyTuringRed {Inst OInst : ℕ → Type}
    {L : ∀ n : ℕ, Inst n → Prop} {O : ∀ m : ℕ, OInst m → Bool}
    (hO : BoolOracleInSPP O) (hred : PolyTuringRed L O) :
    InSPP L :=
  spp_oracle_spp_subset_spp hO (polyTuringRed_imp_inSPP_Oracle hred)

/-- Sized-family `InP`: decidable by a Boolean decider `dec : ∀ n, Inst n → Bool`. -/
def InP {Inst : ℕ → Type} (L : ∀ n : ℕ, Inst n → Prop) : Prop :=
  ∃ dec : ∀ n : ℕ, Inst n → Bool, ∀ (n : ℕ) (x : Inst n), dec n x = true ↔ L n x

/-- Every `InP` language lies in `InSPP` (via a 1-path `Unit` witness family). -/
theorem inP_subset_inSPP {Inst : ℕ → Type} {L : ∀ n : ℕ, Inst n → Prop} (hL : InP L) :
    InSPP L := by
  rcases hL with ⟨dec, hdec⟩
  let M : GapPWitnessFamily Inst :=
    { Witness := fun _ => Unit
      fintypeWitness := fun _ => inferInstance
      polyC := 0
      polyD := 0
      card_le := fun _ => by simp
      acc := fun {n} x _ => dec n x
      rej := fun _ _ => false }
  refine ⟨M, fun n x => ?_⟩
  have hgap : M.gap x = if dec n x = true then 1 else 0 := by
    unfold GapPWitnessFamily.gap M
    dsimp only
    by_cases hdx : dec n x = true
    · simp [hdx]
    · simp [hdx]
  rw [hgap]
  constructor
  · intro hx; simp [(hdec n x).mpr hx]
  · intro hnot
    have hf : dec n x ≠ true := fun ht => hnot ((hdec n x).mp ht)
    simp [hf]

/-- Sized-family `InNP_Oracle O L`: `L` is accepted by an existential polynomial-witness
machine querying Boolean oracle `O`. -/
def InNP_Oracle {Inst OInst : ℕ → Type} (O : ∀ m : ℕ, OInst m → Bool)
    (L : ∀ n : ℕ, Inst n → Prop) : Prop :=
  ∃ M : OracleGapPWitnessFamily Inst OInst,
    ∀ (n : ℕ) (x : Inst n),
      L n x ↔ ∃ w : M.Witness n, M.acc x w (M.trueAnswerAt O x w) = true

/-- Sized-family `InNP L`: `InNP_Oracle` with the trivial constant-`false` oracle. -/
def InNP {Inst : ℕ → Type} (L : ∀ n : ℕ, Inst n → Prop) : Prop :=
  InNP_Oracle (OInst := fun _ => Unit) (fun _ _ => false) L

/-- Inductive Polynomial Hierarchy tower `InSigmaP k L` over a fixed instance family `Inst`:
`Σ_0^P = P` and `Σ_{k+1}^P = NP^{Σ_k^P}` (parameterized by an oracle `O ∈ Σ_k^P`). -/
inductive InSigmaP {Inst : ℕ → Type} : ℕ → (∀ n : ℕ, Inst n → Prop) → Prop
  | zero {L : ∀ n : ℕ, Inst n → Prop} : InP L → InSigmaP 0 L
  | succ {k : ℕ} {O : ∀ m : ℕ, Inst m → Bool} {L : ∀ n : ℕ, Inst n → Prop} :
      InSigmaP k (fun m y => O m y = true) → InNP_Oracle O L → InSigmaP (k + 1) L

/-- Union of all levels of the Polynomial Hierarchy: `InPH L ↔ ∃ k, InSigmaP k L`. -/
def InPH {Inst : ℕ → Type} (L : ∀ n : ℕ, Inst n → Prop) : Prop :=
  ∃ k : ℕ, InSigmaP k L

/-- **Collapse Consequence (`ak06_np_reduces_gi_implies_ph_in_spp`):**
1. If every `NP` language polynomial-time Turing-reduces to `GI` (`PolyTuringRed L giOracle`),
   then **`NP ⊆ SPP ⊆ ⊕P ∩ (⋂_{k ≥ 2} Mod_k P)`**.
2. If relativized `NP^O` reduces into `SPP^O` for every `SPP` oracle `O` (as follows whenever
   `GI` is relativizing `NP`-hard under `≤_T^p`), then by induction on `k`, the **entire
   Polynomial Hierarchy collapses into `SPP`**: **`PH ⊆ SPP ⊆ ⊕P`**. -/
theorem ak06_np_reduces_gi_implies_ph_in_spp :
    ((∀ {Inst : ℕ → Type} {L : ∀ n : ℕ, Inst n → Prop},
        InNP L → PolyTuringRed L giOracle) →
      ∀ {Inst : ℕ → Type} {L : ∀ n : ℕ, Inst n → Prop},
        InNP L → InSPP L ∧ InParityP L ∧ (∀ k, 2 ≤ k → InModkP k L)) ∧
    ((∀ {Inst : ℕ → Type} {O : ∀ m : ℕ, Inst m → Bool},
        BoolOracleInSPP O →
        ∀ {L : ∀ n : ℕ, Inst n → Prop}, InNP_Oracle O L → InSPP_Oracle O L) →
      ∀ {Inst : ℕ → Type} {L : ∀ n : ℕ, Inst n → Prop},
        InPH L → InSPP L ∧ InParityP L ∧ (∀ k, 2 ≤ k → InModkP k L)) := by
  constructor
  · intro hnp Inst L hL
    have hspp : InSPP L := spp_closed_under_polyTuringRed giOracle_in_SPP (hnp hL)
    exact ⟨hspp, spp_subset_parityP hspp, fun k hk => spp_subset_modkP hspp hk⟩
  · intro hrel Inst L ⟨k, hk⟩
    have hspp : InSPP L := by
      induction hk with
      | zero hP => exact inP_subset_inSPP hP
      | succ _ hNP ih => exact spp_oracle_spp_subset_spp ih (hrel ih hNP)
    exact ⟨hspp, spp_subset_parityP hspp, fun m hm => spp_subset_modkP hspp hm⟩

/-! ## Section 4: Sharpness Separations (`LWPP` vs. `SPP` and Unreduced Isomorphism Counts) -/

/-- Doubles any `GapPWitnessFamily` by pairing witnesses with `Bool`, multiplying its gap by `2`
(an explicit `LWPP` machine with even gap target `h(n) = 2`). -/
def doubleGapFamily {Inst : ℕ → Type} (M : GapPWitnessFamily Inst) :
    GapPWitnessFamily Inst where
  Witness n := M.Witness n × Bool
  fintypeWitness n := letI := M.fintypeWitness n; inferInstance
  polyC := M.polyC + 1
  polyD := M.polyD
  card_le n := by
    let _ := M.fintypeWitness n
    rw [Fintype.card_prod, Fintype.card_bool]
    have h1 : Fintype.card (M.Witness n) * 2 ≤ 2 ^ (M.polyC * (n + 1) ^ M.polyD) * 2 :=
      Nat.mul_le_mul_right 2 (M.card_le n)
    have h2 : 2 ^ (M.polyC * (n + 1) ^ M.polyD) * 2 = 2 ^ (M.polyC * (n + 1) ^ M.polyD + 1) := by
      rw [Nat.pow_succ]
    rw [h2] at h1
    have hexp : M.polyC * (n + 1) ^ M.polyD + 1 ≤ (M.polyC + 1) * (n + 1) ^ M.polyD := by
      have hp := one_le_succ_pow n M.polyD
      rw [Nat.add_mul, one_mul]
      omega
    exact le_trans h1 (Nat.pow_le_pow_right (by decide) hexp)
  acc x p := M.acc x p.1
  rej x p := M.rej x p.1

/-- `doubleGapFamily M` has gap exactly `2 * M.gap x`. -/
theorem doubleGapFamily_gap {Inst : ℕ → Type} (M : GapPWitnessFamily Inst) {n : ℕ}
    (x : Inst n) :
    (doubleGapFamily M).gap x = 2 * M.gap x := by
  let _ := M.fintypeWitness n
  unfold GapPWitnessFamily.gap doubleGapFamily
  dsimp only
  have hcard : ∀ (P : M.Witness n → Bool),
      ((Finset.univ : Finset (M.Witness n × Bool)).filter (fun p => P p.1 = true)).card =
      2 * ((Finset.univ : Finset (M.Witness n)).filter (fun w => P w = true)).card := by
    intro P
    have hset :
        (Finset.univ : Finset (M.Witness n × Bool)).filter (fun p => P p.1 = true) =
        ((Finset.univ : Finset (M.Witness n)).filter (fun w => P w = true)) ×ˢ
          (Finset.univ : Finset Bool) := by
      ext ⟨w, b⟩
      simp
    rw [hset, Finset.card_product, Finset.card_univ, Fintype.card_bool, mul_comm]
  rw [hcard (M.acc x), hcard (M.rej x)]
  push_cast
  ring

/-- **Sharpness 1 (`lwpp_even_gap_fails_mod2_vs_spp`):**
Even though `GI` has an `LWPP` functional with constant even target `h(n) = 2 ≠ 0`
(`doubleGapFamily ak06GIGapFamily`), its gap vanishes identically modulo `2` on **every**
instance (`gap % 2 = 0`), completely failing to distinguish `GI` from `co-GI` in `⊕P`.
By contrast, `SPP`'s `{0, 1}` gap (`ak06GIGapFamily`) distinguishes `GI` from `co-GI` modulo
**every** integer `k ≥ 2` simultaneously (including `k = 2` and composite `k = 6`). -/
theorem lwpp_even_gap_fails_mod2_vs_spp :
    (∀ (n : ℕ) (p : GraphPair n),
      (GraphIsomorphismLang n p → (doubleGapFamily ak06GIGapFamily).gap p = 2) ∧
      (¬ GraphIsomorphismLang n p → (doubleGapFamily ak06GIGapFamily).gap p = 0) ∧
      (doubleGapFamily ak06GIGapFamily).gap p % 2 = 0) ∧
    (∀ (k : ℕ), 2 ≤ k → ∀ (n : ℕ) (p : GraphPair n),
      (ak06GIGapFamily.gap p % (k : ℤ) ≠ 0) ↔ GraphIsomorphismLang n p) := by
  constructor
  · intro n p
    rw [doubleGapFamily_gap, ak06GIGapFamily_gap_eq]
    obtain ⟨hpos, hneg⟩ := ak06_F_SPP_iff_isomorphic p.1 p.2
    refine ⟨fun h => by rw [hpos h]; norm_num, fun h => by rw [hneg h]; norm_num, ?_⟩
    omega
  · intro k hk n p
    rw [ak06GIGapFamily_gap_eq]
    obtain ⟨hpos, hneg⟩ := ak06_F_SPP_iff_isomorphic p.1 p.2
    by_cases hp : GraphIsomorphismLang n p
    · rw [hpos hp]
      have hrem : (1 : ℤ) % (k : ℤ) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
      simp [hrem, hp]
    · rw [hneg hp]
      simp [hp]

/-! ## Section 5: Concrete `n = 3` and `n = 4` Graphs and Kernel-Checked `decide` Witnesses -/

/-- Complete graph `K_3` on `Fin 3` (`|Aut(K_3)| = 6`). -/
def graphK3 : Graph 3 where
  adj u v := decide (u ≠ v)
  symm u v := by revert u v; decide
  loopless u := by revert u; decide

/-- Path graph `P_3` (`0 - 1 - 2`) on `Fin 3` (`|Aut(P_3)| = 2`). -/
def graphP3 : Graph 3 where
  adj u v := (u.val == 0 && v.val == 1) || (u.val == 1 && v.val == 0) ||
             (u.val == 1 && v.val == 2) || (u.val == 2 && v.val == 1)
  symm u v := by revert u v; decide
  loopless u := by revert u; decide

/-- Relabeled path graph `P_3'` (`0 - 2 - 1`) on `Fin 3`, isomorphic to `graphP3`. -/
def graphP3Relabel : Graph 3 where
  adj u v := (u.val == 0 && v.val == 2) || (u.val == 2 && v.val == 0) ||
             (u.val == 2 && v.val == 1) || (u.val == 1 && v.val == 2)
  symm u v := by revert u v; decide
  loopless u := by revert u; decide

/-- Empty graph `E_3` on `Fin 3` (`|Aut(E_3)| = 6`). -/
def graphE3 : Graph 3 where
  adj _ _ := false
  symm _ _ := rfl
  loopless _ := rfl

/-- 4-cycle graph `C_4` (`0 - 1 - 2 - 3 - 0`) on `Fin 4` (`|Aut(C_4)| = 8`, dihedral `D_4`). -/
def graphC4 : Graph 4 where
  adj u v :=
    (u.val == 0 && v.val == 1) || (u.val == 1 && v.val == 0) ||
    (u.val == 1 && v.val == 2) || (u.val == 2 && v.val == 1) ||
    (u.val == 2 && v.val == 3) || (u.val == 3 && v.val == 2) ||
    (u.val == 3 && v.val == 0) || (u.val == 0 && v.val == 3)
  symm u v := by revert u v; decide
  loopless u := by revert u; decide

/-- Relabeled 4-cycle graph `C_4'` (`0 - 2 - 1 - 3 - 0`) on `Fin 4`, isomorphic to `graphC4`. -/
def graphC4Relabel : Graph 4 where
  adj u v :=
    (u.val == 0 && v.val == 2) || (u.val == 2 && v.val == 0) ||
    (u.val == 2 && v.val == 1) || (u.val == 1 && v.val == 2) ||
    (u.val == 1 && v.val == 3) || (u.val == 3 && v.val == 1) ||
    (u.val == 3 && v.val == 0) || (u.val == 0 && v.val == 3)
  symm u v := by revert u v; decide
  loopless u := by revert u; decide

/-- Star graph `K_{1,3}` centered at vertex `0` on `Fin 4` (`|Aut(K_{1,3})| = 6`,
non-isomorphic to `graphC4`). -/
def graphK13 : Graph 4 where
  adj u v :=
    (u.val == 0 && v.val != 0) || (v.val == 0 && u.val != 0)
  symm u v := by revert u v; decide
  loopless u := by revert u; decide

/-- **Sharpness 2 (`non_coset_reduced_iso_vanishes_mod2_mod3`):**
Without canonical coset minimization (`isCosetMin`), `K_3` has `6` automorphisms (`6 % 2 = 0`
and `6 % 3 = 0`), vanishing identically in both `⊕P` and `Mod_3 P`; with `isCosetMin`,
`isoMinCount K_3 K_3 (trueCanonicalSGS K_3) = 1` and `F_SPP K_3 K_3 = 1`. -/
theorem non_coset_reduced_iso_vanishes_mod2_mod3 :
    countPerms (isIso graphK3 graphK3) = 6 ∧
    countPerms (isIso graphK3 graphK3) % 2 = 0 ∧
    countPerms (isIso graphK3 graphK3) % 3 = 0 ∧
    isoMinCount graphK3 graphK3 (trueCanonicalSGS graphK3) = 1 ∧
    F_SPP graphK3 graphK3 = 1 := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  rw [← F_SPP_exec_eq_F_SPP]
  decide

/-- **Kernel-Checked `decide` Witnesses for `n = 3` (`ak06_n3_decide_witnesses`):**
Verifies automorphism orders (`|Aut(K_3)| = 6`, `|Aut(P_3)| = 2`, `|Aut(E_3)| = 6`),
canonicality of `trueCanonicalSGS`, `cFull = 1` at `trueCanonicalSGS` vs `cFull = 0` at the
proper subgroup `emptySGSTable 3`, and exact `F_SPP ∈ {0, 1}` values on `(K_3, K_3)`,
`(P_3, P_3')`, `(K_3, P_3)`, and `(P_3, E_3)`. -/
theorem ak06_n3_decide_witnesses :
    countPerms (isAut graphK3) = 6 ∧
    countPerms (isAut graphP3) = 2 ∧
    countPerms (isAut graphE3) = 6 ∧
    isCanonicalSGSTable (trueCanonicalSGS graphK3) graphK3 = true ∧
    isCanonicalSGSTable (trueCanonicalSGS graphP3) graphP3 = true ∧
    cFull graphK3 (trueCanonicalSGS graphK3) = 1 ∧
    cFull graphK3 (emptySGSTable 3) = 0 ∧
    cFull graphP3 (trueCanonicalSGS graphP3) = 1 ∧
    cFull graphP3 (emptySGSTable 3) = 0 ∧
    F_SPP graphK3 graphK3 = 1 ∧
    F_SPP graphP3 graphP3Relabel = 1 ∧
    F_SPP graphK3 graphP3 = 0 ∧
    F_SPP graphP3 graphE3 = 0 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← cFullExec_eq_cFull]; decide
  · rw [← cFullExec_eq_cFull]; decide
  · rw [← cFullExec_eq_cFull]; decide
  · rw [← cFullExec_eq_cFull]; decide
  · rw [← F_SPP_exec_eq_F_SPP]; decide
  · rw [← F_SPP_exec_eq_F_SPP]; decide
  · rw [← F_SPP_exec_eq_F_SPP]; decide
  · rw [← F_SPP_exec_eq_F_SPP]; decide

/-- **Kernel-Checked `decide` Witnesses for `n = 4` (`ak06_n4_decide_witnesses`):**
Verifies dihedral `C_4` (`|Aut(C_4)| = 8`) vs star `K_{1,3}` (`|Aut(K_{1,3})| = 6`),
canonicality of `trueCanonicalSGS`, `cFull = 1` at `trueCanonicalSGS` vs `cFull = 0` at
`emptySGSTable 4`, `isoMinCount C_4 C_4' = 1`, `isoMinCount C_4 K_{1,3} = 0`, and exact
`F_SPP` values `F_SPP C_4 C_4 = 1`, `F_SPP C_4 C_4' = 1`, `F_SPP C_4 K_{1,3} = 0`. -/
theorem ak06_n4_decide_witnesses :
    countPerms (isAut graphC4) = 8 ∧
    countPerms (isAut graphK13) = 6 ∧
    isCanonicalSGSTable (trueCanonicalSGS graphC4) graphC4 = true ∧
    isCanonicalSGSTable (trueCanonicalSGS graphK13) graphK13 = true ∧
    cFull graphC4 (trueCanonicalSGS graphC4) = 1 ∧
    cFull graphC4 (emptySGSTable 4) = 0 ∧
    cFull graphK13 (trueCanonicalSGS graphK13) = 1 ∧
    cFull graphK13 (emptySGSTable 4) = 0 ∧
    isoMinCount graphC4 graphC4Relabel (trueCanonicalSGS graphC4) = 1 ∧
    isoMinCount graphC4 graphK13 (trueCanonicalSGS graphC4) = 0 ∧
    F_SPP graphC4 graphC4 = 1 ∧
    F_SPP graphC4 graphC4Relabel = 1 ∧
    F_SPP graphC4 graphK13 = 0 := by
  refine ⟨by decide, by decide, by decide, by decide,
    ?_, ?_, ?_, ?_, by decide, by decide, ?_, ?_, ?_⟩
  · rw [← cFullExec_eq_cFull]; decide
  · rw [← cFullExec_eq_cFull]; decide
  · rw [← cFullExec_eq_cFull]; decide
  · rw [← cFullExec_eq_cFull]; decide
  · rw [← F_SPP_exec_eq_F_SPP]; decide
  · rw [← F_SPP_exec_eq_F_SPP]; decide
  · rw [← F_SPP_exec_eq_F_SPP]; decide

/-! ## Section 6: Core Arvind–Kurur (2006) Package -/

/-- Unified core theorem package bundling the complete Arvind–Kurur (2006) `GI ∈ SPP` stack:
Schreier–Sims closure & greedy `O(n²)` coset minimization, unique canonical SGS table
`trueCanonicalSGS`, exact `{0, 1}` completeness indicator `cFull`, `GI ∈ SPP`, `⊕P` and
`∀ k ≥ 2, Mod_k P` containments, `SPP` / `GI` self-lowness, `NP`-hardness collapse
consequences, sharpness separations, and kernel-checked `n = 3, 4` witnesses. -/
structure ArvindKurur06CorePackage : Prop where
  -- Unique greedy left-coset minimization on every closed SGS table.
  unique_coset_min :
    ∀ {n : ℕ} (T : SGSTable n) (G : Graph n), isClosedSGS T G = true →
      ∀ (m : ℕ) (π : Equiv.Perm (Fin n)),
        ∃! σ : Equiv.Perm (Fin n),
          (∃ h, inGenSetFrom T m h ∧ σ = π * h) ∧ isCosetMin T m σ = true
  -- Existence and uniqueness of `trueCanonicalSGS G` at full `Aut(G)`.
  unique_canonical_sgs :
    ∀ {n : ℕ} (G : Graph n) (T : SGSTable n),
      T = trueCanonicalSGS G ↔
        isCanonicalSGSTable T G = true ∧
        ∀ π : Equiv.Perm (Fin n), inGenSetFrom T 0 π ↔ isAut G π = true
  -- Exact `{0, 1}` completeness indicator dichotomy.
  cFull_dichotomy :
    ∀ {n : ℕ} (G : Graph n) (T : SGSTable n), isCanonicalSGSTable T G = true →
      cFull G T = if T = trueCanonicalSGS G then 1 else 0
  -- Exact `{0, 1}` `F_SPP` functional dichotomy and `GI ∈ SPP`.
  gi_in_spp :
    (∀ {n : ℕ} (G₀ G₁ : Graph n), F_SPP G₀ G₁ = if Isomorphic G₀ G₁ then 1 else 0) ∧
    InSPP GraphIsomorphismLang
  -- `GI, co-GI ∈ SPP ∩ ⊕P ∩ (⋂_{k ≥ 2} Mod_k P) ∩ C=P ∩ PP`.
  modular_containments :
    InSPP GraphNonIsomorphismLang ∧
    InParityP GraphIsomorphismLang ∧
    (∀ k : ℕ, 2 ≤ k → InModkP k GraphIsomorphismLang) ∧
    InCEqP GraphIsomorphismLang ∧
    InPP GraphIsomorphismLang
  -- Lowness of `GI` for `SPP`, `⊕P`, `Mod_k P` (`k ≥ 2`), `C=P`, and `PP`.
  gi_lowness :
    (∀ {Inst : ℕ → Type} {L : ∀ n : ℕ, Inst n → Prop},
      InSPP_Oracle giOracle L → InSPP L) ∧
    (∀ {Inst : ℕ → Type} {L : ∀ n : ℕ, Inst n → Prop},
      InParityP_Oracle giOracle L → InParityP L) ∧
    (∀ {Inst : ℕ → Type} {k : ℕ}, 2 ≤ k → ∀ {L : ∀ n : ℕ, Inst n → Prop},
      InModkP_Oracle k giOracle L → InModkP k L) ∧
    (∀ {Inst : ℕ → Type} {L : ∀ n : ℕ, Inst n → Prop},
      InCEqP_Oracle giOracle L → InCEqP L) ∧
    (∀ {Inst : ℕ → Type} {L : ∀ n : ℕ, Inst n → Prop},
      InPP_Oracle giOracle L → InPP L)
  -- Sharpness separations and executable `n = 3, 4` witnesses.
  sharpness_and_witnesses :
    (countPerms (isIso graphK3 graphK3) = 6 ∧ F_SPP graphK3 graphK3 = 1) ∧
    (countPerms (isAut graphC4) = 8 ∧ F_SPP graphC4 graphC4Relabel = 1 ∧
      F_SPP graphC4 graphK13 = 0)

/-- Unconditional instantiation of `ArvindKurur06CorePackage`. -/
theorem arvind_kurur_06_core_package : ArvindKurur06CorePackage where
  unique_coset_min := fun {_} _ _ hclosed m π => unique_isCosetMin_in_left_coset hclosed m π
  unique_canonical_sgs := fun {_} G T => ak06_unique_full_canonical_sgs G T
  cFull_dichotomy := fun {_} G T hcan => ak06_sgs_complete_gap_zero_one G T hcan
  gi_in_spp := ⟨fun {_} G₀ G₁ => ak06_F_SPP_exact_zero_one G₀ G₁, ak06_gi_in_SPP⟩
  modular_containments :=
    ⟨ak06_gi_in_parityP_and_all_modkP.2.1,
     ak06_gi_in_parityP_and_all_modkP.2.2.1,
     fun k hk => (ak06_gi_in_parityP_and_all_modkP.2.2.2.2.1 k hk).1,
     ak06_gi_in_parityP_and_all_modkP.2.2.2.2.2.1,
     ak06_gi_in_parityP_and_all_modkP.2.2.2.2.2.2.2.1⟩
  gi_lowness := ak06_SPP_low_for_SPP_ParityP_CEqP_PP
  sharpness_and_witnesses :=
    ⟨⟨non_coset_reduced_iso_vanishes_mod2_mod3.1,
      non_coset_reduced_iso_vanishes_mod2_mod3.2.2.2.2⟩,
     ⟨ak06_n4_decide_witnesses.1,
      ak06_n4_decide_witnesses.2.2.2.2.2.2.2.2.2.2.2.1,
      ak06_n4_decide_witnesses.2.2.2.2.2.2.2.2.2.2.2.2⟩⟩

end PNP.AK06ParityModPAndLownessTheorem
