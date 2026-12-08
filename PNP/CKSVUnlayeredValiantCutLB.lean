/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CKSVPowerSumZeroDimCore
import PNP.WeaklySkewAndABPEquivCore
import Mathlib.Data.Nat.Log

/-!
# Unlayered Topological Algebraic Branching Programs & Valiant MSB Cut Lower Bounds

This module formalizes the unlayered general-ABP depth-reduction lower bound from
Prashanth Chatterjee, Mrinal Kumar, Adrian She, and Ben Lee Volk
(*Comput. Complex.* **31**(2):8, 2022, `doi:10.1007/s00037-022-00223-8`; prelim. *CCC* 2020,
`doi:10.4230/LIPIcs.CCC.2020.2`, *"Quadratic Lower Bounds for Algebraic Branching Programs and
Formulas"*):

1. **Valiant (1977) MSB Bit-Bucket Depth Reduction (`Section 1`):**
   - Defines `msbDiff u v m`, the highest bit index `< m` where `u < v < 2^m` differ, proves that
     any strictly increasing topological chain whose steps land in a set `S` of `s` bit positions
     has length at most `2^s` vertices (`2^s - 1` edges), and proves greedy minimum-subset bucket
     selection (`exists_light_bit_buckets`): dropping the `r ≤ m` lightest MSB buckets removes
     `m * |E_cut| ≤ r * |E|` edges while bounding surviving path length by `2^(m - r) - 1`.
2. **Unlayered Topological Degree-`Δ` ABPs & Reverse-Order Cut Propagation (`Section 2`):**
   - Defines `UnlayeredPolyABP F n Δ`, proves longest-path DAG depth contraction
     (`dagDepth_strict_mono`, `dagDepth_le_edges`), and executes exact reverse topological edge-cut
     constant propagation (`unlayeredABP_edge_cut_decomp`): cutting edges `E_cut` whose complement
     `E_rem` has max path length `≤ L` expresses `A.toMvPoly = R + ∑ e ∈ E_cut, A_e * B_e` with
     `R.totalDegree ≤ (L + 1) * Δ` and `A_e(0) = B_e(0) = 0`.
3. **Unlayered `Ω(n log n / (log log n + log Δ))` Lower Bounds & Standard `ABP` Bridge (`Section 3`):**
   - Combines `zero_dim_powerSum_decomp_lb`, Valiant MSB bucket reduction, and DAG depth contraction
     to prove **`cksv_unlayered_valiant_cut_abp_lb`**: over any field `F` with `(n : F) ≠ 0`,
     `4 ≤ n`, and `1 ≤ Δ < n`, any well-formed unlayered `UnlayeredPolyABP F n Δ` computing
     `powerSumPoly F n n` obeys
     `n * Nat.log 2 n ≤ 2 * (Nat.log 2 (Nat.log 2 n) + Nat.log 2 Δ + 5) * A.edges.length`.
   - Embeds `WeaklySkewAndABPEquivCore.ABP F n` (`Δ = 1`) into `UnlayeredPolyABP F n 1`
     (`cksv_unlayered_standard_abp_lb`) and verifies finite Valiant-cut parameters via `decide`.
-/

namespace PNP.CKSVUnlayeredValiantCutLB

open scoped BigOperators
open PNP.CKSVPowerSumZeroDimCore
open PNP.WeaklySkewAndABPEquivCore

/-! ## Section 1: Valiant MSB Bit-Bucket Depth Reduction & Light-Bucket Selection -/

/-- Highest bit index `< m` at which natural numbers `u` and `v` differ in binary prefix. -/
def msbDiff (u v : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => if u / 2 ^ m ≠ v / 2 ^ m then m else msbDiff u v m

/-- Fundamental specification of `msbDiff u v m` whenever `u ≠ v` and `u / 2^m = v / 2^m`. -/
theorem msbDiff_spec (u v : Nat) :
    ∀ m : Nat, u ≠ v → u / 2 ^ m = v / 2 ^ m →
      msbDiff u v m < m ∧
      u / 2 ^ (msbDiff u v m + 1) = v / 2 ^ (msbDiff u v m + 1) ∧
      u / 2 ^ (msbDiff u v m) ≠ v / 2 ^ (msbDiff u v m)
  | 0, hne, heq => by
      rw [Nat.pow_zero, Nat.div_one, Nat.div_one] at heq
      exact absurd heq hne
  | m + 1, hne, heq => by
      dsimp only [msbDiff]
      split_ifs with hdiv
      · exact ⟨Nat.lt_succ_self m, heq, hdiv⟩
      · push Not at hdiv
        obtain ⟨h1, h2, h3⟩ := msbDiff_spec u v m hne hdiv
        exact ⟨Nat.lt_succ_of_lt h1, h2, h3⟩

/-- Convenience specialization of `msbDiff_spec` for `u < v < 2 ^ m`. -/
theorem msbDiff_spec_of_lt {u v m : Nat} (huv : u < v) (hvm : v < 2 ^ m) :
    msbDiff u v m < m ∧
    u / 2 ^ (msbDiff u v m + 1) = v / 2 ^ (msbDiff u v m + 1) ∧
    u / 2 ^ (msbDiff u v m) ≠ v / 2 ^ (msbDiff u v m) := by
  have hum : u < 2 ^ m := Nat.lt_trans huv hvm
  exact msbDiff_spec u v m (Nat.ne_of_lt huv)
    (by rw [Nat.div_eq_of_lt hum, Nat.div_eq_of_lt hvm])

private theorem div_pow_eq_of_le {u v b k : Nat} (hbk : b ≤ k)
    (h : u / 2 ^ b = v / 2 ^ b) : u / 2 ^ k = v / 2 ^ k := by
  have hk : k = b + (k - b) := by omega
  rw [hk, pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, h]

private theorem half_div_eq_bits {u v b : Nat} (huv : u < v)
    (heq : u / 2 ^ (b + 1) = v / 2 ^ (b + 1)) (hne : u / 2 ^ b ≠ v / 2 ^ b) :
    (u / 2 ^ b) % 2 = 0 ∧ (v / 2 ^ b) % 2 = 1 := by
  have hle : u / 2 ^ b ≤ v / 2 ^ b := Nat.div_le_div_right (le_of_lt huv)
  have hq : (u / 2 ^ b) / 2 = (v / 2 ^ b) / 2 := by
    simpa [pow_succ, Nat.div_div_eq_div_mul] using heq
  omega

private theorem isChain_tail_mono_bit {m b : Nat} {S : Finset Nat}
    (hstep : ∀ u v : Nat, u < 2 ^ m → v < 2 ^ m → u < v → msbDiff u v m ∈ S →
      (u / 2 ^ b) % 2 ≤ (v / 2 ^ b) % 2) :
    ∀ {xs : List Nat} {a : Nat},
      (∀ v ∈ a :: xs, v < 2 ^ m) →
      (a :: xs).IsChain (fun u v => u < v ∧ msbDiff u v m ∈ S) →
      ∀ c ∈ xs, (a / 2 ^ b) % 2 ≤ (c / 2 ^ b) % 2
  | [], _, _, _, _, hc => by simp at hc
  | d :: tl, a, hlt, hch, c, hc => by
      have had := (List.isChain_cons_cons.mp hch).1
      have h1 := hstep a d (hlt a (by simp)) (hlt d (by simp)) had.1 had.2
      simp only [List.mem_cons] at hc
      rcases hc with rfl | hc'
      · exact h1
      · exact Nat.le_trans h1 (isChain_tail_mono_bit hstep (fun v hv => hlt v (by simp [hv]))
          (List.IsChain.tail hch) c hc')

/-- Consecutive vertex pairs along a strictly increasing sequence in `[0, 2^m)` whose MSB bits
all lie inside `S : Finset Nat` have total sequence length at most `2 ^ S.card`. -/
theorem chain_len_le_pow_card (m : Nat) :
    ∀ (s : Nat) (S : Finset Nat) (vs : List Nat),
      S.card ≤ s → vs ≠ [] →
      (∀ v ∈ vs, v < 2 ^ m) →
      vs.IsChain (fun u v => u < v ∧ msbDiff u v m ∈ S) →
      vs.length ≤ 2 ^ S.card := by
  intro s
  induction s with
  | zero =>
      intro S vs hSc hne _ hch
      have hSe : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hSc)
      subst hSe
      cases vs with
      | nil => exact absurd rfl hne
      | cons a tl =>
          cases tl with
          | nil => simp
          | cons b tl' =>
              have hab := (List.isChain_cons_cons.mp hch).1
              exact absurd hab.2 (Finset.notMem_empty _)
  | succ s ih =>
      intro S vs hSc hne hlt hch
      by_cases hSe : S = ∅
      · subst hSe
        cases vs with
        | nil => exact absurd rfl hne
        | cons a tl =>
            cases tl with
            | nil => simp
            | cons b tl' =>
                have hab := (List.isChain_cons_cons.mp hch).1
                exact absurd hab.2 (Finset.notMem_empty _)
      · have hS_ne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSe
        let b : Nat := S.max' hS_ne
        let S' : Finset Nat := S.erase b
        have hb_mem : b ∈ S := Finset.max'_mem S hS_ne
        have hScard : S'.card + 1 = S.card := Finset.card_erase_add_one hb_mem
        have hS'c : S'.card ≤ s := by omega
        let bitOf : Nat → Nat := fun v => (v / 2 ^ b) % 2
        have hstep_rel : ∀ u v : Nat, u < 2 ^ m → v < 2 ^ m → u < v → msbDiff u v m ∈ S →
            u / 2 ^ (b + 1) = v / 2 ^ (b + 1) ∧
            bitOf u ≤ bitOf v ∧
            (bitOf u = bitOf v → u < v ∧ msbDiff u v m ∈ S') := by
          intro u v _ hvm huv hms
          have hle_b : msbDiff u v m ≤ b := Finset.le_max' S _ hms
          have hsp := msbDiff_spec_of_lt huv hvm
          have hdiv1 : u / 2 ^ (b + 1) = v / 2 ^ (b + 1) :=
            div_pow_eq_of_le (Nat.succ_le_succ hle_b) hsp.2.1
          have hq : (u / 2 ^ b) / 2 = (v / 2 ^ b) / 2 := by
            simpa [pow_succ, Nat.div_div_eq_div_mul] using hdiv1
          have hdiv_le : u / 2 ^ b ≤ v / 2 ^ b := Nat.div_le_div_right (le_of_lt huv)
          have hbit_le : bitOf u ≤ bitOf v := by dsimp only [bitOf]; omega
          refine ⟨hdiv1, hbit_le, fun hbeq => ?_⟩
          refine ⟨huv, Finset.mem_erase.mpr ⟨?_, hms⟩⟩
          intro hEq
          have hdiv_ne : u / 2 ^ b ≠ v / 2 ^ b := hEq ▸ hsp.2.2
          have hbits := half_div_eq_bits huv (hEq ▸ hsp.2.1) hdiv_ne
          dsimp only [bitOf] at hbeq
          omega
        have hsplit : ∀ xs : List Nat,
            (∀ v ∈ xs, v < 2 ^ m) →
            xs.IsChain (fun u v => u < v ∧ msbDiff u v m ∈ S) →
            (xs.filter fun v => bitOf v == 0).IsChain (fun u v => u < v ∧ msbDiff u v m ∈ S') ∧
            (xs.filter fun v => bitOf v == 1).IsChain (fun u v => u < v ∧ msbDiff u v m ∈ S') ∧
            xs.length =
              (xs.filter fun v => bitOf v == 0).length +
              (xs.filter fun v => bitOf v == 1).length := by
          intro xs
          induction xs with
          | nil => intro _ _; simp
          | cons a tl ihtl =>
              intro hlt_a hch_a
              have hlt_tl : ∀ v ∈ tl, v < 2 ^ m := fun v hv => hlt_a v (by simp [hv])
              have hch_tl : tl.IsChain (fun u v => u < v ∧ msbDiff u v m ∈ S) :=
                List.IsChain.tail hch_a
              obtain ⟨ih0, ih1, ihlen⟩ := ihtl hlt_tl hch_tl
              have hbit_lt : ∀ x, bitOf x = 0 ∨ bitOf x = 1 := fun x => by dsimp only [bitOf]; omega
              have hbit_a := hbit_lt a
              have hmono : ∀ c ∈ tl, bitOf a ≤ bitOf c :=
                isChain_tail_mono_bit (fun u v hu hv huv hms => (hstep_rel u v hu hv huv hms).2.1)
                  hlt_a hch_a
              refine ⟨?_, ?_, ?_⟩
              · rcases hbit_a with ha0 | ha1
                · have hbe : (bitOf a == 0) = true := beq_iff_eq.mpr ha0
                  simp only [List.filter_cons, hbe, ↓reduceIte]
                  cases tl with
                  | nil => simp
                  | cons d tl' =>
                      have had := (List.isChain_cons_cons.mp hch_a).1
                      have hrel := hstep_rel a d (hlt_a a (by simp)) (hlt_a d (by simp)) had.1 had.2
                      by_cases hd0 : bitOf d = 0
                      · have hbd : (bitOf d == 0) = true := beq_iff_eq.mpr hd0
                        simp only [List.filter_cons, hbd, ↓reduceIte]
                        have ih0' : (d :: tl'.filter fun v => bitOf v == 0).IsChain
                            (fun u v => u < v ∧ msbDiff u v m ∈ S') := by
                          simpa [List.filter_cons, hbd] using ih0
                        exact List.isChain_cons_cons.mpr ⟨hrel.2.2 (ha0.trans hd0.symm), ih0'⟩
                      · have hd1 : bitOf d = 1 := by
                          rcases hbit_lt d with h0 | h1
                          · exact absurd h0 hd0
                          · exact h1
                        have htl'_nil : (d :: tl').filter (fun v => bitOf v == 0) = [] := by
                          rw [List.filter_eq_nil_iff]
                          intro c hc hceq
                          simp only [beq_iff_eq] at hceq
                          have h1 := isChain_tail_mono_bit
                            (fun u v hu hv huv hms => (hstep_rel u v hu hv huv hms).2.1)
                            hlt_tl hch_tl
                          have hcd : bitOf d ≤ bitOf c := by
                            simp only [List.mem_cons] at hc
                            rcases hc with rfl | hc'
                            · exact le_rfl
                            · exact h1 c hc'
                          omega
                        simp [htl'_nil]
                · have hbe : (bitOf a == 0) = false := beq_false_of_ne (by omega)
                  simp only [List.filter_cons, hbe, Bool.false_eq_true, ↓reduceIte]
                  exact ih0
              · rcases hbit_a with ha0 | ha1
                · have hbe : (bitOf a == 1) = false := beq_false_of_ne (by omega)
                  simp only [List.filter_cons, hbe, Bool.false_eq_true, ↓reduceIte]
                  exact ih1
                · have hbe : (bitOf a == 1) = true := beq_iff_eq.mpr ha1
                  simp only [List.filter_cons, hbe, ↓reduceIte]
                  cases tl with
                  | nil => simp
                  | cons d tl' =>
                      have had := (List.isChain_cons_cons.mp hch_a).1
                      have hrel := hstep_rel a d (hlt_a a (by simp)) (hlt_a d (by simp)) had.1 had.2
                      have hd_ge := hmono d (by simp)
                      have hd1 : bitOf d = 1 := by
                        rcases hbit_lt d with h0 | h1
                        · exfalso; omega
                        · exact h1
                      have hbd : (bitOf d == 1) = true := beq_iff_eq.mpr hd1
                      have ih1' : (d :: tl'.filter fun v => bitOf v == 1).IsChain
                          (fun u v => u < v ∧ msbDiff u v m ∈ S') := by
                        simpa [List.filter_cons, hbd] using ih1
                      simp only [List.filter_cons, hbd, ↓reduceIte]
                      exact List.isChain_cons_cons.mpr ⟨hrel.2.2 (ha1.trans hd1.symm), ih1'⟩
              · rcases hbit_a with ha0 | ha1
                · have hb0 : (bitOf a == 0) = true := beq_iff_eq.mpr ha0
                  have hb1 : (bitOf a == 1) = false := beq_false_of_ne (by omega)
                  simp only [List.filter_cons, hb0, hb1, Bool.false_eq_true, ↓reduceIte, List.length_cons]
                  omega
                · have hb0 : (bitOf a == 0) = false := beq_false_of_ne (by omega)
                  have hb1 : (bitOf a == 1) = true := beq_iff_eq.mpr ha1
                  simp only [List.filter_cons, hb0, hb1, Bool.false_eq_true, ↓reduceIte, List.length_cons]
                  omega
        obtain ⟨hch0, hch1, hlen⟩ := hsplit vs hlt hch
        let vs0 := vs.filter fun v => bitOf v == 0
        let vs1 := vs.filter fun v => bitOf v == 1
        have hlen0 : vs0.length ≤ 2 ^ S'.card := by
          by_cases h0 : vs0 = []
          · simp [h0]
          · exact ih S' vs0 hS'c h0 (fun v hv => hlt v (List.mem_filter.mp hv).1) hch0
        have hlen1 : vs1.length ≤ 2 ^ S'.card := by
          by_cases h1 : vs1 = []
          · simp [h1]
          · exact ih S' vs1 hS'c h1 (fun v hv => hlt v (List.mem_filter.mp hv).1) hch1
        calc vs.length
            = vs0.length + vs1.length := hlen
          _ ≤ 2 ^ S'.card + 2 ^ S'.card := Nat.add_le_add hlen0 hlen1
          _ = 2 ^ (S'.card + 1) := by rw [pow_succ, Nat.mul_two]
          _ = 2 ^ S.card := by rw [hScard]

/-- **Greedy Light-Bucket Pigeonhole (`exists_light_bit_buckets`):**
Given weights `w : Nat → Nat` on `Finset.range m` and any `r ≤ m`, there exists a subset
`D ⊆ Finset.range m` of exact cardinality `r` satisfying
`m * ∑ b ∈ D, w b ≤ r * ∑ b ∈ Finset.range m, w b`. -/
theorem exists_light_bit_buckets (m r : Nat) (hr : r ≤ m) (w : Nat → Nat) :
    ∃ D : Finset Nat, D ⊆ Finset.range m ∧ D.card = r ∧
      (∀ d ∈ D, ∀ u ∈ Finset.range m \ D, w d ≤ w u) ∧
      m * (∑ b ∈ D, w b) ≤ r * (∑ b ∈ Finset.range m, w b) := by
  classical
  have hbuild : ∀ k : Nat, k ≤ m →
      ∃ D : Finset Nat, D ⊆ Finset.range m ∧ D.card = k ∧
        (∀ d ∈ D, ∀ u ∈ Finset.range m \ D, w d ≤ w u) := by
    intro k
    induction k with
    | zero =>
        intro _
        exact ⟨∅, Finset.empty_subset _, rfl, by simp⟩
    | succ k ih =>
        intro hk
        obtain ⟨D, hD_sub, hD_card, hD_min⟩ := ih (Nat.le_of_lt hk)
        have hrem_ne : (Finset.range m \ D).Nonempty := by
          by_contra hEmp
          rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hEmp
          have hcard := Finset.card_le_card hEmp
          rw [Finset.card_range, hD_card] at hcard
          omega
        obtain ⟨b0, hb0_mem, hb0_min⟩ := Finset.exists_min_image (Finset.range m \ D) w hrem_ne
        have hb0_rng : b0 ∈ Finset.range m := (Finset.mem_sdiff.mp hb0_mem).1
        have hb0_notD : b0 ∉ D := (Finset.mem_sdiff.mp hb0_mem).2
        refine ⟨insert b0 D, Finset.insert_subset hb0_rng hD_sub,
          by rw [Finset.card_insert_of_notMem hb0_notD, hD_card], ?_⟩
        intro d hd u hu
        simp only [Finset.mem_sdiff, Finset.mem_insert, not_or] at hd hu
        rcases hd with rfl | hd'
        · exact hb0_min u (Finset.mem_sdiff.mpr ⟨hu.1, hu.2.2⟩)
        · exact hD_min d hd' u (Finset.mem_sdiff.mpr ⟨hu.1, hu.2.2⟩)
  obtain ⟨D, hD_sub, hD_card, hD_min⟩ := hbuild r hr
  refine ⟨D, hD_sub, hD_card, hD_min, ?_⟩
  have hpart : ∑ b ∈ Finset.range m, w b = (∑ b ∈ D, w b) + (∑ b ∈ Finset.range m \ D, w b) := by
    rw [← Finset.sum_sdiff hD_sub]
    ring
  have hrem_card : (Finset.range m \ D).card = m - r := by
    rw [Finset.card_sdiff_of_subset hD_sub, Finset.card_range, hD_card]
  have hcross : (m - r) * (∑ d ∈ D, w d) ≤ r * (∑ u ∈ Finset.range m \ D, w u) := by
    have hsum1 : (m - r) * (∑ d ∈ D, w d) =
        ∑ d ∈ D, ∑ _u ∈ Finset.range m \ D, w d := by
      simp only [Finset.sum_const, smul_eq_mul, hrem_card, Finset.mul_sum]
    have hsum2 : r * (∑ u ∈ Finset.range m \ D, w u) =
        ∑ d ∈ D, ∑ u ∈ Finset.range m \ D, w u := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_const, smul_eq_mul, hD_card, Finset.mul_sum]
    rw [hsum1, hsum2]
    exact Finset.sum_le_sum fun d hd => Finset.sum_le_sum fun u hu => hD_min d hd u hu
  calc m * (∑ b ∈ D, w b)
      = (m - r) * (∑ b ∈ D, w b) + r * (∑ b ∈ D, w b) := by
          have : m = (m - r) + r := (Nat.sub_add_cancel hr).symm
          calc m * ∑ b ∈ D, w b
              = ((m - r) + r) * ∑ b ∈ D, w b := by rw [← this]
            _ = (m - r) * ∑ b ∈ D, w b + r * ∑ b ∈ D, w b := add_mul _ _ _
    _ ≤ r * (∑ u ∈ Finset.range m \ D, w u) + r * (∑ b ∈ D, w b) :=
          Nat.add_le_add_right hcross _
    _ = r * ((∑ b ∈ D, w b) + (∑ u ∈ Finset.range m \ D, w u)) := by ring
    _ = r * (∑ b ∈ Finset.range m, w b) := by rw [← hpart]

/-! ## Section 2: Unlayered Topological `Δ`-Degree ABPs & Reverse-Order Cut Propagation -/

/-- Weighted directed edge `(u → v)` in an unlayered topological ABP over `F` in `n` variables. -/
structure UnlayeredEdge (F : Type*) [CommSemiring F] (n : Nat) where
  u : Nat
  v : Nat
  weight : MvPolynomial (Fin n) F

/-- Unlayered topological DAG Algebraic Branching Program over `F` (`n` variables, edge degree `≤ Δ`). -/
structure UnlayeredPolyABP (F : Type*) [CommSemiring F] (n Δ : Nat) where
  numVerts : Nat
  src : Nat
  snk : Nat
  edges : List (UnlayeredEdge F n)

namespace UnlayeredPolyABP

/-- Well-formedness predicate for `UnlayeredPolyABP F n Δ`: topological ordering `e.u < e.v < numVerts`
and edge-weight `totalDegree ≤ Δ`. -/
def WellFormed {F : Type*} [CommSemiring F] {n Δ : Nat}
    (A : UnlayeredPolyABP F n Δ) : Prop :=
  A.src < A.numVerts ∧
  A.snk < A.numVerts ∧
  ∀ e ∈ A.edges, e.u < e.v ∧ e.v < A.numVerts ∧ e.weight.totalDegree ≤ Δ

/-- Sequentially compute the first `k` vertex values along an arbitrary edge list `es` with
arbitrary base terms `base : Nat → MvPolynomial (Fin n) F`. -/
noncomputable def evalWithBase {F : Type*} [CommRing F] {n : Nat}
    (base : Nat → MvPolynomial (Fin n) F) (es : List (UnlayeredEdge F n)) :
    Nat → List (MvPolynomial (Fin n) F)
  | 0 => []
  | k + 1 =>
      let prev := evalWithBase base es k
      let inc := ((es.filter fun e => e.v == k).map fun e => prev.getD e.u 0 * e.weight).sum
      prev ++ [base k + inc]

/-- Output polynomial computed at `A.snk` of `A : UnlayeredPolyABP F n Δ`. -/
noncomputable def toMvPoly {F : Type*} [CommRing F] {n Δ : Nat}
    (A : UnlayeredPolyABP F n Δ) : MvPolynomial (Fin n) F :=
  (evalWithBase (fun k => if k = A.src then 1 else 0) A.edges A.numVerts).getD A.snk 0

@[simp] private theorem evalWithBase_length {F : Type*} [CommRing F] {n : Nat}
    (base : Nat → MvPolynomial (Fin n) F) (es : List (UnlayeredEdge F n)) :
    ∀ k : Nat, (evalWithBase base es k).length = k
  | 0 => rfl
  | k + 1 => by
      simp only [evalWithBase, List.length_append, List.length_singleton,
        evalWithBase_length base es k]

private theorem evalWithBase_getD_lt {F : Type*} [CommRing F] {n : Nat}
    (base : Nat → MvPolynomial (Fin n) F) (es : List (UnlayeredEdge F n)) :
    ∀ {k m : Nat}, k < m →
      (evalWithBase base es m).getD k 0 = (evalWithBase base es (k + 1)).getD k 0
  | k, 0, h => absurd h (Nat.not_lt_zero _)
  | k, m + 1, h => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | rfl
      · dsimp only [evalWithBase]
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by rw [evalWithBase_length]; exact hlt),
          ← List.getD_eq_getElem?_getD]
        exact evalWithBase_getD_lt base es hlt
      · rfl

private theorem evalWithBase_getD_step {F : Type*} [CommRing F] {n : Nat}
    (base : Nat → MvPolynomial (Fin n) F) (es : List (UnlayeredEdge F n))
    (hwf : ∀ e ∈ es, e.u < e.v) {k m : Nat} (hkm : k < m) :
    (evalWithBase base es m).getD k 0 =
      base k + ((es.filter fun e => e.v == k).map fun e =>
        (evalWithBase base es m).getD e.u 0 * e.weight).sum := by
  rw [evalWithBase_getD_lt base es hkm]
  dsimp only [evalWithBase]
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by rw [evalWithBase_length]),
    evalWithBase_length, Nat.sub_self]
  simp only [List.getElem?_cons_zero, Option.getD_some]
  congr 1; congr 1
  refine List.map_congr_left fun e he => ?_
  simp only [List.mem_filter, beq_iff_eq] at he
  have hlt : e.u < k := he.2 ▸ hwf e he.1
  rw [evalWithBase_getD_lt base es hlt, evalWithBase_getD_lt base es (Nat.lt_trans hlt hkm)]

private theorem evalWithBase_perm {F : Type*} [CommRing F] {n : Nat}
    (base : Nat → MvPolynomial (Fin n) F) {es₁ es₂ : List (UnlayeredEdge F n)}
    (hperm : es₁.Perm es₂) :
    ∀ k : Nat, evalWithBase base es₁ k = evalWithBase base es₂ k
  | 0 => rfl
  | k + 1 => by
      have ih := evalWithBase_perm base hperm k
      dsimp only [evalWithBase]
      rw [ih]
      have hsum : ((es₁.filter fun e => e.v == k).map fun e =>
            (evalWithBase base es₂ k).getD e.u 0 * e.weight).sum =
          ((es₂.filter fun e => e.v == k).map fun e =>
            (evalWithBase base es₂ k).getD e.u 0 * e.weight).sum :=
        ((hperm.filter _).map _).sum_eq
      rw [hsum]

/-- Longest-path depth table across `[0, k)` using edges `es`. -/
def dagDepthList {F : Type*} [CommSemiring F] {n : Nat}
    (es : List (UnlayeredEdge F n)) : Nat → List Nat
  | 0 => []
  | k + 1 =>
      let prev := dagDepthList es k
      let d := ((es.filter fun e => e.v == k).map fun e => prev.getD e.u 0 + 1).foldl max 0
      prev ++ [d]

@[simp] private theorem dagDepthList_length {F : Type*} [CommSemiring F] {n : Nat}
    (es : List (UnlayeredEdge F n)) : ∀ k : Nat, (dagDepthList es k).length = k
  | 0 => rfl
  | k + 1 => by
      simp only [dagDepthList, List.length_append, List.length_singleton, dagDepthList_length es k]

private theorem dagDepthList_getD_lt {F : Type*} [CommSemiring F] {n : Nat}
    (es : List (UnlayeredEdge F n)) : ∀ {k m : Nat}, k < m →
      (dagDepthList es m).getD k 0 = (dagDepthList es (k + 1)).getD k 0
  | k, 0, h => absurd h (Nat.not_lt_zero _)
  | k, m + 1, h => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | rfl
      · dsimp only [dagDepthList]
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by rw [dagDepthList_length]; exact hlt),
          ← List.getD_eq_getElem?_getD]
        exact dagDepthList_getD_lt es hlt
      · rfl

private theorem list_foldl_max_ge (init : Nat) (l : List Nat) :
    init ≤ l.foldl max init ∧ ∀ x ∈ l, x ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => simp
  | cons a tl ih =>
      simp only [List.foldl_cons, List.mem_cons]
      have h1 := ih (max init a)
      refine ⟨Nat.le_trans (le_max_left init a) h1.1, fun x hx => ?_⟩
      rcases hx with rfl | hx'
      · exact Nat.le_trans (le_max_right init x) h1.1
      · exact h1.2 x hx'

private theorem list_foldl_max_pos_mem :
    ∀ (l : List Nat) (init : Nat), l.foldl max init = init ∨ l.foldl max init ∈ l
  | [], init => Or.inl rfl
  | a :: tl, init => by
      simp only [List.foldl_cons, List.mem_cons]
      rcases list_foldl_max_pos_mem tl (max init a) with h | h
      · rw [h]
        rcases max_choice init a with hm | hm
        · rw [hm]; exact Or.inl rfl
        · rw [hm]; exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr h)

private theorem dagDepthList_getD_step {F : Type*} [CommSemiring F] {n : Nat}
    (es : List (UnlayeredEdge F n)) (hwf : ∀ e ∈ es, e.u < e.v) {k m : Nat} (hkm : k < m) :
    (dagDepthList es m).getD k 0 =
      ((es.filter fun e => e.v == k).map fun e =>
        (dagDepthList es m).getD e.u 0 + 1).foldl max 0 := by
  rw [dagDepthList_getD_lt es hkm]
  dsimp only [dagDepthList]
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by rw [dagDepthList_length]),
    dagDepthList_length, Nat.sub_self]
  simp only [List.getElem?_cons_zero, Option.getD_some]
  congr 1
  refine List.map_congr_left fun e he => ?_
  simp only [List.mem_filter, beq_iff_eq] at he
  have hlt : e.u < k := he.2 ▸ hwf e he.1
  rw [dagDepthList_getD_lt es hlt, dagDepthList_getD_lt es (Nat.lt_trans hlt hkm)]

/-- Every edge `e ∈ es` with `e.v < N` has strictly increasing `dagDepthList` label:
`d e.u < d e.v`. -/
theorem dagDepth_strict_mono {F : Type*} [CommSemiring F] {n N : Nat}
    (es : List (UnlayeredEdge F n)) (hwf : ∀ e ∈ es, e.u < e.v ∧ e.v < N) :
    ∀ e ∈ es, (dagDepthList es N).getD e.u 0 < (dagDepthList es N).getD e.v 0 := by
  intro e he
  have hstep := dagDepthList_getD_step es (fun e' h' => (hwf e' h').1) (hwf e he).2
  rw [hstep]
  have hmem : (dagDepthList es N).getD e.u 0 + 1 ∈
      (es.filter fun e' => e'.v == e.v).map fun e' => (dagDepthList es N).getD e'.u 0 + 1 :=
    List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨he, beq_iff_eq.mpr rfl⟩, rfl⟩
  have hle := (list_foldl_max_ge 0 _).2 _ hmem
  omega

/-- Every `dagDepthList` entry witnesses a concrete edge-chain in `es`, hence is at most
`es.length`. -/
theorem dagDepth_le_edges {F : Type*} [CommSemiring F] {n N : Nat}
    (es : List (UnlayeredEdge F n)) (hwf : ∀ e ∈ es, e.u < e.v ∧ e.v < N) :
    ∀ k < N, ∃ vs : List Nat, vs ≠ [] ∧ vs.getLast? = some k ∧
      (∀ v ∈ vs, v < N) ∧
      vs.length = (dagDepthList es N).getD k 0 + 1 ∧
      vs.IsChain (fun u v => ∃ e ∈ es, e.u = u ∧ e.v = v) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      intro hk
      have hstep := dagDepthList_getD_step es (fun e' h' => (hwf e' h').1) hk
      by_cases hdz : (dagDepthList es N).getD k 0 = 0
      · refine ⟨[k], by simp, by simp, fun v hv => by simp at hv; rw [hv]; exact hk,
          ?_, List.isChain_singleton _⟩
        rw [List.length_singleton, hdz]
      · have hpos : 0 < ((es.filter fun e => e.v == k).map fun e =>
            (dagDepthList es N).getD e.u 0 + 1).foldl max 0 := by
          rw [← hstep]
          exact Nat.pos_of_ne_zero hdz
        rcases list_foldl_max_pos_mem
            ((es.filter fun e => e.v == k).map fun e => (dagDepthList es N).getD e.u 0 + 1) 0 with
          h0 | hmem
        · exact absurd h0 (Nat.ne_of_gt hpos)
        · rcases List.mem_map.mp hmem with ⟨e, he_f, he_val⟩
          have he_mem : e ∈ es := (List.mem_filter.mp he_f).1
          have he_v : e.v = k := beq_iff_eq.mp (List.mem_filter.mp he_f).2
          have he_info := hwf e he_mem
          have heu_lt : e.u < k := he_v ▸ he_info.1
          obtain ⟨vs, hvs_ne, hvs_last, hvs_N, hvs_len, hvs_ch⟩ :=
            ih e.u heu_lt (Nat.lt_trans heu_lt hk)
          refine ⟨vs ++ [k], by simp, by simp, fun v hv => ?_, ?_, ?_⟩
          · simp only [List.mem_append, List.mem_singleton] at hv
            rcases hv with hv1 | rfl
            · exact hvs_N v hv1
            · exact hk
          · rw [List.length_append, List.length_singleton, hvs_len, hstep, ← he_val]
          · have hlast_eq : ∀ {l : List Nat} {x y : Nat},
                l.getLast? = some x →
                l.IsChain (fun u v => ∃ e ∈ es, e.u = u ∧ e.v = v) →
                (∃ e ∈ es, e.u = x ∧ e.v = y) →
                (l ++ [y]).IsChain (fun u v => ∃ e ∈ es, e.u = u ∧ e.v = v) := by
              intro l x y hl hc hex
              induction l with
              | nil => simp at hl
              | cons a tl ihl =>
                  cases tl with
                  | nil =>
                      simp only [List.getLast?_singleton, Option.some.injEq] at hl
                      subst hl
                      simp [hex]
                  | cons b tl' =>
                      have hbc := List.isChain_cons_cons.mp hc
                      have hl' : (b :: tl').getLast? = some x := by simpa using hl
                      simp only [List.cons_append]
                      exact List.isChain_cons_cons.mpr ⟨hbc.1, ihl hl' hbc.2⟩
            exact hlast_eq hvs_last hvs_ch ⟨e, he_mem, rfl, he_v⟩

/-- Consequently, every longest-path depth `dagDepthList es N |>.getD k 0` is at most
`es.length`. -/
theorem dagDepth_getD_le_length {F : Type*} [CommSemiring F] {n N : Nat}
    (es : List (UnlayeredEdge F n)) (hwf : ∀ e ∈ es, e.u < e.v ∧ e.v < N)
    {k : Nat} (hk : k < N) :
    (dagDepthList es N).getD k 0 ≤ es.length := by
  obtain ⟨vs, _, _, _, hlen, hch⟩ := dagDepth_le_edges es hwf k hk
  have hpw_all : ∀ {ys : List Nat},
      ys.IsChain (fun u v => ∃ e ∈ es, e.u = u ∧ e.v = v) → ys.Pairwise (· < ·) := by
    intro ys hcy
    induction ys with
    | nil => simp
    | cons a tl iht =>
        cases tl with
        | nil => simp
        | cons b tl' =>
            have hbc := List.isChain_cons_cons.mp hcy
            have hab_lt : a < b := by
              rcases hbc.1 with ⟨e, he, rfl, rfl⟩
              exact (hwf e he).1
            have hpw := iht hbc.2
            refine List.pairwise_cons.mpr ⟨fun z hz => ?_, hpw⟩
            simp only [List.mem_cons] at hz
            rcases hz with rfl | hz'
            · exact hab_lt
            · exact Nat.lt_trans hab_lt ((List.pairwise_cons.mp hpw).1 z hz')
  have hpw : vs.Pairwise (· < ·) := hpw_all hch
  have hsub_chain : ∀ {ys : List Nat},
      ys.IsChain (fun u v => ∃ e ∈ es, e.u = u ∧ e.v = v) →
      ∀ y ∈ ys.tail, ∃ e ∈ es, e.v = y := by
    intro ys hcy
    induction ys with
    | nil => intro _ hy; simp at hy
    | cons a tl iht =>
        intro y hy
        cases tl with
        | nil => simp at hy
        | cons b tl' =>
            have hbc := List.isChain_cons_cons.mp hcy
            simp only [List.tail_cons, List.mem_cons] at hy
            rcases hy with rfl | hy'
            · rcases hbc.1 with ⟨e, he, _, rfl⟩
              exact ⟨e, he, rfl⟩
            · exact iht hbc.2 y hy'
  have hnodup : vs.tail.Nodup := (hpw.tail).imp Nat.ne_of_lt
  have hsub : vs.tail.toFinset ⊆ (es.map (·.v)).toFinset := by
    intro y hy
    rw [List.mem_toFinset] at hy ⊢
    obtain ⟨e, he, rfl⟩ := hsub_chain hch y hy
    exact List.mem_map.mpr ⟨e, he, rfl⟩
  have hcard : vs.tail.toFinset.card ≤ (es.map (·.v)).toFinset.card := Finset.card_le_card hsub
  have hlen1 : vs.tail.length = vs.tail.toFinset.card :=
    (List.toFinset_card_of_nodup hnodup).symm
  have hlen2 : (es.map (·.v)).toFinset.card ≤ (es.map (·.v)).length := List.toFinset_card_le _
  simp only [List.length_tail, List.length_map] at hlen1 hlen2
  omega

/-- Degree bound for pure-`E_rem` forward evaluation when longest path length is `≤ L`. -/
theorem totalDegree_evalWithBase_rem_le {F : Type*} [CommRing F] {n Δ N L : Nat}
    (E_rem : List (UnlayeredEdge F n))
    (hrem_wf : ∀ e ∈ E_rem, e.u < e.v ∧ e.v < N ∧ e.weight.totalDegree ≤ Δ)
    (hL : ∀ k < N, (dagDepthList E_rem N).getD k 0 ≤ L)
    (base : Nat → MvPolynomial (Fin n) F) (D0 : Nat)
    (hbase : ∀ k < N, (base k).totalDegree ≤ D0) :
    ∀ k < N,
      ((evalWithBase base E_rem N).getD k 0).totalDegree ≤ D0 + L * Δ := by
  have hraw : ∀ k < N,
      ((evalWithBase base E_rem N).getD k 0).totalDegree ≤
        D0 + (dagDepthList E_rem N).getD k 0 * Δ := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
        intro hk
        have heval := evalWithBase_getD_step base E_rem (fun e he => (hrem_wf e he).1) hk
        have hdp := dagDepthList_getD_step E_rem (fun e he => (hrem_wf e he).1) hk
        rw [heval]
        refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
        · exact (hbase k hk).trans (Nat.le_add_right _ _)
        · have hinc : ∀ es' : List (UnlayeredEdge F n),
              (∀ e ∈ es', e ∈ E_rem ∧ e.v = k) →
              (es'.map fun e => (evalWithBase base E_rem N).getD e.u 0 * e.weight).sum.totalDegree ≤
                D0 + (dagDepthList E_rem N).getD k 0 * Δ := by
            intro es' hes'
            induction es' with
            | nil => simp
            | cons e es'' ihs =>
                simp only [List.map_cons, List.sum_cons]
                refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
                · have he_info := hes' e (by simp)
                  have he_wf := hrem_wf e he_info.1
                  have heu_lt : e.u < k := he_info.2 ▸ he_wf.1
                  have ihu := ih e.u heu_lt (Nat.lt_trans heu_lt hk)
                  have hmem : (dagDepthList E_rem N).getD e.u 0 + 1 ∈
                      (E_rem.filter fun e' => e'.v == k).map fun e' =>
                        (dagDepthList E_rem N).getD e'.u 0 + 1 :=
                    List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨he_info.1, beq_iff_eq.mpr he_info.2⟩, rfl⟩
                  have hdp_le : (dagDepthList E_rem N).getD e.u 0 + 1 ≤
                      (dagDepthList E_rem N).getD k 0 := by
                    rw [hdp]
                    exact (list_foldl_max_ge 0 _).2 _ hmem
                  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
                  calc ((evalWithBase base E_rem N).getD e.u 0).totalDegree + e.weight.totalDegree
                      ≤ (D0 + (dagDepthList E_rem N).getD e.u 0 * Δ) + Δ :=
                        Nat.add_le_add ihu he_wf.2.2
                    _ = D0 + ((dagDepthList E_rem N).getD e.u 0 + 1) * Δ := by ring
                    _ ≤ D0 + (dagDepthList E_rem N).getD k 0 * Δ :=
                        Nat.add_le_add_left (Nat.mul_le_mul_right Δ hdp_le) D0
                · exact ihs fun e' h' => hes' e' (by simp [h'])
          exact hinc (E_rem.filter fun e => e.v == k) fun e he =>
            ⟨(List.mem_filter.mp he).1, beq_iff_eq.mp (List.mem_filter.mp he).2⟩
  intro k hk
  exact (hraw k hk).trans (Nat.add_le_add_left (Nat.mul_le_mul_right Δ (hL k hk)) D0)

private theorem reachRem_lt_eq_zero {F : Type*} [CommRing F] {n N v0 : Nat}
    (E_rem : List (UnlayeredEdge F n))
    (hrem_wf : ∀ e ∈ E_rem, e.u < e.v) :
    ∀ k < N, k < v0 →
      (evalWithBase (fun x => if x = v0 then 1 else 0) E_rem N).getD k 0 = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      intro hkN hkv
      have hstep := evalWithBase_getD_step (fun x => if x = v0 then (1 : MvPolynomial (Fin n) F) else 0)
        E_rem hrem_wf hkN
      simp only [show k ≠ v0 from Nat.ne_of_lt hkv, ↓reduceIte, zero_add] at hstep
      rw [hstep]
      refine List.sum_eq_zero fun x hx => ?_
      rcases List.mem_map.mp hx with ⟨e, he_f, rfl⟩
      have he_mem := (List.mem_filter.mp he_f).1
      have he_v : e.v = k := beq_iff_eq.mp (List.mem_filter.mp he_f).2
      have heu_lt : e.u < k := he_v ▸ hrem_wf e he_mem
      rw [ih e.u heu_lt (Nat.lt_trans heu_lt hkN) (Nat.lt_trans heu_lt hkv), zero_mul]

private theorem reachRem_eq_one {F : Type*} [CommRing F] {n N v0 : Nat}
    (E_rem : List (UnlayeredEdge F n))
    (hrem_wf : ∀ e ∈ E_rem, e.u < e.v) (hv0 : v0 < N) :
    (evalWithBase (fun x => if x = v0 then 1 else 0) E_rem N).getD v0 0 = 1 := by
  have hstep := evalWithBase_getD_step (fun x => if x = v0 then (1 : MvPolynomial (Fin n) F) else 0)
    E_rem hrem_wf hv0
  simp only [↓reduceIte] at hstep
  rw [hstep]
  have hzero : ((E_rem.filter fun e => e.v == v0).map fun e =>
      (evalWithBase (fun x => if x = v0 then (1 : MvPolynomial (Fin n) F) else 0) E_rem N).getD e.u 0 *
        e.weight).sum = 0 := by
    refine List.sum_eq_zero fun x hx => ?_
    rcases List.mem_map.mp hx with ⟨e, he_f, rfl⟩
    have he_mem := (List.mem_filter.mp he_f).1
    have he_v : e.v = v0 := beq_iff_eq.mp (List.mem_filter.mp he_f).2
    have heu_lt : e.u < v0 := he_v ▸ hrem_wf e he_mem
    rw [reachRem_lt_eq_zero E_rem hrem_wf e.u (Nat.lt_trans heu_lt hv0) heu_lt, zero_mul]
  rw [hzero, add_zero]

private theorem list_filter_rem_eq_of_gt {F : Type*} [CommRing F] {n : Nat}
    (E_cut' : List (UnlayeredEdge F n)) (v0 k : Nat) (hk : v0 < k)
    (hcut_wf : ∀ e ∈ E_cut', e.v ≤ v0) :
    ∀ E_rem : List (UnlayeredEdge F n),
      (E_rem ++ E_cut').filter (fun e => e.v == k) = E_rem.filter (fun e => e.v == k) := by
  intro E_rem
  have hnil : E_cut'.filter (fun e => e.v == k) = [] := by
    rw [List.filter_eq_nil_iff]
    intro e he hbeq
    simp only [beq_iff_eq] at hbeq
    have hle := hcut_wf e he
    omega
  rw [List.filter_append, hnil, List.append_nil]

private theorem reachRem_linear_diff {F : Type*} [CommRing F] {n N : Nat}
    (base : Nat → MvPolynomial (Fin n) F)
    (E_rem E_cut' : List (UnlayeredEdge F n)) (e_max : UnlayeredEdge F n)
    (he_max_wf : e_max.u < e_max.v ∧ e_max.v < N)
    (hrem_wf : ∀ e ∈ E_rem, e.u < e.v ∧ e.v < N)
    (hcut_wf : ∀ e ∈ E_cut', e.u < e.v ∧ e.v ≤ e_max.v) :
    let E1 := e_max :: (E_rem ++ E_cut')
    let E0 := E_rem ++ E_cut'
    let V := evalWithBase base E1 N
    let V' := evalWithBase base E0 N
    let R := evalWithBase (fun k => if k = e_max.v then 1 else 0) E_rem N
    ∀ k < N,
      V.getD k 0 - V'.getD k 0 = (V'.getD e_max.u 0 * e_max.weight) * R.getD k 0 := by
  intro E1 E0 V V' R k
  have hE1_wf : ∀ e ∈ E1, e.u < e.v := fun e he => by
    simp only [E1, List.mem_cons, List.mem_append] at he
    rcases he with rfl | h1 | h2
    · exact he_max_wf.1
    · exact (hrem_wf e h1).1
    · exact (hcut_wf e h2).1
  have hE0_wf : ∀ e ∈ E0, e.u < e.v := fun e he =>
    hE1_wf e (List.mem_cons_of_mem e_max he)
  induction k using Nat.strong_induction_on with
  | h k ih =>
      intro hk
      have hV := evalWithBase_getD_step base E1 hE1_wf hk
      have hV' := evalWithBase_getD_step base E0 hE0_wf hk
      have hR := evalWithBase_getD_step (fun x => if x = e_max.v then 1 else 0) E_rem
        (fun e he => (hrem_wf e he).1) hk
      change V.getD k 0 = _ at hV
      change V'.getD k 0 = _ at hV'
      change R.getD k 0 = _ at hR
      rcases Nat.lt_trichotomy k e_max.v with hlt | rfl | hgt
      · have hne : (e_max.v == k) = false := beq_false_of_ne (by omega)
        have hfilt : E1.filter (fun e => e.v == k) = E0.filter (fun e => e.v == k) := by
          simp only [E1, E0, List.filter_cons, hne, Bool.false_eq_true, ↓reduceIte]
        have hR0 : R.getD k 0 = 0 := reachRem_lt_eq_zero E_rem (fun e he => (hrem_wf e he).1) k hk hlt
        rw [hR0, mul_zero]
        have hsum_eq : ((E1.filter fun e => e.v == k).map fun e => V.getD e.u 0 * e.weight).sum =
            ((E0.filter fun e => e.v == k).map fun e => V'.getD e.u 0 * e.weight).sum := by
          rw [hfilt]
          congr 1
          refine List.map_congr_left fun e he => ?_
          have he_mem := (List.mem_filter.mp he).1
          have he_v : e.v = k := beq_iff_eq.mp (List.mem_filter.mp he).2
          have heu_lt : e.u < k := he_v ▸ hE0_wf e he_mem
          have ihu := ih e.u heu_lt (Nat.lt_trans heu_lt hk)
          have hR_eu : R.getD e.u 0 = 0 :=
            reachRem_lt_eq_zero E_rem (fun e' h' => (hrem_wf e' h').1) e.u
              (Nat.lt_trans heu_lt hk) (Nat.lt_trans heu_lt hlt)
          rw [hR_eu, mul_zero, sub_eq_zero] at ihu
          rw [ihu]
        rw [hV, hV', hsum_eq, sub_self]
      · have hR1 : R.getD e_max.v 0 = 1 :=
          reachRem_eq_one E_rem (fun e he => (hrem_wf e he).1) he_max_wf.2
        have hfilt : E1.filter (fun e => e.v == e_max.v) =
            e_max :: (E0.filter fun e => e.v == e_max.v) := by
          simp [E1, E0]
        have hsum_eq : ((E0.filter fun e => e.v == e_max.v).map fun e => V.getD e.u 0 * e.weight).sum =
            ((E0.filter fun e => e.v == e_max.v).map fun e => V'.getD e.u 0 * e.weight).sum := by
          congr 1
          refine List.map_congr_left fun e he => ?_
          have he_mem := (List.mem_filter.mp he).1
          have he_v : e.v = e_max.v := beq_iff_eq.mp (List.mem_filter.mp he).2
          have heu_lt : e.u < e_max.v := he_v ▸ hE0_wf e he_mem
          have ihu := ih e.u heu_lt (Nat.lt_trans heu_lt hk)
          have hR_eu : R.getD e.u 0 = 0 :=
            reachRem_lt_eq_zero E_rem (fun e' h' => (hrem_wf e' h').1) e.u
              (Nat.lt_trans heu_lt hk) heu_lt
          rw [hR_eu, mul_zero, sub_eq_zero] at ihu
          rw [ihu]
        have hemax_u : V.getD e_max.u 0 = V'.getD e_max.u 0 := by
          have ihu := ih e_max.u he_max_wf.1 (Nat.lt_trans he_max_wf.1 hk)
          have hR_eu : R.getD e_max.u 0 = 0 :=
            reachRem_lt_eq_zero E_rem (fun e' h' => (hrem_wf e' h').1) e_max.u
              (Nat.lt_trans he_max_wf.1 hk) he_max_wf.1
          rw [hR_eu, mul_zero, sub_eq_zero] at ihu
          exact ihu
        rw [hV, hV', hfilt, List.map_cons, List.sum_cons, hsum_eq, hemax_u, hR1, mul_one]
        ring
      · have hne : (e_max.v == k) = false := beq_false_of_ne (by omega)
        have hfilt1 : E1.filter (fun e => e.v == k) = E_rem.filter (fun e => e.v == k) := by
          rw [show E1 = e_max :: E0 from rfl, List.filter_cons, hne]
          exact list_filter_rem_eq_of_gt E_cut' e_max.v k hgt (fun e he => (hcut_wf e he).2) E_rem
        have hfilt0 : E0.filter (fun e => e.v == k) = E_rem.filter (fun e => e.v == k) :=
          list_filter_rem_eq_of_gt E_cut' e_max.v k hgt (fun e he => (hcut_wf e he).2) E_rem
        have hbas_R : (if k = e_max.v then (1 : MvPolynomial (Fin n) F) else 0) = 0 := by
          split_ifs with h
          · exact absurd h (Nat.ne_of_gt hgt)
          · rfl
        let D := V'.getD e_max.u 0 * e_max.weight
        have hdiff_sum :
            ((E_rem.filter fun e => e.v == k).map fun e => V.getD e.u 0 * e.weight).sum =
            ((E_rem.filter fun e => e.v == k).map fun e => V'.getD e.u 0 * e.weight).sum +
              D * ((E_rem.filter fun e => e.v == k).map fun e => R.getD e.u 0 * e.weight).sum := by
          have hcon : ((E_rem.filter fun e => e.v == k).map fun e => V.getD e.u 0 * e.weight).sum =
              ((E_rem.filter fun e => e.v == k).map fun e =>
                V'.getD e.u 0 * e.weight + D * (R.getD e.u 0 * e.weight)).sum := by
            congr 1
            refine List.map_congr_left fun e he => ?_
            have he_mem := (List.mem_filter.mp he).1
            have he_v : e.v = k := beq_iff_eq.mp (List.mem_filter.mp he).2
            have heu_lt : e.u < k := he_v ▸ (hrem_wf e he_mem).1
            have ihu := ih e.u heu_lt (Nat.lt_trans heu_lt hk)
            have hVu : V.getD e.u 0 = V'.getD e.u 0 + D * R.getD e.u 0 :=
              (eq_add_of_sub_eq ihu).trans (add_comm _ _)
            rw [hVu]
            ring
          rw [hcon]
          clear hcon hV hV' hR hfilt1 hfilt0 hbas_R
          induction (E_rem.filter fun e => e.v == k) with
          | nil => simp
          | cons e es ihes =>
              simp only [List.map_cons, List.sum_cons]
              rw [ihes]
              ring
        rw [hV, hV', hR, hfilt1, hfilt0, hbas_R, zero_add, hdiff_sum]
        dsimp only [D]
        ring

/-- **Reverse-Topological Edge-Cut Constant Propagation (`unlayeredABP_edge_cut_decomp`):**
Given a partition of `A.edges` (modulo permutation) into `E_rem` (max path length `≤ L`) and
`E_cut`, there exist residual `R` of `totalDegree ≤ (L + 1) * Δ` and at most `E_cut.length`
zero-origin polynomial pairs `(A_j, B_j)` with `A.toMvPoly = R + ∑ uv ∈ pairs, uv.1 * uv.2`. -/
theorem unlayeredABP_edge_cut_decomp {F : Type*} [Field F] {n Δ L : Nat}
    (A : UnlayeredPolyABP F n Δ) (hWF : A.WellFormed)
    (E_rem E_cut : List (UnlayeredEdge F n))
    (hperm : A.edges.Perm (E_rem ++ E_cut))
    (hrem_wf : ∀ e ∈ E_rem, e.u < e.v ∧ e.v < A.numVerts ∧ e.weight.totalDegree ≤ Δ)
    (hcut_wf : ∀ e ∈ E_cut, e.u < e.v ∧ e.v < A.numVerts ∧ e.weight.totalDegree ≤ Δ)
    (hL : ∀ k < A.numVerts, (dagDepthList E_rem A.numVerts).getD k 0 ≤ L) :
    ∃ (R : MvPolynomial (Fin n) F)
      (pairs : List (MvPolynomial (Fin n) F × MvPolynomial (Fin n) F)),
      R.totalDegree ≤ (L + 1) * Δ ∧
      pairs.length ≤ E_cut.length ∧
      (∀ uv ∈ pairs, MvPolynomial.eval (0 : Fin n → F) uv.1 = 0 ∧
        MvPolynomial.eval (0 : Fin n → F) uv.2 = 0) ∧
      A.toMvPoly = R + (pairs.map fun uv => uv.1 * uv.2).sum := by
  classical
  let base : Nat → MvPolynomial (Fin n) F := fun k => if k = A.src then 1 else 0
  have hbase_deg : ∀ k < A.numVerts, (base k).totalDegree ≤ 0 := fun k _ => by
    dsimp only [base]; split_ifs <;> simp
  have hgen : ∀ (m : Nat) (Ec : List (UnlayeredEdge F n)),
      Ec.length ≤ m →
      (∀ e ∈ Ec, e.u < e.v ∧ e.v < A.numVerts ∧ e.weight.totalDegree ≤ Δ) →
      ∀ (w : Nat → F),
        ∃ (R : MvPolynomial (Fin n) F)
          (pairs : List (MvPolynomial (Fin n) F × MvPolynomial (Fin n) F)),
          R.totalDegree ≤ (L + 1) * Δ ∧
          pairs.length ≤ Ec.length ∧
          (∀ uv ∈ pairs, MvPolynomial.eval (0 : Fin n → F) uv.1 = 0 ∧
            MvPolynomial.eval (0 : Fin n → F) uv.2 = 0) ∧
          ∑ k ∈ Finset.range A.numVerts,
            MvPolynomial.C (w k) * (evalWithBase base (E_rem ++ Ec) A.numVerts).getD k 0 =
            R + (pairs.map fun uv => uv.1 * uv.2).sum := by
    intro m
    induction m with
    | zero =>
        intro Ec hEc _ w
        have hnil : Ec = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hEc)
        subst hnil
        rw [List.append_nil]
        refine ⟨∑ k ∈ Finset.range A.numVerts,
          MvPolynomial.C (w k) * (evalWithBase base E_rem A.numVerts).getD k 0,
          [], ?_, by simp, by simp, by simp⟩
        refine MvPolynomial.totalDegree_finsetSum_le fun k hk => ?_
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        have hdeg := totalDegree_evalWithBase_rem_le E_rem hrem_wf hL base 0 hbase_deg k
          (Finset.mem_range.mp hk)
        simp only [MvPolynomial.totalDegree_C, zero_add]
        calc ((evalWithBase base E_rem A.numVerts).getD k 0).totalDegree
            ≤ 0 + L * Δ := hdeg
          _ = L * Δ := Nat.zero_add _
          _ ≤ (L + 1) * Δ := Nat.mul_le_mul_right Δ (Nat.le_succ L)
    | succ m ih =>
        intro Ec hEc hEc_wf w
        by_cases hEmp : Ec = []
        · subst hEmp
          rw [List.append_nil]
          refine ⟨∑ k ∈ Finset.range A.numVerts,
            MvPolynomial.C (w k) * (evalWithBase base E_rem A.numVerts).getD k 0,
            [], ?_, by simp, by simp, by simp⟩
          refine MvPolynomial.totalDegree_finsetSum_le fun k hk => ?_
          refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          have hdeg := totalDegree_evalWithBase_rem_le E_rem hrem_wf hL base 0 hbase_deg k
            (Finset.mem_range.mp hk)
          simp only [MvPolynomial.totalDegree_C, zero_add]
          calc ((evalWithBase base E_rem A.numVerts).getD k 0).totalDegree
              ≤ 0 + L * Δ := hdeg
            _ = L * Δ := Nat.zero_add _
            _ ≤ (L + 1) * Δ := Nat.mul_le_mul_right Δ (Nat.le_succ L)
        · have hpos : 0 < Ec.length := List.length_pos_of_ne_nil hEmp
          have hfin_ne : (Finset.univ : Finset (Fin Ec.length)).Nonempty :=
            ⟨⟨0, hpos⟩, Finset.mem_univ _⟩
          obtain ⟨i0, _, hi0_max⟩ := Finset.exists_max_image Finset.univ
            (fun i : Fin Ec.length => (Ec.get i).v) hfin_ne
          let e_max := Ec.get i0
          let Ec' := Ec.eraseIdx i0.val
          have hEc_perm : Ec.Perm (e_max :: Ec') := by
            have hperm_local : ∀ (l : List (UnlayeredEdge F n)) (i : Nat) (hi : i < l.length),
                l.Perm (l[i] :: l.eraseIdx i) := by
              intro l
              induction l with
              | nil => intro i hi; simp at hi
              | cons a tl ihtl =>
                  intro i hi
                  cases i with
                  | zero => simp [List.eraseIdx_zero]
                  | succ j =>
                      simp only [List.getElem_cons_succ, List.eraseIdx_cons_succ]
                      exact (List.Perm.cons a (ihtl j (Nat.lt_of_succ_lt_succ hi))).trans
                        (List.Perm.swap _ _ _)
            simpa [e_max, Ec', List.get_eq_getElem] using hperm_local Ec i0.val i0.isLt
          have he_max_mem : e_max ∈ Ec := List.get_mem Ec i0
          have he_max_wf := hEc_wf e_max he_max_mem
          have hEc'_wf : ∀ e ∈ Ec', e.u < e.v ∧ e.v < A.numVerts ∧ e.weight.totalDegree ≤ Δ :=
            fun e he => hEc_wf e (hEc_perm.symm.subset (List.mem_cons_of_mem e_max he))
          have hEc'_max : ∀ e ∈ Ec', e.u < e.v ∧ e.v ≤ e_max.v := by
            intro e he
            have he_mem : e ∈ Ec := hEc_perm.symm.subset (List.mem_cons_of_mem e_max he)
            rcases List.get_of_mem he_mem with ⟨j, rfl⟩
            exact ⟨(hEc_wf _ he_mem).1, hi0_max j (Finset.mem_univ j)⟩
          have hEc'_len : Ec'.length + 1 = Ec.length := List.length_eraseIdx_add_one i0.isLt
          have hEc'_le : Ec'.length ≤ m := by omega
          let R_rem := evalWithBase (fun k => if k = e_max.v then 1 else 0) E_rem A.numVerts
          let V := evalWithBase base (E_rem ++ Ec) A.numVerts
          let V1 := evalWithBase base (e_max :: (E_rem ++ Ec')) A.numVerts
          let V' := evalWithBase base (E_rem ++ Ec') A.numVerts
          have hperm1 : (E_rem ++ Ec).Perm (e_max :: (E_rem ++ Ec')) :=
            (List.Perm.append_left E_rem hEc_perm).trans List.perm_middle
          have hV_eq : V = V1 := evalWithBase_perm base hperm1 A.numVerts
          have hdiff := reachRem_linear_diff base E_rem Ec' e_max
            ⟨he_max_wf.1, he_max_wf.2.1⟩
            (fun e he => ⟨(hrem_wf e he).1, (hrem_wf e he).2.1⟩)
            hEc'_max
          change ∀ k < A.numVerts,
            V1.getD k 0 - V'.getD k 0 = (V'.getD e_max.u 0 * e_max.weight) * R_rem.getD k 0 at hdiff
          let tailSum : MvPolynomial (Fin n) F :=
            ∑ k ∈ Finset.range A.numVerts, MvPolynomial.C (w k) * R_rem.getD k 0
          let Q : MvPolynomial (Fin n) F := e_max.weight * tailSum
          have htail_deg : tailSum.totalDegree ≤ L * Δ := by
            refine MvPolynomial.totalDegree_finsetSum_le fun k hk => ?_
            refine (MvPolynomial.totalDegree_mul _ _).trans ?_
            have hR_deg := totalDegree_evalWithBase_rem_le E_rem hrem_wf hL
              (fun x => if x = e_max.v then 1 else 0) 0
              (fun x _ => by split_ifs <;> simp) k (Finset.mem_range.mp hk)
            simp only [MvPolynomial.totalDegree_C, zero_add] at hR_deg ⊢
            exact hR_deg
          have hQ_deg : Q.totalDegree ≤ (L + 1) * Δ := by
            refine (MvPolynomial.totalDegree_mul _ _).trans ?_
            calc e_max.weight.totalDegree + tailSum.totalDegree
                ≤ Δ + L * Δ := Nat.add_le_add he_max_wf.2.2 htail_deg
              _ = (L + 1) * Δ := by ring
          have hsplit_V :
              ∑ k ∈ Finset.range A.numVerts, MvPolynomial.C (w k) * V.getD k 0 =
              ∑ k ∈ Finset.range A.numVerts, MvPolynomial.C (w k) * V'.getD k 0 +
                V'.getD e_max.u 0 * Q := by
            rw [hV_eq]
            have hcon : ∑ k ∈ Finset.range A.numVerts, MvPolynomial.C (w k) * V1.getD k 0 =
                ∑ k ∈ Finset.range A.numVerts,
                  (MvPolynomial.C (w k) * V'.getD k 0 +
                    (V'.getD e_max.u 0 * e_max.weight) * (MvPolynomial.C (w k) * R_rem.getD k 0)) := by
              refine Finset.sum_congr rfl fun k hk => ?_
              have hk' := Finset.mem_range.mp hk
              have h1 := eq_add_of_sub_eq (hdiff k hk')
              rw [h1]
              ring
            rw [hcon, Finset.sum_add_distrib, ← Finset.mul_sum]
            change _ + (V'.getD e_max.u 0 * e_max.weight) * tailSum = _
            dsimp only [Q]
            ring
          let c_u : F := MvPolynomial.eval (0 : Fin n → F) (V'.getD e_max.u 0)
          let c_Q : F := MvPolynomial.eval (0 : Fin n → F) Q
          let A' : MvPolynomial (Fin n) F := constShift (V'.getD e_max.u 0)
          let B' : MvPolynomial (Fin n) F := constShift Q
          have hquad_step :
              V'.getD e_max.u 0 * Q =
              MvPolynomial.C c_u * B' + A' * B' + MvPolynomial.C c_Q * V'.getD e_max.u 0 := by
            dsimp only [A', B', constShift]
            ring
          let w' : Nat → F := fun k => w k + (if k = e_max.u then c_Q else 0)
          have hw'_sum :
              ∑ k ∈ Finset.range A.numVerts, MvPolynomial.C (w k) * V'.getD k 0 +
                MvPolynomial.C c_Q * V'.getD e_max.u 0 =
              ∑ k ∈ Finset.range A.numVerts, MvPolynomial.C (w' k) * V'.getD k 0 := by
            have heu_lt : e_max.u < A.numVerts := Nat.lt_trans he_max_wf.1 he_max_wf.2.1
            have hadd : ∑ k ∈ Finset.range A.numVerts, MvPolynomial.C (w' k) * V'.getD k 0 =
                ∑ k ∈ Finset.range A.numVerts,
                  (MvPolynomial.C (w k) * V'.getD k 0 +
                    if k = e_max.u then MvPolynomial.C c_Q * V'.getD e_max.u 0 else 0) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              dsimp only [w']
              split_ifs with hku
              · subst hku; rw [map_add, add_mul]
              · simp
            rw [hadd, Finset.sum_add_distrib, Finset.sum_ite_eq']
            simp [heu_lt]
          obtain ⟨R_prev, pairs_prev, hRp_deg, hp_len, hp_0, hprev_eq⟩ :=
            ih Ec' hEc'_le hEc'_wf w'
          let R_new : MvPolynomial (Fin n) F := R_prev + MvPolynomial.C c_u * B'
          refine ⟨R_new, (A', B') :: pairs_prev, ?_, ?_, ?_, ?_⟩
          · refine (MvPolynomial.totalDegree_add _ _).trans (max_le hRp_deg ?_)
            refine (MvPolynomial.totalDegree_mul _ _).trans ?_
            have hB' : B'.totalDegree ≤ (L + 1) * Δ :=
              (totalDegree_constShift_le Q).trans hQ_deg
            simpa using hB'
          · simp only [List.length_cons]; omega
          · intro uv huv
            simp only [List.mem_cons] at huv
            rcases huv with rfl | huv'
            · exact ⟨(mem_zeroOriginIdeal_iff _).mp (constShift_mem_zeroOriginIdeal _),
                (mem_zeroOriginIdeal_iff _).mp (constShift_mem_zeroOriginIdeal _)⟩
            · exact hp_0 uv huv'
          · rw [hsplit_V, hquad_step]
            have hrearr :
                ∑ k ∈ Finset.range A.numVerts, MvPolynomial.C (w k) * V'.getD k 0 +
                  (MvPolynomial.C c_u * B' + A' * B' + MvPolynomial.C c_Q * V'.getD e_max.u 0) =
                (∑ k ∈ Finset.range A.numVerts, MvPolynomial.C (w' k) * V'.getD k 0) +
                  MvPolynomial.C c_u * B' + A' * B' := by
              rw [← hw'_sum]
              ring
            rw [hrearr]
            change (∑ k ∈ Finset.range A.numVerts, MvPolynomial.C (w' k) * V'.getD k 0) +
              MvPolynomial.C c_u * B' + A' * B' =
              R_prev + MvPolynomial.C c_u * B' +
                (A' * B' + (pairs_prev.map fun uv => uv.1 * uv.2).sum)
            rw [hprev_eq]
            ring
  let wSnk : Nat → F := fun k => if k = A.snk then 1 else 0
  obtain ⟨R, pairs, hR_deg, hp_len, hp_0, hEq⟩ := hgen E_cut.length E_cut le_rfl hcut_wf wSnk
  have hLHS : ∑ k ∈ Finset.range A.numVerts,
      MvPolynomial.C (wSnk k) * (evalWithBase base (E_rem ++ E_cut) A.numVerts).getD k 0 =
      A.toMvPoly := by
    have hperm_eq := evalWithBase_perm base hperm A.numVerts
    have hcon : ∀ k ∈ Finset.range A.numVerts,
        MvPolynomial.C (wSnk k) * (evalWithBase base (E_rem ++ E_cut) A.numVerts).getD k 0 =
        if k = A.snk then (evalWithBase base (E_rem ++ E_cut) A.numVerts).getD A.snk 0 else 0 := by
      intro k _
      dsimp only [wSnk]
      split_ifs with hks
      · subst hks; simp
      · simp
    rw [Finset.sum_congr rfl hcon, Finset.sum_ite_eq']
    simp only [Finset.mem_range.mpr hWF.2.1, ↓reduceIte]
    rw [← hperm_eq]
    rfl
  refine ⟨R, pairs, hR_deg, hp_len, hp_0, ?_⟩
  rwa [hLHS] at hEq

end UnlayeredPolyABP

/-! ## Section 3: Unlayered `Ω(n log n / (log log n + log Δ))` Bounds & `ABP` Bridge -/

private theorem list_map_prod_sum_eq_fin_sum {F : Type} [CommRing F] {n : Nat}
    (pairs : List (MvPolynomial (Fin n) F × MvPolynomial (Fin n) F)) :
    (pairs.map fun uv => uv.1 * uv.2).sum =
      ∑ i : Fin pairs.length, (pairs.get i).1 * (pairs.get i).2 := by
  induction pairs with
  | nil => simp
  | cons a tl ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ]
      rw [ih]
      rfl

private theorem unlayered_zero_dim_powerSum_of_cut {F : Type} [Field F] {n d Δ L : Nat}
    (hd : 1 ≤ d) (hdF : (d : F) ≠ 0)
    (A : UnlayeredPolyABP F n Δ) (hWF : A.WellFormed)
    (hComp : A.toMvPoly = powerSumPoly F n d)
    (E_rem E_cut : List (UnlayeredEdge F n))
    (hperm : A.edges.Perm (E_rem ++ E_cut))
    (hrem_wf : ∀ e ∈ E_rem, e.u < e.v ∧ e.v < A.numVerts ∧ e.weight.totalDegree ≤ Δ)
    (hcut_wf : ∀ e ∈ E_cut, e.u < e.v ∧ e.v < A.numVerts ∧ e.weight.totalDegree ≤ Δ)
    (hL : ∀ k < A.numVerts, (UnlayeredPolyABP.dagDepthList E_rem A.numVerts).getD k 0 ≤ L)
    (hLD : (L + 1) * Δ < d) :
    n ≤ 2 * E_cut.length := by
  obtain ⟨R, pairs, hR_deg, hp_len, hp_0, hEq⟩ :=
    UnlayeredPolyABP.unlayeredABP_edge_cut_decomp A hWF E_rem E_cut hperm hrem_wf hcut_wf hL
  have hR_lt : R.totalDegree < d := lt_of_le_of_lt hR_deg hLD
  let A_fn : Fin pairs.length → MvPolynomial (Fin n) F := fun i => (pairs.get i).1
  let B_fn : Fin pairs.length → MvPolynomial (Fin n) F := fun i => (pairs.get i).2
  have hPow_eq : powerSumPoly F n d = R + ∑ i : Fin pairs.length, A_fn i * B_fn i := by
    rw [← hComp, hEq, list_map_prod_sum_eq_fin_sum]
  have hlb := zero_dim_powerSum_decomp_lb hd hdF (Finset.univ : Finset (Fin pairs.length))
    R A_fn B_fn hR_lt
    (fun i _ => (hp_0 (pairs.get i) (List.get_mem pairs i)).1)
    (fun i _ => (hp_0 (pairs.get i) (List.get_mem pairs i)).2)
    hPow_eq
  simp only [Finset.card_univ, Fintype.card_fin] at hlb
  omega

private theorem log2_lt_of_lt_pow {a k : Nat} (ha : 0 < a) (h : a < 2 ^ k) :
    Nat.log 2 a < k := by
  by_contra hge
  have hk_le : k ≤ Nat.log 2 a := Nat.le_of_not_lt hge
  have h1 : 2 ^ k ≤ 2 ^ Nat.log 2 a := Nat.pow_le_pow_right (by omega) hk_le
  have h2 : 2 ^ Nat.log 2 a ≤ a := Nat.pow_log_le_self 2 (by omega)
  omega

private theorem le_log2_of_pow_le {a k : Nat} (h : 2 ^ k ≤ a) :
    k ≤ Nat.log 2 a := by
  by_contra hlt
  have h1 : Nat.log 2 a + 1 ≤ k := Nat.lt_of_not_ge hlt
  have h2 : a < 2 ^ (Nat.log 2 a + 1) := Nat.lt_pow_succ_log_self (by omega) a
  have h3 : 2 ^ (Nat.log 2 a + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) h1
  omega

/-- **Unlayered `Ω(n log n / (log log n + log Δ))` ABP Lower Bound
(`cksv_unlayered_valiant_cut_abp_lb`, `CKSV '22` Theorem 1.2):**
Over any field `F` with `(n : F) ≠ 0`, `4 ≤ n`, and `1 ≤ Δ < n`, every well-formed unlayered
topological `UnlayeredPolyABP F n Δ` computing `powerSumPoly F n n` satisfies
- `n ≤ 2 * A.edges.length` and
- `n * Nat.log 2 n ≤ 2 * (Nat.log 2 (Nat.log 2 n) + Nat.log 2 Δ + 3) * A.edges.length`. -/
theorem cksv_unlayered_valiant_cut_abp_lb {F : Type} [Field F] {n Δ : Nat}
    (hn : 4 ≤ n) (hnF : (n : F) ≠ 0) (hΔ : 1 ≤ Δ) (hΔn : Δ < n)
    (A : UnlayeredPolyABP F n Δ) (hWF : A.WellFormed)
    (hComp : A.toMvPoly = powerSumPoly F n n) :
    n ≤ 2 * A.edges.length ∧
    n * Nat.log 2 n ≤
      2 * (Nat.log 2 (Nat.log 2 n) + Nat.log 2 Δ + 3) * A.edges.length := by
  let s : Nat := A.edges.length
  have hn_pos : 1 ≤ n := by omega
  have hlin : n ≤ 2 * s := by
    have h := unlayered_zero_dim_powerSum_of_cut hn_pos hnF A hWF hComp [] A.edges
      (by simp) (by simp) (fun e he => hWF.2.2 e he)
      (fun k hk =>
        le_trans
          (UnlayeredPolyABP.dagDepth_getD_le_length ([] : List (UnlayeredEdge F n))
            (fun e he => by simp at he) hk)
          (by simp : (([] : List (UnlayeredEdge F n)).length : Nat) ≤ 0))
      (by simpa using hΔn)
    exact h
  have hs_ge2 : 2 ≤ s := by omega
  -- Total degree of `A.toMvPoly` is at most `s * Δ`, hence `n ≤ s * Δ`.
  have hnsΔ : n ≤ s * Δ := by
    by_contra hlt
    have hlt' : s * Δ < n := Nat.lt_of_not_ge hlt
    have hL : ∀ k < A.numVerts, (UnlayeredPolyABP.dagDepthList A.edges A.numVerts).getD k 0 ≤ s :=
      fun k hk => UnlayeredPolyABP.dagDepth_getD_le_length A.edges
        (fun e he => ⟨(hWF.2.2 e he).1, (hWF.2.2 e he).2.1⟩) hk
    have hdeg := UnlayeredPolyABP.totalDegree_evalWithBase_rem_le A.edges
      (fun e he => hWF.2.2 e he) hL (fun k => if k = A.src then (1 : MvPolynomial (Fin n) F) else 0)
      0 (fun k _ => by split_ifs <;> simp) A.snk hWF.2.1
    change A.toMvPoly.totalDegree ≤ 0 + s * Δ at hdeg
    have hR_lt : A.toMvPoly.totalDegree < n := by omega
    have h0 := zero_dim_powerSum_decomp_lb hn_pos hnF (Finset.univ : Finset (Fin 0))
      A.toMvPoly Fin.elim0 Fin.elim0 hR_lt
      (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
      (by simpa using hComp.symm)
    simp at h0
    omega
  refine ⟨hlin, ?_⟩
  have hlogn_ge2 : 2 ≤ Nat.log 2 n := le_log2_of_pow_le (by omega : 2 ^ 2 ≤ n)
  by_cases hbig : n * Nat.log 2 n ≤ s
  · have hpos_fac : 1 ≤ 2 * (Nat.log 2 (Nat.log 2 n) + Nat.log 2 Δ + 3) := by omega
    calc n * Nat.log 2 n
        ≤ s := hbig
      _ = 1 * s := (one_mul s).symm
      _ ≤ (2 * (Nat.log 2 (Nat.log 2 n) + Nat.log 2 Δ + 3)) * s :=
          Nat.mul_le_mul_right s hpos_fac
  · have hs_lt : s < n * Nat.log 2 n := Nat.lt_of_not_ge hbig
    let m : Nat := Nat.log 2 s + 1
    have hs_lt_m : s < 2 ^ m := Nat.lt_pow_succ_log_self (by omega) s
    let k : Nat := Nat.log 2 ((n - 1) / Δ)
    have hq_pos : 1 ≤ (n - 1) / Δ := Nat.div_pos (by omega) hΔ
    have h2k_le : 2 ^ k ≤ (n - 1) / Δ := Nat.pow_log_le_self 2 (by omega)
    have h2k_Δ : 2 ^ k * Δ ≤ n - 1 :=
      (Nat.mul_le_mul_right Δ h2k_le).trans (Nat.div_mul_le_self (n - 1) Δ)
    have hq_lt_s : (n - 1) / Δ < s := by
      have hmul : ((n - 1) / Δ) * Δ ≤ n - 1 := Nat.div_mul_le_self (n - 1) Δ
      by_contra hge
      have h1 : s * Δ ≤ ((n - 1) / Δ) * Δ := Nat.mul_le_mul_right Δ (Nat.le_of_not_lt hge)
      omega
    have hk_lt_m : k < m := log2_lt_of_lt_pow hq_pos (Nat.lt_trans hq_lt_s hs_lt_m)
    let r : Nat := m - k
    have hr_le_m : r ≤ m := Nat.sub_le m k
    -- Map edges to their `msbDiff` in `[0, m)` along `dagDepthList A.edges A.numVerts`.
    let dp := UnlayeredPolyABP.dagDepthList A.edges A.numVerts
    have hdp_mono : ∀ e ∈ A.edges, dp.getD e.u 0 < dp.getD e.v 0 :=
      UnlayeredPolyABP.dagDepth_strict_mono A.edges
        fun e he => ⟨(hWF.2.2 e he).1, (hWF.2.2 e he).2.1⟩
    have hdp_lt : ∀ v < A.numVerts, dp.getD v 0 < 2 ^ m := fun v hv => by
      have hle := UnlayeredPolyABP.dagDepth_getD_le_length A.edges
        (fun e he => ⟨(hWF.2.2 e he).1, (hWF.2.2 e he).2.1⟩) hv
      exact Nat.lt_of_le_of_lt hle hs_lt_m
    let bOf : UnlayeredEdge F n → Nat := fun e => msbDiff (dp.getD e.u 0) (dp.getD e.v 0) m
    let weight : Nat → Nat := fun b => (A.edges.filter fun e => bOf e == b).length
    have hweight_sum : ∑ b ∈ Finset.range m, weight b = s := by
      have hsum_filt : ∀ es : List (UnlayeredEdge F n),
          (∀ e ∈ es, bOf e < m) →
          ∑ b ∈ Finset.range m, (es.filter fun e => bOf e == b).length = es.length := by
        intro es hes
        induction es with
        | nil => simp
        | cons e es ih =>
            have he_lt := hes e (by simp)
            have hes' := ih fun e' he' => hes e' (by simp [he'])
            have hstep : ∑ b ∈ Finset.range m,
                ((e :: es).filter fun e' => bOf e' == b).length =
                ∑ b ∈ Finset.range m,
                  ((es.filter fun e' => bOf e' == b).length +
                    if b = bOf e then 1 else 0) := by
              refine Finset.sum_congr rfl fun b _ => ?_
              rw [List.filter_cons]
              by_cases hb : b = bOf e
              · simp [hb]
              · have hbeq : (bOf e == b) = false := beq_false_of_ne (fun h => hb h.symm)
                simp [hbeq, hb]
            rw [hstep, Finset.sum_add_distrib, hes', Finset.sum_ite_eq']
            simp [he_lt]
      exact hsum_filt A.edges fun e he =>
        (msbDiff_spec_of_lt (hdp_mono e he) (hdp_lt e.v (hWF.2.2 e he).2.1)).1
    obtain ⟨D, hD_sub, hD_card, _, hD_w⟩ := exists_light_bit_buckets m r hr_le_m weight
    let E_cut := A.edges.filter fun e => decide (bOf e ∈ D)
    let E_rem := A.edges.filter fun e => !decide (bOf e ∈ D)
    have hperm : A.edges.Perm (E_rem ++ E_cut) := by
      have hpart : ∀ l : List (UnlayeredEdge F n),
          l.Perm (l.filter (fun e => !decide (bOf e ∈ D)) ++ l.filter (fun e => decide (bOf e ∈ D))) := by
        intro l
        induction l with
        | nil => simp
        | cons a tl ihtl =>
            cases hb : decide (bOf a ∈ D)
            · simp only [List.filter_cons, hb, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
                List.cons_append]
              exact List.Perm.cons a ihtl
            · simp only [List.filter_cons, hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              exact (List.Perm.cons a ihtl).trans List.perm_middle.symm
      exact hpart A.edges
    have hEcut_len : E_cut.length ≤ ∑ b ∈ D, weight b := by
      -- Every edge `e ∈ E_cut` falls into its unique bucket `bOf e ∈ D`.
      have hsum_cut : ∀ es : List (UnlayeredEdge F n),
          (es.filter fun e => decide (bOf e ∈ D)).length ≤
            ∑ b ∈ D, (es.filter fun e => bOf e == b).length := by
        intro es
        induction es with
        | nil => simp
        | cons e es ih =>
            rw [List.filter_cons]
            by_cases hmem : bOf e ∈ D
            · simp only [decide_eq_true hmem, ↓reduceIte, List.length_cons]
              have hsplit_sum : ∑ b ∈ D, ((e :: es).filter fun e' => bOf e' == b).length =
                  ∑ b ∈ D, ((es.filter fun e' => bOf e' == b).length +
                    if b = bOf e then 1 else 0) := by
                refine Finset.sum_congr rfl fun b _ => ?_
                rw [List.filter_cons]
                by_cases hb : b = bOf e
                · simp [hb]
                · have hbeq : (bOf e == b) = false := beq_false_of_ne (fun h => hb h.symm)
                  simp [hbeq, hb]
              rw [hsplit_sum, Finset.sum_add_distrib, Finset.sum_ite_eq']
              simp [hmem]
              omega
            · simp only [decide_eq_false hmem]
              have hle : ∑ b ∈ D, (es.filter fun e' => bOf e' == b).length ≤
                  ∑ b ∈ D, ((e :: es).filter fun e' => bOf e' == b).length := by
                refine Finset.sum_le_sum fun b _ => ?_
                rw [List.filter_cons]
                split_ifs <;> simp
              exact ih.trans hle
      exact hsum_cut A.edges
    have hm_cut : m * E_cut.length ≤ r * s := by
      calc m * E_cut.length
          ≤ m * (∑ b ∈ D, weight b) := Nat.mul_le_mul_left m hEcut_len
        _ ≤ r * (∑ b ∈ Finset.range m, weight b) := hD_w
        _ = r * s := by rw [hweight_sum]
    -- Bound surviving longest paths in `E_rem` using `S := Finset.range m \ D`.
    let S := Finset.range m \ D
    have hS_card : S.card = k := by
      rw [Finset.card_sdiff_of_subset hD_sub, Finset.card_range, hD_card]
      omega
    have hrem_wf : ∀ e ∈ E_rem, e.u < e.v ∧ e.v < A.numVerts ∧ e.weight.totalDegree ≤ Δ :=
      fun e he => hWF.2.2 e (List.mem_filter.mp he).1
    have hcut_wf : ∀ e ∈ E_cut, e.u < e.v ∧ e.v < A.numVerts ∧ e.weight.totalDegree ≤ Δ :=
      fun e he => hWF.2.2 e (List.mem_filter.mp he).1
    have hrem_len : ∀ j < A.numVerts,
        (UnlayeredPolyABP.dagDepthList E_rem A.numVerts).getD j 0 ≤ 2 ^ k - 1 := by
      intro j hj
      obtain ⟨vs, hvs_ne, _, hvs_N, hvs_len, hvs_ch⟩ :=
        UnlayeredPolyABP.dagDepth_le_edges E_rem (fun e he => ⟨(hrem_wf e he).1, (hrem_wf e he).2.1⟩)
          j hj
      let ws := vs.map (fun v => dp.getD v 0)
      have hws_ne : ws ≠ [] := by simp [ws, hvs_ne]
      have hws_lt : ∀ w ∈ ws, w < 2 ^ m := by
        intro w hw
        rcases List.mem_map.mp hw with ⟨v, hv, rfl⟩
        exact hdp_lt v (hvs_N v hv)
      have hws_ch : ws.IsChain (fun u v => u < v ∧ msbDiff u v m ∈ S) := by
        have hch_map : ∀ xs : List Nat,
            xs.IsChain (fun u v => ∃ e ∈ E_rem, e.u = u ∧ e.v = v) →
            (xs.map fun v => dp.getD v 0).IsChain (fun u v => u < v ∧ msbDiff u v m ∈ S) := by
          intro xs hcx
          induction xs with
          | nil => simp
          | cons a tl ihl =>
              cases tl with
              | nil => simp
              | cons b tl' =>
                  have hbc := List.isChain_cons_cons.mp hcx
                  rcases hbc.1 with ⟨e, he_mem, rfl, rfl⟩
                  have heA : e ∈ A.edges := (List.mem_filter.mp he_mem).1
                  have he_notD : bOf e ∉ D := by
                    have hb := (List.mem_filter.mp he_mem).2
                    simpa using hb
                  have he_rng : bOf e ∈ Finset.range m := Finset.mem_range.mpr
                    (msbDiff_spec_of_lt (hdp_mono e heA) (hdp_lt e.v (hWF.2.2 e heA).2.1)).1
                  have he_S : msbDiff (dp.getD e.u 0) (dp.getD e.v 0) m ∈ S :=
                    Finset.mem_sdiff.mpr ⟨he_rng, he_notD⟩
                  exact List.isChain_cons_cons.mpr ⟨⟨hdp_mono e heA, he_S⟩, ihl hbc.2⟩
        exact hch_map vs hvs_ch
      have hws_pow := chain_len_le_pow_card m S.card S ws le_rfl hws_ne hws_lt hws_ch
      rw [List.length_map, hvs_len, hS_card] at hws_pow
      omega
    have hLD : (2 ^ k - 1 + 1) * Δ < n := by
      have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
      have hsub : 2 ^ k - 1 + 1 = 2 ^ k := Nat.sub_add_cancel h2k_pos
      rw [hsub]
      omega
    have hn_cut := unlayered_zero_dim_powerSum_of_cut hn_pos hnF A hWF hComp E_rem E_cut hperm
      hrem_wf hcut_wf hrem_len hLD
    have hmn_rs : m * n ≤ 2 * r * s := by
      calc m * n
          ≤ m * (2 * E_cut.length) := Nat.mul_le_mul_left m hn_cut
        _ = 2 * (m * E_cut.length) := by ring
        _ ≤ 2 * (r * s) := Nat.mul_le_mul_left 2 hm_cut
        _ = 2 * r * s := by ring
    have hlogn_le_m : Nat.log 2 n ≤ m := by
      have h1 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
      have h2 : n < 2 ^ (m + 1) := by
        calc n ≤ 2 * s := hlin
          _ < 2 * 2 ^ m := Nat.mul_lt_mul_of_pos_left hs_lt_m (by omega)
          _ = 2 ^ (m + 1) := by conv_rhs => rw [Nat.pow_succ']
      exact Nat.le_of_lt_succ (log2_lt_of_lt_pow (by omega) h2)
    have hlogn_le_kΔ : Nat.log 2 n ≤ k + Nat.log 2 Δ + 1 := by
      have hq1 : n ≤ ((n - 1) / Δ + 1) * Δ := by
        have hlt := Nat.lt_div_mul_add (a := n - 1) hΔ
        have : ((n - 1) / Δ + 1) * Δ = (n - 1) / Δ * Δ + Δ := by ring
        omega
      have hq2 : (n - 1) / Δ + 1 ≤ 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by omega) _
      have hΔ2 : Δ < 2 ^ (Nat.log 2 Δ + 1) := Nat.lt_pow_succ_log_self (by omega) Δ
      have hn_lt : n < 2 ^ (k + Nat.log 2 Δ + 2) := by
        calc n ≤ ((n - 1) / Δ + 1) * Δ := hq1
          _ < 2 ^ (k + 1) * 2 ^ (Nat.log 2 Δ + 1) := by
              nlinarith
          _ = 2 ^ (k + Nat.log 2 Δ + 2) := by
              rw [← pow_add]; congr 1; omega
      exact Nat.le_of_lt_succ (log2_lt_of_lt_pow (by omega) hn_lt)
    have hm_le : m ≤ Nat.log 2 n + Nat.log 2 (Nat.log 2 n) + 2 := by
      have h2m : 2 ^ (m - 1) ≤ s := Nat.pow_log_le_self 2 (by omega)
      have hn1 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by omega) n
      have hl1 : Nat.log 2 n < 2 ^ (Nat.log 2 (Nat.log 2 n) + 1) :=
        Nat.lt_pow_succ_log_self (by omega) (Nat.log 2 n)
      have h2m_lt : 2 ^ (m - 1) < 2 ^ (Nat.log 2 n + Nat.log 2 (Nat.log 2 n) + 2) := by
        calc 2 ^ (m - 1) ≤ s := h2m
          _ < n * Nat.log 2 n := hs_lt
          _ < 2 ^ (Nat.log 2 n + 1) * 2 ^ (Nat.log 2 (Nat.log 2 n) + 1) := by nlinarith
          _ = 2 ^ (Nat.log 2 n + Nat.log 2 (Nat.log 2 n) + 2) := by
              rw [← pow_add]; congr 1; omega
      have hlt_pow := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp h2m_lt
      omega
    have hr_le : r ≤ Nat.log 2 (Nat.log 2 n) + Nat.log 2 Δ + 3 := by
      dsimp only [r]
      omega
    calc n * Nat.log 2 n
        ≤ n * m := Nat.mul_le_mul_left n hlogn_le_m
      _ = m * n := Nat.mul_comm n m
      _ ≤ 2 * r * s := hmn_rs
      _ ≤ 2 * (Nat.log 2 (Nat.log 2 n) + Nat.log 2 Δ + 3) * s := by
          exact Nat.mul_le_mul_right s (Nat.mul_le_mul_left 2 hr_le)

/-- Embed any standard `WeaklySkewAndABPEquivCore.ABP F n` into `UnlayeredPolyABP F n 1`. -/
noncomputable def abpToUnlayeredPolyABP {F : Type} [CommRing F] {n : Nat}
    (A : ABP F n) : UnlayeredPolyABP F n 1 where
  numVerts := A.numVerts
  src := A.src
  snk := A.snk
  edges := A.edges.map fun e => ⟨e.u, e.v, e.label.eval MvPolynomial.C MvPolynomial.X⟩

private theorem abpLabel_totalDegree_le_one {F : Type} [CommRing F] {n : Nat}
    (lbl : ABPLabel F n) :
    (lbl.eval (MvPolynomial.C : F →+* MvPolynomial (Fin n) F) MvPolynomial.X).totalDegree ≤ 1 := by
  cases lbl with
  | const c => simp [ABPLabel.eval]
  | var i =>
      simpa [ABPLabel.eval, MvPolynomial.X] using
        MvPolynomial.totalDegree_monomial_le (Finsupp.single i 1) (1 : F)
  | scaleVar c i =>
      dsimp only [ABPLabel.eval]
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have hX : (MvPolynomial.X i : MvPolynomial (Fin n) F).totalDegree ≤ 1 := by
        simpa [MvPolynomial.X] using MvPolynomial.totalDegree_monomial_le (Finsupp.single i 1) (1 : F)
      simpa using hX

/-- Well-formedness and semantic polynomial preservation for `abpToUnlayeredPolyABP`. -/
theorem abpToUnlayeredPolyABP_spec {F : Type} [CommRing F] {n : Nat}
    (A : ABP F n) (hWF : A.WellFormed = true) :
    (abpToUnlayeredPolyABP A).WellFormed ∧
    (abpToUnlayeredPolyABP A).toMvPoly = A.toMvPoly ∧
    (abpToUnlayeredPolyABP A).edges.length = A.edges.length := by
  simp only [ABP.WellFormed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hWF
  refine ⟨⟨hWF.1.1, hWF.1.2, fun e' he' => ?_⟩, ?_, List.length_map _⟩
  · rcases List.mem_map.mp he' with ⟨e, he, rfl⟩
    exact ⟨(hWF.2 e he).1, (hWF.2 e he).2, abpLabel_totalDegree_le_one e.label⟩
  · have hlen_ev : ∀ k : Nat,
        (evalABPVerts A.src A.edges (MvPolynomial.C : F →+* MvPolynomial (Fin n) F)
          MvPolynomial.X k).length = k := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
          dsimp only [evalABPVerts, stepABPVal]
          rw [List.length_append, List.length_singleton, ih]
    have hev : ∀ k : Nat,
        UnlayeredPolyABP.evalWithBase (fun k => if k = A.src then 1 else 0)
          (abpToUnlayeredPolyABP A).edges k =
        evalABPVerts A.src A.edges (MvPolynomial.C : F →+* MvPolynomial (Fin n) F) MvPolynomial.X k := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
          dsimp only [UnlayeredPolyABP.evalWithBase, evalABPVerts, stepABPVal]
          rw [ih, hlen_ev k]
          dsimp only [abpToUnlayeredPolyABP]
          have hsum : (((A.edges.map fun e =>
              (⟨e.u, e.v, e.label.eval MvPolynomial.C MvPolynomial.X⟩ : UnlayeredEdge F n)).filter
                fun e => e.v == k).map fun e =>
                (evalABPVerts A.src A.edges MvPolynomial.C MvPolynomial.X k).getD e.u 0 * e.weight).sum =
              ((A.edges.filter fun e => e.v == k).map fun e =>
                (evalABPVerts A.src A.edges MvPolynomial.C MvPolynomial.X k).getD e.u 0 *
                  e.label.eval MvPolynomial.C MvPolynomial.X).sum := by
            rw [List.filter_map, List.map_map]
            rfl
          rw [hsum]
    have hto : (abpToUnlayeredPolyABP A).toMvPoly =
        (UnlayeredPolyABP.evalWithBase (fun k => if k = A.src then 1 else 0)
          (abpToUnlayeredPolyABP A).edges A.numVerts).getD A.snk 0 := rfl
    rw [hto, hev A.numVerts]
    rfl

/-- **Unlayered Standard `ABP` `Ω(n log n / log log n)` Lower Bound
(`cksv_unlayered_standard_abp_lb`):**
Over any field `F` with `(n : F) ≠ 0` and `4 ≤ n`, every well-formed `WeaklySkewAndABPEquivCore.ABP F n`
computing `powerSumPoly F n n` satisfies
`n ≤ 2 * A.edges.length` and
`n * Nat.log 2 n ≤ 2 * (Nat.log 2 (Nat.log 2 n) + 3) * A.edges.length`. -/
theorem cksv_unlayered_standard_abp_lb {F : Type} [Field F] {n : Nat}
    (hn : 4 ≤ n) (hnF : (n : F) ≠ 0)
    (A : ABP F n) (hWF : A.WellFormed = true)
    (hComp : A.toMvPoly = powerSumPoly F n n) :
    n ≤ 2 * A.edges.length ∧
    n * Nat.log 2 n ≤
      2 * (Nat.log 2 (Nat.log 2 n) + 3) * A.edges.length := by
  have hsp := abpToUnlayeredPolyABP_spec A hWF
  have hlb := cksv_unlayered_valiant_cut_abp_lb hn hnF (le_refl 1) (by omega)
    (abpToUnlayeredPolyABP A) hsp.1 (hsp.2.1.trans hComp)
  simpa [hsp.2.2, Nat.log_one_right] using hlb

/-- Concrete finite `decide` witness verifying Valiant MSB bit-bucket reduction parameters:
for `m = 5` bits (`N ≤ 32`) and dropping `r = 2` buckets, surviving path length is at most
`2 ^ (5 - 2) - 1 = 7`, and greedy light-bucket selection satisfies `5 * cut ≤ 2 * total`. -/
theorem valiantCut_decide_witness :
    (2 ^ (5 - 2) - 1 = 7) ∧
    (let ws : List Nat := [12, 3, 9, 2, 14]
     let sortedMin2 := 2 + 3
     5 * sortedMin2 ≤ 2 * ws.sum) ∧
    (msbDiff 5 6 5 = 1 ∧ msbDiff 3 19 5 = 4) := by
  decide

end PNP.CKSVUnlayeredValiantCutLB
