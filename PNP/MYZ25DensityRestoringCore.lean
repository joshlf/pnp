/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GPWBlockMinEntropyDensityRestore
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Density-Restoring Partition & Entropy-Increment Core (`MYZ '25`)

This module formalizes the finite-domain `γ`-density condition (`γ = 1 - 0.1 / log₂ n`), the
greedy density-restoring partition (`Algorithm 2`, `Lemma 8`), and the exact rational/real
entropy-increment repairs from Xinyu Mao, Guangxu Yang, and Jiapeng Zhang (*Gadgetless Lifting
Beats Round Elimination: Improved Lower Bounds for Pointer Chasing*, *16th ITCS*, LIPIcs Vol. 325,
pp. 75:1–75:14, 2025, `https://doi.org/10.4230/LIPIcs.ITCS.2025.75`):

1. **Exact Integer-Power `γ`-Density & GPW Bridge (`Section 1`):**
   - Formalizes `MYZDense A J` via the exact tenth-power inequality
     `(|A[x|_K = β]| * n ^ |K|) ^ 10 ≤ |A| ^ 10 * 2 ^ |K|` (for every nonempty `K ⊆ J`), matching
     `γ = 1 - 1 / (10 · log₂ n)` without transcendental rounding errors, and links directly to
     `PNP.GPWBlockMinEntropyDensityRestore.{BlockMinEntropyDense, projRep}`.
   - Proves the odd-`n` parity density guard for `n ≥ 2` (`((n + 1) / 2) ^ 10 * 2 < n ^ 10`,
     alongside the `n = 1` failure witness), repairing the `|supp(X(z_{ρ-1}))| ≤ n / 2` boundary.
2. **Repaired Greedy Density-Restoring Partition (`Algorithm 2` / `Lemma 8`, `Section 2`):**
   - Implements `myzDensityPartition` (`[n]^{I_i}` range and static `origJ` inside the greedy loop),
     proving `myz25_lemma8_density_restoring_partition`: complete disjointness, coordinate fixing,
     residual `γ`-density on `J \ I_i`, the tenth-power deficiency inequality, and the `log₂`
     deficiency-increment bound `myz25_lemma8_deficiency_real`.
3. **Explicit `57`-Point `[8]^2` Counterexample to Mutating `J := J \ I_i` (`Section 3`):**
   - Implements the printed mutating loop `buggyAlg2` and constructs the `57`-point `Nodup` subset
     `witnessX57 ⊆ [8]^2` (`{0} × [8] ∪ {1..7} × [7]`), proving that `buggyAlg2` outputs a piece
     violating `MYZDense` on `J \ I_i` whereas `myzDensityPartition` produces an all-dense partition.
4. **Entropy-Sum Repair (`3 / 2` via `e² < 8`) & `19 / 5670` Threshold Constants (`Section 4`):**
   - Refutes the printed `Eq. (4)` bound `E[δ_j] ≤ 1` (`1 / ln 2 > 1` and uniform `m = 6` witness
     `6 ^ 6 = 46656 > 46080 = 2 ^ 6 * 6!`).
   - Proves the elementary telescoping inequality `∑ p_i · ln(1 / S_i) ≤ 1` and
     `∑ p_i · log₂(1 / S_i) ≤ 3 / 2` using `Real.exp 2 < 8` (`2 / 3 ≤ Real.log 2`), together with the
     binary-split entropy bound `H₂ ≤ 1` and exact constants `(27 / 25) ^ 10 > 2`,
     `19 / 5670 > 1 / 300`, and `(81 / 125) < 2 / 3`.

## References

- Xinyu Mao, Guangxu Yang, and Jiapeng Zhang (2025), *Gadgetless Lifting Beats Round Elimination:
  Improved Lower Bounds for Pointer Chasing*, *16th ITCS*, LIPIcs Vol. 325, pp. 75:1–75:14,
  `https://doi.org/10.4230/LIPIcs.ITCS.2025.75`.
- Mika Göös, Toniann Pitassi, and Thomas Watson (2015 / 2018), *Deterministic communication vs.
  partition number*, *56th IEEE FOCS* (2015), pp. 1077–1088; *SIAM J. Comput.* 47(6):2435–2459
  (2018), `doi:10.1137/16M1082007`.
- Mika Göös, Toniann Pitassi, and Thomas Watson (2017), *Query-to-communication lifting for BPP*,
  *58th IEEE FOCS*, pp. 132–143, `doi:10.1109/FOCS.2017.21`.
-/

set_option autoImplicit false

namespace PNP.MYZ25DensityRestoringCore

open scoped BigOperators
open PNP.TreeCPDensityCore
open PNP.GPWBlockMinEntropyDensityRestore

/-! ## Section 1: Integer-Power `γ`-Density, GPW Bridge, & Odd-`n` Guard -/

/-- Exact integer formulation of `MYZ '25` `γ`-density for `γ = 1 - 0.1 / log₂ n`:
every nonempty `Nodup` coordinate subset `K ⊆ J` and pattern `β ∈ [n]^N` satisfies
`(|A[x|_K = β]| * n ^ |K|) ^ 10 ≤ |A| ^ 10 * 2 ^ |K|`. -/
def MYZDense {N n : Nat} (A : List (XDom N n)) (J : List (Fin N)) : Prop :=
  ∀ K : List (Fin N), K ≠ [] → K.Nodup → (∀ v ∈ K, v ∈ J) →
    ∀ β : XDom N n,
      ((A.filter (xAgree K β)).length * n ^ K.length) ^ 10 ≤ A.length ^ 10 * 2 ^ K.length

/-- Separated-power characterization of `MYZDense`. -/
theorem myzDense_iff_pow_sep {N n : Nat} (A : List (XDom N n)) (J : List (Fin N)) :
    MYZDense A J ↔
      ∀ K : List (Fin N), K ≠ [] → K.Nodup → (∀ v ∈ K, v ∈ J) →
        ∀ β : XDom N n,
          (A.filter (xAgree K β)).length ^ 10 * n ^ (10 * K.length) ≤
            A.length ^ 10 * 2 ^ K.length := by
  constructor
  · intro h K hKne hKnd hKsub β
    have hK := h K hKne hKnd hKsub β
    rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm K.length 10] at hK
    exact hK
  · intro h K hKne hKnd hKsub β
    have hK := h K hKne hKnd hKsub β
    rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm K.length 10]
    exact hK

/-- Monotonicity of `MYZDense` under shrinking the coordinate set `J`. -/
theorem myzDense_mono_J {N n : Nat} {A : List (XDom N n)} {J₁ J₂ : List (Fin N)}
    (hsub : ∀ v ∈ J₁, v ∈ J₂) (hD : MYZDense A J₂) : MYZDense A J₁ :=
  fun K hKne hKnd hKsub β => hD K hKne hKnd (fun v hv => hsub v (hKsub v hv)) β

/-- Any empty list is vacuously `MYZDense` on `J`. -/
theorem myzDense_nil {N n : Nat} (J : List (Fin N)) : MYZDense ([] : List (XDom N n)) J := by
  intro K hKne _ _ β
  simp [Nat.zero_pow (by decide : 0 < 10)]

/-- For `n ≥ 2`, `MYZDense A J` strictly implies GPW `BlockMinEntropyDense 9 10 A J`. -/
theorem myzDense_to_blockMinEntropyDense {N n : Nat} (hn : 2 ≤ n)
    {A : List (XDom N n)} {J : List (Fin N)} (hD : MYZDense A J) :
    BlockMinEntropyDense 9 10 A J := by
  intro K hKne hKnd hKsub β
  have hsep := (myzDense_iff_pow_sep A J).mp hD K hKne hKnd hKsub β
  have h2n : 2 * n ^ 9 ≤ n ^ 10 := by
    calc 2 * n ^ 9 ≤ n * n ^ 9 := Nat.mul_le_mul_right (n ^ 9) hn
      _ = n ^ 10 := by rw [← Nat.pow_succ']
  have hpow : (2 ^ K.length) * n ^ (9 * K.length) ≤ n ^ (10 * K.length) := by
    calc 2 ^ K.length * n ^ (9 * K.length)
        = (2 * n ^ 9) ^ K.length := by rw [Nat.mul_pow, ← Nat.pow_mul]
      _ ≤ (n ^ 10) ^ K.length := Nat.pow_le_pow_left h2n K.length
      _ = n ^ (10 * K.length) := by rw [← Nat.pow_mul]
  have hmul : (A.filter (xAgree K β)).length ^ 10 * (2 ^ K.length * n ^ (9 * K.length)) ≤
      A.length ^ 10 * 2 ^ K.length :=
    Nat.le_trans (Nat.mul_le_mul_left _ hpow) hsep
  have hre : 2 ^ K.length * ((A.filter (xAgree K β)).length ^ 10 * n ^ (9 * K.length)) ≤
      2 ^ K.length * A.length ^ 10 := by
    calc 2 ^ K.length * ((A.filter (xAgree K β)).length ^ 10 * n ^ (9 * K.length))
        = (A.filter (xAgree K β)).length ^ 10 * (2 ^ K.length * n ^ (9 * K.length)) := by ac_rfl
      _ ≤ A.length ^ 10 * 2 ^ K.length := hmul
      _ = 2 ^ K.length * A.length ^ 10 := Nat.mul_comm _ _
  exact Nat.le_of_mul_le_mul_left hre (Nat.pow_pos (by decide))

/-- When `n = M ^ 5` with `2 ≤ M`, `MYZDense A J` directly implies `MDense A J M`. -/
theorem myzDense_to_mDense {N M : Nat} (hM : 2 ≤ M)
    {A : List (XDom N (M ^ 5))} {J : List (Fin N)} (hD : MYZDense A J) :
    MDense A J M := by
  have hn : 2 ≤ M ^ 5 := by
    have hM1 : 2 ≤ M ^ 1 := by simpa using hM
    exact Nat.le_trans hM1 (Nat.pow_le_pow_right (by omega) (by decide))
  have hB := myzDense_to_blockMinEntropyDense hn hD
  refine (mDense_iff_blockMinEntropyDense A J).mpr ?_
  intro K hKne hKnd hKsub β
  have h1 := hB K hKne hKnd hKsub β
  have hpow : (M ^ 5) ^ (4 * K.length) ^ 1 ≤ (M ^ 5) ^ (9 * K.length) := by
    have : (M ^ 5) ^ (4 * K.length) ^ 1 = (M ^ 5) ^ (4 * K.length) := by simp
    rw [this]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : (A.filter (xAgree K β)).length ^ 10 * (M ^ 5) ^ (4 * K.length) ^ 1 ≤
      A.length ^ 10 := by
    exact Nat.le_trans (Nat.mul_le_mul_left _ hpow) h1
  have hsq : ((A.filter (xAgree K β)).length ^ 5 * (M ^ 5) ^ (4 * K.length)) ^ 2 ≤
      (A.length ^ 5) ^ 2 := by
    have hL : ((A.filter (xAgree K β)).length ^ 5 * (M ^ 5) ^ (4 * K.length)) ^ 2 =
        (A.filter (xAgree K β)).length ^ 10 * (M ^ 5) ^ (8 * K.length) := by
      rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
      congr 2; omega
    have hR : (A.length ^ 5) ^ 2 = A.length ^ 10 := by rw [← Nat.pow_mul]
    rw [hL, hR]
    have hle89 : (M ^ 5) ^ (8 * K.length) ≤ (M ^ 5) ^ (9 * K.length) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    exact Nat.le_trans (Nat.mul_le_mul_left _ hle89) h1
  by_contra hgt
  have hlt : A.length ^ 5 < (A.filter (xAgree K β)).length ^ 5 * (M ^ 5) ^ (4 * K.length) := by
    omega
  have hpow2 : (A.length ^ 5) ^ 2 <
      ((A.filter (xAgree K β)).length ^ 5 * (M ^ 5) ^ (4 * K.length)) ^ 2 :=
    Nat.pow_lt_pow_left hlt (by decide)
  omega

private theorem sum_filter_xAgree_cov_le {N n : Nat} (K : List (Fin N))
    (S : List (XDom N n)) :
    ∀ (A : List (XDom N n)),
      (∀ x ∈ A, ∃ β ∈ S, xAgree K β x = true) →
      A.length ≤ (S.map fun β => (A.filter (xAgree K β)).length).sum
  | [], _ => Nat.zero_le _
  | a :: as, hcov => by
      have ih := sum_filter_xAgree_cov_le K S as fun x hx =>
        hcov x (List.mem_cons_of_mem a hx)
      obtain ⟨β₀, hβ₀, hβag⟩ := hcov a List.mem_cons_self
      have step : ∀ (L : List (XDom N n)), (∃ b ∈ L, xAgree K b a = true) →
          (L.map fun β => (as.filter (xAgree K β)).length).sum + 1 ≤
            (L.map fun β => ((a :: as).filter (xAgree K β)).length).sum := by
        intro L hhex
        induction L with
        | nil => obtain ⟨_, hs, _⟩ := hhex; cases hs
        | cons b bs ihb =>
            have hsub : (bs.map fun t => (as.filter (xAgree K t)).length).sum ≤
                (bs.map fun t => ((a :: as).filter (xAgree K t)).length).sum := by
              clear ihb hhex
              induction bs with
              | nil => exact Nat.le_refl 0
              | cons t ts iht =>
                  have hle_t : (as.filter (xAgree K t)).length ≤
                      ((a :: as).filter (xAgree K t)).length := by
                    rw [List.filter_cons]
                    cases xAgree K t a <;> simp
                  simp only [List.map_cons, List.sum_cons]
                  omega
            simp only [List.map_cons, List.sum_cons]
            obtain ⟨b', hb', hb'ag⟩ := hhex
            rcases List.mem_cons.mp hb' with rfl | hbmem
            · have hb_eq : ((a :: as).filter (xAgree K b')).length =
                  (as.filter (xAgree K b')).length + 1 := by
                rw [List.filter_cons, hb'ag]; rfl
              omega
            · have hle_b : (as.filter (xAgree K b)).length ≤
                  ((a :: as).filter (xAgree K b)).length := by
                rw [List.filter_cons]
                cases xAgree K b a <;> simp
              have ihb' := ihb ⟨b', hbmem, hb'ag⟩
              omega
      have hstep := step S ⟨β₀, hβ₀, hβag⟩
      simp only [List.length_cons]
      omega

private theorem exists_max_on_nonempty {α : Type} (f : α → Nat) :
    ∀ (S : List α), S ≠ [] → ∃ sStar ∈ S, ∀ s ∈ S, f s ≤ f sStar
  | [], h => False.elim (h rfl)
  | [x], _ => ⟨x, List.mem_cons_self, fun y hy => by
      rcases List.mem_singleton.mp hy with rfl; exact Nat.le_refl _⟩
  | x :: y :: rest, _ => by
      obtain ⟨sStar, hsMem, hsMax⟩ := exists_max_on_nonempty f (y :: rest) (by simp)
      by_cases hle : f x ≤ f sStar
      · refine ⟨sStar, List.mem_cons_of_mem x hsMem, fun s hs => ?_⟩
        rcases List.mem_cons.mp hs with rfl | hrest
        · exact hle
        · exact hsMax s hrest
      · refine ⟨x, List.mem_cons_self, fun s hs => ?_⟩
        rcases List.mem_cons.mp hs with rfl | hrest
        · exact Nat.le_refl _
        · have hsle := hsMax s hrest; omega

private theorem sum_map_le_len_mul {α : Type} (S : List α) (f : α → Nat) (Mval : Nat)
    (hmax : ∀ s ∈ S, f s ≤ Mval) :
    (S.map f).sum ≤ S.length * Mval := by
  induction S with
  | nil => simp
  | cons s ss ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      have hs := hmax s List.mem_cons_self
      have hss := ih fun t ht => hmax t (List.mem_cons_of_mem s ht)
      omega

/-- Projection cardinality lower bound under `MYZDense` using `GPWBlockMinEntropyDensityRestore.projRep`. -/
theorem myzDense_proj_card_ge {N n : Nat} {A : List (XDom N n)}
    {J K : List (Fin N)} (hAne : A ≠ []) (hKne : K ≠ []) (hKnd : K.Nodup)
    (hKsub : ∀ v ∈ K, v ∈ J) (hD : MYZDense A J) :
    n ^ (10 * K.length) ≤ (projRep K A).length ^ 10 * 2 ^ K.length := by
  let S := projRep K A
  have hSne : S ≠ [] := projRep_ne_nil K A hAne
  have hsum_le : A.length ≤ (S.map fun β => (A.filter (xAgree K β)).length).sum :=
    sum_filter_xAgree_cov_le K S A fun x hx => mem_projRep_agree K A hx
  obtain ⟨βStar, _, hβmax⟩ :=
    exists_max_on_nonempty (fun β => (A.filter (xAgree K β)).length) S hSne
  have hsum_bound : (S.map fun β => (A.filter (xAgree K β)).length).sum ≤
      S.length * (A.filter (xAgree K βStar)).length :=
    sum_map_le_len_mul S (fun β => (A.filter (xAgree K β)).length)
      ((A.filter (xAgree K βStar)).length) hβmax
  have hA_le : A.length ≤ S.length * (A.filter (xAgree K βStar)).length :=
    Nat.le_trans hsum_le hsum_bound
  have hA10 : A.length ^ 10 ≤ S.length ^ 10 * (A.filter (xAgree K βStar)).length ^ 10 := by
    calc A.length ^ 10
        ≤ (S.length * (A.filter (xAgree K βStar)).length) ^ 10 := Nat.pow_le_pow_left hA_le 10
      _ = S.length ^ 10 * (A.filter (xAgree K βStar)).length ^ 10 := Nat.mul_pow _ _ 10
  have hden := (myzDense_iff_pow_sep A J).mp hD K hKne hKnd hKsub βStar
  have hmul : A.length ^ 10 * n ^ (10 * K.length) ≤
      S.length ^ 10 * (A.length ^ 10 * 2 ^ K.length) := by
    calc A.length ^ 10 * n ^ (10 * K.length)
        ≤ (S.length ^ 10 * (A.filter (xAgree K βStar)).length ^ 10) * n ^ (10 * K.length) :=
          Nat.mul_le_mul_right _ hA10
      _ = S.length ^ 10 * ((A.filter (xAgree K βStar)).length ^ 10 * n ^ (10 * K.length)) :=
          Nat.mul_assoc _ _ _
      _ ≤ S.length ^ 10 * (A.length ^ 10 * 2 ^ K.length) := Nat.mul_le_mul_left _ hden
  have hApos : 0 < A.length ^ 10 := Nat.pow_pos (List.length_pos_of_ne_nil hAne)
  have hmul' : A.length ^ 10 * n ^ (10 * K.length) ≤
      A.length ^ 10 * (S.length ^ 10 * 2 ^ K.length) := by
    calc A.length ^ 10 * n ^ (10 * K.length)
        ≤ S.length ^ 10 * (A.length ^ 10 * 2 ^ K.length) := hmul
      _ = A.length ^ 10 * (S.length ^ 10 * 2 ^ K.length) := by ac_rfl
  exact Nat.le_of_mul_le_mul_left hmul' hApos

/-- Full uniform domain `allXDom N n` is always `MYZDense` on any coordinate list `J`. -/
theorem myzDense_allXDom (N n : Nat) (J : List (Fin N)) :
    MYZDense (allXDom N n) J := by
  intro K _ hKnd _ β
  have hAnd : ((allXDom N n).filter (xAgree K β)).Nodup := (allXDom_nodup N n).filter _
  have hfix : ∀ x ∈ (allXDom N n).filter (xAgree K β), ∀ v ∈ K, x v = β v := by
    intro x hx v hv
    exact eq_of_beq (List.all_eq_true.mp (List.mem_filter.mp hx).2 v hv)
  have hcard : ((allXDom N n).filter (xAgree K β)).length ≤ n ^ (N - K.length) :=
    card_xFixed_le _ K β hAnd hKnd hfix
  have hKle : K.length ≤ N := by
    have hsub : ∀ v ∈ K, v ∈ List.finRange N := fun v _ => List.mem_finRange v
    have hlen := list_nodup_len_le_of_sub K (List.finRange N) hKnd hsub
    rwa [List.length_finRange] at hlen
  have hmul : ((allXDom N n).filter (xAgree K β)).length * n ^ K.length ≤
      (allXDom N n).length := by
    calc ((allXDom N n).filter (xAgree K β)).length * n ^ K.length
        ≤ n ^ (N - K.length) * n ^ K.length := Nat.mul_le_mul_right _ hcard
      _ = n ^ ((N - K.length) + K.length) := (Nat.pow_add n _ _).symm
      _ = n ^ N := by rw [Nat.sub_add_cancel hKle]
      _ = (allXDom N n).length := (allXDom_length N n).symm
  calc (((allXDom N n).filter (xAgree K β)).length * n ^ K.length) ^ 10
      ≤ (allXDom N n).length ^ 10 := Nat.pow_le_pow_left hmul 10
    _ ≤ (allXDom N n).length ^ 10 * 2 ^ K.length :=
        Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))

/-- Odd-`n` parity density guard (`n ≥ 2`): `((n + 1) / 2) ^ 10 * 2 < n ^ 10`.
Repairs the `|supp(X(z_{ρ-1}))| ≤ n / 2` bound for odd `n ≥ 3`. -/
theorem odd_n_parity_density_impossible {n : Nat} (hn : 2 ≤ n) :
    ((n + 1) / 2) ^ 10 * 2 < n ^ 10 := by
  by_cases hn2 : n = 2
  · subst hn2; decide
  · have hn3 : 3 ≤ n := by omega
    have h3 : 3 * ((n + 1) / 2) ≤ 2 * n := by omega
    have h3pow : 3 ^ 10 * ((n + 1) / 2) ^ 10 ≤ 2 ^ 10 * n ^ 10 := by
      calc 3 ^ 10 * ((n + 1) / 2) ^ 10
          = (3 * ((n + 1) / 2)) ^ 10 := (Nat.mul_pow 3 _ 10).symm
        _ ≤ (2 * n) ^ 10 := Nat.pow_le_pow_left h3 10
        _ = 2 ^ 10 * n ^ 10 := Nat.mul_pow 2 n 10
    have hmul2 : 3 ^ 10 * (((n + 1) / 2) ^ 10 * 2) ≤ 2 ^ 11 * n ^ 10 := by
      calc 3 ^ 10 * (((n + 1) / 2) ^ 10 * 2)
          = (3 ^ 10 * ((n + 1) / 2) ^ 10) * 2 := by ac_rfl
        _ ≤ (2 ^ 10 * n ^ 10) * 2 := Nat.mul_le_mul_right 2 h3pow
        _ = (2 ^ 10 * 2) * n ^ 10 := by ac_rfl
        _ = 2 ^ 11 * n ^ 10 := by rw [← Nat.pow_succ]
    have hnpos : 0 < n ^ 10 := Nat.pow_pos (by omega)
    have h211 : 2 ^ 11 * n ^ 10 < 3 ^ 10 * n ^ 10 :=
      Nat.mul_lt_mul_of_pos_right (by decide : 2 ^ 11 < 3 ^ 10) hnpos
    exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt hmul2 h211)

/-- Boundary failure witness at `n = 1`: `((1 + 1) / 2) ^ 10 * 2 = 2 > 1 = 1 ^ 10`. -/
theorem myz25_e3_n1_failure_witness :
    1 ^ 10 < ((1 + 1) / 2) ^ 10 * 2 := by
  decide

/-- List of all `σ : Fin n` matching parity `b` (`decide (σ.val % 2 = 1) = b`). -/
def parityFinList (n : Nat) (b : Bool) : List (Fin n) :=
  (List.finRange n).filter fun σ => decide (σ.val % 2 = 1) == b

/-- Number of elements in `Fin n` matching parity `b` is at most `(n + 1) / 2` (and at most `n / 2`
when `n` is even). -/
theorem parityFinList_length_le (n : Nat) (b : Bool) :
    (parityFinList n b).length ≤ (n + 1) / 2 := by
  have heven_cnt : ∀ m : Nat,
      ((List.range m).filter fun k => decide (k % 2 = 1) == false).length = (m + 1) / 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        rw [List.range_succ, List.filter_append, List.length_append, ih]
        by_cases hme : m % 2 = 0
        · simp [hme]
          omega
        · have hodd : m % 2 = 1 := by omega
          simp [hodd]
          omega
  have hodd_cnt : ∀ m : Nat,
      ((List.range m).filter fun k => decide (k % 2 = 1) == true).length = m / 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        rw [List.range_succ, List.filter_append, List.length_append, ih]
        by_cases hmo : m % 2 = 1
        · simp [hmo]
          omega
        · simp [hmo]
          omega
  have hfr : (List.finRange n).map Fin.val = List.range n := by
    apply List.ext_getElem (by simp)
    intro i hi _
    simp
  have hmap : ((List.finRange n).filter fun σ => decide (σ.val % 2 = 1) == b).map Fin.val =
      (List.range n).filter fun k => decide (k % 2 = 1) == b := by
    rw [← hfr, List.filter_map]
    simp [Function.comp_def]
  have hlen : (parityFinList n b).length =
      ((List.range n).filter fun k => decide (k % 2 = 1) == b).length := by
    dsimp only [parityFinList]
    rw [← hmap, List.length_map]
  rw [hlen]
  cases b
  · rw [heven_cnt n]
  · rw [hodd_cnt n]; omega

/-- Even-`n` sharpening of `parityFinList_length_le`: exact half `n / 2`. -/
theorem parityFinList_length_even_le {n : Nat} (heven : n % 2 = 0) (b : Bool) :
    (parityFinList n b).length ≤ n / 2 := by
  have h := parityFinList_length_le n b
  omega

private theorem sum_filter_eq_cov_le_aux {N n : Nat} (v : Fin N) (b : Bool)
    (S : List (Fin n)) (hmem_S : ∀ σ : Fin n, (decide (σ.val % 2 = 1) == b) = true → σ ∈ S) :
    ∀ (A : List (XDom N n)),
      (A.filter fun x => decide ((x v).val % 2 = 1) == b).length ≤
        (S.map fun σ => (A.filter fun x => x v == σ).length).sum
  | [] => Nat.zero_le _
  | a :: as => by
      have ih := sum_filter_eq_cov_le_aux v b S hmem_S as
      by_cases ha : (decide ((a v).val % 2 = 1) == b) = true
      · have hmem_a : a v ∈ S := hmem_S (a v) ha
        have step : ∀ (L : List (Fin n)), a v ∈ L →
            (L.map fun σ => (as.filter fun x => x v == σ).length).sum + 1 ≤
              (L.map fun σ => ((a :: as).filter fun x => x v == σ).length).sum := by
          intro L hL
          induction L with
          | nil => cases hL
          | cons s ss ihs =>
              have hsub : (ss.map fun σ => (as.filter fun x => x v == σ).length).sum ≤
                  (ss.map fun σ => ((a :: as).filter fun x => x v == σ).length).sum := by
                clear ihs hL
                induction ss with
                | nil => exact Nat.le_refl 0
                | cons s' ss' ihs' =>
                    have hle' : (as.filter fun x => x v == s').length ≤
                        ((a :: as).filter fun x => x v == s').length := by
                      rw [List.filter_cons]; cases a v == s' <;> simp
                    simp only [List.map_cons, List.sum_cons]
                    omega
              simp only [List.map_cons, List.sum_cons]
              rcases List.mem_cons.mp hL with rfl | hrest
              · have heq : ((a :: as).filter fun x => x v == a v).length =
                    (as.filter fun x => x v == a v).length + 1 := by
                  rw [List.filter_cons, beq_self_eq_true]; rfl
                omega
              · have hle_s : (as.filter fun x => x v == s).length ≤
                    ((a :: as).filter fun x => x v == s).length := by
                  rw [List.filter_cons]; cases a v == s <;> simp
                have ihs' := ihs hrest
                omega
        have hstep := step S hmem_a
        have ha_len : ((a :: as).filter fun x => decide ((x v).val % 2 = 1) == b).length =
            (as.filter fun x => decide ((x v).val % 2 = 1) == b).length + 1 := by
          rw [List.filter_cons, ha]; rfl
        rw [ha_len]
        omega
      · have ha_f : (decide ((a v).val % 2 = 1) == b) = false := Bool.eq_false_iff.mpr ha
        have hsub : (S.map fun σ => (as.filter fun x => x v == σ).length).sum ≤
            (S.map fun σ => ((a :: as).filter fun x => x v == σ).length).sum := by
          clear ih hmem_S
          induction S with
          | nil => exact Nat.le_refl 0
          | cons s ss ihs =>
              have hle_s : (as.filter fun x => x v == s).length ≤
                  ((a :: as).filter fun x => x v == s).length := by
                rw [List.filter_cons]; cases a v == s <;> simp
              simp only [List.map_cons, List.sum_cons]
              exact Nat.add_le_add hle_s ihs
        have ha_len : ((a :: as).filter fun x => decide ((x v).val % 2 = 1) == b).length =
            (as.filter fun x => decide ((x v).val % 2 = 1) == b).length := by
          rw [List.filter_cons, ha_f]; rfl
        rw [ha_len]
        omega

/-- General parity-fiber cardinality bound for any `MYZDense` set `A` with `v ∈ J`:
`(|{x ∈ A : parity(x v) = b}| * n) ^ 10 ≤ ((n + 1) / 2) ^ 10 * |A| ^ 10 * 2`. -/
theorem myzDense_parity_filter_pow10_le {N n : Nat} {A : List (XDom N n)} {J : List (Fin N)}
    (hD : MYZDense A J) {v : Fin N} (hv : v ∈ J) (b : Bool) :
    ((A.filter fun x => decide ((x v).val % 2 = 1) == b).length * n) ^ 10 ≤
      (parityFinList n b).length ^ 10 * A.length ^ 10 * 2 := by
  let S := parityFinList n b
  let A_b := A.filter fun x => decide ((x v).val % 2 = 1) == b
  have hsum : A_b.length ≤ (S.map fun σ => (A.filter fun x => x v == σ).length).sum :=
    sum_filter_eq_cov_le_aux v b S (fun σ hσ => List.mem_filter.mpr ⟨List.mem_finRange σ, hσ⟩) A
  by_cases hSne : S = []
  · have hAb0 : A_b.length = 0 := by
      have h0 : (S.map fun σ => (A.filter fun x => x v == σ).length).sum = 0 := by
        rw [hSne]; rfl
      omega
    dsimp only [A_b] at hAb0
    rw [hAb0, Nat.zero_mul, Nat.zero_pow (by decide : 0 < 10)]
    exact Nat.zero_le _
  · obtain ⟨σStar, _, hmax⟩ :=
      exists_max_on_nonempty (fun σ => (A.filter fun x => x v == σ).length) S hSne
    have hsum_le : (S.map fun σ => (A.filter fun x => x v == σ).length).sum ≤
        S.length * (A.filter fun x => x v == σStar).length :=
      sum_map_le_len_mul S (fun σ => (A.filter fun x => x v == σ).length)
        ((A.filter fun x => x v == σStar).length) hmax
    have hAb_le : A_b.length ≤ S.length * (A.filter fun x => x v == σStar).length :=
      Nat.le_trans hsum hsum_le
    let β : XDom N n := fun _ => σStar
    have hfilt_eq : A.filter (xAgree [v] β) = A.filter fun x => x v == σStar := by
      congr 1; funext x; simp [xAgree, β]
    have hdense := hD [v] (by simp) (by simp) (fun w hw => by
      rcases List.mem_singleton.mp hw with rfl; exact hv) β
    simp only [List.length_singleton, Nat.pow_one, hfilt_eq] at hdense
    calc (A_b.length * n) ^ 10
        ≤ (S.length * ((A.filter fun x => x v == σStar).length * n)) ^ 10 := by
          apply Nat.pow_le_pow_left
          calc A_b.length * n ≤ (S.length * (A.filter fun x => x v == σStar).length) * n :=
                Nat.mul_le_mul_right n hAb_le
            _ = S.length * ((A.filter fun x => x v == σStar).length * n) := Nat.mul_assoc _ _ _
      _ = S.length ^ 10 * ((A.filter fun x => x v == σStar).length * n) ^ 10 := Nat.mul_pow _ _ 10
      _ ≤ S.length ^ 10 * (A.length ^ 10 * 2) := Nat.mul_le_mul_left _ hdense
      _ = S.length ^ 10 * A.length ^ 10 * 2 := (Nat.mul_assoc _ _ _).symm

/-- For `2 ≤ n`, no nonempty `MYZDense A J` can fix the parity of `x v` for any `v ∈ J`.
Establishes Loop Invariant `(♠)` in `Algorithm 1` under odd and even `n ≥ 2` (`[MYZ25-E3]`). -/
theorem myzDense_parity_impossible {N n : Nat} (hn : 2 ≤ n)
    {A : List (XDom N n)} {J : List (Fin N)} (hAne : A ≠ []) (hD : MYZDense A J)
    {v : Fin N} (hv : v ∈ J) (b : Bool)
    (hpar : ∀ x ∈ A, decide ((x v).val % 2 = 1) = b) : False := by
  have hfilt : (A.filter fun x => decide ((x v).val % 2 = 1) == b) = A := by
    rw [List.filter_eq_self]
    intro x hx
    exact beq_iff_eq.mpr (hpar x hx)
  have hpow := myzDense_parity_filter_pow10_le hD hv b
  rw [hfilt] at hpow
  have hlen : (parityFinList n b).length ≤ (n + 1) / 2 := parityFinList_length_le n b
  have hApos : 0 < A.length ^ 10 := Nat.pow_pos (List.length_pos_of_ne_nil hAne)
  have h1 : A.length ^ 10 * n ^ 10 ≤ A.length ^ 10 * (((n + 1) / 2) ^ 10 * 2) := by
    calc A.length ^ 10 * n ^ 10
        = (A.length * n) ^ 10 := (Nat.mul_pow _ _ 10).symm
      _ ≤ (parityFinList n b).length ^ 10 * A.length ^ 10 * 2 := hpow
      _ ≤ ((n + 1) / 2) ^ 10 * A.length ^ 10 * 2 :=
          Nat.mul_le_mul_right 2 (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hlen 10))
      _ = A.length ^ 10 * (((n + 1) / 2) ^ 10 * 2) := by ac_rfl
  have h2 := Nat.le_of_mul_le_mul_left h1 hApos
  have h3 := odd_n_parity_density_impossible hn
  omega

/-! ## Section 2: Repaired Greedy Density-Restoring Partition (`Algorithm 2`, `Lemma 8`) -/

/-- A single carved piece `(I, β, elems, remLen)` returned by `myzDensityPartition`.
`I` is the newly fixed coordinate subset of `J_init`, `β ∈ [n]^N` witnesses `x|_I = β|_I` on
`elems`, and `remLen = |⋃_{j ≥ i} X_j|` tracks the remaining set cardinality for `δ_i`. -/
structure MYZCarvedPiece (N n : Nat) where
  -- Newly fixed coordinate subset `I_i ⊆ J_init` (`[]` when remaining set is already `MYZDense`).
  I : List (Fin N)
  -- Pattern witness in `[n]^N` (`XDom N n`) fixed on `I_i`.
  β : XDom N n
  -- Elements belonging to this partition piece `X_i`.
  elems : List (XDom N n)
  -- Cardinality `|X_{≥ i}|` at the moment piece `X_i` is carved.
  remLen : Nat

private theorem mem_listSublists_of_sub_nodup_myz {α : Type} [DecidableEq α] :
    ∀ (J : List α), J.Nodup →
      ∀ (K : List α), K.Nodup → (∀ v ∈ K, v ∈ J) →
        ∃ K' ∈ listSublists J, K'.Perm K
  | [], _, K, _, hsub => by
      cases K with
      | nil => exact ⟨[], List.mem_cons_self, List.Perm.refl []⟩
      | cons v _ => exact False.elim (by cases hsub v List.mem_cons_self)
  | x :: xs, hJnd, K, hKnd, hsub => by
      obtain ⟨hx_not, hxs_nd⟩ := List.nodup_cons.mp hJnd
      by_cases hxK : x ∈ K
      · let K1 := K.erase x
        have hK1nd : K1.Nodup := hKnd.erase x
        have hK1sub : ∀ v ∈ K1, v ∈ xs := by
          intro v hv
          have hne : v ≠ x := fun h => by
            subst h
            have h1 := (List.nodup_iff_count_le_one.mp hKnd) v
            have h2 : K.count v ≥ 1 := List.count_pos_iff.mpr hxK
            have h3 := List.count_erase_self (a := v) (l := K)
            have h4 : K1.count v ≥ 1 := List.count_pos_iff.mpr hv
            dsimp only [K1] at h4; omega
          have hvK : v ∈ K := List.mem_of_mem_erase hv
          rcases List.mem_cons.mp (hsub v hvK) with rfl | hxs
          · exact False.elim (hne rfl)
          · exact hxs
        obtain ⟨K1', hK1'mem, hK1'perm⟩ :=
          mem_listSublists_of_sub_nodup_myz xs hxs_nd K1 hK1nd hK1sub
        refine ⟨x :: K1', List.mem_append_right _ (List.mem_map.mpr ⟨K1', hK1'mem, rfl⟩), ?_⟩
        exact (hK1'perm.cons x).trans (List.perm_cons_erase hxK).symm
      · have hKsub : ∀ v ∈ K, v ∈ xs := by
          intro v hv
          rcases List.mem_cons.mp (hsub v hv) with rfl | hxs
          · exact False.elim (hxK hv)
          · exact hxs
        obtain ⟨K', hK'mem, hK'perm⟩ := mem_listSublists_of_sub_nodup_myz xs hxs_nd K hKnd hKsub
        exact ⟨K', List.mem_append_left _ hK'mem, hK'perm⟩

private theorem xAgree_perm_myz {N n : Nat} {K₁ K₂ : List (Fin N)} (hp : K₁.Perm K₂)
    (β x : XDom N n) : xAgree K₁ β x = xAgree K₂ β x := by
  dsimp only [xAgree]
  cases h1 : K₁.all (fun v => x v == β v) with
  | true =>
      symm; rw [List.all_eq_true]; intro v hv
      exact List.all_eq_true.mp h1 v (hp.mem_iff.mpr hv)
  | false =>
      cases h2 : K₂.all (fun v => x v == β v) with
      | false => rfl
      | true =>
          have ht : K₁.all (fun v => x v == β v) = true :=
            List.all_eq_true.mpr fun v hv => List.all_eq_true.mp h2 v (hp.mem_iff.mp hv)
          rw [ht] at h1; cases h1

private theorem xAgree_congr_beta_myz {N n : Nat} :
    ∀ (K : List (Fin N)) {β₁ β₂ : XDom N n},
      (∀ v ∈ K, β₁ v = β₂ v) → ∀ x : XDom N n, xAgree K β₁ x = xAgree K β₂ x
  | [], _, _, _, _ => rfl
  | v :: vs, _, _, h, x => by
      have ih := xAgree_congr_beta_myz vs (fun w hw => h w (List.mem_cons_of_mem v hw)) x
      dsimp only [xAgree] at ih ⊢
      rw [List.all_cons, List.all_cons, h v List.mem_cons_self, ih]

private def maxLenStepMYZ {α β : Type} (best : Option (List α × β)) (cur : List α × β) :
    Option (List α × β) :=
  match best with
  | none => some cur
  | some b => if cur.1.length > b.1.length then some cur else some b

private theorem foldl_max_fst_spec_myz {α β : Type} :
    ∀ (l : List (List α × β)) (acc : Option (List α × β)),
      (match l.foldl maxLenStepMYZ acc with
      | none => acc = none ∧ l = []
      | some res =>
          (acc = some res ∨ res ∈ l) ∧
          (∀ b, acc = some b → b.1.length ≤ res.1.length) ∧
          (∀ c ∈ l, c.1.length ≤ res.1.length))
  | [], none => ⟨rfl, rfl⟩
  | [], some b => ⟨Or.inl rfl, fun _ h => by cases h; exact Nat.le_refl _, fun _ h => by cases h⟩
  | cur :: cs, acc => by
      let step := maxLenStepMYZ acc cur
      have hrec := foldl_max_fst_spec_myz cs step
      dsimp only [List.foldl_cons]
      change match cs.foldl maxLenStepMYZ step with | none => _ | some res => _
      cases hfold : cs.foldl maxLenStepMYZ step with
      | none =>
          rw [hfold] at hrec
          cases acc with
          | none => simp [step, maxLenStepMYZ] at hrec
          | some b =>
              dsimp only [step, maxLenStepMYZ] at hrec
              split at hrec <;> cases hrec.1
      | some res =>
          rw [hfold] at hrec
          obtain ⟨hmem, hstep_le, hcs_le⟩ := hrec
          refine ⟨?_, ?_, ?_⟩
          · rcases hmem with hEq | hIn
            · cases acc with
              | none =>
                  dsimp only [step, maxLenStepMYZ] at hEq; cases hEq
                  exact Or.inr List.mem_cons_self
              | some b =>
                  dsimp only [step, maxLenStepMYZ] at hEq
                  split at hEq
                  · cases hEq; exact Or.inr List.mem_cons_self
                  · cases hEq; exact Or.inl rfl
            · exact Or.inr (List.mem_cons_of_mem cur hIn)
          · intro b hacc
            subst hacc
            dsimp only [step, maxLenStepMYZ] at hstep_le
            split at hstep_le
            · rename_i hgt
              exact Nat.le_trans (by omega) (hstep_le cur rfl)
            · exact hstep_le b rfl
          · intro c hc
            rcases List.mem_cons.mp hc with hcc | hcs'
            · subst c
              cases acc with
              | none => exact hstep_le cur rfl
              | some b =>
                  dsimp only [step, maxLenStepMYZ] at hstep_le
                  split at hstep_le
                  · exact hstep_le cur rfl
                  · rename_i hngt; exact Nat.le_trans (by omega) (hstep_le b rfl)
            · exact hcs_le c hcs'

/-- Scan all `(K, β)` with `∅ ≠ K ∈ listSublists J` and `β ∈ R` (`[n]^{I_i}` range) to pick a
`MYZDense` violation maximizing `K.length`. -/
def findMaxViolationMYZ {N n : Nat} (R : List (XDom N n)) (J : List (Fin N)) :
    Option (List (Fin N) × XDom N n) :=
  let cands :=
    ((listSublists J).filter fun K => decide (K ≠ [])).flatMap fun K =>
      (R.filter fun β =>
        decide (((R.filter (xAgree K β)).length * n ^ K.length) ^ 10 >
          R.length ^ 10 * 2 ^ K.length)).map
        fun β => (K, β)
  cands.foldl maxLenStepMYZ none

/-- Specification of `findMaxViolationMYZ`: returning `none` certifies `MYZDense R J`, while
returning `some (K, β)` yields a maximal violating subset `K ⊆ J` whose slice `R.filter (xAgree K β)`
is guaranteed to be `MYZDense` on `J \ K`. -/
theorem findMaxViolationMYZ_spec {N n : Nat} (R : List (XDom N n)) (J : List (Fin N))
    (hJnd : J.Nodup) :
    match findMaxViolationMYZ R J with
    | none => MYZDense R J
    | some (K, β) =>
        K ≠ [] ∧ K.Nodup ∧ (∀ v ∈ K, v ∈ J) ∧
        ((R.filter (xAgree K β)).length * n ^ K.length) ^ 10 > R.length ^ 10 * 2 ^ K.length ∧
        MYZDense (R.filter (xAgree K β)) (J.filter fun v => decide (v ∉ K)) := by
  dsimp only [findMaxViolationMYZ]
  let cands :=
    ((listSublists J).filter fun K => decide (K ≠ [])).flatMap fun K =>
      (R.filter fun β =>
        decide (((R.filter (xAgree K β)).length * n ^ K.length) ^ 10 >
          R.length ^ 10 * 2 ^ K.length)).map
        fun β => (K, β)
  have hspec := foldl_max_fst_spec_myz cands none
  cases hfold : cands.foldl maxLenStepMYZ none with
  | none =>
      rw [hfold] at hspec
      have hcands_nil : cands = [] := hspec.2
      intro K hKne hKnd hKsub β
      by_contra hgt
      have hgt' : ((R.filter (xAgree K β)).length * n ^ K.length) ^ 10 >
          R.length ^ 10 * 2 ^ K.length := by omega
      have hpos : 0 < (R.filter (xAgree K β)).length := by
        by_contra h0
        have heq0 : (R.filter (xAgree K β)).length = 0 := by omega
        rw [heq0, Nat.zero_mul, Nat.zero_pow (by decide : 0 < 10)] at hgt'
        omega
      obtain ⟨x0, hx0⟩ := List.exists_mem_of_length_pos hpos
      obtain ⟨hx0R, hx0ag⟩ := List.mem_filter.mp hx0
      have hEqAg : xAgree K β = xAgree K x0 := by
        funext x
        exact xAgree_congr_beta_myz K
          (fun v hv => (eq_of_beq (List.all_eq_true.mp hx0ag v hv)).symm) x
      obtain ⟨K', hK'sub, hK'perm⟩ := mem_listSublists_of_sub_nodup_myz J hJnd K hKnd hKsub
      have hK'ne : K' ≠ [] := fun h =>
        hKne (List.eq_nil_of_length_eq_zero (by rw [← hK'perm.length_eq, h]; rfl))
      have hK'len : K'.length = K.length := hK'perm.length_eq
      have hfilt_eq : R.filter (xAgree K' x0) = R.filter (xAgree K β) := by
        rw [hEqAg]; congr 1; funext x; exact xAgree_perm_myz hK'perm x0 x
      have hmem : (K', x0) ∈ cands := by
        dsimp only [cands]
        refine List.mem_flatMap.mpr ⟨K', List.mem_filter.mpr ⟨hK'sub, decide_eq_true hK'ne⟩, ?_⟩
        refine List.mem_map.mpr ⟨x0, List.mem_filter.mpr ⟨hx0R, decide_eq_true ?_⟩, rfl⟩
        rw [hfilt_eq, hK'len]; exact hgt'
      rw [hcands_nil] at hmem; cases hmem
  | some p =>
      obtain ⟨K, β⟩ := p
      rw [hfold] at hspec
      obtain ⟨hmem_or, _, hmax⟩ := hspec
      have hmem : (K, β) ∈ cands := by
        rcases hmem_or with h | h
        · cases h
        · exact h
      dsimp only [cands] at hmem
      obtain ⟨K0, hK0, hinner⟩ := List.mem_flatMap.mp hmem
      obtain ⟨β0, hβ0, hEqp⟩ := List.mem_map.mp hinner
      cases hEqp
      obtain ⟨hKsub, hKne⟩ := List.mem_filter.mp hK0
      have hKne' : K ≠ [] := of_decide_eq_true hKne
      obtain ⟨hKnd, hKinJ⟩ := listSublists_nodup_sub J hJnd K hKsub
      obtain ⟨_, hviol⟩ := List.mem_filter.mp hβ0
      have hviol' : ((R.filter (xAgree K β)).length * n ^ K.length) ^ 10 >
          R.length ^ 10 * 2 ^ K.length :=
        of_decide_eq_true hviol
      refine ⟨hKne', hKnd, hKinJ, hviol', ?_⟩
      intro K2 hK2ne hK2nd hK2sub β2
      let P := R.filter (xAgree K β)
      by_contra hgt2
      have hgt2' : ((P.filter (xAgree K2 β2)).length * n ^ K2.length) ^ 10 >
          P.length ^ 10 * 2 ^ K2.length := by
        dsimp only [P] at hgt2 ⊢; omega
      have hpos2 : 0 < (P.filter (xAgree K2 β2)).length := by
        by_contra h0
        have heq0 : (P.filter (xAgree K2 β2)).length = 0 := by omega
        rw [heq0, Nat.zero_mul, Nat.zero_pow (by decide : 0 < 10)] at hgt2'
        omega
      obtain ⟨x1, hx1⟩ := List.exists_mem_of_length_pos hpos2
      obtain ⟨hx1P, hx1ag2⟩ := List.mem_filter.mp hx1
      obtain ⟨hx1R, hx1ag1⟩ := List.mem_filter.mp hx1P
      have hdisj : ∀ v ∈ K2, v ∉ K := fun v hv =>
        of_decide_eq_true (List.mem_filter.mp (hK2sub v hv)).2
      have hK2inJ : ∀ v ∈ K2, v ∈ J := fun v hv =>
        (List.mem_filter.mp (hK2sub v hv)).1
      let KK := K ++ K2
      have hKKnd : KK.Nodup :=
        List.nodup_append.mpr ⟨hKnd, hK2nd, fun a ha b hb hab => by subst hab; exact hdisj a hb ha⟩
      have hKKsub : ∀ v ∈ KK, v ∈ J := fun v hv => by
        rcases List.mem_append.mp hv with h1 | h2
        · exact hKinJ v h1
        · exact hK2inJ v h2
      have hfilt_comb : R.filter (xAgree KK x1) = P.filter (xAgree K2 β2) := by
        dsimp only [P, KK]
        rw [List.filter_filter]
        congr 1; funext x
        have heq1 : xAgree K x1 x = xAgree K β x :=
          xAgree_congr_beta_myz K (fun v hv => eq_of_beq (List.all_eq_true.mp hx1ag1 v hv)) x
        have heq2 : xAgree K2 x1 x = xAgree K2 β2 x :=
          xAgree_congr_beta_myz K2 (fun v hv => eq_of_beq (List.all_eq_true.mp hx1ag2 v hv)) x
        dsimp only [xAgree] at heq1 heq2 ⊢
        rw [List.all_append, heq1, heq2, Bool.and_comm]
      have hnK_pos : 0 < n ^ (10 * K.length) := by
        by_cases hn0 : n = 0
        · subst hn0
          have hKpos : 0 < K.length := List.length_pos_of_ne_nil hKne'
          rw [Nat.zero_pow hKpos, Nat.mul_zero, Nat.zero_pow (by decide : 0 < 10)] at hviol'
          omega
        · exact Nat.pow_pos (Nat.pos_of_ne_zero hn0)
      have h2K2_pos : 0 < 2 ^ K2.length := Nat.pow_pos (by decide)
      have hviol1_sep : P.length ^ 10 * n ^ (10 * K.length) >
          R.length ^ 10 * 2 ^ K.length := by
        dsimp only [P]
        rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm K.length 10] at hviol'
        exact hviol'
      have hviol2_sep : (P.filter (xAgree K2 β2)).length ^ 10 * n ^ (10 * K2.length) >
          P.length ^ 10 * 2 ^ K2.length := by
        rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm K2.length 10] at hgt2'
        exact hgt2'
      have hstepA : (R.length ^ 10 * 2 ^ K.length) * 2 ^ K2.length <
          (P.length ^ 10 * n ^ (10 * K.length)) * 2 ^ K2.length :=
        Nat.mul_lt_mul_of_pos_right hviol1_sep h2K2_pos
      have hstepB : (P.length ^ 10 * 2 ^ K2.length) * n ^ (10 * K.length) <
          ((P.filter (xAgree K2 β2)).length ^ 10 * n ^ (10 * K2.length)) * n ^ (10 * K.length) :=
        Nat.mul_lt_mul_of_pos_right hviol2_sep hnK_pos
      have hcomb_lt : R.length ^ 10 * 2 ^ KK.length <
          ((R.filter (xAgree KK x1)).length * n ^ KK.length) ^ 10 := by
        have hlen_add : KK.length = K.length + K2.length := List.length_append
        rw [hfilt_comb, Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm KK.length 10,
          hlen_add, Nat.pow_add, Nat.mul_add, Nat.pow_add]
        have hL1 : R.length ^ 10 * (2 ^ K.length * 2 ^ K2.length) =
            (R.length ^ 10 * 2 ^ K.length) * 2 ^ K2.length := by ac_rfl
        have hM1 : (P.length ^ 10 * n ^ (10 * K.length)) * 2 ^ K2.length =
            (P.length ^ 10 * 2 ^ K2.length) * n ^ (10 * K.length) := by ac_rfl
        have hR1 : ((P.filter (xAgree K2 β2)).length ^ 10 * n ^ (10 * K2.length)) *
            n ^ (10 * K.length) =
            (P.filter (xAgree K2 β2)).length ^ 10 * n ^ (10 * K.length + 10 * K2.length) := by
          rw [Nat.pow_add]; ring
        rw [hL1, ← Nat.pow_add, ← hR1]
        exact Nat.lt_trans hstepA (hM1 ▸ hstepB)
      obtain ⟨KK', hKK'sub, hKK'perm⟩ :=
        mem_listSublists_of_sub_nodup_myz J hJnd KK hKKnd hKKsub
      have hKK'ne : KK' ≠ [] := fun h => by
        have := hKK'perm.length_eq
        rw [h, List.length_nil] at this
        have hpos := List.length_pos_of_ne_nil hKne'
        dsimp only [KK] at this; rw [List.length_append] at this; omega
      have hKK'filt : R.filter (xAgree KK' x1) = R.filter (xAgree KK x1) := by
        congr 1; funext x; exact xAgree_perm_myz hKK'perm x1 x
      have hmem_comb : (KK', x1) ∈ cands := by
        dsimp only [cands]
        refine List.mem_flatMap.mpr ⟨KK', List.mem_filter.mpr ⟨hKK'sub, decide_eq_true hKK'ne⟩, ?_⟩
        refine List.mem_map.mpr ⟨x1, List.mem_filter.mpr ⟨hx1R, decide_eq_true ?_⟩, rfl⟩
        rw [hKK'filt, hKK'perm.length_eq]; exact hcomb_lt
      have hle_max := hmax (KK', x1) hmem_comb
      dsimp only at hle_max
      have hlen_eq : KK'.length = K.length + K2.length := by
        rw [hKK'perm.length_eq]; dsimp only [KK]; exact List.length_append
      have hK2pos : 0 < K2.length := List.length_pos_of_ne_nil hK2ne
      omega

/-- Repaired greedy density-restoring partition loop (`Algorithm 2`):
keeps `origJ` static across loop iterations (`[MYZ25-E4]`), carving maximal violating slices
until the remainder is empty or `MYZDense` on `origJ`. -/
def myzCarveAux {N n : Nat} (origJ : List (Fin N)) :
    Nat → List (XDom N n) → List (MYZCarvedPiece N n)
  | 0, _ => []
  | _, [] => []
  | fuel + 1, x0 :: xs =>
      let R := x0 :: xs
      match findMaxViolationMYZ R origJ with
      | none => [⟨[], x0, R, R.length⟩]
      | some (K, β) =>
          let P := R.filter (xAgree K β)
          let R' := R.filter fun x => !xAgree K β x
          ⟨K, β, P, R.length⟩ :: myzCarveAux origJ fuel R'

/-- Repaired `Algorithm 2` density-restoring partition of `X ⊆ [n]^N` over coordinate set `J`. -/
def myzDensityPartition {N n : Nat} (X : List (XDom N n)) (J : List (Fin N)) :
    List (MYZCarvedPiece N n) :=
  myzCarveAux J X.length X

/-- Suffix-sum invariant of `remLen` along `myzCarveAux`. -/
private theorem myzCarveAux_spec_aux {N n : Nat} (origJ : List (Fin N)) (hJnd : origJ.Nodup) :
    ∀ (fuel : Nat) (R : List (XDom N n)),
      R.length ≤ fuel → R.Nodup →
      let pieces := myzCarveAux origJ fuel R
      (pieces.flatMap MYZCarvedPiece.elems).Nodup ∧
      (∀ x ∈ pieces.flatMap MYZCarvedPiece.elems, x ∈ R) ∧
      (∀ x ∈ R, x ∈ pieces.flatMap MYZCarvedPiece.elems) ∧
      (pieces.flatMap MYZCarvedPiece.elems).length = R.length ∧
      (∀ p ∈ pieces,
        0 < p.elems.length ∧
        p.elems.Nodup ∧
        p.I.Nodup ∧
        (∀ v ∈ p.I, v ∈ origJ) ∧
        (∀ x ∈ p.elems, x ∈ R) ∧
        (∀ x ∈ p.elems, ∀ v ∈ p.I, x v = p.β v) ∧
        MYZDense p.elems (origJ.filter fun v => decide (v ∉ p.I)) ∧
        0 < p.remLen ∧
        p.remLen ≤ R.length ∧
        (p.elems.length * n ^ p.I.length) ^ 10 ≥ p.remLen ^ 10 * 2 ^ p.I.length) ∧
      (∀ i (hi : i < pieces.length),
        (pieces[i]'hi).remLen =
          ((pieces.drop i).flatMap MYZCarvedPiece.elems).length) := by
  intro fuel
  induction fuel with
  | zero =>
      intro R hfuel _
      have hnil : R = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil
      refine ⟨List.nodup_nil, fun _ h => False.elim (List.not_mem_nil h),
        fun _ h => False.elim (List.not_mem_nil h), rfl,
        fun _ h => False.elim (List.not_mem_nil h), fun i hi => by cases hi⟩
  | succ fuel ih =>
      intro R hfuel hRnd
      cases R with
      | nil =>
          refine ⟨List.nodup_nil, fun _ h => False.elim (List.not_mem_nil h),
            fun _ h => False.elim (List.not_mem_nil h), rfl,
            fun _ h => False.elim (List.not_mem_nil h), fun i hi => by cases hi⟩
      | cons x0 xs =>
          have hfm := findMaxViolationMYZ_spec (x0 :: xs) origJ hJnd
          dsimp only [myzCarveAux]
          cases hopt : findMaxViolationMYZ (x0 :: xs) origJ with
          | none =>
              rw [hopt] at hfm
              dsimp only
              refine ⟨by simpa using hRnd, by simp, by simp, by simp, ?_, ?_⟩
              · intro p hp
                rcases List.mem_singleton.mp hp with rfl
                refine ⟨by simp, hRnd, List.nodup_nil,
                  fun _ h => False.elim (List.not_mem_nil h),
                  fun _ h => h, fun _ _ _ h => False.elim (List.not_mem_nil h),
                  ?_, by simp, Nat.le_refl _, ?_⟩
                · exact myzDense_mono_J (fun v hv => (List.mem_filter.mp hv).1) hfm
                · simp
              · intro i hi
                have hi0 : i = 0 := by simp at hi; omega
                subst hi0; simp
          | some kb =>
              obtain ⟨K, β⟩ := kb
              rw [hopt] at hfm
              obtain ⟨hKne, hKnd, hKsub, hviol, hPdense⟩ := hfm
              let P := (x0 :: xs).filter (xAgree K β)
              let R' := (x0 :: xs).filter fun x => !xAgree K β x
              have hPnd : P.Nodup := hRnd.filter _
              have hPpos : 0 < P.length := by
                by_contra h0
                have heq0 : P.length = 0 := by omega
                rw [heq0, Nat.zero_mul, Nat.zero_pow (by decide : 0 < 10)] at hviol
                omega
              have hsplit : P.length + R'.length = (x0 :: xs).length := by
                dsimp only [P, R']
                clear ih hopt hfuel hviol hPdense hPnd hPpos hRnd
                induction (x0 :: xs) with
                | nil => rfl
                | cons a as iha =>
                    simp only [List.filter_cons, List.length_cons]
                    cases xAgree K β a <;> simp only [Bool.not_false, Bool.not_true,
                      Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
              have hR'lt : R'.length < (x0 :: xs).length := by omega
              have hR'le : R'.length ≤ fuel := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hR'lt hfuel)
              have hrec := ih R' hR'le (hRnd.filter _)
              obtain ⟨hflat_nd, hflat_sub, hR'_cov, hflat_len, hpall, hrem⟩ := hrec
              dsimp only
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
              · rw [List.flatMap_cons, List.nodup_append]
                refine ⟨hPnd, hflat_nd, fun x hx y hy hxy => ?_⟩
                subst hxy
                have hxR' : x ∈ R' := hflat_sub x hy
                have h1 := (List.mem_filter.mp hx).2
                have h2 := (List.mem_filter.mp hxR').2
                rw [h1] at h2; cases h2
              · intro x hx
                rcases List.mem_append.mp (List.flatMap_cons ▸ hx) with hxP | hxRest
                · exact (List.mem_filter.mp hxP).1
                · exact (List.mem_filter.mp (hflat_sub x hxRest)).1
              · intro x hx
                rw [List.flatMap_cons, List.mem_append]
                by_cases hag : xAgree K β x = true
                · left; exact List.mem_filter.mpr ⟨hx, hag⟩
                · right; refine hR'_cov x (List.mem_filter.mpr ⟨hx, ?_⟩)
                  have hf : xAgree K β x = false := Bool.eq_false_iff.mpr hag
                  rw [hf]; rfl
              · rw [List.flatMap_cons, List.length_append, hflat_len]
                exact hsplit
              · intro p hp
                rcases List.mem_cons.mp hp with rfl | hp'
                · refine ⟨hPpos, hPnd, hKnd, hKsub, fun x hx => (List.mem_filter.mp hx).1,
                    fun x hx v hv => eq_of_beq (List.all_eq_true.mp (List.mem_filter.mp hx).2 v hv),
                    hPdense, by simp, Nat.le_refl _, Nat.le_of_lt hviol⟩
                · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := hpall p hp'
                  refine ⟨a1, a2, a3, a4, fun x hx => (List.mem_filter.mp (a5 x hx)).1,
                    a6, a7, a8, Nat.le_trans a9 (Nat.le_of_lt hR'lt), a10⟩
              · intro i hi
                cases i with
                | zero =>
                    simp only [List.getElem_cons_zero, List.drop_zero, List.flatMap_cons,
                      List.length_append]
                    rw [hflat_len]
                    exact hsplit.symm
                | succ i' =>
                    simp only [List.getElem_cons_succ, List.drop_succ_cons]
                    exact hrem i' (by simpa using hi)

/-- **Lemma 8 (Density-Restoring Partition, Repaired `[MYZ25-E4]`):**
For any `Nodup` subset `X ⊆ [n]^N` and `Nodup` coordinate list `J ⊆ [N]`,
`myzDensityPartition X J` returns a partition of `X` into nonempty pairwise-disjoint slices
`(I_i, α_i, X_i, remLen_i)` satisfying:
1. every `x ∈ X_i` fixes `I_i ⊆ J` to `α_i` (`∀ v ∈ I_i, x v = α_i v`);
2. each `X_i` is `MYZDense` on `J \ I_i` (not merely `J_prev \ I_i`);
3. `( |X_i| * n ^ |I_i| ) ^ 10 ≥ |X_{≥ i}| ^ 10 * 2 ^ |I_i|` with `|X_{≥ i}|` equal to the
   exact suffix sum `∑_{j ≥ i} |X_j|`. -/
theorem myz25_lemma8_density_restoring_partition {N n : Nat}
    (X : List (XDom N n)) (J : List (Fin N)) (hXnd : X.Nodup) (hJnd : J.Nodup) :
    let pieces := myzDensityPartition X J
    (pieces.flatMap MYZCarvedPiece.elems).Nodup ∧
    (∀ x, x ∈ pieces.flatMap MYZCarvedPiece.elems ↔ x ∈ X) ∧
    (pieces.flatMap MYZCarvedPiece.elems).length = X.length ∧
    (∀ p ∈ pieces,
      0 < p.elems.length ∧
      p.elems.Nodup ∧
      p.I.Nodup ∧
      (∀ v ∈ p.I, v ∈ J) ∧
      (∀ x ∈ p.elems, x ∈ X) ∧
      (∀ x ∈ p.elems, ∀ v ∈ p.I, x v = p.β v) ∧
      MYZDense p.elems (J.filter fun v => decide (v ∉ p.I)) ∧
      0 < p.remLen ∧
      p.remLen ≤ X.length ∧
      (p.elems.length * n ^ p.I.length) ^ 10 ≥ p.remLen ^ 10 * 2 ^ p.I.length) ∧
    (∀ i (hi : i < pieces.length),
      (pieces[i]'hi).remLen = ((pieces.drop i).flatMap MYZCarvedPiece.elems).length) := by
  have h := myzCarveAux_spec_aux J hJnd X.length X (Nat.le_refl _) hXnd
  obtain ⟨hnd, hsub, hcov, hlen, hpall, hrem⟩ := h
  refine ⟨hnd, fun x => ⟨hsub x, hcov x⟩, hlen, hpall, hrem⟩

/-- Real `log₂` deficiency form of `Lemma 8` Item 3:
`D_∞(X_i(J \ I_i)) ≤ D_∞(X(J)) - (1 - γ) log₂(n) · |I_i| + δ_i` where
`(1 - γ) log₂(n) = 1 / 10` and `δ_i = log₂(|X| / |X_{≥ i}|)`. -/
theorem myz25_lemma8_deficiency_real {N n : Nat} (hn : 1 ≤ n)
    {X : List (XDom N n)} {J : List (Fin N)} (hXne : X ≠ [])
    {p : MYZCarvedPiece N n} (hp_pos : 0 < p.elems.length) (hp_rem_pos : 0 < p.remLen)
    (hp_I_le : p.I.length ≤ J.length)
    (hpow10 : (p.elems.length * n ^ p.I.length) ^ 10 ≥ p.remLen ^ 10 * 2 ^ p.I.length) :
    ((J.length - p.I.length : Nat) : ℝ) * Real.logb 2 n - Real.logb 2 p.elems.length ≤
      (J.length : ℝ) * Real.logb 2 n - Real.logb 2 X.length - (p.I.length : ℝ) / 10 +
        Real.logb 2 ((X.length : ℝ) / p.remLen) := by
  have hXpos : (0 : ℝ) < X.length := by exact_mod_cast List.length_pos_of_ne_nil hXne
  have hPpos : (0 : ℝ) < p.elems.length := by exact_mod_cast hp_pos
  have hRpos : (0 : ℝ) < p.remLen := by exact_mod_cast hp_rem_pos
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hreal_pow : (p.remLen : ℝ) ^ 10 * (2 : ℝ) ^ p.I.length ≤
      ((p.elems.length : ℝ) * (n : ℝ) ^ p.I.length) ^ 10 := by
    exact_mod_cast hpow10
  have hLHS_pos : 0 < (p.remLen : ℝ) ^ 10 * (2 : ℝ) ^ p.I.length := by positivity
  have hlog_le := Real.log_le_log hLHS_pos hreal_pow
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_pow, Real.log_mul hPpos.ne' (by positivity), Real.log_pow] at hlog_le
  push_cast at hlog_le
  have hdiv : (p.remLen : ℝ) ≠ 0 := hRpos.ne'
  have hXne0 : (X.length : ℝ) ≠ 0 := hXpos.ne'
  have hlog_div : Real.log ((X.length : ℝ) / p.remLen) =
      Real.log X.length - Real.log p.remLen := Real.log_div hXne0 hdiv
  have hI_cast : ((J.length - p.I.length : Nat) : ℝ) = (J.length : ℝ) - (p.I.length : ℝ) :=
    Nat.cast_sub hp_I_le
  simp only [Real.logb, hlog_div]
  rw [hI_cast]
  have hkey : (p.I.length : ℝ) * Real.log 2 / 10 ≤
      Real.log p.elems.length + (p.I.length : ℝ) * Real.log n - Real.log p.remLen := by
    linarith
  have hdiv_log2 := div_le_div_of_nonneg_right hkey hlog2_pos.le
  have hdiv_simp : ((p.I.length : ℝ) * Real.log 2 / 10) / Real.log 2 = (p.I.length : ℝ) / 10 := by
    field_simp [hlog2_pos.ne']
  have hrhs_simp : (Real.log p.elems.length + (p.I.length : ℝ) * Real.log n - Real.log p.remLen) /
      Real.log 2 =
      Real.log p.elems.length / Real.log 2 + (p.I.length : ℝ) * (Real.log n / Real.log 2) -
        Real.log p.remLen / Real.log 2 := by
    ring
  rw [hdiv_simp, hrhs_simp] at hdiv_log2
  have hsub_div : (Real.log X.length - Real.log p.remLen) / Real.log 2 =
      Real.log X.length / Real.log 2 - Real.log p.remLen / Real.log 2 := by
    ring
  rw [hsub_div]
  linarith

/-! ## Section 3: `[MYZ25-E4]` Explicit `57`-Point `[8]^2` Counterexample -/

/-- Printed buggy `Algorithm 2` (`J := J \ I_i` mutation across loop iterations) that fails
`MYZDense` on `J_init \ I_i` (`[MYZ25-E4]`). -/
def buggyAlg2 {N n : Nat} : Nat → List (XDom N n) → List (Fin N) → List (MYZCarvedPiece N n)
  | 0, _, _ => []
  | _, [], _ => []
  | fuel + 1, x0 :: xs, J =>
      let R := x0 :: xs
      match findMaxViolationMYZ R J with
      | none => [⟨[], x0, R, R.length⟩]
      | some (K, β) =>
          let P := R.filter (xAgree K β)
          let R' := R.filter fun x => !xAgree K β x
          let J' := J.filter fun v => decide (v ∉ K)
          ⟨K, β, P, R.length⟩ :: buggyAlg2 fuel R' J'

/-- Explicit `57`-point subset of `[8]^2` (`({0} × [8]) ∪ ({1..7} × [7])`), refuting printed
`Algorithm 2`'s `J := J \ I_i` mutation (`[MYZ25-E4]`). -/
def witnessX57 : List (XDom 2 8) :=
  (allXDom 2 8).filter fun x => decide ((x 0).val = 0 ∨ (x 1).val ≠ 7)

/-- Exact size `57` and `Nodup` property of `witnessX57`. -/
theorem witnessX57_spec : witnessX57.Nodup ∧ witnessX57.length = 57 := by
  refine ⟨(allXDom_nodup 2 8).filter _, ?_⟩
  decide

private def x57Coord0 : Fin 2 := ⟨0, by decide⟩
private def x57Coord1 : Fin 2 := ⟨1, by decide⟩

private def testMYZDenseDecide {N n : Nat} (A : List (XDom N n)) (J : List (Fin N)) : Bool :=
  ((listSublists J).filter fun K => decide (K ≠ [])).all fun K =>
    A.all fun β =>
      decide (((A.filter (xAgree K β)).length * n ^ K.length) ^ 10 ≤ A.length ^ 10 * 2 ^ K.length)

private theorem not_myzDense_of_test_false {N n : Nat} {A : List (XDom N n)} {J : List (Fin N)}
    (hJnd : J.Nodup) (hf : testMYZDenseDecide A J = false) : ¬ MYZDense A J := by
  intro hD
  have htrue : testMYZDenseDecide A J = true := by
    dsimp only [testMYZDenseDecide]
    rw [List.all_eq_true]
    intro K hK
    rw [List.all_eq_true]
    intro β _
    obtain ⟨hKsub, hKne⟩ := List.mem_filter.mp hK
    obtain ⟨hKnd, hKinJ⟩ := listSublists_nodup_sub J hJnd K hKsub
    exact decide_eq_true (hD K (of_decide_eq_true hKne) hKnd hKinJ β)
  rw [htrue] at hf
  cases hf

/-- **Erratum `[MYZ25-E4]` Separation Theorem (`myz25_e4_buggy_alg2_57pt_counterexample`):**
On `witnessX57 ⊆ [8]^2` (`|witnessX57| = 57`), the printed `Algorithm 2` (`buggyAlg2` with
`J := J \ I_i`) outputs a piece `p` that fails `MYZDense` on `J_init \ p.I`, whereas repaired
`myzDensityPartition witnessX57 [0, 1]` partitions all `57` points into `MYZDense` slices. -/
theorem myz25_e4_buggy_alg2_57pt_counterexample :
    let J0 : List (Fin 2) := [x57Coord0, x57Coord1]
    (∃ p ∈ buggyAlg2 57 witnessX57 J0,
      ¬ MYZDense p.elems (J0.filter fun v => decide (v ∉ p.I))) ∧
    (∀ p ∈ myzDensityPartition witnessX57 J0,
      MYZDense p.elems (J0.filter fun v => decide (v ∉ p.I))) := by
  let J0 : List (Fin 2) := [x57Coord0, x57Coord1]
  have hJnd : J0.Nodup := by decide
  have hwitness_bug :
      ((buggyAlg2 57 witnessX57 J0).any fun p =>
        !testMYZDenseDecide p.elems (J0.filter fun v => decide (v ∉ p.I))) = true := by
    decide
  refine ⟨?_, ?_⟩
  · obtain ⟨p, hp, hfail⟩ := List.any_eq_true.mp hwitness_bug
    have hf : testMYZDenseDecide p.elems (J0.filter fun v => decide (v ∉ p.I)) = false := by
      cases h : testMYZDenseDecide p.elems (J0.filter fun v => decide (v ∉ p.I)) with
      | false => rfl
      | true => rw [h] at hfail; cases hfail
    exact ⟨p, hp, not_myzDense_of_test_false (hJnd.filter _) hf⟩
  · have hpart := myz25_lemma8_density_restoring_partition witnessX57 J0
      witnessX57_spec.1 hJnd
    intro p hp
    exact (hpart.2.2.2.1 p hp).2.2.2.2.2.2.1

/-! ## Section 4: `[MYZ25-E1]` Entropy-Sum Repair (`3 / 2` via `e² < 8`) & Threshold Constants -/

/-- Rational witness `e² < 8` proving `2 / 3 ≤ Real.log 2` and `1 / Real.log 2 ≤ 3 / 2`
(`Real.exp 2 < 8` via `Real.exp_one_lt_d9`). -/
theorem real_exp_two_lt_eight : Real.exp 2 < 8 := by
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have he0 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
  nlinarith

/-- Lower bound `2 / 3 ≤ Real.log 2` and upper bound `1 / Real.log 2 ≤ 3 / 2` (`[MYZ25-E1]`). -/
theorem inv_log_two_le_three_halves :
    (2 : ℝ) / 3 ≤ Real.log 2 ∧ 1 / Real.log 2 ≤ 3 / 2 := by
  have hlt : (2 : ℝ) / 3 < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hpos : 0 < Real.log 2 := by linarith
  refine ⟨hlt.le, ?_⟩
  rw [div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 2)]
  linarith

/-- Explicit refutation of `MYZ '25` `Eq. (4)` (`≤ 1`):
`1 < 1 / Real.log 2`, `2^6 * 6! < 6^6` (`46080 < 46656`), and at uniform `m = 6`,
`E[δ_j] = (1/6) ∑_{j=0}^5 log₂(6 / (6 - j)) > 1`. -/
theorem myz25_e1_eq4_m6_counterexample :
    1 < 1 / Real.log 2 ∧
    2 ^ 6 * Nat.factorial 6 < 6 ^ 6 ∧
    (1 : ℝ) < (1 / 6 : ℝ) * ∑ j ∈ Finset.range 6, Real.logb 2 ((6 : ℝ) / (6 - j : ℕ)) := by
  have hln2_lt : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hinv_gt : 1 < 1 / Real.log 2 := (one_lt_div hln2_pos).mpr hln2_lt
  have hnat : 2 ^ 6 * Nat.factorial 6 < 6 ^ 6 := by decide
  have hsum_gt : (1 : ℝ) <
      (1 / 6 : ℝ) * ∑ j ∈ Finset.range 6, Real.logb 2 ((6 : ℝ) / (6 - j : ℕ)) := by
    have hexpand : ∑ j ∈ Finset.range 6, Real.logb 2 ((6 : ℝ) / (6 - j : ℕ)) =
        (Real.log ((6 : ℝ) / 6) + Real.log ((6 : ℝ) / 5) + Real.log ((6 : ℝ) / 4) +
         Real.log ((6 : ℝ) / 3) + Real.log ((6 : ℝ) / 2) + Real.log ((6 : ℝ) / 1)) /
          Real.log 2 := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Real.logb]
      have h0 : ((6 - (0 : ℕ) : ℕ) : ℝ) = 6 := by norm_num
      have h1 : ((6 - (1 : ℕ) : ℕ) : ℝ) = 5 := by norm_num
      have h2 : ((6 - (2 : ℕ) : ℕ) : ℝ) = 4 := by norm_num
      have h3 : ((6 - (3 : ℕ) : ℕ) : ℝ) = 3 := by norm_num
      have h4 : ((6 - (4 : ℕ) : ℕ) : ℝ) = 2 := by norm_num
      have h5 : ((6 - (5 : ℕ) : ℕ) : ℝ) = 1 := by norm_num
      rw [h0, h1, h2, h3, h4, h5]
      ring
    have hprod : Real.log ((6 : ℝ) / 6) + Real.log ((6 : ℝ) / 5) + Real.log ((6 : ℝ) / 4) +
        Real.log ((6 : ℝ) / 3) + Real.log ((6 : ℝ) / 2) + Real.log ((6 : ℝ) / 1) =
        Real.log ((6 : ℝ) ^ 6 / 720) := by
      rw [← Real.log_mul (by norm_num) (by norm_num),
          ← Real.log_mul (by norm_num) (by norm_num),
          ← Real.log_mul (by norm_num) (by norm_num),
          ← Real.log_mul (by norm_num) (by norm_num),
          ← Real.log_mul (by norm_num) (by norm_num)]
      congr 1
      norm_num
    have hlt64 : (2 : ℝ) ^ 6 < (6 : ℝ) ^ 6 / 720 := by norm_num
    have hlog64 : Real.log ((2 : ℝ) ^ 6) < Real.log ((6 : ℝ) ^ 6 / 720) :=
      Real.log_lt_log (by positivity) hlt64
    rw [Real.log_pow] at hlog64
    rw [hexpand, hprod]
    have hdiv6 : 6 < Real.log ((6 : ℝ) ^ 6 / 720) / Real.log 2 :=
      (lt_div_iff₀ hln2_pos).mpr (by simpa using hlog64)
    linarith
  exact ⟨hinv_gt, hnat, hsum_gt⟩

/-- Binary-split entropy bound: for any nonnegative integer split `a + b = tot` (`0 < tot`),
`((a / tot) log₂ (tot / a)) + ((b / tot) log₂ (tot / b)) ≤ 1`. -/
theorem myz25_e1_binary_split_entropy_le (a b : Nat) (htot : 0 < a + b) :
    (if a = 0 then 0 else ((a : ℝ) / ((a + b : Nat) : ℝ)) *
        Real.logb 2 (((a + b : Nat) : ℝ) / (a : ℝ))) +
    (if b = 0 then 0 else ((b : ℝ) / ((a + b : Nat) : ℝ)) *
        Real.logb 2 (((a + b : Nat) : ℝ) / (b : ℝ))) ≤ 1 := by
  let t : ℝ := ((a + b : Nat) : ℝ)
  have ht_pos : 0 < t := Nat.cast_pos.mpr htot
  have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsingle : ∀ x : Nat,
      (if x = 0 then (0 : ℝ) else ((x : ℝ) / t) * Real.log (t / (x : ℝ))) ≤
        (1 / 2 - (x : ℝ) / t) + ((x : ℝ) / t) * Real.log 2 := by
    intro x
    by_cases hx : x = 0
    · simp [hx]
    · simp only [hx, ↓reduceIte]
      have hx_pos : (0 : ℝ) < x := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hx)
      have harg_pos : 0 < t / (2 * (x : ℝ)) := by positivity
      have hle := Real.log_le_sub_one_of_pos harg_pos
      have hlog_div : Real.log (t / (2 * (x : ℝ))) = Real.log (t / (x : ℝ)) - Real.log 2 := by
        have : t / (2 * (x : ℝ)) = (t / (x : ℝ)) / 2 := by ring
        rw [this, Real.log_div (by positivity) (by norm_num)]
      rw [hlog_div] at hle
      have hmul := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ (x : ℝ) / t)
      have hrhs : ((x : ℝ) / t) * (t / (2 * (x : ℝ)) - 1) = 1 / 2 - (x : ℝ) / t := by
        field_simp [ht_pos.ne', hx_pos.ne']
      have hlhs : ((x : ℝ) / t) * (Real.log (t / (x : ℝ)) - Real.log 2) =
          ((x : ℝ) / t) * Real.log (t / (x : ℝ)) - ((x : ℝ) / t) * Real.log 2 := by ring
      linarith
  have ha := hsingle a
  have hb := hsingle b
  have hsum_t : (a : ℝ) / t + (b : ℝ) / t = 1 := by
    have hab_pos : (0 : ℝ) < (a : ℝ) + (b : ℝ) := by exact_mod_cast htot
    dsimp only [t]
    rw [Nat.cast_add, ← add_div]
    exact div_self hab_pos.ne'
  have hln_bound :
      (if a = 0 then (0 : ℝ) else ((a : ℝ) / t) * Real.log (t / (a : ℝ))) +
      (if b = 0 then (0 : ℝ) else ((b : ℝ) / t) * Real.log (t / (b : ℝ))) ≤ Real.log 2 := by
    have : (1 / 2 - (a : ℝ) / t + (a : ℝ) / t * Real.log 2) +
        (1 / 2 - (b : ℝ) / t + (b : ℝ) / t * Real.log 2) =
        (1 - ((a : ℝ) / t + (b : ℝ) / t)) + ((a : ℝ) / t + (b : ℝ) / t) * Real.log 2 := by ring
    rw [hsum_t] at this
    linarith
  have hconv : ∀ x : Nat,
      (if x = 0 then (0 : ℝ) else ((x : ℝ) / t) * Real.logb 2 (t / (x : ℝ))) =
        (if x = 0 then (0 : ℝ) else ((x : ℝ) / t) * Real.log (t / (x : ℝ))) / Real.log 2 := by
    intro x
    by_cases hx : x = 0
    · simp [hx]
    · simp only [hx, ↓reduceIte, Real.logb]
      ring
  rw [hconv a, hconv b, ← add_div]
  exact (div_le_one hln2_pos).mpr hln_bound

/-- Recursive natural-log suffix entropy sum `∑_j (w_j / tot) * ln(tot / ∑_{v ≥ j} w_v)`. -/
noncomputable def suffixEntropyLn (ws : List Nat) (tot : Nat) : ℝ :=
  match ws with
  | [] => 0
  | w :: rest =>
      (if w = 0 then 0 else ((w : ℝ) / (tot : ℝ)) *
        Real.log ((tot : ℝ) / (((w + rest.sum : Nat) : ℝ)))) +
      suffixEntropyLn rest tot

/-- Recursive base-2 suffix entropy sum `∑_j (w_j / tot) * log₂(tot / ∑_{v ≥ j} w_v)`. -/
noncomputable def suffixEntropyLog2 (ws : List Nat) (tot : Nat) : ℝ :=
  match ws with
  | [] => 0
  | w :: rest =>
      (if w = 0 then 0 else ((w : ℝ) / (tot : ℝ)) *
        Real.logb 2 ((tot : ℝ) / (((w + rest.sum : Nat) : ℝ)))) +
      suffixEntropyLog2 rest tot

private theorem suffixEntropyLog2_eq_div (ws : List Nat) (tot : Nat) :
    suffixEntropyLog2 ws tot = suffixEntropyLn ws tot / Real.log 2 := by
  induction ws with
  | nil => simp [suffixEntropyLog2, suffixEntropyLn]
  | cons w rest ih =>
      simp only [suffixEntropyLog2, suffixEntropyLn, ih, Real.logb]
      by_cases hw : w = 0
      · simp [hw]
      · simp only [hw, ↓reduceIte]
        ring

private noncomputable def gEnt (x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else x * (1 - Real.log x)

private theorem suffixEntropyLn_le_gEnt (tot : Nat) (htot : 0 < tot) :
    ∀ ws : List Nat, suffixEntropyLn ws tot ≤ gEnt ((ws.sum : ℝ) / (tot : ℝ))
  | [] => by simp [suffixEntropyLn, gEnt]
  | w :: rest => by
      have ih := suffixEntropyLn_le_gEnt tot htot rest
      have ht_pos : (0 : ℝ) < tot := Nat.cast_pos.mpr htot
      dsimp only [suffixEntropyLn]
      by_cases hw : w = 0
      · simp only [hw, ↓reduceIte, zero_add]
        have hsum : ((0 :: rest).sum : ℝ) = (rest.sum : ℝ) := by simp
        rw [hsum]
        exact ih
      · have hw_pos : (0 : ℝ) < w := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hw)
        let s1 : ℝ := (((w + rest.sum : Nat) : ℝ) / (tot : ℝ))
        let s0 : ℝ := ((rest.sum : ℝ) / (tot : ℝ))
        have hs1_pos : 0 < s1 := by
          dsimp only [s1]; positivity
        have hnot_s1 : ¬ s1 ≤ 0 := not_le_of_gt hs1_pos
        have hp_eq : (w : ℝ) / (tot : ℝ) = s1 - s0 := by
          dsimp only [s1, s0]; push_cast; ring
        have harg_eq : (tot : ℝ) / (((w + rest.sum : Nat) : ℝ)) = 1 / s1 := by
          dsimp only [s1]; field_simp [ht_pos.ne']
        have hterm_eq : ((w : ℝ) / (tot : ℝ)) *
            Real.log ((tot : ℝ) / (((w + rest.sum : Nat) : ℝ))) =
            (s1 - s0) * (-Real.log s1) := by
          rw [hp_eq, harg_eq, one_div, Real.log_inv]
        simp only [hw, ↓reduceIte]
        rw [hterm_eq]
        have hg1 : gEnt s1 = s1 * (1 - Real.log s1) := by
          dsimp only [gEnt]
          simp [hnot_s1]
        have hsum_cast : ((w :: rest).sum : ℝ) / (tot : ℝ) = s1 := by
          dsimp only [s1]; simp [List.sum_cons]
        rw [hsum_cast, hg1]
        by_cases hr0 : rest.sum = 0
        · have hs0_zero : s0 = 0 := by dsimp only [s0]; simp [hr0]
          have hg0 : gEnt s0 = 0 := by dsimp only [gEnt]; simp [hs0_zero]
          rw [hg0] at ih
          rw [hs0_zero, sub_zero]
          have hle : s1 * (-Real.log s1) ≤ s1 * (1 - Real.log s1) := by nlinarith
          linarith
        · have hr_pos : 0 < rest.sum := Nat.pos_of_ne_zero hr0
          have hs0_pos : 0 < s0 := by dsimp only [s0]; positivity
          have hg0 : gEnt s0 = s0 * (1 - Real.log s0) := by
            dsimp only [gEnt]
            simp [not_le_of_gt hs0_pos]
          rw [hg0] at ih
          have hlog_ineq := Real.log_le_sub_one_of_pos (div_pos hs1_pos hs0_pos)
          rw [Real.log_div hs1_pos.ne' hs0_pos.ne'] at hlog_ineq
          have hmul := mul_le_mul_of_nonneg_left hlog_ineq hs0_pos.le
          have hrhs : s0 * (s1 / s0 - 1) = s1 - s0 := by
            field_simp [hs0_pos.ne']
          rw [hrhs] at hmul
          have hstep : (s1 - s0) * (-Real.log s1) + s0 * (1 - Real.log s0) ≤
              s1 * (1 - Real.log s1) := by
            nlinarith
          linarith

/-- **Repaired `MYZ '25` `Eq. (4)` Bound (`myz25_e1_suffix_entropy_sum_le`):**
For every nonempty list `ws` of nonnegative weights with positive total `W = ws.sum > 0`:
1. `∑_j (w_j / W) ln(W / ∑_{v ≥ j} w_v) ≤ 1`, and
2. `∑_j (w_j / W) log₂(W / ∑_{v ≥ j} w_v) ≤ 3 / 2` (repairing false printed `≤ 1`). -/
theorem myz25_e1_suffix_entropy_sum_le (ws : List Nat) (hws : 0 < ws.sum) :
    suffixEntropyLn ws ws.sum ≤ 1 ∧ suffixEntropyLog2 ws ws.sum ≤ 3 / 2 := by
  have hln := suffixEntropyLn_le_gEnt ws.sum hws ws
  have hw_pos : (0 : ℝ) < ws.sum := Nat.cast_pos.mpr hws
  have hone : (ws.sum : ℝ) / (ws.sum : ℝ) = 1 := div_self hw_pos.ne'
  rw [hone] at hln
  have hg1 : gEnt 1 = 1 := by simp [gEnt, Real.log_one]
  rw [hg1] at hln
  refine ⟨hln, ?_⟩
  rw [suffixEntropyLog2_eq_div]
  have h23 := inv_log_two_le_three_halves.1
  have hln2_pos : 0 < Real.log 2 := by linarith
  rw [div_le_div_iff₀ hln2_pos (by norm_num : (0 : ℝ) < 2)]
  nlinarith

/-- Rational tenth-power constants for `MYZ '25` `Claim 13`, `Lemma 12`, & `Theorem 2`:
- `2 < (27 / 25) ^ 10` (`2 ^ (1 / 10) < 1.08`),
- `(19 : ℝ) / 5670 > 1 / 300`,
- `(81 : ℝ) / 125 < 2 / 3`, and
- universal `n ≥ 4` parity density margin `((n + 1) / 2 : ℝ) / n * (27 / 25) ≤ 81 / 125`
  (and `(27 / 50)` for even `n` or `n = 2`). -/
theorem myz25_e1_constants :
    (2 : ℝ) < ((27 : ℝ) / 25) ^ 10 ∧
    (1 : ℝ) / 300 < 19 / 5670 ∧
    (81 : ℝ) / 125 < 2 / 3 ∧
    (2 / 3 - (27 : ℝ) / 50) / ((27 / 25) * 35) = 19 / 5670 ∧
    (2 / 3 - (81 : ℝ) / 125) / ((27 / 25) * 35) = 1 / 2025 := by
  norm_num

/-- For `n ≥ 4` (or `n = 2`), the `Claim 13` factor `((n + 1) / 2 : ℕ) / n * (27 / 25)`
is bounded by `81 / 125 < 2 / 3` universally, and by `27 / 50 = 0.54` when `n` is even or `n = 2`. -/
theorem myz25_parity_margin_le {n : Nat} (hn : n = 2 ∨ 4 ≤ n) :
    (((n + 1) / 2 : Nat) : ℝ) / (n : ℝ) * (27 / 25) ≤ 81 / 125 ∧
    ((n % 2 = 0 ∨ n = 2) → (((n + 1) / 2 : Nat) : ℝ) / (n : ℝ) * (27 / 25) ≤ 27 / 50) := by
  have hn0 : 0 < n := by rcases hn with rfl | h4 <;> omega
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  refine ⟨?_, ?_⟩
  · have hnat : 5 * ((n + 1) / 2) ≤ 3 * n := by rcases hn with rfl | h4 <;> omega
    have hreal : (5 : ℝ) * (((n + 1) / 2 : Nat) : ℝ) ≤ 3 * (n : ℝ) := by exact_mod_cast hnat
    rw [div_mul_eq_mul_div, div_le_iff₀ hnpos]
    linarith
  · intro hev
    have hnat : 2 * ((n + 1) / 2) ≤ n := by rcases hev with h | rfl <;> omega
    have hreal : (2 : ℝ) * (((n + 1) / 2 : Nat) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnat
    rw [div_mul_eq_mul_div, div_le_iff₀ hnpos]
    linarith

end PNP.MYZ25DensityRestoringCore

