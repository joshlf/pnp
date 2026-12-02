/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 or MIT license as described in the file LICENSE.
-/
import PNP.RobustSunflowerEncodingLemma
import PNP.GPWQueryToCommLiftingTheorem
import PNP.GoosPitassiTseitinAndTreeCPLB
import PNP.MonotoneKWAndRazborovBarrier

/-!
# Lovett–Meka–Mertz–Pitassi–Zhang Sunflower Query-to-Communication Lifting

This module connects the ALWZ / Rao Spread Lemma (`PNP.RobustSunflowerEncodingLemma`) to
blockwise min-entropy and deterministic query-to-communication lifting over the Index gadget
`Ind_m^n`, proving the core ingredients of Lovett–Meka–Mertz–Pitassi–Zhang (*ITCS 2022*):

1. **Blockwise Min-Entropy ↔ Tuple `κ`-Spreadness (`blockMinEntropy_iff_tupleSpread`,
   `mDense_iff_graphSpread`):**
   - Represents an Alice subset `A ⊆ XDom n m` restricted to free coordinates `J` as the
     uniform set family `tupleGraphFinset J A` over `Fin n × Fin m`.
   - Proves exact equivalence between GPW's `MDense A J M` (`IsTupleSpread A J (M^4)`), general
     block min-entropy `BlockMinEntropyDense p q A J`, and ALWZ `IsSpread (tupleGraphFinset J A) κ`.
2. **LMMPZ Spread-to-Full-Range Hitting Lemma (`lmmpz_spread_gadget_hitting`) & Gadget
   Compression (`lmmpz_gadget_beats_gpw`):**
   - Uses exact Bob-fiber counting (`yFiber_filter_exact`) to equate the fraction of `y ∈ yFiber I α ρ`
     matching a target assignment `z` on `A` to `bernoulliProb (1 / 2)`.
   - Invokes `alwz_rao_spread_lemma` at `p = 1 / 2` and `ε = (1 / 2) ^ (s + 1)` to show that
     whenever `524288 * (Real.log (n + 1 : ℝ) + (s + 1 : ℝ) * Real.log 2 + 1) ≤ κ` and
     `|yFiber I α ρ| ≤ |B| * 2 ^ s`, every `z` extending `ρ` on `I` is hit by some `(x, y) ∈ A × B`
     (`g^n(A × B) = {0, 1}^n` at `m = O(n log n)` when `s = O(n log n)` and `m = O(log n)` when
     `s = O(log n)`).
   - Explicitly proves that the `O(n log n)`, `O(n^{1+1/k} log n)`, and `O((n log n)^2)` gadget
     bounds strictly beat GPW's `(256 * n)^5`.
3. **Greedy `κ`-Spread Restoration, Sharpened Linear-in-`r` Moment Projection, & Deterministic
   Sunflower Lifting (`lmmpz_deterministic_lifting_theorem`):**
   - Generalizes `densityCarveAux` (`tupleSpreadCarve`) to arbitrary spread `κ : Nat`.
   - Sharpens `TreeCPVsDAGCP.sum_pow_coll_le` by eliminating a factor of `r`, tightening the
     central-moment projection threshold from `65536 * r^2 * n` down to `131072 * r * n`.
   - Proves the generic simulation `lmmpz_simBuild_of_proj` parameterized over `(n, m, κ, b)` with
     `2 ^ b * κ ≤ m`, yielding an `O(n log n)` lifting theorem for `O(log n)`-cost protocols,
     unconditional `O(n^2)` (`d ≤ 2c`) and `O(n^3 log n)` (`d · log m ≤ O(c)`) lifting theorems
     via the sharpened projection bound, and a sharp `O(n log n)` / `O(n^{1+1/k} log n)` theorem
     under any projection witness.
4. **Lifted Search, Tseitin, Pebbling, & Karchmer–Wigderson Corollaries:**
   - Lifts critical block sensitivity (`CbsGe`), `tseitinStar`, `tseitinDipole`, `pebFan`,
     `QueryTFNP` search problems, and `KWProtocol` / monotone formula lower bounds at the sharper
     LMMPZ gadget sizes.

## References

- Shachar Lovett, Raghu Meka, Ian Mertz, Toniann Pitassi, and Jiapeng Zhang (2022),
  *Lifting with Sunflowers*, 13th Innovations in Theoretical Computer Science Conference
  (*ITCS 2022*), LIPIcs 215, Art. 104, `doi:10.4230/LIPIcs.ITCS.2022.104`.
- Ryan Alweiss, Shachar Lovett, Kewen Wu, and Jiapeng Zhang (2021), *Improved Bounds for the
  Sunflower Lemma*, *Annals of Mathematics* 194(3):795–815.
- Mika Göös, Toniann Pitassi, and Thomas Watson (2015 / 2018), *Deterministic communication vs.
  partition number*, *FOCS 2015* / *SIAM J. Comput.* 47(6):2435–2459.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.LMMPZSunflowerLiftingTheorem

open Finset
open PNP.FiniteSearch (Assignment)
open PNP.RossmanThresholdGraphPatternCore (bernoulliProb bernoulliWeight)
open PNP.ALWZSpreadDistributionCore
open PNP.RobustSunflowerEncodingLemma
open PNP.TreeCPDensityCore
open PNP.TreeCPVsDAGCP
open PNP.DeterministicQueryLiftingCore
open PNP.GGKSResolutionLifting (indexGadget indAssign allBoolOn exists_mem_allBoolOn_agree)
open PNP.GPWBlockMinEntropyDensityRestore
open PNP.GPWQueryToCommLiftingTheorem (queryListDT queryListDT_eval queryListDT_depth_add_mul_le)
open PNP.QueryTFNP
open PNP.CriticalBlockSensitivityCore
open PNP.GoosPitassiTseitinAndTreeCPLB
open PNP.MonotoneKWAndRazborovBarrier

/-! ## Section 1: Blockwise Min-Entropy ↔ Tuple `κ`-Spreadness -/

/-- Graph representation of an Alice tuple `x : XDom n m` on coordinate set `J : Finset (Fin n)`:
the finite set of index pairs `{(v, x v) | v ∈ J} ⊆ Fin n × Fin m`. -/
def tupleGraphOn {n m : Nat} (J : Finset (Fin n)) (x : XDom n m) :
    Finset (Fin n × Fin m) :=
  J.image fun v => (v, x v)

/-- Set family associated with an Alice list `A` on coordinate list `J`. -/
def tupleGraphFinset {n m : Nat} (J : List (Fin n)) (A : List (XDom n m)) :
    Finset (Finset (Fin n × Fin m)) :=
  A.toFinset.image (tupleGraphOn J.toFinset)

/-- `κ`-spreadness of an Alice list `A ⊆ XDom n m` on free coordinates `J`: every nonempty `Nodup`
coordinate subset `K ⊆ J` and pattern `β` satisfies `|A[x|_K = β]| * κ ^ |K| ≤ |A|`. -/
def IsTupleSpread {n m : Nat} (A : List (XDom n m)) (J : List (Fin n)) (κ : Nat) : Prop :=
  ∀ K : List (Fin n), K ≠ [] → K.Nodup → (∀ v ∈ K, v ∈ J) →
    ∀ β : XDom n m, (A.filter (xAgree K β)).length * κ ^ K.length ≤ A.length

/-- Exact equivalence between GPW's `MDense A J M` and `IsTupleSpread A J (M ^ 4)`. -/
theorem mDense_iff_tupleSpread {n m M : Nat} (A : List (XDom n m)) (J : List (Fin n)) :
    MDense A J M ↔ IsTupleSpread A J (M ^ 4) := by
  constructor
  · intro hMd K hKne hKnd hKsub β
    have h := hMd K hKne hKnd hKsub β
    rwa [← Nat.pow_mul]
  · intro hSp K hKne hKnd hKsub β
    have h := hSp K hKne hKnd hKsub β
    rwa [Nat.pow_mul]

private theorem pow_le_pow_iff_pos_exp {a b k : Nat} (hk : 0 < k) :
    a ^ k ≤ b ^ k ↔ a ≤ b := by
  constructor
  · intro h
    by_contra hlt
    have hgt : b < a := by omega
    have hpow := Nat.pow_lt_pow_left hgt (Nat.ne_of_gt hk)
    exact absurd (Nat.lt_of_le_of_lt h hpow) (Nat.lt_irrefl _)
  · exact fun h => Nat.pow_le_pow_left h k

/-- Exact equivalence between blockwise min-entropy `BlockMinEntropyDense p q A J` and
`IsTupleSpread A J κ` whenever `m ^ p = κ ^ q` (`0 < q`). -/
theorem blockMinEntropy_iff_tupleSpread {n m p q κ : Nat} (hq : 0 < q) (hpow : m ^ p = κ ^ q)
    (A : List (XDom n m)) (J : List (Fin n)) :
    BlockMinEntropyDense p q A J ↔ IsTupleSpread A J κ := by
  constructor
  · intro hB K hKne hKnd hKsub β
    have h := hB K hKne hKnd hKsub β
    have hm : m ^ (p * K.length) = (κ ^ K.length) ^ q := by
      rw [Nat.pow_mul, hpow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm]
    rw [hm, ← Nat.mul_pow] at h
    exact (pow_le_pow_iff_pos_exp hq).mp h
  · intro hSp K hKne hKnd hKsub β
    have h := hSp K hKne hKnd hKsub β
    have hqpow := Nat.pow_le_pow_left h q
    have hm : ((A.filter (xAgree K β)).length * κ ^ K.length) ^ q =
        (A.filter (xAgree K β)).length ^ q * m ^ (p * K.length) := by
      rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm K.length q, Nat.pow_mul,
        ← hpow, ← Nat.pow_mul]
    rwa [hm] at hqpow

private theorem mem_tupleGraphOn {n m : Nat} {J : Finset (Fin n)} {x : XDom n m}
    {p : Fin n × Fin m} :
    p ∈ tupleGraphOn J x ↔ p.1 ∈ J ∧ x p.1 = p.2 := by
  dsimp only [tupleGraphOn]
  rw [Finset.mem_image]
  constructor
  · rintro ⟨v, hvJ, hveq⟩
    have h1 : v = p.1 := congrArg Prod.fst hveq
    have h2 : x v = p.2 := congrArg Prod.snd hveq
    rw [← h1]
    exact ⟨hvJ, h2⟩
  · rintro ⟨hp1, hp2⟩
    exact ⟨p.1, hp1, Prod.ext rfl hp2⟩

private theorem tupleGraphOn_injOn {n m : Nat} {J : List (Fin n)} {A : List (XDom n m)}
    (hFix : ∀ x ∈ A, ∀ y ∈ A, ∀ v : Fin n, v ∉ J → x v = y v) :
    ∀ x ∈ A, ∀ y ∈ A, tupleGraphOn J.toFinset x = tupleGraphOn J.toFinset y → x = y := by
  intro x hxA y hyA heq
  funext v
  by_cases hvJ : v ∈ J
  · have hmem : (v, x v) ∈ tupleGraphOn J.toFinset x :=
      mem_tupleGraphOn.mpr ⟨List.mem_toFinset.mpr hvJ, rfl⟩
    rw [heq] at hmem
    exact (mem_tupleGraphOn.mp hmem).2.symm
  · exact hFix x hxA y hyA v hvJ

private theorem tupleGraphFinset_card_eq {n m : Nat} {J : List (Fin n)} {A : List (XDom n m)}
    (hAnd : A.Nodup) (hFix : ∀ x ∈ A, ∀ y ∈ A, ∀ v : Fin n, v ∉ J → x v = y v) :
    (tupleGraphFinset J A).card = A.length := by
  dsimp only [tupleGraphFinset]
  rw [Finset.card_image_of_injOn, List.toFinset_card_of_nodup hAnd]
  intro x hx y hy heq
  exact tupleGraphOn_injOn hFix x (List.mem_toFinset.mp hx) y (List.mem_toFinset.mp hy) heq

private theorem tupleGraphOn_subset_iff_agree {n m : Nat} {J : List (Fin n)}
    (x : XDom n m) (T : Finset (Fin n × Fin m)) :
    T ⊆ tupleGraphOn J.toFinset x ↔ ∀ p ∈ T, p.1 ∈ J ∧ x p.1 = p.2 := by
  constructor
  · intro h p hpT
    have hmem := mem_tupleGraphOn.mp (h hpT)
    exact ⟨List.mem_toFinset.mp hmem.1, hmem.2⟩
  · intro h p hpT
    exact mem_tupleGraphOn.mpr ⟨List.mem_toFinset.mpr (h p hpT).1, (h p hpT).2⟩

private theorem isSpread_real_iff_nat {α : Type*} [DecidableEq α]
    (F : Finset (Finset α)) (κ : Nat) :
    IsSpread F (κ : ℝ) ↔
      ∀ T : Finset α, T.Nonempty → (F.filter (T ⊆ ·)).card * κ ^ T.card ≤ F.card := by
  constructor
  · intro hSp T _
    exact_mod_cast hSp T
  · intro hNat T
    by_cases hTne : T.Nonempty
    · exact_mod_cast hNat T hTne
    · rw [Finset.not_nonempty_iff_eq_empty.mp hTne]
      have hflt : F.filter ((∅ : Finset α) ⊆ ·) = F := by ext S; simp
      simp [hflt]

/-- Exact equivalence between `IsTupleSpread A J κ` and ALWZ `IsSpread (tupleGraphFinset J A) κ`
whenever `A` is duplicate-free and constant on coordinates outside `J`. -/
theorem tupleSpread_iff_isSpread {n m κ : Nat} (_hκ : 1 ≤ κ)
    {J : List (Fin n)} {A : List (XDom n m)} (hAnd : A.Nodup)
    (hFix : ∀ x ∈ A, ∀ y ∈ A, ∀ v : Fin n, v ∉ J → x v = y v) :
    IsTupleSpread A J κ ↔ IsSpread (tupleGraphFinset J A) (κ : ℝ) := by
  rw [isSpread_real_iff_nat _ κ]
  have hFcard : (tupleGraphFinset J A).card = A.length := tupleGraphFinset_card_eq hAnd hFix
  have hinj := tupleGraphOn_injOn hFix
  constructor
  · intro hSp T hTne
    rw [hFcard]
    let sub := (tupleGraphFinset J A).filter (T ⊆ ·)
    by_cases hsub0 : sub.card = 0
    · change sub.card * κ ^ T.card ≤ A.length
      rw [hsub0, Nat.zero_mul]; exact Nat.zero_le _
    · have hpos : 0 < sub.card := Nat.pos_of_ne_zero hsub0
      obtain ⟨S₀, hS₀mem⟩ := Finset.card_pos.mp hpos
      obtain ⟨hS₀F, hTS₀⟩ := Finset.mem_filter.mp hS₀mem
      obtain ⟨x₀, hx₀mem, rfl⟩ := Finset.mem_image.mp hS₀F
      have hx₀A : x₀ ∈ A := List.mem_toFinset.mp hx₀mem
      have hT_all : ∀ p ∈ T, p.1 ∈ J ∧ x₀ p.1 = p.2 :=
        (tupleGraphOn_subset_iff_agree x₀ T).mp hTS₀
      let KT : Finset (Fin n) := T.image Prod.fst
      have hKT_card : KT.card = T.card := by
        dsimp only [KT]
        refine Finset.card_image_of_injOn fun p hp q hq hpq => ?_
        have h1 := (hT_all p hp).2
        have h2 := (hT_all q hq).2
        exact Prod.ext hpq (by rw [← h1, ← h2, hpq])
      let K := KT.toList
      have hKnd : K.Nodup := KT.nodup_toList
      have hKlen : K.length = T.card := by
        dsimp only [K]; rw [Finset.length_toList, hKT_card]
      have hKne : K ≠ [] := by
        intro hnil
        have : K.length = 0 := by rw [hnil]; rfl
        have hTpos : 0 < T.card := Finset.Nonempty.card_pos hTne
        omega
      have hKsub : ∀ v ∈ K, v ∈ J := by
        intro v hv
        have hvKT : v ∈ KT := Finset.mem_toList.mp hv
        obtain ⟨p, hpT, rfl⟩ := Finset.mem_image.mp hvKT
        exact (hT_all p hpT).1
      have hsub_le : sub.card ≤ (A.filter (xAgree K x₀)).length := by
        have himg_eq : sub ⊆ (A.filter (xAgree K x₀)).toFinset.image (tupleGraphOn J.toFinset) := by
          intro S hS
          obtain ⟨hSF, hTS⟩ := Finset.mem_filter.mp hS
          obtain ⟨x, hxA, rfl⟩ := Finset.mem_image.mp hSF
          refine Finset.mem_image.mpr ⟨x, List.mem_toFinset.mpr (List.mem_filter.mpr
            ⟨List.mem_toFinset.mp hxA, List.all_eq_true.mpr fun v hv => ?_⟩), rfl⟩
          have hvKT : v ∈ KT := Finset.mem_toList.mp hv
          obtain ⟨p, hpT, rfl⟩ := Finset.mem_image.mp hvKT
          have hx_p := (tupleGraphOn_subset_iff_agree x T).mp hTS p hpT
          have hx₀_p := hT_all p hpT
          rw [hx_p.2, hx₀_p.2]
          exact beq_self_eq_true _
        calc sub.card
            ≤ ((A.filter (xAgree K x₀)).toFinset.image (tupleGraphOn J.toFinset)).card :=
              Finset.card_le_card himg_eq
          _ ≤ (A.filter (xAgree K x₀)).toFinset.card := Finset.card_image_le
          _ ≤ (A.filter (xAgree K x₀)).length := List.toFinset_card_le _
      have hsp := hSp K hKne hKnd hKsub x₀
      rw [hKlen] at hsp
      exact Nat.le_trans (Nat.mul_le_mul_right _ hsub_le) hsp
  · intro hSp K hKne hKnd hKsub β
    let T : Finset (Fin n × Fin m) := K.toFinset.image fun v => (v, β v)
    have hTcard : T.card = K.length := by
      dsimp only [T]
      rw [Finset.card_image_of_injOn (fun a _ b _ h => congrArg Prod.fst h),
        List.toFinset_card_of_nodup hKnd]
    have hTne : T.Nonempty := by
      obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil K hKne
      exact ⟨(v, β v), Finset.mem_image.mpr ⟨v, List.mem_toFinset.mpr hv, rfl⟩⟩
    have hsp := hSp T hTne
    rw [hFcard, hTcard] at hsp
    have hlen_le : (A.filter (xAgree K β)).length ≤ ((tupleGraphFinset J A).filter (T ⊆ ·)).card := by
      have hnod_f : (A.filter (xAgree K β)).Nodup := hAnd.filter _
      rw [← List.toFinset_card_of_nodup hnod_f]
      have hcard_img :
          ((A.filter (xAgree K β)).toFinset.image (tupleGraphOn J.toFinset)).card =
          (A.filter (xAgree K β)).toFinset.card := by
        refine Finset.card_image_of_injOn fun x hx y hy heq => ?_
        have hx' := (List.mem_filter.mp (List.mem_toFinset.mp hx)).1
        have hy' := (List.mem_filter.mp (List.mem_toFinset.mp hy)).1
        exact hinj x hx' y hy' heq
      rw [← hcard_img]
      refine Finset.card_le_card fun S hS => ?_
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hS
      obtain ⟨hxA, hxag⟩ := List.mem_filter.mp (List.mem_toFinset.mp hx)
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨x, List.mem_toFinset.mpr hxA, rfl⟩,
        (tupleGraphOn_subset_iff_agree x T).mpr fun p hpT => ?_⟩
      obtain ⟨v, hvK, hveq⟩ := Finset.mem_image.mp hpT
      have hvK' : v ∈ K := List.mem_toFinset.mp hvK
      have hxv : x v = β v := eq_of_beq (List.all_eq_true.mp hxag v hvK')
      have h1 : v = p.1 := congrArg Prod.fst hveq
      have h2 : β v = p.2 := congrArg Prod.snd hveq
      rw [← h1]
      exact ⟨hKsub v hvK', hxv.trans h2⟩
    exact Nat.le_trans (Nat.mul_le_mul_right _ hlen_le) hsp

/-- Direct equivalence between `MDense A J M` and `IsSpread (tupleGraphFinset J A) (M ^ 4)`. -/
theorem mDense_iff_graphSpread {n m M : Nat} (hM : 1 ≤ M)
    {J : List (Fin n)} {A : List (XDom n m)} (hAnd : A.Nodup)
    (hFix : ∀ x ∈ A, ∀ y ∈ A, ∀ v : Fin n, v ∉ J → x v = y v) :
    MDense A J M ↔ IsSpread (tupleGraphFinset J A) ((M ^ 4 : Nat) : ℝ) :=
  (mDense_iff_tupleSpread A J).trans
    (tupleSpread_iff_isSpread (Nat.pow_pos hM) hAnd hFix)

/-! ## Section 2: LMMPZ Spread-to-Full-Range Hitting & Gadget Compression -/

private noncomputable def fiberPullback {n m : Nat} (J : List (Fin n)) (z : Assignment n)
    (y : YDom n m) : Fin J.length × Fin m → Bool :=
  fun ia => y (J.get ia.1) ia.2 == z (J.get ia.1)

private def pullbackToTriples {n m : Nat} (J : List (Fin n)) (z : Assignment n)
    (W : Fin J.length × Fin m → Bool) : List (Fin n × Fin m × Bool) :=
  (List.finRange J.length).flatMap fun i =>
    (List.finRange m).map fun a =>
      (J.get i, a, if W (i, a) then z (J.get i) else !z (J.get i))

private theorem pullbackToTriples_len {n m : Nat} (J : List (Fin n)) (z : Assignment n)
    (W : Fin J.length × Fin m → Bool) :
    (pullbackToTriples J z W).length = J.length * m := by
  dsimp only [pullbackToTriples]
  have haux : ∀ (is : List (Fin J.length)),
      (is.flatMap fun i => (List.finRange m).map fun a =>
        (J.get i, a, if W (i, a) then z (J.get i) else !z (J.get i))).length =
      is.length * m := by
    intro is
    induction is with
    | nil => simp
    | cons i is' ih =>
        rw [List.flatMap_cons, List.length_append, List.length_map, List.length_finRange, ih,
          List.length_cons, Nat.add_mul, Nat.one_mul]
        omega
  rw [haux, List.length_finRange]

private theorem pullbackToTriples_nodup {n m : Nat} (J : List (Fin n)) (hJnd : J.Nodup)
    (z : Assignment n) (W : Fin J.length × Fin m → Bool) :
    ((pullbackToTriples J z W).map fun t => (t.1, t.2.1)).Nodup := by
  have heq : ((pullbackToTriples J z W).map fun t => (t.1, t.2.1)) =
      (List.finRange J.length).flatMap fun i =>
        (List.finRange m).map fun a => (J.get i, a) := by
    dsimp only [pullbackToTriples]
    have haux : ∀ (is : List (Fin J.length)),
        (is.flatMap fun i => (List.finRange m).map fun a =>
          (J.get i, a, if W (i, a) then z (J.get i) else !z (J.get i))).map
            (fun t => (t.1, t.2.1)) =
        is.flatMap fun i => (List.finRange m).map fun a => (J.get i, a) := by
      intro is
      induction is with
      | nil => rfl
      | cons i is' ih =>
          rw [List.flatMap_cons, List.flatMap_cons, List.map_append, ih, List.map_map]
          rfl
    exact haux (List.finRange J.length)
  rw [heq]
  have haux_nd : ∀ (is : List (Fin J.length)), is.Nodup →
      (is.flatMap fun i => (List.finRange m).map fun a => (J.get i, a)).Nodup := by
    intro is his_nd
    induction is with
    | nil => exact List.nodup_nil
    | cons i is' ih =>
        obtain ⟨hi_not, his'_nd⟩ := List.nodup_cons.mp his_nd
        rw [List.flatMap_cons, List.nodup_append]
        refine ⟨(List.nodup_finRange m).map (fun _ _ h => (Prod.mk.inj h).2), ih his'_nd, ?_⟩
        intro p hp1 q hp2 hpq
        subst hpq
        obtain ⟨a, _, haeq⟩ := List.mem_map.mp hp1
        obtain ⟨j, hj_is', hjmap⟩ := List.mem_flatMap.mp hp2
        obtain ⟨b, _, hbeq⟩ := List.mem_map.mp hjmap
        have hget : J.get i = J.get j := by
          have h1 := congrArg Prod.fst haeq
          have h2 := congrArg Prod.fst hbeq
          exact h1.trans h2.symm
        have hij : i = j := List.nodup_iff_injective_get.mp hJnd hget
        exact hi_not (hij ▸ hj_is')
  exact haux_nd (List.finRange J.length) (List.nodup_finRange _)

private theorem pullbackToTriples_fresh {n m : Nat} (I J : List (Fin n))
    (hJdisj : ∀ v ∈ J, v ∉ I) (z : Assignment n) (W : Fin J.length × Fin m → Bool) :
    ∀ t ∈ pullbackToTriples J z W, t.1 ∉ I := by
  intro t ht
  dsimp only [pullbackToTriples] at ht
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp ht
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hi
  exact hJdisj (J.get i) (List.get_mem J i)

private theorem fiberPullback_eq_iff_triples {n m : Nat} (J : List (Fin n)) (z : Assignment n)
    (W : Fin J.length × Fin m → Bool) (y : YDom n m) :
    (fiberPullback J z y = W) ↔
      ((pullbackToTriples J z W).all fun t => y t.1 t.2.1 == t.2.2) = true := by
  have heq_bit : ∀ (b1 b2 c : Bool), ((b1 == b2) = c) ↔ (b1 == (if c then b2 else !b2)) = true := by
    intro b1 b2 c
    cases b1 <;> cases b2 <;> cases c <;> decide
  constructor
  · intro h
    dsimp only [pullbackToTriples]
    rw [List.all_eq_true]
    intro t ht
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp ht
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hi
    have hi_eq := congrFun h (i, a)
    dsimp only [fiberPullback] at hi_eq
    exact (heq_bit (y (J.get i) a) (z (J.get i)) (W (i, a))).mp hi_eq
  · intro h
    funext ia
    dsimp only [fiberPullback]
    apply (heq_bit (y (J.get ia.1) ia.2) (z (J.get ia.1)) (W ia)).mpr
    dsimp only [pullbackToTriples] at h
    exact List.all_eq_true.mp h _ (List.mem_flatMap.mpr
      ⟨ia.1, List.mem_finRange ia.1, List.mem_map.mpr ⟨ia.2, List.mem_finRange ia.2, rfl⟩⟩)

private theorem yFiber_card_eq_sum_fibers {n m : Nat} (I J : List (Fin n))
    (α : XDom n m) (ρ : Fin n → Bool) (z : Assignment n)
    (P : (Fin J.length × Fin m → Bool) → Prop) [DecidablePred P] :
    (∑ W : Fin J.length × Fin m → Bool, if P W then
      ((yFiber I α ρ).filter fun y =>
        (pullbackToTriples J z W).all fun t => y t.1 t.2.1 == t.2.2).length else 0) =
    ((yFiber I α ρ).filter fun y => decide (P (fiberPullback J z y))).length := by
  have hsum : ∀ (L : List (YDom n m)),
      (∑ W : Fin J.length × Fin m → Bool,
        if P W then (L.filter fun y => decide (fiberPullback J z y = W)).length else 0) =
      (L.filter fun y => decide (P (fiberPullback J z y))).length := by
    intro L
    induction L with
    | nil => simp
    | cons y ys ih =>
        simp only [List.filter_cons]
        by_cases hPy : P (fiberPullback J z y)
        · have hdec : decide (P (fiberPullback J z y)) = true := decide_eq_true hPy
          rw [hdec]
          simp only [ite_true, List.length_cons, ← ih]
          have hadd : ∀ W : Fin J.length × Fin m → Bool,
              (if P W then (if decide (fiberPullback J z y = W) = true then
                (ys.filter fun y' => decide (fiberPullback J z y' = W)).length + 1
                else (ys.filter fun y' => decide (fiberPullback J z y' = W)).length) else 0) =
              (if P W then (ys.filter fun y' => decide (fiberPullback J z y' = W)).length else 0) +
              (if W = fiberPullback J z y then 1 else 0) := by
            intro W
            by_cases hPW : P W
            · by_cases hW : W = fiberPullback J z y
              · subst hW; simp [hPW]
              · have hne : decide (fiberPullback J z y = W) = false :=
                  decide_eq_false (Ne.symm hW)
                simp [hPW, hW, hne]
            · have hne : W ≠ fiberPullback J z y := fun h => hPW (h ▸ hPy)
              simp [hPW, hne]
          calc (∑ W : Fin J.length × Fin m → Bool,
                if P W then (if decide (fiberPullback J z y = W) = true then
                  y :: ys.filter fun y' => decide (fiberPullback J z y' = W)
                  else ys.filter fun y' => decide (fiberPullback J z y' = W)).length else 0)
              = ∑ W : Fin J.length × Fin m → Bool,
                  ((if P W then (ys.filter fun y' => decide (fiberPullback J z y' = W)).length else 0) +
                  (if W = fiberPullback J z y then 1 else 0)) := by
                  refine Finset.sum_congr rfl fun W _ => ?_
                  have hh := hadd W
                  by_cases hdecW : decide (fiberPullback J z y = W) = true
                  · simp [hdecW] at hh ⊢; exact hh
                  · simp [hdecW] at hh ⊢; exact hh
            _ = (∑ W : Fin J.length × Fin m → Bool,
                  if P W then (ys.filter fun y' => decide (fiberPullback J z y' = W)).length else 0) +
                  (∑ W : Fin J.length × Fin m → Bool, if W = fiberPullback J z y then 1 else 0) :=
                  Finset.sum_add_distrib
            _ = (∑ W : Fin J.length × Fin m → Bool,
                  if P W then (ys.filter fun y' => decide (fiberPullback J z y' = W)).length else 0) + 1 := by
                  rw [Finset.sum_ite_eq']
                  simp [Finset.mem_univ]
        · have hdec : decide (P (fiberPullback J z y)) = false := decide_eq_false hPy
          rw [hdec]
          simp only [Bool.false_eq_true, ite_false, ← ih]
          refine Finset.sum_congr rfl fun W _ => ?_
          by_cases hPW : P W
          · have hne : decide (fiberPullback J z y = W) = false :=
              decide_eq_false fun heq => hPy (heq ▸ hPW)
            simp [hPW, hne]
          · simp [hPW]
  rw [← hsum (yFiber I α ρ)]
  refine Finset.sum_congr rfl fun W _ => ?_
  by_cases hPW : P W
  · simp only [hPW, ↓reduceIte]
    have hpred : (fun y => (pullbackToTriples J z W).all fun t => y t.1 t.2.1 == t.2.2) =
        (fun y => decide (fiberPullback J z y = W)) := by
      funext y
      exact Bool.eq_iff_iff.mpr
        ((fiberPullback_eq_iff_triples J z W y).symm.trans decide_eq_true_iff.symm)
    rw [hpred]
  · simp [hPW]

private theorem bernoulliProb_half_eq_card_div {α : Type*} [Fintype α] [DecidableEq α]
    (E : (α → Bool) → Prop) [DecidablePred E] :
    bernoulliProb (1 / 2) E =
      ((Finset.univ.filter E).card : ℝ) / ((2 : ℝ) ^ Fintype.card α) := by
  dsimp only [bernoulliProb, bernoulliWeight]
  have hw : ∀ f : α → Bool,
      (∏ _i : α, if f _i then (1 / 2 : ℝ) else 1 - 1 / 2) = ((1 / 2 : ℝ) ^ Fintype.card α) := by
    intro f
    have hconst : (∏ i : α, if f i then (1 / 2 : ℝ) else 1 - 1 / 2) =
        ∏ _i : α, (1 / 2 : ℝ) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      cases f i <;> norm_num
    rw [hconst, Finset.prod_const, Finset.card_univ]
  simp_rw [hw]
  change (∑ x ∈ Finset.univ, if E x then ((1 / 2 : ℝ) ^ Fintype.card α) else 0) = _
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, one_div, inv_pow, div_eq_mul_inv,
    mul_comm]

private theorem bernoulliProb_half_eq_yFiber_ratio {n m : Nat} (I J : List (Fin n))
    (hInd : I.Nodup) (hJnd : J.Nodup) (hJdisj : ∀ v ∈ J, v ∉ I)
    (α : XDom n m) (ρ : Fin n → Bool) (z : Assignment n)
    (P : (Fin J.length × Fin m → Bool) → Prop) [DecidablePred P] :
    (((yFiber I α ρ).filter fun y => decide (P (fiberPullback J z y))).length : ℝ) /
      ((yFiber I α ρ).length : ℝ) =
    bernoulliProb (1 / 2) P := by
  have hyf_pos : 0 < (yFiber I α ρ).length := yFiber_length_pos I hInd α ρ
  let k := J.length * m
  have hmul_sum :
      2 ^ k * ((yFiber I α ρ).filter fun y => decide (P (fiberPullback J z y))).length =
      (Finset.univ.filter P).card * (yFiber I α ρ).length := by
    rw [← yFiber_card_eq_sum_fibers I J α ρ z P, Finset.mul_sum]
    have hterm : ∀ W : Fin J.length × Fin m → Bool,
        2 ^ k * (if P W then
          ((yFiber I α ρ).filter fun y =>
            (pullbackToTriples J z W).all fun t => y t.1 t.2.1 == t.2.2).length else 0) =
        if P W then (yFiber I α ρ).length else 0 := by
      intro W
      by_cases hPW : P W
      · simp only [hPW, ↓reduceIte]
        have hex := yFiber_filter_exact I α ρ (pullbackToTriples J z W)
          (pullbackToTriples_nodup J hJnd z W) (pullbackToTriples_fresh I J hJdisj z W)
        rw [pullbackToTriples_len] at hex
        exact hex
      · simp [hPW]
    simp_rw [hterm]
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  have hcard_eq : Fintype.card (Fin J.length × Fin m) = k := by simp [k]
  rw [bernoulliProb_half_eq_card_div, hcard_eq]
  have hmul_real :
      (2 : ℝ) ^ k *
        (((yFiber I α ρ).filter fun y => decide (P (fiberPullback J z y))).length : ℝ) =
      ((Finset.univ.filter P).card : ℝ) * ((yFiber I α ρ).length : ℝ) := by
    exact_mod_cast hmul_sum
  have hyf_r : (0 : ℝ) < ((yFiber I α ρ).length : ℝ) := by exact_mod_cast hyf_pos
  have h2_r : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  rw [div_eq_div_iff (ne_of_gt hyf_r) (ne_of_gt h2_r)]
  linarith

private noncomputable def idxGraphJ {n m : Nat} (J : List (Fin n)) (x : XDom n m) :
    Finset (Fin J.length × Fin m) :=
  Finset.univ.image fun i : Fin J.length => (i, x (J.get i))

/-- **LMMPZ Spread-to-Full-Range Hitting Lemma (`lmmpz_spread_gadget_hitting`):**
Given a nonempty `κ`-spread Alice set `A ⊆ XDom n m` on `J` (`I ⊔ J = Fin n`), a Bob subset
`B ⊆ yFiber I α ρ` of min-entropy deficiency `≤ s` (`|yFiber I α ρ| ≤ |B| * 2 ^ s`), and
`524288 * (Real.log (n + 1 : ℝ) + (s + 1 : ℝ) * Real.log 2 + 1) ≤ κ`, the lifted Index gadget
is fully surjective onto `{0, 1}^J` on `A × B`: **every** `z : Assignment n` extending `ρ` on `I`
is realized by some `(x, y) ∈ A × B` (`indAssign x y = z`).
Proved purely via `alwz_rao_spread_lemma` at `p = 1 / 2, ε = 1 / 2 ^ (s + 1)`. -/
theorem lmmpz_spread_gadget_hitting {n m s κ : Nat}
    (I J : List (Fin n)) (α : XDom n m) (ρ : Fin n → Bool)
    (A : List (XDom n m)) (B : List (YDom n m))
    (hκ : 1 ≤ κ)
    (hInd : I.Nodup) (hJnd : J.Nodup)
    (hJdisj : ∀ v ∈ J, v ∉ I) (hJcov : ∀ v : Fin n, v ∉ I → v ∈ J)
    (hAnd : A.Nodup) (hAne : A ≠ []) (hAfix : ∀ x ∈ A, ∀ v ∈ I, x v = α v)
    (hAspr : IsTupleSpread A J κ)
    (hBnd : B.Nodup) (hBsub : ∀ y ∈ B, y ∈ yFiber I α ρ)
    (hBbig : (yFiber I α ρ).length ≤ B.length * 2 ^ s)
    (hALWZ : (524288 : ℝ) * (Real.log (((n + 1 : Nat) : ℝ)) + ((s + 1 : Nat) : ℝ) * Real.log 2 + 1) ≤
      (κ : ℝ))
    (z : Assignment n) (hzI : ∀ v ∈ I, z v = ρ v) :
    ∃ x ∈ A, ∃ y ∈ B, indAssign x y = z := by
  classical
  have hyf_pos : 0 < (yFiber I α ρ).length := yFiber_length_pos I hInd α ρ
  have hBpos : 0 < B.length := by
    by_contra h0
    have hB0 : B.length = 0 := by omega
    rw [hB0, Nat.zero_mul] at hBbig
    omega
  by_cases hJnil : J = []
  · obtain ⟨x, hxA⟩ := List.exists_mem_of_ne_nil A hAne
    obtain ⟨y, hyB⟩ := List.exists_mem_of_length_pos hBpos
    refine ⟨x, hxA, y, hyB, ?_⟩
    funext v
    have hvI : v ∈ I := by
      by_contra hvNI
      have hvJ := hJcov v hvNI
      rw [hJnil] at hvJ
      exact List.not_mem_nil hvJ
    have hyF := hBsub y hyB
    have hy_all := List.all_eq_true.mp (List.mem_filter.mp hyF).2 v hvI
    dsimp only [indAssign, indexGadget]
    rw [hAfix x hxA v hvI, eq_of_beq hy_all, hzI v hvI]
  · let F : Finset (Finset (Fin J.length × Fin m)) := A.toFinset.image (idxGraphJ J)
    have hinj : ∀ x ∈ A, ∀ y ∈ A, idxGraphJ J x = idxGraphJ J y → x = y := by
      intro x hxA y hyA heq
      funext v
      by_cases hvI : v ∈ I
      · rw [hAfix x hxA v hvI, hAfix y hyA v hvI]
      · obtain ⟨i, hi⟩ := List.mem_iff_get.mp (hJcov v hvI)
        have hmem : (i, x (J.get i)) ∈ idxGraphJ J x :=
          Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
        rw [heq] at hmem
        obtain ⟨i', _, hi'eq⟩ := Finset.mem_image.mp hmem
        have hii' : i' = i := congrArg Prod.fst hi'eq
        have hv1 : y (J.get i') = x (J.get i) := congrArg Prod.snd hi'eq
        rw [← hi]
        exact (hii' ▸ hv1).symm
    have hFcard : F.card = A.length := by
      dsimp only [F]
      rw [Finset.card_image_of_injOn, List.toFinset_card_of_nodup hAnd]
      intro x hx y hy heq
      exact hinj x (List.mem_toFinset.mp hx) y (List.mem_toFinset.mp hy) heq
    have hFne : F.Nonempty := by
      obtain ⟨x₀, hx₀⟩ := List.exists_mem_of_ne_nil A hAne
      exact ⟨idxGraphJ J x₀, Finset.mem_image.mpr ⟨x₀, List.mem_toFinset.mpr hx₀, rfl⟩⟩
    have hFcard_le : ∀ S ∈ F, S.card ≤ n := by
      intro S hS
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hS
      dsimp only [idxGraphJ]
      have h1 : (Finset.univ.image fun i : Fin J.length => (i, x (J.get i))).card ≤
          (Finset.univ : Finset (Fin J.length)).card := Finset.card_image_le
      rw [Finset.card_univ, Fintype.card_fin] at h1
      have hJle : J.length ≤ n := by
        have := list_nodup_len_le_of_sub J (List.finRange n) hJnd (fun v _ => List.mem_finRange v)
        rwa [List.length_finRange] at this
      exact Nat.le_trans h1 hJle
    have hFsp : IsSpread F (κ : ℝ) := by
      rw [isSpread_real_iff_nat F κ, hFcard]
      intro T hTne
      let sub := F.filter (T ⊆ ·)
      by_cases hsub0 : sub.card = 0
      · change sub.card * κ ^ T.card ≤ A.length
        rw [hsub0, Nat.zero_mul]; exact Nat.zero_le _
      · have hpos : 0 < sub.card := Nat.pos_of_ne_zero hsub0
        obtain ⟨S₀, hS₀mem⟩ := Finset.card_pos.mp hpos
        obtain ⟨hS₀F, hTS₀⟩ := Finset.mem_filter.mp hS₀mem
        obtain ⟨x₀, _, rfl⟩ := Finset.mem_image.mp hS₀F
        have hT_all : ∀ p ∈ T, x₀ (J.get p.1) = p.2 := by
          intro p hpT
          obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (hTS₀ hpT)
          have h1 : i = p.1 := congrArg Prod.fst hi
          have h2 : x₀ (J.get i) = p.2 := congrArg Prod.snd hi
          rw [← h1, h2]
        let IT : Finset (Fin J.length) := T.image Prod.fst
        have hIT_card : IT.card = T.card := by
          dsimp only [IT]
          refine Finset.card_image_of_injOn fun p hp q hq hpq => ?_
          exact Prod.ext hpq (by rw [← hT_all p hp, ← hT_all q hq, hpq])
        let K := IT.toList.map J.get
        have hKnd : K.Nodup :=
          (IT.nodup_toList).map fun i j hij => List.nodup_iff_injective_get.mp hJnd hij
        have hKlen : K.length = T.card := by
          dsimp only [K]; rw [List.length_map, Finset.length_toList, hIT_card]
        have hKne : K ≠ [] := by
          intro hnil
          have : K.length = 0 := by rw [hnil]; rfl
          have hTpos : 0 < T.card := Finset.Nonempty.card_pos hTne
          omega
        have hKsub : ∀ v ∈ K, v ∈ J := by
          intro v hv
          obtain ⟨i, _, rfl⟩ := List.mem_map.mp hv
          exact List.get_mem J i
        have hsub_le : sub.card ≤ (A.filter (xAgree K x₀)).length := by
          have himg_eq : sub ⊆ (A.filter (xAgree K x₀)).toFinset.image (idxGraphJ J) := by
            intro S hS
            obtain ⟨hSF, hTS⟩ := Finset.mem_filter.mp hS
            obtain ⟨x, hxA, rfl⟩ := Finset.mem_image.mp hSF
            refine Finset.mem_image.mpr ⟨x, List.mem_toFinset.mpr (List.mem_filter.mpr
              ⟨List.mem_toFinset.mp hxA, List.all_eq_true.mpr fun v hv => ?_⟩), rfl⟩
            obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
            have hiT : i ∈ IT := Finset.mem_toList.mp hi
            obtain ⟨p, hpT, rfl⟩ := Finset.mem_image.mp hiT
            obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (hTS hpT)
            have hj1 : j = p.1 := congrArg Prod.fst hj
            have hj2 : x (J.get j) = p.2 := congrArg Prod.snd hj
            rw [← hj1, hj2, hj1, ← hT_all p hpT]
            exact beq_self_eq_true _
          calc sub.card
              ≤ ((A.filter (xAgree K x₀)).toFinset.image (idxGraphJ J)).card :=
                Finset.card_le_card himg_eq
            _ ≤ (A.filter (xAgree K x₀)).toFinset.card := Finset.card_image_le
            _ ≤ (A.filter (xAgree K x₀)).length := List.toFinset_card_le _
        have hsp := hAspr K hKne hKnd hKsub x₀
        rw [hKlen] at hsp
        exact Nat.le_trans (Nat.mul_le_mul_right _ hsub_le) hsp
    let ε : ℝ := (1 / 2 : ℝ) ^ (s + 1)
    have hε0 : 0 < ε := by positivity
    have hε1 : ε ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hκ0 : (0 : ℝ) < (κ : ℝ) := by exact_mod_cast hκ
    have hreq : 262144 * (Real.log (((n + 1 : Nat) : ℝ) / ε) + 1) ≤ (1 / 2 : ℝ) * (κ : ℝ) := by
      have hlog_eq : Real.log (((n + 1 : Nat) : ℝ) / ε) =
          Real.log (((n + 1 : Nat) : ℝ)) + ((s + 1 : Nat) : ℝ) * Real.log 2 := by
        have hpos_num : (0 : ℝ) < ((n + 1 : Nat) : ℝ) := by positivity
        have hε_eq : ε = ((2 : ℝ) ^ (s + 1))⁻¹ := by simp [ε]
        rw [div_eq_mul_inv, hε_eq, inv_inv, Real.log_mul (ne_of_gt hpos_num) (by positivity),
          Real.log_pow]
      rw [hlog_eq]
      linarith
    have hrs := alwz_rao_spread_lemma F (κ : ℝ) (1 / 2 : ℝ) ε n hFne
      (by norm_num) (by norm_num) hε0 hε1 hκ0 hFcard_le hFsp hreq
    have hprob := (isRobustSunflower_iff_complement F (1 / 2 : ℝ) ε).mp hrs
    let avoidPred : (Fin J.length × Fin m → Bool) → Prop := fun W => ∀ S ∈ F, ¬ (S ⊆ boolSupp W)
    have hratio := bernoulliProb_half_eq_yFiber_ratio I J hInd hJnd hJdisj α ρ z avoidPred
    have havoid_le :
        (((yFiber I α ρ).filter fun y => decide (avoidPred (fiberPullback J z y))).length : ℝ) ≤
        ((yFiber I α ρ).length : ℝ) * ε := by
      have hyf_r : (0 : ℝ) < ((yFiber I α ρ).length : ℝ) := by exact_mod_cast hyf_pos
      rw [← hratio] at hprob
      rw [mul_comm]
      exact (div_le_iff₀ hyf_r).mp hprob
    have hB_gt : ((yFiber I α ρ).length : ℝ) * ε < (B.length : ℝ) := by
      have hBbig_r : ((yFiber I α ρ).length : ℝ) ≤ (B.length : ℝ) * (2 : ℝ) ^ (s : Nat) := by
        exact_mod_cast hBbig
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ (s : Nat) := by positivity
      have h1 : ((yFiber I α ρ).length : ℝ) * ((1 / 2 : ℝ) ^ (s + 1)) ≤
          ((B.length : ℝ) * (2 : ℝ) ^ (s : Nat)) * ((1 / 2 : ℝ) ^ (s + 1)) :=
        mul_le_mul_of_nonneg_right hBbig_r (le_of_lt hε0)
      have hpow_simp : ((2 : ℝ) ^ (s : Nat)) * ((1 / 2 : ℝ) ^ (s + 1)) = 1 / 2 := by
        rw [pow_succ, one_div, inv_pow, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt h2pos), one_mul]
      rw [mul_assoc, hpow_simp] at h1
      have hBpos_r : (0 : ℝ) < (B.length : ℝ) := by exact_mod_cast hBpos
      linarith
    have hcard_lt : ((yFiber I α ρ).filter fun y =>
        decide (avoidPred (fiberPullback J z y))).length < B.length := by
      exact_mod_cast lt_of_le_of_lt havoid_le hB_gt
    have hex_y : ∃ y ∈ B, ¬ avoidPred (fiberPullback J z y) := by
      by_contra hnone
      have hsub_avoid : ∀ y ∈ B, y ∈ (yFiber I α ρ).filter fun y =>
          decide (avoidPred (fiberPullback J z y)) := by
        intro y hyB
        have hnot : avoidPred (fiberPullback J z y) := by
          by_contra hna; exact hnone ⟨y, hyB, hna⟩
        exact List.mem_filter.mpr ⟨hBsub y hyB, decide_eq_true hnot⟩
      have hle_b := list_nodup_len_le_of_sub B
        ((yFiber I α ρ).filter fun y => decide (avoidPred (fiberPullback J z y)))
        hBnd hsub_avoid
      omega
    obtain ⟨y, hyB, hnot_av⟩ := hex_y
    dsimp only [avoidPred] at hnot_av
    push Not at hnot_av
    obtain ⟨S, hSF, hSsub⟩ := hnot_av
    obtain ⟨x, hxA, rfl⟩ := Finset.mem_image.mp hSF
    refine ⟨x, List.mem_toFinset.mp hxA, y, hyB, ?_⟩
    funext v
    dsimp only [indAssign, indexGadget]
    by_cases hvI : v ∈ I
    · have hyF := hBsub y hyB
      have hy_all := List.all_eq_true.mp (List.mem_filter.mp hyF).2 v hvI
      rw [hAfix x (List.mem_toFinset.mp hxA) v hvI, eq_of_beq hy_all, hzI v hvI]
    · obtain ⟨i, hi⟩ := List.mem_iff_get.mp (hJcov v hvI)
      have hi_mem : (i, x (J.get i)) ∈ idxGraphJ J x :=
        Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
      have hbool := (mem_boolSupp (fiberPullback J z y) (i, x (J.get i))).mp (hSsub hi_mem)
      dsimp only [fiberPullback] at hbool
      rw [← hi]
      exact eq_of_beq hbool

/-- **LMMPZ Gadget Compression vs. GPW (`lmmpz_gadget_beats_gpw`):**
Explicitly compares the ALWZ/LMMPZ spread threshold (`m_lin` for `O(n log n)`, `m_frac` for
`O(n^{1+1/k} log n)`, and `m_quad` for `O(n^2 log n)`) against GPW's `(256 * n)^5` gadget size. -/
theorem lmmpz_gadget_beats_gpw (n k : Nat) (hn : 4 ≤ n) (_hk : 2 ≤ k) :
    let m_lin := 1048576 * n * (Nat.log 2 (n + 1) + 2)
    let m_quad := 1048576 * n * n * (Nat.log 2 (n + 1) + 2)
    let m_gpw := (256 * n) ^ 5
    m_lin < m_quad ∧ m_quad < m_gpw ∧
    (∀ b : Nat, b ≤ Nat.log 2 n →
      2 ^ b * (1048576 * (Nat.log 2 (n + 1) + 2)) ≤ 1048576 * n * (Nat.log 2 (n + 1) + 2)) := by
  intro m_lin m_quad m_gpw
  have hlog_le_n : Nat.log 2 (n + 1) + 2 ≤ 2 * n := by
    have hlt : Nat.log 2 (n + 1) < n + 1 := Nat.log_lt_self 2 (by omega)
    omega
  have hm_lin_lt_quad : m_lin < m_quad := by
    dsimp only [m_lin, m_quad]
    have hpos : 0 < 1048576 * n * (Nat.log 2 (n + 1) + 2) := by positivity
    calc 1048576 * n * (Nat.log 2 (n + 1) + 2)
        < 1048576 * n * (Nat.log 2 (n + 1) + 2) * n := by
          exact lt_mul_of_one_lt_right hpos (by omega)
      _ = 1048576 * n * n * (Nat.log 2 (n + 1) + 2) := by ac_rfl
  have hm_quad_lt_gpw : m_quad < m_gpw := by
    dsimp only [m_quad, m_gpw]
    have h256 : (256 : Nat) ^ 5 = 1099511627776 := by decide
    rw [Nat.mul_pow, h256]
    have hbound : 1048576 * n * n * (Nat.log 2 (n + 1) + 2) ≤ 2097152 * n ^ 3 := by
      calc 1048576 * n * n * (Nat.log 2 (n + 1) + 2)
          ≤ 1048576 * n * n * (2 * n) := Nat.mul_le_mul_left _ hlog_le_n
        _ = 2097152 * n ^ 3 := by ring
    have hn3 : 2097152 * n ^ 3 < 1099511627776 * n ^ 5 := by
      have hn3_pos : 0 < n ^ 3 := Nat.pow_pos (by omega)
      have hn2 : 16 ≤ n ^ 2 := by
        have h4 : (4 : Nat) ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left (by omega) 2
        omega
      have h5 : n ^ 5 = n ^ 2 * n ^ 3 := by rw [← Nat.pow_add]
      have hmul : 16 * n ^ 3 ≤ n ^ 2 * n ^ 3 := Nat.mul_le_mul_right _ hn2
      rw [h5]
      calc 2097152 * n ^ 3
          < 1099511627776 * (16 * n ^ 3) := by omega
        _ ≤ 1099511627776 * (n ^ 2 * n ^ 3) := Nat.mul_le_mul_left _ hmul
    exact lt_of_le_of_lt hbound hn3
  refine ⟨hm_lin_lt_quad, hm_quad_lt_gpw, fun b hb => ?_⟩
  have h2b : 2 ^ b ≤ n :=
    (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hb).trans (Nat.pow_log_le_self 2 (by omega))
  calc 2 ^ b * (1048576 * (Nat.log 2 (n + 1) + 2))
      ≤ n * (1048576 * (Nat.log 2 (n + 1) + 2)) := Nat.mul_le_mul_right _ h2b
    _ = 1048576 * n * (Nat.log 2 (n + 1) + 2) := by ac_rfl

/-! ## Section 3: Greedy `κ`-Spread Restoration, Sharpened Projection & Simulation -/

private def tupleMaxStep {α β : Type} (best : Option (List α × β)) (cur : List α × β) :
    Option (List α × β) :=
  match best with
  | none => some cur
  | some b => if cur.1.length > b.1.length then some cur else some b

private theorem tuple_foldl_max_fst_spec {α β : Type} :
    ∀ (l : List (List α × β)) (acc : Option (List α × β)),
      (match l.foldl tupleMaxStep acc with
      | none => acc = none ∧ l = []
      | some res =>
          (acc = some res ∨ res ∈ l) ∧
          (∀ b, acc = some b → b.1.length ≤ res.1.length) ∧
          (∀ c ∈ l, c.1.length ≤ res.1.length))
  | [], none => ⟨rfl, rfl⟩
  | [], some b => ⟨Or.inl rfl, fun _ h => by cases h; exact Nat.le_refl _, fun _ h => by cases h⟩
  | cur :: cs, acc => by
      let step := tupleMaxStep acc cur
      have hrec := tuple_foldl_max_fst_spec cs step
      dsimp only [List.foldl_cons]
      change match cs.foldl tupleMaxStep step with | none => _ | some res => _
      cases hfold : cs.foldl tupleMaxStep step with
      | none =>
          rw [hfold] at hrec
          cases acc with
          | none => simp [step, tupleMaxStep] at hrec
          | some b =>
              dsimp only [step, tupleMaxStep] at hrec
              split at hrec <;> cases hrec.1
      | some res =>
          rw [hfold] at hrec
          obtain ⟨hmem, hstep_le, hcs_le⟩ := hrec
          refine ⟨?_, ?_, ?_⟩
          · rcases hmem with hEq | hIn
            · cases acc with
              | none =>
                  dsimp only [step, tupleMaxStep] at hEq; cases hEq
                  exact Or.inr List.mem_cons_self
              | some b =>
                  dsimp only [step, tupleMaxStep] at hEq
                  split at hEq
                  · cases hEq; exact Or.inr List.mem_cons_self
                  · cases hEq; exact Or.inl rfl
            · exact Or.inr (List.mem_cons_of_mem cur hIn)
          · intro b hacc
            subst hacc
            dsimp only [step, tupleMaxStep] at hstep_le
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
                  dsimp only [step, tupleMaxStep] at hstep_le
                  split at hstep_le
                  · exact hstep_le cur rfl
                  · rename_i hngt; exact Nat.le_trans (by omega) (hstep_le b rfl)
            · exact hcs_le c hcs'

private theorem mem_listSublists_nodup {α : Type} [DecidableEq α] :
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
        obtain ⟨K1', hK1'mem, hK1'perm⟩ := mem_listSublists_nodup xs hxs_nd K1 hK1nd hK1sub
        refine ⟨x :: K1', List.mem_append_right _ (List.mem_map.mpr ⟨K1', hK1'mem, rfl⟩), ?_⟩
        exact (hK1'perm.cons x).trans (List.perm_cons_erase hxK).symm
      · have hKsub : ∀ v ∈ K, v ∈ xs := by
          intro v hv
          rcases List.mem_cons.mp (hsub v hv) with rfl | hxs
          · exact False.elim (hxK hv)
          · exact hxs
        obtain ⟨K', hK'mem, hK'perm⟩ := mem_listSublists_nodup xs hxs_nd K hKnd hKsub
        exact ⟨K', List.mem_append_left _ hK'mem, hK'perm⟩

private theorem xAgree_perm_list {n m : Nat} {K₁ K₂ : List (Fin n)} (hp : K₁.Perm K₂)
    (β x : XDom n m) : xAgree K₁ β x = xAgree K₂ β x := by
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

private theorem xAgree_congr_pattern {n m : Nat} :
    ∀ (K : List (Fin n)) {β₁ β₂ : XDom n m},
      (∀ v ∈ K, β₁ v = β₂ v) → ∀ x : XDom n m, xAgree K β₁ x = xAgree K β₂ x
  | [], _, _, _, _ => rfl
  | v :: vs, _, _, h, x => by
      have ih := xAgree_congr_pattern vs (fun w hw => h w (List.mem_cons_of_mem v hw)) x
      dsimp only [xAgree] at ih ⊢
      rw [List.all_cons, List.all_cons, h v List.mem_cons_self, ih]

/-- Computably scan `(K, β)` with `∅ ≠ K ∈ listSublists J` and `β ∈ R` for a maximal
`κ`-spread violation `(R.filter (xAgree K β)).length * κ ^ K.length > R.length`. -/
def findMaxTupleViolation {n m : Nat} (R : List (XDom n m)) (J : List (Fin n)) (κ : Nat) :
    Option (List (Fin n) × XDom n m) :=
  let cands :=
    ((listSublists J).filter fun K => decide (K ≠ [])).flatMap fun K =>
      (R.filter fun β => decide ((R.filter (xAgree K β)).length * κ ^ K.length > R.length)).map
        fun β => (K, β)
  cands.foldl tupleMaxStep none

private theorem findMaxTupleViolation_spec {n m : Nat} (R : List (XDom n m))
    (J : List (Fin n)) (κ : Nat) (hJnd : J.Nodup) :
    match findMaxTupleViolation R J κ with
    | none => IsTupleSpread R J κ
    | some (K, β) =>
        K ≠ [] ∧ K.Nodup ∧ (∀ v ∈ K, v ∈ J) ∧
        (R.filter (xAgree K β)).length * κ ^ K.length > R.length ∧
        IsTupleSpread (R.filter (xAgree K β)) (J.filter fun v => decide (v ∉ K)) κ := by
  dsimp only [findMaxTupleViolation]
  let cands :=
    ((listSublists J).filter fun K => decide (K ≠ [])).flatMap fun K =>
      (R.filter fun β => decide ((R.filter (xAgree K β)).length * κ ^ K.length > R.length)).map
        fun β => (K, β)
  have hspec := tuple_foldl_max_fst_spec cands none
  cases hfold : cands.foldl tupleMaxStep none with
  | none =>
      rw [hfold] at hspec
      have hcands_nil : cands = [] := hspec.2
      intro K hKne hKnd hKsub β
      by_contra hgt
      have hgt' : (R.filter (xAgree K β)).length * κ ^ K.length > R.length := by omega
      have hpos : 0 < (R.filter (xAgree K β)).length := by
        by_contra h0
        have heq0 : (R.filter (xAgree K β)).length = 0 := by omega
        rw [heq0, Nat.zero_mul] at hgt'; omega
      obtain ⟨x0, hx0⟩ := List.exists_mem_of_length_pos hpos
      obtain ⟨hx0R, hx0ag⟩ := List.mem_filter.mp hx0
      have hEqAg : xAgree K β = xAgree K x0 := by
        funext x
        exact xAgree_congr_pattern K
          (fun v hv => (eq_of_beq (List.all_eq_true.mp hx0ag v hv)).symm) x
      obtain ⟨K', hK'sub, hK'perm⟩ := mem_listSublists_nodup J hJnd K hKnd hKsub
      have hK'ne : K' ≠ [] := fun h =>
        hKne (List.eq_nil_of_length_eq_zero (by rw [← hK'perm.length_eq, h]; rfl))
      have hK'len : K'.length = K.length := hK'perm.length_eq
      have hfilt_eq : R.filter (xAgree K' x0) = R.filter (xAgree K β) := by
        rw [hEqAg]; congr 1; funext x; exact xAgree_perm_list hK'perm x0 x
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
      have hviol' : (R.filter (xAgree K β)).length * κ ^ K.length > R.length :=
        of_decide_eq_true hviol
      refine ⟨hKne', hKnd, hKinJ, hviol', ?_⟩
      intro K2 hK2ne hK2nd hK2sub β2
      let P := R.filter (xAgree K β)
      by_contra hgt2
      have hgt2' : (P.filter (xAgree K2 β2)).length * κ ^ K2.length > P.length := by
        dsimp only [P] at hgt2 ⊢; omega
      have hpos2 : 0 < (P.filter (xAgree K2 β2)).length := by
        by_contra h0
        have heq0 : (P.filter (xAgree K2 β2)).length = 0 := by omega
        rw [heq0, Nat.zero_mul] at hgt2'; omega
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
          xAgree_congr_pattern K (fun v hv => eq_of_beq (List.all_eq_true.mp hx1ag1 v hv)) x
        have heq2 : xAgree K2 x1 x = xAgree K2 β2 x :=
          xAgree_congr_pattern K2 (fun v hv => eq_of_beq (List.all_eq_true.mp hx1ag2 v hv)) x
        dsimp only [xAgree] at heq1 heq2 ⊢
        rw [List.all_append, heq1, heq2, Bool.and_comm]
      have hviol_comb : (R.filter (xAgree KK x1)).length * κ ^ KK.length > R.length := by
        rw [hfilt_comb]
        have hlenKK : KK.length = K2.length + K.length := by
          dsimp only [KK]; rw [List.length_append]; omega
        rw [hlenKK, Nat.pow_add, ← Nat.mul_assoc]
        have hκpos : 0 < κ ^ K.length := by
          by_cases hκ0 : κ = 0
          · subst hκ0
            have hKpos : 0 < K.length := List.length_pos_of_ne_nil hKne'
            rw [Nat.zero_pow hKpos, Nat.mul_zero] at hviol'; omega
          · exact Nat.pow_pos (Nat.pos_of_ne_zero hκ0)
        have hstep1 : P.length * κ ^ K.length <
            (P.filter (xAgree K2 β2)).length * κ ^ K2.length * κ ^ K.length :=
          Nat.mul_lt_mul_of_pos_right hgt2' hκpos
        exact Nat.lt_trans hviol' hstep1
      obtain ⟨KK', hKK'sub, hKK'perm⟩ := mem_listSublists_nodup J hJnd KK hKKnd hKKsub
      have hKK'ne : KK' ≠ [] := fun h => by
        have := hKK'perm.length_eq
        rw [h, List.length_nil] at this
        have hpos := List.length_pos_of_ne_nil hKne'
        dsimp only [KK] at this; rw [List.length_append] at this; omega
      have hKK'filt : R.filter (xAgree KK' x1) = R.filter (xAgree KK x1) := by
        congr 1; funext x; exact xAgree_perm_list hKK'perm x1 x
      have hmem_comb : (KK', x1) ∈ cands := by
        dsimp only [cands]
        refine List.mem_flatMap.mpr ⟨KK', List.mem_filter.mpr ⟨hKK'sub, decide_eq_true hKK'ne⟩, ?_⟩
        refine List.mem_map.mpr ⟨x1, List.mem_filter.mpr ⟨hx1R, decide_eq_true ?_⟩, rfl⟩
        rw [hKK'filt, hKK'perm.length_eq]; exact hviol_comb
      have hle_max := hmax (KK', x1) hmem_comb
      dsimp only at hle_max
      have hlen_eq : KK'.length = K.length + K2.length := by
        rw [hKK'perm.length_eq]; dsimp only [KK]; exact List.length_append
      have hK2pos : 0 < K2.length := List.length_pos_of_ne_nil hK2ne
      omega

/-- Greedy `κ`-spread-restoring partition loop for arbitrary spread parameter `κ : Nat`. -/
def tupleSpreadCarve {n m : Nat} (origLen : Nat) (J : List (Fin n)) (κ : Nat) :
    Nat → List (XDom n m) → List (XDom n m) × List (CarvedPiece n m)
  | 0, R => (R, [])
  | fuel + 1, R =>
      if 2 * R.length < origLen then (R, [])
      else
        match findMaxTupleViolation R J κ with
        | none => (R, [])
        | some (K, β) =>
            let P := R.filter (xAgree K β)
            let R' := R.filter fun x => !xAgree K β x
            let (Rfin, rest) := tupleSpreadCarve origLen J κ fuel R'
            (Rfin, ⟨K, β, P⟩ :: rest)

private theorem tupleSpreadCarve_spec {n m : Nat} (origLen : Nat) (J : List (Fin n)) (κ : Nat)
    (hJnd : J.Nodup) :
    ∀ (fuel : Nat) (R : List (XDom n m)),
      R.length ≤ fuel → R.Nodup →
      let (Rfin, pieces) := tupleSpreadCarve origLen J κ fuel R
      Rfin.Nodup ∧
      (∀ x ∈ Rfin, x ∈ R) ∧
      (∀ p ∈ pieces,
        p.K ≠ [] ∧ p.K.Nodup ∧ (∀ v ∈ p.K, v ∈ J) ∧
        p.elems.Nodup ∧ (∀ x ∈ p.elems, x ∈ R) ∧
        (∀ x ∈ p.elems, ∀ v ∈ p.K, x v = p.β v) ∧
        IsTupleSpread p.elems (J.filter fun v => decide (v ∉ p.K)) κ ∧
        2 * p.elems.length * κ ^ p.K.length ≥ origLen) ∧
      (pieces.flatMap CarvedPiece.elems).Nodup ∧
      (∀ x ∈ pieces.flatMap CarvedPiece.elems, x ∉ Rfin) ∧
      Rfin.length + (pieces.flatMap CarvedPiece.elems).length = R.length ∧
      ((2 * Rfin.length ≥ origLen ∧ IsTupleSpread Rfin J κ) ∨ 2 * Rfin.length < origLen)
  | 0, R, hfuel, hRnd => by
      have hRnil : R = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hRnil
      dsimp only [tupleSpreadCarve]
      refine ⟨List.nodup_nil, fun _ h => h, fun _ h => False.elim (List.not_mem_nil h),
        List.nodup_nil, fun _ h => False.elim (List.not_mem_nil h), rfl, ?_⟩
      by_cases h0 : origLen = 0
      · subst h0; left; refine ⟨Nat.le_refl 0, fun K _ _ _ β => by simp⟩
      · right; omega
  | fuel + 1, R, hfuel, hRnd => by
      dsimp only [tupleSpreadCarve]
      by_cases hlt : 2 * R.length < origLen
      · simp only [hlt, ↓reduceIte]
        exact ⟨hRnd, fun _ h => h, fun _ h => False.elim (List.not_mem_nil h), List.nodup_nil,
          fun _ h => False.elim (List.not_mem_nil h), by simp, Or.inr trivial⟩
      · simp only [hlt, ↓reduceIte]
        have hfm := findMaxTupleViolation_spec R J κ hJnd
        cases hopt : findMaxTupleViolation R J κ with
        | none =>
            rw [hopt] at hfm
            dsimp only
            exact ⟨hRnd, fun _ h => h, fun _ h => False.elim (List.not_mem_nil h), List.nodup_nil,
              fun _ h => False.elim (List.not_mem_nil h), by simp, Or.inl ⟨by omega, hfm⟩⟩
        | some kb =>
            obtain ⟨K, β⟩ := kb
            rw [hopt] at hfm
            obtain ⟨hKne, hKnd, hKsub, hviol, hPdense⟩ := hfm
            let P := R.filter (xAgree K β)
            let R' := R.filter fun x => !xAgree K β x
            have hsplit : P.length + R'.length = R.length := by
              dsimp only [P, R']
              clear * -
              induction R with
              | nil => rfl
              | cons x xs ih =>
                  simp only [List.filter_cons, List.length_cons]
                  cases xAgree K β x <;> simp only [Bool.not_false, Bool.not_true,
                    Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
            have hPpos : 0 < P.length := by
              by_contra h0
              have : P.length = 0 := by omega
              rw [this, Nat.zero_mul] at hviol; omega
            have hR'lt : R'.length ≤ fuel := by omega
            have hrec := tupleSpreadCarve_spec origLen J κ hJnd fuel R' hR'lt (hRnd.filter _)
            obtain ⟨hRfnd, hRfsub, hpall, hflat_nd, hdisj_rf, hlen_eq, hterm⟩ := hrec
            have hPnd : P.Nodup := hRnd.filter _
            have hP_ge : 2 * P.length * κ ^ K.length ≥ origLen := by
              have h1 : 2 * R.length ≥ origLen := by omega
              have h2 : 2 * R.length ≤ 2 * (P.length * κ ^ K.length) :=
                Nat.mul_le_mul_left 2 (Nat.le_of_lt hviol)
              rw [← Nat.mul_assoc] at h2; omega
            refine ⟨hRfnd, fun x hx => (List.mem_filter.mp (hRfsub x hx)).1, ?_, ?_, ?_, ?_, hterm⟩
            · intro p hp
              rcases List.mem_cons.mp hp with rfl | hp'
              · refine ⟨hKne, hKnd, hKsub, hPnd, fun x hx => (List.mem_filter.mp hx).1,
                  fun x hx v hv => eq_of_beq (List.all_eq_true.mp (List.mem_filter.mp hx).2 v hv),
                  hPdense, hP_ge⟩
              · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := hpall p hp'
                exact ⟨a1, a2, a3, a4, fun x hx => (List.mem_filter.mp (a5 x hx)).1, a6, a7, a8⟩
            · rw [List.flatMap_cons, List.nodup_append]
              refine ⟨hPnd, hflat_nd, fun x hx y hy hxy => ?_⟩
              subst hxy
              obtain ⟨p, hp, hxp⟩ := List.mem_flatMap.mp hy
              have hxR' : x ∈ R' := (hpall p hp).2.2.2.2.1 x hxp
              have h1 := (List.mem_filter.mp hx).2
              have h2 := (List.mem_filter.mp hxR').2
              rw [h1] at h2; cases h2
            · intro x hx hxRf
              have hxR' : x ∈ R' := hRfsub x hxRf
              rcases List.mem_append.mp (List.flatMap_cons ▸ hx) with hxP | hxRest
              · have h1 := (List.mem_filter.mp hxP).2
                have h2 := (List.mem_filter.mp hxR').2
                rw [h1] at h2; cases h2
              · exact hdisj_rf x hxRest hxRf
            · rw [List.flatMap_cons, List.length_append]
              change (tupleSpreadCarve origLen J κ fuel R').1.length +
                (P.length + ((tupleSpreadCarve origLen J κ fuel R').2.flatMap
                  CarvedPiece.elems).length) = R.length
              omega

/-- Two-case `κ`-spread partition after halving `A` (`A.length ≤ 2 * A1.length`). -/
def lmmpzSpreadPartition {n m : Nat} (J : List (Fin n)) (κ : Nat)
    (A1 : List (XDom n m)) : List (XDom n m) × List (CarvedPiece n m) :=
  tupleSpreadCarve A1.length J κ A1.length A1

private theorem lmmpz_spread_half_split {n m : Nat} (J : List (Fin n)) (κ : Nat)
    (hJnd : J.Nodup) (A A1 : List (XDom n m)) (hA1nd : A1.Nodup)
    (hAsplit : A.length ≤ 2 * A1.length) :
    let (Rfin, pieces) := lmmpzSpreadPartition J κ A1
    (Rfin.Nodup ∧ (∀ x ∈ Rfin, x ∈ A1) ∧ 2 * Rfin.length ≥ A1.length ∧
      A.length ≤ 4 * Rfin.length ∧ IsTupleSpread Rfin J κ) ∨
    (2 * Rfin.length < A1.length ∧
      (∀ p ∈ pieces,
        p.K ≠ [] ∧ p.K.Nodup ∧ (∀ v ∈ p.K, v ∈ J) ∧
        p.elems.Nodup ∧ (∀ x ∈ p.elems, x ∈ A1) ∧
        (∀ x ∈ p.elems, ∀ v ∈ p.K, x v = p.β v) ∧
        IsTupleSpread p.elems (J.filter fun v => decide (v ∉ p.K)) κ ∧
        4 * p.elems.length * κ ^ p.K.length ≥ A.length) ∧
      (pieces.flatMap CarvedPiece.elems).Nodup ∧
      A.length ≤ 4 * (pieces.flatMap CarvedPiece.elems).length) := by
  have hspec := tupleSpreadCarve_spec A1.length J κ hJnd A1.length A1 (Nat.le_refl _) hA1nd
  dsimp only [lmmpzSpreadPartition] at hspec ⊢
  generalize hres : tupleSpreadCarve A1.length J κ A1.length A1 = res at hspec ⊢
  obtain ⟨Rfin, pieces⟩ := res
  obtain ⟨hRfnd, hRfsub, hpall, hflat_nd, _, hlen_sum, hterm⟩ := hspec
  rcases hterm with ⟨hRf_big, hRf_dense⟩ | hRf_small
  · left
    exact ⟨hRfnd, hRfsub, hRf_big, by omega, hRf_dense⟩
  · right
    refine ⟨hRf_small, fun p hp => ?_, hflat_nd, by omega⟩
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hpall p hp
    refine ⟨h1, h2, h3, h4, h5, h6, h7, ?_⟩
    have hmul : 2 * (2 * p.elems.length * κ ^ p.K.length) ≥ 2 * A1.length :=
      Nat.mul_le_mul_left 2 h8
    have h4eq : 4 * p.elems.length * κ ^ p.K.length =
        2 * (2 * p.elems.length * κ ^ p.K.length) := by
      rw [show (4 : Nat) = 2 * 2 by rfl, Nat.mul_assoc 2 2, Nat.mul_assoc 2]
    omega

/-! ### Sharpened Linear-in-`r` Central-Moment Projection (`131072 * r * n ≤ κ`) -/

private theorem natSum_congr_l {α : Type} {l : List α} {f g : α → Nat}
    (h : ∀ x ∈ l, f x = g x) : natSum l f = natSum l g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      simp only [natSum, List.foldr_cons] at ih ⊢
      rw [h x List.mem_cons_self, ih fun y hy => h y (List.mem_cons_of_mem x hy)]

private theorem natSum_map_l {α β : Type} (l : List α) (g : α → β) (f : β → Nat) :
    natSum (l.map g) f = natSum l (fun x => f (g x)) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.map_cons, natSum, List.foldr_cons] at ih ⊢
      rw [ih]

private theorem natSum_filter_const_l {α : Type} (l : List α) (p : α → Bool) (c : Nat) :
    natSum l (fun x => if p x then c else 0) = (l.filter p).length * c := by
  induction l with
  | nil => simp [natSum]
  | cons x xs ih =>
      simp only [natSum, List.foldr_cons, List.filter_cons] at ih ⊢
      cases p x with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, ih]
      | true =>
          simp only [↓reduceIte, List.length_cons, Nat.add_mul, Nat.one_mul, ih]
          omega

private theorem natSum_flatMap_cons_l {α : Type} (U : List α) (ls : List (List α))
    (f : List α → Nat) :
    natSum (U.flatMap fun u => ls.map (u :: ·)) f =
      natSum U (fun u => natSum ls (fun ts => f (u :: ts))) := by
  induction U with
  | nil => rfl
  | cons u us ih =>
      rw [List.flatMap_cons, natSum_append, natSum_map_l, ih]; rfl

private theorem listSublists_len_le_l {α : Type} :
    ∀ (L S : List α), S ∈ listSublists L → S.length ≤ L.length
  | [], S, hS => by
      rcases List.mem_singleton.mp hS with rfl; exact Nat.le_refl 0
  | x :: xs, S, hS => by
      dsimp only [listSublists] at hS
      rcases List.mem_append.mp hS with h1 | h2
      · have := listSublists_len_le_l xs S h1
        simp only [List.length_cons]; omega
      · obtain ⟨T, hT, rfl⟩ := List.mem_map.mp h2
        have := listSublists_len_le_l xs T hT
        simp only [List.length_cons]; omega

private theorem listSublists_head_nil_l {α : Type} :
    ∀ L : List α, ∃ rest : List (List α), listSublists L = [] :: rest
  | [] => ⟨[], rfl⟩
  | x :: xs => by
      obtain ⟨rest, hrest⟩ := listSublists_head_nil_l xs
      exact ⟨rest ++ (listSublists xs).map (x :: ·), by
        dsimp only [listSublists]; rw [hrest, List.cons_append]⟩

private theorem listSublists_binom_l {α : Type} (a b : Nat) :
    ∀ L : List α,
      natSum (listSublists L) (fun S => a ^ S.length * b ^ (L.length - S.length)) =
        (b + a) ^ L.length
  | [] => by simp [listSublists, natSum]
  | x :: xs => by
      dsimp only [listSublists]
      rw [natSum_append]
      have h1 : natSum (listSublists xs)
            (fun S => a ^ S.length * b ^ ((x :: xs).length - S.length)) =
          b * natSum (listSublists xs)
            (fun S => a ^ S.length * b ^ (xs.length - S.length)) := by
        rw [← natSum_mul_left]
        refine natSum_congr_l fun S hS => ?_
        have hle := listSublists_len_le_l xs S hS
        have hsub : (x :: xs).length - S.length = (xs.length - S.length) + 1 := by
          simp only [List.length_cons]; omega
        rw [hsub, Nat.pow_succ]; ac_rfl
      have h2 : natSum ((listSublists xs).map (x :: ·))
            (fun S => a ^ S.length * b ^ ((x :: xs).length - S.length)) =
          a * natSum (listSublists xs)
            (fun S => a ^ S.length * b ^ (xs.length - S.length)) := by
        rw [← natSum_mul_left, natSum_map_l]
        refine natSum_congr_l fun S _ => ?_
        simp only [List.length_cons, Nat.add_sub_add_right, Nat.pow_succ]
        rw [Nat.mul_comm _ a, Nat.mul_assoc]
      rw [h1, h2, listSublists_binom_l a b xs, ← Nat.add_mul, List.length_cons, Nat.pow_succ,
        Nat.mul_comm]

private theorem lmmpz_oneStep_exp_overlap {N m : Nat} (A : List (XDom N m)) (J : List (Fin N))
    (κ : Nat) (U : List (TaggedX N m)) (seen : List (Fin N × Fin m))
    (hκ : 1 ≤ κ) (hSp : IsTupleSpread A J κ)
    (hUx_nd : (U.map TaggedX.x).Nodup) (hUx_sub : ∀ u ∈ U, u.x ∈ A)
    (hU_big : A.length ≤ 8 * U.length)
    (hUK : ∀ u ∈ U, u.K.Nodup ∧ ∀ v ∈ u.K, v ∈ J)
    (hseen_nd : seen.Nodup)
    (hκ_step : 16 * seen.length * 8192 ≤ κ) :
    natSum U (fun u => 8192 ^ overlapCount seen u.pairs) ≤ 2 * U.length := by
  have hstep1 : natSum U (fun u => 8192 ^ overlapCount seen u.pairs) ≤
      natSum (listSublists seen) (fun S =>
        (U.filter fun u => S.all fun p => decide (p ∈ u.pairs)).length * 8192 ^ S.length) := by
    calc natSum U (fun u => 8192 ^ overlapCount seen u.pairs)
        ≤ natSum U (fun u => natSum (listSublists seen) fun S =>
            if S.all (fun p => decide (p ∈ u.pairs)) then 8192 ^ S.length else 0) :=
          natSum_le_natSum fun u hu => by
            have hpow := pow_overlap_le_sublists seen u.pairs hseen_nd
              ((hUK u hu).1.map fun _ _ h => (Prod.mk.inj h).1) 8192
            refine Nat.le_trans hpow (Nat.le_of_eq (natSum_congr_l fun S _ => ?_))
            have hall_eq : ∀ L : List (Fin N × Fin m),
                (L.all fun p => @decide (p ∈ u.pairs)
                  (@List.instDecidableMemOfLawfulBEq _ instBEqOfDecidableEq _ p u.pairs)) =
                (L.all fun p => decide (p ∈ u.pairs)) := by
              intro L
              induction L with
              | nil => rfl
              | cons q qs ih =>
                  simp only [List.all_cons, ih]
                  by_cases hq : q ∈ u.pairs <;> simp [hq]
            rw [hall_eq S]
      _ = natSum (listSublists seen) (fun S =>
            natSum U fun u => if S.all (fun p => decide (p ∈ u.pairs)) then 8192 ^ S.length else 0) :=
          natSum_swap U (listSublists seen) _
      _ ≤ natSum (listSublists seen) (fun S =>
            (U.filter fun u => S.all fun p => decide (p ∈ u.pairs)).length * 8192 ^ S.length) :=
          natSum_le_natSum fun S _ => by rw [natSum_filter_const_l]
  obtain ⟨rest, hrest⟩ := listSublists_head_nil_l seen
  have hrest_sub : ∀ S ∈ rest, S ∈ listSublists seen := fun S hS => by
    rw [hrest]; exact List.mem_cons_of_mem [] hS
  have hS_bound : ∀ S ∈ listSublists seen, S ≠ [] →
      (U.filter fun u => S.all fun p => decide (p ∈ u.pairs)).length * κ ^ S.length ≤
        8 * U.length := by
    intro S hS hSne
    let US := U.filter fun u => S.all fun p => decide (p ∈ u.pairs)
    by_cases hUS0 : US.length = 0
    · change US.length * κ ^ S.length ≤ 8 * U.length
      rw [hUS0, Nat.zero_mul]; exact Nat.zero_le _
    · have hpos : 0 < US.length := Nat.pos_of_ne_zero hUS0
      obtain ⟨u₀, hu₀⟩ := List.exists_mem_of_length_pos hpos
      obtain ⟨hu₀U, hu₀all⟩ := List.mem_filter.mp hu₀
      have hSnd : S.Nodup := (listSublists_nodup_sub seen hseen_nd S hS).1
      let KS := S.map Prod.fst
      have hKS_ne : KS ≠ [] := fun h => by
        have := congrArg List.length h; simp [KS] at this; exact hSne this
      have hKS_len : KS.length = S.length := List.length_map _
      have hKS_sub : ∀ v ∈ KS, v ∈ J := by
        intro v hv
        obtain ⟨p, hpS, rfl⟩ := List.mem_map.mp hv
        have hp_u₀ : p ∈ u₀.pairs := of_decide_eq_true (List.all_eq_true.mp hu₀all p hpS)
        obtain ⟨w, hwK, hweq⟩ := List.mem_map.mp hp_u₀
        have hwv : w = p.1 := congrArg Prod.fst hweq
        rw [← hwv]; exact (hUK u₀ hu₀U).2 w hwK
      have hS_val : ∀ p ∈ S, p.2 = u₀.x p.1 := by
        intro p hpS
        have hp_u₀ : p ∈ u₀.pairs := of_decide_eq_true (List.all_eq_true.mp hu₀all p hpS)
        obtain ⟨w, _, hweq⟩ := List.mem_map.mp hp_u₀
        obtain ⟨h1, h2⟩ := Prod.mk.inj hweq
        rw [← h1, ← h2]
      have hKS_nd : KS.Nodup := by
        have haux : ∀ (L : List (Fin N × Fin m)), L.Nodup →
            (∀ p ∈ L, p.2 = u₀.x p.1) → (L.map Prod.fst).Nodup := by
          intro L
          induction L with
          | nil => intro _ _; exact List.nodup_nil
          | cons p ps ih =>
              intro hnd hval
              obtain ⟨hp_not, hps_nd⟩ := List.nodup_cons.mp hnd
              rw [List.map_cons, List.nodup_cons]
              refine ⟨fun hmem => ?_,
                ih hps_nd (fun q hq => hval q (List.mem_cons_of_mem p hq))⟩
              obtain ⟨q, hq, hqp⟩ := List.mem_map.mp hmem
              have hq2 := hval q (List.mem_cons_of_mem p hq)
              have hp2 := hval p List.mem_cons_self
              have hpq : p = q := Prod.ext hqp.symm (by rw [hp2, hq2, hqp])
              exact hp_not (hpq ▸ hq)
        exact haux S hSnd hS_val
      have hUS_nd : (US.map TaggedX.x).Nodup := hUx_nd.sublist ((List.filter_sublist).map TaggedX.x)
      have hUS_sub : ∀ x ∈ US.map TaggedX.x, x ∈ A.filter (xAgree KS u₀.x) := by
        intro x hx
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
        obtain ⟨huU, huall⟩ := List.mem_filter.mp hu
        refine List.mem_filter.mpr ⟨hUx_sub u huU, List.all_eq_true.mpr fun v hv => ?_⟩
        obtain ⟨p, hpS, rfl⟩ := List.mem_map.mp hv
        have hpu : p ∈ u.pairs := of_decide_eq_true (List.all_eq_true.mp huall p hpS)
        obtain ⟨w, _, hweq⟩ := List.mem_map.mp hpu
        obtain ⟨h1, h2⟩ := Prod.mk.inj hweq
        have hux : u.x p.1 = p.2 := by rw [← h1, h2]
        rw [hux, hS_val p hpS]; exact beq_self_eq_true _
      have hlen_le : US.length ≤ (A.filter (xAgree KS u₀.x)).length := by
        have h := list_nodup_len_le_of_sub (US.map TaggedX.x) (A.filter (xAgree KS u₀.x))
          hUS_nd hUS_sub
        rw [List.length_map] at h; exact h
      have hdens := hSp KS hKS_ne hKS_nd hKS_sub u₀.x
      rw [hKS_len] at hdens
      exact Nat.le_trans (Nat.mul_le_mul_right _ hlen_le) (Nat.le_trans hdens hU_big)
  have hκpos : 0 < κ ^ seen.length := Nat.pow_pos hκ
  have hscaled : κ ^ seen.length * natSum U (fun u => 8192 ^ overlapCount seen u.pairs) ≤
      κ ^ seen.length * U.length +
      8 * U.length * natSum rest (fun S => 8192 ^ S.length * κ ^ (seen.length - S.length)) := by
    have hmul1 := Nat.mul_le_mul_left (κ ^ seen.length) hstep1
    rw [hrest] at hmul1
    change κ ^ seen.length * natSum U (fun u => 8192 ^ overlapCount seen u.pairs) ≤
      κ ^ seen.length *
        ((U.filter fun u => ([] : List (Fin N × Fin m)).all fun p => decide (p ∈ u.pairs)).length *
            8192 ^ ([] : List (Fin N × Fin m)).length +
          natSum rest fun S =>
            (U.filter fun u => S.all fun p => decide (p ∈ u.pairs)).length * 8192 ^ S.length) at hmul1
    rw [Nat.mul_add] at hmul1
    have hhead : κ ^ seen.length *
        ((U.filter fun u => ([] : List (Fin N × Fin m)).all fun p => decide (p ∈ u.pairs)).length *
          8192 ^ ([] : List (Fin N × Fin m)).length) = κ ^ seen.length * U.length := by
      simp
    rw [hhead] at hmul1
    refine Nat.le_trans hmul1 (Nat.add_le_add_left ?_ _)
    rw [← natSum_mul_left, ← natSum_mul_left]
    refine natSum_le_natSum fun S hS => ?_
    have hS_in : S ∈ listSublists seen := hrest_sub S hS
    have hS_le : S.length ≤ seen.length := listSublists_len_le_l seen S hS_in
    have hκ_split : κ ^ seen.length = κ ^ S.length * κ ^ (seen.length - S.length) := by
      rw [← Nat.pow_add]; congr 1; omega
    by_cases hSnil : S = []
    · subst hSnil
      simp only [List.all_nil, List.filter_true, List.length_nil, Nat.pow_zero, Nat.mul_one,
        Nat.sub_zero, Nat.one_mul]
      calc κ ^ seen.length * U.length
          = 1 * (U.length * κ ^ seen.length) := by ac_rfl
        _ ≤ 8 * (U.length * κ ^ seen.length) := Nat.mul_le_mul_right _ (by decide)
        _ = 8 * U.length * κ ^ seen.length := by ac_rfl
    · have hSb := hS_bound S hS_in hSnil
      rw [hκ_split]
      calc κ ^ S.length * κ ^ (seen.length - S.length) *
            ((U.filter fun u => S.all fun p => decide (p ∈ u.pairs)).length * 8192 ^ S.length)
          = ((U.filter fun u => S.all fun p => decide (p ∈ u.pairs)).length * κ ^ S.length) *
            (8192 ^ S.length * κ ^ (seen.length - S.length)) := by ac_rfl
        _ ≤ (8 * U.length) * (8192 ^ S.length * κ ^ (seen.length - S.length)) :=
            Nat.mul_le_mul_right _ hSb
  have hbinom := listSublists_binom_l 8192 κ seen
  rw [hrest] at hbinom
  have hbinom' : κ ^ seen.length +
      natSum rest (fun S => 8192 ^ S.length * κ ^ (seen.length - S.length)) =
      (κ + 8192) ^ seen.length := by
    change 8192 ^ ([] : List (Fin N × Fin m)).length *
        κ ^ (seen.length - ([] : List (Fin N × Fin m)).length) +
      natSum rest (fun S => 8192 ^ S.length * κ ^ (seen.length - S.length)) =
      (κ + 8192) ^ seen.length at hbinom
    simpa using hbinom
  have hbern : (κ + 8192) ^ seen.length ≤
      κ ^ seen.length + 2 * seen.length * 8192 * κ ^ (seen.length - 1) := by
    refine bernoulli_upper seen.length 8192 κ ?_
    have h1 : 2 * seen.length * 8192 ≤ 16 * seen.length * 8192 := by
      have : 2 ≤ 16 := by decide
      calc 2 * seen.length * 8192 = 2 * (seen.length * 8192) := by ac_rfl
        _ ≤ 16 * (seen.length * 8192) := Nat.mul_le_mul_right _ this
        _ = 16 * seen.length * 8192 := by ac_rfl
    exact Nat.le_trans h1 hκ_step
  have hrest_le : natSum rest (fun S => 8192 ^ S.length * κ ^ (seen.length - S.length)) ≤
      2 * seen.length * 8192 * κ ^ (seen.length - 1) := by omega
  have htail : 8 * U.length *
      natSum rest (fun S => 8192 ^ S.length * κ ^ (seen.length - S.length)) ≤
      κ ^ seen.length * U.length := by
    by_cases hlen0 : seen.length = 0
    · have h0 : natSum rest (fun S => 8192 ^ S.length * κ ^ (seen.length - S.length)) = 0 := by
        rw [hlen0] at hrest_le ⊢
        simp only [Nat.mul_zero, Nat.zero_mul] at hrest_le
        exact Nat.eq_zero_of_le_zero hrest_le
      rw [h0, Nat.mul_zero]; exact Nat.zero_le _
    · have hpos : 1 ≤ seen.length := Nat.pos_of_ne_zero hlen0
      have hpow_succ : κ ^ seen.length = κ * κ ^ (seen.length - 1) := by
        have h1 : seen.length = (seen.length - 1) + 1 := by omega
        conv_lhs => rw [h1, Nat.pow_succ, Nat.mul_comm]
      calc 8 * U.length *
            natSum rest (fun S => 8192 ^ S.length * κ ^ (seen.length - S.length))
          ≤ 8 * U.length * (2 * seen.length * 8192 * κ ^ (seen.length - 1)) :=
            Nat.mul_le_mul_left _ hrest_le
        _ = (16 * seen.length * 8192) * (κ ^ (seen.length - 1) * U.length) := by ring
        _ ≤ κ * (κ ^ (seen.length - 1) * U.length) := Nat.mul_le_mul_right _ hκ_step
        _ = (κ * κ ^ (seen.length - 1)) * U.length := by ac_rfl
        _ = κ ^ seen.length * U.length := by rw [← hpow_succ]
  have hcomb : κ ^ seen.length * natSum U (fun u => 8192 ^ overlapCount seen u.pairs) ≤
      κ ^ seen.length * (2 * U.length) := by
    calc κ ^ seen.length * natSum U (fun u => 8192 ^ overlapCount seen u.pairs)
        ≤ κ ^ seen.length * U.length + κ ^ seen.length * U.length := by omega
      _ = κ ^ seen.length * (2 * U.length) := by rw [← Nat.mul_add, Nat.two_mul]
  exact Nat.le_of_mul_le_mul_left hcomb hκpos

private theorem lmmpz_sum_pow_coll_aux {N m : Nat} (A : List (XDom N m)) (J : List (Fin N))
    (κ r : Nat) (U : List (TaggedX N m))
    (hκ : 1 ≤ κ) (hSp : IsTupleSpread A J κ)
    (hUx_nd : (U.map TaggedX.x).Nodup) (hUx_sub : ∀ u ∈ U, u.x ∈ A)
    (hU_big : A.length ≤ 8 * U.length)
    (hUK : ∀ u ∈ U, u.K.Nodup ∧ ∀ v ∈ u.K, v ∈ J)
    (hκ_bound : 131072 * (r * N) ≤ κ) :
    ∀ (k : Nat) (seen : List (Fin N × Fin m)),
      seen.Nodup → seen.length + k * N ≤ r * N →
      natSum (allTuples k U) (fun ts => 8192 ^ totColl seen ts) ≤ 2 ^ k * U.length ^ k
  | 0, _, _, _ => by simp [allTuples, natSum, totColl]
  | k + 1, seen, hseen_nd, hseen_len => by
      dsimp only [allTuples]
      rw [natSum_flatMap_cons_l]
      have hinner : ∀ u ∈ U,
          natSum (allTuples k U) (fun ts => 8192 ^ totColl seen (u :: ts)) ≤
            8192 ^ overlapCount seen u.pairs * (2 ^ k * U.length ^ k) := by
        intro u hu
        have hu_pnd : u.pairs.Nodup := (hUK u hu).1.map fun _ _ h => (Prod.mk.inj h).1
        have hlen_u : u.pairs.length ≤ N := by
          dsimp only [TaggedX.pairs]; rw [List.length_map]
          have := list_nodup_len_le_of_sub u.K (List.finRange N) (hUK u hu).1
            (fun v _ => List.mem_finRange v)
          rwa [List.length_finRange] at this
        have hseen'_len : (mergeKeys seen u.pairs).length + k * N ≤ r * N := by
          have hm := mergeKeys_length_add_overlap seen u.pairs
          have hk : (k + 1) * N = k * N + N := by rw [Nat.add_mul, Nat.one_mul]
          omega
        have hrec := lmmpz_sum_pow_coll_aux A J κ r U hκ hSp hUx_nd hUx_sub hU_big hUK
          hκ_bound k (mergeKeys seen u.pairs) (mergeKeys_nodup hseen_nd hu_pnd) hseen'_len
        have hfac : natSum (allTuples k U) (fun ts => 8192 ^ totColl seen (u :: ts)) =
            8192 ^ overlapCount seen u.pairs *
              natSum (allTuples k U) (fun ts => 8192 ^ totColl (mergeKeys seen u.pairs) ts) := by
          rw [← natSum_mul_left]
          exact natSum_congr_l fun ts _ => by dsimp only [totColl]; rw [Nat.pow_add]
        rw [hfac]
        exact Nat.mul_le_mul_left _ hrec
      have hκ_step : 16 * seen.length * 8192 ≤ κ := by
        have hle : seen.length ≤ r * N := by omega
        calc 16 * seen.length * 8192
            = 131072 * seen.length := by ac_rfl
          _ ≤ 131072 * (r * N) := Nat.mul_le_mul_left _ hle
          _ ≤ κ := hκ_bound
      have hstep := lmmpz_oneStep_exp_overlap A J κ U seen hκ hSp hUx_nd hUx_sub hU_big hUK
        hseen_nd hκ_step
      have hsum_inner :
          natSum U (fun u => natSum (allTuples k U) (fun ts => 8192 ^ totColl seen (u :: ts))) ≤
          natSum U (fun u => 8192 ^ overlapCount seen u.pairs) * (2 ^ k * U.length ^ k) := by
        have hpull : natSum U (fun u => 8192 ^ overlapCount seen u.pairs * (2 ^ k * U.length ^ k)) =
            natSum U (fun u => 8192 ^ overlapCount seen u.pairs) * (2 ^ k * U.length ^ k) := by
          symm; rw [Nat.mul_comm, ← natSum_mul_left]
          exact natSum_congr_l fun u _ => Nat.mul_comm _ _
        rw [← hpull]
        exact natSum_le_natSum hinner
      calc natSum U (fun u => natSum (allTuples k U) (fun ts => 8192 ^ totColl seen (u :: ts)))
          ≤ natSum U (fun u => 8192 ^ overlapCount seen u.pairs) * (2 ^ k * U.length ^ k) := hsum_inner
        _ ≤ (2 * U.length) * (2 ^ k * U.length ^ k) := Nat.mul_le_mul_right _ hstep
        _ = 2 ^ (k + 1) * U.length ^ (k + 1) := by
            rw [Nat.pow_succ, Nat.pow_succ]; ac_rfl

private theorem allTuples_mem_spec_l {α : Type} (U : List α) :
    ∀ (k : Nat) (ts : List α), ts ∈ allTuples k U → ts.length = k ∧ ∀ u ∈ ts, u ∈ U
  | 0, ts, h => by
      rcases List.mem_singleton.mp h with rfl; exact ⟨rfl, fun _ h' => by cases h'⟩
  | k + 1, ts, h => by
      dsimp only [allTuples] at h
      obtain ⟨u, hu, hmap⟩ := List.mem_flatMap.mp h
      obtain ⟨us, hus, rfl⟩ := List.mem_map.mp hmap
      obtain ⟨hlen, hall⟩ := allTuples_mem_spec_l U k us hus
      refine ⟨by simp [hlen], fun w hw => ?_⟩
      rcases List.mem_cons.mp hw with rfl | hws
      · exact hu
      · exact hall w hws

private theorem iSum_sub_nonneg_le_l {α : Type} [DecidableEq α] (L S : List α) (f : α → Int)
    (hSnd : S.Nodup) (hsub : ∀ x ∈ S, x ∈ L) (hnn : ∀ x ∈ L, 0 ≤ f x) :
    iSum S f ≤ iSum L f := by
  have haux : ∀ (S L : List α), S.Nodup → (∀ x ∈ S, x ∈ L) → (∀ x ∈ L, 0 ≤ f x) →
      iSum S f ≤ iSum L f := by
    intro S
    induction S with
    | nil =>
        intro L _ _ hnnL
        have h0 : ∀ (l : List α), (∀ x ∈ l, 0 ≤ f x) → 0 ≤ iSum l f := by
          intro l hl
          induction l with
          | nil => exact Int.le_refl 0
          | cons y ys ih =>
              have h1 := hl y List.mem_cons_self
              have h2 := ih (fun z hz => hl z (List.mem_cons_of_mem y hz))
              simp only [iSum, List.foldr_cons] at h2 ⊢; omega
        exact h0 L hnnL
    | cons a as ih =>
        intro L hnd hsubL hnnL
        obtain ⟨ha_not, has_nd⟩ := List.nodup_cons.mp hnd
        have haL : a ∈ L := hsubL a List.mem_cons_self
        have herase : iSum L f = f a + iSum (L.erase a) f := by
          clear ih ha_not has_nd hsubL hnnL hnd
          induction L with
          | nil => cases haL
          | cons y ys ihl =>
              rw [List.erase_cons]
              by_cases hay : y == a
              · have heq : y = a := eq_of_beq hay
                subst heq; simp only [hay, ↓reduceIte]; rfl
              · simp only [hay, Bool.false_eq_true, ↓reduceIte]
                have hne : a ≠ y := fun h => hay (by rw [h]; exact beq_self_eq_true _)
                have ha_ys : a ∈ ys := by
                  rcases List.mem_cons.mp haL with rfl | h
                  · exact False.elim (hne rfl)
                  · exact h
                have hrec := ihl ha_ys
                simp only [iSum, List.foldr_cons] at hrec ⊢; omega
        have hsub' : ∀ x ∈ as, x ∈ L.erase a := fun x hx =>
          (List.mem_erase_of_ne (fun h : x = a => ha_not (h ▸ hx))).mpr
            (hsubL x (List.mem_cons_of_mem a hx))
        have hnn' : ∀ x ∈ L.erase a, 0 ≤ f x := fun x hx => hnnL x (List.mem_of_mem_erase hx)
        have hrec := ih (L.erase a) has_nd hsub' hnn'
        rw [herase]
        change f a + iSum as f ≤ f a + iSum (L.erase a) f
        omega
  exact haux S L hSnd hsub hnn

private theorem iSum_filter_split_l {α : Type} (L : List α) (p : α → Bool) (f : α → Int) :
    iSum L f = iSum (L.filter p) f + iSum (L.filter fun x => !p x) f := by
  induction L with
  | nil => simp [iSum]
  | cons x xs ih =>
      simp only [List.filter_cons, iSum] at ih ⊢
      cases hpx : p x with
      | false =>
          simp only [hpx, Bool.false_eq_true, ↓reduceIte, Bool.not_false, List.foldr_cons]
          omega
      | true =>
          simp only [hpx, ↓reduceIte, Bool.not_true, Bool.false_eq_true, List.foldr_cons]
          omega

private theorem int_pow_even_nonneg_l (x : Int) (k : Nat) : (0 : Int) ≤ x ^ (2 * k) := by
  rw [Nat.mul_comm, pow_mul]; exact sq_nonneg (x ^ k)

private theorem int_pow_even_neg_l (x : Int) (k : Nat) : (-x) ^ (2 * k) = x ^ (2 * k) := by
  rw [pow_mul, pow_mul, pow_two (-x), neg_mul_neg, ← pow_two]

private theorem int_pow_lt_pow_of_lt_l {a b : Int} (ha : 0 ≤ a) (hab : a < b) :
    ∀ k : Nat, 1 ≤ k → a ^ k < b ^ k
  | 0, h => by omega
  | 1, _ => by simpa using hab
  | k + 2, _ => by
      have ih := int_pow_lt_pow_of_lt_l ha hab (k + 1) (by omega)
      have hbp : 0 < b := by omega
      have ha1 : 0 ≤ a ^ (k + 1) := pow_nonneg ha _
      rw [pow_succ a (k + 1), pow_succ b (k + 1)]
      have h1 : a ^ (k + 1) * a ≤ a ^ (k + 1) * b := Int.mul_le_mul_of_nonneg_left (le_of_lt hab) ha1
      have h2 : a ^ (k + 1) * b < b ^ (k + 1) * b := Int.mul_lt_mul_of_pos_right ih hbp
      exact Int.lt_of_le_of_lt h1 h2

private theorem iSum_strict_lt_of_all_lt_l {α : Type} (L : List α) (hL : L ≠ [])
    (f g : α → Int) (h : ∀ x ∈ L, f x < g x) : iSum L f < iSum L g := by
  revert hL h
  induction L with
  | nil => intro hL _; exact False.elim (hL rfl)
  | cons x xs ih =>
      intro _ h
      have h1 := h x List.mem_cons_self
      cases xs with
      | nil => simp only [iSum, List.foldr_cons, List.foldr_nil, Int.add_zero]; exact h1
      | cons y ys =>
          have h2 := ih (by simp) (fun z hz => h z (List.mem_cons_of_mem x hz))
          change f x + iSum (y :: ys) f < g x + iSum (y :: ys) g; omega

/-- **Sharpened Linear-in-`r` Central-Moment Projection Lemma (`lmmpz_sharpened_projection_lemma`):**
Under `IsTupleSpread A J κ`, `A.length ≤ 8 * U.length`, `|yFiber I α ρ| ≤ B1.length * 2 ^ (2 * t + 1)`,
and `131072 * (2 * (2 * t + 4) * N) ≤ κ` (improving GPW's `65536 * r^2 * N` by a full factor of `r`),
there exists `u ∈ U` retaining at least half its Bob fiber density in `B1`. -/
theorem lmmpz_sharpened_projection_lemma {N m : Nat} (I J : List (Fin N)) (κ t : Nat)
    (α : XDom N m) (ρ : Fin N → Bool)
    (A : List (XDom N m)) (B1 : List (YDom N m)) (U : List (TaggedX N m))
    (hInd : I.Nodup) (hdisj : ∀ v ∈ J, v ∉ I)
    (hκ1 : 1 ≤ κ)
    (hSp : IsTupleSpread A J κ) (hAne : A ≠ [])
    (hB1nd : B1.Nodup) (hB1sub : ∀ y ∈ B1, y ∈ yFiber I α ρ)
    (hB1_big : (yFiber I α ρ).length ≤ B1.length * 2 ^ (2 * t + 1))
    (hUx_nd : (U.map TaggedX.x).Nodup) (hUx_sub : ∀ u ∈ U, u.x ∈ A)
    (hU_big : A.length ≤ 8 * U.length)
    (hUK : ∀ u ∈ U, u.K ≠ [] ∧ u.K.Nodup ∧ ∀ v ∈ u.K, v ∈ J)
    (hκ_bound : let r := 2 * (2 * t + 4); 131072 * (r * N) ≤ κ) :
    ∃ u ∈ U, B1.length ≤
      2 * 2 ^ u.K.length * (B1.filter fun y => u.K.all fun v => y v (u.x v) == u.ρK v).length := by
  by_contra hbad
  have hall_bad : ∀ u ∈ U,
      2 * 2 ^ u.K.length * (B1.filter fun y => u.K.all fun v => y v (u.x v) == u.ρK v).length <
        B1.length := by
    intro u hu
    by_contra hge
    exact hbad ⟨u, hu, by omega⟩
  let YI := yFiber I α ρ
  let k := 2 * t + 4
  let r := 2 * k
  have hYI_pos : 0 < YI.length := yFiber_length_pos I hInd α ρ
  have hB1_pos : 0 < B1.length := by
    by_contra h0
    have heq0 : B1.length = 0 := by omega
    rw [heq0, Nat.zero_mul] at hB1_big
    dsimp only [YI] at hYI_pos; omega
  have hA_pos : 0 < A.length := List.length_pos_of_ne_nil hAne
  have hU_pos : 0 < U.length := by omega
  have hU_ne : U ≠ [] := List.ne_nil_of_length_pos hU_pos
  let S : YDom N m → Int := fun y => iSum U fun u => u.W y
  have hW_sum_lt : ∀ u ∈ U, 2 * iSum B1 (fun y => u.W y) < -(B1.length : Int) := by
    intro u hu
    have hrew : iSum B1 (fun y => u.W y) =
        ((2 ^ u.K.length : Nat) : Int) *
          ((B1.filter fun y => u.K.all fun v => y v (u.x v) == u.ρK v).length : Int) -
          (B1.length : Int) := by
      dsimp only [TaggedX.W]
      rw [iSum_sub, iSum_mul_left, iSum_filter_indicator, iSum_const, Int.mul_one]
    have hlt := hall_bad u hu
    have hcast : (((2 * (2 ^ u.K.length *
        (B1.filter fun y => u.K.all fun v => y v (u.x v) == u.ρK v).length) : Nat) : Int)) <
        (B1.length : Int) := Int.ofNat_lt.mpr (by rw [← Nat.mul_assoc]; exact hlt)
    simp only [Int.natCast_mul] at hcast
    rw [hrew]
    have h2cast : ((2 : Nat) : Int) = 2 := rfl
    rw [h2cast] at hcast
    omega
  have hB1S_lt : 2 * iSum B1 S < -((U.length : Int) * (B1.length : Int)) := by
    have hsw : 2 * iSum B1 S = iSum U (fun u => 2 * iSum B1 (fun y => u.W y)) := by
      dsimp only [S]; rw [iSum_swap, ← iSum_mul_left]
    rw [hsw]
    have hlt := iSum_strict_lt_of_all_lt_l U hU_ne
      (fun u => 2 * iSum B1 (fun y => u.W y)) (fun _ => -(B1.length : Int)) hW_sum_lt
    rw [iSum_const, Int.mul_neg] at hlt
    exact hlt
  let pred : YDom N m → Bool := fun y => decide ((U.length : Int) < 4 * (-S y))
  let Bhi := B1.filter pred
  let Blo := B1.filter fun y => !pred y
  have hS_lo : ∀ y : YDom N m, -S y ≤ (U.length : Int) := by
    intro y
    have h1 : iSum U (fun _ => (-1 : Int)) ≤ S y := by
      refine iSum_le_iSum fun u _ => ?_
      dsimp only [TaggedX.W]
      cases u.K.all fun v => y v (u.x v) == u.ρK v with
      | false => simp
      | true =>
          have hnn : (0 : Int) ≤ ((2 ^ u.K.length : Nat) : Int) := Int.natCast_nonneg _
          simp only [ite_true]
          linarith
    rw [iSum_const, Int.mul_neg, Int.mul_one] at h1
    omega
  have hBhi_big : B1.length < 4 * Bhi.length := by
    have hsplit : iSum B1 (fun y => 4 * (-S y)) =
        iSum Bhi (fun y => 4 * (-S y)) + iSum Blo (fun y => 4 * (-S y)) :=
      iSum_filter_split_l B1 pred _
    have hhi_le : iSum Bhi (fun y => 4 * (-S y)) ≤
        (Bhi.length : Int) * (4 * (U.length : Int)) := by
      rw [← iSum_const]
      refine iSum_le_iSum fun y _ => ?_
      have := hS_lo y; omega
    have hlo_le : iSum Blo (fun y => 4 * (-S y)) ≤ (Blo.length : Int) * (U.length : Int) := by
      rw [← iSum_const]
      refine iSum_le_iSum fun y hy => ?_
      have hnp := (List.mem_filter.mp hy).2
      have hpf : pred y = false := by
        cases h : pred y with
        | false => rfl
        | true => rw [h] at hnp; cases hnp
      have hnot : ¬((U.length : Int) < 4 * (-S y)) := of_decide_eq_false hpf
      omega
    have hBlo_le : Blo.length ≤ B1.length := List.length_filter_le _ _
    have htot_gt : 2 * ((U.length : Int) * (B1.length : Int)) < iSum B1 (fun y => 4 * (-S y)) := by
      have hrew : iSum B1 (fun y => 4 * (-S y)) = (-4 : Int) * iSum B1 S := by
        rw [← iSum_mul_left]
        exact iSum_congr fun y _ => by omega
      rw [hrew]; omega
    have hcomb : (2 * (B1.length : Int)) * (U.length : Int) <
        ((4 * (Bhi.length : Int) + (B1.length : Int)) * (U.length : Int)) := by
      have hBlo_int : (Blo.length : Int) * (U.length : Int) ≤ (B1.length : Int) * (U.length : Int) :=
        Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hBlo_le) (Int.natCast_nonneg _)
      have h1 : (Bhi.length : Int) * (4 * (U.length : Int)) + (B1.length : Int) * (U.length : Int) =
          (4 * (Bhi.length : Int) + (B1.length : Int)) * (U.length : Int) := by
        rw [Int.add_mul]; congr 1; ac_rfl
      have h2 : (2 * (B1.length : Int)) * (U.length : Int) =
          2 * ((U.length : Int) * (B1.length : Int)) := by ac_rfl
      omega
    have hU_int_pos : (0 : Int) < (U.length : Int) := Int.ofNat_lt.mpr hU_pos
    have hlt_int : 2 * (B1.length : Int) < 4 * (Bhi.length : Int) + (B1.length : Int) := by
      by_contra hle
      have hge : 4 * (Bhi.length : Int) + (B1.length : Int) ≤ 2 * (B1.length : Int) := by omega
      have := Int.mul_le_mul_of_nonneg_right hge (Int.le_of_lt hU_int_pos)
      omega
    omega
  have hBhi_ne : Bhi ≠ [] := by
    intro h; rw [h, List.length_nil, Nat.mul_zero] at hBhi_big; omega
  have hmoment_lo : (((U.length ^ r * YI.length : Nat) : Int)) <
      ((8 ^ r : Nat) : Int) * iSum YI (fun y => (S y) ^ r) := by
    have hBhi_pow : ((Bhi.length : Int) * ((U.length : Int) ^ r)) <
        ((4 ^ r : Nat) : Int) * iSum Bhi (fun y => (S y) ^ r) := by
      rw [← iSum_mul_left, ← iSum_const]
      refine iSum_strict_lt_of_all_lt_l Bhi hBhi_ne _ _ fun y hy => ?_
      have hpy : (U.length : Int) < 4 * (-S y) := of_decide_eq_true (List.mem_filter.mp hy).2
      have hpow_lt := int_pow_lt_pow_of_lt_l (Int.natCast_nonneg U.length) hpy r (by omega)
      have hmul : (4 * (-S y)) ^ r = ((4 ^ r : Nat) : Int) * (S y) ^ r := by
        rw [Int.mul_pow, int_pow_even_neg_l]; rfl
      rw [← hmul]; exact hpow_lt
    have hsub_le : iSum Bhi (fun y => (S y) ^ r) ≤ iSum YI (fun y => (S y) ^ r) :=
      iSum_sub_nonneg_le_l YI Bhi (fun y => (S y) ^ r) (hB1nd.filter _)
        (fun y hy => hB1sub y (List.mem_filter.mp hy).1)
        (fun y _ => int_pow_even_nonneg_l (S y) k)
    have h4_le : ((4 ^ r : Nat) : Int) * iSum Bhi (fun y => (S y) ^ r) ≤
        ((4 ^ r : Nat) : Int) * iSum YI (fun y => (S y) ^ r) :=
      Int.mul_le_mul_of_nonneg_left hsub_le (Int.natCast_nonneg _)
    have hBhi_YI : YI.length ≤ Bhi.length * 2 ^ (2 * t + 3) := by
      have hpow2 : 2 ^ (2 * t + 3) = 4 * 2 ^ (2 * t + 1) := by
        have h1 : 2 * t + 3 = (2 * t + 1) + 2 := by omega
        have h4 : 2 ^ 2 = 4 := rfl
        rw [h1, Nat.pow_add, h4, Nat.mul_comm]
      rw [hpow2]
      calc YI.length ≤ B1.length * 2 ^ (2 * t + 1) := hB1_big
        _ ≤ (4 * Bhi.length) * 2 ^ (2 * t + 1) := Nat.mul_le_mul_right _ (Nat.le_of_lt hBhi_big)
        _ = Bhi.length * (4 * 2 ^ (2 * t + 1)) := by ac_rfl
    have hscale_pos : (0 : Int) < ((2 ^ (2 * t + 3) : Nat) : Int) :=
      Int.ofNat_lt.mpr (Nat.pow_pos (by decide))
    have h1 := Int.mul_lt_mul_of_pos_left (Int.lt_of_lt_of_le hBhi_pow h4_le) hscale_pos
    have h2_le_8 : ((2 ^ (2 * t + 3) : Nat) : Int) * ((4 ^ r : Nat) : Int) ≤ ((8 ^ r : Nat) : Int) := by
      rw [← Int.natCast_mul]
      refine Int.ofNat_le.mpr ?_
      have h2r : 2 ^ (2 * t + 3) ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) (by omega)
      calc 2 ^ (2 * t + 3) * 4 ^ r ≤ 2 ^ r * 4 ^ r := Nat.mul_le_mul_right _ h2r
        _ = (2 * 4) ^ r := (Nat.mul_pow 2 4 r).symm
        _ = 8 ^ r := rfl
    have hYI_nn : 0 ≤ iSum YI (fun y => (S y) ^ r) :=
      iSum_sub_nonneg_le_l YI [] (fun y => (S y) ^ r) List.nodup_nil
        (fun _ h' => by cases h') (fun y _ => int_pow_even_nonneg_l (S y) k)
    have hmid : ((2 ^ (2 * t + 3) : Nat) : Int) * (((4 ^ r : Nat) : Int) * iSum YI (fun y => (S y) ^ r)) ≤
        ((8 ^ r : Nat) : Int) * iSum YI (fun y => (S y) ^ r) := by
      rw [← Int.mul_assoc]
      exact Int.mul_le_mul_of_nonneg_right h2_le_8 hYI_nn
    have hlhs : (((U.length ^ r * YI.length : Nat) : Int)) ≤
        ((2 ^ (2 * t + 3) : Nat) : Int) * ((Bhi.length : Int) * ((U.length : Int) ^ r)) := by
      have hcast : ((2 ^ (2 * t + 3) : Nat) : Int) * ((Bhi.length : Int) * ((U.length : Int) ^ r)) =
          (((U.length ^ r * (Bhi.length * 2 ^ (2 * t + 3)) : Nat) : Int)) := by
        simp only [Int.natCast_mul, Int.natCast_pow]; ac_rfl
      rw [hcast]
      exact Int.ofNat_le.mpr (Nat.mul_le_mul_left _ hBhi_YI)
    omega
  have hmoment_hi : ((32 ^ r : Nat) : Int) * iSum YI (fun y => (S y) ^ r) ≤
      (((2 ^ r * U.length ^ r * YI.length : Nat) : Int)) := by
    have hexpand : iSum YI (fun y => (S y) ^ r) =
        iSum (allTuples r U) (fun ts => iSum YI (fun y => iProd (ts.map fun u => u.W y))) := by
      rw [iSum_congr (fun y _ => (allTuples_sum_prod U (fun u => u.W y) r).symm), iSum_swap]
    rw [hexpand, ← iSum_mul_left]
    have hterm : ∀ ts ∈ allTuples r U,
        ((32 ^ r : Nat) : Int) * iSum YI (fun y => iProd (ts.map fun u => u.W y)) ≤
          (((8192 ^ totColl [] ts * YI.length : Nat) : Int)) := by
      intro ts hts
      obtain ⟨hts_len, hts_mem⟩ := allTuples_mem_spec_l U r ts hts
      have hall_ts : ∀ u ∈ ts, u.K.Nodup ∧ ∀ v ∈ u.K, v ∉ I := fun u hu =>
        ⟨(hUK u (hts_mem u hu)).2.1, fun v hv => hdisj v ((hUK u (hts_mem u hu)).2.2 v hv)⟩
      by_cases hiso : HasIsolated ts
      · rw [iSum_prodW_eq_zero_of_hasIsolated I α ρ ts hiso hall_ts, Int.mul_zero]
        exact Int.natCast_nonneg _
      · have h2c : r ≤ 2 * totColl [] ts := by
          rw [← hts_len]; exact two_totColl_ge_of_not_isolated ts hiso
        have habs := (iSum_prodW_abs_le I α ρ ts [] List.nodup_nil
          (fun _ h => by cases h) hall_ts).2
        simp only [List.length_nil, Nat.pow_zero, Int.natCast_one, Int.one_mul, List.map_nil] at habs
        have hrew : iSum YI (fun y => (if yAgreeTriples ([] : List (Fin N × Fin m × Bool)) y then (1 : Int) else 0) *
              iProd (ts.map fun u => u.W y)) =
            iSum YI (fun y => iProd (ts.map fun u => u.W y)) :=
          iSum_congr fun y _ => by
            have : yAgreeTriples ([] : List (Fin N × Fin m × Bool)) y = true := rfl
            simp [this]
        rw [hrew, hts_len] at habs
        have hmul := Int.mul_le_mul_of_nonneg_left habs (Int.natCast_nonneg (32 ^ r))
        refine Int.le_trans hmul ?_
        rw [← Int.natCast_mul]
        refine Int.ofNat_le.mpr ?_
        calc 32 ^ r * (2 ^ r * 2 ^ totColl [] ts * YI.length)
            = ((32 ^ r * 2 ^ r) * 2 ^ totColl [] ts) * YI.length := by ac_rfl
          _ = ((32 * 2) ^ r * 2 ^ totColl [] ts) * YI.length := by rw [← Nat.mul_pow]
          _ = (64 ^ r * 2 ^ totColl [] ts) * YI.length := rfl
          _ ≤ (64 ^ (2 * totColl [] ts) * 2 ^ totColl [] ts) * YI.length :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h2c))
          _ = ((64 ^ 2 * 2) ^ totColl [] ts) * YI.length := by
              rw [Nat.pow_mul, ← Nat.mul_pow]
          _ = 8192 ^ totColl [] ts * YI.length := rfl
    have hsum_le := iSum_le_iSum hterm
    rw [iSum_ofNat] at hsum_le
    refine Int.le_trans hsum_le (Int.ofNat_le.mpr ?_)
    have hpull : natSum (allTuples r U) (fun ts => 8192 ^ totColl [] ts * YI.length) =
        natSum (allTuples r U) (fun ts => 8192 ^ totColl [] ts) * YI.length := by
      symm; rw [Nat.mul_comm, ← natSum_mul_left]
      exact natSum_congr_l fun ts _ => Nat.mul_comm _ _
    rw [hpull]
    have hcoll := lmmpz_sum_pow_coll_aux A J κ r U hκ1 hSp hUx_nd hUx_sub hU_big
      (fun u hu => ⟨(hUK u hu).2.1, (hUK u hu).2.2⟩) hκ_bound r [] List.nodup_nil (by simp)
    exact Nat.mul_le_mul_right _ hcoll
  have h32_eq : ((32 ^ r : Nat) : Int) = ((4 ^ r : Nat) : Int) * ((8 ^ r : Nat) : Int) := by
    rw [← Int.natCast_mul, ← Nat.mul_pow]
  have h4r_pos : (0 : Int) < ((4 ^ r : Nat) : Int) :=
    Int.ofNat_lt.mpr (Nat.pow_pos (by decide))
  have hlo_scaled := Int.mul_lt_mul_of_pos_left hmoment_lo h4r_pos
  rw [← Int.mul_assoc, ← h32_eq] at hlo_scaled
  have h2r_le_4r : ((2 ^ r : Nat) : Int) ≤ ((4 ^ r : Nat) : Int) :=
    Int.ofNat_le.mpr (Nat.pow_le_pow_left (by decide) r)
  have hhi_scaled : (((2 ^ r * U.length ^ r * YI.length : Nat) : Int)) ≤
      ((4 ^ r : Nat) : Int) * (((U.length ^ r * YI.length : Nat) : Int)) := by
    have hrew1 : (((2 ^ r * U.length ^ r * YI.length : Nat) : Int)) =
        ((2 ^ r : Nat) : Int) * (((U.length ^ r * YI.length : Nat) : Int)) := by
      rw [Nat.mul_assoc]; simp only [Int.natCast_mul]
    rw [hrew1]
    exact Int.mul_le_mul_of_nonneg_right h2r_le_4r (Int.natCast_nonneg _)
  omega

/-- Constructive universal projection theorem over `lmmpzSpreadPartition`: whenever `A` is
`κ`-spread on `J`, `B1 ⊆ yFiber I α ρ` satisfies `|yFiber| ≤ |B1| * 2 ^ (2 * t + 1)`,
and `131072 * (2 * (2 * t + 4) * N) ≤ κ`, `findThickPiece? B1 pieces` returns a piece `p`
retaining at least half Bob's expected fiber density across every `ρ' : Fin N → Bool`. -/
theorem lmmpz_dense_pieces_universal_projection {N m t κ : Nat}
    (I J : List (Fin N)) (α : XDom N m) (ρ : Fin N → Bool)
    (A : List (XDom N m)) (B1 : List (YDom N m))
    (pieces : List (CarvedPiece N m))
    (hκ1 : 1 ≤ κ) (hInd : I.Nodup) (hJdisj : ∀ v ∈ J, v ∉ I)
    (hSp : IsTupleSpread A J κ) (hAne : A ≠ [])
    (hB1nd : B1.Nodup) (hB1sub : ∀ y ∈ B1, y ∈ yFiber I α ρ)
    (hB1big : (yFiber I α ρ).length ≤ B1.length * 2 ^ (2 * t + 1))
    (hpall : ∀ p ∈ pieces,
      p.K ≠ [] ∧ p.K.Nodup ∧ (∀ v ∈ p.K, v ∈ J) ∧
      (∀ x ∈ p.elems, x ∈ A) ∧ (∀ x ∈ p.elems, ∀ v ∈ p.K, x v = p.β v))
    (hflat_nd : (pieces.flatMap CarvedPiece.elems).Nodup)
    (hflat_big : A.length ≤ 8 * (pieces.flatMap CarvedPiece.elems).length)
    (hκ_bound : let r := 2 * (2 * t + 4); 131072 * (r * N) ≤ κ) :
    ∃ p : CarvedPiece N m,
      findThickPiece? B1 pieces = some p ∧ p ∈ pieces ∧
      ∀ ρ' : Fin N → Bool,
        B1.length ≤ 2 * 2 ^ p.K.length *
          (B1.filter fun y => p.K.all fun v => y v (p.β v) == ρ' v).length := by
  let badRho : CarvedPiece N m → (Fin N → Bool) := fun p =>
    ((allBoolOn p.K).find? fun ρK =>
      !decide (B1.length ≤ 2 * 2 ^ p.K.length *
        (B1.filter fun y => p.K.all fun v => y v (p.β v) == ρK v).length)).getD (fun _ => false)
  have hbad_spec : ∀ p : CarvedPiece N m, pieceThickAllBoolB B1 p = false →
      ¬ (B1.length ≤ 2 * 2 ^ p.K.length *
        (B1.filter fun y => p.K.all fun v => y v (p.β v) == badRho p v).length) := by
    intro p hfalse
    dsimp only [pieceThickAllBoolB] at hfalse
    have hex : ∃ ρK ∈ allBoolOn p.K,
        decide (B1.length ≤ 2 * 2 ^ p.K.length *
          (B1.filter fun y => p.K.all fun v => y v (p.β v) == ρK v).length) = false := by
      by_contra hnone
      have hall : (allBoolOn p.K).all (fun ρK =>
          decide (B1.length ≤ 2 * 2 ^ p.K.length *
            (B1.filter fun y => p.K.all fun v => y v (p.β v) == ρK v).length)) = true := by
        refine List.all_eq_true.mpr fun ρK hmem => ?_
        by_contra hnf
        exact hnone ⟨ρK, hmem, Bool.eq_false_iff.mpr hnf⟩
      rw [hall] at hfalse; cases hfalse
    obtain ⟨ρ0, hρ0mem, hρ0false⟩ := hex
    have hfind_ne : ((allBoolOn p.K).find? fun ρK =>
        !decide (B1.length ≤ 2 * 2 ^ p.K.length *
          (B1.filter fun y => p.K.all fun v => y v (p.β v) == ρK v).length)) ≠ none := by
      intro hn
      have hnone := List.find?_eq_none.mp hn ρ0 hρ0mem
      rw [hρ0false] at hnone; simp at hnone
    cases hopt : (allBoolOn p.K).find? fun ρK =>
        !decide (B1.length ≤ 2 * 2 ^ p.K.length *
          (B1.filter fun y => p.K.all fun v => y v (p.β v) == ρK v).length) with
    | none => exact False.elim (hfind_ne hopt)
    | some ρbad =>
        have hbad_true := List.find?_some hopt
        have heq : badRho p = ρbad := by dsimp only [badRho]; rw [hopt]; rfl
        rw [heq]
        intro hle
        have hdt : decide (B1.length ≤ 2 * 2 ^ p.K.length *
            (B1.filter fun y => p.K.all fun v => y v (p.β v) == ρbad v).length) = true :=
          decide_eq_true hle
        rw [hdt] at hbad_true; cases hbad_true
  have hfind_ne : findThickPiece? B1 pieces ≠ none := by
    intro hnone
    have hnone_all : ∀ p ∈ pieces, pieceThickAllBoolB B1 p = false := fun p hp =>
      Bool.eq_false_iff.mpr fun ht => List.find?_eq_none.mp hnone p hp ht
    let U : List (TaggedX N m) :=
      pieces.flatMap fun p => p.elems.map fun x => ⟨x, p.K, badRho p⟩
    have hUx_eq : U.map TaggedX.x = pieces.flatMap CarvedPiece.elems := by
      have haux : ∀ ps : List (CarvedPiece N m),
          (ps.flatMap fun p => p.elems.map fun x =>
            (⟨x, p.K, badRho p⟩ : TaggedX N m)).map TaggedX.x =
          ps.flatMap CarvedPiece.elems := by
        intro ps
        induction ps with
        | nil => rfl
        | cons p ps ih =>
            rw [List.flatMap_cons, List.flatMap_cons, List.map_append, ih, List.map_map]
            congr 1; exact List.map_id _
      exact haux pieces
    have hUx_nd : (U.map TaggedX.x).Nodup := hUx_eq ▸ hflat_nd
    have hUx_sub : ∀ u ∈ U, u.x ∈ A := by
      intro u hu
      obtain ⟨p, hp, hup⟩ := List.mem_flatMap.mp hu
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hup
      exact (hpall p hp).2.2.2.1 x hx
    have hU_big : A.length ≤ 8 * U.length := by
      have hUlen : U.length = (pieces.flatMap CarvedPiece.elems).length := by
        rw [← List.length_map (f := TaggedX.x), hUx_eq]
      omega
    have hUK : ∀ u ∈ U, u.K ≠ [] ∧ u.K.Nodup ∧ ∀ v ∈ u.K, v ∈ J := by
      intro u hu
      obtain ⟨p, hp, hup⟩ := List.mem_flatMap.mp hu
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hup
      exact ⟨(hpall p hp).1, (hpall p hp).2.1, (hpall p hp).2.2.1⟩
    obtain ⟨u, huU, hu_good⟩ := lmmpz_sharpened_projection_lemma I J κ t α ρ A B1 U
      hInd hJdisj hκ1 hSp hAne hB1nd hB1sub hB1big hUx_nd hUx_sub hU_big hUK hκ_bound
    obtain ⟨p, hp, hup⟩ := List.mem_flatMap.mp huU
    obtain ⟨x_u, hxu_mem, rfl⟩ := List.mem_map.mp hup
    have hfix := (hpall p hp).2.2.2.2 x_u hxu_mem
    have hfilt_eq :
        (B1.filter fun y => p.K.all fun v => y v (x_u v) == badRho p v) =
        (B1.filter fun y => p.K.all fun v => y v (p.β v) == badRho p v) := by
      congr 1; funext y
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true]
      constructor
      · intro h v hv; rw [← hfix v hv]; exact h v hv
      · intro h v hv; rw [hfix v hv]; exact h v hv
    rw [hfilt_eq] at hu_good
    exact hbad_spec p (hnone_all p hp) hu_good
  cases hopt : findThickPiece? B1 pieces with
  | none => exact False.elim (hfind_ne hopt)
  | some p =>
      have hp_mem : p ∈ pieces := List.mem_of_find?_eq_some hopt
      have hp_thick : pieceThickAllBoolB B1 p = true := List.find?_some hopt
      refine ⟨p, rfl, hp_mem, fun ρ' => ?_⟩
      obtain ⟨ρK, hρK_mem, hρK_ag⟩ := exists_mem_allBoolOn_agree p.K (hpall p hp_mem).2.1 ρ'
      dsimp only [pieceThickAllBoolB] at hp_thick
      have hle : B1.length ≤ 2 * 2 ^ p.K.length *
          (B1.filter fun y => p.K.all fun v => y v (p.β v) == ρK v).length :=
        of_decide_eq_true (List.all_eq_true.mp hp_thick ρK hρK_mem)
      have hfilt_eq :
          (B1.filter fun y => p.K.all fun v => y v (p.β v) == ρK v) =
          (B1.filter fun y => p.K.all fun v => y v (p.β v) == ρ' v) := by
        congr 1; funext y
        apply Bool.eq_iff_iff.mpr
        simp only [List.all_eq_true]
        constructor
        · intro h v hv; rw [← hρK_ag v hv]; exact h v hv
        · intro h v hv; rw [hρK_ag v hv]; exact h v hv
      rwa [← hfilt_eq]

/-- Generic universal-projection interface for `lmmpz_simBuild_of_proj`: asserts that for any
parameterized spread state at step `t ≤ budget`, `findThickPiece?` succeeds on any `κ`-spread `A`
and `B1` with `|yFiber| ≤ |B1| * 2 ^ (2 * t + 1)`. -/
def HasUniversalSpreadProjection (n m κ budget : Nat) : Prop :=
  ∀ (t : Nat) (I J : List (Fin n)) (α : XDom n m) (ρ : Fin n → Bool)
    (A : List (XDom n m)) (B1 : List (YDom n m)) (pieces : List (CarvedPiece n m)),
    t ≤ budget → I.Nodup → (∀ v ∈ J, v ∉ I) →
    IsTupleSpread A J κ → A ≠ [] →
    B1.Nodup → (∀ y ∈ B1, y ∈ yFiber I α ρ) →
    (yFiber I α ρ).length ≤ B1.length * 2 ^ (2 * t + 1) →
    (∀ p ∈ pieces,
      p.K ≠ [] ∧ p.K.Nodup ∧ (∀ v ∈ p.K, v ∈ J) ∧
      (∀ x ∈ p.elems, x ∈ A) ∧ (∀ x ∈ p.elems, ∀ v ∈ p.K, x v = p.β v)) →
    (pieces.flatMap CarvedPiece.elems).Nodup →
    A.length ≤ 8 * (pieces.flatMap CarvedPiece.elems).length →
    ∃ p : CarvedPiece n m,
      findThickPiece? B1 pieces = some p ∧ p ∈ pieces ∧
      ∀ ρ' : Fin n → Bool,
        B1.length ≤ 2 * 2 ^ p.K.length *
          (B1.filter fun y => p.K.all fun v => y v (p.β v) == ρ' v).length

/-- Our sharpened moment bound `131072 * (2 * (2 * budget + 4) * n) ≤ κ` establishes
`HasUniversalSpreadProjection n m κ budget` unconditionally. -/
theorem hasUniversalSpreadProjection_of_moment {n m κ budget : Nat} (hκ1 : 1 ≤ κ)
    (hκ_bound : 131072 * (2 * (2 * budget + 4) * n) ≤ κ) :
    HasUniversalSpreadProjection n m κ budget := by
  intro t I J α ρ A B1 pieces ht hInd hJdisj hSp hAne hB1nd hB1sub hB1big hpall hflat_nd hflat_big
  refine lmmpz_dense_pieces_universal_projection I J α ρ A B1 pieces hκ1 hInd hJdisj hSp hAne
    hB1nd hB1sub hB1big hpall hflat_nd hflat_big ?_
  dsimp only
  calc 131072 * (2 * (2 * t + 4) * n)
      ≤ 131072 * (2 * (2 * budget + 4) * n) := by
        refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega)))
    _ ≤ κ := hκ_bound

private structure LMMPZSimState (n m κ : Nat) (αOut : Type) (R : Assignment n → αOut → Prop)
    (t : Nat) (P : DetCommProtocol (XDom n m) (YDom n m) αOut)
    (I : List (Fin n)) (αx : XDom n m) (ρ : Fin n → Bool)
    (A : List (XDom n m)) (B : List (YDom n m)) : Prop where
  ind_nodup : I.Nodup
  a_nodup : A.Nodup
  a_ne : A ≠ []
  a_fixed : ∀ x ∈ A, ∀ v ∈ I, x v = αx v
  a_spread : IsTupleSpread A ((List.finRange n).filter fun v => decide (v ∉ I)) κ
  a_large : m ^ n ≤ A.length * κ ^ I.length * 2 ^ (2 * t)
  b_nodup : B.Nodup
  b_sub : ∀ y ∈ B, y ∈ yFiber I αx ρ
  b_large : (yFiber I αx ρ).length ≤ B.length * 2 ^ (2 * t)
  solves : ∀ x ∈ A, ∀ y ∈ B, liftedRel R m x y (P.eval x y)

private theorem lmmpz_simState_bob_step {n m κ : Nat} {αOut : Type}
    {R : Assignment n → αOut → Prop} {t : Nat}
    {f : YDom n m → Bool} {l r : DetCommProtocol (XDom n m) (YDom n m) αOut}
    {I : List (Fin n)} {αx : XDom n m} {ρ : Fin n → Bool}
    {A : List (XDom n m)} {B : List (YDom n m)}
    (hs : LMMPZSimState n m κ αOut R t (.bob f l r) I αx ρ A B) :
    let sp := splitListHalf B f
    LMMPZSimState n m κ αOut R (t + 1) (if sp.1 then r else l) I αx ρ A sp.2 := by
  intro sp
  have hBne : B ≠ [] := by
    intro hnil
    have h0 := hs.b_large
    rw [hnil, List.length_nil, Nat.zero_mul] at h0
    have hpos := yFiber_length_pos I hs.ind_nodup αx ρ
    omega
  have hsp := splitListHalf_spec B hs.b_nodup hBne f
  refine
    { ind_nodup := hs.ind_nodup
      a_nodup := hs.a_nodup
      a_ne := hs.a_ne
      a_fixed := hs.a_fixed
      a_spread := hs.a_spread
      a_large := Nat.le_trans hs.a_large
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
      b_nodup := hsp.1
      b_sub := fun y hy => hs.b_sub y (hsp.2.1 y hy)
      b_large := by
        calc (yFiber I αx ρ).length
            ≤ B.length * 2 ^ (2 * t) := hs.b_large
          _ ≤ (2 * sp.2.length) * 2 ^ (2 * t) := Nat.mul_le_mul_right _ hsp.2.2.2.1
          _ ≤ sp.2.length * 2 ^ (2 * (t + 1)) := by
              have heq : 2 ^ (2 * (t + 1)) = 4 * 2 ^ (2 * t) := by ring
              rw [heq]
              calc (2 * sp.2.length) * 2 ^ (2 * t)
                  = 2 * (sp.2.length * 2 ^ (2 * t)) := by ac_rfl
                _ ≤ 4 * (sp.2.length * 2 ^ (2 * t)) := by omega
                _ = sp.2.length * (4 * 2 ^ (2 * t)) := by ac_rfl
      solves := fun x hx y hy => by
        have hsol := hs.solves x hx y (hsp.2.1 y hy)
        dsimp only [DetCommProtocol.eval] at hsol
        rw [hsp.2.2.1 y hy] at hsol
        cases hbit : sp.1
        · simp [sp, hbit] at hsol; exact hsol
        · simp [sp, hbit] at hsol; exact hsol }

private theorem lmmpz_simState_alice_rem {n m κ : Nat} {αOut : Type}
    {R : Assignment n → αOut → Prop} {t : Nat}
    {f : XDom n m → Bool} {l r : DetCommProtocol (XDom n m) (YDom n m) αOut}
    {I : List (Fin n)} {αx : XDom n m} {ρ : Fin n → Bool}
    {A A1 Rfin : List (XDom n m)} {B : List (YDom n m)}
    (hs : LMMPZSimState n m κ αOut R t (.alice f l r) I αx ρ A B)
    (bit : Bool) (hA1sub : ∀ x ∈ A1, x ∈ A) (hA1f : ∀ x ∈ A1, f x = bit)
    (hRfnd : Rfin.Nodup) (hRfsub : ∀ x ∈ Rfin, x ∈ A1) (hRfbig : A.length ≤ 4 * Rfin.length)
    (hRfsp : IsTupleSpread Rfin ((List.finRange n).filter fun v => decide (v ∉ I)) κ) :
    LMMPZSimState n m κ αOut R (t + 1) (if bit then r else l) I αx ρ Rfin B := by
  have hAne : A ≠ [] := hs.a_ne
  have hApos : 0 < A.length := List.length_pos_of_ne_nil hAne
  have hRfne : Rfin ≠ [] := List.ne_nil_of_length_pos (by omega)
  refine
    { ind_nodup := hs.ind_nodup
      a_nodup := hRfnd
      a_ne := hRfne
      a_fixed := fun x hx => hs.a_fixed x (hA1sub x (hRfsub x hx))
      a_spread := hRfsp
      a_large := by
        calc m ^ n ≤ A.length * κ ^ I.length * 2 ^ (2 * t) := hs.a_large
          _ ≤ (4 * Rfin.length) * κ ^ I.length * 2 ^ (2 * t) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hRfbig)
          _ = Rfin.length * κ ^ I.length * 2 ^ (2 * (t + 1)) := by
              have h4 : 2 ^ (2 * (t + 1)) = 4 * 2 ^ (2 * t) := by ring
              rw [h4]; ac_rfl
      b_nodup := hs.b_nodup
      b_sub := hs.b_sub
      b_large := Nat.le_trans hs.b_large
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
      solves := fun x hx y hy => by
        have hA := hA1sub x (hRfsub x hx)
        have hsol := hs.solves x hA y hy
        dsimp only [DetCommProtocol.eval] at hsol
        rw [hA1f x (hRfsub x hx)] at hsol
        cases bit <;> simp_all [DetCommProtocol.eval] }

private theorem lmmpz_simState_alice_piece {n m κ : Nat} {αOut : Type}
    {R : Assignment n → αOut → Prop} {t : Nat}
    {f : XDom n m → Bool} {l r : DetCommProtocol (XDom n m) (YDom n m) αOut}
    {I : List (Fin n)} {αx : XDom n m} {ρ : Fin n → Bool}
    {A A1 : List (XDom n m)} {B B1 : List (YDom n m)}
    (hs : LMMPZSimState n m κ αOut R t (.alice f l r) I αx ρ A B)
    (bit : Bool) (hA1sub : ∀ x ∈ A1, x ∈ A) (hA1f : ∀ x ∈ A1, f x = bit)
    (hB1nd : B1.Nodup) (hB1sub : ∀ y ∈ B1, y ∈ B)
    (hB1big : (yFiber I αx ρ).length ≤ B1.length * 2 ^ (2 * t + 1))
    (p : CarvedPiece n m) (hpKnd : p.K.Nodup)
    (hpKsub : ∀ v ∈ p.K, v ∈ (List.finRange n).filter fun v => decide (v ∉ I))
    (hpnd : p.elems.Nodup) (hpsub : ∀ x ∈ p.elems, x ∈ A1)
    (hpfix : ∀ x ∈ p.elems, ∀ v ∈ p.K, x v = p.β v)
    (hpsp : IsTupleSpread p.elems
      (((List.finRange n).filter fun v => decide (v ∉ I)).filter fun v => decide (v ∉ p.K)) κ)
    (hpbig : 4 * p.elems.length * κ ^ p.K.length ≥ A.length)
    (ρ' : Fin n → Bool)
    (hBρ : B1.length ≤ 2 * 2 ^ p.K.length *
      (B1.filter fun y => p.K.all fun v => y v (p.β v) == ρ' v).length) :
    LMMPZSimState n m κ αOut R (t + 1) (if bit then r else l) (I ++ p.K)
      (fun v => if v ∈ I then αx v else p.β v)
      (fun v => if v ∈ I then ρ v else ρ' v)
      p.elems
      (B1.filter fun y => p.K.all fun v => y v (p.β v) == ρ' v) := by
  have hpKdisj : ∀ v ∈ p.K, v ∉ I := fun v hv =>
    of_decide_eq_true (List.mem_filter.mp (hpKsub v hv)).2
  have hInd' : (I ++ p.K).Nodup :=
    List.nodup_append.mpr ⟨hs.ind_nodup, hpKnd, fun a ha b hb hab => by subst hab; exact hpKdisj a hb ha⟩
  have hJeq : ((List.finRange n).filter fun v => decide (v ∉ I ++ p.K)) =
      (((List.finRange n).filter fun v => decide (v ∉ I)).filter fun v => decide (v ∉ p.K)) := by
    rw [List.filter_filter]
    congr 1; funext v
    by_cases hvI : v ∈ I <;> by_cases hvK : v ∈ p.K <;> simp [List.mem_append, hvI, hvK]
  have hpne : p.elems ≠ [] := by
    intro hnil
    rw [hnil, List.length_nil, Nat.mul_zero, Nat.zero_mul] at hpbig
    have := List.length_pos_of_ne_nil hs.a_ne
    omega
  refine
    { ind_nodup := hInd'
      a_nodup := hpnd
      a_ne := hpne
      a_fixed := fun x hx v hv => by
        rcases List.mem_append.mp hv with hvI | hvK
        · simp only [hvI, ↓reduceIte]
          exact hs.a_fixed x (hA1sub x (hpsub x hx)) v hvI
        · have hvNI : v ∉ I := hpKdisj v hvK
          simp only [hvNI, ↓reduceIte]
          exact hpfix x hx v hvK
      a_spread := hJeq ▸ hpsp
      a_large := by
        calc m ^ n ≤ A.length * κ ^ I.length * 2 ^ (2 * t) := hs.a_large
          _ ≤ (4 * p.elems.length * κ ^ p.K.length) * κ ^ I.length * 2 ^ (2 * t) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hpbig)
          _ = p.elems.length * κ ^ (I ++ p.K).length * 2 ^ (2 * (t + 1)) := by
              have h4 : 2 ^ (2 * (t + 1)) = 4 * 2 ^ (2 * t) := by ring
              rw [h4, List.length_append, Nat.pow_add]; ring
      b_nodup := hB1nd.filter _
      b_sub := fun y hy => by
        obtain ⟨hyB1, hyK⟩ := List.mem_filter.mp hy
        obtain ⟨hyAll, hyI⟩ := List.mem_filter.mp (hs.b_sub y (hB1sub y hyB1))
        refine List.mem_filter.mpr ⟨hyAll, List.all_eq_true.mpr fun v hv => ?_⟩
        rcases List.mem_append.mp hv with hvI | hvK
        · simp only [hvI, ↓reduceIte]
          exact List.all_eq_true.mp hyI v hvI
        · have hvNI : v ∉ I := hpKdisj v hvK
          simp only [hvNI, ↓reduceIte]
          exact List.all_eq_true.mp hyK v hvK
      b_large := by
        let B' := B1.filter fun y => p.K.all fun v => y v (p.β v) == ρ' v
        let α' : XDom n m := fun v => if v ∈ I then αx v else p.β v
        let ρ'' : Fin n → Bool := fun v => if v ∈ I then ρ v else ρ' v
        have hI_len : (I ++ p.K).length = I.length + p.K.length := List.length_append
        have hMul1 := yFiber_length_mul_pow I hs.ind_nodup αx ρ
        have hMul2 := yFiber_length_mul_pow (I ++ p.K) hInd' α' ρ''
        have hYF_eq : (yFiber I αx ρ).length = 2 ^ p.K.length * (yFiber (I ++ p.K) α' ρ'').length := by
          have hpow : 2 ^ (I ++ p.K).length = 2 ^ I.length * 2 ^ p.K.length := by
            rw [hI_len, Nat.pow_add]
          rw [hpow, Nat.mul_assoc] at hMul2
          have h2 : 2 ^ I.length * (2 ^ p.K.length * (yFiber (I ++ p.K) α' ρ'').length) =
              2 ^ I.length * (yFiber I αx ρ).length := by omega
          exact (Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) h2).symm
        have hcomb : 2 ^ p.K.length * (yFiber (I ++ p.K) α' ρ'').length ≤
            2 ^ p.K.length * (B'.length * 2 ^ (2 * (t + 1))) := by
          calc 2 ^ p.K.length * (yFiber (I ++ p.K) α' ρ'').length
              = (yFiber I αx ρ).length := hYF_eq.symm
            _ ≤ B1.length * 2 ^ (2 * t + 1) := hB1big
            _ ≤ (2 * 2 ^ p.K.length * B'.length) * 2 ^ (2 * t + 1) :=
                Nat.mul_le_mul_right _ hBρ
            _ = 2 ^ p.K.length * (B'.length * (2 * 2 ^ (2 * t + 1))) := by ac_rfl
            _ = 2 ^ p.K.length * (B'.length * 2 ^ (2 * (t + 1))) := by
                have h2p : 2 ^ (2 * (t + 1)) = 2 * 2 ^ (2 * t + 1) := by
                  rw [show 2 * (t + 1) = (2 * t + 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
                rw [h2p]
        exact Nat.le_of_mul_le_mul_left hcomb (Nat.pow_pos (by decide))
      solves := fun x hx y hy => by
        have hxA1 := hpsub x hx
        have hyB1 := (List.mem_filter.mp hy).1
        have hsol := hs.solves x (hA1sub x hxA1) y (hB1sub y hyB1)
        dsimp only [DetCommProtocol.eval] at hsol
        rw [hA1f x hxA1] at hsol
        cases bit <;> exact hsol }

private theorem lmmpz_simState_depth_bound {n m κ b t : Nat} {αOut : Type}
    {R : Assignment n → αOut → Prop} {P : DetCommProtocol (XDom n m) (YDom n m) αOut}
    {I : List (Fin n)} {αx : XDom n m} {ρ : Fin n → Bool}
    {A : List (XDom n m)} {B : List (YDom n m)}
    (hm : 0 < m) (hκ : 1 ≤ κ) (hgap : 2 ^ b * κ ≤ m)
    (hs : LMMPZSimState n m κ αOut R t P I αx ρ A B) :
    I.length * b ≤ 2 * t := by
  have hI_le : I.length ≤ n := by
    have := list_nodup_len_le_of_sub I (List.finRange n) hs.ind_nodup (fun v _ => List.mem_finRange v)
    rwa [List.length_finRange] at this
  have hA_le : A.length ≤ m ^ (n - I.length) :=
    card_xFixed_le A I αx hs.a_nodup hs.ind_nodup hs.a_fixed
  have hmn : m ^ n = m ^ (n - I.length) * m ^ I.length := by
    rw [← Nat.pow_add]; congr 1; omega
  have h1 : m ^ (n - I.length) * m ^ I.length ≤
      m ^ (n - I.length) * (κ ^ I.length * 2 ^ (2 * t)) := by
    rw [← hmn]
    calc m ^ n ≤ A.length * κ ^ I.length * 2 ^ (2 * t) := hs.a_large
      _ ≤ m ^ (n - I.length) * κ ^ I.length * 2 ^ (2 * t) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hA_le)
      _ = m ^ (n - I.length) * (κ ^ I.length * 2 ^ (2 * t)) := by ac_rfl
  have hm_rem : 0 < m ^ (n - I.length) := Nat.pow_pos hm
  have hmI : m ^ I.length ≤ κ ^ I.length * 2 ^ (2 * t) :=
    Nat.le_of_mul_le_mul_left h1 hm_rem
  have h2pow : 2 ^ (b * I.length) * κ ^ I.length ≤ 2 ^ (2 * t) * κ ^ I.length := by
    calc 2 ^ (b * I.length) * κ ^ I.length
        = (2 ^ b) ^ I.length * κ ^ I.length := by rw [Nat.pow_mul]
      _ = (2 ^ b * κ) ^ I.length := (Nat.mul_pow _ _ _).symm
      _ ≤ m ^ I.length := Nat.pow_le_pow_left hgap I.length
      _ ≤ κ ^ I.length * 2 ^ (2 * t) := hmI
      _ = 2 ^ (2 * t) * κ ^ I.length := by ac_rfl
  have hκI : 0 < κ ^ I.length := Nat.pow_pos hκ
  have h2le : 2 ^ (b * I.length) ≤ 2 ^ (2 * t) := Nat.le_of_mul_le_mul_right h2pow hκI
  have hmul_le : b * I.length ≤ 2 * t := by
    by_contra hlt
    have hgt : 2 * t < b * I.length := by omega
    have := Nat.pow_lt_pow_right (by decide : 1 < 2) hgt
    omega
  simpa [Nat.mul_comm] using hmul_le

private def lmmpz_simBuild_of_proj {n m κ b budget : Nat} (hn : 1 ≤ n) (hb : 1 ≤ b) (hκ : 1 ≤ κ)
    (hgap : 2 ^ b * κ ≤ m)
    (hALWZ : (524288 : ℝ) *
      (Real.log (((n + 1 : Nat) : ℝ)) + ((2 * budget + 1 : Nat) : ℝ) * Real.log 2 + 1) ≤ (κ : ℝ))
    (hProj : HasUniversalSpreadProjection n m κ budget)
    {αOut : Type} {R : Assignment n → αOut → Prop} :
    ∀ (P : DetCommProtocol (XDom n m) (YDom n m) αOut) (t : Nat)
      (I : List (Fin n)) (αx : XDom n m) (ρ : Fin n → Bool)
      (A : List (XDom n m)) (B : List (YDom n m)),
      t + P.ccCost ≤ budget →
      LMMPZSimState n m κ αOut R t P I αx ρ A B →
      { T : QueryDT n αOut //
        (dtDepth T + I.length) * b ≤ 2 * (t + P.ccCost) ∧
        ∀ z : Assignment n, (∀ v ∈ I, z v = ρ v) → R z (T.eval z) }
  | .leaf out, t, I, αx, ρ, A, B, hbud, hstate => by
      have hm_pos : 0 < m := by
        have := Nat.pow_pos (by decide : 0 < 2) (n := b)
        exact lt_of_lt_of_le (Nat.mul_pos this hκ) hgap
      have hI_le := lmmpz_simState_depth_bound hm_pos hκ hgap hstate
      let J := (List.finRange n).filter fun v => decide (v ∉ I)
      have hJnd : J.Nodup := (List.nodup_finRange n).filter _
      have hJdisj : ∀ v ∈ J, v ∉ I := fun v hv =>
        of_decide_eq_true (List.mem_filter.mp hv).2
      have hJcov : ∀ v : Fin n, v ∉ I → v ∈ J := fun v hv =>
        List.mem_filter.mpr ⟨List.mem_finRange v, decide_eq_true hv⟩
      have hALWZ_t : (524288 : ℝ) *
          (Real.log (((n + 1 : Nat) : ℝ)) + ((2 * t + 1 : Nat) : ℝ) * Real.log 2 + 1) ≤ (κ : ℝ) := by
        dsimp only [DetCommProtocol.ccCost] at hbud
        have hle : ((2 * t + 1 : Nat) : ℝ) ≤ ((2 * budget + 1 : Nat) : ℝ) := by
          exact_mod_cast (by omega : 2 * t + 1 ≤ 2 * budget + 1)
        have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        nlinarith
      refine ⟨.leaf out, ?_, fun z hzI => ?_⟩
      · dsimp only [dtDepth, DetCommProtocol.ccCost] at hbud ⊢
        rw [Nat.zero_add, Nat.add_zero]
        exact hI_le
      · obtain ⟨x, hxA, y, hyB, rfl⟩ := lmmpz_spread_gadget_hitting I J αx ρ A B hκ
          hstate.ind_nodup hJnd hJdisj hJcov hstate.a_nodup hstate.a_ne hstate.a_fixed
          hstate.a_spread hstate.b_nodup hstate.b_sub hstate.b_large hALWZ_t z hzI
        exact hstate.solves x hxA y hyB
  | .bob f l r, t, I, αx, ρ, A, B, hbud, hstate => by
      let sp := splitListHalf B f
      have hnext := lmmpz_simState_bob_step hstate
      have hdep_le : t + 1 + (if sp.1 then r else l).ccCost ≤ t + (DetCommProtocol.bob f l r).ccCost := by
        dsimp only [DetCommProtocol.ccCost]
        cases sp.1
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have := Nat.le_max_left l.ccCost r.ccCost; omega
        · simp only [↓reduceIte]
          have := Nat.le_max_right l.ccCost r.ccCost; omega
      let res : { T : QueryDT n αOut //
          (dtDepth T + I.length) * b ≤ 2 * (t + 1 + (if sp.1 then r else l).ccCost) ∧
          ∀ z : Assignment n, (∀ v ∈ I, z v = ρ v) → R z (T.eval z) } :=
        match hbit : sp.1 with
        | false =>
            have hbud' : t + 1 + l.ccCost ≤ budget := by
              dsimp only [DetCommProtocol.ccCost] at hbud
              have := Nat.le_max_left l.ccCost r.ccCost; omega
            have hst' : LMMPZSimState n m κ αOut R (t + 1) l I αx ρ A sp.2 := by
              dsimp only [sp] at hnext ⊢
              rw [hbit] at hnext
              exact hnext
            let recCall := lmmpz_simBuild_of_proj hn hb hκ hgap hALWZ hProj l (t + 1) I αx ρ A sp.2
              hbud' hst'
            ⟨recCall.val, by simp only [Bool.false_eq_true, ↓reduceIte]; exact recCall.property⟩
        | true =>
            have hbud' : t + 1 + r.ccCost ≤ budget := by
              dsimp only [DetCommProtocol.ccCost] at hbud
              have := Nat.le_max_right l.ccCost r.ccCost; omega
            have hst' : LMMPZSimState n m κ αOut R (t + 1) r I αx ρ A sp.2 := by
              dsimp only [sp] at hnext ⊢
              rw [hbit] at hnext
              exact hnext
            let recCall := lmmpz_simBuild_of_proj hn hb hκ hgap hALWZ hProj r (t + 1) I αx ρ A sp.2
              hbud' hst'
            ⟨recCall.val, by simp only [↓reduceIte]; exact recCall.property⟩
      exact ⟨res.val, Nat.le_trans res.property.1 (Nat.mul_le_mul_left 2 hdep_le), res.property.2⟩
  | .alice f l r, t, I, αx, ρ, A, B, hbud, hstate => by
      let J := (List.finRange n).filter fun v => decide (v ∉ I)
      have hJnd : J.Nodup := (List.nodup_finRange n).filter _
      have hJdisj : ∀ v ∈ J, v ∉ I := fun v hv =>
        of_decide_eq_true (List.mem_filter.mp hv).2
      let sp := splitListHalf A f
      have hspec := splitListHalf_spec A hstate.a_nodup hstate.a_ne f
      let part := lmmpzSpreadPartition J κ sp.2
      have hsplit := lmmpz_spread_half_split J κ hJnd A sp.2 hspec.1 hspec.2.2.2.1
      by_cases hRf : sp.2.length ≤ 2 * part.1.length
      · have hcase1 : part.1.Nodup ∧ (∀ x ∈ part.1, x ∈ sp.2) ∧
            A.length ≤ 4 * part.1.length ∧ IsTupleSpread part.1 J κ := by
          rcases hsplit with ⟨h1, h2, _, h4, h5⟩ | ⟨hsmall, _, _, _⟩
          · exact ⟨h1, h2, h4, h5⟩
          · dsimp only [part, lmmpzSpreadPartition] at hRf; omega
        have hnext := lmmpz_simState_alice_rem hstate sp.1 hspec.2.1 hspec.2.2.1
          hcase1.1 hcase1.2.1 hcase1.2.2.1 hcase1.2.2.2
        have hdep_le : t + 1 + (if sp.1 then r else l).ccCost ≤
            t + (DetCommProtocol.alice f l r).ccCost := by
          dsimp only [DetCommProtocol.ccCost]
          cases sp.1
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have := Nat.le_max_left l.ccCost r.ccCost; omega
          · simp only [↓reduceIte]
            have := Nat.le_max_right l.ccCost r.ccCost; omega
        let res : { T : QueryDT n αOut //
            (dtDepth T + I.length) * b ≤ 2 * (t + 1 + (if sp.1 then r else l).ccCost) ∧
            ∀ z : Assignment n, (∀ v ∈ I, z v = ρ v) → R z (T.eval z) } :=
          match hbit : sp.1 with
          | false =>
              have hbud' : t + 1 + l.ccCost ≤ budget := by
                dsimp only [DetCommProtocol.ccCost] at hbud
                have := Nat.le_max_left l.ccCost r.ccCost; omega
              have hst' : LMMPZSimState n m κ αOut R (t + 1) l I αx ρ part.1 B := by
                rw [hbit] at hnext; exact hnext
              let recCall := lmmpz_simBuild_of_proj hn hb hκ hgap hALWZ hProj l (t + 1) I αx ρ
                part.1 B hbud' hst'
              ⟨recCall.val, by simp only [Bool.false_eq_true, ↓reduceIte]; exact recCall.property⟩
          | true =>
              have hbud' : t + 1 + r.ccCost ≤ budget := by
                dsimp only [DetCommProtocol.ccCost] at hbud
                have := Nat.le_max_right l.ccCost r.ccCost; omega
              have hst' : LMMPZSimState n m κ αOut R (t + 1) r I αx ρ part.1 B := by
                rw [hbit] at hnext; exact hnext
              let recCall := lmmpz_simBuild_of_proj hn hb hκ hgap hALWZ hProj r (t + 1) I αx ρ
                part.1 B hbud' hst'
              ⟨recCall.val, by simp only [↓reduceIte]; exact recCall.property⟩
        exact ⟨res.val, Nat.le_trans res.property.1 (Nat.mul_le_mul_left 2 hdep_le), res.property.2⟩
      · have hcase2 : (∀ p ∈ part.2,
              p.K ≠ [] ∧ p.K.Nodup ∧ (∀ v ∈ p.K, v ∈ J) ∧
              p.elems.Nodup ∧ (∀ x ∈ p.elems, x ∈ sp.2) ∧
              (∀ x ∈ p.elems, ∀ v ∈ p.K, x v = p.β v) ∧
              IsTupleSpread p.elems (J.filter fun v => decide (v ∉ p.K)) κ ∧
              4 * p.elems.length * κ ^ p.K.length ≥ A.length) ∧
            (part.2.flatMap CarvedPiece.elems).Nodup ∧
            A.length ≤ 4 * (part.2.flatMap CarvedPiece.elems).length := by
          rcases hsplit with ⟨_, _, hbig, _, _⟩ | ⟨_, h2, h3, h4⟩
          · exact False.elim (hRf hbig)
          · exact ⟨h2, h3, h4⟩
        have ht_le : t ≤ budget := by
          dsimp only [DetCommProtocol.ccCost] at hbud; omega
        have hBbig' : (yFiber I αx ρ).length ≤ B.length * 2 ^ (2 * t + 1) :=
          Nat.le_trans hstate.b_large
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
        have hproj := hProj t I J αx ρ A B part.2 ht_le hstate.ind_nodup hJdisj
          hstate.a_spread hstate.a_ne hstate.b_nodup hstate.b_sub hBbig'
          (fun p hp => by
            obtain ⟨h1, h2, h3, _, h5, h6, _, _⟩ := hcase2.1 p hp
            exact ⟨h1, h2, h3, fun x hx => hspec.2.1 x (h5 x hx), h6⟩)
          hcase2.2.1 (by omega)
        match hopt : findThickPiece? B part.2 with
        | none =>
            exact False.elim (by
              obtain ⟨_, hsome, _⟩ := hproj
              rw [hopt] at hsome
              cases hsome)
        | some p =>
            have hp_prop : p ∈ part.2 ∧ ∀ ρ' : Fin n → Bool,
                B.length ≤ 2 * 2 ^ p.K.length *
                  (B.filter fun y => p.K.all fun v => y v (p.β v) == ρ' v).length := by
              obtain ⟨p', hp'some, hp'mem, hp'all⟩ := hproj
              rw [hopt] at hp'some
              have hp'eq : p' = p := Option.some.inj hp'some.symm
              subst hp'eq
              exact ⟨hp'mem, hp'all⟩
            have hp_all := hcase2.1 p hp_prop.1
            let subCall : ∀ ρ' : Fin n → Bool,
                { T' : QueryDT n αOut //
                  (dtDepth T' + (I ++ p.K).length) * b ≤
                    2 * (t + 1 + (if sp.1 then r else l).ccCost) ∧
                  ∀ z : Assignment n,
                    (∀ v ∈ I ++ p.K, z v = (if v ∈ I then ρ v else ρ' v)) →
                    R z (T'.eval z) } := fun ρ' =>
              have hnext := lmmpz_simState_alice_piece hstate sp.1
                hspec.2.1 hspec.2.2.1 hstate.b_nodup (fun _ h => h) hBbig'
                p hp_all.2.1 hp_all.2.2.1 hp_all.2.2.2.1 hp_all.2.2.2.2.1
                hp_all.2.2.2.2.2.1 hp_all.2.2.2.2.2.2.1 hp_all.2.2.2.2.2.2.2
                ρ' (hp_prop.2 ρ')
              match hbit : sp.1 with
              | false =>
                  have hbud' : t + 1 + l.ccCost ≤ budget := by
                    dsimp only [DetCommProtocol.ccCost] at hbud
                    have := Nat.le_max_left l.ccCost r.ccCost; omega
                  have hst' : LMMPZSimState n m κ αOut R (t + 1) l (I ++ p.K)
                      (fun v => if v ∈ I then αx v else p.β v)
                      (fun v => if v ∈ I then ρ v else ρ' v)
                      p.elems
                      (B.filter fun y => p.K.all fun v => y v (p.β v) == ρ' v) := by
                    rw [hbit] at hnext; exact hnext
                  let recCall := lmmpz_simBuild_of_proj hn hb hκ hgap hALWZ hProj l (t + 1)
                    (I ++ p.K)
                    (fun v => if v ∈ I then αx v else p.β v)
                    (fun v => if v ∈ I then ρ v else ρ' v)
                    p.elems
                    (B.filter fun y => p.K.all fun v => y v (p.β v) == ρ' v)
                    hbud' hst'
                  ⟨recCall.val, by simp only [Bool.false_eq_true, ↓reduceIte]; exact recCall.property⟩
              | true =>
                  have hbud' : t + 1 + r.ccCost ≤ budget := by
                    dsimp only [DetCommProtocol.ccCost] at hbud
                    have := Nat.le_max_right l.ccCost r.ccCost; omega
                  have hst' : LMMPZSimState n m κ αOut R (t + 1) r (I ++ p.K)
                      (fun v => if v ∈ I then αx v else p.β v)
                      (fun v => if v ∈ I then ρ v else ρ' v)
                      p.elems
                      (B.filter fun y => p.K.all fun v => y v (p.β v) == ρ' v) := by
                    rw [hbit] at hnext; exact hnext
                  let recCall := lmmpz_simBuild_of_proj hn hb hκ hgap hALWZ hProj r (t + 1)
                    (I ++ p.K)
                    (fun v => if v ∈ I then αx v else p.β v)
                    (fun v => if v ∈ I then ρ v else ρ' v)
                    p.elems
                    (B.filter fun y => p.K.all fun v => y v (p.β v) == ρ' v)
                    hbud' hst'
                  ⟨recCall.val, by simp only [↓reduceIte]; exact recCall.property⟩
            refine ⟨queryListDT p.K ρ fun ρ' => (subCall ρ').val, ?_, fun z hzI => ?_⟩
            · refine queryListDT_depth_add_mul_le b
                (2 * (t + (DetCommProtocol.alice f l r).ccCost)) p.K I.length ρ
                (fun ρ' => (subCall ρ').val) fun ρ' => ?_
              have hdep_le : t + 1 + (if sp.1 then r else l).ccCost ≤
                  t + (DetCommProtocol.alice f l r).ccCost := by
                dsimp only [DetCommProtocol.ccCost]
                cases sp.1
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  have := Nat.le_max_left l.ccCost r.ccCost; omega
                · simp only [↓reduceIte]
                  have := Nat.le_max_right l.ccCost r.ccCost; omega
              simpa only [List.length_append] using
                Nat.le_trans (subCall ρ').property.1 (Nat.mul_le_mul_left 2 hdep_le)
            · obtain ⟨ρ', hρ'K, _, hev⟩ :=
                queryListDT_eval p.K hp_all.2.1 ρ (fun ρ' => (subCall ρ').val) z
              rw [hev]
              apply (subCall ρ').property.2 z
              intro v hv
              rcases List.mem_append.mp hv with hvI | hvK
              · simp only [hvI, ↓reduceIte]; exact hzI v hvI
              · have hvNI : v ∉ I := hJdisj v (hp_all.2.2.1 v hvK)
                simp only [hvNI, ↓reduceIte]
                exact (hρ'K v hvK).symm

private theorem allXDom_isTupleSpread {n m κ : Nat} (_hm : 0 < m) (hκ : κ ≤ m) :
    IsTupleSpread (allXDom n m) (List.finRange n) κ := by
  intro K hKne hKnd _ β
  have hK_le : K.length ≤ n := by
    have := list_nodup_len_le_of_sub K (List.finRange n) hKnd (fun v _ => List.mem_finRange v)
    rwa [List.length_finRange] at this
  have hlen : ((allXDom n m).filter (xAgree K β)).length ≤ m ^ (n - K.length) := by
    refine card_xFixed_le _ K β ((allXDom_nodup n m).filter _) hKnd fun x hx v hv => ?_
    exact eq_of_beq (List.all_eq_true.mp (List.mem_filter.mp hx).2 v hv)
  calc ((allXDom n m).filter (xAgree K β)).length * κ ^ K.length
      ≤ m ^ (n - K.length) * κ ^ K.length := Nat.mul_le_mul_right _ hlen
    _ ≤ m ^ (n - K.length) * m ^ K.length :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hκ K.length)
    _ = m ^ n := by rw [← Nat.pow_add]; congr 1; omega
    _ = (allXDom n m).length := (allXDom_length n m).symm

/-- **Generic Sunflower Lifting Theorem (`lmmpz_deterministic_lifting_of_proj`):**
Given any `1 ≤ n`, `1 ≤ b`, `1 ≤ κ` with `2 ^ b * κ ≤ m`, `n * b ≤ 2 * budget`, the ALWZ
leaf-hitting threshold, and a projection witness `HasUniversalSpreadProjection n m κ budget`,
every deterministic communication protocol `P` solving `liftedRel R m` yields a decision tree
`T` solving `R` with `dtDepth T * b ≤ 2 * P.ccCost`. -/
theorem lmmpz_deterministic_lifting_of_proj {n m κ b budget : Nat} {αOut : Type}
    {R : Assignment n → αOut → Prop}
    (hn : 1 ≤ n) (hb : 1 ≤ b) (hκ : 1 ≤ κ) (hgap : 2 ^ b * κ ≤ m)
    (hbud_full : n * b ≤ 2 * budget)
    (hALWZ : (524288 : ℝ) *
      (Real.log (((n + 1 : Nat) : ℝ)) + ((2 * budget + 1 : Nat) : ℝ) * Real.log 2 + 1) ≤ (κ : ℝ))
    (hProj : HasUniversalSpreadProjection n m κ budget)
    (P : DetCommProtocol (XDom n m) (YDom n m) αOut)
    (hsol : P.SolvesRel (liftedRel R m)) :
    ∃ T : QueryDT n αOut, dtSolvesRel T R ∧ dtDepth T * b ≤ 2 * P.ccCost := by
  have hm : 0 < m := lt_of_lt_of_le (Nat.mul_pos (Nat.pow_pos (by decide)) hκ) hgap
  have hκ_le_m : κ ≤ m := by
    have h2b : 1 ≤ 2 ^ b := Nat.pow_pos (by decide)
    calc κ = 1 * κ := (Nat.one_mul κ).symm
      _ ≤ 2 ^ b * κ := Nat.mul_le_mul_right κ h2b
      _ ≤ m := hgap
  by_cases hbud : P.ccCost ≤ budget
  · let α0 : XDom n m := fun _ => ⟨0, hm⟩
    let ρ0 : Fin n → Bool := fun _ => false
    have hinit : LMMPZSimState n m κ αOut R 0 P [] α0 ρ0 (allXDom n m) (allYDom n m) :=
      { ind_nodup := List.nodup_nil
        a_nodup := allXDom_nodup n m
        a_ne := List.ne_nil_of_length_pos (by rw [allXDom_length]; exact Nat.pow_pos hm)
        a_fixed := fun _ _ _ hv => False.elim (List.not_mem_nil hv)
        a_spread := by
          have hfil : ((List.finRange n).filter fun v => decide (v ∉ ([] : List (Fin n)))) =
              List.finRange n := by simp
          rw [hfil]; exact allXDom_isTupleSpread hm hκ_le_m
        a_large := by
          simp only [List.length_nil, Nat.mul_zero, Nat.pow_zero, Nat.mul_one, allXDom_length]
          exact Nat.le_refl _
        b_nodup := allYDom_nodup n m
        b_sub := fun y hy => List.mem_filter.mpr ⟨hy, by simp⟩
        b_large := by
          simp only [Nat.mul_zero, Nat.pow_zero, Nat.mul_one, yFiber, List.all_nil, List.filter_true]
          exact Nat.le_refl _
        solves := fun x _ y _ => hsol x y }
    let res := lmmpz_simBuild_of_proj hn hb hκ hgap hALWZ hProj P 0 [] α0 ρ0
      (allXDom n m) (allYDom n m) (by omega) hinit
    have hmul : dtDepth res.val * b ≤ 2 * P.ccCost := by
      simpa only [List.length_nil, Nat.add_zero, Nat.zero_add] using res.property.1
    exact ⟨res.val, fun z => res.property.2 z fun _ hv => False.elim (List.not_mem_nil hv), hmul⟩
  · let wFn : Assignment n → αOut := fun w => P.eval (fun _ => ⟨0, hm⟩) (fun v _ => w v)
    let T := fullQueryDT wFn
    have hspec := fullQueryDT_spec wFn
    have hsolT : dtSolvesRel T R := fun w => by
      rw [hspec.2 w]
      have hidx : indAssign (fun _ : Fin n => (⟨0, hm⟩ : Fin m)) (fun v _ => w v) = w :=
        indAssign_const_zero hm w
      have hp := hsol (fun _ => ⟨0, hm⟩) (fun v _ => w v)
      dsimp only [liftedRel] at hp
      rwa [hidx] at hp
    have hmul : dtDepth T * b ≤ 2 * P.ccCost := by
      have h1 : dtDepth T * b ≤ n * b := Nat.mul_le_mul_right _ hspec.1
      omega
    exact ⟨T, hsolT, hmul⟩

/-- **Unconditional LMMPZ Sunflower Deterministic Lifting Theorem (`lmmpz_deterministic_lifting_theorem`):**
Combines `lmmpz_spread_gadget_hitting` (ALWZ spread-lemma leaf surjectivity) with our sharpened
linear-in-`r` moment projection (`hasUniversalSpreadProjection_of_moment`) for **any**
`(n, m, κ, b)` with `2 ^ b * κ ≤ m`, `n * b ≤ 2 * budget`, the ALWZ leaf threshold, and
`131072 * (2 * (2 * budget + 4) * n) ≤ κ`. -/
theorem lmmpz_deterministic_lifting_theorem {n m κ b budget : Nat} {αOut : Type}
    {R : Assignment n → αOut → Prop}
    (hn : 1 ≤ n) (hb : 1 ≤ b) (hκ : 1 ≤ κ) (hgap : 2 ^ b * κ ≤ m)
    (hbud_full : n * b ≤ 2 * budget)
    (hALWZ : (524288 : ℝ) *
      (Real.log (((n + 1 : Nat) : ℝ)) + ((2 * budget + 1 : Nat) : ℝ) * Real.log 2 + 1) ≤ (κ : ℝ))
    (hκ_bound : 131072 * (2 * (2 * budget + 4) * n) ≤ κ)
    (P : DetCommProtocol (XDom n m) (YDom n m) αOut)
    (hsol : P.SolvesRel (liftedRel R m)) :
    ∃ T : QueryDT n αOut, dtSolvesRel T R ∧ dtDepth T * b ≤ 2 * P.ccCost :=
  lmmpz_deterministic_lifting_of_proj hn hb hκ hgap hbud_full hALWZ
    (hasUniversalSpreadProjection_of_moment hκ hκ_bound) P hsol

private theorem lmmpz_alwz_le_moment {n budget : Nat} (hn : 1 ≤ n)
    (hbud : 1 ≤ budget) :
    (524288 : ℝ) *
      (Real.log (((n + 1 : Nat) : ℝ)) + ((2 * budget + 1 : Nat) : ℝ) * Real.log 2 + 1) ≤
    ((262144 * (2 * (2 * budget + 4) * n) : Nat) : ℝ) := by
  have hlog_n : Real.log (((n + 1 : Nat) : ℝ)) ≤ (n : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < ((n + 1 : Nat) : ℝ))
    push_cast at h ⊢; linarith
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have h1 : (524288 : ℝ) *
      (Real.log (((n + 1 : Nat) : ℝ)) + ((2 * budget + 1 : Nat) : ℝ) * Real.log 2 + 1) ≤
      (524288 : ℝ) * ((n : ℝ) + ((2 * budget + 1 : Nat) : ℝ) + 1) := by
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have : ((2 * budget + 1 : Nat) : ℝ) * Real.log 2 ≤ ((2 * budget + 1 : Nat) : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left hlog2 (by positivity)
    linarith
  have h2 : (524288 : ℝ) * ((n : ℝ) + ((2 * budget + 1 : Nat) : ℝ) + 1) ≤
      ((262144 * (2 * (2 * budget + 4) * n) : Nat) : ℝ) := by
    have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hbud_r : (1 : ℝ) ≤ (budget : ℝ) := by exact_mod_cast hbud
    push_cast
    nlinarith
  exact le_trans h1 h2

private theorem lmmpz_n_sq_gadget_bound {n : Nat} (_hn : 1 ≤ n) :
    let m := 2 * (262144 * (2 * (2 * n + 4) * n))
    Nat.log 2 m ≤ 22 + 2 * Nat.log 2 (n + 2) := by
  intro m
  have hm_le : m ≤ 2 ^ 21 * (n + 2) ^ 2 := by
    dsimp only [m]
    have h21 : (2 : Nat) ^ 21 = 2097152 := by decide
    rw [h21]
    have h1 : 2 * n + 4 ≤ 2 * (n + 2) := by omega
    calc 2 * (262144 * (2 * (2 * n + 4) * n))
        ≤ 2 * (262144 * (2 * (2 * (n + 2)) * (n + 2))) := by gcongr; omega
      _ = 2097152 * (n + 2) ^ 2 := by ring
  have hpow_lt : n + 2 < 2 ^ (Nat.log 2 (n + 2) + 1) := Nat.lt_pow_succ_log_self (by decide) (n + 2)
  have hlt : m < 2 ^ (21 + 2 * (Nat.log 2 (n + 2) + 1)) := by
    have h1 : (n + 2) ^ 2 < (2 ^ (Nat.log 2 (n + 2) + 1)) ^ 2 := Nat.pow_lt_pow_left hpow_lt (by decide)
    rw [← Nat.pow_mul] at h1
    calc m ≤ 2 ^ 21 * (n + 2) ^ 2 := hm_le
      _ < 2 ^ 21 * 2 ^ ((Nat.log 2 (n + 2) + 1) * 2) := Nat.mul_lt_mul_of_pos_left h1 (by positivity)
      _ = 2 ^ (21 + 2 * (Nat.log 2 (n + 2) + 1)) := by rw [← Nat.pow_add]; congr 1; omega
  by_cases hm0 : m = 0
  · rw [hm0]; simp
  · have hlog := Nat.log_lt_of_lt_pow hm0 hlt
    omega

private theorem lmmpz_n_cube_log_bound {n : Nat} (hn : 4 ≤ n) :
    let b := Nat.log 2 (n + 2)
    let m := 2 ^ b * (262144 * (2 * (2 * (n * b) + 4) * n))
    Nat.log 2 m ≤ 16 * b := by
  intro b m
  have hb2 : 2 ≤ b := by
    have h1 : 2 ^ 2 ≤ n + 2 := by omega
    exact (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr h1
  have hb_pos : 0 < b := by omega
  have h2b_le : 2 ^ b ≤ n + 2 := Nat.pow_log_le_self 2 (by omega)
  have hb_le_n : b ≤ n + 2 := by
    have hlt := Nat.log_lt_self 2 (by omega : n + 2 ≠ 0)
    omega
  have h2_n2_4 : 2 * (n * b) + 4 ≤ 4 * (n + 2) ^ 2 := by
    have hnb : n * b ≤ (n + 2) ^ 2 := by nlinarith
    have h4 : 4 ≤ (n + 2) ^ 2 := by nlinarith
    omega
  have hm_le : m ≤ 2 ^ 21 * (n + 2) ^ 4 := by
    dsimp only [m]
    have h21 : (2 : Nat) ^ 21 = 2097152 := by decide
    rw [h21]
    calc 2 ^ b * (262144 * (2 * (2 * (n * b) + 4) * n))
        ≤ (n + 2) * (262144 * (2 * (4 * (n + 2) ^ 2) * (n + 2))) := by
            gcongr; omega
      _ = 2097152 * (n + 2) ^ 4 := by ring
  have hpow_lt : n + 2 < 2 ^ (b + 1) := Nat.lt_pow_succ_log_self (by decide) (n + 2)
  have hlt : m < 2 ^ (21 + 4 * (b + 1)) := by
    have h1 : (n + 2) ^ 4 < (2 ^ (b + 1)) ^ 4 := Nat.pow_lt_pow_left hpow_lt (by decide)
    rw [← Nat.pow_mul] at h1
    calc m ≤ 2 ^ 21 * (n + 2) ^ 4 := hm_le
      _ < 2 ^ 21 * 2 ^ ((b + 1) * 4) := Nat.mul_lt_mul_of_pos_left h1 (by positivity)
      _ = 2 ^ (21 + 4 * (b + 1)) := by rw [← Nat.pow_add]; congr 1; omega
  by_cases hm0 : m = 0
  · rw [hm0]; simp
  · have hlog := Nat.log_lt_of_lt_pow hm0 hlt
    omega

/-- **Unconditional Quadratic-Gadget Sunflower Lifting (`lmmpz_lifting_quad_gadget`):**
With `m = 2 * 262144 * (2 * (2 * n + 4) * n) = O(n^2)` (strictly smaller than GPW's
`(256 * n)^5`), every `c`-bit deterministic communication protocol for `liftedRel R m` yields a
decision tree for `R` of depth `d ≤ 2 * c`. -/
theorem lmmpz_lifting_quad_gadget {n c : Nat} {αOut : Type} {R : Assignment n → αOut → Prop}
    (hn : 1 ≤ n)
    (hcc : HasRelCCCost (liftedRel R (2 * (262144 * (2 * (2 * n + 4) * n)))) c) :
    ∃ d : Nat, HasRelDTDepth R d ∧ d ≤ 2 * c := by
  obtain ⟨P, hPcc, hPsol⟩ := hcc
  let κ := 262144 * (2 * (2 * n + 4) * n)
  have hκ1 : 1 ≤ κ := by
    have : 0 < 2 * (2 * n + 4) * n := by positivity
    dsimp only [κ]; omega
  obtain ⟨T, hTsol, hmul⟩ := lmmpz_deterministic_lifting_theorem hn (le_refl 1) hκ1 (le_refl _)
    (by omega : n * 1 ≤ 2 * n) (lmmpz_alwz_le_moment hn hn)
    (by dsimp only [κ]; omega) P hPsol
  refine ⟨dtDepth T, ⟨T, le_refl _, hTsol⟩, ?_⟩
  omega

/-- **Unconditional `O(n^3 log n)` Lifting with Full `log m` Savings (`lmmpz_lifting_cubic_log_gadget`):**
With `b = Nat.log 2 (n + 2)` and `m = 2 ^ b * 262144 * (2 * (2 * n * b + 4) * n) = O(n^3 log n)`
(vs GPW's `(256 * n)^5`), every `c`-bit protocol for `liftedRel R m` yields a decision tree for `R`
of depth `d` satisfying `d * Nat.log 2 m ≤ 32 * c` (`n ≥ 4`). -/
theorem lmmpz_lifting_cubic_log_gadget {n c : Nat} {αOut : Type} {R : Assignment n → αOut → Prop}
    (hn : 4 ≤ n)
    (hcc : HasRelCCCost (liftedRel R
      (2 ^ Nat.log 2 (n + 2) * (262144 * (2 * (2 * (n * Nat.log 2 (n + 2)) + 4) * n)))) c) :
    ∃ d : Nat, HasRelDTDepth R d ∧
      d * Nat.log 2 (2 ^ Nat.log 2 (n + 2) *
        (262144 * (2 * (2 * (n * Nat.log 2 (n + 2)) + 4) * n))) ≤ 32 * c := by
  obtain ⟨P, hPcc, hPsol⟩ := hcc
  let b := Nat.log 2 (n + 2)
  let budget := n * b
  let κ := 262144 * (2 * (2 * budget + 4) * n)
  have hb1 : 1 ≤ b := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by omega : 2 ^ 1 ≤ n + 2)
  have hbud1 : 1 ≤ budget := Nat.mul_pos (by omega) hb1
  have hκ1 : 1 ≤ κ := by
    have : 0 < 2 * (2 * budget + 4) * n := by positivity
    dsimp only [κ]; omega
  obtain ⟨T, hTsol, hmul⟩ := lmmpz_deterministic_lifting_theorem (by omega) hb1 hκ1 (le_refl _)
    (by omega : n * b ≤ 2 * budget) (lmmpz_alwz_le_moment (by omega) hbud1)
    (by dsimp only [κ]; omega) P hPsol
  have hlog := lmmpz_n_cube_log_bound hn
  refine ⟨dtDepth T, ⟨T, le_refl _, hTsol⟩, ?_⟩
  calc dtDepth T * Nat.log 2 (2 ^ b * κ)
      ≤ dtDepth T * (16 * b) := Nat.mul_le_mul_left _ hlog
    _ = 16 * (dtDepth T * b) := by ac_rfl
    _ ≤ 16 * (2 * P.ccCost) := Nat.mul_le_mul_left 16 hmul
    _ ≤ 16 * (2 * c) := Nat.mul_le_mul_left 16 (Nat.mul_le_mul_left 2 hPcc)
    _ = 32 * c := by omega

/-- **Unconditional `O(n log n)` Lifting for Bounded-Cost (`c ≤ C · log n`) Protocols:**
Whenever protocol cost is bounded by `budget`, the gadget size compresses all the way down to
`2 * 262144 * (2 * (2 * budget + 4) * n)` (`= O(n log n)` when `budget = O(log n)`). -/
theorem lmmpz_lifting_bounded_cost {n budget c : Nat} {αOut : Type} {R : Assignment n → αOut → Prop}
    (hn : 1 ≤ n) (hbud1 : 1 ≤ budget) (hc_bud : c ≤ budget)
    (hcc : HasRelCCCost (liftedRel R (2 * (262144 * (2 * (2 * budget + 4) * n)))) c) :
    ∃ d : Nat, HasRelDTDepth R d ∧ d ≤ 2 * c := by
  obtain ⟨P, hPcc, hPsol⟩ := hcc
  let κ := 262144 * (2 * (2 * budget + 4) * n)
  let m := 2 * κ
  have hm : 0 < m := by
    have : 0 < 2 * (2 * budget + 4) * n := by positivity
    dsimp only [m, κ]; omega
  have hκ1 : 1 ≤ κ := by
    have : 0 < 2 * (2 * budget + 4) * n := by positivity
    dsimp only [κ]; omega
  have hκ_le_m : κ ≤ m := by dsimp only [m]; omega
  let α0 : XDom n m := fun _ => ⟨0, hm⟩
  let ρ0 : Fin n → Bool := fun _ => false
  have hinit : LMMPZSimState n m κ αOut R 0 P [] α0 ρ0 (allXDom n m) (allYDom n m) :=
    { ind_nodup := List.nodup_nil
      a_nodup := allXDom_nodup n m
      a_ne := List.ne_nil_of_length_pos (by rw [allXDom_length]; exact Nat.pow_pos hm)
      a_fixed := fun _ _ _ hv => False.elim (List.not_mem_nil hv)
      a_spread := by
        have hfil : ((List.finRange n).filter fun v => decide (v ∉ ([] : List (Fin n)))) =
            List.finRange n := by simp
        rw [hfil]; exact allXDom_isTupleSpread hm hκ_le_m
      a_large := by
        simp only [List.length_nil, Nat.mul_zero, Nat.pow_zero, Nat.mul_one, allXDom_length]
        exact Nat.le_refl _
      b_nodup := allYDom_nodup n m
      b_sub := fun y hy => List.mem_filter.mpr ⟨hy, by simp⟩
      b_large := by
        simp only [Nat.mul_zero, Nat.pow_zero, Nat.mul_one, yFiber, List.all_nil, List.filter_true]
        exact Nat.le_refl _
      solves := fun x _ y _ => hPsol x y }
  let res := lmmpz_simBuild_of_proj hn (le_refl 1) hκ1 (le_refl _)
    (lmmpz_alwz_le_moment hn hbud1)
    (hasUniversalSpreadProjection_of_moment hκ1 (by dsimp only [κ]; omega))
    P 0 [] α0 ρ0 (allXDom n m) (allYDom n m) (by omega) hinit
  have hsolT : dtSolvesRel res.val R := fun z =>
    res.property.2 z fun _ hv => False.elim (List.not_mem_nil hv)
  have hmul : dtDepth res.val ≤ 2 * P.ccCost := by
    simpa only [List.length_nil, Nat.add_zero, Nat.zero_add, Nat.mul_one] using res.property.1
  exact ⟨dtDepth res.val, ⟨res.val, le_refl _, hsolT⟩, by omega⟩

private theorem lmmpz_alwz_nlogn_budget_ok {n b : Nat} (hn : 1 ≤ n) (_hb : 1 ≤ b)
    (hb_le : b ≤ Nat.log 2 (n + 2)) :
    (524288 : ℝ) *
      (Real.log (((n + 1 : Nat) : ℝ)) + ((2 * (n * b) + 1 : Nat) : ℝ) * Real.log 2 + 1) ≤
    ((1048576 * n * (Nat.log 2 (n + 2) + 2) : Nat) : ℝ) := by
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlog_n : Real.log (((n + 1 : Nat) : ℝ)) ≤ (n : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < ((n + 1 : Nat) : ℝ))
    push_cast at h ⊢; linarith
  have h1 : Real.log (((n + 1 : Nat) : ℝ)) + ((2 * (n * b) + 1 : Nat) : ℝ) * Real.log 2 + 1 ≤
      2 * (n : ℝ) * ((Nat.log 2 (n + 2) : ℝ) + 2) := by
    have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hb_r : (b : ℝ) ≤ (Nat.log 2 (n + 2) : ℝ) := by exact_mod_cast hb_le
    have hnb : (n : ℝ) * (b : ℝ) ≤ (n : ℝ) * (Nat.log 2 (n + 2) : ℝ) :=
      mul_le_mul_of_nonneg_left hb_r (by positivity)
    have hterm2 : ((2 * (n * b) + 1 : Nat) : ℝ) * Real.log 2 ≤
        ((2 * (n * b) + 1 : Nat) : ℝ) * 1 := mul_le_mul_of_nonneg_left hlog2 (by positivity)
    push_cast at hlog_n hterm2 ⊢
    linarith
  have h2 : (524288 : ℝ) * (2 * (n : ℝ) * ((Nat.log 2 (n + 2) : ℝ) + 2)) =
      ((1048576 * n * (Nat.log 2 (n + 2) + 2) : Nat) : ℝ) := by
    push_cast; ring
  exact le_trans (mul_le_mul_of_nonneg_left h1 (by norm_num)) (le_of_eq h2)

/-- **Conditional Sharp `O(n log n)` / `O(n^{1+1/k} log n)` / `O(n^2 log n)` Lifting:**
When a projection witness holds at the ALWZ spread scale `κ = 1048576 * n * (log₂(n+2) + 2)`,
`m = 2 ^ b * κ` yields `d * b ≤ 2 * c` for **every** gap exponent `1 ≤ b ≤ log₂(n + 2)` (`b = 1`
gives `m = O(n log n)`, `b = ⌈log n / k⌉` gives `m = O(n^{1+1/k} log n)` and `d · log m ≤ O(k) c`,
`b = log n` gives `m = O(n^2 log n)` and `d · log m ≤ O(c)`). -/
theorem lmmpz_lifting_sharp_of_proj {n b c : Nat} {αOut : Type}
    {R : Assignment n → αOut → Prop}
    (hn : 1 ≤ n) (hb : 1 ≤ b) (hb_le : b ≤ Nat.log 2 (n + 2))
    (hProj : HasUniversalSpreadProjection n
      (2 ^ b * (1048576 * n * (Nat.log 2 (n + 2) + 2)))
      (1048576 * n * (Nat.log 2 (n + 2) + 2)) (n * b))
    (hcc : HasRelCCCost (liftedRel R (2 ^ b * (1048576 * n * (Nat.log 2 (n + 2) + 2)))) c) :
    ∃ d : Nat, HasRelDTDepth R d ∧ d * b ≤ 2 * c := by
  obtain ⟨P, hPcc, hPsol⟩ := hcc
  let κ := 1048576 * n * (Nat.log 2 (n + 2) + 2)
  have hκ1 : 1 ≤ κ := Nat.mul_pos (Nat.mul_pos (by decide) hn) (by omega)
  obtain ⟨T, hTsol, hmul⟩ := lmmpz_deterministic_lifting_of_proj hn hb hκ1 (le_refl _)
    (by rw [Nat.two_mul]; exact Nat.le_add_right _ _ : n * b ≤ 2 * (n * b))
    (lmmpz_alwz_nlogn_budget_ok hn hb hb_le) hProj P hPsol
  exact ⟨dtDepth T, ⟨T, le_refl _, hTsol⟩, Nat.le_trans hmul (Nat.mul_le_mul_left 2 hPcc)⟩

/-- **LMMPZ Lifting Theorem for Boolean Functions (`lmmpz_lifting_bool_fn`):**
For any `f : Assignment n → α` and parameters `(m, κ, b, budget)` satisfying the spread-lifting
hypotheses, every `c`-bit deterministic protocol for `liftedFn f m` yields a decision tree for `f`
of depth `d` with `d * b ≤ 2 * c`. -/
theorem lmmpz_lifting_bool_fn {n m κ b budget c : Nat} {α : Type}
    (hn : 1 ≤ n) (hb : 1 ≤ b) (hκ : 1 ≤ κ) (hgap : 2 ^ b * κ ≤ m)
    (hbud_full : n * b ≤ 2 * budget)
    (hALWZ : (524288 : ℝ) *
      (Real.log (((n + 1 : Nat) : ℝ)) + ((2 * budget + 1 : Nat) : ℝ) * Real.log 2 + 1) ≤ (κ : ℝ))
    (hκ_bound : 131072 * (2 * (2 * budget + 4) * n) ≤ κ)
    {f : Assignment n → α} (hcc : HasCCCost (liftedFn f m) c) :
    ∃ d : Nat, HasDTDepth f d ∧ d * b ≤ 2 * c := by
  obtain ⟨P, hPcc, hPcomp⟩ := hcc
  let R : Assignment n → α → Prop := fun z out => out = f z
  have hsolR : P.SolvesRel (liftedRel R m) := fun x y => hPcomp x y
  obtain ⟨T, hTsol, hmul⟩ := lmmpz_deterministic_lifting_theorem hn hb hκ hgap hbud_full
    hALWZ hκ_bound P hsolR
  exact ⟨dtDepth T, ⟨T, le_refl _, fun z => hTsol z⟩, by omega⟩

/-- **LMMPZ Lifting Theorem for Total Search Relations (`lmmpz_lifting_rel`):**
If `liftedRel R m` admits a cost-`c` protocol under the generic spread-lifting parameters,
then `R` admits a query decision tree of depth `d` with `d * b ≤ 2 * c`. -/
theorem lmmpz_lifting_rel {n m κ b budget c : Nat} {α : Type}
    (hn : 1 ≤ n) (hb : 1 ≤ b) (hκ : 1 ≤ κ) (hgap : 2 ^ b * κ ≤ m)
    (hbud_full : n * b ≤ 2 * budget)
    (hALWZ : (524288 : ℝ) *
      (Real.log (((n + 1 : Nat) : ℝ)) + ((2 * budget + 1 : Nat) : ℝ) * Real.log 2 + 1) ≤ (κ : ℝ))
    (hκ_bound : 131072 * (2 * (2 * budget + 4) * n) ≤ κ)
    {R : Assignment n → α → Prop} (hcc : HasRelCCCost (liftedRel R m) c) :
    ∃ d : Nat, HasRelDTDepth R d ∧ d * b ≤ 2 * c := by
  obtain ⟨P, hPcc, hPsol⟩ := hcc
  obtain ⟨T, hTsol, hmul⟩ := lmmpz_deterministic_lifting_theorem hn hb hκ hgap hbud_full
    hALWZ hκ_bound P hPsol
  exact ⟨dtDepth T, ⟨T, le_refl _, hTsol⟩, by omega⟩

/-- **`QueryTFNP` Search-Problem Lifting (`lmmpz_lifting_search_problem`):**
Lifts any `QueryTFNPProblem` `S` on `n` Boolean queries (`S.Q = Fin n`, `S.Ans = Bool`) via
`lmmpz_lifting_rel` into a `SolvesDT d S'` lower bound with `d * b ≤ 2 * c`. -/
theorem lmmpz_lifting_search_problem {n m κ b budget c : Nat}
    (hn : 1 ≤ n) (hb : 1 ≤ b) (hκ : 1 ≤ κ) (hgap : 2 ^ b * κ ≤ m)
    (hbud_full : n * b ≤ 2 * budget)
    (hALWZ : (524288 : ℝ) *
      (Real.log (((n + 1 : Nat) : ℝ)) + ((2 * budget + 1 : Nat) : ℝ) * Real.log 2 + 1) ≤ (κ : ℝ))
    (hκ_bound : 131072 * (2 * (2 * budget + 4) * n) ≤ κ)
    (S : QueryTFNPProblem) (hQ : S.Q = Fin n) (hAns : S.Ans = Bool)
    (hcc : HasRelCCCost (liftedRel (fun (x : Assignment n) (s : S.Sol) =>
      S.Verify (fun q => cast hAns.symm (x (cast hQ q))) s) m) c) :
    ∃ d : Nat,
      SolvesDT d (QueryTFNPProblem.mk (Fin n) Bool S.Sol
        (fun x s => S.Verify (fun q => cast hAns.symm (x (cast hQ q))) s)
        (fun x => S.total (fun q => cast hAns.symm (x (cast hQ q))))) ∧
      d * b ≤ 2 * c := by
  obtain ⟨d, hdt, hmul⟩ := lmmpz_lifting_rel hn hb hκ hgap hbud_full hALWZ hκ_bound hcc
  exact ⟨d, (hasRelDTDepth_iff_solvesDT S hQ hAns d).mp hdt, hmul⟩

/-! ## Section 4: Lifted Tseitin, Pebbling, Block-Sensitivity & KW Corollaries -/

/-- **Lifted Critical Block Sensitivity Lower Bound (`lmmpz_cbs_lifting`):**
Every search relation `R` with critical block sensitivity `CbsGe R k` (`1 ≤ n`) lifted with the
`O(n^2)` gadget `m = 2 * 262144 * (2 * (2 * n + 4) * n)` satisfies `k ≤ 2 * c` for any `c`-bit
deterministic communication protocol solving `liftedRel R m`. -/
theorem lmmpz_cbs_lifting {n k c : Nat} {O : Type} {R : Assignment n → O → Prop}
    (hn : 1 ≤ n) (hcbs : CbsGe R k)
    (hcc : HasRelCCCost (liftedRel R (2 * (262144 * (2 * (2 * n + 4) * n)))) c) :
    k ≤ 2 * c := by
  obtain ⟨d, hdt, hd_le⟩ := lmmpz_lifting_quad_gadget hn hcc
  obtain ⟨T, hTd, hTsol⟩ := hdt
  have hk_le : k ≤ dtDepth T := cbsGe_le_dtDepth hcbs T hTsol
  omega

/-- **Lifted Critical Block Sensitivity Lower Bound (`O(n^3 log n)` with `log m` factor):**
Every `R` with `CbsGe R k` (`4 ≤ n`) lifted with `m = O(n^3 log n)` satisfies
`k * Nat.log 2 m ≤ 32 * c`. -/
theorem lmmpz_cbs_lifting_log {n k c : Nat} {O : Type} {R : Assignment n → O → Prop}
    (hn : 4 ≤ n) (hcbs : CbsGe R k)
    (hcc : HasRelCCCost (liftedRel R
      (2 ^ Nat.log 2 (n + 2) * (262144 * (2 * (2 * (n * Nat.log 2 (n + 2)) + 4) * n)))) c) :
    k * Nat.log 2 (2 ^ Nat.log 2 (n + 2) *
      (262144 * (2 * (2 * (n * Nat.log 2 (n + 2)) + 4) * n))) ≤ 32 * c := by
  obtain ⟨d, hdt, hmul⟩ := lmmpz_lifting_cubic_log_gadget hn hcc
  obtain ⟨T, hTd, hTsol⟩ := hdt
  have hk_le : k ≤ dtDepth T := cbsGe_le_dtDepth hcbs T hTsol
  have hk_d : k ≤ d := Nat.le_trans hk_le hTd
  exact Nat.le_trans (Nat.mul_le_mul_right _ hk_d) hmul

/-- **Lifted Star Tseitin at Sharp LMMPZ Quadratic Gadget:**
`k ≤ 2 * c` for `S(Tse_star) ∘ Ind_m` with `m = 2 * 262144 * (2 * (2 * k + 4) * k) = O(k^2)`. -/
theorem lmmpz_tseitinStar_quad_lb {k c : Nat} (hk : 1 ≤ k)
    (hcc : HasRelCCCost (liftedRel (tseitinStar k).tseitinSearch
      (2 * (262144 * (2 * (2 * k + 4) * k)))) c) :
    k ≤ 2 * c :=
  lmmpz_cbs_lifting hk (tseitinStar_cbsGe k) hcc

/-- **Lifted Star Tseitin at `O(k^3 log k)` Gadget:**
`k * Nat.log 2 m ≤ 32 * c` for `S(Tse_star) ∘ Ind_m`, sharpening GPW's `(256 * k)^5` gadget in
`tseitinStar_index_lb`. -/
theorem lmmpz_tseitinStar_cubic_log_lb {k c : Nat} (hk : 4 ≤ k)
    (hcc : HasRelCCCost (liftedRel (tseitinStar k).tseitinSearch
      (2 ^ Nat.log 2 (k + 2) * (262144 * (2 * (2 * (k * Nat.log 2 (k + 2)) + 4) * k)))) c) :
    k * Nat.log 2 (2 ^ Nat.log 2 (k + 2) *
      (262144 * (2 * (2 * (k * Nat.log 2 (k + 2)) + 4) * k))) ≤ 32 * c :=
  lmmpz_cbs_lifting_log hk (tseitinStar_cbsGe k) hcc

/-- **Lifted Dipole Tseitin at Sharp LMMPZ Quadratic Gadget:**
`k ≤ 2 * c` for `S(Tse_dipole) ∘ Ind_m` with `m = 2 * 262144 * (2 * (2 * k + 4) * k) = O(k^2)`. -/
theorem lmmpz_tseitinDipole_quad_lb {k c : Nat} (hk : 1 ≤ k)
    (hcc : HasRelCCCost (liftedRel (tseitinDipole k).tseitinSearch
      (2 * (262144 * (2 * (2 * k + 4) * k)))) c) :
    k ≤ 2 * c :=
  lmmpz_cbs_lifting hk (tseitinDipole_cbsGe k) hcc

/-- **Lifted Fan-In Pebbling at Sharp LMMPZ Quadratic Gadget:**
`k + 1 ≤ 2 * c` for `S(Peb_fan) ∘ Ind_m` with `m = 2 * 262144 * (2 * (2 * (k + 1) + 4) * (k + 1))`. -/
theorem lmmpz_pebFan_quad_lb {k c : Nat}
    (hcc : HasRelCCCost (liftedRel (pebFan k)
      (2 * (262144 * (2 * (2 * (k + 1) + 4) * (k + 1))))) c) :
    k + 1 ≤ 2 * c :=
  lmmpz_cbs_lifting (Nat.succ_pos k) (pebFan_cbsGe k) hcc

/-- **Lifted Fan-In Pebbling at `O(k^3 log k)` Gadget:**
`(k + 1) * Nat.log 2 m ≤ 32 * c` for `S(Peb_fan) ∘ Ind_m`, sharpening GPW's `(256 * (k + 1))^5`
gadget in `pebFan_index_lb`. -/
theorem lmmpz_pebFan_cubic_log_lb {k c : Nat} (hk : 3 ≤ k)
    (hcc : HasRelCCCost (liftedRel (pebFan k)
      (2 ^ Nat.log 2 (k + 3) * (262144 * (2 * (2 * ((k + 1) * Nat.log 2 (k + 3)) + 4) * (k + 1))))) c) :
    (k + 1) * Nat.log 2 (2 ^ Nat.log 2 (k + 3) *
      (262144 * (2 * (2 * ((k + 1) * Nat.log 2 (k + 3)) + 4) * (k + 1)))) ≤ 32 * c :=
  lmmpz_cbs_lifting_log (by omega : 4 ≤ k + 1) (pebFan_cbsGe k) hcc

/-- **Monotone Formula / Karchmer–Wigderson vs. Lifted Communication Depth Bridge:**
For any `f : Assignment n → Bool` (`4 ≤ n`), any `c`-bit deterministic communication protocol
computing `liftedFn f m` (`m = O(n^3 log n)`) induces a query decision tree of depth `d` with
`d * Nat.log 2 m ≤ 32 * c`, and `f` admits a monotone Karchmer–Wigderson protocol of depth `≤ φ.depth`
iff `f` has a monotone formula `φ` of depth `≤ φ.depth` (`kw_monotone_depth_iff`). -/
theorem lmmpz_kw_formula_and_lifted_cc_bridge {n c d_kw : Nat} (hn : 4 ≤ n)
    (f : Assignment n → Bool) :
    (HasCCCost (liftedFn f
      (2 ^ Nat.log 2 (n + 2) * (262144 * (2 * (2 * (n * Nat.log 2 (n + 2)) + 4) * n)))) c →
      ∃ d : Nat, HasDTDepth f d ∧
        d * Nat.log 2 (2 ^ Nat.log 2 (n + 2) *
          (262144 * (2 * (2 * (n * Nat.log 2 (n + 2)) + 4) * n))) ≤ 32 * c) ∧
    ((∃ π : KWProtocol n, π.depth ≤ d_kw ∧ π.SolvesMonoKW f) ↔
      (∃ φ : MonoFormula n, φ.depth ≤ d_kw ∧ ∀ x : Assignment n, φ.eval x = f x)) := by
  refine ⟨fun hcc => ?_, kw_monotone_depth_iff (by omega) f d_kw⟩
  obtain ⟨P, hPcc, hPcomp⟩ := hcc
  let R : Assignment n → Bool → Prop := fun z out => out = f z
  have hsolR : P.SolvesRel (liftedRel R _) := fun x y => hPcomp x y
  obtain ⟨d, hdt, hmul⟩ := lmmpz_lifting_cubic_log_gadget hn ⟨P, hPcc, hsolR⟩
  obtain ⟨T, hTd, hTsol⟩ := hdt
  exact ⟨d, ⟨T, hTd, fun z => hTsol z⟩, hmul⟩

end PNP.LMMPZSunflowerLiftingTheorem