/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.NormNum
import PNP.ItsyksonO24SymbolicSATModelCore

/-!
# Itsykson–Ovcharov (SAT 2024) Pure-`ℕ` Codes, `1-NBP` Lifting, Erasure LB, and Extension Invariance

Formalizes the pure-`ℕ` error-correcting code bounds (`Lemmas 6–7`) and Section 3 `1-NBP(∧, ∃)`
structural lifting theorems of Dmitry Itsykson and Sergei Ovcharov, *"On Limits of Symbolic
Approach to SAT Solving"* (*SAT 2024*, LIPIcs Vol. 305, Art. 19, pp. 19:1–19:22,
`doi:10.4230/LIPIcs.SAT.2024.19`), excluding external black-box inputs (`Theorem 3`, `Lemma 12`,
`Corollary 13`, `Lemma 19`, `Theorem 20`):
1. Pure-`ℕ` Hamming (`lemma6_hamming_code`) and Gilbert–Varshamov codes (`gv_code_1_5`, `gv_code_11_50`).
2. Sink-inclusive clause `1-NBP` (`clauseNBP`, `≤ n + 2`), `1-NBP(∧)` refutations, and `reindexNBP`.
3. Lifting formula `F(Φ, Ψ)`, `claim11_extract_phi_track`, and `theorem10_oneNBP_lifting` (`n + 2 < S₂`).
4. Erasure list-decoding `1-NBP` lower bound `theorem15_oneNBP_erasure_lb` (`|C| ≤ L ^ 2 * D.size`).
5. Extension-axiom invariance `lemma18_extension_single` and `lemma18_extension_iterated`.
-/

set_option autoImplicit false

namespace PNP.ItsyksonO24OneNBPLiftingCore

open PNP.DM02KnowledgeCompilationMapCore
open PNP.Colnet24TopDownDecisionDNNFCore
open PNP.ItsyksonO24SymbolicSATModelCore

/-! ## Section 1: Self-Contained Pure-`ℕ` Error-Correcting Codes (`Lemmas 6–7`) -/

/-- Hamming distance between two binary strings `u, v : Fin l → Bool`. -/
def hammingDist {l : Nat} (u v : Fin l → Bool) : Nat :=
  (Finset.univ.filter fun i : Fin l => u i ≠ v i).card

/-- Hamming distance is symmetric. -/
theorem hammingDist_comm {l : Nat} (u v : Fin l → Bool) : hammingDist u v = hammingDist v u := by
  unfold hammingDist; congr 1; ext i; simp [ne_comm]

/-- Hamming distance to self is `0`. -/
@[simp] theorem hammingDist_self {l : Nat} (u : Fin l → Bool) : hammingDist u u = 0 := by
  simp [hammingDist]

/-- Hamming distance is zero iff the strings are equal. -/
theorem hammingDist_eq_zero_iff {l : Nat} (u v : Fin l → Bool) : hammingDist u v = 0 ↔ u = v := by
  unfold hammingDist; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact ⟨fun h => funext fun i => by by_contra hne; exact h (Finset.mem_univ i) hne,
    fun h => h ▸ fun _ _ hne => hne rfl⟩

/-- Triangle inequality for Hamming distance. -/
theorem hammingDist_triangle {l : Nat} (u v w : Fin l → Bool) :
    hammingDist u w ≤ hammingDist u v + hammingDist v w := by
  unfold hammingDist
  refine Nat.le_trans (Finset.card_le_card fun i hi => ?_) (Finset.card_union_le _ _)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hi ⊢
  exact if huv : u i = v i then Or.inr (huv ▸ hi) else Or.inl huv

/-- Bitwise XOR on binary strings `Fin l → Bool`. -/
def xorVec {l : Nat} (u v : Fin l → Bool) : Fin l → Bool := fun i => xor (u i) (v i)

/-- Bitwise XOR preserves Hamming distance. -/
theorem hammingDist_xorVec_right {l : Nat} (u v a : Fin l → Bool) :
    hammingDist (xorVec u a) (xorVec v a) = hammingDist u v := by
  unfold hammingDist xorVec; congr 1; ext i; cases u i <;> cases v i <;> cases a i <;> simp

/-- Single-bit flip `flipBit k u` negating coordinate `k`. -/
def flipBit {l : Nat} (k : Fin l) (u : Fin l → Bool) : Fin l → Bool :=
  Function.update u k (!(u k))

/-- `flipBit k u` is at Hamming distance `1` from `u`. -/
theorem hammingDist_flipBit {l : Nat} (k : Fin l) (u : Fin l → Bool) :
    hammingDist u (flipBit k u) = 1 := by
  unfold hammingDist flipBit
  have hfilt : (Finset.univ.filter fun i : Fin l => u i ≠ Function.update u k (!(u k)) i) = {k} := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    by_cases hik : i = k <;> [subst hik; skip] <;> simp [Function.update_of_ne, *]
  rw [hfilt, Finset.card_singleton]

/-- A binary code `C ⊆ {0, 1}^l` has minimum distance at least `d`. -/
def IsCodeWithDist {l : Nat} (C : Finset (Fin l → Bool)) (d : Nat) : Prop :=
  ∀ u ∈ C, ∀ v ∈ C, u ≠ v → d ≤ hammingDist u v

/-- Translating a code `C` by `a` preserves cardinality and minimum distance. -/
theorem code_translate {l : Nat} (C : Finset (Fin l → Bool)) (d : Nat) (a : Fin l → Bool)
    (hC : IsCodeWithDist C d) :
    let C' := C.image (fun c => xorVec c a)
    C'.card = C.card ∧ IsCodeWithDist C' d ∧ ((fun _ => false) ∈ C → a ∈ C') := by
  have hinj : Function.Injective (fun c : Fin l → Bool => xorVec c a) := fun u v h =>
    funext fun i => by have hi := congrFun h i; simp only [xorVec] at hi
                       cases hu : u i <;> cases hv : v i <;> cases ha : a i <;> simp_all
  refine ⟨Finset.card_image_of_injective C hinj, fun u' hu' v' hv' hne => ?_, fun h0 => ?_⟩
  · rw [Finset.mem_image] at hu' hv'; rcases hu' with ⟨u, hu, rfl⟩; rcases hv' with ⟨v, hv, rfl⟩
    rw [hammingDist_xorVec_right]; exact hC u hu v hv (fun h => hne (h ▸ rfl))
  · exact Finset.mem_image.mpr ⟨fun _ => false, h0, funext fun i => by simp [xorVec]⟩

/-- XOR-syndrome of a bitstring `x : Fin k → Bool` (`⊕_{x_i = 1} (i + 1)`). -/
def hammingSyndromeAux : (k : Nat) → (Fin k → Bool) → Nat
  | 0, _ => 0
  | k + 1, x =>
    let prev := hammingSyndromeAux k (fun i => x i.castSucc)
    if x (Fin.last k) then prev ^^^ (k + 1) else prev

/-- Upper bound: `hammingSyndromeAux k x < 2 ^ r` whenever `k < 2 ^ r`. -/
theorem hammingSyndromeAux_lt {k r : Nat} (hk : k < 2 ^ r) (x : Fin k → Bool) :
    hammingSyndromeAux k x < 2 ^ r := by
  induction k with
  | zero => exact Nat.pos_of_ne_zero (by positivity)
  | succ k ih =>
    unfold hammingSyndromeAux; have hp := ih (by omega) (fun i => x i.castSucc)
    split_ifs; · exact Nat.xor_lt_two_pow hp hk
    · exact hp

/-- `hammingSyndromeAux` is additive with respect to bitwise XOR. -/
theorem hammingSyndromeAux_xor {k : Nat} (u v : Fin k → Bool) :
    hammingSyndromeAux k (xorVec u v) = hammingSyndromeAux k u ^^^ hammingSyndromeAux k v := by
  induction k with
  | zero => simp [hammingSyndromeAux]
  | succ k ih =>
    unfold hammingSyndromeAux; have hp := ih (fun i => u i.castSucc) (fun i => v i.castSucc)
    change (let p := hammingSyndromeAux k (xorVec (fun i => u i.castSucc) (fun i => v i.castSucc));
      if xor (u (Fin.last k)) (v (Fin.last k)) then p ^^^ (k + 1) else p) = _
    rw [hp]; cases hu : u (Fin.last k) <;> cases hv : v (Fin.last k) <;>
      simp only [Bool.xor_false, Bool.xor_true, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    · apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_xor]
    · apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_xor, Bool.xor_comm]
    · apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_xor]
      cases (hammingSyndromeAux k fun i => u i.castSucc).testBit i <;>
        cases (hammingSyndromeAux k fun i => v i.castSucc).testBit i <;> cases (k + 1).testBit i <;> rfl

/-- Syndrome of the all-false vector is `0`. -/
theorem hammingSyndromeAux_zero {k : Nat} (f : Fin k → Bool) (hf : ∀ i, f i = false) :
    hammingSyndromeAux k f = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => unfold hammingSyndromeAux; rw [hf (Fin.last k)]; exact ih _ (fun i => hf i.castSucc)

/-- Syndrome of a single-bit indicator `e_j` equals `j.val + 1`. -/
theorem hammingSyndromeAux_single {k : Nat} (j : Fin k) :
    hammingSyndromeAux k (fun i => decide (i = j)) = j.val + 1 := by
  induction k with
  | zero => exact j.elim0
  | succ k ih =>
    unfold hammingSyndromeAux; by_cases hj : j = Fin.last k
    · subst hj; rw [hammingSyndromeAux_zero _ fun i => decide_eq_false (Fin.ne_of_lt i.isLt)]; simp
    · have hlt : j.val < k := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ j.isLt) fun h => hj (Fin.ext h)
      simp only [decide_eq_false (Ne.symm hj), Bool.false_eq_true, ↓reduceIte]
      simpa [Fin.ext_iff] using ih ⟨j.val, hlt⟩

/-- Two natural numbers with zero bitwise XOR are equal. -/
theorem nat_eq_of_xor_eq_zero {a b : Nat} (h : a ^^^ b = 0) : a = b := by
  apply Nat.eq_of_testBit_eq; intro i
  have hi := congrArg (fun n => n.testBit i) h; rw [Nat.testBit_xor, Nat.zero_testBit] at hi
  cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp_all

/-- Syndrome of a 2-bit indicator (`j₁ ≠ j₂`) is nonzero. -/
theorem hammingSyndromeAux_pair_ne_zero {k : Nat} {j₁ j₂ : Fin k} (hne : j₁ ≠ j₂) :
    hammingSyndromeAux k (fun i => decide (i = j₁ ∨ i = j₂)) ≠ 0 := by
  have hxor : (fun i : Fin k => decide (i = j₁ ∨ i = j₂)) =
      xorVec (fun i => decide (i = j₁)) (fun i => decide (i = j₂)) := funext fun i => by
    by_cases h1 : i = j₁
    · subst h1; simp [xorVec, hne]
    · by_cases h2 : i = j₂ <;> [subst h2; skip] <;> simp [xorVec, *]
  rw [hxor, hammingSyndromeAux_xor, hammingSyndromeAux_single, hammingSyndromeAux_single]
  intro h0; have := nat_eq_of_xor_eq_zero h0; exact hne (Fin.ext (by omega))

/-- **Repaired Lemma 6 (Explicit Linear Parity-Check Hamming Code):** For every `l ≥ 1`, there
exists a linear binary code `H ⊆ {0, 1}^l` containing `0^l` of minimum Hamming distance `≥ 3` and
cardinality `|H| * (2 * l) ≥ 2 ^ l`. -/
theorem lemma6_hamming_code {l : Nat} (hl : 1 ≤ l) :
    ∃ H : Finset (Fin l → Bool), (fun _ => false) ∈ H ∧ IsCodeWithDist H 3 ∧ 2 ^ l ≤ H.card * (2 * l) := by
  classical
  let r := Nat.log 2 l + 1
  have hl_lt : l < 2 ^ r := Nat.lt_pow_succ_log_self (by norm_num) l
  have hpow_le : 2 ^ r ≤ 2 * l := by
    show 2 ^ (Nat.log 2 l + 1) ≤ 2 * l; rw [Nat.pow_succ, Nat.mul_comm]
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
  let H : Finset (Fin l → Bool) := Finset.univ.filter fun x => hammingSyndromeAux l x = 0
  have h0_mem : (fun _ => false) ∈ H := by
    simp only [H, Finset.mem_filter, Finset.mem_univ, true_and]; exact hammingSyndromeAux_zero _ (fun _ => rfl)
  have hdist : IsCodeWithDist H 3 := by
    intro u hu v hv hne; simp only [H, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    let w := xorVec u v; have hw_synd : hammingSyndromeAux l w = 0 := by rw [hammingSyndromeAux_xor, hu, hv]; rfl
    let supp := Finset.univ.filter fun i : Fin l => w i = true
    have hsc : supp.card = hammingDist u v := by
      unfold supp hammingDist w xorVec; congr 1; ext i; cases u i <;> cases v i <;> simp
    by_contra hlt
    have hne0 : supp.card ≠ 0 := by rw [hsc]; intro h0; exact hne ((hammingDist_eq_zero_iff u v).mp h0)
    rcases (by omega : supp.card = 1 ∨ supp.card = 2) with h1 | h2
    · rcases Finset.card_eq_one.mp h1 with ⟨j, hj⟩
      have hw_eq : w = fun i => decide (i = j) := funext fun i => by
        have hi := Finset.ext_iff.mp hj i; simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton] at hi; exact Bool.eq_iff_iff.mpr (by simpa using hi)
      rw [hw_eq, hammingSyndromeAux_single] at hw_synd; omega
    · rcases Finset.card_eq_two.mp h2 with ⟨j₁, j₂, hjne, hj⟩
      have hw_eq : w = fun i => decide (i = j₁ ∨ i = j₂) := funext fun i => by
        have hi := Finset.ext_iff.mp hj i; simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton] at hi; exact Bool.eq_iff_iff.mpr (by simpa using hi)
      rw [hw_eq] at hw_synd; exact hammingSyndromeAux_pair_ne_zero hjne hw_synd
  have hcoset_le : ∀ s : Fin (2 ^ r),
      (Finset.univ.filter fun x : Fin l → Bool => hammingSyndromeAux l x = s.val).card ≤ H.card := fun s => by
    by_cases hne : (Finset.univ.filter fun x : Fin l → Bool => hammingSyndromeAux l x = s.val).Nonempty
    · rcases hne with ⟨x₀, hx₀⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₀
      let φ : (Fin l → Bool) → (Fin l → Bool) := fun x => xorVec x x₀
      have hinj : Function.Injective φ := fun u v h => funext fun i => by
        have hi := congrFun h i; simp only [φ, xorVec] at hi
        cases hu : u i <;> cases hv : v i <;> cases hx : x₀ i <;> simp_all
      rw [← Finset.card_image_of_injective _ hinj]
      refine Finset.card_le_card fun y hy => ?_
      rw [Finset.mem_image] at hy; rcases hy with ⟨x, hx, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, H, φ] at hx ⊢
      rw [hammingSyndromeAux_xor, hx, hx₀, Nat.xor_self]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
  have hsum : 2 ^ l ≤ H.card * 2 ^ r := by
    have hcu : (Finset.univ : Finset (Fin l → Bool)).card = 2 ^ l := by rw [Finset.card_univ, Fintype.card_pi]; simp
    calc 2 ^ l = (Finset.univ : Finset (Fin l → Bool)).card := hcu.symm
      _ = ∑ s : Fin (2 ^ r), (Finset.univ.filter fun x : Fin l → Bool =>
            (⟨hammingSyndromeAux l x, hammingSyndromeAux_lt hl_lt x⟩ : Fin (2 ^ r)) = s).card :=
          Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _
      _ ≤ ∑ _s : Fin (2 ^ r), H.card := Finset.sum_le_sum fun s _ => by
          simpa only [Fin.ext_iff] using hcoset_le s
      _ = H.card * 2 ^ r := by simp [Nat.mul_comm]
  exact ⟨H, h0_mem, hdist, Nat.le_trans hsum (Nat.mul_le_mul_left H.card hpow_le)⟩

/-- Hamming ball of radius `r` centered at `u : Fin l → Bool`. -/
def hammingBall {l : Nat} (u : Fin l → Bool) (r : Nat) : Finset (Fin l → Bool) :=
  Finset.univ.filter fun v => hammingDist u v ≤ r

/-- Pure-`ℕ` Hamming ball volume `Vol_l(r) = ∑_{j ≤ r} C(l, j)`. -/
def hammingVol (l r : Nat) : Nat := ∑ j ∈ Finset.range (r + 1), Nat.choose l j

/-- Exact cardinality of a Hamming ball of radius `r` equals `hammingVol l r`. -/
theorem hammingBall_card_eq {l : Nat} (u : Fin l → Bool) (r : Nat) :
    (hammingBall u r).card = hammingVol l r := by
  classical
  let diffSet : (Fin l → Bool) → Finset (Fin l) := fun v => Finset.univ.filter fun i => u i ≠ v i
  have hinj : Function.Injective diffSet := fun v₁ v₂ h => funext fun i => by
    have hi := Finset.ext_iff.mp h i; simp only [diffSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    cases hu : u i <;> cases hv1 : v₁ i <;> cases hv2 : v₂ i <;> simp_all
  have himg : (hammingBall u r).image diffSet =
      (Finset.univ : Finset (Finset (Fin l))).filter fun S => S.card ≤ r := by
    ext S; simp only [Finset.mem_image, hammingBall, Finset.mem_filter, Finset.mem_univ, true_and]
    have hdiff : ∀ S : Finset (Fin l), diffSet (fun i => if i ∈ S then !(u i) else u i) = S := fun S => by
      ext i; simp only [diffSet, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hi : i ∈ S <;> cases u i <;> simp [hi]
    refine ⟨fun ⟨_, hv, hS⟩ => hS ▸ hv, fun hS => ⟨fun i => if i ∈ S then !(u i) else u i,
      by simpa [hammingDist, diffSet, hdiff S] using hS, hdiff S⟩⟩
  rw [← Finset.card_image_of_injective _ hinj, himg,
    Finset.card_eq_sum_card_fiberwise (f := Finset.card) (t := Finset.range (r + 1)) fun S hS =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hS).2)]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjle : j ≤ r := by rw [Finset.mem_range] at hj; omega
  have hfilt : (((Finset.univ : Finset (Finset (Fin l))).filter fun S => S.card ≤ r).filter
      fun S => S.card = j) = Finset.powersetCard j (Finset.univ : Finset (Fin l)) := by
    ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
      Finset.subset_univ]; exact ⟨And.right, fun h => ⟨h ▸ hjle, h⟩⟩
  rw [hfilt, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Volume of a radius-`2` Hamming ball is `1 + l + l * (l - 1) / 2`. -/
theorem hammingVol_two (l : Nat) : hammingVol l 2 = 1 + l + l * (l - 1) / 2 := by
  unfold hammingVol; simp [Finset.sum_range_succ, Nat.choose_two_right]

/-- Positivity of Hamming ball volume (`0 < hammingVol l r`). -/
theorem hammingVol_pos (l r : Nat) : 0 < hammingVol l r := by
  unfold hammingVol
  have h0 : 0 ∈ Finset.range (r + 1) := Finset.mem_range.mpr (Nat.succ_pos r)
  have hle : Nat.choose l 0 ≤ ∑ j ∈ Finset.range (r + 1), Nat.choose l j :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) h0
  simp only [Nat.choose_zero_right] at hle; omega

/-- **Greedy Gilbert–Varshamov Ball-Packing (`Lemma 7`, pure `ℕ`):** If `M * Vol_l(d - 1) < 2 ^ l`
(`1 ≤ d`), there exists a code `C ⊆ {0, 1}^l` of distance `≥ d` and exact size `M + 1`. -/
theorem gv_greedy_code {l d M : Nat} (hd : 1 ≤ d) (hbound : M * hammingVol l (d - 1) < 2 ^ l) :
    ∃ C : Finset (Fin l → Bool), C.card = M + 1 ∧ IsCodeWithDist C d := by
  classical
  induction M with
  | zero =>
    exact ⟨{fun _ => false}, Finset.card_singleton _,
      fun u hu v hv hne => False.elim (hne ((Finset.mem_singleton.mp hu).trans (Finset.mem_singleton.mp hv).symm))⟩
  | succ M ih =>
    rcases ih (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_succ M)) hbound) with ⟨C, hcard, hdist⟩
    let covered : Finset (Fin l → Bool) := C.biUnion fun c => hammingBall c (d - 1)
    have hcov : covered.card ≤ (M + 1) * hammingVol l (d - 1) := by
      calc covered.card ≤ ∑ c ∈ C, (hammingBall c (d - 1)).card := Finset.card_biUnion_le
        _ = ∑ _c ∈ C, hammingVol l (d - 1) := Finset.sum_congr rfl fun c _ => hammingBall_card_eq c _
        _ = (M + 1) * hammingVol l (d - 1) := by simp [hcard]
    have hcu : (Finset.univ : Finset (Fin l → Bool)).card = 2 ^ l := by rw [Finset.card_univ, Fintype.card_pi]; simp
    rcases (Finset.nonempty_iff_ne_empty.mpr fun he => by
      have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp he); omega :
      ((Finset.univ : Finset (Fin l → Bool)) \ covered).Nonempty) with ⟨w, hw⟩
    rw [Finset.mem_sdiff] at hw
    have hwC : w ∉ C := fun hm => hw.2 (Finset.mem_biUnion.mpr ⟨w, hm, by simp [hammingBall]⟩)
    refine ⟨insert w C, by rw [Finset.card_insert_of_notMem hwC, hcard], fun u hu v hv hne => ?_⟩
    rcases Finset.mem_insert.mp hu with rfl | hu' <;> rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact False.elim (hne rfl)
    · by_contra hlt; exact hw.2 (Finset.mem_biUnion.mpr ⟨v, hv', by
        simp only [hammingBall, Finset.mem_filter, Finset.mem_univ, true_and]; rw [hammingDist_comm]; omega⟩)
    · by_contra hlt; exact hw.2 (Finset.mem_biUnion.mpr ⟨u, hu', by
        simp only [hammingBall, Finset.mem_filter, Finset.mem_univ, true_and]; omega⟩)
    · exact hdist u hu' v hv' hne

/-- Pure-`ℕ` binomial tail inequality: `a ^ (l - r) * b ^ r * hammingVol l r ≤ (a + b) ^ l`. -/
theorem binom_tail_bound {a b l r : Nat} (hba : b ≤ a) (hrl : r ≤ l) :
    a ^ (l - r) * b ^ r * hammingVol l r ≤ (a + b) ^ l := by
  rw [Nat.add_comm a b, add_pow b a l]; unfold hammingVol; rw [Finset.mul_sum]
  refine Nat.le_trans (Finset.sum_le_sum fun j hj => Nat.mul_le_mul_right _ ?_)
    (Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ hrl)))
  have hjr : j ≤ r := by rw [Finset.mem_range] at hj; omega
  rw [show b ^ r = b ^ j * b ^ (r - j) from by rw [← Nat.pow_add, Nat.add_sub_of_le hjr],
    show a ^ (l - j) = a ^ (l - r) * a ^ (r - j) from by rw [← Nat.pow_add]; congr 1; omega]
  calc a ^ (l - r) * (b ^ j * b ^ (r - j)) = b ^ j * (a ^ (l - r) * b ^ (r - j)) := by ring
    _ ≤ b ^ j * (a ^ (l - r) * a ^ (r - j)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hba _))

/-- **Unified Pure-`ℕ` Gilbert–Varshamov Volume Theorem:** If `(a + b) ^ den ≤ (2 * a) ^ (den - num) * b ^ num`
with `1 ≤ b ≤ a`, `num ≤ den`, `1 ≤ den`, `r ≤ m`, and `den * m ≤ num * l`, then
`2 ^ m * hammingVol l r ≤ 2 ^ l`. -/
theorem gv_vol_le_of_pure_nat_ratio {a b num den l m r : Nat}
    (hb : 1 ≤ b) (hba : b ≤ a) (hden : 1 ≤ den) (hnd : num ≤ den)
    (hrm : r ≤ m) (hml : den * m ≤ num * l)
    (hratio : (a + b) ^ den ≤ (2 * a) ^ (den - num) * b ^ num) :
    2 ^ m * hammingVol l r ≤ 2 ^ l := by
  have hmle : m ≤ l := Nat.le_of_mul_le_mul_left (Nat.le_trans hml (Nat.mul_le_mul_right l hnd)) hden
  have htail_m : a ^ (l - m) * b ^ m * hammingVol l r ≤ (a + b) ^ l := by
    have hmono : a ^ (l - m) * b ^ m ≤ a ^ (l - r) * b ^ r := by
      rw [show b ^ m = b ^ r * b ^ (m - r) from by rw [← Nat.pow_add, Nat.add_sub_of_le hrm],
        show a ^ (l - r) = a ^ (l - m) * a ^ (m - r) from by rw [← Nat.pow_add]; congr 1; omega]
      calc a ^ (l - m) * (b ^ r * b ^ (m - r)) = (a ^ (l - m) * b ^ (m - r)) * b ^ r := by ring
        _ ≤ (a ^ (l - m) * a ^ (m - r)) * b ^ r :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hba _))
    exact Nat.le_trans (Nat.mul_le_mul_right _ hmono) (binom_tail_bound hba (Nat.le_trans hrm hmle))
  let W := a ^ (l - m) * b ^ m
  have hWpos : 0 < W := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
  have hpow : (W * (2 ^ m * hammingVol l r)) ^ den ≤ (W * 2 ^ l) ^ den := by
    have hdm : m * den ≤ num * l := by rw [Nat.mul_comm]; exact hml
    have hnl : num * l ≤ den * l := Nat.mul_le_mul_right l hnd
    have h5 : 2 ^ (num * l) * ((2 * a) ^ (den - num) * b ^ num) ^ l =
        2 ^ (den * l) * (a ^ ((den - num) * l) * b ^ (num * l)) := by
      have hsum : num * l + (den - num) * l = den * l := by rw [← Nat.add_mul, Nat.add_sub_of_le hnd]
      rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul]
      calc 2 ^ (num * l) * (2 ^ ((den - num) * l) * a ^ ((den - num) * l) * b ^ (num * l))
          = (2 ^ (num * l) * 2 ^ ((den - num) * l)) * (a ^ ((den - num) * l) * b ^ (num * l)) := by ring
        _ = 2 ^ (den * l) * (a ^ ((den - num) * l) * b ^ (num * l)) := by rw [← Nat.pow_add, hsum]
    have h6 : a ^ ((den - num) * l) * b ^ (num * l) ≤ a ^ ((l - m) * den) * b ^ (m * den) := by
      rw [show (l - m) * den = (den - num) * l + (num * l - m * den) from by
            rw [Nat.sub_mul, Nat.sub_mul, Nat.mul_comm l den]; omega,
        Nat.pow_add, show b ^ (num * l) = b ^ (m * den) * b ^ (num * l - m * den) from by
            rw [← Nat.pow_add, Nat.add_sub_of_le hdm]]
      calc a ^ ((den - num) * l) * (b ^ (m * den) * b ^ (num * l - m * den))
          = (a ^ ((den - num) * l) * b ^ (num * l - m * den)) * b ^ (m * den) := by ring
        _ ≤ (a ^ ((den - num) * l) * a ^ (num * l - m * den)) * b ^ (m * den) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hba _))
    calc (W * (2 ^ m * hammingVol l r)) ^ den = 2 ^ (m * den) * (W * hammingVol l r) ^ den := by
          rw [show W * (2 ^ m * hammingVol l r) = 2 ^ m * (W * hammingVol l r) by ring, Nat.mul_pow, ← Nat.pow_mul]
      _ ≤ 2 ^ (num * l) * ((a + b) ^ den) ^ l := Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hdm)
          (by calc (W * hammingVol l r) ^ den ≤ ((a + b) ^ l) ^ den := Nat.pow_le_pow_left htail_m den
                _ = ((a + b) ^ den) ^ l := by rw [← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul])
      _ ≤ 2 ^ (num * l) * ((2 * a) ^ (den - num) * b ^ num) ^ l := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hratio l)
      _ = 2 ^ (den * l) * (a ^ ((den - num) * l) * b ^ (num * l)) := h5
      _ ≤ 2 ^ (den * l) * (a ^ ((l - m) * den) * b ^ (m * den)) := Nat.mul_le_mul_left _ h6
      _ = (W * 2 ^ l) ^ den := by simp only [W, Nat.mul_pow, ← Nat.pow_mul]; rw [Nat.mul_comm den l]; ring
  refine Nat.le_of_mul_le_mul_left ?_ hWpos
  by_contra hlt
  have hlt' := Nat.pow_lt_pow_left (Nat.lt_of_not_ge hlt) (by omega : den ≠ 0)
  omega

/-- Exact pure-`ℕ` constant witness for `ε = 1/5` (`5 ^ 5 * 4 < 2 ^ 14`). -/
theorem gv_ratio_1_5 : (4 + 1) ^ 5 ≤ (2 * 4) ^ (5 - 1) * 1 ^ 1 ∧ 5 ^ 5 * 4 < 2 ^ 14 := by
  constructor <;> norm_num

/-- Exact pure-`ℕ` constant witness for `ε = 11/50` (`9 ^ 50 < 7 ^ 39 * 2 ^ 50`). -/
theorem gv_ratio_11_50 : (7 + 2) ^ 50 ≤ (2 * 7) ^ (50 - 11) * 2 ^ 11 ∧ 9 ^ 50 < 7 ^ 39 * 2 ^ 50 := by
  constructor <;> norm_num

/-- **Pure-`ℕ` Gilbert–Varshamov Code (`ε = 1/5`):** For `1 ≤ d`, `d - 1 ≤ l / 5`, and
`T < 2 ^ (l / 5)`, there exists `ECC ⊆ {0, 1}^l` of distance `≥ d` and size `T + 1`. -/
theorem gv_code_1_5 {l d T : Nat} (hd : 1 ≤ d) (hdle : d - 1 ≤ l / 5) (hT : T < 2 ^ (l / 5)) :
    ∃ C : Finset (Fin l → Bool), C.card = T + 1 ∧ IsCodeWithDist C d :=
  gv_greedy_code hd (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hT (hammingVol_pos l (d - 1)))
    (gv_vol_le_of_pure_nat_ratio (a := 4) (b := 1) (num := 1) (den := 5) (m := l / 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hdle (by omega) gv_ratio_1_5.1))

/-- **Pure-`ℕ` Gilbert–Varshamov Code (`ε = 11/50`):** For `1 ≤ d`, `d - 1 ≤ (11 * l) / 50`, and
`T < 2 ^ ((11 * l) / 50)`, there exists `ECC ⊆ {0, 1}^l` of distance `≥ d` and size `T + 1`. -/
theorem gv_code_11_50 {l d T : Nat} (hd : 1 ≤ d) (hdle : d - 1 ≤ (11 * l) / 50)
    (hT : T < 2 ^ ((11 * l) / 50)) :
    ∃ C : Finset (Fin l → Bool), C.card = T + 1 ∧ IsCodeWithDist C d :=
  gv_greedy_code hd (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hT (hammingVol_pos l (d - 1)))
    (gv_vol_le_of_pure_nat_ratio (a := 7) (b := 2) (num := 11) (den := 50) (m := (11 * l) / 50)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hdle (by omega) gv_ratio_11_50.1))

/-! ## Section 2: Sink-Inclusive Clause `1-NBP`, `1-NBP(∧)` Refutations, and Reindexing -/

/-- Deduplicates a clause keeping at most one literal per variable (`none` if tautological). -/
def simplifyClauseLits {n : Nat} : Clause n → Option (List (Lit n))
  | [] => some []
  | (v, b) :: rest =>
    match simplifyClauseLits rest with
    | none => none
    | some lits =>
      if (v, !b) ∈ lits then none
      else if (v, b) ∈ lits then some lits
      else some ((v, b) :: lits)

/-- Properties of `simplifyClauseLits`: either tautological or `Nodup`-variable equivalent. -/
theorem simplifyClauseLits_spec {n : Nat} (c : Clause n) :
    match simplifyClauseLits c with
    | none => ∀ x : Fin n → Bool, evalClause c x = true
    | some lits => (lits.map Prod.fst).Nodup ∧ ∀ x, evalClause lits x = evalClause c x := by
  induction c with
  | nil => exact ⟨List.nodup_nil, fun _ => rfl⟩
  | cons l rest ih =>
    rcases l with ⟨v, b⟩; simp only [simplifyClauseLits]
    cases hrest : simplifyClauseLits rest with
    | none =>
      rw [hrest] at ih; intro x; simp only [evalClause, List.any_cons, Bool.or_eq_true]
      exact Or.inr (by simpa [evalClause] using ih x)
    | some lits =>
      rw [hrest] at ih; rcases ih with ⟨hnodup, heval⟩
      by_cases hcomp : (v, !b) ∈ lits
      · simp only [hcomp, ↓reduceIte]; intro x; simp only [evalClause, List.any_cons, Bool.or_eq_true]
        exact if hxb : x v = b then Or.inl (by simp [evalLit, hxb]) else Or.inr (by
          change evalClause rest x = true; rw [← heval x]; simp only [evalClause, List.any_eq_true]
          exact ⟨(v, !b), hcomp, by cases hxv : x v <;> cases b <;> simp_all [evalLit]⟩)
      · by_cases hdup : (v, b) ∈ lits
        · simp only [hcomp, hdup, ↓reduceIte]; refine ⟨hnodup, fun x => ?_⟩
          rw [heval x]; simp only [evalClause, List.any_cons]
          cases hlt : evalLit (v, b) x
          · simp
          · simp only [Bool.true_or]; change evalClause rest x = true
            rw [← heval x]; simp only [evalClause, List.any_eq_true]; exact ⟨(v, b), hdup, hlt⟩
        · simp only [hcomp, hdup, ↓reduceIte]
          refine ⟨?_, fun x => by
            change (evalLit (v, b) x || evalClause lits x) = (evalLit (v, b) x || evalClause rest x); rw [heval x]⟩
          simp only [List.map_cons, List.nodup_cons]; refine ⟨fun hm => ?_, hnodup⟩
          rw [List.mem_map] at hm; rcases hm with ⟨⟨v', b'⟩, hm', hv'⟩; dsimp only at hv'; subst hv'
          exact if hbb : b' = b then hdup (hbb ▸ hm') else hcomp (by
            have : b' = !b := by cases b <;> cases b' <;> simp_all
            exact this ▸ hm')

/-- Direct table construction of a clause `1-NBP` over two sinks (`0 = sink true`, `1 = sink false`),
with literal `lits[k]` placed at node `k + 2` branching to `0` (satisfied) and `k + 1` (fallthrough). -/
def clauseNBPFromLits {n : Nat} (lits : List (Lit n)) : NBP n :=
  ⟨[.sink true, .sink false] ++ (List.range lits.length).map (fun k =>
    match lits[k]? with
    | some (v, true) => NBPNode.common v (k + 1) 0 | some (v, false) => NBPNode.common v 0 (k + 1)
    | none => NBPNode.sink false), lits.length + 1⟩

/-- Concrete sink-inclusive `1-NBP` representing a clause `c : Clause n` with size `≤ n + 2`. -/
def clauseNBP {n : Nat} (c : Clause n) : NBP n :=
  match simplifyClauseLits c with | none => NBP.const n true | some lits => clauseNBPFromLits lits

/-- Specification of `clauseNBP c`: valid `1-NBP`, sink-inclusive size `≤ n + 2`, and exact
evaluation equal to `evalClause c`. -/
theorem clauseNBP_spec {n : Nat} (c : Clause n) :
    ValidOneNBP (clauseNBP c) ∧ (clauseNBP c).size ≤ n + 2 ∧
    (∀ x : Fin n → Bool, evalNBP (clauseNBP c) x = evalClause c x) := by
  have hsimp := simplifyClauseLits_spec c; unfold clauseNBP
  cases hs : simplifyClauseLits c with
  | none => rw [hs] at hsimp; exact ⟨validOneNBP_const n true, by simp, fun x => by simp [hsimp x]⟩
  | some lits =>
    rw [hs] at hsimp; rcases hsimp with ⟨hnodup, heval⟩; set D := clauseNBPFromLits lits
    have hlen : D.nodes.length = lits.length + 2 := by simp [D, clauseNBPFromLits]
    have h0 : D.nodes[0]? = some (.sink true) := rfl; have h1 : D.nodes[1]? = some (.sink false) := rfl
    have hget : ∀ k (hk : k < lits.length), D.nodes[k + 2]? =
        some (if lits[k].2 then .common lits[k].1 (k + 1) 0 else .common lits[k].1 0 (k + 1)) := fun k hk => by
      have hle2 : ([NBPNode.sink true, NBPNode.sink false] : List (NBPNode n)).length ≤ k + 2 := by simp
      simp only [D, clauseNBPFromLits, List.getElem?_append_right hle2, List.length_cons, List.length_nil,
        Nat.zero_add, Nat.add_sub_cancel, List.getElem?_map, List.getElem?_range hk, Option.map_some,
        List.getElem?_eq_getElem hk]
      cases lits[k] with | mk v b => cases b <;> rfl
    have hdec : ∀ u w, NBPEdge D u w → w < u ∧ w < D.nodes.length := fun u w ⟨_, hst⟩ => by
      unfold NBPStep at hst; match u with
      | 0 | 1 => exact False.elim hst
      | k + 2 =>
        by_cases hk : k < lits.length
        · rw [hget k hk] at hst; cases hb : lits[k].2 <;>
            simp only [hb, ↓reduceIte, Bool.false_eq_true] at hst <;> rcases hst with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
        · rw [List.getElem?_eq_none (by omega)] at hst; exact False.elim hst
    have hpath_idx : ∀ u tr w, NBPPath D u tr w →
        (tr.map Prod.fst).Nodup ∧ ∀ p ∈ tr, ∃ j, ∃ hj : j < lits.length, j + 2 ≤ u ∧ lits[j].1 = p.1 := by
      intro u tr w hp; induction hp with
      | refl => exact ⟨List.nodup_nil, fun _ h => by cases h⟩
      | @step u v w q tr hst _ ih =>
        unfold NBPStep at hst; match u with
        | 0 | 1 => exact False.elim hst
        | k + 2 =>
          by_cases hk : k < lits.length
          · rw [hget k hk] at hst
            have hvq : (v = 0 ∨ v = k + 1) ∧ ∃ bv, q = some (lits[k].1, bv) := by
              cases hb : lits[k].2 <;> simp only [hb, ↓reduceIte, Bool.false_eq_true] at hst <;>
                rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨by omega, _, rfl⟩
            rcases hvq with ⟨hvle, bv, rfl⟩; refine ⟨?_, fun p hp' => ?_⟩
            · simp only [consOpt, List.map_cons, List.nodup_cons]; refine ⟨fun hm => ?_, ih.1⟩
              rw [List.mem_map] at hm; rcases hm with ⟨p, hp', hpv⟩; rcases ih.2 p hp' with ⟨j, hj, hjv, hlj⟩
              have hne := (List.nodup_iff_injective_getElem.mp hnodup).ne
                (a₁ := ⟨j, by simp; omega⟩) (a₂ := ⟨k, by simp; omega⟩) (by intro h; simp at h; omega)
              simp only [List.getElem_map] at hne; exact hne (hlj.trans hpv)
            · exact (List.mem_cons.mp hp').elim (fun h => h ▸ ⟨k, hk, Nat.le_refl _, rfl⟩)
                fun h => let ⟨j, hj, hjv, hlj⟩ := ih.2 p h; ⟨j, hj, by omega, hlj⟩
          · rw [List.getElem?_eq_none (by omega)] at hst; exact False.elim hst
    have hacc : ∀ k (hk : k ≤ lits.length) (x : Fin n → Bool),
        AcceptsFrom D (k + 1) x ↔ ∃ j, ∃ hj : j < k, evalLit lits[j] x = true := by
      intro k; induction k with
      | zero =>
        intro _ x; rw [acceptsFrom_sink D 1 false x h1]
        exact ⟨fun h => (by cases h), fun ⟨_, hj, _⟩ => (by omega)⟩
      | succ k ih =>
        intro hk x
        have hklt : k < lits.length := by omega
        have hnd := hget k hklt
        have hstep_acc : ∀ (sb : Bool) (lo hi : Nat), D.nodes[k + 2]? = some (.common lits[k].1 lo hi) →
            (if sb then hi else lo) = 0 → (if sb then lo else hi) = k + 1 → lits[k].2 = sb →
            (AcceptsFrom D (k + 2) x ↔ ∃ j, ∃ hj : j < k + 1, evalLit lits[j] x = true) :=
          fun sb lo hi hnd' h0' h1' hlb => by
            rw [acceptsFrom_common D (k + 2) lo hi lits[k].1 x hnd']; by_cases hxb : x lits[k].1 = sb
            · rw [hxb, h0', acceptsFrom_sink D 0 true x h0]
              exact ⟨fun _ => ⟨k, Nat.lt_succ_self k, by simp [evalLit, hxb, hlb]⟩, fun _ => rfl⟩
            · have hneq : x lits[k].1 = !sb := by cases hx : x lits[k].1 <;> cases sb <;> simp_all
              rw [show (if x lits[k].1 then hi else lo) = k + 1 from by rw [hneq]; cases sb <;> simpa using h1',
                ih (by omega) x]
              exact ⟨fun ⟨j, hj, h⟩ => ⟨j, Nat.lt_succ_of_lt hj, h⟩, fun ⟨j, hj, h⟩ =>
                if hjk : j = k then False.elim (by subst hjk; simp [evalLit, hneq, hlb] at h) else ⟨j, by omega, h⟩⟩
        cases hb : lits[k].2
        · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hnd; exact hstep_acc false 0 (k + 1) hnd rfl rfl hb
        · simp only [hb, ↓reduceIte] at hnd; exact hstep_acc true (k + 1) 0 hnd rfl rfl hb
    have hlits_le : lits.length ≤ n := by
      have hc : (lits.map Prod.fst).toFinset.card ≤ n :=
        Nat.le_trans (Finset.card_le_card (Finset.subset_univ _)) (by simp)
      rwa [List.toFinset_card_of_nodup hnodup, List.length_map] at hc
    refine ⟨⟨⟨by simp [clauseNBPFromLits], fun u w he => (hdec u w he).2,
      ⟨fun u => u, fun u w he => (hdec u w he).1⟩⟩, fun u tr w hp => (hpath_idx u tr w hp).1⟩,
      by change D.size ≤ n + 2; simp [NBP.size, hlen]; omega, fun x => ?_⟩
    apply Bool.eq_iff_iff.mpr; rw [evalNBP_eq_true_iff]
    change AcceptsFrom D (lits.length + 1) x ↔ evalClause c x = true
    rw [hacc lits.length (Nat.le_refl _) x, ← heval x, evalClause, List.any_eq_true]
    exact ⟨fun ⟨j, hj, hl⟩ => ⟨lits[j], List.getElem_mem hj, hl⟩,
      fun ⟨l, hm, hl⟩ => let ⟨j, hj, hEq⟩ := List.getElem_of_mem hm; ⟨j, hj, hEq ▸ hl⟩⟩

/-- A single step in a semantic `1-NBP(∧)` refutation of `φ` (Section 2.2). -/
def ValidOneNBPConjStep {n : Nat} (φ : CNF n) (seq : List (NBP n)) (D : NBP n) : Prop :=
  ValidOneNBP D ∧
  ((∃ c ∈ φ, ∀ x, evalNBP D x = evalClause c x) ∨
   (∃ D₁ ∈ seq, ∃ D₂ ∈ seq, ∀ x, evalNBP D x = (evalNBP D₁ x && evalNBP D₂ x)))

/-- Inductive well-formedness of a `1-NBP(∧)` derivation sequence from `φ`. -/
inductive OneNBPDeriv {n : Nat} (φ : CNF n) : List (NBP n) → Prop where
  | nil : OneNBPDeriv φ []
  | snoc {seq : List (NBP n)} {D : NBP n}
      (hprev : OneNBPDeriv φ seq) (hstep : ValidOneNBPConjStep φ seq D) :
      OneNBPDeriv φ (seq ++ [D])

/-- A semantic `1-NBP(∧)` refutation of `φ` (Section 2.2). -/
structure OneNBPRefutation {n : Nat} (φ : CNF n) where
  -- Sequence of derived `1-NBP`s.
  diagrams : List (NBP n)
  -- Every diagram is validly derived by clause introduction or semantic conjunction.
  deriv : OneNBPDeriv φ diagrams
  -- The derivation concludes with a diagram computing constant `false`.
  has_false : ∃ D ∈ diagrams, ∀ x, evalNBP D x = false

/-- Node-level variable reindexing from `Fin n` to `Fin m` via `f : Fin n → Option (Fin m)`. -/
def reindexNBPNode {n m : Nat} (f : Fin n → Option (Fin m)) : NBPNode n → NBPNode m
  | .sink b => .sink b
  | .common v lo hi => match f v with | some w => .common w lo hi | none => .guess lo hi
  | .guess l r => .guess l r

/-- Reindexes an `NBP n` to an `NBP m` of identical vertex count via `f`. -/
def reindexNBP {n m : Nat} (f : Fin n → Option (Fin m)) (D : NBP n) : NBP m :=
  ⟨D.nodes.map (reindexNBPNode f), D.root⟩

/-- `reindexNBP` preserves exact vertex count. -/
@[simp] theorem reindexNBP_size {n m : Nat} (f : Fin n → Option (Fin m)) (D : NBP n) :
    (reindexNBP f D).size = D.size := by simp [reindexNBP, NBP.size]

/-- Specification of `reindexNBP`: when `D` never queries any variable outside `f⁻¹(some _)` and
`f` has right-inverse `g` unique on mapped variables, `reindexNBP f D` is a valid `1-NBP` of
identical size computing `fun x => evalNBP D y` for any extension `y` of `x` along `g`. -/
theorem reindexNBP_spec {n m : Nat} {f : Fin n → Option (Fin m)} {g : Fin m → Fin n}
    (huniq : ∀ v : Fin n, ∀ w : Fin m, f v = some w → v = g w)
    {D : NBP n} (hD : ValidOneNBP D)
    (hdom : ∀ u tr w, NBPPath D u tr w → ∀ p ∈ tr, (f p.1).isSome = true) :
    ValidOneNBP (reindexNBP f D) ∧ (reindexNBP f D).size = D.size ∧
    (∀ (x : Fin m → Bool) (y : Fin n → Bool), (∀ w : Fin m, y (g w) = x w) →
      evalNBP (reindexNBP f D) x = evalNBP D y) := by
  have hstep_lift : ∀ u q w, NBPStep (reindexNBP f D) u q w →
      ∃ q', NBPStep D u q' w ∧ match q' with
         | none => q = none
         | some p => (∃ w', f p.1 = some w' ∧ q = some (w', p.2)) ∨ (f p.1 = none ∧ q = none) := by
    intro u q w hs; unfold NBPStep reindexNBP at hs; simp only [List.getElem?_map] at hs
    cases hget : D.nodes[u]? with
    | none => rw [hget] at hs; exact False.elim hs
    | some nd =>
      rw [hget] at hs; cases nd with
      | sink _ => exact False.elim hs
      | guess l r =>
        simp only [Option.map_some, reindexNBPNode] at hs
        exact ⟨none, by simp [NBPStep, hget, hs.2], hs.1⟩
      | common v lo hi =>
        simp only [Option.map_some, reindexNBPNode] at hs; cases hf : f v with
        | none => simp only [hf] at hs; rcases hs with ⟨rfl, rfl | rfl⟩ <;>
            [exact ⟨some (v, false), by simp [NBPStep, hget], Or.inr ⟨hf, rfl⟩⟩;
             exact ⟨some (v, true), by simp [NBPStep, hget], Or.inr ⟨hf, rfl⟩⟩]
        | some w' => simp only [hf] at hs; rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            [exact ⟨some (v, false), by simp [NBPStep, hget], Or.inl ⟨w', hf, rfl⟩⟩;
             exact ⟨some (v, true), by simp [NBPStep, hget], Or.inl ⟨w', hf, rfl⟩⟩]
  have hpath_lift : ∀ u tr w, NBPPath (reindexNBP f D) u tr w →
      ∃ tr', NBPPath D u tr' w ∧ tr = tr'.filterMap (fun p => (f p.1).map fun w' => (w', p.2)) := by
    intro u tr w hp; induction hp with
    | refl u => exact ⟨[], NBPPath.refl u, rfl⟩
    | @step u u' w q tr hs _ ih =>
      rcases ih with ⟨tr', hp', hfm⟩; rcases hstep_lift u q u' hs with ⟨q', hs', hrel⟩
      cases q' with
      | none => subst hrel; exact ⟨tr', NBPPath.step hs' hp', hfm⟩
      | some p₀ => rcases hrel with ⟨w', hfw, rfl⟩ | ⟨hfn, rfl⟩ <;>
          [exact ⟨p₀ :: tr', NBPPath.step hs' hp', by simp [consOpt, hfw, hfm]⟩;
           exact ⟨p₀ :: tr', NBPPath.step hs' hp', by simp [consOpt, hfn, hfm]⟩]
  have hvalid : ValidOneNBP (reindexNBP f D) := by
    have hedge : ∀ u w, NBPEdge (reindexNBP f D) u w → NBPEdge D u w :=
      fun u w ⟨q, hs⟩ => let ⟨q', hs', _⟩ := hstep_lift u q w hs; ⟨q', hs'⟩
    refine ⟨⟨by simpa [reindexNBP] using hD.1.root_lt,
      fun u w he => by simpa [reindexNBP] using hD.1.edges_lt u w (hedge u w he),
      by rcases hD.1.acyclic with ⟨rk, hrk⟩; exact ⟨rk, fun u w he => hrk u w (hedge u w he)⟩⟩,
      fun u tr w hp => ?_⟩
    rcases hpath_lift u tr w hp with ⟨tr', hp', hfm⟩; have hnd := hD.2 u tr' w hp'
    have hmap : tr.map Prod.fst = tr'.filterMap (fun p => f p.1) := by
      rw [hfm]; clear hfm hnd hp' hp hdom hD hedge hstep_lift hpath_lift
      induction tr' with | nil => rfl | cons p rest ih => cases hf : f p.1 <;> simp [hf, ih]
    rw [hmap]; clear hmap hfm hp' hp hdom hD hedge hstep_lift hpath_lift
    induction tr' with
    | nil => exact List.nodup_nil
    | cons p rest ih =>
      simp only [List.map_cons, List.nodup_cons] at hnd; cases hf : f p.1 with
      | none => simpa [hf] using ih hnd.2
      | some w₀ =>
        simp only [List.filterMap_cons, hf, List.nodup_cons]
        refine ⟨fun hm => ?_, ih hnd.2⟩; rw [List.mem_filterMap] at hm; rcases hm with ⟨p', hp', hfp'⟩
        exact hnd.1 (List.mem_map.mpr ⟨p', hp', (huniq p'.1 w₀ hfp').trans (huniq p.1 w₀ hf).symm⟩)
  refine ⟨hvalid, reindexNBP_size f D, fun x y hxy => ?_⟩
  apply Bool.eq_iff_iff.mpr; rw [evalNBP_eq_true_iff, evalNBP_eq_true_iff]; constructor
  · rintro ⟨tr, ⟨w, hw, hp⟩, hc⟩; rcases hpath_lift D.root tr w hp with ⟨tr', hp', hfm⟩
    have hwD : D.nodes[w]? = some (.sink true) := by
      simp only [reindexNBP, List.getElem?_map] at hw
      cases hget : D.nodes[w]? with
      | none => simp [hget] at hw
      | some nd => cases nd with
        | sink _ => simpa [hget, reindexNBPNode] using hw
        | guess _ _ => simp [hget, reindexNBPNode] at hw
        | common v _ _ =>
          rw [hget] at hw; simp only [Option.map_some, reindexNBPNode] at hw; cases hf : f v <;> simp [hf] at hw
    refine ⟨tr', ⟨w, hwD, hp'⟩, fun p hp'' => ?_⟩; have hsome := hdom D.root tr' w hp' p hp''
    cases hf : f p.1 with
    | none => simp [hf] at hsome
    | some w' => rw [huniq p.1 w' hf, hxy w']
                 exact hc (w', p.2) (by rw [hfm, List.mem_filterMap]; exact ⟨p, hp'', by simp [hf]⟩)
  · rintro ⟨tr', ⟨w, hw, hp⟩, hc⟩
    have hdrop : ∀ {u w tr}, NBPPath D u tr w → (∀ p ∈ tr, (f p.1).isSome = true) →
        NBPPath (reindexNBP f D) u (tr.filterMap fun p => (f p.1).map fun w' => (w', p.2)) w := by
      intro u w tr hp hd; induction hp with
      | refl u => exact NBPPath.refl u
      | @step u u' w q tr hs _ ih =>
        unfold NBPStep at hs; cases hget : D.nodes[u]? with
        | none => rw [hget] at hs; exact False.elim hs
        | some nd => rw [hget] at hs; cases nd with
          | sink _ => exact False.elim hs
          | guess _ _ =>
            rcases hs with ⟨rfl, hlr⟩
            exact NBPPath.step (q := none) (by simp [NBPStep, reindexNBP, hget, reindexNBPNode, hlr]) (ih hd)
          | common v _ _ =>
            have hcm : ∀ b : Bool, q = some (v, b) →
                NBPStep (reindexNBP f D) u (Option.map (fun w' => (w', b)) (f v)) u' →
                NBPPath (reindexNBP f D) u
                  ((consOpt q tr).filterMap fun p => (f p.1).map fun w' => (w', p.2)) w := by
              intro b hq hst; subst hq; have hv := hd _ (List.mem_cons_self ..)
              cases hf : f v with
              | none => simp [hf] at hv
              | some w' =>
                simp only [hf, Option.map_some] at hst
                simpa [consOpt, hf] using NBPPath.step hst (ih fun p hp' => hd p (List.mem_cons_of_mem _ hp'))
            rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hcm false rfl (by cases hf : f v <;> simp [NBPStep, reindexNBP, hget, reindexNBPNode, hf])
            · exact hcm true rfl (by cases hf : f v <;> simp [NBPStep, reindexNBP, hget, reindexNBPNode, hf])
    refine ⟨_, ⟨w, by simp [reindexNBP, hw, reindexNBPNode], hdrop hp (hdom D.root tr' w hp)⟩, fun q hq => ?_⟩
    rw [List.mem_filterMap] at hq; rcases hq with ⟨p, hp', hmap⟩; cases hf : f p.1 with
    | none => simp [hf] at hmap
    | some w' => simp only [hf, Option.map_some, Option.some.injEq] at hmap
                 subst hmap; rw [← hxy w', ← huniq p.1 w' hf]; exact hc p hp'

/-- Restricting `D` by `ρ` guarantees no remaining path queries any variable assigned by `ρ`. -/
theorem restrictNBP_path_unassigned {n : Nat} (D : NBP n) (ρ : PartialAssign n)
    {u tr w} (hp : NBPPath (restrictNBP D ρ) u tr w) : ∀ p ∈ tr, ρ p.1 = none := by
  induction hp with
  | refl => intro _ h; cases h
  | @step u v w q tr hs _ ih =>
    rcases restrictNBP_step_lift D ρ hs with ⟨q', _, hrel⟩
    cases q' with
    | none => subst hrel; exact ih
    | some p₀ =>
      rcases hrel with ⟨hnone, rfl⟩ | ⟨_, rfl⟩
      · intro p hp'; exact (List.mem_cons.mp hp').elim (fun h => h ▸ hnone) (ih p)
      · exact ih


/-- Generic trace-extraction engine for `1-NBP(∧, ∃)`: extracts a `OneNBPExec φ₂` from any
`OneNBPExec φ₁` along a clause extractor `ext`, variable unlifter `(unv, emb)`, and diagram
transformer `F` preserving validity, size, and projected semantics. -/
theorem oneNBPExec_extract {n₁ n₂ : Nat} {φ₁ : CNF n₁} {φ₂ : CNF n₂}
    (ext : Clause n₁ → Option (Clause n₂)) (hinitExt : φ₁.filterMap ext = φ₂)
    (unv : Fin n₁ → Option (Fin n₂)) (emb : Fin n₂ → Fin n₁)
    (hunv_l : ∀ j, unv (emb j) = some j) (hunv_r : ∀ v j, unv v = some j → v = emb j)
    (hvar : ∀ c c₀, ext c = some c₀ → ∀ j ∈ varsClause c₀, emb j ∈ varsClause c)
    (F : NBP n₁ → NBP n₂)
    {states : List (NBP n₁ × CNF n₁ × CNF n₁ × Finset (Fin n₁))} (h : OneNBPExec φ₁ states)
    (hF : ∀ st ∈ states, ValidOneNBP (F st.1) ∧ (F st.1).size = st.1.size ∧
      ∀ x : Fin n₂ → Bool, evalNBP (F st.1) x =
        existSet (Finset.univ.filter fun j : Fin n₂ => emb j ∈ st.2.2.2)
          (evalCNF (st.2.2.1.filterMap ext)) x) :
    ∃ tr₂ : List (NBP n₂ × CNF n₂ × CNF n₂ × Finset (Fin n₂)),
      OneNBPExec φ₂ tr₂ ∧
      maxNBPSize (tr₂.map Prod.fst) ≤ maxNBPSize (states.map Prod.fst) ∧
      totalNBPSize (tr₂.map Prod.fst) ≤ totalNBPSize (states.map Prod.fst) ∧
      (∀ st₂ ∈ tr₂, ∃ st₁ ∈ states, st₂.1.size ≤ st₁.1.size) ∧
      ((∃ D₀ C₀ Z₀, tr₂.getLast? = some (D₀, [], C₀, Z₀)) ∨
        ∀ D S C Z, states.getLast? = some (D, S, C, Z) →
          ∃ D₂, tr₂.getLast? = some (D₂, S.filterMap ext, C.filterMap ext,
            Finset.univ.filter fun j : Fin n₂ => emb j ∈ Z)) := by
  classical
  let St (k : Nat) := NBP k × CNF k × CNF k × Finset (Fin k)
  have hsk : ∀ {st₁ : St n₁} {sts : List (St n₁)} {tr₂ : List (St n₂)},
      maxNBPSize (tr₂.map Prod.fst) ≤ maxNBPSize (sts.map Prod.fst) →
      totalNBPSize (tr₂.map Prod.fst) ≤ totalNBPSize (sts.map Prod.fst) →
      (∀ s₂ ∈ tr₂, ∃ s₁ ∈ sts, s₂.1.size ≤ s₁.1.size) →
      maxNBPSize (tr₂.map Prod.fst) ≤ maxNBPSize ((sts ++ [st₁]).map Prod.fst) ∧
      totalNBPSize (tr₂.map Prod.fst) ≤ totalNBPSize ((sts ++ [st₁]).map Prod.fst) ∧
      (∀ s₂ ∈ tr₂, ∃ s₁ ∈ sts ++ [st₁], s₂.1.size ≤ s₁.1.size) := fun hm ht hp =>
    ⟨by simp only [maxNBPSize, List.map_append, List.map_singleton] at hm ⊢; rw [foldr_max_append NBP.size]; omega,
     by simp only [totalNBPSize, List.map_append, List.map_singleton, List.sum_append,
          List.sum_singleton] at ht ⊢; omega,
     fun s₂ hs₂ => let ⟨s₁, h1, h2⟩ := hp s₂ hs₂; ⟨s₁, List.mem_append_left _ h1, h2⟩⟩
  have happ : ∀ {st₁ : St n₁} {st₂ : St n₂} {sts : List (St n₁)} {tr₂ : List (St n₂)}, st₂.1.size = st₁.1.size →
      maxNBPSize (tr₂.map Prod.fst) ≤ maxNBPSize (sts.map Prod.fst) →
      totalNBPSize (tr₂.map Prod.fst) ≤ totalNBPSize (sts.map Prod.fst) →
      (∀ s₂ ∈ tr₂, ∃ s₁ ∈ sts, s₂.1.size ≤ s₁.1.size) →
      maxNBPSize ((tr₂ ++ [st₂]).map Prod.fst) ≤ maxNBPSize ((sts ++ [st₁]).map Prod.fst) ∧
      totalNBPSize ((tr₂ ++ [st₂]).map Prod.fst) ≤ totalNBPSize ((sts ++ [st₁]).map Prod.fst) ∧
      (∀ s₂ ∈ tr₂ ++ [st₂], ∃ s₁ ∈ sts ++ [st₁], s₂.1.size ≤ s₁.1.size) := fun hsz hm ht hp =>
    ⟨by simp only [maxNBPSize, List.map_append, List.map_singleton] at hm ⊢
        rw [foldr_max_append NBP.size, foldr_max_append NBP.size, hsz]; omega,
     by simp only [totalNBPSize, List.map_append, List.map_singleton, List.sum_append,
          List.sum_singleton] at ht ⊢; omega,
     fun s₂ hs₂ => (List.mem_append.mp hs₂).elim
      (fun h1 => let ⟨s₁, ha, hb⟩ := hp s₂ h1; ⟨s₁, List.mem_append_left _ ha, hb⟩)
      (fun h2 => ⟨_, by simp, (List.mem_singleton.mp h2) ▸ hsz.le⟩)⟩
  have hgl : ∀ {xs : List (St n₁)} {D₁ S₁ C₁ Z₁ D₂ S₂ C₂ Z₂},
      (xs ++ [(D₁, S₁, C₁, Z₁)]).getLast? = some (D₂, S₂, C₂, Z₂) →
      D₁ = D₂ ∧ S₁ = S₂ ∧ C₁ = C₂ ∧ Z₁ = Z₂ := fun h => by
    simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton,
      Option.some.injEq] at h; cases h; exact ⟨rfl, rfl, rfl, rfl⟩
  have hsp_last : ∀ {α : Type} {xs : List α} {a : α}, xs.getLast? = some a →
      xs = xs.dropLast ++ [a] := fun {α xs a} h => by
    have hne : xs ≠ [] := fun h0 => by simp [h0] at h
    exact (Option.some.inj ((List.getLast?_eq_some_getLast hne).symm.trans h)) ▸ (List.dropLast_append_getLast hne).symm
  induction h with
  | init =>
    refine ⟨[(NBP.const n₂ true, φ₂, [], ∅)], OneNBPExec.init, by simp [maxNBPSize], by simp [totalNBPSize],
      fun st hst => ⟨_, List.mem_singleton_self _, by rw [List.mem_singleton.mp hst]; simp⟩,
      Or.inr fun _ _ _ _ hl => by
        simp only [List.getLast?_singleton, Option.some.injEq, Prod.mk.injEq] at hl
        rcases hl with ⟨rfl, rfl, rfl, rfl⟩; exact ⟨NBP.const n₂ true, by simp [hinitExt]⟩⟩
  | @join tr D D' S₁ S₂ C c Z hprev _ _ ih =>
    rcases ih (fun s hs => hF s (List.mem_append_left _ hs)) with ⟨tr₂, hex₂, hmax, htot, hpt, hres⟩
    rcases hsk (st₁ := (D', S₁ ++ S₂, c :: C, Z)) hmax htot hpt with ⟨hmax_s, htot_s, hpt_s⟩
    rcases hres with hfin | hsync
    · exact ⟨tr₂, hex₂, hmax_s, htot_s, hpt_s, Or.inl hfin⟩
    · rcases hsync D (S₁ ++ c :: S₂) C Z (by simp) with ⟨D₂, hDlast⟩
      cases hcl : ext c with
      | none =>
        refine ⟨tr₂, hex₂, hmax_s, htot_s, hpt_s, Or.inr fun _ _ _ _ hl => ?_⟩
        rcases hgl hl with ⟨rfl, rfl, rfl, rfl⟩
        exact ⟨D₂, by simpa [List.filterMap_append, List.filterMap_cons, hcl] using hDlast⟩
      | some c₀ =>
        have hFD' := hF (D', S₁ ++ S₂, c :: C, Z) (by simp); dsimp only at hFD'
        have hDlast' : tr₂.getLast? = some (D₂, S₁.filterMap ext ++ c₀ :: S₂.filterMap ext,
            C.filterMap ext, Finset.univ.filter fun j : Fin n₂ => emb j ∈ Z) := by
          simpa [List.filterMap_append, List.filterMap_cons, hcl] using hDlast
        have hsplit := hsp_last hDlast'; have hinv₂ := oneNBPExec_invariant hex₂ _ (List.mem_of_getLast? hDlast')
        let newSt : St n₂ := (F D', S₁.filterMap ext ++ S₂.filterMap ext, c₀ :: C.filterMap ext,
          Finset.univ.filter fun j : Fin n₂ => emb j ∈ Z)
        have hex' : OneNBPExec φ₂ (tr₂ ++ [newSt]) := by
          rw [hsplit] at hex₂ ⊢; refine OneNBPExec.join hex₂ hFD'.1 fun x => ?_
          rw [hFD'.2.2 x, hinv₂.2.2.2 x, List.filterMap_cons, hcl]
          exact (existSet_evalCNF_cons (fun j hj hvc => hinv₂.2.2.1 j hj
            ((mem_varsCNF _ j).mpr ⟨c₀, List.mem_append_right _ (List.mem_cons_self ..), hvc⟩)) x).symm
        rcases happ (st₁ := (D', S₁ ++ S₂, c :: C, Z)) (st₂ := newSt) hFD'.2.1 hmax htot hpt with ⟨hm', ht', hp'⟩
        refine ⟨_, hex', hm', ht', hp', Or.inr fun _ _ _ _ hl => ?_⟩
        rcases hgl hl with ⟨rfl, rfl, rfl, rfl⟩; exact ⟨F D', by simp [newSt, List.filterMap_append, hcl]⟩
  | @project tr D D' S C Z v hprev _ hfreeV _ _ ih =>
    rcases ih (fun s hs => hF s (List.mem_append_left _ hs)) with ⟨tr₂, hex₂, hmax, htot, hpt, hres⟩
    rcases hsk (st₁ := (D', S, C, insert v Z)) hmax htot hpt with ⟨hmax_s, htot_s, hpt_s⟩
    rcases hres with hfin | hsync
    · exact ⟨tr₂, hex₂, hmax_s, htot_s, hpt_s, Or.inl hfin⟩
    · rcases hsync D S C Z (by simp) with ⟨D₂, hDlast⟩
      by_cases hSemp : S.filterMap ext = []
      · exact ⟨tr₂, hex₂, hmax_s, htot_s, hpt_s, Or.inl ⟨D₂, _, _, by rwa [hSemp] at hDlast⟩⟩
      · cases hu : unv v with
        | none =>
          have hZsame : (Finset.univ.filter fun j : Fin n₂ => emb j ∈ insert v Z) =
              Finset.univ.filter fun j : Fin n₂ => emb j ∈ Z := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            exact ⟨fun h => h.resolve_left (fun hEq => by rw [← hEq, hunv_l j] at hu; cases hu), Or.inr⟩
          refine ⟨tr₂, hex₂, hmax_s, htot_s, hpt_s, Or.inr fun _ _ _ _ hl => ?_⟩
          rcases hgl hl with ⟨rfl, rfl, rfl, rfl⟩; rw [hZsame]; exact ⟨D₂, hDlast⟩
        | some j₀ =>
          have hvEq : v = emb j₀ := hunv_r v j₀ hu; subst hvEq
          have hFD' := hF (D', S, C, insert (emb j₀) Z) (by simp); dsimp only at hFD'
          have hsplit := hsp_last hDlast; have hinv₂ := oneNBPExec_invariant hex₂ _ (List.mem_of_getLast? hDlast)
          have hfreeJ : j₀ ∉ varsCNF (S.filterMap ext) := fun hm => hfreeV (by
            rw [mem_varsCNF] at hm ⊢; rcases hm with ⟨c₀, hc₀, hjc⟩; rw [List.mem_filterMap] at hc₀
            rcases hc₀ with ⟨c, hcS, hEq⟩; exact ⟨c, hcS, hvar c c₀ hEq j₀ hjc⟩)
          have hZins : (Finset.univ.filter fun j : Fin n₂ => emb j ∈ insert (emb j₀) Z) =
              insert j₀ (Finset.univ.filter fun j : Fin n₂ => emb j ∈ Z) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            exact ⟨fun h => h.imp (fun hEq => Option.some.inj (by rw [← hunv_l j, hEq, hunv_l j₀])) id,
              fun h => h.imp (fun hEq => by subst hEq; rfl) id⟩
          let newSt : St n₂ := (F D', S.filterMap ext, C.filterMap ext,
            insert j₀ (Finset.univ.filter fun j : Fin n₂ => emb j ∈ Z))
          have hex' : OneNBPExec φ₂ (tr₂ ++ [newSt]) := by
            rw [hsplit] at hex₂ ⊢; refine OneNBPExec.project hex₂ hSemp hfreeJ hFD'.1 fun x => ?_
            rw [hFD'.2.2 x, hZins, existSet_insert]; unfold existVar; rw [hinv₂.2.2.2, hinv₂.2.2.2]
          rcases happ (st₁ := (D', S, C, insert (emb j₀) Z)) (st₂ := newSt) hFD'.2.1 hmax htot hpt with ⟨hm', ht', hp'⟩
          refine ⟨_, hex', hm', ht', hp', Or.inr fun _ _ _ _ hl => ?_⟩
          rcases hgl hl with ⟨rfl, rfl, rfl, rfl⟩; rw [hZins]; exact ⟨F D', by simp [newSt]⟩

/-! ## Section 3: Lifting Formula `F(Φ, Ψ)`, `Claim 11`, and `Theorem 10` (Section 3.1) -/

/-- Total number of variables in `F(Φ, Ψ)` for `Φ : CNF m` and `Ψ : CNF n`: `n + 2 * n * m`. -/
abbrev liftNumVars (n m : Nat) : Nat := n + 2 * (n * m)

/-- Bijection indexing `x_i` (`Sum.inl i`), `y^{(i)}_j` (`Sum.inr (false, i, j)`), and
`z^{(i)}_j` (`Sum.inr (true, i, j)`) into `Fin (liftNumVars n m)`. -/
noncomputable def liftEquiv (n m : Nat) : (Fin n ⊕ (Bool × Fin n × Fin m)) ≃ Fin (liftNumVars n m) :=
  Fintype.equivFinOfCardEq (by simp [liftNumVars])

/-- Embeds `x_i` (`i : Fin n`) into `Fin (liftNumVars n m)`. -/
noncomputable def liftX {n m : Nat} (i : Fin n) : Fin (liftNumVars n m) := liftEquiv n m (Sum.inl i)

/-- Embeds `y^{(i)}_j` (`b = false`) or `z^{(i)}_j` (`b = true`) into `Fin (liftNumVars n m)`. -/
noncomputable def liftT {n m : Nat} (b : Bool) (i : Fin n) (j : Fin m) : Fin (liftNumVars n m) :=
  liftEquiv n m (Sum.inr (b, i, j))

/-- Renames all variables in a clause via `g : Fin a → Fin b`. -/
def renameClause {a b : Nat} (g : Fin a → Fin b) (c : Clause a) : Clause b := c.map fun l => (g l.1, l.2)

/-- Evaluation of `renameClause g c` pulls back along `g`. -/
@[simp] theorem evalClause_renameClause {a b : Nat} (g : Fin a → Fin b) (c : Clause a) (x : Fin b → Bool) :
    evalClause (renameClause g c) x = evalClause c (fun i => x (g i)) := by
  induction c with
  | nil => rfl
  | cons l r ih =>
    change (evalLit (g l.1, l.2) x || evalClause (renameClause g r) x) =
      (evalLit l (fun i => x (g i)) || evalClause r (fun i => x (g i)))
    rw [ih]; rfl

/-- Injectivity of `renameClause` when `g` is injective. -/
theorem renameClause_injective {a b : Nat} {g : Fin a → Fin b} (hg : Function.Injective g) :
    Function.Injective (renameClause g) :=
  List.map_injective_iff.mpr fun ⟨v₁, b₁⟩ ⟨v₂, b₂⟩ h => by
    rcases Prod.mk.inj h with ⟨hv, hb⟩; exact Prod.ext (hg hv) hb

/-- Reconstructs a clause whose literals all lie in the domain of a partial inverse `unv` of `emb`. -/
theorem renameClause_filterMap_of_all {a b : Nat} (unv : Fin a → Option (Fin b)) (emb : Fin b → Fin a)
    (hr : ∀ v j, unv v = some j → v = emb j) (rs : Clause a) (ha : rs.all (fun l => (unv l.1).isSome) = true) :
    rs = renameClause emb (rs.filterMap fun l => (unv l.1).map fun j => (j, l.2)) := by
  induction rs with
  | nil => rfl
  | cons l r ih =>
    simp only [List.all_cons, Bool.and_eq_true] at ha
    cases hu : unv l.1 with | none => simp [hu] at ha | some j =>
      simp only [List.filterMap_cons, hu, Option.map_some, renameClause, List.map_cons]
      rw [← hr l.1 j hu]; exact congrArg _ (ih ha.2)

/-- Prepends a guard literal `l` to every clause of a CNF formula (`l ∨ φ`). -/
def guardCNF {a : Nat} (l : Lit a) (φ : CNF a) : CNF a := φ.map (fun c => l :: c)

/-- Lifting formula `F(Φ, Ψ) := Ψ(x) ∧ ⋀_{i < n} ((x_i ∨ Φ(y^{(i)})) ∧ (¬x_i ∨ Φ(z^{(i)})))`
with `Φ : CNF m` and `Ψ : CNF n` (Section 3.1). -/
noncomputable def formulaF {n m : Nat} (Φ : CNF m) (Ψ : CNF n) : CNF (liftNumVars n m) :=
  Ψ.map (renameClause liftX) ++
  (List.finRange n).flatMap fun i =>
    guardCNF (liftX i, true) (Φ.map (renameClause (liftT false i))) ++
    guardCNF (liftX i, false) (Φ.map (renameClause (liftT true i)))

/-- If `Ψ` is unsatisfiable then `F(Φ, Ψ)` is unsatisfiable. -/
theorem formulaF_unsat_of_psi_unsat {n m : Nat} {Φ : CNF m} {Ψ : CNF n} (hu : ¬ IsSat Ψ) :
    ¬ IsSat (formulaF Φ Ψ) := by
  rintro ⟨x, hx⟩; apply hu; refine ⟨fun i => x (liftX i), ?_⟩
  simp only [evalCNF, List.all_eq_true] at hx ⊢; intro c hc
  simpa using hx _ (List.mem_append_left _ (List.mem_map.mpr ⟨c, hc, rfl⟩))

/-- Partial inverse mapping `liftX i ↦ some i`. -/
noncomputable def unliftX {n m : Nat} (v : Fin (liftNumVars n m)) : Option (Fin n) :=
  match (liftEquiv n m).symm v with | Sum.inl i => some i | Sum.inr _ => none

/-- Partial inverse mapping `liftT b i₀ j ↦ some j`. -/
noncomputable def unliftT {n m : Nat} (b : Bool) (i₀ : Fin n) (v : Fin (liftNumVars n m)) : Option (Fin m) :=
  match (liftEquiv n m).symm v with
  | Sum.inr (b', i, j) => if b' = b ∧ i = i₀ then some j else none
  | Sum.inl _ => none

/-- Extracts the original `Ψ`-clauses present in a subset `C` of `F(Φ, Ψ)`. -/
noncomputable def psiClausesOf {n m : Nat} (Ψ : CNF n) (C : CNF (liftNumVars n m)) : CNF n :=
  Ψ.filter fun c => decide (renameClause liftX c ∈ C)

/-- Any `OneNBPExec` containing some state satisfying `P` has a prefix ending at the first `P`-state. -/
theorem oneNBPExec_first_bad {n : Nat} {φ : CNF n}
    (P : (NBP n × CNF n × CNF n × Finset (Fin n)) → Prop)
    {states : List (NBP n × CNF n × CNF n × Finset (Fin n))} (h : OneNBPExec φ states)
    (hinit : ¬ P (NBP.const n true, φ, [], ∅)) (hex : ∃ s ∈ states, P s) :
    ∃ (pref : List (NBP n × CNF n × CNF n × Finset (Fin n))) (st : _),
      OneNBPExec φ (pref ++ [st]) ∧ (∀ s ∈ pref, ¬ P s) ∧ P st ∧
      (∀ s ∈ pref ++ [st], s ∈ states) := by
  classical
  have hstep : ∀ {xs : List (NBP n × CNF n × CNF n × Finset (Fin n))} {st' : _},
      OneNBPExec φ (xs ++ [st']) →
      ((∃ s ∈ xs, P s) → ∃ pref st, OneNBPExec φ (pref ++ [st]) ∧ (∀ s ∈ pref, ¬ P s) ∧ P st ∧
        (∀ s ∈ pref ++ [st], s ∈ xs)) →
      (∃ s ∈ xs ++ [st'], P s) →
      ∃ pref st, OneNBPExec φ (pref ++ [st]) ∧ (∀ s ∈ pref, ¬ P s) ∧ P st ∧
        (∀ s ∈ pref ++ [st], s ∈ xs ++ [st']) := fun {xs st'} hex' ih' hxs => by
    by_cases hp : ∃ s ∈ xs, P s
    · rcases ih' hp with ⟨pref, st, hex₁, hno, hP, hsub⟩
      exact ⟨pref, st, hex₁, hno, hP, fun s hs => List.mem_append_left _ (hsub s hs)⟩
    · push Not at hp
      have hP' : P st' := by
        rcases hxs with ⟨s, hs, hPs⟩; rw [List.mem_append, List.mem_singleton] at hs
        exact hs.elim (fun hm => False.elim (hp s hm hPs)) (fun hEq => hEq ▸ hPs)
      exact ⟨xs, st', hex', hp, hP', fun _ hs => hs⟩
  induction h with
  | init => rcases hex with ⟨s, hs, hP⟩; rw [List.mem_singleton] at hs; exact False.elim (hinit (hs ▸ hP))
  | join hprev hD' heval ih => exact hstep (OneNBPExec.join hprev hD' heval) ih hex
  | project hprev hne hfree hD' heval ih => exact hstep (OneNBPExec.project hprev hne hfree hD' heval) ih hex

/-- Joined clause sets grow monotonically along any `OneNBPExec`. -/
theorem oneNBPExec_joined_mono {n : Nat} {φ : CNF n}
    {sts : List (NBP n × CNF n × CNF n × Finset (Fin n))} (h : OneNBPExec φ sts)
    (De : NBP n) (Se Ce : CNF n) (Ze : Finset (Fin n)) (hl : sts.getLast? = some (De, Se, Ce, Ze)) :
    ∀ s ∈ sts, ∀ c ∈ s.2.2.1, c ∈ Ce := by
  induction h generalizing De Se Ce Ze with
  | init =>
    intro s hs; rw [List.mem_singleton.mp hs]
    simp only [List.getLast?_singleton, Option.some.injEq, Prod.mk.injEq] at hl
    rcases hl with ⟨rfl, rfl, rfl, rfl⟩; exact fun _ h => h
  | @join _ D _ S₁ S₂ C c Z _ _ _ ih =>
    simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton,
      Option.some.injEq, Prod.mk.injEq] at hl; rcases hl with ⟨rfl, rfl, rfl, rfl⟩
    exact fun s hs => (List.mem_append.mp hs).elim
      (fun h1 _ hd => List.mem_cons_of_mem _ (ih D (S₁ ++ c :: S₂) C Z (by simp) s h1 _ hd))
      (fun h2 => (List.mem_singleton.mp h2) ▸ fun _ hd => hd)
  | @project _ D _ S C Z _ _ _ _ _ _ ih =>
    simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton,
      Option.some.injEq, Prod.mk.injEq] at hl; rcases hl with ⟨rfl, rfl, rfl, rfl⟩
    exact fun s hs => (List.mem_append.mp hs).elim (ih D S C Z (by simp) s)
      (fun h2 => (List.mem_singleton.mp h2) ▸ fun _ hd => hd)

/-- Case 1 partial assignment `ρ`: leaves `x_i` free and sets all `y^{(i)}_j, z^{(i)}_j := β j`. -/
noncomputable def case1Assign {n m : Nat} (β : Fin m → Bool) : PartialAssign (liftNumVars n m) := fun v =>
  match (liftEquiv n m).symm v with | Sum.inl _ => none | Sum.inr (_, _, j) => some (β j)

/-- Case 1 derivation builder for `Theorem 10`. -/
theorem theorem10_case1_deriv {n m : Nat} {Φ : CNF m} {Ψ : CNF n} {β : Fin m → Bool}
    (hβ : evalCNF Φ β = true)
    {states : List (NBP (liftNumVars n m) × CNF (liftNumVars n m) × CNF (liftNumVars n m) ×
      Finset (Fin (liftNumVars n m)))}
    (h : OneNBPExec (formulaF Φ Ψ) states)
    (hnoX : ∀ st ∈ states, ∀ i : Fin n, liftX (m := m) i ∉ st.2.2.2) :
    ∃ seq : List (NBP n), OneNBPDeriv Ψ seq ∧
      (∀ D ∈ seq, D.size ≤ n + 2 ∨ ∃ st ∈ states, D.size ≤ st.1.size) ∧
      (∀ D S C Z, states.getLast? = some (D, S, C, Z) →
        (∀ x : Fin n → Bool, evalCNF (psiClausesOf Ψ C) x = true) ∨
        ∃ D' ∈ seq, ∀ x : Fin n → Bool, evalNBP D' x = evalCNF (psiClausesOf Ψ C) x) := by
  classical
  have hliftX_inj : Function.Injective (liftX (n := n) (m := m)) := fun _ _ h =>
    Sum.inl.inj ((liftEquiv n m).injective h)
  have hux_u : ∀ v (i : Fin n), unliftX (m := m) v = some i → v = liftX i := fun v i hu => by
    unfold unliftX at hu; cases heq : (liftEquiv n m).symm v with
    | inl i' => simp only [heq, Option.some.injEq] at hu; subst hu; exact (liftEquiv n m).symm_apply_eq.mp heq
    | inr _ => simp [heq] at hu
  have hgl : ∀ {xs : List (NBP (liftNumVars n m) × CNF (liftNumVars n m) × CNF (liftNumVars n m) ×
      Finset (Fin (liftNumVars n m)))} {D₁ S₁ C₁ Z₁ D₂ S₂ C₂ Z₂},
      (xs ++ [(D₁, S₁, C₁, Z₁)]).getLast? = some (D₂, S₂, C₂, Z₂) →
      D₁ = D₂ ∧ S₁ = S₂ ∧ C₁ = C₂ ∧ Z₁ = Z₂ := fun h => by
    simpa only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton,
      Option.some.injEq, Prod.mk.injEq] using h
  induction h with
  | init =>
    refine ⟨[], OneNBPDeriv.nil, fun _ h => (by cases h), fun _ _ _ _ hl => ?_⟩
    simp only [List.getLast?_singleton, Option.some.injEq, Prod.mk.injEq] at hl
    rcases hl with ⟨rfl, rfl, rfl, rfl⟩; exact Or.inl fun _ => by simp [psiClausesOf, evalCNF]
  | @join tr D D' S₁ S₂ C c Z hprev hD' heval ih =>
    rcases ih (fun st hst => hnoX st (List.mem_append_left _ hst)) with ⟨seq, hder, hsz, hlast⟩
    have hst_new := oneNBPExec_invariant (OneNBPExec.join hprev hD' heval) (D', S₁ ++ S₂, c :: C, Z) (by simp)
    have hsub_new : ∀ d ∈ c :: C, d ∈ formulaF Φ Ψ := fun d hd => hst_new.2.1.subset (List.mem_append_right _ hd)
    have hnoXZ : ∀ i : Fin n, liftX (m := m) i ∉ Z := hnoX (D', S₁ ++ S₂, c :: C, Z) (by simp)
    have hsz_lift : ∀ E ∈ seq, E.size ≤ n + 2 ∨
        ∃ st ∈ (tr ++ [(D, S₁ ++ c :: S₂, C, Z)]) ++ [(D', S₁ ++ S₂, c :: C, Z)], E.size ≤ st.1.size := fun E h =>
      (hsz E h).imp id fun ⟨st, hs, hl⟩ => ⟨st, List.mem_append_left _ hs, hl⟩
    by_cases hpsi : ∃ c₀ ∈ Ψ, c = renameClause liftX c₀
    · rcases hpsi with ⟨c₀, hc₀, rfl⟩
      let ρ := case1Assign (n := n) β; let Dr := reindexNBP unliftX (restrictNBP D' ρ)
      have hdom : ∀ u trp w, NBPPath (restrictNBP D' ρ) u trp w → ∀ p ∈ trp, (unliftX p.1).isSome = true :=
        fun _ _ _ hp p hp' => by
          have hn := restrictNBP_path_unassigned D' ρ hp p hp'
          unfold ρ case1Assign at hn; unfold unliftX; cases heq : (liftEquiv n m).symm p.1 <;> simp [heq] at hn ⊢
      have hDr := reindexNBP_spec hux_u (restrictNBP_validOneNBP hD' ρ) hdom
      have hDr_eval : ∀ x : Fin n → Bool, evalNBP Dr x = evalCNF (psiClausesOf Ψ (renameClause liftX c₀ :: C)) x := by
        intro x; let y : Fin (liftNumVars n m) → Bool := fun v => match unliftX v with | some i => x i | none => false
        have hxy : ∀ i : Fin n, y (liftX i) = x i := fun i => by simp [y, unliftX, liftX]
        have hρX : ∀ i : Fin n, ρ.apply y (liftX i) = x i := fun i => by
          rw [PartialAssign.apply, show ρ (liftX i) = none from by simp [ρ, case1Assign, liftX], Option.getD_none, hxy]
        rw [hDr.2.2 x y hxy, restrictNBP_eval, hst_new.2.2.2]
        apply Bool.eq_iff_iff.mpr; rw [existSet_eq_true_iff]; constructor
        · rintro ⟨w, hagree, hw⟩; simp only [evalCNF, List.all_eq_true] at hw ⊢; intro d hd
          rw [psiClausesOf, List.mem_filter] at hd; have hdw := hw _ (of_decide_eq_true hd.2)
          rw [evalClause_renameClause, show (fun i => w (liftX i)) = x from funext fun i => by
            rw [hagree _ (hnoXZ i), hρX i]] at hdw; exact hdw
        · intro hx; refine ⟨ρ.apply y, fun _ _ => rfl, ?_⟩
          simp only [evalCNF, List.all_eq_true] at hx hβ ⊢; intro d hd
          rcases List.mem_append.mp (hsub_new d hd) with hp' | hT
          · rw [List.mem_map] at hp'; rcases hp' with ⟨d₀, hd₀, rfl⟩
            rw [evalClause_renameClause, show (fun i => ρ.apply y (liftX i)) = x from funext hρX]
            exact hx d₀ (List.mem_filter.mpr ⟨hd₀, decide_eq_true hd⟩)
          · rw [List.mem_flatMap] at hT; rcases hT with ⟨i, _, hTi⟩
            rcases List.mem_append.mp hTi with hy | hz <;>
              (rw [guardCNF, List.mem_map] at *; rcases ‹∃ _, _› with ⟨e, he, rfl⟩;
               rw [List.mem_map] at he; rcases he with ⟨d₀, hd₀, rfl⟩;
               simp only [evalClause, List.any_cons, Bool.or_eq_true]; right;
               change evalClause (renameClause _ d₀) _ = true; rw [evalClause_renameClause];
               rw [show (fun j => ρ.apply y (liftT _ i j)) = β from funext fun j => by
                 simp [PartialAssign.apply, ρ, case1Assign, liftT]]; exact hβ d₀ hd₀)
      have hcl_eq : ∀ x : Fin n → Bool,
          evalCNF (psiClausesOf Ψ (renameClause liftX c₀ :: C)) x =
            (evalCNF (psiClausesOf Ψ C) x && evalClause c₀ x) := fun x => Bool.eq_iff_iff.mpr (by
        simp only [evalCNF, List.all_eq_true, Bool.and_eq_true, psiClausesOf, List.mem_filter,
          decide_eq_true_eq, List.mem_cons]
        exact ⟨fun h1 => ⟨fun d ⟨hd, hC⟩ => h1 d ⟨hd, Or.inr hC⟩, h1 c₀ ⟨hc₀, Or.inl rfl⟩⟩,
          fun ⟨h1, h2⟩ d ⟨hd, hor⟩ => hor.elim (fun hEq => (renameClause_injective hliftX_inj hEq) ▸ h2)
            (fun hC => h1 d ⟨hd, hC⟩)⟩)
      have hfin_last : ∀ (sq : List (NBP n)), Dr ∈ sq →
          ∀ D₂ S₂' C₂ Z₂, ((tr ++ [(D, S₁ ++ renameClause liftX c₀ :: S₂, C, Z)]) ++
            [(D', S₁ ++ S₂, renameClause liftX c₀ :: C, Z)]).getLast? = some (D₂, S₂', C₂, Z₂) →
            (∀ x : Fin n → Bool, evalCNF (psiClausesOf Ψ C₂) x = true) ∨
            ∃ D'' ∈ sq, ∀ x : Fin n → Bool, evalNBP D'' x = evalCNF (psiClausesOf Ψ C₂) x := fun sq hm _ _ _ _ hl => by
        rcases hgl hl with ⟨rfl, rfl, rfl, rfl⟩; exact Or.inr ⟨Dr, hm, hDr_eval⟩
      have hDr_sz : ∀ E ∈ [Dr], E.size ≤ n + 2 ∨
          ∃ st ∈ (tr ++ [(D, S₁ ++ renameClause liftX c₀ :: S₂, C, Z)]) ++
            [(D', S₁ ++ S₂, renameClause liftX c₀ :: C, Z)], E.size ≤ st.1.size := fun E h =>
        Or.inr ⟨(D', S₁ ++ S₂, renameClause liftX c₀ :: C, Z), by simp, by rw [List.mem_singleton.mp h]; simp [Dr]⟩
      rcases hlast D (S₁ ++ renameClause liftX c₀ :: S₂) C Z (by simp) with hall | ⟨Dp, hDp, hDpe⟩
      · exact ⟨seq ++ [Dr], OneNBPDeriv.snoc hder ⟨hDr.1, Or.inl ⟨c₀, hc₀, fun x => by
            rw [hDr_eval x, hcl_eq x, hall x]; simp⟩⟩,
          fun E hE => (List.mem_append.mp hE).elim (hsz_lift E) (hDr_sz E), hfin_last _ (by simp)⟩
      · have hcsp := clauseNBP_spec c₀
        exact ⟨(seq ++ [clauseNBP c₀]) ++ [Dr],
          OneNBPDeriv.snoc (OneNBPDeriv.snoc hder ⟨hcsp.1, Or.inl ⟨c₀, hc₀, hcsp.2.2⟩⟩)
            ⟨hDr.1, Or.inr ⟨Dp, List.mem_append_left _ hDp, clauseNBP c₀, by simp, fun x => by
              rw [hDr_eval x, hcl_eq x, hDpe x, hcsp.2.2 x]⟩⟩,
          fun E hE => (List.mem_append.mp hE).elim
            (fun h1 => (List.mem_append.mp h1).elim (hsz_lift E) fun h => Or.inl (List.mem_singleton.mp h ▸ hcsp.2.1))
            (hDr_sz E), hfin_last _ (by simp)⟩
    · have hsame : psiClausesOf Ψ (c :: C) = psiClausesOf Ψ C := List.filter_congr fun d hd => Bool.eq_iff_iff.mpr (by
        simp only [decide_eq_true_eq, List.mem_cons]
        exact ⟨fun h => h.elim (fun hEq => False.elim (hpsi ⟨d, hd, hEq.symm⟩)) id, Or.inr⟩)
      exact ⟨seq, hder, hsz_lift, fun _ _ _ _ hl => by
        rcases hgl hl with ⟨rfl, rfl, rfl, rfl⟩; rw [hsame]; exact hlast D (S₁ ++ c :: S₂) C Z (by simp)⟩
  | @project tr D D' S C Z v hprev _ _ _ _ ih =>
    rcases ih (fun st hst => hnoX st (List.mem_append_left _ hst)) with ⟨seq, hder, hsz, hlast⟩
    exact ⟨seq, hder, fun E hE => (hsz E hE).imp id fun ⟨st, hs, hl⟩ => ⟨st, List.mem_append_left _ hs, hl⟩,
      fun _ _ _ _ hl => by rcases hgl hl with ⟨rfl, rfl, rfl, rfl⟩; exact hlast D S C Z (by simp)⟩

/-- Extracts an underlying nonempty `Φ`-clause from the active `(b, i₀)` block of `F(Φ, Ψ)`. -/
noncomputable def extractActClause {n m : Nat} (b : Bool) (i₀ : Fin n) :
    Clause (liftNumVars n m) → Option (Clause m)
  | [] => none
  | (v, p) :: rest =>
    if v = liftX i₀ ∧ p = !b ∧ rest ≠ [] ∧ rest.all (fun l => (unliftT b i₀ l.1).isSome) then
      some (rest.filterMap fun l => (unliftT b i₀ l.1).map fun j => (j, l.2))
    else none

/-- Case 2 partial assignment `ρ`: assigns `x := α` and inactive `y`/`z` blocks to `β`. -/
noncomputable def case2Assign {n m : Nat} (i₀ : Fin n) (α : Fin n → Bool) (β : Fin m → Bool) :
    PartialAssign (liftNumVars n m) := fun v =>
  match (liftEquiv n m).symm v with
  | Sum.inl i => some (α i)
  | Sum.inr (b, i, j) => if b = α i₀ ∧ i = i₀ then none else some (β j)

/-- **Claim 11 (Itsykson–Ovcharov 2024, Section 3.1):** From any prefix of a `1-NBP(∧, ∃)`
execution on `F(Φ, Ψ)` prior to projecting `x_{i₀}`, where joined `Ψ`-clauses are satisfied by `α`,
restricting by `case2Assign i₀ α β` extracts a valid `1-NBP(∧, ∃)` execution on `Φ`. -/
theorem claim11_extract_phi_track {n m : Nat} {Φ : CNF m} {Ψ : CNF n} {i₀ : Fin n}
    {α : Fin n → Bool} {β : Fin m → Bool} (hβ : evalCNF Φ β = true)
    {states : List (NBP (liftNumVars n m) × CNF (liftNumVars n m) × CNF (liftNumVars n m) ×
      Finset (Fin (liftNumVars n m)))}
    (h : OneNBPExec (formulaF Φ Ψ) states)
    (hnoX : ∀ st ∈ states, ∀ i : Fin n, liftX (m := m) i ∉ st.2.2.2)
    (hα : ∀ st ∈ states, evalCNF (psiClausesOf Ψ st.2.2.1) α = true) :
    ∃ trΦ : List (NBP m × CNF m × CNF m × Finset (Fin m)),
      OneNBPExec Φ trΦ ∧
      (∀ stΦ ∈ trΦ, ∃ st ∈ states, stΦ.1.size ≤ st.1.size) ∧
      ((∃ D₀ C₀ Z₀, trΦ.getLast? = some (D₀, [], C₀, Z₀)) ∨
        ∀ D S C Z, states.getLast? = some (D, S, C, Z) →
          ∃ DΦ, trΦ.getLast? = some (DΦ, S.filterMap (extractActClause (α i₀) i₀),
            C.filterMap (extractActClause (α i₀) i₀),
            Finset.univ.filter fun j : Fin m => liftT (α i₀) i₀ j ∈ Z)) := by
  classical
  have hnilΦ : [] ∉ Φ := fun hm => by
    simp only [evalCNF, List.all_eq_true] at hβ; have := hβ [] hm; simp [evalClause] at this
  have hu_l : ∀ j : Fin m, unliftT (α i₀) i₀ (liftT (α i₀) i₀ j) = some j := fun j => by
    simp [unliftT, liftT]
  have hu_r : ∀ v (j : Fin m), unliftT (α i₀) i₀ v = some j → v = liftT (α i₀) i₀ j := fun v j hu => by
    unfold unliftT at hu; cases heq : (liftEquiv n m).symm v with
    | inl _ => simp [heq] at hu
    | inr t =>
      rcases t with ⟨b', i', j'⟩; simp only [heq] at hu
      by_cases hc : b' = α i₀ ∧ i' = i₀
      · simp only [hc, and_self, ↓reduceIte, Option.some.injEq] at hu; rcases hc with ⟨rfl, rfl⟩; subst hu
        exact (liftEquiv n m).symm_apply_eq.mp heq
      · simp [hc] at hu
  have hact_ok : ∀ c : Clause m, c ≠ [] →
      extractActClause (α i₀) i₀ ((liftX i₀, !(α i₀)) :: renameClause (liftT (α i₀) i₀) c) = some c := fun c hne => by
    have hne' : renameClause (liftT (α i₀) i₀) c ≠ [] := by cases c <;> simp [renameClause] at hne ⊢
    have hall : (renameClause (liftT (α i₀) i₀) c).all (fun l => (unliftT (α i₀) i₀ l.1).isSome) = true :=
      List.all_eq_true.mpr fun l hl => by
        rw [renameClause, List.mem_map] at hl; rcases hl with ⟨l₀, _, rfl⟩; simp [hu_l l₀.1]
    dsimp only [extractActClause]; split_ifs with hcond
    · congr 1; simp [renameClause, List.filterMap_map, hu_l]
    · exact False.elim (hcond ⟨rfl, rfl, hne', hall⟩)
  have hact_inv : ∀ c c₀, extractActClause (m := m) (α i₀) i₀ c = some c₀ →
      c = (liftX i₀, !(α i₀)) :: renameClause (liftT (α i₀) i₀) c₀ ∧ c₀ ≠ [] := fun c c₀ heq => by
    cases c with | nil => simp [extractActClause] at heq | cons hd rest =>
      rcases hd with ⟨v, p⟩; dsimp only [extractActClause] at heq; split_ifs at heq with hc
      · cases heq; rcases hc with ⟨rfl, rfl, hne, hall⟩
        have hE := renameClause_filterMap_of_all _ _ hu_r rest hall
        exact ⟨congrArg _ hE, fun h0 => hne (by rw [hE, h0]; rfl)⟩
  have hinitExt : (formulaF Φ Ψ).filterMap (extractActClause (α i₀) i₀) = Φ := by
    have hpsi : (Ψ.map (renameClause (liftX (n := n) (m := m)))).filterMap (extractActClause (α i₀) i₀) = [] :=
      List.filterMap_eq_nil_iff.mpr fun c hc => by
        rw [List.mem_map] at hc; rcases hc with ⟨c₀, _, rfl⟩
        cases hE : extractActClause (α i₀) i₀ (renameClause liftX c₀) with
        | none => rfl
        | some c₁ =>
          rcases hact_inv _ _ hE with ⟨hf, hne⟩; cases c₁ with | nil => exact False.elim (hne rfl) | cons l₁ _ =>
            have hm : (liftT (α i₀) i₀ l₁.1, l₁.2) ∈ renameClause liftX c₀ :=
              hf ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..)
            rw [renameClause, List.mem_map] at hm; rcases hm with ⟨_, _, hl'⟩
            cases (liftEquiv n m).injective (Prod.mk.inj hl').1
    have hgn : ∀ i pol (b : Bool), (i ≠ i₀ ∨ pol ≠ !(α i₀)) →
        (guardCNF (liftX i, pol) (Φ.map (renameClause (liftT b i)))).filterMap (extractActClause (α i₀) i₀) = [] :=
      fun i pol b hne => List.filterMap_eq_nil_iff.mpr fun c hc => by
        rw [guardCNF, List.mem_map] at hc; rcases hc with ⟨_, _, rfl⟩; dsimp only [extractActClause]
        split_ifs with hc
        · exact False.elim (hne.elim (· (Sum.inl.inj ((liftEquiv n m).injective hc.1))) (· hc.2.1))
        · rfl
    have hga : (guardCNF (liftX i₀, !(α i₀)) (Φ.map (renameClause (liftT (α i₀) i₀)))).filterMap
        (extractActClause (α i₀) i₀) = Φ := by
      simp only [guardCNF, List.filterMap_map, Function.comp_def]
      rw [List.filterMap_congr (g := some) fun c hc => hact_ok c (fun h => hnilΦ (h ▸ hc))]; simp
    unfold formulaF; rw [List.filterMap_append, hpsi, List.nil_append, List.filterMap_flatMap,
      List.flatMap_congr (g := fun i => if i = i₀ then Φ else []) fun i _ => by
        rw [List.filterMap_append]; by_cases hi : i = i₀
        · subst hi; simp only [↓reduceIte]; cases hb : α i
          · rw [show (guardCNF (liftX i, false) _).filterMap _ = [] from by
              simpa [hb] using hgn i false true (by simp [hb]), List.append_nil]; simpa [hb] using hga
          · rw [show (guardCNF (liftX i, true) _).filterMap _ = [] from by
              simpa [hb] using hgn i true false (by simp [hb]), List.nil_append]; simpa [hb] using hga
        · simp only [hi, ↓reduceIte]; rw [hgn i true false (Or.inl hi), hgn i false true (Or.inl hi), List.append_nil]]
    have hfl : ∀ xs : List (Fin n), xs.Nodup → i₀ ∈ xs → xs.flatMap (fun i => if i = i₀ then Φ else []) = Φ := by
      intro xs hnd hm; induction xs with | nil => cases hm | cons a r ih =>
        rw [List.nodup_cons] at hnd; simp only [List.flatMap_cons]; by_cases ha : a = i₀
        · subst ha; simp only [↓reduceIte]
          have hr : r.flatMap (fun i => if i = a then Φ else []) = [] :=
            List.flatMap_eq_nil_iff.mpr fun x hx => by simp [show x ≠ a from fun h => hnd.1 (h ▸ hx)]
          rw [hr, List.append_nil]
        · simp only [ha, ↓reduceIte, List.nil_append]; exact ih hnd.2 ((List.mem_cons.mp hm).resolve_left (Ne.symm ha))
    exact hfl (List.finRange n) (List.nodup_finRange n) (List.mem_finRange i₀)
  have hvar : ∀ c c₀, extractActClause (m := m) (α i₀) i₀ c = some c₀ →
      ∀ j ∈ varsClause c₀, liftT (α i₀) i₀ j ∈ varsClause c := fun c c₀ hEq j hj => by
    rcases hact_inv c c₀ hEq with ⟨rfl, _⟩; rcases (mem_varsClause c₀ j).mp hj with ⟨pol, hl⟩
    exact (mem_varsClause _ _).mpr ⟨pol, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(j, pol), hl, rfl⟩)⟩
  let ρ := case2Assign i₀ α β; have hinv := oneNBPExec_invariant h
  rcases oneNBPExec_extract (extractActClause (α i₀) i₀) hinitExt (unliftT (α i₀) i₀) (liftT (α i₀) i₀)
      hu_l hu_r hvar (fun D => reindexNBP (unliftT (α i₀) i₀) (restrictNBP D ρ)) h (fun st hst => by
    have hdom : ∀ u trp w, NBPPath (restrictNBP st.1 ρ) u trp w →
        ∀ p ∈ trp, (unliftT (α i₀) i₀ p.1).isSome = true := by
      intro u trp w hp p hp'; have hn := restrictNBP_path_unassigned st.1 ρ hp p hp'
      unfold ρ case2Assign at hn; unfold unliftT
      cases heq : (liftEquiv n m).symm p.1 with
      | inl _ => simp [heq] at hn
      | inr t => rcases t with ⟨b', i', j'⟩; simp only [heq] at hn ⊢
                 by_cases hc : b' = α i₀ ∧ i' = i₀ <;> simp [hc] at hn ⊢
    have hsp := reindexNBP_spec hu_r (restrictNBP_validOneNBP (hinv st hst).1 ρ) hdom
    refine ⟨hsp.1, by simp, fun x => ?_⟩
    let y : Fin (liftNumVars n m) → Bool := fun v => match unliftT (α i₀) i₀ v with | some j => x j | none => false
    have hxy : ∀ j : Fin m, y (liftT (α i₀) i₀ j) = x j := fun j => by simp [y, hu_l j]
    rw [hsp.2.2 x y hxy, restrictNBP_eval, (hinv st hst).2.2.2]
    have hsub : ∀ c ∈ st.2.2.1, c ∈ formulaF Φ Ψ := fun c hc => (hinv st hst).2.1.subset (List.mem_append_right _ hc)
    apply Bool.eq_iff_iff.mpr; rw [existSet_eq_true_iff, existSet_eq_true_iff]; constructor
    · rintro ⟨w, hag, hw⟩
      refine ⟨fun j => w (liftT (α i₀) i₀ j), fun j hj => ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        dsimp only; rw [hag _ hj, PartialAssign.apply,
          show ρ (liftT (α i₀) i₀ j) = none from by simp [ρ, case2Assign, liftT], Option.getD_none, hxy j]
      · simp only [evalCNF, List.all_eq_true] at hw ⊢; intro c₀ hc₀
        rw [List.mem_filterMap] at hc₀; rcases hc₀ with ⟨c, hcC, hE⟩; rcases hact_inv c c₀ hE with ⟨rfl, _⟩
        have hcw := hw _ hcC; simp only [evalClause, List.any_cons, Bool.or_eq_true] at hcw
        have hwx : w (liftX i₀) = α i₀ := by
          rw [hag _ (hnoX st hst i₀), PartialAssign.apply]; simp [ρ, case2Assign, liftX]
        rcases hcw with hg | ht
        · simp only [evalLit, hwx] at hg; cases α i₀ <;> simp at hg
        · change evalClause (renameClause (liftT (α i₀) i₀) c₀) w = true at ht; rwa [evalClause_renameClause] at ht
    · rintro ⟨u, hag, hu⟩
      let w : Fin (liftNumVars n m) → Bool := fun v =>
        match unliftT (α i₀) i₀ v with | some j => u j | none => ρ.apply y v
      have hwX : ∀ i : Fin n, w (liftX i) = α i := fun i => by
        simp [w, unliftT, liftX, PartialAssign.apply, ρ, case2Assign]
      have hcopy : ∀ (b : Bool) (i : Fin n) (c₀ : Clause m), c₀ ∈ Φ →
          ((liftX i, !b) :: renameClause (liftT b i) c₀) ∈ st.2.2.1 →
          evalClause ((liftX i, !b) :: renameClause (liftT b i) c₀) w = true := by
        intro b i c₀ hc₀ hcC; by_cases ha : b = α i₀ ∧ i = i₀
        · rcases ha with ⟨rfl, rfl⟩; simp only [evalClause, List.any_cons, Bool.or_eq_true]; right
          change evalClause (renameClause (liftT (α i) i) c₀) w = true; rw [evalClause_renameClause]
          rw [show (fun j => w (liftT (α i) i j)) = u from funext fun j => by simp [w, hu_l j]]
          simp only [evalCNF, List.all_eq_true] at hu
          exact hu c₀ (List.mem_filterMap.mpr ⟨_, hcC, hact_ok c₀ (fun h0 => hnilΦ (h0 ▸ hc₀))⟩)
        · by_cases hi : i = i₀
          · subst hi; simp only [evalClause, List.any_cons, Bool.or_eq_true]; left
            simp only [evalLit, hwX i]; cases h1 : α i <;> cases h2 : b <;> simp_all
          · simp only [evalClause, List.any_cons, Bool.or_eq_true]; right
            change evalClause (renameClause (liftT b i) c₀) w = true; rw [evalClause_renameClause]
            rw [show (fun j => w (liftT b i j)) = β from funext fun j => by
              simp [w, unliftT, liftT, PartialAssign.apply, ρ, case2Assign, hi]]
            simp only [evalCNF, List.all_eq_true] at hβ; exact hβ c₀ hc₀
      refine ⟨w, fun v hv => ?_, ?_⟩
      · cases hu' : unliftT (α i₀) i₀ v with
        | none => simp [w, hu']
        | some j =>
          have hE := hu_r v j hu'; subst hE
          have hρj : ρ (liftT (α i₀) i₀ j) = none := by simp [ρ, case2Assign, liftT]
          simp only [w, hu', PartialAssign.apply, hρj, Option.getD_none, hxy j]; exact hag j (by simp [hv])
      · have hαs := hα st hst; simp only [evalCNF, List.all_eq_true] at hαs ⊢; intro c hcC
        rcases List.mem_append.mp (hsub c hcC) with hp' | hT
        · rw [List.mem_map] at hp'; rcases hp' with ⟨c₀, hc₀, rfl⟩
          rw [evalClause_renameClause, show (fun i => w (liftX i)) = α from funext hwX]
          exact hαs c₀ (List.mem_filter.mpr ⟨hc₀, decide_eq_true hcC⟩)
        · rw [List.mem_flatMap] at hT; rcases hT with ⟨i, _, hTi⟩
          rcases List.mem_append.mp hTi with hy | hz <;>
            (rw [guardCNF, List.mem_map] at *; rcases ‹∃ _, _› with ⟨_, hd', rfl⟩
             rw [List.mem_map] at hd'; rcases hd' with ⟨c₀, hc₀, rfl⟩; exact hcopy _ i c₀ hc₀ hcC)) with
    ⟨trΦ, hexΦ, _, _, hpt, hres⟩
  exact ⟨trΦ, hexΦ, hpt, hres⟩

/-- **Theorem 10 (Itsykson–Ovcharov 2024, Section 3.1, sink-inclusive & variable-count repaired):**
For satisfiable `Φ : CNF m` and unsatisfiable `Ψ : CNF n`, if every `1-NBP(∧, ∃)` track on `Φ`
contains a diagram of size `≥ S₁` and every `1-NBP(∧)` refutation of `Ψ` contains a diagram of
size `≥ S₂` with `n + 2 < S₂`, then every `1-NBP(∧, ∃)` track on `F(Φ, Ψ)` contains a diagram of
size `≥ min S₁ S₂`. -/
theorem theorem10_oneNBP_lifting {n m : Nat} {Φ : CNF m} {Ψ : CNF n}
    (hΦsat : IsSat Φ) (hΨunsat : ¬ IsSat Ψ) {S₁ S₂ : Nat} (hS₂ : n + 2 < S₂)
    (hΦ : ∀ T : OneNBPTrack Φ, ∃ D ∈ T.diagrams, S₁ ≤ D.size)
    (hΨ : ∀ R : OneNBPRefutation Ψ, ∃ D ∈ R.diagrams, S₂ ≤ D.size)
    (T : OneNBPTrack (formulaF Φ Ψ)) :
    ∃ D ∈ T.diagrams, min S₁ S₂ ≤ D.size := by
  classical
  rcases hΦsat with ⟨β, hβ⟩
  let bad : (NBP (liftNumVars n m) × CNF (liftNumVars n m) × CNF (liftNumVars n m) ×
      Finset (Fin (liftNumVars n m))) → Prop :=
    fun st => (¬ IsSat (psiClausesOf Ψ st.2.2.1)) ∨ (∃ i : Fin n, liftX (m := m) i ∈ st.2.2.2)
  have hinit : ¬ bad (NBP.const (liftNumVars n m) true, formulaF Φ Ψ, [], ∅) := by
    rintro (huns | ⟨_, hm⟩)
    · exact huns ⟨fun _ => false, by simp [psiClausesOf, evalCNF]⟩
    · exact Finset.notMem_empty _ hm
  have hex : ∃ st ∈ T.states, bad st := by
    rcases T.finished with ⟨D, C, Z, hlast⟩
    have hmem : (D, [], C, Z) ∈ T.states := List.mem_of_getLast? hlast
    refine ⟨(D, [], C, Z), hmem, Or.inl ?_⟩
    have hperm := (oneNBPExec_invariant T.exec (D, [], C, Z) hmem).2.1; simp only [List.nil_append] at hperm
    have hEq : psiClausesOf Ψ C = Ψ := by
      unfold psiClausesOf; rw [List.filter_eq_self]
      intro c hc; exact decide_eq_true (hperm.symm.subset (List.mem_append_left _ (List.mem_map.mpr ⟨c, hc, rfl⟩)))
    rwa [hEq]
  rcases oneNBPExec_first_bad bad T.exec hinit hex with ⟨pref, ⟨Ds, Ss, Cs, Zs⟩, hexP, hnoP, hbad, hsub⟩
  by_cases hcase1 : ∀ i : Fin n, liftX (m := m) i ∉ Zs
  · have hnoX : ∀ s ∈ pref ++ [(Ds, Ss, Cs, Zs)], ∀ i : Fin n, liftX (m := m) i ∉ s.2.2.2 := fun s hs i =>
      (List.mem_append.mp hs).elim (fun hp hm => hnoP s hp (Or.inr ⟨i, hm⟩))
        (fun hlast => (List.mem_singleton.mp hlast) ▸ hcase1 i)
    have huns : ¬ IsSat (psiClausesOf Ψ Cs) := hbad.elim id fun ⟨i, hm⟩ => False.elim (hcase1 i hm)
    rcases theorem10_case1_deriv hβ hexP hnoX with ⟨seq, hder, hsz, hlast⟩
    rcases hlast Ds Ss Cs Zs (by simp) with hall | ⟨Dfalse, hDf_mem, hDf_eval⟩
    · exact False.elim (huns ⟨fun _ => false, hall _⟩)
    · have hfalse : ∀ x, evalNBP Dfalse x = false := fun x => by
        rw [hDf_eval x]; cases he : evalCNF (psiClausesOf Ψ Cs) x with
        | false => rfl | true => exact False.elim (huns ⟨x, he⟩)
      rcases hΨ ⟨seq, hder, ⟨Dfalse, hDf_mem, hfalse⟩⟩ with ⟨E, hE, hES₂⟩; rcases hsz E hE with hle | ⟨st', hst', hle⟩
      · omega
      · exact ⟨st'.1, List.mem_map.mpr ⟨st', hsub st' hst', rfl⟩,
          Nat.le_trans (Nat.min_le_right _ _) (Nat.le_trans hES₂ hle)⟩
  · push Not at hcase1; rcases hcase1 with ⟨i₀, hi₀⟩
    generalize hsts : pref ++ [(Ds, Ss, Cs, Zs)] = sts at hexP
    cases hexP with
    | init =>
      have h1 := congrArg List.getLast? hsts; simp at h1; rcases h1 with ⟨_, _, _, rfl⟩
      exact False.elim (Finset.notMem_empty _ hi₀)
    | @join tr Dp D' S₁ S₂ Cp c Zp hprev _ _ =>
      have hpref := List.append_inj_left' hsts rfl
      have hlast := List.append_inj_right' hsts rfl
      injection hlast with hlast; cases hlast
      exact False.elim (hnoP (Dp, S₁ ++ c :: S₂, Cp, Zs) (by rw [hpref]; simp) (Or.inr ⟨i₀, hi₀⟩))
    | @project tr Dp D' Sp Cp Zp v hprev _ hfreeV _ _ =>
      have hpref := List.append_inj_left' hsts rfl
      have hlast := List.append_inj_right' hsts rfl
      injection hlast with hlast; cases hlast; subst hpref
      have hv_eq : v = liftX i₀ := ((Finset.mem_insert.mp hi₀).resolve_right
        fun hmZ => hnoP (Dp, Ss, Cs, Zp) (by simp) (Or.inr ⟨i₀, hmZ⟩)).symm
      subst hv_eq; rcases (by by_contra huns; exact hnoP (Dp, Ss, Cs, Zp) (by simp) (Or.inl huns) :
        IsSat (psiClausesOf Ψ Cs)) with ⟨α, hαp⟩
      have hαall : ∀ s ∈ tr ++ [(Dp, Ss, Cs, Zp)], evalCNF (psiClausesOf Ψ s.2.2.1) α = true := by
        intro s hs; simp only [evalCNF, List.all_eq_true, psiClausesOf, List.mem_filter,
          decide_eq_true_eq] at hαp ⊢
        intro c ⟨hcΨ, hc1⟩; exact hαp c ⟨hcΨ, oneNBPExec_joined_mono hprev Dp Ss Cs Zp (by simp) s hs _ hc1⟩
      rcases claim11_extract_phi_track (i₀ := i₀) hβ hprev
          (fun s hs i hm => hnoP s hs (Or.inr ⟨i, hm⟩)) hαall with ⟨trΦ, hexΦ, hszΦ, hres⟩
      have hfin : ∃ D₀ C₀ Z₀, trΦ.getLast? = some (D₀, [], C₀, Z₀) := hres.elim id fun hsync => by
        rcases hsync Dp Ss Cs Zp (by simp) with ⟨DΦ, hDlast⟩
        have hSemp : Ss.filterMap (extractActClause (α i₀) i₀) = [] :=
          List.filterMap_eq_nil_iff.mpr fun c hcSp => by
            cases c with | nil => rfl | cons hd _ =>
              rcases hd with ⟨v', p'⟩; dsimp only [extractActClause]; split_ifs with hc
              · exact False.elim (hfreeV ((mem_varsCNF Ss _).mpr
                  ⟨_, hcSp, (mem_varsClause _ _).mpr ⟨p', hc.1 ▸ List.mem_cons_self ..⟩⟩))
              · rfl
        exact ⟨DΦ, _, _, by rwa [hSemp] at hDlast⟩
      rcases hΦ ⟨trΦ, hexΦ, hfin⟩ with ⟨DΦ, hDΦ, hS₁⟩
      rcases List.mem_map.mp hDΦ with ⟨stΦ, hstΦ, rfl⟩; rcases hszΦ stΦ hstΦ with ⟨st', hst', hle⟩
      exact ⟨st'.1, List.mem_map.mpr ⟨st', hsub st' (List.mem_append_left _ hst'), rfl⟩,
        Nat.le_trans (Nat.min_le_left _ _) (Nat.le_trans hS₁ hle)⟩

/-! ## Section 4: `1-NBP` Erasure List-Decoding Lower Bound (`Theorem 15`, Section 3.2) -/

/-- A binary code `C ⊆ {0, 1}^n` is `(K, L)`-erasure list-decodable iff every partial specification
fixing at least `K` coordinates matches at most `L` codewords in `C`. -/
def IsErasureListDecodable {n : Nat} (C : Finset (Fin n → Bool)) (K L : Nat) : Prop :=
  ∀ I : Finset (Fin n), K ≤ I.card → ∀ f : Fin n → Bool, (C.filter fun c => ∀ i ∈ I, c i = f i).card ≤ L

/-- Every vertex reached by a path from an in-bounds vertex of a valid `NBP` is in-bounds. -/
theorem nbpPath_target_lt {n : Nat} {D : NBP n} (hD : ValidNBP D) {u w : Nat} {tr : List (Fin n × Bool)}
    (hu : u < D.nodes.length) (hp : NBPPath D u tr w) : w < D.nodes.length := by
  induction hp with
  | refl => exact hu
  | step hs _ ih => exact ih (hD.edges_lt _ _ ⟨_, hs⟩)

/-- Splitting a directed path in an `NBP` after exactly `k ≤ tr.length` variable queries. -/
theorem nbpPath_split_at {n : Nat} {D : NBP n} {u w : Nat} {tr : List (Fin n × Bool)}
    (hp : NBPPath D u tr w) : ∀ k ≤ tr.length,
    ∃ v tr₁ tr₂, NBPPath D u tr₁ v ∧ NBPPath D v tr₂ w ∧ tr = tr₁ ++ tr₂ ∧ tr₁.length = k := by
  induction hp with
  | refl u => intro k hk; simp only [List.length_nil, Nat.le_zero] at hk; subst hk
              exact ⟨u, [], [], NBPPath.refl u, NBPPath.refl u, rfl, rfl⟩
  | @step u u' w q tr hs hrest ih =>
    intro k hk; cases q with
    | none =>
      rcases ih k hk with ⟨v, tr₁, tr₂, h1, h2, hcat, hlen⟩; exact ⟨v, tr₁, tr₂, NBPPath.step hs h1, h2, hcat, hlen⟩
    | some p =>
      cases k with
      | zero => exact ⟨u, [], p :: tr, NBPPath.refl u, NBPPath.step hs hrest, rfl, rfl⟩
      | succ k' =>
        rcases ih k' (by simpa [consOpt] using hk) with ⟨v, tr₁, tr₂, h1, h2, hcat, hlen⟩
        exact ⟨v, p :: tr₁, tr₂, NBPPath.step hs h1, h2, by simp [consOpt, hcat], by simp [hlen]⟩

/-- **Repaired Theorem 15 (Itsykson–Ovcharov 2024, Section 3.2):** For any `(K, L)`-erasure
list-decodable code `C ⊆ {0, 1}^n` and projected coordinate set `Kvars` satisfying the exact
pure-`ℕ` parity threshold `K ≤ (n - |Kvars|) / 2`, every `1-NBP` computing `∃_{Kvars} χ_C`
satisfies `|C| ≤ L ^ 2 * D.size`. -/
theorem theorem15_oneNBP_erasure_lb {n K L : Nat} {C : Finset (Fin n → Bool)}
    (hdec : IsErasureListDecodable C K L) (Kvars : Finset (Fin n)) (hK : K ≤ (n - Kvars.card) / 2)
    {D : NBP n} (hD : ValidOneNBP D)
    (heval : ∀ x, evalNBP D x = existSet Kvars (fun y => decide (y ∈ C)) x) :
    C.card ≤ L ^ 2 * D.size := by
  classical
  let U : Finset (Fin n) := Finset.univ \ Kvars
  have hUcard : U.card = n - Kvars.card := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Kvars)
    simp only [Finset.card_univ, Fintype.card_fin] at h1; dsimp only [U]; omega
  by_cases hLbig : 2 ^ (U.card / 2) ≤ L
  · rcases Finset.exists_subset_card_eq (by simp; omega : K ≤ (Finset.univ : Finset (Fin n)).card) with ⟨I₀, _, hI₀⟩
    calc C.card = ∑ g : I₀ → Bool, (C.filter fun c => (fun i : I₀ => c i.val) = g).card :=
          Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _
      _ ≤ ∑ _g : I₀ → Bool, L := Finset.sum_le_sum fun g _ => Nat.le_trans (Finset.card_le_card fun c hc => by
          simp only [Finset.mem_filter] at hc ⊢
          exact ⟨hc.1, fun i hi => by simp only [hi, ↓reduceDIte]; exact congrFun hc.2 ⟨i, hi⟩⟩)
          (hdec I₀ (by omega) (fun i => if h : i ∈ I₀ then g ⟨i, h⟩ else false))
      _ = 2 ^ K * L := by simp [hI₀]
      _ ≤ L * L := Nat.mul_le_mul_right L (Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hLbig)
      _ = L ^ 2 := (sq L).symm
      _ ≤ L ^ 2 * D.size := Nat.le_mul_of_pos_right _ hD.1.size_pos
  · have hLlt : L < 2 ^ (U.card / 2) := Nat.lt_of_not_ge hLbig
    let D' := projectNBPList D Kvars.toList; have hsp := projectNBPList_spec hD Kvars.toList
    have hD'eval : ∀ x, evalNBP D' x = existSet Kvars (fun y => decide (y ∈ C)) x := fun x => by
      rw [hsp.2.2.1 x, Finset.toList_toFinset, existSet_congr Kvars heval x, existSet_idem]
    let m := (U.card + 1) / 2
    have hsubU : ∀ {u tr w}, NBPPath D' u tr w → (tr.map Prod.fst).toFinset ⊆ U := fun hp v hv => by
      rw [List.mem_toFinset, List.mem_map] at hv; rcases hv with ⟨p, hp', rfl⟩
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hk =>
        hsp.2.2.2 _ _ _ hp p hp' (Finset.mem_toList.mpr hk)⟩
    have hlong : ∀ c ∈ C, ∀ tr, AcceptTrace D' D'.root tr → TraceConsistent tr c → m ≤ tr.length := by
      intro c _ tr ⟨w, hw, hp⟩ hcon; by_contra hlt; push Not at hlt
      let Q : Finset (Fin n) := (tr.map Prod.fst).toFinset
      have hQU : Q ⊆ U := hsubU hp
      have hQle : Q.card ≤ tr.length := Nat.le_trans (List.toFinset_card_le _) (by simp)
      rcases Finset.exists_subset_card_eq (by have := Finset.card_sdiff_add_card_eq_card hQU; omega :
        U.card / 2 ≤ (U \ Q).card) with ⟨F, hFsub, hFcard⟩
      have hFU : F ⊆ U := Finset.Subset.trans hFsub Finset.sdiff_subset
      have hwit : ∀ g : F → Bool, ∃ cg ∈ C,
          (∀ i (hi : i ∈ F), cg i = g ⟨i, hi⟩) ∧ (∀ i ∈ U \ F, cg i = c i) := fun g => by
        let xg : Fin n → Bool := fun i => if h : i ∈ F then g ⟨i, h⟩ else c i
        have hacc' : evalNBP D' xg = true := (evalNBP_eq_true_iff D' xg).mpr ⟨tr, ⟨w, hw, hp⟩, fun p hp' => by
          have hpF : p.1 ∉ F := fun h =>
            (Finset.mem_sdiff.mp (hFsub h)).2 (List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp', rfl⟩))
          simp [xg, hpF, hcon p hp']⟩
        rw [hD'eval, existSet_eq_true_iff] at hacc'; rcases hacc' with ⟨cg, hag, hcg⟩
        refine ⟨cg, of_decide_eq_true hcg, fun i hi => ?_, fun i hi => ?_⟩
        · simpa [xg, hi] using hag i (Finset.mem_sdiff.mp (hFU hi)).2
        · simpa [xg, (Finset.mem_sdiff.mp hi).2] using hag i (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hi).1).2
      choose fg hfg using hwit
      have hinj : Function.Injective fg := fun g₁ g₂ hEq => funext fun i => by
        rw [← (hfg g₁).2.1 i.val i.property, hEq, (hfg g₂).2.1 i.val i.property]
      have hcard : 2 ^ (U.card / 2) ≤ L := calc
        2 ^ (U.card / 2) = ((Finset.univ : Finset (F → Bool)).image fg).card := by
            rw [Finset.card_image_of_injective _ hinj]; simp [hFcard]
        _ ≤ (C.filter fun y => ∀ i ∈ U \ F, y i = c i).card := Finset.card_le_card fun y hy => by
            rw [Finset.mem_image] at hy; rcases hy with ⟨g, _, rfl⟩
            exact Finset.mem_filter.mpr ⟨(hfg g).1, (hfg g).2.2⟩
        _ ≤ L := hdec (U \ F) (by have := Finset.card_sdiff_add_card_eq_card hFU; omega) c
      omega
    have hsplit_c : ∀ c : Fin n → Bool, c ∈ C →
        ∃ (v : Fin D'.size) (tr₁ tr₂ : List (Fin n × Bool)) (w : Nat),
          D'.nodes[w]? = some (.sink true) ∧ NBPPath D' D'.root tr₁ v.val ∧ NBPPath D' v.val tr₂ w ∧
          tr₁.length = m ∧ TraceConsistent tr₁ c ∧ TraceConsistent tr₂ c := fun c hc => by
      have hacc : evalNBP D' c = true := by rw [hD'eval]; exact existSet_of_true _ _ c (decide_eq_true hc)
      rcases (evalNBP_eq_true_iff D' c).mp hacc with ⟨tr, ⟨w, hw, hp⟩, hcon⟩
      rcases nbpPath_split_at hp m (hlong c hc tr ⟨w, hw, hp⟩ hcon) with ⟨v, tr₁, tr₂, h1, h2, rfl, hlen⟩
      exact ⟨⟨v, nbpPath_target_lt hsp.1.1 hsp.1.1.root_lt h1⟩, tr₁, tr₂, w, hw, h1, h2, hlen,
        fun p hp' => hcon p (List.mem_append_left _ hp'), fun p hp' => hcon p (List.mem_append_right _ hp')⟩
    let mid : (Fin n → Bool) → Fin D'.size := fun c =>
      if hc : c ∈ C then (hsplit_c c hc).choose else ⟨D'.root, hsp.1.1.root_lt⟩
    have hfib_le : ∀ v : Fin D'.size, (C.filter fun c => mid c = v).card ≤ L ^ 2 := fun v => by
      set S := C.filter fun c => mid c = v; by_cases hne : S.Nonempty
      · rcases hne with ⟨c₀, hc₀⟩; have hc₀C : c₀ ∈ C := (Finset.mem_filter.mp hc₀).1
        have hmid₀ : (hsplit_c c₀ hc₀C).choose = v := by simpa [mid, hc₀C] using (Finset.mem_filter.mp hc₀).2
        rcases (hsplit_c c₀ hc₀C).choose_spec with ⟨tr₁₀, _, _, _, h1₀, _, hlen₀, hcon₁₀, _⟩; rw [hmid₀] at h1₀
        let I : Finset (Fin n) := (tr₁₀.map Prod.fst).toFinset; let J : Finset (Fin n) := U \ I
        have hIU : I ⊆ U := hsubU h1₀
        have hIcard : I.card = m := by rw [List.toFinset_card_of_nodup (hsp.1.2 _ _ _ h1₀), List.length_map, hlen₀]
        have hJcard : J.card = U.card / 2 := by have := Finset.card_sdiff_add_card_eq_card hIU; dsimp only [J]; omega
        let T : Finset (Fin n → Bool) := C.filter fun t => ∀ i ∈ I, t i = c₀ i
        have hSsub : S ⊆ T.biUnion fun t => C.filter fun z => ∀ j ∈ J, z j = t j := fun c hc => by
          have hcC : c ∈ C := (Finset.mem_filter.mp hc).1
          have hmidc : (hsplit_c c hcC).choose = v := by simpa [mid, hcC] using (Finset.mem_filter.mp hc).2
          rcases (hsplit_c c hcC).choose_spec with ⟨_, tr₂c, wc, hwc, _, h2c, _, _, hcon₂c⟩; rw [hmidc] at h2c
          have hcat := h1₀.trans h2c; have hnd : ((tr₁₀ ++ tr₂c).map Prod.fst).Nodup := hsp.1.2 _ _ _ hcat
          let yc : Fin n → Bool := fun i => if i ∈ I then c₀ i else c i
          have hacc' : evalNBP D' yc = true := (evalNBP_eq_true_iff D' yc).mpr ⟨_, ⟨wc, hwc, hcat⟩, fun p hp' =>
            (List.mem_append.mp hp').elim
              (fun h1 => by have hpI : p.1 ∈ I := List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, h1, rfl⟩)
                            simp only [yc, hpI, ↓reduceIte, hcon₁₀ p h1])
              (fun h2 => by
                have hpI : p.1 ∉ I := fun hI => by
                  rw [List.mem_toFinset] at hI; rw [List.map_append, List.nodup_append] at hnd
                  exact hnd.2.2 p.1 hI p.1 (List.mem_map.mpr ⟨p, h2, rfl⟩) rfl
                simp only [yc, hpI, ↓reduceIte, hcon₂c p h2])⟩
          rw [hD'eval, existSet_eq_true_iff] at hacc'; rcases hacc' with ⟨tc, hag, htc⟩
          refine Finset.mem_biUnion.mpr ⟨tc, Finset.mem_filter.mpr ⟨of_decide_eq_true htc, fun i hi => by
            simpa [yc, hi] using hag i (Finset.mem_sdiff.mp (hIU hi)).2⟩, Finset.mem_filter.mpr ⟨hcC, fun j hj => ?_⟩⟩
          have h := hag j (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hj).1).2
          simp [yc, (Finset.mem_sdiff.mp hj).2] at h; exact h.symm
        calc S.card ≤ (T.biUnion fun t => C.filter fun z => ∀ j ∈ J, z j = t j).card := Finset.card_le_card hSsub
          _ ≤ ∑ t ∈ T, (C.filter fun z => ∀ j ∈ J, z j = t j).card := Finset.card_biUnion_le
          _ ≤ ∑ _t ∈ T, L := Finset.sum_le_sum fun t _ => hdec J (by omega) t
          _ = T.card * L := by simp
          _ ≤ L * L := Nat.mul_le_mul_right L (hdec I (by omega) c₀)
          _ = L ^ 2 := (sq L).symm
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
    calc C.card = ∑ v : Fin D'.size, (C.filter fun c => mid c = v).card :=
          Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _
      _ ≤ ∑ _v : Fin D'.size, L ^ 2 := Finset.sum_le_sum fun v _ => hfib_le v
      _ = L ^ 2 * D.size := by have hsz : D'.size = D.size := hsp.2.1; simp [hsz, Nat.mul_comm]

/-- **Theorem 15 (`Kvars = ∅` Characteristic Function Corollary):** Any `1-NBP` computing `χ_C`
for a `(K, L)`-erasure list-decodable code `C ⊆ {0, 1}^n` with `K ≤ n / 2` satisfies
`|C| ≤ L ^ 2 * D.size`. -/
theorem theorem15_oneNBP_char_lb {n K L : Nat} {C : Finset (Fin n → Bool)}
    (hdec : IsErasureListDecodable C K L) (hK : K ≤ n / 2)
    {D : NBP n} (hD : ValidOneNBP D) (heval : ∀ x, evalNBP D x = decide (x ∈ C)) :
    C.card ≤ L ^ 2 * D.size :=
  theorem15_oneNBP_erasure_lb hdec ∅ (by simpa using hK) hD (fun x => by simp [heval x])

/-! ## Section 5: Extension-Axiom Invariance for `1-NBP(∧, ∃)` (`Lemma 18`, Section 3.3) -/

/-- A CNF block `E` over `n + 1` variables is a valid extension axiom defining `z = Fin.last n`
iff every clause of `E` mentions `Fin.last n` and every `x : Fin n → Bool` extends to satisfy `E`. -/
def IsExtensionAxioms {n : Nat} (E : CNF (n + 1)) : Prop :=
  (∀ c ∈ E, Fin.last n ∈ varsClause c) ∧ ∀ x : Fin n → Bool, ∃ b : Bool, evalCNF E (Fin.snoc x b) = true

/-- Explicit CNF encoding of the conjunction extension rule `z ↔ ⋀_{l ∈ lits} l` (Definition 17). -/
def conjExtensionCNF {n : Nat} (lits : List (Lit n)) : CNF (n + 1) :=
  (lits.map fun l => [(Fin.last n, false), (l.1.castSucc, l.2)]) ++
  [(Fin.last n, true) :: lits.map fun l => (l.1.castSucc, !l.2)]

/-- `conjExtensionCNF lits` satisfies `IsExtensionAxioms` for every literal list `lits`. -/
theorem isExtensionAxioms_conjExtensionCNF {n : Nat} (lits : List (Lit n)) :
    IsExtensionAxioms (conjExtensionCNF lits) := by
  refine ⟨fun c hc => ?_, fun x => ⟨lits.all fun l => evalLit l x, ?_⟩⟩
  · rcases List.mem_append.mp hc with h1 | h2
    · rw [List.mem_map] at h1; rcases h1 with ⟨l, _, rfl⟩
      exact (mem_varsClause _ _).mpr ⟨false, List.mem_cons_self ..⟩
    · rw [List.mem_singleton.mp h2]; exact (mem_varsClause _ _).mpr ⟨true, List.mem_cons_self ..⟩
  · set b : Bool := lits.all fun l => evalLit l x
    simp only [evalCNF, List.all_eq_true]; intro c hc; rcases List.mem_append.mp hc with h1 | h2
    · rw [List.mem_map] at h1; rcases h1 with ⟨l, hl, rfl⟩
      simp only [evalClause, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, evalLit,
        Fin.snoc_last, Fin.snoc_castSucc]
      cases hb : b
      · left; rfl
      · right; simpa [evalLit] using List.all_eq_true.mp hb l hl
    · rw [List.mem_singleton.mp h2]
      simp only [evalClause, List.any_cons, Bool.or_eq_true, evalLit, Fin.snoc_last]
      cases hb : b
      · right; rw [List.all_eq_false] at hb; rcases hb with ⟨l, hl, hlf⟩
        rw [List.any_eq_true]; refine ⟨(l.1.castSucc, !l.2), List.mem_map.mpr ⟨l, hl, rfl⟩, ?_⟩
        simp only [evalLit, Fin.snoc_castSucc] at hlf ⊢; cases hxl : x l.1 <;> cases hl2 : l.2 <;> simp_all
      · left; rfl

/-- Embeds a CNF formula over `n` variables into `n + 1` variables via `Fin.castSucc`. -/
def liftInitCNF {n : Nat} (φ : CNF n) : CNF (n + 1) := φ.map (renameClause Fin.castSucc)

/-- Partial inverse of `Fin.castSucc : Fin n → Fin (n + 1)`. -/
def uncastLast {n : Nat} (v : Fin (n + 1)) : Option (Fin n) :=
  if h : v.val < n then some ⟨v.val, h⟩ else none

/-- Extracts an original `n`-variable clause from a clause over `n + 1` variables free of `Fin.last n`. -/
def extractInitClause {n : Nat} (c : Clause (n + 1)) : Option (Clause n) :=
  if c.all (fun l => (uncastLast l.1).isSome) then
    some (c.filterMap fun l => (uncastLast l.1).map fun i => (i, l.2))
  else none

/-- **Lemma 18 (Single Extension Axiom, Itsykson–Ovcharov 2024, Section 3.3):** Adding any
extension axiom block `E` over a fresh variable `z = Fin.last n` never reduces the minimum maximum
or total diagram size of a `1-NBP(∧, ∃)` execution track on `φ`. -/
theorem lemma18_extension_single {n : Nat} {φ : CNF n} {E : CNF (n + 1)} (hE : IsExtensionAxioms E)
    (T : OneNBPTrack (liftInitCNF φ ++ E)) :
    ∃ T' : OneNBPTrack φ,
      maxNBPSize T'.diagrams ≤ maxNBPSize T.diagrams ∧
      totalNBPSize T'.diagrams ≤ totalNBPSize T.diagrams := by
  classical
  have hu_l : ∀ i : Fin n, uncastLast i.castSucc = some i := fun i => by simp [uncastLast, i.isLt]
  have hu_r : ∀ v (i : Fin n), uncastLast v = some i → v = i.castSucc := fun v i hu => by
    unfold uncastLast at hu; by_cases hlt : v.val < n
    · simp only [hlt, ↓reduceDIte, Option.some.injEq] at hu; subst hu; exact Fin.ext rfl
    · simp only [hlt, ↓reduceDIte] at hu; cases hu
  have hex_ok : ∀ c : Clause n, extractInitClause (renameClause Fin.castSucc c) = some c := fun c => by
    simp [extractInitClause, renameClause, List.filterMap_map, Function.comp_def, hu_l]
  have hex_inv : ∀ c c₀, extractInitClause (n := n) c = some c₀ → c = renameClause Fin.castSucc c₀ := fun c c₀ h => by
    unfold extractInitClause at h; split_ifs at h with ha; cases h
    exact renameClause_filterMap_of_all _ _ hu_r c ha
  have hinitExt : (liftInitCNF φ ++ E).filterMap extractInitClause = φ := by
    have hE0 : E.filterMap extractInitClause = [] := List.filterMap_eq_nil_iff.mpr fun c hc => by
      unfold extractInitClause; split_ifs with ha
      · rcases (mem_varsClause c (Fin.last n)).mp (hE.1 c hc) with ⟨b, hb⟩
        have h1 := List.all_eq_true.mp ha (Fin.last n, b) hb; simp [uncastLast] at h1
      · rfl
    simp only [List.filterMap_append, liftInitCNF, List.filterMap_map, Function.comp_def, hE0, List.append_nil]
    rw [List.filterMap_congr (g := some) fun c _ => hex_ok c]; simp
  have hvar : ∀ c c₀, extractInitClause (n := n) c = some c₀ →
      ∀ j ∈ varsClause c₀, j.castSucc ∈ varsClause c := fun c c₀ hEq j hj => by
    rw [hex_inv c c₀ hEq]; rcases (mem_varsClause c₀ j).mp hj with ⟨b, hb⟩
    exact (mem_varsClause _ _).mpr ⟨b, List.mem_map.mpr ⟨(j, b), hb, rfl⟩⟩
  have hinv := oneNBPExec_invariant T.exec
  let F : NBP (n + 1) → NBP n := fun D => reindexNBP uncastLast (projectNBP D (Fin.last n))
  rcases oneNBPExec_extract extractInitClause hinitExt uncastLast Fin.castSucc hu_l hu_r hvar F T.exec (fun st hst => by
    have hp := lemma2_oneNBP_project (hinv st hst).1 (Fin.last n)
    have hdom : ∀ u trp w, NBPPath (projectNBP st.1 (Fin.last n)) u trp w →
        ∀ p ∈ trp, (uncastLast p.1).isSome = true := fun _ _ _ hp' p hpm => by
      have hne := projectNBP_no_var_on_path st.1 (Fin.last n) hp' p hpm
      have hlt : p.1.val < n :=
        Nat.lt_of_le_of_ne (Nat.le_of_lt_succ p.1.isLt) fun h => hne (Fin.ext (by simpa using h))
      simp [uncastLast, hlt]
    have hsp := reindexNBP_spec hu_r hp.1 hdom
    refine ⟨hsp.1, by simp [F], fun x => ?_⟩
    rw [hsp.2.2 x (Fin.snoc x false) (fun i => by simp), hp.2.2,
      show existVar (Fin.last n) (evalNBP st.1) (Fin.snoc x false) =
        existSet (insert (Fin.last n) st.2.2.2) (evalCNF st.2.2.1) (Fin.snoc x false) from by
        rw [existSet_insert]; unfold existVar; rw [(hinv st hst).2.2.2, (hinv st hst).2.2.2]]
    apply Bool.eq_iff_iff.mpr; rw [existSet_eq_true_iff, existSet_eq_true_iff]; constructor
    · rintro ⟨w, hag, hw⟩; refine ⟨fun i => w i.castSucc, fun i hi => ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simpa using hag i.castSucc (by simp [Fin.castSucc_ne_last i, hi])
      · simp only [evalCNF, List.all_eq_true] at hw ⊢; intro c₀ hc₀
        rw [List.mem_filterMap] at hc₀; rcases hc₀ with ⟨c, hcC, hEq⟩
        have hcw := hw c hcC; rw [hex_inv c c₀ hEq, evalClause_renameClause] at hcw; exact hcw
    · rintro ⟨u, hag, hu⟩; rcases hE.2 u with ⟨b, hb⟩; refine ⟨Fin.snoc u b, fun v hv => ?_, ?_⟩
      · have hne : v ≠ Fin.last n := fun h => hv (h ▸ Finset.mem_insert_self _ _)
        have hlt : v.val < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ v.isLt) fun h => hne (Fin.ext (by simpa using h))
        have hvEq : v = (⟨v.val, hlt⟩ : Fin n).castSucc := Fin.ext rfl
        rw [hvEq, Fin.snoc_castSucc, Fin.snoc_castSucc]; exact hag ⟨v.val, hlt⟩ (by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact fun h => hv (Finset.mem_insert_of_mem (hvEq.symm ▸ h)))
      · simp only [evalCNF, List.all_eq_true] at hu hb ⊢; intro c hcC
        rcases List.mem_append.mp ((hinv st hst).2.1.subset (List.mem_append_right _ hcC)) with hφ | hcE
        · rw [liftInitCNF, List.mem_map] at hφ; rcases hφ with ⟨c₀, _, rfl⟩
          rw [evalClause_renameClause, show (fun i : Fin n => (Fin.snoc u b : Fin (n + 1) → Bool) i.castSucc) = u from
            funext fun i => Fin.snoc_castSucc (α := fun _ => Bool) b u i]
          exact hu c₀ (List.mem_filterMap.mpr ⟨_, hcC, hex_ok c₀⟩)
        · exact hb c hcE) with ⟨tr₂, hex₂, hmax, htot, _, hfin | hsync⟩
  · exact ⟨⟨tr₂, hex₂, hfin⟩, hmax, htot⟩
  · rcases T.finished with ⟨D, C, Z, hlast⟩
    rcases hsync D [] C Z hlast with ⟨D₂, hDlast⟩; exact ⟨⟨tr₂, hex₂, ⟨D₂, _, _, by simpa using hDlast⟩⟩, hmax, htot⟩

/-- A finite tower of `k` sequential extension axioms built above `φ : CNF n`. -/
inductive ExtTower : (n : Nat) → CNF n → (k : Nat) → CNF (n + k) → Prop where
  | zero {n : Nat} (φ : CNF n) : ExtTower n φ 0 φ
  | succ {n k : Nat} {φ : CNF n} {ψ : CNF (n + k)} {E : CNF (n + k + 1)}
      (hprev : ExtTower n φ k ψ) (hE : IsExtensionAxioms E) :
      ExtTower n φ (k + 1) (liftInitCNF ψ ++ E)

/-- **Iterated Lemma 18 (Itsykson–Ovcharov 2024, Section 3.3):** Any finite tower of `k`
extension axioms above `φ` admits a `1-NBP(∧, ∃)` track on `φ` of no greater max or total size. -/
theorem lemma18_extension_iterated {n k : Nat} {φ : CNF n} {ψ : CNF (n + k)}
    (htow : ExtTower n φ k ψ) (T : OneNBPTrack ψ) :
    ∃ T' : OneNBPTrack φ,
      maxNBPSize T'.diagrams ≤ maxNBPSize T.diagrams ∧
      totalNBPSize T'.diagrams ≤ totalNBPSize T.diagrams := by
  induction htow with
  | zero _ => exact ⟨T, Nat.le_refl _, Nat.le_refl _⟩
  | succ _ hE ih =>
    rcases lemma18_extension_single hE T with ⟨T₁, hm₁, ht₁⟩; rcases ih T₁ with ⟨T₀, hm₀, ht₀⟩
    exact ⟨T₀, Nat.le_trans hm₀ hm₁, Nat.le_trans ht₀ ht₁⟩

end PNP.ItsyksonO24OneNBPLiftingCore
