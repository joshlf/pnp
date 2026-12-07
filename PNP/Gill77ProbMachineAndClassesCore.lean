/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Gill77ProbMachineModelCore
import Mathlib.Data.Nat.Choose.Sum

/-!
# Gill (1977) Complexity Classes, Pure-`ℚ` Amplification, and Structural Lattice

This module formalizes the seven canonical probabilistic complexity classes, pure-`ℚ`
exponential error amplification, threshold invariance, and the structural inclusion lattice
of John Gill, *"Computational Complexity of Probabilistic Turing Machines"*, *SIAM Journal on
Computing* **6**(4):675–695, 1977 (`doi:10.1137/0206049`; preliminary version in *6th ACM
STOC '74*, pp. 91–95, `doi:10.1145/800119.803889`), built directly over the concrete clocked
machine model of `PNP.Gill77ProbMachineModelCore`.

## Main Contents

1. **Canonical Gill (1977) Complexity Classes (`Section 4`):**
   - `InP`, `InZPP`, `InRPWith` / `InRP` (Gill's `VPP`), `InCoRPWith` / `InCoRP`, `InBPPWith` /
     `InBPP`, `InNP`, `InCoNP`, `InPP`, `InPPStrict`, and `InPSPACE`.
2. **Pure-`ℚ` Exponential Error Amplification and Threshold Invariance (`Section 5`):**
   - Exact rational amplification for `ZPP`, `RP`, `co-RP`, and `BPP` (via the algebraic
     `p · (4 p (1 - p))^k` majority bound), proving threshold invariance across `(0, 1)` for `RP`
     and `co-RP` and across `(1/2, 1)` for `BPP`.
3. **Flagship Structural Lattice (`Section 6`):**
   - `gill77_zpp_eq_rp_inter_corp`: constructive bidirectional `ZPP = RP ∩ co-RP`.
   - `gill77_inclusion_chain`: `P ⊆ ZPP ⊆ RP ⊆ NP ∩ BPP` and `ZPP ⊆ co-RP ⊆ co-NP ∩ BPP`.
   - `gill77_np_bpp_subset_pp_subset_pspace`: `NP ∪ co-NP ∪ BPP ⊆ PP ⊆ PSPACE`.
   - `gill77_probabilistic_class_lattice`: unified seven-class structural lattice.
-/

set_option autoImplicit false

namespace PNP.Gill77ProbMachineAndClassesCore

open scoped BigOperators
open PNP.Gill77ProbMachineModelCore

/-! ## Section 4: The Seven Canonical Gill (1977) Complexity Classes -/

/-- Deterministic polynomial time `P`: decided by a concrete clocked `WordProg` with `0` coins. -/
def InP (L : Word → Bool) : Prop :=
  ∃ p : WordProg, ∀ x : Word, p.eval x [] = L x

/-- Zero-error probabilistic polynomial time `ZPP` (Gill 1977): Las Vegas machine with
`Pr[dunno] ≤ 1/2`. -/
def InZPP (L : Word → Bool) : Prop :=
  ∃ Z : ZPPProg, Z.ZeroError L ∧ ∀ x : Word, Z.dunnoProb x ≤ 1 / 2

/-- One-sided error probabilistic polynomial time with acceptance threshold `α` on YES inputs and
exact `0` error on NO inputs (`RP_α`). -/
def InRPWith (α : ℚ) (L : Word → Bool) : Prop :=
  ∃ M : ProbProg, ∀ x : Word,
    (L x = true → α ≤ M.accProb x) ∧ (L x = false → M.accProb x = 0)

/-- Canonical one-sided error probabilistic polynomial time `RP` (Gill's `VPP`, threshold `1/2`). -/
def InRP (L : Word → Bool) : Prop := InRPWith (1 / 2) L

/-- Co-one-sided error probabilistic polynomial time with threshold `α` (`co-RP_α`). -/
def InCoRPWith (α : ℚ) (L : Word → Bool) : Prop := InRPWith α (complLang L)

/-- Canonical `co-RP` (threshold `1/2`). -/
def InCoRP (L : Word → Bool) : Prop := InCoRPWith (1 / 2) L

/-- Bounded two-sided error probabilistic polynomial time with threshold `α ∈ (1/2, 1]` (`BPP_α`). -/
def InBPPWith (α : ℚ) (L : Word → Bool) : Prop :=
  ∃ M : ProbProg, ∀ x : Word,
    (L x = true → α ≤ M.accProb x) ∧ (L x = false → M.accProb x ≤ 1 - α)

/-- Canonical bounded-error probabilistic polynomial time `BPP` (threshold `3/4` vs `1/4`). -/
def InBPP (L : Word → Bool) : Prop := InBPPWith (3 / 4) L

/-- Nondeterministic polynomial time `NP` over concrete clocked `WordProg` verifiers. -/
def InNP (L : Word → Bool) : Prop :=
  ∃ (V : WordProg) (wBound : PolyBound), ∀ x : Word,
    L x = true ↔ ∃ w : Word, w.length = wBound.eval x.length ∧ V.eval x w = true

/-- Co-nondeterministic polynomial time `co-NP`. -/
def InCoNP (L : Word → Bool) : Prop := InNP (complLang L)

/-- Probabilistic polynomial time `PP` (Gill 1977): asymmetric majority threshold
`Pr[accept] > 1/2` on YES vs `≤ 1/2` on NO. -/
def InPP (L : Word → Bool) : Prop :=
  ∃ M : ProbProg, ∀ x : Word, L x = true ↔ (1 / 2 : ℚ) < M.accProb x

/-- Strictly tie-free `PP`: `Pr[accept] > 1/2` on YES and `Pr[accept] < 1/2` on NO (zero ties). -/
def InPPStrict (L : Word → Bool) : Prop :=
  ∃ M : ProbProg, ∀ x : Word,
    (L x = true → (1 / 2 : ℚ) < M.accProb x) ∧ (L x = false → M.accProb x < 1 / 2)

/-- Polynomial space `PSPACE` backed by concrete `SpaceProg` with polynomial working space. -/
def InPSPACE (L : Word → Bool) : Prop :=
  ∃ (sp : SpaceProg) (S : PolyBound),
    (∀ x : Word, sp.eval x = L x) ∧ (∀ x : Word, sp.workSpace x ≤ S.eval x.length)

/-! ## Section 5: Pure-`ℚ` Exponential Error Amplification and Threshold Invariance -/

/-- Convert any bit-list `w` of length `m` into `Fin (2 ^ m)` whose `bitsOfFin m` equals `w`. -/
private theorem exists_fin_of_word {m : Nat} (w : Word) (hw : w.length = m) :
    ∃ r : Fin (2 ^ m), bitsOfFin m r = w := by
  subst hw
  exact ⟨⟨natOfBits w, natOfBits_lt_two_pow w⟩, bitsOfFin_natOfBits w⟩

/-- Transfer `Finset.univ.filter` cardinality across an equivalence `e : α ≃ β`. -/
private theorem card_filter_equiv {α β : Type} [Fintype α] [Fintype β]
    (e : α ≃ β) (p : α → Prop) (q : β → Prop)
    [DecidablePred p] [DecidablePred q] (h : ∀ a, p a ↔ q (e a)) :
    (Finset.univ.filter p).card = (Finset.univ.filter q).card := by
  simpa only [Fintype.card_subtype] using Fintype.card_congr (Equiv.subtypeEquiv e h)

/-- Exact `ℚ` identity `1 - M.accProb x = (2^m - M.accCount x) / 2^m`. -/
private theorem one_sub_accProb (M : ProbProg) (x : Word) :
    1 - M.accProb x =
      ((2 ^ M.coins x.length - M.accCount x : Nat) : ℚ) / (2 ^ M.coins x.length : ℚ) := by
  unfold ProbProg.accProb
  have hle := M.accCount_le x
  have hpos : (2 ^ M.coins x.length : ℚ) ≠ 0 := by positivity
  rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_ofNat, sub_div, div_self hpos]

/-- Exact rejecting-path count `2 ^ M.coins |x| - M.accCount x` as a `Finset.filter` card. -/
private theorem card_filter_false_eq (M : ProbProg) (x : Word) :
    2 ^ M.coins x.length - M.accCount x =
      (Finset.univ.filter fun r : Fin (2 ^ M.coins x.length) =>
        M.prog.eval x (bitsOfFin (M.coins x.length) r) = false).card := by
  have hnot := ProbProg.accCount_not M x
  rw [← hnot]
  unfold ProbProg.accCount ProbProg.coins
  congr 1
  ext r
  simp [WordProg.eval]

/-- Exact product-space counting lemma for `Fin t → Fin (2 ^ m)`: the number of `t`-tuples whose
entries all satisfy predicate `P` equals `(card {r | P r}) ^ t`. -/
theorem card_pi_all {t m : Nat} (P : Fin (2 ^ m) → Bool) :
    (Finset.univ.filter fun f : Fin t → Fin (2 ^ m) => ∀ i : Fin t, P (f i) = true).card =
      ((Finset.univ.filter fun r : Fin (2 ^ m) => P r = true).card) ^ t := by
  set S : Finset (Fin (2 ^ m)) := Finset.univ.filter fun r => P r = true
  have heq :
      (Finset.univ.filter fun f : Fin t → Fin (2 ^ m) => ∀ i : Fin t, P (f i) = true) =
      Fintype.piFinset (fun _ : Fin t => S) := by
    ext f
    simp [S, Fintype.mem_piFinset]
  rw [heq, Fintype.card_piFinset]
  simp

/-- Exact probability formula for `orRepeat`: `1 - accProb(orRepeat t) = (1 - accProb(M)) ^ t`. -/
theorem accProb_orRepeat (M : ProbProg) (tPoly : PolyBound) (x : Word) :
    1 - (ProbProg.mk (.orRepeat tPoly M.coinBound M.prog) (tPoly.mul M.coinBound)).accProb x =
      (1 - M.accProb x) ^ (tPoly.eval x.length) := by
  set t := tPoly.eval x.length
  set m := M.coinBound.eval x.length
  set N := 2 ^ m
  set P : Fin N → Bool := fun r => M.prog.eval x (bitsOfFin m r)
  set M' := ProbProg.mk (.orRepeat tPoly M.coinBound M.prog) (tPoly.mul M.coinBound)
  have hm' : M'.coins x.length = t * m := PolyBound.eval_mul tPoly M.coinBound x.length
  -- Count rejecting paths of `M'` via `blockCoinsEquiv t m`.
  have hrej : 2 ^ M'.coins x.length - M'.accCount x = (N - M.accCount x) ^ t := by
    rw [card_filter_false_eq M' x]
    have hcast :
        (Finset.univ.filter fun r : Fin (2 ^ M'.coins x.length) =>
          M'.prog.eval x (bitsOfFin (M'.coins x.length) r) = false).card =
        (Finset.univ.filter fun r : Fin (2 ^ (t * m)) =>
          M'.prog.eval x (bitsOfFin (t * m) r) = false).card := by
      revert hm'
      generalize M'.coins x.length = k
      intro hk; subst hk; rfl
    rw [hcast]
    have hbij := card_filter_equiv (blockCoinsEquiv t m)
      (fun r => M'.prog.eval x (bitsOfFin (t * m) r) = false)
      (fun f => ∀ i : Fin t, P (f i) = false) (fun r => by
        have hr : r = (blockCoinsEquiv t m).symm (blockCoinsEquiv t m r) := by simp
        conv_lhs => rw [hr]
        simp only [M', WordProg.eval, List.any_eq_false, List.mem_range, Bool.not_eq_true]
        change (∀ i < t, M.prog.eval x
          (((bitsOfFin (t * m) ((blockCoinsEquiv t m).symm (blockCoinsEquiv t m r))).drop (i * m)).take m) = false) ↔
          ∀ i : Fin t, P (blockCoinsEquiv t m r i) = false
        constructor
        · intro h i
          have hi := h i.val i.isLt
          rw [bitsOfFin_blockCoinsEquiv_symm_slice] at hi
          exact hi
        · intro h i hi
          have h1 := h ⟨i, hi⟩
          rw [bitsOfFin_blockCoinsEquiv_symm_slice t m (blockCoinsEquiv t m r) ⟨i, hi⟩]
          exact h1)
    rw [hbij]
    have hall := card_pi_all (t := t) (m := m) (fun r => !(P r))
    have hfilt :
        (Finset.univ.filter fun f : Fin t → Fin N => ∀ i : Fin t, P (f i) = false) =
        (Finset.univ.filter fun f : Fin t → Fin N => ∀ i : Fin t, (!(P (f i))) = true) := by
      ext f; simp
    rw [hfilt, hall]
    congr 1
    have hnotM : (Finset.univ.filter fun r : Fin N => (!(P r)) = true).card =
        2 ^ M.coins x.length - M.accCount x := by
      rw [card_filter_false_eq M x]
      change (Finset.univ.filter fun r : Fin (2 ^ m) => (!(P r)) = true).card =
        (Finset.univ.filter fun r : Fin (2 ^ m) => M.prog.eval x (bitsOfFin m r) = false).card
      congr 1; ext r; simp [P]
    exact hnotM
  rw [one_sub_accProb M' x, one_sub_accProb M x, hrej, hm', div_pow, Nat.cast_pow]
  congr 1
  change (2 ^ (t * m) : ℚ) = ((2 ^ M.coins x.length : ℚ)) ^ t
  have hmc : M.coins x.length = m := rfl
  rw [hmc, Nat.mul_comm, pow_mul]

/-- Exact probability formula for `andRepeat`: `accProb(andRepeat t) = accProb(M) ^ t`. -/
theorem accProb_andRepeat (M : ProbProg) (tPoly : PolyBound) (x : Word) :
    (ProbProg.mk (.andRepeat tPoly M.coinBound M.prog) (tPoly.mul M.coinBound)).accProb x =
      (M.accProb x) ^ (tPoly.eval x.length) := by
  set t := tPoly.eval x.length
  set m := M.coinBound.eval x.length
  set P : Fin (2 ^ m) → Bool := fun r => M.prog.eval x (bitsOfFin m r)
  set M' := ProbProg.mk (.andRepeat tPoly M.coinBound M.prog) (tPoly.mul M.coinBound)
  have hm' : M'.coins x.length = t * m := PolyBound.eval_mul tPoly M.coinBound x.length
  have hacc : M'.accCount x = (M.accCount x) ^ t := by
    unfold ProbProg.accCount
    have hcast :
        (Finset.univ.filter fun r : Fin (2 ^ M'.coins x.length) =>
          M'.prog.eval x (bitsOfFin (M'.coins x.length) r) = true).card =
        (Finset.univ.filter fun r : Fin (2 ^ (t * m)) =>
          M'.prog.eval x (bitsOfFin (t * m) r) = true).card := by
      revert hm'
      generalize M'.coins x.length = k
      intro hk; subst hk; rfl
    rw [hcast]
    have hbij := card_filter_equiv (blockCoinsEquiv t m)
      (fun r => M'.prog.eval x (bitsOfFin (t * m) r) = true)
      (fun f => ∀ i : Fin t, P (f i) = true) (fun r => by
        have hr : r = (blockCoinsEquiv t m).symm (blockCoinsEquiv t m r) := by simp
        conv_lhs => rw [hr]
        simp only [M', WordProg.eval, List.all_eq_true, List.mem_range]
        change (∀ i < t, M.prog.eval x
          (((bitsOfFin (t * m) ((blockCoinsEquiv t m).symm (blockCoinsEquiv t m r))).drop (i * m)).take m) = true) ↔
          ∀ i : Fin t, P (blockCoinsEquiv t m r i) = true
        constructor
        · intro h i
          have hi := h i.val i.isLt
          rw [bitsOfFin_blockCoinsEquiv_symm_slice] at hi
          exact hi
        · intro h i hi
          have h1 := h ⟨i, hi⟩
          rw [bitsOfFin_blockCoinsEquiv_symm_slice t m (blockCoinsEquiv t m r) ⟨i, hi⟩]
          exact h1)
    rw [hbij, card_pi_all (t := t) (m := m) P]
    rfl
  unfold ProbProg.accProb
  rw [hacc, hm', div_pow, Nat.cast_pow]
  congr 1
  change (2 ^ (t * m) : ℚ) = ((2 ^ m : ℚ)) ^ t
  rw [Nat.mul_comm, pow_mul]

/-- Archimedean constant-power helper in `ℚ`: for any `0 ≤ q < 1` and `0 < ε`, there exists
`t : Nat` with `q ^ t ≤ ε`. -/
theorem exists_pow_le_rat {q ε : ℚ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hε : 0 < ε) :
    ∃ t : Nat, q ^ t ≤ ε := by
  by_cases hqz : q = 0
  · refine ⟨1, ?_⟩; subst hqz; simp [le_of_lt hε]
  · have hqp : 0 < q := lt_of_le_of_ne hq0 (Ne.symm hqz)
    set δ : ℚ := (1 - q) / q
    have hδ : 0 < δ := div_pos (by linarith) hqp
    set target : ℚ := (1 / ε) / δ
    set t : Nat := target.num.natAbs + 1
    have ht : target < (t : ℚ) := by
      have hnum : (target.num : ℚ) ≤ (target.num.natAbs : ℚ) := by
        rw [← Int.cast_natCast (R := ℚ)]
        exact Int.cast_le.mpr Int.le_natAbs
      have hden1 : (1 : ℚ) ≤ (target.den : ℚ) := by exact_mod_cast target.den_pos
      have hle : target ≤ (target.num.natAbs : ℚ) := by
        calc target = (target.num : ℚ) / (target.den : ℚ) := (Rat.num_div_den target).symm
          _ ≤ (target.num.natAbs : ℚ) / 1 :=
              div_le_div₀ (Nat.cast_nonneg _) hnum (by positivity) hden1
          _ = (target.num.natAbs : ℚ) := div_one _
      dsimp only [t]; push_cast; linarith
    refine ⟨t, ?_⟩
    have hinv : 1 / q = 1 + δ := by
      dsimp only [δ]; field_simp; ring
    have hbern : ∀ n : Nat, 1 + (n : ℚ) * δ ≤ (1 + δ) ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
          rw [pow_succ, Nat.cast_succ]
          have hnn : 0 ≤ (n : ℚ) * δ * δ := by positivity
          nlinarith
    have hge : 1 / ε ≤ (1 / q) ^ t := by
      rw [hinv]
      have h1 : 1 / ε < (t : ℚ) * δ := by
        have := (div_lt_iff₀ hδ).mp ht
        linarith
      linarith [hbern t]
    have hqt : 0 < q ^ t := pow_pos hqp t
    have h1 : (1 / q) ^ t = 1 / q ^ t := by rw [one_div_pow]
    rw [h1] at hge
    have h2 := (div_le_div_iff₀ hε hqt).mp hge
    linarith

/-- Pure-`ℚ` exponential error amplification for `ZPP`: `Pr[dunno] ≤ (1/2)^s(|x|)`. -/
theorem zpp_error_amplification {L : Word → Bool} (hZ : InZPP L) (sPoly : PolyBound) :
    ∃ Z' : ZPPProg, Z'.ZeroError L ∧
      ∀ x : Word, Z'.dunnoProb x ≤ (1 / 2 : ℚ) ^ (sPoly.eval x.length) := by
  rcases hZ with ⟨Z, hze, hdunno⟩
  set Z' : ZPPProg :=
    ⟨.orRepeat sPoly Z.coinBound Z.accProg,
     .orRepeat sPoly Z.coinBound Z.rejProg,
     sPoly.mul Z.coinBound⟩
  refine ⟨Z', ?_, ?_⟩
  · intro x r
    set s := sPoly.eval x.length
    set m := Z.coinBound.eval x.length
    have hlen : Z'.coinBound.eval x.length = s * m := PolyBound.eval_mul sPoly Z.coinBound x.length
    have hslice : ∀ i < s,
        (((bitsOfFin (Z'.coinBound.eval x.length) r).drop (i * m)).take m).length = m := by
      intro i hi
      rw [List.length_take, List.length_drop, bitsOfFin_length, hlen]
      have h1 : i * m + m ≤ s * m := by
        calc i * m + m = (i + 1) * m := by ring
          _ ≤ s * m := Nat.mul_le_mul_right m hi
      omega
    constructor
    · intro hLx hrej
      simp only [ZPPProg.evalOut, Z'] at hrej
      split_ifs at hrej with h1 h2
      simp only [WordProg.eval, List.any_eq_true, List.mem_range] at h2
      rcases h2 with ⟨i, hi, hri⟩
      set w := ((bitsOfFin (Z'.coinBound.eval x.length) r).drop (i * m)).take m
      have hwlen : w.length = m := hslice i hi
      obtain ⟨rwFin, hbw⟩ := exists_fin_of_word w hwlen
      have hbad := (hze x rwFin).1 hLx
      change (if Z.accProg.eval x (bitsOfFin m rwFin) = true then ZPPOut.accept
        else if Z.rejProg.eval x (bitsOfFin m rwFin) = true then ZPPOut.reject
        else ZPPOut.dunno) ≠ ZPPOut.reject at hbad
      rw [hbw] at hbad
      by_cases hacc : Z.accProg.eval x w = true
      · -- Then `Z'.accProg` would also accept on trial `i`, contradicting `¬h1`!
        apply h1
        simp only [WordProg.eval, List.any_eq_true, List.mem_range]
        exact ⟨i, hi, hacc⟩
      · simp [hacc, hri] at hbad
    · intro hLx hacc
      simp only [ZPPProg.evalOut, Z'] at hacc
      split_ifs at hacc with h1 h2
      simp only [WordProg.eval, List.any_eq_true, List.mem_range] at h1
      rcases h1 with ⟨i, hi, hai⟩
      set w := ((bitsOfFin (Z'.coinBound.eval x.length) r).drop (i * m)).take m
      have hwlen : w.length = m := hslice i hi
      obtain ⟨rwFin, hbw⟩ := exists_fin_of_word w hwlen
      have hbad := (hze x rwFin).2 hLx
      change (if Z.accProg.eval x (bitsOfFin m rwFin) = true then ZPPOut.accept
        else if Z.rejProg.eval x (bitsOfFin m rwFin) = true then ZPPOut.reject
        else ZPPOut.dunno) ≠ ZPPOut.accept at hbad
      rw [hbw] at hbad
      simp [hai] at hbad
  · intro x
    -- On any `x`, `Z'` returns `.dunno` iff BOTH `orRepeat accProg` and `orRepeat rejProg` fail,
    -- which equals `orRepeat (accProg || rejProg)` failing!
    set Mboth : ProbProg := ⟨.or Z.accProg Z.rejProg, Z.coinBound⟩
    have hdunno_eq : Z.dunnoProb x = 1 - Mboth.accProb x := by
      rw [one_sub_accProb Mboth x]
      unfold ZPPProg.dunnoProb
      have hcnt : Z.dunnoCount x = 2 ^ Mboth.coins x.length - Mboth.accCount x := by
        rw [card_filter_false_eq Mboth x]
        unfold ZPPProg.dunnoCount
        change (Finset.univ.filter fun r : Fin (2 ^ Z.coinBound.eval x.length) =>
            Z.evalOut x (bitsOfFin (Z.coinBound.eval x.length) r) = .dunno).card =
          (Finset.univ.filter fun r : Fin (2 ^ Z.coinBound.eval x.length) =>
            (WordProg.or Z.accProg Z.rejProg).eval x
              (bitsOfFin (Z.coinBound.eval x.length) r) = false).card
        congr 1
        refine Finset.filter_congr fun r _ => ?_
        simp only [ZPPProg.evalOut, WordProg.eval, Bool.or_eq_false_iff]
        cases Z.accProg.eval x (bitsOfFin (Z.coinBound.eval x.length) r) <;>
          cases Z.rejProg.eval x (bitsOfFin (Z.coinBound.eval x.length) r) <;> simp
      rw [hcnt]; rfl
    have hdunno'_eq : Z'.dunnoProb x =
        1 - (ProbProg.mk (.orRepeat sPoly Z.coinBound (.or Z.accProg Z.rejProg))
              (sPoly.mul Z.coinBound)).accProb x := by
      set Mrep : ProbProg :=
        ⟨.orRepeat sPoly Z.coinBound (.or Z.accProg Z.rejProg), sPoly.mul Z.coinBound⟩
      rw [one_sub_accProb Mrep x]
      unfold ZPPProg.dunnoProb
      have hcnt : Z'.dunnoCount x = 2 ^ Mrep.coins x.length - Mrep.accCount x := by
        rw [card_filter_false_eq Mrep x]
        unfold ZPPProg.dunnoCount
        change (Finset.univ.filter fun r : Fin (2 ^ (sPoly.mul Z.coinBound).eval x.length) =>
            Z'.evalOut x (bitsOfFin ((sPoly.mul Z.coinBound).eval x.length) r) = .dunno).card =
          (Finset.univ.filter fun r : Fin (2 ^ (sPoly.mul Z.coinBound).eval x.length) =>
            (WordProg.orRepeat sPoly Z.coinBound (.or Z.accProg Z.rejProg)).eval x
              (bitsOfFin ((sPoly.mul Z.coinBound).eval x.length) r) = false).card
        congr 1
        refine Finset.filter_congr fun r _ => ?_
        simp only [ZPPProg.evalOut, Z', WordProg.eval, List.any_eq_false]
        constructor
        · intro h
          split_ifs at h with h1 h2
          simp only [Bool.not_eq_true, List.any_eq_false] at h1 h2
          intro i hi
          simp [h1 i hi, h2 i hi]
        · intro h
          have h1 : ¬((List.range (sPoly.eval x.length)).any (fun i =>
              Z.accProg.eval x (((bitsOfFin _ r).drop (i * Z.coinBound.eval x.length)).take
                (Z.coinBound.eval x.length))) = true) := by
            simp only [List.any_eq_true]
            rintro ⟨i, hi, hai⟩
            have hbi := h i hi
            simp [hai] at hbi
          have h2 : ¬((List.range (sPoly.eval x.length)).any (fun i =>
              Z.rejProg.eval x (((bitsOfFin _ r).drop (i * Z.coinBound.eval x.length)).take
                (Z.coinBound.eval x.length))) = true) := by
            simp only [List.any_eq_true]
            rintro ⟨i, hi, hri⟩
            have hbi := h i hi
            simp [hri] at hbi
          simp [h1, h2]
      rw [hcnt]; rfl
    rw [hdunno'_eq, accProb_orRepeat Mboth sPoly x, ← hdunno_eq]
    exact pow_le_pow_left₀ (by unfold ZPPProg.dunnoProb; positivity) (hdunno x) _

/-- Pure-`ℚ` exponential error amplification for `RP`: any threshold `0 < α ≤ 1` amplifies to
`≥ 1 - (1/2)^s(|x|)` while preserving exact `0` error on NO inputs. -/
theorem rp_error_amplification {α : ℚ} {L : Word → Bool}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hRP : InRPWith α L) (sPoly : PolyBound) :
    ∃ M' : ProbProg, ∀ x : Word,
      (L x = true → 1 - (1 / 2 : ℚ) ^ (sPoly.eval x.length) ≤ M'.accProb x) ∧
      (L x = false → M'.accProb x = 0) := by
  rcases hRP with ⟨M, hM⟩
  obtain ⟨c, hc⟩ := exists_pow_le_rat (q := 1 - α) (ε := 1 / 2)
    (by linarith) (by linarith) (by norm_num)
  set tPoly := (PolyBound.const c).mul sPoly
  set M' : ProbProg := ⟨.orRepeat tPoly M.coinBound M.prog, tPoly.mul M.coinBound⟩
  refine ⟨M', fun x => ⟨fun hLx => ?_, fun hLx => ?_⟩⟩
  · have h1 := accProb_orRepeat M tPoly x
    have hbase : 1 - M.accProb x ≤ 1 - α := by linarith [(hM x).1 hLx]
    have hnn : 0 ≤ 1 - M.accProb x := by linarith [M.accProb_le_one x]
    have hpow : (1 - M.accProb x) ^ (tPoly.eval x.length) ≤ (1 / 2 : ℚ) ^ (sPoly.eval x.length) := by
      calc (1 - M.accProb x) ^ (tPoly.eval x.length)
          ≤ (1 - α) ^ (tPoly.eval x.length) := pow_le_pow_left₀ hnn hbase _
        _ = ((1 - α) ^ c) ^ (sPoly.eval x.length) := by
            simp only [tPoly, PolyBound.eval_mul, PolyBound.eval_const, pow_mul]
        _ ≤ (1 / 2 : ℚ) ^ (sPoly.eval x.length) :=
            pow_le_pow_left₀ (pow_nonneg (by linarith) c) hc _
    linarith
  · have h1 := accProb_orRepeat M tPoly x
    have h0 : M.accProb x = 0 := (hM x).2 hLx
    rw [h0, sub_zero, one_pow] at h1
    linarith

/-- Threshold invariance of `RP` across the entire open interval `(0, 1)`. -/
theorem rp_threshold_invariance {α β : ℚ} {L : Word → Bool}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) :
    InRPWith α L ↔ InRPWith β L := by
  have hdir : ∀ {a b : ℚ}, 0 < a → a < 1 → 0 < b → b < 1 → InRPWith a L → InRPWith b L := by
    intro a b ha0 ha1 _ hb1 hL
    obtain ⟨s, hs⟩ := exists_pow_le_rat (q := 1 / 2) (ε := 1 - b)
      (by norm_num) (by norm_num) (by linarith)
    obtain ⟨M', hM'⟩ := rp_error_amplification ha0 (le_of_lt ha1) hL (PolyBound.const s)
    refine ⟨M', fun x => ⟨fun hLx => ?_, (hM' x).2⟩⟩
    have h1 := (hM' x).1 hLx
    simp only [PolyBound.eval_const] at h1
    linarith
  exact ⟨hdir hα0 hα1 hβ0 hβ1, hdir hβ0 hβ1 hα0 hα1⟩

/-- Threshold invariance of `co-RP` across the entire open interval `(0, 1)`. -/
theorem corp_threshold_invariance {α β : ℚ} {L : Word → Bool}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) :
    InCoRPWith α L ↔ InCoRPWith β L :=
  rp_threshold_invariance hα0 hα1 hβ0 hβ1

/-- Exact binomial expansion for the upper-half sum of `2 * k + 1` choose `j` (`= 4 ^ k`). -/
private theorem sum_upper_choose_odd (k : Nat) :
    (∑ j ∈ (Finset.range (2 * k + 2)).filter (fun j => k + 1 ≤ j),
      Nat.choose (2 * k + 1) j) = 4 ^ k := by
  set n := 2 * k + 1
  set hi := (Finset.range (n + 1)).filter (fun j => k + 1 ≤ j)
  set lo := (Finset.range (n + 1)).filter (fun j => ¬(k + 1 ≤ j))
  have hpart := Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1)) (fun j => k + 1 ≤ j)
    (fun j => Nat.choose n j)
  have htot : ∑ j ∈ Finset.range (n + 1), Nat.choose n j = 2 ^ n := Nat.sum_range_choose n
  have hsym : ∑ j ∈ hi, Nat.choose n j = ∑ j ∈ lo, Nat.choose n j := by
    refine Finset.sum_nbij (fun j => n - j) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [hi, lo, Finset.mem_filter, Finset.mem_range] at hj ⊢
      omega
    · intro a ha b hb hab
      simp only [hi, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ha hb
      dsimp only at hab
      omega
    · intro j hj
      simp only [lo, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hj
      refine ⟨n - j, ?_, by dsimp only; omega⟩
      simp only [hi, Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
      omega
    · intro j hj
      simp only [hi, Finset.mem_filter, Finset.mem_range] at hj
      exact (Nat.choose_symm (by omega)).symm
  have hpart' : ∑ j ∈ hi, Nat.choose n j + ∑ j ∈ lo, Nat.choose n j =
      ∑ j ∈ Finset.range (n + 1), Nat.choose n j := hpart
  have h2 : 2 * (∑ j ∈ hi, Nat.choose n j) = 2 ^ n := by omega
  have hpow : 2 ^ n = 2 * 4 ^ k := by
    change 2 ^ (2 * k + 1) = 2 * 4 ^ k
    rw [Nat.pow_succ, Nat.pow_mul, show (2 : Nat) ^ 2 = 4 from rfl, Nat.mul_comm]
  omega

/-- Pure-`ℚ` algebraic majority Chernoff bound: for `0 ≤ p ≤ 1/2`, the probability that at least
`k + 1` of `2 * k + 1` independent `Bernoulli(p)` trials succeed is at most `p * (4 * p * (1 - p)) ^ k`. -/
theorem maj_tail_bound_rat {k : Nat} {p : ℚ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) :
    (∑ j ∈ (Finset.range (2 * k + 2)).filter (fun j => k + 1 ≤ j),
      (Nat.choose (2 * k + 1) j : ℚ) * p ^ j * (1 - p) ^ (2 * k + 1 - j)) ≤
      p * (4 * p * (1 - p)) ^ k := by
  set q := 1 - p
  have hpq : p ≤ q := by dsimp only [q]; linarith
  have hterm : ∀ j ∈ (Finset.range (2 * k + 2)).filter (fun j => k + 1 ≤ j),
      (Nat.choose (2 * k + 1) j : ℚ) * p ^ j * q ^ (2 * k + 1 - j) ≤
        (Nat.choose (2 * k + 1) j : ℚ) * (p * (p * q) ^ k) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    set d := j - (k + 1)
    have hj_eq : j = k + 1 + d := by omega
    have hrem : 2 * k + 1 - j = k - d := by omega
    have hdk : d ≤ k := by omega
    have hpow : p ^ j * q ^ (2 * k + 1 - j) ≤ p * (p * q) ^ k := by
      rw [hrem, hj_eq, pow_add, mul_assoc,
        show p ^ (k + 1) = p * p ^ k from by rw [pow_succ]; ring]
      have hpd : p ^ d ≤ q ^ d := pow_le_pow_left₀ hp0 hpq d
      have hmul : p ^ d * q ^ (k - d) ≤ q ^ d * q ^ (k - d) :=
        mul_le_mul_of_nonneg_right hpd (pow_nonneg (by dsimp only [q]; linarith) _)
      have hqk : q ^ d * q ^ (k - d) = q ^ k := by
        rw [← pow_add, Nat.add_sub_of_le hdk]
      rw [hqk] at hmul
      calc p * p ^ k * (p ^ d * q ^ (k - d))
          ≤ p * p ^ k * q ^ k :=
            mul_le_mul_of_nonneg_left hmul (mul_nonneg hp0 (pow_nonneg hp0 k))
        _ = p * (p * q) ^ k := by rw [mul_pow]; ring
    have hc : (0 : ℚ) ≤ (Nat.choose (2 * k + 1) j : ℚ) := Nat.cast_nonneg _
    calc (Nat.choose (2 * k + 1) j : ℚ) * p ^ j * q ^ (2 * k + 1 - j)
        = (Nat.choose (2 * k + 1) j : ℚ) * (p ^ j * q ^ (2 * k + 1 - j)) := by ring
      _ ≤ (Nat.choose (2 * k + 1) j : ℚ) * (p * (p * q) ^ k) :=
          mul_le_mul_of_nonneg_left hpow hc
  calc (∑ j ∈ (Finset.range (2 * k + 2)).filter (fun j => k + 1 ≤ j),
          (Nat.choose (2 * k + 1) j : ℚ) * p ^ j * q ^ (2 * k + 1 - j))
      ≤ ∑ j ∈ (Finset.range (2 * k + 2)).filter (fun j => k + 1 ≤ j),
          (Nat.choose (2 * k + 1) j : ℚ) * (p * (p * q) ^ k) := Finset.sum_le_sum hterm
    _ = (∑ j ∈ (Finset.range (2 * k + 2)).filter (fun j => k + 1 ≤ j),
          (Nat.choose (2 * k + 1) j : ℚ)) * (p * (p * q) ^ k) := by rw [Finset.sum_mul]
    _ = ((4 ^ k : Nat) : ℚ) * (p * (p * q) ^ k) := by
        rw [← Nat.cast_sum, sum_upper_choose_odd]
    _ = p * (4 * p * q) ^ k := by
        rw [Nat.cast_pow, Nat.cast_ofNat, show (4 * p * q : ℚ) = 4 * (p * q) by ring, mul_pow]
        ring_nf

/-- Exact binomial distribution identity for `majRepeat`: the acceptance probability of
`majRepeat kHalf M.coinBound M.prog` equals the exact upper binomial sum in `M.accProb x`. -/
theorem accProb_majRepeat_eq_binom (M : ProbProg) (kHalf : PolyBound) (x : Word) :
    let k := kHalf.eval x.length
    (Finset.univ.filter fun f : Fin (2 * k + 1) → Fin (2 ^ M.coins x.length) =>
      k + 1 ≤ (Finset.univ.filter fun i : Fin (2 * k + 1) =>
        M.prog.eval x (bitsOfFin (M.coins x.length) (f i)) = true).card).card =
    ∑ j ∈ (Finset.range (2 * k + 2)).filter (fun j => k + 1 ≤ j),
      Nat.choose (2 * k + 1) j * (M.accCount x) ^ j *
        (2 ^ M.coins x.length - M.accCount x) ^ (2 * k + 1 - j) := by
  intro k
  set n := 2 * k + 1
  set m := M.coins x.length
  set P : Fin (2 ^ m) → Bool := fun r => M.prog.eval x (bitsOfFin m r)
  set A : Finset (Fin (2 ^ m)) := Finset.univ.filter fun r => P r = true
  set B : Finset (Fin (2 ^ m)) := Finset.univ.filter fun r => P r = false
  have hAcard : A.card = M.accCount x := rfl
  have hBcard : B.card = 2 ^ m - M.accCount x := by
    rw [card_filter_false_eq M x]
  -- Partition functions `f : Fin n → Fin (2^m)` by the exact subset `S ⊆ Fin n` where `P (f i) = true`.
  have hpart :
      (Finset.univ.filter fun f : Fin n → Fin (2 ^ m) =>
        k + 1 ≤ (Finset.univ.filter fun i : Fin n => P (f i) = true).card).card =
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => k + 1 ≤ S.card),
        (Finset.univ.filter fun f : Fin n → Fin (2 ^ m) =>
          (Finset.univ.filter fun i : Fin n => P (f i) = true) = S).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨_, hS, heq⟩ => heq ▸ hS⟩
    · intro S₁ _ S₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro f hf1 hf2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf1 hf2
      exact hne (hf1.symm.trans hf2)
  rw [hpart]
  -- For each subset `S : Finset (Fin n)`, there are `A.card ^ S.card * B.card ^ (n - S.card)` functions.
  have hfiber : ∀ S : Finset (Fin n),
      (Finset.univ.filter fun f : Fin n → Fin (2 ^ m) =>
        (Finset.univ.filter fun i : Fin n => P (f i) = true) = S).card =
      A.card ^ S.card * B.card ^ (n - S.card) := by
    intro S
    have heq :
        (Finset.univ.filter fun f : Fin n → Fin (2 ^ m) =>
          (Finset.univ.filter fun i : Fin n => P (f i) = true) = S) =
        Fintype.piFinset (fun i : Fin n => if i ∈ S then A else B) := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, Finset.ext_iff]
      constructor
      · intro h i
        have hi := h i
        split_ifs with hS
        · simp [A, hi.mpr hS]
        · simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
          cases hp : P (f i)
          · rfl
          · exact absurd (hi.mp hp) hS
      · intro h i
        have hi := h i
        split_ifs at hi with hS
        · simp [A] at hi; exact ⟨fun _ => hS, fun _ => hi⟩
        · simp [B] at hi
          exact ⟨fun hp => by rw [hp] at hi; exact absurd hi.symm Bool.false_ne_true,
            fun hs => absurd hs hS⟩
    rw [heq, Fintype.card_piFinset]
    have hprod : (∏ i : Fin n, (if i ∈ S then A else B).card) =
        (∏ i ∈ S, A.card) * (∏ i ∈ Finset.univ \ S, B.card) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n => i ∈ S)]
      congr 1
      · refine Finset.prod_congr (by ext i; simp) (fun i hi => by simp [hi])
      · refine Finset.prod_congr (by ext i; simp) (fun i hi => by
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hi; simp [hi])
    rw [hprod, Finset.prod_const, Finset.prod_const, Finset.card_sdiff, Finset.inter_univ,
      Finset.card_univ, Fintype.card_fin]
  simp_rw [hfiber, hAcard, hBcard]
  -- Group subsets `S : Finset (Fin n)` by cardinality `j = S.card`.
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card)
    (t := (Finset.range (n + 1)).filter (fun j => k + 1 ≤ j))
    (fun S hS => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hS ⊢
      exact ⟨Nat.lt_succ_of_le (by simpa [n] using Finset.card_le_univ S), hS⟩)]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hcongr :
      ∑ S ∈ ((Finset.univ : Finset (Finset (Fin n))).filter (fun S => k + 1 ≤ S.card)).filter
        (fun S => S.card = j), M.accCount x ^ S.card * (2 ^ m - M.accCount x) ^ (n - S.card) =
      ∑ _S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = j),
        M.accCount x ^ j * (2 ^ m - M.accCount x) ^ (n - j) := by
    refine Finset.sum_congr ?_ (fun S hS => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS; rw [hS])
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact ⟨fun h => h.2, fun h => ⟨h.symm ▸ hj.2, h⟩⟩
  rw [hcongr, Finset.sum_const, smul_eq_mul]
  have hcard : ((Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = j)).card =
      Nat.choose n j := by
    have heq : ((Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = j)) =
        Finset.powersetCard j (Finset.univ : Finset (Fin n)) := by
      ext S; simp [Finset.mem_powersetCard]
    rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [hcard, mul_assoc]

/-- Helper: padding a `ProbProg` with extra unused tail coins preserves `accProb` exactly. -/
theorem accProb_pad_tail_coins (M : ProbProg) (extraBound : PolyBound) (x : Word) :
    (ProbProg.mk (.takeCoinsPoly M.coinBound M.prog) (M.coinBound.add extraBound)).accProb x =
      M.accProb x := by
  set m := M.coinBound.eval x.length
  set mBig := (M.coinBound.add extraBound).eval x.length
  have hle : m ≤ mBig := le_trans (Nat.le_add_right _ _) (PolyBound.eval_add_ge _ _ _)
  set d := mBig - m
  have hsum : m + d = mBig := Nat.add_sub_of_le hle
  set M' := ProbProg.mk (.takeCoinsPoly M.coinBound M.prog) (M.coinBound.add extraBound)
  have hcnt : M'.accCount x = M.accCount x * 2 ^ d := by
    unfold ProbProg.accCount ProbProg.coins
    simp only [M', WordProg.eval]
    change (Finset.univ.filter fun r : Fin (2 ^ mBig) =>
        M.prog.eval x ((bitsOfFin mBig r).take m) = true).card =
      M.accCount x * 2 ^ d
    have hcast :
        (Finset.univ.filter fun r : Fin (2 ^ mBig) =>
          M.prog.eval x ((bitsOfFin mBig r).take m) = true).card =
        (Finset.univ.filter fun r : Fin (2 ^ (m + d)) =>
          M.prog.eval x ((bitsOfFin (m + d) r).take m) = true).card := by
      revert hsum; generalize mBig = mb; intro hs; subst hs; rfl
    rw [hcast]
    have hbij := card_filter_equiv (splitCoinEquiv m d)
      (fun r => M.prog.eval x ((bitsOfFin (m + d) r).take m) = true)
      (fun p => M.prog.eval x (bitsOfFin m p.1) = true) (fun r => by
        have hr : r = (splitCoinEquiv m d).symm (splitCoinEquiv m d r) := by simp
        conv_lhs => rw [hr, bitsOfFin_splitCoinEquiv_symm, List.take_left' (bitsOfFin_length m _)])
    rw [hbij]
    have hprod :
        (Finset.univ.filter fun p : Fin (2 ^ m) × Fin (2 ^ d) =>
          M.prog.eval x (bitsOfFin m p.1) = true) =
        (Finset.univ.filter fun r₁ : Fin (2 ^ m) => M.prog.eval x (bitsOfFin m r₁) = true) ×ˢ
          (Finset.univ : Finset (Fin (2 ^ d))) := by
      ext p; simp
    rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    rfl
  unfold ProbProg.accProb
  rw [hcnt]
  change ((M.accCount x * 2 ^ d : Nat) : ℚ) / (2 ^ mBig : ℚ) = (M.accCount x : ℚ) / (2 ^ m : ℚ)
  rw [← hsum, pow_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hpos : (2 ^ d : ℚ) ≠ 0 := by positivity
  field_simp

/-- Exact pure-`ℚ` majority amplification bound for `majRepeat` with `2 * kHalf + 1` trials:
if `M.accProb x ≤ 1/2`, then `accProb(majRepeat) ≤ p * (4 * p * (1 - p)) ^ k`. -/
theorem accProb_majRepeat_le (M : ProbProg) (kHalf : PolyBound) (x : Word)
    (hp : M.accProb x ≤ 1 / 2) :
    let tBound : PolyBound := (PolyBound.const 2).mul kHalf |>.add (PolyBound.const 1)
    let M' : ProbProg := ⟨.majRepeat kHalf M.coinBound M.prog, tBound.mul M.coinBound⟩
    M'.accProb x ≤ M.accProb x * (4 * M.accProb x * (1 - M.accProb x)) ^ (kHalf.eval x.length) := by
  intro tBound M'
  set k := kHalf.eval x.length
  set m := M.coins x.length
  have ht_ge : 2 * k + 1 ≤ tBound.eval x.length := by
    have h1 := PolyBound.eval_add_ge ((PolyBound.const 2).mul kHalf) (PolyBound.const 1) x.length
    rw [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_const] at h1
    exact h1
  set t := tBound.eval x.length
  set d := (t - (2 * k + 1)) * m
  have htot : (2 * k + 1) * m + d = M'.coins x.length := by
    have hm' : M'.coins x.length = t * m := PolyBound.eval_mul tBound M.coinBound x.length
    rw [hm']; dsimp only [d]
    rw [← Nat.add_mul, Nat.add_sub_of_le ht_ge]
  -- Count accepting paths of `M'` via `splitCoinEquiv ((2*k+1)*m) d` and `blockCoinsEquiv (2*k+1) m`.
  have hcnt : M'.accCount x =
      (Finset.univ.filter fun f : Fin (2 * k + 1) → Fin (2 ^ m) =>
        k + 1 ≤ (Finset.univ.filter fun i : Fin (2 * k + 1) =>
          M.prog.eval x (bitsOfFin m (f i)) = true).card).card * 2 ^ d := by
    unfold ProbProg.accCount
    have hcast :
        (Finset.univ.filter fun r : Fin (2 ^ M'.coins x.length) =>
          M'.prog.eval x (bitsOfFin (M'.coins x.length) r) = true).card =
        (Finset.univ.filter fun r : Fin (2 ^ ((2 * k + 1) * m + d)) =>
          M'.prog.eval x (bitsOfFin ((2 * k + 1) * m + d) r) = true).card := by
      revert htot; generalize M'.coins x.length = c; intro hc; subst hc; rfl
    rw [hcast]
    have hbij1 := card_filter_equiv (splitCoinEquiv ((2 * k + 1) * m) d)
      (fun r => M'.prog.eval x (bitsOfFin ((2 * k + 1) * m + d) r) = true)
      (fun p => k + 1 ≤ ((List.range (2 * k + 1)).filter (fun i =>
        M.prog.eval x (((bitsOfFin ((2 * k + 1) * m) p.1).drop (i * m)).take m))).length)
      (fun r => by
        have hr : r = (splitCoinEquiv ((2 * k + 1) * m) d).symm (splitCoinEquiv ((2 * k + 1) * m) d r) := by
          simp
        conv_lhs => rw [hr, bitsOfFin_splitCoinEquiv_symm]
        have hslice_eq : ∀ i ∈ List.range (2 * k + 1),
            (((bitsOfFin ((2 * k + 1) * m) (splitCoinEquiv ((2 * k + 1) * m) d r).1 ++
                bitsOfFin d (splitCoinEquiv ((2 * k + 1) * m) d r).2).drop (i * m)).take m) =
            ((bitsOfFin ((2 * k + 1) * m) (splitCoinEquiv ((2 * k + 1) * m) d r).1).drop (i * m)).take m := by
          intro i hi
          simp only [List.mem_range] at hi
          rw [List.drop_append_of_le_length (by rw [bitsOfFin_length]; exact Nat.mul_le_mul_right m (le_of_lt hi))]
          rw [List.take_append_of_le_length (by
            rw [List.length_drop, bitsOfFin_length]
            have : (i + 1) * m ≤ (2 * k + 1) * m := Nat.mul_le_mul_right m hi
            rw [Nat.add_mul, Nat.one_mul] at this; omega)]
        simp only [M', WordProg.eval, decide_eq_true_eq]
        change k + 1 ≤ ((List.range (2 * k + 1)).filter (fun i =>
              M.prog.eval x (((bitsOfFin ((2 * k + 1) * m) (splitCoinEquiv ((2 * k + 1) * m) d r).1 ++
                bitsOfFin d (splitCoinEquiv ((2 * k + 1) * m) d r).2).drop (i * m)).take m))).length ↔ _
        have hfilt : (List.range (2 * k + 1)).filter (fun i =>
              M.prog.eval x (((bitsOfFin ((2 * k + 1) * m) (splitCoinEquiv ((2 * k + 1) * m) d r).1 ++
                bitsOfFin d (splitCoinEquiv ((2 * k + 1) * m) d r).2).drop (i * m)).take m)) =
            (List.range (2 * k + 1)).filter (fun i =>
              M.prog.eval x (((bitsOfFin ((2 * k + 1) * m) (splitCoinEquiv ((2 * k + 1) * m) d r).1).drop
                (i * m)).take m)) :=
          List.filter_congr (fun i hi => by rw [hslice_eq i hi])
        rw [hfilt])
    rw [hbij1]
    have hprod :
        (Finset.univ.filter fun p : Fin (2 ^ ((2 * k + 1) * m)) × Fin (2 ^ d) =>
          k + 1 ≤ ((List.range (2 * k + 1)).filter (fun i =>
            M.prog.eval x (((bitsOfFin ((2 * k + 1) * m) p.1).drop (i * m)).take m))).length) =
        (Finset.univ.filter fun r₁ : Fin (2 ^ ((2 * k + 1) * m)) =>
          k + 1 ≤ ((List.range (2 * k + 1)).filter (fun i =>
            M.prog.eval x (((bitsOfFin ((2 * k + 1) * m) r₁).drop (i * m)).take m))).length) ×ˢ
          (Finset.univ : Finset (Fin (2 ^ d))) := by
      ext p; simp
    rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    congr 1
    exact card_filter_equiv (blockCoinsEquiv (2 * k + 1) m)
      (fun r₁ => k + 1 ≤ ((List.range (2 * k + 1)).filter (fun i =>
        M.prog.eval x (((bitsOfFin ((2 * k + 1) * m) r₁).drop (i * m)).take m))).length)
      (fun f => k + 1 ≤ (Finset.univ.filter fun i : Fin (2 * k + 1) =>
        M.prog.eval x (bitsOfFin m (f i)) = true).card)
      (fun r₁ => by
        have hr : r₁ = (blockCoinsEquiv (2 * k + 1) m).symm (blockCoinsEquiv (2 * k + 1) m r₁) := by simp
        conv_lhs => rw [hr]
        have hlen_eq :
            ((List.range (2 * k + 1)).filter (fun i =>
              M.prog.eval x (((bitsOfFin ((2 * k + 1) * m)
                ((blockCoinsEquiv (2 * k + 1) m).symm (blockCoinsEquiv (2 * k + 1) m r₁))).drop
                  (i * m)).take m))).length =
            (Finset.univ.filter fun i : Fin (2 * k + 1) =>
              M.prog.eval x (bitsOfFin m (blockCoinsEquiv (2 * k + 1) m r₁ i)) = true).card := by
          have h1 : (List.range (2 * k + 1)).filter (fun i =>
              M.prog.eval x (((bitsOfFin ((2 * k + 1) * m)
                ((blockCoinsEquiv (2 * k + 1) m).symm (blockCoinsEquiv (2 * k + 1) m r₁))).drop
                  (i * m)).take m)) =
              ((List.finRange (2 * k + 1)).filter (fun i : Fin (2 * k + 1) =>
                M.prog.eval x (bitsOfFin m (blockCoinsEquiv (2 * k + 1) m r₁ i)))).map Fin.val := by
            have hrange : List.range (2 * k + 1) = (List.finRange (2 * k + 1)).map Fin.val := by
              apply List.ext_getElem <;> simp
            rw [hrange, List.filter_map]
            congr 1
            refine List.filter_congr fun i _ => ?_
            simpa only [Function.comp_apply] using congrArg (M.prog.eval x)
              (bitsOfFin_blockCoinsEquiv_symm_slice (2 * k + 1) m (blockCoinsEquiv (2 * k + 1) m r₁) i)
          rw [h1, List.length_map]
          have h2 : (Finset.univ.filter fun i : Fin (2 * k + 1) =>
                M.prog.eval x (bitsOfFin m (blockCoinsEquiv (2 * k + 1) m r₁ i)) = true) =
              ((List.finRange (2 * k + 1)).filter (fun i : Fin (2 * k + 1) =>
                M.prog.eval x (bitsOfFin m (blockCoinsEquiv (2 * k + 1) m r₁ i)))).toFinset := by
            ext i; simp
          rw [h2, List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
        rw [hlen_eq])
  -- Express `M'.accProb x` as the exact binomial sum in `p = M.accProb x`.
  have hprob :
      M'.accProb x =
        ∑ j ∈ (Finset.range (2 * k + 2)).filter (fun j => k + 1 ≤ j),
          (Nat.choose (2 * k + 1) j : ℚ) * (M.accProb x) ^ j *
            (1 - M.accProb x) ^ (2 * k + 1 - j) := by
    unfold ProbProg.accProb
    rw [hcnt, accProb_majRepeat_eq_binom M kHalf x, ← htot, pow_add]
    have hposd : (2 ^ d : ℚ) ≠ 0 := by positivity
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      mul_div_mul_right _ _ hposd, Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← div_eq_mul_inv]
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    have h1m : 1 - (M.accCount x : ℚ) / (2 ^ m : ℚ) =
        ((2 ^ m - M.accCount x : Nat) : ℚ) / (2 ^ m : ℚ) := by
      simpa [ProbProg.accProb, m] using one_sub_accProb M x
    change _ = (Nat.choose (2 * k + 1) j : ℚ) * ((M.accCount x : ℚ) / (2 ^ m : ℚ)) ^ j *
      (1 - (M.accCount x : ℚ) / (2 ^ m : ℚ)) ^ (2 * k + 1 - j)
    rw [h1m, div_pow, div_pow, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
    have hpow : ((2 ^ m : ℚ)) ^ j * ((2 ^ m : ℚ)) ^ (2 * k + 1 - j) = (2 ^ ((2 * k + 1) * m) : ℚ) := by
      rw [← pow_add, Nat.add_sub_of_le (by omega), ← pow_mul, Nat.mul_comm]
    rw [← hpow]
    field_simp
    ring
  rw [hprob]
  exact maj_tail_bound_rat (M.accProb_nonneg x) hp

/-- Pure-`ℚ` exponential error amplification for `BPP`: any threshold `α ∈ (1/2, 1]` amplifies
to `≥ 1 - (1/2)^s(|x|)` on YES and `≤ (1/2)^s(|x|)` on NO. -/
theorem bpp_error_amplification {α : ℚ} {L : Word → Bool}
    (hα0 : (1 / 2 : ℚ) < α) (hα1 : α ≤ 1) (hBPP : InBPPWith α L) (sPoly : PolyBound) :
    ∃ M' : ProbProg, ∀ x : Word,
      (L x = true → 1 - (1 / 2 : ℚ) ^ (sPoly.eval x.length) ≤ M'.accProb x) ∧
      (L x = false → M'.accProb x ≤ (1 / 2 : ℚ) ^ (sPoly.eval x.length)) := by
  rcases hBPP with ⟨M, hM⟩
  set δ := α - 1 / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  set q := 1 - 4 * δ ^ 2
  have hq0 : 0 ≤ q := by
    dsimp only [q, δ]; nlinarith
  have hq1 : q < 1 := by
    dsimp only [q]; nlinarith
  obtain ⟨c, hc⟩ := exists_pow_le_rat hq0 hq1 (by norm_num : (0 : ℚ) < 1 / 2)
  set kHalf : PolyBound := (PolyBound.const c).mul sPoly
  set tBound : PolyBound := (PolyBound.const 2).mul kHalf |>.add (PolyBound.const 1)
  set M' : ProbProg := ⟨.majRepeat kHalf M.coinBound M.prog, tBound.mul M.coinBound⟩
  refine ⟨M', fun x => ⟨fun hLx => ?_, fun hLx => ?_⟩⟩
  · -- YES case: apply `accProb_majRepeat_le` to the complemented machine `Mnot`!
    set Mnot : ProbProg := ⟨.not M.prog, M.coinBound⟩
    have hMnot_le : Mnot.accProb x ≤ 1 / 2 - δ := by
      rw [ProbProg.accProb_not]; have := (hM x).1 hLx; dsimp only [δ]; linarith
    have hmaj_not := accProb_majRepeat_le Mnot kHalf x (by linarith)
    -- Relating `M'` and `Mnot'` via exact complementarity on `2 * k + 1` odd trials:
    have hcomp_maj :
        1 - M'.accProb x =
          (ProbProg.mk (.majRepeat kHalf Mnot.coinBound Mnot.prog) (tBound.mul Mnot.coinBound)).accProb x := by
      rw [← ProbProg.accProb_not]
      unfold ProbProg.accProb ProbProg.accCount ProbProg.coins
      refine congrArg (fun n : Nat => (n : ℚ) / (2 ^ ((tBound.mul M.coinBound).eval x.length) : ℚ)) ?_
      refine congrArg Finset.card (Finset.filter_congr fun r _ => ?_)
      simp only [M', Mnot, WordProg.eval, Bool.not_eq_true', decide_eq_false_iff_not,
        decide_eq_true_eq, not_le]
      set k := kHalf.eval x.length
      set b := M.coinBound.eval x.length
      set pred : Nat → Bool := fun i =>
        M.prog.eval x (((bitsOfFin ((tBound.mul M.coinBound).eval x.length) r).drop (i * b)).take b)
      have hsum :
          ((List.range (2 * k + 1)).filter pred).length +
            ((List.range (2 * k + 1)).filter (fun i => !pred i)).length = 2 * k + 1 := by
        have haux : ∀ ls : List Nat,
            (ls.filter pred).length + (ls.filter (fun i => !pred i)).length = ls.length := by
          intro ls
          induction ls with
          | nil => simp
          | cons a as ih =>
              cases hp : pred a <;> simp [hp] <;> omega
        simpa [List.length_range] using haux (List.range (2 * k + 1))
      change ((List.range (2 * k + 1)).filter pred).length < k + 1 ↔
        k + 1 ≤ ((List.range (2 * k + 1)).filter (fun i => !pred i)).length
      omega
    dsimp only at hmaj_not
    rw [← hcomp_maj] at hmaj_not
    have h4pq : 4 * Mnot.accProb x * (1 - Mnot.accProb x) ≤ q := by
      have h0 : 0 ≤ Mnot.accProb x := Mnot.accProb_nonneg x
      dsimp only [q]; nlinarith
    have hbound :
        Mnot.accProb x * (4 * Mnot.accProb x * (1 - Mnot.accProb x)) ^ (kHalf.eval x.length) ≤
          (1 / 2 : ℚ) ^ (sPoly.eval x.length) := by
      have hnn1 : 0 ≤ 4 * Mnot.accProb x * (1 - Mnot.accProb x) := by
        have h0 := Mnot.accProb_nonneg x; have h1 := Mnot.accProb_le_one x; nlinarith
      calc Mnot.accProb x * (4 * Mnot.accProb x * (1 - Mnot.accProb x)) ^ (kHalf.eval x.length)
          ≤ 1 * q ^ (kHalf.eval x.length) :=
            mul_le_mul (Mnot.accProb_le_one x) (pow_le_pow_left₀ hnn1 h4pq _)
              (pow_nonneg hnn1 _) (by norm_num)
        _ = (q ^ c) ^ (sPoly.eval x.length) := by
            simp only [one_mul, kHalf, PolyBound.eval_mul, PolyBound.eval_const, pow_mul]
        _ ≤ (1 / 2 : ℚ) ^ (sPoly.eval x.length) :=
            pow_le_pow_left₀ (pow_nonneg hq0 c) hc _
    linarith
  · -- NO case: `M.accProb x ≤ 1/2 - δ`, direct application of `accProb_majRepeat_le`.
    have hM_le : M.accProb x ≤ 1 / 2 - δ := by
      have := (hM x).2 hLx; dsimp only [δ]; linarith
    have hmaj := accProb_majRepeat_le M kHalf x (by linarith)
    have h4pq : 4 * M.accProb x * (1 - M.accProb x) ≤ q := by
      have h0 : 0 ≤ M.accProb x := M.accProb_nonneg x
      dsimp only [q]; nlinarith
    have hnn1 : 0 ≤ 4 * M.accProb x * (1 - M.accProb x) := by
      have h0 := M.accProb_nonneg x; have h1 := M.accProb_le_one x; nlinarith
    calc M'.accProb x
        ≤ M.accProb x * (4 * M.accProb x * (1 - M.accProb x)) ^ (kHalf.eval x.length) := hmaj
      _ ≤ 1 * q ^ (kHalf.eval x.length) :=
          mul_le_mul (M.accProb_le_one x) (pow_le_pow_left₀ hnn1 h4pq _)
            (pow_nonneg hnn1 _) (by norm_num)
      _ = (q ^ c) ^ (sPoly.eval x.length) := by
          simp only [one_mul, kHalf, PolyBound.eval_mul, PolyBound.eval_const, pow_mul]
      _ ≤ (1 / 2 : ℚ) ^ (sPoly.eval x.length) :=
          pow_le_pow_left₀ (pow_nonneg hq0 c) hc _

/-- Threshold invariance of `BPP` across the entire open interval `(1/2, 1)`. -/
theorem bpp_threshold_invariance {α β : ℚ} {L : Word → Bool}
    (hα0 : (1 / 2 : ℚ) < α) (hα1 : α < 1) (hβ0 : (1 / 2 : ℚ) < β) (hβ1 : β < 1) :
    InBPPWith α L ↔ InBPPWith β L := by
  have hdir : ∀ {a b : ℚ}, (1 / 2 : ℚ) < a → a < 1 → (1 / 2 : ℚ) < b → b < 1 →
      InBPPWith a L → InBPPWith b L := by
    intro a b ha0 ha1 _ hb1 hL
    obtain ⟨s, hs⟩ := exists_pow_le_rat (q := 1 / 2) (ε := 1 - b)
      (by norm_num) (by norm_num) (by linarith)
    obtain ⟨M', hM'⟩ := bpp_error_amplification ha0 (le_of_lt ha1) hL (PolyBound.const s)
    refine ⟨M', fun x => ⟨fun hLx => ?_, fun hLx => ?_⟩⟩
    · have h1 := (hM' x).1 hLx; simp only [PolyBound.eval_const] at h1; linarith
    · have h1 := (hM' x).2 hLx; simp only [PolyBound.eval_const] at h1; linarith
  exact ⟨hdir hα0 hα1 hβ0 hβ1, hdir hβ0 hβ1 hα0 hα1⟩

/-! ## Section 6: Flagship Structural Identities and Seven-Class Lattice -/

/-- **Gill (1977) Flagship Structural Identity 1 (`ZPP = RP ∩ co-RP`):**
Constructive bidirectional compilation between ternary zero-error Las Vegas machines (`ZPP`) and
pairs of one-sided error machines (`RP` and `co-RP`). -/
theorem gill77_zpp_eq_rp_inter_corp (L : Word → Bool) :
    InZPP L ↔ InRP L ∧ InCoRP L := by
  constructor
  · rintro ⟨Z, hze, hdunno⟩
    constructor
    · -- `ZPP ⊆ RP`: accept iff `Z.accProg` accepts.
      refine ⟨⟨Z.accProg, Z.coinBound⟩, fun x => ⟨fun hLx => ?_, fun hLx => ?_⟩⟩
      · -- On YES, `Z.evalOut` is never `.reject`, so `accCount + dunnoCount = 2 ^ m`.
        have hpart : (ProbProg.mk Z.accProg Z.coinBound).accCount x + Z.dunnoCount x =
            2 ^ Z.coinBound.eval x.length := by
          set m := Z.coinBound.eval x.length
          set sAcc := Finset.univ.filter fun r : Fin (2 ^ m) => Z.accProg.eval x (bitsOfFin m r) = true
          set sDun := Finset.univ.filter fun r : Fin (2 ^ m) => Z.evalOut x (bitsOfFin m r) = .dunno
          have hdisj : Disjoint sAcc sDun := by
            rw [Finset.disjoint_left]
            intro r hr1 hr2
            dsimp only [sAcc, sDun] at hr1 hr2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr1 hr2
            simp [ZPPProg.evalOut, hr1] at hr2
          have hunion : sAcc ∪ sDun = Finset.univ := by
            ext r
            dsimp only [sAcc, sDun]
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            by_cases ha : Z.accProg.eval x (bitsOfFin m r) = true
            · exact Or.inl ha
            · right
              have hnr := (hze x r).1 hLx
              change (if Z.accProg.eval x (bitsOfFin m r) = true then ZPPOut.accept
                else if Z.rejProg.eval x (bitsOfFin m r) = true then ZPPOut.reject
                else ZPPOut.dunno) ≠ ZPPOut.reject at hnr
              unfold ZPPProg.evalOut
              simp only [ha] at hnr ⊢
              cases hr : Z.rejProg.eval x (bitsOfFin m r)
              · simp
              · simp [hr] at hnr
          have hcard := Finset.card_union_of_disjoint hdisj
          rw [hunion, Finset.card_univ, Fintype.card_fin] at hcard
          exact hcard.symm
        have hd := hdunno x
        unfold ZPPProg.dunnoProb at hd
        unfold ProbProg.accProb ProbProg.coins
        have hpos : (0 : ℚ) < (2 ^ Z.coinBound.eval x.length : ℚ) := by positivity
        have hq : ((ProbProg.mk Z.accProg Z.coinBound).accCount x : ℚ) + (Z.dunnoCount x : ℚ) =
            (2 ^ Z.coinBound.eval x.length : ℚ) := by exact_mod_cast hpart
        have hsum : ((ProbProg.mk Z.accProg Z.coinBound).accCount x : ℚ) /
            (2 ^ Z.coinBound.eval x.length : ℚ) +
            (Z.dunnoCount x : ℚ) / (2 ^ Z.coinBound.eval x.length : ℚ) = 1 := by
          rw [← add_div, hq, div_self (ne_of_gt hpos)]
        linarith
      · -- On NO, `Z.accProg` never accepts.
        unfold ProbProg.accProb ProbProg.accCount ProbProg.coins
        have hzero : (Finset.univ.filter fun r : Fin (2 ^ Z.coinBound.eval x.length) =>
            Z.accProg.eval x (bitsOfFin (Z.coinBound.eval x.length) r) = true) = ∅ := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          intro ha
          have hna := (hze x r).2 hLx
          simp [ZPPProg.evalOut, ha] at hna
        rw [hzero]; simp
    · -- `ZPP ⊆ co-RP`: accept `complLang L` iff `Z.rejProg` accepts (and `accProg` is false).
      refine ⟨⟨.and (.not Z.accProg) Z.rejProg, Z.coinBound⟩, fun x => ⟨fun hLx => ?_, fun hLx => ?_⟩⟩
      · have hLf : L x = false := by simp [complLang] at hLx; exact hLx
        have hpart : (ProbProg.mk (.and (.not Z.accProg) Z.rejProg) Z.coinBound).accCount x +
            Z.dunnoCount x = 2 ^ Z.coinBound.eval x.length := by
          set m := Z.coinBound.eval x.length
          set sRej := Finset.univ.filter fun r : Fin (2 ^ m) =>
            (WordProg.and (.not Z.accProg) Z.rejProg).eval x (bitsOfFin m r) = true
          set sDun := Finset.univ.filter fun r : Fin (2 ^ m) => Z.evalOut x (bitsOfFin m r) = .dunno
          have hdisj : Disjoint sRej sDun := by
            rw [Finset.disjoint_left]
            intro r hr1 hr2
            dsimp only [sRej, sDun] at hr1 hr2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr1 hr2
            simp only [WordProg.eval, Bool.and_eq_true, Bool.not_eq_true'] at hr1
            simp [ZPPProg.evalOut, hr1.1, hr1.2] at hr2
          have hunion : sRej ∪ sDun = Finset.univ := by
            ext r
            dsimp only [sRej, sDun]
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            simp only [WordProg.eval, Bool.and_eq_true, Bool.not_eq_true']
            have hna := (hze x r).2 hLf
            change (if Z.accProg.eval x (bitsOfFin m r) = true then ZPPOut.accept
              else if Z.rejProg.eval x (bitsOfFin m r) = true then ZPPOut.reject
              else ZPPOut.dunno) ≠ ZPPOut.accept at hna
            have haf : Z.accProg.eval x (bitsOfFin m r) = false := by
              cases h : Z.accProg.eval x (bitsOfFin m r)
              · rfl
              · simp [h] at hna
            by_cases hr : Z.rejProg.eval x (bitsOfFin m r) = true
            · exact Or.inl ⟨haf, hr⟩
            · right; simp [ZPPProg.evalOut, haf, hr]
          have hcard := Finset.card_union_of_disjoint hdisj
          rw [hunion, Finset.card_univ, Fintype.card_fin] at hcard
          exact hcard.symm
        have hd := hdunno x
        unfold ZPPProg.dunnoProb at hd
        unfold ProbProg.accProb ProbProg.coins
        have hpos : (0 : ℚ) < (2 ^ Z.coinBound.eval x.length : ℚ) := by positivity
        have hq : ((ProbProg.mk (.and (.not Z.accProg) Z.rejProg) Z.coinBound).accCount x : ℚ) +
            (Z.dunnoCount x : ℚ) = (2 ^ Z.coinBound.eval x.length : ℚ) := by exact_mod_cast hpart
        have hsum : ((ProbProg.mk (.and (.not Z.accProg) Z.rejProg) Z.coinBound).accCount x : ℚ) /
            (2 ^ Z.coinBound.eval x.length : ℚ) +
            (Z.dunnoCount x : ℚ) / (2 ^ Z.coinBound.eval x.length : ℚ) = 1 := by
          rw [← add_div, hq, div_self (ne_of_gt hpos)]
        linarith
      · have hLt : L x = true := by simp [complLang] at hLx; exact hLx
        unfold ProbProg.accProb ProbProg.accCount ProbProg.coins
        have hzero : (Finset.univ.filter fun r : Fin (2 ^ Z.coinBound.eval x.length) =>
            (WordProg.and (.not Z.accProg) Z.rejProg).eval x
              (bitsOfFin (Z.coinBound.eval x.length) r) = true) = ∅ := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, WordProg.eval, Bool.and_eq_true, Bool.not_eq_true']
          rintro ⟨haf, hrt⟩
          have hnr := (hze x r).1 hLt
          simp [ZPPProg.evalOut, haf, hrt] at hnr
        rw [hzero]; simp
  · -- Backward (`RP ∩ co-RP ⊆ ZPP`): run `M1` on first `m1` coins and `M2` on next `m2` coins!
    rintro ⟨⟨M1, hM1⟩, ⟨M2, hM2⟩⟩
    set cTot := M1.coinBound.add M2.coinBound
    set Z : ZPPProg :=
      ⟨.takeCoinsPoly M1.coinBound M1.prog,
       .shiftCoinsPoly M1.coinBound (.takeCoinsPoly M2.coinBound M2.prog),
       cTot⟩
    have hzero_of_prob0 : ∀ (M : ProbProg) (x : Word), M.accProb x = 0 →
        ∀ r : Fin (2 ^ M.coins x.length), M.prog.eval x (bitsOfFin (M.coins x.length) r) = false := by
      intro M x h0 r
      unfold ProbProg.accProb ProbProg.accCount at h0
      have hpos : (2 ^ M.coins x.length : ℚ) ≠ 0 := by positivity
      rw [div_eq_zero_iff] at h0
      have hcard : (Finset.univ.filter fun u : Fin (2 ^ M.coins x.length) =>
          M.prog.eval x (bitsOfFin (M.coins x.length) u) = true).card = 0 := by
        rcases h0 with h0 | h0
        · exact_mod_cast h0
        · exact absurd h0 hpos
      rw [Finset.card_eq_zero] at hcard
      cases hv : M.prog.eval x (bitsOfFin (M.coins x.length) r)
      · rfl
      · have hmem : r ∈ Finset.univ.filter (fun u : Fin (2 ^ M.coins x.length) =>
            M.prog.eval x (bitsOfFin (M.coins x.length) u) = true) := by simp [hv]
        rw [hcard] at hmem; cases hmem
    refine ⟨Z, ?_, ?_⟩
    · intro x
      set m1 := M1.coinBound.eval x.length
      set m2 := M2.coinBound.eval x.length
      set mTot := cTot.eval x.length
      intro r
      have hm12 : m1 + m2 ≤ mTot := PolyBound.eval_add_ge M1.coinBound M2.coinBound x.length
      constructor
      · intro hLt hrej
        simp only [ZPPProg.evalOut, Z, WordProg.eval] at hrej
        split_ifs at hrej with h1 h2
        set w2 := ((bitsOfFin mTot r).drop m1).take m2
        have hw2len : w2.length = m2 := by
          rw [List.length_take, List.length_drop, bitsOfFin_length]; omega
        obtain ⟨r₂, hbw2⟩ := exists_fin_of_word w2 hw2len
        have hno := hzero_of_prob0 M2 x ((hM2 x).2 (by simp [complLang, hLt])) r₂
        change M2.prog.eval x (bitsOfFin m2 r₂) = false at hno
        rw [hbw2] at hno
        change M2.prog.eval x w2 = true at h2
        rw [hno] at h2; cases h2
      · intro hLf hacc
        simp only [ZPPProg.evalOut, Z, WordProg.eval] at hacc
        split_ifs at hacc with h1
        set w1 := (bitsOfFin mTot r).take m1
        have hw1len : w1.length = m1 := by
          rw [List.length_take, bitsOfFin_length]; omega
        obtain ⟨r₁, hbw1⟩ := exists_fin_of_word w1 hw1len
        have hno := hzero_of_prob0 M1 x ((hM1 x).2 hLf) r₁
        change M1.prog.eval x (bitsOfFin m1 r₁) = false at hno
        rw [hbw1] at hno
        change M1.prog.eval x w1 = true at h1
        rw [hno] at h1; cases h1
    · intro x
      set m1 := M1.coinBound.eval x.length
      set m2 := M2.coinBound.eval x.length
      set mTot := cTot.eval x.length
      have hm12 : m1 + m2 ≤ mTot := PolyBound.eval_add_ge M1.coinBound M2.coinBound x.length
      cases hLx : L x with
      | true =>
          -- On YES, `dunnoCount ≤ 2^mTot - accCount(takeCoins m1 M1) = (1 - accProb M1) * 2^mTot`.
          set M1pad : ProbProg := ⟨.takeCoinsPoly M1.coinBound M1.prog, cTot⟩
          have hle_cnt : Z.dunnoCount x ≤ 2 ^ mTot - M1pad.accCount x := by
            change Z.dunnoCount x ≤ 2 ^ M1pad.coins x.length - M1pad.accCount x
            rw [card_filter_false_eq M1pad x]
            unfold ZPPProg.dunnoCount
            dsimp only [ProbProg.coins, M1pad]
            apply Finset.card_le_card
            intro r hr
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, ZPPProg.evalOut, Z,
              WordProg.eval] at hr ⊢
            split_ifs at hr with h1 h2
            exact ⟨Finset.mem_univ r, Bool.eq_false_iff.mpr h1⟩
          have hpad := accProb_pad_tail_coins M1 M2.coinBound x
          have hacc : (1 / 2 : ℚ) ≤ M1pad.accProb x := by
            simpa [M1pad, cTot, hpad] using (hM1 x).1 hLx
          unfold ZPPProg.dunnoProb
          have hpos : (0 : ℚ) < (2 ^ mTot : ℚ) := by positivity
          have hsub : ((2 ^ mTot - M1pad.accCount x : Nat) : ℚ) / (2 ^ mTot : ℚ) =
              1 - M1pad.accProb x := (one_sub_accProb M1pad x).symm
          have hdiv : (Z.dunnoCount x : ℚ) / (2 ^ mTot : ℚ) ≤
              ((2 ^ mTot - M1pad.accCount x : Nat) : ℚ) / (2 ^ mTot : ℚ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast hle_cnt) (le_of_lt hpos)
          change (Z.dunnoCount x : ℚ) / (2 ^ mTot : ℚ) ≤ 1 / 2
          linarith
      | false =>
          -- On NO, `dunnoCount ≤ 2^mTot - accCount(shift m1 (take m2 M2))`.
          set M2pad : ProbProg :=
            ⟨.shiftCoinsPoly M1.coinBound (.takeCoinsPoly M2.coinBound M2.prog), cTot⟩
          have hle_cnt : Z.dunnoCount x ≤ 2 ^ mTot - M2pad.accCount x := by
            change Z.dunnoCount x ≤ 2 ^ M2pad.coins x.length - M2pad.accCount x
            rw [card_filter_false_eq M2pad x]
            unfold ZPPProg.dunnoCount
            dsimp only [ProbProg.coins, M2pad]
            apply Finset.card_le_card
            intro r hr
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, ZPPProg.evalOut, Z,
              WordProg.eval] at hr ⊢
            split_ifs at hr with h1 h2
            exact ⟨Finset.mem_univ r, Bool.eq_false_iff.mpr h2⟩
          -- Compute `M2pad.accProb x = M2.accProb x` via two `splitCoinEquiv`s!
          have hpad2 : M2pad.accProb x = M2.accProb x := by
            set d := mTot - (m1 + m2)
            have htot : m1 + (m2 + d) = mTot := by omega
            have hcnt : M2pad.accCount x = 2 ^ m1 * (M2.accCount x * 2 ^ d) := by
              unfold ProbProg.accCount ProbProg.coins
              simp only [M2pad, WordProg.eval]
              change (Finset.univ.filter fun r : Fin (2 ^ mTot) =>
                  M2.prog.eval x (((bitsOfFin mTot r).drop m1).take m2) = true).card = _
              have hcast :
                  (Finset.univ.filter fun r : Fin (2 ^ mTot) =>
                    M2.prog.eval x (((bitsOfFin mTot r).drop m1).take m2) = true).card =
                  (Finset.univ.filter fun r : Fin (2 ^ (m1 + (m2 + d))) =>
                    M2.prog.eval x (((bitsOfFin (m1 + (m2 + d)) r).drop m1).take m2) = true).card := by
                revert htot; generalize mTot = mt; intro ht; subst ht; rfl
              rw [hcast]
              have hbij1 := card_filter_equiv (splitCoinEquiv m1 (m2 + d))
                (fun r => M2.prog.eval x (((bitsOfFin (m1 + (m2 + d)) r).drop m1).take m2) = true)
                (fun p => M2.prog.eval x ((bitsOfFin (m2 + d) p.2).take m2) = true) (fun r => by
                  have hr : r = (splitCoinEquiv m1 (m2 + d)).symm (splitCoinEquiv m1 (m2 + d) r) := by simp
                  conv_lhs => rw [hr, bitsOfFin_splitCoinEquiv_symm,
                    List.drop_left' (bitsOfFin_length m1 _)])
              rw [hbij1]
              have hprod1 :
                  (Finset.univ.filter fun p : Fin (2 ^ m1) × Fin (2 ^ (m2 + d)) =>
                    M2.prog.eval x ((bitsOfFin (m2 + d) p.2).take m2) = true) =
                  (Finset.univ : Finset (Fin (2 ^ m1))) ×ˢ
                    (Finset.univ.filter fun u : Fin (2 ^ (m2 + d)) =>
                      M2.prog.eval x ((bitsOfFin (m2 + d) u).take m2) = true) := by
                ext p; simp
              rw [hprod1, Finset.card_product, Finset.card_univ, Fintype.card_fin]
              congr 1
              have hbij2 := card_filter_equiv (splitCoinEquiv m2 d)
                (fun u => M2.prog.eval x ((bitsOfFin (m2 + d) u).take m2) = true)
                (fun p => M2.prog.eval x (bitsOfFin m2 p.1) = true) (fun u => by
                  have hu : u = (splitCoinEquiv m2 d).symm (splitCoinEquiv m2 d u) := by simp
                  conv_lhs => rw [hu, bitsOfFin_splitCoinEquiv_symm,
                    List.take_left' (bitsOfFin_length m2 _)])
              rw [hbij2]
              have hprod2 :
                  (Finset.univ.filter fun p : Fin (2 ^ m2) × Fin (2 ^ d) =>
                    M2.prog.eval x (bitsOfFin m2 p.1) = true) =
                  (Finset.univ.filter fun r₂ : Fin (2 ^ m2) =>
                    M2.prog.eval x (bitsOfFin m2 r₂) = true) ×ˢ
                    (Finset.univ : Finset (Fin (2 ^ d))) := by
                ext p; simp
              rw [hprod2, Finset.card_product, Finset.card_univ, Fintype.card_fin]
            unfold ProbProg.accProb
            rw [hcnt]
            change ((2 ^ m1 * (M2.accCount x * 2 ^ d) : Nat) : ℚ) / (2 ^ mTot : ℚ) =
              (M2.accCount x : ℚ) / (2 ^ m2 : ℚ)
            rw [← htot, pow_add, pow_add]
            push_cast
            have h1 : (2 ^ m1 : ℚ) ≠ 0 := by positivity
            have h2 : (2 ^ d : ℚ) ≠ 0 := by positivity
            field_simp
          have hacc : (1 / 2 : ℚ) ≤ M2pad.accProb x := by
            rw [hpad2]; exact (hM2 x).1 (by simp [complLang, hLx])
          unfold ZPPProg.dunnoProb
          have hpos : (0 : ℚ) < (2 ^ mTot : ℚ) := by positivity
          have hsub : ((2 ^ mTot - M2pad.accCount x : Nat) : ℚ) / (2 ^ mTot : ℚ) =
              1 - M2pad.accProb x := (one_sub_accProb M2pad x).symm
          have hdiv : (Z.dunnoCount x : ℚ) / (2 ^ mTot : ℚ) ≤
              ((2 ^ mTot - M2pad.accCount x : Nat) : ℚ) / (2 ^ mTot : ℚ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast hle_cnt) (le_of_lt hpos)
          change (Z.dunnoCount x : ℚ) / (2 ^ mTot : ℚ) ≤ 1 / 2
          linarith

/-- `P ⊆ ZPP` using `0` random coins (`Pr[dunno] = 0 ≤ 1/2`). -/
theorem gill77_p_subset_zpp {L : Word → Bool} (hP : InP L) : InZPP L := by
  rcases hP with ⟨p, hp⟩
  refine ⟨⟨p, .not p, PolyBound.const 0⟩, ?_, ?_⟩
  · intro x r
    have hr : bitsOfFin ((PolyBound.const 0).eval x.length) r = [] := by
      simp [bitsOfFin]
    simp only [ZPPProg.evalOut, hr, WordProg.eval, hp x]
    constructor <;> intro hLx <;> simp [hLx]
  · intro x
    unfold ZPPProg.dunnoProb ZPPProg.dunnoCount
    have h0 : (Finset.univ.filter fun r : Fin (2 ^ (PolyBound.const 0).eval x.length) =>
        (ZPPProg.mk p (.not p) (PolyBound.const 0)).evalOut x
          (bitsOfFin ((PolyBound.const 0).eval x.length) r) = .dunno) = ∅ := by
      ext r
      have hr : bitsOfFin ((PolyBound.const 0).eval x.length) r = [] := by simp [bitsOfFin]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        ZPPProg.evalOut, hr, WordProg.eval]
      cases p.eval x [] <;> simp
    rw [h0]; norm_num

/-- `RP ⊆ NP`: any `RP` machine is an exact `NP` witness verifier (since `accProb ≥ 1/2 > 0` iff
at least one accepting coin string exists). -/
theorem gill77_rp_subset_np {L : Word → Bool} (hRP : InRP L) : InNP L := by
  rcases hRP with ⟨M, hM⟩
  refine ⟨M.prog, M.coinBound, fun x => ⟨fun hLx => ?_, fun ⟨w, hwlen, hacc⟩ => ?_⟩⟩
  · have hge := (hM x).1 hLx
    unfold ProbProg.accProb ProbProg.accCount ProbProg.coins at hge
    have hpos : (0 : ℚ) < (2 ^ M.coinBound.eval x.length : ℚ) := by positivity
    have hne : (Finset.univ.filter fun r : Fin (2 ^ M.coinBound.eval x.length) =>
        M.prog.eval x (bitsOfFin (M.coinBound.eval x.length) r) = true).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty] at hge
      norm_num at hge
    rcases hne with ⟨r, hr⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    exact ⟨bitsOfFin (M.coinBound.eval x.length) r, bitsOfFin_length _ r, hr⟩
  · by_contra hne
    have hLf : L x = false := by cases h : L x <;> simp_all
    have h0 := (hM x).2 hLf
    unfold ProbProg.accProb ProbProg.accCount ProbProg.coins at h0
    have hpos : (2 ^ M.coinBound.eval x.length : ℚ) ≠ 0 := by positivity
    rw [div_eq_zero_iff] at h0
    have hcard : (Finset.univ.filter fun r : Fin (2 ^ M.coinBound.eval x.length) =>
        M.prog.eval x (bitsOfFin (M.coinBound.eval x.length) r) = true).card = 0 := by
      rcases h0 with h0 | h0
      · exact_mod_cast h0
      · exact absurd h0 hpos
    rw [Finset.card_eq_zero] at hcard
    obtain ⟨rwFin, hbw⟩ := exists_fin_of_word w hwlen
    have hmem : rwFin ∈ Finset.univ.filter (fun r : Fin (2 ^ M.coinBound.eval x.length) =>
        M.prog.eval x (bitsOfFin (M.coinBound.eval x.length) r) = true) := by
      simp [hbw, hacc]
    rw [hcard] at hmem; cases hmem

/-- `RP ⊆ BPP` via 2-trial `orRepeat` amplification (`1 - (1/2)^2 = 3/4` vs `0 ≤ 1/4`). -/
theorem gill77_rp_subset_bpp {L : Word → Bool} (hRP : InRP L) : InBPP L := by
  obtain ⟨M', hM'⟩ := rp_error_amplification (by norm_num) (by norm_num) hRP (PolyBound.const 2)
  refine ⟨M', fun x => ⟨fun hLx => ?_, fun hLx => ?_⟩⟩
  · have h := (hM' x).1 hLx; simp only [PolyBound.eval_const] at h; norm_num at h; linarith
  · have h := (hM' x).2 hLx; linarith

/-- `co-RP ⊆ BPP` via complementation of `RP ⊆ BPP`. -/
theorem gill77_corp_subset_bpp {L : Word → Bool} (hCoRP : InCoRP L) : InBPP L := by
  obtain ⟨M, hM⟩ := gill77_rp_subset_bpp hCoRP
  refine ⟨⟨.not M.prog, M.coinBound⟩, fun x => ⟨fun hLx => ?_, fun hLx => ?_⟩⟩
  · rw [ProbProg.accProb_not]
    have h := (hM x).2 (by simp [complLang, hLx]); linarith
  · rw [ProbProg.accProb_not]
    have h := (hM x).1 (by simp [complLang, hLx]); linarith

/-- **Gill (1977) Flagship Inclusion Chain:**
`P ⊆ ZPP ⊆ RP ⊆ NP ∩ BPP` and `ZPP ⊆ co-RP ⊆ co-NP ∩ BPP`. -/
theorem gill77_inclusion_chain (L : Word → Bool) :
    (InP L → InZPP L) ∧
    (InZPP L → InRP L ∧ InCoRP L) ∧
    (InRP L → InNP L ∧ InBPP L) ∧
    (InCoRP L → InCoNP L ∧ InBPP L) :=
  ⟨gill77_p_subset_zpp,
   fun h => (gill77_zpp_eq_rp_inter_corp L).mp h,
   fun h => ⟨gill77_rp_subset_np h, gill77_rp_subset_bpp h⟩,
   fun h => ⟨gill77_rp_subset_np h, gill77_corp_subset_bpp h⟩⟩

/-- Helper counting coin paths on a `1 + m + d` split where coin `0` selects between `pTrue` and
`pFalse`. -/
private theorem accCount_ite_coin0 (pTrue pFalse : WordProg) (cBound : PolyBound) (x : Word)
    (hge : 1 ≤ cBound.eval x.length) :
    let mTot := cBound.eval x.length
    (ProbProg.mk (.ite (.coinBit 0) pTrue pFalse) cBound).accCount x =
      (Finset.univ.filter fun u : Fin (2 ^ (mTot - 1)) =>
        pTrue.eval x (true :: bitsOfFin (mTot - 1) u) = true).card +
      (Finset.univ.filter fun u : Fin (2 ^ (mTot - 1)) =>
        pFalse.eval x (false :: bitsOfFin (mTot - 1) u) = true).card := by
  intro mTot
  set r := mTot - 1
  have hsum : 1 + r = mTot := by omega
  unfold ProbProg.accCount ProbProg.coins
  change (Finset.univ.filter fun z : Fin (2 ^ mTot) =>
      (WordProg.ite (.coinBit 0) pTrue pFalse).eval x (bitsOfFin mTot z) = true).card = _
  have hcast :
      (Finset.univ.filter fun z : Fin (2 ^ mTot) =>
        (WordProg.ite (.coinBit 0) pTrue pFalse).eval x (bitsOfFin mTot z) = true).card =
      (Finset.univ.filter fun z : Fin (2 ^ (1 + r)) =>
        (WordProg.ite (.coinBit 0) pTrue pFalse).eval x (bitsOfFin (1 + r) z) = true).card := by
    revert hsum; generalize mTot = mt; intro hs; subst hs; rfl
  rw [hcast]
  have hbij := card_filter_equiv (splitCoinEquiv 1 r)
    (fun z => (WordProg.ite (.coinBit 0) pTrue pFalse).eval x (bitsOfFin (1 + r) z) = true)
    (fun p => (WordProg.ite (.coinBit 0) pTrue pFalse).eval x
      (bitsOfFin 1 p.1 ++ bitsOfFin r p.2) = true)
    (fun z => by
      have hz : z = (splitCoinEquiv 1 r).symm (splitCoinEquiv 1 r z) := by simp
      conv_lhs => rw [hz, bitsOfFin_splitCoinEquiv_symm])
  rw [hbij]
  have hdisj :
      (Finset.univ.filter fun p : Fin (2 ^ 1) × Fin (2 ^ r) =>
        (WordProg.ite (.coinBit 0) pTrue pFalse).eval x (bitsOfFin 1 p.1 ++ bitsOfFin r p.2) = true) =
      (Finset.univ.filter fun p : Fin (2 ^ 1) × Fin (2 ^ r) =>
        p.1 = ⟨1, by omega⟩ ∧ pTrue.eval x (true :: bitsOfFin r p.2) = true) ∪
      (Finset.univ.filter fun p : Fin (2 ^ 1) × Fin (2 ^ r) =>
        p.1 = ⟨0, by omega⟩ ∧ pFalse.eval x (false :: bitsOfFin r p.2) = true) := by
    ext ⟨b, u⟩
    have hb : b = ⟨0, by decide⟩ ∨ b = ⟨1, by decide⟩ := by
      rcases b with ⟨bv, hbv⟩
      rcases bv with _ | _ | bv
      · left; rfl
      · right; rfl
      · omega
    rcases hb with rfl | rfl
    · have h0 : bitsOfFin 1 ⟨0, by decide⟩ = [false] := by decide
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, h0]
      simp [WordProg.eval]
    · have h1 : bitsOfFin 1 ⟨1, by decide⟩ = [true] := by decide
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, h1]
      simp [WordProg.eval]
  rw [hdisj, Finset.card_union_of_disjoint]
  · congr 1
    · have hp1 :
          (Finset.univ.filter fun p : Fin (2 ^ 1) × Fin (2 ^ r) =>
            p.1 = ⟨1, by omega⟩ ∧ pTrue.eval x (true :: bitsOfFin r p.2) = true) =
          ({(⟨1, by omega⟩ : Fin (2 ^ 1))} : Finset (Fin (2 ^ 1))) ×ˢ
            (Finset.univ.filter fun u : Fin (2 ^ r) =>
              pTrue.eval x (true :: bitsOfFin r u) = true) := by
        ext ⟨b, u⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
          Finset.mem_singleton]
      rw [hp1, Finset.card_product, Finset.card_singleton, Nat.one_mul]
    · have hp0 :
          (Finset.univ.filter fun p : Fin (2 ^ 1) × Fin (2 ^ r) =>
            p.1 = ⟨0, by omega⟩ ∧ pFalse.eval x (false :: bitsOfFin r p.2) = true) =
          ({(⟨0, by omega⟩ : Fin (2 ^ 1))} : Finset (Fin (2 ^ 1))) ×ˢ
            (Finset.univ.filter fun u : Fin (2 ^ r) =>
              pFalse.eval x (false :: bitsOfFin r u) = true) := by
        ext ⟨b, u⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
          Finset.mem_singleton]
      rw [hp0, Finset.card_product, Finset.card_singleton, Nat.one_mul]
  · rw [Finset.disjoint_left]
    intro ⟨b, u⟩ h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    have := h1.1.symm.trans h2.1
    simp at this

/-- `NP ⊆ PP`: pad 1 selector coin `b` that unconditionally accepts on `b = true` (`2^m` paths)
and runs the `NP` verifier on `b = false` (`accCount(V)` paths), yielding `> 1/2` iff `accCount(V) ≥ 1`. -/
theorem gill77_np_subset_pp {L : Word → Bool} (hNP : InNP L) : InPP L := by
  rcases hNP with ⟨V, wBound, hV⟩
  set cBound := (PolyBound.const 1).add wBound
  set M : ProbProg :=
    ⟨.ite (.coinBit 0) (.const true) (.shiftCoinsPoly (PolyBound.const 1) (.takeCoinsPoly wBound V)),
     cBound⟩
  refine ⟨M, fun x => ?_⟩
  set m := wBound.eval x.length
  set mTot := cBound.eval x.length
  have hm1 : 1 + m ≤ mTot := by
    simpa [PolyBound.eval_const] using PolyBound.eval_add_ge (PolyBound.const 1) wBound x.length
  have hge1 : 1 ≤ mTot := by omega
  set d := (mTot - 1) - m
  have hmd : m + d = mTot - 1 := by omega
  have hite := accCount_ite_coin0 (.const true)
    (.shiftCoinsPoly (PolyBound.const 1) (.takeCoinsPoly wBound V)) cBound x hge1
  have htrue :
      (Finset.univ.filter fun u : Fin (2 ^ (mTot - 1)) =>
        (WordProg.const true).eval x (true :: bitsOfFin (mTot - 1) u) = true).card = 2 ^ (mTot - 1) := by
    simp [WordProg.eval]
  have hfalse :
      (Finset.univ.filter fun u : Fin (2 ^ (mTot - 1)) =>
        (WordProg.shiftCoinsPoly (PolyBound.const 1) (.takeCoinsPoly wBound V)).eval x
          (false :: bitsOfFin (mTot - 1) u) = true).card =
      (ProbProg.mk V wBound).accCount x * 2 ^ d := by
    have hdrop : ∀ u : Fin (2 ^ (mTot - 1)),
        (WordProg.shiftCoinsPoly (PolyBound.const 1) (.takeCoinsPoly wBound V)).eval x
          (false :: bitsOfFin (mTot - 1) u) =
        V.eval x ((bitsOfFin (mTot - 1) u).take m) := fun u => by
      simp [WordProg.eval, PolyBound.eval_const, m]
    simp_rw [hdrop]
    have hcast :
        (Finset.univ.filter fun u : Fin (2 ^ (mTot - 1)) =>
          V.eval x ((bitsOfFin (mTot - 1) u).take m) = true).card =
        (Finset.univ.filter fun u : Fin (2 ^ (m + d)) =>
          V.eval x ((bitsOfFin (m + d) u).take m) = true).card := by
      revert hmd; generalize mTot - 1 = r; intro hr; subst hr; rfl
    rw [hcast]
    have hbij := card_filter_equiv (splitCoinEquiv m d)
      (fun u => V.eval x ((bitsOfFin (m + d) u).take m) = true)
      (fun p => V.eval x (bitsOfFin m p.1) = true)
      (fun u => by
        have hu : u = (splitCoinEquiv m d).symm (splitCoinEquiv m d u) := by simp
        conv_lhs => rw [hu, bitsOfFin_splitCoinEquiv_symm, List.take_left' (bitsOfFin_length m _)])
    rw [hbij]
    have hprod :
        (Finset.univ.filter fun p : Fin (2 ^ m) × Fin (2 ^ d) =>
          V.eval x (bitsOfFin m p.1) = true) =
        (Finset.univ.filter fun w : Fin (2 ^ m) => V.eval x (bitsOfFin m w) = true) ×ˢ
          (Finset.univ : Finset (Fin (2 ^ d))) := by
      ext p; simp
    rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    rfl
  rw [ProbProg.half_lt_accProb_iff]
  change L x = true ↔ 2 ^ mTot < 2 * M.accCount x
  have hcnt : M.accCount x = 2 ^ (mTot - 1) + (ProbProg.mk V wBound).accCount x * 2 ^ d := by
    change (ProbProg.mk (.ite (.coinBit 0) (.const true)
      (.shiftCoinsPoly (PolyBound.const 1) (.takeCoinsPoly wBound V))) cBound).accCount x = _
    rw [hite, htrue, hfalse]
  have hpow : 2 ^ mTot = 2 * 2 ^ (mTot - 1) := by
    conv_lhs => rw [show mTot = (mTot - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  rw [hcnt, hpow, hV x]
  have hdpos : 0 < 2 ^ d := Nat.two_pow_pos d
  constructor
  · rintro ⟨w, hwlen, hacc⟩
    have hpos_acc : 0 < (ProbProg.mk V wBound).accCount x := by
      unfold ProbProg.accCount ProbProg.coins
      rw [Finset.card_pos]
      obtain ⟨rwFin, hbw⟩ := exists_fin_of_word w hwlen
      refine ⟨rwFin, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change V.eval x (bitsOfFin m rwFin) = true
      rw [hbw]; exact hacc
    have : 0 < (ProbProg.mk V wBound).accCount x * 2 ^ d := Nat.mul_pos hpos_acc hdpos
    omega
  · intro hlt
    have hpos_mul : 0 < (ProbProg.mk V wBound).accCount x * 2 ^ d := by omega
    have hpos_acc : 0 < (ProbProg.mk V wBound).accCount x := by
      by_contra h0
      have hz : (ProbProg.mk V wBound).accCount x = 0 := by omega
      simp [hz] at hpos_mul
    unfold ProbProg.accCount ProbProg.coins at hpos_acc
    rw [Finset.card_pos] at hpos_acc
    rcases hpos_acc with ⟨r, hr⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    exact ⟨bitsOfFin m r, bitsOfFin_length m r, hr⟩

/-- `co-NP ⊆ PP`: pad 1 selector coin `b` that accepts on `b = true` iff the next `m` coins are
all `false` (`1` path) and runs `!V` on `b = false` (`2^m - accCount(V)` paths). -/
theorem gill77_conp_subset_pp {L : Word → Bool} (hCoNP : InCoNP L) : InPP L := by
  rcases hCoNP with ⟨V, wBound, hV⟩
  set cBound := (PolyBound.const 1).add wBound
  set M : ProbProg :=
    ⟨.ite (.coinBit 0) (.coinAllFalse 1 wBound)
      (.not (.shiftCoinsPoly (PolyBound.const 1) (.takeCoinsPoly wBound V))),
     cBound⟩
  refine ⟨M, fun x => ?_⟩
  set m := wBound.eval x.length
  set mTot := cBound.eval x.length
  have hm1 : 1 + m ≤ mTot := by
    simpa [PolyBound.eval_const] using PolyBound.eval_add_ge (PolyBound.const 1) wBound x.length
  have hge1 : 1 ≤ mTot := by omega
  set d := (mTot - 1) - m
  have hmd : m + d = mTot - 1 := by omega
  have hite := accCount_ite_coin0 (.coinAllFalse 1 wBound)
    (.not (.shiftCoinsPoly (PolyBound.const 1) (.takeCoinsPoly wBound V))) cBound x hge1
  have htrue :
      (Finset.univ.filter fun u : Fin (2 ^ (mTot - 1)) =>
        (WordProg.coinAllFalse 1 wBound).eval x (true :: bitsOfFin (mTot - 1) u) = true).card =
      2 ^ d := by
    have heval : ∀ u : Fin (2 ^ (mTot - 1)),
        (WordProg.coinAllFalse 1 wBound).eval x (true :: bitsOfFin (mTot - 1) u) = true ↔
        (bitsOfFin (mTot - 1) u).take m = List.replicate m false := by
      intro u
      simp only [WordProg.eval, List.all_eq_true, List.mem_range, Bool.not_eq_true']
      constructor
      · intro h
        apply List.ext_getElem
        · rw [List.length_take, bitsOfFin_length, List.length_replicate]; omega
        · intro j hj1 hj2
          rw [List.length_replicate] at hj2
          have hj := h j hj2
          have hget : (true :: bitsOfFin (mTot - 1) u).getD (1 + j) false =
              ((bitsOfFin (mTot - 1) u).take m)[j]'hj1 := by
            have hj' : j < (bitsOfFin (mTot - 1) u).length := by rw [bitsOfFin_length]; omega
            rw [Nat.add_comm 1 j, List.getD_cons_succ, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem hj', Option.getD_some, List.getElem_take]
          rw [← hget, hj]; simp
      · intro h j hj
        have hjm : j < m := hj
        have hlen : ((bitsOfFin (mTot - 1) u).take m).length = m := by
          rw [List.length_take, bitsOfFin_length]; omega
        have hget : (true :: bitsOfFin (mTot - 1) u).getD (1 + j) false =
            ((bitsOfFin (mTot - 1) u).take m)[j]'(by omega) := by
          have hj' : j < (bitsOfFin (mTot - 1) u).length := by rw [bitsOfFin_length]; omega
          rw [Nat.add_comm 1 j, List.getD_cons_succ, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem hj', Option.getD_some, List.getElem_take]
        rw [hget]
        have he := congrArg (fun l => l[j]?) h
        rw [List.getElem?_eq_getElem (by omega),
          List.getElem?_eq_getElem (by rw [List.length_replicate]; exact hjm)] at he
        simpa using Option.some.inj he
    have hcast :
        (Finset.univ.filter fun u : Fin (2 ^ (mTot - 1)) =>
          (WordProg.coinAllFalse 1 wBound).eval x (true :: bitsOfFin (mTot - 1) u) = true).card =
        (Finset.univ.filter fun u : Fin (2 ^ (m + d)) =>
          (bitsOfFin (m + d) u).take m = List.replicate m false).card := by
      have h1 : (Finset.univ.filter fun u : Fin (2 ^ (mTot - 1)) =>
          (WordProg.coinAllFalse 1 wBound).eval x (true :: bitsOfFin (mTot - 1) u) = true) =
        (Finset.univ.filter fun u : Fin (2 ^ (mTot - 1)) =>
          (bitsOfFin (mTot - 1) u).take m = List.replicate m false) := by
        ext u; simp [heval u]
      rw [h1]
      revert hmd; generalize mTot - 1 = r; intro hr; subst hr; rfl
    rw [hcast]
    have hbij := card_filter_equiv (splitCoinEquiv m d)
      (fun u => (bitsOfFin (m + d) u).take m = List.replicate m false)
      (fun p => bitsOfFin m p.1 = List.replicate m false)
      (fun u => by
        have hu : u = (splitCoinEquiv m d).symm (splitCoinEquiv m d u) := by simp
        conv_lhs => rw [hu, bitsOfFin_splitCoinEquiv_symm, List.take_left' (bitsOfFin_length m _)])
    rw [hbij]
    have hzero : bitsOfFin m ⟨0, Nat.two_pow_pos m⟩ = List.replicate m false := by
      apply List.ext_getElem <;> simp [bitsOfFin]
    have hprod :
        (Finset.univ.filter fun p : Fin (2 ^ m) × Fin (2 ^ d) =>
          bitsOfFin m p.1 = List.replicate m false) =
        ({(⟨0, Nat.two_pow_pos m⟩ : Fin (2 ^ m))} : Finset (Fin (2 ^ m))) ×ˢ
          (Finset.univ : Finset (Fin (2 ^ d))) := by
      ext ⟨w, t⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
        Finset.mem_singleton, and_true]
      rw [← hzero]
      exact ⟨fun h => bitsOfFin_injective m h, fun h => by rw [h]⟩
    rw [hprod, Finset.card_product, Finset.card_singleton, Finset.card_univ, Fintype.card_fin,
      Nat.one_mul]
  have hfalse :
      (Finset.univ.filter fun u : Fin (2 ^ (mTot - 1)) =>
        (WordProg.not (.shiftCoinsPoly (PolyBound.const 1) (.takeCoinsPoly wBound V))).eval x
          (false :: bitsOfFin (mTot - 1) u) = true).card =
      (2 ^ m - (ProbProg.mk V wBound).accCount x) * 2 ^ d := by
    have hdrop : ∀ u : Fin (2 ^ (mTot - 1)),
        (WordProg.not (.shiftCoinsPoly (PolyBound.const 1) (.takeCoinsPoly wBound V))).eval x
          (false :: bitsOfFin (mTot - 1) u) =
        (WordProg.not V).eval x ((bitsOfFin (mTot - 1) u).take m) := fun u => by
      simp [WordProg.eval, PolyBound.eval_const, m]
    simp_rw [hdrop]
    have hcast :
        (Finset.univ.filter fun u : Fin (2 ^ (mTot - 1)) =>
          (WordProg.not V).eval x ((bitsOfFin (mTot - 1) u).take m) = true).card =
        (Finset.univ.filter fun u : Fin (2 ^ (m + d)) =>
          (WordProg.not V).eval x ((bitsOfFin (m + d) u).take m) = true).card := by
      revert hmd; generalize mTot - 1 = r; intro hr; subst hr; rfl
    rw [hcast]
    have hbij := card_filter_equiv (splitCoinEquiv m d)
      (fun u => (WordProg.not V).eval x ((bitsOfFin (m + d) u).take m) = true)
      (fun p => (WordProg.not V).eval x (bitsOfFin m p.1) = true)
      (fun u => by
        have hu : u = (splitCoinEquiv m d).symm (splitCoinEquiv m d u) := by simp
        conv_lhs => rw [hu, bitsOfFin_splitCoinEquiv_symm, List.take_left' (bitsOfFin_length m _)])
    rw [hbij]
    have hprod :
        (Finset.univ.filter fun p : Fin (2 ^ m) × Fin (2 ^ d) =>
          (WordProg.not V).eval x (bitsOfFin m p.1) = true) =
        (Finset.univ.filter fun w : Fin (2 ^ m) => (WordProg.not V).eval x (bitsOfFin m w) = true) ×ˢ
          (Finset.univ : Finset (Fin (2 ^ d))) := by
      ext p; simp
    rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    congr 1
    exact ProbProg.accCount_not (ProbProg.mk V wBound) x
  rw [ProbProg.half_lt_accProb_iff]
  change L x = true ↔ 2 ^ mTot < 2 * M.accCount x
  have hcnt : M.accCount x = 2 ^ d + (2 ^ m - (ProbProg.mk V wBound).accCount x) * 2 ^ d := by
    change (ProbProg.mk (.ite (.coinBit 0) (.coinAllFalse 1 wBound)
      (.not (.shiftCoinsPoly (PolyBound.const 1) (.takeCoinsPoly wBound V)))) cBound).accCount x = _
    rw [hite, htrue, hfalse]
  have hpow : 2 ^ mTot = 2 * (2 ^ m * 2 ^ d) := by
    have : mTot = (m + d) + 1 := by omega
    rw [this, Nat.pow_succ, Nat.pow_add, Nat.mul_comm]
  rw [hcnt, hpow]
  have hdpos : 0 < 2 ^ d := Nat.two_pow_pos d
  have hleV : (ProbProg.mk V wBound).accCount x ≤ 2 ^ m := (ProbProg.mk V wBound).accCount_le x
  have hVx := hV x
  simp only [complLang, Bool.not_eq_true'] at hVx
  constructor
  · intro hLt
    have hzeroV : (ProbProg.mk V wBound).accCount x = 0 := by
      unfold ProbProg.accCount ProbProg.coins
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro r _
      by_contra hacc
      have hLf : L x = false := hVx.mpr ⟨bitsOfFin m r, bitsOfFin_length m r, hacc⟩
      rw [hLt] at hLf; cases hLf
    rw [hzeroV, Nat.sub_zero]
    omega
  · intro hlt
    by_contra hne
    have hLf : L x = false := by cases h : L x <;> simp_all
    obtain ⟨w, hwlen, hacc⟩ := hVx.mp hLf
    have hposV : 1 ≤ (ProbProg.mk V wBound).accCount x := by
      unfold ProbProg.accCount ProbProg.coins
      rw [Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, Finset.card_pos]
      obtain ⟨rwFin, hbw⟩ := exists_fin_of_word w hwlen
      refine ⟨rwFin, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change V.eval x (bitsOfFin m rwFin) = true
      rw [hbw]; exact hacc
    have hsub : (2 ^ m - (ProbProg.mk V wBound).accCount x) + 1 ≤ 2 ^ m := by omega
    have hmul : ((2 ^ m - (ProbProg.mk V wBound).accCount x) + 1) * 2 ^ d ≤ 2 ^ m * 2 ^ d :=
      Nat.mul_le_mul_right (2 ^ d) hsub
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega

/-- `BPP ⊆ PP`: `3/4 > 1/2` on YES and `1/4 ≤ 1/2` on NO with the exact same `ProbProg`. -/
theorem gill77_bpp_subset_pp {L : Word → Bool} (hBPP : InBPP L) : InPP L := by
  rcases hBPP with ⟨M, hM⟩
  refine ⟨M, fun x => ⟨fun hLx => by linarith [(hM x).1 hLx], fun hgt => ?_⟩⟩
  by_contra hne
  have hLf : L x = false := by cases h : L x <;> simp_all
  linarith [(hM x).2 hLf]

/-- `PP ⊆ PSPACE`: exhaustive `O(m + S_p)`-space coin-sum counter `SpaceProg.countMaj` decides
every `PP` language in polynomial working space. -/
theorem gill77_pp_subset_pspace {L : Word → Bool} (hPP : InPP L) : InPSPACE L := by
  rcases hPP with ⟨M, hM⟩
  obtain ⟨c, k, hsteps⟩ := M.prog.poly_steps
  set rB := M.coinBound
  set K := max rB.deg ((rB.deg + 1) * k)
  set S : PolyBound := ⟨2 * rB.coeff + 1 + c * (rB.coeff + 1) ^ k, K⟩
  refine ⟨.countMaj M.coinBound M.prog, S, ?_, ?_⟩
  · intro x
    simp only [SpaceProg.eval]
    cases hLx : L x with
    | true =>
        rw [decide_eq_true_eq]
        exact (ProbProg.half_lt_accProb_iff M x).mp ((hM x).mp hLx)
    | false =>
        rw [decide_eq_false_iff_not]
        intro hgt
        have hLt := (hM x).mpr ((ProbProg.half_lt_accProb_iff M x).mpr hgt)
        rw [hLx] at hLt; cases hLt
  · intro x
    simp only [SpaceProg.workSpace]
    set m := rB.eval x.length
    have hpeak :
        ((Finset.univ : Finset (Fin (2 ^ m))).sup fun r => M.prog.space x (bitsOfFin m r)) ≤
          c * (rB.coeff + 1) ^ k * (x.length + 1) ^ ((rB.deg + 1) * k) := by
      apply Finset.sup_le
      intro r _
      have h1 := WordProg.space_le_steps M.prog x (bitsOfFin m r)
      have h2 := hsteps x (bitsOfFin m r)
      rw [bitsOfFin_length] at h2
      have h3 : (x.length + m + 1) ^ k ≤
          (rB.coeff + 1) ^ k * (x.length + 1) ^ ((rB.deg + 1) * k) := by
        have hbase : x.length + m + 1 ≤ (rB.coeff + 1) * (x.length + 1) ^ (rB.deg + 1) := by
          have hm1 : (x.length + 1) ^ rB.deg ≤ (x.length + 1) ^ (rB.deg + 1) :=
            Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
          have hx1 : x.length + 1 ≤ (x.length + 1) ^ (rB.deg + 1) := by
            have := Nat.pow_le_pow_right (n := x.length + 1) (by omega) (show 1 ≤ rB.deg + 1 by omega)
            simpa only [Nat.pow_one] using this
          have hm2 : m ≤ rB.coeff * (x.length + 1) ^ (rB.deg + 1) :=
            Nat.mul_le_mul_left _ hm1
          rw [Nat.add_mul, Nat.one_mul]; omega
        calc (x.length + m + 1) ^ k
            ≤ ((rB.coeff + 1) * (x.length + 1) ^ (rB.deg + 1)) ^ k := Nat.pow_le_pow_left hbase k
          _ = (rB.coeff + 1) ^ k * (x.length + 1) ^ ((rB.deg + 1) * k) := by
              rw [Nat.mul_pow, ← Nat.pow_mul]
      calc M.prog.space x (bitsOfFin m r)
          ≤ c * (x.length + m + 1) ^ k := le_trans h1 h2
        _ ≤ c * ((rB.coeff + 1) ^ k * (x.length + 1) ^ ((rB.deg + 1) * k)) :=
            Nat.mul_le_mul_left c h3
        _ = c * (rB.coeff + 1) ^ k * (x.length + 1) ^ ((rB.deg + 1) * k) := by ring
    have hp1 := Nat.pow_le_pow_right (n := x.length + 1) (by omega) (le_max_left rB.deg ((rB.deg + 1) * k))
    have hp2 := Nat.pow_le_pow_right (n := x.length + 1) (by omega) (le_max_right rB.deg ((rB.deg + 1) * k))
    have hp0 : 1 ≤ (x.length + 1) ^ K := Nat.one_le_pow _ _ (by omega)
    have hm_le : m ≤ rB.coeff * (x.length + 1) ^ K := Nat.mul_le_mul_left _ hp1
    have hpeak' := le_trans hpeak (Nat.mul_le_mul_left _ hp2)
    simp only [S, PolyBound.eval]
    nlinarith

/-- **Gill (1977) Upper Chain (`NP ∪ co-NP ∪ BPP ⊆ PP ⊆ PSPACE`):**
All three of `NP`, `co-NP`, and `BPP` lie inside `PP`, which in turn lies inside `PSPACE`. -/
theorem gill77_np_bpp_subset_pp_subset_pspace (L : Word → Bool) :
    (InNP L → InPP L) ∧
    (InCoNP L → InPP L) ∧
    (InBPP L → InPP L) ∧
    (InPP L → InPSPACE L) :=
  ⟨gill77_np_subset_pp, gill77_conp_subset_pp, gill77_bpp_subset_pp, gill77_pp_subset_pspace⟩

/-- **Unified Gill (1977) Seven-Class Probabilistic Complexity Lattice:**
Combines `ZPP = RP ∩ co-RP`, the lower inclusion chain `P ⊆ ZPP ⊆ RP ⊆ NP ∩ BPP` and
`ZPP ⊆ co-RP ⊆ co-NP ∩ BPP`, the upper chain `NP ∪ co-NP ∪ BPP ⊆ PP ⊆ PSPACE`, and
pure-`ℚ` threshold invariance for `RP`, `co-RP`, and `BPP`. -/
theorem gill77_probabilistic_class_lattice (L : Word → Bool) :
    (InZPP L ↔ InRP L ∧ InCoRP L) ∧
    (InP L → InZPP L) ∧
    (InRP L → InNP L ∧ InBPP L) ∧
    (InCoRP L → InCoNP L ∧ InBPP L) ∧
    (InNP L → InPP L) ∧
    (InCoNP L → InPP L) ∧
    (InBPP L → InPP L) ∧
    (InPP L → InPSPACE L) ∧
    (∀ α β : ℚ, 0 < α → α < 1 → 0 < β → β < 1 → (InRPWith α L ↔ InRPWith β L)) ∧
    (∀ α β : ℚ, (1 / 2 : ℚ) < α → α < 1 → (1 / 2 : ℚ) < β → β < 1 →
      (InBPPWith α L ↔ InBPPWith β L)) :=
  ⟨gill77_zpp_eq_rp_inter_corp L,
   gill77_p_subset_zpp,
   fun h => ⟨gill77_rp_subset_np h, gill77_rp_subset_bpp h⟩,
   fun h => ⟨gill77_rp_subset_np h, gill77_corp_subset_bpp h⟩,
   gill77_np_subset_pp,
   gill77_conp_subset_pp,
   gill77_bpp_subset_pp,
   gill77_pp_subset_pspace,
   fun _ _ hα0 hα1 hβ0 hβ1 => rp_threshold_invariance hα0 hα1 hβ0 hβ1,
   fun _ _ hα0 hα1 hβ0 hβ1 => bpp_threshold_invariance hα0 hα1 hβ0 hβ1⟩

end PNP.Gill77ProbMachineAndClassesCore

