/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.Sch89OracleMachineAndClassesCore

/-!
# Generalized `BP` Amplification, Idempotence, and All-Level Shift-Covering (Schöning 1989 Core)

Building on `PNP.Sch89OracleMachineAndClassesCore`, this module proves the operator calculus of
Uwe Schöning, *"Probabilistic complexity classes and lowness"*, *Journal of Computer and System
Sciences* **39**(1):84–100, 1989 (`doi:10.1016/0022-0000(89)90020-2`; preliminary version in
*SCT '87*, pp. 2–8, 1987, `doi:10.1109/psct.1987.10319246`):

1. **Section 4 — Pure-`ℚ` Exponential Error Amplification & `BP`-Idempotence:**
   - Pure-`ℕ` weighted exponential-moment tail bound (`majority_amp_tail_bound`) yielding pure-`ℚ`
     exponential amplification from any rational error `ε < 1/2` (`sch89_bp_error_amplification`)
     and any polynomial gap `1/2 - 1 / (2 * G(|x|))` (`sch89_bp_polygap_amplification`) down to
     `≤ 2^{-q(|x|)}` for any class closed under odd polynomial majority repetition;
   - Concrete closure proofs for `P`, `NP`, `co-NP`, `Σ_k^P`, and `Π_k^P` (for every `k : ℕ` and
     every oracle `O`) via finite-conjunction prenexing (`forall_range_evalAltList_iff`);
   - `BP · (BP · 𝒞) = BP · 𝒞` (`sch89_bp_idempotent`), `𝒞 ⊆ BP · 𝒞`, `BP · P = BPP`, and
     `BP · NP = AM`.
2. **Section 5 — All-Level Generalized Sipser–Lautemann–Babai Shift-Covering:**
   - For every level `k ≥ 1`: `BP · Σ_k^{P, O} ⊆ Π_{k+1}^{P, O}` (`sch89_bp_sigma_in_pi_next`)
     and `BP · Π_k^{P, O} ⊆ Σ_{k+1}^{P, O}` (`sch89_bp_pi_in_sigma_next`), uniformly subsuming
     `BPP^O ⊆ Σ_2^{P, O} ∩ Π_2^{P, O}` (`sch89_bpp_in_sigma2_inter_pi2`) and
     `AM^O ⊆ Π_2^{P, O}` (`sch89_am_in_pi2`).
-/

set_option autoImplicit false

namespace PNP.Sch89

private theorem poly_mono_deg {n c d₁ d₂ : Nat} (hd : d₁ ≤ d₂) :
    c * (n + 1) ^ d₁ ≤ c * (n + 1) ^ d₂ :=
  Nat.mul_le_mul_left c (Nat.pow_le_pow_right (Nat.succ_pos n) hd)

/-! ## Section 4: Pure-`ℚ` Exponential Error Amplification and `BP`-Idempotence -/

/-- Counts how many of the `S` contiguous `R`-bit blocks in `r` satisfy predicate `P`. -/
def blockCount (P : Word → Bool) (R S : Nat) (r : Word) : Nat :=
  (List.range S).countP fun j => P (sliceBlock r R j)

/-- Decomposition of `blockCount` when prepending an exact `R`-bit block `u`. -/
theorem blockCount_append (P : Word → Bool) (R S : Nat) {u : Word} (v : Word) (hu : u.length = R) :
    blockCount P R (S + 1) (u ++ v) = (if P u then 1 else 0) + blockCount P R S v := by
  unfold blockCount sliceBlock
  rw [List.range_succ_eq_map, List.countP_cons, List.countP_map]
  have h0 : ((u ++ v).drop (0 * R)).take R = u := by
    simp only [Nat.zero_mul, List.drop_zero]
    rw [List.take_append_of_le_length (by omega), ← hu, List.take_length]
  have htail :
      ((List.range S).countP ((fun j => P (((u ++ v).drop (j * R)).take R)) ∘ Nat.succ)) =
        (List.range S).countP fun j => P ((v.drop (j * R)).take R) := by
    refine List.countP_congr fun j _ => ?_
    simp only [Function.comp, Nat.succ_mul]
    rw [Nat.add_comm, List.drop_append]
    have hle : u.length ≤ R + j * R := by omega
    rw [List.drop_eq_nil_of_le hle, List.nil_append, hu, Nat.add_sub_cancel_left]
  rw [h0, htail]
  cases P u <;> simp [Nat.add_comm]

/-- Complementary block counts sum to the total number of blocks `S`. -/
theorem blockCount_add_not (P : Word → Bool) (R S : Nat) (r : Word) :
    blockCount P R S r + blockCount (fun u => !P u) R S r = S := by
  unfold blockCount
  have hgen : ∀ l : List Nat,
      l.countP (fun j => P (sliceBlock r R j)) +
        l.countP (fun j => !P (sliceBlock r R j)) = l.length := by
    intro l; induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.countP_cons, List.length_cons]
      cases P (sliceBlock r R a) <;> simp <;> omega
  simpa using hgen (List.range S)

/-- Every `blockCount P R S r` is bounded above by `S`. -/
theorem blockCount_le (P : Word → Bool) (R S : Nat) (r : Word) : blockCount P R S r ≤ S := by
  have h := blockCount_add_not P R S r; omega

private theorem list_sum_map_mul_const {α : Type} (f : α → Nat) (c : Nat) (l : List α) :
    (l.map fun x => f x * c).sum = (l.map f).sum * c := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, ih, Nat.add_mul]

private theorem list_sum_flatMap {α β : Type} (f : α → List β) (g : β → Nat) (l : List α) :
    ((l.flatMap f).map g).sum = (l.map fun x => ((f x).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih]

private theorem list_sum_weighted_ite (P : Word → Bool) (G : Nat) (l : List Word) :
    (l.map fun u => if P u then G + 1 else G).sum = G * l.length + (l.filter P).length := by
  induction l with
  | nil => simp
  | cons u us ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, List.filter_cons, ih]
    cases P u <;> simp only [↓reduceIte, Bool.false_eq_true, List.length_cons] <;> ring

/-- Exact pure-`ℕ` weighted exponential-moment identity over `S` independent `R`-bit blocks:
`∑_r (G + 1)^{bc(r)} * G^{S - bc(r)} = (G * 2^R + |{u : P u}|)^S`. -/
theorem sum_weighted_blockCount (P : Word → Bool) (G R S : Nat) :
    ((wordsOfLen (S * R)).map fun r =>
        (G + 1) ^ blockCount P R S r * G ^ (S - blockCount P R S r)).sum =
      (G * 2 ^ R + ((wordsOfLen R).filter P).length) ^ S := by
  induction S with
  | zero => simp [wordsOfLen, blockCount]
  | succ S ih =>
    have hmul : (S + 1) * R = R + S * R := by rw [Nat.succ_mul, Nat.add_comm]
    rw [hmul, wordsOfLen_add_eq_flatMap, list_sum_flatMap]
    have hinner : ∀ u ∈ wordsOfLen R,
        (((wordsOfLen (S * R)).map (u ++ ·)).map fun r =>
            (G + 1) ^ blockCount P R (S + 1) r * G ^ (S + 1 - blockCount P R (S + 1) r)).sum =
          (if P u then G + 1 else G) *
            (G * 2 ^ R + ((wordsOfLen R).filter P).length) ^ S := by
      intro u hu
      have hulen : u.length = R := (mem_wordsOfLen_iff R u).mp hu
      rw [List.map_map]
      have hcongr :
          ((wordsOfLen (S * R)).map
              ((fun r => (G + 1) ^ blockCount P R (S + 1) r *
                G ^ (S + 1 - blockCount P R (S + 1) r)) ∘ (u ++ ·))) =
          ((wordsOfLen (S * R)).map fun v =>
            ((G + 1) ^ blockCount P R S v * G ^ (S - blockCount P R S v)) *
              (if P u then G + 1 else G)) := by
        apply List.map_congr_left
        intro v _
        simp only [Function.comp, blockCount_append P R S v hulen]
        have hle := blockCount_le P R S v
        cases P u with
        | true =>
          simp only [↓reduceIte]
          have hsub : S + 1 - (1 + blockCount P R S v) = S - blockCount P R S v := by omega
          rw [hsub, Nat.add_comm 1, Nat.pow_succ]
          ring
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
          have hsub : S + 1 - blockCount P R S v = (S - blockCount P R S v) + 1 := by omega
          rw [hsub, Nat.pow_succ]
          ring
      rw [hcongr, list_sum_map_mul_const, ih, Nat.mul_comm]
    have hmap : ((wordsOfLen R).map fun u =>
        (((wordsOfLen (S * R)).map (u ++ ·)).map fun r =>
            (G + 1) ^ blockCount P R (S + 1) r *
              G ^ (S + 1 - blockCount P R (S + 1) r)).sum) =
        ((wordsOfLen R).map fun u =>
          (if P u then G + 1 else G) *
            (G * 2 ^ R + ((wordsOfLen R).filter P).length) ^ S) :=
      List.map_congr_left hinner
    rw [hmap, list_sum_map_mul_const, list_sum_weighted_ite, wordsOfLen_length, Nat.pow_succ,
      Nat.mul_comm]

private theorem list_filter_mul_le_sum {α : Type} (f : α → Nat) (p : α → Bool) (W : Nat) :
    ∀ (l : List α), (∀ x ∈ l, p x = true → W ≤ f x) → (l.filter p).length * W ≤ (l.map f).sum
  | [], _ => by simp
  | a :: t, h => by
    have ht := list_filter_mul_le_sum f p W t (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    cases hp : p a with
    | false => exact ht.trans (Nat.le_add_left _ _)
    | true =>
      have ha := h a (List.mem_cons_self ..) hp
      simp only [↓reduceIte, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

private theorem bernoulli_two_le_nat (a : Nat) (ha : 1 ≤ a) : 2 * a ^ a ≤ (a + 1) ^ a := by
  have hgen : ∀ k : Nat, (a + k) * a ^ k ≤ (a + 1) ^ k * a := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc (a + (k + 1)) * a ^ (k + 1)
          = (a ^ 2 + (k + 1) * a) * a ^ k := by rw [Nat.pow_succ]; ring
        _ ≤ (a ^ 2 + (k + 1) * a + k) * a ^ k :=
            Nat.mul_le_mul_right _ (Nat.le_add_right _ k)
        _ = (a + 1) * ((a + k) * a ^ k) := by ring
        _ ≤ (a + 1) * ((a + 1) ^ k * a) := Nat.mul_le_mul_left _ ih
        _ = (a + 1) ^ (k + 1) * a := by rw [Nat.pow_succ]; ring
  have h := hgen a
  have h2 : 2 * a ^ a * a ≤ (a + 1) ^ a * a := by
    calc 2 * a ^ a * a = (a + a) * a ^ a := by ring
      _ ≤ (a + 1) ^ a * a := h
  exact Nat.le_of_mul_le_mul_right h2 (by omega)

/-- **Pure-`ℕ` Generalized Majority Amplification Tail Bound (`majority_amp_tail_bound`):**
Whenever an error event `E` on `R`-bit strings has bias gap at least `1 / (2 * G)` (`G ≥ 1`),
i.e., `2 * G * |{u : E u}| ≤ (G - 1) * 2 ^ R`, taking `S = 4 * G ^ 2 * T + 1` independent `R`-bit
blocks drives the majority-error probability down to at most `2^{-T}`:
`2 ^ T * |{r : 2 * G ^ 2 * T + 1 ≤ blockCount E R S r}| ≤ 2 ^ (S * R)`. -/
theorem majority_amp_tail_bound (E : Word → Bool) {G : Nat} (hG : 1 ≤ G) (R T : Nat)
    (hbias : 2 * G * ((wordsOfLen R).filter E).length ≤ (G - 1) * 2 ^ R) :
    let m := 2 * G ^ 2 * T
    let S := 2 * m + 1
    2 ^ T * ((wordsOfLen (S * R)).filter fun r =>
        decide (m + 1 ≤ blockCount E R S r)).length ≤ 2 ^ (S * R) := by
  intro m S
  set k := ((wordsOfLen R).filter E).length
  set N := 2 ^ R
  have hmarkov :
      ((wordsOfLen (S * R)).filter fun r => decide (m + 1 ≤ blockCount E R S r)).length *
        ((G + 1) ^ (m + 1) * G ^ m) ≤ (G * N + k) ^ S := by
    rw [← sum_weighted_blockCount E G R S]
    apply list_filter_mul_le_sum
    intro r _ hr
    have hbc : m + 1 ≤ blockCount E R S r := of_decide_eq_true hr
    have hle : blockCount E R S r ≤ S := blockCount_le E R S r
    set d := blockCount E R S r - (m + 1)
    have hbc_eq : blockCount E R S r = (m + 1) + d := by omega
    have hsub_eq : S - blockCount E R S r = m - d := by omega
    have hd_le : d ≤ m := by omega
    have hm_eq : m = (m - d) + d := by omega
    rw [hsub_eq, hbc_eq]
    calc (G + 1) ^ (m + 1) * G ^ m
        = (G + 1) ^ (m + 1) * G ^ ((m - d) + d) := by rw [← hm_eq]
      _ = (G + 1) ^ (m + 1) * G ^ d * G ^ (m - d) := by rw [Nat.pow_add]; ring
      _ ≤ (G + 1) ^ (m + 1) * (G + 1) ^ d * G ^ (m - d) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ G) d))
      _ = (G + 1) ^ (m + 1 + d) * G ^ (m - d) := by rw [Nat.pow_add (G + 1) (m + 1) d]
  -- Core algebraic contraction for `U = (2 G^2 + G - 1)^2` and `V = 4 G^3 (G + 1)`.
  set a := 2 * G ^ 2
  have ha1 : 1 ≤ a := by
    have : 1 ≤ G ^ 2 := Nat.one_le_pow 2 G (by omega)
    omega
  set U := (2 * G ^ 2 + G - 1) ^ 2
  set V := 4 * G ^ 3 * (G + 1)
  have hUV_gap : (a + 1) * U ≤ a * V := by
    have hG1 : 1 ≤ 2 * G ^ 2 + G := by
      have : 1 ≤ G ^ 2 := Nat.one_le_pow 2 G (by omega)
      omega
    dsimp only [a, U, V]
    zify [hG1]
    have hGpos : (1 : Int) ≤ (G : Int) := by exact_mod_cast hG
    have hdiff :
        (2 * (G : Int) ^ 2) * (4 * (G : Int) ^ 3 * ((G : Int) + 1)) -
          (2 * (G : Int) ^ 2 + 1) * (2 * (G : Int) ^ 2 + (G : Int) - 1) ^ 2 =
        2 * (G : Int) ^ 4 + (G : Int) ^ 2 + 2 * (G : Int) - 1 := by ring
    have hG4 : (1 : Int) ≤ (G : Int) ^ 4 := by
      have : 1 ≤ G ^ 4 := Nat.one_le_pow 4 G (by omega)
      exact_mod_cast this
    have hG2 : (0 : Int) ≤ (G : Int) ^ 2 := by positivity
    linarith
  have hpow_step : 2 * U ^ a ≤ V ^ a := by
    have h1 : (a + 1) ^ a * U ^ a ≤ a ^ a * V ^ a := by
      rw [← Nat.mul_pow, ← Nat.mul_pow]
      exact Nat.pow_le_pow_left hUV_gap a
    have h2 : 2 * a ^ a * U ^ a ≤ a ^ a * V ^ a :=
      (Nat.mul_le_mul_right (U ^ a) (bernoulli_two_le_nat a ha1)).trans h1
    have h3 : (2 * U ^ a) * a ^ a ≤ V ^ a * a ^ a := by
      calc (2 * U ^ a) * a ^ a = 2 * a ^ a * U ^ a := by ring
        _ ≤ a ^ a * V ^ a := h2
        _ = V ^ a * a ^ a := by ring
    exact Nat.le_of_mul_le_mul_right h3 (Nat.pow_pos (by omega))
  have hpow_T : 2 ^ T * U ^ m ≤ V ^ m := by
    have hm_eq : m = a * T := rfl
    calc 2 ^ T * U ^ m = 2 ^ T * (U ^ a) ^ T := by rw [hm_eq, Nat.pow_mul U a T]
      _ = (2 * U ^ a) ^ T := (Nat.mul_pow 2 (U ^ a) T).symm
      _ ≤ (V ^ a) ^ T := Nat.pow_le_pow_left hpow_step T
      _ = V ^ m := by rw [hm_eq, Nat.pow_mul V a T]
  have hsingle : 2 * G * (G * N + k) ≤ (2 * G ^ 2 + G - 1) * N := by
    have hG1 : 1 ≤ G := hG
    have h2 : 2 * G * (G * N + k) = 2 * G ^ 2 * N + 2 * G * k := by ring
    have h3 : (2 * G ^ 2 + G - 1) * N = 2 * G ^ 2 * N + (G - 1) * N := by
      zify [hG1, show 1 ≤ 2 * G ^ 2 + G by
        have : 1 ≤ G ^ 2 := Nat.one_le_pow 2 G (by omega); omega]
      ring
    rw [h2, h3]; omega
  have hsingle_top : 2 * G * (G * N + k) ≤ 2 * G * (G + 1) * N := by
    have h1 : 2 * G ^ 2 + G - 1 ≤ 2 * G * (G + 1) := by
      have : 2 * G * (G + 1) = 2 * G ^ 2 + 2 * G := by ring
      omega
    exact hsingle.trans (Nat.mul_le_mul_right N h1)
  have hpair : (2 * G) ^ 2 * (G * N + k) ^ 2 ≤ U * N ^ 2 := by
    calc (2 * G) ^ 2 * (G * N + k) ^ 2 = (2 * G * (G * N + k)) ^ 2 := by ring
      _ ≤ ((2 * G ^ 2 + G - 1) * N) ^ 2 := Nat.pow_le_pow_left hsingle 2
      _ = U * N ^ 2 := by dsimp only [U]; ring
  set Cfac := (2 * G) ^ S * ((G + 1) ^ (m + 1) * G ^ m)
  have hCfac_pos : 0 < Cfac := by
    dsimp only [Cfac]
    exact Nat.mul_pos (Nat.pow_pos (by omega))
      (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega)))
  have hCfac_eq : Cfac = 2 * G * (G + 1) * V ^ m := by
    dsimp only [Cfac, S, V]
    have h2G : (2 * G) ^ (2 * m + 1) = 2 * G * ((2 * G) ^ 2) ^ m := by
      rw [Nat.pow_succ, Nat.pow_mul (2 * G) 2 m]; ring
    have hV : V ^ m = ((2 * G) ^ 2) ^ m * (G + 1) ^ m * G ^ m := by
      dsimp only [V]
      calc (4 * G ^ 3 * (G + 1)) ^ m = ((2 * G) ^ 2 * (G + 1) * G) ^ m := by congr 1; ring
        _ = ((2 * G) ^ 2) ^ m * (G + 1) ^ m * G ^ m := by rw [Nat.mul_pow, Nat.mul_pow]
    rw [h2G, hV, Nat.pow_succ]; ring
  have hmain :
      2 ^ T * ((wordsOfLen (S * R)).filter fun r => decide (m + 1 ≤ blockCount E R S r)).length *
        Cfac ≤ 2 ^ (S * R) * Cfac := by
    have h2SR : 2 ^ (S * R) = N ^ S := by dsimp only [N]; rw [Nat.mul_comm, Nat.pow_mul]
    rw [h2SR]
    calc 2 ^ T * ((wordsOfLen (S * R)).filter fun r => decide (m + 1 ≤ blockCount E R S r)).length *
          Cfac
        = 2 ^ T * (2 * G) ^ S *
            (((wordsOfLen (S * R)).filter fun r => decide (m + 1 ≤ blockCount E R S r)).length *
              ((G + 1) ^ (m + 1) * G ^ m)) := by dsimp only [Cfac]; ring
      _ ≤ 2 ^ T * (2 * G) ^ S * (G * N + k) ^ S := Nat.mul_le_mul_left _ hmarkov
      _ = 2 ^ T * (2 * G * (G * N + k)) * ((2 * G) ^ 2 * (G * N + k) ^ 2) ^ m := by
          have h1 : (2 * G) ^ S = 2 * G * ((2 * G) ^ 2) ^ m := by
            dsimp only [S]; rw [Nat.pow_succ, ← Nat.pow_mul]; ring
          have h2 : (G * N + k) ^ S = (G * N + k) * ((G * N + k) ^ 2) ^ m := by
            dsimp only [S]; rw [Nat.pow_succ, ← Nat.pow_mul]; ring
          rw [h1, h2, Nat.mul_pow ((2 * G) ^ 2) ((G * N + k) ^ 2) m]; ring
      _ ≤ 2 ^ T * (2 * G * (G + 1) * N) * (U * N ^ 2) ^ m :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hsingle_top) (Nat.pow_le_pow_left hpair m)
      _ = 2 * G * (G + 1) * (2 ^ T * U ^ m) * (N * (N ^ 2) ^ m) := by rw [Nat.mul_pow]; ring
      _ ≤ 2 * G * (G + 1) * V ^ m * (N * (N ^ 2) ^ m) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow_T)
      _ = N ^ S * Cfac := by
          have hN : N ^ S = N * (N ^ 2) ^ m := by
            dsimp only [S]; rw [Nat.pow_succ, ← Nat.pow_mul]; ring
          rw [hCfac_eq, hN]; ring
  exact Nat.le_of_mul_le_mul_right hmain hCfac_pos

/-- Odd-repetition majority language over `2 * H + 1` contiguous `R`-bit blocks of `r`. -/
def polyMajLang (B : Word → Bool) (cR dR cH dH : Nat) (y : Word) : Bool :=
  let x := fstWord y
  let r := sndWord y
  let R := cR * (x.length + 1) ^ dR
  let H := cH * (x.length + 1) ^ dH
  decide (H + 1 ≤ (List.range (2 * H + 1)).countP fun j => B (pairWord x (sliceBlock r R j)))

/-- Self-duality of odd-repetition majority: `!(polyMajLang B) = polyMajLang (!B)`. -/
theorem polyMajLang_compl (B : Word → Bool) (cR dR cH dH : Nat) (y : Word) :
    (!polyMajLang B cR dR cH dH y) = polyMajLang (fun z => !B z) cR dR cH dH y := by
  unfold polyMajLang
  dsimp only
  set x := fstWord y
  set r := sndWord y
  set R := cR * (x.length + 1) ^ dR
  set H := cH * (x.length + 1) ^ dH
  have hsum := blockCount_add_not (fun u => B (pairWord x u)) R (2 * H + 1) r
  unfold blockCount at hsum
  dsimp only at hsum
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  omega

/-- Exact error-count reduction of `polyMajLang` to `blockCount` of the single-block error event. -/
theorem errCount_polyMajLang (B L : Word → Bool) (cR dR cH dH : Nat) (x : Word) :
    let R := cR * (x.length + 1) ^ dR
    let H := cH * (x.length + 1) ^ dH
    errCount (polyMajLang B cR dR cH dH) L ((2 * H + 1) * R) x =
      ((wordsOfLen ((2 * H + 1) * R)).filter fun r =>
        decide (H + 1 ≤ blockCount (fun u => B (pairWord x u) != L x) R (2 * H + 1) r)).length := by
  intro R H
  unfold errCount
  congr 1
  apply List.filter_congr
  intro r _
  simp only [polyMajLang, fstWord_pairWord, sndWord_pairWord]
  have hsum := blockCount_add_not (fun u => B (pairWord x u)) R (2 * H + 1) r
  unfold blockCount at hsum ⊢
  dsimp only [R, H] at hsum ⊢
  cases hLx : L x with
  | false =>
    have hfn : (fun j => (B (pairWord x (sliceBlock r (cR * (x.length + 1) ^ dR) j)) != false)) =
        (fun j => B (pairWord x (sliceBlock r (cR * (x.length + 1) ^ dR) j))) := by
      funext j; cases B (pairWord x (sliceBlock r (cR * (x.length + 1) ^ dR) j)) <;> rfl
    rw [hfn]; simp
  | true =>
    have hfn : (fun j => (B (pairWord x (sliceBlock r (cR * (x.length + 1) ^ dR) j)) != true)) =
        (fun j => !B (pairWord x (sliceBlock r (cR * (x.length + 1) ^ dR) j))) := by
      funext j; cases B (pairWord x (sliceBlock r (cR * (x.length + 1) ^ dR) j)) <;> rfl
    rw [hfn]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.bne_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
    omega

/-- Closure of a complexity class under odd polynomial-time majority repetition. -/
def ClosedUnderPolyMaj (C : (Word → Bool) → Prop) : Prop :=
  ∀ (B : Word → Bool) (cR dR cH dH : Nat), C B → C (polyMajLang B cR dR cH dH)

/-- Closure of a complexity class under oracle-free polynomial-time word preimage. -/
def ClosedUnderPolyPreimage (C : (Word → Bool) → Prop) : Prop :=
  ∀ (B : Word → Bool) (f : WordProg), C B → C (fun y => B (evalW emptyOracle f.prog y))

/-- **Polynomial-Gap `BP` Amplification (`sch89_bp_polygap_amplification`):**
Even when the error threshold is `1/2 - 1 / (2 * G(|x|))` for an arbitrary polynomial
`G(n) = cG * (n + 1) ^ dG + 1`, odd majority repetition drives the error to `≤ 2^{-q(|x|)}`. -/
theorem sch89_bp_polygap_amplification {C : (Word → Bool) → Prop} (hMaj : ClosedUnderPolyMaj C)
    {L B : Word → Bool} {cR dR cG dG : Nat} (hB : C B)
    (hgap : ∀ x : Word,
      let G := cG * (x.length + 1) ^ dG + 1
      errFrac B L (cR * (x.length + 1) ^ dR) x ≤ (1 / 2 : ℚ) - (1 : ℚ) / ((2 * G : Nat) : ℚ))
    (cQ dQ : Nat) :
    ∃ (B' : Word → Bool) (c' d' : Nat), C B' ∧
      ∀ x : Word,
        errFrac B' L (c' * (x.length + 1) ^ d') x ≤
          (1 : ℚ) / ((2 ^ (cQ * (x.length + 1) ^ dQ) : Nat) : ℚ) := by
  set cH := 2 * (cG + 1) ^ 2 * cQ
  set dH := 2 * dG + dQ
  set Bmaj := polyMajLang B cR dR cH dH
  have hBmaj : C Bmaj := hMaj B cR dR cH dH hB
  set c' := (2 * cH + 1) * cR
  set d' := dH + dR
  refine ⟨Bmaj, c', d', hBmaj, fun x => ?_⟩
  set R := cR * (x.length + 1) ^ dR
  set G := cG * (x.length + 1) ^ dG + 1
  set T := cQ * (x.length + 1) ^ dQ
  set H := cH * (x.length + 1) ^ dH
  set Ruse := (2 * H + 1) * R
  set Rtot := c' * (x.length + 1) ^ d'
  have hG1 : 1 ≤ G := Nat.succ_le_succ (Nat.zero_le _)
  have hG_le : G ≤ (cG + 1) * (x.length + 1) ^ dG := by
    have h1 : 1 ≤ (x.length + 1) ^ dG := Nat.one_le_pow _ _ (Nat.succ_pos _)
    dsimp only [G]; nlinarith
  set Geff := (cG + 1) * (x.length + 1) ^ dG
  have hGeff1 : 1 ≤ Geff := Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (Nat.succ_pos _))
  have hH_eq : H = 2 * Geff ^ 2 * T := by
    dsimp only [H, cH, dH, Geff, T]
    rw [Nat.pow_add, Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm dG 2]; ring
  have hbias : 2 * Geff * errCount B L R x ≤ (Geff - 1) * 2 ^ R := by
    have hx := hgap x
    dsimp only at hx
    have h2G_ne : ((2 * G : Nat) : ℚ) ≠ 0 := by positivity
    have hrhs : (1 / 2 : ℚ) - (1 : ℚ) / ((2 * G : Nat) : ℚ) =
        ((G - 1 : Nat) : ℚ) / ((2 * G : Nat) : ℚ) := by
      have hG_cast : ((G - 1 : Nat) : ℚ) = (G : ℚ) - 1 := by
        rw [Nat.cast_sub hG1]; simp
      rw [hG_cast, eq_div_iff h2G_ne]
      push_cast
      have hG_ne : (G : ℚ) ≠ 0 := by positivity
      have hcancel : (1 : ℚ) / (2 * (G : ℚ)) * (2 * (G : ℚ)) = 1 :=
        div_mul_cancel₀ 1 (mul_ne_zero (by norm_num) hG_ne)
      rw [sub_mul, hcancel]; ring
    rw [hrhs] at hx
    have hnat : 2 * G * errCount B L R x ≤ (G - 1) * 2 ^ R :=
      (errFrac_le_div_iff B L R x (a := G - 1) (b := 2 * G) (by omega)).mp hx
    have hmono : (G - 1) * Geff ≤ (Geff - 1) * G := by zify [hG1, hGeff1]; nlinarith
    have hstep : 2 * G * Geff * errCount B L R x ≤ G * (Geff - 1) * 2 ^ R := by
      calc 2 * G * Geff * errCount B L R x = Geff * (2 * G * errCount B L R x) := by ring
        _ ≤ Geff * ((G - 1) * 2 ^ R) := Nat.mul_le_mul_left Geff hnat
        _ = ((G - 1) * Geff) * 2 ^ R := by ring
        _ ≤ ((Geff - 1) * G) * 2 ^ R := Nat.mul_le_mul_right _ hmono
        _ = G * (Geff - 1) * 2 ^ R := by ring
    exact Nat.le_of_mul_le_mul_left (by
      calc G * (2 * Geff * errCount B L R x) = 2 * G * Geff * errCount B L R x := by ring
        _ ≤ G * (Geff - 1) * 2 ^ R := hstep
        _ = G * ((Geff - 1) * 2 ^ R) := by ring) (by omega)
  have hRle : Ruse ≤ Rtot := by
    have h1 : 1 ≤ (x.length + 1) ^ dH := Nat.one_le_pow _ _ (Nat.succ_pos _)
    dsimp only [Ruse, Rtot, c', d', H, R]
    have hstep : 2 * (cH * (x.length + 1) ^ dH) + 1 ≤ (2 * cH + 1) * (x.length + 1) ^ dH := by
      have : (2 * cH + 1) * (x.length + 1) ^ dH =
          2 * (cH * (x.length + 1) ^ dH) + (x.length + 1) ^ dH := by ring
      omega
    calc (2 * (cH * (x.length + 1) ^ dH) + 1) * (cR * (x.length + 1) ^ dR)
        ≤ ((2 * cH + 1) * (x.length + 1) ^ dH) * (cR * (x.length + 1) ^ dR) :=
          Nat.mul_le_mul_right _ hstep
      _ = (2 * cH + 1) * cR * (x.length + 1) ^ (dH + dR) := by
          rw [Nat.pow_add (x.length + 1) dH dR]; ring
  have hdep : ∀ r : Word, Bmaj (pairWord x r) = Bmaj (pairWord x (r.take Ruse)) := by
    intro r
    simp only [Bmaj, polyMajLang, fstWord_pairWord, sndWord_pairWord]
    congr 1; congr 1
    apply List.countP_congr
    intro j hj
    have hj' : j < 2 * H + 1 := List.mem_range.mp hj
    have hjb : (j + 1) * R ≤ Ruse := by dsimp only [Ruse]; exact Nat.mul_le_mul_right R (by omega)
    have hslice : sliceBlock (r.take Ruse) R j = sliceBlock r R j := by
      unfold sliceBlock
      rw [List.drop_take, List.take_take, Nat.min_eq_left (by rw [Nat.succ_mul] at hjb; omega)]
    rw [hslice]
  have hpad_cnt : errCount Bmaj L Rtot x = errCount Bmaj L Ruse x * 2 ^ (Rtot - Ruse) := by
    have hsplit : Rtot = Ruse + (Rtot - Ruse) := (Nat.add_sub_of_le hRle).symm
    conv_lhs => rw [hsplit]
    unfold errCount
    have hfilt : ((wordsOfLen (Ruse + (Rtot - Ruse))).filter fun r => Bmaj (pairWord x r) != L x) =
        ((wordsOfLen (Ruse + (Rtot - Ruse))).filter fun r =>
          Bmaj (pairWord x (r.take Ruse)) != L x) := by
      apply List.filter_congr; intro r _; rw [hdep r]
    rw [hfilt, filter_wordsOfLen_take_add (fun u => Bmaj (pairWord x u) != L x) Ruse (Rtot - Ruse)]
  have htail := majority_amp_tail_bound (fun u => B (pairWord x u) != L x) hGeff1 R T hbias
  have herr_use : 2 ^ T * errCount Bmaj L Ruse x ≤ 2 ^ Ruse := by
    rw [errCount_polyMajLang B L cR dR cH dH x]
    simpa only [← hH_eq] using htail
  have herr_tot : 2 ^ T * errCount Bmaj L Rtot x ≤ 2 ^ Rtot := by
    rw [hpad_cnt]
    calc 2 ^ T * (errCount Bmaj L Ruse x * 2 ^ (Rtot - Ruse))
        = (2 ^ T * errCount Bmaj L Ruse x) * 2 ^ (Rtot - Ruse) := by ring
      _ ≤ 2 ^ Ruse * 2 ^ (Rtot - Ruse) := Nat.mul_le_mul_right _ herr_use
      _ = 2 ^ Rtot := by rw [← Nat.pow_add, Nat.add_sub_of_le hRle]
  have hrat := (errFrac_le_div_iff Bmaj L Rtot x (a := 1) (b := 2 ^ T) (Nat.pow_pos (by decide))).mpr
    (by simpa [Nat.one_mul] using herr_tot)
  simpa using hrat

/-- **Pure-`ℚ` Exponential Error Amplification (`sch89_bp_error_amplification`):**
For any class `𝒞` closed under `polyMajLang`, any rational error threshold `ε < 1/2`, and any
target exponent polynomial `q(n) = cQ * (n + 1) ^ dQ`, every `L ∈ BP_ε · 𝒞` admits a base language
`B' ∈ 𝒞` and random-bit polynomial `R'(n)` with rational error `errFrac B' L (R' |x|) x ≤ 2^{-q(|x|)}`. -/
theorem sch89_bp_error_amplification {C : (Word → Bool) → Prop} (hMaj : ClosedUnderPolyMaj C)
    {ε : ℚ} (hε : ε < 1 / 2) {L : Word → Bool} (hL : InBPGap ε C L) (cQ dQ : Nat) :
    ∃ (B' : Word → Bool) (c' d' : Nat), C B' ∧
      ∀ x : Word,
        errFrac B' L (c' * (x.length + 1) ^ d') x ≤
          (1 : ℚ) / ((2 ^ (cQ * (x.length + 1) ^ dQ) : Nat) : ℚ) := by
  rcases hL with ⟨B, cR, dR, hB, herr⟩
  set G : Nat := ε.den
  have hGpos : 0 < G := ε.den_pos
  have hε_le : ε ≤ (1 / 2 : ℚ) - (1 : ℚ) / ((2 * G : Nat) : ℚ) := by
    have hG_q : (0 : ℚ) < (G : ℚ) := by exact_mod_cast hGpos
    have h2_q : (0 : ℚ) < (2 : ℚ) := by norm_num
    have hdiv : (ε.num : ℚ) / (G : ℚ) < 1 / 2 := by simpa [G, Rat.num_div_den] using hε
    rw [div_lt_div_iff₀ hG_q h2_q] at hdiv
    have hZ : 2 * ε.num ≤ (G : Int) - 1 := by
      have hmulQ : (ε.num : ℚ) * 2 < (G : ℚ) := by linarith
      have hmulZ : ε.num * 2 < (G : Int) := by exact_mod_cast hmulQ
      omega
    have hQ : (2 * ε.num : ℚ) ≤ (G : ℚ) - 1 := by exact_mod_cast hZ
    have h2G_pos : (0 : ℚ) < (2 * (G : ℚ)) := by positivity
    rw [← Rat.num_div_den ε]
    have hsub : (1 / 2 : ℚ) - (1 : ℚ) / ((2 * G : Nat) : ℚ) = ((G : ℚ) - 1) / (2 * (G : ℚ)) := by
      rw [eq_div_iff (ne_of_gt h2G_pos)]
      push_cast
      have hcancel : (1 : ℚ) / (2 * (G : ℚ)) * (2 * (G : ℚ)) = 1 :=
        div_mul_cancel₀ 1 (ne_of_gt h2G_pos)
      rw [sub_mul, hcancel]; ring
    rw [hsub, div_le_div_iff₀ hG_q h2G_pos]
    dsimp only [G] at hQ ⊢
    nlinarith
  exact sch89_bp_polygap_amplification hMaj hB (cG := G - 1) (dG := 0) (fun x => by
    have hGeq : (G - 1) * (x.length + 1) ^ 0 + 1 = G := by simp; omega
    dsimp only; rw [hGeq]
    exact (herr x).trans hε_le) cQ dQ

/-! ### Closure of `P^O`, `NP^O`, `co-NP^O`, `Σ_k^{P, O}`, and `Π_k^{P, O}` Under Preimage & Majority -/

/-- Projects `base` out of `foldPairs base Ws` when `Ws.length = k`. -/
def peelPairs : Nat → OracleWordProg
  | 0 => .id
  | k + 1 => .comp (peelPairs k) (.fst .id)

/-- `peelPairs k` is syntactically oracle-free. -/
theorem peelPairs_oracleFree : ∀ k : Nat, IsOracleFreeW (peelPairs k)
  | 0 => trivial
  | k + 1 => ⟨peelPairs_oracleFree k, trivial⟩

/-- Evaluation of `peelPairs k` on `foldPairs base Ws` recovers `base` when `Ws.length = k`. -/
theorem evalW_peelPairs (O : Word → Bool) :
    ∀ (k : Nat) (base : Word) (Ws : List Word), Ws.length = k →
      evalW O (peelPairs k) (foldPairs base Ws) = base
  | 0, base, Ws, hlen => by
    obtain rfl := List.eq_nil_of_length_eq_zero hlen; rfl
  | k + 1, base, Ws, hlen => by
    cases Ws using List.reverseRecOn with
    | nil => simp at hlen
    | append_singleton init last =>
      simp only [List.length_append, List.length_singleton, Nat.succ.injEq] at hlen
      simp only [foldPairs_append_singleton, peelPairs, evalW, fstWord_pairWord]
      exact evalW_peelPairs O k base init hlen

/-- Rebuilds `foldPairs (eZ (base, jW)) (Ws.map fun W => (nthWord W |jW|).take |eM (base, jW)|)`
from input `pairWord (foldPairs base Ws) jW` when `Ws.length = k`. -/
def unpackNthFoldWithJ (eZ eM : OracleWordProg) : Nat → OracleWordProg
  | 0 => eZ
  | k + 1 =>
    let cur := .fst .id
    let jW := .snd .id
    let base := .comp (peelPairs (k + 1)) cur
    .pair (.comp (unpackNthFoldWithJ eZ eM k) (.pair (.fst cur) jW))
      (.takeLen (.comp eM (.pair base jW)) (.nthEntry (.snd cur) jW))

/-- Exact evaluation law for `unpackNthFoldWithJ`. -/
theorem evalW_unpackNthFoldWithJ (O : Word → Bool) (eZ eM : OracleWordProg) :
    ∀ (k : Nat) (base jW : Word) (Ws : List Word), Ws.length = k →
      evalW O (unpackNthFoldWithJ eZ eM k) (pairWord (foldPairs base Ws) jW) =
        foldPairs (evalW O eZ (pairWord base jW))
          (Ws.map fun W => (nthWord W jW.length).take (evalW O eM (pairWord base jW)).length)
  | 0, base, jW, Ws, hlen => by
    obtain rfl := List.eq_nil_of_length_eq_zero hlen
    simp [unpackNthFoldWithJ, foldPairs]
  | k + 1, base, jW, Ws, hlen => by
    cases Ws using List.reverseRecOn with
    | nil => simp at hlen
    | append_singleton init W =>
      simp only [List.length_append, List.length_singleton, Nat.succ.injEq] at hlen
      have hpeel := evalW_peelPairs O (k + 1) base (init ++ [W]) (by simp [hlen])
      rw [foldPairs_append_singleton] at hpeel
      simp only [unpackNthFoldWithJ, evalW, fstWord_pairWord, sndWord_pairWord,
        List.map_append, List.map_singleton, foldPairs_append_singleton]
      rw [hpeel]
      rw [evalW_unpackNthFoldWithJ O eZ eM k base jW init hlen]

/-- Rebuilds `foldPairs (eF base) Ws` from `foldPairs base Ws` when `Ws.length = k`. -/
def mapBaseFold (eF : OracleWordProg) : Nat → OracleWordProg
  | 0 => eF
  | k + 1 => .pair (.comp (mapBaseFold eF k) (.fst .id)) (.snd .id)

/-- Exact evaluation law for `mapBaseFold`. -/
theorem evalW_mapBaseFold (O : Word → Bool) (eF : OracleWordProg) :
    ∀ (k : Nat) (base : Word) (Ws : List Word), Ws.length = k →
      evalW O (mapBaseFold eF k) (foldPairs base Ws) = foldPairs (evalW O eF base) Ws
  | 0, base, Ws, hlen => by
    obtain rfl := List.eq_nil_of_length_eq_zero hlen; rfl
  | k + 1, base, Ws, hlen => by
    cases Ws using List.reverseRecOn with
    | nil => simp at hlen
    | append_singleton init W =>
      simp only [List.length_append, List.length_singleton, Nat.succ.injEq] at hlen
      simp only [foldPairs_append_singleton, mapBaseFold, evalW, fstWord_pairWord, sndWord_pairWord]
      rw [evalW_mapBaseFold O eF k base init hlen]

/-- Negating the leaf predicate in `evalAltList` flips `ex` to `!ex`. -/
theorem evalAltList_not (P : List Word → Prop) (m : Nat) :
    ∀ (k : Nat) (ex : Bool) (acc : List Word),
      evalAltList (fun ws => ¬ P ws) m k ex acc ↔ ¬ evalAltList P m k (!ex) acc
  | 0, _, _ => Iff.rfl
  | k + 1, true, acc => by
    simp only [evalAltList, Bool.not_true]
    constructor
    · rintro ⟨w, hw, h⟩ hall
      exact (evalAltList_not P m k false (acc ++ [w])).mp h (hall w hw)
    · intro hnot
      rw [Classical.not_forall] at hnot
      rcases hnot with ⟨w, hw⟩
      rw [Classical.not_imp] at hw
      exact ⟨w, hw.1, (evalAltList_not P m k false (acc ++ [w])).mpr hw.2⟩
  | k + 1, false, acc => by
    simp only [evalAltList, Bool.not_false, not_exists, not_and]
    exact forall_congr' fun w => imp_congr_right fun _ => evalAltList_not P m k true (acc ++ [w])

/-- Constant implication guard pulls cleanly across `evalAltList`. -/
theorem evalAltList_const_imp (G : Prop) (P : List Word → Prop) (m : Nat) :
    ∀ (k : Nat) (ex : Bool) (acc : List Word),
      evalAltList (fun ws => G → P ws) m k ex acc ↔ (G → evalAltList P m k ex acc)
  | 0, _, _ => Iff.rfl
  | k + 1, true, acc => by
    simp only [evalAltList]
    constructor
    · rintro ⟨w, hw, h⟩ hG
      exact ⟨w, hw, (evalAltList_const_imp G P m k false (acc ++ [w])).mp h hG⟩
    · intro h
      by_cases hG : G
      · rcases h hG with ⟨w, hw, hP⟩
        exact ⟨w, hw, (evalAltList_const_imp G P m k false (acc ++ [w])).mpr fun _ => hP⟩
      · exact ⟨[], Nat.zero_le _, (evalAltList_const_imp G P m k false (acc ++ [[]])).mpr
          fun hG' => False.elim (hG hG')⟩
  | k + 1, false, acc => by
    simp only [evalAltList]
    constructor
    · intro h hG w hw
      exact (evalAltList_const_imp G P m k true (acc ++ [w])).mp (h w hw) hG
    · intro h w hw
      exact (evalAltList_const_imp G P m k true (acc ++ [w])).mpr fun hG => h hG w hw

/-- **Bounded-Index Universal Prenexing (`forall_range_evalAltList_iff`):**
Pulls `∀ j < S` across `k` alternating bounded-length quantifier blocks for any packing bound
`Bnd ≥ S * (2 * M + 1)` via `encodeWordList`/`nthWord`. -/
theorem forall_range_evalAltList_iff (S M Bnd : Nat) (hBnd : S * (2 * M + 1) ≤ Bnd)
    (m : Nat → Nat) (hm : ∀ j < S, m j ≤ M) (P : Nat → List Word → Prop) :
    ∀ (k : Nat) (ex : Bool) (acc : List Word),
      (∀ j < S, evalAltList (P j) (m j) k ex (acc.map fun W => (nthWord W j).take (m j))) ↔
        evalAltList (fun Ws => ∀ j < S, P j (Ws.map fun W => (nthWord W j).take (m j)))
          Bnd k ex acc
  | 0, _, _ => Iff.rfl
  | k + 1, true, acc => by
    simp only [evalAltList]
    constructor
    · intro hall
      choose w hw hP using hall
      let ws : List Word := (List.range S).map fun j => if hj : j < S then w j hj else []
      refine ⟨encodeWordList ws, ?_, ?_⟩
      · have hlen := encodeWordList_length_le (M := M) (ws := ws) (fun u hu => by
          rcases List.mem_map.mp hu with ⟨j, hj, rfl⟩
          have hj' := List.mem_range.mp hj
          simp only [hj', ↓reduceDIte]
          exact (hw j hj').trans (hm j hj'))
        exact (by simpa [ws] using hlen : (encodeWordList ws).length ≤ S * (2 * M + 1)).trans hBnd
      · apply (forall_range_evalAltList_iff S M Bnd hBnd m hm P k false
          (acc ++ [encodeWordList ws])).mp
        intro j hj
        have hnth : nthWord (encodeWordList ws) j = w j hj := by
          simp only [nthWord, decodeWordList_encodeWordList, ws, List.getD_eq_getElem?_getD,
            List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.getD_some,
            hj, ↓reduceDIte]
        have htake : (nthWord (encodeWordList ws) j).take (m j) = w j hj := by
          rw [hnth, List.take_of_length_le (hw j hj)]
        simpa only [List.map_append, List.map_singleton, htake] using hP j hj
    · rintro ⟨W, _, hW⟩ j hj
      have hW' := (forall_range_evalAltList_iff S M Bnd hBnd m hm P k false (acc ++ [W])).mpr hW j hj
      refine ⟨(nthWord W j).take (m j), by simp, ?_⟩
      simpa only [List.map_append, List.map_singleton] using hW'
  | k + 1, false, acc => by
    simp only [evalAltList]
    constructor
    · intro hall W _
      apply (forall_range_evalAltList_iff S M Bnd hBnd m hm P k true (acc ++ [W])).mp
      intro j hj
      simpa only [List.map_append, List.map_singleton] using
        hall j hj ((nthWord W j).take (m j)) (by simp)
    · intro hW j hj w hw
      let ws : List Word := List.replicate S w
      have hWlen : (encodeWordList ws).length ≤ Bnd := by
        have h := encodeWordList_length_le (M := M) (ws := ws) (fun u hu => by
          have rfl' := List.eq_of_mem_replicate hu
          exact rfl' ▸ hw.trans (hm j hj))
        exact (by simpa [ws] using h : (encodeWordList ws).length ≤ S * (2 * M + 1)).trans hBnd
      have hinst := (forall_range_evalAltList_iff S M Bnd hBnd m hm P k true
        (acc ++ [encodeWordList ws])).mpr (hW (encodeWordList ws) hWlen) j hj
      have hnth : nthWord (encodeWordList ws) j = w := by
        simp [nthWord, ws, List.getD_eq_getElem?_getD, hj]
      have htake : (nthWord (encodeWordList ws) j).take (m j) = w := by
        rw [hnth, List.take_of_length_le hw]
      simpa only [List.map_append, List.map_singleton, htake] using hinst

/-- **Bounded-Index Existential Prenexing (`exists_range_evalAltList_iff`):**
Dual of `forall_range_evalAltList_iff`: pulls `∃ j < S` across `k` alternating quantifier blocks. -/
theorem exists_range_evalAltList_iff (S M Bnd : Nat) (hBnd : S * (2 * M + 1) ≤ Bnd)
    (m : Nat → Nat) (hm : ∀ j < S, m j ≤ M) (P : Nat → List Word → Prop)
    (k : Nat) (ex : Bool) (acc : List Word) :
    (∃ j < S, evalAltList (P j) (m j) k ex (acc.map fun W => (nthWord W j).take (m j))) ↔
      evalAltList (fun Ws => ∃ j < S, P j (Ws.map fun W => (nthWord W j).take (m j)))
        Bnd k ex acc := by
  have h1 := forall_range_evalAltList_iff S M Bnd hBnd m hm (fun j ws => ¬ P j ws) k (!ex) acc
  have hnot_iff : ∀ A B : Prop, (¬ A ↔ ¬ B) → (A ↔ B) := fun _ _ h => by tauto
  apply hnot_iff
  have hL : (¬ ∃ j < S, evalAltList (P j) (m j) k ex (acc.map fun W => (nthWord W j).take (m j))) ↔
      ∀ j < S, evalAltList (fun ws => ¬ P j ws) (m j) k (!ex)
        (acc.map fun W => (nthWord W j).take (m j)) := by
    simp only [not_exists, not_and]
    refine forall_congr' fun j => imp_congr_right fun _ => ?_
    have hn := evalAltList_not (P j) (m j) k (!ex) (acc.map fun W => (nthWord W j).take (m j))
    simpa only [Bool.not_not] using hn.symm
  have hR : (¬ evalAltList (fun Ws => ∃ j < S, P j (Ws.map fun W => (nthWord W j).take (m j)))
        Bnd k ex acc) ↔
      evalAltList (fun Ws => ∀ j < S, ¬ P j (Ws.map fun W => (nthWord W j).take (m j)))
        Bnd k (!ex) acc := by
    have hn := evalAltList_not (fun Ws => ∃ j < S, P j (Ws.map fun W => (nthWord W j).take (m j)))
      Bnd k (!ex) acc
    simp only [Bool.not_not] at hn
    exact hn.symm.trans (evalAltList_congr (fun _ => by simp) _ _ _ _)
  exact hL.trans (h1.trans hR.symm)

/-- Truncates every folded witness word in `foldPairs base Ws` to length `|eM base|` while mapping
`base ↦ eF base`. -/
def truncPairsFold (eF eM : OracleWordProg) : Nat → OracleWordProg
  | 0 => eF
  | k + 1 =>
    .pair (.comp (truncPairsFold eF eM k) (.fst .id))
      (.takeLen (.comp eM (peelPairs (k + 1))) (.snd .id))

/-- Exact evaluation law for `truncPairsFold`. -/
theorem evalW_truncPairsFold (O : Word → Bool) (eF eM : OracleWordProg) :
    ∀ (k : Nat) (base : Word) (Ws : List Word), Ws.length = k →
      evalW O (truncPairsFold eF eM k) (foldPairs base Ws) =
        foldPairs (evalW O eF base) (Ws.map fun w => w.take (evalW O eM base).length)
  | 0, base, Ws, hlen => by
    obtain rfl := List.eq_nil_of_length_eq_zero hlen; rfl
  | k + 1, base, Ws, hlen => by
    cases Ws using List.reverseRecOn with
    | nil => simp at hlen
    | append_singleton init W =>
      simp only [List.length_append, List.length_singleton, Nat.succ.injEq] at hlen
      have hpeel := evalW_peelPairs O (k + 1) base (init ++ [W]) (by simp [hlen])
      rw [foldPairs_append_singleton] at hpeel
      simp only [truncPairsFold, evalW, List.map_append, List.map_singleton,
        foldPairs_append_singleton, fstWord_pairWord, sndWord_pairWord]
      rw [hpeel, evalW_truncPairsFold O eF eM k base init hlen]

/-- Raising the quantifier bound `m₁ ≤ m₂` while truncating witnesses preserves `evalAltList`. -/
theorem evalAltList_trunc_mono {m₁ m₂ : Nat} (h12 : m₁ ≤ m₂) (Q : List Word → Prop) :
    ∀ (k : Nat) (ex : Bool) (acc : List Word),
      evalAltList Q m₁ k ex (acc.map fun w => w.take m₁) ↔
        evalAltList (fun ws => Q (ws.map fun w => w.take m₁)) m₂ k ex acc
  | 0, _, _ => Iff.rfl
  | k + 1, true, acc => by
    simp only [evalAltList]
    constructor
    · rintro ⟨w, hw, h⟩
      refine ⟨w, hw.trans h12, (evalAltList_trunc_mono h12 Q k false (acc ++ [w])).mp ?_⟩
      simpa only [List.map_append, List.map_singleton, List.take_of_length_le hw] using h
    · rintro ⟨w, _, h⟩
      refine ⟨w.take m₁, by simp, ?_⟩
      simpa only [List.map_append, List.map_singleton] using
        (evalAltList_trunc_mono h12 Q k false (acc ++ [w])).mpr h
  | k + 1, false, acc => by
    simp only [evalAltList]
    constructor
    · intro h w _
      exact (evalAltList_trunc_mono h12 Q k true (acc ++ [w])).mp
        (by simpa only [List.map_append, List.map_singleton] using h (w.take m₁) (by simp))
    · intro h w hw
      have hinst := (evalAltList_trunc_mono h12 Q k true (acc ++ [w])).mpr (h w (hw.trans h12))
      simpa only [List.map_append, List.map_singleton, List.take_of_length_le hw] using hinst

/-- `InSigmaP k O` is closed under oracle-free polynomial-time word preimage. -/
theorem sch89_inSigmaP_closedUnderPolyPreimage (k : Nat) (O : Word → Bool) :
    ClosedUnderPolyPreimage (InSigmaP k O) := by
  intro B f hB
  rcases hB with ⟨p, c, d, hp⟩
  obtain ⟨cf, df, hfb⟩ := poly_bounds_mutual.1 f.prog
  refine ⟨.comp p (truncPairsFold f.prog (.polyPad c d f.prog) k), c * (cf + 1) ^ d, df * d, fun y => ?_⟩
  have hf_eq : evalW O f.prog y = evalW emptyOracle f.prog y :=
    (oracleFree_queries_and_eval_mutual.1 f.prog f.oracleFree O emptyOracle y).2
  have h12 : c * ((evalW O f.prog y).length + 1) ^ d ≤
      (c * (cf + 1) ^ d) * (y.length + 1) ^ (df * d) :=
    poly_comp_le (hf_eq ▸ (hfb emptyOracle y).1)
  have h1 := evalAlt_iff_evalAltList O (.comp p (truncPairsFold f.prog (.polyPad c d f.prog) k))
    ((c * (cf + 1) ^ d) * (y.length + 1) ^ (df * d)) y k true []
  have h2 := evalAlt_iff_evalAltList O p (c * ((evalW O f.prog y).length + 1) ^ d)
    (evalW O f.prog y) k true []
  have htr := evalAltList_trunc_mono h12
    (fun ws => evalB O p (foldPairs (evalW O f.prog y) ws) = true) k true []
  rw [show foldPairs y [] = y from rfl] at h1
  rw [show foldPairs (evalW O f.prog y) [] = evalW O f.prog y from rfl] at h2
  rw [List.map_nil] at htr
  dsimp only
  rw [h1, ← hf_eq, ← hp (evalW O f.prog y), h2, htr]
  -- Pointwise equality on lists of exact length `k` inside `evalAltList`.
  have hlen_congr : ∀ (m : Nat) (Q₁ Q₂ : List Word → Prop) (n : Nat) (ex : Bool) (acc : List Word),
      (∀ ws, ws.length = acc.length + n → (Q₁ ws ↔ Q₂ ws)) →
      (evalAltList Q₁ m n ex acc ↔ evalAltList Q₂ m n ex acc) := by
    intro m Q₁ Q₂ n
    induction n with
    | zero => intro _ acc h; exact h acc (by simp)
    | succ n ih =>
      intro ex acc h
      cases ex
      · simp only [evalAltList]
        exact forall_congr' fun w => imp_congr_right fun _ =>
          ih true (acc ++ [w]) fun ws hws => h ws (by simp at hws; omega)
      · simp only [evalAltList]
        exact exists_congr fun w => and_congr_right fun _ =>
          ih false (acc ++ [w]) fun ws hws => h ws (by simp at hws; omega)
  refine hlen_congr _ _ _ k true [] fun ws hws => ?_
  simp only [List.length_nil, Nat.zero_add] at hws
  have hev := evalW_truncPairsFold O f.prog (.polyPad c d f.prog) k y ws hws
  simp only [evalB, hev, evalW, List.length_replicate]

/-- `InPiP k O` is closed under oracle-free polynomial-time word preimage. -/
theorem sch89_inPiP_closedUnderPolyPreimage (k : Nat) (O : Word → Bool) :
    ClosedUnderPolyPreimage (InPiP k O) := fun B f hB =>
  (inPiP_iff_compl_inSigmaP k O _).mpr
    (sch89_inSigmaP_closedUnderPolyPreimage k O _ f ((inPiP_iff_compl_inSigmaP k O B).mp hB))

/-- `InP O` is closed under oracle-free polynomial-time word preimage. -/
theorem sch89_inP_closedUnderPolyPreimage (O : Word → Bool) :
    ClosedUnderPolyPreimage (InP O) := fun B f ⟨p, hp⟩ =>
  ⟨.comp p f.prog, fun y => by
    have hf := (oracleFree_queries_and_eval_mutual.1 f.prog f.oracleFree O emptyOracle y).2
    simp [evalB, hf, hp]⟩

/-- `InP O` is closed under odd polynomial-time majority repetition. -/
theorem sch89_inP_closedUnderPolyMaj (O : Word → Bool) : ClosedUnderPolyMaj (InP O) := by
  intro B cR dR cH dH ⟨p, hp⟩
  let eX : OracleWordProg := .fst .id
  let eR : OracleWordProg := .polyPad cR dR eX
  let eH : OracleWordProg := .polyPad cH dH eX
  let eS : OracleWordProg := .append (.append eH eH) (.const [true])
  let eT : OracleWordProg := .append eH (.const [true])
  let eJ : OracleWordProg := .snd .id
  let eY : OracleWordProg := .fst .id
  let eBody : OracleBoolProg :=
    .comp p (.pair (.fst eY) (sliceBlockProg (.polyPad cR dR (.fst eY)) eJ (.snd eY)))
  refine ⟨.countGe eS eT eBody, fun y => ?_⟩
  simp only [evalB, evalW, evalW_sliceBlockProg, polyMajLang, eS, eT, eH, eX, eBody, eY, eJ,
    List.length_append, List.length_replicate, List.length_singleton, fstWord_pairWord,
    sndWord_pairWord, hp]
  rw [show cH * ((fstWord y).length + 1) ^ dH + cH * ((fstWord y).length + 1) ^ dH + 1 =
    2 * (cH * ((fstWord y).length + 1) ^ dH) + 1 by omega]

private theorem evalAltList_len_congr {m : Nat} {Q₁ Q₂ : List Word → Prop} :
    ∀ (n : Nat) (ex : Bool) (acc : List Word),
      (∀ ws, ws.length = acc.length + n → (Q₁ ws ↔ Q₂ ws)) →
      (evalAltList Q₁ m n ex acc ↔ evalAltList Q₂ m n ex acc)
  | 0, _, acc, h => h acc (by simp)
  | n + 1, true, acc, h => by
    simp only [evalAltList]
    exact exists_congr fun w => and_congr_right fun _ =>
      evalAltList_len_congr n false (acc ++ [w]) fun ws hws => h ws (by simp at hws; omega)
  | n + 1, false, acc, h => by
    simp only [evalAltList]
    exact forall_congr' fun w => imp_congr_right fun _ =>
      evalAltList_len_congr n true (acc ++ [w]) fun ws hws => h ws (by simp at hws; omega)

private theorem exists_mask_of_countP_ge {S H : Nat} {f : Nat → Bool} :
    H + 1 ≤ (List.range S).countP f ↔
      ∃ mask : Word, mask.length ≤ S ∧
        H + 1 ≤ (List.range S).countP (fun j => mask.getD j false) ∧
        ∀ j < S, mask.getD j false = true → f j = true := by
  constructor
  · intro hge
    refine ⟨(List.range S).map f, by simp, ?_, ?_⟩
    · have hcnt : (List.range S).countP (fun j => ((List.range S).map f).getD j false) =
          (List.range S).countP f := by
        refine List.countP_congr fun j hj => ?_
        have hj' := List.mem_range.mp hj
        simp [List.getD_eq_getElem?_getD, List.getElem?_range hj']
      omega
    · intro j hj hget
      simpa [List.getD_eq_getElem?_getD, List.getElem?_range hj] using hget
  · rintro ⟨mask, _, hge, himp⟩
    have hle : (List.range S).countP (fun j => mask.getD j false) ≤ (List.range S).countP f := by
      have hgen : ∀ l : List Nat, (∀ j ∈ l, mask.getD j false = true → f j = true) →
          l.countP (fun j => mask.getD j false) ≤ l.countP f := by
        intro l hl
        induction l with
        | nil => simp
        | cons a t ih =>
          have hrest := ih fun j hj => hl j (List.mem_cons_of_mem _ hj)
          have ha := hl a (List.mem_cons_self ..)
          simp only [List.countP_cons]
          cases hm : mask.getD a false <;> cases hf : f a <;> simp_all
          omega
      exact hgen (List.range S) fun j hj => himp j (List.mem_range.mp hj)
    omega

/-- **Closure of Every `Σ_k^{P, O}` Under Odd Polynomial Majority (`sch89_inSigmaP_closedUnderPolyMaj`):**
For every level `k : ℕ` and every oracle `O`, `Σ_k^{P, O}` is closed under `polyMajLang`. -/
theorem sch89_inSigmaP_closedUnderPolyMaj (k : Nat) (O : Word → Bool) :
    ClosedUnderPolyMaj (InSigmaP k O) := by
  cases k with
  | zero =>
    intro B cR dR cH dH hB
    exact (inP_iff_inSigmaP_zero O _).mp
      (sch89_inP_closedUnderPolyMaj O B cR dR cH dH ((inP_iff_inSigmaP_zero O B).mpr hB))
  | succ k' =>
    intro B cR dR cH dH ⟨p, c, d, hp⟩
    -- Uniform witness-bound polynomial `M(y)` covering `m(x, r_j)` for all `j < 2H + 1`.
    set cM := c * (2 + cR + 2) ^ d
    set dM := max 1 dR * d
    set cS := 2 * cH + 1
    set cBnd := 2 * cS + cS * (2 * cM + 1) + 1
    set dBnd := dH + dM
    -- Program acting on `foldPairs (pairWord y u) Ws` (`Ws.length = k'`, `u = pairWord mask W_0`).
    let eBase : OracleWordProg := peelPairs k'
    let eY : OracleWordProg := .fst eBase
    let eU : OracleWordProg := .snd eBase
    let eX : OracleWordProg := .fst eY
    let eR : OracleWordProg := .polyPad cR dR eX
    let eH : OracleWordProg := .polyPad cH dH eX
    let eS : OracleWordProg := .append (.append eH eH) (.const [true])
    let eT : OracleWordProg := .append eH (.const [true])
    let eMask : OracleWordProg := .fst eU
    let eMaskCheck : OracleBoolProg :=
      .countGe eS eT (.bitAt (.comp eMask (.fst .id)) (.snd .id))
    -- Inside `allRange eS`, input is `pairWord (foldPairs base Ws) jW`:
    let eBaseJ : OracleWordProg := .fst .id
    let eYJ : OracleWordProg := .fst eBaseJ
    let eUJ : OracleWordProg := .snd eBaseJ
    let eXJ : OracleWordProg := .fst eYJ
    let eRJ : OracleWordProg := .polyPad cR dR eXJ
    let eSliceJ : OracleWordProg := .pair eXJ (sliceBlockProg eRJ (.snd .id) (.snd eYJ))
    let eMJ : OracleWordProg := .polyPad c d eSliceJ
    let eZ0 : OracleWordProg :=
      .pair eSliceJ (.takeLen eMJ (.nthEntry (.snd eUJ) (.snd .id)))
    let eInner : OracleBoolProg :=
      .allRange eS (bImp (.bitAt (.comp eMask (.fst .id)) (.snd .id))
        (.comp p (unpackNthFoldWithJ eZ0 eMJ k')))
    refine ⟨.and eMaskCheck eInner, cBnd, dBnd, fun y => ?_⟩
    set x := fstWord y
    set r := sndWord y
    set R := cR * (x.length + 1) ^ dR
    set H := cH * (x.length + 1) ^ dH
    set S := 2 * H + 1
    set M := cM * (y.length + 1) ^ dM
    set Bnd := cBnd * (y.length + 1) ^ dBnd
    have hxy : x.length ≤ y.length := fstWord_length_le y
    have h1H : 1 ≤ (y.length + 1) ^ dH := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have h1M : 1 ≤ (y.length + 1) ^ dM := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hS_le : S ≤ cS * (y.length + 1) ^ dH := by
      have hH_le : H ≤ cH * (y.length + 1) ^ dH :=
        Nat.mul_le_mul_left cH (Nat.pow_le_pow_left (by omega) dH)
      dsimp only [S, cS]; nlinarith
    have hSM_le : S * (2 * M + 1) ≤ (cS * (2 * cM + 1)) * (y.length + 1) ^ dBnd := by
      have h2M : 2 * M + 1 ≤ (2 * cM + 1) * (y.length + 1) ^ dM := by dsimp only [M]; nlinarith
      calc S * (2 * M + 1) ≤ (cS * (y.length + 1) ^ dH) * ((2 * cM + 1) * (y.length + 1) ^ dM) :=
            Nat.mul_le_mul hS_le h2M
        _ = (cS * (2 * cM + 1)) * (y.length + 1) ^ dBnd := by dsimp only [dBnd]; rw [Nat.pow_add]; ring
    have hSM_le_Bnd : S * (2 * M + 1) ≤ Bnd := by
      have h1B : 1 ≤ (y.length + 1) ^ dBnd := Nat.one_le_pow _ _ (Nat.succ_pos _)
      dsimp only [Bnd, cBnd]
      have hdist : (2 * cS + cS * (2 * cM + 1) + 1) * (y.length + 1) ^ dBnd =
          2 * cS * (y.length + 1) ^ dBnd + (cS * (2 * cM + 1)) * (y.length + 1) ^ dBnd +
            (y.length + 1) ^ dBnd := by ring
      omega
    have hpair_le_Bnd : ∀ mask W0 : Word, mask.length ≤ S → W0.length ≤ S * (2 * M + 1) →
        (pairWord mask W0).length ≤ Bnd := by
      intro mask W0 hmk hW0
      have hS_Bnd : S ≤ cS * (y.length + 1) ^ dBnd :=
        hS_le.trans (poly_mono_deg (Nat.le_add_right dH dM))
      have h1B : 1 ≤ (y.length + 1) ^ dBnd := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hdist : (2 * cS + cS * (2 * cM + 1) + 1) * (y.length + 1) ^ dBnd =
          2 * (cS * (y.length + 1) ^ dBnd) + (cS * (2 * cM + 1)) * (y.length + 1) ^ dBnd +
            (y.length + 1) ^ dBnd := by ring
      simp only [pairWord_length, Bnd, cBnd] at *; omega
    -- Uniform bound on each branch's witness length `m j`.
    let zj : Nat → Word := fun j => pairWord x (sliceBlock r R j)
    let mj : Nat → Nat := fun j => c * ((zj j).length + 1) ^ d
    have hmj : ∀ j < S, mj j ≤ M := by
      intro j _
      have h1D : 1 ≤ (y.length + 1) ^ max 1 dR := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hxD : x.length ≤ (y.length + 1) ^ max 1 dR := by
        have : y.length + 1 ≤ (y.length + 1) ^ max 1 dR := by
          simpa using Nat.pow_le_pow_right (Nat.succ_pos y.length) (Nat.le_max_left 1 dR)
        omega
      have hRD : R ≤ cR * (y.length + 1) ^ max 1 dR :=
        (Nat.mul_le_mul_left cR (Nat.pow_le_pow_left (by omega) dR)).trans
          (poly_mono_deg (Nat.le_max_right 1 dR))
      have hzj : (zj j).length ≤ (2 + cR + 1) * (y.length + 1) ^ max 1 dR := by
        have hsl := sliceBlock_length_le r R j
        simp only [zj, pairWord_length]; nlinarith
      exact poly_comp_le hzj
    -- Rewrite LHS `evalAlt` on `k' + 1` blocks into `∃ u, |u| ≤ Bnd ∧ ...`.
    simp only [evalAlt]
    have hstep_inner : ∀ (u : Word),
        evalAlt O (.and eMaskCheck eInner) Bnd k' false (pairWord y u) ↔
          (H + 1 ≤ (List.range S).countP fun j => (fstWord u).getD j false) ∧
          ∀ j < S, (fstWord u).getD j false = true →
            evalAlt O p (mj j) k' false (pairWord (zj j) ((nthWord (sndWord u) j).take (mj j))) := by
      intro u
      have hA := evalAlt_iff_evalAltList O (.and eMaskCheck eInner) Bnd (pairWord y u) k' false []
      rw [show foldPairs (pairWord y u) [] = pairWord y u from rfl] at hA
      rw [hA]
      -- Pull `eMaskCheck` (which depends only on `base = pairWord y u`) out of `evalAltList`.
      have hmc : ∀ Ws : List Word, Ws.length = k' →
          (evalB O (.and eMaskCheck eInner) (foldPairs (pairWord y u) Ws) = true ↔
            (H + 1 ≤ (List.range S).countP fun j => (fstWord u).getD j false) ∧
            ∀ j < S, (fstWord u).getD j false = true →
              evalB O p (foldPairs (pairWord (zj j) ((nthWord (sndWord u) j).take (mj j)))
                (Ws.map fun W => (nthWord W j).take (mj j))) = true) := by
        intro Ws hWs
        have hpeel := evalW_peelPairs O k' (pairWord y u) Ws hWs
        have hSlen : (evalW O eS (foldPairs (pairWord y u) Ws)).length = S := by
          simp only [eS, eH, eX, eY, eBase, evalW, hpeel, fstWord_pairWord, List.length_append,
            List.length_replicate, List.length_singleton, H, S, x]; omega
        have hTlen : (evalW O eT (foldPairs (pairWord y u) Ws)).length = H + 1 := by
          simp only [eT, eH, eX, eY, eBase, evalW, hpeel, fstWord_pairWord, List.length_append,
            List.length_replicate, List.length_singleton, H, x]
        have hmc_eval : evalB O eMaskCheck (foldPairs (pairWord y u) Ws) =
            decide (H + 1 ≤ (List.range S).countP fun j => (fstWord u).getD j false) := by
          simp only [eMaskCheck, evalB, hSlen, hTlen]
          congr 1; congr 1
          refine List.countP_congr fun j _ => ?_
          simp only [evalW, eMask, eU, eBase, fstWord_pairWord, sndWord_pairWord, hpeel,
            List.length_replicate]
        have hin_eval : evalB O eInner (foldPairs (pairWord y u) Ws) = true ↔
            ∀ j < S, (fstWord u).getD j false = true →
              evalB O p (foldPairs (pairWord (zj j) ((nthWord (sndWord u) j).take (mj j)))
                (Ws.map fun W => (nthWord W j).take (mj j))) = true := by
          simp only [eInner, evalB, hSlen, List.all_eq_true, List.mem_range]
          refine forall_congr' fun j => imp_congr_right fun _ => ?_
          have hunp := evalW_unpackNthFoldWithJ O eZ0 eMJ k' (pairWord y u)
            (List.replicate j true) Ws hWs
          have hz0_ev : evalW O eZ0 (pairWord (pairWord y u) (List.replicate j true)) =
              pairWord (zj j) ((nthWord (sndWord u) j).take (mj j)) := by
            simp only [eZ0, eSliceJ, eMJ, eRJ, eXJ, eYJ, eUJ, eBaseJ, evalW, evalW_sliceBlockProg,
              fstWord_pairWord, sndWord_pairWord, List.length_replicate, zj, mj, R, x, r]
          have hm_ev : (evalW O eMJ (pairWord (pairWord y u) (List.replicate j true))).length = mj j := by
            simp only [eMJ, eSliceJ, eRJ, eXJ, eYJ, eBaseJ, evalW, evalW_sliceBlockProg,
              fstWord_pairWord, sndWord_pairWord, List.length_replicate, zj, mj, R, x, r]
          simp only [evalB_bImp, evalB, evalW, eMask, eU, eBase, fstWord_pairWord, sndWord_pairWord,
            hpeel, List.length_replicate, hunp, hz0_ev, hm_ev, Bool.or_eq_true, Bool.not_eq_true']
          cases (fstWord u).getD j false <;> simp
        simp only [evalB, Bool.and_eq_true, hmc_eval, decide_eq_true_eq, hin_eval]
      rw [evalAltList_len_congr k' false [] fun Ws hWs => hmc Ws (by simpa using hWs)]
      -- Split constant conjunction `P₀ ∧ Q Ws` out of `evalAltList`!
      have hconst_and : ∀ (P₀ : Prop) (Q : List Word → Prop) (n : Nat) (ex : Bool) (acc : List Word),
          evalAltList (fun Ws => P₀ ∧ Q Ws) Bnd n ex acc ↔ P₀ ∧ evalAltList Q Bnd n ex acc := by
        intro P₀ Q n
        induction n with
        | zero => intro _ _; exact Iff.rfl
        | succ n ih =>
          intro ex acc
          cases ex
          · simp only [evalAltList]
            constructor
            · intro h
              have h0 := (ih true (acc ++ [[]])).mp (h [] (Nat.zero_le _))
              exact ⟨h0.1, fun w hw => ((ih true (acc ++ [w])).mp (h w hw)).2⟩
            · rintro ⟨hP, hQ⟩ w hw
              exact (ih true (acc ++ [w])).mpr ⟨hP, hQ w hw⟩
          · simp only [evalAltList]
            constructor
            · rintro ⟨w, hw, h⟩
              have h' := (ih false (acc ++ [w])).mp h
              exact ⟨h'.1, w, hw, h'.2⟩
            · rintro ⟨hP, w, hw, hQ⟩
              exact ⟨w, hw, (ih false (acc ++ [w])).mpr ⟨hP, hQ⟩⟩
      rw [hconst_and]
      apply and_congr_right
      intro _
      have hfor0 := forall_range_evalAltList_iff S M Bnd hSM_le_Bnd mj hmj
        (fun j ws => (fstWord u).getD j false = true →
          evalB O p (foldPairs (pairWord (zj j) ((nthWord (sndWord u) j).take (mj j))) ws) = true)
        k' false []
      simp only [List.map_nil] at hfor0
      rw [← hfor0]
      refine forall_congr' fun j => imp_congr_right fun _ => ?_
      rw [evalAltList_const_imp]
      refine imp_congr_right fun _ => ?_
      have hev := evalAlt_iff_evalAltList O p (mj j)
        (pairWord (zj j) ((nthWord (sndWord u) j).take (mj j))) k' false []
      rw [show foldPairs (pairWord (zj j) ((nthWord (sndWord u) j).take (mj j))) [] =
        pairWord (zj j) ((nthWord (sndWord u) j).take (mj j)) from rfl] at hev
      exact hev.symm
    -- Finally connect `∃ u, |u| ≤ Bnd ∧ ...` to `polyMajLang B cR dR cH dH y = true`.
    simp only [hstep_inner, polyMajLang, decide_eq_true_eq]
    have hcnt_eq : (List.range S).countP (fun j => B (zj j)) =
        (List.range (2 * H + 1)).countP fun j => B (pairWord x (sliceBlock r R j)) := rfl
    change (∃ u, u.length ≤ Bnd ∧ (H + 1 ≤ (List.range S).countP fun j => (fstWord u).getD j false) ∧
        ∀ j < S, (fstWord u).getD j false = true →
          evalAlt O p (mj j) k' false (pairWord (zj j) ((nthWord (sndWord u) j).take (mj j)))) ↔
      H + 1 ≤ (List.range (2 * H + 1)).countP fun j => B (pairWord x (sliceBlock r R j))
    rw [← hcnt_eq, exists_mask_of_countP_ge]
    constructor
    · rintro ⟨u, _, hcnt, hall⟩
      refine ⟨(fstWord u).take S, by simp, ?_, ?_⟩
      · have hceq : (List.range S).countP (fun j => ((fstWord u).take S).getD j false) =
            (List.range S).countP (fun j => (fstWord u).getD j false) := by
          refine List.countP_congr fun j hj => ?_
          have hj' := List.mem_range.mp hj
          simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj']
        rw [hceq]; exact hcnt
      · intro j hj hget
        have hget' : (fstWord u).getD j false = true := by
          simpa [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj] using hget
        have htk : ((nthWord (sndWord u) j).take (mj j)).length ≤ mj j := by simp
        exact (hp (zj j)).mp ⟨(nthWord (sndWord u) j).take (mj j), htk, hall j hj hget'⟩
    · rintro ⟨mask, hmlen, hcnt, hall⟩
      have hex : ∀ j < S, ∃ w : Word, w.length ≤ mj j ∧
          (mask.getD j false = true → evalAlt O p (mj j) k' false (pairWord (zj j) w)) := by
        intro j hj
        by_cases hm : mask.getD j false = true
        · rcases (hp (zj j)).mpr (hall j hj hm) with ⟨w, hw, h⟩
          exact ⟨w, hw, fun _ => h⟩
        · exact ⟨[], Nat.zero_le _, fun h => False.elim (hm h)⟩
      choose w hw hP using hex
      let ws : List Word := (List.range S).map fun j => if hj : j < S then w j hj else []
      let W0 : Word := encodeWordList ws
      have hW0_len : W0.length ≤ S * (2 * M + 1) := by
        have h := encodeWordList_length_le (M := M) (ws := ws) (fun v hv => by
          rcases List.mem_map.mp hv with ⟨j, hj, rfl⟩
          have hj' := List.mem_range.mp hj
          simp only [hj', ↓reduceDIte]
          exact (hw j hj').trans (hmj j hj'))
        simpa [W0, ws] using h
      refine ⟨pairWord mask W0, hpair_le_Bnd mask W0 hmlen hW0_len,
        by simpa only [fstWord_pairWord] using hcnt, fun j hj hget => ?_⟩
      simp only [fstWord_pairWord, sndWord_pairWord] at hget ⊢
      have htake : (nthWord W0 j).take (mj j) = w j hj := by
        simp only [W0, nthWord, decodeWordList_encodeWordList, ws, List.getD_eq_getElem?_getD,
          List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.getD_some,
          hj, ↓reduceDIte, List.take_of_length_le (hw j hj)]
      rw [htake]; exact hP j hj hget

/-- **Closure of Every `Π_k^{P, O}` Under Odd Polynomial Majority (`sch89_inPiP_closedUnderPolyMaj`):**
Immediate from `sch89_inSigmaP_closedUnderPolyMaj` via self-duality `polyMajLang_compl`. -/
theorem sch89_inPiP_closedUnderPolyMaj (k : Nat) (O : Word → Bool) :
    ClosedUnderPolyMaj (InPiP k O) := by
  intro B cR dR cH dH hB
  rw [inPiP_iff_compl_inSigmaP]
  have heq : (fun y => !polyMajLang B cR dR cH dH y) =
      polyMajLang (fun z => !B z) cR dR cH dH := funext (polyMajLang_compl B cR dR cH dH)
  rw [heq]
  exact sch89_inSigmaP_closedUnderPolyMaj k O _ cR dR cH dH ((inPiP_iff_compl_inSigmaP k O B).mp hB)

/-- `NP^O` is closed under odd polynomial majority repetition. -/
theorem sch89_inNP_closedUnderPolyMaj (O : Word → Bool) : ClosedUnderPolyMaj (InNP O) :=
  sch89_inSigmaP_closedUnderPolyMaj 1 O

/-- `co-NP^O` is closed under odd polynomial majority repetition. -/
theorem sch89_inCoNP_closedUnderPolyMaj (O : Word → Bool) : ClosedUnderPolyMaj (InCoNP O) :=
  sch89_inPiP_closedUnderPolyMaj 1 O

/-- **Idempotence of the `BP` Operator (`sch89_bp_idempotent`):**
For any complexity class `𝒞` closed under oracle-free polynomial preimage and odd polynomial
majority repetition (including `P^O`, `NP^O`, `co-NP^O`, `Σ_k^{P, O}`, and `Π_k^{P, O}`),
`BP · (BP · 𝒞) = BP · 𝒞`. -/
theorem sch89_bp_idempotent {C : (Word → Bool) → Prop}
    (hPre : ClosedUnderPolyPreimage C) (hMaj : ClosedUnderPolyMaj C) (L : Word → Bool) :
    InBP (InBP C) L ↔ InBP C L := by
  constructor
  · rintro ⟨B₁, c₁, d₁, hB₁, herr₁⟩
    -- Amplify the inner `B₁ ∈ BP · 𝒞` down to error `≤ 2^{-3} = 1/8`.
    obtain ⟨B₂, c₂, d₂, hB₂, herr₂⟩ := sch89_bp_error_amplification hMaj (by norm_num) hB₁ 3 0
    -- Combined random length `R_tot(n) = R₁(n) + R₂'(n)` where `R₂'(n) ≥ R₂(|pairWord x r₁|)`.
    let eX : OracleWordProg := .fst .id
    let eR : OracleWordProg := .snd .id
    let eR1 : OracleWordProg := .polyPad c₁ d₁ eX
    let ePair1 : OracleWordProg := .pair eX (.takeLen eR1 eR)
    let eR2 : OracleWordProg := .polyPad c₂ d₂ ePair1
    let eComb : WordProg := ⟨.pair ePair1 (.takeLen eR2 (.dropLen eR1 eR)),
      by simp [IsOracleFreeW, ePair1, eR2, eR1, eX, eR]⟩
    set Bcomb : Word → Bool := fun y => B₂ (evalW emptyOracle eComb.prog y)
    have hBcomb : C Bcomb := hPre B₂ eComb hB₂
    -- Choose monomial upper bound `c_tot * (n + 1) ^ d_tot ≥ R₁(n) + R₂(|pairWord x r₁|)`.
    set dM := max 1 d₁
    set cP := 2 + c₁ + 1
    set c2' := c₂ * (cP + 1) ^ d₂
    set d2' := dM * d₂
    set cTot := c₁ + c2'
    set dTot := max d₁ d2'
    -- Show `errFrac Bcomb L (cTot * (|x| + 1)^dTot) x ≤ 3 / 8 < 1 / 2`.
    have hgap38 : InBPGap (3 / 8 : ℚ) C L := by
      refine ⟨Bcomb, cTot, dTot, hBcomb, fun x => ?_⟩
      set R₁ := c₁ * (x.length + 1) ^ d₁
      set Rtot := cTot * (x.length + 1) ^ dTot
      have hR1_le : R₁ ≤ Rtot := by
        have h1 : R₁ ≤ c₁ * (x.length + 1) ^ dTot := poly_mono_deg (Nat.le_max_left d₁ d2')
        have h2 : c₁ * (x.length + 1) ^ dTot ≤ (c₁ + c2') * (x.length + 1) ^ dTot :=
          Nat.mul_le_mul_right _ (Nat.le_add_right c₁ c2')
        exact h1.trans h2
      set Rrem := Rtot - R₁
      have hsplit : Rtot = R₁ + Rrem := (Nat.add_sub_of_le hR1_le).symm
      -- Show `R₂(|pairWord x r₁|) ≤ Rrem` for every `r₁` of length `R₁`.
      have hR2_le : ∀ r₁ : Word, r₁.length = R₁ →
          c₂ * ((pairWord x r₁).length + 1) ^ d₂ ≤ Rrem := by
        intro r₁ hr₁
        have h1M : 1 ≤ (x.length + 1) ^ dM := Nat.one_le_pow _ _ (Nat.succ_pos _)
        have hxM : x.length ≤ (x.length + 1) ^ dM := by
          have : x.length + 1 ≤ (x.length + 1) ^ dM := by
            simpa using Nat.pow_le_pow_right (Nat.succ_pos x.length) (Nat.le_max_left 1 d₁)
          omega
        have hR1M : R₁ ≤ c₁ * (x.length + 1) ^ dM := poly_mono_deg (Nat.le_max_right 1 d₁)
        have hpl : (pairWord x r₁).length ≤ cP * (x.length + 1) ^ dM := by
          simp only [pairWord_length, hr₁, cP]; nlinarith
        have hc2 : c₂ * ((pairWord x r₁).length + 1) ^ d₂ ≤ c2' * (x.length + 1) ^ dTot :=
          (poly_comp_le hpl).trans (poly_mono_deg (Nat.le_max_right d₁ d2'))
        have hR1_dTot : R₁ ≤ c₁ * (x.length + 1) ^ dTot := poly_mono_deg (Nat.le_max_left d₁ d2')
        have hdist : Rtot = c₁ * (x.length + 1) ^ dTot + c2' * (x.length + 1) ^ dTot := by
          dsimp only [Rtot, cTot]; ring
        omega
      -- Bound `8 * errCount Bcomb L Rtot x ≤ 3 * 2 ^ Rtot` by decomposing `r = r₁ ++ r₂`.
      have h8 : 8 * errCount Bcomb L Rtot x ≤ 3 * 2 ^ Rtot := by
        unfold errCount
        rw [hsplit, wordsOfLen_add_eq_flatMap, List.filter_flatMap]
        have h1 : 4 * errCount B₁ L R₁ x ≤ 2 ^ R₁ := by
          have := (errFrac_le_div_iff B₁ L R₁ x (a := 1) (b := 4) (by decide)).mp (by simpa using herr₁ x)
          omega
        -- Sum over `r₁ ∈ wordsOfLen R₁`.
        have hper : ∀ r₁ ∈ wordsOfLen R₁,
            8 * (((wordsOfLen Rrem).map (r₁ ++ ·)).filter fun r =>
              Bcomb (pairWord x r) != L x).length ≤
            (if B₁ (pairWord x r₁) != L x then 8 else 1) * 2 ^ Rrem := by
          intro r₁ hr₁
          have hr₁len : r₁.length = R₁ := (mem_wordsOfLen_iff R₁ r₁).mp hr₁
          have hev : ∀ u : Word, Bcomb (pairWord x (r₁ ++ u)) =
              B₂ (pairWord (pairWord x r₁) (u.take (c₂ * ((pairWord x r₁).length + 1) ^ d₂))) := by
            intro u
            simp only [Bcomb, eComb, ePair1, eR2, eR1, eX, eR, evalW, fstWord_pairWord,
              sndWord_pairWord, List.length_replicate]
            have htk : (r₁ ++ u).take R₁ = r₁ := by
              rw [List.take_append_of_le_length (le_of_eq hr₁len.symm), ← hr₁len, List.take_length]
            have hdr : (r₁ ++ u).drop R₁ = u := by
              rw [← hr₁len, List.drop_left]
            rw [htk, hdr]
          cases houter : (B₁ (pairWord x r₁) != L x) with
          | true =>
            simp only [↓reduceIte]
            have hle : (((wordsOfLen Rrem).map (r₁ ++ ·)).filter fun r =>
                Bcomb (pairWord x r) != L x).length ≤ 2 ^ Rrem := by
              calc _ ≤ ((wordsOfLen Rrem).map (r₁ ++ ·)).length := List.length_filter_le _ _
                _ = 2 ^ Rrem := by simp
            omega
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, Nat.one_mul]
            have hBeq : B₁ (pairWord x r₁) = L x := by
              cases h1' : B₁ (pairWord x r₁) <;> cases h2' : L x <;> simp_all
            set R₂ := c₂ * ((pairWord x r₁).length + 1) ^ d₂
            have hR2le : R₂ ≤ Rrem := hR2_le r₁ hr₁len
            have hfilt_eq : (((wordsOfLen Rrem).map (r₁ ++ ·)).filter fun r =>
                Bcomb (pairWord x r) != L x).length =
                ((wordsOfLen Rrem).filter fun u =>
                  B₂ (pairWord (pairWord x r₁) (u.take R₂)) != B₁ (pairWord x r₁)).length := by
              rw [List.filter_map, List.length_map]
              congr 1; apply List.filter_congr; intro u _
              simp only [Function.comp_def, hev u, hBeq]
            rw [hfilt_eq]
            have hsp2 : Rrem = R₂ + (Rrem - R₂) := (Nat.add_sub_of_le hR2le).symm
            rw [hsp2, filter_wordsOfLen_take_add
              (fun v => B₂ (pairWord (pairWord x r₁) v) != B₁ (pairWord x r₁)) R₂ (Rrem - R₂)]
            have h8in : 8 * errCount B₂ B₁ R₂ (pairWord x r₁) ≤ 2 ^ R₂ := by
              have h := herr₂ (pairWord x r₁)
              have hval : (1 : ℚ) / ((2 ^ (3 * ((pairWord x r₁).length + 1) ^ 0) : Nat) : ℚ) =
                  ((1 : Nat) : ℚ) / ((8 : Nat) : ℚ) := by norm_num
              rw [hval] at h
              have h' := (errFrac_le_div_iff B₂ B₁ R₂ (pairWord x r₁) (a := 1) (b := 8)
                (by decide)).mp h
              omega
            calc 8 * (errCount B₂ B₁ R₂ (pairWord x r₁) * 2 ^ (Rrem - R₂))
                = (8 * errCount B₂ B₁ R₂ (pairWord x r₁)) * 2 ^ (Rrem - R₂) := by ring
              _ ≤ 2 ^ R₂ * 2 ^ (Rrem - R₂) := Nat.mul_le_mul_right _ h8in
              _ = 2 ^ (R₂ + (Rrem - R₂)) := (Nat.pow_add 2 R₂ (Rrem - R₂)).symm
        -- Sum `hper` over `wordsOfLen R₁`.
        have hsum_step : ∀ l : List Word,
            (∀ r₁ ∈ l, 8 * (((wordsOfLen Rrem).map (r₁ ++ ·)).filter fun r =>
              Bcomb (pairWord x r) != L x).length ≤
              (if B₁ (pairWord x r₁) != L x then 8 else 1) * 2 ^ Rrem) →
            8 * (l.flatMap fun r₁ => ((wordsOfLen Rrem).map (r₁ ++ ·)).filter fun r =>
              Bcomb (pairWord x r) != L x).length ≤
            (l.length + 7 * (l.filter fun r₁ => B₁ (pairWord x r₁) != L x).length) * 2 ^ Rrem := by
          intro l hl
          induction l with
          | nil => simp
          | cons r₁ t ih =>
            have hr₁ := hl r₁ (List.mem_cons_self ..)
            have ht := ih fun v hv => hl v (List.mem_cons_of_mem _ hv)
            simp only [List.flatMap_cons, List.length_append, List.length_cons, List.filter_cons]
            cases hcond : (B₁ (pairWord x r₁) != L x) <;>
              simp only [hcond, ↓reduceIte, Bool.false_eq_true, List.length_cons] at hr₁ ⊢
            · have hring : (t.length + 1 + 7 * (t.filter fun r₁ => B₁ (pairWord x r₁) != L x).length) *
                  2 ^ Rrem = 1 * 2 ^ Rrem + (t.length + 7 * (t.filter fun r₁ =>
                    B₁ (pairWord x r₁) != L x).length) * 2 ^ Rrem := by ring
              omega
            · have hring : (t.length + 1 + 7 * ((t.filter fun r₁ => B₁ (pairWord x r₁) != L x).length + 1)) *
                  2 ^ Rrem = 8 * 2 ^ Rrem + (t.length + 7 * (t.filter fun r₁ =>
                    B₁ (pairWord x r₁) != L x).length) * 2 ^ Rrem := by ring
              omega
        have htot := hsum_step (wordsOfLen R₁) hper
        rw [wordsOfLen_length] at htot
        have hcoeff : 2 ^ R₁ + 7 * errCount B₁ L R₁ x ≤ 3 * 2 ^ R₁ := by omega
        calc 8 * ((wordsOfLen R₁).flatMap fun r₁ => ((wordsOfLen Rrem).map (r₁ ++ ·)).filter fun r =>
              Bcomb (pairWord x r) != L x).length
            ≤ (2 ^ R₁ + 7 * errCount B₁ L R₁ x) * 2 ^ Rrem := htot
          _ ≤ (3 * 2 ^ R₁) * 2 ^ Rrem := Nat.mul_le_mul_right _ hcoeff
          _ = 3 * 2 ^ (R₁ + Rrem) := by rw [Nat.pow_add]; ring
      have hrat := (errFrac_le_div_iff Bcomb L Rtot x (a := 3) (b := 8) (by decide)).mpr h8
      simpa using hrat
    -- Amplify `3/8 < 1/2` back down to `2^{-2} = 1/4`.
    obtain ⟨B', c', d', hB', herr'⟩ := sch89_bp_error_amplification hMaj (by norm_num) hgap38 2 0
    refine ⟨B', c', d', hB', fun x => ?_⟩
    have hx := herr' x
    simp only [Nat.pow_zero, Nat.mul_one] at hx
    norm_num at hx ⊢; exact hx
  · intro hL
    have hfst : ∀ K, InBP C K → InBP C (fun y => K (fstWord y)) := by
      intro K ⟨B, c, d, hB, herr⟩
      let f : WordProg :=
        ⟨.pair (.fst (.fst .id)) (.takeLen (.polyPad c d (.fst (.fst .id))) (.snd .id)),
         by simp [IsOracleFreeW]⟩
      refine ⟨fun y => B (evalW emptyOracle f.prog y), c, d, hPre B f hB, fun y => ?_⟩
      set R := c * (y.length + 1) ^ d
      set R₀ := c * ((fstWord y).length + 1) ^ d
      have hle : R₀ ≤ R :=
        Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by have := fstWord_length_le y; omega) d)
      have hcnt : errCount (fun z => B (evalW emptyOracle f.prog z)) (fun z => K (fstWord z)) R y =
          errCount B K R₀ (fstWord y) * 2 ^ (R - R₀) := by
        have hsp : R = R₀ + (R - R₀) := (Nat.add_sub_of_le hle).symm
        conv_lhs => rw [hsp]
        unfold errCount
        have heq : ((wordsOfLen (R₀ + (R - R₀))).filter fun r =>
              B (evalW emptyOracle f.prog (pairWord y r)) != K (fstWord y)) =
            ((wordsOfLen (R₀ + (R - R₀))).filter fun r =>
              B (pairWord (fstWord y) (r.take R₀)) != K (fstWord y)) := by
          apply List.filter_congr; intro r _
          simp [f, evalW, R₀]
        rw [heq, filter_wordsOfLen_take_add (fun u => B (pairWord (fstWord y) u) != K (fstWord y))
          R₀ (R - R₀)]
      have h4 := (errFrac_le_div_iff B K R₀ (fstWord y) (a := 1) (b := 4) (by decide)).mp
        (by simpa using herr (fstWord y))
      have h4R : 4 * errCount (fun z => B (evalW emptyOracle f.prog z))
          (fun z => K (fstWord z)) R y ≤ 1 * 2 ^ R := by
        rw [hcnt]
        calc 4 * (errCount B K R₀ (fstWord y) * 2 ^ (R - R₀))
            = (4 * errCount B K R₀ (fstWord y)) * 2 ^ (R - R₀) := by ring
          _ ≤ (1 * 2 ^ R₀) * 2 ^ (R - R₀) := Nat.mul_le_mul_right _ h4
          _ = 1 * 2 ^ R := by rw [Nat.one_mul, Nat.one_mul, ← Nat.pow_add, Nat.add_sub_of_le hle]
      simpa using (errFrac_le_div_iff (fun z => B (evalW emptyOracle f.prog z))
        (fun z => K (fstWord z)) R y (a := 1) (b := 4) (by decide)).mpr h4R
    exact sch89_class_subset_bp hfst hL

/-! ## Section 5: All-Level Generalized Sipser–Lautemann–Babai Shift-Covering -/

/-- Enumerates all `S`-tuples of `R`-bit words. -/
def tuplesOfLen (R : Nat) : Nat → List (List Word)
  | 0 => [[]]
  | S + 1 => (wordsOfLen R).flatMap fun t => (tuplesOfLen R S).map (t :: ·)

/-- Exact cardinality of `tuplesOfLen R S` is `(2 ^ R) ^ S`. -/
@[simp] theorem tuplesOfLen_length (R : Nat) :
    ∀ S : Nat, (tuplesOfLen R S).length = (2 ^ R) ^ S
  | 0 => rfl
  | S + 1 => by
    have hflat : ∀ (l : List Word),
        (l.flatMap fun t => (tuplesOfLen R S).map (t :: ·)).length =
          l.length * (tuplesOfLen R S).length := by
      intro l; induction l with
      | nil => simp
      | cons _ t ih => simp [List.length_append, ih, Nat.succ_mul, Nat.add_comm]
    simp only [tuplesOfLen, hflat, wordsOfLen_length, tuplesOfLen_length R S, Nat.pow_succ,
      Nat.mul_comm]

/-- Membership in `tuplesOfLen R S` characterizes `S`-tuples of `R`-bit words. -/
@[simp] theorem mem_tuplesOfLen_iff (R : Nat) :
    ∀ (S : Nat) (ts : List Word),
      ts ∈ tuplesOfLen R S ↔ ts.length = S ∧ ∀ t ∈ ts, t.length = R
  | 0, ts => by
    simp only [tuplesOfLen, List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨rfl, fun _ h => by cases h⟩
    · rintro ⟨h, _⟩; exact List.eq_nil_of_length_eq_zero h
  | S + 1, ts => by
    simp only [tuplesOfLen, List.mem_flatMap, List.mem_map, mem_wordsOfLen_iff]
    constructor
    · rintro ⟨t, ht, rest, hrest, rfl⟩
      obtain ⟨hl, hm⟩ := (mem_tuplesOfLen_iff R S rest).mp hrest
      refine ⟨by simp [hl], fun u hu => ?_⟩
      rcases List.mem_cons.mp hu with rfl | hu'
      · exact ht
      · exact hm u hu'
    · rintro ⟨hl, hm⟩
      cases ts with
      | nil => simp at hl
      | cons t rest =>
        simp only [List.length_cons, Nat.succ.injEq] at hl
        exact ⟨t, hm t (List.mem_cons_self ..), rest,
          (mem_tuplesOfLen_iff R S rest).mpr ⟨hl, fun u hu => hm u (List.mem_cons_of_mem _ hu)⟩, rfl⟩

private theorem list_filter_any_le_sum {α β : Type} (xs : List α) (f : β → α → Bool) :
    ∀ ys : List β,
      (xs.filter fun x => ys.any fun y => f y x).length ≤
        (ys.map fun y => (xs.filter fun x => f y x).length).sum
  | [] => by simp
  | y :: ys => by
    have ih := list_filter_any_le_sum xs f ys
    have hsplit : ∀ l : List α,
        (l.filter fun x => f y x || ys.any fun z => f z x).length ≤
          (l.filter fun x => f y x).length + (l.filter fun x => ys.any fun z => f z x).length := by
      intro l; induction l with
      | nil => simp
      | cons a t iht =>
        simp only [List.filter_cons]
        cases f y a <;> cases ys.any (fun z => f z a) <;> simp <;> omega
    simp only [List.any_cons, List.map_cons, List.sum_cons]
    exact (hsplit xs).trans (Nat.add_le_add_left ih _)

private theorem exists_of_filter_lt_length {α : Type} {l : List α} {p : α → Bool}
    (h : (l.filter p).length < l.length) : ∃ x ∈ l, p x = false := by
  induction l with
  | nil => simp at h
  | cons a t ih =>
    simp only [List.filter_cons, List.length_cons] at h
    cases hp : p a with
    | false => exact ⟨a, List.mem_cons_self .., hp⟩
    | true =>
      simp only [hp, ↓reduceIte, List.length_cons] at h
      obtain ⟨x, hx, hpx⟩ := ih (by omega)
      exact ⟨x, List.mem_cons_of_mem _ hx, hpx⟩

/-- **Sipser–Lautemann–Babai Shift-Covering Completeness (`exists_covering_shifts`):**
Whenever at most `1/4` of `R`-bit strings fail predicate `P`, there exist `R + 1` shifts
`t₀, ..., t_R ∈ {0,1}^R` whose XOR translates cover all of `{0,1}^R`. -/
theorem exists_covering_shifts (P : Word → Bool) (R : Nat)
    (hbad : 4 * ((wordsOfLen R).filter fun r => !P r).length ≤ 2 ^ R) :
    ∃ ts : List Word, ts.length = R + 1 ∧ (∀ t ∈ ts, t.length = R) ∧
      ∀ r : Word, r.length = R → ∃ t ∈ ts, P (wordXor r t) = true := by
  set b := ((wordsOfLen R).filter fun r => !P r).length
  have hfixed : ∀ (r : Word), r.length = R → ∀ S : Nat,
      ((tuplesOfLen R S).filter fun ts => ts.all fun t => !P (wordXor r t)).length = b ^ S := by
    intro r hr S
    induction S with
    | zero => simp [tuplesOfLen, List.filter]
    | succ S ih =>
      simp only [tuplesOfLen, List.filter_flatMap]
      have hgen : ∀ l : List Word,
          (l.flatMap fun t => ((tuplesOfLen R S).map (t :: ·)).filter fun ts =>
            ts.all fun u => !P (wordXor r u)).length =
          (l.filter fun t => !P (wordXor r t)).length * b ^ S := by
        intro l; induction l with
        | nil => simp
        | cons t rest ihr =>
          simp only [List.flatMap_cons, List.length_append, List.filter_cons, ihr]
          rw [List.filter_map, List.length_map]
          cases ht : !P (wordXor r t) with
          | false =>
            have h0 : ((tuplesOfLen R S).filter ((fun ts => ts.all fun u => !P (wordXor r u)) ∘
                (t :: ·))).length = 0 := by
              have : ((tuplesOfLen R S).filter ((fun ts => ts.all fun u => !P (wordXor r u)) ∘
                  (t :: ·))) = [] :=
                List.filter_eq_nil_iff.mpr fun ts _ => by simp [ht]
              simp [this]
            simp [h0]
          | true =>
            have h1 : ((tuplesOfLen R S).filter ((fun ts => ts.all fun u => !P (wordXor r u)) ∘
                (t :: ·))).length = b ^ S := by
              have : ((tuplesOfLen R S).filter ((fun ts => ts.all fun u => !P (wordXor r u)) ∘
                  (t :: ·))) =
                  (tuplesOfLen R S).filter (fun ts => ts.all fun u => !P (wordXor r u)) := by
                apply List.filter_congr; intro ts _; simp [ht]
              rw [this, ih]
            simp only [h1, ↓reduceIte, List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]
      rw [hgen (wordsOfLen R)]
      have hxor : ((wordsOfLen R).filter fun t => !P (wordXor r t)).length = b := by
        have hcomm : (fun t => !P (wordXor r t)) = (fun t => !P (wordXor t r)) :=
          funext fun t => by rw [wordXor_comm]
        rw [hcomm]; exact filter_wordsOfLen_wordXor (fun u => !P u) hr
      rw [hxor, Nat.pow_succ, Nat.mul_comm]
  have hsum_const : ∀ {α : Type} (l : List α) (c : Nat), (l.map fun _ => c).sum = l.length * c := by
    intro α l c; induction l with
    | nil => simp
    | cons _ t _ => simp [List.map_cons, List.sum_cons, Nat.add_mul, Nat.add_comm]
  have hunion :
      ((tuplesOfLen R (R + 1)).filter fun ts =>
        (wordsOfLen R).any fun r => ts.all fun t => !P (wordXor r t)).length ≤
      2 ^ R * b ^ (R + 1) := by
    have h1 := list_filter_any_le_sum (tuplesOfLen R (R + 1))
      (fun r ts => ts.all fun t => !P (wordXor r t)) (wordsOfLen R)
    have hmap : ((wordsOfLen R).map fun r =>
        ((tuplesOfLen R (R + 1)).filter fun ts => ts.all fun t => !P (wordXor r t)).length) =
        ((wordsOfLen R).map fun _ => b ^ (R + 1)) := by
      apply List.map_congr_left
      intro r hr
      exact hfixed r ((mem_wordsOfLen_iff R r).mp hr) (R + 1)
    rw [hmap, hsum_const, wordsOfLen_length] at h1
    exact h1
  have hlt : 2 ^ R * b ^ (R + 1) < (2 ^ R) ^ (R + 1) := by
    have h4pow : 2 ^ R < 4 ^ (R + 1) := by
      have h2le4 : 2 ^ R ≤ 4 ^ R := Nat.pow_le_pow_left (by decide) R
      have h4pos : 0 < 4 ^ R := Nat.pow_pos (by decide)
      rw [Nat.pow_succ]; omega
    by_cases hb : b = 0
    · rw [hb, Nat.zero_pow (Nat.succ_pos R), Nat.mul_zero]
      exact Nat.pow_pos (Nat.pow_pos (by decide))
    · have hbpos : 0 < b ^ (R + 1) := Nat.pow_pos (Nat.pos_of_ne_zero hb)
      calc 2 ^ R * b ^ (R + 1) < 4 ^ (R + 1) * b ^ (R + 1) := Nat.mul_lt_mul_of_pos_right h4pow hbpos
        _ = (4 * b) ^ (R + 1) := (Nat.mul_pow 4 b (R + 1)).symm
        _ ≤ (2 ^ R) ^ (R + 1) := Nat.pow_le_pow_left hbad (R + 1)
  have hlt_len :
      ((tuplesOfLen R (R + 1)).filter fun ts =>
        (wordsOfLen R).any fun r => ts.all fun t => !P (wordXor r t)).length <
      (tuplesOfLen R (R + 1)).length := by
    rw [tuplesOfLen_length]; exact lt_of_le_of_lt hunion hlt
  obtain ⟨ts, hts_mem, hts_ok⟩ := exists_of_filter_lt_length hlt_len
  obtain ⟨hts_len, hts_w⟩ := (mem_tuplesOfLen_iff R (R + 1) ts).mp hts_mem
  refine ⟨ts, hts_len, hts_w, fun r hr => ?_⟩
  have hr_mem : r ∈ wordsOfLen R := (mem_wordsOfLen_iff R r).mpr hr
  have hall_false : ts.all (fun t => !P (wordXor r t)) = false := by
    by_contra hne
    have htrue : ts.all (fun t => !P (wordXor r t)) = true := by
      cases hval : ts.all (fun t => !P (wordXor r t)) <;> simp_all
    have hany : ((wordsOfLen R).any fun r => ts.all fun t => !P (wordXor r t)) = true :=
      List.any_eq_true.mpr ⟨r, hr_mem, htrue⟩
    rw [hany] at hts_ok; cases hts_ok
  rw [List.all_eq_false] at hall_false
  rcases hall_false with ⟨t, ht, hPt⟩
  exact ⟨t, ht, by cases h : P (wordXor r t) <;> simp_all⟩

/-- **Sipser–Lautemann–Babai Shift-Covering Soundness (`sound_covering_shifts`):**
Whenever `|ts| * |{r : P r}| < 2 ^ R`, every shift family `ts` leaves at least one `r ∈ {0,1}^R`
uncovered (`∀ t ∈ ts, P (wordXor r t) = false`). -/
theorem sound_covering_shifts (P : Word → Bool) (R : Nat) (ts : List Word)
    (hts : ∀ t ∈ ts, t.length = R)
    (hgood : ts.length * ((wordsOfLen R).filter P).length < 2 ^ R) :
    ∃ r : Word, r.length = R ∧ ∀ t ∈ ts, P (wordXor r t) = false := by
  have hunion := list_filter_any_le_sum (wordsOfLen R) (fun t r => P (wordXor r t)) ts
  have hmap : (ts.map fun t => ((wordsOfLen R).filter fun r => P (wordXor r t)).length) =
      (ts.map fun _ => ((wordsOfLen R).filter P).length) := by
    apply List.map_congr_left
    intro t ht
    exact filter_wordsOfLen_wordXor P (hts t ht)
  have hsum_const : ∀ {α : Type} (l : List α) (c : Nat), (l.map fun _ => c).sum = l.length * c := by
    intro α l c; induction l with
    | nil => simp
    | cons _ t _ => simp [List.map_cons, List.sum_cons, Nat.add_mul, Nat.add_comm]
  rw [hmap, hsum_const] at hunion
  have hlt : ((wordsOfLen R).filter fun r => ts.any fun t => P (wordXor r t)).length <
      (wordsOfLen R).length := by
    rw [wordsOfLen_length]; exact lt_of_le_of_lt hunion hgood
  obtain ⟨r, hr_mem, hr_ok⟩ := exists_of_filter_lt_length hlt
  refine ⟨r, (mem_wordsOfLen_iff R r).mp hr_mem, fun t ht => ?_⟩
  by_contra hne
  have hPt : P (wordXor r t) = true := by cases h : P (wordXor r t) <;> simp_all
  have hany : (ts.any fun t => P (wordXor r t)) = true := List.any_eq_true.mpr ⟨t, ht, hPt⟩
  rw [hany] at hr_ok; cases hr_ok

private theorem shift_bound_lt_two_pow (K D n : Nat) :
    let cQ := 2 * K + 2 * D + 10
    K * (cQ + 1) * (n + 1) ^ D + 1 < 2 ^ (cQ * (n + 1)) := by
  intro cQ
  have hlin : ∀ m : Nat, 2 * m + 11 < 2 ^ (m + 4) := by
    intro m; induction m with
    | zero => decide
    | succ m ih =>
      have : 2 ^ (m + 1 + 4) = 2 * 2 ^ (m + 4) := by rw [Nat.add_right_comm, Nat.pow_succ]; ring
      omega
  have hpow_n : ∀ m : Nat, m + 1 ≤ 2 ^ (m + 1) := by
    intro m; induction m with
    | zero => decide
    | succ m ih => rw [Nat.pow_succ]; omega
  have hK : K + 1 ≤ 2 ^ (K + 1) := hpow_n K
  have hcQ : cQ + 1 < 2 ^ (K + D + 4) := by
    have := hlin (K + D)
    dsimp only [cQ]; omega
  have hnD : (n + 1) ^ D ≤ 2 ^ (D * (n + 1)) := by
    calc (n + 1) ^ D ≤ (2 ^ (n + 1)) ^ D := Nat.pow_le_pow_left (hpow_n n) D
      _ = 2 ^ (D * (n + 1)) := by rw [← Nat.pow_mul, Nat.mul_comm]
  have hexp : (K + 1) + (K + D + 4) + D * (n + 1) ≤ cQ * (n + 1) := by
    have h1 : 1 ≤ n + 1 := Nat.succ_pos n
    have hmul : (2 * K + D + 5) * 1 ≤ (2 * K + D + 5) * (n + 1) := Nat.mul_le_mul_left _ h1
    dsimp only [cQ]
    have hring : (2 * K + 2 * D + 10) * (n + 1) =
        (2 * K + D + 5) * (n + 1) + D * (n + 1) + 5 * (n + 1) := by ring
    omega
  have hprod : K * (cQ + 1) * (n + 1) ^ D + 1 ≤ (K + 1) * (cQ + 1) * (n + 1) ^ D := by
    have hpos1 : 1 ≤ (cQ + 1) * (n + 1) ^ D :=
      Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (Nat.succ_pos _))
    have hring : (K + 1) * (cQ + 1) * (n + 1) ^ D =
        K * (cQ + 1) * (n + 1) ^ D + (cQ + 1) * (n + 1) ^ D := by ring
    omega
  calc K * (cQ + 1) * (n + 1) ^ D + 1
      ≤ (K + 1) * (cQ + 1) * (n + 1) ^ D := hprod
    _ < 2 ^ (K + 1) * 2 ^ (K + D + 4) * 2 ^ (D * (n + 1)) := by
        have hlt1 : (K + 1) * (cQ + 1) < 2 ^ (K + 1) * 2 ^ (K + D + 4) :=
          Nat.mul_lt_mul_of_le_of_lt hK hcQ (Nat.pow_pos (by decide))
        calc (K + 1) * (cQ + 1) * (n + 1) ^ D
            < (2 ^ (K + 1) * 2 ^ (K + D + 4)) * (n + 1) ^ D :=
              Nat.mul_lt_mul_of_pos_right hlt1 (Nat.pow_pos (Nat.succ_pos n))
          _ ≤ (2 ^ (K + 1) * 2 ^ (K + D + 4)) * 2 ^ (D * (n + 1)) :=
              Nat.mul_le_mul_left _ hnD
    _ = 2 ^ ((K + 1) + (K + D + 4) + D * (n + 1)) := by
        rw [← Nat.pow_add 2 (K + 1) (K + D + 4), ← Nat.pow_add 2 ((K + 1) + (K + D + 4)) (D * (n + 1))]
    _ ≤ 2 ^ (cQ * (n + 1)) := Nat.pow_le_pow_right (by decide) hexp

private def shiftCoverProg (p : OracleBoolProg) (k' cR dR cp dp : Nat) : OracleBoolProg :=
  let eBase : OracleWordProg := peelPairs k'
  let eXU : OracleWordProg := .fst eBase
  let eU : OracleWordProg := .snd eBase
  let eX : OracleWordProg := .fst eXU
  let eR : OracleWordProg := .polyPad cR dR eX
  let eS : OracleWordProg := .append eR (.const [true])
  let eRword : OracleWordProg := .fst eU
  let eLenCheck : OracleBoolProg := .and (.leLen eRword eR) (.leLen eR eRword)
  let eBaseJ : OracleWordProg := .fst .id
  let eXUJ : OracleWordProg := .fst eBaseJ
  let eUJ : OracleWordProg := .snd eBaseJ
  let eXJ : OracleWordProg := .fst eXUJ
  let eTListJ : OracleWordProg := .snd eXUJ
  let eRJ : OracleWordProg := .polyPad cR dR eXJ
  let eShiftJ : OracleWordProg := .takeLen eRJ (.append (.nthEntry eTListJ (.snd .id)) eRJ)
  let eXorJ : OracleWordProg := .pair eXJ (.wordXor (.fst eUJ) eShiftJ)
  let eMJ : OracleWordProg := .polyPad cp dp eXorJ
  let eZ0 : OracleWordProg := .pair eXorJ (.takeLen eMJ (.nthEntry (.snd eUJ) (.snd .id)))
  bImp eLenCheck (anyRange eS (.comp p (unpackNthFoldWithJ eZ0 eMJ k')))

private theorem evalB_shiftCoverProg (O : Word → Bool) (p : OracleBoolProg)
    (k' cR dR cp dp : Nat) (x tList u : Word) (Ws : List Word) (hWs : Ws.length = k') :
    let R := cR * (x.length + 1) ^ dR
    let sh : Nat → Word := fun j => ((nthWord tList j) ++ List.replicate R true).take R
    let zj : Nat → Word := fun j => pairWord x (wordXor (fstWord u) (sh j))
    let mj : Nat → Nat := fun j => cp * ((zj j).length + 1) ^ dp
    evalB O (shiftCoverProg p k' cR dR cp dp) (foldPairs (pairWord (pairWord x tList) u) Ws) = true ↔
      ((fstWord u).length = R → ∃ j < R + 1,
        evalB O p (foldPairs (pairWord (zj j) ((nthWord (sndWord u) j).take (mj j)))
          (Ws.map fun W => (nthWord W j).take (mj j))) = true) := by
  intro R sh zj mj
  set base := pairWord (pairWord x tList) u
  have hpeel := evalW_peelPairs O k' base Ws hWs
  unfold shiftCoverProg
  dsimp only
  set eBase := peelPairs k'
  set eXU := OracleWordProg.fst eBase
  set eU := OracleWordProg.snd eBase
  set eX := OracleWordProg.fst eXU
  set eR := OracleWordProg.polyPad cR dR eX
  set eS := OracleWordProg.append eR (.const [true])
  set eRword := OracleWordProg.fst eU
  set eLenCheck := OracleBoolProg.and (.leLen eRword eR) (.leLen eR eRword)
  set eBaseJ := OracleWordProg.fst .id
  set eXUJ := OracleWordProg.fst eBaseJ
  set eUJ := OracleWordProg.snd eBaseJ
  set eXJ := OracleWordProg.fst eXUJ
  set eTListJ := OracleWordProg.snd eXUJ
  set eRJ := OracleWordProg.polyPad cR dR eXJ
  set eShiftJ := OracleWordProg.takeLen eRJ (.append (.nthEntry eTListJ (.snd .id)) eRJ)
  set eXorJ := OracleWordProg.pair eXJ (.wordXor (.fst eUJ) eShiftJ)
  set eMJ := OracleWordProg.polyPad cp dp eXorJ
  set eZ0 := OracleWordProg.pair eXorJ (.takeLen eMJ (.nthEntry (.snd eUJ) (.snd .id)))
  have hlen_ev : evalB O eLenCheck (foldPairs base Ws) = decide ((fstWord u).length = R) := by
    simp only [eLenCheck, eRword, eR, eX, eU, eXU, eBase, evalB, evalW, hpeel, base,
      fstWord_pairWord, sndWord_pairWord, List.length_replicate, R]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  have hSlen : (evalW O eS (foldPairs base Ws)).length = R + 1 := by
    simp only [eS, eR, eX, eXU, eBase, evalW, hpeel, base, fstWord_pairWord,
      List.length_append, List.length_replicate, List.length_singleton, R]
  have hany_ev : evalB O (anyRange eS (.comp p (unpackNthFoldWithJ eZ0 eMJ k')))
      (foldPairs base Ws) = true ↔
      ∃ j < R + 1, evalB O p (foldPairs (pairWord (zj j) ((nthWord (sndWord u) j).take (mj j)))
        (Ws.map fun W => (nthWord W j).take (mj j))) = true := by
    simp only [evalB_anyRange, hSlen, List.any_eq_true, List.mem_range]
    refine exists_congr fun j => and_congr_right fun _ => ?_
    have hunp := evalW_unpackNthFoldWithJ O eZ0 eMJ k' base (List.replicate j true) Ws hWs
    have hz0_ev : evalW O eZ0 (pairWord base (List.replicate j true)) =
        pairWord (zj j) ((nthWord (sndWord u) j).take (mj j)) := by
      simp only [eZ0, eXorJ, eShiftJ, eMJ, eRJ, eTListJ, eXJ, eUJ, eXUJ, eBaseJ, evalW, base,
        fstWord_pairWord, sndWord_pairWord, List.length_replicate, zj, mj, sh, R]
    have hm_ev : (evalW O eMJ (pairWord base (List.replicate j true))).length = mj j := by
      simp only [eMJ, eXorJ, eShiftJ, eRJ, eTListJ, eXJ, eUJ, eXUJ, eBaseJ, evalW, base,
        fstWord_pairWord, sndWord_pairWord, List.length_replicate, zj, mj, sh, R]
    simp only [evalB, hunp, hz0_ev, hm_ev, List.length_replicate]
  simp only [evalB_bImp, hlen_ev, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, hany_ev]
  tauto

/-- **All-Level Sipser–Lautemann–Babai Shift-Covering (`sch89_bp_pi_in_sigma_next`):**
For every level `k ≥ 1` and every oracle `O`, `BP · Π_k^{P, O} ⊆ Σ_{k+1}^{P, O}`. -/
theorem sch89_bp_pi_in_sigma_next (k : Nat) (hk : 1 ≤ k) (O L : Word → Bool)
    (hL : InBP (InPiP k O) L) : InSigmaP (k + 1) O L := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rcases hL with ⟨B₀, cR₀, dR₀, hB₀, herr₀⟩
  -- Amplify `B₀ ∈ Π_{k'+1}^{P, O}` via `sch89_bp_polygap_amplification` with `G = 2`, `dQ = 1`.
  set K := 16 * cR₀ + cR₀ + 1
  set D := dR₀ + 1
  set cQ := 2 * K + 2 * D + 10
  have hgap2 : ∀ x : Word,
      let G := 1 * (x.length + 1) ^ 0 + 1
      errFrac B₀ L (cR₀ * (x.length + 1) ^ dR₀) x ≤ (1 / 2 : ℚ) - (1 : ℚ) / ((2 * G : Nat) : ℚ) := by
    intro x; dsimp only; norm_num; exact herr₀ x
  -- Extract the exact monomial `c' = (16 * cQ + 1) * cR₀`, `d' = 1 + dR₀` from `polyMajLang`.
  obtain ⟨B, cR, dR, hB, herr⟩ : ∃ (B : Word → Bool) (cR dR : Nat), InPiP (k' + 1) O B ∧
      ∀ x : Word,
        4 * errCount B L (cR * (x.length + 1) ^ dR) x ≤ 2 ^ (cR * (x.length + 1) ^ dR) ∧
        (cR * (x.length + 1) ^ dR + 1) * errCount B L (cR * (x.length + 1) ^ dR) x <
          2 ^ (cR * (x.length + 1) ^ dR) := by
    -- Run amplification directly with `cH = 8 * cQ`, `dH = 1`, `cR_new = (16 * cQ + 1) * cR₀`, `dR_new = 1 + dR₀`.
    set cH := 8 * cQ
    set Bmaj := polyMajLang B₀ cR₀ dR₀ cH 1
    have hBmaj : InPiP (k' + 1) O Bmaj :=
      sch89_inPiP_closedUnderPolyMaj (k' + 1) O B₀ cR₀ dR₀ cH 1 hB₀
    set cR := (2 * cH + 1) * cR₀
    set dR := 1 + dR₀
    refine ⟨Bmaj, cR, dR, hBmaj, fun x => ?_⟩
    set R₀ := cR₀ * (x.length + 1) ^ dR₀
    set T := cQ * (x.length + 1)
    set H := cH * (x.length + 1)
    set Ruse := (2 * H + 1) * R₀
    set Rtot := cR * (x.length + 1) ^ dR
    have hbias : 2 * 2 * errCount B₀ L R₀ x ≤ (2 - 1) * 2 ^ R₀ := by
      have := (errFrac_le_div_iff B₀ L R₀ x (a := 1) (b := 4) (by decide)).mp (by simpa using herr₀ x)
      omega
    have htail := majority_amp_tail_bound (fun u => B₀ (pairWord x u) != L x) (G := 2)
      (by decide) R₀ T hbias
    have hH_eq : H = 2 * 2 ^ 2 * T := by dsimp only [H, cH, T]; ring
    have hRle : Ruse ≤ Rtot := by
      dsimp only [Ruse, Rtot, cR, dR, H, R₀]
      rw [Nat.pow_add, Nat.pow_one]
      have hstep : 2 * (cH * (x.length + 1)) + 1 ≤ (2 * cH + 1) * (x.length + 1) := by
        have : (2 * cH + 1) * (x.length + 1) = 2 * (cH * (x.length + 1)) + (x.length + 1) := by ring
        omega
      calc (2 * (cH * (x.length + 1)) + 1) * (cR₀ * (x.length + 1) ^ dR₀)
          ≤ ((2 * cH + 1) * (x.length + 1)) * (cR₀ * (x.length + 1) ^ dR₀) :=
            Nat.mul_le_mul_right _ hstep
        _ = (2 * cH + 1) * cR₀ * ((x.length + 1) * (x.length + 1) ^ dR₀) := by ring
    have hdep : ∀ r : Word, Bmaj (pairWord x r) = Bmaj (pairWord x (r.take Ruse)) := by
      intro r
      simp only [Bmaj, polyMajLang, fstWord_pairWord, sndWord_pairWord, Nat.pow_one]
      congr 1; congr 1
      apply List.countP_congr; intro j hj
      have hj' : j < 2 * H + 1 := List.mem_range.mp hj
      have hjb : (j + 1) * R₀ ≤ Ruse := Nat.mul_le_mul_right R₀ (by omega)
      have hslice : sliceBlock (r.take Ruse) R₀ j = sliceBlock r R₀ j := by
        unfold sliceBlock
        rw [List.drop_take, List.take_take, Nat.min_eq_left (by rw [Nat.succ_mul] at hjb; omega)]
      rw [hslice]
    have hpad_cnt : errCount Bmaj L Rtot x = errCount Bmaj L Ruse x * 2 ^ (Rtot - Ruse) := by
      have hsp : Rtot = Ruse + (Rtot - Ruse) := (Nat.add_sub_of_le hRle).symm
      conv_lhs => rw [hsp]
      unfold errCount
      have hfilt : ((wordsOfLen (Ruse + (Rtot - Ruse))).filter fun r => Bmaj (pairWord x r) != L x) =
          ((wordsOfLen (Ruse + (Rtot - Ruse))).filter fun r =>
            Bmaj (pairWord x (r.take Ruse)) != L x) := by
        apply List.filter_congr; intro r _; rw [hdep r]
      rw [hfilt, filter_wordsOfLen_take_add (fun u => Bmaj (pairWord x u) != L x) Ruse (Rtot - Ruse)]
    have herr_use : 2 ^ T * errCount Bmaj L Ruse x ≤ 2 ^ Ruse := by
      have hec := errCount_polyMajLang B₀ L cR₀ dR₀ cH 1 x
      simp only [Nat.pow_one] at hec
      rw [hec]; simpa only [← hH_eq] using htail
    have herr_tot : 2 ^ T * errCount Bmaj L Rtot x ≤ 2 ^ Rtot := by
      rw [hpad_cnt]
      calc 2 ^ T * (errCount Bmaj L Ruse x * 2 ^ (Rtot - Ruse))
          = (2 ^ T * errCount Bmaj L Ruse x) * 2 ^ (Rtot - Ruse) := by ring
        _ ≤ 2 ^ Ruse * 2 ^ (Rtot - Ruse) := Nat.mul_le_mul_right _ herr_use
        _ = 2 ^ Rtot := by rw [← Nat.pow_add, Nat.add_sub_of_le hRle]
    have h4le : 4 ≤ 2 ^ T := by
      have h2leT : 2 ≤ T := by
        have hcQ10 : 10 ≤ cQ := by dsimp only [cQ]; omega
        have hx1 : 1 ≤ x.length + 1 := Nat.succ_pos _
        dsimp only [T]; nlinarith
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ T := Nat.pow_le_pow_right (by decide) h2leT
    have hRtot_lt : Rtot + 1 < 2 ^ T := by
      have hsb := shift_bound_lt_two_pow K D x.length
      have hle_lhs : Rtot + 1 ≤ K * (cQ + 1) * (x.length + 1) ^ D + 1 := by
        have h1 : (2 * cH + 1) * cR₀ ≤ K * (cQ + 1) := by
          dsimp only [cH, K]
          have hring : (16 * cR₀ + cR₀ + 1) * (cQ + 1) =
              16 * cQ * cR₀ + cR₀ + (cQ * cR₀ + 16 * cR₀ + cQ + 1) := by ring
          have hring2 : (2 * (8 * cQ) + 1) * cR₀ = 16 * cQ * cR₀ + cR₀ := by ring
          omega
        have hpow : dR = D := by dsimp only [dR, D]; omega
        dsimp only [Rtot, cR]; rw [hpow]
        have := Nat.mul_le_mul_right ((x.length + 1) ^ D) h1
        omega
      exact lt_of_le_of_lt hle_lhs hsb
    refine ⟨(Nat.mul_le_mul_right _ h4le).trans herr_tot, ?_⟩
    by_cases he : errCount Bmaj L Rtot x = 0
    · rw [he, Nat.mul_zero]; exact Nat.pow_pos (by decide)
    · exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hRtot_lt (Nat.pos_of_ne_zero he)) herr_tot
  -- Now unpack `B ∈ Π_{k'+1}^{P, O}` and build the `Σ_{k'+2}^{P, O}` program!
  rcases hB with ⟨p, cp, dp, hp⟩
  set cM := cp * (2 + cR + 2) ^ dp
  set dM := max 1 dR * dp
  set cS := cR + 1
  set cBnd := cS * (2 * cR + 1) + 2 * cR + cS * (2 * cM + 1) + 1
  set dBnd := dR + max dR dM
  -- In `Σ_{k'+2}^{P, O}`, block 1 is `∃ tList`, block 2 is `∀ u` (`u = pairWord r W_0`),
  -- followed by `k'` alternating blocks `Ws` starting with `∃`.
  refine ⟨shiftCoverProg p k' cR dR cp dp, cBnd, dBnd, fun x => ?_⟩
  set R := cR * (x.length + 1) ^ dR
  set S := R + 1
  set M := cM * (x.length + 1) ^ dM
  set Bnd := cBnd * (x.length + 1) ^ dBnd
  have h1R : 1 ≤ (x.length + 1) ^ dR := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have h1B : 1 ≤ (x.length + 1) ^ dBnd := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hS_le : S ≤ cS * (x.length + 1) ^ dR := by dsimp only [S, R, cS]; nlinarith
  have hS2R_le : S * (2 * R + 1) ≤ (cS * (2 * cR + 1)) * (x.length + 1) ^ dBnd := by
    have h2R : 2 * R + 1 ≤ (2 * cR + 1) * (x.length + 1) ^ dR := by dsimp only [R]; nlinarith
    calc S * (2 * R + 1) ≤ (cS * (x.length + 1) ^ dR) * ((2 * cR + 1) * (x.length + 1) ^ dR) :=
          Nat.mul_le_mul hS_le h2R
      _ = (cS * (2 * cR + 1)) * (x.length + 1) ^ (dR + dR) := by rw [Nat.pow_add]; ring
      _ ≤ (cS * (2 * cR + 1)) * (x.length + 1) ^ dBnd :=
          poly_mono_deg (Nat.add_le_add_left (Nat.le_max_left dR dM) dR)
  have hS2M_le : S * (2 * M + 1) ≤ (cS * (2 * cM + 1)) * (x.length + 1) ^ dBnd := by
    have h1M : 1 ≤ (x.length + 1) ^ dM := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have h2M : 2 * M + 1 ≤ (2 * cM + 1) * (x.length + 1) ^ dM := by dsimp only [M]; nlinarith
    calc S * (2 * M + 1) ≤ (cS * (x.length + 1) ^ dR) * ((2 * cM + 1) * (x.length + 1) ^ dM) :=
          Nat.mul_le_mul hS_le h2M
      _ = (cS * (2 * cM + 1)) * (x.length + 1) ^ (dR + dM) := by rw [Nat.pow_add]; ring
      _ ≤ (cS * (2 * cM + 1)) * (x.length + 1) ^ dBnd :=
          poly_mono_deg (Nat.add_le_add_left (Nat.le_max_right dR dM) dR)
  have hR_Bnd : R ≤ cR * (x.length + 1) ^ dBnd :=
    poly_mono_deg (Nat.le_add_right dR (max dR dM))
  have hdistBnd : Bnd = (cS * (2 * cR + 1)) * (x.length + 1) ^ dBnd +
      2 * (cR * (x.length + 1) ^ dBnd) + (cS * (2 * cM + 1)) * (x.length + 1) ^ dBnd +
      (x.length + 1) ^ dBnd := by dsimp only [Bnd, cBnd]; ring
  have hS2R_le_Bnd : S * (2 * R + 1) ≤ Bnd := by omega
  have hS2M_le_Bnd : S * (2 * M + 1) ≤ Bnd := by omega
  have hpair_u_le : ∀ r W0 : Word, r.length = R → W0.length ≤ S * (2 * M + 1) →
      (pairWord r W0).length ≤ Bnd := by
    intro r W0 hr hW0; simp only [pairWord_length, hr]; omega
  -- Helper: canonical `R`-bit shift extracted from `tList` at index `j`.
  let sh : Word → Nat → Word := fun tList j => ((nthWord tList j) ++ List.replicate R true).take R
  have hsh_len : ∀ tList j, (sh tList j).length = R := fun tList j => by
    simp only [sh, List.length_take, List.length_append, List.length_replicate]; omega
  have hsh_enc : ∀ (ts : List Word), (∀ t ∈ ts, t.length = R) → ∀ j < ts.length,
      sh (encodeWordList ts) j = ts.getD j [] := by
    intro ts hts j hj
    have hmem : ts.getD j [] ∈ ts := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
      exact List.getElem_mem hj
    have hlen : (ts.getD j []).length = R := hts _ hmem
    simp only [sh, nthWord, decodeWordList_encodeWordList]
    rw [List.take_append_of_le_length (le_of_eq hlen.symm), ← hlen, List.take_length]
  -- Evaluate the inner `k'`-block quantifier expression for fixed `tList` and `u`.
  have hinner_iff : ∀ tList u : Word,
      evalAlt O (shiftCoverProg p k' cR dR cp dp) Bnd k' true (pairWord (pairWord x tList) u) ↔
        ((fstWord u).length = R →
          ∃ j < S,
            let z := pairWord x (wordXor (fstWord u) (sh tList j))
            let m := cp * (z.length + 1) ^ dp
            evalAlt O p m k' true (pairWord z ((nthWord (sndWord u) j).take m))) := by
    intro tList u
    set base := pairWord (pairWord x tList) u
    have hA := evalAlt_iff_evalAltList O (shiftCoverProg p k' cR dR cp dp) Bnd base k' true []
    rw [show foldPairs base [] = base from rfl] at hA
    rw [hA]
    let zj : Nat → Word := fun j => pairWord x (wordXor (fstWord u) (sh tList j))
    let mj : Nat → Nat := fun j => cp * ((zj j).length + 1) ^ dp
    have hmj : ∀ j < S, mj j ≤ M := by
      intro j _
      have h1D : 1 ≤ (x.length + 1) ^ max 1 dR := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hxD : x.length ≤ (x.length + 1) ^ max 1 dR := by
        have : x.length + 1 ≤ (x.length + 1) ^ max 1 dR := by
          simpa using Nat.pow_le_pow_right (Nat.succ_pos x.length) (Nat.le_max_left 1 dR)
        omega
      have hRD : R ≤ cR * (x.length + 1) ^ max 1 dR := poly_mono_deg (Nat.le_max_right 1 dR)
      have hzj : (zj j).length ≤ (2 + cR + 1) * (x.length + 1) ^ max 1 dR := by
        simp only [zj, pairWord_length, wordXor_length, hsh_len]
        have : min (fstWord u).length R ≤ R := Nat.min_le_right _ _
        nlinarith
      exact poly_comp_le hzj
    have hstep1 : evalAltList (fun ws =>
          evalB O (shiftCoverProg p k' cR dR cp dp) (foldPairs base ws) = true) Bnd k' true [] ↔
        evalAltList (fun Ws => (fstWord u).length = R → ∃ j < S,
          evalB O p (foldPairs (pairWord (zj j) ((nthWord (sndWord u) j).take (mj j)))
            (Ws.map fun W => (nthWord W j).take (mj j))) = true) Bnd k' true [] :=
      evalAltList_len_congr k' true [] fun Ws hWs =>
        evalB_shiftCoverProg O p k' cR dR cp dp x tList u Ws (by simpa using hWs)
    rw [hstep1, evalAltList_const_imp]
    apply imp_congr_right
    intro _
    have hstep := exists_range_evalAltList_iff S M Bnd hS2M_le_Bnd mj hmj (fun j ws =>
      evalB O p (foldPairs (pairWord (zj j) ((nthWord (sndWord u) j).take (mj j))) ws) = true)
      k' true []
    simp only [List.map_nil] at hstep
    rw [← hstep]
    refine exists_congr fun j => and_congr_right fun _ => ?_
    have hev := evalAlt_iff_evalAltList O p (mj j)
      (pairWord (zj j) ((nthWord (sndWord u) j).take (mj j))) k' true []
    rw [show foldPairs (pairWord (zj j) ((nthWord (sndWord u) j).take (mj j))) [] =
      pairWord (zj j) ((nthWord (sndWord u) j).take (mj j)) from rfl] at hev
    exact hev.symm
  -- Combine `hinner_iff` with `exists_covering_shifts` & `sound_covering_shifts`!
  simp only [evalAlt, hinner_iff]
  constructor
  · rintro ⟨tList, _, hall⟩
    by_contra hLfalse
    have hLx : L x = false := by cases h : L x <;> simp_all
    let ts : List Word := (List.range S).map (sh tList)
    have hts_len : ts.length = S := by simp [ts]
    have hts_w : ∀ t ∈ ts, t.length = R := by
      intro t ht; rcases List.mem_map.mp ht with ⟨j, _, rfl⟩; exact hsh_len tList j
    have hgood : ts.length * ((wordsOfLen R).filter fun r => B (pairWord x r)).length < 2 ^ R := by
      have hcnt : ((wordsOfLen R).filter fun r => B (pairWord x r)).length = errCount B L R x := by
        unfold errCount; congr 1; apply List.filter_congr; intro r _
        simp [hLx]
      rw [hts_len, hcnt]; exact (herr x).2
    obtain ⟨r, hr_len, hr_none⟩ := sound_covering_shifts (fun u => B (pairWord x u)) R ts hts_w hgood
    -- For every `j < S`, `B (pairWord x (r ⊕ sh tList j)) = false`, so there is a refuting `w_j`!
    have hcounter : ∀ j < S, ∃ w : Word,
        w.length ≤ cp * ((pairWord x (wordXor r (sh tList j))).length + 1) ^ dp ∧
        ¬ evalAlt O p (cp * ((pairWord x (wordXor r (sh tList j))).length + 1) ^ dp) k' true
            (pairWord (pairWord x (wordXor r (sh tList j))) w) := by
      intro j hj
      have hBj : B (pairWord x (wordXor r (sh tList j))) = false :=
        hr_none (sh tList j) (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
      have hnot : ¬ evalAlt O p (cp * ((pairWord x (wordXor r (sh tList j))).length + 1) ^ dp)
          (k' + 1) false (pairWord x (wordXor r (sh tList j))) := by
        rw [hp]; simp [hBj]
      simp only [evalAlt] at hnot
      rw [Classical.not_forall] at hnot
      rcases hnot with ⟨w, hw⟩
      rw [Classical.not_imp] at hw
      exact ⟨w, hw.1, hw.2⟩
    choose w hw hnotP using hcounter
    let ws : List Word := (List.range S).map fun j => if hj : j < S then w j hj else []
    let W0 : Word := encodeWordList ws
    have hW0_len : W0.length ≤ S * (2 * M + 1) := by
      have h1D : 1 ≤ (x.length + 1) ^ max 1 dR := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hxD : x.length ≤ (x.length + 1) ^ max 1 dR := by
        have : x.length + 1 ≤ (x.length + 1) ^ max 1 dR := by
          simpa using Nat.pow_le_pow_right (Nat.succ_pos x.length) (Nat.le_max_left 1 dR)
        omega
      have hRD : R ≤ cR * (x.length + 1) ^ max 1 dR := poly_mono_deg (Nat.le_max_right 1 dR)
      have h := encodeWordList_length_le (M := M) (ws := ws) (fun v hv => by
        rcases List.mem_map.mp hv with ⟨j, hj, rfl⟩
        have hj' := List.mem_range.mp hj
        simp only [hj', ↓reduceDIte]
        have hzj : (pairWord x (wordXor r (sh tList j))).length ≤
            (2 + cR + 1) * (x.length + 1) ^ max 1 dR := by
          simp only [pairWord_length, wordXor_length, hr_len, hsh_len, Nat.min_self]; nlinarith
        exact (hw j hj').trans (poly_comp_le hzj))
      simpa [W0, ws] using h
    have hcontra := hall (pairWord r W0) (hpair_u_le r W0 hr_len hW0_len)
      (by simpa only [fstWord_pairWord] using hr_len)
    rcases hcontra with ⟨j, hj, hgood_j⟩
    simp only [fstWord_pairWord, sndWord_pairWord] at hgood_j
    have htake : (nthWord W0 j).take
        (cp * ((pairWord x (wordXor r (sh tList j))).length + 1) ^ dp) = w j hj := by
      simp only [W0, nthWord, decodeWordList_encodeWordList, ws, List.getD_eq_getElem?_getD,
        List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.getD_some,
        hj, ↓reduceDIte, List.take_of_length_le (hw j hj)]
    rw [htake] at hgood_j
    exact hnotP j hj hgood_j
  · intro hLx
    have hbad : 4 * ((wordsOfLen R).filter fun r => !B (pairWord x r)).length ≤ 2 ^ R := by
      have hcnt : ((wordsOfLen R).filter fun r => !B (pairWord x r)).length = errCount B L R x := by
        unfold errCount; congr 1; apply List.filter_congr; intro r _
        simp [hLx]
      rw [hcnt]; exact (herr x).1
    obtain ⟨ts, hts_len, hts_w, hcov⟩ := exists_covering_shifts (fun u => B (pairWord x u)) R hbad
    refine ⟨encodeWordList ts, ?_, fun u _ hr => ?_⟩
    · exact (encodeWordList_length_le (M := R) (ws := ts)
        (fun t ht => le_of_eq (hts_w t ht))).trans (by simpa [hts_len, S] using hS2R_le_Bnd)
    · obtain ⟨t, ht_mem, hBt⟩ := hcov (fstWord u) hr
      obtain ⟨j, hj_lt, rfl⟩ := List.getElem_of_mem ht_mem
      have hjS : j < S := by omega
      have hsh_eq : sh (encodeWordList ts) j = ts[j] := by
        rw [hsh_enc ts hts_w j hj_lt]
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_lt]
      refine ⟨j, hjS, ?_⟩
      rw [hsh_eq]
      have hpi := (hp (pairWord x (wordXor (fstWord u) ts[j]))).mpr hBt
      simp only [evalAlt] at hpi
      exact hpi _ (by simp)

/-- **All-Level Sipser–Lautemann–Babai Dual (`sch89_bp_sigma_in_pi_next`):**
For every level `k ≥ 1` and every oracle `O`, `BP · Σ_k^{P, O} ⊆ Π_{k+1}^{P, O}`. -/
theorem sch89_bp_sigma_in_pi_next (k : Nat) (hk : 1 ≤ k) (O L : Word → Bool)
    (hL : InBP (InSigmaP k O) L) : InPiP (k + 1) O L := by
  rw [inPiP_iff_compl_inSigmaP]
  rcases hL with ⟨B, c, d, hB, herr⟩
  have hcomp : InBP (InPiP k O) (fun x => !L x) :=
    ⟨fun y => !B y, c, d, (inSigmaP_iff_compl_inPiP k O B).mp hB,
      fun x => by simpa [errFrac, errCount_compl] using herr x⟩
  exact sch89_bp_pi_in_sigma_next k hk O (fun x => !L x) hcomp

/-- **Uniform Sipser–Lautemann Inclusion (`sch89_bpp_in_sigma2_inter_pi2`):**
`BPP^O ⊆ Σ_2^{P, O} ∩ Π_2^{P, O}` as the `k = 0 → 1` corollary of `sch89_bp_pi_in_sigma_next`
and `sch89_bp_sigma_in_pi_next`. -/
theorem sch89_bpp_in_sigma2_inter_pi2 (O L : Word → Bool) (hL : InBPP O L) :
    InSigmaP 2 O L ∧ InPiP 2 O L :=
  ⟨sch89_bp_pi_in_sigma_next 1 (Nat.le_refl 1) O L (inBPP_subset_inCoAM hL),
   sch89_bp_sigma_in_pi_next 1 (Nat.le_refl 1) O L (inBPP_subset_inAM hL)⟩

/-- **Babai–Moran Inclusion (`sch89_am_in_pi2`):** `AM^O ⊆ Π_2^{P, O}` (`k = 1`). -/
theorem sch89_am_in_pi2 (O L : Word → Bool) (hL : InAM O L) : InPiP 2 O L :=
  sch89_bp_sigma_in_pi_next 1 (Nat.le_refl 1) O L hL

/-- **Dual Babai–Moran Inclusion (`sch89_coam_in_sigma2`):** `co-AM^O ⊆ Σ_2^{P, O}` (`k = 1`). -/
theorem sch89_coam_in_sigma2 (O L : Word → Bool) (hL : InCoAM O L) : InSigmaP 2 O L :=
  sch89_bp_pi_in_sigma_next 1 (Nat.le_refl 1) O L hL

/-- Uniform all-`k : ℕ` shift-covering: `BP · Σ_k^{P, O} ⊆ Π_{max 2 (k + 1)}^{P, O}`
(subsuming `BPP ⊆ Π_2^P` at `k = 0` and `BP · Σ_k^P ⊆ Π_{k+1}^P` for all `k ≥ 1`). -/
theorem sch89_bp_sigma_in_pi_all_k (k : Nat) (O L : Word → Bool)
    (hL : InBP (InSigmaP k O) L) : InPiP (max 2 (k + 1)) O L := by
  cases k with
  | zero =>
    have hbpp : InBPP O L := inBP_mono (fun B hB => (inP_iff_inSigmaP_zero O B).mpr hB) hL
    exact (sch89_bpp_in_sigma2_inter_pi2 O L hbpp).2
  | succ k' =>
    have hmax : max 2 (k' + 1 + 1) = k' + 1 + 1 := Nat.max_eq_right (by omega)
    rw [hmax]
    exact sch89_bp_sigma_in_pi_next (k' + 1) (Nat.succ_le_succ (Nat.zero_le k')) O L hL

/-- Uniform all-`k : ℕ` dual shift-covering: `BP · Π_k^{P, O} ⊆ Σ_{max 2 (k + 1)}^{P, O}`
(subsuming `BPP ⊆ Σ_2^P` at `k = 0` and `BP · Π_k^P ⊆ Σ_{k+1}^P` for all `k ≥ 1`). -/
theorem sch89_bp_pi_in_sigma_all_k (k : Nat) (O L : Word → Bool)
    (hL : InBP (InPiP k O) L) : InSigmaP (max 2 (k + 1)) O L := by
  cases k with
  | zero =>
    have hbpp : InBPP O L := inBP_mono (fun B hB => (inP_iff_inPiP_zero O B).mpr hB) hL
    exact (sch89_bpp_in_sigma2_inter_pi2 O L hbpp).1
  | succ k' =>
    have hmax : max 2 (k' + 1 + 1) = k' + 1 + 1 := Nat.max_eq_right (by omega)
    rw [hmax]
    exact sch89_bp_pi_in_sigma_next (k' + 1) (Nat.succ_le_succ (Nat.zero_le k')) O L hL

/-- Concrete `BP`-idempotence instantiation for `P^O`: `BP · BPP^O = BPP^O`. -/
theorem sch89_bp_idempotent_P (O L : Word → Bool) : InBP (InBPP O) L ↔ InBPP O L :=
  sch89_bp_idempotent (sch89_inP_closedUnderPolyPreimage O) (sch89_inP_closedUnderPolyMaj O) L

/-- Concrete `BP`-idempotence instantiation for `NP^O`: `BP · AM^O = AM^O`. -/
theorem sch89_bp_idempotent_NP (O L : Word → Bool) : InBP (InAM O) L ↔ InAM O L :=
  sch89_bp_idempotent (sch89_inSigmaP_closedUnderPolyPreimage 1 O) (sch89_inNP_closedUnderPolyMaj O) L

/-- Concrete `BP`-idempotence instantiation for `Σ_k^{P, O}`: `BP · (BP · Σ_k^{P, O}) = BP · Σ_k^{P, O}`. -/
theorem sch89_bp_idempotent_sigmaP (k : Nat) (O L : Word → Bool) :
    InBP (InBP (InSigmaP k O)) L ↔ InBP (InSigmaP k O) L :=
  sch89_bp_idempotent (sch89_inSigmaP_closedUnderPolyPreimage k O)
    (sch89_inSigmaP_closedUnderPolyMaj k O) L

/-- Concrete `BP`-idempotence instantiation for `Π_k^{P, O}`: `BP · (BP · Π_k^{P, O}) = BP · Π_k^{P, O}`. -/
theorem sch89_bp_idempotent_piP (k : Nat) (O L : Word → Bool) :
    InBP (InBP (InPiP k O)) L ↔ InBP (InPiP k O) L :=
  sch89_bp_idempotent (sch89_inPiP_closedUnderPolyPreimage k O)
    (sch89_inPiP_closedUnderPolyMaj k O) L

end PNP.Sch89
