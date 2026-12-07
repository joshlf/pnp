/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.LeivantTieredWordRecCore

/-!
# Leivant Tiered Word Recurrence Equivalence with `FP` & Unstratified Separation

This module completes Leivant's (*POPL* 1993; *Information and Computation* 110(2):391–420,
1994) characterization of deterministic polynomial time (`FP`) over predicative tiered word
recurrence (`PNP.LeivantTieredWordRecCore`):

1. **Completeness at Tier `1` (`bmPolyTimeFn_to_inTieredWordComputable_one`):**
   Simulates any polynomial-time `BinaryMachine` transducer `BMPolyTimeFn F` inside
   `TieredWordProg [1] 0` by maintaining a fixed polynomial-width 2-bit-per-cell tape block
   of width `2 * K` (`K = (|x| + 2)^(c + d + 2)`), iterating a tier-`(0 :: [1])` step function
   `(|x| + 2)^(c + d)` times via nested `iterPowProg`, and decoding the final right tape via
   `foldPowWithDrop`.
2. **Tier Monotonicity & Multi-Tier Collapse (`leivant_tiered_word_rec_iff_fp`):**
   Every `k ≥ 1` tier collapses to `BMPolyTimeFn F` and Bellantoni–Cook safe recursion
   `InBCFunc F`.
3. **Unstratified Separation (`unstratified_rec_strictly_exceeds_fp`):**
   Every predicative `TieredWordProg` embeds faithfully into `UnstratifiedWordProg`, whereas
   dropping tier stratification yields `exp2Unstrat` (`2 ^ |w|`) and `iterTowerUnstrat d`
   (`wordTower d |w|`), strictly exceeding `BMPolyTimeFn` and `InTieredWordComputable k`.

## Prior Art & Contribution

In external proof assistants, Heraud & Nowak (*ITP* 2011) formalized Bellantoni–Cook's
two-sort function algebra against Cobham's `PV` in Coq, Férée, Hainry, Hoyrup, & Péchoux
(*CPP* 2018) formalized first-order polynomial quasi-interpretations in Coq, and Glover &
Hoffmann (*LICS* 2026) formalized Hofmann's `LFPL` in Istari. Building on the Soundness
reduction in `PNP.LeivantTieredWordRecCore`, this file completes the bidirectional `k ≥ 1`
equivalence and explicit unstratified separation over physical `BinaryMachine` computation.
-/

set_option autoImplicit false

namespace PNP.LeivantTieredWordRecFPEquiv

open PNP.BellantoniCookSafeRecCore
open PNP.BellantoniCookFPCharacterization hiding Word
open PNP.HeytingFPBinaryBridge
open PNP.ClockedSearch (run_of_executes_to_halt)
open PNP.LeivantTieredWordRecCore

section CompletenessFromFP

private theorem fp_foldl_max_ge_init {α : Type} (xs : List α) (f : α → Nat) (init : Nat) :
    init ≤ xs.foldl (fun acc y => max acc (f y)) init := by
  induction xs generalizing init with
  | nil => exact Nat.le_refl _
  | cons _ _ ih => exact Nat.le_trans (Nat.le_max_left _ _) (ih _)

private theorem fp_foldl_max_mem {α : Type} (xs : List α) (f : α → Nat) (init : Nat)
    {x : α} (hx : x ∈ xs) :
    f x ≤ xs.foldl (fun acc y => max acc (f y)) init := by
  induction xs generalizing init with
  | nil => cases hx
  | cons y ys ih =>
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact Nat.le_trans (Nat.le_max_right init (f x)) (fp_foldl_max_ge_init ys f _)
      · exact ih _ hmem

private theorem fp_foldl_max_le_const {α : Type} (xs : List α) (f : α → Nat) (M init : Nat)
    (hinit : init ≤ M) (hf : ∀ x ∈ xs, f x ≤ M) :
    xs.foldl (fun acc x => max acc (f x)) init ≤ M := by
  induction xs generalizing init with
  | nil => exact hinit
  | cons x xs ih =>
      simp only [List.foldl_cons]
      exact ih _ (Nat.max_le.mpr ⟨hinit, hf x List.mem_cons_self⟩)
        (fun y hy => hf y (List.mem_cons_of_mem x hy))

private theorem nat_le_two_pow (a : Nat) : a ≤ 2 ^ a := by
  induction a with
  | zero => decide
  | succ a ih =>
      have h1 : 1 ≤ 2 ^ a := Nat.pow_pos (by decide : 0 < 2)
      rw [Nat.pow_succ, Nat.mul_two]
      omega

private theorem budget_lt_padPow (coeff deg xlen : Nat) :
    coeff * (xlen + 1) ^ deg + xlen + 2 ≤ (xlen + 2) ^ (coeff + deg + 2) := by
  let b := xlen + 2
  have hb2 : 2 ≤ b := by omega
  have h1 : coeff ≤ b ^ coeff := Nat.le_trans (nat_le_two_pow coeff) (Nat.pow_le_pow_left hb2 coeff)
  have h2 : (xlen + 1) ^ deg ≤ b ^ deg := Nat.pow_le_pow_left (by omega) deg
  have h3 : coeff * (xlen + 1) ^ deg ≤ b ^ (coeff + deg) := by
    rw [Nat.pow_add]
    exact Nat.mul_le_mul h1 h2
  have hb1 : 1 ≤ b ^ (coeff + deg) := Nat.pow_pos (by omega : 0 < b)
  have hb_exp : b ^ (coeff + deg + 2) = b ^ (coeff + deg) * b * b := by
    simp only [Nat.pow_succ, Nat.mul_assoc]
  have h4 : b ^ (coeff + deg) ≤ b ^ (coeff + deg) * b :=
    Nat.le_mul_of_pos_right _ (by omega : 0 < b)
  have h5 : b ≤ b ^ (coeff + deg) * b := Nat.le_mul_of_pos_left b hb1
  have h6 : b ^ (coeff + deg) * b + b ^ (coeff + deg) * b ≤ b ^ (coeff + deg) * b * b := by
    have hmul2 : (b ^ (coeff + deg) * b) * 2 ≤ (b ^ (coeff + deg) * b) * b :=
      Nat.mul_le_mul_left _ hb2
    omega
  have hsum : b ^ (coeff + deg) + b ≤ b ^ (coeff + deg + 2) := by
    rw [hb_exp]
    omega
  have hlhs : coeff * (xlen + 1) ^ deg + xlen + 2 ≤ b ^ (coeff + deg) + b := by
    change coeff * (xlen + 1) ^ deg + b ≤ b ^ (coeff + deg) + b
    omega
  exact Nat.le_trans hlhs hsum

private def dropConstProg {Γ : List Nat} : Nat → TieredWordProg Γ 0 → TieredWordProg Γ 0
  | 0, e => e
  | k + 1, e => .tail (dropConstProg k e)

private theorem maxTier_dropConstProg {Γ : List Nat} (k : Nat) (e : TieredWordProg Γ 0) :
    (dropConstProg k e).maxTier = e.maxTier := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

private theorem evalTiered_dropConstProg {Γ : List Nat} (k : Nat) (e : TieredWordProg Γ 0)
    (ρ : TierEnv Γ) :
    evalTiered (dropConstProg k e) ρ = (evalTiered e ρ).drop k := by
  induction k with
  | zero => simp [dropConstProg]
  | succ k ih =>
      simp only [dropConstProg, evalTiered_tail, ih]
      exact List.drop_add_one_eq_tail_drop.symm

private def consConstProg {Γ : List Nat} : Word → TieredWordProg Γ 0 → TieredWordProg Γ 0
  | [], e => e
  | false :: ws, e => .cons0 (consConstProg ws e)
  | true :: ws, e => .cons1 (consConstProg ws e)

private theorem maxTier_consConstProg {Γ : List Nat} (w : Word) (e : TieredWordProg Γ 0) :
    (consConstProg w e).maxTier = e.maxTier := by
  induction w with
  | nil => rfl
  | cons b _ ih => cases b <;> exact ih

private theorem evalTiered_consConstProg {Γ : List Nat} (w : Word) (e : TieredWordProg Γ 0)
    (ρ : TierEnv Γ) :
    evalTiered (consConstProg w e) ρ = w ++ evalTiered e ρ := by
  induction w with
  | nil => rfl
  | cons b _ ih => cases b <;> simp only [consConstProg, evalTiered_cons0, evalTiered_cons1, ih, List.cons_append]

private theorem foldl_max_init (xs : List Nat) (a : Nat) :
    xs.foldl max a = max a (xs.foldl max 0) := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
      simp only [List.foldl_cons, Nat.zero_max]
      rw [ih x, ih (max a x), Nat.max_assoc]

private theorem cons_foldl_max_le_one {t : Nat} {Γ : List Nat} (ht : t ≤ 1)
    (hΓ : Γ.foldl max 0 ≤ 1) : (t :: Γ).foldl max 0 ≤ 1 := by
  simp only [List.foldl_cons, Nat.zero_max]
  rw [foldl_max_init]
  omega

private theorem getElem_le_foldl_max {Γ : List Nat} (hΓ : Γ.foldl max 0 ≤ 1)
    (i : Fin Γ.length) : Γ[i] ≤ 1 :=
  Nat.le_trans (fp_foldl_max_mem Γ (fun x => x) 0 (List.getElem_mem i.isLt)) hΓ

private theorem maxTier_var_le_one {Γ : List Nat} (i : Fin Γ.length) (r : Nat)
    (hr : r ≤ Γ[i]) (hΓ : Γ.foldl max 0 ≤ 1) :
    (TieredWordProg.var i r hr).maxTier ≤ 1 :=
  Nat.max_le.mpr ⟨Nat.le_trans hr (getElem_le_foldl_max hΓ i), hΓ⟩

private theorem maxTier_nil_le_one {Γ : List Nat} {r : Nat} (hr : r ≤ 1)
    (hΓ : Γ.foldl max 0 ≤ 1) :
    (TieredWordProg.nil Γ r).maxTier ≤ 1 :=
  Nat.max_le.mpr ⟨hr, hΓ⟩

private theorem maxTier_comp_le {Γ Δ : List Nat} {r M : Nat}
    (h : TieredWordProg Δ r) (args : (i : Fin Δ.length) → TieredWordProg Γ Δ[i])
    (hh : h.maxTier ≤ M) (hargs : ∀ i : Fin Δ.length, (args i).maxTier ≤ M) :
    (TieredWordProg.comp h args).maxTier ≤ M :=
  Nat.max_le.mpr ⟨hh, fp_foldl_max_le_const _ _ _ 0 (Nat.zero_le _) fun i _ => hargs i⟩

private def compCons {Γ Δ : List Nat} {t r : Nat} (h : TieredWordProg (t :: Δ) r)
    (arg0 : TieredWordProg Γ t)
    (args : (i : Fin Δ.length) → TieredWordProg Γ Δ[i]) : TieredWordProg Γ r :=
  .comp h (Fin.cases arg0 args)

private theorem maxTier_compCons {Γ Δ : List Nat} {t r M : Nat}
    (h : TieredWordProg (t :: Δ) r) (arg0 : TieredWordProg Γ t)
    (args : (i : Fin Δ.length) → TieredWordProg Γ Δ[i])
    (hh : h.maxTier ≤ M) (ha0 : arg0.maxTier ≤ M)
    (hargs : ∀ i : Fin Δ.length, (args i).maxTier ≤ M) :
    (compCons h arg0 args).maxTier ≤ M := by
  apply maxTier_comp_le h _ hh
  rintro ⟨iv, hiv⟩
  cases iv with
  | zero => exact ha0
  | succ j => exact hargs ⟨j, Nat.lt_of_succ_lt_succ hiv⟩

private theorem evalTiered_compCons {Γ Δ : List Nat} {t r : Nat} (h : TieredWordProg (t :: Δ) r)
    (arg0 : TieredWordProg Γ t) (args : (i : Fin Δ.length) → TieredWordProg Γ Δ[i])
    (ρ : TierEnv Γ) :
    evalTiered (compCons h arg0 args) ρ =
      evalTiered h (consTierEnv (t := t) (evalTiered arg0 ρ) fun i => evalTiered (args i) ρ) := by
  dsimp only [compCons]
  rw [evalTiered_comp]
  congr 1
  funext ⟨iv, hiv⟩
  cases iv <;> rfl

private def compCons1 {Γ : List Nat} {t r : Nat} (h : TieredWordProg [t] r)
    (arg0 : TieredWordProg Γ t) : TieredWordProg Γ r :=
  compCons h arg0 fun i => Fin.elim0 i

private theorem maxTier_compCons1 {Γ : List Nat} {t r M : Nat} (h : TieredWordProg [t] r)
    (arg0 : TieredWordProg Γ t) (hh : h.maxTier ≤ M) (ha0 : arg0.maxTier ≤ M) :
    (compCons1 h arg0).maxTier ≤ M :=
  maxTier_compCons h arg0 _ hh ha0 fun i => Fin.elim0 i

private theorem evalTiered_compCons1 {Γ : List Nat} {t r : Nat} (h : TieredWordProg [t] r)
    (arg0 : TieredWordProg Γ t) (ρ : TierEnv Γ) :
    evalTiered (compCons1 h arg0) ρ = evalTiered h (fun _ => evalTiered arg0 ρ) := by
  dsimp only [compCons1]
  rw [evalTiered_compCons]
  congr 1
  funext ⟨iv, hiv⟩
  cases iv with
  | zero => rfl
  | succ _ => simp at hiv

private def compCons2 {Γ Δ : List Nat} {t₀ t₁ r : Nat} (h : TieredWordProg (t₀ :: t₁ :: Δ) r)
    (arg0 : TieredWordProg Γ t₀) (arg1 : TieredWordProg Γ t₁)
    (args : (i : Fin Δ.length) → TieredWordProg Γ Δ[i]) : TieredWordProg Γ r :=
  compCons h arg0 (Fin.cases arg1 args)

private theorem maxTier_compCons2 {Γ Δ : List Nat} {t₀ t₁ r M : Nat}
    (h : TieredWordProg (t₀ :: t₁ :: Δ) r) (arg0 : TieredWordProg Γ t₀)
    (arg1 : TieredWordProg Γ t₁) (args : (i : Fin Δ.length) → TieredWordProg Γ Δ[i])
    (hh : h.maxTier ≤ M) (ha0 : arg0.maxTier ≤ M) (ha1 : arg1.maxTier ≤ M)
    (hargs : ∀ i : Fin Δ.length, (args i).maxTier ≤ M) :
    (compCons2 h arg0 arg1 args).maxTier ≤ M := by
  apply maxTier_compCons h arg0 _ hh ha0
  rintro ⟨iv, hiv⟩
  cases iv with
  | zero => exact ha1
  | succ j => exact hargs ⟨j, Nat.lt_of_succ_lt_succ hiv⟩

private theorem evalTiered_compCons2 {Γ Δ : List Nat} {t₀ t₁ r : Nat}
    (h : TieredWordProg (t₀ :: t₁ :: Δ) r) (arg0 : TieredWordProg Γ t₀)
    (arg1 : TieredWordProg Γ t₁) (args : (i : Fin Δ.length) → TieredWordProg Γ Δ[i])
    (ρ : TierEnv Γ) :
    evalTiered (compCons2 h arg0 arg1 args) ρ =
      evalTiered h (consTierEnv (t := t₀) (evalTiered arg0 ρ)
        (consTierEnv (t := t₁) (evalTiered arg1 ρ) fun i => evalTiered (args i) ρ)) := by
  dsimp only [compCons2]
  rw [evalTiered_compCons]
  congr 1
  congr 1
  funext ⟨iv, hiv⟩
  cases iv <;> rfl

private def compCons2Nil {Γ : List Nat} {t₀ t₁ r : Nat} (h : TieredWordProg [t₀, t₁] r)
    (arg0 : TieredWordProg Γ t₀) (arg1 : TieredWordProg Γ t₁) : TieredWordProg Γ r :=
  compCons2 h arg0 arg1 fun i => Fin.elim0 i

private theorem maxTier_compCons2Nil {Γ : List Nat} {t₀ t₁ r M : Nat} (h : TieredWordProg [t₀, t₁] r)
    (arg0 : TieredWordProg Γ t₀) (arg1 : TieredWordProg Γ t₁)
    (hh : h.maxTier ≤ M) (ha0 : arg0.maxTier ≤ M) (ha1 : arg1.maxTier ≤ M) :
    (compCons2Nil h arg0 arg1).maxTier ≤ M :=
  maxTier_compCons2 h arg0 arg1 _ hh ha0 ha1 fun i => Fin.elim0 i

private theorem evalTiered_compCons2Nil {Γ : List Nat} {t₀ t₁ r : Nat} (h : TieredWordProg [t₀, t₁] r)
    (arg0 : TieredWordProg Γ t₀) (arg1 : TieredWordProg Γ t₁) (ρ : TierEnv Γ) :
    evalTiered (compCons2Nil h arg0 arg1) ρ =
      evalTiered h (Fin.cases (evalTiered arg0 ρ) fun _ => evalTiered arg1 ρ) := by
  dsimp only [compCons2Nil]
  rw [evalTiered_compCons2]
  congr 1
  funext ⟨iv, hiv⟩
  rcases iv with _ | _ | _ <;> first | rfl | simp at hiv

private def iterPowProg (D : Nat) (Γ : List Nat) (xIdx : Fin Γ.length) (hx : 1 ≤ Γ[xIdx])
    (f : TieredWordProg (0 :: Γ) 0) : TieredWordProg (0 :: Γ) 0 :=
  match D with
  | 0 => f
  | D + 1 =>
      let inner := iterPowProg D Γ xIdx hx f
      let step : TieredWordProg (0 :: 1 :: 0 :: Γ) 0 :=
        compCons inner (.var (Γ := 0 :: 1 :: 0 :: Γ) ⟨0, by simp⟩ 0 (Nat.le_refl _))
          fun i => .var (Γ := 0 :: 1 :: 0 :: Γ) ⟨i.val + 3, by simp⟩ Γ[i] (Nat.le_refl _)
      .wordRec 0 0 (Nat.le_refl 0)
        (.var ⟨xIdx.val + 1, by simp⟩ 1 (by simpa using hx))
        (.var ⟨0, by simp⟩ 0 (Nat.le_refl _))
        step step

private theorem maxTier_iterPowProg (D : Nat) (Γ : List Nat) (xIdx : Fin Γ.length)
    (hx : 1 ≤ Γ[xIdx]) (f : TieredWordProg (0 :: Γ) 0)
    (hf : f.maxTier ≤ 1) (hΓ : Γ.foldl max 0 ≤ 1) :
    (iterPowProg D Γ xIdx hx f).maxTier ≤ 1 := by
  induction D with
  | zero => exact hf
  | succ D ih =>
      have hΓ0 := cons_foldl_max_le_one (Nat.zero_le 1) hΓ
      have hΓ3 := cons_foldl_max_le_one (Nat.zero_le 1) (cons_foldl_max_le_one (Nat.le_refl 1) hΓ0)
      have hstep : (compCons (iterPowProg D Γ xIdx hx f)
          (.var (Γ := 0 :: 1 :: 0 :: Γ) ⟨0, by simp⟩ 0 (Nat.le_refl _))
          fun i => .var (Γ := 0 :: 1 :: 0 :: Γ) ⟨i.val + 3, by simp⟩ Γ[i] (Nat.le_refl _)).maxTier ≤ 1 :=
        maxTier_compCons _ _ _ ih (maxTier_var_le_one (Γ := 0 :: 1 :: 0 :: Γ) _ 0 (Nat.le_refl _) hΓ3)
          fun i => maxTier_var_le_one (Γ := 0 :: 1 :: 0 :: Γ) _ Γ[i] (Nat.le_refl _) hΓ3
      have hv1 := maxTier_var_le_one (Γ := 0 :: Γ) ⟨xIdx.val + 1, by simp⟩ 1 (by simpa using hx) hΓ0
      have hv0 := maxTier_var_le_one (Γ := 0 :: Γ) ⟨0, by simp⟩ 0 (Nat.le_refl _) hΓ0
      dsimp only [iterPowProg, TieredWordProg.maxTier]
      change max (0 + 1) (max _ (max _ (max _ _))) ≤ 1
      omega

private theorem nat_iterate_add {α : Type} (g : α → α) (m n : Nat) (a : α) :
    Nat.iterate g (m + n) a = Nat.iterate g m (Nat.iterate g n a) := by
  induction m generalizing a with
  | zero => simp
  | succ m ih => simp [Nat.succ_add, Function.iterate_succ_apply', ih]

private theorem nat_iterate_mul {α : Type} (g : α → α) (m n : Nat) (a : α) :
    Nat.iterate g (m * n) a = Nat.iterate (Nat.iterate g n) m a := by
  induction m generalizing a with
  | zero => simp
  | succ m ih =>
      rw [Nat.succ_mul, Nat.add_comm, nat_iterate_add, Function.iterate_succ_apply', ih]

private theorem evalTiered_iterPowProg (D : Nat) (Γ : List Nat) (xIdx : Fin Γ.length)
    (hx : 1 ≤ Γ[xIdx]) (f : TieredWordProg (0 :: Γ) 0) (acc : Word) (ρ : TierEnv Γ) :
    evalTiered (iterPowProg D Γ xIdx hx f) (consTierEnv (t := 0) acc ρ) =
      Nat.iterate (fun a => evalTiered f (consTierEnv (t := 0) a ρ))
        ((ρ xIdx).length ^ D) acc := by
  induction D generalizing acc with
  | zero => simp only [iterPowProg, Nat.pow_zero, Function.iterate_one]
  | succ D ih =>
      let g : Word → Word := fun a => evalTiered f (consTierEnv (t := 0) a ρ)
      have hstep : ∀ (tl prev : Word),
          evalTiered (compCons (iterPowProg D Γ xIdx hx f)
              (.var (Γ := 0 :: 1 :: 0 :: Γ) ⟨0, by simp⟩ 0 (Nat.le_refl _))
              fun i => .var (Γ := 0 :: 1 :: 0 :: Γ) ⟨i.val + 3, by simp⟩ Γ[i] (Nat.le_refl _))
            (consTierEnv (t := 0) prev (consTierEnv (t := 1) tl (consTierEnv (t := 0) acc ρ))) =
            Nat.iterate g ((ρ xIdx).length ^ D) prev := by
        intro tl prev
        rw [evalTiered_compCons]
        exact ih prev
      have hev : evalTiered (iterPowProg (D + 1) Γ xIdx hx f) (consTierEnv (t := 0) acc ρ) =
          evalWordRec acc
            (fun _ prev => Nat.iterate g ((ρ xIdx).length ^ D) prev)
            (fun _ prev => Nat.iterate g ((ρ xIdx).length ^ D) prev) (ρ xIdx) := by
        dsimp only [iterPowProg]
        rw [evalTiered_wordRec]
        have hdr : evalTiered (.var ⟨xIdx.val + 1, by simp⟩ 1 (by simpa using hx))
            (consTierEnv (t := 0) acc ρ) = ρ xIdx := rfl
        have hbs : evalTiered (.var ⟨0, by simp⟩ 0 (Nat.le_refl 0))
            (consTierEnv (t := 0) acc ρ) = acc := rfl
        rw [hdr, hbs]
        congr 1 <;> funext tl prev <;> exact hstep tl prev
      rw [hev]
      have hrec : ∀ w : Word,
          evalWordRec acc
            (fun _ prev => Nat.iterate g ((ρ xIdx).length ^ D) prev)
            (fun _ prev => Nat.iterate g ((ρ xIdx).length ^ D) prev) w =
            Nat.iterate (Nat.iterate g ((ρ xIdx).length ^ D)) w.length acc := by
        intro w
        induction w with
        | nil => rfl
        | cons b ws ihw =>
            cases b <;> simp only [evalWordRec, List.length_cons, ihw, Function.iterate_succ_apply']
      rw [hrec, ← nat_iterate_mul, Nat.mul_comm, ← Nat.pow_succ]

private def foldRange {α : Type} : Nat → α → (Nat → α → α) → α
  | 0, init, _ => init
  | n + 1, init, f => f n (foldRange n init f)

private theorem foldRange_add {α : Type} (n m : Nat) (init : α) (f : Nat → α → α) :
    foldRange (n + m) init f = foldRange m (foldRange n init f) (fun j a => f (n + j) a) := by
  induction m with
  | zero => simp [foldRange]
  | succ m ihm => rw [← Nat.add_assoc, foldRange, foldRange, ihm]

private def dropAtTier0 {Γ : List Nat} (oneDrop : TieredWordProg [0] 0) : TieredWordProg (0 :: Γ) 0 :=
  compCons1 oneDrop (.var ⟨0, by simp⟩ 0 (Nat.le_refl _))

private theorem evalTiered_dropAtTier0 {Γ : List Nat} (oneDrop : TieredWordProg [0] 0)
    (a : Word) (ρ : TierEnv Γ) :
    evalTiered (dropAtTier0 (Γ := Γ) oneDrop) (consTierEnv (t := 0) a ρ) =
      evalTiered oneDrop (fun _ => a) := by
  dsimp only [dropAtTier0]
  rw [evalTiered_compCons1]
  rfl

private theorem maxTier_dropAtTier0 {Γ : List Nat} (oneDrop : TieredWordProg [0] 0)
    (h1 : oneDrop.maxTier ≤ 1) (hΓ : Γ.foldl max 0 ≤ 1) :
    (dropAtTier0 (Γ := Γ) oneDrop).maxTier ≤ 1 :=
  maxTier_compCons1 oneDrop _ h1
    (maxTier_var_le_one (Γ := 0 :: Γ) _ 0 (Nat.le_refl _) (cons_foldl_max_le_one (Nat.zero_le 1) hΓ))

private def foldPowWithDrop (D : Nat) (Γ : List Nat) (xIdx : Fin Γ.length) (hx : 1 ≤ Γ[xIdx])
    (oneDrop : TieredWordProg [0] 0)
    (src base : TieredWordProg Γ 0)
    (stepFn : TieredWordProg (0 :: 0 :: Γ) 0) : TieredWordProg Γ 0 :=
  match D with
  | 0 => compCons2 stepFn src base fun j => .var j Γ[j] (Nat.le_refl _)
  | D + 1 =>
      let dropPowD := iterPowProg D Γ xIdx hx (dropAtTier0 oneDrop)
      let shiftStep : TieredWordProg (0 :: 1 :: 0 :: 1 :: Γ) 0 :=
        compCons dropPowD (.var (Γ := 0 :: 1 :: 0 :: 1 :: Γ) ⟨0, by simp⟩ 0 (Nat.le_refl _))
          fun j => .var (Γ := 0 :: 1 :: 0 :: 1 :: Γ) ⟨j.val + 4, by simp⟩ Γ[j] (Nat.le_refl _)
      let dropByTl : TieredWordProg (0 :: 1 :: Γ) 0 :=
        .wordRec 0 0 (Nat.le_refl 0)
          (.var ⟨1, by simp⟩ 1 (Nat.le_refl _))
          (.lift 0 (.lift 1 src))
          shiftStep shiftStep
      let prevVar : TieredWordProg (0 :: 1 :: Γ) 0 := .var ⟨0, by simp⟩ 0 (Nat.le_refl _)
      let stepLifted : TieredWordProg (0 :: 0 :: 0 :: 1 :: Γ) 0 :=
        compCons2 stepFn
          (.var (Γ := 0 :: 0 :: 0 :: 1 :: Γ) ⟨0, by simp⟩ 0 (Nat.le_refl _))
          (.var (Γ := 0 :: 0 :: 0 :: 1 :: Γ) ⟨1, by simp⟩ 0 (Nat.le_refl _))
          fun j => .var (Γ := 0 :: 0 :: 0 :: 1 :: Γ) ⟨j.val + 4, by simp⟩ Γ[j] (Nat.le_refl _)
      let inner := foldPowWithDrop D (0 :: 1 :: Γ) ⟨xIdx.val + 2, by simp⟩ (by simpa using hx)
        oneDrop dropByTl prevVar stepLifted
      .wordRec 0 0 (Nat.le_refl 0) (.var xIdx 1 hx) base inner inner

private theorem maxTier_foldPowWithDrop (D : Nat)
    (Γ : List Nat) (xIdx : Fin Γ.length) (hx : 1 ≤ Γ[xIdx])
    (oneDrop : TieredWordProg [0] 0)
    (src base : TieredWordProg Γ 0)
    (stepFn : TieredWordProg (0 :: 0 :: Γ) 0)
    (hd : oneDrop.maxTier ≤ 1) (hsrc : src.maxTier ≤ 1) (hbase : base.maxTier ≤ 1)
    (hstep : stepFn.maxTier ≤ 1) (hΓ : Γ.foldl max 0 ≤ 1) :
    (foldPowWithDrop D Γ xIdx hx oneDrop src base stepFn).maxTier ≤ 1 := by
  induction D generalizing Γ src base stepFn with
  | zero =>
      exact maxTier_compCons2 stepFn src base _ hstep hsrc hbase
        fun j => maxTier_var_le_one j Γ[j] (Nat.le_refl _) hΓ
  | succ D ih =>
      have hΓ' := cons_foldl_max_le_one (Nat.zero_le 1) (cons_foldl_max_le_one (Nat.le_refl 1) hΓ)
      have hΓs := cons_foldl_max_le_one (Nat.zero_le 1) (cons_foldl_max_le_one (Nat.le_refl 1) hΓ')
      have hΓl := cons_foldl_max_le_one (Nat.zero_le 1) (cons_foldl_max_le_one (Nat.zero_le 1) hΓ')
      have hdropPow : (iterPowProg D Γ xIdx hx (dropAtTier0 oneDrop)).maxTier ≤ 1 :=
        maxTier_iterPowProg D Γ xIdx hx (dropAtTier0 oneDrop)
          (maxTier_dropAtTier0 oneDrop hd hΓ) hΓ
      have hdropStep : (compCons (iterPowProg D Γ xIdx hx (dropAtTier0 oneDrop))
          (.var (Γ := 0 :: 1 :: 0 :: 1 :: Γ) ⟨0, by simp⟩ 0 (Nat.le_refl _))
          fun j => .var (Γ := 0 :: 1 :: 0 :: 1 :: Γ) ⟨j.val + 4, by simp⟩ Γ[j]
            (Nat.le_refl _)).maxTier ≤ 1 :=
        maxTier_compCons _ _ _ hdropPow (maxTier_var_le_one (Γ := 0 :: 1 :: 0 :: 1 :: Γ) _ 0 (Nat.le_refl _) hΓs)
          fun j => maxTier_var_le_one (Γ := 0 :: 1 :: 0 :: 1 :: Γ) _ Γ[j] (Nat.le_refl _) hΓs
      have hdropByTl :
          (TieredWordProg.wordRec 0 0 (Nat.le_refl 0)
            (.var ⟨1, by simp⟩ 1 (Nat.le_refl _))
            (.lift 0 (.lift 1 src))
            (compCons (iterPowProg D Γ xIdx hx (dropAtTier0 oneDrop))
              (.var (Γ := 0 :: 1 :: 0 :: 1 :: Γ) ⟨0, by simp⟩ 0 (Nat.le_refl _))
              fun j => .var (Γ := 0 :: 1 :: 0 :: 1 :: Γ) ⟨j.val + 4, by simp⟩ Γ[j] (Nat.le_refl _))
            (compCons (iterPowProg D Γ xIdx hx (dropAtTier0 oneDrop))
              (.var (Γ := 0 :: 1 :: 0 :: 1 :: Γ) ⟨0, by simp⟩ 0 (Nat.le_refl _))
              fun j => .var (Γ := 0 :: 1 :: 0 :: 1 :: Γ) ⟨j.val + 4, by simp⟩ Γ[j]
                (Nat.le_refl _))).maxTier ≤ 1 := by
        have hv1 := maxTier_var_le_one (Γ := 0 :: 1 :: Γ) ⟨1, by simp⟩ 1 (Nat.le_refl _) hΓ'
        dsimp only [TieredWordProg.maxTier]
        change max (0 + 1) (max _ (max (max 0 (max 1 src.maxTier)) (max _ _))) ≤ 1
        omega
      have hstepLift : (compCons2 stepFn
          (.var (Γ := 0 :: 0 :: 0 :: 1 :: Γ) ⟨0, by simp⟩ 0 (Nat.le_refl _))
          (.var (Γ := 0 :: 0 :: 0 :: 1 :: Γ) ⟨1, by simp⟩ 0 (Nat.le_refl _))
          fun j => .var (Γ := 0 :: 0 :: 0 :: 1 :: Γ) ⟨j.val + 4, by simp⟩ Γ[j]
            (Nat.le_refl _)).maxTier ≤ 1 :=
        maxTier_compCons2 stepFn _ _ _ hstep
          (maxTier_var_le_one (Γ := 0 :: 0 :: 0 :: 1 :: Γ) _ 0 (Nat.le_refl _) hΓl)
          (maxTier_var_le_one (Γ := 0 :: 0 :: 0 :: 1 :: Γ) _ 0 (Nat.le_refl _) hΓl)
          fun j => maxTier_var_le_one (Γ := 0 :: 0 :: 0 :: 1 :: Γ) _ Γ[j] (Nat.le_refl _) hΓl
      have hprev := maxTier_var_le_one (Γ := 0 :: 1 :: Γ) ⟨0, by simp⟩ 0 (Nat.le_refl _) hΓ'
      have hxVar := maxTier_var_le_one xIdx 1 hx hΓ
      have hinner := ih (0 :: 1 :: Γ) ⟨xIdx.val + 2, by simp⟩
        (by simpa using hx) _ _ _ hdropByTl hprev hstepLift hΓ'
      dsimp only [foldPowWithDrop, TieredWordProg.maxTier]
      change max (0 + 1) (max _ (max _ (max _ _))) ≤ 1
      omega

private theorem evalTiered_foldPowWithDrop (D : Nat)
    (Γ : List Nat) (xIdx : Fin Γ.length) (hx : 1 ≤ Γ[xIdx])
    (oneDrop : TieredWordProg [0] 0)
    (src base : TieredWordProg Γ 0)
    (stepFn : TieredWordProg (0 :: 0 :: Γ) 0)
    (ρ : TierEnv Γ) :
    evalTiered (foldPowWithDrop D Γ xIdx hx oneDrop src base stepFn) ρ =
      foldRange ((ρ xIdx).length ^ D) (evalTiered base ρ)
        (fun idx acc => evalTiered stepFn
          (consTierEnv (t := 0)
            (Nat.iterate (fun w => evalTiered oneDrop (fun _ => w)) idx (evalTiered src ρ))
            (consTierEnv (t := 0) acc ρ))) := by
  induction D generalizing Γ src base stepFn with
  | zero =>
      simp only [foldPowWithDrop, evalTiered_compCons2, Nat.pow_zero, foldRange,
        Function.iterate_zero, id_eq]
      rfl
  | succ D ih =>
      let dStep : Word → Word := fun w => evalTiered oneDrop (fun _ => w)
      let Fstep : Word → Word → Word :=
        fun s a => evalTiered stepFn (consTierEnv (t := 0) s (consTierEnv (t := 0) a ρ))
      let dropPowD := iterPowProg D Γ xIdx hx (dropAtTier0 oneDrop)
      let shiftStep : TieredWordProg (0 :: 1 :: 0 :: 1 :: Γ) 0 :=
        compCons dropPowD (.var (Γ := 0 :: 1 :: 0 :: 1 :: Γ) ⟨0, by simp⟩ 0 (Nat.le_refl _))
          fun j => .var (Γ := 0 :: 1 :: 0 :: 1 :: Γ) ⟨j.val + 4, by simp⟩ Γ[j] (Nat.le_refl _)
      let dropByTl : TieredWordProg (0 :: 1 :: Γ) 0 :=
        .wordRec 0 0 (Nat.le_refl 0)
          (.var ⟨1, by simp⟩ 1 (Nat.le_refl _))
          (.lift 0 (.lift 1 src)) shiftStep shiftStep
      let prevVar : TieredWordProg (0 :: 1 :: Γ) 0 := .var ⟨0, by simp⟩ 0 (Nat.le_refl _)
      let stepLifted : TieredWordProg (0 :: 0 :: 0 :: 1 :: Γ) 0 :=
        compCons2 stepFn
          (.var (Γ := 0 :: 0 :: 0 :: 1 :: Γ) ⟨0, by simp⟩ 0 (Nat.le_refl _))
          (.var (Γ := 0 :: 0 :: 0 :: 1 :: Γ) ⟨1, by simp⟩ 0 (Nat.le_refl _))
          fun j => .var (Γ := 0 :: 0 :: 0 :: 1 :: Γ) ⟨j.val + 4, by simp⟩ Γ[j] (Nat.le_refl _)
      have hdropByTl_ev : ∀ (prev tl : Word),
          evalTiered dropByTl (consTierEnv (t := 0) prev (consTierEnv (t := 1) tl ρ)) =
            Nat.iterate dStep (tl.length * (ρ xIdx).length ^ D) (evalTiered src ρ) := by
        intro prev tl
        let env1 : TierEnv (0 :: 1 :: Γ) := consTierEnv (t := 0) prev (consTierEnv (t := 1) tl ρ)
        have hstep_d : ∀ (tl' prev' : Word),
            evalTiered shiftStep (consTierEnv (t := 0) prev' (consTierEnv (t := 1) tl' env1)) =
              Nat.iterate dStep ((ρ xIdx).length ^ D) prev' := by
          intro tl' prev'
          dsimp only [shiftStep]
          rw [evalTiered_compCons]
          have hev := evalTiered_iterPowProg D Γ xIdx hx (dropAtTier0 oneDrop) prev' ρ
          refine hev.trans ?_
          congr 1; funext a; exact evalTiered_dropAtTier0 oneDrop a ρ
        have hev1 : evalTiered dropByTl env1 =
            evalWordRec (evalTiered src ρ)
              (fun _ prev' => Nat.iterate dStep ((ρ xIdx).length ^ D) prev')
              (fun _ prev' => Nat.iterate dStep ((ρ xIdx).length ^ D) prev') tl := by
          dsimp only [dropByTl]
          rw [evalTiered_wordRec]
          have hdr : evalTiered (.var ⟨1, by simp⟩ 1 (Nat.le_refl _)) env1 = tl := rfl
          have hbs : evalTiered (.lift 0 (.lift 1 src)) env1 = evalTiered src ρ := rfl
          rw [hdr, hbs]
          congr 1 <;> funext tl' prev' <;> exact hstep_d tl' prev'
        rw [hev1]
        have hrec : ∀ w : Word,
            evalWordRec (evalTiered src ρ)
              (fun _ prev' => Nat.iterate dStep ((ρ xIdx).length ^ D) prev')
              (fun _ prev' => Nat.iterate dStep ((ρ xIdx).length ^ D) prev') w =
              Nat.iterate (Nat.iterate dStep ((ρ xIdx).length ^ D)) w.length (evalTiered src ρ) := by
          intro w
          induction w with
          | nil => rfl
          | cons b ws ihw =>
              cases b <;> simp only [evalWordRec, List.length_cons, ihw, Function.iterate_succ_apply']
        rw [hrec, nat_iterate_mul]
      have hstep_outer : ∀ (tl prev : Word),
          evalTiered (foldPowWithDrop D (0 :: 1 :: Γ) ⟨xIdx.val + 2, by simp⟩ (by simpa using hx)
              oneDrop dropByTl prevVar stepLifted)
            (consTierEnv (t := 0) prev (consTierEnv (t := 1) tl ρ)) =
            foldRange ((ρ xIdx).length ^ D) prev
              (fun j acc => Fstep
                (Nat.iterate dStep (tl.length * (ρ xIdx).length ^ D + j) (evalTiered src ρ)) acc) := by
        intro tl prev
        let env1 := consTierEnv (t := 0) prev (consTierEnv (t := 1) tl ρ)
        have hev := ih (0 :: 1 :: Γ) ⟨xIdx.val + 2, by simp⟩
          (by simpa using hx) dropByTl prevVar stepLifted env1
        have hx_eq : env1 ⟨xIdx.val + 2, by simp⟩ = ρ xIdx := rfl
        have hp_eq : evalTiered prevVar env1 = prev := rfl
        rw [hx_eq, hp_eq] at hev
        rw [hev]
        congr 1; funext j acc
        dsimp only [stepLifted]
        rw [evalTiered_compCons2]
        have hdrop_eq := hdropByTl_ev prev tl
        change Fstep (Nat.iterate dStep j (evalTiered dropByTl env1)) acc = _
        rw [hdrop_eq, Nat.add_comm (tl.length * (ρ xIdx).length ^ D) j, nat_iterate_add]
      dsimp only [foldPowWithDrop]
      rw [evalTiered_wordRec]
      have hvar_eq : evalTiered (.var xIdx 1 hx) ρ = ρ xIdx := rfl
      rw [hvar_eq]
      let stepEv : Word → Word → Word := fun tl prev =>
        evalTiered (foldPowWithDrop D (0 :: 1 :: Γ) ⟨xIdx.val + 2, by simp⟩
          (by simpa using hx) oneDrop dropByTl prevVar stepLifted)
          (consTierEnv (t := 0) prev (consTierEnv (t := 1) tl ρ))
      have hcongr : evalWordRec (evalTiered base ρ) stepEv stepEv (ρ xIdx) =
          foldRange ((ρ xIdx).length ^ (D + 1)) (evalTiered base ρ)
            (fun idx acc => Fstep (Nat.iterate dStep idx (evalTiered src ρ)) acc) := by
        have hgen : ∀ w : Word,
            evalWordRec (evalTiered base ρ) stepEv stepEv w =
            foldRange (w.length * (ρ xIdx).length ^ D) (evalTiered base ρ)
              (fun idx acc => Fstep (Nat.iterate dStep idx (evalTiered src ρ)) acc) := by
          intro w
          induction w with
          | nil => simp [evalWordRec, foldRange]
          | cons b ws ihw =>
              have hbody : stepEv ws (evalWordRec (evalTiered base ρ) stepEv stepEv ws) =
                  foldRange ((ρ xIdx).length ^ D) (evalWordRec (evalTiered base ρ) stepEv stepEv ws)
                    (fun j acc => Fstep (Nat.iterate dStep (ws.length * (ρ xIdx).length ^ D + j)
                      (evalTiered src ρ)) acc) :=
                hstep_outer ws (evalWordRec (evalTiered base ρ) stepEv stepEv ws)
              cases b <;> simp only [evalWordRec] at ihw ⊢
              · rw [hbody, ihw, List.length_cons, Nat.add_mul, Nat.one_mul, foldRange_add]
              · rw [hbody, ihw, List.length_cons, Nat.add_mul, Nat.one_mul, foldRange_add]
        rw [hgen (ρ xIdx), Nat.pow_succ']
      exact hcongr

private def takePad {α : Type} (d : α) : Nat → List α → List α
  | 0, _ => []
  | n + 1, [] => d :: takePad d n []
  | n + 1, x :: xs => x :: takePad d n xs

private theorem takePad_length {α : Type} (d : α) (n : Nat) (xs : List α) :
    (takePad d n xs).length = n := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih => cases xs <;> simp [takePad, ih]

private theorem takePad_append_right {α : Type} (d : α) (n : Nat) (xs ys : List α)
    (hx : xs.length = n) :
    takePad d n (xs ++ ys) = xs := by
  induction n generalizing xs with
  | zero =>
      cases xs with
      | nil => rfl
      | cons _ _ => simp at hx
  | succ n ih =>
      cases xs with
      | nil => simp at hx
      | cons x xs' =>
          simp only [List.cons_append, takePad]
          exact congrArg (x :: ·) (ih xs' (by simp at hx; exact hx))

private theorem takePad_self {α : Type} (d : α) (n : Nat) (xs : List α) (hx : xs.length = n) :
    takePad d n xs = xs := by
  simpa using takePad_append_right d n xs [] hx

private theorem takePad_add {α : Type} (d : α) (n m : Nat) (xs : List α) :
    takePad d (n + m) xs = takePad d n xs ++ takePad d m (xs.drop n) := by
  induction n generalizing xs with
  | zero => simp [takePad]
  | succ n ih =>
      cases xs with
      | nil => rw [Nat.succ_add, takePad, takePad, ih, List.drop_nil]; rfl
      | cons x xs' => rw [Nat.succ_add, takePad, takePad, ih, List.drop_succ_cons]; rfl

private theorem takePad_append_replicate {α : Type} (d : α) (n : Nat) (xs : List α)
    (hn : xs.length ≤ n) :
    takePad d n xs = xs ++ List.replicate (n - xs.length) d := by
  induction n generalizing xs with
  | zero =>
      cases xs with
      | nil => rfl
      | cons _ _ => simp at hn
  | succ n ih =>
      cases xs with
      | nil => simp [takePad, List.replicate_succ, ih [] (Nat.zero_le _)]
      | cons x xs' =>
          simp only [takePad, List.cons_append, List.length_cons, Nat.succ_sub_succ_eq_sub]
          exact congrArg (x :: ·) (ih xs' (Nat.le_of_succ_le_succ hn))

private theorem takePad_append_of_le {α : Type} (d : α) (n : Nat) (xs ys : List α)
    (hle : n ≤ xs.length) : takePad d n (xs ++ ys) = takePad d n xs := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
      cases xs with
      | nil => simp at hle
      | cons x xs' =>
          simp only [List.cons_append, takePad]
          exact congrArg (x :: ·) (ih xs' (by simp at hle; omega))

private theorem takePad_takePad_of_le {α : Type} (d : α) (m n : Nat) (xs : List α)
    (hmn : m ≤ n) : takePad d m (takePad d n xs) = takePad d m xs := by
  induction m generalizing n xs with
  | zero => rfl
  | succ m ih =>
      obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      cases xs with
      | nil => exact congrArg (d :: ·) (ih n' [] (by omega))
      | cons x xs' => exact congrArg (x :: ·) (ih n' xs' (by omega))

private theorem drop_append_exact {α : Type} (xs ys : List α) : (xs ++ ys).drop xs.length = ys := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [List.cons_append, ih]

private theorem drop_iterate_tail (n : Nat) (xs : Word) :
    Nat.iterate List.tail n xs = xs.drop n := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
      simp only [Function.iterate_succ_apply, ih, List.drop_add_one_eq_tail_drop]
      cases xs <;> simp

private def oneDrop1Prog : TieredWordProg [0] 0 :=
  .tail (.var ⟨0, by simp⟩ 0 (Nat.le_refl _))

private def consHeadBitStep (Γ : List Nat) : TieredWordProg (0 :: 0 :: Γ) 0 :=
  .cases (.var ⟨0, by simp⟩ 0 (Nat.le_refl _))
    (.cons0 (.var ⟨1, by simp⟩ 0 (Nat.le_refl _)))
    (.cons0 (.var ⟨1, by simp⟩ 0 (Nat.le_refl _)))
    (.cons1 (.var ⟨1, by simp⟩ 0 (Nat.le_refl _)))

private theorem maxTier_consHeadBitStep (Γ : List Nat) (hΓ : Γ.foldl max 0 ≤ 1) :
    (consHeadBitStep Γ).maxTier ≤ 1 := by
  have hm := cons_foldl_max_le_one (Nat.zero_le 1) (cons_foldl_max_le_one (Nat.zero_le 1) hΓ)
  have h0 := maxTier_var_le_one (Γ := 0 :: 0 :: Γ) ⟨0, by simp⟩ 0 (Nat.le_refl _) hm
  have h1 := maxTier_var_le_one (Γ := 0 :: 0 :: Γ) ⟨1, by simp⟩ 0 (Nat.le_refl _) hm
  simp only [consHeadBitStep, TieredWordProg.maxTier]
  omega

private theorem evalTiered_consHeadBitStep {Γ : List Nat} (s a : Word) (ρ : TierEnv Γ) :
    evalTiered (consHeadBitStep Γ) (consTierEnv (t := 0) s (consTierEnv (t := 0) a ρ)) =
      s.headD false :: a := by
  dsimp only [consHeadBitStep]
  rw [evalTiered_cases]
  cases s with
  | nil => rfl
  | cons b _ => cases b <;> rfl

private theorem foldRange_revTakePad (n : Nat) (init src : Word) :
    foldRange n init (fun idx acc => (src.drop idx).headD false :: acc) =
      (takePad false n src).reverse ++ init := by
  induction n generalizing src init with
  | zero => rfl
  | succ n ih =>
      rw [foldRange, ih, takePad_add, List.reverse_append, List.append_assoc]
      have h1 : takePad false 1 (src.drop n) = [(src.drop n).headD false] := by
        cases src.drop n <;> rfl
      rw [h1]
      rfl

private def dropKProg (D : Nat) (Γ : List Nat) (xIdx : Fin Γ.length) (hx : 1 ≤ Γ[xIdx])
    (src : TieredWordProg Γ 0) : TieredWordProg Γ 0 :=
  compCons (iterPowProg D Γ xIdx hx (dropAtTier0 oneDrop1Prog)) src
    fun i => .var i Γ[i] (Nat.le_refl _)

private theorem maxTier_dropKProg (D : Nat) (Γ : List Nat) (xIdx : Fin Γ.length)
    (hx : 1 ≤ Γ[xIdx]) (src : TieredWordProg Γ 0)
    (hsrc : src.maxTier ≤ 1) (hΓ : Γ.foldl max 0 ≤ 1) :
    (dropKProg D Γ xIdx hx src).maxTier ≤ 1 :=
  maxTier_compCons _ src _
    (maxTier_iterPowProg D Γ xIdx hx (dropAtTier0 oneDrop1Prog)
      (maxTier_dropAtTier0 oneDrop1Prog (by decide) hΓ) hΓ)
    hsrc fun i => maxTier_var_le_one i Γ[i] (Nat.le_refl _) hΓ

private theorem evalTiered_dropKProg (D : Nat) (Γ : List Nat) (xIdx : Fin Γ.length)
    (hx : 1 ≤ Γ[xIdx]) (src : TieredWordProg Γ 0) (ρ : TierEnv Γ) :
    evalTiered (dropKProg D Γ xIdx hx src) ρ = (evalTiered src ρ).drop ((ρ xIdx).length ^ D) := by
  dsimp only [dropKProg]
  rw [evalTiered_compCons]
  have hrho : (fun i : Fin Γ.length => evalTiered (.var i Γ[i] (Nat.le_refl _)) ρ) = ρ := rfl
  rw [hrho, evalTiered_iterPowProg]
  have hdrop : (fun a => evalTiered (dropAtTier0 (Γ := Γ) oneDrop1Prog) (consTierEnv (t := 0) a ρ)) =
      List.tail := by
    funext a
    exact evalTiered_dropAtTier0 oneDrop1Prog a ρ
  rw [hdrop, drop_iterate_tail]

private def revTakePowProg (D : Nat) (Γ : List Nat) (xIdx : Fin Γ.length) (hx : 1 ≤ Γ[xIdx])
    (src acc : TieredWordProg Γ 0) : TieredWordProg Γ 0 :=
  foldPowWithDrop D Γ xIdx hx oneDrop1Prog src acc (consHeadBitStep Γ)

private theorem maxTier_revTakePowProg (D : Nat) (Γ : List Nat) (xIdx : Fin Γ.length)
    (hx : 1 ≤ Γ[xIdx]) (src acc : TieredWordProg Γ 0)
    (hsrc : src.maxTier ≤ 1) (hacc : acc.maxTier ≤ 1) (hΓ : Γ.foldl max 0 ≤ 1) :
    (revTakePowProg D Γ xIdx hx src acc).maxTier ≤ 1 :=
  maxTier_foldPowWithDrop D Γ xIdx hx oneDrop1Prog src acc (consHeadBitStep Γ)
    (by decide) hsrc hacc (maxTier_consHeadBitStep Γ hΓ) hΓ

private theorem evalTiered_revTakePowProg (D : Nat) (Γ : List Nat) (xIdx : Fin Γ.length)
    (hx : 1 ≤ Γ[xIdx]) (src acc : TieredWordProg Γ 0) (ρ : TierEnv Γ) :
    evalTiered (revTakePowProg D Γ xIdx hx src acc) ρ =
      (takePad false ((ρ xIdx).length ^ D) (evalTiered src ρ)).reverse ++ evalTiered acc ρ := by
  dsimp only [revTakePowProg]
  rw [evalTiered_foldPowWithDrop]
  have hf : (fun idx a => evalTiered (consHeadBitStep Γ)
      (consTierEnv (t := 0) (Nat.iterate (fun w => evalTiered oneDrop1Prog (fun _ => w)) idx (evalTiered src ρ))
        (consTierEnv (t := 0) a ρ))) =
      (fun idx a => ((evalTiered src ρ).drop idx).headD false :: a) := by
    funext idx a
    rw [evalTiered_consHeadBitStep]
    have hit : Nat.iterate (fun w => evalTiered oneDrop1Prog (fun _ => w)) idx (evalTiered src ρ) =
        (evalTiered src ρ).drop idx := drop_iterate_tail idx _
    rw [hit]
  rw [hf, foldRange_revTakePad]

private def revTake2KProg (D : Nat) (Γ : List Nat) (xIdx : Fin Γ.length) (hx : 1 ≤ Γ[xIdx])
    (src acc : TieredWordProg Γ 0) : TieredWordProg Γ 0 :=
  revTakePowProg D Γ xIdx hx (dropKProg D Γ xIdx hx src) (revTakePowProg D Γ xIdx hx src acc)

private theorem maxTier_revTake2KProg (D : Nat) (Γ : List Nat) (xIdx : Fin Γ.length)
    (hx : 1 ≤ Γ[xIdx]) (src acc : TieredWordProg Γ 0)
    (hsrc : src.maxTier ≤ 1) (hacc : acc.maxTier ≤ 1) (hΓ : Γ.foldl max 0 ≤ 1) :
    (revTake2KProg D Γ xIdx hx src acc).maxTier ≤ 1 :=
  maxTier_revTakePowProg D Γ xIdx hx _ _
    (maxTier_dropKProg D Γ xIdx hx src hsrc hΓ)
    (maxTier_revTakePowProg D Γ xIdx hx src acc hsrc hacc hΓ) hΓ

private theorem evalTiered_revTake2KProg (D : Nat) (Γ : List Nat) (xIdx : Fin Γ.length)
    (hx : 1 ≤ Γ[xIdx]) (src acc : TieredWordProg Γ 0) (ρ : TierEnv Γ) :
    evalTiered (revTake2KProg D Γ xIdx hx src acc) ρ =
      (takePad false (2 * (ρ xIdx).length ^ D) (evalTiered src ρ)).reverse ++ evalTiered acc ρ := by
  dsimp only [revTake2KProg]
  rw [evalTiered_revTakePowProg, evalTiered_dropKProg, evalTiered_revTakePowProg,
    Nat.two_mul, takePad_add, List.reverse_append, List.append_assoc]

private def appendTake2KProg (D : Nat) (Γ : List Nat) (xIdx : Fin Γ.length) (hx : 1 ≤ Γ[xIdx])
    (src acc : TieredWordProg Γ 0) : TieredWordProg Γ 0 :=
  revTake2KProg D Γ xIdx hx (revTake2KProg D Γ xIdx hx src (.nil Γ 0)) acc

private theorem maxTier_appendTake2KProg (D : Nat) (Γ : List Nat) (xIdx : Fin Γ.length)
    (hx : 1 ≤ Γ[xIdx]) (src acc : TieredWordProg Γ 0)
    (hsrc : src.maxTier ≤ 1) (hacc : acc.maxTier ≤ 1) (hΓ : Γ.foldl max 0 ≤ 1) :
    (appendTake2KProg D Γ xIdx hx src acc).maxTier ≤ 1 :=
  maxTier_revTake2KProg D Γ xIdx hx _ acc
    (maxTier_revTake2KProg D Γ xIdx hx src (.nil Γ 0) hsrc
      (maxTier_nil_le_one (by decide) hΓ) hΓ)
    hacc hΓ

private theorem evalTiered_appendTake2KProg (D : Nat) (Γ : List Nat) (xIdx : Fin Γ.length)
    (hx : 1 ≤ Γ[xIdx]) (src acc : TieredWordProg Γ 0) (ρ : TierEnv Γ) :
    evalTiered (appendTake2KProg D Γ xIdx hx src acc) ρ =
      takePad false (2 * (ρ xIdx).length ^ D) (evalTiered src ρ) ++ evalTiered acc ρ := by
  dsimp only [appendTake2KProg]
  rw [evalTiered_revTake2KProg, evalTiered_revTake2KProg, evalTiered_nil, List.append_nil,
    takePad_self false _ _ (by simp [takePad_length]), List.reverse_reverse]

private def encQTerm (q : Nat) : Word :=
  List.replicate q true ++ [false]

private def encSym2 : BinaryMachine.Symbol → Word
  | none => [false, false]
  | some false => [true, false]
  | some true => [true, true]

private def encSym2Rev : BinaryMachine.Symbol → Word
  | none => [false, false]
  | some false => [false, true]
  | some true => [true, true]

private theorem encSym2_length (s : BinaryMachine.Symbol) : (encSym2 s).length = 2 := by
  cases s with | none => rfl | some b => cases b <;> rfl

private theorem encSym2Rev_length (s : BinaryMachine.Symbol) : (encSym2Rev s).length = 2 := by
  cases s with | none => rfl | some b => cases b <;> rfl

private theorem encSym2_reverse (s : BinaryMachine.Symbol) : (encSym2 s).reverse = encSym2Rev s := by
  cases s with | none => rfl | some b => cases b <;> rfl

private theorem flatMap_encSym2_length (ss : List BinaryMachine.Symbol) :
    (ss.flatMap encSym2).length = 2 * ss.length := by
  induction ss with
  | nil => simp
  | cons s ss ih =>
      rw [List.flatMap_cons, List.length_append, encSym2_length, ih, List.length_cons]
      omega

private def padSymBlock (K : Nat) (ss : List BinaryMachine.Symbol) : Word :=
  takePad false (2 * K) (ss.flatMap encSym2)

private theorem padSymBlock_length (K : Nat) (ss : List BinaryMachine.Symbol) :
    (padSymBlock K ss).length = 2 * K :=
  takePad_length false (2 * K) _

private theorem padSymBlock_eq_append_replicate (K : Nat) (ss : List BinaryMachine.Symbol)
    (hss : ss.length ≤ K) :
    padSymBlock K ss = ss.flatMap encSym2 ++ List.replicate (2 * K - 2 * ss.length) false := by
  rw [padSymBlock, takePad_append_replicate false (2 * K) _ (by rw [flatMap_encSym2_length]; omega),
    flatMap_encSym2_length]

private theorem flatMap_encSym2_takePad (K : Nat) (ss : List BinaryMachine.Symbol) (hK : ss.length ≤ K) :
    (takePad none K ss).flatMap encSym2 = padSymBlock K ss := by
  induction K generalizing ss with
  | zero =>
      cases ss with
      | nil => simp [padSymBlock, takePad]
      | cons _ _ => simp at hK
  | succ K ih =>
      cases ss with
      | nil =>
          simp only [takePad, List.flatMap_cons, encSym2]
          have h0 := ih [] (Nat.zero_le _)
          rw [h0]
          conv_rhs => rw [padSymBlock, List.flatMap_nil, Nat.mul_succ, Nat.add_comm (2 * K) 2,
            takePad_add, List.drop_nil]
          rfl
      | cons s ss' =>
          simp only [List.length_cons] at hK
          simp only [takePad, List.flatMap_cons]
          have hih := ih ss' (by omega)
          have htake2 : takePad false 2 (encSym2 s ++ ss'.flatMap encSym2) = encSym2 s := by
            cases s with | none => rfl | some b => cases b <;> rfl
          have hdrop2 : (encSym2 s ++ ss'.flatMap encSym2).drop 2 = ss'.flatMap encSym2 := by
            cases s with | none => rfl | some b => cases b <;> rfl
          conv_rhs => rw [padSymBlock, Nat.mul_succ, Nat.add_comm (2 * K) 2, takePad_add,
            List.flatMap_cons, htake2, hdrop2]
          rw [hih, padSymBlock]

private theorem padSymBlock_cons (K : Nat) (hK : 1 ≤ K) (s : BinaryMachine.Symbol)
    (ss : List BinaryMachine.Symbol) :
    padSymBlock K (s :: ss) = encSym2 s ++ takePad false (2 * K - 2) (ss.flatMap encSym2) := by
  obtain ⟨K', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
  have hsub : 2 * (K' + 1) - 2 = 2 * K' := by omega
  rw [hsub, padSymBlock, List.flatMap_cons, Nat.mul_succ, Nat.add_comm (2 * K') 2, takePad_add]
  have htake2 : takePad false 2 (encSym2 s ++ ss.flatMap encSym2) = encSym2 s := by
    cases s with | none => rfl | some b => cases b <;> rfl
  have hdrop2 : (encSym2 s ++ ss.flatMap encSym2).drop 2 = ss.flatMap encSym2 := by
    cases s with | none => rfl | some b => cases b <;> rfl
  rw [htake2, hdrop2]

private theorem padSymBlock_headD_eq (K : Nat) (hK : 1 ≤ K) (ss : List BinaryMachine.Symbol) :
    padSymBlock K ss = encSym2 (ss.headD none) ++ takePad false (2 * K - 2) (ss.tail.flatMap encSym2) := by
  cases ss with
  | nil =>
      simp only [List.headD_nil, List.tail_nil, List.flatMap_nil, padSymBlock]
      conv_lhs => rw [show 2 * K = 2 + (2 * K - 2) by omega, takePad_add, List.drop_nil]
      rfl
  | cons s ss' => exact padSymBlock_cons K hK s ss'

private theorem padSymBlock_drop2_take (K : Nat) (hK : 1 ≤ K) (ss : List BinaryMachine.Symbol)
    (hss : ss.length ≤ K) :
    takePad false (2 * K) ((padSymBlock K ss).drop 2) = padSymBlock K ss.tail := by
  rw [padSymBlock_headD_eq K hK ss]
  have hdrop2 : (encSym2 (ss.headD none) ++ takePad false (2 * K - 2) (ss.tail.flatMap encSym2)).drop 2 =
      takePad false (2 * K - 2) (ss.tail.flatMap encSym2) := by
    cases ss.headD none with | none => rfl | some b => cases b <;> rfl
  rw [hdrop2]
  have htl : ss.tail.length + 1 ≤ K := by
    cases ss <;> simp only [List.tail_nil, List.tail_cons, List.length_nil, List.length_cons] at hss ⊢ <;> omega
  have hsl : (ss.tail.flatMap encSym2).length ≤ 2 * K - 2 := by
    rw [flatMap_encSym2_length]; omega
  rw [takePad_append_replicate false (2 * K - 2) _ hsl]
  have hlen_sub : (ss.tail.flatMap encSym2 ++
      List.replicate (2 * K - 2 - (ss.tail.flatMap encSym2).length) false).length = 2 * K - 2 := by
    rw [List.length_append, List.length_replicate]; omega
  rw [takePad_append_replicate false (2 * K) _ (by rw [hlen_sub]; omega), hlen_sub,
    padSymBlock_eq_append_replicate K ss.tail (by omega), List.append_assoc, ← List.replicate_add]
  congr 2; rw [flatMap_encSym2_length]; omega

private theorem padSymBlock_append_sym (K : Nat) (hK : 1 ≤ K) (s : BinaryMachine.Symbol)
    (ss : List BinaryMachine.Symbol) :
    takePad false (2 * K) (encSym2 s ++ padSymBlock K ss) = padSymBlock K (s :: ss) := by
  rw [padSymBlock_cons K hK s ss]
  conv_lhs => rw [show 2 * K = 2 + (2 * K - 2) by omega, takePad_add]
  have htake2 : takePad false 2 (encSym2 s ++ padSymBlock K ss) = encSym2 s := by
    cases s with | none => rfl | some b => cases b <;> rfl
  have hdrop2 : (encSym2 s ++ padSymBlock K ss).drop 2 = padSymBlock K ss := by
    cases s with | none => rfl | some b => cases b <;> rfl
  rw [htake2, hdrop2, padSymBlock, takePad_takePad_of_le false (2 * K - 2) (2 * K) _ (by omega)]

private def encBMConfig (K : Nat) (c : BinaryMachine.Config) : Word :=
  encQTerm c.1 ++ encSym2 c.2.2.1 ++ padSymBlock K c.2.1 ++ padSymBlock K c.2.2.2

private def encSymListTiered (Γ : List Nat) (w : TieredWordProg Γ 1) : TieredWordProg Γ 0 :=
  let step0 : TieredWordProg (0 :: 1 :: Γ) 0 :=
    .cons1 (.cons0 (.var ⟨0, by simp⟩ 0 (Nat.le_refl _)))
  let step1 : TieredWordProg (0 :: 1 :: Γ) 0 :=
    .cons1 (.cons1 (.var ⟨0, by simp⟩ 0 (Nat.le_refl _)))
  .wordRec 0 0 (Nat.le_refl 0) w (.nil Γ 0) step0 step1

private theorem maxTier_encSymListTiered (Γ : List Nat) (w : TieredWordProg Γ 1)
    (hw : w.maxTier ≤ 1) (hΓ : Γ.foldl max 0 ≤ 1) :
    (encSymListTiered Γ w).maxTier ≤ 1 := by
  have hΓ' := cons_foldl_max_le_one (Nat.zero_le 1) (cons_foldl_max_le_one (Nat.le_refl 1) hΓ)
  have hv := maxTier_var_le_one (Γ := 0 :: 1 :: Γ) ⟨0, by simp⟩ 0 (Nat.le_refl _) hΓ'
  have hn := maxTier_nil_le_one (r := 0) (Nat.zero_le 1) hΓ
  dsimp only [encSymListTiered]
  simp only [TieredWordProg.maxTier]
  exact Nat.max_le.mpr ⟨by omega, Nat.max_le.mpr ⟨hw, Nat.max_le.mpr ⟨hn, Nat.max_le.mpr ⟨hv, hv⟩⟩⟩⟩

private theorem evalTiered_encSymListTiered (Γ : List Nat) (w : TieredWordProg Γ 1) (ρ : TierEnv Γ) :
    evalTiered (encSymListTiered Γ w) ρ = (evalTiered w ρ |>.map some).flatMap encSym2 := by
  dsimp only [encSymListTiered]
  rw [evalTiered_wordRec]
  have haux : ∀ u : Word,
      evalWordRec ([] : Word)
        (fun _ prev => true :: false :: prev) (fun _ prev => true :: true :: prev) u =
        (u.map some).flatMap encSym2 := by
    intro u
    induction u with
    | nil => rfl
    | cons b us ih =>
        cases b <;> simp only [evalWordRec, List.map_cons, List.flatMap_cons, encSym2, ih, List.cons_append,
          List.nil_append]
  exact haux (evalTiered w ρ)

private def readSym2Prog {Γ : List Nat} (w : TieredWordProg Γ 0)
    (onNone onFalse onTrue : TieredWordProg Γ 0) : TieredWordProg Γ 0 :=
  .cases w onNone
    onNone
    (.cases (.tail w) onFalse onFalse onTrue)

private theorem maxTier_readSym2Prog {Γ : List Nat} (w onN onF onT : TieredWordProg Γ 0)
    (hw : w.maxTier ≤ 1) (hn : onN.maxTier ≤ 1) (hf : onF.maxTier ≤ 1) (ht : onT.maxTier ≤ 1) :
    (readSym2Prog w onN onF onT).maxTier ≤ 1 := by
  simp only [readSym2Prog, TieredWordProg.maxTier]
  omega

private theorem evalTiered_readSym2Prog {Γ : List Nat} (w onN onF onT : TieredWordProg Γ 0)
    (ρ : TierEnv Γ) (s : BinaryMachine.Symbol) (rest : Word)
    (heq : evalTiered w ρ = encSym2 s ++ rest) :
    evalTiered (readSym2Prog w onN onF onT) ρ =
      Option.casesOn s (evalTiered onN ρ) (fun b => cond b (evalTiered onT ρ) (evalTiered onF ρ)) := by
  dsimp only [readSym2Prog]
  rw [evalTiered_cases, heq]
  cases s with
  | none => rfl
  | some b =>
      cases b <;>
        simp only [encSym2, List.cons_append, List.nil_append, evalTiered_cases,
          evalTiered_tail, heq, List.tail_cons, cond]

private def decodeQBranch (Q qIdx : Nat) {Γ : List Nat}
    (onSym : Nat → BinaryMachine.Symbol → TieredWordProg Γ 0 → TieredWordProg Γ 0)
    (fallback scrut : TieredWordProg Γ 0) : TieredWordProg Γ 0 :=
  if _hq : qIdx < Q then
    let afterQ := TieredWordProg.tail scrut
    let body := TieredWordProg.tail (.tail afterQ)
    .cases scrut fallback
      (readSym2Prog afterQ (onSym qIdx none body) (onSym qIdx (some false) body)
        (onSym qIdx (some true) body))
      (decodeQBranch Q (qIdx + 1) onSym fallback afterQ)
  else fallback

private theorem maxTier_decodeQBranch (Q qIdx : Nat) {Γ : List Nat}
    (onSym : Nat → BinaryMachine.Symbol → TieredWordProg Γ 0 → TieredWordProg Γ 0)
    (fallback scrut : TieredWordProg Γ 0)
    (hs : scrut.maxTier ≤ 1) (hfb : fallback.maxTier ≤ 1)
    (hon : ∀ q s b, b.maxTier ≤ 1 → (onSym q s b).maxTier ≤ 1) :
    (decodeQBranch Q qIdx onSym fallback scrut).maxTier ≤ 1 := by
  if hq : qIdx < Q then
    rw [decodeQBranch]; simp only [hq, ↓reduceDIte]
    have hrec := maxTier_decodeQBranch Q (qIdx + 1) onSym fallback (.tail scrut) hs hfb hon
    have hr := maxTier_readSym2Prog (.tail scrut)
      (onSym qIdx none (.tail (.tail (.tail scrut))))
      (onSym qIdx (some false) (.tail (.tail (.tail scrut))))
      (onSym qIdx (some true) (.tail (.tail (.tail scrut))))
      hs (hon _ _ _ hs) (hon _ _ _ hs) (hon _ _ _ hs)
    simp only [TieredWordProg.maxTier] at hr hrec ⊢
    omega
  else
    rw [decodeQBranch]; simp only [hq, ↓reduceDIte]
    exact hfb
termination_by Q - qIdx

private theorem evalTiered_decodeQBranch (Q : Nat) {Γ : List Nat}
    (onSym : Nat → BinaryMachine.Symbol → TieredWordProg Γ 0 → TieredWordProg Γ 0)
    (fallback scrut : TieredWordProg Γ 0) (ρ : TierEnv Γ)
    (hon : ∀ q s (b₁ b₂ : TieredWordProg Γ 0), evalTiered b₁ ρ = evalTiered b₂ ρ →
      evalTiered (onSym q s b₁) ρ = evalTiered (onSym q s b₂) ρ) :
    ∀ (q k : Nat) (h : BinaryMachine.Symbol) (body : Word) (bodyProg : TieredWordProg Γ 0),
      q + k < Q →
      evalTiered scrut ρ = encQTerm q ++ encSym2 h ++ body →
      evalTiered bodyProg ρ = body →
      evalTiered (decodeQBranch Q k onSym fallback scrut) ρ =
        evalTiered (onSym (q + k) h bodyProg) ρ := by
  intro q
  induction q generalizing scrut with
  | zero =>
      intro k h body bodyProg hqk heq hb
      rw [decodeQBranch]; simp only [show k < Q by omega, ↓reduceDIte]
      rw [evalTiered_cases, heq]
      simp only [encQTerm, List.replicate_zero, List.nil_append, List.cons_append]
      have haq : evalTiered (.tail scrut) ρ = encSym2 h ++ body := by
        simp [evalTiered_tail, heq, encQTerm]
      have hbody : evalTiered (.tail (.tail (.tail scrut))) ρ = body := by
        rw [evalTiered_tail, evalTiered_tail, haq]
        cases h with | none => rfl | some b => cases b <;> rfl
      rw [evalTiered_readSym2Prog _ _ _ _ ρ h body haq]
      cases h with
      | none => simpa using hon _ _ _ bodyProg (hbody.trans hb.symm)
      | some b => cases b <;> simpa using hon _ _ _ bodyProg (hbody.trans hb.symm)
  | succ q ih =>
      intro k h body bodyProg hqk heq hb
      rw [decodeQBranch]; simp only [show k < Q by omega, ↓reduceDIte]
      rw [evalTiered_cases, heq]
      simp only [encQTerm, List.replicate_succ, List.cons_append]
      have htail : evalTiered (.tail scrut) ρ = encQTerm q ++ encSym2 h ++ body := by
        simp [evalTiered_tail, heq, encQTerm, List.replicate_succ]
      have hres := ih (.tail scrut) (k + 1) h body bodyProg (by omega) htail hb
      simpa only [show q + (k + 1) = q + 1 + k by omega] using hres

private def bmActionProg (p : BinaryMachine.Program) (D : Nat)
    (q : Nat) (h : BinaryMachine.Symbol) (bodyProg : TieredWordProg [0, 1] 0) :
    TieredWordProg [0, 1] 0 :=
  let Γ := [0, 1]
  let xIdx : Fin Γ.length := ⟨1, by decide⟩
  let hx : 1 ≤ Γ[xIdx] := by decide
  let unchanged := consConstProg (encQTerm q ++ encSym2 h) bodyProg
  match BinaryMachine.lookup p q h with
  | none => unchanged
  | some (q', op) =>
      if q' < p.length then
        if op = 1 then
          let blockLOnly := appendTake2KProg D Γ xIdx hx bodyProg (.nil Γ 0)
          let blockR := dropKProg D Γ xIdx hx (dropKProg D Γ xIdx hx bodyProg)
          let newBlockR := appendTake2KProg D Γ xIdx hx (consConstProg (encSym2 h) blockR) (.nil Γ 0)
          let newBlocks := appendTake2KProg D Γ xIdx hx (dropConstProg 2 blockLOnly) newBlockR
          readSym2Prog blockLOnly
            (consConstProg (encQTerm q' ++ encSym2 none) newBlocks)
            (consConstProg (encQTerm q' ++ encSym2 (some false)) newBlocks)
            (consConstProg (encQTerm q' ++ encSym2 (some true)) newBlocks)
        else if op = 2 then
          let blockR := dropKProg D Γ xIdx hx (dropKProg D Γ xIdx hx bodyProg)
          let newBlockR := appendTake2KProg D Γ xIdx hx (dropConstProg 2 blockR) (.nil Γ 0)
          let newBlocks := appendTake2KProg D Γ xIdx hx (consConstProg (encSym2 h) bodyProg) newBlockR
          readSym2Prog blockR
            (consConstProg (encQTerm q' ++ encSym2 none) newBlocks)
            (consConstProg (encQTerm q' ++ encSym2 (some false)) newBlocks)
            (consConstProg (encQTerm q' ++ encSym2 (some true)) newBlocks)
        else if op = 3 then
          consConstProg (encQTerm q' ++ encSym2 none) bodyProg
        else if op = 4 then
          consConstProg (encQTerm q' ++ encSym2 (some false)) bodyProg
        else if op = 5 then
          consConstProg (encQTerm q' ++ encSym2 (some true)) bodyProg
        else unchanged
      else unchanged

private theorem maxTier_bmActionProg (p : BinaryMachine.Program) (D : Nat)
    (q : Nat) (h : BinaryMachine.Symbol) (bodyProg : TieredWordProg [0, 1] 0)
    (hb : bodyProg.maxTier ≤ 1) :
    (bmActionProg p D q h bodyProg).maxTier ≤ 1 := by
  have hΓ : ([0, 1] : List Nat).foldl max 0 ≤ 1 := by decide
  have hn0 : (TieredWordProg.nil [0, 1] 0).maxTier ≤ 1 := maxTier_nil_le_one (by decide) hΓ
  dsimp only [bmActionProg]
  have hunc : (consConstProg (encQTerm q ++ encSym2 h) bodyProg).maxTier ≤ 1 := by
    rw [maxTier_consConstProg]; exact hb
  cases BinaryMachine.lookup p q h with
  | none => exact hunc
  | some ins =>
      dsimp only
      split_ifs
      · have hbL := maxTier_appendTake2KProg D [0, 1] ⟨1, by decide⟩ (by decide) bodyProg (.nil [0, 1] 0)
          hb hn0 hΓ
        have hbR := maxTier_dropKProg D [0, 1] ⟨1, by decide⟩ (by decide) _
          (maxTier_dropKProg D [0, 1] ⟨1, by decide⟩ (by decide) bodyProg hb hΓ) hΓ
        have hnR := maxTier_appendTake2KProg D [0, 1] ⟨1, by decide⟩ (by decide)
          (consConstProg (encSym2 h) _) (.nil [0, 1] 0)
          (by rw [maxTier_consConstProg]; exact hbR) hn0 hΓ
        have hnB := maxTier_appendTake2KProg D [0, 1] ⟨1, by decide⟩ (by decide)
          (dropConstProg 2 _) _ (by rw [maxTier_dropConstProg]; exact hbL) hnR hΓ
        apply maxTier_readSym2Prog _ _ _ _ hbL <;> (rw [maxTier_consConstProg]; exact hnB)
      · have hbR := maxTier_dropKProg D [0, 1] ⟨1, by decide⟩ (by decide) _
          (maxTier_dropKProg D [0, 1] ⟨1, by decide⟩ (by decide) bodyProg hb hΓ) hΓ
        have hnR := maxTier_appendTake2KProg D [0, 1] ⟨1, by decide⟩ (by decide)
          (dropConstProg 2 _) (.nil [0, 1] 0) (by rw [maxTier_dropConstProg]; exact hbR) hn0 hΓ
        have hnB := maxTier_appendTake2KProg D [0, 1] ⟨1, by decide⟩ (by decide)
          (consConstProg (encSym2 h) bodyProg) _
          (by rw [maxTier_consConstProg]; exact hb) hnR hΓ
        apply maxTier_readSym2Prog _ _ _ _ hbR <;> (rw [maxTier_consConstProg]; exact hnB)
      · rw [maxTier_consConstProg]; exact hb
      · rw [maxTier_consConstProg]; exact hb
      · rw [maxTier_consConstProg]; exact hb
      · exact hunc
      · exact hunc

private theorem evalTiered_bmActionProg (p : BinaryMachine.Program) (D : Nat)
    (q : Nat) (h : BinaryMachine.Symbol) (l r : List BinaryMachine.Symbol)
    (x' : Word) (K : Nat) (hK_eq : K = x'.length ^ D) (hK_pos : 1 ≤ K)
    (hl : l.length + 1 ≤ K) (hr : r.length + 1 ≤ K)
    (bodyProg : TieredWordProg [0, 1] 0) (cfgWord : Word)
    (hb : evalTiered bodyProg (consTierEnv (t := 0) cfgWord (fun _ => x')) =
      padSymBlock K l ++ padSymBlock K r) :
    evalTiered (bmActionProg p D q h bodyProg) (consTierEnv (t := 0) cfgWord (fun _ => x')) =
      encBMConfig K ((BinaryMachine.step p (q, l, h, r)).getD (q, l, h, r)) := by
  let ρ : TierEnv [0, 1] := consTierEnv (t := 0) cfgWord (fun _ => x')
  have hρ1 : (ρ ⟨1, by decide⟩).length ^ D = K := hK_eq.symm
  have hblockL_len : (padSymBlock K l).length = 2 * K := padSymBlock_length K l
  have hbodyL : evalTiered (appendTake2KProg D [0, 1] ⟨1, by decide⟩ (by decide) bodyProg (.nil [0, 1] 0)) ρ =
      padSymBlock K l := by
    rw [evalTiered_appendTake2KProg, hb, hρ1, evalTiered_nil, List.append_nil,
      takePad_append_right false _ _ _ hblockL_len]
  have hbodyR : evalTiered (dropKProg D [0, 1] ⟨1, by decide⟩ (by decide)
      (dropKProg D [0, 1] ⟨1, by decide⟩ (by decide) bodyProg)) ρ = padSymBlock K r := by
    rw [evalTiered_dropKProg, evalTiered_dropKProg, hb, hρ1, List.drop_drop, ← Nat.two_mul,
      ← hblockL_len, drop_append_exact]
  dsimp only [bmActionProg, BinaryMachine.step]
  cases hlu : BinaryMachine.lookup p q h with
  | none =>
      simp only [Option.bind_none, Option.getD_none, evalTiered_consConstProg, hb, encBMConfig, List.append_assoc]
  | some ins =>
      rcases ins with ⟨q', op⟩
      simp only [Option.bind_some]
      split_ifs with hq' hop1 hop2 hop3 hop4 hop5
      · subst hop1
        have hnewR : evalTiered (appendTake2KProg D [0, 1] ⟨1, by decide⟩ (by decide)
            (consConstProg (encSym2 h) (dropKProg D [0, 1] ⟨1, by decide⟩ (by decide)
              (dropKProg D [0, 1] ⟨1, by decide⟩ (by decide) bodyProg))) (.nil [0, 1] 0)) ρ =
            padSymBlock K (h :: r) := by
          rw [evalTiered_appendTake2KProg, evalTiered_consConstProg, hbodyR, hρ1, evalTiered_nil,
            List.append_nil, padSymBlock_append_sym K hK_pos h r]
        have hnewL : evalTiered (appendTake2KProg D [0, 1] ⟨1, by decide⟩ (by decide)
            (dropConstProg 2 (appendTake2KProg D [0, 1] ⟨1, by decide⟩ (by decide) bodyProg (.nil [0, 1] 0)))
            (appendTake2KProg D [0, 1] ⟨1, by decide⟩ (by decide)
              (consConstProg (encSym2 h) (dropKProg D [0, 1] ⟨1, by decide⟩ (by decide)
                (dropKProg D [0, 1] ⟨1, by decide⟩ (by decide) bodyProg))) (.nil [0, 1] 0))) ρ =
            padSymBlock K l.tail ++ padSymBlock K (h :: r) := by
          rw [evalTiered_appendTake2KProg, evalTiered_dropConstProg, hbodyL, hnewR, hρ1,
            padSymBlock_drop2_take K hK_pos l (by omega)]
        rw [evalTiered_readSym2Prog _ _ _ _ ρ (l.headD none) _ (hbodyL.trans (padSymBlock_headD_eq K hK_pos l))]
        have hact : (BinaryMachine.action 1 (l, h, r)).map (q', ·) =
            some (q', BinaryMachine.left (l, h, r)) := rfl
        rw [hact, Option.getD_some]
        cases l with
        | nil =>
            simp only [BinaryMachine.left, List.headD_nil, List.head?_nil, List.tail_nil, Option.getD_none,
              evalTiered_consConstProg, hnewL, encBMConfig, List.append_assoc]
        | cons s0 _ =>
            cases s0 with
            | none =>
                simp only [BinaryMachine.left, List.headD_cons, List.head?_cons, List.tail_cons, Option.getD_some,
                  evalTiered_consConstProg, hnewL, encBMConfig, List.append_assoc]
            | some b =>
                cases b <;>
                  simp only [BinaryMachine.left, List.headD_cons, List.head?_cons, List.tail_cons, Option.getD_some,
                    cond, evalTiered_consConstProg, hnewL, encBMConfig, List.append_assoc]
      · subst hop2
        have hnewR : evalTiered (appendTake2KProg D [0, 1] ⟨1, by decide⟩ (by decide)
            (dropConstProg 2 (dropKProg D [0, 1] ⟨1, by decide⟩ (by decide)
              (dropKProg D [0, 1] ⟨1, by decide⟩ (by decide) bodyProg))) (.nil [0, 1] 0)) ρ =
            padSymBlock K r.tail := by
          rw [evalTiered_appendTake2KProg, evalTiered_dropConstProg, hbodyR, hρ1, evalTiered_nil,
            List.append_nil, padSymBlock_drop2_take K hK_pos r (by omega)]
        have hnewL : evalTiered (appendTake2KProg D [0, 1] ⟨1, by decide⟩ (by decide)
            (consConstProg (encSym2 h) bodyProg)
            (appendTake2KProg D [0, 1] ⟨1, by decide⟩ (by decide)
              (dropConstProg 2 (dropKProg D [0, 1] ⟨1, by decide⟩ (by decide)
                (dropKProg D [0, 1] ⟨1, by decide⟩ (by decide) bodyProg))) (.nil [0, 1] 0))) ρ =
            padSymBlock K (h :: l) ++ padSymBlock K r.tail := by
          rw [evalTiered_appendTake2KProg, evalTiered_consConstProg, hb, hnewR, hρ1]
          have hle : 2 * K ≤ (encSym2 h ++ padSymBlock K l).length := by
            rw [List.length_append, encSym2_length, hblockL_len]; omega
          rw [← List.append_assoc, takePad_append_of_le false _ _ _ hle, padSymBlock_append_sym K hK_pos h l]
        rw [evalTiered_readSym2Prog _ _ _ _ ρ (r.headD none) _ (hbodyR.trans (padSymBlock_headD_eq K hK_pos r))]
        have hact : (BinaryMachine.action 2 (l, h, r)).map (q', ·) =
            some (q', BinaryMachine.right (l, h, r)) := rfl
        rw [hact, Option.getD_some]
        cases r with
        | nil =>
            simp only [BinaryMachine.right, List.headD_nil, List.head?_nil, List.tail_nil, Option.getD_none,
              evalTiered_consConstProg, hnewL, encBMConfig, List.append_assoc]
        | cons s0 _ =>
            cases s0 with
            | none =>
                simp only [BinaryMachine.right, List.headD_cons, List.head?_cons, List.tail_cons, Option.getD_some,
                  evalTiered_consConstProg, hnewL, encBMConfig, List.append_assoc]
            | some b =>
                cases b <;>
                  simp only [BinaryMachine.right, List.headD_cons, List.head?_cons, List.tail_cons, Option.getD_some,
                    cond, evalTiered_consConstProg, hnewL, encBMConfig, List.append_assoc]
      · subst hop3
        have hact : (BinaryMachine.action 3 (l, h, r)).map (q', ·) = some (q', l, none, r) := rfl
        simp only [hact, Option.getD_some, evalTiered_consConstProg, hb, encBMConfig, List.append_assoc]
      · subst hop4
        have hact : (BinaryMachine.action 4 (l, h, r)).map (q', ·) = some (q', l, some false, r) := rfl
        simp only [hact, Option.getD_some, evalTiered_consConstProg, hb, encBMConfig, List.append_assoc]
      · subst hop5
        have hact : (BinaryMachine.action 5 (l, h, r)).map (q', ·) = some (q', l, some true, r) := rfl
        simp only [hact, Option.getD_some, evalTiered_consConstProg, hb, encBMConfig, List.append_assoc]
      · have hact : BinaryMachine.action op (l, h, r) = none := by
          simp [BinaryMachine.action, hop1, hop2, hop3, hop4, hop5]
        simp only [hact, Option.map_none, Option.getD_none, evalTiered_consConstProg, hb, encBMConfig,
          List.append_assoc]
      · simp only [Option.getD_none, evalTiered_consConstProg, hb, encBMConfig, List.append_assoc]

private theorem evalTiered_drop_encBMConfig (K q : Nat) (h : BinaryMachine.Symbol)
    (l r : List BinaryMachine.Symbol) (ρ : TierEnv [0, 1])
    (hv : evalTiered (.var (Γ := [0, 1]) ⟨0, by simp⟩ 0 (Nat.le_refl _)) ρ =
      encBMConfig K (q, l, h, r)) :
    evalTiered (dropConstProg (q + 3) (.var (Γ := [0, 1]) ⟨0, by simp⟩ 0 (Nat.le_refl _))) ρ =
      padSymBlock K l ++ padSymBlock K r := by
  rw [evalTiered_dropConstProg, hv]
  simp only [encBMConfig]
  have hlen : (encQTerm q ++ encSym2 h).length = q + 3 := by
    simp [encQTerm, encSym2_length]
  rw [List.append_assoc (encQTerm q ++ encSym2 h), List.append_assoc,
    ← List.append_assoc (encQTerm q), ← hlen, drop_append_exact]

private def bmStepProg (p : BinaryMachine.Program) (D : Nat) : TieredWordProg [0, 1] 0 :=
  decodeQBranch (p.length + 1) 0 (bmActionProg p D) (.var ⟨0, by simp⟩ 0 (Nat.le_refl _))
    (.var ⟨0, by simp⟩ 0 (Nat.le_refl _))

private theorem maxTier_bmStepProg (p : BinaryMachine.Program) (D : Nat) :
    (bmStepProg p D).maxTier ≤ 1 := by
  apply maxTier_decodeQBranch
  · decide
  · decide
  · intro q s _ hb
    exact maxTier_bmActionProg p D q s _ hb

private theorem evalTiered_readSym2Prog_congr {Γ : List Nat} (w₁ w₂ onN₁ onN₂ onF₁ onF₂ onT₁ onT₂ : TieredWordProg Γ 0)
    (ρ : TierEnv Γ)
    (hw : evalTiered w₁ ρ = evalTiered w₂ ρ)
    (hn : evalTiered onN₁ ρ = evalTiered onN₂ ρ)
    (hf : evalTiered onF₁ ρ = evalTiered onF₂ ρ)
    (ht : evalTiered onT₁ ρ = evalTiered onT₂ ρ) :
    evalTiered (readSym2Prog w₁ onN₁ onF₁ onT₁) ρ = evalTiered (readSym2Prog w₂ onN₂ onF₂ onT₂) ρ := by
  simp only [readSym2Prog, evalTiered_cases, evalTiered_tail, hw, hn, hf, ht]

private theorem evalTiered_bmStepProg (p : BinaryMachine.Program) (D : Nat)
    (c : BinaryMachine.Config) (hcq : c.1 < p.length + 1)
    (x' : Word) (K : Nat) (hK_eq : K = x'.length ^ D) (hK_pos : 1 ≤ K)
    (hl : c.2.1.length + 1 ≤ K) (hr : c.2.2.2.length + 1 ≤ K) :
    evalTiered (bmStepProg p D) (consTierEnv (t := 0) (encBMConfig K c) (fun _ => x')) =
      encBMConfig K ((BinaryMachine.step p c).getD c) := by
  rcases c with ⟨q, l, h, r⟩
  let ρ : TierEnv [0, 1] := consTierEnv (t := 0) (encBMConfig K (q, l, h, r)) (fun _ => x')
  dsimp only [bmStepProg]
  have hon : ∀ q₀ s (b₁ b₂ : TieredWordProg [0, 1] 0), evalTiered b₁ ρ = evalTiered b₂ ρ →
      evalTiered (bmActionProg p D q₀ s b₁) ρ = evalTiered (bmActionProg p D q₀ s b₂) ρ := by
    intro q₀ s b₁ b₂ hbe
    dsimp only [bmActionProg]
    cases BinaryMachine.lookup p q₀ s with
    | none => simp [evalTiered_consConstProg, hbe]
    | some ins =>
        rcases ins with ⟨q', op⟩
        dsimp only
        split_ifs
        · have heqL : evalTiered (appendTake2KProg D [0, 1] ⟨1, by decide⟩ (by decide) b₁ (.nil [0, 1] 0)) ρ =
              evalTiered (appendTake2KProg D [0, 1] ⟨1, by decide⟩ (by decide) b₂ (.nil [0, 1] 0)) ρ := by
            simp only [evalTiered_appendTake2KProg, hbe]
          have heqR : evalTiered (dropKProg D [0, 1] ⟨1, by decide⟩ (by decide)
              (dropKProg D [0, 1] ⟨1, by decide⟩ (by decide) b₁)) ρ =
              evalTiered (dropKProg D [0, 1] ⟨1, by decide⟩ (by decide)
              (dropKProg D [0, 1] ⟨1, by decide⟩ (by decide) b₂)) ρ := by
            simp only [evalTiered_dropKProg, hbe]
          have heqnR : evalTiered (appendTake2KProg D [0, 1] ⟨1, by decide⟩ (by decide)
              (consConstProg (encSym2 s) (dropKProg D [0, 1] ⟨1, by decide⟩ (by decide)
                (dropKProg D [0, 1] ⟨1, by decide⟩ (by decide) b₁))) (.nil [0, 1] 0)) ρ =
              evalTiered (appendTake2KProg D [0, 1] ⟨1, by decide⟩ (by decide)
              (consConstProg (encSym2 s) (dropKProg D [0, 1] ⟨1, by decide⟩ (by decide)
                (dropKProg D [0, 1] ⟨1, by decide⟩ (by decide) b₂))) (.nil [0, 1] 0)) ρ := by
            simp only [evalTiered_appendTake2KProg, evalTiered_consConstProg, heqR]
          have heqnB : evalTiered (appendTake2KProg D [0, 1] ⟨1, by decide⟩ (by decide)
              (dropConstProg 2 (appendTake2KProg D [0, 1] ⟨1, by decide⟩ (by decide) b₁ (.nil [0, 1] 0)))
              (appendTake2KProg D [0, 1] ⟨1, by decide⟩ (by decide)
                (consConstProg (encSym2 s) (dropKProg D [0, 1] ⟨1, by decide⟩ (by decide)
                  (dropKProg D [0, 1] ⟨1, by decide⟩ (by decide) b₁))) (.nil [0, 1] 0))) ρ =
              evalTiered (appendTake2KProg D [0, 1] ⟨1, by decide⟩ (by decide)
              (dropConstProg 2 (appendTake2KProg D [0, 1] ⟨1, by decide⟩ (by decide) b₂ (.nil [0, 1] 0)))
              (appendTake2KProg D [0, 1] ⟨1, by decide⟩ (by decide)
                (consConstProg (encSym2 s) (dropKProg D [0, 1] ⟨1, by decide⟩ (by decide)
                  (dropKProg D [0, 1] ⟨1, by decide⟩ (by decide) b₂))) (.nil [0, 1] 0))) ρ := by
            simp only [evalTiered_appendTake2KProg, evalTiered_dropConstProg, heqL, heqnR]
          apply evalTiered_readSym2Prog_congr _ _ _ _ _ _ _ _ ρ heqL <;>
            simp only [evalTiered_consConstProg, heqnB]
        · have heqR : evalTiered (dropKProg D [0, 1] ⟨1, by decide⟩ (by decide)
              (dropKProg D [0, 1] ⟨1, by decide⟩ (by decide) b₁)) ρ =
              evalTiered (dropKProg D [0, 1] ⟨1, by decide⟩ (by decide)
              (dropKProg D [0, 1] ⟨1, by decide⟩ (by decide) b₂)) ρ := by
            simp only [evalTiered_dropKProg, hbe]
          have heqnR : evalTiered (appendTake2KProg D [0, 1] ⟨1, by decide⟩ (by decide)
              (dropConstProg 2 (dropKProg D [0, 1] ⟨1, by decide⟩ (by decide)
                (dropKProg D [0, 1] ⟨1, by decide⟩ (by decide) b₁))) (.nil [0, 1] 0)) ρ =
              evalTiered (appendTake2KProg D [0, 1] ⟨1, by decide⟩ (by decide)
              (dropConstProg 2 (dropKProg D [0, 1] ⟨1, by decide⟩ (by decide)
                (dropKProg D [0, 1] ⟨1, by decide⟩ (by decide) b₂))) (.nil [0, 1] 0)) ρ := by
            simp only [evalTiered_appendTake2KProg, evalTiered_dropConstProg, heqR]
          have heqnB : evalTiered (appendTake2KProg D [0, 1] ⟨1, by decide⟩ (by decide)
              (consConstProg (encSym2 s) b₁)
              (appendTake2KProg D [0, 1] ⟨1, by decide⟩ (by decide)
                (dropConstProg 2 (dropKProg D [0, 1] ⟨1, by decide⟩ (by decide)
                  (dropKProg D [0, 1] ⟨1, by decide⟩ (by decide) b₁))) (.nil [0, 1] 0))) ρ =
              evalTiered (appendTake2KProg D [0, 1] ⟨1, by decide⟩ (by decide)
              (consConstProg (encSym2 s) b₂)
              (appendTake2KProg D [0, 1] ⟨1, by decide⟩ (by decide)
                (dropConstProg 2 (dropKProg D [0, 1] ⟨1, by decide⟩ (by decide)
                  (dropKProg D [0, 1] ⟨1, by decide⟩ (by decide) b₂))) (.nil [0, 1] 0))) ρ := by
            simp only [evalTiered_appendTake2KProg, evalTiered_consConstProg, hbe, heqnR]
          apply evalTiered_readSym2Prog_congr _ _ _ _ _ _ _ _ ρ heqR <;>
            simp only [evalTiered_consConstProg, heqnB]
        · simp [evalTiered_consConstProg, hbe]
        · simp [evalTiered_consConstProg, hbe]
        · simp [evalTiered_consConstProg, hbe]
        · simp [evalTiered_consConstProg, hbe]
        · simp [evalTiered_consConstProg, hbe]
  let bodyDrop := dropConstProg (q + 3) (.var (Γ := [0, 1]) ⟨0, by simp⟩ 0 (Nat.le_refl _))
  have hbody := evalTiered_drop_encBMConfig K q h l r ρ rfl
  have hdec := evalTiered_decodeQBranch (p.length + 1) (bmActionProg p D)
    (.var ⟨0, by simp⟩ 0 (Nat.le_refl _)) (.var ⟨0, by simp⟩ 0 (Nat.le_refl _)) ρ hon
    q 0 h (padSymBlock K l ++ padSymBlock K r) bodyDrop
    (by simpa using hcq) (by simp [ρ, encBMConfig, List.append_assoc]) hbody
  rw [Nat.add_zero] at hdec
  rw [hdec]
  exact evalTiered_bmActionProg p D q h l r x' K hK_eq hK_pos hl hr bodyDrop _ hbody

private def revPairDecodeStep (Γ : List Nat) : TieredWordProg (0 :: 0 :: Γ) 0 :=
  .cases (.var ⟨0, by simp⟩ 0 (Nat.le_refl _))
    (.var ⟨1, by simp⟩ 0 (Nat.le_refl _))
    (.cases (.tail (.var ⟨0, by simp⟩ 0 (Nat.le_refl _)))
      (.nil (0 :: 0 :: Γ) 0)
      (.nil (0 :: 0 :: Γ) 0)
      (.cons0 (.var ⟨1, by simp⟩ 0 (Nat.le_refl _))))
    (.cons1 (.var ⟨1, by simp⟩ 0 (Nat.le_refl _)))

private theorem maxTier_revPairDecodeStep (Γ : List Nat) (hΓ : Γ.foldl max 0 ≤ 1) :
    (revPairDecodeStep Γ).maxTier ≤ 1 := by
  have hm := cons_foldl_max_le_one (Nat.zero_le 1) (cons_foldl_max_le_one (Nat.zero_le 1) hΓ)
  have h0 := maxTier_var_le_one (Γ := 0 :: 0 :: Γ) ⟨0, by simp⟩ 0 (Nat.le_refl _) hm
  have h1 := maxTier_var_le_one (Γ := 0 :: 0 :: Γ) ⟨1, by simp⟩ 0 (Nat.le_refl _) hm
  have hn := maxTier_nil_le_one (r := 0) (Nat.zero_le 1) hm
  simp only [revPairDecodeStep, TieredWordProg.maxTier] at h0 h1 hn ⊢
  omega

private theorem flatMap_encSym2Rev_reverse (ss : List BinaryMachine.Symbol) :
    (ss.flatMap encSym2).reverse = ss.reverse.flatMap encSym2Rev := by
  induction ss with
  | nil => simp
  | cons s ss ih =>
      simp only [List.flatMap_cons, List.reverse_append, List.reverse_cons, List.flatMap_append,
        List.flatMap_nil, List.append_nil, encSym2_reverse, ih]

private theorem flatMap_encSym2Rev_length (ss : List BinaryMachine.Symbol) :
    (ss.flatMap encSym2Rev).length = 2 * ss.length := by
  induction ss with
  | nil => simp
  | cons s ss ih =>
      simp only [List.flatMap_cons, List.length_append, encSym2Rev_length, ih, List.length_cons]
      omega

private def oneDrop2Step : TieredWordProg [0] 0 :=
  .tail (.tail (.var ⟨0, by simp⟩ 0 (Nat.le_refl _)))

private theorem foldRange_decodeRevTape (ss : List BinaryMachine.Symbol) (tailJunk : Word) :
    foldRange ss.length [] (fun idx a =>
      let w := ((ss.reverse.flatMap encSym2Rev ++ tailJunk).drop (2 * idx))
      match w with
      | [] => a
      | false :: w' => match w' with | true :: _ => false :: a | _ => []
      | true :: _ => true :: a) =
      readTapePrefix ss := by
  induction ss with
  | nil => rfl
  | cons s ss' ih =>
      simp only [List.length_cons, foldRange]
      have happ : (s :: ss').reverse.flatMap encSym2Rev ++ tailJunk =
          ss'.reverse.flatMap encSym2Rev ++ (encSym2Rev s ++ tailJunk) := by
        simp [List.reverse_cons, List.flatMap_append, List.append_assoc]
      have hsub : foldRange ss'.length [] (fun idx a =>
          let w := ((s :: ss').reverse.flatMap encSym2Rev ++ tailJunk).drop (2 * idx)
          match w with
          | [] => a
          | false :: w' => match w' with | true :: _ => false :: a | _ => []
          | true :: _ => true :: a) =
          readTapePrefix ss' := by
        rw [← ih]
        suffices hcongr : ∀ m ≤ ss'.length,
            foldRange m [] (fun idx a =>
              let w := ((s :: ss').reverse.flatMap encSym2Rev ++ tailJunk).drop (2 * idx)
              match w with
              | [] => a
              | false :: w' => match w' with | true :: _ => false :: a | _ => []
              | true :: _ => true :: a) =
            foldRange m [] (fun idx a =>
              let w := (ss'.reverse.flatMap encSym2Rev ++ tailJunk).drop (2 * idx)
              match w with
              | [] => a
              | false :: w' => match w' with | true :: _ => false :: a | _ => []
              | true :: _ => true :: a) from hcongr ss'.length (Nat.le_refl _)
        intro m hm
        induction m with
        | zero => rfl
        | succ m ihm =>
            simp only [foldRange]
            rw [ihm (by omega)]
            have hlt : 2 * m + 2 ≤ (ss'.reverse.flatMap encSym2Rev).length := by
              rw [flatMap_encSym2Rev_length, List.length_reverse]; omega
            rw [happ, List.drop_append_of_le_length (by omega), List.drop_append_of_le_length (by omega)]
            have hne : ((ss'.reverse.flatMap encSym2Rev).drop (2 * m)).length ≥ 2 := by
              rw [List.length_drop]; omega
            cases hx : (ss'.reverse.flatMap encSym2Rev).drop (2 * m) with
            | nil => simp [hx] at hne
            | cons a as =>
                cases as with
                | nil => simp [hx] at hne
                | cons b _ => cases a <;> cases b <;> rfl
      rw [hsub, happ]
      have hlen : (ss'.reverse.flatMap encSym2Rev).length = 2 * ss'.length := by
        rw [flatMap_encSym2Rev_length, List.length_reverse]
      rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega), List.nil_append]
      cases s with
      | none => rfl
      | some b => cases b <;> rfl

private theorem readTapePrefix_takePad_none (K : Nat) (ss : List BinaryMachine.Symbol)
    (hK : ss.length + 1 ≤ K) :
    readTapePrefix (takePad none K ss) = readTapePrefix ss := by
  induction ss generalizing K with
  | nil =>
      obtain ⟨K', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
      rfl
  | cons s ss' ih =>
      obtain ⟨K', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
      cases s with
      | none => rfl
      | some b =>
          simp only [takePad, readTapePrefix]
          exact congrArg (b :: ·) (ih K' (by simp at hK; omega))

private def decodeFinalTapeProg (p : BinaryMachine.Program) (D : Nat) : TieredWordProg [0, 1] 0 :=
  let Γ := [0, 1]
  let xIdx : Fin Γ.length := ⟨1, by decide⟩
  let hx : 1 ≤ Γ[xIdx] := by decide
  let state := TieredWordProg.var (Γ := Γ) ⟨0, by decide⟩ 0 (Nat.le_refl _)
  decodeQBranch (p.length + 1) 0 (fun _q h bodyProg =>
    match h with
    | none => .nil Γ 0
    | some b =>
        let padR := dropKProg D Γ xIdx hx (dropKProg D Γ xIdx hx bodyProg)
        let revR := revTake2KProg D Γ xIdx hx padR (.nil Γ 0)
        let decR := foldPowWithDrop D Γ xIdx hx oneDrop2Step revR (.nil Γ 0) (revPairDecodeStep Γ)
        cond b (.cons1 decR) (.cons0 decR))
    (.nil Γ 0) state

private theorem maxTier_decodeFinalTapeProg (p : BinaryMachine.Program) (D : Nat) :
    (decodeFinalTapeProg p D).maxTier ≤ 1 := by
  have hΓ : ([0, 1] : List Nat).foldl max 0 ≤ 1 := by decide
  have hn0 : (TieredWordProg.nil [0, 1] 0).maxTier ≤ 1 := maxTier_nil_le_one (by decide) hΓ
  apply maxTier_decodeQBranch
  · decide
  · exact hn0
  · intro _ s b hb
    cases s with
    | none => exact hn0
    | some bit =>
        have hR := maxTier_dropKProg D [0, 1] ⟨1, by decide⟩ (by decide) _
          (maxTier_dropKProg D [0, 1] ⟨1, by decide⟩ (by decide) b hb hΓ) hΓ
        have hrev := maxTier_revTake2KProg D [0, 1] ⟨1, by decide⟩ (by decide) _ (.nil [0, 1] 0)
          hR hn0 hΓ
        have hdec := maxTier_foldPowWithDrop D [0, 1] ⟨1, by decide⟩ (by decide) oneDrop2Step _
          (.nil [0, 1] 0) (revPairDecodeStep [0, 1]) (by decide) hrev hn0
          (maxTier_revPairDecodeStep [0, 1] hΓ) hΓ
        cases bit <;> simpa [cond, TieredWordProg.maxTier] using hdec

private theorem evalTiered_decodeFinalTapeProg (p : BinaryMachine.Program) (D : Nat)
    (c : BinaryMachine.Config) (hcq : c.1 < p.length + 1)
    (x' : Word) (K : Nat) (hK_eq : K = x'.length ^ D) (_hK_pos : 1 ≤ K)
    (hr : c.2.2.2.length + 1 ≤ K) :
    evalTiered (decodeFinalTapeProg p D) (consTierEnv (t := 0) (encBMConfig K c) (fun _ => x')) =
      tapeWord c.2 := by
  rcases c with ⟨q, l, h, r⟩
  let Γ := [0, 1]
  let ρ : TierEnv Γ := consTierEnv (t := 0) (encBMConfig K (q, l, h, r)) (fun _ => x')
  have hρ1 : (ρ ⟨1, by decide⟩).length ^ D = K := hK_eq.symm
  dsimp only [decodeFinalTapeProg]
  have hon : ∀ (_q₀ : Nat) (s : BinaryMachine.Symbol) (b₁ b₂ : TieredWordProg Γ 0),
      evalTiered b₁ ρ = evalTiered b₂ ρ →
      evalTiered (match s with
        | none => .nil Γ 0
        | some b =>
            let padR := dropKProg D Γ ⟨1, by decide⟩ (by decide) (dropKProg D Γ ⟨1, by decide⟩ (by decide) b₁)
            let revR := revTake2KProg D Γ ⟨1, by decide⟩ (by decide) padR (.nil Γ 0)
            let decR := foldPowWithDrop D Γ ⟨1, by decide⟩ (by decide) oneDrop2Step revR (.nil Γ 0)
              (revPairDecodeStep Γ)
            cond b (.cons1 decR) (.cons0 decR)) ρ =
      evalTiered (match s with
        | none => .nil Γ 0
        | some b =>
            let padR := dropKProg D Γ ⟨1, by decide⟩ (by decide) (dropKProg D Γ ⟨1, by decide⟩ (by decide) b₂)
            let revR := revTake2KProg D Γ ⟨1, by decide⟩ (by decide) padR (.nil Γ 0)
            let decR := foldPowWithDrop D Γ ⟨1, by decide⟩ (by decide) oneDrop2Step revR (.nil Γ 0)
              (revPairDecodeStep Γ)
            cond b (.cons1 decR) (.cons0 decR)) ρ := by
    intro q₀ s b₁ b₂ hbe
    cases s with
    | none => rfl
    | some b =>
        have h1 : evalTiered (foldPowWithDrop D Γ ⟨1, by decide⟩ (by decide) oneDrop2Step
            (revTake2KProg D Γ ⟨1, by decide⟩ (by decide)
              (dropKProg D Γ ⟨1, by decide⟩ (by decide) (dropKProg D Γ ⟨1, by decide⟩ (by decide) b₁)) (.nil Γ 0))
            (.nil Γ 0) (revPairDecodeStep Γ)) ρ =
            evalTiered (foldPowWithDrop D Γ ⟨1, by decide⟩ (by decide) oneDrop2Step
            (revTake2KProg D Γ ⟨1, by decide⟩ (by decide)
              (dropKProg D Γ ⟨1, by decide⟩ (by decide) (dropKProg D Γ ⟨1, by decide⟩ (by decide) b₂)) (.nil Γ 0))
            (.nil Γ 0) (revPairDecodeStep Γ)) ρ := by
          simp only [evalTiered_foldPowWithDrop, evalTiered_revTake2KProg, evalTiered_dropKProg, hbe]
        cases b <;> simp only [cond, evalTiered_cons0, evalTiered_cons1, h1]
  let bodyDrop := dropConstProg (q + 3) (.var (Γ := Γ) ⟨0, by decide⟩ 0 (Nat.le_refl _))
  have hbody := evalTiered_drop_encBMConfig K q h l r ρ rfl
  have hdec := evalTiered_decodeQBranch (p.length + 1) _ (.nil Γ 0)
    (.var (Γ := Γ) ⟨0, by decide⟩ 0 (Nat.le_refl _)) ρ hon
    q 0 h (padSymBlock K l ++ padSymBlock K r) bodyDrop
    (by simpa using hcq) (by simp [ρ, encBMConfig, List.append_assoc]) hbody
  rw [Nat.add_zero] at hdec
  rw [hdec]
  cases h with
  | none => rfl
  | some b =>
      have hpadR : evalTiered (dropKProg D Γ ⟨1, by decide⟩ (by decide)
          (dropKProg D Γ ⟨1, by decide⟩ (by decide) bodyDrop)) ρ = padSymBlock K r := by
        have hbl : (padSymBlock K l).length = 2 * K := padSymBlock_length K l
        rw [evalTiered_dropKProg, evalTiered_dropKProg, hbody, hρ1, List.drop_drop, ← Nat.two_mul,
          ← hbl, drop_append_exact]
      have hrevR : evalTiered (revTake2KProg D Γ ⟨1, by decide⟩ (by decide)
          (dropKProg D Γ ⟨1, by decide⟩ (by decide)
            (dropKProg D Γ ⟨1, by decide⟩ (by decide) bodyDrop)) (.nil Γ 0)) ρ =
          (takePad none K r).reverse.flatMap encSym2Rev := by
        rw [evalTiered_revTake2KProg, hpadR, hρ1, evalTiered_nil, List.append_nil,
          takePad_self false _ _ (padSymBlock_length K r),
          ← flatMap_encSym2_takePad K r (Nat.le_of_lt (by simpa using hr)),
          flatMap_encSym2Rev_reverse]
      have hfold : evalTiered (foldPowWithDrop D Γ ⟨1, by decide⟩ (by decide) oneDrop2Step
          (revTake2KProg D Γ ⟨1, by decide⟩ (by decide)
            (dropKProg D Γ ⟨1, by decide⟩ (by decide) (dropKProg D Γ ⟨1, by decide⟩ (by decide) bodyDrop))
            (.nil Γ 0)) (.nil Γ 0) (revPairDecodeStep Γ)) ρ =
          readTapePrefix r := by
        rw [evalTiered_foldPowWithDrop, hrevR, hρ1, evalTiered_nil]
        have hstep : (fun idx a => evalTiered (revPairDecodeStep Γ)
            (consTierEnv (t := 0)
              (Nat.iterate (fun w => evalTiered oneDrop2Step (fun _ => w)) idx
                ((takePad none K r).reverse.flatMap encSym2Rev))
              (consTierEnv (t := 0) a ρ))) =
            (fun idx a =>
              let w := ((takePad none K r).reverse.flatMap encSym2Rev ++ []).drop (2 * idx)
              match w with
              | [] => a
              | false :: w' => match w' with | true :: _ => false :: a | _ => []
              | true :: _ => true :: a) := by
          funext idx a
          have hit : Nat.iterate (fun w => evalTiered oneDrop2Step (fun _ => w)) idx
              ((takePad none K r).reverse.flatMap encSym2Rev) =
              ((takePad none K r).reverse.flatMap encSym2Rev).drop (2 * idx) := by
            induction idx with
            | zero => simp
            | succ idx ihx =>
                rw [Function.iterate_succ_apply', ihx]
                dsimp only [oneDrop2Step]
                rw [evalTiered_tail, evalTiered_tail, evalTiered_var, Nat.mul_succ,
                  ← List.drop_add_one_eq_tail_drop, ← List.drop_add_one_eq_tail_drop]
          rw [hit, List.append_nil]
          dsimp only [revPairDecodeStep]
          rw [evalTiered_cases]
          cases hdrop : ((takePad none K r).reverse.flatMap encSym2Rev).drop (2 * idx) with
          | nil => rfl
          | cons b0 bs =>
              cases b0 with
              | true => rfl
              | false =>
                  cases bs with
                  | nil => simp [evalTiered_cases, evalTiered_tail]; try rfl
                  | cons b1 _ => cases b1 <;> (simp [evalTiered_cases, evalTiered_tail]; try rfl)
        have hlenK := foldRange_decodeRevTape (takePad none K r) []
        rw [takePad_length none K r] at hlenK
        rw [hstep, hlenK, readTapePrefix_takePad_none K r (by simpa using hr)]
      cases b <;> simp only [cond, evalTiered_cons0, evalTiered_cons1, hfold, tapeWord, readTapePrefix]

private theorem action_bounds (op : Nat) (t t' : BinaryMachine.TapeData)
    (h : BinaryMachine.action op t = some t') :
    t'.1.length ≤ t.1.length + 1 ∧ t'.2.2.length ≤ t.2.2.length + 1 := by
  have hle_t : ∀ xs : List BinaryMachine.Symbol, xs.tail.length ≤ xs.length := fun xs => by
    cases xs <;> simp
  unfold BinaryMachine.action at h
  split_ifs at h
  all_goals
    first
    | exact Option.noConfusion h
    | (obtain ⟨rfl⟩ := Option.some.inj h
       simp only [BinaryMachine.left, BinaryMachine.right, BinaryMachine.write, List.length_cons]
       refine ⟨?_, ?_⟩ <;>
         first | exact Nat.le_trans (hle_t _) (Nat.le_succ _) | omega)

private theorem bm_boundedRun_bounds (p : BinaryMachine.Program) (input : Word) :
    ∀ t : Nat,
      (BinaryMachine.boundedRun p t (BinaryMachine.initial input)).1.1 < p.length + 1 ∧
      (BinaryMachine.boundedRun p t (BinaryMachine.initial input)).1.2.1.length ≤ t ∧
      (BinaryMachine.boundedRun p t (BinaryMachine.initial input)).1.2.2.2.length ≤ input.length + t := by
  intro t
  induction t with
  | zero => simp [BinaryMachine.boundedRun, BinaryMachine.initial]
  | succ t ih =>
      rcases ih with ⟨hq, hl, hr⟩
      rw [BinaryMachine.boundedRun_succ]
      cases hst : BinaryMachine.step p (BinaryMachine.boundedRun p t (BinaryMachine.initial input)).1 with
      | none =>
          simp only [BinaryMachine.tick, hst]
          exact ⟨hq, Nat.le_succ_of_le hl, Nat.le_succ_of_le hr⟩
      | some c' =>
          simp only [BinaryMachine.tick, hst]
          simp only [BinaryMachine.step] at hst
          cases hlup : BinaryMachine.lookup p
              (BinaryMachine.boundedRun p t (BinaryMachine.initial input)).1.1
              (BinaryMachine.boundedRun p t (BinaryMachine.initial input)).1.2.2.1 with
          | none => simp [hlup] at hst
          | some ins =>
              simp only [hlup, Option.bind_some] at hst
              by_cases hlt : ins.1 < p.length
              · simp only [hlt, ↓reduceIte] at hst
                obtain ⟨t', ht', rfl⟩ := Option.map_eq_some_iff.mp hst
                obtain ⟨hb1, hb2⟩ := action_bounds ins.2 _ _ ht'
                dsimp only
                exact ⟨by omega, by omega, by omega⟩
              · simp [hlt] at hst

private def bmInitProg (D : Nat) : TieredWordProg [1, 1] 0 :=
  let Γ := [1, 1]
  let xIdx : Fin Γ.length := ⟨1, by decide⟩
  let hx : 1 ≤ Γ[xIdx] := by decide
  let xRaw1 := TieredWordProg.var (Γ := Γ) ⟨0, by decide⟩ 1 (Nat.le_refl _)
  let xRaw0 := TieredWordProg.var (Γ := Γ) ⟨0, by decide⟩ 0 (by decide)
  let rEnc := encSymListTiered Γ (.tail xRaw1)
  let blocks := appendTake2KProg D Γ xIdx hx (.nil Γ 0)
    (appendTake2KProg D Γ xIdx hx rEnc (.nil Γ 0))
  .cases xRaw0
    (consConstProg (encQTerm 0 ++ encSym2 none) blocks)
    (consConstProg (encQTerm 0 ++ encSym2 (some false)) blocks)
    (consConstProg (encQTerm 0 ++ encSym2 (some true)) blocks)

private theorem maxTier_bmInitProg (D : Nat) : (bmInitProg D).maxTier ≤ 1 := by
  have hΓ : ([1, 1] : List Nat).foldl max 0 ≤ 1 := by decide
  have hn0 : (TieredWordProg.nil [1, 1] 0).maxTier ≤ 1 := maxTier_nil_le_one (by decide) hΓ
  have hv1 : (TieredWordProg.var (Γ := [1, 1]) ⟨0, by decide⟩ 1 (Nat.le_refl _)).maxTier ≤ 1 :=
    maxTier_var_le_one _ 1 (Nat.le_refl _) hΓ
  have hv0 : (TieredWordProg.var (Γ := [1, 1]) ⟨0, by decide⟩ 0 (by decide)).maxTier ≤ 1 :=
    maxTier_var_le_one _ 0 (by decide) hΓ
  have hr : (encSymListTiered [1, 1] (.tail (.var ⟨0, by decide⟩ 1 (Nat.le_refl _)))).maxTier ≤ 1 :=
    maxTier_encSymListTiered [1, 1] _ hv1 hΓ
  have hblk : (appendTake2KProg D [1, 1] ⟨1, by decide⟩ (by decide) (.nil [1, 1] 0)
      (appendTake2KProg D [1, 1] ⟨1, by decide⟩ (by decide)
        (encSymListTiered [1, 1] (.tail (.var ⟨0, by decide⟩ 1 (Nat.le_refl _)))) (.nil [1, 1] 0))).maxTier ≤ 1 :=
    maxTier_appendTake2KProg D [1, 1] ⟨1, by decide⟩ (by decide) (.nil [1, 1] 0) _
      hn0 (maxTier_appendTake2KProg D [1, 1] ⟨1, by decide⟩ (by decide) _ (.nil [1, 1] 0) hr hn0 hΓ) hΓ
  dsimp only [bmInitProg, TieredWordProg.maxTier]
  rw [maxTier_consConstProg, maxTier_consConstProg, maxTier_consConstProg]
  exact Nat.max_le.mpr ⟨hv0, Nat.max_le.mpr ⟨hblk, Nat.max_le.mpr ⟨hblk, hblk⟩⟩⟩

private theorem evalTiered_bmInitProg (D : Nat) (x x' : Word) (K : Nat) (hK : K = x'.length ^ D) :
    evalTiered (bmInitProg D) (Fin.cases x fun _ => x') = encBMConfig K (BinaryMachine.initial x) := by
  let Γ := [1, 1]
  let ρ : TierEnv Γ := Fin.cases x fun _ => x'
  have hρ1 : (ρ ⟨1, by decide⟩).length ^ D = K := hK.symm
  have hr : evalTiered (encSymListTiered Γ (.tail (.var ⟨0, by decide⟩ 1 (Nat.le_refl _)))) ρ =
      (x.tail.map some).flatMap encSym2 := by
    rw [evalTiered_encSymListTiered]
    rfl
  have hblk : evalTiered (appendTake2KProg D Γ ⟨1, by decide⟩ (by decide) (.nil Γ 0)
      (appendTake2KProg D Γ ⟨1, by decide⟩ (by decide)
        (encSymListTiered Γ (.tail (.var ⟨0, by decide⟩ 1 (Nat.le_refl _)))) (.nil Γ 0))) ρ =
      padSymBlock K [] ++ padSymBlock K (x.tail.map some) := by
    rw [evalTiered_appendTake2KProg, evalTiered_appendTake2KProg, evalTiered_nil, List.append_nil,
      hr, hρ1]
    rfl
  dsimp only [bmInitProg]
  rw [evalTiered_cases]
  have hx0 : evalTiered (.var (Γ := Γ) ⟨0, by decide⟩ 0 (by decide)) ρ = x := rfl
  rw [hx0]
  dsimp only [Γ, ρ] at hblk
  cases x with
  | nil =>
      dsimp only
      rw [evalTiered_consConstProg, hblk]
      simp [encBMConfig, BinaryMachine.initial, List.append_assoc]
  | cons b _ =>
      cases b <;>
      · dsimp only
        rw [evalTiered_consConstProg, hblk]
        simp [encBMConfig, BinaryMachine.initial, List.append_assoc]

private def bmFullProg (p : BinaryMachine.Program) (coeff deg : Nat) : TieredWordProg [1] 0 :=
  let D := coeff + deg + 2
  let xRaw := TieredWordProg.var (Γ := [1]) ⟨0, by decide⟩ 1 (Nat.le_refl _)
  let xPad : TieredWordProg [1] 1 := .cons1 (.cons1 xRaw)
  let initProg : TieredWordProg [1] 0 := compCons2Nil (bmInitProg D) xRaw xPad
  let loopProg : TieredWordProg [0, 1] 0 :=
    iterPowProg (coeff + deg) [1] ⟨0, by decide⟩ (by decide) (bmStepProg p D)
  let simProg : TieredWordProg [1] 0 := compCons2Nil loopProg initProg xPad
  compCons2Nil (decodeFinalTapeProg p D) simProg xPad

private theorem maxTier_bmFullProg (p : BinaryMachine.Program) (coeff deg : Nat) :
    (bmFullProg p coeff deg).maxTier ≤ 1 := by
  let D := coeff + deg + 2
  have hΓ1 : ([1] : List Nat).foldl max 0 ≤ 1 := by decide
  have hxRaw : (TieredWordProg.var (Γ := [1]) ⟨0, by decide⟩ 1 (Nat.le_refl _)).maxTier ≤ 1 := by decide
  have hxPad : (TieredWordProg.cons1 (.cons1 (TieredWordProg.var (Γ := [1]) ⟨0, by decide⟩ 1
      (Nat.le_refl _)))).maxTier ≤ 1 := by decide
  have hinit : (compCons2Nil (bmInitProg D) (.var (Γ := [1]) ⟨0, by decide⟩ 1 (Nat.le_refl _))
      (.cons1 (.cons1 (.var (Γ := [1]) ⟨0, by decide⟩ 1 (Nat.le_refl _))))).maxTier ≤ 1 :=
    maxTier_compCons2Nil (bmInitProg D) _ _ (maxTier_bmInitProg D) hxRaw hxPad
  have hloop : (iterPowProg (coeff + deg) [1] ⟨0, by decide⟩ (by decide) (bmStepProg p D)).maxTier ≤ 1 :=
    maxTier_iterPowProg _ _ _ (by decide) _ (maxTier_bmStepProg p D) hΓ1
  have hsim : (compCons2Nil (iterPowProg (coeff + deg) [1] ⟨0, by decide⟩ (by decide) (bmStepProg p D))
      (compCons2Nil (bmInitProg D) (.var (Γ := [1]) ⟨0, by decide⟩ 1 (Nat.le_refl _))
        (.cons1 (.cons1 (.var (Γ := [1]) ⟨0, by decide⟩ 1 (Nat.le_refl _)))))
      (.cons1 (.cons1 (.var (Γ := [1]) ⟨0, by decide⟩ 1 (Nat.le_refl _))))).maxTier ≤ 1 :=
    maxTier_compCons2Nil _ _ _ hloop hinit hxPad
  exact maxTier_compCons2Nil (decodeFinalTapeProg p D) _ _
    (maxTier_decodeFinalTapeProg p D) hsim hxPad

/-- **Completeness at Tier `1` (`bmPolyTimeFn_to_inTieredWordComputable_one`):**
Every physical polynomial-time `BinaryMachine` word transducer `BMPolyTimeFn F` is computable
in `TieredWordProg [1] 0` (`InTieredWordComputable 1 F`). -/
theorem bmPolyTimeFn_to_inTieredWordComputable_one {F : Word → Word}
    (h : BMPolyTimeFn F) : InTieredWordComputable 1 F := by
  rcases h with ⟨w⟩
  refine ⟨bmFullProg w.prog w.coeff w.deg, maxTier_bmFullProg w.prog w.coeff w.deg, fun x => ?_⟩
  let D := w.coeff + w.deg + 2
  let x' := true :: true :: x
  let K := x'.length ^ D
  have hx' : x'.length = x.length + 2 := rfl
  have hK_pos : 1 ≤ K := Nat.pow_pos (by simp [hx'])
  have hbudget : w.coeff * (x.length + 1) ^ w.deg + x.length + 2 ≤ K := by
    simpa [K, D, hx'] using budget_lt_padPow w.coeff w.deg x.length
  let B := x'.length ^ (w.coeff + w.deg)
  have hB_le : w.coeff * (x.length + 1) ^ w.deg ≤ B := by
    have h1 : w.coeff ≤ x'.length ^ w.coeff :=
      Nat.le_trans (nat_le_two_pow w.coeff) (Nat.pow_le_pow_left (by omega) w.coeff)
    have h2 : (x.length + 1) ^ w.deg ≤ x'.length ^ w.deg :=
      Nat.pow_le_pow_left (by omega) w.deg
    rw [show B = x'.length ^ w.coeff * x'.length ^ w.deg from Nat.pow_add _ _ _]
    exact Nat.mul_le_mul h1 h2
  have hBK : x.length + B + 1 ≤ K := by
    have hBpos : 1 ≤ B := Nat.pow_pos (by omega)
    have hx2 : 2 ≤ x'.length := by omega
    have hKeq : B * x'.length * x'.length = K := by
      dsimp only [K, D, B]; simp only [Nat.pow_succ, Nat.mul_assoc]
    have hBmul : B ≤ B * x'.length := Nat.le_mul_of_pos_right B (by omega)
    have hxmul : x'.length ≤ B * x'.length := Nat.le_mul_of_pos_left x'.length hBpos
    have h2mul : (B * x'.length) * 2 ≤ K := by
      rw [← hKeq]
      exact Nat.mul_le_mul_left _ hx2
    omega
  have hrun_eq : Nat.iterate (fun cfgWord =>
        evalTiered (bmStepProg w.prog D) (consTierEnv (t := 0) cfgWord (fun _ => x')))
      B (encBMConfig K (BinaryMachine.initial x)) =
      encBMConfig K (BinaryMachine.boundedRun w.prog B (BinaryMachine.initial x)).1 := by
    clear hbudget hB_le
    have hgen : ∀ t ≤ B,
        Nat.iterate (fun cfgWord =>
          evalTiered (bmStepProg w.prog D) (consTierEnv (t := 0) cfgWord (fun _ => x')))
        t (encBMConfig K (BinaryMachine.initial x)) =
        encBMConfig K (BinaryMachine.boundedRun w.prog t (BinaryMachine.initial x)).1 := by
      intro t ht
      induction t with
      | zero => rfl
      | succ t iht =>
          have hbd := bm_boundedRun_bounds w.prog x t
          have hl1 : (BinaryMachine.boundedRun w.prog t (BinaryMachine.initial x)).1.2.1.length + 1 ≤ K :=
            by omega
          have hr1 : (BinaryMachine.boundedRun w.prog t (BinaryMachine.initial x)).1.2.2.2.length + 1 ≤ K :=
            by omega
          rw [Function.iterate_succ_apply', iht (by omega),
            evalTiered_bmStepProg w.prog D _ hbd.1 x' K rfl hK_pos hl1 hr1,
            BinaryMachine.boundedRun_succ]
          cases hst : BinaryMachine.step w.prog (BinaryMachine.boundedRun w.prog t (BinaryMachine.initial x)).1 with
          | none => simp [BinaryMachine.tick, hst]
          | some c' => simp [BinaryMachine.tick, hst]
    exact hgen B (Nat.le_refl _)
  have hspec := w.spec x
  have hhalted : (BinaryMachine.boundedRun w.prog B (BinaryMachine.initial x)).1 =
      (BinaryMachine.boundedRun w.prog (w.coeff * (x.length + 1) ^ w.deg) (BinaryMachine.initial x)).1 := by
    rw [BinaryMachine.boundedRun_eq, BinaryMachine.boundedRun_eq]
    obtain ⟨t, ht, final, he, ho⟩ :=
      (evalTransducer_spec w.prog x (w.coeff * (x.length + 1) ^ w.deg) (F x)).mp hspec
    rw [run_of_executes_to_halt _ he (haltWordOutput_halts w.prog final ho) B (Nat.le_trans ht hB_le),
      run_of_executes_to_halt _ he (haltWordOutput_halts w.prog final ho) _ ht]
  have hfinal_tape :
      tapeWord (BinaryMachine.boundedRun w.prog B (BinaryMachine.initial x)).1.2 = F x := by
    rw [hhalted]
    have hev : haltWordOutput w.prog
        (BinaryMachine.boundedRun w.prog (w.coeff * (x.length + 1) ^ w.deg) (BinaryMachine.initial x)).1 =
        some (F x) := hspec
    cases hht : isHaltConfig w.prog
        (BinaryMachine.boundedRun w.prog (w.coeff * (x.length + 1) ^ w.deg) (BinaryMachine.initial x)).1 <;>
      simp [haltWordOutput, hht] at hev
    exact hev
  have hfin_bds := bm_boundedRun_bounds w.prog x B
  have hfin_hr : (BinaryMachine.boundedRun w.prog B (BinaryMachine.initial x)).1.2.2.2.length + 1 ≤ K :=
    by omega
  dsimp only [bmFullProg]
  rw [evalTiered_compCons2Nil]
  have hinit_ev : evalTiered (compCons2Nil (bmInitProg D) (.var (Γ := [1]) ⟨0, by decide⟩ 1 (Nat.le_refl _))
      (.cons1 (.cons1 (.var (Γ := [1]) ⟨0, by decide⟩ 1 (Nat.le_refl _))))) (fun _ => x) =
      encBMConfig K (BinaryMachine.initial x) := by
    rw [evalTiered_compCons2Nil]
    exact evalTiered_bmInitProg D x x' K rfl
  have hsim_ev : evalTiered (compCons2Nil
        (iterPowProg (w.coeff + w.deg) [1] ⟨0, by decide⟩ (by decide) (bmStepProg w.prog D))
        (compCons2Nil (bmInitProg D) (.var (Γ := [1]) ⟨0, by decide⟩ 1 (Nat.le_refl _))
          (.cons1 (.cons1 (.var (Γ := [1]) ⟨0, by decide⟩ 1 (Nat.le_refl _)))))
        (.cons1 (.cons1 (.var (Γ := [1]) ⟨0, by decide⟩ 1 (Nat.le_refl _))))) (fun _ => x) =
      encBMConfig K (BinaryMachine.boundedRun w.prog B (BinaryMachine.initial x)).1 := by
    rw [evalTiered_compCons2Nil, hinit_ev]
    change evalTiered (iterPowProg (w.coeff + w.deg) [1] ⟨0, by decide⟩ (by decide) (bmStepProg w.prog D))
      (consTierEnv (t := 0) (encBMConfig K (BinaryMachine.initial x)) (fun _ => x')) = _
    rw [evalTiered_iterPowProg]
    exact hrun_eq
  rw [hsim_ev]
  change evalTiered (decodeFinalTapeProg w.prog D) (consTierEnv (t := 0)
    (encBMConfig K (BinaryMachine.boundedRun w.prog B (BinaryMachine.initial x)).1) (fun _ => x')) = F x
  rw [evalTiered_decodeFinalTapeProg w.prog D _ hfin_bds.1 x' K rfl hK_pos hfin_hr, hfinal_tape]

/-- **Tier Monotonicity (`inTieredWordComputable_mono`):**
Every `k₁`-tier Leivant computable word function (`InTieredWordComputable k₁ F`) is also
`k₂`-tier computable whenever `k₁ ≤ k₂`. -/
theorem inTieredWordComputable_mono {k₁ k₂ : Nat} (hk : k₁ ≤ k₂) {F : Word → Word}
    (h : InTieredWordComputable k₁ F) : InTieredWordComputable k₂ F := by
  rcases h with ⟨p, hmp, hp⟩
  refine ⟨compCons1 p (.var (Γ := [k₂]) ⟨0, Nat.zero_lt_succ 0⟩ k₁ hk), ?_, fun w => ?_⟩
  · exact maxTier_compCons1 p (.var (Γ := [k₂]) ⟨0, Nat.zero_lt_succ 0⟩ k₁ hk)
      (Nat.le_trans hmp hk) (by
        simp only [TieredWordProg.maxTier, List.foldl_cons, Nat.zero_max]
        exact Nat.max_le.mpr ⟨hk, Nat.le_refl k₂⟩)
  · rw [evalTiered_compCons1]
    exact hp w

/-- **Leivant Predicative Word Recurrence Equivalence (`leivant_tiered_word_rec_iff_fp`):**
For every `k ≥ 1`, `k`-tier predicative word recurrence `InTieredWordComputable k F` coincides
extensionally with Bellantoni–Cook safe recursion `InBCFunc F` and physical clocked
`BinaryMachine` polynomial time `BMPolyTimeFn F`. -/
theorem leivant_tiered_word_rec_iff_fp (k : Nat) (hk : 1 ≤ k) (F : Word → Word) :
    (InTieredWordComputable k F ↔ BMPolyTimeFn F) ∧
    (InTieredWordComputable k F ↔ InBCFunc F) := by
  have h1 : InTieredWordComputable k F ↔ BMPolyTimeFn F :=
    ⟨inTieredWordComputable_to_bmPolyTimeFn,
      fun h => inTieredWordComputable_mono hk (bmPolyTimeFn_to_inTieredWordComputable_one h)⟩
  have h2 : InTieredWordComputable k F ↔ InBCFunc F :=
    h1.trans (bellantoni_cook_fp_equivalence F).2.2.symm
  exact ⟨h1, h2⟩

end CompletenessFromFP

/-! ## Section 4: Unstratified Word Recurrence Separation (`2^n`, `Tower(d, n)` ∉ `FP`) -/

section UnstratifiedSeparation

/-- Unstratified word recurrence calculus `UnstratifiedWordProg n` (`n`-ary over `Word`):
omits all tier/ramification constraints, allowing `wordRec` recursion on arbitrary terms and
unrestricted composition (`comp`). -/
inductive UnstratifiedWordProg : Nat → Type
  -- Empty binary word `[]`.
  | nil (n : Nat) : UnstratifiedWordProg n
  -- Variable projection at index `i : Fin n`.
  | var {n : Nat} (i : Fin n) : UnstratifiedWordProg n
  -- Prepend `false` bit.
  | cons0 {n : Nat} : UnstratifiedWordProg n → UnstratifiedWordProg n
  -- Prepend `true` bit.
  | cons1 {n : Nat} : UnstratifiedWordProg n → UnstratifiedWordProg n
  -- Drop the leading bit.
  | tail {n : Nat} : UnstratifiedWordProg n → UnstratifiedWordProg n
  -- Structural case split on a word.
  | cases {n : Nat} : UnstratifiedWordProg n → UnstratifiedWordProg n →
      UnstratifiedWordProg n → UnstratifiedWordProg n → UnstratifiedWordProg n
  -- Unrestricted `m`-ary composition.
  | comp {n m : Nat} : UnstratifiedWordProg m → (Fin m → UnstratifiedWordProg n) →
      UnstratifiedWordProg n
  -- Weakening / variable-index shift.
  | lift {n : Nat} : UnstratifiedWordProg n → UnstratifiedWordProg (n + 1)
  -- Unstratified word recurrence (`drv`, `base`, `step0`, `step1`).
  | wordRec {n : Nat} : UnstratifiedWordProg n → UnstratifiedWordProg n →
      UnstratifiedWordProg (n + 2) → UnstratifiedWordProg (n + 2) → UnstratifiedWordProg n

/-- Operational evaluation of `UnstratifiedWordProg n` on an `n`-tuple of binary words. -/
def evalUnstrat : ∀ {n : Nat}, UnstratifiedWordProg n → (Fin n → Word) → Word
  | _, .nil _, _ => []
  | _, .var i, ρ => ρ i
  | _, .cons0 e, ρ => false :: evalUnstrat e ρ
  | _, .cons1 e, ρ => true :: evalUnstrat e ρ
  | _, .tail e, ρ => (evalUnstrat e ρ).tail
  | _, .cases s bN b0 b1, ρ =>
      match evalUnstrat s ρ with
      | [] => evalUnstrat bN ρ
      | false :: _ => evalUnstrat b0 ρ
      | true :: _ => evalUnstrat b1 ρ
  | _, .comp h args, ρ => evalUnstrat h (fun i => evalUnstrat (args i) ρ)
  | _, .lift e, ρ => evalUnstrat e (fun i => ρ i.succ)
  | _, .wordRec drv base s0 s1, ρ =>
      evalWordRec (evalUnstrat base ρ)
        (fun tl prev => evalUnstrat s0 (Fin.cases prev (Fin.cases tl ρ)))
        (fun tl prev => evalUnstrat s1 (Fin.cases prev (Fin.cases tl ρ)))
        (evalUnstrat drv ρ)

/-- Faithful embedding of every stratified `TieredWordProg Γ r` into `UnstratifiedWordProg Γ.length`. -/
def embedTieredUnstrat : ∀ {Γ : List Nat} {r : Nat}, TieredWordProg Γ r → UnstratifiedWordProg Γ.length
  | Γ, _, .nil _ _ => .nil Γ.length
  | _, _, .var i _ _ => .var i
  | _, _, .cons0 e => .cons0 (embedTieredUnstrat e)
  | _, _, .cons1 e => .cons1 (embedTieredUnstrat e)
  | _, _, .tail e => .tail (embedTieredUnstrat e)
  | _, _, .cases s bN b0 b1 =>
      .cases (embedTieredUnstrat s) (embedTieredUnstrat bN)
        (embedTieredUnstrat b0) (embedTieredUnstrat b1)
  | _, _, .comp h args =>
      .comp (embedTieredUnstrat h) (fun i => embedTieredUnstrat (args i))
  | _, _, .lift _ e => .lift (embedTieredUnstrat e)
  | _, _, .wordRec _ _ _ drv base s0 s1 =>
      .wordRec (embedTieredUnstrat drv) (embedTieredUnstrat base)
        (embedTieredUnstrat s0) (embedTieredUnstrat s1)

/-- Semantic soundness of `embedTieredUnstrat`: exact agreement with `evalTiered`. -/
theorem evalUnstrat_embedTiered :
    ∀ {Γ : List Nat} {r : Nat} (e : TieredWordProg Γ r) (ρ : TierEnv Γ),
      evalUnstrat (embedTieredUnstrat e) ρ = evalTiered e ρ
  | _, _, .nil _ _, _ => rfl
  | _, _, .var _ _ _, _ => rfl
  | _, _, .cons0 e, ρ => congrArg (false :: ·) (evalUnstrat_embedTiered e ρ)
  | _, _, .cons1 e, ρ => congrArg (true :: ·) (evalUnstrat_embedTiered e ρ)
  | _, _, .tail e, ρ => congrArg List.tail (evalUnstrat_embedTiered e ρ)
  | _, _, .cases s bN b0 b1, ρ => by
      dsimp only [embedTieredUnstrat, evalUnstrat]
      rw [evalTiered_cases, evalUnstrat_embedTiered s ρ]
      cases evalTiered s ρ with
      | nil => exact evalUnstrat_embedTiered bN ρ
      | cons b _ => cases b <;> [exact evalUnstrat_embedTiered b0 ρ; exact evalUnstrat_embedTiered b1 ρ]
  | _, _, .comp h args, ρ => by
      dsimp only [embedTieredUnstrat, evalUnstrat]
      rw [evalTiered_comp, evalUnstrat_embedTiered h]
      congr 1; funext i; exact evalUnstrat_embedTiered (args i) ρ
  | _, _, .lift _ e, ρ => evalUnstrat_embedTiered e (fun i => ρ i.succ)
  | _, _, .wordRec _ _ _ drv base s0 s1, ρ => by
      dsimp only [embedTieredUnstrat, evalUnstrat]
      rw [evalTiered_wordRec, evalUnstrat_embedTiered drv ρ, evalUnstrat_embedTiered base ρ]
      congr 1 <;> funext tl prev <;> exact evalUnstrat_embedTiered _ _

/-- Unstratified word concatenation `appendUnstrat : UnstratifiedWordProg 2`. -/
def appendUnstrat : UnstratifiedWordProg 2 :=
  .wordRec (.var ⟨0, by decide⟩) (.var ⟨1, by decide⟩)
    (.cons0 (.var ⟨0, by decide⟩)) (.cons1 (.var ⟨0, by decide⟩))

@[simp] private theorem evalUnstrat_appendUnstrat (u v : Word) :
    evalUnstrat appendUnstrat (Fin.cases u (fun _ => v)) = u ++ v := by
  dsimp only [appendUnstrat, evalUnstrat]
  induction u with
  | nil => rfl
  | cons b us ih =>
      cases b <;> exact congrArg (_ :: ·) ih

/-- Unstratified length-doubling combinator `doubleLenUnstrat w = w ++ w`. -/
def doubleLenUnstrat : UnstratifiedWordProg 1 :=
  .comp appendUnstrat (Fin.cases (.var (n := 1) ⟨0, by decide⟩) (fun _ => .var (n := 1) ⟨0, by decide⟩))

@[simp] private theorem len_evalUnstrat_doubleLenUnstrat (w : Word) :
    (evalUnstrat doubleLenUnstrat (fun _ => w)).length = 2 * w.length := by
  dsimp only [doubleLenUnstrat, evalUnstrat]
  have h : (fun i : Fin 2 =>
      evalUnstrat (Fin.cases (.var (n := 1) ⟨0, by decide⟩) (fun _ => .var (n := 1) ⟨0, by decide⟩) i)
        (fun _ => w)) = Fin.cases w (fun _ => w) := by
    funext ⟨iv, hiv⟩
    match iv with
    | 0 => rfl
    | 1 => rfl
    | _ + 2 => exact False.elim (by omega)
  rw [h, evalUnstrat_appendUnstrat, List.length_append]
  omega

/-- Impredicative exponential program `exp2Unstrat : UnstratifiedWordProg 1` computing a word of
length `2 ^ |w|`. -/
def exp2Unstrat : UnstratifiedWordProg 1 :=
  let step : UnstratifiedWordProg 3 :=
    .comp doubleLenUnstrat (fun _ => .var ⟨0, by decide⟩)
  .wordRec (.var ⟨0, by decide⟩) (.cons1 (.nil 1)) step step

private theorem exp2Unstrat_aux (ρ : Fin 1 → Word) (w : Word) :
    (evalWordRec [true]
      (fun tl prev => evalUnstrat (.comp doubleLenUnstrat (fun (_ : Fin 1) => .var (n := 3) ⟨0, by decide⟩))
        (Fin.cases prev (Fin.cases tl ρ)))
      (fun tl prev => evalUnstrat (.comp doubleLenUnstrat (fun (_ : Fin 1) => .var (n := 3) ⟨0, by decide⟩))
        (Fin.cases prev (Fin.cases tl ρ))) w).length = 2 ^ w.length := by
  induction w with
  | nil => simp [evalWordRec]
  | cons b ws ih =>
      have hstep : ∀ (tl prev : Word),
          (evalUnstrat (.comp doubleLenUnstrat (fun (_ : Fin 1) => .var (n := 3) ⟨0, by decide⟩))
            (Fin.cases prev (Fin.cases tl ρ))).length = 2 * prev.length := fun _ prev => by
        dsimp only [evalUnstrat]
        exact len_evalUnstrat_doubleLenUnstrat prev
      cases b <;>
      · simp only [evalWordRec, List.length_cons, Nat.pow_succ, Nat.mul_comm _ 2]
        rw [hstep, ih]

/-- Output length of `exp2Unstrat`: `|evalUnstrat exp2Unstrat [w]| = 2 ^ |w|`. -/
@[simp] theorem exp2Unstrat_length (w : Word) :
    (evalUnstrat exp2Unstrat (fun _ => w)).length = 2 ^ w.length :=
  exp2Unstrat_aux (fun _ => w) w

/-- Iterated exponential tower `wordTower d n`: `wordTower 0 n = n`,
`wordTower (d + 1) n = 2 ^ wordTower d n`. -/
def wordTower : Nat → Nat → Nat
  | 0, n => n
  | d + 1, n => 2 ^ wordTower d n

/-- Unstratified `d`-fold exponential tower program `iterTowerUnstrat d : UnstratifiedWordProg 1`
producing output length `wordTower d |w|`. -/
def iterTowerUnstrat : Nat → UnstratifiedWordProg 1
  | 0 => .var ⟨0, by decide⟩
  | d + 1 => .comp exp2Unstrat (fun _ => iterTowerUnstrat d)

/-- Output length of `iterTowerUnstrat d`: `|evalUnstrat (iterTowerUnstrat d) [w]| = wordTower d |w|`. -/
@[simp] theorem iterTowerUnstrat_length (d : Nat) (w : Word) :
    (evalUnstrat (iterTowerUnstrat d) (fun _ => w)).length = wordTower d w.length := by
  induction d generalizing w with
  | zero => rfl
  | succ d ih =>
      dsimp only [iterTowerUnstrat, evalUnstrat, wordTower]
      rw [exp2Unstrat_length, ih]

private theorem sq_lt_two_pow_of_ge5 {k : Nat} (hk : 5 ≤ k) : k * k < 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
      have hlin : 2 * k + 1 < k * k := by nlinarith
      have hpow : (k + 1) * (k + 1) = k * k + (2 * k + 1) := by ring
      rw [hpow, Nat.pow_succ, Nat.mul_two]
      omega

private theorem exists_poly_lt_two_pow (c d : Nat) : ∃ n : Nat, c * (n + 1) ^ d < 2 ^ n := by
  let m := c + d + 5
  let k := 2 * m
  have hk5 : 5 ≤ k := by omega
  let n := 2 ^ k
  refine ⟨n, ?_⟩
  have hn1 : n + 1 ≤ 2 ^ (k + 1) := by
    have hp : 1 ≤ 2 ^ k := Nat.pow_pos (by decide : 0 < 2)
    rw [Nat.pow_succ, Nat.mul_two]
    dsimp only [n]; omega
  have h1 : c ≤ 2 ^ c := nat_le_two_pow c
  have h2 : (n + 1) ^ d ≤ 2 ^ ((k + 1) * d) := by
    calc (n + 1) ^ d ≤ (2 ^ (k + 1)) ^ d := Nat.pow_le_pow_left hn1 d
      _ = 2 ^ ((k + 1) * d) := (Nat.pow_mul 2 (k + 1) d).symm
  have h3 : c * (n + 1) ^ d ≤ 2 ^ (c + (k + 1) * d) := by
    rw [Nat.pow_add]
    exact Nat.mul_le_mul h1 h2
  have hexp : c + (k + 1) * d < n := by
    have hm1 : c ≤ m := by omega
    have hm2 : d ≤ m := by omega
    have hm5 : 5 ≤ m := by omega
    have hmul : (k + 1) * d ≤ (2 * m + 1) * m := Nat.mul_le_mul_left _ hm2
    have hsq : m + (2 * m + 1) * m < k * k := by dsimp only [k]; nlinarith
    exact Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.add_le_add hm1 hmul) hsq) (sq_lt_two_pow_of_ge5 hk5)
  exact Nat.lt_of_le_of_lt h3 (Nat.pow_lt_pow_right (by decide : 1 < 2) hexp)

private theorem two_pow_le_wordTower (d n : Nat) (hd : 1 ≤ d) : 2 ^ n ≤ wordTower d n := by
  induction d, hd using Nat.le_induction with
  | base => simp [wordTower]
  | succ d _ ih =>
      simp only [wordTower]
      exact Nat.le_trans ih (nat_le_two_pow _)

private theorem readTapePrefix_length_le (ss : List BinaryMachine.Symbol) :
    (readTapePrefix ss).length ≤ ss.length := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
      cases s with
      | none => exact Nat.zero_le _
      | some _ => exact Nat.succ_le_succ ih

private theorem tapeWord_length_le (t : BinaryMachine.TapeData) :
    (tapeWord t).length ≤ t.2.2.length + 1 := by
  dsimp only [tapeWord, readTapePrefix]
  cases t.2.1 with
  | none => exact Nat.zero_le _
  | some _ => exact Nat.succ_le_succ (readTapePrefix_length_le t.2.2)

private theorem two_pow_exceeds_bmPoly (g : Word → Word)
    (hg : ∀ n : Nat, 2 ^ n ≤ (g (List.replicate n true)).length) :
    ¬ BMPolyTimeFn g := by
  rintro ⟨w⟩
  obtain ⟨n, hn⟩ := exists_poly_lt_two_pow (w.coeff + 1) (w.deg + 1)
  let x := List.replicate n true
  have hspec := w.spec x
  unfold evalTransducer haltWordOutput at hspec
  cases hht : isHaltConfig w.prog
      (BinaryMachine.boundedRun w.prog (w.coeff * (x.length + 1) ^ w.deg) (BinaryMachine.initial x)).1 <;>
    simp [hht] at hspec
  have hbd := bm_boundedRun_bounds w.prog x (w.coeff * (x.length + 1) ^ w.deg)
  have htl := tapeWord_length_le
    (BinaryMachine.boundedRun w.prog (w.coeff * (x.length + 1) ^ w.deg) (BinaryMachine.initial x)).1.2
  have hxl : x.length = n := List.length_replicate
  rw [hxl] at hbd htl
  have hpow1 : (n + 1) ^ w.deg ≤ (n + 1) ^ (w.deg + 1) :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ _)
  have hpow2 : n + 1 ≤ (n + 1) ^ (w.deg + 1) := Nat.le_self_pow (Nat.succ_ne_zero _) _
  have hlen : 2 ^ n ≤ (w.coeff + 1) * (n + 1) ^ (w.deg + 1) := by
    calc 2 ^ n ≤ (g x).length := hg n
      _ = (tapeWord (BinaryMachine.boundedRun w.prog (w.coeff * (x.length + 1) ^ w.deg)
            (BinaryMachine.initial x)).1.2).length := by rw [← hspec]
      _ ≤ n + 1 + w.coeff * (n + 1) ^ w.deg := by rw [hxl]; omega
      _ ≤ (n + 1) ^ (w.deg + 1) + w.coeff * (n + 1) ^ (w.deg + 1) :=
            Nat.add_le_add hpow2 (Nat.mul_le_mul_left _ hpow1)
      _ = (w.coeff + 1) * (n + 1) ^ (w.deg + 1) := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
  omega

/-- **Unstratified Recurrence Separation (`unstratified_rec_strictly_exceeds_fp`):**
Every predicative `TieredWordProg` embeds faithfully into `UnstratifiedWordProg`, whereas
`exp2Unstrat` (and `iterTowerUnstrat d` for every `d ≥ 1`) outgrows every polynomial bound
and therefore lies strictly outside `BMPolyTimeFn` and `InTieredWordComputable k` for all `k`. -/
theorem unstratified_rec_strictly_exceeds_fp :
    (∀ {Γ : List Nat} {r : Nat} (e : TieredWordProg Γ r) (ρ : TierEnv Γ),
      evalUnstrat (embedTieredUnstrat e) ρ = evalTiered e ρ) ∧
    (¬ BMPolyTimeFn (fun w => evalUnstrat exp2Unstrat (fun _ => w)) ∧
      ∀ k : Nat, ¬ InTieredWordComputable k (fun w => evalUnstrat exp2Unstrat (fun _ => w))) ∧
    (∀ d : Nat, 1 ≤ d →
      ¬ BMPolyTimeFn (fun w => evalUnstrat (iterTowerUnstrat d) (fun _ => w)) ∧
      ∀ k : Nat, ¬ InTieredWordComputable k (fun w => evalUnstrat (iterTowerUnstrat d) (fun _ => w))) := by
  refine ⟨fun e ρ => evalUnstrat_embedTiered e ρ, ?_, ?_⟩
  · have hno : ¬ BMPolyTimeFn (fun w => evalUnstrat exp2Unstrat (fun _ => w)) :=
      two_pow_exceeds_bmPoly _ fun n => by rw [exp2Unstrat_length, List.length_replicate]
    exact ⟨hno, fun k hk => hno (inTieredWordComputable_to_bmPolyTimeFn hk)⟩
  · intro d hd
    have hno : ¬ BMPolyTimeFn (fun w => evalUnstrat (iterTowerUnstrat d) (fun _ => w)) :=
      two_pow_exceeds_bmPoly _ fun n => by
        rw [iterTowerUnstrat_length, List.length_replicate]
        exact two_pow_le_wordTower d n hd
    exact ⟨hno, fun k hk => hno (inTieredWordComputable_to_bmPolyTimeFn hk)⟩

end UnstratifiedSeparation

end PNP.LeivantTieredWordRecFPEquiv
