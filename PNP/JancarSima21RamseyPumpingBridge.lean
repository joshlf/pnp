/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Computability.DFA
import Mathlib.Computability.Language
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith
import PNP.JancarSima21SimpleDPDACore
import PNP.GJLZ24HDPDAAndExpressivenessCore

/-!
# Ramsey Pumping Bridge (Jančar & Šíma, MFCS 2021)

Finite multicolored Ramsey (`Claim 12`, `0`-Real/`0`-Bolzano–Weierstrass), normalized `JSDPDA`
stack factorization (`Claims 6–14`), `Lemma 5` shift, `Theorem 1`, and `Corollary 3` for
`GJLZ24.IsDCFL`.
-/

namespace PNP.JancarSima21

open PNP.GJLZ24
open PNP.Moore56SequentialMachineCore

/-!
## 1. `L_R` Pushdown Recognition (`DCFL`) and Non-Regularity
-/

section LRResults

private def lrPDA : MultiPushPDA (Fin 5) (Fin 3) (Option (Fin 2)) where
  start := 0
  initSym := none
  accept q := q = 3
  stepEps
    | 1, some none => some (3, [none])
    | 1, some (some b) => some (2, [some b])
    | _, _ => none
  stepRead
    | 1, _, _ => none
    | 0, X, 0 => some (0, [some 0, X])
    | 0, X, 1 => some (0, [some 1, X])
    | 0, X, 2 => some (1, [X])
    | 2, some b, a => if a = Fin.castSucc b then some (1, []) else some (4, [some b])
    | _, X, _ => some (4, [X])
  eps_bot_empty q q' γ h := by
    rcases q with ⟨_ | _ | _ | _ | _ | _, hq⟩ <;> simp at h
  det_mutex q X a h := by
    rcases q with ⟨_ | _ | _ | _ | _ | _, hq⟩
    · simp at h
    · have hq1 : (⟨0 + 1, hq⟩ : Fin 5) = 1 := rfl
      rw [hq1]; rfl
    · simp at h
    · simp at h
    · simp at h
    · omega

private theorem lrPDA_push (u : BinWord) (X : Option (Fin 2)) (rest : List (Option (Fin 2))) :
    MPRun lrPDA (0, X :: rest) (u.map Fin.castSucc)
      (0, u.reverse.map some ++ (X :: rest)) := by
  induction u generalizing X rest with
  | nil => exact MPRun.refl (c := (0, X :: rest))
  | cons a u ih =>
      rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨j, rfl⟩
      · have hs : lrPDA.stepRead 0 X 0 = some (0, [some 0, X]) := rfl
        simpa [List.reverse_cons, List.map_append, List.append_assoc] using
          MPRun.read hs (ih (some 0) (X :: rest))
      · have hj : j = 0 := Subsingleton.elim j 0
        have ha1 : j.succ = (1 : Fin 2) := by rw [hj]; rfl
        rw [ha1]
        have hs : lrPDA.stepRead 0 X 1 = some (0, [some 1, X]) := rfl
        simpa [List.reverse_cons, List.map_append, List.append_assoc] using
          MPRun.read hs (ih (some 1) (X :: rest))

private theorem lrPDA_pop (u : BinWord) :
    MPRun lrPDA (1, u.map some ++ [none]) (u.map Fin.castSucc) (3, [none]) := by
  induction u with
  | nil => exact MPRun.epsCons (q := 1) (X := none) (stk := []) rfl (MPRun.refl _)
  | cons a u ih =>
      have h1 : lrPDA.stepEps 1 (some (some a)) = some (2, [some a]) := rfl
      have h2 : lrPDA.stepRead 2 (some a) (Fin.castSucc a) = some (1, []) := by
        simp [lrPDA]
      exact MPRun.epsCons h1 (MPRun.read h2 ih)

private def LRReachInv (u : BinWord) (q : Fin 5) (w : List (Fin 3)) : Prop :=
  if q = 0 then ∃ p : BinWord, w = p.map Fin.castSucc ++ [2] ++ (p.reverse ++ u).map Fin.castSucc
  else if q = 1 then w = u.map Fin.castSucc
  else if q = 2 then u ≠ [] ∧ w = u.map Fin.castSucc
  else if q = 3 then w = []
  else False

private theorem lrPDA_sound_aux {c c_end : Fin 5 × List (Option (Fin 2))} {w : List (Fin 3)}
    (hrun : MPRun lrPDA c w c_end) (hacc : lrPDA.accept c_end.1) :
    ∀ u : BinWord, c.2 = u.map some ++ [none] → LRReachInv u c.1 w := by
  induction hrun with
  | refl c' =>
      intro u _; have hq : c'.1 = 3 := hacc; simp [LRReachInv, hq]
  | epsBot h _ => simp [lrPDA] at h
  | @epsCons q q' X stk' γ w' c' h hrest ih =>
      intro u hstk; dsimp only at hstk ⊢
      rcases q with ⟨_ | _ | _ | _ | _ | _, hq⟩ <;> simp only [lrPDA] at h
      · cases h
      · have hq1 : (⟨0 + 1, hq⟩ : Fin 5) = 1 := rfl
        rw [hq1] at h ⊢
        cases X with
        | none =>
            cases h; cases u with
            | nil =>
                cases hstk
                have hw' := ih hacc [] rfl
                simp only [LRReachInv] at hw' ⊢
                exact hw'
            | cons _ _ => simp at hstk
        | some b =>
            cases h; cases u with
            | nil => simp at hstk
            | cons b' u' =>
                simp only [List.map_cons, List.cons_append, List.cons.injEq,
                  Option.some.injEq] at hstk
                rcases hstk with ⟨rfl, hu⟩
                have hw' := ih hacc (b :: u') (by rw [hu]; simp)
                simp only [LRReachInv] at hw' ⊢
                exact hw'.2
      · cases h
      · cases h
      · cases h
      · omega
  | @read q q' X a stk' γ w' c' h hrest ih =>
      intro u hstk; dsimp only at hstk ⊢
      rcases q with ⟨_ | _ | _ | _ | _ | _, hq⟩
      · have hq0 : (⟨0, hq⟩ : Fin 5) = 0 := rfl
        rw [hq0] at h ⊢
        rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨j, rfl⟩
        · simp only [lrPDA] at h; cases h
          have hw' := ih hacc (0 :: u) (by show (some 0 :: (X :: stk')) = _; rw [hstk]; simp)
          simp only [LRReachInv] at hw' ⊢
          rcases hw' with ⟨p, rfl⟩
          exact ⟨0 :: p, by simp [List.reverse_cons, List.append_assoc]⟩
        · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
          · simp only [lrPDA] at h; cases h
            have hw' := ih hacc (1 :: u) (by show (some 1 :: (X :: stk')) = _; rw [hstk]; simp)
            simp only [LRReachInv] at hw' ⊢
            rcases hw' with ⟨p, rfl⟩
            exact ⟨1 :: p, by simp [List.reverse_cons, List.append_assoc]⟩
          · have hk : k = 0 := Subsingleton.elim k 0
            have ha2 : (Fin.succ (Fin.succ k) : Fin 3) = 2 := by rw [hk]; rfl
            rw [ha2] at h ⊢
            simp only [lrPDA] at h; cases h
            have hw' := ih hacc u hstk
            simp only [LRReachInv] at hw' ⊢
            exact ⟨[], by rw [hw']; simp⟩
      · simp [lrPDA] at h
      · have hq2 : (⟨0 + 1 + 1, hq⟩ : Fin 5) = 2 := rfl
        rw [hq2] at h ⊢
        cases X with
        | none =>
            cases u with
            | nil =>
                cases hstk
                simp only [lrPDA] at h; cases h
                have hw' := ih hacc [] rfl; simp [LRReachInv] at hw'
            | cons _ _ => simp at hstk
        | some b =>
            cases u with
            | nil => simp at hstk
            | cons b' u' =>
                simp only [List.map_cons, List.cons_append, List.cons.injEq,
                  Option.some.injEq] at hstk
                rcases hstk with ⟨rfl, hu⟩
                simp only [lrPDA] at h
                split at h
                · next ha =>
                    cases h
                    have hw' := ih hacc u' (by rw [hu]; simp)
                    simp only [LRReachInv] at hw' ⊢
                    rw [ha, hw']; simp
                · cases h
                  have hw' := ih hacc (b :: u') (by rw [hu]; simp)
                  simp [LRReachInv] at hw'
      · have hq3 : (⟨0 + 1 + 1 + 1, hq⟩ : Fin 5) = 3 := rfl
        rw [hq3] at h
        simp only [lrPDA] at h; cases h
        have hw' := ih hacc u (by simpa using hstk); simp [LRReachInv] at hw'
      · have hq4 : (⟨0 + 1 + 1 + 1 + 1, hq⟩ : Fin 5) = 4 := rfl
        rw [hq4] at h
        simp only [lrPDA] at h; cases h
        have hw' := ih hacc u (by simpa using hstk); simp [LRReachInv] at hw'
      · omega

/-- `L_R` belongs to `GJLZ24.IsDCFL`. -/
theorem L_R_gjlz24_isDCFL : GJLZ24.IsDCFL L_R := by
  rcases lrPDA.toGJLZ24IsDCFL with ⟨Q, Γ, hQ, hG, hdQ, hdG, P, hdet, hacc⟩
  refine ⟨Q, Γ, hQ, hG, hdQ, hdG, P, hdet, fun w => ?_⟩
  rw [hacc w]
  constructor
  · rintro ⟨c_end, hrun, hc⟩
    rcases lrPDA_sound_aux hrun hc [] rfl with ⟨u, rfl⟩
    exact ⟨u, by simp⟩
  · rintro ⟨u, rfl⟩
    change ∃ c_end, MPRun lrPDA (0, [none]) _ c_end ∧ lrPDA.accept c_end.1
    refine ⟨(3, [none]), ?_, rfl⟩
    have h1 := lrPDA_push u none []
    have hcons : ∃ X rest, u.reverse.map some ++ [none] = X :: rest := by
      cases h : u.reverse.map some ++ [none] with
      | nil => simp at h
      | cons X rest => exact ⟨X, rest, rfl⟩
    rcases hcons with ⟨X, rest, hX⟩
    have hmid : MPRun lrPDA (0, X :: rest) (2 :: u.reverse.map Fin.castSucc) (3, [none]) := by
      have hs : lrPDA.stepRead 0 X 2 = some (1, [X]) := rfl
      refine MPRun.read hs ?_
      simpa [← hX] using lrPDA_pop u.reverse
    rw [← hX] at hmid
    simpa [List.append_assoc] using MPRun.trans h1 hmid

private theorem castSucc_ne_two (b : Fin 2) : Fin.castSucc b ≠ (2 : Fin 3) := by
  intro h
  have hv := congrArg Fin.val h
  simp only [Fin.val_castSucc, Fin.val_two] at hv
  omega

/-- `L_R` is not regular. -/
theorem L_R_not_isRegular : ¬ Language.IsRegular L_R := by
  rintro ⟨σ, hFσ, M, hM⟩
  let m := Fintype.card σ + 1
  have hcard : Fintype.card σ < Fintype.card (Fin m → Fin 2) := by
    have := Nat.lt_two_pow_self (n := m)
    simp only [Fintype.card_fun, Fintype.card_fin]
    omega
  let f : (Fin m → Fin 2) → σ := fun u => M.evalFrom M.start ((List.ofFn u).map Fin.castSucc)
  rcases Fintype.exists_ne_map_eq_of_card_lt f hcard with ⟨u₁, u₂, hu, hEq⟩
  have h1 : (List.ofFn u₁).map Fin.castSucc ++ ([2] ++ (List.ofFn u₁).reverse.map Fin.castSucc) ∈
      M.accepts := by
    rw [← List.append_assoc, hM]; exact ⟨List.ofFn u₁, rfl⟩
  have h2 : (List.ofFn u₂).map Fin.castSucc ++ [2] ++ (List.ofFn u₁).reverse.map Fin.castSucc ∈
      L_R := by
    rw [← hM]
    have h1' : M.evalFrom M.start ((List.ofFn u₁).map Fin.castSucc ++
        ([2] ++ (List.ofFn u₁).reverse.map Fin.castSucc)) ∈ M.accept := h1
    have h2' : M.evalFrom M.start ((List.ofFn u₂).map Fin.castSucc ++
        ([2] ++ (List.ofFn u₁).reverse.map Fin.castSucc)) ∈ M.accept := by
      rw [DFA.evalFrom_of_append]
      change M.evalFrom (f u₂) ([2] ++ (List.ofFn u₁).reverse.map Fin.castSucc) ∈ M.accept
      rw [← hEq]
      change M.evalFrom (M.evalFrom M.start ((List.ofFn u₁).map Fin.castSucc))
        ([2] ++ (List.ofFn u₁).reverse.map Fin.castSucc) ∈ M.accept
      rw [← DFA.evalFrom_of_append]
      exact h1'
    rw [List.append_assoc]
    exact h2'
  rcases h2 with ⟨v, hv⟩
  have hv_prefix : List.takeWhile (· ≠ (2 : Fin 3))
      ((List.ofFn u₂).map Fin.castSucc ++ [2] ++ (List.ofFn u₁).reverse.map Fin.castSucc) =
      (List.ofFn u₂).map Fin.castSucc := by
    rw [List.append_assoc, List.takeWhile_append_of_pos]
    · simp
    · intro x hx; rcases List.mem_map.mp hx with ⟨b, _, rfl⟩
      exact decide_eq_true (castSucc_ne_two b)
  have hv_prefix2 : List.takeWhile (· ≠ (2 : Fin 3))
      (v.map Fin.castSucc ++ [2] ++ v.reverse.map Fin.castSucc) = v.map Fin.castSucc := by
    rw [List.append_assoc, List.takeWhile_append_of_pos]
    · simp
    · intro x hx; rcases List.mem_map.mp hx with ⟨b, _, rfl⟩
      exact decide_eq_true (castSucc_ne_two b)
  have hinj : Function.Injective (Fin.castSucc : Fin 2 → Fin 3) :=
    fun a b hab => Fin.ext (by simpa using congrArg Fin.val hab)
  have hvu2 : v = List.ofFn u₂ := by
    have := congrArg (List.takeWhile (· ≠ (2 : Fin 3))) hv
    rw [hv_prefix, hv_prefix2] at this
    exact List.map_injective_iff.mpr hinj this.symm
  subst hvu2
  have hrev : (List.ofFn u₂).reverse = (List.ofFn u₁).reverse := by
    have hv' := hv
    simp only [List.append_assoc, List.append_cancel_left_eq] at hv'
    exact List.map_injective_iff.mpr hinj hv'.symm
  have hlist : List.ofFn u₁ = List.ofFn u₂ := by
    have := congrArg List.reverse hrev
    simpa using this.symm
  exact hu (List.ofFn_injective hlist)

end LRResults

/-!
## 2. Pure-`ℕ` Finite Multicolored Ramsey (`Claim 12` `R_c(3)` and `ramseyFinite`)
-/

section FiniteRamsey

private def ramseyMeasure {c : ℕ} (q : Fin c → ℕ) : ℕ :=
  ∑ i : Fin c, q i

private theorem ramseyMeasure_update_lt {c : ℕ} (q : Fin c → ℕ) (i : Fin c) (hi : 1 ≤ q i) :
    ramseyMeasure (Function.update q i (q i - 1)) < ramseyMeasure q := by
  have hsplit := Finset.add_sum_erase Finset.univ q (Finset.mem_univ i)
  have hsplit' := Finset.add_sum_erase Finset.univ (Function.update q i (q i - 1)) (Finset.mem_univ i)
  have hrest : ∑ j ∈ Finset.univ.erase i, Function.update q i (q i - 1) j =
      ∑ j ∈ Finset.univ.erase i, q j := by
    refine Finset.sum_congr rfl fun j hj => ?_
    exact Function.update_of_ne (Finset.ne_of_mem_erase hj) _ q
  simp only [ramseyMeasure]
  rw [← hsplit, ← hsplit', Function.update_self, hrest]
  omega

/-- Pure-`ℕ` heterogeneous multicolored Ramsey threshold `R(q_0, ..., q_{c-1})`. -/
def ramseySum (c : ℕ) (q : Fin c → ℕ) : ℕ :=
  if _ : ∃ i, q i = 0 then 0
  else if _ : ∃ i, q i = 1 then 1
  else if _ : 0 < c then
    1 + ∑ i : Fin c, ramseySum c (Function.update q i (q i - 1))
  else 0
termination_by ramseyMeasure q
decreasing_by
  exact ramseyMeasure_update_lt q i (by
    rename_i h0 _ _
    have hi0 := not_exists.mp h0 i
    omega)

private theorem ramseySum_finset {c : ℕ} (hc : 0 < c) (q : Fin c → ℕ)
    (col : ℕ → ℕ → Fin c) (S : Finset ℕ) (hcard : ramseySum c q ≤ S.card) :
    ∃ (i : Fin c) (T : Finset ℕ), T ⊆ S ∧ T.card = q i ∧
      ∀ x ∈ T, ∀ y ∈ T, x < y → col x y = i := by
  by_cases h0 : ∃ i, q i = 0
  · rcases h0 with ⟨i, hi⟩
    exact ⟨i, ∅, Finset.empty_subset S, by simp [hi], fun _ hx => by simp at hx⟩
  · by_cases h1 : ∃ i, q i = 1
    · rcases h1 with ⟨i, hi⟩
      have hpos : 0 < S.card := by
        have hex1 : ∃ j, q j = 1 := ⟨i, hi⟩
        rw [ramseySum] at hcard
        (split_ifs at hcard; try contradiction)
        exact hcard
      rcases Finset.card_pos.mp hpos with ⟨x, hx⟩
      refine ⟨i, {x}, Finset.singleton_subset_iff.mpr hx, by simp [hi], fun a ha b hb hab => ?_⟩
      simp only [Finset.mem_singleton] at ha hb
      subst ha; subst hb; exact absurd hab (Nat.lt_irrefl _)
    · have hstep : 1 + ∑ i : Fin c, ramseySum c (Function.update q i (q i - 1)) ≤ S.card := by
        rw [ramseySum] at hcard
        (split_ifs at hcard; try contradiction)
        exact hcard
      have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      set x₀ := S.min' hne
      have hx₀ : x₀ ∈ S := Finset.min'_mem S hne
      let S' := S.erase x₀
      have hS' : ∑ i : Fin c, ramseySum c (Function.update q i (q i - 1)) ≤ S'.card := by
        have hcS' : S'.card = S.card - 1 := Finset.card_erase_of_mem hx₀
        omega
      let part : Fin c → Finset ℕ := fun i => S'.filter (fun y => col x₀ y = i)
      have hunion : S' = Finset.univ.biUnion part := by
        ext y
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, part, Finset.mem_filter]
        exact ⟨fun hy => ⟨col x₀ y, hy, rfl⟩, fun ⟨_, hy, _⟩ => hy⟩
      have hS'_le : S'.card ≤ ∑ i : Fin c, (part i).card := by
        rw [hunion]
        exact Finset.card_biUnion_le
      have hsum_le : ∑ i : Fin c, ramseySum c (Function.update q i (q i - 1)) ≤
          ∑ i : Fin c, (part i).card := le_trans hS' hS'_le
      have hex : ∃ i : Fin c, ramseySum c (Function.update q i (q i - 1)) ≤ (part i).card := by
        by_contra hlt
        push Not at hlt
        have hlt_sum : ∑ i : Fin c, (part i).card <
            ∑ i : Fin c, ramseySum c (Function.update q i (q i - 1)) := by
          have : Nonempty (Fin c) := ⟨⟨0, hc⟩⟩
          exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => hlt i
        omega
      rcases hex with ⟨i, hi_card⟩
      have hdec := ramseyMeasure_update_lt q i (by
        have hqi0 := not_exists.mp h0 i
        omega)
      rcases ramseySum_finset hc (Function.update q i (q i - 1)) col (part i) hi_card with
        ⟨j, T, hTsub, hTcard, hTmono⟩
      by_cases hij : j = i
      · subst hij
        have hx₀T : x₀ ∉ T := fun hx => by
          have := hTsub hx
          simp only [part, S', Finset.mem_filter, Finset.mem_erase] at this
          exact this.1.1 rfl
        refine ⟨j, insert x₀ T, ?_, ?_, ?_⟩
        · exact Finset.insert_subset_iff.mpr ⟨hx₀, fun y hy =>
            Finset.erase_subset x₀ S (Finset.filter_subset _ S' (hTsub hy))⟩
        · rw [Finset.card_insert_of_notMem hx₀T, hTcard, Function.update_self]
          have hq0 := not_exists.mp h0 j
          omega
        · intro a ha b hb hab
          simp only [Finset.mem_insert] at ha hb
          rcases ha with rfl | ha <;> rcases hb with rfl | hb
          · exact absurd hab (Nat.lt_irrefl _)
          · have hmem := hTsub hb
            simp only [part, Finset.mem_filter] at hmem
            exact hmem.2
          · have hmem := hTsub ha
            simp only [part, S', Finset.mem_filter, Finset.mem_erase] at hmem
            have hle : x₀ ≤ a := Finset.min'_le S a hmem.1.2
            omega
          · exact hTmono a ha b hb hab
      · refine ⟨j, T, fun y hy => Finset.erase_subset x₀ S (Finset.filter_subset _ S' (hTsub hy)),
          ?_, hTmono⟩
        rw [hTcard, Function.update_of_ne hij]
termination_by ramseyMeasure q

private noncomputable def finsetMinFun : ∀ (k : ℕ), Finset ℕ → Fin k → ℕ
  | 0, _, i => Fin.elim0 i
  | k + 1, T, i =>
      if hne : T.Nonempty then
        Fin.cases (T.min' hne) (fun j => finsetMinFun k (T.erase (T.min' hne)) j) i
      else 0

private theorem finsetMinFun_spec : ∀ (k : ℕ) (T : Finset ℕ), T.card = k →
    StrictMono (finsetMinFun k T) ∧ ∀ i, finsetMinFun k T i ∈ T
  | 0, _, _ => ⟨fun i => i.elim0, fun i => i.elim0⟩
  | k + 1, T, hT => by
      have hne : T.Nonempty := Finset.card_pos.mp (by omega)
      set x₀ := T.min' hne
      have hx₀ : x₀ ∈ T := Finset.min'_mem T hne
      have hT' : (T.erase x₀).card = k := by rw [Finset.card_erase_of_mem hx₀, hT]; omega
      rcases finsetMinFun_spec k (T.erase x₀) hT' with ⟨hmono, hmem⟩
      constructor
      · intro i j hij
        simp only [finsetMinFun]
        split_ifs
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
        · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
          · exact absurd hij (Nat.lt_irrefl _)
          · simp only [Fin.cases_zero, Fin.cases_succ]
            have hmj := Finset.mem_erase.mp (hmem j')
            have hle : x₀ ≤ finsetMinFun k (T.erase x₀) j' := Finset.min'_le T _ hmj.2
            exact Nat.lt_of_le_of_ne hle (Ne.symm hmj.1)
        · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
          · have hlt := Fin.succ_pos i'; omega
          · simp only [Fin.cases_succ]
            exact hmono (Fin.succ_lt_succ_iff.mp hij)
      · intro i
        simp only [finsetMinFun]
        split_ifs
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
        · simpa using hx₀
        · exact Finset.erase_subset x₀ T (hmem i')

/-- Explicit finite multicolored Ramsey bound for cliques of size `m` in `c` colors (`0`-Real). -/
def ramseyBound (c m : ℕ) : ℕ :=
  ramseySum c (fun _ => m)

/-- Pure-`ℕ` finite multicolored Ramsey theorem for cliques of size `m` in `c` colors. -/
theorem ramseyFinite {c m : ℕ} (hc : 0 < c) (col : Fin (ramseyBound c m) → Fin (ramseyBound c m) → Fin c) :
    ∃ (color : Fin c) (f : Fin m → Fin (ramseyBound c m)),
      StrictMono f ∧ ∀ i j : Fin m, i < j → col (f i) (f j) = color := by
  let N := ramseyBound c m
  let S : Finset ℕ := Finset.range N
  let colℕ : ℕ → ℕ → Fin c := fun x y =>
    if hx : x < N then if hy : y < N then col ⟨x, hx⟩ ⟨y, hy⟩ else ⟨0, hc⟩ else ⟨0, hc⟩
  have hcard : ramseySum c (fun _ => m) ≤ S.card := by
    simp [S, N, ramseyBound]
  rcases ramseySum_finset hc (fun _ => m) colℕ S hcard with ⟨color, T, hTsub, hTcard, hTmono⟩
  rcases finsetMinFun_spec m T hTcard with ⟨hg_mono, hg_mem⟩
  let g := finsetMinFun m T
  refine ⟨color, fun i => ⟨g i, Finset.mem_range.mp (hTsub (hg_mem i))⟩, ?_, ?_⟩
  · intro i j hij
    exact hg_mono hij
  · intro i j hij
    have hlt : g i < g j := hg_mono hij
    have hxi : g i < N := Finset.mem_range.mp (hTsub (hg_mem i))
    have hxj : g j < N := Finset.mem_range.mp (hTsub (hg_mem j))
    have hEq := hTmono (g i) (hg_mem i) (g j) (hg_mem j) hlt
    simpa [colℕ, hxi, hxj] using hEq

/-- Specialized finite multicolored triangle Ramsey theorem `R_c(3)` (`Claim 12` core, `0`-Real). -/
theorem ramsey3 {C : Type} [Fintype C] [DecidableEq C] [Nonempty C] :
    ∃ N : ℕ, ∀ col : Fin N → Fin N → C,
      ∃ (color : C) (a b c : Fin N),
        a < b ∧ b < c ∧ col a b = color ∧ col b c = color ∧ col a c = color := by
  let k := Fintype.card C
  have hk : 0 < k := Fintype.card_pos
  let e := Fintype.equivFin C
  refine ⟨ramseyBound k 3, fun col => ?_⟩
  rcases ramseyFinite hk (fun i j => e (col i j)) with ⟨cfin, f, hf, hmono⟩
  refine ⟨e.symm cfin, f 0, f 1, f 2, hf (by decide), hf (by decide), ?_, ?_, ?_⟩
  · exact e.injective (by simpa using hmono 0 1 (by decide))
  · exact e.injective (by simpa using hmono 1 2 (by decide))
  · exact e.injective (by simpa using hmono 0 2 (by decide))

/-- Fintype-indexed general clique Ramsey theorem `R_c(m)` over any nonempty finite color type `C`. -/
theorem ramseyClique {C : Type} [Fintype C] [DecidableEq C] [Nonempty C] (m : ℕ) :
    ∃ N : ℕ, ∀ col : Fin N → Fin N → C,
      ∃ (color : C) (f : Fin m → Fin N),
        StrictMono f ∧ ∀ i j : Fin m, i < j → col (f i) (f j) = color := by
  let k := Fintype.card C
  have hk : 0 < k := Fintype.card_pos
  let e := Fintype.equivFin C
  refine ⟨ramseyBound k m, fun col => ?_⟩
  rcases ramseyFinite (m := m) hk (fun i j => e (col i j)) with ⟨cfin, f, hf, hmono⟩
  exact ⟨e.symm cfin, f, hf, fun i j hij => e.injective (by simpa using hmono i j hij)⟩

end FiniteRamsey


/-!
## 3. Myhill–Nerode Minimality, `Claims 6–14`, `Lemma 5`, `Theorem 1`, and `Corollary 3`
-/

section PumpingBridge

/-- Myhill–Nerode right-congruence equivalence modulo `L`. -/
def MNequiv {α : Type} (L : Language α) (u v : List α) : Prop :=
  ∀ z : List α, L (u ++ z) ↔ L (v ++ z)

private theorem mnEquiv_refl {α : Type} (L : Language α) (u : List α) : MNequiv L u u :=
  fun _ => Iff.rfl

private theorem mnEquiv_symm {α : Type} {L : Language α} {u v : List α}
    (h : MNequiv L u v) : MNequiv L v u :=
  fun z => (h z).symm

private theorem mnEquiv_trans {α : Type} {L : Language α} {u v w : List α}
    (h₁ : MNequiv L u v) (h₂ : MNequiv L v w) : MNequiv L u w :=
  fun z => (h₁ z).trans (h₂ z)

private theorem mnEquiv_append_right {α : Type} {L : Language α} {u v : List α}
    (h : MNequiv L u v) (s : List α) : MNequiv L (u ++ s) (v ++ s) := by
  intro z
  rw [List.append_assoc, List.append_assoc]
  exact h (s ++ z)

/-- `w` is Myhill–Nerode minimal modulo `L` if no strictly shorter word is `MNequiv L` to `w`. -/
def IsMNMinimal {α : Type} (L : Language α) (w : List α) : Prop :=
  ∀ u : List α, u.length < w.length → ¬ MNequiv L u w

private theorem list_take_append_drop {α : Type} (w : List α) (k : ℕ) :
    w.take k ++ w.drop k = w :=
  List.take_append_drop k w

private theorem isMNMinimal_take {α : Type} {L : Language α} {w : List α}
    (hw : IsMNMinimal L w) (k : ℕ) : IsMNMinimal L (w.take k) := by
  intro u hlen heq
  have heq_full : MNequiv L (u ++ w.drop k) w := by
    have h1 := mnEquiv_append_right heq (w.drop k)
    rwa [list_take_append_drop] at h1
  have hlt : (u ++ w.drop k).length < w.length := by
    simp only [List.length_append, List.length_take, List.length_drop] at hlen ⊢
    omega
  exact hw (u ++ w.drop k) hlt heq_full

private theorem isMNMinimal_cut {α : Type} {L : Language α} {w : List α}
    (hw : IsMNMinimal L w) {k : ℕ} (hk : k ≤ w.length) {u : List α}
    (hu : u.length < k) : ¬ MNequiv L u (w.take k) := by
  intro heq
  have hmin := isMNMinimal_take hw k
  exact hmin u (by rw [List.length_take, min_eq_left hk]; exact hu) heq

private theorem exists_mnMinimal_le {α : Type} (L : Language α) :
    ∀ (n : ℕ) (u : List α), u.length = n →
      ∃ w : List α, w.length ≤ u.length ∧ IsMNMinimal L w ∧ MNequiv L w u
  | n, u, hn => by
      by_cases hmin : IsMNMinimal L u
      · exact ⟨u, le_refl _, hmin, mnEquiv_refl L u⟩
      · unfold IsMNMinimal at hmin
        push Not at hmin
        rcases hmin with ⟨v, hvlen, hveq⟩
        have hlt : v.length < n := by omega
        rcases exists_mnMinimal_le L v.length v rfl with ⟨w, hwlen, hwmin, hweq⟩
        exact ⟨w, le_trans hwlen (le_of_lt hvlen), hwmin, mnEquiv_trans hweq hveq⟩
termination_by n => n

private theorem not_isRegular_exists_long_mnMinimal {α : Type} [Fintype α] {L : Language α}
    (hNReg : ¬ Language.IsRegular L) (K : ℕ) :
    ∃ w : List α, K ≤ w.length ∧ IsMNMinimal L w := by
  classical
  by_contra hlt_raw
  push Not at hlt_raw
  have hlt : ∀ w : List α, IsMNMinimal L w → w.length < K :=
    fun w hm => by by_contra hle; exact hlt_raw w (not_lt.mp hle) hm
  have hKpos : 0 < K := by
    by_contra hK0
    have hKeq : K = 0 := by omega
    subst hKeq
    have hmin0 : IsMNMinimal L ([] : List α) := fun _ hu => by simp at hu
    have hbad := hlt [] hmin0
    simp at hbad
  let FinWords := Σ n : Fin K, Fin n.1 → α
  let toWord : FinWords → List α := fun x => List.ofFn x.2
  have hfin : ∀ w : List α, ∃ x : FinWords, MNequiv L (toWord x) w := by
    intro w
    rcases exists_mnMinimal_le L w.length w rfl with ⟨m, _, hm_min, hm_eq⟩
    have hmK : m.length < K := hlt m hm_min
    refine ⟨⟨⟨m.length, hmK⟩, fun i => m[i.1]'i.2⟩, ?_⟩
    have hofFn : toWord ⟨⟨m.length, hmK⟩, fun i => m[i.1]'i.2⟩ = m := by
      simp [toWord, List.ofFn_getElem]
    simpa [hofFn] using hm_eq
  let canon : (List α → Prop) → FinWords := fun P =>
    if h : ∃ w : List α, P = fun z => L (w ++ z) then
      Classical.choose (hfin (Classical.choose h))
    else ⟨⟨0, hKpos⟩, Fin.elim0⟩
  have hcanon_spec : ∀ u : List α, MNequiv L (toWord (canon (fun z => L (u ++ z)))) u := by
    intro u
    have hex : ∃ w : List α, (fun z => L (u ++ z)) = (fun z => L (w ++ z)) := ⟨u, rfl⟩
    have heq_p : canon (fun z => L (u ++ z)) = Classical.choose (hfin (Classical.choose hex)) := by
      simp only [canon]
      split_ifs
      · rfl
    rw [heq_p]
    have hc1 := Classical.choose_spec (hfin (Classical.choose hex))
    have hc2 := Classical.choose_spec hex
    intro z
    have hc2z := congrFun hc2 z
    exact (hc1 z).trans (by rw [← hc2z])
  let M : DFA α FinWords :=
    { step := fun s a => canon (fun z => L ((toWord s ++ [a]) ++ z))
      start := canon (fun z => L ([] ++ z))
      accept := { s : FinWords | L (toWord s) } }
  have heval : ∀ w : List α, MNequiv L (toWord (M.evalFrom M.start w)) w := by
    intro w
    induction w using List.reverseRecOn with
    | nil => simpa [M, DFA.evalFrom] using hcanon_spec []
    | append_singleton w a ih =>
        rw [DFA.evalFrom_of_append]
        have hres : (fun z => L ((toWord (M.evalFrom M.start w) ++ [a]) ++ z)) =
            (fun z => L ((w ++ [a]) ++ z)) := by
          funext z
          exact propext (mnEquiv_append_right ih [a] z)
        change MNequiv L (toWord (M.step (M.evalFrom M.start w) a)) (w ++ [a])
        simpa only [M, hres] using hcanon_spec (w ++ [a])
  have hacc : M.accepts = L := by
    ext w
    change L (toWord (M.evalFrom M.start w)) ↔ L w
    have h0 := heval w []
    simpa using h0
  exact hNReg ⟨FinWords, inferInstance, M, hacc⟩

/-- Unique stable configuration reached by a total `JSDPDA` with bottom invariant after reading `w`. -/
def cfgOf {Q α Γ : Type} (M : JSDPDA Q α Γ) (_ : M.IsTotal) (_ : M.BotInvariant M.initSym)
    (w : List α) : JSConfig Q Γ :=
  (M.runStable (M.start, [M.initSym]) w).getD (M.start, [M.initSym])

private theorem runStable_cfgOf {Q α Γ : Type} (M : JSDPDA Q α Γ) (htot : M.IsTotal)
    (hbot : M.BotInvariant M.initSym) (w : List α) :
    M.runStable (M.start, [M.initSym]) w = some (cfgOf M htot hbot w) := by
  rcases M.runStable_bot_total htot hbot M.start [] w with ⟨q, α', h⟩
  simp only [List.nil_append] at h
  simp [cfgOf, h]

private theorem cfgOf_nil {Q α Γ : Type} (M : JSDPDA Q α Γ) (htot : M.IsTotal)
    (hbot : M.BotInvariant M.initSym) :
    cfgOf M htot hbot [] = (M.start, [M.initSym]) := by
  have h := runStable_cfgOf M htot hbot []
  simp [JSDPDA.runStable, JSDPDA.epsClose, hbot.1 M.start] at h
  exact h.symm

private theorem cfgOf_bot_tail {Q α Γ : Type} (M : JSDPDA Q α Γ) (htot : M.IsTotal)
    (hbot : M.BotInvariant M.initSym) (w : List α) :
    ∃ α' : List Γ, (cfgOf M htot hbot w).2 = α' ++ [M.initSym] := by
  rcases M.runStable_bot_total htot hbot M.start [] w with ⟨q, α', h⟩
  simp only [List.nil_append] at h
  rw [runStable_cfgOf M htot hbot w, Option.some.injEq] at h
  exact ⟨α', congrArg Prod.snd h⟩

private theorem cfgOf_one_le_length {Q α Γ : Type} (M : JSDPDA Q α Γ) (htot : M.IsTotal)
    (hbot : M.BotInvariant M.initSym) (w : List α) :
    1 ≤ (cfgOf M htot hbot w).2.length := by
  rcases cfgOf_bot_tail M htot hbot w with ⟨α', hα⟩
  rw [hα, List.length_append, List.length_singleton]
  omega

private theorem cfgOf_isStable {Q α Γ : Type} (M : JSDPDA Q α Γ) (htot : M.IsTotal)
    (hbot : M.BotInvariant M.initSym) (w : List α) :
    M.IsStable (cfgOf M htot hbot w) := by
  have h := runStable_cfgOf M htot hbot w
  exact ((M.jsRun_iff_runStable).mpr h).2

private theorem cfgOf_append {Q α Γ : Type} (M : JSDPDA Q α Γ) (htot : M.IsTotal)
    (hbot : M.BotInvariant M.initSym) (u v : List α) :
    M.runStable (cfgOf M htot hbot u) v = some (cfgOf M htot hbot (u ++ v)) := by
  have h := M.runStable_append (M.start, [M.initSym]) u v
  rw [runStable_cfgOf M htot hbot u, runStable_cfgOf M htot hbot (u ++ v)] at h
  exact h.symm

private theorem mem_lang_iff_cfgOf {Q α Γ : Type} (M : JSDPDA Q α Γ) (htot : M.IsTotal)
    (hbot : M.BotInvariant M.initSym) (u : List α) {v : List α} (hv : v ≠ []) :
    u ++ v ∈ M.lang ↔ v ∈ M.langFrom (cfgOf M htot hbot u) := by
  change u ++ v ∈ M.langFrom (M.start, [M.initSym]) ↔ _
  rw [M.append_mem_langFrom_iff (M.start, [M.initSym]) u v hv, runStable_cfgOf M htot hbot u]
  simp only [Option.some.injEq, exists_eq_left']

/-- `Claim 7` (`{ε}` difference): two words with identical `cfgOf` accept the exact same
nonempty suffixes `v ≠ []`. -/
theorem claim7_eps_diff {Q α Γ : Type} (M : JSDPDA Q α Γ) (htot : M.IsTotal)
    (hbot : M.BotInvariant M.initSym) {u₁ u₂ : List α}
    (heq : cfgOf M htot hbot u₁ = cfgOf M htot hbot u₂) {v : List α} (hv : v ≠ []) :
    u₁ ++ v ∈ M.lang ↔ u₂ ++ v ∈ M.lang := by
  rw [mem_lang_iff_cfgOf M htot hbot u₁ hv, mem_lang_iff_cfgOf M htot hbot u₂ hv, heq]

/-- `Claim 7` (`≤ 2` visits per stable configuration along any `IsMNMinimal` word): three prefixes
of a minimal word cannot all reach the same stable configuration `cfgOf`. -/
theorem claim7_at_most_two_visits {Q α Γ : Type} {L : Language α}
    (M : JSDPDA Q α Γ) (htot : M.IsTotal) (hbot : M.BotInvariant M.initSym)
    (hL : ∀ w, w ∈ M.lang ↔ L w) {W : List α} (hmin : IsMNMinimal L W)
    {i j k : ℕ} (hij : i < j) (hjk : j < k) (hk : k ≤ W.length)
    (h12 : cfgOf M htot hbot (W.take i) = cfgOf M htot hbot (W.take j))
    (h23 : cfgOf M htot hbot (W.take j) = cfgOf M htot hbot (W.take k)) : False := by
  have heq_two : ∀ a b, a < b → b ≤ W.length →
      cfgOf M htot hbot (W.take a) = cfgOf M htot hbot (W.take b) →
      (L (W.take a) ↔ L (W.take b)) → False := by
    intro a b hab hb hc hl
    have hlen_a : (W.take a).length < b := by rw [List.length_take]; omega
    refine isMNMinimal_cut hmin hb (u := W.take a) hlen_a ?_
    intro z
    cases z with
    | nil => simp [hl]
    | cons c z' =>
        rw [← hL (W.take a ++ c :: z'), ← hL (W.take b ++ c :: z')]
        exact claim7_eps_diff M htot hbot hc (List.cons_ne_nil c z')
  by_cases h1 : L (W.take i) ↔ L (W.take j)
  · exact heq_two i j hij (by omega) h12 h1
  · by_cases h2 : L (W.take j) ↔ L (W.take k)
    · exact heq_two j k hjk hk h23 h2
    · exact heq_two i k (lt_trans hij hjk) hk (h12.trans h23) (by tauto)

private theorem exists_tall_mnMinimal {Q α Γ : Type} [Fintype Q] [Fintype α] [Fintype Γ]
    {L : Language α} (hNReg : ¬ Language.IsRegular L)
    (M : JSDPDA Q α Γ) (htot : M.IsTotal) (hbot : M.BotInvariant M.initSym)
    (hL : ∀ w, w ∈ M.lang ↔ L w) (H : ℕ) :
    ∃ W : List α, IsMNMinimal L W ∧ H < (cfgOf M htot hbot W).2.length := by
  let SmallCfg := Bool × Q × (Fin (H + 1) → Option Γ)
  let K := Fintype.card SmallCfg + 1
  rcases not_isRegular_exists_long_mnMinimal hNReg K with ⟨W₀, hW₀len, hW₀min⟩
  by_cases htall : ∃ k ≤ W₀.length, H < (cfgOf M htot hbot (W₀.take k)).2.length
  · rcases htall with ⟨k, _, hHk⟩
    exact ⟨W₀.take k, isMNMinimal_take hW₀min k, hHk⟩
  · push Not at htall
    let f : Fin (K + 1) → SmallCfg := fun i =>
      let c := cfgOf M htot hbot (W₀.take i.1)
      (propBool (L (W₀.take i.1)), c.1, fun idx : Fin (H + 1) => c.2[idx.1]?)
    have hcard : Fintype.card SmallCfg < Fintype.card (Fin (K + 1)) := by
      rw [Fintype.card_fin]; omega
    rcases Fintype.exists_ne_map_eq_of_card_lt f hcard with ⟨i, j, hij, hfEq⟩
    wlog hlt : i.1 < j.1 generalizing i j with hwlog
    · have hij' : j.1 < i.1 := by
        have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
        omega
      exact hwlog j i hij.symm hfEq.symm hij'
    exfalso
    have hf1 := congrArg Prod.fst hfEq
    have hf2 := congrArg (fun x => x.2.1) hfEq
    have hf3 := congrArg (fun x => x.2.2) hfEq
    dsimp only [f] at hf1 hf2 hf3
    have hstk_eq : (cfgOf M htot hbot (W₀.take i.1)).2 =
        (cfgOf M htot hbot (W₀.take j.1)).2 := by
      apply List.ext_getElem?
      intro n
      by_cases hn : n < H + 1
      · exact congrFun hf3 ⟨n, hn⟩
      · have hi_le := htall i.1 (by omega)
        have hj_le := htall j.1 (by omega)
        rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    have hcfg_eq : cfgOf M htot hbot (W₀.take i.1) = cfgOf M htot hbot (W₀.take j.1) :=
      Prod.ext hf2 hstk_eq
    have hbool_eq : L (W₀.take i.1) ↔ L (W₀.take j.1) := by
      rw [← propBool_eq_true (L (W₀.take i.1)), hf1, propBool_eq_true]
    have hlen_i : (W₀.take i.1).length < j.1 := by rw [List.length_take]; omega
    refine isMNMinimal_cut hW₀min (by omega) (u := W₀.take i.1) hlen_i ?_
    intro z
    cases z with
    | nil => simp [hbool_eq]
    | cons a z' =>
        rw [← hL (W₀.take i.1 ++ a :: z'), ← hL (W₀.take j.1 ++ a :: z')]
        exact claim7_eps_diff M htot hbot hcfg_eq (List.cons_ne_nil a z')

private def stepInc {Q α Γ : Type} [Fintype Q] [Fintype α] [Fintype Γ]
    (M : JSDPDA Q α Γ) : ℕ :=
  max 1 (Finset.univ.sup fun p : Q × Γ × α =>
    match M.stepRead p.1 p.2.1 p.2.2 with
    | none => 0
    | some (_, γ) => γ.length)

private theorem stepStable_len_le_stepInc {Q α Γ : Type} [Fintype Q] [Fintype α] [Fintype Γ]
    (M : JSDPDA Q α Γ) {c c' : JSConfig Q Γ} {a : α}
    (h : M.stepStable c a = some c') : c'.2.length ≤ c.2.length + stepInc M := by
  simp only [JSDPDA.stepStable] at h
  cases he : M.epsClose c.1 c.2 with
  | mk r s =>
      rw [he] at h
      cases s with
      | nil => simp at h
      | cons X β =>
          dsimp only at h
          cases hr : M.stepRead r X a with
          | none => rw [hr] at h; cases h
          | some p =>
              rcases p with ⟨q, γ⟩
              rw [hr] at h
              simp only [Option.some.injEq] at h
              have hc' : c'.2.length ≤ (γ ++ β).length := by
                rw [← h]; exact M.epsClose_length_le q (γ ++ β)
              have heps_len := M.epsClose_length_le c.1 c.2
              rw [he] at heps_len
              have hγ : γ.length ≤ stepInc M := by
                have hsup := Finset.le_sup (f := fun p : Q × Γ × α =>
                    match M.stepRead p.1 p.2.1 p.2.2 with | none => 0 | some (_, γ) => γ.length)
                  (Finset.mem_univ (r, X, a))
                simp only [hr] at hsup
                exact le_trans hsup (le_max_right _ _)
              simp only [List.length_append, List.length_cons] at hc' heps_len
              omega

private theorem list_take_succ_append {α : Type} (w : List α) {i : ℕ} (hi : i < w.length) :
    w.take (i + 1) = w.take i ++ [w[i]] :=
  List.take_succ_eq_append_getElem hi

private theorem cfgOf_take_succ_len_le {Q α Γ : Type} [Fintype Q] [Fintype α] [Fintype Γ]
    (M : JSDPDA Q α Γ) (htot : M.IsTotal) (hbot : M.BotInvariant M.initSym)
    (W : List α) {i : ℕ} (hi : i < W.length) :
    (cfgOf M htot hbot (W.take (i + 1))).2.length ≤
      (cfgOf M htot hbot (W.take i)).2.length + stepInc M := by
  have happ := cfgOf_append M htot hbot (W.take i) [W[i]]
  rw [← list_take_succ_append W hi] at happ
  simp only [JSDPDA.runStable] at happ
  cases hst : M.stepStable (cfgOf M htot hbot (W.take i)) W[i] with
  | none => rw [hst] at happ; cases happ
  | some c₁ =>
      rw [hst] at happ
      simp only [Option.some.injEq] at happ
      have hst_c : c₁ = cfgOf M htot hbot (W.take (i + 1)) := by
        rw [← happ, M.epsClose_of_isStable]
        simp only [JSDPDA.stepStable] at hst
        cases he : M.epsClose (cfgOf M htot hbot (W.take i)).1 (cfgOf M htot hbot (W.take i)).2 with
        | mk r s =>
            rw [he] at hst
            cases s with
            | nil => simp at hst
            | cons X β =>
                dsimp only at hst
                cases hr : M.stepRead r X W[i] with
                | none => rw [hr] at hst; cases hst
                | some p =>
                    rw [hr] at hst; simp only [Option.some.injEq] at hst
                    rw [← hst]; exact M.epsClose_isStable p.1 _
      rw [← hst_c]
      exact stepStable_len_le_stepInc M hst

private def posAt {Q α Γ : Type} (M : JSDPDA Q α Γ) (htot : M.IsTotal)
    (hbot : M.BotInvariant M.initSym) (W : List α) (h : ℕ) (hh : 1 ≤ h) : ℕ :=
  have hne : ((Finset.range (W.length + 1)).filter
      fun i => (cfgOf M htot hbot (W.take i)).2.length ≤ h).Nonempty := by
    refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
    simpa [cfgOf_nil M htot hbot] using hh
  ((Finset.range (W.length + 1)).filter
    fun i => (cfgOf M htot hbot (W.take i)).2.length ≤ h).max' hne

private theorem posAt_spec {Q α Γ : Type} (M : JSDPDA Q α Γ) (htot : M.IsTotal)
    (hbot : M.BotInvariant M.initSym) (W : List α) {h : ℕ} (hh : 1 ≤ h) :
    posAt M htot hbot W h hh ≤ W.length ∧
      (cfgOf M htot hbot (W.take (posAt M htot hbot W h hh))).2.length ≤ h ∧
      (∀ j, posAt M htot hbot W h hh < j → j ≤ W.length →
        h < (cfgOf M htot hbot (W.take j)).2.length) := by
  let S := (Finset.range (W.length + 1)).filter
    fun i => (cfgOf M htot hbot (W.take i)).2.length ≤ h
  have h0S : 0 ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
    simp [cfgOf_nil M htot hbot, hh]
  have hmax : posAt M htot hbot W h hh ∈ S := Finset.max'_mem S ⟨0, h0S⟩
  rcases Finset.mem_filter.mp hmax with ⟨hr, hlen⟩
  refine ⟨by rw [Finset.mem_range] at hr; omega, hlen, fun j hj1 hj2 => ?_⟩
  by_contra hle
  push Not at hle
  have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle⟩
  have hle_max := Finset.le_max' S j hjS
  change j ≤ posAt M htot hbot W h hh at hle_max
  omega

/-- Suffix-minimum sequence along a sufficiently tall `IsMNMinimal` word (`Claim 8` spine). -/
private theorem extract_suffix_minima {Q α Γ : Type} [Fintype Q] [Fintype α] [Fintype Γ]
    (M : JSDPDA Q α Γ) (htot : M.IsTotal) (hbot : M.BotInvariant M.initSym)
    (W : List α) (N : ℕ) (htall : 1 + N * stepInc M < (cfgOf M htot hbot W).2.length) :
    ∃ idx : Fin N → ℕ,
      StrictMono idx ∧
      (∀ a : Fin N, idx a ≤ W.length) ∧
      (∀ (a : Fin N) (j : ℕ), idx a < j → j ≤ W.length →
        (cfgOf M htot hbot (W.take (idx a))).2.length <
          (cfgOf M htot hbot (W.take j)).2.length) := by
  let inc := stepInc M
  let idx : Fin N → ℕ := fun a => posAt M htot hbot W (1 + a.1 * inc) (by omega)
  have hspec : ∀ a : Fin N,
      idx a ≤ W.length ∧
      (cfgOf M htot hbot (W.take (idx a))).2.length ≤ 1 + a.1 * inc ∧
      (∀ j, idx a < j → j ≤ W.length →
        1 + a.1 * inc < (cfgOf M htot hbot (W.take j)).2.length) :=
    fun a => posAt_spec M htot hbot W (by omega)
  have hlt_len : ∀ a : Fin N, idx a < W.length := by
    intro a
    rcases hspec a with ⟨hle, hlen, _⟩
    have hlt_h : 1 + a.1 * inc < (cfgOf M htot hbot W).2.length := by
      have haN : a.1 * inc ≤ N * inc := Nat.mul_le_mul_right inc (le_of_lt a.2)
      change 1 + N * inc < (cfgOf M htot hbot W).2.length at htall
      omega
    by_contra h_eq
    have : idx a = W.length := le_antisymm hle (not_lt.mp h_eq)
    rw [this, List.take_length] at hlen
    omega
  have hstep_succ : ∀ a b : Fin N, a.1 + 1 = b.1 → idx a < idx b := by
    intro a b hab
    rcases hspec a with ⟨_, hlena, _⟩
    have hia_lt := hlt_len a
    have hstep := cfgOf_take_succ_len_le M htot hbot W hia_lt
    have hle_b : (cfgOf M htot hbot (W.take (idx a + 1))).2.length ≤ 1 + b.1 * inc := by
      have : 1 + a.1 * inc + inc = 1 + b.1 * inc := by
        rw [← hab, Nat.add_mul, Nat.one_mul, Nat.add_assoc]
      omega
    let S_b := (Finset.range (W.length + 1)).filter
      fun i => (cfgOf M htot hbot (W.take i)).2.length ≤ 1 + b.1 * inc
    have hmem : idx a + 1 ∈ S_b :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle_b⟩
    exact Nat.lt_of_succ_le (Finset.le_max' S_b (idx a + 1) hmem)
  have hmono : StrictMono idx := by
    intro a b hab
    have hnat : ∀ d : ℕ, ∀ x y : Fin N, y.1 = x.1 + (d + 1) → idx x < idx y := by
      intro d
      induction d with
      | zero => intro x y hxy; exact hstep_succ x y hxy.symm
      | succ d ih =>
          intro x y hxy
          have hmid_lt : x.1 + (d + 1) < N := by omega
          let m : Fin N := ⟨x.1 + (d + 1), hmid_lt⟩
          exact lt_trans (ih x m rfl) (hstep_succ m y (by dsimp [m]; omega))
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt (show a.1 < b.1 from hab)
    exact hnat d a b (by omega)
  refine ⟨idx, hmono, fun a => (hspec a).1, fun a j hj1 hj2 => ?_⟩
  exact lt_of_le_of_lt (hspec a).2.1 ((hspec a).2.2 j hj1 hj2)

/-! ### Stack-Bottom Lifting, `PureRun`, `Claim 12` Colors, and `γ`-Periodicity -/

private theorem canEpsAccept_append_of_isStable {Q α Γ : Type} (M : JSDPDA Q α Γ)
    {p : Q} {α₀ : List Γ} (hst : M.IsStable (p, α₀)) (hne : α₀ ≠ []) (δ : List Γ) :
    M.canEpsAccept p (α₀ ++ δ) ↔ M.canEpsAccept p α₀ := by
  cases α₀ with
  | nil => exact absurd rfl hne
  | cons X α' =>
      have he : M.stepEps p X = none := hst
      simp only [List.cons_append, JSDPDA.canEpsAccept, he]

private theorem canEpsAccept_append_of_epsClose_ne_nil {Q α Γ : Type} (M : JSDPDA Q α Γ) :
    ∀ {p q : Q} {α₀ β : List Γ},
      M.epsClose p α₀ = (q, β) → β ≠ [] → ∀ δ : List Γ,
      M.canEpsAccept p (α₀ ++ δ) ↔ M.canEpsAccept p α₀ := by
  intro p q α₀
  induction α₀ generalizing p with
  | nil =>
      intro β he hne _
      simp [JSDPDA.epsClose] at he
      exact absurd he.2 hne
  | cons X α' ih =>
      intro β he hne δ
      simp only [JSDPDA.epsClose] at he
      simp only [List.cons_append, JSDPDA.canEpsAccept]
      cases hs : M.stepEps p X with
      | none => simp
      | some r =>
          rw [hs] at he
          dsimp only
          exact or_congr_right (ih he hne δ)

private theorem runStable_lift_strong {Q α Γ : Type} (M : JSDPDA Q α Γ) :
    ∀ (u : List α) (p₀ : Q) (α₀ δ : List Γ),
      M.IsStable (p₀, α₀) → α₀ ≠ [] →
      (∀ r, 1 ≤ r → r ≤ u.length →
        ∃ c_r, M.runStable (p₀, α₀ ++ δ) (u.take r) = some c_r ∧ δ.length + 1 ≤ c_r.2.length) →
      ∃ p_u β_u, β_u ≠ [] ∧ M.IsStable (p_u, β_u) ∧
        M.runStable (p₀, α₀) u = some (p_u, β_u) ∧
        M.runStable (p₀, α₀ ++ δ) u = some (p_u, β_u ++ δ) := by
  intro u
  induction u with
  | nil =>
      intro p₀ α₀ δ hst hne _
      have he1 : M.epsClose p₀ α₀ = (p₀, α₀) := M.epsClose_of_isStable hst
      have he2 : M.epsClose p₀ (α₀ ++ δ) = (p₀, α₀ ++ δ) := M.epsClose_append_of_ne_nil he1 hne δ
      exact ⟨p₀, α₀, hne, hst, by simp [JSDPDA.runStable, he1], by simp [JSDPDA.runStable, he2]⟩
  | cons a u' ih =>
      intro p₀ α₀ δ hst hne hlen
      cases hα₀ : α₀ with
      | nil => exact absurd hα₀ hne
      | cons X α' =>
          subst hα₀
          have hst1 := hlen 1 (le_refl 1) (by simp)
          rcases hst1 with ⟨c₁, hc₁, hc₁len⟩
          have heps0 : M.epsClose p₀ (X :: α') = (p₀, X :: α') := M.epsClose_of_isStable hst
          have hepsδ : M.epsClose p₀ ((X :: α') ++ δ) = (p₀, (X :: α') ++ δ) :=
            M.epsClose_append_of_ne_nil heps0 (List.cons_ne_nil _ _) δ
          simp only [List.take_succ_cons, List.take_zero, JSDPDA.runStable] at hc₁
          have hstep_δ : M.stepStable (p₀, (X :: α') ++ δ) a =
              match M.stepRead p₀ X a with
              | none => none
              | some (q, γ) => some (M.epsClose q (γ ++ (α' ++ δ))) := by
            rw [JSDPDA.stepStable, hepsδ]
            dsimp only
            rw [List.cons_append]
            dsimp only
            cases M.stepRead p₀ X a <;> rfl
          rw [hstep_δ] at hc₁
          cases hread : M.stepRead p₀ X a with
          | none => rw [hread] at hc₁; cases hc₁
          | some p =>
              rcases p with ⟨q', γ⟩
              rw [hread] at hc₁
              dsimp only at hc₁
              simp only [Option.some.injEq] at hc₁
              rw [M.epsClose_of_isStable (M.epsClose_isStable q' (γ ++ (α' ++ δ)))] at hc₁
              cases heq1 : M.epsClose q' (γ ++ α') with
              | mk q₁ β₁ =>
                  have hβ1_ne : β₁ ≠ [] := by
                    intro hnil
                    rw [hnil] at heq1
                    have heqδ := M.epsClose_append_of_nil heq1 δ
                    rw [← List.append_assoc, heqδ] at hc₁
                    have hl := M.epsClose_length_le q₁ δ
                    rw [hc₁] at hl
                    omega
                  have heqδ' : M.epsClose q' (γ ++ (α' ++ δ)) = (q₁, β₁ ++ δ) := by
                    rw [← List.append_assoc]
                    exact M.epsClose_append_of_ne_nil heq1 hβ1_ne δ
                  have hst_q1 : M.IsStable (q₁, β₁) := by
                    rw [← heq1]; exact M.epsClose_isStable q' (γ ++ α')
                  have hstep_base : M.stepStable (p₀, X :: α') a = some (q₁, β₁) := by
                    rw [JSDPDA.stepStable, heps0]
                    simp [hread, heq1]
                  have hstep_lift : M.stepStable (p₀, (X :: α') ++ δ) a = some (q₁, β₁ ++ δ) := by
                    rw [hstep_δ, hread]
                    dsimp only
                    rw [heqδ']
                  have hlen' : ∀ r, 1 ≤ r → r ≤ u'.length →
                      ∃ c_r, M.runStable (q₁, β₁ ++ δ) (u'.take r) = some c_r ∧
                        δ.length + 1 ≤ c_r.2.length := by
                    intro r hr1 hr2
                    rcases hlen (r + 1) (by omega) (by simp; omega) with ⟨c_r, hc_r, hc_rlen⟩
                    simp only [List.take_succ_cons, JSDPDA.runStable, hstep_lift] at hc_r
                    exact ⟨c_r, hc_r, hc_rlen⟩
                  rcases ih q₁ β₁ δ hst_q1 hβ1_ne hlen' with ⟨p_u, β_u, hβu_ne, hstu, hru1, hru2⟩
                  refine ⟨p_u, β_u, hβu_ne, hstu, ?_, ?_⟩
                  · simp only [JSDPDA.runStable, hstep_base, hru1]
                  · simp only [JSDPDA.runStable, hstep_lift, hru2]

private theorem runStable_stack_lift_of_ne {Q α Γ : Type} (M : JSDPDA Q α Γ) :
    ∀ (u : List α) (p₀ : Q) (α₀ : List Γ) (p_u : Q) (β_u : List Γ),
      M.IsStable (p₀, α₀) → α₀ ≠ [] →
      M.runStable (p₀, α₀) u = some (p_u, β_u) →
      (∀ r, 1 ≤ r → r ≤ u.length →
        ∃ c_r, M.runStable (p₀, α₀) (u.take r) = some c_r ∧ c_r.2 ≠ []) →
      ∀ δ : List Γ, M.runStable (p₀, α₀ ++ δ) u = some (p_u, β_u ++ δ) := by
  intro u
  induction u with
  | nil =>
      intro p₀ α₀ p_u β_u hst hne hrun _ δ
      have he1 : M.epsClose p₀ α₀ = (p₀, α₀) := M.epsClose_of_isStable hst
      simp [JSDPDA.runStable, he1] at hrun
      rcases hrun with ⟨rfl, rfl⟩
      have he2 := M.epsClose_append_of_ne_nil he1 hne δ
      simp [JSDPDA.runStable, he2]
  | cons a u' ih =>
      intro p₀ α₀ p_u β_u hst hne hrun hlen δ
      have hst1 := hlen 1 (le_refl 1) (by simp)
      rcases hst1 with ⟨c₁, hc₁, hc₁ne⟩
      simp only [List.take_succ_cons, List.take_zero, JSDPDA.runStable] at hc₁
      cases hstep : M.stepStable (p₀, α₀) a with
      | none => rw [hstep] at hc₁; cases hc₁
      | some c₁' =>
          rw [hstep] at hc₁
          simp only [Option.some.injEq] at hc₁
          have hc1_st : M.IsStable c₁' := by
            simp only [JSDPDA.stepStable] at hstep
            cases he : M.epsClose p₀ α₀ with
            | mk r s =>
                rw [he] at hstep
                cases s with
                | nil => simp at hstep
                | cons X α' =>
                    dsimp only at hstep
                    cases hr : M.stepRead r X a with
                    | none => rw [hr] at hstep; cases hstep
                    | some p =>
                        rw [hr] at hstep; simp only [Option.some.injEq] at hstep
                        rw [← hstep]; exact M.epsClose_isStable p.1 _
          rw [M.epsClose_of_isStable hc1_st] at hc₁
          subst hc₁
          have hc1_ne : c₁'.2 ≠ [] := hc₁ne
          have hne_eps : (M.epsClose p₀ α₀).2 ≠ [] := by
            rw [M.epsClose_of_isStable hst]; exact hne
          have hstepδ : M.stepStable (p₀, α₀ ++ δ) a = some (c₁'.1, c₁'.2 ++ δ) :=
            M.stepStable_stack_lift hstep hne_eps hc1_ne δ
          rw [JSDPDA.runStable, hstep] at hrun
          rw [JSDPDA.runStable, hstepδ]
          refine ih c₁'.1 c₁'.2 p_u β_u hc1_st hc1_ne hrun (fun r hr1 hr2 => ?_) δ
          rcases hlen (r + 1) (by omega) (by simp; omega) with ⟨cr, hcr, hcr_ne⟩
          simp only [List.take_succ_cons, JSDPDA.runStable, hstep] at hcr
          exact ⟨cr, hcr, hcr_ne⟩

private theorem langFrom_lift_strong {Q α Γ : Type} (M : JSDPDA Q α Γ) :
    ∀ (u : List α) (p₀ : Q) (α₀ : List Γ),
      M.IsStable (p₀, α₀) → α₀ ≠ [] →
      (∀ r, 1 ≤ r → r ≤ u.length →
        ∃ c_r, M.runStable (p₀, α₀) (u.take r) = some c_r ∧ c_r.2 ≠ []) →
      ∀ δ : List Γ, u ∈ M.langFrom (p₀, α₀ ++ δ) ↔ u ∈ M.langFrom (p₀, α₀) := by
  intro u
  induction u with
  | nil =>
      intro p₀ α₀ hst hne _ δ
      rw [M.nil_mem_langFrom_iff, M.nil_mem_langFrom_iff]
      exact canEpsAccept_append_of_isStable M hst hne δ
  | cons a u' ih =>
      intro p₀ α₀ hst hne hlen δ
      cases hα₀ : α₀ with
      | nil => exact absurd hα₀ hne
      | cons X α' =>
          subst hα₀
          have he0 : M.epsClose p₀ (X :: α') = (p₀, X :: α') := M.epsClose_of_isStable hst
          have heδ : M.epsClose p₀ ((X :: α') ++ δ) = (p₀, (X :: α') ++ δ) :=
            M.epsClose_append_of_ne_nil he0 (List.cons_ne_nil _ _) δ
          have h1 := hlen 1 (le_refl 1) (by simp)
          rcases h1 with ⟨c₁, hc₁, hc₁ne⟩
          simp only [List.take_succ_cons, List.take_zero, JSDPDA.runStable] at hc₁
          cases hstep : M.stepStable (p₀, X :: α') a with
          | none => rw [hstep] at hc₁; cases hc₁
          | some c₁' =>
              have hstep_copy := hstep
              simp only [JSDPDA.stepStable, he0] at hstep
              cases hread : M.stepRead p₀ X a with
              | none => rw [hread] at hstep; cases hstep
              | some p =>
                  rcases p with ⟨q', γ⟩
                  rw [hread] at hstep
                  have hstep' : M.epsClose q' (γ ++ α') = c₁' := by
                    simpa using hstep
                  have hc₁' : c₁ = c₁' := by
                    rw [hstep_copy] at hc₁
                    simp only [Option.some.injEq] at hc₁
                    rw [← hstep', M.epsClose_of_isStable (M.epsClose_isStable q' (γ ++ α')), hstep'] at hc₁
                    exact hc₁.symm
                  have hβ_ne : (M.epsClose q' (γ ++ α')).2 ≠ [] := by
                    rw [hstep', ← hc₁']; exact hc₁ne
                  have hread_eq : M.stepRead p₀ X a = some (q', γ) := hread
                  rw [M.cons_mem_langFrom_of_eq (α := α' ++ δ) heδ hread_eq]
                  rw [M.cons_mem_langFrom_of_eq (α := α') he0 hread_eq]
                  cases u' with
                  | nil =>
                      rw [M.nil_mem_langFrom_iff, M.nil_mem_langFrom_iff]
                      rw [← List.append_assoc]
                      exact canEpsAccept_append_of_epsClose_ne_nil M rfl hβ_ne δ
                  | cons b u'' =>
                      have hne_u' : b :: u'' ≠ [] := List.cons_ne_nil b u''
                      cases heq1 : M.epsClose q' (γ ++ α') with
                      | mk q₁ β₁ =>
                          rw [heq1] at hβ_ne
                          dsimp only at hβ_ne ⊢
                          rw [← List.append_assoc]
                          rw [M.stable_lang_diff_eps (q', (γ ++ α') ++ δ) hne_u']
                          rw [M.stable_lang_diff_eps (q', γ ++ α') hne_u']
                          dsimp only
                          rw [M.epsClose_append_of_ne_nil heq1 hβ_ne δ, heq1]
                          have hst_q1 : M.IsStable (q₁, β₁) := by
                            rw [← heq1]; exact M.epsClose_isStable q' (γ ++ α')
                          refine ih q₁ β₁ hst_q1 hβ_ne (fun r hr1 hr2 => ?_) δ
                          rcases hlen (r + 1) (by omega) (by simp; omega) with ⟨cr, hcr, hcr_ne⟩
                          simp only [List.take_succ_cons, JSDPDA.runStable, hstep_copy, ← hstep', heq1] at hcr
                          exact ⟨cr, hcr, hcr_ne⟩

private theorem jsRun_split_prefix_or_stay {Q α Γ : Type} (M : JSDPDA Q α Γ) :
    ∀ {c₁ c_end : JSConfig Q Γ} {w : List α},
      M.JSRun c₁ w c_end →
      ∀ (p : Q) (β δ : List Γ), c₁ = (p, β ++ δ) →
        (∃ α_end : List Γ, c_end = (c_end.1, α_end ++ δ) ∧ M.JSRun (p, β) w (c_end.1, α_end)) ∨
        (∃ u v q_exit, w = u ++ v ∧ M.JSRun (p, β) u (q_exit, []) ∧ M.JSRun (q_exit, δ) v c_end) := by
  intro c₁ c_end w hrun
  induction hrun with
  | refl c =>
      intro p β δ hc
      subst hc
      exact Or.inl ⟨β, rfl, JSDPDA.JSRun.refl _⟩
  | @eps p₀ q₀ X rest w' c' hstep hrest ih =>
      intro p β δ hc
      cases β with
      | nil =>
          simp only [List.nil_append, Prod.mk.injEq] at hc
          rcases hc with ⟨rfl, rfl⟩
          exact Or.inr ⟨[], w', p₀, rfl, JSDPDA.JSRun.refl _, JSDPDA.JSRun.eps hstep hrest⟩
      | cons X' β' =>
          simp only [List.cons_append, Prod.mk.injEq, List.cons.injEq] at hc
          rcases hc with ⟨rfl, rfl, rfl⟩
          rcases ih q₀ β' δ rfl with ⟨α_end, hce, hr⟩ | ⟨u, v, q_exit, rfl, hru, hrv⟩
          · exact Or.inl ⟨α_end, hce, JSDPDA.JSRun.eps hstep hr⟩
          · exact Or.inr ⟨u, v, q_exit, rfl, JSDPDA.JSRun.eps hstep hru, hrv⟩
  | @read p₀ q₀ X a γ rest w' c' hstep hrest ih =>
      intro p β δ hc
      cases β with
      | nil =>
          simp only [List.nil_append, Prod.mk.injEq] at hc
          rcases hc with ⟨rfl, rfl⟩
          exact Or.inr ⟨[], a :: w', p₀, rfl, JSDPDA.JSRun.refl _,
            JSDPDA.JSRun.read hstep hrest⟩
      | cons X' β' =>
          simp only [List.cons_append, Prod.mk.injEq, List.cons.injEq] at hc
          rcases hc with ⟨rfl, rfl, rfl⟩
          rcases ih q₀ (γ ++ β') δ (by simp [List.append_assoc]) with
            ⟨α_end, hce, hr⟩ | ⟨u, v, q_exit, rfl, hru, hrv⟩
          · exact Or.inl ⟨α_end, hce, JSDPDA.JSRun.read hstep hr⟩
          · exact Or.inr ⟨a :: u, v, q_exit, rfl, JSDPDA.JSRun.read hstep hru, hrv⟩

private theorem langFrom_distinguish_exit {Q α Γ : Type} (M : JSDPDA Q α Γ)
    {p : Q} {β δ₁ δ₂ : List Γ} {w : List α}
    (hdiff : ¬ (w ∈ M.langFrom (p, β ++ δ₁) ↔ w ∈ M.langFrom (p, β ++ δ₂))) :
    ∃ u v q_exit, w = u ++ v ∧ M.JSRun (p, β) u (q_exit, []) ∧
      ¬ (v ∈ M.langFrom (q_exit, δ₁) ↔ v ∈ M.langFrom (q_exit, δ₂)) := by
  have helper : ∀ (d₁ d₂ : List Γ),
      w ∈ M.langFrom (p, β ++ d₁) → w ∉ M.langFrom (p, β ++ d₂) →
      ∃ u v q_exit, w = u ++ v ∧ M.JSRun (p, β) u (q_exit, []) ∧
        v ∈ M.langFrom (q_exit, d₁) ∧ v ∉ M.langFrom (q_exit, d₂) := by
    intro d₁ d₂ ⟨c_end, hr₁, ha₁⟩ hn₂
    rcases jsRun_split_prefix_or_stay M hr₁ p β d₁ rfl with
      ⟨α_end, _, hr_stay⟩ | ⟨u, v, q_exit, hw, hru, hrv⟩
    · exfalso
      exact hn₂ ⟨(c_end.1, α_end ++ d₂), M.jsRun_stack_lift hr_stay d₂, ha₁⟩
    · refine ⟨u, v, q_exit, hw, hru, ⟨c_end, hrv, ha₁⟩, fun ⟨c_end', hrv', ha'⟩ => ?_⟩
      apply hn₂
      rw [hw]
      exact ⟨c_end', M.jsRun_trans (M.jsRun_stack_lift hru d₂) hrv', ha'⟩
  by_cases h1 : w ∈ M.langFrom (p, β ++ δ₁)
  · have h2 : w ∉ M.langFrom (p, β ++ δ₂) := fun h => hdiff (iff_of_true h1 h)
    rcases helper δ₁ δ₂ h1 h2 with ⟨u, v, q_exit, hw, hru, hv1, hv2⟩
    exact ⟨u, v, q_exit, hw, hru, fun hiff => hv2 (hiff.mp hv1)⟩
  · have h2 : w ∈ M.langFrom (p, β ++ δ₂) := by
      by_contra hn; exact hdiff (iff_of_false h1 hn)
    rcases helper δ₂ δ₁ h2 h1 with ⟨u, v, q_exit, hw, hru, hv2, hv1⟩
    exact ⟨u, v, q_exit, hw, hru, fun hiff => hv1 (hiff.mpr hv2)⟩

private theorem jsRun_nil_to_nil_eq {Q α Γ : Type} (M : JSDPDA Q α Γ)
    {q_exit : Q} {u : List α} {c_end : JSConfig Q Γ}
    (h : M.JSRun (q_exit, []) u c_end) : u = [] ∧ c_end = (q_exit, []) := by
  cases h with
  | refl _ => exact ⟨rfl, rfl⟩

private theorem append_mem_langFrom_of_jsRun {Q α Γ : Type} (M : JSDPDA Q α Γ) :
    ∀ {c₁ c₂ : JSConfig Q Γ} {u v : List α},
      M.JSRun c₁ u c₂ → v ≠ [] →
      ((u ++ v) ∈ M.langFrom c₁ ↔ v ∈ M.langFrom c₂) := by
  intro c₁ c₂ u v hrun hv
  induction hrun with
  | refl _ => simp
  | @eps p q X stk w c' hstep hrest ih =>
      have hne : (w ++ v) ≠ [] := fun h => hv (by simp_all)
      have hs := M.stable_lang_diff_eps (p, X :: stk) hne
      have hs' := M.stable_lang_diff_eps (q, stk) hne
      have heps : M.epsClose p (X :: stk) = M.epsClose q stk := by
        simp [JSDPDA.epsClose, hstep]
      rw [hs, heps, ← hs']
      exact ih
  | @read p q X a γ stk w c' hstep hrest ih =>
      have hne : M.stepEps p X = none := by
        cases he : M.stepEps p X with
        | none => rfl
        | some r => have h0 := M.det_mutex p X a (by simp [he]); rw [h0] at hstep; cases hstep
      have heps : M.epsClose p (X :: stk) = (p, X :: stk) := by simp [JSDPDA.epsClose, hne]
      rw [List.cons_append, M.cons_mem_langFrom_of_eq heps hstep]
      exact ih

/-- Clean deterministic `JSRun` that never prematurely accepts on `[]` (whenever the
remaining consumed suffix `w` is empty at an `ε`-step, `¬ M.accept p`), guaranteeing
composability and exact exit equivalence `u ∈ M.langFrom c₁ ↔ [] ∈ M.langFrom c₂`. -/
inductive CleanJSRun {Q α Γ : Type} (M : JSDPDA Q α Γ) :
    JSConfig Q Γ → List α → JSConfig Q Γ → Prop where
  | refl (c : JSConfig Q Γ) : CleanJSRun M c [] c
  | eps {p q : Q} {X : Γ} {stk : List Γ} {w : List α} {c' : JSConfig Q Γ}
      (hna : w = [] → ¬ M.accept p) (h : M.stepEps p X = some q)
      (hrest : CleanJSRun M (q, stk) w c') : CleanJSRun M (p, X :: stk) w c'
  | read {p q : Q} {X : Γ} {a : α} {γ stk : List Γ} {w : List α} {c' : JSConfig Q Γ}
      (h : M.stepRead p X a = some (q, γ))
      (hrest : CleanJSRun M (q, γ ++ stk) w c') : CleanJSRun M (p, X :: stk) (a :: w) c'

private theorem cleanJSRun_to_jsRun {Q α Γ : Type} {M : JSDPDA Q α Γ}
    {c₁ c₂ : JSConfig Q Γ} {w : List α} (h : CleanJSRun M c₁ w c₂) :
    M.JSRun c₁ w c₂ := by
  induction h with
  | refl _ => exact JSDPDA.JSRun.refl _
  | eps _ h _ ih => exact JSDPDA.JSRun.eps h ih
  | read h _ ih => exact JSDPDA.JSRun.read h ih

private theorem cleanJSRun_trans {Q α Γ : Type} {M : JSDPDA Q α Γ}
    {c₁ c₂ c₃ : JSConfig Q Γ} {u v : List α}
    (h₁ : CleanJSRun M c₁ u c₂) (h₂ : CleanJSRun M c₂ v c₃) :
    CleanJSRun M c₁ (u ++ v) c₃ := by
  induction h₁ with
  | refl _ => simpa using h₂
  | eps hna h _ ih =>
      exact CleanJSRun.eps (fun hnil => hna (List.append_eq_nil_iff.mp hnil).1) h (ih h₂)
  | read h _ ih => exact CleanJSRun.read h (ih h₂)

private theorem cleanJSRun_stack_lift {Q α Γ : Type} {M : JSDPDA Q α Γ} :
    ∀ {c₁ c₂ : JSConfig Q Γ} {w : List α},
      CleanJSRun M c₁ w c₂ → ∀ (δ : List Γ),
      CleanJSRun M (c₁.1, c₁.2 ++ δ) w (c₂.1, c₂.2 ++ δ) := by
  intro c₁ c₂ w h δ
  induction h with
  | refl _ => exact CleanJSRun.refl _
  | eps hna hs _ ih => exact CleanJSRun.eps hna hs ih
  | read hs _ ih =>
      rw [List.append_assoc] at ih
      exact CleanJSRun.read hs ih

private theorem cleanJSRun_append_split {Q α Γ : Type} (M : JSDPDA Q α Γ) :
    ∀ {c₁ c₂ : JSConfig Q Γ} {w : List α},
      CleanJSRun M c₁ w c₂ →
      ∀ (p q : Q) (β δ : List Γ), δ ≠ [] → c₁ = (p, β ++ δ) → c₂ = (q, []) →
        ∃ u v r, w = u ++ v ∧ M.JSRun (p, β) u (r, []) ∧
          (v = [] → CleanJSRun M (p, β) u (r, [])) ∧
          CleanJSRun M (r, δ) v (q, []) := by
  intro c₁ c₂ w h
  induction h with
  | refl _ =>
      intro p q β δ hne hc1 hc2
      have hbad : β ++ δ = [] := by
        rw [hc1, Prod.mk.injEq] at hc2
        exact hc2.2
      exact absurd (List.append_eq_nil_iff.mp hbad).2 hne
  | @eps p₀ q₀ X stk w' c' hna hs hrest ih =>
      intro p q β δ hne hc1 hc2
      cases β with
      | nil =>
          simp only [List.nil_append, Prod.mk.injEq] at hc1
          rcases hc1 with ⟨rfl, rfl⟩
          subst hc2
          exact ⟨[], w', p₀, rfl, JSDPDA.JSRun.refl _, fun _ => CleanJSRun.refl _,
            CleanJSRun.eps hna hs hrest⟩
      | cons X' β' =>
          simp only [List.cons_append, Prod.mk.injEq, List.cons.injEq] at hc1
          rcases hc1 with ⟨rfl, rfl, rfl⟩
          rcases ih q₀ q β' δ hne rfl hc2 with ⟨u, v, r, rfl, hru_js, hru_clean, hrv⟩
          exact ⟨u, v, r, rfl, JSDPDA.JSRun.eps hs hru_js,
            fun hv0 => CleanJSRun.eps (fun h => hna (by simp [h, hv0])) hs (hru_clean hv0), hrv⟩
  | @read p₀ q₀ X a γ stk w' c' hs hrest ih =>
      intro p q β δ hne hc1 hc2
      cases β with
      | nil =>
          simp only [List.nil_append, Prod.mk.injEq] at hc1
          rcases hc1 with ⟨rfl, rfl⟩
          subst hc2
          exact ⟨[], a :: w', p₀, rfl, JSDPDA.JSRun.refl _, fun _ => CleanJSRun.refl _,
            CleanJSRun.read hs hrest⟩
      | cons X' β' =>
          simp only [List.cons_append, Prod.mk.injEq, List.cons.injEq] at hc1
          rcases hc1 with ⟨rfl, rfl, rfl⟩
          rcases ih q₀ q (γ ++ β') δ hne (by simp [List.append_assoc]) hc2 with
            ⟨u, v, r, rfl, hru_js, hru_clean, hrv⟩
          exact ⟨a :: u, v, r, rfl, JSDPDA.JSRun.read hs hru_js,
            fun hv0 => CleanJSRun.read hs (hru_clean hv0), hrv⟩

private theorem append_mem_langFrom_of_cleanJSRun {Q α Γ : Type} (M : JSDPDA Q α Γ) :
    ∀ {c₁ c₂ : JSConfig Q Γ} {u : List α},
      CleanJSRun M c₁ u c₂ →
      (u ∈ M.langFrom c₁ ↔ [] ∈ M.langFrom c₂) := by
  intro c₁ c₂ u h
  induction h with
  | refl _ => simp
  | @eps p q X stk w c' hna hs hrest ih =>
      constructor
      · rintro ⟨c_end, hr, ha⟩
        cases hr with
        | refl _ => exact absurd ha (hna rfl)
        | eps hs' hrest' =>
            rw [hs] at hs'; cases hs'
            exact ih.mp ⟨c_end, hrest', ha⟩
        | read hr' _ =>
            have hnone : ∀ a, M.stepRead p X a = none := fun a => M.det_mutex p X a (by simp [hs])
            rw [hnone] at hr'; cases hr'
      · intro hm
        rcases ih.mpr hm with ⟨c_end, hr, ha⟩
        exact ⟨c_end, JSDPDA.JSRun.eps hs hr, ha⟩
  | @read p q X a γ stk w c' hs hrest ih =>
      constructor
      · rintro ⟨c_end, hr, ha⟩
        cases hr with
        | eps he' _ =>
            have h0 := M.det_mutex p X a (by simp [he'])
            rw [h0] at hs; cases hs
        | read hs' hrest' =>
            rw [hs] at hs'; cases hs'
            exact ih.mp ⟨c_end, hrest', ha⟩
      · intro hm
        rcases ih.mpr hm with ⟨c_end, hr, ha⟩
        exact ⟨c_end, JSDPDA.JSRun.read hs hr, ha⟩

private theorem cleanJSRun_of_jsRun_not_mem {Q α Γ : Type} (M : JSDPDA Q α Γ) :
    ∀ {c₁ c₂ : JSConfig Q Γ} {u : List α},
      M.JSRun c₁ u c₂ → ∀ {d₂ : List Γ}, u ∉ M.langFrom (c₁.1, c₁.2 ++ d₂) →
      CleanJSRun M c₁ u c₂ := by
  intro c₁ c₂ u hrun
  induction hrun with
  | refl c => intro _ _; exact CleanJSRun.refl c
  | @eps p q X stk w c' hs hrest ih =>
      intro d₂ hnot
      have hna : w = [] → ¬ M.accept p := fun hw ha =>
        hnot (by rw [hw]; exact ⟨(p, (X :: stk) ++ d₂), JSDPDA.JSRun.refl _, ha⟩)
      have hnot' : w ∉ M.langFrom (q, stk ++ d₂) := fun ⟨c_end, hr, ha⟩ =>
        hnot ⟨c_end, JSDPDA.JSRun.eps hs hr, ha⟩
      exact CleanJSRun.eps hna hs (ih hnot')
  | @read p q X a γ stk w c' hs hrest ih =>
      intro d₂ hnot
      have hnot' : w ∉ M.langFrom (q, (γ ++ stk) ++ d₂) := by
        rintro ⟨c_end, hr, ha⟩
        rw [List.append_assoc] at hr
        exact hnot ⟨c_end, JSDPDA.JSRun.read hs hr, ha⟩
      exact CleanJSRun.read hs (ih hnot')

private theorem langFrom_distinguish_exit_clean {Q α Γ : Type} (M : JSDPDA Q α Γ)
    {p : Q} {β δ₁ δ₂ : List Γ} {z : List α}
    (hdiff : ¬ (z ∈ M.langFrom (p, β ++ δ₁) ↔ z ∈ M.langFrom (p, β ++ δ₂))) :
    ∃ u v q_exit, z = u ++ v ∧ M.JSRun (p, β) u (q_exit, []) ∧
      (v = [] → CleanJSRun M (p, β) u (q_exit, [])) ∧
      ¬ (v ∈ M.langFrom (q_exit, δ₁) ↔ v ∈ M.langFrom (q_exit, δ₂)) := by
  rcases langFrom_distinguish_exit M hdiff with ⟨u, v, q_exit, rfl, hru, hvdiff⟩
  refine ⟨u, v, q_exit, rfl, hru, fun hv0 => ?_, hvdiff⟩
  subst hv0
  simp only [List.append_nil] at hdiff
  by_cases h1 : u ∈ M.langFrom (p, β ++ δ₁)
  · have h2 : u ∉ M.langFrom (p, β ++ δ₂) := fun h2 => hdiff ⟨fun _ => h2, fun _ => h1⟩
    exact cleanJSRun_of_jsRun_not_mem M hru h2
  · exact cleanJSRun_of_jsRun_not_mem M hru h1

/-- Edge coloring witnessing `Claim 12`'s finite bound
`c ≤ (|Q||Γ|)^2 * 2^(4|Q|) * (2^|Q| * (|Q| + 1))^|Q|` (`0`-Real). -/
structure Claim12EdgeColor (Q Γ : Type) where
  -- Source `(state, top-symbol)` at the start of the edge.
  src : Q × Γ
  -- Destination `(state, top-symbol)` at the end of the edge.
  dst : Q × Γ
  -- Partial function tracking whether `ε`-closure pops the entire segment `β` to some state.
  e0 : Q → Option Q
  -- Boolean mask recording states from which `ε` is accepted inside/upon exiting `β`.
  aEps : Q → Bool
  -- Relation recording states reachable upon popping `β` cleanly with a nonempty input word.
  rNe : Q → Finset Q

instance instFintypeClaim12EdgeColor (Q Γ : Type) [Fintype Q] [Fintype Γ] [DecidableEq Q] :
    Fintype (Claim12EdgeColor Q Γ) :=
  Fintype.ofEquiv
    ((Q × Γ) × (Q × Γ) × (Q → Option Q) × (Q → Bool) × (Q → Finset Q))
    { toFun := fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2⟩
      invFun := fun c => (c.src, c.dst, c.e0, c.aEps, c.rNe)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Exact cardinality bound for `Claim12EdgeColor` matching Jančar–Šíma `Claim 12`:
`c ≤ (|Q||Γ|)^2 * 2^(4|Q|) * (2^|Q| * (|Q| + 1))^|Q|`. -/
theorem claim12_colorBound (Q Γ : Type) [Fintype Q] [Fintype Γ] [DecidableEq Q] :
    Fintype.card (Claim12EdgeColor Q Γ) ≤
      (Fintype.card Q * Fintype.card Γ) ^ 2 * 2 ^ (4 * Fintype.card Q) *
        (2 ^ Fintype.card Q * (Fintype.card Q + 1)) ^ Fintype.card Q := by
  let q := Fintype.card Q
  let g := Fintype.card Γ
  have hcard : Fintype.card (Claim12EdgeColor Q Γ) =
      (q * g) ^ 2 * 2 ^ q * ((2 ^ q) ^ q * (q + 1) ^ q) := by
    rw [Fintype.card_congr (show Claim12EdgeColor Q Γ ≃
      (Q × Γ) × (Q × Γ) × (Q → Option Q) × (Q → Bool) × (Q → Finset Q) from
      { toFun := fun c => (c.src, c.dst, c.e0, c.aEps, c.rNe)
        invFun := fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl })]
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_option, Fintype.card_bool,
      Fintype.card_finset]
    change q * g * (q * g * ((q + 1) ^ q * (2 ^ q * (2 ^ q) ^ q))) = _
    ring
  rw [hcard]
  have hp1 : 2 ^ q ≤ 2 ^ (4 * q) := Nat.pow_le_pow_right (by omega) (by omega)
  have hp2 : (2 ^ q) ^ q * (q + 1) ^ q = (2 ^ q * (q + 1)) ^ q := by
    rw [Nat.mul_pow]
  rw [hp2]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hp1)

/-!
### 3c. Segment Algebra, Idempotent Stabilization, `Theorem 1`, `Lemma 5`, and `Corollary 3`
-/

/-- Rich edge color used in `Theorem 1` (`Claim12EdgeColor` fields plus `accInside` and `rCleanNe`
for clean empty-trailing exits), giving a finite coloring for `ramseyClique`. -/
structure Thm1EdgeColor (Q Γ : Type) where
  -- Source `(state, top-symbol)` at the left endpoint.
  src : Q × Γ
  -- Destination `(state, top-symbol)` at the right endpoint.
  dst : Q × Γ
  -- Partial map tracking whether `ε`-closure pops the entire segment `β`.
  e0 : Q → Option Q
  -- Flag tracking whether an accepting state is visited inside `β` on `[]` before popping `β`.
  accInside : Q → Bool
  -- States reachable by popping `β` with a nonempty input word.
  rNe : Q → Finset Q
  -- States reachable by a clean run (`CleanJSRun`) popping `β` with a nonempty input word.
  rCleanNe : Q → Finset Q

instance instFintypeThm1EdgeColor (Q Γ : Type) [Fintype Q] [Fintype Γ] [DecidableEq Q] :
    Fintype (Thm1EdgeColor Q Γ) :=
  Fintype.ofEquiv
    ((Q × Γ) × (Q × Γ) × (Q → Option Q) × (Q → Bool) × (Q → Finset Q) × (Q → Finset Q))
    { toFun := fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2⟩
      invFun := fun c => (c.src, c.dst, c.e0, c.accInside, c.rNe, c.rCleanNe)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private noncomputable def edgeE0 {Q α Γ : Type} (M : JSDPDA Q α Γ) (β : List Γ) (p : Q) : Option Q :=
  let c := M.epsClose p β
  if c.2 = [] then some c.1 else none

private noncomputable def edgeAccInside {Q α Γ : Type} (M : JSDPDA Q α Γ) (β : List Γ) (p : Q) : Bool :=
  propBool (∃ q_acc α_acc, M.JSRun (p, β) [] (q_acc, α_acc) ∧ M.accept q_acc ∧ α_acc ≠ [])

private noncomputable def edgeColorOf {Q α Γ : Type} [Fintype Q] (M : JSDPDA Q α Γ)
    (src dst : Q × Γ) (β : List Γ) : Thm1EdgeColor Q Γ :=
  letI := Classical.propDecidable
  { src := src
    dst := dst
    e0 := edgeE0 M β
    accInside := edgeAccInside M β
    rNe := fun p => Finset.univ.filter (fun q => ∃ w : List α, w ≠ [] ∧ M.JSRun (p, β) w (q, []))
    rCleanNe := fun p => Finset.univ.filter
      (fun q => ∃ w : List α, w ≠ [] ∧ CleanJSRun M (p, β) w (q, [])) }

private theorem edgeE0_some_iff {Q α Γ : Type} (M : JSDPDA Q α Γ) {β : List Γ} {p q : Q} :
    edgeE0 M β p = some q ↔ M.epsClose p β = (q, []) := by
  by_cases h : (M.epsClose p β).2 = []
  · simp only [edgeE0, h, ↓reduceIte, Option.some.injEq]
    exact ⟨fun hq => Prod.ext hq h, fun heq => congrArg Prod.fst heq⟩
  · simp only [edgeE0, h, ↓reduceIte]
    constructor
    · intro hq; cases hq
    · intro heq; exact absurd (congrArg Prod.snd heq) h

private theorem edgeE0_none_iff {Q α Γ : Type} (M : JSDPDA Q α Γ) {β : List Γ} {p : Q} :
    edgeE0 M β p = none ↔ (M.epsClose p β).2 ≠ [] := by
  by_cases h : (M.epsClose p β).2 = [] <;> simp [edgeE0, h]

private theorem edgeAccInside_true_iff {Q α Γ : Type} (M : JSDPDA Q α Γ) {β : List Γ} {p : Q} :
    edgeAccInside M β p = true ↔
      ∃ q_acc α_acc, M.JSRun (p, β) [] (q_acc, α_acc) ∧ M.accept q_acc ∧ α_acc ≠ [] :=
  propBool_eq_true _

private theorem nil_mem_of_edgeAccInside {Q α Γ : Type} (M : JSDPDA Q α Γ) {β δ : List Γ} {p : Q}
    (h : edgeAccInside M β p = true) : [] ∈ M.langFrom (p, β ++ δ) := by
  rcases (edgeAccInside_true_iff M).mp h with ⟨q_acc, α_acc, hrun, ha, _⟩
  exact ⟨(q_acc, α_acc ++ δ), M.jsRun_stack_lift hrun δ, ha⟩

private theorem nil_mem_iff_of_not_accInside_e0 {Q α Γ : Type} (M : JSDPDA Q α Γ)
    {β : List Γ} {p q : Q} (hno : edgeAccInside M β p = false)
    (he0 : edgeE0 M β p = some q) (δ : List Γ) :
    [] ∈ M.langFrom (p, β ++ δ) ↔ [] ∈ M.langFrom (q, δ) := by
  have heps : M.epsClose p β = (q, []) := (edgeE0_some_iff M).mp he0
  have hrun_exit : M.JSRun (p, β) [] (q, []) := by
    rw [← heps]; exact M.jsRun_epsClose p β
  constructor
  · rintro ⟨c_end, hr, ha⟩
    rcases jsRun_split_prefix_or_stay M hr p β δ rfl with
      ⟨α_end, hce, hstay⟩ | ⟨u, v, q_exit, hw, hru, hrv⟩
    · by_cases hne : α_end = []
      · subst hne
        rw [List.nil_append] at hce
        have heq_eps := M.epsClose_eq_of_jsRun_nil hstay
        rw [heps] at heq_eps
        have hq_nil : M.epsClose c_end.1 ([] : List Γ) = (c_end.1, ([] : List Γ)) := by
          simp [JSDPDA.epsClose]
        rw [hq_nil] at heq_eps
        cases heq_eps
        exact ⟨c_end, by rw [hce]; exact JSDPDA.JSRun.refl _, ha⟩
      · exfalso
        have htrue : edgeAccInside M β p = true :=
          (edgeAccInside_true_iff M).mpr ⟨c_end.1, α_end, hstay, ha, hne⟩
        rw [hno] at htrue; cases htrue
    · have hu : u = [] ∧ v = [] := List.append_eq_nil_iff.mp hw.symm
      rcases hu with ⟨rfl, rfl⟩
      have heq_eps := M.epsClose_eq_of_jsRun_nil hru
      rw [heps] at heq_eps
      have hq_nil : M.epsClose q_exit ([] : List Γ) = (q_exit, ([] : List Γ)) := by
        simp [JSDPDA.epsClose]
      rw [hq_nil] at heq_eps
      cases heq_eps
      exact ⟨c_end, hrv, ha⟩
  · rintro ⟨c_end, hrv, ha⟩
    exact ⟨c_end, M.jsRun_trans (M.jsRun_stack_lift hrun_exit δ) hrv, ha⟩

private theorem nil_mem_iff_of_e0_none {Q α Γ : Type} (M : JSDPDA Q α Γ)
    {β : List Γ} {p : Q} (hnone : edgeE0 M β p = none) (δ : List Γ) :
    [] ∈ M.langFrom (p, β ++ δ) ↔ [] ∈ M.langFrom (p, β) := by
  have hne : (M.epsClose p β).2 ≠ [] := (edgeE0_none_iff M).mp hnone
  rw [M.nil_mem_langFrom_iff, M.nil_mem_langFrom_iff]
  exact canEpsAccept_append_of_epsClose_ne_nil M rfl hne δ

private def optComp {Q : Type} (g h : Q → Option Q) (q : Q) : Option Q :=
  (g q).bind h

private def optPow {Q : Type} (f : Q → Option Q) : ℕ → Q → Option Q
  | 0, q => some q
  | n + 1, q => optComp f (optPow f n) q

private theorem optPow_add {Q : Type} (f : Q → Option Q) (a b : ℕ) (x : Q) :
    optPow f (a + b) x = (optPow f a x).bind (optPow f b) := by
  induction a generalizing x with
  | zero => simp [optPow]
  | succ a ih =>
      rw [Nat.succ_add]
      simp only [optPow, optComp]
      cases h : f x with
      | none => simp
      | some y => simpa using ih y

private theorem optPow_comm {Q : Type} (f : Q → Option Q) (a b : ℕ) (x : Q) :
    (optPow f a x).bind (optPow f b) = (optPow f b x).bind (optPow f a) := by
  rw [← optPow_add, Nat.add_comm, optPow_add]

private theorem optFun_pow_fact_idemp {Q : Type} [Fintype Q] (f : Q → Option Q)
    {x y : Q} (hy : optPow f (Fintype.card Q) x = some y) :
    optPow f (Nat.factorial (Fintype.card Q)) y = some y := by
  have hsome : ∀ k ≤ Fintype.card Q, ∃ z, optPow f k x = some z := by
    intro k hk
    have hsplit : Fintype.card Q = k + (Fintype.card Q - k) := by omega
    have hxy := hy
    rw [hsplit, optPow_add] at hxy
    cases hk_eq : optPow f k x with
    | none => rw [hk_eq] at hxy; cases hxy
    | some z => exact ⟨z, rfl⟩
  let g : Fin (Fintype.card Q + 1) → Q := fun k => (optPow f k.1 x).getD y
  have hg_spec : ∀ k : Fin (Fintype.card Q + 1), optPow f k.1 x = some (g k) := by
    intro k
    rcases hsome k.1 (Nat.lt_succ_iff.mp k.2) with ⟨z, hz⟩
    simp [g, hz]
  have hpidge : ∃ a b : Fin (Fintype.card Q + 1), a ≠ b ∧ g a = g b := by
    by_contra hinj
    push Not at hinj
    have hle := Fintype.card_le_of_injective g (fun a b h => by
      by_contra hne; exact hinj a b hne h)
    simp only [Fintype.card_fin] at hle
    omega
  rcases hpidge with ⟨a, b, hne, hab⟩
  wlog hlt : a < b generalizing a b
  · exact this b a hne.symm hab.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
  let c := b.1 - a.1
  have hc1 : 1 ≤ c := by omega
  have hcq : c ≤ Fintype.card Q := by omega
  have hfix_c : optPow f c (g a) = some (g a) := by
    have h1 := hg_spec b
    have hba : b.1 = a.1 + c := by omega
    rw [hba, optPow_add, hg_spec a] at h1
    simpa [hab] using h1
  have hmul_c : ∀ m : ℕ, optPow f (m * c) (g a) = some (g a) := by
    intro m
    induction m with
    | zero => simp [optPow]
    | succ m ih =>
        rw [Nat.succ_mul, optPow_add, ih]
        simpa using hfix_c
  rcases Nat.dvd_factorial hc1 hcq with ⟨m, hm⟩
  have hfix_K : optPow f (Nat.factorial (Fintype.card Q)) (g a) = some (g a) := by
    rw [hm, Nat.mul_comm]
    exact hmul_c m
  have hrem : Fintype.card Q = a.1 + (Fintype.card Q - a.1) := by omega
  have hrem_y : optPow f (Fintype.card Q - a.1) (g a) = some y := by
    have h2 := hy
    rw [hrem, optPow_add, hg_spec a] at h2
    exact h2
  have hcomm := optPow_comm f (Fintype.card Q - a.1) (Nat.factorial (Fintype.card Q)) (g a)
  rw [hrem_y, hfix_K] at hcomm
  simpa [hrem_y] using hcomm

private theorem optPow_edgeE0_eq {Q α Γ : Type} (M : JSDPDA Q α Γ) (β : List Γ) :
    ∀ (k : ℕ) (p q : Q), optPow (edgeE0 M β) k p = some q →
      M.epsClose p (repeatList k β) = (q, []) := by
  intro k
  induction k with
  | zero =>
      intro p q h
      simp [optPow, repeatList, JSDPDA.epsClose] at h ⊢
      exact h
  | succ k ih =>
      intro p q h
      simp only [optPow, optComp] at h
      cases h0 : edgeE0 M β p with
      | none => rw [h0] at h; cases h
      | some p₁ =>
          rw [h0] at h
          have he1 : M.epsClose p β = (p₁, []) := (edgeE0_some_iff M).mp h0
          have hek : M.epsClose p₁ (repeatList k β) = (q, []) := ih p₁ q h
          change M.epsClose p (β ++ repeatList k β) = (q, [])
          rw [M.epsClose_append_of_nil he1 (repeatList k β), hek]

private theorem optPow_edgeE0_none {Q α Γ : Type} (M : JSDPDA Q α Γ) (β : List Γ) :
    ∀ (k : ℕ) (p : Q), optPow (edgeE0 M β) k p = none →
      (M.epsClose p (repeatList k β)).2 ≠ [] := by
  intro k
  induction k with
  | zero => intro p h; simp [optPow] at h
  | succ k ih =>
      intro p h
      simp only [optPow, optComp] at h
      cases h0 : edgeE0 M β p with
      | none =>
          have hne := (edgeE0_none_iff M).mp h0
          change (M.epsClose p (β ++ repeatList k β)).2 ≠ []
          rw [M.epsClose_append_of_ne_nil (p := p) (q := (M.epsClose p β).1)
            (α := β) (β := (M.epsClose p β).2) rfl hne (repeatList k β)]
          simp [hne]
      | some p₁ =>
          rw [h0] at h
          have he1 : M.epsClose p β = (p₁, []) := (edgeE0_some_iff M).mp h0
          change (M.epsClose p (β ++ repeatList k β)).2 ≠ []
          rw [M.epsClose_append_of_nil he1 (repeatList k β)]
          exact ih p₁ h

private theorem edgeE0_repeatList_eq_optPow {Q α Γ : Type} (M : JSDPDA Q α Γ) (β : List Γ)
    (k : ℕ) (p : Q) :
    edgeE0 M (repeatList k β) p = optPow (edgeE0 M β) k p := by
  cases h : optPow (edgeE0 M β) k p with
  | some q => exact (edgeE0_some_iff M).mpr (optPow_edgeE0_eq M β k p q h)
  | none => exact (edgeE0_none_iff M).mpr (optPow_edgeE0_none M β k p h)

private theorem repeatList_length {α : Type} (n : ℕ) (x : List α) :
    (repeatList n x).length = n * x.length := by
  induction n with
  | zero => simp [repeatList]
  | succ n ih => simp [repeatList, ih, Nat.succ_mul, Nat.add_comm]

private theorem repeatList_getElem_mod {α : Type} (y : List α) (hy : 0 < y.length) :
    ∀ (N i : ℕ) (hi : i < (repeatList N y).length),
      (repeatList N y)[i] = y[i % y.length]'(Nat.mod_lt i hy) := by
  intro N
  induction N with
  | zero => intro i hi; simp [repeatList] at hi
  | succ N ih =>
      intro i hi
      simp only [repeatList] at hi ⊢
      by_cases hilt : i < y.length
      · rw [List.getElem_append_left hilt]
        congr 1; exact (Nat.mod_eq_of_lt hilt).symm
      · have hge : y.length ≤ i := not_lt.mp hilt
        rw [List.getElem_append_right hge]
        have hi' : i - y.length < (repeatList N y).length := by
          simp only [List.length_append] at hi; omega
        rw [ih (i - y.length) hi']
        congr 1
        have : i = y.length + (i - y.length) := by omega
        conv_rhs => rw [this, Nat.add_mod_left]

private theorem langFrom_block_eventually_const {Q α Γ : Type} (M : JSDPDA Q α Γ)
    {B δ₀ : List Γ} (_hB : B ≠ []) (Q_lim : ℕ)
    (hQ_lim : ∀ p q, optPow (edgeE0 M B) Q_lim p = some q → edgeE0 M B q = some q) :
    ∀ (z : List α) (p : Q) (pref : List Γ), ∃ D : ℕ, ∀ d ≥ D,
      (z ∈ M.langFrom (p, pref ++ repeatList d B ++ δ₀) ↔
        z ∈ M.langFrom (p, pref ++ repeatList D B ++ δ₀)) := by
  intro z
  induction z with
  | nil =>
      intro p pref
      cases hpref : M.epsClose p pref with
      | mk p' α' =>
          by_cases hα' : α' ≠ []
          · refine ⟨0, fun d _ => ?_⟩
            rw [M.nil_mem_langFrom_iff, M.nil_mem_langFrom_iff]
            have h1 := canEpsAccept_append_of_epsClose_ne_nil M hpref hα' (repeatList d B ++ δ₀)
            have h2 := canEpsAccept_append_of_epsClose_ne_nil M hpref hα' (repeatList 0 B ++ δ₀)
            simp only [List.append_assoc] at h1 h2 ⊢
            rw [h1, h2]
          · push Not at hα'
            subst hα'
            by_cases hacc_pref : edgeAccInside M pref p = true
            · refine ⟨0, fun d _ => ?_⟩
              simp only [List.append_assoc]
              have h1 := nil_mem_of_edgeAccInside M (δ := repeatList d B ++ δ₀) hacc_pref
              have h2 := nil_mem_of_edgeAccInside M (δ := repeatList 0 B ++ δ₀) hacc_pref
              exact ⟨fun _ => h2, fun _ => h1⟩
            · have hacc_f : edgeAccInside M pref p = false := Bool.eq_false_iff.mpr hacc_pref
              have he0_p : edgeE0 M pref p = some p' := (edgeE0_some_iff M).mpr hpref
              have hred : ∀ d : ℕ, [] ∈ M.langFrom (p, pref ++ repeatList d B ++ δ₀) ↔
                  [] ∈ M.langFrom (p', repeatList d B ++ δ₀) := fun d => by
                rw [List.append_assoc]
                exact nil_mem_iff_of_not_accInside_e0 M hacc_f he0_p _
              cases hlim : optPow (edgeE0 M B) Q_lim p' with
              | none =>
                  refine ⟨Q_lim, fun d hd => ?_⟩
                  rw [hred d, hred Q_lim]
                  have hnone_Q : edgeE0 M (repeatList Q_lim B) p' = none := by
                    rw [edgeE0_repeatList_eq_optPow]; exact hlim
                  have hd_eq : d = Q_lim + (d - Q_lim) := by omega
                  have hleft : [] ∈ M.langFrom (p', repeatList d B ++ δ₀) ↔
                      [] ∈ M.langFrom (p', repeatList Q_lim B) := by
                    rw [hd_eq, repeatList_add, List.append_assoc]
                    exact nil_mem_iff_of_e0_none M hnone_Q _
                  have hright : [] ∈ M.langFrom (p', repeatList Q_lim B ++ δ₀) ↔
                      [] ∈ M.langFrom (p', repeatList Q_lim B) :=
                    nil_mem_iff_of_e0_none M hnone_Q δ₀
                  rw [hleft, hright]
              | some q_cyc =>
                  have hcyc := hQ_lim p' q_cyc hlim
                  have he0_Q : edgeE0 M (repeatList Q_lim B) p' = some q_cyc := by
                    rw [edgeE0_repeatList_eq_optPow]; exact hlim
                  by_cases hacc_Q : edgeAccInside M (repeatList Q_lim B) p' = true
                  · refine ⟨Q_lim, fun d hd => ?_⟩
                    rw [hred d, hred Q_lim]
                    have hd_eq : d = Q_lim + (d - Q_lim) := by omega
                    have h1 : [] ∈ M.langFrom (p', repeatList d B ++ δ₀) := by
                      rw [hd_eq, repeatList_add, List.append_assoc]
                      exact nil_mem_of_edgeAccInside M hacc_Q
                    have h2 : [] ∈ M.langFrom (p', repeatList Q_lim B ++ δ₀) :=
                      nil_mem_of_edgeAccInside M hacc_Q
                    exact ⟨fun _ => h2, fun _ => h1⟩
                  · have hacc_Qf : edgeAccInside M (repeatList Q_lim B) p' = false :=
                      Bool.eq_false_iff.mpr hacc_Q
                    have hredQ : ∀ m : ℕ,
                        [] ∈ M.langFrom (p', repeatList (Q_lim + m) B ++ δ₀) ↔
                          [] ∈ M.langFrom (q_cyc, repeatList m B ++ δ₀) := fun m => by
                      rw [repeatList_add, List.append_assoc]
                      exact nil_mem_iff_of_not_accInside_e0 M hacc_Qf he0_Q _
                    by_cases hacc_B : edgeAccInside M B q_cyc = true
                    · refine ⟨Q_lim + 1, fun d hd => ?_⟩
                      rw [hred d, hred (Q_lim + 1)]
                      have hd1 : d = Q_lim + (d - Q_lim) := by omega
                      have hm1 : d - Q_lim = 1 + (d - Q_lim - 1) := by omega
                      rw [hd1, hredQ (d - Q_lim), hm1, repeatList_add, List.append_assoc]
                      have h1 : [] ∈ M.langFrom (q_cyc, repeatList 1 B ++
                          (repeatList (d - Q_lim - 1) B ++ δ₀)) := by
                        simpa [repeatList] using nil_mem_of_edgeAccInside M hacc_B
                      have h2 : [] ∈ M.langFrom (q_cyc, repeatList 1 B ++ δ₀) := by
                        simpa [repeatList] using nil_mem_of_edgeAccInside M hacc_B
                      have hred1 := hredQ 1
                      exact ⟨fun _ => hred1.mpr h2, fun _ => h1⟩
                    · have hacc_Bf : edgeAccInside M B q_cyc = false :=
                        Bool.eq_false_iff.mpr hacc_B
                      have hstep_cyc : ∀ m : ℕ,
                          [] ∈ M.langFrom (q_cyc, repeatList m B ++ δ₀) ↔
                            [] ∈ M.langFrom (q_cyc, δ₀) := by
                        intro m
                        induction m with
                        | zero => simp [repeatList]
                        | succ m ihm =>
                            have hm_eq : repeatList (m + 1) B = B ++ repeatList m B := by
                              rw [Nat.add_comm m 1, repeatList_add]; simp [repeatList]
                            rw [hm_eq, List.append_assoc,
                              nil_mem_iff_of_not_accInside_e0 M hacc_Bf hcyc, ihm]
                      refine ⟨Q_lim, fun d hd => ?_⟩
                      have hd1 : d = Q_lim + (d - Q_lim) := by omega
                      rw [hred d, hred Q_lim, hd1, hredQ (d - Q_lim), hstep_cyc]
                      have hq0 := hredQ 0
                      simp only [repeatList, List.nil_append, Nat.add_zero] at hq0
                      exact hq0.symm
  | cons a z' ih =>
      intro p pref
      cases hpref : M.epsClose p pref with
      | mk p' α' =>
          by_cases hα' : α' ≠ []
          · cases hα'_eq : α' with
            | nil => exact absurd hα'_eq hα'
            | cons X α'' =>
                have heps_full : ∀ d : ℕ,
                    M.epsClose p (pref ++ repeatList d B ++ δ₀) =
                      (p', X :: (α'' ++ repeatList d B ++ δ₀)) := fun d => by
                  rw [List.append_assoc]
                  have := M.epsClose_append_of_ne_nil hpref hα' (repeatList d B ++ δ₀)
                  rw [this, hα'_eq]; simp [List.append_assoc]
                cases hread : M.stepRead p' X a with
                | none =>
                    refine ⟨0, fun d _ => ?_⟩
                    have hfalse : ∀ d', ¬ (a :: z' ∈ M.langFrom (p, pref ++ repeatList d' B ++ δ₀)) :=
                      fun d' hmem => by
                        rw [M.cons_mem_langFrom_iff] at hmem
                        rw [heps_full d'] at hmem
                        simp [hread] at hmem
                    exact ⟨fun h => absurd h (hfalse d), fun h => absurd h (hfalse 0)⟩
                | some qγ =>
                    rcases qγ with ⟨q'', γ⟩
                    rcases ih q'' (γ ++ α'') with ⟨D_sub, hD_sub⟩
                    refine ⟨D_sub, fun d hd => ?_⟩
                    have hstep : ∀ d', (a :: z' ∈ M.langFrom (p, pref ++ repeatList d' B ++ δ₀)) ↔
                        (z' ∈ M.langFrom (q'', (γ ++ α'') ++ repeatList d' B ++ δ₀)) := fun d' => by
                      have hc := M.cons_mem_langFrom_of_eq (out := (q'', γ))
                        (by simpa [List.append_assoc] using heps_full d') hread (w := z')
                      simpa [List.append_assoc] using hc
                    rw [hstep d, hstep D_sub]
                    exact hD_sub d hd
          · push Not at hα'
            subst hα'
            have hred : ∀ d : ℕ,
                a :: z' ∈ M.langFrom (p, pref ++ repeatList d B ++ δ₀) ↔
                  a :: z' ∈ M.langFrom (p', repeatList d B ++ δ₀) := fun d => by
              rw [List.append_assoc, M.stable_lang_diff_eps (p, pref ++ (repeatList d B ++ δ₀))
                (List.cons_ne_nil a z'), M.epsClose_append_of_nil hpref,
                ← M.stable_lang_diff_eps (p', repeatList d B ++ δ₀) (List.cons_ne_nil a z')]
            cases hlim : optPow (edgeE0 M B) Q_lim p' with
            | none =>
                have hne_Q : (M.epsClose p' (repeatList Q_lim B)).2 ≠ [] :=
                  optPow_edgeE0_none M B Q_lim p' hlim
                cases heQ : M.epsClose p' (repeatList Q_lim B) with
                | mk p_e α_e =>
                    rw [heQ] at hne_Q
                    cases hαe : α_e with
                    | nil => exact absurd hαe hne_Q
                    | cons X α_e' =>
                        have heps_Q : ∀ m : ℕ,
                            M.epsClose p' (repeatList (Q_lim + m) B ++ δ₀) =
                              (p_e, X :: (α_e' ++ repeatList m B ++ δ₀)) := fun m => by
                          rw [repeatList_add, List.append_assoc]
                          have := M.epsClose_append_of_ne_nil heQ hne_Q (repeatList m B ++ δ₀)
                          rw [this, hαe]; simp [List.append_assoc]
                        cases hread : M.stepRead p_e X a with
                        | none =>
                            refine ⟨Q_lim, fun d hd => ?_⟩
                            rw [hred d, hred Q_lim]
                            have hfalse : ∀ m, ¬ (a :: z' ∈ M.langFrom
                                (p', repeatList (Q_lim + m) B ++ δ₀)) := fun m hmem => by
                              rw [M.cons_mem_langFrom_iff] at hmem
                              rw [heps_Q m] at hmem
                              simp [hread] at hmem
                            have hd1 : d = Q_lim + (d - Q_lim) := by omega
                            exact ⟨fun h => absurd (hd1 ▸ h) (hfalse (d - Q_lim)),
                              fun h => absurd h (hfalse 0)⟩
                        | some qγ =>
                            rcases qγ with ⟨q'', γ⟩
                            rcases ih q'' (γ ++ α_e') with ⟨D_sub, hD_sub⟩
                            refine ⟨Q_lim + D_sub, fun d hd => ?_⟩
                            rw [hred d, hred (Q_lim + D_sub)]
                            have hstep : ∀ m,
                                (a :: z' ∈ M.langFrom (p', repeatList (Q_lim + m) B ++ δ₀)) ↔
                                  (z' ∈ M.langFrom (q'', (γ ++ α_e') ++ repeatList m B ++ δ₀)) :=
                              fun m => by
                                have hc := M.cons_mem_langFrom_of_eq (out := (q'', γ)) (heps_Q m) hread (w := z')
                                simpa [List.append_assoc] using hc
                            have hd1 : d = Q_lim + (d - Q_lim) := by omega
                            rw [hd1, hstep (d - Q_lim), hstep D_sub]
                            exact hD_sub (d - Q_lim) (by omega)
            | some q_cyc =>
                have hcyc := hQ_lim p' q_cyc hlim
                have heQ : M.epsClose p' (repeatList Q_lim B) = (q_cyc, []) :=
                  optPow_edgeE0_eq M B Q_lim p' q_cyc hlim
                have he_cyc : M.epsClose q_cyc B = (q_cyc, []) := (edgeE0_some_iff M).mp hcyc
                have hpop_m : ∀ m : ℕ, M.epsClose q_cyc (repeatList m B ++ δ₀) =
                    M.epsClose q_cyc δ₀ := by
                  intro m
                  induction m with
                  | zero => simp [repeatList]
                  | succ m ihm =>
                      have hm_eq : repeatList (m + 1) B = B ++ repeatList m B := by
                        rw [Nat.add_comm m 1, repeatList_add]; simp [repeatList]
                      rw [hm_eq, List.append_assoc, M.epsClose_append_of_nil he_cyc, ihm]
                refine ⟨Q_lim, fun d hd => ?_⟩
                rw [hred d, hred Q_lim]
                have hd1 : d = Q_lim + (d - Q_lim) := by omega
                have hleft : a :: z' ∈ M.langFrom (p', repeatList d B ++ δ₀) ↔
                    a :: z' ∈ M.langFrom (M.epsClose q_cyc δ₀) := by
                  rw [hd1, repeatList_add, List.append_assoc,
                    M.stable_lang_diff_eps (p', repeatList Q_lim B ++ (repeatList (d - Q_lim) B ++ δ₀))
                      (List.cons_ne_nil a z'),
                    M.epsClose_append_of_nil heQ, hpop_m (d - Q_lim)]
                have hright : a :: z' ∈ M.langFrom (p', repeatList Q_lim B ++ δ₀) ↔
                    a :: z' ∈ M.langFrom (M.epsClose q_cyc δ₀) := by
                  rw [M.stable_lang_diff_eps (p', repeatList Q_lim B ++ δ₀) (List.cons_ne_nil a z'),
                    M.epsClose_append_of_nil heQ]
                rw [hleft, hright]

private theorem repeatList_eq_prefix_rot_tail {α : Type} (y : List α) (hy : 0 < y.length)
    {k₁ k₂ P M_big : ℕ} (hP : P * y.length = k₂ - k₁) (hk₁₂ : k₁ < k₂) (hM : k₂ ≤ M_big * y.length) :
    let pref := (repeatList M_big y).take k₁
    let rot := ((repeatList M_big y).drop k₁).take (P * y.length)
    ∀ d t : ℕ, k₁ ≤ t * y.length →
      repeatList (t + d * P) y = pref ++ repeatList d rot ++ (repeatList t y).drop k₁ := by
  intro pref rot d t ht
  have hpref_len : pref.length = k₁ := by
    simp only [pref, List.length_take, repeatList_length]
    omega
  have hrot_len : rot.length = P * y.length := by
    simp only [rot, List.length_take, List.length_drop, repeatList_length]
    omega
  have hdrop_len : ((repeatList t y).drop k₁).length = t * y.length - k₁ := by
    simp only [List.length_drop, repeatList_length]
  apply List.ext_getElem
  · simp only [List.length_append, repeatList_length, hpref_len, hrot_len, hdrop_len]
    rw [Nat.add_mul, Nat.mul_assoc]
    omega
  · intro idx h1 h2
    rw [repeatList_getElem_mod y hy (t + d * P) idx h1]
    by_cases hlt1 : idx < k₁
    · rw [List.getElem_append_left (by simp only [List.length_append, hpref_len]; omega)]
      rw [List.getElem_append_left (by simp only [hpref_len]; omega)]
      simp only [pref, List.getElem_take]
      rw [repeatList_getElem_mod y hy M_big idx (by rw [repeatList_length]; omega)]
    · have hge1 : k₁ ≤ idx := not_lt.mp hlt1
      by_cases hlt2 : idx < k₁ + d * (P * y.length)
      · rw [List.getElem_append_left (by
          simp only [List.length_append, hpref_len, repeatList_length, hrot_len]; omega)]
        rw [List.getElem_append_right (by rw [hpref_len]; exact hge1)]
        have hi_rot : idx - pref.length < (repeatList d rot).length := by
          rw [hpref_len, repeatList_length, hrot_len]; omega
        rw [repeatList_getElem_mod rot (by rw [hrot_len]; omega) d (idx - pref.length) hi_rot]
        simp only [rot, List.getElem_take, List.getElem_drop, hpref_len, hrot_len]
        have hsub : k₁ + (idx - k₁) % (P * y.length) < (repeatList M_big y).length := by
          rw [repeatList_length]
          have : (idx - k₁) % (P * y.length) < P * y.length :=
            Nat.mod_lt _ (by omega)
          omega
        rw [repeatList_getElem_mod y hy M_big (k₁ + (idx - k₁) % (P * y.length)) hsub]
        congr 1
        have hmod1 : (k₁ + (idx - k₁) % (P * y.length)) % y.length =
            (k₁ + (idx - k₁)) % y.length := by
          rw [Nat.add_mod, Nat.mod_mod_of_dvd _ ⟨P, by ring⟩, ← Nat.add_mod]
        rw [hmod1]
        congr 1; omega
      · have hge2 : k₁ + d * (P * y.length) ≤ idx := not_lt.mp hlt2
        rw [List.getElem_append_right (by
          simp only [List.length_append, hpref_len, repeatList_length, hrot_len]; omega)]
        simp only [List.getElem_drop, List.length_append, hpref_len, repeatList_length, hrot_len]
        have hi_tail : k₁ + (idx - (k₁ + d * (P * y.length))) < (repeatList t y).length := by
          rw [repeatList_length]
          rw [repeatList_length] at h1
          rw [Nat.add_mul, Nat.mul_assoc] at h1
          omega
        rw [repeatList_getElem_mod y hy t _ hi_tail]
        congr 1
        have hidx_eq : idx = (d * P) * y.length + (k₁ + (idx - (k₁ + d * (P * y.length)))) := by
          have : d * (P * y.length) = d * P * y.length := by ring
          omega
        conv_lhs => rw [hidx_eq, Nat.add_comm ((d * P) * y.length) _, Nat.add_mul_mod_self_right]

private theorem repeatList_mul {α : Type} (a b : ℕ) (x : List α) :
    repeatList a (repeatList b x) = repeatList (a * b) x := by
  induction a with
  | zero => simp [repeatList]
  | succ a ih => rw [repeatList_succ_right, ih, Nat.succ_mul, repeatList_add]

private theorem runStable_total_of_bot {Q α Γ : Type} (M : JSDPDA Q α Γ)
    (htot : M.IsTotal) (hbot : M.BotInvariant M.initSym)
    (p : Q) (γ : List Γ) (w : List α) :
    ∃ q α', M.runStable (p, γ ++ [M.initSym]) w = some (q, α' ++ [M.initSym]) :=
  M.runStable_bot_total htot hbot p γ w

private theorem list_take_drop_slice_eq {α : Type} (W : List α) (a s : ℕ)
    (hle : a + s ≤ W.length) :
    W.take a ++ (W.drop a).take s = W.take (a + s) := by
  apply List.ext_getElem
  · simp [List.length_take, List.length_drop]; omega
  · intro idx _ _
    by_cases hlt : idx < a
    · rw [List.getElem_append_left (by simp [List.length_take]; omega)]
      simp only [List.getElem_take]
    · rw [List.getElem_append_right (by simp [List.length_take]; omega)]
      simp only [List.getElem_take, List.getElem_drop, List.length_take]
      congr 1; omega

private theorem list_take_drop_take_append {α : Type} (W : List α) (a b s : ℕ)
    (hle : a + s ≤ b) (hb : b ≤ W.length) :
    W.take a ++ ((W.take b).drop a).take s = W.take (a + s) := by
  rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  exact list_take_drop_slice_eq W a s (by omega)

private theorem repeatList_take_eq_of_le {α : Type} (y : List α) (hy : 0 < y.length)
    {k M₁ M₂ : ℕ} (h1 : k ≤ M₁ * y.length) (h2 : k ≤ M₂ * y.length) :
    (repeatList M₁ y).take k = (repeatList M₂ y).take k := by
  apply List.ext_getElem
  · simp [List.length_take, repeatList_length]; omega
  · intro idx hi _
    simp only [List.getElem_take, List.length_take, repeatList_length] at hi ⊢
    rw [repeatList_getElem_mod y hy M₁ idx (by rw [repeatList_length]; omega)]
    rw [repeatList_getElem_mod y hy M₂ idx (by rw [repeatList_length]; omega)]

private theorem runStable_ne_sub_of_bounded {Q α Γ : Type} (M : JSDPDA Q α Γ)
    (u : List α) (q : Q) (X : Γ) (δ₀ : List Γ)
    (hst_X : M.IsStable (q, [X]))
    (hlen : ∀ s, 1 ≤ s → s ≤ u.length →
      ∃ c_s, M.runStable (q, [X] ++ δ₀) (u.take s) = some c_s ∧ δ₀.length + 1 ≤ c_s.2.length) :
    ∀ r, 1 ≤ r → r ≤ u.length →
      ∃ c_r, M.runStable (q, [X]) (u.take r) = some c_r ∧ c_r.2 ≠ [] := by
  intro r hr1 hr2
  have hlen_sub : ∀ s, 1 ≤ s → s ≤ (u.take r).length →
      ∃ c_s, M.runStable (q, [X] ++ δ₀) ((u.take r).take s) = some c_s ∧
        δ₀.length + 1 ≤ c_s.2.length := by
    intro s hs1 hs2
    have hle_s : s ≤ r := by simp only [List.length_take] at hs2; omega
    rw [List.take_take, Nat.min_eq_left hle_s]
    exact hlen s hs1 (le_trans hle_s hr2)
  rcases runStable_lift_strong M (u.take r) q [X] δ₀ hst_X
      (List.cons_ne_nil _ _) hlen_sub with ⟨p_r, β_r, hβr_ne, _, hrun_r, _⟩
  exact ⟨(p_r, β_r), hrun_r, hβr_ne⟩

private theorem runStable_lift_slice_ne {Q α Γ : Type} (M : JSDPDA Q α Γ)
    (u : List α) (q : Q) (X : Γ) (p_end : Q) (β_end δ₀ : List Γ)
    (hst_X : M.IsStable (q, [X]))
    (hrun : M.runStable (q, [X]) u = some (p_end, β_end))
    (hlen : ∀ s, 1 ≤ s → s ≤ u.length →
      ∃ c_s, M.runStable (q, [X] ++ δ₀) (u.take s) = some c_s ∧ δ₀.length + 1 ≤ c_s.2.length) :
    ∀ δ : List Γ, M.runStable (q, X :: δ) u = some (p_end, β_end ++ δ) := by
  intro δ
  simpa [List.cons_append] using runStable_stack_lift_of_ne M u q [X] p_end β_end
    hst_X (List.cons_ne_nil _ _) hrun (runStable_ne_sub_of_bounded M u q X δ₀ hst_X hlen) δ

private theorem unary_ultimately_periodic {Q α Γ : Type} [Fintype Q] [Fintype α] [Fintype Γ]
    (M : JSDPDA Q α Γ) (htot : M.IsTotal) (hbot : M.BotInvariant M.initSym)
    {s₀ : Q} {γ₀ : List Γ} (y : List α) (hy : y ≠ []) (z_tail : List α) :
    ∃ T₀ P₀ : ℕ, 1 ≤ P₀ ∧ ∀ t ≥ T₀,
      (repeatList (t + P₀) y ++ z_tail ∈ M.langFrom (s₀, γ₀ ++ [M.initSym]) ↔
        repeatList t y ++ z_tail ∈ M.langFrom (s₀, γ₀ ++ [M.initSym])) := by
  have hy_pos : 0 < y.length := List.length_pos_of_ne_nil hy
  let c₀ : JSConfig Q Γ := (s₀, γ₀ ++ [M.initSym])
  let wordAt : ℕ → List α := fun k => (repeatList (k / y.length + 1) y).take k
  have hk_bound : ∀ k, k < (k / y.length + 1) * y.length := fun k => by
    have := Nat.div_add_mod k y.length
    have := Nat.mod_lt k hy_pos
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (k / y.length) y.length]; omega
  have hwordAt_len : ∀ k, (wordAt k).length = k := fun k => by
    simp only [wordAt, List.length_take, repeatList_length]
    have := hk_bound k; omega
  have hwordAt_total : ∀ k, ∃ q α', M.runStable c₀ (wordAt k) = some (q, α' ++ [M.initSym]) :=
    fun k => runStable_total_of_bot M htot hbot s₀ γ₀ (wordAt k)
  let cfgAt : ℕ → JSConfig Q Γ := fun k => (M.runStable c₀ (wordAt k)).getD c₀
  have hrun_cfgAt : ∀ k, M.runStable c₀ (wordAt k) = some (cfgAt k) := fun k => by
    rcases hwordAt_total k with ⟨q, α', h⟩
    simp [cfgAt, h]
  have hbot_cfgAt : ∀ k, ∃ α', (cfgAt k).2 = α' ++ [M.initSym] := fun k => by
    rcases hwordAt_total k with ⟨q, α', h⟩
    rw [hrun_cfgAt k, Option.some.injEq] at h
    exact ⟨α', congrArg Prod.snd h⟩
  have hlen_pos_cfgAt : ∀ k, 1 ≤ (cfgAt k).2.length := fun k => by
    rcases hbot_cfgAt k with ⟨α', h⟩; rw [h]; simp
  have hst_cfgAt : ∀ k, M.IsStable (cfgAt k) := fun k =>
    ((M.jsRun_iff_runStable).mpr (hrun_cfgAt k)).2
  by_cases hbounded : ∃ B : ℕ, ∀ N : ℕ, ∃ k ≥ N, (cfgAt k).2.length ≤ B
  · rcases hbounded with ⟨B, hB⟩
    let SmallCfg := Fin y.length × Q × (Fin (B + 1) → Option Γ)
    let K := Fintype.card SmallCfg + 1
    let seq : ℕ → ℕ := Nat.rec (Classical.choose (hB 0))
      (fun _ prev => Classical.choose (hB (prev + 1)))
    have hseq_mono : StrictMono seq := strictMono_nat_of_lt_succ fun n => by
      have hspec := Classical.choose_spec (hB (seq n + 1))
      exact Nat.lt_of_succ_le hspec.1
    have hseq_bd : ∀ n, (cfgAt (seq n)).2.length ≤ B := fun n => by
      cases n with
      | zero => exact (Classical.choose_spec (hB 0)).2
      | succ n => exact (Classical.choose_spec (hB (seq n + 1))).2
    let f : Fin K → SmallCfg := fun i =>
      let k := seq i.1
      (⟨k % y.length, Nat.mod_lt k hy_pos⟩, (cfgAt k).1,
        fun idx : Fin (B + 1) => (cfgAt k).2[idx.1]?)
    have hf_not_inj : ¬ Function.Injective f := fun hinj => by
      have hcard := Fintype.card_le_of_injective f hinj
      simp only [Fintype.card_fin, K] at hcard; omega
    rcases (by
      by_contra h
      push Not at h
      exact hf_not_inj (fun i j heq => by by_contra hne; exact h i j hne heq) :
      ∃ i j : Fin K, i ≠ j ∧ f i = f j) with ⟨i, j, hne, hij⟩
    wlog hlt : i < j generalizing i j
    · exact this j i hne.symm hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
    let k₁ := seq i.1
    let k₂ := seq j.1
    have hk₁₂ : k₁ < k₂ := hseq_mono hlt
    have hmod_eq : k₁ % y.length = k₂ % y.length := by
      have := congrArg (fun x => x.1.1) hij
      simpa [f] using this
    have hdiv : y.length ∣ (k₂ - k₁) := by
      refine ⟨k₂ / y.length - k₁ / y.length, ?_⟩
      have d1 := Nat.div_add_mod k₁ y.length
      have d2 := Nat.div_add_mod k₂ y.length
      have hle_div : k₁ / y.length ≤ k₂ / y.length := Nat.div_le_div_right (Nat.le_of_lt hk₁₂)
      have hle_mul : y.length * (k₁ / y.length) ≤ y.length * (k₂ / y.length) :=
        Nat.mul_le_mul_left y.length hle_div
      rw [Nat.mul_sub]
      omega
    rcases hdiv with ⟨P, hP_mul⟩
    have hP_pos : 1 ≤ P :=
      Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.mul_zero] at hP_mul; omega
    have hcfg_eq : cfgAt k₁ = cfgAt k₂ := by
      apply Prod.ext
      · exact congrArg (fun x => x.2.1) hij
      · apply List.ext_getElem?
        intro idx
        by_cases hid : idx ≤ B
        · exact congrArg (fun x => x.2.2 ⟨idx, by omega⟩) hij
        · have h1 : (cfgAt k₁).2.length ≤ B := hseq_bd i.1
          have h2 : (cfgAt k₂).2.length ≤ B := hseq_bd j.1
          rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    let M_big := k₂ / y.length + 1
    let T₀ := k₁ / y.length + 1
    have hM_big : k₂ ≤ M_big * y.length := Nat.le_of_lt (hk_bound k₂)
    have hT₀_lt : ∀ t ≥ T₀, k₁ < t * y.length := fun t ht => by
      have h1 : k₁ < T₀ * y.length := hk_bound k₁
      have h2 : T₀ * y.length ≤ t * y.length := Nat.mul_le_mul_right y.length ht
      omega
    have hT₀_le : ∀ t ≥ T₀, k₁ ≤ t * y.length := fun t ht => Nat.le_of_lt (hT₀_lt t ht)
    refine ⟨T₀, P, hP_pos, fun t ht => ?_⟩
    let pref := (repeatList M_big y).take k₁
    let rot := ((repeatList M_big y).drop k₁).take (P * y.length)
    have hpref_eq : pref = wordAt k₁ :=
      repeatList_take_eq_of_le y hy_pos (le_trans (Nat.le_of_lt hk₁₂) hM_big)
        (Nat.le_of_lt (hk_bound k₁))
    have hpref_rot_eq : pref ++ rot = wordAt k₂ := by
      have hsub : k₁ + P * y.length = k₂ := by
        have : P * y.length = k₂ - k₁ := by rw [Nat.mul_comm]; exact hP_mul.symm
        omega
      rw [show pref ++ rot = (repeatList M_big y).take (k₁ + P * y.length) from
        list_take_drop_slice_eq (repeatList M_big y) k₁ (P * y.length)
          (by rw [repeatList_length]; omega)]
      simpa [hsub] using repeatList_take_eq_of_le y hy_pos hM_big (Nat.le_of_lt (hk_bound k₂))
    have hsplit1 : repeatList t y = pref ++ (repeatList t y).drop k₁ := by
      have := repeatList_eq_prefix_rot_tail y hy_pos
        (by rw [Nat.mul_comm]; exact hP_mul.symm) hk₁₂ hM_big 0 t (hT₀_le t ht)
      simpa [repeatList] using this
    have hsplit2 : repeatList (t + P) y = (pref ++ rot) ++ (repeatList t y).drop k₁ := by
      have := repeatList_eq_prefix_rot_tail y hy_pos
        (by rw [Nat.mul_comm]; exact hP_mul.symm) hk₁₂ hM_big 1 t (hT₀_le t ht)
      simpa [repeatList] using this
    have htail_ne : (repeatList t y).drop k₁ ++ z_tail ≠ [] := by
      intro hnil
      have hlen_zero := congrArg List.length hnil
      simp only [List.length_append, List.length_drop, repeatList_length, List.length_nil]
        at hlen_zero
      have := hT₀_lt t ht
      omega
    have h1 := M.append_mem_langFrom_iff c₀ pref ((repeatList t y).drop k₁ ++ z_tail) htail_ne
    have h2 := M.append_mem_langFrom_iff c₀ (pref ++ rot)
      ((repeatList t y).drop k₁ ++ z_tail) htail_ne
    have hrun1 : M.runStable c₀ pref = some (cfgAt k₁) := hpref_eq.symm ▸ hrun_cfgAt k₁
    have hrun2 : M.runStable c₀ (pref ++ rot) = some (cfgAt k₂) :=
      hpref_rot_eq.symm ▸ hrun_cfgAt k₂
    rw [hrun1] at h1
    rw [hrun2, ← hcfg_eq] at h2
    simp only [Option.some.injEq, exists_eq_left'] at h1 h2
    conv_lhs => rw [hsplit2, List.append_assoc]
    conv_rhs => rw [hsplit1, List.append_assoc]
    exact h2.trans h1.symm
  · push Not at hbounded
    have hnext_min : ∀ prev : ℕ, ∃ k > prev,
        (cfgAt prev).2.length < (cfgAt k).2.length ∧
          (∀ m > k, (cfgAt k).2.length < (cfgAt m).2.length) := by
      intro prev
      rcases hbounded ((cfgAt prev).2.length) with ⟨M_start, hM_start⟩
      let N₀ := max M_start (prev + 1)
      have ⟨m₀, hm₀, hm₀_min⟩ : ∃ m₀ ≥ N₀, ∀ m ≥ N₀, (cfgAt m₀).2.length ≤ (cfgAt m).2.length := by
        classical
        have hex : ∃ n : ℕ, ∃ m ≥ N₀, (cfgAt m).2.length = n := ⟨_, N₀, le_rfl, rfl⟩
        rcases Nat.find_spec hex with ⟨m₀, hm₀, hm₀_eq⟩
        exact ⟨m₀, hm₀, fun m hm => by
          by_contra hlt_m
          exact Nat.find_min hex (hm₀_eq ▸ Nat.lt_of_not_le hlt_m) ⟨m, hm, rfl⟩⟩
      rcases hbounded ((cfgAt m₀).2.length) with ⟨M_after, hM_after⟩
      let S_fin : Finset ℕ := (Finset.Icc N₀ (max N₀ M_after)).filter
        (fun m => (cfgAt m).2.length = (cfgAt m₀).2.length)
      have hm₀_mem : m₀ ∈ S_fin := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm₀, by
        by_contra hgt; have := hM_after m₀ (by omega); omega⟩, rfl⟩
      let k := S_fin.max' ⟨m₀, hm₀_mem⟩
      have hk_spec := Finset.mem_filter.mp (Finset.max'_mem S_fin ⟨m₀, hm₀_mem⟩)
      have hk_ge : N₀ ≤ k := (Finset.mem_Icc.mp hk_spec.1).1
      refine ⟨k, by omega, hM_start k (by omega), fun m hm_gt => ?_⟩
      by_cases hm_after : M_after ≤ m
      · rw [hk_spec.2]; exact hM_after m hm_after
      · have hm_ne : (cfgAt m).2.length ≠ (cfgAt m₀).2.length := fun heq => by
          have := Finset.le_max' S_fin m (Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, heq⟩)
          omega
        have := hm₀_min m (by omega); rw [hk_spec.2]; omega
    let nextFn : ℕ → ℕ := fun prev => Classical.choose (hnext_min prev)
    let chain : ℕ → ℕ := Nat.rec (Classical.choose (hnext_min 0)) (fun _ p => nextFn p)
    have hchain_strict : StrictMono chain := strictMono_nat_of_lt_succ fun n =>
      (Classical.choose_spec (hnext_min (chain n))).1
    have hchain_min : ∀ n m, chain n < m → (cfgAt (chain n)).2.length < (cfgAt m).2.length := by
      intro n
      cases n with
      | zero => exact (Classical.choose_spec (hnext_min 0)).2.2
      | succ n => exact (Classical.choose_spec (hnext_min (chain n))).2.2
    let PidgeTag := Fin y.length × Q × Γ
    let N_pidge := Fintype.card PidgeTag + 1
    let g : Fin N_pidge → PidgeTag := fun i =>
      let k := chain i.1
      (⟨k % y.length, Nat.mod_lt k hy_pos⟩, (cfgAt k).1, (cfgAt k).2.head (by
        have := hlen_pos_cfgAt k; exact List.ne_nil_of_length_pos this))
    have hg_not_inj : ¬ Function.Injective g := fun hinj => by
      have hle := Fintype.card_le_of_injective g hinj
      simp only [Fintype.card_fin, N_pidge] at hle; omega
    rcases (by
      by_contra h
      push Not at h
      exact hg_not_inj (fun i j heq => by by_contra hne; exact h i j hne heq) :
      ∃ i j : Fin N_pidge, i ≠ j ∧ g i = g j) with ⟨i, j, hne, hij⟩
    wlog hlt : i < j generalizing i j
    · exact this j i hne.symm hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
    let k₁ := chain i.1
    let k₂ := chain j.1
    have hk₁₂ : k₁ < k₂ := hchain_strict hlt
    have hmod_eq : k₁ % y.length = k₂ % y.length := by
      have := congrArg (fun x => x.1.1) hij; simpa [g] using this
    have hq_eq : (cfgAt k₁).1 = (cfgAt k₂).1 := by
      have := congrArg (fun x => x.2.1) hij; simpa [g] using this
    have hX_eq : (cfgAt k₁).2.head (List.ne_nil_of_length_pos (hlen_pos_cfgAt k₁)) =
        (cfgAt k₂).2.head (List.ne_nil_of_length_pos (hlen_pos_cfgAt k₂)) := by
      have := congrArg (fun x => x.2.2) hij; simpa [g] using this
    have hdiv : y.length ∣ (k₂ - k₁) := by
      refine ⟨k₂ / y.length - k₁ / y.length, ?_⟩
      have d1 := Nat.div_add_mod k₁ y.length
      have d2 := Nat.div_add_mod k₂ y.length
      have hle_div : k₁ / y.length ≤ k₂ / y.length := Nat.div_le_div_right (Nat.le_of_lt hk₁₂)
      have hle_mul : y.length * (k₁ / y.length) ≤ y.length * (k₂ / y.length) :=
        Nat.mul_le_mul_left y.length hle_div
      rw [Nat.mul_sub]
      omega
    rcases hdiv with ⟨P, hP_mul⟩
    have hP_pos : 1 ≤ P :=
      Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.mul_zero] at hP_mul; omega
    let q_star := (cfgAt k₁).1
    let X_star := (cfgAt k₁).2.head (List.ne_nil_of_length_pos (hlen_pos_cfgAt k₁))
    let δ_i := (cfgAt k₁).2.tail
    have hcfg₁_eq : cfgAt k₁ = (q_star, X_star :: δ_i) :=
      Prod.ext rfl (List.cons_head_tail (List.ne_nil_of_length_pos (hlen_pos_cfgAt k₁))).symm
    let M_big := k₂ / y.length + 1
    have hM_big : k₂ ≤ M_big * y.length := Nat.le_of_lt (hk_bound k₂)
    let pref := (repeatList M_big y).take k₁
    let rot := ((repeatList M_big y).drop k₁).take (P * y.length)
    have hpref_eq : pref = wordAt k₁ :=
      repeatList_take_eq_of_le y hy_pos (le_trans (Nat.le_of_lt hk₁₂) hM_big)
        (Nat.le_of_lt (hk_bound k₁))
    have hpref_rot_eq : pref ++ rot = wordAt k₂ := by
      have hsub : k₁ + P * y.length = k₂ := by
        have : P * y.length = k₂ - k₁ := by rw [Nat.mul_comm]; exact hP_mul.symm
        omega
      rw [show pref ++ rot = (repeatList M_big y).take (k₁ + P * y.length) from
        list_take_drop_slice_eq (repeatList M_big y) k₁ (P * y.length)
          (by rw [repeatList_length]; omega)]
      simpa [hsub] using repeatList_take_eq_of_le y hy_pos hM_big (Nat.le_of_lt (hk_bound k₂))
    have hrot_len : rot.length = P * y.length := by
      have : P * y.length = k₂ - k₁ := by rw [Nat.mul_comm]; exact hP_mul.symm
      simp [rot, List.length_take, List.length_drop, repeatList_length]; omega
    have hst_X : M.IsStable (q_star, [X_star]) := by
      have hst1 := hst_cfgAt k₁
      rw [hcfg₁_eq] at hst1
      exact hst1
    have hlen_rot : ∀ r, 1 ≤ r → r ≤ rot.length →
        ∃ c_r, M.runStable (q_star, [X_star] ++ δ_i) (rot.take r) = some c_r ∧
          δ_i.length + 1 ≤ c_r.2.length := by
      intro r hr1 hr2
      have htake_eq : wordAt k₁ ++ rot.take r = wordAt (k₁ + r) := by
        have hsub : k₁ + r ≤ k₂ := by
          have : P * y.length = k₂ - k₁ := by rw [Nat.mul_comm]; exact hP_mul.symm
          omega
        rw [← hpref_eq]
        have htake_r : rot.take r = ((repeatList M_big y).drop k₁).take r := by
          simp only [rot, List.take_take, Nat.min_eq_left (by omega : r ≤ P * y.length)]
        rw [htake_r, list_take_drop_slice_eq (repeatList M_big y) k₁ r
          (by rw [repeatList_length]; omega)]
        exact repeatList_take_eq_of_le y hy_pos (le_trans hsub hM_big)
          (Nat.le_of_lt (hk_bound (k₁ + r)))
      have happ := M.runStable_append c₀ (wordAt k₁) (rot.take r)
      rw [htake_eq, hrun_cfgAt (k₁ + r)] at happ
      rw [hrun_cfgAt k₁, hcfg₁_eq] at happ
      refine ⟨cfgAt (k₁ + r), happ.symm, ?_⟩
      have hlt_min := hchain_min i.1 (k₁ + r) (by omega)
      change (cfgAt k₁).2.length < (cfgAt (k₁ + r)).2.length at hlt_min
      have hlen1 : (cfgAt k₁).2.length = δ_i.length + 1 := by rw [hcfg₁_eq]; simp
      omega
    have hlift_rot : ∃ β : List Γ, β ≠ [] ∧ M.IsStable (q_star, X_star :: β) ∧
        M.runStable (q_star, [X_star]) rot = some (q_star, X_star :: β) := by
      rcases runStable_lift_strong M rot q_star [X_star] δ_i hst_X (List.cons_ne_nil X_star [])
          hlen_rot with ⟨p_u, β_u, hβu_ne, hstu, hru1, hru2⟩
      have happ2 : M.runStable (q_star, X_star :: δ_i) rot = some (cfgAt k₂) := by
        have h1 : M.runStable c₀ pref = some (q_star, X_star :: δ_i) :=
          hpref_eq.symm ▸ (hcfg₁_eq ▸ hrun_cfgAt k₁)
        have h2 : M.runStable c₀ (pref ++ rot) = some (cfgAt k₂) :=
          hpref_rot_eq.symm ▸ hrun_cfgAt k₂
        have h := M.runStable_append c₀ pref rot
        rw [h1, h2] at h
        simpa using h.symm
      change M.runStable (q_star, [X_star] ++ δ_i) rot = some (cfgAt k₂) at happ2
      rw [happ2] at hru2
      simp only [Option.some.injEq] at hru2
      have hp_eq : p_u = q_star := by
        have := congrArg Prod.fst hru2; rw [this] at hq_eq; exact hq_eq.symm
      subst hp_eq
      cases hβu_eq : β_u with
      | nil => exact absurd hβu_eq hβu_ne
      | cons X' β' =>
          have hX' : X' = X_star := by
            have hstk := congrArg Prod.snd hru2
            rw [hβu_eq, List.cons_append] at hstk
            have hhd := congrArg (fun l => l.head?) hstk
            have hX_cons := List.cons_head_tail (List.ne_nil_of_length_pos (hlen_pos_cfgAt k₂))
            rw [← hX_cons, ← hX_eq] at hhd
            simp only [List.head?_cons, Option.some.injEq] at hhd
            exact hhd.symm
          subst hX'
          have hβ_ne : β' ≠ [] := by
            have hlen_lt := hchain_min i.1 k₂ hk₁₂
            change (cfgAt k₁).2.length < (cfgAt k₂).2.length at hlen_lt
            have hstk := congrArg Prod.snd hru2
            rw [hβu_eq] at hstk
            dsimp only at hstk
            rw [hstk, hcfg₁_eq] at hlen_lt
            simp only [List.length_cons, List.length_append] at hlen_lt
            intro hnil; rw [hnil] at hlen_lt; simp at hlen_lt; omega
          rw [hβu_eq] at hstu hru1
          exact ⟨β', hβ_ne, hstu, hru1⟩
    rcases hlift_rot with ⟨β, hβ_ne, _, hrot_run⟩
    have hrot_lift : ∀ δ : List Γ,
        M.runStable (q_star, X_star :: δ) rot = some (q_star, X_star :: (β ++ δ)) := by
      simpa [List.cons_append] using runStable_lift_slice_ne M rot q_star X_star q_star
        (X_star :: β) δ_i hst_X hrot_run hlen_rot
    have hrot_pow_lift : ∀ (d : ℕ) (δ : List Γ),
        M.runStable (q_star, X_star :: δ) (repeatList d rot) =
          some (q_star, X_star :: (repeatList d β ++ δ)) := by
      intro d δ
      induction d with
      | zero =>
          have hst_δ : M.IsStable (q_star, X_star :: δ) := hst_X
          simp [repeatList, JSDPDA.runStable, M.epsClose_of_isStable hst_δ]
      | succ d ih =>
          rw [repeatList_succ_right, M.runStable_append, ih]
          dsimp only
          rw [hrot_lift]
          simp only [← List.append_assoc]
          rfl
    let K_! := Nat.factorial (Fintype.card Q)
    have hK_pos : 1 ≤ K_! := Nat.factorial_pos _
    let B := repeatList K_! β
    have hB_ne : B ≠ [] := by
      intro hnil
      have hl : B.length = K_! * β.length := repeatList_length K_! β
      rw [hnil, List.length_nil] at hl
      have hpos : 1 ≤ K_! * β.length := Nat.mul_pos hK_pos (List.length_pos_of_ne_nil hβ_ne)
      omega
    have hopt_mul : ∀ (n k : ℕ) (x : Q), optPow (optPow (edgeE0 M β) k) n x =
        optPow (edgeE0 M β) (n * k) x := by
      intro n k x
      induction n generalizing x with
      | zero => simp [optPow]
      | succ n ih =>
          conv_rhs => rw [Nat.succ_mul, Nat.add_comm (n * k) k, optPow_add]
          change (optPow (edgeE0 M β) k x).bind (optPow (optPow (edgeE0 M β) k) n) = _
          congr 1; funext y; exact ih y
    have hQ_lim : ∀ p q, optPow (edgeE0 M B) (Fintype.card Q) p = some q →
        edgeE0 M B q = some q := by
      intro p q hpq
      have heq_f : edgeE0 M B = optPow (edgeE0 M β) K_! :=
        funext (edgeE0_repeatList_eq_optPow M β K_!)
      rw [heq_f, hopt_mul] at hpq
      have hcard_pos : 1 ≤ Fintype.card Q := Fintype.card_pos_iff.mpr ⟨s₀⟩
      have hcard_le : Fintype.card Q ≤ Fintype.card Q * K_! := Nat.le_mul_of_pos_right _ hK_pos
      have hsplit : Fintype.card Q * K_! =
          (Fintype.card Q * K_! - Fintype.card Q) + Fintype.card Q := by omega
      rw [hsplit, optPow_add] at hpq
      cases hmid : optPow (edgeE0 M β) (Fintype.card Q * K_! - Fintype.card Q) p with
      | none => rw [hmid] at hpq; cases hpq
      | some p_mid =>
          rw [hmid] at hpq
          simpa [heq_f] using optFun_pow_fact_idemp (edgeE0 M β) hpq
    let P_big := P * K_!
    have hP_big_pos : 1 ≤ P_big := Nat.mul_pos hP_pos hK_pos
    let T_base := k₁ / y.length + 2
    have hT_base_ge2 : ∀ t ≥ T_base, k₁ + 2 ≤ t * y.length := fun t ht => by
      have h1 : k₁ + 1 ≤ (k₁ / y.length + 1) * y.length := hk_bound k₁
      have h2 : (k₁ / y.length + 1 + 1) * y.length ≤ t * y.length :=
        Nat.mul_le_mul_right y.length ht
      rw [Nat.add_mul, Nat.one_mul] at h2
      have hy1 : 1 ≤ y.length := hy_pos
      omega
    have hres : ∀ r : Fin P_big, ∃ D_r : ℕ, ∀ m ≥ D_r,
        (repeatList ((T_base + r.1) + (m + 1) * P_big) y ++ z_tail ∈ M.langFrom c₀ ↔
          repeatList ((T_base + r.1) + m * P_big) y ++ z_tail ∈ M.langFrom c₀) := by
      intro r
      let t_r := T_base + r.1
      let tail_r := (repeatList t_r y).drop k₁
      have htail_ge2 : 2 ≤ tail_r.length := by
        have := hT_base_ge2 t_r (by omega)
        simp only [tail_r, List.length_drop, repeatList_length]; omega
      let tail_init := tail_r.take (tail_r.length - 1)
      let a_last := tail_r[tail_r.length - 1]'(by omega)
      have htail_init_ne : tail_init ≠ [] := by
        intro hnil
        have hl := congrArg List.length hnil
        simp only [tail_init, List.length_take, List.length_nil] at hl
        omega
      have hdrop_last : tail_r.drop (tail_r.length - 1) = [a_last] := by
        apply List.ext_getElem
        · simp; omega
        · intro k hk1 hk2
          simp only [List.length_drop, List.length_singleton] at hk1 hk2
          have : k = 0 := by omega
          subst this; simp [a_last, show tail_r.length - 1 + 0 = tail_r.length - 1 by omega]
      have htail_split : tail_r = tail_init ++ [a_last] := by
        rw [← hdrop_last]; exact (List.take_append_drop (tail_r.length - 1) tail_r).symm
      let z' := a_last :: z_tail
      have hlen_tail_sub : ∀ s, 1 ≤ s → s ≤ tail_init.length →
          ∃ c_s, M.runStable (q_star, [X_star] ++ δ_i) (tail_init.take s) = some c_s ∧
            δ_i.length + 1 ≤ c_s.2.length := by
        intro s hs1 hs2
        have hs_tail : s ≤ tail_r.length := by
          have : tail_init.length ≤ tail_r.length := by simp [tail_init]
          omega
        have htake_eq : wordAt k₁ ++ tail_init.take s = wordAt (k₁ + s) := by
          have hsub : k₁ + s ≤ t_r * y.length := by
            simp only [tail_r, List.length_drop, repeatList_length] at hs_tail; omega
          have hti : tail_init.take s = tail_r.take s := by
            rw [List.take_take, Nat.min_eq_left (by simp [tail_init] at hs2; omega)]
          have hw₁ : wordAt k₁ = (repeatList t_r y).take k₁ :=
            repeatList_take_eq_of_le y hy_pos (Nat.le_of_lt (hk_bound k₁))
              (by have := hT_base_ge2 t_r (by omega); omega)
          rw [hti, hw₁]
          simpa [tail_r] using (list_take_drop_slice_eq (repeatList t_r y) k₁ s
            (by rw [repeatList_length]; omega)).trans
            (repeatList_take_eq_of_le y hy_pos hsub (Nat.le_of_lt (hk_bound (k₁ + s))))
        have happ := M.runStable_append c₀ (wordAt k₁) (tail_init.take s)
        rw [htake_eq, hrun_cfgAt (k₁ + s)] at happ
        rw [hrun_cfgAt k₁, hcfg₁_eq] at happ
        refine ⟨cfgAt (k₁ + s), happ.symm, ?_⟩
        have hlt_min := hchain_min i.1 (k₁ + s) (by omega)
        change (cfgAt k₁).2.length < (cfgAt (k₁ + s)).2.length at hlt_min
        have hlen1 : (cfgAt k₁).2.length = δ_i.length + 1 := by rw [hcfg₁_eq]; simp
        omega
      rcases runStable_lift_strong M tail_init q_star [X_star] δ_i
          hst_X (List.cons_ne_nil _ _) hlen_tail_sub with ⟨q_r, α_r, hαr_ne, _, htail_run, _⟩
      have htail_lift : ∀ m : ℕ, M.runStable (q_star, X_star :: (repeatList m B ++ δ_i))
          tail_init = some (q_r, α_r ++ repeatList m B ++ δ_i) := fun m => by
        simpa [List.cons_append, List.append_assoc] using
          runStable_lift_slice_ne M tail_init q_star X_star q_r α_r δ_i hst_X htail_run
            hlen_tail_sub (repeatList m B ++ δ_i)
      rcases langFrom_block_eventually_const M hB_ne (Fintype.card Q) hQ_lim z' q_r α_r with
        ⟨D_r, hD_r⟩
      have hrepeat_mul : ∀ m : ℕ, repeatList (m * K_!) β = repeatList m B := fun m => by
        simpa [B] using (repeatList_mul m K_! β).symm
      refine ⟨D_r, fun m hm => ?_⟩
      have heval : ∀ n : ℕ, (repeatList (t_r + n * P_big) y ++ z_tail ∈ M.langFrom c₀ ↔
          z' ∈ M.langFrom (q_r, α_r ++ repeatList n B ++ δ_i)) := fun n => by
        have hsplit_n := repeatList_eq_prefix_rot_tail y hy_pos
          (by rw [Nat.mul_comm]; exact hP_mul.symm) hk₁₂ hM_big (n * K_!) t_r
          (by have := hT_base_ge2 t_r (by omega); omega)
        have hmul_assoc : n * K_! * P = n * P_big := by simp only [P_big]; ring
        rw [← hmul_assoc, hsplit_n]
        have hpref_rot_run : M.runStable c₀ (pref ++ repeatList (n * K_!) rot) =
            some (q_star, X_star :: (repeatList n B ++ δ_i)) := by
          rw [M.runStable_append, hpref_eq, hrun_cfgAt k₁, hcfg₁_eq]
          dsimp only
          rw [hrot_pow_lift, hrepeat_mul]
        change (pref ++ repeatList (n * K_!) rot ++ tail_r) ++ z_tail ∈ M.langFrom c₀ ↔ _
        rw [htail_split, List.append_assoc, List.append_assoc, List.append_assoc]
        have h1 := M.append_mem_langFrom_iff c₀ (pref ++ repeatList (n * K_!) rot)
          (tail_init ++ z') (fun hnil => htail_init_ne (List.append_eq_nil_iff.mp hnil).1)
        rw [hpref_rot_run] at h1
        simp only [Option.some.injEq, exists_eq_left'] at h1
        have h2 := M.append_mem_langFrom_iff
          (q_star, X_star :: (repeatList n B ++ δ_i)) tail_init z' (List.cons_ne_nil _ _)
        rw [htail_lift n] at h2
        simp only [Option.some.injEq, exists_eq_left'] at h2
        simpa [z', List.append_assoc] using h1.trans h2
      rw [heval (m + 1), heval m, hD_r (m + 1) (by omega), hD_r m hm]
    let D_max := Finset.univ.sup fun r : Fin P_big => Classical.choose (hres r)
    refine ⟨T_base + D_max * P_big, P_big, hP_big_pos, fun t ht => ?_⟩
    let r : Fin P_big := ⟨(t - T_base) % P_big, Nat.mod_lt _ hP_big_pos⟩
    let m : ℕ := (t - T_base) / P_big
    have ht_eq : t = (T_base + r.1) + m * P_big := by
      dsimp only [r, m]
      have hdiv := Nat.div_add_mod (t - T_base) P_big
      rw [Nat.mul_comm P_big ((t - T_base) / P_big)] at hdiv
      omega
    have htP_eq : t + P_big = (T_base + r.1) + (m + 1) * P_big := by rw [ht_eq]; ring
    have hm_ge : Classical.choose (hres r) ≤ m := by
      have h1 : D_max * P_big ≤ t - T_base := by omega
      have h2 := Nat.div_le_div_right (c := P_big) h1
      rw [Nat.mul_div_cancel _ hP_big_pos] at h2
      exact le_trans (Finset.le_sup (f := fun r : Fin P_big => Classical.choose (hres r))
        (Finset.mem_univ r)) h2
    rw [htP_eq, ht_eq]
    exact Classical.choose_spec (hres r) m hm_ge

private theorem thm1_clique_e0_acc_mono {Q α Γ : Type} (M : JSDPDA Q α Γ)
    {β_ab β_bc β_ac : List Γ} (hcomp : β_ac = β_bc ++ β_ab)
    (he_ab : edgeE0 M β_ab = edgeE0 M β_ac) (he_bc : edgeE0 M β_bc = edgeE0 M β_ac)
    (ha_ab : edgeAccInside M β_ab = edgeAccInside M β_ac) :
    (∀ p q, edgeE0 M β_ac p = some q → edgeE0 M β_ac q = some q) ∧
    (∀ p q, edgeE0 M β_ac p = some q → edgeAccInside M β_ac q = true → edgeAccInside M β_ac p = true) := by
  constructor
  · intro p q hpq
    have he1 : M.epsClose p β_bc = (q, []) := (edgeE0_some_iff M).mp (by rw [he_bc]; exact hpq)
    have hcomp_eps : M.epsClose p β_ac = M.epsClose q β_ab := by
      rw [hcomp]; exact M.epsClose_append_of_nil he1 β_ab
    have hq_ac : M.epsClose q β_ab = (q, []) := by
      rw [← hcomp_eps]; exact (edgeE0_some_iff M).mp hpq
    rw [← he_ab]
    exact (edgeE0_some_iff M).mpr hq_ac
  · intro p q hpq hacc
    have he1 : M.epsClose p β_bc = (q, []) := (edgeE0_some_iff M).mp (by rw [he_bc]; exact hpq)
    have hrun1 : M.JSRun (p, β_bc) [] (q, []) := by
      rw [← he1]; exact M.jsRun_epsClose p β_bc
    rcases (edgeAccInside_true_iff M).mp (by rw [ha_ab]; exact hacc) with
      ⟨q_acc, α_acc, hrun2, ha2, hne2⟩
    exact (edgeAccInside_true_iff M).mpr
      ⟨q_acc, α_acc, hcomp ▸ M.jsRun_trans (M.jsRun_stack_lift hrun1 β_ab) hrun2, ha2, hne2⟩

private theorem thm1_jsRun_pow {Q α Γ : Type} (M : JSDPDA Q α Γ)
    {s : Q} {β_loop : List Γ} {w_loop : List α}
    (hstep : M.JSRun (s, β_loop) w_loop (s, [])) :
    ∀ d : ℕ, M.JSRun (s, repeatList d β_loop) (repeatList d w_loop) (s, []) := by
  intro d
  induction d with
  | zero => simp [repeatList, JSDPDA.JSRun.refl]
  | succ d ih =>
      simp only [repeatList]
      exact M.jsRun_trans (M.jsRun_stack_lift hstep (repeatList d β_loop)) ih

private theorem thm1_runStable_ne_nil_pow {Q α Γ : Type} (M : JSDPDA Q α Γ)
    {q_star : Q} {X_star : Γ} {x₀ : List α} {β₀ : List Γ}
    (hst : M.IsStable (q_star, [X_star]))
    (hlift : ∀ δ : List Γ, M.runStable (q_star, X_star :: δ) x₀ = some (q_star, X_star :: (β₀ ++ δ))) :
    ∀ (m : ℕ) (δ : List Γ),
      M.runStable (q_star, X_star :: δ) (repeatList m x₀) =
        some (q_star, X_star :: (repeatList m β₀ ++ δ)) := by
  intro m δ
  induction m with
  | zero =>
      have hst_δ : M.IsStable (q_star, X_star :: δ) := hst
      simp [repeatList, JSDPDA.runStable, M.epsClose_of_isStable hst_δ]
  | succ m ih =>
      rw [repeatList_succ_right, M.runStable_append, ih]
      dsimp only
      rw [hlift]
      simp only [← List.append_assoc]
      rfl

private theorem thm1_color_spine_step {Q α Γ : Type} [Fintype Q] (M : JSDPDA Q α Γ)
    {color : Thm1EdgeColor Q Γ}
    (hidemp : ∀ p q, color.e0 p = some q → color.e0 q = some q)
    (hacc_mono : ∀ p q, color.e0 p = some q → color.accInside q = true → color.accInside p = true)
    {p_k : Q} {E rest β₀ δ₀ : List Γ} {z_k : List α}
    (hE_e0 : edgeE0 M E = color.e0) (hE_acc : edgeAccInside M E = color.accInside)
    (hE_rNe : ∀ p q, q ∈ color.rNe p ↔ ∃ w : List α, w ≠ [] ∧ M.JSRun (p, E) w (q, []))
    (hE_rCl : ∀ p q, q ∈ color.rCleanNe p ↔ ∃ w : List α, w ≠ [] ∧ CleanJSRun M (p, E) w (q, []))
    (hβ_e0 : edgeE0 M β₀ = color.e0) (hβ_acc : edgeAccInside M β₀ = color.accInside)
    (hrest_case : rest = [] ∨
      (edgeE0 M rest = color.e0 ∧ edgeAccInside M rest = color.accInside))
    (hdiff : ¬ (z_k ∈ M.langFrom (p_k, E ++ rest ++ δ₀) ↔
      z_k ∈ M.langFrom (p_k, E ++ rest ++ β₀ ++ δ₀))) :
    color.e0 p_k = none ∧
    ∃ (u_k z_next : List α) (p_next : Q),
      u_k ≠ [] ∧
      p_next ∈ color.rNe p_k ∧
      (z_next = [] → p_next ∈ color.rCleanNe p_k) ∧
      ¬ (z_next ∈ M.langFrom (p_next, rest ++ δ₀) ↔
        z_next ∈ M.langFrom (p_next, rest ++ β₀ ++ δ₀)) := by
  have he0_none : color.e0 p_k = none := by
    by_contra hne
    cases h_opt : color.e0 p_k with
    | none => exact hne h_opt
    | some q' =>
        have hq' := hidemp p_k q' h_opt
        have hE_p : edgeE0 M E p_k = some q' := by rw [hE_e0]; exact h_opt
        have hβ_q : edgeE0 M β₀ q' = some q' := by rw [hβ_e0]; exact hq'
        have he_E : M.epsClose p_k E = (q', []) := (edgeE0_some_iff M).mp hE_p
        have he_β : M.epsClose q' β₀ = (q', []) := (edgeE0_some_iff M).mp hβ_q
        by_cases hz : z_k = []
        · subst hz
          by_cases hacc : color.accInside p_k = true
          · have hacc_E : edgeAccInside M E p_k = true := by rw [hE_acc]; exact hacc
            have h1 : [] ∈ M.langFrom (p_k, E ++ (rest ++ δ₀)) := nil_mem_of_edgeAccInside M hacc_E
            have h2 : [] ∈ M.langFrom (p_k, E ++ (rest ++ β₀ ++ δ₀)) :=
              nil_mem_of_edgeAccInside M hacc_E
            simp only [List.append_assoc] at hdiff h1 h2
            exact hdiff ⟨fun _ => h2, fun _ => h1⟩
          · have hacc_f : color.accInside p_k = false := Bool.eq_false_iff.mpr hacc
            have hacc_qf : color.accInside q' = false :=
              Bool.eq_false_iff.mpr (fun hq => hacc (hacc_mono p_k q' h_opt hq))
            have hE_af : edgeAccInside M E p_k = false := by rw [hE_acc]; exact hacc_f
            have hβ_af : edgeAccInside M β₀ q' = false := by rw [hβ_acc]; exact hacc_qf
            have hstep_β : [] ∈ M.langFrom (q', β₀ ++ δ₀) ↔ [] ∈ M.langFrom (q', δ₀) :=
              nil_mem_iff_of_not_accInside_e0 M hβ_af hβ_q δ₀
            rcases hrest_case with rfl | ⟨hr_e0, hr_acc⟩
            · simp only [List.append_nil, List.append_assoc] at hdiff
              rw [nil_mem_iff_of_not_accInside_e0 M hE_af hE_p δ₀,
                nil_mem_iff_of_not_accInside_e0 M hE_af hE_p (β₀ ++ δ₀), hstep_β] at hdiff
              exact hdiff Iff.rfl
            · have hr_q : edgeE0 M rest q' = some q' := by rw [hr_e0]; exact hq'
              have hr_af : edgeAccInside M rest q' = false := by rw [hr_acc]; exact hacc_qf
              simp only [List.append_assoc] at hdiff
              rw [nil_mem_iff_of_not_accInside_e0 M hE_af hE_p _,
                nil_mem_iff_of_not_accInside_e0 M hE_af hE_p _,
                nil_mem_iff_of_not_accInside_e0 M hr_af hr_q _,
                nil_mem_iff_of_not_accInside_e0 M hr_af hr_q _, hstep_β] at hdiff
              exact hdiff Iff.rfl
        · rcases hrest_case with rfl | ⟨hr_e0, _⟩
          · have heps1 : M.epsClose p_k (E ++ δ₀) = M.epsClose q' δ₀ :=
              M.epsClose_append_of_nil he_E δ₀
            have heps2 : M.epsClose p_k (E ++ (β₀ ++ δ₀)) = M.epsClose q' δ₀ := by
              rw [M.epsClose_append_of_nil he_E (β₀ ++ δ₀), M.epsClose_append_of_nil he_β δ₀]
            simp only [List.append_assoc, List.nil_append] at hdiff ⊢
            rw [M.stable_lang_diff_eps (p_k, E ++ δ₀) hz,
              M.stable_lang_diff_eps (p_k, E ++ (β₀ ++ δ₀)) hz,
              heps1, heps2] at hdiff
            exact hdiff Iff.rfl
          · have hr_q : M.epsClose q' rest = (q', []) := (edgeE0_some_iff M).mp (by rw [hr_e0]; exact hq')
            have heps1 : M.epsClose p_k (E ++ (rest ++ δ₀)) = M.epsClose q' δ₀ := by
              rw [M.epsClose_append_of_nil he_E, M.epsClose_append_of_nil hr_q]
            have heps2 : M.epsClose p_k (E ++ (rest ++ (β₀ ++ δ₀))) = M.epsClose q' δ₀ := by
              rw [M.epsClose_append_of_nil he_E, M.epsClose_append_of_nil hr_q,
                M.epsClose_append_of_nil he_β]
            simp only [List.append_assoc] at hdiff
            rw [M.stable_lang_diff_eps (p_k, E ++ (rest ++ δ₀)) hz,
              M.stable_lang_diff_eps (p_k, E ++ (rest ++ (β₀ ++ δ₀))) hz,
              heps1, heps2] at hdiff
            exact hdiff Iff.rfl
  refine ⟨he0_none, ?_⟩
  simp only [List.append_assoc] at hdiff
  rcases langFrom_distinguish_exit_clean M hdiff with
    ⟨u_k, z_next, p_next, _, hru_js, hru_clean, hz_diff⟩
  have hu_ne : u_k ≠ [] := by
    intro hnil
    subst hnil
    have heq := M.epsClose_eq_of_jsRun_nil hru_js
    have heq' : M.epsClose p_k E = (p_next, []) := by
      simpa [JSDPDA.epsClose] using heq
    have hsome : color.e0 p_k = some p_next := by
      rw [← hE_e0]; exact (edgeE0_some_iff M).mpr heq'
    rw [he0_none] at hsome; cases hsome
  refine ⟨u_k, z_next, p_next, hu_ne, (hE_rNe p_k p_next).mpr ⟨u_k, hu_ne, hru_js⟩,
    fun hz0 => (hE_rCl p_k p_next).mpr ⟨u_k, hu_ne, hru_clean hz0⟩, ?_⟩
  simpa [List.append_assoc] using hz_diff

private theorem thm1_extract_clique_seg {Q α Γ : Type} [Fintype Q] [Fintype α] [Fintype Γ]
    (M : JSDPDA Q α Γ) (htot : M.IsTotal) (hbot : M.BotInvariant M.initSym)
    (W : List α) {N : ℕ}
    (idx : Fin N → ℕ) (hstrict : StrictMono idx) (hle : ∀ i, idx i ≤ W.length)
    (hmin : ∀ (i : Fin N) (j : ℕ), idx i < j → j ≤ W.length →
      (cfgOf M htot hbot (W.take (idx i))).2.length <
        (cfgOf M htot hbot (W.take j)).2.length)
    {i j : Fin N} (hij : i < j) :
    let ci := cfgOf M htot hbot (W.take (idx i))
    let cj := cfgOf M htot hbot (W.take (idx j))
    let Xi := ci.2.head (List.ne_nil_of_length_pos (cfgOf_one_le_length M htot hbot _))
    let Xj := cj.2.head (List.ne_nil_of_length_pos (cfgOf_one_le_length M htot hbot _))
    let u_ij := (W.take (idx j)).drop (idx i)
    u_ij ≠ [] ∧
    ∃ β_ij : List Γ, β_ij ≠ [] ∧ M.IsStable (cj.1, Xj :: β_ij) ∧
      M.runStable (ci.1, [Xi]) u_ij = some (cj.1, Xj :: β_ij) ∧
      cj.2 = (Xj :: β_ij) ++ ci.2.tail ∧
      (∀ δ : List Γ, M.runStable (ci.1, Xi :: δ) u_ij = some (cj.1, (Xj :: β_ij) ++ δ)) ∧
      (∀ r, 1 ≤ r → r ≤ u_ij.length →
        ∃ c_r, M.runStable (ci.1, [Xi]) (u_ij.take r) = some c_r ∧ c_r.2 ≠ []) := by
  intro ci cj Xi Xj u_ij
  have hij_lt : idx i < idx j := hstrict hij
  have hu_ne : u_ij ≠ [] := fun hnil => by
    have hl := congrArg List.length hnil
    simp only [u_ij, List.length_drop, List.length_take, List.length_nil] at hl
    have := hle j; omega
  refine ⟨hu_ne, ?_⟩
  have hcons : [Xi] ++ ci.2.tail = ci.2 :=
    List.cons_head_tail (List.ne_nil_of_length_pos (cfgOf_one_le_length M htot hbot _))
  have hst_Xi : M.IsStable (ci.1, [Xi]) := by
    have hst_ci := cfgOf_isStable M htot hbot (W.take (idx i))
    change M.IsStable (ci.1, ci.2) at hst_ci
    rw [← hcons] at hst_ci; exact hst_ci
  have hlen : ∀ r, 1 ≤ r → r ≤ u_ij.length →
      ∃ c_r, M.runStable (ci.1, [Xi] ++ ci.2.tail) (u_ij.take r) = some c_r ∧
        ci.2.tail.length + 1 ≤ c_r.2.length := by
    intro r hr1 hr2
    have htake_eq : W.take (idx i) ++ u_ij.take r = W.take (idx i + r) := by
      simpa [u_ij] using list_take_drop_take_append W (idx i) (idx j) r
        (by have := hle j; simp only [u_ij, List.length_drop, List.length_take] at hr2; omega)
        (hle j)
    have happ := cfgOf_append M htot hbot (W.take (idx i)) (u_ij.take r)
    rw [htake_eq] at happ; rw [hcons]
    refine ⟨cfgOf M htot hbot (W.take (idx i + r)), happ, ?_⟩
    have hlt_m := hmin i (idx i + r) (by omega)
      (by have := hle j; simp only [u_ij, List.length_drop, List.length_take] at hr2; omega)
    have hlen_ci : ci.2.length = ci.2.tail.length + 1 := by rw [← hcons]; simp
    change ci.2.length < (cfgOf M htot hbot (W.take (idx i + r))).2.length at hlt_m
    omega
  rcases runStable_lift_strong M u_ij ci.1 [Xi] ci.2.tail hst_Xi (List.cons_ne_nil _ _) hlen with
    ⟨p_u, β_u, hβu_ne, hst_u, hru1, hru2⟩
  have htake_full : W.take (idx i) ++ u_ij = W.take (idx j) := by
    simpa [u_ij, List.take_take, Nat.min_eq_left (Nat.le_of_lt hij_lt)] using
      List.take_append_drop (idx i) (W.take (idx j))
  have happ_full := cfgOf_append M htot hbot (W.take (idx i)) u_ij
  rw [htake_full] at happ_full
  rw [hcons, happ_full, Option.some.injEq] at hru2
  have hp_eq : p_u = cj.1 := (congrArg Prod.fst hru2).symm
  subst hp_eq
  cases hβu : β_u with
  | nil => exact absurd hβu hβu_ne
  | cons X' β_ij =>
      have hstk : cj.2 = (X' :: β_ij) ++ ci.2.tail := by
        have := congrArg Prod.snd hru2; rw [hβu] at this; exact this
      have hX_eq : X' = Xj := by
        have hhd := congrArg List.head? hstk
        have hcons_j : cj.2 = Xj :: cj.2.tail :=
          (List.cons_head_tail (List.ne_nil_of_length_pos (cfgOf_one_le_length M htot hbot _))).symm
        rw [hcons_j] at hhd
        simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hhd
        exact hhd.symm
      subst hX_eq
      have hβ_ne : β_ij ≠ [] := fun hnil => by
        have hlen_lt := hmin i (idx j) hij_lt (hle j)
        change ci.2.length < cj.2.length at hlen_lt
        rw [hstk, hnil] at hlen_lt
        have hlen_ci : ci.2.length = ci.2.tail.length + 1 := by rw [← hcons]; simp
        simp at hlen_lt; omega
      rw [hβu] at hst_u hru1
      have hsub_ne := runStable_ne_sub_of_bounded M u_ij ci.1 Xi ci.2.tail hst_Xi hlen
      have hdlift : ∀ δ : List Γ,
          M.runStable (ci.1, Xi :: δ) u_ij = some (cj.1, (Xj :: β_ij) ++ δ) := fun δ => by
        simpa [List.cons_append] using runStable_lift_slice_ne M u_ij ci.1 Xi cj.1
          (Xj :: β_ij) ci.2.tail hst_Xi hru1 hlen δ
      exact ⟨β_ij, hβ_ne, hst_u, hru1, hstk, hdlift, hsub_ne⟩

/-- **Jančar–Šíma Lemma 5**: Shift/scale reduction compressing uniform piecewise-constant regime
families (`m = n`, `m > n`, `n > m`) to `Cor3Cmp` comparisons on `m, n ≥ 1`. -/
theorem lemma_5_shift {α : Type} {L : Language α} (u x y v z : List α)
    (b_eq b_gt b_lt : Bool) (hdiff : b_eq ≠ b_gt ∨ b_eq ≠ b_lt)
    (h1 : ∀ m : ℕ, 1 ≤ m → (L (u ++ repeatList m x ++ y ++ repeatList m v ++ z) ↔ b_eq = true))
    (h2 : ∀ m n : ℕ, 1 ≤ n → n < m →
      (L (u ++ repeatList m x ++ y ++ repeatList n v ++ z) ↔ b_gt = true))
    (h3 : ∀ m n : ℕ, 1 ≤ m → m < n →
      (L (u ++ repeatList m x ++ y ++ repeatList n v ++ z) ↔ b_lt = true)) :
    (b_gt = b_lt → ∀ m n, 1 ≤ m → 1 ≤ n →
      (L (u ++ repeatList m x ++ y ++ repeatList n v ++ z) ↔
        Bool.xor (Cor3Cmp.eq.eval m n) b_gt = true)) ∧
    (b_eq = b_lt → b_eq ≠ b_gt → ∀ m n, 1 ≤ m → 1 ≤ n →
      (L (u ++ repeatList m x ++ y ++ repeatList n v ++ z) ↔
        Bool.xor (Cor3Cmp.le.eval m n) b_gt = true)) ∧
    (b_eq = b_gt → b_eq ≠ b_lt → ∀ m n, 1 ≤ m → 1 ≤ n →
      (L (u ++ repeatList m x ++ y ++ repeatList n v ++ z) ↔
        Bool.xor (Cor3Cmp.ge.eval m n) b_lt = true)) := by
  refine ⟨fun hgl m n hm hn => ?_, fun hel hne m n hm hn => ?_, fun heg hne m n hm hn => ?_⟩
  · have hne : b_eq ≠ b_gt := by
      rcases hdiff with h | h
      · exact h
      · rw [← hgl] at h; exact h
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · rw [h3 m n hm hlt, ← hgl]; simp [Cor3Cmp.eval, show m ≠ n by omega]
    · rw [h1 m hm]; simp [Cor3Cmp.eval]; cases b_eq <;> cases b_gt <;> simp_all
    · rw [h2 m n hn hgt]; simp [Cor3Cmp.eval, show m ≠ n by omega]
  · rcases lt_trichotomy m n with hlt | rfl | hgt
    · rw [h3 m n hm hlt, ← hel]; simp [Cor3Cmp.eval, Nat.le_of_lt hlt]
      cases b_eq <;> cases b_gt <;> simp_all
    · rw [h1 m hm]; simp [Cor3Cmp.eval]; cases b_eq <;> cases b_gt <;> simp_all
    · rw [h2 m n hn hgt]; simp [Cor3Cmp.eval, show ¬ (m ≤ n) by omega]
  · rcases lt_trichotomy m n with hlt | rfl | hgt
    · rw [h3 m n hm hlt]; simp [Cor3Cmp.eval, show ¬ (n ≤ m) by omega]
    · rw [h1 m hm]; simp [Cor3Cmp.eval]; cases b_eq <;> cases b_lt <;> simp_all
    · rw [h2 m n hn hgt, ← heg]; simp [Cor3Cmp.eval, Nat.le_of_lt hgt]
      cases b_eq <;> cases b_lt <;> simp_all

/-- **Jančar–Šíma Theorem 1**: Every non-regular `JSDPDA` language admits pumping witnesses
`u, x, y, v, z : List α`, polarity `flip : Bool`, and comparator `cmp ∈ {Cor3Cmp.eq, Cor3Cmp.le}`
such that for all `m, n ≥ 1`, `u x^m y v^n z ∈ L ↔ Bool.xor (cmp.eval m n) flip = true`. -/
private theorem thm1_pump_from_clique {Q α Γ : Type} [Fintype Q] [Fintype α] [Fintype Γ]
    (M : JSDPDA Q α Γ) (htot : M.IsTotal) (hbot : M.BotInvariant M.initSym)
    {L : Language α} (hL : ∀ w, w ∈ M.lang ↔ L w)
    (u₀ x₀ u_X z_top : List α) (q_star r₀ : Q) (X_star : Γ) (β₀ δ₀ δ₀_top : List Γ)
    (hβ₀_ne : β₀ ≠ []) (hδ₀_bot : δ₀ = δ₀_top ++ [M.initSym])
    (hu₀_run : M.runStable (M.start, [M.initSym]) u₀ = some (q_star, X_star :: δ₀))
    (hx₀_pow : ∀ k δ, M.runStable (q_star, X_star :: δ) (repeatList k x₀) =
      some (q_star, X_star :: (repeatList k β₀ ++ δ)))
    (hruX_js : M.JSRun (q_star, [X_star]) u_X (r₀, [])) (color : Thm1EdgeColor Q Γ)
    (β_clq : Fin (Fintype.card Q + 3) → Fin (Fintype.card Q + 3) → List Γ)
    (hβ₀_eq : β_clq ⟨0, by omega⟩ ⟨1, by omega⟩ = β₀)
    (hβ_comp : ∀ {a b c : Fin (Fintype.card Q + 3)}, a < b → b < c → β_clq a c = β_clq b c ++ β_clq a b)
    (hcolor_idemp : ∀ p q, color.e0 p = some q → color.e0 q = some q)
    (hcolor_acc : ∀ p q, color.e0 p = some q → color.accInside q = true → color.accInside p = true)
    (hcol_props : ∀ {a b : Fin (Fintype.card Q + 3)}, a < b →
      edgeE0 M (β_clq a b) = color.e0 ∧ edgeAccInside M (β_clq a b) = color.accInside ∧
      (∀ p q, q ∈ color.rNe p ↔ ∃ w : List α, w ≠ [] ∧ M.JSRun (p, β_clq a b) w (q, [])) ∧
      (∀ p q, q ∈ color.rCleanNe p ↔ ∃ w : List α, w ≠ [] ∧ CleanJSRun M (p, β_clq a b) w (q, [])))
    (hztop_diff : ¬ (z_top ∈ M.langFrom
        (r₀, β_clq ⟨1, by omega⟩ ⟨Fintype.card Q + 2, by omega⟩ ++ δ₀) ↔
      z_top ∈ M.langFrom (r₀, β_clq ⟨1, by omega⟩ ⟨Fintype.card Q + 2, by omega⟩ ++ β₀ ++ δ₀))) :
    ∃ (u x y v z : List α) (flip : Bool) (cmp : Cor3Cmp),
      ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
        (L (u ++ repeatList m x ++ y ++ repeatList n v ++ z) ↔
          Bool.xor (cmp.eval m n) flip = true) := by
  let q_card := Fintype.card Q
  have hq_pos : 1 ≤ q_card := Fintype.card_pos_iff.mpr ⟨q_star⟩
  let rest_stk : ∀ k : ℕ, k ≤ q_card + 1 → List Γ := fun k _ =>
    if _ : k < q_card + 1 then β_clq ⟨1, by omega⟩ ⟨q_card + 2 - k, by omega⟩ else []
  have hβ₀_c := hcol_props
    (show (⟨0, by omega⟩ : Fin (q_card + 3)) < ⟨1, by omega⟩ from Fin.mk_lt_mk.mpr Nat.zero_lt_one)
  rw [hβ₀_eq] at hβ₀_c
  have hspine_build : ∀ k (hk : k ≤ q_card + 1),
      ∃ (p : Fin (k + 1) → Q) (z_k : List α),
        p 0 = r₀ ∧
        ¬ (z_k ∈ M.langFrom (p ⟨k, Nat.lt_succ_self k⟩, rest_stk k hk ++ δ₀) ↔
          z_k ∈ M.langFrom (p ⟨k, Nat.lt_succ_self k⟩, rest_stk k hk ++ β₀ ++ δ₀)) ∧
        (∀ t : Fin k, p ⟨t.1 + 1, by omega⟩ ∈ color.rNe (p t.castSucc) ∧
          (t.1 = q_card → z_k = [] → p ⟨t.1 + 1, by omega⟩ ∈ color.rCleanNe (p t.castSucc))) := by
    intro k
    induction k with
    | zero =>
        intro hk
        refine ⟨fun _ => r₀, z_top, rfl, ?_, fun t => Fin.elim0 t⟩
        have h0 : rest_stk 0 hk = β_clq ⟨1, by omega⟩ ⟨Fintype.card Q + 2, by omega⟩ := by
          simp [rest_stk, q_card]
        rw [h0]; exact hztop_diff
    | succ k ih =>
        intro hk
        rcases ih (by omega) with ⟨p_prev, z_k, hp0, hz_prev, hstep_prev⟩
        let a_idx : Fin (q_card + 3) := ⟨q_card + 1 - k, by omega⟩
        let b_idx : Fin (q_card + 3) := ⟨q_card + 2 - k, by omega⟩
        have hab : a_idx < b_idx := Fin.mk_lt_mk.mpr (by omega)
        let E := β_clq a_idx b_idx
        have hrest_split : rest_stk k (by omega) = E ++ rest_stk (k + 1) hk := by
          have hk_lt : k < q_card + 1 := by omega
          by_cases hlt1 : k + 1 < q_card + 1
          · have hlt_a : (⟨1, by omega⟩ : Fin (q_card + 3)) < a_idx :=
              Fin.mk_lt_mk.mpr (by omega)
            have ha_eq : (⟨q_card + 2 - (k + 1), by omega⟩ : Fin (q_card + 3)) = a_idx :=
              Fin.ext (by change q_card + 2 - (k + 1) = q_card + 1 - k; omega)
            simp only [rest_stk, hk_lt, hlt1, ↓reduceDIte, E, ha_eq]
            exact hβ_comp hlt_a hab
          · have hkeq : k = q_card := by omega
            have ha_eq : a_idx = ⟨1, by omega⟩ :=
              Fin.ext (by change q_card + 1 - k = 1; omega)
            have hb_eq : b_idx = ⟨q_card + 2 - k, by omega⟩ := rfl
            simp only [rest_stk, hk_lt, show ¬ (k + 1 < q_card + 1) by omega, ↓reduceDIte,
              List.append_nil, E, ha_eq, hb_eq]
        rw [hrest_split] at hz_prev
        have hE_c := hcol_props hab
        have hrest_c : rest_stk (k + 1) hk = [] ∨
            (edgeE0 M (rest_stk (k + 1) hk) = color.e0 ∧
              edgeAccInside M (rest_stk (k + 1) hk) = color.accInside) := by
          by_cases hlt1 : k + 1 < q_card + 1
          · right; simp only [rest_stk, hlt1, ↓reduceDIte]
            have hc := hcol_props (show (⟨1, by omega⟩ : Fin (q_card + 3)) <
              ⟨q_card + 2 - (k + 1), by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
            exact ⟨hc.1, hc.2.1⟩
          · left; simp [rest_stk, hlt1]
        rcases thm1_color_spine_step M hcolor_idemp hcolor_acc hE_c.1 hE_c.2.1
            hE_c.2.2.1 hE_c.2.2.2 hβ₀_c.1 hβ₀_c.2.1 hrest_c hz_prev with
          ⟨_, u_k, z_next, p_next, hu_ne, hrne, hrcl, hzn_diff⟩
        let p_new : Fin (k + 2) → Q := fun t =>
          if h : t.1 ≤ k then p_prev ⟨t.1, Nat.lt_succ_of_le h⟩ else p_next
        refine ⟨p_new, z_next, ?_, ?_, fun t => ?_⟩
        · simp [p_new]; exact hp0
        · simpa [p_new] using hzn_diff
        · by_cases htk : t.1 < k
          · have hprev := hstep_prev ⟨t.1, htk⟩
            refine ⟨by simpa [p_new, show t.1 ≤ k by omega, show t.1 + 1 ≤ k by omega] using hprev.1,
              fun _ => by omega⟩
          · have hteq : t.1 = k := by omega
            refine ⟨by simpa [p_new, hteq] using hrne, fun _ hz0 => by
              simpa [p_new, hteq] using hrcl hz0⟩
  rcases hspine_build (q_card + 1) le_rfl with ⟨p, z₁, hp0, hz₁_diff, hsteps⟩
  simp only [rest_stk, lt_irrefl, ↓reduceDIte, List.nil_append] at hz₁_diff
  have hpidge : ∃ i j : Fin (q_card + 1), i < j ∧ p ⟨i.1, by omega⟩ = p ⟨j.1, by omega⟩ := by
    let g : Fin (q_card + 1) → Q := fun t => p ⟨t.1, by omega⟩
    have hnot_inj : ¬ Function.Injective g := fun hinj => by
      have := Fintype.card_le_of_injective g hinj; simp only [Fintype.card_fin] at this; omega
    have hex : ∃ a b : Fin (q_card + 1), a ≠ b ∧ g a = g b := by
      by_contra h; push Not at h; exact hnot_inj (fun a b e => by by_contra n; exact h a b n e)
    rcases hex with ⟨a, b, hne, hab⟩
    wlog hlt : a < b generalizing a b
    · exact this b a hne.symm hab.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
    exact ⟨a, b, hlt, hab⟩
  rcases hpidge with ⟨i, j, hij, hij_eq⟩
  let s := p ⟨i.1, by omega⟩
  let q₁ := p ⟨q_card + 1, by omega⟩
  have hseg_range : ∀ (a b : ℕ) (_ : a ≤ b) (_ : b ≤ q_card + 1),
      ∃ w : List α, (a < b → w ≠ []) ∧
        M.JSRun (p ⟨a, by omega⟩, repeatList (b - a) β₀) w (p ⟨b, by omega⟩, []) := by
    intro a b hab hb
    induction b with
    | zero =>
        have ha0 : a = 0 := by omega
        subst ha0
        exact ⟨[], fun h => absurd h (lt_irrefl _), JSDPDA.JSRun.refl _⟩
    | succ b ih =>
        by_cases ha_eq : a = b + 1
        · subst ha_eq; rw [Nat.sub_self]; simp only [repeatList]
          exact ⟨[], fun h => absurd h (lt_irrefl _), JSDPDA.JSRun.refl _⟩
        · rcases ih (by omega) (by omega) with ⟨w_pre, _, hw_pre_run⟩
          rcases (hβ₀_c.2.2.1 (p ⟨b, by omega⟩) (p ⟨b + 1, by omega⟩)).mp
              (hsteps ⟨b, by omega⟩).1 with ⟨w_b, hwb_ne, hwb_run⟩
          refine ⟨w_pre ++ w_b, fun _ hnil => hwb_ne (List.append_eq_nil_iff.mp hnil).2, ?_⟩
          rw [show b + 1 - a = (b - a) + 1 by omega, repeatList_succ_right]
          exact M.jsRun_trans (M.jsRun_stack_lift hw_pre_run β₀) hwb_run
  rcases hseg_range 0 i.1 (Nat.zero_le _) (by omega) with ⟨w_head, _, hw_head_run⟩
  rw [Nat.sub_zero, show p ⟨0, by omega⟩ = r₀ from hp0] at hw_head_run
  rcases hseg_range i.1 j.1 (Nat.le_of_lt hij) (by omega) with ⟨v_loop, hv_ne_fn, hv_run⟩
  have hv_loop_ne : v_loop ≠ [] := hv_ne_fn hij
  let k_loop := j.1 - i.1
  have hk_loop_pos : 1 ≤ k_loop := by omega
  rw [← hij_eq] at hv_run
  change M.JSRun (s, repeatList k_loop β₀) v_loop (s, []) at hv_run
  rcases hseg_range j.1 q_card (by omega) (by omega) with ⟨w_tail_pre, _, hw_tail_pre_run⟩
  have hw_pre_js : M.JSRun (s, repeatList (q_card - j.1) β₀) w_tail_pre (p ⟨q_card, by omega⟩, []) := by
    simpa [s, hij_eq] using hw_tail_pre_run
  have hlast_step : ∃ y_last : List α, y_last ≠ [] ∧
      M.JSRun (p ⟨q_card, by omega⟩, β₀) y_last (q₁, []) ∧
      (z₁ = [] → CleanJSRun M (p ⟨q_card, by omega⟩, β₀) y_last (q₁, [])) := by
    by_cases hz1 : z₁ = []
    · rcases (hβ₀_c.2.2.2 (p ⟨q_card, by omega⟩) q₁).mp
          ((hsteps ⟨q_card, by omega⟩).2 rfl hz1) with ⟨y_last, hy_ne, hy_cl⟩
      exact ⟨y_last, hy_ne, cleanJSRun_to_jsRun hy_cl, fun _ => hy_cl⟩
    · rcases (hβ₀_c.2.2.1 (p ⟨q_card, by omega⟩) q₁).mp
          (hsteps ⟨q_card, by omega⟩).1 with ⟨y_last, hy_ne, hy_js⟩
      exact ⟨y_last, hy_ne, hy_js, fun h => absurd h hz1⟩
  rcases hlast_step with ⟨y_last, hy_last_ne, hy_last_js, hy_last_cl⟩
  let w_tail := w_tail_pre ++ y_last
  let k_end := (q_card + 1) - j.1
  have hw_tail_ne : w_tail ≠ [] := fun hnil => hy_last_ne (List.append_eq_nil_iff.mp hnil).2
  have hz_fin_ne : w_tail ++ z₁ ≠ [] := fun h => hw_tail_ne (List.append_eq_nil_iff.mp h).1
  have hw_tail_mem : ∀ δ : List Γ,
      (w_tail ++ z₁ ∈ M.langFrom (s, repeatList k_end β₀ ++ δ) ↔ z₁ ∈ M.langFrom (q₁, δ)) := by
    intro δ
    rw [show k_end = (q_card - j.1) + 1 by omega, repeatList_succ_right, List.append_assoc]
    dsimp only [w_tail]; rw [List.append_assoc]
    rw [append_mem_langFrom_of_jsRun M (M.jsRun_stack_lift hw_pre_js (β₀ ++ δ))
      (fun hnil => hy_last_ne (List.append_eq_nil_iff.mp hnil).1)]
    by_cases hz1 : z₁ = []
    · subst hz1; simp only [List.append_nil]
      exact append_mem_langFrom_of_cleanJSRun M (cleanJSRun_stack_lift (hy_last_cl rfl) δ)
    · exact append_mem_langFrom_of_jsRun M (M.jsRun_stack_lift hy_last_js δ) hz1
  have hQ_lim_1 : ∀ p q, optPow (edgeE0 M β₀) 1 p = some q → edgeE0 M β₀ q = some q := by
    intro p q hpq; simp only [optPow, optComp] at hpq
    rw [hβ₀_c.1] at hpq ⊢; exact hcolor_idemp p q (by simpa using hpq)
  rcases langFrom_block_eventually_const M hβ₀_ne 1 hQ_lim_1 z₁ q₁ [] with ⟨D₀, hD₀⟩
  let f_raw : ℕ → Bool := fun d => propBool (z₁ ∈ M.langFrom (q₁, repeatList d β₀ ++ δ₀))
  let b_pos := f_raw D₀
  have hf_raw_pos : ∀ d ≥ D₀, f_raw d = b_pos := fun d hd => by
    simp only [f_raw, b_pos]; congr 1; exact propext (by simpa using hD₀ d hd)
  have hf0_ne_f1 : f_raw 0 ≠ f_raw 1 := fun heq => by
    have h0 : f_raw 0 = true ↔ z₁ ∈ M.langFrom (q₁, δ₀) := by
      simpa [f_raw, repeatList] using propBool_eq_true (z₁ ∈ M.langFrom (q₁, repeatList 0 β₀ ++ δ₀))
    have h1 : f_raw 1 = true ↔ z₁ ∈ M.langFrom (q₁, β₀ ++ δ₀) := by
      simpa [f_raw, repeatList] using propBool_eq_true (z₁ ∈ M.langFrom (q₁, repeatList 1 β₀ ++ δ₀))
    rw [← heq] at h1; exact hz₁_diff ⟨fun h => h1.mp (h0.mpr h), fun h => h0.mp (h1.mpr h)⟩
  let S_diff := (Finset.range (max 2 D₀)).filter (fun d => f_raw d ≠ b_pos)
  have hS_ne : S_diff.Nonempty := by
    by_cases h0 : f_raw 0 ≠ b_pos
    · exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h0⟩⟩
    · exact ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        fun h1 => hf0_ne_f1 ((not_ne_iff.mp h0).trans h1.symm)⟩⟩
  let d_last := S_diff.max' hS_ne
  have hd_last_ne : f_raw d_last ≠ b_pos := (Finset.mem_filter.mp (Finset.max'_mem S_diff hS_ne)).2
  have hd_above : ∀ d > d_last, f_raw d = b_pos := fun d hd => by
    by_cases hd_ge : D₀ ≤ d
    · exact hf_raw_pos d hd_ge
    · by_contra hne
      have := Finset.le_max' S_diff d (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hne⟩); omega
  have hbot_eq : repeatList (k_end + d_last) β₀ ++ δ₀ =
      (repeatList (k_end + d_last) β₀ ++ δ₀_top) ++ [M.initSym] := by
    rw [hδ₀_bot, List.append_assoc]
  rcases unary_ultimately_periodic M htot hbot (s₀ := s) (γ₀ := repeatList (k_end + d_last) β₀ ++ δ₀_top)
      v_loop hv_loop_ne (w_tail ++ z₁) with ⟨T_g, P_g, hP_g_pos, hper⟩
  rw [← hbot_eq] at hper
  let P' := P_g * max 1 T_g
  have hP'_pos : 1 ≤ P' := Nat.mul_pos hP_g_pos (by omega)
  let u_fin := u₀ ++ repeatList (i.1 + k_end + d_last) x₀
  let x_fin := repeatList (k_loop * P') x₀
  let y_fin := u_X ++ w_head
  let v_fin := repeatList P' v_loop
  let z_fin := w_tail ++ z₁
  have hreduce_m_n : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
      (L (u_fin ++ repeatList m x_fin ++ y_fin ++ repeatList n v_fin ++ z_fin) ↔
        repeatList (n * P') v_loop ++ w_tail ++ z₁ ∈
          M.langFrom (s, repeatList (m * (k_loop * P') + k_end + d_last) β₀ ++ δ₀)) := fun m n hm hn => by
    rw [← hL]
    have hpref_len : u_fin ++ repeatList m x_fin =
        u₀ ++ repeatList (i.1 + k_end + d_last + m * (k_loop * P')) x₀ := by
      simp only [u_fin, x_fin, repeatList_mul, repeatList_add, List.append_assoc]
    have hrun_ux : M.runStable (M.start, [M.initSym]) (u_fin ++ repeatList m x_fin) =
        some (q_star, X_star :: (repeatList (i.1 + k_end + d_last + m * (k_loop * P')) β₀ ++ δ₀)) := by
      rw [hpref_len, M.runStable_append, hu₀_run]; dsimp only; rw [hx₀_pow]
    have hv_tail_ne : repeatList n v_fin ++ z_fin ≠ [] := fun hnil => by
      have hl := congrArg List.length hnil
      simp only [List.length_append, List.length_nil, v_fin, repeatList_mul, repeatList_length] at hl
      have := Nat.mul_pos (Nat.mul_pos hn hP'_pos) (List.length_pos_of_ne_nil hv_loop_ne); omega
    have hmid_ne : y_fin ++ (repeatList n v_fin ++ z_fin) ≠ [] :=
      fun h => hv_tail_ne (List.append_eq_nil_iff.mp h).2
    have happ1 := M.append_mem_langFrom_iff (M.start, [M.initSym])
      (u_fin ++ repeatList m x_fin) (y_fin ++ (repeatList n v_fin ++ z_fin)) hmid_ne
    rw [hrun_ux] at happ1; simp only [Option.some.injEq, exists_eq_left'] at happ1
    have hrun_uX_w : M.JSRun
        (q_star, [X_star] ++ repeatList (i.1 + k_end + d_last + m * (k_loop * P')) β₀ ++ δ₀)
        y_fin (s, repeatList (m * (k_loop * P') + k_end + d_last) β₀ ++ δ₀) := by
      rw [show i.1 + k_end + d_last + m * (k_loop * P') =
        i.1 + (m * (k_loop * P') + k_end + d_last) by omega, repeatList_add, List.append_assoc]
      have h1 := M.jsRun_stack_lift hruX_js
        (repeatList i.1 β₀ ++ (repeatList (m * (k_loop * P') + k_end + d_last) β₀ ++ δ₀))
      have h2 := M.jsRun_stack_lift hw_head_run
        (repeatList (m * (k_loop * P') + k_end + d_last) β₀ ++ δ₀)
      simpa [y_fin, List.append_assoc] using M.jsRun_trans h1 h2
    have happ2 := append_mem_langFrom_of_jsRun M hrun_uX_w hv_tail_ne
    simp only [List.append_assoc, List.cons_append, List.nil_append] at happ1 happ2 ⊢
    change u_fin ++ (repeatList m x_fin ++ (y_fin ++ (repeatList n v_fin ++ z_fin))) ∈
      M.langFrom (M.start, [M.initSym]) ↔ _
    rw [happ1, happ2]; simp only [v_fin, z_fin, repeatList_mul]
  let b_eq := f_raw d_last
  let b_neg := propBool (repeatList P' v_loop ++ w_tail ++ z₁ ∈
    M.langFrom (s, repeatList (k_end + d_last) β₀ ++ δ₀))
  have h_eq_case : ∀ m, 1 ≤ m →
      (L (u_fin ++ repeatList m x_fin ++ y_fin ++ repeatList m v_fin ++ z_fin) ↔ b_eq = true) := fun m hm => by
    rw [hreduce_m_n m m hm hm]
    rw [show repeatList (m * (k_loop * P') + k_end + d_last) β₀ =
      repeatList (m * P') (repeatList k_loop β₀) ++ repeatList (k_end + d_last) β₀ from by
        rw [repeatList_mul, ← repeatList_add]; congr 1; ring]
    simp only [List.append_assoc]
    rw [append_mem_langFrom_of_jsRun M (M.jsRun_stack_lift (thm1_jsRun_pow M hv_run (m * P')) _) hz_fin_ne]
    simp only [List.nil_append]
    rw [repeatList_add, List.append_assoc, hw_tail_mem]; exact (propBool_eq_true _).symm
  have h_gt_case : ∀ m n, 1 ≤ n → n < m →
      (L (u_fin ++ repeatList m x_fin ++ y_fin ++ repeatList n v_fin ++ z_fin) ↔ b_pos = true) := fun m n hn hlt => by
    rw [hreduce_m_n m n (by omega) hn]
    rw [show repeatList (m * (k_loop * P') + k_end + d_last) β₀ =
      repeatList (n * P') (repeatList k_loop β₀) ++
        repeatList (k_end + (d_last + (m - n) * (k_loop * P'))) β₀ from by
        rw [repeatList_mul, ← repeatList_add]; congr 1
        have hsub : m * (k_loop * P') = n * P' * k_loop + (m - n) * (k_loop * P') := by
          conv_lhs => rw [← Nat.sub_add_cancel (Nat.le_of_lt hlt)]
          rw [Nat.add_mul]; ring
        rw [hsub]; ring]
    simp only [List.append_assoc]
    rw [append_mem_langFrom_of_jsRun M (M.jsRun_stack_lift (thm1_jsRun_pow M hv_run (n * P')) _) hz_fin_ne]
    simp only [List.nil_append]
    rw [repeatList_add, List.append_assoc, hw_tail_mem]
    have hd_lt : d_last < d_last + (m - n) * (k_loop * P') := by
      have := Nat.mul_pos (show 1 ≤ m - n by omega) (Nat.mul_pos hk_loop_pos hP'_pos); omega
    rw [← hd_above (d_last + (m - n) * (k_loop * P')) hd_lt]; exact (propBool_eq_true _).symm
  have h_lt_case : ∀ m n, 1 ≤ m → m < n →
      (L (u_fin ++ repeatList m x_fin ++ y_fin ++ repeatList n v_fin ++ z_fin) ↔ b_neg = true) := fun m n hm hlt => by
    rw [hreduce_m_n m n hm (by omega)]
    rw [show repeatList (m * (k_loop * P') + k_end + d_last) β₀ =
      repeatList (m * P') (repeatList k_loop β₀) ++ repeatList (k_end + d_last) β₀ from by
        rw [repeatList_mul, ← repeatList_add]; congr 1; ring]
    rw [show repeatList (n * P') v_loop =
      repeatList (m * P') v_loop ++ repeatList ((n - m) * P') v_loop from by
        rw [← repeatList_add]; congr 1; rw [← Nat.add_mul, Nat.add_sub_cancel' (Nat.le_of_lt hlt)]]
    simp only [List.append_assoc]
    have hv_tail2 : repeatList ((n - m) * P') v_loop ++ (w_tail ++ z₁) ≠ [] :=
      fun hnil => hw_tail_ne (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp hnil).2).1
    rw [append_mem_langFrom_of_jsRun M (M.jsRun_stack_lift (thm1_jsRun_pow M hv_run (m * P')) _) hv_tail2]
    simp only [List.nil_append]
    have hper_mul : ∀ k : ℕ, repeatList (P' + k * P_g) v_loop ++ (w_tail ++ z₁) ∈
        M.langFrom (s, repeatList (k_end + d_last) β₀ ++ δ₀) ↔
        repeatList P' v_loop ++ (w_tail ++ z₁) ∈
          M.langFrom (s, repeatList (k_end + d_last) β₀ ++ δ₀) := fun k => by
      induction k with
      | zero => simp
      | succ k ih =>
          have hge : T_g ≤ P' + k * P_g := by
            by_cases ht : T_g = 0
            · omega
            · have : max 1 T_g = T_g := Nat.max_eq_right (by omega)
              have h1 : T_g ≤ P_g * T_g := Nat.le_mul_of_pos_left T_g hP_g_pos
              simp only [P', this]; omega
          rw [Nat.succ_mul, ← Nat.add_assoc, ← ih]; exact hper (P' + k * P_g) hge
    have hk_eq : (n - m) * P' = P' + ((n - m - 1) * max 1 T_g) * P_g := by
      have : (n - m) * P' = (n - m - 1 + 1) * P' := by congr 1; omega
      rw [this, Nat.add_mul, Nat.one_mul]; simp only [P']; ring
    rw [← List.append_assoc _ w_tail z₁, hk_eq, List.append_assoc _ w_tail z₁,
      hper_mul ((n - m - 1) * max 1 T_g), ← List.append_assoc _ w_tail z₁]
    exact (propBool_eq_true _).symm
  have h5 := lemma_5_shift u_fin x_fin y_fin v_fin z_fin b_eq b_pos b_neg
    (Or.inl hd_last_ne) h_eq_case h_gt_case h_lt_case
  by_cases hgp : b_pos = b_neg
  · exact ⟨u_fin, x_fin, y_fin, v_fin, z_fin, b_pos, Cor3Cmp.eq, h5.1 hgp⟩
  · have h_eq_neg : b_eq = b_neg := by
      change b_eq ≠ b_pos at hd_last_ne
      generalize hb1 : b_eq = b1; generalize hb2 : b_pos = b2; generalize hb3 : b_neg = b3
      rw [hb1, hb2] at hd_last_ne; rw [hb2, hb3] at hgp
      cases b1 <;> cases b2 <;> cases b3 <;> simp_all
    exact ⟨u_fin, x_fin, y_fin, v_fin, z_fin, b_pos, Cor3Cmp.le, h5.2.1 h_eq_neg hd_last_ne⟩

/-- **Jančar–Šíma Theorem 1**: Every non-regular `JSDPDA` language admits pumping witnesses
`u, x, y, v, z : List α`, polarity `flip : Bool`, and comparator `cmp ∈ {Cor3Cmp.eq, Cor3Cmp.le}`
such that for all `m, n ≥ 1`, `u x^m y v^n z ∈ L ↔ Bool.xor (cmp.eval m n) flip = true`. -/
theorem jancar_sima_thm1 {Q α Γ : Type} [Fintype Q] [Fintype α] [Fintype Γ]
    (M : JSDPDA Q α Γ) (htot : M.IsTotal) (hbot : M.BotInvariant M.initSym)
    {L : Language α} (hNReg : ¬ Language.IsRegular L)
    (hL : ∀ w, w ∈ M.lang ↔ L w) :
    ∃ (u x y v z : List α) (flip : Bool) (cmp : Cor3Cmp),
      ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
        (L (u ++ repeatList m x ++ y ++ repeatList n v ++ z) ↔
          Bool.xor (cmp.eval m n) flip = true) := by
  let _ := Classical.decEq Q
  let _ := Classical.decEq Γ
  let _ : DecidableEq (Thm1EdgeColor Q Γ) := Classical.decEq _
  let _ : Nonempty (Thm1EdgeColor Q Γ) :=
    ⟨edgeColorOf M (M.start, M.initSym) (M.start, M.initSym) []⟩
  let q_card := Fintype.card Q
  have hq_pos : 1 ≤ q_card := Fintype.card_pos_iff.mpr ⟨M.start⟩
  rcases ramseyClique (C := Thm1EdgeColor Q Γ) (q_card + 3) with ⟨N_clq, hramsey⟩
  let H := 1 + (N_clq + 1) * stepInc M
  rcases exists_tall_mnMinimal hNReg M htot hbot hL H with ⟨W, hWmin, hWH⟩
  rcases extract_suffix_minima M htot hbot W (N_clq + 1) hWH with
    ⟨idx_raw, hidx_raw_strict, hidx_raw_le, hidx_raw_min⟩
  let idx : Fin N_clq → ℕ := fun i => idx_raw i.succ
  have hidx_strict : StrictMono idx := fun a b hab => hidx_raw_strict (Fin.succ_lt_succ_iff.mpr hab)
  have hidx_le : ∀ i, idx i ≤ W.length := fun i => hidx_raw_le i.succ
  have hidx_min : ∀ (i : Fin N_clq) (j : ℕ), idx i < j → j ≤ W.length →
      (cfgOf M htot hbot (W.take (idx i))).2.length <
        (cfgOf M htot hbot (W.take j)).2.length :=
    fun i j hj1 hj2 => hidx_raw_min i.succ j hj1 hj2
  let ci_of : Fin N_clq → JSConfig Q Γ := fun i => cfgOf M htot hbot (W.take (idx i))
  let X_of : Fin N_clq → Γ := fun i =>
    (ci_of i).2.head (List.ne_nil_of_length_pos (cfgOf_one_le_length M htot hbot _))
  let tail_of : Fin N_clq → List Γ := fun i => (ci_of i).2.tail
  let seg := fun i j (h : i < j) =>
    (thm1_extract_clique_seg M htot hbot W idx hidx_strict hidx_le hidx_min h).2
  let β_seg : Fin N_clq → Fin N_clq → List Γ := fun i j =>
    if h : i < j then Classical.choose (seg i j h) else []
  let u_seg : Fin N_clq → Fin N_clq → List α := fun i j => (W.take (idx j)).drop (idx i)
  have hβ_spec : ∀ {i j : Fin N_clq} (hij : i < j),
      β_seg i j ≠ [] ∧ M.IsStable ((ci_of j).1, X_of j :: β_seg i j) ∧
      M.runStable ((ci_of i).1, [X_of i]) (u_seg i j) = some ((ci_of j).1, X_of j :: β_seg i j) ∧
      (ci_of j).2 = (X_of j :: β_seg i j) ++ tail_of i ∧
      (∀ δ : List Γ, M.runStable ((ci_of i).1, X_of i :: δ) (u_seg i j) =
        some ((ci_of j).1, (X_of j :: β_seg i j) ++ δ)) ∧
      (∀ r, 1 ≤ r → r ≤ (u_seg i j).length →
        ∃ c_r, M.runStable ((ci_of i).1, [X_of i]) ((u_seg i j).take r) = some c_r ∧
          c_r.2 ≠ []) := fun {i j} hij => by
    simp only [β_seg, hij, ↓reduceDIte, u_seg]; exact Classical.choose_spec (seg i j hij)
  have hβ_comp : ∀ {i j k : Fin N_clq}, i < j → j < k → β_seg i k = β_seg j k ++ β_seg i j := by
    intro i j k hij hjk
    rcases hβ_spec hij with ⟨_, _, hrun_ij, _, _, _⟩
    rcases hβ_spec hjk with ⟨_, _, _, _, hlift_jk_all, _⟩
    rcases hβ_spec (lt_trans hij hjk) with ⟨_, _, hrun_ik, _, _, _⟩
    have hu_comp : u_seg i j ++ u_seg j k = u_seg i k := by
      simp only [u_seg]
      have h1 : (W.take (idx j)).drop (idx i) = ((W.take (idx k)).take (idx j)).drop (idx i) := by
        rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt (hidx_strict hjk))]
      rw [h1, List.drop_take, show List.take (idx j - idx i) ((W.take (idx k)).drop (idx i)) ++
        List.drop (idx j) (W.take (idx k)) = (W.take (idx k)).drop (idx i) from by
        have := List.take_append_drop (idx j - idx i) ((W.take (idx k)).drop (idx i))
        rwa [List.drop_drop, show idx i + (idx j - idx i) = idx j by have := hidx_strict hij; omega] at this]
    have hcomp_run := M.runStable_append ((ci_of i).1, [X_of i]) (u_seg i j) (u_seg j k)
    rw [hu_comp, hrun_ik, hrun_ij] at hcomp_run; dsimp only at hcomp_run
    rw [hlift_jk_all (β_seg i j), Option.some.injEq, Prod.mk.injEq, List.cons_append,
      List.cons.injEq] at hcomp_run
    exact hcomp_run.2.2
  let col : Fin N_clq → Fin N_clq → Thm1EdgeColor Q Γ := fun i j =>
    if _ : i < j then edgeColorOf M ((ci_of i).1, X_of i) ((ci_of j).1, X_of j) (β_seg i j)
    else edgeColorOf M (M.start, M.initSym) (M.start, M.initSym) []
  rcases hramsey col with ⟨color, f, hf_strict, hf_mono⟩
  have hcol_eq : ∀ {a b : Fin (q_card + 3)}, a < b →
      edgeColorOf M ((ci_of (f a)).1, X_of (f a)) ((ci_of (f b)).1, X_of (f b)) (β_seg (f a) (f b)) =
        color := fun {a b} hab => by simpa [col, hf_strict hab] using hf_mono a b hab
  let q_star := color.src.1
  let X_star := color.src.2
  have hnode_eq : ∀ a : Fin (q_card + 3), (ci_of (f a)).1 = q_star ∧ X_of (f a) = X_star := by
    intro a
    have ha_isLt : a.1 < q_card + 3 := a.isLt
    by_cases ha : a.1 < q_card + 2
    · have hlt : a < (⟨a.1 + 1, by omega⟩ : Fin (q_card + 3)) :=
        Fin.mk_lt_mk.mpr (Nat.lt_succ_self a.1)
      exact Prod.ext_iff.mp (congrArg Thm1EdgeColor.src (hcol_eq hlt))
    · have hlt0 : (⟨0, by omega⟩ : Fin (q_card + 3)) < a := Fin.mk_lt_mk.mpr (by omega)
      have hlt01 : (⟨0, by omega⟩ : Fin (q_card + 3)) < ⟨1, by omega⟩ := Fin.mk_lt_mk.mpr Nat.zero_lt_one
      have hlt12 : (⟨1, by omega⟩ : Fin (q_card + 3)) < ⟨2, by omega⟩ := Fin.mk_lt_mk.mpr Nat.one_lt_two
      have he_02 := congrArg Thm1EdgeColor.dst (hcol_eq hlt0)
      have he_01 := congrArg Thm1EdgeColor.dst (hcol_eq hlt01)
      have he_12 := congrArg Thm1EdgeColor.src (hcol_eq hlt12)
      rw [he_01.symm.trans he_12] at he_02
      exact Prod.ext_iff.mp he_02
  let f₀ : Fin (q_card + 3) := ⟨0, by omega⟩
  let f₁ : Fin (q_card + 3) := ⟨1, by omega⟩
  let f_last : Fin (q_card + 3) := ⟨q_card + 2, by omega⟩
  let g₀ : Fin N_clq := f f₀
  let g₁ : Fin N_clq := f f₁
  let g_last : Fin N_clq := f f_last
  let u₀ := W.take (idx g₀)
  let δ₀ := tail_of g₀
  let x₀ := u_seg g₀ g₁
  let β₀ := β_seg g₀ g₁
  have hg₀₁ : g₀ < g₁ := hf_strict (Fin.mk_lt_mk.mpr Nat.zero_lt_one)
  have hg₁_last : g₁ < g_last := hf_strict (Fin.mk_lt_mk.mpr (by omega))
  have hβ₀_spec := hβ_spec hg₀₁
  have hx₀_ne : x₀ ≠ [] :=
    (thm1_extract_clique_seg M htot hbot W idx hidx_strict hidx_le hidx_min hg₀₁).1
  have hcons0 : (ci_of g₀).2 = X_of g₀ :: δ₀ :=
    (List.cons_head_tail (List.ne_nil_of_length_pos (cfgOf_one_le_length M htot hbot _))).symm
  have hst_X : M.IsStable (q_star, [X_star]) := by
    have hst_c0 := cfgOf_isStable M htot hbot u₀
    rcases hnode_eq f₀ with ⟨hq0, hX0⟩
    change M.IsStable ((ci_of g₀).1, (ci_of g₀).2) at hst_c0
    rw [hcons0] at hst_c0
    change M.IsStable ((ci_of (f f₀)).1, X_of (f f₀) :: δ₀) at hst_c0
    rw [hq0, hX0] at hst_c0; exact hst_c0
  have hc0 : ci_of g₀ = (q_star, X_star :: δ₀) := by
    rw [← (hnode_eq f₀).1, ← (hnode_eq f₀).2]; exact Prod.ext rfl hcons0
  have hu₀_run : M.runStable (M.start, [M.initSym]) u₀ = some (q_star, X_star :: δ₀) := by
    rw [runStable_cfgOf M htot hbot u₀]; exact congrArg some hc0
  have hδ₀_bot : ∃ δ₀_top : List Γ, δ₀ = δ₀_top ++ [M.initSym] := by
    rcases cfgOf_bot_tail M htot hbot u₀ with ⟨α₀', hα₀'⟩
    change (ci_of g₀).2 = α₀' ++ [M.initSym] at hα₀'
    have hlen_gt := hidx_raw_min 0 (idx g₀) (hidx_raw_strict (Fin.succ_pos g₀)) (hidx_le g₀)
    change (cfgOf M htot hbot (W.take (idx_raw 0))).2.length < (ci_of g₀).2.length at hlen_gt
    have hlen1 := cfgOf_one_le_length M htot hbot (W.take (idx_raw 0))
    have hlen_α : α₀'.length + 1 = (ci_of g₀).2.length := by rw [hα₀']; simp
    cases hα_eq : α₀' with
    | nil => rw [hα_eq] at hlen_α; simp at hlen_α; omega
    | cons X_hd δ₀_top =>
        rw [hα_eq, List.cons_append, hcons0, List.cons.injEq] at hα₀'
        exact ⟨δ₀_top, hα₀'.2⟩
  rcases hδ₀_bot with ⟨δ₀_top, hδ₀_bot_eq⟩
  have hx₀_lift : ∀ δ : List Γ,
      M.runStable (q_star, X_star :: δ) x₀ = some (q_star, X_star :: (β₀ ++ δ)) := fun δ => by
    rcases hnode_eq f₀ with ⟨hq0, hX0⟩; rcases hnode_eq f₁ with ⟨hq1, hX1⟩
    simpa [x₀, β₀, g₀, g₁, hq0, hX0, hq1, hX1, List.cons_append] using hβ₀_spec.2.2.2.2.1 δ
  let u_mid := u_seg g₁ g_last
  let β_mid := β_seg g₁ g_last
  have hβ_mid_spec := hβ_spec hg₁_last
  have hum_ne : u_mid ≠ [] :=
    (thm1_extract_clique_seg M htot hbot W idx hidx_strict hidx_le hidx_min hg₁_last).1
  have hum_lift : ∀ δ : List Γ,
      M.runStable (q_star, X_star :: δ) u_mid = some (q_star, X_star :: (β_mid ++ δ)) := fun δ => by
    rcases hnode_eq f₁ with ⟨hq1, hX1⟩; rcases hnode_eq f_last with ⟨hql, hXl⟩
    simpa [u_mid, β_mid, g₁, g_last, hq1, hX1, hql, hXl, List.cons_append] using
      hβ_mid_spec.2.2.2.2.1 δ
  let W_cut := u₀ ++ u_mid
  let W_full := W.take (idx g_last)
  have hW_full_eq : W_full = u₀ ++ x₀ ++ u_mid := by
    simp only [W_full, u₀, x₀, u_mid, u_seg]
    rw [show W.take (idx g₀) ++ (W.take (idx g₁)).drop (idx g₀) = W.take (idx g₁) by
      simpa [List.take_take, Nat.min_eq_left (Nat.le_of_lt (hidx_strict hg₀₁))] using
        List.take_append_drop (idx g₀) (W.take (idx g₁))]
    simpa [List.take_take, Nat.min_eq_left (Nat.le_of_lt (hidx_strict hg₁_last))] using
      (List.take_append_drop (idx g₁) (W.take (idx g_last))).symm
  have hWfull_min : IsMNMinimal L W_full := isMNMinimal_take hWmin (idx g_last)
  have hlen_cut_lt : W_cut.length < W_full.length := by
    rw [hW_full_eq]; simp only [W_cut, List.length_append]
    have := List.length_pos_of_ne_nil hx₀_ne; omega
  have hnot_equiv : ¬ MNequiv L W_cut W_full := hWfull_min W_cut hlen_cut_lt
  rcases (by by_contra h; push Not at h; exact hnot_equiv h :
      ∃ z₀ : List α, ¬ (L (W_cut ++ z₀) ↔ L (W_full ++ z₀))) with ⟨z₀, hz₀_diff⟩
  have hrun_cut : M.runStable (M.start, [M.initSym]) W_cut =
      some (q_star, X_star :: (β_mid ++ δ₀)) := by
    rw [show W_cut = u₀ ++ u_mid from rfl, M.runStable_append, hu₀_run]; dsimp only; rw [hum_lift]
  have hrun_full : M.runStable (M.start, [M.initSym]) W_full =
      some (q_star, X_star :: (β_mid ++ β₀ ++ δ₀)) := by
    rw [hW_full_eq, M.runStable_append, M.runStable_append, hu₀_run]
    dsimp only; rw [hx₀_lift]; dsimp only; rw [hum_lift]; simp [List.append_assoc]
  have hz₀_ne : z₀ ≠ [] := fun hnil => by
    subst hnil; simp only [List.append_nil] at hz₀_diff; rw [← hL W_cut, ← hL W_full] at hz₀_diff
    have hum_lift_strong := langFrom_lift_strong M u_mid q_star [X_star] hst_X (List.cons_ne_nil _ _)
      (fun r hr1 hr2 => by
        rcases hnode_eq f₁ with ⟨hq1, hX1⟩
        simpa [u_mid, g₁, hq1, hX1] using hβ_mid_spec.2.2.2.2.2 r hr1 hr2)
    have h1 := M.append_mem_langFrom_iff (M.start, [M.initSym]) u₀ u_mid hum_ne
    have h2a := M.append_mem_langFrom_iff (M.start, [M.initSym]) u₀ (x₀ ++ u_mid)
      (fun h => hum_ne (List.append_eq_nil_iff.mp h).2)
    have h2b := M.append_mem_langFrom_iff (q_star, X_star :: δ₀) x₀ u_mid hum_ne
    rw [hu₀_run] at h1 h2a; rw [hx₀_lift] at h2b
    simp only [Option.some.injEq, exists_eq_left'] at h1 h2a h2b
    have hfull_eq : W_full ∈ M.langFrom (M.start, [M.initSym]) ↔ u_mid ∈ M.langFrom (q_star, [X_star]) := by
      rw [hW_full_eq, List.append_assoc]; exact h2a.trans (h2b.trans (hum_lift_strong (β₀ ++ δ₀)))
    exact hz₀_diff ((h1.trans (hum_lift_strong δ₀)).trans hfull_eq.symm)
  rw [← hL (W_cut ++ z₀), ← hL (W_full ++ z₀)] at hz₀_diff
  have hmem_cut := M.append_mem_langFrom_iff (M.start, [M.initSym]) W_cut z₀ hz₀_ne
  have hmem_full := M.append_mem_langFrom_iff (M.start, [M.initSym]) W_full z₀ hz₀_ne
  rw [hrun_cut] at hmem_cut; rw [hrun_full] at hmem_full
  simp only [Option.some.injEq, exists_eq_left'] at hmem_cut hmem_full
  have hz₀_lang : ¬ (z₀ ∈ M.langFrom (q_star, [X_star] ++ (β_mid ++ δ₀)) ↔
      z₀ ∈ M.langFrom (q_star, [X_star] ++ (β_mid ++ β₀ ++ δ₀))) := by
    have hz' : ¬ (W_cut ++ z₀ ∈ M.langFrom (M.start, [M.initSym]) ↔
        W_full ++ z₀ ∈ M.langFrom (M.start, [M.initSym])) := hz₀_diff
    simpa only [List.cons_append, List.nil_append, ← hmem_cut, ← hmem_full] using hz'
  rcases langFrom_distinguish_exit_clean M hz₀_lang with ⟨u_X, z_top, r₀, _, hruX_js, _, hztop_diff⟩
  have hcolor_idemp : (∀ p q, color.e0 p = some q → color.e0 q = some q) ∧
      (∀ p q, color.e0 p = some q → color.accInside q = true → color.accInside p = true) := by
    have h01 : (⟨0, by omega⟩ : Fin (q_card + 3)) < ⟨1, by omega⟩ := Fin.mk_lt_mk.mpr Nat.zero_lt_one
    have h12 : (⟨1, by omega⟩ : Fin (q_card + 3)) < ⟨2, by omega⟩ := Fin.mk_lt_mk.mpr Nat.one_lt_two
    have hc01 := hcol_eq h01; have hc12 := hcol_eq h12
    have hc02 := hcol_eq (show (⟨0, by omega⟩ : Fin (q_card + 3)) < ⟨2, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
    have ⟨h1, h2⟩ := thm1_clique_e0_acc_mono M (hβ_comp (hf_strict h01) (hf_strict h12))
      ((congrArg Thm1EdgeColor.e0 hc01).trans (congrArg Thm1EdgeColor.e0 hc02).symm)
      ((congrArg Thm1EdgeColor.e0 hc12).trans (congrArg Thm1EdgeColor.e0 hc02).symm)
      ((congrArg Thm1EdgeColor.accInside hc01).trans (congrArg Thm1EdgeColor.accInside hc02).symm)
    have hc02_e0 : edgeE0 M (β_seg (f ⟨0, by omega⟩) (f ⟨2, by omega⟩)) = color.e0 :=
      congrArg Thm1EdgeColor.e0 hc02
    have hc02_acc : edgeAccInside M (β_seg (f ⟨0, by omega⟩) (f ⟨2, by omega⟩)) = color.accInside :=
      congrArg Thm1EdgeColor.accInside hc02
    rw [hc02_e0] at h1; rw [hc02_e0, hc02_acc] at h2; exact ⟨h1, h2⟩
  have hcol_props : ∀ {a b : Fin (q_card + 3)}, a < b →
      edgeE0 M (β_seg (f a) (f b)) = color.e0 ∧
      edgeAccInside M (β_seg (f a) (f b)) = color.accInside ∧
      (∀ p q, q ∈ color.rNe p ↔ ∃ w : List α, w ≠ [] ∧ M.JSRun (p, β_seg (f a) (f b)) w (q, [])) ∧
      (∀ p q, q ∈ color.rCleanNe p ↔
        ∃ w : List α, w ≠ [] ∧ CleanJSRun M (p, β_seg (f a) (f b)) w (q, [])) := fun {a b} hab => by
    have hc := hcol_eq hab
    refine ⟨congrArg Thm1EdgeColor.e0 hc, congrArg Thm1EdgeColor.accInside hc, ?_, ?_⟩
    · intro p q; rw [← congrArg Thm1EdgeColor.rNe hc]; simp [edgeColorOf]
    · intro p q; rw [← congrArg Thm1EdgeColor.rCleanNe hc]; simp [edgeColorOf]
  exact thm1_pump_from_clique M htot hbot hL u₀ x₀ u_X z_top q_star r₀ X_star β₀ δ₀ δ₀_top
    hβ₀_spec.1 hδ₀_bot_eq hu₀_run (thm1_runStable_ne_nil_pow M hst_X hx₀_lift) hruX_js
    color (fun a b => β_seg (f a) (f b)) rfl
    (fun hab hbc => hβ_comp (hf_strict hab) (hf_strict hbc))
    hcolor_idemp.1 hcolor_idemp.2 hcol_props hztop_diff

/-- **Jančar–Šíma Corollary 3**: Every non-regular `GJLZ24.IsDCFL` language reduces to `L_hash`
via a 3-state partial (and 4-state total) sequential Mealy transducer. -/
theorem cor3_of_gjlz24_isDCFL_not_isRegular {α : Type} [Fintype α] [DecidableEq α]
    {L : Language α} (hDCFL : GJLZ24.IsDCFL L) (hNReg : ¬ Language.IsRegular L) :
    PartialMealyTTReduces L_hash L ∧ MealyTTReduces L_hash L := by
  rcases gjlz24_isDCFL_to_totalJSDPDA hDCFL with ⟨Q, Γ, hQ, hΓ, hQd, hΓd, M, htot, hbot, hL⟩
  rcases jancar_sima_thm1 M htot hbot hNReg hL with ⟨u, x, y, v, z, flip, cmp, hpump⟩
  exact cor3_reduces u y x v z flip cmp hpump
end PumpingBridge
