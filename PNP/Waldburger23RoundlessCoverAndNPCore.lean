/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Waldburger23SharedMemoryCore

/-!
# Roundless Shared-Memory NP/PTIME Coverability Core (Waldburger 2023, Section 3)

Formalizes the roundless decision problems (`COVER`, `TARGET`, `DNF-PRP`, `PRP`), Remark 3
(`COVER -> TARGET` via joker symbol), Proposition 8 (`NP`-completeness with repaired
`4 * |Q| + dim` certificates and `3-SAT -> COVER`), Proposition 10 (`dim = 1` uninitialized `PRP`
`NP`-hardness), and Proposition 11(a–b) (uninitialized saturation, fixed-`dim` first-write-order
saturation, and inlined `0`-BB `BMSW22 Lemmas 16–17` roundless execution merging) from:
- Nicolas Waldburger, *"Checking Presence Reachability Properties on Parameterized Shared-Memory
  Systems"*, *48th MFCS 2023*, LIPIcs Vol. 272, Art. 88 (`doi:10.4230/LIPIcs.MFCS.2023.88`);
  extended version `arXiv:2306.17476v2` (Section 3, Appendix A.3).
- Nathalie Bertrand, Nicolas Markey, Ocan Sankur, and Nicolas Waldburger (*ICALP 2022*,
  LIPIcs Vol. 229, Art. 113, `Lemmas 16–17`).

This module has zero `Mathlib` imports and imports strictly from `PNP.Waldburger23SharedMemoryCore`.
-/

set_option autoImplicit false

namespace PNP.Waldburger23RoundlessCoverAndNPCore

open PNP.Waldburger23SharedMemoryCore
open PNP.GayMP24CAMPBroadcastCore

/-! ## Section 0: Finite Boolean Fixpoint and Execution Utilities -/

section FixpointHelpers

/-- Number of `true` entries of a Boolean predicate on `Fin n`. -/
def boolCount {n : Nat} (S : Fin n → Bool) : Nat := ((List.finRange n).filter S).length

/-- `boolCount S` is at most `n`. -/
theorem boolCount_le {n : Nat} (S : Fin n → Bool) : boolCount S ≤ n := by
  simpa [boolCount, List.length_finRange] using List.length_filter_le S (List.finRange n)

/-- Strict pointwise growth strictly increases `boolCount`. -/
theorem boolCount_lt_of_strict {n : Nat} {S T : Fin n → Bool}
    (hle : ∀ q, S q = true → T q = true) {q₀ : Fin n} (hs : S q₀ = false) (ht : T q₀ = true) :
    boolCount S < boolCount T := by
  suffices ∀ l : List (Fin n), l.Nodup → q₀ ∈ l → (l.filter S).length < (l.filter T).length from
    this (List.finRange n) (List.nodup_finRange n) (List.mem_finRange q₀)
  intro l hnd hmem
  induction l with
  | nil => cases hmem
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd; simp only [List.filter_cons]
    have hmono := length_filter_mono (l := xs) (fun y _ hy => hle y hy)
    rcases List.mem_cons.1 hmem with rfl | hxs
    · simp only [hs, Bool.false_eq_true, ↓reduceIte, ht, List.length_cons]; omega
    · have hlt := ih hnd.2 hxs
      cases hsx : S x
      · cases T x <;> simp <;> omega
      · simp [hle x hsx]; omega

/-- Any inflationary operator on `Fin n → Bool` reaches a fixpoint within `n` iterations. -/
theorem boolFun_repeat_fixpoint {n : Nat} (F : (Fin n → Bool) → (Fin n → Bool))
    (hinf : ∀ S q, S q = true → F S q = true) (S₀ : Fin n → Bool) :
    F (Nat.repeat F n S₀) = Nat.repeat F n S₀ := by
  have hle : ∀ k, boolCount S₀ + k ≤ boolCount (Nat.repeat F k S₀) ∨
      F (Nat.repeat F k S₀) = Nat.repeat F k S₀ := by
    intro k
    induction k with
    | zero => exact Or.inl (Nat.le_refl _)
    | succ k ih =>
      rcases ih with hcnt | hfix
      · by_cases hEq : F (Nat.repeat F k S₀) = Nat.repeat F k S₀
        · right; change F (F _) = F _; rw [hEq]; exact hEq
        · left
          have hstrict : ∃ q, Nat.repeat F k S₀ q = false ∧ F (Nat.repeat F k S₀) q = true := by
            apply Classical.byContradiction; intro hno; apply hEq; funext q
            cases hq : Nat.repeat F k S₀ q
            · cases hfq : F (Nat.repeat F k S₀) q
              · rfl
              · exact False.elim (hno ⟨q, hq, hfq⟩)
            · exact hinf _ q hq
          obtain ⟨q₀, h0, h1⟩ := hstrict
          have hlt := boolCount_lt_of_strict (hinf (Nat.repeat F k S₀)) h0 h1
          change boolCount S₀ + (k + 1) ≤ boolCount (F (Nat.repeat F k S₀)); omega
      · right; change F (F _) = F _; rw [hfix]; exact hfix
  rcases hle n with hcnt | hfix
  · have hmax := boolCount_le (Nat.repeat F n S₀)
    have hAll : ∀ q, Nat.repeat F n S₀ q = true := fun q => by
      cases hq : Nat.repeat F n S₀ q with
      | true => rfl
      | false =>
        have hlt := boolCount_lt_of_strict (T := fun _ => true) (fun _ _ => rfl) hq rfl
        have hfull : boolCount (fun _ : Fin n => true) = n := by
          unfold boolCount; rw [length_filter_all (fun _ _ => rfl), List.length_finRange]
        omega
    funext q; rw [hAll q, hinf _ q (hAll q)]
  · exact hfix

/-- Any deflationary operator on `Fin n → Bool` reaches a fixpoint within `n` iterations. -/
theorem boolFun_repeat_defl_fixpoint {n : Nat} (F : (Fin n → Bool) → (Fin n → Bool))
    (hdefl : ∀ S q, F S q = true → S q = true) (S₀ : Fin n → Bool) :
    F (Nat.repeat F n S₀) = Nat.repeat F n S₀ := by
  let G (B : Fin n → Bool) : Fin n → Bool := fun q => !(F (fun x => !(B x)) q)
  have hinf : ∀ B q, B q = true → G B q = true := fun B q hB => by
    simp only [G, Bool.not_eq_true']
    cases h : F (fun x => !B x) q
    · rfl
    · have := hdefl _ q h; simp [hB] at this
  have hfix := boolFun_repeat_fixpoint G hinf (fun x => !(S₀ x))
  have hdual : ∀ k, Nat.repeat G k (fun x => !(S₀ x)) = fun q => !(Nat.repeat F k S₀ q) := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      funext q; change G (Nat.repeat G k _) q = !(F (Nat.repeat F k S₀) q)
      rw [ih]; simp [G]
  rw [hdual n] at hfix
  funext q
  have h1 := congrFun hfix q
  simp only [G, Bool.not_not] at h1
  cases h2 : F (Nat.repeat F n S₀) q <;> cases h3 : Nat.repeat F n S₀ q <;> simp_all

/-- Inflationary iteration preserves `S₀ ⊆ Nat.repeat F k S₀`. -/
theorem boolFun_repeat_mono_init {n : Nat} (F : (Fin n → Bool) → (Fin n → Bool))
    (hinf : ∀ S q, S q = true → F S q = true) (S₀ : Fin n → Bool) (k : Nat) :
    ∀ q, S₀ q = true → Nat.repeat F k S₀ q = true := by
  induction k with
  | zero => intro _ h; exact h
  | succ k ih => intro q h; exact hinf _ q (ih q h)

/-- Convert an abstract execution into a non-deserting execution with the same moves. -/
def sysNonDesert {Loc Reg Data : Type} (ρ : List (RegMove Loc Reg Data × Bool)) :
    List (RegMove Loc Reg Data × Bool) := ρ.map (fun e => (e.1, false))

/-- Non-deserting execution preserves validity, monotonically grows support, and keeps exact data. -/
theorem sysNonDesert_sim {Loc Reg Data : Type} [DecidableEq Loc] [DecidableEq Reg]
    {Allowed : RegMove Loc Reg Data → Prop} {σ₁ σ₂ : AbstractCfg Loc Reg Data}
    {ρ : List (RegMove Loc Reg Data × Bool)}
    (hst : ∀ q, σ₁.st q = true → σ₂.st q = true) (hdata : σ₁.data = σ₂.data)
    (hv : sysExecValid Allowed σ₁ ρ) :
    sysExecValid Allowed σ₂ (sysNonDesert ρ) ∧
    (∀ q, (sysRunFrom σ₁ ρ).st q = true → (sysRunFrom σ₂ (sysNonDesert ρ)).st q = true) ∧
    (∀ q, σ₂.st q = true → (sysRunFrom σ₂ (sysNonDesert ρ)).st q = true) ∧
    (sysRunFrom σ₂ (sysNonDesert ρ)).data = (sysRunFrom σ₁ ρ).data := by
  induction ρ generalizing σ₁ σ₂ with
  | nil => exact ⟨trivial, hst, fun _ h => h, hdata.symm⟩
  | cons e rest ih =>
    rcases e with ⟨m, b⟩; rcases hv with ⟨⟨hall, hsrc, hact⟩, hvrest⟩
    have hen2 : sysStepEnabled Allowed σ₂ m :=
      ⟨hall, hst m.src hsrc, by cases h : m.act <;> rw [h] at hact <;> simp [← hdata, hact]⟩
    have hst' : ∀ q, (sysApplyStep σ₁ m b).st q = true → (sysApplyStep σ₂ m false).st q = true := by
      intro q hq; simp only [sysApplyStep, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hq ⊢
      by_cases hqd : q = m.dst
      · simp [hqd]
      · simp only [hqd, ↓reduceIte] at hq ⊢
        cases hdb : (b && decide (q = m.src)) <;> simp [hdb] at hq; exact hst q hq
    have hkeep : ∀ q, σ₂.st q = true → (sysApplyStep σ₂ m false).st q = true := fun q hq => by
      simp only [sysApplyStep, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      by_cases hqd : q = m.dst <;> simp [hqd, hq]
    obtain ⟨hvr, hstr, hkeepr, hdatar⟩ := ih hst' (by simp [sysApplyStep, hdata]) hvrest
    exact ⟨⟨hen2, hvr⟩, hstr, fun q hq => hkeepr q (hkeep q hq), hdatar⟩

/-- A valid execution from a state superset with equal data stays valid with equal data. -/
theorem sysExec_mono_same_data {Loc Reg Data : Type} [DecidableEq Loc] [DecidableEq Reg]
    {Allowed : RegMove Loc Reg Data → Prop} {σ₁ σ₂ : AbstractCfg Loc Reg Data}
    {ρ : List (RegMove Loc Reg Data × Bool)}
    (hst : ∀ q, σ₁.st q = true → σ₂.st q = true) (hdata : σ₁.data = σ₂.data)
    (hv : sysExecValid Allowed σ₁ ρ) :
    sysExecValid Allowed σ₂ ρ ∧
    (∀ q, (sysRunFrom σ₁ ρ).st q = true → (sysRunFrom σ₂ ρ).st q = true) ∧
    (sysRunFrom σ₂ ρ).data = (sysRunFrom σ₁ ρ).data := by
  induction ρ generalizing σ₁ σ₂ with
  | nil => exact ⟨trivial, hst, hdata.symm⟩
  | cons e rest ih =>
    rcases e with ⟨m, b⟩; rcases hv with ⟨⟨hall, hsrc, hact⟩, hvrest⟩
    have hen2 : sysStepEnabled Allowed σ₂ m :=
      ⟨hall, hst m.src hsrc, by cases h : m.act <;> rw [h] at hact <;> simp [← hdata, hact]⟩
    have hst' : ∀ q, (sysApplyStep σ₁ m b).st q = true → (sysApplyStep σ₂ m b).st q = true := by
      intro q hq; simp only [sysApplyStep] at hq ⊢
      by_cases hqd : q = m.dst
      · simp [hqd]
      · simp only [hqd, ↓reduceIte] at hq ⊢
        cases hdb : (b && decide (q = m.src)) <;> simp [hdb] at hq ⊢; exact hst q hq
    obtain ⟨hvr, hstr, hdatar⟩ := ih hst' (by simp [sysApplyStep, hdata]) hvrest
    exact ⟨⟨hen2, hvr⟩, hstr, hdatar⟩

/-- In a non-deserting execution, every step's destination stays populated at the end. -/
theorem sysNonDesert_dst_final {Loc Reg Data : Type} [DecidableEq Loc] [DecidableEq Reg]
    {Allowed : RegMove Loc Reg Data → Prop} {σ₀ : AbstractCfg Loc Reg Data}
    {ρ : List (RegMove Loc Reg Data × Bool)} (hv : sysExecValid Allowed σ₀ ρ) (i : Fin ρ.length) :
    (sysRunFrom σ₀ (sysNonDesert ρ)).st (ρ[i]).1.dst = true := by
  have hsplit := list_split_at ρ i
  have hnd : sysNonDesert ρ =
      sysNonDesert (ρ.take i.val) ++ ((ρ[i]).1, false) :: sysNonDesert (ρ.drop (i.val + 1)) :=
    (congrArg sysNonDesert hsplit).trans (by simp only [sysNonDesert, List.map_append, List.map_cons])
  have hvnd := (sysNonDesert_sim (σ₁ := σ₀) (σ₂ := σ₀) (fun _ h => h) rfl hv).1
  rw [hnd] at hvnd ⊢; rw [sysRunFrom_append]
  have hkeep := (sysNonDesert_sim (fun _ h => h) rfl (sysExecValid_append.1 hvnd).2.2).2.2.1
  have hmapId : sysNonDesert (sysNonDesert (ρ.drop (i.val + 1))) = sysNonDesert (ρ.drop (i.val + 1)) := by
    simp [sysNonDesert, Function.comp_def]
  rw [hmapId] at hkeep; exact hkeep (ρ[i]).1.dst (by simp [sysApplyStep])

/-- If `q` is populated at some index `a ≤ ρ.length` and absent at the end, there is a last step
`k` deserting `q` (`src = q, dst ≠ q, desert = true`) after which `q` is never populated again. -/
theorem sys_last_desert_of_false {Loc Reg Data : Type} [DecidableEq Loc] [DecidableEq Reg]
    (σ₀ : AbstractCfg Loc Reg Data) (ρ : List (RegMove Loc Reg Data × Bool)) (q : Loc)
    (hpop : ∃ a ≤ ρ.length, (sysStateAt σ₀ ρ a).st q = true) (hfalse : (sysRunFrom σ₀ ρ).st q = false) :
    ∃ k : Fin ρ.length, (ρ[k]).2 = true ∧ (ρ[k]).1.src = q ∧ (ρ[k]).1.dst ≠ q ∧
      (∀ j : Fin ρ.length, k.val < j.val → (ρ[j]).1.dst ≠ q) ∧
      (∀ t, k.val < t → t ≤ ρ.length → (sysStateAt σ₀ ρ t).st q = false) := by
  have hcore : ∀ (l : List (RegMove Loc Reg Data × Bool)) (τ : AbstractCfg Loc Reg Data),
      (∃ a ≤ l.length, (sysStateAt τ l a).st q = true) → (sysRunFrom τ l).st q = false →
      ∃ k : Fin l.length, (l[k]).2 = true ∧ (l[k]).1.src = q ∧ (l[k]).1.dst ≠ q ∧
        ∀ j : Fin l.length, k.val < j.val → (l[j]).1.dst ≠ q := by
    intro l
    refine list_reverse_ind (P := fun l => ∀ τ, (∃ a ≤ l.length, (sysStateAt τ l a).st q = true) →
        (sysRunFrom τ l).st q = false → ∃ k : Fin l.length, (l[k]).2 = true ∧ (l[k]).1.src = q ∧
          (l[k]).1.dst ≠ q ∧ ∀ j : Fin l.length, k.val < j.val → (l[j]).1.dst ≠ q) ?_ ?_ l
    · intro τ ⟨a, ha, hat⟩ hf
      have ha0 : a = 0 := by simpa using ha
      subst ha0; simp [sysStateAt, sysRunFrom] at hat hf; rw [hat] at hf; cases hf
    · intro l' x ih τ ⟨a, ha, hat⟩ hf
      rw [sysRunFrom_append] at hf
      have hxd : x.1.dst ≠ q := fun h => by simp [sysRunFrom, sysApplyStep, h] at hf
      cases hmid : (sysRunFrom τ l').st q with
      | true =>
        have hxb : x.2 = true ∧ x.1.src = q := by
          simp only [sysRunFrom, sysApplyStep, Ne.symm hxd, ↓reduceIte] at hf
          cases hb : x.2
          · simp [hb, hmid] at hf
          · by_cases hs : q = x.1.src
            · exact ⟨rfl, hs.symm⟩
            · simp [hb, hs, hmid] at hf
        refine ⟨⟨l'.length, by simp⟩, ?_, ?_, ?_,
          fun j hj => by dsimp only at hj; have := j.isLt; simp at this; omega⟩
        · simpa [List.getElem_append_right (Nat.le_refl l'.length)] using hxb.1
        · simpa [List.getElem_append_right (Nat.le_refl l'.length)] using hxb.2
        · simpa [List.getElem_append_right (Nat.le_refl l'.length)] using hxd
      | false =>
        have hex' : ∃ a' ≤ l'.length, (sysStateAt τ l' a').st q = true := by
          by_cases halt : a ≤ l'.length
          · refine ⟨a, halt, ?_⟩; unfold sysStateAt at hat ⊢
            rw [List.take_append_of_le_length halt] at hat; exact hat
          · have haEq : a = l'.length + 1 := by simp at ha; omega
            subst haEq
            have h1 : sysStateAt τ (l' ++ [x]) (l'.length + 1) = sysRunFrom τ (l' ++ [x]) := by
              unfold sysStateAt; rw [List.take_of_length_le (by simp)]
            rw [h1, sysRunFrom_append] at hat; rw [hat] at hf; cases hf
        obtain ⟨k, hkb, hks, hkd, hka⟩ := ih τ hex' hmid
        refine ⟨⟨k.val, by simp; omega⟩, ?_, ?_, ?_, fun j hj => ?_⟩
        · simpa [List.getElem_append_left k.isLt] using hkb
        · simpa [List.getElem_append_left k.isLt] using hks
        · simpa [List.getElem_append_left k.isLt] using hkd
        · by_cases hjlt : j.val < l'.length
          · simpa [List.getElem_append_left hjlt] using hka ⟨j.val, hjlt⟩ hj
          · have hjEq : j.val = l'.length := by have := j.isLt; simp at this; omega
            simpa [hjEq, List.getElem_append_right (Nat.le_refl l'.length)] using hxd
  obtain ⟨k, hkb, hks, hkd, hka⟩ := hcore ρ σ₀ hpop hfalse
  refine ⟨k, hkb, hks, hkd, hka, fun t hkt htl => ?_⟩
  have hstay : ∀ u, k.val + 1 + u ≤ ρ.length → (sysStateAt σ₀ ρ (k.val + 1 + u)).st q = false := by
    intro u
    induction u with
    | zero =>
      intro _
      have h1 : sysStateAt σ₀ ρ (k.val + 1) =
          sysApplyStep (sysStateAt σ₀ ρ k.val) (ρ[k.val]'k.isLt).1 (ρ[k.val]'k.isLt).2 := by
        unfold sysStateAt; rw [List.take_succ_eq_append_getElem k.isLt, sysRunFrom_append]; rfl
      have hkb' : (ρ[k.val]'k.isLt).2 = true := hkb
      have hks' : (ρ[k.val]'k.isLt).1.src = q := hks
      have hkd' : (ρ[k.val]'k.isLt).1.dst ≠ q := hkd
      rw [Nat.add_zero, h1]; simp [sysApplyStep, Ne.symm hkd', hkb', hks']
    | succ u ihu =>
      intro hlu
      have hlt : k.val + 1 + u < ρ.length := by omega
      have h1 : sysStateAt σ₀ ρ (k.val + 1 + (u + 1)) =
          sysApplyStep (sysStateAt σ₀ ρ (k.val + 1 + u)) (ρ[k.val + 1 + u]'hlt).1
            (ρ[k.val + 1 + u]'hlt).2 := by
        unfold sysStateAt
        rw [show k.val + 1 + (u + 1) = (k.val + 1 + u) + 1 by omega,
          List.take_succ_eq_append_getElem hlt, sysRunFrom_append]; rfl
      rw [h1]
      have hne : (ρ[k.val + 1 + u]'hlt).1.dst ≠ q := hka ⟨k.val + 1 + u, hlt⟩ (by dsimp only; omega)
      simp only [sysApplyStep, Ne.symm hne, ↓reduceIte]
      cases ((ρ[k.val + 1 + u]'hlt).2 && decide (q = (ρ[k.val + 1 + u]'hlt).1.src)) <;>
        simp [ihu (by omega)]
  have htEq : t = k.val + 1 + (t - (k.val + 1)) := by omega
  rw [htEq]; exact hstay (t - (k.val + 1)) (by omega)

/-- First index in `ρ` writing to register `r`, or `ρ.length` if `r` is never written. -/
def firstWriteIdx {Loc Reg Data : Type} [DecidableEq Reg] (r : Reg) :
    List (RegMove Loc Reg Data × Bool) → Nat
  | [] => 0
  | (mv, _) :: rest =>
    match mv.act with
    | .write r' _ => if r' = r then 0 else firstWriteIdx r rest + 1
    | _ => firstWriteIdx r rest + 1

/-- Before `firstWriteIdx r ρ`, register `r` still holds its initial value. -/
theorem data_eq_init_of_le_firstWriteIdx {Loc Reg Data : Type} [DecidableEq Loc] [DecidableEq Reg]
    (r : Reg) (σ₀ : AbstractCfg Loc Reg Data) (ρ : List (RegMove Loc Reg Data × Bool))
    (t : Nat) (ht : t ≤ firstWriteIdx r ρ) : (sysStateAt σ₀ ρ t).data r = σ₀.data r := by
  induction ρ generalizing σ₀ t with
  | nil => simp [sysStateAt, sysRunFrom]
  | cons e rest ih =>
    cases t with
    | zero => rfl
    | succ t' =>
      rcases e with ⟨mv, b⟩
      cases ha : mv.act with
      | read _ _ =>
        simp only [firstWriteIdx, ha] at ht
        simpa [sysStateAt, sysRunFrom, sysApplyStep, ha] using ih (sysApplyStep σ₀ mv b) t' (by omega)
      | silent =>
        simp only [firstWriteIdx, ha] at ht
        simpa [sysStateAt, sysRunFrom, sysApplyStep, ha] using ih (sysApplyStep σ₀ mv b) t' (by omega)
      | write r' v =>
        by_cases hr : r' = r
        · subst hr; simp [firstWriteIdx, ha] at ht
        · simp only [firstWriteIdx, ha, hr, ↓reduceIte] at ht
          have h1 : (sysApplyStep σ₀ mv b).data r = σ₀.data r := by
            simp [sysApplyStep, ha, fnUpdate, Ne.symm hr]
          simpa [sysStateAt, sysRunFrom, h1] using ih (sysApplyStep σ₀ mv b) t' (by omega)

/-- In a well-formed roundless protocol, once register `r` leaves `d_0`, it never returns to `d_0`. -/
theorem wellFormed_never_d0 {P : RLProtocol} (hwf : P.WellFormed)
    {σ : RLAbstractCfg P.numStates P.dim P.numData} {ρ}
    (hv : sysExecValid (rlAllowed P) σ ρ) (r : Fin P.dim) (hne : σ.data r ≠ P.d0) :
    (sysRunFrom σ ρ).data r ≠ P.d0 := by
  induction ρ generalizing σ with
  | nil => exact hne
  | cons e rest ih =>
    apply ih hv.2
    obtain ⟨δ, hδ, hmv⟩ := hv.1.1; rw [← hmv]
    cases ha : δ.act with
    | read _ _ => simpa [sysApplyStep, RLTransition.toMove, ha] using hne
    | write rw vw =>
      simp only [sysApplyStep, RLTransition.toMove, ha, fnUpdate]
      by_cases hrr : r = rw
      · subst hrr; simp [hwf δ hδ r vw ha]
      · simp [hrr, hne]

/-- In a well-formed roundless protocol from `d_0`, reading `d_0` at step `t` implies
`t ≤ firstWriteIdx r ρ` (and in fact strictly `<` if step `t` is not writing `r`). -/
theorem le_firstWriteIdx_of_data_d0 {P : RLProtocol} (hwf : P.WellFormed)
    {σ₀ : RLAbstractCfg P.numStates P.dim P.numData} {ρ}
    (hv : sysExecValid (rlAllowed P) σ₀ ρ) (r : Fin P.dim) (t : Nat) (ht : t ≤ ρ.length)
    (hd0 : (sysStateAt σ₀ ρ t).data r = P.d0) : t ≤ firstWriteIdx r ρ := by
  induction ρ generalizing σ₀ t with
  | nil => simp at ht; omega
  | cons e rest ih =>
    cases t with
    | zero => exact Nat.zero_le _
    | succ t' =>
      rcases e with ⟨mv, b⟩
      obtain ⟨δ, hδ, hmv⟩ := hv.1.1
      cases ha : δ.act with
      | read _ _ =>
        have hf : firstWriteIdx r ((mv, b) :: rest) = firstWriteIdx r rest + 1 := by
          simp [firstWriteIdx, ← hmv, RLTransition.toMove, ha]
        rw [hf]; have := ih hv.2 t' (by simp at ht; omega) hd0; omega
      | write rw vw =>
        by_cases hrr : rw = r
        · subst hrr
          have hne1 : (sysApplyStep σ₀ mv b).data rw ≠ P.d0 := by
            simp [sysApplyStep, ← hmv, RLTransition.toMove, ha, hwf δ hδ rw vw ha]
          have hvTake : sysExecValid (rlAllowed P) (sysApplyStep σ₀ mv b) (rest.take t') := by
            have h1 := hv.2; rw [← List.take_append_drop t' rest] at h1
            exact (sysExecValid_append.1 h1).1
          exact False.elim (wellFormed_never_d0 hwf hvTake rw hne1 hd0)
        · have hf : firstWriteIdx r ((mv, b) :: rest) = firstWriteIdx r rest + 1 := by
            simp [firstWriteIdx, ← hmv, RLTransition.toMove, ha, hrr]
          rw [hf]; have := ih hv.2 t' (by simp at ht; omega) hd0; omega

end FixpointHelpers

/-! ## Section 1: Roundless Problems (`COVER`, `TARGET`, `DNF-PRP`, `PRP`) and Remark 3 -/

section RoundlessProblems

/-- Abstract `COVER` problem for a roundless protocol (`Section 2.2`). -/
def RLCover (P : RLProtocol) (qf : Fin P.numStates) : Prop :=
  ∃ σ₀ ρ σ, RLAbstractInit P σ₀ ∧ RLAbstractExec P σ₀ ρ σ ∧ σ.st qf = true

/-- Abstract `TARGET` problem for a roundless protocol (`Section 2.2`). -/
def RLTarget (P : RLProtocol) (qf : Fin P.numStates) : Prop :=
  ∃ σ₀ ρ σ, RLAbstractInit P σ₀ ∧ RLAbstractExec P σ₀ ρ σ ∧ ∀ q, q ≠ qf → σ.st q = false

/-- Abstract `PRP` problem for a roundless protocol (`Section 2.2`). -/
def RLPRP (P : RLProtocol) (φ : RLPresenceFormula P.numStates P.dim P.numData) : Prop :=
  ∃ σ₀ ρ σ, RLAbstractInit P σ₀ ∧ RLAbstractExec P σ₀ ρ σ ∧ evalRLFormula σ φ = true

/-- Roundless presence literal (`a` or `¬a`). -/
structure RLLiteral (numStates dim numData : Nat) where
  -- Underlying atomic proposition.
  atom : RLAtom numStates dim numData
  -- Polarity (`true` for positive, `false` for negated).
  pos : Bool
  deriving DecidableEq, Repr

/-- Conjunctive clause of roundless presence literals. -/
abbrev RLClause (numStates dim numData : Nat) := List (RLLiteral numStates dim numData)

/-- Disjunctive normal form (DNF) presence formula. -/
abbrev RLDNF (numStates dim numData : Nat) := List (RLClause numStates dim numData)

/-- Evaluate a single presence literal on an abstract configuration. -/
def evalRLLiteral {n d m : Nat} (σ : RLAbstractCfg n d m) (l : RLLiteral n d m) : Bool :=
  if l.pos then evalRLAtom σ l.atom else !(evalRLAtom σ l.atom)

/-- Evaluate a conjunctive clause on an abstract configuration. -/
def evalRLClause {n d m : Nat} (σ : RLAbstractCfg n d m) (C : RLClause n d m) : Bool :=
  C.all (evalRLLiteral σ)

/-- Evaluate a DNF presence formula on an abstract configuration. -/
def evalRLDNF {n d m : Nat} (σ : RLAbstractCfg n d m) (ψ : RLDNF n d m) : Bool :=
  ψ.any (evalRLClause σ)

/-- Convert a literal to a general `RLPresenceFormula`. -/
def RLLiteral.toFormula {n d m : Nat} (l : RLLiteral n d m) : RLPresenceFormula n d m :=
  if l.pos then .atom l.atom else .neg (.atom l.atom)

/-- Convert a clause to a general `RLPresenceFormula`. -/
def RLClause.toFormula {n d m : Nat} : RLClause n d m → RLPresenceFormula n d m
  | [] => .tt
  | l :: ls => .conj l.toFormula (RLClause.toFormula ls)

/-- Convert a DNF formula to a general `RLPresenceFormula`. -/
def RLDNF.toFormula {n d m : Nat} : RLDNF n d m → RLPresenceFormula n d m
  | [] => .ff
  | C :: Cs => .disj (RLClause.toFormula C) (RLDNF.toFormula Cs)

/-- `RLDNF.toFormula` preserves semantics identically. -/
theorem evalRLFormula_of_dnf {n d m : Nat} (σ : RLAbstractCfg n d m) (ψ : RLDNF n d m) :
    evalRLFormula σ (RLDNF.toFormula ψ) = evalRLDNF σ ψ := by
  have hcl : ∀ C : RLClause n d m, evalRLFormula σ (RLClause.toFormula C) = evalRLClause σ C := by
    intro C; induction C with
    | nil => rfl
    | cons l ls ih =>
      simp only [RLClause.toFormula, evalRLFormula, evalRLClause, List.all_cons, ih]
      cases hp : l.pos <;> simp [RLLiteral.toFormula, evalRLLiteral, evalRLFormula, hp]
  induction ψ with
  | nil => rfl
  | cons C Cs ih => simp [RLDNF.toFormula, evalRLFormula, evalRLDNF, hcl, ih]

/-- Abstract `DNF-PRP` problem for a roundless protocol (`Section 2.2`). -/
def RLDNFPRP (P : RLProtocol) (ψ : RLDNF P.numStates P.dim P.numData) : Prop :=
  ∃ σ₀ ρ σ, RLAbstractInit P σ₀ ∧ RLAbstractExec P σ₀ ρ σ ∧ evalRLDNF σ ψ = true

/-- `RLCover` is equivalent to concrete coverability (`Proposition 7`). -/
theorem rlCover_iff_concrete (P : RLProtocol) (qf : Fin P.numStates) :
    RLCover P qf ↔
    ∃ γ₀ π γ, RLConcreteInit P γ₀ ∧ RLConcreteExec P γ₀ π γ ∧ 0 < γ.st qf := by
  have h1 := rlFormula_concrete_iff_abstract P (.atom (.populated qf))
  constructor
  · rintro ⟨σ₀, ρ, σ, hi, hr, hq⟩
    obtain ⟨γ₀, π, γ, hic, hrc, hs⟩ := h1.2 ⟨σ₀, ρ, σ, hi, hr, hq⟩
    exact ⟨γ₀, π, γ, hic, hrc, by simpa [evalRLFormulaConcrete, evalRLFormula, evalRLAtom, abstCfg] using hs⟩
  · rintro ⟨γ₀, π, γ, hic, hrc, hp⟩
    obtain ⟨σ₀, ρ, σ, hi, hr, hs⟩ := h1.1 ⟨γ₀, π, γ, hic, hrc,
      by simp [evalRLFormulaConcrete, evalRLFormula, evalRLAtom, abstCfg, hp]⟩
    exact ⟨σ₀, ρ, σ, hi, hr, hs⟩

/-- Target clause `⋀_{q ≠ qf} ¬(q populated)`. -/
def rlTargetClause (P : RLProtocol) (qf : Fin P.numStates) :
    RLClause P.numStates P.dim P.numData :=
  ((List.finRange P.numStates).filter (fun q => decide (q ≠ qf))).map
    (fun q => ⟨.populated q, false⟩)

/-- `RLTarget` coincides with `RLDNFPRP` on `[rlTargetClause P qf]`. -/
theorem rlTarget_iff_dnfPRP (P : RLProtocol) (qf : Fin P.numStates) :
    RLTarget P qf ↔ RLDNFPRP P [rlTargetClause P qf] := by
  have hcl : ∀ σ : RLAbstractCfg P.numStates P.dim P.numData,
      evalRLClause σ (rlTargetClause P qf) = true ↔ ∀ q, q ≠ qf → σ.st q = false := by
    intro σ
    simp only [evalRLClause, rlTargetClause, List.all_map, List.all_eq_true, Function.comp_def,
      evalRLLiteral, Bool.false_eq_true, ↓reduceIte, evalRLAtom, Bool.not_eq_true']
    exact ⟨fun h q hne => h q (List.mem_filter.2 ⟨List.mem_finRange q, decide_eq_true hne⟩),
      fun h q hm => h q (of_decide_eq_true (List.mem_filter.1 hm).2)⟩
  constructor
  · rintro ⟨σ₀, ρ, σ, hi, hr, ht⟩; exact ⟨σ₀, ρ, σ, hi, hr, by simp [evalRLDNF, (hcl σ).2 ht]⟩
  · rintro ⟨σ₀, ρ, σ, hi, hr, ht⟩
    simp only [evalRLDNF, List.any_cons, List.any_nil, Bool.or_false] at ht
    exact ⟨σ₀, ρ, σ, hi, hr, (hcl σ).1 ht⟩

/-- **Remark 3 Construction (`COVER -> TARGET` via joker symbol).** Adds a fresh joker symbol
`dJ` written on a self-loop at `qf` and readable from every state to reach `qf`. -/
def coverToTarget (P : RLProtocol) (hdim : 0 < P.dim) (qf : Fin P.numStates) : RLProtocol :=
  let r0 : Fin P.dim := ⟨0, hdim⟩
  let dJ : Fin (P.numData + 1) := ⟨P.numData, Nat.lt_succ_self P.numData⟩
  let liftAct : RLAction P.dim P.numData → RLAction P.dim (P.numData + 1)
    | .read r v => .read r ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩
    | .write r v => .write r ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩
  { numStates := P.numStates, dim := P.dim, numData := P.numData + 1
    d0 := ⟨P.d0.val, Nat.lt_succ_of_lt P.d0.isLt⟩, initState := P.initState
    trans := ⟨qf, .write r0 dJ, qf⟩ ::
      ((List.finRange P.numStates).map (fun q => ⟨q, .read r0 dJ, qf⟩) ++
        P.trans.map (fun δ => ⟨δ.src, liftAct δ.act, δ.dst⟩)) }

/-- **Remark 3 (`COVER -> TARGET` exactness).** -/
theorem rlCover_iff_target_joker (P : RLProtocol) (hdim : 0 < P.dim) (qf : Fin P.numStates) :
    RLCover P qf ↔ RLTarget (coverToTarget P hdim qf) qf := by
  let P' := coverToTarget P hdim qf
  let r0 : Fin P.dim := ⟨0, hdim⟩
  let dJ : Fin (P.numData + 1) := ⟨P.numData, Nat.lt_succ_self P.numData⟩
  let liftD (v : Fin P.numData) : Fin (P.numData + 1) := ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩
  let liftMove (m : RegMove (Fin P.numStates) (Fin P.dim) (Fin P.numData)) :
      RegMove (Fin P.numStates) (Fin P.dim) (Fin (P.numData + 1)) :=
    ⟨m.src,
      (match m.act with
      | .read r v => .read r (liftD v)
      | .write r v => .write r (liftD v)
      | .silent => .silent),
      m.dst⟩
  let liftCfg (σ : RLAbstractCfg P.numStates P.dim P.numData) :
      RLAbstractCfg P.numStates P.dim (P.numData + 1) := ⟨σ.st, fun r => liftD (σ.data r)⟩
  constructor
  · rintro ⟨σ₀, ρ, σ, hinit, ⟨hval, hrun⟩, hqf⟩
    have hlift : ∀ σ (ρ : List (RegMove (Fin P.numStates) (Fin P.dim) (Fin P.numData) × Bool)),
        sysExecValid (rlAllowed P) σ ρ →
        RLAbstractExec P' (liftCfg σ) (ρ.map (fun e => (liftMove e.1, e.2)))
          (liftCfg (sysRunFrom σ ρ)) := by
      intro σ ρ; induction ρ generalizing σ with
      | nil => intro _; exact ⟨trivial, rfl⟩
      | cons e rest ih =>
        intro hv; rcases e with ⟨m, b⟩; rcases hv with ⟨⟨⟨δ, hδ, rfl⟩, hsrc, hact⟩, hvrest⟩
        have hall' : rlAllowed P' (liftMove δ.toMove) := by
          refine ⟨⟨δ.src,
              (match δ.act with | .read r v => .read r (liftD v) | .write r v => .write r (liftD v)),
              δ.dst⟩,
            List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.2 ⟨δ, hδ, by cases δ.act <;> rfl⟩)),
            by cases ha : δ.act <;> simp [liftMove, RLTransition.toMove, ha] <;> rfl⟩
        have hen' : sysStepEnabled (rlAllowed P') (liftCfg σ) (liftMove δ.toMove) := by
          refine ⟨hall', hsrc, ?_⟩
          cases ha : δ.act with
          | read r v =>
            simp only [RLTransition.toMove, ha] at hact
            simp [liftMove, RLTransition.toMove, ha, liftCfg, hact]; rfl
          | write _ _ => simp [liftMove, RLTransition.toMove, ha]
        have hstepEq : sysApplyStep (liftCfg σ) (liftMove δ.toMove) b = liftCfg (sysApplyStep σ δ.toMove b) := by
          apply AbstractCfg.ext (fun _ => by simp [sysApplyStep, liftCfg, liftMove, RLTransition.toMove])
          intro r; cases ha : δ.act with
          | read _ _ => simp [sysApplyStep, liftCfg, liftMove, RLTransition.toMove, ha]
          | write rw vw =>
            simp only [sysApplyStep, liftCfg, liftMove, RLTransition.toMove, ha, fnUpdate]
            by_cases hr : r = rw <;> simp [hr]
        obtain ⟨hvr, hrr⟩ := ih _ hvrest
        refine ⟨⟨hen', hstepEq.symm ▸ hvr⟩, ?_⟩
        exact (congrArg (fun τ => sysRunFrom τ (rest.map (fun e => (liftMove e.1, e.2)))) hstepEq).trans hrr
    have hex1 : RLAbstractExec P' (liftCfg σ₀) (ρ.map (fun e => (liftMove e.1, e.2))) (liftCfg σ) := by
      have h := hlift σ₀ ρ hval; exact ⟨h.1, h.2.trans (by rw [hrun])⟩
    let mvW : RegMove (Fin P.numStates) (Fin P.dim) (Fin (P.numData + 1)) := ⟨qf, .write r0 dJ, qf⟩
    let σ₁ := sysApplyStep (liftCfg σ) mvW false
    have hex2 : RLAbstractExec P' (liftCfg σ) [(mvW, false)] σ₁ :=
      ⟨⟨⟨⟨⟨qf, .write r0 dJ, qf⟩, List.mem_cons_self, rfl⟩, hqf, trivial⟩, trivial⟩, rfl⟩
    have hclear : ∀ (l : List (Fin P.numStates)) (τ : RLAbstractCfg P.numStates P.dim (P.numData + 1)),
        τ.data r0 = dJ → τ.st qf = true → (∀ q ∈ l, q ≠ qf) → l.Nodup →
        ∃ ρc τ', RLAbstractExec P' τ ρc τ' ∧ ∀ q : Fin P.numStates, τ'.st q = if q ∈ l then false else τ.st q := by
      intro l; induction l with
      | nil => intro τ _ _ _ _; exact ⟨[], τ, ⟨trivial, rfl⟩, fun _ => rfl⟩
      | cons x xs ih =>
        intro τ hd hqft hne hnd; rw [List.nodup_cons] at hnd
        have hxne : x ≠ qf := hne x List.mem_cons_self
        cases htx : τ.st x with
        | false =>
          obtain ⟨ρc, τ', hr, hs⟩ := ih τ hd hqft (fun q hq => hne q (List.mem_cons_of_mem _ hq)) hnd.2
          refine ⟨ρc, τ', hr, fun q => ?_⟩; rw [hs q]
          by_cases hqx : q = x
          · subst hqx; simp [hnd.1, htx]
          · simp [hqx]
        | true =>
          let mvR : RegMove (Fin P.numStates) (Fin P.dim) (Fin (P.numData + 1)) := ⟨x, .read r0 dJ, qf⟩
          have hst : RLAbstractExec P' τ [(mvR, true)] (sysApplyStep τ mvR true) :=
            ⟨⟨⟨⟨⟨x, .read r0 dJ, qf⟩, List.mem_cons_of_mem _ (List.mem_append_left _
              (List.mem_map.2 ⟨x, List.mem_finRange x, rfl⟩)), rfl⟩, htx, hd⟩, trivial⟩, rfl⟩
          obtain ⟨ρc, τ', hr, hs⟩ := ih (sysApplyStep τ mvR true)
            (by simpa [sysApplyStep, mvR] using hd) (by simp [sysApplyStep, mvR])
            (fun q hq => hne q (List.mem_cons_of_mem _ hq)) hnd.2
          refine ⟨(mvR, true) :: ρc, τ', hst.append hr, fun q => ?_⟩; rw [hs q]
          by_cases hqx : q = x
          · subst hqx; simp [hnd.1, sysApplyStep, mvR, hxne]
          · by_cases hqq : q = qf
            · subst hqq; simp [hqx, sysApplyStep, mvR, hqft]
            · simp [hqx, hqq, sysApplyStep, mvR]
    let qs := (List.finRange P.numStates).filter (fun q => decide (q ≠ qf))
    obtain ⟨ρc, σf, hex3, hsf⟩ := hclear qs σ₁ (by simp [σ₁, sysApplyStep, mvW])
      (by simp [σ₁, sysApplyStep, mvW]) (fun q hq => of_decide_eq_true (List.mem_filter.1 hq).2)
      (nodup_filter' _ (List.nodup_finRange P.numStates))
    refine ⟨liftCfg σ₀, _, σf, ⟨hinit.1, hinit.2.1, fun r => by simp [liftCfg, liftD, hinit.2.2 r, coverToTarget]⟩,
      (hex1.append hex2).append hex3, fun q hne => ?_⟩
    let q' : Fin P.numStates := q
    have hne' : q' ≠ qf := hne
    have hm : q' ∈ qs := List.mem_filter.2 ⟨List.mem_finRange q', decide_eq_true hne'⟩
    exact (hsf q').trans (by simp only [hm, ↓reduceIte])
  · rintro ⟨σ₀, ρ, σf, hinit, ⟨hval, hrun⟩, htarget⟩
    have hqfEnd : σf.st qf = true := by
      obtain ⟨q, hq⟩ := abstractExec_nonEmpty hinit.1 ⟨hval, hrun⟩
      by_cases heq : q = qf
      · exact heq ▸ hq
      · rw [htarget q heq] at hq; cases hq
    have hdown : ∀ (ρ : List (RegMove (Fin P.numStates) (Fin P.dim) (Fin (P.numData + 1)) × Bool))
        (σ : RLAbstractCfg P.numStates P.dim (P.numData + 1))
        (σ' : RLAbstractCfg P.numStates P.dim P.numData),
        liftCfg σ' = σ → sysExecValid (rlAllowed P') σ ρ → (sysRunFrom σ ρ).st qf = true →
        ∃ ρ₀, sysExecValid (rlAllowed P) σ' ρ₀ ∧ (sysRunFrom σ' ρ₀).st qf = true := by
      intro ρ; induction ρ with
      | nil => intro σ σ' hl _ hq; exact ⟨[], trivial, by rw [← hl] at hq; exact hq⟩
      | cons e rest ih =>
        intro σ σ' hl hv hq
        by_cases hq0 : σ'.st qf = true
        · exact ⟨[], trivial, hq0⟩
        · rcases e with ⟨mv, b⟩; rcases hv with ⟨⟨⟨δ, hδ, hmv⟩, hsrc, hact⟩, hvrest⟩
          rcases List.mem_cons.1 hδ with rfl | hδ2
          · rw [← hmv, ← hl] at hsrc; exact False.elim (hq0 hsrc)
          · rcases List.mem_append.1 hδ2 with hr | hold
            · obtain ⟨q, _, rfl⟩ := List.mem_map.1 hr
              rw [← hmv, ← hl] at hact
              have hve := congrArg Fin.val hact; have := (σ'.data r0).isLt
              change (σ'.data r0).val = P.numData at hve; omega
            · obtain ⟨δ₀, hδ₀, rfl⟩ := List.mem_map.1 hold
              have hen₀ : sysStepEnabled (rlAllowed P) σ' δ₀.toMove := by
                refine ⟨⟨δ₀, hδ₀, rfl⟩, by simpa [← hmv, ← hl, liftCfg, RLTransition.toMove] using hsrc, ?_⟩
                cases ha : δ₀.act with
                | read rr vr =>
                  rw [← hmv, ← hl] at hact; simp only [RLTransition.toMove, ha, liftCfg, liftD] at hact ⊢
                  have hve := congrArg Fin.val hact; exact Fin.ext hve
                | write _ _ => simp [RLTransition.toMove, ha]
              have hl' : liftCfg (sysApplyStep σ' δ₀.toMove b) = sysApplyStep σ mv b := by
                rw [← hmv, ← hl]; apply AbstractCfg.ext (fun _ => by cases δ₀.act <;> rfl)
                intro r; cases ha : δ₀.act with
                | read _ _ => simp [liftCfg, sysApplyStep, RLTransition.toMove, ha]
                | write rw vw =>
                  simp only [liftCfg, sysApplyStep, RLTransition.toMove, ha, fnUpdate]
                  by_cases hr : r = rw <;> simp [hr, liftD]
              obtain ⟨ρ₀, hv₀, hq₀⟩ := ih _ (sysApplyStep σ' δ₀.toMove b) hl' hvrest hq
              exact ⟨(δ₀.toMove, b) :: ρ₀, ⟨hen₀, hv₀⟩, hq₀⟩
    let σ₀' : RLAbstractCfg P.numStates P.dim P.numData := ⟨σ₀.st, fun _ => P.d0⟩
    have hl0 : liftCfg σ₀' = σ₀ := AbstractCfg.ext (fun _ => rfl) (fun r => by
      rw [hinit.2.2 r]; rfl)
    obtain ⟨ρ₀, hv₀, hq₀⟩ := hdown ρ σ₀ σ₀' hl0 hval (hrun.symm ▸ hqfEnd)
    exact ⟨σ₀', ρ₀, _, ⟨hinit.1, hinit.2.1, fun _ => rfl⟩, ⟨hv₀, rfl⟩, hq₀⟩

end RoundlessProblems

/-! ## Section 2: Proposition 8 (`NP`-Completeness & `3-SAT -> COVER`, Figure 2) -/

section Proposition8

/-- Polynomial-size witness certificate for roundless `PRP`. -/
structure RLCert (P : RLProtocol) where
  -- Initial subset of populated states `I ⊆ Q_0`.
  initSt : Fin P.numStates → Bool
  -- Sequence of transitions and deserting flags.
  steps : List (RLTransition P.numStates P.dim P.numData × Bool)

/-- Computable step-validity checker for `RLCert`. -/
def checkRLSteps (P : RLProtocol) :
    RLAbstractCfg P.numStates P.dim P.numData →
    List (RLTransition P.numStates P.dim P.numData × Bool) →
    Option (RLAbstractCfg P.numStates P.dim P.numData)
  | σ, [] => some σ
  | σ, (δ, b) :: rest =>
    if decide (δ ∈ P.trans) && σ.st δ.src then
      match δ.act with
      | .read r v =>
        if σ.data r == v then checkRLSteps P (sysApplyStep σ δ.toMove b) rest else none
      | .write _ _ => checkRLSteps P (sysApplyStep σ δ.toMove b) rest
    else none

/-- Computable polynomial-time certificate verifier for roundless `PRP` (`Proposition 8`). -/
def checkRLCert (P : RLProtocol) (φ : RLPresenceFormula P.numStates P.dim P.numData)
    (c : RLCert P) : Bool :=
  decide (c.steps.length ≤ 4 * P.numStates + P.dim) &&
  (List.finRange P.numStates).any c.initSt &&
  (List.finRange P.numStates).all (fun q => !c.initSt q || P.initState q) &&
  match checkRLSteps P ⟨c.initSt, fun _ => P.d0⟩ c.steps with
  | some σf => evalRLFormula σf φ
  | none => false

private theorem checkRLSteps_eq_some_iff (P : RLProtocol)
    (σ σf : RLAbstractCfg P.numStates P.dim P.numData)
    (steps : List (RLTransition P.numStates P.dim P.numData × Bool)) :
    checkRLSteps P σ steps = some σf ↔
    RLAbstractExec P σ (steps.map (fun e => (e.1.toMove, e.2))) σf ∧ ∀ e ∈ steps, e.1 ∈ P.trans := by
  induction steps generalizing σ with
  | nil =>
    simp only [checkRLSteps, Option.some.injEq, List.map_nil, AbstractExec, sysExecValid,
      sysRunFrom, true_and, List.not_mem_nil, false_implies, implies_true, and_true]
  | cons e rest ih =>
    rcases e with ⟨δ, b⟩
    constructor
    · intro hchk; simp only [checkRLSteps] at hchk
      cases hmem : decide (δ ∈ P.trans) with
      | false => simp [hmem] at hchk
      | true =>
        cases hsrc : σ.st δ.src with
        | false => simp [hmem, hsrc] at hchk
        | true =>
          simp only [hmem, hsrc, Bool.and_self, ↓reduceIte] at hchk
          have hδ := of_decide_eq_true hmem
          cases ha : δ.act with
          | read r v =>
            simp only [ha] at hchk
            cases heq : (σ.data r == v) with
            | false => simp [heq] at hchk
            | true =>
              simp only [heq, ↓reduceIte] at hchk
              obtain ⟨⟨hvr, hrr⟩, hall⟩ := (ih _).1 hchk
              refine ⟨⟨⟨⟨⟨δ, hδ, rfl⟩, hsrc, by simpa [RLTransition.toMove, ha] using eq_of_beq heq⟩, hvr⟩, hrr⟩,
                fun e' he' => by rcases List.mem_cons.1 he' with rfl | h; exact hδ; exact hall e' h⟩
          | write _ _ =>
            simp only [ha] at hchk
            obtain ⟨⟨hvr, hrr⟩, hall⟩ := (ih _).1 hchk
            refine ⟨⟨⟨⟨⟨δ, hδ, rfl⟩, hsrc, by simp [RLTransition.toMove, ha]⟩, hvr⟩, hrr⟩,
              fun e' he' => by rcases List.mem_cons.1 he' with rfl | h; exact hδ; exact hall e' h⟩
    · rintro ⟨⟨⟨⟨_, hsrc, hact⟩, hvr⟩, hrr⟩, hall⟩
      have hδ := hall (δ, b) List.mem_cons_self
      have hsrc' : σ.st δ.src = true := hsrc
      have hrec := (ih _).2 ⟨⟨hvr, hrr⟩, fun e' he' => hall e' (List.mem_cons_of_mem _ he')⟩
      simp only [checkRLSteps, decide_eq_true hδ, hsrc', Bool.and_self, ↓reduceIte]
      cases ha : δ.act with
      | read r v => simp only [RLTransition.toMove, ha] at hact; simp [hact, hrec]
      | write _ _ => exact hrec

/-- **Proposition 8 (`PRP ∈ NP`).** A roundless `PRP` instance is positive iff some certificate of
length at most `4 * |Q| + dim` is accepted by `checkRLCert`. -/
theorem rlPRP_iff_exists_poly_cert (P : RLProtocol)
    (φ : RLPresenceFormula P.numStates P.dim P.numData) :
    RLPRP P φ ↔
    ∃ c : RLCert P, c.steps.length ≤ 4 * P.numStates + P.dim ∧ checkRLCert P φ c = true := by
  constructor
  · rintro ⟨σ₀, ρ, σf, hinit, hrun, hsat⟩
    obtain ⟨ρ', hrun', hlen'⟩ := rl_normalForm_exists hrun
    have hlift : ∀ σ (ρ : List (RegMove (Fin P.numStates) (Fin P.dim) (Fin P.numData) × Bool)),
        sysExecValid (rlAllowed P) σ ρ → ∃ steps : List (RLTransition P.numStates P.dim P.numData × Bool),
          steps.length = ρ.length ∧ steps.map (fun e => (e.1.toMove, e.2)) = ρ ∧ ∀ e ∈ steps, e.1 ∈ P.trans := by
      intro σ ρ; induction ρ generalizing σ with
      | nil => intro _; exact ⟨[], rfl, rfl, fun _ h => by cases h⟩
      | cons e rest ih =>
        rcases e with ⟨mv, b⟩; intro hv; obtain ⟨δ, hδ, rfl⟩ := hv.1.1; obtain ⟨st, hl, hm, ha⟩ := ih _ hv.2
        exact ⟨(δ, b) :: st, by simp [hl], by simp [hm],
          fun e' he' => by rcases List.mem_cons.1 he' with rfl | h; exact hδ; exact ha e' h⟩
    obtain ⟨steps, hstLen, hstMap, hstMem⟩ := hlift σ₀ ρ' hrun'.1
    have hσ₀Eq : (⟨σ₀.st, fun _ => P.d0⟩ : RLAbstractCfg P.numStates P.dim P.numData) = σ₀ :=
      AbstractCfg.ext (fun _ => rfl) (fun r => (hinit.2.2 r).symm)
    have hchk := (checkRLSteps_eq_some_iff P σ₀ σf steps).2 ⟨hstMap.symm ▸ hrun', hstMem⟩
    obtain ⟨q0, hq0⟩ := hinit.1
    refine ⟨⟨σ₀.st, steps⟩, by dsimp only; omega, ?_⟩
    have hallInit : (List.finRange P.numStates).all (fun q => !σ₀.st q || P.initState q) = true :=
      List.all_eq_true.2 fun q _ => by
        cases hq : σ₀.st q
        · rfl
        · simp [hinit.2.1 q hq]
    simp only [checkRLCert, decide_eq_true (by omega : steps.length ≤ 4 * P.numStates + P.dim),
      List.any_eq_true.2 ⟨q0, List.mem_finRange q0, hq0⟩, hallInit,
      hσ₀Eq, hchk, hsat, Bool.and_self]
  · rintro ⟨c, _, hchk⟩
    simp only [checkRLCert, Bool.and_eq_true] at hchk
    rcases hchk with ⟨⟨⟨_, hany⟩, hall⟩, hres⟩
    cases hst : checkRLSteps P ⟨c.initSt, fun _ => P.d0⟩ c.steps with
    | none => rw [hst] at hres; cases hres
    | some σf =>
      rw [hst] at hres
      obtain ⟨q0, _, hq0⟩ := List.any_eq_true.1 hany
      have hinit : RLAbstractInit P ⟨c.initSt, fun _ => P.d0⟩ :=
        ⟨⟨q0, hq0⟩, fun q hq => by
          have h1 := List.all_eq_true.1 hall q (List.mem_finRange q)
          simp only [Bool.or_eq_true, Bool.not_eq_true'] at h1
          rcases h1 with hf | ht
          · dsimp only at hq; rw [hq] at hf; cases hf
          · exact ht, fun _ => rfl⟩
      exact ⟨_, _, σf, hinit, ((checkRLSteps_eq_some_iff P _ σf c.steps).1 hst).1, hres⟩

/-- Propositional literal over `n` Boolean variables (`3-SAT`). -/
structure ThreeLiteral (n : Nat) where
  -- Variable index `x_j`.
  var : Fin n
  -- Polarity (`true` for `x_j`, `false` for `¬x_j`).
  pos : Bool
  deriving DecidableEq, Repr

/-- Disjunctive `3`-literal clause. -/
structure ThreeClause (n : Nat) where
  -- First literal.
  l1 : ThreeLiteral n
  -- Second literal.
  l2 : ThreeLiteral n
  -- Third literal.
  l3 : ThreeLiteral n
  deriving DecidableEq, Repr

/-- `3-CNF` formula as a list of `3`-clauses. -/
abbrev ThreeCNF (n : Nat) := List (ThreeClause n)

/-- Evaluate a literal under truth assignment `ν`. -/
def evalThreeLit {n : Nat} (ν : Fin n → Bool) (l : ThreeLiteral n) : Bool :=
  if l.pos then ν l.var else !(ν l.var)

/-- Evaluate a `3`-clause under truth assignment `ν`. -/
def evalThreeClause {n : Nat} (ν : Fin n → Bool) (c : ThreeClause n) : Bool :=
  evalThreeLit ν c.l1 || evalThreeLit ν c.l2 || evalThreeLit ν c.l3

/-- Evaluate a `3-CNF` formula under truth assignment `ν`. -/
def evalThreeCNF {n : Nat} (ν : Fin n → Bool) (φ : ThreeCNF n) : Bool :=
  φ.all (evalThreeClause ν)

/-- `3-SAT` satisfiability predicate. -/
def ThreeSAT (n : Nat) (φ : ThreeCNF n) : Prop :=
  ∃ ν : Fin n → Bool, evalThreeCNF ν φ = true

/-- Extract the `k`-th literal (`k : Fin 3`) of a `3`-clause. -/
def clauseLit {n : Nat} (c : ThreeClause n) : Fin 3 → ThreeLiteral n
  | ⟨0, _⟩ => c.l1
  | ⟨1, _⟩ => c.l2
  | ⟨2, _⟩ => c.l3

/-- Register index `rg(l)` in `Figure 2`: `2 * var` for `x_j`, `2 * var + 1` for `¬x_j`. -/
def satLitReg {n : Nat} (l : ThreeLiteral n) : Fin (2 * n) :=
  ⟨2 * l.var.val + if l.pos then 0 else 1, by have := l.var.isLt; split <;> omega⟩

/-- Register index `rg(¬l)` for the complementary literal. -/
def satNegLitReg {n : Nat} (l : ThreeLiteral n) : Fin (2 * n) := satLitReg ⟨l.var, !l.pos⟩

/-- `Figure 2` protocol `P_SAT(φ)` reducing `3-SAT` to roundless `COVER` (`Proposition 8`). -/
def pSAT_cover (n : Nat) (φ : ThreeCNF n) : RLProtocol :=
  let m := φ.length
  let nSt := 1 + (m + 1) + 3 * m
  let q0 : Fin nSt := ⟨0, by omega⟩
  let qCl (i : Fin (m + 1)) : Fin nSt := ⟨1 + i.val, by omega⟩
  let qMid (i : Fin m) (k : Fin 3) : Fin nSt := ⟨1 + (m + 1) + 3 * i.val + k.val, by omega⟩
  let writeLoops := (List.finRange (2 * n)).map (fun r => ⟨q0, .write r ⟨1, by omega⟩, q0⟩)
  let testTrans := (List.finRange m).flatMap (fun i =>
    (List.finRange 3).flatMap (fun k =>
      let lit := clauseLit (φ[i]) k
      [ ⟨qCl ⟨i.val, by omega⟩, .read (satLitReg lit) ⟨1, by omega⟩, qMid i k⟩,
        ⟨qMid i k, .read (satNegLitReg lit) ⟨0, by omega⟩, qCl ⟨i.val + 1, by omega⟩⟩ ]))
  { numStates := nSt, dim := 2 * n, numData := 2, d0 := ⟨0, by omega⟩
    initState := fun q => decide (q = q0 ∨ q = qCl ⟨0, by omega⟩)
    trans := writeLoops ++ testTrans }

/-- Target state `qf = C_m?` of `pSAT_cover`. -/
def pSAT_cover_qf (n : Nat) (φ : ThreeCNF n) : Fin (pSAT_cover n φ).numStates :=
  ⟨1 + φ.length, by simp [pSAT_cover]; omega⟩

/-- `pSAT_cover` is well-formed (never writes `d_0`). -/
theorem pSAT_cover_wellFormed (n : Nat) (φ : ThreeCNF n) : (pSAT_cover n φ).WellFormed := by
  intro δ hδ r d hwa; simp only [pSAT_cover] at hδ
  rcases List.mem_append.1 hδ with hw | ht
  · obtain ⟨r', _, rfl⟩ := List.mem_map.1 hw; cases hwa
    intro h; have := congrArg Fin.val h; simp [pSAT_cover] at this
  · obtain ⟨i, _, hi⟩ := List.mem_flatMap.1 ht; obtain ⟨k, _, hk⟩ := List.mem_flatMap.1 hi
    rcases List.mem_cons.1 hk with rfl | hk2
    · cases hwa
    · rcases List.mem_cons.1 hk2 with rfl | hk3
      · cases hwa
      · cases hk3

/-- **Proposition 8 (`3-SAT -> COVER`, `Figure 2`).** -/
theorem pSAT_cover_iff (n : Nat) (φ : ThreeCNF n) :
    ThreeSAT n φ ↔ RLCover (pSAT_cover n φ) (pSAT_cover_qf n φ) := by
  let P := pSAT_cover n φ
  let m := φ.length
  let q0 : Fin P.numStates := ⟨0, by simp [P, pSAT_cover]; omega⟩
  let qCl (i : Fin (m + 1)) : Fin P.numStates := ⟨1 + i.val, by simp [P, pSAT_cover]; omega⟩
  let qMid (i : Fin m) (k : Fin 3) : Fin P.numStates :=
    ⟨1 + (m + 1) + 3 * i.val + k.val, by simp [P, pSAT_cover]; omega⟩
  let d0 : Fin P.numData := ⟨0, by simp [P, pSAT_cover]⟩
  let dT : Fin P.numData := ⟨1, by simp [P, pSAT_cover]⟩
  let litReg (l : ThreeLiteral n) : Fin P.dim := satLitReg l
  let negLitReg (l : ThreeLiteral n) : Fin P.dim := satNegLitReg l
  constructor
  · rintro ⟨ν, hsat⟩
    let σ₀ : RLAbstractCfg P.numStates P.dim P.numData := ⟨P.initState, fun _ => P.d0⟩
    have hinit : RLAbstractInit P σ₀ := ⟨⟨q0, by simp [σ₀, P, pSAT_cover, q0]⟩, fun _ h => h, fun _ => rfl⟩
    let regs : List (Fin P.dim) := (List.finRange n).map (fun j => litReg ⟨j, ν j⟩)
    let mkW (r : Fin P.dim) : RegMove (Fin P.numStates) (Fin P.dim) (Fin P.numData) × Bool :=
      ((⟨q0, .write r dT, q0⟩ : RLTransition P.numStates P.dim P.numData).toMove, false)
    have hwr : ∀ (l : List (Fin P.dim)) (σ : RLAbstractCfg P.numStates P.dim P.numData), σ.st q0 = true →
        sysExecValid (rlAllowed P) σ (l.map mkW) ∧
        (∀ q, σ.st q = true → (sysRunFrom σ (l.map mkW)).st q = true) ∧
        (∀ r : Fin P.dim, (sysRunFrom σ (l.map mkW)).data r = if r ∈ l then dT else σ.data r) := by
      intro l; induction l with
      | nil => intro σ _; exact ⟨trivial, fun _ h => h, fun _ => by simp [sysRunFrom]⟩
      | cons r rs ih =>
        intro σ hq0
        have hall : rlAllowed P (mkW r).1 :=
          ⟨⟨q0, .write r dT, q0⟩, List.mem_append_left _ (List.mem_map.2 ⟨r, List.mem_finRange r, rfl⟩), rfl⟩
        obtain ⟨hvr, hsr, hdr⟩ := ih (sysApplyStep σ (mkW r).1 false)
          (by simp [sysApplyStep, mkW, RLTransition.toMove])
        refine ⟨⟨⟨hall, hq0, trivial⟩, hvr⟩, fun q hq => hsr q (by
            simp only [sysApplyStep, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            by_cases hqd : q = (mkW r).1.dst <;> simp [hqd, hq]), fun r' => ?_⟩
        simp only [List.map_cons, sysRunFrom]; rw [hdr r']
        by_cases hm : r' ∈ rs
        · simp [hm]
        · by_cases heq : r' = r
          · subst heq; simp [hm, sysApplyStep, mkW, RLTransition.toMove]
          · simp [hm, heq, sysApplyStep, mkW, RLTransition.toMove, fnUpdate]
    obtain ⟨hwv, hws, hwd⟩ := hwr regs σ₀ (by simp [σ₀, P, pSAT_cover, q0])
    let σ₁ := sysRunFrom σ₀ (regs.map mkW)
    have hstepC : ∀ c (hc : c ≤ m), ∃ ρc, sysExecValid (rlAllowed P) σ₁ ρc ∧
        (sysRunFrom σ₁ ρc).st (qCl ⟨c, by omega⟩) = true ∧ (sysRunFrom σ₁ ρc).data = σ₁.data := by
      intro c; induction c with
      | zero => intro _; exact ⟨[], trivial, hws _ (by simp [σ₀, P, pSAT_cover, qCl]), rfl⟩
      | succ c ih =>
        intro hc; obtain ⟨ρc, hvc, hstc, hdc⟩ := ih (by omega)
        let ci : Fin m := ⟨c, by omega⟩
        have hcs := List.all_eq_true.1 hsat (φ[ci]) (List.getElem_mem ci.isLt)
        obtain ⟨k, hk⟩ : ∃ k : Fin 3, evalThreeLit ν (clauseLit (φ[ci]) k) = true := by
          simp only [evalThreeClause, Bool.or_eq_true] at hcs
          rcases hcs with (h1 | h2) | h3
          · exact ⟨⟨0, by omega⟩, h1⟩
          · exact ⟨⟨1, by omega⟩, h2⟩
          · exact ⟨⟨2, by omega⟩, h3⟩
        let lit := clauseLit (φ[ci]) k
        have hpos : ν lit.var = lit.pos := by
          have hk' : evalThreeLit ν lit = true := hk
          cases hlp : lit.pos
          · simp [evalThreeLit, hlp] at hk'; exact hk'
          · simp [evalThreeLit, hlp] at hk'; exact hk'
        have hdt : σ₁.data (litReg lit) = dT := by
          have hm : litReg lit ∈ regs :=
            List.mem_map.2 ⟨lit.var, List.mem_finRange lit.var, by simp [hpos]⟩
          exact (hwd (litReg lit)).trans (by simp [hm])
        have hd0 : σ₁.data (negLitReg lit) = d0 := by
          have hnm : negLitReg lit ∉ regs := by
            intro hm; obtain ⟨j, _, hj⟩ := List.mem_map.1 hm
            have hv := congrArg Fin.val hj; simp only [litReg, negLitReg, satLitReg, satNegLitReg] at hv
            cases hlp : lit.pos <;> cases hν : ν j <;> simp [hlp, hν] at hv <;> try omega
            · have : j = lit.var := Fin.ext (by omega); subst this; rw [hpos, hlp] at hν; cases hν
            · have : j = lit.var := Fin.ext (by omega); subst this; rw [hpos, hlp] at hν; cases hν
          exact (hwd (negLitReg lit)).trans (by simp only [hnm, ↓reduceIte]; rfl)
        let δ1 : RLTransition P.numStates P.dim P.numData := ⟨qCl ⟨c, by omega⟩, .read (litReg lit) dT, qMid ci k⟩
        let δ2 : RLTransition P.numStates P.dim P.numData :=
          ⟨qMid ci k, .read (negLitReg lit) d0, qCl ⟨c + 1, by omega⟩⟩
        have hfm : ∀ δ ∈ [δ1, δ2], δ ∈ P.trans := fun δ hm =>
          List.mem_append_right _ (List.mem_flatMap.2 ⟨ci, List.mem_finRange ci,
            List.mem_flatMap.2 ⟨k, List.mem_finRange k, hm⟩⟩)
        refine ⟨ρc ++ [(δ1.toMove, false), (δ2.toMove, false)],
          sysExecValid_append.2 ⟨hvc, ⟨⟨⟨δ1, hfm _ List.mem_cons_self, rfl⟩, hstc,
              by simp [δ1, RLTransition.toMove, hdc, hdt]⟩,
            ⟨⟨⟨δ2, hfm _ (List.mem_cons_of_mem _ List.mem_cons_self), rfl⟩,
              by simp [sysApplyStep, δ1, δ2, RLTransition.toMove],
              by simp [sysApplyStep, δ1, δ2, RLTransition.toMove, hdc, hd0]⟩, trivial⟩⟩⟩,
          by rw [sysRunFrom_append]; simp [sysRunFrom, sysApplyStep, δ2, RLTransition.toMove],
          by rw [sysRunFrom_append]; simpa [sysRunFrom, sysApplyStep, δ1, δ2, RLTransition.toMove] using hdc⟩
    obtain ⟨ρc, hvc, hstc, _⟩ := hstepC m (Nat.le_refl m)
    exact ⟨σ₀, regs.map mkW ++ ρc, _, hinit, ⟨sysExecValid_append.2 ⟨hwv, hvc⟩, rfl⟩,
      by rw [sysRunFrom_append]; exact hstc⟩
  · rintro ⟨σ₀, ρ, σf, hinit, ⟨hval, hrun⟩, hqf⟩
    let ν : Fin n → Bool := fun j =>
      decide (firstWriteIdx (⟨2 * j.val, by have := j.isLt; show 2 * j.val < 2 * n; omega⟩ : Fin P.dim) ρ <
        firstWriteIdx (⟨2 * j.val + 1, by have := j.isLt; show 2 * j.val + 1 < 2 * n; omega⟩ : Fin P.dim) ρ)
    have hinv : ∀ t ≤ ρ.length,
        (∀ i : Fin m, ∀ k : Fin 3, (sysStateAt σ₀ ρ t).st (qMid i k) = true →
          firstWriteIdx (litReg (clauseLit (φ[i]) k)) ρ < t ∧
          ∀ a : Fin m, a.val < i.val → evalThreeClause ν (φ[a]) = true) ∧
        (∀ j : Fin (m + 1), (sysStateAt σ₀ ρ t).st (qCl j) = true →
          ∀ a : Fin m, a.val < j.val → evalThreeClause ν (φ[a]) = true) := by
      intro t; induction t with
      | zero =>
        intro _; refine ⟨fun i k hm => ?_, fun j hj a ha => ?_⟩
        · have h0 := hinit.2.1 (qMid i k) hm
          simp only [P, pSAT_cover, qMid, decide_eq_true_eq, Fin.ext_iff] at h0; omega
        · have h0 := hinit.2.1 (qCl j) hj
          simp only [P, pSAT_cover, qCl, decide_eq_true_eq, Fin.ext_iff] at h0; omega
      | succ t ih =>
        intro ht; obtain ⟨ihMid, ihCl⟩ := ih (by omega)
        have hlt : t < ρ.length := by omega
        have hstep : sysStateAt σ₀ ρ (t + 1) =
            sysApplyStep (sysStateAt σ₀ ρ t) (ρ[t]'hlt).1 (ρ[t]'hlt).2 := by
          unfold sysStateAt; rw [List.take_succ_eq_append_getElem hlt, sysRunFrom_append]; rfl
        have hvStep : sysStepEnabled (rlAllowed P) (sysStateAt σ₀ ρ t) (ρ[t]'hlt).1 := by
          have h1 := hval; rw [list_split_at ρ ⟨t, hlt⟩] at h1; exact (sysExecValid_append.1 h1).2.1
        obtain ⟨δ, hδ, hmv⟩ := hvStep.1
        have hkeep : ∀ q, (sysStateAt σ₀ ρ (t + 1)).st q = true →
            q = δ.dst ∨ (sysStateAt σ₀ ρ t).st q = true := by
          intro q hq; rw [hstep] at hq; simp only [sysApplyStep, ← hmv, RLTransition.toMove] at hq
          by_cases hqd : q = δ.dst
          · exact Or.inl hqd
          · simp only [hqd, ↓reduceIte] at hq
            cases hb : ((ρ[t]'hlt).2 && decide (q = δ.src)) <;> simp [hb] at hq; exact Or.inr hq
        refine ⟨fun i k hm => ?_, fun j hj a ha => ?_⟩
        · rcases hkeep (qMid i k) hm with hdst | hprev
          · simp only [P, pSAT_cover] at hδ
            rcases List.mem_append.1 hδ with hw | hte
            · obtain ⟨_, _, rfl⟩ := List.mem_map.1 hw
              have := congrArg Fin.val hdst; simp [qMid] at this
            · obtain ⟨i', _, hi'⟩ := List.mem_flatMap.1 hte
              obtain ⟨k', _, hk'⟩ := List.mem_flatMap.1 hi'
              rcases List.mem_cons.1 hk' with rfl | hk2
              · have hvEq := congrArg Fin.val hdst; simp only [qMid] at hvEq
                have hiEq : i = i' := Fin.ext (by have := k.isLt; have := k'.isLt; omega)
                have hkEq : k = k' := Fin.ext (by have := k.isLt; have := k'.isLt; omega)
                subst hiEq; subst hkEq
                have hsrcT : (sysStateAt σ₀ ρ t).st (qCl ⟨i.val, by omega⟩) = true := by
                  have h := hvStep.2.1; rw [← hmv] at h; exact h
                have hrdT : (sysStateAt σ₀ ρ t).data (litReg (clauseLit (φ[i]) k)) = dT := by
                  have h := hvStep.2.2; rw [← hmv] at h; exact h
                have hfw : firstWriteIdx (litReg (clauseLit (φ[i]) k)) ρ < t := by
                  apply Classical.byContradiction; intro hge
                  have hle : t ≤ firstWriteIdx (litReg (clauseLit (φ[i]) k)) ρ := by omega
                  have h0 := data_eq_init_of_le_firstWriteIdx (litReg (clauseLit (φ[i]) k)) σ₀ ρ t hle
                  rw [hrdT, hinit.2.2] at h0
                  have hve := congrArg Fin.val h0; simp [dT, P, pSAT_cover] at hve
                exact ⟨by omega, ihCl ⟨i.val, by omega⟩ hsrcT⟩
              · rcases List.mem_cons.1 hk2 with rfl | hk3
                · have := congrArg Fin.val hdst; simp [qMid] at this; have := i'.isLt; omega
                · cases hk3
          · obtain ⟨h1, h2⟩ := ihMid i k hprev; exact ⟨by omega, h2⟩
        · rcases hkeep (qCl j) hj with hdst | hprev
          · simp only [P, pSAT_cover] at hδ
            rcases List.mem_append.1 hδ with hw | hte
            · obtain ⟨_, _, rfl⟩ := List.mem_map.1 hw
              have := congrArg Fin.val hdst; simp [qCl] at this
            · obtain ⟨i', _, hi'⟩ := List.mem_flatMap.1 hte
              obtain ⟨k', _, hk'⟩ := List.mem_flatMap.1 hi'
              rcases List.mem_cons.1 hk' with rfl | hk2
              · have := congrArg Fin.val hdst; simp [qCl] at this; omega
              · rcases List.mem_cons.1 hk2 with rfl | hk3
                · have hjEq : j.val = i'.val + 1 := by
                    have := congrArg Fin.val hdst; simp [qCl] at this; omega
                  have hsrcT : (sysStateAt σ₀ ρ t).st (qMid i' k') = true := by
                    have h := hvStep.2.1; rw [← hmv] at h; exact h
                  obtain ⟨hfw1, hprevC⟩ := ihMid i' k' hsrcT
                  by_cases haEq : a.val = i'.val
                  · have haFin : a = i' := Fin.ext haEq; subst haFin
                    let lit := clauseLit (φ[a]) k'
                    have hrd0 : (sysStateAt σ₀ ρ t).data (negLitReg lit) = P.d0 := by
                      have h := hvStep.2.2; rw [← hmv] at h
                      simpa [RLTransition.toMove, negLitReg, lit, P, pSAT_cover] using h
                    have hfw2 := le_firstWriteIdx_of_data_d0 (pSAT_cover_wellFormed n φ) hval
                      (negLitReg lit) t (by omega) hrd0
                    have hfw1' : firstWriteIdx (litReg lit) ρ < t := hfw1
                    have hfwLt : firstWriteIdx (litReg lit) ρ < firstWriteIdx (negLitReg lit) ρ := by omega
                    have hlitTrue : evalThreeLit ν lit = true := by
                      have hv0 : 2 * lit.var.val < 2 * n := by have := lit.var.isLt; omega
                      have hv1 : 2 * lit.var.val + 1 < 2 * n := by have := lit.var.isLt; omega
                      cases hlp : lit.pos with
                      | true =>
                        have h1 : litReg lit = (⟨2 * lit.var.val, hv0⟩ : Fin P.dim) :=
                          Fin.ext (by simp [litReg, satLitReg, hlp])
                        have h2 : negLitReg lit = (⟨2 * lit.var.val + 1, hv1⟩ : Fin P.dim) :=
                          Fin.ext (by simp [negLitReg, satNegLitReg, satLitReg, hlp])
                        rw [h1, h2] at hfwLt; simp [evalThreeLit, hlp, ν, hfwLt]
                      | false =>
                        have h1 : litReg lit = (⟨2 * lit.var.val + 1, hv1⟩ : Fin P.dim) :=
                          Fin.ext (by simp [litReg, satLitReg, hlp])
                        have h2 : negLitReg lit = (⟨2 * lit.var.val, hv0⟩ : Fin P.dim) :=
                          Fin.ext (by simp [negLitReg, satNegLitReg, satLitReg, hlp])
                        rw [h1, h2] at hfwLt
                        have hnot : ¬(firstWriteIdx (⟨2 * lit.var.val, hv0⟩ : Fin P.dim) ρ <
                            firstWriteIdx (⟨2 * lit.var.val + 1, hv1⟩ : Fin P.dim) ρ) := by omega
                        simp [evalThreeLit, hlp, ν, hnot]
                    have hcl : evalThreeLit ν (clauseLit (φ[a]) k') = true := hlitTrue
                    rcases k' with ⟨kv, hkv⟩
                    match kv, hkv, hcl with
                    | 0, _, h => simp only [evalThreeClause, Bool.or_eq_true]; exact Or.inl (Or.inl h)
                    | 1, _, h => simp only [evalThreeClause, Bool.or_eq_true]; exact Or.inl (Or.inr h)
                    | 2, _, h => simp only [evalThreeClause, Bool.or_eq_true]; exact Or.inr h
                  · exact hprevC a (by omega)
                · cases hk3
          · exact ihCl j hprev a ha
    refine ⟨ν, List.all_eq_true.2 fun c hc => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hc
    exact (hinv ρ.length (Nat.le_refl _)).2 ⟨m, by omega⟩
      (by simpa [sysStateAt, hrun, pSAT_cover_qf, qCl] using hqf) ⟨i, hi⟩ hi

end Proposition8

/-! ## Section 3: Proposition 10 (`PRP` `NP`-Hard at `dim = 1` Uninitialized) -/

section Proposition10

/-- Trivial `dim = 1` uninitialized protocol with `n + 1` initial states and empty `Δ`
(`Proposition 10`). State `n` acts as a non-emptiness sentinel so every assignment is realized. -/
def pPRP_uninit (n : Nat) : RLProtocol where
  numStates := n + 1
  dim := 1
  numData := 1
  d0 := ⟨0, by omega⟩
  initState := fun _ => true
  trans := []

/-- Translate a `3-CNF` formula directly into a roundless presence constraint over `pPRP_uninit n`. -/
def cnfToRLFormula {n : Nat} : ThreeCNF n → RLPresenceFormula (n + 1) 1 1
  | [] => .tt
  | c :: cs =>
    let litF (l : ThreeLiteral n) : RLPresenceFormula (n + 1) 1 1 :=
      let a := RLPresenceFormula.atom (.populated ⟨l.var.val, Nat.lt_succ_of_lt l.var.isLt⟩)
      if l.pos then a else .neg a
    .conj (.disj (.disj (litF c.l1) (litF c.l2)) (litF c.l3)) (cnfToRLFormula cs)

/-- **Proposition 10 (`PRP` `NP`-hardness at `dim = 1`, uninitialized).** -/
theorem rlPRP_uninit_dim1_iff_threeSAT (n : Nat) (φ : ThreeCNF n) :
    ThreeSAT n φ ↔ RLPRP (pPRP_uninit n) (cnfToRLFormula φ) := by
  have heval : ∀ (σ : RLAbstractCfg (n + 1) 1 1) (φ : ThreeCNF n),
      evalRLFormula σ (cnfToRLFormula φ) =
        evalThreeCNF (fun j => σ.st ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) φ := by
    intro σ φ; induction φ with
    | nil => rfl
    | cons c cs ih =>
      simp only [cnfToRLFormula, evalRLFormula, evalThreeCNF, List.all_cons, evalThreeClause, ih]
      have hlit : ∀ l : ThreeLiteral n,
          evalRLFormula σ (if l.pos then .atom (.populated ⟨l.var.val, Nat.lt_succ_of_lt l.var.isLt⟩)
            else .neg (.atom (.populated ⟨l.var.val, Nat.lt_succ_of_lt l.var.isLt⟩))) =
          evalThreeLit (fun j => σ.st ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) l :=
        fun l => by cases hp : l.pos <;> simp [evalRLFormula, evalRLAtom, evalThreeLit, hp]
      rw [hlit c.l1, hlit c.l2, hlit c.l3]
  constructor
  · rintro ⟨ν, hsat⟩
    let σ₀ : RLAbstractCfg (n + 1) 1 1 :=
      ⟨fun q => if h : q.val < n then ν ⟨q.val, h⟩ else true, fun _ => ⟨0, by omega⟩⟩
    refine ⟨σ₀, [], σ₀, ⟨⟨⟨n, by simp [pPRP_uninit]⟩, by simp [σ₀]⟩, fun _ _ => rfl, fun _ => rfl⟩,
      ⟨trivial, rfl⟩, ?_⟩
    change evalRLFormula (n := n + 1) (d := 1) (m := 1) σ₀ (cnfToRLFormula φ) = true
    rw [heval]
    have hν : (fun j : Fin n => σ₀.st ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) = ν := funext fun j => by simp [σ₀, j.isLt]
    rw [hν]; exact hsat
  · rintro ⟨_, _, σ, _, _, hsat⟩
    exact ⟨_, (heval σ φ).symm.trans hsat⟩

end Proposition10

/-! ## Section 4: Proposition 11 (`COVER` `PTIME`-Complete: Uninitialized, Fixed `dim`, `CVP`) -/

section Proposition11

/-- One saturation round for uninitialized roundless `COVER` (`Appendix A.3.1`). -/
def uninitStep (P : RLProtocol) (S : Fin P.numStates → Bool) : Fin P.numStates → Bool :=
  fun q => S q || P.trans.any (fun δ => S δ.src && decide (δ.dst = q) &&
    match δ.act with
    | .write _ _ => true
    | .read r d => P.trans.any (fun δw => S δw.src && decide (δw.act = .write r d)))

/-- Polynomial-time fixpoint saturation computing all coverable states of an uninitialized protocol. -/
def uninitCoverSat (P : RLProtocol) : Fin P.numStates → Bool :=
  Nat.repeat (uninitStep P) P.numStates P.initState

private theorem uninitStep_infl (P : RLProtocol) (S : Fin P.numStates → Bool) (q : Fin P.numStates)
    (hq : S q = true) : uninitStep P S q = true := by simp [uninitStep, hq]

private theorem uninitCoverSat_upper (P : RLProtocol) (hun : P.Uninitialized)
    {σ₀ σf : RLAbstractCfg P.numStates P.dim P.numData} {ρ}
    (hinit : RLAbstractInit P σ₀) (hrun : RLAbstractExec P σ₀ ρ σf) :
    ∀ q, σf.st q = true → uninitCoverSat P q = true := by
  have hfix : uninitStep P (uninitCoverSat P) = uninitCoverSat P :=
    boolFun_repeat_fixpoint (uninitStep P) (uninitStep_infl P) P.initState
  have hinv : ∀ σ (ρ : List (RegMove (Fin P.numStates) (Fin P.dim) (Fin P.numData) × Bool)),
      (∀ q, σ.st q = true → uninitCoverSat P q = true) →
      (∀ r, σ.data r ≠ P.d0 → ∃ δw ∈ P.trans, uninitCoverSat P δw.src = true ∧ δw.act = .write r (σ.data r)) →
      sysExecValid (rlAllowed P) σ ρ → ∀ q, (sysRunFrom σ ρ).st q = true → uninitCoverSat P q = true := by
    intro σ ρ; induction ρ generalizing σ with
    | nil => intro hst _ _ q hq; exact hst q hq
    | cons e rest ih =>
      intro hst hd hv; rcases e with ⟨mv, b⟩; rcases hv with ⟨⟨⟨δ, hδ, hmv⟩, hsrc, hact⟩, hvrest⟩
      have hsrcS := hst δ.src (by rw [← hmv] at hsrc; exact hsrc)
      have hdstS : uninitCoverSat P δ.dst = true := by
        rw [← hfix]; simp only [uninitStep, Bool.or_eq_true, List.any_eq_true]; right
        refine ⟨δ, hδ, ?_⟩; simp only [hsrcS, decide_true, Bool.and_true]
        cases ha : δ.act with
        | write _ _ => rfl
        | read r d =>
          have hne : d ≠ P.d0 := fun h => hun δ hδ r (h ▸ ha)
          have hrd : σ.data r = d := by rw [← hmv] at hact; simpa [RLTransition.toMove, ha] using hact
          obtain ⟨δw, hδw, hsw, hww⟩ := hd r (hrd.symm ▸ hne)
          exact List.any_eq_true.2 ⟨δw, hδw, by simp [hsw, hrd ▸ hww]⟩
      apply ih (sysApplyStep σ mv b)
      · intro q hq; simp only [sysApplyStep] at hq
        by_cases hqd : q = mv.dst
        · subst hqd; rw [← hmv]; exact hdstS
        · simp only [hqd, ↓reduceIte] at hq
          cases hdb : (b && decide (q = mv.src)) <;> simp [hdb] at hq; exact hst q hq
      · intro r hr; rw [← hmv] at hr ⊢
        cases ha : δ.act with
        | read _ _ => simp only [sysApplyStep, RLTransition.toMove, ha] at hr ⊢; exact hd r hr
        | write rw vw =>
          simp only [sysApplyStep, RLTransition.toMove, ha, fnUpdate] at hr ⊢
          by_cases hrr : r = rw
          · subst hrr; simp only [↓reduceIte]; exact ⟨δ, hδ, hsrcS, ha⟩
          · simp only [hrr, ↓reduceIte] at hr ⊢; exact hd r hr
      · exact hvrest
  exact fun q hq => hinv σ₀ ρ
    (fun x hx => boolFun_repeat_mono_init (uninitStep P) (uninitStep_infl P) P.initState P.numStates x (hinit.2.1 x hx))
    (fun r hr => False.elim (hr (hinit.2.2 r))) hrun.1 q (hrun.2.symm ▸ hq)

/-- Every non-empty `uninitCoverSat P` is simultaneously realized by a single execution. -/
theorem uninitCoverSat_simultaneous (P : RLProtocol) (hun : P.Uninitialized)
    (hne : ∃ q, uninitCoverSat P q = true) :
    ∃ σ₀ ρ σ, RLAbstractInit P σ₀ ∧ RLAbstractExec P σ₀ ρ σ ∧ σ.st = uninitCoverSat P := by
  have hinitNe : ∃ q0, P.initState q0 = true := by
    apply Classical.byContradiction; intro hno
    have hF : ∀ q, P.initState q = false := fun q => by
      cases hq : P.initState q
      · rfl
      · exact False.elim (hno ⟨q, hq⟩)
    have h0 : ∀ k q, Nat.repeat (uninitStep P) k P.initState q = false := by
      intro k; induction k with
      | zero => exact hF
      | succ k ih => intro q; change uninitStep P _ q = false; simp [uninitStep, ih]
    obtain ⟨q, hq⟩ := hne; rw [uninitCoverSat, h0 P.numStates q] at hq; cases hq
  obtain ⟨q0, hq0⟩ := hinitNe
  let σ₀ : RLAbstractCfg P.numStates P.dim P.numData := ⟨P.initState, fun _ => P.d0⟩
  have hinit : RLAbstractInit P σ₀ := ⟨⟨q0, hq0⟩, fun _ h => h, fun _ => rfl⟩
  have hreach : ∀ k, ∃ ρ σ, RLAbstractExec P σ₀ ρ σ ∧
      ∀ q, Nat.repeat (uninitStep P) k P.initState q = true → σ.st q = true := by
    intro k; induction k with
    | zero => exact ⟨[], σ₀, ⟨trivial, rfl⟩, fun _ h => h⟩
    | succ k ih =>
      obtain ⟨ρk, σk, hrunK, hcovK⟩ := ih
      let Sk := Nat.repeat (uninitStep P) k P.initState
      have hadd : ∀ (ts : List (RLTransition P.numStates P.dim P.numData))
          (σ : RLAbstractCfg P.numStates P.dim P.numData),
          (∀ q, Sk q = true → σ.st q = true) → (∀ δ ∈ ts, δ ∈ P.trans) →
          ∃ ρ' σ', RLAbstractExec P σ ρ' σ' ∧ (∀ q, σ.st q = true → σ'.st q = true) ∧
            (∀ δ ∈ ts, Sk δ.src = true →
              ((∃ r d, δ.act = .write r d) ∨
                (∃ r d δw, δ.act = .read r d ∧ δw ∈ P.trans ∧ Sk δw.src = true ∧ δw.act = .write r d)) →
              σ'.st δ.dst = true) := by
        intro ts; induction ts with
        | nil => intro σ _ _; exact ⟨[], σ, ⟨trivial, rfl⟩, fun _ h => h, fun _ h => by cases h⟩
        | cons δ rest ihT =>
          intro σ hSk hsub; have hδ := hsub δ List.mem_cons_self
          obtain ⟨ρ1, σ1, hr1, hm1, hc1⟩ : ∃ ρ1 σ1, RLAbstractExec P σ ρ1 σ1 ∧
              (∀ q, σ.st q = true → σ1.st q = true) ∧
              (Sk δ.src = true → ((∃ r d, δ.act = .write r d) ∨
                (∃ r d δw, δ.act = .read r d ∧ δw ∈ P.trans ∧ Sk δw.src = true ∧ δw.act = .write r d)) →
                σ1.st δ.dst = true) := by
            by_cases hsrc : Sk δ.src = true
            · cases ha : δ.act with
              | write r d =>
                refine ⟨[(δ.toMove, false)], sysApplyStep σ δ.toMove false,
                  ⟨⟨⟨⟨δ, hδ, rfl⟩, hSk _ hsrc, by simp [RLTransition.toMove, ha]⟩, trivial⟩, rfl⟩,
                  fun q hq => by
                    simp only [sysApplyStep, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                    by_cases hqd : q = δ.toMove.dst <;> simp [hqd, hq],
                  fun _ _ => by simp [sysApplyStep, RLTransition.toMove]⟩
              | read r d =>
                by_cases hexW : ∃ δw ∈ P.trans, Sk δw.src = true ∧ δw.act = .write r d
                · obtain ⟨δw, hδw, hsw, hww⟩ := hexW
                  let σw := sysApplyStep σ δw.toMove false
                  refine ⟨[(δw.toMove, false), (δ.toMove, false)], sysApplyStep σw δ.toMove false,
                    ⟨⟨⟨⟨δw, hδw, rfl⟩, hSk _ hsw, by simp [RLTransition.toMove, hww]⟩,
                      ⟨⟨⟨δ, hδ, rfl⟩, by
                          simp only [sysApplyStep, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                          by_cases hqd : δ.src = δw.dst <;> simp [RLTransition.toMove, hqd, hSk _ hsrc],
                        by simp [sysApplyStep, RLTransition.toMove, hww, ha]⟩, trivial⟩⟩, rfl⟩,
                    fun q hq => by
                      have hq1 : σw.st q = true := by
                        simp only [σw, sysApplyStep, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                        by_cases hqd : q = δw.toMove.dst <;> simp [hqd, hq]
                      simp only [sysApplyStep, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                      by_cases hqd : q = δ.toMove.dst <;> simp [hqd, hq1],
                    fun _ _ => by simp [sysApplyStep, RLTransition.toMove]⟩
                · refine ⟨[], σ, ⟨trivial, rfl⟩, fun _ h => h, fun _ hc => ?_⟩
                  rcases hc with ⟨_, _, h⟩ | ⟨_, _, δw, hra, hδw, hsw, hww⟩
                  · cases h
                  · cases hra; exact False.elim (hexW ⟨δw, hδw, hsw, hww⟩)
            · exact ⟨[], σ, ⟨trivial, rfl⟩, fun _ h => h, fun hs _ => False.elim (hsrc hs)⟩
          obtain ⟨ρ2, σ2, hr2, hm2, hc2⟩ := ihT σ1 (fun q hq => hm1 q (hSk q hq))
            (fun d hd => hsub d (List.mem_cons_of_mem _ hd))
          exact ⟨ρ1 ++ ρ2, σ2, hr1.append hr2, fun q hq => hm2 q (hm1 q hq), fun d hd hsd hcond => by
            rcases List.mem_cons.1 hd with rfl | h
            · exact hm2 _ (hc1 hsd hcond)
            · exact hc2 d h hsd hcond⟩
      obtain ⟨ρ', σ', hrun', hmono', hcov'⟩ := hadd P.trans σk hcovK (fun _ h => h)
      refine ⟨ρk ++ ρ', σ', hrunK.append hrun', fun q hq => ?_⟩
      change uninitStep P Sk q = true at hq; simp only [uninitStep, Bool.or_eq_true, List.any_eq_true] at hq
      rcases hq with hs | ⟨δ, hδ, hcond⟩
      · exact hmono' q (hcovK q hs)
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        rcases hcond with ⟨⟨hsrc, rfl⟩, hactC⟩
        apply hcov' δ hδ hsrc
        cases ha : δ.act with
        | write r d => exact Or.inl ⟨r, d, rfl⟩
        | read r d =>
          simp only [ha, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hactC
          obtain ⟨δw, hδw, hsw, hww⟩ := hactC; exact Or.inr ⟨r, d, δw, rfl, hδw, hsw, hww⟩
  obtain ⟨ρ, σ, hrun, hcov⟩ := hreach P.numStates
  refine ⟨σ₀, ρ, σ, hinit, hrun, funext fun q => ?_⟩
  cases h1 : σ.st q <;> cases h2 : uninitCoverSat P q
  · rfl
  · exact absurd (hcov q h2) (by rw [h1]; decide)
  · exact absurd (uninitCoverSat_upper P hun hinit hrun q h1) (by rw [h2]; decide)
  · rfl

/-- **Proposition 11(a) (Uninitialized `COVER` saturation exactness).** -/
theorem uninitCoverSat_iff (P : RLProtocol) (hun : P.Uninitialized) (qf : Fin P.numStates) :
    RLCover P qf ↔ uninitCoverSat P qf = true :=
  ⟨fun ⟨_, _, _, hi, hr, hq⟩ => uninitCoverSat_upper P hun hi hr qf hq,
   fun hq => by
     obtain ⟨σ₀, ρ, σ, hi, hr, hst⟩ := uninitCoverSat_simultaneous P hun ⟨qf, hq⟩
     exact ⟨σ₀, ρ, σ, hi, hr, hst.symm ▸ hq⟩⟩

/-- First-write order helper accumulating distinct written registers (`BMSW22 Definition 15`). -/
def rlFWOAux {n d m : Nat} (seen : List (Fin d)) :
    List (RegMove (Fin n) (Fin d) (Fin m) × Bool) → List (Fin d)
  | [] => []
  | (mv, _) :: rest =>
    match mv.act with
    | .write r _ => if r ∈ seen then rlFWOAux seen rest else r :: rlFWOAux (r :: seen) rest
    | _ => rlFWOAux seen rest

/-- First-write order `fwo(ρ)` listing distinct registers in order of their first write in `ρ`. -/
def rlFWO {n d m : Nat} (ρ : List (RegMove (Fin n) (Fin d) (Fin m) × Bool)) : List (Fin d) :=
  rlFWOAux [] ρ

/-- `rlFWO ρ` is always duplicate-free. -/
theorem rlFWO_nodup {n d m : Nat} (ρ : List (RegMove (Fin n) (Fin d) (Fin m) × Bool)) :
    (rlFWO ρ).Nodup := by
  suffices ∀ seen (ρ : List (RegMove (Fin n) (Fin d) (Fin m) × Bool)),
      (rlFWOAux seen ρ).Nodup ∧ ∀ r ∈ rlFWOAux seen ρ, r ∉ seen from (this [] ρ).1
  intro seen ρ; induction ρ generalizing seen with
  | nil => exact ⟨List.nodup_nil, fun _ h => by cases h⟩
  | cons e rest ih =>
    cases ha : e.1.act with
    | read _ _ => simpa [rlFWOAux, ha] using ih seen
    | silent => simpa [rlFWOAux, ha] using ih seen
    | write r v =>
      simp only [rlFWOAux, ha]
      by_cases hm : r ∈ seen
      · simp only [hm, ↓reduceIte]; exact ih seen
      · simp only [hm, ↓reduceIte]; obtain ⟨hnd, hdj⟩ := ih (r :: seen)
        exact ⟨List.nodup_cons.2 ⟨fun hr => hdj r hr List.mem_cons_self, hnd⟩, fun r' hr' => by
          rcases List.mem_cons.1 hr' with rfl | h
          · exact hm
          · exact fun hs => hdj r' h (List.mem_cons_of_mem _ hs)⟩

/-- One saturation step of phase `written` in fixed-`dim` `COVER` (`Appendix A.3.2`). -/
def fixedDimStep (P : RLProtocol) (written : List (Fin P.dim))
    (S : Fin P.numStates → Bool) : Fin P.numStates → Bool :=
  fun q => S q || P.trans.any (fun δ => S δ.src && decide (δ.dst = q) &&
    match δ.act with
    | .read r d =>
      if r ∈ written then P.trans.any (fun δw => S δw.src && decide (δw.act = .write r d))
      else decide (d = P.d0)
    | .write r _ => decide (r ∈ written))

/-- Saturate `S` under the allowed transitions of a fixed-`dim` phase `written`. -/
def fixedDimPhaseSat (P : RLProtocol) (written : List (Fin P.dim))
    (S : Fin P.numStates → Bool) : Fin P.numStates → Bool :=
  Nat.repeat (fixedDimStep P written) P.numStates S

/-- Run phased saturation along a candidate first-write order `fwo`, checking writability of each
register `r_i` before entering phase `i + 1`. -/
def fixedDimRunFWO (P : RLProtocol) (written : List (Fin P.dim))
    (S : Fin P.numStates → Bool) : List (Fin P.dim) → Option (Fin P.numStates → Bool)
  | [] => some (fixedDimPhaseSat P written S)
  | r :: rest =>
    let S' := fixedDimPhaseSat P written S
    if P.trans.any (fun δ => S' δ.src &&
        match δ.act with | .write rw _ => decide (rw = r) | _ => false) then
      fixedDimRunFWO P (r :: written) S' rest
    else none

/-- Fixed-`dim` `COVER` predicate: some duplicate-free `fwo` covers `qf` via `fixedDimRunFWO`. -/
def fixedDimCoverSat (P : RLProtocol) (qf : Fin P.numStates) : Prop :=
  ∃ fwo : List (Fin P.dim), fwo.Nodup ∧
    ∃ S, fixedDimRunFWO P [] P.initState fwo = some S ∧ S qf = true

private theorem fixedDimStep_infl (P : RLProtocol) (written : List (Fin P.dim))
    (S : Fin P.numStates → Bool) (q : Fin P.numStates) (hq : S q = true) :
    fixedDimStep P written S q = true := by simp [fixedDimStep, hq]

private theorem fixedDimPhaseSat_idemp (P : RLProtocol) (written : List (Fin P.dim))
    (S : Fin P.numStates → Bool) :
    fixedDimPhaseSat P written (fixedDimPhaseSat P written S) = fixedDimPhaseSat P written S := by
  have hfix : fixedDimStep P written (fixedDimPhaseSat P written S) = fixedDimPhaseSat P written S :=
    boolFun_repeat_fixpoint (fixedDimStep P written) (fixedDimStep_infl P written) S
  have hiter : ∀ k, Nat.repeat (fixedDimStep P written) k (fixedDimPhaseSat P written S) =
      fixedDimPhaseSat P written S := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => change fixedDimStep P written _ = _; rw [ih, hfix]
  exact hiter P.numStates

private theorem fixedDimRunFWO_of_exec (P : RLProtocol) (hwf : P.WellFormed)
    (written : List (Fin P.dim)) (S₀ : Fin P.numStates → Bool)
    (σ : RLAbstractCfg P.numStates P.dim P.numData)
    (ρ : List (RegMove (Fin P.numStates) (Fin P.dim) (Fin P.numData) × Bool))
    (hst : ∀ q, σ.st q = true → S₀ q = true) (hdata0 : ∀ r, r ∉ written → σ.data r = P.d0)
    (hdataW : ∀ r, r ∈ written → σ.data r ≠ P.d0 ∧
      ∃ δw ∈ P.trans, S₀ δw.src = true ∧ δw.act = .write r (σ.data r))
    (hv : sysExecValid (rlAllowed P) σ ρ) :
    ∃ Sf, fixedDimRunFWO P written S₀ (rlFWOAux written ρ) = some Sf ∧
      ∀ q, (sysRunFrom σ ρ).st q = true → Sf q = true := by
  induction ρ generalizing written S₀ σ with
  | nil =>
    exact ⟨fixedDimPhaseSat P written S₀, rfl, fun q hq =>
      boolFun_repeat_mono_init (fixedDimStep P written) (fixedDimStep_infl P written) S₀ P.numStates q (hst q hq)⟩
  | cons e rest ih =>
    rcases e with ⟨mv, b⟩; rcases hv with ⟨⟨⟨δ, hδ, hmv⟩, hsrc, hact⟩, hvrest⟩
    let S' := fixedDimPhaseSat P written S₀
    have hfix : fixedDimStep P written S' = S' :=
      boolFun_repeat_fixpoint (fixedDimStep P written) (fixedDimStep_infl P written) S₀
    have hS0S' : ∀ q, S₀ q = true → S' q = true :=
      boolFun_repeat_mono_init (fixedDimStep P written) (fixedDimStep_infl P written) S₀ P.numStates
    have hsrcS' : S' δ.src = true := hS0S' δ.src (hst δ.src (by rw [← hmv] at hsrc; exact hsrc))
    have hsame : ∀ w (T : Fin P.numStates → Bool) (f : List (Fin P.dim)),
        fixedDimRunFWO P w T f = fixedDimRunFWO P w (fixedDimPhaseSat P w T) f := by
      intro w T f; cases f <;> simp [fixedDimRunFWO, fixedDimPhaseSat_idemp]
    cases ha : δ.act with
    | read r d =>
      have hrd : σ.data r = d := by rw [← hmv] at hact; simpa [RLTransition.toMove, ha] using hact
      have hdstS' : S' δ.dst = true := by
        rw [← hfix]; simp only [fixedDimStep, Bool.or_eq_true, List.any_eq_true]; right
        refine ⟨δ, hδ, ?_⟩
        simp only [hsrcS', decide_true, Bool.true_and, ha]
        by_cases hm : r ∈ written
        · simp only [hm, ↓reduceIte, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
          obtain ⟨_, δw, hδw, hsw, hww⟩ := hdataW r hm; exact ⟨δw, hδw, hS0S' _ hsw, hrd ▸ hww⟩
        · simp [hm, ← hrd, hdata0 r hm]
      have hdeq : (sysApplyStep σ mv b).data = σ.data := by simp [sysApplyStep, ← hmv, RLTransition.toMove, ha]
      obtain ⟨Sf, hrf, hcf⟩ := ih written S' (sysApplyStep σ mv b)
        (fun q hq => by
          simp only [sysApplyStep] at hq
          by_cases hqd : q = mv.dst
          · subst hqd; rw [← hmv]; exact hdstS'
          · simp only [hqd, ↓reduceIte] at hq
            cases hdb : (b && decide (q = mv.src)) <;> simp [hdb] at hq; exact hS0S' q (hst q hq))
        (fun r' hr' => by rw [hdeq]; exact hdata0 r' hr')
        (fun r' hr' => by
          rw [hdeq]; obtain ⟨hn, δw, hδw, hsw, hww⟩ := hdataW r' hr'
          exact ⟨hn, δw, hδw, hS0S' _ hsw, hww⟩)
        hvrest
      have hfwoEq : rlFWOAux written ((mv, b) :: rest) = rlFWOAux written rest := by
        simp [rlFWOAux, ← hmv, RLTransition.toMove, ha]
      rw [hfwoEq, hsame written S₀]; exact ⟨Sf, hrf, hcf⟩
    | write r d =>
      by_cases hm : r ∈ written
      · have hdstS' : S' δ.dst = true := by
          rw [← hfix]; simp only [fixedDimStep, Bool.or_eq_true, List.any_eq_true]; right
          exact ⟨δ, hδ, by simp [hsrcS', ha, hm]⟩
        obtain ⟨Sf, hrf, hcf⟩ := ih written S' (sysApplyStep σ mv b)
          (fun q hq => by
            simp only [sysApplyStep] at hq
            by_cases hqd : q = mv.dst
            · subst hqd; rw [← hmv]; exact hdstS'
            · simp only [hqd, ↓reduceIte] at hq
              cases hdb : (b && decide (q = mv.src)) <;> simp [hdb] at hq; exact hS0S' q (hst q hq))
          (fun r' hr' => by
            have hne : r' ≠ r := fun h => hr' (h ▸ hm)
            simp [sysApplyStep, ← hmv, RLTransition.toMove, ha, fnUpdate, hne, hdata0 r' hr'])
          (fun r' hr' => by
            simp only [sysApplyStep, ← hmv, RLTransition.toMove, ha, fnUpdate]
            by_cases hrr : r' = r
            · subst hrr; simp only [↓reduceIte]; exact ⟨hwf δ hδ r' d ha, δ, hδ, hsrcS', ha⟩
            · simp only [hrr, ↓reduceIte]
              obtain ⟨hn, δw, hδw, hsw, hww⟩ := hdataW r' hr'; exact ⟨hn, δw, hδw, hS0S' _ hsw, hww⟩)
          hvrest
        have hfwoEq : rlFWOAux written ((mv, b) :: rest) = rlFWOAux written rest := by
          simp [rlFWOAux, ← hmv, RLTransition.toMove, ha, hm]
        rw [hfwoEq, hsame written S₀]; exact ⟨Sf, hrf, hcf⟩
      · have hcanW : P.trans.any (fun δw => S' δw.src &&
            match δw.act with | .write rw _ => decide (rw = r) | _ => false) = true :=
          List.any_eq_true.2 ⟨δ, hδ, by simp [hsrcS', ha]⟩
        let S'' := fixedDimPhaseSat P (r :: written) S'
        have hfix2 : fixedDimStep P (r :: written) S'' = S'' :=
          boolFun_repeat_fixpoint (fixedDimStep P (r :: written)) (fixedDimStep_infl P (r :: written)) S'
        have hS'S'' : ∀ q, S' q = true → S'' q = true :=
          boolFun_repeat_mono_init (fixedDimStep P (r :: written)) (fixedDimStep_infl P (r :: written)) S' P.numStates
        have hdstS'' : S'' δ.dst = true := by
          rw [← hfix2]; simp only [fixedDimStep, Bool.or_eq_true, List.any_eq_true]; right
          exact ⟨δ, hδ, by simp [hS'S'' _ hsrcS', ha]⟩
        obtain ⟨Sf, hrf, hcf⟩ := ih (r :: written) S'' (sysApplyStep σ mv b)
          (fun q hq => by
            simp only [sysApplyStep] at hq
            by_cases hqd : q = mv.dst
            · subst hqd; rw [← hmv]; exact hdstS''
            · simp only [hqd, ↓reduceIte] at hq
              cases hdb : (b && decide (q = mv.src)) <;> simp [hdb] at hq; exact hS'S'' q (hS0S' q (hst q hq)))
          (fun r' hr' => by
            have hne : r' ≠ r := fun h => hr' (h ▸ List.mem_cons_self)
            have hnw : r' ∉ written := fun h => hr' (List.mem_cons_of_mem _ h)
            simp [sysApplyStep, ← hmv, RLTransition.toMove, ha, fnUpdate, hne, hdata0 r' hnw])
          (fun r' hr' => by
            simp only [sysApplyStep, ← hmv, RLTransition.toMove, ha, fnUpdate]
            by_cases hrr : r' = r
            · subst hrr; simp only [↓reduceIte]; exact ⟨hwf δ hδ r' d ha, δ, hδ, hS'S'' _ hsrcS', ha⟩
            · simp only [hrr, ↓reduceIte]
              have hmw : r' ∈ written := by rcases List.mem_cons.1 hr' with h | h; exact absurd h hrr; exact h
              obtain ⟨hn, δw, hδw, hsw, hww⟩ := hdataW r' hmw
              exact ⟨hn, δw, hδw, hS'S'' _ (hS0S' _ hsw), hww⟩)
          hvrest
        have hfwoEq : rlFWOAux written ((mv, b) :: rest) = r :: rlFWOAux (r :: written) rest := by
          simp [rlFWOAux, ← hmv, RLTransition.toMove, ha, hm]
        rw [hfwoEq]; simp only [fixedDimRunFWO, S', hcanW, ↓reduceIte]
        rw [hsame (r :: written) S']; exact ⟨Sf, hrf, hcf⟩

private theorem fixedDimPhaseSat_realizable (P : RLProtocol) (written : List (Fin P.dim))
    (S₀ : Fin P.numStates → Bool) (σ : RLAbstractCfg P.numStates P.dim P.numData)
    (hst : ∀ q, S₀ q = true → σ.st q = true) (hdata0 : ∀ r, r ∉ written → σ.data r = P.d0) :
    ∃ ρ σ', RLAbstractExec P σ ρ σ' ∧
      (∀ q, fixedDimPhaseSat P written S₀ q = true → σ'.st q = true) ∧
      (∀ r, r ∉ written → σ'.data r = P.d0) := by
  have hiter : ∀ k, ∃ ρ σ', RLAbstractExec P σ ρ σ' ∧
      (∀ q, Nat.repeat (fixedDimStep P written) k S₀ q = true → σ'.st q = true) ∧
      (∀ r, r ∉ written → σ'.data r = P.d0) := by
    intro k; induction k with
    | zero => exact ⟨[], σ, ⟨trivial, rfl⟩, hst, hdata0⟩
    | succ k ih =>
      obtain ⟨ρk, σk, hrunK, hcovK, hdK⟩ := ih
      let Sk := Nat.repeat (fixedDimStep P written) k S₀
      have hadd : ∀ (ts : List (RLTransition P.numStates P.dim P.numData))
          (τ : RLAbstractCfg P.numStates P.dim P.numData),
          (∀ q, Sk q = true → τ.st q = true) → (∀ r, r ∉ written → τ.data r = P.d0) →
          (∀ δ ∈ ts, δ ∈ P.trans) →
          ∃ ρ' τ', RLAbstractExec P τ ρ' τ' ∧ (∀ q, τ.st q = true → τ'.st q = true) ∧
            (∀ r, r ∉ written → τ'.data r = P.d0) ∧
            (∀ δ ∈ ts, Sk δ.src = true →
              ((∃ r d, δ.act = .write r d ∧ r ∈ written) ∨
                (∃ r, δ.act = .read r P.d0 ∧ r ∉ written) ∨
                (∃ r d δw, δ.act = .read r d ∧ r ∈ written ∧ δw ∈ P.trans ∧
                  Sk δw.src = true ∧ δw.act = .write r d)) → τ'.st δ.dst = true) := by
        intro ts; induction ts with
        | nil => intro τ _ hd0 _; exact ⟨[], τ, ⟨trivial, rfl⟩, fun _ h => h, hd0, fun _ h => by cases h⟩
        | cons δ rest ihT =>
          intro τ hSk hd0 hsub; have hδ := hsub δ List.mem_cons_self
          obtain ⟨ρ1, τ1, hr1, hm1, hd1, hc1⟩ : ∃ ρ1 τ1, RLAbstractExec P τ ρ1 τ1 ∧
              (∀ q, τ.st q = true → τ1.st q = true) ∧ (∀ r, r ∉ written → τ1.data r = P.d0) ∧
              (Sk δ.src = true → ((∃ r d, δ.act = .write r d ∧ r ∈ written) ∨
                (∃ r, δ.act = .read r P.d0 ∧ r ∉ written) ∨
                (∃ r d δw, δ.act = .read r d ∧ r ∈ written ∧ δw ∈ P.trans ∧
                  Sk δw.src = true ∧ δw.act = .write r d)) → τ1.st δ.dst = true) := by
            by_cases hsrc : Sk δ.src = true
            · cases ha : δ.act with
              | write r d =>
                by_cases hm : r ∈ written
                · refine ⟨[(δ.toMove, false)], sysApplyStep τ δ.toMove false,
                    ⟨⟨⟨⟨δ, hδ, rfl⟩, hSk _ hsrc, by simp [RLTransition.toMove, ha]⟩, trivial⟩, rfl⟩,
                    fun q hq => by
                      simp only [sysApplyStep, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                      by_cases hqd : q = δ.toMove.dst <;> simp [hqd, hq],
                    fun r' hr' => by
                      have hne : r' ≠ r := fun h => hr' (h ▸ hm)
                      simp [sysApplyStep, RLTransition.toMove, ha, fnUpdate, hne, hd0 r' hr'],
                    fun _ _ => by simp [sysApplyStep, RLTransition.toMove]⟩
                · refine ⟨[], τ, ⟨trivial, rfl⟩, fun _ h => h, hd0, fun _ hc => ?_⟩
                  rcases hc with ⟨_, _, hw, h⟩ | ⟨_, hr, _⟩ | ⟨_, _, _, hr, _⟩
                  · cases hw; exact absurd h hm
                  · cases hr
                  · cases hr
              | read r d =>
                by_cases hm : r ∈ written
                · by_cases hexW : ∃ δw ∈ P.trans, Sk δw.src = true ∧ δw.act = .write r d
                  · obtain ⟨δw, hδw, hsw, hww⟩ := hexW
                    let τw := sysApplyStep τ δw.toMove false
                    refine ⟨[(δw.toMove, false), (δ.toMove, false)], sysApplyStep τw δ.toMove false,
                      ⟨⟨⟨⟨δw, hδw, rfl⟩, hSk _ hsw, by simp [RLTransition.toMove, hww]⟩,
                        ⟨⟨⟨δ, hδ, rfl⟩, by
                            simp only [sysApplyStep, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                            by_cases hqd : δ.src = δw.dst <;> simp [RLTransition.toMove, hqd, hSk _ hsrc],
                          by simp [sysApplyStep, RLTransition.toMove, hww, ha]⟩, trivial⟩⟩, rfl⟩,
                      fun q hq => by
                        have hq1 : τw.st q = true := by
                          simp only [τw, sysApplyStep, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                          by_cases hqd : q = δw.toMove.dst <;> simp [hqd, hq]
                        simp only [sysApplyStep, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                        by_cases hqd : q = δ.toMove.dst <;> simp [hqd, hq1],
                      fun r' hr' => by
                        have hne : r' ≠ r := fun h => hr' (h ▸ hm)
                        simp [sysApplyStep, τw, RLTransition.toMove, ha, hww, fnUpdate, hne, hd0 r' hr'],
                      fun _ _ => by simp [sysApplyStep, RLTransition.toMove]⟩
                  · refine ⟨[], τ, ⟨trivial, rfl⟩, fun _ h => h, hd0, fun _ hc => ?_⟩
                    rcases hc with ⟨_, _, hw, _⟩ | ⟨_, hr, hnm⟩ | ⟨_, _, δw, hr, _, hδw, hsw, hww⟩
                    · cases hw
                    · cases hr; exact absurd hm hnm
                    · cases hr; exact absurd ⟨δw, hδw, hsw, hww⟩ hexW
                · by_cases hd0Eq : d = P.d0
                  · subst hd0Eq
                    refine ⟨[(δ.toMove, false)], sysApplyStep τ δ.toMove false,
                      ⟨⟨⟨⟨δ, hδ, rfl⟩, hSk _ hsrc, by simp [RLTransition.toMove, ha, hd0 r hm]⟩, trivial⟩, rfl⟩,
                      fun q hq => by
                        simp only [sysApplyStep, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                        by_cases hqd : q = δ.toMove.dst <;> simp [hqd, hq],
                      fun r' hr' => by simp [sysApplyStep, RLTransition.toMove, ha, hd0 r' hr'],
                      fun _ _ => by simp [sysApplyStep, RLTransition.toMove]⟩
                  · refine ⟨[], τ, ⟨trivial, rfl⟩, fun _ h => h, hd0, fun _ hc => ?_⟩
                    rcases hc with ⟨_, _, hw, _⟩ | ⟨_, hr, _⟩ | ⟨_, _, _, hr, h, _⟩
                    · cases hw
                    · cases hr; exact absurd rfl hd0Eq
                    · cases hr; exact absurd h hm
            · exact ⟨[], τ, ⟨trivial, rfl⟩, fun _ h => h, hd0, fun hs _ => False.elim (hsrc hs)⟩
          obtain ⟨ρ2, τ2, hr2, hm2, hd2, hc2⟩ := ihT τ1 (fun q hq => hm1 q (hSk q hq)) hd1
            (fun d hd => hsub d (List.mem_cons_of_mem _ hd))
          exact ⟨ρ1 ++ ρ2, τ2, hr1.append hr2, fun q hq => hm2 q (hm1 q hq), hd2, fun d hd hsd hcond => by
            rcases List.mem_cons.1 hd with rfl | h
            · exact hm2 _ (hc1 hsd hcond)
            · exact hc2 d h hsd hcond⟩
      obtain ⟨ρ', σ', hrun', hmono', hd0', hcov'⟩ := hadd P.trans σk hcovK hdK (fun _ h => h)
      refine ⟨ρk ++ ρ', σ', hrunK.append hrun', fun q hq => ?_, hd0'⟩
      change fixedDimStep P written Sk q = true at hq
      simp only [fixedDimStep, Bool.or_eq_true, List.any_eq_true] at hq
      rcases hq with hs | ⟨δ, hδ, hcond⟩
      · exact hmono' q (hcovK q hs)
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        rcases hcond with ⟨⟨hsrc, rfl⟩, hactC⟩
        apply hcov' δ hδ hsrc
        cases ha : δ.act with
        | write r d => simp only [ha, decide_eq_true_eq] at hactC; exact Or.inl ⟨r, d, rfl, hactC⟩
        | read r d =>
          simp only [ha] at hactC
          by_cases hm : r ∈ written
          · simp only [hm, ↓reduceIte, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hactC
            obtain ⟨δw, hδw, hsw, hww⟩ := hactC; exact Or.inr (Or.inr ⟨r, d, δw, rfl, hm, hδw, hsw, hww⟩)
          · simp only [hm, ↓reduceIte, decide_eq_true_eq] at hactC; subst hactC; exact Or.inr (Or.inl ⟨r, rfl, hm⟩)
  exact hiter P.numStates

private theorem fixedDimRunFWO_realizable (P : RLProtocol)
    (fwo written : List (Fin P.dim)) (S Sf : Fin P.numStates → Bool)
    (σ : RLAbstractCfg P.numStates P.dim P.numData)
    (hst : ∀ q, S q = true → σ.st q = true) (hd0 : ∀ r, r ∉ written → σ.data r = P.d0)
    (hrun : fixedDimRunFWO P written S fwo = some Sf) :
    ∃ ρ σ', RLAbstractExec P σ ρ σ' ∧ ∀ q, Sf q = true → σ'.st q = true := by
  induction fwo generalizing written S σ with
  | nil =>
    simp only [fixedDimRunFWO, Option.some.injEq] at hrun
    obtain ⟨ρ, σ', hr, hcov, _⟩ := fixedDimPhaseSat_realizable P written S σ hst hd0
    exact ⟨ρ, σ', hr, fun q hq => hcov q (hrun ▸ hq)⟩
  | cons r rest ih =>
    simp only [fixedDimRunFWO] at hrun
    let S' := fixedDimPhaseSat P written S
    cases hany : P.trans.any (fun δ => S' δ.src &&
        match δ.act with | .write rw _ => decide (rw = r) | _ => false) with
    | false => simp [S', hany] at hrun
    | true =>
      simp only [S', hany, ↓reduceIte] at hrun
      obtain ⟨δw, hδw, hcond⟩ := List.any_eq_true.1 hany
      simp only [Bool.and_eq_true] at hcond
      cases ha : δw.act with
      | read _ _ => rw [ha] at hcond; cases hcond.2
      | write rw dw =>
        rw [ha, decide_eq_true_eq] at hcond; rcases hcond with ⟨hsw, hrEq⟩
        obtain ⟨ρ1, σ1, hr1, hc1, hd1⟩ := fixedDimPhaseSat_realizable P written S σ hst hd0
        let σ2 := sysApplyStep σ1 δw.toMove false
        have hrW : RLAbstractExec P σ1 [(δw.toMove, false)] σ2 :=
          ⟨⟨⟨⟨δw, hδw, rfl⟩, hc1 _ hsw, by simp [RLTransition.toMove, ha]⟩, trivial⟩, rfl⟩
        obtain ⟨ρ3, σ3, hr3, hc3⟩ := ih (r :: written) S' σ2
          (fun q hq => by
            simp only [σ2, sysApplyStep, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            by_cases hqd : q = δw.toMove.dst <;> simp [hqd, hc1 q hq])
          (fun r' hr' => by
            have hne : r' ≠ rw := fun h => hr' (by rw [h, hrEq]; exact List.mem_cons_self)
            have hnw : r' ∉ written := fun h => hr' (List.mem_cons_of_mem _ h)
            simp [σ2, sysApplyStep, RLTransition.toMove, ha, fnUpdate, hne, hd1 r' hnw]) hrun
        exact ⟨(ρ1 ++ [(δw.toMove, false)]) ++ ρ3, σ3, (hr1.append hrW).append hr3, hc3⟩

/-- **Proposition 11(b) (Fixed-`dim` `COVER` first-write-order saturation exactness).** -/
theorem fixedDimCoverSat_iff (P : RLProtocol) (hwf : P.WellFormed) (qf : Fin P.numStates) :
    RLCover P qf ↔ fixedDimCoverSat P qf := by
  constructor
  · rintro ⟨σ₀, ρ, σf, hinit, ⟨hval, hrun⟩, hqf⟩
    obtain ⟨Sf, hrf, hcf⟩ := fixedDimRunFWO_of_exec P hwf [] P.initState σ₀ ρ
      hinit.2.1 (fun r _ => hinit.2.2 r) (fun _ h => by cases h) hval
    exact ⟨rlFWO ρ, rlFWO_nodup ρ, Sf, hrf, hcf qf (hrun.symm ▸ hqf)⟩
  · rintro ⟨fwo, _, Sf, hrf, hqf⟩
    have hinitNe : ∃ q0, P.initState q0 = true := by
      apply Classical.byContradiction; intro hno
      have hF : ∀ q, P.initState q = false := fun q => by
        cases hq : P.initState q
        · rfl
        · exact False.elim (hno ⟨q, hq⟩)
      have hzero : ∀ written fwo S, (∀ q, S q = false) → fixedDimRunFWO P written S fwo = some Sf →
          ∀ q, Sf q = false := by
        intro written fwo; induction fwo generalizing written with
        | nil =>
          intro S hS hEq; simp only [fixedDimRunFWO, Option.some.injEq] at hEq
          have hi : ∀ k q, Nat.repeat (fixedDimStep P written) k S q = false := by
            intro k; induction k with
            | zero => exact hS
            | succ k ihk => intro q; change fixedDimStep P written _ q = false; simp [fixedDimStep, ihk]
          rw [← hEq]; exact hi P.numStates
        | cons r rest _ =>
          intro S hS hEq
          have hsf : ∀ q, fixedDimPhaseSat P written S q = false := by
            have hi : ∀ k q, Nat.repeat (fixedDimStep P written) k S q = false := by
              intro k; induction k with
              | zero => exact hS
              | succ k ihk => intro q; change fixedDimStep P written _ q = false; simp [fixedDimStep, ihk]
            exact hi P.numStates
          simp [fixedDimRunFWO, hsf] at hEq
      have := hzero [] fwo P.initState hF hrf qf; rw [this] at hqf; cases hqf
    obtain ⟨q0, hq0⟩ := hinitNe
    let σ₀ : RLAbstractCfg P.numStates P.dim P.numData := ⟨P.initState, fun _ => P.d0⟩
    obtain ⟨ρ, σ', hrun, hcov⟩ := fixedDimRunFWO_realizable P fwo [] P.initState Sf σ₀
      (fun _ h => h) (fun _ _ => rfl) hrf
    exact ⟨σ₀, ρ, σ', ⟨⟨q0, hq0⟩, fun _ h => h, fun _ => rfl⟩, hrun, hcov qf hqf⟩

/-- **Inlined `0`-BB Roundless Merging (`BMSW22 Lemmas 16–17`).** Two executions sharing the same
first-write order `rlFWO ρ₁ = rlFWO ρ₂` merge into one execution covering `st(σ₁) ∪ st(σ₂)`. -/
theorem rl_merge_same_fwo (P : RLProtocol) (hwf : P.WellFormed)
    {σ₀₁ σ₀₂ σ₁ σ₂ : RLAbstractCfg P.numStates P.dim P.numData} {ρ₁ ρ₂}
    (hi₁ : RLAbstractInit P σ₀₁) (hi₂ : RLAbstractInit P σ₀₂)
    (hr₁ : RLAbstractExec P σ₀₁ ρ₁ σ₁) (hr₂ : RLAbstractExec P σ₀₂ ρ₂ σ₂)
    (hfwo : rlFWO ρ₁ = rlFWO ρ₂) :
    ∃ σ₀ ρ σ, RLAbstractInit P σ₀ ∧ RLAbstractExec P σ₀ ρ σ ∧
      (∀ q, σ₁.st q = true ∨ σ₂.st q = true → σ.st q = true) := by
  obtain ⟨Sf₁, hrun₁, hcov₁⟩ := fixedDimRunFWO_of_exec P hwf [] P.initState σ₀₁ ρ₁
    hi₁.2.1 (fun r _ => hi₁.2.2 r) (fun _ h => by cases h) hr₁.1
  obtain ⟨Sf₂, hrun₂, hcov₂⟩ := fixedDimRunFWO_of_exec P hwf [] P.initState σ₀₂ ρ₂
    hi₂.2.1 (fun r _ => hi₂.2.2 r) (fun _ h => by cases h) hr₂.1
  have hEq : rlFWOAux [] ρ₁ = rlFWOAux [] ρ₂ := hfwo
  rw [← hEq, hrun₁, Option.some.injEq] at hrun₂; subst hrun₂
  obtain ⟨q0, hq0⟩ := hi₁.1
  let σ₀ : RLAbstractCfg P.numStates P.dim P.numData := ⟨P.initState, fun _ => P.d0⟩
  obtain ⟨ρ, σ', hrun, hcov⟩ := fixedDimRunFWO_realizable P (rlFWO ρ₁) [] P.initState Sf₁ σ₀
    (fun _ h => h) (fun _ _ => rfl) hrun₁
  exact ⟨σ₀, ρ, σ', ⟨⟨q0, hi₁.2.1 q0 hq0⟩, fun _ h => h, fun _ => rfl⟩, hrun, fun q hq =>
    hcov q (by rcases hq with h1 | h2; exact hcov₁ q (hr₁.2.symm ▸ h1); exact hcov₂ q (hr₂.2.symm ▸ h2))⟩


end Proposition11

end PNP.Waldburger23RoundlessCoverAndNPCore
